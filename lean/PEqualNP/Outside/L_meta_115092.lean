import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_115092

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

abbrev BFn (n : ℕ) := (Fin n → Bool) → Bool

def wiresFrom (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w

theorem wiresFrom_append (gs gs' : List Gate) (w : List Bool) :
    wiresFrom (gs ++ gs') w = wiresFrom gs' (wiresFrom gs w) := by
  simp [wiresFrom, List.foldl_append]

theorem wiresFrom_prefix (gs : List Gate) : ∀ w : List Bool,
    ∃ t : List Bool, wiresFrom gs w = w ++ t ∧ t.length = gs.length := by
  induction gs with
  | nil => intro w; exact ⟨[], by simp [wiresFrom], rfl⟩
  | cons g gs ih =>
    intro w
    obtain ⟨t, ht, hl⟩ := ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
    refine ⟨g.op.eval (g.inputs.map fun i => w.getD i false) :: t, ?_, by simp [hl]⟩
    have : wiresFrom (g :: gs) w
        = wiresFrom gs (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) := rfl
    rw [this, ht]; simp

theorem length_wiresFrom (gs : List Gate) (w : List Bool) :
    (wiresFrom gs w).length = w.length + gs.length := by
  obtain ⟨t, ht, hl⟩ := wiresFrom_prefix gs w
  rw [ht]; simp [hl]

theorem getD_wiresFrom (gs : List Gate) (w : List Bool) (i : ℕ) (h : i < w.length) :
    (wiresFrom gs w).getD i false = w.getD i false := by
  obtain ⟨t, ht, _⟩ := wiresFrom_prefix gs w
  rw [ht, List.getD_append _ _ _ _ h]

def Ok (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2

theorem getD_snoc_ne {α : Type} (L : List α) (S d : α) (j : ℕ) (h : j ≠ L.length) :
    (L ++ [S]).getD j d = L.getD j d := by
  by_cases hj : j < L.length
  · exact List.getD_append _ _ _ _ hj
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega)]

theorem getD_snoc_eq {α : Type} (L : List α) (S d : α) : (L ++ [S]).getD L.length d = S := by
  simp

theorem getD_snoc_len {α : Type} (L : List α) (S d : α) (k : ℕ) (h : L.length = k) :
    (L ++ [S]).getD k d = S := by
  subst h; simp

abbrev invF {n : ℕ} : BFn n → BFn n := fun a x => !a x
abbrev meetF {n : ℕ} : BFn n → BFn n → BFn n := fun a b x => a x && b x
abbrev joinF {n : ℕ} : BFn n → BFn n → BFn n := fun a b x => a x || b x
def pt (n : ℕ) (v : ℕ) : Fin n → Bool := fun i => v.testBit i

def encL {n : ℕ} (a : BFn n) : List ℕ → ℕ
  | [] => 0
  | v :: t => Nat.bit (a (pt n v)) (encL a t)

theorem encL_testBit {n : ℕ} (a : BFn n) : ∀ (l : List ℕ) (j : ℕ),
    (encL a l).testBit j = (l.map fun v => a (pt n v)).getD j false
  | [], j => by simp [encL]
  | v :: t, 0 => by simp [encL, Nat.testBit_bit_zero]
  | v :: t, j + 1 => by simp [encL, Nat.testBit_bit_succ, encL_testBit a t j]

theorem encL_inv {n : ℕ} (a : BFn n) (l : List ℕ) :
    encL (invF a) l = encL a l ^^^ (2 ^ l.length - 1) := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, encL_testBit, encL_testBit]
  by_cases h : j < l.length
  · simp [h]
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]
    simp [h]

theorem encL_and {n : ℕ} (a b : BFn n) (l : List ℕ) :
    encL (meetF a b) l = encL a l &&& encL b l := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_and, encL_testBit, encL_testBit, encL_testBit]
  by_cases h : j < l.length
  · simp [h]
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega),
      List.getD_eq_default _ _ (by simp; omega)]
    rfl

def pack {n : ℕ} (a : BFn n) : Finset (BFn n) := {a, invF a}

inductive BProg {n : ℕ} (y : BFn n) : ℕ → Finset (BFn n) → Prop where
  | done {S} : y ∈ S → BProg y 0 S
  | fork {a b S t} : a ∈ S → b ∈ S → BProg y t (S ∪ pack (meetF a b)) → BProg y (t+1) S

def baseS (n : ℕ) : Finset (BFn n) :=
  pack (fun _ => false) ∪ Finset.univ.biUnion (fun i : Fin n => pack (fun x => x i))

theorem signed_self {n} (a : BFn n) : a ∈ pack a := by simp [pack]

theorem signed_neg {n} (a : BFn n) : invF a ∈ pack a := by simp [pack]

theorem signed_flip {n} (a : BFn n) : pack (invF a) = pack a := by
  have e : invF (invF a) = a := by funext x; simp [invF]
  ext w
  simp only [pack, e, Finset.mem_insert, Finset.mem_singleton]
  exact or_comm

def binCost (g : Gate) : ℕ := match g.op with
  | .not => 0
  | _ => 1

def binCount (gs : List Gate) : ℕ := (gs.map binCost).sum

theorem binCount_le (gs : List Gate) : binCount gs ≤ gs.length := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    obtain ⟨op, ins⟩ := g
    cases op <;> simp [binCount, binCost] at * <;> omega

theorem binCount_lt {C : Circuit} (hc : FanInTwo C) (hn : ¬ Monotone2 C) :
    binCount C.gates < C.size := by
  have hneg : ∃ g ∈ C.gates, g.op = GateOp.not := by
    by_contra! h
    apply hn
    intro g hg
    obtain ⟨hop, hl⟩ := hc g hg
    refine ⟨?_, hl⟩
    rcases hop with ha | ho | hnot
    · exact Or.inl ha
    · exact Or.inr ho
    · exact (h g hg hnot).elim
  change binCount C.gates < C.gates.length
  generalize C.gates = gs at hneg ⊢
  induction gs with
  | nil => simp at hneg
  | cons g gs ih =>
    have hc1 : binCost g ≤ 1 := by obtain ⟨op, l⟩ := g; cases op <;> simp [binCost]
    have hle := binCount_le gs
    change binCost g + binCount gs < gs.length + 1
    obtain ⟨v, hv, hn⟩ := hneg
    rcases List.mem_cons.1 hv with rfl | hr
    · have hz : binCost v = 0 := by simp [binCost, hn]
      omega
    · have := ih ⟨v, hr, hn⟩
      omega

def gval {n} (g : Gate) (w : ℕ → BFn n) : BFn n :=
  fun x => g.op.eval (g.inputs.map fun i => w i x)

theorem gate_pack {n} (g : Gate) (hg : Ok g) (w : ℕ → BFn n) (S : Finset (BFn n))
    (hw : ∀ i, pack (w i) ⊆ S) (hz : pack (fun _ => false) ⊆ S) :
    pack (gval g w) ⊆ S ∨
    (binCost g = 1 ∧ ∃ a ∈ S, ∃ b ∈ S, pack (gval g w) = pack (meetF a b)) := by
  have htrue : pack (fun _ : Fin n → Bool => true) ⊆ S := by
    change pack (invF (fun _ => false)) ⊆ S
    rwa [signed_flip]
  obtain ⟨op, ins⟩ := g
  obtain ⟨hop, hlen⟩ := hg
  change op = .and ∨ op = .or ∨ op = .not at hop
  change ins.length ≤ 2 at hlen
  cases ins with
  | nil =>
    rcases hop with rfl | rfl | rfl <;> first | exact Or.inl hz | exact Or.inl htrue
  | cons i rest =>
    rcases hop with rfl | rfl | rfl
    · cases rest with
      | nil =>
        left
        have he : gval ⟨.and, [i]⟩ w = w i := by funext x; simp [gval, GateOp.eval]
        rw [he]
        exact hw i
      | cons j rest =>
        cases rest with
        | nil =>
          right
          refine ⟨rfl, w i, hw i (signed_self _), w j, hw j (signed_self _), ?_⟩
          apply congrArg pack
          funext x
          simp [gval, GateOp.eval, meetF]
        | cons k l => simp at hlen
    · cases rest with
      | nil =>
        left
        have he : gval ⟨.or, [i]⟩ w = w i := by funext x; simp [gval, GateOp.eval]
        rw [he]
        exact hw i
      | cons j rest =>
        cases rest with
        | nil =>
          right
          refine ⟨rfl, invF (w i), hw i (signed_neg _), invF (w j), hw j (signed_neg _), ?_⟩
          have he : gval ⟨.or, [i, j]⟩ w = invF (meetF (invF (w i)) (invF (w j))) := by
            funext x
            cases h : w i x <;> cases h' : w j x <;> simp [gval, GateOp.eval, invF, meetF, h, h']
          rw [he, signed_flip]
        | cons k l => simp at hlen
    · left
      change pack (invF (w i)) ⊆ S
      rw [signed_flip]
      exact hw i

theorem bprog_sim {n} (gs : List Gate) (o : ℕ) :
    ∀ (w : (Fin n → Bool) → List Bool) (m : ℕ) (S : Finset (BFn n)),
      (∀ g ∈ gs, Ok g) → (∀ x, (w x).length = m) →
      (∀ i, pack (fun x => (w x).getD i false) ⊆ S) → pack (fun _ => false) ⊆ S →
      ∃ t ≤ binCount gs, BProg (fun x => (wiresFrom gs (w x)).getD o false) t S := by
  induction gs with
  | nil =>
    intro w m S _ _ hw _
    exact ⟨0, le_rfl, BProg.done (hw o (signed_self _))⟩
  | cons g gs ih =>
    intro w m S hg hlen hw hz
    let W : ℕ → BFn n := fun i x => (w x).getD i false
    let v := gval g W
    let w' := fun x => w x ++ [v x]
    have hnext (T : Finset (BFn n)) (hST : S ⊆ T) (hv : pack v ⊆ T) :
        ∃ t ≤ binCount gs, BProg (fun x => (wiresFrom gs (w' x)).getD o false) t T := by
      refine ih w' (m+1) T (fun g' h => hg g' (List.mem_cons_of_mem _ h))
        (fun x => by simp [w', hlen x]) ?_ (Finset.Subset.trans hz hST)
      intro i
      by_cases hi : i = m
      · have e : (fun x => (w' x).getD i false) = v := by
          funext x
          exact getD_snoc_len _ _ _ _ (by rw [hi, hlen x])
        rwa [e]
      · have e : (fun x => (w' x).getD i false) = W i := by
          funext x
          exact getD_snoc_ne _ _ _ _ (by rw [hlen x]; exact hi)
        rw [e]
        exact Finset.Subset.trans (hw i) hST
    change ∃ t ≤ binCost g + binCount gs, BProg (fun x => (wiresFrom gs (w' x)).getD o false) t S
    rcases gate_pack g (hg _ List.mem_cons_self) W S hw hz with hv | ⟨hc, a, ha, b, hb, he⟩
    · obtain ⟨t, ht, hp⟩ := hnext S (fun _ h => h) hv
      exact ⟨t, by omega, hp⟩
    · have hv : pack v ⊆ S ∪ pack (meetF a b) := by
        change pack (gval g W) ⊆ _
        rw [he]
        exact Finset.subset_union_right
      obtain ⟨t, ht, hp⟩ := hnext _ Finset.subset_union_left hv
      exact ⟨t+1, by omega, BProg.fork ha hb hp⟩

theorem bprog_of_circuit {n} (C : Circuit) (hc : FanInTwo C) (y : BFn n)
    (he : ∀ x, C.eval (List.ofFn x) = y x) :
    ∃ t ≤ binCount C.gates, BProg y t (baseS n) := by
  have hz : pack (fun _ : Fin n → Bool => false) ⊆ baseS n := Finset.subset_union_left
  have hw (i : ℕ) : pack (fun x : Fin n → Bool => (List.ofFn x).getD i false) ⊆ baseS n := by
    by_cases hi : i < n
    · let j : Fin n := ⟨i, hi⟩
      have e : (fun x : Fin n → Bool => (List.ofFn x).getD i false) = fun x => x j := by
        funext x
        simp [List.getD_eq_getElem?_getD, List.getElem?_ofFn, hi, j]
      rw [e]
      intro a ha
      exact Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, ha⟩)
    · have e : (fun x : Fin n → Bool => (List.ofFn x).getD i false) = fun _ => false := by
        funext x
        apply List.getD_eq_default
        simpa using Nat.le_of_not_gt hi
      rwa [e]
  obtain ⟨t, ht, hp⟩ := bprog_sim C.gates C.output (fun x => List.ofFn x) n (baseS n) hc
    (fun x => by simp) hw hz
  have e : (fun x => (wiresFrom C.gates (List.ofFn x)).getD C.output false) = y := funext he
  exact ⟨t, ht, e ▸ hp⟩

private def er {n} (i : Fin n) (v : Bool) (a : BFn n) : BFn n :=
  fun x => a (Function.update x i v)

private def stableAt {n} (i : Fin n) (a : BFn n) : Prop :=
  ∀ x, a (Function.update x i (!x i)) = a x

private def bgConst {n : Nat} (v : Bool) : BFn n := fun _ => v

private def covers {n} (i : Fin n) (v : Bool) (S T : Finset (BFn n)) : Prop :=
  ∀ a ∈ S, pack (er i v a) ⊆ T

private theorem packSelf {n} (a : BFn n) : a ∈ pack a := by
  classical
  simp [pack]

private theorem pCases {n} {a w : BFn n} (h : w ∈ pack a) : w = a ∨ w = invF a := by
  classical
  simpa [pack] using h

private theorem doubleInv {n} (a : BFn n) : invF (invF a) = a := by
  funext x
  simp [invF]

private theorem packInv {n} (a : BFn n) : pack (invF a) = pack a := by
  classical
  ext w
  simp [pack, doubleInv, or_comm]

private theorem covMem {n} {i : Fin n} {v S T} (h : covers i v S T)
    {a} (ha : a ∈ S) : er i v a ∈ T := h a ha (packSelf _)

private theorem covFork {n} {i : Fin n} {v S T} (h : covers i v S T) (g : BFn n) :
    covers i v (S ∪ pack g) (T ∪ pack (er i v g)) := by
  classical
  intro w hw e he
  rcases Finset.mem_union.mp hw with hw | hw
  · exact Finset.mem_union_left _ (h _ hw he)
  · apply Finset.mem_union_right
    rcases pCases hw with rfl | rfl
    · exact he
    · change e ∈ pack (invF (er i v g)) at he
      rwa [packInv] at he

private theorem covDrop {n} {i : Fin n} {v S T} (h : covers i v S T) (g : BFn n)
    (hg : pack (er i v g) ⊆ T) : covers i v (S ∪ pack g) T := by
  classical
  intro w hw e he
  rcases Finset.mem_union.mp (covFork h g w hw he) with ht | ht
  · exact ht
  · exact hg ht

private theorem bMapFix {n} {y : BFn n} {s S} (h : BProg y s S) (i : Fin n)
    (v : Bool) {T} (hc : covers i v S T) : BProg (er i v y) s T := by
  classical
  induction h generalizing T with
  | done hy => exact .done (covMem hc hy)
  | @fork a b S t ha hb h ih =>
    exact .fork (covMem hc ha) (covMem hc hb) (ih (covFork hc _))

private theorem stableMeet {n} {i : Fin n} {a b : BFn n}
    (ha : stableAt i a) (hb : stableAt i b) : stableAt i (meetF a b) := by
  intro x
  simp only [meetF, ha x, hb x]

private theorem stablePack {n} {i : Fin n} {g w : BFn n}
    (hg : stableAt i g) (hw : w ∈ pack g) : stableAt i w := by
  rcases pCases hw with rfl | rfl
  · exact hg
  · intro x
    simp only [invF, hg x]

private def collapsed {n} (i : Fin n) (v : Bool) (S : Finset (BFn n)) : Prop :=
  ∀ a ∈ S, ¬ stableAt i a → ∃ d, er i v a = bgConst d

private theorem collEnlarge {n} {i : Fin n} {v S} (h : collapsed i v S) (g : BFn n)
    (hg : stableAt i g ∨ ∃ d, er i v g = bgConst d) :
    collapsed i v (S ∪ pack g) := by
  classical
  intro a ha hnst
  rcases Finset.mem_union.mp ha with hm | hm
  · exact h _ hm hnst
  · rcases hg with hs | ⟨d, hd⟩
    · exact (hnst (stablePack hs hm)).elim
    · rcases pCases hm with rfl | rfl
      · exact ⟨d,hd⟩
      · refine ⟨!d, ?_⟩
        change invF (er i v g) = _
        rw [hd]
        rfl

private theorem packConst {n : Nat} (v : Bool) :
    pack (bgConst (n := n) v) = pack (bgConst false) := by
  cases v
  · rfl
  · exact packInv (bgConst false)

private theorem dropOperand {n} {i : Fin n} {v S T} (hc : covers i v S T)
    (hk : pack (bgConst false) ⊆ T) {a b : BFn n} (ha : a ∈ S) (hb : b ∈ S)
    (he : (∃ d, er i v a = bgConst d) ∨ (∃ d, er i v b = bgConst d)) :
    covers i v (S ∪ pack (meetF a b)) T := by
  apply covDrop hc
  change pack (meetF (er i v a) (er i v b)) ⊆ T
  rcases he with ⟨d, hd⟩ | ⟨d,hd⟩
  · rw [hd]
    cases d
    · exact hk
    · exact hc _ hb
  · rw [hd]
    cases d
    · have eq : meetF (er i v a) (bgConst false) = bgConst false := by
        funext x
        simp [meetF, bgConst]
      rw [eq]
      exact hk
    · have eq : meetF (er i v a) (bgConst true) = er i v a := by
        funext x
        simp [meetF, bgConst]
      rw [eq]
      exact hc _ ha

private theorem saveOne {n} {y : BFn n} {s S} (h : BProg y s S) (i : Fin n) (v : Bool)
    (hy : ¬ stableAt i y) (hn : ∃ x z, er i v y x ≠ er i v y z)
    {T} (hc : covers i v S T) (hk : pack (bgConst false) ⊆ T) (hs : collapsed i v S) :
    ∃ t, t+1 ≤ s ∧ BProg (er i v y) t T := by
  classical
  induction h generalizing T with
  | done hm =>
    obtain ⟨d, hd⟩ := hs _ hm hy
    obtain ⟨x,z,hne⟩ := hn
    rw [hd] at hne
    exact (hne rfl).elim
  | @fork a b S t ha hb h ih =>
    by_cases hsab : stableAt i a ∧ stableAt i b
    · obtain ⟨k,hk',hr⟩ := ih (covFork hc _) (Finset.Subset.trans hk Finset.subset_union_left)
        (collEnlarge hs _ (.inl (stableMeet hsab.1 hsab.2)))
      exact ⟨k+1, by omega, .fork (covMem hc ha) (covMem hc hb) hr⟩
    · have hor : (∃ d, er i v a = bgConst d) ∨ (∃ d, er i v b = bgConst d) := by
        by_cases hsa : stableAt i a
        · exact .inr (hs _ hb (fun hsb => hsab ⟨hsa,hsb⟩))
        · exact .inl (hs _ ha hsa)
      exact ⟨t, by omega, bMapFix h i v (dropOperand hc hk ha hb hor)⟩

private def litAt {n} (i : Fin n) : BFn n := fun x => x i

private def litsOnly {n} (i : Fin n) (S : Finset (BFn n)) : Prop :=
  ∀ a ∈ S, ¬ stableAt i a → a ∈ pack (litAt i)

private theorem erLit {n} (i : Fin n) (v : Bool) : er i v (litAt i) = bgConst v := by
  funext x
  simp [er, litAt, bgConst]

private theorem litColl {n} {i : Fin n} {S} (hl : litsOnly i S) (v : Bool) :
    collapsed i v S := by
  intro a ha hn
  rcases pCases (hl _ ha hn) with rfl | rfl
  · exact ⟨v, erLit i v⟩
  · refine ⟨!v, ?_⟩
    change invF (er i v (litAt i)) = _
    rw [erLit]
    rfl

private theorem litKill {n} {i : Fin n} {a} (ha : a ∈ pack (litAt i)) :
    ∃ v, er i v a = bgConst false := by
  rcases pCases ha with rfl | rfl
  · exact ⟨false, erLit i false⟩
  · refine ⟨true, ?_⟩
    change invF (er i true (litAt i)) = _
    rw [erLit]
    rfl

private theorem forkKill {n} {i : Fin n} {S} (hl : litsOnly i S)
    {a b : BFn n} (ha : a ∈ S) (hb : b ∈ S) (hsab : ¬(stableAt i a ∧ stableAt i b)) :
    ∃ v, er i v (meetF a b) = bgConst false := by
  by_cases hsa : stableAt i a
  · obtain ⟨v, hv⟩ := litKill (hl _ hb (fun hsb => hsab ⟨hsa, hsb⟩))
    refine ⟨v, ?_⟩
    change meetF (er i v a) (er i v b) = _
    rw [hv]
    funext x
    simp [meetF,bgConst]
  · obtain ⟨v,hv⟩ := litKill (hl _ ha hsa)
    refine ⟨v, ?_⟩
    change meetF (er i v a) (er i v b) = _
    rw [hv]
    rfl

private theorem saveTwo {n} {y : BFn n} {s S} (h : BProg y s S) (i : Fin n)
    (hy : ¬ stableAt i y) (hn : ∀ v, ∃ x z, er i v y x ≠ er i v y z)
    {T : Bool → Finset (BFn n)} (hc : ∀ v, covers i v S (T v))
    (hk : ∀ v, pack (bgConst false) ⊆ T v) (hl : litsOnly i S) :
    ∃ v t, t+2 ≤ s ∧ BProg (er i v y) t (T v) := by
  classical
  induction h generalizing T with
  | done hm =>
    obtain ⟨d,hd⟩ := litColl hl false _ hm hy
    obtain ⟨x,z,hne⟩ := hn false
    rw [hd] at hne
    exact (hne rfl).elim
  | @fork a b S t ha hb h ih =>
    by_cases hsab : stableAt i a ∧ stableAt i b
    · have hl' : litsOnly i (S ∪ pack (meetF a b)) := by
        intro w hw hnw
        rcases Finset.mem_union.mp hw with hm | hm
        · exact hl _ hm hnw
        · exact (hnw (stablePack (stableMeet hsab.1 hsab.2) hm)).elim
      obtain ⟨v,k,hk',hr⟩ := ih (T := fun v => T v ∪ pack (er i v (meetF a b)))
        (fun v => covFork (hc v) _) (fun v => Finset.Subset.trans (hk v) Finset.subset_union_left) hl'
      exact ⟨v,k+1,by omega,.fork (covMem (hc v) ha) (covMem (hc v) hb) hr⟩
    · obtain ⟨v,hv⟩ := forkKill hl ha hb hsab
      have hp : pack (er i v (meetF a b)) ⊆ T v := by rw [hv]; exact hk v
      obtain ⟨k,hk',hr⟩ := saveOne h i v hy (hn v) (covDrop (hc v) _ hp) (hk v)
        (collEnlarge (litColl hl v) _ (.inr ⟨false, hv⟩))
      exact ⟨v,k,by omega,hr⟩

private theorem baseLits {n} (i : Fin n) : litsOnly i (baseS n) := by
  classical
  intro a ha hn
  rcases Finset.mem_union.mp ha with h | h
  · exact (hn (stablePack (g := bgConst false) (fun _ => rfl) h)).elim
  · obtain ⟨j,_,hj⟩ := Finset.mem_biUnion.mp h
    by_cases he : j = i
    · subst j
      exact hj
    · apply False.elim
      apply hn
      apply stablePack (g := litAt j) _ hj
      intro x
      simp [litAt, Function.update_of_ne he]

private theorem baseConst {n : Nat} : pack (bgConst false) ⊆ baseS n := by
  classical
  exact Finset.subset_union_left

private theorem baseWire {n} (j : Fin n) : pack (litAt j) ⊆ baseS n := by
  classical
  intro a ha
  exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,ha⟩)

private theorem packRestr {n} {i : Fin n} {v : Bool} {a w : BFn n}
    (hw : w ∈ pack a) : pack (er i v w) = pack (er i v a) := by
  rcases pCases hw with rfl | rfl
  · rfl
  · exact packInv _

private theorem baseCovers {n} (i : Fin n) (v : Bool) : covers i v (baseS n) (baseS n) := by
  classical
  intro a ha
  rcases Finset.mem_union.mp ha with h | h
  · rw [packRestr (a := bgConst false) h]
    exact baseConst
  · obtain ⟨j,_,hj⟩ := Finset.mem_biUnion.mp h
    rw [packRestr (a := litAt j) hj]
    by_cases he : j = i
    · subst j
      rw [erLit, packConst]
      exact baseConst
    · have eq : er i v (litAt j) = litAt j := by
        funext x
        simp [er, litAt, Function.update_of_ne he]
      rw [eq]
      exact baseWire _

private theorem bOne {n : Nat} (f : BFn n) (i : Fin n) (b : Bool) (s : Nat)
    (hd : ∃ x, f (Function.update x i (!x i)) ≠ f x)
    (hn : ∃ x y, f (Function.update x i b) ≠ f (Function.update y i b))
    (h : BProg f s (baseS n)) :
    ∃ t, t+1 ≤ s ∧ BProg (fun x => f (Function.update x i b)) t (baseS n) := by
  obtain ⟨x,hx⟩ := hd
  exact saveOne h i b (fun hst => hx (hst x)) hn (baseCovers i b) baseConst (litColl (baseLits i) b)

private theorem bTwo {n : Nat} (f : BFn n) (i : Fin n) (s : Nat)
    (hd : ∃ x, f (Function.update x i (!x i)) ≠ f x)
    (hn : ∀ b, ∃ x y, f (Function.update x i b) ≠ f (Function.update y i b))
    (h : BProg f s (baseS n)) :
    ∃ b t, t+2 ≤ s ∧ BProg (fun x => f (Function.update x i b)) t (baseS n) := by
  obtain ⟨x,hx⟩ := hd
  exact saveTwo h i (fun hst => hx (hst x)) hn (T := fun _ => baseS n)
    (baseCovers i) (fun _ => baseConst) (baseLits i)

private def prodVals (ws : List Nat) : List Nat :=
  ((ws.flatMap fun a => ws.map fun b => a &&& b)).eraseDups

private theorem mem_prodVals {ws : List Nat} {a b : Nat} (ha : a ∈ ws) (hb : b ∈ ws) :
    a &&& b ∈ prodVals ws := by
  simpa [prodVals] using (List.mem_flatMap.mpr ⟨a, ha, List.mem_map.mpr ⟨b, hb, rfl⟩⟩ :
    a &&& b ∈ ws.flatMap (fun v => ws.map fun w => v &&& w))

private def bAccept (target : Nat) : Nat → List Nat → Bool
  | 0, ws => ws.contains target
  | 1, ws => ws.contains target || ws.any fun a => ws.any fun b =>
      (a &&& b == target) || ((a &&& b) ^^^ 255 == target)
  | t+2, ws => (prodVals ws).any fun v => bAccept target (t+1) (v :: (v ^^^ 255) :: ws)

private theorem bAccept_sound (rows : List ℕ) (hlen : rows.length = 8)
    {y : BFn 7} {t : Nat} {S : Finset (BFn 7)}
    (h : BProg y t S) (ws : List Nat) (hs : ∀ a ∈ S, encL a rows ∈ ws) :
    bAccept (encL y rows) t ws = true := by
  classical
  induction h generalizing ws with
  | done hy => exact List.contains_iff_mem.mpr (hs _ hy)
  | @fork a b S t ha hb h ih =>
    cases t with
    | zero =>
      cases h with
      | done hy =>
        rw [bAccept, Bool.or_eq_true]
        rcases Finset.mem_union.mp hy with hy | hy
        · exact .inl (List.contains_iff_mem.mpr (hs _ hy))
        · right
          apply List.any_eq_true.mpr ⟨_, hs _ ha, ?_⟩
          apply List.any_eq_true.mpr ⟨_, hs _ hb, ?_⟩
          rcases (show y = meetF a b ∨ y = invF (meetF a b) by simpa [pack] using hy) with hy | hy
          · simp [hy,encL_and]
          · simp [hy,encL_and,encL_inv,hlen]
    | succ t =>
      simp only [bAccept, List.any_eq_true]
      refine ⟨encL a rows &&& encL b rows, mem_prodVals (hs _ ha) (hs _ hb), ih _ ?_⟩
      intro z hz
      rcases Finset.mem_union.mp hz with hS | hP
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hs z hS))
      · rcases (show z = meetF a b ∨ z = invF (meetF a b) by simpa [pack] using hP) with rfl | rfl
        · simp [encL_and]
        · simp [encL_inv,encL_and,hlen]


private def target (x : Fin 7 → Bool) : Bool := (312259108103864570301482622845053878272 : ℕ).testBit (tableIndex x)
private def child_0_false (x : Fin 7 → Bool) : Bool := target (Function.update x 6 false)
private def child_1_true (x : Fin 7 → Bool) : Bool := child_0_false (Function.update x 0 true)
private def child_2_true (x : Fin 7 → Bool) : Bool := child_1_true (Function.update x 2 true)
private def child_3_false (x : Fin 7 → Bool) : Bool := child_2_true (Function.update x 5 false)
private def rows_4 : List ℕ := [5, 7, 13, 15, 21, 23, 29, 31]
private def child_0_true (x : Fin 7 → Bool) : Bool := target (Function.update x 6 true)
private def child_5_false (x : Fin 7 → Bool) : Bool := child_0_true (Function.update x 3 false)
private def child_6_true (x : Fin 7 → Bool) : Bool := child_5_false (Function.update x 2 true)
private def child_7_false (x : Fin 7 → Bool) : Bool := child_6_true (Function.update x 4 false)
private def rows_8 : List ℕ := [68, 69, 70, 71, 100, 101, 102, 103]
private def child_7_true (x : Fin 7 → Bool) : Bool := child_6_true (Function.update x 4 true)
private def rows_9 : List ℕ := [84, 85, 86, 87, 116, 117, 118, 119]
private def child_5_true (x : Fin 7 → Bool) : Bool := child_0_true (Function.update x 3 true)
private def child_10_false (x : Fin 7 → Bool) : Bool := child_5_true (Function.update x 4 false)
private def child_11_false (x : Fin 7 → Bool) : Bool := child_10_false (Function.update x 2 false)
private def rows_12 : List ℕ := [72, 73, 74, 75, 104, 105, 106, 107]
private def child_11_true (x : Fin 7 → Bool) : Bool := child_10_false (Function.update x 2 true)
private def rows_13 : List ℕ := [76, 77, 78, 79, 108, 109, 110, 111]

private theorem lower_4 (s : ℕ) (h : BProg child_3_false s (baseS 7)) : 4 ≤ s := by
  by_contra! hsmall
  have hh := bAccept_sound rows_4 rfl h [0, 15, 51, 85, 170, 204, 240, 255] ?_
  · have he : encL child_3_false rows_4 = 232 := by decide +kernel
    rw [he] at hh
    have chk : ∀ j : Fin 4, bAccept 232 j [0, 15, 51, 85, 170, 204, 240, 255] = false := by decide +kernel
    rw [chk ⟨s, hsmall⟩] at hh
    contradiction
  · intro a ha
    classical
    simp only [baseS, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and,
      pack, Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with (rfl | rfl) | ⟨i, rfl | rfl⟩
    · decide +kernel
    · decide +kernel
    all_goals fin_cases i <;> decide +kernel

private theorem lower_3 (s : ℕ) (h : BProg child_2_true s (baseS 7)) : 5 ≤ s := by
  obtain ⟨t, ht, hh⟩ := bOne child_2_true 5 false s ⟨pt 7 5, by decide +kernel⟩ ⟨pt 7 15, pt 7 13, by decide +kernel⟩ h
  have := lower_4 t hh
  omega

private theorem lower_2 (s : ℕ) (h : BProg child_1_true s (baseS 7)) : 6 ≤ s := by
  obtain ⟨t, ht, hh⟩ := bOne child_1_true 2 true s ⟨pt 7 11, by decide +kernel⟩ ⟨pt 7 15, pt 7 13, by decide +kernel⟩ h
  have := lower_3 t hh
  omega

private theorem lower_1 (s : ℕ) (h : BProg child_0_false s (baseS 7)) : 7 ≤ s := by
  obtain ⟨t, ht, hh⟩ := bOne child_0_false 0 true s ⟨pt 7 28, by decide +kernel⟩ ⟨pt 7 15, pt 7 13, by decide +kernel⟩ h
  have := lower_2 t hh
  omega

private theorem lower_8 (s : ℕ) (h : BProg child_7_false s (baseS 7)) : 2 ≤ s := by
  by_contra! hsmall
  have hh := bAccept_sound rows_8 rfl h [0, 15, 51, 85, 170, 204, 240, 255] ?_
  · have he : encL child_7_false rows_8 = 168 := by decide +kernel
    rw [he] at hh
    have chk : ∀ j : Fin 2, bAccept 168 j [0, 15, 51, 85, 170, 204, 240, 255] = false := by decide +kernel
    rw [chk ⟨s, hsmall⟩] at hh
    contradiction
  · intro a ha
    classical
    simp only [baseS, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and,
      pack, Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with (rfl | rfl) | ⟨i, rfl | rfl⟩
    · decide +kernel
    · decide +kernel
    all_goals fin_cases i <;> decide +kernel

private theorem lower_9 (s : ℕ) (h : BProg child_7_true s (baseS 7)) : 2 ≤ s := by
  by_contra! hsmall
  have hh := bAccept_sound rows_9 rfl h [0, 15, 51, 85, 170, 204, 240, 255] ?_
  · have he : encL child_7_true rows_9 = 236 := by decide +kernel
    rw [he] at hh
    have chk : ∀ j : Fin 2, bAccept 236 j [0, 15, 51, 85, 170, 204, 240, 255] = false := by decide +kernel
    rw [chk ⟨s, hsmall⟩] at hh
    contradiction
  · intro a ha
    classical
    simp only [baseS, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and,
      pack, Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with (rfl | rfl) | ⟨i, rfl | rfl⟩
    · decide +kernel
    · decide +kernel
    all_goals fin_cases i <;> decide +kernel

private theorem lower_7 (s : ℕ) (h : BProg child_6_true s (baseS 7)) : 4 ≤ s := by
  obtain ⟨b, t, ht, hh⟩ := bTwo child_6_true 4 s ⟨pt 7 70, by decide +kernel⟩
    (by intro b; cases b
        · exact ⟨pt 7 71, pt 7 70, by decide +kernel⟩
        · exact ⟨pt 7 86, pt 7 85, by decide +kernel⟩) h
  cases b
  · have := lower_8 t hh
    omega
  · have := lower_9 t hh
    omega

private theorem lower_6 (s : ℕ) (h : BProg child_5_false s (baseS 7)) : 5 ≤ s := by
  obtain ⟨t, ht, hh⟩ := bOne child_5_false 2 true s ⟨pt 7 82, by decide +kernel⟩ ⟨pt 7 71, pt 7 70, by decide +kernel⟩ h
  have := lower_7 t hh
  omega

private theorem lower_12 (s : ℕ) (h : BProg child_11_false s (baseS 7)) : 2 ≤ s := by
  by_contra! hsmall
  have hh := bAccept_sound rows_12 rfl h [0, 15, 51, 85, 170, 204, 240, 255] ?_
  · have he : encL child_11_false rows_12 = 168 := by decide +kernel
    rw [he] at hh
    have chk : ∀ j : Fin 2, bAccept 168 j [0, 15, 51, 85, 170, 204, 240, 255] = false := by decide +kernel
    rw [chk ⟨s, hsmall⟩] at hh
    contradiction
  · intro a ha
    classical
    simp only [baseS, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and,
      pack, Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with (rfl | rfl) | ⟨i, rfl | rfl⟩
    · decide +kernel
    · decide +kernel
    all_goals fin_cases i <;> decide +kernel

private theorem lower_13 (s : ℕ) (h : BProg child_11_true s (baseS 7)) : 2 ≤ s := by
  by_contra! hsmall
  have hh := bAccept_sound rows_13 rfl h [0, 15, 51, 85, 170, 204, 240, 255] ?_
  · have he : encL child_11_true rows_13 = 236 := by decide +kernel
    rw [he] at hh
    have chk : ∀ j : Fin 2, bAccept 236 j [0, 15, 51, 85, 170, 204, 240, 255] = false := by decide +kernel
    rw [chk ⟨s, hsmall⟩] at hh
    contradiction
  · intro a ha
    classical
    simp only [baseS, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and,
      pack, Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with (rfl | rfl) | ⟨i, rfl | rfl⟩
    · decide +kernel
    · decide +kernel
    all_goals fin_cases i <;> decide +kernel

private theorem lower_11 (s : ℕ) (h : BProg child_10_false s (baseS 7)) : 4 ≤ s := by
  obtain ⟨b, t, ht, hh⟩ := bTwo child_10_false 2 s ⟨pt 7 74, by decide +kernel⟩
    (by intro b; cases b
        · exact ⟨pt 7 75, pt 7 74, by decide +kernel⟩
        · exact ⟨pt 7 78, pt 7 77, by decide +kernel⟩) h
  cases b
  · have := lower_12 t hh
    omega
  · have := lower_13 t hh
    omega

private theorem lower_10 (s : ℕ) (h : BProg child_5_true s (baseS 7)) : 5 ≤ s := by
  obtain ⟨t, ht, hh⟩ := bOne child_5_true 4 false s ⟨pt 7 73, by decide +kernel⟩ ⟨pt 7 75, pt 7 74, by decide +kernel⟩ h
  have := lower_11 t hh
  omega

private theorem lower_5 (s : ℕ) (h : BProg child_0_true s (baseS 7)) : 7 ≤ s := by
  obtain ⟨b, t, ht, hh⟩ := bTwo child_0_true 3 s ⟨pt 7 70, by decide +kernel⟩
    (by intro b; cases b
        · exact ⟨pt 7 67, pt 7 66, by decide +kernel⟩
        · exact ⟨pt 7 75, pt 7 74, by decide +kernel⟩) h
  cases b
  · have := lower_6 t hh
    omega
  · have := lower_10 t hh
    omega

private theorem lower_0 (s : ℕ) (h : BProg target s (baseS 7)) : 9 ≤ s := by
  obtain ⟨b, t, ht, hh⟩ := bTwo target 6 s ⟨pt 7 3, by decide +kernel⟩
    (by intro b; cases b
        · exact ⟨pt 7 14, pt 7 13, by decide +kernel⟩
        · exact ⟨pt 7 67, pt 7 66, by decide +kernel⟩) h
  cases b
  · have := lower_1 t hh
    omega
  · have := lower_5 t hh
    omega

private def witness : Circuit := ⟨[⟨.and, [3, 4]⟩, ⟨.or, [1, 7]⟩, ⟨.or, [3, 4]⟩, ⟨.and, [2, 9]⟩, ⟨.and, [1, 10]⟩, ⟨.or, [0, 11]⟩, ⟨.or, [6, 10]⟩, ⟨.and, [8, 13]⟩, ⟨.or, [5, 14]⟩, ⟨.and, [12, 15]⟩], 16⟩
private theorem witness_mono : Monotone2 witness := by simp [Monotone2, witness]
set_option maxHeartbeats 800000 in
private theorem witness_eval (x : Fin 7 → Bool) :
    witness.eval (List.ofFn x) = target x := by
  have hx : x = ![x 0, x 1, x 2, x 3, x 4, x 5, x 6] := by
    funext i
    fin_cases i <;> rfl
  rw [hx]
  generalize x 0 = a, x 1 = b, x 2 = c, x 3 = d, x 4 = e, x 5 = f, x 6 = g
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> cases g <;>
    decide


end PEqualNP.Outside.L_meta_115092

theorem PEqualNP.Outside.L_meta_115092 : ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => Nat.testBit 312259108103864570301482622845053878272 (∑ i : Fin 7, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 7 → Bool, C.eval (List.ofFn x) = Nat.testBit 312259108103864570301482622845053878272 (∑ i : Fin 7, if x i then 2 ^ (i : ℕ) else 0) := by
  intro s hs
  rcases hs with ⟨C, hC, hsize, heval⟩
  by_cases hm : PEqualNP.MetaComplexity.Monotone2 C
  · exact ⟨C, hm, hsize, heval⟩
  · obtain ⟨t, ht, hp⟩ := PEqualNP.Outside.L_meta_115092.bprog_of_circuit C hC PEqualNP.Outside.L_meta_115092.target heval
    have hbinary := PEqualNP.Outside.L_meta_115092.lower_0 t hp
    have hstrict := PEqualNP.Outside.L_meta_115092.binCount_lt hC hm
    exact ⟨PEqualNP.Outside.L_meta_115092.witness, PEqualNP.Outside.L_meta_115092.witness_mono,
      (show 10 ≤ s by omega), PEqualNP.Outside.L_meta_115092.witness_eval⟩
