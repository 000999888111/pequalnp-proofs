import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_61121

def target : Nat := 1008

def start : List Nat := [0, 1023, 177, 338, 612, 904]

def generated (bank : List Nat) : List Nat :=
  bank.flatMap fun a => bank.flatMap fun b => [a &&& b, a ||| b]

def novel (bank : List Nat) : List Nat :=
  (generated bank).eraseDups.filter fun w => !bank.contains w

def finishes (bank : List Nat) (w : Nat) : Bool :=
  w == target || bank.any fun a => (w &&& a) == target || (w ||| a) == target

def lowerPartners (bank : List Nat) : List Nat :=
  bank.filter fun v => (v &&& target) == v

def upperPartners (bank : List Nat) : List Nat :=
  bank.filter fun v => (v &&& target) == target

def passes (lo hi : List Nat) (w : Nat) : Bool :=
  (w == target) ||
  ((((w &&& target) == w)) && lo.any (fun a => (w ||| a) == target)) ||
  ((((w &&& target) == target)) && hi.any (fun a => (w &&& a) == target))

def anyPair (p : Nat → Nat → Bool) : List Nat → Bool
  | [] => false
  | a :: tail => tail.any (p a) || anyPair p tail

def closeTwo (bank : List Nat) : Bool :=
  let lo := lowerPartners bank
  let hi := upperPartners bank
  bank.contains target ||
    anyPair (fun a b => passes lo hi (a &&& b) || passes lo hi (a ||| b)) bank

def scan : Nat → List Nat → Bool
  | 0, bank => closeTwo bank
  | depth+1, bank =>
      closeTwo bank || (novel bank).any (fun w => scan depth (w :: bank))

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

theorem generated_iff (bank : List Nat) (v : Nat) :
    v ∈ generated bank ↔ ∃ a ∈ bank, ∃ b ∈ bank,
      v = (a &&& b) ∨ v = (a ||| b) := by
  simp [generated, List.mem_flatMap]

theorem novel_iff (bank : List Nat) (v : Nat) :
    v ∈ novel bank ↔ v ∈ generated bank ∧ v ∉ bank := by
  simp [novel]

theorem old_or_novel {bank : List Nat} {v : Nat} (h : v ∈ generated bank) :
    v ∈ bank ∨ v ∈ novel bank := by
  by_cases hold : v ∈ bank
  · exact Or.inl hold
  · exact Or.inr ((novel_iff _ _).2 ⟨h, hold⟩)

theorem closeOld {bank : List Nat} (h : target ∈ bank) : closeTwo bank = true := by
  simp [closeTwo, h]

theorem and_or_absorb (a b : Nat) : a &&& (a ||| b) = a := by
  apply Nat.eq_of_testBit_eq
  intro k
  simp only [Nat.testBit_and, Nat.testBit_or]
  cases a.testBit k <;> rfl

theorem and_and_absorb (a b : Nat) : a &&& (a &&& b) = a &&& b := by
  rw [← Nat.and_assoc, Nat.and_self]

theorem passes_of_finishes {bank : List Nat} {w : Nat} (h : finishes bank w = true) :
    passes (lowerPartners bank) (upperPartners bank) w = true := by
  simp only [finishes, Bool.or_eq_true, beq_iff_eq, List.any_eq_true] at h
  rcases h with equal | ⟨a, ha, andEq | orEq⟩
  · subst w
    simp [passes]
  · have wCovers : w &&& target = target := by
      rw [← andEq, and_and_absorb]
    have aCovers : a &&& target = target := by
      rw [← andEq, Nat.and_comm w a, and_and_absorb]
    have aPartner : a ∈ upperPartners bank := by simp [upperPartners, ha, aCovers]
    have last : (upperPartners bank).any (fun a => (w &&& a) == target) = true :=
      List.any_eq_true.mpr ⟨a, aPartner, beq_iff_eq.mpr andEq⟩
    simp [passes, wCovers, last]
  · have wWithin : w &&& target = w := by
      rw [← orEq, and_or_absorb]
    have aWithin : a &&& target = a := by
      rw [← orEq, Nat.or_comm w a, and_or_absorb]
    have aPartner : a ∈ lowerPartners bank := by simp [lowerPartners, ha, aWithin]
    have last : (lowerPartners bank).any (fun a => (w ||| a) == target) = true :=
      List.any_eq_true.mpr ⟨a, aPartner, beq_iff_eq.mpr orEq⟩
    simp [passes, wWithin, last]

theorem anyPair_hit {p : Nat → Nat → Bool} (symm : ∀ a b, p a b = p b a)
    {bank : List Nat} {a b : Nat} (ha : a ∈ bank) (hb : b ∈ bank) (diff : a ≠ b)
    (h : p a b = true) : anyPair p bank = true := by
  induction bank with
  | nil => cases ha
  | cons head tail ih =>
    simp only [anyPair, Bool.or_eq_true, List.any_eq_true]
    rcases List.mem_cons.mp ha with ea | inA
    · subst a
      rcases List.mem_cons.mp hb with eb | inB
      · exact False.elim (diff eb.symm)
      · exact Or.inl ⟨b, inB, h⟩
    · rcases List.mem_cons.mp hb with eb | inB
      · subst b
        exact Or.inl ⟨a, inA, (symm _ _).trans h⟩
      · exact Or.inr (ih inA inB)

theorem closeNovel {bank : List Nat} {v : Nat} (hv : v ∈ novel bank)
    (h : finishes bank v = true) : closeTwo bank = true := by
  obtain ⟨generatedV, fresh⟩ := (novel_iff _ _).1 hv
  obtain ⟨a, ha, b, hb, how⟩ := (generated_iff _ _).1 generatedV
  have diff : a ≠ b := by
    intro eq
    subst b
    have same : v = a := by simpa using how
    exact fresh (same ▸ ha)
  have yes := passes_of_finishes h
  let pred (x y : Nat) :=
    passes (lowerPartners bank) (upperPartners bank) (x &&& y) ||
    passes (lowerPartners bank) (upperPartners bank) (x ||| y)
  have symmetric : ∀ x y, pred x y = pred y x := by
    intro x y
    simp only [pred, Nat.and_comm x y, Nat.or_comm x y]
  simp only [closeTwo, Bool.or_eq_true]
  apply Or.inr
  refine anyPair_hit symmetric ha hb diff ?_
  rcases how with eq | eq
  · rw [eq] at yes
    simp [pred, yes]
  · rw [eq] at yes
    simp [pred, yes]

theorem closeCandidate {bank : List Nat} (h : target ∈ novel bank) : closeTwo bank = true :=
  closeNovel h (by simp [finishes])

theorem closeGenerated {bank : List Nat} (h : target ∈ generated bank) :
    closeTwo bank = true :=
  (old_or_novel h).elim closeOld closeCandidate

theorem closeBranch {bank : List Nat} {v : Nat} (hv : v ∈ novel bank)
    (h : target ∈ v :: bank) : closeTwo bank = true := by
  rcases List.mem_cons.mp h with eq | old
  · exact closeCandidate (eq ▸ hv)
  · exact closeOld old

theorem closePair {bank : List Nat} {v a : Nat} (hv : v ∈ novel bank) (ha : a ∈ bank)
    (h : target = (v &&& a) ∨ target = (v ||| a)) : closeTwo bank = true := by
  apply closeNovel hv
  simp only [finishes, Bool.or_eq_true, beq_iff_eq, List.any_eq_true]
  exact Or.inr ⟨a, ha, h.elim (fun x => .inl x.symm) (fun x => .inr x.symm)⟩

theorem closeNext {bank : List Nat} {v : Nat} (hv : v ∈ novel bank)
    (h : target ∈ generated (v :: bank)) : closeTwo bank = true := by
  obtain ⟨a, ha, b, hb, eq⟩ := (generated_iff _ _).1 h
  rcases List.mem_cons.mp ha with ha | ha
  · subst a
    rcases List.mem_cons.mp hb with hb | hb
    · subst b
      have same : target = v := by simpa using eq
      exact closeCandidate (same ▸ hv)
    · exact closePair hv hb eq
  · rcases List.mem_cons.mp hb with hb | hb
    · subst b
      exact closePair hv ha (by simpa only [Nat.and_comm a v, Nat.or_comm a v] using eq)
    · exact closeGenerated ((generated_iff _ _).2 ⟨a, ha, b, hb, eq⟩)

def Reaches : Nat → List Nat → Prop
  | 0, bank => target ∈ bank
  | n + 1, bank => Reaches n bank ∨ ∃ v ∈ novel bank, Reaches n (v :: bank)

theorem reach_one {bank : List Nat} (h : Reaches 1 bank) : closeTwo bank = true := by
  rcases h with old | ⟨v, hv, fresh⟩
  · exact closeOld old
  · exact closeBranch hv fresh

theorem reach_two {bank : List Nat} (h : Reaches 2 bank) : closeTwo bank = true := by
  rcases h with old | ⟨v, hv, second⟩
  · exact reach_one old
  · rcases second with stay | ⟨u, hu, goal⟩
    · exact closeBranch hv stay
    · rcases List.mem_cons.mp goal with equal | earlier
      · exact closeNext hv (equal ▸ (novel_iff _ _).1 hu |>.1)
      · exact closeBranch hv earlier

theorem scan_more {n : Nat} {bank : List Nat} (h : scan n bank = true) :
    scan (n+1) bank = true := by
  induction n generalizing bank with
  | zero =>
    change closeTwo bank = true at h
    change (closeTwo bank || (novel bank).any fun w => scan 0 (w :: bank)) = true
    simp [h]
  | succ n ih =>
    change (closeTwo bank || (novel bank).any fun w => scan n (w :: bank)) = true at h
    change (closeTwo bank || (novel bank).any fun w => scan (n+1) (w :: bank)) = true
    simp only [Bool.or_eq_true, List.any_eq_true] at h ⊢
    rcases h with old | ⟨v, hv, hit⟩
    · exact Or.inl old
    · exact Or.inr ⟨v, hv, ih hit⟩

theorem scan_complete (n : Nat) (bank : List Nat) (h : Reaches (n + 2) bank) :
    scan n bank = true := by
  induction n generalizing bank with
  | zero => exact reach_two h
  | succ n ih =>
    change Reaches (n + 2) bank ∨ ∃ v ∈ novel bank, Reaches (n + 2) (v :: bank) at h
    rcases h with hold | ⟨v, hv, reach⟩
    · exact scan_more (ih bank hold)
    · simp only [scan, Bool.or_eq_true, List.any_eq_true]
      exact Or.inr ⟨v, hv, ih (v :: bank) reach⟩

theorem reach_extend {bank : List Nat} {m n : Nat} (hm : m ≤ n) (h : Reaches m bank) :
    Reaches n bank := by
  induction hm with
  | refl => exact h
  | step _ ih => exact Or.inl ih

abbrev Word := BitVec 10

def bit (k : Fin 10) (w : Word) : Bool := w[k.val]

def scalarStep (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

def legal (g : Gate) : Prop := (g.op = .and ∨ g.op = .or) ∧ g.inputs.length ≤ 2

def action (w : List Word) (g : Gate) : Word := match g.op with
  | .and => (g.inputs.map fun i => w.getD i 0).foldr (· &&& ·) (BitVec.allOnes 10)
  | .or => (g.inputs.map fun i => w.getD i 0).foldr (· ||| ·) 0
  | _ => 0

theorem read_bit (w : List Word) (i : Nat) (k : Fin 10) :
    (w.map (bit k)).getD i false = bit k (w.getD i 0) := by
  by_cases h : i < w.length
  · simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem h]
  · simp [List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_none (Nat.le_of_not_gt h), bit]

theorem bit_zero (k : Fin 10) : (0 : Word)[k.val] = false := by simp

theorem bit_ones (k : Fin 10) : (BitVec.allOnes 10)[k.val] = true := by
  rw [BitVec.getElem_allOnes]

set_option maxRecDepth 5000 in
theorem action_spec (w : List Word) (g : Gate) (hg : legal g) (k : Fin 10) :
    scalarStep (w.map (bit k)) g = (w ++ [action w g]).map (bit k) := by
  obtain ⟨op, args⟩ := g
  obtain ⟨hop, cap⟩ := hg
  change op = .and ∨ op = .or at hop
  change args.length ≤ 2 at cap
  rcases args with _ | ⟨i, _ | ⟨j, _ | ⟨u, tail⟩⟩⟩ <;> simp at cap
  all_goals rcases hop with rfl | rfl <;>
    simp only [scalarStep, List.map_cons, List.map_nil, read_bit, List.map_append] <;>
    simp only [action, GateOp.eval, List.foldr_cons, List.foldr_nil, List.all_cons, List.all_nil,
      List.any_cons, List.any_nil, List.map_cons, List.map_nil, id_eq, Bool.and_true,
      Bool.or_false, bit, BitVec.getElem_and, BitVec.getElem_or, bit_zero k, bit_ones k]

theorem available_read {w : List Word} {bank : List Nat} (hz : 0 ∈ bank)
    (hw : ∀ u ∈ w, u.toNat ∈ bank) (i : Nat) : (w.getD i 0).toNat ∈ bank := by
  by_cases h : i < w.length
  · exact hw _ (by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h])
  · rw [List.getD_eq_default _ _ (Nat.le_of_not_gt h)]
    exact hz

set_option maxRecDepth 5000 in
theorem action_available {w : List Word} {bank : List Nat} (hz : 0 ∈ bank) (ho : 1023 ∈ bank)
    (hw : ∀ u ∈ w, u.toNat ∈ bank) (g : Gate) (hg : legal g) :
    (action w g).toNat ∈ bank ∨ (action w g).toNat ∈ novel bank := by
  obtain ⟨op, args⟩ := g
  obtain ⟨hop, cap⟩ := hg
  have zeroWord : (0 : Word).toNat = 0 := rfl
  change op = .and ∨ op = .or at hop
  change args.length ≤ 2 at cap
  rcases args with _ | ⟨i, _ | ⟨j, _ | ⟨u, tail⟩⟩⟩ <;> simp at cap
  all_goals rcases hop with rfl | rfl <;>
    simp only [action, List.map_nil, List.map_cons, List.foldr_nil, List.foldr_cons,
      BitVec.and_allOnes, BitVec.toNat_and, BitVec.toNat_or, zeroWord, Nat.or_zero]
  · exact Or.inl ho
  · exact Or.inl hz
  · exact Or.inl (available_read hz hw i)
  · exact Or.inl (available_read hz hw i)
  · apply old_or_novel
    exact (generated_iff _ _).2
      ⟨_, available_read hz hw i, _, available_read hz hw j, Or.inl rfl⟩
  · apply old_or_novel
    exact (generated_iff _ _).2
      ⟨_, available_read hz hw i, _, available_read hz hw j, Or.inr rfl⟩

def expected : Word := 1008

theorem compile (gs : List Gate) (out : Nat) (hg : ∀ g ∈ gs, legal g)
    (w : List Word) (bank : List Nat) (hz : 0 ∈ bank) (ho : 1023 ∈ bank)
    (hw : ∀ u ∈ w, u.toNat ∈ bank)
    (he : ∀ k, (gs.foldl scalarStep (w.map (bit k))).getD out false = bit k expected) :
    Reaches gs.length bank := by
  induction gs generalizing w bank with
  | nil =>
    have hv : w.getD out 0 = expected := by
      apply BitVec.eq_of_getElem_eq
      intro i hi
      simpa only [List.foldl_nil, read_bit, bit] using he ⟨i, hi⟩
    have present := available_read hz hw out
    rw [hv] at present
    exact present
  | cons g gs ih =>
    let new := action w g
    have gOK := hg g (by simp)
    have remain : ∀ k, (gs.foldl scalarStep ((w ++ [new]).map (bit k))).getD out false =
        bit k expected := by
      intro k
      simpa only [List.foldl_cons, action_spec w g gOK k] using he k
    have cont (stock : List Nat) (zero : 0 ∈ stock) (ones : 1023 ∈ stock)
        (old : ∀ u ∈ w, u.toNat ∈ stock) (fresh : new.toNat ∈ stock) :
        Reaches gs.length stock := by
      apply ih (fun x hx => hg x (List.mem_cons_of_mem _ hx)) (w ++ [new]) stock
        zero ones _ remain
      intro u hu
      rcases List.mem_append.mp hu with earlier | added
      · exact old u earlier
      · have equal := List.mem_singleton.mp added
        exact equal ▸ fresh
    rcases action_available hz ho hw g gOK with hold | add
    · exact Or.inl (cont bank hz ho hw hold)
    · exact Or.inr ⟨new.toNat, add,
        cont (new.toNat :: bank) (List.mem_cons_of_mem _ hz) (List.mem_cons_of_mem _ ho)
          (fun u hu => List.mem_cons_of_mem _ (hw u hu)) (List.mem_cons_self ..)⟩

def inputs : List Word := [177, 338, 612, 904, 0]

def first (k : Fin 10) : Fin 5 :=
  ([0, 1, 2, 3, 0, 0, 1, 0, 1, 2] : List (Fin 5)).getD k.val 0

def second (k : Fin 10) : Fin 5 :=
  ([0, 1, 2, 3, 1, 2, 2, 3, 3, 3] : List (Fin 5)).getD k.val 0

theorem rowInput : ∀ k : Fin 10,
    inputs.map (bit k) = List.ofFn fun x : Fin 5 => decide (x = first k ∨ x = second k) := by
  decide +kernel

theorem rowOutput : ∀ k : Fin 10,
    (8590 : Nat).testBit (5 * min (first k).val (second k).val + max (first k).val (second k).val) =
      bit k expected := by
  decide +kernel

theorem rowBank : ∀ u ∈ inputs, u.toNat ∈ start := by
  decide +kernel

theorem exactLower (refuted : ¬ Reaches 6 start)
    (C : Circuit) (mono : Monotone2 C) (small : C.size ≤ 6)
    (agrees : ∀ i j : Fin 5,
      C.eval (List.ofFn fun k : Fin 5 => decide (k = i ∨ k = j)) =
        (8590 : Nat).testBit (5 * min i.val j.val + max i.val j.val)) : False := by
  have hg : ∀ g ∈ C.gates, legal g := by
    intro g gm
    obtain ⟨op, size⟩ := mono g gm
    exact ⟨by simpa using op, size⟩
  have he : ∀ k, (C.gates.foldl scalarStep (inputs.map (bit k))).getD C.output false =
      bit k expected := by
    intro k
    have h := agrees (first k) (second k)
    rw [← rowInput k, rowOutput k] at h
    exact h
  have reached := compile C.gates C.output hg inputs start (by decide) (by decide) rowBank he
  exact refuted (reach_extend small reached)

theorem reaches_subset {n : Nat} {bank next : List Nat}
    (sub : ∀ v ∈ bank, v ∈ next) (h : Reaches n bank) : Reaches n next := by
  induction n generalizing bank next with
  | zero => exact sub target h
  | succ n ih =>
    rcases h with h | ⟨v, hv, reach⟩
    · exact Or.inl (ih sub h)
    · by_cases already : v ∈ next
      · apply Or.inl
        apply ih ?_ reach
        intro x hx
        rcases List.mem_cons.mp hx with hx | hx
        · exact hx ▸ already
        · exact sub x hx
      · have isGenerated := ((novel_iff bank v).1 hv).1
        obtain ⟨a, ha, b, hb, eq⟩ := (generated_iff _ _).1 isGenerated
        have novelty : v ∈ novel next :=
          (novel_iff _ _).2 ⟨(generated_iff _ _).2 ⟨a, sub a ha, b, sub b hb, eq⟩, already⟩
        refine Or.inr ⟨v, novelty, ih ?_ reach⟩
        intro x hx
        exact List.mem_cons.mpr ((List.mem_cons.mp hx).imp_right (sub x))

theorem reaches_rename (f : Nat → Nat)
    (hfAnd : ∀ a b, f (a &&& b) = (f a &&& f b))
    (hfOr : ∀ a b, f (a ||| b) = (f a ||| f b))
    (hfTarget : f target = target) {n : Nat} {bank : List Nat}
    (h : Reaches n bank) : Reaches n (bank.map f) := by
  induction n generalizing bank with
  | zero => exact List.mem_map.mpr ⟨target, h, hfTarget⟩
  | succ n ih =>
    rcases h with h | ⟨v, hv, reach⟩
    · exact Or.inl (ih h)
    · have mapped : Reaches n (f v :: bank.map f) := ih reach
      by_cases already : f v ∈ bank.map f
      · apply Or.inl
        apply reaches_subset ?_ mapped
        intro x hx
        rcases List.mem_cons.mp hx with hx | hx
        · exact hx ▸ already
        · exact hx
      · have isGenerated := ((novel_iff bank v).1 hv).1
        obtain ⟨a, ha, b, hb, eq⟩ := (generated_iff _ _).1 isGenerated
        have gen : f v ∈ generated (bank.map f) := by
          apply (generated_iff _ _).2
          refine ⟨f a, List.mem_map_of_mem ha, f b, List.mem_map_of_mem hb, ?_⟩
          rcases eq with eq | eq
          · exact Or.inl ((congrArg f eq).trans (hfAnd a b))
          · exact Or.inr ((congrArg f eq).trans (hfOr a b))
        exact Or.inr ⟨f v, (novel_iff _ _).2 ⟨gen, already⟩, mapped⟩

def renameBits (p : List Nat) (w : Nat) : Word :=
  (BitVec.ofBoolListLE (List.ofFn fun k : Fin 10 =>
    w.testBit (p.getD k.val 0))).cast (by simp)

def renameMask (p : List Nat) (w : Nat) : Nat := (renameBits p w).toNat

theorem bit_rename (p : List Nat) (w : Nat) (k : Fin 10) :
    bit k (renameBits p w) = w.testBit (p.getD k.val 0) := by
  change (renameBits p w)[k.val] = _
  rw [← BitVec.getLsbD_eq_getElem, renameBits, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE]
  have bound : k.val < (List.ofFn fun i : Fin 10 => w.testBit (p.getD i.val 0)).length := by
    simpa only [List.length_ofFn] using k.isLt
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem bound]
  simp only [Option.getD_some, List.getElem_ofFn]

theorem rename_and (p : List Nat) (a b : Nat) :
    renameMask p (a &&& b) = (renameMask p a &&& renameMask p b) := by
  have same : renameBits p (a &&& b) = (renameBits p a &&& renameBits p b) := by
    apply BitVec.eq_of_getElem_eq
    intro i hi
    simp only [BitVec.getElem_and]
    change bit ⟨i, hi⟩ _ = (bit ⟨i, hi⟩ _ && bit ⟨i, hi⟩ _)
    simp only [bit_rename, Nat.testBit_and]
  exact (congrArg BitVec.toNat same).trans (BitVec.toNat_and _ _)

theorem rename_or (p : List Nat) (a b : Nat) :
    renameMask p (a ||| b) = (renameMask p a ||| renameMask p b) := by
  have same : renameBits p (a ||| b) = (renameBits p a ||| renameBits p b) := by
    apply BitVec.eq_of_getElem_eq
    intro i hi
    simp only [BitVec.getElem_or]
    change bit ⟨i, hi⟩ _ = (bit ⟨i, hi⟩ _ || bit ⟨i, hi⟩ _)
    simp only [bit_rename, Nat.testBit_or]
  exact (congrArg BitVec.toNat same).trans (BitVec.toNat_or _ _)

def rowRenamings : List (List Nat) :=
  [[0, 1, 2, 3, 4, 5, 6, 7, 8, 9],
   [0, 2, 1, 3, 5, 4, 6, 7, 9, 8],
   [0, 3, 1, 2, 7, 4, 8, 5, 9, 6],
   [1, 2, 0, 3, 6, 4, 5, 8, 9, 7],
   [1, 3, 0, 2, 8, 4, 7, 6, 9, 5],
   [2, 3, 0, 1, 9, 5, 7, 6, 8, 4]]

theorem canonical_first : ∀ w ∈ novel start, ∃ p ∈ rowRenamings,
    renameMask p target = target ∧ (∀ x ∈ start, renameMask p x ∈ start) ∧
      (renameMask p w = 16 ∨ renameMask p w = 499) := by
  decide +kernel

theorem excludes (andCase : scan 3 (16 :: start) = false)
    (orCase : scan 3 (499 :: start) = false) : ¬ Reaches 6 start := by
  intro h
  have fromHead (head : Nat) (bad : scan 3 (head :: start) = false)
      (fits : Reaches 5 (head :: start)) : False := by
    have checked := scan_complete 3 (head :: start) fits
    rw [bad] at checked
    exact Bool.noConfusion checked
  rcases h with postpone | ⟨w, hw, uses⟩
  · exact fromHead 16 andCase (reaches_subset (fun _ => List.mem_cons_of_mem 16) postpone)
  · obtain ⟨p, _, targetFixed, inputsFixed, firstChoice⟩ := canonical_first w hw
    have renamed := reaches_rename (renameMask p) (rename_and p) (rename_or p) targetFixed uses
    have lifting (head : Nat) (eq : renameMask p w = head) : Reaches 5 (head :: start) := by
      apply reaches_subset ?_ renamed
      intro v hv
      change v ∈ renameMask p w :: start.map (renameMask p) at hv
      rcases List.mem_cons.mp hv with hv | hv
      · exact List.mem_cons.mpr (Or.inl (hv.trans eq))
      · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
        exact List.mem_cons_of_mem _ (inputsFixed u hu)
    exact firstChoice.elim (fun eq => fromHead 16 andCase (lifting 16 eq))
      (fun eq => fromHead 499 orCase (lifting 499 eq))

def andChoices : List Nat := [32, 64, 128, 256, 499, 512, 628, 757, 886, 920, 953, 986, 1004]
theorem andChoicesComplete : ∀ w ∈ novel (16 :: start),
    w ∈ andChoices := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem andShard0 : scan 2 (32 :: 16 :: start) = false := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem andShard1 : scan 2 (64 :: 16 :: start) = false := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem andShard2 : scan 2 (128 :: 16 :: start) = false := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem andShard3 : scan 2 (256 :: 16 :: start) = false := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem andShard4 : scan 2 (499 :: 16 :: start) = false := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem andShard5 : scan 2 (512 :: 16 :: start) = false := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem andShard6 : scan 2 (628 :: 16 :: start) = false := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem andShard7 : scan 2 (757 :: 16 :: start) = false := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem andShard8 : scan 2 (886 :: 16 :: start) = false := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem andShard9 : scan 2 (920 :: 16 :: start) = false := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem andShard10 : scan 2 (953 :: 16 :: start) = false := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem andShard11 : scan 2 (986 :: 16 :: start) = false := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem andShard12 : scan 2 (1004 :: 16 :: start) = false := by
  decide +kernel

theorem andExcluded : scan 3 (16 :: start) = false := by
  have close : closeTwo (16 :: start) = false := by decide +kernel
  change (closeTwo (16 :: start) ||
    (novel (16 :: start)).any (fun w => scan 2 (w :: 16 :: start))) = false
  rw [close, Bool.false_or]
  apply List.any_eq_false.mpr
  intro w hw hwHit
  have hwCase := andChoicesComplete w hw
  simp only [andChoices, List.mem_cons, List.not_mem_nil, or_false] at hwCase
  rcases hwCase with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Bool.noConfusion (andShard0.symm.trans hwHit)
  · exact Bool.noConfusion (andShard1.symm.trans hwHit)
  · exact Bool.noConfusion (andShard2.symm.trans hwHit)
  · exact Bool.noConfusion (andShard3.symm.trans hwHit)
  · exact Bool.noConfusion (andShard4.symm.trans hwHit)
  · exact Bool.noConfusion (andShard5.symm.trans hwHit)
  · exact Bool.noConfusion (andShard6.symm.trans hwHit)
  · exact Bool.noConfusion (andShard7.symm.trans hwHit)
  · exact Bool.noConfusion (andShard8.symm.trans hwHit)
  · exact Bool.noConfusion (andShard9.symm.trans hwHit)
  · exact Bool.noConfusion (andShard10.symm.trans hwHit)
  · exact Bool.noConfusion (andShard11.symm.trans hwHit)
  · exact Bool.noConfusion (andShard12.symm.trans hwHit)

def orChoices : List Nat := [16, 32, 64, 96, 128, 256, 384, 512, 757, 886, 953, 986, 1004, 1015, 1019]
theorem orChoicesComplete : ∀ w ∈ novel (499 :: start),
    w ∈ orChoices := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem orShard0 : scan 2 (16 :: 499 :: start) = false := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem orShard1 : scan 2 (32 :: 499 :: start) = false := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem orShard2 : scan 2 (64 :: 499 :: start) = false := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem orShard3 : scan 2 (96 :: 499 :: start) = false := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem orShard4 : scan 2 (128 :: 499 :: start) = false := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem orShard5 : scan 2 (256 :: 499 :: start) = false := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem orShard6 : scan 2 (384 :: 499 :: start) = false := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem orShard7 : scan 2 (512 :: 499 :: start) = false := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem orShard8 : scan 2 (757 :: 499 :: start) = false := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem orShard9 : scan 2 (886 :: 499 :: start) = false := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem orShard10 : scan 2 (953 :: 499 :: start) = false := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem orShard11 : scan 2 (986 :: 499 :: start) = false := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem orShard12 : scan 2 (1004 :: 499 :: start) = false := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem orShard13 : scan 2 (1015 :: 499 :: start) = false := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem orShard14 : scan 2 (1019 :: 499 :: start) = false := by
  decide +kernel

theorem orExcluded : scan 3 (499 :: start) = false := by
  have close : closeTwo (499 :: start) = false := by decide +kernel
  change (closeTwo (499 :: start) ||
    (novel (499 :: start)).any (fun w => scan 2 (w :: 499 :: start))) = false
  rw [close, Bool.false_or]
  apply List.any_eq_false.mpr
  intro w hw hwHit
  have hwCase := orChoicesComplete w hw
  simp only [orChoices, List.mem_cons, List.not_mem_nil, or_false] at hwCase
  rcases hwCase with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Bool.noConfusion (orShard0.symm.trans hwHit)
  · exact Bool.noConfusion (orShard1.symm.trans hwHit)
  · exact Bool.noConfusion (orShard2.symm.trans hwHit)
  · exact Bool.noConfusion (orShard3.symm.trans hwHit)
  · exact Bool.noConfusion (orShard4.symm.trans hwHit)
  · exact Bool.noConfusion (orShard5.symm.trans hwHit)
  · exact Bool.noConfusion (orShard6.symm.trans hwHit)
  · exact Bool.noConfusion (orShard7.symm.trans hwHit)
  · exact Bool.noConfusion (orShard8.symm.trans hwHit)
  · exact Bool.noConfusion (orShard9.symm.trans hwHit)
  · exact Bool.noConfusion (orShard10.symm.trans hwHit)
  · exact Bool.noConfusion (orShard11.symm.trans hwHit)
  · exact Bool.noConfusion (orShard12.symm.trans hwHit)
  · exact Bool.noConfusion (orShard13.symm.trans hwHit)
  · exact Bool.noConfusion (orShard14.symm.trans hwHit)
end PEqualNP.Outside.L_meta_61121

theorem PEqualNP.Outside.L_meta_61121 : (¬ (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ 6 ∧ ∀ i j : Fin 5, C.eval (List.ofFn fun k : Fin 5 => decide (k = i ∨ k = j)) = (8590 : ℕ).testBit (5 * min i.val j.val + max i.val j.val))) := by
  rintro ⟨C, mono, small, agrees⟩
  exact PEqualNP.Outside.L_meta_61121.exactLower
    (PEqualNP.Outside.L_meta_61121.excludes PEqualNP.Outside.L_meta_61121.andExcluded
      PEqualNP.Outside.L_meta_61121.orExcluded) C mono small agrees
