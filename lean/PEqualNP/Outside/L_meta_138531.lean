import Mathlib.Data.Fin.VecNotation
import PEqualNP.Defs
import Mathlib.Tactic.Push

namespace PEqualNP.Outside.L_meta_138531.Saturation

open PEqualNP.AndCount

def joined : List Nat → Nat
  | [] => 0
  | w :: rest => w ||| joined rest

theorem bit_joined (bank : List Nat) (i : Nat) :
    (joined bank).testBit i = true ↔ ∃ w ∈ bank, w.testBit i = true := by
  induction bank with
  | nil => simp [joined]
  | cons w rest ih =>
    simp only [joined, Nat.testBit_or, Bool.or_eq_true_iff, ih]
    constructor
    · rintro (hw | ⟨z, hz, hz'⟩)
      · exact ⟨w, List.mem_cons_self, hw⟩
      · exact ⟨z, List.mem_cons_of_mem _ hz, hz'⟩
    · rintro ⟨z, hz, hz'⟩
      rcases List.mem_cons.mp hz with rfl | hz
      · exact .inl hz'
      · exact .inr ⟨z, hz, hz'⟩

def side (bank : List Nat) (blocked : Nat) : Nat :=
  joined (bank.filter fun w => decide (w &&& blocked = 0))

theorem bit_side (bank : List Nat) (blocked i : Nat) :
    (side bank blocked).testBit i = true ↔
      ∃ w ∈ bank, w &&& blocked = 0 ∧ w.testBit i = true := by
  simp [side, bit_joined, List.mem_filter, and_assoc]

theorem disjoint_iff (x y : Nat) : x &&& y = 0 ↔
    ∀ i, y.testBit i = true → x.testBit i = false := by
  constructor
  · intro h i hi
    have hb := congrArg (fun z : Nat => z.testBit i) h
    simpa [hi] using hb
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    cases hi : y.testBit i with
    | false => simp [hi]
    | true => simp [hi, h i hi]

theorem encode (f : Nat → Bool) (n : Nat) :
    ∃ b < 2 ^ n, ∀ i < n, b.testBit i = f i := by
  induction n with
  | zero => exact ⟨0, by decide, fun i h => (Nat.not_lt_zero i h).elim⟩
  | succ n ih =>
    obtain ⟨b, hb, hbit⟩ := ih
    let c := if f n then 2 ^ n + b else b
    have hlt : c < 2 ^ (n + 1) := by
      simp only [c, Nat.pow_succ]
      split <;> omega
    refine ⟨c, hlt, ?_⟩
    intro i hi
    by_cases he : i = n
    · subst i
      cases hf : f n <;> simp [c, hf, Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hb]
    · have hsmall : i < n := by omega
      cases hf : f n <;> simp [c, hf, Nat.testBit_two_pow_add_gt hsmall, hbit i hsmall]

structure Approx (d n w : Nat) (f : Nat → Bool) : Prop where
  neg : ∀ i < d, w.testBit i = true → f i = true
  pos : ∀ i, d ≤ i → i < n → f i = true → w.testBit i = true

theorem and_approx {d n a b : Nat} {f g : Nat → Bool}
    (ha : Approx d n a f) (hb : Approx d n b g) :
    Approx d n (a &&& b) (fun i => f i && g i) := by
  constructor
  · intro i hi hh
    obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp (by simpa using hh)
    simp [ha.neg i hi h₁, hb.neg i hi h₂]
  · intro i hd hn hh
    obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp hh
    simp [ha.pos i hd hn h₁, hb.pos i hd hn h₂]

theorem side_approx {d n : Nat} (_hdn : d ≤ n) (bank : List Nat) (f : Nat → Bool)
    (hcover : ∀ i < n, d ≤ i → f i = true → ∃ w ∈ bank, w.testBit i = true ∧
      ∀ j < d, f j = false → w.testBit j = false) :
    ∃ b < 2 ^ d, Approx d n (side bank b) f := by
  obtain ⟨b, hb, hbit⟩ := encode (fun j => !f j) d
  refine ⟨b, hb, ⟨?_, ?_⟩⟩
  · intro i hi hs
    rcases (bit_side bank b i).1 hs with ⟨w, _, hw, hv⟩
    cases hf : f i with
    | true => rfl
    | false =>
      have hbi : b.testBit i = true := by simp [hbit i hi, hf]
      rw [(disjoint_iff w b).1 hw i hbi] at hv
      contradiction
  · intro i hd hi hf
    obtain ⟨w, hm, hv, hw⟩ := hcover i hi hd hf
    apply (bit_side bank b i).2
    refine ⟨w, hm, (disjoint_iff w b).2 ?_, hv⟩
    intro j hj
    have hsmall : j < d := by
      by_contra ht
      have ht' : 2 ^ d ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) (by omega)
      rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hb ht')] at hj
      contradiction
    have hf' : f j = false := by
      rw [hbit j hsmall] at hj
      simpa using hj
    exact hw j hsmall hf'

theorem side_exact_neg {d n : Nat} (hdn : d ≤ n) (bank : List Nat) (f : Nat → Bool)
    (hcover : ∀ i < n, f i = true → ∃ w ∈ bank, w.testBit i = true ∧
      ∀ j < d, f j = false → w.testBit j = false) :
    ∃ b < 2 ^ d, (∀ i < d, (side bank b).testBit i = f i) ∧
      (∀ i, d ≤ i → i < n → f i = true → (side bank b).testBit i = true) := by
  obtain ⟨b, hb, hbit⟩ := encode (fun j => !f j) d
  have forward (i : Nat) (hi : i < n) (hf : f i = true) :
      (side bank b).testBit i = true := by
    obtain ⟨w, hm, hv, hw⟩ := hcover i hi hf
    apply (bit_side bank b i).2
    refine ⟨w, hm, (disjoint_iff w b).2 ?_, hv⟩
    intro j hj
    have hsmall : j < d := by
      by_contra ht
      have ht' : 2 ^ d ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) (by omega)
      rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hb ht')] at hj
      contradiction
    rw [hbit j hsmall] at hj
    exact hw j hsmall (by simpa using hj)
  refine ⟨b, hb, ⟨?_, fun i _ hi hf => forward i hi hf⟩⟩
  intro i hi
  cases hf : f i with
  | true => exact forward i (Nat.lt_of_lt_of_le hi hdn) hf
  | false =>
    apply Bool.eq_false_of_ne_true
    intro hs
    obtain ⟨w, _, hw, hv⟩ := (bit_side bank b i).1 hs
    have hbi : b.testBit i = true := by simp [hbit i hi, hf]
    rw [(disjoint_iff w b).1 hw i hbi] at hv
    contradiction

def dominates (neg a b : Nat) : Bool :=
  decide ((a ^^^ neg) &&& (b ^^^ neg) = a ^^^ neg)

theorem dominates_trans {neg a b c : Nat} (hab : dominates neg a b = true)
    (hbc : dominates neg b c = true) : dominates neg a c = true := by
  simp only [dominates, decide_eq_true_eq] at hab hbc ⊢
  calc
    (a ^^^ neg) &&& (c ^^^ neg) = ((a ^^^ neg) &&& (b ^^^ neg)) &&& (c ^^^ neg) := by rw [hab]
    _ = (a ^^^ neg) &&& ((b ^^^ neg) &&& (c ^^^ neg)) := by rw [Nat.and_assoc]
    _ = a ^^^ neg := by rw [hbc, hab]

theorem dominates_approx {d n a b : Nat} {f : Nat → Bool}
    (hab : dominates (2 ^ d - 1) a b = true) (ha : Approx d n a f) : Approx d n b f := by
  have h := of_decide_eq_true hab
  have bit (i : Nat) := congrArg (fun x : Nat => x.testBit i) h
  constructor
  · intro i hi hb
    have ha' : a.testBit i = true := by
      have e := bit i
      cases eq : a.testBit i <;> simp [Nat.testBit_xor, eq, hb, hi] at e ⊢
    exact ha.neg i hi ha'
  · intro i hd hi hf
    have e := bit i
    have ha' := ha.pos i hd hi hf
    simpa [Nat.testBit_xor, not_lt.mpr hd, ha'] using e

def keep (neg : Nat) (bank : List Nat) (x : Nat) : List Nat :=
  if bank.any (dominates neg x) then bank
  else x :: bank.filter fun w => !dominates neg w x

def frontier (neg : Nat) (bank : List Nat) : List Nat := bank.foldl (keep neg) []

theorem keep_covers {neg x : Nat} (bank : List Nat) (y : Nat) (hy : y ∈ x :: bank) :
    ∃ z ∈ keep neg bank x, dominates neg y z = true := by
  unfold keep
  split
  · rename_i h
    rcases List.mem_cons.mp hy with rfl | hy
    · exact List.any_eq_true.mp h
    · exact ⟨y, hy, by simp [dominates]⟩
  · rcases List.mem_cons.mp hy with rfl | hy
    · exact ⟨y, List.mem_cons_self, by simp [dominates]⟩
    · by_cases h : dominates neg y x = true
      · exact ⟨x, List.mem_cons_self, h⟩
      · exact ⟨y, List.mem_cons_of_mem _ (by simp [hy, h]), by simp [dominates]⟩

theorem frontier_covers {neg x : Nat} (bank : List Nat) (hx : x ∈ bank) :
    ∃ y ∈ frontier neg bank, dominates neg x y = true := by
  have step (items : List Nat) : ∀ acc a, a ∈ items ++ acc →
      ∃ y ∈ items.foldl (keep neg) acc, dominates neg a y = true := by
    induction items with
    | nil =>
      intro acc a ha
      exact ⟨a, ha, by simp [dominates]⟩
    | cons hd tl ih =>
      intro acc a ha
      have ha' : a ∈ tl ∨ a ∈ hd :: acc := by
        simpa [List.mem_append, or_comm, or_left_comm, or_assoc] using ha
      rcases ha' with h | h
      · exact ih (keep neg acc hd) a (List.mem_append_left _ h)
      · obtain ⟨y, hy, hxy⟩ := keep_covers acc a h
        obtain ⟨z, hz, hyz⟩ := ih (keep neg acc hd) y (List.mem_append_right _ hy)
        exact ⟨z, hz, dominates_trans hxy hyz⟩
  exact step bank [] x (List.mem_append_left _ hx)

def allSides (d : Nat) (bank : List Nat) : List Nat :=
  ((List.range (2 ^ d)).map (side bank)).eraseDups

def advance (d : Nat) (bank : List Nat) : List Nat :=
  let sides := allSides d bank
  frontier (2 ^ d - 1) ((sides.flatMap fun a => sides.map (a &&& ·)).eraseDups)

def good (d : Nat) (bank : List Nat) : Nat :=
  joined (bank.filter fun w => decide (w &&& (2 ^ d - 1) = 0))

def done (d n : Nat) (bank : List Nat) : Bool :=
  (List.range n).all fun i => decide (i < d) || (good d bank).testBit i

def finish (d n : Nat) (bank : List Nat) : Bool :=
  done d n bank || (List.range (2 ^ d)).any fun b =>
    done d n ((side bank b &&& side bank (b ^^^ (2 ^ d - 1))) :: bank)

def search (d n : Nat) : Nat → List Nat → Bool
  | 0, bank => done d n bank
  | 1, bank => finish d n bank
  | k + 2, bank => done d n bank || (advance d bank).any fun w => search d n (k + 1) (w :: bank)

abbrev SideCover (d n : Nat) (bank : List Nat) (f : Nat → Bool) : Prop :=
  ∀ i < n, d ≤ i → f i = true → ∃ w ∈ bank, w.testBit i = true ∧
    ∀ j < d, f j = false → w.testBit j = false

theorem advance_approx {d n : Nat} (hdn : d ≤ n) {bank : List Nat} {f g : Nat → Bool}
    (hf : SideCover d n bank f) (hg : SideCover d n bank g) :
    ∃ w ∈ advance d bank, Approx d n w (fun i => f i && g i) := by
  obtain ⟨bf, hbf, hf'⟩ := side_approx hdn bank f hf
  obtain ⟨bg, hbg, hg'⟩ := side_approx hdn bank g hg
  have ha : side bank bf ∈ allSides d bank := by
    simp only [allSides, List.mem_eraseDups, List.mem_map, List.mem_range]
    exact ⟨bf, hbf, rfl⟩
  have hb : side bank bg ∈ allSides d bank := by
    simp only [allSides, List.mem_eraseDups, List.mem_map, List.mem_range]
    exact ⟨bg, hbg, rfl⟩
  have hh : side bank bf &&& side bank bg ∈
      (((allSides d bank).flatMap fun a => (allSides d bank).map (a &&& ·))).eraseDups := by
    simp only [List.mem_eraseDups, List.mem_flatMap, List.mem_map]
    exact ⟨_, ha, _, hb, rfl⟩
  obtain ⟨w, hw, hd⟩ := frontier_covers _ hh
  exact ⟨w, hw, dominates_approx hd (and_approx hf' hg')⟩

theorem side_congr' {n k : Nat} (U B : Finset (Fin n)) (F : Finset (Fin k))
    (i : Fin k) (v w : Fin k → Bool) (h : ∀ j, j < i → v j = w j) :
    AndCountCircuit.sideTrue U B F i v = AndCountCircuit.sideTrue U B F i w := by
  unfold AndCountCircuit.sideTrue
  apply decide_eq_decide.mpr
  constructor
  · intro hm
    rcases hm with hm | ⟨j, hj, hj', hv⟩
    · exact .inl hm
    · exact .inr ⟨j, hj, hj', (h j hj').symm.trans hv⟩
  · intro hm
    rcases hm with hm | ⟨j, hj, hj', hw⟩
    · exact .inl hm
    · exact .inr ⟨j, hj, hj', (h j hj').trans hw⟩

theorem fuel_eq {n : Nat} (C : AndCountCircuit n) (U : Finset (Fin n)) (i : Fin C.size)
    {a b : Nat} (ha : i.val < a) (hb : i.val < b) :
    C.gateValFuel U a i = C.gateValFuel U b i := by
  have all : ∀ k : Nat, ∀ (i : Fin C.size) (a b : Nat), i.val = k →
      k < a → k < b → C.gateValFuel U a i = C.gateValFuel U b i := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro i a b hi ha hb
      cases a with
      | zero => omega
      | succ a =>
        cases b with
        | zero => omega
        | succ b =>
          simp only [AndCountCircuit.gateValFuel]
          have hsmall (j : Fin C.size) (hj : j < i) :
              C.gateValFuel U a j = C.gateValFuel U b j := by
            change j.val < i.val at hj
            exact ih j.val (by omega) j a b rfl (by omega) (by omega)
          rw [side_congr' _ _ _ _ _ _ hsmall, side_congr' _ _ _ _ _ _ hsmall]
  exact all i.val i a b rfl ha hb

def oldSide {v : Nat} (C : AndCountCircuit v) (B : Finset (Fin v)) (F : Finset (Fin C.size))
    (i : Fin C.size) (U : Finset (Fin v)) : Bool :=
  AndCountCircuit.sideTrue U B F i (C.gateVal U)

theorem gate_eq {v : Nat} (C : AndCountCircuit v) (U : Finset (Fin v)) (i : Fin C.size) :
    C.gateVal U i = (oldSide C (C.leftVars i) (C.leftGates i) i U &&
      oldSide C (C.rightVars i) (C.rightGates i) i U) := by
  have hs : C.size = (C.size - 1) + 1 := by have hi := i.isLt; omega
  conv_lhs => unfold AndCountCircuit.gateVal; rw [hs]
  simp only [AndCountCircuit.gateValFuel, oldSide]
  have he (j : Fin C.size) (hj : j < i) : C.gateValFuel U (C.size - 1) j = C.gateVal U j := by
    change j.val < i.val at hj
    have hi := i.isLt
    exact fuel_eq C U j (by omega) j.isLt
  rw [side_congr' _ _ _ _ _ _ he, side_congr' _ _ _ _ _ _ he]

abbrev Raw {v : Nat} (sample : Nat → Finset (Fin v)) (d n : Nat) (bank : List Nat) : Prop :=
  ∀ i : Fin v, ∃ w ∈ bank, Approx d n w (fun j => decide (i ∈ sample j))

abbrev Prior {v : Nat} (C : AndCountCircuit v) (sample : Nat → Finset (Fin v))
    (d n : Nat) (bank : List Nat) (k : Nat) : Prop :=
  ∀ i : Fin C.size, i.val < k → ∃ w ∈ bank, Approx d n w (fun j => C.gateVal (sample j) i)

theorem covers_old_side {v d n : Nat} (_hdn : d ≤ n) (C : AndCountCircuit v)
    (sample : Nat → Finset (Fin v)) (bank : List Nat) (raw : Raw sample d n bank)
    (i : Fin C.size) (prior : Prior C sample d n bank i.val)
    (B : Finset (Fin v)) (F : Finset (Fin C.size)) :
    SideCover d n bank (fun j => oldSide C B F i (sample j)) := by
  intro j hj hd h
  have ht : (∃ a ∈ B, a ∈ sample j) ∨ ∃ a ∈ F, a < i ∧ C.gateVal (sample j) a = true :=
    of_decide_eq_true h
  rcases ht with ⟨a, ha, haj⟩ | ⟨a, ha, hai, haj⟩
  · obtain ⟨w, hw, hw'⟩ := raw a
    refine ⟨w, hw, hw'.pos j hd hj (by simp [haj]), ?_⟩
    · intro k hk hfk
      apply Bool.eq_false_of_ne_true
      intro hv
      have hmem : a ∈ sample k := by simpa using hw'.neg k hk hv
      have hbad : oldSide C B F i (sample k) = true := by
        exact decide_eq_true (.inl ⟨a, ha, hmem⟩)
      change oldSide C B F i (sample k) = false at hfk
      rw [hfk] at hbad
      contradiction
  · obtain ⟨w, hw, hw'⟩ := prior a hai
    refine ⟨w, hw, hw'.pos j hd hj haj, ?_⟩
    · intro k hk hfk
      apply Bool.eq_false_of_ne_true
      intro hv
      have hbad : oldSide C B F i (sample k) = true := by
        exact decide_eq_true (.inr ⟨a, ha, hai, hw'.neg k hk hv⟩)
      change oldSide C B F i (sample k) = false at hfk
      rw [hfk] at hbad
      contradiction

theorem side_pos {d n b : Nat} {bank : List Nat} {f : Nat → Bool}
    (hb : b < 2 ^ d) (blocks : ∀ i < d, b.testBit i = true → f i = false)
    (cover : SideCover d n bank f) :
    ∀ i, d ≤ i → i < n → f i = true → (side bank b).testBit i = true := by
  intro i hd hn hf
  obtain ⟨w, hw, hv, hz⟩ := cover i hn hd hf
  apply (bit_side bank b i).2
  refine ⟨w, hw, (disjoint_iff w b).2 ?_, hv⟩
  intro j hj
  have hd' : j < d := by
    by_contra ht
    have hpow : 2 ^ d ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hb hpow)] at hj
    contradiction
  exact hz j hd' (blocks j hd' hj)

theorem complementary_approx {d n : Nat} {bank : List Nat} {f g : Nat → Bool}
    (hf : SideCover d n bank f) (hg : SideCover d n bank g)
    (hs : ∀ i < d, (f i && g i) = false) :
    ∃ b < 2 ^ d, Approx d n (side bank b &&& side bank (b ^^^ (2 ^ d - 1)))
      (fun i => f i && g i) := by
  obtain ⟨b, hb, hbit⟩ := encode (fun j => !f j) d
  let c := b ^^^ (2 ^ d - 1)
  have hcbits (i : Nat) (hi : i < d) : c.testBit i = f i := by
    cases h : f i <;> simp [c, Nat.testBit_xor, hbit i hi, hi, h]
  have hc : c < 2 ^ d := by
    have hx : c &&& (2 ^ d - 1) = c := by
      apply Nat.eq_of_testBit_eq
      intro i
      by_cases hi : i < d
      · simp [hi]
      · have hpow : 2 ^ d ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
        simp [c, Nat.testBit_xor, hi, Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hb hpow)]
    have hpos := Nat.two_pow_pos d
    calc
      c = c &&& (2 ^ d - 1) := hx.symm
      _ ≤ 2 ^ d - 1 := Nat.and_le_right
      _ < 2 ^ d := by omega
  refine ⟨b, hb, ⟨?_, ?_⟩⟩
  · intro j hd h
    obtain ⟨hl, hr⟩ := Bool.and_eq_true_iff.mp (by simpa using h)
    have blocked (u : Nat) (hu : u.testBit j = true) : (side bank u).testBit j ≠ true := by
      intro hv
      obtain ⟨w, _, hw, hw'⟩ := (bit_side bank u j).1 hv
      rw [(disjoint_iff w u).1 hw j hu] at hw'
      contradiction
    cases hfj : f j with
    | false => exact (blocked b (by simp [hbit j hd, hfj]) hl).elim
    | true => exact (blocked c ((hcbits j hd).trans hfj) hr).elim
  · intro j hd hn h
    obtain ⟨hl, hr⟩ := Bool.and_eq_true_iff.mp h
    have bl (i : Nat) (hi : i < d) (ht : b.testBit i = true) : f i = false := by
      rw [hbit i hi] at ht
      simpa using ht
    have br (i : Nat) (hi : i < d) (ht : c.testBit i = true) : g i = false := by
      have hfi := (hcbits i hi).symm.trans ht
      simpa [hfi] using hs i hi
    change (side bank b &&& side bank c).testBit j = true
    rw [Nat.testBit_and, side_pos hb bl hf j hd hn hl, side_pos hc br hg j hd hn hr]
    rfl

theorem done_of_outputs {v d n : Nat} (C : AndCountCircuit v)
    (sample : Nat → Finset (Fin v)) (bank : List Nat) (raw : Raw sample d n bank)
    (rep : ∀ i ∈ C.outGates, ∃ w ∈ bank, Approx d n w (fun j => C.gateVal (sample j) i))
    (neg : ∀ i < d, C.eval (sample i) = false)
    (pos : ∀ i, d ≤ i → i < n → C.eval (sample i) = true) : done d n bank = true := by
  apply List.all_eq_true.mpr
  intro i hi
  have hn := List.mem_range.mp hi
  by_cases hd : i < d
  · simp [hd]
  simp only [hd, decide_false, Bool.false_or]
  have lift (f : Nat → Bool) (w : Nat) (hw : w ∈ bank) (ha : Approx d n w f)
      (hs : ∀ j < d, f j = false) (hf : f i = true) : (good d bank).testBit i = true := by
    apply (bit_joined _ _).2
    refine ⟨w, List.mem_filter.mpr ⟨hw, decide_eq_true ?_⟩, ha.pos i (by omega) hn hf⟩
    apply (disjoint_iff w (2 ^ d - 1)).2
    intro j hj
    have hsmall : j < d := by simpa using hj
    apply Bool.eq_false_of_ne_true
    intro htrue
    have hold := ha.neg j hsmall htrue
    rw [hs j hsmall] at hold
    contradiction
  have hor : (∃ a ∈ C.outVars, a ∈ sample i) ∨ ∃ a ∈ C.outGates, C.gateVal (sample i) a = true :=
    of_decide_eq_true (pos i (by omega) hn)
  rcases hor with ⟨a, ha, hai⟩ | ⟨a, ha, hai⟩
  · obtain ⟨w, hw, approx⟩ := raw a
    apply lift _ w hw approx ?_ (by simp [hai])
    intro j hj
    apply Bool.eq_false_of_ne_true
    intro hjv
    have hm : a ∈ sample j := of_decide_eq_true hjv
    have ht : C.eval (sample j) = true := decide_eq_true (.inl ⟨a, ha, hm⟩)
    rw [neg j hj] at ht
    contradiction
  · obtain ⟨w, hw, approx⟩ := rep a ha
    apply lift _ w hw approx ?_ hai
    intro j hj
    apply Bool.eq_false_of_ne_true
    intro hjg
    have ht : C.eval (sample j) = true := decide_eq_true (.inr ⟨a, ha, hjg⟩)
    rw [neg j hj] at ht
    contradiction

theorem complete {v d n : Nat} (C : AndCountCircuit v) (sample : Nat → Finset (Fin v))
    (hdn : d ≤ n) (neg : ∀ i < d, C.eval (sample i) = false)
    (pos : ∀ i, d ≤ i → i < n → C.eval (sample i) = true)
    (remaining m : Nat) (bank : List Nat) (sz : C.size ≤ m + remaining)
    (raw : Raw sample d n bank) (prior : Prior C sample d n bank m) :
    search d n remaining bank = true := by
  induction remaining generalizing m bank with
  | zero =>
    exact done_of_outputs C sample bank raw (fun i _ => prior i (by have hi := i.isLt; omega)) neg pos
  | succ k ih =>
    cases k with
    | zero =>
      change finish d n bank = true
      by_cases hall : ∀ i ∈ C.outGates, i.val < m
      · have ht := done_of_outputs C sample bank raw (fun i hi => prior i (hall i hi)) neg pos
        simp [finish, ht]
      · push Not at hall
        obtain ⟨i, his, him⟩ := hall
        have im : i.val = m := by have hi := i.isLt; omega
        have oldprior : Prior C sample d n bank i.val := by simpa [im] using prior
        have hl := covers_old_side hdn C sample bank raw i oldprior (C.leftVars i) (C.leftGates i)
        have hr := covers_old_side hdn C sample bank raw i oldprior (C.rightVars i) (C.rightGates i)
        have hsz : ∀ j < d, (oldSide C (C.leftVars i) (C.leftGates i) i (sample j) &&
            oldSide C (C.rightVars i) (C.rightGates i) i (sample j)) = false := by
          intro j hj
          rw [← gate_eq]
          apply Bool.eq_false_of_ne_true
          intro ht
          have htrue : C.eval (sample j) = true := decide_eq_true (.inr ⟨i, his, ht⟩)
          rw [neg j hj] at htrue
          contradiction
        obtain ⟨b, hb, happrox⟩ := complementary_approx hl hr hsz
        let w := side bank b &&& side bank (b ^^^ (2 ^ d - 1))
        have hw : Approx d n w (fun j => C.gateVal (sample j) i) := by
          simpa only [w, gate_eq] using happrox
        have hraw : Raw sample d n (w :: bank) := fun j => by
          obtain ⟨y, hy, ha⟩ := raw j
          exact ⟨y, List.mem_cons_of_mem _ hy, ha⟩
        have hrep (j : Fin C.size) (_ : j ∈ C.outGates) :
            ∃ y ∈ w :: bank, Approx d n y (fun t => C.gateVal (sample t) j) := by
          by_cases hj : j.val < m
          · obtain ⟨y, hy, ha⟩ := prior j hj
            exact ⟨y, List.mem_cons_of_mem _ hy, ha⟩
          · have he : j = i := Fin.ext (by have hj' := j.isLt; omega)
            subst j
            exact ⟨w, List.mem_cons_self, hw⟩
        unfold finish
        apply Bool.or_eq_true_iff.2
        exact .inr (List.any_eq_true.2 ⟨b, List.mem_range.2 hb,
          done_of_outputs C sample _ hraw hrep neg pos⟩)
    | succ k =>
      change (done d n bank || (advance d bank).any (fun w => search d n (k+1) (w :: bank))) = true
      by_cases hsz : C.size ≤ m
      · apply Bool.or_eq_true_iff.2
        exact .inl (done_of_outputs C sample _ raw (fun i _ => prior i (by have hi := i.isLt; omega)) neg pos)
      · let i : Fin C.size := ⟨m, by omega⟩
        have hl := covers_old_side hdn C sample bank raw i prior (C.leftVars i) (C.leftGates i)
        have hr := covers_old_side hdn C sample bank raw i prior (C.rightVars i) (C.rightGates i)
        obtain ⟨w, hw, ha⟩ := advance_approx hdn hl hr
        have hw' : Approx d n w (fun j => C.gateVal (sample j) i) := by
          simpa only [gate_eq] using ha
        have hraw : Raw sample d n (w :: bank) := fun j => by
          obtain ⟨y, hy, ha⟩ := raw j
          exact ⟨y, List.mem_cons_of_mem _ hy, ha⟩
        have hprior : Prior C sample d n (w :: bank) (m+1) := by
          intro j hj
          by_cases hx : j.val < m
          · obtain ⟨y, hy, ha⟩ := prior j hx
            exact ⟨y, List.mem_cons_of_mem _ hy, ha⟩
          · have he : j = i := Fin.ext (by simp [i]; omega)
            subst j
            exact ⟨w, List.mem_cons_self, hw'⟩
        apply Bool.or_eq_true_iff.2
        exact .inr (List.any_eq_true.2 ⟨w, hw, ih (m+1) (w::bank) (by omega) hraw hprior⟩)

def positiveMask (d n : Nat) : Nat := (2 ^ n - 1) ^^^ (2 ^ d - 1)

def missing (d n already : Nat) : Nat :=
  positiveMask d n ^^^ (positiveMask d n &&& already)

theorem test_positiveMask {d n : Nat} (hdn : d ≤ n) (i : Nat) :
    (positiveMask d n).testBit i = decide (d ≤ i ∧ i < n) := by
  by_cases hd : d ≤ i
  · simp [positiveMask, Nat.testBit_xor, hd, not_lt.mpr hd]
  · have hi : i < d := by omega
    have hn : i < n := by omega
    simp [positiveMask, Nat.testBit_xor, hd, hi, hn]

theorem test_missing {d n : Nat} (hdn : d ≤ n) (word i : Nat) :
    (missing d n word).testBit i = (decide (d ≤ i ∧ i < n) && !word.testBit i) := by
  simp only [missing, Nat.testBit_xor, Nat.testBit_and, test_positiveMask hdn]
  cases h : decide (d ≤ i ∧ i < n) <;> cases hw : word.testBit i <;> rfl

theorem contains_bits (small large : Nat) : small &&& large = small ↔
    ∀ i, small.testBit i = true → large.testBit i = true := by
  constructor
  · intro h i hi
    have ec := congrArg (fun w : Nat => w.testBit i) h
    simpa [hi] using ec
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    cases hi : small.testBit i with
    | false => simp [hi]
    | true => simp [hi,h i hi]

theorem done_bits (d n : Nat) (bank : List Nat) : done d n bank = true ↔
    ∀ i, d ≤ i → i < n → (good d bank).testBit i = true := by
  constructor
  · intro h i hi hn
    have hi' := List.all_eq_true.mp h i (List.mem_range.mpr hn)
    simpa [not_lt.mpr hi] using hi'
  · intro h
    apply List.all_eq_true.mpr
    intro i hi
    by_cases hd : i < d
    · simp [hd]
    · simp [hd, h i (by omega) (List.mem_range.mp hi)]

theorem done_missing {d n : Nat} (hdn : d ≤ n) (bank : List Nat) :
    done d n bank = decide (missing d n (good d bank) = 0) := by
  apply Bool.eq_iff_iff.mpr
  rw [done_bits, decide_eq_true_eq]
  constructor
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    rw [test_missing hdn]
    by_cases hi : d ≤ i ∧ i < n
    · simp [hi, h i hi.1 hi.2]
    · simp [hi]
  · intro h i hd hn
    have z := congrArg (fun v : Nat => v.testBit i) h
    simpa [test_missing hdn, hd, hn] using z

theorem done_with_safe {d n : Nat} (hdn : d ≤ n) (bank : List Nat) (w : Nat)
    (safe : w &&& (2 ^ d - 1) = 0) :
    done d n (w :: bank) = decide (missing d n (good d bank) &&& w = missing d n (good d bank)) := by
  have hg : good d (w :: bank) = (w ||| good d bank) := by
    simp [good,List.filter,joined,safe]
  apply Bool.eq_iff_iff.mpr
  rw [done_bits, decide_eq_true_eq, contains_bits]
  constructor
  · intro h i hi
    have hb := (test_missing hdn (good d bank) i).symm.trans hi
    have hr : d ≤ i ∧ i < n := of_decide_eq_true (Bool.and_eq_true_iff.mp hb).1
    have hf : (good d bank).testBit i = false := by
      simpa [test_missing hdn, hr] using hi
    simpa [hg, hf] using h i hr.1 hr.2
  · intro h i hd hn
    rw [hg, Nat.testBit_or]
    cases hf : (good d bank).testBit i with
    | true => simp
    | false =>
      have hm : (missing d n (good d bank)).testBit i = true := by
        simp [test_missing hdn, hd, hn, hf]
      simp [h i hm]

def addSide (w blocked cached : Nat) : Nat :=
  if w &&& blocked = 0 then w ||| cached else cached

theorem side_cons_eq (w : Nat) (bank : List Nat) (blocked : Nat) :
    side (w :: bank) blocked = addSide w blocked (side bank blocked) := by
  by_cases h : w &&& blocked = 0 <;> simp [side,addSide,joined,List.filter,h]

theorem blocked_side_zero (bank : List Nat) (block i : Nat) (h : block.testBit i = true) :
    (side bank block).testBit i = false := by
  apply Bool.eq_false_of_ne_true
  intro ht
  obtain ⟨w,_,hw,hwt⟩ := (bit_side bank block i).mp ht
  rw [(disjoint_iff w block).mp hw i h] at hwt
  exact Bool.false_ne_true hwt

theorem complementary_safe (d : Nat) (bank : List Nat) (b : Nat) :
    (side bank b &&& side bank (b ^^^ (2 ^ d - 1))) &&& (2 ^ d - 1) = 0 := by
  apply (disjoint_iff _ _).mpr
  intro i hi
  have hd : i < d := by simpa using hi
  cases hb : b.testBit i with
  | true => simp [blocked_side_zero bank b i hb]
  | false =>
    have hc : (b ^^^ (2 ^ d - 1)).testBit i = true := by simp [Nat.testBit_xor,hb,hd]
    simp [blocked_side_zero bank _ _ hc]

def cachedSides (d : Nat) (base : List Nat) : List (Nat × Nat × Nat) :=
  (List.range (2 ^ d)).map fun b => (b,side base b,side base (b ^^^ (2 ^ d - 1)))

def fastFinish (d n : Nat) (base : List Nat) (rows : List (Nat × Nat × Nat)) (a b : Nat) : Bool :=
  let need := missing d n (good d (b :: a :: base))
  decide (need = 0) || rows.any (fun (block,left,right) =>
    let c := block ^^^ (2 ^ d - 1)
    let hit := addSide b block (addSide a block left) &&& addSide b c (addSide a c right)
    decide (need &&& hit = need))

theorem finish_eq_fast {d n : Nat} (hdn : d ≤ n) (base : List Nat) (a b : Nat) :
    finish d n (b :: a :: base) = fastFinish d n base (cachedSides d base) a b := by
  unfold finish fastFinish cachedSides
  dsimp only
  rw [List.any_map, done_missing hdn]
  apply congrArg (fun rest : Bool => decide (missing d n (good d (b :: a :: base)) = 0) || rest)
  apply congrArg ((List.range (2 ^ d)).any)
  funext block
  rw [done_with_safe hdn _ _ (complementary_safe d _ block)]
  simp only [side_cons_eq]
  rfl

def fastSearchTwo (d n : Nat) (base : List Nat) (a : Nat) : Bool :=
  let rows := cachedSides d base
  done d n (a :: base) || (advance d (a :: base)).any (fastFinish d n base rows a)

theorem search_two_eq_fast {d n : Nat} (hdn : d ≤ n) (base : List Nat) (a : Nat) :
    search d n 2 (a :: base) = fastSearchTwo d n base a := by
  simp only [search,fastSearchTwo,finish_eq_fast hdn]

end PEqualNP.Outside.L_meta_138531.Saturation

namespace PEqualNP.Outside.L_meta_138531_aux

open PEqualNP.AndCount
open PEqualNP.Outside.L_meta_138531.Saturation

private abbrev adj : Fin 8 → Fin 8 → Prop := fun a b => (a.val = 0 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 0) ∨ (a.val = 0 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 0) ∨ (a.val = 1 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 1) ∨ (a.val = 1 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 1) ∨ (a.val = 2 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 2) ∨ (a.val = 2 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 2) ∨ (a.val = 2 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 2) ∨ (a.val = 3 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 3) ∨ (a.val = 4 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 4) ∨ (a.val = 5 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 5) ∨ (a.val = 6 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 6)

private abbrev mis (I : Finset (Fin 8)) : Prop :=
  (∀ a ∈ I, ∀ b ∈ I, ¬ adj a b) ∧ (∀ u : Fin 8, u ∉ I → ∃ a ∈ I, adj u a)

private def samples : Fin 10 → Finset (Fin 8) := ![{0, 1, 2}, {1, 3, 4}, {0, 2, 5}, {0, 1, 6}, {0, 2, 7}, {0, 1, 3, 4}, {0, 1, 2, 5}, {0, 1, 2, 6}, {0, 1, 2, 7}, {0, 2, 5, 7}]

private def sample (i : Nat) : Finset (Fin 8) := if h : i < 10 then samples ⟨i,h⟩ else ∅

private def ext : Fin 5 → Finset (Fin 8) × Fin 8 := ![({1, 3, 4}, 0), ({0, 1, 2}, 5), ({0, 1, 2}, 6), ({0, 1, 2}, 7), ({0, 2, 5}, 7)]

private def code : Fin 8 → Nat := ![1021, 491, 981, 34, 34, 580, 136, 784]

private def bank : List Nat := List.ofFn code

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 8192 in
private theorem negatives : ∀ i : Fin 5, mis (sample i.val) := by decide +kernel

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 8192 in
private theorem extensions : ∀ i : Fin 5,
    mis (ext i).1 ∧ (ext i).2 ∉ (ext i).1 ∧ insert (ext i).2 (ext i).1 = sample (5+i.val) := by
  decide +kernel

private theorem bits : ∀ (i : Fin 10) (v : Fin 8),
    (code v).testBit i.val = decide (v ∈ sample i.val) := by decide +kernel

private theorem raw : Raw sample 5 10 bank := by
  intro v
  refine ⟨code v, List.mem_ofFn.mpr ⟨v,rfl⟩, ⟨?_, ?_⟩⟩
  · intro j hj h
    have eq := bits ⟨j, by omega⟩ v
    exact eq.symm.trans h
  · intro j _ hj h
    have eq := bits ⟨j, hj⟩ v
    exact eq.trans h

private def leads : List Nat := [32, 128, 162, 168, 320, 354, 449, 456, 483, 489, 490, 576, 610, 612, 708, 712, 742, 746, 748, 768, 802, 816, 836, 848, 870, 882, 884, 904, 912, 938, 946, 952, 965, 972, 977, 980, 984, 999, 1003, 1005, 1006, 1011, 1013, 1014, 1017, 1018, 1020]

set_option maxRecDepth 8192 in
private theorem leads_cover : (advance 5 bank).all (fun w => decide (w ∈ leads)) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case_32 : search 5 10 2 (32 :: bank) = false := by
  rw [search_two_eq_fast (by decide : 5 ≤ 10) bank 32]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case_128 : search 5 10 2 (128 :: bank) = false := by
  rw [search_two_eq_fast (by decide : 5 ≤ 10) bank 128]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case_162 : search 5 10 2 (162 :: bank) = false := by
  rw [search_two_eq_fast (by decide : 5 ≤ 10) bank 162]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case_168 : search 5 10 2 (168 :: bank) = false := by
  rw [search_two_eq_fast (by decide : 5 ≤ 10) bank 168]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case_320 : search 5 10 2 (320 :: bank) = false := by
  rw [search_two_eq_fast (by decide : 5 ≤ 10) bank 320]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case_354 : search 5 10 2 (354 :: bank) = false := by
  rw [search_two_eq_fast (by decide : 5 ≤ 10) bank 354]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case_449 : search 5 10 2 (449 :: bank) = false := by
  rw [search_two_eq_fast (by decide : 5 ≤ 10) bank 449]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case_456 : search 5 10 2 (456 :: bank) = false := by
  rw [search_two_eq_fast (by decide : 5 ≤ 10) bank 456]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case_483 : search 5 10 2 (483 :: bank) = false := by
  rw [search_two_eq_fast (by decide : 5 ≤ 10) bank 483]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case_489 : search 5 10 2 (489 :: bank) = false := by
  rw [search_two_eq_fast (by decide : 5 ≤ 10) bank 489]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case_490 : search 5 10 2 (490 :: bank) = false := by
  rw [search_two_eq_fast (by decide : 5 ≤ 10) bank 490]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case_576 : search 5 10 2 (576 :: bank) = false := by
  rw [search_two_eq_fast (by decide : 5 ≤ 10) bank 576]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case_610 : search 5 10 2 (610 :: bank) = false := by
  rw [search_two_eq_fast (by decide : 5 ≤ 10) bank 610]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case_612 : search 5 10 2 (612 :: bank) = false := by
  rw [search_two_eq_fast (by decide : 5 ≤ 10) bank 612]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case_708 : search 5 10 2 (708 :: bank) = false := by
  rw [search_two_eq_fast (by decide : 5 ≤ 10) bank 708]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case_712 : search 5 10 2 (712 :: bank) = false := by
  rw [search_two_eq_fast (by decide : 5 ≤ 10) bank 712]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case_742 : search 5 10 2 (742 :: bank) = false := by
  rw [search_two_eq_fast (by decide : 5 ≤ 10) bank 742]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case_746 : search 5 10 2 (746 :: bank) = false := by
  rw [search_two_eq_fast (by decide : 5 ≤ 10) bank 746]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case_748 : search 5 10 2 (748 :: bank) = false := by
  rw [search_two_eq_fast (by decide : 5 ≤ 10) bank 748]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case_768 : search 5 10 2 (768 :: bank) = false := by
  rw [search_two_eq_fast (by decide : 5 ≤ 10) bank 768]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case_802 : search 5 10 2 (802 :: bank) = false := by
  rw [search_two_eq_fast (by decide : 5 ≤ 10) bank 802]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case_816 : search 5 10 2 (816 :: bank) = false := by
  rw [search_two_eq_fast (by decide : 5 ≤ 10) bank 816]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case_836 : search 5 10 2 (836 :: bank) = false := by
  rw [search_two_eq_fast (by decide : 5 ≤ 10) bank 836]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case_848 : search 5 10 2 (848 :: bank) = false := by
  rw [search_two_eq_fast (by decide : 5 ≤ 10) bank 848]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case_870 : search 5 10 2 (870 :: bank) = false := by
  rw [search_two_eq_fast (by decide : 5 ≤ 10) bank 870]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case_882 : search 5 10 2 (882 :: bank) = false := by
  rw [search_two_eq_fast (by decide : 5 ≤ 10) bank 882]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case_884 : search 5 10 2 (884 :: bank) = false := by
  rw [search_two_eq_fast (by decide : 5 ≤ 10) bank 884]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case_904 : search 5 10 2 (904 :: bank) = false := by
  rw [search_two_eq_fast (by decide : 5 ≤ 10) bank 904]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case_912 : search 5 10 2 (912 :: bank) = false := by
  rw [search_two_eq_fast (by decide : 5 ≤ 10) bank 912]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case_938 : search 5 10 2 (938 :: bank) = false := by
  rw [search_two_eq_fast (by decide : 5 ≤ 10) bank 938]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case_946 : search 5 10 2 (946 :: bank) = false := by
  rw [search_two_eq_fast (by decide : 5 ≤ 10) bank 946]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case_952 : search 5 10 2 (952 :: bank) = false := by
  rw [search_two_eq_fast (by decide : 5 ≤ 10) bank 952]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case_965 : search 5 10 2 (965 :: bank) = false := by
  rw [search_two_eq_fast (by decide : 5 ≤ 10) bank 965]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case_972 : search 5 10 2 (972 :: bank) = false := by
  rw [search_two_eq_fast (by decide : 5 ≤ 10) bank 972]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case_977 : search 5 10 2 (977 :: bank) = false := by
  rw [search_two_eq_fast (by decide : 5 ≤ 10) bank 977]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case_980 : search 5 10 2 (980 :: bank) = false := by
  rw [search_two_eq_fast (by decide : 5 ≤ 10) bank 980]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case_984 : search 5 10 2 (984 :: bank) = false := by
  rw [search_two_eq_fast (by decide : 5 ≤ 10) bank 984]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case_999 : search 5 10 2 (999 :: bank) = false := by
  rw [search_two_eq_fast (by decide : 5 ≤ 10) bank 999]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case_1003 : search 5 10 2 (1003 :: bank) = false := by
  rw [search_two_eq_fast (by decide : 5 ≤ 10) bank 1003]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case_1005 : search 5 10 2 (1005 :: bank) = false := by
  rw [search_two_eq_fast (by decide : 5 ≤ 10) bank 1005]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case_1006 : search 5 10 2 (1006 :: bank) = false := by
  rw [search_two_eq_fast (by decide : 5 ≤ 10) bank 1006]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case_1011 : search 5 10 2 (1011 :: bank) = false := by
  rw [search_two_eq_fast (by decide : 5 ≤ 10) bank 1011]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case_1013 : search 5 10 2 (1013 :: bank) = false := by
  rw [search_two_eq_fast (by decide : 5 ≤ 10) bank 1013]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case_1014 : search 5 10 2 (1014 :: bank) = false := by
  rw [search_two_eq_fast (by decide : 5 ≤ 10) bank 1014]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case_1017 : search 5 10 2 (1017 :: bank) = false := by
  rw [search_two_eq_fast (by decide : 5 ≤ 10) bank 1017]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case_1018 : search 5 10 2 (1018 :: bank) = false := by
  rw [search_two_eq_fast (by decide : 5 ≤ 10) bank 1018]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case_1020 : search 5 10 2 (1020 :: bank) = false := by
  rw [search_two_eq_fast (by decide : 5 ≤ 10) bank 1020]
  decide +kernel

private theorem numerical : search 5 10 3 bank = false := by
  change (done 5 10 bank || (advance 5 bank).any (fun w => search 5 10 2 (w :: bank))) = false
  apply Bool.or_eq_false_iff.2
  refine ⟨by decide +kernel, List.any_eq_false.mpr ?_⟩
  intro w hw
  have hm : w ∈ leads := of_decide_eq_true (List.all_eq_true.mp leads_cover w hw)
  have hz : search 5 10 2 (w :: bank) = false := by
    simp only [leads, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact case_32
    · exact case_128
    · exact case_162
    · exact case_168
    · exact case_320
    · exact case_354
    · exact case_449
    · exact case_456
    · exact case_483
    · exact case_489
    · exact case_490
    · exact case_576
    · exact case_610
    · exact case_612
    · exact case_708
    · exact case_712
    · exact case_742
    · exact case_746
    · exact case_748
    · exact case_768
    · exact case_802
    · exact case_816
    · exact case_836
    · exact case_848
    · exact case_870
    · exact case_882
    · exact case_884
    · exact case_904
    · exact case_912
    · exact case_938
    · exact case_946
    · exact case_952
    · exact case_965
    · exact case_972
    · exact case_977
    · exact case_980
    · exact case_984
    · exact case_999
    · exact case_1003
    · exact case_1005
    · exact case_1006
    · exact case_1011
    · exact case_1013
    · exact case_1014
    · exact case_1017
    · exact case_1018
    · exact case_1020
  simp [hz]

theorem refutation : ¬ ∃ C : AndCountCircuit 8, C.WellFormed ∧ C.size ≤ 3 ∧
    ∀ I : Finset (Fin 8), mis I → C.eval I = false ∧ ∀ u : Fin 8, u ∉ I → C.eval (insert u I) = true := by
  rintro ⟨C, _, hsize, hall⟩
  have hneg : ∀ i < 5, C.eval (sample i) = false := by
    intro i hi
    exact (hall _ (negatives ⟨i,hi⟩)).1
  have hpos : ∀ i, 5 ≤ i → i < 10 → C.eval (sample i) = true := by
    intro i hi hi'
    let j : Fin 5 := ⟨i-5, by omega⟩
    obtain ⟨hm, hu, eq⟩ := extensions j
    have ha := (hall _ hm).2 _ hu
    have he : 5 + j.val = i := by change 5 + (i-5) = i; omega
    rw [eq, he] at ha
    exact ha
  have h := complete C sample (by decide : 5 ≤ 10) hneg hpos 3 0 bank (by simpa using hsize) raw
    (by intro i hi; omega)
  rw [numerical] at h
  exact Bool.false_ne_true h

end PEqualNP.Outside.L_meta_138531_aux

theorem PEqualNP.Outside.L_meta_138531 : ¬ (let adj : Fin 8 → Fin 8 → Prop := fun a b => (a.val = 0 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 0) ∨ (a.val = 0 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 0) ∨ (a.val = 1 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 1) ∨ (a.val = 1 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 1) ∨ (a.val = 2 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 2) ∨ (a.val = 2 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 2) ∨ (a.val = 2 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 2) ∨ (a.val = 3 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 3) ∨ (a.val = 4 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 4) ∨ (a.val = 5 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 5) ∨ (a.val = 6 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 6); ∃ C : PEqualNP.AndCount.AndCountCircuit 8, C.WellFormed ∧ C.size ≤ 3 ∧ ∀ I : Finset (Fin 8), ((∀ a ∈ I, ∀ b ∈ I, ¬ adj a b) ∧ (∀ u : Fin 8, u ∉ I → ∃ a ∈ I, adj u a)) → C.eval I = false ∧ ∀ u : Fin 8, u ∉ I → C.eval (insert u I) = true) :=
  PEqualNP.Outside.L_meta_138531_aux.refutation
