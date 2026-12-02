import PEqualNP.Defs

-- Circuit compression and search completeness adapted from koolkao,
-- V_meta_124755__k11, pequalnp-proofs, Apache-2.0.
namespace PEqualNP.Outside.L_meta_77449
def bigNat_0 : Nat := 0xfffffffffff
def bigNat_1 : Nat := 0x100000000000
def bigNat_2 : Nat := (Nat.lor (Nat.shiftLeft 0xffffff 64) 0xffffffffffffffff)
def bigNat_3 : Nat := (Nat.lor (Nat.shiftLeft 0xffffff 64) 0xfffff00000000000)
def bigNat_4 : Nat := (Nat.lor (Nat.shiftLeft 0x20410 64) 0x100f0000000003f)
def bigNat_5 : Nat := (Nat.lor (Nat.shiftLeft 0x40820 64) 0x23c000000000fc0)
def bigNat_6 : Nat := (Nat.lor (Nat.shiftLeft 0x81000 64) 0xbc4100000007f000)
def bigNat_7 : Nat := (Nat.lor (Nat.shiftLeft 0x1021c7 64) 0x3ff80000)
def bigNat_8 : Nat := (Nat.lor (Nat.shiftLeft 0xe1c208 64) 0x40820fffc0000000)
def bigNat_9 : Nat := (Nat.lor (Nat.shiftLeft 0x3c41 64) 0x404101fc0000000)
def bigNat_10 : Nat := (Nat.lor (Nat.shiftLeft 0x204008 64) 0x88c3000000f80fff)
def bigNat_11 : Nat := (Nat.lor (Nat.shiftLeft 0x408230 64) 0x430820003f07f000)
def bigNat_12 : Nat := (Nat.lor (Nat.shiftLeft 0x1e0082 64) 0x10104fe000000000)
def bigNat_13 : Nat := (Nat.lor (Nat.shiftLeft 0x810104 64) 0x2020800000000000)
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

section Live

variable {α : Type} [DecidableEq α] (bop : α → α → Finset α) (uop : α → Finset α) (goal : α)

def build : ℕ → Finset α → Prop
  | 0, av => goal ∈ av
  | k + 1, av => build k av ∨
      (∃ a ∈ av, ∃ b ∈ av, a ≠ b ∧ ∃ z ∈ bop a b, build k (insert z av)) ∨
      (∃ a ∈ av, ∃ z ∈ uop a, build k (insert z av))

def live : ℕ → Finset α → Prop
  | 0, s => s = {goal}
  | k + 1, s => live k s ∨
      (∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ ∃ z ∈ bop a b, z ∉ s ∧
        ∃ rest : Finset α, s = insert a (insert b rest) ∧ live k (insert z rest)) ∨
      (∃ a ∈ s, ∃ z ∈ uop a, z ∉ s ∧
        ∃ rest : Finset α, s = insert a rest ∧ live k (insert z rest))

variable {bop uop goal}

theorem build_mono {k n : ℕ} {av : Finset α} (h : build bop uop goal k av) (hle : k ≤ n) :
    build bop uop goal n av := by
  induction hle with
  | refl => exact h
  | step _ ih => exact Or.inl ih

theorem compress {k : ℕ} {av : Finset α} (h : build bop uop goal k av) :
    ∃ s ⊆ av, live bop uop goal k s := by
  induction k generalizing av with
  | zero => exact ⟨{goal}, Finset.singleton_subset_iff.mpr h, rfl⟩
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩ | ⟨a, ha, z, hz, tail⟩
    · obtain ⟨s, hs, hrun⟩ := ih skip
      exact ⟨s, hs, Or.inl hrun⟩
    · obtain ⟨t, ht, hrun⟩ := ih tail
      by_cases sub : t ⊆ av
      · exact ⟨t, sub, Or.inl hrun⟩
      · have hzmem : z ∈ t := by
          by_contra hn; apply sub; intro u hu
          rcases Finset.mem_insert.mp (ht hu) with rfl | ok
          · exact False.elim (hn hu)
          · exact ok
        have hzout : z ∉ av := fun hh => sub ((Finset.insert_eq_of_mem hh) ▸ ht)
        let rest := t.erase z
        have hrest : rest ⊆ av := by
          intro u hu; have hu' := Finset.mem_erase.mp hu
          exact (Finset.mem_insert.mp (ht hu'.2)).resolve_left hu'.1
        let s := insert a (insert b rest)
        have hs : s ⊆ av := Finset.insert_subset ha (Finset.insert_subset hb hrest)
        refine ⟨s, hs, Or.inr (Or.inl ⟨a, by simp [s], b, by simp [s], hab, z, hz,
          fun h => hzout (hs h), rest, rfl, ?_⟩)⟩
        simpa [rest, Finset.insert_erase hzmem] using hrun
    · obtain ⟨t, ht, hrun⟩ := ih tail
      by_cases sub : t ⊆ av
      · exact ⟨t, sub, Or.inl hrun⟩
      · have hzmem : z ∈ t := by
          by_contra hn; apply sub; intro u hu
          rcases Finset.mem_insert.mp (ht hu) with rfl | ok
          · exact False.elim (hn hu)
          · exact ok
        have hzout : z ∉ av := fun hh => sub ((Finset.insert_eq_of_mem hh) ▸ ht)
        let rest := t.erase z
        have hrest : rest ⊆ av := by
          intro u hu; have hu' := Finset.mem_erase.mp hu
          exact (Finset.mem_insert.mp (ht hu'.2)).resolve_left hu'.1
        let s := insert a rest
        have hs : s ⊆ av := Finset.insert_subset ha hrest
        refine ⟨s, hs, Or.inr (Or.inr ⟨a, by simp [s], z, hz,
          fun h => hzout (hs h), rest, rfl, ?_⟩)⟩
        simpa [rest, Finset.insert_erase hzmem] using hrun

theorem live_card {k : ℕ} {s : Finset α} (h : live bop uop goal k s) : s.card ≤ k + 1 := by
  induction k generalizing s with
  | zero => change s = {goal} at h; simp [h]
  | succ k ih =>
    rcases h with skip | ⟨a, _, b, _, _, z, _, hout, rest, rfl, tail⟩ | ⟨a, _, z, _, hout, rest, rfl, tail⟩
    · exact (ih skip).trans (by omega)
    · have hzr : z ∉ rest := fun hm => hout (by simp [hm])
      have ht := ih tail; rw [Finset.card_insert_of_notMem hzr] at ht
      have h1 := Finset.card_insert_le a (insert b rest)
      have h2 := Finset.card_insert_le b rest; omega
    · have hzr : z ∉ rest := fun hm => hout (by simp [hm])
      have ht := ih tail; rw [Finset.card_insert_of_notMem hzr] at ht
      have h1 := Finset.card_insert_le a rest; omega

theorem first_live {k : ℕ} {s : Finset α} (h : live bop uop goal (k + 1) s) :
    s = {goal} ∨
    (∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ ∃ z ∈ bop a b, z ∉ s ∧
      ∃ rest : Finset α, s = insert a (insert b rest) ∧ live bop uop goal k (insert z rest)) ∨
    (∃ a ∈ s, ∃ z ∈ uop a, z ∉ s ∧
      ∃ rest : Finset α, s = insert a rest ∧ live bop uop goal k (insert z rest)) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rcases h with skip | step | ustep
    · rcases ih skip with done | ⟨a, ha, b, hb, hab, z, hz, hn, r, hs, tail⟩ | ⟨a, ha, z, hz, hn, r, hs, tail⟩
      · exact Or.inl done
      · exact Or.inr (Or.inl ⟨a, ha, b, hb, hab, z, hz, hn, r, hs, Or.inl tail⟩)
      · exact Or.inr (Or.inr ⟨a, ha, z, hz, hn, r, hs, Or.inl tail⟩)
    · exact Or.inr (Or.inl step)
    · exact Or.inr (Or.inr ustep)

theorem live_separates (D : α → Prop) (hd : D goal)
    (hbop : ∀ a b, ∀ z ∈ bop a b, D z → D a ∨ D b)
    (huop : ∀ a, ∀ z ∈ uop a, D z → D a)
    {k : ℕ} {s : Finset α} (h : live bop uop goal k s) : ∃ w ∈ s, D w := by
  induction k generalizing s with
  | zero => change s = {goal} at h; exact ⟨goal, by simp [h], hd⟩
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, _, z, hz, _, rest, rfl, tail⟩ | ⟨a, ha, z, hz, _, rest, rfl, tail⟩
    · exact ih skip
    · obtain ⟨w, hw, hD⟩ := ih tail
      rcases Finset.mem_insert.mp hw with rfl | hw
      · rcases hbop a b w hz hD with h | h
        · exact ⟨a, ha, h⟩
        · exact ⟨b, hb, h⟩
      · exact ⟨w, by simp [hw], hD⟩
    · obtain ⟨w, hw, hD⟩ := ih tail
      rcases Finset.mem_insert.mp hw with rfl | hw
      · exact ⟨a, ha, huop a w hz hD⟩
      · exact ⟨w, by simp [hw], hD⟩

theorem live_tight (D : α → Prop) (hd : D goal)
    (hbop : ∀ a b, ∀ z ∈ bop a b, D z → D a ∨ D b)
    {k : ℕ} {s : Finset α} (h : live bop uop goal k s) (hc : s.card = k + 1) : ∃ w ∈ s, D w := by
  induction k generalizing s with
  | zero => change s = {goal} at h; exact ⟨goal, by simp [h], hd⟩
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, _, z, hz, hout, rest, rfl, tail⟩ | ⟨a, _, z, _, hout, rest, rfl, tail⟩
    · have := live_card skip; omega
    · have hzr : z ∉ rest := fun hm => hout (by simp [hm])
      have ht := live_card tail; rw [Finset.card_insert_of_notMem hzr] at ht
      have h1 := Finset.card_insert_le a (insert b rest)
      have h2 := Finset.card_insert_le b rest
      have hcard' : (insert z rest).card = k + 1 := by rw [Finset.card_insert_of_notMem hzr]; omega
      obtain ⟨w, hw, hD⟩ := ih tail hcard'
      rcases Finset.mem_insert.mp hw with rfl | hw
      · rcases hbop a b w hz hD with h | h
        · exact ⟨a, ha, h⟩
        · exact ⟨b, hb, h⟩
      · exact ⟨w, by simp [hw], hD⟩
    · have hzr : z ∉ rest := fun hm => hout (by simp [hm])
      have ht := live_card tail; rw [Finset.card_insert_of_notMem hzr] at ht
      have h1 := Finset.card_insert_le a rest; omega

end Live

section Lists

def ins (w : ℕ) : List ℕ → List ℕ
  | [] => [w]
  | x :: xs => if Nat.ble w x = true then w :: x :: xs else x :: ins w xs

theorem ins_perm (w : ℕ) (l : List ℕ) : (ins w l).Perm (w :: l) := by
  induction l with
  | nil => exact .refl _
  | cons x xs ih =>
    unfold ins
    by_cases h : Nat.ble w x = true
    · simp [h]
    · simp only [h]
      exact (ih.cons x).trans (.swap _ _ _)

theorem ins_toFinset (w : ℕ) (l : List ℕ) : (ins w l).toFinset = insert w l.toFinset := by
  ext x; simp [(ins_perm w l).mem_iff]

theorem ins_nodup {w : ℕ} {l : List ℕ} (hw : w ∉ l) (hn : l.Nodup) : (ins w l).Nodup :=
  (ins_perm w l).nodup_iff.mpr (List.nodup_cons.mpr ⟨hw, hn⟩)

theorem mem_ins {w x : ℕ} {l : List ℕ} : x ∈ ins w l ↔ x = w ∨ x ∈ l := by
  simpa using (ins_perm w l).mem_iff (a := x)

theorem ins_length (w : ℕ) (l : List ℕ) : (ins w l).length = l.length + 1 := by
  simpa using (ins_perm w l).length_eq

def sortL : List ℕ → List ℕ
  | [] => []
  | x :: xs => ins x (sortL xs)

theorem sortL_perm (l : List ℕ) : (sortL l).Perm l := by
  induction l with
  | nil => exact .refl _
  | cons x xs ih => exact (ins_perm x (sortL xs)).trans (ih.cons x)

theorem sortL_toFinset (l : List ℕ) : (sortL l).toFinset = l.toFinset := by
  ext x; simp [(sortL_perm l).mem_iff]

theorem sortL_nodup {l : List ℕ} (hn : l.Nodup) : (sortL l).Nodup :=
  (sortL_perm l).nodup_iff.mpr hn

theorem singleton_list {goal : ℕ} {ws : List ℕ} (hn : ws.Nodup) (hs : ws.toFinset = {goal}) :
    ws = [goal] := by
  have hc := List.toFinset_card_of_nodup hn; rw [hs] at hc
  cases ws with
  | nil => simp at hc
  | cons w ws =>
    cases ws with
    | nil => simpa using hs
    | cons => simp at hc

theorem all_first {β : Type} (L : List β) (f : β → Bool) (c : ℕ)
    (h1 : (L.take c).all f = true) (h2 : (L.drop c).all f = true) : L.all f = true := by
  rw [← List.take_append_drop c L, List.all_append, h1, h2]; rfl

theorem all_next {β : Type} (L : List β) (f : β → Bool) (s c : ℕ)
    (h1 : ((L.drop s).take c).all f = true) (h2 : (L.drop (s + c)).all f = true) :
    (L.drop s).all f = true := by
  have h2' : ((L.drop s).drop c).all f = true := by rwa [List.drop_drop]
  rw [← List.take_append_drop c (L.drop s), List.all_append, h1, h2']; rfl

end Lists

section FastP

def P : ℕ := 44
def M60 : ℕ := bigNat_0
def P60 : ℕ := bigNat_1
def M2 : ℕ := bigNat_2
def NGOAL : ℕ := bigNat_3
def NT : Bool := true

lemma hM60_def : M60 = 2 ^ P - 1 := by decide +kernel
lemma hP60_def : P60 = 2 ^ P := by decide +kernel
lemma hM2_def : M2 = 2 ^ (2 * P) - 1 := by decide +kernel
lemma hNGOAL_def : M2 ^^^ M60 = NGOAL := by decide +kernel
lemma hM60_proper : M60 ≠ 0 ∧ M60 ≠ M2 := by decide +kernel

lemma land_eq (a b : ℕ) : Nat.land a b = a &&& b := rfl
lemma lor_eq (a b : ℕ) : Nat.lor a b = a ||| b := rfl
lemma xor_eq (a b : ℕ) : Nat.xor a b = a ^^^ b := rfl
lemma shr_eq (a b : ℕ) : Nat.shiftRight a b = a >>> b := rfl
lemma mod_eq (a b : ℕ) : Nat.mod a b = a % b := rfl

lemma testBit_M60 (r : ℕ) : M60.testBit r = decide (r < P) := by
  rw [hM60_def, Nat.testBit_two_pow_sub_one]

lemma testBit_M2 (r : ℕ) : M2.testBit r = decide (r < 2 * P) := by
  rw [hM2_def, Nat.testBit_two_pow_sub_one]

def bopP (a b : ℕ) : Finset ℕ := ({a &&& b, a ||| b} : Finset ℕ).filter (fun z => z ≠ 0 ∧ z ≠ M2)
def uopP (a : ℕ) : Finset ℕ := if NT then ({M2 ^^^ a} : Finset ℕ).filter (fun z => z ≠ 0 ∧ z ≠ M2) else ∅

theorem bopP_comm (a b : ℕ) : bopP a b = bopP b a := by
  simp [bopP, Nat.and_comm, Nat.or_comm, Finset.pair_comm]

theorem brec {α : Type} (f t : α) (c : Bool) :
    (Bool.rec (motive := fun _ => α) f t c) = if c = true then t else f := by
  cases c <;> rfl

def nneg (x : ℕ) : ℕ := Nat.xor M2 x

def nsep0 (x : ℕ) : ℕ :=
  Nat.land (Nat.mod x P60) (Nat.xor M60 (Nat.mod (Nat.shiftRight x P) P60))

def nsepA (x : ℕ) : ℕ :=
  Nat.land (Nat.xor M60 (Nat.mod x P60)) (Nat.mod (Nat.shiftRight x P) P60)

def nsep1 (x : ℕ) : ℕ :=
  Nat.xor (Nat.mod x P60) (Nat.mod (Nat.shiftRight x P) P60)

def nsep (d : Bool) (x : ℕ) : ℕ := Bool.rec (nsep0 x) (nsep1 x) d

def ncuts (d : Bool) (ws : List ℕ) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun w _ ih => Nat.lor (nsep d w) ih) ws

theorem ncuts_nil (d : Bool) : ncuts d [] = 0 := rfl
theorem ncuts_cons (d : Bool) (w : ℕ) (ws : List ℕ) : ncuts d (w :: ws) = (nsep d w) ||| ncuts d ws := rfl

theorem ncuts_append (d : Bool) (l1 l2 : List ℕ) :
    ncuts d (l1 ++ l2) = ncuts d l1 ||| ncuts d l2 := by
  induction l1 with
  | nil => simp [ncuts_nil]
  | cons x xs ih => simp [ncuts_cons, ih, Nat.or_assoc]

theorem testBit_nsep0 (x r : ℕ) :
    (nsep0 x).testBit r = (decide (r < P) && (x.testBit r && !(x.testBit (P + r)))) := by
  unfold nsep0
  rw [land_eq, mod_eq, xor_eq, mod_eq, shr_eq, hP60_def, Nat.testBit_land,
      Nat.testBit_mod_two_pow, Nat.testBit_xor, testBit_M60, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  by_cases h : r < P <;> simp [h]

theorem testBit_nsepA (x r : ℕ) :
    (nsepA x).testBit r = (decide (r < P) && (!(x.testBit r) && x.testBit (P + r))) := by
  unfold nsepA
  rw [land_eq, xor_eq, mod_eq, mod_eq, shr_eq, hP60_def, Nat.testBit_land,
      Nat.testBit_xor, testBit_M60, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  by_cases h : r < P <;> simp [h]

theorem testBit_nsep1 (x r : ℕ) :
    (nsep1 x).testBit r = (decide (r < P) && (x.testBit r != x.testBit (P + r))) := by
  unfold nsep1
  rw [xor_eq, mod_eq, mod_eq, shr_eq, hP60_def, Nat.testBit_xor,
      Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  by_cases h : r < P <;> simp [h]

theorem testBit_ncuts (d : Bool) (ws : List ℕ) (r : ℕ) :
    (ncuts d ws).testBit r = ws.any (fun w => (nsep d w).testBit r) := by
  induction ws with
  | nil => simp [ncuts_nil]
  | cons w ws ih => simp [ncuts_cons, ih]

def len (ws : List ℕ) : ℕ := List.rec (motive := fun _ => ℕ) 0 (fun _ _ ih => Nat.succ ih) ws
theorem len_eq (ws : List ℕ) : len ws = ws.length := by
  induction ws with
  | nil => rfl
  | cons _ _ ih => change len _ + 1 = _ + 1; rw [ih]

def memN (w : ℕ) (ws : List ℕ) : Bool :=
  List.rec (motive := fun _ => Bool) false (fun x _ ih => Bool.rec ih true (Nat.beq w x)) ws

theorem memN_eq (w : ℕ) (ws : List ℕ) : memN w ws = ws.contains w := by
  induction ws with
  | nil => rfl
  | cons x xs ih =>
    change Bool.rec (motive := fun _ => Bool) (memN w xs) true (Nat.beq w x) = _
    rw [brec, ih, List.contains_cons]
    have hq : Nat.beq w x = (w == x) := rfl
    rw [hq]; cases w == x <;> simp

def isFresh (w : ℕ) (ws : List ℕ) : Bool :=
  Bool.rec (Bool.rec (Bool.rec true false (memN w ws)) false (Nat.beq w M2)) false (Nat.beq w 0)

def orB (x y : Bool) : Bool := Bool.rec y true x
theorem orB_eq (x y : Bool) : orB x y = (x || y) := by cases x <;> rfl

def frc (w : ℕ) (k : ℕ → Bool) : Bool :=
  Nat.rec (motive := fun _ => Bool) (k Nat.zero) (fun m _ => k (Nat.succ m)) w
theorem frc_eq (w : ℕ) (k : ℕ → Bool) : frc w k = k w := by cases w <;> rfl

def frcT {α : Type} (w : ℕ) (k : ℕ → α) : α :=
  Nat.rec (motive := fun _ => α) (k Nat.zero) (fun m _ => k (Nat.succ m)) w
theorem frcT_eq {α : Type} (w : ℕ) (k : ℕ → α) : frcT w k = k w := by cases w <;> rfl

def disjPairGo (ws : List ℕ) : ℕ → ℕ → Bool :=
  List.rec (motive := fun _ => ℕ → ℕ → Bool)
    (fun r0 sA => Nat.beq (Nat.lor r0 sA) M60)
    (fun w tl ih =>
      frcT (nsep0 w) (fun w0 =>
      frcT (nsepA w) (fun wA =>
      frcT (ncuts true tl) (fun suf =>
      fun r0 sA =>
        Bool.rec
          (frc (Nat.lor r0 w0) (fun r1 =>
           frc (Nat.lor sA wA) (fun s1 =>
             Bool.rec
               (Bool.rec
                 (orB
                   (Bool.rec false (ih r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) M60))
                   (Bool.rec false (ih r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) M60)))
                 (Bool.rec false (ih r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) M60))
                 (Nat.beq s1 sA))
               (Bool.rec false (ih r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) M60))
               (Nat.beq r1 r0))))
          true (Nat.beq (Nat.lor r0 sA) M60)))))
    ws

def disjPair (ws : List ℕ) : Bool :=
  Bool.rec (disjPairGo ws 0 0) true (Nat.beq (ncuts false ws) M60)

def isGoal (ws : List ℕ) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun a t _ => List.rec (motive := fun _ => Bool) (Nat.beq a M60) (fun _ _ _ => false) t) ws

theorem isGoal_eq (ws : List ℕ) : isGoal ws = (ws == [M60]) := by
  cases ws with
  | nil => rfl
  | cons a t =>
    cases t with
    | nil => simp [isGoal]; rfl
    | cons _ _ => simp [isGoal]

def reach1 (ws : List ℕ) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun a t _ => List.rec (motive := fun _ => Bool)
      (orB (Nat.beq a M60) (Bool.rec false (Nat.beq a NGOAL) NT))
      (fun b t2 _ => List.rec (motive := fun _ => Bool)
        (orB (Nat.beq (Nat.land a b) M60) (Nat.beq (Nat.lor a b) M60))
        (fun _ _ _ => false) t2)
      t)
    ws

def revK (xs acc : List ℕ) (k : List ℕ → Bool) : Bool :=
  List.rec (motive := fun _ => List ℕ → Bool) (fun acc => k acc) (fun x _ ih acc => ih (x :: acc)) xs acc
theorem revK_eq (xs : List ℕ) : ∀ acc k, revK xs acc k = k (xs.reverse ++ acc) := by
  induction xs with
  | nil => intro _ _; rfl
  | cons x xs ih => intro acc k; change revK xs (x :: acc) k = _; rw [ih]; simp

def insK (w : ℕ) (l : List ℕ) (k : List ℕ → Bool) : Bool :=
  List.rec (motive := fun _ => (List ℕ → Bool) → Bool) (fun k => k [w])
    (fun x xs ih k => Bool.rec (ih (fun l2 => k (x :: l2))) (k (w :: x :: xs)) (Nat.ble w x)) l k
theorem insK_eq (w : ℕ) (l : List ℕ) : ∀ k, insK w l k = k (ins w l) := by
  induction l with
  | nil => intro _; rfl
  | cons x xs ih =>
    intro k
    change Bool.rec (motive := fun _ => Bool) (insK w xs (fun l2 => k (x :: l2))) (k (w :: x :: xs)) (Nat.ble w x) = _
    rw [brec, ih]; by_cases h : Nat.ble w x = true <;> simp [ins, h]

def call (next : List ℕ → Bool) (c : List ℕ) : Bool := Bool.rec false true (next c)
theorem call_eq (next : List ℕ → Bool) (c : List ℕ) : call next c = next c := by
  unfold call; cases next c <;> rfl

def callChk (chkT chkS : Bool) (next : List ℕ → Bool) (c : List ℕ) : Bool :=
  Bool.rec
    (Bool.rec (call next c) (Bool.rec false (call next c) (disjPair c)) chkS)
    (Bool.rec false (call next c) (Nat.beq (ncuts false c) M60))
    chkT

def uOne (d : Bool) (maxNext sz : ℕ) (next : List ℕ → Bool) (ws : List ℕ)
    (a base : ℕ) (pre post : List ℕ) : Bool :=
  frc (nneg a) (fun w2 =>
    Bool.rec false
      (revK pre post (fun r =>
        orB
          (Bool.rec false
            (Bool.rec false (insK w2 r (fun c => callChk (Bool.rec false (Nat.beq sz maxNext) d) (Bool.rec false (Nat.beq (Nat.succ sz) maxNext) d) next c))
              (Nat.beq (Nat.lor (nsep d w2) base) M60))
            (Nat.ble sz maxNext))
          (Bool.rec false
            (insK a r (fun r1 => insK w2 r1 (fun c => callChk (Bool.rec false (Nat.beq (Nat.succ sz) maxNext) d) (Bool.rec false (Nat.beq (Nat.succ (Nat.succ sz)) maxNext) d) next c)))
            (Nat.ble (Nat.succ sz) maxNext))))
      (isFresh w2 ws))

def uAux (d : Bool) (maxNext sz : ℕ) (next : List ℕ → Bool) (ws : List ℕ)
    (rest pre : List ℕ) (preCut : ℕ) : Bool :=
  List.rec (motive := fun _ => List ℕ → ℕ → Bool) (fun _ _ => false)
    (fun a post ih pre preCut =>
      Bool.rec (ih (a :: pre) (Nat.lor preCut (nsep d a))) true
        (uOne d maxNext sz next ws a (Nat.lor preCut (ncuts d post)) pre post))
    rest pre preCut

def uScan (d : Bool) (maxNext : ℕ) (next : List ℕ → Bool) (ws : List ℕ) : Bool :=
  uAux d maxNext (len ws) next ws ws [] 0

def bOne (d : Bool) (maxNext sz : ℕ) (next : List ℕ → Bool) (ws : List ℕ)
    (a b sa sb base : ℕ) (pre mid post : List ℕ) (w : ℕ) : Bool :=
  frc w (fun w2 =>
    Bool.rec false
      (revK mid post (fun m => revK pre m (fun r =>
        orB
          (Bool.rec false
            (Bool.rec false (insK w2 r (fun c => callChk false (Bool.rec false (Nat.beq sz maxNext) d) next c))
              (Nat.beq (Nat.lor (nsep d w2) base) M60))
            (Nat.ble (Nat.sub sz 1) maxNext))
        (orB
          (Bool.rec false
            (Bool.rec false (insK a r (fun r1 => insK w2 r1 (fun c => callChk (Bool.rec false (Nat.beq sz maxNext) d) (Bool.rec false (Nat.beq (Nat.succ sz) maxNext) d) next c)))
              (Nat.beq (Nat.lor (Nat.lor (nsep d w2) base) sa) M60))
            (Nat.ble sz maxNext))
        (orB
          (Bool.rec false
            (Bool.rec false (insK b r (fun r1 => insK w2 r1 (fun c => callChk (Bool.rec false (Nat.beq sz maxNext) d) (Bool.rec false (Nat.beq (Nat.succ sz) maxNext) d) next c)))
              (Nat.beq (Nat.lor (Nat.lor (nsep d w2) base) sb) M60))
            (Nat.ble sz maxNext))
          (Bool.rec false
            (insK b r (fun r1 => insK a r1 (fun r2 => insK w2 r2 (fun c => callChk (Bool.rec false (Nat.beq (Nat.succ sz) maxNext) d) (Bool.rec false (Nat.beq (Nat.succ (Nat.succ sz)) maxNext) d) next c))))
            (Nat.ble (Nat.succ sz) maxNext)))))))
      (isFresh w2 ws))

def bPair (d : Bool) (maxNext sz : ℕ) (next : List ℕ → Bool) (ws : List ℕ)
    (a b sa sb base : ℕ) (pre mid post : List ℕ) : Bool :=
  orB (bOne d maxNext sz next ws a b sa sb base pre mid post (Nat.land a b))
      (bOne d maxNext sz next ws a b sa sb base pre mid post (Nat.lor a b))

def innerAux (d : Bool) (P : ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ → List ℕ → List ℕ → Bool)
    (a sa : ℕ) (pre : List ℕ) (preCut : ℕ) (rest mid : List ℕ) (midCut : ℕ) : Bool :=
  List.rec (motive := fun _ => List ℕ → ℕ → Bool) (fun _ _ => false)
    (fun b post ih mid midCut =>
      Bool.rec (ih (b :: mid) (Nat.lor midCut (nsep d b))) true
        (P a b sa (nsep d b) (Nat.lor (Nat.lor preCut midCut) (ncuts d post)) pre mid post))
    rest mid midCut

def outerAux (d : Bool) (P : ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ → List ℕ → List ℕ → Bool)
    (ws pre : List ℕ) (preCut : ℕ) : Bool :=
  List.rec (motive := fun _ => List ℕ → ℕ → Bool) (fun _ _ => false)
    (fun a rest ih pre preCut =>
      Bool.rec (ih (a :: pre) (Nat.lor preCut (nsep d a))) true
        (innerAux d P a (nsep d a) pre preCut rest [] 0))
    ws pre preCut

def bScan (d : Bool) (maxNext : ℕ) (next : List ℕ → Bool) (ws : List ℕ) : Bool :=
  outerAux d (bPair d maxNext (len ws) next ws) ws [] 0

def stepF (k1 : ℕ) (next : List ℕ → Bool) (ws : List ℕ) : Bool :=
  let sz := len ws
  let cap := Nat.succ (Nat.succ k1)
  let tight := Bool.rec true (Nat.beq sz cap) NT
  orB (isGoal ws)
    (Bool.rec
      (orB (bScan true (Nat.succ k1) next ws)
           (uScan true (Nat.succ k1) next ws))
      (Bool.rec false (bScan false (Nat.succ k1) next ws)
        (Nat.beq (ncuts false ws) M60))
      tight)

def nopt1 : ℕ → List ℕ → Bool :=
  Nat.rec (motive := fun _ => List ℕ → Bool)
    reach1
    (fun k ih ws => stepF (Nat.succ k) ih ws)

def nopt : ℕ → List ℕ → Bool
  | 0, ws => isGoal ws
  | k + 1, ws => nopt1 k ws

def rOf (pre mid post : List ℕ) : List ℕ := pre.reverse ++ (mid.reverse ++ post)

def keepChk (chkT chkS : Bool) (c : List ℕ) : List (List ℕ) :=
  if chkT then (if Nat.beq (ncuts false c) M60 then [c] else [])
  else if chkS then (if disjPair c then [c] else [])
  else [c]

theorem callChk_eq (chkT chkS : Bool) (next : List ℕ → Bool) (c : List ℕ) :
    callChk chkT chkS next c = (keepChk chkT chkS c).any next := by
  unfold callChk keepChk; simp only [brec, call_eq]
  cases chkT <;> cases chkS <;> cases Nat.beq (ncuts false c) M60 <;> cases disjPair c <;> simp

def kidsBOne (d : Bool) (maxNext sz : ℕ) (ws : List ℕ) (a b sa sb base : ℕ) (r : List ℕ) (w : ℕ) : List (List ℕ) :=
  if isFresh w ws then
    (if Nat.ble (Nat.sub sz 1) maxNext && Nat.beq (Nat.lor (nsep d w) base) M60 then keepChk false (d && Nat.beq sz maxNext) (ins w r) else []) ++
    (if Nat.ble sz maxNext && Nat.beq (Nat.lor (Nat.lor (nsep d w) base) sa) M60 then keepChk (d && Nat.beq sz maxNext) (d && Nat.beq (Nat.succ sz) maxNext) (ins w (ins a r)) else []) ++
    (if Nat.ble sz maxNext && Nat.beq (Nat.lor (Nat.lor (nsep d w) base) sb) M60 then keepChk (d && Nat.beq sz maxNext) (d && Nat.beq (Nat.succ sz) maxNext) (ins w (ins b r)) else []) ++
    (if Nat.ble (Nat.succ sz) maxNext then keepChk (d && Nat.beq (Nat.succ sz) maxNext) (d && Nat.beq (Nat.succ (Nat.succ sz)) maxNext) (ins w (ins a (ins b r))) else [])
  else []

def innerKids (d : Bool) (maxNext sz : ℕ) (ws : List ℕ) (a sa : ℕ) (pre : List ℕ) (preCut : ℕ) :
    List ℕ → List ℕ → ℕ → List (List ℕ)
  | [], _, _ => []
  | b :: post, mid, midCut =>
      let sb := nsep d b
      let base := Nat.lor (Nat.lor preCut midCut) (ncuts d post)
      let r := rOf pre mid post
      kidsBOne d maxNext sz ws a b sa sb base r (Nat.land a b) ++
      kidsBOne d maxNext sz ws a b sa sb base r (Nat.lor a b) ++
      innerKids d maxNext sz ws a sa pre preCut post (b :: mid) (Nat.lor midCut sb)

def outerKids (d : Bool) (maxNext sz : ℕ) (ws : List ℕ) : List ℕ → List ℕ → ℕ → List (List ℕ)
  | [], _, _ => []
  | a :: rest, pre, preCut =>
      let sa := nsep d a
      innerKids d maxNext sz ws a sa pre preCut rest [] 0 ++
      outerKids d maxNext sz ws rest (a :: pre) (Nat.lor preCut sa)

def kidsUOne (d : Bool) (maxNext sz : ℕ) (ws : List ℕ) (a base : ℕ) (r : List ℕ) : List (List ℕ) :=
  let w := nneg a
  if isFresh w ws then
    (if Nat.ble sz maxNext && Nat.beq (Nat.lor (nsep d w) base) M60 then keepChk (d && Nat.beq sz maxNext) (d && Nat.beq (Nat.succ sz) maxNext) (ins w r) else []) ++
    (if Nat.ble (Nat.succ sz) maxNext then keepChk (d && Nat.beq (Nat.succ sz) maxNext) (d && Nat.beq (Nat.succ (Nat.succ sz)) maxNext) (ins w (ins a r)) else [])
  else []

def uKids (d : Bool) (maxNext sz : ℕ) (ws : List ℕ) : List ℕ → List ℕ → ℕ → List (List ℕ)
  | [], _, _ => []
  | a :: post, pre, preCut =>
      kidsUOne d maxNext sz ws a (Nat.lor preCut (ncuts d post)) (pre.reverse ++ post) ++
      uKids d maxNext sz ws post (a :: pre) (Nat.lor preCut (nsep d a))

def kidsL (k1 : ℕ) (ws : List ℕ) : List (List ℕ) :=
  let sz := len ws
  let cap := Nat.succ (Nat.succ k1)
  if !NT || Nat.beq sz cap then
    if Nat.beq (ncuts false ws) M60 then outerKids false (Nat.succ k1) sz ws ws [] 0 else []
  else
    outerKids true (Nat.succ k1) sz ws ws [] 0 ++ uKids true (Nat.succ k1) sz ws ws [] 0

def expand (k1 : ℕ) (L : List (List ℕ)) : List (List ℕ) := L.flatMap (kidsL k1)

theorem bOne_eq (d : Bool) (maxNext sz : ℕ) (next : List ℕ → Bool) (ws : List ℕ)
    (a b sa sb base : ℕ) (pre mid post : List ℕ) (w : ℕ) :
    bOne d maxNext sz next ws a b sa sb base pre mid post w =
      (kidsBOne d maxNext sz ws a b sa sb base (rOf pre mid post) w).any next := by
  unfold bOne kidsBOne rOf
  simp only [brec, frc_eq, revK_eq, insK_eq, orB_eq, callChk_eq]
  cases isFresh w ws
  · simp
  · simp only [↓reduceIte, List.any_append]
    cases d <;>
    (cases Nat.ble (Nat.sub sz 1) maxNext <;> cases Nat.beq (Nat.lor (nsep _ w) base) M60 <;>
     cases Nat.ble sz maxNext <;> cases Nat.beq (Nat.lor (Nat.lor (nsep _ w) base) sa) M60 <;>
     cases Nat.beq (Nat.lor (Nat.lor (nsep _ w) base) sb) M60 <;>
     cases Nat.ble (Nat.succ sz) maxNext <;> simp [Bool.or_assoc])

theorem innerAux_eq (d : Bool) (maxNext sz : ℕ) (next : List ℕ → Bool) (ws : List ℕ)
    (a sa : ℕ) (pre : List ℕ) (preCut : ℕ) :
    ∀ rest mid midCut,
      innerAux d (bPair d maxNext sz next ws) a sa pre preCut rest mid midCut =
        (innerKids d maxNext sz ws a sa pre preCut rest mid midCut).any next := by
  intro rest; induction rest with
  | nil => intro _ _; rfl
  | cons b post ih =>
    intro mid midCut
    change Bool.rec (motive := fun _ => Bool)
      (innerAux d (bPair d maxNext sz next ws) a sa pre preCut post (b :: mid) (Nat.lor midCut (nsep d b))) true
      (bPair d maxNext sz next ws a b sa (nsep d b) (Nat.lor (Nat.lor preCut midCut) (ncuts d post)) pre mid post) = _
    rw [brec, ih]; simp only [innerKids, bPair, orB_eq, bOne_eq, List.any_append]
    cases (kidsBOne d maxNext sz ws a b sa (nsep d b) (Nat.lor (Nat.lor preCut midCut) (ncuts d post)) (rOf pre mid post) (Nat.land a b)).any next <;>
    cases (kidsBOne d maxNext sz ws a b sa (nsep d b) (Nat.lor (Nat.lor preCut midCut) (ncuts d post)) (rOf pre mid post) (Nat.lor a b)).any next <;> simp

theorem outerAux_eq (d : Bool) (maxNext sz : ℕ) (next : List ℕ → Bool) (ws : List ℕ) :
    ∀ rem pre preCut,
      outerAux d (bPair d maxNext sz next ws) rem pre preCut =
        (outerKids d maxNext sz ws rem pre preCut).any next := by
  intro rem; induction rem with
  | nil => intro _ _; rfl
  | cons a rest ih =>
    intro pre preCut
    change Bool.rec (motive := fun _ => Bool)
      (outerAux d (bPair d maxNext sz next ws) rest (a :: pre) (Nat.lor preCut (nsep d a))) true
      (innerAux d (bPair d maxNext sz next ws) a (nsep d a) pre preCut rest [] 0) = _
    rw [brec, ih, innerAux_eq]; simp only [outerKids, List.any_append]
    cases (innerKids d maxNext sz ws a (nsep d a) pre preCut rest [] 0).any next <;> simp

theorem uOne_eq (d : Bool) (maxNext sz : ℕ) (next : List ℕ → Bool) (ws : List ℕ)
    (a base : ℕ) (pre post : List ℕ) :
    uOne d maxNext sz next ws a base pre post =
      (kidsUOne d maxNext sz ws a base (pre.reverse ++ post)).any next := by
  unfold uOne kidsUOne
  simp only [brec, frc_eq, revK_eq, insK_eq, orB_eq, callChk_eq]
  cases isFresh (nneg a) ws
  · simp
  · simp only [↓reduceIte, List.any_append]
    cases d <;>
    (cases Nat.ble sz maxNext <;> cases Nat.beq (Nat.lor (nsep _ (nneg a)) base) M60 <;>
     cases Nat.ble (Nat.succ sz) maxNext <;> simp)

theorem uAux_eq (d : Bool) (maxNext sz : ℕ) (next : List ℕ → Bool) (ws : List ℕ) :
    ∀ rem pre preCut,
      uAux d maxNext sz next ws rem pre preCut =
        (uKids d maxNext sz ws rem pre preCut).any next := by
  intro rem; induction rem with
  | nil => intro _ _; rfl
  | cons a post ih =>
    intro pre preCut
    change Bool.rec (motive := fun _ => Bool)
      (uAux d maxNext sz next ws post (a :: pre) (Nat.lor preCut (nsep d a))) true
      (uOne d maxNext sz next ws a (Nat.lor preCut (ncuts d post)) pre post) = _
    rw [brec, ih, uOne_eq]; simp only [uKids, List.any_append]
    cases (kidsUOne d maxNext sz ws a (Nat.lor preCut (ncuts d post)) (pre.reverse ++ post)).any next <;> simp

theorem stepF_eq (k1 : ℕ) (next : List ℕ → Bool) (ws : List ℕ) :
    stepF k1 next ws = ((ws == [M60]) || (kidsL k1 ws).any next) := by
  unfold stepF kidsL bScan uScan
  rw [orB_eq, isGoal_eq]
  congr 1
  simp only [brec, orB_eq, outerAux_eq, uAux_eq]
  cases NT <;> cases Nat.beq (len ws) (Nat.succ (Nat.succ k1)) <;>
    cases Nat.beq (ncuts false ws) M60 <;> simp

theorem expand_refute (k : ℕ) (L : List (List ℕ))
    (h1 : L.all (fun ws => !(ws == [M60])) = true)
    (h2 : (expand (k + 1) L).all (fun c => !nopt (k + 1) c) = true) :
    L.all (fun ws => !nopt (k + 2) ws) = true := by
  rw [List.all_eq_true]; intro ws hws
  change !stepF (k + 1) (nopt (k + 1)) ws = true
  rw [stepF_eq]
  have hng : (ws == [M60]) = false := by simpa using List.all_eq_true.mp h1 ws hws
  rw [hng, Bool.false_or, Bool.not_eq_true']
  cases h : (kidsL (k + 1) ws).any (nopt (k + 1))
  · rfl
  · exfalso
    obtain ⟨c, hc, hnc⟩ := List.any_eq_true.mp h
    have hm : c ∈ expand (k + 1) L := List.mem_flatMap.mpr ⟨ws, hws, hc⟩
    have := List.all_eq_true.mp h2 c hm
    simp [hnc] at this

lemma bopP_sep (r : ℕ) (_hr : r < P) (a b z : ℕ) (hz : z ∈ bopP a b)
    (hd : z.testBit r ≠ z.testBit (P + r)) :
    a.testBit r ≠ a.testBit (P + r) ∨ b.testBit r ≠ b.testBit (P + r) := by
  simp only [bopP, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz.1 with rfl | rfl <;> revert hd <;>
    simp only [Nat.testBit_land, Nat.testBit_lor] <;>
    cases a.testBit r <;> cases a.testBit (P + r) <;> cases b.testBit r <;> cases b.testBit (P + r) <;> simp

lemma uopP_sep (r : ℕ) (hr : r < P) (a z : ℕ) (hz : z ∈ uopP a)
    (hd : z.testBit r ≠ z.testBit (P + r)) : a.testBit r ≠ a.testBit (P + r) := by
  unfold uopP at hz; split at hz
  · simp only [Finset.mem_filter, Finset.mem_singleton] at hz
    rcases hz with ⟨rfl, _⟩
    have hr1 : r < 2 * P := by omega
    have hr2 : P + r < 2 * P := by omega
    revert hd; simp only [Nat.testBit_xor, testBit_M2, hr1, hr2, decide_true]
    cases a.testBit r <;> cases a.testBit (P + r) <;> simp
  · simp at hz

lemma bopP_mon (r : ℕ) (a b z : ℕ) (hz : z ∈ bopP a b)
    (hd : z.testBit r = true ∧ z.testBit (P + r) = false) :
    (a.testBit r = true ∧ a.testBit (P + r) = false) ∨ (b.testBit r = true ∧ b.testBit (P + r) = false) := by
  simp only [bopP, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz.1 with rfl | rfl <;> revert hd <;>
    simp only [Nat.testBit_land, Nat.testBit_lor] <;>
    cases a.testBit r <;> cases a.testBit (P + r) <;> cases b.testBit r <;> cases b.testBit (P + r) <;> simp

lemma bopP_anti (r : ℕ) (a b z : ℕ) (hz : z ∈ bopP a b)
    (hd : z.testBit r = false ∧ z.testBit (P + r) = true) :
    (a.testBit r = false ∧ a.testBit (P + r) = true) ∨ (b.testBit r = false ∧ b.testBit (P + r) = true) := by
  simp only [bopP, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz.1 with rfl | rfl <;> revert hd <;>
    simp only [Nat.testBit_land, Nat.testBit_lor] <;>
    cases a.testBit r <;> cases a.testBit (P + r) <;> cases b.testBit r <;> cases b.testBit (P + r) <;> simp

lemma ncuts1_of_live {k : ℕ} {ws : List ℕ} (h : live bopP uopP M60 k ws.toFinset) :
    ncuts true ws = M60 := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [testBit_ncuts, testBit_M60]
  by_cases hr : r < P
  · simp only [hr, decide_true, List.any_eq_true]
    have hgd : M60.testBit r ≠ M60.testBit (P + r) := by rw [testBit_M60, testBit_M60]; simp [hr]
    obtain ⟨w, hw, hd⟩ := live_separates (fun w => w.testBit r ≠ w.testBit (P + r)) hgd
      (bopP_sep r hr) (uopP_sep r hr) h
    refine ⟨w, List.mem_toFinset.mp hw, ?_⟩
    change (nsep1 w).testBit r = true; rw [testBit_nsep1]; simp [hr, hd]
  · simp only [hr, decide_false]
    cases h1 : ws.any (fun w => (nsep true w).testBit r)
    · rfl
    · exfalso; obtain ⟨w, _, hw⟩ := List.any_eq_true.mp h1
      change (nsep1 w).testBit r = true at hw; rw [testBit_nsep1] at hw; simp [hr] at hw

lemma ncuts0_of_live {k : ℕ} {ws : List ℕ} (hn : ws.Nodup)
    (h : live bopP uopP M60 k ws.toFinset) (hc : NT = false ∨ ws.length = k + 1) :
    ncuts false ws = M60 := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [testBit_ncuts, testBit_M60]
  by_cases hr : r < P
  · simp only [hr, decide_true, List.any_eq_true]
    have hgd : M60.testBit r = true ∧ M60.testBit (P + r) = false := by rw [testBit_M60, testBit_M60]; simp [hr]
    rcases hc with hnt | hc
    · obtain ⟨w, hw, hd⟩ := live_separates (fun w => w.testBit r = true ∧ w.testBit (P + r) = false)
        hgd (bopP_mon r) (by intro a z hz; simp [uopP, hnt] at hz) h
      refine ⟨w, List.mem_toFinset.mp hw, ?_⟩
      change (nsep0 w).testBit r = true; rw [testBit_nsep0]; simp [hr, hd.1, hd.2]
    · obtain ⟨w, hw, hd⟩ := live_tight (fun w => w.testBit r = true ∧ w.testBit (P + r) = false)
        hgd (bopP_mon r) h (by rw [List.toFinset_card_of_nodup hn, hc])
      refine ⟨w, List.mem_toFinset.mp hw, ?_⟩
      change (nsep0 w).testBit r = true; rw [testBit_nsep0]; simp [hr, hd.1, hd.2]
  · simp only [hr, decide_false]
    cases h1 : ws.any (fun w => (nsep false w).testBit r)
    · rfl
    · exfalso; obtain ⟨w, _, hw⟩ := List.any_eq_true.mp h1
      change (nsep0 w).testBit r = true at hw; rw [testBit_nsep0] at hw; simp [hr] at hw

theorem live_slack1_split : ∀ k (s : Finset ℕ), live bopP uopP M60 k s → s.card = k →
    ∃ R S : Finset ℕ, R ⊆ s ∧ S ⊆ s ∧ Disjoint R S ∧
      ∀ r < P, (∃ w ∈ R, (nsep0 w).testBit r = true) ∨ (∃ w ∈ S, (nsepA w).testBit r = true) := by
  intro k; induction k with
  | zero => intro s h hc; change s = {M60} at h; simp [h] at hc
  | succ k ih =>
    intro s h hc
    have hgd : ∀ r < P, M60.testBit r = true ∧ M60.testBit (P + r) = false := fun r hr => by
      rw [testBit_M60, testBit_M60]; simp [hr]
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, hout, rest, rfl, tail⟩ | ⟨a, ha, z, hz, hout, rest, rfl, tail⟩
    · refine ⟨s, ∅, Finset.Subset.refl _, Finset.empty_subset _, Finset.disjoint_empty_right _, fun r hr => ?_⟩
      obtain ⟨w, hw, hd⟩ := live_tight (fun w => w.testBit r = true ∧ w.testBit (P + r) = false) (hgd r hr) (bopP_mon r) skip hc
      exact Or.inl ⟨w, hw, by rw [testBit_nsep0]; simp [hr, hd.1, hd.2]⟩
    · have hzr : z ∉ rest := fun hm => hout (by simp [hm])
      have htcard := live_card tail; rw [Finset.card_insert_of_notMem hzr] at htcard
      by_cases hreuse : a ∈ rest ∨ b ∈ rest
      · have hrc : rest.card ≥ k := by
          rcases hreuse with ha' | hb'
          · rw [Finset.insert_comm, Finset.insert_eq_of_mem ha'] at hc
            have := Finset.card_insert_le b rest; omega
          · rw [Finset.insert_eq_of_mem hb'] at hc
            have := Finset.card_insert_le a rest; omega
        have ht_eq : (insert z rest).card = k + 1 := by rw [Finset.card_insert_of_notMem hzr]; omega
        refine ⟨insert a (insert b rest), ∅, Finset.Subset.refl _, Finset.empty_subset _, Finset.disjoint_empty_right _, fun r hr => ?_⟩
        obtain ⟨w, hw, hd⟩ := live_tight (fun w => w.testBit r = true ∧ w.testBit (P + r) = false) (hgd r hr) (bopP_mon r) tail ht_eq
        rcases Finset.mem_insert.mp hw with rfl | hw'
        · rcases bopP_mon r a b w hz hd with h1 | h2
          · exact Or.inl ⟨a, by simp, by rw [testBit_nsep0]; simp [hr, h1.1, h1.2]⟩
          · exact Or.inl ⟨b, by simp, by rw [testBit_nsep0]; simp [hr, h2.1, h2.2]⟩
        · exact Or.inl ⟨w, by simp [hw'], by rw [testBit_nsep0]; simp [hr, hd.1, hd.2]⟩
      · push Not at hreuse; obtain ⟨ha_nr, hb_nr⟩ := hreuse
        have hsc : (insert a (insert b rest)).card = rest.card + 2 := by
          rw [Finset.card_insert_of_notMem (by simp [hab, ha_nr]), Finset.card_insert_of_notMem hb_nr]
        have ht_eq : (insert z rest).card = k := by rw [Finset.card_insert_of_notMem hzr]; omega
        obtain ⟨R', S', hR', hS', hdisj, hcov⟩ := ih (insert z rest) tail ht_eq
        have hsubR : R'.erase z ⊆ rest := fun u hu =>
          (Finset.mem_insert.mp (hR' (Finset.mem_erase.mp hu).2)).resolve_left (Finset.mem_erase.mp hu).1
        have hsubS : S'.erase z ⊆ rest := fun u hu =>
          (Finset.mem_insert.mp (hS' (Finset.mem_erase.mp hu).2)).resolve_left (Finset.mem_erase.mp hu).1
        by_cases hzR : z ∈ R'
        · have hzS : z ∉ S' := Finset.disjoint_left.mp hdisj hzR
          have hSrest : S' ⊆ rest := fun u hu => (Finset.mem_insert.mp (hS' hu)).resolve_left (fun he => hzS (he ▸ hu))
          refine ⟨insert a (insert b (R'.erase z)), S',
            Finset.insert_subset_insert a (Finset.insert_subset_insert b hsubR),
            hSrest.trans (fun u hu => by simp [hu]), ?_, fun r hr => ?_⟩
          · rw [Finset.disjoint_left]; intro u hu huS
            rcases Finset.mem_insert.mp hu with rfl | hu1
            · exact ha_nr (hSrest huS)
            · rcases Finset.mem_insert.mp hu1 with rfl | hu2
              · exact hb_nr (hSrest huS)
              · exact Finset.disjoint_left.mp hdisj (Finset.mem_erase.mp hu2).2 huS
          · rcases hcov r hr with ⟨w, hw, hw0⟩ | ⟨w, hw, hwA⟩
            · by_cases hwz : w = z
              · subst hwz; rw [testBit_nsep0] at hw0; simp only [hr, decide_true, Bool.true_and, Bool.and_eq_true, Bool.not_eq_true'] at hw0
                rcases bopP_mon r a b w hz hw0 with h1 | h2
                · exact Or.inl ⟨a, by simp, by rw [testBit_nsep0]; simp [hr, h1.1, h1.2]⟩
                · exact Or.inl ⟨b, by simp, by rw [testBit_nsep0]; simp [hr, h2.1, h2.2]⟩
              · exact Or.inl ⟨w, by simp [hwz, hw], hw0⟩
            · exact Or.inr ⟨w, hw, hwA⟩
        · by_cases hzS : z ∈ S'
          · have hRrest : R' ⊆ rest := fun u hu => (Finset.mem_insert.mp (hR' hu)).resolve_left (fun he => hzR (he ▸ hu))
            refine ⟨R', insert a (insert b (S'.erase z)),
              hRrest.trans (fun u hu => by simp [hu]),
              Finset.insert_subset_insert a (Finset.insert_subset_insert b hsubS), ?_, fun r hr => ?_⟩
            · rw [Finset.disjoint_right]; intro u hu huR
              rcases Finset.mem_insert.mp hu with rfl | hu1
              · exact ha_nr (hRrest huR)
              · rcases Finset.mem_insert.mp hu1 with rfl | hu2
                · exact hb_nr (hRrest huR)
                · exact Finset.disjoint_right.mp hdisj (Finset.mem_erase.mp hu2).2 huR
            · rcases hcov r hr with ⟨w, hw, hw0⟩ | ⟨w, hw, hwA⟩
              · exact Or.inl ⟨w, hw, hw0⟩
              · by_cases hwz : w = z
                · subst hwz; rw [testBit_nsepA] at hwA; simp only [hr, decide_true, Bool.true_and, Bool.and_eq_true, Bool.not_eq_true'] at hwA
                  rcases bopP_anti r a b w hz hwA with h1 | h2
                  · exact Or.inr ⟨a, by simp, by rw [testBit_nsepA]; simp [hr, h1.1, h1.2]⟩
                  · exact Or.inr ⟨b, by simp, by rw [testBit_nsepA]; simp [hr, h2.1, h2.2]⟩
                · exact Or.inr ⟨w, by simp [hwz, hw], hwA⟩
          · have hRrest : R' ⊆ rest := fun u hu => (Finset.mem_insert.mp (hR' hu)).resolve_left (fun he => hzR (he ▸ hu))
            have hSrest : S' ⊆ rest := fun u hu => (Finset.mem_insert.mp (hS' hu)).resolve_left (fun he => hzS (he ▸ hu))
            exact ⟨R', S', hRrest.trans (fun u hu => by simp [hu]), hSrest.trans (fun u hu => by simp [hu]), hdisj, hcov⟩
    · have hzr : z ∉ rest := fun hm => hout (by simp [hm])
      have htcard := live_card tail; rw [Finset.card_insert_of_notMem hzr] at htcard
      have ha_nr : a ∉ rest := by
        intro hm; rw [Finset.insert_eq_of_mem hm] at hc; omega
      have hsc : (insert a rest).card = rest.card + 1 := Finset.card_insert_of_notMem ha_nr
      have ht_eq : (insert z rest).card = k + 1 := by rw [Finset.card_insert_of_notMem hzr]; omega
      have hzeq : z = M2 ^^^ a := by
        unfold uopP at hz; split at hz
        · exact (Finset.mem_singleton.mp (Finset.mem_filter.mp hz).1)
        · simp at hz
      refine ⟨rest, {a}, fun u hu => by simp [hu], Finset.singleton_subset_iff.mpr (by simp),
        Finset.disjoint_singleton_right.mpr ha_nr, fun r hr => ?_⟩
      obtain ⟨w, hw, hd⟩ := live_tight (fun w => w.testBit r = true ∧ w.testBit (P + r) = false) (hgd r hr) (bopP_mon r) tail ht_eq
      rcases Finset.mem_insert.mp hw with rfl | hw'
      · right; refine ⟨a, Finset.mem_singleton_self _, ?_⟩
        rw [hzeq] at hd
        have hr1 : r < 2 * P := by omega
        have hr2 : P + r < 2 * P := by omega
        rw [Nat.testBit_xor, testBit_M2, Nat.testBit_xor, testBit_M2] at hd
        simp only [hr1, hr2, decide_true] at hd
        rw [testBit_nsepA]; simp only [hr, decide_true, Bool.true_and, Bool.and_eq_true, Bool.not_eq_true']
        cases ha1 : a.testBit r <;> cases ha2 : a.testBit (P + r) <;> simp_all
      · exact Or.inl ⟨w, hw', by rw [testBit_nsep0]; simp [hr, hd.1, hd.2]⟩

lemma suf_eq_M60 (rest : List ℕ) (R S : Finset ℕ) (r0 sA : ℕ)
    (hR : R ⊆ rest.toFinset) (hS : S ⊆ rest.toFinset)
    (hcov : ∀ r < P, r0.testBit r = true ∨ sA.testBit r = true ∨
      (∃ w ∈ R, (nsep0 w).testBit r = true) ∨ (∃ w ∈ S, (nsepA w).testBit r = true))
    (hhi : ∀ r, P ≤ r → r0.testBit r = false ∧ sA.testBit r = false) :
    Nat.beq (Nat.lor (Nat.lor r0 sA) (ncuts true rest)) M60 = true := by
  rw [Nat.beq_eq, lor_eq, lor_eq]
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_lor, Nat.testBit_lor, testBit_ncuts, testBit_M60]
  by_cases hr : r < P
  · simp only [hr, decide_true, Bool.or_eq_true]
    rcases hcov r hr with h1 | h2 | ⟨u, hu, hu0⟩ | ⟨u, hu, huA⟩
    · exact Or.inl (Or.inl h1)
    · exact Or.inl (Or.inr h2)
    · right; rw [List.any_eq_true]; refine ⟨u, List.mem_toFinset.mp (hR hu), ?_⟩
      rw [testBit_nsep0] at hu0; simp only [hr, decide_true, Bool.true_and, Bool.and_eq_true, Bool.not_eq_true'] at hu0
      change (nsep1 u).testBit r = true; rw [testBit_nsep1]; simp [hr, hu0.1, hu0.2]
    · right; rw [List.any_eq_true]; refine ⟨u, List.mem_toFinset.mp (hS hu), ?_⟩
      rw [testBit_nsepA] at huA; simp only [hr, decide_true, Bool.true_and, Bool.and_eq_true, Bool.not_eq_true'] at huA
      change (nsep1 u).testBit r = true; rw [testBit_nsep1]; simp [hr, huA.1, huA.2]
  · simp only [hr, decide_false]
    have ⟨h1, h2⟩ := hhi r (Nat.le_of_not_lt hr)
    have h3 : rest.any (fun w => (nsep true w).testBit r) = false := by
      cases hq : rest.any (fun w => (nsep true w).testBit r)
      · rfl
      · exfalso; obtain ⟨u, _, hu⟩ := List.any_eq_true.mp hq
        change (nsep1 u).testBit r = true at hu; rw [testBit_nsep1] at hu; simp [hr] at hu
    simp [h1, h2, h3]

lemma disjPairGo_of_split : ∀ (ws : List ℕ), ws.Nodup →
    ∀ (R S : Finset ℕ) (r0 sA : ℕ),
      R ⊆ ws.toFinset → S ⊆ ws.toFinset → Disjoint R S →
      (∀ r < P, r0.testBit r = true ∨ sA.testBit r = true ∨
        (∃ w ∈ R, (nsep0 w).testBit r = true) ∨ (∃ w ∈ S, (nsepA w).testBit r = true)) →
      (∀ r, P ≤ r → r0.testBit r = false ∧ sA.testBit r = false) →
      disjPairGo ws r0 sA = true := by
  intro ws; induction ws with
  | nil =>
    intro _ R S r0 sA hR hS _ hcov hhi
    have hR0 : R = ∅ := Finset.subset_empty.mp (by simpa using hR)
    have hS0 : S = ∅ := Finset.subset_empty.mp (by simpa using hS)
    subst hR0 hS0
    change Nat.beq (Nat.lor r0 sA) M60 = true
    rw [Nat.beq_eq, lor_eq]; apply Nat.eq_of_testBit_eq; intro r
    rw [Nat.testBit_lor, testBit_M60]
    by_cases hr : r < P
    · simp only [hr, decide_true, Bool.or_eq_true]
      rcases hcov r hr with h1 | h2 | ⟨_, hw, _⟩ | ⟨_, hw, _⟩
      · exact Or.inl h1
      · exact Or.inr h2
      · simp at hw
      · simp at hw
    · simp only [hr, decide_false]
      have ⟨h1, h2⟩ := hhi r (Nat.le_of_not_lt hr); simp [h1, h2]
  | cons w rest ih =>
    intro hnd R S r0 sA hR hS hdisj hcov hhi
    obtain ⟨hw_nr, hrest_nd⟩ := List.nodup_cons.mp hnd
    change (frcT (nsep0 w) (fun w0 => frcT (nsepA w) (fun wA => frcT (ncuts true rest) (fun suf =>
      fun r0 sA => Bool.rec (frc (Nat.lor r0 w0) (fun r1 => frc (Nat.lor sA wA) (fun s1 =>
        Bool.rec (Bool.rec (orB
          (Bool.rec false (disjPairGo rest r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) M60))
          (Bool.rec false (disjPairGo rest r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) M60)))
          (Bool.rec false (disjPairGo rest r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) M60))
          (Nat.beq s1 sA))
          (Bool.rec false (disjPairGo rest r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) M60))
          (Nat.beq r1 r0))))
        true (Nat.beq (Nat.lor r0 sA) M60))))) r0 sA = true
    simp only [frcT_eq, frc_eq, brec]
    by_cases hdone : Nat.beq (Nat.lor r0 sA) M60 = true
    · simp only [hdone, ↓reduceIte]
    · simp only [hdone, Bool.false_eq_true, ↓reduceIte]
      have hsub_er : ∀ (A : Finset ℕ), A ⊆ (w :: rest).toFinset → A.erase w ⊆ rest.toFinset := by
        intro A hA u hu
        have hu' := Finset.mem_erase.mp hu
        have hm := List.mem_toFinset.mp (hA hu'.2)
        exact List.mem_toFinset.mpr ((List.mem_cons.mp hm).resolve_left hu'.1)
      have hhi_r1 : ∀ r, P ≤ r → (Nat.lor r0 (nsep0 w)).testBit r = false ∧ sA.testBit r = false := by
        intro r hr
        have ⟨h1, h2⟩ := hhi r hr
        have hlt : ¬ r < P := by omega
        rw [lor_eq, Nat.testBit_lor, testBit_nsep0]
        simp [h1, h2, hlt]
      have hhi_s1 : ∀ r, P ≤ r → r0.testBit r = false ∧ (Nat.lor sA (nsepA w)).testBit r = false := by
        intro r hr
        have ⟨h1, h2⟩ := hhi r hr
        have hlt : ¬ r < P := by omega
        rw [lor_eq, Nat.testBit_lor, testBit_nsepA]
        simp [h1, h2, hlt]
      have hcov_R : w ∉ S → ∀ r < P, (Nat.lor r0 (nsep0 w)).testBit r = true ∨ sA.testBit r = true ∨
          (∃ u ∈ R.erase w, (nsep0 u).testBit r = true) ∨ (∃ u ∈ S, (nsepA u).testBit r = true) := by
        intro hwS r hr
        rcases hcov r hr with h1 | h2 | ⟨u, hu, hu0⟩ | ⟨u, hu, huA⟩
        · left; rw [lor_eq, Nat.testBit_lor, h1]; rfl
        · right; left; exact h2
        · by_cases huw : u = w
          · subst huw; left; rw [lor_eq, Nat.testBit_lor, hu0]; simp
          · right; right; left; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu0⟩
        · right; right; right; exact ⟨u, hu, huA⟩
      have hcov_S : w ∉ R → ∀ r < P, r0.testBit r = true ∨ (Nat.lor sA (nsepA w)).testBit r = true ∨
          (∃ u ∈ R, (nsep0 u).testBit r = true) ∨ (∃ u ∈ S.erase w, (nsepA u).testBit r = true) := by
        intro hwR r hr
        rcases hcov r hr with h1 | h2 | ⟨u, hu, hu0⟩ | ⟨u, hu, huA⟩
        · left; exact h1
        · right; left; rw [lor_eq, Nat.testBit_lor, h2]; rfl
        · right; right; left; exact ⟨u, hu, hu0⟩
        · by_cases huw : u = w
          · subst huw; right; left; rw [lor_eq, Nat.testBit_lor, huA]; simp
          · right; right; right; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, huA⟩
      by_cases hr1 : Nat.beq (Nat.lor r0 (nsep0 w)) r0 = true
      · simp only [hr1, ↓reduceIte]
        have heq_r : Nat.lor r0 (nsep0 w) = r0 := Nat.beq_eq.mp hr1
        have hcov' : ∀ r < P, r0.testBit r = true ∨ (Nat.lor sA (nsepA w)).testBit r = true ∨
            (∃ u ∈ R.erase w, (nsep0 u).testBit r = true) ∨ (∃ u ∈ S.erase w, (nsepA u).testBit r = true) := by
          intro r hr
          rcases hcov r hr with h1 | h2 | ⟨u, hu, hu0⟩ | ⟨u, hu, huA⟩
          · left; exact h1
          · right; left; rw [lor_eq, Nat.testBit_lor, h2]; rfl
          · by_cases huw : u = w
            · subst huw; left; rw [← heq_r, lor_eq, Nat.testBit_lor, hu0]; simp
            · right; right; left; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu0⟩
          · by_cases huw : u = w
            · subst huw; right; left; rw [lor_eq, Nat.testBit_lor, huA]; simp
            · right; right; right; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, huA⟩
        have hsuf := suf_eq_M60 rest (R.erase w) (S.erase w) r0 (Nat.lor sA (nsepA w))
          (hsub_er R hR) (hsub_er S hS) hcov' hhi_s1
        simp only [hsuf, ↓reduceIte]
        exact ih hrest_nd (R.erase w) (S.erase w) r0 (Nat.lor sA (nsepA w))
          (hsub_er R hR) (hsub_er S hS) (hdisj.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _)) hcov' hhi_s1
      · simp only [hr1, Bool.false_eq_true, ↓reduceIte]
        by_cases hs1 : Nat.beq (Nat.lor sA (nsepA w)) sA = true
        · simp only [hs1, ↓reduceIte]
          have heq_s : Nat.lor sA (nsepA w) = sA := Nat.beq_eq.mp hs1
          have hcov' : ∀ r < P, (Nat.lor r0 (nsep0 w)).testBit r = true ∨ sA.testBit r = true ∨
              (∃ u ∈ R.erase w, (nsep0 u).testBit r = true) ∨ (∃ u ∈ S.erase w, (nsepA u).testBit r = true) := by
            intro r hr
            rcases hcov r hr with h1 | h2 | ⟨u, hu, hu0⟩ | ⟨u, hu, huA⟩
            · left; rw [lor_eq, Nat.testBit_lor, h1]; rfl
            · right; left; exact h2
            · by_cases huw : u = w
              · subst huw; left; rw [lor_eq, Nat.testBit_lor, hu0]; simp
              · right; right; left; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu0⟩
            · by_cases huw : u = w
              · subst huw; right; left; rw [← heq_s, lor_eq, Nat.testBit_lor, huA]; simp
              · right; right; right; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, huA⟩
          have hsuf := suf_eq_M60 rest (R.erase w) (S.erase w) (Nat.lor r0 (nsep0 w)) sA
            (hsub_er R hR) (hsub_er S hS) hcov' hhi_r1
          simp only [hsuf, ↓reduceIte]
          exact ih hrest_nd (R.erase w) (S.erase w) (Nat.lor r0 (nsep0 w)) sA
            (hsub_er R hR) (hsub_er S hS) (hdisj.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _)) hcov' hhi_r1
        · simp only [hs1, Bool.false_eq_true, ↓reduceIte, orB_eq, Bool.or_eq_true]
          by_cases hwS : w ∈ S
          · right
            have hwR : w ∉ R := Finset.disjoint_right.mp hdisj hwS
            have hRrest : R ⊆ rest.toFinset := fun u hu =>
              List.mem_toFinset.mpr ((List.mem_cons.mp (List.mem_toFinset.mp (hR hu))).resolve_left (fun he => hwR (he ▸ hu)))
            have hsuf := suf_eq_M60 rest R (S.erase w) r0 (Nat.lor sA (nsepA w)) hRrest (hsub_er S hS) (hcov_S hwR) hhi_s1
            simp only [hsuf, ↓reduceIte]
            exact ih hrest_nd R (S.erase w) r0 (Nat.lor sA (nsepA w))
              hRrest (hsub_er S hS) (hdisj.mono_right (Finset.erase_subset _ _)) (hcov_S hwR) hhi_s1
          · left
            have hSrest : S ⊆ rest.toFinset := fun u hu =>
              List.mem_toFinset.mpr ((List.mem_cons.mp (List.mem_toFinset.mp (hS hu))).resolve_left (fun he => hwS (he ▸ hu)))
            have hsuf := suf_eq_M60 rest (R.erase w) S (Nat.lor r0 (nsep0 w)) sA (hsub_er R hR) hSrest (hcov_R hwS) hhi_r1
            simp only [hsuf, ↓reduceIte]
            exact ih hrest_nd (R.erase w) S (Nat.lor r0 (nsep0 w)) sA
              (hsub_er R hR) hSrest (hdisj.mono_left (Finset.erase_subset _ _)) (hcov_R hwS) hhi_r1

lemma disjPair_of_live {k : ℕ} {ws : List ℕ} (hn : ws.Nodup)
    (h : live bopP uopP M60 k ws.toFinset) (hc : ws.length = k) : disjPair ws = true := by
  unfold disjPair; rw [brec]
  by_cases h0 : Nat.beq (ncuts false ws) M60 = true
  · simp only [h0, ↓reduceIte]
  · simp only [h0, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨R, S, hR, hS, hdisj, hcov⟩ := live_slack1_split k ws.toFinset h (by rw [List.toFinset_card_of_nodup hn, hc])
    exact disjPairGo_of_split ws hn R S 0 0 hR hS hdisj (fun r hr => Or.inr (Or.inr (hcov r hr))) (fun _ _ => ⟨by simp, by simp⟩)

lemma hNGOAL_inv (x : ℕ) (hx : M2 ^^^ x = M60) : x = NGOAL := by
  rw [← hNGOAL_def, ← hx, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]

lemma reach1_complete {ws : List ℕ} (hn : ws.Nodup)
    (h : live bopP uopP M60 1 ws.toFinset) : reach1 ws = true := by
  rcases h with h0 | ⟨a, ha, b, hb, hab, z, hz, hout, rest, hs, tail⟩ | ⟨a, ha, z, hz, hout, rest, hs, tail⟩
  · have := singleton_list hn h0; subst this; simp [reach1, orB_eq]
  · change insert z rest = {M60} at tail
    have hzr : z ∉ rest := fun hm => hout (by rw [hs]; simp [hm])
    have hr0 : rest = ∅ := by
      have hc := congrArg Finset.card tail
      rw [Finset.card_insert_of_notMem hzr, Finset.card_singleton] at hc
      exact Finset.card_eq_zero.mp (by omega)
    subst hr0
    have tail' : ({z} : Finset ℕ) = {M60} := by simpa using tail
    have hs' : ws.toFinset = {a, b} := by simpa using hs
    have hzg : z = M60 := Finset.singleton_injective tail'
    subst hzg
    have hlen : ws.length = 2 := by rw [← List.toFinset_card_of_nodup hn, hs', Finset.card_pair hab]
    match ws, hlen, hs' with
    | [x, y], _, hs' =>
      have hxy_fs : ({x, y} : Finset ℕ) = {a, b} := by simpa using hs'
      have hxy : (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by
        have hx : x ∈ ({a, b} : Finset ℕ) := hxy_fs ▸ by simp
        have hy : y ∈ ({a, b} : Finset ℕ) := hxy_fs ▸ by simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
        have hne : x ≠ y := by simpa using (List.nodup_cons.mp hn).1
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
          first | exact absurd rfl hne | exact Or.inl ⟨rfl, rfl⟩ | exact Or.inr ⟨rfl, rfl⟩
      simp only [bopP, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rcases hz.1 with he | he <;> simp [reach1, orB_eq, ← he]
      · rcases hz.1 with he | he
        · simp only [reach1, orB_eq, Bool.or_eq_true, Nat.beq_eq, land_eq]; left; rw [Nat.and_comm, ← he]
        · simp only [reach1, orB_eq, Bool.or_eq_true, Nat.beq_eq, lor_eq]; right; rw [Nat.or_comm, ← he]
  · change insert z rest = {M60} at tail
    have hzr : z ∉ rest := fun hm => hout (by rw [hs]; simp [hm])
    have hr0 : rest = ∅ := by
      have hc := congrArg Finset.card tail
      rw [Finset.card_insert_of_notMem hzr, Finset.card_singleton] at hc
      exact Finset.card_eq_zero.mp (by omega)
    subst hr0
    have tail' : ({z} : Finset ℕ) = {M60} := by simpa using tail
    have hs' : ws.toFinset = {a} := by simpa using hs
    have hzg : z = M60 := Finset.singleton_injective tail'
    subst hzg
    unfold uopP at hz; split at hz
    · rename_i hnt
      simp only [Finset.mem_filter, Finset.mem_singleton] at hz
      have hae : a = NGOAL := hNGOAL_inv a hz.1.symm
      subst hae
      have := singleton_list hn hs'; subst this; simp [reach1, orB_eq, hnt]
    · simp at hz

lemma mem_innerKids_app {d : Bool} {maxNext sz a b : ℕ} {ws pre : List ℕ} {preCut : ℕ} :
    ∀ (l1 acc : List ℕ) (accCut : ℕ) (post : List ℕ) (c : List ℕ),
      (c ∈ kidsBOne d maxNext sz ws a b (nsep d a) (nsep d b)
            (Nat.lor (Nat.lor preCut (Nat.lor accCut (ncuts d l1))) (ncuts d post))
            (rOf pre (l1.reverse ++ acc) post) (Nat.land a b) ∨
       c ∈ kidsBOne d maxNext sz ws a b (nsep d a) (nsep d b)
            (Nat.lor (Nat.lor preCut (Nat.lor accCut (ncuts d l1))) (ncuts d post))
            (rOf pre (l1.reverse ++ acc) post) (Nat.lor a b)) →
      c ∈ innerKids d maxNext sz ws a (nsep d a) pre preCut (l1 ++ (b :: post)) acc accCut := by
  intro l1; induction l1 with
  | nil =>
    intro acc accCut post c hc
    simp only [List.nil_append, innerKids, List.mem_append, List.reverse_nil, ncuts_nil, lor_eq, Nat.or_zero] at hc ⊢
    rcases hc with h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
  | cons y ys ih =>
    intro acc accCut post c hc
    simp only [List.cons_append, innerKids, List.mem_append]; right
    apply ih (y :: acc) (Nat.lor accCut (nsep d y)) post c
    simpa [List.reverse_cons, List.append_assoc, ncuts_cons, lor_eq, Nat.or_assoc] using hc

lemma mem_outerKids_app {d : Bool} {maxNext sz a b : ℕ} {ws : List ℕ} :
    ∀ (l0 acc : List ℕ) (accCut : ℕ) (l1 post : List ℕ) (c : List ℕ),
      (c ∈ kidsBOne d maxNext sz ws a b (nsep d a) (nsep d b)
            (Nat.lor (Nat.lor (Nat.lor accCut (ncuts d l0)) (ncuts d l1)) (ncuts d post))
            (rOf (l0.reverse ++ acc) l1.reverse post) (Nat.land a b) ∨
       c ∈ kidsBOne d maxNext sz ws a b (nsep d a) (nsep d b)
            (Nat.lor (Nat.lor (Nat.lor accCut (ncuts d l0)) (ncuts d l1)) (ncuts d post))
            (rOf (l0.reverse ++ acc) l1.reverse post) (Nat.lor a b)) →
      c ∈ outerKids d maxNext sz ws (l0 ++ (a :: (l1 ++ (b :: post)))) acc accCut := by
  intro l0; induction l0 with
  | nil =>
    intro acc accCut l1 post c hc
    simp only [List.nil_append, outerKids, List.mem_append, List.reverse_nil, ncuts_nil, lor_eq, Nat.or_zero] at hc ⊢
    left; exact mem_innerKids_app l1 [] 0 post c (by simpa [lor_eq, Nat.zero_or] using hc)
  | cons y ys ih =>
    intro acc accCut l1 post c hc
    simp only [List.cons_append, outerKids, List.mem_append]; right
    apply ih (y :: acc) (Nat.lor accCut (nsep d y)) l1 post c
    simpa [List.reverse_cons, List.append_assoc, ncuts_cons, lor_eq, Nat.or_assoc] using hc

lemma mem_uKids_app {d : Bool} {maxNext sz a : ℕ} {ws : List ℕ} :
    ∀ (l0 acc : List ℕ) (accCut : ℕ) (post : List ℕ) (c : List ℕ),
      c ∈ kidsUOne d maxNext sz ws a (Nat.lor (Nat.lor accCut (ncuts d l0)) (ncuts d post))
            ((l0.reverse ++ acc).reverse ++ post) →
      c ∈ uKids d maxNext sz ws (l0 ++ (a :: post)) acc accCut := by
  intro l0; induction l0 with
  | nil =>
    intro acc accCut post c hc
    simp only [List.nil_append, uKids, List.mem_append, List.reverse_nil, ncuts_nil, lor_eq, Nat.or_zero] at hc ⊢
    exact Or.inl hc
  | cons y ys ih =>
    intro acc accCut post c hc
    simp only [List.cons_append, uKids, List.mem_append]; right
    apply ih (y :: acc) (Nat.lor accCut (nsep d y)) post c
    simpa [List.reverse_cons, List.append_assoc, ncuts_cons, lor_eq, Nat.or_assoc] using hc

lemma split_two {ws : List ℕ} {a b : ℕ} (ha : a ∈ ws) (hb : b ∈ ws) (hab : a ≠ b) :
    ∃ l0 l1 post,
      ws = l0 ++ (a :: (l1 ++ (b :: post))) ∨ ws = l0 ++ (b :: (l1 ++ (a :: post))) := by
  induction ws with
  | nil => simp at ha
  | cons x xs ih =>
    rcases List.mem_cons.mp ha with rfl | ha'
    · have hb' : b ∈ xs := (List.mem_cons.mp hb).resolve_left (Ne.symm hab)
      obtain ⟨l1, post, hxs⟩ := List.append_of_mem hb'
      exact ⟨[], l1, post, Or.inl (by simp [hxs])⟩
    · rcases List.mem_cons.mp hb with rfl | hb'
      · obtain ⟨l1, post, hxs⟩ := List.append_of_mem ha'
        exact ⟨[], l1, post, Or.inr (by simp [hxs])⟩
      · obtain ⟨l0, l1, post, h | h⟩ := ih ha' hb'
        · exact ⟨x :: l0, l1, post, Or.inl (by simp [h])⟩
        · exact ⟨x :: l0, l1, post, Or.inr (by simp [h])⟩

lemma isFresh_true {w : ℕ} {ws : List ℕ} (h0 : w ≠ 0) (h1 : w ≠ M2) (hm : w ∉ ws) :
    isFresh w ws = true := by
  unfold isFresh; simp only [brec, memN_eq]
  have hb0 : Nat.beq w 0 = false := by
    cases h : Nat.beq w 0
    · rfl
    · exact absurd (Nat.beq_eq.mp h) h0
  have hb1 : Nat.beq w M2 = false := by
    cases h : Nat.beq w M2
    · rfl
    · exact absurd (Nat.beq_eq.mp h) h1
  simp [hb0, hb1, hm]

lemma ncuts_ins (d : Bool) (w : ℕ) (l : List ℕ) : ncuts d (ins w l) = nsep d w ||| ncuts d l := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [testBit_ncuts, Nat.testBit_lor, testBit_ncuts]
  cases h : (nsep d w).testBit r
  · simp only [Bool.false_or]; apply Bool.eq_iff_iff.mpr; simp [(ins_perm w l).mem_iff, h]
  · simp only [Bool.true_or]; apply Bool.eq_iff_iff.mpr; simp [(ins_perm w l).mem_iff, h]

theorem step_kidsL {k : ℕ} {ws : List ℕ} (hn : ws.Nodup) (h : live bopP uopP M60 (k + 2) ws.toFinset)
    (hng : ws ≠ [M60]) :
    ∃ c ∈ kidsL (k + 1) ws, c.Nodup ∧ live bopP uopP M60 (k + 1) c.toFinset := by
  rcases first_live h with done | ⟨a, ha, b, hb, hab, z, hz, hout, rest, hs, tail⟩ |
      ⟨a, ha, z, hz, hout, rest, hs, tail⟩
  · exact absurd (singleton_list hn done) hng
  · have hcard := live_card h; rw [List.toFinset_card_of_nodup hn] at hcard
    have htcard := live_card tail
    have hzr : z ∉ rest := fun hm => hout (by rw [hs]; simp [hm])
    rw [Finset.card_insert_of_notMem hzr] at htcard
    have hzp : z ≠ 0 ∧ z ≠ M2 := (Finset.mem_filter.mp hz).2
    have hfr : isFresh z ws = true := isFresh_true hzp.1 hzp.2 (fun hm => hout (List.mem_toFinset.mpr hm))
    have go : ∀ {d : Bool} {a b : ℕ} {l0 l1 post : List ℕ},
        ws = l0 ++ (a :: (l1 ++ (b :: post))) →
        ws.toFinset = insert a (insert b rest) →
        z ∈ bopP a b →
        (∀ (c : List ℕ), c.Nodup → c.toFinset = insert z rest → ncuts d c = M60) →
        ∃ c ∈ outerKids d (k + 2) ws.length ws ws [] 0, c.Nodup ∧ live bopP uopP M60 (k + 1) c.toFinset := by
      intro d a b l0 l1 post hws hset hz' hcut_c
      let r := l0 ++ (l1 ++ post)
      have hperm : ws.Perm (a :: b :: r) := by
        rw [hws]
        have p1 : (l0 ++ (a :: (l1 ++ (b :: post)))).Perm (a :: (l0 ++ (l1 ++ (b :: post)))) := List.perm_middle
        have p2 : (l0 ++ (l1 ++ (b :: post))).Perm (b :: (l0 ++ (l1 ++ post))) := by
          simpa [List.append_assoc] using (List.perm_middle (l₁ := l0 ++ l1) (a := b) (l₂ := post))
        exact p1.trans (p2.cons a)
      have habr := hperm.nodup_iff.mp hn
      have hr_nd : r.Nodup := (List.nodup_cons.mp (List.nodup_cons.mp habr).2).2
      have ha_nr : a ∉ r := fun hm => (List.nodup_cons.mp habr).1 (List.mem_cons_of_mem _ hm)
      have hb_nr : b ∉ r := (List.nodup_cons.mp (List.nodup_cons.mp habr).2).1
      have hab' : a ≠ b := fun he => (List.nodup_cons.mp habr).1 (by simp [he])
      have hr_len : ws.length = r.length + 2 := by simpa using hperm.length_eq
      have hbase_cut : Nat.lor (Nat.lor (Nat.lor 0 (ncuts d l0)) (ncuts d l1)) (ncuts d post) = ncuts d r := by
        simp [r, ncuts_append, Nat.or_assoc]
      have henne : ∀ v, v ∈ r ↔ v ∈ rest ∧ v ≠ a ∧ v ≠ b := by
        intro v
        have hbase : ws.toFinset = insert a (insert b r.toFinset) := by ext x; simp [hperm.mem_iff]
        have he : (v ∈ insert a (insert b r.toFinset)) ↔ v ∈ insert a (insert b rest) := by rw [← hbase, ← hset]
        simp only [Finset.mem_insert, List.mem_toFinset] at he
        constructor
        · intro hv
          have hne1 : v ≠ a := fun h => ha_nr (h ▸ hv)
          have hne2 : v ≠ b := fun h => hb_nr (h ▸ hv)
          rcases he.mp (Or.inr (Or.inr hv)) with h1 | h2 | hr
          · exact absurd h1 hne1
          · exact absurd h2 hne2
          · exact ⟨hr, hne1, hne2⟩
        · rintro ⟨hv, hne1, hne2⟩
          rcases he.mpr (Or.inr (Or.inr hv)) with h1 | h2 | hr
          · exact absurd h1 hne1
          · exact absurd h2 hne2
          · exact hr
      have hchoose : ∃ kept : List ℕ, kept.Nodup ∧ kept.toFinset = rest ∧
          ((kept = r ∧ ws.length - 1 ≤ k + 2) ∨
           (kept = ins a r ∧ ws.length ≤ k + 2) ∨
           (kept = ins b r ∧ ws.length ≤ k + 2) ∨
           (kept = ins a (ins b r) ∧ ws.length + 1 ≤ k + 2)) := by
        by_cases ha' : a ∈ rest <;> by_cases hb' : b ∈ rest
        · have hnd : (ins a (ins b r)).Nodup := ins_nodup (by simp [mem_ins, hab', ha_nr]) (ins_nodup hb_nr hr_nd)
          have hfs : (ins a (ins b r)).toFinset = rest := by
            ext v; simp [ins_toFinset, henne]; by_cases h1 : v = a <;> by_cases h2 : v = b <;> simp_all
          have hrcard : rest.card = r.length + 2 := by rw [← hfs, List.toFinset_card_of_nodup hnd, ins_length, ins_length]
          exact ⟨ins a (ins b r), hnd, hfs, Or.inr (Or.inr (Or.inr ⟨rfl, by omega⟩))⟩
        · have hnd : (ins a r).Nodup := ins_nodup ha_nr hr_nd
          have hfs : (ins a r).toFinset = rest := by
            ext v; simp [ins_toFinset, henne]; by_cases h1 : v = a <;> by_cases h2 : v = b <;> simp_all
          have hrcard : rest.card = r.length + 1 := by rw [← hfs, List.toFinset_card_of_nodup hnd, ins_length]
          exact ⟨ins a r, hnd, hfs, Or.inr (Or.inl ⟨rfl, by omega⟩)⟩
        · have hnd : (ins b r).Nodup := ins_nodup hb_nr hr_nd
          have hfs : (ins b r).toFinset = rest := by
            ext v; simp [ins_toFinset, henne]; by_cases h1 : v = a <;> by_cases h2 : v = b <;> simp_all
          have hrcard : rest.card = r.length + 1 := by rw [← hfs, List.toFinset_card_of_nodup hnd, ins_length]
          exact ⟨ins b r, hnd, hfs, Or.inr (Or.inr (Or.inl ⟨rfl, by omega⟩))⟩
        · exact ⟨r, hr_nd, by ext v; simp [henne]; by_cases h1 : v = a <;> by_cases h2 : v = b <;> simp_all,
            Or.inl ⟨rfl, by omega⟩⟩
      obtain ⟨kept, hnk, hfk, hform⟩ := hchoose
      have hz_nk : z ∉ kept := fun hm => hzr (hfk ▸ List.mem_toFinset.mpr hm)
      let c := ins z kept
      have hnc : c.Nodup := ins_nodup hz_nk hnk
      have hfc : c.toFinset = insert z rest := by rw [ins_toFinset, hfk]
      have hlive_c : live bopP uopP M60 (k + 1) c.toFinset := hfc ▸ tail
      have hcut : ncuts d c = M60 := hcut_c c hnc hfc
      have hmem_chk : ∀ chkT chkS : Bool,
          (chkT = true → c.length = k + 2) → (chkS = true → c.length = k + 1) →
          c ∈ keepChk chkT chkS c := by
        intro chkT chkS hT hS; unfold keepChk; cases chkT
        · simp only [Bool.false_eq_true, ↓reduceIte]
          cases chkS
          · simp
          · have hd := disjPair_of_live hnc hlive_c (hS rfl); simp [hd]
        · have h0 := ncuts0_of_live hnc hlive_c (Or.inr (hT rfl)); simp [h0]
      have hbin : c ∈ kidsBOne d (k + 2) ws.length ws a b (nsep d a) (nsep d b) (ncuts d r) r z := by
        unfold kidsBOne
        simp only [hfr, ↓reduceIte, List.mem_append]
        rcases hform with ⟨rfl, hle⟩ | ⟨rfl, hle⟩ | ⟨rfl, hle⟩ | ⟨rfl, hle⟩
        · have hq : nsep d z ||| ncuts d r = M60 := by simpa [c, ncuts_ins] using hcut
          left; left; left
          have hcond : (Nat.ble (Nat.sub ws.length 1) (k + 2) && Nat.beq (Nat.lor (nsep d z) (ncuts d r)) M60) = true := by
            simp [Nat.ble_eq, hle, hq]
          simp only [hcond, ↓reduceIte]
          exact hmem_chk false (d && Nat.beq ws.length (k + 2)) (by simp) (fun h => by
            have heq : ws.length = k + 2 := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2
            simp [c, ins_length]; omega)
        · have hq : (nsep d z ||| ncuts d r) ||| nsep d a = M60 := by
            have hc' : nsep d z ||| (nsep d a ||| ncuts d r) = M60 := by simpa [c, ncuts_ins] using hcut
            rw [← hc']; apply Nat.eq_of_testBit_eq; intro i
            simp only [Nat.testBit_lor]; cases (nsep d z).testBit i <;> cases (ncuts d r).testBit i <;> cases (nsep d a).testBit i <;> rfl
          left; left; right
          have hcond : (Nat.ble ws.length (k + 2) && Nat.beq (Nat.lor (Nat.lor (nsep d z) (ncuts d r)) (nsep d a)) M60) = true := by
            simp [Nat.ble_eq, hle, hq]
          simp only [hcond, ↓reduceIte]
          exact hmem_chk (d && Nat.beq ws.length (k + 2)) (d && Nat.beq (Nat.succ ws.length) (k + 2))
            (fun h => by have heq : ws.length = k + 2 := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp [c, ins_length]; omega)
            (fun h => by have heq : ws.length + 1 = k + 2 := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp [c, ins_length]; omega)
        · have hq : (nsep d z ||| ncuts d r) ||| nsep d b = M60 := by
            have hc' : nsep d z ||| (nsep d b ||| ncuts d r) = M60 := by simpa [c, ncuts_ins] using hcut
            rw [← hc']; apply Nat.eq_of_testBit_eq; intro i
            simp only [Nat.testBit_lor]; cases (nsep d z).testBit i <;> cases (ncuts d r).testBit i <;> cases (nsep d b).testBit i <;> rfl
          left; right
          have hcond : (Nat.ble ws.length (k + 2) && Nat.beq (Nat.lor (Nat.lor (nsep d z) (ncuts d r)) (nsep d b)) M60) = true := by
            simp [Nat.ble_eq, hle, hq]
          simp only [hcond, ↓reduceIte]
          exact hmem_chk (d && Nat.beq ws.length (k + 2)) (d && Nat.beq (Nat.succ ws.length) (k + 2))
            (fun h => by have heq : ws.length = k + 2 := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp [c, ins_length]; omega)
            (fun h => by have heq : ws.length + 1 = k + 2 := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp [c, ins_length]; omega)
        · right
          have hcond : Nat.ble (Nat.succ ws.length) (k + 2) = true := Nat.ble_eq.mpr hle
          simp only [hcond, ↓reduceIte]
          exact hmem_chk (d && Nat.beq (Nat.succ ws.length) (k + 2)) (d && Nat.beq (Nat.succ (Nat.succ ws.length)) (k + 2))
            (fun h => by have heq : ws.length + 1 = k + 2 := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp [c, ins_length]; omega)
            (fun h => by have heq : ws.length + 2 = k + 2 := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp [c, ins_length]; omega)
      have hmem : c ∈ outerKids d (k + 2) ws.length ws ws [] 0 := by
        have htmp : c ∈ outerKids d (k + 2) ws.length ws (l0 ++ (a :: (l1 ++ (b :: post)))) [] 0 := by
          apply mem_outerKids_app l0 [] 0 l1 post c
          have hrEq : rOf (l0.reverse ++ []) l1.reverse post = r := by simp [rOf, r]
          rw [hrEq, hbase_cut, land_eq, lor_eq]
          have hzop := (Finset.mem_filter.mp hz').1
          simp only [Finset.mem_insert, Finset.mem_singleton] at hzop
          rcases hzop with rfl | rfl
          · exact Or.inl hbin
          · exact Or.inr hbin
        rwa [← hws] at htmp
      exact ⟨c, hmem, hnc, hlive_c⟩
    unfold kidsL; simp only [len_eq]
    split_ifs with htight hcut0
    · simp only [Bool.or_eq_true, Bool.not_eq_true', Nat.beq_eq] at htight
      have hcut_child : ∀ (c : List ℕ), c.Nodup → c.toFinset = insert z rest → ncuts false c = M60 := by
        intro c hnc hfc
        have hlc : live bopP uopP M60 (k + 1) c.toFinset := hfc ▸ tail
        rcases htight with hnt | hlen
        · exact ncuts0_of_live hnc hlc (Or.inl hnt)
        · have hwr : ws.length ≤ rest.card + 2 := by
            rw [← List.toFinset_card_of_nodup hn, hs]
            have h1 := Finset.card_insert_le a (insert b rest)
            have h2 := Finset.card_insert_le b rest; omega
          have hclen : c.length = k + 2 := by
            rw [← List.toFinset_card_of_nodup hnc, hfc, Finset.card_insert_of_notMem hzr]; omega
          exact ncuts0_of_live hnc hlc (Or.inr hclen)
      obtain ⟨l0, l1, post, hws | hws⟩ := split_two (List.mem_toFinset.mp ha) (List.mem_toFinset.mp hb) hab
      · exact go hws hs hz hcut_child
      · exact go hws (by rw [hs, Finset.insert_comm]) (bopP_comm a b ▸ hz) hcut_child
    · exfalso
      simp only [Bool.or_eq_true, Bool.not_eq_true', Nat.beq_eq] at htight
      have h0 := ncuts0_of_live hn h htight; simp [h0] at hcut0
    · obtain ⟨l0, l1, post, hws | hws⟩ := split_two (List.mem_toFinset.mp ha) (List.mem_toFinset.mp hb) hab
      · obtain ⟨c, hc, hnc, hlc⟩ := go hws hs hz (fun _ _ hfc => ncuts1_of_live (hfc ▸ tail))
        exact ⟨c, List.mem_append_left _ hc, hnc, hlc⟩
      · obtain ⟨c, hc, hnc, hlc⟩ := go hws (by rw [hs, Finset.insert_comm]) (bopP_comm a b ▸ hz) (fun _ _ hfc => ncuts1_of_live (hfc ▸ tail))
        exact ⟨c, List.mem_append_left _ hc, hnc, hlc⟩
  · have hnt : NT = true := by
      unfold uopP at hz; split at hz
      · assumption
      · simp at hz
    have hz_eq : z = M2 ^^^ a ∧ z ≠ 0 ∧ z ≠ M2 := by
      unfold uopP at hz; simp only [hnt, ↓reduceIte, Finset.mem_filter, Finset.mem_singleton] at hz; exact hz
    rcases hz_eq with ⟨rfl, hz0, hz1⟩
    have htcard := live_card tail
    have hzr : M2 ^^^ a ∉ rest := fun hm => hout (by rw [hs]; exact Finset.mem_insert_of_mem hm)
    rw [Finset.card_insert_of_notMem hzr] at htcard
    have hws_le : ws.length ≤ k + 2 := by
      rw [← List.toFinset_card_of_nodup hn, hs]; have := Finset.card_insert_le a rest; omega
    have hfr : isFresh (M2 ^^^ a) ws = true := isFresh_true hz0 hz1 (fun hm => hout (List.mem_toFinset.mpr hm))
    obtain ⟨l0, post, hws⟩ := List.append_of_mem (List.mem_toFinset.mp ha)
    let r := l0 ++ post
    have hperm : ws.Perm (a :: r) := by rw [hws]; exact List.perm_middle
    have har := hperm.nodup_iff.mp hn
    have ha_nr : a ∉ r := (List.nodup_cons.mp har).1
    have hr_nd : r.Nodup := (List.nodup_cons.mp har).2
    have hr_len : ws.length = r.length + 1 := by simpa using hperm.length_eq
    have hbase_cut : Nat.lor (Nat.lor 0 (ncuts true l0)) (ncuts true post) = ncuts true r := by simp [r, ncuts_append]
    have henne : ∀ v, v ∈ r ↔ v ∈ rest ∧ v ≠ a := by
      intro v
      have hbase : ws.toFinset = insert a r.toFinset := by ext x; simp [hperm.mem_iff]
      have he : (v ∈ insert a r.toFinset) ↔ v ∈ insert a rest := by rw [← hbase, ← hs]
      simp only [Finset.mem_insert, List.mem_toFinset] at he
      constructor
      · intro hv; have hne : v ≠ a := fun h => ha_nr (h ▸ hv)
        rcases he.mp (Or.inr hv) with h1 | hr
        · exact absurd h1 hne
        · exact ⟨hr, hne⟩
      · rintro ⟨hv, hne⟩
        rcases he.mpr (Or.inr hv) with h1 | hr
        · exact absurd h1 hne
        · exact hr
    have hchoose : ∃ kept : List ℕ, kept.Nodup ∧ kept.toFinset = rest ∧
        (kept = r ∨ (ws.length + 1 ≤ k + 2 ∧ kept = ins a r)) := by
      by_cases ha' : a ∈ rest
      · have hnd := ins_nodup ha_nr hr_nd
        have hfs : (ins a r).toFinset = rest := by
          ext v; simp [ins_toFinset, henne]; by_cases h1 : v = a <;> simp_all
        have hrcard : rest.card = r.length + 1 := by rw [← hfs, List.toFinset_card_of_nodup hnd, ins_length]
        exact ⟨ins a r, hnd, hfs, Or.inr ⟨by omega, rfl⟩⟩
      · exact ⟨r, hr_nd, by ext v; simp [henne]; by_cases h1 : v = a <;> simp_all, Or.inl rfl⟩
    obtain ⟨kept, hnk, hfk, hform⟩ := hchoose
    have hz_nk : M2 ^^^ a ∉ kept := fun hm => hzr (hfk ▸ List.mem_toFinset.mpr hm)
    let c := ins (M2 ^^^ a) kept
    have hnc : c.Nodup := ins_nodup hz_nk hnk
    have hfc : c.toFinset = insert (M2 ^^^ a) rest := by rw [ins_toFinset, hfk]
    have hlive_c : live bopP uopP M60 (k + 1) c.toFinset := hfc ▸ tail
    have hcut : ncuts true c = M60 := ncuts1_of_live hlive_c
    have hmem_chk : ∀ chkT chkS : Bool,
        (chkT = true → c.length = k + 2) → (chkS = true → c.length = k + 1) →
        c ∈ keepChk chkT chkS c := by
      intro chkT chkS hT hS; unfold keepChk; cases chkT
      · simp only [Bool.false_eq_true, ↓reduceIte]
        cases chkS
        · simp
        · have hd := disjPair_of_live hnc hlive_c (hS rfl); simp [hd]
      · have h0 := ncuts0_of_live hnc hlive_c (Or.inr (hT rfl)); simp [h0]
    have hun : c ∈ kidsUOne true (k + 2) ws.length ws a (ncuts true r) r := by
      unfold kidsUOne; rw [nneg, xor_eq]
      simp only [hfr, ↓reduceIte, List.mem_append]
      rcases hform with rfl | ⟨hkeep, rfl⟩
      · have hq : nsep true (M2 ^^^ a) ||| ncuts true r = M60 := by simpa [c, ncuts_ins] using hcut
        left
        have hcond : (Nat.ble ws.length (k + 2) && Nat.beq (Nat.lor (nsep true (M2 ^^^ a)) (ncuts true r)) M60) = true := by
          simp [Nat.ble_eq, hws_le, hq]
        simp only [hcond, ↓reduceIte]
        exact hmem_chk (true && Nat.beq ws.length (k + 2)) (true && Nat.beq (Nat.succ ws.length) (k + 2))
          (fun h => by have heq : ws.length = k + 2 := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp [c, ins_length]; omega)
          (fun h => by have heq : ws.length + 1 = k + 2 := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp [c, ins_length]; omega)
      · right
        have hcond : Nat.ble (Nat.succ ws.length) (k + 2) = true := Nat.ble_eq.mpr hkeep
        simp only [hcond, ↓reduceIte]
        exact hmem_chk (true && Nat.beq (Nat.succ ws.length) (k + 2)) (true && Nat.beq (Nat.succ (Nat.succ ws.length)) (k + 2))
          (fun h => by have heq : ws.length + 1 = k + 2 := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp [c, ins_length]; omega)
          (fun h => by have heq : ws.length + 2 = k + 2 := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp [c, ins_length]; omega)
    have hmem_un : c ∈ uKids true (k + 2) ws.length ws ws [] 0 := by
      have htmp : c ∈ uKids true (k + 2) ws.length ws (l0 ++ (a :: post)) [] 0 := by
        apply mem_uKids_app l0 [] 0 post c; rw [hbase_cut]; simpa [r] using hun
      rwa [← hws] at htmp
    unfold kidsL; simp only [len_eq, hnt, Bool.not_true, Bool.false_or]
    have hne_cap : Nat.beq ws.length (k + 3) = false := by
      cases hb : Nat.beq ws.length (k + 3)
      · rfl
      · have := Nat.beq_eq.mp hb; omega
    simp only [hne_cap, Bool.false_eq_true, ↓reduceIte]
    exact ⟨c, List.mem_append_right _ hmem_un, hnc, hlive_c⟩

theorem nopt_complete : ∀ k (ws : List ℕ), ws.Nodup → live bopP uopP M60 k ws.toFinset →
    nopt k ws = true := by
  intro k; induction k with
  | zero => intro ws hn h; simp [nopt, isGoal_eq, singleton_list hn h]
  | succ k ih =>
    cases k with
    | zero => exact fun ws hn h => reach1_complete hn h
    | succ k =>
      intro ws hn h
      change stepF (k + 1) (nopt (k + 1)) ws = true
      rw [stepF_eq, Bool.or_eq_true]
      by_cases hg : ws = [M60]
      · left; simp [hg]
      · right; rw [List.any_eq_true]
        obtain ⟨c, hc, hnc, hlc⟩ := step_kidsL hn h hg
        exact ⟨c, hc, ih c hnc hlc⟩

end FastP

section CircP

def enc : List Bool → ℕ
  | [] => 0
  | b :: l => b.toNat + 2 * enc l

theorem testBit_enc (l : List Bool) (i : ℕ) : (enc l).testBit i = l.getD i false := by
  induction l generalizing i with
  | nil => simp [enc]
  | cons b l ih =>
    cases i with
    | zero => simp only [enc, Nat.testBit_zero, List.getD_cons_zero]; cases b <;> simp
    | succ i =>
      rw [Nat.testBit_add_one, List.getD_cons_succ, ← ih i]
      congr 1; simp only [enc]; cases b
      · simp
      · simp; omega

def rows2P : List (Fin 5 × Fin 5) := [(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2),(3,1),(3,1),(3,1),(3,1),(3,1),(3,2),(3,2),(3,2),(3,2),(3,2),(3,2),(4,0),(4,0),(4,0),(4,0),(4,0),(4,0),(4,0),(4,3),(4,3),(4,3),(4,3),(4,3),(4,3),(4,3),(0,0),(0,2),(0,3),(0,4),(2,1),(4,1),(1,0),(1,2),(1,3),(1,4),(2,1),(4,1),(0,2),(1,2),(2,0),(2,1),(2,3),(2,4),(4,2),(2,1),(3,0),(3,3),(3,4),(4,1),(0,2),(1,2),(3,0),(3,3),(3,4),(4,2),(0,0),(1,0),(2,0),(3,0),(4,1),(4,2),(4,4),(0,3),(1,3),(2,3),(3,3),(4,1),(4,2),(4,4)]
def oneRow (p : Fin 5 × Fin 5) : List Bool := PEqualNP.Represents.oneEach p.1 p.2
def X2P : List (List Bool) := rows2P.map oneRow

def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

def beh (W : List (List Bool)) (i : ℕ) : ℕ := enc (W.map fun w => w.getD i false)

theorem getD_map_row (W : List (List Bool)) (i r : ℕ) :
    (W.map fun w => w.getD i false).getD r false = (W.getD r []).getD i false := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]; cases W[r]? <;> simp

theorem beh_testBit (W : List (List Bool)) (i r : ℕ) :
    (beh W i).testBit r = (W.getD r []).getD i false := by
  rw [beh, testBit_enc, getD_map_row]

theorem row_of_lt {W : List (List Bool)} {r : ℕ} (h : r < W.length) : W.getD r [] ∈ W := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]
  exact List.getElem_mem h

theorem row_of_ge {W : List (List Bool)} {r : ℕ} (h : W.length ≤ r) : W.getD r [] = [] := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]

theorem getD_step_ne {w : List Bool} {g : Gate} {i : ℕ} (hi : i ≠ w.length) :
    (step w g).getD i false = w.getD i false := by
  simp only [step, List.getD_eq_getElem?_getD]
  rcases Nat.lt_or_gt_of_ne hi with h | h
  · rw [List.getElem?_append_left h]
  · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by omega)]

theorem getD_step_eq {w : List Bool} {g : Gate} :
    (step w g).getD w.length false = g.op.eval (g.inputs.map fun i => w.getD i false) := by
  simp [step, List.getD_eq_getElem?_getD]

theorem mapstep_row (W : List (List Bool)) (g : Gate) (r : ℕ) :
    (W.map (fun w => step w g)).getD r [] = if r < W.length then step (W.getD r []) g else [] := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  by_cases h : r < W.length
  · simp [h]
  · simp [h]

theorem beh_old {W : List (List Bool)} {L : ℕ} (hl : ∀ w ∈ W, w.length = L) (g : Gate) {i : ℕ}
    (hi : i ≠ L) : beh (W.map (fun w => step w g)) i = beh W i := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [beh_testBit, beh_testBit, mapstep_row]
  by_cases h : r < W.length
  · simp only [h, ↓reduceIte]; rw [getD_step_ne (by rw [hl _ (row_of_lt h)]; exact hi)]
  · simp only [h, ↓reduceIte]; rw [row_of_ge (Nat.le_of_not_lt h)]

theorem beh_beyond {W : List (List Bool)} {L : ℕ} (hl : ∀ w ∈ W, w.length = L) {i : ℕ}
    (hi : L ≤ i) : beh W i = 0 := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [beh_testBit, Nat.zero_testBit]
  by_cases h : r < W.length
  · exact List.getD_eq_default _ _ (by rw [hl _ (row_of_lt h)]; exact hi)
  · rw [row_of_ge (Nat.le_of_not_lt h)]; rfl

theorem beh_lt2P {W : List (List Bool)} (hN : W.length = 2 * P) (i r : ℕ) (hr : 2 * P ≤ r) :
    (beh W i).testBit r = false := by
  rw [beh_testBit, row_of_ge (by omega)]; rfl

lemma land_M2 {x : ℕ} (hx : ∀ r, 2 * P ≤ r → x.testBit r = false) : x &&& M2 = x := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_land, testBit_M2]
  by_cases h : r < 2 * P <;> simp [h]; exact hx r (Nat.le_of_not_lt h)

lemma lor_M2 {x : ℕ} (hx : ∀ r, 2 * P ≤ r → x.testBit r = false) : x ||| M2 = M2 := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_lor, testBit_M2]
  by_cases h : r < 2 * P <;> simp [h]; exact hx r (Nat.le_of_not_lt h)

def okGateN (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2 ∧
  (NT = false → g.op ≠ GateOp.not)

theorem beh_new {W : List (List Bool)} {L : ℕ} (hl : ∀ w ∈ W, w.length = L)
    (hN : W.length = 2 * P) (g : Gate) (z : ℕ)
    (hz : ∀ r, (r < 2 * P → z.testBit r =
        g.op.eval (g.inputs.map fun i => (W.getD r []).getD i false)) ∧
      (2 * P ≤ r → z.testBit r = false)) :
    beh (W.map (fun w => step w g)) L = z := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [beh_testBit, mapstep_row]
  by_cases h : r < W.length
  · simp only [h, ↓reduceIte]
    have := getD_step_eq (w := W.getD r []) (g := g)
    rw [hl _ (row_of_lt h)] at this
    rw [this, (hz r).1 (hN ▸ h)]
  · simp only [h, ↓reduceIte]; rw [(hz r).2 (by omega)]; rfl

def inAvail (av : Finset ℕ) (x : ℕ) : Prop := x = 0 ∨ x = M2 ∨ x ∈ av

theorem gate_stepP {W : List (List Bool)} {L : ℕ} (hl : ∀ w ∈ W, w.length = L)
    (hN : W.length = 2 * P) (av : Finset ℕ) (hinv : ∀ i, inAvail av (beh W i))
    (g : Gate) (hg : okGateN g) :
    ∃ z, (inAvail av z ∨ (∃ a ∈ av, ∃ b ∈ av, a ≠ b ∧ z ∈ bopP a b) ∨
        (∃ a ∈ av, z ∈ uopP a)) ∧
      beh (W.map (fun w => step w g)) L = z := by
  obtain ⟨op, inputs⟩ := g
  obtain ⟨hop, hlen, hnt_g⟩ := hg
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  simp only at hlen hnt_g
  have hi := beh_lt2P hN
  have hmk : ∀ r, 2 * P ≤ r → M2.testBit r = false := fun r hr => by rw [testBit_M2]; simp; omega
  have hmk' : ∀ r, r < 2 * P → M2.testBit r = true := fun r hr => by rw [testBit_M2]; simp; omega
  match inputs, hlen with
  | [], _ =>
    rcases hop with rfl | rfl | rfl
    · refine ⟨M2, Or.inl (Or.inr (Or.inl rfl)), beh_new hl hN _ _ ?_⟩
      intro r; exact ⟨fun hr => by simp [hmk' r hr, GateOp.eval], hmk r⟩
    · refine ⟨0, Or.inl (Or.inl rfl), beh_new hl hN _ _ ?_⟩
      intro r; exact ⟨fun _ => by simp [GateOp.eval], fun _ => by simp⟩
    · refine ⟨M2, Or.inl (Or.inr (Or.inl rfl)), beh_new hl hN _ _ ?_⟩
      intro r; exact ⟨fun hr => by simp [hmk' r hr, GateOp.eval], hmk r⟩
  | [i], _ =>
    rcases hop with rfl | rfl | rfl
    · refine ⟨beh W i, Or.inl (hinv i), beh_new hl hN _ _ ?_⟩
      intro r; exact ⟨fun _ => by simp [beh_testBit, GateOp.eval], hi i r⟩
    · refine ⟨beh W i, Or.inl (hinv i), beh_new hl hN _ _ ?_⟩
      intro r; exact ⟨fun _ => by simp [beh_testBit, GateOp.eval], hi i r⟩
    · have hnt_t : NT = true := by
        cases h : NT
        · exact absurd rfl (hnt_g h)
        · rfl
      refine ⟨M2 ^^^ beh W i, ?_, beh_new hl hN _ _ ?_⟩
      · rcases hinv i with h0 | h1 | hmem
        · left; right; left; simp [h0]
        · left; left; simp [h1]
        · by_cases hz0 : M2 ^^^ beh W i = 0
          · exact Or.inl (Or.inl hz0)
          · by_cases hz1 : M2 ^^^ beh W i = M2
            · exact Or.inl (Or.inr (Or.inl hz1))
            · exact Or.inr (Or.inr ⟨beh W i, hmem, by unfold uopP; simp only [hnt_t, ↓reduceIte]; exact Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _, hz0, hz1⟩⟩)
      · intro r; exact ⟨fun hr => by simp [Nat.testBit_xor, hmk' r hr, beh_testBit, GateOp.eval],
          fun hr => by simp [Nat.testBit_xor, hmk r hr, hi i r hr]⟩
  | [i, j], _ =>
    rcases hop with rfl | rfl | rfl
    · refine ⟨beh W i &&& beh W j, ?_, beh_new hl hN _ _ ?_⟩
      · by_cases hz0 : beh W i &&& beh W j = 0
        · exact Or.inl (Or.inl hz0)
        · by_cases hz1 : beh W i &&& beh W j = M2
          · exact Or.inl (Or.inr (Or.inl hz1))
          · rcases hinv i with hi0 | hi1 | him
            · simp [hi0] at hz0
            · left; rw [hi1, Nat.and_comm, land_M2 (hi j)]; exact hinv j
            · rcases hinv j with hj0 | hj1 | hjm
              · simp [hj0] at hz0
              · left; rw [hj1, land_M2 (hi i)]; exact hinv i
              · by_cases he : beh W i = beh W j
                · left; rw [he, Nat.and_self]; exact hinv j
                · exact Or.inr (Or.inl ⟨_, him, _, hjm, he, by unfold bopP; exact Finset.mem_filter.mpr ⟨by simp, hz0, hz1⟩⟩)
      · intro r; exact ⟨fun _ => by simp [beh_testBit, GateOp.eval],
          fun hr => by simp [hi i r hr]⟩
    · refine ⟨beh W i ||| beh W j, ?_, beh_new hl hN _ _ ?_⟩
      · by_cases hz0 : beh W i ||| beh W j = 0
        · exact Or.inl (Or.inl hz0)
        · by_cases hz1 : beh W i ||| beh W j = M2
          · exact Or.inl (Or.inr (Or.inl hz1))
          · rcases hinv i with hi0 | hi1 | him
            · left; rw [hi0, Nat.zero_or]; exact hinv j
            · rw [hi1, Nat.or_comm, lor_M2 (hi j)] at hz1; exact absurd rfl hz1
            · rcases hinv j with hj0 | hj1 | hjm
              · left; rw [hj0, Nat.or_zero]; exact hinv i
              · rw [hj1, lor_M2 (hi i)] at hz1; exact absurd rfl hz1
              · by_cases he : beh W i = beh W j
                · left; rw [he, Nat.or_self]; exact hinv j
                · exact Or.inr (Or.inl ⟨_, him, _, hjm, he, by unfold bopP; exact Finset.mem_filter.mpr ⟨by simp, hz0, hz1⟩⟩)
      · intro r; exact ⟨fun _ => by simp [beh_testBit, GateOp.eval],
          fun hr => by simp [hi i r hr, hi j r hr]⟩
    · have hnt_t : NT = true := by
        cases h : NT
        · exact absurd rfl (hnt_g h)
        · rfl
      refine ⟨M2 ^^^ beh W i, ?_, beh_new hl hN _ _ ?_⟩
      · rcases hinv i with h0 | h1 | hmem
        · left; right; left; simp [h0]
        · left; left; simp [h1]
        · by_cases hz0 : M2 ^^^ beh W i = 0
          · exact Or.inl (Or.inl hz0)
          · by_cases hz1 : M2 ^^^ beh W i = M2
            · exact Or.inl (Or.inr (Or.inl hz1))
            · exact Or.inr (Or.inr ⟨beh W i, hmem, by unfold uopP; simp only [hnt_t, ↓reduceIte]; exact Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _, hz0, hz1⟩⟩)
      · intro r; exact ⟨fun hr => by simp [Nat.testBit_xor, hmk' r hr, beh_testBit, GateOp.eval],
          fun hr => by simp [Nat.testBit_xor, hmk r hr, hi i r hr]⟩
  | _ :: _ :: _ :: _, h => simp at h

def stepAll (gs : List Gate) (W : List (List Bool)) : List (List Bool) :=
  gs.foldl (fun W g => W.map (fun w => step w g)) W

theorem stepAll_eq (gs : List Gate) :
    ∀ W, stepAll gs W = W.map (fun w => gs.foldl step w) := by
  induction gs with
  | nil => intro W; simp [stepAll]
  | cons g gs ih => intro W; show stepAll gs (W.map (fun w => step w g)) = _; rw [ih, List.map_map]; rfl

theorem to_buildP (gs : List Gate) (hg : ∀ g ∈ gs, okGateN g) :
    ∀ (L : ℕ) (W : List (List Bool)) (av : Finset ℕ), (∀ w ∈ W, w.length = L) → W.length = 2 * P →
      (∀ i, inAvail av (beh W i)) → ∀ o, beh (stepAll gs W) o = M60 →
      build bopP uopP M60 gs.length av := by
  induction gs with
  | nil =>
    intro L W av _ _ hinv o ho
    rcases (ho ▸ hinv o) with h0 | h1 | hmem
    · exact absurd h0 hM60_proper.1
    · exact absurd h1 hM60_proper.2
    · exact hmem
  | cons g gs ih =>
    intro L W av hl hN hinv o ho
    obtain ⟨z, hz, hbz⟩ := gate_stepP hl hN av hinv g (hg g (by simp))
    have hl' : ∀ w ∈ W.map (fun w => step w g), w.length = L + 1 := by
      intro w hw; obtain ⟨w0, hw0, rfl⟩ := List.mem_map.mp hw; simp [step, hl w0 hw0]
    have hN' : (W.map (fun w => step w g)).length = 2 * P := by simp [hN]
    rw [List.length_cons]
    rcases hz with hin | ⟨a, ha, b, hb, hab, hz⟩ | ⟨a, ha, hz⟩
    · have hinv' : ∀ i, inAvail av (beh (W.map (fun w => step w g)) i) := by
        intro i; by_cases hi : i = L
        · subst hi; rw [hbz]; exact hin
        · rw [beh_old hl g hi]; exact hinv i
      exact Or.inl (ih (fun g hg' => hg g (List.mem_cons_of_mem _ hg')) (L + 1) _ av hl' hN' hinv' o ho)
    · have hinv' : ∀ i, inAvail (insert z av) (beh (W.map (fun w => step w g)) i) := by
        intro i; by_cases hi : i = L
        · subst hi; rw [hbz]; exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
        · rw [beh_old hl g hi]
          rcases hinv i with h0 | h1 | hm
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
      exact Or.inr (Or.inl ⟨a, ha, b, hb, hab, z, hz,
        ih (fun g hg' => hg g (List.mem_cons_of_mem _ hg')) (L + 1) _ (insert z av) hl' hN' hinv' o ho⟩)
    · have hinv' : ∀ i, inAvail (insert z av) (beh (W.map (fun w => step w g)) i) := by
        intro i; by_cases hi : i = L
        · subst hi; rw [hbz]; exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
        · rw [beh_old hl g hi]
          rcases hinv i with h0 | h1 | hm
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
      exact Or.inr (Or.inr ⟨a, ha, z, hz,
        ih (fun g hg' => hg g (List.mem_cons_of_mem _ hg')) (L + 1) _ (insert z av) hl' hN' hinv' o ho⟩)

def INP2P : List ℕ := [bigNat_9, bigNat_4, bigNat_5, bigNat_6, bigNat_7, bigNat_12, bigNat_10, bigNat_11, bigNat_13, bigNat_8]
def okRoot (l : List ℕ) : Bool :=
  !l.isEmpty && Nat.ble l.length (8 + 1) &&
    Nat.beq (ncuts (NT && !Nat.beq l.length (8 + 1)) l) M60 &&
    (if NT && Nat.beq l.length 8 then disjPair l else true)
def ROOTS : List (List ℕ) := INP2P.sublists.filter okRoot

lemma hX2P_len : X2P.length = 2 * P := by decide +kernel
lemma hX2P_wlen : ∀ w ∈ X2P, w.length = 10 := by decide +kernel
lemma hINP2P_nd : INP2P.Nodup := by decide +kernel
lemma hINP2P_cov : (List.range 10).all (fun i =>
    let x := beh X2P i
    Nat.beq x 0 || Nat.beq x M2 || INP2P.contains x) = true := by decide +kernel
lemma hGOAL_eq : enc (rows2P.map (fun p => (9637954 : ℕ).testBit (5 * p.1.val + p.2.val))) = M60 := by decide +kernel

theorem all_step {α : Type} (l : List α) (p : α → Bool) (i m : ℕ) (h1 : ((l.drop i).take m).all p = true)
    (h2 : (l.drop (i + m)).all p = true) : (l.drop i).all p = true := by
  have h := List.take_append_drop m (l.drop i)
  rw [← h, List.all_append, h1, List.drop_drop, h2]; rfl
theorem all_nil_of {α : Type} (l : List α) (p : α → Bool) (h : l.isEmpty = true) : l.all p = true := by
  cases l with
  | nil => rfl
  | cons a t => cases h
def state_0 : List ℕ := [bigNat_4, bigNat_5, bigNat_6, bigNat_7, bigNat_10, bigNat_11, bigNat_13]

def wire_10 : ℕ := (Nat.lor (Nat.shiftLeft 0x60c30 64) 0x33cf00000000fff)

def state_1 : List ℕ := [wire_10, bigNat_6, bigNat_7, bigNat_10, bigNat_11, bigNat_13]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem clear_1 : nopt 7 state_1 = false := by decide +kernel

def wire_11 : ℕ := (Nat.lor (Nat.shiftLeft 0x428630 64) 0x4308f0003f07f03f)

def state_2 : List ℕ := [bigNat_5, bigNat_6, bigNat_7, bigNat_10, wire_11, bigNat_13]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem clear_2 : nopt 7 state_2 = false := by decide +kernel

def wire_12 : ℕ := (Nat.lor (Nat.shiftLeft 0x830514 64) 0x2120f0000000003f)

def state_3 : List ℕ := [bigNat_5, bigNat_6, bigNat_7, bigNat_10, bigNat_11, wire_12]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem clear_3 : nopt 7 state_3 = false := by decide +kernel

def wire_13 : ℕ := (Nat.lor (Nat.shiftLeft 0x448a30 64) 0x433c20003f07ffc0)

def state_4 : List ℕ := [bigNat_4, bigNat_6, bigNat_7, bigNat_10, wire_13, bigNat_13]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem clear_4 : nopt 7 state_4 = false := by decide +kernel

def wire_14 : ℕ := (Nat.lor (Nat.shiftLeft 0x850924 64) 0x223c800000000fc0)

def state_5 : List ℕ := [bigNat_4, bigNat_6, bigNat_7, bigNat_10, bigNat_11, wire_14]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem clear_5 : nopt 7 state_5 = false := by decide +kernel

def wire_15 : ℕ := (Nat.lor (Nat.shiftLeft 0x285008 64) 0xbcc3000000ffffff)

def state_6 : List ℕ := [bigNat_4, bigNat_5, bigNat_7, wire_15, bigNat_11, bigNat_13]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem clear_6 : nopt 7 state_6 = false := by decide +kernel

def wire_16 : ℕ := (Nat.lor (Nat.shiftLeft 0x891104 64) 0xbc6180000007f000)

def state_7 : List ℕ := [bigNat_4, bigNat_5, bigNat_7, bigNat_10, bigNat_11, wire_16]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem clear_7 : nopt 7 state_7 = false := by decide +kernel

def wire_17 : ℕ := (Nat.lor (Nat.shiftLeft 0x9121c7 64) 0x202080003ff80000)

def state_8 : List ℕ := [bigNat_4, bigNat_5, bigNat_6, bigNat_10, bigNat_11, wire_17]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem clear_8 : nopt 7 state_8 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem clear_0 : nopt 8 state_0 = false := by
  change stepF 7 (nopt 7) state_0 = false
  rw [stepF_eq]
  have hg : (state_0 == [M60]) = false := by decide +kernel
  have hc : kidsL 7 state_0 = [state_1, state_2, state_3, state_4, state_5, state_6, state_7, state_8] := by decide +kernel
  rw [hg, Bool.false_or, hc]
  simp only [List.any_cons, List.any_nil, Bool.false_or, clear_1, clear_2, clear_3, clear_4, clear_5, clear_6, clear_7, clear_8]

def state_9 : List ℕ := [bigNat_9, bigNat_6, bigNat_7, bigNat_12, bigNat_10, bigNat_11, bigNat_8]

def wire_18 : ℕ := (Nat.lor (Nat.shiftLeft 0x83c41 64) 0xbc45101fc007f000)

def state_10 : List ℕ := [wire_18, bigNat_7, bigNat_12, bigNat_10, bigNat_11, bigNat_8]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem clear_10 : nopt 7 state_10 = false := by decide +kernel

def wire_19 : ℕ := (Nat.lor (Nat.shiftLeft 0x103dc7 64) 0x404101ffff80000)

def state_11 : List ℕ := [bigNat_6, wire_19, bigNat_12, bigNat_10, bigNat_11, bigNat_8]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem clear_11 : nopt 7 state_11 = false := by decide +kernel

def wire_20 : ℕ := (Nat.lor (Nat.shiftLeft 0x1e3cc3 64) 0x14145fffc0000000)

def state_12 : List ℕ := [bigNat_6, bigNat_7, wire_20, bigNat_10, bigNat_11, bigNat_8]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem clear_12 : nopt 7 state_12 = false := by decide +kernel

def wire_21 : ℕ := (Nat.lor (Nat.shiftLeft 0x1e1082 64) 0xbc514fe00007f000)

def state_13 : List ℕ := [bigNat_9, bigNat_7, wire_21, bigNat_10, bigNat_11, bigNat_8]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem clear_13 : nopt 7 state_13 = false := by decide +kernel

def wire_22 : ℕ := (Nat.lor (Nat.shiftLeft 0x1e21c7 64) 0x10104fe03ff80000)

def state_14 : List ℕ := [bigNat_9, bigNat_6, wire_22, bigNat_10, bigNat_11, bigNat_8]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem clear_14 : nopt 7 state_14 = false := by decide +kernel

def wire_23 : ℕ := (Nat.lor (Nat.shiftLeft 0xe1c238 64) 0x438a2fffff07f000)

def state_15 : List ℕ := [bigNat_9, bigNat_6, bigNat_7, bigNat_12, bigNat_10, wire_23]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem clear_15 : nopt 7 state_15 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem clear_9 : nopt 8 state_9 = false := by
  change stepF 7 (nopt 7) state_9 = false
  rw [stepF_eq]
  have hg : (state_9 == [M60]) = false := by decide +kernel
  have hc : kidsL 7 state_9 = [state_10, state_11, state_12, state_13, state_14, state_15] := by decide +kernel
  rw [hg, Bool.false_or, hc]
  simp only [List.any_cons, List.any_nil, Bool.false_or, clear_10, clear_11, clear_12, clear_13, clear_14, clear_15]

def state_16 : List ℕ := [bigNat_9, bigNat_4, bigNat_5, bigNat_6, bigNat_7, bigNat_12, bigNat_10, bigNat_11, bigNat_8]

def wire_24 : ℕ := (Nat.lor (Nat.shiftLeft 0x23c51 64) 0x504f01fc000003f)

def state_17 : List ℕ := [wire_24, bigNat_5, bigNat_6, bigNat_7, bigNat_12, bigNat_10, bigNat_11, bigNat_8]

def wire_25 : ℕ := (Nat.lor (Nat.shiftLeft 0x63c71 64) 0x73cf01fc0000fff)

def state_18 : List ℕ := [wire_25, bigNat_6, bigNat_7, bigNat_12, bigNat_10, bigNat_11, bigNat_8]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem clear_18 : nopt 6 state_18 = false := by decide +kernel

def wire_26 : ℕ := (Nat.lor (Nat.shiftLeft 0x1e3cd3 64) 0x1514ffffc000003f)

def state_19 : List ℕ := [bigNat_5, bigNat_6, bigNat_7, wire_26, bigNat_10, bigNat_11, bigNat_8]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem clear_19 : nopt 6 state_19 = false := by decide +kernel

def wire_27 : ℕ := (Nat.lor (Nat.shiftLeft 0x1e08a2 64) 0x123c4fe000000fc0)

def state_20 : List ℕ := [wire_24, bigNat_6, bigNat_7, wire_27, bigNat_10, bigNat_11, bigNat_8]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem clear_20 : nopt 6 state_20 = false := by decide +kernel

def state_21 : List ℕ := [wire_24, bigNat_6, bigNat_7, bigNat_12, bigNat_10, wire_13, bigNat_8]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem clear_21 : nopt 6 state_21 = false := by decide +kernel

def state_22 : List ℕ := [wire_24, bigNat_5, bigNat_7, wire_21, bigNat_10, bigNat_11, bigNat_8]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem clear_22 : nopt 6 state_22 = false := by decide +kernel

def state_23 : List ℕ := [wire_24, bigNat_5, bigNat_7, bigNat_12, wire_15, bigNat_11, bigNat_8]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem clear_23 : nopt 6 state_23 = false := by decide +kernel

def state_24 : List ℕ := [wire_24, bigNat_5, bigNat_6, wire_22, bigNat_10, bigNat_11, bigNat_8]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem clear_24 : nopt 6 state_24 = false := by decide +kernel

def wire_28 : ℕ := (Nat.lor (Nat.shiftLeft 0xe1c208 64) 0xc8c30fffc0f80fff)

def state_25 : List ℕ := [wire_24, bigNat_5, bigNat_6, bigNat_7, bigNat_12, bigNat_11, wire_28]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem clear_25 : nopt 6 state_25 = false := by decide +kernel

def state_26 : List ℕ := [wire_24, bigNat_5, bigNat_6, bigNat_7, bigNat_12, bigNat_10, wire_23]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem clear_26 : nopt 6 state_26 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem clear_17 : nopt 7 state_17 = false := by
  change stepF 6 (nopt 6) state_17 = false
  rw [stepF_eq]
  have hg : (state_17 == [M60]) = false := by decide +kernel
  have hc : kidsL 6 state_17 = [state_18, state_19, state_20, state_21, state_22, state_23, state_24, state_25, state_26] := by decide +kernel
  rw [hg, Bool.false_or, hc]
  simp only [List.any_cons, List.any_nil, Bool.false_or, clear_18, clear_19, clear_20, clear_21, clear_22, clear_23, clear_24, clear_25, clear_26]

def wire_29 : ℕ := (Nat.lor (Nat.shiftLeft 0x43c61 64) 0x63c101fc0000fc0)

def state_27 : List ℕ := [bigNat_4, wire_29, bigNat_6, bigNat_7, bigNat_12, bigNat_10, bigNat_11, bigNat_8]

def wire_30 : ℕ := (Nat.lor (Nat.shiftLeft 0x1e0492 64) 0x1110ffe00000003f)

def state_28 : List ℕ := [wire_29, bigNat_6, bigNat_7, wire_30, bigNat_10, bigNat_11, bigNat_8]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem clear_28 : nopt 6 state_28 = false := by decide +kernel

def state_29 : List ℕ := [wire_29, bigNat_6, bigNat_7, bigNat_12, bigNat_10, wire_11, bigNat_8]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem clear_29 : nopt 6 state_29 = false := by decide +kernel

def wire_31 : ℕ := (Nat.lor (Nat.shiftLeft 0x1e3ce3 64) 0x163c5fffc0000fc0)

def state_30 : List ℕ := [bigNat_4, bigNat_6, bigNat_7, wire_31, bigNat_10, bigNat_11, bigNat_8]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem clear_30 : nopt 6 state_30 = false := by decide +kernel

def state_31 : List ℕ := [bigNat_4, wire_29, bigNat_7, wire_21, bigNat_10, bigNat_11, bigNat_8]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem clear_31 : nopt 6 state_31 = false := by decide +kernel

def state_32 : List ℕ := [bigNat_4, wire_29, bigNat_7, bigNat_12, wire_15, bigNat_11, bigNat_8]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem clear_32 : nopt 6 state_32 = false := by decide +kernel

def state_33 : List ℕ := [bigNat_4, wire_29, bigNat_6, wire_22, bigNat_10, bigNat_11, bigNat_8]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem clear_33 : nopt 6 state_33 = false := by decide +kernel

def state_34 : List ℕ := [bigNat_4, wire_29, bigNat_6, bigNat_7, bigNat_12, bigNat_11, wire_28]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem clear_34 : nopt 6 state_34 = false := by decide +kernel

def state_35 : List ℕ := [bigNat_4, wire_29, bigNat_6, bigNat_7, bigNat_12, bigNat_10, wire_23]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem clear_35 : nopt 6 state_35 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem clear_27 : nopt 7 state_27 = false := by
  change stepF 6 (nopt 6) state_27 = false
  rw [stepF_eq]
  have hg : (state_27 == [M60]) = false := by decide +kernel
  have hc : kidsL 6 state_27 = [state_18, state_28, state_29, state_30, state_31, state_32, state_33, state_34, state_35] := by decide +kernel
  rw [hg, Bool.false_or, hc]
  simp only [List.any_cons, List.any_nil, Bool.false_or, clear_18, clear_28, clear_29, clear_30, clear_31, clear_32, clear_33, clear_34, clear_35]

def state_36 : List ℕ := [bigNat_4, bigNat_5, wire_18, bigNat_7, bigNat_12, bigNat_10, bigNat_11, bigNat_8]

def state_37 : List ℕ := [wire_10, wire_18, bigNat_7, bigNat_12, bigNat_10, bigNat_11, bigNat_8]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem clear_37 : nopt 6 state_37 = false := by decide +kernel

def state_38 : List ℕ := [bigNat_5, wire_18, bigNat_7, wire_30, bigNat_10, bigNat_11, bigNat_8]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem clear_38 : nopt 6 state_38 = false := by decide +kernel

def state_39 : List ℕ := [bigNat_5, wire_18, bigNat_7, bigNat_12, bigNat_10, wire_11, bigNat_8]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem clear_39 : nopt 6 state_39 = false := by decide +kernel

def state_40 : List ℕ := [bigNat_4, wire_18, bigNat_7, wire_27, bigNat_10, bigNat_11, bigNat_8]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem clear_40 : nopt 6 state_40 = false := by decide +kernel

def state_41 : List ℕ := [bigNat_4, wire_18, bigNat_7, bigNat_12, bigNat_10, wire_13, bigNat_8]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem clear_41 : nopt 6 state_41 = false := by decide +kernel

def wire_32 : ℕ := (Nat.lor (Nat.shiftLeft 0x1e3cc3 64) 0xbc555fffc007f000)

def state_42 : List ℕ := [bigNat_4, bigNat_5, bigNat_7, wire_32, bigNat_10, bigNat_11, bigNat_8]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem clear_42 : nopt 6 state_42 = false := by decide +kernel

def state_43 : List ℕ := [bigNat_4, bigNat_5, wire_18, wire_22, bigNat_10, bigNat_11, bigNat_8]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem clear_43 : nopt 6 state_43 = false := by decide +kernel

def state_44 : List ℕ := [bigNat_4, bigNat_5, wire_18, bigNat_7, bigNat_12, bigNat_11, wire_28]

def state_45 : List ℕ := [wire_10, wire_18, bigNat_7, bigNat_12, bigNat_11, wire_28]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem clear_45 : nopt 5 state_45 = false := by decide +kernel

def state_46 : List ℕ := [bigNat_5, wire_18, bigNat_7, wire_30, bigNat_11, wire_28]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem clear_46 : nopt 5 state_46 = false := by decide +kernel

def state_47 : List ℕ := [bigNat_5, wire_18, bigNat_7, bigNat_12, wire_11, wire_28]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem clear_47 : nopt 5 state_47 = false := by decide +kernel

def state_48 : List ℕ := [bigNat_4, wire_18, bigNat_7, wire_27, bigNat_11, wire_28]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem clear_48 : nopt 5 state_48 = false := by decide +kernel

def state_49 : List ℕ := [bigNat_4, wire_18, bigNat_7, bigNat_12, wire_13, wire_28]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem clear_49 : nopt 5 state_49 = false := by decide +kernel

def state_50 : List ℕ := [bigNat_4, bigNat_5, bigNat_7, wire_32, bigNat_11, wire_28]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem clear_50 : nopt 5 state_50 = false := by decide +kernel

def state_51 : List ℕ := [bigNat_4, bigNat_5, wire_18, wire_22, bigNat_11, wire_28]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem clear_51 : nopt 5 state_51 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem clear_44 : nopt 6 state_44 = false := by
  change stepF 5 (nopt 5) state_44 = false
  rw [stepF_eq]
  have hg : (state_44 == [M60]) = false := by decide +kernel
  have hc : kidsL 5 state_44 = [state_45, state_46, state_47, state_48, state_49, state_50, state_51] := by decide +kernel
  rw [hg, Bool.false_or, hc]
  simp only [List.any_cons, List.any_nil, Bool.false_or, clear_45, clear_46, clear_47, clear_48, clear_49, clear_50, clear_51]

def state_52 : List ℕ := [bigNat_4, bigNat_5, wire_18, bigNat_7, bigNat_12, bigNat_10, wire_23]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem clear_52 : nopt 6 state_52 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem clear_36 : nopt 7 state_36 = false := by
  change stepF 6 (nopt 6) state_36 = false
  rw [stepF_eq]
  have hg : (state_36 == [M60]) = false := by decide +kernel
  have hc : kidsL 6 state_36 = [state_37, state_38, state_39, state_40, state_41, state_42, state_43, state_44, state_52] := by decide +kernel
  rw [hg, Bool.false_or, hc]
  simp only [List.any_cons, List.any_nil, Bool.false_or, clear_37, clear_38, clear_39, clear_40, clear_41, clear_42, clear_43, clear_44, clear_52]

def state_53 : List ℕ := [bigNat_4, bigNat_5, bigNat_6, wire_19, bigNat_12, bigNat_10, bigNat_11, bigNat_8]

def state_54 : List ℕ := [wire_10, bigNat_6, wire_19, bigNat_12, bigNat_10, bigNat_11, bigNat_8]

def wire_33 : ℕ := (Nat.lor (Nat.shiftLeft 0x1e0cb2 64) 0x133cffe000000fff)

def state_55 : List ℕ := [bigNat_6, wire_19, wire_33, bigNat_10, bigNat_11, bigNat_8]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem clear_55 : nopt 5 state_55 = false := by decide +kernel

def wire_34 : ℕ := (Nat.lor (Nat.shiftLeft 0x468e30 64) 0x433cf0003f07ffff)

def state_56 : List ℕ := [bigNat_6, wire_19, bigNat_12, bigNat_10, wire_34, bigNat_8]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem clear_56 : nopt 5 state_56 = false := by decide +kernel

def state_57 : List ℕ := [wire_10, wire_19, wire_21, bigNat_10, bigNat_11, bigNat_8]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem clear_57 : nopt 5 state_57 = false := by decide +kernel

def state_58 : List ℕ := [wire_10, wire_19, bigNat_12, wire_15, bigNat_11, bigNat_8]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem clear_58 : nopt 5 state_58 = false := by decide +kernel

def wire_35 : ℕ := (Nat.lor (Nat.shiftLeft 0x1e3dc7 64) 0x14145ffffff80000)

def state_59 : List ℕ := [wire_10, bigNat_6, wire_35, bigNat_10, bigNat_11, bigNat_8]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem clear_59 : nopt 5 state_59 = false := by decide +kernel

def state_60 : List ℕ := [wire_10, bigNat_6, wire_19, bigNat_12, bigNat_11, wire_28]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem clear_60 : nopt 5 state_60 = false := by decide +kernel

def state_61 : List ℕ := [wire_10, bigNat_6, wire_19, bigNat_12, bigNat_10, wire_23]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem clear_61 : nopt 5 state_61 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem clear_54 : nopt 6 state_54 = false := by
  change stepF 5 (nopt 5) state_54 = false
  rw [stepF_eq]
  have hg : (state_54 == [M60]) = false := by decide +kernel
  have hc : kidsL 5 state_54 = [state_55, state_56, state_57, state_58, state_59, state_60, state_61] := by decide +kernel
  rw [hg, Bool.false_or, hc]
  simp only [List.any_cons, List.any_nil, Bool.false_or, clear_55, clear_56, clear_57, clear_58, clear_59, clear_60, clear_61]

def state_62 : List ℕ := [bigNat_5, bigNat_6, wire_19, wire_30, bigNat_10, bigNat_11, bigNat_8]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem clear_62 : nopt 6 state_62 = false := by decide +kernel

def state_63 : List ℕ := [bigNat_5, bigNat_6, wire_19, bigNat_12, bigNat_10, wire_11, bigNat_8]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem clear_63 : nopt 6 state_63 = false := by decide +kernel

def state_64 : List ℕ := [bigNat_4, bigNat_6, wire_19, wire_27, bigNat_10, bigNat_11, bigNat_8]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem clear_64 : nopt 6 state_64 = false := by decide +kernel

def state_65 : List ℕ := [bigNat_4, bigNat_6, wire_19, bigNat_12, bigNat_10, wire_13, bigNat_8]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem clear_65 : nopt 6 state_65 = false := by decide +kernel

def state_66 : List ℕ := [bigNat_4, bigNat_5, wire_19, wire_21, bigNat_10, bigNat_11, bigNat_8]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem clear_66 : nopt 6 state_66 = false := by decide +kernel

def state_67 : List ℕ := [bigNat_4, bigNat_5, wire_19, bigNat_12, wire_15, bigNat_11, bigNat_8]

def state_68 : List ℕ := [bigNat_5, wire_19, wire_30, wire_15, bigNat_11, bigNat_8]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem clear_68 : nopt 5 state_68 = false := by decide +kernel

def state_69 : List ℕ := [bigNat_5, wire_19, bigNat_12, wire_15, wire_11, bigNat_8]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem clear_69 : nopt 5 state_69 = false := by decide +kernel

def state_70 : List ℕ := [bigNat_4, wire_19, wire_27, wire_15, bigNat_11, bigNat_8]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem clear_70 : nopt 5 state_70 = false := by decide +kernel

def state_71 : List ℕ := [bigNat_4, wire_19, bigNat_12, wire_15, wire_13, bigNat_8]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem clear_71 : nopt 5 state_71 = false := by decide +kernel

def state_72 : List ℕ := [bigNat_4, bigNat_5, wire_35, wire_15, bigNat_11, bigNat_8]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem clear_72 : nopt 5 state_72 = false := by decide +kernel

def state_73 : List ℕ := [bigNat_4, bigNat_5, wire_19, bigNat_12, wire_15, wire_23]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem clear_73 : nopt 5 state_73 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem clear_67 : nopt 6 state_67 = false := by
  change stepF 5 (nopt 5) state_67 = false
  rw [stepF_eq]
  have hg : (state_67 == [M60]) = false := by decide +kernel
  have hc : kidsL 5 state_67 = [state_58, state_68, state_69, state_70, state_71, state_72, state_73] := by decide +kernel
  rw [hg, Bool.false_or, hc]
  simp only [List.any_cons, List.any_nil, Bool.false_or, clear_58, clear_68, clear_69, clear_70, clear_71, clear_72, clear_73]

def state_74 : List ℕ := [bigNat_4, bigNat_5, bigNat_6, wire_35, bigNat_10, bigNat_11, bigNat_8]

def state_75 : List ℕ := [bigNat_5, bigNat_6, wire_35, bigNat_10, wire_11, bigNat_8]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem clear_75 : nopt 5 state_75 = false := by decide +kernel

def state_76 : List ℕ := [bigNat_4, bigNat_6, wire_35, bigNat_10, wire_13, bigNat_8]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem clear_76 : nopt 5 state_76 = false := by decide +kernel

def state_77 : List ℕ := [bigNat_4, bigNat_5, bigNat_6, wire_35, bigNat_11, wire_28]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem clear_77 : nopt 5 state_77 = false := by decide +kernel

def state_78 : List ℕ := [bigNat_4, bigNat_5, bigNat_6, wire_35, bigNat_10, wire_23]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem clear_78 : nopt 5 state_78 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem clear_74 : nopt 6 state_74 = false := by
  change stepF 5 (nopt 5) state_74 = false
  rw [stepF_eq]
  have hg : (state_74 == [M60]) = false := by decide +kernel
  have hc : kidsL 5 state_74 = [state_59, state_75, state_76, state_72, state_77, state_78] := by decide +kernel
  rw [hg, Bool.false_or, hc]
  simp only [List.any_cons, List.any_nil, Bool.false_or, clear_59, clear_75, clear_76, clear_72, clear_77, clear_78]

def state_79 : List ℕ := [bigNat_4, bigNat_5, bigNat_6, wire_19, bigNat_12, bigNat_11, wire_28]

def state_80 : List ℕ := [bigNat_5, bigNat_6, wire_19, wire_30, bigNat_11, wire_28]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem clear_80 : nopt 5 state_80 = false := by decide +kernel

def state_81 : List ℕ := [bigNat_5, bigNat_6, wire_19, bigNat_12, wire_11, wire_28]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem clear_81 : nopt 5 state_81 = false := by decide +kernel

def state_82 : List ℕ := [bigNat_4, bigNat_6, wire_19, wire_27, bigNat_11, wire_28]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem clear_82 : nopt 5 state_82 = false := by decide +kernel

def state_83 : List ℕ := [bigNat_4, bigNat_6, wire_19, bigNat_12, wire_13, wire_28]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem clear_83 : nopt 5 state_83 = false := by decide +kernel

def state_84 : List ℕ := [bigNat_4, bigNat_5, wire_19, wire_21, bigNat_11, wire_28]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem clear_84 : nopt 5 state_84 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem clear_79 : nopt 6 state_79 = false := by
  change stepF 5 (nopt 5) state_79 = false
  rw [stepF_eq]
  have hg : (state_79 == [M60]) = false := by decide +kernel
  have hc : kidsL 5 state_79 = [state_60, state_80, state_81, state_82, state_83, state_84, state_77] := by decide +kernel
  rw [hg, Bool.false_or, hc]
  simp only [List.any_cons, List.any_nil, Bool.false_or, clear_60, clear_80, clear_81, clear_82, clear_83, clear_84, clear_77]

def state_85 : List ℕ := [bigNat_4, bigNat_5, bigNat_6, wire_19, bigNat_12, bigNat_10, wire_23]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem clear_85 : nopt 6 state_85 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem clear_53 : nopt 7 state_53 = false := by
  change stepF 6 (nopt 6) state_53 = false
  rw [stepF_eq]
  have hg : (state_53 == [M60]) = false := by decide +kernel
  have hc : kidsL 6 state_53 = [state_54, state_62, state_63, state_64, state_65, state_66, state_67, state_74, state_79, state_85] := by decide +kernel
  rw [hg, Bool.false_or, hc]
  simp only [List.any_cons, List.any_nil, Bool.false_or, clear_54, clear_62, clear_63, clear_64, clear_65, clear_66, clear_67, clear_74, clear_79, clear_85]

def state_86 : List ℕ := [bigNat_4, bigNat_5, bigNat_6, bigNat_7, wire_20, bigNat_10, bigNat_11, bigNat_8]

def state_87 : List ℕ := [wire_10, bigNat_6, bigNat_7, wire_20, bigNat_10, bigNat_11, bigNat_8]

def wire_36 : ℕ := (Nat.lor (Nat.shiftLeft 0x1e3cf3 64) 0x173cffffc0000fff)

def state_88 : List ℕ := [bigNat_6, bigNat_7, wire_36, bigNat_10, bigNat_11, bigNat_8]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem clear_88 : nopt 5 state_88 = false := by decide +kernel

def state_89 : List ℕ := [bigNat_6, bigNat_7, wire_20, bigNat_10, wire_34, bigNat_8]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem clear_89 : nopt 5 state_89 = false := by decide +kernel

def state_90 : List ℕ := [wire_10, bigNat_7, wire_32, bigNat_10, bigNat_11, bigNat_8]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem clear_90 : nopt 5 state_90 = false := by decide +kernel

def state_91 : List ℕ := [wire_10, bigNat_7, wire_20, wire_15, bigNat_11, bigNat_8]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem clear_91 : nopt 5 state_91 = false := by decide +kernel

def wire_37 : ℕ := 0xfffc0000000

def state_92 : List ℕ := [wire_37, wire_10, bigNat_6, bigNat_7, bigNat_10, bigNat_11]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem clear_92 : nopt 5 state_92 = false := by decide +kernel

def state_93 : List ℕ := [wire_10, bigNat_6, bigNat_7, wire_20, bigNat_11, wire_28]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem clear_93 : nopt 5 state_93 = false := by decide +kernel

def state_94 : List ℕ := [wire_10, bigNat_6, bigNat_7, wire_20, bigNat_10, wire_23]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem clear_94 : nopt 5 state_94 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem clear_87 : nopt 6 state_87 = false := by
  change stepF 5 (nopt 5) state_87 = false
  rw [stepF_eq]
  have hg : (state_87 == [M60]) = false := by decide +kernel
  have hc : kidsL 5 state_87 = [state_88, state_89, state_90, state_91, state_59, state_92, state_93, state_94] := by decide +kernel
  rw [hg, Bool.false_or, hc]
  simp only [List.any_cons, List.any_nil, Bool.false_or, clear_88, clear_89, clear_90, clear_91, clear_59, clear_92, clear_93, clear_94]

def state_95 : List ℕ := [bigNat_5, bigNat_6, bigNat_7, wire_20, bigNat_10, wire_11, bigNat_8]

def state_96 : List ℕ := [bigNat_6, bigNat_7, wire_31, bigNat_10, wire_11, bigNat_8]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem clear_96 : nopt 5 state_96 = false := by decide +kernel

def state_97 : List ℕ := [bigNat_5, bigNat_7, wire_32, bigNat_10, wire_11, bigNat_8]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem clear_97 : nopt 5 state_97 = false := by decide +kernel

def state_98 : List ℕ := [bigNat_5, bigNat_7, wire_20, wire_15, wire_11, bigNat_8]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem clear_98 : nopt 5 state_98 = false := by decide +kernel

def state_99 : List ℕ := [wire_37, bigNat_5, bigNat_6, bigNat_7, bigNat_10, wire_11]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem clear_99 : nopt 5 state_99 = false := by decide +kernel

def state_100 : List ℕ := [bigNat_5, bigNat_6, bigNat_7, wire_20, wire_11, wire_28]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem clear_100 : nopt 5 state_100 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem clear_95 : nopt 6 state_95 = false := by
  change stepF 5 (nopt 5) state_95 = false
  rw [stepF_eq]
  have hg : (state_95 == [M60]) = false := by decide +kernel
  have hc : kidsL 5 state_95 = [state_96, state_89, state_97, state_98, state_75, state_99, state_100] := by decide +kernel
  rw [hg, Bool.false_or, hc]
  simp only [List.any_cons, List.any_nil, Bool.false_or, clear_96, clear_89, clear_97, clear_98, clear_75, clear_99, clear_100]

def state_101 : List ℕ := [bigNat_4, bigNat_6, bigNat_7, wire_20, bigNat_10, wire_13, bigNat_8]

def state_102 : List ℕ := [bigNat_6, bigNat_7, wire_26, bigNat_10, wire_13, bigNat_8]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem clear_102 : nopt 5 state_102 = false := by decide +kernel

def state_103 : List ℕ := [bigNat_4, bigNat_7, wire_32, bigNat_10, wire_13, bigNat_8]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem clear_103 : nopt 5 state_103 = false := by decide +kernel

def state_104 : List ℕ := [bigNat_4, bigNat_7, wire_20, wire_15, wire_13, bigNat_8]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem clear_104 : nopt 5 state_104 = false := by decide +kernel

def state_105 : List ℕ := [wire_37, bigNat_4, bigNat_6, bigNat_7, bigNat_10, wire_13]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem clear_105 : nopt 5 state_105 = false := by decide +kernel

def state_106 : List ℕ := [bigNat_4, bigNat_6, bigNat_7, wire_20, wire_13, wire_28]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem clear_106 : nopt 5 state_106 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem clear_101 : nopt 6 state_101 = false := by
  change stepF 5 (nopt 5) state_101 = false
  rw [stepF_eq]
  have hg : (state_101 == [M60]) = false := by decide +kernel
  have hc : kidsL 5 state_101 = [state_102, state_89, state_103, state_104, state_76, state_105, state_106] := by decide +kernel
  rw [hg, Bool.false_or, hc]
  simp only [List.any_cons, List.any_nil, Bool.false_or, clear_102, clear_89, clear_103, clear_104, clear_76, clear_105, clear_106]

def state_107 : List ℕ := [bigNat_4, bigNat_5, bigNat_7, wire_20, wire_15, bigNat_11, bigNat_8]

def state_108 : List ℕ := [bigNat_5, bigNat_7, wire_26, wire_15, bigNat_11, bigNat_8]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem clear_108 : nopt 5 state_108 = false := by decide +kernel

def state_109 : List ℕ := [bigNat_4, bigNat_7, wire_31, wire_15, bigNat_11, bigNat_8]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem clear_109 : nopt 5 state_109 = false := by decide +kernel

def state_110 : List ℕ := [wire_37, bigNat_4, bigNat_5, bigNat_7, wire_15, bigNat_11]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem clear_110 : nopt 5 state_110 = false := by decide +kernel

def state_111 : List ℕ := [bigNat_4, bigNat_5, bigNat_7, wire_20, wire_15, wire_23]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem clear_111 : nopt 5 state_111 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem clear_107 : nopt 6 state_107 = false := by
  change stepF 5 (nopt 5) state_107 = false
  rw [stepF_eq]
  have hg : (state_107 == [M60]) = false := by decide +kernel
  have hc : kidsL 5 state_107 = [state_91, state_108, state_98, state_109, state_104, state_72, state_110, state_111] := by decide +kernel
  rw [hg, Bool.false_or, hc]
  simp only [List.any_cons, List.any_nil, Bool.false_or, clear_91, clear_108, clear_98, clear_109, clear_104, clear_72, clear_110, clear_111]

def state_112 : List ℕ := [wire_37, bigNat_4, bigNat_5, bigNat_6, bigNat_7, bigNat_10, bigNat_11]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem clear_112 : nopt 6 state_112 = false := by decide +kernel

def state_113 : List ℕ := [bigNat_4, bigNat_5, bigNat_6, bigNat_7, wire_20, bigNat_11, wire_28]

def state_114 : List ℕ := [bigNat_5, bigNat_6, bigNat_7, wire_26, bigNat_11, wire_28]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem clear_114 : nopt 5 state_114 = false := by decide +kernel

def state_115 : List ℕ := [bigNat_4, bigNat_6, bigNat_7, wire_31, bigNat_11, wire_28]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem clear_115 : nopt 5 state_115 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem clear_113 : nopt 6 state_113 = false := by
  change stepF 5 (nopt 5) state_113 = false
  rw [stepF_eq]
  have hg : (state_113 == [M60]) = false := by decide +kernel
  have hc : kidsL 5 state_113 = [state_93, state_114, state_100, state_115, state_106, state_50, state_77] := by decide +kernel
  rw [hg, Bool.false_or, hc]
  simp only [List.any_cons, List.any_nil, Bool.false_or, clear_93, clear_114, clear_100, clear_115, clear_106, clear_50, clear_77]

def state_116 : List ℕ := [bigNat_4, bigNat_5, bigNat_6, bigNat_7, wire_20, bigNat_10, wire_23]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem clear_116 : nopt 6 state_116 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem clear_86 : nopt 7 state_86 = false := by
  change stepF 6 (nopt 6) state_86 = false
  rw [stepF_eq]
  have hg : (state_86 == [M60]) = false := by decide +kernel
  have hc : kidsL 6 state_86 = [state_87, state_19, state_95, state_30, state_101, state_42, state_107, state_74, state_112, state_113, state_116] := by decide +kernel
  rw [hg, Bool.false_or, hc]
  simp only [List.any_cons, List.any_nil, Bool.false_or, clear_87, clear_19, clear_95, clear_30, clear_101, clear_42, clear_107, clear_74, clear_112, clear_113, clear_116]

def state_117 : List ℕ := [bigNat_9, wire_10, bigNat_6, bigNat_7, bigNat_12, bigNat_10, bigNat_11, bigNat_8]

def state_118 : List ℕ := [bigNat_9, bigNat_6, bigNat_7, wire_33, bigNat_10, bigNat_11, bigNat_8]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem clear_118 : nopt 6 state_118 = false := by decide +kernel

def state_119 : List ℕ := [bigNat_9, bigNat_6, bigNat_7, bigNat_12, bigNat_10, wire_34, bigNat_8]

def state_120 : List ℕ := [wire_18, bigNat_7, bigNat_12, bigNat_10, wire_34, bigNat_8]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem clear_120 : nopt 5 state_120 = false := by decide +kernel

def state_121 : List ℕ := [bigNat_9, bigNat_7, wire_21, bigNat_10, wire_34, bigNat_8]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem clear_121 : nopt 5 state_121 = false := by decide +kernel

def state_122 : List ℕ := [bigNat_9, bigNat_7, bigNat_12, wire_15, wire_34, bigNat_8]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem clear_122 : nopt 5 state_122 = false := by decide +kernel

def state_123 : List ℕ := [bigNat_9, bigNat_6, wire_22, bigNat_10, wire_34, bigNat_8]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem clear_123 : nopt 5 state_123 = false := by decide +kernel

def state_124 : List ℕ := [bigNat_9, bigNat_6, bigNat_7, bigNat_12, wire_34, wire_28]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem clear_124 : nopt 5 state_124 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem clear_119 : nopt 6 state_119 = false := by
  change stepF 5 (nopt 5) state_119 = false
  rw [stepF_eq]
  have hg : (state_119 == [M60]) = false := by decide +kernel
  have hc : kidsL 5 state_119 = [state_120, state_56, state_89, state_121, state_122, state_123, state_124] := by decide +kernel
  rw [hg, Bool.false_or, hc]
  simp only [List.any_cons, List.any_nil, Bool.false_or, clear_120, clear_56, clear_89, clear_121, clear_122, clear_123, clear_124]

def state_125 : List ℕ := [bigNat_9, wire_10, bigNat_7, wire_21, bigNat_10, bigNat_11, bigNat_8]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem clear_125 : nopt 6 state_125 = false := by decide +kernel

def state_126 : List ℕ := [bigNat_9, wire_10, bigNat_7, bigNat_12, wire_15, bigNat_11, bigNat_8]

def state_127 : List ℕ := [wire_25, bigNat_7, bigNat_12, wire_15, bigNat_11, bigNat_8]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem clear_127 : nopt 5 state_127 = false := by decide +kernel

def state_128 : List ℕ := [bigNat_9, bigNat_7, wire_33, wire_15, bigNat_11, bigNat_8]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem clear_128 : nopt 5 state_128 = false := by decide +kernel

def state_129 : List ℕ := [bigNat_9, wire_10, wire_22, wire_15, bigNat_11, bigNat_8]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem clear_129 : nopt 5 state_129 = false := by decide +kernel

def state_130 : List ℕ := [bigNat_9, wire_10, bigNat_7, bigNat_12, wire_15, wire_23]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem clear_130 : nopt 5 state_130 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem clear_126 : nopt 6 state_126 = false := by
  change stepF 5 (nopt 5) state_126 = false
  rw [stepF_eq]
  have hg : (state_126 == [M60]) = false := by decide +kernel
  have hc : kidsL 5 state_126 = [state_127, state_58, state_91, state_128, state_122, state_129, state_130] := by decide +kernel
  rw [hg, Bool.false_or, hc]
  simp only [List.any_cons, List.any_nil, Bool.false_or, clear_127, clear_58, clear_91, clear_128, clear_122, clear_129, clear_130]

def state_131 : List ℕ := [bigNat_9, wire_10, bigNat_6, wire_22, bigNat_10, bigNat_11, bigNat_8]

def state_132 : List ℕ := [wire_25, bigNat_6, wire_22, bigNat_10, bigNat_11, bigNat_8]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem clear_132 : nopt 5 state_132 = false := by decide +kernel

def state_133 : List ℕ := [wire_10, wire_18, wire_22, bigNat_10, bigNat_11, bigNat_8]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem clear_133 : nopt 5 state_133 = false := by decide +kernel

def state_134 : List ℕ := [bigNat_9, wire_10, bigNat_6, wire_22, bigNat_11, wire_28]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem clear_134 : nopt 5 state_134 = false := by decide +kernel

def state_135 : List ℕ := [bigNat_9, wire_10, bigNat_6, wire_22, bigNat_10, wire_23]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem clear_135 : nopt 5 state_135 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem clear_131 : nopt 6 state_131 = false := by
  change stepF 5 (nopt 5) state_131 = false
  rw [stepF_eq]
  have hg : (state_131 == [M60]) = false := by decide +kernel
  have hc : kidsL 5 state_131 = [state_132, state_133, state_59, state_123, state_129, state_134, state_135] := by decide +kernel
  rw [hg, Bool.false_or, hc]
  simp only [List.any_cons, List.any_nil, Bool.false_or, clear_132, clear_133, clear_59, clear_123, clear_129, clear_134, clear_135]

def state_136 : List ℕ := [bigNat_9, wire_10, bigNat_6, bigNat_7, bigNat_12, bigNat_11, wire_28]

def state_137 : List ℕ := [wire_25, bigNat_6, bigNat_7, bigNat_12, bigNat_11, wire_28]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem clear_137 : nopt 5 state_137 = false := by decide +kernel

def state_138 : List ℕ := [bigNat_9, bigNat_6, bigNat_7, wire_33, bigNat_11, wire_28]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem clear_138 : nopt 5 state_138 = false := by decide +kernel

def state_139 : List ℕ := [bigNat_9, wire_10, bigNat_7, wire_21, bigNat_11, wire_28]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem clear_139 : nopt 5 state_139 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem clear_136 : nopt 6 state_136 = false := by
  change stepF 5 (nopt 5) state_136 = false
  rw [stepF_eq]
  have hg : (state_136 == [M60]) = false := by decide +kernel
  have hc : kidsL 5 state_136 = [state_137, state_45, state_60, state_93, state_138, state_124, state_139, state_134] := by decide +kernel
  rw [hg, Bool.false_or, hc]
  simp only [List.any_cons, List.any_nil, Bool.false_or, clear_137, clear_45, clear_60, clear_93, clear_138, clear_124, clear_139, clear_134]

def state_140 : List ℕ := [bigNat_9, wire_10, bigNat_6, bigNat_7, bigNat_12, bigNat_10, wire_23]

def state_141 : List ℕ := [wire_25, bigNat_6, bigNat_7, bigNat_12, bigNat_10, wire_23]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem clear_141 : nopt 5 state_141 = false := by decide +kernel

def state_142 : List ℕ := [wire_10, wire_18, bigNat_7, bigNat_12, bigNat_10, wire_23]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem clear_142 : nopt 5 state_142 = false := by decide +kernel

def state_143 : List ℕ := [bigNat_9, bigNat_6, bigNat_7, wire_33, bigNat_10, wire_23]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem clear_143 : nopt 5 state_143 = false := by decide +kernel

def state_144 : List ℕ := [bigNat_9, wire_10, bigNat_7, wire_21, bigNat_10, wire_23]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem clear_144 : nopt 5 state_144 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem clear_140 : nopt 6 state_140 = false := by
  change stepF 5 (nopt 5) state_140 = false
  rw [stepF_eq]
  have hg : (state_140 == [M60]) = false := by decide +kernel
  have hc : kidsL 5 state_140 = [state_141, state_142, state_61, state_94, state_143, state_144, state_130, state_135] := by decide +kernel
  rw [hg, Bool.false_or, hc]
  simp only [List.any_cons, List.any_nil, Bool.false_or, clear_141, clear_142, clear_61, clear_94, clear_143, clear_144, clear_130, clear_135]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem clear_117 : nopt 7 state_117 = false := by
  change stepF 6 (nopt 6) state_117 = false
  rw [stepF_eq]
  have hg : (state_117 == [M60]) = false := by decide +kernel
  have hc : kidsL 6 state_117 = [state_18, state_37, state_54, state_87, state_118, state_119, state_125, state_126, state_131, state_136, state_140] := by decide +kernel
  rw [hg, Bool.false_or, hc]
  simp only [List.any_cons, List.any_nil, Bool.false_or, clear_18, clear_37, clear_54, clear_87, clear_118, clear_119, clear_125, clear_126, clear_131, clear_136, clear_140]

def state_145 : List ℕ := [bigNat_9, bigNat_5, bigNat_6, bigNat_7, wire_30, bigNat_10, bigNat_11, bigNat_8]

def state_146 : List ℕ := [bigNat_9, bigNat_6, bigNat_7, wire_30, bigNat_10, wire_13, bigNat_8]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem clear_146 : nopt 6 state_146 = false := by decide +kernel

def state_147 : List ℕ := [bigNat_9, bigNat_5, bigNat_7, wire_30, wire_15, bigNat_11, bigNat_8]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem clear_147 : nopt 6 state_147 = false := by decide +kernel

def state_148 : List ℕ := [bigNat_9, bigNat_5, bigNat_6, bigNat_7, wire_30, bigNat_11, wire_28]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem clear_148 : nopt 6 state_148 = false := by decide +kernel

def state_149 : List ℕ := [bigNat_9, bigNat_5, bigNat_6, bigNat_7, wire_30, bigNat_10, wire_23]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem clear_149 : nopt 6 state_149 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem clear_145 : nopt 7 state_145 = false := by
  change stepF 6 (nopt 6) state_145 = false
  rw [stepF_eq]
  have hg : (state_145 == [M60]) = false := by decide +kernel
  have hc : kidsL 6 state_145 = [state_28, state_38, state_62, state_19, state_118, state_146, state_147, state_148, state_149] := by decide +kernel
  rw [hg, Bool.false_or, hc]
  simp only [List.any_cons, List.any_nil, Bool.false_or, clear_28, clear_38, clear_62, clear_19, clear_118, clear_146, clear_147, clear_148, clear_149]

def state_150 : List ℕ := [bigNat_9, bigNat_5, bigNat_6, bigNat_7, bigNat_12, bigNat_10, wire_11, bigNat_8]

def state_151 : List ℕ := [bigNat_9, bigNat_6, bigNat_7, wire_27, bigNat_10, wire_11, bigNat_8]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem clear_151 : nopt 6 state_151 = false := by decide +kernel

def state_152 : List ℕ := [bigNat_9, bigNat_5, bigNat_7, wire_21, bigNat_10, wire_11, bigNat_8]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem clear_152 : nopt 6 state_152 = false := by decide +kernel

def state_153 : List ℕ := [bigNat_9, bigNat_5, bigNat_7, bigNat_12, wire_15, wire_11, bigNat_8]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem clear_153 : nopt 6 state_153 = false := by decide +kernel

def state_154 : List ℕ := [bigNat_9, bigNat_5, bigNat_6, wire_22, bigNat_10, wire_11, bigNat_8]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem clear_154 : nopt 6 state_154 = false := by decide +kernel

def state_155 : List ℕ := [bigNat_9, bigNat_5, bigNat_6, bigNat_7, bigNat_12, wire_11, wire_28]

def state_156 : List ℕ := [wire_29, bigNat_6, bigNat_7, bigNat_12, wire_11, wire_28]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem clear_156 : nopt 5 state_156 = false := by decide +kernel

def state_157 : List ℕ := [bigNat_9, bigNat_6, bigNat_7, wire_27, wire_11, wire_28]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem clear_157 : nopt 5 state_157 = false := by decide +kernel

def state_158 : List ℕ := [bigNat_9, bigNat_5, bigNat_7, wire_21, wire_11, wire_28]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem clear_158 : nopt 5 state_158 = false := by decide +kernel

def state_159 : List ℕ := [bigNat_9, bigNat_5, bigNat_6, wire_22, wire_11, wire_28]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem clear_159 : nopt 5 state_159 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem clear_155 : nopt 6 state_155 = false := by
  change stepF 5 (nopt 5) state_155 = false
  rw [stepF_eq]
  have hg : (state_155 == [M60]) = false := by decide +kernel
  have hc : kidsL 5 state_155 = [state_156, state_47, state_81, state_100, state_157, state_124, state_158, state_159] := by decide +kernel
  rw [hg, Bool.false_or, hc]
  simp only [List.any_cons, List.any_nil, Bool.false_or, clear_156, clear_47, clear_81, clear_100, clear_157, clear_124, clear_158, clear_159]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem clear_150 : nopt 7 state_150 = false := by
  change stepF 6 (nopt 6) state_150 = false
  rw [stepF_eq]
  have hg : (state_150 == [M60]) = false := by decide +kernel
  have hc : kidsL 6 state_150 = [state_29, state_39, state_63, state_95, state_151, state_119, state_152, state_153, state_154, state_155] := by decide +kernel
  rw [hg, Bool.false_or, hc]
  simp only [List.any_cons, List.any_nil, Bool.false_or, clear_29, clear_39, clear_63, clear_95, clear_151, clear_119, clear_152, clear_153, clear_154, clear_155]

def state_160 : List ℕ := [bigNat_9, bigNat_4, bigNat_6, bigNat_7, wire_27, bigNat_10, bigNat_11, bigNat_8]

def state_161 : List ℕ := [bigNat_9, bigNat_4, bigNat_7, wire_27, wire_15, bigNat_11, bigNat_8]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem clear_161 : nopt 6 state_161 = false := by decide +kernel

def state_162 : List ℕ := [bigNat_9, bigNat_4, bigNat_6, bigNat_7, wire_27, bigNat_11, wire_28]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem clear_162 : nopt 6 state_162 = false := by decide +kernel

def state_163 : List ℕ := [bigNat_9, bigNat_4, bigNat_6, bigNat_7, wire_27, bigNat_10, wire_23]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem clear_163 : nopt 6 state_163 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem clear_160 : nopt 7 state_160 = false := by
  change stepF 6 (nopt 6) state_160 = false
  rw [stepF_eq]
  have hg : (state_160 == [M60]) = false := by decide +kernel
  have hc : kidsL 6 state_160 = [state_20, state_40, state_64, state_30, state_118, state_151, state_161, state_162, state_163] := by decide +kernel
  rw [hg, Bool.false_or, hc]
  simp only [List.any_cons, List.any_nil, Bool.false_or, clear_20, clear_40, clear_64, clear_30, clear_118, clear_151, clear_161, clear_162, clear_163]

def state_164 : List ℕ := [bigNat_9, bigNat_4, bigNat_6, bigNat_7, bigNat_12, bigNat_10, wire_13, bigNat_8]

def state_165 : List ℕ := [bigNat_9, bigNat_4, bigNat_7, wire_21, bigNat_10, wire_13, bigNat_8]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem clear_165 : nopt 6 state_165 = false := by decide +kernel

def state_166 : List ℕ := [bigNat_9, bigNat_4, bigNat_7, bigNat_12, wire_15, wire_13, bigNat_8]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem clear_166 : nopt 6 state_166 = false := by decide +kernel

def state_167 : List ℕ := [bigNat_9, bigNat_4, bigNat_6, wire_22, bigNat_10, wire_13, bigNat_8]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem clear_167 : nopt 6 state_167 = false := by decide +kernel

def state_168 : List ℕ := [bigNat_9, bigNat_4, bigNat_6, bigNat_7, bigNat_12, wire_13, wire_28]

def state_169 : List ℕ := [wire_24, bigNat_6, bigNat_7, bigNat_12, wire_13, wire_28]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem clear_169 : nopt 5 state_169 = false := by decide +kernel

def state_170 : List ℕ := [bigNat_9, bigNat_6, bigNat_7, wire_30, wire_13, wire_28]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem clear_170 : nopt 5 state_170 = false := by decide +kernel

def state_171 : List ℕ := [bigNat_9, bigNat_4, bigNat_7, wire_21, wire_13, wire_28]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem clear_171 : nopt 5 state_171 = false := by decide +kernel

def state_172 : List ℕ := [bigNat_9, bigNat_4, bigNat_6, wire_22, wire_13, wire_28]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem clear_172 : nopt 5 state_172 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem clear_168 : nopt 6 state_168 = false := by
  change stepF 5 (nopt 5) state_168 = false
  rw [stepF_eq]
  have hg : (state_168 == [M60]) = false := by decide +kernel
  have hc : kidsL 5 state_168 = [state_169, state_49, state_83, state_106, state_170, state_124, state_171, state_172] := by decide +kernel
  rw [hg, Bool.false_or, hc]
  simp only [List.any_cons, List.any_nil, Bool.false_or, clear_169, clear_49, clear_83, clear_106, clear_170, clear_124, clear_171, clear_172]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem clear_164 : nopt 7 state_164 = false := by
  change stepF 6 (nopt 6) state_164 = false
  rw [stepF_eq]
  have hg : (state_164 == [M60]) = false := by decide +kernel
  have hc : kidsL 6 state_164 = [state_21, state_41, state_65, state_101, state_146, state_119, state_165, state_166, state_167, state_168] := by decide +kernel
  rw [hg, Bool.false_or, hc]
  simp only [List.any_cons, List.any_nil, Bool.false_or, clear_21, clear_41, clear_65, clear_101, clear_146, clear_119, clear_165, clear_166, clear_167, clear_168]

def state_173 : List ℕ := [bigNat_9, bigNat_4, bigNat_5, bigNat_7, wire_21, bigNat_10, bigNat_11, bigNat_8]

def state_174 : List ℕ := [bigNat_9, bigNat_4, bigNat_5, bigNat_7, wire_21, bigNat_11, wire_28]

def state_175 : List ℕ := [wire_24, bigNat_5, bigNat_7, wire_21, bigNat_11, wire_28]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem clear_175 : nopt 5 state_175 = false := by decide +kernel

def state_176 : List ℕ := [bigNat_4, wire_29, bigNat_7, wire_21, bigNat_11, wire_28]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem clear_176 : nopt 5 state_176 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem clear_174 : nopt 6 state_174 = false := by
  change stepF 5 (nopt 5) state_174 = false
  rw [stepF_eq]
  have hg : (state_174 == [M60]) = false := by decide +kernel
  have hc : kidsL 5 state_174 = [state_175, state_176, state_84, state_50, state_139, state_158, state_171] := by decide +kernel
  rw [hg, Bool.false_or, hc]
  simp only [List.any_cons, List.any_nil, Bool.false_or, clear_175, clear_176, clear_84, clear_50, clear_139, clear_158, clear_171]

def state_177 : List ℕ := [bigNat_9, bigNat_4, bigNat_5, bigNat_7, wire_21, bigNat_10, wire_23]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem clear_177 : nopt 6 state_177 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem clear_173 : nopt 7 state_173 = false := by
  change stepF 6 (nopt 6) state_173 = false
  rw [stepF_eq]
  have hg : (state_173 == [M60]) = false := by decide +kernel
  have hc : kidsL 6 state_173 = [state_22, state_31, state_66, state_42, state_125, state_152, state_165, state_174, state_177] := by decide +kernel
  rw [hg, Bool.false_or, hc]
  simp only [List.any_cons, List.any_nil, Bool.false_or, clear_22, clear_31, clear_66, clear_42, clear_125, clear_152, clear_165, clear_174, clear_177]

def state_178 : List ℕ := [bigNat_9, bigNat_4, bigNat_5, bigNat_7, bigNat_12, wire_15, bigNat_11, bigNat_8]

def state_179 : List ℕ := [bigNat_9, bigNat_4, bigNat_5, wire_22, wire_15, bigNat_11, bigNat_8]

def state_180 : List ℕ := [wire_24, bigNat_5, wire_22, wire_15, bigNat_11, bigNat_8]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem clear_180 : nopt 5 state_180 = false := by decide +kernel

def state_181 : List ℕ := [bigNat_4, wire_29, wire_22, wire_15, bigNat_11, bigNat_8]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem clear_181 : nopt 5 state_181 = false := by decide +kernel

def state_182 : List ℕ := [bigNat_9, bigNat_5, wire_22, wire_15, wire_11, bigNat_8]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem clear_182 : nopt 5 state_182 = false := by decide +kernel

def state_183 : List ℕ := [bigNat_9, bigNat_4, wire_22, wire_15, wire_13, bigNat_8]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem clear_183 : nopt 5 state_183 = false := by decide +kernel

def state_184 : List ℕ := [bigNat_9, bigNat_4, bigNat_5, wire_22, wire_15, wire_23]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem clear_184 : nopt 5 state_184 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem clear_179 : nopt 6 state_179 = false := by
  change stepF 5 (nopt 5) state_179 = false
  rw [stepF_eq]
  have hg : (state_179 == [M60]) = false := by decide +kernel
  have hc : kidsL 5 state_179 = [state_180, state_181, state_72, state_129, state_182, state_183, state_184] := by decide +kernel
  rw [hg, Bool.false_or, hc]
  simp only [List.any_cons, List.any_nil, Bool.false_or, clear_180, clear_181, clear_72, clear_129, clear_182, clear_183, clear_184]

def state_185 : List ℕ := [bigNat_9, bigNat_4, bigNat_5, bigNat_7, bigNat_12, wire_15, wire_23]

def state_186 : List ℕ := [wire_24, bigNat_5, bigNat_7, bigNat_12, wire_15, wire_23]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem clear_186 : nopt 5 state_186 = false := by decide +kernel

def state_187 : List ℕ := [bigNat_4, wire_29, bigNat_7, bigNat_12, wire_15, wire_23]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem clear_187 : nopt 5 state_187 = false := by decide +kernel

def state_188 : List ℕ := [bigNat_9, bigNat_5, bigNat_7, wire_30, wire_15, wire_23]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem clear_188 : nopt 5 state_188 = false := by decide +kernel

def state_189 : List ℕ := [bigNat_9, bigNat_4, bigNat_7, wire_27, wire_15, wire_23]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem clear_189 : nopt 5 state_189 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem clear_185 : nopt 6 state_185 = false := by
  change stepF 5 (nopt 5) state_185 = false
  rw [stepF_eq]
  have hg : (state_185 == [M60]) = false := by decide +kernel
  have hc : kidsL 5 state_185 = [state_186, state_187, state_73, state_111, state_130, state_188, state_189, state_184] := by decide +kernel
  rw [hg, Bool.false_or, hc]
  simp only [List.any_cons, List.any_nil, Bool.false_or, clear_186, clear_187, clear_73, clear_111, clear_130, clear_188, clear_189, clear_184]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem clear_178 : nopt 7 state_178 = false := by
  change stepF 6 (nopt 6) state_178 = false
  rw [stepF_eq]
  have hg : (state_178 == [M60]) = false := by decide +kernel
  have hc : kidsL 6 state_178 = [state_23, state_32, state_67, state_107, state_126, state_147, state_153, state_161, state_166, state_179, state_185] := by decide +kernel
  rw [hg, Bool.false_or, hc]
  simp only [List.any_cons, List.any_nil, Bool.false_or, clear_23, clear_32, clear_67, clear_107, clear_126, clear_147, clear_153, clear_161, clear_166, clear_179, clear_185]

def state_190 : List ℕ := [bigNat_9, bigNat_4, bigNat_5, bigNat_6, wire_22, bigNat_10, bigNat_11, bigNat_8]

def state_191 : List ℕ := [bigNat_9, bigNat_4, bigNat_5, bigNat_6, wire_22, bigNat_11, wire_28]

def state_192 : List ℕ := [wire_24, bigNat_5, bigNat_6, wire_22, bigNat_11, wire_28]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem clear_192 : nopt 5 state_192 = false := by decide +kernel

def state_193 : List ℕ := [bigNat_4, wire_29, bigNat_6, wire_22, bigNat_11, wire_28]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem clear_193 : nopt 5 state_193 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem clear_191 : nopt 6 state_191 = false := by
  change stepF 5 (nopt 5) state_191 = false
  rw [stepF_eq]
  have hg : (state_191 == [M60]) = false := by decide +kernel
  have hc : kidsL 5 state_191 = [state_192, state_193, state_51, state_77, state_134, state_159, state_172] := by decide +kernel
  rw [hg, Bool.false_or, hc]
  simp only [List.any_cons, List.any_nil, Bool.false_or, clear_192, clear_193, clear_51, clear_77, clear_134, clear_159, clear_172]

def state_194 : List ℕ := [bigNat_9, bigNat_4, bigNat_5, bigNat_6, wire_22, bigNat_10, wire_23]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem clear_194 : nopt 6 state_194 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem clear_190 : nopt 7 state_190 = false := by
  change stepF 6 (nopt 6) state_190 = false
  rw [stepF_eq]
  have hg : (state_190 == [M60]) = false := by decide +kernel
  have hc : kidsL 6 state_190 = [state_24, state_33, state_43, state_74, state_131, state_154, state_167, state_179, state_191, state_194] := by decide +kernel
  rw [hg, Bool.false_or, hc]
  simp only [List.any_cons, List.any_nil, Bool.false_or, clear_24, clear_33, clear_43, clear_74, clear_131, clear_154, clear_167, clear_179, clear_191, clear_194]

def state_195 : List ℕ := [bigNat_9, bigNat_4, bigNat_5, bigNat_6, bigNat_7, bigNat_12, bigNat_11, wire_28]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem clear_195 : nopt 7 state_195 = false := by
  change stepF 6 (nopt 6) state_195 = false
  rw [stepF_eq]
  have hg : (state_195 == [M60]) = false := by decide +kernel
  have hc : kidsL 6 state_195 = [state_25, state_34, state_44, state_79, state_113, state_136, state_148, state_155, state_162, state_168, state_174, state_191] := by decide +kernel
  rw [hg, Bool.false_or, hc]
  simp only [List.any_cons, List.any_nil, Bool.false_or, clear_25, clear_34, clear_44, clear_79, clear_113, clear_136, clear_148, clear_155, clear_162, clear_168, clear_174, clear_191]

def state_196 : List ℕ := [bigNat_9, bigNat_4, bigNat_5, bigNat_6, bigNat_7, bigNat_12, bigNat_10, wire_23]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem clear_196 : nopt 7 state_196 = false := by
  change stepF 6 (nopt 6) state_196 = false
  rw [stepF_eq]
  have hg : (state_196 == [M60]) = false := by decide +kernel
  have hc : kidsL 6 state_196 = [state_26, state_35, state_52, state_85, state_116, state_140, state_149, state_163, state_177, state_185, state_194] := by decide +kernel
  rw [hg, Bool.false_or, hc]
  simp only [List.any_cons, List.any_nil, Bool.false_or, clear_26, clear_35, clear_52, clear_85, clear_116, clear_140, clear_149, clear_163, clear_177, clear_185, clear_194]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem clear_16 : nopt 8 state_16 = false := by
  change stepF 7 (nopt 7) state_16 = false
  rw [stepF_eq]
  have hg : (state_16 == [M60]) = false := by decide +kernel
  have hc : kidsL 7 state_16 = [state_17, state_27, state_36, state_53, state_86, state_117, state_145, state_150, state_160, state_164, state_173, state_178, state_190, state_195, state_196] := by decide +kernel
  rw [hg, Bool.false_or, hc]
  simp only [List.any_cons, List.any_nil, Bool.false_or, clear_17, clear_27, clear_36, clear_53, clear_86, clear_117, clear_145, clear_150, clear_160, clear_164, clear_173, clear_178, clear_190, clear_195, clear_196]

def state_197 : List ℕ := [bigNat_9, bigNat_6, bigNat_7, bigNat_12, bigNat_10, bigNat_13, bigNat_8]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem clear_197 : nopt 8 state_197 = false := by decide +kernel

def state_198 : List ℕ := [bigNat_9, bigNat_6, bigNat_7, bigNat_12, bigNat_11, bigNat_13, bigNat_8]

def state_199 : List ℕ := [wire_18, bigNat_7, bigNat_12, bigNat_11, bigNat_13, bigNat_8]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem clear_199 : nopt 7 state_199 = false := by decide +kernel

def state_200 : List ℕ := [bigNat_6, bigNat_7, wire_20, bigNat_11, bigNat_13, bigNat_8]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem clear_200 : nopt 7 state_200 = false := by decide +kernel

def state_201 : List ℕ := [bigNat_9, bigNat_7, wire_21, bigNat_11, bigNat_13, bigNat_8]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem clear_201 : nopt 7 state_201 = false := by decide +kernel

def state_202 : List ℕ := [bigNat_9, bigNat_7, bigNat_12, bigNat_11, wire_16, bigNat_8]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem clear_202 : nopt 7 state_202 = false := by decide +kernel

def state_203 : List ℕ := [bigNat_9, bigNat_6, bigNat_7, bigNat_12, bigNat_13, wire_23]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem clear_203 : nopt 7 state_203 = false := by decide +kernel

def wire_38 : ℕ := (Nat.lor (Nat.shiftLeft 0xe1c30c 64) 0x60a28fffc0000000)

def state_204 : List ℕ := [bigNat_9, bigNat_6, bigNat_7, bigNat_12, bigNat_11, wire_38]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem clear_204 : nopt 7 state_204 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem clear_198 : nopt 8 state_198 = false := by
  change stepF 7 (nopt 7) state_198 = false
  rw [stepF_eq]
  have hg : (state_198 == [M60]) = false := by decide +kernel
  have hc : kidsL 7 state_198 = [state_199, state_200, state_201, state_202, state_203, state_204] := by decide +kernel
  rw [hg, Bool.false_or, hc]
  simp only [List.any_cons, List.any_nil, Bool.false_or, clear_199, clear_200, clear_201, clear_202, clear_203, clear_204]

def state_205 : List ℕ := [bigNat_4, bigNat_5, bigNat_6, bigNat_10, bigNat_11, bigNat_13, bigNat_8]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem clear_205 : nopt 8 state_205 = false := by decide +kernel

def state_206 : List ℕ := [bigNat_4, bigNat_5, bigNat_7, bigNat_10, bigNat_11, bigNat_13, bigNat_8]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem clear_206 : nopt 8 state_206 = false := by decide +kernel

def state_207 : List ℕ := [bigNat_6, bigNat_7, bigNat_10, bigNat_11, bigNat_13, bigNat_8]

def wire_39 : ℕ := (Nat.lor (Nat.shiftLeft 0x1831c7 64) 0xbc4100003ffff000)

def state_208 : List ℕ := [bigNat_6, wire_39, bigNat_10, bigNat_11, bigNat_13, bigNat_8]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem clear_208 : nopt 7 state_208 = false := by decide +kernel

def state_209 : List ℕ := [bigNat_7, wire_39, bigNat_10, bigNat_11, bigNat_13, bigNat_8]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem clear_209 : nopt 7 state_209 = false := by decide +kernel

def state_210 : List ℕ := [bigNat_6, bigNat_7, wire_15, bigNat_11, bigNat_13, bigNat_8]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem clear_210 : nopt 7 state_210 = false := by decide +kernel

def state_211 : List ℕ := [bigNat_7, bigNat_10, bigNat_11, wire_16, bigNat_8]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem clear_211 : nopt 7 state_211 = false := by decide +kernel

def state_212 : List ℕ := [bigNat_6, bigNat_7, bigNat_10, bigNat_11, wire_16, bigNat_8]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem clear_212 : nopt 7 state_212 = false := by decide +kernel

def state_213 : List ℕ := [bigNat_7, bigNat_10, bigNat_11, bigNat_13, wire_16, bigNat_8]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem clear_213 : nopt 7 state_213 = false := by decide +kernel

def wire_40 : ℕ := (Nat.lor (Nat.shiftLeft 0xe9d208 64) 0xfcc30fffc007f000)

def state_214 : List ℕ := [bigNat_6, bigNat_7, bigNat_10, bigNat_11, bigNat_13, wire_40]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem clear_214 : nopt 7 state_214 = false := by decide +kernel

def state_215 : List ℕ := [bigNat_7, bigNat_10, bigNat_11, bigNat_13, bigNat_8, wire_40]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem clear_215 : nopt 7 state_215 = false := by decide +kernel

def wire_41 : ℕ := (Nat.lor (Nat.shiftLeft 0x3061cf 64) 0x88c300003ff80fff)

def state_216 : List ℕ := [bigNat_6, bigNat_10, wire_41, bigNat_11, bigNat_13, bigNat_8]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem clear_216 : nopt 7 state_216 = false := by decide +kernel

def wire_42 : ℕ := 0x3f000000

def state_217 : List ℕ := [wire_42, bigNat_6, bigNat_10, bigNat_11, bigNat_13, bigNat_8]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem clear_217 : nopt 7 state_217 = false := by decide +kernel

def state_218 : List ℕ := [bigNat_6, bigNat_10, bigNat_11, wire_17, bigNat_8]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem clear_218 : nopt 7 state_218 = false := by decide +kernel

def state_219 : List ℕ := [bigNat_6, bigNat_7, bigNat_10, bigNat_11, wire_17, bigNat_8]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem clear_219 : nopt 7 state_219 = false := by decide +kernel

def state_220 : List ℕ := [bigNat_6, bigNat_10, bigNat_11, bigNat_13, wire_17, bigNat_8]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem clear_220 : nopt 7 state_220 = false := by decide +kernel

def wire_43 : ℕ := (Nat.lor (Nat.shiftLeft 0xf1e3cf 64) 0x40820ffffff80000)

def state_221 : List ℕ := [bigNat_6, bigNat_7, bigNat_10, bigNat_11, bigNat_13, wire_43]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem clear_221 : nopt 7 state_221 = false := by decide +kernel

def state_222 : List ℕ := [bigNat_6, bigNat_10, bigNat_11, bigNat_13, bigNat_8, wire_43]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem clear_222 : nopt 7 state_222 = false := by decide +kernel

def wire_44 : ℕ := (Nat.lor (Nat.shiftLeft 0x60c238 64) 0xcbcb20003fffffff)

def state_223 : List ℕ := [bigNat_6, bigNat_7, bigNat_10, wire_44, bigNat_13, bigNat_8]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem clear_223 : nopt 7 state_223 = false := by decide +kernel

def state_224 : List ℕ := [bigNat_6, bigNat_7, bigNat_11, wire_44, bigNat_13, bigNat_8]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem clear_224 : nopt 7 state_224 = false := by decide +kernel

def wire_45 : ℕ := (Nat.lor (Nat.shiftLeft 0xa1410c 64) 0xa8e3800000f80fff)

def state_225 : List ℕ := [bigNat_6, bigNat_7, bigNat_10, bigNat_11, wire_45, bigNat_8]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem clear_225 : nopt 7 state_225 = false := by decide +kernel

def state_226 : List ℕ := [bigNat_6, bigNat_7, bigNat_11, bigNat_13, wire_45, bigNat_8]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem clear_226 : nopt 7 state_226 = false := by decide +kernel

def wire_46 : ℕ := (Nat.lor (Nat.shiftLeft 0xc18334 64) 0x6328a0003f07f000)

def state_227 : List ℕ := [bigNat_6, bigNat_7, bigNat_10, bigNat_11, wire_46, bigNat_8]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem clear_227 : nopt 7 state_227 = false := by decide +kernel

def state_228 : List ℕ := [bigNat_6, bigNat_7, bigNat_10, bigNat_13, wire_46, bigNat_8]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem clear_228 : nopt 7 state_228 = false := by decide +kernel

def state_229 : List ℕ := [bigNat_6, bigNat_7, bigNat_10, bigNat_11, bigNat_13, wire_23]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem clear_229 : nopt 7 state_229 = false := by decide +kernel

def wire_47 : ℕ := (Nat.lor (Nat.shiftLeft 0x810000 64) 0x0)

def state_230 : List ℕ := [bigNat_6, bigNat_7, bigNat_10, bigNat_11, wire_47, bigNat_8]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem clear_230 : nopt 7 state_230 = false := by decide +kernel

def state_231 : List ℕ := [bigNat_6, bigNat_7, bigNat_10, bigNat_11, bigNat_13, wire_38]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem clear_231 : nopt 7 state_231 = false := by decide +kernel

def wire_48 : ℕ := (Nat.lor (Nat.shiftLeft 0xf7efff 64) 0x43befffffff80fff)

def state_232 : List ℕ := [bigNat_7, bigNat_10, bigNat_11, bigNat_13, bigNat_8, wire_48]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem clear_232 : nopt 7 state_232 = false := by decide +kernel

def wire_49 : ℕ := (Nat.lor (Nat.shiftLeft 0xefde38 64) 0xffffffffc007ffff)

def state_233 : List ℕ := [bigNat_6, bigNat_10, bigNat_11, bigNat_13, bigNat_8, wire_49]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem clear_233 : nopt 7 state_233 = false := by decide +kernel

def wire_50 : ℕ := (Nat.lor (Nat.shiftLeft 0xdfbff7 64) 0x773cffffff07f000)

def state_234 : List ℕ := [bigNat_6, bigNat_7, bigNat_11, bigNat_13, wire_50, bigNat_8]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem clear_234 : nopt 7 state_234 = false := by decide +kernel

def wire_51 : ℕ := (Nat.lor (Nat.shiftLeft 0xbf7dcf 64) 0xbcf7dfffc0f80fff)

def state_235 : List ℕ := [bigNat_6, bigNat_7, bigNat_10, bigNat_13, wire_51, bigNat_8]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem clear_235 : nopt 7 state_235 = false := by decide +kernel

def wire_52 : ℕ := (Nat.lor (Nat.shiftLeft 0x7efefb 64) 0xdfdf7fffffffffff)

def state_236 : List ℕ := [bigNat_6, bigNat_7, bigNat_10, bigNat_11, wire_52, bigNat_8]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem clear_236 : nopt 7 state_236 = false := by decide +kernel

def wire_53 : ℕ := (Nat.lor (Nat.shiftLeft 0x1e3df7 64) 0xbf7df0003fffffff)

def state_237 : List ℕ := [bigNat_6, bigNat_7, wire_53, bigNat_10, bigNat_11, bigNat_13]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem clear_237 : nopt 7 state_237 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem clear_207 : nopt 8 state_207 = false := by
  change stepF 7 (nopt 7) state_207 = false
  rw [stepF_eq]
  have hg : (state_207 == [M60]) = false := by decide +kernel
  have hc : kidsL 7 state_207 = [state_208, state_209, state_210, state_211, state_212, state_213, state_214, state_215, state_216, state_217, state_218, state_219, state_220, state_221, state_222, state_223, state_224, state_225, state_226, state_227, state_228, state_229, state_230, state_231, state_232, state_233, state_234, state_235, state_236, state_237] := by decide +kernel
  rw [hg, Bool.false_or, hc]
  simp only [List.any_cons, List.any_nil, Bool.false_or, clear_208, clear_209, clear_210, clear_211, clear_212, clear_213, clear_214, clear_215, clear_216, clear_217, clear_218, clear_219, clear_220, clear_221, clear_222, clear_223, clear_224, clear_225, clear_226, clear_227, clear_228, clear_229, clear_230, clear_231, clear_232, clear_233, clear_234, clear_235, clear_236, clear_237]

def state_238 : List ℕ := [bigNat_9, bigNat_6, bigNat_7, bigNat_10, bigNat_11, bigNat_13, bigNat_8]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem clear_238 : nopt 8 state_238 = false := by decide +kernel

def state_239 : List ℕ := [bigNat_4, bigNat_6, bigNat_7, bigNat_10, bigNat_11, bigNat_13, bigNat_8]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem clear_239 : nopt 8 state_239 = false := by decide +kernel

def state_240 : List ℕ := [bigNat_5, bigNat_6, bigNat_7, bigNat_10, bigNat_11, bigNat_13, bigNat_8]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem clear_240 : nopt 8 state_240 = false := by decide +kernel

def state_241 : List ℕ := [bigNat_6, bigNat_7, bigNat_12, bigNat_10, bigNat_11, bigNat_13, bigNat_8]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem clear_241 : nopt 8 state_241 = false := by decide +kernel

def rootList : List (List ℕ) := [state_0, state_9, state_16, state_197, state_198, state_205, state_206, state_207, state_238, state_239, state_240, state_241]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem roots_eq_list : ROOTS = rootList := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem roots_ok : ROOTS.all (fun l => !nopt 8 l) = true := by
  rw [roots_eq_list]
  simp only [rootList, List.all_cons, clear_0, clear_9, clear_16, clear_197, clear_198, clear_205, clear_206, clear_207, clear_238, clear_239, clear_240, clear_241, Bool.not_false, Bool.true_and, List.all_nil]

lemma roots_no_live : ∀ l ∈ ROOTS, l.Nodup → ¬ live bopP uopP M60 8 l.toFinset := by
  intro l hl hnd hlive; have h1 := nopt_complete 8 l hnd hlive
  have h2 := List.all_eq_true.mp roots_ok l hl; rw [h1] at h2; exact Bool.noConfusion h2

theorem refute_core (C : Circuit) (hF : ∀ g ∈ C.gates, okGateN g) (hs : C.size ≤ 8)
    (hrep : PEqualNP.Represents.Represents (fun u v : Fin 5 => (9637954 : ℕ).testBit (5 * u.val + v.val)) C) : False := by
  have hinv : ∀ i, inAvail INP2P.toFinset (beh X2P i) := by
    intro i; by_cases h : i < 10
    · have hm := List.all_eq_true.mp hINP2P_cov i (List.mem_range.mpr h)
      simp only [Bool.or_eq_true, Nat.beq_eq, List.contains_iff_mem] at hm
      rcases hm with (h0 | h1) | hmem
      · exact Or.inl h0
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr (List.mem_toFinset.mpr hmem))
    · exact Or.inl (beh_beyond hX2P_wlen (Nat.le_of_not_lt h))
  have hfin : beh (stepAll C.gates X2P) C.output = M60 := by
    rw [← hGOAL_eq, beh, stepAll_eq, List.map_map]
    congr 1; unfold X2P; rw [List.map_map]
    apply List.map_congr_left; intro p _; exact hrep p.1 p.2
  have hb := build_mono (to_buildP C.gates hF 10 X2P INP2P.toFinset hX2P_wlen hX2P_len hinv C.output hfin) hs
  obtain ⟨S, hS, hlive⟩ := compress hb
  let l := INP2P.filter (fun x => decide (x ∈ S))
  have hl_sub : l ∈ INP2P.sublists := List.mem_sublists.mpr List.filter_sublist
  have hl_nd : l.Nodup := hINP2P_nd.filter _
  have hl_fs : l.toFinset = S := by
    ext x; simp only [l, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    exact ⟨fun h => h.2, fun h => ⟨List.mem_toFinset.mp (hS h), h⟩⟩
  have hlive' : live bopP uopP M60 8 l.toFinset := hl_fs ▸ hlive
  have hcard : l.length ≤ 8 + 1 := by rw [← List.toFinset_card_of_nodup hl_nd]; exact live_card hlive'
  have hne : l.isEmpty = false := by
    cases hl : l
    · exfalso
      have h1 := ncuts1_of_live hlive'
      rw [hl, ncuts_nil] at h1; exact hM60_proper.1 h1.symm
    · rfl
  have hok : okRoot l = true := by
    unfold okRoot
    simp only [hne, Bool.not_false, Bool.true_and, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq]
    refine ⟨⟨hcard, ?_⟩, ?_⟩
    · cases hnt : NT
      · simp only [Bool.false_and]; exact ncuts0_of_live hl_nd hlive' (Or.inl hnt)
      · cases hlen : Nat.beq l.length (8 + 1)
        · simp only [Bool.not_false, Bool.and_self]; exact ncuts1_of_live hlive'
        · simp only [Bool.not_true, Bool.and_false]; exact ncuts0_of_live hl_nd hlive' (Or.inr (Nat.beq_eq.mp hlen))
    · split_ifs with h
      · exact disjPair_of_live hl_nd hlive' h.2
      · rfl
  have hl_root : l ∈ ROOTS := List.mem_filter.mpr ⟨hl_sub, hok⟩
  exact roots_no_live l hl_root hl_nd hlive'

end CircP

end PEqualNP.Outside.L_meta_77449

theorem PEqualNP.Outside.L_meta_77449 : ¬ (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 8 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9637954 (5 * i.val + j.val)) C) := by
  rintro ⟨C, h, _, hs, hr⟩
  exact PEqualNP.Outside.L_meta_77449.refute_core C (fun g hg => ⟨(h g hg).1, (h g hg).2, by simp [PEqualNP.Outside.L_meta_77449.NT]⟩) hs hr
