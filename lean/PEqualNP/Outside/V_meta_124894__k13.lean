import PEqualNP.Defs
import PEqualNP.Defs.MetaComplexityLgpMono
import PEqualNP.Defs.NestedCoverCircuit
import PEqualNP.Defs.Represents
import PEqualNP.Defs.NotBracket

namespace PEqualNP.Outside.V_meta_124894__k13

theorem engine_credit_bose317_V_meta_124620_k12_Apache2 : True := trivial

def bigNat_0 : Nat := (Nat.lor (Nat.shiftLeft 0x7fffffff 64) 0xffffffffffffffff)
def bigNat_1 : Nat := (Nat.lor (Nat.shiftLeft 0x80000000 64) 0x0)
def bigNat_2 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x3fffffffffffffff 64) 0xffffffffffffffff) 64) 0xffffffffffffffff)
def bigNat_3 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x3fffffffffffffff 64) 0xffffffff80000000) 64) 0x0)
def bigNat_4 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1021200005222104 64) 0x9805090002420000) 64) 0x8840069a20480308)
def bigNat_5 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x2e808050800c0452 64) 0x2a62a000000000) 64) 0x0)
def bigNat_6 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x11063a010000 64) 0x10001214110229) 64) 0x6401200080a28024)
def bigNat_7 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x5804200090c801 64) 0x400804440882846) 64) 0x23450200c1120c0)
def bigNat_8 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x6088040000000 64) 0x140000129245190) 64) 0x100a800052045c02)
def bigNat_9 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1004209004012a8 64) 0x6280140880008400) 64) 0x180094501000011)
def bigNat_10 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x20103021a282080 64) 0xa06041001040044) 64) 0x1010400014040880)
def bigNat_11 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xa00000060006 64) 0x9001012008814a00) 64) 0x400c014501020043)
def bigNat_12 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x2008040800105201 64) 0x4a0424832101010) 64) 0xc00a40200688600)
def bigNat_13 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x50002080808c40 64) 0xa00400628401) 64) 0x218108802200401c)
def bigNat_14 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ca0104425410120 64) 0x2018180240002180) 64) 0x202100048103000)
def bigNat_15 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x106489140000018 64) 0x414000818408002a) 64) 0x8060023880810120)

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

def P : ℕ := 95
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

def rows2P : List (Fin 6 × Fin 6) := [
  (5,1),(4,1),(2,3),(0,3),(5,3),(2,5),(3,1),(3,0),(0,5),(0,2),(4,2),(4,0),
  (4,4),(3,4),(4,3),(2,2),(3,5),(2,1),(4,0),(0,2),(3,4),(2,2),(0,2),(2,5),
  (5,1),(4,3),(3,0),(3,4),(4,0),(0,3),(4,4),(2,5),(5,1),(0,2),(5,1),(0,5),
  (0,5),(3,5),(5,1),(0,3),(5,1),(0,5),(0,2),(5,3),(3,4),(2,2),(3,0),(4,2),
  (2,3),(4,4),(3,1),(4,1),(3,0),(3,5),(0,5),(5,3),(5,3),(3,4),(2,2),(0,2),
  (4,0),(2,3),(2,1),(0,5),(2,3),(3,5),(3,0),(2,5),(4,2),(2,5),(3,0),(4,4),
  (4,4),(2,1),(5,3),(3,1),(4,2),(3,4),(4,1),(5,3),(2,1),(0,3),(4,0),(3,5),
  (2,2),(4,3),(0,3),(3,1),(4,0),(0,2),(2,5),(4,1),(2,2),(4,2),(3,4),(5,5),
  (4,5),(2,4),(3,3),(5,2),(2,0),(1,1),(3,2),(1,5),(0,1),(1,2),(5,0),(0,4),
  (5,4),(1,3),(1,2),(3,3),(0,1),(1,0),(0,0),(1,4),(2,4),(1,2),(4,5),(5,2),
  (4,5),(5,0),(3,2),(0,0),(0,1),(5,4),(5,5),(0,1),(3,2),(1,1),(0,1),(5,5),
  (1,5),(5,4),(1,3),(5,0),(0,4),(5,2),(1,3),(3,3),(5,2),(0,0),(3,2),(3,3),
  (2,4),(0,1),(1,1),(1,0),(3,2),(0,0),(5,4),(3,3),(0,4),(2,0),(0,4),(2,0),
  (2,0),(2,4),(4,5),(1,3),(5,5),(2,0),(2,4),(5,2),(1,5),(3,3),(1,4),(4,5),
  (2,0),(5,0),(3,2),(4,5),(2,4),(0,1),(5,5),(1,1),(0,0),(4,5),(4,5),(3,2),
  (3,3),(0,4),(3,3),(1,4),(5,5),(1,0),(1,4),(1,4),(0,4),(1,2)]
def oneRow (p : Fin 6 × Fin 6) : List Bool := PEqualNP.Represents.oneEach p.1 p.2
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

def INP2P : List ℕ := [bigNat_4, bigNat_5, bigNat_6, bigNat_7, bigNat_8, bigNat_9, bigNat_10, bigNat_11, bigNat_12, bigNat_13, bigNat_14, bigNat_15]
def okRoot (l : List ℕ) : Bool :=
  !l.isEmpty && Nat.ble l.length (12 + 1) &&
    Nat.beq (ncuts (NT && !Nat.beq l.length (12 + 1)) l) M60 &&
    (if NT && Nat.beq l.length 12 then disjPair l else true)
def ROOTS : List (List ℕ) := INP2P.sublists.filter okRoot

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hX2P_len : X2P.length = 2 * P := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hX2P_wlen : ∀ w ∈ X2P, w.length = 12 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hINP2P_nd : INP2P.Nodup := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hINP2P_cov : (List.range 12).all (fun i =>
    let x := beh X2P i
    Nat.beq x 0 || Nat.beq x M2 || INP2P.contains x) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hGOAL_eq : enc (rows2P.map (fun p => (11271069740 : ℕ).testBit (6 * p.1.val + p.2.val))) = M60 := by decide +kernel

abbrev Dead (x : ℕ) := x = 0 ∨ x = M2

def charge (x : ℕ) : ℕ := if Dead x then 1 else 0

def lost (f : ℕ → ℕ) (s : Finset ℕ) : ℕ := (s.filter (fun a => Dead (f a))).card

def pool (f : ℕ → ℕ) (s : Finset ℕ) : Finset ℕ := (s.image f).filter (fun a => ¬ Dead a)

theorem lost_le (f : ℕ → ℕ) (a : ℕ) (s : Finset ℕ) :
    lost f (insert a s) ≤ lost f s + charge (f a) := by
  by_cases h : Dead (f a)
  · simpa [lost, charge, Finset.filter_insert, h] using
      Finset.card_insert_le a (s.filter (fun i => Dead (f i)))
  · simp [lost, charge, Finset.filter_insert, h]

theorem lost_eq (f : ℕ → ℕ) (a : ℕ) (s : Finset ℕ) (ha : a ∉ s) :
    lost f (insert a s) = lost f s + charge (f a) := by
  have hn : a ∉ s.filter (fun i => Dead (f i)) := fun h => ha (Finset.mem_filter.mp h).1
  by_cases h : Dead (f a) <;> simp [lost, charge, Finset.filter_insert, h, hn]

theorem pool_mem {f : ℕ → ℕ} {a : ℕ} {s : Finset ℕ} (ha : a ∈ s) (hd : ¬ Dead (f a)) :
    f a ∈ pool f s := Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem f ha, hd⟩

theorem pool_sub {f : ℕ → ℕ} {r : Finset ℕ} {v : ℕ} {av : Finset ℕ}
    (hr : pool f r ⊆ av) (hv : Dead (f v) ∨ f v ∈ av) : pool f (insert v r) ⊆ av := by
  intro x hx
  obtain ⟨hi, hd⟩ := Finset.mem_filter.mp hx
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hi
  rcases Finset.mem_insert.mp ha with rfl | ha
  · exact hv.resolve_left hd
  · exact hr (pool_mem ha hd)

theorem pool_mono {f : ℕ → ℕ} {r s : Finset ℕ} (h : r ⊆ s) : pool f r ⊆ pool f s :=
  Finset.filter_subset_filter _ (Finset.image_subset_image h)

theorem build_sub {k : ℕ} {r s : Finset ℕ} (h : r ⊆ s)
    (hb : build bopP uopP M60 k r) : build bopP uopP M60 k s := by
  induction k generalizing r s with
  | zero => exact h hb
  | succ k ih =>
    rcases hb with skip | ⟨a, ha, b, hb, hne, z, hz, tail⟩ | ⟨a, ha, z, hz, tail⟩
    · exact Or.inl (ih h skip)
    · exact Or.inr (Or.inl ⟨a, h ha, b, h hb, hne, z, hz, ih (Finset.insert_subset_insert _ h) tail⟩)
    · exact Or.inr (Or.inr ⟨a, h ha, z, hz, ih (Finset.insert_subset_insert _ h) tail⟩)

structure Restriction (f : ℕ → ℕ) : Prop where
  goal : f M60 = M60
  maskAnd : ∀ a, f a &&& M2 = f a
  maskOr : ∀ a, f a ||| M2 = M2
  mapAnd : ∀ a b, f (a &&& b) = f a &&& f b
  mapOr : ∀ a b, f (a ||| b) = f a ||| f b
  mapNot : ∀ a, f (M2 ^^^ a) = M2 ^^^ f a

theorem bin_restrict {f : ℕ → ℕ} (hf : Restriction f) {a b z : ℕ} (hz : z ∈ bopP a b) :
    ((Dead (f z) ∨ f z = f a ∨ f z = f b) ∧ charge (f a) + charge (f b) ≤ charge (f z) + 1) ∨
    (¬ Dead (f a) ∧ ¬ Dead (f b) ∧ f a ≠ f b ∧ f z ∈ bopP (f a) (f b)) := by
  have hop : f z = f a &&& f b ∨ f z = f a ||| f b := by
    have h := (Finset.mem_filter.mp hz).1
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl
    · exact Or.inl (hf.mapAnd a b)
    · exact Or.inr (hf.mapOr a b)
  have sa (ha : Dead (f a)) : Dead (f z) ∨ f z = f b := by
    rcases ha with e | e <;> rcases hop with h | h <;> rw [h, e] <;>
      simp [Dead, Nat.and_comm M2, Nat.or_comm M2, hf.maskAnd, hf.maskOr]
  have sb (hb : Dead (f b)) : Dead (f z) ∨ f z = f a := by
    rcases hb with e | e <;> rcases hop with h | h <;> rw [h, e] <;>
      simp [Dead, hf.maskAnd, hf.maskOr]
  by_cases ha : Dead (f a)
  · rcases sa ha with hd | he
    · exact Or.inl ⟨Or.inl hd, by by_cases hb : Dead (f b) <;> simp [charge, ha, hb, hd]⟩
    · exact Or.inl ⟨Or.inr (Or.inr he), by simp [he, charge, ha, Nat.add_comm]⟩
  by_cases hb : Dead (f b)
  · rcases sb hb with hd | he
    · exact Or.inl ⟨Or.inl hd, by simp [charge, ha, hb, hd]⟩
    · exact Or.inl ⟨Or.inr (Or.inl he), by simp [he, charge, ha, hb]⟩
  by_cases hd : Dead (f z)
  · exact Or.inl ⟨Or.inl hd, by simp [charge, ha, hb]⟩
  by_cases he : f a = f b
  · have hz' : f z = f b := by simpa [he] using hop
    exact Or.inl ⟨Or.inr (Or.inr hz'), by simp [charge, ha, hb]⟩
  · exact Or.inr ⟨ha, hb, he, Finset.mem_filter.mpr ⟨by simpa using hop, not_or.mp hd⟩⟩

theorem restrict_live {f : ℕ → ℕ} (hf : Restriction f) {k : ℕ} {s : Finset ℕ}
    (h : live bopP uopP M60 k s) :
    ∃ j, j + lost f s ≤ k ∧ build bopP uopP M60 j (pool f s) := by
  induction k generalizing s with
  | zero =>
    change s = {M60} at h
    subst s
    have hd : ¬ Dead M60 := not_or.mpr hM60_proper
    refine ⟨0, by simp [lost, hf.goal, hM60_proper.1, hM60_proper.2], ?_⟩
    change M60 ∈ pool f {M60}
    have hd' : ¬ Dead (f M60) := by rw [hf.goal]; exact hd
    simpa only [hf.goal] using pool_mem (Finset.mem_singleton_self M60) hd'
  | succ k ih =>
    rcases h with h | ⟨a, _, b, _, _, z, hz, fresh, r, rfl, tail⟩ |
      ⟨a, _, z, hz, fresh, r, rfl, tail⟩
    · obtain ⟨j, hj, hb⟩ := ih h
      exact ⟨j, by omega, hb⟩
    · obtain ⟨j, hj, ht⟩ := ih tail
      let s := insert a (insert b r)
      have ha : a ∈ s := by simp [s]
      have hb : b ∈ s := by simp [s]
      have hr : r ⊆ s := fun w hw => by simp [s, hw]
      have hr' := pool_mono (f := f) hr
      have hzout : z ∉ r := fun h => fresh (hr h)
      rw [lost_eq f z r hzout] at hj
      have hca := lost_le f a (insert b r)
      have hcb := lost_le f b r
      rcases bin_restrict hf hz with ⟨simple, hc⟩ | ⟨da, db, ne, hz'⟩
      · have hv : Dead (f z) ∨ f z ∈ pool f s := by
          by_cases d : Dead (f z)
          · exact Or.inl d
          · rcases simple.resolve_left d with e | e
            · exact Or.inr (e ▸ pool_mem ha (e ▸ d))
            · exact Or.inr (e ▸ pool_mem hb (e ▸ d))
        exact ⟨j, by omega, build_sub (pool_sub hr' hv) ht⟩
      · have hv : pool f (insert z r) ⊆ insert (f z) (pool f s) :=
          pool_sub (fun w hw => Finset.mem_insert_of_mem (hr' hw)) (Or.inr (Finset.mem_insert_self _ _))
        refine ⟨j+1, ?_, Or.inr (Or.inl ⟨f a, pool_mem ha da, f b, pool_mem hb db, ne,
          f z, hz', build_sub hv ht⟩)⟩
        simp only [charge, da, db, ite_false, Nat.add_zero] at hca hcb
        omega
    · obtain ⟨j, hj, ht⟩ := ih tail
      have hr : r ⊆ insert a r := Finset.subset_insert _ _
      have hr' := pool_mono (f := f) hr
      have hzout : z ∉ r := fun h => fresh (hr h)
      rw [lost_eq f z r hzout] at hj
      have hca := lost_le f a r
      have hn : f z = M2 ^^^ f a := by
        have hmem : z ∈ ({M2 ^^^ a} : Finset ℕ).filter (fun x => x ≠ 0 ∧ x ≠ M2) := hz
        have he : z = M2 ^^^ a := Finset.mem_singleton.mp (Finset.mem_filter.mp hmem).1
        rw [he, hf.mapNot]
      by_cases dz : Dead (f z)
      · exact ⟨j, by by_cases da : Dead (f a) <;> simp [charge, da] at hca <;> omega,
          build_sub (pool_sub hr' (Or.inl dz)) ht⟩
      · have da : ¬ Dead (f a) := by
          rintro (e | e) <;> apply dz <;> simp [Dead, hn, e]
        have hz' : f z ∈ uopP (f a) := by
          simp only [uopP, NT, ↓reduceIte, Finset.mem_filter, Finset.mem_singleton]
          exact ⟨hn, not_or.mp dz⟩
        have hv : pool f (insert z r) ⊆ insert (f z) (pool f (insert a r)) :=
          pool_sub (fun w hw => Finset.mem_insert_of_mem (hr' hw)) (Or.inr (Finset.mem_insert_self _ _))
        refine ⟨j+1, ?_, Or.inr (Or.inr ⟨f a, pool_mem (Finset.mem_insert_self _ _) da,
          f z, hz', build_sub hv ht⟩)⟩
        simp only [charge, da, ite_false, Nat.add_zero] at hca
        omega

def project (keep p q x : ℕ) : ℕ :=
  ((x &&& keep) &&& M2) ||| ((M2 ^^^ keep) &&&
    ((if x.testBit p then M60 else 0) ||| (if x.testBit q then NGOAL else 0)))

def pick (keep p q i : ℕ) := if keep.testBit i then i else if i < P then p else q

theorem project_bit (keep p q x i : ℕ) : (project keep p q x).testBit i =
    (decide (i < 2 * P) && x.testBit (pick keep p q i)) := by
  unfold project pick
  rw [← hNGOAL_def]
  by_cases hi : i < P <;> by_cases hj : i < 2 * P <;>
    cases h₀ : keep.testBit i <;> cases h₁ : x.testBit p <;> cases h₂ : x.testBit q <;>
    simp [hi, hj, h₀, h₁, h₂, testBit_M2, testBit_M60] <;> omega

theorem project_hom {keep p q : ℕ} (hp : p < P) (hq : P ≤ q) (hq' : q < 2 * P) :
    Restriction (project keep p q) := by
  have hi {x i : ℕ} (h : 2 * P ≤ i) : (project keep p q x).testBit i = false := by
    simp [project_bit, Nat.not_lt_of_ge h]
  refine ⟨?_, fun _ => land_M2 (fun _ => hi), fun _ => lor_M2 (fun _ => hi), ?_, ?_, ?_⟩
  · apply Nat.eq_of_testBit_eq; intro i
    rw [project_bit, testBit_M60, testBit_M60]
    by_cases h : i < P <;> cases e : keep.testBit i <;> simp [pick, h, e, hp, Nat.not_lt_of_ge hq] <;> omega
  · intro a b; apply Nat.eq_of_testBit_eq; intro i
    simp only [project_bit, Nat.testBit_land]
    cases decide (i < 2 * P) <;> simp
  · intro a b; apply Nat.eq_of_testBit_eq; intro i
    simp only [project_bit, Nat.testBit_lor]
    cases decide (i < 2 * P) <;> simp
  · intro a; apply Nat.eq_of_testBit_eq; intro i
    by_cases h : i < 2 * P
    · have h' : pick keep p q i < 2 * P := by unfold pick; split_ifs <;> omega
      simp [project_bit, testBit_M2, h, h']
    · simp [project_bit, testBit_M2, h]

def viable (k : ℕ) (ws : List ℕ) : Bool :=
  Nat.ble ws.length (k + 1) &&
    (if Nat.beq ws.length (k + 1) then Nat.beq (ncuts false ws) M60 else
     if Nat.beq ws.length k then disjPair ws else Nat.beq (ncuts true ws) M60)

theorem live_viable {k : ℕ} {ws : List ℕ} (hn : ws.Nodup)
    (h : live bopP uopP M60 k ws.toFinset) : viable k ws = true := by
  have hc := live_card h
  rw [List.toFinset_card_of_nodup hn] at hc
  refine Bool.and_eq_true_iff.mpr ⟨Nat.ble_eq.mpr hc, ?_⟩
  split_ifs with h1 h2
  · exact Nat.beq_eq.mpr (ncuts0_of_live hn h (Or.inr (Nat.beq_eq.mp h1)))
  · exact disjPair_of_live hn h (Nat.beq_eq.mp h2)
  · exact Nat.beq_eq.mpr (ncuts1_of_live h)

def excludes (k : ℕ) (av : List ℕ) : Bool :=
  av.sublists.all (fun l => !viable k l || !nopt k l)

theorem excludes_sound {k : ℕ} {av : List ℕ} (hn : av.Nodup) (he : excludes k av = true)
    (hb : build bopP uopP M60 k av.toFinset) : False := by
  obtain ⟨S, hS, h⟩ := compress hb
  let l := av.filter (fun x => decide (x ∈ S))
  have hl : l.toFinset = S := by
    ext x; simp only [l, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    exact ⟨fun h => h.2, fun h => ⟨List.mem_toFinset.mp (hS h), h⟩⟩
  have h' : live bopP uopP M60 k l.toFinset := hl ▸ h
  have nd : l.Nodup := hn.filter _
  have chk := List.all_eq_true.mp he l (List.mem_sublists.mpr List.filter_sublist)
  simp [live_viable nd h', nopt_complete k l nd h'] at chk

def survivors (f : ℕ → ℕ) (l : List ℕ) : List ℕ :=
  (l.map f).filter (fun x => decide (¬ Dead x))

theorem survivors_pool (f : ℕ → ℕ) (l : List ℕ) :
    (survivors f l).toFinset = pool f l.toFinset := by
  ext x; simp [survivors, pool]

def checkPlan (l : List ℕ) (keep p q : ℕ) : Bool :=
  let f := project keep p q
  let xs := survivors f l
  decide (p < P ∧ P ≤ q ∧ q < 2 * P) && decide xs.Nodup &&
    excludes (12 - lost f l.toFinset) xs

theorem checkPlan_sound {l : List ℕ} {keep p q : ℕ} (h : checkPlan l keep p q = true)
    (bad : live bopP uopP M60 12 l.toFinset) : False := by
  simp only [checkPlan, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨j, hj, hb⟩ := restrict_live (project_hom (keep := keep) h.1.1.1 h.1.1.2.1 h.1.1.2.2) bad
  apply excludes_sound h.1.2 h.2
  rw [survivors_pool]
  exact build_mono hb (by omega)

def maskOf : ℕ → List ℕ → ℕ
  | _, [] => 0
  | s, x :: xs => (if s.testBit 0 then x else 0) ||| maskOf (s >>> 1) xs

def plans : List (ℕ × ℕ × ℕ × ℕ) := [
  (2015,846,0,95),
  (2031,874,1,96),
  (2039,483,2,96),
  (2043,483,2,96),
  (2045,481,2,96),
  (2046,486,3,96),
  (2047,846,0,95),
  (2975,2070,0,98),
  (2991,678,7,96),
  (2999,419,2,96),
  (3003,147,2,95),
  (3006,150,3,95),
  (3039,2259,2,97),
  (3055,483,2,96),
  (3063,483,2,96),
  (3067,2259,2,97),
  (3069,481,2,96),
  (3070,846,0,95),
  (3071,2259,2,97),
  (3551,1366,0,95),
  (3567,483,2,96),
  (3575,455,4,95),
  (3579,483,2,96),
  (3581,481,2,96),
  (3582,486,3,96),
  (3583,455,4,95),
  (3807,2646,0,99),
  (3823,739,5,96),
  (3831,2674,6,97),
  (3835,739,5,96),
  (3837,737,5,96),
  (3838,742,8,96),
  (3839,2646,0,99),
  (3935,1366,0,95),
  (3951,1382,1,96),
  (3959,1366,0,95),
  (3963,874,1,96),
  (3965,1364,0,95),
  (3966,1614,0,95),
  (3967,1614,0,95),
  (3999,3219,2,98),
  (4015,1443,2,96),
  (4023,1443,2,96),
  (4027,3219,2,98),
  (4029,1441,2,96),
  (4030,1806,0,95),
  (4031,3219,2,98),
  (4063,2134,0,98),
  (4079,874,1,96),
  (4087,455,4,95),
  (4091,195,2,95),
  (4094,846,0,95),
  (4095,2134,0,98)]
def plan (l : List ℕ) : ℕ × ℕ × ℕ :=
  let key := enc (INP2P.map (fun x => l.contains x))
  ((plans.find? (fun v => v.1 == key)).getD (0,0,0,P)).2

def checkRoot (l : List ℕ) : Bool :=
  let r := plan l
  checkPlan l (M2 ^^^ maskOf r.1 INP2P) r.2.1 r.2.2

def ROOTSL : List (List ℕ) := [
  [bigNat_4, bigNat_5, bigNat_6, bigNat_7, bigNat_8, bigNat_10, bigNat_11, bigNat_12, bigNat_13, bigNat_14],
  [bigNat_4, bigNat_5, bigNat_6, bigNat_7, bigNat_9, bigNat_10, bigNat_11, bigNat_12, bigNat_13, bigNat_14],
  [bigNat_4, bigNat_5, bigNat_6, bigNat_8, bigNat_9, bigNat_10, bigNat_11, bigNat_12, bigNat_13, bigNat_14],
  [bigNat_4, bigNat_5, bigNat_7, bigNat_8, bigNat_9, bigNat_10, bigNat_11, bigNat_12, bigNat_13, bigNat_14],
  [bigNat_4, bigNat_6, bigNat_7, bigNat_8, bigNat_9, bigNat_10, bigNat_11, bigNat_12, bigNat_13, bigNat_14],
  [bigNat_5, bigNat_6, bigNat_7, bigNat_8, bigNat_9, bigNat_10, bigNat_11, bigNat_12, bigNat_13, bigNat_14],
  [bigNat_4, bigNat_5, bigNat_6, bigNat_7, bigNat_8, bigNat_9, bigNat_10, bigNat_11, bigNat_12, bigNat_13, bigNat_14],
  [bigNat_4, bigNat_5, bigNat_6, bigNat_7, bigNat_8, bigNat_11, bigNat_12, bigNat_13, bigNat_15],
  [bigNat_4, bigNat_5, bigNat_6, bigNat_7, bigNat_9, bigNat_11, bigNat_12, bigNat_13, bigNat_15],
  [bigNat_4, bigNat_5, bigNat_6, bigNat_8, bigNat_9, bigNat_11, bigNat_12, bigNat_13, bigNat_15],
  [bigNat_4, bigNat_5, bigNat_7, bigNat_8, bigNat_9, bigNat_11, bigNat_12, bigNat_13, bigNat_15],
  [bigNat_4, bigNat_6, bigNat_7, bigNat_8, bigNat_9, bigNat_11, bigNat_12, bigNat_13, bigNat_15],
  [bigNat_5, bigNat_6, bigNat_7, bigNat_8, bigNat_9, bigNat_11, bigNat_12, bigNat_13, bigNat_15],
  [bigNat_4, bigNat_5, bigNat_6, bigNat_7, bigNat_8, bigNat_9, bigNat_11, bigNat_12, bigNat_13, bigNat_15],
  [bigNat_4, bigNat_5, bigNat_6, bigNat_7, bigNat_8, bigNat_10, bigNat_11, bigNat_12, bigNat_13, bigNat_15],
  [bigNat_4, bigNat_5, bigNat_6, bigNat_7, bigNat_9, bigNat_10, bigNat_11, bigNat_12, bigNat_13, bigNat_15],
  [bigNat_4, bigNat_5, bigNat_6, bigNat_8, bigNat_9, bigNat_10, bigNat_11, bigNat_12, bigNat_13, bigNat_15],
  [bigNat_4, bigNat_5, bigNat_7, bigNat_8, bigNat_9, bigNat_10, bigNat_11, bigNat_12, bigNat_13, bigNat_15],
  [bigNat_4, bigNat_6, bigNat_7, bigNat_8, bigNat_9, bigNat_10, bigNat_11, bigNat_12, bigNat_13, bigNat_15],
  [bigNat_5, bigNat_6, bigNat_7, bigNat_8, bigNat_9, bigNat_10, bigNat_11, bigNat_12, bigNat_13, bigNat_15],
  [bigNat_4, bigNat_5, bigNat_6, bigNat_7, bigNat_8, bigNat_9, bigNat_10, bigNat_11, bigNat_12, bigNat_13, bigNat_15],
  [bigNat_4, bigNat_5, bigNat_6, bigNat_7, bigNat_8, bigNat_10, bigNat_11, bigNat_12, bigNat_14, bigNat_15],
  [bigNat_4, bigNat_5, bigNat_6, bigNat_7, bigNat_9, bigNat_10, bigNat_11, bigNat_12, bigNat_14, bigNat_15],
  [bigNat_4, bigNat_5, bigNat_6, bigNat_8, bigNat_9, bigNat_10, bigNat_11, bigNat_12, bigNat_14, bigNat_15],
  [bigNat_4, bigNat_5, bigNat_7, bigNat_8, bigNat_9, bigNat_10, bigNat_11, bigNat_12, bigNat_14, bigNat_15],
  [bigNat_4, bigNat_6, bigNat_7, bigNat_8, bigNat_9, bigNat_10, bigNat_11, bigNat_12, bigNat_14, bigNat_15],
  [bigNat_5, bigNat_6, bigNat_7, bigNat_8, bigNat_9, bigNat_10, bigNat_11, bigNat_12, bigNat_14, bigNat_15],
  [bigNat_4, bigNat_5, bigNat_6, bigNat_7, bigNat_8, bigNat_9, bigNat_10, bigNat_11, bigNat_12, bigNat_14, bigNat_15],
  [bigNat_4, bigNat_5, bigNat_6, bigNat_7, bigNat_8, bigNat_10, bigNat_11, bigNat_13, bigNat_14, bigNat_15],
  [bigNat_4, bigNat_5, bigNat_6, bigNat_7, bigNat_9, bigNat_10, bigNat_11, bigNat_13, bigNat_14, bigNat_15],
  [bigNat_4, bigNat_5, bigNat_6, bigNat_8, bigNat_9, bigNat_10, bigNat_11, bigNat_13, bigNat_14, bigNat_15],
  [bigNat_4, bigNat_5, bigNat_7, bigNat_8, bigNat_9, bigNat_10, bigNat_11, bigNat_13, bigNat_14, bigNat_15],
  [bigNat_4, bigNat_6, bigNat_7, bigNat_8, bigNat_9, bigNat_10, bigNat_11, bigNat_13, bigNat_14, bigNat_15],
  [bigNat_5, bigNat_6, bigNat_7, bigNat_8, bigNat_9, bigNat_10, bigNat_11, bigNat_13, bigNat_14, bigNat_15],
  [bigNat_4, bigNat_5, bigNat_6, bigNat_7, bigNat_8, bigNat_9, bigNat_10, bigNat_11, bigNat_13, bigNat_14, bigNat_15],
  [bigNat_4, bigNat_5, bigNat_6, bigNat_7, bigNat_8, bigNat_10, bigNat_12, bigNat_13, bigNat_14, bigNat_15],
  [bigNat_4, bigNat_5, bigNat_6, bigNat_7, bigNat_9, bigNat_10, bigNat_12, bigNat_13, bigNat_14, bigNat_15],
  [bigNat_4, bigNat_5, bigNat_6, bigNat_8, bigNat_9, bigNat_10, bigNat_12, bigNat_13, bigNat_14, bigNat_15],
  [bigNat_4, bigNat_5, bigNat_7, bigNat_8, bigNat_9, bigNat_10, bigNat_12, bigNat_13, bigNat_14, bigNat_15],
  [bigNat_4, bigNat_6, bigNat_7, bigNat_8, bigNat_9, bigNat_10, bigNat_12, bigNat_13, bigNat_14, bigNat_15],
  [bigNat_5, bigNat_6, bigNat_7, bigNat_8, bigNat_9, bigNat_10, bigNat_12, bigNat_13, bigNat_14, bigNat_15],
  [bigNat_4, bigNat_5, bigNat_6, bigNat_7, bigNat_8, bigNat_9, bigNat_10, bigNat_12, bigNat_13, bigNat_14, bigNat_15],
  [bigNat_4, bigNat_5, bigNat_6, bigNat_7, bigNat_8, bigNat_11, bigNat_12, bigNat_13, bigNat_14, bigNat_15],
  [bigNat_4, bigNat_5, bigNat_6, bigNat_7, bigNat_9, bigNat_11, bigNat_12, bigNat_13, bigNat_14, bigNat_15],
  [bigNat_4, bigNat_5, bigNat_6, bigNat_8, bigNat_9, bigNat_11, bigNat_12, bigNat_13, bigNat_14, bigNat_15],
  [bigNat_4, bigNat_5, bigNat_7, bigNat_8, bigNat_9, bigNat_11, bigNat_12, bigNat_13, bigNat_14, bigNat_15],
  [bigNat_4, bigNat_6, bigNat_7, bigNat_8, bigNat_9, bigNat_11, bigNat_12, bigNat_13, bigNat_14, bigNat_15],
  [bigNat_5, bigNat_6, bigNat_7, bigNat_8, bigNat_9, bigNat_11, bigNat_12, bigNat_13, bigNat_14, bigNat_15],
  [bigNat_4, bigNat_5, bigNat_6, bigNat_7, bigNat_8, bigNat_9, bigNat_11, bigNat_12, bigNat_13, bigNat_14, bigNat_15],
  [bigNat_4, bigNat_5, bigNat_6, bigNat_7, bigNat_8, bigNat_10, bigNat_11, bigNat_12, bigNat_13, bigNat_14, bigNat_15],
  [bigNat_4, bigNat_5, bigNat_6, bigNat_7, bigNat_9, bigNat_10, bigNat_11, bigNat_12, bigNat_13, bigNat_14, bigNat_15],
  [bigNat_4, bigNat_5, bigNat_6, bigNat_8, bigNat_9, bigNat_10, bigNat_11, bigNat_12, bigNat_13, bigNat_14, bigNat_15],
  [bigNat_4, bigNat_5, bigNat_7, bigNat_8, bigNat_9, bigNat_10, bigNat_11, bigNat_12, bigNat_13, bigNat_14, bigNat_15],
  [bigNat_4, bigNat_6, bigNat_7, bigNat_8, bigNat_9, bigNat_10, bigNat_11, bigNat_12, bigNat_13, bigNat_14, bigNat_15],
  [bigNat_5, bigNat_6, bigNat_7, bigNat_8, bigNat_9, bigNat_10, bigNat_11, bigNat_12, bigNat_13, bigNat_14, bigNat_15],
  [bigNat_4, bigNat_5, bigNat_6, bigNat_7, bigNat_8, bigNat_9, bigNat_10, bigNat_11, bigNat_12, bigNat_13, bigNat_14, bigNat_15]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem roots_eq : ROOTS = ROOTSL := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem group0 : ((ROOTSL.drop 0).take 7).all checkRoot = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem group7 : ((ROOTSL.drop 7).take 2).all checkRoot = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem group9 : ((ROOTSL.drop 9).take 2).all checkRoot = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem group12 : ((ROOTSL.drop 12).take 1).all checkRoot = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem group14 : ((ROOTSL.drop 14).take 15).all checkRoot = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem group29 : ((ROOTSL.drop 29).take 15).all checkRoot = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem group44 : ((ROOTSL.drop 44).take 8).all checkRoot = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem group52 : ((ROOTSL.drop 52).take 1).all checkRoot = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem group54 : ((ROOTSL.drop 54).take 1).all checkRoot = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem group55 : (ROOTSL.drop 55).all checkRoot = true := by decide +kernel

def checkPlanAt (k : ℕ) (l : List ℕ) (keep p q : ℕ) : Bool :=
  let f := project keep p q
  let xs := survivors f l
  decide (p < P ∧ P ≤ q ∧ q < 2 * P) && decide xs.Nodup && excludes (k - lost f l.toFinset) xs

theorem checkPlanAt_sound {k : ℕ} {l : List ℕ} {keep p q : ℕ} (h : checkPlanAt k l keep p q = true)
    (bad : live bopP uopP M60 k l.toFinset) : False := by
  simp only [checkPlanAt, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨j, hj, hb⟩ := restrict_live (project_hom (keep := keep) h.1.1.1 h.1.1.2.1 h.1.1.2.2) bad
  apply excludes_sound h.1.2 h.2
  rw [survivors_pool]
  exact build_mono hb (by omega)

def fpr (ws : List ℕ) : ℕ := ws.foldl (fun h x => (h * 1000003 + x) % 4611686018427387847) 0

noncomputable def NODES : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
  (9, 2456893822559719683, 1, 182, 7, 96),
  (9, 105857848071577883, 1, 678, 7, 96),
  (9, 4063797129271159153, 1, 791, 3, 95),
  (9, 1694441452092365906, 1, 662, 2, 95),
  (9, 3778673247568592010, 1, 218, 0, 99),
  (9, 1427637273080450210, 1, 906, 0, 95),
  (9, 773890535852643633, 1, 598, 0, 101),
  (9, 3016220877101238233, 1, 662, 2, 95),
  (9, 2488770085042701099, 1, 218, 0, 99),
  (9, 137734110554559299, 1, 906, 0, 95),
  (9, 4095673391754140569, 1, 790, 0, 95),
  (9, 1726317714575347322, 1, 668, 0, 95),
  (9, 113931138521947859, 1, 218, 0, 99),
  (9, 2374581182461193906, 1, 907, 0, 95),
  (9, 1720834445233387329, 1, 818, 1, 96),
  (9, 3963164786481981929, 1, 668, 0, 95),
  (9, 3436047871958384297, 1, 218, 0, 99),
  (9, 1085011897470242497, 1, 906, 0, 95),
  (9, 431265160242435920, 1, 790, 0, 95),
  (9, 2673595501491030520, 1, 662, 2, 95),
  (9, 1102651903568496283, 1, 218, 0, 99),
  (9, 3363301947507742330, 1, 714, 0, 98),
  (9, 2709555210279935753, 1, 790, 0, 95),
  (9, 340199533101142506, 1, 662, 2, 95),
  (9, 3811718340267619203, 1, 218, 0, 99),
  (9, 1460682365779477403, 1, 906, 0, 95),
  (9, 806935628551670826, 1, 790, 0, 95),
  (9, 3049265969800265426, 1, 662, 2, 95),
  (9, 895715956956872799, 1, 218, 0, 99),
  (9, 3156366000896118846, 1, 906, 0, 95),
  (9, 2502619263668312269, 1, 314, 1, 96),
  (9, 133263586489519022, 1, 662, 2, 95),
  (9, 17520125530448846, 1, 182, 7, 96),
  (9, 2278170169469694893, 1, 678, 7, 96),
  (9, 1624423432241888316, 1, 790, 0, 95),
  (9, 3866753773490482916, 1, 662, 2, 95),
  (9, 3844088944696433515, 1, 218, 0, 99),
  (9, 1493052970208291715, 1, 906, 0, 95),
  (9, 839306232980485138, 1, 790, 0, 95),
  (9, 3081636574229079738, 1, 662, 2, 95),
  (9, 4512338383025685277, 1, 218, 0, 99),
  (9, 2161302408537543477, 1, 906, 0, 95),
  (9, 1507555671309736900, 1, 790, 0, 95),
  (9, 3749886012558331500, 1, 662, 2, 95),
  (9, 607238106565654666, 1, 218, 0, 99),
  (9, 2867888150504900713, 1, 906, 0, 95),
  (9, 2214141413277094136, 1, 790, 0, 95),
  (9, 4456471754525688736, 1, 214, 2, 97),
  (9, 2522546812830906622, 1, 218, 0, 99),
  (9, 171510838342764822, 1, 906, 0, 95),
  (9, 4129450119542346092, 1, 790, 0, 95),
  (9, 1760094442363552845, 1, 662, 2, 95),
  (9, 670423044294786958, 1, 218, 0, 99),
  (9, 2931073088234033005, 1, 906, 0, 95),
  (9, 2277326351006226428, 1, 790, 0, 95),
  (9, 4519656692254821028, 1, 662, 2, 95),
  (9, 4389212785967461870, 1, 218, 0, 99),
  (9, 2038176811479320070, 1, 906, 0, 95),
  (9, 1384430074251513493, 1, 790, 0, 95),
  (9, 3626760415500108093, 1, 662, 2, 95),
  (9, 4207574162581928787, 1, 458, 0, 98),
  (9, 1856538188093786987, 1, 906, 0, 95),
  (9, 1202791450865980410, 1, 790, 0, 95),
  (9, 3445121792114575010, 1, 662, 2, 95),
  (9, 905568030093837540, 1, 411, 0, 95),
  (9, 3166218074033083587, 1, 906, 0, 95),
  (9, 2512471336805277010, 1, 790, 0, 95),
  (9, 143115659626483763, 1, 662, 2, 95),
  (9, 3181327248474512312, 1, 458, 0, 98),
  (9, 830291273986370512, 1, 906, 0, 95),
  (9, 176544536758563935, 1, 790, 0, 95),
  (9, 2418874878007158535, 1, 663, 2, 95),
  (9, 2763975005878802408, 1, 218, 0, 99),
  (9, 412939031390660608, 1, 906, 0, 95),
  (9, 4370878312590241878, 1, 790, 0, 95),
  (9, 989616639530539381, 1, 217, 0, 99),
  (9, 3250266683469785428, 1, 905, 0, 95),
  (9, 46293430452887050, 1, 179, 7, 96),
  (9, 2306943474392133097, 1, 675, 7, 96),
  (9, 3546868481505128340, 1, 217, 0, 99),
  (9, 1195832507016986540, 1, 905, 0, 95),
  (9, 3570084191021590736, 1, 213, 0, 99),
  (9, 1219048216533448936, 1, 901, 0, 95),
  (9, 3948244355178092312, 1, 182, 5, 97),
  (9, 1597208380689950512, 1, 678, 2, 97),
  (9, 4398775401812658881, 1, 901, 0, 95),
  (9, 2552420816849065943, 1, 213, 0, 99),
  (9, 4308070786083392171, 1, 205, 0, 99),
  (9, 3110018938459284203, 1, 171, 7, 96),
  (9, 1658453268400827201, 1, 205, 0, 99),
  (9, 2663019796152202347, 1, 205, 0, 99),
  (9, 3492407046858670261, 1, 155, 7, 96),
  (9, 4188655054550366133, 1, 155, 7, 96),
  (9, 755793471155597907, 1, 173, 0, 99),
  (9, 3670643761755610372, 1, 158, 5, 97),
  (9, 3628075078370541847, 1, 188, 6, 97),
  (9, 1151602631989721093, 1, 173, 0, 99),
  (9, 741757555909891231, 1, 166, 2, 97),
  (9, 4004502939284504526, 1, 155, 7, 96),
  (9, 64648467476378740, 1, 173, 0, 99),
  (9, 318856538457783856, 1, 173, 0, 99),
  (9, 718735742679925835, 1, 109, 0, 99),
  (9, 1704397178659148088, 1, 91, 7, 96),
  (9, 3362409968076433174, 1, 109, 0, 99),
  (9, 3511943569878283651, 1, 109, 0, 99),
  (9, 1964519661398526489, 1, 91, 7, 96),
  (9, 278014110461364200, 1, 109, 0, 99),
  (9, 344173179074839355, 1, 229, 0, 98),
  (9, 4480215750785660652, 1, 229, 0, 98),
  (9, 3832710404628072440, 1, 195, 4, 95),
  (9, 2783467166435069884, 1, 229, 0, 98),
  (9, 1190134492505940386, 1, 205, 0, 95),
  (9, 1755901328185813949, 1, 217, 1, 96),
  (9, 183616111017958484, 1, 229, 0, 98),
  (9, 3071055250281576353, 1, 109, 0, 99),
  (9, 4262023324821610037, 1, 645, 0, 95),
  (9, 964208272385172818, 1, 344, 1, 96),
  (9, 2847876638004084019, 1, 389, 0, 95),
  (9, 3142001918644850016, 1, 338, 2, 96),
  (9, 2444289083765474163, 1, 389, 0, 95),
  (9, 4156933790035469668, 1, 338, 2, 96),
  (9, 1509775211438418924, 1, 91, 7, 96),
  (9, 3771883635262628131, 1, 229, 0, 98),
  (9, 4208497778820124067, 1, 109, 0, 99),
  (9, 1653290498557356934, 1, 338, 2, 96),
  (9, 2517662815059000566, 1, 389, 0, 95),
  (9, 307784877293374894, 1, 109, 0, 99),
  (9, 3288331979568788819, 1, 91, 7, 96),
  (9, 1615755558781361538, 1, 109, 0, 99),
  (9, 3993823500311143798, 1, 109, 0, 99),
  (9, 3295125623507717513, 1, 91, 7, 96),
  (9, 3302111184000105974, 1, 109, 0, 99),
  (9, 619377822698278267, 1, 91, 7, 96),
  (9, 4512124208719955167, 1, 91, 7, 96),
  (9, 4036480762003388617, 1, 91, 7, 96),
  (9, 3388975415845800405, 1, 91, 7, 96),
  (9, 1312166339403541914, 1, 109, 0, 99),
  (9, 3328148646480356096, 1, 109, 0, 99),
  (9, 471743421571332827, 1, 90, 7, 96),
  (9, 1457404857550555080, 1, 31, 7, 102),
  (9, 4233223429677067644, 1, 93, 6, 101),
  (9, 3961505457711531059, 1, 31, 7, 102),
  (9, 2638830249729852749, 1, 28, 5, 97),
  (9, 4109714811776583155, 1, 94, 5, 97),
  (9, 2370310400564139248, 1, 91, 7, 96),
  (9, 3661706217914360142, 1, 109, 0, 95),
  (9, 3487616532907438029, 1, 90, 7, 96),
  (9, 3665853247804378140, 1, 106, 5, 97),
  (9, 3623284564419309615, 1, 108, 6, 97),
  (9, 1751110814234581717, 1, 169, 1, 96),
  (9, 3283541465617556587, 1, 61, 0, 99),
  (9, 440421941782891700, 1, 63, 7, 99),
  (9, 1498566002943489034, 1, 111, 16, 95),
  (9, 124552878667257184, 1, 43, 8, 96),
  (9, 3202535647689033212, 1, 170, 5, 96),
  (9, 2086621379412080061, 1, 674, 2, 96),
  (9, 1425094036561590114, 1, 709, 0, 98),
  (9, 2254481287268058028, 1, 659, 7, 96),
  (9, 2950729294959753900, 1, 659, 7, 96),
  (9, 4129553729992373521, 1, 677, 0, 98),
  (9, 2432718002164998139, 1, 662, 2, 97),
  (9, 2390149318779929614, 1, 692, 2, 97),
  (9, 4525362890826496707, 1, 677, 0, 98),
  (9, 4115517814746666845, 1, 166, 2, 97),
  (9, 3412609398788762702, 1, 154, 5, 96),
  (9, 4071983361457910165, 1, 901, 0, 95),
  (9, 3692616797294559470, 1, 901, 0, 95),
  (9, 4092496001516701449, 1, 837, 0, 95),
  (9, 466471419068535855, 1, 595, 7, 96),
  (9, 2124484208485820941, 1, 837, 0, 95),
  (9, 4411339434769355812, 1, 90, 5, 96),
  (9, 726593901807914256, 1, 595, 7, 96),
  (9, 3651774369298139814, 1, 613, 0, 98),
  (9, 3717933437911614969, 1, 709, 0, 95),
  (9, 3242289991195048419, 1, 709, 0, 95),
  (9, 2594784645037460207, 1, 195, 4, 95),
  (9, 1545541406844457651, 1, 709, 0, 95),
  (9, 1138303288545604703, 1, 153, 1, 96),
  (9, 517975568595201716, 1, 721, 1, 96),
  (9, 3557376369854734098, 1, 229, 0, 98),
  (9, 4142592947546060492, 1, 165, 0, 98),
  (9, 2075331396815641570, 1, 709, 0, 95),
  (9, 2558717046828828020, 1, 453, 0, 95),
  (9, 2853968229289506273, 1, 339, 7, 96),
  (9, 2155129492590218164, 1, 453, 0, 95),
  (9, 80492507872535865, 1, 344, 1, 96),
  (9, 3867774198860213669, 1, 339, 7, 96),
  (9, 1229622957076461045, 1, 357, 0, 98),
  (9, 2888167870749991178, 1, 453, 0, 95),
  (9, 3324782014307487114, 1, 453, 0, 95),
  (9, 1364130907382100935, 1, 453, 0, 95),
  (9, 2377210217534595655, 1, 453, 0, 95),
  (9, 4035755131208125788, 1, 357, 0, 98),
  (9, 2404616215056151866, 1, 339, 7, 96),
  (9, 2037862244519021145, 1, 90, 5, 96),
  (9, 3110107735798506845, 1, 453, 0, 95),
  (9, 2411409858995080560, 1, 339, 7, 96),
  (9, 2418395419487469021, 1, 453, 0, 95),
  (9, 2285471693300143360, 1, 193, 0, 95),
  (9, 1461067365860433317, 1, 323, 7, 96),
  (9, 2161088234231813367, 1, 452, 0, 95),
  (9, 1685444787515246817, 1, 389, 0, 95),
  (9, 1037939441357658605, 1, 339, 7, 96),
  (9, 3572816383342787961, 1, 339, 7, 96),
  (9, 1331322667070189576, 1, 229, 0, 98),
  (9, 2732393465510578874, 1, 452, 0, 95),
  (9, 3718054901489801127, 1, 279, 3, 98),
  (9, 1882187455188925844, 1, 389, 0, 95),
  (9, 1964679478301364539, 1, 151, 3, 98),
  (9, 131314513279522241, 1, 148, 2, 97),
  (9, 1758678837288441355, 1, 453, 0, 95),
  (9, 19274426075997448, 1, 339, 7, 96),
  (9, 1664880238504193622, 1, 229, 0, 95),
  (9, 1136580558419296229, 1, 453, 0, 95),
  (9, 1314817273316236340, 1, 453, 0, 95),
  (9, 1272248589931167815, 1, 341, 0, 98),
  (9, 4011760858173827764, 1, 357, 0, 95),
  (9, 2749873470011451870, 1, 229, 0, 95),
  (9, 1286715486207390067, 1, 229, 0, 95),
  (9, 432843206277594395, 1, 119, 4, 98),
  (9, 2544592223759949039, 1, 133, 0, 95),
  (9, 3602736284920546373, 1, 161, 0, 95),
  (9, 3283679091481803539, 1, 229, 0, 95),
  (9, 629362809700900972, 1, 229, 0, 95),
  (9, 2334912923066447305, 1, 101, 0, 95),
  (9, 2986460209462636025, 1, 101, 0, 95),
  (9, 3188302651170436173, 1, 108, 6, 97),
  (9, 1491466923343060791, 1, 213, 0, 99),
  (9, 1814646661898594217, 1, 47, 7, 96),
  (9, 753665046244896807, 1, 35, 4, 95),
  (9, 1950376891579823940, 1, 353, 0, 98),
  (9, 253541163752448558, 1, 339, 4, 98),
  (9, 930930897385957264, 1, 171, 7, 96),
  (9, 3014315090184142854, 1, 161, 0, 95),
  (9, 676929825889776256, 1, 789, 0, 95),
  (9, 1228676653364741646, 1, 787, 0, 95),
  (9, 3501861827363804216, 1, 787, 0, 95),
  (9, 166886396157752604, 1, 787, 0, 95),
  (9, 370913378817541929, 1, 309, 1, 96),
  (9, 659521642777789481, 1, 295, 6, 101),
  (9, 1943607983184941035, 1, 301, 1, 96),
  (9, 3000192505412219141, 1, 779, 0, 95),
  (9, 282141293202514384, 1, 779, 0, 95),
  (9, 1502528613112272134, 1, 587, 0, 101),
  (9, 2331915863818740048, 1, 793, 1, 96),
  (9, 4206988306543055541, 1, 555, 0, 101),
  (9, 2510152578715680159, 1, 787, 3, 98),
  (9, 2467583895330611634, 1, 570, 2, 97),
  (9, 4602797467377178727, 1, 555, 0, 101),
  (9, 2844011756244574313, 1, 285, 1, 96),
  (9, 3515843302863836374, 1, 62, 9, 97),
  (9, 811101922531867631, 1, 793, 1, 96),
  (9, 413234312167964045, 1, 555, 0, 101),
  (9, 3770051373845241490, 1, 779, 0, 95),
  (9, 685903057283811913, 1, 593, 7, 96),
  (9, 3692816766045414446, 1, 594, 2, 97),
  (9, 222530951347328998, 1, 85, 7, 96),
  (9, 4297603171240221722, 1, 600, 2, 96),
  (9, 1945564301753093125, 1, 593, 7, 96),
  (9, 1600287510357797394, 1, 779, 0, 95),
  (9, 3017751667724998111, 1, 651, 0, 95),
  (9, 2875272514925729263, 1, 193, 4, 95),
  (9, 845359636657840793, 1, 651, 0, 95),
  (9, 3863712981156099142, 1, 157, 1, 96),
  (9, 1144393728727673731, 1, 651, 0, 95),
  (9, 4429479816835972705, 1, 665, 1, 96),
  (9, 2857194599668117240, 1, 171, 0, 99),
  (9, 3488846210318253915, 1, 171, 0, 99),
  (9, 1375149626629024712, 1, 651, 0, 95),
  (9, 1858535276642211162, 1, 395, 0, 95),
  (9, 1454947722403601306, 1, 395, 0, 95),
  (9, 1569642861291921382, 1, 395, 0, 95),
  (9, 3833156523829245390, 1, 286, 5, 97),
  (9, 3167592428673596811, 1, 409, 1, 96),
  (9, 529441186889844187, 1, 299, 0, 101),
  (9, 2187986100563374320, 1, 395, 0, 95),
  (9, 4528464208468172386, 1, 337, 7, 96),
  (9, 3371771191275569794, 1, 337, 7, 96),
  (9, 1677028447347978797, 1, 395, 0, 95),
  (9, 3335573361021508930, 1, 299, 0, 101),
  (9, 1704434444869535008, 1, 409, 1, 96),
  (9, 3760034369153789759, 1, 395, 0, 95),
  (9, 31858024082107727, 1, 157, 1, 96),
  (9, 2409925965611889987, 1, 395, 0, 95),
  (9, 1718213649300852163, 1, 395, 0, 95),
  (9, 3821057079678339158, 1, 387, 0, 95),
  (9, 1472884723788275319, 1, 157, 1, 96),
  (9, 807320628632626740, 1, 157, 1, 96),
  (9, 1507341497004006790, 1, 394, 0, 95),
  (9, 1364862344204737942, 1, 336, 2, 96),
  (9, 2919069646114981384, 1, 393, 1, 96),
  (9, 677575929842382999, 1, 163, 0, 98),
  (9, 2912910100632142531, 1, 331, 0, 95),
  (9, 4566101794174585654, 1, 203, 0, 95),
  (9, 1104932100060634778, 1, 395, 0, 95),
  (9, 3977213707275578718, 1, 409, 1, 96),
  (9, 233517154539088167, 1, 203, 0, 95),
  (9, 482833821191489652, 1, 395, 0, 95),
  (9, 661070536088429763, 1, 395, 0, 95),
  (9, 618501852703361238, 1, 155, 0, 99),
  (9, 2580397774208722309, 1, 331, 0, 95),
  (9, 1318510386046346415, 1, 203, 0, 95),
  (9, 4467038420669672459, 1, 203, 0, 95),
  (9, 520887820244484218, 1, 69, 0, 95),
  (9, 2632636837726838862, 1, 159, 0, 101),
  (9, 3690780898887436196, 1, 73, 0, 95),
  (9, 2625148860083018062, 1, 151, 6, 101),
  (9, 1982195787933639510, 1, 77, 7, 96),
  (9, 3572924232782208935, 1, 55, 0, 99),
  (9, 2251183738189998409, 1, 323, 0, 95),
  (9, 4441575246051866786, 1, 203, 3, 98),
  (9, 3940181865386856786, 1, 67, 0, 95),
  (9, 1907082448381084663, 1, 391, 0, 95),
  (9, 3796630989025389018, 1, 199, 0, 95),
  (9, 4607018507705639202, 1, 203, 3, 98),
  (9, 744270028343027277, 1, 419, 0, 95),
  (9, 2872583254311951629, 1, 355, 0, 95),
  (9, 2689208468269571982, 1, 203, 3, 98),
  (9, 1589145890898714986, 1, 138, 2, 97),
  (9, 3461269146458833685, 1, 165, 0, 99),
  (9, 1764433418631458303, 1, 151, 0, 99),
  (9, 1664206805527668131, 1, 205, 1, 96),
  (9, 1130733660209895481, 1, 69, 0, 95),
  (9, 1064031676969487577, 1, 662, 2, 95),
  (9, 2281881492025499555, 1, 661, 2, 95),
  (9, 1267068249315127826, 1, 659, 2, 95),
  (9, 495127475072139668, 1, 659, 2, 95),
  (9, 1771838062293475903, 1, 659, 2, 95),
  (9, 2609754589919549913, 1, 181, 5, 96),
  (9, 2264473308913512780, 1, 662, 0, 95),
  (9, 3548559649320664334, 1, 654, 0, 95),
  (9, 2063700264880752734, 1, 651, 2, 95),
  (9, 1887092959338237683, 1, 651, 2, 95),
  (9, 3107480279247995433, 1, 203, 2, 97),
  (9, 21429519218771372, 1, 665, 2, 96),
  (9, 1200253954251390993, 1, 171, 2, 97),
  (9, 4115104244851403458, 1, 659, 2, 97),
  (9, 4072535561466334933, 1, 690, 2, 97),
  (9, 1186218039005684317, 1, 171, 2, 97),
  (9, 4448963422380297612, 1, 157, 5, 96),
  (9, 509108950572171826, 1, 174, 0, 97),
  (9, 2416053588667590930, 1, 665, 2, 96),
  (9, 2018185978303687344, 1, 171, 2, 97),
  (9, 763317021553576942, 1, 651, 2, 95),
  (9, 2148857661754941174, 1, 587, 2, 95),
  (9, 3806870451172226260, 1, 587, 2, 95),
  (9, 3956404052974076737, 1, 590, 0, 95),
  (9, 1940760214781655183, 1, 587, 2, 95),
  (9, 2408980144494319575, 1, 601, 2, 96),
  (9, 722474593557157286, 1, 107, 2, 97),
  (9, 1221022152977043076, 1, 706, 0, 95),
  (9, 573501616700884645, 1, 193, 4, 95),
  (9, 4135959587053840155, 1, 706, 0, 95),
  (9, 73809892135042651, 1, 212, 1, 96),
  (9, 4434993679123673093, 1, 650, 0, 95),
  (9, 3108393748804584220, 1, 720, 1, 96),
  (9, 1518651776866621555, 1, 170, 0, 99),
  (9, 1119490533139460668, 1, 107, 2, 97),
  (9, 2962335314609349549, 1, 587, 2, 95),
  (9, 3740972147083214252, 1, 331, 2, 95),
  (9, 3042133410383926143, 1, 331, 2, 95),
  (9, 3156828549272246219, 1, 331, 2, 95),
  (9, 808656193382182380, 1, 334, 0, 95),
  (9, 143092098226533801, 1, 345, 2, 96),
  (9, 2116626874870169024, 1, 370, 2, 97),
  (9, 1180781664913112052, 1, 450, 0, 95),
  (9, 4211785932101195093, 1, 331, 2, 95),
  (9, 2251134825175808914, 1, 331, 2, 95),
  (9, 958652618563213100, 1, 450, 0, 95),
  (9, 311073030574445920, 1, 107, 2, 97),
  (9, 3291620132849859845, 1, 345, 2, 96),
  (9, 735534038706726749, 1, 331, 2, 95),
  (9, 1619043712062432564, 1, 334, 0, 95),
  (9, 3997111653592214824, 1, 331, 2, 95),
  (9, 3298413776788788539, 1, 331, 2, 95),
  (9, 1451701402499545911, 1, 337, 2, 96),
  (9, 3715215065036869919, 1, 93, 5, 96),
  (9, 3049650969881221340, 1, 93, 5, 96),
  (9, 3274028391536034840, 1, 345, 2, 96),
  (9, 549713968936188137, 1, 345, 2, 96),
  (9, 3233787903472103816, 1, 203, 2, 95),
  (9, 694952487083201303, 1, 344, 2, 96),
  (9, 4378802996732691052, 1, 322, 0, 95),
  (9, 2757880757429455222, 1, 158, 5, 97),
  (9, 3347262441309229378, 1, 339, 2, 97),
  (9, 1607858030096785471, 1, 345, 2, 96),
  (9, 2458081517632284305, 1, 171, 2, 95),
  (9, 2903400877337024363, 1, 353, 2, 97),
  (9, 2860832193951955838, 1, 354, 2, 97),
  (9, 1896690381290205125, 1, 322, 0, 95),
  (9, 3543074749139542553, 1, 297, 2, 96),
  (9, 2079916765335480750, 1, 171, 2, 95),
  (9, 2669772485417387998, 1, 63, 15, 97),
  (9, 1227979545632952129, 1, 175, 5, 95),
  (9, 255793182904224815, 1, 87, 5, 97),
  (9, 2957816646212356196, 1, 230, 0, 99),
  (9, 184145342033611770, 1, 158, 6, 101),
  (9, 4421268796855913137, 1, 172, 1, 96),
  (9, 2767520783353791909, 1, 47, 5, 97),
  (9, 4475748101283194547, 1, 171, 2, 97),
  (9, 2054453590717675077, 1, 171, 2, 97),
  (9, 1477380512132372719, 1, 14, 5, 97),
  (9, 4149412789629679263, 1, 341, 2, 96),
  (9, 1409509333691197309, 1, 173, 2, 96),
  (9, 2219896852371447493, 1, 171, 2, 97),
  (9, 1719890886621743963, 1, 451, 2, 95),
  (9, 3557905600870387384, 1, 410, 2, 98),
  (9, 3183343037265300904, 1, 418, 0, 95),
  (9, 1883805018841154956, 1, 171, 2, 97),
  (9, 3738030556071618766, 1, 162, 0, 95),
  (9, 1091913469280040438, 1, 360, 2, 97),
  (9, 4006763759880052903, 1, 341, 2, 97),
  (9, 3888771168620864269, 1, 173, 2, 96),
  (9, 3279618325382799261, 1, 37, 2, 95),
  (9, 1797325463172425983, 1, 391, 0, 95),
  (9, 3064034946142303897, 1, 332, 2, 96),
  (9, 4213591061176151262, 1, 143, 5, 97),
  (9, 2483161267078684046, 1, 389, 0, 95),
  (9, 1183623248654538098, 1, 197, 0, 95),
  (9, 3084283818843812189, 1, 159, 17, 97),
  (10, 1214570438955464, 1, 1350, 7, 96),
  (10, 606563698565606815, 1, 1446, 12, 96),
  (10, 683998275116288835, 1, 1687, 3, 95),
  (10, 2893806847821944673, 1, 1430, 2, 95),
  (10, 3627421099488586035, 1, 1814, 2, 95),
  (10, 391704133597416693, 1, 1802, 0, 95),
  (10, 997053261724068044, 1, 1930, 0, 95),
  (10, 1074487838274750064, 1, 1238, 0, 101),
  (10, 3284296410980405902, 1, 1430, 2, 95),
  (10, 4017910662647047264, 1, 1814, 2, 95),
  (10, 385566969199101248, 1, 1802, 0, 95),
  (10, 990916097325752599, 1, 1930, 0, 95),
  (10, 1068350673876434619, 1, 1686, 0, 95),
  (10, 2951815943262561785, 1, 290, 1, 96),
  (10, 3278159246582090457, 1, 1436, 0, 95),
  (10, 4011773498248731819, 1, 1820, 0, 95),
  (10, 585048078257201620, 1, 1930, 0, 95),
  (10, 662482654807883640, 1, 1686, 0, 95),
  (10, 2872291227513539478, 1, 1430, 2, 95),
  (10, 3605905479180180840, 1, 1814, 2, 95),
  (10, 218652056736827047, 1, 1930, 0, 95),
  (10, 296086633287509067, 1, 1686, 0, 95),
  (10, 2505895205993164905, 1, 1430, 2, 95),
  (10, 3239509457659806267, 1, 1814, 2, 95),
  (10, 1981636799324696189, 1, 1350, 7, 96),
  (10, 2586985927451347540, 1, 1931, 0, 95),
  (10, 2664420504002029560, 1, 1714, 1, 96),
  (10, 2532372760005157257, 1, 290, 1, 96),
  (10, 262543058280297551, 1, 1436, 0, 95),
  (10, 996157309946938913, 1, 1820, 0, 95),
  (10, 3812642880261274266, 1, 1802, 0, 95),
  (10, 4417992008387925617, 1, 1930, 0, 95),
  (10, 4495426584938607637, 1, 1686, 0, 95),
  (10, 750536630574378579, 1, 290, 1, 96),
  (10, 2093549139216875628, 1, 1430, 2, 95),
  (10, 2827163390883516990, 1, 1814, 2, 95),
  (10, 3288924903070883896, 1, 1578, 0, 95),
  (10, 3894274031197535247, 1, 1482, 0, 98),
  (10, 3971708607748217267, 1, 1686, 0, 95),
  (10, 3754835811101500985, 1, 70, 0, 98),
  (10, 1569831162026485258, 1, 1430, 2, 95),
  (10, 2303445413693126620, 1, 1814, 2, 95),
  (10, 2853216406653574517, 1, 1802, 0, 95),
  (10, 3458565534780225868, 1, 1930, 0, 95),
  (10, 3536000111330907888, 1, 1686, 0, 95),
  (10, 4060195782112175711, 1, 42, 1, 96),
  (10, 1134122665609175879, 1, 1430, 2, 95),
  (10, 1867736917275817241, 1, 1814, 2, 95),
  (10, 2296524313499484028, 1, 1802, 0, 95),
  (10, 2901873441626135379, 1, 1930, 0, 95),
  (10, 2979308018176817399, 1, 698, 1, 96),
  (10, 577430572455085390, 1, 1430, 2, 95),
  (10, 1311044824121726752, 1, 1814, 2, 95),
  (10, 2587313504307528532, 1, 1578, 0, 95),
  (10, 3192662632434179883, 1, 1446, 12, 96),
  (10, 3270097208984861903, 1, 1686, 0, 95),
  (10, 868219763263129894, 1, 1430, 2, 95),
  (10, 1601834014929771256, 1, 1814, 2, 95),
  (10, 1388387587573373573, 1, 1930, 0, 95),
  (10, 1465822164124055593, 1, 1686, 0, 95),
  (10, 3675630736829711431, 1, 1430, 2, 95),
  (10, 4409244988496352793, 1, 1814, 2, 95),
  (10, 4130593692416719360, 1, 1802, 0, 95),
  (10, 3822857056957892958, 1, 1802, 0, 95),
  (10, 4428206185084544309, 1, 1930, 0, 95),
  (10, 4505640761635226329, 1, 1686, 0, 95),
  (10, 2103763315913494320, 1, 1430, 2, 95),
  (10, 2837377567580135682, 1, 1814, 2, 95),
  (10, 2987896251012210867, 1, 1802, 0, 95),
  (10, 3593245379138862218, 1, 1930, 0, 95),
  (10, 3670679955689544238, 1, 1686, 0, 95),
  (10, 551853740767393884, 1, 290, 1, 96),
  (10, 1268802509967812229, 1, 470, 2, 97),
  (10, 2002416761634453591, 1, 854, 2, 99),
  (10, 1226286395898126389, 1, 1802, 0, 95),
  (10, 1831635524024777740, 1, 1930, 0, 95),
  (10, 1909070100575459760, 1, 1686, 0, 95),
  (10, 4118878673281115598, 1, 1430, 2, 95),
  (10, 240806906520369113, 1, 1814, 2, 95),
  (10, 3405041722850715996, 1, 1802, 0, 95),
  (10, 4010390850977367347, 1, 1930, 0, 95),
  (10, 4087825427528049367, 1, 1686, 0, 95),
  (10, 2464189743263664325, 1, 290, 1, 96),
  (10, 1685947981806317358, 1, 1430, 2, 95),
  (10, 2419562233472958720, 1, 1814, 2, 95),
  (10, 649742016776961943, 1, 1802, 0, 95),
  (10, 1255091144903613294, 1, 1930, 0, 95),
  (10, 1332525721454295314, 1, 1686, 0, 95),
  (10, 1219752170037568775, 1, 290, 1, 96),
  (10, 3542334294159951152, 1, 1430, 2, 95),
  (10, 4275948545826592514, 1, 1814, 2, 95),
  (10, 3461732305126159970, 1, 1930, 0, 95),
  (10, 3539166881676841990, 1, 1686, 0, 95),
  (10, 1137289435955109981, 1, 1430, 2, 95),
  (10, 1870903687621751343, 1, 1814, 2, 95),
  (10, 1958648413062492483, 1, 1802, 0, 95),
  (10, 4232711364028763227, 1, 1930, 0, 95),
  (10, 4310145940579445247, 1, 1686, 0, 95),
  (10, 1908268494857713238, 1, 1431, 2, 95),
  (10, 2641882746524354600, 1, 1814, 2, 95),
  (10, 3837882136750937059, 1, 1802, 0, 95),
  (10, 4443231264877588410, 1, 1930, 0, 95),
  (10, 4520665841428270430, 1, 1686, 0, 95),
  (10, 2162706521089644593, 1, 290, 1, 96),
  (10, 2118788395706538421, 1, 1430, 2, 95),
  (10, 2852402647373179783, 1, 1814, 2, 95),
  (10, 640785739444347337, 1, 1930, 0, 95),
  (10, 718220315995029357, 1, 1686, 0, 95),
  (10, 2928028888700685195, 1, 1430, 2, 95),
  (10, 2145959562457105389, 1, 1930, 0, 95),
  (10, 2223394139007787409, 1, 1686, 0, 95),
  (10, 4433202711713443247, 1, 1430, 2, 95),
  (10, 555130944952696762, 1, 1815, 2, 95),
  (10, 4290538956164999509, 1, 1802, 0, 95),
  (10, 604528391095769373, 1, 1930, 0, 95),
  (10, 681962967646451393, 1, 1686, 0, 95),
  (10, 3625385792018748593, 1, 1814, 2, 95),
  (10, 3768868178646635450, 1, 1802, 0, 95),
  (10, 110092809331143160, 1, 1801, 0, 95),
  (10, 715441937457794511, 1, 1929, 0, 95),
  (10, 3669486888806065711, 1, 1347, 7, 96),
  (10, 4274836016932717062, 1, 1443, 12, 96),
  (10, 1618209348312586707, 1, 1929, 0, 95),
  (10, 1327942624387155138, 1, 1801, 0, 95),
  (10, 1933291752513806489, 1, 1929, 0, 95),
  (10, 1879689451862120528, 1, 1797, 0, 95),
  (10, 2485038579988771879, 1, 1925, 0, 95),
  (10, 313129381676783409, 1, 1350, 2, 97),
  (10, 918478509803434760, 1, 1446, 2, 97),
  (10, 4152874625861183098, 1, 1797, 0, 95),
  (10, 146537735560446602, 1, 1925, 0, 95),
  (10, 817899194655131486, 1, 1573, 0, 95),
  (10, 1021926177314920811, 1, 331, 7, 96),
  (10, 1655815722281205496, 1, 331, 7, 96),
  (10, 1310534441275168363, 1, 334, 5, 97),
  (10, 2594620781682319917, 1, 346, 5, 96),
  (10, 3651205303909598023, 1, 1557, 0, 95),
  (10, 1109761397242408317, 1, 1362, 2, 96),
  (10, 933154091699893266, 1, 1557, 0, 95),
  (10, 2153541411609651016, 1, 1413, 0, 98),
  (10, 2982928662316118930, 1, 1315, 7, 96),
  (10, 3679176670007814802, 1, 1315, 7, 96),
  (10, 246315086613046576, 1, 1349, 0, 98),
  (10, 3161165377213059041, 1, 1318, 2, 97),
  (10, 3118596693827990516, 1, 1380, 2, 97),
  (10, 642124247447169762, 1, 1349, 0, 98),
  (10, 232279171367339900, 1, 326, 2, 97),
  (10, 3495024554741953195, 1, 299, 7, 96),
  (10, 4166856101361215256, 1, 364, 6, 97),
  (10, 1462114721029246513, 1, 1330, 2, 96),
  (10, 1064247110665342927, 1, 597, 0, 99),
  (10, 4421064172342620372, 1, 1797, 0, 95),
  (10, 209257358137374504, 1, 1669, 0, 95),
  (10, 1194918794116596757, 1, 1187, 7, 96),
  (10, 2852931583533881843, 1, 1669, 0, 95),
  (10, 3002465185335732320, 1, 171, 7, 96),
  (10, 986821347143310766, 1, 1202, 2, 96),
  (10, 1455041276855975158, 1, 1187, 7, 96),
  (10, 4380221744346200716, 1, 1221, 0, 98),
  (10, 4446380812959675871, 1, 1413, 0, 95),
  (10, 3970737366243109321, 1, 1413, 0, 95),
  (10, 3323232020085521109, 1, 387, 4, 95),
  (10, 2273988781892518553, 1, 1413, 0, 95),
  (10, 680656107963389055, 1, 425, 1, 96),
  (10, 2573022873962351491, 1, 1301, 0, 95),
  (10, 1246422943643262618, 1, 1441, 1, 96),
  (10, 4285823744902795000, 1, 341, 0, 99),
  (10, 4562352689797488055, 1, 170, 5, 96),
  (10, 2803778771863702472, 1, 1413, 0, 95),
  (10, 3287164421876888922, 1, 901, 0, 95),
  (10, 3582415604337567175, 1, 675, 7, 96),
  (10, 2883576867638279066, 1, 901, 0, 95),
  (10, 2998272006526599142, 1, 789, 0, 95),
  (10, 650099650636535303, 1, 696, 1, 96),
  (10, 4596221573908274571, 1, 675, 7, 96),
  (10, 1958070332124521947, 1, 709, 0, 98),
  (10, 3616615245798052080, 1, 901, 0, 95),
  (10, 4053229389355548016, 1, 901, 0, 95),
  (10, 2092578282430161837, 1, 901, 0, 95),
  (10, 3105657592582656557, 1, 901, 0, 95),
  (10, 152516487828798843, 1, 709, 0, 98),
  (10, 3133063590104212768, 1, 675, 7, 96),
  (10, 576977495961079672, 1, 789, 0, 95),
  (10, 1460487169316785487, 1, 171, 7, 96),
  (10, 3838555110846567747, 1, 901, 0, 95),
  (10, 3139857234043141462, 1, 675, 7, 96),
  (10, 3146842794535529923, 1, 901, 0, 95),
  (10, 282877540730185451, 1, 281, 0, 95),
  (10, 2546391203267509459, 1, 170, 5, 96),
  (10, 1880827108111860880, 1, 170, 5, 96),
  (10, 2580847976483240930, 1, 772, 0, 95),
  (10, 2105204529766674380, 1, 674, 2, 96),
  (10, 1457699183609086168, 1, 674, 2, 96),
  (10, 3992576125594215524, 1, 674, 2, 96),
  (10, 1751082409321617139, 1, 418, 2, 96),
  (10, 3152153207762006437, 1, 773, 0, 95),
  (10, 4137814643741228690, 1, 547, 3, 96),
  (10, 2301947197440353407, 1, 645, 0, 95),
  (10, 2384439220552792102, 1, 389, 0, 95),
  (10, 3699573226591223767, 1, 44, 5, 97),
  (10, 2178438579539868918, 1, 773, 0, 95),
  (10, 439034168327425011, 1, 674, 2, 96),
  (10, 2084639980755621185, 1, 389, 0, 95),
  (10, 1556340300670723792, 1, 773, 0, 95),
  (10, 1734577015567663903, 1, 773, 0, 95),
  (10, 1692008332182595378, 1, 549, 0, 98),
  (10, 4431520600425255327, 1, 645, 0, 95),
  (10, 3169633212262879433, 1, 389, 0, 95),
  (10, 1706475228458817630, 1, 389, 0, 95),
  (10, 4001101919589295921, 1, 201, 0, 95),
  (10, 1501164918644262718, 1, 344, 0, 95),
  (10, 2559308979804860052, 1, 344, 0, 95),
  (10, 3698655339562252202, 1, 170, 5, 96),
  (10, 4102306564406531427, 1, 389, 0, 95),
  (10, 1681012053841011957, 1, 389, 0, 95),
  (10, 2808709946304280642, 2, 0, 0, 0),
  (10, 2980588927860318803, 1, 273, 0, 95),
  (10, 1036067796814534189, 1, 389, 0, 95),
  (10, 1846455315494784373, 1, 389, 0, 95),
  (10, 4529811783450700827, 1, 171, 8, 96),
  (10, 486758801363754313, 1, 426, 5, 96),
  (10, 206734028983560532, 1, 1442, 2, 96),
  (10, 3403586863989579300, 1, 1477, 0, 98),
  (10, 4470471010455639327, 1, 1427, 12, 96),
  (10, 658588636095138271, 1, 1427, 12, 96),
  (10, 3285122207214710535, 1, 1445, 0, 98),
  (10, 55465876717173110, 1, 1430, 2, 97),
  (10, 1718010861254183192, 1, 1460, 2, 97),
  (10, 1845794227058947777, 1, 1445, 0, 98),
  (10, 688322829342808928, 1, 422, 2, 97),
  (10, 3346568379781736239, 1, 410, 5, 96),
  (10, 420444667337814568, 1, 1925, 0, 95),
  (10, 1380703589009502101, 1, 1861, 0, 95),
  (10, 4237473137011237359, 1, 1363, 12, 96),
  (10, 2340915738501429261, 1, 1861, 0, 95),
  (10, 1197185381943485217, 1, 346, 5, 96),
  (10, 1956907007808988969, 1, 1363, 12, 96),
  (10, 1549410154687453262, 1, 1381, 0, 98),
  (10, 181346287217064917, 1, 1861, 0, 95),
  (10, 1170511407927694061, 1, 1733, 0, 95),
  (10, 2156172843906916314, 1, 1235, 12, 96),
  (10, 3814185633324201400, 1, 1733, 0, 95),
  (10, 1489354841180348424, 1, 218, 5, 96),
  (10, 2416295326646294715, 1, 1235, 12, 96),
  (10, 729789775709132426, 1, 1253, 0, 98),
  (10, 4525275037096220335, 1, 1733, 0, 95),
  (10, 3252182964442782701, 1, 1477, 0, 95),
  (10, 1524177264998695400, 1, 1427, 7, 96),
  (10, 1407428816083545703, 1, 1477, 0, 95),
  (10, 3937852226829504956, 1, 1477, 0, 95),
  (10, 3869012224937501487, 1, 345, 1, 96),
  (10, 3093337808455121831, 1, 1489, 1, 96),
  (10, 2486768989815969291, 1, 1445, 0, 98),
  (10, 721931715209218944, 1, 1477, 0, 95),
  (10, 556015799496751559, 1, 357, 0, 98),
  (10, 782743936528920070, 1, 1477, 0, 95),
  (10, 1266129586542106520, 1, 965, 0, 95),
  (10, 1561380769002784773, 1, 723, 12, 96),
  (10, 862542032303496664, 1, 965, 0, 95),
  (10, 3399591066013202212, 1, 728, 1, 96),
  (10, 2575186738573492169, 1, 723, 12, 96),
  (10, 4548721515217127392, 1, 741, 0, 98),
  (10, 49217269491411470, 1, 965, 0, 95),
  (10, 73004335425483454, 1, 965, 0, 95),
  (10, 2032194554020765614, 1, 965, 0, 95),
  (10, 71543447095379435, 1, 965, 0, 95),
  (10, 2607198832285660379, 1, 965, 0, 95),
  (10, 2630985898219732363, 1, 965, 0, 95),
  (10, 2743167670921404288, 1, 741, 0, 98),
  (10, 1112028754769430366, 1, 723, 12, 96),
  (10, 745274784232299645, 1, 218, 5, 96),
  (10, 1817520275511785345, 1, 965, 0, 95),
  (10, 1118822398708359060, 1, 723, 12, 96),
  (10, 1125807959200747521, 1, 965, 0, 95),
  (10, 3310580563678222274, 1, 449, 0, 95),
  (10, 2486176236238512231, 1, 707, 12, 96),
  (10, 3791054011179824820, 1, 964, 0, 95),
  (10, 2063048311735737519, 1, 723, 12, 96),
  (10, 1946299862820587822, 1, 837, 0, 95),
  (10, 3632208855192163950, 1, 723, 12, 96),
  (10, 1260802761946261063, 1, 901, 0, 95),
  (10, 611875382162525573, 1, 485, 0, 98),
  (10, 3757502335888657788, 1, 964, 0, 95),
  (10, 131477753440492194, 1, 599, 3, 98),
  (10, 2500579946629796215, 1, 901, 0, 95),
  (10, 3994419744044509430, 1, 837, 0, 95),
  (10, 7499463554341494, 1, 343, 3, 98),
  (10, 3785128334511708348, 1, 340, 2, 97),
  (10, 4524668262846466182, 1, 964, 0, 95),
  (10, 2769751792420813593, 1, 721, 12, 96),
  (10, 489185663218565203, 1, 915, 7, 96),
  (10, 3057553692505796569, 1, 901, 0, 95),
  (10, 3865896389046183025, 1, 837, 0, 95),
  (10, 1163264553629308597, 1, 485, 0, 98),
  (10, 457673971816138842, 2, 0, 0, 0),
  (10, 1697451156499673994, 1, 404, 2, 98),
  (10, 2896925172311220278, 1, 965, 0, 95),
  (10, 1329813826350692935, 1, 723, 12, 96),
  (10, 2354970636017914031, 1, 485, 0, 95),
  (10, 748902971488793812, 1, 965, 0, 95),
  (10, 945583856177715442, 1, 965, 0, 95),
  (10, 2608128840714725524, 1, 725, 0, 98),
  (10, 2847024987269531301, 1, 933, 0, 95),
  (10, 3983455787915664163, 1, 741, 0, 95),
  (10, 3465304718034034501, 1, 485, 0, 95),
  (10, 2002146734229972698, 1, 485, 0, 95),
  (10, 1368275507389750432, 1, 247, 4, 98),
  (10, 2514308126343402151, 1, 293, 0, 95),
  (10, 3982970952797191251, 1, 389, 0, 95),
  (10, 211913097501931136, 1, 353, 0, 95),
  (10, 883022734182072433, 1, 485, 0, 95),
  (10, 2840392470828557713, 1, 485, 0, 95),
  (10, 4534775625938067825, 1, 577, 0, 98),
  (10, 2837939898110692443, 1, 643, 4, 95),
  (10, 3515329631744201149, 1, 338, 2, 96),
  (10, 4610947759554707184, 1, 137, 0, 95),
  (10, 2961896728112343937, 1, 737, 0, 98),
  (10, 4343926416042194359, 1, 723, 4, 98),
  (10, 1494294796409418747, 1, 363, 12, 96),
  (10, 717748333898670697, 1, 353, 0, 95),
  (10, 1646568858872842343, 1, 1685, 0, 95),
  (10, 772180276838631108, 1, 1685, 0, 95),
  (10, 2527965053544124351, 1, 1683, 0, 95),
  (10, 4376220263564529774, 1, 67, 0, 98),
  (10, 2249316410093768821, 1, 1683, 0, 95),
  (10, 3674270014659050505, 1, 1683, 0, 95),
  (10, 3358556889392004981, 1, 41, 1, 96),
  (10, 1056183487470291506, 1, 693, 1, 96),
  (10, 502520840198943362, 1, 37, 1, 96),
  (10, 1651563304116793208, 1, 679, 6, 101),
  (10, 2464589340943766239, 1, 102, 6, 97),
  (10, 154200499737965649, 1, 685, 1, 96),
  (10, 4462499445696173797, 1, 1675, 0, 95),
  (10, 1767920199876281876, 1, 265, 0, 95),
  (10, 3660106930296263621, 1, 1675, 0, 95),
  (10, 526473776747759953, 1, 289, 1, 96),
  (10, 4170122208129585261, 1, 1227, 0, 101),
  (10, 625320336168257441, 1, 1689, 1, 96),
  (10, 4460462782574796291, 1, 273, 1, 96),
  (10, 4051657551354716496, 1, 1195, 0, 101),
  (10, 1935827779194267817, 1, 35, 0, 98),
  (10, 822001220857179071, 1, 1683, 3, 98),
  (10, 1117650873615980137, 1, 306, 2, 97),
  (10, 2484546205394189153, 1, 1210, 2, 97),
  (10, 2612329571198953738, 1, 1195, 0, 101),
  (10, 1808320050803114978, 1, 35, 0, 98),
  (10, 2603489615282065815, 1, 669, 1, 96),
  (10, 2689973168374980711, 1, 21, 1, 96),
  (10, 1134752996911913191, 1, 190, 9, 97),
  (10, 2796973858204010096, 1, 54, 6, 97),
  (10, 878318531717884615, 1, 1689, 1, 96),
  (10, 3863226655652796907, 1, 284, 1, 96),
  (10, 673905601499285935, 1, 1195, 0, 101),
  (10, 3221378334971443174, 1, 273, 1, 96),
  (10, 2147238933149508062, 1, 1611, 0, 95),
  (10, 3107451082641435222, 1, 1611, 0, 95),
  (10, 4326899392717730829, 1, 605, 1, 96),
  (10, 2839223118670250885, 1, 1611, 0, 95),
  (10, 2723442351948994930, 1, 1625, 1, 96),
  (10, 2315945498827459223, 1, 1131, 0, 101),
  (10, 947881631357070878, 1, 1611, 0, 95),
  (10, 3064705249711516313, 1, 1233, 12, 96),
  (10, 1459932940045730999, 1, 1234, 2, 97),
  (10, 2601333143775033398, 1, 213, 10, 96),
  (10, 2064719345240538275, 1, 1240, 2, 96),
  (10, 4324366494180797525, 1, 1233, 12, 96),
  (10, 3979089702785501794, 1, 1611, 0, 95),
  (10, 3162888945745201856, 1, 1233, 12, 96),
  (10, 3241101961845489784, 1, 1355, 0, 95),
  (10, 1729512107403550488, 1, 1425, 7, 96),
  (10, 3926771224232212039, 1, 1355, 0, 95),
  (10, 3482206368706658276, 1, 349, 1, 96),
  (10, 4564203432708894456, 1, 1355, 0, 95),
  (10, 3082256805857828914, 1, 1369, 1, 96),
  (10, 2475687987218676374, 1, 363, 0, 99),
  (10, 710850712611926027, 1, 1355, 0, 95),
  (10, 633450376047433579, 1, 363, 0, 99),
  (10, 771662933931627153, 1, 1355, 0, 95),
  (10, 1255048583944813603, 1, 843, 0, 95),
  (10, 851461029706203747, 1, 843, 0, 95),
  (10, 966156168594523823, 1, 843, 0, 95),
  (10, 3229669831131847831, 1, 606, 5, 97),
  (10, 2564105735976199252, 1, 857, 1, 96),
  (10, 4537640512619834475, 1, 619, 0, 101),
  (10, 38136266894118553, 1, 843, 0, 95),
  (10, 61923332828190537, 1, 843, 0, 95),
  (10, 3924977515770774827, 1, 721, 12, 96),
  (10, 2768284498578172235, 1, 721, 12, 96),
  (10, 2596117829688367462, 1, 843, 0, 95),
  (10, 2619904895622439446, 1, 843, 0, 95),
  (10, 2732086668324111371, 1, 619, 0, 101),
  (10, 1100947752172137449, 1, 857, 1, 96),
  (10, 3156547676456392200, 1, 843, 0, 95),
  (10, 4040057349812098015, 1, 349, 1, 96),
  (10, 1806439272914492428, 1, 843, 0, 95),
  (10, 1114726956603454604, 1, 843, 0, 95),
  (10, 965661245407518822, 1, 835, 0, 95),
  (10, 3229174907944842830, 1, 349, 1, 96),
  (10, 2563610812789194251, 1, 349, 1, 96),
  (10, 3868488587730506840, 1, 842, 0, 95),
  (10, 2356898733288567544, 1, 720, 2, 96),
  (10, 3709643431742845970, 1, 841, 1, 96),
  (10, 1338237338496943083, 1, 779, 0, 95),
  (10, 689309958713207593, 1, 355, 0, 98),
  (10, 2578014523180478235, 1, 843, 0, 95),
  (10, 1144637684838826867, 1, 715, 0, 95),
  (10, 3340103093206051206, 1, 459, 0, 95),
  (10, 4602102839397148202, 1, 842, 0, 95),
  (10, 566620239769247223, 1, 841, 1, 96),
  (10, 1895211084372943437, 1, 656, 2, 96),
  (10, 4023524310341867789, 1, 524, 0, 95),
  (10, 3840149524299488142, 1, 387, 0, 95),
  (10, 2372291360246317097, 1, 321, 4, 95),
  (10, 1006066833565454149, 1, 656, 2, 96),
  (10, 3165714618859566167, 1, 779, 0, 95),
  (10, 463082783442691739, 1, 419, 0, 98),
  (10, 4415613253015720112, 2, 0, 0, 0),
  (10, 281371356284175920, 1, 35, 0, 98),
  (10, 348125105921219841, 1, 145, 1, 96),
  (10, 4556223570109997832, 1, 163, 0, 98),
  (10, 2322746353108254069, 1, 156, 1, 96),
  (10, 3630717034596240713, 1, 163, 0, 98),
  (10, 899515794890898666, 1, 35, 0, 98),
  (10, 498887086755941087, 1, 21, 1, 96),
  (10, 2877095888181585171, 1, 21, 1, 96),
  (10, 2211531793025936592, 1, 21, 1, 96),
  (10, 4185066569669571815, 1, 21, 1, 96),
  (10, 3194703128600499432, 1, 156, 1, 96),
  (10, 4008493241886316911, 1, 163, 0, 98),
  (10, 3557020203459878451, 1, 54, 6, 97),
  (10, 2974359748861902298, 1, 843, 0, 95),
  (10, 1407248402901374955, 1, 857, 1, 96),
  (10, 2659255953159832557, 1, 145, 1, 96),
  (10, 2895951076229656562, 1, 145, 1, 96),
  (10, 3320355552997089640, 1, 145, 1, 96),
  (10, 1654788865831297173, 1, 427, 0, 95),
  (10, 3729694252621887179, 1, 21, 1, 96),
  (10, 1924140408326164075, 1, 81, 1, 96),
  (10, 826337548039475832, 1, 843, 0, 95),
  (10, 4174029974186653769, 1, 144, 1, 96),
  (10, 1023018432728397462, 1, 843, 0, 95),
  (10, 831218065227837615, 1, 52, 6, 97),
  (10, 2685563417265407544, 1, 347, 0, 99),
  (10, 2273845926746043569, 1, 38, 6, 97),
  (10, 3576793847264654385, 1, 147, 0, 98),
  (10, 2924459563820213321, 1, 811, 0, 95),
  (10, 3283274017729047305, 1, 683, 0, 95),
  (10, 2765122947847417643, 1, 427, 0, 95),
  (10, 1301964964043355840, 1, 427, 0, 95),
  (10, 714528770161943855, 1, 165, 0, 95),
  (10, 1860561389115595574, 1, 319, 0, 101),
  (10, 3329224215569384674, 1, 415, 0, 101),
  (10, 1370749449564462968, 1, 129, 1, 96),
  (10, 4519277484187789012, 1, 83, 0, 98),
  (10, 3760149472472080414, 1, 18, 0, 97),
  (10, 4169852378701512406, 1, 169, 0, 95),
  (10, 4207873632605976379, 1, 65, 0, 95),
  (10, 445801897518839988, 1, 343, 6, 101),
  (10, 1721212808960176711, 1, 21, 1, 96),
  (10, 1887044985584799504, 1, 178, 2, 97),
  (10, 645598562456277581, 1, 145, 1, 96),
  (10, 3982351441361314535, 1, 147, 0, 98),
  (10, 1257757566375398162, 1, 675, 0, 95),
  (10, 3448149074237266539, 1, 427, 3, 98),
  (10, 1647202122305595849, 1, 163, 0, 95),
  (10, 178357476279447689, 1, 73, 1, 96),
  (10, 2368748984141316066, 1, 73, 1, 96),
  (10, 1428586371759463163, 1, 145, 1, 96),
  (10, 3674772002293532620, 1, 839, 0, 95),
  (10, 1760970889019707020, 1, 131, 0, 95),
  (10, 2138555315260026955, 1, 423, 0, 95),
  (10, 2948942833940277139, 1, 427, 3, 98),
  (10, 1286743383923950993, 1, 73, 1, 96),
  (10, 2097130902604201177, 1, 73, 1, 96),
  (10, 326079408840196192, 1, 931, 0, 95),
  (10, 2856465134163262994, 1, 867, 0, 95),
  (10, 2224469555255042080, 1, 739, 0, 95),
  (10, 1819114688964705740, 1, 427, 3, 98),
  (10, 409276362714983616, 1, 298, 2, 97),
  (10, 4402021823713790477, 1, 156, 1, 96),
  (10, 552275336897020656, 1, 145, 1, 96),
  (10, 1506967594715686522, 1, 357, 0, 99),
  (10, 1961629339343528520, 1, 42, 6, 97),
  (10, 2888997282645536944, 1, 343, 0, 99),
  (10, 1143452433765240840, 1, 137, 1, 96),
  (10, 3873435334702850301, 1, 429, 1, 96),
  (10, 925317355040159369, 1, 73, 1, 96),
  (10, 2228640588777680442, 1, 165, 0, 95),
  (10, 4094487649615606739, 1, 1430, 2, 95),
  (10, 216415882854860254, 1, 1814, 2, 95),
  (10, 4393735384213218148, 1, 1429, 2, 95),
  (10, 515663617452471663, 1, 1813, 2, 95),
  (10, 3519346802179006913, 1, 1429, 2, 95),
  (10, 4252961053845648275, 1, 1813, 2, 95),
  (10, 2575609704296787617, 1, 1427, 2, 95),
  (10, 3309223955963428979, 1, 1811, 2, 95),
  (10, 384796917006756779, 1, 1427, 2, 95),
  (10, 1118411168673398141, 1, 1811, 2, 95),
  (10, 1809750521572038463, 1, 1427, 2, 95),
  (10, 2543364773238679825, 1, 1811, 2, 95),
  (10, 560008014225399828, 1, 437, 5, 96),
  (10, 1293622265892041190, 1, 821, 5, 96),
  (10, 4398729829457169013, 1, 1430, 0, 95),
  (10, 520658062696422528, 1, 1814, 0, 95),
  (10, 2901367025078341454, 1, 1422, 0, 95),
  (10, 3634981276744982816, 1, 1806, 0, 95),
  (10, 503190173642808020, 1, 1419, 2, 95),
  (10, 1236804425309449382, 1, 1803, 2, 95),
  (10, 1795587437209251579, 1, 1419, 2, 95),
  (10, 2529201688875892941, 1, 1803, 2, 95),
  (10, 2305602715042573219, 1, 459, 2, 97),
  (10, 3039216966709214581, 1, 843, 2, 99),
  (10, 2233453267538788822, 1, 643, 2, 95),
  (10, 4172290505575520037, 1, 1433, 2, 96),
  (10, 294218738814773552, 1, 1817, 2, 96),
  (10, 2187138058267704454, 1, 427, 2, 97),
  (10, 2920752309934345816, 1, 811, 2, 99),
  (10, 3569167746197554876, 1, 1427, 2, 97),
  (10, 4302781997864196238, 1, 1811, 2, 98),
  (10, 620026712307177111, 1, 1458, 2, 97),
  (10, 1353640963973818473, 1, 1842, 2, 98),
  (10, 4202024698823190694, 1, 427, 2, 97),
  (10, 323952932062444209, 1, 811, 2, 99),
  (10, 738970122195053773, 1, 413, 5, 96),
  (10, 1472584373861695135, 1, 797, 5, 96),
  (10, 3881919522252288996, 1, 430, 0, 97),
  (10, 3847755491542511, 1, 814, 0, 99),
  (10, 3625485057058260420, 1, 1433, 2, 96),
  (10, 4359099308724901782, 1, 1817, 2, 96),
  (10, 3421072126839661740, 1, 427, 2, 97),
  (10, 4154686378506303102, 1, 811, 2, 99),
  (10, 3139488988064231278, 1, 1355, 2, 95),
  (10, 1242931589554423180, 1, 1355, 2, 95),
  (10, 2462379899630718787, 1, 1358, 0, 95),
  (10, 974703625583238843, 1, 1355, 2, 95),
  (10, 858922858861982888, 1, 1369, 2, 96),
  (10, 451426005740447181, 1, 363, 2, 97),
  (10, 3695048156697446683, 1, 1355, 2, 95),
  (10, 1058188694959910233, 1, 1227, 2, 95),
  (10, 2716201484377195319, 1, 1227, 2, 95),
  (10, 2865735086179045796, 1, 1230, 0, 95),
  (10, 850091247986624242, 1, 1227, 2, 95),
  (10, 1318311177699288634, 1, 1241, 2, 96),
  (10, 4243491645189514192, 1, 235, 2, 97),
  (10, 3427290888149214254, 1, 1227, 2, 95),
  (10, 540545616369657076, 1, 1425, 7, 96),
  (10, 423812357573077598, 1, 1474, 0, 95),
  (10, 2954235768319036851, 1, 1474, 0, 95),
  (10, 40853891803815082, 1, 468, 1, 96),
  (10, 3591667976795719268, 1, 1354, 0, 95),
  (10, 2109721349944653726, 1, 1488, 1, 96),
  (10, 1485695776535393986, 1, 362, 0, 99),
  (10, 3745144368556206147, 1, 1474, 0, 95),
  (10, 2843258948753089417, 1, 235, 2, 97),
  (10, 2102542327460232748, 1, 1227, 2, 95),
  (10, 2881179159934097451, 1, 715, 2, 95),
  (10, 2182340423234809342, 1, 715, 2, 95),
  (10, 2297035562123129418, 1, 715, 2, 95),
  (10, 4560549224660453426, 1, 718, 0, 95),
  (10, 3894985129504804847, 1, 729, 2, 96),
  (10, 1256833887721052223, 1, 754, 2, 97),
  (10, 1369015660422724148, 1, 715, 2, 95),
  (10, 3352456725678052810, 1, 962, 0, 95),
  (10, 3351992944952078292, 1, 715, 2, 95),
  (10, 1391341838026692113, 1, 715, 2, 95),
  (10, 1679077601927426587, 1, 962, 0, 95),
  (10, 3950784289151045041, 1, 715, 2, 95),
  (10, 4062966061852716966, 1, 235, 2, 97),
  (10, 2431827145700743044, 1, 729, 2, 96),
  (10, 4487427069984997795, 1, 715, 2, 95),
  (10, 759250724913315763, 1, 718, 0, 95),
  (10, 3137318666443098023, 1, 715, 2, 95),
  (10, 2438620789639671738, 1, 715, 2, 95),
  (10, 3175469818113174660, 1, 721, 2, 96),
  (10, 827297462223110821, 1, 221, 5, 96),
  (10, 161733367067462242, 1, 221, 5, 96),
  (10, 4233543012076925680, 1, 729, 2, 96),
  (10, 1307765986021113961, 1, 729, 2, 96),
  (10, 2943189004632666382, 1, 729, 2, 96),
  (10, 2550501361754513045, 1, 459, 2, 95),
  (10, 2418720902696830052, 1, 728, 2, 96),
  (10, 176137077458746226, 1, 665, 2, 96),
  (10, 1784344565309997417, 1, 706, 0, 95),
  (10, 100839134261610264, 1, 350, 5, 97),
  (10, 4155642890458894309, 1, 1361, 12, 96),
  (10, 754983536015601538, 1, 1858, 0, 95),
  (10, 1102534196633655493, 1, 341, 10, 96),
  (10, 486755572044417201, 1, 1610, 0, 95),
  (10, 370974805323161246, 1, 1361, 12, 96),
  (10, 3306086421730427433, 1, 1378, 0, 98),
  (10, 165214682506376615, 1, 1803, 2, 95),
  (10, 2140041239196228012, 1, 1675, 2, 95),
  (10, 3798054028613513098, 1, 1675, 2, 95),
  (10, 3947587630415363575, 1, 1678, 0, 95),
  (10, 1931943792222942021, 1, 1675, 2, 95),
  (10, 2400163721935606413, 1, 1689, 2, 96),
  (10, 713658170998444124, 1, 683, 2, 99),
  (10, 2965841154739023427, 1, 1730, 0, 95),
  (10, 1508045660288007098, 1, 1419, 2, 95),
  (10, 1391297211372857401, 1, 1419, 2, 95),
  (10, 3921720622118816654, 1, 1419, 2, 95),
  (10, 3477155766593262891, 1, 1422, 0, 95),
  (10, 4559152830595499071, 1, 1419, 2, 95),
  (10, 3077206203744433529, 1, 1433, 2, 96),
  (10, 2470637385105280989, 1, 427, 2, 99),
  (10, 2409214372914205167, 1, 1474, 0, 95),
  (10, 3576873200419730779, 1, 427, 2, 99),
  (10, 766612331818231768, 1, 1419, 2, 95),
  (10, 1545249164292096471, 1, 907, 2, 95),
  (10, 846410427592808362, 1, 907, 2, 95),
  (10, 961105566481128438, 1, 907, 2, 95),
  (10, 3224619229018452446, 1, 910, 0, 95),
  (10, 2559055133862803867, 1, 921, 2, 96),
  (10, 4532589910506439090, 1, 946, 2, 98),
  (10, 4281466029745475777, 1, 962, 0, 95),
  (10, 56872730714795152, 1, 907, 2, 95),
  (10, 2016062949310077312, 1, 907, 2, 95),
  (10, 55411842384691133, 1, 907, 2, 95),
  (10, 2591067227574972077, 1, 907, 2, 95),
  (10, 2689894325003389507, 1, 962, 0, 95),
  (10, 2727036066210715986, 1, 427, 2, 99),
  (10, 1095897150058742064, 1, 921, 2, 96),
  (10, 3151497074342996815, 1, 907, 2, 95),
  (10, 4035006747698702630, 1, 910, 0, 95),
  (10, 1801388670801097043, 1, 907, 2, 95),
  (10, 1102690793997670758, 1, 907, 2, 95),
  (10, 3909084069779816022, 1, 913, 2, 96),
  (10, 1560911713889752183, 1, 413, 5, 96),
  (10, 895347618734103604, 1, 413, 5, 96),
  (10, 472219694231328892, 1, 920, 2, 96),
  (10, 355471245316179195, 1, 793, 2, 96),
  (10, 2041380237687755323, 1, 905, 2, 96),
  (10, 1373388406857526961, 1, 770, 0, 95),
  (10, 3632732783085504793, 1, 401, 2, 96),
  (10, 3152335154363471414, 1, 920, 2, 96),
  (10, 3978135069906266829, 1, 834, 0, 95),
  (10, 2403591126540100803, 1, 793, 2, 96),
  (10, 3028356864477320714, 1, 414, 5, 100),
  (10, 2126995398470313240, 1, 280, 1, 96),
  (10, 445308923249763604, 1, 728, 2, 96),
  (10, 2776428812474903061, 1, 713, 2, 96),
  (10, 3510043064141544423, 1, 921, 2, 96),
  (10, 4071467981787432243, 1, 540, 1, 96),
  (10, 733110823334746580, 1, 665, 2, 96),
  (10, 1493223395130018757, 1, 857, 2, 96),
  (10, 936596613305200497, 1, 729, 2, 96),
  (10, 1217276565394384837, 1, 459, 2, 95),
  (10, 1050964303741738473, 1, 770, 0, 95),
  (10, 1256604224336577367, 1, 337, 2, 96),
  (10, 3696905418182345763, 1, 770, 0, 95),
  (10, 2397367399758199815, 1, 337, 2, 96),
  (10, 2046257575836926865, 2, 0, 0, 0),
  (10, 3890891667090394556, 1, 280, 1, 96),
  (10, 572482303140170289, 1, 723, 2, 97),
  (10, 1306096554806811651, 1, 915, 2, 98),
  (10, 3617056975607030793, 1, 729, 2, 96),
  (10, 4350671227273672155, 1, 921, 2, 96),
  (10, 2448310306725182801, 1, 363, 2, 95),
  (10, 1112380311083181821, 1, 459, 2, 95),
  (10, 3232827005434053300, 1, 737, 2, 97),
  (10, 3966441257100694662, 1, 929, 2, 98),
  (10, 283685971543675535, 1, 738, 2, 97),
  (10, 1017300223210316897, 1, 930, 2, 98),
  (10, 522582118098481312, 1, 713, 2, 96),
  (10, 1773380609181152150, 1, 674, 0, 95),
  (10, 3558644388741303271, 1, 617, 2, 96),
  (10, 2095486404937241468, 1, 363, 2, 95),
  (10, 3561716017980470994, 1, 127, 15, 97),
  (10, 34634064559659670, 1, 802, 0, 95),
  (10, 2740865462980931953, 1, 841, 2, 96),
  (10, 2222714393099302291, 1, 713, 2, 96),
  (10, 759556409295240488, 1, 459, 2, 95),
  (10, 4295330269647112356, 1, 223, 15, 99),
  (10, 829676870173376228, 1, 329, 2, 95),
  (10, 1564725444960523966, 1, 329, 2, 95),
  (10, 2405353608092651698, 1, 367, 5, 95),
  (10, 3138967859759293060, 1, 463, 5, 95),
  (10, 2655610470224495826, 1, 215, 5, 97),
  (10, 3389224721891137188, 1, 407, 5, 100),
  (10, 2051279007269283790, 1, 363, 2, 97),
  (10, 4241670515131152167, 1, 363, 2, 97),
  (10, 4494389370124122988, 1, 46, 5, 97),
  (10, 715349011627282810, 1, 459, 2, 98),
  (10, 2905740519489151187, 1, 459, 2, 98),
  (10, 616317603363376503, 1, 142, 5, 100),
  (10, 1272894556571800611, 1, 725, 2, 96),
  (10, 2006508808238441973, 1, 917, 2, 96),
  (10, 2932076756153912583, 1, 365, 2, 96),
  (10, 3742464274834162767, 1, 363, 2, 97),
  (10, 1596146760511911603, 1, 461, 2, 96),
  (10, 2406534279192161787, 1, 459, 2, 98),
  (10, 3720995615678309219, 1, 963, 2, 95),
  (10, 631228194232171993, 1, 962, 0, 95),
  (10, 421036013150363953, 1, 826, 2, 98),
  (10, 2502707569665452593, 1, 866, 0, 95),
  (10, 376332564423417413, 1, 363, 2, 97),
  (10, 3256463610533510755, 1, 354, 0, 95),
  (10, 3990077862200152117, 1, 450, 0, 95),
  (10, 3716776167421342360, 1, 744, 2, 97),
  (10, 4450390419087983722, 1, 936, 2, 98),
  (10, 487119836923804935, 1, 725, 2, 97),
  (10, 1220734088590446297, 1, 917, 2, 100),
  (10, 55270757169348082, 1, 365, 2, 96),
  (10, 3331026779954734949, 1, 461, 2, 96),
  (10, 464141818168819734, 1, 101, 2, 95),
  (10, 1197756069835461096, 1, 197, 2, 95),
  (10, 1341476566976947326, 1, 156, 1, 96),
  (10, 3344862521716087275, 1, 177, 2, 97),
  (10, 4487530959818315180, 1, 839, 0, 95),
  (10, 1425719085987213843, 1, 144, 1, 96),
  (10, 1397763538372177954, 1, 837, 0, 95),
  (10, 3302423325685857991, 1, 716, 2, 96),
  (10, 1221123032581536946, 1, 684, 2, 96),
  (10, 2601555127261298451, 1, 303, 5, 97),
  (10, 2491626567068159676, 1, 805, 0, 95),
  (10, 365251561826124496, 1, 421, 0, 95),
  (10, 3333898187084192775, 1, 319, 17, 97),
  (10, 2302975576817854725, 1, 908, 2, 96),
  (10, 1670979997909633811, 1, 718, 1, 96),
  (10, 1265625131619297471, 1, 399, 5, 100),
  (10, 4067512438750834137, 1, 415, 17, 100),
  (10, 1784745800419666241, 1, 27, 6, 97),
  (11, 782445379106375835, 1, 2886, 12, 96),
  (11, 2652066991910869597, 1, 836, 2, 96),
  (11, 2133815597992463103, 1, 974, 4, 98),
  (11, 1615148209172202644, 1, 3850, 0, 95),
  (11, 3973846416919741924, 1, 836, 2, 96),
  (11, 2929688908348449776, 1, 974, 3, 98),
  (11, 2586428927385480666, 1, 3850, 0, 95),
  (11, 2683943254393851013, 1, 582, 3, 96),
  (11, 4122512666779083260, 1, 954, 5, 96),
  (11, 3224552095177854352, 1, 3850, 0, 95),
  (11, 4558007712008174783, 1, 3850, 0, 95),
  (11, 343902404333745871, 1, 2886, 12, 96),
  (11, 309104307873097773, 1, 836, 2, 96),
  (11, 4402538932382079126, 1, 818, 0, 95),
  (11, 1936158870431870763, 1, 3850, 0, 95),
  (11, 3631221041309534211, 1, 836, 2, 96),
  (11, 458104435267378611, 1, 954, 5, 96),
  (11, 3898811236364156361, 1, 3370, 0, 95),
  (11, 1297825072919646197, 1, 87, 7, 96),
  (11, 1185131273097899853, 1, 974, 4, 98),
  (11, 1578603438909624937, 1, 3850, 0, 95),
  (11, 4006891509618769117, 1, 340, 5, 96),
  (11, 3800874484237765848, 1, 956, 5, 96),
  (11, 2881401512654916228, 1, 3850, 0, 95),
  (11, 1090889126308022713, 1, 836, 2, 96),
  (11, 46731617736730565, 1, 886, 8, 96),
  (11, 3082685190642357155, 1, 3370, 0, 95),
  (11, 212693294881598760, 1, 836, 2, 96),
  (11, 99999495059852416, 1, 974, 4, 98),
  (11, 3274534799398586352, 1, 3850, 0, 95),
  (11, 1258967202549645734, 1, 3850, 0, 95),
  (11, 95825533949447344, 1, 836, 2, 96),
  (11, 3663354043805543043, 1, 886, 8, 96),
  (11, 2148519454900850199, 1, 3850, 0, 95),
  (11, 802411275916804580, 1, 582, 3, 96),
  (11, 2240980688302036827, 1, 998, 2, 97),
  (11, 339068864536884448, 1, 3850, 0, 95),
  (11, 2717719982182056536, 1, 836, 2, 96),
  (11, 2511702956801053267, 1, 956, 5, 96),
  (11, 3424683544605053048, 1, 3850, 0, 95),
  (11, 865596213645936872, 1, 836, 2, 96),
  (11, 2304165626031169119, 1, 954, 5, 96),
  (11, 2604652336328635203, 1, 3850, 0, 95),
  (11, 4584385955318611784, 1, 836, 2, 96),
  (11, 4378368929937608515, 1, 956, 5, 96),
  (11, 130155024433976354, 1, 3850, 0, 95),
  (11, 4445120132125912512, 1, 3850, 0, 95),
  (11, 2302222262711317063, 1, 340, 5, 96),
  (11, 1510787449600172511, 1, 3850, 0, 95),
  (11, 1100741199444987454, 1, 836, 2, 96),
  (11, 582489805526580960, 1, 974, 4, 98),
  (11, 1584218177714563566, 1, 396, 2, 97),
  (11, 4215733511046772661, 1, 3850, 0, 95),
  (11, 2024829333581991569, 1, 3850, 0, 95),
  (11, 3834089764160291883, 1, 3850, 0, 95),
  (11, 2052763231279259100, 1, 3849, 0, 95),
  (11, 1184789808881689295, 1, 836, 2, 96),
  (11, 140632300310397147, 1, 885, 8, 96),
  (11, 357851662407487351, 1, 836, 2, 96),
  (11, 1472619710484791672, 1, 2883, 12, 96),
  (11, 241466599804036964, 1, 579, 3, 96),
  (11, 2352010965876870509, 1, 3849, 0, 95),
  (11, 1477622383842659274, 1, 3849, 0, 95),
  (11, 3742041650856278254, 1, 394, 2, 97),
  (11, 3536024625475274985, 1, 963, 4, 98),
  (11, 3233407160548152517, 1, 3845, 0, 95),
  (11, 3765257360372740650, 1, 135, 3, 98),
  (11, 533885285960439978, 1, 2886, 2, 97),
  (11, 4143417524529242226, 1, 390, 2, 97),
  (11, 2954758517097796987, 1, 3845, 0, 95),
  (11, 2333298527224562748, 1, 834, 2, 96),
  (11, 2220604727402816404, 1, 967, 4, 98),
  (11, 4379712121663078671, 1, 3365, 0, 95),
  (11, 2747593986200215857, 1, 338, 5, 96),
  (11, 2634900186378469513, 1, 758, 7, 97),
  (11, 1761625594474319672, 1, 843, 10, 96),
  (11, 4503243955434542085, 1, 75, 7, 96),
  (11, 3129969614316440036, 1, 843, 10, 96),
  (11, 3305192107810434117, 1, 330, 5, 96),
  (11, 2357005411120821374, 1, 846, 5, 97),
  (11, 1853626437751977115, 1, 396, 0, 97),
  (11, 859642606741993815, 1, 858, 5, 96),
  (11, 991125120059869959, 1, 792, 0, 95),
  (11, 556255534272814116, 1, 3349, 0, 95),
  (11, 1156957296684492752, 1, 531, 3, 95),
  (11, 3073151773733848228, 1, 2898, 2, 96),
  (11, 2404365964139007860, 1, 786, 2, 95),
  (11, 4365549037300291787, 1, 3349, 0, 95),
  (11, 4527196891983358676, 1, 834, 2, 96),
  (11, 263878296706225580, 1, 2949, 0, 98),
  (11, 1036577320021520336, 1, 834, 2, 96),
  (11, 518325926103113842, 1, 967, 4, 98),
  (11, 1330762443172285607, 1, 2851, 12, 96),
  (11, 3849499879383007167, 1, 547, 3, 96),
  (11, 2130566087239172398, 1, 2851, 12, 96),
  (11, 4478832420138086076, 1, 802, 2, 96),
  (11, 145413639931356815, 1, 2885, 0, 98),
  (11, 1324864876002478693, 1, 326, 2, 97),
  (11, 1527443327861207237, 1, 2854, 2, 97),
  (11, 506687970424191013, 1, 612, 2, 97),
  (11, 3189988312398217319, 1, 2916, 2, 97),
  (11, 1949315831942396967, 1, 612, 2, 97),
  (11, 3317771678202981904, 1, 2885, 0, 98),
  (11, 1197357147611325854, 1, 71, 3, 98),
  (11, 2160300280486843055, 1, 838, 2, 97),
  (11, 2315267580075917041, 1, 326, 2, 97),
  (11, 3308931722286093981, 1, 811, 10, 96),
  (11, 2079010265183191587, 1, 298, 5, 96),
  (11, 1840195103915941357, 1, 876, 6, 97),
  (11, 2186010955012220972, 1, 332, 0, 97),
  (11, 1583760638721912781, 1, 2866, 2, 96),
  (11, 3252263752461007783, 1, 568, 1, 96),
  (11, 1379347708503314101, 1, 1365, 0, 99),
  (11, 2610415431779654050, 1, 43, 7, 96),
  (11, 2852681040153536228, 1, 3717, 0, 95),
  (11, 1097764569727883639, 1, 2723, 12, 96),
  (11, 3812893189645463388, 1, 3717, 0, 95),
  (11, 420655481294371148, 1, 683, 10, 96),
  (11, 3544665225674279051, 1, 3221, 0, 95),
  (11, 3428884458953023096, 1, 2723, 12, 96),
  (11, 3021387605831487389, 1, 2757, 0, 98),
  (11, 1653323738361099044, 1, 3717, 0, 95),
  (11, 2642488859071728188, 1, 3461, 0, 95),
  (11, 3628150295050950441, 1, 2467, 12, 96),
  (11, 674477066040847680, 1, 3461, 0, 95),
  (11, 824010667842698157, 1, 427, 10, 96),
  (11, 3420052848077664450, 1, 2482, 2, 96),
  (11, 3888272777790328842, 1, 2467, 12, 96),
  (11, 2201767226853166553, 1, 2501, 0, 98),
  (11, 1385566469812866615, 1, 3461, 0, 95),
  (11, 112474397159428981, 1, 2949, 0, 95),
  (11, 2996154716142729527, 1, 2851, 7, 96),
  (11, 2879406267227579830, 1, 2949, 0, 95),
  (11, 798143659546151236, 1, 2949, 0, 95),
  (11, 353578804020597473, 1, 937, 1, 96),
  (11, 1435575868022833653, 1, 2709, 0, 95),
  (11, 4565315259599155958, 1, 2977, 1, 96),
  (11, 3958746440960003418, 1, 725, 0, 99),
  (11, 2193909166353253071, 1, 2949, 0, 95),
  (11, 1284463174544812461, 1, 426, 5, 96),
  (11, 2254721387672954197, 1, 2949, 0, 95),
  (11, 2738107037686140647, 1, 1925, 0, 95),
  (11, 3033358220146818900, 1, 1443, 12, 96),
  (11, 2334519483447530791, 1, 1925, 0, 95),
  (11, 2449214622335850867, 1, 1685, 0, 95),
  (11, 101042266445787028, 1, 1464, 1, 96),
  (11, 4047164189717526296, 1, 1443, 12, 96),
  (11, 1409012947933773672, 1, 1477, 0, 98),
  (11, 1521194720635445597, 1, 1925, 0, 95),
  (11, 1544981786569517581, 1, 1925, 0, 95),
  (11, 3504172005164799741, 1, 1925, 0, 95),
  (11, 1543520898239413562, 1, 1925, 0, 95),
  (11, 4079176283429694506, 1, 1925, 0, 95),
  (11, 4102963349363766490, 1, 1925, 0, 95),
  (11, 4215145122065438415, 1, 1477, 0, 98),
  (11, 2584006205913464493, 1, 1443, 12, 96),
  (11, 27920111770331397, 1, 1685, 0, 95),
  (11, 911429785126037212, 1, 427, 10, 96),
  (11, 3289497726655819472, 1, 1925, 0, 95),
  (11, 2590799849852393187, 1, 1443, 12, 96),
  (11, 2597785410344781648, 1, 1925, 0, 95),
  (11, 1616674043904897704, 1, 665, 0, 95),
  (11, 3880187706442221712, 1, 426, 5, 96),
  (11, 3214623611286573133, 1, 426, 5, 96),
  (11, 4519501386227885722, 1, 1668, 0, 95),
  (11, 2791495686783798421, 1, 1442, 2, 96),
  (11, 2674747237868648724, 1, 1442, 2, 96),
  (11, 4360656230240224852, 1, 1442, 2, 96),
  (11, 1989250136994321965, 1, 1541, 0, 95),
  (11, 1340322757210586475, 1, 930, 2, 96),
  (11, 4485949710936718690, 1, 1669, 0, 95),
  (11, 859925128488553096, 1, 1187, 3, 96),
  (11, 3229027321677857117, 1, 1669, 0, 95),
  (11, 111181100665182485, 1, 1413, 0, 95),
  (11, 735946838602402396, 1, 901, 0, 95),
  (11, 4204888076763135911, 1, 676, 2, 97),
  (11, 641429619467139237, 1, 1668, 0, 95),
  (11, 3498199167468874495, 1, 1440, 2, 96),
  (11, 1217633038266626105, 1, 1826, 2, 96),
  (11, 3112648735926823754, 1, 643, 4, 95),
  (11, 118790691500269659, 1, 198, 2, 97),
  (11, 3407609470305045117, 1, 170, 5, 96),
  (11, 251992364741270216, 1, 658, 2, 95),
  (11, 2640594605340888383, 1, 674, 2, 96),
  (11, 4054983554148134022, 1, 198, 2, 97),
  (11, 1895483141016608505, 1, 196, 0, 97),
  (11, 3786001067553857471, 1, 1314, 2, 96),
  (11, 4594343764094243927, 1, 1541, 0, 95),
  (11, 1891711928677369499, 1, 930, 2, 96),
  (11, 877433714067566405, 2, 0, 0, 0),
  (11, 2077116072957964359, 1, 170, 5, 96),
  (11, 938245935387267531, 1, 674, 2, 96),
  (11, 4187993520686699244, 1, 742, 2, 97),
  (11, 1653185919933464546, 1, 674, 2, 96),
  (11, 1421631585400453981, 1, 291, 3, 96),
  (11, 1716882767861132234, 1, 418, 2, 96),
  (11, 1018044031161844125, 1, 390, 2, 95),
  (11, 1132739170050164201, 1, 402, 2, 95),
  (11, 3396252832587488209, 1, 408, 0, 95),
  (11, 2730688737431839630, 1, 418, 2, 96),
  (11, 92537495648087006, 1, 325, 0, 98),
  (11, 347958774240787639, 1, 582, 3, 98),
  (11, 2262187427215791762, 1, 708, 2, 97),
  (11, 4267932476357137662, 1, 706, 2, 97),
  (11, 3370239568979990542, 1, 517, 0, 95),
  (11, 2026180727776762155, 1, 418, 2, 96),
  (11, 2917824072815237890, 1, 418, 2, 96),
  (11, 361737978672104794, 1, 196, 0, 97),
  (11, 3338587423342476287, 1, 646, 2, 97),
  (11, 2187696552879113075, 1, 418, 2, 96),
  (11, 227045445953726896, 1, 418, 2, 96),
  (11, 4053258197848157393, 1, 582, 2, 97),
  (11, 2898669669779751749, 1, 198, 2, 97),
  (11, 1267530753627777827, 1, 418, 2, 96),
  (11, 3323130677912032578, 1, 402, 2, 95),
  (11, 4206640351267738393, 1, 170, 5, 96),
  (11, 1973022274370132806, 1, 198, 2, 97),
  (11, 1274324397566706521, 1, 418, 2, 96),
  (11, 1281309958059094982, 1, 291, 3, 96),
  (11, 2993470540129017635, 1, 108, 6, 97),
  (11, 945622379801108784, 1, 621, 6, 102),
  (11, 2294631803429729526, 1, 170, 5, 96),
  (11, 1176581312666415296, 1, 710, 2, 97),
  (11, 61154586427985763, 1, 170, 5, 96),
  (11, 2914732486106364577, 1, 521, 0, 95),
  (11, 4007276509699725031, 1, 170, 5, 96),
  (11, 4572436029529273574, 1, 710, 2, 97),
  (11, 1369125267915972407, 1, 170, 5, 96),
  (11, 1908214104618382675, 1, 682, 5, 96),
  (11, 2413002363350649568, 1, 454, 2, 97),
  (11, 35141322820488096, 1, 170, 5, 96),
  (11, 95331414323985294, 1, 291, 3, 96),
  (11, 2640076403954029053, 1, 583, 3, 98),
  (11, 3337047409572728258, 1, 291, 3, 96),
  (11, 3625737839933251306, 1, 583, 3, 98),
  (11, 1713159388324819046, 1, 291, 3, 96),
  (11, 672064610923148545, 1, 827, 8, 96),
  (11, 821598212724999022, 1, 581, 0, 98),
  (11, 1846361061565819603, 1, 71, 3, 98),
  (11, 3417640392959965315, 1, 871, 3, 98),
  (11, 4234963302165437770, 1, 281, 0, 95),
  (11, 3885860322672629707, 1, 793, 0, 95),
  (11, 2199354771735467418, 1, 583, 3, 98),
  (11, 2117210898751101557, 1, 300, 5, 100),
  (11, 1048200990464002983, 1, 327, 3, 98),
  (11, 3699235901966004651, 1, 327, 3, 98),
  (11, 2913762635433047301, 1, 582, 2, 97),
  (11, 3782065249703662462, 1, 163, 3, 96),
  (11, 3625372547359281180, 1, 1669, 0, 95),
  (11, 2058261201398753837, 1, 1442, 2, 96),
  (11, 4455000669833620996, 1, 418, 2, 96),
  (11, 4538643382946835474, 1, 646, 2, 95),
  (11, 209266399539753223, 1, 312, 1, 96),
  (11, 1652325860486184858, 1, 825, 1, 96),
  (11, 80009774476057154, 1, 418, 2, 96),
  (11, 975216772052672367, 1, 930, 2, 96),
  (11, 504414251243490232, 1, 418, 2, 96),
  (11, 2484293799784187885, 1, 646, 2, 95),
  (11, 3083418011065974933, 1, 837, 0, 95),
  (11, 2598222333539311035, 1, 106, 5, 96),
  (11, 715183391134803966, 1, 618, 5, 96),
  (11, 1188319504229556604, 1, 582, 2, 97),
  (11, 748401750666832066, 1, 482, 2, 96),
  (11, 1232586242806312469, 1, 106, 5, 96),
  (11, 792668489243587931, 1, 226, 2, 96),
  (11, 1477350346536854714, 1, 1669, 0, 95),
  (11, 1358088672433054361, 1, 290, 3, 96),
  (11, 1044263496862746408, 1, 710, 2, 97),
  (11, 1740511504554442280, 1, 710, 2, 97),
  (11, 1674031231225776344, 1, 1669, 0, 95),
  (11, 2626962781901626054, 1, 386, 2, 95),
  (11, 1222500211759686519, 1, 678, 2, 97),
  (11, 3336576215762786426, 1, 1189, 0, 98),
  (11, 4069590643419832008, 1, 164, 0, 97),
  (11, 1179931528374617994, 1, 678, 2, 97),
  (11, 1556359389288580673, 1, 678, 2, 97),
  (11, 760852545511054977, 1, 166, 2, 97),
  (11, 4135135574003261838, 1, 935, 4, 98),
  (11, 3575472362317592203, 1, 1605, 0, 95),
  (11, 100217144536337218, 1, 1349, 0, 95),
  (11, 4193752093082095403, 1, 837, 0, 95),
  (11, 2730594109278033600, 1, 837, 0, 95),
  (11, 1788035249641177995, 1, 457, 0, 95),
  (11, 2934067868594829714, 1, 728, 0, 95),
  (11, 4402730695048618814, 1, 920, 0, 95),
  (11, 149183398390935577, 1, 386, 2, 96),
  (11, 4128062129829990483, 1, 551, 3, 98),
  (11, 239277530481886824, 1, 322, 2, 96),
  (11, 20693461473477385, 1, 614, 2, 97),
  (11, 4076130241841743325, 1, 358, 2, 97),
  (11, 370236998370028511, 1, 293, 0, 98),
  (11, 3387805565105212868, 1, 100, 0, 97),
  (11, 2076482166906459854, 1, 100, 0, 97),
  (11, 2081024822579320768, 1, 358, 2, 97),
  (11, 631672839753358699, 1, 728, 0, 95),
  (11, 2524206327040355819, 1, 194, 2, 95),
  (11, 2047232175996882668, 1, 326, 2, 95),
  (11, 1096814696016218870, 1, 426, 5, 96),
  (11, 3516957525633965150, 1, 170, 5, 96),
  (11, 3186578535754274818, 1, 930, 2, 96),
  (11, 3682789702258587943, 1, 418, 2, 96),
  (11, 4243163057981552924, 1, 998, 2, 97),
  (11, 1701719151314363218, 1, 710, 2, 97),
  (11, 2441343279130066020, 1, 418, 2, 96),
  (11, 1525111845771848167, 1, 931, 7, 96),
  (11, 1166410139607715127, 1, 166, 2, 97),
  (11, 2054072475101201414, 1, 935, 4, 98),
  (11, 1656204864737297828, 1, 678, 2, 97),
  (11, 2686386711610075922, 1, 837, 0, 95),
  (11, 265092201044556452, 1, 837, 0, 95),
  (11, 2720708601784829989, 1, 325, 0, 95),
  (11, 2777824770315365407, 1, 275, 3, 96),
  (11, 1578779101215265667, 1, 823, 3, 98),
  (11, 3658571575624259392, 1, 210, 2, 96),
  (11, 2007157111741151868, 1, 602, 5, 96),
  (11, 4551153237082815997, 1, 358, 2, 97),
  (11, 344773823752222838, 1, 358, 2, 97),
  (11, 1237277065058739922, 1, 210, 2, 96),
  (11, 398440186930895229, 1, 326, 2, 95),
  (11, 64210740064320757, 1, 325, 0, 98),
  (11, 1529707064651226998, 1, 869, 3, 98),
  (11, 3224331088433251602, 1, 418, 2, 96),
  (11, 1184425783645189865, 1, 710, 2, 97),
  (11, 4325784800790911502, 1, 657, 0, 95),
  (11, 3556715605693495459, 1, 390, 2, 95),
  (11, 4040747443731236758, 1, 903, 4, 95),
  (11, 3567184460494704715, 1, 837, 0, 95),
  (11, 4377571979174954899, 1, 837, 0, 95),
  (11, 155271464841374849, 1, 210, 2, 96),
  (11, 175546425873962412, 1, 582, 2, 95),
  (11, 2941443480342406863, 1, 358, 2, 97),
  (11, 510217085405995254, 1, 374, 2, 97),
  (11, 3396885378458036642, 1, 210, 2, 96),
  (11, 965658983521625033, 1, 210, 2, 96),
  (11, 1482782842194217756, 2, 0, 0, 0),
  (11, 1586080521960191069, 1, 418, 2, 96),
  (11, 1044387168951776546, 1, 954, 5, 96),
  (11, 4089513117193827274, 1, 708, 2, 97),
  (11, 475232158364824381, 1, 517, 0, 95),
  (11, 2348020053570809095, 1, 418, 2, 96),
  (11, 97851808789549284, 1, 931, 7, 96),
  (11, 2157980393213065404, 1, 1217, 0, 98),
  (11, 3757374056017316959, 1, 150, 5, 96),
  (11, 4022698822130090441, 1, 914, 2, 96),
  (11, 3540010081142915826, 1, 1411, 4, 95),
  (11, 2939197150439029279, 1, 402, 2, 96),
  (11, 2325863094302715059, 1, 674, 2, 97),
  (11, 690378461510140214, 1, 722, 2, 96),
  (11, 2551299871515107925, 1, 275, 3, 96),
  (11, 2017629300623537861, 1, 799, 8, 96),
  (11, 2339887645581035494, 1, 769, 0, 95),
  (11, 4474001603642416886, 1, 610, 2, 97),
  (11, 2179091401655412030, 1, 466, 2, 96),
  (11, 4405531454384971072, 1, 210, 2, 96),
  (11, 3609090492681253562, 1, 322, 2, 95),
  (11, 3302147068256914582, 1, 329, 0, 95),
  (11, 3616934963660028131, 1, 322, 2, 95),
  (11, 4421216133803733648, 1, 416, 1, 96),
  (11, 501344868125152705, 1, 708, 2, 97),
  (11, 3582990717084925539, 1, 168, 5, 96),
  (11, 1844031208729574792, 1, 578, 0, 97),
  (11, 2682164573413499282, 1, 416, 1, 96),
  (11, 1297976883690777613, 1, 579, 0, 98),
  (11, 2593066189350408463, 1, 259, 0, 95),
  (11, 420494657815709196, 1, 706, 2, 97),
  (11, 1743627551477581035, 1, 1548, 0, 95),
  (11, 4274013276800647837, 1, 1360, 2, 96),
  (11, 3642017697892426923, 1, 1100, 0, 95),
  (11, 3236662831602090583, 1, 835, 0, 95),
  (11, 1560217418744899776, 2, 0, 0, 0),
  (11, 2020477322022670293, 1, 400, 2, 96),
  (11, 1383134280564966053, 1, 674, 2, 97),
  (11, 1994681377135623656, 1, 336, 2, 96),
  (11, 3132446482074442260, 1, 525, 0, 95),
  (11, 3491774323859784264, 1, 610, 2, 97),
  (11, 2503911294210699023, 1, 354, 0, 97),
  (11, 2539986036490283184, 1, 208, 1, 96),
  (11, 1552123006841197943, 1, 208, 1, 96),
  (11, 1208138398981642117, 2, 0, 0, 0),
  (11, 3903536449207742728, 1, 291, 0, 98),
  (11, 1979517760588854640, 1, 291, 0, 98),
  (11, 4367311726468318696, 1, 277, 1, 96),
  (11, 2407934690220758219, 1, 709, 2, 97),
  (11, 3230666959726426585, 1, 417, 2, 96),
  (11, 618137253276813036, 1, 953, 5, 96),
  (11, 4372059997157001166, 1, 578, 0, 97),
  (11, 622366896038178687, 1, 195, 2, 97),
  (11, 2389653105324290531, 1, 995, 2, 97),
  (11, 1064215692523026182, 1, 1411, 2, 95),
  (11, 3314909478736693102, 1, 401, 2, 96),
  (11, 1721376463730811438, 1, 707, 2, 97),
  (11, 3992258067289250117, 1, 675, 2, 97),
  (11, 2586134289504276803, 1, 1666, 0, 95),
  (11, 2375942108422468763, 1, 1116, 1, 96),
  (11, 4457613664937557403, 1, 1602, 0, 95),
  (11, 2331238659695522223, 1, 721, 2, 96),
  (11, 3770025991450555614, 2, 0, 0, 0),
  (11, 4503640243117196976, 2, 0, 0, 0),
  (11, 2578058335280509689, 1, 337, 2, 96),
  (11, 3559391177979454859, 1, 611, 2, 97),
  (11, 3588422348057859194, 1, 611, 2, 97),
  (11, 127777985851103353, 1, 355, 2, 97),
  (11, 1061129169669410696, 1, 355, 2, 97),
  (11, 746719557412780917, 1, 209, 2, 96),
  (12, 2211230217242278658, 2, 0, 0, 0),
  (12, 3003883115655430556, 2, 0, 0, 0),
  (12, 365356910259589021, 2, 0, 0, 0)]

noncomputable def nodeOf (k : ℕ) (ws : List ℕ) : Option (ℕ × ℕ × ℕ × ℕ) :=
  match NODES.find? (fun e => Nat.beq e.1 k && Nat.beq e.2.1 (fpr ws)) with
  | some e => some e.2.2
  | none => none

noncomputable def certN : ℕ → ℕ → List ℕ → Bool
  | 0, k, ws => !nopt k ws
  | f + 1, k, ws =>
    match nodeOf k ws with
    | none => !nopt k ws
    | some r =>
      if r.1 = 1 then checkPlanAt k ws (M2 ^^^ maskOf r.2.1 ws) r.2.2.1 r.2.2.2
      else if 2 ≤ k then !(ws == [M60]) && (kidsL (k - 1) ws).all (fun c => certN f (k - 1) c)
      else !nopt k ws

theorem certN_sound : ∀ (f k : ℕ) (ws : List ℕ), ws.Nodup → certN f k ws = true →
    live bopP uopP M60 k ws.toFinset → False := by
  intro f
  induction f with
  | zero =>
    intro k ws hn h hl
    have hnc := nopt_complete k ws hn hl
    simp [certN, hnc] at h
  | succ f ih =>
    intro k ws hn h hl
    have hnc := nopt_complete k ws hn hl
    unfold certN at h
    cases hno : nodeOf k ws with
    | none => simp [hno, hnc] at h
    | some r =>
      simp only [hno] at h
      split_ifs at h with h1 h2
      · exact checkPlanAt_sound h hl
      · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 2 := ⟨k - 2, by omega⟩
        have hk : k' + 2 - 1 = k' + 1 := by omega
        rw [hk] at h
        simp only [Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at h
        obtain ⟨hg, hall⟩ := h
        have hg' : ws ≠ [M60] := by
          intro he; rw [he] at hg; simp at hg
        obtain ⟨c, hc, hcn, hcl⟩ := step_kidsL hn hl hg'
        exact ih (k' + 1) c hcn (hall c hc) hcl
      · simp [hnc] at h

theorem certN_split (f k : ℕ) (ws : List ℕ) (hn : nodeOf k ws = some (2, 0, 0, 0)) (hk : 2 ≤ k)
    (hg : (ws == [M60]) = false) (hall : (kidsL (k - 1) ws).all (fun c => certN f (k - 1) c) = true) :
    certN (f + 1) k ws = true := by
  unfold certN
  rw [hn]
  have h21 : ¬ ((2 : ℕ) = 1) := by decide
  simp only [h21, ite_false, hk, ite_true, hg, Bool.not_false, Bool.true_and]
  exact hall

theorem all_of_contains {A B : List (List ℕ)} {p : List ℕ → Bool} (h1 : A.all (fun c => B.contains c) = true)
    (h2 : B.all p = true) : A.all p = true := by
  rw [List.all_eq_true] at h1 h2 ⊢
  intro c hc
  have hm := h1 c hc
  simp only [List.contains_iff_mem] at hm
  exact h2 c hm

theorem all_of_filter (L : List (List ℕ)) (q p : List ℕ → Bool) (h1 : (L.filter q).all p = true)
    (h2 : (L.filter (fun c => !q c)).all p = true) : L.all p = true := by
  rw [List.all_eq_true] at h1 h2 ⊢
  intro c hc
  cases hq : q c
  · exact h2 c (List.mem_filter.mpr ⟨hc, by simp [hq]⟩)
  · exact h1 c (List.mem_filter.mpr ⟨hc, hq⟩)

noncomputable def certTop (l : List ℕ) : Bool :=
  match nodeOf 12 (sortL l) with
  | none => false
  | some _ => certN 5 12 (sortL l)

theorem certTop_sound {l : List ℕ} (h : certTop l = true) (hn : l.Nodup)
    (hl : live bopP uopP M60 12 l.toFinset) : False := by
  unfold certTop at h
  cases hno : nodeOf 12 (sortL l) with
  | none => simp [hno] at h
  | some _ =>
    simp only [hno] at h
    exact certN_sound 5 12 (sortL l) (sortL_nodup hn) h (by rw [sortL_toFinset]; exact hl)

noncomputable def checkRoot2 (l : List ℕ) : Bool := certTop l || checkRoot l

theorem lift_all (L : List (List ℕ)) (h : L.all checkRoot = true) : L.all checkRoot2 = true := by
  rw [List.all_eq_true] at h ⊢
  intro x hx
  simp [checkRoot2, h x hx]

theorem checkRoot2_of_cert {R0 RS : List ℕ} (h1 : sortL R0 = RS) (h2 : nodeOf 12 RS = some (2, 0, 0, 0))
    (h3 : certN 5 12 RS = true) : checkRoot2 R0 = true := by
  have : certTop R0 = true := by
    unfold certTop
    rw [h1, h2]
    exact h3
  simp [checkRoot2, this]

theorem cert_credit_N3_certificate_trees_on_bose317_engine : True := trivial

def cs1_S : List ℕ := [0x11063a01000000100012141102296401200080a28024, 0xa000000600069001012008814a00400c014501020043, 0x60880400000000140000129245190100a800052045c02, 0x50002080808c400000a00400628401218108802200401c, 0x5804200090c8010400804440882846023450200c1120c0, 0x1004209004012a862801408800084000180094501000011, 0x106489140000018414000818408002a8060023880810120, 0x102120000522210498050900024200008840069a20480308, 0x200804080010520104a04248321010100c00a40200688600]
def cs2_S : List ℕ := [0x11063a01000000100012141102296401200080a28024, 0x60880400000000140000129245190100a800052045c02, 0x50002080808c400000a00400628401218108802200401c, 0x5804200090c8010400804440882846023450200c1120c0, 0x1004209004012a862801408800084000180094501000011, 0x106489140000018414000818408002a8060023880810120, 0x1021a00005262106980509200ac34a00c84c07df214a034b, 0x200804080010520104a04248321010100c00a40200688600]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cs2_p0 : (((kidsL 10 cs2_S).drop 0).take 54).all (fun c => certN 3 10 c) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cs2_p1 : (((kidsL 10 cs2_S).drop 54).take 21).all (fun c => certN 3 10 c) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cs2_p2 : (((kidsL 10 cs2_S).drop 75).take 13).all (fun c => certN 3 10 c) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cs2_p3 : ((kidsL 10 cs2_S).drop 88).all (fun c => certN 3 10 c) = true := by decide +kernel
theorem cs2_rest : (kidsL 10 cs2_S).all (fun c => certN 3 10 c) = true := by
  apply all_first (kidsL 10 cs2_S) (fun c => certN 3 10 c) 54 cs2_p0
  apply all_next (kidsL 10 cs2_S) (fun c => certN 3 10 c) 54 21 cs2_p1
  apply all_next (kidsL 10 cs2_S) (fun c => certN 3 10 c) 75 13 cs2_p2
  exact cs2_p3
theorem cs2_all : (kidsL 10 cs2_S).all (fun c => certN 3 10 c) = true := cs2_rest
theorem cs2 : certN 4 11 cs2_S = true := by
  apply certN_split 3 11 _ (by decide +kernel) (by decide) (by decide +kernel)
  exact cs2_all
def cs1_HL : List (List ℕ) := [cs2_S]
def cs1_H (c : List ℕ) : Bool := cs1_HL.contains c
theorem cs1_hl : cs1_HL.all (fun c => certN 4 11 c) = true := by
  simp only [cs1_HL, List.all_cons, List.all_nil, Bool.and_true, cs2, Bool.and_self]
theorem cs1_hv : ((kidsL 11 cs1_S).filter cs1_H).all (fun c => certN 4 11 c) = true := by
  rw [List.all_eq_true]
  intro c hc
  have h := (List.mem_filter.mp hc).2
  simp only [cs1_H, List.contains_iff_mem] at h
  exact List.all_eq_true.mp cs1_hl c h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cs1_p0 : ((((kidsL 11 cs1_S).filter (fun c => !cs1_H c)).drop 0).take 53).all (fun c => certN 4 11 c) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cs1_p1 : ((((kidsL 11 cs1_S).filter (fun c => !cs1_H c)).drop 53).take 34).all (fun c => certN 4 11 c) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cs1_p2 : ((((kidsL 11 cs1_S).filter (fun c => !cs1_H c)).drop 87).take 13).all (fun c => certN 4 11 c) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cs1_p3 : ((((kidsL 11 cs1_S).filter (fun c => !cs1_H c)).drop 100).take 2).all (fun c => certN 4 11 c) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cs1_p4 : (((kidsL 11 cs1_S).filter (fun c => !cs1_H c)).drop 102).all (fun c => certN 4 11 c) = true := by decide +kernel
theorem cs1_rest : ((kidsL 11 cs1_S).filter (fun c => !cs1_H c)).all (fun c => certN 4 11 c) = true := by
  apply all_first ((kidsL 11 cs1_S).filter (fun c => !cs1_H c)) (fun c => certN 4 11 c) 53 cs1_p0
  apply all_next ((kidsL 11 cs1_S).filter (fun c => !cs1_H c)) (fun c => certN 4 11 c) 53 34 cs1_p1
  apply all_next ((kidsL 11 cs1_S).filter (fun c => !cs1_H c)) (fun c => certN 4 11 c) 87 13 cs1_p2
  apply all_next ((kidsL 11 cs1_S).filter (fun c => !cs1_H c)) (fun c => certN 4 11 c) 100 2 cs1_p3
  exact cs1_p4
theorem cs1_all : (kidsL 11 cs1_S).all (fun c => certN 4 11 c) = true := all_of_filter _ cs1_H _ cs1_hv cs1_rest
theorem cs1 : certN 5 12 cs1_S = true := by
  apply certN_split 4 12 _ (by decide +kernel) (by decide) (by decide +kernel)
  exact cs1_all
def cs3_S : List ℕ := [0x11063a01000000100012141102296401200080a28024, 0xa000000600069001012008814a00400c014501020043, 0x60880400000000140000129245190100a800052045c02, 0x50002080808c400000a00400628401218108802200401c, 0x5804200090c8010400804440882846023450200c1120c0, 0x1004209004012a862801408800084000180094501000011, 0x106489140000018414000818408002a8060023880810120, 0x102120000522210498050900024200008840069a20480308, 0x200804080010520104a04248321010100c00a40200688600, 0x2e808050800c0452002a62a0000000000000000000000000]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cs3_p0 : (((kidsL 11 cs3_S).drop 0).take 35).all (fun c => certN 4 11 c) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cs3_p1 : (((kidsL 11 cs3_S).drop 35).take 18).all (fun c => certN 4 11 c) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cs3_p2 : (((kidsL 11 cs3_S).drop 53).take 22).all (fun c => certN 4 11 c) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cs3_p3 : (((kidsL 11 cs3_S).drop 75).take 8).all (fun c => certN 4 11 c) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cs3_p4 : (((kidsL 11 cs3_S).drop 83).take 2).all (fun c => certN 4 11 c) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cs3_p5 : (((kidsL 11 cs3_S).drop 85).take 8).all (fun c => certN 4 11 c) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cs3_p6 : (((kidsL 11 cs3_S).drop 93).take 10).all (fun c => certN 4 11 c) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cs3_p7 : ((kidsL 11 cs3_S).drop 103).all (fun c => certN 4 11 c) = true := by decide +kernel
theorem cs3_rest : (kidsL 11 cs3_S).all (fun c => certN 4 11 c) = true := by
  apply all_first (kidsL 11 cs3_S) (fun c => certN 4 11 c) 35 cs3_p0
  apply all_next (kidsL 11 cs3_S) (fun c => certN 4 11 c) 35 18 cs3_p1
  apply all_next (kidsL 11 cs3_S) (fun c => certN 4 11 c) 53 22 cs3_p2
  apply all_next (kidsL 11 cs3_S) (fun c => certN 4 11 c) 75 8 cs3_p3
  apply all_next (kidsL 11 cs3_S) (fun c => certN 4 11 c) 83 2 cs3_p4
  apply all_next (kidsL 11 cs3_S) (fun c => certN 4 11 c) 85 8 cs3_p5
  apply all_next (kidsL 11 cs3_S) (fun c => certN 4 11 c) 93 10 cs3_p6
  exact cs3_p7
theorem cs3_all : (kidsL 11 cs3_S).all (fun c => certN 4 11 c) = true := cs3_rest
theorem cs3 : certN 5 12 cs3_S = true := by
  apply certN_split 4 12 _ (by decide +kernel) (by decide) (by decide +kernel)
  exact cs3_all
def cs4_S : List ℕ := [0x11063a01000000100012141102296401200080a28024, 0xa000000600069001012008814a00400c014501020043, 0x60880400000000140000129245190100a800052045c02, 0x50002080808c400000a00400628401218108802200401c, 0x5804200090c8010400804440882846023450200c1120c0, 0x1004209004012a862801408800084000180094501000011, 0x106489140000018414000818408002a8060023880810120, 0x20103021a2820800a060410010400441010400014040880, 0x102120000522210498050900024200008840069a20480308, 0x1ca010442541012020181802400021800202100048103000, 0x200804080010520104a04248321010100c00a40200688600]
def cs5_S : List ℕ := [0x11063a01000000100012141102296401200080a28024, 0x60880400000000140000129245190100a800052045c02, 0x50002080808c400000a00400628401218108802200401c, 0x5804200090c8010400804440882846023450200c1120c0, 0x1004209004012a862801408800084000180094501000011, 0x106489140000018414000818408002a8060023880810120, 0x20103021a2820800a060410010400441010400014040880, 0x1021a00005262106980509200ac34a00c84c07df214a034b, 0x1ca010442541012020181802400021800202100048103000, 0x200804080010520104a04248321010100c00a40200688600]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cs5_p0 : (((kidsL 10 cs5_S).drop 0).take 67).all (fun c => certN 3 10 c) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cs5_p1 : (((kidsL 10 cs5_S).drop 67).take 28).all (fun c => certN 3 10 c) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cs5_p2 : ((kidsL 10 cs5_S).drop 95).all (fun c => certN 3 10 c) = true := by decide +kernel
theorem cs5_rest : (kidsL 10 cs5_S).all (fun c => certN 3 10 c) = true := by
  apply all_first (kidsL 10 cs5_S) (fun c => certN 3 10 c) 67 cs5_p0
  apply all_next (kidsL 10 cs5_S) (fun c => certN 3 10 c) 67 28 cs5_p1
  exact cs5_p2
theorem cs5_all : (kidsL 10 cs5_S).all (fun c => certN 3 10 c) = true := cs5_rest
theorem cs5 : certN 4 11 cs5_S = true := by
  apply certN_split 3 11 _ (by decide +kernel) (by decide) (by decide +kernel)
  exact cs5_all
def cs6_S : List ℕ := [0xa000000600069001012008814a00400c014501020043, 0x60880400000000140000129245190100a800052045c02, 0x50002080808c400000a00400628401218108802200401c, 0x5804200090c8010400804440882846023450200c1120c0, 0x1004209004012a862801408800084000180094501000011, 0x106489140000018414000818408002a8060023880810120, 0x20113063a2920800a1604121515026d7411600094a688a4, 0x102120000522210498050900024200008840069a20480308, 0x1ca010442541012020181802400021800202100048103000, 0x200804080010520104a04248321010100c00a40200688600]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cs6_p0 : (((kidsL 10 cs6_S).drop 0).take 34).all (fun c => certN 3 10 c) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cs6_p1 : (((kidsL 10 cs6_S).drop 34).take 34).all (fun c => certN 3 10 c) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cs6_p2 : (((kidsL 10 cs6_S).drop 68).take 34).all (fun c => certN 3 10 c) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cs6_p3 : ((kidsL 10 cs6_S).drop 102).all (fun c => certN 3 10 c) = true := by decide +kernel
theorem cs6_rest : (kidsL 10 cs6_S).all (fun c => certN 3 10 c) = true := by
  apply all_first (kidsL 10 cs6_S) (fun c => certN 3 10 c) 34 cs6_p0
  apply all_next (kidsL 10 cs6_S) (fun c => certN 3 10 c) 34 34 cs6_p1
  apply all_next (kidsL 10 cs6_S) (fun c => certN 3 10 c) 68 34 cs6_p2
  exact cs6_p3
theorem cs6_all : (kidsL 10 cs6_S).all (fun c => certN 3 10 c) = true := cs6_rest
theorem cs6 : certN 4 11 cs6_S = true := by
  apply certN_split 3 11 _ (by decide +kernel) (by decide) (by decide +kernel)
  exact cs6_all
def cs7_S : List ℕ := [0xa000000600069001012008814a00400c014501020043, 0x60880400000000140000129245190100a800052045c02, 0x50002080808c400000a00400628401218108802200401c, 0x5804200090c8010400804440882846023450200c1120c0, 0x1004209004012a862801408800084000180094501000011, 0x106489140000018414000818408002a8060023880810120, 0x20103021a2820800a060410010400441010400014040880, 0x102120000522210498050900024200008840069a20480308, 0x1ca011463f41012020181812541123a966033000c8b2b024, 0x200804080010520104a04248321010100c00a40200688600]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cs7_p0 : (((kidsL 10 cs7_S).drop 0).take 34).all (fun c => certN 3 10 c) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cs7_p1 : (((kidsL 10 cs7_S).drop 34).take 33).all (fun c => certN 3 10 c) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cs7_p2 : (((kidsL 10 cs7_S).drop 67).take 36).all (fun c => certN 3 10 c) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cs7_p3 : ((kidsL 10 cs7_S).drop 103).all (fun c => certN 3 10 c) = true := by decide +kernel
theorem cs7_rest : (kidsL 10 cs7_S).all (fun c => certN 3 10 c) = true := by
  apply all_first (kidsL 10 cs7_S) (fun c => certN 3 10 c) 34 cs7_p0
  apply all_next (kidsL 10 cs7_S) (fun c => certN 3 10 c) 34 33 cs7_p1
  apply all_next (kidsL 10 cs7_S) (fun c => certN 3 10 c) 67 36 cs7_p2
  exact cs7_p3
theorem cs7_all : (kidsL 10 cs7_S).all (fun c => certN 3 10 c) = true := cs7_rest
theorem cs7 : certN 4 11 cs7_S = true := by
  apply certN_split 3 11 _ (by decide +kernel) (by decide) (by decide +kernel)
  exact cs7_all
def cs8_S : List ℕ := [0x11063a01000000100012141102296401200080a28024, 0xa000000600069001012008814a00400c014501020043, 0x60880400000000140000129245190100a800052045c02, 0x5804208090cc410400a04440eaac4723b558a02e1160dc, 0x1004209004012a862801408800084000180094501000011, 0x106489140000018414000818408002a8060023880810120, 0x20103021a2820800a060410010400441010400014040880, 0x102120000522210498050900024200008840069a20480308, 0x1ca010442541012020181802400021800202100048103000, 0x200804080010520104a04248321010100c00a40200688600]
def cs9_S : List ℕ := [0x11063a01000000100012141102296401200080a28024, 0xa000000600069001012008814a00400c014501020043, 0x60880400000000140000129245190100a800052045c02, 0x5804208090cc410400a04440eaac4723b558a02e1160dc, 0x1004209004012a862801408800084000180094501000011, 0x106489140000018414000818408002a8060023880810120, 0x102120000522210498050900024200008840069a20480308, 0x1ea113463f6921a02a1e1c12410421c4121250005c143880, 0x200804080010520104a04248321010100c00a40200688600]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cs9_p0 : (((kidsL 9 cs9_S).drop 0).take 90).all (fun c => certN 2 9 c) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cs9_p1 : ((kidsL 9 cs9_S).drop 90).all (fun c => certN 2 9 c) = true := by decide +kernel
theorem cs9_rest : (kidsL 9 cs9_S).all (fun c => certN 2 9 c) = true := by
  apply all_first (kidsL 9 cs9_S) (fun c => certN 2 9 c) 90 cs9_p0
  exact cs9_p1
theorem cs9_all : (kidsL 9 cs9_S).all (fun c => certN 2 9 c) = true := cs9_rest
theorem cs9 : certN 3 10 cs9_S = true := by
  apply certN_split 2 10 _ (by decide +kernel) (by decide) (by decide +kernel)
  exact cs9_all
def cs8_HL : List (List ℕ) := [cs9_S]
def cs8_H (c : List ℕ) : Bool := cs8_HL.contains c
theorem cs8_hl : cs8_HL.all (fun c => certN 3 10 c) = true := by
  simp only [cs8_HL, List.all_cons, List.all_nil, Bool.and_true, cs9, Bool.and_self]
theorem cs8_hv : ((kidsL 10 cs8_S).filter cs8_H).all (fun c => certN 3 10 c) = true := by
  rw [List.all_eq_true]
  intro c hc
  have h := (List.mem_filter.mp hc).2
  simp only [cs8_H, List.contains_iff_mem] at h
  exact List.all_eq_true.mp cs8_hl c h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cs8_p0 : ((((kidsL 10 cs8_S).filter (fun c => !cs8_H c)).drop 0).take 77).all (fun c => certN 3 10 c) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cs8_p1 : (((kidsL 10 cs8_S).filter (fun c => !cs8_H c)).drop 77).all (fun c => certN 3 10 c) = true := by decide +kernel
theorem cs8_rest : ((kidsL 10 cs8_S).filter (fun c => !cs8_H c)).all (fun c => certN 3 10 c) = true := by
  apply all_first ((kidsL 10 cs8_S).filter (fun c => !cs8_H c)) (fun c => certN 3 10 c) 77 cs8_p0
  exact cs8_p1
theorem cs8_all : (kidsL 10 cs8_S).all (fun c => certN 3 10 c) = true := all_of_filter _ cs8_H _ cs8_hv cs8_rest
theorem cs8 : certN 4 11 cs8_S = true := by
  apply certN_split 3 11 _ (by decide +kernel) (by decide) (by decide +kernel)
  exact cs8_all
def cs10_S : List ℕ := [0x11063a01000000100012141102296401200080a28024, 0xa000000600069001012008814a00400c014501020043, 0x60880400000000140000129245190100a800052045c02, 0x50002080808c400000a00400628401218108802200401c, 0x5804200090c8010400804440882846023450200c1120c0, 0x1004209004012a862801408800084000180094501000011, 0x106489140000018414000818408002a8060023880810120, 0x102120000522210498050900024200008840069a20480308, 0x1ea113463f6921a02a1e1c12410421c4121250005c143880, 0x200804080010520104a04248321010100c00a40200688600]
def cs11_S : List ℕ := [0x11063a01000000100012141102296401200080a28024, 0xa000000600069001012008814a00400c014501020043, 0x60880400000000140000129245190100a800052045c02, 0x5804208090cc410400a04440eaac4723b558a02e1160dc, 0x1004209004012a862801408800084000180094501000011, 0x106489140000018414000818408002a8060023880810120, 0x102120000522210498050900024200008840069a20480308, 0x1ea113463f6921a02a1e1c12410421c4121250005c143880, 0x200804080010520104a04248321010100c00a40200688600]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cs11_p0 : (((kidsL 9 cs11_S).drop 0).take 90).all (fun c => certN 2 9 c) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cs11_p1 : ((kidsL 9 cs11_S).drop 90).all (fun c => certN 2 9 c) = true := by decide +kernel
theorem cs11_rest : (kidsL 9 cs11_S).all (fun c => certN 2 9 c) = true := by
  apply all_first (kidsL 9 cs11_S) (fun c => certN 2 9 c) 90 cs11_p0
  exact cs11_p1
theorem cs11_all : (kidsL 9 cs11_S).all (fun c => certN 2 9 c) = true := cs11_rest
theorem cs11 : certN 3 10 cs11_S = true := by
  apply certN_split 2 10 _ (by decide +kernel) (by decide) (by decide +kernel)
  exact cs11_all
def cs10_HL : List (List ℕ) := [cs11_S]
def cs10_H (c : List ℕ) : Bool := cs10_HL.contains c
theorem cs10_hl : cs10_HL.all (fun c => certN 3 10 c) = true := by
  simp only [cs10_HL, List.all_cons, List.all_nil, Bool.and_true, cs11, Bool.and_self]
theorem cs10_hv : ((kidsL 10 cs10_S).filter cs10_H).all (fun c => certN 3 10 c) = true := by
  rw [List.all_eq_true]
  intro c hc
  have h := (List.mem_filter.mp hc).2
  simp only [cs10_H, List.contains_iff_mem] at h
  exact List.all_eq_true.mp cs10_hl c h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cs10_p0 : ((((kidsL 10 cs10_S).filter (fun c => !cs10_H c)).drop 0).take 9).all (fun c => certN 3 10 c) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cs10_p1 : ((((kidsL 10 cs10_S).filter (fun c => !cs10_H c)).drop 9).take 29).all (fun c => certN 3 10 c) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cs10_p2 : ((((kidsL 10 cs10_S).filter (fun c => !cs10_H c)).drop 38).take 15).all (fun c => certN 3 10 c) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cs10_p3 : ((((kidsL 10 cs10_S).filter (fun c => !cs10_H c)).drop 53).take 6).all (fun c => certN 3 10 c) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cs10_p4 : ((((kidsL 10 cs10_S).filter (fun c => !cs10_H c)).drop 59).take 25).all (fun c => certN 3 10 c) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cs10_p5 : ((((kidsL 10 cs10_S).filter (fun c => !cs10_H c)).drop 84).take 36).all (fun c => certN 3 10 c) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cs10_p6 : (((kidsL 10 cs10_S).filter (fun c => !cs10_H c)).drop 120).all (fun c => certN 3 10 c) = true := by decide +kernel
theorem cs10_rest : ((kidsL 10 cs10_S).filter (fun c => !cs10_H c)).all (fun c => certN 3 10 c) = true := by
  apply all_first ((kidsL 10 cs10_S).filter (fun c => !cs10_H c)) (fun c => certN 3 10 c) 9 cs10_p0
  apply all_next ((kidsL 10 cs10_S).filter (fun c => !cs10_H c)) (fun c => certN 3 10 c) 9 29 cs10_p1
  apply all_next ((kidsL 10 cs10_S).filter (fun c => !cs10_H c)) (fun c => certN 3 10 c) 38 15 cs10_p2
  apply all_next ((kidsL 10 cs10_S).filter (fun c => !cs10_H c)) (fun c => certN 3 10 c) 53 6 cs10_p3
  apply all_next ((kidsL 10 cs10_S).filter (fun c => !cs10_H c)) (fun c => certN 3 10 c) 59 25 cs10_p4
  apply all_next ((kidsL 10 cs10_S).filter (fun c => !cs10_H c)) (fun c => certN 3 10 c) 84 36 cs10_p5
  exact cs10_p6
theorem cs10_all : (kidsL 10 cs10_S).all (fun c => certN 3 10 c) = true := all_of_filter _ cs10_H _ cs10_hv cs10_rest
theorem cs10 : certN 4 11 cs10_S = true := by
  apply certN_split 3 11 _ (by decide +kernel) (by decide) (by decide +kernel)
  exact cs10_all
def cs4_HL : List (List ℕ) := [cs5_S, cs6_S, cs7_S, cs8_S, cs10_S]
def cs4_H (c : List ℕ) : Bool := cs4_HL.contains c
theorem cs4_hl : cs4_HL.all (fun c => certN 4 11 c) = true := by
  simp only [cs4_HL, List.all_cons, List.all_nil, Bool.and_true, cs5, cs6, cs7, cs8, cs10, Bool.and_self]
theorem cs4_hv : ((kidsL 11 cs4_S).filter cs4_H).all (fun c => certN 4 11 c) = true := by
  rw [List.all_eq_true]
  intro c hc
  have h := (List.mem_filter.mp hc).2
  simp only [cs4_H, List.contains_iff_mem] at h
  exact List.all_eq_true.mp cs4_hl c h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cs4_p0 : ((((kidsL 11 cs4_S).filter (fun c => !cs4_H c)).drop 0).take 22).all (fun c => certN 4 11 c) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cs4_p1 : ((((kidsL 11 cs4_S).filter (fun c => !cs4_H c)).drop 22).take 30).all (fun c => certN 4 11 c) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cs4_p2 : ((((kidsL 11 cs4_S).filter (fun c => !cs4_H c)).drop 52).take 12).all (fun c => certN 4 11 c) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cs4_p3 : ((((kidsL 11 cs4_S).filter (fun c => !cs4_H c)).drop 64).take 31).all (fun c => certN 4 11 c) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cs4_p4 : ((((kidsL 11 cs4_S).filter (fun c => !cs4_H c)).drop 95).take 13).all (fun c => certN 4 11 c) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cs4_p5 : ((((kidsL 11 cs4_S).filter (fun c => !cs4_H c)).drop 108).take 34).all (fun c => certN 4 11 c) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cs4_p6 : (((kidsL 11 cs4_S).filter (fun c => !cs4_H c)).drop 142).all (fun c => certN 4 11 c) = true := by decide +kernel
theorem cs4_rest : ((kidsL 11 cs4_S).filter (fun c => !cs4_H c)).all (fun c => certN 4 11 c) = true := by
  apply all_first ((kidsL 11 cs4_S).filter (fun c => !cs4_H c)) (fun c => certN 4 11 c) 22 cs4_p0
  apply all_next ((kidsL 11 cs4_S).filter (fun c => !cs4_H c)) (fun c => certN 4 11 c) 22 30 cs4_p1
  apply all_next ((kidsL 11 cs4_S).filter (fun c => !cs4_H c)) (fun c => certN 4 11 c) 52 12 cs4_p2
  apply all_next ((kidsL 11 cs4_S).filter (fun c => !cs4_H c)) (fun c => certN 4 11 c) 64 31 cs4_p3
  apply all_next ((kidsL 11 cs4_S).filter (fun c => !cs4_H c)) (fun c => certN 4 11 c) 95 13 cs4_p4
  apply all_next ((kidsL 11 cs4_S).filter (fun c => !cs4_H c)) (fun c => certN 4 11 c) 108 34 cs4_p5
  exact cs4_p6
theorem cs4_all : (kidsL 11 cs4_S).all (fun c => certN 4 11 c) = true := all_of_filter _ cs4_H _ cs4_hv cs4_rest
theorem cs4 : certN 5 12 cs4_S = true := by
  apply certN_split 4 12 _ (by decide +kernel) (by decide) (by decide +kernel)
  exact cs4_all

theorem gH11 : ((ROOTSL.drop 11).take 1).all checkRoot2 = true := by
  have e : (ROOTSL.drop 11).take 1 = [[bigNat_4, bigNat_6, bigNat_7, bigNat_8, bigNat_9, bigNat_11, bigNat_12, bigNat_13, bigNat_15]] := by decide +kernel
  rw [e]
  simp only [List.all_cons, List.all_nil, Bool.and_true]
  exact checkRoot2_of_cert (by decide +kernel) (by decide +kernel) cs1
theorem gH13 : ((ROOTSL.drop 13).take 1).all checkRoot2 = true := by
  have e : (ROOTSL.drop 13).take 1 = [[bigNat_4, bigNat_5, bigNat_6, bigNat_7, bigNat_8, bigNat_9, bigNat_11, bigNat_12, bigNat_13, bigNat_15]] := by decide +kernel
  rw [e]
  simp only [List.all_cons, List.all_nil, Bool.and_true]
  exact checkRoot2_of_cert (by decide +kernel) (by decide +kernel) cs3
theorem gH53 : ((ROOTSL.drop 53).take 1).all checkRoot2 = true := by
  have e : (ROOTSL.drop 53).take 1 = [[bigNat_4, bigNat_6, bigNat_7, bigNat_8, bigNat_9, bigNat_10, bigNat_11, bigNat_12, bigNat_13, bigNat_14, bigNat_15]] := by decide +kernel
  rw [e]
  simp only [List.all_cons, List.all_nil, Bool.and_true]
  exact checkRoot2_of_cert (by decide +kernel) (by decide +kernel) cs4

theorem roots_checked2 : ROOTS.all checkRoot2 = true := by
  rw [roots_eq]
  apply all_first ROOTSL checkRoot2 7 (lift_all _ group0)
  apply all_next ROOTSL checkRoot2 7 2 (lift_all _ group7)
  apply all_next ROOTSL checkRoot2 9 2 (lift_all _ group9)
  apply all_next ROOTSL checkRoot2 11 1 gH11
  apply all_next ROOTSL checkRoot2 12 1 (lift_all _ group12)
  apply all_next ROOTSL checkRoot2 13 1 gH13
  apply all_next ROOTSL checkRoot2 14 15 (lift_all _ group14)
  apply all_next ROOTSL checkRoot2 29 15 (lift_all _ group29)
  apply all_next ROOTSL checkRoot2 44 8 (lift_all _ group44)
  apply all_next ROOTSL checkRoot2 52 1 (lift_all _ group52)
  apply all_next ROOTSL checkRoot2 53 1 gH53
  apply all_next ROOTSL checkRoot2 54 1 (lift_all _ group54)
  exact (lift_all _ group55)

theorem roots_no_live (l : List ℕ) (hl : l ∈ ROOTS) (hn : l.Nodup)
    (h : live bopP uopP M60 12 l.toFinset) : False := by
  have hc : checkRoot2 l = true := List.all_eq_true.mp roots_checked2 l hl
  unfold checkRoot2 at hc
  simp only [Bool.or_eq_true] at hc
  rcases hc with hc | hc
  · exact certTop_sound hc hn h
  · exact @checkPlan_sound l (M2 ^^^ maskOf (plan l).1 INP2P) (plan l).2.1 (plan l).2.2 hc h

theorem refute_core (C : Circuit) (hF : ∀ g ∈ C.gates, okGateN g) (hs : C.size ≤ 12)
    (hrep : PEqualNP.Represents.Represents (fun u v : Fin 6 => (11271069740 : ℕ).testBit (6 * u.val + v.val)) C) : False := by
  have hinv : ∀ i, inAvail INP2P.toFinset (beh X2P i) := by
    intro i; by_cases h : i < 12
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
  have hb := build_mono (to_buildP C.gates hF 12 X2P INP2P.toFinset hX2P_wlen hX2P_len hinv C.output hfin) hs
  obtain ⟨S, hS, hlive⟩ := compress hb
  let l := INP2P.filter (fun x => decide (x ∈ S))
  have hl_sub : l ∈ INP2P.sublists := List.mem_sublists.mpr List.filter_sublist
  have hl_nd : l.Nodup := hINP2P_nd.filter _
  have hl_fs : l.toFinset = S := by
    ext x; simp only [l, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    exact ⟨fun h => h.2, fun h => ⟨List.mem_toFinset.mp (hS h), h⟩⟩
  have hlive' : live bopP uopP M60 12 l.toFinset := hl_fs ▸ hlive
  have hcard : l.length ≤ 12 + 1 := by rw [← List.toFinset_card_of_nodup hl_nd]; exact live_card hlive'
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
      · cases hlen : Nat.beq l.length (12 + 1)
        · simp only [Bool.not_false, Bool.and_self]; exact ncuts1_of_live hlive'
        · simp only [Bool.not_true, Bool.and_false]; exact ncuts0_of_live hl_nd hlive' (Or.inr (Nat.beq_eq.mp hlen))
    · split_ifs with h
      · exact disjPair_of_live hl_nd hlive' h.2
      · rfl
  have hl_root : l ∈ ROOTS := List.mem_filter.mpr ⟨hl_sub, hok⟩
  exact roots_no_live l hl_root hl_nd hlive'

end CircP

def upperCircuit : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨.or, [1, 5]⟩,
    ⟨.or, [2, 5]⟩,
    ⟨.or, [3, 11]⟩,
    ⟨.or, [4, 8]⟩,
    ⟨.or, [7, 9]⟩,
    ⟨.or, [15, 9]⟩,
    ⟨.and, [16, 13]⟩,
    ⟨.and, [17, 14]⟩,
    ⟨.or, [19, 12]⟩,
    ⟨.or, [17, 14]⟩,
    ⟨.not, [20]⟩,
    ⟨.and, [22, 21]⟩,
    ⟨.or, [23, 18]⟩], 24⟩

theorem upperFan : PEqualNP.MetaComplexity.FanInTwo upperCircuit := by
  intro g hg
  simp only [upperCircuit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by simp⟩

theorem upperBack : PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 upperCircuit := by
  decide +kernel

theorem upperNot : PEqualNP.NotBracket.notCount upperCircuit ≤ 1 := by
  decide +kernel

theorem upperSize : upperCircuit.size ≤ 13 := by
  decide +kernel

theorem upperRep : PEqualNP.Represents.Represents
    (fun (i j : Fin 6) => Nat.testBit 11271069740 (6 * i.val + j.val)) upperCircuit := by
  decide +kernel

end PEqualNP.Outside.V_meta_124894__k13

open PEqualNP.Outside.V_meta_124894__k13 in
theorem PEqualNP.Outside.V_meta_124894__k13 : ((∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  PEqualNP.NotBracket.notCount C ≤ 1 ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 11271069740 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.NotBracket.notCount C ≤ 1 →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 11271069740 (6 * i.val + j.val)) C →
  13 ≤ C.size)) := by
  refine ⟨⟨upperCircuit, upperFan, upperBack, upperNot, upperSize, upperRep⟩, ?_⟩
  intro D hf _ _ hrep
  by_contra h
  have hs : D.size ≤ 12 := by omega
  exact refute_core D (fun g hg => ⟨(hf g hg).1, (hf g hg).2, by simp [NT]⟩) hs hrep
