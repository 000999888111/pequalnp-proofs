import PEqualNP.Defs
import PEqualNP.Defs.MetaComplexityLgpMono
import PEqualNP.Defs.NestedCoverCircuit
import PEqualNP.Defs.Represents
import PEqualNP.Defs.NotBracket

namespace PEqualNP.Outside.V_meta_124890__k13

theorem engine_credit_bose317_V_meta_124620_k12_Apache2 : True := trivial

def bigNat_0 : Nat := (Nat.lor (Nat.shiftLeft 0x7fffffff 64) 0xffffffffffffffff)
def bigNat_1 : Nat := (Nat.lor (Nat.shiftLeft 0x80000000 64) 0x0)
def bigNat_2 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x3fffffffffffffff 64) 0xffffffffffffffff) 64) 0xffffffffffffffff)
def bigNat_3 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x3fffffffffffffff 64) 0xffffffff80000000) 64) 0x0)
def bigNat_4 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xb18000005081010 64) 0x3023200000000) 64) 0x0)
def bigNat_5 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x465044402208004 64) 0x4028018102080810) 64) 0x4740400080102300)
def bigNat_6 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x80822020120282 64) 0x8150900810118040) 64) 0x5048503400014)
def bigNat_7 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x80210006868 64) 0x2800600025a01585) 64) 0x20b018087000c420)
def bigNat_8 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x618940010001 64) 0x20008404006420a) 64) 0x222620ca310c2)
def bigNat_9 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x3002101088c40500 64) 0x1484040488402020) 64) 0x98088110000c0809)
def bigNat_10 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x100012870012088 64) 0x2a02204802002830) 64) 0xc440411000040a01)
def bigNat_11 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x2090104082000200 64) 0x4505800121204281) 64) 0x48038002)
def bigNat_12 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x800801001901100 64) 0x9040101400081002) 64) 0x23202200a09021a0)
def bigNat_13 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x22108020420c870 64) 0x408208420040) 64) 0x180d84e10408100c)
def bigNat_14 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x8648100040405 64) 0xa80e0010118100) 64) 0x180c13400410)
def bigNat_15 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x14460204084a0002 64) 0x100120c484040c) 64) 0x92000200204040)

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
  (5,0),(4,1),(2,3),(5,3),(2,4),(3,2),(4,5),(4,2),(1,2),(1,0),(3,4),(5,0),
  (4,3),(1,2),(3,5),(3,1),(4,1),(4,1),(5,0),(5,3),(1,2),(4,5),(2,4),(4,2),
  (2,4),(2,4),(4,3),(4,1),(3,4),(3,2),(3,1),(1,2),(2,3),(4,5),(2,4),(3,4),
  (5,0),(4,3),(4,3),(2,3),(5,0),(4,2),(2,3),(3,4),(3,4),(4,2),(1,0),(5,3),
  (2,3),(4,5),(2,3),(5,3),(3,5),(3,2),(1,0),(3,5),(1,2),(1,2),(1,0),(5,3),
  (5,3),(3,2),(1,0),(5,0),(3,1),(4,2),(3,5),(4,5),(1,0),(5,0),(2,3),(3,1),
  (3,4),(4,1),(3,5),(1,0),(3,2),(5,0),(4,1),(2,4),(2,4),(4,3),(4,5),(1,2),
  (2,4),(3,1),(5,3),(3,5),(3,1),(1,0),(3,5),(5,3),(2,4),(3,1),(4,5),(5,5),
  (1,1),(0,3),(5,2),(2,0),(0,2),(0,5),(4,0),(1,3),(1,5),(0,4),(5,4),(4,4),
  (2,2),(3,0),(3,3),(2,1),(0,1),(0,0),(5,1),(1,4),(2,5),(1,4),(2,2),(5,4),
  (2,1),(4,0),(5,1),(3,0),(5,2),(3,0),(1,1),(2,2),(4,4),(2,5),(1,4),(3,0),
  (0,3),(3,3),(3,3),(2,0),(5,2),(2,1),(5,4),(3,3),(0,2),(3,0),(3,3),(1,3),
  (4,0),(2,5),(5,4),(0,5),(2,2),(1,3),(5,5),(5,2),(0,2),(1,1),(0,3),(5,5),
  (3,0),(2,0),(4,0),(5,1),(4,4),(3,3),(1,5),(4,0),(5,2),(2,0),(1,1),(4,4),
  (4,0),(2,5),(1,4),(3,3),(5,1),(4,4),(4,4),(2,2),(1,3),(5,5),(1,5),(0,4),
  (0,1),(1,3),(1,5),(2,1),(0,0),(0,3),(1,5),(0,2),(5,5),(5,1)]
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
lemma hGOAL_eq : enc (rows2P.map (fun p => (10449682752 : ℕ).testBit (6 * p.1.val + p.2.val))) = M60 := by decide +kernel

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
  (1887,779,0,95),
  (1903,355,1,107),
  (1911,355,1,107),
  (1915,809,1,96),
  (1917,809,1,96),
  (2015,907,0,95),
  (2031,483,2,107),
  (2039,483,2,107),
  (2043,907,0,95),
  (2045,937,4,99),
  (2046,482,2,97),
  (2047,1415,0,95),
  (3039,907,0,95),
  (3055,907,0,95),
  (3063,483,2,107),
  (3067,483,2,107),
  (3069,937,4,99),
  (3070,482,2,97),
  (3071,745,4,104),
  (3551,3213,0,98),
  (3567,483,2,107),
  (3575,1457,2,99),
  (3579,483,2,107),
  (3581,1457,2,99),
  (3582,482,2,97),
  (3583,455,3,95),
  (3807,2699,0,98),
  (3823,2275,2,107),
  (3831,2275,2,107),
  (3835,2699,0,98),
  (3837,3213,0,98),
  (3838,2274,2,97),
  (3839,2265,2,98),
  (3935,2827,0,99),
  (3951,2403,1,107),
  (3959,2403,1,107),
  (3963,2827,0,99),
  (3965,2857,1,96),
  (3966,2402,1,97),
  (3967,3335,0,102),
  (3999,3213,0,98),
  (4015,907,0,95),
  (4023,1457,2,99),
  (4027,907,0,95),
  (4029,3213,0,98),
  (4030,3212,0,97),
  (4031,903,0,95),
  (4063,903,0,95),
  (4079,1421,0,95),
  (4087,455,3,95),
  (4091,745,4,104),
  (4093,933,6,102),
  (4095,2201,0,98)]
def plan (l : List ℕ) : ℕ × ℕ × ℕ :=
  let key := enc (INP2P.map (fun x => l.contains x))
  ((plans.find? (fun v => v.1 == key)).getD (0,0,0,P)).2

def checkRoot (l : List ℕ) : Bool :=
  let r := plan l
  checkPlan l (M2 ^^^ maskOf r.1 INP2P) r.2.1 r.2.2

def ROOTSL : List (List ℕ) := [
  [bigNat_4, bigNat_5, bigNat_6, bigNat_7, bigNat_8, bigNat_10, bigNat_12, bigNat_13, bigNat_14],
  [bigNat_4, bigNat_5, bigNat_6, bigNat_7, bigNat_9, bigNat_10, bigNat_12, bigNat_13, bigNat_14],
  [bigNat_4, bigNat_5, bigNat_6, bigNat_8, bigNat_9, bigNat_10, bigNat_12, bigNat_13, bigNat_14],
  [bigNat_4, bigNat_5, bigNat_7, bigNat_8, bigNat_9, bigNat_10, bigNat_12, bigNat_13, bigNat_14],
  [bigNat_4, bigNat_6, bigNat_7, bigNat_8, bigNat_9, bigNat_10, bigNat_12, bigNat_13, bigNat_14],
  [bigNat_5, bigNat_6, bigNat_7, bigNat_8, bigNat_9, bigNat_10, bigNat_12, bigNat_13, bigNat_14],
  [bigNat_4, bigNat_5, bigNat_6, bigNat_7, bigNat_8, bigNat_9, bigNat_10, bigNat_12, bigNat_13, bigNat_14],
  [bigNat_4, bigNat_5, bigNat_6, bigNat_7, bigNat_8, bigNat_10, bigNat_11, bigNat_12, bigNat_13, bigNat_14],
  [bigNat_4, bigNat_5, bigNat_6, bigNat_7, bigNat_9, bigNat_10, bigNat_11, bigNat_12, bigNat_13, bigNat_14],
  [bigNat_4, bigNat_5, bigNat_6, bigNat_8, bigNat_9, bigNat_10, bigNat_11, bigNat_12, bigNat_13, bigNat_14],
  [bigNat_4, bigNat_5, bigNat_7, bigNat_8, bigNat_9, bigNat_10, bigNat_11, bigNat_12, bigNat_13, bigNat_14],
  [bigNat_4, bigNat_6, bigNat_7, bigNat_8, bigNat_9, bigNat_10, bigNat_11, bigNat_12, bigNat_13, bigNat_14],
  [bigNat_5, bigNat_6, bigNat_7, bigNat_8, bigNat_9, bigNat_10, bigNat_11, bigNat_12, bigNat_13, bigNat_14],
  [bigNat_4, bigNat_5, bigNat_6, bigNat_7, bigNat_8, bigNat_9, bigNat_10, bigNat_11, bigNat_12, bigNat_13, bigNat_14],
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
theorem group0 : ((ROOTSL.drop 0).take 5).all checkRoot = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem group7 : ((ROOTSL.drop 7).take 15).all checkRoot = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem group22 : ((ROOTSL.drop 22).take 15).all checkRoot = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem group37 : ((ROOTSL.drop 37).take 14).all checkRoot = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem group51 : ((ROOTSL.drop 51).take 3).all checkRoot = true := by decide +kernel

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
  (9, 1530142241957161095, 1, 49, 1, 95),
  (9, 3521148103345684488, 1, 400, 1, 97),
  (9, 3517410204699982644, 1, 14, 0, 95),
  (9, 579323130178307471, 1, 196, 0, 95),
  (9, 1448394144738936712, 1, 192, 0, 95),
  (9, 854692559287545887, 1, 328, 1, 97),
  (9, 3651467940643348957, 1, 136, 1, 96),
  (9, 489989242454056920, 1, 81, 0, 95),
  (9, 278896945949891672, 1, 31, 8, 95),
  (9, 3939763852598425895, 1, 47, 4, 95),
  (9, 197148848731667289, 1, 192, 1, 96),
  (9, 3309341895078490010, 1, 12, 0, 95),
  (9, 1916945118298146266, 1, 281, 1, 96),
  (9, 4453383231211786274, 1, 193, 1, 97),
  (9, 101993055927398859, 1, 161, 1, 97),
  (9, 1425168774924527691, 1, 200, 1, 97),
  (9, 2360296170240000867, 1, 23, 0, 95),
  (9, 3706472137849610710, 1, 164, 1, 97),
  (9, 3886469201828742660, 1, 168, 1, 99),
  (10, 4212271329189860336, 1, 410, 0, 95),
  (10, 3939542157130159907, 1, 195, 0, 95),
  (10, 1202154350013606211, 1, 76, 0, 95),
  (10, 2604264386789192458, 1, 238, 0, 95),
  (10, 346869418282981698, 1, 126, 0, 95),
  (10, 2783597231331590749, 1, 410, 0, 95),
  (10, 2626117440288261815, 1, 194, 0, 95),
  (10, 4500415651599095966, 1, 200, 0, 95),
  (10, 3643393540442134640, 1, 498, 1, 107),
  (10, 1385998571935923880, 1, 498, 1, 107),
  (10, 3826280477583220148, 1, 410, 0, 95),
  (10, 3094231546876957358, 1, 194, 0, 95),
  (10, 356843739760403662, 1, 76, 0, 95),
  (10, 1994843005682564817, 1, 238, 3, 95),
  (10, 3493375250133701761, 1, 410, 0, 95),
  (10, 795016226119260444, 1, 194, 0, 95),
  (10, 2669314437430094595, 1, 77, 0, 95),
  (10, 1953022653431078663, 1, 222, 3, 95),
  (10, 4307313703352255750, 1, 238, 3, 95),
  (10, 1999200334534737902, 1, 944, 1, 97),
  (10, 421257474249750659, 1, 444, 3, 95),
  (10, 727383661443967744, 1, 416, 1, 97),
  (10, 1398948166433385535, 1, 476, 3, 95),
  (10, 2601681872754801895, 1, 336, 1, 97),
  (10, 1341674455105385000, 1, 1414, 0, 97),
  (10, 367256299812793770, 1, 194, 0, 95),
  (10, 2241554511123627921, 1, 76, 0, 95),
  (10, 1386269579393003408, 1, 126, 0, 95),
  (10, 2762162239230541137, 1, 410, 0, 95),
  (10, 4504111410256052191, 1, 152, 0, 95),
  (10, 15835781491716229, 1, 194, 0, 95),
  (10, 2389184046461532668, 1, 29, 0, 95),
  (10, 1890133992802550380, 1, 76, 0, 95),
  (10, 3650632378316334725, 1, 410, 0, 95),
  (10, 2019819571829475363, 1, 194, 0, 95),
  (10, 4086017651510642649, 1, 63, 0, 95),
  (10, 3894117783140309514, 1, 76, 0, 95),
  (10, 907719158770715353, 1, 944, 1, 97),
  (10, 2281988112763047071, 1, 474, 0, 95),
  (10, 2588114299957264156, 1, 194, 0, 95),
  (10, 4462412511268098307, 1, 336, 1, 97),
  (10, 3085054978748519583, 1, 417, 1, 95),
  (10, 3830041052552124821, 1, 410, 0, 95),
  (10, 39500511408276503, 1, 152, 0, 95),
  (10, 1913798722719110654, 1, 76, 0, 95),
  (10, 1056776611562149328, 1, 476, 2, 110),
  (10, 3411067661483326415, 1, 492, 2, 110),
  (10, 705053215949775064, 1, 410, 0, 95),
  (10, 824715184838686995, 1, 1414, 0, 97),
  (10, 3122639767419002760, 1, 410, 0, 95),
  (10, 3689586732438550082, 1, 444, 3, 95),
  (10, 3995712919632767167, 1, 195, 0, 95),
  (10, 1258325112516213471, 1, 76, 0, 95),
  (10, 1274093845465639237, 1, 410, 0, 95),
  (10, 3717688958531337419, 1, 194, 0, 95),
  (10, 980301151414783723, 1, 336, 1, 97),
  (10, 2618300417336944878, 1, 238, 3, 95),
  (10, 2465613001370578568, 1, 410, 0, 95),
  (10, 3862558265637083257, 1, 77, 0, 95),
  (10, 687658761349092772, 1, 410, 0, 95),
  (10, 249206608902512647, 1, 195, 0, 95),
  (10, 2123504820213346798, 1, 200, 0, 95),
  (10, 1266482709056385472, 1, 498, 1, 107),
  (10, 3620773758977562559, 1, 498, 1, 107),
  (10, 804993836956273871, 1, 1414, 0, 97),
  (10, 1933296973346525263, 1, 140, 0, 95),
  (10, 3807595184657359414, 1, 76, 0, 95),
  (10, 2952310252926734901, 1, 127, 0, 95),
  (10, 3842583637058429487, 1, 410, 0, 95),
  (10, 4409790045269431763, 1, 194, 0, 95),
  (10, 1672402238152878067, 1, 76, 0, 95),
  (10, 1178490121111114743, 1, 410, 0, 95),
  (10, 2674795836152807150, 1, 194, 0, 95),
  (10, 4549094047463641301, 1, 98, 0, 95),
  (10, 1575407294958414609, 1, 126, 0, 95),
  (10, 200927523155280668, 1, 409, 0, 95),
  (10, 1119674382338273866, 1, 152, 0, 95),
  (10, 2993972593649108017, 1, 76, 0, 95),
  (10, 2138687661918483504, 1, 125, 0, 95),
  (10, 4409358172281435478, 1, 1411, 0, 97),
  (10, 3778314068706007849, 1, 416, 1, 97),
  (10, 1040926261589454153, 1, 336, 1, 97),
  (10, 884404778662677866, 1, 409, 0, 95),
  (10, 3937544686534198907, 1, 152, 0, 95),
  (10, 2697425818181860972, 1, 497, 1, 107),
  (10, 1069059776028112595, 1, 1047, 0, 97),
  (10, 4096250308129947729, 1, 134, 0, 95),
  (10, 1358862501013394033, 1, 70, 0, 95),
  (10, 1275803697666137327, 1, 405, 0, 95),
  (10, 4059975167316734824, 1, 85, 0, 95),
  (10, 1322587360200181128, 1, 37, 0, 95),
  (10, 2150564070803638043, 1, 405, 0, 95),
  (10, 3296799643520870099, 1, 193, 0, 95),
  (10, 559411836404316403, 1, 70, 0, 95),
  (10, 1186899016017715788, 1, 405, 0, 95),
  (10, 2207648328228130240, 1, 397, 0, 95),
  (10, 1619557279690431881, 1, 77, 0, 95),
  (10, 1945029925676151093, 1, 1039, 0, 97),
  (10, 3901268120991498054, 1, 14, 0, 95),
  (10, 3573174460279092812, 1, 397, 0, 95),
  (10, 1568982177834189043, 1, 140, 0, 95),
  (10, 2415620437139154248, 1, 913, 1, 97),
  (10, 4235950684953726424, 1, 145, 1, 95),
  (10, 1124428488890596115, 1, 914, 2, 97),
  (10, 4609666738366106613, 1, 146, 2, 95),
  (10, 1452911351991747327, 1, 30, 3, 95),
  (10, 2986090716533854167, 1, 128, 0, 95),
  (10, 4405307159655360939, 1, 832, 1, 96),
  (10, 4278780875789286223, 1, 392, 1, 96),
  (10, 1185671699522461010, 1, 920, 1, 97),
  (10, 2681109843728800376, 1, 152, 1, 95),
  (10, 2122482448818684914, 1, 557, 1, 96),
  (10, 1936212118822126022, 1, 161, 0, 95),
  (10, 717611398676670518, 1, 558, 5, 96),
  (10, 2858305833476431872, 1, 46, 0, 95),
  (10, 4033996154421184190, 1, 557, 1, 96),
  (10, 3453196303558176467, 1, 45, 0, 95),
  (10, 391285005106827656, 1, 557, 1, 96),
  (10, 2599022309958104583, 1, 45, 0, 95),
  (10, 80506806173348999, 1, 561, 1, 96),
  (10, 3319307474304357675, 1, 396, 0, 95),
  (10, 1115592692525124076, 2, 0, 0, 0),
  (10, 4188378488864986916, 1, 392, 0, 95),
  (10, 3594676903413596091, 1, 912, 1, 97),
  (10, 3264938792767956091, 1, 397, 0, 95),
  (10, 2310288761160668126, 1, 333, 0, 95),
  (10, 3608104378679041968, 1, 97, 0, 95),
  (10, 712535709872328926, 1, 1347, 0, 97),
  (10, 1838963112976319209, 1, 70, 0, 95),
  (10, 3696437028760746119, 1, 333, 0, 95),
  (10, 2798861670782587080, 1, 76, 0, 95),
  (10, 975873100036251064, 1, 333, 0, 95),
  (10, 3455552926166183124, 1, 76, 0, 95),
  (10, 3479197545793876685, 1, 856, 1, 97),
  (10, 171430145085405087, 1, 336, 1, 97),
  (10, 2546988063439534827, 1, 354, 0, 95),
  (10, 1022460422932191726, 1, 97, 0, 95),
  (10, 4495698195758102661, 1, 45, 0, 95),
  (10, 502222667825731031, 1, 336, 1, 97),
  (10, 3325243494101069553, 1, 205, 0, 95),
  (10, 4378868481590658131, 1, 1219, 0, 97),
  (10, 3172241267314511444, 1, 205, 0, 95),
  (10, 1188923351730664310, 1, 205, 0, 95),
  (10, 834637656281459053, 1, 728, 1, 97),
  (10, 3110796830535869719, 1, 226, 0, 95),
  (10, 541543469873908828, 1, 720, 1, 97),
  (10, 972618022716550305, 1, 1219, 0, 97),
  (10, 3359486924079833903, 1, 205, 0, 95),
  (10, 1486278408519167552, 1, 728, 1, 97),
  (10, 4207880854565469845, 1, 525, 0, 97),
  (10, 1581493472850772089, 1, 1219, 0, 97),
  (10, 2098412324040874969, 1, 465, 1, 97),
  (10, 329271058338152210, 1, 466, 2, 97),
  (10, 3429916321589883858, 1, 301, 1, 96),
  (10, 1945860871528016125, 1, 472, 1, 97),
  (10, 766473082546079975, 1, 472, 1, 97),
  (10, 3877201508861670025, 1, 301, 1, 96),
  (10, 3613371342062287770, 1, 472, 1, 97),
  (10, 3747330513668045860, 1, 856, 5, 97),
  (10, 3510597729307508861, 1, 707, 0, 97),
  (10, 4561536074305984806, 1, 707, 0, 97),
  (10, 620707648966664525, 1, 589, 0, 97),
  (10, 2868105067722022875, 1, 589, 0, 97),
  (10, 361797923933851481, 1, 707, 0, 97),
  (10, 2952267580855879204, 1, 856, 5, 97),
  (10, 1556412885995461444, 1, 810, 5, 100),
  (10, 1337222731504504119, 1, 205, 0, 95),
  (10, 1622015741327967210, 1, 472, 1, 97),
  (10, 629978609181921014, 1, 205, 0, 95),
  (10, 3146768457573009188, 1, 707, 0, 97),
  (10, 2927578303082051863, 1, 301, 1, 96),
  (10, 1531723608221634103, 1, 472, 1, 97),
  (10, 4131212526726914468, 1, 205, 0, 95),
  (10, 1615886121355490432, 1, 205, 0, 95),
  (10, 4533577929642290074, 1, 707, 0, 97),
  (10, 932860918126267754, 1, 205, 0, 95),
  (10, 3749713096621451885, 1, 464, 1, 97),
  (10, 623090231920070550, 1, 517, 0, 97),
  (10, 364180506887257506, 1, 464, 1, 97),
  (10, 3149151040526415213, 1, 464, 1, 97),
  (10, 965774220937948676, 1, 525, 0, 97),
  (10, 1283188413016110678, 1, 269, 0, 97),
  (10, 3769559659103419875, 1, 592, 1, 97),
  (10, 1821671949390707469, 1, 209, 1, 95),
  (10, 3444401479724549005, 1, 525, 0, 97),
  (10, 4432402937554178823, 1, 45, 0, 95),
  (10, 420856916790233354, 1, 222, 3, 95),
  (10, 1431825923701598881, 1, 237, 0, 95),
  (10, 745635261806944642, 1, 264, 1, 96),
  (10, 1834191326616974487, 1, 288, 1, 96),
  (10, 4433679076889010961, 1, 45, 0, 95),
  (10, 1306050724491058460, 1, 30, 3, 95),
  (10, 723739225734580094, 1, 30, 3, 95),
  (10, 4349297166018907356, 1, 45, 0, 95),
  (10, 1573346313888684452, 1, 12, 0, 95),
  (10, 2815123157373930967, 1, 45, 0, 95),
  (10, 3465817321058476546, 1, 46, 0, 95),
  (10, 1063091418516219398, 1, 289, 1, 96),
  (10, 3592700859498388814, 1, 269, 0, 97),
  (10, 3877493869321851905, 1, 464, 2, 97),
  (10, 790560567139506036, 1, 269, 0, 97),
  (10, 1349061181344953636, 1, 173, 1, 96),
  (10, 1083239612278516969, 1, 14, 0, 95),
  (10, 3503708236545513488, 1, 209, 2, 97),
  (10, 1617086666109412858, 1, 161, 1, 96),
  (10, 331182480195896738, 1, 134, 2, 96),
  (10, 3333073016787042394, 1, 208, 1, 97),
  (10, 205444664389089893, 1, 161, 1, 96),
  (10, 2408550873552790587, 1, 97, 0, 95),
  (10, 4018646399678137230, 1, 208, 1, 97),
  (10, 94464549025533589, 1, 97, 0, 95),
  (10, 3310295872592503676, 1, 208, 1, 97),
  (10, 1298098772670396194, 1, 76, 0, 95),
  (10, 3394458385726360005, 1, 76, 0, 95),
  (10, 1700464175585771800, 1, 70, 0, 95),
  (10, 2711433182497137327, 1, 97, 0, 95),
  (10, 3027808763741409033, 1, 46, 0, 95),
  (10, 1741904577827892913, 1, 45, 0, 95),
  (10, 1055751299336972250, 1, 45, 0, 95),
  (10, 4551973891676574908, 1, 97, 0, 95),
  (10, 1922875272207710528, 1, 430, 9, 96),
  (10, 1423416342231937018, 1, 46, 0, 95),
  (10, 4175195922148571932, 1, 429, 1, 96),
  (10, 4265961094956602106, 1, 45, 0, 95),
  (10, 2357375252621069249, 1, 525, 0, 97),
  (10, 1614706276367573883, 1, 268, 1, 96),
  (10, 614173634335482130, 1, 45, 0, 95),
  (10, 1270864889719078174, 1, 161, 1, 96),
  (10, 1140423245098038449, 1, 303, 8, 96),
  (10, 1207926287299857957, 1, 45, 0, 95),
  (10, 2656892311978888680, 1, 296, 1, 96),
  (10, 3449458404912474623, 1, 45, 0, 95),
  (10, 3634422166221562458, 1, 269, 0, 97),
  (10, 3902602851469631991, 1, 269, 0, 97),
  (10, 4402864917468089813, 1, 13, 0, 95),
  (10, 4008524214475468487, 1, 30, 3, 95),
  (10, 223862837105685637, 1, 45, 0, 95),
  (10, 925631723323432431, 1, 525, 0, 97),
  (10, 2427570613826048732, 1, 44, 0, 95),
  (10, 2010289025642260928, 1, 208, 1, 97),
  (10, 2278161704308926516, 1, 912, 1, 97),
  (10, 2605179495724005523, 1, 82, 2, 95),
  (10, 3311355445624403868, 1, 268, 1, 96),
  (10, 267575884690953132, 1, 208, 1, 97),
  (10, 1150492431816646629, 1, 400, 1, 96),
  (10, 1350137337944282344, 1, 432, 1, 97),
  (10, 3761507845593176983, 1, 172, 0, 95),
  (10, 174443615098020782, 1, 176, 1, 97),
  (10, 1730727577586799380, 1, 269, 0, 97),
  (10, 3858133759618750492, 1, 14, 0, 95),
  (10, 1739540213067590720, 1, 408, 5, 97),
  (10, 1808875504144717736, 1, 159, 8, 96),
  (10, 3631913755162677211, 1, 12, 0, 95),
  (10, 1105628787302564381, 1, 525, 0, 97),
  (10, 4426122857481394095, 1, 208, 2, 95),
  (10, 4195621995965540116, 1, 396, 0, 95),
  (10, 448017996250101500, 1, 12, 0, 95),
  (10, 1331120728446210666, 1, 42, 0, 95),
  (10, 4487366068113258990, 1, 525, 0, 97),
  (10, 2548198478045837761, 1, 296, 1, 96),
  (10, 1026139855641156875, 1, 70, 0, 95),
  (10, 1273275361071042274, 1, 17, 0, 95),
  (10, 529746856632454257, 1, 269, 1, 96),
  (10, 4072308722864868422, 1, 13, 0, 95),
  (10, 2175007969047968063, 1, 78, 0, 95),
  (10, 2775147966711410441, 1, 238, 3, 95),
  (10, 3786116973622775968, 1, 125, 0, 95),
  (10, 3099926311728121729, 1, 122, 0, 95),
  (10, 4188482376538151574, 1, 117, 0, 95),
  (10, 3660341774412235547, 1, 111, 0, 95),
  (10, 3078030275655757181, 1, 78, 0, 95),
  (10, 2367209486957646475, 1, 61, 0, 95),
  (10, 2112683222618305734, 1, 122, 0, 95),
  (10, 4200889091649761838, 1, 61, 0, 95),
  (10, 1792569413145513455, 1, 333, 1, 96),
  (10, 3319347705995766296, 1, 102, 0, 95),
  (10, 221731958385044236, 1, 269, 0, 97),
  (10, 840676370981936353, 1, 110, 0, 95),
  (10, 190670716474325264, 1, 112, 0, 95),
  (10, 1244295703963913842, 1, 76, 0, 95),
  (10, 37668489687767155, 1, 74, 0, 95),
  (10, 2666036592531307868, 1, 70, 0, 95),
  (10, 4587910071336513277, 1, 15, 0, 95),
  (10, 907878558330923624, 1, 6, 0, 95),
  (10, 408286136342242929, 1, 13, 0, 95),
  (10, 693079146165706020, 1, 29, 0, 95),
  (10, 2696382739536313435, 1, 63, 0, 95),
  (10, 1835509782564914077, 1, 61, 0, 95),
  (10, 1655325884504860175, 1, 44, 0, 95),
  (10, 192862097827750119, 1, 350, 9, 96),
  (10, 3206795064966798766, 1, 349, 1, 96),
  (10, 1579010365427828112, 1, 346, 9, 96),
  (10, 3470132455130720904, 1, 341, 1, 96),
  (10, 429561400106616820, 1, 334, 9, 96),
  (10, 2012589989989288789, 1, 31, 0, 95),
  (10, 2421046049157643008, 1, 46, 0, 95),
  (10, 718188128313486106, 1, 46, 0, 95),
  (10, 3354081804415564745, 1, 78, 0, 95),
  (10, 2058780541732690570, 1, 234, 3, 95),
  (10, 571772450751041207, 1, 86, 0, 95),
  (10, 1135581217847376099, 1, 158, 3, 95),
  (10, 4270602063192313757, 1, 294, 2, 96),
  (10, 3157998872858041342, 1, 62, 0, 95),
  (10, 1556200001010922930, 1, 175, 9, 96),
  (10, 4528825147372210108, 1, 470, 2, 110),
  (10, 2946949417374332314, 1, 70, 0, 95),
  (10, 2271430178865999348, 1, 486, 2, 110),
  (10, 2935607437190736284, 1, 497, 1, 107),
  (10, 616974240248010640, 1, 97, 0, 95),
  (10, 678212468684525524, 1, 497, 1, 107),
  (10, 3378412723621788883, 1, 113, 0, 95),
  (10, 3471224137786162389, 1, 73, 1, 95),
  (10, 3445909377983345617, 1, 74, 2, 95),
  (10, 3509624569351227405, 1, 64, 0, 95),
  (10, 4553715606773789394, 1, 456, 1, 97),
  (10, 884625426001202510, 1, 198, 0, 95),
  (10, 4008501981412700809, 1, 200, 1, 97),
  (10, 4366174171906127449, 1, 81, 0, 95),
  (10, 3451097102373813043, 1, 22, 0, 95),
  (10, 2044531179463947369, 1, 21, 0, 95),
  (10, 1115720136399791731, 1, 270, 2, 96),
  (10, 4334881934172168179, 2, 0, 0, 0),
  (10, 4051017294369763142, 1, 49, 0, 95),
  (10, 1691651925883236699, 1, 38, 0, 95),
  (10, 3742848298529626497, 1, 38, 0, 95),
  (10, 171259045422695710, 1, 14, 2, 95),
  (10, 3268565267260091063, 1, 296, 1, 97),
  (10, 173348315713553447, 1, 49, 0, 95),
  (10, 4556967258981992694, 1, 360, 1, 97),
  (10, 3988751556217992909, 1, 517, 0, 97),
  (10, 2887570415550855005, 1, 232, 1, 97),
  (10, 1321208535078606298, 1, 101, 0, 95),
  (10, 446666471056659859, 1, 69, 0, 95),
  (10, 1097360634741205438, 1, 70, 0, 95),
  (10, 3618342644148098311, 1, 100, 0, 95),
  (10, 3667478022566952351, 1, 112, 0, 95),
  (10, 4220702223349180643, 1, 100, 0, 95),
  (10, 2005131167967652735, 1, 100, 0, 95),
  (10, 3807060603091204494, 1, 296, 1, 97),
  (10, 3152692602430386227, 1, 145, 1, 96),
  (10, 4163661609341751754, 1, 134, 2, 96),
  (10, 3477470947447097515, 1, 134, 2, 96),
  (10, 2553828744101775987, 1, 168, 1, 97),
  (10, 4037886410131211333, 1, 145, 1, 96),
  (10, 3455574911374732967, 1, 168, 1, 97),
  (10, 4142519782883084753, 1, 293, 0, 97),
  (10, 2719297324507417220, 1, 100, 0, 95),
  (10, 4050316684430706914, 1, 49, 0, 95),
  (10, 2654461989570289154, 1, 168, 1, 97),
  (10, 2738624502704145483, 1, 38, 0, 95),
  (10, 1044630292563557278, 1, 38, 0, 95),
  (10, 2055599299474922805, 1, 49, 0, 95),
  (10, 2605271165631095113, 1, 38, 0, 95),
  (10, 3616240172542460640, 1, 49, 0, 95),
  (10, 2930049510647806401, 1, 100, 0, 95),
  (10, 2908153474575441853, 1, 14, 2, 95),
  (10, 1937996474223073097, 1, 49, 0, 95),
  (10, 387851387787404879, 1, 38, 0, 95),
  (10, 1038545551471950458, 1, 145, 1, 96),
  (10, 3138319864524246491, 1, 168, 1, 97),
  (10, 4273367853575201619, 1, 281, 1, 96),
  (10, 1778410207935566321, 1, 272, 1, 96),
  (10, 2660482241238162240, 1, 104, 1, 97),
  (10, 2426602827753109231, 1, 49, 0, 95),
  (10, 4468643931728479166, 1, 49, 0, 95),
  (10, 2625490910354296627, 1, 104, 1, 97),
  (10, 4107289521048572287, 1, 134, 2, 96),
  (10, 1747924152562045844, 1, 145, 1, 96),
  (10, 3799120525208435642, 1, 96, 0, 95),
  (10, 229620542392362592, 1, 17, 0, 95),
  (10, 3511847138053542112, 1, 14, 2, 95),
  (10, 1808989217209385210, 1, 70, 2, 96),
  (10, 298844239522644, 1, 168, 1, 97),
  (10, 3205418939757044817, 1, 42, 2, 95),
  (10, 884083676037877780, 1, 134, 2, 96),
  (10, 1334236076006650895, 1, 152, 1, 97),
  (10, 599518426296416515, 1, 88, 1, 97),
  (10, 2708340161793764520, 1, 36, 0, 95),
  (10, 2300505902110071521, 1, 198, 0, 95),
  (10, 1888903740652375242, 1, 146, 4, 96),
  (10, 14814628227401700, 1, 464, 1, 99),
  (10, 573798352844406891, 1, 293, 0, 97),
  (10, 3875590615729738194, 1, 102, 0, 95),
  (10, 1068582402133242333, 1, 55, 0, 95),
  (10, 1251041434459749248, 1, 326, 2, 96),
  (10, 2714161105473316016, 1, 133, 1, 96),
  (10, 1835629529389172656, 1, 329, 1, 96),
  (10, 2048679781083585902, 1, 70, 0, 95),
  (10, 4020666379656593963, 1, 54, 0, 95),
  (10, 1896995224298489153, 1, 57, 0, 95),
  (10, 2584919120116931312, 1, 54, 0, 95),
  (10, 1576414119094649308, 1, 21, 0, 95),
  (10, 3993428730215208301, 1, 137, 1, 96),
  (10, 1033741160871436991, 1, 52, 0, 95),
  (10, 3127275419863946813, 1, 210, 2, 95),
  (10, 1409759929505771806, 1, 44, 0, 95),
  (10, 2808729871309465401, 1, 208, 1, 97),
  (10, 3764050979426948893, 1, 113, 0, 95),
  (10, 71342064192911705, 1, 168, 1, 97),
  (10, 661792516502355544, 1, 904, 1, 97),
  (10, 706512689336644519, 1, 204, 1, 95),
  (10, 1414690143425184729, 1, 266, 2, 96),
  (10, 166946734888957949, 1, 292, 1, 96),
  (10, 1734845420526584744, 1, 200, 1, 97),
  (10, 1575583703897273760, 1, 392, 1, 96),
  (10, 981882118445882935, 1, 206, 3, 95),
  (10, 3313539363429065760, 1, 276, 1, 96),
  (10, 2201951007550907044, 1, 200, 1, 97),
  (10, 1531770054157585293, 1, 196, 0, 95),
  (10, 2400841068718214534, 1, 388, 1, 96),
  (10, 1142966654169192490, 1, 424, 1, 97),
  (10, 400170464067357041, 1, 196, 0, 95),
  (10, 1547616374775317657, 1, 168, 1, 97),
  (10, 876445946998330229, 1, 232, 1, 97),
  (10, 3674101765191324650, 1, 232, 1, 97),
  (10, 3789922819218564141, 1, 105, 1, 95),
  (10, 483012884450802738, 1, 313, 1, 100),
  (10, 2815884438247616193, 1, 148, 1, 96),
  (10, 4106075984227063066, 1, 21, 0, 95),
  (10, 3005469924125094499, 1, 41, 1, 95),
  (10, 2143213089719090582, 1, 104, 1, 97),
  (10, 569837832474296867, 1, 396, 5, 97),
  (10, 363460980360304460, 1, 159, 8, 96),
  (10, 2944136743662964157, 1, 31, 8, 95),
  (10, 490624284162154134, 1, 460, 1, 97),
  (10, 2408096860468797652, 1, 105, 0, 95),
  (10, 2070537734808359581, 1, 98, 0, 95),
  (10, 1546341973362124906, 1, 409, 1, 107),
  (10, 328346172973825271, 1, 57, 0, 95),
  (10, 2934469454610539025, 1, 57, 0, 95),
  (10, 1848681015720852306, 1, 63, 0, 95),
  (10, 327765069420558689, 1, 175, 9, 96),
  (10, 2258379273343957982, 1, 145, 1, 96),
  (10, 793285883456677946, 1, 164, 1, 97),
  (10, 2491603002522357074, 1, 148, 1, 97),
  (10, 2226225651439828092, 1, 84, 1, 97),
  (10, 1487379206696876060, 1, 84, 1, 97),
  (10, 648326601547900581, 1, 31, 4, 95),
  (10, 1517397616108529822, 1, 96, 1, 96),
  (10, 3747507012747911671, 1, 472, 1, 107),
  (10, 2753152335895068008, 1, 208, 1, 97),
  (10, 1490112044241700911, 1, 488, 1, 107),
  (10, 15764528778514312, 1, 168, 1, 97),
  (10, 2266445417203049673, 1, 394, 0, 95),
  (10, 2825429141820054864, 1, 523, 0, 97),
  (10, 3071088575319007888, 1, 43, 0, 95),
  (10, 4437548299847960524, 1, 76, 0, 95),
  (10, 333700768202454192, 1, 98, 0, 95),
  (10, 1396031348794605572, 1, 497, 1, 107),
  (10, 2876106388180558213, 1, 208, 1, 97),
  (10, 3750322398715782659, 1, 497, 1, 107),
  (10, 2880797854682538384, 1, 456, 1, 97),
  (10, 1049311178430253579, 1, 198, 0, 95),
  (10, 3584505005555166772, 1, 200, 1, 97),
  (10, 1416463933059631901, 1, 456, 1, 97),
  (10, 1054498902820721005, 1, 332, 1, 97),
  (10, 3906739744757532508, 1, 407, 1, 96),
  (10, 813801380165379368, 1, 23, 0, 95),
  (10, 1678261277006844496, 1, 263, 0, 97),
  (10, 4448154735051447850, 1, 119, 0, 95),
  (10, 1329123418273253374, 1, 150, 1, 96),
  (10, 675302442774831959, 1, 104, 1, 97),
  (10, 1402408881015108891, 1, 175, 1, 97),
  (10, 2200423982805853166, 1, 198, 0, 95),
  (10, 3025681347626793940, 1, 449, 1, 97),
  (10, 3584665072243799131, 1, 353, 0, 97),
  (10, 37791739633461398, 1, 105, 0, 95),
  (10, 32716050829119806, 1, 71, 0, 95),
  (10, 3699048822547449011, 1, 70, 0, 95),
  (10, 3766087233497562904, 1, 54, 0, 95),
  (10, 4566739751414370682, 1, 15, 0, 95),
  (10, 1447708434636176206, 1, 15, 0, 95),
  (10, 219133971152974001, 1, 137, 1, 96),
  (10, 2328920071604624904, 1, 54, 0, 95),
  (10, 2420747645172405776, 1, 164, 1, 97),
  (10, 666490193072296858, 1, 67, 0, 95),
  (10, 3138499876530811913, 1, 50, 0, 95),
  (10, 19468559752617437, 1, 84, 1, 97),
  (10, 901576545188405884, 1, 456, 1, 97),
  (10, 2285817634626351849, 1, 353, 0, 97),
  (10, 1214207679416951666, 1, 472, 1, 107),
  (10, 634750515120465829, 1, 208, 1, 97),
  (10, 3568498729338128753, 1, 488, 1, 107),
  (10, 2509048726431299980, 1, 168, 1, 97),
  (10, 4434226249511377066, 1, 313, 5, 96),
  (10, 2176831281005166306, 1, 75, 0, 95),
  (10, 455949725645119391, 1, 467, 2, 110),
  (10, 3087679744532277708, 1, 67, 0, 95),
  (10, 2810240775566296478, 1, 483, 2, 110),
  (10, 2437461430907494083, 1, 456, 1, 97),
  (10, 3153012623329498193, 1, 7, 0, 95),
  (10, 1092387131368184404, 1, 200, 1, 97),
  (10, 947060858877041241, 1, 388, 0, 95),
  (10, 2144323442587024749, 1, 23, 0, 95),
  (10, 3404334583663971849, 1, 23, 0, 95),
  (10, 2362170370289315638, 1, 456, 1, 97),
  (10, 3732805779913098946, 1, 407, 9, 96),
  (10, 464540825093499948, 1, 23, 0, 95),
  (10, 954701911894607589, 1, 232, 1, 97),
  (10, 903886394809122318, 1, 111, 3, 95),
  (10, 4418479110281046743, 1, 150, 1, 96),
  (10, 4179555647338983154, 1, 104, 1, 97),
  (10, 1603576898565260118, 1, 456, 1, 97),
  (10, 2162560623182265309, 1, 390, 5, 97),
  (10, 958316597723451294, 1, 198, 0, 95),
  (10, 1783573962544392068, 1, 464, 1, 99),
  (10, 2342557687161397259, 1, 390, 5, 97),
  (10, 3521049474871903636, 1, 71, 0, 95),
  (10, 3708855787213886848, 1, 71, 0, 95),
  (10, 112124501726900428, 1, 39, 0, 95),
  (10, 4554888484551208724, 1, 7, 0, 95),
  (10, 1022471411172045150, 1, 119, 3, 95),
  (10, 4537064126643969575, 1, 39, 0, 95),
  (10, 1658793181316171091, 1, 7, 0, 95),
  (10, 327660584200620369, 1, 164, 1, 97),
  (10, 1222610618320585429, 1, 164, 1, 97),
  (10, 907453740784221122, 1, 67, 0, 95),
  (10, 9129048844844207, 1, 19, 0, 95),
  (10, 3523721764316768632, 1, 84, 1, 97),
  (10, 2877882394347617633, 1, 189, 5, 100),
  (10, 620487425841406873, 1, 52, 0, 95),
  (11, 4470853520634562561, 1, 1434, 0, 95),
  (11, 3689621715423603273, 1, 408, 0, 95),
  (11, 1473486618374588017, 1, 494, 0, 95),
  (11, 3357051670090815165, 1, 1434, 0, 95),
  (11, 1657297860574285985, 1, 408, 0, 95),
  (11, 980738851921401441, 1, 1010, 1, 107),
  (11, 1357644661134660203, 1, 1434, 0, 95),
  (11, 3367242385452575032, 1, 408, 0, 95),
  (11, 3229493973499987618, 1, 478, 3, 95),
  (11, 3521777696673004278, 1, 1434, 0, 95),
  (11, 1776929958460035998, 1, 408, 0, 95),
  (11, 1639181546507448584, 1, 478, 3, 95),
  (11, 3686816914635366516, 1, 956, 3, 95),
  (11, 1170252422824765007, 1, 3504, 6, 97),
  (11, 3996503227804322000, 1, 928, 1, 97),
  (11, 249329740790075308, 1, 1434, 0, 95),
  (11, 2899066790166543714, 1, 1926, 0, 97),
  (11, 2115668963653772308, 1, 929, 1, 97),
  (11, 4511219885032144899, 1, 494, 0, 95),
  (11, 3417259294674379185, 1, 1434, 0, 95),
  (11, 241062534958256779, 1, 408, 0, 95),
  (11, 3212219819016317947, 1, 408, 0, 95),
  (11, 4504111410256052191, 1, 416, 1, 97),
  (11, 2905069633727668794, 1, 986, 1, 96),
  (11, 175627731586804270, 1, 451, 1, 96),
  (11, 2628503340259320470, 1, 1434, 0, 95),
  (11, 330788117426171719, 1, 408, 0, 95),
  (11, 2994795216195583734, 1, 316, 3, 95),
  (11, 2648383328814319340, 1, 1434, 0, 95),
  (11, 2997748988856584651, 1, 986, 0, 95),
  (11, 1343514230284549626, 1, 3504, 6, 97),
  (11, 3307435302025540135, 1, 928, 1, 97),
  (11, 3419790272393278917, 1, 1434, 0, 95),
  (11, 2481012734054894644, 1, 408, 0, 95),
  (11, 1804453725402010100, 1, 988, 2, 110),
  (11, 994566850041570623, 1, 1434, 0, 95),
  (11, 1692689102803696492, 1, 1926, 0, 97),
  (11, 3975245851438493109, 1, 956, 3, 95),
  (11, 365877927236927605, 1, 1434, 0, 95),
  (11, 4284932164607448593, 1, 408, 0, 95),
  (11, 1733599250425816363, 1, 1434, 0, 95),
  (11, 4204751783486291438, 1, 928, 1, 97),
  (11, 4067003371533704024, 1, 478, 3, 95),
  (11, 2788030142532962332, 1, 956, 3, 95),
  (11, 3147480573273604966, 1, 1434, 0, 95),
  (11, 3097716455701917816, 1, 408, 0, 95),
  (11, 719338733531965029, 1, 1434, 0, 95),
  (11, 2009309314074036445, 1, 408, 0, 95),
  (11, 1332750305421151901, 1, 1010, 1, 107),
  (11, 758563847491027189, 1, 1434, 0, 95),
  (11, 1019584293423517105, 1, 1926, 0, 97),
  (11, 1925815106528106833, 1, 928, 1, 97),
  (11, 4321366027906479424, 1, 1010, 1, 107),
  (11, 4083462013831471514, 1, 1434, 0, 95),
  (11, 2255954208083249075, 1, 1434, 0, 95),
  (11, 3976891629386048098, 1, 408, 0, 95),
  (11, 2029212709728072266, 1, 986, 1, 96),
  (11, 2585281571045699038, 1, 1434, 0, 95),
  (11, 3853273092424196905, 1, 450, 0, 95),
  (11, 3715524680471609491, 1, 494, 0, 95),
  (11, 3810080107069452485, 1, 1433, 0, 95),
  (11, 2823112170862035311, 1, 408, 0, 95),
  (11, 606977073813020055, 1, 493, 0, 95),
  (11, 2279836093776870748, 1, 1923, 0, 97),
  (11, 4272403537999666066, 1, 928, 1, 97),
  (11, 3577972221346391597, 1, 1433, 0, 95),
  (11, 3073079321694658024, 1, 408, 0, 95),
  (11, 2396520313041773480, 1, 1009, 1, 107),
  (11, 1974399307281694016, 1, 408, 0, 95),
  (11, 2609438797134914057, 1, 1559, 0, 97),
  (11, 2608153775178537832, 1, 390, 0, 95),
  (11, 655416468556419396, 1, 1429, 0, 95),
  (11, 2880736089666703619, 1, 389, 0, 95),
  (11, 602115708048551196, 1, 1429, 0, 95),
  (11, 3763231165114133780, 1, 404, 0, 95),
  (11, 1815552245456157948, 1, 981, 1, 96),
  (11, 1363916478662819169, 1, 1429, 0, 95),
  (11, 1581256878312257621, 1, 1421, 0, 95),
  (11, 3514145584227833791, 1, 269, 0, 95),
  (11, 4074541075965043289, 1, 1551, 0, 97),
  (11, 1920927874046359967, 1, 270, 0, 95),
  (11, 2356457850640872943, 1, 1421, 0, 95),
  (11, 9442110556235479, 1, 396, 0, 95),
  (11, 1354436115553303592, 1, 412, 0, 95),
  (11, 1109711209143593486, 1, 3473, 2, 97),
  (11, 1599522463484824746, 1, 401, 1, 95),
  (11, 3586070180023873535, 1, 3474, 2, 97),
  (11, 1574207703682007974, 1, 402, 2, 95),
  (11, 1651213356130373208, 1, 1054, 3, 95),
  (11, 1637922895049889762, 2, 0, 0, 0),
  (11, 3790106961103860060, 1, 3480, 6, 97),
  (11, 4481631881284214040, 1, 408, 1, 95),
  (11, 1786959518797460668, 1, 428, 0, 95),
  (11, 4063738111756680039, 1, 3117, 6, 100),
  (11, 2494472497604789806, 1, 417, 0, 95),
  (11, 545834537376632002, 1, 3118, 5, 100),
  (11, 1579395428072475400, 1, 46, 0, 95),
  (11, 2707673667714535602, 1, 3117, 6, 100),
  (11, 172829505162609726, 1, 45, 0, 95),
  (11, 687635454196544983, 1, 3117, 6, 100),
  (11, 101040573255415414, 1, 424, 0, 95),
  (11, 3077149200406118342, 1, 2609, 1, 96),
  (11, 2463180259870830536, 2, 0, 0, 0),
  (11, 328212010726603801, 1, 1421, 0, 95),
  (11, 26398576624560600, 1, 1357, 0, 95),
  (11, 2179315620068425499, 1, 353, 0, 95),
  (11, 2308109417925626773, 1, 1859, 0, 97),
  (11, 4431636270009286903, 1, 326, 0, 95),
  (11, 4150826682170458248, 1, 1357, 0, 95),
  (11, 1871146624228288854, 1, 332, 0, 95),
  (11, 3993261269854553793, 1, 1357, 0, 95),
  (11, 230951963248439880, 1, 332, 0, 95),
  (11, 2097725404367770728, 1, 3416, 6, 97),
  (11, 1396863592958753420, 1, 848, 1, 97),
  (11, 642193546053525581, 1, 1378, 0, 95),
  (11, 2913332659839603651, 1, 353, 0, 95),
  (11, 2062301237631715743, 1, 332, 0, 95),
  (11, 4110209622073233580, 1, 1229, 0, 95),
  (11, 2764413319945996785, 1, 225, 0, 95),
  (11, 353944067818595224, 1, 1731, 0, 97),
  (11, 3415107483630542364, 1, 198, 0, 95),
  (11, 3331449749051159172, 1, 1229, 0, 95),
  (11, 1403102878467550670, 1, 204, 0, 95),
  (11, 4213427129720037825, 1, 1229, 0, 95),
  (11, 1012381581088285216, 1, 204, 0, 95),
  (11, 1010114485331992135, 1, 3288, 6, 97),
  (11, 898887974369911907, 1, 720, 1, 97),
  (11, 203161305078519578, 1, 1250, 0, 95),
  (11, 2528835055354800740, 1, 225, 0, 95),
  (11, 2741164365756917962, 1, 460, 0, 95),
  (11, 3341304363420360340, 1, 478, 3, 95),
  (11, 4352273370331725867, 1, 493, 0, 95),
  (11, 3666082708437071628, 1, 460, 0, 95),
  (11, 142952754819713626, 1, 481, 0, 95),
  (11, 2742440505091750100, 1, 481, 0, 95),
  (11, 4226498171121185446, 1, 398, 0, 95),
  (11, 3644186672364707080, 1, 286, 3, 95),
  (11, 2933365883666596374, 1, 460, 0, 95),
  (11, 2534664744959383812, 1, 460, 0, 95),
  (11, 4493793760518811438, 1, 768, 1, 96),
  (11, 4033747751332036396, 1, 720, 1, 97),
  (11, 2264606485629313637, 1, 452, 0, 95),
  (11, 2678839619327255633, 1, 456, 0, 95),
  (11, 155359469931323890, 1, 332, 0, 95),
  (11, 2358725809854463354, 1, 720, 1, 97),
  (11, 3881196298819177552, 1, 452, 0, 95),
  (11, 1262545834577374808, 1, 1229, 0, 95),
  (11, 1926763053811129722, 1, 204, 0, 95),
  (11, 937020750926061350, 1, 396, 0, 95),
  (11, 4115841677568338254, 1, 204, 0, 95),
  (11, 3994868865645205876, 1, 1549, 0, 97),
  (11, 3259498623786560838, 1, 3288, 6, 97),
  (11, 2686704804695955468, 1, 720, 1, 97),
  (11, 2502126959412690166, 1, 1731, 0, 97),
  (11, 1615009203961019856, 1, 1475, 0, 97),
  (11, 1086615883510779093, 1, 1475, 0, 97),
  (11, 2435131129442372826, 1, 1357, 0, 97),
  (11, 2187696677466979584, 1, 1475, 0, 97),
  (11, 1586652009185880691, 1, 1357, 0, 97),
  (11, 97527518409320435, 1, 3416, 5, 97),
  (11, 2373686692663731101, 1, 3370, 5, 100),
  (11, 3403207735988015954, 1, 1475, 0, 97),
  (11, 3609139902210615227, 1, 1229, 0, 95),
  (11, 3097224778985427730, 1, 1488, 1, 97),
  (11, 4254619812723552078, 1, 1229, 0, 95),
  (11, 479941277268984976, 1, 717, 0, 95),
  (11, 3450131874148033718, 1, 963, 0, 97),
  (11, 34623681505088017, 1, 717, 0, 95),
  (11, 948237799657743950, 1, 717, 0, 95),
  (11, 444022895560105187, 1, 2776, 6, 97),
  (11, 2073969976544994020, 1, 2605, 6, 100),
  (11, 1718118856510339758, 1, 717, 0, 95),
  (11, 4046415480613047914, 1, 717, 0, 95),
  (11, 137474722114085574, 1, 963, 0, 97),
  (11, 3634477519765358634, 1, 1745, 2, 97),
  (11, 33760508249336314, 1, 1746, 2, 97),
  (11, 3959255864782069922, 1, 1581, 6, 100),
  (11, 436125911164711920, 1, 1752, 6, 97),
  (11, 691669405665472398, 1, 1752, 6, 97),
  (11, 3035613661436748394, 1, 1752, 6, 97),
  (11, 4519671327466183740, 1, 1581, 6, 100),
  (11, 3151627038607355856, 1, 1880, 5, 97),
  (11, 3937359828709705374, 1, 1752, 6, 97),
  (11, 12618681790669313, 1, 963, 0, 97),
  (11, 2941746030188131577, 1, 717, 0, 95),
  (11, 3226539040011594668, 1, 1752, 6, 97),
  (11, 2234501907865548472, 1, 717, 0, 95),
  (11, 4532101601765679321, 1, 1581, 6, 100),
  (11, 3136246906905261561, 1, 1752, 6, 97),
  (11, 1124049806983154079, 1, 717, 0, 95),
  (11, 3220409420039117890, 1, 717, 0, 95),
  (11, 1526415209898529685, 1, 963, 0, 97),
  (11, 2537384216809895212, 1, 717, 0, 95),
  (11, 4552616121770364081, 1, 781, 0, 97),
  (11, 1285029662653766557, 1, 781, 0, 97),
  (11, 3744987295595650015, 1, 781, 0, 97),
  (11, 3819899296999888827, 1, 1616, 2, 97),
  (11, 4347179457706248358, 1, 773, 0, 97),
  (11, 1418988614284112252, 1, 1680, 2, 97),
  (11, 3747285238386820408, 1, 1616, 2, 97),
  (11, 392539163439244892, 1, 976, 1, 97),
  (11, 4325174457991829654, 1, 1037, 0, 97),
  (11, 3240899488247342292, 1, 465, 1, 97),
  (11, 1242923847754616265, 1, 1744, 2, 97),
  (11, 641879179473517372, 1, 773, 0, 97),
  (11, 2458434906275652635, 1, 1744, 2, 97),
  (11, 3804387910829110102, 1, 1488, 2, 97),
  (11, 2206854208894992537, 1, 976, 2, 97),
  (11, 3679531870505693841, 1, 1037, 0, 97),
  (11, 2441976822091656088, 1, 465, 2, 95),
  (11, 2032336804035137201, 1, 417, 1, 96),
  (11, 3043305810946502728, 1, 390, 2, 96),
  (11, 2357115149051848489, 1, 390, 2, 96),
  (11, 3445671213861878334, 1, 424, 1, 96),
  (11, 1433472945706526961, 1, 464, 1, 97),
  (11, 2917530611735962307, 1, 417, 1, 96),
  (11, 2335219112979483941, 1, 464, 1, 97),
  (11, 3022163984487835727, 2, 0, 0, 0),
  (11, 1741883119540650307, 1, 204, 0, 95),
  (11, 1339605314457910144, 1, 204, 0, 95),
  (11, 1624398324281373235, 1, 464, 1, 97),
  (11, 1225697185574160673, 1, 648, 1, 96),
  (11, 632361192135327039, 1, 204, 0, 95),
  (11, 2929960886035457888, 1, 225, 0, 95),
  (11, 1534106191175040128, 1, 464, 1, 97),
  (11, 4133595109680320493, 1, 204, 0, 95),
  (11, 1618268704308896457, 1, 204, 0, 95),
  (11, 4535960512595696099, 1, 198, 0, 95),
  (11, 935243501079673779, 1, 225, 0, 95),
  (11, 104295656804392785, 1, 204, 0, 95),
  (11, 1115264663715758312, 1, 204, 0, 95),
  (11, 429074001821104073, 1, 204, 0, 95),
  (11, 1517630066631133918, 1, 225, 0, 95),
  (11, 407177965748739525, 1, 30, 3, 95),
  (11, 4308043195478016666, 1, 336, 1, 97),
  (11, 756827113183275163, 1, 269, 0, 95),
  (11, 2498561897388090398, 1, 192, 0, 95),
  (11, 1810452100672863741, 1, 452, 0, 95),
  (11, 3149256061072635977, 1, 132, 0, 95),
  (11, 603824886396717054, 1, 456, 0, 95),
  (11, 1137251455909644283, 1, 200, 0, 95),
  (11, 3232192989240257767, 1, 452, 0, 95),
  (11, 1098276913121093303, 1, 781, 0, 97),
  (11, 746530158530378829, 1, 196, 0, 95),
  (11, 2877907293791052510, 1, 262, 0, 95),
  (11, 633036551812005520, 1, 448, 1, 97),
  (11, 542380449618075329, 1, 781, 1, 96),
  (11, 2262983632796894353, 1, 13, 0, 95),
  (11, 13483188532708551, 1, 332, 0, 95),
  (11, 1197729033059294805, 1, 142, 0, 95),
  (11, 1482522042882757896, 1, 648, 1, 96),
  (11, 2667514461108689987, 1, 142, 0, 95),
  (11, 4501194065800805350, 2, 0, 0, 0),
  (11, 288057519389071432, 1, 653, 0, 97),
  (11, 931265264014103392, 1, 397, 0, 97),
  (11, 4438281832016574902, 1, 397, 0, 97),
  (11, 111388823412650146, 1, 976, 2, 97),
  (11, 1463691406566385675, 1, 465, 2, 97),
  (11, 1073753891900003757, 1, 45, 0, 95),
  (11, 1358546901723466848, 1, 336, 1, 97),
  (11, 199624084903445111, 2, 0, 0, 0),
  (11, 759018494536700018, 1, 942, 9, 96),
  (11, 1606314012221869959, 1, 142, 0, 95),
  (11, 3772951461675748665, 1, 941, 1, 96),
  (11, 3858634662162731363, 1, 424, 1, 96),
  (11, 2145166762136778011, 1, 398, 0, 95),
  (11, 1344870308498846099, 1, 781, 0, 97),
  (11, 1298145016381733314, 1, 200, 0, 95),
  (11, 4036288851839670803, 1, 929, 1, 96),
  (11, 4269636373829272187, 1, 417, 1, 96),
  (11, 1927927279169908577, 1, 929, 1, 96),
  (11, 995717796815566719, 1, 398, 0, 95),
  (11, 2447923190809301279, 1, 557, 0, 95),
  (11, 2340331051993048111, 1, 416, 1, 96),
  (11, 2802032886706340665, 1, 206, 0, 95),
  (11, 1812290583821272293, 1, 332, 0, 95),
  (11, 3210488945874694884, 1, 206, 0, 95),
  (11, 1507631025030537982, 1, 481, 1, 96),
  (11, 3993426322222755282, 1, 653, 0, 97),
  (11, 3523848501266115456, 1, 397, 0, 97),
  (11, 4040231552621324170, 1, 397, 0, 97),
  (11, 79926838144435382, 1, 720, 1, 96),
  (11, 4515548090042327242, 1, 269, 0, 95),
  (11, 1762217505132928401, 1, 336, 1, 97),
  (11, 59359584288771499, 1, 14, 0, 95),
  (11, 2173309069046303112, 1, 781, 0, 97),
  (11, 3920238201124514644, 1, 454, 0, 95),
  (11, 2111009353840208163, 1, 464, 1, 97),
  (11, 2624936938441640469, 1, 474, 3, 95),
  (11, 704443430930342489, 1, 210, 2, 95),
  (11, 3283133608621193125, 1, 902, 2, 96),
  (11, 2994794185638563299, 1, 464, 1, 97),
  (11, 1137928847459991106, 1, 428, 0, 95),
  (11, 3363450521770536501, 1, 1712, 2, 97),
  (11, 3444946585607336414, 1, 432, 1, 97),
  (11, 1701737614556325998, 1, 318, 3, 95),
  (11, 3060448981122533503, 1, 30, 3, 95),
  (11, 3376206693394098684, 1, 236, 0, 95),
  (11, 3947441769575093218, 1, 238, 0, 95),
  (11, 2890339735622196117, 1, 368, 1, 97),
  (11, 2641672559055302394, 1, 397, 0, 97),
  (11, 3461574811803190651, 1, 240, 1, 97),
  (11, 1527331722583299482, 1, 206, 0, 95),
  (11, 1251072465314048796, 1, 920, 5, 97),
  (11, 1492314244158877167, 1, 76, 0, 95),
  (11, 1060294153558642705, 1, 781, 0, 97),
  (11, 3536653124438922754, 1, 720, 2, 95),
  (11, 4542397230098254069, 1, 490, 0, 95),
  (11, 3999614250253060761, 1, 226, 0, 95),
  (11, 4275157577628967752, 1, 460, 0, 95),
  (11, 3740689905518909279, 1, 781, 0, 97),
  (11, 2231637218059997192, 1, 204, 0, 95),
  (11, 3169992684279855741, 1, 909, 1, 96),
  (11, 213185596646613688, 1, 141, 0, 95),
  (11, 3924123534387965795, 1, 317, 0, 95),
  (11, 3260579329573082906, 1, 29, 0, 95),
  (11, 786447701289721537, 1, 236, 0, 95),
  (11, 2438446150373338074, 1, 238, 0, 95),
  (11, 2243799097294594590, 2, 0, 0, 0),
  (11, 3086829851320310780, 1, 397, 0, 97),
  (11, 3895797546378211127, 1, 108, 0, 95),
  (11, 751797726567779539, 1, 982, 2, 110),
  (11, 4212263887386369539, 1, 198, 0, 95),
  (11, 489179324015800392, 1, 1009, 1, 107),
  (11, 2619046177204895715, 1, 464, 1, 97),
  (11, 2117323858618742111, 1, 481, 0, 95),
  (11, 4341507116289498156, 1, 454, 0, 95),
  (11, 539965918648157855, 1, 1736, 2, 97),
  (11, 568064166015361941, 1, 456, 1, 97),
  (11, 3547120421873864802, 1, 902, 2, 96),
  (11, 4131708516803288210, 1, 913, 1, 96),
  (11, 929070266406975628, 1, 401, 1, 96),
  (11, 4344758768497701456, 1, 358, 0, 95),
  (11, 963286087264335620, 1, 1640, 2, 97),
  (11, 1710499884246820964, 1, 360, 1, 97),
  (11, 240199778250618055, 1, 356, 0, 95),
  (11, 4416360711720706684, 1, 241, 0, 95),
  (11, 492598589111760996, 1, 241, 0, 95),
  (11, 2948196985157566333, 1, 773, 0, 97),
  (11, 1396168657476773659, 1, 645, 0, 97),
  (11, 2485594782954839721, 1, 872, 2, 97),
  (11, 3103537346530188895, 1, 229, 0, 97),
  (11, 4009923086724845756, 1, 357, 0, 95),
  (11, 4143789517020414082, 1, 113, 0, 95),
  (11, 220027394411468394, 1, 232, 1, 97),
  (11, 3930311292398793515, 1, 400, 1, 96),
  (11, 4466320820372421687, 1, 421, 0, 97),
  (11, 2073922296214279262, 2, 0, 0, 0),
  (11, 361589862360115653, 1, 230, 0, 95),
  (11, 2497047794342849816, 1, 421, 0, 97),
  (11, 3559029355743897625, 1, 224, 1, 97),
  (11, 1287781309099973529, 1, 722, 2, 95),
  (11, 3121810851017680307, 1, 456, 0, 95),
  (11, 1093198669519931237, 1, 464, 1, 97),
  (11, 3298918505343290307, 1, 481, 0, 95),
  (11, 4462071493330505227, 1, 456, 1, 97),
  (11, 1268317289345339323, 1, 968, 1, 107),
  (11, 2996978103443225191, 1, 456, 1, 97),
  (11, 930758163684901252, 1, 452, 0, 95),
  (11, 2829169194135517720, 1, 1704, 2, 97),
  (11, 83609204081516472, 1, 424, 1, 97),
  (11, 406562402238666577, 1, 825, 1, 107),
  (11, 4227251476748166135, 1, 281, 1, 96),
  (11, 2339700853770589817, 1, 356, 0, 95),
  (11, 2017976383495182673, 1, 452, 1, 96),
  (11, 1279129938752230641, 1, 241, 0, 95),
  (11, 1878545288290299246, 1, 226, 0, 95),
  (11, 891302199180483251, 1, 360, 1, 97),
  (11, 2637598376747129394, 1, 872, 2, 97),
  (11, 1898751932004177362, 1, 872, 2, 97),
  (11, 1999145747178810452, 1, 361, 2, 95),
  (11, 569577728905076107, 1, 232, 1, 97),
  (11, 4442417302589511922, 1, 232, 1, 97),
  (11, 3789514724241222497, 1, 100, 0, 95),
  (11, 357629341990005629, 1, 456, 1, 96),
  (11, 3403085952334680317, 1, 908, 5, 97),
  (11, 46899720374463891, 1, 196, 1, 96),
  (11, 1341833029161698662, 1, 984, 1, 107),
  (11, 3430945752762071102, 1, 464, 1, 97),
  (11, 2613220651335763626, 1, 976, 1, 107),
  (11, 2789162710836047373, 1, 779, 0, 97),
  (11, 1766695989940942868, 1, 202, 0, 95),
  (11, 3489190800983802124, 1, 1009, 1, 107),
  (11, 1079470088808765003, 1, 464, 1, 97),
  (11, 2668589364198247146, 1, 454, 0, 95),
  (11, 3765794093725006851, 1, 1736, 2, 97),
  (11, 732749918444413010, 1, 456, 1, 97),
  (11, 2261772273984321549, 1, 454, 0, 95),
  (11, 2256696585179979957, 1, 919, 1, 96),
  (11, 3590178484771691939, 1, 135, 0, 95),
  (11, 1311343338470921315, 1, 358, 0, 95),
  (11, 1623621442028755872, 1, 230, 0, 95),
  (11, 2402320767345944963, 1, 247, 0, 95),
  (11, 3894975468995138334, 1, 488, 1, 107),
  (11, 1706139123599663001, 1, 391, 0, 97),
  (11, 2201848025708907764, 1, 102, 0, 95),
  (11, 3694502727358101135, 1, 232, 1, 97),
  (11, 968994315435268777, 1, 424, 1, 107),
  (11, 3078780415886919680, 1, 230, 0, 95),
  (11, 681336471803477176, 1, 481, 0, 97),
  (11, 3044150674891915798, 1, 481, 0, 97),
  (11, 4218990675565484075, 1, 984, 1, 107),
  (11, 897646419431111097, 1, 464, 1, 97),
  (11, 1085436200950185924, 1, 458, 0, 95),
  (11, 2017280831512178837, 1, 979, 2, 110),
  (11, 139388465659278822, 1, 464, 1, 97),
  (11, 2225252940423202845, 1, 263, 0, 95),
  (11, 1224019258174769599, 1, 1736, 2, 97),
  (11, 2836451363343657624, 1, 456, 1, 97),
  (11, 1932114952102733511, 1, 968, 1, 107),
  (11, 4178046160787856152, 1, 535, 0, 95),
  (11, 3731401397463622684, 1, 456, 1, 97),
  (11, 2119921264444716723, 1, 919, 9, 96),
  (11, 3416244519927258377, 1, 135, 0, 95),
  (11, 3134875997385118150, 1, 358, 0, 95),
  (11, 1658234335707876197, 1, 230, 0, 95),
  (11, 4268509406838364849, 1, 239, 3, 95),
  (11, 3171416103882901427, 1, 227, 0, 95),
  (11, 2651692265841071325, 1, 872, 2, 97),
  (11, 3269265703893970079, 1, 102, 0, 95),
  (11, 2172172400938506657, 1, 232, 1, 97),
  (11, 1993756013042108041, 1, 135, 0, 95),
  (11, 2195150062814642947, 1, 902, 5, 97),
  (11, 1082135147326982540, 1, 902, 5, 97),
  (11, 4358739750876513185, 1, 228, 0, 95),
  (12, 2809955494003544489, 2, 0, 0, 0),
  (12, 3696488907336836942, 2, 0, 0, 0),
  (12, 4184632805814964781, 2, 0, 0, 0)]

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

def cs1_S : List ℕ := [0x802100068682800600025a0158520b018087000c420, 0x618940010001020008404006420a000222620ca310c2, 0x864810004040500a80e00101181000000180c13400410, 0x8082202012028281509008101180400005048503400014, 0x1000128700120882a02204802002830c440411000040a01, 0x22108020420c8700000408208420040180d84e10408100c, 0x46504440220800440280181020808104740400080102300, 0x800801001901100904010140008100223202200a09021a0, 0x3002101088c40500148404048840202098088110000c0809]
def cs2_S : List ℕ := [0x802100068682800600025a0158520b018087000c420, 0x618940010001020008404006420a000222620ca310c2, 0x864810004040500a80e00101181000000180c13400410, 0x1000128700120882a02204802002830c440411000040a01, 0x22108020420c8700000408208420040180d84e10408100c, 0x46504440220800440280181020808104740400080102300, 0x8808230219213829150901c1019904223252685a3d021b4, 0x3002101088c40500148404048840202098088110000c0809]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cs2_p0 : (((kidsL 10 cs2_S).drop 0).take 16).all (fun c => certN 3 10 c) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cs2_p1 : (((kidsL 10 cs2_S).drop 16).take 9).all (fun c => certN 3 10 c) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cs2_p2 : (((kidsL 10 cs2_S).drop 25).take 37).all (fun c => certN 3 10 c) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cs2_p3 : (((kidsL 10 cs2_S).drop 62).take 3).all (fun c => certN 3 10 c) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cs2_p4 : (((kidsL 10 cs2_S).drop 65).take 23).all (fun c => certN 3 10 c) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cs2_p5 : ((kidsL 10 cs2_S).drop 88).all (fun c => certN 3 10 c) = true := by decide +kernel
theorem cs2_rest : (kidsL 10 cs2_S).all (fun c => certN 3 10 c) = true := by
  apply all_first (kidsL 10 cs2_S) (fun c => certN 3 10 c) 16 cs2_p0
  apply all_next (kidsL 10 cs2_S) (fun c => certN 3 10 c) 16 9 cs2_p1
  apply all_next (kidsL 10 cs2_S) (fun c => certN 3 10 c) 25 37 cs2_p2
  apply all_next (kidsL 10 cs2_S) (fun c => certN 3 10 c) 62 3 cs2_p3
  apply all_next (kidsL 10 cs2_S) (fun c => certN 3 10 c) 65 23 cs2_p4
  exact cs2_p5
theorem cs2_all : (kidsL 10 cs2_S).all (fun c => certN 3 10 c) = true := cs2_rest
theorem cs2 : certN 4 11 cs2_S = true := by
  apply certN_split 3 11 _ (by decide +kernel) (by decide) (by decide +kernel)
  exact cs2_all
def cs3_S : List ℕ := [0x802100068682800600025a0158520b018087000c420, 0x618940010001020008404006420a000222620ca310c2, 0x864810004040500a80e00101181000000180c13400410, 0x8082202012028281509008101180400005048503400014, 0x1000128700120882a02204802002830c440411000040a01, 0x22108020420c8700000408208420040180d84e10408100c, 0x321092a7421e8f82a0260ca0a422870dc4dc5f1040c1a0d, 0x46504440220800440280181020808104740400080102300, 0x800801001901100904010140008100223202200a09021a0, 0x3002101088c40500148404048840202098088110000c0809]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cs3_p0 : (((kidsL 10 cs3_S).drop 0).take 18).all (fun c => certN 3 10 c) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cs3_p1 : ((kidsL 10 cs3_S).drop 18).all (fun c => certN 3 10 c) = true := by decide +kernel
theorem cs3_rest : (kidsL 10 cs3_S).all (fun c => certN 3 10 c) = true := by
  apply all_first (kidsL 10 cs3_S) (fun c => certN 3 10 c) 18 cs3_p0
  exact cs3_p1
theorem cs3_all : (kidsL 10 cs3_S).all (fun c => certN 3 10 c) = true := cs3_rest
theorem cs3 : certN 4 11 cs3_S = true := by
  apply certN_split 3 11 _ (by decide +kernel) (by decide) (by decide +kernel)
  exact cs3_all
def cs4_S : List ℕ := [0x802100068682800600025a0158520b018087000c420, 0x618940010001020008404006420a000222620ca310c2, 0x864810004040500a80e00101181000000180c13400410, 0x8082202012028281509008101180400005048503400014, 0x1000128700120882a02204802002830c440411000040a01, 0x10865a97005248d2aaa2e481211a930c440591c13440e11, 0x22108020420c8700000408208420040180d84e10408100c, 0x46504440220800440280181020808104740400080102300, 0x800801001901100904010140008100223202200a09021a0, 0x3002101088c40500148404048840202098088110000c0809]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cs4_p0 : (((kidsL 10 cs4_S).drop 0).take 4).all (fun c => certN 3 10 c) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cs4_p1 : (((kidsL 10 cs4_S).drop 4).take 11).all (fun c => certN 3 10 c) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cs4_p2 : ((kidsL 10 cs4_S).drop 15).all (fun c => certN 3 10 c) = true := by decide +kernel
theorem cs4_rest : (kidsL 10 cs4_S).all (fun c => certN 3 10 c) = true := by
  apply all_first (kidsL 10 cs4_S) (fun c => certN 3 10 c) 4 cs4_p0
  apply all_next (kidsL 10 cs4_S) (fun c => certN 3 10 c) 4 11 cs4_p1
  exact cs4_p2
theorem cs4_all : (kidsL 10 cs4_S).all (fun c => certN 3 10 c) = true := cs4_rest
theorem cs4 : certN 4 11 cs4_S = true := by
  apply certN_split 3 11 _ (by decide +kernel) (by decide) (by decide +kernel)
  exact cs4_all
def cs5_S : List ℕ := [0x802100068682800600025a0158520b018087000c420, 0x618940010001020008404006420a000222620ca310c2, 0x864810004040500a80e00101181000000180c13400410, 0x8082202012028281509008101180400005048503400014, 0x1000128700120882a02204802002830c440411000040a01, 0x22108020420c8700000408208420040180d84e10408100c, 0x46504440220800440280181020808104740400080102300, 0x3802901089d4150094c4141488483022bb28a310a09c29a9]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cs5_p0 : (((kidsL 10 cs5_S).drop 0).take 32).all (fun c => certN 3 10 c) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cs5_p1 : (((kidsL 10 cs5_S).drop 32).take 42).all (fun c => certN 3 10 c) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cs5_p2 : ((kidsL 10 cs5_S).drop 74).all (fun c => certN 3 10 c) = true := by decide +kernel
theorem cs5_rest : (kidsL 10 cs5_S).all (fun c => certN 3 10 c) = true := by
  apply all_first (kidsL 10 cs5_S) (fun c => certN 3 10 c) 32 cs5_p0
  apply all_next (kidsL 10 cs5_S) (fun c => certN 3 10 c) 32 42 cs5_p1
  exact cs5_p2
theorem cs5_all : (kidsL 10 cs5_S).all (fun c => certN 3 10 c) = true := cs5_rest
theorem cs5 : certN 4 11 cs5_S = true := by
  apply certN_split 3 11 _ (by decide +kernel) (by decide) (by decide +kernel)
  exact cs5_all
def cs1_HL : List (List ℕ) := [cs2_S, cs3_S, cs4_S, cs5_S]
def cs1_H (c : List ℕ) : Bool := cs1_HL.contains c
theorem cs1_hl : cs1_HL.all (fun c => certN 4 11 c) = true := by
  simp only [cs1_HL, List.all_cons, List.all_nil, Bool.and_true, cs2, cs3, cs4, cs5, Bool.and_self]
theorem cs1_hv : ((kidsL 11 cs1_S).filter cs1_H).all (fun c => certN 4 11 c) = true := by
  rw [List.all_eq_true]
  intro c hc
  have h := (List.mem_filter.mp hc).2
  simp only [cs1_H, List.contains_iff_mem] at h
  exact List.all_eq_true.mp cs1_hl c h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cs1_p0 : ((((kidsL 11 cs1_S).filter (fun c => !cs1_H c)).drop 0).take 17).all (fun c => certN 4 11 c) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cs1_p1 : ((((kidsL 11 cs1_S).filter (fun c => !cs1_H c)).drop 17).take 3).all (fun c => certN 4 11 c) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cs1_p2 : ((((kidsL 11 cs1_S).filter (fun c => !cs1_H c)).drop 20).take 9).all (fun c => certN 4 11 c) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cs1_p3 : ((((kidsL 11 cs1_S).filter (fun c => !cs1_H c)).drop 29).take 29).all (fun c => certN 4 11 c) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cs1_p4 : ((((kidsL 11 cs1_S).filter (fun c => !cs1_H c)).drop 58).take 37).all (fun c => certN 4 11 c) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cs1_p5 : (((kidsL 11 cs1_S).filter (fun c => !cs1_H c)).drop 95).all (fun c => certN 4 11 c) = true := by decide +kernel
theorem cs1_rest : ((kidsL 11 cs1_S).filter (fun c => !cs1_H c)).all (fun c => certN 4 11 c) = true := by
  apply all_first ((kidsL 11 cs1_S).filter (fun c => !cs1_H c)) (fun c => certN 4 11 c) 17 cs1_p0
  apply all_next ((kidsL 11 cs1_S).filter (fun c => !cs1_H c)) (fun c => certN 4 11 c) 17 3 cs1_p1
  apply all_next ((kidsL 11 cs1_S).filter (fun c => !cs1_H c)) (fun c => certN 4 11 c) 20 9 cs1_p2
  apply all_next ((kidsL 11 cs1_S).filter (fun c => !cs1_H c)) (fun c => certN 4 11 c) 29 29 cs1_p3
  apply all_next ((kidsL 11 cs1_S).filter (fun c => !cs1_H c)) (fun c => certN 4 11 c) 58 37 cs1_p4
  exact cs1_p5
theorem cs1_all : (kidsL 11 cs1_S).all (fun c => certN 4 11 c) = true := all_of_filter _ cs1_H _ cs1_hv cs1_rest
theorem cs1 : certN 5 12 cs1_S = true := by
  apply certN_split 4 12 _ (by decide +kernel) (by decide) (by decide +kernel)
  exact cs1_all
def cs6_S : List ℕ := [0x802100068682800600025a0158520b018087000c420, 0x618940010001020008404006420a000222620ca310c2, 0x864810004040500a80e00101181000000180c13400410, 0x8082202012028281509008101180400005048503400014, 0x1000128700120882a02204802002830c440411000040a01, 0x22108020420c8700000408208420040180d84e10408100c, 0x46504440220800440280181020808104740400080102300, 0x800801001901100904010140008100223202200a09021a0, 0xb1800000508101000030232000000000000000000000000, 0x3002101088c40500148404048840202098088110000c0809]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cs6_p0 : (((kidsL 11 cs6_S).drop 0).take 9).all (fun c => certN 4 11 c) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cs6_p1 : (((kidsL 11 cs6_S).drop 9).take 2).all (fun c => certN 4 11 c) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cs6_p2 : (((kidsL 11 cs6_S).drop 11).take 2).all (fun c => certN 4 11 c) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cs6_p3 : (((kidsL 11 cs6_S).drop 13).take 4).all (fun c => certN 4 11 c) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cs6_p4 : (((kidsL 11 cs6_S).drop 17).take 40).all (fun c => certN 4 11 c) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cs6_p5 : (((kidsL 11 cs6_S).drop 57).take 30).all (fun c => certN 4 11 c) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cs6_p6 : (((kidsL 11 cs6_S).drop 87).take 33).all (fun c => certN 4 11 c) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cs6_p7 : ((kidsL 11 cs6_S).drop 120).all (fun c => certN 4 11 c) = true := by decide +kernel
theorem cs6_rest : (kidsL 11 cs6_S).all (fun c => certN 4 11 c) = true := by
  apply all_first (kidsL 11 cs6_S) (fun c => certN 4 11 c) 9 cs6_p0
  apply all_next (kidsL 11 cs6_S) (fun c => certN 4 11 c) 9 2 cs6_p1
  apply all_next (kidsL 11 cs6_S) (fun c => certN 4 11 c) 11 2 cs6_p2
  apply all_next (kidsL 11 cs6_S) (fun c => certN 4 11 c) 13 4 cs6_p3
  apply all_next (kidsL 11 cs6_S) (fun c => certN 4 11 c) 17 40 cs6_p4
  apply all_next (kidsL 11 cs6_S) (fun c => certN 4 11 c) 57 30 cs6_p5
  apply all_next (kidsL 11 cs6_S) (fun c => certN 4 11 c) 87 33 cs6_p6
  exact cs6_p7
theorem cs6_all : (kidsL 11 cs6_S).all (fun c => certN 4 11 c) = true := cs6_rest
theorem cs6 : certN 5 12 cs6_S = true := by
  apply certN_split 4 12 _ (by decide +kernel) (by decide) (by decide +kernel)
  exact cs6_all
def cs7_S : List ℕ := [0x802100068682800600025a0158520b018087000c420, 0x618940010001020008404006420a000222620ca310c2, 0x864810004040500a80e00101181000000180c13400410, 0x8082202012028281509008101180400005048503400014, 0x1000128700120882a02204802002830c440411000040a01, 0x22108020420c8700000408208420040180d84e10408100c, 0x46504440220800440280181020808104740400080102300, 0x800801001901100904010140008100223202200a09021a0, 0x14460204084a000200100120c484040c0092000200204040, 0x209010408200020045058001212042810000000048038002, 0x3002101088c40500148404048840202098088110000c0809]
def cs8_S : List ℕ := [0x802100068682800600025a0158520b018087000c420, 0x618940010001020008404006420a000222620ca310c2, 0x864810004040500a80e00101181000000180c13400410, 0x8082202012028281509008101180400005048503400014, 0x1000128700120882a02204802002830c440411000040a01, 0x22108020420c8700000408208420040180d84e10408100c, 0x46504440220800440280181020808104740400080102300, 0x800801001901100904010140008100223202200a09021a0, 0x3002101088c40500148404048840202098088110000c0809, 0x34d612448a4a020245158121e5a4468d009200024823c042]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cs8_p0 : (((kidsL 10 cs8_S).drop 0).take 20).all (fun c => certN 3 10 c) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cs8_p1 : (((kidsL 10 cs8_S).drop 20).take 13).all (fun c => certN 3 10 c) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cs8_p2 : (((kidsL 10 cs8_S).drop 33).take 23).all (fun c => certN 3 10 c) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cs8_p3 : (((kidsL 10 cs8_S).drop 56).take 26).all (fun c => certN 3 10 c) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cs8_p4 : (((kidsL 10 cs8_S).drop 82).take 32).all (fun c => certN 3 10 c) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cs8_p5 : ((kidsL 10 cs8_S).drop 114).all (fun c => certN 3 10 c) = true := by decide +kernel
theorem cs8_rest : (kidsL 10 cs8_S).all (fun c => certN 3 10 c) = true := by
  apply all_first (kidsL 10 cs8_S) (fun c => certN 3 10 c) 20 cs8_p0
  apply all_next (kidsL 10 cs8_S) (fun c => certN 3 10 c) 20 13 cs8_p1
  apply all_next (kidsL 10 cs8_S) (fun c => certN 3 10 c) 33 23 cs8_p2
  apply all_next (kidsL 10 cs8_S) (fun c => certN 3 10 c) 56 26 cs8_p3
  apply all_next (kidsL 10 cs8_S) (fun c => certN 3 10 c) 82 32 cs8_p4
  exact cs8_p5
theorem cs8_all : (kidsL 10 cs8_S).all (fun c => certN 3 10 c) = true := cs8_rest
theorem cs8 : certN 4 11 cs8_S = true := by
  apply certN_split 3 11 _ (by decide +kernel) (by decide) (by decide +kernel)
  exact cs8_all
def cs7_HL : List (List ℕ) := [cs8_S]
def cs7_H (c : List ℕ) : Bool := cs7_HL.contains c
theorem cs7_hl : cs7_HL.all (fun c => certN 4 11 c) = true := by
  simp only [cs7_HL, List.all_cons, List.all_nil, Bool.and_true, cs8, Bool.and_self]
theorem cs7_hv : ((kidsL 11 cs7_S).filter cs7_H).all (fun c => certN 4 11 c) = true := by
  rw [List.all_eq_true]
  intro c hc
  have h := (List.mem_filter.mp hc).2
  simp only [cs7_H, List.contains_iff_mem] at h
  exact List.all_eq_true.mp cs7_hl c h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cs7_p0 : ((((kidsL 11 cs7_S).filter (fun c => !cs7_H c)).drop 0).take 20).all (fun c => certN 4 11 c) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cs7_p1 : ((((kidsL 11 cs7_S).filter (fun c => !cs7_H c)).drop 20).take 13).all (fun c => certN 4 11 c) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cs7_p2 : ((((kidsL 11 cs7_S).filter (fun c => !cs7_H c)).drop 33).take 21).all (fun c => certN 4 11 c) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cs7_p3 : ((((kidsL 11 cs7_S).filter (fun c => !cs7_H c)).drop 54).take 20).all (fun c => certN 4 11 c) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cs7_p4 : ((((kidsL 11 cs7_S).filter (fun c => !cs7_H c)).drop 74).take 34).all (fun c => certN 4 11 c) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cs7_p5 : ((((kidsL 11 cs7_S).filter (fun c => !cs7_H c)).drop 108).take 36).all (fun c => certN 4 11 c) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cs7_p6 : (((kidsL 11 cs7_S).filter (fun c => !cs7_H c)).drop 144).all (fun c => certN 4 11 c) = true := by decide +kernel
theorem cs7_rest : ((kidsL 11 cs7_S).filter (fun c => !cs7_H c)).all (fun c => certN 4 11 c) = true := by
  apply all_first ((kidsL 11 cs7_S).filter (fun c => !cs7_H c)) (fun c => certN 4 11 c) 20 cs7_p0
  apply all_next ((kidsL 11 cs7_S).filter (fun c => !cs7_H c)) (fun c => certN 4 11 c) 20 13 cs7_p1
  apply all_next ((kidsL 11 cs7_S).filter (fun c => !cs7_H c)) (fun c => certN 4 11 c) 33 21 cs7_p2
  apply all_next ((kidsL 11 cs7_S).filter (fun c => !cs7_H c)) (fun c => certN 4 11 c) 54 20 cs7_p3
  apply all_next ((kidsL 11 cs7_S).filter (fun c => !cs7_H c)) (fun c => certN 4 11 c) 74 34 cs7_p4
  apply all_next ((kidsL 11 cs7_S).filter (fun c => !cs7_H c)) (fun c => certN 4 11 c) 108 36 cs7_p5
  exact cs7_p6
theorem cs7_all : (kidsL 11 cs7_S).all (fun c => certN 4 11 c) = true := all_of_filter _ cs7_H _ cs7_hv cs7_rest
theorem cs7 : certN 5 12 cs7_S = true := by
  apply certN_split 4 12 _ (by decide +kernel) (by decide) (by decide +kernel)
  exact cs7_all

theorem gH5 : ((ROOTSL.drop 5).take 1).all checkRoot2 = true := by
  have e : (ROOTSL.drop 5).take 1 = [[bigNat_5, bigNat_6, bigNat_7, bigNat_8, bigNat_9, bigNat_10, bigNat_12, bigNat_13, bigNat_14]] := by decide +kernel
  rw [e]
  simp only [List.all_cons, List.all_nil, Bool.and_true]
  exact checkRoot2_of_cert (by decide +kernel) (by decide +kernel) cs1
theorem gH6 : ((ROOTSL.drop 6).take 1).all checkRoot2 = true := by
  have e : (ROOTSL.drop 6).take 1 = [[bigNat_4, bigNat_5, bigNat_6, bigNat_7, bigNat_8, bigNat_9, bigNat_10, bigNat_12, bigNat_13, bigNat_14]] := by decide +kernel
  rw [e]
  simp only [List.all_cons, List.all_nil, Bool.and_true]
  exact checkRoot2_of_cert (by decide +kernel) (by decide +kernel) cs6
theorem gH54 : ((ROOTSL.drop 54).take 1).all checkRoot2 = true := by
  have e : (ROOTSL.drop 54).take 1 = [[bigNat_5, bigNat_6, bigNat_7, bigNat_8, bigNat_9, bigNat_10, bigNat_11, bigNat_12, bigNat_13, bigNat_14, bigNat_15]] := by decide +kernel
  rw [e]
  simp only [List.all_cons, List.all_nil, Bool.and_true]
  exact checkRoot2_of_cert (by decide +kernel) (by decide +kernel) cs7

theorem roots_checked2 : ROOTS.all checkRoot2 = true := by
  rw [roots_eq]
  apply all_first ROOTSL checkRoot2 5 (lift_all _ group0)
  apply all_next ROOTSL checkRoot2 5 1 gH5
  apply all_next ROOTSL checkRoot2 6 1 gH6
  apply all_next ROOTSL checkRoot2 7 15 (lift_all _ group7)
  apply all_next ROOTSL checkRoot2 22 15 (lift_all _ group22)
  apply all_next ROOTSL checkRoot2 37 14 (lift_all _ group37)
  apply all_next ROOTSL checkRoot2 51 3 (lift_all _ group51)
  apply all_next ROOTSL checkRoot2 54 1 gH54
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
    (hrep : PEqualNP.Represents.Represents (fun u v : Fin 6 => (10449682752 : ℕ).testBit (6 * u.val + v.val)) C) : False := by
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
  ⟨[⟨.or, [1, 6]⟩,
    ⟨.or, [2, 8]⟩,
    ⟨.or, [4, 9]⟩,
    ⟨.or, [6, 14]⟩,
    ⟨.or, [12, 10]⟩,
    ⟨.or, [13, 14]⟩,
    ⟨.and, [17, 16]⟩,
    ⟨.or, [3, 18]⟩,
    ⟨.or, [0, 19]⟩,
    ⟨.or, [19, 15]⟩,
    ⟨.and, [20, 15]⟩,
    ⟨.not, [22]⟩,
    ⟨.and, [21, 23]⟩], 24⟩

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
    (fun (i j : Fin 6) => Nat.testBit 10449682752 (6 * i.val + j.val)) upperCircuit := by
  decide +kernel

end PEqualNP.Outside.V_meta_124890__k13

open PEqualNP.Outside.V_meta_124890__k13 in
theorem PEqualNP.Outside.V_meta_124890__k13 : ((∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  PEqualNP.NotBracket.notCount C ≤ 1 ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 10449682752 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.NotBracket.notCount C ≤ 1 →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 10449682752 (6 * i.val + j.val)) C →
  13 ≤ C.size)) := by
  refine ⟨⟨upperCircuit, upperFan, upperBack, upperNot, upperSize, upperRep⟩, ?_⟩
  intro D hf _ _ hrep
  by_contra h
  have hs : D.size ≤ 12 := by omega
  exact refute_core D (fun g hg => ⟨(hf g hg).1, (hf g hg).2, by simp [NT]⟩) hs hrep
