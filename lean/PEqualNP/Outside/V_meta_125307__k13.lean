import PEqualNP.Defs
import PEqualNP.Defs.MetaComplexityLgpMono
import PEqualNP.Defs.NestedCoverCircuit
import PEqualNP.Defs.Represents

namespace PEqualNP.Outside.V_meta_125307__k13
def bigNat_0 : Nat := (Nat.lor (Nat.shiftLeft 0xfffff 64) 0xffffffffffffffff)
def bigNat_1 : Nat := (Nat.lor (Nat.shiftLeft 0x100000 64) 0x0)
def bigNat_2 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xffffffffff 64) 0xffffffffffffffff) 64) 0xffffffffffffffff)
def bigNat_3 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xffffffffff 64) 0xfffffffffff00000) 64) 0x0)
def bigNat_4 : Nat := (Nat.lor (Nat.shiftLeft 0x31f00000 64) 0xc00f001f001f001f)
def bigNat_5 : Nat := (Nat.lor (Nat.shiftLeft 0xe003f860e000307 64) 0x7000e000e000e0)
def bigNat_6 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x240800f00 64) 0x11860079c0052408) 64) 0x80010001000100)
def bigNat_7 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x86 64) 0x2001c00000000030) 64) 0xf003e003e003e00)
def bigNat_8 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x3484719041 64) 0xc0780000000a4840) 64) 0x1000400040004000)
def bigNat_9 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xc93b0e6038 64) 0x9080) 64) 0x2000800080008000)
def bigNat_10 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x5001011008 64) 0x30003ff52418) 64) 0x180030003000300)
def bigNat_11 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x14122110 64) 0x5010001040000101) 64) 0x211042104210421)
def bigNat_12 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x80200a00 64) 0x8028002880009082) 64) 0x2020884288428842)
def bigNat_13 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x428c04421 64) 0x40004100000204) 64) 0x442108410841084)
def bigNat_14 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x2142048040 64) 0x820e8200000020) 64) 0x4804200820082008)
def bigNat_15 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x8a00080086 64) 0x2f05c104000a4840) 64) 0x9008401040104010)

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

def P : ℕ := 84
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

theorem kids_bin {k : ℕ} {ws : List ℕ} (hn : ws.Nodup) (h : live bopP uopP M60 (k + 2) ws.toFinset)
    {a b z : ℕ} {rest : Finset ℕ} (ha : a ∈ ws.toFinset) (hb : b ∈ ws.toFinset) (hab : a ≠ b)
    (hz : z ∈ bopP a b) (hout : z ∉ ws.toFinset) (hs : ws.toFinset = insert a (insert b rest))
    (tail : live bopP uopP M60 (k + 1) (insert z rest)) :
    ∃ c ∈ kidsL (k + 1) ws, c.Nodup ∧ c.toFinset = insert z rest := by
  have hcard := live_card h; rw [List.toFinset_card_of_nodup hn] at hcard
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
      ∃ c ∈ outerKids d (k + 2) ws.length ws ws [] 0, c.Nodup ∧ c.toFinset = insert z rest := by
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
    exact ⟨c, hmem, hnc, hfc⟩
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

theorem kids_un {k : ℕ} {ws : List ℕ} (hn : ws.Nodup)
    {a z : ℕ} {rest : Finset ℕ} (ha : a ∈ ws.toFinset)
    (hz : z ∈ uopP a) (hout : z ∉ ws.toFinset) (hs : ws.toFinset = insert a rest)
    (tail : live bopP uopP M60 (k + 1) (insert z rest)) :
    ∃ c ∈ kidsL (k + 1) ws, c.Nodup ∧ c.toFinset = insert z rest := by
  have hnt : NT = true := by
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
  exact ⟨c, List.mem_append_right _ hmem_un, hnc, hfc⟩

theorem step_kidsL {k : ℕ} {ws : List ℕ} (hn : ws.Nodup) (h : live bopP uopP M60 (k + 2) ws.toFinset)
    (hng : ws ≠ [M60]) :
    ∃ c ∈ kidsL (k + 1) ws, c.Nodup ∧ live bopP uopP M60 (k + 1) c.toFinset := by
  rcases first_live h with done | ⟨a, ha, b, hb, hab, z, hz, hout, rest, hs, tail⟩ |
      ⟨a, ha, z, hz, hout, rest, hs, tail⟩
  · exact absurd (singleton_list hn done) hng
  · obtain ⟨c, hc, hnc, hfc⟩ := kids_bin hn h ha hb hab hz hout hs tail
    exact ⟨c, hc, hnc, hfc ▸ tail⟩
  · obtain ⟨c, hc, hnc, hfc⟩ := kids_un hn ha hz hout hs tail
    exact ⟨c, hc, hnc, hfc ▸ tail⟩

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

section Canon

theorem live_le {k n : ℕ} {s : Finset ℕ} (h : live bopP uopP M60 k s) (hle : k ≤ n) :
    live bopP uopP M60 n s := by
  induction hle with
  | refl => exact h
  | step _ ih => exact Or.inl ih

def GateS (A : Finset ℕ) (z : ℕ) : Prop :=
  (∃ a b, a ≠ b ∧ A = {a, b} ∧ z ∈ bopP a b) ∨ (∃ a, A = {a} ∧ z ∈ uopP a)

def StepS (s A : Finset ℕ) (z : ℕ) (s' : Finset ℕ) : Prop :=
  GateS A z ∧ z ∉ s ∧ ∃ rest : Finset ℕ, s = A ∪ rest ∧ s' = insert z rest

theorem live_of_step {k : ℕ} {s A s' : Finset ℕ} {z : ℕ} (hst : StepS s A z s')
    (hl : live bopP uopP M60 k s') : live bopP uopP M60 (k + 1) s := by
  obtain ⟨g, hout, rest, hs, rfl⟩ := hst
  rcases g with ⟨a, b, hab, rfl, hz⟩ | ⟨a, rfl, hz⟩
  · have hs' : s = insert a (insert b rest) := by
      rw [hs]; ext x; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
    refine Or.inr (Or.inl ⟨a, ?_, b, ?_, hab, z, hz, hout, rest, hs', hl⟩)
    · rw [hs']; simp
    · rw [hs']; simp
  · have hs' : s = insert a rest := by
      rw [hs]; ext x; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    refine Or.inr (Or.inr ⟨a, ?_, z, hz, hout, rest, hs', hl⟩)
    rw [hs']; simp

theorem step_of_live {k : ℕ} {s : Finset ℕ} (h : live bopP uopP M60 (k + 1) s) :
    live bopP uopP M60 k s ∨ ∃ A z s', StepS s A z s' ∧ live bopP uopP M60 k s' := by
  rcases h with h | ⟨a, _, b, _, hab, z, hz, hout, rest, hs, tail⟩ | ⟨a, _, z, hz, hout, rest, hs, tail⟩
  · exact Or.inl h
  · refine Or.inr ⟨{a, b}, z, insert z rest, ⟨Or.inl ⟨a, b, hab, rfl, hz⟩, hout, rest, ?_, rfl⟩, tail⟩
    rw [hs]; ext x; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
  · refine Or.inr ⟨{a}, z, insert z rest, ⟨Or.inr ⟨a, rfl, hz⟩, hout, rest, ?_, rfl⟩, tail⟩
    rw [hs]; ext x; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]

def couldRead (pz : ℕ) (s : Finset ℕ) (z : ℕ) : Prop :=
  z = M2 ^^^ pz ∨ ∃ x ∈ s, z = x &&& pz ∨ z = x ||| pz

def badS (pz : ℕ) (pS s : Finset ℕ) (z : ℕ) : Prop :=
  z < pz ∧ z ∉ pS ∧ ¬ couldRead pz s z

def liveS : ℕ → Finset ℕ → ℕ → Finset ℕ → Prop
  | 0, s, _, _ => s = {M60}
  | k + 1, s, pz, pS => liveS k s pz pS ∨
      ∃ A z s', StepS s A z s' ∧ ¬ badS pz pS s z ∧ liveS k s' z s

theorem liveS_live : ∀ k (s : Finset ℕ) (pz : ℕ) (pD : Finset ℕ), liveS k s pz pD →
    live bopP uopP M60 k s := by
  intro k; induction k with
  | zero => intro s pz pD h; exact h
  | succ k ih =>
    intro s pz pD h
    rcases h with h | ⟨A, z, s', hst, _, tail⟩
    · exact Or.inl (ih s pz pD h)
    · exact live_of_step hst (ih s' z _ tail)

theorem liveS_reprev : ∀ k (s : Finset ℕ), liveS k s 0 ∅ → ∀ (pz : ℕ) (pD : Finset ℕ),
    liveS k s pz pD ∨
      ∃ j, j < k ∧ ∃ A z s', StepS s A z s' ∧ badS pz pD s z ∧ live bopP uopP M60 j s' := by
  intro k; induction k with
  | zero => intro s h pz pD; exact Or.inl h
  | succ k ih =>
    intro s h pz pD
    rcases h with h | ⟨A, z, s', hst, _, tail⟩
    · rcases ih s h pz pD with h1 | ⟨j, hj, rest⟩
      · exact Or.inl (Or.inl h1)
      · exact Or.inr ⟨j, Nat.lt_succ_of_lt hj, rest⟩
    · by_cases hb : badS pz pD s z
      · exact Or.inr ⟨k, Nat.lt_succ_self k, A, z, s', hst, hb, liveS_live k s' z _ tail⟩
      · exact Or.inl (Or.inr ⟨A, z, s', hst, hb, tail⟩)

theorem step_swap {s s1 s2 A1 A2 : Finset ℕ} {z1 z2 : ℕ}
    (h1 : StepS s A1 z1 s1) (h2 : StepS s1 A2 z2 s2) (hr : z1 ∉ A2) (hz : z2 ∉ s) :
    ∃ s1', StepS s A2 z2 s1' ∧ StepS s1' A1 z1 s2 := by
  obtain ⟨g1, hz1, r1, hs, hs1⟩ := h1
  obtain ⟨g2, hz2, r2, hs1', hs2⟩ := h2
  have hz1r1 : z1 ∉ r1 := fun h => hz1 (by rw [hs]; exact Finset.mem_union_right _ h)
  have hz1A1 : z1 ∉ A1 := fun h => hz1 (by rw [hs]; exact Finset.mem_union_left _ h)
  have h12 : z1 ≠ z2 := by
    rintro rfl; exact hz2 (by rw [hs1]; exact Finset.mem_insert_self _ _)
  have hpt : ∀ x, (x = z1 ∨ x ∈ r1) ↔ (x ∈ A2 ∨ x ∈ r2) := by
    intro x
    have := Finset.ext_iff.mp (hs1.symm.trans hs1') x
    simpa only [Finset.mem_insert, Finset.mem_union] using this
  have hz1r2 : z1 ∈ r2 := by
    rcases (hpt z1).mp (Or.inl rfl) with h | h
    · exact absurd h hr
    · exact h
  refine ⟨insert z2 ((r2.erase z1) ∪ A1), ⟨g2, hz, (r2.erase z1) ∪ A1, ?_, rfl⟩,
    ⟨g1, ?_, insert z2 (r2.erase z1), ?_, ?_⟩⟩
  · rw [hs]; ext x
    simp only [Finset.mem_union, Finset.mem_erase]
    have hx := hpt x
    by_cases hxz : x = z1
    · subst hxz
      constructor
      · rintro (h | h)
        · exact absurd h hz1A1
        · exact absurd h hz1r1
      · rintro (h | ⟨h, _⟩ | h)
        · exact absurd h hr
        · exact absurd rfl h
        · exact absurd h hz1A1
    · constructor
      · rintro (h | h)
        · exact Or.inr (Or.inr h)
        · rcases hx.mp (Or.inr h) with h' | h'
          · exact Or.inl h'
          · exact Or.inr (Or.inl ⟨hxz, h'⟩)
      · rintro (h | ⟨_, h⟩ | h)
        · rcases hx.mpr (Or.inl h) with h' | h'
          · exact absurd h' hxz
          · exact Or.inr h'
        · rcases hx.mpr (Or.inr h) with h' | h'
          · exact absurd h' hxz
          · exact Or.inr h'
        · exact Or.inl h
  · simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_erase, not_or]
    exact ⟨h12, fun h => h.1 rfl, hz1A1⟩
  · ext x; simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_erase]; tauto
  · rw [hs2]; ext x
    simp only [Finset.mem_insert, Finset.mem_erase]
    by_cases hxz : x = z1
    · subst hxz; constructor
      · intro _; exact Or.inl rfl
      · intro _; exact Or.inr hz1r2
    · constructor
      · rintro (h | h)
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr ⟨hxz, h⟩)
      · rintro (h | h | ⟨_, h⟩)
        · exact absurd h hxz
        · exact Or.inl h
        · exact Or.inr h

theorem bad_indep {s s1 s2 A1 A2 : Finset ℕ} {z1 z2 : ℕ}
    (_h1 : StepS s A1 z1 s1) (h2 : StepS s1 A2 z2 s2) (hb : badS z1 s s1 z2) :
    z1 ∉ A2 ∧ z2 ∉ s ∧ z2 < z1 := by
  obtain ⟨hlt, hnS, hnc⟩ := hb
  obtain ⟨g2, _, r2, hs1', _⟩ := h2
  refine ⟨?_, hnS, hlt⟩
  intro hA
  apply hnc
  rcases g2 with ⟨a, b, hab, rfl, hzb⟩ | ⟨a, rfl, hzu⟩
  · have hzop : z2 = a &&& b ∨ z2 = a ||| b := by
      have := (Finset.mem_filter.mp hzb).1
      simpa only [Finset.mem_insert, Finset.mem_singleton] using this
    have hbs : b ∈ s1 := by rw [hs1']; simp
    have has : a ∈ s1 := by rw [hs1']; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hA
    rcases hA with hA | hA
    · right; refine ⟨b, hbs, ?_⟩
      rw [hA]
      rcases hzop with h | h
      · left; rw [h]; exact Nat.land_comm _ _
      · right; rw [h]; exact Nat.lor_comm _ _
    · right; refine ⟨a, has, ?_⟩
      rw [hA]; exact hzop
  · left
    have ha : z1 = a := Finset.mem_singleton.mp hA
    rw [ha]
    unfold uopP at hzu
    split at hzu
    · exact Finset.mem_singleton.mp (Finset.mem_filter.mp hzu).1
    · exact absurd hzu (Finset.notMem_empty _)

theorem canon : ∀ k (s : Finset ℕ), live bopP uopP M60 k s → liveS k s 0 ∅ := by
  intro k; induction k with
  | zero => intro s h; exact h
  | succ k ih =>
    have Q : ∀ z1 (s A1 s1 : Finset ℕ), StepS s A1 z1 s1 → live bopP uopP M60 k s1 →
        liveS (k + 1) s 0 ∅ := by
      intro z1
      induction z1 using Nat.strong_induction_on with
      | _ z1 IH =>
        intro s A1 s1 hst hl
        rcases liveS_reprev k s1 (ih s1 hl) z1 s with h | ⟨j, hj, A2, z2, s2, hst2, hbad, hl2⟩
        · refine Or.inr ⟨A1, z1, s1, hst, ?_, h⟩
          intro hb; exact absurd hb.1 (Nat.not_lt_zero _)
        · obtain ⟨hr, hz, hlt⟩ := bad_indep hst hst2 hbad
          obtain ⟨s1', hsa, hsb⟩ := step_swap hst hst2 hr hz
          have hl1' : live bopP uopP M60 k s1' := live_le (live_of_step hsb hl2) (by omega)
          exact IH z2 hlt s A2 s1' hsa hl1'
    intro s h
    rcases step_of_live h with h | ⟨A, z, s', hst, hl⟩
    · exact Or.inl (ih s h)
    · exact Q z s A s' hst hl

theorem firstS : ∀ k (s : Finset ℕ) (pz : ℕ) (pD : Finset ℕ), liveS (k + 1) s pz pD →
    s = {M60} ∨ ∃ A z s', StepS s A z s' ∧ ¬ badS pz pD s z ∧ liveS k s' z s := by
  intro k; induction k with
  | zero =>
    intro s pz pD h
    rcases h with h | h
    · exact Or.inl h
    · exact Or.inr h
  | succ k ih =>
    intro s pz pD h
    rcases h with h | h
    · rcases ih s pz pD h with h1 | ⟨A, z, s', hst, hnb, tail⟩
      · exact Or.inl h1
      · exact Or.inr ⟨A, z, s', hst, hnb, Or.inl tail⟩
    · exact Or.inr h

end Canon

section CanonSearch

def crL (pz z : ℕ) (ws : List ℕ) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun x _ ih => orB (Nat.beq z (Nat.land x pz)) (orB (Nat.beq z (Nat.lor x pz)) ih)) ws

theorem crL_true {pz z : ℕ} : ∀ (ws : List ℕ) (x : ℕ), x ∈ ws → (z = x &&& pz ∨ z = x ||| pz) →
    crL pz z ws = true := by
  intro ws; induction ws with
  | nil => intro x hx; simp at hx
  | cons y t ih =>
    intro x hx hop
    change orB (Nat.beq z (Nat.land y pz)) (orB (Nat.beq z (Nat.lor y pz)) (crL pz z t)) = true
    rw [orB_eq, orB_eq]
    rcases List.mem_cons.mp hx with hxy | hx'
    · rw [← hxy]
      rcases hop with hop | hop
      · have e : Nat.beq z (Nat.land x pz) = true := by rw [hop]; exact Nat.beq_refl _
        rw [e]; rfl
      · have e : Nat.beq z (Nat.lor x pz) = true := by rw [hop]; exact Nat.beq_refl _
        rw [e]; simp
    · rw [ih x hx' hop]; simp

def couldReadT (pz z : ℕ) (ws : List ℕ) : Bool :=
  orB (Nat.beq z (Nat.xor M2 pz))
    (frc (Nat.land z pz) (fun t => Bool.rec false (crL pz z ws) (orB (Nat.beq t z) (Nat.beq t pz))))

theorem couldReadT_true {pz z : ℕ} {ws : List ℕ} (h : couldRead pz ws.toFinset z) :
    couldReadT pz z ws = true := by
  unfold couldReadT; simp only [orB_eq, frc_eq, brec]
  rcases h with h | ⟨x, hx, hop⟩
  · have e : Nat.beq z (Nat.xor M2 pz) = true := by rw [h]; exact Nat.beq_refl _
    rw [e]; rfl
  · have hc := crL_true ws x (List.mem_toFinset.mp hx) hop
    have ht : (Nat.beq (Nat.land z pz) z || Nat.beq (Nat.land z pz) pz) = true := by
      rcases hop with hop | hop
      · have e : Nat.land z pz = z := by
          rw [hop]; show (x &&& pz) &&& pz = x &&& pz
          rw [Nat.and_assoc, Nat.and_self]
        rw [e, Nat.beq_refl]; rfl
      · have e : Nat.land z pz = pz := by
          rw [hop]; show (x ||| pz) &&& pz = pz
          apply Nat.eq_of_testBit_eq; intro i
          simp only [Nat.testBit_land, Nat.testBit_lor]
          cases x.testBit i <;> cases pz.testBit i <;> rfl
        rw [e, Nat.beq_refl]; simp
    rw [ht, hc]; simp

def badT (pz : ℕ) (pS ws : List ℕ) (z : ℕ) : Bool :=
  Bool.rec
    (Bool.rec (Bool.rec true false (memN z pS)) false (couldReadT pz z ws))
    false (Nat.ble pz z)

theorem badT_true {pz : ℕ} {pS ws : List ℕ} {z : ℕ} (h : badT pz pS ws z = true) :
    z < pz ∧ couldReadT pz z ws = false ∧ z ∉ pS := by
  unfold badT at h
  simp only [brec, memN_eq] at h
  by_cases h1 : Nat.ble pz z = true
  · simp [h1] at h
  · simp [h1] at h
    have hnle : ¬ pz ≤ z := fun hle => h1 (Nat.ble_eq.mpr hle)
    exact ⟨by omega, h⟩

theorem brecT (p q : Bool) : Bool.rec (motive := fun _ => Bool) q true p = (p || q) := by
  cases p <;> rfl

theorem isFresh_notMem {w : ℕ} {ws : List ℕ} (h : isFresh w ws = true) : w ∉ ws := by
  unfold isFresh at h
  simp only [brec, memN_eq] at h
  intro hm
  simp at h
  exact h.2.2 hm

theorem keepChk_mem {t s : Bool} {c c' : List ℕ} (h : c' ∈ keepChk t s c) : c' = c := by
  unfold keepChk at h
  split at h
  · split at h
    · exact List.mem_singleton.mp h
    · simp at h
  · split at h
    · split at h
      · exact List.mem_singleton.mp h
      · simp at h
    · exact List.mem_singleton.mp h

theorem kidsBOne_tag {d : Bool} {maxNext sz : ℕ} {ws : List ℕ} {a b sa sb base : ℕ} {r : List ℕ} {w : ℕ}
    {c : List ℕ} (h : c ∈ kidsBOne d maxNext sz ws a b sa sb base r w) :
    isFresh w ws = true ∧ w ∈ c := by
  unfold kidsBOne at h
  split at h
  · rename_i hf
    refine ⟨hf, ?_⟩
    simp only [List.mem_append] at h
    rcases h with ((h | h) | h) | h
    all_goals
      split at h
      · rw [keepChk_mem h]; exact mem_ins.mpr (Or.inl rfl)
      · simp at h
  · simp at h

theorem kidsUOne_tag {d : Bool} {maxNext sz : ℕ} {ws : List ℕ} {a base : ℕ} {r : List ℕ}
    {c : List ℕ} (h : c ∈ kidsUOne d maxNext sz ws a base r) :
    isFresh (nneg a) ws = true ∧ nneg a ∈ c := by
  simp only [kidsUOne] at h
  split at h
  · rename_i hf
    refine ⟨hf, ?_⟩
    simp only [List.mem_append] at h
    rcases h with h | h
    all_goals
      split at h
      · rw [keepChk_mem h]; exact mem_ins.mpr (Or.inl rfl)
      · simp at h
  · simp at h

def tagK (w : ℕ) (L : List (List ℕ)) : List (ℕ × List ℕ) := L.map (fun c => (w, c))

theorem tagK_snd (w : ℕ) (L : List (List ℕ)) : (tagK w L).map Prod.snd = L := by
  simp [tagK]

theorem tagK_mem {w : ℕ} {L : List (List ℕ)} {p : ℕ × List ℕ} (h : p ∈ tagK w L) : p.1 = w ∧ p.2 ∈ L := by
  unfold tagK at h
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp h
  exact ⟨rfl, hc⟩

theorem tagK_any (w : ℕ) (L : List (List ℕ)) (g : ℕ → Bool) (next : ℕ → List ℕ → Bool) :
    (tagK w L).any (fun p => !g p.1 && next p.1 p.2) = (!g w && L.any (next w)) := by
  induction L with
  | nil => simp [tagK]
  | cons x t ih =>
    simp only [tagK, List.map_cons, List.any_cons] at ih ⊢
    rw [ih]; cases g w <;> simp

def bOneS (d : Bool) (maxNext sz : ℕ) (g : ℕ → Bool) (next : ℕ → List ℕ → Bool) (ws : List ℕ)
    (a b sa sb base : ℕ) (pre mid post : List ℕ) (w : ℕ) : Bool :=
  frc w (fun w2 => Bool.rec (bOne d maxNext sz (next w2) ws a b sa sb base pre mid post w2) false (g w2))

theorem bOneS_eq (d : Bool) (maxNext sz : ℕ) (g : ℕ → Bool) (next : ℕ → List ℕ → Bool) (ws : List ℕ)
    (a b sa sb base : ℕ) (pre mid post : List ℕ) (w : ℕ) :
    bOneS d maxNext sz g next ws a b sa sb base pre mid post w =
      (tagK w (kidsBOne d maxNext sz ws a b sa sb base (rOf pre mid post) w)).any
        (fun p => !g p.1 && next p.1 p.2) := by
  rw [tagK_any]
  simp only [bOneS, frc_eq, brec, bOne_eq]
  cases g w <;> simp

def bPairS (d : Bool) (maxNext sz : ℕ) (g : ℕ → Bool) (next : ℕ → List ℕ → Bool) (ws : List ℕ)
    (a b sa sb base : ℕ) (pre mid post : List ℕ) : Bool :=
  orB (bOneS d maxNext sz g next ws a b sa sb base pre mid post (Nat.land a b))
      (bOneS d maxNext sz g next ws a b sa sb base pre mid post (Nat.lor a b))

def innerKidsS (d : Bool) (maxNext sz : ℕ) (ws : List ℕ) (a sa : ℕ) (pre : List ℕ) (preCut : ℕ) :
    List ℕ → List ℕ → ℕ → List (ℕ × List ℕ)
  | [], _, _ => []
  | b :: post, mid, midCut =>
      tagK (Nat.land a b) (kidsBOne d maxNext sz ws a b sa (nsep d b)
        (Nat.lor (Nat.lor preCut midCut) (ncuts d post)) (rOf pre mid post) (Nat.land a b)) ++
      tagK (Nat.lor a b) (kidsBOne d maxNext sz ws a b sa (nsep d b)
        (Nat.lor (Nat.lor preCut midCut) (ncuts d post)) (rOf pre mid post) (Nat.lor a b)) ++
      innerKidsS d maxNext sz ws a sa pre preCut post (b :: mid) (Nat.lor midCut (nsep d b))

theorem innerAuxS_eq (d : Bool) (maxNext sz : ℕ) (g : ℕ → Bool) (next : ℕ → List ℕ → Bool) (ws : List ℕ)
    (a sa : ℕ) (pre : List ℕ) (preCut : ℕ) :
    ∀ rest mid midCut,
      innerAux d (bPairS d maxNext sz g next ws) a sa pre preCut rest mid midCut =
        (innerKidsS d maxNext sz ws a sa pre preCut rest mid midCut).any
          (fun p => !g p.1 && next p.1 p.2) := by
  intro rest; induction rest with
  | nil => intro _ _; rfl
  | cons b post ih =>
    intro mid midCut
    change Bool.rec (motive := fun _ => Bool)
      (innerAux d (bPairS d maxNext sz g next ws) a sa pre preCut post (b :: mid) (Nat.lor midCut (nsep d b))) true
      (bPairS d maxNext sz g next ws a b sa (nsep d b) (Nat.lor (Nat.lor preCut midCut) (ncuts d post)) pre mid post) = _
    rw [brecT, ih]; simp only [innerKidsS, bPairS, orB_eq, bOneS_eq, List.any_append]

theorem innerKidsS_snd (d : Bool) (maxNext sz : ℕ) (ws : List ℕ) (a sa : ℕ) (pre : List ℕ) (preCut : ℕ) :
    ∀ rest mid midCut,
      (innerKidsS d maxNext sz ws a sa pre preCut rest mid midCut).map Prod.snd =
        innerKids d maxNext sz ws a sa pre preCut rest mid midCut := by
  intro rest; induction rest with
  | nil => intro _ _; rfl
  | cons b post ih =>
    intro mid midCut
    simp only [innerKidsS, innerKids, List.map_append, tagK_snd, ih]

theorem innerKidsS_tag {d : Bool} {maxNext sz : ℕ} {ws : List ℕ} {a sa : ℕ} {pre : List ℕ} {preCut : ℕ} :
    ∀ rest mid midCut (p : ℕ × List ℕ),
      p ∈ innerKidsS d maxNext sz ws a sa pre preCut rest mid midCut →
        isFresh p.1 ws = true ∧ p.1 ∈ p.2 := by
  intro rest; induction rest with
  | nil => intro _ _ p hp; simp [innerKidsS] at hp
  | cons b post ih =>
    intro mid midCut p hp
    simp only [innerKidsS, List.mem_append] at hp
    rcases hp with (hp | hp) | hp
    · obtain ⟨h1, h2⟩ := tagK_mem hp
      rw [h1]; exact kidsBOne_tag h2
    · obtain ⟨h1, h2⟩ := tagK_mem hp
      rw [h1]; exact kidsBOne_tag h2
    · exact ih _ _ p hp

def outerKidsS (d : Bool) (maxNext sz : ℕ) (ws : List ℕ) : List ℕ → List ℕ → ℕ → List (ℕ × List ℕ)
  | [], _, _ => []
  | a :: rest, pre, preCut =>
      innerKidsS d maxNext sz ws a (nsep d a) pre preCut rest [] 0 ++
      outerKidsS d maxNext sz ws rest (a :: pre) (Nat.lor preCut (nsep d a))

theorem outerAuxS_eq (d : Bool) (maxNext sz : ℕ) (g : ℕ → Bool) (next : ℕ → List ℕ → Bool) (ws : List ℕ) :
    ∀ rem pre preCut,
      outerAux d (bPairS d maxNext sz g next ws) rem pre preCut =
        (outerKidsS d maxNext sz ws rem pre preCut).any (fun p => !g p.1 && next p.1 p.2) := by
  intro rem; induction rem with
  | nil => intro _ _; rfl
  | cons a rest ih =>
    intro pre preCut
    change Bool.rec (motive := fun _ => Bool)
      (outerAux d (bPairS d maxNext sz g next ws) rest (a :: pre) (Nat.lor preCut (nsep d a))) true
      (innerAux d (bPairS d maxNext sz g next ws) a (nsep d a) pre preCut rest [] 0) = _
    rw [brecT, ih, innerAuxS_eq]; simp only [outerKidsS, List.any_append]

theorem outerKidsS_snd (d : Bool) (maxNext sz : ℕ) (ws : List ℕ) :
    ∀ rem pre preCut,
      (outerKidsS d maxNext sz ws rem pre preCut).map Prod.snd = outerKids d maxNext sz ws rem pre preCut := by
  intro rem; induction rem with
  | nil => intro _ _; rfl
  | cons a rest ih =>
    intro pre preCut
    simp only [outerKidsS, outerKids, List.map_append, innerKidsS_snd, ih]

theorem outerKidsS_tag {d : Bool} {maxNext sz : ℕ} {ws : List ℕ} :
    ∀ rem pre preCut (p : ℕ × List ℕ),
      p ∈ outerKidsS d maxNext sz ws rem pre preCut → isFresh p.1 ws = true ∧ p.1 ∈ p.2 := by
  intro rem; induction rem with
  | nil => intro _ _ p hp; simp [outerKidsS] at hp
  | cons a rest ih =>
    intro pre preCut p hp
    simp only [outerKidsS, List.mem_append] at hp
    rcases hp with hp | hp
    · exact innerKidsS_tag _ _ _ p hp
    · exact ih _ _ p hp

def uOneS (d : Bool) (maxNext sz : ℕ) (g : ℕ → Bool) (next : ℕ → List ℕ → Bool) (ws : List ℕ)
    (a base : ℕ) (pre post : List ℕ) : Bool :=
  frc (nneg a) (fun w2 => Bool.rec (uOne d maxNext sz (next w2) ws a base pre post) false (g w2))

theorem uOneS_eq (d : Bool) (maxNext sz : ℕ) (g : ℕ → Bool) (next : ℕ → List ℕ → Bool) (ws : List ℕ)
    (a base : ℕ) (pre post : List ℕ) :
    uOneS d maxNext sz g next ws a base pre post =
      (tagK (nneg a) (kidsUOne d maxNext sz ws a base (pre.reverse ++ post))).any
        (fun p => !g p.1 && next p.1 p.2) := by
  rw [tagK_any]
  simp only [uOneS, frc_eq, brec, uOne_eq]
  cases g (nneg a) <;> simp

def uAuxS (d : Bool) (maxNext sz : ℕ) (g : ℕ → Bool) (next : ℕ → List ℕ → Bool) (ws : List ℕ)
    (rest pre : List ℕ) (preCut : ℕ) : Bool :=
  List.rec (motive := fun _ => List ℕ → ℕ → Bool) (fun _ _ => false)
    (fun a post ih pre preCut =>
      Bool.rec (ih (a :: pre) (Nat.lor preCut (nsep d a))) true
        (uOneS d maxNext sz g next ws a (Nat.lor preCut (ncuts d post)) pre post))
    rest pre preCut

def uKidsS (d : Bool) (maxNext sz : ℕ) (ws : List ℕ) : List ℕ → List ℕ → ℕ → List (ℕ × List ℕ)
  | [], _, _ => []
  | a :: post, pre, preCut =>
      tagK (nneg a) (kidsUOne d maxNext sz ws a (Nat.lor preCut (ncuts d post)) (pre.reverse ++ post)) ++
      uKidsS d maxNext sz ws post (a :: pre) (Nat.lor preCut (nsep d a))

theorem uAuxS_eq (d : Bool) (maxNext sz : ℕ) (g : ℕ → Bool) (next : ℕ → List ℕ → Bool) (ws : List ℕ) :
    ∀ rem pre preCut,
      uAuxS d maxNext sz g next ws rem pre preCut =
        (uKidsS d maxNext sz ws rem pre preCut).any (fun p => !g p.1 && next p.1 p.2) := by
  intro rem; induction rem with
  | nil => intro _ _; rfl
  | cons a post ih =>
    intro pre preCut
    change Bool.rec (motive := fun _ => Bool)
      (uAuxS d maxNext sz g next ws post (a :: pre) (Nat.lor preCut (nsep d a))) true
      (uOneS d maxNext sz g next ws a (Nat.lor preCut (ncuts d post)) pre post) = _
    rw [brecT, ih, uOneS_eq]; simp only [uKidsS, List.any_append]

theorem uKidsS_snd (d : Bool) (maxNext sz : ℕ) (ws : List ℕ) :
    ∀ rem pre preCut,
      (uKidsS d maxNext sz ws rem pre preCut).map Prod.snd = uKids d maxNext sz ws rem pre preCut := by
  intro rem; induction rem with
  | nil => intro _ _; rfl
  | cons a post ih =>
    intro pre preCut
    simp only [uKidsS, uKids, List.map_append, tagK_snd, ih]

theorem uKidsS_tag {d : Bool} {maxNext sz : ℕ} {ws : List ℕ} :
    ∀ rem pre preCut (p : ℕ × List ℕ),
      p ∈ uKidsS d maxNext sz ws rem pre preCut → isFresh p.1 ws = true ∧ p.1 ∈ p.2 := by
  intro rem; induction rem with
  | nil => intro _ _ p hp; simp [uKidsS] at hp
  | cons a post ih =>
    intro pre preCut p hp
    simp only [uKidsS, List.mem_append] at hp
    rcases hp with hp | hp
    · obtain ⟨h1, h2⟩ := tagK_mem hp
      rw [h1]; exact kidsUOne_tag h2
    · exact ih _ _ p hp

def kidsLS (k1 : ℕ) (ws : List ℕ) : List (ℕ × List ℕ) :=
  if !NT || Nat.beq (len ws) (Nat.succ (Nat.succ k1)) then
    if Nat.beq (ncuts false ws) M60 then outerKidsS false (Nat.succ k1) (len ws) ws ws [] 0 else []
  else
    outerKidsS true (Nat.succ k1) (len ws) ws ws [] 0 ++ uKidsS true (Nat.succ k1) (len ws) ws ws [] 0

def stepFS (k1 : ℕ) (g : ℕ → Bool) (next : ℕ → List ℕ → Bool) (ws : List ℕ) : Bool :=
  orB (isGoal ws)
    (Bool.rec
      (orB (outerAux true (bPairS true (Nat.succ k1) (len ws) g next ws) ws [] 0)
           (uAuxS true (Nat.succ k1) (len ws) g next ws ws [] 0))
      (Bool.rec false (outerAux false (bPairS false (Nat.succ k1) (len ws) g next ws) ws [] 0)
        (Nat.beq (ncuts false ws) M60))
      (Bool.rec true (Nat.beq (len ws) (Nat.succ (Nat.succ k1))) NT))

theorem stepFS_eq (k1 : ℕ) (g : ℕ → Bool) (next : ℕ → List ℕ → Bool) (ws : List ℕ) :
    stepFS k1 g next ws =
      ((ws == [M60]) || (kidsLS k1 ws).any (fun p => !g p.1 && next p.1 p.2)) := by
  unfold stepFS kidsLS
  rw [orB_eq, isGoal_eq]
  congr 1
  simp only [brec, orB_eq, outerAuxS_eq, uAuxS_eq]
  cases NT <;> cases Nat.beq (len ws) (Nat.succ (Nat.succ k1)) <;>
    cases Nat.beq (ncuts false ws) M60 <;> simp

theorem kidsLS_snd (k1 : ℕ) (ws : List ℕ) : (kidsLS k1 ws).map Prod.snd = kidsL k1 ws := by
  simp only [kidsLS, kidsL]
  cases NT <;> cases Nat.beq (len ws) (Nat.succ (Nat.succ k1)) <;>
    cases Nat.beq (ncuts false ws) M60 <;> simp [outerKidsS_snd, uKidsS_snd]

theorem kidsLS_tag {k1 : ℕ} {ws : List ℕ} {p : ℕ × List ℕ} (hp : p ∈ kidsLS k1 ws) :
    isFresh p.1 ws = true ∧ p.1 ∈ p.2 := by
  unfold kidsLS at hp
  split at hp
  · split at hp
    · exact outerKidsS_tag _ _ _ p hp
    · simp at hp
  · rcases List.mem_append.mp hp with h | h
    · exact outerKidsS_tag _ _ _ p h
    · exact uKidsS_tag _ _ _ p h

def nopt1S : ℕ → ℕ → List ℕ → List ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → List ℕ → List ℕ → Bool)
    (fun _ _ ws => reach1 ws)
    (fun k ih pz pS ws => stepFS (Nat.succ k) (badT pz pS ws) (fun z c => ih z ws c) ws)

def noptS : ℕ → ℕ → List ℕ → List ℕ → Bool
  | 0, _, _, ws => isGoal ws
  | k + 1, pz, pS, ws => nopt1S k pz pS ws

theorem kids_of_step {k : ℕ} {ws : List ℕ} (hn : ws.Nodup)
    (h : live bopP uopP M60 (k + 2) ws.toFinset) {A : Finset ℕ} {z : ℕ} {s' : Finset ℕ}
    (hst : StepS ws.toFinset A z s') (tail : live bopP uopP M60 (k + 1) s') :
    ∃ c ∈ kidsL (k + 1) ws, c.Nodup ∧ c.toFinset = s' := by
  obtain ⟨g, hout, rest, hs, rfl⟩ := hst
  rcases g with ⟨a, b, hab, rfl, hz⟩ | ⟨a, rfl, hz⟩
  · have hs' : ws.toFinset = insert a (insert b rest) := by
      rw [hs]; ext x; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
    exact kids_bin hn h (by rw [hs']; simp) (by rw [hs']; simp) hab hz hout hs' tail
  · have hs' : ws.toFinset = insert a rest := by
      rw [hs]; ext x; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    exact kids_un hn (by rw [hs']; simp) hz hout hs' tail

theorem noptS_complete : ∀ k (ws : List ℕ) (pz : ℕ) (pD : List ℕ), ws.Nodup →
    liveS k ws.toFinset pz pD.toFinset → noptS k pz pD ws = true := by
  intro k; induction k with
  | zero =>
    intro ws pz pD hn h
    have h' : ws.toFinset = {M60} := h
    simp [noptS, isGoal_eq, singleton_list hn h']
  | succ k ih =>
    cases k with
    | zero => exact fun ws pz pD hn h => reach1_complete hn (liveS_live 1 _ _ _ h)
    | succ k =>
      intro ws pz pD hn h
      change stepFS (k + 1) (badT pz pD ws) (fun z c => nopt1S k z ws c) ws = true
      rw [stepFS_eq, Bool.or_eq_true]
      by_cases hg : ws = [M60]
      · left; simp [hg]
      · right; rw [List.any_eq_true]
        rcases firstS (k + 1) ws.toFinset pz pD.toFinset h with hgoal | ⟨A, z, s', hst, hnb, tail⟩
        · exact absurd (singleton_list hn hgoal) hg
        · obtain ⟨c, hc, hnc, hfc⟩ :=
            kids_of_step hn (liveS_live _ _ _ _ h) hst (liveS_live _ _ _ _ tail)
          rw [← kidsLS_snd] at hc
          obtain ⟨⟨w, c'⟩, hp, hpc⟩ := List.mem_map.mp hc
          have hcc : c' = c := hpc
          obtain ⟨hfr, hwc⟩ := kidsLS_tag hp
          obtain ⟨_, hout, rest, hs, hs'⟩ := hst
          have hall : ∀ x ∈ c, x = z ∨ x ∈ ws := by
            intro x hx
            have hx' : x ∈ c.toFinset := List.mem_toFinset.mpr hx
            rw [hfc, hs'] at hx'
            rcases Finset.mem_insert.mp hx' with h1 | h1
            · exact Or.inl h1
            · right; apply List.mem_toFinset.mp; rw [hs]; exact Finset.mem_union_right _ h1
          have hwz : w = z := by
            have hwc' : w ∈ c := hcc ▸ hwc
            rcases hall w hwc' with h1 | h1
            · exact h1
            · exact absurd h1 (isFresh_notMem hfr)
          have hchild : nopt1S k z ws c = true := by
            have hl : liveS (k + 1) c.toFinset z ws.toFinset := by rw [hfc]; exact tail
            exact ih c z ws hnc hl
          have hbad : badT pz pD ws z = false := by
            cases hb : badT pz pD ws z
            · rfl
            · exfalso
              obtain ⟨h1, h4, h2⟩ := badT_true hb
              apply hnb
              refine ⟨h1, fun hm => h2 (List.mem_toFinset.mp hm), ?_⟩
              intro hcr
              rw [couldReadT_true hcr] at h4
              exact absurd h4 (by decide)
          refine ⟨(w, c'), hp, ?_⟩
          show (!badT pz pD ws w && nopt1S k w ws c') = true
          rw [hwz, hcc, hbad, hchild]; rfl

def noptC (k : ℕ) (ws : List ℕ) : Bool := noptS k 0 [] ws

theorem noptC_complete (k : ℕ) (ws : List ℕ) (hn : ws.Nodup)
    (h : live bopP uopP M60 k ws.toFinset) : noptC k ws = true :=
  noptS_complete k ws 0 [] hn (by rw [List.toFinset_nil]; exact canon k _ h)

end CanonSearch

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

def rows2P : List (Fin 6 × Fin 6) := [(0,1),(0,2),(0,3),(0,4),(0,5),(1,1),(1,2),(1,3),(2,0),(3,0),(3,1),(3,2),(3,3),(3,4),(4,5),(5,2),(0,1),(0,2),(0,3),(0,4),(0,5),(1,1),(1,2),(1,3),(2,0),(3,0),(3,1),(3,2),(3,3),(3,4),(4,5),(5,2),(0,1),(0,2),(0,3),(0,4),(0,5),(1,1),(1,2),(1,3),(2,0),(3,0),(3,1),(3,2),(3,3),(3,4),(4,5),(5,2),(0,1),(0,3),(0,4),(0,5),(1,1),(1,2),(1,3),(2,0),(3,0),(3,1),(3,3),(3,4),(4,5),(5,2),(0,4),(0,5),(1,1),(1,2),(1,3),(2,0),(3,0),(3,4),(4,5),(5,2),(1,1),(1,3),(2,0),(4,5),(5,2),(2,0),(4,5),(5,2),(2,0),(4,5),(2,0),(4,5),(0,0),(0,0),(0,0),(0,0),(0,0),(1,0),(1,0),(1,0),(0,0),(0,0),(2,1),(2,2),(2,3),(1,4),(1,5),(2,2),(2,1),(2,2),(2,3),(1,4),(1,5),(1,4),(1,4),(1,4),(1,0),(1,0),(3,5),(3,5),(3,5),(2,4),(2,5),(4,2),(4,1),(4,2),(4,3),(2,4),(2,5),(1,5),(1,5),(1,5),(2,1),(3,5),(4,1),(4,2),(4,3),(3,5),(3,5),(5,0),(5,1),(5,3),(4,4),(3,5),(2,1),(2,2),(2,3),(2,2),(4,0),(5,1),(5,3),(4,4),(4,0),(5,1),(5,4),(5,5),(4,1),(4,2),(4,3),(2,3),(5,0),(5,4),(4,1),(5,3),(5,1),(5,3),(2,4),(4,2),(5,4),(2,5),(4,3),(5,5),(4,0),(4,4),(5,0),(5,5)]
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

def INP2P : List ℕ := [bigNat_4,bigNat_5,bigNat_6,bigNat_7,bigNat_8,bigNat_9,bigNat_10,bigNat_11,bigNat_12,bigNat_13,bigNat_14,bigNat_15]
def okRoot (l : List ℕ) : Bool :=
  !l.isEmpty && Nat.ble l.length (12 + 1) &&
    Nat.beq (ncuts (NT && !Nat.beq l.length (12 + 1)) l) M60 &&
    (if NT && Nat.beq l.length 12 then disjPair l else true)
def ROOTS : List (List ℕ) := INP2P.sublists.filter okRoot

lemma hX2P_len : X2P.length = 2 * P := by decide +kernel
lemma hX2P_wlen : ∀ w ∈ X2P, w.length = 12 := by decide +kernel
lemma hINP2P_nd : INP2P.Nodup := by decide +kernel
lemma hINP2P_cov : (List.range 12).all (fun i =>
    let x := beh X2P i
    Nat.beq x 0 || Nat.beq x M2 || INP2P.contains x) = true := by decide +kernel
lemma hGOAL_eq : enc (rows2P.map (fun p => (4839969726 : ℕ).testBit (6 * p.1.val + p.2.val))) = M60 := by decide +kernel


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
  av.sublists.all (fun l => !viable k l || !noptC k l)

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
  simp [live_viable nd h', noptC_complete k l nd h'] at chk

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

def plans : List (ℕ × ℕ × ℕ × ℕ) :=
  [(2015,1675,8,95), (2031,485,7,97), (2039,934,3,84), (2043,1449,7,89),
   (2045,1449,7,89), (2046,934,3,84), (2047,485,7,97), (3039,898,3,114),
   (3055,485,7,97), (3063,934,3,84), (3067,938,3,84), (3069,928,3,114),
   (3070,946,3,84), (3071,930,8,84), (3423,1026,9,95), (3439,1321,5,94),
   (3447,1314,9,114), (3451,1321,5,116), (3453,304,8,114), (3454,1314,4,110),
   (3455,1026,4,115), (3551,1409,14,98), (3567,1449,7,89), (3575,1446,2,84),
   (3579,1449,7,89), (3581,428,2,84), (3582,1458,2,84), (3583,1442,8,84),
   (3807,654,1,84), (3823,1675,8,95), (3831,1702,1,84), (3835,1675,8,95),
   (3837,684,1,84), (3838,1714,1,84), (3839,1698,8,84), (3935,1793,14,98),
   (3951,1833,5,89), (3959,1830,0,84), (3963,1833,5,89), (3965,812,0,84),
   (3966,1842,0,84), (3967,1826,8,84), (3999,1675,8,95), (4015,1449,7,89),
   (4023,946,3,84), (4027,938,3,84), (4029,1449,7,89), (4030,946,3,84),
   (4031,938,3,84), (4063,642,9,95), (4079,485,7,97), (4087,934,3,84),
   (4091,938,3,84), (4093,672,4,115), (4094,946,3,84), (4095,1442,8,96)]

def plan (l : List ℕ) : ℕ × ℕ × ℕ :=
  let key := enc (INP2P.map (fun x => l.contains x))
  ((plans.find? (fun v => v.1 == key)).getD (0,0,0,P)).2

def checkRoot (l : List ℕ) : Bool :=
  let r := plan l
  checkPlan l (M2 ^^^ maskOf r.1 INP2P) r.2.1 r.2.2

def NL (k : ℕ) (ws : List ℕ) : Prop :=
  ws.Nodup → live bopP uopP M60 k ws.toFinset → False

def ANL (k : ℕ) (L : List (List ℕ)) : Prop := ∀ ws ∈ L, NL k ws

theorem anl_single {k : ℕ} {ws : List ℕ} (h : NL k ws) : ANL k [ws] := by
  intro x hx
  rw [List.mem_singleton] at hx
  rw [hx]
  exact h

theorem anl_of_nopt {k : ℕ} {L : List (List ℕ)}
    (h : L.all (fun c => !noptC k c) = true) : ANL k L := by
  intro ws hws hn hl
  have h1 := List.all_eq_true.mp h ws hws
  rw [noptC_complete k ws hn hl] at h1
  exact absurd h1 (by decide)

theorem anl_first {k : ℕ} (L : List (List ℕ)) (n : ℕ)
    (h1 : ANL k (L.take n)) (h2 : ANL k (L.drop n)) : ANL k L := by
  intro ws hws
  have h : ws ∈ L.take n ++ L.drop n := by
    rw [List.take_append_drop]
    exact hws
  rcases List.mem_append.mp h with h | h
  · exact h1 ws h
  · exact h2 ws h

theorem anl_next {k : ℕ} (L : List (List ℕ)) (a n : ℕ)
    (h1 : ANL k ((L.drop a).take n)) (h2 : ANL k (L.drop (a + n))) : ANL k (L.drop a) := by
  have h2' : ANL k ((L.drop a).drop n) := by rwa [List.drop_drop]
  exact anl_first (L.drop a) n h1 h2'

theorem anl_expand {k : ℕ} {L : List (List ℕ)}
    (h1 : L.all (fun ws => !(ws == [M60])) = true)
    (h2 : ANL (k + 1) (expand (k + 1) L)) : ANL (k + 2) L := by
  intro ws hws hn hl
  have hng : ws ≠ [M60] := by
    intro e
    have h := List.all_eq_true.mp h1 ws hws
    simp [e] at h
  obtain ⟨c, hc, hnc, hlc⟩ := step_kidsL hn hl hng
  exact h2 c (List.mem_flatMap.mpr ⟨ws, hws, hc⟩) hnc hlc

theorem nl_restrict {k k' : ℕ} {ws : List ℕ} {keep p q : ℕ}
    (h1 : p < P ∧ P ≤ q ∧ q < 2 * P)
    (h2 : (survivors (project keep p q) ws).Nodup)
    (h3 : k - lost (project keep p q) ws.toFinset = k')
    (h4 : ANL k' ((survivors (project keep p q) ws).sublists.filter (fun s => viable k' s))) :
    NL k ws := by
  intro _ hl
  obtain ⟨j, hj, hb⟩ := restrict_live (project_hom (keep := keep) h1.1 h1.2.1 h1.2.2) hl
  have hb' : build bopP uopP M60 k' (survivors (project keep p q) ws).toFinset := by
    rw [survivors_pool]
    exact build_mono hb (by omega)
  obtain ⟨S, hS, h⟩ := compress hb'
  have hlS : ((survivors (project keep p q) ws).filter (fun x => decide (x ∈ S))).toFinset = S := by
    ext x
    simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    exact ⟨fun h => h.2, fun h => ⟨List.mem_toFinset.mp (hS h), h⟩⟩
  have nd : ((survivors (project keep p q) ws).filter (fun x => decide (x ∈ S))).Nodup := h2.filter _
  have h' : live bopP uopP M60 k'
      ((survivors (project keep p q) ws).filter (fun x => decide (x ∈ S))).toFinset := by
    rw [hlS]
    exact h
  exact h4 _ (List.mem_filter.mpr ⟨List.mem_sublists.mpr List.filter_sublist, live_viable nd h'⟩) nd h'

def pickM : List ℕ → ℕ → List ℕ
  | [], _ => []
  | x :: xs, m => if m.testBit 0 then x :: pickM xs (m >>> 1) else pickM xs (m >>> 1)

def rkids (keep p q : ℕ) (ms : List ℕ) (L : List (List ℕ)) : List (List ℕ) :=
  L.flatMap (fun ws => ms.map (pickM (survivors (project keep p q) ws)))

def rchk (keep p q k k' : ℕ) (ms : List ℕ) (ws : List ℕ) : Bool :=
  decide ((survivors (project keep p q) ws).Nodup) &&
  decide (k - lost (project keep p q) ws.toFinset = k') &&
  decide ((survivors (project keep p q) ws).sublists.filter (fun s => viable k' s) =
    ms.map (pickM (survivors (project keep p q) ws)))

theorem anl_restrict {k k' keep p q : ℕ} {ms : List ℕ} {L : List (List ℕ)}
    (h1 : p < P ∧ P ≤ q ∧ q < 2 * P)
    (h2 : L.all (rchk keep p q k k' ms) = true)
    (h4 : ANL k' (rkids keep p q ms L)) : ANL k L := by
  intro ws hws
  have hc := List.all_eq_true.mp h2 ws hws
  simp only [rchk, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨hnd, hlost⟩, hv⟩ := hc
  refine nl_restrict h1 hnd hlost ?_
  rw [hv]
  intro l hl
  exact h4 l (List.mem_flatMap.mpr ⟨ws, hws, hl⟩)

theorem anl_rkids_nil (k' keep p q : ℕ) (L : List (List ℕ)) : ANL k' (rkids keep p q [] L) := by
  intro l hl
  simp [rkids] at hl

theorem anl_of_checkRoot {L : List (List ℕ)} (h : L.all checkRoot = true) : ANL 12 L := by
  intro l hl _ hlive
  have hc : checkRoot l = true := List.all_eq_true.mp h l hl
  exact @checkPlan_sound l (M2 ^^^ maskOf (plan l).1 INP2P) (plan l).2.1 (plan l).2.2 hc hlive

def Snd (c : ℕ → List (List ℕ) → Bool) : Prop := ∀ k L, c k L = true → ANL k L

def cL (k : ℕ) (L : List (List ℕ)) : Bool := L.all (fun c => !noptC k c)

def cS (n : ℕ) (a b : ℕ → List (List ℕ) → Bool) (k : ℕ) (L : List (List ℕ)) : Bool :=
  a k (L.take n) && b k (L.drop n)

def cE (t : ℕ → List (List ℕ) → Bool) (k : ℕ) (L : List (List ℕ)) : Bool :=
  decide (2 ≤ k) && L.all (fun ws => !(ws == [M60])) && t (k - 1) (expand (k - 1) L)

def cR (kill p q k' : ℕ) (t : ℕ → List (List ℕ) → Bool) (k : ℕ) (L : List (List ℕ)) : Bool :=
  decide (p < P ∧ P ≤ q ∧ q < 2 * P) &&
  L.all (fun ws =>
    decide ((survivors (project (M2 ^^^ maskOf kill INP2P) p q) ws).Nodup) &&
    decide (k - lost (project (M2 ^^^ maskOf kill INP2P) p q) ws.toFinset = k')) &&
  t k' (L.flatMap (fun ws =>
    (survivors (project (M2 ^^^ maskOf kill INP2P) p q) ws).sublists.filter (fun s => viable k' s)))

theorem sL : Snd cL := by
  intro k L h
  exact anl_of_nopt h

theorem sS (n : ℕ) {a b : ℕ → List (List ℕ) → Bool} (ha : Snd a) (hb : Snd b) : Snd (cS n a b) := by
  intro k L h
  simp only [cS, Bool.and_eq_true] at h
  exact anl_first L n (ha k _ h.1) (hb k _ h.2)

theorem sE {t : ℕ → List (List ℕ) → Bool} (ht : Snd t) : Snd (cE t) := by
  intro k L h
  simp only [cE, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hk, hg⟩, hc⟩ := h
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
  have e : j + 2 - 1 = j + 1 := by omega
  rw [e] at hc
  exact anl_expand hg (ht _ _ hc)

theorem sR (kill p q k' : ℕ) {t : ℕ → List (List ℕ) → Bool} (ht : Snd t) : Snd (cR kill p q k' t) := by
  intro k L h
  simp only [cR, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  intro ws hws
  have h2' := List.all_eq_true.mp h2 ws hws
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h2'
  refine nl_restrict h1 h2'.1 h2'.2 ?_
  intro l hl
  exact ht _ _ h3 l (List.mem_flatMap.mpr ⟨ws, hws, hl⟩)

theorem snd_use {c : ℕ → List (List ℕ) → Bool} (h : Snd c) (k : ℕ) (L : List (List ℕ))
    (hc : c k L = true) : ANL k L := h k L hc

def c0R : List ℕ := [bigNat_4,bigNat_5,bigNat_6,bigNat_7,bigNat_8,bigNat_10,bigNat_12,bigNat_14,bigNat_15]
def c0V : List (List ℕ) :=
  rkids (M2 ^^^ maskOf 1026 INP2P) 9 95 [127] [c0R]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0_n2 : ANL 9 ((expand 9 c0V).take 1) :=
  snd_use (sR 3098 0 84 6 sL) 9 ((expand 9 c0V).take 1) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0_n3 : ANL 9 (((expand 9 c0V).drop 1).take 2) :=
  snd_use (sS 1 (sR 1298 8 110 7 (sE (sS 11 (sS 6 (sS 2 (sS 1 (sR 3346 8 84 5 sL) (sR 3354 0 84 4 sL)) sL) (sS 2 (sS 1 (sR 1338 0 84 3 sL) sL) (sS 1 (sR 1362 0 94 4 sL) sL))) (sS 5 sL (sS 2 sL (sS 1 sL (sS 1 (sR 3354 0 94 4 sL) (sR 3354 0 84 4 sL)))))))) (sR 1095 10 110 5 sL)) 9 (((expand 9 c0V).drop 1).take 2) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0_n4 : ANL 9 (((expand 9 c0V).drop 3).take 1) :=
  snd_use (sR 1298 8 84 7 (sE (sS 10 sL (sS 5 (sS 2 (sS 1 (sR 1334 0 84 4 sL) sL) sL) sL)))) 9 (((expand 9 c0V).drop 3).take 1) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0_n5 : ANL 9 (((expand 9 c0V).drop 4).take 2) :=
  snd_use (sS 1 (sR 1286 9 110 7 (sE (sS 10 sL (sS 5 (sS 2 sL (sS 1 sL (sS 1 (sR 48 0 89 4 sL) sL))) sL)))) (sR 11 8 94 6 sL)) 9 (((expand 9 c0V).drop 4).take 2) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0_n6 : ANL 9 (((expand 9 c0V).drop 6).take 1) :=
  snd_use (sR 3594 8 95 7 (sE (sS 10 sL (sS 5 (sS 2 (sS 1 (sR 3598 0 84 4 sL) sL) sL) sL)))) 9 (((expand 9 c0V).drop 6).take 1) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0_n7 : ANL 9 (((expand 9 c0V).drop 7).take 1) :=
  snd_use (sR 16 0 110 8 (sE (sS 17 (sS 8 (sS 4 (sS 2 (sS 1 (sR 3354 0 84 4 sL) (sR 3354 0 84 4 sL)) (sS 1 (sR 294 0 84 4 sL) (sR 294 0 110 4 sL))) (sS 2 (sS 1 (sR 3098 0 95 5 sL) (sE (sS 11 (sS 7 sL (sS 2 (sS 1 (sR 3078 0 84 4 sL) sL) sL)) sL))) sL)) (sS 4 (sS 2 (sS 1 sL (sR 3346 0 84 5 sL)) (sS 1 (sR 3098 0 84 5 sL) (sR 1286 0 84 4 sL))) (sS 2 (sS 1 (sR 1282 0 94 6 sL) (sR 3098 0 84 5 sL)) (sS 1 (sR 1282 0 84 6 sL) (sS 1 (sE (sS 3 (sS 1 (sR 1286 0 84 4 sL) (sS 1 sL (sR 1282 0 84 5 sL))) sL)) (sR 3098 0 84 5 sL)))))) (sS 9 (sS 4 (sS 2 (sS 1 (sR 3098 0 84 5 sL) (sR 2064 0 84 6 sL)) (sS 1 (sR 3098 0 84 5 sL) sL)) (sS 2 (sS 1 (sR 3098 0 84 5 sL) (sR 3098 0 84 5 sL)) (sS 1 (sR 2075 8 94 4 sL) (sS 1 (sR 2075 8 95 4 sL) (sR 1286 0 84 5 sL))))) (sS 4 (sS 2 (sS 1 (sR 1306 0 84 5 sL) sL) (sS 1 (sR 3098 0 84 5 sL) (sR 3098 0 84 5 sL))) (sS 2 (sS 1 (sR 3098 0 84 5 sL) (sR 3098 0 84 5 sL)) (sS 1 (sR 3098 0 95 5 sL) (sS 1 sL (sR 3098 0 84 5 sL))))))))) 9 (((expand 9 c0V).drop 7).take 1) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0_n8 : ANL 9 (((expand 9 c0V).drop 8).take 3) :=
  snd_use (sS 1 (sE (sS 6 (sS 3 (sS 1 (sR 3354 0 84 4 sL) (sS 1 (sR 310 0 84 4 sL) (sE (sS 3 (sS 1 (sR 3082 0 95 5 sL) sL) (sS 2 (sS 1 (sR 3098 0 84 4 sL) (sR 1351 10 110 4 sL)) (sS 1 (sR 2064 0 84 5 sL) (sR 16 0 84 6 sL))))))) (sS 1 (sR 1298 0 84 6 sL) (sS 1 (sR 2187 8 140 5 sL) (sR 1351 10 110 4 sL)))) (sS 3 (sS 1 (sE (sS 3 (sS 1 (sR 3338 0 84 4 sL) (sS 1 (sR 1286 0 84 5 sL) sL)) (sS 2 (sS 1 (sR 2 0 84 7 sL) (sR 2059 8 94 4 sL)) sL))) (sS 1 (sR 1095 10 110 5 sL) (sR 3370 0 84 4 sL))) (sS 2 (sS 1 (sR 1351 10 110 4 sL) (sR 1095 10 110 5 sL)) (sS 1 (sE (sS 4 (sS 2 (sS 1 (sR 1298 0 84 5 sL) (sR 16 0 84 6 sL)) (sS 1 (sR 1338 0 84 3 sL) (sR 1347 10 94 4 sL))) (sS 2 (sS 1 sL (sR 75 14 94 4 sL)) (sS 1 (sR 1347 10 94 4 sL) (sS 1 (sR 75 14 94 4 sL) (sE (sS 2 (sS 1 sL (sR 1338 0 84 3 sL)) sL))))))) (sE (sS 4 (sS 2 (sS 1 (sR 2064 0 84 5 sL) (sR 3354 0 84 4 sL)) (sS 1 (sR 16 1 84 6 sL) (sR 1127 10 110 3 sL))) (sS 2 (sS 1 (sR 1 5 89 6 sL) sL) (sS 1 (sR 1127 10 110 3 sL) (sS 1 sL (sE (sS 2 (sS 1 sL (sR 1338 0 84 3 sL)) sL)))))))))))) (sS 1 (sR 1095 10 110 5 sL) (sR 1542 9 110 8 (sE (sS 16 (sS 8 (sS 4 (sS 2 (sS 1 (sR 1859 10 94 4 sL) (sR 1859 10 94 4 sL)) (sS 1 (sE (sS 10 (sS 4 sL (sS 2 sL (sS 1 (sR 16 0 84 4 sL) sL))) sL)) sL)) (sS 2 sL (sS 1 (sR 304 0 89 4 sL) (sR 1603 10 94 5 sL)))) (sS 4 (sS 2 (sS 1 (sR 1603 10 94 5 sL) (sR 256 0 84 6 sL)) (sS 1 (sR 256 0 140 6 sL) (sR 1603 10 94 5 sL))) (sS 2 (sS 1 (sR 1858 0 116 5 sL) sL) (sS 1 (sR 272 0 84 4 sL) (sR 1284 0 116 6 sL))))) (sS 8 (sS 4 (sS 2 (sS 1 sL (sR 1603 10 94 5 sL)) (sS 1 (sR 1602 0 115 6 sL) sL)) (sS 2 (sS 1 (sR 1603 10 94 5 sL) (sR 1603 10 94 5 sL)) (sS 1 (sR 1614 0 115 5 sL) (sR 1603 10 94 5 sL)))) (sS 4 (sS 2 (sS 1 (sR 272 0 132 5 sL) (sR 1603 10 94 5 sL)) (sS 1 (sR 1603 10 94 5 sL) (sR 1603 10 94 5 sL))) (sS 2 (sS 1 sL (sR 1603 10 94 5 sL)) (sS 1 (sR 1603 10 94 5 sL) (sR 1603 10 94 5 sL)))))))))) 9 (((expand 9 c0V).drop 8).take 3) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0_n9 : ANL 9 (((expand 9 c0V).drop 11).take 2) :=
  snd_use (sS 1 (sR 1095 10 110 5 sL) (sR 1095 10 110 5 sL)) 9 (((expand 9 c0V).drop 11).take 2) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0_n12 : ANL 8 ((expand 8 (((expand 9 c0V).drop 13).take 1)).take 17) :=
  snd_use (sS 8 (sS 4 (sS 2 (sS 1 (sR 1094 0 110 5 sL) (sR 1606 4 110 6 sL)) (sS 1 (sE (sS 3 (sS 1 (sR 1094 0 110 5 sL) (sS 1 (sR 1094 0 110 5 sL) (sR 1283 8 94 6 sL))) (sS 2 (sS 1 sL (sR 715 14 95 4 sL)) (sS 1 (sR 3098 0 84 4 sL) sL)))) (sR 3098 0 84 4 sL))) (sS 2 (sS 1 (sR 16 4 110 7 sL) (sR 16 0 110 7 sL)) (sS 1 sL (sR 3098 0 84 4 sL)))) (sS 4 (sS 2 (sS 1 (sR 16 0 110 7 (sE (sS 7 (sS 3 sL (sS 2 (sS 1 (sR 3078 0 84 4 sL) sL) sL)) sL))) (sE (sS 2 sL (sS 1 (sR 2064 0 84 5 sL) sL)))) (sS 1 (sR 1094 0 110 5 sL) (sR 1606 4 110 6 sL))) (sS 2 (sS 1 sL (sR 3098 0 84 4 sL)) (sS 1 (sR 1094 0 115 6 sL) (sS 1 (sE (sS 2 sL (sS 1 sL (sR 3098 0 84 4 sL)))) (sR 1606 4 110 6 sL)))))) 8 ((expand 8 (((expand 9 c0V).drop 13).take 1)).take 17) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0_n13 : ANL 8 (((expand 8 (((expand 9 c0V).drop 13).take 1)).drop 17).take 13) :=
  snd_use (sS 6 (sS 3 (sS 1 (sR 1090 4 110 7 sL) (sS 1 (sE (sS 4 (sS 2 (sS 1 (sR 1094 0 110 5 sL) (sR 1351 10 110 4 sL)) (sS 1 (sR 1030 11 110 6 sL) (sR 3130 0 84 3 sL))) (sS 2 (sS 1 (sR 3130 0 84 3 sL) (sR 1034 0 84 6 sL)) (sS 1 sL (sS 1 (sE (sS 2 (sS 1 sL (sR 1319 9 110 3 sL)) sL)) sL))))) (sR 1606 4 110 6 sL))) (sS 1 (sR 3082 0 95 6 sL) (sS 1 (sE (sS 4 (sS 2 (sS 1 sL (sR 1351 10 110 4 sL)) (sS 1 sL (sR 3130 0 84 3 sL))) (sS 2 (sS 1 (sR 3130 0 84 3 sL) (sR 2064 0 84 5 sL)) (sS 1 sL (sR 16 0 89 6 sL))))) (sR 1094 0 110 5 sL)))) (sS 3 (sS 1 (sR 1094 0 110 5 sL) (sS 1 (sR 3098 0 84 4 sL) (sR 1606 4 110 6 sL))) (sS 2 (sS 1 (sR 272 0 110 7 sL) (sE (sS 2 sL (sS 1 (sR 2064 0 84 5 sL) sL)))) (sS 1 (sR 1606 0 110 6 sL) (sR 1606 4 110 6 sL))))) 8 (((expand 8 (((expand 9 c0V).drop 13).take 1)).drop 17).take 13) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0_n14 : ANL 8 (((expand 8 (((expand 9 c0V).drop 13).take 1)).drop 30).take 10) :=
  snd_use (sS 5 (sS 2 (sS 1 (sR 3098 0 84 4 sL) (sR 3098 0 84 4 sL)) (sS 1 (sR 1030 11 115 7 sL) (sS 1 (sE (sS 3 (sS 1 (sR 1090 0 110 6 sL) (sS 1 (sR 4 0 84 7 sL) (sR 2075 8 94 4 sL))) (sS 1 sL (sS 1 sL (sR 1351 10 110 4 sL))))) (sR 3098 0 84 4 sL)))) (sS 2 (sS 1 (sR 272 0 114 7 (sE (sS 10 (sS 5 (sS 2 sL (sS 2 sL (sR 1046 0 84 4 sL))) sL) sL))) (sR 3098 0 84 4 sL)) (sS 1 (sR 3098 0 84 4 sL) (sS 1 (sE (sS 20 (sS 10 (sS 5 (sS 2 (sS 1 (sR 1286 0 84 5 sL) (sR 1286 0 84 6 sL)) (sS 1 sL (sS 1 (sR 2059 8 94 4 sL) (sR 1030 0 132 6 sL)))) (sS 2 (sS 1 (sR 1030 0 132 6 sL) sL) sL)) (sS 5 (sS 2 (sS 1 (sR 2059 8 94 4 sL) (sR 1034 0 132 6 sL)) (sS 1 sL (sS 1 (sR 1286 0 84 6 sL) sL))) (sS 2 (sS 1 (sE (sS 2 (sS 1 sL (sR 1319 9 110 3 sL)) sL)) (sR 1286 0 84 5 sL)) (sS 1 sL (sS 1 (sR 2059 8 94 4 sL) (sR 1286 0 84 6 sL)))))) (sS 10 (sS 5 (sS 2 sL (sS 1 (sR 2059 8 94 4 sL) (sS 1 (sR 1606 0 110 6 sL) sL))) (sS 2 (sS 1 (sR 2059 8 94 4 sL) sL) (sS 1 (sR 2059 8 94 4 sL) (sS 1 (sR 2059 8 94 4 sL) sL)))) (sS 5 (sS 2 (sS 1 (sR 1286 0 84 6 sL) sL) (sS 1 (sR 1286 0 84 6 sL) (sS 1 (sR 1286 0 84 5 sL) (sR 2304 0 89 6 sL)))) (sS 2 (sS 1 (sR 2059 8 94 4 sL) (sR 1034 0 95 6 sL)) (sS 1 sL (sS 1 (sR 1034 4 94 6 sL) (sR 2059 8 94 4 sL)))))))) (sR 16 0 110 7 (sE (sS 11 (sS 7 sL (sS 2 (sS 1 (sR 3078 0 84 4 sL) sL) sL)) sL))))))) 8 (((expand 8 (((expand 9 c0V).drop 13).take 1)).drop 30).take 10) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0_n15 : ANL 8 ((expand 8 (((expand 9 c0V).drop 13).take 1)).drop 40) :=
  snd_use (sS 9 (sS 4 (sS 2 (sS 1 (sR 1606 4 110 6 sL) (sE (sS 2 (sS 1 sL (sR 3098 0 84 4 sL)) (sS 1 (sR 2075 8 94 4 sL) sL)))) (sS 1 (sR 3098 0 84 4 sL) (sR 3098 0 84 4 sL))) (sS 2 (sS 1 (sR 1606 4 110 6 sL) (sR 1050 0 132 6 sL)) (sS 1 (sE (sS 2 (sS 1 (sR 2075 8 94 4 sL) sL) sL)) (sS 1 (sR 1094 4 110 6 sL) (sE (sS 2 sL (sS 1 sL (sS 1 sL (sR 3098 0 84 4 sL))))))))) (sS 5 (sS 2 (sS 1 (sR 1606 4 110 6 sL) (sR 1094 0 110 5 sL)) (sS 1 (sR 2320 0 89 6 sL) (sS 1 (sR 3098 0 84 4 sL) (sR 1034 4 84 7 sL)))) (sS 2 (sS 1 (sR 3098 0 84 4 sL) (sR 1606 4 110 6 sL)) (sS 1 (sR 1094 0 110 5 sL) (sS 1 (sR 1034 4 131 7 (sE (sS 8 (sS 4 (sS 2 (sS 1 sL (sR 3098 0 84 4 sL)) sL) (sS 2 (sS 1 sL (sR 3098 0 84 4 sL)) sL)) (sS 4 (sS 2 (sS 1 sL (sR 3098 0 84 4 sL)) (sS 1 sL (sR 16 0 84 4 sL))) sL)))) (sR 3098 0 84 4 sL)))))) 8 ((expand 8 (((expand 9 c0V).drop 13).take 1)).drop 40) (by decide +kernel)

theorem c0_n11 : ANL 8 (expand 8 (((expand 9 c0V).drop 13).take 1)) := by
  apply anl_first (expand 8 (((expand 9 c0V).drop 13).take 1)) 17 c0_n12
  apply anl_next (expand 8 (((expand 9 c0V).drop 13).take 1)) 17 13 c0_n13
  apply anl_next (expand 8 (((expand 9 c0V).drop 13).take 1)) 30 10 c0_n14
  exact c0_n15

set_option maxRecDepth 100000 in
theorem c0_n10g : (((expand 9 c0V).drop 13).take 1).all (fun ws => !(ws == [M60])) = true := by decide +kernel

theorem c0_n10 : ANL 9 (((expand 9 c0V).drop 13).take 1) :=
  anl_expand (k := 7) c0_n10g c0_n11

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0_n16 : ANL 9 (((expand 9 c0V).drop 14).take 1) :=
  snd_use (sE (sS 22 (sS 11 (sS 5 (sS 2 (sS 1 (sR 3098 0 84 5 sL) (sR 1095 10 110 5 sL)) (sS 1 (sR 3088 0 94 6 sL) (sS 1 (sR 1095 10 110 5 sL) (sR 11 8 94 6 sL)))) (sS 3 (sS 1 (sR 1095 10 110 5 sL) (sS 1 (sE (sS 3 (sS 1 (sR 3082 0 95 5 sL) sL) (sS 2 (sS 1 (sR 3098 0 84 4 sL) (sR 1351 10 110 4 sL)) (sS 1 (sR 2064 0 84 5 sL) (sR 16 0 84 6 sL))))) (sR 1094 0 110 5 sL))) (sS 1 (sR 1095 10 110 5 sL) (sS 1 (sR 3098 0 84 4 sL) (sR 1606 0 110 6 sL))))) (sS 5 (sS 2 (sS 1 (sR 1095 10 110 5 sL) (sE (sS 2 (sS 1 (sR 16 0 84 6 sL) sL) (sS 1 (sR 2064 0 84 5 sL) (sR 2059 8 94 4 sL))))) (sS 1 (sR 1095 10 110 5 sL) (sS 1 (sR 1030 9 84 7 sL) (sE (sS 1 sL (sS 1 sL (sR 1031 9 110 5 sL))))))) (sS 3 (sS 1 (sR 11 8 94 6 sL) (sS 1 (sR 1095 10 110 5 sL) (sR 2075 8 94 4 sL))) (sS 1 (sR 715 14 95 4 sL) (sS 1 (sR 1103 14 115 4 sL) (sR 1095 10 110 5 sL)))))) (sS 11 (sS 5 (sS 2 (sS 1 (sR 1091 10 110 6 sL) (sR 1095 10 110 5 sL)) (sS 1 (sR 2187 8 140 5 sL) (sS 1 (sR 1040 8 84 7 sL) (sR 1095 10 110 5 sL)))) (sS 3 (sS 1 (sE (sS 3 (sS 1 (sR 2064 0 84 5 sL) (sS 1 (sR 75 14 94 4 sL) (sR 16 0 84 6 sL))) (sS 2 (sS 1 sL (sR 715 14 95 3 sL)) (sS 1 (sR 1095 10 110 5 sL) (sR 2059 8 94 4 sL))))) (sS 1 (sR 1351 10 110 4 sL) (sR 1351 10 110 4 sL))) (sS 1 (sR 11 8 94 6 sL) (sS 1 (sR 1095 10 110 5 sL) (sR 1031 9 110 6 sL))))) (sS 5 (sS 2 (sS 1 (sE (sS 3 (sS 1 sL (sS 1 (sR 2064 0 84 5 sL) sL)) (sS 1 (sR 2059 8 94 4 sL) (sS 1 (sR 2064 0 84 5 sL) (sR 16 0 84 6 sL))))) (sR 1095 10 110 5 sL)) (sS 1 (sR 1287 9 110 5 sL) (sS 1 (sR 11 8 94 6 sL) (sR 1095 10 110 5 sL)))) (sS 3 (sS 1 (sR 1095 10 110 5 sL) (sS 1 (sR 1095 10 110 5 sL) (sR 1095 10 110 5 sL))) (sS 1 (sR 1095 10 110 5 sL) (sS 1 (sR 1095 10 110 5 sL) (sR 1095 10 110 5 sL)))))))) 9 (((expand 9 c0V).drop 14).take 1) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0_n17 : ANL 9 (((expand 9 c0V).drop 15).take 3) :=
  snd_use (sS 1 (sR 1794 8 110 8 (sE (sS 16 (sS 8 (sS 4 (sS 2 (sS 1 (sR 3858 0 84 5 sL) (sR 3858 0 94 5 sL)) (sS 1 (sR 1814 0 84 5 sL) (sR 1814 0 110 5 sL))) (sS 2 (sS 1 sL (sR 1862 0 110 5 sL)) (sS 1 (sR 1798 0 84 6 sL) sL))) (sS 4 (sS 2 (sS 1 (sR 3858 0 84 5 sL) sL) sL) (sS 2 (sS 1 (sR 1798 0 84 6 sL) (sR 16 0 84 6 sL)) sL))) (sS 8 (sS 4 (sS 2 (sS 1 (sR 1862 0 110 5 sL) (sR 1862 0 116 5 sL)) (sS 1 sL (sR 16 0 114 6 sL))) (sS 2 (sS 1 (sR 1798 0 84 6 sL) sL) (sS 1 sL (sR 16 0 89 6 sL)))) (sS 4 (sS 2 sL (sS 1 (sE (sS 2 (sS 1 (sR 1806 0 84 4 sL) sL) (sS 1 (sR 17 5 114 4 sL) (sS 1 sL (sR 1814 0 84 4 sL))))) (sR 1862 0 110 5 sL))) (sS 2 (sS 1 sL (sR 3858 0 84 5 sL)) sL)))))) (sS 1 (sE (sS 4 (sS 2 (sS 1 (sR 2320 0 84 5 sL) (sR 310 0 84 4 sL)) (sS 1 (sR 1298 0 84 6 sL) (sE (sS 2 sL (sS 1 sL (sS 1 sL (sR 1031 9 110 5 sL))))))) (sS 2 (sS 1 (sR 715 14 95 4 sL) (sR 310 0 84 4 sL)) (sS 1 (sR 715 14 95 4 sL) (sS 1 sL (sE (sS 4 (sS 2 (sS 1 (sR 2059 8 94 4 sL) (sR 1286 0 84 5 sL)) (sS 1 (sR 1294 0 84 4 sL) (sR 1031 9 110 5 sL))) (sS 2 (sS 1 (sR 715 14 95 4 sL) (sR 1286 0 84 5 sL)) sL)))))))) (sR 1095 10 110 5 sL))) 9 (((expand 9 c0V).drop 15).take 3) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0_n18 : ANL 9 (((expand 9 c0V).drop 18).take 2) :=
  snd_use (sS 1 (sR 1034 8 84 8 (sE (sS 15 (sS 7 (sS 3 (sS 1 (sR 1035 8 94 6 sL) (sS 1 (sR 320 0 116 6 sL) sL)) (sS 2 (sS 1 (sR 1035 8 94 6 sL) sL) (sS 1 sL (sE (sS 9 sL (sS 4 (sS 2 (sS 1 (sR 16 0 84 4 sL) sL) sL) sL)))))) (sS 4 (sS 2 (sS 1 (sR 1035 8 94 6 sL) sL) (sS 1 (sR 1035 8 94 6 sL) (sR 256 0 84 6 sL))) (sS 2 (sS 1 (sR 576 1 115 7 sL) (sR 2064 0 95 6 sL)) (sS 1 (sE (sS 2 sL (sS 1 sL (sR 1988 4 98 3 sL)))) sL)))) (sS 8 (sS 4 (sS 2 (sS 1 (sE (sS 9 (sS 4 (sS 2 (sS 1 sL (sR 1988 4 98 3 sL)) sL) (sS 2 (sS 1 sL (sR 1988 4 98 3 sL)) (sS 1 sL (sS 1 (sR 1988 4 98 3 sL) sL)))) (sS 4 (sS 2 sL (sS 1 sL (sR 3075 8 94 4 sL))) sL))) (sE (sS 2 (sS 1 sL (sR 3075 8 94 4 sL)) sL))) sL) (sS 2 (sS 1 (sR 2064 0 95 5 sL) (sR 3091 8 94 4 sL)) (sS 1 (sR 3715 8 95 4 sL) sL))) (sS 4 (sS 2 (sS 1 (sR 1103 14 115 4 sL) (sR 1103 14 115 4 sL)) (sS 1 sL (sR 3075 8 115 5 sL))) (sS 2 (sS 1 sL (sR 1035 8 94 6 sL)) (sS 1 (sR 1035 8 94 6 sL) (sR 1035 8 94 6 sL)))))))) (sE (sS 5 (sS 2 (sS 1 (sR 3082 0 94 6 sL) (sE (sS 2 (sS 1 (sR 16 0 84 6 sL) sL) (sS 1 (sR 2064 0 84 5 sL) (sR 2059 8 94 4 sL))))) (sS 1 (sR 16 0 84 7 sL) (sS 1 (sR 1298 8 84 6 sL) (sR 3354 0 84 4 sL)))) (sS 3 (sS 1 (sE (sS 3 (sS 1 (sR 2048 0 94 6 sL) (sS 1 (sR 16 0 84 6 sL) (sR 1095 10 110 4 sL))) (sS 1 sL (sS 1 sL (sR 3354 0 84 4 sL))))) (sS 1 (sR 1095 10 110 5 sL) (sR 310 0 84 4 sL))) (sS 1 (sR 2059 8 94 4 sL) (sS 1 (sR 1103 14 115 4 sL) (sR 1103 14 115 4 sL))))))) 9 (((expand 9 c0V).drop 18).take 2) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0_n19 : ANL 9 (((expand 9 c0V).drop 20).take 1) :=
  snd_use (sR 1542 9 84 8 (sE (sS 17 (sS 8 (sS 4 (sS 2 (sS 1 (sR 1607 10 110 5 sL) (sR 1862 0 110 5 sL)) (sS 1 (sR 304 0 84 4 sL) (sR 304 0 110 4 sL))) (sS 2 (sS 1 (sR 1607 10 110 5 sL) (sR 1607 10 110 5 sL)) (sS 1 (sR 1606 4 110 6 sL) (sR 1607 10 110 5 sL)))) (sS 4 (sS 2 (sS 1 sL (sR 1607 10 110 5 sL)) (sS 1 (sR 1607 10 110 5 sL) (sR 1607 10 110 5 sL))) (sS 2 (sS 1 (sR 320 0 110 6 sL) (sE (sS 3 (sS 1 (sR 256 0 84 5 sL) sL) (sS 1 sL (sS 1 sL (sR 272 0 84 4 sL)))))) (sS 1 (sR 1607 10 110 5 sL) (sS 1 (sR 1607 10 110 5 sL) (sR 272 0 84 4 sL)))))) (sS 9 (sS 4 (sS 2 (sS 1 (sR 256 0 84 6 sL) sL) (sS 1 (sE (sS 11 sL (sS 6 (sS 2 (sS 1 sL (sR 1618 0 94 4 sL)) sL) sL))) sL)) (sS 2 (sS 1 sL (sR 1607 10 110 5 sL)) (sS 1 (sR 1607 10 110 5 sL) (sS 1 sL (sR 1799 9 110 5 sL))))) (sS 4 (sS 2 (sS 1 (sR 272 0 84 5 sL) (sR 1607 10 110 5 sL)) (sS 1 (sR 1614 0 115 5 sL) (sR 1607 10 110 5 sL))) (sS 2 (sS 1 (sR 1607 10 110 5 sL) (sR 1607 10 110 5 sL)) (sS 1 (sR 1607 10 110 5 sL) (sS 1 sL (sR 1607 10 110 5 sL))))))))) 9 (((expand 9 c0V).drop 20).take 1) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0_n20 : ANL 9 (((expand 9 c0V).drop 21).take 1) :=
  snd_use (sR 1091 10 110 7 (sE (sS 9 (sS 4 sL (sS 2 sL (sS 1 sL (sS 1 sL (sR 2064 0 84 4 sL))))) sL))) 9 (((expand 9 c0V).drop 21).take 1) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0_n21 : ANL 9 (((expand 9 c0V).drop 22).take 2) :=
  snd_use (sS 1 (sE (sS 6 (sS 3 (sS 1 (sR 310 0 110 4 sL) (sS 1 (sR 3354 0 84 4 sL) (sR 3354 0 84 4 sL))) (sS 1 (sE (sS 4 (sS 2 (sS 1 (sR 1351 10 110 4 sL) (sR 1094 0 110 5 sL)) (sS 1 (sR 1030 11 110 6 sL) (sR 1034 0 84 6 sL))) (sS 2 (sS 1 sL (sE (sS 2 (sS 1 sL (sR 1319 9 110 3 sL)) sL))) (sS 1 (sR 3130 0 84 3 sL) (sS 1 (sR 3130 0 84 3 sL) sL))))) (sS 1 (sR 1351 10 110 4 sL) (sR 1286 0 110 6 sL)))) (sS 3 (sS 1 (sE (sS 3 (sS 1 (sR 1094 0 110 5 sL) (sS 1 sL (sR 3354 0 84 4 sL))) (sS 2 (sS 1 (sR 1091 10 110 5 sL) (sR 1031 9 110 5 sL)) (sS 1 (sR 1095 10 110 4 sL) sL)))) (sS 1 (sR 11 8 94 6 sL) (sR 1379 10 94 4 sL))) (sS 2 (sS 1 (sE (sS 4 (sS 2 (sS 1 (sR 1286 0 84 5 sL) (sR 3338 0 84 4 sL)) (sS 1 (sR 3338 0 84 4 sL) (sE (sS 2 (sS 1 sL (sR 1319 9 110 3 sL)) sL)))) (sS 2 (sS 1 (sR 1031 9 110 5 sL) (sR 1319 9 110 3 sL)) (sS 1 (sR 2059 8 94 4 sL) (sS 1 sL (sR 2059 8 94 4 sL)))))) (sR 3098 0 84 5 sL)) (sS 1 (sE (sS 3 (sS 1 (sR 1298 0 84 5 sL) (sS 1 sL (sR 1347 10 94 4 sL))) (sS 2 (sS 1 (sR 3 8 94 6 sL) sL) (sS 1 sL (sR 75 14 94 4 sL))))) (sR 3098 0 84 5 sL)))))) (sR 1795 8 110 7 (sE (sS 9 (sS 4 (sS 2 (sS 1 (sR 1859 10 132 5 sL) sL) sL) (sS 2 sL (sS 1 sL (sS 1 (sR 1859 10 114 5 sL) sL)))) (sS 5 sL (sS 3 (sS 1 (sR 128 1 84 5 sL) sL) sL)))))) 9 (((expand 9 c0V).drop 22).take 2) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0_n22 : ANL 9 (((expand 9 c0V).drop 24).take 2) :=
  snd_use (sS 1 (sR 1290 0 84 7 (sE (sS 9 (sS 4 (sS 2 (sS 1 (sR 2048 0 132 5 sL) sL) sL) sL) (sS 5 (sS 2 (sS 1 (sR 2048 0 140 5 sL) sL) (sS 1 sL (sS 1 sL (sR 1323 8 140 4 sL)))) sL)))) (sE (sS 6 (sS 3 (sS 1 (sR 1350 0 110 5 sL) (sS 1 (sR 3354 0 84 4 sL) (sR 3354 0 84 4 sL))) (sS 1 (sE (sS 4 (sS 2 (sS 1 (sR 1351 10 110 4 sL) (sR 2064 0 84 5 sL)) sL) (sS 2 (sS 1 sL (sR 3130 0 84 3 sL)) (sS 1 (sR 3130 0 84 3 sL) (sR 16 0 89 6 sL))))) (sS 1 (sR 1351 10 110 4 sL) (sR 3346 0 84 5 sL)))) (sS 3 (sS 1 (sR 1351 10 110 4 sL) (sS 1 (sE (sS 4 (sS 2 (sS 1 (sR 1094 0 110 5 sL) (sR 3354 0 84 4 sL)) (sS 1 sL (sR 1127 10 110 3 sL))) (sS 2 sL (sS 1 (sR 1127 10 110 3 sL) sL)))) (sR 1286 0 84 6 sL))) (sS 2 (sS 1 (sR 1095 10 110 5 sL) (sR 3098 0 84 5 sL)) (sS 1 (sE (sS 3 (sS 1 sL (sS 1 (sR 16 0 89 6 sL) (sR 1351 10 110 4 sL))) (sS 2 (sS 1 (sR 1379 10 94 3 sL) sL) (sS 1 sL (sR 75 14 94 4 sL))))) (sR 1095 10 110 5 sL))))))) 9 (((expand 9 c0V).drop 24).take 2) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0_n23 : ANL 9 (((expand 9 c0V).drop 26).take 3) :=
  snd_use (sS 1 (sR 1095 10 110 5 sL) (sS 1 (sR 1095 10 110 5 sL) (sR 1095 10 110 5 sL))) 9 (((expand 9 c0V).drop 26).take 3) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0_n24 : ANL 9 (((expand 9 c0V).drop 29).take 3) :=
  snd_use (sS 1 (sR 1542 9 84 8 (sE (sS 17 (sS 8 (sS 4 (sS 2 (sS 1 (sR 304 0 84 4 sL) (sR 304 0 110 4 sL)) (sS 1 (sR 1607 10 110 5 sL) (sR 1862 0 110 5 sL))) (sS 2 (sS 1 (sR 1606 4 110 6 sL) (sR 1607 10 110 5 sL)) (sS 1 sL (sR 1607 10 110 5 sL)))) (sS 4 (sS 2 (sS 1 (sR 1607 10 110 5 sL) (sR 1607 10 110 5 sL)) (sS 1 (sR 1607 10 110 5 sL) (sR 1607 10 110 5 sL))) (sS 2 (sS 1 (sE (sS 11 sL (sS 6 (sS 2 (sS 1 sL (sR 1618 0 94 4 sL)) sL) sL))) sL) (sS 1 sL (sS 1 sL (sR 1607 10 110 5 sL)))))) (sS 9 (sS 4 (sS 2 (sS 1 (sR 1607 10 110 5 sL) (sR 320 0 110 6 sL)) (sS 1 (sE (sS 3 (sS 1 (sR 256 0 84 5 sL) sL) (sS 1 sL (sS 1 sL (sR 272 0 84 4 sL))))) (sR 1607 10 110 5 sL))) (sS 2 (sS 1 (sR 272 0 84 4 sL) (sR 256 0 84 6 sL)) (sS 1 sL (sS 1 (sR 1607 10 110 5 sL) (sR 1607 10 110 5 sL))))) (sS 4 (sS 2 (sS 1 (sR 1614 0 115 5 sL) (sR 1799 9 110 5 sL)) (sS 1 (sR 272 0 84 5 sL) (sR 1607 10 110 5 sL))) (sS 2 (sS 1 (sR 1607 10 110 5 sL) (sR 1607 10 110 5 sL)) (sS 1 sL (sS 1 (sR 1607 10 110 5 sL) (sR 1607 10 110 5 sL))))))))) (sS 1 (sR 1286 0 84 6 sL) (sR 1095 10 110 5 sL))) 9 (((expand 9 c0V).drop 29).take 3) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0_n27 : ANL 8 ((expand 8 (((expand 9 c0V).drop 32).take 1)).take 10) :=
  snd_use (sS 5 (sS 2 (sS 1 (sR 1298 0 94 6 sL) (sR 1298 0 94 6 sL)) (sS 1 (sR 75 14 94 4 sL) (sS 1 (sR 1034 14 84 7 sL) (sR 1298 0 110 6 sL)))) (sS 2 (sS 1 (sE (sS 4 (sS 2 (sS 1 (sR 1298 0 84 5 sL) (sR 16 0 84 6 sL)) (sS 1 (sR 1338 0 84 3 sL) (sR 1347 10 94 4 sL))) (sS 2 (sS 1 (sR 1347 10 94 4 sL) (sE (sS 2 (sS 1 sL (sR 1338 0 84 3 sL)) sL))) (sS 1 sL (sS 1 (sR 75 14 94 4 sL) (sR 75 14 94 4 sL)))))) (sR 75 14 94 4 sL)) (sS 1 (sR 1034 0 95 7 (sE (sS 9 (sS 4 sL (sS 2 (sS 1 (sR 64 0 94 5 sL) sL) sL)) sL))) (sS 1 (sR 75 14 94 4 sL) (sR 75 14 94 4 sL))))) 8 ((expand 8 (((expand 9 c0V).drop 32).take 1)).take 10) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0_n28 : ANL 8 (((expand 8 (((expand 9 c0V).drop 32).take 1)).drop 10).take 13) :=
  snd_use (sS 6 (sS 3 (sS 1 (sR 1040 8 84 7 sL) (sS 1 (sR 1298 0 110 6 sL) sL)) (sS 1 (sR 75 14 94 4 sL) (sS 1 (sR 3098 0 84 6 sL) (sR 1298 8 84 6 sL)))) (sS 3 (sS 1 (sR 1091 14 132 6 sL) (sS 1 (sR 1298 0 110 6 sL) (sR 1050 0 95 5 sL))) (sS 2 (sS 1 (sR 75 14 94 4 sL) (sR 1298 0 110 6 sL)) (sS 1 (sR 75 14 94 4 sL) (sR 75 14 94 4 sL))))) 8 (((expand 8 (((expand 9 c0V).drop 32).take 1)).drop 10).take 13) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0_n29 : ANL 8 (((expand 8 (((expand 9 c0V).drop 32).take 1)).drop 23).take 5) :=
  snd_use (sS 2 (sS 1 (sE (sS 20 (sS 10 (sS 5 (sS 2 (sS 1 sL (sR 272 0 84 6 sL)) (sS 1 (sE (sS 2 (sS 1 sL (sR 1338 0 84 3 sL)) sL)) (sS 1 (sR 75 14 94 4 sL) (sR 1040 0 94 6 sL)))) (sS 2 (sS 1 (sR 1040 0 94 6 sL) sL) (sS 1 (sR 75 14 94 4 sL) (sS 1 sL (sR 75 14 94 4 sL))))) (sS 5 (sS 2 (sS 1 (sR 75 14 94 4 sL) (sR 2064 0 84 6 sL)) (sS 1 sL (sS 1 (sR 272 0 84 5 sL) (sR 272 0 84 6 sL)))) (sS 2 (sS 1 sL (sR 75 14 94 4 sL)) (sS 1 (sR 272 0 84 6 sL) sL)))) (sS 10 (sS 5 (sS 2 (sS 1 (sR 272 0 84 5 sL) sL) (sS 1 (sR 75 14 94 4 sL) (sS 1 (sR 1040 0 94 6 sL) sL))) (sS 2 (sS 1 sL (sE (sS 6 sL (sS 4 (sS 1 sL (sS 2 sL (sR 715 14 95 3 sL))) sL)))) (sS 1 sL (sS 1 (sR 75 14 94 4 sL) (sE (sS 3 sL (sS 1 sL (sS 1 sL (sR 715 14 95 3 sL))))))))) (sS 5 (sS 2 (sS 1 (sR 272 3 84 6 sL) (sR 75 14 94 4 sL)) (sS 1 (sR 272 0 84 6 sL) (sS 1 (sR 272 0 84 5 sL) (sR 272 0 89 6 sL)))) (sS 2 (sS 1 sL (sR 1025 5 94 6 sL)) (sS 1 (sR 75 14 94 4 sL) (sS 1 (sR 1025 5 115 6 sL) sL))))))) (sR 1050 0 95 6 sL)) (sS 1 (sR 1298 0 110 6 sL) (sS 1 (sE (sS 4 (sS 2 (sS 1 (sR 1298 0 84 5 sL) (sR 1226 1 95 5 sL)) (sS 1 (sR 1298 0 84 5 sL) (sR 75 14 94 4 sL))) (sS 2 (sS 1 (sR 1299 8 94 4 sL) sL) (sS 1 (sR 2699 8 95 4 sL) sL)))) (sR 75 14 94 4 sL)))) 8 (((expand 8 (((expand 9 c0V).drop 32).take 1)).drop 23).take 5) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0_n30 : ANL 8 (((expand 8 (((expand 9 c0V).drop 32).take 1)).drop 28).take 4) :=
  snd_use (sS 2 (sS 1 (sE (sS 13 (sS 6 (sS 3 (sS 1 (sR 1091 10 95 5 sL) (sS 1 (sR 1298 0 84 5 sL) (sR 1091 10 95 5 sL))) (sS 1 (sR 1091 10 95 5 sL) (sS 1 sL (sR 1298 0 84 5 sL)))) (sS 3 (sS 1 (sR 1330 0 84 4 sL) (sS 1 (sE (sS 11 (sS 5 (sS 2 sL (sS 1 (sR 1282 0 84 5 sL) sL)) sL) (sS 5 (sS 2 (sS 1 sL (sR 1282 0 94 5 sL)) sL) sL))) (sR 1298 0 84 5 sL))) (sS 2 (sS 1 (sR 1091 10 95 5 sL) (sE (sS 3 (sS 1 sL (sS 1 (sR 1298 0 84 4 sL) (sR 1298 0 84 4 sL))) (sS 1 (sR 1091 10 95 4 sL) (sS 1 sL (sR 1091 10 95 4 sL)))))) (sS 1 (sR 1219 11 95 5 sL) (sR 1298 0 84 5 sL))))) (sS 7 (sS 3 (sS 1 (sR 1379 10 94 3 sL) (sS 1 (sR 17 5 89 5 sL) sL)) (sS 2 (sS 1 (sR 1091 10 95 5 sL) (sR 1091 10 94 5 sL)) (sS 1 (sE (sS 6 sL (sS 4 (sS 1 sL (sS 2 sL (sR 715 14 95 3 sL))) sL))) sL))) (sS 3 (sS 1 sL (sS 1 (sR 3346 0 94 5 sL) sL)) (sS 2 (sS 1 sL (sR 1095 10 110 5 sL)) (sS 1 sL (sR 1091 10 95 5 sL))))))) (sE (sS 2 (sS 1 (sR 3 8 94 6 sL) sL) (sS 1 sL (sR 715 14 95 3 sL))))) (sS 1 (sR 75 14 94 4 sL) (sE (sS 20 (sS 10 (sS 5 (sS 2 (sS 1 (sR 1282 0 94 6 sL) (sR 1282 0 94 6 sL)) (sS 1 (sR 11 8 94 4 sL) (sS 1 (sR 11 8 94 4 sL) (sR 65 5 115 6 sL)))) (sS 2 (sS 1 (sR 1282 0 84 6 sL) sL) (sS 1 (sR 11 8 94 4 sL) (sS 1 (sE (sS 11 (sS 5 (sS 2 sL (sS 1 sL (sS 1 sL (sR 1282 0 84 5 sL)))) sL) (sS 5 (sS 2 (sS 1 sL (sR 1282 0 84 5 sL)) sL) sL))) sL)))) (sS 5 (sS 2 (sS 1 (sR 11 8 94 4 sL) (sR 3082 8 95 6 sL)) (sS 1 sL (sS 1 (sR 11 8 94 4 sL) (sR 1034 0 95 6 sL)))) (sS 2 (sS 1 (sR 1282 0 84 6 sL) sL) (sS 1 (sR 11 8 94 4 sL) (sS 1 (sR 1025 5 132 6 sL) sL))))) (sS 10 (sS 5 (sS 2 (sS 1 (sR 11 8 94 4 sL) (sE (sS 11 (sS 5 (sS 2 sL (sS 1 (sR 1282 0 84 5 sL) sL)) sL) (sS 5 (sS 2 (sS 1 sL (sR 1282 0 94 5 sL)) sL) sL)))) (sS 1 sL (sS 1 (sR 1282 0 84 5 sL) (sR 5 11 110 6 sL)))) (sS 2 (sS 1 (sE (sS 2 sL (sS 1 sL (sR 2699 8 95 3 sL)))) (sR 1282 0 84 5 sL)) (sS 1 (sR 1034 0 84 6 sL) sL))) (sS 5 (sS 2 (sS 1 (sR 1282 0 132 6 sL) (sR 1282 0 84 6 sL)) (sS 1 (sR 11 8 94 4 sL) (sS 1 (sR 1282 0 94 6 sL) (sR 11 8 94 4 sL)))) (sS 3 (sS 1 (sR 1031 9 110 6 sL) (sS 1 (sR 1282 0 84 5 sL) (sR 1034 8 95 6 sL))) (sS 1 sL (sS 1 (sR 1089 14 95 6 sL) sL))))))))) 8 (((expand 8 (((expand 9 c0V).drop 32).take 1)).drop 28).take 4) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0_n31 : ANL 8 (((expand 8 (((expand 9 c0V).drop 32).take 1)).drop 32).take 9) :=
  snd_use (sS 4 (sS 2 (sS 1 (sR 1298 0 110 6 sL) (sE (sS 16 (sS 8 (sS 4 (sS 2 (sS 1 (sR 75 14 94 4 sL) (sR 75 14 94 4 sL)) (sS 1 (sR 75 14 94 4 sL) (sR 1226 1 95 5 sL))) (sS 2 (sS 1 (sR 11 8 94 4 sL) (sR 1034 0 95 6 sL)) (sS 1 (sR 75 14 94 4 sL) (sR 75 14 94 4 sL)))) (sS 4 (sS 2 (sS 1 sL (sR 1098 0 95 5 sL)) (sS 1 (sR 75 14 94 4 sL) sL)) (sS 2 (sS 1 (sR 75 14 94 4 sL) sL) (sS 1 (sR 11 8 94 4 sL) (sR 75 14 94 4 sL))))) (sS 8 (sS 4 (sS 2 (sS 1 (sR 75 14 94 4 sL) (sR 1091 10 95 5 sL)) (sS 1 (sR 17 5 110 6 sL) sL)) (sS 2 (sS 1 (sR 75 14 94 4 sL) (sR 75 14 94 4 sL)) (sS 1 (sR 715 14 95 3 sL) (sR 15 14 115 4 sL)))) (sS 4 (sS 2 sL (sS 1 (sE (sS 3 (sS 1 sL (sS 1 (sR 1098 0 95 4 sL) sL)) (sS 1 (sR 1091 10 95 4 sL) sL))) (sR 75 14 94 4 sL))) (sS 2 (sS 1 (sR 75 14 94 4 sL) (sR 75 14 94 4 sL)) (sS 1 (sR 75 14 94 4 sL) (sS 1 (sR 75 14 94 4 sL) (sR 75 14 94 4 sL))))))))) (sS 1 (sE (sS 6 (sS 3 (sS 1 (sR 1098 0 95 5 sL) (sS 1 (sR 1298 0 110 5 sL) (sR 1098 0 95 5 sL))) (sS 1 sL (sS 1 (sE (sS 3 (sS 1 sL (sS 1 (sR 1298 0 84 4 sL) (sR 1298 0 84 4 sL))) (sS 1 (sR 1091 10 95 4 sL) (sS 1 sL (sR 1091 10 95 4 sL))))) (sR 75 14 94 4 sL)))) (sS 3 (sS 1 (sR 75 14 94 4 sL) (sS 1 (sE (sS 2 (sS 1 (sR 1098 0 95 4 sL) sL) (sS 1 (sR 1091 10 95 4 sL) sL))) (sR 27 8 94 4 sL))) (sS 2 (sS 1 sL (sR 1298 0 84 5 sL)) (sS 1 (sR 1302 0 84 4 sL) (sR 1298 0 84 5 sL)))))) (sR 1298 0 84 5 sL))) (sS 2 (sS 1 (sR 1298 0 110 6 sL) (sR 1298 0 84 5 sL)) (sS 1 (sR 1298 0 84 5 sL) (sS 1 (sE (sS 4 (sS 2 (sS 1 (sR 1034 4 84 6 sL) (sR 1034 0 95 6 sL)) (sS 1 sL (sR 1298 0 84 5 sL))) (sS 2 (sS 1 (sR 1379 10 94 3 sL) sL) (sS 1 (sE (sS 2 (sS 1 (sR 1098 0 95 4 sL) sL) (sS 1 (sR 1091 10 95 4 sL) sL))) (sS 1 (sR 1298 0 84 5 sL) (sR 715 14 95 3 sL)))))) (sR 17 5 110 6 sL))))) 8 (((expand 8 (((expand 9 c0V).drop 32).take 1)).drop 32).take 9) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0_n32 : ANL 8 (((expand 8 (((expand 9 c0V).drop 32).take 1)).drop 41).take 17) :=
  snd_use (sS 8 (sS 4 (sS 2 (sS 1 (sR 1050 0 94 6 sL) (sE (sS 2 sL (sS 1 (sR 1226 1 95 5 sL) sL)))) (sS 1 (sR 75 14 94 4 sL) (sR 1298 8 94 6 sL))) (sS 2 (sS 1 (sR 1298 0 84 5 sL) (sR 1546 0 84 7 (sE (sS 8 (sS 4 sL (sS 2 sL (sS 1 sL (sR 1611 14 94 4 sL)))) sL)))) (sS 1 (sE (sS 2 sL (sS 1 sL (sR 75 14 94 4 sL)))) (sR 1298 8 84 6 sL)))) (sS 4 (sS 2 (sS 1 (sR 75 14 94 4 sL) (sR 1298 0 94 6 sL)) (sS 1 (sR 75 14 94 4 sL) (sR 1298 0 110 6 sL))) (sS 2 (sS 1 (sR 1298 0 84 5 sL) (sR 11 8 94 6 sL)) (sS 1 (sR 75 14 94 4 sL) (sS 1 (sR 1050 4 84 6 sL) (sR 1298 0 84 5 sL)))))) 8 (((expand 8 (((expand 9 c0V).drop 32).take 1)).drop 41).take 17) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0_n33 : ANL 8 ((expand 8 (((expand 9 c0V).drop 32).take 1)).drop 58) :=
  snd_use (sS 1 (sR 1 5 132 7 sL) (sE (sS 3 (sS 1 sL (sS 1 (sR 75 14 94 4 sL) sL)) (sS 1 sL (sS 1 (sR 272 0 84 5 sL) (sR 715 14 95 3 sL)))))) 8 ((expand 8 (((expand 9 c0V).drop 32).take 1)).drop 58) (by decide +kernel)

theorem c0_n26 : ANL 8 (expand 8 (((expand 9 c0V).drop 32).take 1)) := by
  apply anl_first (expand 8 (((expand 9 c0V).drop 32).take 1)) 10 c0_n27
  apply anl_next (expand 8 (((expand 9 c0V).drop 32).take 1)) 10 13 c0_n28
  apply anl_next (expand 8 (((expand 9 c0V).drop 32).take 1)) 23 5 c0_n29
  apply anl_next (expand 8 (((expand 9 c0V).drop 32).take 1)) 28 4 c0_n30
  apply anl_next (expand 8 (((expand 9 c0V).drop 32).take 1)) 32 9 c0_n31
  apply anl_next (expand 8 (((expand 9 c0V).drop 32).take 1)) 41 17 c0_n32
  exact c0_n33

set_option maxRecDepth 100000 in
theorem c0_n25g : (((expand 9 c0V).drop 32).take 1).all (fun ws => !(ws == [M60])) = true := by decide +kernel

theorem c0_n25 : ANL 9 (((expand 9 c0V).drop 32).take 1) :=
  anl_expand (k := 7) c0_n25g c0_n26

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0_n35 : ANL 8 (rkids (M2 ^^^ maskOf 1542 INP2P) 9 84 [63] (((expand 9 c0V).drop 33).take 1)) :=
  snd_use (sE (sS 17 (sS 8 (sS 4 (sS 2 (sS 1 (sR 304 0 84 4 sL) (sR 304 0 110 4 sL)) (sS 1 (sR 1607 10 110 5 sL) (sR 1862 0 110 5 sL))) (sS 2 (sS 1 (sR 1607 10 110 5 sL) (sR 1607 10 110 5 sL)) (sS 1 (sR 1606 4 110 6 sL) (sR 1607 10 110 5 sL)))) (sS 4 (sS 2 (sS 1 sL (sR 1607 10 110 5 sL)) (sS 1 (sR 1607 10 110 5 sL) (sR 1607 10 110 5 sL))) (sS 2 (sS 1 sL (sE (sS 11 sL (sS 6 (sS 2 (sS 1 sL (sR 1618 0 94 4 sL)) sL) sL)))) (sS 1 sL (sS 1 sL (sR 1607 10 110 5 sL)))))) (sS 9 (sS 4 (sS 2 (sS 1 (sR 320 0 110 6 sL) (sE (sS 3 (sS 1 (sR 256 0 84 5 sL) sL) (sS 1 sL (sS 1 sL (sR 272 0 84 4 sL)))))) (sS 1 (sR 1607 10 110 5 sL) (sR 1607 10 110 5 sL))) (sS 2 (sS 1 (sR 272 0 84 4 sL) (sR 256 0 84 6 sL)) (sS 1 (sR 1607 10 110 5 sL) (sS 1 sL (sR 1799 9 110 5 sL))))) (sS 4 (sS 2 (sS 1 (sR 272 0 84 5 sL) (sR 1607 10 110 5 sL)) (sS 1 (sR 1614 0 115 5 sL) (sR 1607 10 110 5 sL))) (sS 2 (sS 1 (sR 1607 10 110 5 sL) (sR 1607 10 110 5 sL)) (sS 1 (sR 1607 10 110 5 sL) (sS 1 sL (sR 1607 10 110 5 sL)))))))) 8 (rkids (M2 ^^^ maskOf 1542 INP2P) 9 84 [63] (((expand 9 c0V).drop 33).take 1)) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0_n34c : (((expand 9 c0V).drop 33).take 1).all (rchk (M2 ^^^ maskOf 1542 INP2P) 9 84 9 8 [63]) = true := by decide +kernel

theorem c0_n34 : ANL 9 (((expand 9 c0V).drop 33).take 1) :=
  anl_restrict (by decide +kernel) c0_n34c c0_n35

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0_n36 : ANL 9 (((expand 9 c0V).drop 34).take 1) :=
  snd_use (sE (sS 22 (sS 11 (sS 5 (sS 2 (sS 1 (sR 2064 0 84 6 sL) (sR 3098 0 84 5 sL)) (sS 1 (sR 3082 0 94 6 sL) (sS 1 (sR 3098 0 84 5 sL) (sR 3098 0 95 5 sL)))) (sS 3 (sS 1 (sR 272 0 110 7 sL) (sS 1 (sE (sS 3 (sS 1 (sR 2064 0 84 5 sL) (sS 1 (sR 75 14 94 4 sL) (sR 16 0 84 6 sL))) (sS 2 (sS 1 sL (sR 1095 10 110 5 sL)) (sS 1 (sR 2059 8 94 4 sL) (sR 715 14 95 3 sL))))) sL)) (sS 1 (sR 75 14 94 4 sL) (sS 1 (sR 1298 8 84 6 sL) (sR 3354 0 84 4 sL))))) (sS 5 (sS 2 (sS 1 (sR 3098 0 84 5 sL) (sR 3098 0 84 5 sL)) (sS 1 (sR 3098 0 84 5 sL) (sS 1 (sR 2064 0 84 6 sL) (sR 3098 0 84 5 sL)))) (sS 3 (sS 1 (sE (sS 2 (sS 1 sL (sR 2049 5 89 5 sL)) (sS 1 (sR 2705 6 89 3 sL) (sS 1 sL (sR 1298 0 84 5 sL))))) (sS 1 (sR 75 14 94 4 sL) (sR 1298 0 84 6 sL))) (sS 1 (sR 3098 0 84 5 sL) (sS 1 (sR 3098 0 84 5 sL) (sR 1091 10 94 6 sL)))))) (sS 11 (sS 5 (sS 2 (sS 1 (sR 3346 0 84 5 sL) (sE (sS 16 (sS 8 (sS 4 (sS 2 (sS 1 (sR 2059 8 94 4 sL) (sR 2059 8 94 4 sL)) (sS 1 sL (sR 2059 8 94 4 sL))) (sS 2 (sS 1 sL (sR 3082 8 95 5 sL)) (sS 1 (sR 11 8 94 4 sL) (sR 2059 8 94 4 sL)))) (sS 4 (sS 2 (sS 1 (sR 2059 8 94 4 sL) (sR 2059 8 94 4 sL)) (sS 1 (sR 2049 5 89 5 sL) (sR 2059 8 94 4 sL))) (sS 2 (sS 1 (sR 11 8 94 4 sL) (sR 1 5 115 6 sL)) (sS 1 (sR 2059 8 94 4 sL) (sR 2059 8 94 4 sL))))) (sS 8 (sS 4 (sS 2 (sS 1 sL (sR 2049 5 89 5 sL)) (sS 1 (sR 2699 8 95 3 sL) (sR 1038 0 84 6 sL))) (sS 2 sL (sS 1 (sR 2059 8 94 4 sL) (sR 2059 8 94 4 sL)))) (sS 4 (sS 2 sL (sS 1 (sE (sS 3 (sS 1 sL (sS 1 (sR 3082 0 115 4 sL) (sR 1 5 115 5 sL))) (sS 2 (sS 1 (sR 2049 5 89 4 sL) sL) (sS 1 (sR 3 8 94 5 sL) sL)))) (sR 2059 8 94 4 sL))) (sS 2 (sS 1 (sR 2059 8 94 4 sL) (sR 2059 8 94 4 sL)) (sS 1 (sR 2059 8 94 4 sL) (sS 1 (sR 2059 8 94 4 sL) (sR 2059 8 94 4 sL))))))))) (sS 1 (sR 3098 0 84 5 sL) (sS 1 (sE (sS 3 (sS 1 sL (sS 1 (sR 3098 0 95 5 sL) sL)) (sS 2 (sS 1 (sR 1095 10 110 5 sL) (sR 2699 8 95 3 sL)) (sS 1 (sR 715 14 95 3 sL) sL)))) (sR 3098 0 84 5 sL)))) (sS 3 (sS 1 (sR 1298 0 84 5 sL) (sS 1 (sR 3098 0 84 5 sL) (sR 3098 0 84 5 sL))) (sS 1 (sR 2075 8 94 4 sL) (sS 1 (sR 2699 8 95 4 sL) (sE (sS 3 sL (sS 1 sL (sS 1 (sR 2075 8 94 4 sL) (sR 667 8 95 3 sL))))))))) (sS 6 (sS 3 (sS 1 (sR 1306 0 84 5 sL) (sS 1 (sR 1050 8 84 6 sL) (sE (sS 2 (sS 1 sL (sR 1298 0 84 5 sL)) (sS 1 sL (sS 1 (sR 75 14 94 4 sL) sL)))))) (sS 1 (sR 3098 0 84 5 sL) (sS 1 (sR 3098 0 84 5 sL) (sR 3098 0 84 5 sL)))) (sS 3 (sS 1 (sR 3098 0 84 5 sL) (sS 1 (sR 3098 0 84 5 sL) (sR 3098 0 95 5 sL))) (sS 1 (sR 3098 0 84 5 sL) (sS 1 (sR 3098 0 84 5 sL) (sR 3098 0 84 5 sL)))))))) 9 (((expand 9 c0V).drop 34).take 1) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0_n37 : ANL 9 (((expand 9 c0V).drop 35).take 2) :=
  snd_use (sS 1 (sE (sS 5 (sS 2 (sS 1 (sE (sS 2 sL (sS 1 (sR 2064 0 84 5 sL) sL))) (sR 3346 0 84 5 sL)) (sS 1 (sE (sS 2 sL (sS 1 sL (sR 79 14 115 4 sL)))) (sS 1 (sR 1095 10 110 5 sL) (sR 1095 10 110 5 sL)))) (sS 2 (sS 1 (sE (sS 6 (sS 3 (sS 1 sL (sS 1 (sE (sS 3 (sS 1 sL (sS 1 (sR 1286 0 84 4 sL) (sR 1286 0 84 4 sL))) (sS 2 (sS 1 (sR 2048 0 115 5 sL) (sR 3082 0 115 4 sL)) (sS 1 sL (sR 3082 0 115 4 sL))))) (sR 2049 5 89 5 sL))) (sS 1 (sR 1286 0 84 5 sL) (sS 1 (sR 2049 5 89 5 sL) (sR 2059 8 94 4 sL)))) (sS 3 (sS 1 (sE (sS 2 (sS 1 sL (sR 3082 0 115 4 sL)) (sS 1 (sR 2049 5 89 4 sL) sL))) (sS 1 (sR 15 14 115 4 sL) (sR 1039 14 115 4 sL))) (sS 2 (sS 1 sL (sR 1286 0 84 5 sL)) (sS 1 (sR 1302 0 84 4 sL) (sR 1286 0 84 5 sL)))))) (sR 3098 0 84 5 sL)) (sS 1 (sR 79 14 115 4 sL) (sS 1 (sR 1103 14 115 4 sL) (sR 1103 14 115 4 sL)))))) (sR 1607 10 110 6 sL)) 9 (((expand 9 c0V).drop 35).take 2) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0_n38 : ANL 9 (((expand 9 c0V).drop 37).take 3) :=
  snd_use (sS 1 (sR 1286 0 84 7 (sE (sS 11 (sS 6 (sS 2 (sS 1 (sR 1350 4 132 5 sL) (sR 1351 10 110 4 sL)) (sS 1 sL (sS 2 sL (sR 1319 9 110 3 sL)))) sL) (sS 5 sL (sS 2 sL (sS 1 sL (sS 1 (sR 1351 10 110 4 sL) (sR 1351 10 110 4 sL)))))))) (sS 1 (sR 3098 0 84 5 sL) (sR 1095 10 110 5 sL))) 9 (((expand 9 c0V).drop 37).take 3) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0_n39 : ANL 9 (((expand 9 c0V).drop 40).take 3) :=
  snd_use (sS 1 (sR 1025 8 110 8 (sE (sS 15 (sS 7 (sS 3 (sS 1 sL (sS 1 (sR 1035 8 94 6 sL) sL)) (sS 2 (sS 1 (sR 1035 8 94 6 sL) (sR 1282 0 94 6 sL)) (sS 1 (sE (sS 8 (sS 4 (sS 2 sL (sS 1 sL (sR 15 14 115 4 sL))) sL) sL)) (sR 1035 8 94 6 sL)))) (sS 4 (sS 2 sL (sS 1 (sR 258 0 84 6 sL) (sR 3083 8 140 5 sL))) (sS 2 (sS 1 sL (sR 1095 10 110 5 sL)) (sS 1 (sE (sS 9 (sS 4 (sS 2 (sS 1 sL (sR 2962 3 84 3 sL)) sL) (sS 2 (sS 1 sL (sR 2962 3 84 3 sL)) (sS 1 sL (sS 1 (sR 2962 3 84 3 sL) sL)))) (sS 4 (sS 2 sL (sS 1 sL (sR 1099 14 94 4 sL))) (sS 2 sL (sS 1 sL (sS 1 sL (sR 2962 3 84 3 sL))))))) (sE (sS 2 (sS 1 sL (sR 1099 14 94 4 sL)) sL)))))) (sS 8 (sS 4 (sS 2 (sS 1 sL (sR 1 11 140 7 sL)) (sS 1 (sR 1607 10 110 6 sL) (sE (sS 2 sL (sS 1 sL (sR 2962 3 84 3 sL)))))) (sS 2 (sS 1 sL (sR 3099 8 95 4 sL)) (sS 1 (sR 3099 8 94 4 sL) (sR 1103 14 115 4 sL)))) (sS 4 (sS 2 (sS 1 (sR 1103 14 115 4 sL) sL) (sS 1 (sR 3097 5 89 5 sL) sL)) (sS 2 (sS 1 (sR 1035 8 94 6 sL) (sR 1035 8 94 6 sL)) (sS 1 (sR 1035 8 94 6 sL) (sR 1035 8 94 6 sL)))))))) (sS 1 (sE (sS 5 (sS 2 (sS 1 (sE (sS 3 (sS 1 (sR 1090 0 110 6 sL) (sS 1 (sR 4 0 84 7 sL) (sR 2075 8 94 4 sL))) (sS 1 sL (sS 1 sL (sR 1351 10 110 4 sL))))) (sR 3098 0 95 5 sL)) (sS 1 (sR 310 0 110 4 sL) (sS 1 (sR 1091 10 110 6 sL) (sE (sS 2 (sS 1 sL (sR 1094 0 110 5 sL)) (sS 1 (sR 75 14 94 4 sL) (sR 1031 9 110 5 sL))))))) (sS 3 (sS 1 (sR 1286 0 131 6 sL) (sS 1 (sR 75 14 94 4 sL) (sR 1031 9 110 6 sL))) (sS 1 (sR 1351 10 110 4 sL) (sS 1 (sR 2075 8 94 4 sL) (sR 2075 8 94 4 sL)))))) (sR 3098 0 84 5 sL))) 9 (((expand 9 c0V).drop 40).take 3) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0_n42 : ANL 8 ((expand 8 (((expand 9 c0V).drop 43).take 1)).take 14) :=
  snd_use (sS 7 (sS 3 (sS 1 (sR 1095 10 110 4 sL) (sS 1 (sR 1030 9 84 7 sL) (sR 1030 9 84 7 sL))) (sS 2 (sS 1 sL (sR 2064 0 84 6 sL)) (sS 1 (sR 2064 3 89 6 sL) (sR 1095 10 110 4 sL)))) (sS 3 (sS 1 (sR 2048 3 84 7 sL) (sS 1 (sR 2064 0 84 6 sL) (sE (sS 4 (sS 2 (sS 1 (sR 2064 0 84 5 sL) (sR 3354 0 84 4 sL)) (sS 1 (sR 16 1 84 6 sL) (sR 1127 10 110 3 sL))) (sS 2 (sS 1 (sR 1 5 89 6 sL) sL) (sS 1 (sR 1127 10 110 3 sL) (sS 1 sL (sE (sS 2 (sS 1 sL (sR 1338 0 84 3 sL)) sL))))))))) (sS 2 (sS 1 (sR 1095 10 110 4 sL) (sR 1030 4 115 7 (sE (sS 10 (sS 6 sL (sS 2 sL (sS 1 sL (sR 1046 0 84 4 sL)))) sL)))) (sS 1 (sR 1095 10 110 4 sL) (sR 1095 10 110 4 sL))))) 8 ((expand 8 (((expand 9 c0V).drop 43).take 1)).take 14) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0_n43 : ANL 8 (((expand 8 (((expand 9 c0V).drop 43).take 1)).drop 14).take 20) :=
  snd_use (sS 10 (sS 5 (sS 2 (sS 1 (sR 1040 1 84 7 sL) (sE (sS 3 (sS 1 (sR 2048 0 94 6 sL) (sS 1 (sR 16 0 84 6 sL) (sR 1095 10 110 4 sL))) (sS 1 sL (sS 1 sL (sR 3354 0 84 4 sL)))))) (sS 1 (sR 1095 10 110 4 sL) (sS 1 (sR 1030 9 84 7 (sE (sS 9 sL (sS 7 (sS 2 (sS 1 sL (sR 1106 0 94 4 sL)) sL) sL)))) (sE (sS 2 (sS 1 (sR 1094 0 110 5 sL) sL) sL))))) (sS 2 (sS 1 (sR 2064 0 84 5 sL) (sR 2064 0 84 6 sL)) (sS 1 (sE (sS 3 (sS 1 (sR 2064 0 84 5 sL) (sS 1 (sR 2064 0 84 5 sL) (sR 3338 0 140 5 sL))) (sS 2 (sS 1 (sR 2705 6 89 3 sL) sL) (sS 1 sL (sR 1095 10 110 4 sL))))) (sS 1 (sR 1095 10 110 4 sL) (sR 3088 0 89 6 sL))))) (sS 5 (sS 2 (sS 1 sL (sR 2064 0 84 5 sL)) (sS 1 (sR 2064 0 84 6 sL) (sS 1 (sE (sS 2 (sS 1 (sR 2705 6 89 3 sL) sL) sL)) (sR 1091 10 114 6 sL)))) (sS 2 (sS 1 (sR 2064 0 84 6 sL) (sE (sS 4 (sS 2 (sS 1 (sR 1094 0 110 5 sL) (sR 3354 0 84 4 sL)) (sS 1 sL (sR 1127 10 110 3 sL))) (sS 2 sL (sS 1 (sR 1127 10 110 3 sL) sL))))) (sS 1 (sR 1095 10 110 4 sL) (sS 1 (sR 1095 10 110 4 sL) (sR 1095 10 110 4 sL)))))) 8 (((expand 8 (((expand 9 c0V).drop 43).take 1)).drop 14).take 20) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0_n44 : ANL 8 (((expand 8 (((expand 9 c0V).drop 43).take 1)).drop 34).take 10) :=
  snd_use (sS 5 (sS 2 (sS 1 (sE (sS 20 (sS 10 (sS 5 (sS 2 (sS 1 (sR 75 14 94 4 sL) (sR 1040 0 94 6 sL)) (sS 1 (sR 1040 0 94 6 sL) sL)) (sS 2 (sS 1 (sR 272 0 84 6 sL) (sE (sS 2 (sS 1 sL (sR 1338 0 84 3 sL)) sL))) (sS 1 (sR 75 14 94 4 sL) (sS 1 sL (sR 75 14 94 4 sL))))) (sS 5 (sS 2 (sS 1 (sR 75 14 94 4 sL) (sR 2064 0 84 6 sL)) (sS 1 sL (sS 1 (sR 272 0 84 5 sL) (sR 272 0 84 6 sL)))) (sS 2 (sS 1 sL (sR 75 14 94 4 sL)) (sS 1 (sR 1040 0 94 6 sL) sL)))) (sS 10 (sS 5 (sS 2 (sS 1 (sE (sS 6 sL (sS 4 (sS 1 sL (sS 2 sL (sR 715 14 95 3 sL))) sL))) sL) (sS 1 (sR 75 14 94 4 sL) (sS 1 (sR 272 0 84 6 sL) sL))) (sS 2 (sS 1 sL (sR 272 0 84 5 sL)) (sS 1 sL (sS 1 (sR 75 14 94 4 sL) (sE (sS 3 (sS 1 sL (sS 1 sL (sR 715 14 95 3 sL))) sL)))))) (sS 5 (sS 2 (sS 1 (sR 272 3 84 6 sL) (sR 75 14 94 4 sL)) (sS 1 (sR 272 0 89 6 sL) (sS 1 sL (sR 272 0 84 6 sL)))) (sS 2 (sS 1 (sR 272 0 84 5 sL) (sR 1025 5 94 6 sL)) (sS 1 (sR 75 14 94 4 sL) (sS 1 (sR 1025 5 115 6 sL) sL))))))) (sR 1030 9 84 7 (sE (sS 11 sL (sS 5 (sS 2 (sS 1 sL (sR 1106 0 94 4 sL)) sL) sL))))) (sS 1 (sR 2064 0 84 6 sL) (sS 1 (sE (sS 2 sL (sS 1 sL (sR 79 14 115 4 sL)))) (sR 1095 10 110 4 sL)))) (sS 2 (sS 1 (sR 2064 0 84 6 sL) (sE (sS 13 (sS 6 (sS 3 sL (sS 1 sL (sS 1 (sR 1030 0 115 6 sL) (sR 1095 10 110 4 sL)))) (sS 3 (sS 1 (sR 1095 10 110 4 sL) (sS 1 (sR 1095 10 110 4 sL) sL)) (sS 2 (sS 1 (sR 1095 10 110 4 sL) (sR 1095 10 110 4 sL)) (sS 1 (sR 1095 10 110 4 sL) (sR 1095 10 110 4 sL))))) (sS 6 (sS 3 (sS 1 (sR 1095 10 110 4 sL) (sS 1 (sR 1095 10 110 4 sL) sL)) (sS 1 (sR 1095 10 110 4 sL) sL)) (sS 3 (sS 1 (sR 1031 9 110 5 sL) (sS 1 sL (sR 1095 10 110 4 sL))) (sS 2 sL (sS 1 (sR 1095 10 110 4 sL) sL))))))) (sS 1 sL (sS 1 (sR 2064 0 84 5 sL) (sR 2064 0 84 5 sL))))) 8 (((expand 8 (((expand 9 c0V).drop 43).take 1)).drop 34).take 10) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0_n45 : ANL 8 ((expand 8 (((expand 9 c0V).drop 43).take 1)).drop 44) :=
  snd_use (sS 7 (sS 3 (sS 1 (sR 1031 9 132 6 sL) (sS 1 (sR 2064 0 84 6 sL) (sE (sS 2 (sS 1 sL (sR 1095 10 110 4 sL)) (sS 1 sL (sR 1031 9 110 5 sL)))))) (sS 2 (sS 1 (sR 1094 0 110 6 sL) (sR 1095 10 110 4 sL)) (sS 1 (sR 2064 0 84 6 sL) (sE (sS 2 sL (sS 1 (sR 2705 6 89 3 sL) (sS 1 sL (sR 1095 10 110 4 sL)))))))) (sS 4 (sS 2 (sS 1 (sR 1025 5 114 7 sL) (sR 1095 10 110 4 sL)) (sS 1 (sR 2064 0 84 6 sL) (sR 2064 0 84 5 sL))) (sS 2 (sS 1 (sR 1025 8 94 7 (sE (sS 8 (sS 4 (sS 2 (sS 1 (sR 1095 10 110 4 sL) sL) sL) (sS 2 (sS 1 (sR 1095 10 110 4 sL) sL) (sS 1 sL (sR 1095 10 110 4 sL)))) (sS 4 (sS 2 (sS 1 sL (sR 1031 9 110 4 sL)) sL) sL)))) (sR 1095 10 110 4 sL)) (sS 1 (sR 2064 0 84 6 sL) (sR 2064 0 84 5 sL))))) 8 ((expand 8 (((expand 9 c0V).drop 43).take 1)).drop 44) (by decide +kernel)

theorem c0_n41 : ANL 8 (expand 8 (((expand 9 c0V).drop 43).take 1)) := by
  apply anl_first (expand 8 (((expand 9 c0V).drop 43).take 1)) 14 c0_n42
  apply anl_next (expand 8 (((expand 9 c0V).drop 43).take 1)) 14 20 c0_n43
  apply anl_next (expand 8 (((expand 9 c0V).drop 43).take 1)) 34 10 c0_n44
  exact c0_n45

set_option maxRecDepth 100000 in
theorem c0_n40g : (((expand 9 c0V).drop 43).take 1).all (fun ws => !(ws == [M60])) = true := by decide +kernel

theorem c0_n40 : ANL 9 (((expand 9 c0V).drop 43).take 1) :=
  anl_expand (k := 7) c0_n40g c0_n41

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0_n46 : ANL 9 (((expand 9 c0V).drop 44).take 1) :=
  snd_use (sE (sS 22 (sS 11 (sS 5 (sS 2 (sS 1 (sR 1094 1 132 6 sL) (sR 11 8 94 6 sL)) (sS 1 (sR 3098 0 84 5 sL) (sS 1 (sR 16 0 110 7 sL) (sR 11 8 94 6 sL)))) (sS 3 (sS 1 (sE (sS 1 sL (sS 1 (sR 1226 1 95 5 sL) sL))) (sS 1 (sR 3354 0 84 4 sL) (sR 3354 0 84 4 sL))) (sS 1 (sR 3082 0 94 6 sL) (sS 1 (sR 3098 0 84 5 sL) (sR 3098 0 95 5 sL))))) (sS 5 (sS 2 (sS 1 (sR 11 8 94 6 sL) (sR 3098 0 84 5 sL)) (sS 1 (sE (sS 3 (sS 1 (sR 1094 0 110 5 sL) (sS 1 sL (sR 3354 0 84 4 sL))) (sS 2 (sS 1 (sR 1095 10 110 4 sL) (sR 1091 10 110 5 sL)) (sS 1 (sR 1031 9 110 5 sL) sL)))) (sS 1 (sR 1095 10 110 5 sL) (sR 3098 0 84 5 sL)))) (sS 3 (sS 1 (sR 1095 10 110 4 sL) (sS 1 (sR 2064 0 84 6 sL) (sR 3098 0 84 5 sL))) (sS 1 (sE (sS 2 (sS 1 sL (sR 1094 0 110 5 sL)) (sS 1 (sR 75 14 94 4 sL) (sR 1031 9 110 5 sL)))) (sS 1 (sR 2064 0 84 5 sL) (sR 3098 0 84 5 sL)))))) (sS 11 (sS 5 (sS 2 (sS 1 (sR 3098 0 84 5 sL) (sR 3098 0 84 5 sL)) (sS 1 (sR 2699 8 95 4 sL) (sS 1 (sR 2075 8 94 4 sL) (sR 1103 14 115 4 sL)))) (sS 3 (sS 1 (sR 11 8 94 6 sL) (sS 1 (sR 3098 0 84 5 sL) (sR 1050 0 95 6 sL))) (sS 1 (sE (sS 3 (sS 1 (sR 1094 0 110 5 sL) (sS 1 (sR 1094 0 110 5 sL) sL)) (sS 1 sL (sS 1 (sR 75 14 94 4 sL) (sR 1031 9 110 5 sL))))) (sS 1 (sR 3098 0 84 5 sL) (sE (sS 13 (sS 6 (sS 3 (sS 1 (sR 1030 9 132 6 sL) (sS 1 (sR 2059 8 94 4 sL) (sR 2059 8 94 4 sL))) (sS 1 (sR 1030 0 132 6 sL) (sS 1 (sR 2059 8 94 4 sL) sL))) (sS 3 (sS 1 (sR 2059 8 94 4 sL) (sS 1 (sR 3338 0 84 4 sL) (sR 3082 8 95 5 sL))) (sS 2 (sS 1 (sR 2059 8 94 4 sL) (sR 2059 8 94 4 sL)) (sS 1 (sR 1031 9 110 5 sL) (sR 1095 10 110 4 sL))))) (sS 7 (sS 3 (sS 1 (sR 2059 8 94 4 sL) (sS 1 sL (sR 2059 8 94 4 sL))) (sS 2 (sS 1 (sR 2699 8 95 3 sL) sL) (sS 1 (sR 1034 0 95 6 sL) (sR 1031 9 110 5 sL)))) (sS 3 (sS 1 (sR 2059 8 94 4 sL) (sS 1 sL (sR 2059 8 94 4 sL))) (sS 2 (sS 1 (sR 2059 8 94 4 sL) (sR 2059 8 94 4 sL)) (sS 1 (sR 2059 8 94 4 sL) (sR 2059 8 94 4 sL))))))))))) (sS 5 (sS 2 (sS 1 (sR 3098 0 84 5 sL) (sE (sS 3 (sS 1 (sR 1094 0 110 5 sL) (sS 1 sL (sR 3098 0 95 5 sL))) (sS 2 (sS 1 (sR 1095 10 110 4 sL) (sR 1031 9 110 5 sL)) (sS 1 (sR 2699 8 95 3 sL) (sR 75 14 94 4 sL)))))) (sS 1 (sR 11 8 94 6 sL) (sS 1 (sR 1306 0 84 5 sL) (sR 3098 0 84 5 sL)))) (sS 3 (sS 1 (sR 3098 0 84 5 sL) (sS 1 (sR 3098 0 84 5 sL) (sR 3098 0 84 5 sL))) (sS 1 (sR 3098 0 84 5 sL) (sS 1 (sR 3098 0 95 5 sL) (sR 3098 0 84 5 sL)))))))) 9 (((expand 9 c0V).drop 44).take 1) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0_n47 : ANL 9 (((expand 9 c0V).drop 45).take 3) :=
  snd_use (sS 1 (sR 1794 8 110 8 (sE (sS 16 (sS 8 (sS 4 (sS 2 (sS 1 (sR 1814 0 84 5 sL) (sR 1814 0 110 5 sL)) (sS 1 (sR 3858 0 84 5 sL) (sR 3858 0 94 5 sL))) (sS 2 (sS 1 sL (sR 1862 0 110 5 sL)) (sS 1 (sR 1798 0 84 6 sL) sL))) (sS 4 (sS 2 (sS 1 sL (sR 3858 0 84 5 sL)) (sS 1 (sR 1862 0 110 5 sL) (sR 1862 0 116 5 sL))) (sS 2 (sS 1 sL (sR 16 0 114 6 sL)) sL))) (sS 8 (sS 4 (sS 2 (sS 1 (sR 1798 0 84 6 sL) (sR 16 0 84 6 sL)) sL) (sS 2 (sS 1 (sR 1798 0 84 6 sL) sL) (sS 1 sL (sR 16 0 89 6 sL)))) (sS 4 (sS 2 sL (sS 1 (sE (sS 2 (sS 1 (sR 1806 0 84 4 sL) (sR 17 5 114 4 sL)) (sS 1 sL (sS 1 sL (sR 1814 0 84 4 sL))))) (sR 1862 0 110 5 sL))) (sS 2 (sS 1 (sR 3858 0 84 5 sL) sL) sL)))))) (sS 1 (sE (sS 4 (sS 2 (sS 1 (sR 310 0 110 4 sL) (sE (sS 2 sL (sS 1 sL (sS 1 (sR 1226 1 95 5 sL) sL))))) (sS 1 (sR 310 0 110 4 sL) (sR 2072 0 131 5 sL))) (sS 2 (sS 1 (sR 1286 0 110 6 sL) (sR 2699 8 95 4 sL)) (sS 1 (sR 2699 8 95 4 sL) (sS 1 (sE (sS 4 (sS 2 (sS 1 (sR 1298 0 84 5 sL) (sR 1226 1 95 5 sL)) (sS 1 (sR 1298 0 84 5 sL) (sR 75 14 94 4 sL))) (sS 2 (sS 1 (sR 1299 8 94 4 sL) (sR 2699 8 95 4 sL)) sL))) sL))))) (sR 3098 0 84 5 sL))) 9 (((expand 9 c0V).drop 45).take 3) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0_n48 : ANL 9 (((expand 9 c0V).drop 48).take 3) :=
  snd_use (sS 1 (sR 16 3 84 8 (sE (sS 16 (sS 8 (sS 4 (sS 2 (sS 1 (sR 3370 0 84 3 sL) (sR 3370 0 84 3 sL)) (sS 1 (sR 3082 0 95 5 sL) (sE (sS 9 (sS 4 (sS 2 (sS 1 sL (sR 1030 0 84 4 sL)) sL) sL) sL)))) (sS 2 sL (sS 1 sL (sR 294 0 84 4 sL)))) (sS 4 (sS 2 (sS 1 (sR 1286 0 84 4 sL) (sR 1282 10 114 6 sL)) (sS 1 (sR 3082 0 94 5 sL) (sR 1282 0 84 6 sL))) (sS 2 (sS 1 (sR 1282 10 114 6 sL) (sR 3082 0 95 5 sL)) (sS 1 (sR 3330 0 94 5 sL) sL)))) (sS 8 (sS 4 (sS 2 (sS 1 (sR 2075 8 94 4 sL) (sR 2075 8 95 4 sL)) (sS 1 (sR 1286 0 132 5 sL) (sR 3082 0 95 5 sL))) (sS 2 (sS 1 (sR 3082 0 95 5 sL) sL) (sS 1 (sR 3082 0 95 5 sL) (sR 2048 0 89 6 sL)))) (sS 4 (sS 2 (sS 1 sL (sR 3082 0 95 5 sL)) (sS 1 (sR 3082 0 84 5 sL) (sR 3082 0 95 5 sL))) (sS 2 (sS 1 (sR 3082 0 95 5 sL) sL) (sS 1 (sR 3082 0 95 5 sL) (sR 3082 0 95 5 sL)))))))) (sS 1 (sR 3098 0 84 5 sL) (sR 1095 10 110 5 sL))) 9 (((expand 9 c0V).drop 48).take 3) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0_n51 : ANL 8 ((expand 8 (((expand 9 c0V).drop 51).take 1)).take 8) :=
  snd_use (sS 4 (sS 2 (sS 1 (sR 3082 8 95 6 sL) (sR 1286 0 84 6 sL)) (sS 1 (sR 1031 9 110 5 sL) (sR 1286 0 116 6 sL))) (sS 2 (sS 1 (sR 1286 0 116 6 sL) (sR 2059 8 94 4 sL)) (sS 1 (sR 2059 8 94 4 sL) (sE (sS 20 (sS 10 (sS 5 (sS 2 (sS 1 (sR 1286 0 84 5 sL) (sR 1286 0 84 6 sL)) (sS 1 sL (sS 1 (sR 2059 8 94 4 sL) (sR 1030 0 132 6 sL)))) (sS 2 (sS 1 (sR 1030 0 132 6 sL) sL) sL)) (sS 5 (sS 2 (sS 1 (sR 2059 8 94 4 sL) (sR 1034 0 132 6 sL)) (sS 1 sL (sS 1 (sR 1286 0 84 6 sL) sL))) (sS 2 (sS 1 (sE (sS 2 (sS 1 sL (sR 1319 9 110 3 sL)) sL)) (sR 1286 0 84 5 sL)) (sS 1 sL (sS 1 (sR 2059 8 94 4 sL) (sR 1286 0 84 6 sL)))))) (sS 10 (sS 5 (sS 2 sL (sS 1 (sR 2059 8 94 4 sL) (sS 1 (sR 1606 0 110 6 sL) sL))) (sS 2 (sS 1 (sR 2059 8 94 4 sL) sL) (sS 1 (sR 2059 8 94 4 sL) (sS 1 (sR 2059 8 94 4 sL) sL)))) (sS 5 (sS 2 (sS 1 (sR 1286 0 84 6 sL) sL) (sS 1 (sR 1286 0 84 6 sL) (sS 1 (sR 1286 0 84 5 sL) (sR 2304 0 89 6 sL)))) (sS 2 (sS 1 (sR 2059 8 94 4 sL) (sR 1034 0 95 6 sL)) (sS 1 sL (sS 1 (sR 1034 4 94 6 sL) (sR 2059 8 94 4 sL))))))))))) 8 ((expand 8 (((expand 9 c0V).drop 51).take 1)).take 8) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0_n52 : ANL 8 (((expand 8 (((expand 9 c0V).drop 51).take 1)).drop 8).take 9) :=
  snd_use (sS 4 (sS 2 (sS 1 (sR 1031 9 110 6 sL) (sR 1286 0 84 6 sL)) (sS 1 (sE (sS 4 (sS 2 (sS 1 (sR 2059 8 94 4 sL) (sR 1286 0 84 5 sL)) (sS 1 (sR 1294 0 84 4 sL) (sR 1031 9 110 5 sL))) (sS 2 (sS 1 (sR 715 14 95 4 sL) (sR 1286 0 84 5 sL)) sL))) (sR 2059 8 94 4 sL))) (sS 2 (sS 1 (sE (sS 13 (sS 6 (sS 3 (sS 1 (sR 1286 0 110 5 sL) (sS 1 (sR 3082 8 95 5 sL) (sR 1286 0 110 5 sL))) (sS 1 (sR 1286 0 110 5 sL) (sS 1 (sR 3370 0 84 3 sL) (sE (sS 11 (sS 5 (sS 2 sL (sS 1 sL (sS 1 sL (sR 1282 0 84 5 sL)))) sL) (sS 5 (sS 2 (sS 1 sL (sR 1282 0 84 5 sL)) sL) sL)))))) (sS 3 (sS 1 (sR 1286 0 110 5 sL) (sS 1 (sR 3082 8 95 5 sL) (sE (sS 3 (sS 1 sL (sS 1 (sR 1286 0 84 4 sL) (sR 1286 0 84 4 sL))) (sS 2 (sS 1 (sR 2048 0 115 5 sL) (sR 3082 0 115 4 sL)) (sS 1 sL (sR 3082 0 115 4 sL))))))) (sS 2 (sS 1 (sR 3082 8 95 5 sL) sL) (sS 1 (sR 1286 0 110 5 sL) (sR 1318 0 84 4 sL))))) (sS 7 (sS 3 (sS 1 (sR 3082 8 95 5 sL) (sS 1 (sR 3082 0 95 5 sL) sL)) (sS 2 sL (sS 1 sL (sR 1038 0 84 5 sL)))) (sS 3 (sS 1 (sR 3082 8 95 5 sL) (sS 1 sL (sR 1350 0 110 5 sL))) (sS 2 (sS 1 (sR 3098 0 95 5 sL) sL) (sS 1 (sR 3082 8 94 5 sL) sL)))))) (sE (sS 2 (sS 1 sL (sR 2 0 84 7 sL)) (sS 1 sL (sR 2699 8 95 3 sL))))) (sS 1 (sR 2059 8 94 4 sL) (sS 1 (sR 1286 0 84 6 sL) (sR 2059 8 94 4 sL))))) 8 (((expand 8 (((expand 9 c0V).drop 51).take 1)).drop 8).take 9) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0_n53 : ANL 8 (((expand 8 (((expand 9 c0V).drop 51).take 1)).drop 17).take 9) :=
  snd_use (sS 4 (sS 2 (sS 1 (sR 1286 0 84 6 sL) (sR 1025 8 110 7 sL)) (sS 1 (sE (sS 4 (sS 2 (sS 1 (sR 1286 0 84 5 sL) (sE (sS 2 (sS 1 sL (sR 1319 9 110 3 sL)) sL))) (sS 1 (sR 3338 0 84 4 sL) (sR 3338 0 84 4 sL))) (sS 2 (sS 1 (sR 1031 9 110 5 sL) (sR 1319 9 110 3 sL)) (sS 1 (sR 2059 8 94 4 sL) (sS 1 (sR 2059 8 94 4 sL) sL))))) (sR 1286 0 84 5 sL))) (sS 2 (sS 1 (sR 1286 0 84 6 sL) (sR 1286 0 84 5 sL)) (sS 1 (sR 1286 0 84 5 sL) (sS 1 (sR 513 8 94 7 (sS 1 (sR 1543 9 110 6 sL) (sE (sS 3 sL (sS 1 sL (sS 1 sL (sR 1543 9 110 5 sL))))))) (sR 2059 8 94 4 sL))))) 8 (((expand 8 (((expand 9 c0V).drop 51).take 1)).drop 17).take 9) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0_n54 : ANL 8 (((expand 8 (((expand 9 c0V).drop 51).take 1)).drop 26).take 2) :=
  snd_use (sS 1 (sE (sS 20 (sS 10 (sS 5 (sS 2 (sS 1 (sR 1282 0 94 6 sL) (sR 1282 0 94 6 sL)) (sS 1 (sR 11 8 94 4 sL) (sS 1 (sR 11 8 94 4 sL) (sR 65 5 115 6 sL)))) (sS 2 (sS 1 (sR 1282 0 84 6 sL) sL) (sS 1 (sR 11 8 94 4 sL) (sS 1 (sE (sS 11 (sS 5 (sS 2 sL (sS 1 sL (sS 1 sL (sR 1282 0 84 5 sL)))) sL) (sS 5 (sS 2 (sS 1 sL (sR 1282 0 84 5 sL)) sL) sL))) sL)))) (sS 5 (sS 2 (sS 1 (sR 11 8 94 4 sL) (sR 3082 8 95 6 sL)) (sS 1 sL (sS 1 (sR 11 8 94 4 sL) (sR 1034 0 95 6 sL)))) (sS 2 (sS 1 (sR 1282 0 84 6 sL) sL) (sS 1 (sR 11 8 94 4 sL) (sS 1 (sR 1025 5 132 6 sL) sL))))) (sS 10 (sS 5 (sS 2 (sS 1 (sR 11 8 94 4 sL) (sE (sS 11 (sS 5 (sS 2 sL (sS 1 (sR 1282 0 84 5 sL) sL)) sL) (sS 5 (sS 2 (sS 1 sL (sR 1282 0 94 5 sL)) sL) sL)))) (sS 1 sL (sS 1 (sR 1282 0 84 5 sL) (sR 5 11 110 6 sL)))) (sS 2 (sS 1 (sE (sS 2 sL (sS 1 sL (sR 2699 8 95 3 sL)))) (sR 1282 0 84 5 sL)) (sS 1 (sR 1034 0 84 6 sL) sL))) (sS 5 (sS 2 (sS 1 (sR 1282 0 132 6 sL) (sR 1282 0 84 6 sL)) (sS 1 (sR 11 8 94 4 sL) (sS 1 (sR 1282 0 94 6 sL) (sR 11 8 94 4 sL)))) (sS 3 (sS 1 (sR 1031 9 110 6 sL) (sS 1 (sR 1282 0 84 5 sL) (sR 1034 8 95 6 sL))) (sS 1 sL (sS 1 (sR 1089 14 95 6 sL) sL))))))) (sR 1286 0 84 6 sL)) 8 (((expand 8 (((expand 9 c0V).drop 51).take 1)).drop 26).take 2) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0_n55 : ANL 8 (((expand 8 (((expand 9 c0V).drop 51).take 1)).drop 28).take 10) :=
  snd_use (sS 5 (sS 2 (sS 1 (sE (sS 16 (sS 8 (sS 4 (sS 2 (sS 1 (sR 2059 8 94 4 sL) (sR 2059 8 94 4 sL)) (sS 1 sL (sR 2059 8 94 4 sL))) (sS 2 (sS 1 sL (sR 3082 8 95 5 sL)) (sS 1 (sR 11 8 94 4 sL) (sR 2059 8 94 4 sL)))) (sS 4 (sS 2 (sS 1 (sR 2059 8 94 4 sL) (sR 2059 8 94 4 sL)) (sS 1 (sR 2049 5 89 5 sL) (sR 2059 8 94 4 sL))) (sS 2 (sS 1 (sR 11 8 94 4 sL) (sR 1 5 115 6 sL)) (sS 1 (sR 2059 8 94 4 sL) (sR 2059 8 94 4 sL))))) (sS 8 (sS 4 (sS 2 (sS 1 sL (sR 2049 5 89 5 sL)) (sS 1 (sR 2699 8 95 3 sL) (sR 1038 0 84 6 sL))) (sS 2 sL (sS 1 (sR 2059 8 94 4 sL) (sR 2059 8 94 4 sL)))) (sS 4 (sS 2 sL (sS 1 (sE (sS 3 (sS 1 sL (sS 1 (sR 3082 0 115 4 sL) (sR 1 5 115 5 sL))) (sS 2 (sS 1 (sR 2049 5 89 4 sL) sL) (sS 1 (sR 3 8 94 5 sL) sL)))) (sR 2059 8 94 4 sL))) (sS 2 (sS 1 (sR 2059 8 94 4 sL) (sR 2059 8 94 4 sL)) (sS 1 (sR 2059 8 94 4 sL) (sS 1 (sR 2059 8 94 4 sL) (sR 2059 8 94 4 sL)))))))) (sE (sS 6 (sS 3 (sS 1 sL (sS 1 (sE (sS 3 (sS 1 sL (sS 1 (sR 1286 0 84 4 sL) (sR 1286 0 84 4 sL))) (sS 2 (sS 1 (sR 2048 0 115 5 sL) (sR 3082 0 115 4 sL)) (sS 1 sL (sR 3082 0 115 4 sL))))) (sR 2049 5 89 5 sL))) (sS 1 (sR 1286 0 84 5 sL) (sS 1 (sR 2049 5 89 5 sL) (sR 2059 8 94 4 sL)))) (sS 3 (sS 1 (sR 1039 14 115 4 sL) (sS 1 sL (sE (sS 2 (sS 1 sL (sR 3082 0 115 4 sL)) (sS 1 (sR 2049 5 89 4 sL) sL))))) (sS 2 (sS 1 (sR 15 14 115 4 sL) (sR 1286 0 84 5 sL)) (sS 1 (sR 1302 0 84 4 sL) (sR 1286 0 84 5 sL))))))) (sS 1 (sR 2059 8 94 4 sL) (sS 1 (sE (sS 13 (sS 6 (sS 3 (sS 1 (sR 1030 9 132 6 sL) (sS 1 (sR 2059 8 94 4 sL) (sR 2059 8 94 4 sL))) (sS 1 (sR 1030 0 132 6 sL) (sS 1 (sR 2059 8 94 4 sL) sL))) (sS 3 (sS 1 (sR 2059 8 94 4 sL) (sS 1 (sR 3338 0 84 4 sL) (sR 3082 8 95 5 sL))) (sS 2 (sS 1 (sR 2059 8 94 4 sL) (sR 2059 8 94 4 sL)) (sS 1 (sR 1031 9 110 5 sL) (sR 1095 10 110 4 sL))))) (sS 7 (sS 3 (sS 1 (sR 2059 8 94 4 sL) (sS 1 sL (sR 2059 8 94 4 sL))) (sS 2 (sS 1 (sR 2699 8 95 3 sL) sL) (sS 1 (sR 1034 0 95 6 sL) (sR 1031 9 110 5 sL)))) (sS 3 (sS 1 (sR 2059 8 94 4 sL) (sS 1 sL (sR 2059 8 94 4 sL))) (sS 2 (sS 1 (sR 2059 8 94 4 sL) (sR 2059 8 94 4 sL)) (sS 1 (sR 2059 8 94 4 sL) (sR 2059 8 94 4 sL))))))) (sR 1286 0 84 6 sL)))) (sS 2 (sS 1 sL (sR 2059 8 94 4 sL)) (sS 1 (sR 1607 10 110 6 sL) (sS 1 (sR 1286 14 110 6 sL) (sR 2059 8 94 4 sL))))) 8 (((expand 8 (((expand 9 c0V).drop 51).take 1)).drop 28).take 10) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0_n56 : ANL 8 (((expand 8 (((expand 9 c0V).drop 51).take 1)).drop 38).take 15) :=
  snd_use (sS 7 (sS 3 (sS 1 (sR 513 8 94 7 (sE (sS 9 (sS 4 sL (sS 2 (sS 1 sL (sR 2048 0 84 5 sL)) sL)) sL))) (sS 1 (sR 2059 8 94 4 sL) (sR 1286 0 84 5 sL))) (sS 2 (sS 1 (sR 513 5 110 7 (sE (sS 8 (sS 4 sL (sS 2 sL (sS 1 (sR 2699 8 95 3 sL) (sR 2699 8 95 3 sL)))) sL))) (sE (sS 2 sL (sS 1 (sR 2059 8 94 4 sL) (sE (sS 2 sL (sS 1 sL (sR 2699 8 95 3 sL)))))))) (sS 1 (sR 1035 8 132 6 sL) (sR 1038 0 84 6 sL)))) (sS 4 (sS 2 (sS 1 (sE (sS 2 sL (sS 1 sL (sS 1 sL (sR 2049 5 89 5 sL))))) (sR 2059 8 94 4 sL)) (sS 1 (sR 1286 14 116 6 sL) (sR 1286 0 84 6 sL))) (sS 2 (sS 1 (sR 2059 8 94 4 sL) (sR 1286 0 84 6 sL)) (sS 1 (sR 1286 0 84 5 sL) (sR 1286 14 110 6 sL))))) 8 (((expand 8 (((expand 9 c0V).drop 51).take 1)).drop 38).take 15) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0_n57 : ANL 8 ((expand 8 (((expand 9 c0V).drop 51).take 1)).drop 53) :=
  snd_use (sS 3 (sS 1 (sR 2059 8 94 4 sL) (sS 1 (sR 1031 9 110 6 sL) (sR 1286 0 84 5 sL))) (sS 2 (sS 1 (sR 1034 8 95 7 (sE (sS 10 (sS 5 sL (sS 2 sL (sS 1 (sR 2753 6 95 3 sL) sL))) (sS 5 (sS 2 (sS 1 sL (sR 2129 5 94 3 sL)) sL) sL)))) (sE (sS 3 (sS 1 sL (sS 1 sL (sR 2059 8 94 4 sL))) (sS 1 sL (sS 1 (sR 2699 8 95 3 sL) (sR 1286 0 84 5 sL)))))) (sS 1 (sR 523 8 115 6 sL) (sR 2059 8 94 4 sL)))) 8 ((expand 8 (((expand 9 c0V).drop 51).take 1)).drop 53) (by decide +kernel)

theorem c0_n50 : ANL 8 (expand 8 (((expand 9 c0V).drop 51).take 1)) := by
  apply anl_first (expand 8 (((expand 9 c0V).drop 51).take 1)) 8 c0_n51
  apply anl_next (expand 8 (((expand 9 c0V).drop 51).take 1)) 8 9 c0_n52
  apply anl_next (expand 8 (((expand 9 c0V).drop 51).take 1)) 17 9 c0_n53
  apply anl_next (expand 8 (((expand 9 c0V).drop 51).take 1)) 26 2 c0_n54
  apply anl_next (expand 8 (((expand 9 c0V).drop 51).take 1)) 28 10 c0_n55
  apply anl_next (expand 8 (((expand 9 c0V).drop 51).take 1)) 38 15 c0_n56
  exact c0_n57

set_option maxRecDepth 100000 in
theorem c0_n49g : (((expand 9 c0V).drop 51).take 1).all (fun ws => !(ws == [M60])) = true := by decide +kernel

theorem c0_n49 : ANL 9 (((expand 9 c0V).drop 51).take 1) :=
  anl_expand (k := 7) c0_n49g c0_n50

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0_n59 : ANL 8 (rkids (M2 ^^^ maskOf 16 INP2P) 0 110 [63] (((expand 9 c0V).drop 52).take 1)) :=
  snd_use (sE (sS 17 (sS 8 (sS 4 (sS 2 (sS 1 (sR 3354 0 84 4 sL) (sR 3354 0 84 4 sL)) (sS 1 (sR 294 0 84 4 sL) (sR 294 0 110 4 sL))) (sS 2 (sS 1 (sE (sS 11 (sS 7 sL (sS 2 (sS 1 (sR 3078 0 84 4 sL) sL) sL)) sL)) sL) (sS 1 sL (sR 3098 0 95 5 sL)))) (sS 4 (sS 2 (sS 1 sL (sR 3346 0 84 5 sL)) (sS 1 (sR 3098 0 84 5 sL) (sR 3098 0 84 5 sL))) (sS 2 (sS 1 (sR 1286 0 84 4 sL) (sR 1282 0 94 6 sL)) (sS 1 (sR 1282 0 84 6 sL) (sS 1 (sE (sS 3 (sS 1 sL (sS 1 (sR 1286 0 84 4 sL) (sR 1282 0 84 5 sL))) sL)) (sR 3098 0 84 5 sL)))))) (sS 9 (sS 4 (sS 2 (sS 1 (sR 2064 0 84 6 sL) (sR 3098 0 84 5 sL)) (sS 1 sL (sR 3098 0 84 5 sL))) (sS 2 (sS 1 (sR 3098 0 84 5 sL) (sR 3098 0 84 5 sL)) (sS 1 (sR 2075 8 95 4 sL) (sS 1 (sR 2075 8 94 4 sL) sL)))) (sS 4 (sS 2 (sS 1 (sR 3098 0 84 5 sL) (sR 1286 0 84 5 sL)) (sS 1 (sR 1306 0 84 5 sL) (sR 3098 0 84 5 sL))) (sS 2 (sS 1 (sR 3098 0 84 5 sL) (sR 3098 0 84 5 sL)) (sS 1 sL (sS 1 (sR 3098 0 95 5 sL) (sR 3098 0 84 5 sL)))))))) 8 (rkids (M2 ^^^ maskOf 16 INP2P) 0 110 [63] (((expand 9 c0V).drop 52).take 1)) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0_n58c : (((expand 9 c0V).drop 52).take 1).all (rchk (M2 ^^^ maskOf 16 INP2P) 0 110 9 8 [63]) = true := by decide +kernel

theorem c0_n58 : ANL 9 (((expand 9 c0V).drop 52).take 1) :=
  anl_restrict (by decide +kernel) c0_n58c c0_n59

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0_n60 : ANL 9 (((expand 9 c0V).drop 53).take 1) :=
  snd_use (sE (sS 22 (sS 11 (sS 5 (sS 2 (sS 1 (sR 1095 10 110 5 sL) (sR 1095 10 110 5 sL)) (sS 1 (sR 1095 10 110 5 sL) (sS 1 (sR 1094 0 110 6 sL) (sR 1606 4 110 6 sL)))) (sS 3 (sS 1 (sR 1095 10 110 5 sL) (sS 1 (sE (sS 2 sL (sS 1 sL (sS 1 (sR 1286 0 84 5 sL) (sR 1226 1 95 5 sL))))) (sR 2059 8 94 4 sL))) (sS 1 (sR 1286 0 110 6 sL) (sS 1 (sR 1095 10 110 5 sL) (sR 1095 10 110 5 sL))))) (sS 5 (sS 2 (sS 1 (sR 3082 0 84 6 sL) (sR 1350 0 110 5 sL)) (sS 1 (sR 1095 10 110 5 sL) (sS 1 (sR 1095 10 110 5 sL) (sR 1091 10 110 6 sL)))) (sS 3 (sS 1 (sR 1095 10 110 5 sL) (sS 1 (sR 1286 0 84 5 sL) (sR 1095 10 110 5 sL))) (sS 1 (sR 1095 10 110 5 sL) (sS 1 (sE (sS 16 (sS 8 (sS 4 (sS 2 (sS 1 (sR 75 14 94 4 sL) (sR 75 14 94 4 sL)) (sS 1 (sR 75 14 94 4 sL) (sR 1226 1 95 5 sL))) (sS 2 (sS 1 (sR 11 8 94 4 sL) (sR 1034 0 95 6 sL)) (sS 1 (sR 75 14 94 4 sL) (sR 75 14 94 4 sL)))) (sS 4 (sS 2 (sS 1 sL (sR 1098 0 95 5 sL)) (sS 1 (sR 75 14 94 4 sL) sL)) (sS 2 (sS 1 (sR 75 14 94 4 sL) sL) (sS 1 (sR 11 8 94 4 sL) (sR 75 14 94 4 sL))))) (sS 8 (sS 4 (sS 2 (sS 1 (sR 75 14 94 4 sL) (sR 1091 10 95 5 sL)) (sS 1 (sR 17 5 110 6 sL) sL)) (sS 2 (sS 1 (sR 75 14 94 4 sL) (sR 75 14 94 4 sL)) (sS 1 (sR 715 14 95 3 sL) (sR 15 14 115 4 sL)))) (sS 4 (sS 2 sL (sS 1 (sE (sS 3 (sS 1 sL (sS 1 (sR 1098 0 95 4 sL) sL)) (sS 1 (sR 1091 10 95 4 sL) sL))) (sR 75 14 94 4 sL))) (sS 2 (sS 1 (sR 75 14 94 4 sL) (sR 75 14 94 4 sL)) (sS 1 (sR 75 14 94 4 sL) (sS 1 (sR 75 14 94 4 sL) (sR 75 14 94 4 sL)))))))) (sR 1095 10 110 5 sL)))))) (sS 11 (sS 5 (sS 2 (sS 1 (sE (sS 3 (sS 1 sL (sS 1 (sR 3098 0 95 5 sL) sL)) (sS 2 (sS 1 (sR 1095 10 110 5 sL) (sR 2699 8 95 3 sL)) (sS 1 (sR 715 14 95 3 sL) sL)))) (sE (sS 13 (sS 6 (sS 3 sL (sS 1 sL (sS 1 (sR 1030 0 115 6 sL) (sR 1095 10 110 4 sL)))) (sS 3 (sS 1 (sR 1095 10 110 4 sL) (sS 1 (sR 1095 10 110 4 sL) sL)) (sS 2 (sS 1 (sR 1095 10 110 4 sL) (sR 1095 10 110 4 sL)) (sS 1 (sR 1095 10 110 4 sL) (sR 1095 10 110 4 sL))))) (sS 6 (sS 3 (sS 1 (sR 1095 10 110 4 sL) (sS 1 (sR 1095 10 110 4 sL) sL)) (sS 1 (sR 1095 10 110 4 sL) sL)) (sS 3 (sS 1 (sR 1031 9 110 5 sL) (sS 1 sL (sR 1095 10 110 4 sL))) (sS 2 sL (sS 1 (sR 1095 10 110 4 sL) sL))))))) (sS 1 (sE (sS 3 (sS 1 (sR 1094 0 110 5 sL) (sS 1 sL (sR 3098 0 95 5 sL))) (sS 2 (sS 1 (sR 1095 10 110 4 sL) (sR 1031 9 110 5 sL)) (sS 1 (sR 2699 8 95 3 sL) (sR 75 14 94 4 sL))))) (sS 1 sL (sR 2059 8 94 4 sL)))) (sS 3 (sS 1 (sR 1031 9 110 6 sL) (sS 1 (sR 1351 10 110 4 sL) (sR 1095 10 110 5 sL))) (sS 1 (sR 1031 14 110 6 sL) (sS 1 (sE (sS 2 (sS 1 sL (sR 1286 0 84 5 sL)) (sS 1 sL (sS 1 (sR 2059 8 94 4 sL) sL)))) (sR 1095 10 110 5 sL))))) (sS 6 (sS 3 (sS 1 (sR 1095 10 110 5 sL) (sS 1 (sR 715 14 95 4 sL) (sR 1103 14 115 4 sL))) (sS 1 (sR 1287 9 110 5 sL) (sS 1 (sE (sS 3 (sS 1 sL (sS 1 sL (sR 1031 9 110 5 sL))) (sS 1 sL (sS 1 sL (sR 2699 8 95 3 sL))))) (sR 1095 10 110 5 sL)))) (sS 3 (sS 1 (sR 1095 10 110 5 sL) (sS 1 (sR 1095 10 110 5 sL) (sR 1095 10 110 5 sL))) (sS 1 (sR 1095 10 110 5 sL) (sS 1 (sR 1095 10 110 5 sL) (sR 1095 10 110 5 sL)))))))) 9 (((expand 9 c0V).drop 53).take 1) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0_n61 : ANL 9 (((expand 9 c0V).drop 54).take 2) :=
  snd_use (sS 1 (sE (sS 5 (sS 2 (sS 1 (sR 1350 0 110 5 sL) (sE (sS 2 (sS 1 sL (sR 3098 0 84 4 sL)) (sS 1 (sR 2075 8 94 4 sL) sL)))) (sS 1 (sR 3098 0 95 5 sL) (sS 1 (sR 3098 0 95 5 sL) (sR 1095 10 110 5 sL)))) (sS 2 (sS 1 (sR 1095 10 110 5 sL) (sE (sS 6 (sS 3 (sS 1 (sR 1098 0 95 5 sL) (sS 1 (sR 1298 0 110 5 sL) (sR 1098 0 95 5 sL))) (sS 1 (sR 75 14 94 4 sL) (sS 1 (sR 75 14 94 4 sL) (sE (sS 2 (sS 1 (sR 1098 0 95 4 sL) sL) (sS 1 (sR 1091 10 95 4 sL) sL)))))) (sS 3 (sS 1 sL (sS 1 (sE (sS 3 (sS 1 sL (sS 1 (sR 1298 0 84 4 sL) (sR 1298 0 84 4 sL))) (sS 1 (sR 1091 10 95 4 sL) (sS 1 sL (sR 1091 10 95 4 sL))))) (sR 27 8 94 4 sL))) (sS 2 (sS 1 sL (sR 1298 0 84 5 sL)) (sS 1 (sR 1302 0 84 4 sL) (sR 1298 0 84 5 sL))))))) (sS 1 sL (sS 1 (sR 2075 8 94 4 sL) (sR 2075 8 94 4 sL)))))) (sR 3098 0 84 5 sL)) 9 (((expand 9 c0V).drop 54).take 2) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0_n62 : ANL 9 (((expand 9 c0V).drop 56).take 3) :=
  snd_use (sS 1 (sR 16 0 110 8 (sE (sS 17 (sS 8 (sS 4 (sS 2 (sS 1 (sR 3354 0 84 4 sL) (sR 3354 0 84 4 sL)) (sS 1 (sR 294 0 84 4 sL) (sR 294 0 110 4 sL))) (sS 2 (sS 1 (sE (sS 11 (sS 7 sL (sS 2 (sS 1 (sR 3078 0 84 4 sL) sL) sL)) sL)) sL) (sS 1 sL (sR 3098 0 95 5 sL)))) (sS 4 (sS 2 (sS 1 sL (sR 3346 0 84 5 sL)) (sS 1 (sR 3098 0 84 5 sL) (sR 3098 0 84 5 sL))) (sS 2 (sS 1 (sR 1286 0 84 4 sL) (sR 1282 0 94 6 sL)) (sS 1 (sR 1282 0 84 6 sL) (sS 1 (sE (sS 3 (sS 1 sL (sS 1 (sR 1286 0 84 4 sL) (sR 1282 0 84 5 sL))) sL)) (sR 3098 0 84 5 sL)))))) (sS 9 (sS 4 (sS 2 (sS 1 (sR 2064 0 84 6 sL) (sR 3098 0 84 5 sL)) (sS 1 sL (sR 3098 0 84 5 sL))) (sS 2 (sS 1 (sR 3098 0 84 5 sL) (sR 3098 0 84 5 sL)) (sS 1 (sR 2075 8 95 4 sL) (sS 1 (sR 2075 8 94 4 sL) sL)))) (sS 4 (sS 2 (sS 1 (sR 3098 0 84 5 sL) (sR 1286 0 84 5 sL)) (sS 1 (sR 1306 0 84 5 sL) (sR 3098 0 84 5 sL))) (sS 2 (sS 1 (sR 3098 0 84 5 sL) (sR 3098 0 84 5 sL)) (sS 1 sL (sS 1 (sR 3098 0 95 5 sL) (sR 3098 0 84 5 sL))))))))) (sS 1 (sR 1298 0 94 6 sL) (sR 3098 0 84 5 sL))) 9 (((expand 9 c0V).drop 56).take 3) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0_n63 : ANL 9 (((expand 9 c0V).drop 59).take 4) :=
  snd_use (sS 2 (sS 1 (sR 3098 0 84 5 sL) (sR 1031 14 110 7 (sE (sS 10 (sS 5 (sS 2 sL (sS 1 sL (sS 1 sL (sR 64 0 94 5 sL)))) (sS 2 sL (sS 1 sL (sS 1 (sR 2112 0 94 5 sL) (sR 1047 9 110 4 sL))))) (sS 5 (sS 2 (sS 1 sL (sR 1039 14 132 5 sL)) sL) sL))))) (sS 1 (sR 3098 0 95 6 sL) (sE (sS 5 (sS 2 (sS 1 (sE (sS 3 (sS 1 (sR 2075 8 94 4 sL) sL) sL)) (sR 3098 0 95 5 sL)) (sS 1 (sR 1286 0 84 6 sL) (sS 1 sL (sR 715 14 95 4 sL)))) (sS 2 (sS 1 (sR 1095 10 110 5 sL) (sE (sS 2 sL (sS 1 (sR 1226 1 95 5 sL) sL)))) (sS 1 (sE (sS 2 (sS 1 sL (sR 1286 0 84 5 sL)) (sS 1 sL (sS 1 (sR 2059 8 94 4 sL) sL)))) (sS 1 (sR 1287 9 110 5 sL) (sR 715 14 95 4 sL)))))))) 9 (((expand 9 c0V).drop 59).take 4) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0_n64 : ANL 9 (((expand 9 c0V).drop 63).take 3) :=
  snd_use (sS 1 (sR 1283 8 114 7 sL) (sS 1 (sR 1802 0 131 7 sL) (sE (sS 4 (sS 2 (sS 1 (sE (sS 2 (sS 1 (sR 2075 8 94 4 sL) sL) sL)) (sR 3098 0 95 5 sL)) (sS 1 (sE (sS 3 sL (sS 1 sL (sS 1 (sR 2075 8 94 4 sL) (sR 667 8 95 3 sL))))) (sE (sS 2 (sS 1 sL (sR 1095 10 110 4 sL)) (sS 1 sL (sR 1031 9 110 5 sL)))))) (sS 2 (sS 1 (sR 1095 10 110 5 sL) (sE (sS 3 (sS 1 sL (sS 1 sL (sR 1031 9 110 5 sL))) (sS 1 sL (sS 1 sL (sR 2699 8 95 3 sL)))))) (sS 1 (sR 2075 8 94 4 sL) (sS 1 (sR 1103 14 115 4 sL) (sR 1103 14 115 4 sL)))))))) 9 (((expand 9 c0V).drop 63).take 3) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0_n65 : ANL 9 (((expand 9 c0V).drop 66).take 3) :=
  snd_use (sS 1 (sR 1095 10 115 6 sL) (sS 1 (sR 1050 8 84 7 (sE (sS 10 (sS 5 (sS 2 sL (sS 1 (sR 2112 0 95 5 sL) sL)) (sS 2 (sS 1 (sR 1054 0 84 4 sL) sL) sL)) (sS 5 (sS 2 (sS 1 (sR 2112 0 94 5 sL) (sR 1051 8 132 5 sL)) sL) sL)))) (sE (sS 5 (sS 2 (sS 1 (sE (sS 2 sL (sS 1 sL (sS 1 (sR 3098 0 84 4 sL) sL)))) sL) (sS 1 (sR 2699 8 95 4 sL) (sS 1 (sE (sS 2 sL (sS 1 (sR 1298 0 84 5 sL) (sS 1 sL (sR 75 14 94 4 sL))))) (sR 1095 10 110 5 sL)))) (sS 2 (sS 1 (sR 1298 0 114 6 sL) (sE (sS 2 sL (sS 1 sL (sS 1 sL (sR 2049 5 89 5 sL)))))) (sS 1 (sR 3098 0 84 5 sL) (sS 1 (sR 1306 0 84 5 sL) (sR 667 8 95 4 sL)))))))) 9 (((expand 9 c0V).drop 66).take 3) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0_n66 : ANL 9 (((expand 9 c0V).drop 69).take 4) :=
  snd_use (sS 2 (sS 1 (sR 3098 8 95 6 sL) (sR 1095 10 110 5 sL)) (sS 1 (sR 1025 8 115 8 (sE (sS 13 (sS 6 sL (sS 3 (sS 1 sL (sS 1 (sR 1031 9 110 6 sL) sL)) (sS 2 (sS 1 (sR 1095 10 110 5 sL) sL) (sS 1 (sR 3729 6 89 4 sL) (sR 2714 1 84 4 sL))))) (sS 7 (sS 3 (sS 1 (sR 1287 9 110 5 sL) sL) (sS 2 (sS 1 (sR 79 14 115 4 sL) (sR 79 14 115 4 sL)) (sS 1 (sR 1095 10 110 5 sL) sL))) (sS 3 sL (sS 2 sL (sS 1 (sR 1095 10 110 5 sL) (sR 1095 10 110 5 sL)))))))) (sR 1095 10 110 5 sL))) 9 (((expand 9 c0V).drop 69).take 4) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0_n67 : ANL 9 (((expand 9 c0V).drop 73).take 4) :=
  snd_use (sS 2 (sS 1 (sR 1095 10 115 6 sL) (sR 3098 0 84 5 sL)) (sS 1 (sR 1546 14 95 8 (sE (sS 13 (sS 6 sL (sS 3 sL (sS 2 (sS 1 sL (sR 3610 0 84 5 sL)) (sS 1 (sR 2203 8 95 3 sL) (sR 2203 8 95 3 sL))))) (sS 7 (sS 3 (sS 1 sL (sS 1 (sR 1818 0 84 5 sL) sL)) (sS 2 (sS 1 sL (sR 197 6 97 4 sL)) (sS 1 (sR 197 6 97 4 sL) sL))) (sS 3 sL (sS 2 (sS 1 (sR 3610 0 95 5 sL) sL) (sS 1 sL (sR 3610 0 84 5 sL)))))))) (sR 3098 0 84 5 sL))) 9 (((expand 9 c0V).drop 73).take 4) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0_n68 : ANL 9 (((expand 9 c0V).drop 77).take 4) :=
  snd_use (sS 2 (sS 1 (sR 1034 4 84 8 (sE (sS 13 (sS 6 (sS 3 (sS 1 (sR 3354 0 84 4 sL) (sS 1 (sR 3354 0 94 4 sL) (sR 3082 0 94 6 sL))) (sS 1 (sR 3098 0 95 5 sL) (sS 1 (sE (sS 7 (sS 3 (sS 1 sL (sS 1 sL (sR 3130 0 84 3 sL))) sL) sL)) sL))) (sS 3 (sS 1 sL (sS 1 (sR 1035 8 94 6 sL) sL)) (sS 2 (sS 1 (sR 1099 14 114 5 sL) (sR 3098 0 95 5 sL)) (sS 1 (sE (sS 1 sL (sS 1 sL (sR 3130 0 84 3 sL)))) (sR 1035 8 95 6 sL))))) (sS 7 (sS 3 (sS 1 sL (sS 1 (sR 3098 0 95 5 sL) (sR 3098 0 95 5 sL))) (sS 2 (sS 1 (sR 2065 5 95 5 sL) sL) (sS 1 sL (sR 1103 14 115 4 sL)))) (sS 3 sL (sS 2 (sS 1 (sR 3098 0 95 5 sL) sL) (sS 1 sL (sR 3098 0 84 5 sL)))))))) (sR 1095 10 110 5 sL)) (sS 1 (sR 1095 10 110 6 sL) (sR 1286 0 84 6 sL))) 9 (((expand 9 c0V).drop 77).take 4) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0_n69 : ANL 9 ((expand 9 c0V).drop 81) :=
  snd_use (sS 1 (sR 1025 8 110 8 (sE (sS 13 (sS 6 (sS 3 (sS 1 (sR 1095 10 110 5 sL) (sS 1 (sR 1091 10 110 6 sL) (sR 1095 10 110 5 sL))) (sS 1 (sR 3083 8 140 5 sL) (sS 1 (sR 1095 10 110 5 sL) (sR 1095 10 110 5 sL)))) (sS 3 (sS 1 sL (sS 1 sL (sR 1351 10 110 4 sL))) (sS 2 (sS 1 (sR 1351 10 110 4 sL) (sR 1035 8 94 6 sL)) (sS 1 (sE (sS 7 (sS 3 sL (sS 1 sL (sS 2 sL (sR 1127 10 110 3 sL)))) sL)) sL)))) (sS 7 (sS 3 (sS 1 sL (sS 1 sL (sR 1610 0 95 6 sL))) (sS 2 (sS 1 sL (sR 1095 10 110 5 sL)) (sS 1 (sE (sS 1 sL (sS 1 sL (sR 1127 10 110 3 sL)))) sL))) (sS 3 (sS 1 (sR 3099 8 95 4 sL) (sS 1 (sR 1095 10 110 5 sL) sL)) (sS 2 sL (sS 1 sL (sR 1095 10 110 5 sL)))))))) (sR 3098 0 84 5 sL)) 9 ((expand 9 c0V).drop 81) (by decide +kernel)

theorem c0_n1 : ANL 9 (expand 9 c0V) := by
  apply anl_first (expand 9 c0V) 1 c0_n2
  apply anl_next (expand 9 c0V) 1 2 c0_n3
  apply anl_next (expand 9 c0V) 3 1 c0_n4
  apply anl_next (expand 9 c0V) 4 2 c0_n5
  apply anl_next (expand 9 c0V) 6 1 c0_n6
  apply anl_next (expand 9 c0V) 7 1 c0_n7
  apply anl_next (expand 9 c0V) 8 3 c0_n8
  apply anl_next (expand 9 c0V) 11 2 c0_n9
  apply anl_next (expand 9 c0V) 13 1 c0_n10
  apply anl_next (expand 9 c0V) 14 1 c0_n16
  apply anl_next (expand 9 c0V) 15 3 c0_n17
  apply anl_next (expand 9 c0V) 18 2 c0_n18
  apply anl_next (expand 9 c0V) 20 1 c0_n19
  apply anl_next (expand 9 c0V) 21 1 c0_n20
  apply anl_next (expand 9 c0V) 22 2 c0_n21
  apply anl_next (expand 9 c0V) 24 2 c0_n22
  apply anl_next (expand 9 c0V) 26 3 c0_n23
  apply anl_next (expand 9 c0V) 29 3 c0_n24
  apply anl_next (expand 9 c0V) 32 1 c0_n25
  apply anl_next (expand 9 c0V) 33 1 c0_n34
  apply anl_next (expand 9 c0V) 34 1 c0_n36
  apply anl_next (expand 9 c0V) 35 2 c0_n37
  apply anl_next (expand 9 c0V) 37 3 c0_n38
  apply anl_next (expand 9 c0V) 40 3 c0_n39
  apply anl_next (expand 9 c0V) 43 1 c0_n40
  apply anl_next (expand 9 c0V) 44 1 c0_n46
  apply anl_next (expand 9 c0V) 45 3 c0_n47
  apply anl_next (expand 9 c0V) 48 3 c0_n48
  apply anl_next (expand 9 c0V) 51 1 c0_n49
  apply anl_next (expand 9 c0V) 52 1 c0_n58
  apply anl_next (expand 9 c0V) 53 1 c0_n60
  apply anl_next (expand 9 c0V) 54 2 c0_n61
  apply anl_next (expand 9 c0V) 56 3 c0_n62
  apply anl_next (expand 9 c0V) 59 4 c0_n63
  apply anl_next (expand 9 c0V) 63 3 c0_n64
  apply anl_next (expand 9 c0V) 66 3 c0_n65
  apply anl_next (expand 9 c0V) 69 4 c0_n66
  apply anl_next (expand 9 c0V) 73 4 c0_n67
  apply anl_next (expand 9 c0V) 77 4 c0_n68
  exact c0_n69

set_option maxRecDepth 100000 in
theorem c0_n0g : c0V.all (fun ws => !(ws == [M60])) = true := by decide +kernel

theorem c0_n0 : ANL 10 c0V :=
  anl_expand (k := 8) c0_n0g c0_n1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0_chk : [c0R].all (rchk (M2 ^^^ maskOf 1026 INP2P) 9 95 12 10 [127]) = true := by decide +kernel

theorem c0_nl : ANL 12 [c0R] :=
  anl_restrict (by decide +kernel) c0_chk c0_n0

def c1R : List ℕ := [bigNat_4,bigNat_5,bigNat_6,bigNat_8,bigNat_9,bigNat_10,bigNat_12,bigNat_14,bigNat_15]
def c1V : List (List ℕ) :=
  rkids (M2 ^^^ maskOf 1314 INP2P) 9 114 [31] [c1R]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c1_n0 : ANL 8 c1V :=
  snd_use (sE (sS 20 (sS 10 (sS 5 (sS 2 (sS 1 (sR 3378 0 84 5 sL) (sR 48 0 110 6 sL)) (sS 1 (sE (sS 3 sL (sS 2 (sS 1 sL (sR 1319 9 110 3 sL)) sL))) (sS 1 (sR 1318 9 84 6 (sR 1890 10 110 6 sL)) (sR 48 4 84 6 sL)))) (sS 2 (sS 1 (sE (sS 3 (sS 1 (sR 3378 0 84 4 sL) sL) sL)) (sR 1382 0 110 4 sL)) (sS 1 (sR 1347 10 94 4 sL) (sS 1 (sR 1347 10 94 4 sL) (sR 1318 0 84 6 sL))))) (sS 5 (sS 2 (sS 1 sL (sR 1351 10 110 5 sL)) (sS 1 (sR 33 5 140 6 sL) (sS 1 (sR 54 0 84 4 sL) (sR 1382 0 110 4 sL)))) (sS 2 (sS 1 (sR 33 5 110 6 sL) (sR 1382 0 110 4 sL)) (sS 1 (sR 1382 0 110 4 sL) (sS 1 (sE (sS 12 (sS 6 (sS 3 (sS 1 sL (sS 1 (sR 48 0 84 5 sL) sL)) (sS 1 (sR 1347 10 94 3 sL) (sS 1 (sR 1347 10 94 3 sL) (sR 1347 10 94 3 sL)))) (sS 3 (sS 1 (sR 48 0 84 5 sL) sL) (sS 1 (sR 48 0 84 5 sL) sL))) (sS 6 (sS 3 (sS 1 sL (sS 1 (sR 1347 10 94 3 sL) (sR 33 5 116 5 sL))) (sS 1 sL (sS 1 sL (sR 1347 10 94 3 sL)))) (sS 3 (sS 1 sL (sS 1 (sR 16 0 84 4 sL) sL)) sL)))) (sR 1318 0 84 6 sL)))))) (sS 10 (sS 5 (sS 2 (sS 1 (sE (sS 5 (sS 2 sL (sS 1 (sR 1347 10 94 3 sL) sL)) sL)) sL) (sS 1 (sR 1382 0 110 4 sL) (sS 1 (sR 48 4 84 6 sL) sL))) (sS 2 (sS 1 (sR 54 0 84 4 sL) (sR 3378 0 84 4 sL)) (sS 1 (sR 1319 9 116 5 sL) (sS 1 (sR 48 0 84 6 sL) (sE (sS 2 (sS 1 (sR 1382 0 110 4 sL) sL) sL)))))) (sS 5 (sS 2 (sS 1 (sR 1318 0 84 6 sL) (sR 1347 10 94 4 sL)) (sS 1 (sR 1318 0 84 6 sL) (sS 1 (sR 1382 0 110 4 sL) (sR 1318 0 84 6 sL)))) (sS 2 (sS 1 (sR 54 0 84 4 sL) (sR 1318 0 84 6 (sE (sS 2 sL (sS 1 sL (sS 1 (sR 1319 9 110 3 sL) sL)))))) (sS 1 (sR 1382 0 110 4 sL) (sS 1 (sR 1318 4 84 6 sL) (sR 3378 0 84 4 sL)))))))) 8 c1V (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c1_chk : [c1R].all (rchk (M2 ^^^ maskOf 1314 INP2P) 9 114 12 8 [31]) = true := by decide +kernel

theorem c1_nl : ANL 12 [c1R] :=
  anl_restrict (by decide +kernel) c1_chk c1_n0

def c2R : List ℕ := [bigNat_4,bigNat_6,bigNat_7,bigNat_8,bigNat_9,bigNat_10,bigNat_12,bigNat_14,bigNat_15]
def c2V : List (List ℕ) :=
  rkids (M2 ^^^ maskOf 304 INP2P) 8 114 [63] [c2R]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c2_n2 : ANL 8 ((expand 8 c2V).take 7) :=
  snd_use (sS 3 (sS 1 (sR 3384 0 89 5 sL) (sS 1 (sR 1032 0 84 6 sL) (sE (sS 6 (sS 3 (sS 1 (sR 1334 0 84 4 sL) (sS 1 (sR 373 5 97 3 sL) (sR 2360 0 84 5 sL))) (sS 1 (sR 1032 0 84 5 sL) (sS 1 (sR 2353 5 89 5 sL) (sR 1334 0 84 4 sL)))) (sS 3 (sS 1 (sR 373 5 97 3 sL) (sS 1 (sR 373 5 97 3 sL) sL)) (sS 1 (sR 2360 0 89 5 sL) (sS 1 sL (sR 1064 0 89 5 sL)))))))) (sS 2 (sS 1 (sR 3376 5 84 6 sL) (sR 1332 10 89 6 sL)) (sS 1 (sR 1033 5 89 4 sL) (sR 3377 5 89 4 sL)))) 8 ((expand 8 c2V).take 7) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c2_n3 : ANL 8 (((expand 8 c2V).drop 7).take 6) :=
  snd_use (sS 3 (sS 1 (sR 308 4 97 7 (sE (sS 18 (sS 9 sL (sS 4 (sS 2 sL (sS 1 sL (sR 1084 0 84 3 sL))) (sS 2 sL (sS 1 (sR 2316 0 84 3 sL) sL)))) (sS 9 (sS 4 (sS 2 (sS 1 (sR 1084 0 84 3 sL) sL) (sS 1 sL (sR 1084 0 84 3 sL))) (sS 2 (sS 1 sL (sR 2316 0 84 3 sL)) sL)) (sS 5 (sS 2 (sS 1 sL (sR 337 5 94 3 sL)) (sS 1 sL (sS 1 (sR 337 5 94 3 sL) sL))) (sS 2 (sS 1 (sR 1084 0 84 3 sL) sL) (sS 1 sL (sS 1 sL (sR 2316 0 84 3 sL))))))))) (sS 1 (sE (sS 6 (sS 3 (sS 1 (sR 4 0 84 7 sL) (sS 1 (sR 373 5 97 3 sL) (sR 2360 0 84 5 sL))) (sS 1 (sR 1032 0 84 5 sL) (sS 1 (sR 373 5 97 3 sL) (sR 373 5 97 3 sL)))) (sS 3 (sS 1 (sR 2360 0 84 5 sL) (sS 1 (sR 1032 0 84 5 sL) (sR 2417 5 94 3 sL))) (sS 2 (sS 1 (sE (sS 3 sL (sS 2 sL (sS 1 (sR 337 5 94 3 sL) sL)))) (sR 373 5 97 3 sL)) (sS 1 (sE (sS 3 sL (sS 1 sL (sS 2 sL (sR 337 5 94 3 sL))))) (sR 373 5 97 3 sL)))))) (sR 3377 5 89 4 sL))) (sS 1 (sR 2360 0 84 6 sL) (sS 1 (sR 3377 5 89 4 sL) (sR 3377 5 89 4 sL)))) 8 (((expand 8 c2V).drop 7).take 6) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c2_n4 : ANL 8 (((expand 8 c2V).drop 13).take 5) :=
  snd_use (sS 2 (sS 1 (sR 1064 0 84 6 sL) (sR 3377 5 89 4 sL)) (sS 1 (sR 2352 0 84 7 (sE (sS 12 (sS 6 (sS 3 (sS 1 sL (sS 1 (sR 2417 5 94 3 sL) (sR 1 5 89 5 sL))) (sS 1 (sR 2353 5 89 5 sL) sL)) sL) (sS 6 (sS 3 (sS 1 sL (sS 1 (sR 2353 5 97 5 sL) sL)) (sS 1 (sR 2417 5 94 3 sL) sL)) (sS 3 (sS 1 (sR 2353 5 89 5 sL) sL) (sS 2 (sS 1 (sR 2417 5 94 3 sL) (sR 2353 5 89 5 sL)) sL)))))) (sS 1 (sR 1057 5 89 6 sL) (sE (sS 7 (sS 3 (sS 1 (sR 1340 0 84 3 sL) (sS 1 (sR 1334 0 110 4 sL) (sR 1032 0 84 5 sL))) (sS 2 (sS 1 sL (sR 1025 5 89 5 sL)) (sS 1 sL (sR 1361 5 94 3 sL)))) (sS 3 (sS 1 (sR 1064 0 89 5 sL) (sS 1 (sR 373 5 97 3 sL) sL)) (sS 2 (sS 1 (sR 2353 5 89 5 sL) (sE (sS 3 sL (sS 1 sL (sS 1 sL (sR 2109 5 89 3 sL)))))) (sS 1 sL (sE (sS 3 (sS 1 (sR 1340 0 84 3 sL) sL) sL)))))))))) 8 (((expand 8 c2V).drop 13).take 5) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c2_n5 : ANL 8 (((expand 8 c2V).drop 18).take 3) :=
  snd_use (sS 1 (sR 308 0 97 6 sL) (sS 1 (sE (sS 22 (sS 11 (sS 5 (sS 2 (sS 1 (sR 308 0 110 6 sL) (sR 373 5 97 3 sL)) (sS 1 (sR 373 5 97 3 sL) (sS 1 (sR 373 5 97 3 sL) (sR 373 5 97 3 sL)))) (sS 3 (sS 1 (sR 373 5 97 3 sL) (sS 1 (sR 373 5 97 3 sL) sL)) (sS 1 (sR 373 5 97 3 sL) (sS 1 sL (sR 373 5 97 3 sL))))) (sS 5 (sS 2 (sS 1 (sR 2361 5 113 4 sL) (sR 373 5 97 3 sL)) (sS 1 (sR 3081 5 95 4 sL) (sS 1 (sR 308 0 97 6 sL) (sR 373 5 97 3 sL)))) (sS 3 (sS 1 (sR 373 5 97 3 sL) (sS 1 (sR 373 5 97 3 sL) (sR 373 5 97 3 sL))) (sS 1 (sR 2353 5 97 5 sL) (sS 1 (sR 1064 0 89 5 sL) (sR 373 5 97 3 sL)))))) (sS 11 (sS 5 (sS 2 (sS 1 sL (sR 1064 0 89 5 sL)) (sS 1 (sR 373 5 97 3 sL) (sS 1 sL (sR 1064 0 89 5 sL)))) (sS 3 (sS 1 (sR 373 5 97 3 sL) (sS 1 (sR 2360 3 84 5 sL) (sR 1064 0 89 5 sL))) (sS 1 (sR 373 5 97 3 sL) (sS 1 (sE (sS 2 sL (sS 1 (sR 373 5 97 3 sL) sL))) (sR 2360 8 89 5 sL))))) (sS 5 (sS 2 (sS 1 (sR 373 5 97 3 sL) (sR 1064 0 84 5 sL)) (sS 1 (sR 2360 8 89 5 sL) (sS 1 (sR 373 5 97 3 sL) (sR 373 5 97 3 sL)))) (sS 3 (sS 1 sL (sS 1 sL (sR 1064 0 89 5 sL))) (sS 1 sL (sS 1 (sR 373 5 97 3 sL) (sR 373 5 97 3 sL)))))))) (sR 3377 5 89 4 sL))) 8 (((expand 8 c2V).drop 18).take 3) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c2_n6 : ANL 8 (((expand 8 c2V).drop 21).take 3) :=
  snd_use (sS 1 (sE (sS 20 (sS 10 (sS 5 (sS 2 (sS 1 (sR 2352 5 84 6 sL) sL) (sS 1 (sR 2109 5 89 3 sL) (sS 1 (sR 2109 5 89 3 sL) (sE (sS 11 (sS 5 sL (sS 3 sL (sS 1 (sR 1340 0 84 3 sL) sL))) (sS 5 sL (sS 3 sL (sS 1 sL (sS 1 sL (sR 1340 0 84 3 sL)))))))))) (sS 2 (sS 1 (sE (sS 3 sL (sS 2 sL (sS 1 (sR 337 5 94 3 sL) sL)))) (sR 2109 5 89 3 sL)) (sS 1 (sR 40 0 84 6 sL) (sS 1 (sR 2109 5 89 3 sL) (sR 2109 5 89 3 sL))))) (sS 5 (sS 2 (sS 1 (sR 2108 0 89 5 sL) sL) (sS 1 (sR 2109 5 89 3 sL) (sS 1 (sR 17 5 110 6 sL) sL))) (sS 2 (sS 1 (sR 2109 5 89 3 sL) (sR 17 5 89 6 sL)) (sS 1 (sR 2109 5 89 3 sL) (sS 1 (sR 2109 5 89 3 sL) (sR 53 5 89 6 sL)))))) (sS 10 (sS 5 (sS 2 (sS 1 sL (sR 40 0 84 6 sL)) (sS 1 (sR 2057 5 95 5 sL) (sS 1 sL (sR 308 0 97 6 sL)))) (sS 2 (sS 1 sL (sR 2109 5 89 3 sL)) (sS 1 (sR 37 5 110 6 sL) (sS 1 (sR 53 6 89 6 sL) sL)))) (sS 5 (sS 2 (sS 1 (sR 53 6 89 6 sL) (sR 2109 5 89 3 sL)) (sS 1 (sE (sS 8 sL (sS 2 sL (sS 1 sL (sS 1 (sR 2109 5 89 3 sL) sL))))) (sS 1 (sR 2109 5 89 3 sL) (sR 1 5 89 6 sL)))) (sS 2 (sS 1 sL (sR 60 1 84 6 sL)) (sS 1 (sR 2109 5 89 3 sL) (sS 1 (sR 53 6 89 6 sL) (sE (sS 3 (sS 1 (sR 1340 0 84 3 sL) sL) sL))))))))) (sS 1 (sR 308 13 97 7 (sE (sS 20 (sS 10 (sS 5 (sS 2 sL (sS 1 sL (sS 1 (sR 65 5 94 3 sL) sL))) (sS 2 (sS 1 (sR 65 5 94 3 sL) sL) (sS 1 sL (sS 1 sL (sR 65 5 94 3 sL))))) (sS 5 sL (sS 2 (sS 1 (sR 1340 0 84 3 sL) sL) (sS 1 (sR 2316 0 84 3 sL) (sS 1 (sR 1333 5 89 3 sL) sL))))) (sS 10 sL (sS 5 (sS 2 (sS 1 sL (sR 65 5 94 3 sL)) (sS 1 sL (sS 1 (sR 1340 0 84 3 sL) sL))) (sS 2 (sS 1 (sR 65 5 94 3 sL) sL) (sS 1 (sR 2316 0 84 3 sL) sL))))))) (sE (sS 15 (sS 7 (sS 3 (sS 1 (sR 3377 5 89 4 sL) (sS 1 (sR 1033 5 89 4 sL) sL)) (sS 2 (sS 1 (sR 2109 5 89 3 sL) (sR 3377 5 89 4 sL)) (sS 1 (sR 3377 5 89 4 sL) (sR 3384 0 84 4 sL)))) (sS 4 (sS 2 (sS 1 (sR 3377 8 89 4 sL) (sR 2109 5 89 3 sL)) (sS 1 (sR 1033 5 89 4 sL) sL)) (sS 2 (sS 1 (sR 3377 8 89 4 sL) sL) (sS 1 (sR 2361 5 89 4 sL) (sR 1032 0 84 5 sL))))) (sS 7 (sS 3 (sS 1 sL (sS 1 (sR 1333 5 89 3 sL) (sR 1064 0 89 5 sL))) (sS 2 (sS 1 (sR 33 5 89 6 sL) (sR 3377 5 89 4 sL)) (sS 1 (sR 3377 5 89 4 sL) (sR 53 13 89 6 sL)))) (sS 4 (sS 2 sL (sS 1 (sR 3377 5 89 4 sL) (sR 3377 8 89 4 sL))) (sS 2 (sS 1 (sR 1033 5 89 4 sL) sL) sL))))))) 8 (((expand 8 c2V).drop 21).take 3) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c2_n7 : ANL 8 (((expand 8 c2V).drop 24).take 4) :=
  snd_use (sS 2 (sS 1 (sE (sS 5 (sS 2 (sS 1 (sR 1340 0 84 3 sL) sL) (sS 1 (sR 1333 5 89 3 sL) (sS 1 (sR 1064 0 89 5 sL) (sR 373 5 97 3 sL)))) (sS 2 (sS 1 (sR 1064 0 89 5 sL) sL) (sS 1 (sR 2109 5 89 3 sL) sL)))) (sR 3377 5 89 4 sL)) (sS 1 (sE (sS 20 (sS 10 (sS 5 (sS 2 (sS 1 (sR 1040 5 84 6 sL) (sR 1076 0 89 6 sL)) (sS 1 (sR 1033 5 89 3 sL) (sS 1 (sR 1033 5 89 3 sL) (sE (sS 11 (sS 5 sL (sS 3 sL (sS 1 (sR 2364 0 84 3 sL) sL))) (sS 5 (sS 2 (sS 1 sL (sR 2364 0 84 3 sL)) sL) (sS 3 sL (sS 1 sL (sS 1 sL (sR 2364 0 84 3 sL)))))))))) (sS 2 (sS 1 (sE (sS 3 sL (sS 1 sL (sS 2 sL (sR 337 5 94 3 sL))))) (sR 1033 5 89 3 sL)) (sS 1 (sR 33 5 89 6 sL) (sS 1 (sR 1033 5 89 3 sL) (sR 1033 5 89 3 sL))))) (sS 5 (sS 2 (sS 1 (sR 1064 0 89 5 sL) sL) (sS 1 (sR 1033 5 89 3 sL) (sS 1 (sR 1025 5 89 5 sL) sL))) (sS 2 (sS 1 (sR 1033 5 89 3 sL) (sR 33 5 89 6 sL)) (sS 1 (sR 1033 5 89 3 sL) (sS 1 (sR 1033 5 89 3 sL) (sE (sS 10 (sS 5 (sS 2 (sS 1 sL (sR 337 5 94 3 sL)) sL) (sS 2 sL (sS 1 sL (sS 1 sL (sR 33 5 97 5 sL))))) (sS 5 (sS 2 (sS 1 sL (sR 337 5 94 3 sL)) sL) (sS 3 (sS 1 sL (sS 1 sL (sR 337 5 94 3 sL))) sL))))))))) (sS 10 (sS 5 (sS 2 (sS 1 (sE (sS 3 (sS 1 (sR 2364 0 84 3 sL) sL) sL)) (sR 40 4 84 6 sL)) (sS 1 (sR 41 5 113 5 sL) (sS 1 sL (sR 308 0 97 6 sL)))) (sS 2 (sS 1 (sR 17 6 97 6 sL) (sR 1033 5 89 3 sL)) (sS 1 (sR 53 13 89 6 sL) (sS 1 (sR 33 5 110 6 sL) sL)))) (sS 5 (sS 2 (sS 1 (sR 33 5 89 6 sL) (sR 1033 5 89 3 sL)) (sS 1 (sE (sS 7 sL (sS 3 (sS 1 sL (sS 1 (sR 1033 5 89 3 sL) sL)) sL))) (sS 1 (sR 1033 5 89 3 sL) (sR 17 6 97 6 sL)))) (sS 2 (sS 1 (sE (sS 5 sL (sS 1 (sR 337 5 94 3 sL) sL))) (sR 44 0 84 6 sL)) (sS 1 (sR 1033 5 89 3 sL) (sS 1 (sR 44 0 84 6 sL) (sE (sS 4 (sS 2 (sS 1 (sR 2364 0 84 3 sL) sL) sL) sL))))))))) (sR 308 13 97 7 (sE (sS 20 (sS 10 (sS 5 (sS 2 sL (sS 1 sL (sS 1 (sR 65 5 94 3 sL) sL))) (sS 2 (sS 1 (sR 65 5 94 3 sL) (sR 65 5 94 3 sL)) sL)) (sS 5 sL (sS 2 (sS 1 (sR 1333 5 89 3 sL) sL) (sS 1 sL (sS 1 (sR 1340 0 84 3 sL) sL))))) (sS 10 (sS 5 (sS 2 (sS 1 (sR 2316 0 84 3 sL) sL) sL) sL) (sS 5 (sS 2 (sS 1 sL (sR 65 5 94 3 sL)) (sS 1 sL (sS 1 (sR 1340 0 84 3 sL) sL))) (sS 2 (sS 1 (sR 65 5 94 3 sL) sL) (sS 1 sL (sS 1 sL (sR 2316 0 84 3 sL))))))))))) 8 (((expand 8 c2V).drop 24).take 4) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c2_n8 : ANL 8 (((expand 8 c2V).drop 28).take 6) :=
  snd_use (sS 3 (sS 1 (sE (sS 16 (sS 8 (sS 4 (sS 2 (sS 1 (sR 3377 5 89 4 sL) (sR 2361 8 89 4 sL)) (sS 1 (sE (sS 3 (sS 1 sL (sS 1 (sR 2364 0 84 3 sL) sL)) (sS 2 (sS 1 (sR 2417 5 94 3 sL) sL) sL))) (sR 3377 5 89 4 sL))) (sS 2 (sS 1 (sR 1033 5 89 3 sL) (sR 3377 5 89 4 sL)) (sS 1 (sR 3384 0 84 4 sL) (sR 3377 8 89 4 sL)))) (sS 4 (sS 2 (sS 1 (sR 2361 8 89 4 sL) (sR 1033 5 89 3 sL)) (sS 1 (sR 33 5 113 6 sL) (sR 2361 8 89 4 sL))) (sS 2 (sS 1 (sR 3377 5 89 4 sL) (sR 3377 8 89 4 sL)) (sS 1 (sR 2353 5 89 5 sL) (sR 2360 0 84 5 sL))))) (sS 8 (sS 4 (sS 2 (sS 1 (sR 2361 5 89 4 sL) (sE (sS 3 (sS 1 sL (sS 1 sL (sR 2417 5 94 3 sL))) sL))) (sS 1 (sR 1033 5 89 4 sL) (sR 2364 0 84 3 sL))) (sS 2 (sS 1 (sR 2360 8 89 5 sL) (sR 17 5 89 6 sL)) (sS 1 (sR 3377 5 89 4 sL) (sR 3377 5 89 4 sL)))) (sS 4 (sS 2 (sS 1 (sR 37 5 110 6 sL) sL) (sS 1 sL (sR 3377 5 89 4 sL))) (sS 2 (sS 1 (sR 3377 8 89 4 sL) (sR 2361 5 94 4 sL)) (sS 1 sL (sS 1 (sR 3377 5 89 4 sL) (sR 3377 5 89 4 sL)))))))) (sS 1 (sE (sS 6 (sS 3 (sS 1 (sR 2364 0 84 3 sL) (sS 1 (sE (sS 2 sL (sS 1 (sR 373 5 97 3 sL) sL))) (sR 2353 5 89 5 sL))) (sS 1 (sR 2353 5 89 5 sL) (sS 1 (sE (sS 2 (sS 1 (sR 2364 0 84 3 sL) sL) sL)) (sR 2364 0 84 3 sL)))) (sS 3 (sS 1 (sR 2360 8 89 5 sL) (sS 1 (sR 373 5 97 3 sL) (sR 2360 8 89 5 sL))) (sS 2 sL (sS 1 sL (sR 1085 5 89 3 sL)))))) (sR 1033 5 89 4 sL))) (sS 1 (sR 1025 5 110 6 sL) (sS 1 (sE (sS 8 (sS 4 (sS 2 (sS 1 (sR 1024 10 94 6 sL) (sR 1334 0 110 4 sL)) (sS 1 (sR 5 5 89 6 sL) (sR 1333 5 89 3 sL))) (sS 2 (sS 1 sL (sR 2360 0 84 5 sL)) (sS 1 (sR 1025 5 89 5 sL) sL))) (sS 4 (sS 2 (sS 1 (sR 309 5 97 5 sL) (sR 373 5 97 3 sL)) sL) sL))) (sR 3377 5 89 4 sL)))) 8 (((expand 8 c2V).drop 28).take 6) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c2_n9 : ANL 8 (((expand 8 c2V).drop 34).take 9) :=
  snd_use (sS 4 (sS 2 (sS 1 (sR 17 9 110 7 (sE (sS 12 (sS 6 (sS 3 (sS 1 sL (sS 1 (sR 2353 5 89 5 sL) (sR 2340 0 84 5 sL))) (sS 1 sL (sS 1 sL (sR 2361 8 89 4 sL)))) (sS 3 sL (sS 1 sL (sS 1 sL (sR 2361 8 89 4 sL))))) (sS 6 (sS 3 (sS 1 (sR 2405 5 97 3 sL) (sS 1 (sR 2405 5 97 3 sL) sL)) (sS 1 sL (sS 1 (sR 2361 8 89 4 sL) sL))) (sS 3 (sS 1 sL (sS 1 sL (sR 2361 5 89 4 sL))) sL))))) (sR 1033 5 89 4 sL)) (sS 1 (sR 3377 5 89 4 sL) (sR 1 5 89 7 (sE (sS 11 (sS 5 (sS 2 (sS 1 sL (sR 3384 0 84 3 sL)) (sS 1 sL (sS 1 (sR 3384 0 84 3 sL) sL))) (sS 3 (sS 1 (sR 3384 0 84 3 sL) sL) (sS 1 (sR 2352 0 84 5 sL) (sS 1 (sR 3384 0 84 3 sL) (sR 3384 0 84 3 sL))))) (sS 6 (sS 3 (sS 1 (sR 372 0 97 3 sL) (sS 1 (sR 372 0 97 3 sL) sL)) sL) sL)))))) (sS 2 (sS 1 (sR 2361 8 89 4 sL) (sR 2360 3 84 6 sL)) (sS 1 (sR 2361 5 113 5 sL) (sS 1 (sE (sS 7 (sS 3 (sS 1 sL (sS 1 (sR 1333 5 89 3 sL) (sR 2361 5 113 4 sL))) (sS 2 sL (sS 1 sL (sE (sS 2 sL (sS 1 sL (sS 1 sL (sR 339 10 94 3 sL)))))))) (sS 3 (sS 1 (sR 373 5 97 3 sL) (sS 1 (sR 1064 0 89 5 sL) (sR 3377 8 89 4 sL))) (sS 2 (sS 1 sL (sE (sS 2 (sS 1 sL (sR 2355 8 94 3 sL)) (sS 1 (sR 339 10 94 3 sL) (sS 1 (sR 2417 5 94 3 sL) sL))))) sL)))) (sR 1064 0 84 6 sL))))) 8 (((expand 8 c2V).drop 34).take 9) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c2_n10 : ANL 8 (((expand 8 c2V).drop 43).take 10) :=
  snd_use (sS 5 (sS 2 (sS 1 (sR 3081 5 95 5 sL) (sE (sS 6 (sS 3 (sS 1 (sE (sS 4 (sS 2 (sS 1 sL (sR 2364 0 84 3 sL)) sL) (sS 2 (sS 1 (sR 2364 0 84 3 sL) sL) sL))) (sS 1 (sR 3081 5 95 4 sL) (sR 2360 0 84 5 sL))) (sS 1 (sE (sS 4 sL (sS 1 (sR 2417 5 94 3 sL) sL))) (sS 1 (sE (sS 2 (sS 1 (sR 2364 0 84 3 sL) sL) sL)) (sR 1 5 89 6 sL)))) (sS 3 (sS 1 sL (sS 1 (sR 373 5 97 3 sL) (sR 2360 8 89 5 sL))) (sS 2 (sS 1 sL (sR 2417 5 94 3 sL)) sL))))) (sS 1 (sR 33 5 113 7 (sE (sS 11 (sS 5 (sS 2 sL (sS 1 sL (sS 1 (sR 3377 5 89 4 sL) (sR 3352 0 84 5 sL)))) sL) (sS 5 (sS 2 sL (sS 1 sL (sS 1 (sR 1333 5 89 3 sL) sL))) sL)))) (sS 1 (sR 17 6 110 7 (sE (sS 12 (sS 6 (sS 3 (sS 1 sL (sS 1 (sR 3377 5 89 4 sL) sL)) (sS 1 (sR 3377 5 89 4 sL) (sS 1 (sR 3377 5 89 4 sL) (sR 3097 5 95 5 sL)))) (sS 3 (sS 1 (sR 3377 5 89 4 sL) sL) (sS 1 sL (sS 1 sL (sR 2361 8 89 4 sL))))) (sS 6 (sS 3 (sS 1 sL (sS 1 sL (sR 2353 5 89 5 sL))) (sS 1 (sR 3377 8 89 4 sL) (sS 1 (sR 2405 5 97 3 sL) (sR 2405 5 97 3 sL)))) (sS 3 (sS 1 (sR 3377 8 89 4 sL) (sS 1 (sR 3377 5 89 4 sL) sL)) (sS 1 sL (sS 1 (sR 3377 8 89 4 sL) sL))))))) (sR 3377 5 89 4 sL)))) (sS 2 (sS 1 (sR 129 6 110 7 (sE (sS 12 (sS 6 (sS 3 (sS 1 (sR 2481 7 89 5 sL) (sS 1 sL (sR 437 7 89 4 sL))) sL) (sS 3 sL (sS 1 sL (sS 1 (sR 1161 6 89 4 sL) (sR 1161 6 89 4 sL))))) sL))) (sR 3377 5 89 4 sL)) (sS 1 (sR 1064 0 84 6 sL) (sS 1 (sR 308 0 97 6 sL) (sE (sS 14 (sS 7 (sS 3 (sS 1 (sR 3384 0 84 4 sL) sL) (sS 2 (sS 1 (sR 3377 8 89 4 sL) (sR 3377 8 89 4 sL)) (sS 1 (sR 1340 0 84 3 sL) sL))) (sS 3 (sS 1 (sE (sS 8 sL (sS 2 sL (sS 1 sL (sS 1 (sR 2109 5 89 3 sL) sL))))) (sS 1 sL (sR 3377 8 89 4 sL))) (sS 2 (sS 1 (sE (sS 7 sL (sS 3 (sS 1 sL (sS 1 (sR 1033 5 89 3 sL) sL)) sL))) sL) (sS 1 (sR 3377 8 89 4 sL) (sR 2360 0 84 5 sL))))) (sS 7 (sS 3 (sS 1 (sR 2361 5 89 4 sL) (sS 1 (sR 1032 0 84 5 sL) (sR 3081 5 89 4 sL))) (sS 2 (sS 1 (sR 1033 5 89 4 sL) (sR 3377 8 89 4 sL)) (sS 1 (sR 3377 8 89 4 sL) (sR 3377 8 89 4 sL)))) (sS 3 (sS 1 (sR 3377 8 89 4 sL) (sS 1 (sR 3377 8 89 4 sL) sL)) (sS 2 (sS 1 (sR 3377 5 89 4 sL) sL) (sS 1 sL (sR 3377 5 89 4 sL))))))))))) 8 (((expand 8 c2V).drop 43).take 10) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c2_n11 : ANL 8 ((expand 8 c2V).drop 53) :=
  snd_use (sS 3 (sS 1 (sR 1033 5 89 4 sL) (sS 1 (sR 129 6 110 7 (sE (sS 10 (sS 5 sL (sS 2 sL (sS 1 sL (sS 1 (sR 437 7 89 4 sL) (sR 465 7 96 4 sL))))) sL))) (sE (sS 6 (sS 3 (sS 1 sL (sS 1 (sR 3377 5 89 4 sL) (sR 373 5 97 3 sL))) sL) (sS 3 (sS 1 (sR 2417 5 94 3 sL) (sS 1 sL (sR 373 5 97 3 sL))) (sS 2 (sS 1 (sE (sS 5 sL (sS 1 (sR 337 5 94 3 sL) sL))) (sR 373 5 97 3 sL)) (sS 1 (sR 373 5 97 3 sL) (sR 373 5 97 3 sL)))))))) (sS 2 (sS 1 (sR 136 1 84 7 (sE (sS 8 sL (sS 6 sL (sS 2 (sS 1 sL (sR 1161 6 89 4 sL)) sL))))) (sR 3377 5 89 4 sL)) (sS 1 (sR 136 1 84 7 (sE (sS 8 sL (sS 6 sL (sS 2 (sS 1 sL (sR 1161 6 89 4 sL)) sL))))) (sR 3377 5 89 4 sL)))) 8 ((expand 8 c2V).drop 53) (by decide +kernel)

theorem c2_n1 : ANL 8 (expand 8 c2V) := by
  apply anl_first (expand 8 c2V) 7 c2_n2
  apply anl_next (expand 8 c2V) 7 6 c2_n3
  apply anl_next (expand 8 c2V) 13 5 c2_n4
  apply anl_next (expand 8 c2V) 18 3 c2_n5
  apply anl_next (expand 8 c2V) 21 3 c2_n6
  apply anl_next (expand 8 c2V) 24 4 c2_n7
  apply anl_next (expand 8 c2V) 28 6 c2_n8
  apply anl_next (expand 8 c2V) 34 9 c2_n9
  apply anl_next (expand 8 c2V) 43 10 c2_n10
  exact c2_n11

set_option maxRecDepth 100000 in
theorem c2_n0g : c2V.all (fun ws => !(ws == [M60])) = true := by decide +kernel

theorem c2_n0 : ANL 9 c2V :=
  anl_expand (k := 7) c2_n0g c2_n1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c2_chk : [c2R].all (rchk (M2 ^^^ maskOf 304 INP2P) 8 114 12 9 [63]) = true := by decide +kernel

theorem c2_nl : ANL 12 [c2R] :=
  anl_restrict (by decide +kernel) c2_chk c2_n0

def c3R : List ℕ := [bigNat_5,bigNat_6,bigNat_7,bigNat_8,bigNat_9,bigNat_10,bigNat_12,bigNat_14,bigNat_15]
def c3V : List (List ℕ) :=
  rkids (M2 ^^^ maskOf 1314 INP2P) 4 110 [31] [c3R]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c3_n0 : ANL 8 c3V :=
  snd_use (sE (sS 20 (sS 10 (sS 5 (sS 2 (sS 1 (sR 4 9 84 6 sL) (sR 3346 8 84 6 sL)) (sS 1 sL (sS 1 (sR 1322 0 114 6 sL) (sR 3370 0 140 5 sL)))) (sS 2 (sS 1 (sR 20 0 84 4 sL) (sR 20 0 84 4 sL)) (sS 1 (sR 68 0 97 4 sL) (sS 1 (sR 3378 0 84 4 sL) (sR 4 9 84 6 sL))))) (sS 5 (sS 2 (sS 1 sL (sR 68 0 97 5 sL)) (sS 1 (sR 36 0 84 6 sL) (sS 1 (sE (sS 3 sL (sS 2 sL (sS 1 sL (sR 1338 0 84 3 sL))))) (sR 3370 8 84 4 sL)))) (sS 2 (sS 1 (sR 3346 8 94 6 sL) sL) (sS 1 (sR 3378 0 84 4 sL) (sS 1 (sR 3370 8 84 4 sL) (sR 3378 0 84 4 sL)))))) (sS 10 (sS 5 (sS 2 (sS 1 (sE (sS 12 (sS 6 (sS 3 (sS 1 sL (sS 1 sL (sR 4 0 84 5 sL))) sL) (sS 3 (sS 1 (sR 4 0 84 5 sL) (sS 1 sL (sR 3370 0 84 3 sL))) (sS 1 (sR 4 0 84 5 sL) (sS 1 sL (sR 3370 0 84 3 sL))))) (sS 6 (sS 3 (sS 1 (sR 1322 0 94 5 sL) (sS 1 sL (sR 3370 0 84 3 sL))) (sS 1 (sR 3370 0 84 3 sL) (sS 1 sL (sR 4 0 84 4 sL)))) (sS 3 sL (sS 1 (sR 3370 0 84 3 sL) (sS 1 sL (sR 3370 0 84 3 sL))))))) (sR 16 8 84 6 sL)) (sS 1 (sE (sS 6 sL (sS 3 (sS 1 (sR 3370 0 84 3 sL) sL) sL))) (sS 1 sL (sR 3378 0 84 4 sL)))) (sS 2 (sS 1 (sR 1834 0 84 6 sL) (sR 3378 0 84 4 sL)) (sS 1 (sR 4 0 84 6 sL) (sS 1 (sR 1338 0 94 5 sL) (sE (sS 1 sL (sS 1 (sR 3378 8 84 4 sL) sL))))))) (sS 5 (sS 2 (sS 1 (sR 2064 0 84 6 sL) (sR 20 0 84 4 sL)) (sS 1 (sR 16 0 84 6 sL) (sS 1 (sR 3370 8 84 4 sL) (sR 16 8 84 6 sL)))) (sS 2 (sS 1 (sR 3378 0 84 4 sL) (sR 16 9 89 6 sL)) (sS 1 (sR 68 0 97 4 sL) (sS 1 (sR 16 10 89 6 (sE (sS 3 sL (sS 1 (sR 1338 0 84 3 sL) sL)))) (sR 3378 0 84 4 sL)))))))) 8 c3V (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c3_chk : [c3R].all (rchk (M2 ^^^ maskOf 1314 INP2P) 4 110 12 8 [31]) = true := by decide +kernel

theorem c3_nl : ANL 12 [c3R] :=
  anl_restrict (by decide +kernel) c3_chk c3_n0

def c4R : List ℕ := [bigNat_4,bigNat_5,bigNat_6,bigNat_7,bigNat_8,bigNat_9,bigNat_10,bigNat_12,bigNat_14,bigNat_15]
def c4V : List (List ℕ) :=
  rkids (M2 ^^^ maskOf 1026 INP2P) 4 115 [239,247,251,253,254,255] [c4R]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c4_n3 : ANL 9 ((expand 9 (c4V.take 1)).take 1) :=
  snd_use (sR 3098 0 84 6 sL) 9 ((expand 9 (c4V.take 1)).take 1) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c4_n4 : ANL 9 (((expand 9 (c4V.take 1)).drop 1).take 2) :=
  snd_use (sS 1 (sR 1298 8 110 7 (sE (sS 11 (sS 6 (sS 2 (sS 1 (sR 3346 8 84 5 sL) (sR 3354 0 84 4 sL)) sL) (sS 2 (sS 1 (sR 1338 0 84 3 sL) sL) (sS 1 (sR 1362 0 94 4 sL) sL))) (sS 5 sL (sS 2 sL (sS 1 sL (sS 1 (sR 3354 0 94 4 sL) (sR 3354 0 84 4 sL)))))))) (sR 1095 10 110 5 sL)) 9 (((expand 9 (c4V.take 1)).drop 1).take 2) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c4_n5 : ANL 9 (((expand 9 (c4V.take 1)).drop 3).take 1) :=
  snd_use (sR 1298 8 84 7 (sE (sS 10 sL (sS 5 (sS 2 (sS 1 (sR 1334 0 84 4 sL) sL) sL) sL)))) 9 (((expand 9 (c4V.take 1)).drop 3).take 1) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c4_n6 : ANL 9 (((expand 9 (c4V.take 1)).drop 4).take 2) :=
  snd_use (sS 1 (sR 1286 9 110 7 (sE (sS 10 sL (sS 5 (sS 2 sL (sS 1 sL (sS 1 (sR 48 0 89 4 sL) sL))) sL)))) (sR 11 8 94 6 sL)) 9 (((expand 9 (c4V.take 1)).drop 4).take 2) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c4_n7 : ANL 9 (((expand 9 (c4V.take 1)).drop 6).take 1) :=
  snd_use (sR 3594 8 95 7 (sE (sS 9 (sS 4 sL (sS 2 sL (sS 1 sL (sS 1 (sR 3598 0 84 4 sL) sL)))) sL))) 9 (((expand 9 (c4V.take 1)).drop 6).take 1) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c4_n8 : ANL 9 (((expand 9 (c4V.take 1)).drop 7).take 1) :=
  snd_use (sR 1042 4 110 8 (sE (sS 17 (sS 8 (sS 4 (sS 2 (sS 1 (sR 3346 0 84 5 sL) (sR 3098 0 84 5 sL)) (sS 1 (sR 3354 0 84 4 sL) (sR 3354 0 84 4 sL))) (sS 2 (sS 1 (sR 260 0 84 4 sL) (sR 256 0 84 6 sL)) (sS 1 (sR 3098 0 84 5 sL) (sR 2304 0 84 6 sL)))) (sS 4 (sS 2 (sS 1 (sE (sS 3 (sS 1 (sR 256 0 84 5 sL) sL) (sS 1 sL (sS 1 (sR 260 0 84 4 sL) sL)))) (sR 3098 0 84 5 sL)) (sS 1 (sR 292 0 89 4 sL) (sR 292 0 84 4 sL))) (sS 2 (sS 1 (sR 3098 0 84 5 sL) (sR 3090 0 95 6 sL)) (sS 1 (sR 3098 0 84 5 sL) (sS 1 sL (sR 3098 0 84 5 sL)))))) (sS 9 (sS 4 (sS 2 (sS 1 (sR 3098 0 84 5 sL) (sR 3098 0 95 5 sL)) (sS 1 (sE (sS 11 (sS 7 sL (sS 2 (sS 1 (sR 3078 0 84 4 sL) sL) sL)) sL)) sL)) (sS 2 sL (sS 1 (sR 3099 8 94 4 sL) (sS 1 (sR 3099 8 95 4 sL) (sR 260 0 84 5 sL))))) (sS 4 (sS 2 (sS 1 (sR 1306 0 84 5 sL) sL) (sS 1 (sR 3098 0 84 5 sL) (sR 3098 0 84 5 sL))) (sS 2 (sS 1 (sR 3098 0 84 5 sL) (sR 3098 0 84 5 sL)) (sS 1 (sR 3098 0 95 5 sL) (sS 1 sL (sR 3098 0 84 5 sL))))))))) 9 (((expand 9 (c4V.take 1)).drop 7).take 1) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c4_n9 : ANL 9 (((expand 9 (c4V.take 1)).drop 8).take 3) :=
  snd_use (sS 1 (sE (sS 6 (sS 3 (sS 1 (sR 3354 0 84 4 sL) (sS 1 (sR 310 0 84 4 sL) (sE (sS 3 (sS 1 (sR 3082 0 95 5 sL) (sS 1 (sR 2072 0 84 6 sL) (sR 3090 0 84 5 sL))) (sS 2 (sS 1 sL (sR 1351 10 110 4 sL)) (sS 1 (sR 3098 0 84 4 sL) sL)))))) (sS 1 (sR 1298 0 84 6 sL) (sS 1 (sR 2187 8 140 5 sL) (sR 3370 0 84 4 sL)))) (sS 3 (sS 1 (sE (sS 4 (sS 2 (sS 1 (sR 1298 0 84 5 sL) (sR 2072 0 84 6 sL)) (sS 1 (sR 1338 0 84 3 sL) (sR 1347 10 94 4 sL))) (sS 2 (sS 1 (sR 1347 10 94 4 sL) (sE (sS 2 (sS 1 sL (sR 1338 0 84 3 sL)) sL))) (sS 1 sL (sS 1 (sR 75 14 94 4 sL) (sR 75 14 94 4 sL)))))) (sS 1 (sR 1351 10 110 4 sL) (sR 1351 10 110 4 sL))) (sS 2 (sS 1 (sE (sS 4 (sS 2 (sS 1 (sR 3354 0 84 4 sL) (sR 3090 0 84 5 sL)) (sS 1 (sR 1042 1 84 6 sL) (sR 3203 8 140 5 sL))) (sS 2 (sS 1 sL (sE (sS 2 (sS 1 sL (sR 1338 0 84 3 sL)) sL))) (sS 1 (sR 1127 10 110 3 sL) (sS 1 (sR 1127 10 110 3 sL) sL))))) (sE (sS 3 (sS 1 (sR 3338 0 84 4 sL) (sS 1 (sR 1286 0 84 5 sL) sL)) (sS 2 (sS 1 (sR 2 0 84 7 sL) sL) (sS 1 sL (sR 2059 8 94 4 sL)))))) (sS 1 (sR 1095 10 110 5 sL) (sR 1095 10 110 5 sL)))))) (sS 1 (sR 1095 10 110 5 sL) (sR 4 3 110 8 (sE (sS 16 (sS 8 (sS 4 (sS 2 (sS 1 (sR 1379 10 94 3 sL) (sR 1379 10 94 3 sL)) (sS 1 (sE (sS 10 (sS 6 sL (sS 2 sL (sS 1 sL (sR 1042 0 84 4 sL)))) sL)) sL)) (sS 2 sL (sS 1 (sR 306 0 94 4 sL) (sR 1091 10 94 5 sL)))) (sS 4 (sS 2 (sS 1 (sR 1091 10 94 5 sL) (sR 1282 0 84 6 sL)) (sS 1 (sR 1282 0 140 6 sL) (sR 1091 10 94 5 sL))) (sS 2 (sS 1 (sR 1346 0 94 5 sL) (sR 1091 10 94 5 sL)) (sS 1 (sR 1298 0 84 4 sL) (sR 1282 0 140 6 sL))))) (sS 8 (sS 4 (sS 2 (sS 1 sL (sR 1091 10 94 5 sL)) (sS 1 (sR 576 0 97 6 sL) sL)) (sS 2 (sS 1 (sR 1091 10 94 5 sL) (sR 79 14 115 4 sL)) (sS 1 (sR 79 14 115 4 sL) (sR 1091 10 94 5 sL)))) (sS 4 (sS 2 (sS 1 (sR 1298 0 132 5 sL) (sR 1091 10 94 5 sL)) (sS 1 (sR 1091 10 94 5 sL) (sR 1091 10 94 5 sL))) (sS 2 (sS 1 sL (sR 1091 10 94 5 sL)) (sS 1 (sR 1091 10 94 5 sL) (sR 1091 10 94 5 sL)))))))))) 9 (((expand 9 (c4V.take 1)).drop 8).take 3) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c4_n10 : ANL 9 (((expand 9 (c4V.take 1)).drop 11).take 2) :=
  snd_use (sS 1 (sR 1095 10 110 5 sL) (sR 1095 10 110 5 sL)) 9 (((expand 9 (c4V.take 1)).drop 11).take 2) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c4_n13 : ANL 8 ((expand 8 (((expand 9 (c4V.take 1)).drop 13).take 1)).take 13) :=
  snd_use (sS 6 (sS 3 (sS 1 (sR 68 0 110 6 sL) (sS 1 (sR 64 0 110 7 sL) (sE (sS 4 (sS 2 (sS 1 (sR 68 0 97 5 sL) (sR 1351 10 110 4 sL)) (sS 1 (sR 4 11 110 6 sL) (sR 3130 0 84 3 sL))) (sS 2 (sS 1 (sR 264 0 84 6 sL) sL) (sS 1 (sR 3130 0 84 3 sL) (sS 1 sL (sE (sS 2 (sS 1 sL (sR 1319 9 110 3 sL)) sL))))))))) (sS 1 (sR 324 0 97 5 sL) (sS 1 (sR 68 0 110 6 sL) (sE (sS 3 (sS 1 (sR 68 0 97 5 sL) (sS 1 (sR 68 0 97 5 sL) (sR 1283 8 94 6 sL))) (sS 2 (sS 1 (sR 716 1 97 3 sL) (sR 3098 0 84 4 sL)) (sS 1 (sR 716 1 97 3 sL) sL))))))) (sS 3 (sS 1 (sR 68 0 110 6 sL) (sS 1 (sR 3082 0 95 6 sL) (sE (sS 4 (sS 2 (sS 1 (sR 3090 0 95 5 sL) (sR 1351 10 110 4 sL)) (sS 1 sL (sR 3130 0 84 3 sL))) (sS 2 sL (sS 1 (sR 3130 0 84 3 sL) sL)))))) (sS 2 (sS 1 (sR 324 0 97 5 sL) (sR 324 0 97 5 sL)) (sS 1 (sR 3098 0 84 4 sL) (sR 68 0 110 6 sL))))) 8 ((expand 8 (((expand 9 (c4V.take 1)).drop 13).take 1)).take 13) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c4_n14 : ANL 8 (((expand 8 (((expand 9 (c4V.take 1)).drop 13).take 1)).drop 13).take 16) :=
  snd_use (sS 8 (sS 4 (sS 2 (sS 1 (sE (sS 13 (sS 6 (sS 3 sL (sS 1 sL (sS 1 (sR 3098 0 84 4 sL) (sR 1042 0 95 6 sL)))) (sS 3 (sS 1 (sR 3098 0 84 4 sL) (sS 1 (sR 3098 0 84 4 sL) (sR 3098 0 84 4 sL))) (sS 2 (sS 1 sL (sR 3098 0 84 4 sL)) (sS 1 (sR 3098 0 84 4 sL) (sR 75 14 94 4 sL))))) (sS 6 (sS 3 (sS 1 sL (sS 1 (sR 3098 0 84 4 sL) sL)) (sS 1 (sR 3098 0 84 4 sL) (sS 1 (sR 3098 0 84 4 sL) sL))) (sS 3 (sS 1 sL (sS 1 sL (sR 3098 0 84 4 sL))) (sS 2 sL (sS 1 sL (sR 3098 0 84 4 sL))))))) (sE (sS 2 sL (sS 1 (sR 3090 0 95 5 sL) sL)))) (sS 1 (sR 3098 0 84 4 sL) (sR 1042 4 110 7 sL))) (sS 2 (sS 1 (sR 1042 4 110 7 sL) sL) (sS 1 (sR 68 0 110 6 sL) (sR 68 0 110 6 sL)))) (sS 4 (sS 2 (sS 1 (sR 3098 0 84 4 sL) (sR 3098 0 84 4 sL)) (sS 1 (sR 4 11 110 7 sL) (sE (sS 3 (sS 1 (sR 64 0 110 6 sL) (sS 1 (sR 4 0 84 6 sL) (sR 3098 0 84 4 sL))) (sS 1 sL (sS 1 sL (sR 1351 10 110 4 sL))))))) (sS 2 (sS 1 (sR 3098 0 84 4 sL) (sR 1042 9 95 7 (sE (sS 9 (sS 4 (sS 2 (sS 1 sL (sR 1046 0 84 4 sL)) sL) sL) sL)))) (sS 1 (sR 3098 0 84 4 sL) (sR 3098 0 84 4 sL))))) 8 (((expand 8 (((expand 9 (c4V.take 1)).drop 13).take 1)).drop 13).take 16) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c4_n15 : ANL 8 (((expand 8 (((expand 9 (c4V.take 1)).drop 13).take 1)).drop 29).take 11) :=
  snd_use (sS 5 (sS 2 (sS 1 (sR 1042 4 110 7 (sE (sS 7 (sS 3 sL (sS 2 (sS 1 (sR 3078 0 84 4 sL) sL) sL)) sL))) (sE (sS 2 (sS 1 sL (sR 3090 0 84 5 sL)) sL))) (sS 1 (sR 324 0 97 5 sL) (sS 1 (sR 68 0 110 6 sL) (sE (sS 2 (sS 1 sL (sR 716 1 97 3 sL)) sL))))) (sS 3 (sS 1 (sR 3098 0 84 4 sL) (sS 1 (sR 68 0 97 6 sL) (sE (sS 2 sL (sS 1 sL (sR 3098 0 84 4 sL)))))) (sS 1 (sR 3098 0 84 4 sL) (sS 1 (sE (sS 20 (sS 10 (sS 5 (sS 2 (sS 1 (sR 260 0 110 6 sL) sL) (sS 1 (sE (sS 2 (sS 1 sL (sR 1319 9 110 3 sL)) sL)) (sS 1 (sR 260 0 84 5 sL) (sR 260 0 110 6 sL)))) (sS 2 (sS 1 sL (sR 260 0 84 5 sL)) (sS 1 sL (sS 1 (sR 2059 8 94 4 sL) (sR 260 0 110 6 sL))))) (sS 5 (sS 2 sL (sS 1 (sR 2059 8 94 4 sL) (sS 1 (sR 4 0 84 6 sL) (sR 4 0 84 6 sL)))) (sS 2 (sS 1 sL (sR 2059 8 94 4 sL)) (sS 1 (sR 68 0 110 6 sL) (sS 1 sL (sR 2059 8 94 4 sL)))))) (sS 10 (sS 5 (sS 2 (sS 1 sL (sR 2059 8 94 4 sL)) sL) (sS 2 (sS 1 (sR 2059 8 94 4 sL) (sR 1035 8 132 6 sL)) (sS 1 sL (sS 1 (sR 2059 8 94 4 sL) sL)))) (sS 5 (sS 2 (sS 1 (sR 260 0 110 6 sL) (sR 260 0 84 5 sL)) (sS 1 (sR 324 0 110 6 sL) (sS 1 (sR 2059 8 94 4 sL) (sR 260 0 84 6 sL)))) (sS 2 (sS 1 sL (sR 520 0 95 6 sL)) (sS 1 sL (sS 1 (sR 1032 0 94 6 sL) (sR 2059 8 94 4 sL)))))))) (sR 1042 4 110 7 (sE (sS 7 (sS 3 sL (sS 2 (sS 1 (sR 3078 0 84 4 sL) sL) sL)) sL))))))) 8 (((expand 8 (((expand 9 (c4V.take 1)).drop 13).take 1)).drop 29).take 11) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c4_n16 : ANL 8 ((expand 8 (((expand 9 (c4V.take 1)).drop 13).take 1)).drop 40) :=
  snd_use (sS 9 (sS 4 (sS 2 (sS 1 (sR 68 0 110 6 sL) (sE (sS 2 (sS 1 sL (sR 3098 0 84 4 sL)) (sS 1 sL (sR 2075 8 94 4 sL))))) (sS 1 (sR 3098 0 84 4 sL) (sR 3098 0 84 4 sL))) (sS 2 (sS 1 (sR 68 0 110 6 sL) (sR 1050 0 132 6 sL)) (sS 1 (sE (sS 2 sL (sS 1 (sR 3098 0 84 4 sL) sL))) (sS 1 (sR 68 0 110 6 sL) (sR 324 0 97 5 sL))))) (sS 5 (sS 2 (sS 1 (sR 324 0 110 6 sL) (sR 3098 0 84 4 sL)) (sS 1 (sR 324 0 97 6 sL) (sS 1 (sE (sS 2 sL (sS 1 (sR 716 1 97 3 sL) (sS 1 sL (sR 3098 0 84 4 sL))))) (sR 1032 0 84 7 sL)))) (sS 2 (sS 1 (sR 3098 0 84 4 sL) (sR 68 0 110 6 sL)) (sS 1 (sR 324 0 97 5 sL) (sS 1 (sR 8 0 131 7 (sE (sS 8 (sS 4 (sS 2 sL (sS 1 (sR 3090 0 84 4 sL) sL)) (sS 2 (sS 1 sL (sR 3090 0 84 4 sL)) sL)) (sS 4 (sS 2 (sS 1 sL (sR 3090 0 84 4 sL)) (sS 1 sL (sR 1042 0 84 4 sL))) sL)))) (sR 3098 0 84 4 sL)))))) 8 ((expand 8 (((expand 9 (c4V.take 1)).drop 13).take 1)).drop 40) (by decide +kernel)

theorem c4_n12 : ANL 8 (expand 8 (((expand 9 (c4V.take 1)).drop 13).take 1)) := by
  apply anl_first (expand 8 (((expand 9 (c4V.take 1)).drop 13).take 1)) 13 c4_n13
  apply anl_next (expand 8 (((expand 9 (c4V.take 1)).drop 13).take 1)) 13 16 c4_n14
  apply anl_next (expand 8 (((expand 9 (c4V.take 1)).drop 13).take 1)) 29 11 c4_n15
  exact c4_n16

set_option maxRecDepth 100000 in
theorem c4_n11g : (((expand 9 (c4V.take 1)).drop 13).take 1).all (fun ws => !(ws == [M60])) = true := by decide +kernel

theorem c4_n11 : ANL 9 (((expand 9 (c4V.take 1)).drop 13).take 1) :=
  anl_expand (k := 7) c4_n11g c4_n12

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c4_n17 : ANL 9 (((expand 9 (c4V.take 1)).drop 14).take 1) :=
  snd_use (sE (sS 22 (sS 11 (sS 5 (sS 2 (sS 1 (sR 3098 0 84 5 sL) (sR 1095 10 110 5 sL)) (sS 1 (sR 3090 0 94 6 sL) (sS 1 (sR 1095 10 110 5 sL) (sR 11 8 94 6 sL)))) (sS 3 (sS 1 (sR 1095 10 110 5 sL) (sS 1 (sE (sS 3 (sS 1 (sR 3082 0 95 5 sL) (sS 1 (sR 2072 0 84 6 sL) (sR 3090 0 84 5 sL))) (sS 2 (sS 1 sL (sR 1351 10 110 4 sL)) (sS 1 (sR 3098 0 84 4 sL) sL)))) (sR 324 0 97 5 sL))) (sS 1 (sR 1095 10 110 5 sL) (sS 1 (sR 3098 0 84 4 sL) (sR 68 0 110 6 sL))))) (sS 5 (sS 2 (sS 1 (sR 1095 10 110 5 sL) (sE (sS 2 (sS 1 (sR 2056 0 84 6 sL) sL) (sS 1 (sR 3090 0 84 5 sL) (sR 2059 8 94 4 sL))))) (sS 1 (sR 1095 10 110 5 sL) (sS 1 (sR 1091 10 110 6 sL) (sR 1095 10 110 5 sL)))) (sS 3 (sS 1 (sR 1095 10 110 5 sL) (sS 1 (sR 2187 8 140 5 sL) (sE (sS 13 (sS 6 (sS 3 (sS 1 (sR 1042 4 94 6 sL) (sS 1 (sR 75 14 94 4 sL) (sR 75 14 94 4 sL))) (sS 1 (sR 75 14 94 4 sL) (sS 1 (sR 2072 0 84 6 sL) sL))) (sS 3 (sS 1 (sR 75 14 94 4 sL) (sS 1 (sR 75 14 94 4 sL) (sR 1042 0 94 6 sL))) (sS 2 (sS 1 (sR 75 14 94 4 sL) sL) (sS 1 (sR 75 14 94 4 sL) (sR 1347 10 94 4 sL))))) (sS 7 (sS 3 (sS 1 (sR 75 14 94 4 sL) (sS 1 (sR 1091 10 95 5 sL) (sR 75 14 94 4 sL))) (sS 2 (sS 1 sL (sR 715 14 95 3 sL)) (sS 1 (sR 1027 8 115 6 sL) (sR 1050 0 95 5 sL)))) (sS 3 (sS 1 (sR 75 14 94 4 sL) (sS 1 (sR 75 14 94 4 sL) sL)) (sS 2 (sS 1 (sR 75 14 94 4 sL) (sR 75 14 94 4 sL)) (sS 1 (sR 75 14 94 4 sL) (sR 75 14 94 4 sL))))))))) (sS 1 (sR 1095 10 110 5 sL) (sS 1 (sE (sS 3 (sS 1 (sR 3090 0 84 5 sL) (sS 1 (sR 75 14 94 4 sL) (sR 2056 0 84 6 sL))) (sS 2 (sS 1 sL (sR 1095 10 110 5 sL)) (sS 1 (sR 715 14 95 3 sL) (sR 2059 8 94 4 sL))))) (sR 1028 0 84 7 sL)))))) (sS 11 (sS 5 (sS 2 (sS 1 (sR 11 8 94 6 sL) (sE (sS 1 sL (sS 1 sL (sR 1031 9 110 5 sL))))) (sS 1 (sR 1351 10 110 4 sL) (sS 1 (sR 1351 10 110 4 sL) (sR 11 8 94 6 sL)))) (sS 3 (sS 1 (sR 1095 10 110 5 sL) (sS 1 (sR 1095 10 110 5 sL) (sR 3099 8 94 4 sL))) (sS 1 (sR 715 14 95 4 sL) (sS 1 (sR 79 14 115 4 sL) (sR 1031 9 110 6 sL))))) (sS 5 (sS 2 (sS 1 (sE (sS 3 (sS 1 (sR 3090 0 84 5 sL) sL) (sS 1 (sR 1050 0 95 5 sL) (sS 1 (sR 3090 0 84 5 sL) (sR 2059 8 94 4 sL))))) (sR 1095 10 110 5 sL)) (sS 1 (sR 1287 9 110 5 sL) (sS 1 (sR 11 8 94 6 sL) (sR 1095 10 110 5 sL)))) (sS 3 (sS 1 (sR 1095 10 110 5 sL) (sS 1 (sR 1095 10 110 5 sL) (sR 1095 10 110 5 sL))) (sS 1 (sR 1095 10 110 5 sL) (sS 1 (sR 1095 10 110 5 sL) (sR 1095 10 110 5 sL)))))))) 9 (((expand 9 (c4V.take 1)).drop 14).take 1) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c4_n18 : ANL 9 (((expand 9 (c4V.take 1)).drop 15).take 3) :=
  snd_use (sS 1 (sR 1794 8 110 8 (sE (sS 16 (sS 8 (sS 4 (sS 2 (sS 1 (sR 3858 0 84 5 sL) sL) (sS 1 (sR 3858 0 94 5 sL) (sR 3858 0 84 5 sL))) (sS 2 sL (sS 1 (sR 1798 0 84 6 sL) (sR 16 0 84 6 sL)))) (sS 4 (sS 2 sL (sS 1 (sR 1814 0 110 5 sL) (sR 1814 0 84 5 sL))) (sS 2 (sS 1 (sR 1862 0 110 5 sL) (sR 1862 0 116 5 sL)) (sS 1 sL (sR 16 0 114 6 sL))))) (sS 8 (sS 4 (sS 2 (sS 1 sL (sR 1862 0 110 5 sL)) (sS 1 (sR 1798 0 84 6 sL) sL)) (sS 2 (sS 1 (sR 1798 0 84 6 sL) sL) (sS 1 sL (sR 16 0 89 6 sL)))) (sS 4 (sS 2 sL (sS 1 (sE (sS 2 (sS 1 sL (sR 17 5 114 4 sL)) (sS 1 (sR 1806 0 84 4 sL) (sS 1 sL (sR 1814 0 84 4 sL))))) sL)) (sS 2 (sS 1 (sR 3858 0 84 5 sL) (sR 1862 0 110 5 sL)) sL)))))) (sS 1 (sE (sS 4 (sS 2 (sS 1 (sR 310 0 84 4 sL) (sR 324 0 97 5 sL)) (sS 1 (sR 1298 0 84 6 sL) sL)) (sS 2 (sS 1 (sE (sS 2 sL (sS 1 sL (sS 1 sL (sR 1031 9 110 5 sL))))) (sR 310 0 84 4 sL)) (sS 1 (sR 715 14 95 4 sL) (sS 1 (sR 715 14 95 4 sL) (sE (sS 4 (sS 2 (sS 1 (sR 1286 0 84 5 sL) (sR 2059 8 94 4 sL)) (sS 1 (sR 1294 0 84 4 sL) sL)) (sS 2 (sS 1 (sR 1031 9 110 5 sL) (sR 1286 0 84 5 sL)) (sS 1 (sR 715 14 95 4 sL) sL))))))))) (sR 1095 10 110 5 sL))) 9 (((expand 9 (c4V.take 1)).drop 15).take 3) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c4_n19 : ANL 9 (((expand 9 (c4V.take 1)).drop 18).take 2) :=
  snd_use (sS 1 (sR 1032 14 84 8 (sE (sS 15 (sS 7 (sS 3 (sS 1 (sR 1035 8 94 6 sL) (sS 1 (sR 1282 0 94 6 sL) sL)) (sS 2 (sS 1 (sR 1035 8 94 6 sL) sL) (sS 1 sL (sE (sS 9 sL (sS 4 (sS 2 (sS 1 (sR 27 8 94 4 sL) sL) sL) sL)))))) (sS 4 (sS 2 (sS 1 (sR 1035 8 94 6 sL) sL) (sS 1 (sR 1035 8 94 6 sL) (sR 258 0 84 6 sL))) (sS 2 (sS 1 (sR 8 1 114 7 sL) (sR 3098 0 84 6 sL)) (sS 1 (sE (sS 2 sL (sS 1 sL (sR 966 3 110 3 sL)))) sL)))) (sS 8 (sS 4 (sS 2 (sS 1 (sE (sS 9 (sS 4 (sS 2 (sS 1 sL (sR 966 3 110 3 sL)) sL) (sS 2 (sS 1 sL (sR 966 3 110 3 sL)) (sS 1 sL (sS 1 (sR 966 3 110 3 sL) sL)))) (sS 4 (sS 2 sL (sS 1 sL (sR 3083 8 94 4 sL))) sL))) (sE (sS 2 (sS 1 sL (sR 3083 8 94 4 sL)) sL))) sL) (sS 2 (sS 1 (sR 3098 0 84 5 sL) (sR 3099 8 94 4 sL)) (sS 1 (sR 3099 8 95 4 sL) sL))) (sS 4 (sS 2 (sS 1 (sR 1103 14 115 4 sL) (sR 1103 14 115 4 sL)) (sS 1 (sR 1101 5 98 5 sL) (sR 3083 8 115 5 sL))) (sS 2 (sS 1 sL (sR 1035 8 94 6 sL)) (sS 1 (sR 1035 8 94 6 sL) (sR 1035 8 94 6 sL)))))))) (sE (sS 5 (sS 2 (sS 1 (sR 3082 0 94 6 sL) (sE (sS 2 (sS 1 (sR 2056 0 84 6 sL) sL) (sS 1 (sR 3090 0 84 5 sL) (sR 2059 8 94 4 sL))))) (sS 1 (sR 16 0 84 8 sL) (sS 1 (sR 1298 8 84 6 sL) (sR 3354 0 84 4 sL)))) (sS 3 (sS 1 (sE (sS 3 (sS 1 (sR 3074 0 94 6 sL) (sS 1 (sR 16 0 84 7 sL) sL)) (sS 1 (sR 3354 0 84 4 sL) (sS 1 (sR 79 14 115 4 sL) sL)))) (sS 1 (sR 1095 10 110 5 sL) (sR 310 0 84 4 sL))) (sS 1 (sR 2059 8 94 4 sL) (sS 1 (sR 79 14 115 4 sL) (sR 79 14 115 4 sL))))))) 9 (((expand 9 (c4V.take 1)).drop 18).take 2) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c4_n20 : ANL 9 (((expand 9 (c4V.take 1)).drop 20).take 1) :=
  snd_use (sR 1540 0 84 8 (sE (sS 17 (sS 8 (sS 4 (sS 2 (sS 1 (sR 306 0 84 4 sL) (sR 306 0 110 4 sL)) (sS 1 (sR 1607 10 110 5 sL) (sR 1862 0 110 5 sL))) (sS 2 (sS 1 (sR 1607 10 110 5 sL) (sR 1607 10 110 5 sL)) (sS 1 (sR 1604 0 110 6 sL) (sR 1607 10 110 5 sL)))) (sS 4 (sS 2 (sS 1 sL (sR 1607 10 110 5 sL)) (sS 1 (sR 1607 10 110 5 sL) (sR 1607 10 110 5 sL))) (sS 2 (sS 1 sL (sE (sS 11 sL (sS 6 (sS 2 (sS 1 sL (sR 82 0 94 4 sL)) sL) sL)))) (sS 1 sL (sS 1 sL (sR 1607 10 110 5 sL)))))) (sS 9 (sS 4 (sS 2 (sS 1 (sR 258 0 110 6 sL) (sE (sS 3 (sS 1 (sR 258 0 84 5 sL) sL) (sS 1 sL (sS 1 sL (sR 274 0 84 4 sL)))))) (sS 1 (sR 1607 10 110 5 sL) (sR 1607 10 110 5 sL))) (sS 2 (sS 1 (sR 274 0 84 4 sL) (sR 258 0 84 6 sL)) (sS 1 (sR 1607 10 110 5 sL) (sS 1 sL (sR 1799 9 110 5 sL))))) (sS 4 (sS 2 (sS 1 (sR 274 0 84 5 sL) (sR 1740 1 98 4 sL)) (sS 1 (sR 1740 1 98 4 sL) (sR 1607 10 110 5 sL))) (sS 2 (sS 1 (sR 1607 10 110 5 sL) (sR 1607 10 110 5 sL)) (sS 1 (sR 1607 10 110 5 sL) (sS 1 sL (sR 1607 10 110 5 sL))))))))) 9 (((expand 9 (c4V.take 1)).drop 20).take 1) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c4_n21 : ANL 9 (((expand 9 (c4V.take 1)).drop 21).take 1) :=
  snd_use (sR 1091 10 110 7 (sE (sS 10 sL (sS 5 (sS 2 (sS 1 sL (sR 2064 0 84 4 sL)) sL) sL)))) 9 (((expand 9 (c4V.take 1)).drop 21).take 1) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c4_n22 : ANL 9 (((expand 9 (c4V.take 1)).drop 22).take 2) :=
  snd_use (sS 1 (sE (sS 6 (sS 3 (sS 1 (sR 310 0 110 4 sL) (sS 1 (sR 3354 0 84 4 sL) (sR 3354 0 84 4 sL))) (sS 1 (sE (sS 4 (sS 2 (sS 1 (sR 68 0 97 5 sL) (sR 1351 10 110 4 sL)) (sS 1 (sR 4 11 110 6 sL) (sR 3130 0 84 3 sL))) (sS 2 (sS 1 (sR 264 0 84 6 sL) sL) (sS 1 (sR 3130 0 84 3 sL) (sS 1 sL (sE (sS 2 (sS 1 sL (sR 1319 9 110 3 sL)) sL))))))) (sS 1 (sR 1351 10 110 4 sL) (sR 1286 0 110 6 sL)))) (sS 3 (sS 1 (sE (sS 3 (sS 1 sL (sS 1 (sR 3354 0 84 4 sL) (sR 68 0 97 5 sL))) (sS 2 (sS 1 (sR 1091 10 110 5 sL) sL) (sS 1 (sR 1095 10 110 4 sL) (sR 1031 9 110 5 sL))))) (sS 1 (sR 11 8 94 6 sL) (sR 3098 0 84 5 sL))) (sS 2 (sS 1 (sE (sS 3 (sS 1 (sR 1298 0 84 5 sL) (sS 1 sL (sR 1347 10 94 4 sL))) (sS 2 (sS 1 (sR 3 8 94 7 sL) sL) (sS 1 (sR 75 14 94 4 sL) sL)))) (sR 1379 10 94 4 sL)) (sS 1 (sR 3098 0 84 5 sL) (sE (sS 4 (sS 2 (sS 1 (sR 1286 0 84 5 sL) (sR 3338 0 84 4 sL)) (sS 1 (sR 3338 0 84 4 sL) (sE (sS 2 (sS 1 sL (sR 1319 9 110 3 sL)) sL)))) (sS 2 (sS 1 (sR 1031 9 110 5 sL) (sR 1319 9 110 3 sL)) (sS 1 (sR 2059 8 94 4 sL) (sS 1 sL (sR 2059 8 94 4 sL))))))))))) (sR 1795 8 110 7 (sE (sS 9 (sS 4 (sS 2 (sS 1 (sR 1859 10 132 5 sL) sL) sL) (sS 2 sL (sS 1 sL (sS 1 (sR 1859 10 114 5 sL) sL)))) (sS 5 sL (sS 3 (sS 1 (sR 128 1 84 5 sL) sL) sL)))))) 9 (((expand 9 (c4V.take 1)).drop 22).take 2) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c4_n23 : ANL 9 (((expand 9 (c4V.take 1)).drop 24).take 2) :=
  snd_use (sS 1 (sR 1290 0 84 7 (sE (sS 9 (sS 4 (sS 2 (sS 1 (sR 2048 0 132 5 sL) sL) sL) sL) (sS 5 (sS 2 (sS 1 (sR 2048 0 140 5 sL) sL) (sS 1 sL (sS 1 sL (sR 1323 8 140 4 sL)))) sL)))) (sE (sS 6 (sS 3 (sS 1 (sR 3354 0 84 4 sL) (sS 1 (sR 1350 0 110 5 sL) (sR 3354 0 84 4 sL))) (sS 1 (sE (sS 4 (sS 2 (sS 1 (sR 3090 0 95 5 sL) (sR 1351 10 110 4 sL)) (sS 1 sL (sR 3130 0 84 3 sL))) (sS 2 sL (sS 1 (sR 3130 0 84 3 sL) sL)))) (sS 1 (sR 3346 0 84 5 sL) (sR 1351 10 110 4 sL)))) (sS 3 (sS 1 (sR 1351 10 110 4 sL) (sS 1 (sE (sS 4 (sS 2 (sS 1 (sR 3354 0 84 4 sL) (sR 68 0 97 5 sL)) sL) (sS 2 (sS 1 sL (sR 1127 10 110 3 sL)) (sS 1 (sR 1127 10 110 3 sL) (sR 4 0 84 6 sL))))) (sR 3098 0 84 5 sL))) (sS 2 (sS 1 (sR 1298 0 110 6 sL) (sR 1286 0 84 6 sL)) (sS 1 (sR 1095 10 110 5 sL) (sR 1095 10 110 5 sL))))))) 9 (((expand 9 (c4V.take 1)).drop 24).take 2) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c4_n24 : ANL 9 (((expand 9 (c4V.take 1)).drop 26).take 3) :=
  snd_use (sS 1 (sR 1095 10 110 5 sL) (sS 1 (sR 1095 10 110 5 sL) (sR 1095 10 110 5 sL))) 9 (((expand 9 (c4V.take 1)).drop 26).take 3) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c4_n25 : ANL 9 (((expand 9 (c4V.take 1)).drop 29).take 3) :=
  snd_use (sS 1 (sR 1540 0 84 8 (sE (sS 17 (sS 8 (sS 4 (sS 2 (sS 1 (sR 306 0 84 4 sL) (sR 306 0 110 4 sL)) (sS 1 (sR 1604 0 110 6 sL) (sR 1607 10 110 5 sL))) (sS 2 (sS 1 sL (sR 1607 10 110 5 sL)) (sS 1 (sR 1862 0 110 5 sL) (sR 1607 10 110 5 sL)))) (sS 4 (sS 2 (sS 1 (sR 1607 10 110 5 sL) (sR 1607 10 110 5 sL)) (sS 1 (sE (sS 11 sL (sS 6 (sS 2 (sS 1 sL (sR 82 0 94 4 sL)) sL) sL))) sL)) (sS 2 (sS 1 sL (sR 1607 10 110 5 sL)) (sS 1 (sR 1607 10 110 5 sL) (sS 1 sL (sR 1607 10 110 5 sL)))))) (sS 9 (sS 4 (sS 2 (sS 1 (sR 1607 10 110 5 sL) sL) (sS 1 (sR 1607 10 110 5 sL) (sR 1740 1 98 4 sL))) (sS 2 (sS 1 (sR 1740 1 98 4 sL) (sR 258 0 110 6 sL)) (sS 1 (sE (sS 3 (sS 1 (sR 258 0 84 5 sL) sL) (sS 1 sL (sS 1 sL (sR 274 0 84 4 sL))))) (sS 1 (sR 1607 10 110 5 sL) (sR 274 0 84 4 sL))))) (sS 4 (sS 2 (sS 1 (sR 258 0 84 6 sL) (sR 1799 9 110 5 sL)) (sS 1 (sR 274 0 84 5 sL) (sR 1607 10 110 5 sL))) (sS 2 (sS 1 (sR 1607 10 110 5 sL) sL) (sS 1 (sR 1607 10 110 5 sL) (sS 1 (sR 1607 10 110 5 sL) (sR 1607 10 110 5 sL))))))))) (sS 1 (sR 1286 0 84 6 sL) (sR 1095 10 110 5 sL))) 9 (((expand 9 (c4V.take 1)).drop 29).take 3) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c4_n28 : ANL 8 ((expand 8 (((expand 9 (c4V.take 1)).drop 32).take 1)).take 10) :=
  snd_use (sS 5 (sS 2 (sS 1 (sR 1298 0 94 6 sL) (sR 1298 0 94 6 sL)) (sS 1 (sR 75 14 94 4 sL) (sS 1 (sR 1032 14 84 7 sL) (sR 1298 0 110 6 sL)))) (sS 2 (sS 1 (sE (sS 4 (sS 2 (sS 1 (sR 1298 0 84 5 sL) (sR 2072 0 84 6 sL)) (sS 1 (sR 1338 0 84 3 sL) (sR 1347 10 94 4 sL))) (sS 2 (sS 1 (sR 1347 10 94 4 sL) (sE (sS 2 (sS 1 sL (sR 1338 0 84 3 sL)) sL))) (sS 1 sL (sS 1 (sR 75 14 94 4 sL) (sR 75 14 94 4 sL)))))) (sR 75 14 94 4 sL)) (sS 1 (sR 520 0 95 7 (sE (sS 9 (sS 4 sL (sS 2 (sS 1 (sR 64 0 94 5 sL) sL) sL)) sL))) (sS 1 (sR 75 14 94 4 sL) (sR 75 14 94 4 sL))))) 8 ((expand 8 (((expand 9 (c4V.take 1)).drop 32).take 1)).take 10) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c4_n29 : ANL 8 (((expand 8 (((expand 9 (c4V.take 1)).drop 32).take 1)).drop 10).take 13) :=
  snd_use (sS 6 (sS 3 (sS 1 (sE (sS 13 (sS 6 (sS 3 (sS 1 (sR 1042 4 94 6 sL) (sS 1 (sR 75 14 94 4 sL) (sR 75 14 94 4 sL))) (sS 1 (sR 75 14 94 4 sL) (sS 1 (sR 2072 0 84 6 sL) sL))) (sS 3 (sS 1 (sR 75 14 94 4 sL) (sS 1 (sR 75 14 94 4 sL) (sR 1042 0 94 6 sL))) (sS 2 (sS 1 (sR 75 14 94 4 sL) sL) (sS 1 (sR 75 14 94 4 sL) (sR 1347 10 94 4 sL))))) (sS 7 (sS 3 (sS 1 (sR 75 14 94 4 sL) (sS 1 (sR 1091 10 95 5 sL) (sR 75 14 94 4 sL))) (sS 2 (sS 1 sL (sR 715 14 95 3 sL)) (sS 1 (sR 1027 8 115 6 sL) (sR 1050 0 95 5 sL)))) (sS 3 (sS 1 (sR 75 14 94 4 sL) (sS 1 (sR 75 14 94 4 sL) sL)) (sS 2 (sS 1 (sR 75 14 94 4 sL) (sR 75 14 94 4 sL)) (sS 1 (sR 75 14 94 4 sL) (sR 75 14 94 4 sL))))))) (sS 1 (sR 1298 0 110 6 sL) sL)) (sS 1 (sR 75 14 94 4 sL) (sS 1 (sR 3098 0 84 6 sL) (sR 1298 8 84 6 sL)))) (sS 3 (sS 1 (sR 1091 14 132 6 sL) (sS 1 (sR 1298 0 110 6 sL) (sR 1050 0 95 5 sL))) (sS 2 (sS 1 (sR 75 14 94 4 sL) (sR 1298 0 110 6 sL)) (sS 1 (sR 75 14 94 4 sL) (sR 75 14 94 4 sL))))) 8 (((expand 8 (((expand 9 (c4V.take 1)).drop 32).take 1)).drop 10).take 13) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c4_n30 : ANL 8 (((expand 8 (((expand 9 (c4V.take 1)).drop 32).take 1)).drop 23).take 5) :=
  snd_use (sS 2 (sS 1 (sE (sS 20 (sS 10 (sS 5 (sS 2 (sS 1 (sR 75 14 94 4 sL) (sR 1042 0 94 6 sL)) (sS 1 (sR 1042 0 94 6 sL) sL)) (sS 2 (sS 1 (sR 1298 0 110 6 sL) (sE (sS 2 (sS 1 sL (sR 1338 0 84 3 sL)) sL))) (sS 1 (sR 75 14 94 4 sL) (sS 1 sL (sR 75 14 94 4 sL))))) (sS 5 (sS 2 (sS 1 (sR 75 14 94 4 sL) (sR 3090 0 95 6 sL)) (sS 1 sL (sS 1 (sR 1298 0 84 5 sL) (sR 1298 0 110 6 sL)))) (sS 2 (sS 1 sL (sR 75 14 94 4 sL)) (sS 1 (sR 1042 0 94 6 sL) sL)))) (sS 10 (sS 5 (sS 2 (sS 1 (sE (sS 6 sL (sS 4 (sS 1 sL (sS 2 sL (sR 715 14 95 3 sL))) sL))) sL) (sS 1 (sR 75 14 94 4 sL) (sS 1 (sR 1298 0 110 6 sL) sL))) (sS 2 (sS 1 sL (sR 1298 0 84 5 sL)) (sS 1 sL (sS 1 (sR 75 14 94 4 sL) (sE (sS 3 (sS 1 sL (sS 1 sL (sR 715 14 95 3 sL))) sL)))))) (sS 5 (sS 2 (sS 1 (sR 324 0 97 6 sL) (sR 75 14 94 4 sL)) (sS 1 (sR 1298 0 94 6 sL) (sS 1 sL (sR 1298 0 110 6 sL)))) (sS 2 (sS 1 (sR 1298 0 84 5 sL) (sR 1027 8 115 6 sL)) (sS 1 (sR 75 14 94 4 sL) (sS 1 (sR 1027 8 115 6 sL) sL))))))) (sR 1050 0 95 6 sL)) (sS 1 (sR 1298 0 110 6 sL) (sS 1 (sE (sS 4 (sS 2 (sS 1 (sR 1298 0 84 5 sL) (sR 72 0 94 5 sL)) (sS 1 (sR 1298 0 84 5 sL) (sR 75 14 94 4 sL))) (sS 2 (sS 1 (sR 1299 8 94 4 sL) (sR 2699 8 95 4 sL)) sL))) (sR 75 14 94 4 sL)))) 8 (((expand 8 (((expand 9 (c4V.take 1)).drop 32).take 1)).drop 23).take 5) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c4_n31 : ANL 8 (((expand 8 (((expand 9 (c4V.take 1)).drop 32).take 1)).drop 28).take 4) :=
  snd_use (sS 2 (sS 1 (sE (sS 13 (sS 6 (sS 3 (sS 1 (sR 1091 10 95 5 sL) (sS 1 (sR 1298 0 84 5 sL) (sR 1091 10 95 5 sL))) (sS 1 (sR 1091 10 95 5 sL) (sS 1 sL (sR 1298 0 84 5 sL)))) (sS 3 (sS 1 (sR 1330 0 84 4 sL) (sS 1 (sE (sS 11 (sS 5 (sS 2 sL (sS 1 (sR 1282 0 84 5 sL) sL)) sL) (sS 5 (sS 2 (sS 1 sL (sR 1282 0 94 5 sL)) sL) sL))) (sR 1298 0 84 5 sL))) (sS 2 (sS 1 (sR 1091 10 95 5 sL) (sE (sS 3 (sS 1 sL (sS 1 (sR 1298 0 84 4 sL) (sR 1298 0 84 4 sL))) (sS 2 (sS 1 (sR 64 0 95 5 sL) (sR 1091 10 95 4 sL)) (sS 1 sL (sR 1091 10 95 4 sL)))))) (sS 1 (sR 1219 11 95 5 sL) (sR 1298 0 84 5 sL))))) (sS 7 (sS 3 (sS 1 (sR 1379 10 94 3 sL) (sS 1 (sR 1043 8 94 5 sL) sL)) (sS 2 (sS 1 (sR 1091 10 95 5 sL) (sR 1091 10 94 5 sL)) (sS 1 (sE (sS 6 sL (sS 4 (sS 1 sL (sS 2 sL (sR 715 14 95 3 sL))) sL))) sL))) (sS 3 (sS 1 sL (sS 1 (sR 3346 0 94 5 sL) sL)) (sS 2 (sS 1 sL (sR 1095 10 110 5 sL)) (sS 1 sL (sR 1091 10 95 5 sL))))))) (sE (sS 2 (sS 1 (sR 3 8 94 7 sL) sL) (sS 1 sL (sR 715 14 95 3 sL))))) (sS 1 (sR 75 14 94 4 sL) (sE (sS 20 (sS 10 (sS 5 (sS 2 (sS 1 (sR 1282 0 94 6 sL) (sR 1282 0 94 6 sL)) (sS 1 (sR 11 8 94 4 sL) (sS 1 (sR 11 8 94 4 sL) (sR 1027 8 115 6 sL)))) (sS 2 (sS 1 (sR 1282 0 84 6 sL) sL) (sS 1 (sR 11 8 94 4 sL) (sS 1 (sE (sS 11 (sS 5 (sS 2 sL (sS 1 sL (sS 1 sL (sR 1282 0 84 5 sL)))) sL) (sS 5 (sS 2 (sS 1 sL (sR 1282 0 84 5 sL)) sL) sL))) sL)))) (sS 5 (sS 2 (sS 1 (sR 11 8 94 4 sL) (sR 24 0 132 6 sL)) (sS 1 sL (sS 1 (sR 11 8 94 4 sL) (sR 2056 0 95 6 sL)))) (sS 2 (sS 1 (sR 1282 0 84 6 sL) sL) (sS 1 (sR 11 8 94 4 sL) (sS 1 (sR 1027 8 132 6 sL) sL))))) (sS 10 (sS 5 (sS 2 (sS 1 (sR 11 8 94 4 sL) (sE (sS 11 (sS 5 (sS 2 sL (sS 1 (sR 1282 0 84 5 sL) sL)) sL) (sS 5 (sS 2 (sS 1 sL (sR 1282 0 94 5 sL)) sL) sL)))) (sS 1 sL (sS 1 (sR 1282 0 84 5 sL) (sR 1027 8 110 6 sL)))) (sS 2 (sS 1 (sE (sS 2 sL (sS 1 sL (sR 2699 8 95 3 sL)))) (sR 1282 0 84 5 sL)) (sS 1 (sR 2056 0 84 6 sL) sL))) (sS 5 (sS 2 (sS 1 (sR 1282 0 132 6 sL) (sR 1282 0 84 6 sL)) (sS 1 (sR 11 8 94 4 sL) (sS 1 (sR 1282 0 94 6 sL) (sR 11 8 94 4 sL)))) (sS 3 (sS 1 (sR 1031 9 110 6 sL) (sS 1 (sR 1282 0 84 5 sL) (sR 2056 8 95 6 sL))) (sS 1 sL (sS 1 (sR 1027 8 115 6 sL) sL))))))))) 8 (((expand 8 (((expand 9 (c4V.take 1)).drop 32).take 1)).drop 28).take 4) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c4_n32 : ANL 8 (((expand 8 (((expand 9 (c4V.take 1)).drop 32).take 1)).drop 32).take 8) :=
  snd_use (sS 4 (sS 2 (sS 1 (sR 1298 0 110 6 sL) (sE (sS 16 (sS 8 (sS 4 (sS 2 (sS 1 (sR 75 14 94 4 sL) (sR 75 14 94 4 sL)) (sS 1 (sR 75 14 94 4 sL) (sR 72 0 94 5 sL))) (sS 2 (sS 1 (sR 11 8 94 4 sL) (sR 520 0 95 6 sL)) (sS 1 (sR 75 14 94 4 sL) (sR 75 14 94 4 sL)))) (sS 4 (sS 2 (sS 1 sL (sR 72 0 94 5 sL)) (sS 1 (sR 75 14 94 4 sL) sL)) (sS 2 (sS 1 (sR 75 14 94 4 sL) sL) (sS 1 (sR 11 8 94 4 sL) (sR 75 14 94 4 sL))))) (sS 8 (sS 4 (sS 2 (sS 1 (sR 75 14 94 4 sL) (sR 1091 10 95 5 sL)) (sS 1 (sR 1043 8 110 6 sL) sL)) (sS 2 (sS 1 (sR 75 14 94 4 sL) (sR 75 14 94 4 sL)) (sS 1 (sR 715 14 95 3 sL) (sR 75 14 94 4 sL)))) (sS 4 (sS 2 sL (sS 1 (sE (sS 3 (sS 1 (sR 8 0 95 5 sL) (sS 1 (sR 72 0 94 4 sL) sL)) (sS 2 (sS 1 (sR 1091 10 95 4 sL) sL) (sS 1 (sR 75 14 94 3 sL) sL)))) (sR 75 14 94 4 sL))) (sS 2 (sS 1 (sR 75 14 94 4 sL) (sR 75 14 94 4 sL)) (sS 1 (sR 75 14 94 4 sL) (sS 1 (sR 75 14 94 4 sL) (sR 75 14 94 4 sL))))))))) (sS 1 (sE (sS 6 (sS 3 (sS 1 (sR 72 0 94 5 sL) (sS 1 (sR 1298 0 110 5 sL) (sR 72 0 94 5 sL))) (sS 1 sL (sS 1 (sE (sS 3 (sS 1 sL (sS 1 (sR 1298 0 84 4 sL) (sR 1298 0 84 4 sL))) (sS 2 (sS 1 (sR 64 0 95 5 sL) (sR 1091 10 95 4 sL)) (sS 1 sL (sR 1091 10 95 4 sL))))) (sR 75 14 94 4 sL)))) (sS 3 (sS 1 (sR 1051 8 94 4 sL) (sS 1 sL (sR 27 8 94 4 sL))) (sS 2 (sS 1 (sE (sS 2 (sS 1 (sR 72 0 94 4 sL) sL) (sS 1 (sR 1091 10 95 4 sL) sL))) (sR 1298 0 84 5 sL)) (sS 1 (sR 1302 0 84 4 sL) (sR 1298 0 84 5 sL)))))) (sR 1298 0 84 5 sL))) (sS 2 (sS 1 (sR 1298 0 110 6 sL) (sR 1298 0 84 5 sL)) (sS 1 (sR 1298 0 84 5 sL) (sR 520 14 84 7 (sS 1 (sR 1562 0 95 6 sL) (sE (sS 3 sL (sS 1 sL (sS 1 (sR 1562 0 95 5 sL) sL))))))))) 8 (((expand 8 (((expand 9 (c4V.take 1)).drop 32).take 1)).drop 32).take 8) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c4_n33 : ANL 8 (((expand 8 (((expand 9 (c4V.take 1)).drop 32).take 1)).drop 40).take 16) :=
  snd_use (sS 8 (sS 4 (sS 2 (sS 1 (sR 1043 8 110 6 sL) (sR 1050 0 94 6 sL)) (sS 1 (sE (sS 2 sL (sS 1 (sR 72 0 94 5 sL) sL))) (sR 75 14 94 4 sL))) (sS 2 (sS 1 (sR 1298 8 94 6 sL) (sR 1298 0 84 5 sL)) (sS 1 (sR 1544 0 84 7 (sE (sS 8 (sS 4 sL (sS 2 sL (sS 1 sL (sR 1611 14 94 4 sL)))) sL))) (sE (sS 2 sL (sS 1 sL (sR 75 14 94 4 sL))))))) (sS 4 (sS 2 (sS 1 (sR 1298 8 84 6 sL) (sR 75 14 94 4 sL)) (sS 1 (sR 1298 0 94 6 sL) (sR 75 14 94 4 sL))) (sS 2 (sS 1 (sR 1298 0 110 6 sL) (sR 1298 0 84 5 sL)) (sS 1 (sR 1035 8 95 6 sL) (sR 75 14 94 4 sL))))) 8 (((expand 8 (((expand 9 (c4V.take 1)).drop 32).take 1)).drop 40).take 16) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c4_n34 : ANL 8 ((expand 8 (((expand 9 (c4V.take 1)).drop 32).take 1)).drop 56) :=
  snd_use (sS 2 (sS 1 (sR 1050 4 84 6 sL) (sR 1298 0 84 5 sL)) (sS 1 (sR 1027 14 115 7 (sE (sS 10 sL (sS 5 (sS 2 (sS 1 (sR 2760 1 95 3 sL) (sR 2124 0 97 3 sL)) sL) sL)))) (sE (sS 3 (sS 1 sL (sS 1 (sR 75 14 94 4 sL) sL)) (sS 1 sL (sS 1 (sR 1298 0 84 5 sL) (sR 715 14 95 3 sL))))))) 8 ((expand 8 (((expand 9 (c4V.take 1)).drop 32).take 1)).drop 56) (by decide +kernel)

theorem c4_n27 : ANL 8 (expand 8 (((expand 9 (c4V.take 1)).drop 32).take 1)) := by
  apply anl_first (expand 8 (((expand 9 (c4V.take 1)).drop 32).take 1)) 10 c4_n28
  apply anl_next (expand 8 (((expand 9 (c4V.take 1)).drop 32).take 1)) 10 13 c4_n29
  apply anl_next (expand 8 (((expand 9 (c4V.take 1)).drop 32).take 1)) 23 5 c4_n30
  apply anl_next (expand 8 (((expand 9 (c4V.take 1)).drop 32).take 1)) 28 4 c4_n31
  apply anl_next (expand 8 (((expand 9 (c4V.take 1)).drop 32).take 1)) 32 8 c4_n32
  apply anl_next (expand 8 (((expand 9 (c4V.take 1)).drop 32).take 1)) 40 16 c4_n33
  exact c4_n34

set_option maxRecDepth 100000 in
theorem c4_n26g : (((expand 9 (c4V.take 1)).drop 32).take 1).all (fun ws => !(ws == [M60])) = true := by decide +kernel

theorem c4_n26 : ANL 9 (((expand 9 (c4V.take 1)).drop 32).take 1) :=
  anl_expand (k := 7) c4_n26g c4_n27

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c4_n36 : ANL 8 (rkids (M2 ^^^ maskOf 1540 INP2P) 0 84 [63] (((expand 9 (c4V.take 1)).drop 33).take 1)) :=
  snd_use (sE (sS 17 (sS 8 (sS 4 (sS 2 (sS 1 (sR 306 0 84 4 sL) (sR 306 0 110 4 sL)) (sS 1 (sR 1607 10 110 5 sL) (sR 1862 0 110 5 sL))) (sS 2 (sS 1 (sR 1607 10 110 5 sL) (sR 1607 10 110 5 sL)) (sS 1 (sR 1604 0 110 6 sL) (sR 1607 10 110 5 sL)))) (sS 4 (sS 2 (sS 1 sL (sR 1607 10 110 5 sL)) (sS 1 (sR 1607 10 110 5 sL) (sR 1607 10 110 5 sL))) (sS 2 (sS 1 sL (sE (sS 11 sL (sS 6 (sS 2 (sS 1 sL (sR 82 0 94 4 sL)) sL) sL)))) (sS 1 sL (sS 1 sL (sR 1607 10 110 5 sL)))))) (sS 9 (sS 4 (sS 2 (sS 1 (sR 258 0 110 6 sL) (sE (sS 3 (sS 1 (sR 258 0 84 5 sL) sL) (sS 1 sL (sS 1 sL (sR 274 0 84 4 sL)))))) (sS 1 (sR 1607 10 110 5 sL) (sR 1607 10 110 5 sL))) (sS 2 (sS 1 (sR 274 0 84 4 sL) (sR 258 0 84 6 sL)) (sS 1 (sR 1607 10 110 5 sL) (sS 1 sL (sR 1799 9 110 5 sL))))) (sS 4 (sS 2 (sS 1 (sR 274 0 84 5 sL) (sR 1740 1 98 4 sL)) (sS 1 (sR 1740 1 98 4 sL) (sR 1607 10 110 5 sL))) (sS 2 (sS 1 (sR 1607 10 110 5 sL) (sR 1607 10 110 5 sL)) (sS 1 (sR 1607 10 110 5 sL) (sS 1 sL (sR 1607 10 110 5 sL)))))))) 8 (rkids (M2 ^^^ maskOf 1540 INP2P) 0 84 [63] (((expand 9 (c4V.take 1)).drop 33).take 1)) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c4_n35c : (((expand 9 (c4V.take 1)).drop 33).take 1).all (rchk (M2 ^^^ maskOf 1540 INP2P) 0 84 9 8 [63]) = true := by decide +kernel

theorem c4_n35 : ANL 9 (((expand 9 (c4V.take 1)).drop 33).take 1) :=
  anl_restrict (by decide +kernel) c4_n35c c4_n36

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c4_n37 : ANL 9 (((expand 9 (c4V.take 1)).drop 34).take 1) :=
  snd_use (sE (sS 22 (sS 11 (sS 5 (sS 2 (sS 1 (sR 3090 0 84 6 sL) (sR 3098 0 84 5 sL)) (sS 1 (sR 3082 0 94 6 sL) (sS 1 (sR 3098 0 84 5 sL) (sR 3098 0 95 5 sL)))) (sS 3 (sS 1 (sE (sS 13 (sS 6 (sS 3 sL (sS 1 sL (sS 1 (sR 3098 0 84 4 sL) (sR 1042 0 95 6 sL)))) (sS 3 (sS 1 (sR 3098 0 84 4 sL) (sS 1 (sR 3098 0 84 4 sL) (sR 3098 0 84 4 sL))) (sS 2 (sS 1 sL (sR 3098 0 84 4 sL)) (sS 1 (sR 3098 0 84 4 sL) (sR 75 14 94 4 sL))))) (sS 6 (sS 3 (sS 1 sL (sS 1 (sR 3098 0 84 4 sL) sL)) (sS 1 (sR 3098 0 84 4 sL) (sS 1 (sR 3098 0 84 4 sL) sL))) (sS 3 (sS 1 sL (sS 1 sL (sR 3098 0 84 4 sL))) (sS 2 sL (sS 1 sL (sR 3098 0 84 4 sL))))))) (sS 1 (sE (sS 3 (sS 1 (sR 3090 0 84 5 sL) (sS 1 (sR 75 14 94 4 sL) (sR 2056 0 84 6 sL))) (sS 2 (sS 1 sL (sR 1095 10 110 5 sL)) (sS 1 (sR 715 14 95 3 sL) (sR 2059 8 94 4 sL))))) sL)) (sS 1 (sR 75 14 94 4 sL) (sS 1 (sR 1298 8 84 6 sL) (sR 3354 0 84 4 sL))))) (sS 5 (sS 2 (sS 1 (sR 3098 0 84 5 sL) (sR 3098 0 84 5 sL)) (sS 1 (sR 3098 0 84 5 sL) (sS 1 (sR 3090 0 95 6 sL) (sR 3098 0 84 5 sL)))) (sS 3 (sS 1 (sE (sS 2 sL (sS 1 sL (sS 1 (sR 1298 0 84 5 sL) sL)))) (sS 1 (sR 75 14 94 4 sL) (sR 1298 0 84 6 sL))) (sS 1 (sR 3098 0 84 5 sL) (sS 1 (sR 3098 0 84 5 sL) (sR 1091 10 94 6 sL)))))) (sS 11 (sS 5 (sS 2 (sS 1 (sR 3346 0 84 5 sL) (sE (sS 16 (sS 8 (sS 4 (sS 2 (sS 1 (sR 2059 8 94 4 sL) (sR 2059 8 94 4 sL)) (sS 1 sL (sR 2059 8 94 4 sL))) (sS 2 (sS 1 sL (sR 3082 8 95 5 sL)) (sS 1 (sR 11 8 94 4 sL) (sR 2059 8 94 4 sL)))) (sS 4 (sS 2 (sS 1 (sR 2059 8 94 4 sL) (sR 2059 8 94 4 sL)) (sS 1 sL (sR 2059 8 94 4 sL))) (sS 2 (sS 1 (sR 11 8 94 4 sL) (sR 1027 8 115 6 sL)) (sS 1 (sR 2059 8 94 4 sL) (sR 2059 8 94 4 sL))))) (sS 8 (sS 4 (sS 2 (sS 1 sL (sR 3075 9 94 5 sL)) (sS 1 (sR 2699 8 95 3 sL) (sR 12 0 84 6 sL))) (sS 2 sL (sS 1 sL (sR 27 8 94 4 sL)))) (sS 4 (sS 2 sL (sS 1 (sE (sS 3 (sS 1 sL (sS 1 (sR 3082 0 115 4 sL) sL)) (sS 1 (sR 3075 8 94 4 sL) sL))) (sR 2059 8 94 4 sL))) (sS 2 (sS 1 (sR 2059 8 94 4 sL) (sR 2059 8 94 4 sL)) (sS 1 (sR 2059 8 94 4 sL) (sS 1 (sR 2059 8 94 4 sL) (sR 2059 8 94 4 sL))))))))) (sS 1 (sR 3098 0 84 5 sL) (sS 1 (sE (sS 3 (sS 1 sL (sS 1 (sR 3098 0 95 5 sL) sL)) (sS 2 (sS 1 (sR 1095 10 110 5 sL) (sR 2699 8 95 3 sL)) (sS 1 (sR 715 14 95 3 sL) sL)))) (sR 3098 0 84 5 sL)))) (sS 3 (sS 1 (sR 1298 0 84 5 sL) (sS 1 (sR 3098 0 84 5 sL) (sR 3098 0 84 5 sL))) (sS 1 (sR 3099 8 94 4 sL) (sS 1 (sR 2699 8 95 4 sL) (sE (sS 3 sL (sS 1 sL (sS 1 (sR 3099 8 94 4 sL) (sR 715 14 95 3 sL))))))))) (sS 6 (sS 3 (sS 1 (sR 1306 0 84 5 sL) (sS 1 (sR 1050 8 84 6 sL) (sE (sS 2 (sS 1 sL (sR 1298 0 84 5 sL)) (sS 1 sL (sS 1 sL (sR 75 14 94 4 sL))))))) (sS 1 (sR 3098 0 84 5 sL) (sS 1 (sR 3098 0 84 5 sL) (sR 3098 0 84 5 sL)))) (sS 3 (sS 1 (sR 3098 0 84 5 sL) (sS 1 (sR 3098 0 84 5 sL) (sR 3098 0 95 5 sL))) (sS 1 (sR 3098 0 84 5 sL) (sS 1 (sR 3098 0 84 5 sL) (sR 3098 0 84 5 sL)))))))) 9 (((expand 9 (c4V.take 1)).drop 34).take 1) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c4_n38 : ANL 9 (((expand 9 (c4V.take 1)).drop 35).take 2) :=
  snd_use (sS 1 (sE (sS 5 (sS 2 (sS 1 (sE (sS 2 sL (sS 1 (sR 3090 0 95 5 sL) sL))) (sR 3346 0 84 5 sL)) (sS 1 (sE (sS 2 (sS 1 sL (sR 1095 10 110 4 sL)) sL)) (sS 1 (sR 1095 10 110 5 sL) (sR 1095 10 110 5 sL)))) (sS 2 (sS 1 (sR 3098 0 84 5 sL) (sR 1095 10 110 5 sL)) (sS 1 (sE (sS 6 (sS 3 (sS 1 sL (sS 1 (sE (sS 3 (sS 1 sL (sS 1 sL (sR 1286 0 84 4 sL))) (sS 1 (sR 3082 0 115 4 sL) (sS 1 sL (sR 3082 0 115 4 sL))))) (sR 3075 9 94 5 sL))) (sS 1 (sR 1286 0 84 5 sL) (sS 1 (sR 3075 9 94 5 sL) (sR 2059 8 94 4 sL)))) (sS 3 (sS 1 (sE (sS 2 (sS 1 sL (sR 3082 0 115 4 sL)) (sS 1 (sR 3075 8 94 4 sL) sL))) (sS 1 (sR 2059 8 94 4 sL) (sR 15 14 115 4 sL))) (sS 2 (sS 1 sL (sR 1286 0 84 5 sL)) (sS 1 (sR 1302 0 84 4 sL) (sR 1286 0 84 5 sL)))))) (sS 1 (sR 79 14 115 4 sL) (sR 79 14 115 4 sL)))))) (sR 1607 10 110 6 sL)) 9 (((expand 9 (c4V.take 1)).drop 35).take 2) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c4_n39 : ANL 9 (((expand 9 (c4V.take 1)).drop 37).take 3) :=
  snd_use (sS 1 (sR 1286 0 84 7 (sE (sS 11 (sS 6 (sS 2 (sS 1 (sR 1350 4 132 5 sL) (sR 1351 10 110 4 sL)) (sS 1 sL (sS 2 sL (sR 1319 9 110 3 sL)))) sL) (sS 5 sL (sS 2 sL (sS 1 sL (sS 1 (sR 1351 10 110 4 sL) (sR 1351 10 110 4 sL)))))))) (sS 1 (sR 3098 0 84 5 sL) (sR 1095 10 110 5 sL))) 9 (((expand 9 (c4V.take 1)).drop 37).take 3) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c4_n40 : ANL 9 (((expand 9 (c4V.take 1)).drop 40).take 3) :=
  snd_use (sS 1 (sR 1027 14 110 8 (sE (sS 15 (sS 7 (sS 3 (sS 1 sL (sS 1 (sR 1035 8 94 6 sL) sL)) (sS 2 (sS 1 (sR 1035 8 94 6 sL) (sR 2304 8 94 6 sL)) (sS 1 (sE (sS 8 (sS 4 (sS 2 sL (sS 1 sL (sR 4 0 84 4 sL))) sL) sL)) (sR 1035 8 94 6 sL)))) (sS 4 (sS 2 sL (sS 1 (sR 256 0 84 6 sL) (sR 3083 8 140 5 sL))) (sS 2 (sS 1 sL (sR 68 0 97 5 sL)) (sS 1 (sE (sS 9 (sS 4 (sS 2 (sS 1 sL (sR 3984 8 84 3 sL)) sL) (sS 2 (sS 1 sL (sR 3784 1 95 3 sL)) (sS 1 sL (sS 1 (sR 3984 8 84 3 sL) sL)))) (sS 4 (sS 2 sL (sS 1 sL (sR 1098 0 94 4 sL))) (sS 2 sL (sS 1 sL (sS 1 sL (sR 3984 8 84 3 sL))))))) (sE (sS 2 (sS 1 sL (sR 1098 0 94 4 sL)) sL)))))) (sS 8 (sS 4 (sS 2 (sS 1 sL (sR 2048 11 115 7 sL)) (sS 1 (sR 580 0 97 6 sL) (sE (sS 2 sL (sS 1 sL (sR 3984 8 84 3 sL)))))) (sS 2 (sS 1 sL (sR 3099 8 95 4 sL)) (sS 1 (sR 3099 8 94 4 sL) (sR 1738 1 95 4 sL)))) (sS 4 (sS 2 (sS 1 (sR 1102 0 115 4 sL) sL) sL) (sS 2 (sS 1 (sR 1035 8 94 6 sL) (sR 1035 8 94 6 sL)) (sS 1 (sR 1035 8 94 6 sL) (sR 1035 8 94 6 sL)))))))) (sS 1 (sE (sS 5 (sS 2 (sS 1 (sE (sS 3 (sS 1 (sR 64 0 110 6 sL) (sS 1 (sR 4 0 84 6 sL) (sR 3098 0 84 4 sL))) (sS 1 sL (sS 1 sL (sR 1351 10 110 4 sL))))) (sR 3098 0 95 5 sL)) (sS 1 (sR 310 0 110 4 sL) (sS 1 (sR 1091 10 110 6 sL) (sE (sS 2 (sS 1 sL (sR 68 0 97 5 sL)) (sS 1 (sR 75 14 94 4 sL) (sR 1031 9 110 5 sL))))))) (sS 3 (sS 1 (sR 1286 0 131 6 sL) (sS 1 (sR 75 14 94 4 sL) (sR 1031 9 110 6 sL))) (sS 1 (sR 1351 10 110 4 sL) (sS 1 (sR 3099 8 94 4 sL) (sR 3099 8 94 4 sL)))))) (sR 3098 0 84 5 sL))) 9 (((expand 9 (c4V.take 1)).drop 40).take 3) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c4_n43 : ANL 8 ((expand 8 (((expand 9 (c4V.take 1)).drop 43).take 1)).take 14) :=
  snd_use (sS 7 (sS 3 (sS 1 (sR 3090 0 95 6 sL) (sS 1 (sR 3090 8 95 6 sL) (sR 1095 10 110 4 sL))) (sS 2 (sS 1 (sR 1095 10 110 4 sL) (sR 1028 0 84 7 sL)) (sS 1 (sR 1028 9 84 7 sL) sL))) (sS 3 (sS 1 (sR 3074 9 94 7 sL) (sS 1 (sR 3090 0 95 6 sL) (sE (sS 4 (sS 2 (sS 1 (sR 3354 0 84 4 sL) (sR 3090 0 84 5 sL)) (sS 1 (sR 1042 1 84 6 sL) (sR 3203 8 140 5 sL))) (sS 2 (sS 1 sL (sE (sS 2 (sS 1 sL (sR 1338 0 84 3 sL)) sL))) (sS 1 (sR 1127 10 110 3 sL) (sS 1 (sR 1127 10 110 3 sL) sL))))))) (sS 2 (sS 1 (sR 1095 10 110 4 sL) (sR 4 0 140 7 (sE (sS 10 (sS 6 sL (sS 2 sL (sS 1 sL (sR 1046 0 84 4 sL)))) sL)))) (sS 1 (sR 1095 10 110 4 sL) (sR 1095 10 110 4 sL))))) 8 ((expand 8 (((expand 9 (c4V.take 1)).drop 43).take 1)).take 14) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c4_n44 : ANL 8 (((expand 8 (((expand 9 (c4V.take 1)).drop 43).take 1)).drop 14).take 12) :=
  snd_use (sS 6 (sS 3 (sS 1 (sR 1042 1 95 7 sL) (sS 1 (sE (sS 3 (sS 1 (sR 3074 0 94 6 sL) (sS 1 (sR 16 0 84 7 sL) sL)) (sS 1 (sR 3354 0 84 4 sL) (sS 1 (sR 79 14 115 4 sL) sL)))) (sR 1095 10 110 4 sL))) (sS 1 (sR 1028 0 84 7 (sE (sS 11 sL (sS 5 (sS 2 (sS 1 sL (sR 82 0 94 4 sL)) sL) sL)))) (sS 1 (sE (sS 2 (sS 1 (sR 68 0 97 5 sL) sL) sL)) (sR 1091 10 114 6 sL)))) (sS 3 (sS 1 (sR 3090 0 95 6 sL) (sS 1 (sE (sS 4 (sS 2 (sS 1 (sR 3354 0 84 4 sL) (sR 68 0 97 5 sL)) sL) (sS 2 (sS 1 sL (sR 1127 10 110 3 sL)) (sS 1 (sR 1127 10 110 3 sL) (sR 4 0 84 6 sL))))) (sR 1095 10 110 4 sL))) (sS 1 (sR 1095 10 110 4 sL) (sS 1 (sR 1095 10 110 4 sL) (sE (sS 20 (sS 10 (sS 5 (sS 2 (sS 1 (sR 75 14 94 4 sL) (sR 1042 0 94 6 sL)) (sS 1 (sR 1042 0 94 6 sL) sL)) (sS 2 (sS 1 (sR 1298 0 110 6 sL) (sE (sS 2 (sS 1 sL (sR 1338 0 84 3 sL)) sL))) (sS 1 (sR 75 14 94 4 sL) (sS 1 sL (sR 75 14 94 4 sL))))) (sS 5 (sS 2 (sS 1 (sR 75 14 94 4 sL) (sR 3090 0 95 6 sL)) (sS 1 sL (sS 1 (sR 1298 0 84 5 sL) (sR 1298 0 110 6 sL)))) (sS 2 (sS 1 sL (sR 75 14 94 4 sL)) (sS 1 (sR 1042 0 94 6 sL) sL)))) (sS 10 (sS 5 (sS 2 (sS 1 (sE (sS 6 sL (sS 4 (sS 1 sL (sS 2 sL (sR 715 14 95 3 sL))) sL))) sL) (sS 1 (sR 75 14 94 4 sL) (sS 1 (sR 1298 0 110 6 sL) sL))) (sS 2 (sS 1 sL (sR 1298 0 84 5 sL)) (sS 1 sL (sS 1 (sR 75 14 94 4 sL) (sE (sS 3 (sS 1 sL (sS 1 sL (sR 715 14 95 3 sL))) sL)))))) (sS 5 (sS 2 (sS 1 (sR 324 0 97 6 sL) (sR 75 14 94 4 sL)) (sS 1 (sR 1298 0 94 6 sL) (sS 1 sL (sR 1298 0 110 6 sL)))) (sS 2 (sS 1 (sR 1298 0 84 5 sL) (sR 1027 8 115 6 sL)) (sS 1 (sR 75 14 94 4 sL) (sS 1 (sR 1027 8 115 6 sL) sL))))))))))) 8 (((expand 8 (((expand 9 (c4V.take 1)).drop 43).take 1)).drop 14).take 12) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c4_n45 : ANL 8 (((expand 8 (((expand 9 (c4V.take 1)).drop 43).take 1)).drop 26).take 18) :=
  snd_use (sS 9 (sS 4 (sS 2 (sS 1 (sR 1028 0 84 7 (sE (sS 11 sL (sS 5 (sS 2 (sS 1 sL (sR 82 0 94 4 sL)) sL) sL)))) (sR 3090 0 95 6 sL)) (sS 1 (sE (sS 2 (sS 1 sL (sR 1095 10 110 4 sL)) sL)) (sR 3090 0 84 5 sL))) (sS 2 (sS 1 (sR 3090 0 95 6 sL) (sE (sS 3 (sS 1 (sR 3090 0 84 5 sL) (sS 1 (sR 3090 0 84 5 sL) (sR 3338 0 140 5 sL))) (sS 2 (sS 1 sL (sR 2699 8 95 4 sL)) (sS 1 sL (sR 1095 10 110 4 sL)))))) (sS 1 (sR 1095 10 110 4 sL) (sS 1 (sR 3090 0 95 6 sL) sL)))) (sS 4 (sS 2 (sS 1 (sR 3090 0 84 5 sL) (sR 3090 0 95 6 sL)) (sS 1 sL (sR 1095 10 110 4 sL))) (sS 2 (sS 1 (sR 3090 0 95 6 sL) (sR 1284 10 84 7 sL)) (sS 1 sL (sS 1 (sR 3090 0 84 5 sL) (sR 3090 0 84 5 sL)))))) 8 (((expand 8 (((expand 9 (c4V.take 1)).drop 43).take 1)).drop 26).take 18) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c4_n46 : ANL 8 ((expand 8 (((expand 9 (c4V.take 1)).drop 43).take 1)).drop 44) :=
  snd_use (sS 7 (sS 3 (sS 1 (sR 1031 9 132 6 sL) (sS 1 (sR 3090 0 95 6 sL) (sE (sS 2 sL (sS 1 (sR 79 14 115 4 sL) (sR 1031 9 110 5 sL)))))) (sS 2 (sS 1 (sR 324 0 97 6 sL) (sR 1095 10 110 4 sL)) (sS 1 (sR 1027 9 114 7 sL) (sR 1095 10 110 4 sL)))) (sS 4 (sS 2 (sS 1 (sR 3090 9 84 6 sL) (sE (sS 2 sL (sS 1 sL (sS 1 sL (sR 1095 10 110 4 sL)))))) (sS 1 (sR 3090 0 95 6 sL) (sR 3090 0 84 5 sL))) (sS 2 (sS 1 (sR 1027 9 147 7 (sE (sS 8 (sS 4 (sS 2 (sS 1 (sR 1095 10 110 4 sL) (sR 1095 10 110 4 sL)) sL) (sS 2 (sS 1 (sR 1095 10 110 4 sL) sL) (sS 1 (sR 4 0 84 4 sL) sL))) sL))) (sR 1095 10 110 4 sL)) (sS 1 (sR 3090 0 95 6 sL) (sR 3090 0 84 5 sL))))) 8 ((expand 8 (((expand 9 (c4V.take 1)).drop 43).take 1)).drop 44) (by decide +kernel)

theorem c4_n42 : ANL 8 (expand 8 (((expand 9 (c4V.take 1)).drop 43).take 1)) := by
  apply anl_first (expand 8 (((expand 9 (c4V.take 1)).drop 43).take 1)) 14 c4_n43
  apply anl_next (expand 8 (((expand 9 (c4V.take 1)).drop 43).take 1)) 14 12 c4_n44
  apply anl_next (expand 8 (((expand 9 (c4V.take 1)).drop 43).take 1)) 26 18 c4_n45
  exact c4_n46

set_option maxRecDepth 100000 in
theorem c4_n41g : (((expand 9 (c4V.take 1)).drop 43).take 1).all (fun ws => !(ws == [M60])) = true := by decide +kernel

theorem c4_n41 : ANL 9 (((expand 9 (c4V.take 1)).drop 43).take 1) :=
  anl_expand (k := 7) c4_n41g c4_n42

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c4_n47 : ANL 9 (((expand 9 (c4V.take 1)).drop 44).take 1) :=
  snd_use (sE (sS 22 (sS 11 (sS 5 (sS 2 (sS 1 (sR 68 1 132 6 sL) (sR 11 8 94 6 sL)) (sS 1 (sR 3098 0 84 5 sL) (sS 1 (sR 3354 0 84 4 sL) (sR 3354 0 84 4 sL)))) (sS 3 (sS 1 (sR 1042 4 110 7 sL) (sS 1 (sR 11 8 94 6 sL) (sE (sS 1 sL (sS 1 (sR 72 0 94 5 sL) sL))))) (sS 1 (sR 3082 0 94 6 sL) (sS 1 (sR 3098 0 84 5 sL) (sR 3098 0 95 5 sL))))) (sS 5 (sS 2 (sS 1 (sR 11 8 94 6 sL) (sR 3098 0 84 5 sL)) (sS 1 (sE (sS 3 (sS 1 sL (sS 1 (sR 3354 0 84 4 sL) (sR 68 0 97 5 sL))) (sS 2 (sS 1 (sR 1091 10 110 5 sL) sL) (sS 1 (sR 1095 10 110 4 sL) (sR 1031 9 110 5 sL))))) (sS 1 (sR 1095 10 110 5 sL) (sR 3098 0 84 5 sL)))) (sS 3 (sS 1 (sR 1095 10 110 4 sL) (sS 1 (sR 3090 0 95 6 sL) (sR 3098 0 84 5 sL))) (sS 1 (sE (sS 2 (sS 1 sL (sR 68 0 97 5 sL)) (sS 1 (sR 75 14 94 4 sL) (sR 1031 9 110 5 sL)))) (sS 1 (sR 3090 0 84 5 sL) (sR 3098 0 84 5 sL)))))) (sS 11 (sS 5 (sS 2 (sS 1 (sR 3098 0 84 5 sL) (sR 11 8 94 6 sL)) (sS 1 (sR 3098 0 84 5 sL) (sS 1 (sR 1050 0 95 6 sL) (sE (sS 3 (sS 1 (sR 68 0 97 5 sL) (sS 1 (sR 68 0 97 5 sL) sL)) (sS 1 sL (sS 1 (sR 75 14 94 4 sL) (sR 1031 9 110 5 sL)))))))) (sS 3 (sS 1 (sR 3098 0 84 5 sL) (sS 1 (sR 3098 0 84 5 sL) (sR 2699 8 95 4 sL))) (sS 1 (sR 3099 8 94 4 sL) (sS 1 (sR 79 14 115 4 sL) (sR 1028 14 110 7 sL))))) (sS 5 (sS 2 (sS 1 (sR 3098 0 84 5 sL) (sE (sS 3 (sS 1 (sR 68 0 97 5 sL) (sS 1 sL (sR 3098 0 95 5 sL))) (sS 2 (sS 1 (sR 1095 10 110 4 sL) (sR 1031 9 110 5 sL)) (sS 1 (sR 75 14 94 4 sL) (sR 2699 8 95 3 sL)))))) (sS 1 (sR 11 8 94 6 sL) (sS 1 (sR 1306 0 84 5 sL) (sR 3098 0 84 5 sL)))) (sS 3 (sS 1 (sR 3098 0 84 5 sL) (sS 1 (sR 3098 0 84 5 sL) (sR 3098 0 84 5 sL))) (sS 1 (sR 3098 0 84 5 sL) (sS 1 (sR 3098 0 95 5 sL) (sR 3098 0 84 5 sL)))))))) 9 (((expand 9 (c4V.take 1)).drop 44).take 1) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c4_n48 : ANL 9 (((expand 9 (c4V.take 1)).drop 45).take 3) :=
  snd_use (sS 1 (sR 1794 8 110 8 (sE (sS 16 (sS 8 (sS 4 (sS 2 (sS 1 (sR 3858 0 84 5 sL) (sR 3858 0 94 5 sL)) (sS 1 (sR 1814 0 84 5 sL) (sR 1814 0 110 5 sL))) (sS 2 (sS 1 sL (sR 1862 0 110 5 sL)) (sS 1 (sR 1798 0 84 6 sL) sL))) (sS 4 (sS 2 (sS 1 (sR 3858 0 84 5 sL) sL) sL) (sS 2 (sS 1 (sR 1798 0 84 6 sL) (sR 16 0 84 6 sL)) sL))) (sS 8 (sS 4 (sS 2 (sS 1 (sR 1862 0 110 5 sL) (sR 1862 0 116 5 sL)) (sS 1 sL (sR 16 0 114 6 sL))) (sS 2 (sS 1 (sR 1798 0 84 6 sL) sL) (sS 1 sL (sR 16 0 89 6 sL)))) (sS 4 (sS 2 sL (sS 1 (sE (sS 2 (sS 1 (sR 1806 0 84 4 sL) sL) (sS 1 (sR 17 5 114 4 sL) (sS 1 sL (sR 1814 0 84 4 sL))))) (sR 1862 0 110 5 sL))) (sS 2 (sS 1 sL (sR 3858 0 84 5 sL)) sL)))))) (sS 1 (sE (sS 4 (sS 2 (sS 1 (sR 310 0 110 4 sL) (sE (sS 2 sL (sS 1 (sR 72 0 94 5 sL) sL)))) (sS 1 (sR 310 0 110 4 sL) (sR 324 0 97 5 sL))) (sS 2 (sS 1 (sR 1286 0 110 6 sL) (sE (sS 4 (sS 2 (sS 1 (sR 1298 0 84 5 sL) (sR 72 0 94 5 sL)) (sS 1 (sR 1298 0 84 5 sL) (sR 75 14 94 4 sL))) (sS 2 (sS 1 (sR 1299 8 94 4 sL) (sR 2699 8 95 4 sL)) sL)))) (sS 1 (sR 2699 8 95 4 sL) (sS 1 (sR 2699 8 95 4 sL) sL))))) (sR 3098 0 84 5 sL))) 9 (((expand 9 (c4V.take 1)).drop 45).take 3) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c4_n49 : ANL 9 (((expand 9 (c4V.take 1)).drop 48).take 3) :=
  snd_use (sS 1 (sR 1042 9 95 8 (sE (sS 16 (sS 8 (sS 4 (sS 2 (sS 1 (sR 3354 0 84 4 sL) (sR 3354 0 84 4 sL)) (sS 1 (sR 3082 0 95 5 sL) (sE (sS 10 (sS 5 (sS 2 sL (sS 2 sL (sR 1046 0 84 4 sL))) sL) sL)))) (sS 2 sL (sS 1 sL (sR 310 0 84 4 sL)))) (sS 4 (sS 2 (sS 1 (sR 1302 0 84 4 sL) (sR 1298 0 114 6 sL)) (sS 1 (sR 3082 0 84 5 sL) (sR 1298 0 84 6 sL))) (sS 2 (sS 1 (sR 1298 10 84 6 sL) (sR 3082 0 84 5 sL)) (sS 1 (sR 3346 0 84 5 sL) (sR 3082 0 84 5 sL))))) (sS 8 (sS 4 (sS 2 (sS 1 (sR 2699 8 95 3 sL) (sR 2699 8 95 3 sL)) (sS 1 (sR 1302 0 110 5 sL) (sR 3082 0 84 5 sL))) (sS 2 (sS 1 (sR 3082 0 84 5 sL) sL) (sS 1 (sR 3082 0 84 5 sL) (sR 2048 0 84 6 sL)))) (sS 4 (sS 2 (sS 1 sL (sR 3082 0 84 5 sL)) (sS 1 (sR 3082 0 84 5 sL) (sR 3082 0 84 5 sL))) (sS 2 (sS 1 (sR 3082 0 95 5 sL) sL) (sS 1 (sR 3082 0 84 5 sL) (sR 3082 0 84 5 sL)))))))) (sS 1 (sR 3098 0 84 5 sL) (sR 1095 10 110 5 sL))) 9 (((expand 9 (c4V.take 1)).drop 48).take 3) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c4_n52 : ANL 8 ((expand 8 (((expand 9 (c4V.take 1)).drop 51).take 1)).take 8) :=
  snd_use (sS 4 (sS 2 (sS 1 (sR 3082 8 95 6 sL) (sR 1286 0 84 6 sL)) (sS 1 (sR 1031 9 110 5 sL) (sR 1286 0 116 6 sL))) (sS 2 (sS 1 (sR 1286 0 116 6 sL) (sR 2059 8 94 4 sL)) (sS 1 (sR 2059 8 94 4 sL) (sE (sS 20 (sS 10 (sS 5 (sS 2 (sS 1 (sR 260 0 110 6 sL) sL) (sS 1 (sE (sS 2 (sS 1 sL (sR 1319 9 110 3 sL)) sL)) (sS 1 (sR 260 0 84 5 sL) (sR 260 0 110 6 sL)))) (sS 2 (sS 1 sL (sR 260 0 84 5 sL)) (sS 1 sL (sS 1 (sR 2059 8 94 4 sL) (sR 260 0 110 6 sL))))) (sS 5 (sS 2 sL (sS 1 (sR 2059 8 94 4 sL) (sS 1 (sR 4 0 84 6 sL) (sR 4 0 84 6 sL)))) (sS 2 (sS 1 sL (sR 2059 8 94 4 sL)) (sS 1 (sR 68 0 110 6 sL) (sS 1 sL (sR 2059 8 94 4 sL)))))) (sS 10 (sS 5 (sS 2 (sS 1 sL (sR 2059 8 94 4 sL)) sL) (sS 2 (sS 1 (sR 2059 8 94 4 sL) (sR 1035 8 132 6 sL)) (sS 1 sL (sS 1 (sR 2059 8 94 4 sL) sL)))) (sS 5 (sS 2 (sS 1 (sR 260 0 110 6 sL) (sR 260 0 84 5 sL)) (sS 1 (sR 324 0 110 6 sL) (sS 1 (sR 2059 8 94 4 sL) (sR 260 0 84 6 sL)))) (sS 2 (sS 1 sL (sR 520 0 95 6 sL)) (sS 1 sL (sS 1 (sR 1032 0 94 6 sL) (sR 2059 8 94 4 sL))))))))))) 8 ((expand 8 (((expand 9 (c4V.take 1)).drop 51).take 1)).take 8) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c4_n53 : ANL 8 (((expand 8 (((expand 9 (c4V.take 1)).drop 51).take 1)).drop 8).take 9) :=
  snd_use (sS 4 (sS 2 (sS 1 (sR 1031 9 110 6 sL) (sR 1286 0 84 6 sL)) (sS 1 (sE (sS 4 (sS 2 (sS 1 (sR 1286 0 84 5 sL) (sR 2059 8 94 4 sL)) (sS 1 (sR 1294 0 84 4 sL) sL)) (sS 2 (sS 1 (sR 1031 9 110 5 sL) (sR 1286 0 84 5 sL)) (sS 1 (sR 715 14 95 4 sL) sL)))) (sR 2059 8 94 4 sL))) (sS 2 (sS 1 (sE (sS 13 (sS 6 (sS 3 (sS 1 (sR 1286 0 110 5 sL) (sS 1 (sR 3082 8 95 5 sL) (sR 1286 0 110 5 sL))) (sS 1 (sR 1286 0 110 5 sL) (sS 1 (sR 3370 0 84 3 sL) (sE (sS 11 (sS 5 (sS 2 sL (sS 1 sL (sS 1 sL (sR 1282 0 84 5 sL)))) sL) (sS 5 (sS 2 (sS 1 sL (sR 1282 0 84 5 sL)) sL) sL)))))) (sS 3 (sS 1 (sR 1286 0 110 5 sL) (sS 1 (sR 3082 8 95 5 sL) (sE (sS 3 (sS 1 sL (sS 1 sL (sR 1286 0 84 4 sL))) (sS 1 (sR 3082 0 115 4 sL) (sS 1 sL (sR 3082 0 115 4 sL))))))) (sS 2 (sS 1 (sR 3082 8 95 5 sL) sL) (sS 1 (sR 1286 0 110 5 sL) (sR 1318 0 84 4 sL))))) (sS 7 (sS 3 (sS 1 (sR 3082 8 95 5 sL) (sS 1 (sR 3082 0 95 5 sL) sL)) (sS 2 sL (sS 1 sL (sR 12 0 84 5 sL)))) (sS 3 (sS 1 (sR 3082 8 95 5 sL) (sS 1 sL (sR 1350 0 110 5 sL))) (sS 2 (sS 1 (sR 3098 0 95 5 sL) sL) (sS 1 (sR 3082 8 94 5 sL) sL)))))) (sE (sS 2 (sS 1 sL (sR 2 0 84 7 sL)) (sS 1 sL (sR 2699 8 95 3 sL))))) (sS 1 (sR 2059 8 94 4 sL) (sS 1 (sR 1286 0 84 6 sL) (sR 2059 8 94 4 sL))))) 8 (((expand 8 (((expand 9 (c4V.take 1)).drop 51).take 1)).drop 8).take 9) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c4_n54 : ANL 8 (((expand 8 (((expand 9 (c4V.take 1)).drop 51).take 1)).drop 17).take 9) :=
  snd_use (sS 4 (sS 2 (sS 1 (sR 1286 0 84 6 sL) (sR 1027 8 110 7 sL)) (sS 1 (sE (sS 4 (sS 2 (sS 1 (sR 1286 0 84 5 sL) (sR 3338 0 84 4 sL)) (sS 1 (sR 3338 0 84 4 sL) (sE (sS 2 (sS 1 sL (sR 1319 9 110 3 sL)) sL)))) (sS 2 (sS 1 (sR 1031 9 110 5 sL) (sR 1319 9 110 3 sL)) (sS 1 (sR 2059 8 94 4 sL) (sS 1 sL (sR 2059 8 94 4 sL)))))) (sR 1286 0 84 5 sL))) (sS 2 (sS 1 (sR 1286 0 84 6 sL) (sR 1286 0 84 5 sL)) (sS 1 (sR 1286 0 84 5 sL) (sS 1 (sR 1027 8 115 7 (sS 1 (sR 1031 9 110 6 sL) (sE (sS 3 sL (sS 1 sL (sS 1 sL (sR 1031 9 110 5 sL))))))) (sR 2059 8 94 4 sL))))) 8 (((expand 8 (((expand 9 (c4V.take 1)).drop 51).take 1)).drop 17).take 9) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c4_n55 : ANL 8 (((expand 8 (((expand 9 (c4V.take 1)).drop 51).take 1)).drop 26).take 2) :=
  snd_use (sS 1 (sE (sS 20 (sS 10 (sS 5 (sS 2 (sS 1 (sR 1282 0 94 6 sL) (sR 1282 0 94 6 sL)) (sS 1 (sR 11 8 94 4 sL) (sS 1 (sR 11 8 94 4 sL) (sR 1027 8 115 6 sL)))) (sS 2 (sS 1 (sR 1282 0 84 6 sL) sL) (sS 1 (sR 11 8 94 4 sL) (sS 1 (sE (sS 11 (sS 5 (sS 2 sL (sS 1 sL (sS 1 sL (sR 1282 0 84 5 sL)))) sL) (sS 5 (sS 2 (sS 1 sL (sR 1282 0 84 5 sL)) sL) sL))) sL)))) (sS 5 (sS 2 (sS 1 (sR 11 8 94 4 sL) (sR 24 0 132 6 sL)) (sS 1 sL (sS 1 (sR 11 8 94 4 sL) (sR 2056 0 95 6 sL)))) (sS 2 (sS 1 (sR 1282 0 84 6 sL) sL) (sS 1 (sR 11 8 94 4 sL) (sS 1 (sR 1027 8 132 6 sL) sL))))) (sS 10 (sS 5 (sS 2 (sS 1 (sR 11 8 94 4 sL) (sE (sS 11 (sS 5 (sS 2 sL (sS 1 (sR 1282 0 84 5 sL) sL)) sL) (sS 5 (sS 2 (sS 1 sL (sR 1282 0 94 5 sL)) sL) sL)))) (sS 1 sL (sS 1 (sR 1282 0 84 5 sL) (sR 1027 8 110 6 sL)))) (sS 2 (sS 1 (sE (sS 2 sL (sS 1 sL (sR 2699 8 95 3 sL)))) (sR 1282 0 84 5 sL)) (sS 1 (sR 2056 0 84 6 sL) sL))) (sS 5 (sS 2 (sS 1 (sR 1282 0 132 6 sL) (sR 1282 0 84 6 sL)) (sS 1 (sR 11 8 94 4 sL) (sS 1 (sR 1282 0 94 6 sL) (sR 11 8 94 4 sL)))) (sS 3 (sS 1 (sR 1031 9 110 6 sL) (sS 1 (sR 1282 0 84 5 sL) (sR 2056 8 95 6 sL))) (sS 1 sL (sS 1 (sR 1027 8 115 6 sL) sL))))))) (sR 1286 0 84 6 sL)) 8 (((expand 8 (((expand 9 (c4V.take 1)).drop 51).take 1)).drop 26).take 2) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c4_n56 : ANL 8 (((expand 8 (((expand 9 (c4V.take 1)).drop 51).take 1)).drop 28).take 10) :=
  snd_use (sS 5 (sS 2 (sS 1 (sE (sS 16 (sS 8 (sS 4 (sS 2 (sS 1 (sR 2059 8 94 4 sL) (sR 2059 8 94 4 sL)) (sS 1 sL (sR 2059 8 94 4 sL))) (sS 2 (sS 1 sL (sR 3082 8 95 5 sL)) (sS 1 (sR 11 8 94 4 sL) (sR 2059 8 94 4 sL)))) (sS 4 (sS 2 (sS 1 (sR 2059 8 94 4 sL) (sR 2059 8 94 4 sL)) (sS 1 sL (sR 2059 8 94 4 sL))) (sS 2 (sS 1 (sR 11 8 94 4 sL) (sR 1027 8 115 6 sL)) (sS 1 (sR 2059 8 94 4 sL) (sR 2059 8 94 4 sL))))) (sS 8 (sS 4 (sS 2 (sS 1 sL (sR 3075 9 94 5 sL)) (sS 1 (sR 2699 8 95 3 sL) (sR 12 0 84 6 sL))) (sS 2 sL (sS 1 sL (sR 27 8 94 4 sL)))) (sS 4 (sS 2 sL (sS 1 (sE (sS 3 (sS 1 sL (sS 1 (sR 3082 0 115 4 sL) sL)) (sS 1 (sR 3075 8 94 4 sL) sL))) (sR 2059 8 94 4 sL))) (sS 2 (sS 1 (sR 2059 8 94 4 sL) (sR 2059 8 94 4 sL)) (sS 1 (sR 2059 8 94 4 sL) (sS 1 (sR 2059 8 94 4 sL) (sR 2059 8 94 4 sL)))))))) (sE (sS 6 (sS 3 (sS 1 sL (sS 1 (sE (sS 3 (sS 1 sL (sS 1 sL (sR 1286 0 84 4 sL))) (sS 1 (sR 3082 0 115 4 sL) (sS 1 sL (sR 3082 0 115 4 sL))))) (sR 3075 9 94 5 sL))) (sS 1 (sR 1286 0 84 5 sL) (sS 1 (sR 3075 9 94 5 sL) (sR 2059 8 94 4 sL)))) (sS 3 (sS 1 (sE (sS 2 (sS 1 sL (sR 3082 0 115 4 sL)) (sS 1 (sR 3075 8 94 4 sL) sL))) (sS 1 (sR 2059 8 94 4 sL) (sR 15 14 115 4 sL))) (sS 2 (sS 1 sL (sR 1286 0 84 5 sL)) (sS 1 (sR 1302 0 84 4 sL) (sR 1286 0 84 5 sL))))))) (sS 1 (sR 2059 8 94 4 sL) (sS 1 (sR 1028 14 110 7 sL) (sR 1286 0 84 6 sL)))) (sS 2 (sS 1 sL (sR 2059 8 94 4 sL)) (sS 1 (sR 1607 10 110 6 sL) (sS 1 (sR 1286 14 110 6 sL) (sR 2059 8 94 4 sL))))) 8 (((expand 8 (((expand 9 (c4V.take 1)).drop 51).take 1)).drop 28).take 10) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c4_n57 : ANL 8 (((expand 8 (((expand 9 (c4V.take 1)).drop 51).take 1)).drop 38).take 16) :=
  snd_use (sS 8 (sS 4 (sS 2 (sS 1 (sR 1027 8 115 7 (sE (sS 9 (sS 4 sL (sS 2 (sS 1 sL (sR 2048 0 94 5 sL)) sL)) sL))) (sR 2059 8 94 4 sL)) (sS 1 (sR 1286 0 84 5 sL) (sR 1027 8 95 7 (sE (sS 8 (sS 4 sL (sS 2 sL (sS 1 (sR 2696 1 84 3 sL) (sR 2696 1 84 3 sL)))) sL))))) (sS 2 (sS 1 (sE (sS 2 sL (sS 1 (sR 2059 8 94 4 sL) (sE (sS 2 sL (sS 1 sL (sR 2699 8 95 3 sL))))))) (sR 1035 8 132 6 sL)) (sS 1 (sR 12 0 84 6 sL) sL))) (sS 4 (sS 2 (sS 1 (sR 2059 8 94 4 sL) (sR 1286 14 116 6 sL)) (sS 1 (sR 1286 0 84 6 sL) (sR 2059 8 94 4 sL))) (sS 2 (sS 1 (sR 1286 0 84 6 sL) (sR 1286 0 84 5 sL)) (sS 1 (sR 1286 14 110 6 sL) (sR 2059 8 94 4 sL))))) 8 (((expand 8 (((expand 9 (c4V.take 1)).drop 51).take 1)).drop 38).take 16) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c4_n58 : ANL 8 ((expand 8 (((expand 9 (c4V.take 1)).drop 51).take 1)).drop 54) :=
  snd_use (sS 3 (sS 1 (sR 1031 9 110 6 sL) (sS 1 (sR 1286 0 84 5 sL) (sR 520 8 84 7 (sE (sS 10 (sS 5 sL (sS 2 sL (sS 1 (sR 2755 11 95 3 sL) sL))) (sS 5 (sS 2 (sS 1 sL (sR 3666 0 95 4 sL)) sL) sL)))))) (sS 1 (sE (sS 3 (sS 1 sL (sS 1 sL (sR 2059 8 94 4 sL))) (sS 1 sL (sS 1 (sR 2699 8 95 3 sL) (sR 260 0 84 5 sL))))) (sS 1 (sR 11 8 94 6 sL) (sR 2059 8 94 4 sL)))) 8 ((expand 8 (((expand 9 (c4V.take 1)).drop 51).take 1)).drop 54) (by decide +kernel)

theorem c4_n51 : ANL 8 (expand 8 (((expand 9 (c4V.take 1)).drop 51).take 1)) := by
  apply anl_first (expand 8 (((expand 9 (c4V.take 1)).drop 51).take 1)) 8 c4_n52
  apply anl_next (expand 8 (((expand 9 (c4V.take 1)).drop 51).take 1)) 8 9 c4_n53
  apply anl_next (expand 8 (((expand 9 (c4V.take 1)).drop 51).take 1)) 17 9 c4_n54
  apply anl_next (expand 8 (((expand 9 (c4V.take 1)).drop 51).take 1)) 26 2 c4_n55
  apply anl_next (expand 8 (((expand 9 (c4V.take 1)).drop 51).take 1)) 28 10 c4_n56
  apply anl_next (expand 8 (((expand 9 (c4V.take 1)).drop 51).take 1)) 38 16 c4_n57
  exact c4_n58

set_option maxRecDepth 100000 in
theorem c4_n50g : (((expand 9 (c4V.take 1)).drop 51).take 1).all (fun ws => !(ws == [M60])) = true := by decide +kernel

theorem c4_n50 : ANL 9 (((expand 9 (c4V.take 1)).drop 51).take 1) :=
  anl_expand (k := 7) c4_n50g c4_n51

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c4_n60 : ANL 8 (rkids (M2 ^^^ maskOf 1042 INP2P) 4 110 [63] (((expand 9 (c4V.take 1)).drop 52).take 1)) :=
  snd_use (sE (sS 17 (sS 8 (sS 4 (sS 2 (sS 1 (sR 3354 0 84 4 sL) (sR 3354 0 84 4 sL)) (sS 1 (sR 292 0 84 4 sL) (sR 292 0 89 4 sL))) (sS 2 (sS 1 (sE (sS 11 (sS 7 sL (sS 2 (sS 1 (sR 3078 0 84 4 sL) sL) sL)) sL)) sL) (sS 1 sL (sR 3098 0 95 5 sL)))) (sS 4 (sS 2 (sS 1 sL (sR 3346 0 84 5 sL)) (sS 1 (sR 3098 0 84 5 sL) (sR 3098 0 84 5 sL))) (sS 2 (sS 1 (sR 260 0 84 4 sL) (sR 256 0 84 6 sL)) (sS 1 (sR 2304 0 84 6 sL) (sS 1 (sE (sS 3 (sS 1 sL (sS 1 (sR 260 0 84 4 sL) (sR 256 0 84 5 sL))) sL)) (sR 3098 0 84 5 sL)))))) (sS 9 (sS 4 (sS 2 (sS 1 (sR 3090 0 95 6 sL) (sR 3098 0 84 5 sL)) (sS 1 sL (sR 3098 0 84 5 sL))) (sS 2 (sS 1 (sR 3098 0 84 5 sL) (sR 3098 0 84 5 sL)) (sS 1 (sR 3099 8 95 4 sL) (sS 1 (sR 3099 8 94 4 sL) sL)))) (sS 4 (sS 2 (sS 1 (sR 3098 0 84 5 sL) (sR 260 0 84 5 sL)) (sS 1 (sR 1306 0 84 5 sL) (sR 3098 0 84 5 sL))) (sS 2 (sS 1 (sR 3098 0 84 5 sL) (sR 3098 0 84 5 sL)) (sS 1 sL (sS 1 (sR 3098 0 95 5 sL) (sR 3098 0 84 5 sL)))))))) 8 (rkids (M2 ^^^ maskOf 1042 INP2P) 4 110 [63] (((expand 9 (c4V.take 1)).drop 52).take 1)) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c4_n59c : (((expand 9 (c4V.take 1)).drop 52).take 1).all (rchk (M2 ^^^ maskOf 1042 INP2P) 4 110 9 8 [63]) = true := by decide +kernel

theorem c4_n59 : ANL 9 (((expand 9 (c4V.take 1)).drop 52).take 1) :=
  anl_restrict (by decide +kernel) c4_n59c c4_n60

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c4_n61 : ANL 9 (((expand 9 (c4V.take 1)).drop 53).take 1) :=
  snd_use (sE (sS 22 (sS 11 (sS 5 (sS 2 (sS 1 (sR 1095 10 110 5 sL) (sR 1095 10 110 5 sL)) (sS 1 (sR 1095 10 110 5 sL) (sS 1 (sR 68 0 110 6 sL) (sR 68 0 110 6 sL)))) (sS 3 (sS 1 (sR 1095 10 110 5 sL) (sS 1 (sE (sS 2 (sS 1 (sR 72 0 94 5 sL) sL) (sS 1 sL (sS 1 (sR 716 1 97 3 sL) (sR 1286 0 84 5 sL))))) (sR 2059 8 94 4 sL))) (sS 1 (sR 1286 0 110 6 sL) (sS 1 (sR 1095 10 110 5 sL) (sR 1095 10 110 5 sL))))) (sS 5 (sS 2 (sS 1 (sR 3082 0 84 6 sL) (sR 1350 0 110 5 sL)) (sS 1 (sR 1095 10 110 5 sL) (sS 1 (sR 1095 10 110 5 sL) (sR 1091 10 110 6 sL)))) (sS 3 (sS 1 (sR 1095 10 110 5 sL) (sS 1 (sR 1286 0 84 5 sL) (sR 1095 10 110 5 sL))) (sS 1 (sR 1095 10 110 5 sL) (sS 1 (sE (sS 16 (sS 8 (sS 4 (sS 2 (sS 1 (sR 75 14 94 4 sL) (sR 75 14 94 4 sL)) (sS 1 (sR 75 14 94 4 sL) (sR 72 0 94 5 sL))) (sS 2 (sS 1 (sR 11 8 94 4 sL) (sR 520 0 95 6 sL)) (sS 1 (sR 75 14 94 4 sL) (sR 75 14 94 4 sL)))) (sS 4 (sS 2 (sS 1 sL (sR 72 0 94 5 sL)) (sS 1 (sR 75 14 94 4 sL) sL)) (sS 2 (sS 1 (sR 75 14 94 4 sL) sL) (sS 1 (sR 11 8 94 4 sL) (sR 75 14 94 4 sL))))) (sS 8 (sS 4 (sS 2 (sS 1 (sR 75 14 94 4 sL) (sR 1091 10 95 5 sL)) (sS 1 (sR 1043 8 110 6 sL) sL)) (sS 2 (sS 1 (sR 75 14 94 4 sL) (sR 75 14 94 4 sL)) (sS 1 (sR 715 14 95 3 sL) (sR 75 14 94 4 sL)))) (sS 4 (sS 2 sL (sS 1 (sE (sS 3 (sS 1 (sR 8 0 95 5 sL) (sS 1 (sR 72 0 94 4 sL) sL)) (sS 2 (sS 1 (sR 1091 10 95 4 sL) sL) (sS 1 (sR 75 14 94 3 sL) sL)))) (sR 75 14 94 4 sL))) (sS 2 (sS 1 (sR 75 14 94 4 sL) (sR 75 14 94 4 sL)) (sS 1 (sR 75 14 94 4 sL) (sS 1 (sR 75 14 94 4 sL) (sR 75 14 94 4 sL)))))))) (sR 1095 10 110 5 sL)))))) (sS 11 (sS 5 (sS 2 (sS 1 (sE (sS 3 (sS 1 sL (sS 1 (sR 3098 0 95 5 sL) sL)) (sS 2 (sS 1 (sR 1095 10 110 5 sL) (sR 2699 8 95 3 sL)) (sS 1 (sR 715 14 95 3 sL) sL)))) (sR 1284 10 84 7 sL)) (sS 1 (sE (sS 3 (sS 1 (sR 68 0 97 5 sL) (sS 1 sL (sR 3098 0 95 5 sL))) (sS 2 (sS 1 (sR 1095 10 110 4 sL) (sR 1031 9 110 5 sL)) (sS 1 (sR 75 14 94 4 sL) (sR 2699 8 95 3 sL))))) (sS 1 sL (sR 2059 8 94 4 sL)))) (sS 3 (sS 1 (sR 1031 9 110 6 sL) (sS 1 (sR 1351 10 110 4 sL) (sR 1095 10 110 5 sL))) (sS 1 (sR 1031 14 110 6 sL) (sS 1 (sE (sS 2 (sS 1 sL (sR 1286 0 84 5 sL)) (sS 1 (sR 2059 8 94 4 sL) (sS 1 sL (sR 715 14 95 4 sL))))) (sR 1095 10 110 5 sL))))) (sS 6 (sS 3 (sS 1 (sR 1095 10 110 5 sL) (sS 1 (sR 715 14 95 4 sL) (sR 79 14 115 4 sL))) (sS 1 (sR 1287 9 110 5 sL) (sS 1 (sE (sS 3 (sS 1 sL (sS 1 sL (sR 1031 9 110 5 sL))) (sS 1 sL (sS 1 sL (sR 655 14 115 3 sL))))) (sR 1095 10 110 5 sL)))) (sS 3 (sS 1 (sR 1095 10 110 5 sL) (sS 1 (sR 1095 10 110 5 sL) (sR 1095 10 110 5 sL))) (sS 1 (sR 1095 10 110 5 sL) (sS 1 (sR 1095 10 110 5 sL) (sR 1095 10 110 5 sL)))))))) 9 (((expand 9 (c4V.take 1)).drop 53).take 1) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c4_n62 : ANL 9 (((expand 9 (c4V.take 1)).drop 54).take 2) :=
  snd_use (sS 1 (sE (sS 5 (sS 2 (sS 1 (sE (sS 2 (sS 1 sL (sR 3098 0 84 4 sL)) (sS 1 sL (sR 2075 8 94 4 sL)))) (sR 1350 0 110 5 sL)) (sS 1 (sR 3098 0 95 5 sL) (sS 1 (sR 3098 0 95 5 sL) (sE (sS 6 (sS 3 (sS 1 (sR 72 0 94 5 sL) (sS 1 (sR 1298 0 110 5 sL) (sR 72 0 94 5 sL))) (sS 1 sL (sS 1 (sE (sS 3 (sS 1 sL (sS 1 (sR 1298 0 84 4 sL) (sR 1298 0 84 4 sL))) (sS 2 (sS 1 (sR 64 0 95 5 sL) (sR 1091 10 95 4 sL)) (sS 1 sL (sR 1091 10 95 4 sL))))) (sR 75 14 94 4 sL)))) (sS 3 (sS 1 (sR 1051 8 94 4 sL) (sS 1 sL (sR 27 8 94 4 sL))) (sS 2 (sS 1 (sE (sS 2 (sS 1 (sR 72 0 94 4 sL) sL) (sS 1 (sR 1091 10 95 4 sL) sL))) (sR 1298 0 84 5 sL)) (sS 1 (sR 1302 0 84 4 sL) (sR 1298 0 84 5 sL))))))))) (sS 2 (sS 1 sL (sR 1095 10 110 5 sL)) (sS 1 (sR 3099 8 94 4 sL) (sS 1 (sR 3099 8 94 4 sL) (sR 2075 8 94 4 sL)))))) (sR 3098 0 84 5 sL)) 9 (((expand 9 (c4V.take 1)).drop 54).take 2) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c4_n63 : ANL 9 (((expand 9 (c4V.take 1)).drop 56).take 3) :=
  snd_use (sS 1 (sR 1042 4 110 8 (sE (sS 17 (sS 8 (sS 4 (sS 2 (sS 1 (sR 3354 0 84 4 sL) (sR 3354 0 84 4 sL)) (sS 1 (sR 292 0 84 4 sL) (sR 292 0 89 4 sL))) (sS 2 (sS 1 (sE (sS 11 (sS 7 sL (sS 2 (sS 1 (sR 3078 0 84 4 sL) sL) sL)) sL)) sL) (sS 1 sL (sR 3098 0 95 5 sL)))) (sS 4 (sS 2 (sS 1 sL (sR 3346 0 84 5 sL)) (sS 1 (sR 3098 0 84 5 sL) (sR 3098 0 84 5 sL))) (sS 2 (sS 1 (sR 260 0 84 4 sL) (sR 256 0 84 6 sL)) (sS 1 (sR 2304 0 84 6 sL) (sS 1 (sE (sS 3 (sS 1 sL (sS 1 (sR 260 0 84 4 sL) (sR 256 0 84 5 sL))) sL)) (sR 3098 0 84 5 sL)))))) (sS 9 (sS 4 (sS 2 (sS 1 (sR 3090 0 95 6 sL) (sR 3098 0 84 5 sL)) (sS 1 sL (sR 3098 0 84 5 sL))) (sS 2 (sS 1 (sR 3098 0 84 5 sL) (sR 3098 0 84 5 sL)) (sS 1 (sR 3099 8 95 4 sL) (sS 1 (sR 3099 8 94 4 sL) sL)))) (sS 4 (sS 2 (sS 1 (sR 3098 0 84 5 sL) (sR 260 0 84 5 sL)) (sS 1 (sR 1306 0 84 5 sL) (sR 3098 0 84 5 sL))) (sS 2 (sS 1 (sR 3098 0 84 5 sL) (sR 3098 0 84 5 sL)) (sS 1 sL (sS 1 (sR 3098 0 95 5 sL) (sR 3098 0 84 5 sL))))))))) (sS 1 (sR 1298 0 94 6 sL) (sR 3098 0 84 5 sL))) 9 (((expand 9 (c4V.take 1)).drop 56).take 3) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c4_n64 : ANL 9 (((expand 9 (c4V.take 1)).drop 59).take 4) :=
  snd_use (sS 2 (sS 1 (sR 3098 0 84 5 sL) (sR 1031 14 110 7 (sE (sS 10 (sS 5 (sS 2 sL (sS 1 sL (sS 1 sL (sR 64 0 94 5 sL)))) (sS 2 sL (sS 1 sL (sS 1 (sR 2112 0 94 5 sL) (sR 1047 9 110 4 sL))))) (sS 5 (sS 2 (sS 1 sL (sR 1039 14 132 5 sL)) sL) sL))))) (sS 1 (sR 3098 0 95 6 sL) (sE (sS 5 (sS 2 (sS 1 sL (sR 3098 0 95 5 sL)) (sS 1 (sR 1286 0 84 6 sL) (sS 1 (sR 1095 10 110 5 sL) (sE (sS 2 sL (sS 1 (sR 72 0 94 5 sL) sL)))))) (sS 2 (sS 1 sL (sR 715 14 95 4 sL)) (sS 1 (sE (sS 2 (sS 1 sL (sR 1286 0 84 5 sL)) (sS 1 (sR 2059 8 94 4 sL) (sS 1 sL (sR 715 14 95 4 sL))))) (sS 1 (sR 1287 9 110 5 sL) (sR 655 14 115 4 sL)))))))) 9 (((expand 9 (c4V.take 1)).drop 59).take 4) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c4_n65 : ANL 9 (((expand 9 (c4V.take 1)).drop 63).take 3) :=
  snd_use (sS 1 (sR 1283 8 114 7 sL) (sS 1 (sR 1802 0 131 7 sL) (sE (sS 4 (sS 2 (sS 1 (sE (sS 2 sL (sS 1 (sR 3098 0 84 4 sL) sL))) (sR 3098 0 95 5 sL)) (sS 1 (sE (sS 3 sL (sS 1 sL (sS 1 (sR 3099 8 94 4 sL) (sR 715 14 95 3 sL))))) (sE (sS 2 sL (sS 1 (sR 79 14 115 4 sL) (sR 1031 9 110 5 sL)))))) (sS 2 (sS 1 (sR 1095 10 110 5 sL) (sE (sS 3 (sS 1 sL (sS 1 sL (sR 1031 9 110 5 sL))) (sS 1 sL (sS 1 sL (sR 655 14 115 3 sL)))))) (sS 1 (sR 3099 8 94 4 sL) (sS 1 (sR 79 14 115 4 sL) (sR 79 14 115 4 sL)))))))) 9 (((expand 9 (c4V.take 1)).drop 63).take 3) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c4_n66 : ANL 9 (((expand 9 (c4V.take 1)).drop 66).take 3) :=
  snd_use (sS 1 (sR 1095 10 115 6 sL) (sS 1 (sR 1050 8 84 7 (sE (sS 10 (sS 5 (sS 2 sL (sS 1 (sR 2112 0 95 5 sL) sL)) (sS 2 (sS 1 (sR 1054 0 84 4 sL) sL) sL)) (sS 5 (sS 2 (sS 1 (sR 2112 0 94 5 sL) (sR 1051 8 132 5 sL)) sL) sL)))) (sE (sS 5 (sS 2 (sS 1 (sE (sS 2 sL (sS 1 sL (sS 1 (sR 3098 0 84 4 sL) sL)))) (sE (sS 2 (sS 1 sL (sR 1298 0 84 5 sL)) (sS 1 sL (sS 1 sL (sR 75 14 94 4 sL)))))) (sS 1 sL (sS 1 (sR 1095 10 110 5 sL) (sR 1298 0 114 6 sL)))) (sS 2 (sS 1 (sR 2699 8 95 4 sL) sL) (sS 1 (sR 3098 0 84 5 sL) (sS 1 (sR 1306 0 84 5 sL) (sR 2699 8 95 4 sL)))))))) 9 (((expand 9 (c4V.take 1)).drop 66).take 3) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c4_n67 : ANL 9 (((expand 9 (c4V.take 1)).drop 69).take 4) :=
  snd_use (sS 2 (sS 1 (sR 3098 8 95 6 sL) (sR 1095 10 110 5 sL)) (sS 1 (sR 1027 8 115 8 (sE (sS 13 (sS 6 sL (sS 3 (sS 1 sL (sS 1 (sR 1031 9 110 6 sL) sL)) (sS 2 (sS 1 (sR 1095 10 110 5 sL) sL) (sS 1 (sR 2712 1 84 4 sL) (sR 2712 1 84 4 sL))))) (sS 7 (sS 3 (sS 1 (sR 1287 9 110 5 sL) sL) (sS 2 (sS 1 (sR 79 14 115 4 sL) (sR 79 14 115 4 sL)) (sS 1 (sR 1095 10 110 5 sL) sL))) (sS 3 sL (sS 2 sL (sS 1 (sR 1095 10 110 5 sL) (sR 1095 10 110 5 sL)))))))) (sR 1095 10 110 5 sL))) 9 (((expand 9 (c4V.take 1)).drop 69).take 4) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c4_n68 : ANL 9 (((expand 9 (c4V.take 1)).drop 73).take 4) :=
  snd_use (sS 2 (sS 1 (sR 1095 10 115 6 sL) (sR 3098 0 84 5 sL)) (sS 1 (sR 1544 14 95 8 (sE (sS 13 (sS 6 sL (sS 3 sL (sS 2 (sS 1 sL (sR 3610 0 84 5 sL)) (sS 1 (sR 2203 8 95 3 sL) (sR 2203 8 95 3 sL))))) (sS 7 (sS 3 (sS 1 sL (sS 1 (sR 1818 0 84 5 sL) sL)) (sS 2 (sS 1 sL (sR 199 11 110 4 sL)) (sS 1 (sR 1740 1 98 4 sL) sL))) (sS 3 sL (sS 2 (sS 1 (sR 3610 0 95 5 sL) sL) (sS 1 sL (sR 3610 0 84 5 sL)))))))) (sR 3098 0 84 5 sL))) 9 (((expand 9 (c4V.take 1)).drop 73).take 4) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c4_n69 : ANL 9 (((expand 9 (c4V.take 1)).drop 77).take 4) :=
  snd_use (sS 2 (sS 1 (sR 1032 14 84 8 (sE (sS 13 (sS 6 (sS 3 (sS 1 (sR 3354 0 84 4 sL) (sS 1 (sR 3354 0 94 4 sL) (sR 3082 0 94 6 sL))) (sS 1 (sR 3098 0 95 5 sL) (sS 1 (sE (sS 7 (sS 3 (sS 1 sL (sS 1 sL (sR 3130 0 84 3 sL))) sL) sL)) sL))) (sS 3 (sS 1 sL (sS 1 (sR 1035 8 94 6 sL) sL)) (sS 2 (sS 1 (sR 1099 14 114 5 sL) (sR 3098 0 95 5 sL)) (sS 1 (sE (sS 1 sL (sS 1 sL (sR 3130 0 84 3 sL)))) (sR 3075 8 95 6 sL))))) (sS 7 (sS 3 (sS 1 sL (sS 1 (sR 3098 0 95 5 sL) (sR 3098 0 95 5 sL))) (sS 2 (sS 1 (sR 3098 0 95 5 sL) sL) (sS 1 sL (sR 1103 14 115 4 sL)))) (sS 3 sL (sS 2 (sS 1 (sR 3098 0 95 5 sL) sL) (sS 1 sL (sR 3098 0 84 5 sL)))))))) (sR 1095 10 110 5 sL)) (sS 1 (sR 1095 10 110 6 sL) (sR 1286 0 84 6 sL))) 9 (((expand 9 (c4V.take 1)).drop 77).take 4) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c4_n70 : ANL 9 ((expand 9 (c4V.take 1)).drop 81) :=
  snd_use (sS 1 (sR 1027 9 110 8 (sE (sS 13 (sS 6 (sS 3 (sS 1 (sR 1095 10 110 5 sL) (sS 1 (sR 1091 10 110 6 sL) (sR 1095 10 110 5 sL))) (sS 1 (sR 3083 8 140 5 sL) (sS 1 (sR 76 0 97 5 sL) (sR 1095 10 110 5 sL)))) (sS 3 (sS 1 sL (sS 1 sL (sR 1351 10 110 4 sL))) (sS 2 (sS 1 (sR 1351 10 110 4 sL) (sR 1035 8 94 6 sL)) (sS 1 (sE (sS 7 (sS 3 sL (sS 1 sL (sS 2 sL (sR 1127 10 110 3 sL)))) sL)) sL)))) (sS 7 (sS 3 (sS 1 sL (sS 1 sL (sR 1035 8 115 6 sL))) (sS 2 (sS 1 sL (sR 1095 10 110 5 sL)) (sS 1 (sE (sS 1 sL (sS 1 sL (sR 1127 10 110 3 sL)))) sL))) (sS 3 (sS 1 (sR 3099 8 95 4 sL) (sS 1 (sR 1095 10 110 5 sL) sL)) (sS 2 sL (sS 1 sL (sR 1095 10 110 5 sL)))))))) (sR 3098 0 84 5 sL)) 9 ((expand 9 (c4V.take 1)).drop 81) (by decide +kernel)

theorem c4_n2 : ANL 9 (expand 9 (c4V.take 1)) := by
  apply anl_first (expand 9 (c4V.take 1)) 1 c4_n3
  apply anl_next (expand 9 (c4V.take 1)) 1 2 c4_n4
  apply anl_next (expand 9 (c4V.take 1)) 3 1 c4_n5
  apply anl_next (expand 9 (c4V.take 1)) 4 2 c4_n6
  apply anl_next (expand 9 (c4V.take 1)) 6 1 c4_n7
  apply anl_next (expand 9 (c4V.take 1)) 7 1 c4_n8
  apply anl_next (expand 9 (c4V.take 1)) 8 3 c4_n9
  apply anl_next (expand 9 (c4V.take 1)) 11 2 c4_n10
  apply anl_next (expand 9 (c4V.take 1)) 13 1 c4_n11
  apply anl_next (expand 9 (c4V.take 1)) 14 1 c4_n17
  apply anl_next (expand 9 (c4V.take 1)) 15 3 c4_n18
  apply anl_next (expand 9 (c4V.take 1)) 18 2 c4_n19
  apply anl_next (expand 9 (c4V.take 1)) 20 1 c4_n20
  apply anl_next (expand 9 (c4V.take 1)) 21 1 c4_n21
  apply anl_next (expand 9 (c4V.take 1)) 22 2 c4_n22
  apply anl_next (expand 9 (c4V.take 1)) 24 2 c4_n23
  apply anl_next (expand 9 (c4V.take 1)) 26 3 c4_n24
  apply anl_next (expand 9 (c4V.take 1)) 29 3 c4_n25
  apply anl_next (expand 9 (c4V.take 1)) 32 1 c4_n26
  apply anl_next (expand 9 (c4V.take 1)) 33 1 c4_n35
  apply anl_next (expand 9 (c4V.take 1)) 34 1 c4_n37
  apply anl_next (expand 9 (c4V.take 1)) 35 2 c4_n38
  apply anl_next (expand 9 (c4V.take 1)) 37 3 c4_n39
  apply anl_next (expand 9 (c4V.take 1)) 40 3 c4_n40
  apply anl_next (expand 9 (c4V.take 1)) 43 1 c4_n41
  apply anl_next (expand 9 (c4V.take 1)) 44 1 c4_n47
  apply anl_next (expand 9 (c4V.take 1)) 45 3 c4_n48
  apply anl_next (expand 9 (c4V.take 1)) 48 3 c4_n49
  apply anl_next (expand 9 (c4V.take 1)) 51 1 c4_n50
  apply anl_next (expand 9 (c4V.take 1)) 52 1 c4_n59
  apply anl_next (expand 9 (c4V.take 1)) 53 1 c4_n61
  apply anl_next (expand 9 (c4V.take 1)) 54 2 c4_n62
  apply anl_next (expand 9 (c4V.take 1)) 56 3 c4_n63
  apply anl_next (expand 9 (c4V.take 1)) 59 4 c4_n64
  apply anl_next (expand 9 (c4V.take 1)) 63 3 c4_n65
  apply anl_next (expand 9 (c4V.take 1)) 66 3 c4_n66
  apply anl_next (expand 9 (c4V.take 1)) 69 4 c4_n67
  apply anl_next (expand 9 (c4V.take 1)) 73 4 c4_n68
  apply anl_next (expand 9 (c4V.take 1)) 77 4 c4_n69
  exact c4_n70

set_option maxRecDepth 100000 in
theorem c4_n1g : (c4V.take 1).all (fun ws => !(ws == [M60])) = true := by decide +kernel

theorem c4_n1 : ANL 10 (c4V.take 1) :=
  anl_expand (k := 8) c4_n1g c4_n2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c4_n72 : ANL 8 (rkids (M2 ^^^ maskOf 1826 INP2P) 14 110 [31] ((c4V.drop 1).take 1)) :=
  snd_use (sE (sS 20 (sS 10 (sS 5 (sS 2 (sS 1 (sR 1834 0 84 6 sL) (sE (sS 10 (sS 4 (sS 2 (sS 1 (sR 3874 8 84 5 sL) (sR 69 5 97 3 sL)) (sS 1 sL (sR 69 5 97 3 sL))) (sS 3 (sS 2 sL (sR 5 5 89 3 sL)) (sS 1 sL (sS 1 sL (sR 69 5 97 3 sL))))) (sS 4 sL (sS 2 (sS 1 sL (sR 69 5 97 3 sL)) (sS 1 sL (sS 1 (sR 69 5 97 3 sL) sL))))))) (sS 1 (sR 69 5 97 3 sL) (sS 1 (sR 36 0 84 6 sL) (sR 1028 1 84 6 sL)))) (sS 2 (sS 1 sL (sR 69 5 97 3 sL)) (sS 1 (sR 4 0 84 6 sL) (sS 1 (sR 69 5 97 3 sL) (sR 69 5 97 3 sL))))) (sS 5 (sS 2 (sS 1 (sE (sS 12 (sS 6 (sS 3 sL (sS 1 (sR 68 0 97 3 sL) (sS 1 (sR 68 0 97 3 sL) (sR 68 0 97 3 sL)))) (sS 3 (sS 1 sL (sS 1 sL (sR 68 0 97 3 sL))) sL)) (sS 6 (sS 3 (sS 1 sL (sS 1 (sR 68 0 97 3 sL) (sR 37 5 116 5 sL))) (sS 1 sL (sS 1 sL (sR 68 0 97 3 sL)))) (sS 3 (sS 1 sL (sS 1 (sR 1834 0 84 4 sL) sL)) sL)))) (sR 1027 8 94 6 sL)) (sS 1 (sE (sS 5 (sS 2 sL (sS 1 (sR 68 0 97 3 sL) sL)) sL)) (sS 1 sL (sE (sS 10 (sS 5 (sS 2 (sS 1 (sR 3874 8 84 5 sL) (sR 69 5 97 3 sL)) (sS 1 (sR 69 5 97 3 sL) (sS 1 (sR 69 5 97 3 sL) sL))) (sS 2 (sS 1 (sR 69 5 97 3 sL) sL) (sS 1 sL (sS 1 sL (sR 69 5 97 3 sL))))) (sS 5 (sS 2 (sS 1 sL (sR 69 5 97 3 sL)) (sS 1 sL (sS 1 (sR 69 5 97 3 sL) sL))) (sS 2 sL (sS 1 (sR 69 5 97 3 sL) (sS 1 sL (sR 69 5 97 3 sL)))))))))) (sS 2 sL (sS 1 (sR 69 5 97 3 sL) (sS 1 (sR 69 5 97 3 sL) (sR 69 5 97 3 sL)))))) (sS 10 (sS 5 (sS 2 (sS 1 (sE (sS 9 (sS 4 (sS 2 (sS 1 sL (sR 69 5 97 3 sL)) sL) (sS 2 (sS 1 (sR 69 5 97 3 sL) sL) sL)) (sS 5 (sS 2 (sS 1 (sR 69 5 97 3 sL) sL) sL) (sS 2 sL (sS 1 sL (sS 1 (sR 69 5 97 3 sL) sL)))))) sL) (sS 1 (sR 69 5 97 3 sL) (sS 1 sL (sE (sS 2 sL (sS 1 sL (sS 1 sL (sR 69 5 97 3 sL)))))))) (sS 2 (sS 1 (sR 1834 0 84 5 sL) sL) (sS 1 (sR 37 5 116 5 sL) (sS 1 (sR 1834 0 114 6 sL) (sE (sS 2 sL (sS 1 sL (sR 69 5 97 3 sL)))))))) (sS 5 (sS 2 (sS 1 (sR 2116 0 97 5 sL) (sR 69 5 97 3 sL)) (sS 1 (sR 1 5 89 6 sL) (sS 1 (sR 69 5 97 3 sL) (sR 97 5 114 5 sL)))) (sS 2 (sS 1 (sR 1834 0 84 5 sL) (sR 35 8 94 6 sL)) (sS 1 (sR 69 5 97 3 sL) (sS 1 (sR 33 5 114 6 sL) sL))))))) 8 (rkids (M2 ^^^ maskOf 1826 INP2P) 14 110 [31] ((c4V.drop 1).take 1)) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c4_n71c : ((c4V.drop 1).take 1).all (rchk (M2 ^^^ maskOf 1826 INP2P) 14 110 10 8 [31]) = true := by decide +kernel

theorem c4_n71 : ANL 10 ((c4V.drop 1).take 1) :=
  anl_restrict (by decide +kernel) c4_n71c c4_n72

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c4_n74 : ANL 8 (rkids (M2 ^^^ maskOf 1826 INP2P) 9 84 [31] ((c4V.drop 2).take 1)) :=
  snd_use (sE (sS 20 (sS 10 (sS 5 (sS 2 (sS 1 (sR 2064 0 84 5 sL) (sR 48 0 110 6 sL)) (sS 1 sL (sS 1 (sR 1862 10 110 6 sL) (sR 48 4 114 6 sL)))) (sS 2 (sS 1 sL (sR 1827 8 94 5 sL)) (sS 1 (sE (sS 3 sL (sS 2 (sS 1 (sR 1862 0 110 5 sL) sL) sL))) (sS 1 (sR 2064 0 84 4 sL) (sR 1862 10 116 6 sL))))) (sS 5 (sS 2 (sS 1 sL (sR 1827 8 110 6 sL)) (sS 1 (sR 1827 8 110 6 sL) (sS 1 (sR 20 0 84 4 sL) (sR 4 0 84 5 sL)))) (sS 2 (sS 1 (sR 1827 8 110 6 sL) sL) (sS 1 (sR 4 0 84 5 sL) (sS 1 (sE (sS 12 (sS 6 (sS 3 (sS 1 sL (sS 1 (sR 16 0 84 5 sL) sL)) sL) (sS 3 (sS 1 (sR 1827 8 116 5 sL) sL) (sS 1 (sR 16 0 84 5 sL) (sS 1 sL (sR 1827 8 94 4 sL))))) (sS 6 (sS 3 (sS 1 sL (sS 1 sL (sR 16 0 84 5 sL))) sL) (sS 3 (sS 1 sL (sS 1 (sR 1827 8 94 4 sL) sL)) (sS 1 (sR 16 0 84 4 sL) sL))))) (sR 4 0 110 6 sL)))))) (sS 10 (sS 5 (sS 2 sL (sS 1 (sR 68 0 97 5 sL) (sS 1 (sR 48 4 114 6 sL) sL))) (sS 2 (sS 1 (sR 20 0 84 4 sL) (sR 2064 0 84 4 sL)) (sS 1 (sR 20 1 84 5 sL) (sS 1 (sR 48 0 94 6 sL) sL)))) (sS 5 (sS 2 (sS 1 (sR 4 0 110 6 sL) (sR 1827 8 94 5 sL)) (sS 1 (sR 4 0 110 6 sL) (sS 1 (sR 4 0 84 5 sL) (sR 68 1 110 6 sL)))) (sS 2 (sS 1 (sR 20 0 84 4 sL) (sR 68 0 97 6 sL)) (sS 1 (sR 1890 0 94 5 sL) (sS 1 (sR 4 4 84 6 sL) (sR 2064 0 84 4 sL)))))))) 8 (rkids (M2 ^^^ maskOf 1826 INP2P) 9 84 [31] ((c4V.drop 2).take 1)) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c4_n73c : ((c4V.drop 2).take 1).all (rchk (M2 ^^^ maskOf 1826 INP2P) 9 84 10 8 [31]) = true := by decide +kernel

theorem c4_n73 : ANL 10 ((c4V.drop 2).take 1) :=
  anl_restrict (by decide +kernel) c4_n73c c4_n74

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c4_n76 : ANL 8 (rkids (M2 ^^^ maskOf 1314 INP2P) 8 110 [31] ((c4V.drop 3).take 1)) :=
  snd_use (sE (sS 20 (sS 10 (sS 5 (sS 2 (sS 1 (sR 48 4 84 6 sL) (sR 16 1 84 6 sL)) (sS 1 sL (sS 1 sL (sE (sS 10 (sS 5 (sS 2 (sS 1 (sR 1346 4 94 5 sL) sL) sL) (sS 2 (sS 1 sL (sR 3370 0 84 4 sL)) sL)) (sS 5 (sS 2 sL (sS 1 (sR 3370 0 84 4 sL) (sS 1 sL (sR 1338 0 84 4 sL)))) (sS 2 (sS 1 sL (sR 3378 8 84 4 sL)) (sS 1 sL (sS 1 sL (sR 3370 0 84 4 sL)))))))))) (sS 2 (sS 1 (sE (sS 3 (sS 1 sL (sS 1 sL (sR 1351 10 110 3 sL))) sL)) (sR 1 5 89 5 sL)) (sS 1 sL (sS 1 (sR 3370 0 84 4 sL) (sE (sS 9 (sS 4 sL (sS 2 sL (sS 1 sL (sS 1 (sR 1351 10 110 3 sL) sL)))) sL)))))) (sS 5 (sS 2 (sS 1 (sE (sS 2 (sS 1 sL (sR 16 0 84 5 sL)) sL)) (sR 513 5 89 6 sL)) (sS 1 (sE (sS 10 (sS 4 (sS 2 (sS 1 (sR 1346 4 94 5 sL) (sR 1351 10 110 3 sL)) (sS 1 sL (sR 1351 10 110 3 sL))) sL) (sS 4 (sS 2 (sS 1 sL (sR 1287 9 110 3 sL)) (sS 1 (sR 1338 0 84 3 sL) sL)) (sS 2 sL (sS 1 sL (sS 1 (sR 1351 10 110 3 sL) (sR 1351 10 110 3 sL))))))) (sS 1 (sE (sS 3 sL (sS 2 sL (sS 1 sL (sR 1338 0 84 3 sL))))) (sR 3370 0 84 4 sL)))) (sS 2 (sS 1 (sE (sS 12 (sS 6 (sS 3 sL (sS 1 (sR 3378 0 84 3 sL) sL)) (sS 3 (sS 1 sL (sS 1 sL (sR 3378 0 84 3 sL))) (sS 1 (sR 3378 0 84 3 sL) sL))) (sS 6 (sS 3 (sS 1 sL (sS 1 sL (sR 48 0 84 5 sL))) (sS 1 sL (sS 1 sL (sR 1 5 89 4 sL)))) (sS 3 (sS 1 sL (sS 1 (sR 3378 0 84 3 sL) sL)) (sS 1 (sR 3378 0 84 3 sL) sL))))) (sR 1834 0 84 6 sL)) (sS 1 sL (sS 1 sL (sR 3370 0 84 4 sL)))))) (sS 10 (sS 5 (sS 2 (sS 1 (sR 48 1 84 6 sL) (sR 3370 0 84 4 sL)) (sS 1 (sR 3378 0 84 4 sL) (sS 1 (sE (sS 9 sL (sS 5 (sS 2 sL (sS 1 sL (sS 1 sL (sR 3370 0 84 4 sL)))) (sS 2 sL (sS 1 sL (sS 1 sL (sR 3370 0 84 4 sL))))))) sL))) (sS 2 (sS 1 (sR 3370 0 84 4 sL) (sR 3378 0 84 4 sL)) (sS 1 (sR 33 5 140 6 sL) (sS 1 (sR 1338 0 84 5 sL) (sE (sS 1 sL (sS 2 sL (sR 3370 0 84 4 sL)))))))) (sS 5 (sS 2 (sS 1 (sR 3370 0 140 5 sL) (sR 1 5 89 5 sL)) (sS 1 (sR 3378 0 84 5 sL) (sS 1 (sR 3370 0 84 4 sL) (sR 1834 0 84 6 sL)))) (sS 2 (sS 1 (sR 3378 0 84 4 sL) (sR 1322 0 84 6 sL)) (sS 1 sL (sS 1 (sR 1322 0 84 6 sL) (sR 3370 0 84 4 sL)))))))) 8 (rkids (M2 ^^^ maskOf 1314 INP2P) 8 110 [31] ((c4V.drop 3).take 1)) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c4_n75c : ((c4V.drop 3).take 1).all (rchk (M2 ^^^ maskOf 1314 INP2P) 8 110 10 8 [31]) = true := by decide +kernel

theorem c4_n75 : ANL 10 ((c4V.drop 3).take 1) :=
  anl_restrict (by decide +kernel) c4_n75c c4_n76

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c4_n78 : ANL 8 (rkids (M2 ^^^ maskOf 1314 INP2P) 4 110 [31] ((c4V.drop 4).take 1)) :=
  snd_use (sE (sS 20 (sS 10 (sS 5 (sS 2 (sS 1 (sR 4 9 84 6 sL) (sR 3346 8 84 6 sL)) (sS 1 sL (sS 1 (sR 1322 0 114 6 sL) (sR 3370 0 140 5 sL)))) (sS 2 (sS 1 (sR 20 0 84 4 sL) (sR 20 0 84 4 sL)) (sS 1 (sR 68 0 97 4 sL) (sS 1 (sR 3378 0 84 4 sL) (sR 4 9 84 6 sL))))) (sS 5 (sS 2 (sS 1 sL (sR 68 0 97 5 sL)) (sS 1 (sR 36 0 84 6 sL) (sS 1 (sE (sS 3 sL (sS 2 sL (sS 1 sL (sR 1338 0 84 3 sL))))) (sR 3370 8 84 4 sL)))) (sS 2 (sS 1 (sR 3346 8 94 6 sL) sL) (sS 1 (sR 3378 0 84 4 sL) (sS 1 (sR 3370 8 84 4 sL) (sR 3378 0 84 4 sL)))))) (sS 10 (sS 5 (sS 2 (sS 1 (sE (sS 12 (sS 6 (sS 3 (sS 1 sL (sS 1 sL (sR 4 0 84 5 sL))) sL) (sS 3 (sS 1 (sR 4 0 84 5 sL) (sS 1 sL (sR 3370 0 84 3 sL))) (sS 1 (sR 4 0 84 5 sL) (sS 1 sL (sR 3370 0 84 3 sL))))) (sS 6 (sS 3 (sS 1 (sR 1322 0 94 5 sL) (sS 1 sL (sR 3370 0 84 3 sL))) (sS 1 (sR 3370 0 84 3 sL) (sS 1 sL (sR 4 0 84 4 sL)))) (sS 3 sL (sS 1 (sR 3370 0 84 3 sL) (sS 1 sL (sR 3370 0 84 3 sL))))))) (sR 16 8 84 6 sL)) (sS 1 (sE (sS 6 sL (sS 3 (sS 1 (sR 3370 0 84 3 sL) sL) sL))) (sS 1 sL (sR 3378 0 84 4 sL)))) (sS 2 (sS 1 (sR 1834 0 84 6 sL) (sR 3378 0 84 4 sL)) (sS 1 (sR 4 0 84 6 sL) (sS 1 (sR 1338 0 94 5 sL) (sE (sS 1 sL (sS 1 (sR 3378 8 84 4 sL) sL))))))) (sS 5 (sS 2 (sS 1 (sR 2064 0 84 6 sL) (sR 20 0 84 4 sL)) (sS 1 (sR 16 0 84 6 sL) (sS 1 (sR 3370 8 84 4 sL) (sR 16 8 84 6 sL)))) (sS 2 (sS 1 (sR 3378 0 84 4 sL) (sR 16 9 89 6 sL)) (sS 1 (sR 68 0 97 4 sL) (sS 1 (sR 16 10 89 6 (sE (sS 3 sL (sS 1 (sR 1338 0 84 3 sL) sL)))) (sR 3378 0 84 4 sL)))))))) 8 (rkids (M2 ^^^ maskOf 1314 INP2P) 4 110 [31] ((c4V.drop 4).take 1)) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c4_n77c : ((c4V.drop 4).take 1).all (rchk (M2 ^^^ maskOf 1314 INP2P) 4 110 10 8 [31]) = true := by decide +kernel

theorem c4_n77 : ANL 10 ((c4V.drop 4).take 1) :=
  anl_restrict (by decide +kernel) c4_n77c c4_n78

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c4_n81 : ANL 9 ((expand 9 (c4V.drop 5)).take 5) :=
  snd_use (sS 2 (sS 1 (sR 1322 0 84 6 (sS 1 sL (sS 1 sL (sR 2064 0 84 3 sL)))) (sR 1330 8 110 6 sL)) (sS 1 (sR 310 0 84 4 sL) (sS 1 (sR 310 0 110 4 sL) (sE (sS 6 (sS 3 (sS 1 (sR 3370 0 84 4 sL) (sS 1 (sR 1318 0 84 5 sL) (sE (sS 3 (sS 1 sL (sS 1 sL (sR 3334 0 84 4 sL))) (sS 1 (sR 68 0 110 5 sL) (sS 1 (sE (sS 1 sL (sS 1 (sR 3078 0 140 4 sL) sL))) (sE (sS 2 (sS 1 sL (sR 1286 0 84 4 sL)) sL)))))))) (sS 1 (sE (sS 4 (sS 2 (sS 1 (sR 1338 0 84 3 sL) sL) (sS 1 (sR 1318 0 84 4 sL) sL)) (sS 2 (sS 1 sL (sE (sS 2 (sS 1 sL (sR 1286 0 84 4 sL)) sL))) (sS 1 sL (sR 276 0 84 5 sL))))) (sS 1 (sE (sS 3 (sS 1 (sR 1318 0 84 5 sL) sL) (sS 1 (sR 1027 8 114 6 sL) (sS 1 sL (sR 2 15 114 7 sL))))) (sR 1314 0 110 6 sL)))) (sS 3 (sS 1 (sR 1318 0 110 5 sL) (sS 1 (sE (sS 3 (sS 1 (sR 3370 0 84 4 sL) (sS 1 (sR 68 0 110 5 sL) sL)) (sS 1 sL (sS 1 (sR 1027 8 94 6 sL) (sR 7 9 110 6 sL))))) (sE (sS 3 (sS 1 (sR 36 0 84 5 sL) (sS 1 (sE (sS 1 sL (sS 1 (sR 3078 0 140 4 sL) sL))) sL)) (sS 2 (sS 1 (sR 75 14 94 4 sL) (sR 1063 9 140 4 sL)) (sS 1 (sR 12 0 140 5 sL) sL)))))) (sS 1 (sE (sS 3 (sS 1 (sR 3338 0 84 4 sL) (sS 1 (sR 1286 0 84 5 sL) sL)) (sS 2 (sS 1 sL (sR 3 8 94 7 sL)) (sS 1 (sR 1027 8 94 6 sL) (sR 12 0 140 5 sL))))) (sS 1 (sR 1284 0 84 6 sL) (sE (sS 3 (sS 1 (sR 3370 0 84 4 sL) (sS 1 (sR 1318 0 84 5 sL) (sE (sS 2 (sS 1 sL (sR 1286 0 84 4 sL)) sL)))) (sS 2 (sS 1 (sR 2 15 114 7 sL) (sR 1286 0 84 5 sL)) (sS 1 (sR 7 9 110 6 sL) sL)))))))))))) 9 ((expand 9 (c4V.drop 5)).take 5) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c4_n82 : ANL 9 (((expand 9 (c4V.drop 5)).drop 5).take 6) :=
  snd_use (sS 3 (sS 1 (sE (sS 6 (sS 3 (sS 1 (sR 1322 0 84 5 sL) (sS 1 (sR 1042 0 114 7 sL) (sR 1330 8 84 5 sL))) (sS 1 (sR 1382 0 110 4 sL) (sS 1 (sR 1318 0 110 5 sL) (sE (sS 3 (sS 1 (sR 1322 0 84 5 sL) (sS 1 sL (sR 68 0 97 5 sL))) (sS 1 sL (sS 1 sL (sR 7 9 110 6 sL)))))))) (sS 3 (sS 1 (sR 3082 8 95 6 sL) (sS 1 (sE (sS 4 (sS 2 (sS 1 (sR 8 15 114 6 sL) (sR 1314 0 110 5 sL)) (sS 1 (sR 1319 9 110 3 sL) sL)) (sS 2 (sS 1 sL (sR 3082 0 94 5 sL)) (sS 1 (sR 260 0 84 5 sL) sL)))) (sE (sS 2 (sS 1 (sR 40 0 84 5 sL) (sR 4 0 84 6 sL)) (sS 1 sL (sS 1 (sR 4 0 84 6 sL) (sR 8 0 131 6 sL))))))) (sS 1 (sR 1298 8 110 6 sL) (sS 1 (sR 324 0 110 5 sL) (sE (sS 3 (sS 1 (sR 1322 0 84 5 sL) (sS 1 (sR 8 15 114 6 sL) (sR 1350 0 110 4 sL))) (sS 2 (sS 1 (sR 1302 0 84 4 sL) (sR 7 9 110 6 sL)) (sS 1 sL (sR 8 0 131 6 sL)))))))))) (sS 1 (sE (sS 6 (sS 3 (sS 1 (sR 3354 0 84 4 sL) (sS 1 (sR 310 0 84 4 sL) (sE (sS 3 (sS 1 sL (sS 1 sL (sR 3334 0 84 4 sL))) (sS 1 (sR 68 0 110 5 sL) (sS 1 (sE (sS 1 sL (sS 1 (sR 3078 0 140 4 sL) sL))) (sE (sS 2 (sS 1 sL (sR 1286 0 84 4 sL)) sL)))))))) (sS 1 (sE (sS 4 (sS 2 (sS 1 (sR 3130 0 84 3 sL) sL) (sS 1 sL (sR 1028 11 84 6 sL))) (sS 2 (sS 1 (sE (sS 1 sL (sS 1 (sR 3078 0 140 4 sL) sL))) sL) sL))) (sS 1 (sR 1042 15 84 7 sL) (sE (sS 4 (sS 2 (sS 1 (sR 1298 0 84 5 sL) sL) (sS 1 sL (sR 3 8 94 7 sL))) (sS 2 sL (sS 1 (sR 75 14 94 4 sL) (sR 1298 0 84 5 sL)))))))) (sS 3 (sS 1 (sR 1286 0 84 6 sL) (sS 1 (sE (sS 2 sL (sS 1 (sR 68 0 110 5 sL) (sS 1 sL (sR 7 9 110 6 sL))))) (sR 1286 14 84 6 sL))) (sS 1 (sR 1028 11 84 7 sL) (sS 1 (sR 260 0 84 6 sL) (sE (sS 3 (sS 1 (sE (sS 2 (sS 1 sL (sR 1286 0 84 4 sL)) sL)) (sS 1 sL (sR 2 15 114 7 sL))) (sS 2 (sS 1 (sR 1286 0 84 5 sL) (sR 7 9 110 6 sL)) (sS 1 (sR 15 14 115 4 sL) sL))))))))) (sE (sS 6 (sS 3 (sS 1 (sR 1042 1 132 7 sL) (sS 1 (sR 1330 8 84 5 sL) (sR 3098 0 84 5 sL))) (sS 1 (sR 1318 4 110 5 sL) (sS 1 (sE (sS 2 sL (sS 1 sL (sS 1 sL (sR 70 0 110 5 sL))))) (sE (sS 3 (sS 1 (sR 3154 0 94 4 sL) (sS 1 (sR 1346 0 94 5 sL) (sR 3330 0 84 5 sL))) (sS 1 (sR 3142 0 115 4 sL) (sS 1 (sR 1286 0 84 5 sL) (sR 1330 8 84 5 sL)))))))) (sS 3 (sS 1 (sR 1318 14 110 5 sL) (sS 1 (sR 68 1 110 6 sL) (sR 1350 0 110 5 sL))) (sS 1 (sE (sS 4 (sS 2 sL (sS 1 sL (sR 1286 0 84 5 sL))) (sS 2 (sS 1 (sR 68 1 110 6 sL) sL) (sS 1 (sR 3354 0 84 3 sL) (sR 1298 8 84 5 sL))))) (sS 1 (sR 3378 0 84 4 sL) (sR 1330 8 84 5 sL)))))))) (sS 1 (sR 1382 0 110 4 sL) (sS 1 (sR 1318 0 110 6 sL) (sR 3378 0 84 4 sL)))) 9 (((expand 9 (c4V.drop 5)).drop 5).take 6) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c4_n83 : ANL 9 (((expand 9 (c4V.drop 5)).drop 11).take 2) :=
  snd_use (sS 1 (sE (sS 27 (sS 13 (sS 6 (sS 3 (sS 1 (sE (sS 3 (sS 1 (sR 1315 8 94 5 sL) (sS 1 (sR 3090 0 84 5 sL) sL)) (sS 1 sL (sS 1 (sR 4 0 84 6 sL) sL)))) (sS 1 (sE (sS 3 (sS 1 (sR 1379 10 94 4 sL) (sS 1 (sR 3090 0 84 5 sL) sL)) (sS 1 sL (sS 1 (sR 12 0 84 5 sL) (sR 64 0 110 6 sL))))) (sR 3354 0 84 4 sL))) (sS 1 (sR 3130 0 84 3 sL) (sS 1 (sR 1832 0 114 6 sL) (sR 3114 0 84 5 sL)))) (sS 3 (sS 1 (sE (sS 3 (sS 1 (sR 3090 0 84 5 sL) (sS 1 (sR 4 0 84 6 sL) sL)) (sS 1 sL (sS 1 sL (sR 8 0 131 6 sL))))) (sS 1 (sR 3098 0 84 5 sL) sL)) (sS 2 (sS 1 (sE (sS 3 (sS 1 sL (sS 1 (sR 4 0 84 6 sL) sL)) (sS 1 sL (sS 1 (sR 8 0 131 6 sL) (sR 4 0 84 6 sL))))) (sR 40 0 84 6 sL)) (sS 1 (sR 356 0 97 4 sL) (sR 54 0 110 4 sL))))) (sS 7 (sS 3 (sS 1 (sR 54 0 84 4 sL) (sS 1 (sR 102 0 110 5 sL) (sE (sS 3 (sS 1 (sR 1379 10 94 4 sL) (sS 1 sL (sR 4 0 84 6 sL))) (sS 1 (sR 1351 10 110 4 sL) (sS 1 (sR 4 0 84 6 sL) sL)))))) (sS 2 (sS 1 (sE (sS 2 (sS 1 (sR 3090 0 84 5 sL) sL) (sS 1 sL (sS 1 sL (sR 4 0 84 6 sL))))) (sE (sS 2 sL (sS 1 sL (sS 1 (sR 4 0 84 6 sL) sL))))) (sS 1 (sR 100 0 97 4 sL) (sR 4 0 84 7 sL)))) (sS 3 (sS 1 (sE (sS 2 (sS 1 sL (sR 1319 9 110 3 sL)) (sS 1 (sR 4 0 84 6 sL) (sR 4 11 131 6 sL)))) (sS 1 (sE (sS 1 sL (sS 1 (sR 4 0 84 6 sL) sL))) (sR 3090 0 84 5 sL))) (sS 2 (sS 1 (sE (sS 2 sL (sS 1 sL (sS 1 (sR 4 0 84 6 sL) (sR 4 0 84 6 sL))))) (sR 1351 10 110 4 sL)) (sS 1 (sE (sS 2 (sS 1 (sR 40 0 84 5 sL) (sR 4 0 84 6 sL)) (sS 1 sL (sS 1 (sR 4 0 84 6 sL) (sR 8 0 131 6 sL))))) (sR 324 0 97 5 sL)))))) (sS 14 (sS 7 (sS 3 (sS 1 (sR 3130 0 84 3 sL) (sS 1 (sE (sS 2 (sS 1 sL (sR 4 0 84 6 sL)) (sS 1 sL (sR 716 1 97 3 sL)))) (sR 3746 8 84 5 sL))) (sS 2 (sS 1 (sR 100 0 116 5 sL) (sR 716 1 97 4 sL)) (sS 1 (sE (sS 2 sL (sS 1 (sR 4 0 84 6 sL) sL))) (sR 76 14 97 5 sL)))) (sS 3 (sS 1 (sE (sS 17 (sS 8 (sS 4 (sS 2 sL (sS 1 (sR 3130 0 84 3 sL) sL)) (sS 2 (sS 1 (sR 3082 0 84 5 sL) sL) (sS 1 (sR 40 0 84 5 sL) (sR 52 0 110 4 sL)))) (sS 4 (sS 2 (sS 1 (sR 3106 0 84 5 sL) (sR 100 0 97 4 sL)) (sS 1 (sR 1319 9 110 3 sL) sL)) (sS 2 sL (sS 1 sL (sS 1 (sR 260 0 84 5 sL) (sR 3114 0 84 3 sL)))))) (sS 8 (sS 4 (sS 2 sL (sS 1 sL (sR 324 0 97 5 sL))) (sS 2 sL (sS 1 sL (sR 2059 8 94 4 sL)))) (sS 4 (sS 2 (sS 1 (sR 15 14 115 5 sL) sL) sL) sL)))) (sS 1 (sE (sS 2 (sS 1 (sR 4 0 84 6 sL) sL) sL)) (sE (sS 2 (sS 1 (sR 100 0 97 4 sL) (sR 3746 1 84 4 sL)) (sS 1 (sR 324 0 97 5 sL) sL))))) (sS 2 (sS 1 (sR 136 1 84 7 sL) (sR 324 0 97 5 sL)) (sS 1 (sR 4 0 84 7 sL) (sR 3098 15 84 5 sL))))) (sS 7 (sS 3 (sS 1 (sE (sS 2 (sS 1 (sR 4 0 84 6 sL) sL) sL)) (sS 1 (sR 3098 0 84 4 sL) (sR 1032 14 95 7 (sE (sS 10 sL (sS 4 (sS 2 sL (sS 1 sL (sR 1050 0 84 4 sL))) sL)))))) (sS 2 (sS 1 (sE (sS 2 (sS 1 (sR 3098 0 84 5 sL) (sR 4 0 84 6 sL)) sL)) (sE (sS 3 (sS 1 sL (sS 1 (sR 4 0 84 6 sL) (sR 3090 0 84 5 sL))) sL))) (sS 1 sL (sR 1082 0 94 5 sL)))) (sS 3 (sS 1 (sE (sS 2 (sS 1 (sR 4 0 84 6 sL) (sR 3130 0 84 3 sL)) (sS 1 sL (sS 1 sL (sR 8 0 131 6 sL))))) (sS 1 (sE (sS 2 sL (sS 1 (sR 4 0 84 6 sL) (sS 1 (sR 8 0 131 6 sL) (sR 100 0 97 4 sL))))) (sE (sS 4 (sS 2 (sS 1 (sR 3130 0 84 3 sL) (sR 4 0 84 6 sL)) sL) (sS 2 (sS 1 sL (sR 4 0 84 6 sL)) (sS 1 (sR 1032 14 114 6 sL) (sR 3130 0 84 3 sL))))))) (sS 2 (sS 1 (sE (sS 2 (sS 1 (sR 4 0 84 6 sL) sL) (sS 1 (sR 4 0 84 6 sL) sL))) (sE (sS 2 (sS 1 (sR 4 0 84 6 sL) (sR 3130 0 84 3 sL)) (sS 1 sL (sS 1 (sR 3098 0 84 4 sL) sL))))) sL)))))) (sE (sS 6 (sS 3 (sS 1 (sR 54 0 84 4 sL) (sS 1 (sE (sS 4 (sS 2 (sS 1 (sR 3130 0 84 3 sL) sL) (sS 1 sL (sR 1028 11 84 6 sL))) (sS 2 (sS 1 (sE (sS 1 sL (sS 1 (sR 3078 0 140 4 sL) sL))) sL) sL))) sL)) (sS 1 (sR 3130 0 84 3 sL) (sS 1 (sE (sS 4 (sS 2 (sS 1 (sR 54 0 84 4 sL) sL) (sS 1 (sR 54 0 84 4 sL) (sR 3 8 94 7 sL))) (sS 2 (sS 1 (sR 75 14 94 4 sL) (sR 1298 0 84 5 sL)) (sS 1 sL (sR 3 8 94 7 sL))))) (sR 54 0 84 4 sL)))) (sS 3 (sS 1 (sR 1028 11 84 7 (sE (sS 3 (sS 1 (sR 1319 9 110 3 sL) sL) sL))) (sS 1 (sE (sS 3 (sS 1 (sR 36 0 84 5 sL) (sS 1 (sE (sS 1 sL (sS 1 (sR 3078 0 140 4 sL) sL))) sL)) (sS 2 (sS 1 (sR 75 14 94 4 sL) (sR 1063 9 140 4 sL)) (sS 1 (sR 12 0 140 5 sL) sL)))) (sR 260 0 84 6 sL))) (sS 1 (sE (sS 3 (sS 1 (sR 1318 0 84 5 sL) sL) (sS 1 sL (sS 1 (sR 260 0 84 5 sL) (sR 15 14 115 4 sL))))) (sS 1 (sR 3098 0 84 5 sL) (sE (sS 3 (sS 1 (sR 54 0 84 4 sL) (sS 1 sL (sR 2 15 114 7 sL))) (sS 2 (sS 1 sL (sR 1028 11 84 6 sL)) (sS 1 sL (sR 15 14 115 4 sL))))))))))) 9 (((expand 9 (c4V.drop 5)).drop 11).take 2) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c4_n84 : ANL 9 (((expand 9 (c4V.drop 5)).drop 13).take 2) :=
  snd_use (sS 1 (sE (sS 6 (sS 3 (sS 1 (sR 3354 0 84 4 sL) (sS 1 (sR 104 0 94 5 sL) (sR 356 0 97 4 sL))) (sS 1 (sE (sS 2 (sS 1 (sR 104 0 94 5 sL) (sR 36 0 84 5 sL)) sL)) (sS 1 (sR 3122 0 84 5 sL) (sR 1351 10 110 4 sL)))) (sS 3 (sS 1 (sR 324 0 97 5 sL) (sS 1 (sE (sS 2 (sS 1 (sR 104 0 94 5 sL) (sR 3094 0 84 4 sL)) (sS 1 sL (sR 716 1 97 3 sL)))) (sR 101 5 116 5 sL))) (sS 2 (sS 1 (sR 100 0 97 5 sL) (sR 1318 14 110 5 sL)) (sS 1 (sE (sS 2 (sS 1 (sR 3 8 94 7 sL) sL) (sS 1 (sR 4 0 84 6 sL) sL))) (sR 1286 14 84 6 sL)))))) (sR 3378 0 84 4 sL)) 9 (((expand 9 (c4V.drop 5)).drop 13).take 2) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c4_n87 : ANL 8 ((expand 8 (((expand 9 (c4V.drop 5)).drop 15).take 1)).take 22) :=
  snd_use (sS 11 (sS 5 (sS 2 (sS 1 (sR 1330 8 84 5 sL) (sR 1330 0 84 5 sL)) (sS 1 (sR 1314 0 110 6 sL) (sS 1 (sR 1322 0 84 5 sL) (sR 3354 0 84 4 sL)))) (sS 3 (sS 1 (sR 1338 0 84 3 sL) (sS 1 (sR 1042 0 110 7 sL) (sR 1330 8 84 5 sL))) (sS 1 (sR 1826 0 110 6 sL) (sS 1 (sR 144 1 84 8 sL) (sR 1170 1 110 7 sL))))) (sS 5 (sS 2 (sS 1 (sR 1266 1 95 5 sL) (sR 1314 14 110 6 sL)) (sS 1 (sR 1382 0 110 4 sL) (sS 1 (sR 3378 0 84 4 sL) (sR 1298 8 110 6 sL)))) (sS 3 (sS 1 (sR 1330 8 84 5 sL) (sS 1 (sR 1024 1 114 8 (sR 2 11 140 8 (sE (sS 16 (sS 8 (sS 4 (sS 2 (sS 1 (sR 1314 0 84 5 sL) (sR 1314 0 84 5 sL)) (sS 1 sL (sR 3378 0 84 3 sL))) (sS 2 (sS 1 (sR 1338 0 84 3 sL) (sR 1318 0 84 4 sL)) (sS 1 (sR 1314 0 84 5 sL) sL))) (sS 4 (sS 2 (sS 1 sL (sR 1382 0 110 3 sL)) (sS 1 (sR 1319 9 110 3 sL) sL)) (sS 2 (sS 1 (sR 1330 0 84 4 sL) (sR 1314 0 84 5 sL)) sL))) (sS 8 (sS 4 (sS 2 sL (sS 1 (sR 1314 0 84 5 sL) sL)) (sS 2 (sS 1 sL (sR 1314 0 84 5 sL)) sL)) (sS 4 (sS 2 (sS 1 (sR 32 0 84 5 sL) sL) sL) sL)))))) (sE (sS 3 (sS 1 (sR 1330 0 84 4 sL) (sS 1 sL (sR 144 1 84 7 sL))) (sS 1 (sR 2 0 84 7 sL) (sS 1 (sR 8 15 84 6 sL) (sR 1298 0 84 5 sL))))))) (sS 1 (sR 68 0 110 6 sL) (sS 1 (sR 70 0 110 6 sL) (sR 1170 1 110 7 (sE (sS 3 (sS 1 (sR 3250 1 84 4 sL) sL) sL)))))))) 8 ((expand 8 (((expand 9 (c4V.drop 5)).drop 15).take 1)).take 22) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c4_n88 : ANL 8 (((expand 8 (((expand 9 (c4V.drop 5)).drop 15).take 1)).drop 22).take 26) :=
  snd_use (sS 13 (sS 6 (sS 3 (sS 1 (sR 102 0 110 5 sL) (sS 1 (sR 84 0 97 5 sL) (sE (sS 4 (sS 2 (sS 1 sL (sR 144 1 84 7 sL)) sL) (sS 2 (sS 1 (sR 70 0 110 5 sL) (sR 1382 0 110 3 sL)) (sS 1 (sR 716 1 97 3 sL) sL)))))) (sS 1 (sR 77 5 97 5 sL) (sS 1 (sR 1330 8 84 5 sL) (sR 1382 0 110 3 sL)))) (sS 3 (sS 1 (sR 2 0 84 8 sL) (sS 1 (sR 1318 9 84 5 sL) (sE (sS 2 (sS 1 (sR 144 1 84 7 sL) (sR 70 0 110 5 sL)) sL)))) (sS 2 (sS 1 (sR 1382 0 110 3 sL) (sR 70 1 110 6 sL)) (sS 1 (sR 1330 8 84 5 sL) (sR 1330 8 84 5 sL))))) (sS 6 (sS 3 (sS 1 (sR 1366 0 110 4 sL) (sS 1 (sR 1330 8 84 5 sL) (sR 310 9 84 4 sL))) (sS 1 (sE (sS 1 sL (sS 1 sL (sR 1382 0 110 3 sL)))) (sS 1 (sR 1050 8 84 6 sL) (sR 100 0 97 5 sL)))) (sS 3 (sS 1 (sR 1298 8 110 6 sL) (sS 1 (sR 1330 8 84 5 sL) (sR 1298 8 110 6 sL))) (sS 2 (sS 1 (sR 1074 8 84 5 sL) (sR 520 14 95 7 sL)) (sS 1 (sR 1042 1 110 7 sL) (sR 1074 0 110 6 sL)))))) 8 (((expand 8 (((expand 9 (c4V.drop 5)).drop 15).take 1)).drop 22).take 26) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c4_n89 : ANL 8 ((expand 8 (((expand 9 (c4V.drop 5)).drop 15).take 1)).drop 48) :=
  snd_use (sS 3 (sS 1 (sR 1826 14 110 6 sL) (sS 1 (sR 1330 0 84 5 sL) (sR 1330 8 84 5 sL))) (sS 2 (sS 1 (sR 1298 0 84 6 sL) (sR 1330 8 84 5 sL)) (sS 1 (sR 1330 0 94 5 sL) (sR 1330 8 84 5 sL)))) 8 ((expand 8 (((expand 9 (c4V.drop 5)).drop 15).take 1)).drop 48) (by decide +kernel)

theorem c4_n86 : ANL 8 (expand 8 (((expand 9 (c4V.drop 5)).drop 15).take 1)) := by
  apply anl_first (expand 8 (((expand 9 (c4V.drop 5)).drop 15).take 1)) 22 c4_n87
  apply anl_next (expand 8 (((expand 9 (c4V.drop 5)).drop 15).take 1)) 22 26 c4_n88
  exact c4_n89

set_option maxRecDepth 100000 in
theorem c4_n85g : (((expand 9 (c4V.drop 5)).drop 15).take 1).all (fun ws => !(ws == [M60])) = true := by decide +kernel

theorem c4_n85 : ANL 9 (((expand 9 (c4V.drop 5)).drop 15).take 1) :=
  anl_expand (k := 7) c4_n85g c4_n86

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c4_n90 : ANL 9 (((expand 9 (c4V.drop 5)).drop 16).take 5) :=
  snd_use (sS 2 (sS 1 (sE (sS 5 (sS 2 (sS 1 (sE (sS 4 (sS 2 (sS 1 (sR 1338 0 84 3 sL) sL) (sS 1 (sR 1318 0 84 4 sL) sL)) (sS 2 (sS 1 sL (sE (sS 2 (sS 1 sL (sR 1286 0 84 4 sL)) sL))) (sS 1 sL (sR 276 0 84 5 sL))))) sL) (sS 1 (sR 1338 0 84 3 sL) (sS 1 (sE (sS 2 (sS 1 sL (sR 1170 1 114 6 sL)) (sS 1 (sR 2 15 114 7 sL) sL))) (sE (sS 3 (sS 1 (sR 1318 0 84 4 sL) (sS 1 sL (sR 3 8 94 7 sL))) (sS 1 (sR 1170 1 114 6 sL) (sS 1 (sR 1031 9 140 5 sL) (sR 1286 0 84 5 sL)))))))) (sS 3 (sS 1 (sE (sS 2 (sS 1 sL (sR 1338 0 84 3 sL)) (sS 1 (sR 7 9 110 6 sL) (sR 1170 1 147 6 sL)))) (sS 1 (sR 1322 0 84 5 sL) (sE (sS 2 (sS 1 sL (sR 75 14 94 4 sL)) (sS 1 (sR 1031 9 140 5 sL) (sS 1 sL (sR 1031 9 140 5 sL))))))) (sS 1 (sE (sS 3 (sS 1 (sE (sS 2 (sS 1 sL (sR 1286 0 84 4 sL)) sL)) (sS 1 sL (sR 2 15 114 7 sL))) (sS 2 (sS 1 (sR 1286 0 84 5 sL) (sR 7 9 110 6 sL)) (sS 1 (sR 15 14 115 4 sL) sL)))) (sS 1 (sR 1298 8 110 6 sL) (sR 1298 0 84 6 sL)))))) (sE (sS 8 (sS 4 (sS 2 (sS 1 (sR 3354 0 84 4 sL) (sR 3354 0 84 4 sL)) (sS 1 (sR 1242 1 95 5 sL) (sR 3378 0 84 4 sL))) (sS 2 (sS 1 (sR 3090 0 84 6 sL) sL) (sS 1 (sE (sS 1 sL (sS 1 (sR 70 0 110 5 sL) sL))) (sR 84 0 97 5 sL)))) (sS 4 (sS 2 (sS 1 (sR 1314 0 110 6 sL) (sR 1318 14 110 5 sL)) (sS 1 (sR 70 1 110 6 sL) (sR 1366 0 110 4 sL))) (sS 2 (sS 1 sL (sR 1050 8 84 6 sL)) (sS 1 (sR 716 1 97 4 sL) (sE (sS 3 (sS 1 (sR 1178 1 84 5 sL) (sS 1 sL (sR 84 0 97 5 sL))) (sS 2 (sS 1 sL (sR 2063 15 115 3 sL)) sL))))))))) (sS 1 (sE (sS 6 (sS 3 (sS 1 (sR 3378 0 84 4 sL) (sS 1 (sE (sS 3 (sS 1 (sR 1315 8 94 5 sL) (sS 1 (sR 3090 0 84 5 sL) sL)) (sS 1 sL (sS 1 (sR 4 0 84 6 sL) sL)))) (sR 1330 8 84 5 sL))) (sS 1 (sR 1315 8 94 5 sL) (sS 1 (sR 1091 10 110 6 sL) (sE (sS 4 (sS 2 (sS 1 (sR 1338 0 84 3 sL) sL) (sS 1 sL (sR 1314 0 84 5 sL))) (sS 2 (sS 1 (sR 1219 11 95 5 sL) (sR 1091 10 95 5 sL)) (sS 1 sL (sR 1298 0 84 5 sL)))))))) (sS 3 (sS 1 (sE (sS 2 (sS 1 (sR 70 0 110 5 sL) (sR 1059 8 94 5 sL)) (sS 1 sL (sS 1 (sR 1027 8 94 6 sL) (sR 7 9 110 6 sL))))) (sS 1 (sR 1318 14 110 5 sL) (sR 4 0 140 7 sL))) (sS 1 (sE (sS 3 (sS 1 (sR 3346 0 84 4 sL) (sS 1 (sR 4 0 84 6 sL) (sR 1302 0 84 4 sL))) (sS 2 (sS 1 (sR 1315 8 94 5 sL) sL) (sS 1 (sR 1027 8 94 6 sL) (sR 4 0 140 6 sL))))) (sS 1 (sR 3346 0 84 5 sL) (sR 1286 14 84 6 sL)))))) (sS 1 (sE (sS 6 (sS 3 (sS 1 (sR 1330 0 84 5 sL) (sS 1 (sE (sS 3 (sS 1 (sR 1379 10 94 4 sL) (sS 1 (sR 3090 0 84 5 sL) sL)) (sS 1 sL (sS 1 (sR 12 0 84 5 sL) (sR 64 0 110 6 sL))))) (sR 1330 0 84 5 sL))) (sS 1 (sR 1379 10 94 4 sL) (sS 1 (sE (sS 3 (sS 1 (sR 3090 0 84 5 sL) (sS 1 (sR 1362 0 94 4 sL) sL)) (sS 1 sL (sS 1 sL (sE (sS 2 (sS 1 sL (sR 1298 0 84 4 sL)) sL)))))) (sE (sS 4 (sS 2 (sS 1 sL (sR 1330 0 84 4 sL)) (sS 1 sL (sR 1319 9 110 3 sL))) (sS 2 (sS 1 sL (sE (sS 2 (sS 1 sL (sR 1298 0 84 4 sL)) sL))) (sS 1 (sR 1298 0 110 5 sL) sL))))))) (sS 3 (sS 1 (sE (sS 3 (sS 1 (sR 1074 0 84 5 sL) (sS 1 (sR 144 1 84 7 sL) sL)) (sS 1 sL (sS 1 sL (sR 2 15 114 7 sL))))) (sS 1 (sR 1314 14 110 6 sL) (sE (sS 3 (sS 1 (sR 1330 0 84 5 sL) (sS 1 (sR 64 0 132 6 sL) sL)) (sS 1 sL (sS 1 (sR 1024 0 140 7 sL) sL)))))) (sS 1 (sE (sS 3 (sS 1 (sR 1330 0 84 5 sL) (sS 1 (sR 12 0 84 5 sL) (sR 1298 0 84 5 sL))) (sS 2 (sS 1 (sR 1379 10 94 4 sL) (sE (sS 2 (sS 1 sL (sR 1298 0 84 4 sL)) sL))) (sS 1 sL (sR 1024 0 140 7 sL))))) (sS 1 (sR 1298 10 110 6 sL) (sE (sS 3 (sS 1 (sR 1298 0 84 5 sL) (sS 1 (sR 64 0 110 6 sL) (sR 1347 10 94 4 sL))) (sS 2 (sS 1 sL (sR 2 15 114 7 sL)) (sS 1 (sR 15 14 115 4 sL) sL))))))))) (sR 1315 8 110 6 sL)))) 9 (((expand 9 (c4V.drop 5)).drop 16).take 5) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c4_n91 : ANL 9 (((expand 9 (c4V.drop 5)).drop 21).take 6) :=
  snd_use (sS 3 (sS 1 (sR 1834 0 84 6 sL) (sS 1 (sE (sS 6 (sS 3 (sS 1 (sR 3354 8 84 4 sL) (sS 1 (sE (sS 3 (sS 1 (sR 3090 0 84 5 sL) (sS 1 (sR 4 0 84 6 sL) sL)) (sS 1 sL (sS 1 sL (sR 8 0 131 6 sL))))) (sR 1042 0 110 7 sL))) (sS 1 (sR 1091 10 110 6 sL) (sS 1 (sR 3091 8 94 5 sL) (sE (sS 2 (sS 1 sL (sR 70 0 110 5 sL)) sL))))) (sS 3 (sS 1 (sR 11 8 94 6 sL) (sS 1 (sE (sS 3 (sS 1 sL (sS 1 (sR 1338 0 84 3 sL) (sR 1299 8 94 4 sL))) (sS 2 sL (sS 1 (sR 75 14 94 4 sL) (sR 1050 0 95 5 sL))))) (sR 1318 14 110 5 sL))) (sS 1 (sR 3082 0 95 6 sL) (sS 1 (sR 3098 0 84 5 sL) (sR 1032 14 95 7 sL)))))) (sR 3098 0 84 6 sL))) (sS 1 (sR 1314 0 110 7 (sS 1 (sR 1834 0 84 6 sL) (sE (sS 3 sL (sS 2 sL (sS 1 sL (sR 2052 0 84 4 sL))))))) (sS 1 (sE (sS 6 (sS 3 (sS 1 sL (sS 1 (sR 1826 0 110 6 sL) (sR 3354 0 84 4 sL))) (sS 1 (sR 1314 0 84 6 sL) (sS 1 (sR 1027 9 110 7 sL) (sR 3347 8 94 3 sL)))) (sS 3 (sS 1 sL (sS 1 sL (sR 3354 0 84 4 sL))) (sS 1 (sR 2699 8 95 4 sL) (sS 1 (sR 1323 8 140 4 sL) (sR 1290 14 84 6 sL)))))) (sR 3354 0 84 4 sL)))) 9 (((expand 9 (c4V.drop 5)).drop 21).take 6) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c4_n92 : ANL 9 (((expand 9 (c4V.drop 5)).drop 27).take 2) :=
  snd_use (sS 1 (sE (sS 26 (sS 13 (sS 6 (sS 3 (sS 1 (sR 310 0 84 4 sL) (sS 1 (sR 310 0 110 4 sL) (sR 3378 0 84 4 sL))) (sS 1 (sR 3130 0 84 3 sL) (sS 1 (sE (sS 3 (sS 1 (sR 1318 0 84 5 sL) sL) (sS 1 (sR 1027 8 114 6 sL) (sS 1 sL (sR 2 15 114 7 sL))))) (sR 1042 0 114 7 sL)))) (sS 3 (sS 1 (sR 1042 15 84 7 sL) (sS 1 (sR 1042 1 132 7 sL) (sE (sS 4 sL (sS 2 (sS 1 (sR 3098 0 84 4 sL) (sR 144 1 84 7 sL)) (sS 1 (sR 2 15 114 7 sL) (sR 3098 0 84 4 sL))))))) (sS 2 (sS 1 (sR 144 1 84 8 sL) (sE (sS 2 (sS 1 sL (sR 1170 1 114 6 sL)) (sS 1 (sR 2 15 114 7 sL) sL)))) (sS 1 (sR 1242 1 95 5 sL) (sR 1382 0 110 4 sL))))) (sS 6 (sS 3 (sS 1 (sE (sS 3 (sS 1 (sR 1074 0 84 5 sL) (sS 1 (sR 144 1 84 7 sL) sL)) (sS 1 sL (sS 1 sL (sR 2 15 114 7 sL))))) (sS 1 (sE (sS 3 (sS 1 (sR 1382 0 110 4 sL) (sS 1 (sR 144 1 84 7 sL) sL)) (sS 1 (sR 1382 0 110 4 sL) (sS 1 sL (sR 2 15 114 7 sL))))) (sR 1091 15 132 6 sL))) (sS 1 (sE (sS 2 (sS 1 sL (sR 144 1 84 7 sL)) sL)) (sS 1 (sR 3090 1 84 6 sL) (sR 3090 0 84 6 sL)))) (sS 3 (sS 1 (sE (sS 2 (sS 1 (sR 144 1 84 7 sL) sL) (sS 1 sL (sR 91 15 94 4 sL)))) (sS 1 (sR 3090 0 84 6 sL) (sR 1042 9 84 7 sL))) (sS 2 (sS 1 (sR 1351 10 110 4 sL) (sE (sS 2 (sS 1 (sR 192 1 95 6 sL) (sR 3106 0 84 5 sL)) (sS 1 sL (sR 8 15 114 6 sL))))) (sS 1 (sR 1032 1 114 7 sL) (sR 256 0 84 7 sL)))))) (sS 13 (sS 6 (sS 3 (sS 1 (sR 3130 0 84 3 sL) (sS 1 (sR 2699 8 95 4 sL) sL)) (sS 1 sL (sS 1 (sR 1091 10 110 6 sL) (sR 1603 10 110 6 sL)))) (sS 3 (sS 1 (sR 75 14 94 4 sL) (sS 1 (sR 136 1 114 7 sL) (sE (sS 2 (sS 1 sL (sR 144 1 84 7 sL)) (sS 1 sL (sR 2 15 114 7 sL)))))) (sS 2 (sS 1 (sR 16 0 114 7 sL) (sE (sS 1 (sR 1242 1 95 5 sL) sL))) (sS 1 (sE (sS 17 (sS 8 (sS 4 (sS 2 (sS 1 (sR 310 0 84 4 sL) (sR 310 0 110 4 sL)) (sS 1 (sR 3354 0 84 3 sL) (sR 3130 0 84 3 sL))) (sS 2 sL (sS 1 (sR 144 1 84 7 sL) sL))) (sS 4 (sS 2 (sS 1 (sR 1178 1 84 5 sL) sL) sL) (sS 2 (sS 1 sL (sR 1042 9 114 6 sL)) (sS 1 sL (sS 1 (sR 1291 8 94 4 sL) sL))))) (sS 9 (sS 4 (sS 2 sL (sS 1 sL (sE (sS 2 sL (sS 1 sL (sR 276 0 89 4 sL)))))) (sS 2 (sS 1 (sR 16 0 114 6 sL) sL) (sS 1 (sR 75 14 94 4 sL) sL))) (sS 4 sL (sS 2 sL (sS 1 (sE (sS 1 (sR 144 1 84 6 sL) sL)) sL)))))) (sE (sS 2 (sS 1 (sR 144 1 84 7 sL) sL) (sS 1 (sR 3090 0 84 5 sL) sL))))))) (sS 7 (sS 3 (sS 1 (sE (sS 5 (sS 2 (sS 1 sL (sR 144 1 84 7 sL)) (sS 1 sL (sS 1 (sR 260 0 84 6 sL) (sR 75 14 94 4 sL)))) (sS 3 (sS 1 sL (sS 1 (sE (sS 1 sL (sR 276 0 84 4 sL))) sL)) sL))) (sS 1 (sR 2 15 114 8 sL) (sE (sS 2 (sS 1 (sR 144 1 84 7 sL) (sR 1318 4 110 5 sL)) (sS 1 sL (sS 1 (sR 3130 0 84 3 sL) sL)))))) (sS 2 (sS 1 (sE (sS 4 (sS 2 (sS 1 (sR 3098 0 84 4 sL) sL) (sS 1 sL (sR 2 15 114 7 sL))) sL)) (sE (sS 1 (sR 144 1 84 7 sL) sL))) (sS 1 (sR 1050 0 114 6 sL) (sE (sS 3 (sS 1 (sR 3098 0 84 4 sL) (sS 1 (sR 1043 9 114 5 sL) sL)) (sS 1 sL (sS 1 sL (sR 1042 0 147 6 sL)))))))) (sS 3 (sS 1 (sE (sS 2 (sS 1 sL (sR 3130 0 84 3 sL)) (sS 1 sL (sR 2 15 114 7 sL)))) (sS 1 (sR 3090 1 84 6 sL) (sR 1042 0 114 7 sL))) (sS 2 (sS 1 (sR 1042 0 114 7 sL) (sR 3098 0 84 5 sL)) (sS 1 (sR 1042 0 114 7 sL) sL))))))) (sE (sS 5 (sS 2 (sS 1 (sR 3130 0 84 3 sL) (sR 1170 1 110 7 sL)) (sS 1 (sE (sS 2 (sS 1 (sR 70 0 110 5 sL) (sR 1059 8 94 5 sL)) (sS 1 sL (sS 1 (sR 1027 8 94 6 sL) (sR 7 9 110 6 sL))))) (sS 1 (sR 1318 4 110 5 sL) (sE (sS 3 (sS 1 (sR 3130 0 84 3 sL) (sS 1 (sR 192 1 95 6 sL) (sR 1059 8 94 5 sL))) (sS 1 (sR 1315 8 94 5 sL) (sS 1 sL (sR 75 14 114 4 sL)))))))) (sS 3 (sS 1 (sE (sS 2 sL (sS 1 (sR 1298 0 84 5 sL) sL))) (sS 1 (sR 1027 11 140 7 sL) (sR 260 0 84 6 sL))) (sS 1 (sR 1318 14 110 5 sL) (sS 1 (sE (sS 3 (sS 1 (sR 4 0 84 6 sL) (sS 1 (sR 1302 0 84 4 sL) (sR 1027 8 94 6 sL))) (sS 1 sL (sS 1 sL (sR 8 15 84 6 sL))))) (sE (sS 3 (sS 1 (sR 3130 0 84 3 sL) (sS 1 (sR 7 9 110 6 sL) (sR 1286 0 84 5 sL))) (sS 1 (sR 75 14 114 4 sL) (sS 1 sL (sR 15 14 115 4 sL))))))))))) 9 (((expand 9 (c4V.drop 5)).drop 27).take 2) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c4_n93 : ANL 9 (((expand 9 (c4V.drop 5)).drop 29).take 2) :=
  snd_use (sS 1 (sE (sS 6 (sS 3 (sS 1 (sR 3378 0 84 4 sL) (sS 1 (sR 1266 1 95 5 sL) (sR 1382 0 110 4 sL))) (sS 1 (sR 1318 4 110 5 sL) (sS 1 (sR 1351 10 110 4 sL) (sE (sS 2 (sS 1 (sR 240 1 95 5 sL) sL) sL))))) (sS 3 (sS 1 (sR 256 0 84 7 sL) (sS 1 (sR 1074 1 110 6 sL) (sR 1123 10 94 5 sL))) (sS 1 (sR 160 14 110 7 sL) (sS 1 (sE (sS 3 (sS 1 (sR 3354 0 84 3 sL) (sS 1 (sR 1266 1 95 5 sL) (sR 1291 8 94 4 sL))) sL)) (sE (sS 2 (sS 1 (sR 8 15 114 6 sL) sL) sL))))))) (sR 3354 0 84 4 sL)) 9 (((expand 9 (c4V.drop 5)).drop 29).take 2) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c4_n96 : ANL 8 ((expand 8 (((expand 9 (c4V.drop 5)).drop 31).take 1)).take 22) :=
  snd_use (sS 11 (sS 5 (sS 2 (sS 1 (sR 310 0 84 4 sL) (sR 1330 0 84 5 sL)) (sS 1 (sR 1314 0 110 6 sL) (sS 1 (sR 1330 8 84 5 sL) (sR 3378 0 84 4 sL)))) (sS 3 (sS 1 (sR 1338 0 84 3 sL) (sS 1 (sE (sS 4 (sS 2 (sS 1 (sR 1298 0 84 5 sL) sL) (sS 1 sL (sR 3 8 94 7 sL))) (sS 2 sL (sS 1 (sR 75 14 94 4 sL) (sR 1298 0 84 5 sL))))) (sR 1330 8 84 5 sL))) (sS 1 (sR 1826 0 140 6 sL) (sS 1 (sE (sS 4 (sS 2 (sS 1 (sR 54 0 84 4 sL) sL) (sS 1 (sR 54 0 84 4 sL) (sR 3 8 94 7 sL))) (sS 2 (sS 1 (sR 75 14 94 4 sL) (sR 1298 0 84 5 sL)) (sS 1 sL (sR 3 8 94 7 sL))))) (sR 104 0 94 5 sL))))) (sS 5 (sS 2 (sS 1 (sR 1379 10 110 4 sL) (sR 1330 8 84 5 sL)) (sS 1 (sR 3378 0 84 4 sL) (sS 1 (sE (sS 5 (sS 2 (sS 1 (sR 1318 0 110 5 sL) (sE (sS 2 (sS 1 sL (sE (sS 1 sL (sS 1 (sR 256 0 84 4 sL) sL)))) (sS 2 sL (sR 256 0 84 5 sL))))) (sS 1 (sE (sS 1 (sR 1314 0 84 4 sL) sL)) (sS 1 (sR 131 8 95 7 sL) (sR 1091 10 95 5 sL)))) (sS 2 (sS 1 (sR 1318 0 84 5 sL) sL) (sS 1 (sR 3 8 94 7 sL) (sS 1 (sE (sS 1 sL (sR 3 8 94 6 sL))) (sR 1298 0 84 5 sL)))))) (sR 1298 8 110 6 sL)))) (sS 3 (sS 1 (sR 1330 8 84 5 sL) (sS 1 (sR 1379 10 94 3 sL) (sR 3 8 94 8 sL))) (sS 1 (sR 1315 8 110 5 sL) (sS 1 (sE (sS 2 (sS 1 sL (sR 3 8 94 7 sL)) sL)) (sR 1379 10 94 3 sL)))))) 8 ((expand 8 (((expand 9 (c4V.drop 5)).drop 31).take 1)).take 22) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c4_n97 : ANL 8 (((expand 8 (((expand 9 (c4V.drop 5)).drop 31).take 1)).drop 22).take 16) :=
  snd_use (sS 8 (sS 4 (sS 2 (sS 1 (sE (sS 17 (sS 8 (sS 4 (sS 2 (sS 1 (sR 54 0 84 4 sL) (sR 96 0 94 5 sL)) sL) (sS 2 (sS 1 (sR 3122 0 84 4 sL) (sR 1338 0 84 3 sL)) sL)) (sS 4 (sS 2 (sS 1 sL (sR 1127 10 110 3 sL)) (sS 1 sL (sR 324 0 97 5 sL))) (sS 2 (sS 1 (sR 1123 10 94 3 sL) sL) sL))) (sS 8 (sS 4 (sS 2 (sS 1 (sR 1091 10 94 5 sL) sL) (sS 1 (sR 1063 9 110 5 sL) (sR 3090 0 84 5 sL))) (sS 2 sL (sS 1 sL (sR 75 14 94 4 sL)))) (sS 4 (sS 2 (sS 1 (sR 3 8 94 7 sL) sL) sL) sL)))) (sE (sS 3 (sS 1 (sR 1330 0 84 5 sL) sL) (sS 2 (sS 1 (sR 75 14 94 4 sL) (sR 1298 0 84 5 sL)) (sS 1 sL (sR 3 8 94 7 sL)))))) (sS 1 (sR 1330 8 84 5 sL) (sR 1314 0 84 6 sL))) (sS 2 (sS 1 (sR 1330 8 84 5 sL) (sR 1330 8 84 5 sL)) (sS 1 (sE (sS 19 (sS 9 (sS 4 (sS 2 (sS 1 (sR 1314 0 84 5 sL) (sR 1314 0 84 5 sL)) (sS 1 (sE (sS 2 (sS 1 sL (sE (sS 1 sL (sS 1 (sR 256 0 84 4 sL) sL)))) (sS 2 sL (sR 256 0 110 5 sL)))) (sR 3370 0 84 3 sL))) (sS 2 (sS 1 (sR 1338 0 84 3 sL) sL) (sS 1 (sR 1314 0 84 5 sL) (sS 1 sL (sR 40 0 84 5 sL))))) (sS 5 (sS 2 (sS 1 (sR 1379 10 94 3 sL) (sR 1319 9 110 3 sL)) (sS 1 (sE (sS 2 (sS 1 sL (sE (sS 1 sL (sS 1 (sR 256 0 84 4 sL) sL)))) (sS 2 sL (sR 256 0 84 5 sL)))) (sS 1 sL (sR 1314 0 84 5 sL)))) (sS 2 (sS 1 sL (sR 1314 0 84 5 sL)) (sS 1 (sR 1314 0 84 5 sL) (sS 1 (sE (sS 2 (sS 1 (sE (sS 1 sL (sS 1 (sR 256 0 84 4 sL) sL))) (sE (sS 1 sL (sS 1 (sR 256 0 84 4 sL) sL)))) (sS 1 (sR 256 0 84 5 sL) (sE (sS 2 sL (sS 1 sL (sR 256 0 84 4 sL))))))) (sR 75 14 94 4 sL)))))) (sS 9 (sS 4 sL (sS 2 (sS 1 (sR 2059 8 94 4 sL) sL) sL)) (sS 5 (sS 2 (sS 1 (sR 256 0 84 6 sL) (sR 32 0 84 5 sL)) (sS 1 (sR 1282 0 84 5 sL) (sS 1 (sR 1314 0 84 5 sL) (sR 1314 0 94 5 sL)))) (sS 2 (sS 1 (sR 1314 0 84 5 sL) (sR 1314 0 94 5 sL)) (sS 1 (sR 1314 0 84 5 sL) (sS 1 (sR 1314 0 84 5 sL) sL))))))) (sR 1330 8 84 5 sL)))) (sS 4 (sS 2 (sS 1 (sE (sS 5 (sS 2 (sS 1 (sR 1314 0 84 5 sL) (sR 1379 10 94 3 sL)) (sS 1 (sE (sS 1 (sR 1314 0 84 4 sL) sL)) (sS 1 (sR 1063 9 110 5 sL) (sR 1314 0 94 5 sL)))) (sS 3 (sS 1 (sR 75 14 94 4 sL) sL) (sS 1 (sR 1314 0 84 5 sL) (sS 1 sL (sR 1280 0 84 6 sL)))))) (sR 75 14 94 5 sL)) (sS 1 (sR 1330 8 84 5 sL) (sR 1251 11 95 5 sL))) (sS 2 (sS 1 (sR 3098 0 84 5 sL) (sE (sS 3 (sS 1 (sR 3 8 94 7 sL) (sS 1 sL (sR 1091 10 95 5 sL))) (sS 1 sL (sS 1 (sR 75 14 94 4 sL) (sR 1050 0 95 5 sL)))))) (sS 1 (sR 8 0 95 7 sL) (sR 1323 8 140 4 sL))))) 8 (((expand 8 (((expand 9 (c4V.drop 5)).drop 31).take 1)).drop 22).take 16) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c4_n98 : ANL 8 (((expand 8 (((expand 9 (c4V.drop 5)).drop 31).take 1)).drop 38).take 16) :=
  snd_use (sS 8 (sS 4 (sS 2 (sS 1 (sR 1314 8 84 6 (sS 3 (sS 1 (sR 16 0 84 5 sL) (sS 1 sL (sR 1315 8 116 5 sL))) sL)) (sE (sS 2 sL (sS 1 sL (sS 1 (sR 1050 0 84 5 sL) (sR 3 8 94 7 sL)))))) (sS 1 (sR 1123 10 94 5 sL) (sR 75 14 94 4 sL))) (sS 2 (sS 1 (sR 3 8 94 8 sL) (sR 1330 8 84 5 sL)) (sS 1 (sE (sS 4 (sS 2 (sS 1 sL (sR 3 8 94 7 sL)) (sS 1 (sE (sS 1 sL (sR 3 8 94 6 sL))) sL)) (sS 2 (sS 1 sL (sR 75 14 94 4 sL)) (sS 1 (sR 3 8 94 7 sL) (sR 1298 0 84 5 sL))))) (sR 1298 0 110 6 sL)))) (sS 4 (sS 2 (sS 1 (sR 1074 8 84 5 sL) (sR 1298 0 84 5 sL)) (sS 1 (sR 1330 8 84 5 sL) (sE (sS 2 sL (sS 1 sL (sS 1 sL (sR 1043 8 94 5 sL))))))) (sS 2 (sS 1 (sR 40 0 95 6 sL) (sR 1314 8 94 6 sL)) (sS 1 (sR 1330 4 84 5 sL) (sR 1322 0 84 5 sL))))) 8 (((expand 8 (((expand 9 (c4V.drop 5)).drop 31).take 1)).drop 38).take 16) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c4_n99 : ANL 8 ((expand 8 (((expand 9 (c4V.drop 5)).drop 31).take 1)).drop 54) :=
  snd_use (sS 2 (sS 1 (sR 1314 8 84 6 sL) (sR 1330 8 84 5 sL)) (sS 1 (sE (sS 2 sL (sS 1 sL (sS 1 (sR 75 14 94 4 sL) (sR 1298 0 84 5 sL))))) (sR 1330 8 84 5 sL))) 8 ((expand 8 (((expand 9 (c4V.drop 5)).drop 31).take 1)).drop 54) (by decide +kernel)

theorem c4_n95 : ANL 8 (expand 8 (((expand 9 (c4V.drop 5)).drop 31).take 1)) := by
  apply anl_first (expand 8 (((expand 9 (c4V.drop 5)).drop 31).take 1)) 22 c4_n96
  apply anl_next (expand 8 (((expand 9 (c4V.drop 5)).drop 31).take 1)) 22 16 c4_n97
  apply anl_next (expand 8 (((expand 9 (c4V.drop 5)).drop 31).take 1)) 38 16 c4_n98
  exact c4_n99

set_option maxRecDepth 100000 in
theorem c4_n94g : (((expand 9 (c4V.drop 5)).drop 31).take 1).all (fun ws => !(ws == [M60])) = true := by decide +kernel

theorem c4_n94 : ANL 9 (((expand 9 (c4V.drop 5)).drop 31).take 1) :=
  anl_expand (k := 7) c4_n94g c4_n95

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c4_n100 : ANL 9 (((expand 9 (c4V.drop 5)).drop 32).take 4) :=
  snd_use (sS 2 (sS 1 (sE (sS 6 (sS 3 (sS 1 (sR 1338 0 84 3 sL) (sS 1 (sE (sS 3 (sS 1 sL (sS 1 (sR 4 0 84 6 sL) sL)) (sS 1 sL (sS 1 (sR 8 0 131 6 sL) (sR 4 0 84 6 sL))))) (sE (sS 4 (sS 2 (sS 1 (sR 1338 0 84 3 sL) sL) (sS 1 sL (sR 1314 0 84 5 sL))) (sS 2 (sS 1 (sR 1219 11 95 5 sL) (sR 1091 10 95 5 sL)) (sS 1 sL (sR 1298 0 84 5 sL))))))) (sS 1 (sR 1315 8 94 5 sL) (sS 1 (sE (sS 2 (sS 1 (sR 70 0 110 5 sL) sL) sL)) (sE (sS 3 (sS 1 (sR 1338 0 84 3 sL) (sS 1 sL (sR 1299 8 94 4 sL))) (sS 2 sL (sS 1 (sR 75 14 94 4 sL) (sR 1050 0 95 5 sL)))))))) (sS 3 (sS 1 (sE (sS 2 sL (sS 1 (sR 1298 0 84 5 sL) sL))) (sS 1 (sR 1318 14 110 5 sL) (sR 1219 11 95 6 sL))) (sS 1 (sR 1032 14 95 7 sL) (sS 1 (sE (sS 3 (sS 1 (sR 1338 0 84 3 sL) (sS 1 (sR 4 0 84 6 sL) sL)) (sS 1 sL (sS 1 sL (sR 4 0 140 6 sL))))) (sR 260 0 84 6 sL)))))) (sE (sS 9 (sS 4 (sS 2 (sS 1 (sR 3378 0 84 4 sL) (sR 1826 0 140 6 sL)) (sS 1 (sR 40 0 84 6 sL) (sR 3378 0 84 4 sL))) (sS 2 (sS 1 (sR 1330 0 84 5 sL) (sE (sS 2 (sS 1 (sR 16 0 84 7 sL) (sR 3078 0 140 5 sL)) sL))) (sS 1 (sE (sS 2 (sS 1 (sR 3122 0 84 4 sL) sL) (sS 1 (sR 3090 0 84 5 sL) (sS 1 sL (sR 1043 8 94 5 sL))))) (sS 1 (sR 1314 0 84 6 sL) (sE (sS 5 (sS 2 (sS 1 (sE (sS 1 (sR 1314 0 84 4 sL) sL)) (sR 3370 0 84 3 sL)) (sS 1 (sR 40 0 84 5 sL) (sS 1 (sR 1314 0 84 5 sL) (sR 1314 0 84 5 sL)))) (sS 2 (sS 1 (sR 1314 0 84 5 sL) (sR 2059 8 94 4 sL)) (sS 1 sL (sS 1 sL (sR 256 0 110 6 sL)))))))))) (sS 5 (sS 2 (sS 1 (sE (sS 1 (sR 1314 0 84 5 sL) (sS 1 (sR 1314 0 84 5 sL) (sE (sS 2 sL (sS 1 sL (sR 276 0 84 4 sL))))))) (sE (sS 3 (sS 1 sL (sS 1 sL (sR 3078 0 140 5 sL))) (sS 2 (sS 1 sL (sR 1187 8 95 5 sL)) (sS 1 (sR 139 8 140 5 sL) sL))))) (sS 1 (sR 3098 0 84 5 sL) (sS 1 (sE (sS 3 sL (sS 1 sL (sS 1 sL (sR 1298 0 84 5 sL))))) (sR 1330 8 84 5 sL)))) (sS 2 (sS 1 (sE (sS 2 sL (sS 1 sL (sS 1 (sR 1050 0 84 5 sL) (sR 1051 8 94 4 sL))))) sL) (sS 1 (sR 1298 0 147 6 sL) (sS 1 (sE (sS 1 sL (sR 3 8 94 7 sL))) (sR 1298 0 110 6 sL)))))))) (sS 1 (sR 1827 8 110 6 sL) (sR 1318 9 84 6 sL))) 9 (((expand 9 (c4V.drop 5)).drop 32).take 4) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c4_n101 : ANL 9 (((expand 9 (c4V.drop 5)).drop 36).take 3) :=
  snd_use (sS 1 (sE (sS 6 (sS 3 (sS 1 (sR 310 0 110 4 sL) (sS 1 (sE (sS 2 (sS 1 (sR 3090 0 84 5 sL) sL) (sS 1 sL (sS 1 sL (sR 4 0 84 6 sL))))) (sR 1298 8 110 6 sL))) (sS 1 (sE (sS 3 (sS 1 (sR 3090 0 84 5 sL) (sS 1 (sR 1362 0 94 4 sL) sL)) (sS 1 sL (sS 1 sL (sE (sS 2 (sS 1 sL (sR 1298 0 84 4 sL)) sL)))))) (sS 1 (sR 1351 10 110 4 sL) (sE (sS 4 (sS 2 (sS 1 sL (sR 1042 1 110 6 sL)) sL) (sS 2 (sS 1 (sR 1127 10 110 3 sL) sL) sL)))))) (sS 3 (sS 1 (sE (sS 2 (sS 1 sL (sR 144 1 84 7 sL)) sL)) (sS 1 (sR 1298 8 110 6 sL) (sE (sS 3 (sS 1 (sR 1286 0 84 5 sL) (sS 1 sL (sR 2 0 84 7 sL))) (sS 2 sL (sS 1 sL (sR 260 0 84 5 sL))))))) (sS 1 (sR 1028 15 110 7 sL) (sS 1 (sE (sS 3 (sS 1 (sR 4 0 84 6 sL) (sS 1 (sR 1298 0 84 5 sL) (sE (sS 2 (sS 1 sL (sR 1298 0 84 4 sL)) sL)))) (sS 2 sL (sS 1 (sR 3 8 94 7 sL) (sR 4 0 140 6 sL))))) (sR 260 0 84 6 sL)))))) (sS 1 (sE (sS 6 (sS 3 (sS 1 (sE (sS 2 sL (sS 1 sL (sS 1 (sR 4 0 84 6 sL) sL)))) (sS 1 (sR 1330 8 84 5 sL) (sE (sS 3 (sS 1 (sR 3154 0 94 4 sL) (sS 1 (sR 1346 0 94 5 sL) (sR 3330 0 84 5 sL))) (sS 1 (sR 3142 0 115 4 sL) (sS 1 (sR 1286 0 84 5 sL) (sR 1330 8 84 5 sL))))))) (sS 1 (sR 3090 1 84 6 sL) (sS 1 (sR 1330 8 84 5 sL) (sR 3346 9 84 5 sL)))) (sS 3 (sS 1 (sR 1318 14 110 5 sL) (sS 1 (sR 1028 11 132 7 sL) (sR 1095 10 110 5 sL))) (sS 1 (sR 1318 4 110 5 sL) (sS 1 (sR 356 0 97 4 sL) (sE (sS 4 (sS 2 (sS 1 sL (sR 1330 8 84 5 sL)) (sS 1 sL (sR 1298 0 84 5 sL))) (sS 2 sL (sS 1 (sR 1286 4 84 5 sL) (sR 1351 10 110 3 sL)))))))))) (sR 1382 0 110 4 sL))) 9 (((expand 9 (c4V.drop 5)).drop 36).take 3) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c4_n104 : ANL 8 ((expand 8 (((expand 9 (c4V.drop 5)).drop 39).take 1)).take 22) :=
  snd_use (sS 11 (sS 5 (sS 2 (sS 1 (sR 1314 8 84 6 sL) (sR 3378 8 84 4 sL)) (sS 1 (sR 1318 0 110 5 sL) (sS 1 (sR 1318 0 110 5 sL) (sR 1382 0 110 4 sL)))) (sS 3 (sS 1 (sR 1286 0 84 6 sL) (sS 1 (sR 1318 4 110 5 sL) (sR 4 0 84 7 sL))) (sS 1 (sR 1028 11 84 7 (sE (sS 3 (sS 1 (sR 1319 9 110 3 sL) sL) sL))) (sS 1 (sR 3122 0 84 5 sL) (sR 1024 1 114 8 (sR 2 11 140 8 (sE (sS 16 (sS 8 (sS 4 (sS 2 (sS 1 (sR 1314 0 84 5 sL) (sR 1314 0 84 5 sL)) (sS 1 sL (sR 3378 0 84 3 sL))) (sS 2 (sS 1 (sR 1338 0 84 3 sL) (sR 1318 0 84 4 sL)) (sS 1 (sR 1314 0 84 5 sL) sL))) (sS 4 (sS 2 (sS 1 sL (sR 1382 0 110 3 sL)) (sS 1 (sR 1319 9 110 3 sL) sL)) (sS 2 (sS 1 (sR 1330 0 84 4 sL) (sR 1314 0 84 5 sL)) sL))) (sS 8 (sS 4 (sS 2 sL (sS 1 (sR 1314 0 84 5 sL) sL)) (sS 2 (sS 1 sL (sR 1314 0 84 5 sL)) sL)) (sS 4 (sS 2 (sS 1 (sR 32 0 84 5 sL) sL) sL) sL)))))))))) (sS 5 (sS 2 (sS 1 (sE (sS 3 (sS 1 (sR 1318 0 84 4 sL) (sS 1 sL (sR 3 8 94 7 sL))) (sS 1 (sR 1170 1 114 6 sL) (sS 1 (sR 1031 9 140 5 sL) (sR 1286 0 84 5 sL))))) (sR 3090 0 84 6 sL)) (sS 1 (sR 1315 8 94 5 sL) (sS 1 (sR 1314 0 84 6 sL) (sR 1318 4 110 5 sL)))) (sS 3 (sS 1 (sE (sS 4 (sS 2 (sS 1 (sR 16 0 84 7 sL) sL) sL) (sS 2 (sS 1 sL (sR 3378 0 84 3 sL)) (sS 1 (sR 2699 8 95 4 sL) sL)))) (sS 1 (sR 3091 8 94 5 sL) (sR 1318 4 110 5 sL))) (sS 1 (sR 3378 0 84 3 sL) (sS 1 (sR 3090 0 84 6 sL) (sR 1318 4 110 5 sL)))))) 8 ((expand 8 (((expand 9 (c4V.drop 5)).drop 39).take 1)).take 22) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c4_n105 : ANL 8 (((expand 8 (((expand 9 (c4V.drop 5)).drop 39).take 1)).drop 22).take 23) :=
  snd_use (sS 11 (sS 5 (sS 2 (sS 1 (sR 1318 4 110 5 sL) (sR 3378 0 84 3 sL)) (sS 1 (sR 3 8 94 8 sL) (sS 1 (sR 1315 8 94 5 sL) (sE (sS 2 (sS 1 (sR 16 0 84 7 sL) (sR 3078 0 140 5 sL)) sL))))) (sS 3 (sS 1 (sR 1351 10 110 4 sL) (sS 1 (sR 1319 9 110 3 sL) (sR 4 11 110 7 sL))) (sS 1 (sR 1318 4 110 5 sL) (sS 1 (sR 1063 9 140 5 sL) (sE (sS 3 (sS 1 (sR 4 0 84 6 sL) (sS 1 (sR 1330 0 84 4 sL) sL)) (sS 1 (sR 3090 0 84 5 sL) (sS 1 sL (sR 1302 0 84 4 sL))))))))) (sS 6 (sS 3 (sS 1 (sR 3110 0 140 5 sL) (sS 1 (sR 1826 0 84 6 sL) (sR 3350 0 84 4 sL))) (sS 1 (sR 1318 4 110 5 sL) (sS 1 (sR 1031 9 110 6 sL) (sR 3122 0 84 5 sL)))) (sS 3 (sS 1 (sR 310 3 84 4 sL) (sS 1 (sE (sS 1 sL (sS 1 (sR 3378 0 84 3 sL) sL))) (sR 36 0 110 5 sL))) (sS 1 (sR 1027 8 95 7 sL) (sS 1 (sR 1286 0 84 6 sL) (sR 1318 4 110 5 sL)))))) 8 (((expand 8 (((expand 9 (c4V.drop 5)).drop 39).take 1)).drop 22).take 23) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c4_n106 : ANL 8 ((expand 8 (((expand 9 (c4V.drop 5)).drop 39).take 1)).drop 45) :=
  snd_use (sS 5 (sS 2 (sS 1 (sR 1286 0 84 6 sL) (sR 36 0 84 6 sL)) (sS 1 (sR 1028 11 84 7 sL) (sS 1 (sR 1318 0 110 5 sL) (sR 1318 4 110 5 sL)))) (sS 2 (sS 1 (sR 1826 8 84 6 sL) (sR 1286 0 84 6 sL)) (sS 1 (sR 1318 4 110 5 sL) (sS 1 (sR 1318 4 110 5 sL) (sR 1318 0 116 5 sL))))) 8 ((expand 8 (((expand 9 (c4V.drop 5)).drop 39).take 1)).drop 45) (by decide +kernel)

theorem c4_n103 : ANL 8 (expand 8 (((expand 9 (c4V.drop 5)).drop 39).take 1)) := by
  apply anl_first (expand 8 (((expand 9 (c4V.drop 5)).drop 39).take 1)) 22 c4_n104
  apply anl_next (expand 8 (((expand 9 (c4V.drop 5)).drop 39).take 1)) 22 23 c4_n105
  exact c4_n106

set_option maxRecDepth 100000 in
theorem c4_n102g : (((expand 9 (c4V.drop 5)).drop 39).take 1).all (fun ws => !(ws == [M60])) = true := by decide +kernel

theorem c4_n102 : ANL 9 (((expand 9 (c4V.drop 5)).drop 39).take 1) :=
  anl_expand (k := 7) c4_n102g c4_n103

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c4_n107 : ANL 9 (((expand 9 (c4V.drop 5)).drop 40).take 3) :=
  snd_use (sS 1 (sE (sS 5 (sS 2 (sS 1 (sE (sS 2 (sS 1 sL (sR 1319 9 110 3 sL)) (sS 1 (sR 4 0 84 6 sL) (sR 4 11 131 6 sL)))) (sE (sS 3 (sS 1 (sR 1330 0 84 4 sL) (sS 1 sL (sR 144 1 84 7 sL))) (sS 1 (sR 2 0 84 7 sL) (sS 1 (sR 8 15 84 6 sL) (sR 1298 0 84 5 sL)))))) (sS 1 (sE (sS 4 (sS 2 (sS 1 sL (sR 1330 0 84 4 sL)) (sS 1 sL (sR 1319 9 110 3 sL))) (sS 2 (sS 1 sL (sE (sS 2 (sS 1 sL (sR 1298 0 84 4 sL)) sL))) (sS 1 (sR 1298 0 110 5 sL) sL)))) (sS 1 sL (sE (sS 2 (sS 1 (sR 144 1 84 7 sL) sL) (sS 1 sL (sR 91 15 94 4 sL))))))) (sS 3 (sS 1 (sR 1315 8 110 5 sL) (sS 1 (sR 1319 9 110 3 sL) (sE (sS 2 (sS 1 (sR 8 15 84 6 sL) sL) (sS 1 (sR 75 14 94 4 sL) (sS 1 (sR 4 0 140 6 sL) sL)))))) (sS 1 (sE (sS 3 (sS 1 (sR 4 0 84 6 sL) (sS 1 (sR 1298 0 84 5 sL) (sE (sS 2 (sS 1 sL (sR 1298 0 84 4 sL)) sL)))) (sS 2 sL (sS 1 (sR 3 8 94 7 sL) (sR 4 0 140 6 sL))))) (sS 1 (sR 1284 0 110 6 sL) (sR 1286 14 84 6 sL)))))) (sS 1 (sE (sS 8 (sS 4 (sS 2 (sS 1 (sR 1382 0 110 4 sL) (sE (sS 1 sL (sS 1 (sR 4 0 84 6 sL) sL)))) (sS 1 (sR 68 0 110 6 sL) sL)) (sS 2 (sS 1 (sR 1318 4 110 5 sL) (sR 1314 0 84 6 sL)) (sS 1 (sR 3090 0 84 6 sL) (sE (sS 2 (sS 1 sL (sR 3 8 94 7 sL)) sL))))) (sS 4 (sS 2 (sS 1 (sR 1351 10 110 4 sL) (sR 3078 0 140 6 sL)) (sS 1 (sR 1351 10 110 4 sL) (sR 3350 0 84 4 sL))) (sS 2 (sS 1 (sR 1031 9 110 6 sL) sL) (sS 1 (sR 3091 8 131 5 sL) (sE (sS 3 (sS 1 sL (sS 1 (sR 1286 0 84 5 sL) sL)) (sS 2 (sS 1 (sR 91 15 94 4 sL) sL) sL)))))))) (sR 1382 0 110 4 sL))) 9 (((expand 9 (c4V.drop 5)).drop 40).take 3) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c4_n108 : ANL 9 (((expand 9 (c4V.drop 5)).drop 43).take 2) :=
  snd_use (sS 1 (sE (sS 27 (sS 13 (sS 6 (sS 3 (sS 1 (sR 3122 0 84 5 sL) (sS 1 (sE (sS 3 (sS 1 (sR 3370 8 84 4 sL) (sS 1 sL (sR 68 0 97 5 sL))) (sS 1 (sR 70 0 110 5 sL) (sS 1 sL (sR 7 9 110 6 sL))))) (sR 3378 0 84 4 sL))) (sS 1 (sR 54 0 84 4 sL) (sS 1 (sR 54 0 110 4 sL) (sE (sS 3 (sS 1 (sR 3370 0 84 4 sL) (sS 1 (sR 68 0 110 5 sL) sL)) (sS 1 sL (sS 1 (sR 1027 8 94 6 sL) (sR 7 9 110 6 sL)))))))) (sS 3 (sS 1 (sE (sS 3 (sS 1 (sR 1322 0 84 5 sL) (sS 1 sL (sR 68 0 97 5 sL))) (sS 1 sL (sS 1 sL (sR 7 9 110 6 sL))))) (sS 1 (sE (sS 2 sL (sS 1 (sR 68 0 110 5 sL) (sS 1 sL (sR 7 9 110 6 sL))))) (sE (sS 2 sL (sS 1 sL (sS 1 sL (sR 70 0 110 5 sL))))))) (sS 2 (sS 1 (sR 68 0 97 5 sL) (sE (sS 2 (sS 1 sL (sR 36 0 84 5 sL)) (sS 1 sL (sS 1 (sR 70 0 110 5 sL) (sR 7 9 110 6 sL)))))) (sS 1 (sR 3122 0 84 4 sL) (sR 70 0 110 6 sL))))) (sS 7 (sS 3 (sS 1 (sE (sS 2 (sS 1 sL (sR 1338 0 84 3 sL)) (sS 1 (sR 7 9 110 6 sL) (sR 1170 1 147 6 sL)))) (sS 1 (sE (sS 1 sL (sS 1 (sR 70 0 110 5 sL) sL))) (sR 3354 0 84 4 sL))) (sS 2 (sS 1 (sE (sS 2 (sS 1 (sR 70 0 110 5 sL) (sR 1059 8 94 5 sL)) (sS 1 sL (sS 1 (sR 1027 8 94 6 sL) (sR 7 9 110 6 sL))))) (sR 1123 10 114 5 sL)) (sS 1 (sR 1059 8 110 6 sL) (sE (sS 2 (sS 1 sL (sR 70 0 110 5 sL)) sL))))) (sS 3 (sS 1 (sR 3091 8 131 5 sL) (sS 1 (sR 1027 9 110 7 sL) (sE (sS 17 (sS 8 (sS 4 (sS 2 (sS 1 (sR 54 0 84 4 sL) (sR 96 0 94 5 sL)) sL) (sS 2 (sS 1 (sR 3122 0 84 4 sL) (sR 1338 0 84 3 sL)) sL)) (sS 4 (sS 2 (sS 1 sL (sR 1127 10 110 3 sL)) (sS 1 sL (sR 324 0 97 5 sL))) (sS 2 (sS 1 (sR 1123 10 94 3 sL) sL) sL))) (sS 8 (sS 4 (sS 2 (sS 1 (sR 1091 10 94 5 sL) sL) (sS 1 (sR 1063 9 110 5 sL) (sR 3090 0 84 5 sL))) (sS 2 sL (sS 1 sL (sR 75 14 94 4 sL)))) (sS 4 (sS 2 (sS 1 (sR 3 8 94 7 sL) sL) sL) sL)))))) (sS 2 (sS 1 (sE (sS 2 (sS 1 (sR 70 0 110 5 sL) sL) sL)) (sE (sS 2 (sS 1 (sR 3122 0 84 4 sL) sL) (sS 1 (sR 3090 0 84 5 sL) (sS 1 sL (sR 1043 8 94 5 sL)))))) (sS 1 (sR 1351 10 110 4 sL) (sR 1127 10 110 3 sL)))))) (sS 14 (sS 7 (sS 3 (sS 1 (sR 324 0 97 5 sL) (sS 1 (sR 1127 10 110 3 sL) (sE (sS 2 (sS 1 sL (sR 70 0 110 5 sL)) (sS 1 sL (sR 2699 8 95 4 sL)))))) (sS 2 (sS 1 (sR 3122 0 94 5 sL) (sR 3091 8 131 5 sL)) (sS 1 (sR 740 1 97 4 sL) (sE (sS 3 (sS 1 (sR 68 0 97 5 sL) (sS 1 (sR 70 0 110 5 sL) sL)) (sS 1 sL (sS 1 (sR 1031 9 110 5 sL) (sR 1027 8 94 6 sL)))))))) (sS 3 (sS 1 (sR 1095 10 110 5 sL) (sS 1 (sE (sS 3 (sS 1 sL (sS 1 (sR 118 0 110 3 sL) sL)) (sS 1 (sR 1031 9 110 5 sL) (sS 1 (sR 1027 8 94 6 sL) (sR 7 9 110 6 sL))))) (sR 1063 9 110 5 sL))) (sS 2 (sS 1 sL (sR 1095 10 110 4 sL)) (sS 1 (sR 1027 8 115 7 (sE (sS 8 (sS 4 sL (sS 2 (sS 1 sL (sR 1031 9 110 4 sL)) sL)) sL))) (sE (sS 2 (sS 1 (sR 102 0 110 4 sL) sL) (sS 1 sL (sS 1 (sR 1095 10 110 5 sL) sL)))))))) (sS 7 (sS 3 (sS 1 (sE (sS 3 (sS 1 (sR 68 0 97 5 sL) (sS 1 sL (sR 70 0 110 5 sL))) (sS 2 (sS 1 sL (sR 1031 9 110 5 sL)) sL))) (sS 1 (sR 3090 0 84 5 sL) (sR 7 9 110 7 sL))) (sS 2 (sS 1 (sR 1095 10 110 5 sL) (sE (sS 2 (sS 1 (sR 7 9 110 6 sL) sL) sL))) (sS 1 (sR 1063 9 115 5 sL) sL))) (sS 3 (sS 1 (sE (sS 2 sL (sS 1 (sR 1027 8 94 6 sL) (sS 1 (sR 7 9 110 6 sL) (sR 3122 0 84 4 sL))))) (sS 1 (sE (sS 2 (sS 1 (sR 70 0 110 5 sL) sL) (sS 1 sL (sR 7 9 110 6 sL)))) (sE (sS 4 (sS 2 (sS 1 (sR 70 0 110 5 sL) sL) sL) (sS 2 (sS 1 (sR 1127 10 110 3 sL) (sR 1027 8 115 6 sL)) (sS 1 (sR 7 9 110 6 sL) (sR 1127 10 110 3 sL))))))) (sS 2 (sS 1 (sE (sS 2 (sS 1 (sR 70 0 110 5 sL) sL) (sS 1 (sR 1127 10 110 3 sL) (sS 1 (sR 1027 8 95 6 sL) sL)))) (sE (sS 2 (sS 1 (sR 70 0 110 5 sL) sL) (sS 1 sL (sS 1 sL (sR 1095 10 110 4 sL)))))) sL)))))) (sE (sS 6 (sS 3 (sS 1 (sR 54 0 110 4 sL) (sS 1 (sR 54 0 110 4 sL) (sR 1170 1 110 7 (sE (sS 3 (sS 1 (sR 3250 1 84 4 sL) sL) sL))))) (sS 1 (sE (sS 4 (sS 2 (sS 1 sL (sR 1042 1 110 6 sL)) sL) (sS 2 (sS 1 (sR 1127 10 110 3 sL) sL) sL))) (sS 1 sL (sE (sS 3 (sS 1 (sR 1074 0 84 5 sL) (sS 1 (sR 144 1 84 7 sL) sL)) (sS 1 sL (sS 1 sL (sR 2 15 114 7 sL)))))))) (sS 3 (sS 1 (sE (sS 3 (sS 1 (sR 1330 0 84 5 sL) sL) (sS 2 (sS 1 (sR 75 14 94 4 sL) (sR 1298 0 84 5 sL)) (sS 1 sL (sR 3 8 94 7 sL))))) (sS 1 (sR 1127 10 110 3 sL) (sR 260 0 84 6 sL))) (sS 1 (sE (sS 3 (sS 1 (sR 54 0 110 4 sL) (sS 1 (sR 52 0 110 4 sL) (sR 2 0 84 7 sL))) (sS 2 sL (sS 1 (sR 260 0 84 5 sL) (sR 15 14 115 4 sL))))) (sS 1 (sE (sS 3 (sS 1 (sR 54 0 110 4 sL) sL) (sS 2 sL (sS 1 (sR 3 8 94 7 sL) (sR 1027 8 140 6 sL))))) (sR 1095 10 110 5 sL))))))) 9 (((expand 9 (c4V.drop 5)).drop 43).take 2) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c4_n109 : ANL 9 (((expand 9 (c4V.drop 5)).drop 45).take 6) :=
  snd_use (sS 3 (sS 1 (sE (sS 6 (sS 3 (sS 1 (sR 3378 0 84 4 sL) (sS 1 (sE (sS 2 (sS 1 (sR 104 0 94 5 sL) (sR 36 0 84 5 sL)) sL)) (sR 102 0 110 5 sL))) (sS 1 (sR 3354 0 84 4 sL) (sS 1 (sR 1330 8 84 5 sL) (sR 1351 10 110 4 sL)))) (sS 3 (sS 1 (sR 324 0 97 5 sL) (sS 1 (sE (sS 2 (sS 1 (sR 1110 0 110 4 sL) sL) (sS 1 (sR 1031 9 110 5 sL) (sR 2699 8 95 4 sL)))) (sR 1059 8 114 6 sL))) (sS 2 (sS 1 (sR 3122 0 84 5 sL) (sR 1063 9 115 5 sL)) (sS 1 (sR 1298 8 110 6 sL) (sE (sS 2 (sS 1 sL (sR 7 9 110 6 sL)) (sS 1 sL (sS 1 sL (sR 5 5 131 6 sL)))))))))) (sS 1 (sR 3378 0 84 4 sL) (sR 1330 4 84 6 sL))) (sS 1 (sE (sS 6 (sS 3 (sS 1 (sR 3082 8 95 6 sL) (sS 1 (sE (sS 2 sL (sS 1 (sR 4 0 84 6 sL) sL))) (sR 77 5 97 5 sL))) (sS 1 (sR 11 8 94 6 sL) (sS 1 (sR 1091 10 110 6 sL) (sR 1330 8 84 5 sL)))) (sS 3 (sS 1 (sR 1351 10 110 4 sL) (sS 1 (sR 4 11 110 7 sL) (sE (sS 3 (sS 1 (sR 68 0 97 5 sL) (sS 1 (sR 70 0 110 5 sL) sL)) (sS 1 sL (sS 1 (sR 1031 9 110 5 sL) (sR 1027 8 94 6 sL))))))) (sS 1 (sE (sS 3 (sS 1 sL (sS 1 (sR 1294 0 84 4 sL) (sR 2059 8 94 4 sL))) (sS 2 (sS 1 sL (sR 1031 9 110 5 sL)) (sS 1 (sR 1319 9 110 3 sL) (sR 1031 9 110 5 sL))))) (sS 1 (sR 1027 8 95 7 sL) (sR 1095 10 110 5 sL)))))) (sS 1 (sR 1607 10 110 6 (sS 1 sL (sS 1 (sR 256 0 84 5 sL) sL))) (sR 1351 10 110 4 sL)))) 9 (((expand 9 (c4V.drop 5)).drop 45).take 6) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c4_n112 : ANL 8 ((expand 8 (((expand 9 (c4V.drop 5)).drop 51).take 1)).take 23) :=
  snd_use (sS 11 (sS 5 (sS 2 (sS 1 (sR 3370 0 84 4 sL) (sR 1318 14 110 5 sL)) (sS 1 (sR 1318 0 84 5 sL) (sS 1 (sR 310 0 110 4 sL) (sR 1382 0 110 4 sL)))) (sS 3 (sS 1 (sE (sS 4 (sS 2 (sS 1 (sE (sS 2 (sS 1 sL (sE (sS 1 sL (sS 1 (sR 256 0 84 4 sL) sL)))) (sS 2 sL (sR 256 0 110 5 sL)))) (sE (sS 1 (sR 1314 0 84 4 sL) sL))) (sS 1 (sR 1314 0 114 5 sL) sL)) (sS 2 (sS 1 (sR 1330 0 114 5 sL) sL) (sS 1 (sR 260 0 110 5 sL) (sS 1 (sR 128 1 131 7 sL) sL))))) (sS 1 (sR 1286 14 84 6 sL) (sR 1318 14 110 5 sL))) (sS 1 (sR 3370 0 84 3 sL) (sS 1 (sE (sS 17 (sS 8 (sS 4 (sS 2 sL (sS 1 (sR 3130 0 84 3 sL) sL)) (sS 2 (sS 1 (sR 3082 0 84 5 sL) sL) (sS 1 (sR 40 0 84 5 sL) (sR 52 0 110 4 sL)))) (sS 4 (sS 2 (sS 1 (sR 3106 0 84 5 sL) (sR 100 0 97 4 sL)) (sS 1 (sR 1319 9 110 3 sL) sL)) (sS 2 sL (sS 1 sL (sS 1 (sR 260 0 84 5 sL) (sR 3114 0 84 3 sL)))))) (sS 8 (sS 4 (sS 2 sL (sS 1 sL (sR 324 0 97 5 sL))) (sS 2 sL (sS 1 sL (sR 2059 8 94 4 sL)))) (sS 4 (sS 2 (sS 1 (sR 15 14 115 5 sL) sL) sL) sL)))) (sE (sS 3 (sS 1 (sR 1318 0 84 5 sL) sL) (sS 1 sL (sS 1 (sR 260 0 84 5 sL) (sR 15 14 115 4 sL))))))))) (sS 6 (sS 3 (sS 1 (sR 1318 14 110 5 sL) (sS 1 (sR 3370 0 84 3 sL) (sR 2 0 84 8 sL))) (sS 1 (sR 1322 0 84 5 sL) (sS 1 (sR 1318 14 110 5 sL) (sR 1318 14 110 5 sL)))) (sS 3 (sS 1 (sR 1314 14 110 6 sL) (sS 1 (sR 1314 0 110 6 sL) (sR 1318 14 110 5 sL))) (sS 1 (sR 1318 14 110 5 sL) (sS 1 (sR 1318 14 110 5 sL) (sR 160 14 110 7 sL)))))) 8 ((expand 8 (((expand 9 (c4V.drop 5)).drop 51).take 1)).take 23) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c4_n113 : ANL 8 (((expand 8 (((expand 9 (c4V.drop 5)).drop 51).take 1)).drop 23).take 17) :=
  snd_use (sS 8 (sS 4 (sS 2 (sS 1 (sE (sS 19 (sS 9 (sS 4 (sS 2 (sS 1 (sR 1314 0 84 5 sL) (sR 1314 0 84 5 sL)) (sS 1 (sE (sS 2 (sS 1 sL (sE (sS 1 sL (sS 1 (sR 256 0 84 4 sL) sL)))) (sS 2 sL (sR 256 0 110 5 sL)))) (sR 3370 0 84 3 sL))) (sS 2 (sS 1 (sR 1338 0 84 3 sL) sL) (sS 1 (sR 1314 0 84 5 sL) (sS 1 sL (sR 40 0 84 5 sL))))) (sS 5 (sS 2 (sS 1 (sR 1379 10 94 3 sL) (sR 1319 9 110 3 sL)) (sS 1 (sE (sS 2 (sS 1 sL (sE (sS 1 sL (sS 1 (sR 256 0 84 4 sL) sL)))) (sS 2 sL (sR 256 0 84 5 sL)))) (sS 1 sL (sR 1314 0 84 5 sL)))) (sS 2 (sS 1 sL (sR 1314 0 84 5 sL)) (sS 1 (sR 1314 0 84 5 sL) (sS 1 (sE (sS 2 (sS 1 (sE (sS 1 sL (sS 1 (sR 256 0 84 4 sL) sL))) (sE (sS 1 sL (sS 1 (sR 256 0 84 4 sL) sL)))) (sS 1 (sR 256 0 84 5 sL) (sE (sS 2 sL (sS 1 sL (sR 256 0 84 4 sL))))))) (sR 75 14 94 4 sL)))))) (sS 9 (sS 4 sL (sS 2 (sS 1 (sR 2059 8 94 4 sL) sL) sL)) (sS 5 (sS 2 (sS 1 (sR 256 0 84 6 sL) (sR 32 0 84 5 sL)) (sS 1 (sR 1282 0 84 5 sL) (sS 1 (sR 1314 0 84 5 sL) (sR 1314 0 94 5 sL)))) (sS 2 (sS 1 (sR 1314 0 84 5 sL) (sR 1314 0 94 5 sL)) (sS 1 (sR 1314 0 84 5 sL) (sS 1 (sR 1314 0 84 5 sL) sL))))))) (sR 1318 14 110 5 sL)) (sS 1 (sE (sS 5 (sS 2 (sS 1 (sE (sS 1 (sR 1314 0 84 4 sL) sL)) (sR 3370 0 84 3 sL)) (sS 1 (sR 40 0 84 5 sL) (sS 1 (sR 1314 0 84 5 sL) (sR 1314 0 84 5 sL)))) (sS 2 (sS 1 (sR 1314 0 84 5 sL) (sR 2059 8 94 4 sL)) (sS 1 sL (sS 1 sL (sR 256 0 110 6 sL)))))) (sR 1382 0 110 4 sL))) (sS 2 (sS 1 (sR 1319 9 110 3 sL) (sE (sS 3 (sS 1 (sR 1286 0 84 5 sL) (sS 1 sL (sR 2 0 84 7 sL))) (sS 2 sL (sS 1 sL (sR 260 0 84 5 sL)))))) (sS 1 (sR 1318 14 110 5 sL) (sE (sS 3 (sS 1 (sR 54 0 110 4 sL) (sS 1 (sR 52 0 110 4 sL) (sR 2 0 84 7 sL))) (sS 2 sL (sS 1 (sR 260 0 84 5 sL) (sR 15 14 115 4 sL)))))))) (sS 4 (sS 2 (sS 1 (sR 1063 9 115 5 sL) (sR 1314 0 114 6 sL)) (sS 1 (sR 1095 10 110 5 sL) (sE (sS 2 sL (sS 1 sL (sS 1 sL (sR 1031 9 110 5 sL))))))) (sS 2 (sS 1 (sR 1027 8 115 7 sL) (sE (sS 2 sL (sS 1 sL (sS 1 (sR 1031 9 110 5 sL) (sR 1 14 131 7 sL)))))) (sS 1 (sR 3114 0 84 5 sL) (sS 1 (sR 1323 8 114 4 sL) (sR 1314 14 110 6 (sS 3 (sS 1 (sR 4 0 84 5 sL) (sS 1 sL (sR 1322 0 94 5 sL))) sL))))))) 8 (((expand 8 (((expand 9 (c4V.drop 5)).drop 51).take 1)).drop 23).take 17) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c4_n114 : ANL 8 ((expand 8 (((expand 9 (c4V.drop 5)).drop 51).take 1)).drop 40) :=
  snd_use (sS 8 (sS 4 (sS 2 (sS 1 (sR 260 0 84 6 sL) (sR 36 14 110 5 sL)) (sS 1 (sR 1286 0 84 5 sL) (sR 1318 14 110 5 sL))) (sS 2 (sS 1 (sR 2059 8 94 4 sL) (sR 15 14 115 5 sL)) (sS 1 (sR 1318 14 110 5 sL) (sE (sS 3 (sS 1 sL (sS 1 sL (sR 15 14 115 4 sL))) (sS 2 sL (sS 1 (sR 15 14 115 4 sL) (sR 260 0 84 5 sL)))))))) (sS 4 (sS 2 (sS 1 (sR 1059 8 94 6 sL) (sE (sS 2 sL (sS 1 sL (sR 12 0 84 5 sL))))) (sS 1 (sR 1318 0 110 5 sL) (sR 1315 8 110 5 sL))) (sS 2 (sS 1 (sR 1314 14 110 6 sL) (sR 1314 14 94 6 sL)) (sS 1 (sR 1318 14 110 5 sL) (sS 1 (sR 1318 14 110 5 sL) (sE (sS 2 sL (sS 1 (sR 2059 8 94 4 sL) (sR 260 0 84 5 sL))))))))) 8 ((expand 8 (((expand 9 (c4V.drop 5)).drop 51).take 1)).drop 40) (by decide +kernel)

theorem c4_n111 : ANL 8 (expand 8 (((expand 9 (c4V.drop 5)).drop 51).take 1)) := by
  apply anl_first (expand 8 (((expand 9 (c4V.drop 5)).drop 51).take 1)) 23 c4_n112
  apply anl_next (expand 8 (((expand 9 (c4V.drop 5)).drop 51).take 1)) 23 17 c4_n113
  exact c4_n114

set_option maxRecDepth 100000 in
theorem c4_n110g : (((expand 9 (c4V.drop 5)).drop 51).take 1).all (fun ws => !(ws == [M60])) = true := by decide +kernel

theorem c4_n110 : ANL 9 (((expand 9 (c4V.drop 5)).drop 51).take 1) :=
  anl_expand (k := 7) c4_n110g c4_n111

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c4_n115 : ANL 9 (((expand 9 (c4V.drop 5)).drop 52).take 3) :=
  snd_use (sS 1 (sE (sS 6 (sS 3 (sS 1 (sE (sS 4 (sS 2 (sS 1 (sR 8 15 114 6 sL) (sR 1314 0 110 5 sL)) (sS 1 (sR 1319 9 110 3 sL) sL)) (sS 2 (sS 1 sL (sR 3082 0 94 5 sL)) (sS 1 (sR 260 0 84 5 sL) sL)))) (sS 1 (sE (sS 2 (sS 1 (sR 4 0 84 6 sL) sL) sL)) (sR 1318 9 84 5 sL))) (sS 1 (sR 136 1 114 7 sL) (sS 1 (sR 1330 8 84 5 sL) (sR 1319 9 110 3 sL)))) (sS 3 (sS 1 (sE (sS 3 (sS 1 sL (sS 1 (sR 118 0 110 3 sL) sL)) (sS 1 (sR 1031 9 110 5 sL) (sS 1 (sR 1027 8 94 6 sL) (sR 7 9 110 6 sL))))) (sS 1 (sE (sS 3 (sS 1 sL (sS 1 (sR 1294 0 84 4 sL) (sR 2059 8 94 4 sL))) (sS 2 (sS 1 sL (sR 1319 9 110 3 sL)) (sS 1 (sR 1031 9 110 5 sL) (sR 1031 9 110 5 sL))))) (sE (sS 2 sL (sS 1 sL (sS 1 (sR 260 0 84 5 sL) sL)))))) (sS 1 (sR 1027 8 95 7 sL) (sS 1 (sR 1298 0 94 6 sL) (sE (sS 3 (sS 1 sL (sS 1 sL (sR 8 15 114 6 sL))) (sS 1 (sR 1319 9 110 3 sL) (sS 1 (sR 7 9 110 6 sL) sL))))))))) (sS 1 (sE (sS 9 (sS 4 (sS 2 (sS 1 (sR 1382 0 110 4 sL) (sR 1318 0 110 5 sL)) (sS 1 (sE (sS 2 (sS 1 (sR 100 0 97 4 sL) (sR 3746 1 84 4 sL)) (sS 1 (sR 324 0 97 5 sL) sL))) (sE (sS 2 (sS 1 (sR 144 1 84 7 sL) (sR 70 0 110 5 sL)) sL)))) (sS 2 (sS 1 (sR 1314 0 110 6 sL) (sE (sS 2 (sS 1 sL (sR 144 1 84 7 sL)) (sS 1 sL (sR 2 15 114 7 sL))))) (sS 1 (sE (sS 5 (sS 2 (sS 1 (sR 1314 0 84 5 sL) (sR 1379 10 94 3 sL)) (sS 1 (sE (sS 1 (sR 1314 0 84 4 sL) sL)) (sS 1 (sR 1063 9 110 5 sL) (sR 1314 0 94 5 sL)))) (sS 3 (sS 1 (sR 75 14 94 4 sL) sL) (sS 1 (sR 1314 0 84 5 sL) (sS 1 sL (sR 1280 0 84 6 sL)))))) (sS 1 (sE (sS 1 (sR 1314 0 84 5 sL) (sS 1 (sR 1314 0 84 5 sL) (sE (sS 2 sL (sS 1 sL (sR 276 0 84 4 sL))))))) (sR 1382 0 110 4 sL))))) (sS 5 (sS 2 (sS 1 (sR 1063 9 110 5 sL) (sR 1314 0 114 6 sL)) (sS 1 (sR 1095 10 110 5 sL) (sS 1 (sE (sS 3 sL (sS 1 sL (sS 1 (sR 1031 9 110 5 sL) (sR 260 0 84 5 sL))))) (sE (sS 2 (sS 1 (sR 3746 1 84 4 sL) sL) (sS 1 sL (sS 1 (sR 1031 9 110 5 sL) (sR 15 14 115 4 sL)))))))) (sS 2 (sS 1 (sR 1318 14 110 5 sL) (sR 1027 14 110 7 sL)) (sS 1 (sR 1284 0 84 6 sL) (sS 1 (sE (sS 5 (sS 2 (sS 1 (sR 1286 0 131 5 sL) sL) (sS 1 (sR 15 14 115 4 sL) (sS 1 (sR 2 15 114 7 sL) (sR 15 14 115 4 sL)))) (sS 2 (sS 1 (sR 7 9 110 6 sL) sL) (sS 1 (sR 15 14 115 4 sL) (sS 1 (sR 15 14 115 4 sL) sL))))) (sE (sR 15 14 115 4 sL)))))))) (sR 1351 10 110 4 sL))) 9 (((expand 9 (c4V.drop 5)).drop 52).take 3) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c4_n118 : ANL 8 ((expand 8 (((expand 9 (c4V.drop 5)).drop 55).take 1)).take 29) :=
  snd_use (sS 14 (sS 7 (sS 3 (sS 1 (sR 3082 15 84 6 sL) (sS 1 (sR 3082 15 94 6 sL) (sR 310 0 84 4 sL))) (sS 2 (sS 1 (sR 310 0 110 4 sL) (sR 3378 0 84 4 sL)) (sS 1 (sE (sS 3 (sS 1 (sR 36 0 84 5 sL) (sS 1 (sE (sS 1 sL (sS 1 (sR 3078 0 140 4 sL) sL))) sL)) (sS 2 (sS 1 (sR 75 14 94 4 sL) (sR 1063 9 140 4 sL)) (sS 1 (sR 12 0 140 5 sL) sL)))) (sR 1028 11 84 7 sL)))) (sS 3 (sS 1 (sR 68 1 110 6 sL) (sS 1 (sR 1028 4 110 7 sL) (sR 70 1 110 6 sL))) (sS 2 (sS 1 (sE (sS 2 (sS 1 sL (sR 75 14 94 4 sL)) (sS 1 (sR 1031 9 140 5 sL) (sS 1 sL (sR 1031 9 140 5 sL))))) (sR 70 1 110 6 sL)) (sS 1 (sR 4 0 140 7 sL) (sE (sS 3 (sS 1 (sR 1330 0 84 5 sL) (sS 1 (sR 64 0 132 6 sL) sL)) (sS 1 sL (sS 1 (sR 1024 0 140 7 sL) sL)))))))) (sS 7 (sS 3 (sS 1 (sR 3354 0 84 4 sL) (sS 1 (sR 1027 11 140 7 sL) (sE (sS 2 (sS 1 (sR 96 0 94 5 sL) sL) (sS 1 (sR 8 15 84 6 sL) sL))))) (sS 2 (sS 1 (sR 3082 0 95 6 sL) (sR 3082 0 84 6 sL)) (sS 1 (sR 4 0 140 7 sL) sL))) (sS 4 (sS 2 (sS 1 (sR 2059 8 94 4 sL) (sR 75 14 94 5 sL)) (sS 1 (sR 1219 11 95 6 sL) (sE (sS 3 (sS 1 sL (sS 1 sL (sR 3078 0 140 5 sL))) (sS 2 (sS 1 sL (sR 1187 8 95 5 sL)) (sS 1 (sR 139 8 140 5 sL) sL)))))) (sS 2 (sS 1 (sR 356 0 97 4 sL) (sR 1127 10 110 3 sL)) (sS 1 (sR 1028 15 110 7 sL) (sR 1028 11 132 7 sL)))))) 8 ((expand 8 (((expand 9 (c4V.drop 5)).drop 55).take 1)).take 29) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c4_n119 : ANL 8 ((expand 8 (((expand 9 (c4V.drop 5)).drop 55).take 1)).drop 29) :=
  snd_use (sS 12 (sS 6 (sS 3 (sS 1 (sR 1063 9 140 5 sL) (sS 1 (sE (sS 2 (sS 1 (sR 8 15 84 6 sL) sL) (sS 1 (sR 75 14 94 4 sL) (sS 1 (sR 4 0 140 6 sL) sL)))) (sR 3078 0 140 6 sL))) (sS 1 (sE (sS 4 sL (sS 2 (sS 1 (sR 1095 10 110 4 sL) (sR 1063 9 140 4 sL)) (sS 1 (sR 132 1 140 6 sL) (sR 1095 10 110 4 sL))))) (sS 1 (sR 260 0 84 6 sL) (sR 1127 10 110 3 sL)))) (sS 3 (sS 1 sL (sS 1 (sR 1027 14 110 7 sL) (sR 715 14 95 4 sL))) (sS 1 (sR 132 1 140 7 sL) (sS 1 (sE (sS 3 (sS 1 (sR 1330 8 84 5 sL) (sS 1 (sR 68 1 110 6 sL) (sR 107 14 94 3 sL))) (sS 1 (sR 1063 9 140 4 sL) (sS 1 (sR 1127 10 110 3 sL) sL)))) (sE (sS 5 (sS 2 sL (sS 1 (sR 4 0 140 6 sL) (sS 1 (sR 75 14 94 4 sL) sL))) (sS 2 (sS 1 (sR 1095 10 110 4 sL) sL) (sS 1 (sR 1031 9 140 5 sL) sL)))))))) (sS 6 (sS 3 (sS 1 (sE (sS 17 (sS 8 (sS 4 (sS 2 sL (sS 1 (sR 310 0 84 4 sL) (sR 310 0 110 4 sL))) (sS 2 (sS 1 sL (sR 4 1 131 6 sL)) sL)) (sS 4 (sS 2 (sS 1 sL (sR 267 8 94 4 sL)) sL) (sS 2 (sS 1 (sR 4 11 84 6 sL) sL) (sS 1 (sR 2059 8 94 4 sL) sL)))) (sS 9 (sS 4 (sS 2 (sS 1 (sR 1351 10 110 3 sL) (sR 1127 10 110 3 sL)) (sS 1 (sR 1031 9 140 5 sL) sL)) (sS 2 sL (sS 1 sL (sS 1 sL (sE (sS 2 sL (sS 1 sL (sR 276 0 89 4 sL)))))))) (sS 4 sL (sS 2 (sS 1 (sE (sS 1 (sR 1031 9 140 4 sL) sL)) sL) sL))))) (sS 1 (sE (sS 3 (sS 1 (sR 68 1 97 5 sL) (sS 1 sL (sR 75 14 94 4 sL))) (sS 1 (sR 36 0 140 5 sL) sL))) (sE (sS 5 (sS 2 (sS 1 sL (sE (sS 1 sL (sR 276 0 84 4 sL)))) (sS 1 (sR 2059 8 94 4 sL) (sS 1 sL (sR 3078 0 140 5 sL)))) (sS 3 (sS 1 sL (sS 1 (sR 272 0 89 6 sL) sL)) sL))))) (sS 1 (sR 1031 15 132 6 sL) (sS 1 (sE (sS 1 (sR 1063 9 140 4 sL) sL)) (sE (sS 3 (sS 1 (sR 12 3 140 5 sL) (sS 1 (sR 1187 8 95 5 sL) (sR 1095 10 110 4 sL))) (sS 2 (sS 1 (sR 1031 9 140 5 sL) sL) (sS 1 sL (sR 4 0 131 6 sL)))))))) (sS 3 (sS 1 (sR 68 0 110 6 sL) (sS 1 (sR 4 0 140 7 sL) (sE (sS 2 (sS 1 sL (sR 75 14 94 4 sL)) (sS 1 (sR 1127 10 110 3 sL) (sS 1 (sR 4 0 140 6 sL) sL)))))) (sS 2 (sS 1 (sR 4 0 140 7 sL) (sR 1095 10 110 5 sL)) (sS 1 sL (sR 4 9 140 7 sL)))))) 8 ((expand 8 (((expand 9 (c4V.drop 5)).drop 55).take 1)).drop 29) (by decide +kernel)

theorem c4_n117 : ANL 8 (expand 8 (((expand 9 (c4V.drop 5)).drop 55).take 1)) := by
  apply anl_first (expand 8 (((expand 9 (c4V.drop 5)).drop 55).take 1)) 29 c4_n118
  exact c4_n119

set_option maxRecDepth 100000 in
theorem c4_n116g : (((expand 9 (c4V.drop 5)).drop 55).take 1).all (fun ws => !(ws == [M60])) = true := by decide +kernel

theorem c4_n116 : ANL 9 (((expand 9 (c4V.drop 5)).drop 55).take 1) :=
  anl_expand (k := 7) c4_n116g c4_n117

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c4_n120 : ANL 9 (((expand 9 (c4V.drop 5)).drop 56).take 5) :=
  snd_use (sS 2 (sS 1 (sE (sS 5 (sS 2 (sS 1 (sE (sS 2 (sS 1 (sR 40 0 84 5 sL) (sR 4 0 84 6 sL)) (sS 1 sL (sS 1 (sR 4 0 84 6 sL) (sR 8 0 131 6 sL))))) (sR 1330 8 84 5 sL)) (sS 1 (sE (sS 3 (sS 1 (sR 40 0 84 5 sL) (sS 1 (sR 296 0 84 5 sL) (sR 1127 10 110 3 sL))) (sS 1 sL (sS 1 (sR 2059 8 140 4 sL) sL)))) (sS 1 (sR 1032 1 114 7 sL) (sR 1330 8 84 5 sL)))) (sS 3 (sS 1 (sR 1127 10 110 3 sL) (sS 1 (sE (sS 3 (sS 1 (sR 4 0 84 6 sL) (sS 1 (sR 1330 0 84 4 sL) sL)) (sS 1 (sR 3090 0 84 5 sL) (sS 1 sL (sR 1302 0 84 4 sL))))) (sE (sS 2 sL (sS 1 sL (sS 1 (sR 260 0 84 5 sL) sL)))))) (sS 1 (sR 260 0 84 6 sL) (sS 1 (sE (sS 3 (sS 1 (sR 4 0 84 6 sL) (sS 1 (sR 1298 0 84 5 sL) (sR 2059 8 140 4 sL))) (sS 1 sL (sS 1 (sR 3 8 94 7 sL) (sR 1127 10 110 3 sL))))) (sE (sS 3 (sS 1 (sR 8 0 131 6 sL) (sS 1 sL (sR 2 15 114 7 sL))) (sS 1 (sR 7 9 110 6 sL) (sS 1 (sR 1302 0 84 4 sL) sL))))))))) (sE (sS 6 (sS 3 (sS 1 (sR 3378 0 84 4 sL) (sS 1 (sR 1330 8 84 5 sL) (sR 3354 0 84 4 sL))) (sS 1 (sE (sS 2 (sS 1 (sR 240 1 95 5 sL) sL) sL)) (sS 1 (sR 1251 11 95 5 sL) (sR 356 0 97 4 sL)))) (sS 3 (sS 1 (sR 3110 0 140 5 sL) (sS 1 (sR 260 0 84 6 sL) (sR 36 0 84 6 sL))) (sS 1 (sR 3114 0 84 5 sL) (sS 1 (sE (sS 2 (sS 1 (sR 5 5 140 5 sL) sL) sL)) (sE (sS 3 (sS 1 (sR 267 8 94 4 sL) (sS 1 sL (sR 1351 10 110 3 sL))) (sS 1 (sR 1286 0 84 5 sL) sL))))))))) (sS 1 (sR 1826 0 84 7 (sS 1 (sR 1827 8 110 6 sL) (sE (sS 3 sL (sS 2 sL (sS 1 sL (sR 80 0 94 4 sL))))))) (sS 1 (sE (sS 6 (sS 3 (sS 1 (sR 1314 0 110 6 sL) (sS 1 (sR 1358 0 116 3 sL) (sR 136 1 84 7 sL))) (sS 1 sL (sS 1 (sE (sS 1 (sR 1242 1 95 5 sL) sL)) (sR 1826 0 84 6 sL)))) (sS 3 (sS 1 (sR 1351 10 110 4 sL) (sS 1 sL (sR 1351 10 110 4 sL))) (sS 1 (sR 1323 8 114 4 sL) (sS 1 (sR 715 14 95 4 sL) (sR 1283 8 110 6 sL)))))) (sR 1095 10 110 5 sL)))) 9 (((expand 9 (c4V.drop 5)).drop 56).take 5) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c4_n123 : ANL 8 ((rkids (M2 ^^^ maskOf 1794 INP2P) 8 147 [55,62,63] (((expand 9 (c4V.drop 5)).drop 61).take 1)).take 2) :=
  snd_use (sS 1 (sR 513 5 110 7 (sE (sS 12 (sS 6 sL (sS 3 (sS 1 (sR 1799 9 110 4 sL) sL) sL)) (sS 6 (sS 3 (sS 1 sL (sS 1 sL (sR 1799 9 110 5 sL))) (sS 1 sL (sS 1 sL (sR 1799 9 110 4 sL)))) (sS 3 (sS 1 sL (sS 1 (sR 521 5 89 4 sL) sL)) sL))))) (sE (sS 19 (sS 9 (sS 4 (sS 2 (sS 1 (sR 1798 9 84 6 sL) (sR 1832 0 140 6 sL)) (sS 1 sL (sR 1032 0 114 6 sL))) (sS 2 (sS 1 (sR 3850 0 140 5 sL) (sR 1814 0 84 4 sL)) (sS 1 (sR 3858 0 84 4 sL) (sS 1 (sR 1798 9 84 6 sL) sL)))) (sS 5 (sS 2 (sS 1 (sR 1798 0 84 5 sL) sL) (sS 1 (sR 1798 9 110 6 (sR 1890 0 94 5 sL)) (sS 1 (sR 1798 0 110 6 sL) (sE (sS 3 sL (sS 2 sL (sS 1 (sR 24 0 84 3 sL) sL))))))) (sS 2 (sS 1 (sR 3858 0 84 4 sL) (sR 3850 8 84 4 sL)) (sS 1 (sR 3850 8 84 4 sL) (sS 1 (sR 1832 0 140 6 sL) sL))))) (sS 10 (sS 5 (sS 2 (sS 1 (sR 3858 0 84 4 sL) (sR 1832 0 94 6 sL)) (sS 1 (sR 3858 0 84 4 sL) (sS 1 (sR 3858 0 84 4 sL) (sR 1840 5 110 6 sL)))) (sS 2 (sS 1 (sR 1798 9 110 6 sL) sL) (sS 1 (sR 3858 0 84 4 sL) (sS 1 (sR 1830 0 116 6 sL) sL)))) (sS 5 (sS 2 (sS 1 (sR 1840 0 84 6 sL) (sR 1798 0 84 5 sL)) (sS 1 (sR 48 0 110 6 sL) (sS 1 (sR 3850 8 84 4 sL) (sR 1840 5 110 6 sL)))) (sS 2 (sS 1 (sR 3858 0 84 4 sL) (sR 1842 9 110 6 sL)) (sS 1 (sR 3858 0 84 4 sL) (sS 1 (sR 1842 8 110 6 sL) (sR 1890 0 110 5 sL))))))))) 8 ((rkids (M2 ^^^ maskOf 1794 INP2P) 8 147 [55,62,63] (((expand 9 (c4V.drop 5)).drop 61).take 1)).take 2) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c4_n124 : ANL 8 ((rkids (M2 ^^^ maskOf 1794 INP2P) 8 147 [55,62,63] (((expand 9 (c4V.drop 5)).drop 61).take 1)).drop 2) :=
  snd_use (sE (sS 19 (sS 9 (sS 4 (sS 2 (sS 1 (sR 3858 0 84 5 sL) sL) sL) (sS 2 sL (sS 1 (sR 3858 0 84 4 sL) (sS 1 (sR 16 1 110 6 sL) sL)))) (sS 5 (sS 2 (sS 1 sL (sR 72 0 94 5 sL)) sL) (sS 2 sL (sS 1 sL (sS 1 (sR 24 0 84 5 sL) (sE (sS 2 sL (sS 1 sL (sR 16 0 89 5 sL))))))))) (sS 9 (sS 4 (sS 2 sL (sS 1 sL (sR 81 5 94 4 sL))) (sS 2 (sS 1 sL (sE (sS 2 sL (sS 1 sL (sS 1 sL (sR 16 0 89 5 sL)))))) (sS 1 sL (sS 1 (sR 73 5 94 4 sL) sL)))) sL))) 8 ((rkids (M2 ^^^ maskOf 1794 INP2P) 8 147 [55,62,63] (((expand 9 (c4V.drop 5)).drop 61).take 1)).drop 2) (by decide +kernel)

theorem c4_n122 : ANL 8 (rkids (M2 ^^^ maskOf 1794 INP2P) 8 147 [55,62,63] (((expand 9 (c4V.drop 5)).drop 61).take 1)) := by
  apply anl_first (rkids (M2 ^^^ maskOf 1794 INP2P) 8 147 [55,62,63] (((expand 9 (c4V.drop 5)).drop 61).take 1)) 2 c4_n123
  exact c4_n124

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c4_n121c : (((expand 9 (c4V.drop 5)).drop 61).take 1).all (rchk (M2 ^^^ maskOf 1794 INP2P) 8 147 9 8 [55,62,63]) = true := by decide +kernel

theorem c4_n121 : ANL 9 (((expand 9 (c4V.drop 5)).drop 61).take 1) :=
  anl_restrict (by decide +kernel) c4_n121c c4_n122

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c4_n125 : ANL 9 (((expand 9 (c4V.drop 5)).drop 62).take 2) :=
  snd_use (sS 1 (sE (sS 6 (sS 3 (sS 1 (sR 3098 15 84 5 sL) (sS 1 (sR 1330 8 84 5 sL) (sE (sS 4 (sS 2 sL (sS 1 sL (sR 1286 0 84 5 sL))) (sS 2 (sS 1 (sR 68 1 110 6 sL) sL) (sS 1 (sR 3354 0 84 3 sL) (sR 1298 8 84 5 sL))))))) (sS 1 (sE (sS 2 (sS 1 (sR 144 1 84 7 sL) sL) (sS 1 (sR 3090 0 84 5 sL) sL))) (sS 1 (sR 1330 8 84 5 sL) (sE (sS 2 (sS 1 (sR 102 0 110 4 sL) sL) (sS 1 sL (sS 1 (sR 1095 10 110 5 sL) sL))))))) (sS 3 (sS 1 (sR 1318 4 110 5 sL) (sS 1 (sE (sS 3 (sS 1 (sR 1330 8 84 5 sL) (sS 1 (sR 68 1 110 6 sL) (sR 107 14 94 3 sL))) (sS 1 (sR 1063 9 140 4 sL) (sS 1 (sR 1127 10 110 3 sL) sL)))) (sE (sS 3 (sS 1 sL (sS 1 (sR 1330 8 84 5 sL) sL)) (sS 2 (sS 1 (sR 1291 8 94 4 sL) (sR 1095 10 110 5 sL)) (sS 1 (sR 1031 9 110 5 sL) (sR 1291 8 94 4 sL))))))) (sS 1 (sR 1027 8 115 7 sL) (sS 1 (sE (sS 3 (sS 1 (sR 4 0 84 6 sL) sL) (sS 1 (sR 1031 9 140 5 sL) (sS 1 (sR 1298 0 84 5 sL) (sR 3 8 94 7 sL))))) (sE (sS 3 (sS 1 sL (sS 1 (sR 1298 8 84 5 sL) sL)) (sS 1 sL (sS 1 (sR 1286 4 84 5 sL) sL))))))))) (sE (sS 10 (sS 5 (sS 2 (sS 1 (sE (sS 2 (sS 1 (sR 4 0 84 6 sL) sL) sL)) (sR 1382 0 110 4 sL)) (sS 1 (sE (sS 2 sL (sS 1 sL (sS 1 sL (sR 310 9 84 4 sL))))) (sS 1 (sR 1298 8 110 6 sL) (sE (sS 5 (sS 2 (sS 1 sL (sR 144 1 84 7 sL)) (sS 1 sL (sS 1 (sR 260 0 84 6 sL) (sR 75 14 94 4 sL)))) (sS 3 (sS 1 sL (sS 1 (sE (sS 1 sL (sR 276 0 84 4 sL))) sL)) sL)))))) (sS 2 (sS 1 (sR 2 15 140 8 sL) (sE (sS 4 (sS 2 sL (sS 1 (sR 3 8 94 7 sL) (sE (sS 1 sL (sR 3 8 94 6 sL))))) (sS 2 (sS 1 (sR 75 14 94 4 sL) sL) (sS 1 (sR 1298 0 84 5 sL) (sR 3 8 94 7 sL)))))) (sS 1 (sE (sS 1 sL (sR 3 8 94 7 sL))) (sS 1 (sE (sS 3 (sS 1 (sR 68 0 97 5 sL) (sS 1 sL (sR 70 0 110 5 sL))) (sS 2 (sS 1 sL (sR 1031 9 110 5 sL)) sL))) (sR 1382 0 110 4 sL))))) (sS 5 (sS 2 (sS 1 (sE (sS 1 sL (sS 1 (sR 1095 10 110 4 sL) (sR 7 9 110 6 sL)))) (sE (sS 5 (sS 2 sL (sS 1 (sR 4 0 140 6 sL) (sS 1 (sR 75 14 94 4 sL) sL))) (sS 2 (sS 1 (sR 1095 10 110 4 sL) sL) (sS 1 (sR 1031 9 140 5 sL) sL))))) (sS 1 (sR 1351 10 110 4 sL) (sS 1 (sE (sS 3 sL (sS 1 sL (sS 1 (sR 1031 9 110 5 sL) (sR 260 0 84 5 sL))))) (sR 148 15 89 6 sL)))) (sS 2 (sS 1 (sR 260 0 84 6 sL) (sR 1287 9 110 5 sL)) (sS 1 (sE (sS 2 (sS 1 sL (sR 3 8 94 7 sL)) (sS 1 (sR 7 9 110 6 sL) (sS 1 (sR 1031 9 140 5 sL) (sR 1298 8 147 5 sL))))) (sS 1 (sR 1287 9 110 5 sL) sL))))))) 9 (((expand 9 (c4V.drop 5)).drop 62).take 2) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c4_n127 : ANL 8 (rkids (M2 ^^^ maskOf 1792 INP2P) 0 140 [63] (((expand 9 (c4V.drop 5)).drop 64).take 1)) :=
  snd_use (sE (sS 16 (sS 8 (sS 4 (sS 2 (sS 1 (sR 3858 0 84 5 sL) (sR 3858 0 94 5 sL)) (sS 1 (sR 54 0 84 4 sL) (sR 54 0 110 4 sL))) (sS 2 (sS 1 sL (sR 1860 0 110 5 sL)) (sS 1 (sR 4 0 84 6 sL) sL))) (sS 4 (sS 2 (sS 1 (sR 3858 0 84 5 sL) sL) sL) (sS 2 (sS 1 (sR 4 0 84 6 sL) (sR 1810 0 110 6 sL)) sL))) (sS 8 (sS 4 (sS 2 (sS 1 (sR 1860 0 110 5 sL) (sR 1861 5 98 5 sL)) (sS 1 sL (sR 1810 0 114 6 sL))) (sS 2 (sS 1 (sR 4 0 84 6 sL) sL) (sS 1 sL (sR 16 0 89 6 sL)))) (sS 4 (sS 2 sL (sS 1 (sE (sS 2 (sS 1 (sR 12 0 84 4 sL) sL) (sS 1 (sR 1811 8 114 4 sL) (sS 1 sL (sR 1558 0 84 4 sL))))) (sR 1860 0 98 5 sL))) (sS 2 (sS 1 sL (sR 3858 0 84 5 sL)) sL))))) 8 (rkids (M2 ^^^ maskOf 1792 INP2P) 0 140 [63] (((expand 9 (c4V.drop 5)).drop 64).take 1)) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c4_n126c : (((expand 9 (c4V.drop 5)).drop 64).take 1).all (rchk (M2 ^^^ maskOf 1792 INP2P) 0 140 9 8 [63]) = true := by decide +kernel

theorem c4_n126 : ANL 9 (((expand 9 (c4V.drop 5)).drop 64).take 1) :=
  anl_restrict (by decide +kernel) c4_n126c c4_n127

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c4_n128 : ANL 9 (((expand 9 (c4V.drop 5)).drop 65).take 4) :=
  snd_use (sS 2 (sS 1 (sE (sS 5 (sS 2 (sS 1 (sE (sS 2 (sS 1 sL (sR 3094 0 84 4 sL)) (sS 1 sL (sS 1 (sR 4 0 84 6 sL) sL)))) (sE (sS 2 (sS 1 (sR 1106 15 94 5 sL) (sR 3090 0 84 5 sL)) (sS 1 sL (sS 1 sL (sR 91 15 94 4 sL)))))) (sS 1 (sE (sS 2 (sS 1 (sR 1110 0 110 4 sL) sL) (sS 1 sL (sS 1 sL (sR 7 9 110 6 sL))))) (sS 1 (sE (sS 2 (sS 1 (sR 68 0 97 5 sL) sL) (sS 1 (sR 3078 15 84 5 sL) (sS 1 (sR 1031 9 140 5 sL) sL)))) (sR 1074 8 84 5 sL)))) (sS 2 (sS 1 (sR 1074 8 84 5 sL) (sR 36 0 110 5 sL)) (sS 1 (sR 36 14 110 5 sL) (sS 1 (sE (sS 3 (sS 1 (sR 4 0 84 6 sL) sL) (sS 1 (sR 1031 9 140 5 sL) (sS 1 (sR 1298 0 84 5 sL) (sR 3 8 94 7 sL))))) (sE (sS 3 (sS 1 sL (sS 1 (sR 91 15 94 4 sL) (sR 7 9 110 6 sL))) (sS 1 sL (sS 1 (sR 260 0 84 5 sL) (sR 15 14 115 4 sL)))))))))) (sR 1286 0 84 6 sL)) (sS 1 (sE (sS 4 (sS 2 (sS 1 (sE (sS 2 (sS 1 (sR 104 0 94 5 sL) (sR 3094 0 84 4 sL)) (sS 1 sL (sR 716 1 97 3 sL)))) (sR 520 14 95 7 sL)) (sS 1 (sR 1330 8 84 5 sL) (sE (sS 2 (sS 1 (sR 1110 0 110 4 sL) sL) (sS 1 (sR 1031 9 110 5 sL) (sR 2699 8 95 4 sL)))))) (sS 2 (sS 1 (sR 1027 8 95 7 sL) (sR 1318 14 110 5 sL)) (sS 1 (sR 2699 8 95 4 sL) (sR 715 14 95 4 sL))))) (sR 3098 0 84 5 sL))) 9 (((expand 9 (c4V.drop 5)).drop 65).take 4) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c4_n131 : ANL 8 ((expand 8 (((expand 9 (c4V.drop 5)).drop 69).take 1)).take 24) :=
  snd_use (sS 12 (sS 6 (sS 3 (sS 1 (sR 1290 14 84 6 sL) (sS 1 (sR 1290 0 131 6 (sR 3378 0 84 3 sL)) (sR 310 0 84 4 sL))) (sS 1 (sR 310 0 110 4 sL) (sS 1 (sE (sS 3 (sS 1 (sR 3370 0 84 4 sL) (sS 1 (sR 1318 0 84 5 sL) (sE (sS 2 (sS 1 sL (sR 1286 0 84 4 sL)) sL)))) (sS 2 (sS 1 (sR 2 15 114 7 sL) (sR 1286 0 84 5 sL)) (sS 1 (sR 7 9 110 6 sL) sL)))) (sE (sS 3 (sS 1 (sR 1322 0 84 5 sL) (sS 1 (sR 8 15 114 6 sL) (sR 1350 0 110 4 sL))) (sS 2 (sS 1 (sR 1302 0 84 4 sL) (sR 7 9 110 6 sL)) (sS 1 sL (sR 8 0 131 6 sL)))))))) (sS 3 (sS 1 (sR 1286 0 131 6 sL) (sS 1 (sR 1032 14 95 7 (sE (sS 10 sL (sS 4 (sS 2 sL (sS 1 sL (sR 1050 0 84 4 sL))) sL)))) (sE (sS 3 (sS 1 (sR 54 0 84 4 sL) (sS 1 sL (sR 2 15 114 7 sL))) (sS 2 (sS 1 sL (sR 1028 11 84 6 sL)) (sS 1 sL (sR 15 14 115 4 sL))))))) (sS 1 (sR 1286 14 84 6 sL) (sS 1 (sR 3378 0 84 4 sL) (sE (sS 3 (sS 1 (sE (sS 2 (sS 1 sL (sR 1286 0 84 4 sL)) sL)) (sS 1 sL (sR 2 15 114 7 sL))) (sS 2 (sS 1 (sR 1286 0 84 5 sL) (sR 7 9 110 6 sL)) (sS 1 (sR 15 14 115 4 sL) sL)))))))) (sS 6 (sS 3 (sS 1 (sR 1286 14 84 6 sL) (sS 1 (sE (sS 3 (sS 1 (sR 1298 0 84 5 sL) (sS 1 (sR 64 0 110 6 sL) (sR 1347 10 94 4 sL))) (sS 2 (sS 1 sL (sR 2 15 114 7 sL)) (sS 1 (sR 15 14 115 4 sL) sL)))) (sR 1290 0 114 6 sL))) (sS 1 (sR 1290 14 84 6 sL) (sS 1 (sR 1286 14 84 6 sL) (sR 1290 14 84 6 sL)))) (sS 3 (sS 1 (sR 1291 8 94 4 sL) (sS 1 (sR 2 15 114 8 sL) (sE (sS 3 (sS 1 (sR 3130 0 84 3 sL) (sS 1 (sR 7 9 110 6 sL) (sR 1286 0 84 5 sL))) (sS 1 (sR 75 14 114 4 sL) (sS 1 sL (sR 15 14 115 4 sL))))))) (sS 1 (sE (sS 2 (sS 1 (sR 8 15 114 6 sL) sL) sL)) (sS 1 (sR 3354 0 84 4 sL) (sR 1032 14 95 7 sL)))))) 8 ((expand 8 (((expand 9 (c4V.drop 5)).drop 69).take 1)).take 24) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c4_n132 : ANL 8 (((expand 8 (((expand 9 (c4V.drop 5)).drop 69).take 1)).drop 24).take 17) :=
  snd_use (sS 8 (sS 4 (sS 2 (sS 1 (sR 1290 14 84 6 sL) (sR 1351 10 110 4 sL)) (sS 1 (sR 1286 14 84 6 sL) (sR 1351 10 110 3 sL))) (sS 2 (sS 1 (sR 1286 0 84 6 sL) (sR 1286 14 84 6 sL)) (sS 1 (sE (sS 3 (sS 1 sL (sS 1 (sR 91 15 94 4 sL) (sR 1286 0 84 5 sL))) sL)) (sR 1351 10 110 3 sL)))) (sS 4 (sS 2 (sS 1 (sR 7 9 110 7 sL) (sR 1095 10 110 5 sL)) (sS 1 (sE (sS 2 (sS 1 sL (sR 7 9 110 6 sL)) (sS 1 sL (sS 1 sL (sR 5 5 131 6 sL))))) (sR 3378 0 84 4 sL))) (sS 2 (sS 1 (sE (sS 5 (sS 2 (sS 1 (sR 1302 0 131 4 sL) sL) (sS 1 (sR 1302 0 84 4 sL) (sS 1 (sR 512 0 114 7 sL) (sR 1298 0 84 5 sL)))) (sS 2 (sS 1 (sR 2 0 131 7 sL) sL) (sS 1 sL (sS 1 (sR 310 3 84 4 sL) (sR 1351 10 110 3 sL)))))) (sR 15 14 115 5 sL)) (sS 1 (sE (sS 3 (sS 1 sL (sS 1 sL (sR 8 15 114 6 sL))) (sS 1 (sR 7 9 110 6 sL) (sS 1 (sR 1319 9 110 3 sL) sL)))) (sS 1 (sE (sS 5 (sS 2 (sS 1 sL (sR 1286 0 131 5 sL)) (sS 1 (sR 2 15 114 7 sL) (sS 1 (sR 15 14 115 4 sL) (sR 7 9 110 6 sL)))) (sS 2 (sS 1 (sR 15 14 115 4 sL) sL) (sS 1 (sR 15 14 115 4 sL) (sS 1 sL (sR 15 14 115 4 sL)))))) (sE (sS 17 (sS 8 (sS 4 (sS 2 sL (sS 1 (sR 310 0 84 4 sL) (sR 310 0 110 4 sL))) (sS 2 (sS 1 sL (sR 4 1 131 6 sL)) sL)) (sS 4 (sS 2 (sS 1 sL (sR 267 8 94 4 sL)) sL) (sS 2 (sS 1 (sR 4 11 84 6 sL) sL) (sS 1 (sR 2059 8 94 4 sL) sL)))) (sS 9 (sS 4 (sS 2 (sS 1 (sR 1351 10 110 3 sL) (sR 1127 10 110 3 sL)) (sS 1 (sR 1031 9 140 5 sL) sL)) (sS 2 sL (sS 1 sL (sS 1 sL (sE (sS 2 sL (sS 1 sL (sR 276 0 89 4 sL)))))))) (sS 4 sL (sS 2 (sS 1 (sE (sS 1 (sR 1031 9 140 4 sL) sL)) sL) sL)))))))))) 8 (((expand 8 (((expand 9 (c4V.drop 5)).drop 69).take 1)).drop 24).take 17) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c4_n133 : ANL 8 ((expand 8 (((expand 9 (c4V.drop 5)).drop 69).take 1)).drop 41) :=
  snd_use (sS 8 (sS 4 (sS 2 (sS 1 (sE (sS 3 (sS 1 (sR 8 0 131 6 sL) (sS 1 sL (sR 2 15 114 7 sL))) (sS 1 (sR 7 9 110 6 sL) (sS 1 (sR 1302 0 84 4 sL) sL)))) (sE (sS 3 (sS 1 (sR 267 8 94 4 sL) (sS 1 sL (sR 1351 10 110 3 sL))) (sS 1 (sR 1286 0 84 5 sL) sL)))) (sS 1 (sR 2 15 114 8 sL) (sE (sS 3 (sS 1 sL (sS 1 (sR 2 15 114 7 sL) sL)) (sS 1 sL (sS 1 (sR 15 14 115 4 sL) sL)))))) (sS 2 (sS 1 sL (sR 1287 9 110 5 sL)) (sS 1 (sR 1306 0 84 5 sL) (sE (sS 2 (sS 1 (sR 5 5 89 6 sL) (sE (sS 1 sL (sR 2 15 114 6 sL)))) (sS 1 sL (sS 1 (sR 15 14 115 4 sL) (sR 1286 0 131 5 sL)))))))) (sS 4 (sS 2 (sS 1 (sE (sS 3 (sS 1 sL (sS 1 (sR 91 15 94 4 sL) (sR 7 9 110 6 sL))) (sS 1 sL (sS 1 (sR 260 0 84 5 sL) (sR 15 14 115 4 sL))))) (sR 715 14 95 4 sL)) (sS 1 (sE (sS 3 (sS 1 (sR 2 15 114 7 sL) (sS 1 (sR 1286 0 84 5 sL) (sR 7 9 110 6 sL))) (sS 1 (sR 15 14 115 4 sL) (sS 1 sL (sR 1358 0 116 3 sL))))) (sR 1286 14 84 6 sL))) (sS 2 (sS 1 (sR 1286 14 84 6 sL) (sE (sS 2 (sS 1 sL (sR 2 15 114 7 sL)) (sS 1 (sR 1286 0 84 5 sL) sL)))) (sS 1 (sE (sS 2 sL (sS 1 sL (sS 1 (sR 1351 10 110 3 sL) sL)))) (sS 1 (sE (sS 2 (sS 1 (sR 1291 8 94 4 sL) (sR 1286 0 84 5 sL)) (sS 1 (sR 1351 10 110 3 sL) (sS 1 (sR 15 14 115 4 sL) (sR 79 14 115 3 sL))))) (sR 1290 14 84 6 sL)))))) 8 ((expand 8 (((expand 9 (c4V.drop 5)).drop 69).take 1)).drop 41) (by decide +kernel)

theorem c4_n130 : ANL 8 (expand 8 (((expand 9 (c4V.drop 5)).drop 69).take 1)) := by
  apply anl_first (expand 8 (((expand 9 (c4V.drop 5)).drop 69).take 1)) 24 c4_n131
  apply anl_next (expand 8 (((expand 9 (c4V.drop 5)).drop 69).take 1)) 24 17 c4_n132
  exact c4_n133

set_option maxRecDepth 100000 in
theorem c4_n129g : (((expand 9 (c4V.drop 5)).drop 69).take 1).all (fun ws => !(ws == [M60])) = true := by decide +kernel

theorem c4_n129 : ANL 9 (((expand 9 (c4V.drop 5)).drop 69).take 1) :=
  anl_expand (k := 7) c4_n129g c4_n130

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c4_n134 : ANL 9 (((expand 9 (c4V.drop 5)).drop 70).take 6) :=
  snd_use (sS 3 (sS 1 (sE (sS 6 (sS 3 (sS 1 (sE (sS 2 (sS 1 (sR 3098 0 84 5 sL) (sR 4 0 84 6 sL)) sL)) (sS 1 (sR 1330 8 84 5 sL) (sE (sS 2 (sS 1 (sR 144 1 84 7 sL) (sR 1318 4 110 5 sL)) (sS 1 sL (sS 1 (sR 3130 0 84 3 sL) sL)))))) (sS 1 (sE (sS 3 (sS 1 (sR 3098 0 84 5 sL) (sS 1 (sR 1050 0 84 5 sL) (sR 1318 4 110 5 sL))) (sS 2 (sS 1 sL (sR 11 8 131 5 sL)) (sS 1 sL (sR 267 8 94 4 sL))))) (sS 1 (sR 8 0 95 7 sL) (sR 1318 4 110 5 sL)))) (sS 3 (sS 1 (sR 1095 10 110 5 sL) (sS 1 (sE (sS 4 (sS 2 (sS 1 sL (sR 1330 8 84 5 sL)) (sS 1 sL (sR 1298 0 84 5 sL))) (sS 2 sL (sS 1 (sR 1286 4 84 5 sL) (sR 1351 10 110 3 sL))))) (sR 1318 14 110 5 sL))) (sS 1 (sE (sS 3 (sS 1 (sR 68 1 97 5 sL) (sS 1 sL (sR 75 14 94 4 sL))) (sS 1 (sR 36 0 140 5 sL) sL))) (sS 1 (sE (sS 3 (sS 1 sL (sS 1 (sR 1298 8 84 5 sL) sL)) (sS 1 sL (sS 1 (sR 1286 4 84 5 sL) sL)))) (sE (sS 3 (sS 1 sL (sS 1 (sR 91 15 94 4 sL) (sR 7 9 110 6 sL))) (sS 1 sL (sS 1 (sR 260 0 84 5 sL) (sR 15 14 115 4 sL)))))))))) (sS 1 (sE (sS 10 (sS 5 (sS 2 (sS 1 (sE (sS 1 (sR 3098 0 84 4 sL) (sS 1 sL (sR 5 5 89 6 sL)))) (sE (sS 3 (sS 1 sL (sS 1 (sR 4 0 84 6 sL) (sR 3090 0 84 5 sL))) sL))) (sS 1 (sR 3378 0 84 4 sL) (sS 1 (sE (sS 1 sL (sE (sS 1 sL (sR 276 0 84 4 sL))))) (sE (sS 4 (sS 2 (sS 1 (sR 3098 0 84 4 sL) sL) (sS 1 sL (sR 2 15 114 7 sL))) sL))))) (sS 2 (sS 1 (sR 3354 0 84 4 sL) (sE (sS 3 sL (sS 1 sL (sS 1 sL (sR 1298 0 84 5 sL)))))) (sS 1 (sR 1286 0 84 6 sL) (sS 1 (sE (sS 2 (sS 1 (sR 7 9 110 6 sL) sL) sL)) (sR 3378 0 84 4 sL))))) (sS 5 (sS 2 (sS 1 (sE (sS 2 sL (sS 1 sL (sS 1 sL (sR 310 3 84 4 sL))))) (sE (sS 3 (sS 1 sL (sS 1 sL (sR 15 14 115 4 sL))) (sS 2 sL (sS 1 (sR 260 0 84 5 sL) (sR 15 14 115 4 sL)))))) (sS 1 (sE (sR 15 14 115 4 sL)) (sS 1 (sE (sS 5 (sS 2 (sS 1 sL (sE (sS 1 sL (sR 276 0 84 4 sL)))) (sS 1 (sR 2059 8 94 4 sL) (sS 1 sL (sR 3078 0 140 5 sL)))) (sS 3 (sS 1 sL (sS 1 (sR 272 0 89 6 sL) sL)) sL))) (sR 2 15 114 8 sL)))) (sS 2 (sS 1 (sR 1306 4 84 5 sL) (sE (sS 2 (sS 1 (sR 5 5 89 6 sL) sL) (sS 1 sL (sS 1 (sR 15 14 115 4 sL) (sR 1286 14 131 5 sL)))))) (sS 1 (sR 1306 0 84 5 sL) (sS 1 sL (sR 260 0 84 6 sL))))))) (sE (sS 5 (sS 2 (sS 1 (sR 3746 8 84 5 sL) (sR 1042 1 110 7 sL)) (sS 1 (sR 2699 8 95 4 sL) (sS 1 (sE (sS 2 sL (sS 1 sL (sS 1 sL (sR 1043 8 94 5 sL))))) (sR 1031 9 110 6 sL)))) (sS 3 (sS 1 (sR 3091 8 131 5 sL) (sS 1 (sE (sS 2 (sS 1 (sR 3746 1 84 4 sL) sL) (sS 1 sL (sS 1 (sR 1031 9 110 5 sL) (sR 15 14 115 4 sL))))) (sR 1027 14 110 7 sL))) (sS 1 sL (sS 1 (sR 1031 9 110 6 sL) (sE (sS 3 (sS 1 sL (sS 1 (sR 2 15 114 7 sL) sL)) (sS 1 sL (sS 1 (sR 15 14 115 4 sL) sL))))))))))) (sS 1 (sR 3130 0 94 5 sL) (sS 1 (sR 1319 9 116 5 sL) (sR 1338 0 94 5 sL)))) 9 (((expand 9 (c4V.drop 5)).drop 70).take 6) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c4_n135 : ANL 9 (((expand 9 (c4V.drop 5)).drop 76).take 7) :=
  snd_use (sS 3 (sS 1 (sE (sS 7 (sS 3 (sS 1 (sR 1330 0 114 5 sL) (sS 1 sL (sR 3354 0 84 4 sL))) (sS 2 (sS 1 (sR 1330 8 84 5 sL) (sE (sS 3 (sS 1 (sR 3098 0 84 4 sL) (sS 1 (sR 1043 9 114 5 sL) sL)) (sS 1 sL (sS 1 sL (sR 1042 0 147 6 sL)))))) (sS 1 sL (sR 1318 0 84 5 sL)))) (sS 4 (sS 2 (sS 1 (sR 1318 14 110 5 sL) (sR 1351 10 110 4 sL)) (sS 1 (sE (sS 3 (sS 1 (sR 12 3 140 5 sL) (sS 1 (sR 1187 8 95 5 sL) (sR 1095 10 110 4 sL))) (sS 2 (sS 1 (sR 1031 9 140 5 sL) sL) (sS 1 sL (sR 4 0 131 6 sL))))) (sE (sS 2 (sS 1 (sR 3 8 94 7 sL) sL) (sS 1 (sR 7 9 110 6 sL) (sS 1 (sR 1031 9 140 5 sL) (sR 1298 8 147 5 sL))))))) (sS 2 (sS 1 (sE (sS 2 (sS 1 (sR 5 5 89 6 sL) sL) (sS 1 (sR 15 14 115 4 sL) (sS 1 sL (sR 1286 14 131 5 sL))))) (sR 260 0 84 6 sL)) (sS 1 sL (sR 1318 0 110 5 sL)))))) (sS 1 (sR 1127 10 116 5 sL) (sE (sS 5 (sS 2 (sS 1 (sR 1050 8 84 6 sL) (sR 716 1 97 4 sL)) (sS 1 (sE (sS 2 sL (sS 1 sL (sS 1 (sR 1050 0 84 5 sL) (sR 1051 8 94 4 sL))))) (sS 1 sL (sR 740 1 97 4 sL)))) (sS 3 (sS 1 (sR 1028 11 84 7 sL) (sS 1 (sR 715 14 95 4 sL) (sE (sS 2 sL (sS 1 sL (sR 12 0 84 5 sL)))))) (sS 1 sL (sS 1 (sR 1050 0 84 6 sL) (sE (sS 3 (sS 1 sL (sS 1 sL (sR 1051 8 94 4 sL))) (sS 1 sL (sS 1 (sR 740 1 97 4 sL) (sR 15 14 140 4 sL)))))))))))) (sS 2 (sS 1 (sR 1318 9 110 6 (sS 2 (sS 1 sL (sR 1346 0 94 5 sL)) sL)) (sE (sS 5 (sS 2 (sS 1 (sE (sS 2 (sS 1 (sR 4 0 84 6 sL) (sR 3130 0 84 3 sL)) (sS 1 sL (sS 1 sL (sR 8 0 131 6 sL))))) (sR 1826 14 110 6 sL)) (sS 1 (sR 1318 4 110 5 sL) (sS 1 (sE (sS 2 (sS 1 (sR 70 0 110 5 sL) sL) (sS 1 sL (sR 7 9 110 6 sL)))) (sR 1315 8 110 5 sL)))) (sS 3 (sS 1 (sR 4 0 140 7 sL) (sS 1 (sE (sS 2 (sS 1 sL (sR 1298 0 84 5 sL)) (sS 1 sL (sR 4 0 140 6 sL)))) (sR 256 0 84 7 sL))) (sS 1 (sR 1286 14 84 6 sL) (sS 1 (sR 3354 0 84 4 sL) (sR 3354 0 84 4 sL))))))) (sS 1 (sR 1330 4 84 6 (sS 2 (sS 1 sL (sR 3330 0 84 5 sL)) sL)) (sE (sS 5 (sS 2 (sS 1 (sE (sS 2 (sS 1 (sR 4 0 84 6 sL) sL) (sS 1 (sR 4 0 84 6 sL) sL))) (sR 1330 8 84 5 sL)) (sS 1 (sR 1042 0 114 7 sL) (sS 1 (sR 1322 0 84 5 sL) (sR 1826 8 84 6 sL)))) (sS 3 (sS 1 (sE (sS 2 (sS 1 (sR 70 0 110 5 sL) sL) (sS 1 (sR 1127 10 110 3 sL) (sS 1 (sR 1027 8 95 6 sL) sL)))) (sS 1 (sR 1298 8 110 6 sL) (sR 256 0 84 7 sL))) (sS 1 (sE (sS 2 (sS 1 sL (sR 2 15 114 7 sL)) (sS 1 (sR 1286 0 84 5 sL) sL))) (sS 1 (sR 1351 10 110 4 sL) (sR 1351 10 110 4 sL))))))))) 9 (((expand 9 (c4V.drop 5)).drop 76).take 7) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c4_n136 : ANL 9 ((expand 9 (c4V.drop 5)).drop 83) :=
  snd_use (sS 2 (sS 1 (sE (sS 5 (sS 2 (sS 1 (sE (sS 2 (sS 1 (sR 4 0 84 6 sL) (sR 3130 0 84 3 sL)) (sS 1 sL (sS 1 (sR 3098 0 84 4 sL) sL)))) (sR 1330 8 84 5 sL)) (sS 1 (sR 3098 0 84 5 sL) (sS 1 (sR 1330 8 84 5 sL) (sR 1318 4 110 5 sL)))) (sS 3 (sS 1 (sE (sS 2 (sS 1 (sR 70 0 110 5 sL) sL) (sS 1 sL (sS 1 sL (sR 1095 10 110 4 sL))))) (sS 1 (sR 1318 14 110 5 sL) (sR 1095 10 110 5 sL))) (sS 1 (sR 1095 10 110 5 sL) (sS 1 (sE (sS 2 (sS 1 sL (sR 75 14 94 4 sL)) (sS 1 sL (sR 2059 8 94 4 sL)))) (sR 3098 0 84 5 sL)))))) (sE (sS 5 (sS 2 (sS 1 sL (sR 1330 0 94 5 sL)) (sS 1 (sR 1042 0 114 7 sL) (sS 1 (sE (sS 2 sL (sS 1 sL (sS 1 (sR 75 14 94 4 sL) (sR 1298 0 84 5 sL))))) (sR 1382 0 110 4 sL)))) (sS 3 (sS 1 sL (sS 1 (sR 1351 10 110 4 sL) sL)) (sS 1 (sR 3098 0 84 5 sL) (sS 1 (sR 256 0 84 7 sL) (sE (sS 2 sL (sS 1 (sR 1351 10 110 3 sL) sL))))))))) (sS 1 (sE (sS 5 (sS 2 (sS 1 (sR 1330 8 84 5 sL) (sR 3378 0 84 4 sL)) (sS 1 (sR 1330 8 84 5 sL) (sS 1 (sR 3354 0 84 4 sL) (sR 1318 4 110 5 sL)))) (sS 3 (sS 1 (sR 1382 0 110 4 sL) (sS 1 (sR 1318 14 110 5 sL) (sR 1351 10 110 4 sL))) (sS 1 (sE (sS 2 (sS 1 (sR 1298 0 84 5 sL) (sR 3354 0 84 3 sL)) (sS 1 (sR 3 8 94 7 sL) (sS 1 (sR 267 8 94 4 sL) (sR 3099 8 94 3 sL))))) (sS 1 (sE (sS 2 (sS 1 (sR 1291 8 94 4 sL) (sR 1286 0 84 5 sL)) (sS 1 (sR 1351 10 110 3 sL) (sS 1 (sR 15 14 115 4 sL) (sR 79 14 115 3 sL))))) (sE (sS 3 (sS 1 (sR 8 0 84 6 sL) (sS 1 (sR 75 14 94 4 sL) (sR 1027 8 114 6 sL))) (sS 1 (sR 2059 8 94 4 sL) (sS 1 (sR 3099 8 94 3 sL) (sR 79 14 115 3 sL)))))))))) (sE (sS 5 (sS 2 (sS 1 (sR 3378 0 84 4 sL) sL) (sS 1 (sR 3354 0 84 4 sL) (sS 1 sL (sR 1318 0 116 5 sL)))) (sS 3 (sS 1 sL (sS 1 (sE (sS 2 sL (sS 1 (sR 2059 8 94 4 sL) (sR 260 0 84 5 sL)))) (sR 4 9 140 7 sL))) (sS 1 (sR 1095 10 110 5 sL) (sS 1 (sE (sS 2 (sS 1 (sR 3354 0 84 3 sL) sL) sL)) (sR 256 0 84 7 sL)))))))) 9 ((expand 9 (c4V.drop 5)).drop 83) (by decide +kernel)

theorem c4_n80 : ANL 9 (expand 9 (c4V.drop 5)) := by
  apply anl_first (expand 9 (c4V.drop 5)) 5 c4_n81
  apply anl_next (expand 9 (c4V.drop 5)) 5 6 c4_n82
  apply anl_next (expand 9 (c4V.drop 5)) 11 2 c4_n83
  apply anl_next (expand 9 (c4V.drop 5)) 13 2 c4_n84
  apply anl_next (expand 9 (c4V.drop 5)) 15 1 c4_n85
  apply anl_next (expand 9 (c4V.drop 5)) 16 5 c4_n90
  apply anl_next (expand 9 (c4V.drop 5)) 21 6 c4_n91
  apply anl_next (expand 9 (c4V.drop 5)) 27 2 c4_n92
  apply anl_next (expand 9 (c4V.drop 5)) 29 2 c4_n93
  apply anl_next (expand 9 (c4V.drop 5)) 31 1 c4_n94
  apply anl_next (expand 9 (c4V.drop 5)) 32 4 c4_n100
  apply anl_next (expand 9 (c4V.drop 5)) 36 3 c4_n101
  apply anl_next (expand 9 (c4V.drop 5)) 39 1 c4_n102
  apply anl_next (expand 9 (c4V.drop 5)) 40 3 c4_n107
  apply anl_next (expand 9 (c4V.drop 5)) 43 2 c4_n108
  apply anl_next (expand 9 (c4V.drop 5)) 45 6 c4_n109
  apply anl_next (expand 9 (c4V.drop 5)) 51 1 c4_n110
  apply anl_next (expand 9 (c4V.drop 5)) 52 3 c4_n115
  apply anl_next (expand 9 (c4V.drop 5)) 55 1 c4_n116
  apply anl_next (expand 9 (c4V.drop 5)) 56 5 c4_n120
  apply anl_next (expand 9 (c4V.drop 5)) 61 1 c4_n121
  apply anl_next (expand 9 (c4V.drop 5)) 62 2 c4_n125
  apply anl_next (expand 9 (c4V.drop 5)) 64 1 c4_n126
  apply anl_next (expand 9 (c4V.drop 5)) 65 4 c4_n128
  apply anl_next (expand 9 (c4V.drop 5)) 69 1 c4_n129
  apply anl_next (expand 9 (c4V.drop 5)) 70 6 c4_n134
  apply anl_next (expand 9 (c4V.drop 5)) 76 7 c4_n135
  exact c4_n136

set_option maxRecDepth 100000 in
theorem c4_n79g : (c4V.drop 5).all (fun ws => !(ws == [M60])) = true := by decide +kernel

theorem c4_n79 : ANL 10 (c4V.drop 5) :=
  anl_expand (k := 8) c4_n79g c4_n80

theorem c4_n0 : ANL 10 c4V := by
  apply anl_first c4V 1 c4_n1
  apply anl_next c4V 1 1 c4_n71
  apply anl_next c4V 2 1 c4_n73
  apply anl_next c4V 3 1 c4_n75
  apply anl_next c4V 4 1 c4_n77
  exact c4_n79

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c4_chk : [c4R].all (rchk (M2 ^^^ maskOf 1026 INP2P) 4 115 12 10 [239,247,251,253,254,255]) = true := by decide +kernel

theorem c4_nl : ANL 12 [c4R] :=
  anl_restrict (by decide +kernel) c4_chk c4_n0

def c5R : List ℕ := [bigNat_4,bigNat_5,bigNat_6,bigNat_7,bigNat_8,bigNat_10,bigNat_11,bigNat_12,bigNat_13,bigNat_14,bigNat_15]
def c5V : List (List ℕ) :=
  rkids (M2 ^^^ maskOf 642 INP2P) 9 95 [127,191,223,239,255] [c5R]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c5_n1 : ANL 9 (c5V.take 2) :=
  snd_use (sS 1 (sR 1035 8 115 6 sL) (sR 898 8 114 8 (sE (sS 16 (sS 8 (sS 4 (sS 2 (sS 1 (sR 2962 3 84 5 sL) (sR 2962 3 113 5 sL)) (sS 1 (sR 918 3 84 5 sL) (sR 918 3 110 5 sL))) (sS 2 (sS 1 sL (sR 966 3 110 5 sL)) (sS 1 (sR 902 3 84 6 sL) (sE (sS 1 sL (sS 1 (sR 56 0 84 3 sL) sL)))))) (sS 4 (sS 2 (sS 1 (sR 2962 3 84 5 sL) sL) sL) (sS 2 (sS 1 (sR 900 3 84 6 sL) (sR 16 0 84 6 sL)) sL))) (sS 8 (sS 4 (sS 2 (sS 1 (sR 966 3 110 5 sL) (sR 966 3 134 5 sL)) (sS 1 sL (sR 16 0 89 6 sL))) (sS 2 (sS 1 (sR 902 3 84 6 sL) sL) (sS 1 sL (sR 16 0 89 6 sL)))) (sS 4 (sS 2 sL (sS 1 (sE (sS 2 (sS 1 (sR 910 3 84 4 sL) sL) (sS 1 (sR 17 5 89 4 sL) (sS 1 sL (sR 918 3 84 4 sL))))) (sR 966 3 110 5 sL))) (sS 2 (sS 1 sL (sR 2962 3 84 5 sL)) sL))))))) 9 (c5V.take 2) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c5_n2 : ANL 9 (c5V.drop 2) :=
  snd_use (sS 1 (sR 654 3 84 7 (sE (sS 12 (sS 6 (sS 3 (sS 1 sL (sS 1 (sR 718 1 115 5 sL) sL)) (sS 1 sL (sS 1 (sR 1738 1 95 5 sL) sL))) (sS 3 sL (sS 1 sL (sS 1 sL (sR 2128 0 94 3 sL))))) (sS 6 (sS 3 (sS 1 (sR 2128 0 94 3 sL) sL) sL) sL)))) (sS 1 (sR 1035 8 94 6 sL) (sE (sS 4 (sS 2 (sS 1 (sR 1674 1 84 6 sL) (sE (sS 1 (sR 1040 0 84 5 sL) (sS 1 sL (sR 646 1 115 6 sL))))) (sS 1 (sE (sS 1 sL (sS 1 (sR 3 8 114 6 sL) (sR 3 8 94 6 sL)))) (sE (sS 2 (sS 1 (sR 1674 1 84 5 sL) (sR 1025 5 89 5 sL)) (sS 1 sL (sR 75 14 94 4 sL)))))) (sS 2 (sS 1 (sE (sS 1 (sR 1670 1 84 5 sL) (sS 1 (sR 1025 5 89 5 sL) (sR 2055 9 115 5 sL)))) (sR 1025 5 89 6 sL)) (sS 1 (sE (sS 2 (sS 1 sL (sR 3 8 94 6 sL)) (sS 1 sL (sR 1025 5 89 5 sL)))) (sE (sS 2 (sS 1 (sR 902 3 84 5 sL) (sR 646 1 115 6 sL)) (sS 1 (sR 75 14 94 4 sL) (sS 1 (sR 2055 9 115 5 sL) (sR 1 5 89 6 sL))))))))))) 9 (c5V.drop 2) (by decide +kernel)

theorem c5_n0 : ANL 9 c5V := by
  apply anl_first c5V 2 c5_n1
  exact c5_n2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c5_chk : [c5R].all (rchk (M2 ^^^ maskOf 642 INP2P) 9 95 12 9 [127,191,223,239,255]) = true := by decide +kernel

theorem c5_nl : ANL 12 [c5R] :=
  anl_restrict (by decide +kernel) c5_chk c5_n0

def c6R : List ℕ := [bigNat_4,bigNat_6,bigNat_7,bigNat_8,bigNat_9,bigNat_10,bigNat_11,bigNat_12,bigNat_13,bigNat_14,bigNat_15]
def c6V : List (List ℕ) :=
  rkids (M2 ^^^ maskOf 672 INP2P) 4 115 [127,191,223,239,255] [c6R]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c6_n1 : ANL 9 (c6V.take 2) :=
  snd_use (sS 1 (sR 1705 6 115 6 sL) (sR 928 3 84 8 (sE (sS 16 (sS 8 (sS 4 (sS 2 (sS 1 (sR 2074 0 84 3 sL) (sR 2074 0 84 3 sL)) (sS 1 (sR 22 0 84 4 sL) (sR 54 0 110 4 sL))) (sS 2 (sS 1 sL (sR 996 3 110 5 sL)) (sS 1 (sR 4 0 84 6 sL) sL))) (sS 4 (sS 2 (sS 1 (sR 2064 0 84 5 sL) sL) sL) (sS 2 (sS 1 (sR 4 0 84 6 sL) (sR 16 0 110 6 sL)) sL))) (sS 8 (sS 4 (sS 2 (sS 1 (sR 996 3 110 5 sL) (sR 996 3 134 5 sL)) (sS 1 sL (sR 48 13 89 6 sL))) (sS 2 (sS 1 (sR 36 0 110 6 sL) sL) (sS 1 sL (sR 48 0 110 6 sL)))) (sS 4 (sS 2 sL (sS 1 (sE (sS 2 (sS 1 sL (sR 945 8 114 4 sL)) (sS 1 (sR 12 0 84 4 sL) (sS 1 sL (sR 20 0 84 4 sL))))) (sR 996 3 98 5 sL))) (sS 2 (sS 1 sL (sR 2064 0 84 5 sL)) sL))))))) 9 (c6V.take 2) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c6_n2 : ANL 9 (c6V.drop 2) :=
  snd_use (sS 1 (sR 689 8 113 7 (sE (sS 12 (sS 6 (sS 3 (sS 1 (sR 2049 5 89 5 sL) (sS 1 sL (sR 693 6 89 4 sL))) sL) (sS 3 sL (sS 1 (sR 2056 0 84 4 sL) (sS 1 (sR 2056 0 84 4 sL) (sR 2056 0 84 4 sL))))) sL))) (sS 1 (sR 1705 6 95 6 sL) (sE (sS 4 (sS 2 (sS 1 (sR 1064 0 98 6 sL) (sE (sS 1 (sR 192 1 95 6 sL) (sS 1 (sR 1712 1 84 5 sL) (sR 1032 0 84 5 sL))))) (sS 1 (sE (sS 2 (sS 1 (sR 8 0 84 6 sL) (sR 192 1 95 6 sL)) (sS 1 (sR 131 8 95 7 sL) (sS 1 (sR 64 13 94 6 sL) (sR 3 8 94 7 sL))))) (sE (sS 2 (sS 1 (sR 1032 0 84 5 sL) sL) (sS 1 sL (sR 75 14 94 5 sL)))))) (sS 2 (sS 1 (sE (sS 1 (sR 1028 0 84 5 sL) (sS 1 (sR 131 8 95 7 sL) sL))) (sR 1697 6 115 6 sL)) (sS 1 (sE (sS 2 (sS 1 (sR 1032 0 84 5 sL) (sR 3 8 94 7 sL)) (sS 1 sL (sR 1697 6 89 5 sL)))) (sE (sS 1 (sR 900 3 84 6 sL) (sS 1 (sR 75 14 94 5 sL) sL))))))))) 9 (c6V.drop 2) (by decide +kernel)

theorem c6_n0 : ANL 9 c6V := by
  apply anl_first c6V 2 c6_n1
  exact c6_n2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c6_chk : [c6R].all (rchk (M2 ^^^ maskOf 672 INP2P) 4 115 12 9 [127,191,223,239,255]) = true := by decide +kernel

theorem c6_nl : ANL 12 [c6R] :=
  anl_restrict (by decide +kernel) c6_chk c6_n0

def c7R : List ℕ := [bigNat_4,bigNat_5,bigNat_6,bigNat_7,bigNat_8,bigNat_9,bigNat_10,bigNat_11,bigNat_12,bigNat_13,bigNat_14,bigNat_15]
def c7V : List (List ℕ) :=
  rkids (M2 ^^^ maskOf 1442 INP2P) 8 96 [55,59,61,62,63,87,91,93,94,95,103,107,109,110,111,119,123,125,126,127] [c7R]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c7_n0 : ANL 7 c7V :=
  snd_use (sS 10 (sS 5 (sS 2 (sS 1 (sR 1 5 89 6 sL) (sR 1446 2 84 6 sL)) (sS 1 (sR 33 5 140 6 sL) (sS 1 (sR 1446 9 118 6 sL) sL))) (sS 2 (sS 1 (sR 33 5 110 6 sL) (sR 1446 2 84 6 sL)) (sS 1 (sR 1064 0 84 6 sL) (sS 1 (sR 16 0 110 6 sL) sL)))) (sS 5 (sS 2 (sS 1 (sR 1032 0 114 6 sL) (sR 16 4 84 6 sL)) (sS 1 (sR 8 0 84 6 sL) (sS 1 (sR 16 2 110 6 sL) sL))) (sS 2 sL (sS 1 (sE (sS 2 (sS 1 sL (sR 2072 0 84 3 sL)) sL)) (sS 1 (sE (sS 2 sL (sS 1 (sR 2072 0 84 3 sL) sL))) (sE (sS 14 (sS 7 (sS 3 (sS 1 sL (sS 1 (sR 1446 2 110 5 sL) sL)) (sS 2 (sS 1 (sE (sS 2 (sS 1 (sR 1430 2 84 3 sL) sL) sL)) sL) sL)) (sS 3 (sS 1 (sR 1430 2 84 4 sL) (sS 1 sL (sR 48 12 84 5 sL))) sL)) (sS 7 (sS 3 sL (sS 2 (sS 1 (sR 48 12 84 5 sL) sL) (sS 1 (sE (sS 2 sL (sS 1 (sR 16 0 114 4 sL) sL))) sL))) (sS 3 (sS 1 sL (sS 1 sL (sR 1446 2 110 5 sL))) (sS 2 sL (sS 1 (sE (sS 3 sL (sS 2 sL (sS 1 (sR 16 0 114 4 sL) (sR 16 0 114 4 sL))))) sL))))))))))) 7 c7V (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c7_chk : [c7R].all (rchk (M2 ^^^ maskOf 1442 INP2P) 8 96 12 7 [55,59,61,62,63,87,91,93,94,95,103,107,109,110,111,119,123,125,126,127]) = true := by decide +kernel

theorem c7_nl : ANL 12 [c7R] :=
  anl_restrict (by decide +kernel) c7_chk c7_n0

def ROOTSL : List (List ℕ) :=
  [[bigNat_4,bigNat_5,bigNat_6,bigNat_7,bigNat_8,bigNat_10,bigNat_11,bigNat_12,bigNat_13,bigNat_14],
   [bigNat_4,bigNat_5,bigNat_6,bigNat_7,bigNat_9,bigNat_10,bigNat_11,bigNat_12,bigNat_13,bigNat_14],
   [bigNat_4,bigNat_5,bigNat_6,bigNat_8,bigNat_9,bigNat_10,bigNat_11,bigNat_12,bigNat_13,bigNat_14],
   [bigNat_4,bigNat_5,bigNat_7,bigNat_8,bigNat_9,bigNat_10,bigNat_11,bigNat_12,bigNat_13,bigNat_14],
   [bigNat_4,bigNat_6,bigNat_7,bigNat_8,bigNat_9,bigNat_10,bigNat_11,bigNat_12,bigNat_13,bigNat_14],
   [bigNat_5,bigNat_6,bigNat_7,bigNat_8,bigNat_9,bigNat_10,bigNat_11,bigNat_12,bigNat_13,bigNat_14],
   [bigNat_4,bigNat_5,bigNat_6,bigNat_7,bigNat_8,bigNat_9,bigNat_10,bigNat_11,bigNat_12,bigNat_13,bigNat_14],
   [bigNat_4,bigNat_5,bigNat_6,bigNat_7,bigNat_8,bigNat_10,bigNat_11,bigNat_12,bigNat_13,bigNat_15],
   [bigNat_4,bigNat_5,bigNat_6,bigNat_7,bigNat_9,bigNat_10,bigNat_11,bigNat_12,bigNat_13,bigNat_15],
   [bigNat_4,bigNat_5,bigNat_6,bigNat_8,bigNat_9,bigNat_10,bigNat_11,bigNat_12,bigNat_13,bigNat_15],
   [bigNat_4,bigNat_5,bigNat_7,bigNat_8,bigNat_9,bigNat_10,bigNat_11,bigNat_12,bigNat_13,bigNat_15],
   [bigNat_4,bigNat_6,bigNat_7,bigNat_8,bigNat_9,bigNat_10,bigNat_11,bigNat_12,bigNat_13,bigNat_15],
   [bigNat_5,bigNat_6,bigNat_7,bigNat_8,bigNat_9,bigNat_10,bigNat_11,bigNat_12,bigNat_13,bigNat_15],
   [bigNat_4,bigNat_5,bigNat_6,bigNat_7,bigNat_8,bigNat_9,bigNat_10,bigNat_11,bigNat_12,bigNat_13,bigNat_15],
   [bigNat_4,bigNat_5,bigNat_6,bigNat_7,bigNat_8,bigNat_10,bigNat_12,bigNat_14,bigNat_15],
   [bigNat_4,bigNat_5,bigNat_6,bigNat_7,bigNat_9,bigNat_10,bigNat_12,bigNat_14,bigNat_15],
   [bigNat_4,bigNat_5,bigNat_6,bigNat_8,bigNat_9,bigNat_10,bigNat_12,bigNat_14,bigNat_15],
   [bigNat_4,bigNat_5,bigNat_7,bigNat_8,bigNat_9,bigNat_10,bigNat_12,bigNat_14,bigNat_15],
   [bigNat_4,bigNat_6,bigNat_7,bigNat_8,bigNat_9,bigNat_10,bigNat_12,bigNat_14,bigNat_15],
   [bigNat_5,bigNat_6,bigNat_7,bigNat_8,bigNat_9,bigNat_10,bigNat_12,bigNat_14,bigNat_15],
   [bigNat_4,bigNat_5,bigNat_6,bigNat_7,bigNat_8,bigNat_9,bigNat_10,bigNat_12,bigNat_14,bigNat_15],
   [bigNat_4,bigNat_5,bigNat_6,bigNat_7,bigNat_8,bigNat_10,bigNat_11,bigNat_12,bigNat_14,bigNat_15],
   [bigNat_4,bigNat_5,bigNat_6,bigNat_7,bigNat_9,bigNat_10,bigNat_11,bigNat_12,bigNat_14,bigNat_15],
   [bigNat_4,bigNat_5,bigNat_6,bigNat_8,bigNat_9,bigNat_10,bigNat_11,bigNat_12,bigNat_14,bigNat_15],
   [bigNat_4,bigNat_5,bigNat_7,bigNat_8,bigNat_9,bigNat_10,bigNat_11,bigNat_12,bigNat_14,bigNat_15],
   [bigNat_4,bigNat_6,bigNat_7,bigNat_8,bigNat_9,bigNat_10,bigNat_11,bigNat_12,bigNat_14,bigNat_15],
   [bigNat_5,bigNat_6,bigNat_7,bigNat_8,bigNat_9,bigNat_10,bigNat_11,bigNat_12,bigNat_14,bigNat_15],
   [bigNat_4,bigNat_5,bigNat_6,bigNat_7,bigNat_8,bigNat_9,bigNat_10,bigNat_11,bigNat_12,bigNat_14,bigNat_15],
   [bigNat_4,bigNat_5,bigNat_6,bigNat_7,bigNat_8,bigNat_10,bigNat_11,bigNat_13,bigNat_14,bigNat_15],
   [bigNat_4,bigNat_5,bigNat_6,bigNat_7,bigNat_9,bigNat_10,bigNat_11,bigNat_13,bigNat_14,bigNat_15],
   [bigNat_4,bigNat_5,bigNat_6,bigNat_8,bigNat_9,bigNat_10,bigNat_11,bigNat_13,bigNat_14,bigNat_15],
   [bigNat_4,bigNat_5,bigNat_7,bigNat_8,bigNat_9,bigNat_10,bigNat_11,bigNat_13,bigNat_14,bigNat_15],
   [bigNat_4,bigNat_6,bigNat_7,bigNat_8,bigNat_9,bigNat_10,bigNat_11,bigNat_13,bigNat_14,bigNat_15],
   [bigNat_5,bigNat_6,bigNat_7,bigNat_8,bigNat_9,bigNat_10,bigNat_11,bigNat_13,bigNat_14,bigNat_15],
   [bigNat_4,bigNat_5,bigNat_6,bigNat_7,bigNat_8,bigNat_9,bigNat_10,bigNat_11,bigNat_13,bigNat_14,bigNat_15],
   [bigNat_4,bigNat_5,bigNat_6,bigNat_7,bigNat_8,bigNat_10,bigNat_12,bigNat_13,bigNat_14,bigNat_15],
   [bigNat_4,bigNat_5,bigNat_6,bigNat_7,bigNat_9,bigNat_10,bigNat_12,bigNat_13,bigNat_14,bigNat_15],
   [bigNat_4,bigNat_5,bigNat_6,bigNat_8,bigNat_9,bigNat_10,bigNat_12,bigNat_13,bigNat_14,bigNat_15],
   [bigNat_4,bigNat_5,bigNat_7,bigNat_8,bigNat_9,bigNat_10,bigNat_12,bigNat_13,bigNat_14,bigNat_15],
   [bigNat_4,bigNat_6,bigNat_7,bigNat_8,bigNat_9,bigNat_10,bigNat_12,bigNat_13,bigNat_14,bigNat_15],
   [bigNat_5,bigNat_6,bigNat_7,bigNat_8,bigNat_9,bigNat_10,bigNat_12,bigNat_13,bigNat_14,bigNat_15],
   [bigNat_4,bigNat_5,bigNat_6,bigNat_7,bigNat_8,bigNat_9,bigNat_10,bigNat_12,bigNat_13,bigNat_14,bigNat_15],
   [bigNat_4,bigNat_5,bigNat_6,bigNat_7,bigNat_8,bigNat_11,bigNat_12,bigNat_13,bigNat_14,bigNat_15],
   [bigNat_4,bigNat_5,bigNat_6,bigNat_7,bigNat_9,bigNat_11,bigNat_12,bigNat_13,bigNat_14,bigNat_15],
   [bigNat_4,bigNat_5,bigNat_6,bigNat_8,bigNat_9,bigNat_11,bigNat_12,bigNat_13,bigNat_14,bigNat_15],
   [bigNat_4,bigNat_5,bigNat_7,bigNat_8,bigNat_9,bigNat_11,bigNat_12,bigNat_13,bigNat_14,bigNat_15],
   [bigNat_4,bigNat_6,bigNat_7,bigNat_8,bigNat_9,bigNat_11,bigNat_12,bigNat_13,bigNat_14,bigNat_15],
   [bigNat_5,bigNat_6,bigNat_7,bigNat_8,bigNat_9,bigNat_11,bigNat_12,bigNat_13,bigNat_14,bigNat_15],
   [bigNat_4,bigNat_5,bigNat_6,bigNat_7,bigNat_8,bigNat_9,bigNat_11,bigNat_12,bigNat_13,bigNat_14,bigNat_15],
   [bigNat_4,bigNat_5,bigNat_6,bigNat_7,bigNat_8,bigNat_10,bigNat_11,bigNat_12,bigNat_13,bigNat_14,bigNat_15],
   [bigNat_4,bigNat_5,bigNat_6,bigNat_7,bigNat_9,bigNat_10,bigNat_11,bigNat_12,bigNat_13,bigNat_14,bigNat_15],
   [bigNat_4,bigNat_5,bigNat_6,bigNat_8,bigNat_9,bigNat_10,bigNat_11,bigNat_12,bigNat_13,bigNat_14,bigNat_15],
   [bigNat_4,bigNat_5,bigNat_7,bigNat_8,bigNat_9,bigNat_10,bigNat_11,bigNat_12,bigNat_13,bigNat_14,bigNat_15],
   [bigNat_4,bigNat_6,bigNat_7,bigNat_8,bigNat_9,bigNat_10,bigNat_11,bigNat_12,bigNat_13,bigNat_14,bigNat_15],
   [bigNat_5,bigNat_6,bigNat_7,bigNat_8,bigNat_9,bigNat_10,bigNat_11,bigNat_12,bigNat_13,bigNat_14,bigNat_15],
   [bigNat_4,bigNat_5,bigNat_6,bigNat_7,bigNat_8,bigNat_9,bigNat_10,bigNat_11,bigNat_12,bigNat_13,bigNat_14,bigNat_15]]

set_option maxRecDepth 100000 in
theorem roots_lit : ROOTS = ROOTSL := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem group0 : (ROOTSL.take 6).all checkRoot = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem group1 : ((ROOTSL.drop 6).take 6).all checkRoot = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem group2 : ((ROOTSL.drop 12).take 2).all checkRoot = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem group3e : ((ROOTSL.drop 14).take 1) = [c0R] := by decide +kernel

theorem group3 : ANL 12 ((ROOTSL.drop 14).take 1) := by
  rw [group3e]
  exact c0_nl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem group4 : ((ROOTSL.drop 15).take 1).all checkRoot = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem group5e : ((ROOTSL.drop 16).take 1) = [c1R] := by decide +kernel

theorem group5 : ANL 12 ((ROOTSL.drop 16).take 1) := by
  rw [group5e]
  exact c1_nl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem group6 : ((ROOTSL.drop 17).take 1).all checkRoot = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem group7e : ((ROOTSL.drop 18).take 1) = [c2R] := by decide +kernel

theorem group7 : ANL 12 ((ROOTSL.drop 18).take 1) := by
  rw [group7e]
  exact c2_nl

set_option maxRecDepth 100000 in
theorem group8e : ((ROOTSL.drop 19).take 1) = [c3R] := by decide +kernel

theorem group8 : ANL 12 ((ROOTSL.drop 19).take 1) := by
  rw [group8e]
  exact c3_nl

set_option maxRecDepth 100000 in
theorem group9e : ((ROOTSL.drop 20).take 1) = [c4R] := by decide +kernel

theorem group9 : ANL 12 ((ROOTSL.drop 20).take 1) := by
  rw [group9e]
  exact c4_nl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem group10 : ((ROOTSL.drop 21).take 6).all checkRoot = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem group11 : ((ROOTSL.drop 27).take 6).all checkRoot = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem group12 : ((ROOTSL.drop 33).take 6).all checkRoot = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem group13 : ((ROOTSL.drop 39).take 6).all checkRoot = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem group14 : ((ROOTSL.drop 45).take 4).all checkRoot = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem group15e : ((ROOTSL.drop 49).take 1) = [c5R] := by decide +kernel

theorem group15 : ANL 12 ((ROOTSL.drop 49).take 1) := by
  rw [group15e]
  exact c5_nl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem group16 : ((ROOTSL.drop 50).take 3).all checkRoot = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem group17e : ((ROOTSL.drop 53).take 1) = [c6R] := by decide +kernel

theorem group17 : ANL 12 ((ROOTSL.drop 53).take 1) := by
  rw [group17e]
  exact c6_nl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem group18 : ((ROOTSL.drop 54).take 1).all checkRoot = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem group19e : (ROOTSL.drop 55) = [c7R] := by decide +kernel

theorem group19 : ANL 12 (ROOTSL.drop 55) := by
  rw [group19e]
  exact c7_nl

theorem roots_anl : ANL 12 ROOTS := by
  rw [roots_lit]
  apply anl_first ROOTSL 6 (anl_of_checkRoot group0)
  apply anl_next ROOTSL 6 6 (anl_of_checkRoot group1)
  apply anl_next ROOTSL 12 2 (anl_of_checkRoot group2)
  apply anl_next ROOTSL 14 1 group3
  apply anl_next ROOTSL 15 1 (anl_of_checkRoot group4)
  apply anl_next ROOTSL 16 1 group5
  apply anl_next ROOTSL 17 1 (anl_of_checkRoot group6)
  apply anl_next ROOTSL 18 1 group7
  apply anl_next ROOTSL 19 1 group8
  apply anl_next ROOTSL 20 1 group9
  apply anl_next ROOTSL 21 6 (anl_of_checkRoot group10)
  apply anl_next ROOTSL 27 6 (anl_of_checkRoot group11)
  apply anl_next ROOTSL 33 6 (anl_of_checkRoot group12)
  apply anl_next ROOTSL 39 6 (anl_of_checkRoot group13)
  apply anl_next ROOTSL 45 4 (anl_of_checkRoot group14)
  apply anl_next ROOTSL 49 1 group15
  apply anl_next ROOTSL 50 3 (anl_of_checkRoot group16)
  apply anl_next ROOTSL 53 1 group17
  apply anl_next ROOTSL 54 1 (anl_of_checkRoot group18)
  exact group19

theorem roots_no_live (l : List ℕ) (hl : l ∈ ROOTS) (hn : l.Nodup)
    (h : live bopP uopP M60 12 l.toFinset) : False :=
  roots_anl l hl hn h

theorem refute_core (C : Circuit) (hF : ∀ g ∈ C.gates, okGateN g) (hs : C.size ≤ 12)
    (hrep : PEqualNP.Represents.Represents (fun u v : Fin 6 => (4839969726 : ℕ).testBit (6 * u.val + v.val)) C) : False := by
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

def wit : Circuit :=
  ⟨[⟨.and, [1, 10]⟩,
    ⟨.or, [4, 6]⟩,
    ⟨.or, [0, 13]⟩,
    ⟨.or, [12, 11]⟩,
    ⟨.or, [2, 15]⟩,
    ⟨.or, [3, 16]⟩,
    ⟨.and, [14, 17]⟩,
    ⟨.or, [13, 16]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [5, 20]⟩,
    ⟨.or, [19, 21]⟩,
    ⟨.not, [22]⟩,
    ⟨.or, [18, 23]⟩], 24⟩

theorem wit_basis : PEqualNP.MetaComplexity.FanInTwo wit := by
  intro g hg
  simp only [wit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem wit_back : PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 wit := by
  unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack PEqualNP.MetaComplexity.NestedCover.gateAt
  decide +kernel

theorem wit_size : wit.size ≤ 13 := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem wit_rep : PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 4839969726 (6 * i.val + j.val)) wit := by
  unfold PEqualNP.Represents.Represents
  decide +kernel

end PEqualNP.Outside.V_meta_125307__k13

theorem PEqualNP.Outside.V_meta_125307__k13 : ((∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 4839969726 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 4839969726 (6 * i.val + j.val)) C →
  13 ≤ C.size)) := by
  refine ⟨⟨PEqualNP.Outside.V_meta_125307__k13.wit, PEqualNP.Outside.V_meta_125307__k13.wit_basis, PEqualNP.Outside.V_meta_125307__k13.wit_back, PEqualNP.Outside.V_meta_125307__k13.wit_size, PEqualNP.Outside.V_meta_125307__k13.wit_rep⟩, ?_⟩
  intro C hF _ hrep
  by_contra h
  have hs : C.size ≤ 12 := by omega
  exact PEqualNP.Outside.V_meta_125307__k13.refute_core C (fun g hg => ⟨(hF g hg).1, (hF g hg).2, by simp [PEqualNP.Outside.V_meta_125307__k13.NT]⟩) hs hrep
