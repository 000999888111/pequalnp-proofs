import PEqualNP.Defs

-- Modified from the live-wire and restriction proofs in V_meta_123955__k11.lean, the rectangle proof in L-meta-123683/Hull.lean, and the witness in L_meta_70046.lean. This version specializes them to table 9706659 and checks the remaining wire banks in layers.

namespace PEqualNP.Outside.V_meta_123648__k11
def bigNat_0 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x3fffff) 64) 0xffffffffffffffff) 64) 0xffffffffffffffff
def bigNat_1 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x400000) 64) 0x0) 64) 0x0
def bigNat_2 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0xfffffffffff) 64) 0xffffffffffffffff) 64) 0xffffffffffffffff) 64) 0xffffffffffffffff) 64) 0xffffffffffffffff
def bigNat_3 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0xfffffffffff) 64) 0xffffffffffffffff) 64) 0xffffffffffc00000) 64) 0x0) 64) 0x0
def bigNat_4 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0xe001c003) 64) 0x8007000e001c0038) 64) 0x7000e001c00000) 64) 0x0) 64) 0x3fffffff
def bigNat_5 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x7000e001c) 64) 0x38007000e001c0) 64) 0x38007000e000000) 64) 0x0) 64) 0xfffffffc0000000
def bigNat_6 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x1800300060) 64) 0xc0018003000600) 64) 0xc00180030000000) 64) 0x1ffffffffff) 64) 0xf000000000000000
def bigNat_7 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x1e003c00780) 64) 0xf001e003c007800) 64) 0xf001e003c0000000) 64) 0xfffe0000000000) 64) 0x0
def bigNat_8 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0xe001c003800) 64) 0x7000e001c0038007) 64) 0xe001c003fffff) 64) 0xff00000000000000) 64) 0x0
def bigNat_9 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x2000400080) 64) 0x100020004000800) 64) 0x100020004000007f) 64) 0xff000000000007ff) 64) 0xf0001fffc0007fff
def bigNat_10 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x24104820904) 64) 0x1208241048209041) 64) 0x2082410482000000) 64) 0x3fff800) 64) 0x3fff8000
def bigNat_11 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x48029005200) 64) 0xa40148029005200a) 64) 0x4014802900400000) 64) 0x1fffc000000) 64) 0xfffe00000000000
def bigNat_12 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0xa40148029) 64) 0x5200a401480290) 64) 0x5200a4014bfff80) 64) 0xfffe0000000000) 64) 0x0
def bigNat_13 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x91492292452) 64) 0x48a4914922924524) 64) 0x8a49149229000000) 64) 0x0) 64) 0x0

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

def P : ℕ := 150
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

def rows2P : List (Fin 5 × Fin 5) := [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(1,0),(1,0),(1,0),(1,0),(1,0),(1,0),(1,0),(1,0),(1,0),(1,0),(1,0),(1,0),(1,0),(1,0),(1,0),(1,2),(1,2),(1,2),(1,2),(1,2),(1,2),(1,2),(1,2),(1,2),(1,2),(1,2),(1,2),(1,2),(1,2),(1,2),(2,0),(2,0),(2,0),(2,0),(2,0),(2,0),(2,0),(2,0),(2,0),(2,0),(2,0),(2,0),(2,0),(2,0),(2,0),(2,1),(2,1),(2,1),(2,1),(2,1),(2,1),(2,1),(2,1),(2,1),(2,1),(2,1),(2,1),(2,1),(2,1),(2,1),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2),(3,3),(3,3),(3,3),(3,3),(3,3),(3,3),(3,3),(3,3),(3,3),(3,3),(3,3),(3,3),(3,3),(3,3),(3,3),(4,0),(4,0),(4,0),(4,0),(4,0),(4,0),(4,0),(4,0),(4,0),(4,0),(4,0),(4,0),(4,0),(4,0),(4,0),(4,3),(4,3),(4,3),(4,3),(4,3),(4,3),(4,3),(4,3),(4,3),(4,3),(4,3),(4,3),(4,3),(4,3),(4,3),(0,2),(0,3),(0,4),(1,1),(1,3),(1,4),(2,3),(2,4),(3,0),(3,1),(3,2),(3,4),(4,1),(4,2),(4,4),(0,2),(0,3),(0,4),(1,1),(1,3),(1,4),(2,3),(2,4),(3,0),(3,1),(3,2),(3,4),(4,1),(4,2),(4,4),(0,2),(0,3),(0,4),(1,1),(1,3),(1,4),(2,3),(2,4),(3,0),(3,1),(3,2),(3,4),(4,1),(4,2),(4,4),(0,2),(0,3),(0,4),(1,1),(1,3),(1,4),(2,3),(2,4),(3,0),(3,1),(3,2),(3,4),(4,1),(4,2),(4,4),(0,2),(0,3),(0,4),(1,1),(1,3),(1,4),(2,3),(2,4),(3,0),(3,1),(3,2),(3,4),(4,1),(4,2),(4,4),(0,2),(0,3),(0,4),(1,1),(1,3),(1,4),(2,3),(2,4),(3,0),(3,1),(3,2),(3,4),(4,1),(4,2),(4,4),(0,2),(0,3),(0,4),(1,1),(1,3),(1,4),(2,3),(2,4),(3,0),(3,1),(3,2),(3,4),(4,1),(4,2),(4,4),(0,2),(0,3),(0,4),(1,1),(1,3),(1,4),(2,3),(2,4),(3,0),(3,1),(3,2),(3,4),(4,1),(4,2),(4,4),(0,2),(0,3),(0,4),(1,1),(1,3),(1,4),(2,3),(2,4),(3,0),(3,1),(3,2),(3,4),(4,1),(4,2),(4,4),(0,2),(0,3),(0,4),(1,1),(1,3),(1,4),(2,3),(2,4),(3,0),(3,1),(3,2),(3,4),(4,1),(4,2),(4,4)]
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

def INP2P : List ℕ := [bigNat_4,bigNat_5,bigNat_6,bigNat_7,bigNat_8,bigNat_9,bigNat_10,bigNat_11,bigNat_12,bigNat_13]
def okRoot (l : List ℕ) : Bool :=
  !l.isEmpty && Nat.ble l.length (10 + 1) &&
    Nat.beq (ncuts (NT && !Nat.beq l.length (10 + 1)) l) M60 &&
    (if NT && Nat.beq l.length 10 then disjPair l else true)
def ROOTS : List (List ℕ) := INP2P.sublists.filter okRoot

lemma hX2P_len : X2P.length = 2 * P := by decide +kernel
lemma hX2P_wlen : ∀ w ∈ X2P, w.length = 10 := by decide +kernel
lemma hINP2P_nd : INP2P.Nodup := by decide +kernel
lemma hINP2P_cov : (List.range 10).all (fun i =>
    let x := beh X2P i
    Nat.beq x 0 || Nat.beq x M2 || INP2P.contains x) = true := by decide +kernel
lemma hGOAL_eq : enc (rows2P.map (fun p => (9706659 : ℕ).testBit (5 * p.1.val + p.2.val))) = M60 := by decide +kernel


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

def survivors (f : ℕ → ℕ) (l : List ℕ) : List ℕ :=
  (l.map f).filter (fun x => decide (¬ Dead x))

theorem survivors_pool (f : ℕ → ℕ) (l : List ℕ) :
    (survivors f l).toFinset = pool f l.toFinset := by
  ext x; simp [survivors, pool]

def maskOf : ℕ → List ℕ → ℕ
  | _, [] => 0
  | s, x :: xs => (if s.testBit 0 then x else 0) ||| maskOf (s >>> 1) xs

def plans : List (ℕ × ℕ × ℕ × ℕ) :=
  [(495,40,15,150), (503,48,15,150), (507,67,60,156), (509,69,30,154), (510,134,0,151), (751,553,45,153),
   (759,561,45,153), (763,579,60,156), (765,556,15,150), (766,556,15,150), (879,556,15,150), (887,564,15,150),
   (891,579,60,156), (893,581,30,154), (894,556,15,150), (943,556,15,150), (951,564,15,150), (955,643,60,156),
   (957,556,15,150), (958,646,0,151), (975,579,60,156), (983,594,0,150), (987,579,60,156), (989,581,30,154),
   (990,646,0,151), (1007,552,15,150), (1031199,553,45,153), (1031215,556,15,150), (1031223,556,15,150), (1019,579,60,156),
   (1023,516,0,150), (1047671,581,30,154), (1047675,596,0,150), (1047677,556,15,150), (1047678,556,15,150), (1047735,556,15,150),
   (1047739,564,15,150), (1047741,581,30,154), (1047742,556,15,150), (1047767,556,15,150), (1047771,564,15,150), (1047773,556,15,150),
   (1047774,646,0,151), (1047783,581,30,154), (1047787,596,0,150), (1047789,581,30,154), (1047790,646,0,151)]

def planAt (path : ℕ) : ℕ × ℕ × ℕ :=
  ((plans.find? (fun v => v.1 == path)).getD (0, 0, 0, P)).2

def cut (r : ℕ × ℕ × ℕ) : ℕ → ℕ := project (M2 ^^^ maskOf r.1 INP2P) r.2.1 r.2.2

def chk : ℕ → ℕ → ℕ → List ℕ → Bool
  | 0, _, k, ws => !viable k ws || !nopt k ws
  | d + 1, path, k, ws =>
    !viable k ws ||
      (bif Nat.beq (planAt path).1 0 then !nopt k ws else
        decide ((planAt path).2.1 < P ∧ P ≤ (planAt path).2.2 ∧ (planAt path).2.2 < 2 * P) &&
        decide (survivors (cut (planAt path)) ws).Nodup &&
        (survivors (cut (planAt path)) ws).sublists.all (fun l =>
          chk d (path * 1024 + enc ((survivors (cut (planAt path)) ws).map (fun x => l.contains x)))
            (k - lost (cut (planAt path)) ws.toFinset) l))

theorem chk_sound : ∀ (d path k : ℕ) (ws : List ℕ), ws.Nodup → chk d path k ws = true →
    live bopP uopP M60 k ws.toFinset → False := by
  intro d
  induction d with
  | zero =>
    intro path k ws nd h bad
    simp [chk, live_viable nd bad, nopt_complete k ws nd bad] at h
  | succ d ih =>
    intro path k ws nd h bad
    rw [chk, live_viable nd bad] at h
    cases hr : Nat.beq (planAt path).1 0
    · rw [hr] at h
      simp only [Bool.not_true, Bool.false_or, Bool.cond_false, Bool.and_eq_true, decide_eq_true_eq,
        List.all_eq_true] at h
      obtain ⟨⟨hpq, hxs⟩, hall⟩ := h
      obtain ⟨j, hj, hb⟩ := restrict_live (project_hom hpq.1 hpq.2.1 hpq.2.2) bad
      have hb' := build_mono hb (Nat.le_sub_of_add_le hj)
      rw [← survivors_pool] at hb'
      obtain ⟨S, hS, hlive⟩ := compress hb'
      have hl : ((survivors (cut (planAt path)) ws).filter (fun x => decide (x ∈ S))).toFinset = S := by
        ext x
        simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
        exact ⟨fun h => h.2, fun h => ⟨List.mem_toFinset.mp (hS h), h⟩⟩
      exact ih _ _ _ (hxs.filter _) (hall _ (List.mem_sublists.mpr List.filter_sublist)) (hl ▸ hlive)
    · rw [hr] at h
      simp [nopt_complete k ws nd bad] at h

def hullColumnMask : Nat := 32767
def hullHeads : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x80) 64) 0x100020004000800) 64) 0x1000200040008001
def hullLow : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x1fffbf) 64) 0xff7ffefffdfffbff) 64) 0xf7ffefffdfffbfff
def hullHigh : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x200040) 64) 0x80010002000400) 64) 0x800100020004000

def hullUniqueHere (ws : List Nat) : Nat :=
  let both := ws.foldl (fun (acc : Nat × Nat) w =>
    let sep := nsep0 w
    (acc.1 ||| sep, acc.2 ||| (acc.1 &&& sep))) (0, 0)
  M60 ^^^ both.2

def hullSummary (single w : Nat) : Nat × Nat × Nat × Nat :=
  let u := single &&& nsep0 w
  let rows := (((u &&& hullLow) + hullLow) ||| u) &&& hullHigh
  let c1 := u ||| (u >>> 15)
  let c2 := c1 ||| (c1 >>> 30)
  let c3 := c2 ||| (c2 >>> 60)
  (w, u, rows, (c3 ||| (c3 >>> 120)) &&& hullColumnMask)

def onlyWire (ws : List Nat) (w p q : Nat) : Bool :=
  ws.all fun v => Nat.beq v w || !(v.testBit (15*p)) || v.testBit (P+q)

def verifyCorner (ws : List Nat) (a b p q ap aq bp bq : Nat) : Bool :=
  !Nat.beq a b && Nat.blt p 10 && Nat.blt q 15 && Nat.blt ap 10 && Nat.blt bp 10 &&
    Nat.blt aq 15 && Nat.blt bq 15 &&
    onlyWire ws a p aq && onlyWire ws a ap q && onlyWire ws b p bq && onlyWire ws b bp q

def hullPair (ws : List Nat) (a b : Nat × Nat × Nat × Nat) : Bool :=
  let rm := a.2.2.1 &&& b.2.2.1
  let cm := a.2.2.2 &&& b.2.2.2
  if rm == 0 || cm == 0 then false else
    let p := rm.log2 / 15
    let q := cm.log2
    let col := hullHeads <<< q
    let off := p*15
    verifyCorner ws a.1 b.1 p q
      ((a.2.1 &&& col).log2 / 15) (((a.2.1 >>> off) &&& hullColumnMask).log2)
      ((b.2.1 &&& col).log2 / 15) (((b.2.1 >>> off) &&& hullColumnMask).log2)

def hullPairs (ws : List Nat) : List (Nat × Nat × Nat × Nat) → Bool
  | [] => false
  | x :: xs => xs.any (hullPair ws x) || hullPairs ws xs

def hullReject (ws : List Nat) : Bool :=
  let unique := hullUniqueHere ws
  hullPairs ws (ws.map (hullSummary unique))

section ForcedRectangles

variable {X Y : Type}

def Rectangular (f : X → Y → ℕ) : Prop :=
  ∀ p q p' q', f p q = f p' q' → f p q' = f p q

def splitLabel (f : X → Y → ℕ) (z : ℕ) (choice : X → Y → ℕ) (p : X) (q : Y) : ℕ :=
  if f p q = z then choice p q else f p q

theorem split_rectangular (f : X → Y → ℕ) (hf : Rectangular f) {z a b : ℕ}
    (choice : X → Y → ℕ) (values : ∀ p q, choice p q = a ∨ choice p q = b)
    (axis : (∀ p q q', choice p q' = choice p q) ∨
            (∀ p p' q, choice p q = choice p' q))
    (absent : ∀ p q, f p q ≠ a ∧ f p q ≠ b) :
    Rectangular (splitLabel f z choice) := by
  let restore := fun w => if w = a ∨ w = b then z else w
  have inv (p : X) (q : Y) : restore (splitLabel f z choice p q) = f p q := by
    by_cases e : f p q = z
    · simp [restore, splitLabel, e, values p q]
    · simp [restore, splitLabel, e, (absent p q).1, (absent p q).2]
  intro p q p' q' eq
  have old : f p q = f p' q' := (inv p q).symm.trans ((congrArg restore eq).trans (inv p' q'))
  have cross := hf p q p' q' old
  by_cases ez : f p q = z
  · have ez' : f p' q' = z := old.symm.trans ez
    have e := eq
    simp only [splitLabel, ez, ez', ite_true] at e
    simp only [splitLabel, cross, ez, ite_true]
    rcases axis with axis | axis
    · exact axis _ _ _
    · exact (axis p p' q').trans e.symm
  · simp only [splitLabel, cross, ez, ite_false]

def ForwardSeparator (pos : X → ℕ) (neg : Y → ℕ) (w : ℕ) (p : X) (q : Y) : Prop :=
  w.testBit (pos p) = true ∧ w.testBit (neg q) = false

theorem tight_rectangles (pos : X → ℕ) (neg : Y → ℕ)
    (hp : ∀ x, M60.testBit (pos x) = true) (hn : ∀ y, M60.testBit (neg y) = false)
    {k : ℕ} {s : Finset ℕ} (hl : live bopP uopP M60 k s) (hc : s.card = k + 1) :
    ∃ f : X → Y → ℕ, Rectangular f ∧ ∀ p q, f p q ∈ s ∧ ForwardSeparator pos neg (f p q) p q := by
  induction k generalizing s with
  | zero =>
    change s = {M60} at hl
    exact ⟨fun _ _ => M60, fun _ _ _ _ _ => rfl, fun p q => ⟨hl ▸ Finset.mem_singleton_self _, hp p, hn q⟩⟩
  | succ k ih =>
    rcases hl with skip | ⟨a, ha, b, hb, hab, z, hz, hout, rest, rfl, tail⟩ |
      ⟨a, _, z, _, hout, rest, rfl, tail⟩
    · have := live_card skip
      omega
    · have hzr : z ∉ rest := fun hm => hout (by simp [hm])
      have ht := live_card tail
      rw [Finset.card_insert_of_notMem hzr] at ht
      have h1 := Finset.card_insert_le a (insert b rest)
      have h2 := Finset.card_insert_le b rest
      have nextCard : (insert z rest).card = k + 1 := by
        rw [Finset.card_insert_of_notMem hzr]
        omega
      have har : a ∉ insert b rest := by
        intro h
        rw [Finset.insert_eq_of_mem h] at hc
        omega
      have hbr : b ∉ rest := by
        intro h
        rw [Finset.insert_eq_of_mem h] at h1 hc
        omega
      obtain ⟨f, rf, hf⟩ := ih tail nextCard
      have absent (p : X) (q : Y) : f p q ≠ a ∧ f p q ≠ b := by
        have m := Finset.mem_insert.mp (hf p q).1
        constructor
        · rintro e
          rw [e] at m
          rcases m with e | m
          · exact hout (e ▸ ha)
          · exact har (Finset.mem_insert_of_mem m)
        · rintro e
          rw [e] at m
          rcases m with e | m
          · exact hout (e ▸ hb)
          · exact hbr m
      have liftChoice (g : X → Y → ℕ) (range : ∀ p q, g p q = a ∨ g p q = b)
          (axis : (∀ p q q', g p q' = g p q) ∨ (∀ p p' q, g p q = g p' q))
          (correct : ∀ p q, f p q = z → ForwardSeparator pos neg (g p q) p q) :
          ∃ f' : X → Y → ℕ, Rectangular f' ∧ ∀ p q,
            f' p q ∈ insert a (insert b rest) ∧ ForwardSeparator pos neg (f' p q) p q := by
        refine ⟨splitLabel f z g, split_rectangular f rf g range axis absent, ?_⟩
        intro p q
        by_cases e : f p q = z
        · simp only [splitLabel, e, ite_true]
          exact ⟨(range p q).elim (fun h => h ▸ ha) (fun h => h ▸ hb), correct p q e⟩
        · simp only [splitLabel, e, ite_false]
          exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ((Finset.mem_insert.mp (hf p q).1).resolve_left e)), (hf p q).2⟩
      have hop := (Finset.mem_filter.mp hz).1
      simp only [Finset.mem_insert, Finset.mem_singleton] at hop
      rcases hop with h | h
      · apply liftChoice (fun _ q => if a.testBit (neg q) then b else a)
        · intro p q; split <;> simp
        · exact Or.inr (fun _ _ _ => rfl)
        · intro p q e
          have ok := (hf p q).2
          rw [e, h] at ok
          simp only [ForwardSeparator, Nat.testBit_land, Bool.and_eq_true] at ok
          unfold ForwardSeparator
          cases ha' : a.testBit (neg q) <;> simp_all
      · apply liftChoice (fun p _ => if a.testBit (pos p) then a else b)
        · intro p q; split <;> simp
        · exact Or.inl (fun _ _ _ => rfl)
        · intro p q e
          have ok := (hf p q).2
          rw [e, h] at ok
          simp only [ForwardSeparator, Nat.testBit_lor] at ok
          unfold ForwardSeparator
          cases ha' : a.testBit (pos p) <;> simp_all
    · have hzr : z ∉ rest := fun hm => hout (by simp [hm])
      have ht := live_card tail
      rw [Finset.card_insert_of_notMem hzr] at ht
      have h1 := Finset.card_insert_le a rest
      omega

def ForcedPair (s : Finset ℕ) (pos : X → ℕ) (neg : Y → ℕ) (w : ℕ) (p : X) (q : Y) : Prop :=
  ∀ v ∈ s, ForwardSeparator pos neg v p q → v = w

theorem tight_forced_hulls_eq (pos : X → ℕ) (neg : Y → ℕ)
    (hp : ∀ x, M60.testBit (pos x) = true) (hn : ∀ y, M60.testBit (neg y) = false)
    {k : ℕ} {s : Finset ℕ} (hl : live bopP uopP M60 k s) (hc : s.card = k + 1)
    (a b : ℕ) (p : X) (q : Y)
    (ax : ∃ q', ForcedPair s pos neg a p q') (ay : ∃ p', ForcedPair s pos neg a p' q)
    (bx : ∃ q', ForcedPair s pos neg b p q') (by' : ∃ p', ForcedPair s pos neg b p' q) : a = b := by
  obtain ⟨f, rf, hf⟩ := tight_rectangles pos neg hp hn hl hc
  have atCorner (w : ℕ) (rx : ∃ q', ForcedPair s pos neg w p q')
      (cy : ∃ p', ForcedPair s pos neg w p' q) : f p q = w := by
    obtain ⟨q', hq⟩ := rx
    obtain ⟨p', hp'⟩ := cy
    have one := hq _ (hf p q').1 (hf p q').2
    have two := hp' _ (hf p' q).1 (hf p' q).2
    exact (rf p q' p' q (one.trans two.symm)).trans one
  exact (atCorner a ax ay).symm.trans (atCorner b bx by')

end ForcedRectangles
def hullPos (p : Fin 10) : Nat := 15 * p.val
def hullNeg (q : Fin 15) : Nat := P + q.val

theorem onlyWire_forced (ws : List Nat) (w : Nat) (p : Fin 10) (q : Fin 15)
    (h : onlyWire ws w p.val q.val = true) : ForcedPair ws.toFinset hullPos hullNeg w p q := by
  intro v hv hs
  have hh := (List.all_eq_true.mp h) v (List.mem_toFinset.mp hv)
  obtain ⟨hp, hn⟩ := hs
  change v.testBit (15 * p.val) = true at hp
  change v.testBit (P + q.val) = false at hn
  simpa [hp, hn] using hh

theorem verifyCorner_reject {ws : List Nat} {k : Nat}
    (hc : ws.toFinset.card = k+1) (hl : live bopP uopP M60 k ws.toFinset)
    (a b p q ap aq bp bq : Nat) : verifyCorner ws a b p q ap aq bp bq = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  simp only [verifyCorner, Bool.and_eq_true, Bool.not_eq_true', Nat.blt_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hne,hp⟩,hq⟩,hap⟩,hbp⟩,haq⟩,hbq⟩,h1⟩,h2⟩,h3⟩,h4⟩ := h
  have eq := tight_forced_hulls_eq hullPos hullNeg
    (by decide +kernel)
    (by decide +kernel) hl hc a b ⟨p,hp⟩ ⟨q,hq⟩
    ⟨⟨aq,haq⟩, onlyWire_forced ws a ⟨p,hp⟩ ⟨aq,haq⟩ h1⟩
    ⟨⟨ap,hap⟩, onlyWire_forced ws a ⟨ap,hap⟩ ⟨q,hq⟩ h2⟩
    ⟨⟨bq,hbq⟩, onlyWire_forced ws b ⟨p,hp⟩ ⟨bq,hbq⟩ h3⟩
    ⟨⟨bp,hbp⟩, onlyWire_forced ws b ⟨bp,hbp⟩ ⟨q,hq⟩ h4⟩
  simp [eq] at hne

theorem hullReject_false {ws : List Nat} {k : Nat}
    (hc : ws.toFinset.card = k+1) (hl : live bopP uopP M60 k ws.toFinset) :
    hullReject ws = false := by
  have hp (a b : Nat × Nat × Nat × Nat) : hullPair ws a b = false := by
    simp [hullPair, verifyCorner_reject hc hl]
  have hs (xs : List (Nat × Nat × Nat × Nat)) : hullPairs ws xs = false := by
    induction xs with
    | nil => rfl
    | cons x xs ih => simp [hullPairs, hp, ih]
  exact hs _

abbrev BankLayer := Array (Nat × List Nat)

def bankAt (layer : BankLayer) (i : Nat) : List Nat := (layer.getD i (0, [])).2

def bankTag (ws : List Nat) : Nat :=
  ws.foldl (fun a w => let x := w % 1000003; (a+x*x+3*x) % 4294967291) 0

def bankIndex (layer : BankLayer) (tag : Nat) : Nat :=
  let search := Nat.rec (motive := fun _ => Nat → Nat → Nat)
    (fun lo _ => lo)
    (fun _ next lo hi =>
      let m := (lo+hi)/2
      if (layer.getD m (0, [])).1 < tag then next (m+1) hi else next lo m) 10
  search 0 layer.size

def listedBank (layer : BankLayer) (ws : List Nat) : Bool :=
  let i := bankIndex layer (bankTag ws)
  Nat.blt i layer.size && (ws == bankAt layer i)

def blockedBank (k : Nat) (prev : BankLayer) (ws : List Nat) : Bool :=
  (Nat.beq (len ws) (k+1) && hullReject ws) || listedBank prev ws

def checkBank (k : Nat) (prev layer : BankLayer) (i : Nat) : Bool :=
  !(stepF (k+1) (fun c => !(blockedBank (k+1) prev c)) (bankAt layer i))

def CorrectLayer (k : Nat) (layer : BankLayer) : Prop :=
  ∀ i, i < layer.size → (bankAt layer i).Nodup → ¬ live bopP uopP M60 k (bankAt layer i).toFinset

theorem emptyLayer (k : Nat) : CorrectLayer k #[] := by simp [CorrectLayer]

theorem listedBank_false {k : Nat} {layer : BankLayer} (hs : CorrectLayer k layer)
    (ws : List Nat) (hn : ws.Nodup) (hl : live bopP uopP M60 k ws.toFinset) :
    listedBank layer ws = false := by
  unfold listedBank
  let i := bankIndex layer (bankTag ws)
  change (Nat.blt i layer.size && (ws == bankAt layer i)) = false
  by_cases hi : i < layer.size
  · have ne : ws ≠ bankAt layer i := fun eq => hs i hi (eq ▸ hn) (eq ▸ hl)
    simp [ne]
  · simp [hi]

theorem blockedBank_false {k : Nat} {layer : BankLayer} (hs : CorrectLayer k layer)
    (ws : List Nat) (hn : ws.Nodup) (hl : live bopP uopP M60 k ws.toFinset) :
    blockedBank k layer ws = false := by
  unfold blockedBank
  rw [listedBank_false hs ws hn hl, Bool.or_false]
  by_cases he : ws.toFinset.card = k+1
  · simp [hullReject_false he hl]
  · have hh : len ws ≠ k+1 := by simpa only [len_eq, List.toFinset_card_of_nodup hn] using he
    simp [hh]

theorem checkedLayer {k : Nat} {prev layer : BankLayer} (hprev : CorrectLayer (k+1) prev)
    (ok : (List.range layer.size).all (checkBank k prev layer) = true) : CorrectLayer (k+2) layer := by
  intro i hi hn hl
  have h := List.all_eq_true.mp ok i (List.mem_range.mpr hi)
  unfold checkBank at h
  rw [stepF_eq] at h
  by_cases hg : bankAt layer i = [M60]
  · simp [hg] at h
  · obtain ⟨c,hc,hcn,hcl⟩ := step_kidsL hn hl hg
    have anyTrue : ((kidsL (k+1) (bankAt layer i)).any (fun c => !(blockedBank (k+1) prev c))) = true :=
      List.any_eq_true.mpr ⟨c,hc,by simp [blockedBank_false hprev c hcn hcl]⟩
    simp [anyTrue] at h

def hullWire0 : Nat := Nat.lor (Nat.shiftLeft (0xfffe0000000000) 64) 0x0
def hullWire1 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x3fff80) 64) 0xfffe0000000000) 64) 0x0
def hullWire2 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0xe001c003) 64) 0x8007000e001c0038) 64) 0x7000e001c00000) 64) 0x0) 64) 0x3fffffff
def hullWire3 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x240048009) 64) 0x12002400480090) 64) 0x120024004bfff80) 64) 0xfffe0000000000) 64) 0x0
def hullWire4 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x7000e001c) 64) 0x38007000e001c0) 64) 0x38007000e000000) 64) 0x0) 64) 0xfffffffc0000000
def hullWire5 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x800100020) 64) 0x40008001000200) 64) 0x400080010000000) 64) 0x0) 64) 0x0
def hullWire6 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x8e011c023) 64) 0x8047008e011c0238) 64) 0x47008e011c00000) 64) 0x0) 64) 0x3fffffff
def hullWire7 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0xa40148029) 64) 0x5200a401480290) 64) 0x5200a4014bfff80) 64) 0xfffe0000000000) 64) 0x0
def hullWire8 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0xae015c02b) 64) 0x805700ae015c02b8) 64) 0x5700ae015ffff80) 64) 0xfffe0000000000) 64) 0x3fffffff
def hullWire9 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0xf001e003c) 64) 0x7800f001e003c0) 64) 0x7800f001e000000) 64) 0x0) 64) 0xfffffffc0000000
def hullWire10 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0xf401e803d) 64) 0x7a00f401e803d0) 64) 0x7a00f401ebfff80) 64) 0xfffe0000000000) 64) 0xfffffffc0000000
def hullWire11 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x1800300060) 64) 0xc0018003000600) 64) 0xc00180030000000) 64) 0x1ffffffffff) 64) 0xf000000000000000
def hullWire12 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x18e031c063) 64) 0x80c7018e031c0638) 64) 0xc7018e031c00000) 64) 0x1ffffffffff) 64) 0xf00000003fffffff
def hullWire13 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x1a40348069) 64) 0xd201a403480690) 64) 0xd201a4034bfff80) 64) 0xffffffffffffff) 64) 0xf000000000000000
def hullWire14 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x1ae035c06b) 64) 0x80d701ae035c06b8) 64) 0xd701ae035ffff80) 64) 0xffffffffffffff) 64) 0xf00000003fffffff
def hullWire15 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x1f003e007c) 64) 0xf801f003e007c0) 64) 0xf801f003e000000) 64) 0x1ffffffffff) 64) 0xffffffffc0000000
def hullWire16 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x1f403e807d) 64) 0xfa01f403e807d0) 64) 0xfa01f403ebfff80) 64) 0xffffffffffffff) 64) 0xffffffffc0000000
def hullWire17 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x2000400080) 64) 0x100020004000800) 64) 0x100020004000007f) 64) 0xff000000000007ff) 64) 0xf0001fffc0007fff
def hullWire18 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x2000400080) 64) 0x100020004000800) 64) 0x100020004000007f) 64) 0xfffffe00000007ff) 64) 0xf0001fffc0007fff
def hullWire19 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x20e041c083) 64) 0x8107020e041c0838) 64) 0x107020e041c0007f) 64) 0xff000000000007ff) 64) 0xf0001fffffffffff
def hullWire20 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x27004e009c) 64) 0x138027004e009c0) 64) 0x138027004e00007f) 64) 0xff000000000007ff) 64) 0xffffffffc0007fff
def hullWire21 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x38007000e0) 64) 0x1c0038007000e00) 64) 0x1c0038007000007f) 64) 0xff0001ffffffffff) 64) 0xf0001fffc0007fff
def hullWire22 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x3a407480e9) 64) 0x1d203a407480e90) 64) 0x1d203a4074bfffff) 64) 0xffffffffffffffff) 64) 0xf0001fffc0007fff
def hullWire23 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x17fc2ff85ff) 64) 0xbfe17fc2ff85ff0) 64) 0xbfe17fc2ff800000) 64) 0xfffe0003ffffff) 64) 0xf0001fffffffffff
def hullWire24 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x1bee37dc6fb) 64) 0x8df71bee37dc6fb8) 64) 0xdf71bee37dc00000) 64) 0xfffffffc0007ff) 64) 0xffffffffc0007fff
def hullWire25 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x1e003c00780) 64) 0xf001e003c007800) 64) 0xf001e003c0000000) 64) 0xfffe0000000000) 64) 0x0
def hullWire26 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x1e003c00780) 64) 0xf001e003c007800) 64) 0xf001e003c000007f) 64) 0xfffffe00000007ff) 64) 0xf0001fffc0007fff
def hullWire27 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x1ea43d487a9) 64) 0xf521ea43d487a90) 64) 0xf521ea43d4bfff80) 64) 0xfffe0000000000) 64) 0x0
def hullWire28 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x1fa43f487e9) 64) 0xfd21fa43f487e90) 64) 0xfd21fa43f4bfffff) 64) 0xffffffffffffffff) 64) 0xf0001fffc0007fff
def hullWire29 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x1ffe3ffc7ff) 64) 0x8fff1ffe3ffc7ff8) 64) 0xfff1ffe3ffc00000) 64) 0xffffffffffffff) 64) 0xffffffffffffffff
def hullWire30 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x24104820904) 64) 0x1208241048209041) 64) 0x2082410482000000) 64) 0x3fff800) 64) 0x3fff8000
def hullWire31 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x24104820904) 64) 0x1208241048209041) 64) 0x2082410482000000) 64) 0xfffe0003fff800) 64) 0x3fff8000
def hullWire32 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x241e483c907) 64) 0x920f241e483c9079) 64) 0x20f241e483c00000) 64) 0x3fff800) 64) 0x3fffffff
def hullWire33 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x247048e091c) 64) 0x1238247048e091c1) 64) 0x238247048e000000) 64) 0x3fff800) 64) 0xfffffffffff8000
def hullWire34 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x25904b20964) 64) 0x12c825904b209641) 64) 0x2c825904b2000000) 64) 0x1ffffffffff) 64) 0xf00000003fff8000
def hullWire35 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x26104c20984) 64) 0x130826104c209841) 64) 0x30826104c200007f) 64) 0xff00000003ffffff) 64) 0xf0001fffffffffff
def hullWire36 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x3e107c20f84) 64) 0x1f083e107c20f841) 64) 0xf083e107c2000000) 64) 0xfffe0003fff800) 64) 0x3fff8000
def hullWire37 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x3e107c20f84) 64) 0x1f083e107c20f841) 64) 0xf083e107c200007f) 64) 0xfffffe0003ffffff) 64) 0xf0001fffffffffff
def hullWire38 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x48029005200) 64) 0xa40148029005200a) 64) 0x4014802900400000) 64) 0x1fffc000000) 64) 0xfffe00000000000
def hullWire39 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x48029005200) 64) 0xa40148029005200a) 64) 0x4014802900400000) 64) 0xfffffffc000000) 64) 0xfffe00000000000
def hullWire40 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x480e901d203) 64) 0xa407480e901d203a) 64) 0x407480e901c00000) 64) 0x1fffc000000) 64) 0xfffe0003fffffff
def hullWire41 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x487290e521c) 64) 0xa439487290e521ca) 64) 0x439487290e400000) 64) 0x1fffc000000) 64) 0xfffffffc0000000
def hullWire42 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x49829305260) 64) 0xa4c149829305260a) 64) 0x4c14982930400000) 64) 0x1ffffffffff) 64) 0xffffe00000000000
def hullWire43 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x4a029405280) 64) 0xa5014a029405280a) 64) 0x5014a0294040007f) 64) 0xff0001fffc0007ff) 64) 0xffffffffc0007fff
def hullWire44 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x5e02bc05780) 64) 0xaf015e02bc05780a) 64) 0xf015e02bc0400000) 64) 0xfffffffc000000) 64) 0xfffe00000000000
def hullWire45 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x5e02bc05780) 64) 0xaf015e02bc05780a) 64) 0xf015e02bc040007f) 64) 0xfffffffffc0007ff) 64) 0xffffffffc0007fff
def hullWire46 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0xa1fd43fa87f) 64) 0x50fea1fd43fa87f5) 64) 0xfea1fd43fbfffff) 64) 0xff00000003ffffff) 64) 0xf0001fffffffffff
def hullWire47 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0xb7f16fe2dfc) 64) 0x5bf8b7f16fe2dfc5) 64) 0xbf8b7f16fe3fffff) 64) 0xfffffe0003ffffff) 64) 0xf0001fffc0000000
def hullWire48 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0xb7fd6ffadff) 64) 0x5bfeb7fd6ffadff5) 64) 0xbfeb7fd6ffbfffff) 64) 0xfffffe0003ffffff) 64) 0xf0001fffffffffff
def hullWire49 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0xc1ef83df07b) 64) 0xe0f7c1ef83df07be) 64) 0xf7c1ef83dffffff) 64) 0xff0001fffc0007ff) 64) 0xffffffffc0007fff
def hullWire50 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0xdb8fb71f6e3) 64) 0xedc7db8fb71f6e3e) 64) 0xdc7db8fb71ffffff) 64) 0xfffffffffc0007ff) 64) 0xf000000000007fff
def hullWire51 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0xdbefb7df6fb) 64) 0xedf7dbefb7df6fbe) 64) 0xdf7dbefb7dffffff) 64) 0xfffffffffc0007ff) 64) 0xffffffffc0007fff
def hullWire52 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0xe001c003800) 64) 0x7000e001c0038007) 64) 0xe001c003fffff) 64) 0xff00000000000000) 64) 0x0
def hullWire53 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0xe001c003800) 64) 0x7000e001c0038007) 64) 0xe001c003fffff) 64) 0xfffffe0000000000) 64) 0x0
def hullWire54 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0xe0a5c14b829) 64) 0x7052e0a5c14b8297) 64) 0x52e0a5c14bfffff) 64) 0xfffffe0000000000) 64) 0x0
def hullWire55 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0xe1ffc3ff87f) 64) 0xf0ffe1ffc3ff87ff) 64) 0xffe1ffc3fffff80) 64) 0x1fffffff800) 64) 0xfffe0003fff8000
def hullWire56 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0xe1ffc3ff87f) 64) 0xf0ffe1ffc3ff87ff) 64) 0xffe1ffc3fffffff) 64) 0xff0001ffffffffff) 64) 0xffffffffffffffff
def hullWire57 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0xe201c403880) 64) 0x7100e201c4038807) 64) 0x100e201c403fffff) 64) 0xff000000000007ff) 64) 0xf0001fffc0007fff
def hullWire58 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0xe411c823904) 64) 0x7208e411c8239047) 64) 0x208e411c823fffff) 64) 0xff00000003fff800) 64) 0x3fff8000
def hullWire59 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0xe411c823904) 64) 0x7208e411c8239047) 64) 0x208e411c823fffff) 64) 0xfffffe0003fff800) 64) 0x3fff8000
def hullWire60 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0xe803d007a00) 64) 0xf401e803d007a00f) 64) 0x401e803d007fffff) 64) 0xff0001fffc000000) 64) 0xfffe00000000000
def hullWire61 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0xe803d007a00) 64) 0xf401e803d007a00f) 64) 0x401e803d007fffff) 64) 0xfffffffffc000000) 64) 0xfffe00000000000
def hullWire62 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0xfdfffbfff7f) 64) 0xfefffdfffbfff7ff) 64) 0xefffdfffbfffff80) 64) 0xfffffffffff800) 64) 0xfffe0003fff8000
def hullWire63 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0xfe01fc03f80) 64) 0x7f00fe01fc03f807) 64) 0xf00fe01fc03fffff) 64) 0xfffffe0000000000) 64) 0x0
def hullWire64 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0xfe03fc07f80) 64) 0xff01fe03fc07f80f) 64) 0xf01fe03fc07fffff) 64) 0xfffffffffc000000) 64) 0xfffe00000000000
def hullWire65 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0xfe11fc23f84) 64) 0x7f08fe11fc23f847) 64) 0xf08fe11fc23fffff) 64) 0xfffffe0003fff800) 64) 0x3fff8000
def hullWire66 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0xfe5bfcb7f96) 64) 0xff2dfe5bfcb7f96f) 64) 0xf2dfe5bfcb40007f) 64) 0xff00000000000000) 64) 0xfffffffffffffff
def hullWire67 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0xfe7ffcfff9f) 64) 0xff3ffe7ffcfff9ff) 64) 0xf3ffe7ffcfffffff) 64) 0xfffffe0000000000) 64) 0xfffffffffffffff
def hullWire68 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0xff0bfe17fc2) 64) 0xff85ff0bfe17fc2f) 64) 0xf85ff0bfe140007f) 64) 0xff0001ffffffffff) 64) 0xf00000003fffffff
def hullWire69 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0xff51fea3fd4) 64) 0x7fa8ff51fea3fd47) 64) 0xfa8ff51fea00007f) 64) 0xff0001ffffffffff) 64) 0xffffffffc0000000
def hullWire70 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0xff5bfeb7fd6) 64) 0xffadff5bfeb7fd6f) 64) 0xfadff5bfeb40007f) 64) 0xff0001ffffffffff) 64) 0xffffffffffffffff
def hullWire71 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0xff8fff1ffe3) 64) 0xffc7ff8fff1ffe3f) 64) 0xfc7ff8fff1ffffff) 64) 0xffffffffffffffff) 64) 0xf00000003fffffff
def hullWire72 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0xffdbffb7ff6) 64) 0xffedffdbffb7ff6f) 64) 0xfedffdbffb40007f) 64) 0xff0001ffffffffff) 64) 0xffffffffffffffff
def hullWire73 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0xfff1ffe3ffc) 64) 0x7ff8fff1ffe3ffc7) 64) 0xff8fff1ffe3fffff) 64) 0xffffffffffffffff) 64) 0xffffffffc0000000

def bankLayer4 : BankLayer := #[]

def bankLayer5 : BankLayer := #[
  (780712206, [hullWire14, hullWire16, hullWire26, hullWire37, hullWire38, hullWire52]),
  (791745625, [hullWire14, hullWire16, hullWire17, hullWire35, hullWire44, hullWire52]),
  (1860208201, [hullWire14, hullWire16, hullWire26, hullWire30, hullWire45, hullWire52]),
  (2613693519, [hullWire14, hullWire16, hullWire17, hullWire37, hullWire38, hullWire52]),
  (2851423272, [hullWire14, hullWire16, hullWire17, hullWire44, hullWire58]),
  (3566513216, [hullWire14, hullWire16, hullWire17, hullWire36, hullWire43, hullWire52]),
  (3693189514, [hullWire14, hullWire16, hullWire17, hullWire30, hullWire45, hullWire52]),
  (3986299590, [hullWire14, hullWire16, hullWire17, hullWire36, hullWire60])]

def bankLayer6 : BankLayer := #[
  (14045750, [hullWire2, hullWire4, hullWire16, hullWire17, hullWire36, hullWire60]),
  (38863822, [hullWire4, hullWire8, hullWire11, hullWire26, hullWire58, hullWire60]),
  (46809957, [hullWire4, hullWire8, hullWire11, hullWire37, hullWire43, hullWire52]),
  (47401798, [hullWire2, hullWire4, hullWire13, hullWire17, hullWire45, hullWire58]),
  (99249764, [hullWire2, hullWire10, hullWire11, hullWire26, hullWire35, hullWire60]),
  (115075669, [hullWire2, hullWire16, hullWire17, hullWire22, hullWire30, hullWire44, hullWire52]),
  (146121610, [hullWire2, hullWire10, hullWire11, hullWire18, hullWire30, hullWire60]),
  (186255738, [hullWire14, hullWire16, hullWire17, hullWire30, hullWire44, hullWire52]),
  (215732181, [hullWire4, hullWire8, hullWire11, hullWire37, hullWire45, hullWire52]),
  (219662590, [hullWire4, hullWire8, hullWire11, hullWire18, hullWire38, hullWire58]),
  (246873867, [hullWire2, hullWire4, hullWire17, hullWire44, hullWire58, hullWire66]),
  (267691454, [hullWire2, hullWire13, hullWire16, hullWire26, hullWire30, hullWire45, hullWire52]),
  (290160709, [hullWire2, hullWire4, hullWire13, hullWire26, hullWire58, hullWire60]),
  (298106844, [hullWire2, hullWire4, hullWire13, hullWire37, hullWire43, hullWire52]),
  (390653153, [hullWire2, hullWire4, hullWire14, hullWire17, hullWire36, hullWire60]),
  (467029068, [hullWire2, hullWire4, hullWire13, hullWire37, hullWire45, hullWire52]),
  (470959477, [hullWire2, hullWire4, hullWire13, hullWire18, hullWire38, hullWire58]),
  (558714222, [hullWire4, hullWire12, hullWire13, hullWire17, hullWire36, hullWire60]),
  (587829654, [hullWire2, hullWire4, hullWire13, hullWire17, hullWire23, hullWire36]),
  (698713217, [hullWire2, hullWire4, hullWire13, hullWire44, hullWire58, hullWire62]),
  (700574279, [hullWire2, hullWire4, hullWire13, hullWire26, hullWire35, hullWire60]),
  (742982862, [hullWire12, hullWire16, hullWire17, hullWire25, hullWire30, hullWire60]),
  (747446125, [hullWire2, hullWire4, hullWire13, hullWire18, hullWire30, hullWire60]),
  (774064992, [hullWire14, hullWire16, hullWire17, hullWire25, hullWire35, hullWire38, hullWire52]),
  (799869258, [hullWire4, hullWire13, hullWire14, hullWire26, hullWire30, hullWire45, hullWire52]),
  (948149153, [hullWire8, hullWire10, hullWire11, hullWire17, hullWire44, hullWire58]),
  (1021176772, [hullWire2, hullWire13, hullWire16, hullWire17, hullWire37, hullWire38, hullWire52]),
  (1044645408, [hullWire14, hullWire16, hullWire17, hullWire36, hullWire38, hullWire52]),
  (1083544567, [hullWire4, hullWire13, hullWire17, hullWire44, hullWire58, hullWire73]),
  (1097139035, [hullWire12, hullWire16, hullWire26, hullWire30, hullWire38, hullWire52]),
  (1199446040, [hullWire2, hullWire10, hullWire13, hullWire17, hullWire44, hullWire58]),
  (1258906525, [hullWire2, hullWire13, hullWire16, hullWire17, hullWire44, hullWire58]),
  (1309763353, [hullWire2, hullWire4, hullWire13, hullWire36, hullWire37, hullWire60]),
  (1320851317, [hullWire2, hullWire4, hullWire13, hullWire44, hullWire45, hullWire58]),
  (1381750185, [hullWire2, hullWire4, hullWire17, hullWire36, hullWire60, hullWire66]),
  (1428801097, [hullWire2, hullWire4, hullWire13, hullWire17, hullWire49, hullWire60]),
  (1505643143, [hullWire4, hullWire14, hullWire17, hullWire22, hullWire36, hullWire38, hullWire52]),
  (1517653054, [hullWire14, hullWire15, hullWire17, hullWire36, hullWire38, hullWire52]),
  (1549473668, [hullWire4, hullWire8, hullWire13, hullWire17, hullWire44, hullWire58]),
  (1553354576, [hullWire4, hullWire13, hullWire14, hullWire17, hullWire37, hullWire38, hullWire52]),
  (1555658780, [hullWire2, hullWire13, hullWire17, hullWire44, hullWire58, hullWire71]),
  (1642342651, [hullWire4, hullWire8, hullWire11, hullWire17, hullWire38, hullWire59]),
  (1731914171, [hullWire2, hullWire13, hullWire15, hullWire17, hullWire44, hullWire58]),
  (1791084329, [hullWire4, hullWire13, hullWire14, hullWire17, hullWire44, hullWire58]),
  (1833589535, [hullWire2, hullWire4, hullWire13, hullWire36, hullWire60, hullWire62]),
  (1878319899, [hullWire7, hullWire11, hullWire18, hullWire33, hullWire40, hullWire52]),
  (1893639538, [hullWire2, hullWire4, hullWire13, hullWire17, hullWire38, hullWire59]),
  (1957957478, [hullWire1, hullWire11, hullWire17, hullWire33, hullWire40, hullWire52]),
  (1973996469, [hullWire2, hullWire13, hullWire16, hullWire17, hullWire36, hullWire43, hullWire52]),
  (1990884693, [hullWire14, hullWire16, hullWire17, hullWire26, hullWire30, hullWire38, hullWire52]),
  (2011803019, [hullWire4, hullWire8, hullWire11, hullWire17, hullWire60, hullWire65]),
  (2083025471, [hullWire8, hullWire10, hullWire11, hullWire17, hullWire36, hullWire60]),
  (2089168665, [hullWire4, hullWire8, hullWire11, hullWire26, hullWire43, hullWire58]),
  (2100672767, [hullWire2, hullWire13, hullWire16, hullWire17, hullWire30, hullWire45, hullWire52]),
  (2113976604, [hullWire12, hullWire16, hullWire17, hullWire30, hullWire44, hullWire52]),
  (2165912290, [hullWire2, hullWire10, hullWire11, hullWire17, hullWire58, hullWire64]),
  (2218420885, [hullWire4, hullWire13, hullWire17, hullWire36, hullWire60, hullWire73]),
  (2224715548, [hullWire2, hullWire10, hullWire11, hullWire17, hullWire30, hullWire61]),
  (2263099906, [hullWire2, hullWire4, hullWire13, hullWire17, hullWire60, hullWire65]),
  (2334322358, [hullWire2, hullWire10, hullWire13, hullWire17, hullWire36, hullWire60]),
  (2340465552, [hullWire2, hullWire4, hullWire13, hullWire26, hullWire43, hullWire58]),
  (2393782843, [hullWire2, hullWire13, hullWire16, hullWire17, hullWire36, hullWire60]),
  (2506174273, [hullWire4, hullWire13, hullWire14, hullWire17, hullWire36, hullWire43, hullWire52]),
  (2631521134, [hullWire7, hullWire11, hullWire17, hullWire33, hullWire40, hullWire53]),
  (2632850571, [hullWire4, hullWire13, hullWire14, hullWire17, hullWire30, hullWire45, hullWire52]),
  (2684349986, [hullWire4, hullWire8, hullWire13, hullWire17, hullWire36, hullWire60]),
  (2690442913, [hullWire14, hullWire16, hullWire17, hullWire25, hullWire30, hullWire43, hullWire52]),
  (2690535098, [hullWire2, hullWire13, hullWire17, hullWire36, hullWire60, hullWire71]),
  (2720529359, [hullWire7, hullWire12, hullWire15, hullWire17, hullWire44, hullWire58]),
  (2767236805, [hullWire2, hullWire4, hullWire13, hullWire17, hullWire58, hullWire64]),
  (2826040063, [hullWire2, hullWire4, hullWire13, hullWire17, hullWire30, hullWire61]),
  (2828033803, [hullWire2, hullWire4, hullWire13, hullWire17, hullWire31, hullWire60]),
  (2833742639, [hullWire14, hullWire16, hullWire17, hullWire25, hullWire38, hullWire58]),
  (2866790489, [hullWire2, hullWire13, hullWire15, hullWire17, hullWire36, hullWire60]),
  (2925960647, [hullWire4, hullWire13, hullWire14, hullWire17, hullWire36, hullWire60]),
  (2962925793, [hullWire2, hullWire4, hullWire13, hullWire17, hullWire39, hullWire58]),
  (3110229287, [hullWire14, hullWire16, hullWire17, hullWire25, hullWire30, hullWire60]),
  (3154867694, [hullWire2, hullWire10, hullWire11, hullWire35, hullWire45, hullWire52]),
  (3174136723, [hullWire2, hullWire4, hullWire16, hullWire17, hullWire44, hullWire58]),
  (3306750285, [hullWire14, hullWire15, hullWire17, hullWire25, hullWire38, hullWire58]),
  (3393205391, [hullWire2, hullWire16, hullWire22, hullWire26, hullWire30, hullWire38, hullWire52]),
  (3464385460, [hullWire14, hullWire16, hullWire26, hullWire30, hullWire38, hullWire52]),
  (3483162750, [hullWire2, hullWire13, hullWire16, hullWire26, hullWire37, hullWire38, hullWire52]),
  (3494196169, [hullWire2, hullWire13, hullWire16, hullWire17, hullWire35, hullWire44, hullWire52]),
  (3539359742, [hullWire2, hullWire4, hullWire13, hullWire17, hullWire37, hullWire60]),
  (3550744126, [hullWire2, hullWire4, hullWire14, hullWire17, hullWire44, hullWire58]),
  (3579415294, [hullWire2, hullWire4, hullWire13, hullWire17, hullWire24, hullWire44]),
  (3594224318, [hullWire1, hullWire11, hullWire17, hullWire25, hullWire33, hullWire40]),
  (3718805195, [hullWire4, hullWire12, hullWire13, hullWire17, hullWire44, hullWire58]),
  (3756192209, [hullWire2, hullWire4, hullWire13, hullWire35, hullWire45, hullWire52]),
  (3855405677, [hullWire7, hullWire12, hullWire15, hullWire17, hullWire36, hullWire60]),
  (3925383195, [hullWire4, hullWire14, hullWire22, hullWire26, hullWire30, hullWire38, hullWire52]),
  (3937393106, [hullWire14, hullWire15, hullWire26, hullWire30, hullWire38, hullWire52]),
  (3983803485, [hullWire2, hullWire10, hullWire11, hullWire26, hullWire58, hullWire60]),
  (4015340554, [hullWire4, hullWire13, hullWire14, hullWire26, hullWire37, hullWire38, hullWire52]),
  (4026373973, [hullWire4, hullWire13, hullWire14, hullWire17, hullWire35, hullWire44, hullWire52]),
  (4157581834, [hullWire2, hullWire4, hullWire13, hullWire17, hullWire46, hullWire58]),
  (4160671844, [hullWire2, hullWire10, hullWire11, hullWire37, hullWire45, hullWire52])]

def bankLayer7 : BankLayer := #[
  (1610936, [hullWire2, hullWire4, hullWire13, hullWire17, hullWire25, hullWire44, hullWire58]),
  (30929242, [hullWire2, hullWire10, hullWire11, hullWire26, hullWire30, hullWire44, hullWire52]),
  (32609942, [hullWire4, hullWire8, hullWire11, hullWire26, hullWire29, hullWire30, hullWire38]),
  (36800092, [hullWire4, hullWire12, hullWire13, hullWire26, hullWire30, hullWire38, hullWire52]),
  (42402075, [hullWire2, hullWire4, hullWire7, hullWire11, hullWire17, hullWire37, hullWire60]),
  (47277737, [hullWire8, hullWire11, hullWire17, hullWire33, hullWire36, hullWire38, hullWire52]),
  (48534800, [hullWire4, hullWire8, hullWire15, hullWire17, hullWire25, hullWire38, hullWire58]),
  (55361825, [hullWire7, hullWire12, hullWire15, hullWire17, hullWire30, hullWire44, hullWire52]),
  (77295768, [hullWire2, hullWire7, hullWire11, hullWire17, hullWire33, hullWire38, hullWire53]),
  (82457627, [hullWire2, hullWire4, hullWire7, hullWire11, hullWire17, hullWire24, hullWire44]),
  (97395036, [hullWire2, hullWire16, hullWire17, hullWire22, hullWire25, hullWire30, hullWire38, hullWire52]),
  (100210780, [hullWire2, hullWire4, hullWire13, hullWire17, hullWire44, hullWire51, hullWire52]),
  (100291965, [hullWire2, hullWire4, hullWire13, hullWire30, hullWire38, hullWire52, hullWire55]),
  (102069271, [hullWire2, hullWire4, hullWire13, hullWire17, hullWire30, hullWire52, hullWire64]),
  (109852373, [hullWire2, hullWire10, hullWire11, hullWire26, hullWire30, hullWire38, hullWire60]),
  (116925066, [hullWire4, hullWire8, hullWire11, hullWire26, hullWire30, hullWire38, hullWire58]),
  (149935849, [hullWire4, hullWire8, hullWire26, hullWire30, hullWire38, hullWire52, hullWire67]),
  (156176240, [hullWire2, hullWire10, hullWire11, hullWire17, hullWire38, hullWire58, hullWire63]),
  (168575105, [hullWire14, hullWire16, hullWire17, hullWire25, hullWire30, hullWire38, hullWire52]),
  (197558127, [hullWire2, hullWire10, hullWire11, hullWire30, hullWire35, hullWire44, hullWire52]),
  (221847528, [hullWire4, hullWire7, hullWire11, hullWire12, hullWire17, hullWire44, hullWire58]),
  (229193234, [hullWire2, hullWire4, hullWire17, hullWire25, hullWire38, hullWire58, hullWire66]),
  (250626808, [hullWire2, hullWire4, hullWire11, hullWire17, hullWire36, hullWire60, hullWire70]),
  (259234542, [hullWire2, hullWire4, hullWire7, hullWire11, hullWire35, hullWire45, hullWire52]),
  (283906829, [hullWire2, hullWire4, hullWire13, hullWire26, hullWire29, hullWire30, hullWire38]),
  (297758259, [hullWire2, hullWire4, hullWire13, hullWire17, hullWire30, hullWire39, hullWire52]),
  (298574624, [hullWire2, hullWire13, hullWire17, hullWire33, hullWire36, hullWire38, hullWire52]),
  (304459680, [hullWire0, hullWire2, hullWire10, hullWire11, hullWire17, hullWire30, hullWire60]),
  (346408673, [hullWire4, hullWire8, hullWire11, hullWire17, hullWire37, hullWire38, hullWire52]),
  (356194717, [hullWire2, hullWire10, hullWire11, hullWire25, hullWire30, hullWire60, hullWire62]),
  (368108658, [hullWire2, hullWire4, hullWire11, hullWire13, hullWire17, hullWire36, hullWire60]),
  (368221953, [hullWire2, hullWire4, hullWire13, hullWire26, hullWire30, hullWire38, hullWire58]),
  (378000660, [hullWire0, hullWire4, hullWire8, hullWire11, hullWire17, hullWire38, hullWire58]),
  (380956870, [hullWire4, hullWire8, hullWire11, hullWire26, hullWire30, hullWire44, hullWire52]),
  (392133789, [hullWire7, hullWire11, hullWire25, hullWire26, hullWire33, hullWire40, hullWire52]),
  (398367946, [hullWire2, hullWire13, hullWire16, hullWire17, hullWire26, hullWire30, hullWire38, hullWire52]),
  (429735697, [hullWire4, hullWire8, hullWire11, hullWire25, hullWire38, hullWire58, hullWire62]),
  (432662888, [hullWire2, hullWire10, hullWire11, hullWire17, hullWire30, hullWire60, hullWire63]),
  (441850430, [hullWire4, hullWire11, hullWire17, hullWire36, hullWire38, hullWire52, hullWire69]),
  (452313146, [hullWire10, hullWire11, hullWire12, hullWire17, hullWire30, hullWire44, hullWire52]),
  (459880001, [hullWire4, hullWire8, hullWire11, hullWire26, hullWire30, hullWire38, hullWire60]),
  (505679882, [hullWire2, hullWire4, hullWire17, hullWire25, hullWire30, hullWire60, hullWire66]),
  (506203868, [hullWire4, hullWire8, hullWire11, hullWire17, hullWire38, hullWire58, hullWire63]),
  (508969189, [hullWire2, hullWire4, hullWire16, hullWire17, hullWire30, hullWire44, hullWire52]),
  (535162739, [hullWire2, hullWire10, hullWire11, hullWire17, hullWire25, hullWire36, hullWire60]),
  (552377298, [hullWire2, hullWire11, hullWire16, hullWire17, hullWire25, hullWire30, hullWire60]),
  (579150755, [hullWire4, hullWire8, hullWire11, hullWire26, hullWire30, hullWire40, hullWire52]),
  (582777378, [hullWire4, hullWire8, hullWire14, hullWire26, hullWire30, hullWire38, hullWire52]),
  (586280172, [hullWire2, hullWire4, hullWire7, hullWire17, hullWire44, hullWire58, hullWire67]),
  (597705560, [hullWire2, hullWire4, hullWire13, hullWire17, hullWire37, hullWire38, hullWire52]),
  (629297547, [hullWire0, hullWire2, hullWire4, hullWire13, hullWire17, hullWire38, hullWire58]),
  (629572840, [hullWire4, hullWire14, hullWire17, hullWire22, hullWire25, hullWire30, hullWire38, hullWire52]),
  (632253757, [hullWire2, hullWire4, hullWire13, hullWire26, hullWire30, hullWire44, hullWire52]),
  (641582751, [hullWire14, hullWire15, hullWire17, hullWire25, hullWire30, hullWire38, hullWire52]),
  (660624167, [hullWire2, hullWire4, hullWire7, hullWire11, hullWire17, hullWire46, hullWire58]),
  (679177621, [hullWire4, hullWire8, hullWire15, hullWire26, hullWire30, hullWire38, hullWire52]),
  (681032584, [hullWire2, hullWire4, hullWire13, hullWire25, hullWire38, hullWire58, hullWire62]),
  (687993130, [hullWire2, hullWire10, hullWire11, hullWire17, hullWire25, hullWire58, hullWire60]),
  (699419883, [hullWire2, hullWire10, hullWire11, hullWire17, hullWire29, hullWire30, hullWire44]),
  (706415677, [hullWire4, hullWire8, hullWire11, hullWire17, hullWire25, hullWire38, hullWire65]),
  (711176888, [hullWire2, hullWire4, hullWire13, hullWire26, hullWire30, hullWire38, hullWire60]),
  (739261126, [hullWire10, hullWire11, hullWire17, hullWire30, hullWire40, hullWire44, hullWire52]),
  (741026067, [hullWire10, hullWire11, hullWire17, hullWire25, hullWire30, hullWire60, hullWire73]),
  (757500755, [hullWire2, hullWire4, hullWire13, hullWire17, hullWire38, hullWire58, hullWire63]),
  (782690516, [hullWire4, hullWire8, hullWire11, hullWire17, hullWire30, hullWire60, hullWire63]),
  (783735007, [hullWire2, hullWire10, hullWire11, hullWire17, hullWire30, hullWire44, hullWire58]),
  (798882642, [hullWire2, hullWire4, hullWire13, hullWire30, hullWire35, hullWire44, hullWire52]),
  (808068454, [hullWire4, hullWire11, hullWire14, hullWire17, hullWire25, hullWire38, hullWire58]),
  (816745790, [hullWire2, hullWire10, hullWire17, hullWire30, hullWire44, hullWire52, hullWire67]),
  (835435313, [hullWire2, hullWire4, hullWire13, hullWire17, hullWire44, hullWire58]),
  (845411422, [hullWire2, hullWire4, hullWire7, hullWire11, hullWire17, hullWire45, hullWire58]),
  (859836055, [hullWire2, hullWire4, hullWire26, hullWire30, hullWire38, hullWire52, hullWire66]),
  (872979916, [hullWire2, hullWire10, hullWire16, hullWire17, hullWire30, hullWire44, hullWire52]),
  (880292099, [hullWire7, hullWire11, hullWire17, hullWire25, hullWire40, hullWire50, hullWire52]),
  (882951573, [hullWire4, hullWire8, hullWire11, hullWire25, hullWire38, hullWire43, hullWire58]),
  (885576592, [hullWire2, hullWire4, hullWire14, hullWire17, hullWire30, hullWire44, hullWire52]),
  (889318912, [hullWire2, hullWire10, hullWire11, hullWire26, hullWire36, hullWire38, hullWire52]),
  (891089785, [hullWire2, hullWire10, hullWire11, hullWire17, hullWire30, hullWire46, hullWire52]),
  (905784195, [hullWire0, hullWire2, hullWire4, hullWire13, hullWire17, hullWire30, hullWire60]),
  (906533471, [hullWire2, hullWire11, hullWire16, hullWire26, hullWire30, hullWire38, hullWire52]),
  (913751495, [hullWire7, hullWire12, hullWire15, hullWire17, hullWire36, hullWire38, hullWire52]),
  (930468520, [hullWire8, hullWire10, hullWire11, hullWire17, hullWire25, hullWire38, hullWire58]),
  (930545750, [hullWire4, hullWire13, hullWire14, hullWire17, hullWire26, hullWire30, hullWire38, hullWire52]),
  (957519232, [hullWire2, hullWire4, hullWire13, hullWire25, hullWire30, hullWire60, hullWire62]),
  (957712564, [hullWire2, hullWire4, hullWire13, hullWire17, hullWire25, hullWire38, hullWire65]),
  (957943641, [hullWire2, hullWire11, hullWire17, hullWire30, hullWire44, hullWire52, hullWire68]),
  (1033987403, [hullWire2, hullWire4, hullWire13, hullWire17, hullWire30, hullWire60, hullWire63]),
  (1038020758, [hullWire4, hullWire8, hullWire11, hullWire17, hullWire25, hullWire58, hullWire60]),
  (1039998952, [hullWire1, hullWire2, hullWire11, hullWire17, hullWire25, hullWire33, hullWire38]),
  (1042149303, [hullWire2, hullWire10, hullWire11, hullWire26, hullWire38, hullWire52, hullWire58]),
  (1053637661, [hullWire4, hullWire12, hullWire13, hullWire17, hullWire30, hullWire44, hullWire52]),
  (1060624430, [hullWire7, hullWire11, hullWire17, hullWire25, hullWire29, hullWire33, hullWire40]),
  (1065863934, [hullWire4, hullWire13, hullWire17, hullWire25, hullWire38, hullWire58, hullWire73]),
  (1075877040, [hullWire2, hullWire10, hullWire11, hullWire17, hullWire30, hullWire45, hullWire52]),
  (1088170333, [hullWire2, hullWire4, hullWire7, hullWire11, hullWire26, hullWire58, hullWire60]),
  (1095182240, [hullWire10, hullWire11, hullWire26, hullWire30, hullWire38, hullWire52, hullWire73]),
  (1096116468, [hullWire2, hullWire4, hullWire7, hullWire11, hullWire37, hullWire43, hullWire52]),
  (1097926166, [hullWire2, hullWire13, hullWire16, hullWire17, hullWire25, hullWire30, hullWire43, hullWire52]),
  (1098406700, [hullWire2, hullWire10, hullWire11, hullWire17, hullWire25, hullWire35, hullWire60]),
  (1111155087, [hullWire4, hullWire7, hullWire11, hullWire26, hullWire35, hullWire40, hullWire52]),
  (1115521944, [hullWire2, hullWire4, hullWire7, hullWire15, hullWire17, hullWire44, hullWire58]),
  (1126689942, [hullWire2, hullWire10, hullWire11, hullWire17, hullWire30, hullWire44, hullWire60]),
  (1134248460, [hullWire2, hullWire4, hullWire13, hullWire25, hullWire38, hullWire43, hullWire58]),
  (1136487254, [hullWire2, hullWire4, hullWire13, hullWire17, hullWire25, hullWire36, hullWire60]),
  (1137011596, [hullWire2, hullWire10, hullWire11, hullWire17, hullWire25, hullWire30, hullWire64]),
  (1144939554, [hullWire7, hullWire11, hullWire17, hullWire25, hullWire33, hullWire40, hullWire58]),
  (1158026933, [hullWire4, hullWire7, hullWire11, hullWire18, hullWire30, hullWire40, hullWire52]),
  (1177950337, [hullWire7, hullWire17, hullWire25, hullWire33, hullWire40, hullWire52, hullWire67]),
  (1181765407, [hullWire2, hullWire10, hullWire13, hullWire17, hullWire25, hullWire38, hullWire58]),
  (1193600608, [hullWire2, hullWire7, hullWire11, hullWire26, hullWire33, hullWire43, hullWire52]),
  (1200230922, [hullWire4, hullWire8, hullWire11, hullWire17, hullWire38, hullWire44, hullWire58]),
  (1206955168, [hullWire8, hullWire10, hullWire11, hullWire17, hullWire25, hullWire30, hullWire60]),
  (1237664512, [hullWire1, hullWire4, hullWire11, hullWire17, hullWire30, hullWire40, hullWire52]),
  (1239346540, [hullWire4, hullWire8, hullWire11, hullWire26, hullWire36, hullWire38, hullWire52]),
  (1241225892, [hullWire2, hullWire13, hullWire16, hullWire17, hullWire25, hullWire38, hullWire58]),
  (1265038692, [hullWire2, hullWire4, hullWire7, hullWire11, hullWire37, hullWire45, hullWire52]),
  (1268969101, [hullWire2, hullWire4, hullWire7, hullWire11, hullWire18, hullWire38, hullWire58]),
  (1286681260, [hullWire8, hullWire11, hullWire17, hullWire25, hullWire38, hullWire58, hullWire71]),
  (1289317645, [hullWire2, hullWire4, hullWire13, hullWire17, hullWire25, hullWire58, hullWire60]),
  (1299228370, [hullWire4, hullWire8, hullWire11, hullWire17, hullWire36, hullWire43, hullWire52]),
  (1300716891, [hullWire4, hullWire7, hullWire11, hullWire17, hullWire36, hullWire40, hullWire58]),
  (1300744398, [hullWire2, hullWire4, hullWire13, hullWire17, hullWire29, hullWire30, hullWire44]),
  (1318635951, [hullWire2, hullWire10, hullWire11, hullWire26, hullWire30, hullWire52, hullWire60]),
  (1340585641, [hullWire4, hullWire13, hullWire17, hullWire30, hullWire40, hullWire44, hullWire52]),
  (1342350582, [hullWire4, hullWire13, hullWire17, hullWire25, hullWire30, hullWire60, hullWire73]),
  (1348606680, [hullWire1, hullWire2, hullWire4, hullWire11, hullWire17, hullWire38, hullWire58]),
  (1356723846, [hullWire4, hullWire7, hullWire11, hullWire12, hullWire17, hullWire36, hullWire60]),
  (1367358859, [hullWire2, hullWire4, hullWire16, hullWire17, hullWire36, hullWire38, hullWire52]),
  (1385059522, [hullWire2, hullWire4, hullWire13, hullWire17, hullWire30, hullWire44, hullWire58]),
  (1385839278, [hullWire2, hullWire4, hullWire7, hullWire11, hullWire17, hullWire23, hullWire36]),
  (1386385604, [hullWire4, hullWire8, hullWire11, hullWire17, hullWire36, hullWire48, hullWire52]),
  (1392176931, [hullWire4, hullWire8, hullWire11, hullWire26, hullWire38, hullWire52, hullWire58]),
  (1438711275, [hullWire4, hullWire11, hullWire14, hullWire26, hullWire30, hullWire38, hullWire52]),
  (1451527809, [hullWire2, hullWire4, hullWire13, hullWire17, hullWire38, hullWire44, hullWire58]),
  (1452562873, [hullWire2, hullWire10, hullWire11, hullWire26, hullWire35, hullWire38, hullWire52]),
  (1458252055, [hullWire2, hullWire10, hullWire13, hullWire17, hullWire25, hullWire30, hullWire60]),
  (1462936651, [hullWire8, hullWire11, hullWire15, hullWire17, hullWire25, hullWire38, hullWire58]),
  (1487894489, [hullWire7, hullWire11, hullWire17, hullWire25, hullWire33, hullWire40, hullWire60]),
  (1490643427, [hullWire2, hullWire4, hullWire13, hullWire26, hullWire36, hullWire38, hullWire52]),
  (1492414300, [hullWire2, hullWire4, hullWire13, hullWire17, hullWire30, hullWire46, hullWire52]),
  (1496722841, [hullWire2, hullWire4, hullWire7, hullWire11, hullWire44, hullWire58, hullWire62]),
  (1498583903, [hullWire2, hullWire4, hullWire7, hullWire11, hullWire26, hullWire35, hullWire60]),
  (1499434719, [hullWire2, hullWire10, hullWire11, hullWire18, hullWire30, hullWire38, hullWire52]),
  (1512473265, [hullWire2, hullWire4, hullWire10, hullWire11, hullWire17, hullWire44, hullWire58]),
  (1517712540, [hullWire2, hullWire13, hullWire16, hullWire17, hullWire25, hullWire30, hullWire60]),
  (1531793035, [hullWire4, hullWire8, hullWire13, hullWire17, hullWire25, hullWire38, hullWire58]),
  (1537978147, [hullWire2, hullWire13, hullWire17, hullWire25, hullWire38, hullWire58, hullWire71]),
  (1545455749, [hullWire2, hullWire4, hullWire7, hullWire11, hullWire18, hullWire30, hullWire60]),
  (1550525257, [hullWire2, hullWire4, hullWire13, hullWire17, hullWire36, hullWire43, hullWire52]),
  (1561111341, [hullWire8, hullWire10, hullWire11, hullWire26, hullWire30, hullWire38, hullWire52]),
  (1603291370, [hullWire13, hullWire15, hullWire17, hullWire25, hullWire30, hullWire40, hullWire52]),
  (1625093328, [hullWire1, hullWire2, hullWire4, hullWire11, hullWire17, hullWire30, hullWire60]),
  (1630103970, [hullWire4, hullWire13, hullWire14, hullWire17, hullWire25, hullWire30, hullWire43, hullWire52]),
  (1637682491, [hullWire2, hullWire4, hullWire13, hullWire17, hullWire36, hullWire48, hullWire52]),
  (1643473818, [hullWire2, hullWire4, hullWire13, hullWire26, hullWire38, hullWire52, hullWire58]),
  (1668663579, [hullWire4, hullWire8, hullWire11, hullWire26, hullWire30, hullWire52, hullWire60]),
  (1677201555, [hullWire2, hullWire4, hullWire13, hullWire17, hullWire30, hullWire45, hullWire52]),
  (1696506755, [hullWire4, hullWire13, hullWire26, hullWire30, hullWire38, hullWire52, hullWire73]),
  (1699731215, [hullWire2, hullWire4, hullWire13, hullWire17, hullWire25, hullWire35, hullWire60]),
  (1706930492, [hullWire2, hullWire4, hullWire8, hullWire11, hullWire17, hullWire44, hullWire58]),
  (1714233538, [hullWire2, hullWire13, hullWire15, hullWire17, hullWire25, hullWire38, hullWire58]),
  (1721156490, [hullWire2, hullWire4, hullWire7, hullWire17, hullWire36, hullWire60, hullWire67]),
  (1727188459, [hullWire2, hullWire10, hullWire11, hullWire30, hullWire44, hullWire52, hullWire62]),
  (1728014457, [hullWire2, hullWire4, hullWire13, hullWire17, hullWire30, hullWire44, hullWire60]),
  (1738336111, [hullWire2, hullWire4, hullWire13, hullWire17, hullWire25, hullWire30, hullWire64]),
  (1743966262, [hullWire2, hullWire4, hullWire14, hullWire17, hullWire36, hullWire38, hullWire52]),
  (1756249994, [hullWire12, hullWire13, hullWire17, hullWire25, hullWire33, hullWire38, hullWire52]),
  (1770784725, [hullWire2, hullWire10, hullWire11, hullWire17, hullWire30, hullWire44, hullWire64]),
  (1773403696, [hullWire4, hullWire13, hullWire14, hullWire17, hullWire25, hullWire38, hullWire58]),
  (1802590501, [hullWire4, hullWire8, hullWire11, hullWire26, hullWire35, hullWire38, hullWire52]),
  (1806314443, [hullWire2, hullWire10, hullWire12, hullWire17, hullWire25, hullWire30, hullWire60]),
  (1808279683, [hullWire4, hullWire8, hullWire13, hullWire17, hullWire25, hullWire30, hullWire60]),
  (1812408228, [hullWire2, hullWire10, hullWire13, hullWire26, hullWire30, hullWire38, hullWire52]),
  (1814464795, [hullWire2, hullWire13, hullWire17, hullWire25, hullWire30, hullWire60, hullWire71]),
  (1816060849, [hullWire2, hullWire7, hullWire11, hullWire17, hullWire33, hullWire39, hullWire52]),
  (1836374968, [hullWire8, hullWire11, hullWire17, hullWire25, hullWire33, hullWire38, hullWire58]),
  (1849462347, [hullWire4, hullWire8, hullWire11, hullWire18, hullWire30, hullWire38, hullWire52]),
  (1871868713, [hullWire2, hullWire13, hullWire16, hullWire26, hullWire30, hullWire38, hullWire52]),
  (1876673624, [hullWire2, hullWire4, hullWire17, hullWire30, hullWire44, hullWire52, hullWire66]),
  (1881554191, [hullWire4, hullWire7, hullWire11, hullWire17, hullWire44, hullWire58, hullWire73]),
  (1906156481, [hullWire2, hullWire10, hullWire11, hullWire17, hullWire36, hullWire44, hullWire52]),
  (1907837181, [hullWire4, hullWire8, hullWire11, hullWire17, hullWire29, hullWire36, hullWire38]),
  (1911228168, [hullWire4, hullWire7, hullWire11, hullWire17, hullWire30, hullWire40, hullWire53]),
  (1912027331, [hullWire4, hullWire12, hullWire13, hullWire17, hullWire36, hullWire38, hullWire52]),
  (1917324081, [hullWire8, hullWire11, hullWire26, hullWire30, hullWire38, hullWire52, hullWire71]),
  (1918611325, [hullWire2, hullWire10, hullWire11, hullWire17, hullWire30, hullWire36, hullWire60]),
  (1919960466, [hullWire2, hullWire4, hullWire13, hullWire26, hullWire30, hullWire52, hullWire60]),
  (1923371040, [hullWire2, hullWire11, hullWire16, hullWire17, hullWire30, hullWire44, hullWire52]),
  (1970311631, [hullWire2, hullWire4, hullWire13, hullWire17, hullWire36, hullWire60]),
  (1990720186, [hullWire2, hullWire13, hullWire15, hullWire17, hullWire25, hullWire30, hullWire60]),
  (1992152305, [hullWire4, hullWire8, hullWire11, hullWire17, hullWire36, hullWire38, hullWire58]),
  (1997455664, [hullWire2, hullWire7, hullWire10, hullWire11, hullWire17, hullWire44, hullWire58]),
  (2019506021, [hullWire2, hullWire10, hullWire11, hullWire30, hullWire37, hullWire38, hullWire52]),
  (2025163088, [hullWire4, hullWire8, hullWire17, hullWire36, hullWire38, hullWire52, hullWire67]),
  (2036657969, [hullWire0, hullWire7, hullWire11, hullWire17, hullWire33, hullWire40, hullWire52]),
  (2049890344, [hullWire4, hullWire13, hullWire14, hullWire17, hullWire25, hullWire30, hullWire60]),
  (2053887388, [hullWire2, hullWire4, hullWire13, hullWire26, hullWire35, hullWire38, hullWire52]),
  (2058986872, [hullWire2, hullWire10, hullWire11, hullWire17, hullWire44, hullWire52, hullWire58]),
  (2087671855, [hullWire2, hullWire13, hullWire17, hullWire25, hullWire33, hullWire38, hullWire58]),
  (2088393006, [hullWire7, hullWire11, hullWire25, hullWire33, hullWire40, hullWire52, hullWire62]),
  (2093579472, [hullWire8, hullWire11, hullWire15, hullWire26, hullWire30, hullWire38, hullWire52]),
  (2096295971, [hullWire12, hullWire16, hullWire17, hullWire25, hullWire30, hullWire38, hullWire52]),
  (2100759234, [hullWire2, hullWire4, hullWire13, hullWire18, hullWire30, hullWire38, hullWire52]),
  (2104143430, [hullWire10, hullWire11, hullWire17, hullWire25, hullWire33, hullWire40, hullWire52]),
  (2107772977, [hullWire2, hullWire4, hullWire7, hullWire11, hullWire36, hullWire37, hullWire60]),
  (2112019809, [hullWire10, hullWire11, hullWire17, hullWire30, hullWire44, hullWire52, hullWire73]),
  (2118860941, [hullWire2, hullWire4, hullWire7, hullWire11, hullWire44, hullWire45, hullWire58]),
  (2132110189, [hullWire4, hullWire8, hullWire11, hullWire17, hullWire36, hullWire38, hullWire65]),
  (2152121093, [hullWire2, hullWire10, hullWire11, hullWire25, hullWire35, hullWire43, hullWire52]),
  (2159134068, [hullWire2, hullWire4, hullWire13, hullWire17, hullWire29, hullWire36, hullWire38]),
  (2160470616, [hullWire2, hullWire10, hullWire12, hullWire26, hullWire30, hullWire38, hullWire52]),
  (2162435856, [hullWire4, hullWire8, hullWire13, hullWire26, hullWire30, hullWire38, hullWire52]),
  (2164861177, [hullWire7, hullWire11, hullWire17, hullWire33, hullWire40, hullWire52, hullWire63]),
  (2168620968, [hullWire2, hullWire13, hullWire26, hullWire30, hullWire38, hullWire52, hullWire71]),
  (2226810721, [hullWire2, hullWire4, hullWire7, hullWire11, hullWire17, hullWire49, hullWire60]),
  (2230947661, [hullWire4, hullWire11, hullWire17, hullWire25, hullWire38, hullWire58, hullWire69]),
  (2243449192, [hullWire2, hullWire4, hullWire13, hullWire17, hullWire36, hullWire38, hullWire58]),
  (2250398262, [hullWire2, hullWire4, hullWire7, hullWire15, hullWire17, hullWire36, hullWire60]),
  (2251114000, [hullWire2, hullWire10, hullWire11, hullWire17, hullWire30, hullWire56, hullWire60]),
  (2252635954, [hullWire2, hullWire10, hullWire11, hullWire17, hullWire30, hullWire38, hullWire53]),
  (2256184109, [hullWire4, hullWire8, hullWire11, hullWire17, hullWire36, hullWire44, hullWire52]),
  (2284940580, [hullWire4, hullWire8, hullWire11, hullWire17, hullWire38, hullWire58, hullWire65]),
  (2298600657, [hullWire8, hullWire11, hullWire17, hullWire25, hullWire33, hullWire40, hullWire52]),
  (2315226401, [hullWire2, hullWire10, hullWire11, hullWire17, hullWire26, hullWire30, hullWire60]),
  (2324654980, [hullWire4, hullWire8, hullWire11, hullWire17, hullWire38, hullWire56, hullWire58]),
  (2328512974, [hullWire2, hullWire4, hullWire13, hullWire30, hullWire44, hullWire52, hullWire62]),
  (2332866448, [hullWire2, hullWire4, hullWire13, hullWire22, hullWire26, hullWire30, hullWire38, hullWire52]),
  (2335107240, [hullWire4, hullWire8, hullWire11, hullWire17, hullWire36, hullWire38, hullWire60]),
  (2344876359, [hullWire2, hullWire13, hullWire15, hullWire26, hullWire30, hullWire38, hullWire52]),
  (2347483292, [hullWire4, hullWire7, hullWire8, hullWire11, hullWire17, hullWire44, hullWire58]),
  (2349326559, [hullWire2, hullWire10, hullWire11, hullWire30, hullWire44, hullWire45, hullWire52]),
  (2353668404, [hullWire2, hullWire7, hullWire11, hullWire17, hullWire44, hullWire58, hullWire71]),
  (2369533649, [hullWire4, hullWire8, hullWire11, hullWire30, hullWire37, hullWire38, hullWire52]),
  (2372109240, [hullWire2, hullWire4, hullWire13, hullWire17, hullWire30, hullWire44, hullWire64]),
  (2383407076, [hullWire2, hullWire4, hullWire13, hullWire17, hullWire36, hullWire38, hullWire65]),
  (2388767381, [hullWire4, hullWire8, hullWire11, hullWire17, hullWire26, hullWire38, hullWire58]),
  (2404046517, [hullWire4, hullWire13, hullWire14, hullWire26, hullWire30, hullWire38, hullWire52]),
  (2411779575, [hullWire4, hullWire8, hullWire11, hullWire36, hullWire37, hullWire38, hullWire52]),
  (2422859814, [hullWire2, hullWire10, hullWire11, hullWire17, hullWire25, hullWire51, hullWire60]),
  (2454377994, [hullWire4, hullWire8, hullWire11, hullWire17, hullWire36, hullWire40, hullWire52]),
  (2458004617, [hullWire4, hullWire8, hullWire14, hullWire17, hullWire36, hullWire38, hullWire52]),
  (2458367023, [hullWire2, hullWire10, hullWire11, hullWire26, hullWire37, hullWire38, hullWire52]),
  (2469400442, [hullWire2, hullWire10, hullWire11, hullWire17, hullWire35, hullWire44, hullWire52]),
  (2491572246, [hullWire2, hullWire10, hullWire11, hullWire17, hullWire25, hullWire33, hullWire60]),
  (2502148721, [hullWire4, hullWire8, hullWire11, hullWire25, hullWire35, hullWire43, hullWire52]),
  (2507480996, [hullWire2, hullWire4, hullWire13, hullWire17, hullWire36, hullWire44, hullWire52]),
  (2519935840, [hullWire2, hullWire4, hullWire13, hullWire17, hullWire30, hullWire36, hullWire60]),
  (2529923795, [hullWire2, hullWire7, hullWire11, hullWire15, hullWire17, hullWire44, hullWire58]),
  (2530817319, [hullWire4, hullWire8, hullWire11, hullWire17, hullWire38, hullWire49, hullWire52]),
  (2536237467, [hullWire2, hullWire4, hullWire13, hullWire17, hullWire38, hullWire58, hullWire65]),
  (2554404860, [hullWire4, hullWire8, hullWire15, hullWire17, hullWire36, hullWire38, hullWire52]),
  (2575951867, [hullWire2, hullWire4, hullWire13, hullWire17, hullWire38, hullWire56, hullWire58]),
  (2577948910, [hullWire8, hullWire10, hullWire11, hullWire17, hullWire30, hullWire44, hullWire52]),
  (2586404127, [hullWire2, hullWire4, hullWire13, hullWire17, hullWire36, hullWire38, hullWire60]),
  (2598780179, [hullWire2, hullWire4, hullWire7, hullWire13, hullWire17, hullWire44, hullWire58]),
  (2602663582, [hullWire4, hullWire8, hullWire11, hullWire17, hullWire30, hullWire38, hullWire53]),
  (2620830536, [hullWire2, hullWire4, hullWire13, hullWire30, hullWire37, hullWire38, hullWire52]),
  (2631599159, [hullWire2, hullWire4, hullWire7, hullWire11, hullWire36, hullWire60, hullWire62]),
  (2640064268, [hullWire2, hullWire4, hullWire13, hullWire17, hullWire26, hullWire38, hullWire58]),
  (2647349583, [hullWire2, hullWire4, hullWire10, hullWire11, hullWire17, hullWire36, hullWire60]),
  (2660311387, [hullWire2, hullWire4, hullWire13, hullWire17, hullWire44, hullWire52, hullWire58]),
  (2663076462, [hullWire2, hullWire4, hullWire13, hullWire36, hullWire37, hullWire38, hullWire52]),
  (2691649162, [hullWire2, hullWire4, hullWire7, hullWire11, hullWire17, hullWire38, hullWire59]),
  (2702848726, [hullWire7, hullWire12, hullWire15, hullWire17, hullWire25, hullWire38, hullWire58]),
  (2713344324, [hullWire4, hullWire13, hullWire17, hullWire30, hullWire44, hullWire52, hullWire73]),
  (2735063294, [hullWire2, hullWire4, hullWire17, hullWire36, hullWire38, hullWire52, hullWire66]),
  (2753445608, [hullWire2, hullWire4, hullWire13, hullWire25, hullWire35, hullWire43, hullWire52]),
  (2777015987, [hullWire2, hullWire10, hullWire11, hullWire26, hullWire38, hullWire51, hullWire52]),
  (2782114206, [hullWire2, hullWire4, hullWire13, hullWire17, hullWire38, hullWire49, hullWire52]),
  (2807304561, [hullWire2, hullWire4, hullWire13, hullWire26, hullWire28, hullWire30, hullWire38, hullWire52]),
  (2808394651, [hullWire4, hullWire8, hullWire11, hullWire26, hullWire37, hullWire38, hullWire52]),
  (2829245797, [hullWire2, hullWire10, hullWire13, hullWire17, hullWire30, hullWire44, hullWire52]),
  (2841806810, [hullWire2, hullWire4, hullWire8, hullWire11, hullWire17, hullWire36, hullWire60]),
  (2845728419, [hullWire2, hullWire10, hullWire11, hullWire26, hullWire33, hullWire38, hullWire52]),
  (2852438515, [hullWire2, hullWire4, hullWire13, hullWire17, hullWire30, hullWire56, hullWire60]),
  (2853960469, [hullWire2, hullWire4, hullWire13, hullWire17, hullWire30, hullWire38, hullWire53]),
  (2858888231, [hullWire7, hullWire11, hullWire17, hullWire33, hullWire40, hullWire44, hullWire52]),
  (2861590482, [hullWire4, hullWire11, hullWire26, hullWire30, hullWire38, hullWire52, hullWire69]),
  (2873931352, [hullWire1, hullWire4, hullWire11, hullWire17, hullWire25, hullWire30, hullWire40]),
  (2888706282, [hullWire2, hullWire13, hullWire16, hullWire17, hullWire30, hullWire44, hullWire52]),
  (2916550916, [hullWire2, hullWire4, hullWire13, hullWire17, hullWire26, hullWire30, hullWire60]),
  (2935605757, [hullWire4, hullWire8, hullWire11, hullWire36, hullWire38, hullWire52, hullWire62]),
  (2946842567, [hullWire2, hullWire4, hullWire7, hullWire12, hullWire17, hullWire44, hullWire58]),
  (2950651074, [hullWire2, hullWire4, hullWire13, hullWire30, hullWire44, hullWire45, hullWire52]),
  (2954902791, [hullWire2, hullWire10, hullWire11, hullWire25, hullWire26, hullWire30, hullWire60]),
  (2979335374, [hullWire7, hullWire12, hullWire15, hullWire17, hullWire25, hullWire30, hullWire60]),
  (3016430509, [hullWire4, hullWire7, hullWire11, hullWire17, hullWire36, hullWire60, hullWire73]),
  (3024184329, [hullWire2, hullWire4, hullWire13, hullWire17, hullWire25, hullWire51, hullWire60]),
  (3028443771, [hullWire4, hullWire8, hullWire11, hullWire25, hullWire26, hullWire38, hullWire58]),
  (3058491434, [hullWire2, hullWire10, hullWire11, hullWire17, hullWire30, hullWire60, hullWire64]),
  (3059691538, [hullWire2, hullWire4, hullWire13, hullWire26, hullWire37, hullWire38, hullWire52]),
  (3061109530, [hullWire2, hullWire4, hullWire7, hullWire11, hullWire17, hullWire60, hullWire65]),
  (3070724957, [hullWire2, hullWire4, hullWire13, hullWire17, hullWire35, hullWire44, hullWire52]),
  (3088325601, [hullWire4, hullWire8, hullWire11, hullWire17, hullWire25, hullWire43, hullWire58]),
  (3121531676, [hullWire2, hullWire10, hullWire11, hullWire25, hullWire30, hullWire35, hullWire60]),
  (3127043615, [hullWire4, hullWire8, hullWire11, hullWire26, hullWire38, hullWire51, hullWire52]),
  (3132331982, [hullWire2, hullWire7, hullWire10, hullWire11, hullWire17, hullWire36, hullWire60]),
  (3138475176, [hullWire2, hullWire4, hullWire7, hullWire11, hullWire26, hullWire43, hullWire58]),
  (3156456090, [hullWire2, hullWire4, hullWire16, hullWire17, hullWire25, hullWire38, hullWire58]),
  (3165470303, [hullWire2, hullWire10, hullWire11, hullWire30, hullWire38, hullWire45, hullWire52]),
  (3175482835, [hullWire4, hullWire8, hullWire11, hullWire17, hullWire25, hullWire48, hullWire58]),
  (3177308185, [hullWire2, hullWire10, hullWire12, hullWire17, hullWire30, hullWire44, hullWire52]),
  (3179273425, [hullWire4, hullWire8, hullWire13, hullWire17, hullWire30, hullWire44, hullWire52]),
  (3185458537, [hullWire2, hullWire13, hullWire17, hullWire30, hullWire44, hullWire52, hullWire71]),
  (3186902644, [hullWire2, hullWire4, hullWire13, hullWire36, hullWire38, hullWire52, hullWire62]),
  (3190450344, [hullWire7, hullWire13, hullWire17, hullWire25, hullWire33, hullWire40, hullWire52]),
  (3238614611, [hullWire4, hullWire7, hullWire11, hullWire17, hullWire31, hullWire40, hullWire52]),
  (3246317047, [hullWire2, hullWire7, hullWire11, hullWire17, hullWire33, hullWire44, hullWire60]),
  (3279740658, [hullWire2, hullWire4, hullWire13, hullWire25, hullWire26, hullWire38, hullWire58]),
  (3310437774, [hullWire4, hullWire8, hullWire11, hullWire17, hullWire24, hullWire25, hullWire38]),
  (3313938514, [hullWire4, hullWire11, hullWire14, hullWire17, hullWire36, hullWire38, hullWire52]),
  (3333491547, [hullWire7, hullWire12, hullWire15, hullWire26, hullWire30, hullWire38, hullWire52]),
  (3339622488, [hullWire2, hullWire4, hullWire13, hullWire17, hullWire25, hullWire43, hullWire58]),
  (3349704017, [hullWire2, hullWire4, hullWire13, hullWire17, hullWire22, hullWire30, hullWire44, hullWire52]),
  (3361713928, [hullWire2, hullWire13, hullWire15, hullWire17, hullWire30, hullWire44, hullWire52]),
  (3365116128, [hullWire4, hullWire8, hullWire11, hullWire17, hullWire38, hullWire52, hullWire65]),
  (3368940794, [hullWire2, hullWire10, hullWire11, hullWire26, hullWire30, hullWire43, hullWire52]),
  (3376286695, [hullWire10, hullWire11, hullWire12, hullWire17, hullWire25, hullWire30, hullWire60]),
  (3378340502, [hullWire2, hullWire4, hullWire13, hullWire26, hullWire38, hullWire51, hullWire52]),
  (3388821633, [hullWire4, hullWire8, hullWire11, hullWire36, hullWire38, hullWire43, hullWire52]),
  (3405402127, [hullWire2, hullWire10, hullWire11, hullWire17, hullWire23, hullWire25, hullWire30]),
  (3410717781, [hullWire2, hullWire4, hullWire11, hullWire17, hullWire44, hullWire58, hullWire70]),
  (3420884086, [hullWire4, hullWire13, hullWire14, hullWire17, hullWire30, hullWire44, hullWire52]),
  (3426779722, [hullWire2, hullWire4, hullWire13, hullWire17, hullWire25, hullWire48, hullWire58]),
  (3432942738, [hullWire2, hullWire4, hullWire16, hullWire17, hullWire25, hullWire30, hullWire60]),
  (3436338580, [hullWire8, hullWire10, hullWire11, hullWire17, hullWire36, hullWire38, hullWire52]),
  (3456098028, [hullWire2, hullWire10, hullWire11, hullWire26, hullWire30, hullWire48, hullWire52]),
  (3476515536, [hullWire2, hullWire13, hullWire16, hullWire17, hullWire25, hullWire35, hullWire38, hullWire52]),
  (3482359610, [hullWire4, hullWire7, hullWire8, hullWire11, hullWire17, hullWire36, hullWire60]),
  (3488544722, [hullWire2, hullWire7, hullWire11, hullWire17, hullWire36, hullWire60, hullWire71]),
  (3515497931, [hullWire4, hullWire8, hullWire11, hullWire30, hullWire38, hullWire45, hullWire52]),
  (3528199631, [hullWire2, hullWire4, hullWire11, hullWire13, hullWire17, hullWire44, hullWire58]),
  (3533063493, [hullWire2, hullWire4, hullWire14, hullWire17, hullWire25, hullWire38, hullWire58]),
  (3537863018, [hullWire2, hullWire10, hullWire11, hullWire26, hullWire30, hullWire45, hullWire52]),
  (3543890818, [hullWire4, hullWire8, hullWire11, hullWire17, hullWire36, hullWire52, hullWire60]),
  (3556227306, [hullWire2, hullWire4, hullWire13, hullWire25, hullWire26, hullWire30, hullWire60]),
  (3561734661, [hullWire2, hullWire4, hullWire13, hullWire17, hullWire24, hullWire25, hullWire38]),
  (3565246429, [hullWire2, hullWire4, hullWire7, hullWire11, hullWire17, hullWire58, hullWire64]),
  (3571733994, [hullWire4, hullWire13, hullWire17, hullWire36, hullWire38, hullWire52, hullWire73]),
  (3616413015, [hullWire2, hullWire4, hullWire13, hullWire17, hullWire38, hullWire52, hullWire65]),
  (3619061824, [hullWire2, hullWire7, hullWire11, hullWire18, hullWire33, hullWire38, hullWire52]),
  (3624049687, [hullWire2, hullWire4, hullWire7, hullWire11, hullWire17, hullWire30, hullWire61]),
  (3626043427, [hullWire2, hullWire4, hullWire7, hullWire11, hullWire17, hullWire31, hullWire60]),
  (3640118520, [hullWire2, hullWire4, hullWire13, hullWire36, hullWire38, hullWire43, hullWire52]),
  (3650809614, [hullWire7, hullWire11, hullWire17, hullWire33, hullWire36, hullWire40, hullWire52]),
  (3659815949, [hullWire2, hullWire4, hullWire13, hullWire17, hullWire30, hullWire60, hullWire64]),
  (3663234675, [hullWire10, hullWire11, hullWire17, hullWire25, hullWire30, hullWire40, hullWire60]),
  (3664800113, [hullWire2, hullWire7, hullWire11, hullWire15, hullWire17, hullWire36, hullWire60]),
  (3687635467, [hullWire2, hullWire10, hullWire13, hullWire17, hullWire36, hullWire38, hullWire52]),
  (3698699403, [hullWire1, hullWire2, hullWire11, hullWire17, hullWire33, hullWire38, hullWire52]),
  (3701124562, [hullWire4, hullWire12, hullWire13, hullWire17, hullWire25, hullWire38, hullWire58]),
  (3718968422, [hullWire4, hullWire8, hullWire11, hullWire26, hullWire30, hullWire43, hullWire52]),
  (3722856191, [hullWire2, hullWire4, hullWire13, hullWire25, hullWire30, hullWire35, hullWire60]),
  (3730442868, [hullWire10, hullWire11, hullWire12, hullWire26, hullWire30, hullWire38, hullWire52]),
  (3733656497, [hullWire2, hullWire4, hullWire7, hullWire13, hullWire17, hullWire36, hullWire60]),
  (3740719339, [hullWire2, hullWire10, hullWire17, hullWire25, hullWire30, hullWire60, hullWire67]),
  (3747095952, [hullWire2, hullWire13, hullWire16, hullWire17, hullWire36, hullWire38, hullWire52]),
  (3760935417, [hullWire2, hullWire4, hullWire7, hullWire11, hullWire17, hullWire39, hullWire58]),
  (3766794818, [hullWire2, hullWire4, hullWire13, hullWire30, hullWire38, hullWire45, hullWire52]),
  (3787098911, [hullWire2, hullWire4, hullWire16, hullWire26, hullWire30, hullWire38, hullWire52]),
  (3792551320, [hullWire8, hullWire11, hullWire17, hullWire36, hullWire38, hullWire52, hullWire71]),
  (3793853556, [hullWire2, hullWire10, hullWire11, hullWire17, hullWire44, hullWire51, hullWire52]),
  (3793934741, [hullWire2, hullWire10, hullWire11, hullWire30, hullWire38, hullWire52, hullWire55]),
  (3795187705, [hullWire2, hullWire4, hullWire13, hullWire17, hullWire36, hullWire52, hullWire60]),
  (3795712047, [hullWire2, hullWire10, hullWire11, hullWire17, hullWire30, hullWire52, hullWire64]),
  (3796953465, [hullWire2, hullWire10, hullWire16, hullWire17, hullWire25, hullWire30, hullWire60]),
  (3801128017, [hullWire7, hullWire11, hullWire17, hullWire25, hullWire33, hullWire40, hullWire63]),
  (3806125656, [hullWire4, hullWire8, hullWire11, hullWire26, hullWire30, hullWire48, hullWire52]),
  (3809550141, [hullWire2, hullWire4, hullWire14, hullWire17, hullWire25, hullWire30, hullWire60]),
  (3814260319, [hullWire4, hullWire8, hullWire17, hullWire25, hullWire38, hullWire58, hullWire67]),
  (3862565988, [hullWire2, hullWire10, hullWire11, hullWire17, hullWire33, hullWire44, hullWire52]),
  (3881917190, [hullWire2, hullWire11, hullWire17, hullWire25, hullWire30, hullWire60, hullWire68]),
  (3887890646, [hullWire4, hullWire8, hullWire11, hullWire26, hullWire30, hullWire45, hullWire52]),
  (3930050025, [hullWire4, hullWire8, hullWire11, hullWire17, hullWire31, hullWire38, hullWire52]),
  (3968806711, [hullWire8, hullWire11, hullWire15, hullWire17, hullWire36, hullWire38, hullWire52]),
  (3970265309, [hullWire2, hullWire4, hullWire13, hullWire26, hullWire30, hullWire43, hullWire52]),
  (3977549605, [hullWire2, hullWire10, hullWire11, hullWire26, hullWire29, hullWire30, hullWire38]),
  (3977611210, [hullWire4, hullWire12, hullWire13, hullWire17, hullWire25, hullWire30, hullWire60]),
  (3983312289, [hullWire7, hullWire11, hullWire17, hullWire33, hullWire40, hullWire52, hullWire56]),
  (3991401035, [hullWire2, hullWire10, hullWire11, hullWire17, hullWire30, hullWire39, hullWire52]),
  (4002387946, [hullWire11, hullWire17, hullWire25, hullWire33, hullWire40, hullWire52, hullWire70]),
  (4006726642, [hullWire2, hullWire4, hullWire13, hullWire17, hullWire23, hullWire25, hullWire30]),
  (4008693340, [hullWire4, hullWire13, hullWire14, hullWire17, hullWire25, hullWire35, hullWire38, hullWire52]),
  (4037663095, [hullWire4, hullWire8, hullWire13, hullWire17, hullWire36, hullWire38, hullWire52]),
  (4043848207, [hullWire2, hullWire13, hullWire17, hullWire36, hullWire38, hullWire52, hullWire71]),
  (4045281340, [hullWire4, hullWire8, hullWire11, hullWire17, hullWire25, hullWire44, hullWire58]),
  (4047424690, [hullWire7, hullWire11, hullWire17, hullWire26, hullWire33, hullWire40, hullWire52]),
  (4057422543, [hullWire2, hullWire4, hullWire13, hullWire26, hullWire30, hullWire48, hullWire52]),
  (4061864729, [hullWire2, hullWire10, hullWire11, hullWire26, hullWire30, hullWire38, hullWire58]),
  (4081718885, [hullWire2, hullWire4, hullWire7, hullWire12, hullWire17, hullWire36, hullWire60]),
  (4094875512, [hullWire2, hullWire10, hullWire26, hullWire30, hullWire38, hullWire52, hullWire67]),
  (4109701844, [hullWire7, hullWire11, hullWire17, hullWire25, hullWire33, hullWire47, hullWire52]),
  (4119869796, [hullWire11, hullWire13, hullWire17, hullWire25, hullWire33, hullWire40, hullWire52]),
  (4139187533, [hullWire2, hullWire4, hullWire13, hullWire26, hullWire30, hullWire45, hullWire52]),
  (4143962369, [hullWire4, hullWire8, hullWire11, hullWire30, hullWire38, hullWire52, hullWire55]),
  (4151109638, [hullWire2, hullWire10, hullWire16, hullWire26, hullWire30, hullWire38, hullWire52]),
  (4163706314, [hullWire2, hullWire4, hullWire14, hullWire26, hullWire30, hullWire38, hullWire52]),
  (4181346912, [hullWire2, hullWire4, hullWire13, hullWire17, hullWire31, hullWire38, hullWire52]),
  (4208093687, [hullWire2, hullWire4, hullWire13, hullWire17, hullWire22, hullWire36, hullWire38, hullWire52]),
  (4220103598, [hullWire2, hullWire13, hullWire15, hullWire17, hullWire36, hullWire38, hullWire52]),
  (4236073363, [hullWire2, hullWire11, hullWire26, hullWire30, hullWire38, hullWire52, hullWire68]),
  (4243475225, [hullWire4, hullWire8, hullWire11, hullWire17, hullWire25, hullWire40, hullWire58]),
  (4247101848, [hullWire4, hullWire8, hullWire14, hullWire17, hullWire25, hullWire38, hullWire58]),
  (4264559190, [hullWire4, hullWire13, hullWire17, hullWire25, hullWire30, hullWire40, hullWire60]),
  (4279273756, [hullWire4, hullWire13, hullWire14, hullWire17, hullWire36, hullWire38, hullWire52])]

def bankLayer8 : BankLayer := #[
  (13248609, [hullWire2, hullWire10, hullWire11, hullWire25, hullWire26, hullWire30, hullWire38, hullWire52]),
  (37681192, [hullWire7, hullWire12, hullWire15, hullWire17, hullWire25, hullWire30, hullWire38, hullWire52]),
  (59269639, [hullWire2, hullWire4, hullWire7, hullWire11, hullWire25, hullWire26, hullWire30, hullWire60]),
  (64776994, [hullWire2, hullWire4, hullWire7, hullWire11, hullWire17, hullWire24, hullWire25, hullWire38]),
  (73130439, [hullWire2, hullWire10, hullWire11, hullWire17, hullWire25, hullWire30, hullWire43, hullWire52]),
  (74776327, [hullWire4, hullWire7, hullWire11, hullWire17, hullWire36, hullWire38, hullWire52, hullWire73]),
  (82530147, [hullWire2, hullWire4, hullWire13, hullWire17, hullWire25, hullWire38, hullWire51, hullWire52]),
  (119455348, [hullWire2, hullWire4, hullWire7, hullWire11, hullWire17, hullWire38, hullWire52, hullWire65]),
  (142452701, [hullWire2, hullWire7, hullWire11, hullWire17, hullWire25, hullWire33, hullWire52, hullWire60]),
  (143160853, [hullWire2, hullWire4, hullWire7, hullWire11, hullWire36, hullWire38, hullWire43, hullWire52]),
  (149162626, [hullWire2, hullWire7, hullWire9, hullWire17, hullWire25, hullWire30, hullWire38, hullWire52]),
  (151242579, [hullWire2, hullWire4, hullWire13, hullWire17, hullWire25, hullWire33, hullWire38, hullWire52]),
  (160287673, [hullWire2, hullWire10, hullWire11, hullWire17, hullWire25, hullWire30, hullWire48, hullWire52]),
  (162858282, [hullWire2, hullWire4, hullWire7, hullWire11, hullWire17, hullWire30, hullWire60, hullWire64]),
  (179877494, [hullWire2, hullWire10, hullWire11, hullWire25, hullWire30, hullWire35, hullWire38, hullWire52]),
  (190677800, [hullWire2, hullWire7, hullWire10, hullWire11, hullWire17, hullWire36, hullWire38, hullWire52]),
  (204166895, [hullWire4, hullWire7, hullWire11, hullWire12, hullWire17, hullWire25, hullWire38, hullWire58]),
  (225898524, [hullWire2, hullWire4, hullWire7, hullWire11, hullWire25, hullWire30, hullWire35, hullWire60]),
  (238194578, [hullWire2, hullWire7, hullWire11, hullWire17, hullWire30, hullWire33, hullWire44, hullWire52]),
  (269837151, [hullWire2, hullWire4, hullWire7, hullWire11, hullWire30, hullWire38, hullWire45, hullWire52]),
  (281675033, [hullWire2, hullWire4, hullWire7, hullWire12, hullWire17, hullWire30, hullWire44, hullWire52]),
  (298230038, [hullWire2, hullWire4, hullWire7, hullWire11, hullWire17, hullWire36, hullWire52, hullWire60]),
  (304662865, [hullWire2, hullWire7, hullWire11, hullWire17, hullWire33, hullWire38, hullWire44, hullWire52]),
  (319705986, [hullWire1, hullWire2, hullWire4, hullWire11, hullWire17, hullWire25, hullWire30, hullWire38]),
  (340331464, [hullWire4, hullWire7, hullWire11, hullWire17, hullWire25, hullWire29, hullWire30, hullWire40]),
  (363276237, [hullWire4, hullWire8, hullWire11, hullWire25, hullWire26, hullWire30, hullWire38, hullWire52]),
  (384928091, [hullWire7, hullWire8, hullWire11, hullWire17, hullWire25, hullWire33, hullWire38, hullWire52]),
  (423158067, [hullWire4, hullWire8, hullWire11, hullWire17, hullWire25, hullWire30, hullWire43, hullWire52]),
  (424646588, [hullWire4, hullWire7, hullWire11, hullWire17, hullWire25, hullWire30, hullWire40, hullWire58]),
  (434632513, [hullWire10, hullWire11, hullWire12, hullWire17, hullWire25, hullWire30, hullWire38, hullWire52]),
  (457657371, [hullWire4, hullWire7, hullWire17, hullWire25, hullWire30, hullWire40, hullWire52, hullWire67]),
  (473307642, [hullWire2, hullWire4, hullWire7, hullWire11, hullWire26, hullWire30, hullWire43, hullWire52]),
  (480653543, [hullWire4, hullWire7, hullWire11, hullWire12, hullWire17, hullWire25, hullWire30, hullWire60]),
  (491114875, [hullWire4, hullWire7, hullWire11, hullWire17, hullWire25, hullWire38, hullWire40, hullWire58]),
  (491288556, [hullWire2, hullWire4, hullWire16, hullWire17, hullWire25, hullWire30, hullWire38, hullWire52]),
  (492916813, [hullWire2, hullWire10, hullWire11, hullWire17, hullWire25, hullWire30, hullWire60]),
  (509768975, [hullWire2, hullWire4, hullWire7, hullWire11, hullWire17, hullWire23, hullWire25, hullWire30]),
  (510315301, [hullWire4, hullWire8, hullWire11, hullWire17, hullWire25, hullWire30, hullWire48, hullWire52]),
  (529905122, [hullWire4, hullWire8, hullWire11, hullWire25, hullWire30, hullWire35, hullWire38, hullWire52]),
  (540705428, [hullWire4, hullWire7, hullWire8, hullWire11, hullWire17, hullWire36, hullWire38, hullWire52]),
  (546890540, [hullWire2, hullWire7, hullWire11, hullWire17, hullWire36, hullWire38, hullWire52, hullWire71]),
  (560464876, [hullWire2, hullWire4, hullWire7, hullWire11, hullWire26, hullWire30, hullWire48, hullWire52]),
  (566457793, [hullWire4, hullWire8, hullWire11, hullWire17, hullWire25, hullWire38, hullWire58]),
  (568599539, [hullWire2, hullWire4, hullWire7, hullWire17, hullWire25, hullWire38, hullWire58, hullWire67]),
  (614573124, [hullWire2, hullWire4, hullWire13, hullWire25, hullWire26, hullWire30, hullWire38, hullWire52]),
  (636224978, [hullWire2, hullWire7, hullWire13, hullWire17, hullWire25, hullWire33, hullWire38, hullWire52]),
  (642229866, [hullWire2, hullWire4, hullWire7, hullWire11, hullWire26, hullWire30, hullWire45, hullWire52]),
  (674454954, [hullWire2, hullWire4, hullWire13, hullWire17, hullWire25, hullWire30, hullWire43, hullWire52]),
  (681739250, [hullWire2, hullWire10, hullWire11, hullWire17, hullWire25, hullWire29, hullWire30, hullWire38]),
  (684389245, [hullWire2, hullWire4, hullWire7, hullWire11, hullWire17, hullWire31, hullWire38, hullWire52]),
  (721580493, [hullWire10, hullWire11, hullWire17, hullWire25, hullWire30, hullWire38, hullWire40, hullWire52]),
  (723145931, [hullWire2, hullWire7, hullWire11, hullWire15, hullWire17, hullWire36, hullWire38, hullWire52]),
  (745550247, [hullWire2, hullWire4, hullWire11, hullWire17, hullWire30, hullWire44, hullWire52, hullWire70]),
  (761612188, [hullWire2, hullWire4, hullWire13, hullWire17, hullWire25, hullWire30, hullWire48, hullWire52]),
  (766054374, [hullWire2, hullWire10, hullWire11, hullWire17, hullWire25, hullWire30, hullWire38, hullWire58]),
  (767601523, [hullWire4, hullWire7, hullWire11, hullWire17, hullWire25, hullWire30, hullWire40, hullWire60]),
  (781202009, [hullWire2, hullWire4, hullWire13, hullWire25, hullWire30, hullWire35, hullWire38, hullWire52]),
  (792002315, [hullWire2, hullWire4, hullWire7, hullWire13, hullWire17, hullWire36, hullWire38, hullWire52]),
  (799065157, [hullWire2, hullWire10, hullWire17, hullWire25, hullWire30, hullWire38, hullWire52, hullWire67]),
  (799620560, [hullWire2, hullWire4, hullWire7, hullWire11, hullWire17, hullWire25, hullWire44, hullWire58]),
  (817754680, [hullWire2, hullWire4, hullWire13, hullWire17, hullWire25, hullWire38, hullWire58]),
  (834809716, [hullWire4, hullWire7, hullWire11, hullWire12, hullWire26, hullWire30, hullWire38, hullWire52]),
  (845086187, [hullWire2, hullWire4, hullWire7, hullWire17, hullWire25, hullWire30, hullWire60, hullWire67]),
  (847072986, [hullWire2, hullWire10, hullWire11, hullWire26, hullWire30, hullWire38, hullWire52]),
  (855299283, [hullWire2, hullWire10, hullWire16, hullWire17, hullWire25, hullWire30, hullWire38, hullWire52]),
  (863032097, [hullWire2, hullWire4, hullWire11, hullWire13, hullWire17, hullWire30, hullWire44, hullWire52]),
  (867895959, [hullWire2, hullWire4, hullWire14, hullWire17, hullWire25, hullWire30, hullWire38, hullWire52]),
  (898220404, [hullWire2, hullWire4, hullWire7, hullWire11, hullWire17, hullWire44, hullWire51, hullWire52]),
  (898301589, [hullWire2, hullWire4, hullWire7, hullWire11, hullWire30, hullWire38, hullWire52, hullWire55]),
  (900078895, [hullWire2, hullWire4, hullWire7, hullWire11, hullWire17, hullWire30, hullWire52, hullWire64]),
  (912069424, [hullWire2, hullWire3, hullWire4, hullWire17, hullWire25, hullWire30, hullWire38, hullWire52]),
  (940263008, [hullWire2, hullWire11, hullWire17, hullWire25, hullWire30, hullWire38, hullWire52, hullWire68]),
  (966932836, [hullWire2, hullWire4, hullWire7, hullWire11, hullWire17, hullWire33, hullWire44, hullWire52]),
  (984287366, [hullWire2, hullWire7, hullWire12, hullWire17, hullWire25, hullWire33, hullWire38, hullWire52]),
  (986899143, [hullWire4, hullWire7, hullWire15, hullWire17, hullWire25, hullWire30, hullWire40, hullWire52]),
  (997814445, [hullWire2, hullWire4, hullWire7, hullWire11, hullWire17, hullWire25, hullWire40, hullWire58]),
  (1030086178, [hullWire2, hullWire10, hullWire11, hullWire17, hullWire25, hullWire30, hullWire44, hullWire52]),
  (1031766878, [hullWire4, hullWire8, hullWire11, hullWire17, hullWire25, hullWire29, hullWire30, hullWire38]),
  (1035957028, [hullWire4, hullWire12, hullWire13, hullWire17, hullWire25, hullWire30, hullWire38, hullWire52]),
  (1081916453, [hullWire2, hullWire4, hullWire7, hullWire11, hullWire26, hullWire29, hullWire30, hullWire38]),
  (1094241328, [hullWire2, hullWire4, hullWire13, hullWire17, hullWire25, hullWire30, hullWire60]),
  (1095767883, [hullWire2, hullWire4, hullWire7, hullWire11, hullWire17, hullWire30, hullWire39, hullWire52]),
  (1096584248, [hullWire2, hullWire7, hullWire11, hullWire17, hullWire33, hullWire36, hullWire38, hullWire52]),
  (1097841311, [hullWire2, hullWire4, hullWire7, hullWire15, hullWire17, hullWire25, hullWire38, hullWire58]),
  (1109009309, [hullWire2, hullWire10, hullWire11, hullWire17, hullWire25, hullWire30, hullWire38, hullWire60]),
  (1116082002, [hullWire4, hullWire8, hullWire11, hullWire17, hullWire25, hullWire30, hullWire38, hullWire58]),
  (1121757696, [hullWire4, hullWire7, hullWire11, hullWire26, hullWire30, hullWire38, hullWire40, hullWire52]),
  (1140064703, [hullWire2, hullWire4, hullWire7, hullWire12, hullWire17, hullWire36, hullWire38, hullWire52]),
  (1149092785, [hullWire4, hullWire8, hullWire17, hullWire25, hullWire30, hullWire38, hullWire52, hullWire67]),
  (1166231577, [hullWire2, hullWire4, hullWire7, hullWire11, hullWire26, hullWire30, hullWire38, hullWire58]),
  (1197100614, [hullWire4, hullWire8, hullWire11, hullWire26, hullWire30, hullWire38, hullWire52]),
  (1199242360, [hullWire2, hullWire4, hullWire7, hullWire26, hullWire30, hullWire38, hullWire52, hullWire67]),
  (1228280063, [hullWire2, hullWire10, hullWire11, hullWire17, hullWire25, hullWire30, hullWire40, hullWire52]),
  (1246902651, [hullWire2, hullWire7, hullWire11, hullWire17, hullWire25, hullWire33, hullWire38, hullWire63]),
  (1283063765, [hullWire2, hullWire4, hullWire13, hullWire17, hullWire25, hullWire29, hullWire30, hullWire38]),
  (1316365003, [hullWire0, hullWire4, hullWire7, hullWire11, hullWire17, hullWire30, hullWire40, hullWire52]),
  (1322905008, [hullWire4, hullWire13, hullWire17, hullWire25, hullWire30, hullWire38, hullWire40, hullWire52]),
  (1367378889, [hullWire2, hullWire4, hullWire13, hullWire17, hullWire25, hullWire30, hullWire38, hullWire58]),
  (1368100040, [hullWire4, hullWire7, hullWire11, hullWire25, hullWire30, hullWire40, hullWire52, hullWire62]),
  (1374327959, [hullWire2, hullWire4, hullWire7, hullWire15, hullWire17, hullWire25, hullWire30, hullWire60]),
  (1380113806, [hullWire4, hullWire8, hullWire11, hullWire17, hullWire25, hullWire30, hullWire44, hullWire52]),
  (1383850464, [hullWire4, hullWire10, hullWire11, hullWire17, hullWire25, hullWire30, hullWire40, hullWire52]),
  (1395715184, [hullWire2, hullWire4, hullWire7, hullWire11, hullWire17, hullWire37, hullWire38, hullWire52]),
  (1427307171, [hullWire0, hullWire2, hullWire4, hullWire7, hullWire11, hullWire17, hullWire38, hullWire58]),
  (1428522724, [hullWire4, hullWire7, hullWire11, hullWire25, hullWire32, hullWire35, hullWire38, hullWire52]),
  (1429086923, [hullWire2, hullWire7, hullWire11, hullWire17, hullWire33, hullWire38, hullWire52, hullWire56]),
  (1430263381, [hullWire2, hullWire4, hullWire7, hullWire11, hullWire26, hullWire30, hullWire44, hullWire52]),
  (1444568211, [hullWire4, hullWire7, hullWire11, hullWire17, hullWire30, hullWire40, hullWire52, hullWire63]),
  (1448162580, [hullWire2, hullWire11, hullWire17, hullWire25, hullWire33, hullWire38, hullWire52, hullWire70]),
  (1448397501, [hullWire2, hullWire4, hullWire13, hullWire26, hullWire30, hullWire38, hullWire52]),
  (1459036937, [hullWire4, hullWire8, hullWire11, hullWire17, hullWire25, hullWire30, hullWire38, hullWire60]),
  (1479042208, [hullWire2, hullWire4, hullWire7, hullWire11, hullWire25, hullWire38, hullWire58, hullWire62]),
  (1493199324, [hullWire2, hullWire7, hullWire11, hullWire17, hullWire26, hullWire33, hullWire38, hullWire52]),
  (1494792632, [hullWire2, hullWire4, hullWire10, hullWire11, hullWire17, hullWire25, hullWire38, hullWire58]),
  (1509186512, [hullWire2, hullWire4, hullWire7, hullWire11, hullWire26, hullWire30, hullWire38, hullWire60]),
  (1547068062, [hullWire4, hullWire7, hullWire11, hullWire17, hullWire25, hullWire36, hullWire40, hullWire52]),
  (1555510379, [hullWire2, hullWire4, hullWire7, hullWire11, hullWire17, hullWire38, hullWire58, hullWire63]),
  (1565644430, [hullWire2, hullWire11, hullWire13, hullWire17, hullWire25, hullWire33, hullWire38, hullWire52]),
  (1578307691, [hullWire4, hullWire8, hullWire11, hullWire17, hullWire25, hullWire30, hullWire40, hullWire52]),
  (1581934314, [hullWire4, hullWire8, hullWire14, hullWire17, hullWire25, hullWire30, hullWire38, hullWire52]),
  (1596892266, [hullWire2, hullWire4, hullWire7, hullWire11, hullWire30, hullWire35, hullWire44, hullWire52]),
  (1603939917, [hullWire2, hullWire4, hullWire11, hullWire17, hullWire36, hullWire38, hullWire52, hullWire70]),
  (1628457266, [hullWire2, hullWire4, hullWire7, hullWire11, hullWire26, hullWire30, hullWire40, hullWire52]),
  (1631410693, [hullWire2, hullWire4, hullWire13, hullWire17, hullWire25, hullWire30, hullWire44, hullWire52]),
  (1633444937, [hullWire2, hullWire4, hullWire7, hullWire11, hullWire17, hullWire44, hullWire58]),
  (1641126472, [hullWire2, hullWire4, hullWire17, hullWire25, hullWire30, hullWire38, hullWire52, hullWire72]),
  (1657772789, [hullWire0, hullWire2, hullWire10, hullWire11, hullWire17, hullWire30, hullWire38, hullWire52]),
  (1675411069, [hullWire2, hullWire7, hullWire11, hullWire25, hullWire30, hullWire41, hullWire43, hullWire52]),
  (1678334557, [hullWire4, hullWire8, hullWire15, hullWire17, hullWire25, hullWire30, hullWire38, hullWire52]),
  (1689249859, [hullWire2, hullWire4, hullWire8, hullWire11, hullWire17, hullWire25, hullWire38, hullWire58]),
  (1699898453, [hullWire4, hullWire7, hullWire11, hullWire17, hullWire25, hullWire40, hullWire52, hullWire58]),
  (1703793819, [hullWire0, hullWire2, hullWire4, hullWire7, hullWire11, hullWire17, hullWire30, hullWire60]),
  (1709507826, [hullWire2, hullWire10, hullWire11, hullWire25, hullWire30, hullWire38, hullWire52, hullWire62]),
  (1710333824, [hullWire2, hullWire4, hullWire13, hullWire17, hullWire25, hullWire30, hullWire38, hullWire60]),
  (1721421767, [hullWire2, hullWire4, hullWire11, hullWire13, hullWire17, hullWire36, hullWire38, hullWire52]),
  (1728484132, [hullWire2, hullWire4, hullWire7, hullWire15, hullWire26, hullWire30, hullWire38, hullWire52]),
  (1755528856, [hullWire2, hullWire4, hullWire7, hullWire11, hullWire25, hullWire30, hullWire60, hullWire62]),
  (1755722188, [hullWire2, hullWire4, hullWire7, hullWire11, hullWire17, hullWire25, hullWire38, hullWire65]),
  (1771279280, [hullWire2, hullWire4, hullWire10, hullWire11, hullWire17, hullWire25, hullWire30, hullWire60]),
  (1785975997, [hullWire2, hullWire10, hullWire11, hullWire17, hullWire30, hullWire38, hullWire52, hullWire63]),
  (1829604578, [hullWire2, hullWire4, hullWire13, hullWire17, hullWire25, hullWire30, hullWire40, hullWire52]),
  (1831997027, [hullWire2, hullWire4, hullWire7, hullWire11, hullWire17, hullWire30, hullWire60, hullWire63]),
  (1851647285, [hullWire4, hullWire7, hullWire11, hullWire12, hullWire17, hullWire30, hullWire44, hullWire52]),
  (1858992991, [hullWire2, hullWire4, hullWire17, hullWire25, hullWire30, hullWire38, hullWire52, hullWire66]),
  (1863873558, [hullWire4, hullWire7, hullWire11, hullWire17, hullWire25, hullWire38, hullWire58, hullWire73]),
  (1863910555, [hullWire2, hullWire10, hullWire11, hullWire17, hullWire30, hullWire44, hullWire52]),
  (1868832863, [hullWire7, hullWire10, hullWire11, hullWire17, hullWire25, hullWire30, hullWire40, hullWire52]),
  (1888475848, [hullWire2, hullWire10, hullWire11, hullWire17, hullWire25, hullWire36, hullWire38, hullWire52]),
  (1905690407, [hullWire2, hullWire11, hullWire16, hullWire17, hullWire25, hullWire30, hullWire38, hullWire52]),
  (1932258084, [hullWire2, hullWire4, hullWire7, hullWire11, hullWire25, hullWire38, hullWire43, hullWire58]),
  (1934496878, [hullWire2, hullWire4, hullWire7, hullWire11, hullWire17, hullWire25, hullWire36, hullWire60]),
  (1965736507, [hullWire2, hullWire4, hullWire8, hullWire11, hullWire17, hullWire25, hullWire30, hullWire60]),
  (1979775031, [hullWire2, hullWire7, hullWire10, hullWire11, hullWire17, hullWire25, hullWire38, hullWire58]),
  (2007800417, [hullWire0, hullWire4, hullWire8, hullWire11, hullWire17, hullWire30, hullWire38, hullWire52]),
  (2041306239, [hullWire2, hullWire10, hullWire11, hullWire17, hullWire25, hullWire38, hullWire52, hullWire58]),
  (2059535454, [hullWire4, hullWire8, hullWire11, hullWire25, hullWire30, hullWire38, hullWire52, hullWire62]),
  (2087327269, [hullWire2, hullWire4, hullWire7, hullWire11, hullWire17, hullWire25, hullWire58, hullWire60]),
  (2094339176, [hullWire10, hullWire11, hullWire17, hullWire25, hullWire30, hullWire38, hullWire52, hullWire73]),
  (2098754022, [hullWire2, hullWire4, hullWire7, hullWire11, hullWire17, hullWire29, hullWire30, hullWire44]),
  (2110312023, [hullWire4, hullWire7, hullWire11, hullWire17, hullWire25, hullWire35, hullWire40, hullWire52]),
  (2125435453, [hullWire2, hullWire4, hullWire10, hullWire11, hullWire26, hullWire30, hullWire38, hullWire52]),
  (2132875714, [hullWire2, hullWire7, hullWire11, hullWire25, hullWire26, hullWire33, hullWire38, hullWire52]),
  (2136003625, [hullWire4, hullWire8, hullWire11, hullWire17, hullWire30, hullWire38, hullWire52, hullWire63]),
  (2138595265, [hullWire4, hullWire7, hullWire11, hullWire17, hullWire30, hullWire40, hullWire44, hullWire52]),
  (2140360206, [hullWire4, hullWire7, hullWire11, hullWire17, hullWire25, hullWire30, hullWire60, hullWire73]),
  (2162723702, [hullWire2, hullWire10, hullWire11, hullWire25, hullWire30, hullWire38, hullWire43, hullWire52]),
  (2183069146, [hullWire2, hullWire4, hullWire7, hullWire11, hullWire17, hullWire30, hullWire44, hullWire58]),
  (2192757544, [hullWire2, hullWire7, hullWire11, hullWire17, hullWire25, hullWire33, hullWire43, hullWire52]),
  (2200289268, [hullWire2, hullWire4, hullWire7, hullWire25, hullWire30, hullWire42, hullWire43, hullWire52]),
  (2216079929, [hullWire2, hullWire4, hullWire7, hullWire17, hullWire30, hullWire44, hullWire52, hullWire67]),
  (2225045603, [hullWire7, hullWire11, hullWire17, hullWire25, hullWire30, hullWire40, hullWire52, hullWire71]),
  (2225115102, [hullWire7, hullWire11, hullWire17, hullWire25, hullWire33, hullWire40, hullWire52]),
  (2238503476, [hullWire4, hullWire8, hullWire11, hullWire17, hullWire25, hullWire36, hullWire38, hullWire52]),
  (2249537433, [hullWire2, hullWire4, hullWire7, hullWire11, hullWire17, hullWire38, hullWire44, hullWire58]),
  (2256261679, [hullWire2, hullWire7, hullWire10, hullWire11, hullWire17, hullWire25, hullWire30, hullWire60]),
  (2259097304, [hullWire0, hullWire2, hullWire4, hullWire13, hullWire17, hullWire30, hullWire38, hullWire52]),
  (2279914778, [hullWire2, hullWire7, hullWire11, hullWire17, hullWire25, hullWire33, hullWire48, hullWire52]),
  (2288653051, [hullWire2, hullWire4, hullWire7, hullWire11, hullWire26, hullWire36, hullWire38, hullWire52]),
  (2290423924, [hullWire2, hullWire4, hullWire7, hullWire11, hullWire17, hullWire30, hullWire46, hullWire52]),
  (2310832341, [hullWire2, hullWire4, hullWire13, hullWire25, hullWire30, hullWire38, hullWire52, hullWire62]),
  (2317792887, [hullWire2, hullWire10, hullWire11, hullWire17, hullWire25, hullWire30, hullWire52, hullWire60]),
  (2319892680, [hullWire2, hullWire4, hullWire8, hullWire11, hullWire26, hullWire30, hullWire38, hullWire52]),
  (2329802659, [hullWire4, hullWire7, hullWire8, hullWire11, hullWire17, hullWire25, hullWire38, hullWire58]),
  (2335987771, [hullWire2, hullWire7, hullWire11, hullWire17, hullWire25, hullWire38, hullWire58, hullWire71]),
  (2348534881, [hullWire2, hullWire4, hullWire7, hullWire11, hullWire17, hullWire36, hullWire43, hullWire52]),
  (2387300512, [hullWire2, hullWire4, hullWire13, hullWire17, hullWire30, hullWire38, hullWire52, hullWire63]),
  (2391333867, [hullWire4, hullWire8, hullWire11, hullWire17, hullWire25, hullWire38, hullWire52, hullWire58]),
  (2401300994, [hullWire7, hullWire11, hullWire15, hullWire17, hullWire25, hullWire30, hullWire40, hullWire52]),
  (2435692115, [hullWire2, hullWire4, hullWire7, hullWire11, hullWire17, hullWire36, hullWire48, hullWire52]),
  (2437868211, [hullWire4, hullWire11, hullWire14, hullWire17, hullWire25, hullWire30, hullWire38, hullWire52]),
  (2441483442, [hullWire2, hullWire4, hullWire7, hullWire11, hullWire26, hullWire38, hullWire52, hullWire58]),
  (2451719809, [hullWire2, hullWire10, hullWire11, hullWire17, hullWire25, hullWire35, hullWire38, hullWire52]),
  (2465235070, [hullWire2, hullWire4, hullWire13, hullWire17, hullWire30, hullWire44, hullWire52]),
  (2470157378, [hullWire4, hullWire7, hullWire13, hullWire17, hullWire25, hullWire30, hullWire40, hullWire52]),
  (2475211179, [hullWire2, hullWire4, hullWire7, hullWire11, hullWire17, hullWire30, hullWire45, hullWire52]),
  (2480003051, [hullWire2, hullWire10, hullWire11, hullWire17, hullWire30, hullWire38, hullWire44, hullWire52]),
  (2489800363, [hullWire2, hullWire4, hullWire13, hullWire17, hullWire25, hullWire36, hullWire38, hullWire52]),
  (2494516379, [hullWire4, hullWire7, hullWire11, hullWire26, hullWire30, hullWire38, hullWire52, hullWire73]),
  (2497740839, [hullWire2, hullWire4, hullWire7, hullWire11, hullWire17, hullWire25, hullWire35, hullWire60]),
  (2512243162, [hullWire2, hullWire7, hullWire11, hullWire15, hullWire17, hullWire25, hullWire38, hullWire58]),
  (2512751330, [hullWire4, hullWire8, hullWire11, hullWire25, hullWire30, hullWire38, hullWire43, hullWire52]),
  (2526024081, [hullWire2, hullWire4, hullWire7, hullWire11, hullWire17, hullWire30, hullWire44, hullWire60]),
  (2536345735, [hullWire2, hullWire4, hullWire7, hullWire11, hullWire17, hullWire25, hullWire30, hullWire64]),
  (2553161958, [hullWire4, hullWire6, hullWire7, hullWire17, hullWire25, hullWire30, hullWire38, hullWire52]),
  (2554259618, [hullWire7, hullWire11, hullWire12, hullWire17, hullWire25, hullWire33, hullWire38, hullWire52]),
  (2560268277, [hullWire8, hullWire10, hullWire11, hullWire17, hullWire25, hullWire30, hullWire38, hullWire52]),
  (2581099546, [hullWire2, hullWire4, hullWire7, hullWire13, hullWire17, hullWire25, hullWire38, hullWire58]),
  (2606289307, [hullWire4, hullWire7, hullWire8, hullWire11, hullWire17, hullWire25, hullWire30, hullWire60]),
  (2610417852, [hullWire2, hullWire7, hullWire10, hullWire11, hullWire26, hullWire30, hullWire38, hullWire52]),
  (2612474419, [hullWire2, hullWire7, hullWire11, hullWire17, hullWire25, hullWire30, hullWire60, hullWire71]),
  (2621034024, [hullWire2, hullWire7, hullWire11, hullWire17, hullWire25, hullWire38, hullWire50, hullWire52]),
  (2642630754, [hullWire2, hullWire4, hullWire13, hullWire17, hullWire25, hullWire38, hullWire52, hullWire58]),
  (2667820515, [hullWire4, hullWire8, hullWire11, hullWire17, hullWire25, hullWire30, hullWire52, hullWire60]),
  (2695663691, [hullWire4, hullWire13, hullWire17, hullWire25, hullWire30, hullWire38, hullWire52, hullWire73]),
  (2710036955, [hullWire4, hullWire7, hullWire11, hullWire12, hullWire17, hullWire36, hullWire38, hullWire52]),
  (2717970090, [hullWire2, hullWire4, hullWire7, hullWire11, hullWire26, hullWire30, hullWire52, hullWire60]),
  (2745321701, [hullWire2, hullWire4, hullWire7, hullWire15, hullWire17, hullWire30, hullWire44, hullWire52]),
  (2764048217, [hullWire2, hullWire4, hullWire13, hullWire25, hullWire30, hullWire38, hullWire43, hullWire52]),
  (2768321255, [hullWire2, hullWire4, hullWire7, hullWire11, hullWire17, hullWire36, hullWire60]),
  (2774739311, [hullWire7, hullWire11, hullWire17, hullWire25, hullWire30, hullWire33, hullWire40, hullWire52]),
  (2788729810, [hullWire2, hullWire7, hullWire11, hullWire15, hullWire17, hullWire25, hullWire30, hullWire60]),
  (2801366355, [hullWire2, hullWire7, hullWire11, hullWire17, hullWire25, hullWire29, hullWire33, hullWire38]),
  (2801747437, [hullWire4, hullWire8, hullWire11, hullWire17, hullWire25, hullWire35, hullWire38, hullWire52]),
  (2811565164, [hullWire2, hullWire10, hullWire13, hullWire17, hullWire25, hullWire30, hullWire38, hullWire52]),
  (2830030679, [hullWire4, hullWire8, hullWire11, hullWire17, hullWire30, hullWire38, hullWire44, hullWire52]),
  (2841207598, [hullWire7, hullWire11, hullWire17, hullWire25, hullWire33, hullWire38, hullWire40, hullWire52]),
  (2851897012, [hullWire2, hullWire4, hullWire7, hullWire11, hullWire26, hullWire35, hullWire38, hullWire52]),
  (2857586194, [hullWire2, hullWire4, hullWire7, hullWire13, hullWire17, hullWire25, hullWire30, hullWire60]),
  (2871025649, [hullWire2, hullWire13, hullWire16, hullWire17, hullWire25, hullWire30, hullWire38, hullWire52]),
  (2885681479, [hullWire2, hullWire7, hullWire11, hullWire17, hullWire25, hullWire33, hullWire38, hullWire58]),
  (2898768858, [hullWire2, hullWire4, hullWire7, hullWire11, hullWire18, hullWire30, hullWire38, hullWire52]),
  (2916481017, [hullWire8, hullWire11, hullWire17, hullWire25, hullWire30, hullWire38, hullWire52, hullWire71]),
  (2918692262, [hullWire2, hullWire7, hullWire17, hullWire25, hullWire33, hullWire38, hullWire52, hullWire67]),
  (2919117402, [hullWire2, hullWire4, hullWire13, hullWire17, hullWire25, hullWire30, hullWire52, hullWire60]),
  (2929161934, [hullWire2, hullWire4, hullWire7, hullWire12, hullWire17, hullWire25, hullWire38, hullWire58]),
  (2930516648, [hullWire4, hullWire7, hullWire11, hullWire17, hullWire30, hullWire36, hullWire40, hullWire52]),
  (2957143692, [hullWire2, hullWire4, hullWire7, hullWire11, hullWire17, hullWire29, hullWire36, hullWire38]),
  (2960445480, [hullWire4, hullWire7, hullWire8, hullWire11, hullWire26, hullWire30, hullWire38, hullWire52]),
  (2966630592, [hullWire2, hullWire7, hullWire11, hullWire26, hullWire30, hullWire38, hullWire52, hullWire71]),
  (2978406437, [hullWire1, hullWire2, hullWire4, hullWire11, hullWire17, hullWire30, hullWire38, hullWire52]),
  (2996984935, [hullWire4, hullWire7, hullWire11, hullWire17, hullWire36, hullWire38, hullWire40, hullWire52]),
  (3041458816, [hullWire2, hullWire4, hullWire7, hullWire11, hullWire17, hullWire36, hullWire38, hullWire58]),
  (3053044324, [hullWire2, hullWire4, hullWire13, hullWire17, hullWire25, hullWire35, hullWire38, hullWire52]),
  (3072327853, [hullWire4, hullWire8, hullWire11, hullWire17, hullWire36, hullWire38, hullWire52]),
  (3074469599, [hullWire2, hullWire4, hullWire7, hullWire17, hullWire36, hullWire38, hullWire52, hullWire67]),
  (3080835051, [hullWire4, hullWire7, hullWire11, hullWire17, hullWire25, hullWire30, hullWire40, hullWire63]),
  (3081327566, [hullWire2, hullWire4, hullWire13, hullWire17, hullWire30, hullWire38, hullWire44, hullWire52]),
  (3092736408, [hullWire8, hullWire11, hullWire15, hullWire17, hullWire25, hullWire30, hullWire38, hullWire52]),
  (3126522598, [hullWire2, hullWire4, hullWire7, hullWire11, hullWire30, hullWire44, hullWire52, hullWire62]),
  (3142273022, [hullWire2, hullWire4, hullWire10, hullWire11, hullWire17, hullWire30, hullWire44, hullWire52]),
  (3142885983, [hullWire2, hullWire7, hullWire11, hullWire15, hullWire26, hullWire30, hullWire38, hullWire52]),
  (3149713283, [hullWire2, hullWire7, hullWire11, hullWire17, hullWire25, hullWire33, hullWire44, hullWire52]),
  (3159627552, [hullWire2, hullWire10, hullWire12, hullWire17, hullWire25, hullWire30, hullWire38, hullWire52]),
  (3161592792, [hullWire4, hullWire8, hullWire13, hullWire17, hullWire25, hullWire30, hullWire38, hullWire52]),
  (3162168127, [hullWire2, hullWire7, hullWire11, hullWire17, hullWire25, hullWire30, hullWire33, hullWire60]),
  (3167777904, [hullWire2, hullWire13, hullWire17, hullWire25, hullWire30, hullWire38, hullWire52, hullWire71]),
  (3170118864, [hullWire2, hullWire4, hullWire7, hullWire11, hullWire17, hullWire30, hullWire44, hullWire64]),
  (3181416700, [hullWire2, hullWire4, hullWire7, hullWire11, hullWire17, hullWire36, hullWire38, hullWire65]),
  (3205648582, [hullWire2, hullWire4, hullWire7, hullWire12, hullWire17, hullWire25, hullWire30, hullWire60]),
  (3211742367, [hullWire2, hullWire4, hullWire7, hullWire13, hullWire26, hullWire30, hullWire38, hullWire52]),
  (3228636414, [hullWire2, hullWire7, hullWire11, hullWire17, hullWire25, hullWire33, hullWire38, hullWire60]),
  (3263019323, [hullWire4, hullWire7, hullWire11, hullWire17, hullWire30, hullWire40, hullWire52, hullWire56]),
  (3271924434, [hullWire2, hullWire10, hullWire11, hullWire17, hullWire30, hullWire36, hullWire38, hullWire52]),
  (3282094980, [hullWire4, hullWire11, hullWire17, hullWire25, hullWire30, hullWire40, hullWire52, hullWire70]),
  (3305490620, [hullWire2, hullWire4, hullWire7, hullWire11, hullWire17, hullWire36, hullWire44, hullWire52]),
  (3317945464, [hullWire2, hullWire4, hullWire7, hullWire11, hullWire17, hullWire30, hullWire36, hullWire60]),
  (3323624740, [hullWire2, hullWire4, hullWire13, hullWire17, hullWire36, hullWire38, hullWire52]),
  (3327131724, [hullWire4, hullWire7, hullWire11, hullWire17, hullWire26, hullWire30, hullWire40, hullWire52]),
  (3332023384, [hullWire2, hullWire4, hullWire13, hullWire17, hullWire22, hullWire25, hullWire30, hullWire38, hullWire52]),
  (3334247091, [hullWire2, hullWire4, hullWire7, hullWire11, hullWire17, hullWire38, hullWire58, hullWire65]),
  (3336730249, [hullWire2, hullWire4, hullWire8, hullWire11, hullWire17, hullWire30, hullWire44, hullWire52]),
  (3344033295, [hullWire2, hullWire13, hullWire15, hullWire17, hullWire25, hullWire30, hullWire38, hullWire52]),
  (3347907168, [hullWire2, hullWire7, hullWire11, hullWire17, hullWire25, hullWire33, hullWire40, hullWire52]),
  (3355968075, [hullWire2, hullWire4, hullWire7, hullWire25, hullWire34, hullWire35, hullWire38, hullWire52]),
  (3373961491, [hullWire2, hullWire4, hullWire7, hullWire11, hullWire17, hullWire38, hullWire56, hullWire58]),
  (3384413751, [hullWire2, hullWire4, hullWire7, hullWire11, hullWire17, hullWire36, hullWire38, hullWire60]),
  (3389408878, [hullWire4, hullWire7, hullWire11, hullWire17, hullWire25, hullWire30, hullWire47, hullWire52]),
  (3393037148, [hullWire2, hullWire4, hullWire11, hullWire17, hullWire25, hullWire38, hullWire58, hullWire70]),
  (3399576830, [hullWire4, hullWire11, hullWire13, hullWire17, hullWire25, hullWire30, hullWire40, hullWire52]),
  (3403203453, [hullWire4, hullWire13, hullWire14, hullWire17, hullWire25, hullWire30, hullWire38, hullWire52]),
  (3418840160, [hullWire2, hullWire4, hullWire7, hullWire11, hullWire30, hullWire37, hullWire38, hullWire52]),
  (3422242837, [hullWire2, hullWire10, hullWire11, hullWire17, hullWire25, hullWire30, hullWire38, hullWire63]),
  (3434765137, [hullWire4, hullWire7, hullWire11, hullWire17, hullWire25, hullWire40, hullWire51, hullWire52]),
  (3438073892, [hullWire2, hullWire4, hullWire7, hullWire11, hullWire17, hullWire26, hullWire38, hullWire58]),
  (3458321011, [hullWire2, hullWire4, hullWire7, hullWire11, hullWire17, hullWire44, hullWire52, hullWire58]),
  (3461086086, [hullWire2, hullWire4, hullWire7, hullWire11, hullWire36, hullWire37, hullWire38, hullWire52]),
  (3466174725, [hullWire8, hullWire11, hullWire17, hullWire25, hullWire30, hullWire33, hullWire38, hullWire52]),
  (3503477569, [hullWire4, hullWire7, hullWire11, hullWire17, hullWire25, hullWire33, hullWire40, hullWire52]),
  (3503684505, [hullWire2, hullWire4, hullWire7, hullWire11, hullWire17, hullWire36, hullWire40, hullWire52]),
  (3510518998, [hullWire2, hullWire4, hullWire11, hullWire13, hullWire17, hullWire25, hullWire38, hullWire58]),
  (3511353948, [hullWire4, hullWire7, hullWire11, hullWire17, hullWire30, hullWire44, hullWire52, hullWire73]),
  (3516324300, [hullWire2, hullWire7, hullWire11, hullWire26, hullWire30, hullWire33, hullWire38, hullWire52]),
  (3551455232, [hullWire2, hullWire4, hullWire7, hullWire11, hullWire25, hullWire35, hullWire43, hullWire52]),
  (3559804755, [hullWire2, hullWire4, hullWire7, hullWire12, hullWire26, hullWire30, hullWire38, hullWire52]),
  (3580123830, [hullWire2, hullWire4, hullWire7, hullWire11, hullWire17, hullWire38, hullWire49, hullWire52]),
  (3603711371, [hullWire2, hullWire4, hullWire7, hullWire15, hullWire17, hullWire36, hullWire38, hullWire52]),
  (3604427109, [hullWire2, hullWire10, hullWire11, hullWire17, hullWire30, hullWire38, hullWire52, hullWire56]),
  (3621952062, [hullWire4, hullWire8, hullWire11, hullWire17, hullWire30, hullWire36, hullWire38, hullWire52]),
  (3627255421, [hullWire2, hullWire7, hullWire10, hullWire11, hullWire17, hullWire30, hullWire44, hullWire52]),
  (3650448139, [hullWire2, hullWire4, hullWire7, hullWire11, hullWire17, hullWire30, hullWire56, hullWire60]),
  (3651970093, [hullWire2, hullWire4, hullWire7, hullWire11, hullWire17, hullWire30, hullWire38, hullWire53]),
  (3668539510, [hullWire2, hullWire10, hullWire11, hullWire17, hullWire26, hullWire30, hullWire38, hullWire52]),
  (3669523796, [hullWire2, hullWire4, hullWire11, hullWire17, hullWire25, hullWire30, hullWire60, hullWire70]),
  (3714560540, [hullWire2, hullWire4, hullWire7, hullWire11, hullWire17, hullWire26, hullWire30, hullWire60]),
  (3717471612, [hullWire2, hullWire13, hullWire17, hullWire25, hullWire30, hullWire33, hullWire38, hullWire52]),
  (3748660698, [hullWire2, hullWire4, hullWire7, hullWire11, hullWire30, hullWire44, hullWire45, hullWire52]),
  (3772270465, [hullWire4, hullWire8, hullWire11, hullWire17, hullWire25, hullWire30, hullWire38, hullWire63]),
  (3776172923, [hullWire2, hullWire10, hullWire11, hullWire17, hullWire25, hullWire38, hullWire51, hullWire52]),
  (3777399894, [hullWire0, hullWire2, hullWire7, hullWire11, hullWire17, hullWire33, hullWire38, hullWire52]),
  (3787005646, [hullWire2, hullWire4, hullWire11, hullWire13, hullWire17, hullWire25, hullWire30, hullWire60]),
  (3822193953, [hullWire2, hullWire4, hullWire7, hullWire11, hullWire17, hullWire25, hullWire51, hullWire60]),
  (3829134931, [hullWire2, hullWire7, hullWire11, hullWire25, hullWire33, hullWire38, hullWire52, hullWire62]),
  (3844885355, [hullWire2, hullWire10, hullWire11, hullWire17, hullWire25, hullWire33, hullWire38, hullWire52]),
  (3857701162, [hullWire2, hullWire4, hullWire7, hullWire11, hullWire26, hullWire37, hullWire38, hullWire52]),
  (3860747418, [hullWire4, hullWire11, hullWire17, hullWire25, hullWire30, hullWire38, hullWire52, hullWire69]),
  (3868734581, [hullWire2, hullWire4, hullWire7, hullWire11, hullWire17, hullWire35, hullWire44, hullWire52]),
  (3873248949, [hullWire2, hullWire4, hullWire13, hullWire17, hullWire30, hullWire36, hullWire38, hullWire52]),
  (3890906385, [hullWire2, hullWire4, hullWire7, hullWire11, hullWire17, hullWire25, hullWire33, hullWire60]),
  (3905603102, [hullWire2, hullWire7, hullWire11, hullWire17, hullWire33, hullWire38, hullWire52, hullWire63]),
  (3954454737, [hullWire4, hullWire8, hullWire11, hullWire17, hullWire30, hullWire38, hullWire52, hullWire56]),
  (3966808114, [hullWire4, hullWire7, hullWire11, hullWire25, hullWire26, hullWire30, hullWire40, hullWire52]),
  (3977283049, [hullWire4, hullWire7, hullWire8, hullWire11, hullWire17, hullWire30, hullWire44, hullWire52]),
  (3983468161, [hullWire2, hullWire7, hullWire11, hullWire17, hullWire30, hullWire44, hullWire52, hullWire71]),
  (3984912268, [hullWire2, hullWire4, hullWire7, hullWire11, hullWire36, hullWire38, hullWire52, hullWire62]),
  (4000662692, [hullWire2, hullWire4, hullWire10, hullWire11, hullWire17, hullWire36, hullWire38, hullWire52]),
  (4018567138, [hullWire4, hullWire8, hullWire11, hullWire17, hullWire26, hullWire30, hullWire38, hullWire52]),
  (4023567352, [hullWire2, hullWire4, hullWire13, hullWire17, hullWire25, hullWire30, hullWire38, hullWire63]),
  (4023679969, [hullWire2, hullWire4, hullWire11, hullWire26, hullWire30, hullWire38, hullWire52, hullWire70]),
  (4039342582, [hullWire2, hullWire8, hullWire11, hullWire17, hullWire25, hullWire33, hullWire38, hullWire52]),
  (4077750282, [hullWire2, hullWire4, hullWire7, hullWire11, hullWire25, hullWire26, hullWire38, hullWire58]),
  (4126200551, [hullWire4, hullWire8, hullWire11, hullWire17, hullWire25, hullWire38, hullWire51, hullWire52]),
  (4133436999, [hullWire4, hullWire7, hullWire11, hullWire25, hullWire30, hullWire35, hullWire40, hullWire52]),
  (4137632112, [hullWire2, hullWire4, hullWire7, hullWire11, hullWire17, hullWire25, hullWire43, hullWire58]),
  (4141161819, [hullWire2, hullWire4, hullWire11, hullWire13, hullWire26, hullWire30, hullWire38, hullWire52]),
  (4159723552, [hullWire2, hullWire7, hullWire11, hullWire15, hullWire17, hullWire30, hullWire44, hullWire52]),
  (4176350126, [hullWire2, hullWire4, hullWire7, hullWire11, hullWire26, hullWire38, hullWire51, hullWire52]),
  (4194912983, [hullWire4, hullWire8, hullWire11, hullWire17, hullWire25, hullWire33, hullWire38, hullWire52]),
  (4195119919, [hullWire2, hullWire4, hullWire8, hullWire11, hullWire17, hullWire36, hullWire38, hullWire52]),
  (4205751624, [hullWire2, hullWire4, hullWire13, hullWire17, hullWire30, hullWire38, hullWire52, hullWire56]),
  (4213966281, [hullWire7, hullWire11, hullWire17, hullWire25, hullWire33, hullWire38, hullWire52, hullWire73]),
  (4224789346, [hullWire2, hullWire4, hullWire7, hullWire11, hullWire17, hullWire25, hullWire48, hullWire58]),
  (4228579936, [hullWire2, hullWire4, hullWire7, hullWire13, hullWire17, hullWire30, hullWire44, hullWire52]),
  (4245062558, [hullWire2, hullWire4, hullWire7, hullWire11, hullWire26, hullWire33, hullWire38, hullWire52]),
  (4269864025, [hullWire2, hullWire4, hullWire13, hullWire17, hullWire26, hullWire30, hullWire38, hullWire52]),
  (4282350807, [hullWire2, hullWire7, hullWire11, hullWire25, hullWire33, hullWire38, hullWire43, hullWire52])]

def bankLayer9 : BankLayer := #[
  (220513945, [hullWire2, hullWire7, hullWire11, hullWire17, hullWire25, hullWire30, hullWire33, hullWire38, hullWire52]),
  (263994400, [hullWire2, hullWire4, hullWire7, hullWire12, hullWire17, hullWire25, hullWire30, hullWire38, hullWire52]),
  (376291282, [hullWire2, hullWire4, hullWire7, hullWire11, hullWire17, hullWire30, hullWire36, hullWire38, hullWire52]),
  (526609685, [hullWire2, hullWire4, hullWire7, hullWire11, hullWire17, hullWire25, hullWire30, hullWire38, hullWire63]),
  (690764410, [hullWire2, hullWire4, hullWire7, hullWire11, hullWire17, hullWire25, hullWire30, hullWire38, hullWire57]),
  (708793957, [hullWire2, hullWire4, hullWire7, hullWire11, hullWire17, hullWire30, hullWire38, hullWire52, hullWire56]),
  (727869614, [hullWire2, hullWire4, hullWire11, hullWire17, hullWire25, hullWire30, hullWire38, hullWire52, hullWire70]),
  (772906358, [hullWire2, hullWire4, hullWire7, hullWire11, hullWire17, hullWire26, hullWire30, hullWire38, hullWire52]),
  (845351464, [hullWire2, hullWire4, hullWire11, hullWire13, hullWire17, hullWire25, hullWire30, hullWire38, hullWire52]),
  (880539771, [hullWire2, hullWire4, hullWire7, hullWire11, hullWire17, hullWire25, hullWire38, hullWire51, hullWire52]),
  (949252203, [hullWire2, hullWire4, hullWire7, hullWire11, hullWire17, hullWire25, hullWire33, hullWire38, hullWire52]),
  (1070779014, [hullWire2, hullWire4, hullWire7, hullWire11, hullWire17, hullWire27, hullWire30, hullWire38, hullWire52]),
  (1276977421, [hullWire2, hullWire4, hullWire7, hullWire17, hullWire25, hullWire30, hullWire34, hullWire38, hullWire52]),
  (1412582748, [hullWire2, hullWire4, hullWire7, hullWire11, hullWire25, hullWire26, hullWire30, hullWire38, hullWire52]),
  (1472464578, [hullWire2, hullWire4, hullWire7, hullWire11, hullWire17, hullWire25, hullWire30, hullWire43, hullWire52]),
  (1504822136, [hullWire4, hullWire7, hullWire11, hullWire17, hullWire25, hullWire30, hullWire40, hullWire52]),
  (1559621812, [hullWire2, hullWire4, hullWire7, hullWire11, hullWire17, hullWire25, hullWire30, hullWire48, hullWire52]),
  (1579211633, [hullWire2, hullWire4, hullWire7, hullWire11, hullWire25, hullWire30, hullWire35, hullWire38, hullWire52]),
  (1615764304, [hullWire2, hullWire4, hullWire7, hullWire11, hullWire17, hullWire25, hullWire38, hullWire58]),
  (1709649897, [hullWire2, hullWire4, hullWire7, hullWire17, hullWire21, hullWire25, hullWire30, hullWire38, hullWire52]),
  (1833966652, [hullWire4, hullWire7, hullWire11, hullWire12, hullWire17, hullWire25, hullWire30, hullWire38, hullWire52]),
  (1846229922, [hullWire2, hullWire10, hullWire11, hullWire17, hullWire25, hullWire30, hullWire38, hullWire52]),
  (1892250952, [hullWire2, hullWire4, hullWire7, hullWire11, hullWire17, hullWire25, hullWire30, hullWire60]),
  (1975009785, [hullWire2, hullWire7, hullWire11, hullWire17, hullWire25, hullWire30, hullWire38, hullWire41, hullWire52]),
  (1989379112, [hullWire4, hullWire7, hullWire11, hullWire17, hullWire19, hullWire25, hullWire30, hullWire38, hullWire52]),
  (2081073389, [hullWire2, hullWire4, hullWire7, hullWire11, hullWire17, hullWire25, hullWire29, hullWire30, hullWire38]),
  (2120914632, [hullWire4, hullWire7, hullWire11, hullWire17, hullWire25, hullWire30, hullWire38, hullWire40, hullWire52]),
  (2165388513, [hullWire2, hullWire4, hullWire7, hullWire11, hullWire17, hullWire25, hullWire30, hullWire38, hullWire58]),
  (2196257550, [hullWire4, hullWire8, hullWire11, hullWire17, hullWire25, hullWire30, hullWire38, hullWire52]),
  (2198399296, [hullWire2, hullWire4, hullWire7, hullWire17, hullWire25, hullWire30, hullWire38, hullWire52, hullWire67]),
  (2246407125, [hullWire2, hullWire4, hullWire7, hullWire11, hullWire26, hullWire30, hullWire38, hullWire52]),
  (2310329314, [hullWire2, hullWire4, hullWire5, hullWire7, hullWire17, hullWire25, hullWire30, hullWire38, hullWire52]),
  (2429420317, [hullWire2, hullWire4, hullWire7, hullWire11, hullWire17, hullWire25, hullWire30, hullWire44, hullWire52]),
  (2447554437, [hullWire2, hullWire4, hullWire13, hullWire17, hullWire25, hullWire30, hullWire38, hullWire52]),
  (2499887984, [hullWire2, hullWire4, hullWire7, hullWire17, hullWire25, hullWire30, hullWire38, hullWire42, hullWire52]),
  (2508343448, [hullWire2, hullWire4, hullWire7, hullWire11, hullWire17, hullWire25, hullWire30, hullWire38, hullWire60]),
  (2621412595, [hullWire2, hullWire4, hullWire7, hullWire11, hullWire17, hullWire25, hullWire30, hullWire38, hullWire54]),
  (2627614202, [hullWire2, hullWire4, hullWire7, hullWire11, hullWire17, hullWire25, hullWire30, hullWire40, hullWire52]),
  (2727641068, [hullWire2, hullWire4, hullWire7, hullWire15, hullWire17, hullWire25, hullWire30, hullWire38, hullWire52]),
  (3057106928, [hullWire0, hullWire2, hullWire4, hullWire7, hullWire11, hullWire17, hullWire30, hullWire38, hullWire52]),
  (3108841965, [hullWire2, hullWire4, hullWire7, hullWire11, hullWire25, hullWire30, hullWire38, hullWire52, hullWire62]),
  (3124592389, [hullWire2, hullWire4, hullWire10, hullWire11, hullWire17, hullWire25, hullWire30, hullWire38, hullWire52]),
  (3185310136, [hullWire2, hullWire4, hullWire7, hullWire11, hullWire17, hullWire30, hullWire38, hullWire52, hullWire63]),
  (3263244694, [hullWire2, hullWire4, hullWire7, hullWire11, hullWire17, hullWire30, hullWire44, hullWire52]),
  (3287809987, [hullWire2, hullWire4, hullWire7, hullWire11, hullWire17, hullWire25, hullWire36, hullWire38, hullWire52]),
  (3319049616, [hullWire2, hullWire4, hullWire8, hullWire11, hullWire17, hullWire25, hullWire30, hullWire38, hullWire52]),
  (3440640378, [hullWire2, hullWire4, hullWire7, hullWire11, hullWire17, hullWire25, hullWire38, hullWire52, hullWire58]),
  (3493673315, [hullWire4, hullWire7, hullWire11, hullWire17, hullWire25, hullWire30, hullWire38, hullWire52, hullWire73]),
  (3562057841, [hullWire2, hullWire4, hullWire7, hullWire11, hullWire25, hullWire30, hullWire38, hullWire43, hullWire52]),
  (3609574788, [hullWire2, hullWire7, hullWire10, hullWire11, hullWire17, hullWire25, hullWire30, hullWire38, hullWire52]),
  (3644499361, [hullWire4, hullWire7, hullWire11, hullWire17, hullWire25, hullWire30, hullWire32, hullWire38, hullWire52]),
  (3717127026, [hullWire2, hullWire4, hullWire7, hullWire11, hullWire17, hullWire25, hullWire30, hullWire52, hullWire60]),
  (3851053948, [hullWire2, hullWire4, hullWire7, hullWire11, hullWire17, hullWire25, hullWire35, hullWire38, hullWire52]),
  (3879337190, [hullWire2, hullWire4, hullWire7, hullWire11, hullWire17, hullWire30, hullWire38, hullWire44, hullWire52]),
  (3882383521, [hullWire2, hullWire7, hullWire11, hullWire17, hullWire20, hullWire25, hullWire30, hullWire38, hullWire52]),
  (3959602416, [hullWire4, hullWire7, hullWire8, hullWire11, hullWire17, hullWire25, hullWire30, hullWire38, hullWire52]),
  (3965787528, [hullWire2, hullWire7, hullWire11, hullWire17, hullWire25, hullWire30, hullWire38, hullWire52, hullWire71]),
  (3965857027, [hullWire2, hullWire7, hullWire11, hullWire17, hullWire25, hullWire33, hullWire38, hullWire52]),
  (4121634364, [hullWire2, hullWire4, hullWire7, hullWire11, hullWire17, hullWire36, hullWire38, hullWire52]),
  (4142042919, [hullWire2, hullWire7, hullWire11, hullWire15, hullWire17, hullWire25, hullWire30, hullWire38, hullWire52]),
  (4210899303, [hullWire2, hullWire4, hullWire7, hullWire13, hullWire17, hullWire25, hullWire30, hullWire38, hullWire52])]

def bankLayer10 : BankLayer := #[
  (3245564061, [hullWire2, hullWire4, hullWire7, hullWire11, hullWire17, hullWire25, hullWire30, hullWire38, hullWire52])]

def checkRoot (l : List ℕ) : Bool :=
  (l == INP2P.take 9) || chk 6 (enc (INP2P.map (fun x => l.contains x))) 10 l

theorem checkedBanks5 : (List.range bankLayer5.size).all (checkBank 3 bankLayer4 bankLayer5) = true := by decide +kernel

theorem correctBanks5 : CorrectLayer 5 bankLayer5 := checkedLayer (emptyLayer 4) checkedBanks5

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem bankBlock6_0 : (((List.range bankLayer6.size).drop 0).take 12).all (checkBank 4 bankLayer5 bankLayer6) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem bankBlock6_1 : (((List.range bankLayer6.size).drop 12).take 12).all (checkBank 4 bankLayer5 bankLayer6) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem bankBlock6_2 : (((List.range bankLayer6.size).drop 24).take 12).all (checkBank 4 bankLayer5 bankLayer6) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem bankBlock6_3 : (((List.range bankLayer6.size).drop 36).take 12).all (checkBank 4 bankLayer5 bankLayer6) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem bankBlock6_4 : (((List.range bankLayer6.size).drop 48).take 12).all (checkBank 4 bankLayer5 bankLayer6) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem bankBlock6_5 : (((List.range bankLayer6.size).drop 60).take 12).all (checkBank 4 bankLayer5 bankLayer6) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem bankBlock6_6 : (((List.range bankLayer6.size).drop 72).take 12).all (checkBank 4 bankLayer5 bankLayer6) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem bankBlock6_7 : (((List.range bankLayer6.size).drop 84).take 12).all (checkBank 4 bankLayer5 bankLayer6) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem bankBlock6_8 : ((List.range bankLayer6.size).drop 96).all (checkBank 4 bankLayer5 bankLayer6) = true := by decide +kernel
theorem checkedBanks6 : (List.range bankLayer6.size).all (checkBank 4 bankLayer5 bankLayer6) = true := by
  apply all_first (List.range bankLayer6.size) (checkBank 4 bankLayer5 bankLayer6) 12 (by simpa using bankBlock6_0)
  apply all_next (List.range bankLayer6.size) (checkBank 4 bankLayer5 bankLayer6) 12 12 bankBlock6_1
  apply all_next (List.range bankLayer6.size) (checkBank 4 bankLayer5 bankLayer6) 24 12 bankBlock6_2
  apply all_next (List.range bankLayer6.size) (checkBank 4 bankLayer5 bankLayer6) 36 12 bankBlock6_3
  apply all_next (List.range bankLayer6.size) (checkBank 4 bankLayer5 bankLayer6) 48 12 bankBlock6_4
  apply all_next (List.range bankLayer6.size) (checkBank 4 bankLayer5 bankLayer6) 60 12 bankBlock6_5
  apply all_next (List.range bankLayer6.size) (checkBank 4 bankLayer5 bankLayer6) 72 12 bankBlock6_6
  apply all_next (List.range bankLayer6.size) (checkBank 4 bankLayer5 bankLayer6) 84 12 bankBlock6_7
  exact bankBlock6_8

theorem correctBanks6 : CorrectLayer 6 bankLayer6 := checkedLayer correctBanks5 checkedBanks6

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem bankBlock7_0 : (((List.range bankLayer7.size).drop 0).take 12).all (checkBank 5 bankLayer6 bankLayer7) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem bankBlock7_1 : (((List.range bankLayer7.size).drop 12).take 12).all (checkBank 5 bankLayer6 bankLayer7) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem bankBlock7_2 : (((List.range bankLayer7.size).drop 24).take 12).all (checkBank 5 bankLayer6 bankLayer7) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem bankBlock7_3 : (((List.range bankLayer7.size).drop 36).take 12).all (checkBank 5 bankLayer6 bankLayer7) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem bankBlock7_4 : (((List.range bankLayer7.size).drop 48).take 12).all (checkBank 5 bankLayer6 bankLayer7) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem bankBlock7_5 : (((List.range bankLayer7.size).drop 60).take 12).all (checkBank 5 bankLayer6 bankLayer7) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem bankBlock7_6 : (((List.range bankLayer7.size).drop 72).take 12).all (checkBank 5 bankLayer6 bankLayer7) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem bankBlock7_7 : (((List.range bankLayer7.size).drop 84).take 12).all (checkBank 5 bankLayer6 bankLayer7) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem bankBlock7_8 : (((List.range bankLayer7.size).drop 96).take 12).all (checkBank 5 bankLayer6 bankLayer7) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem bankBlock7_9 : (((List.range bankLayer7.size).drop 108).take 12).all (checkBank 5 bankLayer6 bankLayer7) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem bankBlock7_10 : (((List.range bankLayer7.size).drop 120).take 12).all (checkBank 5 bankLayer6 bankLayer7) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem bankBlock7_11 : (((List.range bankLayer7.size).drop 132).take 12).all (checkBank 5 bankLayer6 bankLayer7) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem bankBlock7_12 : (((List.range bankLayer7.size).drop 144).take 12).all (checkBank 5 bankLayer6 bankLayer7) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem bankBlock7_13 : (((List.range bankLayer7.size).drop 156).take 12).all (checkBank 5 bankLayer6 bankLayer7) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem bankBlock7_14 : (((List.range bankLayer7.size).drop 168).take 12).all (checkBank 5 bankLayer6 bankLayer7) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem bankBlock7_15 : (((List.range bankLayer7.size).drop 180).take 12).all (checkBank 5 bankLayer6 bankLayer7) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem bankBlock7_16 : (((List.range bankLayer7.size).drop 192).take 12).all (checkBank 5 bankLayer6 bankLayer7) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem bankBlock7_17 : (((List.range bankLayer7.size).drop 204).take 12).all (checkBank 5 bankLayer6 bankLayer7) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem bankBlock7_18 : (((List.range bankLayer7.size).drop 216).take 12).all (checkBank 5 bankLayer6 bankLayer7) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem bankBlock7_19 : (((List.range bankLayer7.size).drop 228).take 12).all (checkBank 5 bankLayer6 bankLayer7) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem bankBlock7_20 : (((List.range bankLayer7.size).drop 240).take 12).all (checkBank 5 bankLayer6 bankLayer7) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem bankBlock7_21 : (((List.range bankLayer7.size).drop 252).take 12).all (checkBank 5 bankLayer6 bankLayer7) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem bankBlock7_22 : (((List.range bankLayer7.size).drop 264).take 12).all (checkBank 5 bankLayer6 bankLayer7) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem bankBlock7_23 : (((List.range bankLayer7.size).drop 276).take 12).all (checkBank 5 bankLayer6 bankLayer7) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem bankBlock7_24 : (((List.range bankLayer7.size).drop 288).take 12).all (checkBank 5 bankLayer6 bankLayer7) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem bankBlock7_25 : (((List.range bankLayer7.size).drop 300).take 12).all (checkBank 5 bankLayer6 bankLayer7) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem bankBlock7_26 : (((List.range bankLayer7.size).drop 312).take 12).all (checkBank 5 bankLayer6 bankLayer7) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem bankBlock7_27 : (((List.range bankLayer7.size).drop 324).take 12).all (checkBank 5 bankLayer6 bankLayer7) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem bankBlock7_28 : (((List.range bankLayer7.size).drop 336).take 12).all (checkBank 5 bankLayer6 bankLayer7) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem bankBlock7_29 : (((List.range bankLayer7.size).drop 348).take 12).all (checkBank 5 bankLayer6 bankLayer7) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem bankBlock7_30 : (((List.range bankLayer7.size).drop 360).take 12).all (checkBank 5 bankLayer6 bankLayer7) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem bankBlock7_31 : (((List.range bankLayer7.size).drop 372).take 12).all (checkBank 5 bankLayer6 bankLayer7) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem bankBlock7_32 : (((List.range bankLayer7.size).drop 384).take 12).all (checkBank 5 bankLayer6 bankLayer7) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem bankBlock7_33 : ((List.range bankLayer7.size).drop 396).all (checkBank 5 bankLayer6 bankLayer7) = true := by decide +kernel
theorem checkedBanks7 : (List.range bankLayer7.size).all (checkBank 5 bankLayer6 bankLayer7) = true := by
  apply all_first (List.range bankLayer7.size) (checkBank 5 bankLayer6 bankLayer7) 12 (by simpa using bankBlock7_0)
  apply all_next (List.range bankLayer7.size) (checkBank 5 bankLayer6 bankLayer7) 12 12 bankBlock7_1
  apply all_next (List.range bankLayer7.size) (checkBank 5 bankLayer6 bankLayer7) 24 12 bankBlock7_2
  apply all_next (List.range bankLayer7.size) (checkBank 5 bankLayer6 bankLayer7) 36 12 bankBlock7_3
  apply all_next (List.range bankLayer7.size) (checkBank 5 bankLayer6 bankLayer7) 48 12 bankBlock7_4
  apply all_next (List.range bankLayer7.size) (checkBank 5 bankLayer6 bankLayer7) 60 12 bankBlock7_5
  apply all_next (List.range bankLayer7.size) (checkBank 5 bankLayer6 bankLayer7) 72 12 bankBlock7_6
  apply all_next (List.range bankLayer7.size) (checkBank 5 bankLayer6 bankLayer7) 84 12 bankBlock7_7
  apply all_next (List.range bankLayer7.size) (checkBank 5 bankLayer6 bankLayer7) 96 12 bankBlock7_8
  apply all_next (List.range bankLayer7.size) (checkBank 5 bankLayer6 bankLayer7) 108 12 bankBlock7_9
  apply all_next (List.range bankLayer7.size) (checkBank 5 bankLayer6 bankLayer7) 120 12 bankBlock7_10
  apply all_next (List.range bankLayer7.size) (checkBank 5 bankLayer6 bankLayer7) 132 12 bankBlock7_11
  apply all_next (List.range bankLayer7.size) (checkBank 5 bankLayer6 bankLayer7) 144 12 bankBlock7_12
  apply all_next (List.range bankLayer7.size) (checkBank 5 bankLayer6 bankLayer7) 156 12 bankBlock7_13
  apply all_next (List.range bankLayer7.size) (checkBank 5 bankLayer6 bankLayer7) 168 12 bankBlock7_14
  apply all_next (List.range bankLayer7.size) (checkBank 5 bankLayer6 bankLayer7) 180 12 bankBlock7_15
  apply all_next (List.range bankLayer7.size) (checkBank 5 bankLayer6 bankLayer7) 192 12 bankBlock7_16
  apply all_next (List.range bankLayer7.size) (checkBank 5 bankLayer6 bankLayer7) 204 12 bankBlock7_17
  apply all_next (List.range bankLayer7.size) (checkBank 5 bankLayer6 bankLayer7) 216 12 bankBlock7_18
  apply all_next (List.range bankLayer7.size) (checkBank 5 bankLayer6 bankLayer7) 228 12 bankBlock7_19
  apply all_next (List.range bankLayer7.size) (checkBank 5 bankLayer6 bankLayer7) 240 12 bankBlock7_20
  apply all_next (List.range bankLayer7.size) (checkBank 5 bankLayer6 bankLayer7) 252 12 bankBlock7_21
  apply all_next (List.range bankLayer7.size) (checkBank 5 bankLayer6 bankLayer7) 264 12 bankBlock7_22
  apply all_next (List.range bankLayer7.size) (checkBank 5 bankLayer6 bankLayer7) 276 12 bankBlock7_23
  apply all_next (List.range bankLayer7.size) (checkBank 5 bankLayer6 bankLayer7) 288 12 bankBlock7_24
  apply all_next (List.range bankLayer7.size) (checkBank 5 bankLayer6 bankLayer7) 300 12 bankBlock7_25
  apply all_next (List.range bankLayer7.size) (checkBank 5 bankLayer6 bankLayer7) 312 12 bankBlock7_26
  apply all_next (List.range bankLayer7.size) (checkBank 5 bankLayer6 bankLayer7) 324 12 bankBlock7_27
  apply all_next (List.range bankLayer7.size) (checkBank 5 bankLayer6 bankLayer7) 336 12 bankBlock7_28
  apply all_next (List.range bankLayer7.size) (checkBank 5 bankLayer6 bankLayer7) 348 12 bankBlock7_29
  apply all_next (List.range bankLayer7.size) (checkBank 5 bankLayer6 bankLayer7) 360 12 bankBlock7_30
  apply all_next (List.range bankLayer7.size) (checkBank 5 bankLayer6 bankLayer7) 372 12 bankBlock7_31
  apply all_next (List.range bankLayer7.size) (checkBank 5 bankLayer6 bankLayer7) 384 12 bankBlock7_32
  exact bankBlock7_33

theorem correctBanks7 : CorrectLayer 7 bankLayer7 := checkedLayer correctBanks6 checkedBanks7

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem bankBlock8_0 : (((List.range bankLayer8.size).drop 0).take 12).all (checkBank 6 bankLayer7 bankLayer8) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem bankBlock8_1 : (((List.range bankLayer8.size).drop 12).take 12).all (checkBank 6 bankLayer7 bankLayer8) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem bankBlock8_2 : (((List.range bankLayer8.size).drop 24).take 12).all (checkBank 6 bankLayer7 bankLayer8) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem bankBlock8_3 : (((List.range bankLayer8.size).drop 36).take 12).all (checkBank 6 bankLayer7 bankLayer8) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem bankBlock8_4 : (((List.range bankLayer8.size).drop 48).take 12).all (checkBank 6 bankLayer7 bankLayer8) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem bankBlock8_5 : (((List.range bankLayer8.size).drop 60).take 12).all (checkBank 6 bankLayer7 bankLayer8) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem bankBlock8_6 : (((List.range bankLayer8.size).drop 72).take 12).all (checkBank 6 bankLayer7 bankLayer8) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem bankBlock8_7 : (((List.range bankLayer8.size).drop 84).take 12).all (checkBank 6 bankLayer7 bankLayer8) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem bankBlock8_8 : (((List.range bankLayer8.size).drop 96).take 12).all (checkBank 6 bankLayer7 bankLayer8) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem bankBlock8_9 : (((List.range bankLayer8.size).drop 108).take 12).all (checkBank 6 bankLayer7 bankLayer8) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem bankBlock8_10 : (((List.range bankLayer8.size).drop 120).take 12).all (checkBank 6 bankLayer7 bankLayer8) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem bankBlock8_11 : (((List.range bankLayer8.size).drop 132).take 12).all (checkBank 6 bankLayer7 bankLayer8) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem bankBlock8_12 : (((List.range bankLayer8.size).drop 144).take 12).all (checkBank 6 bankLayer7 bankLayer8) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem bankBlock8_13 : (((List.range bankLayer8.size).drop 156).take 12).all (checkBank 6 bankLayer7 bankLayer8) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem bankBlock8_14 : (((List.range bankLayer8.size).drop 168).take 12).all (checkBank 6 bankLayer7 bankLayer8) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem bankBlock8_15 : (((List.range bankLayer8.size).drop 180).take 12).all (checkBank 6 bankLayer7 bankLayer8) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem bankBlock8_16 : (((List.range bankLayer8.size).drop 192).take 12).all (checkBank 6 bankLayer7 bankLayer8) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem bankBlock8_17 : (((List.range bankLayer8.size).drop 204).take 12).all (checkBank 6 bankLayer7 bankLayer8) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem bankBlock8_18 : (((List.range bankLayer8.size).drop 216).take 12).all (checkBank 6 bankLayer7 bankLayer8) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem bankBlock8_19 : (((List.range bankLayer8.size).drop 228).take 12).all (checkBank 6 bankLayer7 bankLayer8) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem bankBlock8_20 : (((List.range bankLayer8.size).drop 240).take 12).all (checkBank 6 bankLayer7 bankLayer8) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem bankBlock8_21 : (((List.range bankLayer8.size).drop 252).take 12).all (checkBank 6 bankLayer7 bankLayer8) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem bankBlock8_22 : (((List.range bankLayer8.size).drop 264).take 12).all (checkBank 6 bankLayer7 bankLayer8) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem bankBlock8_23 : (((List.range bankLayer8.size).drop 276).take 12).all (checkBank 6 bankLayer7 bankLayer8) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem bankBlock8_24 : (((List.range bankLayer8.size).drop 288).take 12).all (checkBank 6 bankLayer7 bankLayer8) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem bankBlock8_25 : (((List.range bankLayer8.size).drop 300).take 12).all (checkBank 6 bankLayer7 bankLayer8) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem bankBlock8_26 : (((List.range bankLayer8.size).drop 312).take 12).all (checkBank 6 bankLayer7 bankLayer8) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem bankBlock8_27 : (((List.range bankLayer8.size).drop 324).take 12).all (checkBank 6 bankLayer7 bankLayer8) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem bankBlock8_28 : ((List.range bankLayer8.size).drop 336).all (checkBank 6 bankLayer7 bankLayer8) = true := by decide +kernel
theorem checkedBanks8 : (List.range bankLayer8.size).all (checkBank 6 bankLayer7 bankLayer8) = true := by
  apply all_first (List.range bankLayer8.size) (checkBank 6 bankLayer7 bankLayer8) 12 (by simpa using bankBlock8_0)
  apply all_next (List.range bankLayer8.size) (checkBank 6 bankLayer7 bankLayer8) 12 12 bankBlock8_1
  apply all_next (List.range bankLayer8.size) (checkBank 6 bankLayer7 bankLayer8) 24 12 bankBlock8_2
  apply all_next (List.range bankLayer8.size) (checkBank 6 bankLayer7 bankLayer8) 36 12 bankBlock8_3
  apply all_next (List.range bankLayer8.size) (checkBank 6 bankLayer7 bankLayer8) 48 12 bankBlock8_4
  apply all_next (List.range bankLayer8.size) (checkBank 6 bankLayer7 bankLayer8) 60 12 bankBlock8_5
  apply all_next (List.range bankLayer8.size) (checkBank 6 bankLayer7 bankLayer8) 72 12 bankBlock8_6
  apply all_next (List.range bankLayer8.size) (checkBank 6 bankLayer7 bankLayer8) 84 12 bankBlock8_7
  apply all_next (List.range bankLayer8.size) (checkBank 6 bankLayer7 bankLayer8) 96 12 bankBlock8_8
  apply all_next (List.range bankLayer8.size) (checkBank 6 bankLayer7 bankLayer8) 108 12 bankBlock8_9
  apply all_next (List.range bankLayer8.size) (checkBank 6 bankLayer7 bankLayer8) 120 12 bankBlock8_10
  apply all_next (List.range bankLayer8.size) (checkBank 6 bankLayer7 bankLayer8) 132 12 bankBlock8_11
  apply all_next (List.range bankLayer8.size) (checkBank 6 bankLayer7 bankLayer8) 144 12 bankBlock8_12
  apply all_next (List.range bankLayer8.size) (checkBank 6 bankLayer7 bankLayer8) 156 12 bankBlock8_13
  apply all_next (List.range bankLayer8.size) (checkBank 6 bankLayer7 bankLayer8) 168 12 bankBlock8_14
  apply all_next (List.range bankLayer8.size) (checkBank 6 bankLayer7 bankLayer8) 180 12 bankBlock8_15
  apply all_next (List.range bankLayer8.size) (checkBank 6 bankLayer7 bankLayer8) 192 12 bankBlock8_16
  apply all_next (List.range bankLayer8.size) (checkBank 6 bankLayer7 bankLayer8) 204 12 bankBlock8_17
  apply all_next (List.range bankLayer8.size) (checkBank 6 bankLayer7 bankLayer8) 216 12 bankBlock8_18
  apply all_next (List.range bankLayer8.size) (checkBank 6 bankLayer7 bankLayer8) 228 12 bankBlock8_19
  apply all_next (List.range bankLayer8.size) (checkBank 6 bankLayer7 bankLayer8) 240 12 bankBlock8_20
  apply all_next (List.range bankLayer8.size) (checkBank 6 bankLayer7 bankLayer8) 252 12 bankBlock8_21
  apply all_next (List.range bankLayer8.size) (checkBank 6 bankLayer7 bankLayer8) 264 12 bankBlock8_22
  apply all_next (List.range bankLayer8.size) (checkBank 6 bankLayer7 bankLayer8) 276 12 bankBlock8_23
  apply all_next (List.range bankLayer8.size) (checkBank 6 bankLayer7 bankLayer8) 288 12 bankBlock8_24
  apply all_next (List.range bankLayer8.size) (checkBank 6 bankLayer7 bankLayer8) 300 12 bankBlock8_25
  apply all_next (List.range bankLayer8.size) (checkBank 6 bankLayer7 bankLayer8) 312 12 bankBlock8_26
  apply all_next (List.range bankLayer8.size) (checkBank 6 bankLayer7 bankLayer8) 324 12 bankBlock8_27
  exact bankBlock8_28

theorem correctBanks8 : CorrectLayer 8 bankLayer8 := checkedLayer correctBanks7 checkedBanks8

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem bankBlock9_0 : (((List.range bankLayer9.size).drop 0).take 12).all (checkBank 7 bankLayer8 bankLayer9) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem bankBlock9_1 : (((List.range bankLayer9.size).drop 12).take 12).all (checkBank 7 bankLayer8 bankLayer9) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem bankBlock9_2 : (((List.range bankLayer9.size).drop 24).take 12).all (checkBank 7 bankLayer8 bankLayer9) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem bankBlock9_3 : (((List.range bankLayer9.size).drop 36).take 12).all (checkBank 7 bankLayer8 bankLayer9) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem bankBlock9_4 : (((List.range bankLayer9.size).drop 48).take 12).all (checkBank 7 bankLayer8 bankLayer9) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem bankBlock9_5 : ((List.range bankLayer9.size).drop 60).all (checkBank 7 bankLayer8 bankLayer9) = true := by decide +kernel
theorem checkedBanks9 : (List.range bankLayer9.size).all (checkBank 7 bankLayer8 bankLayer9) = true := by
  apply all_first (List.range bankLayer9.size) (checkBank 7 bankLayer8 bankLayer9) 12 (by simpa using bankBlock9_0)
  apply all_next (List.range bankLayer9.size) (checkBank 7 bankLayer8 bankLayer9) 12 12 bankBlock9_1
  apply all_next (List.range bankLayer9.size) (checkBank 7 bankLayer8 bankLayer9) 24 12 bankBlock9_2
  apply all_next (List.range bankLayer9.size) (checkBank 7 bankLayer8 bankLayer9) 36 12 bankBlock9_3
  apply all_next (List.range bankLayer9.size) (checkBank 7 bankLayer8 bankLayer9) 48 12 bankBlock9_4
  exact bankBlock9_5

theorem correctBanks9 : CorrectLayer 9 bankLayer9 := checkedLayer correctBanks8 checkedBanks9

theorem checkedBanks10 : (List.range bankLayer10.size).all (checkBank 8 bankLayer9 bankLayer10) = true := by decide +kernel

theorem correctBanks10 : CorrectLayer 10 bankLayer10 := checkedLayer correctBanks9 checkedBanks10


set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem group0 : ((ROOTS.drop 0).take 1).all checkRoot = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem group1 : ((ROOTS.drop 1).take 2).all checkRoot = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem group2 : ((ROOTS.drop 3).take 2).all checkRoot = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem group3 : ((ROOTS.drop 5).take 1).all checkRoot = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem group4 : ((ROOTS.drop 6).take 9).all checkRoot = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem group5 : ((ROOTS.drop 15).take 8).all checkRoot = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem group6 : ((ROOTS.drop 23).take 6).all checkRoot = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem group7 : ((ROOTS.drop 29).take 3).all checkRoot = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem group8 : ((ROOTS.drop 32).take 2).all checkRoot = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem group9 : ((ROOTS.drop 34).take 1).all checkRoot = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem group10 : (ROOTS.drop 35).all checkRoot = true := by decide +kernel

theorem roots_checked : ROOTS.all checkRoot = true := by
  apply all_first ROOTS checkRoot 1 (by simpa using group0)
  apply all_next ROOTS checkRoot 1 2 group1
  apply all_next ROOTS checkRoot 3 2 group2
  apply all_next ROOTS checkRoot 5 1 group3
  apply all_next ROOTS checkRoot 6 9 group4
  apply all_next ROOTS checkRoot 15 8 group5
  apply all_next ROOTS checkRoot 23 6 group6
  apply all_next ROOTS checkRoot 29 3 group7
  apply all_next ROOTS checkRoot 32 2 group8
  apply all_next ROOTS checkRoot 34 1 group9
  exact group10

theorem roots_no_live (l : List ℕ) (hl : l ∈ ROOTS) (hn : l.Nodup)
    (h : live bopP uopP M60 10 l.toFinset) : False :=
  by
    have checked := List.all_eq_true.mp roots_checked l hl
    by_cases eqBank : l = INP2P.take 9
    · have same : (INP2P.take 9).toFinset = (bankAt bankLayer10 0).toFinset := by decide +kernel
      have nd : (bankAt bankLayer10 0).Nodup := by decide +kernel
      exact correctBanks10 0 (by decide) nd (by simpa only [eqBank, same] using h)
    · exact chk_sound _ _ _ l hn (by simpa [checkRoot, eqBank] using checked) h

theorem refute_core (C : Circuit) (hF : ∀ g ∈ C.gates, okGateN g) (hs : C.size ≤ 10)
    (hrep : PEqualNP.Represents.Represents (fun u v : Fin 5 => (9706659 : ℕ).testBit (5 * u.val + v.val)) C) : False := by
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
  have hlive' : live bopP uopP M60 10 l.toFinset := hl_fs ▸ hlive
  have hcard : l.length ≤ 10 + 1 := by rw [← List.toFinset_card_of_nodup hl_nd]; exact live_card hlive'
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
      · cases hlen : Nat.beq l.length (10 + 1)
        · simp only [Bool.not_false, Bool.and_self]; exact ncuts1_of_live hlive'
        · simp only [Bool.not_true, Bool.and_false]; exact ncuts0_of_live hl_nd hlive' (Or.inr (Nat.beq_eq.mp hlen))
    · split_ifs with h
      · exact disjPair_of_live hl_nd hlive' h.2
      · rfl
  have hl_root : l ∈ ROOTS := List.mem_filter.mpr ⟨hl_sub, hok⟩
  exact roots_no_live l hl_root hl_nd hlive'

end CircP
def wit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.or, [2, 1]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [7, 10]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [3]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [5, 12]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [2, 0]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [6, 14]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [4, 3]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [8, 16]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [13, 11]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [18, 17]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [19, 15]⟩], 20⟩

theorem wit_basis : PEqualNP.MetaComplexity.FanInTwo wit := by
  intro g hg
  simp only [wit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem wit_back : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 wit := by
  unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack PEqualNP.MetaComplexity.NestedCover.gateAt
  decide +kernel

theorem wit_size : wit.size ≤ 11 := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem wit_rep : PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9706659 (5 * i.val + j.val)) wit := by
  unfold PEqualNP.Represents.Represents
  decide +kernel

theorem no_smaller : ¬ (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9706659 (5 * i.val + j.val)) C) := by
  rintro ⟨C, hC, _, hs, hrep⟩
  exact PEqualNP.Outside.V_meta_123648__k11.refute_core C (fun g hg => ⟨(hC g hg).1, (hC g hg).2, by simp [PEqualNP.Outside.V_meta_123648__k11.NT]⟩) hs hrep

end PEqualNP.Outside.V_meta_123648__k11

theorem PEqualNP.Outside.V_meta_123648__k11 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9706659 (5 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C →
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9706659 (5 * i.val + j.val)) C →
  11 ≤ C.size) :=
  ⟨⟨PEqualNP.Outside.V_meta_123648__k11.wit, PEqualNP.Outside.V_meta_123648__k11.wit_basis, PEqualNP.Outside.V_meta_123648__k11.wit_back, PEqualNP.Outside.V_meta_123648__k11.wit_size, PEqualNP.Outside.V_meta_123648__k11.wit_rep⟩,
    fun C h1 h2 h3 => Nat.succ_le_of_lt (Nat.lt_of_not_le fun h => PEqualNP.Outside.V_meta_123648__k11.no_smaller ⟨C, h1, h2, h, h3⟩)⟩
