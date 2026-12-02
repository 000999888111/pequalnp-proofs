import PEqualNP.Defs

-- Modified the Apache-2.0 signed-circuit verifier from V_meta_124058__k9 and the restriction proof from V_meta_123955__k11 and the quotient verifier from V_meta_123931__k12 for table 30268909. The sampled-bank encoding adapts V_meta_123964__k12 to an 18-by-18 grid. The upper circuit covers the seven zero cells.

namespace PEqualNP.Outside.V_meta_124084__k12

def bigNat_0 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0xf) 64) 0xffffffffffffffff) 64) 0xffffffffffffffff) 64) 0xffffffffffffffff) 64) 0xffffffffffffffff) 64) 0xffffffffffffffff
def bigNat_1 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x10) 64) 0x0) 64) 0x0) 64) 0x0) 64) 0x0) 64) 0x0
def bigNat_2 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0xff) 64) 0xffffffffffffffff) 64) 0xffffffffffffffff) 64) 0xffffffffffffffff) 64) 0xffffffffffffffff) 64) 0xffffffffffffffff) 64) 0xffffffffffffffff) 64) 0xffffffffffffffff) 64) 0xffffffffffffffff) 64) 0xffffffffffffffff) 64) 0xffffffffffffffff
def bigNat_3 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0xff) 64) 0xffffffffffffffff) 64) 0xffffffffffffffff) 64) 0xffffffffffffffff) 64) 0xffffffffffffffff) 64) 0xfffffffffffffff0) 64) 0x0) 64) 0x0) 64) 0x0) 64) 0x0) 64) 0x0
def bigNat_4 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0xc00030000c0003) 64) 0xc00030000c00) 64) 0x30000c00030000c) 64) 0x30000c0003000) 64) 0xc00030000c00030) 64) 0x0) 64) 0x0) 64) 0x0) 64) 0x0) 64) 0x3fffffffffffff
def bigNat_5 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x100004000100004) 64) 0x1000040001000) 64) 0x400010000400010) 64) 0x4000100004000) 64) 0x1000040001000040) 64) 0x0) 64) 0x0) 64) 0x0) 64) 0x3fffffffffffffff) 64) 0xffc0000000000000
def bigNat_6 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x200008000200008) 64) 0x2000080002000) 64) 0x800020000800020) 64) 0x8000200008000) 64) 0x2000080002000080) 64) 0x0) 64) 0x3f) 64) 0xffffffffffffffff) 64) 0xc000000000000000) 64) 0x0
def bigNat_7 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x400010000400010) 64) 0x4000100004000) 64) 0x1000040001000040) 64) 0x10000400010000) 64) 0x4000100004000100) 64) 0x3fff) 64) 0xffffffffffffffc0) 64) 0x0) 64) 0x0) 64) 0x0
def bigNat_8 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0xff) 64) 0xf83ffe0fff83ffe0) 64) 0xfff83ffe0fff83ff) 64) 0xe0fff83ffe0fff83) 64) 0xffe0fff83ffe0fff) 64) 0x83ffe0fff83ffe0f) 64) 0xffffffffffffc000) 64) 0x0) 64) 0x0) 64) 0x0) 64) 0x0
def bigNat_9 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x800020000800020) 64) 0x8000200008000) 64) 0x2000080002000080) 64) 0x20000800020000) 64) 0x8000200008000200) 64) 0x0) 64) 0xffffc0) 64) 0xffff) 64) 0xc0000000000000ff) 64) 0xffc000000003ffff
def bigNat_10 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0xff) 64) 0xf07ffc1fff07ffc1) 64) 0xfff07ffc1fff07ff) 64) 0xc1fff07ffc1fff07) 64) 0xffc1fff07ffc1fff) 64) 0x7ffc1fff07ffc10) 64) 0x0) 64) 0x3ffff000000) 64) 0x3ffff0000) 64) 0x3ffff00) 64) 0x0
def bigNat_11 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x400010000400010) 64) 0x4000100004000) 64) 0x1000040001000040) 64) 0x10000400010000) 64) 0x4000100004000100) 64) 0xffffc000) 64) 0x0) 64) 0xffffc00000000) 64) 0xffffc000000) 64) 0xffffc0000
def bigNat_12 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x200008000200008) 64) 0x2000080002000) 64) 0x800020000800020) 64) 0x8000200008000) 64) 0x2000080002000080) 64) 0x3ffff00000000) 64) 0xffffc0000000000) 64) 0x0) 64) 0x3ffff00000000000) 64) 0x3ffff000000000
def bigNat_13 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x180006000180006) 64) 0x1800060001800) 64) 0x600018000600018) 64) 0x6000180006000) 64) 0x180006000180006f) 64) 0xfffc000000003fff) 64) 0xf00000000000003f) 64) 0xfff0000000000000) 64) 0x0) 64) 0x0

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

def P : ℕ := 324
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

def rows2P : List (Fin 5 × Fin 5) := [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,2),(0,2),(0,2),(0,2),(0,2),(0,2),(0,2),(0,2),(0,2),(0,2),(0,2),(0,2),(0,2),(0,2),(0,2),(0,2),(0,2),(0,2),(0,3),(0,3),(0,3),(0,3),(0,3),(0,3),(0,3),(0,3),(0,3),(0,3),(0,3),(0,3),(0,3),(0,3),(0,3),(0,3),(0,3),(0,3),(1,0),(1,0),(1,0),(1,0),(1,0),(1,0),(1,0),(1,0),(1,0),(1,0),(1,0),(1,0),(1,0),(1,0),(1,0),(1,0),(1,0),(1,0),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,2),(1,2),(1,2),(1,2),(1,2),(1,2),(1,2),(1,2),(1,2),(1,2),(1,2),(1,2),(1,2),(1,2),(1,2),(1,2),(1,2),(1,2),(1,3),(1,3),(1,3),(1,3),(1,3),(1,3),(1,3),(1,3),(1,3),(1,3),(1,3),(1,3),(1,3),(1,3),(1,3),(1,3),(1,3),(1,3),(2,0),(2,0),(2,0),(2,0),(2,0),(2,0),(2,0),(2,0),(2,0),(2,0),(2,0),(2,0),(2,0),(2,0),(2,0),(2,0),(2,0),(2,0),(2,1),(2,1),(2,1),(2,1),(2,1),(2,1),(2,1),(2,1),(2,1),(2,1),(2,1),(2,1),(2,1),(2,1),(2,1),(2,1),(2,1),(2,1),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2),(2,4),(2,4),(2,4),(2,4),(2,4),(2,4),(2,4),(2,4),(2,4),(2,4),(2,4),(2,4),(2,4),(2,4),(2,4),(2,4),(2,4),(2,4),(3,0),(3,0),(3,0),(3,0),(3,0),(3,0),(3,0),(3,0),(3,0),(3,0),(3,0),(3,0),(3,0),(3,0),(3,0),(3,0),(3,0),(3,0),(3,1),(3,1),(3,1),(3,1),(3,1),(3,1),(3,1),(3,1),(3,1),(3,1),(3,1),(3,1),(3,1),(3,1),(3,1),(3,1),(3,1),(3,1),(3,3),(3,3),(3,3),(3,3),(3,3),(3,3),(3,3),(3,3),(3,3),(3,3),(3,3),(3,3),(3,3),(3,3),(3,3),(3,3),(3,3),(3,3),(3,4),(3,4),(3,4),(3,4),(3,4),(3,4),(3,4),(3,4),(3,4),(3,4),(3,4),(3,4),(3,4),(3,4),(3,4),(3,4),(3,4),(3,4),(4,2),(4,2),(4,2),(4,2),(4,2),(4,2),(4,2),(4,2),(4,2),(4,2),(4,2),(4,2),(4,2),(4,2),(4,2),(4,2),(4,2),(4,2),(4,3),(4,3),(4,3),(4,3),(4,3),(4,3),(4,3),(4,3),(4,3),(4,3),(4,3),(4,3),(4,3),(4,3),(4,3),(4,3),(4,3),(4,3),(4,4),(4,4),(4,4),(4,4),(4,4),(4,4),(4,4),(4,4),(4,4),(4,4),(4,4),(4,4),(4,4),(4,4),(4,4),(4,4),(4,4),(4,4),(0,1),(0,4),(1,4),(2,3),(3,2),(4,0),(4,1),(4,1),(4,1),(4,1),(4,1),(4,1),(4,1),(4,1),(4,1),(4,1),(4,1),(4,1),(0,1),(0,4),(1,4),(2,3),(3,2),(4,0),(4,1),(4,1),(4,1),(4,1),(4,1),(4,1),(4,1),(4,1),(4,1),(4,1),(4,1),(4,1),(0,1),(0,4),(1,4),(2,3),(3,2),(4,0),(4,1),(4,1),(4,1),(4,1),(4,1),(4,1),(4,1),(4,1),(4,1),(4,1),(4,1),(4,1),(0,1),(0,4),(1,4),(2,3),(3,2),(4,0),(4,1),(4,1),(4,1),(4,1),(4,1),(4,1),(4,1),(4,1),(4,1),(4,1),(4,1),(4,1),(0,1),(0,4),(1,4),(2,3),(3,2),(4,0),(4,1),(4,1),(4,1),(4,1),(4,1),(4,1),(4,1),(4,1),(4,1),(4,1),(4,1),(4,1),(0,1),(0,4),(1,4),(2,3),(3,2),(4,0),(4,1),(4,1),(4,1),(4,1),(4,1),(4,1),(4,1),(4,1),(4,1),(4,1),(4,1),(4,1),(0,1),(0,4),(1,4),(2,3),(3,2),(4,0),(4,1),(4,1),(4,1),(4,1),(4,1),(4,1),(4,1),(4,1),(4,1),(4,1),(4,1),(4,1),(0,1),(0,4),(1,4),(2,3),(3,2),(4,0),(4,1),(4,1),(4,1),(4,1),(4,1),(4,1),(4,1),(4,1),(4,1),(4,1),(4,1),(4,1),(0,1),(0,4),(1,4),(2,3),(3,2),(4,0),(4,1),(4,1),(4,1),(4,1),(4,1),(4,1),(4,1),(4,1),(4,1),(4,1),(4,1),(4,1),(0,1),(0,4),(1,4),(2,3),(3,2),(4,0),(4,1),(4,1),(4,1),(4,1),(4,1),(4,1),(4,1),(4,1),(4,1),(4,1),(4,1),(4,1),(0,1),(0,4),(1,4),(2,3),(3,2),(4,0),(4,1),(4,1),(4,1),(4,1),(4,1),(4,1),(4,1),(4,1),(4,1),(4,1),(4,1),(4,1),(0,1),(0,4),(1,4),(2,3),(3,2),(4,0),(4,1),(4,1),(4,1),(4,1),(4,1),(4,1),(4,1),(4,1),(4,1),(4,1),(4,1),(4,1),(0,1),(0,4),(1,4),(2,3),(3,2),(4,0),(4,1),(4,1),(4,1),(4,1),(4,1),(4,1),(4,1),(4,1),(4,1),(4,1),(4,1),(4,1),(0,1),(0,4),(1,4),(2,3),(3,2),(4,0),(4,1),(4,1),(4,1),(4,1),(4,1),(4,1),(4,1),(4,1),(4,1),(4,1),(4,1),(4,1),(0,1),(0,4),(1,4),(2,3),(3,2),(4,0),(4,1),(4,1),(4,1),(4,1),(4,1),(4,1),(4,1),(4,1),(4,1),(4,1),(4,1),(4,1),(0,1),(0,4),(1,4),(2,3),(3,2),(4,0),(4,1),(4,1),(4,1),(4,1),(4,1),(4,1),(4,1),(4,1),(4,1),(4,1),(4,1),(4,1),(0,1),(0,4),(1,4),(2,3),(3,2),(4,0),(4,1),(4,1),(4,1),(4,1),(4,1),(4,1),(4,1),(4,1),(4,1),(4,1),(4,1),(4,1),(0,1),(0,4),(1,4),(2,3),(3,2),(4,0),(4,1),(4,1),(4,1),(4,1),(4,1),(4,1),(4,1),(4,1),(4,1),(4,1),(4,1),(4,1)]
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
  !l.isEmpty && Nat.ble l.length (11 + 1) &&
    Nat.beq (ncuts (NT && !Nat.beq l.length (11 + 1)) l) M60 &&
    (if NT && Nat.beq l.length 11 then disjPair l else true)
def ROOTS : List (List ℕ) := INP2P.sublists.filter okRoot

lemma hX2P_len : X2P.length = 2 * P := by decide +kernel
lemma hX2P_wlen : ∀ w ∈ X2P, w.length = 10 := by decide +kernel
lemma hINP2P_nd : INP2P.Nodup := by decide +kernel
lemma hINP2P_cov : (List.range 10).all (fun i =>
    let x := beh X2P i
    Nat.beq x 0 || Nat.beq x M2 || INP2P.contains x) = true := by decide +kernel
lemma hGOAL_eq : enc (rows2P.map (fun p => (30268909 : ℕ).testBit (5 * p.1.val + p.2.val))) = M60 := by decide +kernel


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
  [(495,169,72,326), (503,113,90,326), (507,113,90,326), (509,33,72,326), (510,66,0,325), (751,169,72,326),
   (759,113,90,326), (763,170,36,324), (765,113,90,326), (766,114,18,325), (767,138,0,324), (785467,202,0,325),
   (785469,170,36,324), (785470,202,0,325), (879,293,72,326), (887,294,18,324), (891,113,90,326), (893,113,90,326),
   (894,114,18,325), (895,262,0,324), (916539,326,0,325), (916541,294,18,324), (916542,326,0,325), (943,33,72,326),
   (951,293,72,326), (955,169,72,326), (957,169,72,326), (958,136,0,324), (959,33,72,326), (982139,293,72,326),
   (982141,169,72,326), (982142,169,72,326), (975,65,54,326), (983,325,54,326), (987,201,54,326), (989,201,54,326),
   (990,202,0,325), (991,65,54,326), (1014907,325,54,326), (1014909,201,54,326), (1014910,201,54,326), (1015,292,18,324),
   (1039391,293,72,326), (1039407,294,18,324), (1039415,293,72,326), (1019,168,36,324), (1043487,169,72,326), (1043503,170,36,324),
   (1043511,169,72,326), (1021,33,72,326), (1045599,113,90,326), (1045615,113,90,326), (1045623,169,72,326), (1022,66,0,325),
   (1046623,114,18,325), (1046639,114,18,325), (1046647,202,0,325)]

def planAt (path : ℕ) : ℕ × ℕ × ℕ :=
  ((plans.find? (fun v => v.1 == path)).getD (0, 0, 0, P)).2

def cut (r : ℕ × ℕ × ℕ) : ℕ → ℕ := project (M2 ^^^ maskOf r.1 INP2P) r.2.1 r.2.2

end CircP

def fiberCoord (r : Nat) : Nat :=
  if r < 324 then r / 18 else 18 + r % 18

theorem fiberCoord_lt (r : Nat) : fiberCoord r < 36 := by
  unfold fiberCoord
  split <;> omega

def packRows (row : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => (row n <<< (18*n)) ||| packRows row n

theorem packRows_bit (row : Nat → Nat) (bound : ∀ i, row i < 2^18) (n r : Nat) :
    (packRows row n).testBit r = (decide (r < 18*n) && (row (r/18)).testBit (r%18)) := by
  induction n with
  | zero => simp [packRows]
  | succ n ih =>
    rw [packRows, Nat.testBit_or, Nat.testBit_shiftLeft, ih]
    by_cases low : r < 18*n
    · simp [low, Nat.not_le_of_lt low, show r < 18*(n+1) by omega]
    · have le : 18*n ≤ r := by omega
      by_cases high : r < 18*(n+1)
      · have pos : r / 18 = n := by omega
        have bit : r - 18*n = r % 18 := by omega
        simp [low, le, high, pos, bit]
      · have above : (row n).testBit (r-18*n) = false := by
          apply Nat.testBit_lt_two_pow
          exact (bound n).trans_le (Nat.pow_le_pow_right (by decide) (show 18 ≤ r-18*n by omega))
        simp [low, le, high, above]

def fiberWord (code : Nat) : Nat :=
  packRows (fun i => if code.testBit i then 2^18-1 else 0) 18 |||
    (packRows (fun _ => (code >>> 18) % 2^18) 18 <<< 324)

theorem fiberWord_bit (code r : Nat) : (fiberWord code).testBit r =
    (decide (r < 648) && code.testBit (fiberCoord r)) := by
  have rowBound (i : Nat) : (if code.testBit i then 2^18-1 else 0) < 2^18 := by split <;> decide
  have colBound (_ : Nat) : (code >>> 18) % 2^18 < 2^18 := Nat.mod_lt _ (by decide)
  rw [fiberWord, Nat.testBit_or, Nat.testBit_shiftLeft, packRows_bit _ rowBound, packRows_bit _ colBound]
  have width : 18*(18:Nat) = 324 := rfl
  rw [width]
  have small : r % 18 < 18 := Nat.mod_lt _ (by decide)
  by_cases first : r < 324
  · have yes : r < 648 := by omega
    simp only [first, decide_true, Bool.true_and, Nat.not_le_of_lt first, decide_false,
      Bool.false_and, Bool.or_false, yes, fiberCoord, ite_true]
    cases e : code.testBit (r/18)
    · simp
    · simp only [ite_true]
      exact (Nat.testBit_two_pow_sub_one 18 (r%18)).trans (decide_eq_true small)
  · have le : 324 ≤ r := by omega
    simp only [first, decide_false, Bool.false_and, Bool.false_or, le, decide_true, Bool.true_and,
      Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
    have bit : (r-324) % 18 = r%18 := by omega
    have eq : r-324 < 324 ↔ r < 648 := by omega
    simp [eq, bit, small, fiberCoord, first]

structure FiberSamples where
  posIdx : Nat
  negIdx : Nat

def sampleIndex : Nat → Nat → Nat
  | d, 0 => d % 18
  | d, n+1 => if d < 36 then d % 18 else sampleIndex (d / 36) n

theorem sampleIndex_lt (d n : Nat) : sampleIndex d n < 18 := by
  induction n generalizing d with
  | zero => exact Nat.mod_lt _ (by decide)
  | succ n ih => rw [sampleIndex]; split <;> first | exact Nat.mod_lt _ (by decide) | exact ih _

def sampleBits (base stride w : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | n+1, d =>
    let bit := w.testBit (base + stride * (d % 18))
    if d < 36 then (if bit then 2^(n+1)-1 else 0)
    else bit.toNat ||| (sampleBits base stride w n (d / 36) <<< 1)

theorem sampleBits_bit (base stride w n d r : Nat) :
    (sampleBits base stride w n d).testBit r =
      (decide (r < n) && w.testBit (base + stride * sampleIndex d r)) := by
  induction n generalizing d r with
  | zero => simp [sampleBits]
  | succ n ih =>
    by_cases done : d < 36
    · have same : sampleIndex d r = d % 18 := by cases r <;> simp [sampleIndex, done]
      rw [same, sampleBits]
      simp only [done, ite_true]
      cases bit : w.testBit (base + stride * (d%18)) <;>
        simp only [Bool.false_eq_true, ite_false, Nat.zero_testBit, Bool.and_false, ite_true,
          Nat.testBit_two_pow_sub_one, Bool.and_true]
    · rw [sampleBits]
      simp only [done, ite_false, Nat.testBit_or, Nat.testBit_shiftLeft]
      cases r with
      | zero =>
        simp [sampleIndex]
        cases w.testBit (base + stride * (d % 18)) <;> decide
      | succ r =>
        rw [show r+1-1 = r by omega, ih]
        have small : (w.testBit (base + stride * (d%18))).toNat < 2^(r+1) := by
          have : (w.testBit (base+stride*(d%18))).toNat ≤ 1 := by cases w.testBit _ <;> decide
          exact lt_of_le_of_lt this (Nat.one_lt_two_pow (by omega))
        simp [Nat.testBit_lt_two_pow small, sampleIndex, done]

def FiberSamples.index (s : FiberSamples) (i : Nat) : Nat :=
  if i < 18 then 18 * sampleIndex s.posIdx i else 324 + sampleIndex s.negIdx (i-18)

def FiberSamples.code (s : FiberSamples) (w : Nat) : Nat :=
  sampleBits 0 18 w 18 s.posIdx ||| (sampleBits 324 1 w 18 s.negIdx <<< 18)

theorem FiberSamples.code_bit (s : FiberSamples) (w r : Nat) :
    (s.code w).testBit r = (decide (r<36) && w.testBit (s.index r)) := by
  rw [code, Nat.testBit_or, Nat.testBit_shiftLeft, sampleBits_bit, sampleBits_bit]
  by_cases first : r < 18
  · simp [first, Nat.not_le_of_lt first, show r < 36 by omega, index]
  · have e : r-18 < 18 ↔ r < 36 := by omega
    simp [first, Nat.le_of_not_gt first, e, index]

def FiberSamples.project (s : FiberSamples) (w : Nat) : Nat := fiberWord (s.code w)

theorem FiberSamples.project_bit (s : FiberSamples) (w r : Nat) :
    (s.project w).testBit r = (decide (r < 648) && w.testBit (s.index (fiberCoord r))) := by
  simp only [project, fiberWord_bit, code_bit, decide_eq_true (fiberCoord_lt r), Bool.true_and]

theorem FiberSamples.hom (s : FiberSamples) : Restriction s.project := by
  have valid (r : Nat) : s.index (fiberCoord r) < 2*P := by
    change s.index (fiberCoord r) < 648
    have posa := sampleIndex_lt s.posIdx (fiberCoord r)
    have nega := sampleIndex_lt s.negIdx (fiberCoord r-18)
    unfold index
    split <;> omega
  have inGoal (r : Nat) : s.index (fiberCoord r) < P ↔ r < 324 := by
    change s.index (fiberCoord r) < 324 ↔ r < 324
    have posa := sampleIndex_lt s.posIdx (r / 18)
    unfold index fiberCoord
    split_ifs <;> omega
  have bounded {w r : Nat} (hr : 2*P ≤ r) : (s.project w).testBit r = false := by
    change 648 ≤ r at hr
    simp [project_bit, Nat.not_lt_of_ge hr]
  refine ⟨?_,fun _ => land_M2 (fun _ => bounded),fun _ => lor_M2 (fun _ => bounded),?_,?_,?_⟩
  · apply Nat.eq_of_testBit_eq; intro r
    simp only [project_bit, testBit_M60]
    by_cases hr : r < 324
    · have hr' : r < 648 := by omega
      simp [hr', (inGoal r).mpr hr, show r < P from hr]
    · simp [mt (inGoal r).mp hr, show ¬r < P from hr]
  · intro a b; apply Nat.eq_of_testBit_eq; intro r
    simp only [project_bit, Nat.testBit_and]
    cases decide (r < 648) <;> simp
  · intro a b; apply Nat.eq_of_testBit_eq; intro r
    simp only [project_bit, Nat.testBit_or]
    cases decide (r < 648) <;> simp
  · intro a; apply Nat.eq_of_testBit_eq; intro r
    simp only [project_bit, Nat.testBit_xor, testBit_M2, decide_eq_true (valid r)]
    change _ = (decide (r < 648) ^^ _)
    cases decide (r < 648) <;> simp

theorem fiberWord_ones : fiberWord (2^36-1) = M2 := by
  apply Nat.eq_of_testBit_eq; intro r
  simp only [fiberWord_bit, Nat.testBit_two_pow_sub_one,
    decide_eq_true (fiberCoord_lt r), Bool.and_true, testBit_M2]
  rfl

theorem poolChecked_sound {wires : List Nat} {cap : Nat} (ok : (decide wires.Nodup && wires.sublists.all (fun l => !viable cap l || !nopt cap l)) = true) :
    ¬build bopP uopP M60 cap wires.toFinset := by
  intro h
  obtain ⟨s,sub,hl⟩ := compress h
  let ws := wires.filter (fun w => decide (w ∈ s))
  have hs : ws.toFinset = s := by
    ext x
    simp only [ws, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    exact ⟨And.right, fun hx => ⟨List.mem_toFinset.mp (sub hx),hx⟩⟩
  have hn : ws.Nodup := (of_decide_eq_true (Bool.and_eq_true_iff.mp ok).1).filter _
  have hr : live bopP uopP M60 cap ws.toFinset := hs ▸ hl
  have hrow := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 ws (List.mem_sublists.mpr List.filter_sublist)
  simp [live_viable hn hr, nopt_complete _ _ hn hr] at hrow

structure WireMap (f : Nat → Nat) : Prop where
  zero : f 0 = 0
  full : f M2 = M2
  goal : f M60 = M60
  and_eq : ∀ x y, f (x &&& y) = f x &&& f y
  or_eq : ∀ x y, f (x ||| y) = f x ||| f y
  not_eq : ∀ x, f (M2 ^^^ x) = M2 ^^^ f x

theorem live_map {f g : Nat → Nat} (hf : WireMap f) (hg : WireMap g)
    {k : Nat} {s : Finset Nat} (run : live bopP uopP M60 k s)
    (inv : ∀ x ∈ s, g (f x) = x) : live bopP uopP M60 k (s.image f) := by
  induction k generalizing s with
  | zero =>
    change s = {M60} at run
    change s.image f = {M60}
    simp [run, hf.goal]
  | succ k ih =>
    rcases run with skip | ⟨a, ha, b, hb, hne, z, hz, hnew, r, heqs, ht⟩ |
      ⟨a, ha, z, hz, hnew, r, heqs, ht⟩
    · exact Or.inl (ih skip inv)
    · have ia := inv a ha
      have ib := inv b hb
      obtain ⟨hop, hproper⟩ := Finset.mem_filter.mp hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hop
      have iz : g (f z) = z := by
        rcases hop with rfl | rfl
        · rw [hf.and_eq, hg.and_eq, ia, ib]
        · rw [hf.or_eq, hg.or_eq, ia, ib]
      have hp : f z ≠ 0 ∧ f z ≠ M2 := ⟨fun e => hproper.1 (iz ▸ e ▸ hg.zero),
        fun e => hproper.2 (iz ▸ e ▸ hg.full)⟩
      have hz' : f z ∈ bopP (f a) (f b) := by
        apply Finset.mem_filter.mpr
        refine ⟨?_, hp⟩
        simpa only [Finset.mem_insert, Finset.mem_singleton, ←hf.and_eq, ←hf.or_eq]
          using hop.imp (congrArg f) (congrArg f)
      have hn' : f z ∉ s.image f := by
        rintro h
        obtain ⟨v, hv, e⟩ := Finset.mem_image.mp h
        exact hnew ((iz ▸ e ▸ inv v hv).symm ▸ hv)
      have hab' : f a ≠ f b := fun e => hne (ia.symm.trans ((congrArg g e).trans ib))
      refine Or.inr (Or.inl ⟨f a, Finset.mem_image_of_mem f ha, f b, Finset.mem_image_of_mem f hb,
        hab', f z, hz', hn', r.image f, by rw [heqs]; simp, ?_⟩)
      rw [← Finset.image_insert]
      apply ih ht
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hr
      · exact iz
      · exact inv x (heqs ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hr))
    · have ia := inv a ha
      have hmem : z ∈ ({M2 ^^^ a} : Finset Nat).filter (fun z => z ≠ 0 ∧ z ≠ M2) := hz
      obtain ⟨hop, hp⟩ := Finset.mem_filter.mp hmem
      have hz := Finset.mem_singleton.mp hop
      have iz : g (f z) = z := by rw [hz, hf.not_eq, hg.not_eq, ia]
      have hp' : f z ≠ 0 ∧ f z ≠ M2 := ⟨fun e => hp.1 (iz ▸ e ▸ hg.zero),
        fun e => hp.2 (iz ▸ e ▸ hg.full)⟩
      have hz' : f z ∈ uopP (f a) :=
        Finset.mem_filter.mpr ⟨Finset.mem_singleton.mpr (by rw [hz, hf.not_eq]), hp'⟩
      have hn' : f z ∉ s.image f := by
        rintro h
        obtain ⟨v, hv, e⟩ := Finset.mem_image.mp h
        exact hnew ((iz ▸ e ▸ inv v hv).symm ▸ hv)
      refine Or.inr (Or.inr ⟨f a, Finset.mem_image_of_mem f ha, f z, hz', hn',
        r.image f, by rw [heqs]; simp, ?_⟩)
      rw [← Finset.image_insert]
      apply ih ht
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hr
      · exact iz
      · exact inv x (heqs ▸ Finset.mem_insert_of_mem hr)

theorem FiberSamples.wireMap (s : FiberSamples) : WireMap s.project := by
  refine ⟨?_, ?_, s.hom.goal, s.hom.mapAnd, s.hom.mapOr, s.hom.mapNot⟩
  · apply Nat.eq_of_testBit_eq
    intro i
    simp [project_bit]
  · apply Nat.eq_of_testBit_eq
    intro i
    have idx : s.index (fiberCoord i) < 2 * P := by
      change s.index (fiberCoord i) < 648
      have hp := sampleIndex_lt s.posIdx (fiberCoord i)
      have hn := sampleIndex_lt s.negIdx (fiberCoord i - 18)
      unfold index
      split <;> omega
    simp only [project_bit, testBit_M2, decide_eq_true idx, Bool.and_true]
    rfl

def pullSamples (s : FiberSamples) (code : Nat) : Nat :=
  sampleBits 0 1 code 18 s.posIdx ||| (sampleBits 18 1 code 18 s.negIdx <<< 18)

theorem pullSamples_eq (s : FiberSamples) (code : Nat) :
    fiberWord (pullSamples s code) = s.project (fiberWord code) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [FiberSamples.project_bit, fiberWord_bit, fiberWord_bit]
  by_cases hi : i < 648
  · have hc := fiberCoord_lt i
    let r := fiberCoord i
    have hz : s.index r < 648 := by
      have hp := sampleIndex_lt s.posIdx r
      have hn := sampleIndex_lt s.negIdx (r-18)
      unfold FiberSamples.index
      split <;> omega
    change (decide (i < 648) && (pullSamples s code).testBit r) = (decide (i < 648) && (decide (s.index r < 648) && code.testBit (fiberCoord (s.index r))))
    simp only [decide_eq_true hi, decide_eq_true hz, Bool.true_and, pullSamples, Nat.testBit_or, Nat.testBit_shiftLeft, sampleBits_bit]
    have hr : r < 36 := hc
    by_cases first : r < 18
    · have hp := sampleIndex_lt s.posIdx r
      have small : 18 * sampleIndex s.posIdx r < 324 := by omega
      simp [first,Nat.not_le_of_gt first,FiberSamples.index,fiberCoord,small]
    · have hn := sampleIndex_lt s.negIdx (r-18)
      have hm : r-18 < 18 := by omega
      have hl : 18 ≤ r := by omega
      simp [first,hl,hm,FiberSamples.index,fiberCoord,Nat.add_mod, Nat.mod_eq_of_lt hn]
  · simp [hi]

def isSampleIso (s t : FiberSamples) (pairs : List (Nat × Nat)) : Bool :=
  pairs.all fun p => pullSamples s p.1 == p.2 && pullSamples t p.2 == p.1

theorem iso_refute {s t : FiberSamples} {pairs : List (Nat × Nat)} (good : isSampleIso s t pairs = true)
    {k : Nat} (no : ¬live bopP uopP M60 k ((pairs.map fun p => fiberWord p.2).toFinset)) :
    ¬live bopP uopP M60 k ((pairs.map fun p => fiberWord p.1).toFinset) := by
  intro run
  have fwd (p : Nat × Nat) (hp : p ∈ pairs) : s.project (fiberWord p.1) = fiberWord p.2 := by
    have h := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp good p hp)).1
    rw [← pullSamples_eq, beq_iff_eq.mp h]
  have inv (p : Nat × Nat) (hp : p ∈ pairs) : t.project (fiberWord p.2) = fiberWord p.1 := by
    have h := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp good p hp)).2
    rw [← pullSamples_eq, beq_iff_eq.mp h]
  have mapped := live_map s.wireMap t.wireMap run (by
    intro x hx
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
    exact (congrArg t.project (fwd p hp)).trans (inv p hp))
  apply no
  convert mapped using 1
  ext x
  simp only [List.mem_toFinset, List.mem_map, Finset.mem_image]
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨_, ⟨p,hp,rfl⟩, fwd p hp⟩
  · rintro ⟨w, ⟨p,hp,rfl⟩,rfl⟩
    exact ⟨p,hp,(fwd p hp).symm⟩

structure SamplePanel where
  sample : FiberSamples
  mask : Nat
  stock : List Nat

def SamplePanel.correct (p : SamplePanel) (target : List Nat) : Bool :=
  p.sample.code p.mask == 2^36-1 && p.stock.all (fun w => target.contains (p.sample.code w))

def SamplePanel.dead (p : SamplePanel) (w : Nat) : Bool := w == 0 || w == p.mask

def SamplePanel.applies (p : SamplePanel) (k cap : Nat) (ws : List Nat) : Bool :=
  let observed := ws.map (fun w => w &&& p.mask)
  observed.all (fun x => p.dead x || p.stock.contains x) &&
    (k - (observed.filter p.dead).length ≤ cap)

theorem SamplePanel.reject {p : SamplePanel} {target : List Nat} {cap k : Nat} {ws : List Nat}
    (hard : ¬build bopP uopP M60 cap (target.map fiberWord).toFinset)
    (valid : p.correct target = true) (nd : ws.Nodup) (ok : p.applies k cap ws = true)
    (run : live bopP uopP M60 k ws.toFinset) : False := by
  obtain ⟨mask,known⟩ := Bool.and_eq_true_iff.mp valid
  have maskFull : p.sample.project p.mask = M2 := by
    rw [FiberSamples.project, Nat.beq_eq.mp mask, fiberWord_ones]
  have same (w : Nat) : p.sample.project (w &&& p.mask) = p.sample.project w := by
    rw [p.sample.hom.mapAnd, maskFull, p.sample.hom.maskAnd]
  have zero : p.sample.project 0 = 0 := by
    apply Nat.eq_of_testBit_eq
    intro i
    simp [FiberSamples.project_bit]
  have isDead (w : Nat) (h : p.dead (w &&& p.mask) = true) : Dead (p.sample.project w) := by
    rw [← same]
    rcases Bool.or_eq_true_iff.mp h with h | h
    · exact Or.inl ((congrArg p.sample.project (Nat.beq_eq.mp h)).trans zero)
    · exact Or.inr ((congrArg p.sample.project (Nat.beq_eq.mp h)).trans maskFull)
  obtain ⟨membership,budget⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨j,hj,hb⟩ := restrict_live p.sample.hom run
  have sub : pool p.sample.project ws.toFinset ⊆ (target.map fiberWord).toFinset := by
    intro x hx
    obtain ⟨hm,proper⟩ := Finset.mem_filter.mp hx
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hm
    have mem := List.all_eq_true.mp membership _ (List.mem_map.mpr ⟨w,List.mem_toFinset.mp hw,rfl⟩)
    rcases Bool.or_eq_true_iff.mp mem with dead | stock
    · exact False.elim (proper (isDead w dead))
    · rw [← same]
      exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨p.sample.code (w &&& p.mask),
        List.contains_iff_mem.mp (List.all_eq_true.mp known _ (List.contains_iff_mem.mp stock)),rfl⟩)
  let filtered := ws.filter (fun w => p.dead (w &&& p.mask))
  have charged : filtered.length ≤ lost p.sample.project ws.toFinset := by
    rw [← List.toFinset_card_of_nodup (nd.filter _)]
    apply Finset.card_le_card
    intro w hw
    have hmem := List.mem_filter.mp (List.mem_toFinset.mp hw)
    exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hmem.1, isDead w hmem.2⟩
  have capOK := of_decide_eq_true budget
  have count : (((ws.map (fun w => w &&& p.mask)).filter p.dead).length) = filtered.length := by
    simp [filtered, List.filter_map, Function.comp_def]
  exact hard (build_mono (build_sub sub hb) (by omega))

structure CircuitLedger where
  factCount : Nat
  stock : Nat → List Nat
  cap : Nat → Nat
  nodeCount : Nat
  state : Nat → List Nat
  budget : Nat → Nat
  lookup : Nat → List Nat → Nat
  sample : Nat → FiberSamples
  support : Nat → Nat
  panelCount : Nat
  mask : Nat → Nat
  observedStock : Nat → List Nat
  sourceBank : Nat → List Nat
  isoCount : Nat
  isoVertex : Nat → Nat
  forward : Nat → FiberSamples
  backward : Nat → FiberSamples
  matched : Nat → List (Nat × Nat)

def CircuitLedger.factGood (b : CircuitLedger) (i : Nat) : Bool :=
  let wires := (b.stock i).map fiberWord
  decide wires.Nodup &&
    wires.sublists.all (fun l => !viable (b.cap i) l || !nopt (b.cap i) l)

def sameBank (xs ys : List Nat) : Bool := xs == ys || (xs.all ys.contains && ys.all xs.contains)

theorem sameBank_eq {xs ys : List Nat} (h : sameBank xs ys = true) : xs.toFinset = ys.toFinset := by
  rcases Bool.or_eq_true_iff.mp h with eq | h
  · exact congrArg List.toFinset (beq_iff_eq.mp eq)
  obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp h
  ext x
  simp only [List.mem_toFinset]
  exact ⟨fun h => List.contains_iff_mem.mp (List.all_eq_true.mp left x h),
    fun h => List.contains_iff_mem.mp (List.all_eq_true.mp right x h)⟩

def CircuitLedger.isoTarget (b : CircuitLedger) (i : Nat) : List Nat :=
  (b.matched i).map (fun p => fiberWord p.2)

def CircuitLedger.isoGood (b : CircuitLedger) (i : Nat) : Bool :=
  Nat.blt (b.isoVertex i) b.nodeCount &&
    sameBank (b.isoTarget i) (b.state (b.isoVertex i)) &&
    sameBank (b.sourceBank i) ((b.matched i).map (fun p => fiberWord p.1)) &&
    isSampleIso (b.forward i) (b.backward i) (b.matched i)

def CircuitLedger.Isomorphisms (b : CircuitLedger) : Prop :=
  ∀ i < b.isoCount, b.isoGood i = true

def CircuitLedger.panel (b : CircuitLedger) (i : Nat) : SamplePanel :=
  ⟨b.sample i, b.mask i, b.observedStock i⟩

def CircuitLedger.panelGood (b : CircuitLedger) (i : Nat) : Bool :=
  Nat.blt (b.support i) b.factCount && (b.panel i).correct (b.stock (b.support i))

def CircuitLedger.Panels (b : CircuitLedger) : Prop :=
  ∀ i < b.panelCount, b.panelGood i = true

def CircuitLedger.covers (b : CircuitLedger) (k : Nat) (ws : List Nat) : Bool :=
  let tag := b.lookup k ws
  let i := tag >>> 1
  bif tag.testBit 0 then
    let f := b.support i
    Nat.blt i b.panelCount && (b.panel i).applies k (b.cap f) ws
  else bif Nat.blt i b.nodeCount then Nat.beq (b.budget i) k && sameBank ws (b.state i)
  else
    let j := i - b.nodeCount
    Nat.blt j b.isoCount && Nat.beq (b.budget (b.isoVertex j)) k && sameBank ws (b.sourceBank j)

def CircuitLedger.good (b : CircuitLedger) (i : Nat) : Bool :=
  let ws := b.state i
  decide ws.Nodup &&
    match b.budget i with
    | 0 => !isGoal ws
    | 1 => !reach1 ws
    | k + 2 => !stepF (k+1) (fun c => !b.covers (k+1) c) ws

def CircuitLedger.Facts (b : CircuitLedger) : Prop :=
  ∀ i < b.factCount, ¬build bopP uopP M60 (b.cap i) ((b.stock i).map fiberWord).toFinset

def CircuitLedger.Closed (b : CircuitLedger) (k : Nat) : Prop :=
  ∀ i < b.nodeCount, b.budget i = k → ¬live bopP uopP M60 k (b.state i).toFinset

theorem CircuitLedger.covers_false (b : CircuitLedger) (facts : b.Facts) (iso : b.Isomorphisms) (panels : b.Panels)
    {k : Nat} (lower : b.Closed k) {ws : List Nat} (nd : ws.Nodup)
    (ok : b.covers k ws = true) : ¬live bopP uopP M60 k ws.toFinset := by
  intro run
  cases tag : (b.lookup k ws).testBit 0
  · let i := b.lookup k ws >>> 1
    have tested : (bif Nat.blt i b.nodeCount then Nat.beq (b.budget i) k && sameBank ws (b.state i)
      else Nat.blt (i-b.nodeCount) b.isoCount &&
        Nat.beq (b.budget (b.isoVertex (i-b.nodeCount))) k && sameBank ws (b.sourceBank (i-b.nodeCount))) = true := by
      simpa only [covers, tag, Bool.cond_false] using ok
    cases hi : Nat.blt i b.nodeCount
    · simp only [hi, Bool.cond_false, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq] at tested
      let j := i-b.nodeCount
      have checked := iso j tested.1.1
      simp only [isoGood, Bool.and_eq_true, Nat.blt_eq] at checked
      have denied : ¬live bopP uopP M60 k (b.isoTarget j).toFinset := by
        intro h
        exact lower _ checked.1.1.1 tested.1.2 (sameBank_eq checked.1.1.2 ▸ h)
      exact iso_refute checked.2 denied (sameBank_eq checked.1.2 ▸ (sameBank_eq tested.2 ▸ run))
    · simp only [hi, Bool.cond_true, Bool.and_eq_true, Nat.beq_eq] at tested
      exact lower _ (Nat.blt_eq.mp hi) tested.1 (sameBank_eq tested.2 ▸ run)
  · simp only [covers, tag, Bool.cond_true, Bool.and_eq_true, Nat.blt_eq] at ok
    have checked := panels _ ok.1
    obtain ⟨atFact,valid⟩ := Bool.and_eq_true_iff.mp checked
    exact SamplePanel.reject (facts _ (Nat.blt_eq.mp atFact)) valid nd ok.2 run

theorem CircuitLedger.closed (b : CircuitLedger) (facts : b.Facts) (iso : b.Isomorphisms) (panels : b.Panels)
    (allGood : ∀ i < b.nodeCount, b.good i = true) : ∀ k, b.Closed k := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro i hi atK run
    have ok := allGood i hi
    unfold good at ok
    rw [atK] at ok
    obtain ⟨nd, test⟩ := Bool.and_eq_true_iff.mp ok
    have noDup := of_decide_eq_true nd
    cases k with
    | zero => simp [isGoal_eq, singleton_list noDup run] at test
    | succ k =>
      cases k with
      | zero => simp [reach1_complete noDup run] at test
      | succ k =>
        change !stepF (k+1) _ _ = true at test
        rw [stepF_eq] at test
        by_cases goal : b.state i = [M60]
        · simp [goal] at test
        · obtain ⟨child, membership, childND, childRun⟩ := step_kidsL noDup run goal
          have cv : b.covers (k+1) child = true := by
            by_contra! fail
            have h : ((kidsL (k+1) (b.state i)).any (fun c => !b.covers (k+1) c)) = true :=
              List.any_eq_true.mpr ⟨child,membership,by simp [fail]⟩
            simp [h] at test
          exact b.covers_false facts iso panels (ih (k+1) (by omega)) childND cv childRun

def joinWords (parts : List Nat) : Nat :=
  parts.foldl (fun high low => (high <<< 80) ||| low) 0

def decodeGridWord (w : Nat) : Nat :=
  let d0 := w % 262144
  let d1 := (d0 ||| (d0 <<< 272)) &&& (joinWords [0x3000000000000,0x0,0x0,0xffff])
  let d2 := (d1 ||| (d1 <<< 136)) &&& (joinWords [0x3000000000000,0x0,0xff0000000000000000,0xff])
  let d3 := (d2 ||| (d2 <<< 68)) &&& (joinWords [0x3000000000000,0xf00000000000000,0xf0000000000000000,0xf00000000000000000f])
  let d4 := (d3 ||| (d3 <<< 34)) &&& (joinWords [0x3000000003000,0x300000000300000,0x30000000030000000,0x3000000003000000003])
  let d5 := (d4 ||| (d4 <<< 17)) &&& (joinWords [0x40001000040001000,0x4000100004000100004,0x10000400010000400,0x1000040001000040001])
  d5 * 262143 ||| (((w >>> 18) * (joinWords [0x40001000040001000,0x4000100004000100004,0x10000400010000400,0x1000040001000040001])) <<< 324)

def supportWord (i : Nat) : Nat :=
  let limb : Nat := match i / 56 with
    | 0 => (joinWords [0xfffc,0x50001bfff8fffe3f,0xff8fffe0000600013fff,0x5ffff3fffc000080002f,0xfff00001ffff40003fff,0xe00001000180001ffff3,0xfffeffff400010001000,0x2fffec0003fffe80004,0x180003fffe8000200,0x180005fffe800080000,0x80006000100005000040,0x9fffe0000c00018000,0x200004000a0001800070,0x7ffe200008001b000,0x8000c000040003ffff0,0xaffff3fff0ffff000,0xc00008000a00007fff2,0xffff7fffe00008000400,0x40006ffff80007ffff,0x3fff8fffec0004000080,0x300007fffaffffbfff,0xbffffbfff8000040004f,0xfff80006ffff80002fff,0xfffffe00007fffeffffb,0xfffcffff400020000c00,0x1ffffbfffeffff80001])
    | 1 => (joinWords [0xbff8b000040052ffff3f,0xfc000008003000008000,0xeffff0002900007fff40,0x7fff5ffff80005fff,0xfffffdfffebffd7fffc0,0x15fffd000170002bff,0xc2fffc3ffe0000200018,0xfffc8001400023ffc3ff,0xffbfff7ffff00004ffff,0x7fff60000bfffefffc3f,0xff80002000060001bfff,0xcfffd7fffefffe3fff00,0x10000cfffc0000b000,0x1bfff2fffdbfffbfffe0,0xe0001000090002bff,0xe1fffebffedfffc00002,0x10000100028000100,0x1c0003fffe0000b0000,0xbfff2ffff000020000bf,0xffbfffe3fffcfffeffff,0xefffc3fff000020000cf,0xffc0000afffd0000b000,0x1bffe4ffff0000600008,0x500017fff1ffff000,0x5ffffbfffd000100006])
    | 2 => (joinWords [0xfff81ffffc0001fffd00,0xc0002400030000ffff,0x8fffe3ff000001000e0f,0xffd0001e000280090000,0xffe490002c01b4fffc4,0x40002400020001000,0x30002c0007fffe3ffe0,0x18001000014000c00,0x40002fffe4000bffff,0x3ff80fffe80060000180,0x1c00007ff520000400a,0x9000040001000080001f,0xfff0000300007ffcc000,0x40028000080010ffff4,0xe000040019ffff000,0x3800008002400007ffc6,0xffff7fff400004000cff,0xff0002a0000bff87ffff,0x150000bffc3ffff80,0xb000080018ffff0001,0x60000bffc500004005af,0xfff0002e0000bff89000,0xc0074ffff3ffe000008,0x1cffff00012ffff800,0x1300007ffe9ffff0002c])
    | 3 => (joinWords [0x7ff28000040095fffe3f,0xf8000018007000018000,0xefffc400490002000250,0x17ff160000ffffd000,0x180018fffc000040001c,0x700024001200017ff,0xedfffd80002000140001,0xc0003fffe3fc00ff,0xfd003800001800600002,0x25c0000ff9120001c0,0x4e9fffd00004fffdffff,0xd0000fffa0000080053f,0xfffbfffaffff3ff00fff,0xe800c00001000b800018,0xbc00007fe220001800,0xc0ffff0003c0000400a2,0xbfe38000040155ff,0xffbfff0ffff8000e0000,0x7ffe8ffffbffecfffe40,0x400014000200008000,0x7ffff3f800000080700f,0xffe800e000010049c000,0x7f252000040929fffe3,0xffc0000180038fffd000,0x6000040024ffff00017])
    | 4 => (joinWords [0x1,0x8003c00007fea2ffff00,0x9800007fc5400004022,0xbffff7fefe000080038f,0xfff0002600007ff14000,0x4008bfffd0007000018,0xa00007ff420000400,0x2cfffe4002e00017ff83,0x80048ffff8001c00,0xfff930000400480000,0x8002e0000bffe1000040,0x17fffc3ffc000020002,0x3000180000c00220,0x17ffc1fffc3ff80000,0x300060fffe0001e00008,0x5000017ff080000c00,0xa5fffc3fe000003001c0,0x80020000200030ff,0xfc4011c0001bfc0a0000,0xc02a1fffe80700000080,0xe000010009c00007f45,0x2000040a290001000300,0xc00280001bffc5000,0xbfff500004000b00018,0x30000240022fffdbff,0xcbfffe8007000010004e])
    | 5 => (joinWords [0xfffc,0x3ff000003000c00000c0,0x30000200028fffc8008,0xe00017ff05fffe3fe000,0x180180fffd00060000,0x40058000240106fffdb,0xfc75fffd000180001c00,0x1400020000e0000fffe3,0xffff0001800008001600,0x13ffc500004002b0000,0xffff9fffc3fc00000300,0x300fffa0009800040025,0x60001ff80d000340720f,0xffd0000a0003bffe1fff,0xf000700000bfe4c00008,0x12300004009afffe3f8,0x180700fffc004c0,0xffff004f00000be00c00,0x412aa000040955ffff,0xbffe800007fff3000180,0x4fffd0000200020000,0x5ffff000c00000800b00,0xbfe0c00004016afff,0xfbffeafffa0018000030,0x7000040004c0000ff9,0x2a0001804870000c0295])
    | 6 => (joinWords [0x2,0x4000bfffdbfff6000080,0x60000040018fffe8001,0x400010004f00007ffa20,0x2400560000fff0d000,0x1000100000c0008fffcc,0xc00028001200017ff,0xe700024002e00017ff0c,0xc0093000200380ff,0xf8002780005001440005,0x8014600027f8220001c0,0x491ffff80000fffec000,0xc00010000afffc800300,0x30002700027ff93000,0x10007000028004c00028,0x24e0000ff9230000404,0x98fffb8003000060000c,0x10000b0002fffa200,0xc00550002000700003,0xefffc800480001ff,0xf2500014009a0000c000,0xc00007fff10001800400,0x40030fffd0002c000,0x24004bfffdbffbefffd0,0xc00002800300000400,0xa800017fe1600008014d])
    | 7 => (joinWords [0xfffa,0x7000002000e0000580,0x49800050029600007f04,0xc0001c0923fffc800180,0x240006000340017000,0x7ffc9fff83ff0000060,0xe0000400018fff9000,0x860002ffc0d0001c0250,0x30001000008001900,0x17ffe5fffa003800005,0x8024c00054014a0000bf,0x82300014049500014002,0x80000bfe8efffd401d50,0x24014c0000bfc2a000,0x402930000800c0ffff0,0xb8ffff800be00007fe,0x240000401530000bff0a,0x400a5ffff3fe0000,0x80180000040060fffe,0x8005800010013600007f,0xe8dfffe8001700010004,0xc0000fffe2000100380f,0xffc8026000020015c000,0x17f8320000c0489fffc0,0x980002c00540001bfe,0x160000c012b000180008])
    | 8 => (joinWords [0xfffc,0x3000020002e000300,0x2d0001bff8800004004,0x5000340003000040014f,0xfff40004000040038000,0x40007fffe8002400010,0x92fffe0000a0001400,0x70000bfff1fffd0001c,0x240050fffdbff1e00,0x400ab0000801c0fffe,0x4013c0001000b30000bf,0xc2b00004024200014000,0xafffebffe20000c00150,0x180020000240024000,0xfffd300010001800004,0x540000bff0e0000c00,0xab00018000bfffd0000e,0x240028fffdbff8600,0x40055fffe000050001,0x40003fffe8003000007f,0xfd5fffd0000700024000,0xafffdbfff5000100038f,0xffc80024fffe80036000,0x17ff840000c004bfffe0,0x3c00008012200017fc,0x120000c0289fffc3f800])
    | 9 => (joinWords [0xfffa,0x18000440044fffb3f,0xf1a0000c00a9fffd0003,0xc0001c00230002000130,0xfffc8000240029000,0x7ff9400004001cfffc0,0x53ffff0005b00007ff,0x22000200017fffe00016,0x40070fffc00148ff,0xff0016c0000bfc120000,0x4028ffffe8000b000100,0x2700007ffd2fffd0018,0x2000580000401140,0x1bfc660000c028b000,0x40056ffff00054ffffb,0xff58ffff000000000bff,0xfc000200060fffa0001e,0xfffd0001d00018005000,0x40029fffa000c00005,0x30000280028000100,0x8600007fe0c0000c015,0x3fffe800060000ffff10,0x4002200007ffd9fff,0xf000580000bff1700004,0xa4ffffbfff60001000,0x1d00007ffc3fffc7ffdc])
    | 10 => (joinWords [0x8000d00007fff9000100,0x1600004004400007ff8,0x9fffb0007000048004e0,0x2bff01000040094fff,0xe0009200013fc0900004,0x2470000c0367fffe000,0x1800014000d0000bffc1,0x14002f0000c000700,0x4000d0002800560001,0x7fe040000c0129fffe3f,0xffefffe7fffefffe8001,0x60000c0029fffec00050,0x27ffc2fffe3ffd6000,0x1803000000400e0fffd0,0x9c0002402120000bf8,0x4900007ffc50002400a0,0xbfe1200004014b00,0x20002c00004008a0001,0xffe31000080147ffff00,0x1effff4001ffff84005,0x3fffe0005a0000bff21f,0xffd80006000300001000,0x3c000100007fffc0003c,0x110000bffe7fffe000,0x2c00008008a00017ff03])
    | 11 => (joinWords [0xfffc000060,0x380003000200003fff,0xd8000c00020000afffd0,0x3000028000afffe7ff,0xc5000080008ffff0000e])
    | _ => 0
  (limb >>> ((i % 56) * 36)) % 68719476736

def supportStart (i : Nat) : Nat :=
  let limb : Nat := match i / 186 with
    | 0 => (joinWords [0x1e1bbd76cec1,0xd53a573ee65c938c70ee,0x5be3766deda5b135d6a,0xed4da6b46684cf19b330,0x656c959031a628c41853,0x55febe57a2ee5d2b8d6,0xf2d85a8b4165ac557eae,0x5592ac54aa814ca9351a,0xa1d40a7b4ea9bd34a634,0xba95d28a4b4889051e23,0x645e8a511a1e43084906,0x2084047f0fb9f23d6798,0xf09da3aa744e61c637e6,0xe4d99ae350688ce99832,0x6634c39802f45d8b896d,0x2ce588ae1572a2530a41,0x4227a4e09912c2504908,0xf11822a440851051fe3e,0x87b0f21da3a0718de1b2,0x350680cc18e3085e8b81,0x662bc558a71442704b09,0x111a224428820fc1e43a,0x6f0d619c3185e0b4158,0x2904e09411c2203f0740,0xd81882c04e0880e81802,0x80400680a00e01401000])
    | 1 => (joinWords [0x8870fa,0x1cc3485f0a61241f8350,0x5207408802fedfb3f07d,0x8f9df13de7b2f4de6bc8])
    | _ => 0
  (limb >>> ((i % 186) * 11)) % 2048

def supportId (i : Nat) : Nat :=
  let limb : Nat := match i / 204 with
    | 0 => (joinWords [0x1b46c1c06f,0x1e46d1b0781dc761d474,0x1cc721c46d1b0701bc6e,0x1b46c1ac6a0100a02069,0x180a020691a00a04467,0x19842104400fc4e18460,0xe05f17865184600e064,0x18c62184600e05f1780f,0x48230e80f0483d17435,0x1702316c321683916458,0x15c561545414c5214442,0x1404f1384d1104c12c4a,0x124170684811c320c446,0x114440a82610c4210440,0xfc3e0d43d0f03b03c23,0xe8390d4380dc360d434,0x20330c8310c02f0b02e,0xb42c0002b03c280a80d,0x200f048260a42203c28,0x9c1103c120981909417,0x90230882105c2007c1e,0x7417058150701b05c1a,0x641802c170581505013,0x3c120441003c0e03408,0x100c02c0a0240801007,0x18010140400c0200400])
    | 1 => (joinWords [0x5c1a06102,0x405003fcfe17cfd3f0fb,0x3e8f93e0f73d8f53d0f3,0x3c8f13c0ef2c8ee3b4ec,0x3acea0c826234d02b0e9,0x140e839c0f0f4e6394ac,0x390820fce338893384e0,0x37cde374dc36cda364d8,0x3c282542735c98358d5,0x350d334844344d012856,0x2834088cf338cd330cb,0x328c90d4c807c9b31c6d,0x2f4c6314c430cc2304c0,0x2fcba288be2f4bc2ecba,0x2e4b82dcb6028b52d0b3,0x2c8b12c0af2b8ad2b0ab,0x2a8a92a0a70040029855,0x2941f290a3288a12809f,0x2789d0289c26c9a26498,0x25c96254312509324891,0x2408f010032388d03c12,0x230111d47c1ec8b00475,0x1f07b1e88a1d48905888,0x21c6d21885210831b46c,0x20881200751f0111fc7e,0x5c1a0607d1d47c1ec7a])
    | 2 => (joinWords [0x6189361584,0x60d82604dd331436017f,0x23c985f97d5f17b5e8dd,0x5a95e5e5785dd3a5d975,0x5d1735c9715c00101817,0x5bc0d5b95a1b56d20815,0x5b16b338cd5a9695a167,0x599005956458d62584fb,0x5815f5795d5701756c18,0x1f55a375595615755955,0x2895454d525455053d4e,0x5354c52d4a0280900cb3,0x5254851d465154426143,0x49542505402613f4f93d,0x4f055058312d13b4e939,0x3b5384dd364d44210534,0x4cd0124d324c5304bd2e,0x4b52c4ad2a4a52805c1a,0x610249c0f08c3a49835,0x495240652330d2248520,0x47d1e3d51d4711b46919,0x460c33091145d162e8c3,0x3b515451134486d44510,0x43d0e3750d1050c42cf6,0x2b0e442909421071d506,0x4150440c170901d20814])
    | 3 => (joinWords [0x260d67b87b,0x7e1007ddf67d5f47cc0a,0x2709b7c83c05c1a06418,0x4090105c1a06418409f1,0x29f0254cf30da17bdee,0x7b5ec05c1a7adea7a4dd,0x331e879de67959a791e3,0x789e1780b9081df779dd,0x2b1dc50ca076dda0c826,0x2382d10c93249d9761d7,0x758175bc0d754142b0e4,0x751d3749d1010950ac29,0x3c23741cf1b5ce36c8a,0x7345562009731cb728ac,0x725c871dc6714f53d1c4,0x70dc2705c06fdbe6f5bc,0x6edba1d5b9049b86ddb6,0x6d5b425db36c9b16c061,0x6bc506b9ad4e9ac581ab,0x6a9a96a0a25515369da6,0x695495210d691a3688c3,0x685a067d9e6749324891,0x1b99c66d9a6659865d96,0x654936158465193648ce,0x6459063d8e634a22858c,0x62d8a62455620092a987])
    | 4 => (joinWords [0x95c0f0f656,0x7a655288a16325494e52,0x83c5a94650261d993d3d,0x938350e24d0d839028b5,0x73c2303c230ea0139461,0x1803817e4c92cce92a49,0x922479186d738db22a45,0x2834088d4568a22fa2b,0x91243908a2550e490640,0x8fe3e1b46c22a3d8f07a,0x3ecfa1d23b8ea390d638,0x8de368d49825c824d234,0x8cd4f5394d8ca318c0fb,0x3ea2f4fa2e8b62c2b22b,0x7e2a8a6282b0e475227,0x898dd332258922388898,0x25c824d221261d9880e7,0x3a0395254887e1e8761c,0x86c6d1b08286a1986149,0x85ccc85a15852131b46c,0x1c06f84893615848459c,0x8420f83831230fb8360c,0x82e0a8254f8220781a05,0x8120303e0208a011b5ce,0x68db801ff24d857f9fd,0x7f1fb1b5ce36c8a7e9f9])
    | 5 => (joinWords [0x359c6370f1f20d4c8,0x9be70044353201f9bcd4,0x1566e73e6d408ac9b054,0x9ae009a8179a66899e01,0x3c23239d073c0a2709b,0x2683c0d45c0c4b40f266,0x24c921f265992633ee62,0x986099825f288a11d25e,0x9765c96c759693e96658])
    | _ => 0
  (limb >>> ((i % 204) * 10)) % 1024

def supportList (i : Nat) : List Nat :=
  let lo := supportStart i
  (List.range (supportStart (i+1) - lo)).map (fun j => supportWord (supportId (lo+j)))

def supportBudget (i : Nat) : Nat :=
  let limb : Nat := match i / 682 with
    | 0 => (joinWords [0x6dbfdb5dfebe6b6ef,0x6ffbddfeff6fbed3fdb6,0xdedb35daebae9b6dfefb,0xefb6df6db6eeefb5dbcd,0xb5fb7b76fb6fadbffd74,0xdb5d6eb769767b5da5db,0x6db7db6d6dfffdb5db6d,0x6edadb26db6db6b64ae3])
    | _ => 0
  (limb >>> ((i % 682) * 3)) % 8

def positiveSamples (i : Nat) : Nat :=
  let limb : Nat := match i / 28 with
    | 0 => (joinWords [0x2780000000000000,0x13c000000000000000,0x9e00000000000000003,0xf60000000000000001fb,0x13400,0x652000,0x36a00000,0x1940000000,0x6179e400000000,0x6400000000000,0x4fc000000000000,0x1d600000000000000,0x2b508000000000000011,0xc200000000000000083f,0x20000000000000041fc0,0xea800,0x5b00000,0x4d0000000,0x1fc00000000,0x1340000000000,0x77000000000000,0x3aa0000000000000,0x277000000000000002,0x3b880000000000000007,0x540000000000000003f2])
    | 1 => (joinWords [0x2,0xd133855000000000000d,0xb17b8800000000000000,0x99e00000000000012d3,0x870000000000000c1ad3,0x80000000000081f61900,0x3b37d5e000,0x1835a700000,0x1b643210000000,0x81a796800000000,0x1ccdf00000000000,0xe8f2a000000000001,0xc08713000000000000db,0x4513c000000000004101,0x3800000000000669dac2,0xc0000000000000c758c0,0xdb2418800,0x7280000,0x2cda72c000000,0xc2efe00000000,0x615fc8000000000,0x7e400000000000,0x12d47c0000000000000,0x1fb800000000000002,0x3aa4000000000000015a,0xa2000000000000140fb1])
    | 2 => (joinWords [0x1c194010000000000000,0x3bd6a000000000000000,0xbb10000000000065c2b2,0x5c000000000000000276,0x63ea000,0x16380000,0x2d39f5900000,0x739060000000,0x2c4d000000000,0x31f5900000000000,0x268a95c000000000000,0x27600000000000000,0x13b000000000000000c,0xf5c0000000000000003a,0xa00000000000000014c8,0x13b000,0x9d80000,0x384000000,0x26780000000,0xe10000000000,0x9f800000000000,0x3840000000000000,0x1c2000000000000061,0x77f00000000000051a4b,0x540000000000000d28d2])
    | 3 => (joinWords [0x1c19db40000000000008,0xe48c4000000000000028,0x1b5000000000000000ac,0x70000000000000e94fd0,0x2b4000,0x25a704000,0x83e800000,0x784f20000000,0x1c71000000000,0x50d78900000000000,0x268b81c000000000001,0x1c27a100000000000006,0x16440000000000000281,0xac4000000000002d1ec9,0xc000000000001b6438c0,0x23b8800,0x323d040000,0x2d39fe9000000,0xc2bfc00000000,0x63e7c8000000000,0x706500400000000000,0x3832804000000000032e,0x13360800000000000001,0x99c4000000000006d90d,0x5800000000000012d5e6])
    | 4 => (joinWords [0x800ee0000000000000,0x5901d000000000000028,0x1e800000000000001640,0x7c000000000000000258,0x10f00,0x2721a0000,0x4d100000,0xb27ae0000000,0x44b08000000000,0x107d80000000000,0x12d412000000000000,0x7381c0000000000009a,0x2e110000000000003a53,0xe20000000000000140da,0xc0000000000000737d40,0x5037c800,0x31f5000000,0x7ac206f1000000,0x32dda90c80000000,0x63e7d0000000001,0x95a88c800000000000e4,0xe57d26600000000061ca,0xd3229000000000450d24,0x1030000000001872b4c8,0xa4000000000cad446400])
    | 5 => (joinWords [0x136cd5a0000000003d11,0x4aca08000000001abaf3,0xb7d8000000000f55a451,0xcf000000000000096ab0,0x56a2f00,0x90a000,0x36400000,0x103ca9e4e660000000,0x7d1b0852ab000000004,0x7bb5aa8408000000000b,0x5a1b2d2d0000000007a3,0x6b159980000000001fb2,0x74d7c000000047bb5a47,0x8e00000000000000004d,0x700000000000000027d8,0x2d2d341a4400,0x1a86eef8e80000,0x16407f000000,0xb70f780000000,0xe276a20000000000,0x26f80000000000000,0x32328f80000000000000,0xa06fc00000000000004d,0xedb00000000000002293,0x880000000000001149cc])
    | 6 => (joinWords [0x9be240000000000000,0x12c0000000037c4d17,0x57c200000000005f39a0,0x400000000dc085b0ea2,0x8000000080c11665fc80,0x4db3568000,0xf4452c1b200000,0xb203e0000000,0x4580f941c400000000,0x9080000000000,0x137b6c00000000f86f,0xc1686680000000000005,0x6a6d40000000000002c8,0xe800000000000016407,0x50000000006e6a8ed900,0xb47e04400,0x37c4d1757c00000,0x7b7b3431000000,0x25800000000,0x13ec000000040,0xf2a7f59d800000001be2,0x68baa780000000000000,0xad4ec000000000000059,0x2000000004a11a0e8c,0x4800000000000000043c])
    | 7 => (joinWords [0x6e,0xa4444a68000000000000,0x28ae800000000000675,0x773400000000000386e8,0x360000000000012b0c24,0x8000000000009b37ee40,0x1458a000,0x10a85400000,0x1aba0a40000000,0x1df7d352000000000,0x6dbe9d00000000000,0x7bdd87e8000000000000,0xb70f6000000000000a9,0x82f40000000000004af5,0xb66000000000002bd7b4,0xf0000000000013730ba0,0xc2f783000,0x64223d80000,0x337c5ad000000,0x185f14400000000,0x56a0a0000000000,0x4db357c000000000fe,0x2ee921c0000000000019,0x1947c000000000319280,0xfad00000000000dbb2d6,0x50000000000f68659498])
    | 8 => (joinWords [0x38be000000000019a,0x1c061400000000000031,0xfe060000000000666d60,0x8500000026c61ca6ecd6,0x80000000000000216f00,0xe388000,0xe947900000,0x1688000000,0x3709f654f000000000,0x1ed0cb14f00000000000,0xa2be000000000001,0x1fad6700000000000095,0xb6288000000001b84faf,0xf34000000000d53186fd,0xc0000000000011f4fc10,0x23a9800,0x4db360c0000,0x8e9c000000,0x1abfbd400000000,0x1dde5fea0000000000,0x5b2add800000000000,0x33f24880000000006ea4,0x4472e800000000000002,0x3a74000000000005ae49,0xfa00000000000389d575])
    | 9 => (joinWords [0x635a77,0x59441f68000000000000,0x5e50300000000000f78d,0x2ba200000add5516ce45,0xee0000000000334380c3,0x1bdc40,0xb0a8f121113a000,0x18f9f400000,0xb13168000000,0x1969e477c00000000,0x19ce4e0040b45859,0xf3101cad000000000000,0x7d5f38000000097786b,0x565c00000174ae349d6b,0x43a000006825d52013a1,0xd00000000003a2e577a8,0x199572a2400,0x31fe06084a,0xc0198242afbbcd046b97,0x616667d56be680000000,0x13bc000000050,0xb94f8a46600000000000,0x4ef000000000000e,0x82af7000000000000001,0x867000000000000000ce,0x7800000add551581467e])
    | 10 => (joinWords [0x2308000000000000,0xf4800000000000000,0x6c60000000000038c77,0x36000000000001b5e634,0x800000000000045b5f40,0xdee2000,0x36500000,0xc7fb60000000,0x117400000000,0x79c0000000000,0x2d0000000000001,0xb479b4800000000000ce,0xd62d40000000018bb326,0x36200000000000015b2f,0x9000000000001a7587c8,0xced0f9400,0x1d28f20000,0x2d1000000,0x24080000000,0xcf5ef78000000000,0x6a313f200000000000,0x30695650000000005b28,0xb9bc680000014b459087,0x2114000000040540413d,0x980000002e6d31848ca5])
    | 11 => (joinWords [0x2,0xa1b409a000000009733c,0x45342400000000000026,0xf92e00000000000011d6,0x9400000025ae57dab01e,0x80000000000005edfbc0,0x921b7e604320000,0x17b7d400000,0xb20be0000000,0xc0788e400000004,0x51f4211cb8000000016c,0xeeb0858c000000000001,0x4e0cd68000000002f536,0x911a4000000000000000,0x75200000000004205d63,0xd000000000497ca66488,0x267f000,0x2963a40000,0x6178000000,0x15d0000000b,0xbe823d89a78000000000,0x1336800011fbe355,0x87e69c90000000000000,0x3356000000000000dc8,0xd32400000000000000e3,0x8808d7ccd37b7adbbbcd])
    | 12 => (joinWords [0xc75a9800001a4752ae,0xd49ec40000000000001c,0xce7c0000000000001859,0x890000000000000bdbea,0x80000013630e45c21b40,0x30b28a000,0x30a491500000,0x17851828000000,0xc1400000e75,0x9af356fb7a003d29f1a2,0x1ad61ae5001f7e9e3e20,0x807198800002b9ee01cf,0x4e834000000000000267,0x22a0001bf37dff4c4edd,0xe0000000000000c75980,0xa6410,0x9544257287488c9a0000,0x5d880000d1,0xb7c4e6aeb3b180000000,0x8276e94000000000,0x69400000000000,0x14f27b0000000000000,0x9be11800000000000050,0x380400000000000617ba,0xf0000000025ccf114d08])
    | 13 => (joinWords [0x105fc85000000000000d,0x654e680000000000002c,0x80b400000c6be0d3498e,0x4d00000000003fc5b8f0,0x4d5ef40,0x174d54ad7bffea000,0x139978290690b9c00000,0x96af80000000,0x56a770000000ab,0xb0b3c8697d47deee1c3d,0xa72613fd00000000d35f,0xf341a480000000a172bf,0x1dccc00000e75e5aba44,0xba00000055d856498b8,0xa000000000000090fb28,0x1a706261f3d5b400,0x840bac7a0000,0xdc4a9000000,0xbdb7a80000000,0x1067cf888000000000,0x5b3792c00000000004,0x19f3e220000000000019,0xda1f0800000000000c1a,0x558400000000000676b1,0x6200000000000014f37d])
    | 14 => (joinWords [0x31160000000000115,0xa6295800000073619109,0x29e00000000000001403,0x690000000000000c1ad3,0x800000000000060d44c0,0x241a5d9b00de9f2000,0x85e000000,0x338c0000000,0x4fe52000000000,0x25a7900000000000,0x7e937c0600000000003f,0x4962e300000012d72f9b,0xeb0f4000012d7b3f3b66,0x56c000000000062d2d0c,0x5000000000493eeef7d8,0x4d0bb400,0x174d5081e157ea0001,0x426bf3a950b9b000000,0x90fd780000000,0x53ce6c000000abb,0x962085140022b579c18,0x2dc226700000000add78,0x35992800000000000c81,0x5a60008162b2603b0455,0x5400000000000014f312])
    | 15 => (joinWords [0x1b832a700,0xa24b8a10000000089663,0xf4b67c0000009a84ba13,0xfaf40000096bfb791b30,0xa200000000000007337a,0x8000000000000556ea00,0xb960000,0x5cb000000,0xb6e348000000,0xdaf316c00000000,0x7280000000000,0x35189eb000000000030,0xec6951000000000018b6,0x53b4c0000000000fc4a7,0x1580000000000029c178,0x70000000000000001dc0,0x1b84a426d547d000,0x1e6eaa0000,0x19a0517e6bc000003,0x9d4130e207ba80000000,0x1214000000040,0x51d290e9a00000000000,0x2348e3b000000000030e,0xc6951000000000018b65,0x3b4c0000000000002c43,0x680000000000000060d1])
    | 16 => (joinWords [0x1ca000000007c6e8,0xfc5994005f6f0737cd33,0xa3bc000000000045698a,0x560000000000346e2041,0x1a37102080,0x67af7b4004,0x71ea0d828ad8a400000,0x1c63e350000000,0x133c00000000,0x2db8860000000009,0x2378e2ef0000059ffc45,0xb61720800000000000dc,0x3612c000000000003b30,0x47c000000026c618c0a5,0xf000000000001c09d718,0xb928d99a2aac00,0xfd1652dc0000,0xb3ff88b85cf410000b1,0x33a7dc0efb4a00000016,0xb33a7d49cb000814adde,0xf7457e17000000000000,0x4850000000000000,0x242800000000000a70,0x5e1c00000004296faec2,0x2a000000023cb9306625])
    | 17 => (joinWords [0x167eaa38000000000000,0x453ac4000012d7ae466f,0x6022000120d2edd79cda,0xf3000000000000000267,0x800000000000e049b200,0x144a4bfa3b8e96000,0xbe83f65ec1b9100000,0x837c91c108000000,0x8966e838c4800000000,0x6c8000000026f,0x9ac87430000005d2b8db,0x924cf4800000000000db,0x219080000005c913e482,0xe2a00000000000014272,0x50000000000000002328,0xc07089400,0x144a4bfa09a44a0000,0xbe83f658865e5000000,0x1274d85f26b00000000,0x249c42b83c00000004b,0x43ef8d2f80040706c3ed,0xcc7d2980000000000010,0x3edee000000000000dc9,0x605400000000000718ee,0x64000006e1030ab6485a])
    | 18 => (joinWords [0x1033aa6800000008dadb,0x5691b00000000000a63b,0x8bec0000ea57b371b8c1,0x110000000000014e9cf3,0x14b499212bd740,0x356c3b2c488000,0xb51df27e900000,0x8f30b49838000000,0x13bc000018d8,0x7b4a41138200017b3ff5,0xcb7388d90000066444ce,0xb0c634800926120a12a5,0xc33a8006e0694f50ee28,0x59a0000004d43680a243,0x200116987b0d8b90ecc8,0x157907cb1bf8800,0x4b99e2690d20000,0xba59638953c2d000000,0x12e65af81b480000000,0xd51ca3c000000000,0x29b24e00000000000,0x14c45b0000000004938,0x85707800001b6d31a5b6,0x282c0000000507c1a693,0x800000b3ed01532b455])
    | 19 => (joinWords [0x2af20,0xf5625b90000000000000,0x10e40000000477d31a,0xaaa20000000000000004,0x8100000000000006ef47,0x4801460f11035400,0x4295a0ee90a000,0xdde8e02deb,0x14f94e1c046410000000,0xae800000000,0xc410000000000a,0x27fae23d000000000001,0xb479ac000000000000d3,0xac3a00000000000c2e47,0x4c400000002028e92504,0xd000000000030b91d310,0xe6c321abcfc000,0x1dbb3be9039d2e20000,0x6208a3a93f,0xb9726ee1b56680000000,0x8f73ce36b1c000000000,0x644dd020000ea57b37,0x4d289d1000000000001c,0x1fb8700000000000093f,0x36c80000000000000008,0xca00000001ab61bfc11f])
    | 20 => (joinWords [0xc7d4000000000001fe,0x9f3c040000000023cc2d,0x24e800000c6c3da4d3a6,0xc10000bd9c21a2d8446a,0x800003322264a4681940,0x3da9e90607c000,0x981823e7d2c4600000,0x11b5f3db4df0000000,0x5c08203831400000004,0xb5882b985200000ae8be,0x84ae69ed000000000000,0xf6c97f0000000002d0d0,0x7f2c80000000020df246,0xf620000000211555fcad,0x20000000000014fbb320,0x4396d700e400,0x54b90880000,0x1f0ea9c0591000000,0xb6e3680000016,0x1e4227f69e80b6c41962,0xa20055a3c00000000000,0x1d982830000000005a8d,0x5eb80800002cd6d4b9a0,0xb8f400000000000413f1,0x740000000286414fef01])
    | 21 => (joinWords [0x18df8ff0000000000000,0x5b71a40000000000054b,0x951c000000000b63b202,0x5b0000000000000bbffa,0xc2e49700,0xaba794b87b74000,0x79ae00000,0x2c2a35109e7c8000000,0x8a812b7964800000000,0x5a3d87000000055d3,0xca5ba4ba00000000cd02,0x909d7c000000000000a7,0x61f0000000032b66c3b,0x7d6000000000077c294d,0x10000000000000047290,0x28a4400,0x3340a2ff3700000,0x23dc0ce4a5b002059,0x67efe0c96fb480102c9d,0x8492dfd89e4000000000,0x501ef3800000058547,0x7a59a1d00000000b1332,0x3608e0000028faa8063c,0x82f000000003daad5333,0xd000000000004fd6a529])
    | 22 => (joinWords [0x2,0x9eac87d0000000000000,0x377b500000000018bb32,0xa2620000000000456b00,0xf600000000062ebfd806,0x800000000000053f2e40,0x70c000,0x38600000,0x30b91d0c0000000,0xfc800000096,0x2059a53f5a0000000286,0x578abd75000005a5f85f,0x914d338000000e434e72,0x5a40c000000a5a3105f7,0xf0a000000024d93c1ecb,0xc0000b8f2824630e08a8,0x31ad3bad77b03400,0x18895ba84d86520000,0x34dd229000000,0x152e48e00000000,0xa16c4aa9130000000000,0x9fad4a5200000001942,0xace01940000000000000,0x15d000000005d7062e,0xd4880000000000000006,0x9400000002277aa85475])
    | 23 => (joinWords [0x2,0x25bd46080000000001b5,0xb49ab00000000000c4b2,0x3dfa000000000062591e,0x69000000000030b91d0c,0x28f4b9b9d40,0x2f765e000,0x13fb0200000,0xc2ea78000000,0x5b3df800000067,0x3a1572b2120000000009,0x2f94d1a1000000000000,0x16d00000000000000,0xb680000000000d285b,0x13a00000038743eb5439,0x9000000000001c364c90,0x122800,0xb4e4d79c0000,0x15b2fd000000,0x1c500000000,0xe322d48000000000,0x2c8b4a00000000000,0x337b4ec0000000000344,0x7a4a100000000000003a,0x1544000000000005a3d8,0x7000000000005a25748e])
    | 24 => (joinWords [0x1691979800000000000c,0x780ec00000000000031,0xfe0600000000000016e1,0xf1000000000001530566,0x151bde9100,0xc5b29df0000,0x23cd6cd708d00000,0x2bb4f2aa0000000,0x7c78cb38c8400000000,0xc3b1a5440000000000,0x6225d249000000000000,0xb206380000000037522,0x11b4c0000000000002d9,0xad200000001f1e329f5e,0x10000000136bb21db898,0x4df37c00,0x88e0000,0x423000000,0xc2ca180000000,0xc0780ec000000000,0x820b226600000000005,0xe9cc47000000000002b8,0x3698a800000000000002,0x9d0000000004585ca9c5,0x8800000000005388bcc1])
    | 25 => (joinWords [0x11c6,0x42cf71f0000000000008,0x1a101400000000000708,0x3306000000000001f129,0xb3000000000001aae940,0x8000000000109ed21b40,0x4daec876e2a000,0x650f38d700000,0x2be9f9d48000000,0x1259fb41400000000,0x40ff54a0000000000,0x2d2240d000000000001,0x4e043e8000000003ce0f,0x56e400000094e0039f9,0x484000000000a40fd53a,0xd00000000002102eb1e8,0x1259fb41400,0xafa7e7520000,0x1640c6000000,0x87b7371d700000000,0x45e29a546800000002b,0xab88bf73000000000000,0x16cd210000000000014,0x6349c000000000011813,0xa870000000000091f8f8,0x5800000000000337fba7])
    | 26 => (joinWords [0x173ce,0xb7c5e448000000000000,0x1708000000000000000,0xb84000000001ed524581,0xaa00000018639d7bba81,0x8000000003b94ce37a40,0x40cf26c000,0x137c9200000,0x208f9b578000000,0x131bca89800000073,0x608d51ed200000000000,0x18ec5a000000293500,0x330a86800000000000e1,0xbc848000000000000251,0x9000000000000015a79,0x4000000013f9614b0360,0x8db03d9cdac00,0x6d92d860000,0x3835e33000003,0x6da738681cc380000000,0x7c4928c0000009f6,0x64550763400000000000,0x355d2a40000000008acb,0x51cc48000000077ebdad,0xb28800000004ea2a19e6,0x3c000000000001f1da20])
    | 27 => (joinWords [0x19beeda8000000000000,0x5edfe400000000139a8a,0x291a0000000262e16230,0x16000000000001857faa,0x800000000000bc565140,0x139a8bdba2000,0xd34bdffd900000,0xb64168000001,0xb4a82f5e7800000002,0xb989df6d9c0001b2d290,0xca569d5e000000000000,0xecd09100000000000000,0xb6800000000000000c,0xbac000000000001d9bea,0xf000000000000f88f7b0,0x939d9524e8400,0xd11e92840000,0x9cd451445000000,0xb1bfbe0ca700000012,0xdbea8548e58000000000,0x8ad314ac00000000005,0x3d590fa0000000000000,0x472c000000000000037,0x16240000000000002505,0xe0000000000050236f26])
    | 28 => (joinWords [0x24887,0xe43159e0000000000000,0x56a7700000000000fe49,0xb380000000024e032f2e,0x9e0000000006da081b0d,0x8aab91547380,0x3981334b2172762000,0x1ef59a8fc7a00000,0x4d8118d460000000,0x81f75d000000000,0x13a94e2e720000000000,0x206797c000000013170,0xb2338b0000000056f872,0xd50bc000000001fd1669,0x1dc000000000000121e8,0xe0000000004ad6be4870,0xbac3fbe0abd800,0x5c946d3d84ca0000,0x465000000,0x1b929c900000000,0x3712a4000000000,0x2f6dea00000000004,0x260dd120000000000000,0xb66b0800000000000bc8,0x6a7400000004c5c9ff82,0xf400000001c85d9cc5fd])
    | 29 => (joinWords [0xa79cd8000000000008,0xfe43c8000000049ae53e,0x153c0000000000000004,0xcf0000000000000a793d,0x80000000000076606a80,0x31f50e000,0x55e1f0e0a22b00000,0x13fd8c17fce0000000,0x1f89d555c00000004,0x30dece197c0000000000,0x18eaee000000000000,0xbdbf7800000009687df,0x1ba2c00000003daa48b0,0x34e00000000000018eb0,0xf00000000003f13aaad0,0x11650f11800,0x430dec8491c0000,0x735b369b000000,0x1dc80000000,0x81f61900000008ab,0xf238c770c00000000000,0x36c8688000000000872d,0x73fea80000000001fa2c,0x52680000000000002dc3,0xd400000001a5e0a3fab5])
    | 30 => (joinWords [0x8e,0x62237018000000e55908,0xffd6bc0000000023995b,0xbe860000000000023ff0,0x730000000000011ff84c,0x1d36013140,0x44ee10ab1fe000,0x2e5c7916ffe300000,0x13a7bb6e3c38000000,0x43db9b651800000000,0x6b413b4000000000d,0xb41012f2000000012680,0x16bb20000000161e5e08,0x37f08000000050c65670,0xce400000000000014f3a,0x200000000e42ece62ff0,0x81f885400,0x7b20000,0x1f12dc1000000,0x1435a477e0900000000,0x7bf15d4000000000,0xfc8684e200000000000,0x36c8ce900000000003f2,0xfd3d280000000000005b,0x346800000002b5bc2a33,0x6a000000490ef5208e3b])
    | 31 => (joinWords [0x1fb0000000000000,0xc140000000000b4e4,0xd79c000000000068dc40,0x82000000000030ec6951,0x1beb80,0x5e4830e000,0x34000000,0xc75740000000,0x1789ac33800000000,0xd9210b040000000000,0x33f000000000000,0x1b180000011734abb,0x357cc0000000000b64c1,0x1d600000000000015893,0x6000000000000e835190,0x5dfb5400,0x2d9a260000,0x69f66687000000,0xa01a18000000b,0x9f1a94eb398000000000,0x7ec00000000000,0x1835160000000000011,0xa4c2e80000000000004b,0x126400000000000027f2,0x46000000390d38760bdf])
    | 32 => (joinWords [0x12d0,0xfbe2cdb800000000000b,0x47cc040000000000066f,0x813a000000000000006a,0x61000000000872a3fde8,0x800000000456274c6080,0x3e1bef77142000,0x3ebd6ba42ba800000,0xf893fc0000000,0x38e0e40fa400000000,0xe9440000000000,0x36d29b9000000000000,0x6702880000000000000,0x13c0000000001cc2652,0x55400000001f1e33406d,0x300000021ad8d6c6d7a8,0x7278cefe7f800,0x6cd4475e72940000,0x2f20682000000,0x100822bf6ec80000000,0xc840818000000000,0xa1fbb0c600000add503,0x7ca92a10000000000000,0x7337c800000008f35b5d,0xde1000000004941c4258,0x74000000000050fdd888])
    | 33 => (joinWords [0xde5,0x80186f8000001034637,0x33f41c0000000012ba46,0xb6de0000000238c85937,0xda000000011c642cf7d2,0x5bc1bfd73000,0x5a3f964000,0x27511773bf500000,0x2c3b3a62373d0000000,0xd2800000000,0x706815400000001f0,0x5da307a10000001f5eb5,0xd1bab3800000116a26fd,0x34bc0000005c946ccd3,0x2e2000000000bdfad2da,0x300000000071c5a78f20,0x15787c382854400,0x1c703ebbae0000,0x3e86a406df61000000,0xbdbf680000000,0x9283884873c000000001,0x6c7628dce0000003baec,0xa47d8220000000000000,0xc2caf00000000804115f,0xa1fc000000000006ab4d,0xf20000000000036c6e69])
    | 34 => (joinWords [0x39bd55,0x7491869800000000000e,0x21280c0000000350d259,0x531e0000004b5d68091c,0x130000000004ae9036cf,0x800000007bd66a118580,0xd04df3efc01e2000,0x1ef59a8fd5000000,0x71c1c84348000000,0x8a7e243cfd000000000,0x10a140000000011,0xe6303407000000013170,0xb39b308000001579eca0,0xe96a400000002b7b5197,0xf9200000030eabbcae91,0xd000004b5fdd03c37688,0xfd800,0x6d40000,0x3211a9a000000,0x137c0a2a64480000000,0x38e0e9c084000000000,0x40cf26c000000026f7,0xd910789000000000001b,0x64869000000008e32164,0xe58c00000081c7a91e3d,0xde0000000000038b3743])
    | 35 => (joinWords [0x3,0x46e204100000000001a7,0xd997d000000000000001,0x5a80000000000000005c,0x8c00144ed4a778f4ed0b,0xfc80,0x1ed81cf3fa000,0x1d8527200000,0x9624c0000729,0x1a0d9f6d39d400000000,0x5432e580001cbb844,0xf271b4ed000000000001,0x85777c00000000001883,0xb8fc0000000000c44ba,0x89e000000000062d94ef,0x80000000000316ca7698,0x16f0400,0x1fba380000,0xdba84000000,0x7f8f600000000,0x56cec4000000000,0xc3b1a4b0000000000a5,0x683700c000000000837d,0x5ec90800000007bd66a1,0x1c3c00000096df55cb7f,0xbe0000000238c85bee66])
    | 36 => (joinWords [0x185277a0000000004165,0x7434240000000479adae,0xc688000000000fe24f47,0x240000000111c399020b,0xa9726640,0x7e4000,0x29900000,0x2d12ba470000000,0x1a23d250800000000,0xc2e474c40000000000,0x6942d89d000000000001,0x79207a000000000000c2,0xbc3c00000000000c2e47,0x4300000000000000003f,0x20000000000000001560,0xc0786f000,0x66f5fb80000,0xa4f4cbb8c000000,0x27600000000,0xcded3b0000000000,0xb4e4d79c00000000005,0xb2608580000000000000,0xac49a000000000000002,0xa30000000000000000ba,0x38000000000d6893def9])
    | 37 => (joinWords [0x7b,0x60726fc8000000000000,0x63fdb00000000000001f,0x71820000000000035597,0xc9000000000001b62f9c,0x800000000000b3c2b440,0x669b0da000,0x4ec00000,0x21c8000000,0x185c8e86000000000,0x641daf80000000000,0x337b4ec000000000001,0x50cbb9000000000000b4,0xdb3c80000000000002db,0x8e6000000000e6132921,0x600000000f8f199f9498,0x373547655c00,0x16745e76a20000,0x1c85d9831be000000,0x24892773d8c800000000,0xc2e4d08000000000,0x5e3e48400000001da7,0xd68c5b50000000000019,0x76e3000000000000c2e,0x4b64000000001a5c4cec,0xca000000000000000481])
    | 38 => (joinWords [0x11b6,0x7b357d80000000039b1,0x34a7c8000000046d81ec,0xeac600000040e3d48c45,0xec00000000b9cf0f536e,0x4565b747b40,0x1291e000,0x11596dc81500000,0x662830f1e8b100000000,0xae000000000,0x8720000000000,0x29bcd700000000008eb,0xb1066c000000009d445d,0xcb314000000b0ece9849,0x76c0000000000000002b,0xa000000000001c084d50,0xd574a0400,0x1ed82ac1e20000,0x355dca1000000,0xf82ed0174e80000000,0x13b0000000002,0x37b5410c600000000107,0x54b6a7c0000000000000,0xc7d40000000000000001,0x8960000000001ad12783,0x2a000000000000006788])
    | 39 => (joinWords [0x402ee0,0xff4534180000000041be,0xaf62c400000003daa48b,0x61e0000004b6faae2e6,0xdc000000011b607c8d9b,0x4396d687640,0x2becc963f18000,0x7fc000000,0xf6a922c0d50000000,0x4396d673b400000000,0x5b00000000000,0x3210fe6000000000027,0xf825550000000004798c,0xcdd000000004c5c2ce4,0xe6200000055e7b28182e,0x500000001312fc4ceda8,0x78c922facd400,0xff82e9040000,0x3aa000000,0x16d00000000,0xc846818000000040,0x208b0042a00000000000,0x2a19772000000000001b,0x64321000000009b5d91f,0x4124000000001ad12e96,0x220000000000036c9062])
    | 40 => (joinWords [0x87,0x2a78eea8000000004562,0x83279800000000000000,0xd5e2000000000000006f,0x71000000000000000276,0x43953c63a40,0x21f04722c2000,0x18f9f400000,0xf86fbdb81a8000000,0x8ef4c7b83980000009a,0x919f4a3c5a000000000d,0xd4885b2d0000000007e9,0xf0d84300000010c0dbc9,0x796b8000000001c803dc,0x84a000000000fe985c8f,0xa0000b043a37ceb9e210,0x3d116bfc4800,0x40a05340000,0x96bd7a5105662000000,0x19bdb0200000000,0x2c70c000000000,0x47fe4ba00000000000,0x23ff2820000000000015,0xcb96000000000016895,0xd2380000000000054397,0xcc00000001ed524578a7])
    | 41 => (joinWords [0xfff,0x21cba698000000000007,0xbc3ac400000000000019,0xce4e0000000000001562,0xbd000000000497cbd310,0x800000005c8b6ce2ef40,0x3ffcfa8323a000,0x16cdc800000,0x947788000000,0x24be53468800000000,0x2d9cbc0000000161,0xe7665929000000012432,0x95c09a80000000000004,0xfe7f000000004c07c0cf,0xcc20000000000000e70c,0x400000000000006e7aa0,0x42df5000,0x29fae20000,0x185dfc000000,0xbde4600000000,0x185c8e988000000000,0x1bbda60000005acce,0x2dc776b000000000001c,0x5db31800000000000e31,0xc6cc000000001dcd4cd5,0x6e0000000010e5fd9d51])
    | 42 => (joinWords [0x6b,0x462da6100000000001e2,0xab9a04000000000092d1,0x3024000000000f6c2764,0xe20000000000019a6c36,0x800000000000a31cd600,0x5e481e8000,0x2066ad800000,0x1530a760000000,0x63ea0000000000,0x59e1ee40000000000,0x2bd8369000000000000,0xf7e2ba800000000000d5,0x7728400000000000669c,0x35c000000000003211a0,0x6000000000001033c9b0,0x63fc0c00,0xa8dbfb020000,0x4602b6b1000000,0xc2cb480000000,0x3f71c0000000000,0x1fe12000000000000,0xcfb470000000000000,0x687b380000000000005b,0x20cc0000000000bc4d61,0x9c00000000006c908582])
    | 43 => (joinWords [0x18f9f4000000,0xc7fb600000000,0x2c4d0000000000,0x1fff2600000000000,0x18eb530000000000000,0xc7f8180000000001f10a,0x7508000000000000243f,0x5c0000000000456a5d72])
    | _ => 0
  (limb >>> ((i % 28) * 73)) % (Nat.shiftLeft 1 73)

def negativeSamples (i : Nat) : Nat :=
  let limb : Nat := match i / 66 with
    | 0 => (joinWords [0x32fa0000,0x33d000005f200000cf8,0x17d0000033e00000,0x5aa0044bd4c0003a4b80,0x33d0000e92e0041f8,0x8c000019f801116b7002,0x25ea6000182840003073,0x80112f530000e9b80033,0x59ac0066b35800cd66b0,0xe92e0044bd4c006c3,0xcd800060e70000056200,0x1d374000019f800060e,0x70000e8e60044bd4c000,0x17a8000028b000006c6,0xbd8000017d00000,0x2f6000006c400000b580,0x1b1000002f6000005,0xa600000be800001b1000,0x2f6000006c400000be,0x800001b1800003620000,0x5f400000d8c00001578,0x28b0000051600000,0xbd0000017a0000036300,0x6c600000d8c00001b,0x1800002f4000005ea000,0x1e6900000145800002af])
    | 1 => (joinWords [0x16b0000,0x2d6000005e80001aca0,0x353a00006a980020f,0xd18000196b0000353a00,0x6a980000e970087728,0xa010de002000065f4049,0xf3f50086f00101016aa2,0x21dca280405aa88093e,0x7ea00083f3400107e8c0,0xcb580001e7b00083f,0x46000079ec0000d60800,0xbd000032fa000e567,0x40000d6080001aa60007,0x213e000074dc0000d530,0x3909f00083f4600006,0x9c04d28030003bf8e40,0x3582000065f40402c8,0xd000390b1010de002021,0xbc0040020fd180001aca,0x40072162000074940020,0xd570087a1310000019e8,0x251c6c40000e970003bf,0x8e4000353d000065f404,0xa38d88003bf610000019,0xf0000033d0000d652000,0xbd40083502000074b8])
    | 2 => (joinWords [0x381d0000,0x703a0000063600000d90,0x354f00006b2c0000c,0xb640001aa78000357100,0x7a12000005f00001aa,0x78000018d000002f8000,0xd5cc00000c78000018d,0x8000031b0000d5cc0001,0xaa78000354f00006a9e0,0x63c00000b5800032,0xd900006a9e0000063c00,0xc6c00032eb0000031,0xe0000d6540001e848000,0x357300006fd2000005f4,0xc78000018d00000,0x2f60000cb640001bf480,0x3573000065d60000df,0x5c000197580003573000,0x31e0000063c000196c,0x8000354f0000031b0000,0x63400000b5800001698,0x2d3000005a600000,0xbd8000017b000002d300,0x5ac00000b4c000017,0xb000002f6000005ac000,0xb58000018f00000363])
    | 3 => (joinWords [0x16a0000,0x2d4002236b000364390,0x897aa0000033e03d0c,0xba00000b540e713ab00,0x60320000c064099cc5,0xe00003cc2800e5c1404c,0xfcfb0003970500067784,0x79850000f30a0001,0xaca4000017a00006fce0,0xe07400000c680003c,0xf700006fce0000df9c00,0x1aca80003d09000002f,0x60000d5c400000bd8000,0x37d700006fae0000d654,0x1c0e8000357100000,0x2f60000d5c40001e8480,0x35710000031a0000df,0x9c0001e7b8000381d000,0x6b2a0000063400000c6,0x800037e900006fd20000,0xd5cc0001ab98000016a0,0x6b2c0000cbac0001a,0xb9800032d90000703b00,0xdfa40001beb8000381,0xd0000031e0000d5c4000,0x1c0ec000018d80006a9e])
    | 4 => (joinWords [0xf4302d8000,0x31b000006360033bc20,0x7dcb2000060a10019d,0xe0e0001c0e8000014580,0x7498049dd2d00001e6,0x14000019e80006032000,0x6320946f3240003cc2,0x820441a40000c0640001,0xd3800088b5a80112f540,0x5ec00000bd800001,0x7b000074bb0000d60c00,0x1aca80067784800002f,0x60000e8e400000bd4000,0x17a800002f50000d60a,0x1974c00783e480007,0x390000e02a0001830c0,0x3582800002f5000006,0x320001beac000380b000,0x5bb303a339ba0036438,0xc00037d4820437ed0022,0x5ea60044bd48128e0ec0,0x26731e2001cb82807467,0x51800897aa00106a0400,0xd53000000c680e713a,0xb026aa76803a339ba000,0x1c068006c871800cef97])
    | 5 => (joinWords [0x3061800f,0xd26adff14b800000be0,0x17a800002f800000,0x5f00044bd4c0f5418e00,0x2f60000cbac000198,0x6c000017d000002fa000,0xf3980946f29c00032e9,0x81e9ccdd001b0e160001,0xd2f0000019f800074970,0xe93000000a2c00001,0x9f800074970000c18600,0x1d25c000306180005bb,0x30000cba600000cfc135,0x53b30000749700000518,0xcfc000017c800ce,0xf07000005f200000be80,0x17c8000033e0019ac,0xd75bfe2a8eb7fc540000,0xcef070000d60a0001d25,0xc00032a28000033d001b,0x21c800361c3800030738,0x2f50000063400000,0xc6c000018d8000033e00,0xe0740001c0e8000381,0xd0000703a000005f0000,0xbd400037c4800002f8])
    | 6 => (joinWords [0xe713ab0011,0x2f530000c18a07389d58,0x128e35080006ae60000d,0x65807a1e352419006b00,0x2ae000005a800445a,0xdc0003a8181e873c304c,0xe62ed5a00bf700e87ad3,0x5b900000c2160001,0x97d00003019000d870e0,0xc0f00001ac1800001,0x7c800070160000df9c00,0x1bf440f4302e80005bd,0x7000005f4079bf7f0000,0x1a001d19cdd039c4dd6,0xc68000354e800cd,0x6220000df9c0001bf440,0x18e80005b4a0000c0,0x640001bd8c10220e2000,0x60780000f4680001e8d,0xe8ce6e800079850000,0xc064000196b00002deb8,0x26aa76604d54ecc0001b,0xeb413398bb000e5c1400,0x19dee600000bd4000306,0x2800060e7000005f2000,0xbe40003a4c40fd8863])
    | 7 => (joinWords [0x2dd9800d,0x90e30000df5c00335800,0x3a6f0000033e0000e,0xa040001d2ec0003a81c0,0xfd791082f41de6073e24,0x9a07ebc99826aa766000,0xe0740036438c000380b,0x6fad000006340000,0xc6c006779581ce26ed0,0xcbf40001a9500072d,0xe8800002f803a33a8c07,0x46736c000019f800060a,0x1001b21c60044bd50000,0x37e700007a12000006c4,0x1ac2800032a200112,0xf53001b0e1800000b500,0x18d80005b90001b21,0xc60044bd5000037d5800,0xcea1b00225ea807a1e34,0xc006c38580006fab0000,0xe976073873b8000019f8,0x1e86eb404ce62ec0001b,0xd8c0003a810000750200,0xdf5712b6345c0003ce,0x5800002f90000c0f0003,0x3bcb0000357280006a9d])
    | 8 => (joinWords [0x2dd98011,0x2f530000df1208056800,0xf383c58204de940020f,0xcd009a212a00003a6e80,0x75010000e92e0001d4,0xc0e70ead826727c1039,0xc3098003be260000380a,0x801116b70000e02a0033,0x6d5c00037e6800075010,0x1e23d00044bd500088b,0x5b826727e80000df5009,0xa800c6b417a5f01ce275,0x60019b6b00001ab94000,0x3582826ab16100225ea4,0xab0133967b80000,0x2d10000b76c08052ac80,0x3a8180005b4aad05e9,0xc400000a24006c38701e,0x7078e0000d60a0001c05,0x400037e680006a790000,0xdf9a0811071298c69520,0x6032040296360001a,0xb9400037d581ce275600,0xf424000196c0000017,0xc00006fad0000b766000,0x1ab80119edbf01ce2758])
    | 9 => (joinWords [0x1448000,0x2f50000ea0600445adc,0x88b368000031a0000e,0x9bc0001c0e8000017b00,0x106a4d0000df0e00390a,0x800003a8080006ae1001,0xc84f80001d37400037d5,0x80007039001e0f920001,0xbe1c00783e4800070150,0x5ea00000bd000037,0xe6000002f50000d4a800,0x1d2e400037b181d19cd,0xd001b21c80001bea4007,0x21408000747300225ea6,0x41a9c40088b5b81e87,0x96600224042080dc8580,0x168800cd66b000005,0x5c00016ecc007d77f000,0x60c00019de0e0746737,0x40083f12001116b80022,0x5ea600336b1c00897aa0,0x7038001b21c60044b,0xd4c0e8ce6e801116b703,0xa339ba09470760006cb1,0xc000d9b4803a339ba000,0x1ab9413558b0d37fef11])
    | 10 => (joinWords [0x32eb0000,0x610c00225ea80001d404,0x358280006a780000d,0x5380001a950000357080,0x65d30000b7660033bc,0x200003a80800cd66b000,0xe9300001a950000354e,0x2f804a379500946,0xf29c11bb2b3000003190,0xd60a0001be2400035,0x82800065f80000cbee00,0x16f60133f3ec0000031,0xa0000d6540001beb8000,0x37e900006fcd0000d654,0x1ab8800037e700006,0xae0000006360001ab840,0x18c80006ae10000d6,0xa00000be000001b2000,0x340000005f200445ae,0x307400006a540000,0xcb600036949000677840,0x65d30000c1860001b,0xd8c000357100006ae100,0xdf980001ac140003d1,0xa000002f50000f468000,0xc64006c386024ee968])
    | 11 => (joinWords [0x18d8000,0x28c000006800001d374,0x18c800074e00000f,0x4240001d37400032d800,0x31d0019acd80001d4,0x4000018f0000031d001,0x9acd80033bc1c000380a,0x800074dd001b0e1809aa,0x9d980003a6e800002af0,0xca860001828400037,0xe680006f870000ea0200,0x3359b00066b360000701,0x50000dec60001beac000,0x2db58000610c0000ca8a,0x1e72c006c38600006,0x32001b0e1c0001bf340,0x306280006f89001b0e,0x1600000c6c0003073800,0x74bb0408838800000cf,0x4006c8718011166d0000,0xca8800016f629c0ad930,0x6ae10000d5ca00019,0x75607ebcac000060e800,0xd5c20044bd5000897a,0x980006b2a0000f3dc003,0xf0b44000357100006ae0])
    | 12 => (joinWords [0x1a00000,0x6fcd0000cba609aa9d9c,0x3a4c000003400000e,0x9ba0001830c000018d80,0x60a00000e92e00361c,0x300003a4c00007503000,0xe92e00000c640003062,0x800060a10000063a0001,0xe7b800037c48000033f0,0x63a07389d5800001,0x9f0251bca8a70149cc09,0xaa9d98000380b0000033,0xd000006800044bd50000,0x37e68000033d04d54ecc,0x1bf34000380a80006,0xf89000006ca0001839c0,0x37e680112f5300225e,0xa809471a84000018d000,0x65d60000cb6400000c7,0x80f5418d80006fae001f,0x71a80001c0e8128de540,0x6fce001b0e1800018,0x42c006c386000d870b00,0xea040001830c00037c,0x38000033f0000e9ba094,0x6f32400030740000031b])
    | 13 => (joinWords [0x897aa0000,0x6b060000e02c00336b24,0x897aa00112f530000d,0x5cc0001aa78006c38600,0xd90e30019b5900001aa,0x780e7099e80000362000,0xd5c40001ab88000352a,0x74de0000e9760001,0xd2f0006c87180006a9c0,0x3a339bb05e8777000030,0x8580006fce001b21c807,0x467374000017b0000033,0xe0000e9bc0001d408000,0x37e700006a520000df5a,0xd8800032fa00007,0x9ee0000f42400000cf80,0x19f00006ae50000d6,0xc00016e400e713ab000,0x7a340000cba00001c05,0x8000303c0251bcc90000,0x55c0001e8d00066b110,0x5bb30000cb5905e83,0xb4413553b3417a0ef504,0xd54ecc074673740e8ce6,0xe800e5c140000b766000,0x1839c13553b380007498])
    | 14 => (joinWords [0x2db58000,0x5b6b0000b6d80001beb8,0x37e6000f07a60000e,0x2c0001bf38000380b00,0x6ae281faf2ae09aa9d,0x9800037d580007017039,0xc4eac0001bf380e713ab,0x6fce001b21c60001,0xbd8c0071e93800075020,0xea040001d4080002d,0xd980005bb303a339b600,0xb4c000017b00006fa,0xb0000d6540036438c000,0x2db580006b060000e976,0x1ab880003583026aa,0x7660000d5380001ac200,0xe713ab00006ae20000d5,0xc400361c2c0003571000,0x74de0000e9bc00000c6,0x80003a8100006ae50000,0xd53a0001bf3a07ec4310,0xfb45a0000cb594dfa1,0xe88006c87180006a9c00,0x680003643900e8ce6,0xe80006fab0000067e003,0x6438c00037d680006a9d])
    | 15 => (joinWords [0x18c0000,0x6fcc0000d4a800019510,0x354c80006a980000d,0xf500001ab84000357080,0xf08580409dbc80001d3,0x740f4302d800cef08000,0xe93000445adc000353c,0xcef0800222d6e0000,0xc64007d4f900006fcd0,0xdf9a003ee6200088b,0x5c000cef07000005ea00,0xcf40003a6e8000750,0x10000df9a0001d40c000,0x37c4800fc8280000df98,0xbd0000019e80111,0x6b8001b21c8003c1e180,0x158800d90e40000e9,0xbc0001ac140002dc8000,0x7a340000c06400445ad,0xc0003a81000070150000,0xf468000180c80e8ce6e8,0x2d100222d700041f,0xac00002dd982014b1b00,0x1dfb0808052c70007d9e,0x200006ae50000d5cc000,0x1bf4800037e880005b4a])
    | 16 => (joinWords [0x837e48000,0x6fcc03a339ba0001c054,0x37e6800070150000d,0x5c20044bd5000037b180,0xceaab0000df9a0044bd,0x50000017a00006f63040,0x9bd260001d4040003a80,0x800075010000ea060033,0xbc1c13442538000028b0,0x5ea0001be1c006c8,0x7180006a980000e8e600,0x1ac140088b5b8000749,0x70000d5c00001ac14000,0x357080006b050000d4a8,0x44bd4c006755600112,0xf530402c72c00000c600,0x14600006ae00000e9,0xba0001d3740003a6e800,0x3190000ea020001d1d,0x88b5c000074980000,0xd5ca004458a40f4302e8,0xd9b060020d40800418,0x2700088b5b8010609b00,0x222d7000446d600e8d87,0xb00006f890000d4f2000,0x1ac14000380a8000033d])
    | 17 => (joinWords [0x2dc70267,0xe7d80000e0740001c054,0x17c800e427c001c8,0x5400033bd4400677ba80,0x70150000f3dc0001e8,0x48006c87180007015001,0x9de5a0001e6a012774b4,0xd870b001b21c60001,0x95100003cd3824ee9680,0x63200361c30006c8,0x720000654300225ea800,0x16dac0002db60000703,0xa0000df5a0001d1cc000,0x3a3a00006fcd0000e02b,0x12c6d0e00f4302e81e86,0x5d001f86320001d4000,0x897aa00112f530019d5,0x540033be580003a5c801,0x12f540022548200395ca,0x357000006fcc03a3,0x39b8003c1f2400037e60,0x1d19cdb001b21c6003ee,0x3e4007dc588011169100,0xd4a305e8776c006c87,0x20000747203a339ba074,0x673740003528800074dd])
    | 18 => (joinWords [0x251bcc904d54e,0xcc09471a840088b5b001,0x12f5204d54ecc09aa9eb,0x4000019f80006fcd04ce,0x62ee09aa9f4400035708,0x26731780000df120001a,0xc14000380a80006a5100,0xd6540041f9a0000353,0xc00006ae10000b764000,0x1d40400037c380006fcd])
    | _ => 0
  (limb >>> ((i % 66) * 31)) % 2147483648

def supportIndex (i : Nat) : Nat :=
  let limb : Nat := match i / 256 with
    | 0 => (joinWords [0x3e39393d393b,0x3c3b3a39393800303003,0x3131303031033103080a,0x31313003313130033131,0x31310304080a080a0409,0x9090909090909043137,0x2936353004022c353333,0x31300434020433282828,0x32092c2d00002e2f2804,0x2e0031302b2b04040000,0x2f2c2e2b2b2d2c00002b,0x2b28282a042904040428,0x28280404000004020505,0x3232322211623161627,0x27162625262524241b21,0x1620212023031a192222,0x2116161b1b201f171616,0x1e1b1d1c1b161b1a1918,0x151317161315140202,0x13001211110200020000,0xe08040a0b00100f09,0x90d090c0e0d090c0b0a,0x4090208070602050003,0x3040200000000000202,0x2040200000303030302,0x2020000020000010000])
    | 1 => (joinWords [0x2e6204046984,0x4682680484833f708080,0x2b2e0046827581043f70,0x808059697f7e5862507d,0x3f74736357635067503f,0x6c6965627c7b707a7965,0x5d7877763f7559747372,0x7160383839526c503f50,0x63576a703f6e046f6e3f,0x59685763043939576d6c,0x6c6c6b393938386a6a5c,0x3d3b6928655d28285c5f,0x596867042a29045e6628,0x655d28285c6459405e5c,0x4606304046362575050,0x500461600404043a0429,0x29025e5f5f5e385d3802,0x53525d2a02040428092c,0x2d2c28285c285b040458,0x5a595834005756390439,0x2553954395052530000,0x505038520038000000,0x50505138505038000050,0x50504f4e464d454c4b3d,0x3b4a3a49384347484746,0x454443434241413f403f])
    | 2 => (joinWords [0x70a89ba07ba7,0x9c9ca63838579939522c,0xa13775049c576d049968,0x3838a52c7070a470a191,0xa23333a32c707070752d,0x2c355757707070a2a1a0,0x9c9c9c049f9f9e280957,0x2d7070709d2809575733,0x2d339b9c283228332c04,0x20204759c9c9c937b9c,0x9c9c9c9c9b349a049a04,0x99567602579968005738,0x173898573898575738,0x51575138000057005c46,0x82974e4696828068588b,0x95403f7b3f59686c7594,0x4c588193924675926f91,0x904b8f8f6f597e77623a,0x597d74668e662b655d65,0x747d745a2e5e62692b2e,0x178d58743871898c6965,0x628b813f74766c8a596c,0x8976528850506359576d,0x87396459628370623f59,0x70598683623a59692b00,0x655d65855f71855b2e5e])
    | 3 => (joinWords [0x70179c000091,0x75513f759b9c380139ba,0x9b9c0139bb76ba6838ab,0xb9abb99c9c9c9c393838,0x38389b512ba8a12ea43e,0xa8a1942fb8a88da8932b,0xa8a1a8a1b73f3f702ea2,0x702e70a8a13ea8a1942f,0xa87b70a8a13f70a8a1a7,0xb1acb6b5a0a1287b94a1,0x287b70707b707093a2a2,0xa8a158a09370b43f2ba8,0xa72ea1707b70b3a438a8,0x7bb33f3f9c9c9ca67000,0x3857570000a19c383e6c,0x389c6cb2766c683838b1,0xb0b1b07c7c3ba8a1af37,0x2936a85ba8042c703f70,0xa87535703528a8a12808,0xa802047c28aea5ad3328,0x287b2c28ad2d33350270,0xa191a27928a8a12866a8,0xac33ab2caa70a29133a8,0x37043455a7022904042d,0x2870332c70048d332929,0xa2a238a17fa9703fa670])
    | 4 => (joinWords [0xd0cf1c100fcecd040a,0xcccd0acc090909cb09ca,0x9090909090909c90a0a,0x4c8c8c8c8389b9bc708,0xc83856c7c738385604c7,0xc738c73838383838389b,0x38c63e3eacb68d8d9393,0x11a0c0bfa8a85bacb65b,0xaaacc5c4bda491138c8c,0xc39ba3a8b82ba8a12e8d,0xa8932fa03f70662ba8a1,0xa87f663f3f707f62702e,0xa270a82ba8a1a88d93a0,0xc23f3f702ba8a13f7070,0xa270a8c1b0c0bf93a093,0xa0beb4707070703f3f63,0x707062bd382ba8acbc2e,0x5b75707b7091aa3f172b,0xa8ac7b913f3f9c9c9c9b])
    | _ => 0
  (limb >>> ((i % 256) * 8)) % 256

def vertexWord (i : Nat) : Nat :=
  let limb : Nat := match i / 56 with
    | 0 => (joinWords [0x9,0x8f9000617844000608,0x7a20001a440000010007,0x80000c0007fff00199ff,0xff201f9ffff438220000,0x9e44000009c08ff00040,0x8220000407000fff2375,0xfff038000fff23a040,0xfc7fff000de740000,0xdc8aff0002120400002,0x70000010005800080f,0xaab00031005c000b0fff,0xb0001a0400fffa305800,0x90fafb0003a0580000,0x21004400080fafbfffd7,0x100fffd4fbfb0005cfa,0x7ffff830000fff5e0500,0xfff8b0400fff540100ff,0xfdf0500000200580fff0,0xfbbffff21fbff000fdf,0xaff000200500fff20ffb,0xf000fcffff000210040f,0xff030000fff230500000,0xa0400fffd40100fff0b,0x400000dcfafffffdffa,0xfffffde0500fffdcfbff])
    | 1 => (joinWords [0xffff3fff,0x8fffefff87fffdff87f0,0x8c088ffff841999fff,0x9bc400fffe5bbfffff44,0x79100001e44070002d20,0x47fff8388890001a4478,0xfffc3822200050827a00,0x31207c00040fa220002,0x127c4000a00f89000408,0x2220003a4780fffa3a04,0x4000407800fff0c11170,0x4c82270005c827f000,0x5a7c0000021204400020,0x7800008008890001c00,0x7ffff838000fff041110])
    | _ => 0
  (limb >>> ((i % 56) * 36)) % 68719476736

def vertexStart (i : Nat) : Nat :=
  let limb : Nat := match i / 204 with
    | 0 => (joinWords [0xfc3e7f77d4f2fc2ee7b0,0xe9b9ce4b88dfb75db363,0xd674fd173cccb2ac8b19,0xc4307bf6f3baae0b5acd,0xb0ebbacaa8a7a94a2a80,0x9da6c98a5893e478fa36,0x8b6248721382e037e9f2,0x7a9e1761d071dbe6d9ad,0x6919b649896057a5c969,0x58159541474f9354b123,0x46d14431053f4f53b4e7,0x380da34ccd318bf2e0b3,0x2b8a92909e2649423889,0x20c7f1e4731b86919060,0x1705915451134491103f,0xe8370cc2f0ac2809020,0x6c1604c0f02c0700c00])
    | _ => 0
  (limb >>> ((i % 204) * 10)) % 1024

def vertexId (i : Nat) : Nat :=
  let limb : Nat := match i / 292 with
    | 0 => (joinWords [0x64e5c3b7efa,0x3d78e60bb6cd5a3372e,0x1db66b01a3372e1bb66a,0xd193970edfbe7af19397,0xedb3574d193970ddb35,0x68cd92962b15a446a572,0xd58ad223529572b488d4,0xa55cb15a446c14ac5691,0x1a94ab96ab488d7ae5ab,0x15a4469d72d58ad22352,0x992a446a94a6488d4264,0xa911a74c952232a84d10,0x3c88a9c3440f15428081,0xe2a8501a2078a9c36688,0x153e70d103c74e1b3454,0x9192c403172a48b100c5,0xca942c40c172c4031726,0x48b100054a10004c9102,0x20080f06246071e2460f,0x1a2460f140c48f1a0c48,0xc003c189183c50312307,0xd182c50312144030c08,0x2880c142030a10186041,0x418604144030c0028806,0x1828708080050c082840,0x60808506002840608080])
    | 1 => (joinWords [0x66e5c3b6b02,0x13d68cdcb876fa03d78c,0xdcb876da04578d19b9a0,0xe1dc07af1a339ae22c27,0xaf27b372e1dc08539e34,0x66e5c469509eb464e5c3,0x76b09eb464e5c3b6b2a1,0x3d68c9cb8771614798c9,0xcb876fa53d78c9cb876f,0xa53d78d193970edb4a8a,0xf1a329ae22c27af26327,0x2e1bca84f5e3464e5c3b,0x7f09ebc68ca1b8772a13,0xc68c9cb8772a14978d19,0x4b70ee5427af1a3272e1,0xdc08525e3464e5c3b6b0,0x9eba68c9cb877161447a,0xe993970ee44768cd9397,0xedb3566c9cb876d9ab4,0x66c9cb876fa2c47acd93,0x9711a0427ad19b286e23,0x4584cd93970ddac27ad1,0x9b272e1db66b09a3364e,0x5c3b6afa13d66c9cb876,0xd61447acd93970edf407,0xaf19b286e1dc084f1a33])
    | 2 => (joinWords [0x72e1dc584f5,0xe4c6559cb8771613d78d,0x193970ee2c27af263464,0xe5c3b951613d78d19397,0xdddc584f5e3272e1dc5,0x84f5e3a68c9cb88d1613,0xd66c9cb876d613d66c9c,0xb876d613d68cd93970ee,0x2c28ed19b272e1dc5851,0x1eb36555cb8771613d68,0xcd93970ee2c288f5a336,0x4e5c46771613d66c9cb8,0x6f1613d78d19b272e2a4,0x584f5e3466ca9b977161,0x3d78cd93982ee2c27af1,0xa33652dc3b84f5e33652,0xdcb87709ebc66c9cb876,0xd613d78d19b272e1dca8,0x4f5e3466c9cb8770213d,0x78d19b272e1dc5851de3,0x466c9cb877161447af19,0xb272e1dc584f5e4c66c9,0xcb8771613d793d9b2a4e,0x1dc584f5e3466ca8b970,0xee2c27af19b272e1dbf8,0x109ebc68e60bb6b09eb4])
    | 3 => (joinWords [0x72e1dc584f5,0xe3364e5c3b8b09ebc68c,0xd93971522c27af1a3373,0x5dc584f5e3466e5c3b8,0x109ebc68cebb970ee2c2,0x7af19b970ee2c27af27b,0x3aee5c3b8b09ebc68cdc,0xb8771613d793da3372e1,0xdc08b09ebc68cdcb8a8e,0xe2c27af1a3372e1dc584,0xf5e3a68cdcb86f1613d7,0x8d193970ee5427af1a32])
    | _ => 0
  (limb >>> ((i % 292) * 7)) % 128

def vertexList (i : Nat) : List Nat :=
  let lo := vertexStart i
  (List.range (vertexStart (i+1) - lo)).map (fun j => vertexWord (vertexId (lo+j)))

def gateBudget (i : Nat) : Nat :=
  let limb : Nat := match i / 512 with
    | 0 => (joinWords [0xbbaaaaaaaaaaaaa,0xaaaaaaaaaaaaaaaaaaaa,0xaaaaaaaa999999999999,0x99999999999999999999,0x99998888888998888887,0x66698887768766655476,0x66666557666666555554])
    | _ => 0
  (limb >>> ((i % 512) * 4)) % 16

def matchingWord (i : Nat) : Nat :=
  let limb : Nat := match i / 28 with
    | 0 => (joinWords [0xd,0xcfaff000408020fff00f,0xbbffff3e400000020050,0x8280000002100400,0x813ffd000210040fff,0x3e4000000200500fff3d,0x37fffff00fbbf000813f,0xfd000dcfaff000404800,0x20050000020204000,0x210040fff9f99ff0002,0x500fff9c4400000dcf,0xaff00020204000021004,0x439bbffff00fbbf0,0x202040000200500fff,0x9f99ff000210040fff9c,0x4400000dcfafffff9f99,0xfffff00fbbf000439bbf,0x21004000020204000,0x200500000200600000d,0xcfafffff9c4400fff00f,0xbbf00040600000020050,0x2020040002100400,0x200600fff00fbbffff,0x9c440000021004000043,0x9bfb0002005000004060,0xdcfaff000200600])
    | 1 => (joinWords [0xfff8,0x30000fff828000fff540,0x100fff34100000080faf,0xb000812ffd0002005800,0x4058000005cfa7f000,0x3d27ff0005cfa7ffffa4,0x10100000a0400fff0280,0xfff540100000ad2fcf,0x20058000041afefff,0xf8300000001a40000008,0xfafb000100030fff00f,0xbbffff02800000020050,0xbe40000002100400,0xbd2fff000200500fff,0x28000000210040fff01,0x3fdffff00fbbf0004080,0x20fff00fbbffff013fdf,0x210040000be400000,0x200500000bd2fff000d,0xcfaff000405000fffd40,0x100fffb41000fff03000,0xfff028000000dcfaff0,0xbd2fff0000a0400000,0xa4000000200500fff3e,0x4000000210040fff3d37,0xfffff00fbbf000828000])
    | 2 => (joinWords [0xfffd,0xcfbfffffdcfbff0000a0,0x400fff030000fffdcfbf,0xffffdf0500fff0b04000,0xdcfafffffdcfbfffff,0xdffefffffd40100fff0b,0x400000dcfaff000dcfa,0xfffffdffafffffde0500,0xdcfafffffd40100ff,0xf0b0400fff0b0400fff0,0xb0400fffd40100fff230,0x500000f4fbfffffd4010,0xdcfaff0002005000,0x210040000200500fff,0x5e0400000210040fff5c,0xfb7f000dcfaff0002100,0x40000dcfafffff5e0400,0xfff00fbbf00083000000,0x2005000002100040002,0x10040000200480fff00f,0xbbffff5e040000020050,0x8300000002100400,0x80fbfb000210040fff,0x5e0400000200500fff5c,0xfb7ffff00fbbf00080fb,0xfb000dcfaff000200480])
    | 3 => (joinWords [0x5,0xcfa7ffffc40110fff540,0x100000ccfaaf00020058,0x21faeffff8300000,0x1a040000080fafb000,0x100050000dcfaff000de,0x400fff00fbbffff0300,0x200500000de0400,0x200500fff030000ff,0xf00fbbffff00fbbf0002,0x10040000de0400000200,0x500000dcfaff000dcfaf,0xf000200500000fcfffff,0xffdffaff000210040fff,0xfbbffff00fbbf00021,0x40fff230500000ff04,0x40000fcfffffffdeffbf,0x210040000dcfaffff,0xf00fbbf000200500000f,0xdfafffff20ffbffff00f,0xbbf000dcfaff000fcfff,0xffff21fbff000dcfafff,0xff00fbbffff20ffbf000,0xfdfaff00021004000020,0x500fff0300000000a04,0xfff2305000002bfeff])
    | 4 => (joinWords [0xfff0,0x38000000838000fff001,0x99f0008019f900040822,0x4082020004070000,0x406800000212040000,0x21200400020070000020,0x680fff038000fff1e44,0x9e4400000838000,0x9c08ff0008019f900,0x2007000004082020002,0x12040000406800000407,0x21200400040822,0x20068000031005c0,0xa0ffab00080faab000,0x1000580003a0580fffa3,0x440001a0400fff8300,0xb0fffb000b1faff,0x90fafb00090fafb00,0x2005800002100440002,0x100440002005800005cf,0xa7ffff830000fffd4fbf,0xbfff5e0500fff540100f,0xff5401000000a0400000,0x80fafbfff5e0500fffd4,0xfbfbfff8300000005cfa,0x7f000200580000200580])
    | 5 => (joinWords [0x9,0xe44000004082200009c0,0x8ff000407000000dc8af,0xf000be4700fff438220f,0xff9fc400000408220000,0x9e44000004070000009c,0x8ff0009e44000002120,0x400009c08ff000200700,0xfff438220fff23a04000,0x9e44000009e44000009,0xc08ff0009c08ff000212,0x4000040822000020070,0x4070000004070000,0x200700fff237500fff,0x218bfffff038000fff03,0x8000000de7400000dc8a,0xff000200700000200700,0x9e4400fff1e440000,0x9c08fffff1c117f0004,0x8220000408220000212,0x4000021204000021204,0xfff1e4400000200700f,0xff1c117ffff00199f000,0x408220fff03800000040,0x68000004082200002120,0x40000407000000200680])
    | 6 => (joinWords [0xfff0,0x38000000408220fff201,0xf9ffff40799ffff201f9,0xf000608720fff0380000,0x407000000200700fff,0x38000000212040fff00,0x199f000407000fff0380,0x408220fff00199f,0xfff201f9f000617040ff,0xf038000000200700fff2,0x1f9ffff23a040000407,0x40822000040822,0x4070000002007000,0x212040000212040000,0x200700fff201f9ffff43,0x8220fff038000fff0019,0x9f000200700000408220,0x21204000040700000,0x4070000002120400004,0x8220000200700000dc8,0xaff00060872000040700,0x4070000002120400,0x9e4400000200700000,0x9c08ff000dc8aff00061,0x7040000dc8aff000bd28,0xff000dc8aff000de7400])
    | 7 => (joinWords [0xfff0,0x41110fff041110000800,0x88900080088900021204,0x40004082220002007800,0x4078000005c827f000,0x3d207f0005a7c000003a,0x47800000c00070000c00,0x70001c007ffff841999,0xc0007fff04111000,0x6178440006178440006,0x87a20006087a20001a4,0x400fff8380000004c822,0x7fff4479100001000780,0x8008890006087a2000,0x61784400061784400060,0x87a2fff8380000001a44,0x800889000100078,0xfff0411100000c000700,0x9e4400fff0380000009,0xc08fffff00199ffff038,0x9e4400fff201f9,0xffff201f9ffff0380000,0x212040000408220fff,0x38000000407000fff00,0x199f000212040fff0380,0x200700fff00199f])
    | 8 => (joinWords [0x3,0x1207c00050827a0003a4,0x7800005a7c000001c007,0xf0001c007ffffa3a0440,0x3a47800001a4478fff,0x83888900040780000040,0x82220002127c40002127,0xc400050827a000c07889,0x50827a000a00f8900,0x200780000408222fffc,0x382220003a4780000408,0x2220004078000004c822,0x7fff2417900005a7c00f,0xffa3a044000212044000,0x40780000040780000021,0x20440004c82270002d20,0x47fffa3a044fffc38222,0xa00f89000c0788900,0x408222000212044fff4,0x479100004c8227000200,0x78000021204400021204,0x40002007800001a44000,0x1a4400000407800000,0x20078000010007800010,0x780009008f90009008,0xf9fff838000fff838000])
    | 9 => (joinWords [0xff,0xfdff87ffffbf87fffffe,0xfff87fff7ff776ffff3f,0xff8000fbeeef0008c088,0xffff141178fffdff87ff,0xffbf7dddfffc38222fff,0xa3a044fffdff87ffffde,0xdfbbfff9bc400fff9bc4,0x3a4780fffa3a044,0x3a4780fffc38222ff,0xfe5bbff0007c7ffffff0,0xc1117fff0c1117000a00,0xf8900050827a0002127c,0x400040fa220001a44780,0x1a447800050827a000,0x31207c0001e4407fff87,0x91100004082220002007,0x80fff8388890001a4478])
    | _ => 0
  (limb >>> ((i % 28) * 72)) % (Nat.shiftLeft 1 72)

def matchingStart (i : Nat) : Nat :=
  let limb : Nat := match i / 186 with
    | 0 => (joinWords [0x545a794ce,0x94d1fa2d43681cf99df3,0x9a6ecd39932fe5acad94,0x926e4948a9031e237464,0x8b51422343d8670aa104,0x16819009fc3ef7caf6de,0x8bc777aecdd53a072ce3,0x1c237b6e4da1af354694,0xd019b32c644c61873045,0xf4bc574ae15b0b4163ab,0xe56aab552a9c528a2d41,0x2794e09a12fa5649c915,0x1e2334548850c20f40c7,0xfcfb1ed3c876ce99cb38,0x66ecda1ae350688ce196,0x320624c197d2ee5c4b59,0x652be564a994c28a4fc9,0xc9322564908e91621e42,0x808fa1ea3b8740e21b6,0x358680cb18a2fc5d8b51,0x622b4548a51422744c89,0x5122230438830fe1ec3b,0x8720de1ac338630be170,0x2c0540a0130240420780,0xe01a0300580a01202003,0x80600a01001802002000])
    | _ => 0
  (limb >>> ((i % 186) * 11)) % 2048

def matchingId (i : Nat) : Nat :=
  let limb : Nat := match i / 227 with
    | 0 => (joinWords [0x2190a8441a0,0x902803f9ecfc78361f4f,0x67e3c1dcd87d3e1e4f07,0x7361ecf4793c1dcd8763,0xa9d0e67138144e471381,0xbca46e369b0d66935118,0xac6934174866730934c0,0x6632990c66230934c05f,0x2d118ac5b2d118ac5e2c,0x174b8592c168ac592c16,0x88c562d960b4462b164b,0x572b130a4472a92c945,0x22393096522393096522,0x395494472a130a652239,0x44964e2813c924e26930,0x964a239249047211048c,0x3f22910824321104803f,0x1f0f478381d8e872381b,0x8d86a341987c6431180b,0xc5c2d160ac541b148a04,0x2713094482311084401,0xf0f074381b0d06430140,0xb8582a14038182604018,0x3c0200090440c100583c,0x20e0683014000582812,0x8038180a04018080200])
    | 1 => (joinWords [0x33d9ccd6a34,0xda4d16833d9ccd6632d9,0x4b258ac15eac55a3d808,0xd4d31d8cc1592c590c96,0x2b1170b76431d8cbb61a,0xd96ac262b1186b057a61,0x529e4e26d349854a7938,0x9b46a6984984e26d1a9a,0x5a2fd7cc046a697abc60,0xb0124965cafd7c9356ae,0x97abc5da7136ba5cacd7,0xb75b2d568b3592c560a,0xf4c2b156ae56a8530a55,0x127136a14c29546a24e2,0x6d4298562ad5c9356a85,0x30ac55aa94e9a4c2a144,0xa74925930a851a894e92,0x4b26158ab5529d1a9a4c,0x2b156ae56a854098562a,0xd54a75326930a94f2753,0x89b4d26150a253a99249,0x64c295449c4da8540a45,0x1a89389b50a813e9e4ea,0x71368d4d265309749259,0x2a9445a4d10924324520,0x8f47235188b452251087])
    | 2 => (joinWords [0x3a1c7006cb8,0x1bee16eb71fee372365f,0xcd2793b5d8fd7e335c0d,0xf6f3edb8eb71b91b2e06,0xfb79badc6db8dc8d9703,0x7dbcd16eb8df2e46cb81,0xbede7d375d0e37cb65a8,0xd77a3d9f0e667335a8d7,0x69359aaec67b399ad469,0xb5da4f67c3999ccd7bb5,0xdecf07ab3d9ccd6c351a,0xed576bb19ece66b51aef,0x4683c1cccf67335a8d77,0x9b55daec67b399ad46bb,0xcde4ed78bb19ccd6a34d,0xa4d0783999ece66b51de,0xd26abb5d8cf67335dcd7,0x69355daec67b399ae06f,0xb79badc6d3adc4d97537,0xdd2e871b89b2e06fb85a,0x2dd71b91c4d96a34da4e,0x7733959ece66b81bede6,0x8b41c6e471365c0df6f3,0x45bada71b89b2d46bb85,0xa4d66ab3d9ae06fb79ba,0xdc6db69b2d86a35dacd5])
    | 3 => (joinWords [0x425bede6eb7,0x1c6e26cc25c0df6f375b,0x8e3713660cd7693d9e0e,0x567b399b066a35da4f67,0x83959ece66c21a8d7693,0xd9e0e567b399ae06fb79,0xa2dd6e38dc8e26cb81be,0xde6eb71fee372389b2e0,0x6fb79badc75b8dc8e26c,0xc1da8d7693c9daec7eb3,0x99ae06fb79f4dd6e3a1c,0x6e26cc19aed27b3c1cce,0x567b399b056bb49e4ed7,0x63f59ece66bf9aed2793,0xb5d8fd67b399af76bb49,0xe4ed763f59ece66b5da5,0x4793b5d8fd67b399ae0,0x6fb79a0dc75ba1c8e270,0x37dbcdd6e369d6e27040,0xdbcd16eb8dc8e27037db,0xcd06e3fdd0e46cb81bed,0xe6eb71b4ff6cb81bede6,0xeb71b4ff72365a8ef6bb,0x4a04ed7633d9ad46bb85,0xa4d576bb19ecd7037dc2,0xd16eb8dc8d97037dbd01])
    | 4 => (joinWords [0x365c0df6f3e,0x9bae871b91c4d96a35da,0x4d17b399cacf67335a8d,0x769405e4ec7eb3d9ccd6,0xa34daed27b399cacf673,0x35c0df74b79bae871b89,0xb2d46bbd1a4f6733959e,0xce66bddaef276bb1facf,0x67335eed46bbc9daec7e,0xb3d9ccd6a435aef276bb,0x1facf67335b0d46bbc9d,0xaec7eb3d9ccd6a35de8f,0x678399cacf67335a8d77,0x9bc9daec7eb3d9ccd7f3,0x49e4ed763f59ece66bf9,0xa8d2793b5d8fd67b399a,0xd486349e4ed763f59ece,0x66b61a8d2793b5d8fd67,0xb399ad469b49ecf07339,0x59ece66b51ded2793b5d,0x8fd67b399ad485b49e4e,0xd763f59ece66c15aed27,0x6bb1facf673360ad46bb,0x49daec7eb3d9ccd85351,0xaed276bb1facf67335c0,0xdf6f405b8e871b91c4d9])
    | 5 => (joinWords [0x1a,0xed2793b5d8fd67b399ae,0x6fb79badc75b8dc8e27,0x37dbcdd6e3add0e3723,0x89a9036bb49e4ed763f5,0x9ece6a42da4f276bb1fa,0xcf66b81bede6eb71fee3,0x72365c0df6f375b8ff74,0x38dc8d96a42daed2793b,0x5d8fd67b35a8d770b49e,0x4ed763f59ecd6a35de6f,0x276bb19ece66b51ded27,0x93b5d8cf67335a8d7693,0xd9e0f57333d9ccd6a35d,0xa4d5793b5d8cf67335a8,0xef6bb49e4ed7633d9ccd,0x6a35de6d2793b5d8cf67,0x335c0df74b75d0e37136,0x5a8d77a3d9cce567b399,0xad469b49ece672b3d9cc,0xd7037dbd017438dc8e26,0xcb81bede68b75c6e26cb,0x81bede68b75c6e471365,0xc0df6f3e9bae871b89b3,0xe7037dbcdd7438dc8e2])
    | _ => 0
  (limb >>> ((i % 227) * 9)) % 512

def matchingList (i : Nat) : List Nat :=
  let lo := matchingStart i
  (List.range (matchingStart (i+1) - lo)).map (fun j => matchingWord (matchingId (lo+j)))

def isoForwardPositive (i : Nat) : Nat :=
  let limb : Nat := match i / 21 with
    | 0 => (joinWords [0x1727ef449b3836,0x3cbfdf6750436ce7e039,0x927ace28479f15285d23,0x7f1d4be14632f4927fa,0xc853c79881e70e1658cc,0xe0c9a4db2d5745a5e978,0xc510830f409ad579fc26,0xa69ea951bc8bb48be29f,0x76ebf6916db77bf5fe99,0xbffac3f56cd0925eff12,0xd596e6f5e95959e57c83,0x26936cb55d1374d7b000,0x1adbbc0cf1e92d4abf6,0x916db46664e4073a07a7,0xc7ff0d999efee2aebc2c,0xda5a1222a507439f508d,0xd0a55c2fea49999639c,0xf1faff974fa98be14926,0x405751e909d3ce444da9,0x7c5a284b426a01309e5e,0xf882be74430fe72214bf,0x138a1f9075df57c88042,0x46cb8d6636000439f508,0xd0c3a81a76da49999285,0xd2307ef64c6a98be1492])
    | 1 => (joinWords [0x1a21b5f28809f1,0x950feb82be7fad45d7e4,0x708cadfe428ea1a21b5f,0x28809f1950feb82be82a,0x2e92f0b67ddeaa9fa000,0x209b8fabfe9d7a78aa7e,0x80007e8b9c1d0979bc5b,0x29500ea20a8ba4bc2d9f,0x77aaa7e800082a2e92f0,0xb67ddeaa9fa00020a8ba,0x4bc2d9f77aaa7e800082,0xa2e92f09604ba5bf7a00,0x20aa3b82970b1c58b6b,0x283a87ef4f11b2b2948d,0x2daca0ea20aa3b82970b,0x1c58b6b283a882a8ee0a,0x5c2c7162daca0ea00b9d,0x5f39001eef4605283a88,0x2a8ee0a5c2c7162daca0,0xea007800d4ba51b3018e,0x3c83a802aca873dde973,0x40c42800000b9d5f3904,0xfde7eb6b283a802b42e8,0x602df1202de7c92490db,0x39f80e9893ba6e51e7c5])
    | 2 => (joinWords [0x1fec9fe2140517,0xf51c24a3a87bff287483,0xea16c2fa0795f20cc9f3,0x8873127cfad7b50007be,0x5790c27f6cb495e6b55f,0x1fdfc972946c97e8ef25,0x93a87f7f25ca51b25fa3,0xd96b6ea20cc9f3887312,0x7cfc31b28007be55f0a2,0x21aac4c1e6b55f20d30b,0x11556372c4472a94006c,0xddf8cdc178198ee721eb,0x6e0d30b11556372c231c,0x3c4008313e3db68ea3c9,0xd7f94b0020a97ae72cf2,0x877948b4335482a5eb9c,0xb3ca1df353b71b120a8b,0xa4bc224140c261118808,0x2a2e92f0b67b69113c46,0x2010ba4f68a40e437441,0x7f92b542e87d07262073,0xf66e9e1d420a97ae72cf,0x28259a195d61443873d1,0xfc2db48edb9479f15814,0xee8067790060bfdf6750])
    | 3 => (joinWords [0x16907021c8f1ee,0x60a09ee0925a8ea8f275,0x3ff6675c2c9249588ecb,0x21479a85f37fa126656b,0xd6f197de5936803cc199,0xa0cc9f38873127cfad7b,0x500083327ce21cc49f3f,0xc6ca0020cc9f3887172,0xd4c50fb280077c5546cd,0x389cab47ee79925df7c5,0x798405191f8e6e4968,0x89341161e94b4c02137a,0xf9a28b78700bc8a9875d,0xbfabe43835541b70b1d7,0xc119fef150fa70c05806,0x840ad918abc57fb27f88,0x50145fd470928ea1fdfc,0x972946c97e8ef2593a87,0xf7f25ca51b25fa3d96b6,0xea1fec9fe2140517f51f,0xbf47a87bff287483ea16,0xc2fa0795f1ef95e4309f,0xdb2d2579ad57c7be5790,0xc27f6cb497b4075f1eff,0xca1d20fa85b0c21c897c])
    | 4 => (joinWords [0x20ab5d86f918e5,0x1f23ac48f482ad761be2,0x8ff73e887123d20c4f8f,0x6e5303ef6bfbecca482a,0xd761be463947c8eb123d,0x20c4f8f6e52f863a3576,0xcca48311b216496191af,0xfefb32920ab5d86f918e,0x51f23ac48f48313e3db9,0x4bf8a61ea6b32920c4f8,0xf6e5303ef6bfbecca483,0x327ce24fe9d52a8b4250,0x600dc39a98d183fab77a,0x941883327ce24fe9d52,0xa8b4250620ab5d86f918,0xe51f23ac48f483327ce2,0x4fe9d52a8b4250620cc9,0xf3893fa754aa2d094188,0x313e3db94c0fbdafefb3,0x2920cc9f3893fa754aa2,0xd094188313e3db94c0fb,0xdafefb32920ab5d86f91,0x888c0de8848f48313e3d,0xf850c313b190b8001c24,0x7ebc2350387ac9c87adb])
    | 5 => (joinWords [0x20c4f8f6e5303e,0xf6bfbecca48313e3db94,0xc0fbdafefb32920c4f8f,0x6e5303ef6bfbecca4833,0x27ce24fe9d52a8b42506,0x20cc9f3893fa754aa2d0,0x941883327ce24fe96e88,0xe91a50620cc9f3893fa7,0x54aa2d0941883327ce24,0xfe9d52a8b4250620cc9f,0x3893fa754aa2d0941883,0x13e3db94c0fbdafefb32,0x920c4f8f6e5303ef6bfb,0xecca483327ce24fe9d3b,0xda1e550620cc9f389385,0x8dfb2140941883327ce2,0x4fe9d52a6002a0614bc0,0x2ed85e5fb22bfbecca48,0x3327ce24fe9d52a8b425,0x620cc9f3893fa754aa2,0xd0941883327ce24fe9d5,0x2a8b4250620cc9f3893f,0xa754aa2d0941882a8574,0xf89da476d8eb123d20c4,0xf8f6e5303ef6bfbecca4])
    | 6 => (joinWords [0x20c4f8f6e5303e,0xf6bfbecca48313e3db94,0xc0fbdafefb32920ab5d8,0x6f918e51f23ac48f4831,0x3e3db94c0fbdafefb329,0x20c4f8f6e5303ef6bfbe,0xcca48313e3db94c0fbda,0xfefb32920c4f8f6e5303,0xef6bfbecca48313e3db9,0x4c0fbdafefb32920cc9f,0x3893fa754aa2d094187f,0x7e7ff31ee6ac9a8b4250,0x61fdf9ffcc7b9ab26a2d,0x941882ad761be463947,0xc8eb123d20ab5d86f918,0xe51f23ac48f482ad761b,0xe463947c8eb123d20cc9,0xf3893fa754aa2d094188,0x3327ce24fe9d52a8b425,0x620cc9f3893fa754aa2,0xd094188313e3db94c0fb,0xdafefb32920cc9f3893f,0xa754aa2d0941882ad761,0xbe463947c8eb123d20c4,0xf8f6e5303ef6bfbecca4])
    | 7 => (joinWords [0x20ab5d86f918e5,0x1f23ac48f482ad761be4,0x63947c8eb123d20cc9f3,0x893fa754aa2d09418833,0x27ce24fb5e023a702506,0x20cc9f3893fa754aa2d0,0x941883327ce24fe9d52a,0x8b4250620cc9f3893fa7,0x54aa2d0941883327ce24,0xfe9d52a8b4250620ab5d,0x86f918e51f23ac48f483,0x13e3db94c0fbdafefb32,0x920ab5d86f918e51f23a,0xc48f483327ce24fe9d52,0xa8b4250620ab5d86f918,0xe51f23ac48f48313e3db,0x94c0fbdafefb32920c4f,0x8f6e5303ef6bfbecca48,0x313e3db94c0fbdafefb3,0x2920c4f8f6e5303ef6bf,0xbecca482ad761be46394,0x7c8eb123d20c4f8f6e53,0x3ef6bfbecca48313e3d,0xb94c0fbdafefb32920c4,0xf8f6e5303ef6bfbecca4])
    | 8 => (joinWords [0x8313e3db94c0fbda,0xfefb32920cc9f3893fa7,0x54aa2d0941883327ce24,0xfe9d52a8b4250620c4f8,0xf6e5303ef6bfbecca483,0x13e3db94c0fbdafefb32,0x920cc9f3893fa754aa2d,0x941883327ce24fe9d52,0xa8b4250620c4f8f6e530,0x3ef6bfbecca48313e3db,0x94c0fbdafefb32920c4f,0x8f6e5303ef6bfbecca48,0x313e3db94c0fbdafefb3,0x2920ab5d86f918e51f23,0xac48f48313e3db94c0fb,0xdafefb32920c4f8f6e53,0x3ef6bfbecca48313e3d,0xb94c0fbdafefb32920cc,0x9f3893d37d8577a09418])
    | _ => 0
  (limb >>> ((i % 21) * 94)) % (Nat.shiftLeft 1 94)

def isoForwardNegative (i : Nat) : Nat :=
  let limb : Nat := match i / 56 with
    | 0 => (joinWords [0xc29e,0xba2c0ba89316c0b38bd9,0x109ba89316c0931c42a0,0x99a865b4e89a865b4e89,0xa865b4e89a865b4e8923,0xa5cbda9238c25c99a865,0x9b98c29eba2c0c35065e,0x9faa4b09580c35065e9f,0xaa4b09580935aafffe93,0x5aafffeabae60d3e935a,0xafffe935aafffe935aaf,0xffe935aafffe9a130539,0x89a13053989a13053989,0xa13053989a1305398001,0xcf75989b76a0f26c2d9f,0xecd19a1305398923258d,0xa9ba82c92c0bb3474e9f,0xba82c92c092a8f8ddfbb,0x3474e9fc3bf18d249a86,0x651d8c38baa8d4b266fa,0x580c38baa8d4c29ec592,0x4bb6fb98d492e43d814b,0xb6fb98d4b266d82c092a,0x8ed79fb31883e9faa4af,0x2900b31883e9fb266d82,0xc0b266d82c092a8ed79f])
    | 1 => (joinWords [0x9a8b,0x34e28c3c3e7a44c3c3e7,0xa44c3c3e7a44c3c3e7a4,0x49a8cc38e89a8b34e289,0xa8cc38e89a8cc38e89a8,0xb34e289a8cc38e89a8b3,0x4e289a8b34e289a8cc38,0xe89a8b34e289a8b34e28,0xc3c3e7a44c38a3d644c3,0xc3e7a449a8cc38e8c3c3,0xe7a44c3c3e7a449a8b29,0x7e8c3c24d9449a8b297e,0x89a8cc38e89355ed33eb,0x3c583a3eaa548ef00aa5,0x171980b270748c0b26bc,0x8880c2a393c00c2a393c,0xc2a393c00b26bc8880,0xb270748c0aa5171980aa,0x548ef00c2a5226c0c2a3,0x93c00c351fff9fc34bc5,0x49fc34bc549fc351fff9,0xfc38a107d4c38564794c,0x38564794c38a107d4c35,0x1fff9fc38a107d4c2a39,0x3c00c38564794c34bc54,0x9fc34bc549fc2a393c00])
    | 2 => (joinWords [0x9a8c,0xc38e89a8cc38e8c3c3e7,0xa44c3c3e7a44c3c3e7a4,0x4c3c3e7a44c3c3e7a44c,0x3c3e7a449a8cc38e89a8,0xb34e289a8cc38e8c3c3e,0x7a449a8cc38e89a8b34e,0x289a8b34e289a8b34e28,0x9a8b34e289a8cc38e89a,0x8b34e289a8b34e289a8b,0x34e289a8b34e289a8b34,0xe289a8cc38e89a8b34e2,0x89a8b34e289a8b34e289,0xa8b34e289a8b34e28c3c,0x3e7a44c3c3e7a44c3c3e,0x7a449a8cc38e89a8cc38,0xe89a8cc38e8c3c3e7a44,0xc3c3e7a44c3c3e7a449a,0x8b34e28c3c3e7a449a8c,0xc38e89a8b34e289a8b34,0xe289a8b34e289a8b34e2,0x8c3c3e7a44c3c0b3844c,0x3c3e7a44c3c3e7a44c3c,0x24d944c3c3e7a449a8b3,0x4e289a8b34e28c3c3e7a,0x44c3c3e7a44c3c3e7a44])
    | 3 => (joinWords [0x9a8b,0x34e28c3c3e7a44c3c3e7,0xa449a8b34e289a8b34e2,0x8c3c3e7a44c3c3e7a449,0xa8b34e289a8b34e289a8,0xb34e289a8b34e289a8cc,0x38e89a8b34e289a8b34e,0x289a8b34e28c3c3e7a44])
    | _ => 0
  (limb >>> ((i % 56) * 36)) % 68719476736

def isoBackwardPositive (i : Nat) : Nat :=
  let limb : Nat := match i / 21 with
    | 0 => (joinWords [0x1814ee806778fd,0xe2277ca75043873d1fc2,0xdb52f64bb7d155856c39,0xf3c2589974ac68c607fa,0xd45d7e470dc7cfca2372,0x2069df3719cdc7c7d3c0,0x488275e3a57d2a65bd,0x774b5ea187b4eaa541a9,0xf91ad6a9f506853dd108,0x16130868a302af9fb1b4,0x5f2339d99ec76fcba881,0xa77cdc3411ec56a00000,0x187b4eaa142c2016d2a,0xa9f5061f457359a81f2f,0x247d41dd1fb1b46122ad,0xd575963a83f000199b37,0xa344aff6b1bb9f140064,0x276e81a9997b5cc17500,0x190869bea048cfb7099,0xd4000470d72a7236af62,0xc982be00135a64d30c38,0xf351e28ea00036157381,0xc6de53e3a600000199b3,0x7a344b004e2a0d154006,0x4276e81a9997340d0c60])
    | 1 => (joinWords [0x1a21b5f28809f1,0x950feb82be7fad45d7e4,0x708cadfe428ea1a21b5f,0x28809f1950feb82be82a,0x2e92f0b67ddeaa9fa000,0x20a8ba4bc25812e96fde,0x80006973d705ea944f24,0xd8f20afa0a8ba4bc2d9f,0x77aaa7e800082a2e92f0,0xb67ddeaa9fa00020a8ba,0x4bc2d9f77aaa7e800082,0x6e3eaffa75e9e2a9fa00,0x20aa3b82970b1c58b6b,0x283a802e757ce413f79f,0xadaca0ea20aa3b82970b,0x1c58b6b283a882a8ee0a,0x5c2c7162daca0ea00b9d,0x5f39001eef4605283a88,0x2a8ee0a5c2c7162daca0,0xea00ad0ba180b7c480b7,0x9f249202aca873dde973,0x40c4280001fbd3c46cac,0xa5234b6b283a801e0035,0x2e946cc0638f20ea10e1,0xcf47f0b6d4ba06b4a7c5])
    | 2 => (joinWords [0x1fec9fe214034a,0x1dc60b47a87f7f25115f,0xc197ab096b6ea20cc9f3,0x8873127cd3a5fd8007be,0x55f0a221aac4c3b4075f,0x1effca1d20b9936824cc,0x897c7bff287483ea16c3,0x87225f20cc9f3887312,0x7cfc31b28007be55f0a2,0x21aac4c1e6b55f20d30b,0xe97f78456fb55940059,0x63b6198a147357e81732,0x4a0d30b0e97f78453ded,0x61f148313e3d986b00bb,0x9e82df7820a91a9977e6,0x3a479177838a82a5eb9c,0xb3ca1ccf65d32f5209b8,0xfabfe9d70a244f118808,0x2a2e92f0b67b69113c46,0x2010ba4f68a40e437441,0x7f92b501e6c8c9a58fd3,0xf105fe4ad60aa3b82970,0xb2179e2a86ba843873d1,0xfc2db48edb9479f15814,0xee8067790060bfdf6750])
    | 3 => (joinWords [0x15af5bc65f7983,0xa410c9be665a8ea8f266,0xa35e001a87aea1588ecb,0x21479ba541742f2665a4,0x1c087152af80dccc69ea,0x20cc9f38873127cd3a5f,0xd80083327ce21cc49f3f,0xc6ca0020cc9c9eb9ce5,0x7e9a31b2800613ae43da,0x11fce48bbafeaf9df7c5,0x797707d7667e6e4902,0xb3885f9e4664dae6537a,0xf9df1528167999d4a71d,0x9e64943835541b70b841,0x9a5cf6f150fa70c05806,0x9db33a6d63c57fb27f88,0x500d2877182d1ea1effc,0xa1d20b9936824cc897c7,0xbff287483ea16c308722,0x5f1fec9fe2140517f51f,0xbf47a87f7f25115fc197,0xab096b6ea1ef957c2888,0x6ab130ed01d7c7be5790,0xc27f6cb497b4075f1fdf,0xc972946c97e8f65adba8])
    | 4 => (joinWords [0x20ab5d86f918e5,0x1f23ac48f48244211dc2,0x7fac6c8eb123d20c4f8f,0x6e5303ef6bfbecca482a,0xd761be463947c8eb123d,0x20c4f8f6e52ecd7dab2e,0xcca48313e3db92b96996,0x147b32920ab5d86f918e,0x51f23ac48f48313e3db9,0x4b570125a7b32920c4f8,0xf6e5303ef6bfbecca483,0x327ce24fe9d52a8b4250,0x61fdf9c1613a5734d72d,0x941883327ce24fe9d52,0xa8b4250620ab5d86f918,0xe51f23ac48f483327ce2,0x4fe9d52a8b4250620cc9,0xf3893fa754aa2d094188,0x313e3db94c0fbdafefb3,0x2920cc9f3893fa754aa2,0xd094188313e3db94c0fb,0xdafefb32920ab5d3cfeb,0x8952203ac48f48313e3d,0xf850c313b190b8001658,0xed88220aa32c56d0cc92])
    | 5 => (joinWords [0x20c4f8f6e5303e,0xf6bfbecca48313e3db94,0xc0fbdafefb32920c4f8f,0x6e5303ef6bfbecca4833,0x27ce24fe9d52a8b42506,0x20cc9f3893fa754aa2d0,0x941883327cdb1eaeb0f1,0xef4250620cc9f3893fa7,0x54aa2d0941883327ce24,0xfe9d52a8b4250620cc9f,0x3893fa754aa2d0941883,0x13e3db94c0fbdafefb32,0x920c4f8f6e5303ef6bfb,0xecca483327ce2414ceb3,0xa594250620cc9a04f934,0xd57e62d0941883327ce2,0x4fe9d5267d49d0611080,0x5fe54e2d292bfbecca48,0x3327ce24fe9d52a8b425,0x620cc9f3893fa754aa2,0xd0941883327ce24fe9d5,0x2a8b4250620cc9f3893f,0xa754aa2d0941882ad474,0xb7370f64e4eb123d20c4,0xf8f6e5303ef6bfbecca4])
    | 6 => (joinWords [0x20c4f8f6e5303e,0xf6bfbecca48313e3db94,0xc0fbdafefb32920ab5d8,0x6f918e51f23ac48f4831,0x3e3db94c0fbdafefb329,0x20c4f8f6e5303ef6bfbe,0xcca48313e3db94c0fbda,0xfefb32920c4f8f6e5303,0xef6bfbecca48313e3db9,0x4c0fbdafefb32920cc9f,0x3893fa754aa2d0941803,0x70e6a634fcddc28b4250,0x600dc39a98d3f3770a2d,0x941882ad761be463947,0xc8eb123d20ab5d86f918,0xe51f23ac48f482ad761b,0xe463947c8eb123d20cc9,0xf3893fa754aa2d094188,0x3327ce24fe9d52a8b425,0x620cc9f3893fa754aa2,0xd094188313e3db94c0fb,0xdafefb32920cc9f3893f,0xa754aa2d0941882ad761,0xbe463947c8eb123d20c4,0xf8f6e5303ef6bfbecca4])
    | 7 => (joinWords [0x20ab5d86f918e5,0x1f23ac48f482ad761be4,0x63947c8eb123d20cc9f3,0x893fa754aa2d09418833,0x277aeb524355e4b42506,0x20cc9f3893fa754aa2d0,0x941883327ce24fe9d52a,0x8b4250620cc9f3893fa7,0x54aa2d0941883327ce24,0xfe9d52a8b4250620ab5d,0x86f918e51f23ac48f483,0x13e3db94c0fbdafefb32,0x920ab5d86f918e51f23a,0xc48f483327ce24fe9d52,0xa8b4250620ab5d86f918,0xe51f23ac48f48313e3db,0x94c0fbdafefb32920c4f,0x8f6e5303ef6bfbecca48,0x313e3db94c0fbdafefb3,0x2920c4f8f6e5303ef6bf,0xbecca482ad761be46394,0x7c8eb123d20c4f8f6e53,0x3ef6bfbecca48313e3d,0xb94c0fbdafefb32920c4,0xf8f6e5303ef6bfbecca4])
    | 8 => (joinWords [0x8313e3db94c0fbda,0xfefb32920cc9f3893fa7,0x54aa2d0941883327ce24,0xfe9d52a8b4250620c4f8,0xf6e5303ef6bfbecca483,0x13e3db94c0fbdafefb32,0x920cc9f3893fa754aa2d,0x941883327ce24fe9d52,0xa8b4250620c4f8f6e530,0x3ef6bfbecca48313e3db,0x94c0fbdafefb32920c4f,0x8f6e5303ef6bfbecca48,0x313e3db94c0fbdafefb3,0x2920ab5d86f918e51f23,0xac48f48313e3db94c0fb,0xdafefb32920c4f8f6e53,0x3ef6bfbecca48313e3d,0xb94c0fbdafefb32920cc,0x9b51dfe63d7172d09418])
    | _ => 0
  (limb >>> ((i % 21) * 94)) % (Nat.shiftLeft 1 94)

def isoBackwardNegative (i : Nat) : Nat :=
  let limb : Nat := match i / 56 with
    | 0 => (joinWords [0xc29e,0xba2c0935779ec0aa548f,0xe9f935779ec0c2a395b3,0xe9a865b4e89a865b4e89,0xa865b4e89a865b4e8923,0xa5cbda0417b8fda9a130,0x6ce8c29eba2c0c35065e,0x9faa4b09580c35065e9f,0xaa4b09580935aafffe93,0x5aafffe92a90441f935a,0xafffe935aafffe935aaf,0xffe935aafffe9a130539,0x89a13053989a13053989,0xa13053989a13053989a1,0x3052c0923258da9c2d9f,0xecd19a13053989b76a0f,0x26935111ac0aba991a9f,0x935111ac0c3553513eab,0xa991a9fc3c3b97249a17,0xb2d28c34bb9e5faa5461,0x600c34bb9e5fc2a36632,0x4aba4e5a5fc34bdd0bea,0xba4e5a5f0417b70c0056,0xcc623e04c49499f04130,0xb08004c49499f0417b70,0xc00417b70c0056cc623e])
    | 1 => (joinWords [0x9a8b,0x34e28c3c3e7a44c3c3e7,0xa44c3c3e7a44c3c3e7a4,0x49a8cc38e89a8b34e289,0xa8cc38e89a8cc38e89a8,0xb34e289a8cc38e89a8b3,0x4e289a8b34e289a8cc38,0xe89a8b34e289a8b34e28,0xc3c3e7a44c35093244c3,0xc3e7a449a8cc38e8c3c3,0xe7a44c3c3e7a449a8b29,0x7e8c3c3d0dc49a8b297e,0x89a8cc38e89355ed33e9,0x2adbba9fb26bc8880aa5,0x171980b270748c0aa548,0xef00c2a393c00c2a393c,0xc2a393c00aa548ef00,0xb270748c0aa5171980b2,0x6bc8880c2a5226c0c2a3,0x93c00c351fff9fc38a10,0x7d4c38a107d4c351fff9,0xfc34bc549fc38564794c,0x38564794c34bc549fc35,0x1fff9fc34bc549fc2a39,0x3c00c38564794c38a107,0xd4c38a107d4c2a393c00])
    | 2 => (joinWords [0x9a8c,0xc38e89a8cc38e8c3c3e7,0xa44c3c3e7a44c3c3e7a4,0x4c3c3e7a44c3c3e7a44c,0x3c3e7a449a8cc38e89a8,0xb34e289a8cc38e8c3c3e,0x7a449a8cc38e89a8b34e,0x289a8b34e289a8b34e28,0x9a8b34e289a8cc38e89a,0x8b34e289a8b34e289a8b,0x34e289a8b34e289a8b34,0xe289a8cc38e89a8b34e2,0x89a8b34e289a8b34e289,0xa8b34e289a8b34e28c3c,0x3e7a44c3c3e7a44c3c3e,0x7a449a8cc38e89a8cc38,0xe89a8cc38e8c3c3e7a44,0xc3c3e7a44c3c3e7a449a,0x8b34e28c3c3e7a449a8c,0xc38e89a8b34e289a8b34,0xe289a8b34e289a8b34e2,0x8c3c3e7a44c3c3c5784c,0x3c3e7a44c3c3e7a44c3c,0x3d0dc4c3c3e7a449a8b3,0x4e289a8b34e28c3c3e7a,0x44c3c3e7a44c3c3e7a44])
    | 3 => (joinWords [0x9a8b,0x34e28c3c3e7a44c3c3e7,0xa449a8b34e289a8b34e2,0x8c3c3e7a44c3c3e7a449,0xa8b34e289a8b34e289a8,0xb34e289a8b34e289a8cc,0x38e89a8b34e289a8b34e,0x289a8b34e28c3c3e7a44])
    | _ => 0
  (limb >>> ((i % 56) * 36)) % 68719476736

def isoImage (i : Nat) : Nat :=
  let limb : Nat := match i / 256 with
    | 0 => (joinWords [0x86827d67,0x847975696a7982616462,0x637279826f71706e6d6c,0x6461626b637876777375,0x75807e7f7b7d7d7c6e6c,0x6d6166656e6c6d646362,0x5d6060605e5f5c57585a,0x4d4f4e3f3d52504b5546,0x4a4544493c3850454d51,0x4757593b393e3d563c3b,0x313332352f302c2c2c2c,0x2e2d2c2c2c2c2c2c2c2e,0x2e2d2d2e2e2d2d2b2b2b,0x2b2b2a2a272f30302f22,0x21201f1c181d15151515,0x12141312120f110d0b09,0x8070504010103051515,0x1515151d1d1515150c15,0x15151515151515151515])
    | _ => 0
  (limb >>> ((i % 256) * 8)) % 256

def shiftAt (i : Nat) : Nat :=
  let limb : Nat := match i / 341 with
    | 0 => (joinWords [0x25400800000,0x142040000140,0x7411c010704e4810c700,0x4000200514b0000420,0xc00c13832410800c1,0xc001b00300008100200,0x800080010401043000,0x410000402002c000011e,0x403000010800c10000c,0x4104004d4441410,0x81140140005084140004,0x8008000118e0041a200,0xc20002c00030420c06,0x5f000003443082087001,0x800800400c014100028,0x40030c80481572c30000,0xb0c0107107000000150,0x4100004000100000800,0xd1c10015c20c61020070,0x9007201044004100001,0x14009d00100201000000,0x50004023850800802,0x3b0a001003383000403,0x4414305038104004005,0x80c000a0520460009c40,0x400811c31001410001c0])
    | 1 => (joinWords [0x851830000,0xc30032ce2820901010c0,0x14500600000000038004,0x400e00000210400c0000,0x2c010200b002000,0x900130000108008000,0x2131c60001c00400000,0x201b001040040002002,0x401000140c11030010c,0x1050cd3413820001800,0x308104a0c02820000c0,0x28024100000210008310,0x10802861010050400010,0x104e001000040003001,0x28300500000368000202,0x90050400015db0087803,0x104004208700900e3c0,0x1000010800c000300,0x300c0010050020400400,0x1800041400460460c0,0x1002c004000104808,0xb1c0cc10020480110021,0x4038808f00105c40f00a,0x834f1c500500500,0x30810005001820080850,0x401020020400806c4143])
    | 2 => (joinWords [0x60180860820,0x318034400408d004095,0x10000000300000200300,0x810408c00871020020,0x104100100000b048080,0x318200300525304b00,0xd0c11083403030000421,0xc508000d153000004082,0x400400050c030108900,0x700100195c4c81400000,0xc71810412400c00c0,0xc200514000114300958,0x50a900004f1c00830000,0xc00002c000c081103302,0xd0400020c000114,0xa0400082030091420020,0x182470003c174300d000,0x700008900000004,0x1800100001480000000,0xa100280083080080000,0x1010002c120414308834,0x40c34800c22010060001,0x40041000005001000240,0x220000000034000010,0x100d0030823c31c00023,0x870010c0118000044])
    | 3 => (joinWords [0x20440c00010,0xc1041000003301002000,0x45d04100010100e00004,0x30c01c30010021130400,0x3080040040044001100,0x10a0030c300018150304,0x10060400011800000c10,0x8820630500009c0c1001,0x4108008000200900218,0x304000638804f3800000,0x8210718b000018002,0x14008200008000534000,0xc10830000000010c52,0xc60000400015c004d081,0x4000200104424010,0x50410000c10821401001,0x4040006006080140105,0x5300110700000a00008,0x20404008000f5,0x830070850c4009181001,0x3c00000400c000000000,0x704000300b0081851400,0x801c02c0182000000581,0x18208100600200000,0x20000820012433811022,0x800c4001081044885004])
    | 4 => (joinWords [0x82004,0x1c400010000000000d18,0xb0c01800410000400010,0xc01c0092001000140004,0x2100020035714400304,0x5801400005821060000,0x32810420400800c1000,0x520400000000040c,0x810490001810020851,0x5006000000004540041,0x68000008104344608300,0x1c00000040051c00,0x41000004008041041441,0x20708034100204400040,0x80030011830020400c02,0xc000a0032c5101002240])
    | _ => 0
  (limb >>> ((i % 341) * 6)) % 64

def proposalAt (i : Nat) : Nat :=
  let limb : Nat := match i / 170 with
    | 0 => (joinWords [0xc80000222,0x5f23d055971931385309,0x9d3ab80b11066b2e124,0x43f0000000000362df8,0x8f1eb0000350000ca19d,0x45f27300000b36503124,0xd2f50cf2473475595f30,0x9f8199052dd24d5097e9,0x34f01c6752774835350c,0xb3e71e734f7cf88734f8,0x2d5550e382b22250705e,0x29323f7450005012771f,0xa26114b4df00067d0000,0x8053d8032e53fd7ff,0xc14cb4213e90002a94c,0x55633651c759d7650004,0xc50004a33c93ab0002c3,0x21b71d51b94b0e636f7a,0x78ed39127f0094f74f75,0x1125455918102b143905,0x1d80000000004f792136,0xf3451436ff0000007557,0x5f0000ac87f00055f6eb,0x50b3bb22034f8257dd15,0xf5112393075755670bb6,0xb91ea66723b00334541d])
    | 1 => (joinWords [0x2478c90001,0xb751b0000000873af2ab,0x8cb1fb03550d23f17,0xc5df65911f34f4313457,0x33450984590b40bd24b,0x2452dd52569134500964,0xd0f150923b1b813118e7,0x374f70930000003af3af,0x38331b65d09943f43f20,0xa09103341b6192470317,0xd67900015f23a189509,0x6f77f92d748f60,0x70000001a10001cb5cf0,0x53723453702b05557b,0xa400026f4073857fb5f,0xb5630a70002696930002,0xe10000003d50000000ed,0x3ff25100094981700,0x2004c503853d4db3,0x490e15334cd09d345000,0x3100054d00056b23915,0x126d31b02b0000000000,0x96b00026770f0d0,0x4cf00000000048956f8c,0x500086717923b55983f0,0x375010000000001d523d])
    | 2 => (joinWords [0x96143d3850,0x995630873cb112551339,0x23b00086b00000600,0x9059250000000002,0x290f42020311ad62b151,0x34f0000032660006751b,0xd51334700958f23b6ad8,0x1524200023d3c593d4f7,0x200004d00000000030,0xb0a90000001ac17723d0,0x370000000004f7060365,0x45580f2d97995610c200,0x30da00076319043f1540,0x34c500027d0002614d5,0x2f2774fb04a3a944503,0x100000034f1ec5a773f3,0xaf00065b00060f23d000,0x2610cc54713f34f6455b,0x725b69b2390560c58ad3,0x391438971eb143000000,0x50b26371b34b0000008b,0x54871f323d3af5b51952,0xcd3f751f033000000005,0x3131fc6e910f00900000,0x74709d4f734f36d2,0x3b5110e328d02548b727])
    | 3 => (joinWords [0x2fd3b10000,0x4f7563395365405143,0xfc56300908744923,0xd02b0005898b36fb43f0,0x2700035523b000727000,0x5db4516376896f923902,0xb17003d2613412479351,0x996657373af0001eb2a7,0x2462415af28534f7854f,0x50f54474772f91f35390,0xbd0791436533af34f345,0x6052df0401083471c302,0x944553b6a10093374013,0x450008a727023b2df527,0x51b4c50a73ab0006c300,0x14316323d2683d53f92,0x3900050923d22d000911,0x50b2272e100069710,0x70002ab20406b46363f3,0x6f42f2360843b111f5fb,0x11800041723e20350182,0x181b52523d00953756b7,0xa310600934f10d0008d3,0x43f50934f14323b08,0x743f6811b24f70001dc3,0x4534f50b5fb4f74d50a9])
    | 4 => (joinWords [0xd57ed0000,0x9443,0x5d78c53511ce2612f,0x11a735789543f3af7b95,0x6938743f73d26a02d641,0x2d1af0a94957ab7ed50,0xb0099395433ad14320b7,0xa918753b7ed7c134551b,0xd16f95235f727906500,0x9370007f78ef96f0c72,0xe121951b6211d3256000,0x43f92b04b3ab23b00b24,0x78fd2270008f523b64d4,0xc51430cb0171430005f1,0x23d93b00119400034700,0x50943b0003675370,0x8010003655db8ff5b5,0x73d26550f2c56fb1678c,0x570f4e934555d0875078,0x998cd34f06a29f23f445,0x13377b27885f54151103,0x150711e8e50b500924f5,0x3b28d23b51934f58d2f3,0x9b1e967700023905767,0x77ed0000000006bf5ad5,0x497e95653f366b0007ad])
    | 5 => (joinWords [0x3655d72dd1,0x430002d77df24724d445,0x24d25356b34f79d4df49,0x33451d25d10094592e11,0x5d23b08d3453695a728d,0x53d24f4cb53d6e15d943,0xf09988300326b51b0001,0x6292b2610b1031000152,0x24f0002ef14700000,0x13b3af50f0000000000,0x66d000247445635561,0x7a1ae9378514ab8c51e,0x40ae0090000005b13179,0xd8fb1fd6610c30003cf,0x53770939750b00000000,0x80353750f43f3310000,0x29943f457365239,0x34500900050116100,0x1d100016f5090000,0x7170002d7000,0x43f00054d70f00000,0x3a37f02d73d4f70005,0xf1eb02b49524152b16c,0x7fb0870000034f50002e,0xb07f00184b3452219050,0xd11a64f526111b939831])
    | 6 => (joinWords [0x2395370b30,0xd450111b05114e0ad000,0x7b30002620008a32d700,0x3453af0427090000004,0x3f3f57410004c584d159,0xa11e15d32a10002493c,0xd2b72080000009192b16,0xd929143f0694e74ed09f,0x3d300028f0000310003a,0xf00027600d8af00070b5,0x370000001781dd000175,0x44b0000009172e127700,0x770f7e752503323d56b3,0xb73975fb1580332cb00d,0x2392590320c730b44d1b,0x41690002211970000004,0xf70000000008bf6f7033,0x55b45d3c71686c100052,0x530124309d14300334f5,0xdd2b51431de20c20d23f,0x3ab2b989194f23b00000,0x22f6953ab4976b57532,0x3920b34f59b2390000e3,0x1aa8ab7bd73724726107,0x70000005f30ef0000004,0xf70212d700000077134f])
    | 7 => (joinWords [0x4f00023f0,0x1b66b0882956f5,0x7db3471ee11150b3a537,0x901e40314616e2610001,0xbf50903969d5252d7000,0x7ed6a95cb2618551604f,0x396d0036f50000007df2,0xed00068f0f200334f143,0x53900000900024700004,0x10330000000092b592d0,0x310000000000002dd435,0x95f07b2394c55fb36f49,0x751b3454f743f59392b8,0xb96bd61d34500051b15a,0x2472a700000000000000,0x5eb5470005,0x3d53d00024f5095bf009,0x2230006f74df53,0x934500000086f0000000,0x53922e13053159d000,0x53700024106,0x400080300096914c4f75,0x1163900066b00073d559,0x1430004ad5010000001f,0xf00093b4f721d00964f6,0xf107d01123b0135db0d1])
    | 8 => (joinWords [0x5595c90000,0x4f705a0002414b508c,0x28d3990094f701534,0xd0003458214c50750306,0x1d0e92573e15a524d23b,0x25500023d0000002e100,0x4f700000000023d0000,0x2052b553724719a24f,0x8030000000003515d,0x52074cb1278a94c51e60,0x9c00100089b1f123d185,0x5370090002d723d53b54,0xd34f24704e0b13194f50,0x107400062d50900d000,0x89382538700000000009,0xd0003dd0000000110002,0x24000000000000000000,0x857eb00000000,0x5ed34f2d31005,0x391fd00034f109259029,0x4158f300000000042,0x700043f00043f1929510,0x50f21200000074b000,0x78b1200c400033354127,0x773d5052470007d101f2,0xfb04b00000023d000076])
    | 9 => (joinWords [0x34f0000000,0x83534714336530f,0x51b27d50f0007fb34f23,0x90292390000000000c00,0x26f1012392773451cd,0x13556100072f00006808,0x74f73476170005710000,0x559000,0x70f14526123d3230a834,0x55fb61924f0310003450,0x4af0000005f1415000,0x23b00000000000024716,0x500000050f34514334f2,0x3b76b50736546517e00b,0x3b94b18eb8031e08e321,0x76195375078015376b32,0xe50f8c55b35411fd51b,0x1d2dd3470005375c112,0x60000000005db6cb0470,0x2ab2397b73110e45db,0x35d08d00071100000000,0x1c40000000001,0x84000000563000000000,0x56343f7237af00000000,0x43f95b0000,0x24535b3d9])
    | 10 => (joinWords [0x7872dd5,0x8d25f00000017d02b879,0x8216a35db3a70672974f,0x73e100065100024c1436,0x7b7035378414c18c5003,0x51b5db0a32170007e503,0x76195371990ec3052dd0,0x92bb0e53d536f0971e3,0x5770331850cb0c124700,0xd15700035d5650002d70,0x2d6ed000247,0x64d1eb2254ef56b7bf13,0x650f0630113453895cd3,0x6d0000bd0944a1000000,0x1f30005854cd00000010,0x300059d2810004f78e10,0x8f100043f00005b,0xcb4d90003d10ab3ab68,0xb0000000000000000005,0x3775162134725923d87b,0x26125746d28d6e33574f,0x72af0003733030002053,0xd55a739d5871d950b347,0xa20df2b50433216df00,0x6c7a756b00000024f0,0x53b000000000000363])
    | 11 => (joinWords [0x3af6492415,0x5723737137d00000023d,0x4b0000004192250353e,0x32510000000520000098,0xbd0c600087d5f7000583,0x5e700000050b00,0x6c77455e942b0707130,0x1908736f837031537029,0x34f7eb18323d23,0x900024700034f49b18c2,0xd74a710b1f000005d081,0x56b80f0002f126100000,0x902853d0001e70,0x9223d000453,0x39993324f1431fe23b0e,0xa39b81f1640cb0000111,0x3a2e134f4297fb000000,0x54b1f492301f19e14,0x300015c1960009670000,0x54551b000000209,0x330002df07826191b03,0x153733934534f6732f71,0xff33f9431f22e13452e7,0x1c64f78575f723f8c503,0x34f532f0336db0090000,0x974e19793659097dd721])
    | 12 => (joinWords [0x2475037,0x258db00044107c579000,0x25023b34543363b00000,0x3390001e50093df8030,0xd0970000f35fb12c45b,0x900003e520123,0xb3450000869531500000,0x90005374f726c,0x25f3694f77cd0a12394e,0xb77515f24523d25f2655,0x14c502b34f369263549,0x25f1137330e715f23d20,0x625852511a0b95072477,0xf44702d5110bf0111a2,0x1fd3855bd0f923b0a13a,0x32612332e180300025d2,0x1600000059d2513af50f,0x6b750b43f1d001a50987,0x13af00315508b52534f0,0x311b92892d724134f6f7,0xaf09d5294d524f90527,0x70004bf00000036f0003,0xbf4f700000002b12249f,0x6638c551b38b4f703188,0xb53d02b1980009472458,0x1356374d6d55d52593ab])
    | 13 => (joinWords [0x3a743f0017,0x1567f2ef3490d341f26d,0x23d8211491430f656d4f,0x724f5f756d3692ff0030,0x906212b66b1b300917b,0x3c91d651100,0x6196bb3a300051178f4,0x8513d0394516ed8d7000,0x922c00000000000000,0x2590000000005430000,0x890310000004f52391b0,0x2b146f0374cb3611fd34,0xf0035810090000006110,0x900025c1a500d,0x5392cf80303516d7a167,0x311f2770f834509b3450,0x843000773000333031,0x22118a3452b500000001,0x200057d40f57d4390003,0xaf2632e153142524f072,0x5c03193f12300067102,0x962f05900092f08730d6,0xc94bb5fb000000000000,0x5374a55375fb00043,0xf0e30098c75373476cd5,0xa71da20b14009e000000])
    | 14 => (joinWords [0x5ab2112319,0x72b57ef36f0002b17bb,0x44f39919343f5375e914,0x323b0098590000ba0352,0x3f619000000000000000,0x1614323f18814313,0x22395f333b0000000000,0x2b51a95016f3,0x6e37f34b326000000023,0xd0003650000000000000,0x29d2ad0000e0765,0x8293454f75f77692b53b,0xf93300323b53d2612db7,0x8d2617e30e100d87302e,0x83d3250000000003f18b,0x749742f70316f23c0bf4,0xf700000000034f000000,0x33500000000017302c5f,0x523b2877a50d382f3590,0x15611517ed56127d1a3,0x50b34509d25f66f02d51,0xb0181ba6232c54bd4c52,0x100058d00000059f26f,0x2df24f00000009d00000,0x43f3,0x4543f9013e332b000511])
    | 15 => (joinWords [0x1,0xa0000006a785b143033,0x53b0330004f70001445e,0xd02913c24766b54d0ee7,0x111f9052e127753b000,0x5fb4f70002392d700000,0x1cc50b0000000661430,0x2b59d7974d712943f4f7,0x2518634d77926f23901,0x525100923b3853bb8c54,0x7b03123b6094f7000443,0x6e956170700000046761,0x500004d6ef6f73d72476,0xa550b50100018f0002c5,0xcd25f24d1c50a,0x6210001170000,0x9d1db14f40925f,0x2e12e100051b43f00000,0x1a423d9050001770000,0x2d724783b50f1ed1c8,0x5056b00d72926d94d49,0x138534523859f56124f3,0x674ff4f75613290000f0,0x28d4c524700074500075,0xb39300009d8c53550006,0xd95db1e901f8331fb34f])
    | 16 => (joinWords [0x9000272941000,0x50903300000000061900,0x74f00000025f24e51d5,0xb0000003af000000000,0x6032392bf43f34f5373c,0xb2e90001481a02d72753,0xab18228d3990004d5000,0x4f700000065f7ed19,0xf0095c90e14f70096830,0x6f43f00100085d0003b3,0x80d86562586d0006b100,0x25917f0000000000,0x9f4150e125f09d2e17f1,0x4300000000000,0x43f00088d03781d23b4,0x451e700002a3af263000,0x4e32b500033300000000,0x8d0000092c10000de6,0xf700035740d43f597000,0x95d1e83454f77ed00000,0x3af10d24a2ab3655018,0x8124724753d000000000,0x21b5db33916b61303,0x13532e30002dd12a8c10,0x43f31d24f33d71f68d])
    | 17 => (joinWords [0x13e4f90,0x353724d31b003251507,0x21a1430002e100000000,0x84533300961b8033af1,0x558b0b609f25e43f43f,0x43f89f79f19b12e97734,0xf4f736f00038554f27c6,0x190730106a92173cd143,0x55726f5114b927a47f00,0x23b6d70000,0xce5fb44d3db29b501387,0x53f4cb2dd6f705d53f13,0x46391041f767b50f02b2,0x711c116605808e191000,0x6d121022b21b79552315,0xe1210ab23b5096198250,0x170f3af53f00000a000,0x5210001434a955946b06,0xd1872d743f0530450008,0xa18d503127734343f241,0x1800870db5fb00000053,0x728d4b52152741ef1768,0x17353472392573af000,0x52d5a734518d4d523d0e,0x82610001475fb27543f2,0xb52dd7fd36f205000000])
    | 18 => (joinWords [0x23b7570090,0xe207b27900050700e,0x6e16a94454df8e766970,0x524724750f50f5370000,0x743000000225,0x11b00000000000900,0x4f79590000003558,0x300052300000000c50b,0x3995377df0008610fe00,0x36f00000000002d3cf0,0x20f00000026324f,0x34230000000d923f91,0x38b125900b63116a7598,0xdd2dd000239003000000,0x2dd0000313d580123b02,0xb1f75f71430c14f70158,0x210c50000000000007d9,0x40b00000000000078900,0x26400034500025f9757,0x670004f70002470000d9,0x1435fb25f0004f705400,0x47900000073d0003390,0x1c20833ed3810007d3,0x24f2d700823d26f00000,0x5592c925b0d25,0xa911502b537143000000])
    | 19 => (joinWords [0x1395372183,0x731b614354d0000002db,0x2470000152490550002a,0xb34f0000000000000000,0xb70006430030b200023b,0x2812391e717423d0001b,0xb6550498e929d84f1434,0xf709a21c59d61f000000,0x6f731f0001fd00000001,0x10000003850000231852,0x974f550b8d91c043f000,0x2db8532e15fd7eb14,0x36af3450b71f922543f0,0x313350002d734f347000,0x7ed23960b54958d90b12,0xd3c37f566b64b1250f70,0x312d550f34f539,0x8f747d00000012,0x400000000066f0007490,0x159f0d843f77d945,0x44779b0be00024734525,0xa7c773107b95772b6fd4,0xbb03133950f5370ab3af,0x66b7916e57811194697d,0xf5a70a74c90090d643f0,0xaa72d23b35f000000823])
    | 20 => (joinWords [0x4dd0008498,0xf0008050002777b1235,0x62900050f16500000,0x2000089d56123f5396,0xeb43707e37700037534f,0x2643f6e759f0000315e,0x523073950f6872631560,0x23b0005bb00043f0a6,0x25f0c911c00024734,0x55098772833470000002,0x6e63f14200023d00038d,0x5db4c32414c94f,0x74f70009632395535e10,0x88507b347000033048,0x2d100000000018b2a500,0x3b538f00017a0008c30,0xd900000056379350b73b,0x10c1f853748113834577,0x753934f3c991d0046f72,0x592470001534df1fd973,0x5d3ab0335395b524500,0x22600012f00019c5915,0xd13650440003d50006d3,0x59925f25f6ab2b32470b,0x90000000000000000002,0x393495ff7091714df1f5])
    | 21 => (joinWords [0x1a823b0fb1,0x1d0015894f73473c34f7,0x54d02d3458094e53cb01,0x15155090000002b10006,0xd00021f805163361000,0x7b58df43f6c52bd87574,0x50091eb56314361d3717,0xd72db9312dd4df86323f,0x8a526f0b700b90f25301,0x10d725f0000002b54f51,0x285f34b7537003251000,0x5590003e100000009d69,0xf7cb0000332457ed2513,0x6584726b34700f000000,0x950005070000003b,0xd0000000000000090000,0x4f700080753d573001,0x3343f43f1bc64703e32,0xd0002470000000000008,0x274270a54d1252505000,0xfa09322a5b946100,0x52509d8bb71907127d6,0x6b5635a147175d80723d,0x3452db02b23d1e214334,0x70002012450118891452,0x14000247000000000000])
    | 22 => (joinWords [0x60101123b2,0x4762758b0003c10007e1,0x92b34508a09d7d50003d,0x508205f29703c7eb34f2,0x6b23d1f650f00092925f,0x5690000310003fb34741,0x114d10e0bc5570b01d40,0x83947353723b09636b,0x37b2772d70000000000e,0xb4d34f70000002480000,0x5c72b73e35373ab000,0x5498255e300900000034,0xf0000291140613bf3415,0xf927351791f0091b123d,0x5c341542b03f00000000,0x9154c50000005a78112,0xc500000000000023b263,0x3a10002390a723921e2d,0xd52f00004600063d23f7,0xed0016cf0004f700057f,0x25f6dd7c92cb0005b501,0x40004fd0002288d134f7,0x98cf0fd23b955031227,0x27d1850244c756b3af3b,0x74136993ef1973475c56,0x576850bf34534550f15b])
    | 23 => (joinWords [0x3152390003,0xff14103549904c02b869,0x11f53b6cd16f66b93d27,0xb50f1df1ca1b51be2c70,0x7f700050f70776d,0x2130dd7f700000000,0x2b751b2815d94f723d2,0xd762339f003537245501,0x8f0001720001cf42d08,0xb4990344f70000000000,0x77f0dc000000,0x36f0000003451160000f,0xf8030000000000003276,0x6b78300096500000050b,0x3b6330005077c34c576,0x143f14a34f5112320009,0x30000333eb23d08726f,0x76f13734527739343f24,0x45a30314f13d58f973d0,0x9f0002b500034f000033,0xb85112815ef27728b23,0xd92706e2b529749d5954,0x7553d34f28133324770f,0x50743f3897c548d6e944,0x734f2a323b1ab4df23b1,0xc94f5247509537445102])
    | 24 => 0x53b1d74df
    | _ => 0
  (limb >>> ((i % 170) * 12)) % 4096

def proposed (k : Nat) (ws : List Nat) : Nat :=
  let h := ws.foldl (fun a w =>
    let x := w % 4294967291 + 2969
    a + (x * (x+7)) % 4294967291) ((k+1) * 2654435761)
  proposalAt ((h / 1570 + shiftAt (h % 1570)) % 4083)

def panelMask (i : Nat) : Nat :=
  let limb : Nat := match i / 81 with
    | 0 => (joinWords [0x13f0514,0x450000e7800652c00233,0xb050495028225800473c,0x923c04d4490000a280,0x65408082801044f000,0xa5800052c0002880081,0x50804024002064600009,0x81480040e94060556,0x9088b0005558242e940,0x615420101a50181d280c,0xaac1211560903a50181,0x5280c2cbc14125a0a092,0xd0504550242e9406165e,0xa08ab0485458002aa41,0x215420100a904855280c,0xe940214500808250181,0x9002400c811024602003,0x30440890008448004224,0x203004401802204840,0x40224002030044088800,0x848c1402400221130000,0x9000884840410500a082,0x40504128082090041048,0x2092101009002804840,0x40242020024010415000,0x24301410480208280404])
    | 1 => (joinWords [0x504020,0x1800284cc1dc2c7e6016,0x3f600a96a8854a4cc2a7,0x20a163b700a0c00050a0,0x266aa2133315030518,0x14300c2252220302700,0x1818a80c015406044a03,0x550180aa044c404060,0x46203034401819804424,0x220202142430090810,0x440c1422060a0240114,0x92808a0b01450680aa9a,0x501851a022a0b0141468,0x8a8960019d780c2cf81,0x5512c0033af05859f82a,0xa4fc15535e0b0b3f0554,0xd782c2e5810674a03283,0x4044592808269407064a,0x280a50105120082a580,0x653c0022a501851a026,0x28f015514a0302340445,0x1e0262e940704580a093,0xe05049d82a029406052c,0x1b9f000d4f800ccfc1,0x4527c0209a5018995808,0x227c00351c0033960011])
    | 2 => (joinWords [0x707270,0xa9689814110826608a07,0x64603813b84cc5542a5,0x80603044403823300c01,0x142a5a02152d03099822,0x854b00c0e2ccc0300460,0x38323054940c0e1ccc05,0x40603823304c81542a4,0xa0613205502920101414,0xc2c3620161b300b0c98,0x586cc00a0a06161b100,0xa96810586c802660a816,0x19300b0d18054b00c2a5,0x20614090303821b0586c,0x580c062a1330570a9099,0x854b50c0c06601409000,0x99c3b0582c54266caa13,0x365503801b854f40c0c0,0x66013387202820081808,0x942c366c141902030118,0x81808c82c36621330450,0x99c3a84ce0c428120011,0x2800099c3b04cc1dc285,0x2020602230a9f8305004,0x426006e152f030b0d8a,0x85864cc2426201409300])
    | 3 => (joinWords [0x12f8104,0xa9383809004099590079,0xe8513c24800a29201038,0x424484002cebc2ae10c,0x7af3e621c041470d44,0x63800478b773e302020,0x1801200c00121660910b,0x304c0990230638004460,0xc09600191410010a00,0x81050000aab048438323,0x1e1512e942804cac802,0x3432032a8101850000c4,0x8400238331034b2080c8,0x620d9ec0931e2337961b,0x235f7881fa5a373ca440,0x8e74c04fafb0b3950551,0xcf0008f16ee053c00323,0x4221228364467800679d,0xb7679e0019e0dc4c0f19,0xdaf4b46d6504e8828364,0x44780064b8ff3fc5bb9f,0x49000467b064d2400119,0xe05110e020907100539f,0xb03b848011ca8298e780,0x67290a634fb306c2408,0xe18004654080c240006])
    | 4 => (joinWords [0x1949231,0xb20dc28a0881597cc0ea,0xbe68751844028a220197,0x910fefdd87343343f82c,0x603bdab7660e80014a04,0x29870a00c0c501a5b387,0xe72c018c08942a7cce13,0x3e77091888048a4402a7,0xa2e1afff873833b873b0,0xe0c78ceecd3c8e850c14,0x2adb81d959006241302,0x5045402ac1214d40c0ca,0xb04853423031904c18e0,0x8cc0a1a800cf000caab9,0xa1c88a208a1288051540,0x4b9dc19460501223300,0x51154024800225f6e0de,0xfbd87f7edc3cbbdc1950,0x440aabae874b000ca280,0x4b8eeff1e001155774,0x38a88818a08040608a80,0x3015402481142a320615,0x1f070a8983854bc1c0c1,0xc4002900866575039832,0x2027e0aae61a80030d10,0x53b4009ca360eab8487])
    | 5 => (joinWords [0x3c07df,0xe24dcd9c1bb816803bbc,0x49b835f82ff8f01550e3,0xc800b300c83e3abb2840,0x200f86c6d9f879f32198,0x334b20a1a59050706260,0xdf82ffccc14414201001,0xc4019aa0c1db8f9b8166,0x49019e5011d29cc2b2a2,0xf3db0379e5811b1f3b,0x58fdd81bcb077dfd85f,0xc201014100834a030ae,0x1aac83e319b67fe07fb9,0xb036ded81b3233bb4a09,0x4112820261c08118e040,0x887100c9620990a10080,0x6864141c19981c355019,0xf80135280c2c840402bf,0xe06cc12028cfc00fcfe1,0xcd8a08040b386c82e200,0xd9c19981c35500c12028,0x8700090710048c8660d9,0xf1d150e021961406070a,0x339f879dc280808708,0x5068082ca50105cf0a4,0x8e783245a5d4d19e85bb])
    | 6 => (joinWords [0x16f7506,0xdfc3fde792045a83076e,0x3e686541242e7a40ef2d,0xb0720c1002f2d9418610,0xa8ca0053d775670d54,0x2c39400bbff0f60c4002,0x8e1009579c05952090ac,0x8c8033433032ae1a14d0,0xcc0d9f1d13efe6598708,0x4a7feeece1aac838171,0x67b54eea4a060704628,0x30110034b2aa0c866086,0x433563e08ba73b6aacc8,0x422c3c6676a969981b04,0x9d964555092000869f74,0x42cfbaa1c7d5517fb756,0xbfeabb1f1d95aff6e6d9,0xed913a9e8380f1dcd9a7,0x90d0d2ca002807041802,0x3826803bb9e87b3c943d,0x8190edcf6209306008e0,0xcf43d9cfc177d420100a,0xb00851e03fbf126ecce3,0x855152f0708800286860,0xf60a8bf27a501852e2f8,0x99403820c04400643206])
    | 7 => (joinWords [0xcac803,0x3423020f0155156090a7,0x6660a528011e15d08d0,0xcc0c784ec26506010a00,0x21048010864330614020,0x2190ebd1350d46642bf5,0xcf43dc17178acb09d16b,0xb86ed52c1ef694e675b1,0x8017a50185ed6c0cc7b0,0xcabee06818400297ba8,0x20610080c866e8782446,0x2620194bc14133e00bbc,0x49011e24c01e960f6878,0x885c5b833a2d81b0f01,0x5534b07a79f8079d280c,0x2e7a164f3906263c0414,0x2e200967c01f5c3550b9,0xed5bbef6add990c6074b,0x660ecaca833e3bba1f19,0xd4abd8065960019af481,0x92a8aa0d97dd02abee83,0x71f541dbcdc0adfee096,0xeb7041e29ab32f201f4b,0x7706c84a035a00ee9a70,0xa0d95d00f3501d0e24dc,0xe94041fcb5606544212])
    | 8 => (joinWords [0xcc9803,0x3833b81904c1aa520614,0xad002e24c01b26801d56,0xd0e69e402383330190c,0xc18d08c0c70266032118,0x353bc01997d00f2d7504,0x656401990cc18e0ccc06,0x6600e76c01ebc1615bc,0x90764a400354c042b2b2,0xd51050ed0c82858826,0x4312600f3c0032524030,0x98c0a854b40c2c366006,0xae6069841b81cd9980e0,0xccc06433063053001a39,0x81894800c6b660654c34,0x39868802812000c08800,0x50c140712600d9590066,0x43306383330532400a9f,0xe00c706660343303190c,0xc18e0ccc068660632198,0x32a81a1f093004286404,0xc280c21291008b8eea99,0xf05130602020a01011c3,0x5501a5807f97028a1411,0x166099152142018006,0x2ec1300d04c045c5032])
    | 9 => (joinWords [0x1ae0585,0xa96b181b1d81aa5ac61c,0xedf83383b381714cca56,0xa085c56321e02aa34b3,0x2a0d7c80c6b640650834,0x2ae101f390f66cace83,0x3011001879000882604c,0x8a8054c1039210819c3,0x540152d53055c1439c18,0x9818590014e570265664,0x1d094c018495014ed302,0x978383321080d570d0e5,0xc5732cf43ddaac101450,0x8083400545582409a19,0x18d7c40ccac803a66b8,0x153b5c09959d06643306,0x3833300d0144294a0049,0x401199982a81717c6438,0x1231c0091343703b2b3,0xa0d9499063c055430330,0x2ac12156609919e9393,0x4524008f1c9da5c2a085,0x40132624801f7920ecd0,0x5d0ee18a8069441477b6,0xed959004686e87e24c0,0x1e94c61666caa1335550])
    | 10 => (joinWords [0x340054,0x69441444000c12c00273,0x30550a9681824000a120,0x90e1aae85982641904,0x81b3ca0238480312a200,0x5b4b20a03808339f8517,0xc02206140144b8806c6,0x421061a0206efc17573c,0xb33ded833cf2c0ce7a0,0x4f3e002b94d031321d8,0x3aadb2175e630acac603,0x6161401a19a18e0ece1a,0xf3585656641b0b200157,0x90e6866043011001a19,0x80956d10a5c503265254,0x1384aa01545908484403,0x656701aae1a1d8511013,0x30450656701a84020181,0x15019e051149004c73b6,0xa0f7c09bb9e019969671,0x4228100d819101c49b83,0x343543a2802173c0a326,0x82887656701b2b0a0704,0x200ab0484343743e940,0x6178936079e059128221,0x854b58c2670ee1429100])
    | 11 => (joinWords [0x3c0676,0x32199b0f01411a49550d,0x2ce88696754190ccd8c8,0x66ed3f87561802200c01,0x100e04cc13385701e03a,0xb0d015516709d0b104c8,0x3837702cdb3233ca0127,0x6ec870d5746796064e0,0xcdd07077601e3aaa1c19,0x18166d910b36cc828201,0x34920a1c355c0b386e8,0x38377477b60cfa5b0503,0x405cdef6c158f01734e0,0xddd0c0c8202e2c1de7a0,0xece0ddd0a104c01e02e,0xeb4b2021660911c4983b,0x59822434b00a13c0013c,0x49833d280ead86cd8267,0xee05c50321e03ab1710,0x8a660a219e001989000,0x81c79180e7cc80643376,0x5983742ce1ba1a590403,0xc077638331067a006fbd,0xb0772a050439f310171c,0x1db3e003a30044049000,0x42cc1321a59050706660])
    | 12 => (joinWords [0x545032,0x1c02aa0d01550a980246,0x9e40635f302596cc12bd,0xa064ab06879f83ab53b4,0x9959005a5838734330,0x153b400b4a070e484002,0xb259801a71818d7cc056,0x5b302e2dc03cbc141050,0x8088a0001558242b2b2,0xcd0cc0ce1aa8065440,0x1d5340c0c8660c240404,0x440001f12600cb8a0636,0x41b8545000097140c966,0x990ab0485320901e124,0x4388023a5838569641,0x432b200f0a02021c0411,0xcfc3fc86010138b7007c,0x59005321082cfe1dd878,0xaa95ff0762e2819386a,0xa02c3660161b30070d54,0x4380044680922340512,0x2a2408d4a4080c866c07,0x84e856961541c1bb81a5,0x9d50706e68df82eee781,0x424e0dd50e1aae8cf02c,0xc9c1b9a33d0b76707760])
    | 13 => (joinWords [0x3c0756,0x3c33311b1ddda9da0642,0xc0554df82ee97140c92c,0x319e8013cf800a8b01,0x55156090bab0504321dc,0x367a16ed958506686e86,0x6567419a1b81f8936066,0x43b83d280c01a1b81f89,0x36062401043211834fc1,0x151949506cace8165674,0x1b86aa0e5f0e0d3f0154,0x1200820a01010d04c0c3,0xc07761a02aa294061557,0x90fa58385548242990e,0xe1956580a686e8655b64,0x2990ee174a630bc49800,0xd298c2e7b60ec8820044,0x410023218832a8b21556,0xd902ab6c852420013292,0xd893007c5b80364640,0x1b86aa1b1c00039e803b,0xa76c01a780067892005a,0x58386d28082716e01a3c,0x339e0019656400aac1,0x20556080acac00345000,0x9104008c8660c643302])
    | 14 => (joinWords [0x67800673c00339,0xe0011cb000ce5800673c,0x33af01855182401a19,0x81b5e0b0bce980334330,0x373b600d958006ab0085,0x6544018b016166602a19,0x600193432031a18818a8,0xa064c8c8033423031a09,0x818680aa99e0019a9681,0x832b200d4609003c0514,0x2e28096940607893002c,0x8c0039982a854b40c078,0xbbaca4803cb000cd2a4,0xb3da0263c75541e03b,0xb15100ca5602099f0515,0x2423011715cc8b8e0ec3,0x40454e24c1d8d01450a8,0xa0255250206944102940,0x60589300268660665240,0x177b60af3d00359f001c,0x6d641531260cf893067a,0x501d5cb000c658004534,0x3c49833a768196580,0x64c866e8643372af781,0xb1e19990c846ad3f0756])
    | _ => 0
  (limb >>> ((i % 81) * 25)) % 33554432

def liftedWord (i : Nat) : Nat :=
  let limb : Nat := match i / 81 with
    | 0 => (joinWords [0x280504,0xa0008e0800002000908,0x91000220e0120020,0x1a02a04000d00002100,0x520000214000104004,0x400200200002a30480,0x50202c1004170a00032,0x40180158202020000506,0x40001420040c0c0,0x212080082000045024,0xc1c0400140800830081,0x50000200000542010a8,0x80100040020001500,0x102200480140242a040,0x108030381000092004,0x100017080102050100,0x1000c001006060001003,0x440108020048000040,0x8001004001000200400,0x10020002020050080000,0x84080000400021210100,0x14020209004104200010,0x400808000400040040,0x2002200001000024201,0x20802000c000402008,0x100010100800080004])
    | 1 => (joinWords [0x1028000,0x89480804090004042802,0x200080a000c0510024,0x20011210100810000400,0x84060442020204010100,0x400800400600108000,0x8080010008008480001,0x3000081028400810020,0x60810100100402080c01,0x5430a000a30045004020,0xa480024540301220044,0x49000c68c16024600883,0xb04441502c0084011040,0xb008004090902002000,0x2430a0028300441c2802,0xa0400050400121e0010,0x1802608400140380a20a,0x100810800208c0111030,0x8001000c1400060c381,0x400620080a1018008000,0x6248003306000193000c,0x8800c0ec10106000090,0xe0100400044884002242,0x20811000c05000c6180,0x442000831001408000,0xc21000446200081a0400])
    | 2 => (joinWords [0x200520,0x28011810210820028206,0x304010b0200499000c0,0x6204150009182800410,0x8104c140902020010,0x81808840c04441018000,0x10900810208406608801,0x82500841080c80c0021,0x4c12380400801381020,0x4281202040022009200,0x448182870040400010,0x8001104800c420020210,0x2a0002018001020140c0,0x62a02100303009984020,0x80004010007010039,0x40c0880448600224600,0x20380050e080080a0004,0x8500282a88100400024,0x6004082202809981044,0x100a100a021200010038,0x108d002070000410000,0x210000102000042a0001,0x24400182a88048c00042,0x40803031502010001020,0x800c1440040400008001,0x81020080a18040108010])
    | 3 => (joinWords [0xc0007,0x8044c901e010800f058,0x18000020003c10444100,0x11324138042041c12000,0x2034800104019006000,0x1872004f050000100008,0x48000424000441800041,0x84000020008410404100,0x10138380040600029296,0x99003b9a000006000,0x8700066080220140031,0x820880030001a1700004,0x13004204181602000208,0x202004021000010804,0x84081024123040030320,0x1008440422081001110,0xa16000181180285a0001,0x2403090802850200c082,0x440602060a008181018,0x41408020060030013,0x480054284a001000110,0x91028014100828360002,0x1230090c180102c80242,0x6200100020a049801868,0x800a5804140903030218,0x10201828360c0400050])
    | 4 => (joinWords [0x406020,0x1012200801024a000944,0x402204001029000810,0x88000800062030010809,0x1080000410442010130,0x20a2000248040041100,0x20003100c0084042080,0xc8003102022080188880,0xd0081008892836442400,0x24c280086084020d220,0x20e000091000e800071,0x42003984020010810021,0x480110c1800070004c1a,0x40078380402240009496,0xa900b214005146000,0x8700045081102408380,0x4d000003000444004040,0x40012203400101900328,0x32800b81264119a700,0x6481010041380040044,0xc306a2202000d2140169,0x1030200801c880800070,0x401684000348820c8880,0x90001048080822000402,0x2208009001004888d000,0x400064308800041110])
    | 5 => (joinWords [0x615804,0x1521c01820e0a1588002,0x7004104381084a01143,0x550e1000782038221001,0xc8814880080088110340,0x20821a0850dd0e202004,0x14110310020010008008,0x20040490220406810202,0x40814030108150200828,0x52010840820240050,0xa0a8010410000200880,0x30444008014044010004,0x2800856000100600142,0x84402071209800200,0x1c540900a3800410424,0x10820400a0a060040002,0x5200020a00001000064,0xc802400400208001030,0x400080002c09022061e,0x2082001802000c1c00,0x2002004a43800448221,0x40c00020022004241004,0xa800400444880002100,0x1101204081082400481,0x10040084020002010000,0xa0c0200140808100060])
    | 6 => (joinWords [0x408602,0x41c000885801057cc0c2,0x10800508440082020141,0x110040808220a4023016,0x20490c80060068220304,0xa800602806200100038,0x4002c496950009900462,0x81148042886000081,0x84008400871041c16184,0x80b00430224020b02,0x1021882070020208720,0x19f33008440024222012,0x910020a820610660442,0xf0082087822832001801,0xc8080c2204a40008201c,0x132080c2802e0206044,0x8003420022208101404,0x1484010b40222da01440,0x20008080004500009000,0x80842090840420210030,0x21004808400608404220,0x10032022a1a0c8002010,0xa4400100381080c00200,0x22010211001014000800,0xa010411010b840010980,0x21821608947800613804])
    | 7 => (joinWords [0x1a5800,0x21320040e040084e8006,0x3e66028001d308008888,0xb02011005c264003d116,0x40100000084000d0800,0x23060800c25080408248,0x2c300014008c86040680,0xd20070d3c00042006b31,0x800058580002080830a0,0x8b4b00050801a02008,0x808081108004e4240376,0x4120006020010201101,0x448508000202202020,0x8050818880c200088420,0x4908010b21000028401,0x940e80110240001c801f,0x91c00204208c8a000402,0x68018802424e100021,0x49050001a0822301808,0x8008000502023040d0e0,0x4000c9000302800019,0xe410e86080002000248,0x1081820408068120100,0x141082a040c140110681,0x600380076401a0080044,0x8800e10504408416004])
    | 8 => (joinWords [0x800780,0x4943500802c044836224,0x380088000c280122100,0xf021c823308002d0801,0x62540010229000508013,0x90801e04810464200288,0x30e14014201c20000802,0x838040006c2860b2020,0x11221419910a08881016,0x20102240070208040,0x41800800082000600202,0x1210030400364400f045,0x260182340040238108,0x2201000581000e24104,0xe00890406a300441202c,0x80500540830000212400,0x900240840300708a006,0x52218103a0e0180019,0x40e1a078008800e1104,0x824805080080860440,0x41018040448010007a,0xd1802249016402408202,0x10500500040400202480,0x30448380800d28006104,0x4500710221200460040,0x922000d2010328c0801])
    | 9 => (joinWords [0x612804,0x20410282940001a40865,0xa7800020000130001a88,0xe0210220044080408201,0x1501100208400345c20,0x22081410880d444810,0xe003b085c110410e446,0x8280601444040108034,0xa80080050908401d1400,0xc280a02010002829240,0x24022a0248500600300,0x2218801800c088862204,0x252220888080051030,0xe10412802041151008,0x82800e052500088089,0x80490c00400488080070,0x2009110800a814455004,0x16800204340049102042,0xd0002086a051f740109a,0x81045021228010902,0x21420948c2a088508072,0x3042911801808b0e8005,0x2522d1a000e81c0081,0x4443120348808380504,0x4c12010d040060020003,0x4000227080f22108230])
    | 10 => (joinWords [0x2c0044,0x1001c0012080c4a00a60,0xc80210e403ca00160430,0x6000c82031c02000b00,0x1038002858400026000,0x1070004818004b830044,0xe003eb00a20688a2200,0x400811010c00820c0894,0x90008808830521401300,0x89088e22044611012038,0x84300048818045040011,0xf000110240884005040,0xa4401204101930080899,0x408608700253a000b08,0x10540e004a34000c280,0x904c4110100e840883,0x109c0005000144005032,0x10040420003880040a48,0x6006005021690030a91,0x4005a00860c82231d03c,0x4112043081022140003,0x20410361040643420000,0xc8023420404812008424,0xb000081000a218000948,0xc20000044000221280,0x30081830e801212044])
    | 11 => (joinWords [0x1008220,0x21811008280109480044,0x3020240c101400400381,0x44032022031104220,0x99000484080242004,0x21080008800e00208022,0x15028010010002408904,0x420480060100008818,0x20240a400306008a0809,0x900404c0850024202088,0x30802a00082028800681,0x8411111009d44017020,0xc82200e411c2001e2018,0x20061008292003111001,0xa08a09d109000e904411,0x2a100378427008488001,0x2c400cd0160422800610,0x440100640110348010b4,0xe000100002053a000200,0x8088044860304420013,0x81200018604088484000,0x2000190b400101a008a9,0x59224008a10200d08,0x11404820210802c0500,0x10058008405200322401,0x990200ca03400941b030])
    | 12 => (joinWords [0x400300,0x20014042c100143050e1,0x847005180020a0100146,0x28440030300202f0,0x42440908c40004238,0x291c00420a80180080,0x1007009021a08909d064,0x4822426418e0140042,0x9801a03801001110400,0x40180901384081920144,0xb002201801010508028,0x20401130160258090008,0xac000203440980aa1e00,0xc220215040220c001104,0x402802020508030a0280,0x5106000824008c18002,0x41810118580008300044,0x84400301020180801088,0x40c40700420b402306a,0x1e128800087400c20c0,0xb02200f080302820809,0x42040ca0a2005010404a,0x28160401024020a142,0x809000c86040012300,0x248400405240209080a,0x840a404203220022a004])
    | 13 => (joinWords [0x406080,0x203808410c4001489006,0x600301000181800014,0xd0002120842c28003012,0x20080050460028060144,0x2803200405008484402,0x15c30344c0140148c001,0xa0500c20088a48022100,0x1503841a81500244e100,0x265000312800e0840020,0xa281005811100200a81,0x4500408802204c050088,0xe016141002000a0500,0x200a004804582000803,0xa0518010250442019c33,0x1020402812201860100,0x1002c20491800508c006,0x86606800b081021e0840,0x2c201843000209881000,0x88a400a0014103020425,0x10e0008424808430002,0x25b003204080116000b8,0x82220c03c0229200441,0x404a180042421011820,0x80143400040852010414,0x118008806040c0408482])
    | 14 => (joinWords [0xd2c828,0xa00e4a4020a70830121,0x401480800648c1b32100,0x1040c0882008041ca400,0xe42011d0504ea840006,0x2840301201010900088,0x19024020020e5200090a,0x3004048001430a008028,0x102100540841380400,0x9482800404c002288008,0x80c81402280031100010,0x20c01018790008704001,0x2444012188220c088062,0xd01082684943541420,0x8125800050022018230,0x66a0000a1007423a000,0x9221004081d33600003,0x40490000080000125,0x10000200902282000,0x8100008040826830157,0x420000c50000a2500032,0x800048700155400b030,0x405900e0019b01600608,0xb021828002c180020700,0x548070028068815000c,0xa001805150c06800280])
    | 15 => (joinWords [0x290007,0x244001012081c9004058,0x10202020103920000889,0x40021800430e3000291,0xa43400161b30002900,0x38a000111400008a8000,0xa0401020000089800424,0x40205440000832088489,0xa1c005420b8220700,0xc808100204006024010,0x2a000a21858500200e80,0x40074414009a1400b130,0x405000804540809a0183,0x50d09000991007040402,0x1a0402e000411300a008,0x1000a818495004086a0,0x61674010008c88860ec1,0x82521802000c0180041,0xa411001701802800821,0x2812001d030048020344,0x201a22208a0001008c8,0x20350020023a14305d04,0x6088080074101c40008,0xe220500060303020085a,0x10146d90050400028001,0x43012020c0cc01841811])
    | 16 => (joinWords [0x41114,0x101038010444818400c4,0x4025618802a1c1998010,0x88e00c44760720010390,0xc818080831005c48000,0xc03400141800a8080450,0x50028042004104017008,0xe81240103810220c40,0x4700840080040403a002,0xc0448020024030086000,0xa084111019040c1e0004,0x1080a20900010500c004,0x80206060113090060110,0x10e280480440042900e,0x201005002a32c0002044,0x2900e801081000803081,0x2208001100018c06008a,0x22c80240001b01200490,0x90008808038200006100,0x641810070690004d000,0x4a10000908010c048206,0x42000221020180a400c0,0xc0009440400a20020510,0xa8800032201011100,0x8810022814040402008,0xa0291012830401125010])
    | 17 => (joinWords [0x86000,0x8c90160080c405445800,0x2560010a190108820644,0x84602301103090055090,0x90070c10030640010340,0x110810668400084a000,0x8a0020c6082061920018])
    | _ => 0
  (limb >>> ((i % 81) * 25)) % 33554432

def liftedStart (i : Nat) : Nat :=
  let limb : Nat := match i / 157 with
    | 0 => (joinWords [0x2271110874,0x43021610a083c4142061,0x107f83f61f70fa07c43,0xdc1ea0f307883be1dc0e,0xd07603aa1d30e8073439,0x41c60e106f83741b60d9,0x6b83541a50d0067032c,0x1900c506102fe17a0bb0,0x5c82dc16b0b385902c01,0x5d0ac85542a214d0a485,0x1428213d09c84d826412,0xe095049824211d08c044,0xc21e10b083840c1fe0fa,0x7c03d01e00ec0740390,0x1c00dc06d03601a80d20,0x6783301920c7062830c1,0x820bf05e82e41680b105,0x6029c14a0a004d825812,0x208c04382080fc07903a,0x1bc0d406503101740b6,0x5602901380980490238,0x11008203e01e00e80700,0x3601a00c806002e01600,0xa404e025011808003a01,0xa00b8054026011007803,0x40160090038010004000])
    | 1 => (joinWords [0x4bb25a12c0,0x9584a8251128093c49c2,0x4c125092048c24512189,0x848224011f08f047323,0x791ac8ce463230917c8b,0x6457229913489044321e,0x90dc86442c2131080836,0x41620910388144051ff8,0xfe87ea3ef1f48f947c23,0xdd1eb8f4479c3c81e28f,0x7783b81d90eb87503a,0x31ce8e607283901c60e2,0x870c3821bf8dec6ee373,0x1b78dac6d03641b08d70,0x6ae3531a78d2c6903441,0xa00cf06723351988cb46,0x523261918c7863231418,0x78c3060e30217e8be05e,0x62ee1748b905c22dd16c,0xb5059e2ca1630b0c582,0x2bc15b8ac855a2a91528,0xa8853a29b14c0a4c51e2,0x8b1438a084fa27813989,0xc44de26a13289844bc25,0x912b894c49e24a122890,0x847e23d11d88d846222c])
    | 2 => (joinWords [0x7963c91e2c,0xf0e7843c01deceec7723,0xb61d98ec275b3aa9d40e,0x9474439e9ce8e6e73239,0x69c9ce4071a38a1c38e1,0x47063811bf8df46f6379,0x9bbcdd46e536f9b68dae,0x6d13671b20d846bf35d1,0xad4d606ab3541a90d406,0x9b34a9a44d1a68934199,0xfccf667733999b4cce66,0x232e1958ca264d324190,0x8c7c63a31a98b8c52624,0x30e9868c2c6123079824,0xc086002fd97d4be25ed2,0xf41784bb85d62e8172cb,0x905c22de96e8b6e5b22d,0x716a4b4a5a12ce9668b2,0xa58f2c61624b0c5812bf,0x15e8aec5742b7159cac0,0x55a2ab1540a9854a2a21,0x500a7453629a14c4a5c5,0x2a2929480a3651628914,0x38a1250527f93f09f24f,0x427713a49c84df26e936,0x9a44ce265931c98a4bf])
    | 3 => (joinWords [0xab7558aaad,0x54caa154daa59520a8d5,0x43aa114fea7a53b29c54,0xd6a66530a96d4aca5052,0x5a919480a3a51aa8bd45,0x2a25510a86d42ca10504,0xa8154009fb4faa7bd3d4,0x9e64f0a7713ae9d14e62,0x7193809ba4da26bd3529,0xa54d0266d32c9924c6a6,0x2130497e4bc25c52d696,0x64b0a5752ae9514a7252,0x128a94149da4d926492b,0x494249123c91a48b2445,0x218907480a3e91ec8ef4,0x7523991c08db46ba3511,0x9e8ca462a3011748b645,0x8a2b114e8a2450226d12,0xa890444a2090f8875437,0xa1a90c885f42da1610aa,0x850425211507e83a41ba,0xc5056828411a07502e8,0x12406a02d00c8003fd9f,0xd4fe47ef3f51f90fbc7d,0x93ea1f38f907c33df9ee,0xcf6a7b23d61e94f4079b])
    | 4 => (joinWords [0xdb36d736ad,0xb4cda16ceb665b26d8d6,0xc4b60dafad766b8b5b9a,0xd4d656b0356daaad4f6a,0x4b50da7ad37699b4bda5,0x6d266903471a30d13686,0xb421a06d0067d33d59de,0xcec67333859bacd9669b,0x339992cc465eb2e1964c,0xad653b28993ac9964a32,0x3d914c8564031ed8ecc7,0x1636319d8c4c5d62c314,0x9898c4662030e9868c31,0x616309d842c1d60c304d,0x81cc096022ffd7f4bf65,0xf8afb17cebe25eeaf617,0xa4bcc5e42f0d77ebba5d,0xaaec9760bae5d5ae9974,0xb9a5ca2e3d712b835be,0xaddd6e2b6b5b2ad816b8,0xb595aaad49698b465a1a,0xd05678b36598acbd654b,0x265922c81638b175892c,0x39612b0457fabed5ecaf,0x15762ba15ccae456fab7,0x55b0ad3566ab1d584abd])
    | 5 => (joinWords [0x10c385f42e2,0x1650ab852c27e1330938,0x46c22610707d83bc1ce0,0xdb068831c1760b105382,0x7412208503d81bc0ca05,0x90278114076035015808,0x402a00afff7fd3fd1fde,0xfe97f13f79fb2fd37e6b,0xf29f8efc17ddbed5f62f,0xac7d53e99f42f9c7cd3e,0x61f24f8c7c43e0defef7,0xb7babdc5ed6f687b23d7,0xdeb6f577a83d29e86f3d,0x79bbcc5e56f267903c6d,0xe2cf12786bc21e04efd7,0x7d3bd5de0eed7743b8dd,0xbced976a3b3dd96ec676,0x3af1d6eeb27583ab5d4,0xeea374eba5dd24e8d744,0xba15cfee7a73b39c5cd8,0xe677313981cb6e557283,0x929c88e4071db8d5c62e,0x2c713b885c38e1570838,0x29c0adff6fd37d5be0de,0xb6f4378dbbadd76eab74,0x5b9cdcb6e33709b7adb8])
    | 6 => (joinWords [0x13d49e74f2a,0x78b3c09dd4ed67613ab9,0xd34e827373969c8ce2e7,0xb3829bfcdea6eb3709b,0x54d9e6c535d9abcd4a69,0xb3499a1ccfa673334997,0x4ca664731f98d4c56621,0x30b9834c0e6012fb97b4,0xbc65db2e89724b7e5b52,0xd49674b265872be95cca,0xce55d2a9951ca8253929,0x79494a3250d28193f49e,0xe4eb26f934c98e4bd25a,0x92a494a4a124b9234906,0x47d239919c8b64532269,0x11487642f211907482a4,0x92018fe47de3e71ec8f,0x3c7823b71d58e7c72638,0x71bf8ddc6de3671af8d4,0xc69233f19a8ca463e311,0x1838bf45e22e516d8b3c,0x58a2bb1588a9c53a2931,0x4389f44e226312e895c4,0x9a24311b88b444621910,0x7880c3f21ef0f1875c39,0xa1c30db86b43461970c8])
    | 7 => (joinWords [0x5882c37616b08d,0x832c0f602afed7eabeb5,0xefaf55796bbf5daaead7,0x42b975c6ae0d6f2b6f5b,0x2ad6d6a2b4759eaccd65,0x2b1f58cac35602af5574,0xab855aaac955eaacd54e,0xa9f549aa1d4f6a73535a,0x97d4b2a4d520a8e545aa,0x2550ea85541aa054fea7,0xc53d29dd4e9a72537a9b,0x14d3a6753269894c1a5d,0xd2da9634aca53d286937,0x495a47d22690747ca3b5,0x1c68d5465a30d16e8ab4,0x50a25511a88343ba1b50,0xc6857426a10d07282f41,0x2a0650268093ff9fd4fd,0x67df3ea9f24f7e7b93d9])
    | _ => 0
  (limb >>> ((i % 157) * 13)) % 8192

def liftedId (i : Nat) : Nat :=
  let limb : Nat := match i / 186 with
    | 0 => (joinWords [0xf82c0720c4,0x1404005c0bc1c8290720,0xc41403f0480a40281f07,0xc098160050480e01483d,0x480e00283c052000140,0x390620ec1d0390500c41,0x98240700140f83704c07,0xc1102905a01002836062,0x500200506a0500200b0,0xa0501a8340540a01483,0x30480141102903e01018,0x8050280c81882a0520a0,0x1802f05c0a8130280540,0xa41682c0560041502905,0x9c1300303e09412023,0x440840c80104007c0f0,0xc03a0640b81c01a0240,0x801902c06c0901a03405,0x40901303205c0c01601a,0x240981502e058098150,0x1a0280a0130220480580,0x902202c0501000200007,0x8030040380180201c024,0x180700402c0680c0140,0x2c0500a0120240380800,0xe0180280400600800800])
    | 1 => (joinWords [0x2b07603012c,0x36075016158080290480,0x6c3a00b036040048260e,0x61580480701c1501a01a,0xe40541a0470e207c130,0x5605a12c0c0280e01bc3,0x50140dc0980f8290da06,0x43604b0d61a825869050,0x900f8680360040a00f0,0x24050288670281981b05,0x101a0a40f86503413032,0x6308e1302c8620c211c,0x260600720502a8360a21,0x7c2f00902411c2e82403,0xe1702d80906c1582d047,0x981641c84c05e0d02c0,0x2e0341382b81406c1582,0xa8510680b82705409811,0xc1a01505c14c0a05206c,0x144038310281400d02e0,0x2a13c2704d09811c2582,0x80941241a01a0680bc03,0x8120321200480708a0d0,0x2383408a1180d0450880,0xb02180d0560b02100801,0xa0b01704208209002837])
    | 2 => (joinWords [0x608c002a2fc,0x5f0ae17a2f0528bb1742,0xe40d0b80de2dc598b615,0x2d45a0b31642c0588b0,0x2a050578ae15a024378,0xac1562a85489215029c5,0x30a514828c4d0a214228,0x4989413e2343789513c,0x600b86f13a2604a8170,0x300500b01413826c0a83,0x61342644c09212e2580c,0x81612a25049892122240,0x4801511e0484700b01a2,0x344588c0de22c4500900,0xe0380480b11215803801,0x1100502581802821c148,0x240ac2180c04b0de2140,0x38011080500c86f0961a,0xc1a05409820c2b02903e,0x208310140de12c408510,0x341302a0800521581886,0x20f41fc0a06f06c1ec3f,0x510de0501b0510f61f4,0x2b0290621e83e0620de0,0x501b0510f60a42b0310c,0x41e8270540f21e03b824])
    | 3 => (joinWords [0x508a51483dc,0x5e0c814805c6b0921ec3,0x34710f51563d0668f312,0xa2780d8781e43181b0bc,0x24358788bb17e284780,0xef11e250668c816006c3,0xc0b51b62cc048c812a3b,0x86606f0280d8570ed028,0x1bc1b0ab1d805c6b0921,0xd633c520b31d42504789,0x201a2d43c0b31d229874,0x9d152254490cd1c42ac,0x738bc1c4290730a91243,0x94720a91243587189219,0xa388708e00321bc1b01b,0x1be06c3c0b51bc2cc068,0xdd124370598b01780684,0x887803636c5a8da0361e,0x5a8d91882f0508d81ae,0x2a44e8d61aa2906a0c11,0xa62f0690171a2248680c,0xf1483386080919a33055,0x8cb178248650ba192024,0x58b6178320540a618e0,0x5c08878036318628c415,0x2d8608c31662d8540c2])
    | 4 => (joinWords [0x8e9240700b8,0x919222424808f91e00a4,0x74170382381381703800,0xe0488d83100e4686b095,0x1824645f8a123044c530,0xc720204c0d83622e31c4,0xa90922c3584a91516a05,0x1b11422604c520a1224,0x640b81c02e358839110,0x3205c0e0b017e3545091,0x1482fc6a8a121e0641b,0x1b21c298508a421a41c,0x848ab2180640b81c0324,0x244a90b0242fc6790a20,0xe424840ba14c31c808a6,0x20e3588301202840c828,0xc719e2fc820172060508,0x10a618e404638e817e2c,0x668b61c4400540cd16c,0x3887f80d1242a0710fe1,0x6c248540e21fa3a0638a,0x5012388668b61f83ec5f,0x8a11aa3e04e8cd1c42d8,0x7c8160280d83c0df1783,0x88490a81f42a4490e215,0x3e4530a51422907c0bc])
    | 5 => (joinWords [0xc38a429a618,0xc2984306608c091c2700,0xa4c013426a514a19552f,0xe5f8a497d28a5f0bd97a,0x2f25e0bb9762ea4fc921,0x742e62aca711d2385c8b,0x89700485bc1716e25a5b,0x49692c2d85acb5169030,0x909203805c5a08e1670,0x8e138b313f244594ac16,0x42c61302a162128054b0,0x96029257ca595e24c470,0x270472ba4d09e9362b84,0xa4ad91c24c11c2715a2b,0x25609f9572ac5149b155,0x2a854ca915127e540559,0x4f29c52ca514d29852ca,0x514929051c8e12628c51,0x4a2143284504a013f27c,0x4f49e13b2740d09c9322,0x704dc9b02926a4d00d13,0x32644989204e0a24c498,0x6a02a4b80212f02a4b8,0x9692c2564a8949282384,0x74170380300909203805,0xc48c9391c24c13092818])
    | 6 => (joinWords [0x4e90939629c,0x1598c0ac728af9bb3927,0x20e39c629a714e205128,0x61bc921c30fc2c0e11c1,0x152274541aa260700c78,0xbf37e6f89f1bd37869cd,0xd9ba3720a4dc00500848,0x2b1b718e304678c636c,0xcda9a73686ccd91b10,0x5c054289342484d8d511,0xd05c0e0d800035e4c0d7,0x1525c624d69a725a6b0,0x3792a3566a8d482e0702,0x94d403834e6989e9a500,0x81a80a92e34868cd11a1,0x2381381712627e4f49f1,0xa02764e84a19913a05c0,0xb99f072678ce99c0360a,0xcb99b02e048cd078238,0x4981784e02e6641a12e0,0x981504a11a13a01c0399,0x80ac0a0cb996296654ca,0x19302e2fcc91453222f0,0x919006263ca698631c6,0x34c618b31401c1a11b06,0x201c8d0a63124246b188])
    | 7 => (joinWords [0xbb20540880d,0x102c01a690d38393b46,0xed00a0034e6d0d99b23f,0xa6d4ff9843fc708d1829,0x620e4151fd0627f0c61,0xf90520c41c82a3f6634c,0x61fa3f2610c19f83ee52,0xcca9f63ea6c0e31a409c,0x4988e0540980a4d99da3,0x7675cfa0023e66101302,0xb346718d81ed244484f9,0x1e13e2034161ec3e0248,0xf79ee3da7b0d19eb2724,0xcc909221667a8f49e035,0x488a19d93d079cf31a8,0x24450cec9e53c878c911,0x213b4788f09e013a0b8e,0xa82a2ec6ecec9df3ae77,0x80d0380a81301703a28a,0x50ca21dd3b876c930470,0x2a470ed1d9376760eb9d,0x63aa584c61d418e3ece9,0x9c615023c4a1c13a41bc,0xe89d0178388528a41ee2,0x90678c139e318639ce19,0xa734630a419e304e60c6])
    | 8 => (joinWords [0x1239240a24a8,0x2e1a848c0141202e0700,0x112281525c06003a4430,0x600c130220ac13896926,0x2cc90d2084e484498b31,0xd948257d028ba4808fc9,0x205c47c4d91ea3c12647,0x49683805c48c11122476,0x8e91c89d0547551c1da3,0x768dd1b2353765d8ed23,0x43ae8cc158394648c4e1,0x1b34608bcbb1bb3b28b9,0x169432446a0ed1e84587,0x94dda2b4547551489445,0x2c08ea272684d91313d,0x44a891119c216072c2b2,0x22054885101ec15087c4,0xa08f3d84fc9113e43c7a,0x50e9b434e4d90e21b13a,0x1bc4aa1a15c3190ca184,0x2e318598ae1da8590a80,0x906c851099ff1426dd09,0xb318c44c8c21135050c,0xeca103b483d070c641a8,0x304aa0b4148249b02941,0x4d09094518c81d03152])
    | 9 => (joinWords [0x9c12c4fe50d,0x3f1a84fa9f13d92f1d03,0xed2a0054f40a41101f40,0x89e53c1ec4ee9d890892,0x4d49d53a12d3504b0a1a,0x734e49c496a7026c4b13,0x7a6b4dc4b1369364d89a,0xd351834d22d534267000,0x29330141200b9221512,0x4c9940a92e24c9940a91,0xc25e4b8982490360a132,0x263056035310a429a985,0x300d612a42483a4d1502,0xd8e09ec4be11c9b11c4b,0xc974d400337c0892e01f,0x120352d9212704b460a,0x5a4b24e454a5823811c2,0x614325695c909240a22d,0x52b25514c31d2a2534a4,0x944cf25025c4d85312f4,0x9e3584a90920e938540b,0x63827b1268a927293098,0x11c0240bc9812f02a4b8,0xfe18419a60d258150c44,0xa8d3a4a27a1a89713049,0x20901c0054900901c11c])
    | 10 => (joinWords [0x110290ac4d8,0xa2abf57caf55e0183a6a,0xec5488f574ae55c18356,0xe3343526a09650d5b2b5,0x23a544df93d2784e8afa,0xb456625559022562ac02,0xe2af23a544dfaae3b2ab,0x42885c286a61562ab008,0x1a955014096aa4a59095,0x500e4cf2a754c4846094,0x454aa915182c04c98951,0x12119a9b93a2752486a0,0x2e143542a814f9fc3083,0x34c1a9e538290d994d53,0xaa70521b329aa6c848d6,0x534a64289240b850d4c2,0x9752c0d881a955280341,0x5a9325e4b8931462a24b,0x5132925222ad29a861ce,0xa405b07805065c9304e0,0x2a4b547a8e0480880f92,0x251aa3017a8b364a28d9,0x9362684b543a894e2138,0xa9265104b5438ab16aa,0x1873a8516a2cc558e750,0x8a0c9c12c26ca0940a80])
    | 11 => (joinWords [0xc198128a485,0x7f2062fc2e97eafc142b,0xed371215f4be57c0343d,0xabdd022f60684e4bb204,0x5eabd179a0415c5d9792,0xf15e05d9022ef5dcbb49,0x93d166b8d722ec5d64f,0x490977166ba974ae84dc,0x9a5739215ccb949093d1,0x66b9171ae25c24d09e9a,0x726c975438a419e84459,0xae028a484a22df3c2548,0x5229c4045d96f0a81aa5,0x34c31d3030b74e98175b,0x8088922b05b6abc9b124,0xa24d12aada0f0b649a2,0xd85ae254a8ad65aab513,0x40185a6034122d202e74,0xce292426c4d028ad15a0,0x490289430fcb3d670260,0x58a4c17acd054b301c86,0xa4d412ca1acb594474a8,0x9bf27a571648a6440b20,0x5d2c719e290e60c158cb,0x140981b5884fd61ac229,0x654560ac057c5001203c])
    | 12 => (joinWords [0x19e92609c055,0x9e1386769b99d12c44ca,0x454625350cce5481d505,0x20a18f93444c4b59c337,0x66c4d096b3544ccd199b,0x3235a4c19893f3d80a55,0x6b3065e3a097b2e0246a,0x99686f658cac5a93d654,0x7653cb293d8ca0980123,0x54c9c969a825888d931d,0xd64ac90da9302609140a,0x91c6464e00a92d644c84,0x2b028640c7cc794d63cc,0x74fe1d521241d26a5359,0x8c7014b1b3f875484907,0x6340543113634e9289e9,0xd92ee470529a8446c649,0x824502a4b8bb93d18cc6,0x59b1762c2ad8ab14348,0x9dce0b131ac61c9b1342,0x7ac4988b10024c3c67b0,0xe1aac348394b3ec2504e,0xaba174c31859b3614009,0x8498461075534b0760c6,0xd828c7008c1181b0226,0xc4d180929340c01352ff])
    | 13 => (joinWords [0xb71246e4dc4,0x973706dedb89736d6d84,0x702384c6d6da9b4a8c62,0xada0d23282688989ea25,0x624cd89a22644a4f5b39,0x77446d98669846ca4fc9,0x13453d2d90e4b636c46c,0xdb09454d2319b020c6be,0xd50a28950ded79ae8a51,0x424e1ae35b09c1502635,0xa14229496b596b00d0f6,0xb573b2bd8bb1d95eabd1,0xab1d93b45d9791d75e05,0xd8ecaef6aabb5aa12216,0xc0d9a734f244a3059b53,0x6a4d45a8122150285a7b,0x4e096d34a234c6581bcc,0x79a745a5d9a592227e76,0x5a534943a7f0d394d63a,0x9a9a405c560abc532206,0x8e725639a731e71caf97,0x503ed183792423a488b2,0x9bf2c8014123450acd11,0xa193f38269d982ad14c0,0x54fe16006c305a112268,0x2d00921a80b8cfd9f1dd])
    | 14 => (joinWords [0x158073f8754,0x6689275c06403bad7589,0xa56a38e366eac28baa5a,0xe7053538e7529a5d4124,0xa2e9c9a3a674a515d23,0xa357ce88a6ba128a5f1d,0x510f6e7dcf2f12ec69,0x1352c373a1ed0e824044,0x7c9e93c7387f8bd0a62,0x5ea28028244b81580f93,0x8258e6dcd134732e6050,0x93872ee5987b952700d9,0xca12d7263a09780406c0,0x5091392518e453d92f28,0x8e41c789271c2a5c6819,0xd4e31c592e260e2802b,0x890620d80a11c08e4a9c,0x406270e474230bc25ae1,0x8d511d70a63cdf93f248,0xe11bcb83704e04980190,0xd4e009f92d34eb51bfb7,0xe19adf496b7c6f61a9bd,0x26a0de0509f924052de5,0xbc37723811c263762d8d,0xd402a7a0529700f9240a,0x26009a16e6e8475b982e])
    | 15 => (joinWords [0x4918319a754,0xc23c332a41c8494b12af,0x9e09301786a9e01aa36,0x863c90a5918265484907,0x296359d898c21241cc69,0xfc760334c18923f86112,0x59072126544a8d649c41,0xc8498c3aa7f18d1fc3aa,0x6106689230601d298293,0x7609c8e9aa36aefc0c80,0x3aa0900280277c298d6,0xbbd0081bc60bbc28a510,0x170150a2188921366480,0x80200700068c541a438,0x2bb48e04c0f6eec9f93e,0x2449003804774299dc9,0x9e0360e4143b8178049d,0xb87805605c1cbb605014,0x4548013f841c97bb514a,0xed05f9a731e6cca6bb30,0xe2988398d0d412c37bb,0x20280a42b0390500fc6b,0x14b212655d89890242fc,0xda01717e2d4a2baf3f86,0x348498c76005ca6a5328,0xaebce98343200c415807])
    | 16 => (joinWords [0x1f2892354484,0xda1c031ef90d398f2ecf,0x8cddbe2008489f08147c,0xa30d39b431e6ccd91b1,0x3aa610fe092306f0c4a9,0x4b1ac41ccabc212823c8,0x393426caf9efbde0c44a,0x83d3dd05aed4a6bdc7b6,0x4d9130a6364ef5e402b3,0x480a82b02d31e6d0a69b,0x27b401dec9ec7b06ec74,0x3d761af58a68187aa135,0xea028572f4ca8b8537e4,0x9c8e1267a4150530a57a,0x2f40048e20de06de78a4,0x1aa2fc52bce1502d8668,0x9279a4248398c392f300,0xbbcb1243406310721265,0x455bca1ac254a590920e,0x654490cd306754fe3ae1,0x5241c540a720e424c63c,0x9392298c63bd79041c84,0x98c518f1c2b0294a6f18,0xdd89d1522d9e28bc3607,0x4c0682c3d86a9e21a72a,0x26fcd91b329a6d0d39b1])
    | 17 => (joinWords [0xdd9b229a76a,0x51d9812534d94083b30,0x1c024060de9a82588f12,0x8424150390500c4149fb,0x33c1e01c84d80a0549a1,0x360530109e83407469c9,0x7a6e4d300c908c602448,0x803804775008da8a576a,0xae4ff15131e139dac018,0x4d9131d53f894dff9b,0xb01aff8f6315348069fe,0xb0d7f86cc9b12d2704d1,0x133fb7f46b5fc9b47f06,0x3cea9fc4a6fdcddbf623,0xafb8a8b8531e09091022,0x4b807cf481406c1bc55b,0xf506c050379137e8f4df,0x99a726c2546b0b541631,0x803bf2124c1cc181a7e2,0x295f80a135afbcda1c03,0x1e475f715134e63c173e,0xd348fb0dd85605294df5,0x9bb0326b45b3ea7d2254,0xa590732af08ea9841246,0xde18077d041d7398c03,0xf9ccaab420e00df3183])
    | 18 => (joinWords [0xff1d33460ba,0x131a484a6ec5318c3f90,0x90d8423349088e08a117,0xe29489c21052158bb420,0x3763a20f99583c424581,0xb029a4c0911f217eaf0d,0x994d3647660e8bf8387b,0xcf714d83668cf5930244,0x284e00bf23c014908318,0x34158f88a605c7f0d902,0x90ac5d8eb9bb8324c052,0x8bf8305113a9342484d8,0x2e22667ca80170480730,0x5c150000030599780225,0xc1bc1d4150626e814989,0x8284260998c212630e4c,0x1282269cc79b4366534d,0x91302450405fc0f3924c,0x508bf245038e494d366,0x6c8e49d97bc7f0c21d51,0x9a60d258d62962548499,0x5762c900c0154d46b5e2,0x9b417f0081c05409840c,0x3c0360df0349305457ce,0xf0a294424d0300a92e24,0xd0300a91c3f8754afc0b])
    | 19 => (joinWords [0xa69a389c474,0xa89bf244570e49fc3aa5,0x7e269bb0680a814c4c09,0xc4982a124622626259c1,0x8946eca69b3364726248,0xa60742a2244470151180,0x4450631102b1fc3aa57,0xe219bb7ec0901e0224b8,0x1588e9222a2e14df91e0,0x9c054934422488f4530a,0x576f104528bf15c861e7,0x780363190b0b38802f0,0x50c3f87c0c41492a87b0,0xf05f8a51750ede71fc3a,0xa3061d1218722fc508a5,0x1750e09a13657c765081,0xda86e3584a8c186c3189,0x80a517f0d61a4330010c,0x818c1a0ac4c0a28a5862,0x2fdd100480c1bd5504b3,0x6653586a04860630849d,0xa85f0b88498c85aa3216,0x2c01b0ac171760ac6ee,0x150292490a4529368506,0xc8d994d3b4766138a912,0x8aa4848b65506d45e184])
    | 20 => (joinWords [0x23b92624a4b0,0x9c11c08e0b89b4762dc4,0x702382e2551d63a0e823,0xa4b41c02e246610fe13e,0x8e692c150393b51c9462,0xc44aa35c715186ccd,0x94703931bcd9c6e15087,0xcfe1d58da94cc614b1ac,0x31a363b10c51ac1492a5,0x181f0d99b23b31a8d89b,0x1606cc148562ec6e0dd,0x8008d2635159d511e2a6,0x341ad8ce6361d1fc0720,0xa8ecc668ca4c2320a54d,0xced41a1ad34718e31026,0x8c268e300b6068000d1c,0x5f8bc298d91908ba6c8a,0x69da46cf681885637675,0xcbb45c3a66ccacc4e026,0xd80d86f8b6534d91c98,0xb4f681300d3a67f85412,0x609c054924598b00d02a,0x19e8ae4d09b2be8ad154,0xe484e0971522992a5601,0x3893054249148a69b361,0xa2ea28834365142279fe])
    | 21 => (joinWords [0x24994d0d49a8,0x259215962d44a49220f2,0x448491c08e1309b4904e,0x24b49b1342704b15f48f,0x281881421241c5d4,0x8e91a4bd373b52432306,0x91c08e1309548b53e06,0x40bc8a2720d24499e036,0x1e01c828770a70520d53,0x665354e8d612a52c8490,0x749d2209700209674e43,0x8a47f8a72430130340b9,0x2215120606c1b01490a3,0x3c520a117e43e4213990,0x64e4f61c115720902481,0x500e42681b33cee15c8,0x9d3067f09312d09c4e09,0x891d070472400e83131f,0x4a894d366c345229c53a,0x1a89712628c0b8920513,0x50974a1a7c0021a81203,0x82391fc9712114c4be3f,0x315260cea81800f1f4,0x111240a24a83d8628f91,0xec2747a24c4942e05125,0xa4e09b3fb2691e63c04e])
    | 22 => (joinWords [0xa595f4a7300,0x9b13425aaf89c4bf4b42,0x906aabe7ac4d25f01809,0x608a5ccbd0f44d09b2be,0x9792edfd86a2552e825c,0xb90f4254a5a5396657e5,0xc1fe29b2de5b12f4dced,0x49b4b557c4702393666c,0x4d25a0d629657e59a539,0x64098144b19601a93504,0xb254ad83d0b095e53586,0x1b301b2b8144ad072474,0xa89bf25b2b1fd8199560,0x6e5507814d2a4524a81a,0xb29c9303408ef488e92d,0x2a2e14dfb7d048490112,0x5c03f298490cd15639de,0x681b0f02d6528b38804c,0x97c3117eed435121554,0x12e520b59464c05312f9,0x44036508149400d89349,0xf08e49c260120272780c,0x90993a2ae4e1072122ae,0x4dc9a12460c66a692892,0x64cf01b93094e4b99e0f,0x5da4b25392a6c24a1b3])
    | 23 => (joinWords [0xafce69ca4d8,0x9a47a0a2171880d612a3,0x67224e0d44857f04b2f,0xc334c1c339c692e7106a,0xe0120303429b385024,0xe0366535022f45e66cca,0x6a049be2ba6f18319a51,0x26ea4b306334a22684d3,0x370921210a22cc3dae39,0xb60600b48a02e0666d0a,0x99b23595a09503640e6c,0xb39ae1a890a6a55412c,0xf88029ac9a95504b0366,0x7a6a9769a809a6999e7a,0x806c4a8d64a734927028,0x722ae688ae98813a681,0x262f44e04a94b4a733e6,0x71ec3482ae668ba99849,0x82712d8ee4e1448951ac,0x94e65cca12a3585acc94,0x9c0103781428b3213481,0x998e2566314b0720a102,0x2f25e60e41420498a2ba,0x620c714d30c1a4c25393,0x46a9ec3822ac73a5f03,0x61e129c962ed1006b095])
    | 24 => (joinWords [0xfe11d354118,0x9312f02a4b80293f4b81,0x59bca9c148354d994d61,0xa534d99b231e69dd9824,0xa1189306a02a4b8920,0x510b93e4d41dd65e0603,0x51aa27ee14c7ad405c4f,0xc5e1aa9f000c548223aa,0x1449207b18cc6059b168,0xc12c37cf74d44e096bf,0xb18cc6059cf68c8ed452,0xcf54dc7b0e09a416c2a1,0x2f89219a3885b0a879a2,0xa05b1ef19a249e68a816,0xc68ce09ec4be4988e012,0x5e4b80c3660506d40c2,0x6a0284b8744f429a2f00,0xd0a41423584a98419a24,0xa7980729a94ca2cf214c,0x6ce788ba9e03584a95f9,0xde938a69b31753b8574d,0xe12a35a7315f9da4a892,0x510c4ac03dcec09d3ac,0x9317a0a2358a595f9d53,0xa4e09a417533455ce824,0xc1389247a0a339c6b095])
    | 25 => (joinWords [0xc9097d2a32,0x4e107212a324dd121243,0x354651124540c528a117,0xe4e096d10052159f5a53,0xa1e1459606f2482d43f1,0xaa7806d0508bf361438d,0x9bf829a0141485627f43,0x5bc894a1841e1d109354,0xf00da1c017e01414856a,0x17429bc8a631342466d0,0x812448853107a0e72683,0x10920e7264750519a248,0xe4d0424540cd51a731e4,0xfe812d400ae2418c1a02,0x806403d0105c0d280029,0xac0c41c82807e69cc79,0xb4366535d99fc3aa6348,0x490763468c540b634870,0x4f61d39fe63d451a717f,0x3f85292d3f8754c20cd1,0x24eb80c8079fa0b8d53c,0x434ee14df92f9f89b852,0x8bf00e6fdbc9229f60bc,0x1d4fa25f289370a517e6,0x780d8780720a02682807,0x20a82b02907eae44e951])
    | 26 => (joinWords [0x1bcd33a64090,0x9125c03e7a6989aa1604,0x75f70242449700fd3051,0x84e09622666c4d23b989,0x1794bd5c9b565c026971,0xd5a5a6101a0288bc7669,0x6039050765793560720a,0xeca013b5310c48a6716,0xd2959a7a546d0ff3f33,0x4ee14c79aa27e69dc298,0xf2b07fa949a7a5063cf6,0x1c1518ce52fd2705e048,0x2704766c472932262686,0xd0c7d2557d4901a0547a,0x411e91d2223a2f0d53c4,0xa4fe90856a40de68f8,0x240120153d1aa27f478c,0x7d1d5a851c8e51c0a847,0x1e904e24e1505851b29a,0xd8cd980da340a0dd0390,0x334642b41706229a8c18,0xf4da6d01a02e9f42f0c4,0xb2e3f87546689249a252,0x8b8923783347451614b0,0xc45f8140de12e8a8140d,0xe12e8a51314c054c7960])
    | 27 => (joinWords [0x2a90628e8050,0x25d514d5540148560620,0xe41402aa9e1882b54e3f,0x87556a54d75c49028b36,0x268899128a636711ce4c,0xf03f8754afcef634534d,0x99c9a9876a6f1d53f902,0xcafd4b23a489c29bf23c,0x7f0c22d4a95526a40050,0x1a0901e1fc3aa57e05d4,0x723a489c29bfa8c72403,0x809a8a2a6a21fc7ca754,0x378360a350ea103429b1,0x88ecce0366534ecaf46a,0xc6cca69d981476a6f1a4,0x382765aaaed00a0c42b5,0x41166d3c1b06f2495029,0xf8030054f80381982c2a,0x69e9fca787543526a097,0x4ec6335d0281bc25d130,0x4d4e814a5c0ac158149b,0x82ed4e40293f0529702b,0x2c404d4e014d370ac754,0xfe379a6ceb80c839a6aa,0x329a1d53f894e6931a05,0xe5464723b5310ea984])
    | 28 => (joinWords [0xda8e84dc2fc,0x6381217e354e981a1486,0xcc1300305207cff2b934,0xe6fcfe1d531a4248398c,0x3120d0a69b42715a65e3,0xfb268af823d6823954c9,0xa047ace472a986229a6c,0xdfdbd62712f8ff1bf4dd,0x58eb33fb23a4b5c29bf6,0xfa0909225c03f29ab291,0xc03413a4f91c08c06827,0x5640681167d11d25ae14,0xdfd637f62845fd627f75,0x5c0d04c93e13ab089219,0xa9a5c756019a24a19d5f,0xabc4b6ae8a12703052d1,0x72129a55a145ab42a44,0x926a60b571349246580d,0x8288b5ab61a93504b659,0x2905a90920f0ce0f145a,0xb50cd349441822d6acd5,0x825a285fdd5717f55825,0xa6a029556a8124254188,0x2885c0f555097ca24dd0,0xc45f83425c4e6a991c08,0xe0b8c01342dc4702382e])
    | 29 => (joinWords [0x9500906c1bc,0xdbcf09c1501c04c6b40,0x64c61093ab5bc4e90931,0x8756b61b517e2953756e,0x3fc534d91a77bc298c61,0x73f95b4549073187f2b,0x60020281bd3556b24e47,0x9304c0a82905f8cf14a,0xf38c794d34e6c9ed00d0,0x580a00a86a00e0100a26,0xa02a4bcc493017e9b81c,0x501a0900f8290706a8,0x5811d37e69c5302e31e6,0xc88181b0f00d80a06f19,0xe2906a8a117e2943512a,0x4d4ac02587a312534d39,0xb2ad40e08e01a09c1502,0x63c535a284c782e02a4e,0x9a12d26c010a286f288,0x513486a2429a86304b1,0x6a3a0da8a576a0280003,0x60ac0b80a8510c449095,0xa635a7f09814514a510,0x5fc3325e485370c676a3,0x40c0020de12c8e92d2a,0x24b0dfbfb00406135014])
    | 30 => (joinWords [0x9c1308e054,0xae81388e04c7a4150270,0x2e02a470b311c09c0e02,0x605709c0e08e49f09813,0x88e1260984943103c254,0xa42b02c01a0e4fe1093,0xaa631d80050c40a49505,0x6ae64d1f713634e63cea,0x9073f8632b91aa26869c,0x9b18fae2298d91b331f5,0xc015839054158169d336,0x66c8c7bde00e00c3d01e])
    | _ => 0
  (limb >>> ((i % 186) * 11)) % 2048

def liftedList (i : Nat) : List Nat :=
  let lo := liftedStart i
  (List.range (liftedStart (i+1) - lo)).map (fun j => liftedWord (liftedId (lo+j)))

def sourceFrame (i : Nat) : Nat :=
  let limb : Nat := match i / 5 with
    | 0 => (joinWords [0xf,0xff9f99ff000439bbf000,0x40600000020204040000,0x0,0x0,0xfff9f99fff,0xff9c4400000439bbf000,0x20060040000000000000,0x0,0x0,0xfff9f99ff000439bbf0,0x202040000200600400,0x0,0x0,0xfff9c440,0x4060000002020040,0x200600400000000000,0x0,0x0,0xfff9c4400000439bf,0xb0004060000002006004])
    | 1 => (joinWords [0xf,0xff3e4000000828000000,0x813ffd00040480040000,0x0,0x0,0xfff3e4000f,0xff3d37ff000813ffd000,0x40480040000000000000,0x0,0x0,0xfff9c44000004060000,0x202040000200600400,0x0,0x0,0xfff9c440,0x439bbf0004060000,0x200600400000000000,0x0,0x0,0xfff9f99fffff9c440,0x4060000002020404])
    | 2 => (joinWords [0xf,0xff028000000be4000000,0xbd2fff00040802040000,0x0,0x0,0xfff028000f,0xff013fdf000bd2fff000,0x40802040000000000000,0x0,0x0,0xfff013fdf000be40000,0xbd2fff000405000400,0x0,0x0,0xfffb4100,0xfff028000000bd2fff0,0xa4000400000000000,0x0,0x0,0xfff3e4000fff3d37f,0xf0008280000004080204])
    | 3 => (joinWords [0xf,0xff5e0400000830000000,0x21000400020048040000,0x0,0x0,0xfff5e04000,0x83000000080fbfb000,0x20048040000000000000,0x0,0x0,0xfff5e0400fff5cfb7f0,0x80fbfb000200480400,0x0,0xfff828,0xfff341000000812ff,0xd0004058000003d27ff0,0xa4000600000000000,0x0,0xfffa41010fff028,0xad2fcf00041afe,0xf0001a40000001000306])
    | 4 => (joinWords [0xf,0xffdffefffffd40100fff,0xb0400000dcfaff40000,0x0,0x0,0xfffde0500f,0xffd40100fff0b0400000,0xdcfaff40000000000000,0x0,0x0,0xfffd401000,0xf4fbff000dcfaff300,0x0,0x0,0xfff5e040,0x8300000002100400,0x200480400000000000,0x0,0x0,0xfff5e0400fff5cfb7,0xf0008300000002100404])
    | 5 => (joinWords [0xf,0xffde0500fffd40100fff,0x30000000dcfaff40000,0x0,0x0,0xfffde0500fffd40100f,0xff030000000dcfaff000,0xa040050000000000000,0x0,0x0,0xfff0b04000,0xdcfaff0002bfeff300,0x0,0x0,0xfffde050,0xfffdcfbfffff0300000,0xdcfaff400000000000,0x0,0x0,0xfffdf0500fffd4010,0xfff0b0400000dcfaff4])
    | 6 => (joinWords [0xfff21fbfff,0xff00fbbf000dcfaff000,0x21004000020050050000,0x0,0x0,0xfff20ffbffff00fbbf0,0xdcfaff000210040000,0x20050050000000000000,0x0,0x0,0xfff21fbfffff00fbbf0,0xfdfaff000200500400,0x0,0x0,0xfffde050,0xfff030000000dcfaff0,0xa0400400000000000,0x0,0x0,0xfffd40100fff0b040,0xfff030000000dcfaff4])
    | 7 => (joinWords [0xf,0xffdffafffff00fbbf000,0xdcfaff00021004040000,0x0,0x0,0xff04400,0xdcfaff000210040000,0x20050040000000000000,0x0,0x0,0xfff20ffbf000dcfaff0,0x210040000200500400,0x0,0x0,0xfffdeffb,0xffff00fbbf000dcfaff0,0x200500400000000000,0x0,0x0,0xfff21fbfffff00fbb,0xf000dcfaff0002005004])
    | 8 => (joinWords [0xfffc40110fff0300000,0xccfaaf00021faef000,0x1a040000010005060000,0x0,0x0,0xfff0300000,0xde0400000210040000,0x20050040000000000000,0x0,0x0,0xfff030000000de04000,0xdcfaff000210040400,0x0,0x0,0xfff03000,0xfff00fbbf000dcfaff0,0x210040400000000000,0x0,0x0,0xfff00fbbf000de040,0xdcfaff0002005004])
    | 9 => (joinWords [0xfff830000000a0ffab0,0x210044000200580000,0x1a040000010005860000,0x0,0x0,0xfffa3004400090fafb0,0x210044000200580000,0x1a040050000000000000,0x0,0xfff830000000b1faf,0xf00090fafb0002100440,0x2005800001a0400600,0x0,0xfff830,0xfff5e0500fff54010,0x80fafb0005cfa7f0,0x200580600000000000,0x0,0x0,0xfffdf0500fffd4fbf,0xb0005cfa7f0002005804])
    | 10 => (joinWords [0xfff1e440,0xfff1c117f0008380000,0x408220000406800000,0x21204000020068070000,0x0,0xfff1e440,0xfff1c117f0004082200,0x406800000212040000,0x20068060000000000000,0x0,0x8380000008019f,0x90004082020004068000,0x212004000200680600,0x0,0xfff1e4400000838,0x8019f900040820,0x20004068000002120040,0x200680700000000000,0x0,0xfff830,0xa0ffab00021004,0x40001a04000001000585])
    | 11 => (joinWords [0xfff03800,0xde74000009c08ff0,0x408220000407000000,0x21204000020070070000,0x0,0xfff038000000be470,0x9c08ff0004082200,0x407000000212040000,0x20070070000000000000,0xfff9fc,0x4000009e44000009c08f,0xf0004082200004070000,0x212040000200700700,0x0,0xfff23a0400009e4,0x4000009c08ff00040822,0x4070000002120400,0x200700700000000000,0x0,0xfff218,0xbfffff038000000dc8af,0xf0002120400002007005])
    | 12 => (joinWords [0xfff03800,0xde74000009e44000,0x9c08ff000408220000,0x21204000020070070000,0x0,0xfff0380000009e440,0x9c08ff0006170400,0x408220000212040000,0x20070070000000000000,0xfff038,0x9e44000009c08f,0xf0006087200004070000,0x212040000200700700,0x0,0xfff0380000009e4,0x4000009c08ff00061704,0x4082200004070000,0x200700700000000000,0xfff0,0x38000000bd28ff0009e4,0x4000009c08ff00040822,0x4070000002007007])
    | 13 => (joinWords [0xfff038000000be47000,0x9c08ff000408220000,0x40700000021204060000,0x0,0xfff038000000be470,0x9e44000009c08ff0,0x408220000407000000,0x21204070000000000000,0xfff038,0x9e44000009c08f,0xf0006087200004082200,0x407000000212040700,0x0,0xfff038,0x9e44000009c08f,0xf0006170400004082200,0x200700600000000000,0x0,0xfff038000000de7,0x4000009c08ff00040822,0x2120400002007006])
    | 14 => (joinWords [0xfff23a040fff038000f,0xff00199f000408220000,0x40700000020070060000,0x0,0xfff03800,0xfff00199f0006170400,0x408220000407000000,0x20070060000000000000,0x0,0xfff23a040fff00199,0xf0004082200004070000,0x212040000200700600,0x0,0xfff438,0x220fff00199f00040822,0x4070000002120400,0x200700600000000000,0x0,0xfff0380000009e4,0x4000009c08ff00060872,0x4070000002120406])
    | 15 => (joinWords [0xfff038000000bd28ff0,0x9e4400000408220000,0x40700000020070060000,0x0,0xfff038000000bd28f,0xf0009e44000004082200,0x407000000212040000,0x20070070000000000000,0x0,0xfff40799ffff03800,0x4082200004070000,0x212040000200700600,0x0,0xfff438,0x220fff038000fff00199,0xf0004070000002120400,0x200700600000000000,0x0,0xfff038000fff001,0x99f00060872000040700,0x2120400002007006])
    | 16 => (joinWords [0x9e44000009c08ff0,0x408220000407000000,0x21204000020070060000,0x0,0xfff03800,0xfff00199f0006087200,0x408220000407000000,0x21204060000000000000,0x0,0xfff201f9ffff03800,0xfff00199f0004082200,0x407000000212040600,0x0,0xfff038,0xfff00199f00061704,0x4082200002120400,0x200700600000000000,0x0,0xfff40799ffff038,0xfff00199f00040822,0x2120400002007006])
    | 17 => (joinWords [0xfff838000fff04111,0x9008f90008008890,0x6178440006087a2000,0x1a44000000c000780000,0xfff838,0xfff04111000080088,0x90004082220004078000,0x3d207f0003a4780000,0xc000780000000000000,0xfff841999fff838,0xfff04111000061784,0x40006087a20001a44000,0x1000780000c0007800,0xfff8,0x38000fff447910000800,0x8890006178440006087a,0x20001a44000001000780,0xc0007800000000000,0xfff0,0x38000fff00199f0009e4,0x40000040822000040700,0x2120400002007007])
    | 18 => (joinWords [0xfffc3822,0x2fff041110000c078890,0x212044000200780000,0x1000780000c000770000,0xfff838000fff041,0x1100009008f900061784,0x40004082220002007800,0x1a4400000100078000,0xc00079000000000fff8,0x38000fff447910000800,0x8890004c822700021204,0x40002007800001a44000,0x1000780000c0007900,0xfff838000fff0,0x41110000800889000617,0x8440006087a200020078,0x1a44000001000780,0xc00079000000000ff,0xf838000fff0411100008,0x889000617844000408,0x2220003a478000020078,0x1000780000c00079])
    | 19 => (joinWords [0xfff838,0xfff041110000a00f8,0x90004082220004078000,0x3a4780000212044000,0x1000780000c000790000,0xfff838000fff447,0x9100008008890006087a,0x20004078000002120440,0x1a4400000100078000,0xc00079000000000fff8,0x38000fff241790000800,0x8890006087a200040780,0x2120440001a44000,0x1000780000c0007900,0xfffa3a044fff0,0x41110000800889000608,0x7a200040780000021204,0x40001a44000001000780,0xc00079000000000ff,0xf838000fff0411100008,0x889000408222000407,0x8000003a47800002d204,0x70001000780000c00079])
    | 20 => (joinWords [0xfff838,0xfff447910fff04111,0x8008890004082220,0x3a4780000212044000,0x1000780000c000790000,0xfff838,0x889fff04111000040822,0x20004078000002127c40,0x1a4400000100078000,0xc00078000000000fff8,0x41999fff838000fff041,0x1100006087a200040780,0x2120440001a44000,0x1000780000c0007900,0xfff838000fff0,0x41110000c07889000608,0x7a200040780000021204,0x40001a44000001000780,0xc00079000000000ff,0xf838000fff041110000a,0xf890006087a2000407,0x8000002120440001a440,0x1000780000c00079])
    | 21 => (joinWords [0xfff838,0xfff04111000080088,0x90004082220004078000,0x3d207f000200780000,0x1a44000000c000790000,0xfff838000fff041,0x11000080088900061784,0x40004082220002007800,0x1c007f0001a4400000,0xc00079000000000fff8,0x38000fff041110000800,0x8890005a7c0000040822,0x20002120440002007800,0x1c007f0000c0007900,0xfff8,0x38000fff041110000c07,0x8890004082220003a478,0x2120440001000780,0xc00078000000000ff,0xf838000fff0411100008,0x889000617844000608,0x7a20002120440001a440,0x1000780000c00079])
    | 22 => (joinWords [0xfff838000fff04111,0x9008f90006178440,0x408222000200780000,0x1a44000000c000780000,0xfff838,0xfff04111000080088,0x900040fa220002120440,0x2007800001a4478000,0xc00078000000000fff8,0x38000fff041110000900,0x8f900040822200040780,0x31207c0002007800,0x1a44000000c0007900,0xfff8,0x79110000800889000408,0x22200040780000021204,0x40002007800001a44780,0xc00078000000000ff,0xf838000fff0411100008,0x88900050827a000407,0x8000002d204700020078,0x1a44000000c00079])
    | 23 => (joinWords [0xfff838,0xfff04111000080088,0x90006087a20004078000,0x31207c000212044000,0x1a44000000c000790000,0xfff838,0xfff04111000080088,0x90004082220004078000,0x3a478000031207c000,0xc00078000000000fff8,0x38000fff041110000800,0x88900040822200040780,0x3a478000031207c0,0x1a44000000c0007900,0xfff838000fff2,0x41790fff041110000800,0x88900050827a00040780,0x2120440001a44000,0xc00079000000000ff,0xf838000fff0411100009,0x8f9000800889000608,0x7a200040780000021204,0x40001a44000000c00079])
    | 24 => (joinWords [0xfff838889fff041,0x11000080088900040822,0x20004078000002120440,0x2007800001a4400000,0x1000780000c0007afff0,0x411100008008890007c7,0xfff00040822200040780,0x2120440002007800,0x1a4400000100078000,0xc0007a000000000fff8,0x38000fff041110000800,0x8890006087a200040780,0x2d20470002120440,0x1a4400000100078900,0xfff8,0x38000fff041110000800,0x88900040822200040780,0x3a47800002d20470,0x100078800000000000,0xfff838000fff0,0xc1117000800889000617,0x84400040822200020078,0x1a44000001000788])
    | 25 => (joinWords [0xfff9bc400fff838,0xfff04111000080088,0x90004082220004078000,0x212044000200780000,0x1000780000c0007afff8,0x38000fff041110000800,0x8890005a7c0000040822,0x20004078000002120440,0x200780000100078000,0xc0007afffa3a044fff0,0x41110000800889000408,0x22200040780000021204,0x40002007800001a44000,0x1000780000c0007aff,0xfc38222fff0411100008,0x889000408222000407,0x80000021204400020078,0x1a44000001000780,0xc0007afff879110ff,0xf0411100008008890004,0x8222000407800000212,0x440002007800001a440,0x1000780000c0007a])
    | 26 => (joinWords [0xfffa3a044fff838,0xfff04111000080088,0x90004082220004078000,0x2007800001a4400000,0x1000780000c0007afffd,0xedfbbfff838000fff041,0x11000080088900040822,0x20004078000002007800,0x1a4400000100078000,0xc0007afff838000fff0,0x41110000800889000617,0x84400040822200040780,0x2007800001a44000,0x1000780000c0007aff,0xf838000fff0411100008,0x889000408222000407,0x80000031207c00020078,0x1a44000001000780,0xc0007afff838000ff,0xf0411100008008890004,0x82220004078000002d2,0x470002007800001a440,0x1000780000c0007a])
    | 27 => (joinWords [0xfffbf7dddfff838,0xfff04111000080088,0x90004078000002120440,0x2007800001a4400000,0x1000780000c0007afff8,0x38000fff041110000800,0x88900040fa2200040780,0x2120440002007800,0x1a4400000100078000,0xc0007a0000000000000,0xfffa3a044fff041,0x11000080088900040822,0x20004078000002007800,0x1000780000c0007800,0xfffa3a044fff8,0x38000fff041110000800,0x88900040822200040780,0x2007800001000780,0xc00079000000000ff,0xfa3a044fff0411100008,0x889000408222000407,0x8000002007800001a440,0x1000780000c00079])
    | 28 => (joinWords [0xfff838000fff447,0x91000080088900040822,0x20004078000002120440,0x2007800001a4400000,0x1000780000c0007afff8,0x38000fff241790000800,0x88900040822200040780,0x2120440002007800,0x1a4400000100078000,0xc0007afff838000fff1,0x41178000800889000408,0x22200040780000021204,0x40002007800001a44000,0x1000780000c0007a00,0xfffc38222fff0,0x41110000800889000407,0x80000021204400020078,0x1a44000001000780,0xc00079fffc38222ff,0xf838000fff0411100008,0x889000407800000212,0x440002007800001a440,0x1000780000c0007a])
    | 29 => (joinWords [0xfff838000fff041,0x110000a00f8900040822,0x20004078000002120440,0x2007800001a4400000,0x1000780000c0007a0000,0xfff879110000800,0x88900040822200040780,0x2120440002007800,0x1a4400000100078000,0xc00079fff879110fff8,0x38000000800889000408,0x22200040780000021204,0x40002007800001a44000,0x1000780000c0007aff,0xf838000000fbeeef0008,0x889000408222000407,0x80000021204400020078,0x1a44000001000780,0xc0007afff841999ff,0xf8380000008008890004,0x8222000407800000212,0x440002007800001a440,0x1000780000c0007a])
    | 30 => (joinWords [0xfff838,0x889fff04111000040822,0x20004078000002120440,0x2007800001a4400000,0x1000780000c00079fff8,0x38889fff838000fff041,0x11000040822200040780,0x2120440002007800,0x1a4400000100078000,0xc0007afff838000fff7,0xff776fff041110000408,0x22200040780000021204,0x40002007800001a44000,0x1000780000c0007aff,0xf841999fff838000fff0,0x41110000408222000407,0x80000021204400020078,0x1a44000001000780,0xc0007afff838000ff,0xf041110000c078890004,0x8222000407800000212,0x440002007800001a440,0x1000780000c0007a])
    | 31 => (joinWords [0xfff838000fff041,0x11000080088900061784,0x40004082220002120440,0x2007800001a4400000,0x1000780000c0007afff8,0x38000fff041110000800,0x88900040fa2200040822,0x20002120440002007800,0x1a4400000100078000,0xc0007afff838000fff4,0x47910fff041110000800,0x88900040822200021204,0x40002007800001a44000,0x1000780000c0007a00,0xfff838000fff0,0x41110000c07889000800,0x88900040822200021204,0x40002007800001000780,0xc00079fff838000ff,0xf041110000c078890008,0x889000408222000212,0x440002007800001a440,0x1000780000c0007a])
    | 32 => (joinWords [0xfff838000fff04111,0x8008890006178440,0x408222000200780000,0x1000780000c000780000,0xfff838000fff041,0x11000080088900061784,0x40004082220002007800,0x1a4400000100078000,0xc00079000000000fff8,0x38000fff041110000800,0x8890005a7c0000040822,0x20002120440002007800,0x1000780000c00079ff,0xfbf87fffff838000fff0,0x41110000800889000408,0x22200021204400020078,0x1a44000001000780,0xc0007afff838000ff,0xf0411100008008890005,0xa7c00000408222000212,0x440002007800001a440,0x1000780000c0007a])
    | 33 => (joinWords [0xfff838000fff041,0x110000a00f8900080088,0x90004082220004078000,0x2120440001a4400000,0x1000780000c0007a0000,0xfff838,0xfff041110000c0788,0x90004082220002120440,0x200780000100078000,0xc00078000000000fff8,0x38000fff041110000c07,0x88900040822200021204,0x40002007800001a44000,0x1000780000c0007900,0xfff838000fff4,0x47910000800889000408,0x22200021204400020078,0x1a44000001000780,0xc00079000000000ff,0xf838000fff0411100008,0x88900040fa22000212,0x440002007800001a440,0x1000780000c00079])
    | 34 => (joinWords [0xfff838,0xfff041110000a00f8,0x90004082220004078000,0x2120440001a4400000,0x1000780000c000790000,0xfff838000fff241,0x79000080088900040822,0x20004078000002120440,0x1a4400000100078000,0xc00079fff838000fff0,0x41110000800889000408,0x2220004078000002127c,0x40002120440001a44000,0x1000780000c0007aff,0xf838000fff0411100008,0x8890006087a2000408,0x22200040780000021204,0x40001a44000001000780,0xc0007afff838000ff,0xf241790fff0411100008,0x889000408222000407,0x8000002120440001a440,0x1000780000c0007a])
    | 35 => (joinWords [0xfff838,0xfff14117800080088,0x90004082220004078000,0x212044000200780000,0x1a44000000c000790000,0xfff838000fff041,0x11000080088900040822,0x200040780000031207c0,0x2007800001a4400000,0xc00079fff838000fff0,0x41110000800889000408,0x22200040780000031207,0xc0002120440002007800,0x1a44000000c0007aff,0xf838000fff141178fff0,0x41110000800889000408,0x22200040780000021204,0x40002007800001a44000,0xc0007afff838000ff,0xf0411100009008f90008,0x889000408222000407,0x80000021204400020078,0x1a44000000c0007a])
    | 36 => (joinWords [0xfff041110000800,0x88900040822200040780,0x2120440002007800,0x1a4400000100078000,0xc00079000000000fff8,0x38000fff041110000800,0x88900040822200040780,0x2d20470002007800,0x1a44000001000789ff,0xf838000fff0411100008,0x889000408222000407,0x8000002d204700021204,0x40002007800001a44000,0x100078afff838000ff,0xf0c1117fff0411100008,0x889000408222000407,0x80000021204400020078,0x1a4400000100078a])
    | _ => 0
  (limb >>> ((i % 5) * 364)) % (Nat.shiftLeft 1 364)

def frameWords : Nat → Nat → List Nat
  | 0, _ => []
  | n+1, v => decodeGridWord (v % 68719476736) :: frameWords n (v >>> 36)

def ledger : CircuitLedger where
  factCount := 209
  stock := supportList
  cap := supportBudget
  nodeCount := 135
  state := fun i => (vertexList i).map decodeGridWord
  budget := gateBudget
  lookup := proposed
  sample := fun i => ⟨positiveSamples i, negativeSamples i⟩
  support := supportIndex
  panelCount := 1213
  mask := fun i => decodeGridWord (panelMask i)
  observedStock := fun i => (liftedList i).map decodeGridWord
  sourceBank := fun i => let f := sourceFrame i; frameWords (f % 16) (f >>> 4)
  isoCount := 184
  isoVertex := isoImage
  forward := fun i => ⟨isoForwardPositive i, isoForwardNegative i⟩
  backward := fun i => ⟨isoBackwardPositive i, isoBackwardNegative i⟩
  matched := fun i => (matchingList i).map (fun v => (v % 68719476736, v >>> 36))

def chk (b : CircuitLedger) : ℕ → ℕ → ℕ → List ℕ → Bool
  | 0, _, k, ws => !viable k ws || b.covers k ws
  | d + 1, path, k, ws =>
    !viable k ws ||
      (bif Nat.beq (planAt path).1 0 then b.covers k ws else
        decide ((planAt path).2.1 < P ∧ P ≤ (planAt path).2.2 ∧ (planAt path).2.2 < 2 * P) &&
        decide (survivors (cut (planAt path)) ws).Nodup &&
        (survivors (cut (planAt path)) ws).sublists.all (fun l =>
          chk b d (path * 1024 + enc ((survivors (cut (planAt path)) ws).map (fun x => l.contains x)))
            (k - lost (cut (planAt path)) ws.toFinset) l))

theorem chk_sound (b : CircuitLedger) (facts : b.Facts) (iso : b.Isomorphisms) (panels : b.Panels) (closed : ∀ k, b.Closed k) : ∀ (d path k : ℕ) (ws : List ℕ), ws.Nodup → chk b d path k ws = true →
    live bopP uopP M60 k ws.toFinset → False := by
  intro d
  induction d with
  | zero =>
    intro path k ws nd h bad
    have cv : b.covers k ws = true := by simpa [chk, live_viable nd bad] using h
    exact b.covers_false facts iso panels (closed k) nd cv bad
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
      have cv : b.covers k ws = true := by simpa using h
      exact b.covers_false facts iso panels (closed k) nd cv bad

def checkRoot (b : CircuitLedger) (l : List ℕ) : Bool := chk b 6 (enc (INP2P.map (fun x => l.contains x))) 11 l

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem supportBlock0 : (((List.range ledger.factCount).drop 0).take 12).all ledger.factGood = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem supportBlock1 : (((List.range ledger.factCount).drop 12).take 4).all ledger.factGood = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem supportBlock2 : (((List.range ledger.factCount).drop 16).take 12).all ledger.factGood = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem supportBlock3 : (((List.range ledger.factCount).drop 28).take 8).all ledger.factGood = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem supportBlock4 : (((List.range ledger.factCount).drop 36).take 2).all ledger.factGood = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem supportBlock5 : (((List.range ledger.factCount).drop 38).take 4).all ledger.factGood = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem supportBlock6 : (((List.range ledger.factCount).drop 42).take 6).all ledger.factGood = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem supportBlock7 : (((List.range ledger.factCount).drop 48).take 4).all ledger.factGood = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem supportBlock8 : (((List.range ledger.factCount).drop 52).take 10).all ledger.factGood = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem supportBlock9 : (((List.range ledger.factCount).drop 62).take 10).all ledger.factGood = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem supportBlock10 : (((List.range ledger.factCount).drop 72).take 13).all ledger.factGood = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem supportBlock11 : (((List.range ledger.factCount).drop 85).take 4).all ledger.factGood = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem supportBlock12 : (((List.range ledger.factCount).drop 89).take 5).all ledger.factGood = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem supportBlock13 : (((List.range ledger.factCount).drop 94).take 1).all ledger.factGood = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem supportBlock14 : (((List.range ledger.factCount).drop 95).take 1).all ledger.factGood = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem supportBlock15 : (((List.range ledger.factCount).drop 96).take 4).all ledger.factGood = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem supportBlock16 : (((List.range ledger.factCount).drop 100).take 2).all ledger.factGood = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem supportBlock17 : (((List.range ledger.factCount).drop 102).take 3).all ledger.factGood = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem supportBlock18 : (((List.range ledger.factCount).drop 105).take 8).all ledger.factGood = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem supportBlock19 : (((List.range ledger.factCount).drop 113).take 4).all ledger.factGood = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem supportBlock20 : (((List.range ledger.factCount).drop 117).take 6).all ledger.factGood = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem supportBlock21 : (((List.range ledger.factCount).drop 123).take 4).all ledger.factGood = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem supportBlock22 : (((List.range ledger.factCount).drop 127).take 4).all ledger.factGood = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem supportBlock23 : (((List.range ledger.factCount).drop 131).take 4).all ledger.factGood = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem supportBlock24 : (((List.range ledger.factCount).drop 135).take 5).all ledger.factGood = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem supportBlock25 : (((List.range ledger.factCount).drop 140).take 7).all ledger.factGood = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem supportBlock26 : (((List.range ledger.factCount).drop 147).take 8).all ledger.factGood = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem supportBlock27 : (((List.range ledger.factCount).drop 155).take 5).all ledger.factGood = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem supportBlock28 : (((List.range ledger.factCount).drop 160).take 2).all ledger.factGood = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem supportBlock29 : (((List.range ledger.factCount).drop 162).take 2).all ledger.factGood = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem supportBlock30 : (((List.range ledger.factCount).drop 164).take 3).all ledger.factGood = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem supportBlock31 : (((List.range ledger.factCount).drop 167).take 3).all ledger.factGood = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem supportBlock32 : (((List.range ledger.factCount).drop 170).take 1).all ledger.factGood = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem supportBlock33 : (((List.range ledger.factCount).drop 171).take 2).all ledger.factGood = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem supportBlock34 : (((List.range ledger.factCount).drop 173).take 3).all ledger.factGood = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem supportBlock35 : (((List.range ledger.factCount).drop 176).take 3).all ledger.factGood = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem supportBlock36 : (((List.range ledger.factCount).drop 179).take 4).all ledger.factGood = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem supportBlock37 : (((List.range ledger.factCount).drop 183).take 1).all ledger.factGood = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem supportBlock38 : (((List.range ledger.factCount).drop 184).take 5).all ledger.factGood = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem supportBlock39 : (((List.range ledger.factCount).drop 189).take 5).all ledger.factGood = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem supportBlock40 : (((List.range ledger.factCount).drop 194).take 2).all ledger.factGood = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem supportBlock41 : (((List.range ledger.factCount).drop 196).take 5).all ledger.factGood = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem supportBlock42 : (((List.range ledger.factCount).drop 201).take 3).all ledger.factGood = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem supportBlock43 : (((List.range ledger.factCount).drop 204).take 3).all ledger.factGood = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem supportBlock44 : ((List.range ledger.factCount).drop 207).all ledger.factGood = true := by decide +kernel

theorem supportChecked : (List.range ledger.factCount).all ledger.factGood = true := by
  apply all_first (List.range ledger.factCount) ledger.factGood 12 (by simpa using supportBlock0)
  apply all_next (List.range ledger.factCount) ledger.factGood 12 4 supportBlock1
  apply all_next (List.range ledger.factCount) ledger.factGood 16 12 supportBlock2
  apply all_next (List.range ledger.factCount) ledger.factGood 28 8 supportBlock3
  apply all_next (List.range ledger.factCount) ledger.factGood 36 2 supportBlock4
  apply all_next (List.range ledger.factCount) ledger.factGood 38 4 supportBlock5
  apply all_next (List.range ledger.factCount) ledger.factGood 42 6 supportBlock6
  apply all_next (List.range ledger.factCount) ledger.factGood 48 4 supportBlock7
  apply all_next (List.range ledger.factCount) ledger.factGood 52 10 supportBlock8
  apply all_next (List.range ledger.factCount) ledger.factGood 62 10 supportBlock9
  apply all_next (List.range ledger.factCount) ledger.factGood 72 13 supportBlock10
  apply all_next (List.range ledger.factCount) ledger.factGood 85 4 supportBlock11
  apply all_next (List.range ledger.factCount) ledger.factGood 89 5 supportBlock12
  apply all_next (List.range ledger.factCount) ledger.factGood 94 1 supportBlock13
  apply all_next (List.range ledger.factCount) ledger.factGood 95 1 supportBlock14
  apply all_next (List.range ledger.factCount) ledger.factGood 96 4 supportBlock15
  apply all_next (List.range ledger.factCount) ledger.factGood 100 2 supportBlock16
  apply all_next (List.range ledger.factCount) ledger.factGood 102 3 supportBlock17
  apply all_next (List.range ledger.factCount) ledger.factGood 105 8 supportBlock18
  apply all_next (List.range ledger.factCount) ledger.factGood 113 4 supportBlock19
  apply all_next (List.range ledger.factCount) ledger.factGood 117 6 supportBlock20
  apply all_next (List.range ledger.factCount) ledger.factGood 123 4 supportBlock21
  apply all_next (List.range ledger.factCount) ledger.factGood 127 4 supportBlock22
  apply all_next (List.range ledger.factCount) ledger.factGood 131 4 supportBlock23
  apply all_next (List.range ledger.factCount) ledger.factGood 135 5 supportBlock24
  apply all_next (List.range ledger.factCount) ledger.factGood 140 7 supportBlock25
  apply all_next (List.range ledger.factCount) ledger.factGood 147 8 supportBlock26
  apply all_next (List.range ledger.factCount) ledger.factGood 155 5 supportBlock27
  apply all_next (List.range ledger.factCount) ledger.factGood 160 2 supportBlock28
  apply all_next (List.range ledger.factCount) ledger.factGood 162 2 supportBlock29
  apply all_next (List.range ledger.factCount) ledger.factGood 164 3 supportBlock30
  apply all_next (List.range ledger.factCount) ledger.factGood 167 3 supportBlock31
  apply all_next (List.range ledger.factCount) ledger.factGood 170 1 supportBlock32
  apply all_next (List.range ledger.factCount) ledger.factGood 171 2 supportBlock33
  apply all_next (List.range ledger.factCount) ledger.factGood 173 3 supportBlock34
  apply all_next (List.range ledger.factCount) ledger.factGood 176 3 supportBlock35
  apply all_next (List.range ledger.factCount) ledger.factGood 179 4 supportBlock36
  apply all_next (List.range ledger.factCount) ledger.factGood 183 1 supportBlock37
  apply all_next (List.range ledger.factCount) ledger.factGood 184 5 supportBlock38
  apply all_next (List.range ledger.factCount) ledger.factGood 189 5 supportBlock39
  apply all_next (List.range ledger.factCount) ledger.factGood 194 2 supportBlock40
  apply all_next (List.range ledger.factCount) ledger.factGood 196 5 supportBlock41
  apply all_next (List.range ledger.factCount) ledger.factGood 201 3 supportBlock42
  apply all_next (List.range ledger.factCount) ledger.factGood 204 3 supportBlock43
  exact supportBlock44

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem nodeBlock0 : (((List.range ledger.nodeCount).drop 0).take 21).all ledger.good = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem nodeBlock1 : (((List.range ledger.nodeCount).drop 21).take 12).all ledger.good = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem nodeBlock2 : (((List.range ledger.nodeCount).drop 33).take 3).all ledger.good = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem nodeBlock3 : (((List.range ledger.nodeCount).drop 36).take 8).all ledger.good = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem nodeBlock4 : (((List.range ledger.nodeCount).drop 44).take 4).all ledger.good = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem nodeBlock5 : (((List.range ledger.nodeCount).drop 48).take 11).all ledger.good = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem nodeBlock6 : (((List.range ledger.nodeCount).drop 59).take 7).all ledger.good = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem nodeBlock7 : (((List.range ledger.nodeCount).drop 66).take 3).all ledger.good = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem nodeBlock8 : (((List.range ledger.nodeCount).drop 69).take 7).all ledger.good = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem nodeBlock9 : (((List.range ledger.nodeCount).drop 76).take 4).all ledger.good = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem nodeBlock10 : (((List.range ledger.nodeCount).drop 80).take 4).all ledger.good = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem nodeBlock11 : (((List.range ledger.nodeCount).drop 84).take 6).all ledger.good = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem nodeBlock12 : (((List.range ledger.nodeCount).drop 90).take 7).all ledger.good = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem nodeBlock13 : (((List.range ledger.nodeCount).drop 97).take 5).all ledger.good = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem nodeBlock14 : (((List.range ledger.nodeCount).drop 102).take 5).all ledger.good = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem nodeBlock15 : (((List.range ledger.nodeCount).drop 107).take 4).all ledger.good = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem nodeBlock16 : (((List.range ledger.nodeCount).drop 111).take 1).all ledger.good = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem nodeBlock17 : (((List.range ledger.nodeCount).drop 112).take 2).all ledger.good = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem nodeBlock18 : (((List.range ledger.nodeCount).drop 114).take 4).all ledger.good = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem nodeBlock19 : (((List.range ledger.nodeCount).drop 118).take 2).all ledger.good = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem nodeBlock20 : (((List.range ledger.nodeCount).drop 120).take 1).all ledger.good = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem nodeBlock21 : (((List.range ledger.nodeCount).drop 121).take 2).all ledger.good = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem nodeBlock22 : (((List.range ledger.nodeCount).drop 123).take 5).all ledger.good = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem nodeBlock23 : (((List.range ledger.nodeCount).drop 128).take 2).all ledger.good = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem nodeBlock24 : (((List.range ledger.nodeCount).drop 130).take 1).all ledger.good = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem nodeBlock25 : (((List.range ledger.nodeCount).drop 131).take 1).all ledger.good = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem nodeBlock26 : (((List.range ledger.nodeCount).drop 132).take 1).all ledger.good = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem nodeBlock27 : (((List.range ledger.nodeCount).drop 133).take 1).all ledger.good = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem nodeBlock28 : ((List.range ledger.nodeCount).drop 134).all ledger.good = true := by decide +kernel

theorem nodeChecked : (List.range ledger.nodeCount).all ledger.good = true := by
  apply all_first (List.range ledger.nodeCount) ledger.good 21 (by simpa using nodeBlock0)
  apply all_next (List.range ledger.nodeCount) ledger.good 21 12 nodeBlock1
  apply all_next (List.range ledger.nodeCount) ledger.good 33 3 nodeBlock2
  apply all_next (List.range ledger.nodeCount) ledger.good 36 8 nodeBlock3
  apply all_next (List.range ledger.nodeCount) ledger.good 44 4 nodeBlock4
  apply all_next (List.range ledger.nodeCount) ledger.good 48 11 nodeBlock5
  apply all_next (List.range ledger.nodeCount) ledger.good 59 7 nodeBlock6
  apply all_next (List.range ledger.nodeCount) ledger.good 66 3 nodeBlock7
  apply all_next (List.range ledger.nodeCount) ledger.good 69 7 nodeBlock8
  apply all_next (List.range ledger.nodeCount) ledger.good 76 4 nodeBlock9
  apply all_next (List.range ledger.nodeCount) ledger.good 80 4 nodeBlock10
  apply all_next (List.range ledger.nodeCount) ledger.good 84 6 nodeBlock11
  apply all_next (List.range ledger.nodeCount) ledger.good 90 7 nodeBlock12
  apply all_next (List.range ledger.nodeCount) ledger.good 97 5 nodeBlock13
  apply all_next (List.range ledger.nodeCount) ledger.good 102 5 nodeBlock14
  apply all_next (List.range ledger.nodeCount) ledger.good 107 4 nodeBlock15
  apply all_next (List.range ledger.nodeCount) ledger.good 111 1 nodeBlock16
  apply all_next (List.range ledger.nodeCount) ledger.good 112 2 nodeBlock17
  apply all_next (List.range ledger.nodeCount) ledger.good 114 4 nodeBlock18
  apply all_next (List.range ledger.nodeCount) ledger.good 118 2 nodeBlock19
  apply all_next (List.range ledger.nodeCount) ledger.good 120 1 nodeBlock20
  apply all_next (List.range ledger.nodeCount) ledger.good 121 2 nodeBlock21
  apply all_next (List.range ledger.nodeCount) ledger.good 123 5 nodeBlock22
  apply all_next (List.range ledger.nodeCount) ledger.good 128 2 nodeBlock23
  apply all_next (List.range ledger.nodeCount) ledger.good 130 1 nodeBlock24
  apply all_next (List.range ledger.nodeCount) ledger.good 131 1 nodeBlock25
  apply all_next (List.range ledger.nodeCount) ledger.good 132 1 nodeBlock26
  apply all_next (List.range ledger.nodeCount) ledger.good 133 1 nodeBlock27
  exact nodeBlock28

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem isoBlock0 : (((List.range ledger.isoCount).drop 0).take 20).all ledger.isoGood = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem isoBlock1 : (((List.range ledger.isoCount).drop 20).take 20).all ledger.isoGood = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem isoBlock2 : (((List.range ledger.isoCount).drop 40).take 20).all ledger.isoGood = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem isoBlock3 : (((List.range ledger.isoCount).drop 60).take 20).all ledger.isoGood = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem isoBlock4 : (((List.range ledger.isoCount).drop 80).take 20).all ledger.isoGood = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem isoBlock5 : (((List.range ledger.isoCount).drop 100).take 20).all ledger.isoGood = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem isoBlock6 : (((List.range ledger.isoCount).drop 120).take 20).all ledger.isoGood = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem isoBlock7 : (((List.range ledger.isoCount).drop 140).take 20).all ledger.isoGood = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem isoBlock8 : (((List.range ledger.isoCount).drop 160).take 20).all ledger.isoGood = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem isoBlock9 : ((List.range ledger.isoCount).drop 180).all ledger.isoGood = true := by decide +kernel

theorem isoChecked : (List.range ledger.isoCount).all ledger.isoGood = true := by
  apply all_first (List.range ledger.isoCount) ledger.isoGood 20 (by simpa using isoBlock0)
  apply all_next (List.range ledger.isoCount) ledger.isoGood 20 20 isoBlock1
  apply all_next (List.range ledger.isoCount) ledger.isoGood 40 20 isoBlock2
  apply all_next (List.range ledger.isoCount) ledger.isoGood 60 20 isoBlock3
  apply all_next (List.range ledger.isoCount) ledger.isoGood 80 20 isoBlock4
  apply all_next (List.range ledger.isoCount) ledger.isoGood 100 20 isoBlock5
  apply all_next (List.range ledger.isoCount) ledger.isoGood 120 20 isoBlock6
  apply all_next (List.range ledger.isoCount) ledger.isoGood 140 20 isoBlock7
  apply all_next (List.range ledger.isoCount) ledger.isoGood 160 20 isoBlock8
  exact isoBlock9

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem panelBlock0 : (((List.range ledger.panelCount).drop 0).take 35).all ledger.panelGood = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem panelBlock1 : (((List.range ledger.panelCount).drop 35).take 35).all ledger.panelGood = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem panelBlock2 : (((List.range ledger.panelCount).drop 70).take 35).all ledger.panelGood = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem panelBlock3 : (((List.range ledger.panelCount).drop 105).take 35).all ledger.panelGood = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem panelBlock4 : (((List.range ledger.panelCount).drop 140).take 35).all ledger.panelGood = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem panelBlock5 : (((List.range ledger.panelCount).drop 175).take 35).all ledger.panelGood = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem panelBlock6 : (((List.range ledger.panelCount).drop 210).take 35).all ledger.panelGood = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem panelBlock7 : (((List.range ledger.panelCount).drop 245).take 35).all ledger.panelGood = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem panelBlock8 : (((List.range ledger.panelCount).drop 280).take 35).all ledger.panelGood = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem panelBlock9 : (((List.range ledger.panelCount).drop 315).take 35).all ledger.panelGood = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem panelBlock10 : (((List.range ledger.panelCount).drop 350).take 35).all ledger.panelGood = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem panelBlock11 : (((List.range ledger.panelCount).drop 385).take 35).all ledger.panelGood = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem panelBlock12 : (((List.range ledger.panelCount).drop 420).take 35).all ledger.panelGood = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem panelBlock13 : (((List.range ledger.panelCount).drop 455).take 35).all ledger.panelGood = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem panelBlock14 : (((List.range ledger.panelCount).drop 490).take 35).all ledger.panelGood = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem panelBlock15 : (((List.range ledger.panelCount).drop 525).take 35).all ledger.panelGood = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem panelBlock16 : (((List.range ledger.panelCount).drop 560).take 35).all ledger.panelGood = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem panelBlock17 : (((List.range ledger.panelCount).drop 595).take 35).all ledger.panelGood = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem panelBlock18 : (((List.range ledger.panelCount).drop 630).take 35).all ledger.panelGood = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem panelBlock19 : (((List.range ledger.panelCount).drop 665).take 35).all ledger.panelGood = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem panelBlock20 : (((List.range ledger.panelCount).drop 700).take 35).all ledger.panelGood = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem panelBlock21 : (((List.range ledger.panelCount).drop 735).take 35).all ledger.panelGood = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem panelBlock22 : (((List.range ledger.panelCount).drop 770).take 35).all ledger.panelGood = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem panelBlock23 : (((List.range ledger.panelCount).drop 805).take 35).all ledger.panelGood = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem panelBlock24 : (((List.range ledger.panelCount).drop 840).take 35).all ledger.panelGood = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem panelBlock25 : (((List.range ledger.panelCount).drop 875).take 35).all ledger.panelGood = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem panelBlock26 : (((List.range ledger.panelCount).drop 910).take 35).all ledger.panelGood = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem panelBlock27 : (((List.range ledger.panelCount).drop 945).take 35).all ledger.panelGood = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem panelBlock28 : (((List.range ledger.panelCount).drop 980).take 35).all ledger.panelGood = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem panelBlock29 : (((List.range ledger.panelCount).drop 1015).take 35).all ledger.panelGood = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem panelBlock30 : (((List.range ledger.panelCount).drop 1050).take 35).all ledger.panelGood = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem panelBlock31 : (((List.range ledger.panelCount).drop 1085).take 35).all ledger.panelGood = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem panelBlock32 : (((List.range ledger.panelCount).drop 1120).take 35).all ledger.panelGood = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem panelBlock33 : (((List.range ledger.panelCount).drop 1155).take 35).all ledger.panelGood = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem panelBlock34 : ((List.range ledger.panelCount).drop 1190).all ledger.panelGood = true := by decide +kernel

theorem panelChecked : (List.range ledger.panelCount).all ledger.panelGood = true := by
  apply all_first (List.range ledger.panelCount) ledger.panelGood 35 (by simpa using panelBlock0)
  apply all_next (List.range ledger.panelCount) ledger.panelGood 35 35 panelBlock1
  apply all_next (List.range ledger.panelCount) ledger.panelGood 70 35 panelBlock2
  apply all_next (List.range ledger.panelCount) ledger.panelGood 105 35 panelBlock3
  apply all_next (List.range ledger.panelCount) ledger.panelGood 140 35 panelBlock4
  apply all_next (List.range ledger.panelCount) ledger.panelGood 175 35 panelBlock5
  apply all_next (List.range ledger.panelCount) ledger.panelGood 210 35 panelBlock6
  apply all_next (List.range ledger.panelCount) ledger.panelGood 245 35 panelBlock7
  apply all_next (List.range ledger.panelCount) ledger.panelGood 280 35 panelBlock8
  apply all_next (List.range ledger.panelCount) ledger.panelGood 315 35 panelBlock9
  apply all_next (List.range ledger.panelCount) ledger.panelGood 350 35 panelBlock10
  apply all_next (List.range ledger.panelCount) ledger.panelGood 385 35 panelBlock11
  apply all_next (List.range ledger.panelCount) ledger.panelGood 420 35 panelBlock12
  apply all_next (List.range ledger.panelCount) ledger.panelGood 455 35 panelBlock13
  apply all_next (List.range ledger.panelCount) ledger.panelGood 490 35 panelBlock14
  apply all_next (List.range ledger.panelCount) ledger.panelGood 525 35 panelBlock15
  apply all_next (List.range ledger.panelCount) ledger.panelGood 560 35 panelBlock16
  apply all_next (List.range ledger.panelCount) ledger.panelGood 595 35 panelBlock17
  apply all_next (List.range ledger.panelCount) ledger.panelGood 630 35 panelBlock18
  apply all_next (List.range ledger.panelCount) ledger.panelGood 665 35 panelBlock19
  apply all_next (List.range ledger.panelCount) ledger.panelGood 700 35 panelBlock20
  apply all_next (List.range ledger.panelCount) ledger.panelGood 735 35 panelBlock21
  apply all_next (List.range ledger.panelCount) ledger.panelGood 770 35 panelBlock22
  apply all_next (List.range ledger.panelCount) ledger.panelGood 805 35 panelBlock23
  apply all_next (List.range ledger.panelCount) ledger.panelGood 840 35 panelBlock24
  apply all_next (List.range ledger.panelCount) ledger.panelGood 875 35 panelBlock25
  apply all_next (List.range ledger.panelCount) ledger.panelGood 910 35 panelBlock26
  apply all_next (List.range ledger.panelCount) ledger.panelGood 945 35 panelBlock27
  apply all_next (List.range ledger.panelCount) ledger.panelGood 980 35 panelBlock28
  apply all_next (List.range ledger.panelCount) ledger.panelGood 1015 35 panelBlock29
  apply all_next (List.range ledger.panelCount) ledger.panelGood 1050 35 panelBlock30
  apply all_next (List.range ledger.panelCount) ledger.panelGood 1085 35 panelBlock31
  apply all_next (List.range ledger.panelCount) ledger.panelGood 1120 35 panelBlock32
  apply all_next (List.range ledger.panelCount) ledger.panelGood 1155 35 panelBlock33
  exact panelBlock34

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem rootBlock0 : ((ROOTS.drop 0).take 8).all (checkRoot ledger) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem rootBlock1 : ((ROOTS.drop 8).take 8).all (checkRoot ledger) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem rootBlock2 : ((ROOTS.drop 16).take 8).all (checkRoot ledger) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem rootBlock3 : ((ROOTS.drop 24).take 8).all (checkRoot ledger) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem rootBlock4 : (ROOTS.drop 32).all (checkRoot ledger) = true := by decide +kernel

theorem rootChecked : ROOTS.all (checkRoot ledger) = true := by
  apply all_first ROOTS (checkRoot ledger) 8 (by simpa using rootBlock0)
  apply all_next ROOTS (checkRoot ledger) 8 8 rootBlock1
  apply all_next ROOTS (checkRoot ledger) 16 8 rootBlock2
  apply all_next ROOTS (checkRoot ledger) 24 8 rootBlock3
  exact rootBlock4

theorem supportFacts : ledger.Facts := by
  intro i hi
  exact poolChecked_sound (List.all_eq_true.mp supportChecked i (List.mem_range.mpr hi))

theorem sampledIsomorphisms : ledger.Isomorphisms := by
  intro i hi
  exact List.all_eq_true.mp isoChecked i (List.mem_range.mpr hi)

theorem validPanels : ledger.Panels := by
  intro i hi
  exact List.all_eq_true.mp panelChecked i (List.mem_range.mpr hi)

theorem closedNodes (k : Nat) : ledger.Closed k :=
  ledger.closed supportFacts sampledIsomorphisms validPanels
    (fun i hi => List.all_eq_true.mp nodeChecked i (List.mem_range.mpr hi)) k

section CircP

theorem roots_no_live (l : List ℕ) (hl : l ∈ ROOTS) (hn : l.Nodup)
    (h : live bopP uopP M60 11 l.toFinset) : False :=
  chk_sound ledger supportFacts sampledIsomorphisms validPanels closedNodes _ _ _ l hn (List.all_eq_true.mp rootChecked l hl) h

theorem refute_core (C : Circuit) (hF : ∀ g ∈ C.gates, okGateN g) (hs : C.size ≤ 11)
    (hrep : PEqualNP.Represents.Represents (fun u v : Fin 5 => (30268909 : ℕ).testBit (5 * u.val + v.val)) C) : False := by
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
    apply congrArg enc
    unfold X2P
    rw [List.map_map]
    apply List.map_congr_left; intro p _; exact hrep p.1 p.2
  have hb := build_mono (to_buildP C.gates hF 10 X2P INP2P.toFinset hX2P_wlen hX2P_len hinv C.output hfin) hs
  obtain ⟨S, hS, hlive⟩ := compress hb
  let l := INP2P.filter (fun x => decide (x ∈ S))
  have hl_sub : l ∈ INP2P.sublists := List.mem_sublists.mpr List.filter_sublist
  have hl_nd : l.Nodup := hINP2P_nd.filter _
  have hl_fs : l.toFinset = S := by
    ext x; simp only [l, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    exact ⟨fun h => h.2, fun h => ⟨List.mem_toFinset.mp (hS h), h⟩⟩
  have hlive' : live bopP uopP M60 11 l.toFinset := hl_fs ▸ hlive
  have hcard : l.length ≤ 11 + 1 := by rw [← List.toFinset_card_of_nodup hl_nd]; exact live_card hlive'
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
      · cases hlen : Nat.beq l.length (11 + 1)
        · simp only [Bool.not_false, Bool.and_self]; exact ncuts1_of_live hlive'
        · simp only [Bool.not_true, Bool.and_false]; exact ncuts0_of_live hl_nd hlive' (Or.inr (Nat.beq_eq.mp hlen))
    · split_ifs with h
      · exact disjPair_of_live hl_nd hlive' h.2
      · rfl
  have hl_root : l ∈ ROOTS := List.mem_filter.mpr ⟨hl_sub, hok⟩
  exact roots_no_live l hl_root hl_nd hlive'

end CircP
def wit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 1]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [10, 9]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [5, 6]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [4, 12]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 6]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [2, 8]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [3, 7]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [11, 13]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [14, 15]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [17, 18]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [19, 16]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [20]⟩], 21⟩

theorem wit_basis : PEqualNP.MetaComplexity.FanInTwo wit := by
  intro g hg
  simp only [wit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem wit_back : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 wit := by
  unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack PEqualNP.MetaComplexity.NestedCover.gateAt
  decide +kernel

theorem wit_size : wit.size ≤ 12 := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem wit_rep : PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 30268909 (5 * i.val + j.val)) wit := by
  unfold PEqualNP.Represents.Represents
  decide +kernel

theorem no_smaller : ¬ (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 30268909 (5 * i.val + j.val)) C) := by
  rintro ⟨C, hC, _, hs, hrep⟩
  exact PEqualNP.Outside.V_meta_124084__k12.refute_core C (fun g hg => ⟨(hC g hg).1, (hC g hg).2, by simp [PEqualNP.Outside.V_meta_124084__k12.NT]⟩) hs hrep

end PEqualNP.Outside.V_meta_124084__k12

theorem PEqualNP.Outside.V_meta_124084__k12 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 30268909 (5 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C →
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 30268909 (5 * i.val + j.val)) C →
  12 ≤ C.size)
 :=
  ⟨⟨PEqualNP.Outside.V_meta_124084__k12.wit, PEqualNP.Outside.V_meta_124084__k12.wit_basis, PEqualNP.Outside.V_meta_124084__k12.wit_back, PEqualNP.Outside.V_meta_124084__k12.wit_size, PEqualNP.Outside.V_meta_124084__k12.wit_rep⟩,
    fun C h1 h2 h3 => Nat.succ_le_of_lt (Nat.lt_of_not_le fun h => PEqualNP.Outside.V_meta_124084__k12.no_smaller ⟨C, h1, h2, h, h3⟩)⟩
