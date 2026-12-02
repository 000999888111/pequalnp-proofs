import PEqualNP.Defs
import Mathlib.Data.Nat.Bitwise
/- Modified from the Apache-2.0 signed circuit verifier in V_meta_124058__k9 and the gate restriction proof in V_meta_123955__k11. The grid and fiber lemmas from L-meta-123683 are adapted here for table 10788037. -/

namespace PEqualNP.Outside.V_meta_123686__k12
def bigNat_0 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0xffffffffffffffff) 64) 0xffffffffffffffff) 64) 0xffffffffffffffff) 64) 0xffffffffffffffff
def bigNat_1 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x1) 64) 0x0) 64) 0x0) 64) 0x0) 64) 0x0
def bigNat_2 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0xffffffffffffffff) 64) 0xffffffffffffffff) 64) 0xffffffffffffffff) 64) 0xffffffffffffffff) 64) 0xffffffffffffffff) 64) 0xffffffffffffffff) 64) 0xffffffffffffffff) 64) 0xffffffffffffffff
def bigNat_3 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0xffffffffffffffff) 64) 0xffffffffffffffff) 64) 0xffffffffffffffff) 64) 0xffffffffffffffff) 64) 0x0) 64) 0x0) 64) 0x0) 64) 0x0
def bigNat_4 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x7000700070007) 64) 0x7000700070007) 64) 0x7000700070007) 64) 0x7000700070007) 64) 0x0) 64) 0x0) 64) 0x0) 64) 0xffffffff
def bigNat_5 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x38003800380038) 64) 0x38003800380038) 64) 0x38003800380038) 64) 0x38003800380038) 64) 0x0) 64) 0x0) 64) 0x0) 64) 0xffffffff00000000
def bigNat_6 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0xc000c000c000c0) 64) 0xc000c000c000c0) 64) 0xc000c000c000c0) 64) 0xc000c000c000c0) 64) 0x0) 64) 0x0) 64) 0xffffffffffff) 64) 0x0
def bigNat_7 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x700070007000700) 64) 0x700070007000700) 64) 0x700070007000700) 64) 0x700070007000700) 64) 0x0) 64) 0xffff) 64) 0xffff000000000000) 64) 0x0
def bigNat_8 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0xf800f800f800f800) 64) 0xf800f800f800f800) 64) 0xf800f800f800f800) 64) 0xf800f800f800f800) 64) 0xffffffffffffffff) 64) 0xffffffffffff0000) 64) 0x0) 64) 0x0
def bigNat_9 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x808080808080808) 64) 0x808080808080808) 64) 0x808080808080808) 64) 0x808080808080808) 64) 0x0) 64) 0x0) 64) 0xffff00000000ffff) 64) 0xffff
def bigNat_10 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x101010101010101) 64) 0x101010101010101) 64) 0x101010101010101) 64) 0x101010101010101) 64) 0x0) 64) 0xffff0000) 64) 0xffff0000) 64) 0xffff00000000
def bigNat_11 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x1200120012001200) 64) 0x1200120012001200) 64) 0x1200120012001200) 64) 0x1200120012001200) 64) 0x0) 64) 0x0) 64) 0xffff00000000) 64) 0xffff0000ffff0000
def bigNat_12 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x52005200520052) 64) 0x52005200520052) 64) 0x52005200520052) 64) 0x52005200520052) 64) 0xffffffffffffffff) 64) 0xffffffff0000ffff) 64) 0x0) 64) 0x0
def bigNat_13 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0xe4a4e4a4e4a4e4a4) 64) 0xe4a4e4a4e4a4e4a4) 64) 0xe4a4e4a4e4a4e4a4) 64) 0xe4a4e4a4e4a4e4a4) 64) 0x0) 64) 0x0) 64) 0x0) 64) 0x0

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

end Lists

section FastP

def P : ℕ := 256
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

def rows2P : List (Fin 5 × Fin 5) := [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,2),(0,2),(0,2),(0,2),(0,2),(0,2),(0,2),(0,2),(0,2),(0,2),(0,2),(0,2),(0,2),(0,2),(0,2),(0,2),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,2),(1,2),(1,2),(1,2),(1,2),(1,2),(1,2),(1,2),(1,2),(1,2),(1,2),(1,2),(1,2),(1,2),(1,2),(1,2),(2,0),(2,0),(2,0),(2,0),(2,0),(2,0),(2,0),(2,0),(2,0),(2,0),(2,0),(2,0),(2,0),(2,0),(2,0),(2,0),(2,1),(2,1),(2,1),(2,1),(2,1),(2,1),(2,1),(2,1),(2,1),(2,1),(2,1),(2,1),(2,1),(2,1),(2,1),(2,1),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2),(3,0),(3,0),(3,0),(3,0),(3,0),(3,0),(3,0),(3,0),(3,0),(3,0),(3,0),(3,0),(3,0),(3,0),(3,0),(3,0),(3,3),(3,3),(3,3),(3,3),(3,3),(3,3),(3,3),(3,3),(3,3),(3,3),(3,3),(3,3),(3,3),(3,3),(3,3),(3,3),(4,1),(4,1),(4,1),(4,1),(4,1),(4,1),(4,1),(4,1),(4,1),(4,1),(4,1),(4,1),(4,1),(4,1),(4,1),(4,1),(4,3),(4,3),(4,3),(4,3),(4,3),(4,3),(4,3),(4,3),(4,3),(4,3),(4,3),(4,3),(4,3),(4,3),(4,3),(4,3),(4,3),(4,3),(4,3),(4,3),(4,3),(4,3),(4,3),(4,3),(4,3),(4,3),(4,3),(4,3),(4,3),(4,3),(4,3),(4,3),(4,3),(4,3),(4,3),(4,3),(4,3),(4,3),(4,3),(4,3),(4,3),(4,3),(4,3),(4,3),(4,3),(4,3),(4,3),(4,3),(4,3),(4,3),(4,3),(4,3),(4,3),(4,3),(4,3),(4,3),(4,3),(4,3),(4,3),(4,3),(4,3),(4,3),(4,3),(4,3),(4,3),(4,3),(4,3),(4,3),(4,3),(4,3),(4,3),(4,3),(4,3),(4,3),(4,3),(4,3),(4,3),(4,3),(4,3),(4,3),(4,3),(4,3),(4,3),(4,3),(4,3),(4,3),(4,3),(4,3),(4,3),(4,3),(4,3),(4,3),(4,3),(4,3),(4,3),(4,3),(0,1),(0,3),(0,4),(1,0),(1,3),(1,4),(2,3),(2,4),(3,1),(3,2),(3,4),(4,0),(4,2),(4,4),(4,4),(4,4),(0,1),(0,3),(0,4),(1,0),(1,3),(1,4),(2,3),(2,4),(3,1),(3,2),(3,4),(4,0),(4,2),(4,4),(4,4),(4,4),(0,1),(0,3),(0,4),(1,0),(1,3),(1,4),(2,3),(2,4),(3,1),(3,2),(3,4),(4,0),(4,2),(4,4),(4,4),(4,4),(0,1),(0,3),(0,4),(1,0),(1,3),(1,4),(2,3),(2,4),(3,1),(3,2),(3,4),(4,0),(4,2),(4,4),(4,4),(4,4),(0,1),(0,3),(0,4),(1,0),(1,3),(1,4),(2,3),(2,4),(3,1),(3,2),(3,4),(4,0),(4,2),(4,4),(4,4),(4,4),(0,1),(0,3),(0,4),(1,0),(1,3),(1,4),(2,3),(2,4),(3,1),(3,2),(3,4),(4,0),(4,2),(4,4),(4,4),(4,4),(0,1),(0,3),(0,4),(1,0),(1,3),(1,4),(2,3),(2,4),(3,1),(3,2),(3,4),(4,0),(4,2),(4,4),(4,4),(4,4),(0,1),(0,3),(0,4),(1,0),(1,3),(1,4),(2,3),(2,4),(3,1),(3,2),(3,4),(4,0),(4,2),(4,4),(4,4),(4,4),(0,1),(0,3),(0,4),(1,0),(1,3),(1,4),(2,3),(2,4),(3,1),(3,2),(3,4),(4,0),(4,2),(4,4),(4,4),(4,4),(0,1),(0,3),(0,4),(1,0),(1,3),(1,4),(2,3),(2,4),(3,1),(3,2),(3,4),(4,0),(4,2),(4,4),(4,4),(4,4),(0,1),(0,3),(0,4),(1,0),(1,3),(1,4),(2,3),(2,4),(3,1),(3,2),(3,4),(4,0),(4,2),(4,4),(4,4),(4,4),(0,1),(0,3),(0,4),(1,0),(1,3),(1,4),(2,3),(2,4),(3,1),(3,2),(3,4),(4,0),(4,2),(4,4),(4,4),(4,4),(0,1),(0,3),(0,4),(1,0),(1,3),(1,4),(2,3),(2,4),(3,1),(3,2),(3,4),(4,0),(4,2),(4,4),(4,4),(4,4),(0,1),(0,3),(0,4),(1,0),(1,3),(1,4),(2,3),(2,4),(3,1),(3,2),(3,4),(4,0),(4,2),(4,4),(4,4),(4,4),(0,1),(0,3),(0,4),(1,0),(1,3),(1,4),(2,3),(2,4),(3,1),(3,2),(3,4),(4,0),(4,2),(4,4),(4,4),(4,4),(0,1),(0,3),(0,4),(1,0),(1,3),(1,4),(2,3),(2,4),(3,1),(3,2),(3,4),(4,0),(4,2),(4,4),(4,4),(4,4)]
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
lemma hGOAL_eq : enc (rows2P.map (fun p => (10788037 : ℕ).testBit (5 * p.1.val + p.2.val))) = M60 := by decide +kernel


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

end CircP
end PEqualNP.Outside.V_meta_123686__k12

namespace PEqualNP.Outside.V_meta_123686__k12

namespace PackedHull

private def spreadRight (stride : Nat) : Nat → Nat → Nat
  | 0, x => x
  | n + 1, x =>
    let y := spreadRight stride n x
    y ||| (y >>> (stride * 2 ^ n))

private def spreadLeft (stride : Nat) : Nat → Nat → Nat
  | 0, x => x
  | n + 1, x =>
    let y := spreadLeft stride n x
    y ||| (y <<< (stride * 2 ^ n))

private theorem exists_split (width : Nat) (p : Nat → Prop) :
    ((∃ k < width, p k) ∨ (∃ k < width, p (width + k))) ↔ ∃ k < width * 2, p k := by
  constructor
  · rintro (⟨k, hk, hp⟩ | ⟨k, hk, hp⟩)
    · exact ⟨k, by omega, hp⟩
    · exact ⟨width + k, by omega, hp⟩
  · rintro ⟨k, hk, hp⟩
    by_cases h : k < width
    · exact Or.inl ⟨k, h, hp⟩
    · exact Or.inr ⟨k - width, by omega, by simpa [Nat.add_sub_of_le (Nat.le_of_not_gt h)] using hp⟩

private theorem testBit_spreadRight (stride n x b : Nat) :
    (spreadRight stride n x).testBit b = true ↔
      ∃ k < 2 ^ n, x.testBit (b + stride * k) = true := by
  induction n generalizing b with
  | zero => simp [spreadRight]
  | succ n ih =>
    simp only [spreadRight, Nat.testBit_or, Nat.testBit_shiftRight, Bool.or_eq_true, ih, pow_succ]
    rw [← exists_split]
    simp only [Nat.mul_add, Nat.add_left_comm, Nat.add_assoc]

private theorem testBit_spreadLeft (stride n x b : Nat) :
    (spreadLeft stride n x).testBit b = true ↔
      ∃ k < 2 ^ n, stride * k ≤ b ∧ x.testBit (b - stride * k) = true := by
  induction n generalizing b with
  | zero => simp [spreadLeft]
  | succ n ih =>
    simp only [spreadLeft, Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true, ih, pow_succ]
    rw [← exists_split]
    apply or_congr Iff.rfl
    simp only [Bool.and_eq_true, decide_eq_true_eq, ih, Nat.mul_add]
    constructor
    · rintro ⟨h, k, hk, hb, hbit⟩
      exact ⟨k, hk, by omega, by simpa only [Nat.sub_sub] using hbit⟩
    · rintro ⟨k, hk, h, hbit⟩
      exact ⟨by omega, k, hk, by omega, by simpa only [Nat.sub_sub] using hbit⟩

private def rowStarts : Nat :=
  1766874025136433896750911497805568136923323180981774075523881651146915841

private theorem testBit_rowStarts (b : Nat) :
    rowStarts.testBit b = true ↔ ∃ k < 16, 16 * k = b := by
  have h : rowStarts = spreadLeft 16 4 1 := rfl
  rw [h, testBit_spreadLeft]
  simp only [Nat.testBit_one_eq_true_iff_self_eq_zero, Nat.pow_succ, Nat.pow_zero]
  constructor
  · rintro ⟨k, hk, hle, heq⟩
    exact ⟨k, hk, by omega⟩
  · rintro ⟨k, hk, heq⟩
    exact ⟨k, hk, by omega, by omega⟩

private def rows (x : Nat) : Nat :=
  spreadLeft 1 4 (spreadRight 1 4 x &&& rowStarts)

private def cols (x : Nat) : Nat :=
  spreadLeft 16 4 (spreadRight 16 4 x % 2 ^ 16)

def hull (x : Nat) : Nat := rows x &&& cols x

private theorem testBit_rows (x : Nat) (i j : Fin 16) :
    (rows x).testBit (16 * i.val + j.val) = true ↔
      ∃ k : Fin 16, x.testBit (16 * i.val + k.val) = true := by
  have hj := j.isLt
  simp only [rows, testBit_spreadLeft, Nat.testBit_and, Bool.and_eq_true, Nat.one_mul,
    testBit_spreadRight, testBit_rowStarts, Nat.pow_succ, Nat.pow_zero]
  constructor
  · rintro ⟨k, hk, hle, ⟨c, hc, hbit⟩, r, _, hr⟩
    exact ⟨⟨c, hc⟩, by rwa [show 16 * i.val + j.val - k = 16 * i.val by omega] at hbit⟩
  · rintro ⟨c, hbit⟩
    refine ⟨j.val, hj, by omega, ⟨c.val, c.isLt, ?_⟩, i.val, i.isLt, by omega⟩
    simpa only [Nat.add_sub_cancel_right] using hbit

private theorem testBit_cols (x : Nat) (i j : Fin 16) :
    (cols x).testBit (16 * i.val + j.val) = true ↔
      ∃ k : Fin 16, x.testBit (16 * k.val + j.val) = true := by
  have hj := j.isLt
  simp only [cols, testBit_spreadLeft, Nat.testBit_mod_two_pow,
    Bool.and_eq_true, decide_eq_true_eq, testBit_spreadRight]
  rw [show (2 : Nat) ^ 4 = 16 by rfl]
  constructor
  · rintro ⟨k, hk, hle, hcol, r, hr, hbit⟩
    exact ⟨⟨r, hr⟩, by rwa [show 16 * i.val + j.val - 16 * k + 16 * r = 16 * r + j.val by omega] at hbit⟩
  · rintro ⟨r, hbit⟩
    refine ⟨i.val, i.isLt, by omega, by omega, r.val, r.isLt, ?_⟩
    simpa only [Nat.add_sub_cancel_left, Nat.add_comm j.val] using hbit

theorem testBit_hull {x : Nat} (_hx : x < 2 ^ 256) (i j : Fin 16) :
    (hull x).testBit (16 * i.val + j.val) = true ↔
      (∃ k : Fin 16, x.testBit (16 * i.val + k.val) = true) ∧
      (∃ k : Fin 16, x.testBit (16 * k.val + j.val) = true) := by
  simp only [hull, Nat.testBit_and, Bool.and_eq_true, testBit_rows, testBit_cols]

theorem hull_lt (x : Nat) : hull x < 2 ^ 256 := by
  apply Nat.lt_pow_two_of_testBit
  intro b hb
  apply Bool.eq_false_iff.mpr
  intro hbit
  simp only [hull, cols, Nat.testBit_and, Bool.and_eq_true, testBit_spreadLeft,
    Nat.testBit_mod_two_pow, decide_eq_true_eq] at hbit
  rw [show (2 : Nat) ^ 4 = 16 by rfl] at hbit
  obtain ⟨_, k, hk, _, hcol, _⟩ := hbit
  omega

end PackedHull

namespace PackedHull


private def rowReps (w : Nat) : Nat := spreadLeft 1 4 (w &&& rowStarts)

private def noColBits (offset w : Nat) : Nat :=
  ((w >>> offset) % 2 ^ 16) ^^^ (2 ^ 16 - 1)

private def noColReps (offset w : Nat) : Nat := spreadLeft 16 4 (noColBits offset w)

def sepGridAt (offset w : Nat) : Nat := rowReps w &&& noColReps offset w

def sepGrid (w : Nat) : Nat := sepGridAt 256 w

private theorem testBit_rowReps (w : Nat) (i j : Fin 16) :
    (rowReps w).testBit (16 * i.val + j.val) = true ↔ w.testBit (16 * i.val) = true := by
  have hj := j.isLt
  simp only [rowReps, testBit_spreadLeft, Nat.testBit_and, Bool.and_eq_true, Nat.one_mul,
    testBit_rowStarts]
  rw [show (2 : Nat) ^ 4 = 16 by rfl]
  constructor
  · rintro ⟨k, hk, hle, hbit, r, _, hr⟩
    rwa [show 16 * i.val + j.val - k = 16 * i.val by omega] at hbit
  · intro hbit
    refine ⟨j.val, hj, by omega, ?_, i.val, i.isLt, by omega⟩
    simpa only [Nat.add_sub_cancel_right] using hbit

private theorem testBit_noColBits (offset w b : Nat) :
    (noColBits offset w).testBit b = true ↔ b < 16 ∧ w.testBit (offset + b) = false := by
  rw [noColBits, Nat.testBit_xor, Nat.testBit_mod_two_pow, Nat.testBit_two_pow_sub_one,
    Nat.testBit_shiftRight]
  by_cases hb : b < 16 <;> simp [hb]

private theorem testBit_noColReps (offset w : Nat) (i j : Fin 16) :
    (noColReps offset w).testBit (16 * i.val + j.val) = true ↔
      w.testBit (offset + j.val) = false := by
  have hj := j.isLt
  simp only [noColReps, testBit_spreadLeft, testBit_noColBits]
  rw [show (2 : Nat) ^ 4 = 16 by rfl]
  constructor
  · rintro ⟨k, _, hle, hcol, hbit⟩
    rwa [show 16 * i.val + j.val - 16 * k = j.val by omega] at hbit
  · intro hbit
    refine ⟨i.val, i.isLt, by omega, by omega, ?_⟩
    simpa only [Nat.add_sub_cancel_left] using hbit

theorem testBit_sepGridAt (offset w : Nat) (i j : Fin 16) :
    (sepGridAt offset w).testBit (16 * i.val + j.val) = true ↔
      w.testBit (16 * i.val) = true ∧ w.testBit (offset + j.val) = false := by
  simp only [sepGridAt, Nat.testBit_and, Bool.and_eq_true, testBit_rowReps, testBit_noColReps]

theorem sepGridAt_lt (offset w : Nat) : sepGridAt offset w < 2 ^ 256 := by
  apply Nat.lt_pow_two_of_testBit
  intro b hb
  apply Bool.eq_false_iff.mpr
  intro hbit
  simp only [sepGridAt, noColReps, Nat.testBit_and, Bool.and_eq_true, testBit_spreadLeft,
    testBit_noColBits] at hbit
  rw [show (2 : Nat) ^ 4 = 16 by rfl] at hbit
  obtain ⟨_, k, hk, _, hcol, _⟩ := hbit
  omega

theorem testBit_sepGrid (w : Nat) (i j : Fin 16) :
    (sepGrid w).testBit (16 * i.val + j.val) = true ↔
      w.testBit (16 * i.val) = true ∧ w.testBit (256 + j.val) = false :=
  testBit_sepGridAt 256 w i j

theorem sepGrid_lt (w : Nat) : sepGrid w < 2 ^ 256 := sepGridAt_lt 256 w

end PackedHull

end PEqualNP.Outside.V_meta_123686__k12

namespace PEqualNP.Outside.V_meta_123686__k12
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
section PackedScan

def separationCounts (sep : ℕ → ℕ) : List ℕ → ℕ × ℕ
  | [] => (0, 0)
  | w :: tail =>
    let c := separationCounts sep tail
    (sep w ||| c.1, (sep w &&& c.1) ||| c.2)

theorem separationCounts_mem (sep : ℕ → ℕ) (r : ℕ) {w : ℕ} (l : List ℕ) (h : w ∈ l)
    (hw : (sep w).testBit r = true) : (separationCounts sep l).1.testBit r = true := by
  induction l with
  | nil => simp at h
  | cons v vs ih =>
    rcases List.mem_cons.mp h with h | h
    · simp [separationCounts, ← h, hw]
    · simp [separationCounts, ih h]

theorem separationCounts_pair (sep : ℕ → ℕ) (r : ℕ) {a b : ℕ} (l : List ℕ)
    (ha : a ∈ l) (hb : b ∈ l) (hab : a ≠ b)
    (h1 : (sep a).testBit r = true) (h2 : (sep b).testBit r = true) :
    (separationCounts sep l).2.testBit r = true := by
  induction l with
  | nil => simp at ha
  | cons v vs ih =>
    rcases List.mem_cons.mp ha with av | atail
    · subst v
      have bt := (List.mem_cons.mp hb).resolve_left hab.symm
      simp [separationCounts, h1, separationCounts_mem sep r vs bt h2]
    · rcases List.mem_cons.mp hb with bv | bt
      · subst v
        simp [separationCounts, h2, separationCounts_mem sep r vs atail h1]
      · simp [separationCounts, ih atail bt]

def exclusiveHull (sep : ℕ → ℕ) (single w : ℕ) : ℕ :=
  PackedHull.hull (sep w &&& single)

def scanExclusiveHulls (sep : ℕ → ℕ) (single : ℕ) : List ℕ → ℕ → Bool
  | [], _ => true
  | w :: tail, occupied =>
    let rect := exclusiveHull sep single w
    bif (rect &&& occupied) == 0 then scanExclusiveHulls sep single tail (rect ||| occupied) else false

def hullsCompatible (sep : ℕ → ℕ) (ws : List ℕ) : Bool :=
  scanExclusiveHulls sep ((2^256-1) ^^^ (separationCounts sep ws).2) ws 0

theorem hullsCompatible_tight (sep : ℕ → ℕ) (pos neg : Fin 16 → ℕ)
    (sep_lt : ∀ w, sep w < 2^256)
    (sep_bit : ∀ w (i j : Fin 16), (sep w).testBit (16*i.val+j.val) = true ↔
      ForwardSeparator pos neg w i j)
    (hp : ∀ i, M60.testBit (pos i) = true) (hn : ∀ j, M60.testBit (neg j) = false)
    {k : ℕ} (ws : List ℕ) (nd : ws.Nodup) (hl : live bopP uopP M60 k ws.toFinset)
    (hc : ws.toFinset.card = k + 1) : hullsCompatible sep ws = true := by
  let single := (2^256-1) ^^^ (separationCounts sep ws).2
  have exclusive (w : ℕ) (hw : w ∈ ws) (i j : Fin 16)
      (hit : (sep w &&& single).testBit (16*i.val+j.val) = true) :
      ForcedPair ws.toFinset pos neg w i j := by
    simp only [Nat.testBit_and, Bool.and_eq_true] at hit
    intro v hv hsep
    by_contra ne
    have both := separationCounts_pair sep _ ws (List.mem_toFinset.mp hv) hw ne
      ((sep_bit v i j).mpr hsep) hit.1
    have bit := hit.2
    have bound : 16*i.val+j.val < 256 := by have := i.isLt; have := j.isLt; omega
    have maskBit : ((2:ℕ)^256-1).testBit (16*i.val+j.val) = true := by
      rw [Nat.testBit_two_pow_sub_one]; exact decide_eq_true bound
    simp only [single, Nat.testBit_xor, maskBit, both, Bool.xor_self] at bit
    contradiction
  have corners (w : ℕ) (hw : w ∈ ws) (i j : Fin 16)
      (hh : (exclusiveHull sep single w).testBit (16*i.val+j.val) = true) :
      (∃ q, ForcedPair ws.toFinset pos neg w i q) ∧ (∃ p, ForcedPair ws.toFinset pos neg w p j) := by
    have small := lt_of_le_of_lt (show sep w &&& single ≤ sep w from Nat.and_le_left) (sep_lt w)
    obtain ⟨⟨q,hq⟩, ⟨p,hp'⟩⟩ := (PackedHull.testBit_hull small i j).mp hh
    exact ⟨⟨q, exclusive w hw i q hq⟩, ⟨p, exclusive w hw p j hp'⟩⟩
  have disjoint (a b : ℕ) (ha : a ∈ ws) (hb : b ∈ ws) (hne : a ≠ b) :
      exclusiveHull sep single a &&& exclusiveHull sep single b = 0 := by
    by_contra ne
    obtain ⟨r, hit⟩ := Nat.exists_testBit_of_ne_zero ne
    simp only [Nat.testBit_and, Bool.and_eq_true] at hit
    have bound : r < 256 := by
      by_contra! hr
      have small := (PackedHull.hull_lt (sep a &&& single)).trans_le (Nat.pow_le_pow_right (by decide) hr)
      exact Bool.noConfusion ((Nat.testBit_eq_false_of_lt small).symm.trans hit.1)
    let i : Fin 16 := ⟨r / 16, by omega⟩
    let j : Fin 16 := ⟨r % 16, by omega⟩
    have ix : 16*i.val+j.val = r := Nat.div_add_mod r 16
    obtain ⟨ap,aq⟩ := corners a ha i j (ix ▸ hit.1)
    obtain ⟨bp,bq⟩ := corners b hb i j (ix ▸ hit.2)
    exact hne (tight_forced_hulls_eq pos neg hp hn hl hc a b i j ap aq bp bq)
  have scan (lst : List ℕ) (nodup : lst.Nodup) (sub : ∀ w ∈ lst, w ∈ ws) (occupied : ℕ)
      (available : ∀ w ∈ lst, exclusiveHull sep single w &&& occupied = 0) :
      scanExclusiveHulls sep single lst occupied = true := by
    induction lst generalizing occupied with
    | nil => rfl
    | cons w tail ih =>
      rw [scanExclusiveHulls, available w (by simp)]
      simp only [beq_self_eq_true, Bool.cond_true]
      apply ih (List.nodup_cons.mp nodup).2 (fun u hu => sub u (List.mem_cons_of_mem _ hu))
      intro u hu
      have ne : u ≠ w := fun h => (List.nodup_cons.mp nodup).1 (h ▸ hu)
      rw [Nat.and_or_distrib_left, disjoint u w (sub u (by simp [hu])) (sub w (by simp)) ne,
        available u (by simp [hu]), Nat.zero_or]
  exact scan ws nd (fun _ h => h) 0 (by simp)

end PackedScan

def gridOK (ws : List ℕ) : Bool := hullsCompatible PackedHull.sepGrid ws

theorem gridOK_tight {k : ℕ} (ws : List ℕ) (nd : ws.Nodup) (hl : live bopP uopP M60 k ws.toFinset)
    (hc : ws.toFinset.card = k + 1) : gridOK ws = true := by
  apply hullsCompatible_tight _ (fun i => 16*i.val) (fun j => 256+j.val) PackedHull.sepGrid_lt
    (fun w i j => PackedHull.testBit_sepGrid w i j) _ _ ws nd hl hc
  · intro i; rw [testBit_M60]; apply decide_eq_true; change 16*i.val < 256; omega
  · intro j; rw [testBit_M60]; apply decide_eq_false; change ¬256+j.val < 256; omega

end PEqualNP.Outside.V_meta_123686__k12

namespace PEqualNP.Outside.V_meta_123686__k12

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

end PEqualNP.Outside.V_meta_123686__k12

namespace PEqualNP.Outside.V_meta_123686__k12

abbrev CellTerm := Nat × Nat

def actTerms : List CellTerm → Nat → Nat
  | [], _ => 0
  | (p,mask) :: terms, x =>
    (if x.testBit p then mask else 0) ||| actTerms terms x

theorem actTerms_bit (terms : List CellTerm) (x i : Nat) :
    (actTerms terms x).testBit i =
      terms.any (fun t => x.testBit t.1 && t.2.testBit i) := by
  induction terms with
  | nil => simp [actTerms]
  | cons t ts ih =>
    rcases t with ⟨p, m⟩
    simp only [actTerms, Nat.testBit_lor, ih, List.any_cons]
    cases x.testBit p <;> simp

def cellsAt (terms : List CellTerm) (i : Nat) : List Nat :=
  (terms.filter (fun t => t.2.testBit i)).map Prod.fst

def sourceAt (terms : List CellTerm) (i : Nat) : Nat :=
  (cellsAt terms i).headD 0

def disjointCells (terms : List CellTerm) : Bool :=
  (List.range (2 * P)).all (fun i => cellsAt terms i == [sourceAt terms i]) &&
    terms.all (fun t => decide (t.1 < 2 * P) && (t.2 &&& M2 == t.2))

theorem proj_lookup {ts : List CellTerm} (ht : disjointCells ts = true) (x i : Nat) :
    (actTerms ts x).testBit i = (decide (i < 2 * P) && x.testBit (sourceAt ts i)) := by
  obtain ⟨hv, hm⟩ := Bool.and_eq_true_iff.mp ht
  rw [actTerms_bit]
  by_cases hi : i < 2 * P
  · simp only [hi, decide_true, Bool.true_and]
    have hlist : cellsAt ts i = [sourceAt ts i] := by
      exact beq_iff_eq.mp (List.all_eq_true.mp hv i (List.mem_range.mpr hi))
    apply Bool.eq_iff_iff.mpr
    rw [List.any_eq_true]
    constructor
    · rintro ⟨t, hmem, ht⟩
      obtain ⟨h1,h2⟩ := Bool.and_eq_true_iff.mp ht
      have hm : t.1 ∈ cellsAt ts i := List.mem_map.mpr ⟨t, List.mem_filter.mpr ⟨hmem,h2⟩, rfl⟩
      rw [hlist] at hm
      simpa using (List.mem_singleton.mp hm) ▸ h1
    · intro h
      have hp : sourceAt ts i ∈ cellsAt ts i := hlist.symm ▸ List.mem_singleton_self _
      obtain ⟨t, ht, he⟩ := List.mem_map.mp hp
      obtain ⟨hmem, hb⟩ := List.mem_filter.mp ht
      exact ⟨t, hmem, Bool.and_eq_true_iff.mpr ⟨he ▸ h, hb⟩⟩
  · simp only [hi, decide_false, Bool.false_and]
    apply Bool.eq_false_iff.mpr
    intro bad
    obtain ⟨t, ht, hw⟩ := List.any_eq_true.mp bad
    have hh := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp hm t ht)).2
    have heq : t.2 &&& M2 = t.2 := beq_iff_eq.mp hh
    have hbit := congrArg (fun n : Nat => n.testBit i) heq
    change (t.2 &&& M2).testBit i = t.2.testBit i at hbit
    rw [Nat.testBit_land, testBit_M2] at hbit
    simp only [hi, decide_false, Bool.and_false] at hbit
    exact Bool.noConfusion (hbit.trans (Bool.and_eq_true_iff.mp hw).2)

theorem actTerms_map {ts : List CellTerm} (ht : disjointCells ts = true)
    (goal : actTerms ts M60 = M60) : WireMap (actTerms ts) := by
  obtain ⟨hv, hm⟩ := Bool.and_eq_true_iff.mp ht
  have hidx {i : Nat} (hi : i < 2 * P) : sourceAt ts i < 2 * P := by
    have hlist : cellsAt ts i = [sourceAt ts i] :=
      beq_iff_eq.mp (List.all_eq_true.mp hv i (List.mem_range.mpr hi))
    have hmem : sourceAt ts i ∈ cellsAt ts i := hlist.symm ▸ List.mem_singleton_self _
    obtain ⟨t, ht, he⟩ := List.mem_map.mp hmem
    have ht' := (List.mem_filter.mp ht).1
    have := of_decide_eq_true (Bool.and_eq_true_iff.mp (List.all_eq_true.mp hm t ht')).1
    exact he ▸ this
  refine ⟨?_, ?_, goal, ?_, ?_, ?_⟩
  · apply Nat.eq_of_testBit_eq
    intro i
    simp [proj_lookup ht]
  · apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : i < 2 * P <;> simp [proj_lookup ht, testBit_M2, hi, hidx]
  · intro a b
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [proj_lookup ht, Nat.testBit_land]
    cases decide (i < 2 * P) <;> simp
  · intro a b
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [proj_lookup ht, Nat.testBit_lor]
    cases decide (i < 2 * P) <;> simp
  · intro a
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : i < 2 * P <;> simp [proj_lookup ht, Nat.testBit_xor, testBit_M2, hi, hidx]
end PEqualNP.Outside.V_meta_123686__k12

namespace PEqualNP.Outside.V_meta_123686__k12

def decodeGridWord (w : Nat) : Nat :=
  let low := w % 65536
  let a := (low ||| (low <<< 120)) &&& 0xff000000000000000000000000000000ff
  let b := (a ||| (a <<< 60)) &&& 0xf000000000000000f000000000000000f000000000000000f
  let c := (b ||| (b <<< 30)) &&& 0x300000003000000030000000300000003000000030000000300000003
  let d := (c ||| (c <<< 15)) &&& 0x1000100010001000100010001000100010001000100010001000100010001
  d * 65535 ||| (((w >>> 16) * 0x1000100010001000100010001000100010001000100010001000100010001) <<< 256)

def decodeWireIds (bits : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | t+1, packed =>
    if packed == 0 then [] else
      (packed % (2^bits) - 1) :: decodeWireIds bits t (packed >>> bits)

structure OrbitBank where
  words : Nat
  perms : Nat
  word : Nat → Nat
  terms : Nat → List CellTerm
  back : Nat → Nat
  image : Nat → Nat → Nat
  count : Nat → Nat
  ids : Nat → Nat → List Nat
  links : Nat → Nat → List Nat

def OrbitBank.vertex (b : OrbitBank) (k i : Nat) : List Nat := (b.ids k i).map b.word

def OrbitBank.expected (b : OrbitBank) (k i p : Nat) : List Nat :=
  (b.ids k i).map (fun w => b.word (b.image p w))

def sameWords (a b : List Nat) : Bool := a.all b.contains && b.all a.contains

theorem sameWords_eq {a b : List Nat} (h : sameWords a b = true) : a.toFinset = b.toFinset := by
  obtain ⟨ab,ba⟩ := Bool.and_eq_true_iff.mp h
  ext w
  simp only [List.mem_toFinset]
  exact ⟨fun hw => List.contains_iff_mem.mp (List.all_eq_true.mp ab w hw),
         fun hw => List.contains_iff_mem.mp (List.all_eq_true.mp ba w hw)⟩

def OrbitBank.validPerm (b : OrbitBank) (p : Nat) : Bool :=
  decide (b.back p < b.perms) && disjointCells (b.terms p) &&
    (actTerms (b.terms p) M60 == M60) &&
    (List.range b.words).all (fun w =>
      (actTerms (b.terms p) (b.word w) == b.word (b.image p w)) &&
      (actTerms (b.terms (b.back p)) (b.word (b.image p w)) == b.word w))

def OrbitBank.valid (b : OrbitBank) : Prop := ∀ p < b.perms, b.validPerm p = true

theorem OrbitBank.reflect {b : OrbitBank} (valid : b.valid) {p k i : Nat} (hp : p < b.perms)
    (bounds : (b.ids k i).all (fun w => decide (w < b.words)) = true)
    {c : List Nat} (hm : sameWords c (b.expected k i p) = true)
    (hc : live bopP uopP M60 k c.toFinset) : live bopP uopP M60 k (b.vertex k i).toFinset := by
  have vw := valid p hp
  simp only [validPerm, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at vw
  obtain ⟨⟨⟨hr, ht⟩, hg⟩, hw⟩ := vw
  have vr := valid (b.back p) hr
  simp only [validPerm, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at vr
  let f := actTerms (b.terms p)
  let g := actTerms (b.terms (b.back p))
  have hf : WireMap f := actTerms_map ht hg
  have hgg : WireMap g := actTerms_map vr.1.1.2 vr.1.2
  have hyp := sameWords_eq hm
  have elig {w : Nat} (mem : w ∈ b.ids k i) := hw w (List.mem_range.mpr (of_decide_eq_true (List.all_eq_true.mp bounds w mem)))
  have back : ∀ x ∈ c.toFinset, f (g x) = x := by
    intro x h
    rw [hyp] at h
    obtain ⟨w, mem, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp h)
    exact (congrArg f (elig mem).2).trans (elig mem).1
  have image : c.toFinset.image g = (b.vertex k i).toFinset := by
    rw [hyp]
    ext x
    constructor
    · rintro h
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp h
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp he)
      exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨w,hw,(elig hw).2.symm⟩)
    · rintro h
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp h)
      exact Finset.mem_image.mpr ⟨_,List.mem_toFinset.mpr (List.mem_map.mpr ⟨w,hw,rfl⟩),(elig hw).2⟩
  exact image ▸ live_map hgg hf hc back

def wireHash (x : Nat) : Nat := let t := x % 65521; (t * t) % 65521
def stateHash (ws : List Nat) : Nat := (ws.foldl (fun h x => h + wireHash x) 0) % 4096

end PEqualNP.Outside.V_meta_123686__k12

namespace PEqualNP.Outside.V_meta_123686__k12

def rangeCheck (f : Nat → Bool) (start count : Nat) : Bool :=
  (List.range count).all (fun i => f (start+i))

theorem rangeCheck_iff {f : Nat → Bool} {a n : Nat} :
    rangeCheck f a n = true ↔ ∀ i, a ≤ i → i < a+n → f i = true := by
  simp only [rangeCheck, List.all_eq_true, List.mem_range]
  constructor
  · intro h i lo hi
    have eq : a + (i - a) = i := by omega
    exact eq ▸ h (i-a) (by omega)
  · intro h i hi
    exact h (a+i) (by omega) (by omega)

theorem rangeCheck_merge {f : Nat → Bool} {a n m : Nat}
    (h1 : rangeCheck f a n = true) (h2 : rangeCheck f (a+n) m = true) :
    rangeCheck f a (n+m) = true := by
  apply rangeCheck_iff.mpr
  intro i lo hi
  by_cases cut : i < a+n
  · exact rangeCheck_iff.mp h1 i lo cut
  · exact rangeCheck_iff.mp h2 i (by omega) (by omega)

end PEqualNP.Outside.V_meta_123686__k12

namespace PEqualNP.Outside.V_meta_123686__k12

def fourCode (a b c d : Bool) : Nat :=
  a.toNat + 2*b.toNat + 4*c.toNat + 8*d.toNat

def fourSpread (a b c d : Bool) : Nat :=
  (if a then 0xffffffffffffffffffffffffffffffff else 0) |||
  (if b then 0xffffffffffffffffffffffffffffffff00000000000000000000000000000000 else 0) |||
  (if c then 0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000 else 0) |||
  (if d then 0xffffffffffffffff0000000000000000ffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000 else 0)

def spreadCode (i : Nat) : Nat := fourSpread (i.testBit 0) (i.testBit 1) (i.testBit 2) (i.testBit 3)

theorem spreadCode_fourCode : ∀ a b c d, spreadCode (fourCode a b c d) = fourSpread a b c d := by decide +kernel
theorem four_and : ∀ a b c d x y z t, fourSpread (a && x) (b && y) (c && z) (d && t) =
    fourSpread a b c d &&& fourSpread x y z t := by decide +kernel
theorem four_or : ∀ a b c d x y z t, fourSpread (a || x) (b || y) (c || z) (d || t) =
    fourSpread a b c d ||| fourSpread x y z t := by decide +kernel
theorem four_not : ∀ a b c d, fourSpread (!a) (!b) (!c) (!d) = M2 ^^^ fourSpread a b c d := by decide +kernel
theorem four_mask : ∀ a b c d,
    (fourSpread a b c d &&& M2 = fourSpread a b c d) ∧ (fourSpread a b c d ||| M2 = M2) := by decide +kernel

structure FourSamples where
  p : Nat
  p' : Nat
  n : Nat
  n' : Nat

def FourSamples.code (s : FourSamples) (w : Nat) : Nat :=
  fourCode (w.testBit s.p) (w.testBit s.p') (w.testBit s.n) (w.testBit s.n')

def FourSamples.project (s : FourSamples) (w : Nat) : Nat :=
  fourSpread (w.testBit s.p) (w.testBit s.p') (w.testBit s.n) (w.testBit s.n')

def FourSamples.valid (s : FourSamples) : Prop :=
  s.p < P ∧ s.p' < P ∧ P ≤ s.n ∧ s.n < 2*P ∧ P ≤ s.n' ∧ s.n' < 2*P

theorem FourSamples.hom {s : FourSamples} (ok : s.valid) : Restriction s.project := by
  obtain ⟨p,p',n,un,n',un'⟩ := ok
  have up : s.p < 2*P := by omega
  have up' : s.p' < 2*P := by omega
  refine ⟨?_,fun a => (four_mask ..).1, fun a => (four_mask ..).2, ?_, ?_, ?_⟩
  · simp only [project, testBit_M60, p, p', Nat.not_lt.mpr n, Nat.not_lt.mpr n', decide_true, decide_false]
    decide +kernel
  · intro a b
    simp only [project, Nat.testBit_land]
    exact four_and ..
  · intro a b
    simp only [project, Nat.testBit_lor]
    exact four_or ..
  · intro a
    simp only [project, Nat.testBit_xor, testBit_M2, up, up', un, un', decide_true, Bool.true_xor]
    exact four_not ..

def fourStock (stock : Nat) : List Nat :=
  ((List.range 14).filter (fun i => stock.testBit i)).map (fun i => spreadCode (i+1))

def fourChecked (stock k : Nat) : Bool :=
  let ws := fourStock stock
  decide ws.Nodup && ws.sublists.all (fun l => !viable k l || !nopt k l)

theorem fourChecked_sound {stock k : Nat} (ok : fourChecked stock k = true) :
    ¬build bopP uopP M60 k (fourStock stock).toFinset := by
  intro h
  obtain ⟨s, sub, hl⟩ := compress h
  let ws := (fourStock stock).filter (fun w => decide (w ∈ s))
  have hs : ws.toFinset = s := by
    ext x
    simp only [ws, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    exact ⟨And.right, fun hx => ⟨List.mem_toFinset.mp (sub hx),hx⟩⟩
  have hn : ws.Nodup := (of_decide_eq_true (Bool.and_eq_true_iff.mp ok).1).filter _
  have hr : live bopP uopP M60 k ws.toFinset := hs ▸ hl
  have hrow := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 ws (List.mem_sublists.mpr List.filter_sublist)
  simp [live_viable hn hr, nopt_complete k ws hn hr] at hrow

end PEqualNP.Outside.V_meta_123686__k12

namespace PEqualNP.Outside.V_meta_123686__k12

theorem fourCode_bound : ∀ a b c d, fourCode a b c d ≤ 15 := by decide +kernel

theorem fourDead : ∀ a b c d, (Dead (fourSpread a b c d)) ↔
    (fourCode a b c d = 0 ∨ fourCode a b c d = 15) := by decide +kernel

def samplePositions (tag : Nat) : FourSamples where
  p := (tag % 16) * 16
  p' := ((tag >>> 4) % 16) * 16
  n := 256 + ((tag >>> 8) % 16)
  n' := 256 + ((tag >>> 12) % 16)

theorem samplePositions_valid (tag : Nat) : (samplePositions tag).valid := by
  change tag % 16 * 16 < 256 ∧ (tag >>> 4) % 16 * 16 < 256 ∧
    256 ≤ 256+(tag >>> 8)%16 ∧ 256+(tag >>> 8)%16 < 512 ∧
    256 ≤ 256+(tag >>> 12)%16 ∧ 256+(tag >>> 12)%16 < 512
  omega

def localDead (code : Nat) : Bool := code == 0 || code == 15

theorem localDead_spec (s : FourSamples) (w : Nat) :
    localDead (s.code w) = true ↔ Dead (s.project w) := by
  simp only [localDead, Bool.or_eq_true, beq_iff_eq, FourSamples.code, FourSamples.project]
  exact (fourDead ..).symm

def useFour (stock k : Nat) (s : FourSamples) (ws : List Nat) : Bool :=
  let codes := ws.map s.code
  codes.all (fun i => localDead i || stock.testBit (i-1)) &&
    decide (k - (codes.filter localDead).length ≤ 3)

theorem useFour_sound {s : FourSamples} (valid : s.valid) {stock k : Nat} {ws : List Nat}
    (nd : ws.Nodup) (known : fourChecked stock 3 = true) (ok : useFour stock k s ws = true) :
    ¬live bopP uopP M60 k ws.toFinset := by
  intro run
  obtain ⟨all,budget⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨j,hj,hbuild⟩ := restrict_live (FourSamples.hom valid) run
  have sub : pool s.project ws.toFinset ⊆ (fourStock stock).toFinset := by
    intro x hx
    obtain ⟨hm,hd⟩ := Finset.mem_filter.mp hx
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hm
    have mem := List.mem_toFinset.mp hw
    have cover := List.all_eq_true.mp all (s.code w) (List.mem_map.mpr ⟨w,mem,rfl⟩)
    have hdead : localDead (s.code w) = false := by
      cases e : localDead (s.code w)
      · rfl
      · exact False.elim (hd ((localDead_spec s w).mp e))
    have hnz : s.code w ≠ 0 := by
      intro h
      simp [h,localDead] at hdead
    have hb : s.code w ≤ 15 := fourCode_bound ..
    have hlt : s.code w - 1 < 14 := by
      have hnot : s.code w ≠ 15 := by intro h; simp [h,localDead] at hdead
      omega
    apply List.mem_toFinset.mpr
    apply List.mem_map.mpr
    refine ⟨s.code w-1,List.mem_filter.mpr ⟨List.mem_range.mpr hlt, ?_⟩, ?_⟩
    · simpa [hdead] using cover
    · rw [Nat.sub_add_cancel (by omega : 1 ≤ s.code w)]
      exact spreadCode_fourCode ..
  have filterEq : ((ws.map s.code).filter localDead).length =
      (ws.filter (fun w => decide (Dead (s.project w)))).length := by
    rw [List.filter_map]
    simp only [Function.comp_def, List.length_map]
    congr 2
    funext w
    exact Bool.eq_iff_iff.mpr (by simp [localDead_spec])
  have setEq : (ws.toFinset.filter (fun w => Dead (s.project w))) =
      (ws.filter (fun w => decide (Dead (s.project w)))).toFinset := by ext; simp
  have hcount : lost s.project ws.toFinset = ((ws.map s.code).filter localDead).length := by
    rw [lost,setEq,List.toFinset_card_of_nodup (nd.filter _),filterEq]
  apply fourChecked_sound known
  apply build_sub sub
  exact build_mono hbuild ((Nat.le_sub_of_add_le hj).trans (hcount ▸ of_decide_eq_true budget))

end PEqualNP.Outside.V_meta_123686__k12

namespace PEqualNP.Outside.V_meta_123686__k12

def sampledWord (width : Nat) (bit : Nat → Bool) : Nat := enc ((List.range width).map bit)

theorem sampledWord_bit (width : Nat) (bit : Nat → Bool) (r : Nat) :
    (sampledWord width bit).testBit r = (decide (r < width) && bit r) := by
  rw [sampledWord, testBit_enc, List.getD_eq_getElem?_getD, List.getElem?_map]
  by_cases hr : r < width
  · simp [hr]
  · simp [hr]

def fiberCoord (r : Nat) : Nat :=
  if r < 256 then r / 16 else 16 + r % 16

theorem fiberCoord_lt (r : Nat) : fiberCoord r < 32 := by
  unfold fiberCoord
  split <;> omega

def fiberWord (code : Nat) : Nat :=
  sampledWord 512 (fun r => code.testBit (fiberCoord r))

structure FiberSamples where
  posIdx : Nat
  negIdx : Nat

def FiberSamples.index (s : FiberSamples) (j : Nat) : Nat :=
  if j < 16 then 16 * ((s.posIdx >>> (4*j)) % 16)
  else 256 + (s.negIdx >>> (4*(j-16))) % 16

def FiberSamples.code (s : FiberSamples) (w : Nat) : Nat :=
  sampledWord 32 (fun j => w.testBit (s.index j))

def FiberSamples.project (s : FiberSamples) (w : Nat) : Nat := fiberWord (s.code w)

theorem FiberSamples.project_bit (s : FiberSamples) (w r : Nat) :
    (s.project w).testBit r = (decide (r < 512) && w.testBit (s.index (fiberCoord r))) := by
  simp only [project, fiberWord, code, sampledWord_bit, decide_eq_true (fiberCoord_lt r), Bool.true_and]

theorem FiberSamples.hom (s : FiberSamples) : Restriction s.project := by
  have valid (r : Nat) : s.index (fiberCoord r) < 2*P := by
    change s.index (fiberCoord r) < 512
    unfold index
    split <;> omega
  have inGoal (r : Nat) : s.index (fiberCoord r) < P ↔ r < 256 := by
    change s.index (fiberCoord r) < 256 ↔ r < 256
    unfold index fiberCoord
    split_ifs <;> omega
  have bounded {w r : Nat} (hr : 2*P ≤ r) : (s.project w).testBit r = false := by
    change 512 ≤ r at hr
    simp [project_bit, Nat.not_lt_of_ge hr]
  refine ⟨?_,fun _ => land_M2 (fun _ => bounded),fun _ => lor_M2 (fun _ => bounded),?_,?_,?_⟩
  · apply Nat.eq_of_testBit_eq; intro r
    simp only [project_bit, testBit_M60]
    by_cases hr : r < 256
    · have hr' : r < 512 := by omega
      simp [hr', (inGoal r).mpr hr, show r < P from hr]
    · simp [mt (inGoal r).mp hr, show ¬r < P from hr]
  · intro a b; apply Nat.eq_of_testBit_eq; intro r
    simp only [project_bit, Nat.testBit_and]
    cases decide (r < 512) <;> simp
  · intro a b; apply Nat.eq_of_testBit_eq; intro r
    simp only [project_bit, Nat.testBit_or]
    cases decide (r < 512) <;> simp
  · intro a; apply Nat.eq_of_testBit_eq; intro r
    simp only [project_bit, Nat.testBit_xor, testBit_M2, decide_eq_true (valid r)]
    change _ = (decide (r < 512) ^^ _)
    cases decide (r < 512) <;> simp

theorem fiberWord_zero : fiberWord 0 = 0 := by
  apply Nat.eq_of_testBit_eq; intro r
  simp [fiberWord, sampledWord_bit]

theorem fiberWord_ones : fiberWord (2^32-1) = M2 := by
  apply Nat.eq_of_testBit_eq; intro r
  simp only [fiberWord, sampledWord_bit, Nat.testBit_two_pow_sub_one,
    decide_eq_true (fiberCoord_lt r), Bool.and_true, testBit_M2]
  rfl

def fiberChecked (stock : List Nat) (cap : Nat) : Bool :=
  let wires := stock.map fiberWord
  decide wires.Nodup && wires.sublists.all (fun l => !viable cap l || !nopt cap l)

theorem fiberChecked_sound {stock : List Nat} {cap : Nat} (ok : fiberChecked stock cap = true) :
    ¬build bopP uopP M60 cap (stock.map fiberWord).toFinset := by
  intro h
  obtain ⟨s,sub,hl⟩ := compress h
  let ws := (stock.map fiberWord).filter (fun w => decide (w ∈ s))
  have hs : ws.toFinset = s := by
    ext x
    simp only [ws, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    exact ⟨And.right, fun hx => ⟨List.mem_toFinset.mp (sub hx),hx⟩⟩
  have hn : ws.Nodup := (of_decide_eq_true (Bool.and_eq_true_iff.mp ok).1).filter _
  have hr : live bopP uopP M60 cap ws.toFinset := hs ▸ hl
  have hrow := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 ws (List.mem_sublists.mpr List.filter_sublist)
  simp [live_viable hn hr, nopt_complete _ _ hn hr] at hrow

def fiberDead (code : Nat) : Bool := (code == 0) || (code == 2^32-1)

theorem fiberDead_sound {code : Nat} (h : fiberDead code = true) : Dead (fiberWord code) := by
  rcases Bool.or_eq_true_iff.mp h with h | h
  · have eq : code = 0 := Nat.beq_eq.mp h
    rw [eq]; exact Or.inl fiberWord_zero
  · have eq : code = 2^32-1 := Nat.beq_eq.mp h
    rw [eq]; exact Or.inr fiberWord_ones

def fiberUse (s : FiberSamples) (stock : List Nat) (cap k : Nat) (ws : List Nat) : Bool :=
  let codes := ws.map s.code
  codes.all (fun c => fiberDead c || stock.contains c) && (k - (codes.filter fiberDead).length ≤ cap)

theorem fiberUse_sound {s : FiberSamples} {stock : List Nat} {cap k : Nat} {ws : List Nat}
    (h : fiberChecked stock cap = true) (hn : ws.Nodup) (hu : fiberUse s stock cap k ws = true)
    (hl : live bopP uopP M60 k ws.toFinset) : False := by
  have bits := Bool.and_eq_true_iff.mp hu
  obtain ⟨j,hj,hb⟩ := restrict_live s.hom hl
  have sub : pool s.project ws.toFinset ⊆ (stock.map fiberWord).toFinset := by
    intro x hx
    obtain ⟨hm,hd⟩ := Finset.mem_filter.mp hx
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hm
    have inCodes : s.code w ∈ ws.map s.code := List.mem_map.mpr ⟨w, List.mem_toFinset.mp hw, rfl⟩
    have one := List.all_eq_true.mp bits.1 _ inCodes
    rcases Bool.or_eq_true_iff.mp one with dead | known
    · exact False.elim (hd (fiberDead_sound dead))
    · exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨s.code w,List.contains_iff_mem.mp known,rfl⟩)
  have lostBound :
      (((ws.map s.code).filter fiberDead).length) ≤ lost s.project ws.toFinset := by
    let used := ws.filter (fun w => fiberDead (s.code w))
    have key : ((ws.map s.code).filter fiberDead).length = used.length := by
      simp [used, List.filter_map, Function.comp_def]
    rw [key, ← List.toFinset_card_of_nodup (hn.filter _)]
    apply Finset.card_le_card
    intro w hw
    have hmem := List.mem_filter.mp (List.mem_toFinset.mp hw)
    exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hmem.1, fiberDead_sound hmem.2⟩
  have capOK := of_decide_eq_true bits.2
  exact (fiberChecked_sound h) (build_mono (build_sub sub hb) (by omega))

end PEqualNP.Outside.V_meta_123686__k12

namespace PEqualNP.Outside.V_meta_123686__k12

def nibbleFactor : Nat → Nat
  | 0 => 0
  | n+1 => 1+16*nibbleFactor n

def readHalf (atBit : Nat → Bool) : Nat → Nat → Nat
  | 0, _ => 0
  | n+1, inds =>
    (atBit (inds % 16)).toNat + 2*readHalf atBit n (inds >>> 4)

theorem readHalf_repeat (atBit : Nat → Bool) (x : Nat) (hx : x < 16) (n : Nat) :
    readHalf atBit n (x*nibbleFactor n) = if atBit x then 2^n-1 else 0 := by
  induction n with
  | zero => simp [readHalf]
  | succ n ih =>
    have eq : x*nibbleFactor (n+1) = x+16*(x*nibbleFactor n) := by
      rw [nibbleFactor]; ring
    have lo : (x+16*(x*nibbleFactor n)) % 16 = x := by omega
    have hi : (x+16*(x*nibbleFactor n)) >>> 4 = x*nibbleFactor n := by
      rw [Nat.shiftRight_eq_div_pow]; omega
    rw [readHalf, eq, lo, hi, ih]
    have hp := Nat.two_pow_pos n
    cases h : atBit x <;> simp [Nat.pow_succ]
    omega

def readHalfFast (atBit : Nat → Bool) : Nat → Nat → Nat
  | 0, _ => 0
  | n+1, inds =>
    let x := inds % 16
    let tail := inds >>> 4
    bif tail == x * nibbleFactor n then
      bif atBit x then 2^(n+1)-1 else 0
    else (atBit x).toNat + 2*readHalfFast atBit n tail

theorem readHalfFast_eq (atBit : Nat → Bool) (n inds : Nat) :
    readHalfFast atBit n inds = readHalf atBit n inds := by
  induction n generalizing inds with
  | zero => rfl
  | succ n ih =>
    rw [readHalfFast, readHalf]
    cases h : (inds >>> 4 == inds % 16*nibbleFactor n)
    · simp [ih]
    · simp only [Bool.cond_true]
      rw [beq_iff_eq.mp h, readHalf_repeat _ _ (Nat.mod_lt _ (by decide))]
      have hp := Nat.two_pow_pos n
      cases e : atBit (inds % 16) <;> simp [Nat.pow_succ]
      omega

theorem readHalf_eq_sampled (atBit : Nat → Bool) (n inds : Nat) :
    readHalf atBit n inds = sampledWord n (fun j => atBit ((inds >>> (4*j)) % 16)) := by
  induction n generalizing inds with
  | zero => simp [readHalf,sampledWord,enc]
  | succ n ih =>
    rw [readHalf, ih]
    simp only [sampledWord,List.range_succ_eq_map,List.map_cons,List.map_map,enc,Nat.mul_zero,Nat.shiftRight_zero]
    congr 3
    apply List.map_congr_left
    intro j _
    simp [Nat.shiftRight_add,Nat.mul_succ,Nat.add_comm]

def FiberSamples.fastCode (s : FiberSamples) (w : Nat) : Nat :=
  readHalfFast (fun j => w.testBit (16*j)) 16 s.posIdx |||
    ((readHalfFast (fun j => w.testBit (256+j)) 16 s.negIdx) <<< 16)

theorem FiberSamples.fastCode_eq (s : FiberSamples) (w : Nat) : s.fastCode w = s.code w := by
  simp only [fastCode,readHalfFast_eq,readHalf_eq_sampled]
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [Nat.testBit_or,Nat.testBit_shiftLeft,code,sampledWord_bit]
  by_cases h : j < 16
  · have bound : j < 32 := by omega
    simp [index,h,bound,show ¬16 ≤ j by omega]
  · have lower : 16 ≤ j := by omega
    have limit : (j-16 < 16) ↔ j < 32 := by omega
    simp [index,h,lower,limit]

def fastFiberUse (s : FiberSamples) (stock : List Nat) (cap k : Nat) (ws : List Nat) : Bool :=
  let codes := ws.map s.fastCode
  codes.all (fun c => fiberDead c || stock.contains c) && (k - (codes.filter fiberDead).length ≤ cap)

theorem fastFiberUse_eq (s : FiberSamples) (stock : List Nat) (cap k : Nat) (ws : List Nat) :
    fastFiberUse s stock cap k ws = fiberUse s stock cap k ws := by
  simp only [fastFiberUse,fiberUse,show s.fastCode = s.code from funext (s.fastCode_eq)]

end PEqualNP.Outside.V_meta_123686__k12

namespace PEqualNP.Outside.V_meta_123686__k12

structure MinorBank where
  factCount : Nat
  fact : Nat → Nat
  feature : Nat → Nat

def MinorBank.valid (b : MinorBank) : Prop := ∀ i < b.factCount, fourChecked (b.fact i) 3 = true

def MinorBank.test (m : MinorBank) (k number : Nat) (ws : List Nat) : Bool :=
  let record := m.feature number
  let index := record >>> 16
  decide (index < m.factCount) &&
    useFour (m.fact index) k (samplePositions record) ws

theorem MinorBank.test_false {m : MinorBank} (valid : m.valid) {k number : Nat} {ws : List Nat}
    (nd : ws.Nodup) (ok : m.test k number ws = true) :
    ¬live bopP uopP M60 k ws.toFinset := by
  obtain ⟨hi, h⟩ := Bool.and_eq_true_iff.mp ok
  exact useFour_sound (samplePositions_valid _) nd (valid _ (of_decide_eq_true hi)) h

end PEqualNP.Outside.V_meta_123686__k12

namespace PEqualNP.Outside.V_meta_123686__k12

structure LocalBank where
  minor : MinorBank
  fiberCount : Nat
  stock : Nat → List Nat
  cap : Nat → Nat
  cutId : Nat → Nat
  posIdx : Nat → Nat
  negIdx : Nat → Nat

def LocalBank.valid (b : LocalBank) : Prop :=
  b.minor.valid ∧ ∀ i < b.fiberCount, fiberChecked (b.stock i) (b.cap i) = true

def LocalBank.test (b : LocalBank) (k n : Nat) (ws : List Nat) : Bool :=
  bif n.testBit 0 then b.minor.test k (n >>> 1) ws else
    let loc := n >>> 1
    let f := b.cutId loc
    decide (f < b.fiberCount) &&
      fiberUse ⟨b.posIdx loc, b.negIdx loc⟩ (b.stock f) (b.cap f) k ws

theorem LocalBank.test_false {b : LocalBank} (v : b.valid) {k n : Nat} {ws : List Nat}
    (nd : ws.Nodup) (ok : b.test k n ws = true) : ¬live bopP uopP M60 k ws.toFinset := by
  intro live
  cases tag : n.testBit 0
  · simp only [test, tag, Bool.cond_false, Bool.and_eq_true, decide_eq_true_eq] at ok
    exact fiberUse_sound (v.2 _ ok.1) nd ok.2 live
  · simp only [test, tag, Bool.cond_true] at ok
    exact b.minor.test_false v.1 nd ok live

def OrbitBank.deepCovers (b : OrbitBank) (m : LocalBank) (k : Nat)
    (links : List Nat) (ws : List Nat) : Bool :=
  (ws.length == k+1 && !gridOK ws) ||
   (let key := stateHash ws
    links.any (fun e =>
      (e % 4096 == key) &&
        (bif e.testBit 12 then m.test k (e >>> 13) ws else
          let p := (e >>> 13) % 16
          let i := e >>> 17
          decide (p < b.perms) && decide (i < b.count k) &&
            sameWords ws (b.expected k i p))))

def OrbitBank.deepNode (b : OrbitBank) (m : LocalBank) (k i : Nat) : Bool :=
  let ws := b.vertex k i
  (b.ids k i).all (fun w => decide (w < b.words)) && decide ws.Nodup &&
    match k with
    | 0 | 1 => !nopt k ws
    | t+2 => !stepF (t+1) (fun c => !b.deepCovers m (t+1) (b.links k i) c) ws

theorem OrbitBank.deep_bounds {b : OrbitBank} {m : LocalBank} {k i : Nat} (ok : b.deepNode m k i = true) :
    (b.ids k i).all (fun w => decide (w < b.words)) = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).1

theorem OrbitBank.deepCovers_false {b : OrbitBank} {m : LocalBank} (valid : b.valid) (mvalid : m.valid)
    {k : Nat} (bounds : ∀ i < b.count k, (b.ids k i).all (fun w => decide (w < b.words)) = true)
    (prev : ∀ i < b.count k, ¬live bopP uopP M60 k (b.vertex k i).toFinset)
    {es : List Nat} {c : List Nat} (nd : c.Nodup) (ok : b.deepCovers m k es c = true) :
    ¬live bopP uopP M60 k c.toFinset := by
  intro hl
  simp only [deepCovers, Bool.or_eq_true] at ok
  rcases ok with cut | edge
  · obtain ⟨sz, hk⟩ := Bool.and_eq_true_iff.mp cut
    have closed := gridOK_tight c nd hl ((List.toFinset_card_of_nodup nd).trans (beq_iff_eq.mp sz))
    simp [closed] at hk
  · obtain ⟨e, _, hx⟩ := List.any_eq_true.mp edge
    have route := (Bool.and_eq_true_iff.mp hx).2
    cases flag : e.testBit 12
    · simp only [flag, Bool.cond_false, Bool.and_eq_true, decide_eq_true_eq] at route
      obtain ⟨⟨hp,hi⟩,he⟩ := route
      exact prev _ hi (b.reflect valid hp (bounds _ hi) he hl)
    · simp only [flag, Bool.cond_true] at route
      exact m.test_false mvalid nd route hl

theorem OrbitBank.deepRefuted {b : OrbitBank} {m : LocalBank} (valid : b.valid) (mv : m.valid)
    (all : ∀ k i, i < b.count k → b.deepNode m k i = true) :
    ∀ k i, i < b.count k → ¬live bopP uopP M60 k (b.vertex k i).toFinset := by
  intro k
  induction k with
  | zero =>
    intro i hi hl
    obtain ⟨h1,h2⟩ := Bool.and_eq_true_iff.mp (all 0 i hi)
    have nd := of_decide_eq_true (Bool.and_eq_true_iff.mp h1).2
    simp [nopt_complete 0 _ nd hl] at h2
  | succ k ih =>
    intro i hi hl
    obtain ⟨h1,h2⟩ := Bool.and_eq_true_iff.mp (all (k+1) i hi)
    have nd := of_decide_eq_true (Bool.and_eq_true_iff.mp h1).2
    cases k with
    | zero =>
      simp [nopt_complete 1 _ nd hl] at h2
    | succ t =>
      change !stepF (t+1) _ _ = true at h2
      rw [stepF_eq] at h2
      by_cases hg : b.vertex (t+2) i = [M60]
      · simp [hg] at h2
      · obtain ⟨c,hc,hnd,hlc⟩ := step_kidsL nd hl hg
        have covered : b.deepCovers m (t+1) (b.links (t+2) i) c = true := by
          by_contra! fail
          have hbad : (kidsL (t+1) (b.vertex (t+2) i)).any
              (fun c => !b.deepCovers m (t+1) (b.links (t+2) i) c) = true :=
            List.any_eq_true.mpr ⟨c,hc,by simp [fail]⟩
          simp [hbad] at h2
        exact b.deepCovers_false valid mv (fun j hj => deep_bounds (all _ j hj)) ih hnd covered hlc

def OrbitBank.deepRoots (b : OrbitBank) (m : LocalBank) (k : Nat) (stock links : List Nat) : Bool :=
  decide stock.Nodup &&
    stock.sublists.all (fun ws => !viable k ws || b.deepCovers m k links ws)

theorem OrbitBank.noDeepBuild {b : OrbitBank} {m : LocalBank} (valid : b.valid) (mv : m.valid)
    (checked : ∀ k i, i < b.count k → b.deepNode m k i = true) {k : Nat} {stock links : List Nat}
    (ok : b.deepRoots m k stock links = true) :
    ¬build bopP uopP M60 k stock.toFinset := by
  intro run
  obtain ⟨S, sub, h⟩ := compress run
  let ws := stock.filter (fun x => decide (x ∈ S))
  have he : ws.toFinset = S := by
    ext x
    simp only [ws, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    exact ⟨And.right, fun hx => ⟨List.mem_toFinset.mp (sub hx),hx⟩⟩
  obtain ⟨nd, all⟩ := Bool.and_eq_true_iff.mp ok
  have hn : ws.Nodup := (of_decide_eq_true nd).filter _
  have hl : live bopP uopP M60 k ws.toFinset := he ▸ h
  have row := List.all_eq_true.mp all ws (List.mem_sublists.mpr List.filter_sublist)
  simp only [live_viable hn hl, Bool.not_true, Bool.false_or] at row
  exact b.deepCovers_false valid mv (fun i hi => deep_bounds (checked k i hi)) (b.deepRefuted valid mv checked k) hn row hl

end PEqualNP.Outside.V_meta_123686__k12

namespace PEqualNP.Outside.V_meta_123686__k12

def maskUnion : List CellTerm → Nat
  | [] => 0
  | (_,w) :: ts => w ||| maskUnion ts

def masksSeparate : List CellTerm → Bool
  | [] => true
  | (_,w) :: ts => (w &&& maskUnion ts == 0) && masksSeparate ts

def fastDisjoint (ts : List CellTerm) : Bool :=
  (maskUnion ts == M2) && masksSeparate ts &&
    ts.all (fun t => decide (t.1 < 2 * P) && (t.2 &&& M2 == t.2))

theorem cellsAt_size {ts : List CellTerm} (sep : masksSeparate ts = true) (i : Nat) :
    (cellsAt ts i).length = ((maskUnion ts).testBit i).toNat := by
  induction ts with
  | nil => simp [cellsAt,maskUnion]
  | cons term ts ih =>
    obtain ⟨p,w⟩ := term
    obtain ⟨dis,valid⟩ := Bool.and_eq_true_iff.mp sep
    have e := congrArg (fun x : Nat => x.testBit i) (beq_iff_eq.mp dis)
    change (w &&& maskUnion ts).testBit i = (0 : Nat).testBit i at e
    rw [Nat.testBit_and] at e
    have htail := ih valid
    simp only [cellsAt,List.length_map] at htail ⊢
    simp only [maskUnion,Nat.testBit_or]
    cases h : w.testBit i <;> cases h' : (maskUnion ts).testBit i <;> simp_all <;> assumption

theorem fastDisjoint_sound {ts : List CellTerm} (h : fastDisjoint ts = true) : disjointCells ts = true := by
  obtain ⟨parts,bound⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨full,sep⟩ := Bool.and_eq_true_iff.mp parts
  refine Bool.and_eq_true_iff.mpr ⟨List.all_eq_true.mpr ?_,bound⟩
  intro i hi
  have size := cellsAt_size sep i
  rw [beq_iff_eq.mp full,testBit_M2,decide_eq_true (List.mem_range.mp hi)] at size
  unfold sourceAt
  cases hlist : cellsAt ts i with
  | nil => simp [hlist] at size
  | cons a as =>
    cases as with
    | nil => simp
    | cons b bs => simp [hlist] at size

def OrbitBank.quickPerm (b : OrbitBank) (p : Nat) : Bool :=
  decide (b.back p < b.perms) && fastDisjoint (b.terms p) &&
    (actTerms (b.terms p) M60 == M60) &&
    (List.range b.words).all (fun w =>
      decide (b.image p w < b.words) &&
      (actTerms (b.terms p) (b.word w) == b.word (b.image p w)) &&
      (b.image (b.back p) (b.image p w) == w))

theorem OrbitBank.quickPerm_valid {b : OrbitBank} (v : ∀ p < b.perms, b.quickPerm p = true) : b.valid := by
  intro p hp
  have one := v p hp
  simp only [quickPerm,Bool.and_eq_true,List.all_eq_true,List.mem_range,decide_eq_true_eq,beq_iff_eq] at one
  obtain ⟨⟨⟨back,sep⟩,goal⟩,actions⟩ := one
  have inv := v (b.back p) back
  simp only [quickPerm,Bool.and_eq_true,List.all_eq_true,List.mem_range,decide_eq_true_eq,beq_iff_eq] at inv
  simp only [validPerm,Bool.and_eq_true,List.all_eq_true,List.mem_range,decide_eq_true_eq,beq_iff_eq]
  refine ⟨⟨⟨back,fastDisjoint_sound sep⟩,goal⟩,?_⟩
  intro w hw
  obtain ⟨⟨hi,hw'⟩,back'⟩ := actions w hw
  exact ⟨hw', (inv.2 _ hi).1.2.trans (congrArg b.word back')⟩

end PEqualNP.Outside.V_meta_123686__k12

namespace PEqualNP.Outside.V_meta_123686__k12

def multiFactStock (i : Nat) : Nat :=
  let limb : Nat := match i / 24 with
    | 0 => 0x3fff00005fff5fffe0004000200010001000000001fffdfffafffcfffe7ffe00008000bfffc00000000fffcfffd7ffd000180014000800040004000000007fff0003bfff000040005fff200010005000000003fffbfff5fffa0004000200040000800180000000000000000fffefffd7ffe7fff8000bfff800000000fffcfffd000180018000800100003fffe000000007ffeffffbfff0000dfff800020002fffd000000003fffbfffdfff9fffafffc000300010002000000001fff9fffafffc00020001000180008000800000000fffe00047ffe7ffe8000ffff800040006000000007fff7fffbfff80011fff9fffefffcfffd000000003fffbfff9fffdfffafffcfffd00017fff800000001fffa0008fffcfffd7ffe000100008000c00000000fffe00037ffe7ffe8000ffff800040008000000007fff00013fff00009fff800020002ffff000000003fffbffe5fffc0000fffc000700008002800000001fffdfffcfffd00047ffe7fff80004001000000000fffeffff7ffe00023fff000080003fffc000000007ffe00023fff000040005fffa00020003000000003fff3ffe5fff8000c000200070000fffe000000001fff9fffafff800020003000200000000c00000000fffe00037ffe7ffebfff0000c00040008000000007ffe7ffe8000ffffc000400080001ffff
    | 1 => 0x3fff3fff4000600060002fffd00010001800000001fff9fff20003fffd0001000380004001800000000fffcffff00017ffd00004001800020008000000007fff7fff3fff3fff40005fffe0002fffd000000003fff80009fff9fffefffbffff7ffd0001000000001fff9fff2fffa00050002000200004001c00000000fffcfffd7ffd000180018000800040004000000007fffffffbfff3fff5fff8000600020003000000003fff3ffe40007fffe0002000500008002800000001fff8000efff8fff90002fffd00008001800000000ffffffff7fff7fff3fff3fffc0007fffc000000007fff00033fff000140004000e0000fff9000000003fff3fff5fff800060002000400010001800000001fffdfffafffc00030001800200004000c00000000fffc00070001000300007fff00001fff2000000007fff000280007fffc0003fffc0000fff9000000003fff3ffe5fff800080002000700008003000000001fffa0004fffa00027ffc000080013fffc00000000fffe00047ffe7ffe8000c000800040006000000007ffe7fff3fff000040005fffe0002fffd000000003fff8000dfffbfffefffcfffd00010002000000001fffdfffefffdffff7ffe00008000bfff400000000fffd00047ffe7ffe8000ffffc00040006000000007fff0001bfff7fffdfff9fffa00020003
    | 2 => 0x3fffffffdfff9fffa0002fffb00008004000000001fff9fff2fffc00050001000380007ffec00000000fffefffd7ffe7ffcbfff0001c0005fffc000000007fff7ffcbfff000040004000e00010005000000003fff80011fffc0006fffcffff7ffe7ffe800000001fff1fffe0006fffe000280020000c001000000000fffe00077ffe7ffc80008001400040008000000007fff00023fff8000dfff9fffafffc0003000000003fff80019fff9fff2fffc000600010003800000001fffdfff2fffdfffd7ffe000380007fff800000000fffcfffd0001ffff8000bfffc0005fffa000000007fff7fffbfff3fff9fff7fffc0000fffd000000003fff3fffdfff5fffcfff900047ffc0001000000001fff9fffa0003ffff00017ffd80004001c00000000fffefffe7ffe7fff3fff3fff40005fffe000000007ffd7fff3ffe40011fff000020004ffff000000003fff80011fff9fffafffa000300030001000000001fffdffe2fffe00070000800680000002400000000fffefff97ffe00038000800180003fff8000000007fff7fffbfff3fff40007fffc0002fffe000000003fffbfff5fffa00040003000400008001800000001fffdfffafffcfffe7ffe7ffe8000bfffc00000000000000007fff7ffebfff3fffc0005fffc000000007ffc7ffebffd0000c000c00080005fffe
    | 3 => 0x3fff3fff5fff400060004000200010001000000001fffc0008fffdffff7ffe7ffe80008000c00000000fffdfffe7ffe00008000bfff40003fffe000000007fff00013fff40011fff9fffa00000003000000003fff3fff5fff400060006000200028002000000001fffdfffafff800030003800200010000800000000fffc00077ffc7ffc8001bffe8000c000a000000007fff7ffebfff4000c000600080001fffe000000003fff80011fff9fffa000200070000fffd800000001fffc000afffcfff90001800180008000c00000000fffa00037ffc7ffe8001ffffc00080006000000007fff80003fff4001dfff9fff200020005000000003fff80015fff9fff2fffc000600010003800000001fff40008fff0fffd000600018001bfffc00000000fff9fffe7ffc7ffebffd0000c00140008000000007fff00013fff40009fff000020004ffff000000003fffbfffdfff80004fffc000100010001000000001fff80002fff9ffff7ffc7fff8000bfffc00000000fffefff97fff0002bfff0001c0004000c000000007ffe7ffe80008000c0003fffa00010003000000003fff3ffe5fff8000e0003000500017ffd000000001fff9fffa000200040001000180007fffc00000000fffefff10000fffd80004003400000012000000007ffe7ffe8000bffec0003fffe00010008
    | 4 => 0x3fffffffdfffc0006fffc000100017ffe800000001fff9fff2fffc00070001000280008001000000000fffe00037ffc7ffe80010000800060004000000007ffe7ffcbfff000180007ffe400020007000000003fff3ffe5fff0000c0005000400010003800000001fff000020006fffd0003000180014000c00000000fffcfffd7ffd000180018000800020004000000007ffc7fffbffd00009ffcdfffe00070002000000003fffbffe5fffbfffcfffc000700008002800000001fff800020003ffff00017ffe80008000c00000000fffcfffd000180040000bffec0002000e000000007fff7ffcbffe0001c0008000c00030004000000003fff3fff40004000e000200030000fffd800000001fff40004fff0fffd0006000180024001000000000fffefffc7ffe7ffdbfff000040005fffa00000000000000003fffbfff5fff9fffe0002fffe000000003fff3fff5fff800060002000200008001000000001fff9fffafffc00037ffd00018001bfff800000000fffeffff7ffe80013fff000100003fffc000000007ffe7ffe8000c001c0005fff600010007000000003fff8000dfffbfffefffc000100007ffe800000001fff9fffafffb00030002800100008000800000000fffcfffd00017ffd8000400200002000e000000007fff7ffebfff3fffdfff8000600010003
    | 5 => 0x3fff3fffdfff20004fff800017ffb0001000000001fff9fff2fff8000700037fff0000bfff400000000fffffff77fff7ffcbfff8001c0003ffea000000007fffffffbfff3fff40005fff600010008000000003ffe80019fff3fff8fff8fff900020003800000001fff8000cfffa00067ffc7ffc80010001c00000000fffefffd7ffe7ffcbfff000180004000e000000007ffd80013ffe00004000dfffa00050003000000003fffbffe5fff2000a0005000300010004000000001fffbfff0fffcfff90001000380007ffd400000000fffcfff97ffe00030000bfff40004000e000000007fff0001bfff4000dfff800020002fffd000000003fff3fff5fff40008000200070000fffd800000001fffdfff2fffd00107ffe000380007ffd400000000fffefffe7ffeffff3fff000040005fffe000000007fff7ffcbfff8001c0003ffea0001000e000000003fff8000dfffbfffefffcffff7ffe7ffe800000001fffdfff2fffd00070001800300008001800000000fffefffd7ffeffffbfff0000c00020008000000007fffffffbfff80011fff9fffafffc0003000000003fff80019fff9fffcfffcfff90001000380000000000000000fffeffff7ffeffffbfff0000400000000000000007fffffffbfffbfff5fffc0006000000007fff7ffebfff3fff40007fffe0002ffff
    | 6 => 0x7ff87ffebffa0000c002a00100014000400017ffd3fff7fffdfff9fff2fffc00070001000280007fff1ffc1fffaffc400020015000180040000c00100004fff500107ff77ffbbff83ffe40020000a000800047ffa00033ffc3ffe40017ffe400080007000300063ffcc0021ffe1fffa000cfffb0005000400008001dffc8000cffe0fff1000c000480040001c00040014fff600047ff07ffebff70000800200006000800027ff07ffcbff1000180030000e0013fff200030005800000001fff8000efff8fff9000300028000bfff800000000fff900047ffc7ffc80010001c0004000c000000007ffc7ffc8001bfff40008000e00020006000000003fff3fff4000600080002fffb00008003800000001fffbfffefffcfffd7ffe000180008000c00000000fffcfff97ffd00028001800100002000e000000007fff7ffcbfff7fffdfff8000a00010005000000003fff80011fff9fffafffc000300017ffd800000001fff9fff2fffc00060001000380008001400000000fff8fffd0003000180017fff400080006000000007ffe7ff88000800240003ffe60001000d000000003fff3fff5ffe40006000d000400040001000000001fff80006fff8fffd000300020000bffec00000000fffe00077ffe00008000bffe40003ffea000000007fff00043fff3ffe5fff8000e00020005
    | 7 => 0x7ff600033ff83ffe40027ffe40010000700050005bfffffffdfff1fff2fff400050002fffe00008001dffe1fffaffed00107ff480063ffa0000c000dffe8fff800037ff87ffe80028000800100006000400027ff87ffcbff980041ffc8000c000bfff200040003bffe0001dffc1fff200140004000a0001000080019ffebfff8ffee00077fe07ffc800c0001400100008000000007fffffffbffe8000dfff1fffa000400037ff07ffe80070001000240010001000030005fffdbfff3fffdffc1fffa00180008000800018003bffedffe1fff2000c0008000400028001bffe40008000efffcfffe7ff87ffcbffa0001c0015fff4000400067ffe7ffcbfff000180007fff80002000700010002bffc00011ffe00002000a000700047ffc800100015fff8000effe600077ff07ffc80060001400200008fffa00047ffc7ffd3ffc3ffe40018000a000100077ff87ff8bff9000300037fff00012000700040006bffe3ffc5ffe0001a000e000c0002fff3800040061fff1fffa000600040002fffd00010000c0004000efff200067ff07ffc80060000c0020000a000400047ff87ffcbffb00019ffd0000effe0000500017ffd3ffebfff1ffd00016ffe4fff47ff07ff8800400035fff40010fff0fff97ff400033ffa000140008000efffefffe7ffc7ffcbffe000180008000e0003fffa
    | 8 => 0x7ffb00033ffc3ffe40010000a0004000400020001bfff40039fff0000affe0fff900097ffa00010001dfff1fff2ffe00007000b80080005000180005ffe4fff8fff97ff000038005800380028000c0003fff47ffeffffbffc0000dffc1fffa000efffb000480043ff03ffe5ff60000a004800040013000400010001dffc1ffe2ffdafffc7fec000180040003400080008fff0fff47ff07ff8bff6000240048000e0002000d7ff07ff8bfe58003dff20001a0048000c000afff93fffbffd9fff20020fff800057ff87ffc80010001dfff9fff2fff300107ff97ffb3ffc800140010000efffc00077ffc80083ffe00015ffe1fff20006fff67fff00013ffe80009ffe80004fff0000100047fffbffe0001dffe0000affe0fff900057ffd000100019fffdfffcfffcfffd7ffe00008000bfffc0005fffafffd00087ffc7ffcbff80001800220008000600077ffeffffbff83ffe5ffa0000a0008000700037ffdbffd80021ffe1fff2ffe400060009000200020001dfffc001efffcfff17ffd00048001800200002001affe0fff17feb7ffe000b7fffc0020001a000800047fff7ffb3ffd40041ffe1fff2000bfffc00040003bff83ffe5ffa0000e00280006000b7ff9000140031fff40010ffe0fff97fec000180040001400080008fffe00037ff87ffe800300010001000040005fffe
    | 9 => 0x3ffe3ffe5ffe80010fff4000500050003bfff8002dffc1ffe2ffd5fff800080006800200011fff1ffe2ffe6000d000a7ffe00040002c000c0012fff0fff97ff7fffebff200014001bfff4000600077fff7ffcbffc3ffc5ffd0001effc0000d00027ff93fffbffd5fff0000affe0fff9000a00040001bffddfff1fffaffe00004000b80040005bffec000a000cfffcfff67ffe7ff880008007c0004001a0001ffe97ffefffebfff3ffe40004001e000200050000fffabfff80019fff9fff2fffc00060001800380007ffe5fffbfffcfffc00077ffc7ffc8000800180003fff4fffc000e7ff07ff8bff60002400240020001000077fff00013ffc3fff4001bfffe00080003000200013ffe3ffc5ffebfff8fff4000e7ffa000480028003dff980006ffc0fffd00188004000c0000c0055fff4ffc0fffd001c0002000c0000c0059fff4000a00077ffc7ffcbffd00041ffe8000efff0000500017ff9bfffbffd5ffd8000cffe900107ff07ffc80040001dffc1ffe2ffd6fffc000c000800053ffcc0020001afff800047ff07ffe8005400200022000e0006fffb7ff87ffebffa00010001e0010000a000700027ffdbffc3fff5ffd7fffe000efffb000600018000c0021fff1fff2fff7fffd0003000780010001c0007ffecfff0fff97ff5000700033ffdc000600200002000d
    | 10 => 0x7ff87ff8bffa00034002c000e0014000c00010003bffe0001dffe0000affeafffa7ff07ffc800100019fff1fff2fff100087ff80003bff93ffe8000c000affe0fff17fc800068012000300018001e0006fff77ff87ffebffc3ffc5ffd0001e000c000a00017ff93fff3ffedfff00008fff000037ff07ffe8003bffedfff1fff2fff40010000200078001000140005ffeafff8fff97ffa00043ffd000140014000e000a00037ff07ffcbff40001c003c000a001cfffa000c80023ffd0001dffe5fff4ffe0fff900080002800200011ffec0006fff0fffd0006ffff00030001000100006fffefff57ff80002bff03ffe400580010000800077ff87ffcbff8800180018000e0009fff2000180063ffeffffdffec0006fff0fffd0006ffff00020000dfffbfffafff600057ff87ffc80027ffec0010000afffefffd7ff87ffcbff88001c0018000a000afffa7ff57ffebff83ffe5ffa0000e001e0005000e7ffd3ffc3ffe5ffdffffaffc30006000600038002bffe5fffffff6fffcfff17ffc000680008002c0003ffe6fff8fffe7ff87ff8bff800034001800160002fff37fff7ffebffe3ffe5ffc0000e001600060002fffe3ffe0000dffc1fffa0015000800037ffe00014001dfffdffeafffcfff97ffe00030000bffc80004000efffcfffd7ffdffffbffe8000c000c000400010002
    | 11 => 0x7ff87ff8bffa0003dff85fffc000c000a00017ff93fffbffd9ffe8000cfff0fff900057ff900020001dfff0001afff0fff100037ff580010002c0005ffd0ffecfff87ff400033ff83ffe40020000e0006fff47fe07ffebfee0000c006800080026fffd00100001bffe00035ffe1ffe20006000f0002fff1800080071fff9ffe2fffbfffd7ffd000480008001c0003fffcfff5ffff7fe07ffebfee0000c004dfffa002000037ffe7ffebffe40008000a000600020003000100013fff7ffd9fff9fff2fffc00070001000300007ffd1ffc1fff2ffd80003000b7ffe80040001400080008ffe0fff97fee0002800a8001c002000080009fffa7fff00063ffe3ffc9ffe1ffe2ffe0000b00060006bff20001dff81fff200340008001800028008bffc9ff81fff2ffa0000700197ff900070001800120018fff8fff17ff300078004400380009ffc40001001c7ffc7ffcbffdffff5ffc2000c000600070002fffd3fffbffe5fff9ffe2fff0000d000500058000bffe9fffbffeefffc00057ffc7ffc8000fffdc0004000efffe00077ffdfffbbffe3ffe40008000e0001fff57ffefffebffe0001dffc1fff20011000e00037ffabfff00015fff1fff20005fffc0001ffff80008001dfffdfff2fff10005000480018001000100004000cfffa00077ff87ffcbff84001c0018000a00020004
    | 12 => 0x3ffc3ffe5ff80000e002c0006000600028002bffe5ffe1ffe2ffe8000c7fe17fffbff00002c0018001affe0fff17fe40006000dbff900068001e0010000d7ffe000bbffe3ff85ffedff8c0006001900008014bff03fff5ff69fff6ffaa00077fd00001800600011fff8003afff8ffe17ff8ffed80018004c0003ff86fffe000c7ffc7ff8bff80002c0028001c0004000d7ff07ffcbff50001dff20000a0046fffc000c00023fff3ffc5fff6001a0006000c0001000200007ffcdffc1ffc2ffd800190011000800057ff980028002effcc00077fe07ffc800e400380060000a0022fff47ff07ffcbff18001c0038001c001800050008fffa3ff83ffe40038000c0018fff200080003800180039fffa0038fff4000b7ff87ff88002000340005ffd0fffcfff17ffd7ffcbffe0002c0005ffe40002000d
    | _ => 0
  (limb >>> ((i % 24) * 165)) % 46768052394588893382517914646921056628989841375232

def multiFactCap (i : Nat) : Nat :=
  let limb : Nat := match i / 1365 with
    | 0 => 0x1b6db6d76d75d75daeb76dadb6dbaddaed75baeb6db6eb6dbb5d6db6eb6ed75b6ddb6baed6dbadd6c975b6edb5b75baed76db5b76b76bb6db6db6db6baddb5bb5dadb6db6ddadd6dbb5db4b65d6ddadb6cb6dbb592592c9adb35b2db6db65926b659b5d66b65b6c96d92d926b6d964b24964
    | _ => 0
  (limb >>> ((i % 1365) * 3)) % 8

def multiFourFact (i : Nat) : Nat :=
  let limb : Nat := match i / 292 with
    | 0 => 0x8c0228080c20284c0118040c10180c002a008a022006401180440030
    | _ => 0
  (limb >>> ((i % 292) * 14)) % 16384

def multiStock (i : Nat) : List Nat := decodeWireIds 33 5 (multiFactStock i)

end PEqualNP.Outside.V_meta_123686__k12

namespace PEqualNP.Outside.V_meta_123686__k12

def smallCode (i : Nat) : Nat :=
  let limb : Nat := match i / 128 with
    | 0 => 0x80006000800040008000300080002000800010007fffe00070003000700010006fffe0006fffd0006fffc0006fffb0006fffa0006fff90006fff80006fff60006fff50006fff40006fff30006ffea00060018000600120006000e0006000d0006000b0006000a000600080006000700060006000600040006000300060002000600010005fffd0005fffc0005fffb0005fff90005ffe60005ffe20005000b00050006000500050005000300050002000500010004fffe0004fffa0004fff10004ffe10004000e0004000c0004000a0004000600040005000400040004000300040002000400010003fffe0003fffd0003fffc0003fffb0003fff90003fff60003fff50003fff30003fff10003000f0003000b000300070003000600030005000300040003000300030002000300010002fffe0002fffd0002fffc0002fffa0002fff90002fff80002fff40002fff20002fff10002ffe70002001e0002001b0002000e0002000c0002000a0002000900020008000200070002000600020005000200040002000300020002000200010001fffe0001fffd0001fffc0001fffb0001fffa0001fff90001fff80001fff40001fff30001fff20001ffe80001ffc2000100280001001b000100170001000d0001000c000100070001000600010005000100040001000300010002000100010000fffc0000fff80000000800000002
    | 1 => 0xffb4fffaffb00004ffaa0006ffa00006ffa00002ff96000eff90000cff9000040048000b004800030046fffb0039000d003800030036ffe30034000e00340007003400030032fff1003100070030000400300002002dfffe002cfff9002c0007002c0005002afff9002a0006002a0002002800050026fffc00260007002400060022fff30022fff10022000f00200002001e0004001cfff9001c000d001c0005001c0003001bfff7001900030018fff10018000f0018000800180007001800060018000400180003001800020017000f001700070016fffc0016fffa0016fff10016000d00160006001600050015fff10015ffe5001500070014fffb0014fff2001400160014000d0014000b001400070014000500140003001400010013fff10012fff30012000f0012000700120006001200030011fff30011000d00110006001100030010000c0010000a00100006001000040010000300100002000f0007000efffa000e000b000dfffe000dfffd000dfff9000d0003000cfffa000cfff6000c000e000c000c000c000a000c0009000c0007000c0006000c0004000c0003000c0002000bfffb000bfffa000bfff1000afff9000afff8000afff1000a000e000a000a000a0007000a0006000a0003000a0002000a00010009fffa0009fff90009fff10009000b0009000700090003000900020008fffe0008fff80008000c
    | 2 => 0xfff8fffcfff8fff9fff8fff8fff8fff1fff8fff0fff8ffe0fff8000cfff8000afff80006fff80005fff80004fff80003fff80002fff80001fff80000fff7fffcfff6ffc5fff60007fff60005fff60004fff60003fff60002fff60001fff5fffefff5fffbfff5000ffff4000ffff4000dfff4000afff40008fff40007fff40006fff40005fff40004fff40002fff40001fff3000ffff30007fff2fff9fff2fff5fff20005fff20004fff20002fff1ffdafff10007fff10004fff0fffcfff0fff8fff0fff3fff0fff0fff0000cfff00006fff00004fff00003fff00002fff00000ffeffffcffeefff6ffee0006ffed000fffecfff7ffec0005ffebfffeffeafffcffeafff9ffea000dffe9000fffe9000bffe8000effe8000cffe8000bffe8000affe80006ffe80005ffe80004ffe80003ffe80002ffe6fffeffe6000fffe6000effe6000cffe60006ffe4fff9ffe4fff3ffe4000bffe40005ffe20006ffe20005ffe10006ffe10005ffe0fffcffe0fff8ffe0fff0ffe0ffe0ffe0000cffe0000affe00006ffe00005ffe00004ffe00003ffdc0004ffdc0001ffdafffbffd80018ffd80008ffd80002ffd6fffbffd5fff7ffd40006ffd00006ffd00004ffcc0006ffcc0002ffc8000bffc80006ffc80004ffc60006ffc40005ffc40001ffc30005ffc2fffeffc2fffdffc0fffcffc0fff8ffc0000cffc0000affc00006ffb80002
    | 3 => 0xfffffffefffffffafffffff6fffefffffffefffefffefffdfffefffcfffefffbfffefff8fffefff5fffefff4fffefff0fffe000efffe000bfffe000afffe0007fffe0006fffe0005fffe0004fffe0003fffe0002fffe0001fffdfffffffdfffefffdfffdfffdfffcfffdfff7fffdfff6fffdfff5fffd001bfffd000ffffd000dfffd0007fffd0006fffd0003fffd0002fffd0001fffcfffefffcfffdfffcfffcfffcfffafffcfff8fffcfff5fffcfff0fffc001cfffc0016fffc000dfffc0006fffc0005fffc0004fffc0003fffc0002fffc0001fffc0000fffbfffefffbfffdfffbfffcfffbfff6fffb000cfffb0002fffb0001fffafffefffafffdfffafffbfffafff8fffa0008fffa0007fffa0006fffa0005fffa0004fffa0003fffa0002fffa0001fff9fffefff9fffdfff9fffbfff9000ffff90004fff90003fff90001fff8fffefff8fffd
    | _ => 0
  (limb >>> ((i % 128) * 32)) % 4294967296

def smallWord (i : Nat) : Nat :=
  let limb : Nat := match i / 16 with
    | 0 => 0x10001000100010001000100010001000100010001000100010001000100010000000000000000000000000000000000000000ffff0000ffff000000000000000100010001000100010001000100010001000100010001000100010001000100000000000000000000000000000000000000000000ffffffff0000ffffffff000100010001000100010001000100010001000100010001000100010001000100000000000000000000000000000000000000000000ffff0000ffffffffffff0001000100010001000100010001000100010001000100010001000100010001000000000000000000000000000000000000000000000000ffffffff0000ffff0001000100010001000100010001000100010001000100010001000100010001000000000000000000000000000000000000000000000000ffffffff0000000000010001000100010001000100010001000100010001000100010001000100010000000000000000000000000000000000000000000000000000ffffffffffff00010001000100010001000100010001000100010001000100010001000100010000000000000000000000000000000000000000000000000000ffffffff000000010001000100010001000100010001000100010001000100010001000100010000000000000000000000000000000000000000000000000000ffff0000ffff00010001000100010001000100010001000100010001000100010001000100010000000000000000000000000000000000000000000000000000ffff00000000000100010001000100010001000100010001000100010001000100010001000100000000000000000000000000000000000000000000000000000000ffffffff000100010001000100010001000100010001000100010001000100010001000100000000000000000000000000000000000000000000000000000000ffff00000001000100010001000100010001000100010001000100010001000100010001000000000000000000000000000000000000000000000000000000000000ffff0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffff0000
    | 1 => 0x20002000200020002000200020002000200020002000200020002000200020000000000000000000000000000000000000000000000000000ffff00000000000200020002000200020002000200020002000200020002000200020002000200000000000000000000000000000000000000000000000000000000ffffffff000200020002000200020002000200020002000200020002000200020002000200000000000000000000000000000000000000000000000000000000ffff00000002000200020002000200020002000200020002000200020002000200020002000000000000000000000000000000000000000000000000000000000000ffff0001000100010001000100010001000100010001000100010001000100010001ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000001000100010001000100010001000100010001000100010001000100010001ffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000ffff0001000100010001000100010001000100010001000100010001000100010001ffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000001000100010001000100010001000100010001000100010001000100010001ffffffffffffffffffffffffffffffffffffffffffffffffffff0000ffffffff0001000100010001000100010001000100010001000100010001000100010001ffffffffffffffffffffffffffffffffffffffffffffffffffff0000ffff00000001000100010001000100010001000100010001000100010001000100010001ffffffffffffffffffffffffffffffffffffffffffffffffffff00000000ffff0001000100010001000100010001000100010001000100010001000100010001ffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000001000100010001000100010001000100010001000100010001000100010001ffffffffffffffffffffffffffffffffffffffffffffffff0000ffff000000000001000100010001000100010001000100010001000100010001000100010001ffffffffffffffffffffffffffffffffffffffffffffffff00000000ffffffff0001000100010001000100010001000100010001000100010001000100010001ffffffffffffffffffffffffffffffffffffffffffffffff00000000ffff00000001000100010001000100010001000100010001000100010001000100010001ffffffffffffffffffffffffffffffffffffffffffff0000ffff0000000000000001000100010001000100010001000100010001000100010001000100010001ffffffffffffffffffffffffffffffffffffffff0000000000000000ffff0000
    | 2 => 0x2000200020002000200020002000200020002000200020002000200020002ffffffffffffffffffffffffffffffffffffffffffffffffffff00000000ffff0002000200020002000200020002000200020002000200020002000200020002ffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000002000200020002000200020002000200020002000200020002000200020002ffffffffffffffffffffffffffffffffffffffffffffffff0000ffff000000000002000200020002000200020002000200020002000200020002000200020002ffffffffffffffffffffffffffffffffffffffffffffffff00000000ffff00000002000200020002000200020002000200020002000200020002000200020002ffffffffffffffffffffffffffffffffffffffffffffffff000000000000ffff0002000200020002000200020002000200020002000200020002000200020002ffffffffffffffffffffffffffffffffffffffffffff00000000ffffffffffff000200020002000200020002000200020002000200020002000200020002000200000000000000000000000000000000000000000000ffffffffffffffff0000000200020002000200020002000200020002000200020002000200020002000200000000000000000000000000000000000000000000ffffffff0000ffffffff0002000200020002000200020002000200020002000200020002000200020002000000000000000000000000000000000000000000000000ffffffffffff00000002000200020002000200020002000200020002000200020002000200020002000000000000000000000000000000000000000000000000ffffffff000000000002000200020002000200020002000200020002000200020002000200020002000000000000000000000000000000000000000000000000ffff0000ffff00000002000200020002000200020002000200020002000200020002000200020002000000000000000000000000000000000000000000000000ffff00000000ffff0002000200020002000200020002000200020002000200020002000200020002000000000000000000000000000000000000000000000000ffff00000000000000020002000200020002000200020002000200020002000200020002000200020000000000000000000000000000000000000000000000000000ffffffffffff00020002000200020002000200020002000200020002000200020002000200020000000000000000000000000000000000000000000000000000ffffffff000000020002000200020002000200020002000200020002000200020002000200020000000000000000000000000000000000000000000000000000ffff0000ffff
    | 3 => 0x3000300030003000300030003000300030003000300030003000300030003ffffffffffffffffffffffffffffffffffffffffffffffff0000ffff0000ffff0003000300030003000300030003000300030003000300030003000300030003ffffffffffffffffffffffffffffffffffffffffffffffff00000000ffffffff0003000300030003000300030003000300030003000300030003000300030003ffffffffffffffffffffffffffffffffffffffffffffffff000000000000ffff0003000300030003000300030003000300030003000300030003000300030003000000000000000000000000000000000000000000000000ffffffffffffffff0003000300030003000300030003000300030003000300030003000300030003000000000000000000000000000000000000000000000000ffff0000ffffffff00030003000300030003000300030003000300030003000300030003000300030000000000000000000000000000000000000000000000000000ffffffffffff00030003000300030003000300030003000300030003000300030003000300030000000000000000000000000000000000000000000000000000ffffffff000000030003000300030003000300030003000300030003000300030003000300030000000000000000000000000000000000000000000000000000ffff0000ffff00030003000300030003000300030003000300030003000300030003000300030000000000000000000000000000000000000000000000000000ffff00000000000300030003000300030003000300030003000300030003000300030003000300000000000000000000000000000000000000000000000000000000ffffffff000300030003000300030003000300030003000300030003000300030003000300000000000000000000000000000000000000000000000000000000ffff00000003000300030003000300030003000300030003000300030003000300030003000000000000000000000000000000000000000000000000000000000000ffff0002000200020002000200020002000200020002000200020002000200020002ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000002000200020002000200020002000200020002000200020002000200020002ffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000ffff0002000200020002000200020002000200020002000200020002000200020002ffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000002000200020002000200020002000200020002000200020002000200020002ffffffffffffffffffffffffffffffffffffffffffffffffffff0000ffff0000
    | 4 => 0x4000400040004000400040004000400040004000400040004000400040004ffffffffffffffffffffffffffffffffffffffffffff0000000000000000ffff0004000400040004000400040004000400040004000400040004000400040004000000000000000000000000000000000000000000000000ffffffffffff00000004000400040004000400040004000400040004000400040004000400040004000000000000000000000000000000000000000000000000ffffffff000000000004000400040004000400040004000400040004000400040004000400040004000000000000000000000000000000000000000000000000ffff0000ffff000000040004000400040004000400040004000400040004000400040004000400040000000000000000000000000000000000000000000000000000ffffffff000000040004000400040004000400040004000400040004000400040004000400040000000000000000000000000000000000000000000000000000ffff0000ffff00040004000400040004000400040004000400040004000400040004000400040000000000000000000000000000000000000000000000000000ffff00000000000400040004000400040004000400040004000400040004000400040004000400000000000000000000000000000000000000000000000000000000ffffffff000400040004000400040004000400040004000400040004000400040004000400000000000000000000000000000000000000000000000000000000ffff00000004000400040004000400040004000400040004000400040004000400040004000000000000000000000000000000000000000000000000000000000000ffff0003000300030003000300030003000300030003000300030003000300030003ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000003000300030003000300030003000300030003000300030003000300030003ffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000ffff0003000300030003000300030003000300030003000300030003000300030003ffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000003000300030003000300030003000300030003000300030003000300030003ffffffffffffffffffffffffffffffffffffffffffffffffffff0000ffffffff0003000300030003000300030003000300030003000300030003000300030003ffffffffffffffffffffffffffffffffffffffffffffffffffff00000000ffff0003000300030003000300030003000300030003000300030003000300030003ffffffffffffffffffffffffffffffffffffffffffffffff0000ffffffff0000
    | 5 => 0x6000600060006000600060006000600060006000600060006000600060006000000000000000000000000000000000000000000000000000000000000ffff0005000500050005000500050005000500050005000500050005000500050005ffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000ffff0005000500050005000500050005000500050005000500050005000500050005ffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000005000500050005000500050005000500050005000500050005000500050005ffffffffffffffffffffffffffffffffffffffffffffffffffff0000ffffffff0005000500050005000500050005000500050005000500050005000500050005ffffffffffffffffffffffffffffffffffffffffffffffffffff00000000ffff0005000500050005000500050005000500050005000500050005000500050005ffffffffffffffffffffffffffffffffffffffffffff00000000ffffffff00000005000500050005000500050005000500050005000500050005000500050005ffffffffffffffffffffffffffffffffffffffffffff000000000000ffff00000005000500050005000500050005000500050005000500050005000500050005000000000000000000000000000000000000000000000000ffff0000ffffffff00050005000500050005000500050005000500050005000500050005000500050000000000000000000000000000000000000000000000000000ffffffff000000050005000500050005000500050005000500050005000500050005000500050000000000000000000000000000000000000000000000000000ffff0000ffff000500050005000500050005000500050005000500050005000500050005000500000000000000000000000000000000000000000000000000000000ffffffff000500050005000500050005000500050005000500050005000500050005000500000000000000000000000000000000000000000000000000000000ffff00000005000500050005000500050005000500050005000500050005000500050005000000000000000000000000000000000000000000000000000000000000ffff0004000400040004000400040004000400040004000400040004000400040004ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000004000400040004000400040004000400040004000400040004000400040004ffffffffffffffffffffffffffffffffffffffffffffffffffff0000ffff00000004000400040004000400040004000400040004000400040004000400040004ffffffffffffffffffffffffffffffffffffffffffffffff000000000000ffff
    | 6 => 0x6000600060006000600060006000600060006000600060006000600060006ffffffffffffffffffffffffffffffffffffffffffffffff0000ffff0000ffff0006000600060006000600060006000600060006000600060006000600060006ffffffffffffffffffffffffffffffffffffffffffffffff0000ffff000000000006000600060006000600060006000600060006000600060006000600060006ffffffffffffffffffffffffffffffffffffffffffffffff00000000ffffffff0006000600060006000600060006000600060006000600060006000600060006ffffffffffffffffffffffffffffffffffffffffffff0000ffff0000ffff0000000600060006000600060006000600060006000600060006000600060006000600000000000000000000000000000000000000000000ffffffff000000000000000600060006000600060006000600060006000600060006000600060006000600000000000000000000000000000000000000000000ffff00000000ffff00000006000600060006000600060006000600060006000600060006000600060006000000000000000000000000000000000000000000000000ffffffffffff00000006000600060006000600060006000600060006000600060006000600060006000000000000000000000000000000000000000000000000ffffffff0000ffff0006000600060006000600060006000600060006000600060006000600060006000000000000000000000000000000000000000000000000ffff0000ffffffff0006000600060006000600060006000600060006000600060006000600060006000000000000000000000000000000000000000000000000ffff0000ffff00000006000600060006000600060006000600060006000600060006000600060006000000000000000000000000000000000000000000000000ffff00000000000000060006000600060006000600060006000600060006000600060006000600060000000000000000000000000000000000000000000000000000ffffffffffff00060006000600060006000600060006000600060006000600060006000600060000000000000000000000000000000000000000000000000000ffffffff000000060006000600060006000600060006000600060006000600060006000600060000000000000000000000000000000000000000000000000000ffff00000000000600060006000600060006000600060006000600060006000600060006000600000000000000000000000000000000000000000000000000000000ffffffff000600060006000600060006000600060006000600060006000600060006000600000000000000000000000000000000000000000000000000000000ffff0000
    | 7 => 0x80008000800080008000800080008000800080008000800080008000800080000000000000000000000000000000000000000000000000000ffffffff000000080008000800080008000800080008000800080008000800080008000800080000000000000000000000000000000000000000000000000000ffff00000000000800080008000800080008000800080008000800080008000800080008000800000000000000000000000000000000000000000000000000000000ffffffff000800080008000800080008000800080008000800080008000800080008000800000000000000000000000000000000000000000000000000000000ffff00000008000800080008000800080008000800080008000800080008000800080008000000000000000000000000000000000000000000000000000000000000ffff0007000700070007000700070007000700070007000700070007000700070007ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000700070007000700070007000700070007000700070007000700070007000700000000000000000000000000000000000000000000000000000000ffffffff0007000700070007000700070007000700070007000700070007000700070007000000000000000000000000000000000000000000000000000000000000ffff0006000600060006000600060006000600060006000600060006000600060006ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000006000600060006000600060006000600060006000600060006000600060006ffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000ffff0006000600060006000600060006000600060006000600060006000600060006ffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000006000600060006000600060006000600060006000600060006000600060006ffffffffffffffffffffffffffffffffffffffffffffffffffff0000ffffffff0006000600060006000600060006000600060006000600060006000600060006ffffffffffffffffffffffffffffffffffffffffffffffffffff0000ffff00000006000600060006000600060006000600060006000600060006000600060006ffffffffffffffffffffffffffffffffffffffffffffffffffff00000000ffff0006000600060006000600060006000600060006000600060006000600060006ffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000006000600060006000600060006000600060006000600060006000600060006ffffffffffffffffffffffffffffffffffffffffffffffff0000ffffffff0000
    | 8 => 0xa000a000a000a000a000a000a000a000a000a000a000a000a000a000a000a000000000000000000000000000000000000000000000000ffff0000ffff0000000a000a000a000a000a000a000a000a000a000a000a000a000a000a000a000a0000000000000000000000000000000000000000000000000000ffffffffffff000a000a000a000a000a000a000a000a000a000a000a000a000a000a000a000a0000000000000000000000000000000000000000000000000000ffffffff0000000a000a000a000a000a000a000a000a000a000a000a000a000a000a000a000a00000000000000000000000000000000000000000000000000000000ffffffff000a000a000a000a000a000a000a000a000a000a000a000a000a000a000a000a00000000000000000000000000000000000000000000000000000000ffff0000000a000a000a000a000a000a000a000a000a000a000a000a000a000a000a000a000000000000000000000000000000000000000000000000000000000000ffff0009000900090009000900090009000900090009000900090009000900090009ffffffffffffffffffffffffffffffffffffffffffffffffffff0000ffff00000009000900090009000900090009000900090009000900090009000900090009ffffffffffffffffffffffffffffffffffffffffffffffffffff00000000ffff0009000900090009000900090009000900090009000900090009000900090009ffffffffffffffffffffffffffffffffffffffffffffffff000000000000ffff0009000900090009000900090009000900090009000900090009000900090009000000000000000000000000000000000000000000000000ffff0000ffffffff00090009000900090009000900090009000900090009000900090009000900090000000000000000000000000000000000000000000000000000ffffffffffff000900090009000900090009000900090009000900090009000900090009000900000000000000000000000000000000000000000000000000000000ffffffff000900090009000900090009000900090009000900090009000900090009000900000000000000000000000000000000000000000000000000000000ffff00000008000800080008000800080008000800080008000800080008000800080008ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000008000800080008000800080008000800080008000800080008000800080008ffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000008000800080008000800080008000800080008000800080008000800080008000000000000000000000000000000000000000000000000ffffffff00000000
    | 9 => 0xc000c000c000c000c000c000c000c000c000c000c000c000c000c000c000c000000000000000000000000000000000000000000000000ffffffffffff0000000c000c000c000c000c000c000c000c000c000c000c000c000c000c000c000c000000000000000000000000000000000000000000000000ffffffff00000000000c000c000c000c000c000c000c000c000c000c000c000c000c000c000c000c000000000000000000000000000000000000000000000000ffff0000ffff0000000c000c000c000c000c000c000c000c000c000c000c000c000c000c000c000c000000000000000000000000000000000000000000000000ffff00000000ffff000c000c000c000c000c000c000c000c000c000c000c000c000c000c000c000c0000000000000000000000000000000000000000000000000000ffffffffffff000c000c000c000c000c000c000c000c000c000c000c000c000c000c000c000c0000000000000000000000000000000000000000000000000000ffffffff0000000c000c000c000c000c000c000c000c000c000c000c000c000c000c000c000c0000000000000000000000000000000000000000000000000000ffff00000000000c000c000c000c000c000c000c000c000c000c000c000c000c000c000c000c00000000000000000000000000000000000000000000000000000000ffffffff000c000c000c000c000c000c000c000c000c000c000c000c000c000c000c000c00000000000000000000000000000000000000000000000000000000ffff0000000b000b000b000b000b000b000b000b000b000b000b000b000b000b000b000bffffffffffffffffffffffffffffffffffffffffffffffffffff0000ffffffff000b000b000b000b000b000b000b000b000b000b000b000b000b000b000b000bffffffffffffffffffffffffffffffffffffffffffffffffffff0000ffff0000000b000b000b000b000b000b000b000b000b000b000b000b000b000b000b000bffffffffffffffffffffffffffffffffffffffffffffffff000000000000ffff000a000a000a000a000a000a000a000a000a000a000a000a000a000a000a000affffffffffffffffffffffffffffffffffffffffffffffffffff00000000ffff000a000a000a000a000a000a000a000a000a000a000a000a000a000a000a000affffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000a000a000a000a000a000a000a000a000a000a000a000a000a000a000a000affffffffffffffffffffffffffffffffffffffffffffffff000000000000ffff000a000a000a000a000a000a000a000a000a000a000a000a000a000a000a000a000000000000000000000000000000000000000000000000ffffffffffff0000
    | 10 => 0x1100110011001100110011001100110011001100110011001100110011001100000000000000000000000000000000000000000000000000000000ffffffff0010001000100010001000100010001000100010001000100010001000100010000000000000000000000000000000000000000000000000ffffffff000000000010001000100010001000100010001000100010001000100010001000100010000000000000000000000000000000000000000000000000ffff0000ffff000000100010001000100010001000100010001000100010001000100010001000100000000000000000000000000000000000000000000000000000ffffffff000000100010001000100010001000100010001000100010001000100010001000100000000000000000000000000000000000000000000000000000ffff00000000001000100010001000100010001000100010001000100010001000100010001000000000000000000000000000000000000000000000000000000000ffffffff001000100010001000100010001000100010001000100010001000100010001000000000000000000000000000000000000000000000000000000000ffff0000000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0000000000000000000000000000000000000000000000000000ffffffffffff000e000e000e000e000e000e000e000e000e000e000e000e000e000e000e000effffffffffffffffffffffffffffffffffffffffffffffffffff0000ffff0000000e000e000e000e000e000e000e000e000e000e000e000e000e000e000e000e000000000000000000000000000000000000000000000000ffff0000ffffffff000d000d000d000d000d000d000d000d000d000d000d000d000d000d000d000dffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000d000d000d000d000d000d000d000d000d000d000d000d000d000d000d000dffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000ffff000d000d000d000d000d000d000d000d000d000d000d000d000d000d000d000dffffffffffffffffffffffffffffffffffffffffffffffffffff00000000ffff000d000d000d000d000d000d000d000d000d000d000d000d000d000d000d000d00000000000000000000000000000000000000000000000000000000ffffffff000c000c000c000c000c000c000c000c000c000c000c000c000c000c000c000cffffffffffffffffffffffffffffffffffffffffffffffffffff0000ffff0000000c000c000c000c000c000c000c000c000c000c000c000c000c000c000c000cffffffffffffffffffffffffffffffffffffffffffffffff0000ffffffff0000
    | 11 => 0x1400140014001400140014001400140014001400140014001400140014001400000000000000000000000000000000000000000000ffff0000ffffffff00000014001400140014001400140014001400140014001400140014001400140014000000000000000000000000000000000000000000000000ffffffff0000ffff0014001400140014001400140014001400140014001400140014001400140014000000000000000000000000000000000000000000000000ffff0000ffffffff00140014001400140014001400140014001400140014001400140014001400140000000000000000000000000000000000000000000000000000ffffffffffff00140014001400140014001400140014001400140014001400140014001400140000000000000000000000000000000000000000000000000000ffff0000ffff001400140014001400140014001400140014001400140014001400140014001400000000000000000000000000000000000000000000000000000000ffffffff0014001400140014001400140014001400140014001400140014001400140014000000000000000000000000000000000000000000000000000000000000ffff0013001300130013001300130013001300130013001300130013001300130013ffffffffffffffffffffffffffffffffffffffffffffffff000000000000ffff0012001200120012001200120012001200120012001200120012001200120012ffffffffffffffffffffffffffffffffffffffffffffffff00000000ffffffff0012001200120012001200120012001200120012001200120012001200120012000000000000000000000000000000000000000000000000ffffffffffffffff00120012001200120012001200120012001200120012001200120012001200120000000000000000000000000000000000000000000000000000ffffffffffff00120012001200120012001200120012001200120012001200120012001200120000000000000000000000000000000000000000000000000000ffffffff0000001200120012001200120012001200120012001200120012001200120012001200000000000000000000000000000000000000000000000000000000ffffffff0011001100110011001100110011001100110011001100110011001100110011ffffffffffffffffffffffffffffffffffffffffffffffff00000000ffffffff0011001100110011001100110011001100110011001100110011001100110011000000000000000000000000000000000000000000000000ffffffff0000ffff00110011001100110011001100110011001100110011001100110011001100110000000000000000000000000000000000000000000000000000ffffffff0000
    | 12 => 0x180018001800180018001800180018001800180018001800180018001800180000000000000000000000000000000000000000000000000000ffff00000000001800180018001800180018001800180018001800180018001800180018001800000000000000000000000000000000000000000000000000000000ffffffff001800180018001800180018001800180018001800180018001800180018001800000000000000000000000000000000000000000000000000000000ffff00000017001700170017001700170017001700170017001700170017001700170017000000000000000000000000000000000000000000000000ffffffffffffffff00170017001700170017001700170017001700170017001700170017001700170000000000000000000000000000000000000000000000000000ffffffffffff0016001600160016001600160016001600160016001600160016001600160016ffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000016001600160016001600160016001600160016001600160016001600160016ffffffffffffffffffffffffffffffffffffffffffffffffffff0000ffff00000016001600160016001600160016001600160016001600160016001600160016ffffffffffffffffffffffffffffffffffffffffffffffff000000000000ffff0016001600160016001600160016001600160016001600160016001600160016000000000000000000000000000000000000000000000000ffffffff0000ffff00160016001600160016001600160016001600160016001600160016001600160000000000000000000000000000000000000000000000000000ffffffff000000160016001600160016001600160016001600160016001600160016001600160000000000000000000000000000000000000000000000000000ffff0000ffff0015001500150015001500150015001500150015001500150015001500150015ffffffffffffffffffffffffffffffffffffffffffffffff000000000000ffff0015001500150015001500150015001500150015001500150015001500150015ffffffffffffffffffffffffffffffffffffffffffff00000000ffff0000ffff00150015001500150015001500150015001500150015001500150015001500150000000000000000000000000000000000000000000000000000ffffffffffff0014001400140014001400140014001400140014001400140014001400140014ffffffffffffffffffffffffffffffffffffffffffffffffffff0000ffffffff0014001400140014001400140014001400140014001400140014001400140014ffffffffffffffffffffffffffffffffffffffffffffffff00000000ffff0000
    | 13 => 0x22002200220022002200220022002200220022002200220022002200220022ffffffffffffffffffffffffffffffffffffffffffffffff00000000ffffffff0022002200220022002200220022002200220022002200220022002200220022ffffffffffffffffffffffffffffffffffffffffffffffff000000000000ffff0022002200220022002200220022002200220022002200220022002200220022000000000000000000000000000000000000000000000000ffffffffffffffff002000200020002000200020002000200020002000200020002000200020002000000000000000000000000000000000000000000000000000000000ffff0000001e001e001e001e001e001e001e001e001e001e001e001e001e001e001e001e0000000000000000000000000000000000000000000000000000ffff00000000001c001c001c001c001c001c001c001c001c001c001c001c001c001c001c001cffffffffffffffffffffffffffffffffffffffffffffffffffff00000000ffff001c001c001c001c001c001c001c001c001c001c001c001c001c001c001c001c000000000000000000000000000000000000000000000000ffffffff0000ffff001c001c001c001c001c001c001c001c001c001c001c001c001c001c001c001c0000000000000000000000000000000000000000000000000000ffff0000ffff001c001c001c001c001c001c001c001c001c001c001c001c001c001c001c001c00000000000000000000000000000000000000000000000000000000ffffffff001b001b001b001b001b001b001b001b001b001b001b001b001b001b001b001bffffffffffffffffffffffffffffffffffffffffffffffff0000ffffffffffff001900190019001900190019001900190019001900190019001900190019001900000000000000000000000000000000000000000000000000000000ffffffff0018001800180018001800180018001800180018001800180018001800180018ffffffffffffffffffffffffffffffffffffffffffffffff000000000000ffff0018001800180018001800180018001800180018001800180018001800180018000000000000000000000000000000000000000000000000ffffffffffffffff0018001800180018001800180018001800180018001800180018001800180018000000000000000000000000000000000000000000000000ffff00000000000000180018001800180018001800180018001800180018001800180018001800180000000000000000000000000000000000000000000000000000ffffffffffff00180018001800180018001800180018001800180018001800180018001800180000000000000000000000000000000000000000000000000000ffffffff0000
    | 14 => 0x3400340034003400340034003400340034003400340034003400340034003400000000000000000000000000000000000000000000000000000000ffffffff0032003200320032003200320032003200320032003200320032003200320032ffffffffffffffffffffffffffffffffffffffffffffffff000000000000ffff00310031003100310031003100310031003100310031003100310031003100310000000000000000000000000000000000000000000000000000ffffffffffff00300030003000300030003000300030003000300030003000300030003000300000000000000000000000000000000000000000000000000000ffff00000000003000300030003000300030003000300030003000300030003000300030003000000000000000000000000000000000000000000000000000000000ffff0000002d002d002d002d002d002d002d002d002d002d002d002d002d002d002d002dffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000002c002c002c002c002c002c002c002c002c002c002c002c002c002c002c002cffffffffffffffffffffffffffffffffffffffffffffffffffff00000000ffff002c002c002c002c002c002c002c002c002c002c002c002c002c002c002c002c0000000000000000000000000000000000000000000000000000ffffffffffff002c002c002c002c002c002c002c002c002c002c002c002c002c002c002c002c0000000000000000000000000000000000000000000000000000ffff0000ffff002a002a002a002a002a002a002a002a002a002a002a002a002a002a002a002affffffffffffffffffffffffffffffffffffffffffffffffffff00000000ffff002a002a002a002a002a002a002a002a002a002a002a002a002a002a002a002a0000000000000000000000000000000000000000000000000000ffffffff0000002a002a002a002a002a002a002a002a002a002a002a002a002a002a002a002a00000000000000000000000000000000000000000000000000000000ffff000000280028002800280028002800280028002800280028002800280028002800280000000000000000000000000000000000000000000000000000ffff0000ffff0026002600260026002600260026002600260026002600260026002600260026ffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000260026002600260026002600260026002600260026002600260026002600260000000000000000000000000000000000000000000000000000ffffffffffff00240024002400240024002400240024002400240024002400240024002400240000000000000000000000000000000000000000000000000000ffffffff0000
    | 15 => 0xffb4ffb4ffb4ffb4ffb4ffb4ffb4ffb4ffb4ffb4ffb4ffb4ffb4ffb4ffb4ffb4ffffffffffffffffffffffffffffffffffffffffffffffffffff0000ffff0000ffb0ffb0ffb0ffb0ffb0ffb0ffb0ffb0ffb0ffb0ffb0ffb0ffb0ffb0ffb0ffb00000000000000000000000000000000000000000000000000000ffff00000000ffaaffaaffaaffaaffaaffaaffaaffaaffaaffaaffaaffaaffaaffaaffaaffaa0000000000000000000000000000000000000000000000000000ffffffff0000ffa0ffa0ffa0ffa0ffa0ffa0ffa0ffa0ffa0ffa0ffa0ffa0ffa0ffa0ffa0ffa00000000000000000000000000000000000000000000000000000ffffffff0000ffa0ffa0ffa0ffa0ffa0ffa0ffa0ffa0ffa0ffa0ffa0ffa0ffa0ffa0ffa0ffa000000000000000000000000000000000000000000000000000000000ffff0000ff96ff96ff96ff96ff96ff96ff96ff96ff96ff96ff96ff96ff96ff96ff96ff96000000000000000000000000000000000000000000000000ffffffffffff0000ff90ff90ff90ff90ff90ff90ff90ff90ff90ff90ff90ff90ff90ff90ff90ff90000000000000000000000000000000000000000000000000ffffffff00000000ff90ff90ff90ff90ff90ff90ff90ff90ff90ff90ff90ff90ff90ff90ff90ff900000000000000000000000000000000000000000000000000000ffff000000000048004800480048004800480048004800480048004800480048004800480048000000000000000000000000000000000000000000000000ffff0000ffffffff004800480048004800480048004800480048004800480048004800480048004800000000000000000000000000000000000000000000000000000000ffffffff0046004600460046004600460046004600460046004600460046004600460046ffffffffffffffffffffffffffffffffffffffffffffffffffff0000ffffffff0039003900390039003900390039003900390039003900390039003900390039000000000000000000000000000000000000000000000000ffffffff0000ffff003800380038003800380038003800380038003800380038003800380038003800000000000000000000000000000000000000000000000000000000ffffffff0036003600360036003600360036003600360036003600360036003600360036ffffffffffffffffffffffffffffffffffffffffffff000000000000ffffffff0034003400340034003400340034003400340034003400340034003400340034000000000000000000000000000000000000000000000000ffffffffffff000000340034003400340034003400340034003400340034003400340034003400340000000000000000000000000000000000000000000000000000ffffffffffff
    | 16 => 0xffccffccffccffccffccffccffccffccffccffccffccffccffccffccffccffcc00000000000000000000000000000000000000000000000000000000ffff0000ffc8ffc8ffc8ffc8ffc8ffc8ffc8ffc8ffc8ffc8ffc8ffc8ffc8ffc8ffc8ffc8000000000000000000000000000000000000000000000000ffff0000ffffffffffc8ffc8ffc8ffc8ffc8ffc8ffc8ffc8ffc8ffc8ffc8ffc8ffc8ffc8ffc8ffc80000000000000000000000000000000000000000000000000000ffffffff0000ffc8ffc8ffc8ffc8ffc8ffc8ffc8ffc8ffc8ffc8ffc8ffc8ffc8ffc8ffc8ffc80000000000000000000000000000000000000000000000000000ffff00000000ffc6ffc6ffc6ffc6ffc6ffc6ffc6ffc6ffc6ffc6ffc6ffc6ffc6ffc6ffc6ffc60000000000000000000000000000000000000000000000000000ffffffff0000ffc4ffc4ffc4ffc4ffc4ffc4ffc4ffc4ffc4ffc4ffc4ffc4ffc4ffc4ffc4ffc40000000000000000000000000000000000000000000000000000ffff0000ffffffc4ffc4ffc4ffc4ffc4ffc4ffc4ffc4ffc4ffc4ffc4ffc4ffc4ffc4ffc4ffc4000000000000000000000000000000000000000000000000000000000000ffffffc3ffc3ffc3ffc3ffc3ffc3ffc3ffc3ffc3ffc3ffc3ffc3ffc3ffc3ffc3ffc30000000000000000000000000000000000000000000000000000ffff0000ffffffc2ffc2ffc2ffc2ffc2ffc2ffc2ffc2ffc2ffc2ffc2ffc2ffc2ffc2ffc2ffc2ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000ffc2ffc2ffc2ffc2ffc2ffc2ffc2ffc2ffc2ffc2ffc2ffc2ffc2ffc2ffc2ffc2ffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000ffffffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0ffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000ffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0ffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000ffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0000000000000000000000000000000000000000000000000ffffffff00000000ffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0000000000000000000000000000000000000000000000000ffff0000ffff0000ffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc00000000000000000000000000000000000000000000000000000ffffffff0000ffb8ffb8ffb8ffb8ffb8ffb8ffb8ffb8ffb8ffb8ffb8ffb8ffb8ffb8ffb8ffb800000000000000000000000000000000000000000000000000000000ffff0000
    | 17 => 0xffe0ffe0ffe0ffe0ffe0ffe0ffe0ffe0ffe0ffe0ffe0ffe0ffe0ffe0ffe0ffe00000000000000000000000000000000000000000000000000000ffffffff0000ffe0ffe0ffe0ffe0ffe0ffe0ffe0ffe0ffe0ffe0ffe0ffe0ffe0ffe0ffe0ffe00000000000000000000000000000000000000000000000000000ffff0000ffffffe0ffe0ffe0ffe0ffe0ffe0ffe0ffe0ffe0ffe0ffe0ffe0ffe0ffe0ffe0ffe00000000000000000000000000000000000000000000000000000ffff00000000ffe0ffe0ffe0ffe0ffe0ffe0ffe0ffe0ffe0ffe0ffe0ffe0ffe0ffe0ffe0ffe000000000000000000000000000000000000000000000000000000000ffffffffffdcffdcffdcffdcffdcffdcffdcffdcffdcffdcffdcffdcffdcffdcffdcffdc0000000000000000000000000000000000000000000000000000ffff00000000ffdcffdcffdcffdcffdcffdcffdcffdcffdcffdcffdcffdcffdcffdcffdcffdc000000000000000000000000000000000000000000000000000000000000ffffffdaffdaffdaffdaffdaffdaffdaffdaffdaffdaffdaffdaffdaffdaffdaffdaffffffffffffffffffffffffffffffffffffffffffffffffffff0000ffffffffffd8ffd8ffd8ffd8ffd8ffd8ffd8ffd8ffd8ffd8ffd8ffd8ffd8ffd8ffd8ffd800000000000000000000000000000000000000000000ffffffff000000000000ffd8ffd8ffd8ffd8ffd8ffd8ffd8ffd8ffd8ffd8ffd8ffd8ffd8ffd8ffd8ffd8000000000000000000000000000000000000000000000000ffff000000000000ffd8ffd8ffd8ffd8ffd8ffd8ffd8ffd8ffd8ffd8ffd8ffd8ffd8ffd8ffd8ffd800000000000000000000000000000000000000000000000000000000ffff0000ffd6ffd6ffd6ffd6ffd6ffd6ffd6ffd6ffd6ffd6ffd6ffd6ffd6ffd6ffd6ffd6ffffffffffffffffffffffffffffffffffffffffffffffffffff0000ffffffffffd5ffd5ffd5ffd5ffd5ffd5ffd5ffd5ffd5ffd5ffd5ffd5ffd5ffd5ffd5ffd5ffffffffffffffffffffffffffffffffffffffffffffffff0000ffffffffffffffd4ffd4ffd4ffd4ffd4ffd4ffd4ffd4ffd4ffd4ffd4ffd4ffd4ffd4ffd4ffd40000000000000000000000000000000000000000000000000000ffffffff0000ffd0ffd0ffd0ffd0ffd0ffd0ffd0ffd0ffd0ffd0ffd0ffd0ffd0ffd0ffd0ffd00000000000000000000000000000000000000000000000000000ffffffff0000ffd0ffd0ffd0ffd0ffd0ffd0ffd0ffd0ffd0ffd0ffd0ffd0ffd0ffd0ffd0ffd00000000000000000000000000000000000000000000000000000ffff00000000ffccffccffccffccffccffccffccffccffccffccffccffccffccffccffccffcc0000000000000000000000000000000000000000000000000000ffffffff0000
    | 18 => 0xffe6ffe6ffe6ffe6ffe6ffe6ffe6ffe6ffe6ffe6ffe6ffe6ffe6ffe6ffe6ffe6000000000000000000000000000000000000000000000000ffffffff00000000ffe6ffe6ffe6ffe6ffe6ffe6ffe6ffe6ffe6ffe6ffe6ffe6ffe6ffe6ffe6ffe60000000000000000000000000000000000000000000000000000ffffffff0000ffe4ffe4ffe4ffe4ffe4ffe4ffe4ffe4ffe4ffe4ffe4ffe4ffe4ffe4ffe4ffe4ffffffffffffffffffffffffffffffffffffffffffffffffffff00000000ffffffe4ffe4ffe4ffe4ffe4ffe4ffe4ffe4ffe4ffe4ffe4ffe4ffe4ffe4ffe4ffe4ffffffffffffffffffffffffffffffffffffffffffffffff00000000ffffffffffe4ffe4ffe4ffe4ffe4ffe4ffe4ffe4ffe4ffe4ffe4ffe4ffe4ffe4ffe4ffe4000000000000000000000000000000000000000000000000ffff0000ffffffffffe4ffe4ffe4ffe4ffe4ffe4ffe4ffe4ffe4ffe4ffe4ffe4ffe4ffe4ffe4ffe40000000000000000000000000000000000000000000000000000ffff0000ffffffe2ffe2ffe2ffe2ffe2ffe2ffe2ffe2ffe2ffe2ffe2ffe2ffe2ffe2ffe2ffe20000000000000000000000000000000000000000000000000000ffffffff0000ffe2ffe2ffe2ffe2ffe2ffe2ffe2ffe2ffe2ffe2ffe2ffe2ffe2ffe2ffe2ffe20000000000000000000000000000000000000000000000000000ffff0000ffffffe1ffe1ffe1ffe1ffe1ffe1ffe1ffe1ffe1ffe1ffe1ffe1ffe1ffe1ffe1ffe10000000000000000000000000000000000000000000000000000ffffffff0000ffe1ffe1ffe1ffe1ffe1ffe1ffe1ffe1ffe1ffe1ffe1ffe1ffe1ffe1ffe1ffe10000000000000000000000000000000000000000000000000000ffff0000ffffffe0ffe0ffe0ffe0ffe0ffe0ffe0ffe0ffe0ffe0ffe0ffe0ffe0ffe0ffe0ffe0ffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000ffe0ffe0ffe0ffe0ffe0ffe0ffe0ffe0ffe0ffe0ffe0ffe0ffe0ffe0ffe0ffe0ffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000ffe0ffe0ffe0ffe0ffe0ffe0ffe0ffe0ffe0ffe0ffe0ffe0ffe0ffe0ffe0ffe0ffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000ffe0ffe0ffe0ffe0ffe0ffe0ffe0ffe0ffe0ffe0ffe0ffe0ffe0ffe0ffe0ffe0ffffffffffffffffffffffffffffffffffffffffffff00000000000000000000ffe0ffe0ffe0ffe0ffe0ffe0ffe0ffe0ffe0ffe0ffe0ffe0ffe0ffe0ffe0ffe0000000000000000000000000000000000000000000000000ffffffff00000000ffe0ffe0ffe0ffe0ffe0ffe0ffe0ffe0ffe0ffe0ffe0ffe0ffe0ffe0ffe0ffe0000000000000000000000000000000000000000000000000ffff0000ffff0000
    | 19 => 0xffeaffeaffeaffeaffeaffeaffeaffeaffeaffeaffeaffeaffeaffeaffeaffeaffffffffffffffffffffffffffffffffffffffffffffffffffff00000000ffffffeaffeaffeaffeaffeaffeaffeaffeaffeaffeaffeaffeaffeaffeaffeaffea000000000000000000000000000000000000000000000000ffffffff0000ffffffe9ffe9ffe9ffe9ffe9ffe9ffe9ffe9ffe9ffe9ffe9ffe9ffe9ffe9ffe9ffe9000000000000000000000000000000000000000000000000ffffffffffffffffffe9ffe9ffe9ffe9ffe9ffe9ffe9ffe9ffe9ffe9ffe9ffe9ffe9ffe9ffe9ffe9000000000000000000000000000000000000000000000000ffff0000ffffffffffe8ffe8ffe8ffe8ffe8ffe8ffe8ffe8ffe8ffe8ffe8ffe8ffe8ffe8ffe8ffe8000000000000000000000000000000000000000000000000ffffffffffff0000ffe8ffe8ffe8ffe8ffe8ffe8ffe8ffe8ffe8ffe8ffe8ffe8ffe8ffe8ffe8ffe8000000000000000000000000000000000000000000000000ffffffff00000000ffe8ffe8ffe8ffe8ffe8ffe8ffe8ffe8ffe8ffe8ffe8ffe8ffe8ffe8ffe8ffe8000000000000000000000000000000000000000000000000ffff0000ffffffffffe8ffe8ffe8ffe8ffe8ffe8ffe8ffe8ffe8ffe8ffe8ffe8ffe8ffe8ffe8ffe8000000000000000000000000000000000000000000000000ffff0000ffff0000ffe8ffe8ffe8ffe8ffe8ffe8ffe8ffe8ffe8ffe8ffe8ffe8ffe8ffe8ffe8ffe80000000000000000000000000000000000000000000000000000ffffffff0000ffe8ffe8ffe8ffe8ffe8ffe8ffe8ffe8ffe8ffe8ffe8ffe8ffe8ffe8ffe8ffe80000000000000000000000000000000000000000000000000000ffff0000ffffffe8ffe8ffe8ffe8ffe8ffe8ffe8ffe8ffe8ffe8ffe8ffe8ffe8ffe8ffe8ffe80000000000000000000000000000000000000000000000000000ffff00000000ffe8ffe8ffe8ffe8ffe8ffe8ffe8ffe8ffe8ffe8ffe8ffe8ffe8ffe8ffe8ffe800000000000000000000000000000000000000000000000000000000ffffffffffe8ffe8ffe8ffe8ffe8ffe8ffe8ffe8ffe8ffe8ffe8ffe8ffe8ffe8ffe8ffe800000000000000000000000000000000000000000000000000000000ffff0000ffe6ffe6ffe6ffe6ffe6ffe6ffe6ffe6ffe6ffe6ffe6ffe6ffe6ffe6ffe6ffe6ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000ffe6ffe6ffe6ffe6ffe6ffe6ffe6ffe6ffe6ffe6ffe6ffe6ffe6ffe6ffe6ffe6000000000000000000000000000000000000000000000000ffffffffffffffffffe6ffe6ffe6ffe6ffe6ffe6ffe6ffe6ffe6ffe6ffe6ffe6ffe6ffe6ffe6ffe6000000000000000000000000000000000000000000000000ffffffffffff0000
    | 20 => 0xfff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0ffffffffffffffffffffffffffffffffffffffffffffffff00000000fffffffffff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0ffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0000000000000000000000000000000000000000000000000ffffffff00000000fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff00000000000000000000000000000000000000000000000000000ffffffff0000fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff00000000000000000000000000000000000000000000000000000ffff00000000fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff000000000000000000000000000000000000000000000000000000000fffffffffff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff000000000000000000000000000000000000000000000000000000000ffff0000fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff00000000000000000000000000000000000000000000000000000000000000000ffefffefffefffefffefffefffefffefffefffefffefffefffefffefffefffefffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000ffeeffeeffeeffeeffeeffeeffeeffeeffeeffeeffeeffeeffeeffeeffeeffeeffffffffffffffffffffffffffffffffffffffffffffffff0000ffffffff0000ffeeffeeffeeffeeffeeffeeffeeffeeffeeffeeffeeffeeffeeffeeffeeffee0000000000000000000000000000000000000000000000000000ffffffff0000ffedffedffedffedffedffedffedffedffedffedffedffedffedffedffedffed000000000000000000000000000000000000000000000000ffffffffffffffffffecffecffecffecffecffecffecffecffecffecffecffecffecffecffecffecffffffffffffffffffffffffffffffffffffffffffffffff0000ffffffffffffffecffecffecffecffecffecffecffecffecffecffecffecffecffecffecffec0000000000000000000000000000000000000000000000000000ffff0000ffffffebffebffebffebffebffebffebffebffebffebffebffebffebffebffebffebffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000ffeaffeaffeaffeaffeaffeaffeaffeaffeaffeaffeaffeaffeaffeaffeaffeaffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000
    | 21 => 0xfff4fff4fff4fff4fff4fff4fff4fff4fff4fff4fff4fff4fff4fff4fff4fff40000000000000000000000000000000000000000000000000000ffff0000fffffff4fff4fff4fff4fff4fff4fff4fff4fff4fff4fff4fff4fff4fff4fff4fff40000000000000000000000000000000000000000000000000000ffff00000000fff4fff4fff4fff4fff4fff4fff4fff4fff4fff4fff4fff4fff4fff4fff4fff400000000000000000000000000000000000000000000000000000000ffff0000fff4fff4fff4fff4fff4fff4fff4fff4fff4fff4fff4fff4fff4fff4fff4fff4000000000000000000000000000000000000000000000000000000000000fffffff3fff3fff3fff3fff3fff3fff3fff3fff3fff3fff3fff3fff3fff3fff3fff3000000000000000000000000000000000000000000000000fffffffffffffffffff3fff3fff3fff3fff3fff3fff3fff3fff3fff3fff3fff3fff3fff3fff3fff30000000000000000000000000000000000000000000000000000fffffffffffffff2fff2fff2fff2fff2fff2fff2fff2fff2fff2fff2fff2fff2fff2fff2fff2ffffffffffffffffffffffffffffffffffffffffffffffffffff00000000fffffff2fff2fff2fff2fff2fff2fff2fff2fff2fff2fff2fff2fff2fff2fff2fff2ffffffffffffffffffffffffffffffffffffffffffffffff0000ffff0000fffffff2fff2fff2fff2fff2fff2fff2fff2fff2fff2fff2fff2fff2fff2fff2fff20000000000000000000000000000000000000000000000000000ffff0000fffffff2fff2fff2fff2fff2fff2fff2fff2fff2fff2fff2fff2fff2fff2fff2fff20000000000000000000000000000000000000000000000000000ffff00000000fff2fff2fff2fff2fff2fff2fff2fff2fff2fff2fff2fff2fff2fff2fff2fff200000000000000000000000000000000000000000000000000000000ffff0000fff1fff1fff1fff1fff1fff1fff1fff1fff1fff1fff1fff1fff1fff1fff1fff1ffffffffffffffffffffffffffffffffffffffff0000ffffffff0000ffff0000fff1fff1fff1fff1fff1fff1fff1fff1fff1fff1fff1fff1fff1fff1fff1fff10000000000000000000000000000000000000000000000000000fffffffffffffff1fff1fff1fff1fff1fff1fff1fff1fff1fff1fff1fff1fff1fff1fff1fff10000000000000000000000000000000000000000000000000000ffff00000000fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0ffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0ffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000
    | 22 => 0xfff6fff6fff6fff6fff6fff6fff6fff6fff6fff6fff6fff6fff6fff6fff6fff6ffffffffffffffffffffffffffffffffffffffff000000000000ffff0000fffffff6fff6fff6fff6fff6fff6fff6fff6fff6fff6fff6fff6fff6fff6fff6fff60000000000000000000000000000000000000000000000000000fffffffffffffff6fff6fff6fff6fff6fff6fff6fff6fff6fff6fff6fff6fff6fff6fff6fff60000000000000000000000000000000000000000000000000000ffff0000fffffff6fff6fff6fff6fff6fff6fff6fff6fff6fff6fff6fff6fff6fff6fff6fff60000000000000000000000000000000000000000000000000000ffff00000000fff6fff6fff6fff6fff6fff6fff6fff6fff6fff6fff6fff6fff6fff6fff6fff600000000000000000000000000000000000000000000000000000000fffffffffff6fff6fff6fff6fff6fff6fff6fff6fff6fff6fff6fff6fff6fff6fff6fff600000000000000000000000000000000000000000000000000000000ffff0000fff6fff6fff6fff6fff6fff6fff6fff6fff6fff6fff6fff6fff6fff6fff6fff6000000000000000000000000000000000000000000000000000000000000fffffff5fff5fff5fff5fff5fff5fff5fff5fff5fff5fff5fff5fff5fff5fff5fff5ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000fff5fff5fff5fff5fff5fff5fff5fff5fff5fff5fff5fff5fff5fff5fff5fff5ffffffffffffffffffffffffffffffffffffffffffffffffffff0000fffffffffff5fff5fff5fff5fff5fff5fff5fff5fff5fff5fff5fff5fff5fff5fff5fff5000000000000000000000000000000000000000000000000fffffffffffffffffff4fff4fff4fff4fff4fff4fff4fff4fff4fff4fff4fff4fff4fff4fff4fff4000000000000000000000000000000000000000000000000fffffffffffffffffff4fff4fff4fff4fff4fff4fff4fff4fff4fff4fff4fff4fff4fff4fff4fff4000000000000000000000000000000000000000000000000ffffffff0000fffffff4fff4fff4fff4fff4fff4fff4fff4fff4fff4fff4fff4fff4fff4fff4fff4000000000000000000000000000000000000000000000000ffff0000ffff0000fff4fff4fff4fff4fff4fff4fff4fff4fff4fff4fff4fff4fff4fff4fff4fff4000000000000000000000000000000000000000000000000ffff000000000000fff4fff4fff4fff4fff4fff4fff4fff4fff4fff4fff4fff4fff4fff4fff4fff40000000000000000000000000000000000000000000000000000fffffffffffffff4fff4fff4fff4fff4fff4fff4fff4fff4fff4fff4fff4fff4fff4fff4fff40000000000000000000000000000000000000000000000000000ffffffff0000
    | 23 => 0xfff8fff8fff8fff8fff8fff8fff8fff8fff8fff8fff8fff8fff8fff8fff8fff8ffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000fff8fff8fff8fff8fff8fff8fff8fff8fff8fff8fff8fff8fff8fff8fff8fff8ffffffffffffffffffffffffffffffffffffffffffffffffffff00000000fffffff8fff8fff8fff8fff8fff8fff8fff8fff8fff8fff8fff8fff8fff8fff8fff8ffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000fff8fff8fff8fff8fff8fff8fff8fff8fff8fff8fff8fff8fff8fff8fff8fff8ffffffffffffffffffffffffffffffffffffffffffffffff000000000000fffffff8fff8fff8fff8fff8fff8fff8fff8fff8fff8fff8fff8fff8fff8fff8fff8ffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000fff8fff8fff8fff8fff8fff8fff8fff8fff8fff8fff8fff8fff8fff8fff8fff8ffffffffffffffffffffffffffffffffffffffffffff00000000000000000000fff8fff8fff8fff8fff8fff8fff8fff8fff8fff8fff8fff8fff8fff8fff8fff8000000000000000000000000000000000000000000000000ffffffff00000000fff8fff8fff8fff8fff8fff8fff8fff8fff8fff8fff8fff8fff8fff8fff8fff8000000000000000000000000000000000000000000000000ffff0000ffff0000fff8fff8fff8fff8fff8fff8fff8fff8fff8fff8fff8fff8fff8fff8fff8fff80000000000000000000000000000000000000000000000000000ffffffff0000fff8fff8fff8fff8fff8fff8fff8fff8fff8fff8fff8fff8fff8fff8fff8fff80000000000000000000000000000000000000000000000000000ffff0000fffffff8fff8fff8fff8fff8fff8fff8fff8fff8fff8fff8fff8fff8fff8fff8fff80000000000000000000000000000000000000000000000000000ffff00000000fff8fff8fff8fff8fff8fff8fff8fff8fff8fff8fff8fff8fff8fff8fff8fff800000000000000000000000000000000000000000000000000000000fffffffffff8fff8fff8fff8fff8fff8fff8fff8fff8fff8fff8fff8fff8fff8fff8fff800000000000000000000000000000000000000000000000000000000ffff0000fff8fff8fff8fff8fff8fff8fff8fff8fff8fff8fff8fff8fff8fff8fff8fff8000000000000000000000000000000000000000000000000000000000000fffffff8fff8fff8fff8fff8fff8fff8fff8fff8fff8fff8fff8fff8fff8fff8fff80000000000000000000000000000000000000000000000000000000000000000fff7fff7fff7fff7fff7fff7fff7fff7fff7fff7fff7fff7fff7fff7fff7fff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000
    | 24 => 0xfffafffafffafffafffafffafffafffafffafffafffafffafffafffafffafffa0000000000000000000000000000000000000000000000000000fffffffffffffffafffafffafffafffafffafffafffafffafffafffafffafffafffafffafffa0000000000000000000000000000000000000000000000000000ffffffff0000fffafffafffafffafffafffafffafffafffafffafffafffafffafffafffafffa0000000000000000000000000000000000000000000000000000ffff0000fffffffafffafffafffafffafffafffafffafffafffafffafffafffafffafffafffa0000000000000000000000000000000000000000000000000000ffff00000000fffafffafffafffafffafffafffafffafffafffafffafffafffafffafffafffa00000000000000000000000000000000000000000000000000000000fffffffffffafffafffafffafffafffafffafffafffafffafffafffafffafffafffafffa00000000000000000000000000000000000000000000000000000000ffff0000fffafffafffafffafffafffafffafffafffafffafffafffafffafffafffafffa000000000000000000000000000000000000000000000000000000000000fffffff9fff9fff9fff9fff9fff9fff9fff9fff9fff9fff9fff9fff9fff9fff9fff9ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000fff9fff9fff9fff9fff9fff9fff9fff9fff9fff9fff9fff9fff9fff9fff9fff9ffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000fffffff9fff9fff9fff9fff9fff9fff9fff9fff9fff9fff9fff9fff9fff9fff9fff9ffffffffffffffffffffffffffffffffffffffffffffffffffff0000fffffffffff9fff9fff9fff9fff9fff9fff9fff9fff9fff9fff9fff9fff9fff9fff9fff9000000000000000000000000000000000000000000000000fffffffffffffffffff9fff9fff9fff9fff9fff9fff9fff9fff9fff9fff9fff9fff9fff9fff9fff90000000000000000000000000000000000000000000000000000ffff00000000fff9fff9fff9fff9fff9fff9fff9fff9fff9fff9fff9fff9fff9fff9fff9fff900000000000000000000000000000000000000000000000000000000fffffffffff9fff9fff9fff9fff9fff9fff9fff9fff9fff9fff9fff9fff9fff9fff9fff9000000000000000000000000000000000000000000000000000000000000fffffff8fff8fff8fff8fff8fff8fff8fff8fff8fff8fff8fff8fff8fff8fff8fff8ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000fff8fff8fff8fff8fff8fff8fff8fff8fff8fff8fff8fff8fff8fff8fff8fff8ffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000ffff
    | 25 => 0xfffcfffcfffcfffcfffcfffcfffcfffcfffcfffcfffcfffcfffcfffcfffcfffc00000000000000000000000000000000000000000000000000000000fffffffffffcfffcfffcfffcfffcfffcfffcfffcfffcfffcfffcfffcfffcfffcfffcfffc00000000000000000000000000000000000000000000000000000000ffff0000fffcfffcfffcfffcfffcfffcfffcfffcfffcfffcfffcfffcfffcfffcfffcfffc000000000000000000000000000000000000000000000000000000000000fffffffcfffcfffcfffcfffcfffcfffcfffcfffcfffcfffcfffcfffcfffcfffcfffc0000000000000000000000000000000000000000000000000000000000000000fffbfffbfffbfffbfffbfffbfffbfffbfffbfffbfffbfffbfffbfffbfffbfffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000fffbfffbfffbfffbfffbfffbfffbfffbfffbfffbfffbfffbfffbfffbfffbfffbffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000fffffffbfffbfffbfffbfffbfffbfffbfffbfffbfffbfffbfffbfffbfffbfffbfffbffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000fffbfffbfffbfffbfffbfffbfffbfffbfffbfffbfffbfffbfffbfffbfffbfffbffffffffffffffffffffffffffffffffffffffffffffffff0000ffffffff0000fffbfffbfffbfffbfffbfffbfffbfffbfffbfffbfffbfffbfffbfffbfffbfffb000000000000000000000000000000000000000000000000ffffffff00000000fffbfffbfffbfffbfffbfffbfffbfffbfffbfffbfffbfffbfffbfffbfffbfffb00000000000000000000000000000000000000000000000000000000ffff0000fffbfffbfffbfffbfffbfffbfffbfffbfffbfffbfffbfffbfffbfffbfffbfffb000000000000000000000000000000000000000000000000000000000000fffffffafffafffafffafffafffafffafffafffafffafffafffafffafffafffafffaffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000fffafffafffafffafffafffafffafffafffafffafffafffafffafffafffafffaffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000fffffffafffafffafffafffafffafffafffafffafffafffafffafffafffafffafffaffffffffffffffffffffffffffffffffffffffffffffffffffff0000fffffffffffafffafffafffafffafffafffafffafffafffafffafffafffafffafffafffaffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000fffafffafffafffafffafffafffafffafffafffafffafffafffafffafffafffa000000000000000000000000000000000000000000000000ffff000000000000
    | 26 => 0xfffdfffdfffdfffdfffdfffdfffdfffdfffdfffdfffdfffdfffdfffdfffdfffd00000000000000000000000000000000000000000000000000000000fffffffffffdfffdfffdfffdfffdfffdfffdfffdfffdfffdfffdfffdfffdfffdfffdfffd00000000000000000000000000000000000000000000000000000000ffff0000fffdfffdfffdfffdfffdfffdfffdfffdfffdfffdfffdfffdfffdfffdfffdfffd000000000000000000000000000000000000000000000000000000000000fffffffcfffcfffcfffcfffcfffcfffcfffcfffcfffcfffcfffcfffcfffcfffcfffcffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000fffcfffcfffcfffcfffcfffcfffcfffcfffcfffcfffcfffcfffcfffcfffcfffcffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000fffffffcfffcfffcfffcfffcfffcfffcfffcfffcfffcfffcfffcfffcfffcfffcfffcffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000fffcfffcfffcfffcfffcfffcfffcfffcfffcfffcfffcfffcfffcfffcfffcfffcffffffffffffffffffffffffffffffffffffffffffffffffffff0000ffff0000fffcfffcfffcfffcfffcfffcfffcfffcfffcfffcfffcfffcfffcfffcfffcfffcffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000fffcfffcfffcfffcfffcfffcfffcfffcfffcfffcfffcfffcfffcfffcfffcfffcffffffffffffffffffffffffffffffffffffffffffffffff0000ffff0000fffffffcfffcfffcfffcfffcfffcfffcfffcfffcfffcfffcfffcfffcfffcfffcfffcffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000fffcfffcfffcfffcfffcfffcfffcfffcfffcfffcfffcfffcfffcfffcfffcfffc00000000000000000000000000000000000000000000ffffffffffff00000000fffcfffcfffcfffcfffcfffcfffcfffcfffcfffcfffcfffcfffcfffcfffcfffc00000000000000000000000000000000000000000000ffff0000ffffffff0000fffcfffcfffcfffcfffcfffcfffcfffcfffcfffcfffcfffcfffcfffcfffcfffc000000000000000000000000000000000000000000000000ffffffff0000fffffffcfffcfffcfffcfffcfffcfffcfffcfffcfffcfffcfffcfffcfffcfffcfffc0000000000000000000000000000000000000000000000000000ffffffff0000fffcfffcfffcfffcfffcfffcfffcfffcfffcfffcfffcfffcfffcfffcfffcfffc0000000000000000000000000000000000000000000000000000ffff0000fffffffcfffcfffcfffcfffcfffcfffcfffcfffcfffcfffcfffcfffcfffcfffcfffc0000000000000000000000000000000000000000000000000000ffff00000000
    | 27 => 0xfffefffefffefffefffefffefffefffefffefffefffefffefffefffefffefffe0000000000000000000000000000000000000000000000000000ffff00000000fffefffefffefffefffefffefffefffefffefffefffefffefffefffefffefffe00000000000000000000000000000000000000000000000000000000fffffffffffefffefffefffefffefffefffefffefffefffefffefffefffefffefffefffe00000000000000000000000000000000000000000000000000000000ffff0000fffefffefffefffefffefffefffefffefffefffefffefffefffefffefffefffe000000000000000000000000000000000000000000000000000000000000fffffffdfffdfffdfffdfffdfffdfffdfffdfffdfffdfffdfffdfffdfffdfffdfffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffdfffdfffdfffdfffdfffdfffdfffdfffdfffdfffdfffdfffdfffdfffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000fffdfffdfffdfffdfffdfffdfffdfffdfffdfffdfffdfffdfffdfffdfffdfffdffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000fffffffdfffdfffdfffdfffdfffdfffdfffdfffdfffdfffdfffdfffdfffdfffdfffdffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000fffdfffdfffdfffdfffdfffdfffdfffdfffdfffdfffdfffdfffdfffdfffdfffdffffffffffffffffffffffffffffffffffffffffffffffff0000fffffffffffffffdfffdfffdfffdfffdfffdfffdfffdfffdfffdfffdfffdfffdfffdfffdfffdffffffffffffffffffffffffffffffffffffffffffffffff0000ffffffff0000fffdfffdfffdfffdfffdfffdfffdfffdfffdfffdfffdfffdfffdfffdfffdfffdffffffffffffffffffffffffffffffffffffffffffffffff0000ffff0000fffffffdfffdfffdfffdfffdfffdfffdfffdfffdfffdfffdfffdfffdfffdfffdfffd00000000000000000000000000000000000000000000ffffffff0000fffffffffffdfffdfffdfffdfffdfffdfffdfffdfffdfffdfffdfffdfffdfffdfffdfffd000000000000000000000000000000000000000000000000fffffffffffffffffffdfffdfffdfffdfffdfffdfffdfffdfffdfffdfffdfffdfffdfffdfffdfffd000000000000000000000000000000000000000000000000ffffffff0000fffffffdfffdfffdfffdfffdfffdfffdfffdfffdfffdfffdfffdfffdfffdfffdfffd0000000000000000000000000000000000000000000000000000fffffffffffffffdfffdfffdfffdfffdfffdfffdfffdfffdfffdfffdfffdfffdfffdfffdfffd0000000000000000000000000000000000000000000000000000ffffffff0000
    | 28 => 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000ffffffff0000fffefffefffefffefffefffefffefffefffefffefffefffefffefffefffefffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffefffefffefffefffefffefffefffefffefffefffefffefffefffefffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000fffefffefffefffefffefffefffefffefffefffefffefffefffefffefffefffeffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000fffffffefffefffefffefffefffefffefffefffefffefffefffefffefffefffefffeffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000fffefffefffefffefffefffefffefffefffefffefffefffefffefffefffefffeffffffffffffffffffffffffffffffffffffffffffffffffffff0000fffffffffffefffefffefffefffefffefffefffefffefffefffefffefffefffefffefffeffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000fffefffefffefffefffefffefffefffefffefffefffefffefffefffefffefffeffffffffffffffffffffffffffffffffffffffffffffffff0000ffff0000fffffffefffefffefffefffefffefffefffefffefffefffefffefffefffefffefffeffffffffffffffffffffffffffffffffffffffffffffffff0000ffff00000000fffefffefffefffefffefffefffefffefffefffefffefffefffefffefffefffeffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000fffefffefffefffefffefffefffefffefffefffefffefffefffefffefffefffe000000000000000000000000000000000000000000000000ffffffffffff0000fffefffefffefffefffefffefffefffefffefffefffefffefffefffefffefffe000000000000000000000000000000000000000000000000ffff0000fffffffffffefffefffefffefffefffefffefffefffefffefffefffefffefffefffefffe000000000000000000000000000000000000000000000000ffff0000ffff0000fffefffefffefffefffefffefffefffefffefffefffefffefffefffefffefffe0000000000000000000000000000000000000000000000000000fffffffffffffffefffefffefffefffefffefffefffefffefffefffefffefffefffefffefffe0000000000000000000000000000000000000000000000000000ffffffff0000fffefffefffefffefffefffefffefffefffefffefffefffefffefffefffefffe0000000000000000000000000000000000000000000000000000ffff0000ffff
    | 29 => 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000ffff0000
    | _ => 0
  (limb >>> ((i % 16) * 512)) % 13407807929942597099574024998205846127479365820592393377723561443721764030073546976801874298166903427690031858186486050853753882811946569946433649006084096

def smallRefs (i : Nat) : Nat :=
  let limb : Nat := match i / 91 with
    | 0 => 0x399743d11c01a3bf1ccc600e66bc6e1b006ff56220c00381a91b078018bc01ec9000e7ec752200070353a21100319524c1e00188c05791a00deebae4530073b3d9d0e8033b89c10d001cae068c4200d58783406006a7463818003561f0f07001c70c0300400d58c4380b0074b56310580353a11106001ccd4e8c6600e56744408006ff7dadd580304772b0dc01c2d48803e00dfefb579f0070753a21100395b9d186c01ab230d06400e76b33604006b72984b980356461882801cdd66ac6800ca612e453006ff578b300038fc20600801cad18843200e76ac8a33007335c370300399acd58d00000e66b46600c0578c45f006ac6c320f00352441102401ad180240e00e6eac6832006f75b9cc5003538d2482801abc59803a00e96af3e1e006a48c2004003477e2e08401d2e6eb48a00e0e844403006af3e1f0f003999f1b81801a3108640600e00703603006a74022048035d8ab914c01bfd58d43c00d66746832006fb77ab0f8039dbbce8c801b0d59183c00df6ef561e006772a470e80399acce8d001abc59503a00e16745e08007335c1f0300001ccd68cc01ab1b07c3800dde7f3a320073b579f0f803579e0f07401bfd59143c00e76ff5bab0073799ab1a00361abcf07801bed59143e00dee7b3a340072b79a3040039bb0d681c01ced06783600d0674641e006a744220c80357733100401bed5e7c3e00d59183e1c
    | 1 => 0x545387f3913359519c25097a9d110c4420a5d251c822568e5f25682af197fa8a68154f9635d6a81be5394e5b07600c45c2408ab125672b09351a1ce23c30c9ce65b2457e42a3379b1339b7ebb93085529a30d7630ddea746200cc9a14e5551f2cf4792ab0fd60a8a550068add49448f114ae48d356896d9268daa8f92585b4572670068efc6319803097e26084017e3b1304200d58dc620a006ef579f0f003538d3102801cadde841000dfeaf3e31006a744221000300612f12001a71204c1800d5d59467c0067f006218803859d1785401c3d4e8c4000d6e0ee56a006a6f07719003a1cae105401d2d58c41600c761efc4c0068b1d7e2600399a9d10880196b91d8aa00e5614aa23006e352220a80353a21908801bed7e746400d5e3044180072b69a30a8039bbace8d001cae10541a00df6ef5bab0072b62391080399bbcf81c01d2dfeaf3e00e0eb35222000039dbbce80001d2e66f801ccd59186800e96fb3a32006a746200f8037d80238d401a9d10f84400d4ddcac22005c8ec612a803578b300140182aecccf200e56eb4608006748c320f003563b1882801cabc12c6e00d58883c180062aa4984280397aace8c80000e66b46600d5e7c3a05006af3f8b3b8039daed006c01ab1d0c41400df6ef3a04006af2e540e80356310582801ccd6e7c0c00d5e2c8e1d006ff77ab0f003759d1907001bdd86ac0200d5e2cc056
    | 2 => 0x5f262b22803efd7193990b9cad3d392030dbe86fc411170b337e26057737892ac8dfa1bf1748c22e554d084910e3ea3284d07e9f3b63af84578a65024a4bbf5529b2e31c91f4f8501c6a54f9e27459aabad2a4ca8bf5989e4a175fac55f472324b136e36dad61ad495587eb5d494a993ef22990574a02a3294da20799cb5d494a7ddcdb6a28a3ff32a32a4d252832589b71b751a44253693e8e9ef42609e069f224f0b7997e90318bb749330cea58e46a7442c116af398b30014017eb157d1dc4924555e7ebe4c184ae33546910d52193954f9e410a3c8bb4957a71c047598ca2bea34e2a1384b73a9140802bc1d4e887416dd68efc210be9249185bab77b52531f48f7cb4596c69188419dcec73c19e8ec7523afd66b0d305bc8a1cfa4aad92459a8c157dd64cc3589d2a53554a38a552a12a1303bbf5c4d44c205467ea11e89edd513f92491b3bb495704cbf4819abc165fa40c85e0ff774a932a10d057fbddc44c9246a2eaf24d4249187089e48fb7d3e18bc9c35daa24cd4d72b3574068f0d76a89c37b8aaed250778a6495284be6eaf3a34196cafd1f58193772589200e96fa8cad6880e369f2265064922ceb579fb9367a8a5d012589b919259c84962eac24efaa4993e17e87255cab521d2bf57cba22a95167b34375d2a48b3e91ea33295a55017892aed7421b451a0aed3f003a58bc01224cd85b2a92dad9334954a8
    | 3 => 0x2a30274269274f9d422069f9243de6f257e96f770360420d007f3f19fa6bdd54d611e2df242bf2749628f97b33f4f983407c27238cb7988c088c15eaed7049618da682ce4ad96aab4d3b5b253d022bd3e4af22c13d3e79074e8b39360a8a49017aa79b49a2ba24de4aad3741a02f071b76f54f3516853a7cd644441bb4c1a02e36eeaf06550f0776da9d188429258bb2d584992c71ccab44f16fb4f90a7e1d0578bb5bf057ebbdb287
    | _ => 0
  (limb >>> ((i % 91) * 45)) % 35184372088832

def localRefs (i : Nat) : List Nat := decodeWireIds 9 5 (smallRefs i)

def localDictionarySize : Nat := 466

def localCorrect (i : Nat) : Bool := fiberWord (smallCode i) == smallWord i

def localLinked (i : Nat) : Bool :=
  (localRefs i).all (fun w => decide (w < localDictionarySize)) &&
  (multiStock i == (localRefs i).map smallCode)

def localChecked (i : Nat) : Bool :=
  let wires := (localRefs i).map smallWord
  let k := multiFactCap i
  decide wires.Nodup && wires.sublists.all (fun l => !viable k l || !nopt k l)

set_option maxRecDepth 10000 in
theorem checkedLookup {size k : Nat} {stock refs : List Nat} {code word : Nat → Nat}
    (sem : ∀ j < size, (fiberWord (code j) == word j) = true)
    (linked : (refs.all (fun w => decide (w < size)) && (stock == refs.map code)) = true)
    (checked : (decide (refs.map word).Nodup && (refs.map word).sublists.all (fun l => !viable k l || !nopt k l)) = true) :
    fiberChecked stock k = true := by
  obtain ⟨bounds,eq⟩ := Bool.and_eq_true_iff.mp linked
  have wires : stock.map fiberWord = refs.map word := by
    rw [beq_iff_eq.mp eq,List.map_map]
    apply List.map_congr_left (f := fiberWord ∘ code) (g := word) (l := refs)
    intro w hw
    change fiberWord (code w) = word w
    have j : w < size := of_decide_eq_true (List.all_eq_true.mp bounds w hw)
    have h : (fiberWord (code w) == word w) = true := sem w j
    exact beq_iff_eq.mp h
  unfold fiberChecked
  rw [wires]
  exact checked

set_option maxRecDepth 10000 in
theorem localChecked_sound {i : Nat} (sem : ∀ j < localDictionarySize, localCorrect j = true)
    (linked : localLinked i = true) (checked : localChecked i = true) :
    fiberChecked (multiStock i) (multiFactCap i) = true :=
  checkedLookup (refs := localRefs i) (code := smallCode) (word := smallWord) sem linked checked

end PEqualNP.Outside.V_meta_123686__k12

namespace PEqualNP.Outside.V_meta_123686__k12

def gBlankProofWordCode (i : Nat) : Nat :=
  let limb : Nat := match i / 16 with
    | 0 => 0xffff00000000000000c700c700c700c700c700c700c700c700c700c700c700c700c700c700c700c7000000000000000000000000000000000000ffffffffffff0000ffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff0000ffff0000ffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffff0000000000cf00cf00cf00cf00cf00cf00cf00cf00cf00cf00cf00cf00cf00cf00cf00cf000000000000000000000000000000000000ffffffffffff00000000ffffffff0008000800080008000800080008000800080008000800080008000800080008000000000000000000000000000000000000000000000000000000000000000000c700c700c700c700c700c700c700c700c700c700c700c700c700c700c700c7000000000000000000000000000000000000ffffffffffff00000000ffffffff00c700c700c700c700c700c700c700c700c700c700c700c700c700c700c700c700000000000000000000000000000000000000000000000000000000ffff00000006000600060006000600060006000600060006000600060006000600060006000000000000000000000000000000000000ffffffffffff00000000ffffffff00c700c700c700c700c700c700c700c700c700c700c700c700c700c700c700c7000000000000000000000000000000000000ffffffffffff000000000000ffff00c500c500c500c500c500c500c500c500c500c500c500c500c500c500c500c5000000000000000000000000000000000000ffffffffffff00000000ffffffff000200020002000200020002000200020002000200020002000200020002000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff00000000ffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffff000000c100c100c100c100c100c100c100c100c100c100c100c100c100c100c100c100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff000000000000ffff
    | 1 => 0xffff000000000000000000000000000000ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff000000000000000000000000000000000000ffffffffffffffffffffffffffff003a003a003a003a003a003a003a003a003a003a003a003a003a003a003a003a000000000000000000000000000000000000000000000000ffffffff000000000038003800380038003800380038003800380038003800380038003800380038000000000000000000000000000000000000000000000000ffffffffffff000000f900f900f900f900f900f900f900f900f900f900f900f900f900f900f900f9000000000000000000000000000000000000000000000000ffffffff000000000038003800380038003800380038003800380038003800380038003800380038000000000000000000000000000000000000ffffffffffffffffffff0000ffff0038003800380038003800380038003800380038003800380038003800380038000000000000000000000000000000000000000000000000ffffffff000000000030003000300030003000300030003000300030003000300030003000300030000000000000000000000000000000000000000000000000ffffffff000000000038003800380038003800380038003800380038003800380038003800380038000000000000000000000000000000000000000000000000ffff00000000000000380038003800380038003800380038003800380038003800380038003800380000000000000000000000000000000000000000000000000000ffff000000000028002800280028002800280028002800280028002800280028002800280028000000000000000000000000000000000000000000000000ffffffff0000000000d700d700d700d700d700d700d700d700d700d700d700d700d700d700d700d7000000000000000000000000000000000000ffffffffffff00000000ffffffff001000100010001000100010001000100010001000100010001000100010001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffff0000000000c700c700c700c700c700c700c700c700c700c700c700c700c700c700c700c7000000000000000000000000000000000000ffffffffffffffff0000ffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffff0000ffff0000
    | 2 => 0xffff000000000000000000000000000000000238023802380238023802380238023802380238023802380238023802380238000000000000000000000000000000000000000000000000ffffffff000000000200020002000200020002000200020002000200020002000200020002000200000000000000000000000000000000000000000000000000ffff0000ffff000002c702c702c702c702c702c702c702c702c702c702c702c702c702c702c702c7000000000000000000000000000000000000ffffffffffff00000000ffffffff020002000200020002000200020002000200020002000200020002000200020000000000000000000000000000000000000000000000000000000000000000000138013801380138013801380138013801380138013801380138013801380138000000000000000000000000000000000000000000000000ffffffff0000000001c701c701c701c701c701c701c701c701c701c701c701c701c701c701c701c7000000000000000000000000000000000000ffffffffffff00000000ffffffff01000100010001000100010001000100010001000100010001000100010001000000000000000000000000000000000000000000000000000000000000000000003800380038003800380038003800380038003800380038003800380038003800000000000000000000000000000000ffff000000000000ffffffff0000000000c700c700c700c700c700c700c700c700c700c700c700c700c700c700c700c700000000000000000000000000000000ffffffffffffffffffff0000ffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffff000000000000ffff00000000000000c700c700c700c700c700c700c700c700c700c700c700c700c700c700c700c700000000000000000000000000000000ffffffffffffffff0000ffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffff0000000000000000ffff00000000000800080008000800080008000800080008000800080008000800080008000800000000000000000000000000000000ffffffffffffffff000000000000ffff00c700c700c700c700c700c700c700c700c700c700c700c700c700c700c700c700000000000000000000000000000000ffffffffffffffff00000000ffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffff000000000000ffff
    | 3 => 0x7f707f707f707f707f707f707f707f707f707f707f707f707f707f707f707f70000000000000000000000000000ffff0000000000000000ffffffffffff000007000700070007000700070007000700070007000700070007000700070007000000000000000000000000000000ffff00000000000000000000000000000000063e063e063e063e063e063e063e063e063e063e063e063e063e063e063e063e0000000000000000000000000000ffffffffffffffffffffffff0000ffffffff06000600060006000600060006000600060006000600060006000600060006000000000000000000000000000000ffffffff000000000000000000000000000005ff05ff05ff05ff05ff05ff05ff05ff05ff05ff05ff05ff05ff05ff05ff05ff0000000000000000000000000000ffffffffffffffffffff0000ffff0000ffff05000500050005000500050005000500050005000500050005000500050005000000000000000000000000000000ffffffff000000000000000000000000000007ed07ed07ed07ed07ed07ed07ed07ed07ed07ed07ed07ed07ed07ed07ed07ed00000000000000000000000000000000ffffffffffffffffffffffffffffffff070007000700070007000700070007000700070007000700070007000700070000000000000000000000000000000000ffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffff000000000000000000000000000000380038003800380038003800380038003800380038003800380038003800380000000000000000000000000000ffff0000000000000000ffffffffffff000000380038003800380038003800380038003800380038003800380038003800380000000000000000000000000000ffff0000000000000000ffffffff0000000000c700c700c700c700c700c700c700c700c700c700c700c700c700c700c700c70000000000000000000000000000ffff0000ffffffffffffffff0000ffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffff0000000000000000ffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffff00000000000000000000ffff0000000000c700c700c700c700c700c700c700c700c700c700c700c700c700c700c700c70000000000000000000000000000ffff0000ffffffffffff00000000ffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffff000000000000000000000000ffff0000
    | 4 => 0x838083808380838083808380838083808380838083808380838083808380838000000000000000000000000000000000000000000000000ffffffff0000000008c708c708c708c708c708c708c708c708c708c708c708c708c708c708c708c7000000000000000000000000000000000000ffffffffffff00000000ffffffff0800080008000800080008000800080008000800080008000800080008000800000000000000000000000000000000000000000000000000000000000000000007ff07ff07ff07ff07ff07ff07ff07ff07ff07ff07ff07ff07ff07ff07ff07ff0000000000000000000000000000ffffffffffffffffffffffffffffffffffff07380738073807380738073807380738073807380738073807380738073807380000000000000000000000000000ffffffff000000000000ffffffff0000000007100710071007100710071007100710071007100710071007100710071007100000000000000000000000000000ffffffff000000000000000000000000000007000700070007000700070007000700070007000700070007000700070007000000000000000000000000000000ffffffff000000000000ffff00000000000007000700070007000700070007000700070007000700070007000700070007000000000000000000000000000000ffffffffffffffffffff0000ffff0000ffff07000700070007000700070007000700070007000700070007000700070007000000000000000000000000000000ffffffff0000000000000000ffff0000000007080708070807080708070807080708070807080708070807080708070807080000000000000000000000000000ffffffff000000000000000000000000000007c707c707c707c707c707c707c707c707c707c707c707c707c707c707c707c70000000000000000000000000000ffffffffffffffffffff00000000ffffffff07020702070207020702070207020702070207020702070207020702070207020000000000000000000000000000ffffffff000000000000000000000000000007000700070007000700070007000700070007000700070007000700070007000000000000000000000000000000ffffffff00000000000000000000ffff000007c107c107c107c107c107c107c107c107c107c107c107c107c107c107c107c10000000000000000000000000000ffffffff000000000000000000000000000007000700070007000700070007000700070007000700070007000700070007000000000000000000000000000000ffffffffffffffffffff000000000000ffff07000700070007000700070007000700070007000700070007000700070007000000000000000000000000000000ffffffff0000000000000000000000000000
    | 5 => 0xf080f080f080f080f080f080f080f080f080f080f080f080f080f080f080f080000000000000000000000000000ffffffffffffffffffff000000000000ffff0f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000000000000000000000000000000ffffffff000000000000000000000000000008080808080808080808080808080808080808080808080808080808080808080000000000000000000000000000ffffffffffffffffffffffff00000000ffff08080808080808080808080808080808080808080808080808080808080808080000000000000000000000000000ffffffffffffffffffff0000ffff0000ffff08080808080808080808080808080808080808080808080808080808080808080000000000000000000000000000ffffffffffffffffffff00000000ffffffff08080808080808080808080808080808080808080808080808080808080808080000000000000000000000000000ffffffffffffffffffff000000000000ffff08ff08ff08ff08ff08ff08ff08ff08ff08ff08ff08ff08ff08ff08ff08ff08ff00000000000000000000000000000000ffffffffffffffffffffffffffffffff083808380838083808380838083808380838083808380838083808380838083800000000000000000000000000000000ffffffffffffffffffffffffffffffff083808380838083808380838083808380838083808380838083808380838083800000000000000000000000000000000ffffffffffffffffffffffff0000ffff081808180818081808180818081808180818081808180818081808180818081800000000000000000000000000000000ffffffffffffffff000000000000ffff080808080808080808080808080808080808080808080808080808080808080800000000000000000000000000000000ffffffffffffffffffff00000000ffff080808080808080808080808080808080808080808080808080808080808080800000000000000000000000000000000ffffffffffffffff0000ffff0000ffff08cf08cf08cf08cf08cf08cf08cf08cf08cf08cf08cf08cf08cf08cf08cf08cf00000000000000000000000000000000ffffffffffffffff00000000ffffffff080808080808080808080808080808080808080808080808080808080808080800000000000000000000000000000000ffffffffffffffff00000000ffffffff080808080808080808080808080808080808080808080808080808080808080800000000000000000000000000000000ffffffffffffffff000000000000ffff080008000800080008000800080008000800080008000800080008000800080000000000000000000000000000000000ffffffffffffffff000000000000ffff
    | 6 => 0x1c101c101c101c101c101c101c101c101c101c101c101c101c101c101c101c1000000000000000000000000ffff000000000000000000000000ffff000000000100010001000100010001000100010001000100010001000100010001000100000000000000000000000000ffff000000000000000000000000ffff000000000038003800380038003800380038003800380038003800380038003800380038000000000000000000000000ffff0000ffff000000000000ffffffff0000000000c700c700c700c700c700c700c700c700c700c700c700c700c700c700c700c7000000000000000000000000ffff0000ffffffffffffffff00000000ffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffff0000ffff00000000000000000000000000000038003800380038003800380038003800380038003800380038003800380038000000000000000000000000ffff00000000000000000000ffffffffffff00000038003800380038003800380038003800380038003800380038003800380038000000000000000000000000ffff00000000ffffffffffffffffffff0000ffff0038003800380038003800380038003800380038003800380038003800380038000000000000000000000000ffff00000000000000000000ffffffff0000000000c100c100c100c100c100c100c100c100c100c100c100c100c100c100c100c1000000000000000000000000ffff000000000000000000000000ffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffff000000000000000000000000ffff0000000000c700c700c700c700c700c700c700c700c700c700c700c700c700c700c700c7000000000000000000000000ffff00000000ffffffffffff00000000ffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffff0000000000000000000000000000ffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffff00000000ffffffffffff000000000000ffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffff0000000000000000000000000000000000000fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0000000000000000000000000000ffffffffffffffffffffffffffffffffffff0f380f380f380f380f380f380f380f380f380f380f380f380f380f380f380f380000000000000000000000000000ffffffffffffffffffffffffffff0000ffff
    | 7 => 0x7c107c107c107c107c107c107c107c107c107c107c107c107c107c107c107c1000000000000000000000000ffffffffffff0000000000000000ffff000000000700070007000700070007000700070007000700070007000700070007000700000000000000000000000000ffffffffffffffffffffffff000000000000ffff0700070007000700070007000700070007000700070007000700070007000700000000000000000000000000ffffffffffff000000000000000000000000000001c101c101c101c101c101c101c101c101c101c101c101c101c101c101c101c1000000000000000000000000ffffffff0000000000000000ffffffff0000000001c101c101c101c101c101c101c101c101c101c101c101c101c101c101c101c1000000000000000000000000ffffffff00000000000000000000ffff0000000003c103c103c103c103c103c103c103c103c103c103c103c103c103c103c103c1000000000000000000000000ffff000000000000000000000000ffff0000000001c101c101c101c101c101c101c101c101c101c101c101c101c101c101c101c1000000000000000000000000ffff0000ffff000000000000ffffffff0000000001c101c101c101c101c101c101c101c101c101c101c101c101c101c101c101c1000000000000000000000000ffff0000ffff0000000000000000ffff0000000001ff01ff01ff01ff01ff01ff01ff01ff01ff01ff01ff01ff01ff01ff01ff01ff000000000000000000000000ffff00000000ffffffffffffffffffffffffffff01f901f901f901f901f901f901f901f901f901f901f901f901f901f901f901f9000000000000000000000000ffff00000000000000000000ffffffff0000000001c701c701c701c701c701c701c701c701c701c701c701c701c701c701c701c7000000000000000000000000ffff00000000ffffffffffffffffffffffffffff01c101c101c101c101c101c101c101c101c101c101c101c101c101c101c101c1000000000000000000000000ffff00000000000000000000ffffffff0000000001c701c701c701c701c701c701c701c701c701c701c701c701c701c701c701c7000000000000000000000000ffff00000000ffffffffffff0000ffffffffffff01c301c301c301c301c301c301c301c301c301c301c301c301c301c301c301c3000000000000000000000000ffff000000000000000000000000ffff0000000001c101c101c101c101c101c101c101c101c101c101c101c101c101c101c101c1000000000000000000000000ffff000000000000000000000000ffffffff000001c101c101c101c101c101c101c101c101c101c101c101c101c101c101c101c1000000000000000000000000ffff00000000ffffffffffff0000ffff0000ffff
    | 8 => 0x1200120012001200120012001200120012001200120012001200120012001200000000000000000000000000000000000000000000000000ffff0000ffff00001038103810381038103810381038103810381038103810381038103810381038000000000000000000000000000000000000000000000000ffffffff000000001000100010001000100010001000100010001000100010001000100010001000000000000000000000000000000000000000000000000000ffff0000ffff000010c710c710c710c710c710c710c710c710c710c710c710c710c710c710c710c7000000000000000000000000000000000000ffffffffffff00000000ffffffff100010001000100010001000100010001000100010001000100010001000100000000000000000000000000000000000000000000000000000000000000000000ff90ff90ff90ff90ff90ff90ff90ff90ff90ff90ff90ff90ff90ff90ff90ff9000000000000000000000000ffffffffffffffffffffffffffffffff0000ffff0fc90fc90fc90fc90fc90fc90fc90fc90fc90fc90fc90fc90fc90fc90fc90fc9000000000000000000000000ffffffffffffffffffffffff0000ffff0000ffff09ff09ff09ff09ff09ff09ff09ff09ff09ff09ff09ff09ff09ff09ff09ff09ff000000000000000000000000ffff0000ffffffffffffffffffffffffffffffff09f909f909f909f909f909f909f909f909f909f909f909f909f909f909f909f9000000000000000000000000ffff0000ffffffffffffffffffffffff0000ffff09cf09cf09cf09cf09cf09cf09cf09cf09cf09cf09cf09cf09cf09cf09cf09cf000000000000000000000000ffff0000ffffffffffffffff0000ffffffffffff09c909c909c909c909c909c909c909c909c909c909c909c909c909c909c909c9000000000000000000000000ffff0000ffffffffffffffff0000ffff0000ffff0808080808080808080808080808080808080808080808080808080808080808000000000000000000000000ffff0000ffffffffffffffff00000000ffffffff0808080808080808080808080808080808080808080808080808080808080808000000000000000000000000ffff0000ffffffffffffffff000000000000ffff07ff07ff07ff07ff07ff07ff07ff07ff07ff07ff07ff07ff07ff07ff07ff07ff000000000000000000000000ffffffffffffffffffffffffffffffffffffffff07f907f907f907f907f907f907f907f907f907f907f907f907f907f907f907f9000000000000000000000000ffffffffffff000000000000ffffffff0000000007c707c707c707c707c707c707c707c707c707c707c707c707c707c707c707c7000000000000000000000000ffffffffffffffffffffffff0000ffffffffffff
    | 9 => 0x17ff17ff17ff17ff17ff17ff17ff17ff17ff17ff17ff17ff17ff17ff17ff17ff0000000000000000000000000000ffffffffffffffffffffffffffffffffffff17381738173817381738173817381738173817381738173817381738173817380000000000000000000000000000ffffffff000000000000ffffffffffff000017c717c717c717c717c717c717c717c717c717c717c717c717c717c717c717c70000000000000000000000000000ffffffffffffffffffffffff0000ffffffff17001700170017001700170017001700170017001700170017001700170017000000000000000000000000000000ffffffffffffffffffffffff0000ffffffff17001700170017001700170017001700170017001700170017001700170017000000000000000000000000000000ffffffff000000000000ffff0000ffff000017001700170017001700170017001700170017001700170017001700170017000000000000000000000000000000ffffffff000000000000000000000000000012001200120012001200120012001200120012001200120012001200120012000000000000000000000000000000ffff0000000000000000ffffffffffff000012001200120012001200120012001200120012001200120012001200120012000000000000000000000000000000ffff0000000000000000ffff0000ffff00001300130013001300130013001300130013001300130013001300130013001300000000000000000000000000000000000000000000000000ffff0000ffff0000120012001200120012001200120012001200120012001200120012001200120000000000000000000000000000000000ffff000000000000ffffffffffff0000120012001200120012001200120012001200120012001200120012001200120000000000000000000000000000000000ffff000000000000ffff0000ffff00001238123812381238123812381238123812381238123812381238123812381238000000000000000000000000000000000000000000000000ffffffffffff00001200120012001200120012001200120012001200120012001200120012001200000000000000000000000000000000000000ffffffffffffffffffffffffffff1200120012001200120012001200120012001200120012001200120012001200000000000000000000000000000000000000000000000000ffffffffffff000012c712c712c712c712c712c712c712c712c712c712c712c712c712c712c712c7000000000000000000000000000000000000ffffffffffffffff0000ffffffff1200120012001200120012001200120012001200120012001200120012001200000000000000000000000000000000000000ffffffffffffffff0000ffffffff
    | 10 => 0xffffffffffffffffffffffff000000000000000000000000ffff00000000000000c700c700c700c700c700c700c700c700c700c700c700c700c700c700c700c7ffffffffffffffffffffffff000000000000ffffffffffff00000000ffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffff00000000000000000000000000000000ffff00000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffff000000000000ffffffffffff000000000000ffff0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffff000000000000000000000000000000000000000017c117c117c117c117c117c117c117c117c117c117c117c117c117c117c117c1000000000000000000000000ffffffffffff000000000000ffffffffffff000013c713c713c713c713c713c713c713c713c713c713c713c713c713c713c713c7000000000000000000000000ffff00000000ffffffffffffffffffffffffffff13c113c113c113c113c113c113c113c113c113c113c113c113c113c113c113c1000000000000000000000000ffff00000000000000000000ffffffffffff00001200120012001200120012001200120012001200120012001200120012001200000000000000000000000000ffff00000000ffffffffffffffff0000ffffffff1200120012001200120012001200120012001200120012001200120012001200000000000000000000000000ffff00000000000000000000ffff0000ffff00001f381f381f381f381f381f381f381f381f381f381f381f381f381f381f381f380000000000000000000000000000ffffffffffffffffffffffffffffffffffff1f081f081f081f081f081f081f081f081f081f081f081f081f081f081f081f080000000000000000000000000000ffffffffffffffffffffffff0000ffffffff1a381a381a381a381a381a381a381a381a381a381a381a381a381a381a381a3800000000000000000000000000000000ffffffffffffffffffffffffffffffff1a081a081a081a081a081a081a081a081a081a081a081a081a081a081a081a0800000000000000000000000000000000ffffffffffffffffffff0000ffffffff1a001a001a001a001a001a001a001a001a001a001a001a001a001a001a001a00000000000000000000000000000000000000000000000000ffff0000ffff0000180818081808180818081808180818081808180818081808180818081808180800000000000000000000000000000000ffffffffffffffff000000000000ffff
    | 11 => 0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ffffffffffffffffffffffffff0000ffff0000ffffffffffffffffffffffffffff003a003a003a003a003a003a003a003a003a003a003a003a003a003a003a003affffffffffffffffffffffff0000ffff0000000000000000ffffffff000000000012001200120012001200120012001200120012001200120012001200120012ffffffffffffffffffffffff0000ffff0000000000000000ffff0000000000000012001200120012001200120012001200120012001200120012001200120012ffffffffffffffffffffffff0000ffff00000000000000000000ffff00000000001a001a001a001a001a001a001a001a001a001a001a001a001a001a001a001affffffffffffffffffffffff0000ffff0000000000000000000000000000000000d700d700d700d700d700d700d700d700d700d700d700d700d700d700d700d7ffffffffffffffffffffffff0000ffff0000ffffffffffff00000000ffffffff0012001200120012001200120012001200120012001200120012001200120012ffffffffffffffffffffffff0000ffff000000000000000000000000ffff000000d300d300d300d300d300d300d300d300d300d300d300d300d300d300d300d3ffffffffffffffffffffffff0000ffff000000000000000000000000000000000012001200120012001200120012001200120012001200120012001200120012ffffffffffffffffffffffff0000ffff0000ffffffffffff000000000000ffff0012001200120012001200120012001200120012001200120012001200120012ffffffffffffffffffffffff0000ffff000000000000000000000000000000000010001000100010001000100010001000100010001000100010001000100010ffffffffffffffffffffffff0000ffff000000000000000000000000000000000002000200020002000200020002000200020002000200020002000200020002ffffffffffffffffffffffff0000ffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffff0000ffff000000000000000000000000000000000038003800380038003800380038003800380038003800380038003800380038ffffffffffffffffffffffff000000000000000000000000ffffffffffff00000038003800380038003800380038003800380038003800380038003800380038ffffffffffffffffffffffff000000000000000000000000ffffffff0000000000c700c700c700c700c700c700c700c700c700c700c700c700c700c700c700c7ffffffffffffffffffffffff000000000000ffffffffffffffff0000ffffffff
    | 12 => 0x8df08df08df08df08df08df08df08df08df08df08df08df08df08df08df08dfffffffffffffffffffffffff0000ffffffffffffffffffff00000000ffffffff081a081a081a081a081a081a081a081a081a081a081a081a081a081a081a081affffffffffffffffffffffff0000ffffffffffffffffffff000000000000ffff0808080808080808080808080808080808080808080808080808080808080808ffffffffffffffffffffffff00000000ffffffffffffffff00000000ffffffff0808080808080808080808080808080808080808080808080808080808080808ffffffffffffffffffffffff00000000ffffffffffffffff000000000000ffff07ff07ff07ff07ff07ff07ff07ff07ff07ff07ff07ff07ff07ff07ff07ff07ffffffffffffffffffffffffff0000ffffffffffffffffffffffffffffffffffff073a073a073a073a073a073a073a073a073a073a073a073a073a073a073a073affffffffffffffffffffffff0000ffffffff000000000000ffffffff0000000007d707d707d707d707d707d707d707d707d707d707d707d707d707d707d707d7ffffffffffffffffffffffff0000ffffffffffffffffffff00000000ffffffff0712071207120712071207120712071207120712071207120712071207120712ffffffffffffffffffffffff0000ffffffff00000000000000000000000000000700070007000700070007000700070007000700070007000700070007000700ffffffffffffffffffffffff0000ffffffff000000000000ffff0000000000000700070007000700070007000700070007000700070007000700070007000700ffffffffffffffffffffffff0000ffffffff00000000000000000000ffff00000700070007000700070007000700070007000700070007000700070007000700ffffffffffffffffffffffff0000ffffffffffffffffffff000000000000ffff0700070007000700070007000700070007000700070007000700070007000700ffffffffffffffffffffffff0000ffffffff00000000000000000000000000000012001200120012001200120012001200120012001200120012001200120012ffffffffffffffffffffffff0000ffffffff000000000000ffff0000000000000012001200120012001200120012001200120012001200120012001200120012ffffffffffffffffffffffff0000ffffffff0000000000000000ffff0000000000d700d700d700d700d700d700d700d700d700d700d700d700d700d700d700d7ffffffffffffffffffffffff0000ffffffffffffffffffff00000000ffffffff0012001200120012001200120012001200120012001200120012001200120012ffffffffffffffffffffffff0000ffffffff0000000000000000000000000000
    | 13 => 0x7d307d307d307d307d307d307d307d307d307d307d307d307d307d307d307d3ffffffffffffffffffffffffffffffffffff0000000000000000ffff0000000007c107c107c107c107c107c107c107c107c107c107c107c107c107c107c107c1ffffffffffffffffffffffffffffffffffff0000000000000000ffff0000000001fb01fb01fb01fb01fb01fb01fb01fb01fb01fb01fb01fb01fb01fb01fb01fbffffffffffffffffffffffffffffffff0000000000000000ffffffff0000000001d701d701d701d701d701d701d701d701d701d701d701d701d701d701d701d7ffffffffffffffffffffffffffffffff0000ffffffffffff0000ffffffffffff01d301d301d301d301d301d301d301d301d301d301d301d301d301d301d301d3ffffffffffffffffffffffffffffffff00000000000000000000ffff000000000012001200120012001200120012001200120012001200120012001200120012ffffffffffffffffffffffffffffffffffff0000000000000000000000000000003a003a003a003a003a003a003a003a003a003a003a003a003a003a003a003affffffffffffffffffffffffffffffff0000000000000000ffffffff000000000012001200120012001200120012001200120012001200120012001200120012ffffffffffffffffffffffffffffffff000000000000000000000000ffff00000012001200120012001200120012001200120012001200120012001200120012ffffffffffffffffffffffffffffffff0000ffffffffffff000000000000ffff0012001200120012001200120012001200120012001200120012001200120012ffffffffffffffffffffffffffffffff0000000000000000000000000000000001c101c101c101c101c101c101c101c101c101c101c101c101c101c101c101c1ffffffffffffffffffffffffffff00000000000000000000ffffffff0000000001c101c101c101c101c101c101c101c101c101c101c101c101c101c101c101c1ffffffffffffffffffffffffffff000000000000000000000000ffffffff000001c101c101c101c101c101c101c101c101c101c101c101c101c101c101c101c1ffffffffffffffffffffffffffff00000000ffffffffffff0000ffff0000ffff01c101c101c101c101c101c101c101c101c101c101c101c101c101c101c101c1ffffffffffffffffffffffffffff000000000000000000000000ffff000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffff000000000000000000000000000000000000083a083a083a083a083a083a083a083a083a083a083a083a083a083a083a083affffffffffffffffffffffff0000ffffffffffffffffffffffffffff0000ffff
    | 14 => 0xfffdfffdfffdfffdfffdfffdfffdfffdfffdfffdfffdfffdfffdfffdfffdfffd000000000000000000000000ffff0000ffffffffffffffffffffffffffffffffffefffefffefffefffefffefffefffefffefffefffefffefffefffefffefffef000000000000000000000000ffff0000ffffffffffffffffffffffffffffffffffedffedffedffedffedffedffedffedffedffedffedffedffedffedffedffed000000000000000000000000ffff0000ffffffffffffffffffffffffffffffffff28ff28ff28ff28ff28ff28ff28ff28ff28ff28ff28ff28ff28ff28ff28ff28000000000000000000000000ffff0000ffff000000000000ffffffff00000000ffc5ffc5ffc5ffc5ffc5ffc5ffc5ffc5ffc5ffc5ffc5ffc5ffc5ffc5ffc5ffc5000000000000000000000000ffff0000ffffffffffffffff00000000fffffffff8edf8edf8edf8edf8edf8edf8edf8edf8edf8edf8edf8edf8edf8edf8edf8ed000000000000000000000000ffff00000000fffffffffffffffffffffffffffff800f800f800f800f800f800f800f800f800f800f800f800f800f800f800f800000000000000000000000000ffff000000000000000000000000000000000000173a173a173a173a173a173a173a173a173a173a173a173a173a173a173a173affffffffffffffffffffffff0000ffffffff000000000000ffffffffffff000017d717d717d717d717d717d717d717d717d717d717d717d717d717d717d717d7ffffffffffffffffffffffff0000ffffffffffffffffffffffff0000ffffffff1712171217121712171217121712171217121712171217121712171217121712ffffffffffffffffffffffff0000ffffffff000000000000ffff0000ffff0000123a123a123a123a123a123a123a123a123a123a123a123a123a123a123a123affffffffffffffffffffffff0000ffff0000000000000000ffffffffffff000012d712d712d712d712d712d712d712d712d712d712d712d712d712d712d712d7ffffffffffffffffffffffff0000ffff0000ffffffffffffffff0000ffffffff1212121212121212121212121212121212121212121212121212121212121212ffffffffffffffffffffffff0000ffff0000000000000000ffff0000ffff00001200120012001200120012001200120012001200120012001200120012001200ffffffffffffffffffffffff000000000000ffffffffffffffff0000ffffffff1200120012001200120012001200120012001200120012001200120012001200ffffffffffffffffffffffff000000000000000000000000ffff0000ffff000007fb07fb07fb07fb07fb07fb07fb07fb07fb07fb07fb07fb07fb07fb07fb07fbffffffffffffffffffffffffffffffffffff000000000000ffffffff00000000
    | 15 => 0xf7c7f7c7f7c7f7c7f7c7f7c7f7c7f7c7f7c7f7c7f7c7f7c7f7c7f7c7f7c7f7c7ffffffffffffffffffffffffffffffff000000000000000000000000ffff0000f0f7f0f7f0f7f0f7f0f7f0f7f0f7f0f7f0f7f0f7f0f7f0f7f0f7f0f7f0f7f0f7ffffffffffffffffffffffffffff00000000000000000000ffffffffffff0000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000ffffffffffffffffffffffffffff000000000000000000000000000000000000ff3eff3eff3eff3eff3eff3eff3eff3eff3eff3eff3eff3eff3eff3eff3eff3effffffffffffffffffffffff0000ffffffffffffffffffffffff0000fffffffffefffefffefffefffefffefffefffefffefffefffefffefffefffefffefffeffffffffffffffffffffffffff0000ffffffffffffffffffffffff0000fffffffffe3efe3efe3efe3efe3efe3efe3efe3efe3efe3efe3efe3efe3efe3efe3efe3effffffffffffffffffffffff0000ffffffffffffffffffffffff0000fffffffffe38fe38fe38fe38fe38fe38fe38fe38fe38fe38fe38fe38fe38fe38fe38fe38ffffffffffffffffffffffff0000ffffffff000000000000ffff000000000000fe06fe06fe06fe06fe06fe06fe06fe06fe06fe06fe06fe06fe06fe06fe06fe06ffffffffffffffffffffffff0000ffffffffffffffffffff00000000fffffffff83ef83ef83ef83ef83ef83ef83ef83ef83ef83ef83ef83ef83ef83ef83ef83effffffffffffffffffffffff000000000000ffffffffffffffff0000fffffffff800f800f800f800f800f800f800f800f800f800f800f800f800f800f800f800ffffffffffffffffffffffff0000000000000000000000000000000000000000efffefffefffefffefffefffefffefffefffefffefffefffefffefffefffefffffffffffffffffffffffffffffffffffffffffffffffffff0000ffff0000ffffedffedffedffedffedffedffedffedffedffedffedffedffedffedffedffedffffffffffffffffffffffffffffffffffffffffffffffffff0000ffff0000ffffed38ed38ed38ed38ed38ed38ed38ed38ed38ed38ed38ed38ed38ed38ed38ed38ffffffffffffffffffffffffffffffffffff0000000000000000ffff00000000edc7edc7edc7edc7edc7edc7edc7edc7edc7edc7edc7edc7edc7edc7edc7edc7ffffffffffffffffffffffffffffffffffffffffffffffff000000000000ffffe8ffe8ffe8ffe8ffe8ffe8ffe8ffe8ffe8ffe8ffe8ffe8ffe8ffe8ffe8ffe8ffffffffffffffffffffffffffffff00000000ffffffffffff0000ffff0000ffffe800e800e800e800e800e800e800e800e800e800e800e800e800e800e800e800ffffffffffffffffffffffffffff000000000000000000000000000000000000
    | 16 => 0xf8fff8fff8fff8fff8fff8fff8fff8fff8fff8fff8fff8fff8fff8fff8fff8ffffffffffffffffffffffffffffff00000000fffffffffffffffffffffffffffff838f838f838f838f838f838f838f838f838f838f838f838f838f838f838f838ffffffffffffffffffffffffffff00000000000000000000ffffffff00000000f810f810f810f810f810f810f810f810f810f810f810f810f810f810f810f810ffffffffffffffffffffffffffff000000000000000000000000000000000000f800f800f800f800f800f800f800f800f800f800f800f800f800f800f800f800ffffffffffffffffffffffffffff00000000000000000000ffff000000000000f800f800f800f800f800f800f800f800f800f800f800f800f800f800f800f800ffffffffffffffffffffffffffff00000000ffffffffffff0000ffff0000fffff800f800f800f800f800f800f800f800f800f800f800f800f800f800f800f800ffffffffffffffffffffffffffff000000000000000000000000ffff00000000f808f808f808f808f808f808f808f808f808f808f808f808f808f808f808f808ffffffffffffffffffffffffffff000000000000000000000000000000000000f8c7f8c7f8c7f8c7f8c7f8c7f8c7f8c7f8c7f8c7f8c7f8c7f8c7f8c7f8c7f8c7ffffffffffffffffffffffffffff00000000ffffffffffff00000000fffffffff802f802f802f802f802f802f802f802f802f802f802f802f802f802f802f802ffffffffffffffffffffffffffff000000000000000000000000000000000000f800f800f800f800f800f800f800f800f800f800f800f800f800f800f800f800ffffffffffffffffffffffffffff0000000000000000000000000000ffff0000f8c1f8c1f8c1f8c1f8c1f8c1f8c1f8c1f8c1f8c1f8c1f8c1f8c1f8c1f8c1f8c1ffffffffffffffffffffffffffff000000000000000000000000000000000000f800f800f800f800f800f800f800f800f800f800f800f800f800f800f800f800ffffffffffffffffffffffffffff00000000ffffffffffff000000000000fffff800f800f800f800f800f800f800f800f800f800f800f800f800f800f800f800ffffffffffffffffffffffffffff000000000000000000000000000000000000f7fff7fff7fff7fff7fff7fff7fff7fff7fff7fff7fff7fff7fff7fff7fff7ffffffffffffffffffffffffffffffffff0000000000000000ffffffffffff0000f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7ffffffffffffffffffffffffffffffff0000000000000000ffffffffffff0000f730f730f730f730f730f730f730f730f730f730f730f730f730f730f730f730ffffffffffffffffffffffffffffffff0000000000000000ffffffff00000000
    | 17 => 0xfa00fa00fa00fa00fa00fa00fa00fa00fa00fa00fa00fa00fa00fa00fa00fa00ffffffffffffffffffffffffffff00000000000000000000ffffffffffff0000fac7fac7fac7fac7fac7fac7fac7fac7fac7fac7fac7fac7fac7fac7fac7fac7ffffffffffffffffffffffffffff00000000ffffffffffffffff0000fffffffffa00fa00fa00fa00fa00fa00fa00fa00fa00fa00fa00fa00fa00fa00fa00fa00ffffffffffffffffffffffffffff00000000000000000000ffff0000ffff0000fa00fa00fa00fa00fa00fa00fa00fa00fa00fa00fa00fa00fa00fa00fa00fa00ffffffffffffffffffffffffffff000000000000000000000000000000000000f9cff9cff9cff9cff9cff9cff9cff9cff9cff9cff9cff9cff9cff9cff9cff9cfffffffffffffffffffffffffffff0000ffffffffffffffff0000fffffffffffff9c9f9c9f9c9f9c9f9c9f9c9f9c9f9c9f9c9f9c9f9c9f9c9f9c9f9c9f9c9f9c9ffffffffffffffffffffffffffff0000ffffffffffffffff0000ffff0000fffff9fff9fff9fff9fff9fff9fff9fff9fff9fff9fff9fff9fff9fff9fff9fff9ffffffffffffffffffffffffffffff00000000fffffffffffffffffffffffffffff9c7f9c7f9c7f9c7f9c7f9c7f9c7f9c7f9c7f9c7f9c7f9c7f9c7f9c7f9c7f9c7ffffffffffffffffffffffffffff00000000ffffffffffff0000fffffffffffff9c1f9c1f9c1f9c1f9c1f9c1f9c1f9c1f9c1f9c1f9c1f9c1f9c1f9c1f9c1f9c1ffffffffffffffffffffffffffff000000000000000000000000ffff00000000f900f900f900f900f900f900f900f900f900f900f900f900f900f900f900f900ffffffffffffffffffffffffffff000000000000000000000000000000000000f8fff8fff8fff8fff8fff8fff8fff8fff8fff8fff8fff8fff8fff8fff8fff8ffffffffffffffffffffffffffffff0000fffffffffffffffffffffffffffffffff838f838f838f838f838f838f838f838f838f838f838f838f838f838f838f838ffffffffffffffffffffffffffff0000ffffffffffffffffffffffff0000fffff800f800f800f800f800f800f800f800f800f800f800f800f800f800f800f800ffffffffffffffffffffffffffff0000ffff0000000000000000ffff00000000f8cff8cff8cff8cff8cff8cff8cff8cff8cff8cff8cff8cff8cff8cff8cff8cfffffffffffffffffffffffffffff0000ffffffffffffffff00000000fffffffff808f808f808f808f808f808f808f808f808f808f808f808f808f808f808f808ffffffffffffffffffffffffffff0000ffffffffffffffff000000000000fffff800f800f800f800f800f800f800f800f800f800f800f800f800f800f800f800ffffffffffffffffffffffffffff0000ffff0000000000000000000000000000
    | 18 => 0xf8dff8dff8dff8dff8dff8dff8dff8dff8dff8dff8dff8dff8dff8dff8dff8dfffffffffffffffffffffffffffffffffffffffffffffffff00000000fffffffff81af81af81af81af81af81af81af81af81af81af81af81af81af81af81af81affffffffffffffffffffffffffffffffffffffffffffffff000000000000fffff808f808f808f808f808f808f808f808f808f808f808f808f808f808f808f808ffffffffffffffffffffffffffffffffffffffffffffffff000000000000fffff8fff8fff8fff8fff8fff8fff8fff8fff8fff8fff8fff8fff8fff8fff8fff8ffffffffffffffffffffffffffffffffff0000fffffffffffffffffffffffffffff83af83af83af83af83af83af83af83af83af83af83af83af83af83af83af83affffffffffffffffffffffffffffffff0000000000000000ffffffff00000000f8d7f8d7f8d7f8d7f8d7f8d7f8d7f8d7f8d7f8d7f8d7f8d7f8d7f8d7f8d7f8d7ffffffffffffffffffffffffffffffff0000ffffffffffff00000000fffffffff812f812f812f812f812f812f812f812f812f812f812f812f812f812f812f812ffffffffffffffffffffffffffffffff00000000000000000000000000000000f800f800f800f800f800f800f800f800f800f800f800f800f800f800f800f800ffffffffffffffffffffffffffffffff0000000000000000ffff000000000000f800f800f800f800f800f800f800f800f800f800f800f800f800f800f800f800ffffffffffffffffffffffffffffffff00000000000000000000ffff00000000f800f800f800f800f800f800f800f800f800f800f800f800f800f800f800f800ffffffffffffffffffffffffffffffff000000000000000000000000ffff0000f800f800f800f800f800f800f800f800f800f800f800f800f800f800f800f800ffffffffffffffffffffffffffffffff00000000000000000000000000000000fbc7fbc7fbc7fbc7fbc7fbc7fbc7fbc7fbc7fbc7fbc7fbc7fbc7fbc7fbc7fbc7ffffffffffffffffffffffffffff00000000fffffffffffffffffffffffffffffbc1fbc1fbc1fbc1fbc1fbc1fbc1fbc1fbc1fbc1fbc1fbc1fbc1fbc1fbc1fbc1ffffffffffffffffffffffffffff00000000000000000000ffffffffffff0000fa08fa08fa08fa08fa08fa08fa08fa08fa08fa08fa08fa08fa08fa08fa08fa08ffffffffffffffffffffffffffff0000ffffffffffffffffffff0000fffffffffafffafffafffafffafffafffafffafffafffafffafffafffafffafffafffaffffffffffffffffffffffffffffff00000000fffffffffffffffffffffffffffffa38fa38fa38fa38fa38fa38fa38fa38fa38fa38fa38fa38fa38fa38fa38fa38ffffffffffffffffffffffffffff00000000000000000000ffffffffffff0000
    | 19 => 0xff38ff38ff38ff38ff38ff38ff38ff38ff38ff38ff38ff38ff38ff38ff38ff38ffffffffffffffffffffffffffffffffffff000000000000ffffffff00000000ffd7ffd7ffd7ffd7ffd7ffd7ffd7ffd7ffd7ffd7ffd7ffd7ffd7ffd7ffd7ffd7ffffffffffffffffffffffffffffffffffffffffffffffff00000000ffffffffffc7ffc7ffc7ffc7ffc7ffc7ffc7ffc7ffc7ffc7ffc7ffc7ffc7ffc7ffc7ffc7ffffffffffffffffffffffffffffffffffffffffffffffffffff0000ffffffffff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ffffffffffffffffffffffffffffffffffff000000000000ffff0000ffff0000ffc9ffc9ffc9ffc9ffc9ffc9ffc9ffc9ffc9ffc9ffc9ffc9ffc9ffc9ffc9ffc9ffffffffffffffffffffffffffffffffffffffffffffffff0000ffff0000ffffffc7ffc7ffc7ffc7ffc7ffc7ffc7ffc7ffc7ffc7ffc7ffc7ffc7ffc7ffc7ffc7ffffffffffffffffffffffffffffffffffffffffffffffff0000ffffffffffffffc1ffc1ffc1ffc1ffc1ffc1ffc1ffc1ffc1ffc1ffc1ffc1ffc1ffc1ffc1ffc1ffffffffffffffffffffffffffffffffffff0000000000000000ffff00000000ffcfffcfffcfffcfffcfffcfffcfffcfffcfffcfffcfffcfffcfffcfffcfffcfffffffffffffffffffffffffffffffffffffffffffffffff00000000ffffffffff08ff08ff08ff08ff08ff08ff08ff08ff08ff08ff08ff08ff08ff08ff08ff08ffffffffffffffffffffffffffffffffffffffffffffffff000000000000ffffffc7ffc7ffc7ffc7ffc7ffc7ffc7ffc7ffc7ffc7ffc7ffc7ffc7ffc7ffc7ffc7ffffffffffffffffffffffffffffffffffffffffffffffff00000000ffffffffff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ffffffffffffffffffffffffffffffffffff0000000000000000000000000000fff7fff7fff7fff7fff7fff7fff7fff7fff7fff7fff7fff7fff7fff7fff7fff7ffffffffffffffffffffffffffffffff0000000000000000ffffffffffff0000fdfffdfffdfffdfffdfffdfffdfffdfffdfffdfffdfffdfffdfffdfffdfffdffffffffffffffffffffffffffffffffffffffffffffffffff0000ffff0000fffffa3afa3afa3afa3afa3afa3afa3afa3afa3afa3afa3afa3afa3afa3afa3afa3affffffffffffffffffffffffffffffff0000000000000000ffffffffffff0000fad7fad7fad7fad7fad7fad7fad7fad7fad7fad7fad7fad7fad7fad7fad7fad7ffffffffffffffffffffffffffffffff0000ffffffffffffffff0000fffffffffa12fa12fa12fa12fa12fa12fa12fa12fa12fa12fa12fa12fa12fa12fa12fa12ffffffffffffffffffffffffffffffff0000000000000000ffff0000ffff0000
    | 20 => 0xff3aff3aff3aff3aff3aff3aff3aff3aff3aff3aff3aff3aff3aff3aff3aff3affffffffffffffffffffffffffffffffffff000000000000ffffffff00000000ff38ff38ff38ff38ff38ff38ff38ff38ff38ff38ff38ff38ff38ff38ff38ff38ffffffffffffffffffffffffffffffffffff000000000000ffffffffffff0000fff9fff9fff9fff9fff9fff9fff9fff9fff9fff9fff9fff9fff9fff9fff9fff9ffffffffffffffffffffffffffffffffffff000000000000ffffffff00000000ff38ff38ff38ff38ff38ff38ff38ff38ff38ff38ff38ff38ff38ff38ff38ff38ffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000ffff
    | _ => 0
  (limb >>> ((i % 16) * 512)) % 13407807929942597099574024998205846127479365820592393377723561443721764030073546976801874298166903427690031858186486050853753882811946569946433649006084096

def gBlankProofImage (i : Nat) : Nat :=
  let limb : Nat := match i / 455 with
    | 0 => 0x32d94bf5f2c962c25e2ed86bd64b2182c05d2e16eb95b2d58eb057b158cc45a2cd5cac56aad3e9e4a2392c9949a493a9c4da5d2a9848a411e8d4d231164c258a84e361a8b83c1b0d07438191d85872151f8607a17091208e24118c81c0d06118440b051282813248984a34198b422100791484412210c803a1c0f87829140dc42200f8c4602f160ac1206028200e01018000802a1d0a83409fcfa7b3c9dcea73389bcda6b3499cca633097cba5b2c95caa532893c9a4b2491c8a43208fc7a3b1c8dc6a33188bc5a2b1489c4a231087c3a1b0c85c2a130883c1a0b0481c0a03007fbf9fafc7dbe9f2f87bbd9eaf479bc9e2f077bb9daec75ba9d2e873b99cae471b89c2e06fb79badc6db69b2d86bb59aad469b49a2d067b399acc65b2992c863b198ac461b0982c05faf97abc5dae972b85bad96ab459ac962b057ab95aac55aa952a853a994aa451a8942a04fa793a9c4da6932984ba592a9449a49229047a391a8c45a29128843a190a8441a0902803f9f8fa7c3d9e8f2783b9d8ea74399c8e270379b8da6c359a8d26833998ca6431988c2602f978ba5c2d968b2582b958aa5429948a250279389a4c259289248239188a442190882401f8f87a3c1d8e872381b8d86a34198c86230178b85a2c158a85228138984a241188842200f8783a1c0d86832180b8582a14098482210078381a0c058281208038180a04018080200
    | 1 => 0x1188e407dbe9f0f91e8f2690280bfe003f1f4cde8f2798ec74ee77bb5d6ec1c8e2633298391cae34ca625f2e96b3da0ce6d30586c26016cba5c2d0ddb8dd6d9f0f72c954ae53269449e4ad86bb65acbf5d2e56eb85f2f576bc5b2d16ab31a0c46c301a8cc642f9128d44964ac9246a95425cf5218f4823f1d8e389c2a153a99229348251248f160b45c2b8dc69108643a14f2788ac4a291189c419acc50211065929960a4572b154a851281b0da6b1309042221009c4a230fc6631178b351a6d5691dcea73391c4e0763a1bcdc29150a21f0883c1a170482c3a1b0c84c2a06f77b3f9faf1783a9d2d1582b964ad562c55eab462351c8b2713c9a6535190d263339a0cc620f050220b070240e08030143a040187020020d034001b008642e180b0542612078281941a050e853f8cc562932964ae432087c3a67349dc6e352491c7e75398c45e272785c2a5f2e914e26f2d894461331984fa552986cf679288f47619369ac5a212692c7211058241e0d037abd1e6f1793c1deee76bb1d4eb74c0a03007f3fdfafc7dbe9f2f77c3d9148843a250c854220dc0dd6cb7db8db6ab79a6d469369aed86b34554a95429d4c82409dcec6d349a8d0793e1d4e8803f9e0f67a399c0e471379b8ce663f1f4d86b3298cc8626833d9ccd6629546a451281426130164b05727970a8562e954be5b2d14ca4512f1409c4d74395cee67238dc4e1
    | 2 => 0x45a211c92c0dd6e9793c1fefd7c3d9a26c329f8c6643e9acc44e281789a8c4d22d5cc5563195ab4622cd5645148845831048140c08039080203208800043180088804200e0743e1e0a06e1f158be713a9f4f66c6141201cecb64a7d3a4c22bd5f93b452254aa44e5026e602f9f98a4820b81beaaa0ce5bc813f909d0e6a1b299044a14f18c9e4d90e7f352f1f58ec44d12c8c472512481337a3c876f31d3b9deed758e5d8387dbe9f03d7c8f2690280bfc7f001f46d10868d21d0a793c4bd9ec1973419c5b96970ba5a6d30986c01bc8946a24b2562b122c94cd8241308508cd2c14a291141b3140572a158aa51280884113881b4d627118943edc6eb6cf87b922a646a83d25e33183b9d4e629699c0e4d438c5daad23b1d0df16370a85131724ca60e571a65312c952fd743418b5d6eb86c2e657296cb597cbb5e2f56cb4930d86127944956ab31a8c8662f90c79222c53b8926909047e3aa1533852892478b6382e15c3e104e32ac15c8c0f02c1c1408825e20675015ee077f020070b821a4c6ac0d03401053386c03070e8120c6a322c95a8d0e040050e84c2a1b0c81bc1d2f67e93c9ad134198c4b157aad1c8b0c8582a170c028240c0983e7d3d9c4ea6d43a14f277409bd06733f9abf1eae774399c0df6f32d92ca643198ac76229548aa4fa75389e4da69148930980be5e41200fc813f9f498452210c90412112c9449
    | 3 => 0x2c0682608b894e9c484f23ae15328536984ba551e8d16842510c63abc92331283db8df6db09792f67cb99cbb2b4fa54c960ae828d85cae1aeb794b69acc8602da1ab52504e36869dc6912852e1527518401cc480e6a1c4e4d3384e62ede691fcf47b3c1bccf0b240364f13851b8cc471908c19388914c16cd4216ca53796c4540cc4197cb451114248c0a9b42118ae361949c45160c4522104bfc10f803bac0af20300e4d06632b4c8431800a0eb4220120a4200c118aac3f18ca041100026b1c92c5a21037ebd9d2f04d22da2c459aacfa6b311789a401f0f0703a158dc5e280fc662b219643e83408a4ca8520a1cae7f0e77c09108a43b81bad9411dd0276349a8da6852a8da0612c960c05727ba1ca9f4f2511ccb5fac994be589303c1b0d0d8381d258a84e2e1a865dced753b0721599bd5e8f1798ec2d3480bfa003f0c3edf8fa7bbe47a178dcee348644a14b8549248e3ea9552a1aa753c9f0e8934b26524126e37db6c25e4ea31398bc2e27278534da8de69200e670389c8fe783d1ecde6737198480e240348e231903244a451174ab2f9733d9c565dce2253796c46128441a819acc2996ca45f2d14416222302a633073b91cce361af67b1e9e476510c53a9942e270a75229c4826d2e954c23d1ab063abc4c34088b42049128cc1f3e954a61ad76c369acc960ae970b75cb2180b65a85094139b4220b049341a0f35
    | 4 => 0x3a5e08b68aac9a6230a093ecb264e2748073cf53b3e64cd88aee7da22368697b3d83152cc48a624131b0432454b7232773ac60e62998b92431e488b258bf1a4a9743187878160e5804429082719518ae04bbdda3975ba80af599bd076f278819f8fa1ebe1ee07814d2023f7fbf8108a9da250f1a42b4ce0a55227147225116cb0846694926a77124006d097339aeb7a01826e5f241f98a412e1765a5a8a15ca8552b44506a0661444450101a4350b06c10c6ac002aa46a86a1c5c0df6eb6ce4b8a0a0672de3f908f2783d1f0f6766a9d22ed23786ccf0500ba1cd3272cc1c6d85cd093d3c4db1886964aa5d3298902523e928ea854ce1478b46d26181a9641c468420c645680a86ca6411184c36d30256d95f2ed78bd94b596cb40ec1c093f259188ec72492a6a5e3ea698840760e1e63a7c8f2003e1b9b44f1311896206b0f8a8dd16140ba382b1ac9c652819ad64ab317c389e68472c432150b05c31090504a1466064315e0f8684e06e9783d9fa4d6898916ab90cb2331587a7d96bf44208ee612c9303d0277cc9d0e552a8cb1429027928b2350d838e06eb42872b6cb297c1d4521e82813b06e811434980ae1a9fc391cb1369a09e4b170d454270ccd202fe1fc0030fb7e3e9ee3d7c85ddced750e5d81599bd5e8f11dbcc2d3173b9260e671b0d7b24549d646aa5424e3e994b249aa7c3c9d0252252288ba559ec793a91
    | 5 => 0x9f65985044c90cb17e888a966327787879f6ee73cc5c924549d67a9d8f2446826580465ecf6e4f992c1952e8291b434e2245305ce900248c1cc1d36228b0626c108a6108c57138ca097e3e87af77c01e0534808fdfcff043bdda39753ac0af599bd076f179019d13272b9a60e36c2e54aa32c29244a249a71c4a74816d9a842900d552354350e3424f4812836591a838994b47d253c4da612a978eb8542a6478b51a106310e4c30832b4c802684b99cd75bb81badf6dae0e543654adb2be0eb0d7abb612f190da604a5acb6222d20e044521e76898d215a670a0182285734868ba552b170a9372fcb4b51150331065111122160d629f882501041158630050502760d9f0f2d53a4e5bc7f3d1ecf117691bcce42828067e4b170d4da27154391cb1279a032f90bc0030ec0abcc2c1263926503312c315e0f252d61a13234241447938ca262337428cc0c9aa69885e3e900783e1c0ea382b1bc95662f881ac3f161440decfd
    | _ => 0
  (limb >>> ((i % 455) * 9)) % 512

def gBlankProofBack : Nat → Nat
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | 3 => 4
  | 4 => 3
  | 5 => 5
  | 6 => 6
  | 7 => 7
  | _ => 0

def gBlankProofMask : Nat → Nat
  | 0 => 0xffffffffffff000000000000ffff
  | 1 => 0xc100c100c100c100c100c100c100c100c100c100c100c100c100c100c100c10000000000000000000000000000000000000000000000000000000000000000
  | 2 => 0xffff0000
  | 3 => 0x20002000200020002000200020002000200020002000200020002000200020000000000000000000000000000000000000000000000000000000000000000
  | 4 => 0x40004000400040004000400040004000400040004000400040004000400040000000000000000000000000000000000000000000000000000000000000000
  | 5 => 0x80008000800080008000800080008000800080008000800080008000800080000000000000000000000000000000000000000000000000000000000000000
  | 6 => 0xffff00000000
  | 7 => 0xffff000000000000
  | 8 => 0x100010001000100010001000100010001000100010001000100010001000100000000000000000000000000000000000000000000000000000000000000000
  | 9 => 0x200020002000200020002000200020002000200020002000200020002000200000000000000000000000000000000000000000000000000000000000000000
  | 15 => 0xffff0000000000000000000000000000
  | 16 => 0x1000100010001000100010001000100010001000100010001000100010001000000000000000000000000000000000000000000000000000000000000000000
  | 17 => 0x2000200020002000200020002000200020002000200020002000200020002000000000000000000000000000000000000000000000000000000000000000000
  | 18 => 0xffff00000000000000000000000000000000
  | 19 => 0x4000400040004000400040004000400040004000400040004000400040004000000000000000000000000000000000000000000000000000000000000000000
  | 20 => 0x8000800080008000800080008000800080008000800080008000800080008000000000000000000000000000000000000000000000000000000000000000000
  | 21 => 0xffff000000000000000000000000000000000000
  | 22 => 0x10001000100010001000100010001000100010001000100010001000100010000000000000000000000000000000000000000000000000000000000000000000
  | 23 => 0xffffffffffffffffffffffff0000000000000000000000000000000000000000
  | 24 => 0xe000e000e000e000e000e000e000e000e000e000e000e000e000e000e000e0000000000000000000000000000000000000000000000000000000000000000000
  | _ => 0

def gBlankProofTerms : Nat → List CellTerm
  | 0 => [(0, gBlankProofMask 0), (256, gBlankProofMask 1), (16, gBlankProofMask 2), (257, gBlankProofMask 3), (258, gBlankProofMask 4), (259, gBlankProofMask 5), (32, gBlankProofMask 6), (48, gBlankProofMask 7), (260, gBlankProofMask 8), (261, gBlankProofMask 9), (112, gBlankProofMask 15), (264, gBlankProofMask 16), (265, gBlankProofMask 17), (128, gBlankProofMask 18), (266, gBlankProofMask 19), (267, gBlankProofMask 20), (144, gBlankProofMask 21), (268, gBlankProofMask 22), (160, gBlankProofMask 23), (269, gBlankProofMask 24)]
  | 1 => [(0, gBlankProofMask 2), (256, gBlankProofMask 3), (16, gBlankProofMask 0), (257, gBlankProofMask 1), (258, gBlankProofMask 4), (259, gBlankProofMask 17), (32, gBlankProofMask 18), (48, gBlankProofMask 15), (260, gBlankProofMask 16), (261, gBlankProofMask 19), (112, gBlankProofMask 7), (264, gBlankProofMask 8), (265, gBlankProofMask 5), (128, gBlankProofMask 6), (266, gBlankProofMask 9), (267, gBlankProofMask 22), (144, gBlankProofMask 23), (268, gBlankProofMask 20), (160, gBlankProofMask 21), (269, gBlankProofMask 24)]
  | 2 => [(0, gBlankProofMask 6), (256, gBlankProofMask 5), (16, gBlankProofMask 7), (257, gBlankProofMask 8), (258, gBlankProofMask 9), (259, gBlankProofMask 1), (32, gBlankProofMask 0), (48, gBlankProofMask 2), (260, gBlankProofMask 3), (261, gBlankProofMask 4), (112, gBlankProofMask 21), (264, gBlankProofMask 20), (265, gBlankProofMask 22), (128, gBlankProofMask 23), (266, gBlankProofMask 24), (267, gBlankProofMask 16), (144, gBlankProofMask 15), (268, gBlankProofMask 17), (160, gBlankProofMask 18), (269, gBlankProofMask 19)]
  | 3 => [(0, gBlankProofMask 7), (256, gBlankProofMask 8), (16, gBlankProofMask 6), (257, gBlankProofMask 5), (258, gBlankProofMask 9), (259, gBlankProofMask 22), (32, gBlankProofMask 23), (48, gBlankProofMask 21), (260, gBlankProofMask 20), (261, gBlankProofMask 24), (112, gBlankProofMask 2), (264, gBlankProofMask 3), (265, gBlankProofMask 1), (128, gBlankProofMask 0), (266, gBlankProofMask 4), (267, gBlankProofMask 17), (144, gBlankProofMask 18), (268, gBlankProofMask 16), (160, gBlankProofMask 15), (269, gBlankProofMask 19)]
  | 4 => [(0, gBlankProofMask 18), (256, gBlankProofMask 17), (16, gBlankProofMask 15), (257, gBlankProofMask 16), (258, gBlankProofMask 19), (259, gBlankProofMask 3), (32, gBlankProofMask 2), (48, gBlankProofMask 0), (260, gBlankProofMask 1), (261, gBlankProofMask 4), (112, gBlankProofMask 23), (264, gBlankProofMask 22), (265, gBlankProofMask 20), (128, gBlankProofMask 21), (266, gBlankProofMask 24), (267, gBlankProofMask 8), (144, gBlankProofMask 7), (268, gBlankProofMask 5), (160, gBlankProofMask 6), (269, gBlankProofMask 9)]
  | 5 => [(0, gBlankProofMask 15), (256, gBlankProofMask 16), (16, gBlankProofMask 18), (257, gBlankProofMask 17), (258, gBlankProofMask 19), (259, gBlankProofMask 20), (32, gBlankProofMask 21), (48, gBlankProofMask 23), (260, gBlankProofMask 22), (261, gBlankProofMask 24), (112, gBlankProofMask 0), (264, gBlankProofMask 1), (265, gBlankProofMask 3), (128, gBlankProofMask 2), (266, gBlankProofMask 4), (267, gBlankProofMask 5), (144, gBlankProofMask 6), (268, gBlankProofMask 8), (160, gBlankProofMask 7), (269, gBlankProofMask 9)]
  | 6 => [(0, gBlankProofMask 23), (256, gBlankProofMask 22), (16, gBlankProofMask 21), (257, gBlankProofMask 20), (258, gBlankProofMask 24), (259, gBlankProofMask 8), (32, gBlankProofMask 7), (48, gBlankProofMask 6), (260, gBlankProofMask 5), (261, gBlankProofMask 9), (112, gBlankProofMask 18), (264, gBlankProofMask 17), (265, gBlankProofMask 16), (128, gBlankProofMask 15), (266, gBlankProofMask 19), (267, gBlankProofMask 3), (144, gBlankProofMask 2), (268, gBlankProofMask 1), (160, gBlankProofMask 0), (269, gBlankProofMask 4)]
  | 7 => [(0, gBlankProofMask 21), (256, gBlankProofMask 20), (16, gBlankProofMask 23), (257, gBlankProofMask 22), (258, gBlankProofMask 24), (259, gBlankProofMask 16), (32, gBlankProofMask 15), (48, gBlankProofMask 18), (260, gBlankProofMask 17), (261, gBlankProofMask 19), (112, gBlankProofMask 6), (264, gBlankProofMask 5), (265, gBlankProofMask 8), (128, gBlankProofMask 7), (266, gBlankProofMask 9), (267, gBlankProofMask 1), (144, gBlankProofMask 0), (268, gBlankProofMask 3), (160, gBlankProofMask 2), (269, gBlankProofMask 4)]
  | _ => []

def gBlankProofCount : Nat → Nat
  | 6 => 24
  | 7 => 184
  | 8 => 194
  | 9 => 47
  | 10 => 2
  | _ => 0

def gBlankProofBase : Nat → Nat
  | 6 => 0
  | 7 => 24
  | 8 => 208
  | 9 => 402
  | 10 => 449
  | _ => 0

def gBlankProofState (i : Nat) : Nat :=
  let limb : Nat := match i / 50 with
    | 0 => 0x8f300e052208681400004116e702c104220a000023cb738148861a05000011e5c9c0a4410d0280000953152070290681400004a9a69029104340a000023cb73f1c0a41a0500001265ba4100520d02800008f2dd087020868140000479ae7029104340a0000208b74e1c0a4280500001045ba70e0520e82800008f2f8e052208681400004796e7529104340a000023cb738158821a05000011e5b9c0a44a0d02800008f2dce055208681400004816e7029104340a000023cbd38148821a05000011e5b9c0a4480d0280000822dd38702a0680200004796e7029110340a0000224b7481c0841a05000011e5d1c0a4410d02800008f2dce053208681400004796e7229104340a0000001285fa410052050000000822fd3480290280000004117e9c3e94814000000252bf4e1c0a40a00000011e642fce0520500000008936d20800d02800009ec556e9c3816014000048e24b755a00340a0000000008f4497e80050000000964797e80290280000004117e9c40160140000000011e5fa00e85200000011e6f2fd00520500000008f2fd769c38148000000479b8bf401481400000023cbf43200a40a00000011e5fa00e8520500000008f4497e80290280000004aa3cbf401481400000023cb7401dcb00a00000011e5fa00ee520500000008f4257e802902800000047a1ebf4014814000000254df48148340a
    | 1 => 0x822fd56903814814000048d6e9c38148340a0000208b74e1c0a41a020000104722fd3870290280000892dd2086400681400004117e9043200a40a0000208bf4e218e052050000112722dd20800d02800008f2dd0c802906814000047a24b740148340a0000208bf48200b0520500001045fa70e058290280000892ed6e90400681400004117e90401d0a40a0000208bf5da70e05205000011e5ba00e8520d0280000892dd20802c06814000044a08bf48200a40a0000208bf4e1d0e0520500001125ba7120800d0280000892dd20803006814000046208bf48200a40a00002551e5ba00a41a05000011264add20800d0280000822fd20803b9481400004117e9c4a9c0a40a000023cb7401dca41a0500001045fa410060290280000822fd38703014814000044208bf48200a40a0000221045fa70e0520500001125ba41004d0d02800008f2dcde52208681400000023d105f9c0a40a0000000b74e1c0b04d0500001045fa410052260280000822fd38702913014000042608bf48200a40a0000213045fa70e0520500001125ba70e04c0d0280000892dd2080260681400004da24b748200340a000027b125b9c0821a0500001045ba4100580f8280000822fd20802907c1400004496e904007c340a0000208b74e1c0b01f0500001045fa70e0520f8280000892dd3870230681400004496e9040118340a
    | 2 => 0x8f4497e70208681400004796e742c104340a0000001185ba70e058050000104732fd3870290280000823797e90401481400000023cbf4e1c0a40a0000224b748229001a050000000892dd38702c0280000892dd38702c1481400000023cbf401c0a40a000023cbf5ba00e05205000011e5ba70e058290280000892fd6e9c381481400004797e90401c0a40a000023cbf5ba70e052050000000822fd5280290280000822dd38742c1481400004496e9c3a148340a000023cbb4e1c0a41a05000010468a4100582902800008234538702c14814000048e3cb748200340a0000247125ba00a41a05000010467a70e058290280000822ed38702c1481400004496e9c40148340a000023d045ba00b0520500001125fa4100520d02800008f2ed0070290681400004116e9c40160a40a000023cb74e1d0a41a05000011e5fa00e0520d0280000004d97e9c381481400000021eb74e1c0b00a000023cb7381488c1f0500000008aadd20800d0280000822ed38702907c1400004796e7429118340a0000224b7481d08c1a0500001125da40e0460d02800008f2ece0522306814000000212b74e1c0b00a0000212b74e1c0a41f05000011e5f9c0a44c0d0280000823b97e9040148140000411b8bf48200a40a000023cdc5ba00a41a05000011267add20800d0280000822fd5290401481400004117ea94e1c0a40a
    | 3 => 0x2dd3886381601400000016e9c3a1c0b00a0000000b74e1c0b04c0500000005ba70e0580f8280000823857e90401481400004117ea348200a40a0000208b74e1c0b02605000010474afd3870290280000822dd20802c0901400004f224b748200340a0000224b748200d81a0500000008aadd38702c0280000004f57e9c3814814000000208bf55a70a40a0000001045faad00520500001045fa410280290280000823017e9c381481400004496e9040a00340a0000208bf4822900520500001045fa953870290280000893816e90400681400004117eab48200a40a0000208bf55a70e0520500001125baad20800d0280000964117e90401481400004117e9e4e1c0a40a0000224b748209001a050000104762fd2080290280000823b17e9c381481400004496e9040100340a0000001127aadd001a050000000823ed7e9c29028000000449dc9040068140000479b88638104340a0000208bf48204e8520500000008f4117e8029028000082301769c3814814000000224b74e200340a0000271125ba41001a0500001045fa410480290280000004497690400681400004796e813a148340a000023cbf3a148821a05000011e5f9c0b0410d0280000004117e9c401481400004117e9f4e1c0a40a000022ab748200b01a05000011e5d9c0b0410d02800008f2ece8522086814000047a24bb38104340a
    | 4 => 0x11e5b9c0a44d208681400822dd20702088c340a0000221045fa40e052050026f10822dd2070290280110822dd20702c1481400002dd387029134340a004416e90381489a1a0500192b7481c0a44d0d02800b74e240e0522686814005ba41007029134340a004116e9038148821a050016e90419c0a4410d02800b7481c0c4522086814007aadce05226904340a002dd387029134821a050017e90381489a410d02800bb481c0a44d2086814005ba40e04d2088c340a0047a12b738148821a050023cb73814898410d028011e87adce0522086814009b4796e7029104340a00411809038148821a0500224b7481c0821f0d028011e5b9c0a4410f8681400822dce05220868220a004396e9038148821a0500214b7481c0a4410d02801045ca40e052208681400832dd207029104340a004796e7029104340a010021ab7481c0a4410d028010b5ba40e052208681400822e9207029104340a00411829038148821a0500208b8481c0a4410d02801055ba40e052208681400822dd20702a104340100411769038148821a0080208b7481c0b0410500401045ba70e0520d0280200892dd20702086814010000000b753270e0580500000005ba7110702c0280000002dd569c381601400000016ea44e1c0b00a0000000b74e1c0c2580500000005ba70e05a2c0280000003716e9c381601400000016ea34e1c0b00a
    | 5 => 0x11e5da40e0522086814000048d6e7029104340a0048e24b738148821a0500224f55b9c0a4410d02801125ba8ce052208681400892dd387029104340a00449dc9038148821a0500224cf481c0a4410d02801125fa40e052208681400892ed207029104340a002dd207029104781a0500208b7481c0a4460f82800009b2dd3870290681400004496e9038118340a000023cb7381488c1a05000013d5b9c0a4410d02801365ba70e05220868140087afd207029104340a000023cb738148981a0500212b7481c0a4460d02801095da40e0522086814008f3d56e7029104340a00479f6b738148821a0500208b7481c0a4410d01c01045ba40e052208680c0095371207029104340a00479b8b738148821a050023cb7549c0a4410d028011e5ba8ce05220868140091add207029104340a004116e9038148821a020023ce45b9c0a4410d028011e5ba18e052208681400952fd207029104340a004797eb738148821a050023cb7401c0a4410d028011e892dce052208681400952ed207029104340a0047976b738148821a050023cb73a1c0a4410d028011e5ba70e0522086814008f2dce05829104340a004aa3cb738148821a050023d185b9c0a4410d028011e5ba54e0522086814008f2dcee7029104340a004796e9238148821a050023cb738150a4410d02801408f2dce0522086814009bc796e7029104340a
    | 6 => 0x8f33ce0522086814008233d467029104340a000023d125b9c0821a05000011e5b9c0b0410d028013d5ba70e052208681400004796e8029104340a000023cbf38148821a0500258bf481c0a4410d02800008f2dce8522086814008f4116e7429104340a00411eab73a148821a0500208ee481d0a4410d02801045fa40e852208681400822ed207429104340a000023cbb38148821a0500208bf4e1c0a4410d028010477270e052208681400822ed387029104340a004116e7029104781a0500256bb481c0a4410d0280000952dd3870290681400004a96e9040148340a004a992b7481c0a41a05000011e5b9c0c0520d028012a5ba40e0602906814008c2dd207030148340a004a9eab738148821a0500254b74e1c0a4410d02800008c37120522086814008c3d56e7029104340a004616e9c38148821a0500230dc481c0a4410d02801185fa40e0522086814008c2ed207029104340a002dd207029104741a0500001045ba410058290280000822dd38702c1481400822dd389038160a40a004116e90401c0b05205000011e5ba70e0520d02800008f2dd20802906814008f2dd389038148340a0000224b748200a41a05000011e5ba00e0520d028011e5ba410070290681400892dd208038148340a0000224b7519c0821a050023cee481c0a4410d028011e72240e0522086814008f2fd207029104340a
    | 7 => 0x5baad3870290681400002dd4a9c38148340a000016e9f4e1c0a41a0500000b74f270e0520d028000064add20773814814000039d92b738148340a000016e9c481c0b0520500000005ba40e0522307c00005ba70e058208681400000026cb74e1c0a40a00001b8b74e1c0a41a0500000b754a70e0520d02800005ba8d3870290681400003916e9c38148340a000016e9c431c0a41a0500000c95ba70e0520d028000087add20702c1481400002ed6e9c38148340a000023cb738160a41a0500000b74e1c0a44c0d02800bb481c0a44c20868140087c116e90381483e0a000016e9c381488c1a050016e903814898460d02800b7481c0a44d208681400002dd38702907c340a002dd2080291043e1a050016e9c38148821f0d0280000004117e904014814000000208bf4e1c0a40a0000001125ba41001a05000013d5ba70e0520d028000091c496e702086814009ec796e7029104340a004c63cb738148821a05002491e5b9c0a4410d02801238f2dce05220868140090c796e7029104340a0047e3cb738148821a050023cb738148823c0d0280000893d56e7020868140000479f6b729104340a00411f6ee48148821a05000011e771c0a4410d02801047abb8e052208681400823bd207029104340a0000224b7549c0821a05000011e6e2dca4410d02800008f370e0522086814008233d208629104340a
    | 8 => 0x1045ba40e0522086814000044208b7481c0a40a0000208b7481c0a41f0500000005ba70e0520d02800005ba40e052268681400003256e9038148340a000016e9c481c0a41a0500000b7481c0a44c0d02800005ba40e052230681400003d56e7029104340a00001c8b738148821a0500000b7549c0a4410d02800005ba8ce052208681400002dd387029104340a00001dc9038148821a0500000e4481c0a4410d02800006e240e0522086814000033d207029104340a000017e9038148821a0500000bb481c0a4410d02800dc5ba40e0522086814005baa5207029104340a002dd469038148821a050016e90431c0a4410d02800b7481dce0522086814005ba40e87029104340a002dd207029130821a050016e9038148821f0d02800008f2dce052208681400823b9207029104340a00411c89038148821a0500208cf481c0a4410d02801045da40e0522086814008c2dd207029104340a004496e9038148821a050021eb7481c0a4410d02801095ba40e052208681504772dd207029104340a822dd469038148821a054116e90431c0a4410d02a08b7481c0b0522086815045ba40e05429104340a822dd207029134821a050016e90381489a410d02a08b7481c0a44c2086815045ba40e0522087c340a822dd207029104340a014116e9038148821a050040000000016e9c3816014000039d6e9c38148340a
    | 9 => 0x2dd207029104340a
    | _ => 0
  (limb >>> ((i % 50) * 81)) % 2417851639229258349412352

def gBlankProofJump (i : Nat) : Nat :=
  let limb : Nat := match i / 163 with
    | 0 => 0x18307825bb1a129c410464c781830781001760656ee092c2e82775940cac1e121bc0068a7503b783807bc6211d5d801a99500759400caf8c013bec08cf35003ce6802bd141154fb032f730196fec0cbb42015f2f0058b4823768c22394610dae3084f9682353a020b60608d371046ad484058ac11a7f208d15107e8e9801c7441f344a003ba807aef103c62441db40004064b0213dd01104581db4000461a7074fff839450404474a026b4c0728a08386e101ba6560b5d0c066a0103661bc1aa2500d1685066a010326ea418ae3c02c55c060b930093a9417bd320b956005ae860236fb016256603de7d056cf08117db415a24c0006930548018001a4c1523a20a564e022efa80d46c81424d209db25000fe10264b3012a9bc05df21022b6400d6a1412be4205dc89022e2f80d532012350e055d66046a7402250600aa23608525c040c1301f6f8c0caf8c0710c6022e5e81a5e340ea6d8071809022d8981a4cb00eba0a0454ac03cc3481d6ca80e3f8e0452d1036b470175a7c08bc8c06920302ebc4002351808be5e0692ec032be301150a00c394c05d12d022c6a01672440ab1f600c32701ea5580e714808201e0515d0026ed601245a407b12c045f6d020cd500f5868073b8204117e01efbc80e5c8006a6540314ba016def80a695804b7d2021cf400ef240064f9002aaee0114c3006dc900273d800b66e001ace
    | 1 => 0x2f4b78172ac00451fe034b2188177ac403bdc22d22c114fc081556700aa11822132b112b400885e8c0ab3ea21dd1f05ef4c82e6a1407a3f6219c780d210f88560d8422bb820dddd05e96f02e6a140519ae2092fb0b69980580dac40acf0201c140fe82907e7a48322784191eb20fa80085863b02c3eae1911910b8ae387c57e03db35a1e98ad0f2b768786cdc3bae1a1c547c0dce41871776c35ac5e1841f40ecbd906b67b00aa150089a0700e9a3006638802b4ea1d5b600068480046e003a299616036b0e6c1704039000bb84a0e0e5f0c05120483bf839249c16960b0accba85559242a340c1c547c0e0c9f05863b02bbfd01405800dec9e86b67b03526fa0ac9f10d6cf606a73d81086d418d2710aac9c04e74503739061b55200d8d9686b58bc3526fa1a56340d0b9201567d4333d2419519c09c93f0675954333d241958230c88c886358b82ab270060c1e0c4d7e861471030259801725a01ee9a83443441a359403d17a028faa00f74d42fa7a217978e02af560114c2c2eaea017197504ec3685b4cc0241dfc12206d0048588483bf82d3ab016550d09340405863b02baf521599750aae3f85440f029ad76149b580a2f2d84f7ebc282eac100e4009efd7840a40420c150100e4006045484e49f81c4bee0e0e5f07072f84e49f81811520c6f4d092c2e829801026ba000a2e6f0500bc821a4800c5a141314b1
    | 2 => 0x224ba41412ba0c4b6907245304115b82498b02f5d3e028cf48136f4c093f200021900114d681095080c0cce08262801fb2c010fe9c11b9fc043d570218c7810fcfc0860600471870469fc810fff811b9fc03f30f02bd96014fe5c0863e82f143b029fdd813dd405e28b404f7aa025b0b811e75011bd4a04315d0469b880ffe6c2da6602ed569174daa8b973105c2e982dd0831675960b32a7c5d8a1e282a081511878ab36fc519f7c0e9fff1200800b653f84c42cc266ec80c09660b55c905a254a2cd04a1668250b2454458b17a22c5840b8ae38535aec2c5d5820032a160d7107033b457b0580ed69f15cc2502761b456af722917dc068a750ac74d855a1400d1ef2146a2a8aa42a80778c40371b506898b83457501a25b21e9d1b15286e03472545431060c90d7019b230a4412c05ec9229da8714cefb88a639c2420e629134214ac660a477ec0572720d1ef2146a2a809e50c5129f6285a4e144c5a8a2688050b5b4281581022a9108c4d044fae0c0f1c9f13ce5109d78d44e28a026df400e0676874532c4d2cae0c08a90f004b09a5f44080c96265dac130ec682445084ba084259d9712aca78947a88123b9224d982048ab803077103c93122498cf060b9303a7ffc38d9c60ed69f011add891638c1921ae2415c500f8be8145b4047a1de0d512811cb8881458340a3ea82352a1064dd48146110036812231341
    | 3 => 0x771306c22c037dba31bc8200dd4d286e2e0e1f1e4d102c480db74b46d206e05f3f41b28d40d848e46ba2323597e01aaaf5016d9ec6a2ab634dc221a485e8a47c3468bf3c3419e1054e438cf4620672a8a4846ad2340780cd56349c912e508c54198c799188cd8904fa64a4add26474d0c1af34844c7c3649712211da101ad6c74de300659351a466d8cb45e07149043ea83f19052f0c96f346485c632937421512a10ba46c7808c8325bcd18e8950c87a9c7c8c9c404a0b19052f0d0b4e06c43aa3844df1d244e0c744a816b1a23193141803d88c15388522f62315abb18273c04b665c5c8ca23016e2188ae100e63300939122c0624096bc98a47aa4153c34039328186a7080f50c008b7ae0adf941603120b83b7c60b05012db2e0422350c053ec323e7c2683db01cb728c26a88200fd412dea2148d9a0192f14484c102a8bc6054d5280e76bc38c2d8040ea809680b8691cb4602f7c191c5109434f00e4ca0459aca305c700c16ef88113d4602b0c28635d0c8c4e00a119821c158049b2d18281080086401c914c3019370c8fd205a205c072650049ede182f9484b665c1896d2301bfa0c8b1e8522b683d5bc80491a10504ae86450c45193642ac66c182d320136f4c1125d22fd25a0f56f20838cf845dda6246ff81377dc8217f7c6020e02fd25a17cb0b8522b682d102e1880340d45e4870b3b80ab684085fdf
    | 4 => 0x220a394813b048a408c4652248c15be1091f107a42923a43279fa36a8e54aa27ca90e4204859c20d3880afd680aaf54157591da3cb48031be828a913c07609f8a4110081560adf941feb4c9d88370f10af27aa8833e46201c0aed0e486b674a7183500ed9ba307815217664a3c53043c10fe7588d10f4a0a9c422f27a619a8c247eb78a6e26081f8d5280e76bcd902d8620c803413618293884d516c0045e6a3651138fb7564322f38628c393227a199a0c0007a39a3e966a2f54ba182b4c460bc50560e9301ec2f96a8018b94786065b701f2fcb16219c466b61c045e180348ea8f8732c663a02582744054df09693bacb905503e1ccb148aa80f7578425b32e3d902405496515b9f2c093710191b81102fd2004fe9c3fb8981fd225007baa87f49143fb16c3d52701e8bf687f5fc0a804583cdfb61e48ae0f165700d775c1fd2ea005a9200666647836103bd4991dcc2b019fb7076a0963b19dc024ecc8a465a053b0d02916a81d6dec0a442b47522ea3a56c8148f9b0a445b87423e0291fbe148f868e77e3c522bde3651a81ccd0407c5ae06cac8a520ea5148ecb0d557a8a8835e00376d1cacd38817e9072288238d74b19cd840a47cd840bf983894691babb98dc6cc06fb9340a9137031a208e15ff860b05012d9971488568c044f83237020a901e01c9940125b94523f7c34504f102d4902a7cbc7024723395f6
    | 5 => 0x12e69bda55af2d4a136180eb501cdeb496b8944b1f542569888c07dd4323370cca15f024a8e320295c95305c091d0c252a4d2fa24dd955882049ffe0f6ab9128580c93a9c6049baa18284b12671786039de191bde02494b30936c9881c86495d2309687d31a8fa97883e83012855f10b2b02a0b0cc95c604dbd3248b6d1235dac6fa35c48964b1bacaa92174496c00e2b621e01809f906443c09036e247df2e23cdfcae83e7c8eb412b8243c238ba31145a680df606b443d45607c72b80d2d74de20b621e0236ed291a46048ca47aaa0e1f5800ee2e136856c00e2461c36182e2a2d0a03c60b88245dfb622c9b98c174d55d1c4eb082c422a9e8aca97380933164514c5096dbb2a93861589d5244de9601c805912514088a5caa40c4e22087590f7155508024a6464721cf538c066243232c2a62dfe21688410d5315489f2c3010270c8cf110c7c1c85a210429463212cf78c066b03227de42188c01cdcb28abd4c60b2e641dbc202eb02906666808bb58a28169182fdc90544a052307c3018cf20698902a5ebc072650049bc84f07b0272268d2d4ffa98a14a4d5283a51253938437c9244184f432d80e6595411a443edbb70c8afd2613684833d309a815e4a029d0fb572c27a01c9424ab4b23daa5a2dc8833d3041500749038e9045eb881a3e292268e01ccc8812799c7dafe88e223743436a2412779191b36860ea2
    | 6 => 0x36830e0d9ddde085fdf72078239081cd418638e6ea047366e09026f49bc5a82902698274b6937b2a3c922db44dd1b429c85a14d7bd0a6284852d9c1294f8a149418d28929c5214f14a029d37838edac93e8f002547207822f93a45d84de2de45e26b071b3c127edc89f72be01f37636dc1235dac0ee48a3019ac28ef4d022d2d410f4a4083fa51f6bfa0c04744603a22305bc76802c10fb572ca33b703019681f6ddb81fce907dbd984c9a8528a9728fd6f147dbf2a4c9f22288bc10fb59cc7dbd8e3edd59180e8884b4bac323030ea2cb501cfdfba98df068a49c4a1603180eb514349606030e6509e101809b1b382e3c7dab969c00c3180e778c07498603eea4e57627703149417675c04514c40e43280b518c04d4cec05c0f02b40068b5bb99a8c460250a3018f9028cf493f56b803a7504f9e8227ad6b9076f0801a1e401968f008df102554b53c1ec04f157a0e6c482183a89cc1612bc06c274079118832008137a4d84b5f7121583082c109dad92ea4c873c0760bb12a1928929ce004e67114c180e7235c8c0948e001109ec52378b5049d2096de6408272bb101ec695b892984e1d0926e8da01dc9149b224a4d57ec096b738c047449a21624cd7786b24fa1326a14dc4c100757816414b2b6980b1ac1c6c3edec76c16d39913d0c073762c0646e18284b0c1672898b4943056fa2608f892f56b99c171ed025d2
    | 7 => 0x4389c0cb42766f803408843b08107db9051522fe02e583575500d7270c15a625e1e211f4614ac00771709b423a489c56129bbf0ab68bbb9885d916128462a3f391acbabe720b31232e8ae01736328b72cc65c97d22e2f74170796409259b0a0ea31928094011ca1f50d3242e91b7f0172bf891521096d43011a00c8adb4222b6cb7af985b92192daff316c5458b5bc1c5a9ab32d50033082c10b4af17028a2519052f2d20af8b43fed000f838221d200e6ec5008156fe02e58357550116f5cbd52e8305a642044362a8387c7089beae217a5d569f893509df8979cfcaaae2705dd96745d4b337ce59538e2c893701264d5f050d2fa40107c47783eb96dc88c1e258dfc12c4bb416146ac6f2c905819522bee8795e7494aea672f6237f057f1302ac440ae282056d14405398595a6ac9ec9cde0a31262b2c28824ea3413f55c08f38a04d9d58827b0012ed86561e31049f15023cc0868ae924a1c8a1809f8943637ca13c28301efa180cf53183e487dbf2a9627596a07b01576dc8f582023013537815a000069f1304e943013762acdb18c04eb4602bf8f42cb0000a1238b02e0603218301f8018083815570d43e2d701edbf92a8d7c87964e4a9bb06a2ce692a4caca5b9b21a41d9e545ae13e70383a80b09d8155e08d9eb2a0a1526b9ae59805cadcead27973508234e4d19cc0e53dc19707013b2821edd1c8801d99fe
    | 8 => 0x1a2701809259a12d3c13428e004b549cd0264c67d32733ca8804b6b381c6e443051c233aaed8c14e24ce2bf8305b30336fa4827eaba380e5409b529278abd025ebaccd382ccc4b216e54900c174c2388b6a0df41d0c8a9a836fa9060a12c305d3006ba8e95b4510cca4b8305a60069926833fa6ccc3228305096180fcc032f5bc323d0e04953f063bfb1637f04cbadcc611a9b32cbed93d580ccaa5506517fb326a941082f999085f2fa2f808a207c1016898844c7cc887227d016dc522ced811d92fc071d8321713012281f855b506869f324c139914c04c8208263d48b31cf348cd6c38c6a0c2d84b5f2febf301c7079091f11080b418a11d09aa2d80904fa64410eb634397c003e0cc63690da41067c01a04623c14c5aa743621d5314b714088496190b8516a8cc8d464480740bc18761262575e182ebc8c159c417e62c0bb869182e2a0c16f1c60b7fa305750182bc817f4d261d17524098592febf30c17f6c6631e6305f372d2bc59884d4235452c5a50ed30ee590c1433cc32d040b724730a9c51846498c1b7486090d4302ce616219c4c03788bc06c22fe9a4c4899040eaf026826c302ec319c0aed21016831423a1032fc59188cd948189d16494819052f17e588d9498d30a0ea38c55342c90274685a705f58fd2f8b6197b6e24b72cc65e92042d8c6996b472cbcbce05ca3c38601d196943b58905d50a0ea3
    | 9 => 0x1b769141a3b3a5425fd028fc5951ad426c99300ab1100508004c125009ca6f8519db8068995a20258cdb273e6d5d7ca6038352806366c1e1c0af92a050e834c03a80da31786cd8dc068e9b4f1146cd93af6b40993068b5b9f9085dd054ef0e4630068f1203474d01feb280d1ead9503808347e3cd8afdf2a4fcc028cf493f56b8fc0cb2e8621e87053901461900a3d900fba8d068d9b4f026e0d82afab443d4068dae0f01190d7a0526b9cc423cdfc8b342b28c053b48273a35ad221394df0d63955424566a2449181964d6791fb33ea780a0459ebba2a55e944793a85f949220c4da3886708b90f2a98598410a1067a62649377348d781835e6c489906589bd12ea1a59545fec110e92210ec23e1ccb212cf7c908ed24d56b728af18356da284b665cd1bdf412dc3a354d3104b5c1c06f8b412ddbc09683c8c775f83d238612d7583529efc88155c54b70212d73a1529941756df0d42e8212dcff2eaf9cc822bf81ef1143058283129b21895750c4bd980f3b710088621896140d3b3906255b1312ff59836e923c48080ef0b43208209a642a4d2abb06257922daff3482aeacc4a6c868d4d3148df482a6d681d76943058283129b20c1625060a318019e310089c213e7a081876120651eb1829ab039cdd0c8a602305410182f5b96e50a4b72cc6691228346f7d0a35a849b2b024d5c48182a0816655fc28b92a4a1d26
    | 10 => 0xa469a868b5f637d53e054ced8dd7394672144765d22148f9b1db7ff0ed34cd5804993b2bd18d95bdc07f6c011bc3b1a2d7d8817c546da76411f4bf08db5e045c0786c2b66113baa148d350817a106da64235542e1b4b15811e7a06caa4426905a3b0d4cca03704ebb53809dd053acba0ca0884ceab85e72da5d3a892502745d4a59a752e00a81348f51d0a29a3005c45152e504ea8ace8a0d421ea2009d09797136909a621aac00d552cd449a00451d36a9a84158c09df203a06324609144a02d4609d5df9a174bd089a10abb6e47498a1aa07881d15bf4e832993a08130859179cb7e1c98140ca8c5cb39ea22d00bbe691957c739bd404ed271cc584c13a164f6cc7704ee901bc639680174548e76739aadf0277518e6321672dae37b73540276f4ce52f30291fc91ccd0449834c0e4b41726e75f390f248a47a2a4019120559cc9070dc8154390e3b9532ce0171488ac9506e627dd0bc719f48a3014e8a45212a011634e2b791488151c569a4522feb38e6950839b80a443a2641ff3440df8388b718a45f70e5d7a670d3c0384b090a4553a65dc0d44e5f32a2d7081560427004081038ee02af7b22805a8e0b2ae701f692504ba9bf54e8df27693e0e68a375169bd6d0c52337b2c0b1f02ae479bc6150e403126edd4e374fc40a472d40ab4a46e561702ada1490170cdc34760a19d78f06f80346c6e440aaf244029
    | 11 => 0x5a0838007e256399c32b31067a166050523e6c769a663c8b1580fcfac73a59a365cfe148f9b0d9466ec853f6855d051b2b7b9de7d5c2670b08511660abfd2054ed200a75c684df16424ea6053cec007fe62043ad5b006ad9ff64b8ff212a84566e420dcf20f747d0733a6057edd0a5c5d20d683106204c82d227414f321f84fb8fba034825051410950014ccf028729c8092c2404e02a074bd5032422815c664088e1a0356dd013b48541aaa402a76d682a5c09619e04748c1b2fe30db4c8500317c7fd75f3fcb2f9fd527cfab39e7d14bf3f8cb7051f9c0fdb2847d583d3f4f2b9f95838fab3f07e121f3eef25814c5b4286efe7d92d12a08fb9f56e34fa27c27cdfa63e4f7d1f15e780aede213f18d055d5004fcf5026644b620104178c6c84fefbcf8323e13b25e09bb7b84ec0aec01ab60570fb01fdb39ee65481566687bdb31af14cc04df6e45e20001379e2099be704cc59ebc008c0570fb3dcc8382adcf4f6bb427b1dad3d6d6c1ea424cf4bb1e03fcfb3d0b245709a3807faaa79dbea3ccdba1e66d94f2ba595c4890051f25828ed1c732bf55a0a973c68ee011d6645234d435542e3c8ff99e347702364da113c280258a68dd739424669c7896a92d69b004be50cf0a99e12b3df1c6f301e0487407e76239d2cd1b2d948d97f1ab0504c291a6a3bed980d95488ef3b04117bcf093dd39dd411024669c77170b
    | 12 => 0x1db911cf190088bdabb32060b198b614d089366a652c3631819babdbc622fc670e7163965699d33628b0045e5a239e2e255a0c06d14322b105e8a2530769798b03b01009265207a629148a940876ca0010c29102b2a305e152abfc153f3856e2a62b6331a2e527870180a8b51de1c13870f82f8c8c000c462cab2620ff0f093347454d8302b98458e0d0f017847415e8300a43456d62910164884005c3608f224053510033f06853068a9afb45287290084946819bc8a153e44ee21110b3f48443dc36217b2414ed92a23306402404e4ce544c89d9290a8c6449ba4e80a244adb60b00e60584a0e2e4c1d1736570ba9bc45d171c2cee9816612a8883668481e1222461f12235809838644006ec28a0f31542c80a3a2685598ae160492096b008a4745c603b501917eb054e4400e7e4861a69e180bf00d04ef8710a683d0a9830531f0002470082e9060386a19167802058a818387c0923b808049305034f8300f701d57f210278e09245985221d0a8341887de250c0b1da24749511bacc879b654449cea217ebd003f80881b85b6172621f54d8a83a7762010443ef81a1e5476d41daa875cd4438b5c5a8b3890da1f6541e59b700e09506d4ed80752869fbb2a0fe25709a390cb54e541899b214fd8606daeb800ca861e6442edc8d9020348f343c03f8ee01ff5402adfa0f7b6636c2e4cb5076a84edd2807e278137a7c
    | 13 => 0x392b815bd5d80aca3b181219f4522e785dd8a48e0acc31717f00e7db0ddc8cd0006a08b613280e7e48c1da5e060e1f157613a51076851d13496a5354f507d3589b2c2be9fee00c6649691fb989dbd2520ce448d0c49292fa484040126d3009f6b94212eeb702fddc413ec91ddf8049d1a823fe5427ff6c08ff0d464a8fba917cdbc12a6ec4acb3a14f23a00519b41a7ef0259f751651bb8b5792336bae421dc79151e36006042b7a8c91519c36129f2446f354459e6aa00a8580407af0b7a1184630404c1021445a92ab821640c687c00705a0556200ada1500f287e27cb57050d2f8081cf0556cba20c861261c2b013f1888ce8c009065c12c6b181c14bc46c804a842486cdd308b4bd4c11d0ca21486416fc198b615984bca12d15c484cde3421359481a54d2a8ef672756ad8839da959585a239e00024713f414d20b38e9824384d236d2711dad28129c962deb4f1325a413be1202eb08fd95547ce892810d1d1eb74e924416478a53a3b7ba925070e8e0acc471744a40270d1d2b10902d1e472c71a239f3d1c32f030530d45123e222b2f11bb5a6291b92453611a19204d194ccc0a9b034301ba233b8340923947c007046c9da9f81970fc4f96804ee1180fb9235752432336a8d1af540472920b857119b3ee7a02534277f720b1465098fa0760947464a8f9e0aad8ec839878625d46281a1dab2811824bc78813d
    | 14 => 0x2d02ab060ba563059f99110f34683848ec128e9811344beba34f000ee808366980871182b3625e5f9060ad44f2481a182b1e25d5ed0e01c18c40f848806058c17ee52ea2623051f57601b68c15b4c8d30973406a30233f1a5c410ce4169ac683ad8707b35089f1860aeb45c07257847c28092314c8182cca84768a02018c17fb458073096dbf84902884c8317c0048d89690313507c7b522d51fc0751444f6d1828cd1a02599a48a570a0765a341950581248b0045e0a3df418298f890849d2cb9d89a029f1106cd258657d384bf48b949e1f05f1c98051a540e3f2a4c4f4aeaa38e287b071ce7e9596cd7d2673af033aa500e4c15f4ff83772b2a802a258512a955bba5e22b7be838ce509f56aa423d8357624b180f0306c4d2445a64a8f032535c45cd4306e0a23e585397c111af25d5e392407cb4a49c825149c9cdccf8b0e7e482050f4bb978dc1c15aba0c768e113205ff2812830431c608e0bdd652e913ed27bf90177fb50b9887a4e7aa02df11216b60849aab7c683849500f29180a3d49891547003ac2cf1b11e46979033943713449c489feb4a61757570dafa98202c64ad22eccf063bcc8c80481edcba8faadc88211d0c18a34468839236ae6e2971e0bd00e39f892d2b6096c7f01d436006061055b0a40d2a85128bc3129b17083e2f80ab5872616a993afe04568d106cbe6d215444ab7804c1c3298a679
    | 15 => 0x2885fb9442164a1d22a50c8a1a85500936297aa119ae502c9da83466d142260a09a484cac2c2647276944cbe9a52244c6beba817a5d33b664a016f73fe809a65601d08bbc09fd3104fce0427d62b533bc0018f7033d09d88bc792d3e33329ed5d609b8682095f0d38b424197aae0c986027652ad32b8609dd4f4440b36277561532b0b09ad8ff4eeef826575f50cabbb560d124f4ab92667a2933ba7a9a9ea54ce86fa7972913c2edc9dd6664ece0ca654b6533bee96cab3904f96d061c31413f46413fcc3055aeb04ffc293ab8156a0cc94e8eadda8b0e831f96e18f8e0178a0784fde0939a0ee13f725b4027227255d8f828aa137ae40c7e8e04ef650316d1213722d09ddb0d982482cc51221378ef04fce88bc6cd813f2e81375184e2bcf588302d382d469bd3044dce4ed90adf05e210a09f75209f948a6d67a536297b60295a178f258bc6d56b498549adf7b4d6e5e570ae6d353d4b5e4d9cac032e22a5bb51422615825cdab0689558833e9c0b40791165a80604a695f3aa05ec8791b29a40773530017a941eee9958584d0edad381681332e3099db32a917e7d40bd913321b89952d94c8b4b551016131a3a13004164c4e260c14c36500e4c8a06679602330c146a65c532c3051162421471501b4d30be665608c12752434e82bdc30e65a3059369c0741827dae40ddfa4820a05900402478387a6c04ed3e2a63
    | 16 => 0x2af62c534bc715203eba407731e46aad572e8ca0562251adc2aad457954ad1ca35f8651ae159ff45f8317a2e09f954412da0aac764027fc5813b43e556afca8d7eb946b0e4a1d9ea51ac81a8d7f955538faaa516e51a87daa8656d53b1e099920851a9051ff517534b3c87fdf973c8b2b9ff4bc831ec74187b110c7875063d86831fe2418fbb70d3885063d49c31f96ea99ca30c7c702a55b7c157a84137ae4546d66863f471522a1213fdb809d9e5052d52551be7418f88f0c78ca063d3c431f81218f0fa0c7843a24639c2ef0f81a31940c7b81867cfa42df2e014bf230c7af1867c9f85e26e02f127d3dcc2b0bc7619512cfca85323418c3b061e34031f96e2f140f53e8262a0792c1565721378ef17891c8bc52214faa482f1b3653c9918bc5a994ebed4a710e2178842a9b4dd45e30cca697f3532829825ffa03372002f1e4b178daaa9843714bad1ea59d4f52acf504de28c26e4e213784a055ebd04dd9c826e62e16386a09bb7884deb9026f17e1378ef0c5a01827c10026e45aa5147c526e3484dd461493654a4531709bb4d04dfd794821ac137fef09bee304ddfd826e6d2a1185a09bbf3a8f411c26ffb81378f409b86828e6d2426e1a07dd68309bea19f7677946ae40a213c5518ccf28b7b39452f8ca0546b3eccdf063c6505e210a18b55704f8ca02acc2026efec825381512ae804fd9b02778fca09ae5
    | 17 => 0x1f66394f738c62f127d055b2284dc9c427eb2613bba556ed04ac679395bb8f2add06a5109e2ac54f915bb1aaa1586244886127a415d3332de995807588de22b7452d31adfc791dbe3fcd2c861f17431f39a18770d0c3e1e861d4d430e3b41bf72d0c5da5027cb6940b5561870c5586f62061cd9430e20eb0948d0c385cac1629827e7b613b9ed02bdb6061fe0d43a1f6a05ac10c3f59061ec5030e45818771d0c3b552a87c2828fd3e1bb7b70d9d0606dfe4c0aea8c187c060d9c50827e55013f24818b69404fde2027d2f013e2c21af6b404f96d027c3ac13f464a7d04c540f25827d05013e08009fbb604fce8ac04d8813f2e8afd16104fd24027c03013fc7209f19453e8d9827dd495f3f6409f6a404fb18abd7a4413fc4c09f73e4f6aeb027fc6905299a09fb8d578c142ac76415ba53e9c5ad056280027163e15b2b3a9c5af00c3883863cd50f73cdc2f14880c5b02027e7455d30a0a5147c526e34a715e7958bb60aed59d574f42271485d38a4eaa255d04e2af7a716b803564c4103b7a4e2d09271773d38a10cae53564e2c84ab87f250438c8a3587256ebb928c56c958b5c4a8d3da56c83fab5574830ff06ad195053afb5062dc8413e0180ab33209bfaf271485c27e50013b892b004b311e64014fa1a0a8dd57566f67ab249f558a972479997510859272434558ab856e054f550ed7ab07512b00cb89dd4f4
    | 18 => 0x71f4e4207f101c3024085b1b26659153337c8b8dd105c4ddda82795969a5e69992985c2a0da665955702434b51ce44c6c27adf53a9453da4a0551256ee3cade49496eaf04ad9d1f3ec9395d03dd56bad7ea1d0fb502d60ad7527943285ea055f04eae05062f82c13f490a05fd25b6dff2dc4fad04b86aae9e8409ff9004ed4c933274ea05d52bb06b8adb498940a3deaa1a4f4c6c95ada46516caaa279174b5b09f328d7eb9453d5ca8d715518e7728b487942af767d9d0e5aeb5fd90157551be747b908c178b532a3797551b14f6804e45ac97182ae9b826ed348256d1b3049004fe6f0277f9ca217ee4ccca128564b8a8354e9c980db9067f285722d1229d6995c304c69372676b09002e60991fed3c88f3a677a0933241099996f5aafa42d451e1452188a05a154ccfb406ededc3463280af2e60cdc80062ec0413ee7c0abcc809bc7a071e4ac2076f41c3c160859142664e9d333284a09a485a6f72a667a2933248eb49e4d4ccb8c2d151053321b8b41ca13fefcba635bf908b9ae84120759e9c42635e9133b9ee0575460a5f91ace41d54bad1e82d890414a66acd695cfbad068256ba4e2c84865e694327f6e98d92b4c693720765796630f498d7d74d6bfb2cb739d31b8e8b294d4592c3ba665c613b38335e4d9c4cefeb5b1ae6d642cca98d1d04cef35dc028c140ac44a35b85518c62ab777d55baddab1d392
    | 19 => 0x781d8c4dc65002255560c88d030aee4398efc00282760a9f6039348435d1cc1e2b2013637280821358228240c05ea0e70d78001b6981a53e0424e20c705386119680802aa18cd1a0c44dab02510d6fb0ccb7dda73fca873016b9d7a202ebe9b075e4d992df42bc3766ac1a3d33600d0f2fa631c15fd0a19b49f5feb502fe4b757a243cbd14705fae2e9f8619d7e29261c74ca081b8c814ded4287b8ebed39856c9092df47557d3452be55ee5bed222ed77996fa9d4b7da2b5be8c92f85dad7a3936bddad05debc5adf67116fba66b7dd365ecbb906eff6834736e0afb090cd891adf4c917abec2bd1ea25bea75af4445c38e29c10339d029a1c850e92d6fbd52ab9e5a5e6eb1af24b016fa038bc5e965e0d2dadf796577ad5abb92725beb642ed69a88f2ba2a1d9ea5469002ec63a936b256a7172a23ca36a217168a8332ea1d1f7400dc2a205d2b001422a1d0fb23cc805a8332543b590a710e2bf054d2eb62655924fa479cbd50ea55290435af8194a479997b10605aea4fe174b414541e1150e91511e687af41928541aa74dacf4ae849248f3712889eda442b9d2875b1f041e4e4792b1ae0129a2059b08f28bd7805c0400b9856930a973b452b99756400a7991e578e9800bca1dc23440c5f2665859333afab553565a8c432e5756d64bc4699937602bde2852d68815ede819bd0e4ccf87a0a6d313321acb91d02
    | 20 => 0x1202958684fe6482fe01e06060c811588c5886460e921803a0928bcb8804a802e249c2a030a28150d951be705200b02204ba1602bb151a8cca7dc061d1502aa376cd58bfdea8d4cd502ca38e8358140aaa8a15464502aee8b8147ca85afea056bf508d0814889c08843fa582a5d502ef38a80648a053e450030a1616c48e0068940bf2899d5f85469330b01d80704abea1528c596814a814464505e425a8ae627004c8a02e50b48eb24e23f40505b08201680280d90240ae10a540609289202854442428210a32b2091b5441489a20846490545470220bb81598f808c84106601d870a9e80199e2a057300731d687bb7a4345bd826082801600e281696c204ca822a090110536833af08380c0200e38d546ee604b370041177e2041d90922ed8808f6841c02e0ea76b0f67ac06806a84c532e02e0e653ed9284a36d0418b422001cd09050b88188104148a6100d02113277888ac040941f01862700c159b832297438d7aa0089f75dedb783893e434cce21eaf3513205680a289d72b73e0ee1c70d219f87a3f184cc27c02a3745c2a7603296c0388e5000aa8e5cae030119f4431406218021007678406a1da03c864226ab8101358ab024dd418d44a1c82850035cf3094ff81895c01ca34000264030853801c1fa21aa8310f33df09a0078048750c1dc080303a985a3ecc2c919606450d0b60690583d301d06941acf0f
    | 21 => 0x140a20e420520546925930321d4fa8c2422260562fd19309e4151be20564088502a6695a34b533ad765c62801810499282b3c8009583607ff1f12ff0f830606800343c2e19
    | _ => 0
  (limb >>> ((i % 163) * 25)) % 33554432

def gBlankProofStart (i : Nat) : Nat :=
  let limb : Nat := match i / 341 with
    | 0 => 0x5034ff4fa4f54ef4d44cf4cb4c64c04bf4bd4ba4ba4b54b54b44b44b44ad4ad4ad4ab4ab4ab4ab48f47246d4684514364304143fc3f73f23ee3ea3e63e03da3d43cf3ca3c63bf3bb3b63b13ab3a539f39839238b38537f37837236d36736135b35b35335334e34834333d33533032b32b32732431f31f31c31831331030b3063012fb2f62f22ed2e72e12d92c72c32bf2a72a32a329e29a29229228c28628127d27927226d26826225d25725124c24424423e23823823322b22221a2112092011fd1f41eb1e21da1d71d51d51d41d11ce1cc1cc1c91c61c31c01bf1bb1b71b71b31b21ae1ac1aa1a91a81a61a61a61a51a41a31a31a31a11a019f19e19c19a19818a18017617517416716615915715614714614414213813813713513413212f12c12b12b12911f11e11110f1020ff0fc0fa0f80f60f60f30f00ee0ed0ec0eb0ea0ea0e60e30e30e10e10df0dc0d90d90d70d60d40d40d30d30d20d10cf0ce0cc0ca0c60c40c20c20c20c00bd0ba0ba0b80b60b60b40b30b20b10b10b00af0af0ae0ad0ac0ac0ab0a90a70a50a30a109f09d09b09b09909809609308707707507507307307207006c06906806606206006005e05e05c05905705505305104e04a04604203e03a03603202f02b02802402101e01c01901601301000d00d00d00d00d00d00d00d00d008008008003003003002002002002002002002002001000
    | 1 => 0xd75d28ca4c83c5fc28c08be5bc0ba2b7cb5eb3ab16af4acdaaea8aa67a42a1d9f59eb9e29da9cf9c99c19b59a694b9239159058d68b188587886e86085084483a8318277ff7f77ed7e17d27ad7a87a77a379c79378e78b78876e76774f74974674273c73673272e72972371c71570f7067016fb6f36eb6e36a366562762261e61a61761360f60b6086035ed5d95d55c35bf5b95b25ab5a359e59558f57856055b540524523508
    | _ => 0
  (limb >>> ((i % 341) * 12)) % 4096

def gBlankProofBank : OrbitBank where
  words := 324
  perms := 8
  word := gBlankProofWordCode
  terms := gBlankProofTerms
  back := gBlankProofBack
  image p w := gBlankProofImage (p * 324 + w)
  count := gBlankProofCount
  ids k i := decodeWireIds 9 10 (gBlankProofState (gBlankProofBase k + i))
  links k i :=
    let pos := gBlankProofBase k + i
    let low := gBlankProofStart pos
    (List.range (gBlankProofStart (pos+1) - low)).map (fun j => gBlankProofJump (low+j))

def gBlankProofRoots : List Nat := [3043, 182184, 164931, 150875, 132642]

def gBlankProofStock : List Nat := [decodeGridWord 13041779, decodeGridWord 3670028, decodeGridWord 117440896, decodeGridWord 134742257, decodeGridWord 29426180, decodeGridWord 301989898, decodeGridWord 1244416, decodeGridWord 4160814592]

def gBlankProofMinor (i : Nat) : Nat :=
  let limb : Nat := match i / 204 with
    | 0 => 0x439374382711c1a749381191874c3a10c191393701c1a4493844c3a4482878b7948b7941c1a40c1971c1ae3a787cd9a79a7804938d493801918d19187bd9a01b0ae0d9a70d9a70c1271b077497841918149384030270b0940b0941b0a0582353c37513086148a5148a6082960889509195130a049237382704823739370592302c0160c1985c2385b2361c1aebc3a74523b3827d03027bc9a7bc3a01b01b3937d1b0ae9c9aa9c39a9c1979c19e14237482871b0a73a7802b0170c1978a7804828b0c19b0b098897988929b9d19089797343a88989a343a00819b3d7ad5b37f0a89c0819e088971918703024140a5140a508194130a40819c5823c2b01a4d9a2482361b0a64828a0878a0828708280140a5482833a78e1428d240ad2819
    | _ => 0
  (limb >>> ((i % 204) * 20)) % 1048576

def gBlankProofCut (i : Nat) : Nat :=
  let limb : Nat := match i / 455 with
    | 0 => 0x2bd9eaf91b515aad6b2b55e02923519e5322ab55ad55dabc04af5daed5ea200805508c012f8d08c0000ce0bb06ab4e03892abdaaad842a168f85386db4d908ad817235129c01231c3a5caa8532a162e559abd5e2b0b0442c0359acd50a687a99b4a80b3b1ecc86305966e159a9a1ea88404550c808c141acf06b3d800d1c4940412088495e026c3c5a6d38b459b8dc1935470d4008040638012f968a26a01577258580000a26c385aaaf1c3c9a6ec00109c20069a894f160bc88222b1580a0aaf5c87d76b9578e1fe2b04a8856b76b035feb704bfc0665328844203018154e03539080c420281806030180c02e5018041600008062c12000000202011156c000b2c62c470000000018e3958c165a02d62b67c05c0016008000c0659acd66f30180c0603018b406034f80c5a14020140a0388a8d44025128842030180c06030080400000080006031280000010882c24a858afd440100000160159a9c22015e81870bd00001b71053acd5cfb880342c16008000ab45f0040001000140c9f5bb095cc202bc97abd51a7c849f01b093e0351a7d46025128944064fab984c25728d84ae01a7c0605028148442018140c03018000631018c46202014096c060327df6ae8808496030281620ae57440069f0180c5a9f01afd3e9f01a7d7e034f8b4069f612fc062d4fb0806030180c06030180c064a0d8180c0b0080002010028d5c03
    | 1 => 0x2954aa55929564a5508a01e07039d83c0f0f1d8680f39aa83c2807ca8d4a544879146d289b4a26d0fa94340f07a853a0f63900d4bc5d41a2aac4d8601e1e07ca8d4b24239164b23b07940781f900f6301d8c076301822dba308908d543f07879a0830fa843cb260b1cf4288c0a13a7816148a4a50d03cbca52f2d53b1b682085e440f2111e5e16148da92160a0503f07b4a5c73652854a851ca953c7b1c878584307a0e0eca54ac161275e0794aac7007d78bc5e0794ab207ac994c1299155aad010094aad013555eb87cbe54201590055aad56ab4e0fa65b2c08c08a38dc6a50129572d557ae55aad5ca91f4fa0bb01fa0460301fafd5c2e14aa522b2c8acb65b2cec02011d8ec73399b43e8e28a5cda1f77c2960021d8a050a05001c0e230f0784628500a140bc500381c28141c8b20a061243c23079641476549bc04020a07c0f2c5e19828af0a03c1f007b85a3904502c5ee238f1848a454614d183801ab55a381c0e01c030114ca645
    | _ => 0
  (limb >>> ((i % 455) * 9)) % 512

def gBlankProofPos (i : Nat) : Nat :=
  let limb : Nat := match i / 64 with
    | 0 => 0x9999999999999901222222222222290a33333333333332199999999999999923aaaaaaaaaaaaaa272222222222223017222222222222301700000000000129a3222222222223a01933333333333339a222222222222220a8000000000000087a77777777777777a2777777777777778099999999999a3782333333333332a879777777777778923a77777777777819a02222222222222a9877777777777789a000000000000003127777777777777103333333333333382922222222222230177777777777777a9233333333333317022222222222223017000000000000123922222222222221303333333333332a9122222222222298a333333333333330873333333333332a98111111111111102311111111111112a9111111111111087a888888888888a2130000000000007a8111111111111112391111111111111a328888888888887103777777777777031233333333333339a22222222222222a7899999999999998a79999999999999321111111111111178000000000000003928888888888888932aaaaaaaaaaaaa780000000000000031299999999999999019999999999999910aaaaaaaaaaaaaa109999999999999901999999999999990133333333333333010000000000000013777777777777773800000000000000313333333333333310777777777777031211111111111083972222222222222103
    | 1 => 0x77777777777777a888888888888888a9aaaaaaaaaaaaaa98111111111111129311111111111112381111111111111123111111111111113222222222222222132222222222222231333333333333331299999999999999382222222222227103111111111111109733333333333317089999999999921073111111111111392a999999999999992a999999999999920a222222222222973a222222222222a37922222222222298a73333333333332a9888888888888888703333333333332a9100000000000002a79999999999992130aaaaaaaaaaaa932188888888888889a222222222222298a3111111111111087a0000000000007a89aaaaaaaaaaaaaa20333333333333310a33333333333330191111111111111328aaaaaaaaaaaaaa72777777777777031277777777777032919999999999992130aaaaaaaaaaaa8071000000000007a92822222222222298a3888888888888a29388888888888a231933333333333339a222222222222298a33333333333333017aaaaaaaaaaaaaa8788888888888888a799999999999999a233333333333333290000000000000078000000000000087a0000000000000071aaaaaaaaaaaaaa78333333333333301711111111111117801111111111111132111111111111123900000000000000318888888888888031111111111111113033333333333333109999999999999901
    | 2 => 0x77777777777789a277777777777771231111111111111730888888888888829aaaaaaaaaaaaaaa79222222222222229322222222222222a77777777777777a9211111111111109232222222222223017111111111111130a22222222222222010000000000000719aaaaaaaaaaaaa2917777777777777a9200000000000008a733333333333339a27777777777777a2933333333333339a2000000000000087a0000000000000087888888888888880777777777777777017777777777777723333333333333330111111111111111323333333333333017333333333333301722222222222222380000000000000078222222222222227a888888888888880a99999999999999239999999999999923aaaaaaaaaaaaaa2922222222222221031111111111111270777777777777031277777777777770129999999999999910999999999999990111111111111111097777777777777723111111111111119000000000000002a9333333333333319200000000000000787777777777777732777777777777820a88888888888888070000000000000078333333333333281999999999999999a333333333333333a9000000000000017900000000000182378888888888888a0722222222222220871111111111108a978888888888887103888888888887910a111111111111119822222222222222a999999999999999a2
    | 3 => 0x222222222222291333333333333333299999999999999932000000000000001322222222222222933333333333333310111111111111123911111111111112392222222222222a9888888888888889a277777777777777a80000000000000381333333333333392a77777777777777a8aaaaaaaaaaaaaa87111111111111110777777777777777a83333333333333392aaaaaaaaaaaa8279000000000000008733333333333333100000000000000013000000000000003199999999999999319999999999999931333333333333329a333333333333321911111111111111070000000000000087aaaaaaaaaaaaa029888888888888a097777777777777708a777777777777778a7777777777777701777777777777778aaaaaaaaaaaaaaa29222222222222913022222222222221a39999999999999701888888888888889a00000000000008a7222222222222229a999999999999938a777777777777780a22222222222228a99999999999999991333333333333332922222222222222a9999999999999998a3333333333333329333333333333331099999999999999230000000000000932999999999999908777777777777772a9000000000000029a000000000000087a88888888888889a2aaaaaaaaaaaaa78077777777777771039999999999999321222222222222291311111111111112392222222222222a98
    | 4 => 0x1111111111111107333333333333301a333333333333307133333333333339281111111111118239aaaaaaaaaaaaaa892222222222223017aaaaaaaaaaa3201900000000000071a80000000000000078222222222222229a000000000000031a222222222222319a8888888888888a1988888888888830173333333333338701111111111111112322222222222229739999999999999203888888888888823199999999999999231111111111111107222222222222290a222222222222229a222222222222290a111111111111170a8888888888888a07888888888888a0179999999999999991111111111111329033333333333333292222222222222228888888888888888299999999999999319999999999999132999999999999078a2222222222222813888888888888893233333333333380718888888888888207999999999999078133333333333333211111111111111923999999999999999177777777777777a8111111111111132a000000000000000a11111111111110370000000000007318111111111111117022222222222228a9777777777777780a77777777777777a8888888888888829a111111111111123911111111111111302222222222222293111111111111129300000000000008a72222222222222a9888888888888889a2111111111111113011111111111113701111111111111780
    | 5 => 0x111111111111189a00000000000092310000000000009231000000000000000a222222222222223911111111111111329999999999999932aaaaaaaaaaaaa21388888888888881237777777777777932777777777777723977777777777779238888888888888231777777777777729a222222222222231877777777777779a22222222222222239333333333333378a7777777777777329777777777777723977777777777779239999999999999932333333333333389a99999999999992739999999999999710000000000000029a11111111111119a800000000000009a23333333333333701999999999999992388888888888880173333333333333780999999999999992322222222222228a933333333333333920000000000008a92111111111111117a333333333333078111111111111111907777777777777798999999999999992a33333333333a97821111111111111129000000000000001700000000000000137777777777777710aaaaaaaaaaaa1073999999999999990111111111111107320000000000007a818888888888888a19aaaaaaaaaaaaa817999999999999283a7777777777770a180000000000000719222222222222293733333333333333292222222222227103aaaaaaaaaaaaaa29222222222222910399999999999999323333333333333392000000000000089a999999999999992a
    | 6 => 0x7777777777770a31333333333333370a2222222222227013000000000000002a77777777777702313333333333332071aaaaaaaaaaaa7013000000000000087a0000000000000a8700000000000007817777777777777018000000000000732100000000000012373333333333338a723333333333333307111111111111a87077777777777703127777777777772130999999999999071a8888888888888a730000000000000087888888888888880700000000000002397777777777777081777777777777771333333333333330193333333333333392222222222222213a000000000000007877777777777771031111111111111118000000000000123900000000000000218888888888888791000000000000000211111111111111320000000000023a9188888888888832911111111111113780333333333333320a777777777777731000000000000003217777777777777130777777777777731000000000000007313333333333333301000000000000013a111111111111032933333333333333101111111111111037333333333333331088888888888873109999999999999230222222222222291311111111111111323333333333332819333333333333332199999999999991708888888888888017111111111111178011111111111118a9111111111111187a77777777777771a87777777777777a18
    | 7 => 0x999999999999997a22222222222222039999999999999932111111111111192333333333333333a2999999999999998311111111111179322222222222222220999999999999997a9999999999999970111111111111192333333333333333a92222222222222a1322222222222227019999999999999132aaaaaaaaaaaaaa70222222222222223122222222222228a99999999999999310aaaaaaaaaaaaa078aaaaaaaaaaa807298888888888888809aaaaaaaaaaaaaa0822222222222228a92222222222227013aaaaaaaaaaaaa07877777777777777380000000000000029999999999999918a888888888888829aaaaaaaaaaaaaaa780000000000007312333333333333071aaaaaaaaaaaaaaa21aaaaaaaaaaaaa72922222222222228a9999999999999993a22222222222298a3777777777777710a77777777777772a977777777777779a29999999999999a237777777777777a92aaaaaaaaaaaaa927aaaaaaaaaaaaaa297777777777777a299999999999999a37aaaaaaaaaaaaa973aaaaaaaaaaaaaa29aaaaaaaaaaaaaa92aaaaaaaaaaaaaa92111111111111110233333333333339a2111111111111117933333333333339a23333333333333017333333333333370177777777777729a311111111111129a3111111111111a9231111111111110a37333333333333a01711111111111113203333333333333102
    | 8 => 0x111111111111a293aaaaaaaaaaaa1329aaaaaaaaaaaaa0292222222222222319888888888888870a88888888888889079999999999992013999999999999990a777777777777772899999999999999912222222222222273222222222222227311111111111111701111111111111190333333333333337233333333333333721111111111111190999999999999990aaaaaaaaaaaaaaa099999999999999971aaaaaaaaaaaaaa3022222222222228a99999999999999997888888888888829aaaaaaaaaaaaaaaa399999999999999919999999999999990aaaaaaaaaaaaa029aaaaaaaaaaaaaa109999999999999981999999999999918aaaaaaaaaaaaaa3299999999999999301aaaaaaaaaaaaa31000000000000003199999999999999310000000000000029a2222222222222210222222222222290a33333333333330199999999999999031999999999999918a000000000000031a222222222222207899999999999999311111111111111107aaaaaaaaaaaaaa39888888888888881777777777777777a2222222222222221722222222222228a9888888888888829aaaaaaaaaaaaaaa398888888888888881999999999999999722222222222222038888888888888819aaaaaaaaaaaaaa21222222222222220a9999999999999980aaaaaaaaaaaaaa27999999999999998099999999999999a0aaaaaaaaaaaaaa93
    | 9 => 0x87a000000000000007a333333333333333a11111111111111a9999999999999991a222222222222228a7777777777777809999999999999870a22222222222221a399999999999990789999999999999078aaaaaaaaaaaaa1327777777777777910aaaaaaaaaaaaaa20aaaaaaaaaaaaaaa38888888888888802aaaaaaaaaaaaa2133333333333333102aaaaaaaaaaaaa710aaaaaaaaaaaaaa90aaaaaaaaaaaaaa27aaaaaaaaaaaaaa979999999999999991aaaaaaaaaaaaaa02999999999999978a7777777777777729999999999999978a88888888888880979999999999999807111111111111123911111111111119231111111111111320333333333333310277777777777777137777777777777713222222222222220811111111111110730000000000000013aaaaaaaaaaaa170800000000000092317777777777777728777777777777728a99999999999990a82222222222227130aaaaaaaaaaaaaa780000000000000231aaaaaaaaaaaaaa787777777777777018999999999999923a7777777777777018999999999999923a333333333333333aaaaaaaaaaaaaaa0977777777777777790000000000000009aaaaaaaaaaaaaa29000000000000009100000000000002310000000000000019111111111111110988888888888888123333333333333307aaaaaaaaaaaaaa30aaaaaaaaaaaaa729
    | 10 => 0x3333333333333301000000000000002199999999999990310000000000002913111111111111112322222222222290133333333333333371000000000000293111111111111112399999999999999913000000000000000aaaaaaaaaaaaa132900000000000001799999999999999710aaaaaaaaaaaa1293aaaaaaaaaaaaaaa3aaaaaaaaaaaaa329aaaaaaaaaaaaa213000000000000031a333333333333333a9999999999999908000000000000002a999999999999991a9999999999999310777777777777778a11111111111111a9222222222222221a000000000000003aaaaaaaaaaaaaaa022222222222222298aaaaaaaaaaaaaa13111111111111112aaaaaaaaaaaaaaa30000000000000002a000000000000029aaaaaaaaaaaaaa710000000000000002a999999999999078a777777777777829a222222222222228a888888888888829aaaaaaaaaaaaaaaa0888888888888882aaaaaaaaaaaaaaaa3333333333333330a00000000000000a9222222222222220a111111111111170a222222222222290a000000000000009a999999999999990aaaaaaaaaaaaaaa09000000000000087a99999999999999079999999999999701000000000000029a9999999999999701111111111111179099999999999908a7999999999999991800000000000002a922222222222222989999999999999971888888888888829a
    | 11 => 0x999999999999913211111111111119232222222222222013333333333333333a000000000000009277777777777777732222222222222a1300000000000000277777777777777792777777777777792322222222222207138888888888888882222222222222220822222222222222079999999999999207777777777777779277777777777777932222222222222078777777777777777211111111111112390000000000000719999999999999991011111111111117092222222222222213777777777777701999999999999990718888888888888820000000000000007a7777777777777729777777777777772988888888888830717777777777777132222222222222220700000000000003190000000000000087999999999999997099999999999999819999999999999780888888888888809777777777777778299999999999999807777777777777701922222222222222798888888888888829999999999999999777777777777777317777777777777029999999999999997077777777777779a8222222222222228999999999999908a7aaaaaaaaaaaaa329aaaaaaaaaaaaa329999999999999978a2222222222222228999999999999998000000000000000131111111111111239111111111111112311111111111112391111111111111123111111111111110a33333333333333011111111111111109
    | 12 => 0x2222222222222271333333333333337922222222222222810000000000000231000000000000009311111111111118701111111111111197222222222222713033333333333333a22222222222222207
    | _ => 0
  (limb >>> ((i % 64) * 64)) % 18446744073709551616

def gBlankProofNeg (i : Nat) : Nat :=
  let limb : Nat := match i / 64 with
    | 0 => 0x888888888888802b00000000000143bd33333333333089cd99999999999999c433333333333333b83333333333401c9833333333333502b8000000000000134b444444444443501bcccccccccccccc843333333333333301111111111111118b33333333333333b8000000000000008bcccccccccccbd8934444444444443cb88888888888889bc3999999999998abc044444444444444c888888888889bc14333333333333333c2999999999999992344444444444444c83333333333502c9833333333333333d899999999999308453333333333502b9800000000002358cb000000000000009344444444445cd089888888888884c9b3333333333333331944444444445cd18900000000000000c3000000000000004c111111111129a4bc11111111114859acbbbbbbbbbbb19c80000000000000004ccccccccccccccc049999999999a12b34bbbbbbbbbb3958a088888888888888d444444444444444b8888888888888881bcccccccccccccc50bbbbbbbbbbbbbba133333333333333c088888888888888c4bbbbbbbbbbbbbba133333333333333c0999999999999992b999999999999992bbbbbbbbbbbbbbb32bbbbbbbbbbbbbb9299999999999999b2333333333333332c33333333333333c2bbbbbbbbbbbbbb4a33333333333333c2333333333333332c333333333333910a111111111111098b9999999999999923
    | 1 => 0xbbbbbbbbbbbbbb4a88888888888888d499999999999999d400000000000285cd00000000000028590000000000000059000000000000005900000000000000950000000000000095888888888888889599999999999999849999999999812b342222222222289abcbbbbbbbbbb93a1520000000000008c938888888888c0d125111111111111110d00000000000123d4999999999998c34b333333333334b98c8888888888884c3544444444445cd089999999999999941344444444443cd089000000000000004b88888888880c23d5ccccccccccd4580188888888888888d488888888888849b3111111111129a3bcbbbbbbbbbbbb1902111111111111143dcccccccccccc431dbbbbbbbbbbbb890d999999999999104a33333333333333483333333333b9c108333333333333b9c099999999990c23d533333333331b29dabbbbbbbbbbbb3140888888888888493500000000004859ad444444444444180988888888888888d18888888888041cb33333333333333319000000000000001d333333333333334a33333333333333d84444444444444c98bbbbbbbbbbbbb10811111111111111abccccccccccccccb233333333333333483333333333333328bbbbbbbbbbbbbba0000000000000004c00000000000000493333333333333329111111111111113999999999999999239999999999999932888888888888802c
    | 2 => 0x8888888888abd043999999999999990399999999999999230000000000000084999999999999993d9999999999999984333333333333334833333333333333d000000000028cbd933333333333330c98cccccccccccc123d8888888888888014bbbbbbbbbbbb028d111111111111cd02bbbbbbbbbbbbbb38000000000000004388888888888888b3bbbbbbbbbbbbbb3888888888888888d31111111111111183111111111111118b11111111111111b8999999999999992bcccccccccccccc5833333333333333290000000000000049333333333333330933333333333333295555555555555589111111111111118b44444444444444b800000000000000b1cccccccccccccc48cccccccccccccc9444444444444444c89999999999999243999999999993480233333333333914083333333333338905888888888888882b888888888888882b88888888888888b2cccccccccccccc8588888888888888b2000000000000003bccccccccccc8b052111111111111118bcccccccccccccc5800000000000813b4000000000000008b0000000000000b1811111111111409c8888888888888884d88888888888888d40000000000028bcd11111111111023481111111111132b8d3333333333333308111111111111098b99999999999a12b3888888888889a10b1111111111111189000000000000004d00000000000000d4
    | 3 => 0x92c5d5555555555555c9899999999999999852222222222222b3c9999999999999985bbbbbbbbbbbbbb52000000000000003c000000000000005b44444444444444b888888888888888b4bbbbbbbbbbbbbb493333333333333492cccccccccccccc84bbbbbbbbbbbbbb48bbbbbbbbbbbbbb3a99999999999999b2bbbbbbbbbbbbbb1acccccccccccccc05444444444444448d111111111111113a333333333333332933333333333333923333333333333392000000000000089c000000000000089b888888888888884d55555555555089cd9999999999999932333333333333331a44444444444023bd11111111111111babbbbbbbbbbbbbba1bbbbbbbbbbbbbb4a9999999999999923bbbbbbbbbbbbbb1a444444444444440d00000000000c23bd00000000000001c5888888888880b92d111111111111118d1111111111123abd444444444444441d88888888888459cdaaaaaaaaaaa143bd4444444444458a0d888888888888890bcccccccccccccc85000000000000004b888888888888881bcccccccccccccc05bbbbbbbbbbbbbb3299999999999999c500000000000000b3bbbbbbbbbbbbbb08888888888888883b000000000001234b111111111111119b88888888888888c4bbbbbbbbbbbbbb919999999999999925cccccccccccccc52000000000000005c000000000000005c44444444444444d8
    | 4 => 0x9999999999999cb23333333333335b2c333333333335b29a999999999999458a444444444440189c000000000000001d3333333333350b984444444444135b0dbbbbbbbbbbb9d21a11111111111111a344444444444444d0bbbbbbbbbbbb12cd44444444444510cd11111111119c028d1111111111134b9c44444444444391bc33333333333330c5888888888889a35c0000000000023dc58888888888a90451cccccccccccccc502222222222222c9b00000000003b124d44444444444444d8000000000002354dcccccccccccc12bd1111111111132bad11111111111111ba888888888888829dccccccccccc023bdcccccccccccccc050000000000000815111111111111140a000000000000089d888888888889d025000000000008b19d00000000001492a54444444444444498111111111114b29c111111111108325a000000000008b19c88888888888885c00000000000289cd5888888888888809dbbbbbbbbbbbbbb4acccccccccccc104d3333333333333b422222222222239abc333333333334591abbbbbbbbbbbbbb3244444444445108adaaaaaaaaaaa1bd43bbbbbbbbbbbbbb1a8888888888a0145d0000000000000059bbbbbbbbbbbbbbc29999999999999985000000000000005c11111111111111ab44444444444444d088888888888888d1bbbbbbbbbbbbbbc299999999999ba325bbbbbbbbbbbbbba2
    | 5 => 0x111111111111119cbbbbbbbbbbb30c41bbbbbbbbbbb30c123333333333333b12000000000000005c000000000000005c00000000000000c5444444444444440c999999999999991488888888888888b388888888888885bc88888888888888c388888888888a9450888888888888884b55555555555401898888888888888d34888888888888885c333333333354b9ac9999999999a835bc888888888889a53cbbbbbbbbbbb38c5a88888888888888c5444444444444449c8888888888b39ac5bbbbbbbbbbbbbb80000000000000004b0000000000021cd80000000000000d34333333333335a92bcccccccccccccc5833333333333332a93333333333345a91cccccccccccccc5000000000000158ad88888888888888451111111110248bd311111111111111bc33333333345b19accccccccccccc80d2444444444444448abbbbbbbbbbbbb8d4cccccccccc9bd385ccccccccccccc902222222222222223933333333333333929999999999999932cccccccccccb1934888888888888802d0000000000028935bbbbbbbbbbbbbb1a1111111111129a8d1111111111129dba888888888888884dbbbbbbbbbbbbbb1abbbbbbbbbbb9d028888888888889a35bcccccccccccccc580000000000098c3b99999999999994d80000000000098cb3cccccccccccccc58cccccccccccccc85111111111111118b33333333333338d4
    | 6 => 0xbbbbbbbbbbbcd19299999999999991b48888888888803914bbbbbbbbbbbbb31233333333338014923333333333314089bbbbbbbbbcd39124111111111111118b11111111111111b8bbbbbbbbbbbbb192bbbbbbbbbbbbb91833333333333cb90800000000000238cb99999999999c48359999999999999c35ccccccccccc91b0233333333333b9508000000000008c23b000000000008b19d4444444444449a3511111111111111ab11111111111111ba00000000000005bcbbbbbbbbbbbbbba13333333333333b983333333333335b0ccccccccccccccc50000000000000005c11111111111111ab9999999999999913000000000001289a00000000000238cbcccccccccccccc02aaaaaaaaaaaaa0c111111111111024354444444444444c053333333333b450c29999999999984c0199999999999bc3145555555555555b1c99999999999a532bbbbbbbbbbbbbb52099999999999ab23599999999999a35b233333333333b592a333333333333332b22222222222134bc22222222222203bc333333333333332c222222222223bc9a33333333333333b29999999999a43bc1000000000000bc320000000000082c5d000000000000005c444444444459801c99999999999995c0bbbbbbbbbbb9c08211111111111112babbbbbbbbbbbbba21111111111111118c1111111111111acbbbbbbbbbbbb12c9abbbbbbbbbbbbbc1a
    | 7 => 0x88888888888888bd000000000000003500000000000009850000000000000894888888888888884d88888888888888950000000000000008111111111111103288888888888888bd88888888888888b20000000000000895888888888888884d0000000000000095888888888880932588888888888888d0111111111111143d0000000000000895111111111111114800000000000000c333333333333333d111111111114305da11111111111138da333333333333341a0000000000000048888888888880392533333333333333b1bbbbbbbbbbbbbb4a333333333333330d000000000000819d8888888888a0415d44444444444444ba333333333339508a33333333345b19cd111111111140925d444444444448a3bd44444444445180ad888888888888884d888888888888495d99999999999999b1333333333333338dbbbbbbbbbbbbbb84dddddddddddddd8433333333333333d8dddddddddddddd48ccccccccccccc4d8bbbbbbbbbbbbbb48ddddddddddddd938ddddddddddddd39400000000000004d80000000000000d481111111111111d48999999999999993299999999999999d4ccccccccccccc90288888888888888d43333333333333329333333333333339233333333333b84c90000000001284cd9111111111110c48911111111112cb3491111111111134bc999999999999990329999999999999304
    | 8 => 0x415cd111111111114c05d44444444443b052d55555555555550c8aaaaaaaaaaaaa1b4111111111108b2da000000000003c2d5000000000000b12d333333333333845a888888888888890d88888888888893a588888888888839a53333333333333392ccccccccccccb0d299999999999983a599999999999938a5cccccccccccc0bd20000000000000b2d1111111111111b2d00000000008b92ac11111111114c325b444444444444448d3333333333338bad888888888888884d9999999999994c5d9999999999990c2d3333333333330b2d444444444444440d444444444444412d000000000000089d888888888888881d444444444444448d8888888888888032444444444444419233333333333333080000000000000093000000000000013d8888888888880923000000000000004d33333333333333808888888888888832000000000000819d333333333333349144444444444412ab00000000000008cd11111111111112cb44444444444444cd111111111111119a3333333333b405da888888888809ba25444444444444445888888888888888a444444444444444cd000000000000019299999999999998ba00000000000000351111111111111198111111111140923b0000000000000034000000000081329c4444444444440bad00000000008132ad000000000000003d444444444444448d
    | 9 => 0x11111111111111ab11111111111111ba1111111111111c4dcccccccccccccc0d000000000000001d888888888888884d8888888888888a0b888888888880a1bd0000000000014c5d0000000000081bad88888888888812ab444444444444025c8888888889a02cbd4444444444440b2d33333333333334c544444444441b052a4444444444402c5dcccccccccc3b052d111111111111119b4444444444440b2d4444444444448bad1111111111118bad99999999999990c244444444441b052c4444444444448bad333333333333338d1111111111118bad1111111111108bad0000000000812bad000000000000005c00000000000000c5ccccccccccccc032ccccccccccccc3053333333333333bca3333333333333b9a8888888888031a25222222222222293c3333333333333bc2bbbbbbbbbbb9ca12bbbbbbbbbbb30c52333333333333385a333333333333854a000000000000b21d000000000009a234bbbbbbbbbbbbbba49999999999993051bbbbbbbbbbbbbba1bbbbbbbbbbbbb91a8888888888888c4d333333333333391a0000000000000c4d3333333333345bcd111111111111b02d000000000000b8da888888888888b0d2000000000000004dbbbbbbbbbbbbc0d2bbbbbbbbbb3c0d52bbbbbbbbbbbbc0d2ccccccccccccb0d2444444444419052a9999999999999cb511111111114c305d44444444443b85ad
    | 10 => 0x333333333333502c333333333333b0c2000000000000032c3333333333b0c25d000000000000235c00000000003b2c5d333333333333339c3333333333305c2d000000000000005c00000000000000c54444444444444b1d11111111114025cd000000000000028b000000000000009b44444444444025cd99999999999994c50000000000004c5d1111111111402c5d3333333333b5c21d333333333333334c00000000000000bd333333333b05421d00000000000000cd0000000000000c32bbbbbbbbbbbbbba400000000000000cd44444444444410cd11111111111143cd44444444441b052d000000000000004811111111111111c5000000000000004c11111111114c325d000000000000004bbbbbbbbbbbbb402d11111111111119b2333333333b04512d0000000000812abd88888888888888a44444444444444481111111111111118433333333333331b20000000000000084333333333333b45c333333333333331c00000000000000bd44444444444410bd999999999999991b000000000000013dbbbbbbbbbbbbbb1d00000000000000bd11111111111111bd11111111111111ab00000000000000ba88888888809a2bcd00000000001234bd88888888888880b29999999999980b2d8888888888812abd88888888880c1a2d000000000000003d444444444444448d00000000008b92ad888888888888801d
    | 11 => 0xccccccccccccccd0000000000000002c00000000000000c5bbbbbbbbbbbbbc4dbbbbbbbbbbbbbb05ccccccccccccc39500000000000000c5000000000000003abbbbbbbbbbbbbb85bbbbbbbbbbbbb385000000000003295a00000000000004850000000000000034000000000000003900000000082b3d5a3333333333330d583333333333b8c5da000000000000003a00000000000003850000000000000589bbbbbbbbbbbbbb08888888888888092b999999999999990b0000000000008295bbbbbbbbbbbbbb8088888888888888b2111111111148325a333333333333331b333333333333338c333333333333338b111111111113529a3333333333333905000000000000003a3333333333b5c20d11111111111111ab0000000000001a2b8888888888881c2d888888888881a2bd1111111111108bad3333333333b458ad8888888888812badbbbbbbbbbbbbbb8055555555555555b8444444444444448d33333333333338ba3333333333333392333333333b580a2d0000000000003a2b111111111111b8da11111111111111480000000000812abd8888888888884c3b8888888888884c5d888888888888884d111111111111184a000000000081b2ad333333333333332c0000000000000059000000000000005c000000000000005c000000000000245c11111111111112cb333333333333512c00000000000002cb
    | 12 => 0x8392a5cccccccccc938da500000000008492a599999999999930523333333333b0c5d233333333333391a29999999999c0bad2000000000009a235cccccccccccccc450000000000000038
    | _ => 0
  (limb >>> ((i % 64) * 64)) % 18446744073709551616

def gBlankProofLocal : LocalBank where
  minor := ⟨16, multiFourFact, gBlankProofMinor⟩
  fiberCount := 303
  stock := multiStock
  cap := multiFactCap
  cutId := gBlankProofCut
  posIdx := gBlankProofPos
  negIdx := gBlankProofNeg

end PEqualNP.Outside.V_meta_123686__k12

namespace PEqualNP.Outside.V_meta_123686__k12

def gSquareProofWordCode (i : Nat) : Nat :=
  let limb : Nat := match i / 16 with
    | 0 => 0xf6e7f6e7f6e7f6e7f6e7f6e7f6e7f6e7f6e7f6e7f6e7f6e7f6e7f6e7f6e7f6e7000000000000000000000000000000000000ffffffffffffffff0000ffffffff1200120012001200120012001200120012001200120012001200120012001200000000000000000000000000000000000000000000000000ffff0000ffff0000e7e5e7e5e7e5e7e5e7e5e7e5e7e5e7e5e7e5e7e5e7e5e7e5e7e5e7e5e7e5e7e5000000000000000000000000ffffffffffff0000000000000000ffff00000000e5fde5fde5fde5fde5fde5fde5fde5fde5fde5fde5fde5fde5fde5fde5fde5fd000000000000000000000000ffff00000000000000000000ffffffff00000000e5e7e5e7e5e7e5e7e5e7e5e7e5e7e5e7e5e7e5e7e5e7e5e7e5e7e5e7e5e7e5e7000000000000000000000000ffff00000000ffffffffffff0000ffffffffffffe5e5e5e5e5e5e5e5e5e5e5e5e5e5e5e5e5e5e5e5e5e5e5e5e5e5e5e5e5e5e5e5000000000000000000000000ffff000000000000000000000000ffff000000000b080b080b080b080b080b080b080b080b080b080b080b080b080b080b080b080000000000000000000000000000ffffffffffffffffffff000000000000ffff081808180818081808180818081808180818081808180818081808180818081800000000000000000000000000000000ffffffffffffffffffffffff0000ffffecefecefecefecefecefecefecefecefecefecefecefecefecefecefecefecef00000000000000000000000000000000ffffffffffffffff00000000ffffffff080808080808080808080808080808080808080808080808080808080808080800000000000000000000000000000000ffffffffffffffff000000000000ffffe7ffe7ffe7ffe7ffe7ffe7ffe7ffe7ffe7ffe7ffe7ffe7ffe7ffe7ffe7ffe7ff0000000000000000000000000000ffffffffffffffffffffffffffffffffffffe7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e70000000000000000000000000000ffffffffffffffffffff00000000ffffffff03000300030003000300030003000300030003000300030003000300030003000000000000000000000000000000ffffffff0000000000000000000000000000e4ffe4ffe4ffe4ffe4ffe4ffe4ffe4ffe4ffe4ffe4ffe4ffe4ffe4ffe4ffe4ff000000000000000000000000000000000000ffffffffffffffffffffffffffff0018001800180018001800180018001800180018001800180018001800180018000000000000000000000000000000000000000000000000ffffffff00000000e4e7e4e7e4e7e4e7e4e7e4e7e4e7e4e7e4e7e4e7e4e7e4e7e4e7e4e7e4e7e4e7000000000000000000000000000000000000ffffffffffff00000000ffffffff
    | 1 => 0x1818181818181818181818181818181818181818181818181818181818181818ffffffffffffffffffffffffffff00000000000000000000ffffffff000000001800180018001800180018001800180018001800180018001800180018001800ffffffffffffffffffffffffffff000000000000000000000000000000000000f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7ffffffffffffffffffffffffffffffff0000000000000000ffffffffffff00001a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1affffffffffffffffffffffff0000ffffffffffffffffffffffff0000ffffffffedffedffedffedffedffedffedffedffedffedffedffedffedffedffedffedffffffffffffffffffffffffffffffffffffffffffffffffff0000ffff0000ffffe5f7e5f7e5f7e5f7e5f7e5f7e5f7e5f7e5f7e5f7e5f7e5f7e5f7e5f7e5f7e5f7ffffffffffffffffffffffffffffffff00000000000000000000ffff00000000081a081a081a081a081a081a081a081a081a081a081a081a081a081a081a081affffffffffffffffffffffff0000ffffffffffffffffffff000000000000ffff0312031203120312031203120312031203120312031203120312031203120312ffffffffffffffffffffffff0000ffffffff0000000000000000000000000000001a001a001a001a001a001a001a001a001a001a001a001a001a001a001a001affffffffffffffffffffffff0000ffff0000000000000000ffffffff00000000e4f7e4f7e4f7e4f7e4f7e4f7e4f7e4f7e4f7e4f7e4f7e4f7e4f7e4f7e4f7e4f7ffffffffffffffffffffffff0000ffff0000ffffffffffff00000000ffffffff0012001200120012001200120012001200120012001200120012001200120012ffffffffffffffffffffffff0000ffff00000000000000000000000000000000ffedffedffedffedffedffedffedffedffedffedffedffedffedffedffedffed000000000000000000000000ffff0000fffffffffffffffffffffffffffffffff7e5f7e5f7e5f7e5f7e5f7e5f7e5f7e5f7e5f7e5f7e5f7e5f7e5f7e5f7e5f7e5000000000000000000000000ffff00000000000000000000ffffffffffff00001a081a081a081a081a081a081a081a081a081a081a081a081a081a081a081a0800000000000000000000000000000000ffffffffffffffffffff0000ffffffff13001300130013001300130013001300130013001300130013001300130013000000000000000000000000000000ffffffff000000000000ffff0000ffff00001218121812181218121812181218121812181218121812181218121812181218000000000000000000000000000000000000000000000000ffffffffffff0000
    | 2 => 0x1b181b181b181b181b181b181b181b181b181b181b181b181b181b181b181b18ffffffffffffffffffffffffffffffffffff000000000000ffffffff00000000ffe7ffe7ffe7ffe7ffe7ffe7ffe7ffe7ffe7ffe7ffe7ffe7ffe7ffe7ffe7ffe7ffffffffffffffffffffffffffffffffffffffffffffffff00000000ffffffff1b001b001b001b001b001b001b001b001b001b001b001b001b001b001b001b00ffffffffffffffffffffffffffffffffffff00000000000000000000000000001812181218121812181218121812181218121812181218121812181218121812ffffffffffffffffffffffffffffffff000000000000000000000000000000001a001a001a001a001a001a001a001a001a001a001a001a001a001a001a001a00ffffffffffffffffffffffffffff00000000000000000000ffff0000ffff0000fde5fde5fde5fde5fde5fde5fde5fde5fde5fde5fde5fde5fde5fde5fde5fde5ffffffffffffffffffffffffffff000000000000000000000000ffff000000001808180818081808180818081808180818081808180818081808180818081808ffffffffffffffffffffffffffff0000ffffffffffffffff000000000000fffffcfffcfffcfffcfffcfffcfffcfffcfffcfffcfffcfffcfffcfffcfffcfffcffffffffffffffffffffffffffffff00000000ffffffffffffffffffffffffffff
    | _ => 0
  (limb >>> ((i % 16) * 512)) % 13407807929942597099574024998205846127479365820592393377723561443721764030073546976801874298166903427690031858186486050853753882811946569946433649006084096

def gSquareProofImage (i : Nat) : Nat :=
  let limb : Nat := match i / 682 with
    | 0 => 0x16008f5872e610071d5124d046339b65a5d891520984630d88a9df0650de1661072cf5a008051b71264922119d4da34c88a4508ce6179159e50df05e8050905cc2277c175c51348f8d139b6995a46152e234a1e12469840257838277cc2105c508151b7536a22cd29c4998472468cf44e9166159a57840039851093584679436d471948784819d6932e230a5a45d53e340e80201f7819a795844934510371d6d96a45975544938cf40e84720688b30a81f7820019e07e28648e695e6d475a4cc34b29c6522091c65d85954113ce1420440c09e69648e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040
    | _ => 0
  (limb >>> ((i % 682) * 6)) % 64

def gSquareProofBack : Nat → Nat
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | 3 => 4
  | 4 => 3
  | 5 => 5
  | 6 => 6
  | 7 => 7
  | _ => 0

def gSquareProofMask : Nat → Nat
  | 0 => 0xffffffffffff000000000000ffff
  | 1 => 0xe4e5e4e5e4e5e4e5e4e5e4e5e4e5e4e5e4e5e4e5e4e5e4e5e4e5e4e5e4e5e4e50000000000000000000000000000000000000000000000000000000000000000
  | 2 => 0xffff0000
  | 3 => 0x20002000200020002000200020002000200020002000200020002000200020000000000000000000000000000000000000000000000000000000000000000
  | 5 => 0x80008000800080008000800080008000800080008000800080008000800080000000000000000000000000000000000000000000000000000000000000000
  | 6 => 0xffff00000000
  | 7 => 0xffff000000000000
  | 8 => 0x100010001000100010001000100010001000100010001000100010001000100000000000000000000000000000000000000000000000000000000000000000
  | 15 => 0xffff0000000000000000000000000000
  | 16 => 0x1000100010001000100010001000100010001000100010001000100010001000000000000000000000000000000000000000000000000000000000000000000
  | 17 => 0x2000200020002000200020002000200020002000200020002000200020002000000000000000000000000000000000000000000000000000000000000000000
  | 18 => 0xffff00000000000000000000000000000000
  | 20 => 0x8000800080008000800080008000800080008000800080008000800080008000000000000000000000000000000000000000000000000000000000000000000
  | 21 => 0xffff000000000000000000000000000000000000
  | 22 => 0x10001000100010001000100010001000100010001000100010001000100010000000000000000000000000000000000000000000000000000000000000000000
  | 23 => 0xffffffffffffffffffffffff0000000000000000000000000000000000000000
  | _ => 0

def gSquareProofTerms : Nat → List CellTerm
  | 0 => [(0, gSquareProofMask 0), (256, gSquareProofMask 1), (16, gSquareProofMask 2), (257, gSquareProofMask 3), (259, gSquareProofMask 5), (32, gSquareProofMask 6), (48, gSquareProofMask 7), (260, gSquareProofMask 8), (112, gSquareProofMask 15), (264, gSquareProofMask 16), (265, gSquareProofMask 17), (128, gSquareProofMask 18), (267, gSquareProofMask 20), (144, gSquareProofMask 21), (268, gSquareProofMask 22), (160, gSquareProofMask 23)]
  | 1 => [(0, gSquareProofMask 2), (256, gSquareProofMask 3), (16, gSquareProofMask 0), (257, gSquareProofMask 1), (259, gSquareProofMask 17), (32, gSquareProofMask 18), (48, gSquareProofMask 15), (260, gSquareProofMask 16), (112, gSquareProofMask 7), (264, gSquareProofMask 8), (265, gSquareProofMask 5), (128, gSquareProofMask 6), (267, gSquareProofMask 22), (144, gSquareProofMask 23), (268, gSquareProofMask 20), (160, gSquareProofMask 21)]
  | 2 => [(0, gSquareProofMask 6), (256, gSquareProofMask 5), (16, gSquareProofMask 7), (257, gSquareProofMask 8), (259, gSquareProofMask 1), (32, gSquareProofMask 0), (48, gSquareProofMask 2), (260, gSquareProofMask 3), (112, gSquareProofMask 21), (264, gSquareProofMask 20), (265, gSquareProofMask 22), (128, gSquareProofMask 23), (267, gSquareProofMask 16), (144, gSquareProofMask 15), (268, gSquareProofMask 17), (160, gSquareProofMask 18)]
  | 3 => [(0, gSquareProofMask 7), (256, gSquareProofMask 8), (16, gSquareProofMask 6), (257, gSquareProofMask 5), (259, gSquareProofMask 22), (32, gSquareProofMask 23), (48, gSquareProofMask 21), (260, gSquareProofMask 20), (112, gSquareProofMask 2), (264, gSquareProofMask 3), (265, gSquareProofMask 1), (128, gSquareProofMask 0), (267, gSquareProofMask 17), (144, gSquareProofMask 18), (268, gSquareProofMask 16), (160, gSquareProofMask 15)]
  | 4 => [(0, gSquareProofMask 18), (256, gSquareProofMask 17), (16, gSquareProofMask 15), (257, gSquareProofMask 16), (259, gSquareProofMask 3), (32, gSquareProofMask 2), (48, gSquareProofMask 0), (260, gSquareProofMask 1), (112, gSquareProofMask 23), (264, gSquareProofMask 22), (265, gSquareProofMask 20), (128, gSquareProofMask 21), (267, gSquareProofMask 8), (144, gSquareProofMask 7), (268, gSquareProofMask 5), (160, gSquareProofMask 6)]
  | 5 => [(0, gSquareProofMask 15), (256, gSquareProofMask 16), (16, gSquareProofMask 18), (257, gSquareProofMask 17), (259, gSquareProofMask 20), (32, gSquareProofMask 21), (48, gSquareProofMask 23), (260, gSquareProofMask 22), (112, gSquareProofMask 0), (264, gSquareProofMask 1), (265, gSquareProofMask 3), (128, gSquareProofMask 2), (267, gSquareProofMask 5), (144, gSquareProofMask 6), (268, gSquareProofMask 8), (160, gSquareProofMask 7)]
  | 6 => [(0, gSquareProofMask 23), (256, gSquareProofMask 22), (16, gSquareProofMask 21), (257, gSquareProofMask 20), (259, gSquareProofMask 8), (32, gSquareProofMask 7), (48, gSquareProofMask 6), (260, gSquareProofMask 5), (112, gSquareProofMask 18), (264, gSquareProofMask 17), (265, gSquareProofMask 16), (128, gSquareProofMask 15), (267, gSquareProofMask 3), (144, gSquareProofMask 2), (268, gSquareProofMask 1), (160, gSquareProofMask 0)]
  | 7 => [(0, gSquareProofMask 21), (256, gSquareProofMask 20), (16, gSquareProofMask 23), (257, gSquareProofMask 22), (259, gSquareProofMask 16), (32, gSquareProofMask 15), (48, gSquareProofMask 18), (260, gSquareProofMask 17), (112, gSquareProofMask 6), (264, gSquareProofMask 5), (265, gSquareProofMask 8), (128, gSquareProofMask 7), (267, gSquareProofMask 1), (144, gSquareProofMask 0), (268, gSquareProofMask 3), (160, gSquareProofMask 2)]
  | _ => []

def gSquareProofCount : Nat → Nat
  | 7 => 24
  | 8 => 36
  | 9 => 5
  | _ => 0

def gSquareProofBase : Nat → Nat
  | 7 => 0
  | 8 => 24
  | 9 => 60
  | _ => 0

def gSquareProofState (i : Nat) : Nat :=
  let limb : Nat := match i / 85 with
    | 0 => 0x58b1c40810003cb1c408101f3cb1c40810163cb1c40817d63cb1c40810000253c708101b58b1c40810162c71030810000164870810162c718408102558b1c408102358b1c408102258b1c408102658b1c408101f58d1c408101f50f1c408101f3cc1c40810243cb1c40810233cb1c40810223cb1c408100f2c718408101958f2c708101648f2c70810163cb1c508101c58b1c40810164cb1c408101648b1c408101644b1c408101640b1c40810193cb1c40810183cb1c40810173cb1c40810153cb1c408102458b1c40810253cb1c40817d93cb1c40817d73cb1c40818d63cb1c40818963cb1c40817d53cb1c408158f2c71840810009511c40810007d44c408100064f34b1c100058f2c71430007d83ce1c10007d848b1c10008963ce08100094f38708102544b1c40810258cf1c40810248962c408102458b24408102460b1c408102458c1c40810245cb1c408101f5912ca1c102564f2c708101f58f3891c101f5922c91c10245922c708102258f38708102458e2c70810227162c408101648b1c6081
    | _ => 0
  (limb >>> ((i % 85) * 48)) % 281474976710656

def gSquareProofJump (i : Nat) : Nat :=
  let limb : Nat := match i / 178 with
    | 0 => 0x2dfe71916c631b3f062761cc2e0890da6430386008b350023df17d1892f3466103fd4baf7097116f2da6661a2f40b0735a22fe94112165a52b4c058e0c8480241e08912264526f69404794d1c1c596bac2be499616f80a6f38554a1827e2884b4fb4015bc577c54aca25155b022a3f34782160a6ceb1493b228a4aa505d889ef9013dfc71232b842a1549eb5693904226b37e711ee098aab92df543dc9ba4a6f0c907821421be2c9bfa4960e8c425f1ac6322435a64777908cdc18e25802096124547bc22053060ae322356c209d9c551b30ca8db21b4c8425be882e8f10195d1fa7343e53cc23949043c8f05403c0fc860170c903b8fe1eb26e0002c878d77837c481db5840ce79c749f20027731ca6e40be5b470c7382b05304e19808f5080f83b81befd02e90404da5807b8b00b54d00f3f600db286efb90d91f719bf08356bfc68d468cd7ec192e6033697464cf5025f66012a6a315ee860f69009fac17a0a02e76bc5ab790b18f615b5402a47380ac9a8a54b002b1e62846744e99d0155d513b7d42659b84ae09091e0c11abfa2249b042b6f08147d0fa8061e6ba43a8708710b40db2c81a7b6432fcf861dc40cbf3e18444c2ec7e0591ac0b2358155fc828de204d8b50925641160ec20f90821c1707a3b40e43641a810031cd105b1a00a791412fb3021c1703a8f0064a740ac9a8111b801ae5a0254d4028f3001de5
    | 1 => 0x160cb28af6b61a7ee4af66b857b9fab9f4d1afe922bd8955a8b28af0f615edc22bcf206b80b2b19ab15e4f634d31156f2caa96420f774e31dea43deefaa5cca542eee1dc6c14e93b077009533dca02da1c359672896e70d6db6a55f64438b52859570d791ca4783067e90a8d6b60d77cea2739435afe8879ba51234ea1774d4093a06b6940d6daa1adc6c35b57a7d7ad0d6f4821fec93c89806bfae19eedc9d6e1c358ada71c1d0d685a9b41ec439700cf5294d3d7c995a9c65e1a25552b4c3c40926a3d2e9660c7e0c4b3e9295440461cfb2356654a31241eee3526fde249c2b48aa3e02e0f120f0a23d1a317e33e2ef3a11c9c88b712446a0002cde8918a418af5e2156702bb018c4fe72ac02eb45ba0285625d14b1b2213c214e84a1af9d112990a21e4c147d9c27f3950ead0219fb642b69826d9dd08bf580f4db41a3fa8266644bf18205d28126a241af67900d549fdb803e39e823ebe8fc8309f5b8c3e3a0002f31045d05aa29d9313ad003da8443b289edb313bbd8003fb0c05e7d1e931b3bad54796078f0fc5280dc9106548735ac8d68af9dd4ee0fe7381ae748ecc5e9d536a0ff3ea746d0c35fbd07be6035a870625f1ce693b87778c393a48715f48e0cf300bcfa0e69266f6088dc8811b5f410df19a1adffcd8a908676e535b97a624130319e0191acd35231c6962b407f619a1b6633bd3017c89ccc9cd995946
    | 2 => 0x7e65ac422169d1b2d66838079f28fb3ce1c7f72f2b5c47ba9f3aa18912ec40e2b531821ddb555391efa903df82031edf8f34d40ff150f3b3dc79cef38e68c601a30d45ab449e813ae62c12712224d21807e1336eada6d458640314d001dd102e1f405d86d366b5a49bc345c221de4043aef7da0fdbb3d3af13f7bc39d7e463b8987f33f3c46ec7817143d8a086b9754c1868583c619c82687ff82481b18701a4d9abe40e75d52841a01ad41cd111487b3ed2800b41fc280d07bf8e774c4c55b258a5f198d7d06be13484d3870b42d96f4487bd07652eb0c95c3c900798e3ae0300ddc37cf54913340cfcde305ba836c0e590eeb22057663a85488b04c0031f820eea054ca20882d8130ad004c44010c1e033ae452462862215180c5cc649f0476fe84212a1c16ccc56f28545498607db184ff8c454804605b8406331c5c40c36914337658a01af1885c8c24d382301188a92a1c94bec166842223d8883671cc93857634c327040ac4c018cbea5b5ee42402b0842f11d48dec052d4344ac0ae216194728bf6d84356b80a2c13191b22be48a025499886fa21d0240bd44702648308038a1dda3ebc5c303646f0aa98519c634bb4004271398828ff1d8528ba6428371098a606b199400b9719457880ae1c4115e75ab777a46b882ac58f21a7852b6769c57e5e2d565115f3e0b454c057ddeacd61215f90e35d6e164ed2ac5ff4
    | 3 => 0x1ce4ecc55a3c77c1d3e185b1ce224fc63fc7395a3e13e91cf86cc576d06fe64bc965e8813a4c567cdf0ef58e796262a29efb75ec779c83e9b7d7ca76239d4ed8ab380e75a51df5d6f86c3073f910e74781cec7839d9f473b618ef3977c2a2ac54ee23429b0e782e1cfeb4f7436073fab0e70167b2328c5452deab8b0e71031be1063bdbe46f811bd18101ce51037f9f5e6c093c9fb28409a2f17999e0b2787fd97632fa61fc85ddc91c0ebaef77a5b81ff245dcee307f613632f2238da99c681d87ffd6633feeee68499efd131978f76b3bc3af5b5d8aad3add8e0fe0e0c646943ffd907f4c80ff1fe3af955d4b2107f0190ff2b81fc4a43feba3a5ef20fe4163ae4ddd0d5ab191248045441fe4cc3fcf9b9db71733650e5432c3fed90e3a6071b5021fc35871d000ebc651c70b4e447bdc6cc7b5deae713086e140b14052c381a6a6fa99ede55cd4202ebeaa287dc5a4b8150c3fad3b4aeac5817e8dd70543fc8c32028e6e3952a8293075b38b24a266db8eada5fc5b2812b613956bbf92b910f0319bf2a4894
    | _ => 0
  (limb >>> ((i % 178) * 23)) % 8388608

def gSquareProofStart (i : Nat) : Nat :=
  let limb : Nat := match i / 409 with
    | 0 => 0xa7a678c1f76f9765494d521244811a4591043108404fd3dcf13b4e9394e1368d6348cc320c22f0b82c8ae25c801e8741b8681705013c4b128460f0340a828098220781c0681805c15044100380a0200600c00
    | _ => 0
  (limb >>> ((i % 409) * 10)) % 1024

def gSquareProofBank : OrbitBank where
  words := 40
  perms := 8
  word := gSquareProofWordCode
  terms := gSquareProofTerms
  back := gSquareProofBack
  image p w := gSquareProofImage (p * 40 + w)
  count := gSquareProofCount
  ids k i := decodeWireIds 6 10 (gSquareProofState (gSquareProofBase k + i))
  links k i :=
    let pos := gSquareProofBase k + i
    let low := gSquareProofStart pos
    (List.range (gSquareProofStart (pos+1) - low)).map (fun j => gSquareProofJump (low+j))

def gSquareProofRoots : List Nat := [4076, 182657, 164202, 147745, 134485, 288729, 442734, 559447, 420110, 533826, 270349, 575906, 426379, 549186, 404854, 305704, 451517, 437158, 543581, 526225, 263173, 585114, 566659, 410938, 393582]

def gSquareProofStock : List Nat := [decodeGridWord 3840344179, decodeGridWord 1572876, decodeGridWord 50332032, decodeGridWord 134742257, decodeGridWord 3856990724, decodeGridWord 301989898, decodeGridWord 1244416, decodeGridWord 402718208]

def gSquareProofMinor (i : Nat) : Nat :=
  let limb : Nat := match i / 204 with
    | 0 => 0x4c3a0482801b0a71c1a41c1a70c1944c3a74c3a78b797482808b7848b7970b1971b0a74c9a19b3719b1713937119187382774c2a00c194091840c194bc3a049380191841b0971b07408197091941b0a70b097393770c1371c1840b0971b08448284140a41b08b1c1ab1b0a94c3a91b0ad4938d4828d1918d1b0af8b79f4c3af0c19f0b090030140b19438370392700c0970c1241918719184030270302
    | _ => 0
  (limb >>> ((i % 204) * 20)) % 1048576

def gSquareProofCut (i : Nat) : Nat :=
  let limb : Nat := match i / 455 with
    | 0 => 0x5f12104485f4b0901c29120a8d29023118206e138412a6b3704098104a18d347d3e9f5327d3e9f4fa140a264e6733e9f4fa140a264e699399f4fa7d3e8a85415338a82a2a150a82a2a150a8546e208a8be5f1ba185437498dc482914a1814371b828484615118543a081ad223a1d0404e750e940e8812d9c43e15401c4ea0d8d07432748d080ea743896c3e2e400691a1f0c9d6341d3a064e2573896c3a5a051703a5b0aa005c6111176341f3007e411953299666c0aacc9d0933bc22f1731399e06c8b98a4d178bb9966f08bb9a2eb3534254ca65345e2ea6534254ca600004020301afc904d1f0d4d8260080002035f8144c870984cb0580984d46a31a8d546bf028d466580984c2613572fc6aae1aab80a355fab806031a8d40603
    | _ => 0
  (limb >>> ((i % 455) * 9)) % 512

def gSquareProofPos (i : Nat) : Nat :=
  let limb : Nat := match i / 64 with
    | 0 => 0x2222222222222078777777777777771988888888888888027777777777777329222222222222278a2222222222222807111111111111178a0000000000000329777777777777772aaaaaaaaaaaaaaa7277777777777777a2333333333333392a7777777777777a29777777777777031200000000000007133333333333333071333333333333310733333333333339a2999999999999907122222222222221030000000000000087000000000000007888888888888888072222222222222a782222222222223017777777777777778000000000000008a2aaaaaaaaaaaaa031aaaaaaaaaaaaaa21000000000000008900000000000000981111111111111192111111111111112900000000000000922222222222223019888888888888710a1111111111111708000000000000031211111111111108730000000000007a813333333333333321aaaaaaaaaaaaa29333333333333333782222222222222201333333333333338722222222222222871111111111111178000000000000008999999999999210733333333333332a9188888888888889a2aaaaaaaaaaa80137aaaaaaaaaaaaa78088888888888a231922222222222222a72222222222222a9888888888888871037777777777703291000000000000087a999999999999980700000000000008a7333333333333307122222222222221303333333333333017
    | 1 => 0x222222222222978a000000000000007a222222222222978a88888888888882137777777777777732aaaaaaaaaaaaaa273333333333320719999999999999998022222222222298a71111111111111178aaaaaaaaaaaaaa2100000000000001798888888888888890aaaaaaaaaaaaaa129999999999999910888888888888883199999999999999319999999999999930aaaaaaaaaaaaaa21999999999999990722222222222222a0777777777777829a00000000000002a9777777777777710a222222222222220a000000000000009a777777777778130a9999999999999710222222222222220a99999999999993100000000000002931111111111111a3299999999999999013aaaaaaaaaaaaa231111111111111189a777777777777729388888888888888029999999999999031000000000000000aaaaaaaaaaaaaa03177777777777777218888888888888872aaaaaaaaaaaaaa20aaaaaaaaaaaaaa0233333333333333a000000000000009a29999999999999920aaaaaaaaaaaaa130aaaaaaaaaaaaaa27aaaaaaaaaaaaaa02000000000000a9783333333333333309222222222222220a22222222222227082222222222222087aaaaaaaaaaaaaa90777777777777771a0000000000000239000000000000003822222222222227a8111111111111129a9999999999999170000000000000029a3333333333333078
    | 2 => 0x2222222222222701999999999999901300000000000000288888888888888231333333333333387022222222222228707777777777777231777777777777772811111111111117238888888888888107777777777777778388888888888888202222222222222287333333333333210788888888888881327777777777777782888888888888881288888888888888722222222222222078888888888888882088888888888888720000000000007132111111111111117811111111111111a2aaaaaaaaaaaaaa21999999999999997033333333333330190000000000000879222222222222278a0000000000000319aaaaaaaaaaaaa13211111111111110790000000000000079111111111111130933333333333328a977777777777770197777777777777109111111111111112933333333333330291111111111111127111111111111112911111111111111182222222222223017222222222222223911111111111111a2000000000000003811111111111119a822222222222222189999999999992013222222222222221a3333333333333309000000000000002900000000000732188888888888888892222222222222220777777777777789a2222222222229103a33333333333331a8aaaaaaaaaaaaaa72999999999999a780aaaaaaaaaaaaaa718888888888888832888888888888803111111111111117a8
    | 3 => 0xaaaaaaaaaaaaaa12333333333333301a33333333333339013333333333333019aaaaaaaaaaaaaa30999999999999903111111111111118a3999999999999993733333333333333a033333333333338a1333333333333378a22222222222229319999999999999013222222222222213a000000000000031a111111111111113a999999999999990a222222222222209a000000000000007a000000000000002a111111111111130a222222222222228a000000000000007a777777777777772a000000000000008a777777777777298a777777777777770a222222222222220a88888888888888238888888888888832aaaaaaaaaaaaaa108888888888888329111111111111119a3333333333333378000000000000009a222222222222227877777777777779a8999999999999978aaaaaaaaaaaaaa107aaaaaaaaaaaaa10388888888888883219999999999999907aaaaaaaaaaaaaa13999999999999997022222222222228a9888888888888829a99999999999990789999999999999071aaaaaaaaaaaaa132aaaaaaaaaaaaa130333333333333338a7777777777777729111111111111118a000000000000002999999999999990789999999999999701aaaaaaaaaaaaaa209999999999999903777777777777729a11111111111111822222222222222078
    | _ => 0
  (limb >>> ((i % 64) * 64)) % 18446744073709551616

def gSquareProofNeg (i : Nat) : Nat :=
  let limb : Nat := match i / 64 with
    | 0 => 0x3333333333333318bbbbbbbbbbbbb90c888888888888813033333333333333c888888888888888b4444444444444038199999999999999b133333333333333c0bbbbbbbbbbbbbb48bbbbbbbbbbbbbb84bbbbbbbbbbbbbb48cccccccccccccc84bbbbbbbbbbbbbb483333333333391408333333333333331933333333333333191111111111111139cccccccccccccc84bbbbbbbbbbbbb0890000000000000194111111111111118b111111111111118b11111111111111b844444444444444b8333333333330cb98000000000000008b1111111111111483bbbbbbbbbbbbb41311111111111111c00000000000000018000000000000001b111111111111110c111111111111110433333333333333043333333333330b989999999999991b34bbbbbbbbbbbbbb91bbbbbbbbbbbbbb3011111111111193bcbbbbbbbbbbb19c80111111111111114c000000000000004c444444444444449b8888888888888803333333333333339b333333333333338bcccccccccccccc9b00000000000000b80000000000008c9344444444444c018999999999999999841111111111114b3999999999999999b1444444444444180933333333333333483333333333333348999999999991bc34333333333333b9c0111111111111118b888888888888881b111111111111118b333333333333331900000000000000933333333333333319
    | 1 => 0x8888888888888883333333333333331b888888888888888399999999999999043333333333333398444444444444483b333333333333b90c888888888888881b888888888888884311111111111111b9444444444444410c000000000000008b888888888888810b111111111111140c000000000000003b444444444444419c000000000000003c00000000000000bc444444444444440c000000000000081b444444444444431b8888888888888883bbbbbbbbbbbbbb1099999999999999b1333333333333334144444444444444b0999999999999c31b000000000000009b333333333333334100000000000000c33333333333333b0c111111111111104c000000000000003c444444444444440c111111111111119c888888888888839c111111111111140300000000000000bc333333333333341bbbbbbbbbbbbb4c133333333333333390bbbbbbbbbbbbb438bbbbbbbbbbbbb4034444444444444b03444444444444431b000000000000004b4444444444444b30ccccccccccccc143bbbbbbbbbbbbb4831111111111111403000000000000018bccccccccccccc30b44444444444440b188888888888888133333333333333308888888888888810bbbbbbbbbbbbbb91c00000000000000c311111111111113948888888888888834000000000000004ccccccccccccc8b09000000000000004b3333333333333319
    | 2 => 0x8888888888888093bbbbbbbbbbbbbc300000000000000184888888888888890444444444444443194444444444444318888888888888890311111111111111380000000000000039cccccccccccccb90bbbbbbbbbbbbb3c8444444444444413844444444444443b833333333333333091111111111111409bbbbbbbbbbbbb3481111111111114c09bbbbbbbbbbbbb43800000000000000b84444444444444138bbbbbbbbbbbbb138333333333333339011111111111111b9111111111111104c444444444444410c000000000000009bbbbbbbbbbbbbbb08111111111111118b33333333333334b833333333333333801111111111111408000000000000008b333333333333330b88888888888888300000000000000048bbbbbbbbbbbbbb8088888888888888b0333333333333338088888888888888300000000000000389000000000000004c44444444444441c93333333333333308000000000000004c111111111111104c333333333333314911111111111111c800000000000008190000000000000003000000000000041c33333333333330bc000000000000003b333333333333408188888888888888c4333333333333330888888888888888b300000000000013b41111111111111119bbbbbbbbbbbbb834bbbbbbbbbbbbbb80bbbbbbbbbbbbbc9199999999999998c4999999999999993111111111111111b9
    | 3 => 0x111111111111140cbbbbbbbbbbbbbb1c333333333333330cbbbbbbbbbbbbbb0c444444444444413c000000000000003c999999999999994c888888888888883c444444444444431c999999999999991c33333333333334b9333333333333330c000000000000003c00000000000000c433333333333333c1333333333333331c444444444444440b44444444444444b0888888888888881bbbbbbbbbbbbbb041cccccccccccccc311111111111111184333333333333331bbbbbbbbbbbbbbb4888888888888888b1bbbbbbbbbbbbbb48333333333333331b00000000000000b488888888888888949999999999999984ccccccccccccccb199999999999998c4000000000000001c3333333333333349000000000000001b3333333333333348ccccccccccccccb8999999999999998bcccccccccccccb91cccccccccccccb139999999999999840000000000000008b111111111111114c888888888888880b11111111111111480000000000000084000000000000081b00000000000008b9111111111111140c11111111111114c399999999999999c433333333333333b899999999999999c133333333333333b0000000000000081b888888888888809b444444444444413000000000000000c33333333333333b4811111111111110480000000000000813
    | _ => 0
  (limb >>> ((i % 64) * 64)) % 18446744073709551616

def gSquareProofLocal : LocalBank where
  minor := ⟨16, multiFourFact, gSquareProofMinor⟩
  fiberCount := 303
  stock := multiStock
  cap := multiFactCap
  cutId := gSquareProofCut
  posIdx := gSquareProofPos
  negIdx := gSquareProofNeg

end PEqualNP.Outside.V_meta_123686__k12

namespace PEqualNP.Outside.V_meta_123686__k12

def gSplitProofWordCode (i : Nat) : Nat :=
  let limb : Nat := match i / 16 with
    | 0 => 0x77f077f077f077f077f077f077f077f077f077f077f077f077f077f077f077fffffffffffffffffffffffff0000ffffffff0000000000000000000000000000007f007f007f007f007f007f007f007f007f007f007f007f007f007f007f007fffffffffffffffffffffffff0000ffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffff0000ffff000000000000000000000000000000001700170017001700170017001700170017001700170017001700170017001700000000000000000000000000ffffffffffffffffffff000000000000000000001300130013001300130013001300130013001300130013001300130013001300000000000000000000000000ffff00000000ffffffff000000000000000000001a001a001a001a001a001a001a001a001a001a001a001a001a001a001a001a0000000000000000000000000000000000ffffffff0000ffffffffffffffffffff17001700170017001700170017001700170017001700170017001700170017000000000000000000000000000000ffffffffffff0000000000000000000000001200120012001200120012001200120012001200120012001200120012001200000000000000000000000000000000000000ffff0000000000000000000000000900090009000900090009000900090009000900090009000900090009000900000000000000000000000000ffff0000ffff0000ffffffffffffffffffffffff0700070007000700070007000700070007000700070007000700070007000700000000000000000000000000ffffffffffff0000ffff000000000000000000000100010001000100010001000100010001000100010001000100010001000100000000000000000000000000ffff000000000000ffff000000000000000000000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000000000000000000000000000000ffffffff00000000ffffffffffffffffffff080008000800080008000800080008000800080008000800080008000800080000000000000000000000000000000000ffff00000000ffffffffffffffffffff07ff07ff07ff07ff07ff07ff07ff07ff07ff07ff07ff07ff07ff07ff07ff07ff0000000000000000000000000000ffffffffffffffffffffffffffffffffffff07000700070007000700070007000700070007000700070007000700070007000000000000000000000000000000ffffffff000000000000000000000000000000ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff000000000000000000000000000000000000ffffffffffffffffffffffffffff
    | 1 => 0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ffffffffffffffffffffffffffffffffffff00000000ffffffffffffffffffffff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ffffffffffffffffffffffffffffffffffff0000000000000000000000000000f87ff87ff87ff87ff87ff87ff87ff87ff87ff87ff87ff87ff87ff87ff87ff87fffffffffffffffffffffffffffffffff00000000000000000000000000000000fa00fa00fa00fa00fa00fa00fa00fa00fa00fa00fa00fa00fa00fa00fa00fa00ffffffffffffffffffffffffffff0000ffffffff0000fffffffffffffffffffffa00fa00fa00fa00fa00fa00fa00fa00fa00fa00fa00fa00fa00fa00fa00fa00ffffffffffffffffffffffffffff00000000ffff000000000000000000000000f900f900f900f900f900f900f900f900f900f900f900f900f900f900f900f900ffffffffffffffffffffffffffff000000000000ffff00000000000000000000f800f800f800f800f800f800f800f800f800f800f800f800f800f800f800f800ffffffffffffffffffffffffffff0000ffff00000000fffffffffffffffffffff8fff8fff8fff8fff8fff8fff8fff8fff8fff8fff8fff8fff8fff8fff8fff8ffffffffffffffffffffffffffffff00000000fffffffffffffffffffffffffffff800f800f800f800f800f800f800f800f800f800f800f800f800f800f800f800ffffffffffffffffffffffffffff000000000000000000000000000000000000f7fff7fff7fff7fff7fff7fff7fff7fff7fff7fff7fff7fff7fff7fff7fff7ffffffffffffffffffffffffffffffffff0000ffffffff00000000000000000000fefffefffefffefffefffefffefffefffefffefffefffefffefffefffefffeffffffffffffffffffffffffff0000ffffffffffff0000ffffffffffffffffffffedffedffedffedffedffedffedffedffedffedffedffedffedffedffedffedffffffffffffffffffffffffffffffffffffff0000ffffffffffffffffffffffffff80ff80ff80ff80ff80ff80ff80ff80ff80ff80ff80ff80ff80ff80ff80ff80000000000000000000000000ffff0000ffffffffffffffffffffffffffffffff127f127f127f127f127f127f127f127f127f127f127f127f127f127f127f127fffffffffffffffffffffffff0000ffff0000ffff000000000000000000000000017f017f017f017f017f017f017f017f017f017f017f017f017f017f017f017fffffffffffffffffffffffffffffffff00000000ffff00000000000000000000087f087f087f087f087f087f087f087f087f087f087f087f087f087f087f087fffffffffffffffffffffffff0000ffffffff00000000ffffffffffffffffffff
    | 2 => 0xff7fff7fff7fff7fff7fff7fff7fff7fff7fff7fff7fff7fff7fff7fff7fff7fffffffffffffffffffffffffffffffffffff0000000000000000000000000000ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ffffffffffffffffffffffffffffffffffffffff000000000000000000000000ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ffffffffffffffffffffffffffffffffffff0000ffff00000000000000000000
    | _ => 0
  (limb >>> ((i % 16) * 512)) % 13407807929942597099574024998205846127479365820592393377723561443721764030073546976801874298166903427690031858186486050853753882811946569946433649006084096

def gSplitProofImage (i : Nat) : Nat :=
  let limb : Nat := match i / 682 with
    | 0 => 0x8a17e078f30910608155651349045d38d70a2db2076436856170228607de75c6da6585d65544d24503ce34c2ca2481c61440c20408a17e078f30910608155651349045d38d70a2db2076436856170228607de75c6da6585d65544d24503ce34c2ca2481c61440c2040
    | _ => 0
  (limb >>> ((i % 682) * 6)) % 64

def gSplitProofBack : Nat → Nat
  | 0 => 0
  | 1 => 1
  | 2 => 0
  | 3 => 1
  | _ => 0

def gSplitProofMask : Nat → Nat
  | 10 => 0xffffffffffffffffffff
  | 11 => 0xffff00000000000000000000
  | 12 => 0xffff000000000000000000000000
  | 13 => 0x7f007f007f007f007f007f007f007f007f007f007f007f007f007f007f007f0000000000000000000000000000000000000000000000000000000000000000
  | 14 => 0x800080008000800080008000800080008000800080008000800080008000800000000000000000000000000000000000000000000000000000000000000000
  | 15 => 0xffff0000000000000000000000000000
  | 16 => 0x1000100010001000100010001000100010001000100010001000100010001000000000000000000000000000000000000000000000000000000000000000000
  | 17 => 0x2000200020002000200020002000200020002000200020002000200020002000000000000000000000000000000000000000000000000000000000000000000
  | 18 => 0xffff00000000000000000000000000000000
  | 19 => 0x4000400040004000400040004000400040004000400040004000400040004000000000000000000000000000000000000000000000000000000000000000000
  | 20 => 0x8000800080008000800080008000800080008000800080008000800080008000000000000000000000000000000000000000000000000000000000000000000
  | 21 => 0xffff000000000000000000000000000000000000
  | 22 => 0x10001000100010001000100010001000100010001000100010001000100010000000000000000000000000000000000000000000000000000000000000000000
  | 23 => 0xffffffffffffffffffffffff0000000000000000000000000000000000000000
  | 24 => 0xe000e000e000e000e000e000e000e000e000e000e000e000e000e000e000e0000000000000000000000000000000000000000000000000000000000000000000
  | _ => 0

def gSplitProofTerms : Nat → List CellTerm
  | 0 => [(0, gSplitProofMask 10), (80, gSplitProofMask 11), (96, gSplitProofMask 12), (256, gSplitProofMask 13), (263, gSplitProofMask 14), (112, gSplitProofMask 15), (264, gSplitProofMask 16), (265, gSplitProofMask 17), (128, gSplitProofMask 18), (266, gSplitProofMask 19), (267, gSplitProofMask 20), (144, gSplitProofMask 21), (268, gSplitProofMask 22), (160, gSplitProofMask 23), (269, gSplitProofMask 24)]
  | 1 => [(0, gSplitProofMask 11), (80, gSplitProofMask 10), (96, gSplitProofMask 12), (256, gSplitProofMask 13), (263, gSplitProofMask 14), (112, gSplitProofMask 21), (264, gSplitProofMask 20), (265, gSplitProofMask 22), (128, gSplitProofMask 23), (266, gSplitProofMask 24), (267, gSplitProofMask 16), (144, gSplitProofMask 15), (268, gSplitProofMask 17), (160, gSplitProofMask 18), (269, gSplitProofMask 19)]
  | 2 => [(0, gSplitProofMask 10), (80, gSplitProofMask 11), (96, gSplitProofMask 12), (256, gSplitProofMask 13), (263, gSplitProofMask 14), (112, gSplitProofMask 15), (264, gSplitProofMask 16), (265, gSplitProofMask 17), (128, gSplitProofMask 18), (266, gSplitProofMask 19), (267, gSplitProofMask 20), (144, gSplitProofMask 21), (268, gSplitProofMask 22), (160, gSplitProofMask 23), (269, gSplitProofMask 24)]
  | 3 => [(0, gSplitProofMask 11), (80, gSplitProofMask 10), (96, gSplitProofMask 12), (256, gSplitProofMask 13), (263, gSplitProofMask 14), (112, gSplitProofMask 21), (264, gSplitProofMask 20), (265, gSplitProofMask 22), (128, gSplitProofMask 23), (266, gSplitProofMask 24), (267, gSplitProofMask 16), (144, gSplitProofMask 15), (268, gSplitProofMask 17), (160, gSplitProofMask 18), (269, gSplitProofMask 19)]
  | _ => []

def gSplitProofCount : Nat → Nat
  | 6 => 4
  | 7 => 41
  | 8 => 26
  | 9 => 1
  | _ => 0

def gSplitProofBase : Nat → Nat
  | 6 => 0
  | 7 => 4
  | 8 => 45
  | 9 => 71
  | _ => 0

def gSplitProofState (i : Nat) : Nat :=
  let limb : Nat := match i / 87 with
    | 0 => 0xc1e48c204001858f24408003091e488100060f309102000c1e49020400183c91c4080030a9e30810006133c6102000c1e58c20400183ca184080030a123081000613246102000c2248c204001f3c9184080036792308101f60f246102030a1e48c20406133c9184080c22792308101840f24610203079648c204060f289184080c1e49030810183c91c610203079230a204060f24610308001e48c20610000183cc2c2000d3079238408583c91c4080038c1e388100060f287102044c1e50c204001f3ca1840810b6792308101f60f30910203ec1e48e204001f70f184080044c1e30810227d83c610203ec1e58c20407d83ca184080fb0a12308101f60e246102000c1c48c204060f24610204003099e60810006d23c910203ef1e48c20407983c91c4080f30794308102360f24610203ee1e48c20407183c91c4080e30794308102260f246102000e3478c20407da3c9184080d30792388101c60f1c610203ed9e48c20406d83c91c4081030792308101c60f185102030792388184060f286103080f9e48c20616583c91840c2000fbae1e304001c3c6102040fb2792308181c64f1840c2
    | _ => 0
  (limb >>> ((i % 87) * 47)) % 140737488355328

def gSplitProofJump (i : Nat) : Nat :=
  let limb : Nat := match i / 178 with
    | 0 => 0x79a704f19202fcda00f24c7aee383f80601f1180ee81078dac84f42000656800ec7c07c460ed890182c4439418442a3a8e93c91ca0c20c6f1431a770e1bbd052dbc17f7502db81081a2501f11813d0806e88d8c162208100812e54826a270576030a761c36483426ddb8b19000c0290137db81af7284f420096aae05574005c5d047a6f087ef43559e405eb600b851016daa02e8b005afe80b50e07fe9a02e7ec07c4603ba0400e4cc02f5b068a310cdf1901757602d7f426fb70491b11938d02151d405e098c5b6b182c442f605c05c5d04d44e1722921859405ae0000bd6c1632002b57ec54d810a50b2032ed20dec80198cc02fc0805622628604814bfa89d9ac053b3626749418de2895b03122eb80a5b78079d68296a711ad6a2341944484a80babb0535c22151d440d1287d3ff0810081e53fc21503075fb60e3daa08ee1c11a95827c8004625a1b67a805c2880310a0d3c0a174da405c2881f8550c3b72136edc32c59061db90ba6d206d5202ce3301321602e4da04c85805e09859c66053b58156cec288f004df6e092362114e1c1ec9b803c93083dac0f64dc1cc0d00b6d501e3f400cb941af72831bc501745803c7e80197282dfe0053b5802d7f405afe80726600763e097a2410dc200d916005a000557400eaea011366040b16065da40aae801136601b22c002bf8102c5802d00012a2801473c0081b001036
    | 1 => 0xe2aaa1c1fc437a99e08af39002bc3002c10db28eb836b1306d3380128301122e8304da16b41e0425780f4e28bb68707c0c00a9a6c4ed2280e11f1531940b46372945009145b073ba62f503c4c4ed020c5e14d49428a67c1bc26d7d64713dd88bc440f66be1dc3c43fbcc87fae554119e08fb4c11c3baa228604f1f209ca743fe1407f9b83622b25a75794154ea0057844498609ecc03f8e5a421be046a3e98bd40c8cc79adcb4352208695ad045cee08bd8f3429ea674a503b91e169850332b1e602244d05cd18d07532b89c70a254f131399106631bb161ee768b68e21893800f7afc616da03bd8816d51f303cc64038645176d17d9192f3a88303298bab72971ecd24562850a298b152d080d2e1407085b6bf0b4a510c2a290efb14389eecb2cb7961f1f00097e574840acf85955ce12a380a082c94a6e4e84029a0c1094524adc94cfe13d46c2532ee51714ca083b02795a11747a1fc1d43df13929f4227b82221f81c41c881298f925263e4f473494f9213969e252ca24d570898e6c92d2892538c64956b490c4b91da72233edc4559583ff0207b4e804770e1de5e48893e90db440cfdf4086e1034f370735b30dfe704270b434f0284158e02e4da3d771c1fc0302de8d0bf2e0414ae01cd381018541ba2363f4a4c34fd78ed890077410206894079a704f19205bd1a12d9dc12f448031730d647a19e0cc7cf9900310a
    | 2 => 0x3d8bc99d2042da388ae4974d88aca41c6247ab7c5b547d1893b2b5bd26c1ceeac7fbd00c5b16dafc55abb6aa7ed5528b484029a2639b2967f0cf8f50aa117853ad06a676091028da9542a8c1eb4e8304c13d980826f639a26aa4760546d9999573e2f3a88408aee5160b823b130eec385b6bf144f6ca85c30681062f0a6a6201381fd3e835220858a96a407caa8110d2cb2de524adca2e29a7dce64f2eac9d7185389b026d4fa3eae267d48b0faf7da691f52437c699582530a5b96920e641c1e977e1d12c27259fc34aaae6947d3445d1e88bd4d04e8d822fb70459f389fae6117d321fef183daa59459b2116d029374d045cbd88b3001173b8514da445ec7a496eb11787a22e65045b86897fd412f9f222db4c41c88077b8c0ee67e1df6bc1195d0779b948b6a609efe445cee077d6c0ffe501ee7683bc428775540ee4789071891eadf077b104630ce8e470d1aaf0077ea70eec381def3118ad3077d8a45be048a701112c27191f93443406877c390cb06a15d004236ce26fbc44bfea17d919322c18834ef8c8a6ca091a804673c1dfa9d02f482018b6126ec823d2ecc8cc79910668804e07f4fa072c101f9d543eae267c7960eec641eddd33d29a4794e6813edb08be995009a2774a0cf0c9b1d539e3ba0da7658a811931877d6c3abaaa5b5dece8b149893808419e65f6464e689a9756e539217eb0071410592b20e0f
    | 3 => 0x1629d50232a60efb5ec9766162bdf1c1fc458a27888680d62aec2a117858a2041fc1d43fefa87b35f0ff5481fe87c5588f07fd1c0fe5701ffb343fbccad9a020ff5cab5799c3ffd987f9360ff850c87abc3fcdc31d3140ff3421fcf1c3fea299160c0fe396a476043fe85929f423ea458c6501ca2cb8b158ec3d3fd61fde643df3e945d4054119e5166c926e9a311e80047af81de215868681a14f528b0dc674a52805f8400a9a613824645364c683a995c4e60b7b04a7c90b49072c995358a6aac0633960fe6afd16704f16222e6503fe1407b2ee3429eabe6b60b4eaf2318674723865a61411893b2b5bd214f7e823d2ed42e181694a25eb77418212896944a555733e3970a858f54ee19af1332481596bb6768e00a54a04cc13782c25f3e6605a9ae95920fe3966341d572cde92086b9c038e08c30c3bde62e1bb555abb65a5289f06f09b5f591cb040695ad0c6ec5c80f9550221a587c7c94cfe145c534fb9cc7c7a6d649d31f1aa559312a7c79603fd5207b85659327408e0d83b99faddbfc5932a671555164b66191f9359263e7c72e164b4902795a04f8d422f11013efc82730414740609ecb013edb027ae304e8d0b6680813bda2d5e6704f13009c87413c7cad179404e53ab36fe413dad0278b104ec5426fbc413d9809bc1604ebe04a4c7d32b04ac9ce058af7c8c7325609e42bd01a04f1f222dbacb6bbd87f3c7
    | 4 => 0x20bd1000c205012550047d145cbd50007e774ff190557a3165e645f740895040135c8e2e52653ac22893451142994508c241836983e74f004004202d3014d8514ff481002b006b83848d430bb49702c2a422540c57e4a89539188ab100aee604894703d4c602f02e2f3c4812c4203ad1614082c05672c02d0688b80d05d38e08c331b4ce283e691018e145a970c0432a82330ee9f204012e30454ca96bf89ea36145c534f2eac7c7a6d62f0b2a151558b898b15abc13efc88bedc
    | _ => 0
  (limb >>> ((i % 178) * 23)) % 8388608

def gSplitProofStart (i : Nat) : Nat :=
  let limb : Nat := match i / 409 with
    | 0 => 0x309b4abda8e899c6508ee21815e3739b666d8159d435013a4cd2848519445073f8f5374d22f4b9298a22849f27099250881dc741bc6b19460120431043f0f43a0dc330c02e0b02b0a4250841d06c18058130400c01c040100300400
    | _ => 0
  (limb >>> ((i % 409) * 10)) % 1024

def gSplitProofBank : OrbitBank where
  words := 35
  perms := 4
  word := gSplitProofWordCode
  terms := gSplitProofTerms
  back := gSplitProofBack
  image p w := gSplitProofImage (p * 35 + w)
  count := gSplitProofCount
  ids k i := decodeWireIds 6 10 (gSplitProofState (gSplitProofBase k + i))
  links k i :=
    let pos := gSplitProofBase k + i
    let low := gSplitProofStart pos
    (List.range (gSplitProofStart (pos+1) - low)).map (fun j => gSplitProofJump (low+j))

def gSplitProofRoots : List Nat := [3155]

def gSplitProofStock : List Nat := [decodeGridWord 117440896, decodeGridWord 134217887, decodeGridWord 16777760, decodeGridWord 301989952, decodeGridWord 8387840, decodeGridWord 4160814592]

def gSplitProofMinor (i : Nat) : Nat :=
  let limb : Nat := match i / 204 with
    | 0 => 0x7085808b79709684096810c6a00c6a78b7948b790096870b0a40b0a108580085800b0ac7b06c7b052795687805e8c568bc0988c5987c5627b06a9c6957b06278568790607b0607856d0858c0b06c0b05808051096810b0a29c67a9b07889578895938c6929b6789b6739c69
    | _ => 0
  (limb >>> ((i % 204) * 20)) % 1048576

def gSplitProofCut (i : Nat) : Nat :=
  let limb : Nat := match i / 455 with
    | 0 => 0x2c8fe2c1215850430e87958542181d5721020e602433f8b0482c120a0500f7a40d38eb592ad422814358382c2190dda851e0f0f879899ec7e0c144a0f64018104872d2f0c154a13528450343cbb81e28553ac3cfc4488c7e281403d946a50b7d58ab833f970b85c1148b1f0742a3a156835dae0f592c16ad707bd175035a81d78bc6ac8542a17706142a40783c1e1e1c83c180c2a864140201389921629b31920b648c872090b3799c0b05804170e0080402160085802d12782008080202038040400c060302070061601bc41e0e0b3a824c9090202408040119ae2663459cde0480d88c3
    | _ => 0
  (limb >>> ((i % 455) * 9)) % 512

def gSplitProofPos (i : Nat) : Nat :=
  let limb : Nat := match i / 64 with
    | 0 => 0x6666666666666705777777777777096599999999999999069999999999999956777777777777775677777777777777067777777777777709777777777777775899999999999999057777777777770956777777777777095677777777777777069999999999999956666666666666669577777777777777069999999999997065aaaaaaaaaaaaaa78555555555555557000000000000000959999999999999965555555555555557077777777777777600000000000000095666666666666079566666666666666675555555555555558666666666666667066666666666666686666666666666695555555555555555777777777777777600000000000000095555555555555555077777777777775099999999999999057aaaaaaaaaaaaa7805555555555555570999999999999990599999999999998a777777777777777607777777777777a8977777777777709560000000000000095555555555555556099999999999999659999999999995706777777777777776077777777777777567777777777777750555555555555555099999999999999650000000000000005000000000000000555555555555555709999999999996705666666666666790599999999999957606666666666665970999999999999570699999999999957060000000000000095666666666666678066666666666607597777777777770956
    | 1 => 0x9999999999999706555555555555558aaaaaaaaaaaaaa78000000000000000a6666666666666668000000000000000a87777777777777a680000000000000085666666666666a70888888888888875a0000000000000058a888888888888850a555555555555586a00000000000005a855555555555555866666666666666685555555555555558077777777777779509999999999999705aaaaaaaaaaaa7068555555555555550a7777777777777a86777777777770a98566666666666666976666666666668a9555555555555558600000000000000a6999999999999999700000000000000a9500000000000008a588888888888889566666666666666850555555555555557088888888888895a60000000000000a58888888888888956aaaaaaaaaaaaaa7069999999999999705666666666666660a555555555555550aaaaaaaaaaaaa67089999999999958a70666666666666a708666666666666895a6666666666669570888888888888880a555555555555a708aaaaaaaaaaaa8507666666666666668a666666666666668a555555555555558aaaaaaaaaaaaaaaa688888888888888a5555555555555558a777777777777776966666666666666780000000000000085555555555555558700000000000000a977777777777777a99999999999999987666666666666975099999999999999067777777777777750
    | 2 => 0x969999999999999705aaaaaaaaaaaaa058777777777770a89500000000000000957777777777777705aaaaaaaaaaaa98566666666666666675555555555555557688888888888888650000000000000865888888888888880655555555555558065555555555555586666666666666668566666666666666a8aaaaaaaaaaaa7086aaaaaaaaaaaa7068888888888888876599999999999970656666666666666a95aaaaaaaaaaaaa068000000000000895a00000000000000a566666666666666a07777777777770a86777777777777776088888888888888655555555555555586555555555555557699999999999976059999999999999760777777777777776877777777777777588888888888888850aaaaaaaaaaaaaa08aaaaaaaaaaaa7806aaaaaaaaaaaaa78088888888888889a555555555555555787777777777777798aaaaaaaaaaaa780688888888888889a5aaaaaaaaaaaaaa08888888888888889a555555555555587000000000000000a6aaaaaaaaaaaa7806aaaaaaaaaaaaaa76888888888888889a77777777777795a8666666666666895a55555555555555a0aaaaaaaaaaaa7590999999999999997a77777777777777907777777777777790666666666666709599999999999999709999999999999976999999999999708a777777777777956099999999999999979999999999995706
    | 3 => 0x55555555555558706666666666666675888888888888880566666666666668056666666666666905555555555555558066666666666666907777777777777769777777777777777955555555555550a87777777777777950
    | _ => 0
  (limb >>> ((i % 64) * 64)) % 18446744073709551616

def gSplitProofNeg (i : Nat) : Nat :=
  let limb : Nat := match i / 64 with
    | 0 => 0x99999999999999b7bbbbbbbbbbbbc98799999999999999b7cccccccccccccc97cccccccccccccc8799999999999999b088888888888888b7bbbbbbbbbbbbbb8a88888888888888b7bbbbbbbbbbb8c9a7bbbbbbbbbbbbc89799999999999999b7cccccccccccccc87cccccccccccccc8799999999999999c7bbbbbbbbbbbbcd87bbbbbbbbbbbbbba088888888888888b7bbbbbbbbbbbbbb8788888888888888c088888888888888b0bbbbbbbbbbbbbb90bbbbbbbbbbbbbb80cccccccccc9bd80abbbbbbbbbbbbbb909999999999999980bbbbbbbbbbbbbb90888888888888889088888888888888c09999999999999980bbbbbbbbbbbbbb9088888888888888b0bbbbbbbbbbbbbb80888888888888887bbbbbbbbbbbbbbb78bbbbbbbbbbbbbba0bbbbbbbbbbbbbb8788888888888888b7888888888888880bbbbbbbbbbbbbbb97bbbbbbbbbbbbbb08bbbbbbbbbbbbbb87bbbbbbbbbbbbbb8788888888888888c788888888888888c7888888888889abd799999999999999b7bbbbbbbbbbbbbb9788888888888888b7bbbbbbbbbbbbbb87cccccccccccccc8788888888888888b088888888888888b7bbbbbbbbbbbbbb80999999999999bc87999999999999c8b78888888888889cb79999999999c8ab0d8888888888889bc788888888888b9cd7bbbbbbbbbbbbbb87bbbbbbbbbbbbbba0cccccccccc9b80dabbbbbbbbbbbb8c97
    | 1 => 0x88888888888888b7888888888888880dbbbbbbbbbbbbbba0bbbbbbbbbbbbbb079999999999999907bbbbbbbbbbbbbb0abbbbbbbbbbbc90a7bbbbbbbbbbbb8ad099999999999bda07888888888888ab07bbbbbbbbbbb8a0d788888888888abd07888888888889c0d7bbbbbbbbbbb80da788888888888880a799999999999990a788888888888880a788888888888888b7bbbbbbbbbbbbbb87bbbbbbbbbbcd9a0788888888888888b7bbbbbbbbbbbbbc09bbbbbbbbbbbbd087ccccccccccccc9b89999999999c8ad0788888888888809a7bbbbbbbbbbbb0cd788888888888888b7888888888888b0d7bbbbbbbbbbbb8ad0000000000000c8a799999999999908a788888888888888b7888888888889cd07bbbbbbbbbbb8da0788888888888acd070000000000009bd7bbbbbbbbbbbbbbd8999999999999b0d7888888888888b0d7bbbbbbbbbbb9ca078888888888880ab799999999999bca07ccccccccccc8ab079999999999c8bad7aaaaaaaaaaaaaab088888888888bda07000000000008b7da999999999999990d999999999999990c888888888888880b99999999999990c7888888888888880d888888888888880d99999999999999cd99999999999999a099999999999990a7999999999999990acccccccccccccc0d9999999999999bdaccccccccccccc8adcccccccccccc9b8788888888888888c7bbbbbbbbbbbbbb87
    | 2 => 0xbbbbbbbbbbbbbbc7bbbbbbbbbbbbbbc8bbbbbbbbbbbd8a07bbbbbbbbbbbb0d8788888888888888b788888888888888b7ccccccccccccd80799999999999999878888888888888897888888888888880788888888888888079999999999999907999999999999990788888888888888079999999999999907cccccccccccccc0abbbbbbbbbbbc9a07bbbbbbbbbbbd9a070000000000000987bbbbbbbbbbcd98a7888888888888c0d7bbbbbbbbbbbd9a07bbbbbbbbbbb8ad07bbbbbbbbbbbbbb07cccccccccccccc07bbbbbbbbbbbcd097bbbbbbbbbbbbbb97000000000000008788888888888888978888888888888897cccccccccccbd897bbbbbbbbbbbbbb87aaaaaaaaaaaaa970aaaaaaaaaaaaa8708888888888888870bbbbbbbbbbbbbbb0bbbbbbbbbbbc9a70bbbbbbbbbbbbbba088888888888888d088888888888888a0bbbbbbbbbbbbbb8abbbbbbbbbbbcd97088888888888888d0bbbbbbbbbbbbbba0888888888888acd08888888888888897bbbbbbbbbbbbbbc7bbbbbbbbbbcd9a07bbbbbbbbbbbbbb90888888888888abd0bbbbbbbbbbb8d0a7ccccccccccc8ad07888888888888bda0000000000008a7bd88888888888888bd88888888888888b7888888888888888bcccccccccc9b8da788888888888888b088888888888888bc88888888888ba0d788888888889acbd799999999999998ba88888888889abcd7
    | 3 => 0xbbbbbbbbbbbb80a7999999999999998788888888888888078888888888888807ccccccccccccccb78888888888888807ccccccccccccccb788888888888888cbcccccccccccccb8d88888888888bd0a788888888888888b7
    | _ => 0
  (limb >>> ((i % 64) * 64)) % 18446744073709551616

def gSplitProofLocal : LocalBank where
  minor := ⟨16, multiFourFact, gSplitProofMinor⟩
  fiberCount := 303
  stock := multiStock
  cap := multiFactCap
  cutId := gSplitProofCut
  posIdx := gSplitProofPos
  negIdx := gSplitProofNeg

end PEqualNP.Outside.V_meta_123686__k12

namespace PEqualNP.Outside.V_meta_123686__k12

def gLastProofWordCode (i : Nat) : Nat :=
  let limb : Nat := match i / 16 with
    | 0 => 0xe5ffe5ffe5ffe5ffe5ffe5ffe5ffe5ffe5ffe5ffe5ffe5ffe5ffe5ffe5ffe5ffffffffffffffffffffffffffffffffff00000000ffff00000000000000000000ecffecffecffecffecffecffecffecffecffecffecffecffecffecffecffecffffffffffffffffffffffffff0000ffffffff00000000ffffffffffffffffffffe7ffe7ffe7ffe7ffe7ffe7ffe7ffe7ffe7ffe7ffe7ffe7ffe7ffe7ffe7ffe7ffffffffffffffffffffffffff0000ffffffff0000000000000000000000000000e4ffe4ffe4ffe4ffe4ffe4ffe4ffe4ffe4ffe4ffe4ffe4ffe4ffe4ffe4ffe4ffffffffffffffffffffffffff0000ffff000000000000000000000000000000001b001b001b001b001b001b001b001b001b001b001b001b001b001b001b001b00000000000000000000000000ffff0000ffffffffffffffffffffffffffffffff1300130013001300130013001300130013001300130013001300130013001300000000000000000000000000ffff00000000ffffffff000000000000000000001a001a001a001a001a001a001a001a001a001a001a001a001a001a001a001a0000000000000000000000000000000000ffffffff0000ffffffffffffffffffff13001300130013001300130013001300130013001300130013001300130013000000000000000000000000000000ffffffffffff0000000000000000000000001200120012001200120012001200120012001200120012001200120012001200000000000000000000000000000000000000ffff0000000000000000000000000900090009000900090009000900090009000900090009000900090009000900000000000000000000000000ffff0000ffff0000ffffffffffffffffffffffff0300030003000300030003000300030003000300030003000300030003000300000000000000000000000000ffffffffffff0000ffff000000000000000000000100010001000100010001000100010001000100010001000100010001000100000000000000000000000000ffff000000000000ffff000000000000000000000b000b000b000b000b000b000b000b000b000b000b000b000b000b000b000b000000000000000000000000000000ffffffff00000000ffffffffffffffffffff080008000800080008000800080008000800080008000800080008000800080000000000000000000000000000000000ffff00000000ffffffffffffffffffff03000300030003000300030003000300030003000300030003000300030003000000000000000000000000000000ffffffff0000000000000000000000000000e6ffe6ffe6ffe6ffe6ffe6ffe6ffe6ffe6ffe6ffe6ffe6ffe6ffe6ffe6ffe6ff0000000000000000000000000000ffffffffffff0000ffffffffffffffffffff
    | 1 => 0x1b001b001b001b001b001b001b001b001b001b001b001b001b001b001b001b00ffffffffffffffffffffffffffffffffffff0000000000000000000000000000fcfffcfffcfffcfffcfffcfffcfffcfffcfffcfffcfffcfffcfffcfffcfffcffffffffffffffffffffffffffffffffff000000000000000000000000000000001a001a001a001a001a001a001a001a001a001a001a001a001a001a001a001a00ffffffffffffffffffffffffffff00000000ffff0000000000000000000000001900190019001900190019001900190019001900190019001900190019001900ffffffffffffffffffffffffffff000000000000ffff000000000000000000001800180018001800180018001800180018001800180018001800180018001800ffffffffffffffffffffffffffff0000ffff00000000ffffffffffffffffffff1800180018001800180018001800180018001800180018001800180018001800ffffffffffffffffffffffffffff000000000000000000000000000000000000f7fff7fff7fff7fff7fff7fff7fff7fff7fff7fff7fff7fff7fff7fff7fff7ffffffffffffffffffffffffffffffffff0000ffffffff00000000000000000000f4fff4fff4fff4fff4fff4fff4fff4fff4fff4fff4fff4fff4fff4fff4fff4ffffffffffffffffffffffffffffff00000000ffffffff00000000000000000000fefffefffefffefffefffefffefffefffefffefffefffefffefffefffefffeffffffffffffffffffffffffff0000ffffffffffff0000fffffffffffffffffffff6fff6fff6fff6fff6fff6fff6fff6fff6fff6fff6fff6fff6fff6fff6fff6ffffffffffffffffffffffffff0000ffff0000ffff000000000000000000000000edffedffedffedffedffedffedffedffedffedffedffedffedffedffedffedffffffffffffffffffffffffffffffffffffff0000ffffffffffffffffffffffff
    | _ => 0
  (limb >>> ((i % 16) * 512)) % 13407807929942597099574024998205846127479365820592393377723561443721764030073546976801874298166903427690031858186486050853753882811946569946433649006084096

def gLastProofImage (i : Nat) : Nat :=
  let limb : Nat := match i / 819 with
    | 0 => 0xd350328640a460e7e58b4ab07358572567ace2f6ad2728c1ee6b16a4a0e6290620834d40ca190291839f962d2ac1cd615c959eb38bdab49ca307b9ac5a928398a418820
    | _ => 0
  (limb >>> ((i % 819) * 5)) % 32

def gLastProofBack : Nat → Nat
  | 0 => 0
  | 1 => 1
  | 2 => 0
  | 3 => 1
  | _ => 0

def gLastProofMask : Nat → Nat
  | 10 => 0xffffffffffffffffffff
  | 11 => 0xffff00000000000000000000
  | 12 => 0xffff000000000000000000000000
  | 13 => 0xe4ffe4ffe4ffe4ffe4ffe4ffe4ffe4ffe4ffe4ffe4ffe4ffe4ffe4ffe4ffe4ff0000000000000000000000000000000000000000000000000000000000000000
  | 15 => 0xffff0000000000000000000000000000
  | 16 => 0x1000100010001000100010001000100010001000100010001000100010001000000000000000000000000000000000000000000000000000000000000000000
  | 17 => 0x2000200020002000200020002000200020002000200020002000200020002000000000000000000000000000000000000000000000000000000000000000000
  | 18 => 0xffff00000000000000000000000000000000
  | 20 => 0x8000800080008000800080008000800080008000800080008000800080008000000000000000000000000000000000000000000000000000000000000000000
  | 21 => 0xffff000000000000000000000000000000000000
  | 22 => 0x10001000100010001000100010001000100010001000100010001000100010000000000000000000000000000000000000000000000000000000000000000000
  | 23 => 0xffffffffffffffffffffffff0000000000000000000000000000000000000000
  | _ => 0

def gLastProofTerms : Nat → List CellTerm
  | 0 => [(0, gLastProofMask 10), (80, gLastProofMask 11), (96, gLastProofMask 12), (256, gLastProofMask 13), (112, gLastProofMask 15), (264, gLastProofMask 16), (265, gLastProofMask 17), (128, gLastProofMask 18), (267, gLastProofMask 20), (144, gLastProofMask 21), (268, gLastProofMask 22), (160, gLastProofMask 23)]
  | 1 => [(0, gLastProofMask 11), (80, gLastProofMask 10), (96, gLastProofMask 12), (256, gLastProofMask 13), (112, gLastProofMask 21), (264, gLastProofMask 20), (265, gLastProofMask 22), (128, gLastProofMask 23), (267, gLastProofMask 16), (144, gLastProofMask 15), (268, gLastProofMask 17), (160, gLastProofMask 18)]
  | 2 => [(0, gLastProofMask 10), (80, gLastProofMask 11), (96, gLastProofMask 12), (256, gLastProofMask 13), (112, gLastProofMask 15), (264, gLastProofMask 16), (265, gLastProofMask 17), (128, gLastProofMask 18), (267, gLastProofMask 20), (144, gLastProofMask 21), (268, gLastProofMask 22), (160, gLastProofMask 23)]
  | 3 => [(0, gLastProofMask 11), (80, gLastProofMask 10), (96, gLastProofMask 12), (256, gLastProofMask 13), (112, gLastProofMask 21), (264, gLastProofMask 20), (265, gLastProofMask 22), (128, gLastProofMask 23), (267, gLastProofMask 16), (144, gLastProofMask 15), (268, gLastProofMask 17), (160, gLastProofMask 18)]
  | _ => []

def gLastProofCount : Nat → Nat
  | 5 => 2
  | 6 => 6
  | 7 => 28
  | 8 => 4
  | _ => 0

def gLastProofBase : Nat → Nat
  | 5 => 0
  | 6 => 2
  | 7 => 8
  | 8 => 36
  | _ => 0

def gLastProofState (i : Nat) : Nat :=
  let limb : Nat := match i / 117 with
    | 0 => 0x2c828c40059a518800b3503102cd414620001840c40dd9051881bb34a3102cf69462059cd28c40b358518800b49a3100166a46206ecd40c40d59a81881693503102cf6a062059cd40c40b3528188166a083103166a06205a6d40c40b3568188166a0e3102cd4186205a2d28c40b3545188166a4a3102ce4146206da828c40c350518b766a0a3102cc4146200000c208006f2d28800c3504103166a0820030d52040de5a518800003112000002081
    | _ => 0
  (limb >>> ((i % 117) * 35)) % 34359738368

def gLastProofJump (i : Nat) : Nat :=
  let limb : Nat := match i / 186 with
    | 0 => 0x4c1acf98eb15e75cf5d5908cde0f1cd415d240ed5c53a577457da604d08823e700ccbe8e5c563859f0dd36715c3f857d4d15dec423ee236405cd583e2825cc57818345f20cdc322d75442be4a326fe477a111ceddc3f47d315e60ad3fa305a603f8ed13e1cc4f6122f531cb925d2d75444f3952c7ba03f95d06fb10ad3fa2a458c6f3b0296d443370011f67c53eab14e9a813a4414eefc6b4b013d3385395d14fec8a12b514e5589d2b214dfa05b41c17dc8853f022648f071dd52565806df5023610491ac513f1085f72206d91847ce71b508082b79235eb4898e21c40c869293217c9c4ffa716e018677ae20ade44fc4218c17c1b58c06fcc081b4114fec8539561f6fcc7958e17dc881b1f516d250756e11c40c85b5601b5080474561a4a4c6584c15e9ec4fc4214c4ac617cf095f2c27f18102b6062c0d13eefc5dc3604eb5059d71089c304714211754c4bf7a0defa855e04074c583dc1d1475704d1c61259fc4753d11754c2bb5010434843fb40fe574024c60c48bc3dc1d09e73027f180ef204270750d7778390eb0defa835dde0c48bc336780b4b0c279cc0a6b142f8740aed400058c095f2c2141609c1d4024c6074c5819c35056d7011fc607c1c4008f100e77420d5f08d6c80203d03578c03dac025b7c1ff53015628037b706dc200137005f21c03787005f441302702f3740397303d0a40bcdd01feec03973
    | 1 => 0x336bb6e509033e3b6d46f41357a6c70b4337dc6b44e0478f46a68a4336430cc828135516970119d2bad825b43357b11c141a1703674f4833ef30ccb503375e6642e97dae004c0c99598e4f5b9740c2c6475858d99511c6c433c1511f340135621ecd198947b61728b62dd70cf1f053a40605ea6c03455f4d08538ff5c7ec853b615e52f46fc795d76bae203514c990538d65c58fc539004c7ecf02e615b545169e5e14c9e165bd414d96700257586eccf525414cedd5dd135669ab20fb155439951d1ab811a86ff6a1bc1554d70814e39c6f6cb526000530015165744fd71506b68a16764f59cc4f4f14c61cc4fe92485fb88dfaa4e437e403664d4d8c4f59513f3e44f8c04c710a204d6a821612d4d313d6a44f98a8016209dee44a56144fe14495dc121196980b891d41746412de079b284a6dc0867a02fa44f2cb6827f115b3113ccc911427003f00e01c05830c16213b4368b082cb00cfb7ca29c814d63c531a504f88180c07100af50997013f0c44f1920ceb7140706308f55028524170cc1b83111fb49420bd302b8d22991481ba020c2f18b5906099820039447be52814d86ff9a400e1901c181091f982ca53f77681b5db
    | _ => 0
  (limb >>> ((i % 186) * 22)) % 4194304

def gLastProofStart (i : Nat) : Nat :=
  let limb : Nat := match i / 455 with
    | 0 => 0x15998c25c6ba512812c9244a1cf06831984bc5a2a950a2482310c823c1d0dc602a1389434180602c1007030180600
    | _ => 0
  (limb >>> ((i % 455) * 9)) % 512

def gLastProofBank : OrbitBank where
  words := 27
  perms := 4
  word := gLastProofWordCode
  terms := gLastProofTerms
  back := gLastProofBack
  image p w := gLastProofImage (p * 27 + w)
  count := gLastProofCount
  ids k i := decodeWireIds 5 10 (gLastProofState (gLastProofBase k + i))
  links k i :=
    let pos := gLastProofBase k + i
    let low := gLastProofStart pos
    (List.range (gLastProofStart (pos+1) - low)).map (fun j => gLastProofJump (low+j))

def gLastProofRoots : List Nat := [3540, 141104, 132231, 262486, 396753]

def gLastProofStock : List Nat := [decodeGridWord 50332032, decodeGridWord 134217887, decodeGridWord 16777760, decodeGridWord 301989952, decodeGridWord 3841981696, decodeGridWord 402718208]

def gLastProofMinor (i : Nat) : Nat :=
  let limb : Nat := match i / 204 with
    | 0 => 0xc6a1095810c5a10c6a709681080808b791086848b7900b05109681085839c6900b0a29c67109080088a18b570085890b0a29b679085800c560090610b0a0087a0096810805408057080500805
    | _ => 0
  (limb >>> ((i % 204) * 20)) % 1048576

def gLastProofCut (i : Nat) : Nat :=
  let limb : Nat := match i / 455 with
    | 0 => 0x40c6633b84052412f9048241208a452863491848461398cd627082602010358408c2720904204631840202a3b89c207d3ea6428364c8402010080dc52291b8a452371bc30743a03869eae7868a0c815138f45e180a09c3418949586c22221f8b6880d4add0600d1c45c221016c3a2e388118aa653314c4621b8dc6ec5
    | _ => 0
  (limb >>> ((i % 455) * 9)) % 512

def gLastProofPos (i : Nat) : Nat :=
  let limb : Nat := match i / 64 with
    | 0 => 0x6666666666666a800000000000000085888888888888880655555555555555806666666666666608888888888888885655555555555555868888888888888850666666666666665866666666666666505555555555555567666666666666669866666666666666a777777777777708a6aaaaaaaaaaaaa876aaaaaaaaaaaaa89699999999999997058888888888888806aaaaaaaaaaaa70868888888888887a067777777777770a8699999999999999769999999999999a8666666666666666977777777777777a057777777777777769777777777777779699999999999999850000000000000a95aaaaaaaaaaaaa79588888888888888957777777777777785aaaaaaaaaa9706856666666666666905999999999999870599999999999999766666666666666a959999999999999760666666666666668966666666666666758888888888888805777777777789a650888888888887a90555555555555555768888888888888806555555555555556888888888888887655555555555555576777777777777786566666666666666a70000000000000098aaaaaaaaaaaaa760666666666666660a55555555555555706666666666668a9599999999999998707777777777777a95666666666666a87066666666666666576666666666666609000000000000005666666666666666505555555555555560666666666666a870
    | 1 => 0x8a00000000000000860000000000000085555555555555558055555555555555088888888888888869888888888888869a66666666666666a7aaaaaaaaaaaaa678aaaaaaaaaaaaa5785555555555555a70000000000000089566666666666666a0aaaaaaaaaaaaaa67888888888888a706777777777777780688888888888889a67777777777777a867777777777777a869999999999999856777777777777778688888888888887a67777777777777a06888888888888887699999999999997568888888888888876aaaaaaaaaaaaaa96aaaaaaaaaaaaa986888888888888880688888888888889a00000000000000859888888888888809a888888888888890788888888888888957777777777777a8577777777777777858888888888888805888888888888887566666666666668a97777777777777795aaaaaaaaaaaaa7958888888888888805666666666666668a66666666666666a866666666666668a555555555555558700000000000008a95
    | _ => 0
  (limb >>> ((i % 64) * 64)) % 18446744073709551616

def gLastProofNeg (i : Nat) : Nat :=
  let limb : Nat := match i / 64 with
    | 0 => 0xccccccccccccc9b099999999999999b0bbbbbbbbbbbbbb9099999999999999b0bbbbbbbbbbbbbb9088888888888889c08888888888888b9088888888888889b0ccccccccccccc980ccccccccccccc9b0cccccccccccccb90ccccccccccccc980ccccccccccccc9b0bbbbbbbbbbbbb0c900000000000000b900000000000000c8bbbbbbbbbbbbbbc8bbbbbbbbbbbbbb09bbbbbbbbbbbbbc9099999999999999b0bbbbbbbbbbbbbc0988888888888888bccccccccccccccc80ccccccccccccc9b888888888888888b0bbbbbbbbbbbbbb8c88888888888888bccccccccccccccc80ccccccccccccccb0000000000000008bbbbbbbbbbbbbbb809999999999999908bbbbbbbbbbbbc980ccccccccccccccb8bbbbbbbbbbbbbbb0bbbbbbbbbbbbbbc888888888888888c0ccccccccccccccb89999999999999c80bbbbbbbbbbbbb9c899999999999999089999999999998cb088888888888888b0bbbbbbbbbbbbbbc98888888888888809ccccccccccccc8900000000000000098bbbbbbbbbbbbbbc90000000000000008ccccccccccccc9b0bbbbbbbbbbbbbb80000000000000009b9999999999999cb0bbbbbbbbbbbbbb809999999999999c80888888888888880bbbbbbbbbbbbbbb08ccccccccccccc9b0ccccccccccccc9b89999999999999c8b88888888888889c0ccccccccccccc980ccccccccccccc890ccccccccccccc980
    | 1 => 0x88888888888888b0888888888888889099999999999999809999999999999980bbbbbbbbbbbbbb8099999999999998c088888888888888c0ccccccccccccc9b0bbbbbbbbbbbbbb90bbbbbbbbbbbbbb8088888888888888b0bbbbbbbbbbbbbb80ccccccccccccc9b0cccccccccccccb9000000000000000b9bbbbbbbbbbbbbb9088888888888888c0cccccccccccccc09bbbbbbbbbbbbbb09cccccccccccccc08888888888888880999999999999999b099999999999999b08888888888888809bbbbbbbbbbbbbbc8bbbbbbbbbbbbbb09888888888888880ccccccccccccccc80bbbbbbbbbbbbbb0988888888888888b0bbbbbbbbbbbbbb0888888888888888b000000000000000b8bbbbbbbbbbbbbb80bbbbbbbbbbbbbb089999999999999908bbbbbbbbbbbbbb8099999999999999089999999999999c80ccccccccccccccb800000000000000b8bbbbbbbbbbbbbb0899999999999999c0cccccccccccccc909999999999999c809999999999999980bbbbbbbbbbbbbbb0
    | _ => 0
  (limb >>> ((i % 64) * 64)) % 18446744073709551616

def gLastProofLocal : LocalBank where
  minor := ⟨16, multiFourFact, gLastProofMinor⟩
  fiberCount := 303
  stock := multiStock
  cap := multiFactCap
  cutId := gLastProofCut
  posIdx := gLastProofPos
  negIdx := gLastProofNeg

end PEqualNP.Outside.V_meta_123686__k12

namespace PEqualNP.Outside.V_meta_123686__k12

def LocalBank.shortTest (b : LocalBank) (k n : Nat) (ws : List Nat) : Bool :=
  bif n.testBit 0 then b.minor.test k (n >>> 1) ws else
    let loc := n >>> 1
    let f := b.cutId loc
    decide (f < b.fiberCount) &&
      fastFiberUse ⟨b.posIdx loc, b.negIdx loc⟩ (b.stock f) (b.cap f) k ws

theorem LocalBank.shortTest_eq (b : LocalBank) (k n : Nat) (ws : List Nat) :
    b.shortTest k n ws = b.test k n ws := by
  simp only [shortTest,test,fastFiberUse_eq]

def OrbitBank.proofCover (b : OrbitBank) (m : LocalBank) (k : Nat)
    (links : List Nat) (ws : List Nat) : Bool :=
  (ws.length == k+1 && !gridOK ws) ||
   (let key := stateHash ws
    links.any (fun e =>
      (e % 4096 == key) &&
        (bif e.testBit 12 then m.shortTest k (e >>> 13) ws else
          let p := (e >>> 13) % 16
          let i := e >>> 17
          decide (p < b.perms) && decide (i < b.count k) &&
            sameWords ws (b.expected k i p))))

theorem OrbitBank.proofCover_eq (b : OrbitBank) (m : LocalBank) (k : Nat)
    (links : List Nat) (ws : List Nat) : b.proofCover m k links ws = b.deepCovers m k links ws := by
  simp only [proofCover,deepCovers,LocalBank.shortTest_eq]

def OrbitBank.proofNode (b : OrbitBank) (m : LocalBank) (k i : Nat) : Bool :=
  let ws := b.vertex k i
  (b.ids k i).all (fun w => decide (w < b.words)) && decide ws.Nodup &&
    match k with
    | 0 | 1 => !nopt k ws
    | t+2 => !stepF (t+1) (fun c => !b.proofCover m (t+1) (b.links k i) c) ws

theorem OrbitBank.proofNode_eq (b : OrbitBank) (m : LocalBank) (k i : Nat) :
    b.proofNode m k i = b.deepNode m k i := by
  cases k with
  | zero => rfl
  | succ k =>
    cases k with
    | zero => rfl
    | succ t => simp only [proofNode,deepNode,proofCover_eq]

end PEqualNP.Outside.V_meta_123686__k12

namespace PEqualNP.Outside.V_meta_123686__k12

structure LowerPanel where
  keep : Nat
  pos : Nat
  neg : Nat
  cap : Nat
  stock : List Nat

def panelBlank : LowerPanel := ⟨0xff3fff3fff3fff3fff3fff3fff3fff3fff3fff3fff3fff3fff3fff3fff3fff3fffffffffffffffffffffffffffffffffffff000000000000ffffffffffffffff, 0, 256, 10, [decodeGridWord 13041779,decodeGridWord 3670028,decodeGridWord 117440896,decodeGridWord 134742257,decodeGridWord 29426180,decodeGridWord 301989898,decodeGridWord 1244416,decodeGridWord 4160814592]⟩

def panelSquare : LowerPanel := ⟨0x1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1bffffffffffffffffffffffffffffffffffff000000000000ffffffffffffffff, 0, 256, 9, [decodeGridWord 3840344179,decodeGridWord 1572876,decodeGridWord 50332032,decodeGridWord 134742257,decodeGridWord 3856990724,decodeGridWord 301989898,decodeGridWord 1244416,decodeGridWord 402718208]⟩

def panelSplit : LowerPanel := ⟨0xffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0ffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000, 64, 262, 9, [decodeGridWord 117440896,decodeGridWord 134217887,decodeGridWord 16777760,decodeGridWord 301989952,decodeGridWord 8387840,decodeGridWord 4160814592]⟩

def panelLast : LowerPanel := ⟨0x1b401b401b401b401b401b401b401b401b401b401b401b401b401b401b401b40ffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000, 64, 262, 8, [decodeGridWord 50332032,decodeGridWord 134217887,decodeGridWord 16777760,decodeGridWord 301989952,decodeGridWord 3841981696,decodeGridWord 402718208]⟩

def lowerPanels : List LowerPanel := [panelBlank,panelSquare,panelSplit,panelLast]

def LowerPanel.accepts (p : LowerPanel) (k : Nat) (ws : List Nat) : Bool :=
  decide (p.pos < P ∧ P ≤ p.neg ∧ p.neg < 2 * P) &&
  decide ((pool (project p.keep p.pos p.neg) ws.toFinset) ⊆ p.stock.toFinset) &&
  decide (k - lost (project p.keep p.pos p.neg) ws.toFinset ≤ p.cap)

def PanelBounds : Prop := ∀ p ∈ lowerPanels, ¬build bopP uopP M60 p.cap p.stock.toFinset

theorem LowerPanel.reject {p : LowerPanel} {k : Nat} {ws : List Nat}
    (no : ¬build bopP uopP M60 p.cap p.stock.toFinset) (ok : p.accepts k ws = true) :
    ¬live bopP uopP M60 k ws.toFinset := by
  intro live
  obtain ⟨parts,budget⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨bounds,sub⟩ := Bool.and_eq_true_iff.mp parts
  obtain ⟨hp,hq,hu⟩ := of_decide_eq_true bounds
  obtain ⟨j,hj,run⟩ := restrict_live (project_hom hp hq hu) live
  exact no (build_sub (of_decide_eq_true sub) (build_mono run ((Nat.le_sub_of_add_le hj).trans (of_decide_eq_true budget))))

set_option maxHeartbeats 0 in set_option maxRecDepth 100000 in
theorem panel_coverage : ROOTS.all (fun l => lowerPanels.any (fun p => p.accepts 11 l)) = true := by decide +kernel

theorem root_panel_refuted (bounds : PanelBounds) (ws : List Nat) (mem : ws ∈ ROOTS) :
    ¬live bopP uopP M60 11 ws.toFinset := by
  obtain ⟨p,hp,ok⟩ := List.any_eq_true.mp (List.all_eq_true.mp panel_coverage ws mem)
  exact LowerPanel.reject (bounds p hp) ok

end PEqualNP.Outside.V_meta_123686__k12

namespace PEqualNP.Outside.V_meta_123686__k12

set_option maxHeartbeats 0 in set_option maxRecDepth 100000 in
theorem dictionaryBlock0 : rangeCheck (localCorrect) 0 30 = true := by decide +kernel

set_option maxHeartbeats 0 in set_option maxRecDepth 100000 in
theorem dictionaryBlock30 : rangeCheck (localCorrect) 30 30 = true := by decide +kernel

set_option maxHeartbeats 0 in set_option maxRecDepth 100000 in
theorem dictionaryBlock60 : rangeCheck (localCorrect) 60 30 = true := by decide +kernel

set_option maxHeartbeats 0 in set_option maxRecDepth 100000 in
theorem dictionaryBlock90 : rangeCheck (localCorrect) 90 30 = true := by decide +kernel

set_option maxHeartbeats 0 in set_option maxRecDepth 100000 in
theorem dictionaryBlock120 : rangeCheck (localCorrect) 120 30 = true := by decide +kernel

set_option maxHeartbeats 0 in set_option maxRecDepth 100000 in
theorem dictionaryBlock150 : rangeCheck (localCorrect) 150 30 = true := by decide +kernel

set_option maxHeartbeats 0 in set_option maxRecDepth 100000 in
theorem dictionaryBlock180 : rangeCheck (localCorrect) 180 30 = true := by decide +kernel

set_option maxHeartbeats 0 in set_option maxRecDepth 100000 in
theorem dictionaryBlock210 : rangeCheck (localCorrect) 210 30 = true := by decide +kernel

set_option maxHeartbeats 0 in set_option maxRecDepth 100000 in
theorem dictionaryBlock240 : rangeCheck (localCorrect) 240 30 = true := by decide +kernel

set_option maxHeartbeats 0 in set_option maxRecDepth 100000 in
theorem dictionaryBlock270 : rangeCheck (localCorrect) 270 30 = true := by decide +kernel

set_option maxHeartbeats 0 in set_option maxRecDepth 100000 in
theorem dictionaryBlock300 : rangeCheck (localCorrect) 300 30 = true := by decide +kernel

set_option maxHeartbeats 0 in set_option maxRecDepth 100000 in
theorem dictionaryBlock330 : rangeCheck (localCorrect) 330 30 = true := by decide +kernel

set_option maxHeartbeats 0 in set_option maxRecDepth 100000 in
theorem dictionaryBlock360 : rangeCheck (localCorrect) 360 30 = true := by decide +kernel

set_option maxHeartbeats 0 in set_option maxRecDepth 100000 in
theorem dictionaryBlock390 : rangeCheck (localCorrect) 390 30 = true := by decide +kernel

set_option maxHeartbeats 0 in set_option maxRecDepth 100000 in
theorem dictionaryBlock420 : rangeCheck (localCorrect) 420 30 = true := by decide +kernel

set_option maxHeartbeats 0 in set_option maxRecDepth 100000 in
theorem dictionaryBlock450 : rangeCheck (localCorrect) 450 16 = true := by decide +kernel

set_option maxHeartbeats 0 in set_option maxRecDepth 100000 in
theorem factLinkBlock0 : rangeCheck (localLinked) 0 40 = true := by decide +kernel

set_option maxHeartbeats 0 in set_option maxRecDepth 100000 in
theorem factLinkBlock40 : rangeCheck (localLinked) 40 40 = true := by decide +kernel

set_option maxHeartbeats 0 in set_option maxRecDepth 100000 in
theorem factLinkBlock80 : rangeCheck (localLinked) 80 40 = true := by decide +kernel

set_option maxHeartbeats 0 in set_option maxRecDepth 100000 in
theorem factLinkBlock120 : rangeCheck (localLinked) 120 40 = true := by decide +kernel

set_option maxHeartbeats 0 in set_option maxRecDepth 100000 in
theorem factLinkBlock160 : rangeCheck (localLinked) 160 40 = true := by decide +kernel

set_option maxHeartbeats 0 in set_option maxRecDepth 100000 in
theorem factLinkBlock200 : rangeCheck (localLinked) 200 40 = true := by decide +kernel

set_option maxHeartbeats 0 in set_option maxRecDepth 100000 in
theorem factLinkBlock240 : rangeCheck (localLinked) 240 40 = true := by decide +kernel

set_option maxHeartbeats 0 in set_option maxRecDepth 100000 in
theorem factLinkBlock280 : rangeCheck (localLinked) 280 23 = true := by decide +kernel

set_option maxHeartbeats 0 in set_option maxRecDepth 100000 in
theorem localFactBlock0 : rangeCheck (localChecked) 0 12 = true := by decide +kernel

set_option maxHeartbeats 0 in set_option maxRecDepth 100000 in
theorem localFactBlock12 : rangeCheck (localChecked) 12 12 = true := by decide +kernel

set_option maxHeartbeats 0 in set_option maxRecDepth 100000 in
theorem localFactBlock24 : rangeCheck (localChecked) 24 12 = true := by decide +kernel

set_option maxHeartbeats 0 in set_option maxRecDepth 100000 in
theorem localFactBlock36 : rangeCheck (localChecked) 36 12 = true := by decide +kernel

set_option maxHeartbeats 0 in set_option maxRecDepth 100000 in
theorem localFactBlock48 : rangeCheck (localChecked) 48 12 = true := by decide +kernel

set_option maxHeartbeats 0 in set_option maxRecDepth 100000 in
theorem localFactBlock60 : rangeCheck (localChecked) 60 12 = true := by decide +kernel

set_option maxHeartbeats 0 in set_option maxRecDepth 100000 in
theorem localFactBlock72 : rangeCheck (localChecked) 72 12 = true := by decide +kernel

set_option maxHeartbeats 0 in set_option maxRecDepth 100000 in
theorem localFactBlock84 : rangeCheck (localChecked) 84 12 = true := by decide +kernel

set_option maxHeartbeats 0 in set_option maxRecDepth 100000 in
theorem localFactBlock96 : rangeCheck (localChecked) 96 12 = true := by decide +kernel

set_option maxHeartbeats 0 in set_option maxRecDepth 100000 in
theorem localFactBlock108 : rangeCheck (localChecked) 108 12 = true := by decide +kernel

set_option maxHeartbeats 0 in set_option maxRecDepth 100000 in
theorem localFactBlock120 : rangeCheck (localChecked) 120 12 = true := by decide +kernel

set_option maxHeartbeats 0 in set_option maxRecDepth 100000 in
theorem localFactBlock132 : rangeCheck (localChecked) 132 12 = true := by decide +kernel

set_option maxHeartbeats 0 in set_option maxRecDepth 100000 in
theorem localFactBlock144 : rangeCheck (localChecked) 144 12 = true := by decide +kernel

set_option maxHeartbeats 0 in set_option maxRecDepth 100000 in
theorem localFactBlock156 : rangeCheck (localChecked) 156 12 = true := by decide +kernel

set_option maxHeartbeats 0 in set_option maxRecDepth 100000 in
theorem localFactBlock168 : rangeCheck (localChecked) 168 12 = true := by decide +kernel

set_option maxHeartbeats 0 in set_option maxRecDepth 100000 in
theorem localFactBlock180 : rangeCheck (localChecked) 180 12 = true := by decide +kernel

set_option maxHeartbeats 0 in set_option maxRecDepth 100000 in
theorem localFactBlock192 : rangeCheck (localChecked) 192 12 = true := by decide +kernel

set_option maxHeartbeats 0 in set_option maxRecDepth 100000 in
theorem localFactBlock204 : rangeCheck (localChecked) 204 12 = true := by decide +kernel

set_option maxHeartbeats 0 in set_option maxRecDepth 100000 in
theorem localFactBlock216 : rangeCheck (localChecked) 216 12 = true := by decide +kernel

set_option maxHeartbeats 0 in set_option maxRecDepth 100000 in
theorem localFactBlock228 : rangeCheck (localChecked) 228 12 = true := by decide +kernel

set_option maxHeartbeats 0 in set_option maxRecDepth 100000 in
theorem localFactBlock240 : rangeCheck (localChecked) 240 12 = true := by decide +kernel

set_option maxHeartbeats 0 in set_option maxRecDepth 100000 in
theorem localFactBlock252 : rangeCheck (localChecked) 252 12 = true := by decide +kernel

set_option maxHeartbeats 0 in set_option maxRecDepth 100000 in
theorem localFactBlock264 : rangeCheck (localChecked) 264 12 = true := by decide +kernel

set_option maxHeartbeats 0 in set_option maxRecDepth 100000 in
theorem localFactBlock276 : rangeCheck (localChecked) 276 12 = true := by decide +kernel

set_option maxHeartbeats 0 in set_option maxRecDepth 100000 in
theorem localFactBlock288 : rangeCheck (localChecked) 288 12 = true := by decide +kernel

set_option maxHeartbeats 0 in set_option maxRecDepth 100000 in
theorem localFactBlock300 : rangeCheck (localChecked) 300 3 = true := by decide +kernel

set_option maxHeartbeats 0 in set_option maxRecDepth 100000 in
theorem fourFactBlock0 : rangeCheck (fun i => fourChecked (multiFourFact i) 3) 0 4 = true := by decide +kernel

set_option maxHeartbeats 0 in set_option maxRecDepth 100000 in
theorem fourFactBlock4 : rangeCheck (fun i => fourChecked (multiFourFact i) 3) 4 4 = true := by decide +kernel

set_option maxHeartbeats 0 in set_option maxRecDepth 100000 in
theorem fourFactBlock8 : rangeCheck (fun i => fourChecked (multiFourFact i) 3) 8 4 = true := by decide +kernel

set_option maxHeartbeats 0 in set_option maxRecDepth 100000 in
theorem fourFactBlock12 : rangeCheck (fun i => fourChecked (multiFourFact i) 3) 12 4 = true := by decide +kernel

set_option maxHeartbeats 0 in set_option maxRecDepth 100000 in
theorem blankSymmetryBlock0 : rangeCheck (gBlankProofBank.quickPerm) 0 2 = true := by decide +kernel

set_option maxHeartbeats 0 in set_option maxRecDepth 100000 in
theorem blankSymmetryBlock2 : rangeCheck (gBlankProofBank.quickPerm) 2 2 = true := by decide +kernel

set_option maxHeartbeats 0 in set_option maxRecDepth 100000 in
theorem blankSymmetryBlock4 : rangeCheck (gBlankProofBank.quickPerm) 4 2 = true := by decide +kernel

set_option maxHeartbeats 0 in set_option maxRecDepth 100000 in
theorem blankSymmetryBlock6 : rangeCheck (gBlankProofBank.quickPerm) 6 2 = true := by decide +kernel

set_option maxHeartbeats 0 in set_option maxRecDepth 100000 in
theorem blankLayer6Block0 : rangeCheck (gBlankProofBank.proofNode gBlankProofLocal 6) 0 10 = true := by decide +kernel

set_option maxHeartbeats 0 in set_option maxRecDepth 100000 in
theorem blankLayer6Block10 : rangeCheck (gBlankProofBank.proofNode gBlankProofLocal 6) 10 10 = true := by decide +kernel

set_option maxHeartbeats 0 in set_option maxRecDepth 100000 in
theorem blankLayer6Block20 : rangeCheck (gBlankProofBank.proofNode gBlankProofLocal 6) 20 4 = true := by decide +kernel

set_option maxHeartbeats 0 in set_option maxRecDepth 100000 in
theorem blankLayer7Block0 : rangeCheck (gBlankProofBank.proofNode gBlankProofLocal 7) 0 10 = true := by decide +kernel

set_option maxHeartbeats 0 in set_option maxRecDepth 100000 in
theorem blankLayer7Block10 : rangeCheck (gBlankProofBank.proofNode gBlankProofLocal 7) 10 10 = true := by decide +kernel

set_option maxHeartbeats 0 in set_option maxRecDepth 100000 in
theorem blankLayer7Block20 : rangeCheck (gBlankProofBank.proofNode gBlankProofLocal 7) 20 10 = true := by decide +kernel

set_option maxHeartbeats 0 in set_option maxRecDepth 100000 in
theorem blankLayer7Block30 : rangeCheck (gBlankProofBank.proofNode gBlankProofLocal 7) 30 10 = true := by decide +kernel

set_option maxHeartbeats 0 in set_option maxRecDepth 100000 in
theorem blankLayer7Block40 : rangeCheck (gBlankProofBank.proofNode gBlankProofLocal 7) 40 10 = true := by decide +kernel

set_option maxHeartbeats 0 in set_option maxRecDepth 100000 in
theorem blankLayer7Block50 : rangeCheck (gBlankProofBank.proofNode gBlankProofLocal 7) 50 10 = true := by decide +kernel

set_option maxHeartbeats 0 in set_option maxRecDepth 100000 in
theorem blankLayer7Block60 : rangeCheck (gBlankProofBank.proofNode gBlankProofLocal 7) 60 10 = true := by decide +kernel

set_option maxHeartbeats 0 in set_option maxRecDepth 100000 in
theorem blankLayer7Block70 : rangeCheck (gBlankProofBank.proofNode gBlankProofLocal 7) 70 10 = true := by decide +kernel

set_option maxHeartbeats 0 in set_option maxRecDepth 100000 in
theorem blankLayer7Block80 : rangeCheck (gBlankProofBank.proofNode gBlankProofLocal 7) 80 10 = true := by decide +kernel

set_option maxHeartbeats 0 in set_option maxRecDepth 100000 in
theorem blankLayer7Block90 : rangeCheck (gBlankProofBank.proofNode gBlankProofLocal 7) 90 10 = true := by decide +kernel

set_option maxHeartbeats 0 in set_option maxRecDepth 100000 in
theorem blankLayer7Block100 : rangeCheck (gBlankProofBank.proofNode gBlankProofLocal 7) 100 10 = true := by decide +kernel

set_option maxHeartbeats 0 in set_option maxRecDepth 100000 in
theorem blankLayer7Block110 : rangeCheck (gBlankProofBank.proofNode gBlankProofLocal 7) 110 10 = true := by decide +kernel

set_option maxHeartbeats 0 in set_option maxRecDepth 100000 in
theorem blankLayer7Block120 : rangeCheck (gBlankProofBank.proofNode gBlankProofLocal 7) 120 10 = true := by decide +kernel

set_option maxHeartbeats 0 in set_option maxRecDepth 100000 in
theorem blankLayer7Block130 : rangeCheck (gBlankProofBank.proofNode gBlankProofLocal 7) 130 10 = true := by decide +kernel

set_option maxHeartbeats 0 in set_option maxRecDepth 100000 in
theorem blankLayer7Block140 : rangeCheck (gBlankProofBank.proofNode gBlankProofLocal 7) 140 10 = true := by decide +kernel

set_option maxHeartbeats 0 in set_option maxRecDepth 100000 in
theorem blankLayer7Block150 : rangeCheck (gBlankProofBank.proofNode gBlankProofLocal 7) 150 10 = true := by decide +kernel

set_option maxHeartbeats 0 in set_option maxRecDepth 100000 in
theorem blankLayer7Block160 : rangeCheck (gBlankProofBank.proofNode gBlankProofLocal 7) 160 10 = true := by decide +kernel

set_option maxHeartbeats 0 in set_option maxRecDepth 100000 in
theorem blankLayer7Block170 : rangeCheck (gBlankProofBank.proofNode gBlankProofLocal 7) 170 10 = true := by decide +kernel

set_option maxHeartbeats 0 in set_option maxRecDepth 100000 in
theorem blankLayer7Block180 : rangeCheck (gBlankProofBank.proofNode gBlankProofLocal 7) 180 4 = true := by decide +kernel

set_option maxHeartbeats 0 in set_option maxRecDepth 100000 in
theorem blankLayer8Block0 : rangeCheck (gBlankProofBank.proofNode gBlankProofLocal 8) 0 10 = true := by decide +kernel

set_option maxHeartbeats 0 in set_option maxRecDepth 100000 in
theorem blankLayer8Block10 : rangeCheck (gBlankProofBank.proofNode gBlankProofLocal 8) 10 10 = true := by decide +kernel

set_option maxHeartbeats 0 in set_option maxRecDepth 100000 in
theorem blankLayer8Block20 : rangeCheck (gBlankProofBank.proofNode gBlankProofLocal 8) 20 10 = true := by decide +kernel

set_option maxHeartbeats 0 in set_option maxRecDepth 100000 in
theorem blankLayer8Block30 : rangeCheck (gBlankProofBank.proofNode gBlankProofLocal 8) 30 10 = true := by decide +kernel

set_option maxHeartbeats 0 in set_option maxRecDepth 100000 in
theorem blankLayer8Block40 : rangeCheck (gBlankProofBank.proofNode gBlankProofLocal 8) 40 10 = true := by decide +kernel

set_option maxHeartbeats 0 in set_option maxRecDepth 100000 in
theorem blankLayer8Block50 : rangeCheck (gBlankProofBank.proofNode gBlankProofLocal 8) 50 10 = true := by decide +kernel

set_option maxHeartbeats 0 in set_option maxRecDepth 100000 in
theorem blankLayer8Block60 : rangeCheck (gBlankProofBank.proofNode gBlankProofLocal 8) 60 10 = true := by decide +kernel

set_option maxHeartbeats 0 in set_option maxRecDepth 100000 in
theorem blankLayer8Block70 : rangeCheck (gBlankProofBank.proofNode gBlankProofLocal 8) 70 10 = true := by decide +kernel

set_option maxHeartbeats 0 in set_option maxRecDepth 100000 in
theorem blankLayer8Block80 : rangeCheck (gBlankProofBank.proofNode gBlankProofLocal 8) 80 10 = true := by decide +kernel

set_option maxHeartbeats 0 in set_option maxRecDepth 100000 in
theorem blankLayer8Block90 : rangeCheck (gBlankProofBank.proofNode gBlankProofLocal 8) 90 10 = true := by decide +kernel

set_option maxHeartbeats 0 in set_option maxRecDepth 100000 in
theorem blankLayer8Block100 : rangeCheck (gBlankProofBank.proofNode gBlankProofLocal 8) 100 10 = true := by decide +kernel

set_option maxHeartbeats 0 in set_option maxRecDepth 100000 in
theorem blankLayer8Block110 : rangeCheck (gBlankProofBank.proofNode gBlankProofLocal 8) 110 10 = true := by decide +kernel

set_option maxHeartbeats 0 in set_option maxRecDepth 100000 in
theorem blankLayer8Block120 : rangeCheck (gBlankProofBank.proofNode gBlankProofLocal 8) 120 10 = true := by decide +kernel

set_option maxHeartbeats 0 in set_option maxRecDepth 100000 in
theorem blankLayer8Block130 : rangeCheck (gBlankProofBank.proofNode gBlankProofLocal 8) 130 10 = true := by decide +kernel

set_option maxHeartbeats 0 in set_option maxRecDepth 100000 in
theorem blankLayer8Block140 : rangeCheck (gBlankProofBank.proofNode gBlankProofLocal 8) 140 10 = true := by decide +kernel

set_option maxHeartbeats 0 in set_option maxRecDepth 100000 in
theorem blankLayer8Block150 : rangeCheck (gBlankProofBank.proofNode gBlankProofLocal 8) 150 10 = true := by decide +kernel

set_option maxHeartbeats 0 in set_option maxRecDepth 100000 in
theorem blankLayer8Block160 : rangeCheck (gBlankProofBank.proofNode gBlankProofLocal 8) 160 10 = true := by decide +kernel

set_option maxHeartbeats 0 in set_option maxRecDepth 100000 in
theorem blankLayer8Block170 : rangeCheck (gBlankProofBank.proofNode gBlankProofLocal 8) 170 10 = true := by decide +kernel

set_option maxHeartbeats 0 in set_option maxRecDepth 100000 in
theorem blankLayer8Block180 : rangeCheck (gBlankProofBank.proofNode gBlankProofLocal 8) 180 10 = true := by decide +kernel

set_option maxHeartbeats 0 in set_option maxRecDepth 100000 in
theorem blankLayer8Block190 : rangeCheck (gBlankProofBank.proofNode gBlankProofLocal 8) 190 4 = true := by decide +kernel

set_option maxHeartbeats 0 in set_option maxRecDepth 100000 in
theorem blankLayer9Block0 : rangeCheck (gBlankProofBank.proofNode gBlankProofLocal 9) 0 10 = true := by decide +kernel

set_option maxHeartbeats 0 in set_option maxRecDepth 100000 in
theorem blankLayer9Block10 : rangeCheck (gBlankProofBank.proofNode gBlankProofLocal 9) 10 10 = true := by decide +kernel

set_option maxHeartbeats 0 in set_option maxRecDepth 100000 in
theorem blankLayer9Block20 : rangeCheck (gBlankProofBank.proofNode gBlankProofLocal 9) 20 10 = true := by decide +kernel

set_option maxHeartbeats 0 in set_option maxRecDepth 100000 in
theorem blankLayer9Block30 : rangeCheck (gBlankProofBank.proofNode gBlankProofLocal 9) 30 10 = true := by decide +kernel

set_option maxHeartbeats 0 in set_option maxRecDepth 100000 in
theorem blankLayer9Block40 : rangeCheck (gBlankProofBank.proofNode gBlankProofLocal 9) 40 7 = true := by decide +kernel

set_option maxHeartbeats 0 in set_option maxRecDepth 100000 in
theorem blankLayer10Block0 : rangeCheck (gBlankProofBank.proofNode gBlankProofLocal 10) 0 2 = true := by decide +kernel

set_option maxHeartbeats 0 in set_option maxRecDepth 100000 in
theorem blankRoot : gBlankProofBank.deepRoots gBlankProofLocal 10 gBlankProofStock gBlankProofRoots = true := by decide +kernel

set_option maxHeartbeats 0 in set_option maxRecDepth 100000 in
theorem squareSymmetryBlock0 : rangeCheck (gSquareProofBank.quickPerm) 0 2 = true := by decide +kernel

set_option maxHeartbeats 0 in set_option maxRecDepth 100000 in
theorem squareSymmetryBlock2 : rangeCheck (gSquareProofBank.quickPerm) 2 2 = true := by decide +kernel

set_option maxHeartbeats 0 in set_option maxRecDepth 100000 in
theorem squareSymmetryBlock4 : rangeCheck (gSquareProofBank.quickPerm) 4 2 = true := by decide +kernel

set_option maxHeartbeats 0 in set_option maxRecDepth 100000 in
theorem squareSymmetryBlock6 : rangeCheck (gSquareProofBank.quickPerm) 6 2 = true := by decide +kernel

set_option maxHeartbeats 0 in set_option maxRecDepth 100000 in
theorem squareLayer7Block0 : rangeCheck (gSquareProofBank.proofNode gSquareProofLocal 7) 0 10 = true := by decide +kernel

set_option maxHeartbeats 0 in set_option maxRecDepth 100000 in
theorem squareLayer7Block10 : rangeCheck (gSquareProofBank.proofNode gSquareProofLocal 7) 10 10 = true := by decide +kernel

set_option maxHeartbeats 0 in set_option maxRecDepth 100000 in
theorem squareLayer7Block20 : rangeCheck (gSquareProofBank.proofNode gSquareProofLocal 7) 20 4 = true := by decide +kernel

set_option maxHeartbeats 0 in set_option maxRecDepth 100000 in
theorem squareLayer8Block0 : rangeCheck (gSquareProofBank.proofNode gSquareProofLocal 8) 0 10 = true := by decide +kernel

set_option maxHeartbeats 0 in set_option maxRecDepth 100000 in
theorem squareLayer8Block10 : rangeCheck (gSquareProofBank.proofNode gSquareProofLocal 8) 10 10 = true := by decide +kernel

set_option maxHeartbeats 0 in set_option maxRecDepth 100000 in
theorem squareLayer8Block20 : rangeCheck (gSquareProofBank.proofNode gSquareProofLocal 8) 20 10 = true := by decide +kernel

set_option maxHeartbeats 0 in set_option maxRecDepth 100000 in
theorem squareLayer8Block30 : rangeCheck (gSquareProofBank.proofNode gSquareProofLocal 8) 30 6 = true := by decide +kernel

set_option maxHeartbeats 0 in set_option maxRecDepth 100000 in
theorem squareLayer9Block0 : rangeCheck (gSquareProofBank.proofNode gSquareProofLocal 9) 0 5 = true := by decide +kernel

set_option maxHeartbeats 0 in set_option maxRecDepth 100000 in
theorem squareRoot : gSquareProofBank.deepRoots gSquareProofLocal 9 gSquareProofStock gSquareProofRoots = true := by decide +kernel

set_option maxHeartbeats 0 in set_option maxRecDepth 100000 in
theorem splitSymmetryBlock0 : rangeCheck (gSplitProofBank.quickPerm) 0 2 = true := by decide +kernel

set_option maxHeartbeats 0 in set_option maxRecDepth 100000 in
theorem splitSymmetryBlock2 : rangeCheck (gSplitProofBank.quickPerm) 2 2 = true := by decide +kernel

set_option maxHeartbeats 0 in set_option maxRecDepth 100000 in
theorem splitLayer6Block0 : rangeCheck (gSplitProofBank.proofNode gSplitProofLocal 6) 0 4 = true := by decide +kernel

set_option maxHeartbeats 0 in set_option maxRecDepth 100000 in
theorem splitLayer7Block0 : rangeCheck (gSplitProofBank.proofNode gSplitProofLocal 7) 0 10 = true := by decide +kernel

set_option maxHeartbeats 0 in set_option maxRecDepth 100000 in
theorem splitLayer7Block10 : rangeCheck (gSplitProofBank.proofNode gSplitProofLocal 7) 10 10 = true := by decide +kernel

set_option maxHeartbeats 0 in set_option maxRecDepth 100000 in
theorem splitLayer7Block20 : rangeCheck (gSplitProofBank.proofNode gSplitProofLocal 7) 20 10 = true := by decide +kernel

set_option maxHeartbeats 0 in set_option maxRecDepth 100000 in
theorem splitLayer7Block30 : rangeCheck (gSplitProofBank.proofNode gSplitProofLocal 7) 30 10 = true := by decide +kernel

set_option maxHeartbeats 0 in set_option maxRecDepth 100000 in
theorem splitLayer7Block40 : rangeCheck (gSplitProofBank.proofNode gSplitProofLocal 7) 40 1 = true := by decide +kernel

set_option maxHeartbeats 0 in set_option maxRecDepth 100000 in
theorem splitLayer8Block0 : rangeCheck (gSplitProofBank.proofNode gSplitProofLocal 8) 0 10 = true := by decide +kernel

set_option maxHeartbeats 0 in set_option maxRecDepth 100000 in
theorem splitLayer8Block10 : rangeCheck (gSplitProofBank.proofNode gSplitProofLocal 8) 10 10 = true := by decide +kernel

set_option maxHeartbeats 0 in set_option maxRecDepth 100000 in
theorem splitLayer8Block20 : rangeCheck (gSplitProofBank.proofNode gSplitProofLocal 8) 20 6 = true := by decide +kernel

set_option maxHeartbeats 0 in set_option maxRecDepth 100000 in
theorem splitLayer9Block0 : rangeCheck (gSplitProofBank.proofNode gSplitProofLocal 9) 0 1 = true := by decide +kernel

set_option maxHeartbeats 0 in set_option maxRecDepth 100000 in
theorem splitRoot : gSplitProofBank.deepRoots gSplitProofLocal 9 gSplitProofStock gSplitProofRoots = true := by decide +kernel

set_option maxHeartbeats 0 in set_option maxRecDepth 100000 in
theorem lastSymmetryBlock0 : rangeCheck (gLastProofBank.quickPerm) 0 2 = true := by decide +kernel

set_option maxHeartbeats 0 in set_option maxRecDepth 100000 in
theorem lastSymmetryBlock2 : rangeCheck (gLastProofBank.quickPerm) 2 2 = true := by decide +kernel

set_option maxHeartbeats 0 in set_option maxRecDepth 100000 in
theorem lastLayer5Block0 : rangeCheck (gLastProofBank.proofNode gLastProofLocal 5) 0 2 = true := by decide +kernel

set_option maxHeartbeats 0 in set_option maxRecDepth 100000 in
theorem lastLayer6Block0 : rangeCheck (gLastProofBank.proofNode gLastProofLocal 6) 0 6 = true := by decide +kernel

set_option maxHeartbeats 0 in set_option maxRecDepth 100000 in
theorem lastLayer7Block0 : rangeCheck (gLastProofBank.proofNode gLastProofLocal 7) 0 10 = true := by decide +kernel

set_option maxHeartbeats 0 in set_option maxRecDepth 100000 in
theorem lastLayer7Block10 : rangeCheck (gLastProofBank.proofNode gLastProofLocal 7) 10 10 = true := by decide +kernel

set_option maxHeartbeats 0 in set_option maxRecDepth 100000 in
theorem lastLayer7Block20 : rangeCheck (gLastProofBank.proofNode gLastProofLocal 7) 20 8 = true := by decide +kernel

set_option maxHeartbeats 0 in set_option maxRecDepth 100000 in
theorem lastLayer8Block0 : rangeCheck (gLastProofBank.proofNode gLastProofLocal 8) 0 4 = true := by decide +kernel

set_option maxHeartbeats 0 in set_option maxRecDepth 100000 in
theorem lastRoot : gLastProofBank.deepRoots gLastProofLocal 8 gLastProofStock gLastProofRoots = true := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem certifiedPanelConclusion : PanelBounds := by
  have dictionaryJoin0x60 : rangeCheck (localCorrect) 0 60 = true := rangeCheck_merge (f := localCorrect) (a := 0) (n := 30) (m := 30) dictionaryBlock0 dictionaryBlock30
  have dictionaryJoin60x60 : rangeCheck (localCorrect) 60 60 = true := rangeCheck_merge (f := localCorrect) (a := 60) (n := 30) (m := 30) dictionaryBlock60 dictionaryBlock90
  have dictionaryJoin0x120 : rangeCheck (localCorrect) 0 120 = true := rangeCheck_merge (f := localCorrect) (a := 0) (n := 60) (m := 60) dictionaryJoin0x60 dictionaryJoin60x60
  have dictionaryJoin120x60 : rangeCheck (localCorrect) 120 60 = true := rangeCheck_merge (f := localCorrect) (a := 120) (n := 30) (m := 30) dictionaryBlock120 dictionaryBlock150
  have dictionaryJoin180x60 : rangeCheck (localCorrect) 180 60 = true := rangeCheck_merge (f := localCorrect) (a := 180) (n := 30) (m := 30) dictionaryBlock180 dictionaryBlock210
  have dictionaryJoin120x120 : rangeCheck (localCorrect) 120 120 = true := rangeCheck_merge (f := localCorrect) (a := 120) (n := 60) (m := 60) dictionaryJoin120x60 dictionaryJoin180x60
  have dictionaryJoin0x240 : rangeCheck (localCorrect) 0 240 = true := rangeCheck_merge (f := localCorrect) (a := 0) (n := 120) (m := 120) dictionaryJoin0x120 dictionaryJoin120x120
  have dictionaryJoin240x60 : rangeCheck (localCorrect) 240 60 = true := rangeCheck_merge (f := localCorrect) (a := 240) (n := 30) (m := 30) dictionaryBlock240 dictionaryBlock270
  have dictionaryJoin300x60 : rangeCheck (localCorrect) 300 60 = true := rangeCheck_merge (f := localCorrect) (a := 300) (n := 30) (m := 30) dictionaryBlock300 dictionaryBlock330
  have dictionaryJoin240x120 : rangeCheck (localCorrect) 240 120 = true := rangeCheck_merge (f := localCorrect) (a := 240) (n := 60) (m := 60) dictionaryJoin240x60 dictionaryJoin300x60
  have dictionaryJoin360x60 : rangeCheck (localCorrect) 360 60 = true := rangeCheck_merge (f := localCorrect) (a := 360) (n := 30) (m := 30) dictionaryBlock360 dictionaryBlock390
  have dictionaryJoin420x46 : rangeCheck (localCorrect) 420 46 = true := rangeCheck_merge (f := localCorrect) (a := 420) (n := 30) (m := 16) dictionaryBlock420 dictionaryBlock450
  have dictionaryJoin360x106 : rangeCheck (localCorrect) 360 106 = true := rangeCheck_merge (f := localCorrect) (a := 360) (n := 60) (m := 46) dictionaryJoin360x60 dictionaryJoin420x46
  have dictionaryJoin240x226 : rangeCheck (localCorrect) 240 226 = true := rangeCheck_merge (f := localCorrect) (a := 240) (n := 120) (m := 106) dictionaryJoin240x120 dictionaryJoin360x106
  have dictionaryJoin0x466 : rangeCheck (localCorrect) 0 466 = true := rangeCheck_merge (f := localCorrect) (a := 0) (n := 240) (m := 226) dictionaryJoin0x240 dictionaryJoin240x226
  have factLinkJoin0x80 : rangeCheck (localLinked) 0 80 = true := rangeCheck_merge (f := localLinked) (a := 0) (n := 40) (m := 40) factLinkBlock0 factLinkBlock40
  have factLinkJoin80x80 : rangeCheck (localLinked) 80 80 = true := rangeCheck_merge (f := localLinked) (a := 80) (n := 40) (m := 40) factLinkBlock80 factLinkBlock120
  have factLinkJoin0x160 : rangeCheck (localLinked) 0 160 = true := rangeCheck_merge (f := localLinked) (a := 0) (n := 80) (m := 80) factLinkJoin0x80 factLinkJoin80x80
  have factLinkJoin160x80 : rangeCheck (localLinked) 160 80 = true := rangeCheck_merge (f := localLinked) (a := 160) (n := 40) (m := 40) factLinkBlock160 factLinkBlock200
  have factLinkJoin240x63 : rangeCheck (localLinked) 240 63 = true := rangeCheck_merge (f := localLinked) (a := 240) (n := 40) (m := 23) factLinkBlock240 factLinkBlock280
  have factLinkJoin160x143 : rangeCheck (localLinked) 160 143 = true := rangeCheck_merge (f := localLinked) (a := 160) (n := 80) (m := 63) factLinkJoin160x80 factLinkJoin240x63
  have factLinkJoin0x303 : rangeCheck (localLinked) 0 303 = true := rangeCheck_merge (f := localLinked) (a := 0) (n := 160) (m := 143) factLinkJoin0x160 factLinkJoin160x143
  have localFactJoin12x24 : rangeCheck (localChecked) 12 24 = true := rangeCheck_merge (f := localChecked) (a := 12) (n := 12) (m := 12) localFactBlock12 localFactBlock24
  have localFactJoin0x36 : rangeCheck (localChecked) 0 36 = true := rangeCheck_merge (f := localChecked) (a := 0) (n := 12) (m := 24) localFactBlock0 localFactJoin12x24
  have localFactJoin48x24 : rangeCheck (localChecked) 48 24 = true := rangeCheck_merge (f := localChecked) (a := 48) (n := 12) (m := 12) localFactBlock48 localFactBlock60
  have localFactJoin36x36 : rangeCheck (localChecked) 36 36 = true := rangeCheck_merge (f := localChecked) (a := 36) (n := 12) (m := 24) localFactBlock36 localFactJoin48x24
  have localFactJoin0x72 : rangeCheck (localChecked) 0 72 = true := rangeCheck_merge (f := localChecked) (a := 0) (n := 36) (m := 36) localFactJoin0x36 localFactJoin36x36
  have localFactJoin84x24 : rangeCheck (localChecked) 84 24 = true := rangeCheck_merge (f := localChecked) (a := 84) (n := 12) (m := 12) localFactBlock84 localFactBlock96
  have localFactJoin72x36 : rangeCheck (localChecked) 72 36 = true := rangeCheck_merge (f := localChecked) (a := 72) (n := 12) (m := 24) localFactBlock72 localFactJoin84x24
  have localFactJoin108x24 : rangeCheck (localChecked) 108 24 = true := rangeCheck_merge (f := localChecked) (a := 108) (n := 12) (m := 12) localFactBlock108 localFactBlock120
  have localFactJoin132x24 : rangeCheck (localChecked) 132 24 = true := rangeCheck_merge (f := localChecked) (a := 132) (n := 12) (m := 12) localFactBlock132 localFactBlock144
  have localFactJoin108x48 : rangeCheck (localChecked) 108 48 = true := rangeCheck_merge (f := localChecked) (a := 108) (n := 24) (m := 24) localFactJoin108x24 localFactJoin132x24
  have localFactJoin72x84 : rangeCheck (localChecked) 72 84 = true := rangeCheck_merge (f := localChecked) (a := 72) (n := 36) (m := 48) localFactJoin72x36 localFactJoin108x48
  have localFactJoin0x156 : rangeCheck (localChecked) 0 156 = true := rangeCheck_merge (f := localChecked) (a := 0) (n := 72) (m := 84) localFactJoin0x72 localFactJoin72x84
  have localFactJoin168x24 : rangeCheck (localChecked) 168 24 = true := rangeCheck_merge (f := localChecked) (a := 168) (n := 12) (m := 12) localFactBlock168 localFactBlock180
  have localFactJoin156x36 : rangeCheck (localChecked) 156 36 = true := rangeCheck_merge (f := localChecked) (a := 156) (n := 12) (m := 24) localFactBlock156 localFactJoin168x24
  have localFactJoin204x24 : rangeCheck (localChecked) 204 24 = true := rangeCheck_merge (f := localChecked) (a := 204) (n := 12) (m := 12) localFactBlock204 localFactBlock216
  have localFactJoin192x36 : rangeCheck (localChecked) 192 36 = true := rangeCheck_merge (f := localChecked) (a := 192) (n := 12) (m := 24) localFactBlock192 localFactJoin204x24
  have localFactJoin156x72 : rangeCheck (localChecked) 156 72 = true := rangeCheck_merge (f := localChecked) (a := 156) (n := 36) (m := 36) localFactJoin156x36 localFactJoin192x36
  have localFactJoin240x24 : rangeCheck (localChecked) 240 24 = true := rangeCheck_merge (f := localChecked) (a := 240) (n := 12) (m := 12) localFactBlock240 localFactBlock252
  have localFactJoin228x36 : rangeCheck (localChecked) 228 36 = true := rangeCheck_merge (f := localChecked) (a := 228) (n := 12) (m := 24) localFactBlock228 localFactJoin240x24
  have localFactJoin264x24 : rangeCheck (localChecked) 264 24 = true := rangeCheck_merge (f := localChecked) (a := 264) (n := 12) (m := 12) localFactBlock264 localFactBlock276
  have localFactJoin288x15 : rangeCheck (localChecked) 288 15 = true := rangeCheck_merge (f := localChecked) (a := 288) (n := 12) (m := 3) localFactBlock288 localFactBlock300
  have localFactJoin264x39 : rangeCheck (localChecked) 264 39 = true := rangeCheck_merge (f := localChecked) (a := 264) (n := 24) (m := 15) localFactJoin264x24 localFactJoin288x15
  have localFactJoin228x75 : rangeCheck (localChecked) 228 75 = true := rangeCheck_merge (f := localChecked) (a := 228) (n := 36) (m := 39) localFactJoin228x36 localFactJoin264x39
  have localFactJoin156x147 : rangeCheck (localChecked) 156 147 = true := rangeCheck_merge (f := localChecked) (a := 156) (n := 72) (m := 75) localFactJoin156x72 localFactJoin228x75
  have localFactJoin0x303 : rangeCheck (localChecked) 0 303 = true := rangeCheck_merge (f := localChecked) (a := 0) (n := 156) (m := 147) localFactJoin0x156 localFactJoin156x147
  have fourFactJoin0x8 : rangeCheck (fun i => fourChecked (multiFourFact i) 3) 0 8 = true := rangeCheck_merge (f := fun i => fourChecked (multiFourFact i) 3) (a := 0) (n := 4) (m := 4) fourFactBlock0 fourFactBlock4
  have fourFactJoin8x8 : rangeCheck (fun i => fourChecked (multiFourFact i) 3) 8 8 = true := rangeCheck_merge (f := fun i => fourChecked (multiFourFact i) 3) (a := 8) (n := 4) (m := 4) fourFactBlock8 fourFactBlock12
  have fourFactJoin0x16 : rangeCheck (fun i => fourChecked (multiFourFact i) 3) 0 16 = true := rangeCheck_merge (f := fun i => fourChecked (multiFourFact i) 3) (a := 0) (n := 8) (m := 8) fourFactJoin0x8 fourFactJoin8x8
  have terminals : gBlankProofLocal.valid := by
    constructor
    · intro i hi
      exact rangeCheck_iff.mp fourFactJoin0x16 i (Nat.zero_le _) hi
    · intro i hi
      exact localChecked_sound (fun j hj => rangeCheck_iff.mp dictionaryJoin0x466 j (Nat.zero_le _) hj) (rangeCheck_iff.mp factLinkJoin0x303 i (Nat.zero_le _) hi) (rangeCheck_iff.mp localFactJoin0x303 i (Nat.zero_le _) hi)
  have blankSymmetryJoin0x4 : rangeCheck (gBlankProofBank.quickPerm) 0 4 = true := rangeCheck_merge (f := gBlankProofBank.quickPerm) (a := 0) (n := 2) (m := 2) blankSymmetryBlock0 blankSymmetryBlock2
  have blankSymmetryJoin4x4 : rangeCheck (gBlankProofBank.quickPerm) 4 4 = true := rangeCheck_merge (f := gBlankProofBank.quickPerm) (a := 4) (n := 2) (m := 2) blankSymmetryBlock4 blankSymmetryBlock6
  have blankSymmetryJoin0x8 : rangeCheck (gBlankProofBank.quickPerm) 0 8 = true := rangeCheck_merge (f := gBlankProofBank.quickPerm) (a := 0) (n := 4) (m := 4) blankSymmetryJoin0x4 blankSymmetryJoin4x4
  have blankGeometry : gBlankProofBank.valid := OrbitBank.quickPerm_valid (fun j hj => rangeCheck_iff.mp blankSymmetryJoin0x8 j (Nat.zero_le _) hj)
  have blankLayer6Join10x14 : rangeCheck (gBlankProofBank.proofNode gBlankProofLocal 6) 10 14 = true := rangeCheck_merge (f := gBlankProofBank.proofNode gBlankProofLocal 6) (a := 10) (n := 10) (m := 4) blankLayer6Block10 blankLayer6Block20
  have blankLayer6Join0x24 : rangeCheck (gBlankProofBank.proofNode gBlankProofLocal 6) 0 24 = true := rangeCheck_merge (f := gBlankProofBank.proofNode gBlankProofLocal 6) (a := 0) (n := 10) (m := 14) blankLayer6Block0 blankLayer6Join10x14
  have blankLayer7Join0x20 : rangeCheck (gBlankProofBank.proofNode gBlankProofLocal 7) 0 20 = true := rangeCheck_merge (f := gBlankProofBank.proofNode gBlankProofLocal 7) (a := 0) (n := 10) (m := 10) blankLayer7Block0 blankLayer7Block10
  have blankLayer7Join20x20 : rangeCheck (gBlankProofBank.proofNode gBlankProofLocal 7) 20 20 = true := rangeCheck_merge (f := gBlankProofBank.proofNode gBlankProofLocal 7) (a := 20) (n := 10) (m := 10) blankLayer7Block20 blankLayer7Block30
  have blankLayer7Join0x40 : rangeCheck (gBlankProofBank.proofNode gBlankProofLocal 7) 0 40 = true := rangeCheck_merge (f := gBlankProofBank.proofNode gBlankProofLocal 7) (a := 0) (n := 20) (m := 20) blankLayer7Join0x20 blankLayer7Join20x20
  have blankLayer7Join40x20 : rangeCheck (gBlankProofBank.proofNode gBlankProofLocal 7) 40 20 = true := rangeCheck_merge (f := gBlankProofBank.proofNode gBlankProofLocal 7) (a := 40) (n := 10) (m := 10) blankLayer7Block40 blankLayer7Block50
  have blankLayer7Join70x20 : rangeCheck (gBlankProofBank.proofNode gBlankProofLocal 7) 70 20 = true := rangeCheck_merge (f := gBlankProofBank.proofNode gBlankProofLocal 7) (a := 70) (n := 10) (m := 10) blankLayer7Block70 blankLayer7Block80
  have blankLayer7Join60x30 : rangeCheck (gBlankProofBank.proofNode gBlankProofLocal 7) 60 30 = true := rangeCheck_merge (f := gBlankProofBank.proofNode gBlankProofLocal 7) (a := 60) (n := 10) (m := 20) blankLayer7Block60 blankLayer7Join70x20
  have blankLayer7Join40x50 : rangeCheck (gBlankProofBank.proofNode gBlankProofLocal 7) 40 50 = true := rangeCheck_merge (f := gBlankProofBank.proofNode gBlankProofLocal 7) (a := 40) (n := 20) (m := 30) blankLayer7Join40x20 blankLayer7Join60x30
  have blankLayer7Join0x90 : rangeCheck (gBlankProofBank.proofNode gBlankProofLocal 7) 0 90 = true := rangeCheck_merge (f := gBlankProofBank.proofNode gBlankProofLocal 7) (a := 0) (n := 40) (m := 50) blankLayer7Join0x40 blankLayer7Join40x50
  have blankLayer7Join90x20 : rangeCheck (gBlankProofBank.proofNode gBlankProofLocal 7) 90 20 = true := rangeCheck_merge (f := gBlankProofBank.proofNode gBlankProofLocal 7) (a := 90) (n := 10) (m := 10) blankLayer7Block90 blankLayer7Block100
  have blankLayer7Join120x20 : rangeCheck (gBlankProofBank.proofNode gBlankProofLocal 7) 120 20 = true := rangeCheck_merge (f := gBlankProofBank.proofNode gBlankProofLocal 7) (a := 120) (n := 10) (m := 10) blankLayer7Block120 blankLayer7Block130
  have blankLayer7Join110x30 : rangeCheck (gBlankProofBank.proofNode gBlankProofLocal 7) 110 30 = true := rangeCheck_merge (f := gBlankProofBank.proofNode gBlankProofLocal 7) (a := 110) (n := 10) (m := 20) blankLayer7Block110 blankLayer7Join120x20
  have blankLayer7Join90x50 : rangeCheck (gBlankProofBank.proofNode gBlankProofLocal 7) 90 50 = true := rangeCheck_merge (f := gBlankProofBank.proofNode gBlankProofLocal 7) (a := 90) (n := 20) (m := 30) blankLayer7Join90x20 blankLayer7Join110x30
  have blankLayer7Join140x20 : rangeCheck (gBlankProofBank.proofNode gBlankProofLocal 7) 140 20 = true := rangeCheck_merge (f := gBlankProofBank.proofNode gBlankProofLocal 7) (a := 140) (n := 10) (m := 10) blankLayer7Block140 blankLayer7Block150
  have blankLayer7Join170x14 : rangeCheck (gBlankProofBank.proofNode gBlankProofLocal 7) 170 14 = true := rangeCheck_merge (f := gBlankProofBank.proofNode gBlankProofLocal 7) (a := 170) (n := 10) (m := 4) blankLayer7Block170 blankLayer7Block180
  have blankLayer7Join160x24 : rangeCheck (gBlankProofBank.proofNode gBlankProofLocal 7) 160 24 = true := rangeCheck_merge (f := gBlankProofBank.proofNode gBlankProofLocal 7) (a := 160) (n := 10) (m := 14) blankLayer7Block160 blankLayer7Join170x14
  have blankLayer7Join140x44 : rangeCheck (gBlankProofBank.proofNode gBlankProofLocal 7) 140 44 = true := rangeCheck_merge (f := gBlankProofBank.proofNode gBlankProofLocal 7) (a := 140) (n := 20) (m := 24) blankLayer7Join140x20 blankLayer7Join160x24
  have blankLayer7Join90x94 : rangeCheck (gBlankProofBank.proofNode gBlankProofLocal 7) 90 94 = true := rangeCheck_merge (f := gBlankProofBank.proofNode gBlankProofLocal 7) (a := 90) (n := 50) (m := 44) blankLayer7Join90x50 blankLayer7Join140x44
  have blankLayer7Join0x184 : rangeCheck (gBlankProofBank.proofNode gBlankProofLocal 7) 0 184 = true := rangeCheck_merge (f := gBlankProofBank.proofNode gBlankProofLocal 7) (a := 0) (n := 90) (m := 94) blankLayer7Join0x90 blankLayer7Join90x94
  have blankLayer8Join0x20 : rangeCheck (gBlankProofBank.proofNode gBlankProofLocal 8) 0 20 = true := rangeCheck_merge (f := gBlankProofBank.proofNode gBlankProofLocal 8) (a := 0) (n := 10) (m := 10) blankLayer8Block0 blankLayer8Block10
  have blankLayer8Join30x20 : rangeCheck (gBlankProofBank.proofNode gBlankProofLocal 8) 30 20 = true := rangeCheck_merge (f := gBlankProofBank.proofNode gBlankProofLocal 8) (a := 30) (n := 10) (m := 10) blankLayer8Block30 blankLayer8Block40
  have blankLayer8Join20x30 : rangeCheck (gBlankProofBank.proofNode gBlankProofLocal 8) 20 30 = true := rangeCheck_merge (f := gBlankProofBank.proofNode gBlankProofLocal 8) (a := 20) (n := 10) (m := 20) blankLayer8Block20 blankLayer8Join30x20
  have blankLayer8Join0x50 : rangeCheck (gBlankProofBank.proofNode gBlankProofLocal 8) 0 50 = true := rangeCheck_merge (f := gBlankProofBank.proofNode gBlankProofLocal 8) (a := 0) (n := 20) (m := 30) blankLayer8Join0x20 blankLayer8Join20x30
  have blankLayer8Join50x20 : rangeCheck (gBlankProofBank.proofNode gBlankProofLocal 8) 50 20 = true := rangeCheck_merge (f := gBlankProofBank.proofNode gBlankProofLocal 8) (a := 50) (n := 10) (m := 10) blankLayer8Block50 blankLayer8Block60
  have blankLayer8Join80x20 : rangeCheck (gBlankProofBank.proofNode gBlankProofLocal 8) 80 20 = true := rangeCheck_merge (f := gBlankProofBank.proofNode gBlankProofLocal 8) (a := 80) (n := 10) (m := 10) blankLayer8Block80 blankLayer8Block90
  have blankLayer8Join70x30 : rangeCheck (gBlankProofBank.proofNode gBlankProofLocal 8) 70 30 = true := rangeCheck_merge (f := gBlankProofBank.proofNode gBlankProofLocal 8) (a := 70) (n := 10) (m := 20) blankLayer8Block70 blankLayer8Join80x20
  have blankLayer8Join50x50 : rangeCheck (gBlankProofBank.proofNode gBlankProofLocal 8) 50 50 = true := rangeCheck_merge (f := gBlankProofBank.proofNode gBlankProofLocal 8) (a := 50) (n := 20) (m := 30) blankLayer8Join50x20 blankLayer8Join70x30
  have blankLayer8Join0x100 : rangeCheck (gBlankProofBank.proofNode gBlankProofLocal 8) 0 100 = true := rangeCheck_merge (f := gBlankProofBank.proofNode gBlankProofLocal 8) (a := 0) (n := 50) (m := 50) blankLayer8Join0x50 blankLayer8Join50x50
  have blankLayer8Join100x20 : rangeCheck (gBlankProofBank.proofNode gBlankProofLocal 8) 100 20 = true := rangeCheck_merge (f := gBlankProofBank.proofNode gBlankProofLocal 8) (a := 100) (n := 10) (m := 10) blankLayer8Block100 blankLayer8Block110
  have blankLayer8Join130x20 : rangeCheck (gBlankProofBank.proofNode gBlankProofLocal 8) 130 20 = true := rangeCheck_merge (f := gBlankProofBank.proofNode gBlankProofLocal 8) (a := 130) (n := 10) (m := 10) blankLayer8Block130 blankLayer8Block140
  have blankLayer8Join120x30 : rangeCheck (gBlankProofBank.proofNode gBlankProofLocal 8) 120 30 = true := rangeCheck_merge (f := gBlankProofBank.proofNode gBlankProofLocal 8) (a := 120) (n := 10) (m := 20) blankLayer8Block120 blankLayer8Join130x20
  have blankLayer8Join100x50 : rangeCheck (gBlankProofBank.proofNode gBlankProofLocal 8) 100 50 = true := rangeCheck_merge (f := gBlankProofBank.proofNode gBlankProofLocal 8) (a := 100) (n := 20) (m := 30) blankLayer8Join100x20 blankLayer8Join120x30
  have blankLayer8Join150x20 : rangeCheck (gBlankProofBank.proofNode gBlankProofLocal 8) 150 20 = true := rangeCheck_merge (f := gBlankProofBank.proofNode gBlankProofLocal 8) (a := 150) (n := 10) (m := 10) blankLayer8Block150 blankLayer8Block160
  have blankLayer8Join180x14 : rangeCheck (gBlankProofBank.proofNode gBlankProofLocal 8) 180 14 = true := rangeCheck_merge (f := gBlankProofBank.proofNode gBlankProofLocal 8) (a := 180) (n := 10) (m := 4) blankLayer8Block180 blankLayer8Block190
  have blankLayer8Join170x24 : rangeCheck (gBlankProofBank.proofNode gBlankProofLocal 8) 170 24 = true := rangeCheck_merge (f := gBlankProofBank.proofNode gBlankProofLocal 8) (a := 170) (n := 10) (m := 14) blankLayer8Block170 blankLayer8Join180x14
  have blankLayer8Join150x44 : rangeCheck (gBlankProofBank.proofNode gBlankProofLocal 8) 150 44 = true := rangeCheck_merge (f := gBlankProofBank.proofNode gBlankProofLocal 8) (a := 150) (n := 20) (m := 24) blankLayer8Join150x20 blankLayer8Join170x24
  have blankLayer8Join100x94 : rangeCheck (gBlankProofBank.proofNode gBlankProofLocal 8) 100 94 = true := rangeCheck_merge (f := gBlankProofBank.proofNode gBlankProofLocal 8) (a := 100) (n := 50) (m := 44) blankLayer8Join100x50 blankLayer8Join150x44
  have blankLayer8Join0x194 : rangeCheck (gBlankProofBank.proofNode gBlankProofLocal 8) 0 194 = true := rangeCheck_merge (f := gBlankProofBank.proofNode gBlankProofLocal 8) (a := 0) (n := 100) (m := 94) blankLayer8Join0x100 blankLayer8Join100x94
  have blankLayer9Join0x20 : rangeCheck (gBlankProofBank.proofNode gBlankProofLocal 9) 0 20 = true := rangeCheck_merge (f := gBlankProofBank.proofNode gBlankProofLocal 9) (a := 0) (n := 10) (m := 10) blankLayer9Block0 blankLayer9Block10
  have blankLayer9Join30x17 : rangeCheck (gBlankProofBank.proofNode gBlankProofLocal 9) 30 17 = true := rangeCheck_merge (f := gBlankProofBank.proofNode gBlankProofLocal 9) (a := 30) (n := 10) (m := 7) blankLayer9Block30 blankLayer9Block40
  have blankLayer9Join20x27 : rangeCheck (gBlankProofBank.proofNode gBlankProofLocal 9) 20 27 = true := rangeCheck_merge (f := gBlankProofBank.proofNode gBlankProofLocal 9) (a := 20) (n := 10) (m := 17) blankLayer9Block20 blankLayer9Join30x17
  have blankLayer9Join0x47 : rangeCheck (gBlankProofBank.proofNode gBlankProofLocal 9) 0 47 = true := rangeCheck_merge (f := gBlankProofBank.proofNode gBlankProofLocal 9) (a := 0) (n := 20) (m := 27) blankLayer9Join0x20 blankLayer9Join20x27
  have blankGraph : ∀ k i, i < gBlankProofBank.count k → gBlankProofBank.deepNode gBlankProofLocal k i = true := by
    intro k
    match k with
    | 0 => exact fun i hi => False.elim (Nat.not_lt_zero i hi)
    | 1 => exact fun i hi => False.elim (Nat.not_lt_zero i hi)
    | 2 => exact fun i hi => False.elim (Nat.not_lt_zero i hi)
    | 3 => exact fun i hi => False.elim (Nat.not_lt_zero i hi)
    | 4 => exact fun i hi => False.elim (Nat.not_lt_zero i hi)
    | 5 => exact fun i hi => False.elim (Nat.not_lt_zero i hi)
    | 6 =>
      intro i hi
      rw [← OrbitBank.proofNode_eq]
      exact rangeCheck_iff.mp blankLayer6Join0x24 i (Nat.zero_le _) hi
    | 7 =>
      intro i hi
      rw [← OrbitBank.proofNode_eq]
      exact rangeCheck_iff.mp blankLayer7Join0x184 i (Nat.zero_le _) hi
    | 8 =>
      intro i hi
      rw [← OrbitBank.proofNode_eq]
      exact rangeCheck_iff.mp blankLayer8Join0x194 i (Nat.zero_le _) hi
    | 9 =>
      intro i hi
      rw [← OrbitBank.proofNode_eq]
      exact rangeCheck_iff.mp blankLayer9Join0x47 i (Nat.zero_le _) hi
    | 10 =>
      intro i hi
      rw [← OrbitBank.proofNode_eq]
      exact rangeCheck_iff.mp blankLayer10Block0 i (Nat.zero_le _) hi
    | _+11 => exact fun i hi => False.elim (Nat.not_lt_zero i hi)
  have rejectBlank : ¬build bopP uopP M60 10 gBlankProofStock.toFinset := OrbitBank.noDeepBuild (b := gBlankProofBank) (m := gBlankProofLocal) blankGeometry terminals blankGraph blankRoot
  have squareSymmetryJoin0x4 : rangeCheck (gSquareProofBank.quickPerm) 0 4 = true := rangeCheck_merge (f := gSquareProofBank.quickPerm) (a := 0) (n := 2) (m := 2) squareSymmetryBlock0 squareSymmetryBlock2
  have squareSymmetryJoin4x4 : rangeCheck (gSquareProofBank.quickPerm) 4 4 = true := rangeCheck_merge (f := gSquareProofBank.quickPerm) (a := 4) (n := 2) (m := 2) squareSymmetryBlock4 squareSymmetryBlock6
  have squareSymmetryJoin0x8 : rangeCheck (gSquareProofBank.quickPerm) 0 8 = true := rangeCheck_merge (f := gSquareProofBank.quickPerm) (a := 0) (n := 4) (m := 4) squareSymmetryJoin0x4 squareSymmetryJoin4x4
  have squareGeometry : gSquareProofBank.valid := OrbitBank.quickPerm_valid (fun j hj => rangeCheck_iff.mp squareSymmetryJoin0x8 j (Nat.zero_le _) hj)
  have squareLayer7Join10x14 : rangeCheck (gSquareProofBank.proofNode gSquareProofLocal 7) 10 14 = true := rangeCheck_merge (f := gSquareProofBank.proofNode gSquareProofLocal 7) (a := 10) (n := 10) (m := 4) squareLayer7Block10 squareLayer7Block20
  have squareLayer7Join0x24 : rangeCheck (gSquareProofBank.proofNode gSquareProofLocal 7) 0 24 = true := rangeCheck_merge (f := gSquareProofBank.proofNode gSquareProofLocal 7) (a := 0) (n := 10) (m := 14) squareLayer7Block0 squareLayer7Join10x14
  have squareLayer8Join0x20 : rangeCheck (gSquareProofBank.proofNode gSquareProofLocal 8) 0 20 = true := rangeCheck_merge (f := gSquareProofBank.proofNode gSquareProofLocal 8) (a := 0) (n := 10) (m := 10) squareLayer8Block0 squareLayer8Block10
  have squareLayer8Join20x16 : rangeCheck (gSquareProofBank.proofNode gSquareProofLocal 8) 20 16 = true := rangeCheck_merge (f := gSquareProofBank.proofNode gSquareProofLocal 8) (a := 20) (n := 10) (m := 6) squareLayer8Block20 squareLayer8Block30
  have squareLayer8Join0x36 : rangeCheck (gSquareProofBank.proofNode gSquareProofLocal 8) 0 36 = true := rangeCheck_merge (f := gSquareProofBank.proofNode gSquareProofLocal 8) (a := 0) (n := 20) (m := 16) squareLayer8Join0x20 squareLayer8Join20x16
  have squareGraph : ∀ k i, i < gSquareProofBank.count k → gSquareProofBank.deepNode gSquareProofLocal k i = true := by
    intro k
    match k with
    | 0 => exact fun i hi => False.elim (Nat.not_lt_zero i hi)
    | 1 => exact fun i hi => False.elim (Nat.not_lt_zero i hi)
    | 2 => exact fun i hi => False.elim (Nat.not_lt_zero i hi)
    | 3 => exact fun i hi => False.elim (Nat.not_lt_zero i hi)
    | 4 => exact fun i hi => False.elim (Nat.not_lt_zero i hi)
    | 5 => exact fun i hi => False.elim (Nat.not_lt_zero i hi)
    | 6 => exact fun i hi => False.elim (Nat.not_lt_zero i hi)
    | 7 =>
      intro i hi
      rw [← OrbitBank.proofNode_eq]
      exact rangeCheck_iff.mp squareLayer7Join0x24 i (Nat.zero_le _) hi
    | 8 =>
      intro i hi
      rw [← OrbitBank.proofNode_eq]
      exact rangeCheck_iff.mp squareLayer8Join0x36 i (Nat.zero_le _) hi
    | 9 =>
      intro i hi
      rw [← OrbitBank.proofNode_eq]
      exact rangeCheck_iff.mp squareLayer9Block0 i (Nat.zero_le _) hi
    | _+10 => exact fun i hi => False.elim (Nat.not_lt_zero i hi)
  have rejectSquare : ¬build bopP uopP M60 9 gSquareProofStock.toFinset := OrbitBank.noDeepBuild (b := gSquareProofBank) (m := gSquareProofLocal) squareGeometry terminals squareGraph squareRoot
  have splitSymmetryJoin0x4 : rangeCheck (gSplitProofBank.quickPerm) 0 4 = true := rangeCheck_merge (f := gSplitProofBank.quickPerm) (a := 0) (n := 2) (m := 2) splitSymmetryBlock0 splitSymmetryBlock2
  have splitGeometry : gSplitProofBank.valid := OrbitBank.quickPerm_valid (fun j hj => rangeCheck_iff.mp splitSymmetryJoin0x4 j (Nat.zero_le _) hj)
  have splitLayer7Join0x20 : rangeCheck (gSplitProofBank.proofNode gSplitProofLocal 7) 0 20 = true := rangeCheck_merge (f := gSplitProofBank.proofNode gSplitProofLocal 7) (a := 0) (n := 10) (m := 10) splitLayer7Block0 splitLayer7Block10
  have splitLayer7Join30x11 : rangeCheck (gSplitProofBank.proofNode gSplitProofLocal 7) 30 11 = true := rangeCheck_merge (f := gSplitProofBank.proofNode gSplitProofLocal 7) (a := 30) (n := 10) (m := 1) splitLayer7Block30 splitLayer7Block40
  have splitLayer7Join20x21 : rangeCheck (gSplitProofBank.proofNode gSplitProofLocal 7) 20 21 = true := rangeCheck_merge (f := gSplitProofBank.proofNode gSplitProofLocal 7) (a := 20) (n := 10) (m := 11) splitLayer7Block20 splitLayer7Join30x11
  have splitLayer7Join0x41 : rangeCheck (gSplitProofBank.proofNode gSplitProofLocal 7) 0 41 = true := rangeCheck_merge (f := gSplitProofBank.proofNode gSplitProofLocal 7) (a := 0) (n := 20) (m := 21) splitLayer7Join0x20 splitLayer7Join20x21
  have splitLayer8Join10x16 : rangeCheck (gSplitProofBank.proofNode gSplitProofLocal 8) 10 16 = true := rangeCheck_merge (f := gSplitProofBank.proofNode gSplitProofLocal 8) (a := 10) (n := 10) (m := 6) splitLayer8Block10 splitLayer8Block20
  have splitLayer8Join0x26 : rangeCheck (gSplitProofBank.proofNode gSplitProofLocal 8) 0 26 = true := rangeCheck_merge (f := gSplitProofBank.proofNode gSplitProofLocal 8) (a := 0) (n := 10) (m := 16) splitLayer8Block0 splitLayer8Join10x16
  have splitGraph : ∀ k i, i < gSplitProofBank.count k → gSplitProofBank.deepNode gSplitProofLocal k i = true := by
    intro k
    match k with
    | 0 => exact fun i hi => False.elim (Nat.not_lt_zero i hi)
    | 1 => exact fun i hi => False.elim (Nat.not_lt_zero i hi)
    | 2 => exact fun i hi => False.elim (Nat.not_lt_zero i hi)
    | 3 => exact fun i hi => False.elim (Nat.not_lt_zero i hi)
    | 4 => exact fun i hi => False.elim (Nat.not_lt_zero i hi)
    | 5 => exact fun i hi => False.elim (Nat.not_lt_zero i hi)
    | 6 =>
      intro i hi
      rw [← OrbitBank.proofNode_eq]
      exact rangeCheck_iff.mp splitLayer6Block0 i (Nat.zero_le _) hi
    | 7 =>
      intro i hi
      rw [← OrbitBank.proofNode_eq]
      exact rangeCheck_iff.mp splitLayer7Join0x41 i (Nat.zero_le _) hi
    | 8 =>
      intro i hi
      rw [← OrbitBank.proofNode_eq]
      exact rangeCheck_iff.mp splitLayer8Join0x26 i (Nat.zero_le _) hi
    | 9 =>
      intro i hi
      rw [← OrbitBank.proofNode_eq]
      exact rangeCheck_iff.mp splitLayer9Block0 i (Nat.zero_le _) hi
    | _+10 => exact fun i hi => False.elim (Nat.not_lt_zero i hi)
  have rejectSplit : ¬build bopP uopP M60 9 gSplitProofStock.toFinset := OrbitBank.noDeepBuild (b := gSplitProofBank) (m := gSplitProofLocal) splitGeometry terminals splitGraph splitRoot
  have lastSymmetryJoin0x4 : rangeCheck (gLastProofBank.quickPerm) 0 4 = true := rangeCheck_merge (f := gLastProofBank.quickPerm) (a := 0) (n := 2) (m := 2) lastSymmetryBlock0 lastSymmetryBlock2
  have lastGeometry : gLastProofBank.valid := OrbitBank.quickPerm_valid (fun j hj => rangeCheck_iff.mp lastSymmetryJoin0x4 j (Nat.zero_le _) hj)
  have lastLayer7Join10x18 : rangeCheck (gLastProofBank.proofNode gLastProofLocal 7) 10 18 = true := rangeCheck_merge (f := gLastProofBank.proofNode gLastProofLocal 7) (a := 10) (n := 10) (m := 8) lastLayer7Block10 lastLayer7Block20
  have lastLayer7Join0x28 : rangeCheck (gLastProofBank.proofNode gLastProofLocal 7) 0 28 = true := rangeCheck_merge (f := gLastProofBank.proofNode gLastProofLocal 7) (a := 0) (n := 10) (m := 18) lastLayer7Block0 lastLayer7Join10x18
  have lastGraph : ∀ k i, i < gLastProofBank.count k → gLastProofBank.deepNode gLastProofLocal k i = true := by
    intro k
    match k with
    | 0 => exact fun i hi => False.elim (Nat.not_lt_zero i hi)
    | 1 => exact fun i hi => False.elim (Nat.not_lt_zero i hi)
    | 2 => exact fun i hi => False.elim (Nat.not_lt_zero i hi)
    | 3 => exact fun i hi => False.elim (Nat.not_lt_zero i hi)
    | 4 => exact fun i hi => False.elim (Nat.not_lt_zero i hi)
    | 5 =>
      intro i hi
      rw [← OrbitBank.proofNode_eq]
      exact rangeCheck_iff.mp lastLayer5Block0 i (Nat.zero_le _) hi
    | 6 =>
      intro i hi
      rw [← OrbitBank.proofNode_eq]
      exact rangeCheck_iff.mp lastLayer6Block0 i (Nat.zero_le _) hi
    | 7 =>
      intro i hi
      rw [← OrbitBank.proofNode_eq]
      exact rangeCheck_iff.mp lastLayer7Join0x28 i (Nat.zero_le _) hi
    | 8 =>
      intro i hi
      rw [← OrbitBank.proofNode_eq]
      exact rangeCheck_iff.mp lastLayer8Block0 i (Nat.zero_le _) hi
    | _+9 => exact fun i hi => False.elim (Nat.not_lt_zero i hi)
  have rejectLast : ¬build bopP uopP M60 8 gLastProofStock.toFinset := OrbitBank.noDeepBuild (b := gLastProofBank) (m := gLastProofLocal) lastGeometry terminals lastGraph lastRoot
  intro p hp
  simp only [lowerPanels,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact rejectBlank
  · exact rejectSquare
  · exact rejectSplit
  · exact rejectLast

end PEqualNP.Outside.V_meta_123686__k12

namespace PEqualNP.Outside.V_meta_123686__k12
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

theorem refute_core (C : Circuit) (hF : ∀ g ∈ C.gates, okGateN g) (hs : C.size ≤ 11)
    (hrep : PEqualNP.Represents.Represents (fun u v : Fin 5 => (10788037 : ℕ).testBit (5 * u.val + v.val)) C) : False := by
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
  exact root_panel_refuted certifiedPanelConclusion l hl_root hlive'

def wit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 3]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [2, 10]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [3, 4]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [11, 5]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [7, 12]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [10]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [6, 15]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [13, 16]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [12]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [18, 8]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [19, 14]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [17, 20]⟩], 21⟩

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
theorem wit_rep : PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 10788037 (5 * i.val + j.val)) wit := by
  unfold PEqualNP.Represents.Represents
  decide +kernel

theorem no_smaller : ¬ (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 10788037 (5 * i.val + j.val)) C) := by
  rintro ⟨C, hC, _, hs, hrep⟩
  exact PEqualNP.Outside.V_meta_123686__k12.refute_core C (fun g hg => ⟨(hC g hg).1, (hC g hg).2, by simp [PEqualNP.Outside.V_meta_123686__k12.NT]⟩) hs hrep

end PEqualNP.Outside.V_meta_123686__k12

theorem PEqualNP.Outside.V_meta_123686__k12 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 10788037 (5 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C →
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 10788037 (5 * i.val + j.val)) C →
  12 ≤ C.size) :=
  ⟨⟨PEqualNP.Outside.V_meta_123686__k12.wit, PEqualNP.Outside.V_meta_123686__k12.wit_basis, PEqualNP.Outside.V_meta_123686__k12.wit_back, PEqualNP.Outside.V_meta_123686__k12.wit_size, PEqualNP.Outside.V_meta_123686__k12.wit_rep⟩,
    fun C h1 h2 h3 => Nat.succ_le_of_lt (Nat.lt_of_not_le fun h => PEqualNP.Outside.V_meta_123686__k12.no_smaller ⟨C, h1, h2, h, h3⟩)⟩
