import PEqualNP.Defs
import PEqualNP.Defs.MetaComplexityLgpMono
import PEqualNP.Defs.NestedCoverCircuit
import PEqualNP.Defs.Represents

namespace PEqualNP.Outside.V_meta_125266__k13

/- The live-input restriction proof is adapted from rburgt's PR 137797 and the packed search from bose317's V_meta_124620__k12 under Apache 2.0. The submatrix choices, numerical checks, and circuit below are for this table. -/

theorem engine_credit_bose317_V_meta_124620_k12_Apache2 : True := trivial

def bigNat_0 : Nat := 0x7fffffffffffffff
def bigNat_1 : Nat := 0x8000000000000000
def bigNat_2 : Nat := Nat.lor (Nat.shiftLeft (0x3fffffffffffffff) 64) 0xffffffffffffffff
def bigNat_3 : Nat := Nat.lor (Nat.shiftLeft (0x3fffffffffffffff) 64) 0x8000000000000000
def bigNat_4 : Nat := Nat.lor (Nat.shiftLeft (0x20088000004217b) 64) 0x80000000000001ff
def bigNat_5 : Nat := Nat.lor (Nat.shiftLeft (0x40008010405200) 64) 0x3fffe00
def bigNat_6 : Nat := Nat.lor (Nat.shiftLeft (0x1110106e888400) 64) 0x1fc000000
def bigNat_7 : Nat := Nat.lor (Nat.shiftLeft (0x402036700110800) 64) 0xffe00000000
def bigNat_8 : Nat := Nat.lor (Nat.shiftLeft (0x84200000000000) 64) 0x3fff00000000000
def bigNat_9 : Nat := Nat.lor (Nat.shiftLeft (0x3928440881220084) 64) 0x7c00000000000000
def bigNat_10 : Nat := Nat.lor (Nat.shiftLeft (0x600190102000d28) 64) 0xfc00300000001e00
def bigNat_11 : Nat := Nat.lor (Nat.shiftLeft (0x400800000004) 64) 0xc01e1c00200f
def bigNat_12 : Nat := Nat.lor (Nat.shiftLeft (0x80b82222403a011) 64) 0x1f00000007c000
def bigNat_13 : Nat := Nat.lor (Nat.shiftLeft (0x842044403c0042) 64) 0x780000
def bigNat_14 : Nat := Nat.lor (Nat.shiftLeft (0x1030001009800000) 64) 0x6000e003800030
def bigNat_15 : Nat := Nat.lor (Nat.shiftLeft (0x2140048090405280) 64) 0x3800f01e00001c0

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

def P : ℕ := 63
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

def rows2P : List (Fin 6 × Fin 6) := [(0,1), (0,1), (0,1), (0,1), (0,4), (0,4), (0,5), (0,5), (0,5), (1,0), (1,0), (1,0), (1,0), (1,1), (1,2), (1,2), (1,2), (1,2), (1,2), (1,3), (1,3), (1,3), (1,3), (1,4), (1,4), (1,4), (2,1), (2,1), (2,1), (2,5), (2,5), (2,5), (2,5), (3,1), (3,1), (3,1), (3,1), (3,4), (3,4), (3,4), (3,5), (3,5), (3,5), (3,5), (4,0), (4,0), (4,1), (4,1), (4,2), (4,2), (4,2), (4,2), (4,2), (4,4), (4,4), (4,5), (4,5), (4,5), (5,0), (5,0), (5,0), (5,0), (5,0), (0,0), (0,2), (0,3), (5,1), (0,0), (0,2), (0,0), (0,3), (5,5), (0,0), (1,5), (2,0), (3,0), (1,5), (0,2), (1,5), (2,2), (3,2), (5,2), (0,3), (2,3), (3,3), (5,3), (1,5), (2,4), (5,4), (2,0), (2,2), (2,4), (1,5), (2,2), (2,3), (5,5), (3,0), (3,2), (3,3), (5,1), (2,4), (3,2), (3,3), (1,5), (3,0), (3,2), (5,5), (0,0), (2,0), (4,3), (5,1), (0,2), (2,2), (3,2), (4,3), (5,2), (2,4), (5,4), (1,5), (4,3), (5,5), (0,0), (3,0), (5,2), (5,4), (5,5)]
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
lemma hGOAL_eq : enc (rows2P.map (fun p => (2009737202 : ℕ).testBit (6 * p.1.val + p.2.val))) = M60 := by decide +kernel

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


theorem excludes_filter {k : ℕ} {av : List ℕ}
    (h : (av.sublists.filter (viable k)).all (fun l => !nopt k l) = true) :
    excludes k av = true := by
  unfold excludes
  apply List.all_eq_true.mpr
  intro l mem
  by_cases hv : viable k l = true
  · have h' := List.all_eq_true.mp h l (List.mem_filter.mpr ⟨mem,hv⟩)
    simp only [hv, Bool.not_true, Bool.false_or, h']
  · have h' : viable k l = false := by cases e : viable k l <;> simp_all
    simp [h']

structure Bank where
  keep : ℕ
  pos : ℕ
  neg : ℕ
  cost : ℕ
  av : List ℕ
def Bank.valid (b : Bank) : Prop :=
  b.pos < P ∧ P ≤ b.neg ∧ b.neg < 2*P ∧ b.av.Nodup ∧ excludes b.cost b.av = true
def Bank.fits (b : Bank) (k : ℕ) (l : List ℕ) : Bool :=
  let f := project b.keep b.pos b.neg
  (survivors f l).all (fun x => b.av.contains x) && Nat.ble k (b.cost + lost f l.toFinset)
theorem Bank.refute (b : Bank) (hb : b.valid) {k : ℕ} {l : List ℕ}
    (h : b.fits k l = true) (bad : live bopP uopP M60 k l.toFinset) : False := by
  obtain ⟨hp,hq,hr,nd,ex⟩ := hb
  obtain ⟨inc,le⟩ := Bool.and_eq_true_iff.mp h
  have sub : (survivors (project b.keep b.pos b.neg) l).toFinset ⊆ b.av.toFinset := by
    intro v hv
    exact List.mem_toFinset.mpr (List.contains_iff_mem.mp
      (List.all_eq_true.mp inc v (List.mem_toFinset.mp hv)))
  rw [survivors_pool] at sub
  obtain ⟨j,hj,hc⟩ := restrict_live (project_hom (keep := b.keep) hp hq hr) bad
  have hx := Nat.ble_eq.mp le
  exact excludes_sound nd ex (build_mono (build_sub sub hc) (by omega))
theorem bankAny {bs : List Bank} {k : ℕ} {l : List ℕ}
    (valid : ∀ b ∈ bs, b.valid) (h : bs.any (fun b => b.fits k l) = true)
    (bad : live bopP uopP M60 k l.toFinset) : False := by
  obtain ⟨b,hb,works⟩ := List.any_eq_true.mp h
  exact b.refute (valid b hb) works bad
def v0 : Bank := ⟨(Nat.lor (Nat.shiftLeft (0x1c3b533b2f838c04) 64) 0x7c0000fe1c000000),26,74,6,[(Nat.lor (Nat.shiftLeft (0x400800000004) 64) 0x3ffff1fffffffff), (Nat.lor (Nat.shiftLeft (0x1030001009800000) 64) 0xe000000000), (Nat.lor (Nat.shiftLeft (0x1828400801020004) 64) 0x7c00000000000000), (Nat.lor (Nat.shiftLeft (0x23d5bcd4fefcf7fb) 64) 0x83ffff01ffffffff), (Nat.lor (Nat.shiftLeft (0x27c4bdc5d27c7ffb) 64) 0xfc00000000000000)]⟩
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma valid0 : v0.valid := by
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
def v1 : Bank := ⟨(0),44,109,10,[]⟩
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma valid1 : v1.valid := by
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
def v2 : Bank := ⟨(0),37,88,11,[]⟩
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma valid2 : v2.valid := by
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
def v3 : Bank := ⟨(Nat.lor (Nat.shiftLeft (0x2b488c80904273b9) 64) 0xfc0000000007dfc0),6,63,6,[(Nat.lor (Nat.shiftLeft (0x40008010405200) 64) 0x7de00), (Nat.lor (Nat.shiftLeft (0x808800000022011) 64) 0x7c000), (Nat.lor (Nat.shiftLeft (0x16b77b7f6fbd8d6e) 64) 0xfc00000000001e00), (Nat.lor (Nat.shiftLeft (0x2140048090405280) 64) 0x3fffffffff821ff), (Nat.lor (Nat.shiftLeft (0x2908040080020080) 64) 0x7c00000000000000)]⟩
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma valid3 : v3.valid := by
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
def v4 : Bank := ⟨(Nat.lor (Nat.shiftLeft (0xc722e67459d200) 64) 0x39f0f01e07fc000),40,109,6,[(Nat.lor (Nat.shiftLeft (0x40008010405200) 64) 0x7fc000), (Nat.lor (Nat.shiftLeft (0x40008010405200) 64) 0x7fe0ffffff803fff), (Nat.lor (Nat.shiftLeft (0x3fbcfd198ba62dff) 64) 0x839f000000000000), (Nat.lor (Nat.shiftLeft (0x3fbdfd5defbeadff) 64) 0x80000001e0780000)]⟩
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma valid4 : v4.valid := by
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
def v5 : Bank := ⟨(Nat.lor (Nat.shiftLeft (0x3f3b9f33af83adb9) 64) 0xfc000fe1e00001f0),4,63,6,[(Nat.lor (Nat.shiftLeft (0x1110102e808400) 64) 0x1e0000000), (Nat.lor (Nat.shiftLeft (0x6c479cd527c5f6e) 64) 0xfc00000000000000), (Nat.lor (Nat.shiftLeft (0x1030001009800000) 64) 0x3fff0fe1ffffe3f), (Nat.lor (Nat.shiftLeft (0x2100040080000080) 64) 0xf01e00001c0), (Nat.lor (Nat.shiftLeft (0x3928040081020080) 64) 0x7c00000000000000)]⟩
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma valid5 : v5.valid := by
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
def v6 : Bank := ⟨(Nat.lor (Nat.shiftLeft (0x1620090101000928) 64) 0xfc0000e000000030),4,63,3,[(Nat.lor (Nat.shiftLeft (0x1020000001000000) 64) 0x7c00000000000000), (Nat.lor (Nat.shiftLeft (0x2fdffffffeffffff) 64) 0xfc00000000000000)]⟩
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma valid6 : v6.valid := by
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
def v7 : Bank := ⟨(Nat.lor (Nat.shiftLeft (0xc622e610515200) 64) 0x39fcf1e007fe000),40,73,6,[(Nat.lor (Nat.shiftLeft (0x2022200010000) 64) 0x1f00000007c000), (Nat.lor (Nat.shiftLeft (0x84200000000000) 64) 0x39fc01e00002000), (Nat.lor (Nat.shiftLeft (0x84204400100000) 64) 0x780000), (Nat.lor (Nat.shiftLeft (0x3f79dd99ffeeffff) 64) 0x80000000007fe000), (Nat.lor (Nat.shiftLeft (0x3f79dd99ffeeffff) 64) 0xffe03fe1ff801fff)]⟩
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma valid7 : v7.valid := by
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
def v8 : Bank := ⟨(0),4,87,12,[]⟩
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma valid8 : v8.valid := by
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
def v9 : Bank := ⟨(Nat.lor (Nat.shiftLeft (0x60049090000092c) 64) 0xfc00001e0000000f),0,63,3,[(Nat.lor (Nat.shiftLeft (0x400800000004) 64) 0x7c00000000000000), (Nat.lor (Nat.shiftLeft (0x3fffbff7fffffffb) 64) 0xfc00000000000000)]⟩
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma valid9 : v9.valid := by
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
def v10 : Bank := ⟨(Nat.lor (Nat.shiftLeft (0xd722f67cd9d200) 64) 0x3ff0fe1e3ffc000),29,109,7,[(Nat.lor (Nat.shiftLeft (0x10001008800000) 64) 0x6000e003800000), (Nat.lor (Nat.shiftLeft (0x1100106c888000) 64) 0x7c00f01ffc003fff), (Nat.lor (Nat.shiftLeft (0x40008010405200) 64) 0x3ffc000), (Nat.lor (Nat.shiftLeft (0x40008010405200) 64) 0x7f80ff1ffc003fff), (Nat.lor (Nat.shiftLeft (0x3facfd0983262dff) 64) 0x83ff000000000000), (Nat.lor (Nat.shiftLeft (0x3fecfdcdd37e7fff) 64) 0x8000000003ffc000)]⟩
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma valid10 : v10.valid := by
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
def v11 : Bank := ⟨(Nat.lor (Nat.shiftLeft (0x1620090101000928) 64) 0xfc0000e000000030),4,75,3,[(Nat.lor (Nat.shiftLeft (0x1020000001000000) 64) 0x3ffffffffffffff), (Nat.lor (Nat.shiftLeft (0x1020000001000000) 64) 0x7c00000000000000), (Nat.lor (Nat.shiftLeft (0x3fffffffffffffff) 64) 0xfc00000000000000)]⟩
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma valid11 : v11.valid := by
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
def v12 : Bank := ⟨(0),26,109,9,[]⟩
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma valid12 : v12.valid := by
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
def v13 : Bank := ⟨(Nat.lor (Nat.shiftLeft (0x294a86a290437291) 64) 0xf000007c1c0),6,64,5,[(Nat.lor (Nat.shiftLeft (0x2140048090405280) 64) 0x7ffffffffff83fff), (Nat.lor (Nat.shiftLeft (0x2908040080020080) 64) 0x0), (Nat.lor (Nat.shiftLeft (0x3fbfff7fefbfadff) 64) 0xfffffffffff83fff)]⟩
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma valid13 : v13.valid := by
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
def v14 : Bank := ⟨(Nat.lor (Nat.shiftLeft (0xc622e610515200) 64) 0x39f0f00007fc000),14,73,6,[(Nat.lor (Nat.shiftLeft (0x84204400100000) 64) 0x780000), (Nat.lor (Nat.shiftLeft (0x3f79dd99ffeeffff) 64) 0x83800f0000000000), (Nat.lor (Nat.shiftLeft (0x3f79dd99ffeeffff) 64) 0xfc60f0ffffffffff), (Nat.lor (Nat.shiftLeft (0x3ffdfd99ffeeffff) 64) 0xfffff0ffffffffff)]⟩
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma valid14 : v14.valid := by
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
def v15 : Bank := ⟨(Nat.lor (Nat.shiftLeft (0x27000d01800009a8) 64) 0xfc000f00000001c0),6,63,3,[(Nat.lor (Nat.shiftLeft (0x1efffbff7fffff7f) 64) 0xfc00000000000000), (Nat.lor (Nat.shiftLeft (0x2100040080000080) 64) 0x7c00000000000000)]⟩
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma valid15 : v15.valid := by
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
def v16 : Bank := ⟨(Nat.lor (Nat.shiftLeft (0xc622e610515200) 64) 0x39f0f00007fc000),14,73,6,[(Nat.lor (Nat.shiftLeft (0x84200000000000) 64) 0x39f000000000000), (Nat.lor (Nat.shiftLeft (0x3f79dd99ffeeffff) 64) 0x83800f0000000000), (Nat.lor (Nat.shiftLeft (0x3f79dd99ffeeffff) 64) 0xfc60f0ffffffffff), (Nat.lor (Nat.shiftLeft (0x3ffdfdddfffeffff) 64) 0x83800f0000780000)]⟩
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma valid16 : v16.valid := by
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
def v17 : Bank := ⟨(Nat.lor (Nat.shiftLeft (0x1c3b533b2f838c04) 64) 0x7c0000fe1c000000),58,88,6,[(Nat.lor (Nat.shiftLeft (0x400800000004) 64) 0x1e1c000000), (Nat.lor (Nat.shiftLeft (0x400110102000c00) 64) 0x7fffff01e3ffffff), (Nat.lor (Nat.shiftLeft (0x41111112e808c00) 64) 0x7fffff01ffffffff), (Nat.lor (Nat.shiftLeft (0x33f4acd4d9fc73fb) 64) 0x800000e000000000), (Nat.lor (Nat.shiftLeft (0x3bececccd17e73ff) 64) 0xffffff01e3ffffff)]⟩
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma valid17 : v17.valid := by
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
def v18 : Bank := ⟨(0),9,87,10,[]⟩
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma valid18 : v18.valid := by
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
def v19 : Bank := ⟨(Nat.lor (Nat.shiftLeft (0x640098110405b28) 64) 0x80000f0000001fc0),9,73,3,[(Nat.lor (Nat.shiftLeft (0x39fff6fefffff6d7) 64) 0xf00000001c0), (Nat.lor (Nat.shiftLeft (0x39fff6fefffff6d7) 64) 0x7ffff0fffffffe3f), (Nat.lor (Nat.shiftLeft (0x3fffffffffffffff) 64) 0xfffff0fffffffe3f)]⟩
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma valid19 : v19.valid := by
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
def v20 : Bank := ⟨(Nat.lor (Nat.shiftLeft (0x4000c410545242) 64) 0xf00007801c0),6,65,3,[(Nat.lor (Nat.shiftLeft (0x40008010405200) 64) 0x780000), (Nat.lor (Nat.shiftLeft (0x40008010405200) 64) 0x7fffffffff87ffff), (Nat.lor (Nat.shiftLeft (0x3fffffffffffffff) 64) 0x8000000000780000)]⟩
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma valid20 : v20.valid := by
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
def v21 : Bank := ⟨(Nat.lor (Nat.shiftLeft (0xd722f67cd9d200) 64) 0x3ff0fe1e3ffc000),14,73,8,[(Nat.lor (Nat.shiftLeft (0x10001008800000) 64) 0x6000e003800000), (Nat.lor (Nat.shiftLeft (0x1100106c888000) 64) 0x1e0000000), (Nat.lor (Nat.shiftLeft (0x84200000000000) 64) 0x3ff000000000000), (Nat.lor (Nat.shiftLeft (0x84204440180000) 64) 0x780000), (Nat.lor (Nat.shiftLeft (0x3f68dd8993667fff) 64) 0x83800f01e0000000), (Nat.lor (Nat.shiftLeft (0x3f68dd8993667fff) 64) 0xfc00f01e1fffffff)]⟩
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma valid21 : v21.valid := by
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
def v22 : Bank := ⟨(Nat.lor (Nat.shiftLeft (0x50009018c05200) 64) 0xfe1e38001f0),37,87,4,[(Nat.lor (Nat.shiftLeft (0x40008010405200) 64) 0x3800000), (Nat.lor (Nat.shiftLeft (0x40008010405200) 64) 0xf01e38001c0), (Nat.lor (Nat.shiftLeft (0x3fbfff7fefbfadff) 64) 0x80000001e0000000), (Nat.lor (Nat.shiftLeft (0x3fbfff7fefbfadff) 64) 0xfffff0fe1ffffe3f)]⟩
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma valid22 : v22.valid := by
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
def v23 : Bank := ⟨(Nat.lor (Nat.shiftLeft (0xd7a2f67cddf253) 64) 0x3ff0fe1e3ffc1f0),19,65,7,[(Nat.lor (Nat.shiftLeft (0x10001008800000) 64) 0x6000e003800030), (Nat.lor (Nat.shiftLeft (0x40008010405200) 64) 0x3800f01e00001c0), (Nat.lor (Nat.shiftLeft (0x40008010405200) 64) 0x7c00f01e1ffffe0f), (Nat.lor (Nat.shiftLeft (0x5100907cc8d200) 64) 0x3800f01e00001c0), (Nat.lor (Nat.shiftLeft (0x84200000000000) 64) 0x3ff000000000000), (Nat.lor (Nat.shiftLeft (0x3fac7d4dc33e0dee) 64) 0xfc00f01e1c783e0f)]⟩
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma valid23 : v23.valid := by
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
def v24 : Bank := ⟨(Nat.lor (Nat.shiftLeft (0x3f6a8fa391437bb9) 64) 0xfc000fe00387dff0),4,88,6,[(Nat.lor (Nat.shiftLeft (0x10f570dc7ffcd646) 64) 0x3fff0fffffffe3f), (Nat.lor (Nat.shiftLeft (0x16f579dd7ffcdf6e) 64) 0xfffff0fffffffe3f), (Nat.lor (Nat.shiftLeft (0x2140048090405280) 64) 0xf00000001c0), (Nat.lor (Nat.shiftLeft (0x39bd745cefbe84c6) 64) 0x7c00000000000000)]⟩
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma valid24 : v24.valid := by
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
def v25 : Bank := ⟨(0),19,109,10,[]⟩
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma valid25 : v25.valid := by
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
def v26 : Bank := ⟨(0),6,87,10,[]⟩
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma valid26 : v26.valid := by
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
def v27 : Bank := ⟨(Nat.lor (Nat.shiftLeft (0xc4208010405200) 64) 0x380000000780000),19,109,3,[(Nat.lor (Nat.shiftLeft (0x40008010405200) 64) 0x380000000000000), (Nat.lor (Nat.shiftLeft (0x40008010405200) 64) 0x7c7fffffffffffff), (Nat.lor (Nat.shiftLeft (0x3fbfff7fefbfadff) 64) 0xfc7fffffffffffff)]⟩
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma valid27 : v27.valid := by
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
def v28 : Bank := ⟨(Nat.lor (Nat.shiftLeft (0x3f6a8fa391437bb9) 64) 0xfc000fe00387dff0),4,63,7,[(Nat.lor (Nat.shiftLeft (0x40008010405200) 64) 0x387de00), (Nat.lor (Nat.shiftLeft (0x1020000001000000) 64) 0x3fff0fffff8203f), (Nat.lor (Nat.shiftLeft (0x2140048090405280) 64) 0xf00000001c0), (Nat.lor (Nat.shiftLeft (0x27d57dddfefcdfee) 64) 0xfc000f0000001fc0), (Nat.lor (Nat.shiftLeft (0x3928040081020080) 64) 0x7c00000000000000)]⟩
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma valid28 : v28.valid := by
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
def v29 : Bank := ⟨(Nat.lor (Nat.shiftLeft (0x3f6a8fa391437bb9) 64) 0xfc000fe00387dff0),4,63,7,[(Nat.lor (Nat.shiftLeft (0x40008010405200) 64) 0x387de00), (Nat.lor (Nat.shiftLeft (0x6d579dd7efcdf6e) 64) 0xfc0000000387de00), (Nat.lor (Nat.shiftLeft (0x1020000001000000) 64) 0x3fff0fffff8203f), (Nat.lor (Nat.shiftLeft (0x2140048090405280) 64) 0xf00000001c0), (Nat.lor (Nat.shiftLeft (0x3928040081020080) 64) 0x7c00000000000000)]⟩
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma valid29 : v29.valid := by
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
def v30 : Bank := ⟨(Nat.lor (Nat.shiftLeft (0x5382b23cc1f211) 64) 0xfe1e387c1f0),4,64,6,[(Nat.lor (Nat.shiftLeft (0x1100102c808000) 64) 0x1e0000000), (Nat.lor (Nat.shiftLeft (0x40008010405200) 64) 0x387c000), (Nat.lor (Nat.shiftLeft (0x40008010405200) 64) 0xf01e00001c0), (Nat.lor (Nat.shiftLeft (0x50009018c05200) 64) 0x7ffffffffff83fff)]⟩
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma valid30 : v30.valid := by
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
def v31 : Bank := ⟨(Nat.lor (Nat.shiftLeft (0x5382b23cc1f211) 64) 0xfe1e387c1f0),4,87,5,[(Nat.lor (Nat.shiftLeft (0x40008010405200) 64) 0x387c000), (Nat.lor (Nat.shiftLeft (0x40008010405200) 64) 0xf01e00001c0), (Nat.lor (Nat.shiftLeft (0x3ffd7dddfffedfee) 64) 0x80000f01e00001c0), (Nat.lor (Nat.shiftLeft (0x3ffd7dddfffedfee) 64) 0xfffffffffff83fff)]⟩
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma valid31 : v31.valid := by
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
def v32 : Bank := ⟨(Nat.lor (Nat.shiftLeft (0x1e2acb2b0103293d) 64) 0xfc0000fe0000003f),58,81,5,[(Nat.lor (Nat.shiftLeft (0x400800000004) 64) 0x1e0000000f), (Nat.lor (Nat.shiftLeft (0x600090100000928) 64) 0xffffff01ffffffc0), (Nat.lor (Nat.shiftLeft (0x2fdffffffeffffff) 64) 0xffffff1fffffffcf), (Nat.lor (Nat.shiftLeft (0x39fd74dcfffed6c6) 64) 0x7fffff01ffffffc0)]⟩
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma valid32 : v32.valid := by
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
def v33 : Bank := ⟨(Nat.lor (Nat.shiftLeft (0xd7a2f67cddf253) 64) 0x3ff0fe1e3ffc1f0),53,109,7,[(Nat.lor (Nat.shiftLeft (0x10001008800000) 64) 0x7c60f0fe1f803e3f), (Nat.lor (Nat.shiftLeft (0x1100106c888000) 64) 0x1e0000000), (Nat.lor (Nat.shiftLeft (0x40008010405200) 64) 0x3ffc000), (Nat.lor (Nat.shiftLeft (0x40008010405200) 64) 0x3800f01e00001c0), (Nat.lor (Nat.shiftLeft (0x3fac7d4dc33e0dee) 64) 0x8000000000780000), (Nat.lor (Nat.shiftLeft (0x3fec7d8993625fac) 64) 0xffffff1ffc003fcf)]⟩
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma valid33 : v33.valid := by
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
def v34 : Bank := ⟨(Nat.lor (Nat.shiftLeft (0x1eaeab670137297b) 64) 0xfc7f30e000000030),4,75,6,[(Nat.lor (Nat.shiftLeft (0x84200000000000) 64) 0x7f300000000000), (Nat.lor (Nat.shiftLeft (0x1020000001000000) 64) 0x3e0cfffffffffff), (Nat.lor (Nat.shiftLeft (0x10a4204401340042) 64) 0x3e0cfffffffffff), (Nat.lor (Nat.shiftLeft (0x1828000001220000) 64) 0x7c00000000000000), (Nat.lor (Nat.shiftLeft (0x27515d99fec8dfac) 64) 0xfc00300000000000)]⟩
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma valid34 : v34.valid := by
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
def v35 : Bank := ⟨(Nat.lor (Nat.shiftLeft (0x3f6a8fa391437bb9) 64) 0xfc000fe00387dff0),14,73,6,[(Nat.lor (Nat.shiftLeft (0x10f570dc7ffcd646) 64) 0x3fff0fffffffe3f), (Nat.lor (Nat.shiftLeft (0x21d574dcfefcd6c6) 64) 0xf00000001c0), (Nat.lor (Nat.shiftLeft (0x27d57dddfefcdfee) 64) 0xfc000f0000001fc0), (Nat.lor (Nat.shiftLeft (0x3928040081020080) 64) 0x7c00000000000000)]⟩
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma valid35 : v35.valid := by
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
def v36 : Bank := ⟨(Nat.lor (Nat.shiftLeft (0xd5a0907cccf253) 64) 0x3ff0001e3ffc1f0),53,87,7,[(Nat.lor (Nat.shiftLeft (0x40008010405200) 64) 0x3ffc000), (Nat.lor (Nat.shiftLeft (0x40008010405200) 64) 0x3800001e00001c0), (Nat.lor (Nat.shiftLeft (0x84200000000000) 64) 0x7ffffffe1c003e0f), (Nat.lor (Nat.shiftLeft (0x842000400c0042) 64) 0x780000), (Nat.lor (Nat.shiftLeft (0x3f3b5f7fefbb8dac) 64) 0x80000001e0000000), (Nat.lor (Nat.shiftLeft (0x3f7a5fff9bf35fac) 64) 0xfc60fffe1ffffe3f)]⟩
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma valid36 : v36.valid := by
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
def v37 : Bank := ⟨(Nat.lor (Nat.shiftLeft (0x5180907cccf253) 64) 0x1e3ffc1f0),14,87,6,[(Nat.lor (Nat.shiftLeft (0x40008010405200) 64) 0x1e00001c0), (Nat.lor (Nat.shiftLeft (0x40008010405200) 64) 0x7ffffffe1ffffe0f), (Nat.lor (Nat.shiftLeft (0x3fbf7f7fefbf8dee) 64) 0x80000001e0780000), (Nat.lor (Nat.shiftLeft (0x3ffe7fff9bf35fac) 64) 0xfffffffe1ffffe3f)]⟩
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma valid37 : v37.valid := by
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
def v38 : Bank := ⟨(Nat.lor (Nat.shiftLeft (0x3f6a8fa391437bb9) 64) 0xfc000fe00387dff0),37,73,6,[(Nat.lor (Nat.shiftLeft (0x600090100000928) 64) 0xfc00000000001e00), (Nat.lor (Nat.shiftLeft (0x10f570dc7ffcd646) 64) 0x3fff0fffffffe3f), (Nat.lor (Nat.shiftLeft (0x21d574dcfefcd6c6) 64) 0xf00000001c0), (Nat.lor (Nat.shiftLeft (0x2f0a8f23800329b9) 64) 0xfc000f00000001c0), (Nat.lor (Nat.shiftLeft (0x3928040081020080) 64) 0x7c00000000000000)]⟩
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma valid38 : v38.valid := by
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
def v39 : Bank := ⟨(Nat.lor (Nat.shiftLeft (0x3d6a07a391435a80) 64) 0x7c000fe00387de00),58,75,6,[(Nat.lor (Nat.shiftLeft (0x6d5f9dd7efcff7f) 64) 0xfffff01fffffffff), (Nat.lor (Nat.shiftLeft (0x1060008011405200) 64) 0xe00387de00), (Nat.lor (Nat.shiftLeft (0x2140048090405280) 64) 0xf0000000000), (Nat.lor (Nat.shiftLeft (0x3928040081020080) 64) 0x7ffff01ffc7821ff)]⟩
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma valid39 : v39.valid := by
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
def v40 : Bank := ⟨(Nat.lor (Nat.shiftLeft (0x4282a210417211) 64) 0xf000007c1c0),40,80,3,[(Nat.lor (Nat.shiftLeft (0x40008010405200) 64) 0x7c000), (Nat.lor (Nat.shiftLeft (0x40008010405200) 64) 0x7ffffffffff83fff), (Nat.lor (Nat.shiftLeft (0x3fffffffffffffff) 64) 0x800000000007c000)]⟩
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma valid40 : v40.valid := by
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
def v41 : Bank := ⟨(Nat.lor (Nat.shiftLeft (0x39688480916672d3) 64) 0x3ffc1f0),6,88,6,[(Nat.lor (Nat.shiftLeft (0x40008010405200) 64) 0x3ffc000), (Nat.lor (Nat.shiftLeft (0x16f77bff7fd9df2c) 64) 0x8000000003ffc030), (Nat.lor (Nat.shiftLeft (0x2140048090405280) 64) 0x7ffffffffc003fcf), (Nat.lor (Nat.shiftLeft (0x3fbf7f7fefbf8dee) 64) 0x8000000000780000)]⟩
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma valid41 : v41.valid := by
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
def v42 : Bank := ⟨(Nat.lor (Nat.shiftLeft (0x4382a23441f211) 64) 0x39f0f01e007c1c0),29,64,5,[(Nat.lor (Nat.shiftLeft (0x40008010405200) 64) 0x7c000), (Nat.lor (Nat.shiftLeft (0x40008010405200) 64) 0x7fe0fffffff83fff), (Nat.lor (Nat.shiftLeft (0x4100803440d200) 64) 0x7fe0fffffff83fff), (Nat.lor (Nat.shiftLeft (0x4100803440d200) 64) 0x7ffffffffff83fff)]⟩
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma valid42 : v42.valid := by
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
def v43 : Bank := ⟨(Nat.lor (Nat.shiftLeft (0x1e3bdb3b2f83ad3d) 64) 0xfc0000fe1c00003f),0,63,5,[(Nat.lor (Nat.shiftLeft (0x1030001009800000) 64) 0xe000000030), (Nat.lor (Nat.shiftLeft (0x1030401809800004) 64) 0x3ffffffffffffff), (Nat.lor (Nat.shiftLeft (0x1828400801020004) 64) 0x7c00000000000000), (Nat.lor (Nat.shiftLeft (0x27d53dd5fefcdfea) 64) 0xfc0000001c000000)]⟩
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma valid43 : v43.valid := by
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
def v44 : Bank := ⟨(Nat.lor (Nat.shiftLeft (0x2f4a8fa390437bb9) 64) 0xfc000f000007dfc0),6,63,6,[(Nat.lor (Nat.shiftLeft (0x40008010405200) 64) 0x7de00), (Nat.lor (Nat.shiftLeft (0x16b5795d6fbc8d6e) 64) 0xfc00000000001e00), (Nat.lor (Nat.shiftLeft (0x1ebffb7f6fbfad7f) 64) 0xfc0000000007de00), (Nat.lor (Nat.shiftLeft (0x2140048090405280) 64) 0x3fffffffff821ff), (Nat.lor (Nat.shiftLeft (0x2908040080020080) 64) 0x7c00000000000000)]⟩
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma valid44 : v44.valid := by
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
def v45 : Bank := ⟨(Nat.lor (Nat.shiftLeft (0x33701c909bc057a8) 64) 0xfc000001e3801ff0),4,63,7,[(Nat.lor (Nat.shiftLeft (0x1010100a800400) 64) 0x1e0000000), (Nat.lor (Nat.shiftLeft (0x40008010405200) 64) 0x3801e00), (Nat.lor (Nat.shiftLeft (0xe8feb6f643fa97f) 64) 0x83fffffe1c7fe1ff), (Nat.lor (Nat.shiftLeft (0xe8ffb6f663fad7f) 64) 0xfc00000000001e00), (Nat.lor (Nat.shiftLeft (0x1030001009800000) 64) 0x3fffffe1fffe03f), (Nat.lor (Nat.shiftLeft (0x2140048090405280) 64) 0x1e00001c0), (Nat.lor (Nat.shiftLeft (0x3120040081000080) 64) 0x7c00000000000000)]⟩
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma valid45 : v45.valid := by
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
def v46 : Bank := ⟨(Nat.lor (Nat.shiftLeft (0x3560058191405a80) 64) 0x7c000fe003801e00),9,73,6,[(Nat.lor (Nat.shiftLeft (0x400010100000800) 64) 0x7ffff01ffc7fffff), (Nat.lor (Nat.shiftLeft (0xadffafe7efff77f) 64) 0x83fff01fffffffff), (Nat.lor (Nat.shiftLeft (0x2bdffefefefff7ff) 64) 0x80000f0000000000), (Nat.lor (Nat.shiftLeft (0x3120040081000080) 64) 0x7c00000000000000)]⟩
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma valid46 : v46.valid := by
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
def v47 : Bank := ⟨(Nat.lor (Nat.shiftLeft (0x50009018c05200) 64) 0xfe1e38001f0),4,73,4,[(Nat.lor (Nat.shiftLeft (0x10001008800000) 64) 0x1e0000000), (Nat.lor (Nat.shiftLeft (0x3fefffeff77fffff) 64) 0x8000000003800000), (Nat.lor (Nat.shiftLeft (0x3fefffeff77fffff) 64) 0x80000f01e00001c0)]⟩
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma valid47 : v47.valid := by
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
def v48 : Bank := ⟨(Nat.lor (Nat.shiftLeft (0x27404d8990405bac) 64) 0xfc000f1e00003fcf),58,71,5,[(Nat.lor (Nat.shiftLeft (0x40008010405200) 64) 0x3e00), (Nat.lor (Nat.shiftLeft (0x600090100000928) 64) 0xfffff0e1ffffde30), (Nat.lor (Nat.shiftLeft (0x39bff67eefbfa4d7) 64) 0x7ffff0e1ffffc030), (Nat.lor (Nat.shiftLeft (0x39ffb6f6fffff6d3) 64) 0xf00000001c0), (Nat.lor (Nat.shiftLeft (0x39fff6fefffff6d7) 64) 0x7ffff0fffffffe3f)]⟩
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma valid48 : v48.valid := by
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
def v49 : Bank := ⟨(Nat.lor (Nat.shiftLeft (0xc6a2e610557253) 64) 0x39f0f00007fc1c0),6,64,5,[(Nat.lor (Nat.shiftLeft (0x40008010405200) 64) 0x7fc000), (Nat.lor (Nat.shiftLeft (0x40008010405200) 64) 0x7fe0ffffff803fff), (Nat.lor (Nat.shiftLeft (0x84204400140042) 64) 0x39f000000780000), (Nat.lor (Nat.shiftLeft (0x3f3bdf3befabadbd) 64) 0x801f00000007c000)]⟩
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma valid49 : v49.valid := by
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
def v50 : Bank := ⟨(Nat.lor (Nat.shiftLeft (0xc7a2e6745df253) 64) 0x39f0f01e07fc1c0),29,64,6,[(Nat.lor (Nat.shiftLeft (0x40008010405200) 64) 0x7fc000), (Nat.lor (Nat.shiftLeft (0x40008010405200) 64) 0x7fe0ffffff803fff), (Nat.lor (Nat.shiftLeft (0x852044641c8042) 64) 0x7c60f0fffff83e3f), (Nat.lor (Nat.shiftLeft (0xc4208010405200) 64) 0x7fffffffff803fff)]⟩
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma valid50 : v50.valid := by
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
def v51 : Bank := ⟨(Nat.lor (Nat.shiftLeft (0x97a2766c9da053) 64) 0x7fc0fe1c00003f),53,64,5,[(Nat.lor (Nat.shiftLeft (0x10001008800000) 64) 0x7fe03fe1e3fffff0), (Nat.lor (Nat.shiftLeft (0x1100106c888000) 64) 0xc01e1c00000f), (Nat.lor (Nat.shiftLeft (0x84200000000000) 64) 0x7fffff01e3ffffc0), (Nat.lor (Nat.shiftLeft (0x842044401c0042) 64) 0x0), (Nat.lor (Nat.shiftLeft (0x3f6bdfabb763ffbd) 64) 0x801f000000000000)]⟩
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma valid51 : v51.valid := by
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
def v52 : Bank := ⟨(Nat.lor (Nat.shiftLeft (0x5382b23cc1f211) 64) 0xfe1e387c1f0),40,64,5,[(Nat.lor (Nat.shiftLeft (0x10001008800000) 64) 0xe003800030), (Nat.lor (Nat.shiftLeft (0x40008010405200) 64) 0x387c000), (Nat.lor (Nat.shiftLeft (0x5100903cc0d200) 64) 0x7fffff1ffc783fcf), (Nat.lor (Nat.shiftLeft (0x3fafff6fe73fadff) 64) 0x800000000007c000)]⟩
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma valid52 : v52.valid := by
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
def v53 : Bank := ⟨(Nat.lor (Nat.shiftLeft (0x2d4a07a390435a80) 64) 0x7c000f000007de00),9,73,6,[(Nat.lor (Nat.shiftLeft (0x80a022200030000) 64) 0x7c000), (Nat.lor (Nat.shiftLeft (0x12f5f8dc7ffcf77f) 64) 0x83fff0ffffffffff), (Nat.lor (Nat.shiftLeft (0x2908040080020080) 64) 0x7c00000000000000), (Nat.lor (Nat.shiftLeft (0x2d08050180020880) 64) 0x7ffff0fffff83fff), (Nat.lor (Nat.shiftLeft (0x33f5fcdcfffcf7ff) 64) 0x80000f0000000000)]⟩
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma valid53 : v53.valid := by
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
def v54 : Bank := ⟨(Nat.lor (Nat.shiftLeft (0x27400d8190405ba8) 64) 0xfc000f0000001fc0),6,63,5,[(Nat.lor (Nat.shiftLeft (0x40008010405200) 64) 0x1e00), (Nat.lor (Nat.shiftLeft (0x1ebffb7f6fbfad7f) 64) 0xfc00000000001e00), (Nat.lor (Nat.shiftLeft (0x1efffbff7fffff7f) 64) 0x83ffffffffffffff), (Nat.lor (Nat.shiftLeft (0x2140048090405280) 64) 0x3ffffffffffe1ff)]⟩
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma valid54 : v54.valid := by
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
def v55 : Bank := ⟨(Nat.lor (Nat.shiftLeft (0x27400d8190405ba8) 64) 0xfc000f0000001fc0),6,63,5,[(Nat.lor (Nat.shiftLeft (0x1ebffb7f6fbfad7f) 64) 0xfc00000000001e00), (Nat.lor (Nat.shiftLeft (0x2100040080000080) 64) 0x7c00000000000000), (Nat.lor (Nat.shiftLeft (0x2140048090405280) 64) 0x3ffffffffffe1ff), (Nat.lor (Nat.shiftLeft (0x3fbfff7fefbfadff) 64) 0xffffffffffffe1ff)]⟩
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma valid55 : v55.valid := by
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
def v56 : Bank := ⟨(Nat.lor (Nat.shiftLeft (0x65019911ac05f28) 64) 0x80000fe1e3801ff0),40,74,5,[(Nat.lor (Nat.shiftLeft (0x10001008800000) 64) 0xe003800030), (Nat.lor (Nat.shiftLeft (0x40008010405200) 64) 0x3801e00), (Nat.lor (Nat.shiftLeft (0x40008010405200) 64) 0x7fffff1ffc7fe1cf), (Nat.lor (Nat.shiftLeft (0x3fbfff7fefbfadff) 64) 0x80000001e0001e00)]⟩
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma valid56 : v56.valid := by
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
def v57 : Bank := ⟨(Nat.lor (Nat.shiftLeft (0x163059190b800d2c) 64) 0xfc0000fe1c00003f),4,87,5,[(Nat.lor (Nat.shiftLeft (0x400800000004) 64) 0x1e1c00000f), (Nat.lor (Nat.shiftLeft (0x600190102000d28) 64) 0xfc00000000000000), (Nat.lor (Nat.shiftLeft (0x1020400801000004) 64) 0x7c00000000000000), (Nat.lor (Nat.shiftLeft (0x29dfb6f6fefff6d3) 64) 0x1c000000), (Nat.lor (Nat.shiftLeft (0x39ffe6fefdfff2d7) 64) 0x7fffffe1e3fffff0)]⟩
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma valid57 : v57.valid := by
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
def v58 : Bank := ⟨(Nat.lor (Nat.shiftLeft (0x39ee26e691735280) 64) 0x3ff0fe003ffc000),19,88,7,[(Nat.lor (Nat.shiftLeft (0x84200000000000) 64) 0x3ff000000000000), (Nat.lor (Nat.shiftLeft (0x1671d9997fccff7f) 64) 0xfc60f0ffffffffff), (Nat.lor (Nat.shiftLeft (0x16f5f9dd7ffcff7f) 64) 0xfc60f0ffffffffff), (Nat.lor (Nat.shiftLeft (0x2140048090405280) 64) 0x3800f0000000000), (Nat.lor (Nat.shiftLeft (0x3f39dd19efaeadff) 64) 0x8000000000000000)]⟩
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma valid58 : v58.valid := by
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
def v59 : Bank := ⟨(Nat.lor (Nat.shiftLeft (0x5000d458dc5242) 64) 0xfe1e3f801f0),40,65,5,[(Nat.lor (Nat.shiftLeft (0x10001008800000) 64) 0xe003800030), (Nat.lor (Nat.shiftLeft (0x40008010405200) 64) 0x3f80000), (Nat.lor (Nat.shiftLeft (0x40008010405200) 64) 0x7fffff1ffc07ffcf), (Nat.lor (Nat.shiftLeft (0x3fbfff7fefbfadff) 64) 0x80000001e0780000)]⟩
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma valid59 : v59.valid := by
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
def v60 : Bank := ⟨(Nat.lor (Nat.shiftLeft (0x37600d8191405ba8) 64) 0xfc000fe003801ff0),4,75,5,[(Nat.lor (Nat.shiftLeft (0xe9ffb7f6ebfad7f) 64) 0xfc00000000001e00), (Nat.lor (Nat.shiftLeft (0x1060008011405200) 64) 0x3fff0fffffffe3f), (Nat.lor (Nat.shiftLeft (0x2140048090405280) 64) 0xf00000001c0), (Nat.lor (Nat.shiftLeft (0x3120040081000080) 64) 0x7c00000000000000), (Nat.lor (Nat.shiftLeft (0x3160048091405280) 64) 0x7c00000003801e00)]⟩
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma valid60 : v60.valid := by
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
def v61 : Bank := ⟨(Nat.lor (Nat.shiftLeft (0x2f4a8fa390437bb9) 64) 0xfc000f000007dfc0),6,63,5,[(Nat.lor (Nat.shiftLeft (0x40008010405200) 64) 0x7de00), (Nat.lor (Nat.shiftLeft (0x16b5795d6fbc8d6e) 64) 0xfc00000000001e00), (Nat.lor (Nat.shiftLeft (0x2140048090405280) 64) 0x3fffffffff821ff), (Nat.lor (Nat.shiftLeft (0x290a862280032091) 64) 0x7c0000000007c000), (Nat.lor (Nat.shiftLeft (0x2948048090425280) 64) 0x7c0000000007de00)]⟩
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma valid61 : v61.valid := by
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
def v62 : Bank := ⟨(Nat.lor (Nat.shiftLeft (0x2540458990405a84) 64) 0x7c000f1e00003e00),9,73,6,[(Nat.lor (Nat.shiftLeft (0x400010100000800) 64) 0x7ffff0e1ffffdfff), (Nat.lor (Nat.shiftLeft (0x1affbaf67ffff77b) 64) 0x83fff0e1ffffffff), (Nat.lor (Nat.shiftLeft (0x1afffafe7ffff77f) 64) 0x83fff0ffffffffff), (Nat.lor (Nat.shiftLeft (0x2100440880000084) 64) 0x7c00000000000000), (Nat.lor (Nat.shiftLeft (0x3bffbef6fffff7fb) 64) 0x80000f0000000000)]⟩
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma valid62 : v62.valid := by
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
def v63 : Bank := ⟨(Nat.lor (Nat.shiftLeft (0x27400dc590745bea) 64) 0xfc000f0000781fc0),40,85,5,[(Nat.lor (Nat.shiftLeft (0x40008010405200) 64) 0x781e00), (Nat.lor (Nat.shiftLeft (0x600090100000928) 64) 0xfc00000000001e00), (Nat.lor (Nat.shiftLeft (0x2140048090405280) 64) 0x3ffffffff87e1ff), (Nat.lor (Nat.shiftLeft (0x39bff67eefbfa4d7) 64) 0x7c00000000780000), (Nat.lor (Nat.shiftLeft (0x39fff6baffebf695) 64) 0x7c00000000781e00)]⟩
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma valid63 : v63.valid := by
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
def v64 : Bank := ⟨(Nat.lor (Nat.shiftLeft (0x3d6a47ab91435a84) 64) 0x7c000ffe0387fe00),23,73,7,[(Nat.lor (Nat.shiftLeft (0x2d5f8dc7efcf77f) 64) 0x83fff01fffffffff), (Nat.lor (Nat.shiftLeft (0x400010100000800) 64) 0x7c00000000001e00), (Nat.lor (Nat.shiftLeft (0x12f5b8d47ffcf77b) 64) 0x83fff0e1ffffffff), (Nat.lor (Nat.shiftLeft (0x23d5bcd4fefcf7fb) 64) 0x80000f0000000000), (Nat.lor (Nat.shiftLeft (0x3928440881020084) 64) 0x7c00000000000000)]⟩
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma valid64 : v64.valid := by
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
def v65 : Bank := ⟨(Nat.lor (Nat.shiftLeft (0x37600d8191405ba8) 64) 0xfc000fe003801ff0),4,63,6,[(Nat.lor (Nat.shiftLeft (0x40008010405200) 64) 0x3801e00), (Nat.lor (Nat.shiftLeft (0xe9ffb7f6ebfad7f) 64) 0xfc00000000001e00), (Nat.lor (Nat.shiftLeft (0x1060008011405200) 64) 0x3fff0fffffffe3f), (Nat.lor (Nat.shiftLeft (0x2140048090405280) 64) 0xf00000001c0), (Nat.lor (Nat.shiftLeft (0x3120040081000080) 64) 0x7c00000000000000)]⟩
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma valid65 : v65.valid := by
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
def v66 : Bank := ⟨(Nat.lor (Nat.shiftLeft (0x3f6a8fe791777bfb) 64) 0xfc000fe003ffdff0),4,63,8,[(Nat.lor (Nat.shiftLeft (0x40008010405200) 64) 0x3ffde00), (Nat.lor (Nat.shiftLeft (0x69579196e888d2c) 64) 0xfc00000000001e00), (Nat.lor (Nat.shiftLeft (0x1020000001000000) 64) 0x3fff0ffff80203f), (Nat.lor (Nat.shiftLeft (0x2140048090405280) 64) 0xf00000001c0), (Nat.lor (Nat.shiftLeft (0x39280444813600c2) 64) 0x7c00000000780000)]⟩
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma valid66 : v66.valid := by
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
def v67 : Bank := ⟨(Nat.lor (Nat.shiftLeft (0x2f4a8fa390437bb9) 64) 0xfc000f000007dfc0),6,63,6,[(Nat.lor (Nat.shiftLeft (0x40008010405200) 64) 0x7de00), (Nat.lor (Nat.shiftLeft (0x16b5795d6fbc8d6e) 64) 0xfc00000000001e00), (Nat.lor (Nat.shiftLeft (0x2140048090405280) 64) 0x3fffffffff821ff), (Nat.lor (Nat.shiftLeft (0x2908040080020080) 64) 0x7c00000000000000), (Nat.lor (Nat.shiftLeft (0x290a862280032091) 64) 0x7c0000000007c000)]⟩
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma valid67 : v67.valid := by
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
def v68 : Bank := ⟨(Nat.lor (Nat.shiftLeft (0x2540458990405a84) 64) 0x7c000f1e00003e00),58,71,5,[(Nat.lor (Nat.shiftLeft (0x40408810405204) 64) 0x1e00003e00), (Nat.lor (Nat.shiftLeft (0x400010100000800) 64) 0x7ffff0e1ffffdfff), (Nat.lor (Nat.shiftLeft (0x3bbffe7eefbfa5ff) 64) 0xfffff0e1ffffc1ff), (Nat.lor (Nat.shiftLeft (0x3bffbef6fffff7fb) 64) 0x80000f0000000000), (Nat.lor (Nat.shiftLeft (0x3bfffefefffff7ff) 64) 0xfffff0e1ffffffff)]⟩
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma valid68 : v68.valid := by
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
def v69 : Bank := ⟨(Nat.lor (Nat.shiftLeft (0x254005c590705a80) 64) 0x7c000f0000781e00),9,73,6,[(Nat.lor (Nat.shiftLeft (0x400010100000800) 64) 0x7ffff0ffff87ffff), (Nat.lor (Nat.shiftLeft (0x1afffaba7fcff77f) 64) 0x83fff0ffffffffff), (Nat.lor (Nat.shiftLeft (0x2100040080200080) 64) 0x7c00000000000000), (Nat.lor (Nat.shiftLeft (0x2100044480300080) 64) 0x7c00000000780000), (Nat.lor (Nat.shiftLeft (0x3bfffebaffcff7ff) 64) 0x80000f0000000000)]⟩
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma valid69 : v69.valid := by
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
def v70 : Bank := ⟨(Nat.lor (Nat.shiftLeft (0x5382b23cc1f211) 64) 0xfffff87e1ff),29,87,6,[(Nat.lor (Nat.shiftLeft (0x40008010405200) 64) 0x1e1f87e00f), (Nat.lor (Nat.shiftLeft (0x40008010405200) 64) 0x7fffff01e0781fc0), (Nat.lor (Nat.shiftLeft (0x3fbd7d5defbe8dee) 64) 0xfffff001fc781e00), (Nat.lor (Nat.shiftLeft (0x3ffc7ddddbfe5fee) 64) 0x800000fe1f87e03f)]⟩
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma valid70 : v70.valid := by
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
def v71 : Bank := ⟨(Nat.lor (Nat.shiftLeft (0x23404c88904053ac) 64) 0xfc00000000003fcf),9,66,5,[(Nat.lor (Nat.shiftLeft (0x40008010405200) 64) 0x3fffffffffffe30), (Nat.lor (Nat.shiftLeft (0x200080000000128) 64) 0xffffffffffffde30), (Nat.lor (Nat.shiftLeft (0x2140048090405280) 64) 0x1c0), (Nat.lor (Nat.shiftLeft (0x3dbff77fefbfacd7) 64) 0x7c0000000000200f), (Nat.lor (Nat.shiftLeft (0x3dfff7fffffffed7) 64) 0x7ffffffffffffe30)]⟩
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma valid71 : v71.valid := by
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
def v72 : Bank := ⟨(Nat.lor (Nat.shiftLeft (0x37600d8191405ba8) 64) 0xfc000fe003801ff0),4,63,6,[(Nat.lor (Nat.shiftLeft (0x40008010405200) 64) 0x3801e00), (Nat.lor (Nat.shiftLeft (0xe9ffb7f6ebfad7f) 64) 0xfc00000000001e00), (Nat.lor (Nat.shiftLeft (0x1020000001000000) 64) 0x3fff0ffffffe03f), (Nat.lor (Nat.shiftLeft (0x2140048090405280) 64) 0xf0003801fc0), (Nat.lor (Nat.shiftLeft (0x3120040081000080) 64) 0x7c00000000000000)]⟩
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma valid72 : v72.valid := by
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
def v73 : Bank := ⟨(Nat.lor (Nat.shiftLeft (0x3feeafe791777bfb) 64) 0xffff3fe003ffdff0),53,84,8,[(Nat.lor (Nat.shiftLeft (0x84200000000000) 64) 0x3fff01ffc00200f), (Nat.lor (Nat.shiftLeft (0x95705c6ebc8446) 64) 0x780000), (Nat.lor (Nat.shiftLeft (0x600090100000928) 64) 0xfc00300000001e00), (Nat.lor (Nat.shiftLeft (0x1060008011405200) 64) 0x60c0fffffffe3f), (Nat.lor (Nat.shiftLeft (0x2140048090405280) 64) 0x3800f00000001c0), (Nat.lor (Nat.shiftLeft (0x3160048091405280) 64) 0x3e0cfffffffffff), (Nat.lor (Nat.shiftLeft (0x3928040081220080) 64) 0x7c00000000000000)]⟩
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma valid73 : v73.valid := by
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
def v74 : Bank := ⟨(Nat.lor (Nat.shiftLeft (0x2d4a07a390435a80) 64) 0x7c000f000007de00),9,73,6,[(Nat.lor (Nat.shiftLeft (0x400010100000800) 64) 0x7ffff0fffff83fff), (Nat.lor (Nat.shiftLeft (0x12f5f8dc7ffcf77f) 64) 0x83fff0ffffffffff), (Nat.lor (Nat.shiftLeft (0x1afffafe7ffff77f) 64) 0x83fff0ffffffffff), (Nat.lor (Nat.shiftLeft (0x2908040080020080) 64) 0x7c00000000000000), (Nat.lor (Nat.shiftLeft (0x33f5fcdcfffcf7ff) 64) 0x80000f0000000000)]⟩
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma valid74 : v74.valid := by
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
def v75 : Bank := ⟨(Nat.lor (Nat.shiftLeft (0x3feeafe791777bfb) 64) 0xffff3fe003ffdff0),23,73,8,[(Nat.lor (Nat.shiftLeft (0x84204400340042) 64) 0x780000), (Nat.lor (Nat.shiftLeft (0x600090100000928) 64) 0xfc00300000001e00), (Nat.lor (Nat.shiftLeft (0x107150987fc8d604) 64) 0x60c0fffffffe3f), (Nat.lor (Nat.shiftLeft (0x21515498fec8d684) 64) 0x3800f00000001c0), (Nat.lor (Nat.shiftLeft (0x21d57498fec8d684) 64) 0x3ff3f00000001c0), (Nat.lor (Nat.shiftLeft (0x3928040081220080) 64) 0x7c00000000000000)]⟩
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma valid75 : v75.valid := by
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
def v76 : Bank := ⟨(Nat.lor (Nat.shiftLeft (0x5302b23cc1d200) 64) 0xfffff87e000),29,87,6,[(Nat.lor (Nat.shiftLeft (0x40008010405200) 64) 0x1e1f87e000), (Nat.lor (Nat.shiftLeft (0x40008010405200) 64) 0x7fffff01e0781fff), (Nat.lor (Nat.shiftLeft (0x3fbcfd5dcbbe2dff) 64) 0x800000e003800000), (Nat.lor (Nat.shiftLeft (0x3ffdfdddfffeffff) 64) 0xffffff01fc781fff)]⟩
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma valid76 : v76.valid := by
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
def v77 : Bank := ⟨(Nat.lor (Nat.shiftLeft (0x163059190b800d2c) 64) 0xfc60f0fe1c00003f),46,66,6,[(Nat.lor (Nat.shiftLeft (0x1010100a800400) 64) 0x1c000000), (Nat.lor (Nat.shiftLeft (0x600190102000d28) 64) 0xfc00300000000000), (Nat.lor (Nat.shiftLeft (0x1030001009800000) 64) 0x3ffffe1e3fffff0), (Nat.lor (Nat.shiftLeft (0x29cfe6eef47ff2d7) 64) 0x39fcf1fffffffcf), (Nat.lor (Nat.shiftLeft (0x39efe6eef57ff2d7) 64) 0x7c00000000000000)]⟩
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma valid77 : v77.valid := by
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
def v78 : Bank := ⟨(Nat.lor (Nat.shiftLeft (0x37600d8191405ba8) 64) 0xfc000fe003801ff0),4,63,6,[(Nat.lor (Nat.shiftLeft (0x40008010405200) 64) 0x3801e00), (Nat.lor (Nat.shiftLeft (0xe9ffb7f6ebfad7f) 64) 0xfc00000000001e00), (Nat.lor (Nat.shiftLeft (0x2140048090405280) 64) 0xf00000001c0), (Nat.lor (Nat.shiftLeft (0x3120040081000080) 64) 0x7c00000000000000), (Nat.lor (Nat.shiftLeft (0x3120040081000080) 64) 0x7ffff0ffffffe03f)]⟩
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma valid78 : v78.valid := by
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
def v79 : Bank := ⟨(Nat.lor (Nat.shiftLeft (0x2f4a8fa390437bb9) 64) 0xfc000f000007dfc0),6,63,6,[(Nat.lor (Nat.shiftLeft (0x40008010405200) 64) 0x7de00), (Nat.lor (Nat.shiftLeft (0x80a822200032011) 64) 0x7c000), (Nat.lor (Nat.shiftLeft (0x16b5795d6fbc8d6e) 64) 0xfc00000000001e00), (Nat.lor (Nat.shiftLeft (0x1ebffb7f6fbfad7f) 64) 0xfc0000000007de00), (Nat.lor (Nat.shiftLeft (0x2908040080020080) 64) 0x7c00000000000000)]⟩
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma valid79 : v79.valid := by
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
def v80 : Bank := ⟨(Nat.lor (Nat.shiftLeft (0x37600d8191405ba8) 64) 0xfc000fe003801ff0),4,63,6,[(Nat.lor (Nat.shiftLeft (0x40008010405200) 64) 0x3801e00), (Nat.lor (Nat.shiftLeft (0x1020000001000000) 64) 0x3fff0ffffffe03f), (Nat.lor (Nat.shiftLeft (0x2140048090405280) 64) 0xf00000001c0), (Nat.lor (Nat.shiftLeft (0x3120040081000080) 64) 0x7c00000000000000), (Nat.lor (Nat.shiftLeft (0x3160048091405280) 64) 0x3ffffffffffe1ff)]⟩
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma valid80 : v80.valid := by
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
def v81 : Bank := ⟨(Nat.lor (Nat.shiftLeft (0x2d4a07a390435a80) 64) 0x7c000f000007de00),9,73,6,[(Nat.lor (Nat.shiftLeft (0x400010100000800) 64) 0x7ffff0fffff83fff), (Nat.lor (Nat.shiftLeft (0x80a022200030000) 64) 0x7c000), (Nat.lor (Nat.shiftLeft (0x12f5f8dc7ffcf77f) 64) 0x83fff0ffffffffff), (Nat.lor (Nat.shiftLeft (0x2908040080020080) 64) 0x7c00000000000000), (Nat.lor (Nat.shiftLeft (0x33f5fcdcfffcf7ff) 64) 0x80000f0000000000)]⟩
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma valid81 : v81.valid := by
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
def v82 : Bank := ⟨(Nat.lor (Nat.shiftLeft (0x2f4acfab90437bbd) 64) 0xff9fff1e0007ffcf),46,71,7,[(Nat.lor (Nat.shiftLeft (0x40008010405200) 64) 0x7fe00), (Nat.lor (Nat.shiftLeft (0x600090100000928) 64) 0xfc00300000001e00), (Nat.lor (Nat.shiftLeft (0x31f534d4fffcd6c2) 64) 0x3ffffe1fff801f0), (Nat.lor (Nat.shiftLeft (0x31f574dcfffcd6c6) 64) 0x3e0cffffff821ff), (Nat.lor (Nat.shiftLeft (0x39bd745cefbe84c6) 64) 0x7c00000000000000)]⟩
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma valid82 : v82.valid := by
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
def v83 : Bank := ⟨(Nat.lor (Nat.shiftLeft (0x37600d8191405ba8) 64) 0xfc000fe003801ff0),4,63,6,[(Nat.lor (Nat.shiftLeft (0x40008010405200) 64) 0x3801e00), (Nat.lor (Nat.shiftLeft (0xedffbff7effff7f) 64) 0xfc00000003801e00), (Nat.lor (Nat.shiftLeft (0x1020000001000000) 64) 0x3fff0ffffffe03f), (Nat.lor (Nat.shiftLeft (0x2140048090405280) 64) 0xf00000001c0), (Nat.lor (Nat.shiftLeft (0x3120040081000080) 64) 0x7c00000000000000)]⟩
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma valid83 : v83.valid := by
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
def v84 : Bank := ⟨(Nat.lor (Nat.shiftLeft (0x23c42c80906453ea) 64) 0xff80300000781fc0),19,85,6,[(Nat.lor (Nat.shiftLeft (0x40008010405200) 64) 0x7fcffffffffe3f), (Nat.lor (Nat.shiftLeft (0x84200000000000) 64) 0x380300000000000), (Nat.lor (Nat.shiftLeft (0x200080000000128) 64) 0xfc00300000001e00), (Nat.lor (Nat.shiftLeft (0x1cbff37f6fbfac57) 64) 0x7fcfffffffe03f), (Nat.lor (Nat.shiftLeft (0x3d7bd7fffffbfe95) 64) 0x7c7fcffffffffe3f), (Nat.lor (Nat.shiftLeft (0x3d7bd7fffffbfe95) 64) 0x7f800000000001c0)]⟩
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma valid84 : v84.valid := by
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
def v85 : Bank := ⟨(Nat.lor (Nat.shiftLeft (0x3f7b9fb3bfc3ffb9) 64) 0xfc000fe1e387dff0),4,63,8,[(Nat.lor (Nat.shiftLeft (0x40008010405200) 64) 0x387de00), (Nat.lor (Nat.shiftLeft (0x695795d6ebc8d6e) 64) 0xfc000001e0001e00), (Nat.lor (Nat.shiftLeft (0x1030001009800000) 64) 0x3fff0fe1ff8203f), (Nat.lor (Nat.shiftLeft (0x2140048090405280) 64) 0xf01e00001c0), (Nat.lor (Nat.shiftLeft (0x3928040081020080) 64) 0x7c00000000000000)]⟩
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma valid85 : v85.valid := by
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
def v86 : Bank := ⟨(Nat.lor (Nat.shiftLeft (0xc520807448d200) 64) 0x39f0001e07fc000),14,73,6,[(Nat.lor (Nat.shiftLeft (0x1000064088000) 64) 0x1e0000000), (Nat.lor (Nat.shiftLeft (0x84200040080000) 64) 0x780000), (Nat.lor (Nat.shiftLeft (0x3f7adfff9bf77fff) 64) 0x83800001e0000000), (Nat.lor (Nat.shiftLeft (0x3f7adfff9bf77fff) 64) 0xfc60fffe1fffffff)]⟩
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma valid86 : v86.valid := by
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
def v87 : Bank := ⟨(Nat.lor (Nat.shiftLeft (0x23400c80906453ea) 64) 0xfc00000000781fc0),6,63,6,[(Nat.lor (Nat.shiftLeft (0x40008010405200) 64) 0x781e00), (Nat.lor (Nat.shiftLeft (0x1ebffb7f6f9bad3d) 64) 0xfc00000000001e00), (Nat.lor (Nat.shiftLeft (0x2100040080200080) 64) 0x7c00000000000000), (Nat.lor (Nat.shiftLeft (0x2140048090405280) 64) 0x3ffffffff87e1ff)]⟩
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma valid87 : v87.valid := by
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
def v88 : Bank := ⟨(Nat.lor (Nat.shiftLeft (0xd420d458d85200) 64) 0x3e00fe1e3f80000),29,109,6,[(Nat.lor (Nat.shiftLeft (0x10001008800000) 64) 0x6000e003800000), (Nat.lor (Nat.shiftLeft (0x10001048880000) 64) 0x7c1ff01ffc07ffff), (Nat.lor (Nat.shiftLeft (0x40008010405200) 64) 0x3f80000), (Nat.lor (Nat.shiftLeft (0x3fafff6fe73fadff) 64) 0x8000000000780000), (Nat.lor (Nat.shiftLeft (0x3fefffabb767ffff) 64) 0xffffff1ffc07ffff)]⟩
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma valid88 : v88.valid := by
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
def v89 : Bank := ⟨(Nat.lor (Nat.shiftLeft (0x2540458990405a84) 64) 0x7c000f1e00003e00),9,73,6,[(Nat.lor (Nat.shiftLeft (0x400010100000800) 64) 0x7ffff0e1ffffdfff), (Nat.lor (Nat.shiftLeft (0x1affbaf67ffff77b) 64) 0x83fff0e1ffffffff), (Nat.lor (Nat.shiftLeft (0x2100440880000084) 64) 0x7c00000000000000), (Nat.lor (Nat.shiftLeft (0x3bffbef6fffff7fb) 64) 0x80000f0000000000), (Nat.lor (Nat.shiftLeft (0x3bfffefefffff7ff) 64) 0x80000f1e00002000)]⟩
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma valid89 : v89.valid := by
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
def v90 : Bank := ⟨(Nat.lor (Nat.shiftLeft (0x23404c88904053ac) 64) 0xfc00000000003fcf),0,63,6,[(Nat.lor (Nat.shiftLeft (0x40008010405200) 64) 0x3e00), (Nat.lor (Nat.shiftLeft (0x1ebfbb776fbfad7b) 64) 0xfc00000000001e00), (Nat.lor (Nat.shiftLeft (0x2100440880000084) 64) 0x7c00000000000000), (Nat.lor (Nat.shiftLeft (0x2140048090405280) 64) 0x1c0)]⟩
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma valid90 : v90.valid := by
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
def v91 : Bank := ⟨(Nat.lor (Nat.shiftLeft (0x37600d8191405ba8) 64) 0xffe03fe003801ff0),55,75,6,[(Nat.lor (Nat.shiftLeft (0x40008010405200) 64) 0x3801e00), (Nat.lor (Nat.shiftLeft (0xe9ffb7f6ebfad7f) 64) 0xfc00300000001e00), (Nat.lor (Nat.shiftLeft (0x1020000001000000) 64) 0x6000e003800030), (Nat.lor (Nat.shiftLeft (0x2140048090405280) 64) 0x39fcf1ffc7fe1cf), (Nat.lor (Nat.shiftLeft (0x3120040081000080) 64) 0x7ffff01ffc7fe00f), (Nat.lor (Nat.shiftLeft (0x3160048091405280) 64) 0x7c00000003801e00)]⟩
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma valid91 : v91.valid := by
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
def v92 : Bank := ⟨(Nat.lor (Nat.shiftLeft (0x3d7b17b3bfc3de80) 64) 0x7fff3fe1e387de00),53,74,8,[(Nat.lor (Nat.shiftLeft (0x40008010405200) 64) 0x387de00), (Nat.lor (Nat.shiftLeft (0x295f85c6ebca57f) 64) 0x80000001e0000000), (Nat.lor (Nat.shiftLeft (0x684f94d423c2d7f) 64) 0xfc00300000001e00), (Nat.lor (Nat.shiftLeft (0x1070009019c05200) 64) 0x60c0fe1fffffff), (Nat.lor (Nat.shiftLeft (0x2140048090405280) 64) 0x3ffff1ffc7821ff), (Nat.lor (Nat.shiftLeft (0x3928040081020080) 64) 0x7c00000000000000)]⟩
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma valid92 : v92.valid := by
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
def v93 : Bank := ⟨(Nat.lor (Nat.shiftLeft (0x21401480d2685680) 64) 0x7c000001e0781e00),9,73,6,[(Nat.lor (Nat.shiftLeft (0x100002000400) 64) 0x7ffffffe1f87ffff), (Nat.lor (Nat.shiftLeft (0x1effebff3dd7fb7f) 64) 0x83fffffe1fffffff), (Nat.lor (Nat.shiftLeft (0x2100040080200080) 64) 0x7c00000000000000), (Nat.lor (Nat.shiftLeft (0x3fffefffbdd7fbff) 64) 0x80000001e0000000)]⟩
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma valid93 : v93.valid := by
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
def v94 : Bank := ⟨(Nat.lor (Nat.shiftLeft (0x254005c590705a80) 64) 0x7c000f0000781e00),9,73,6,[(Nat.lor (Nat.shiftLeft (0x400010100000800) 64) 0x7ffff0ffff87ffff), (Nat.lor (Nat.shiftLeft (0x1afffaba7fcff77f) 64) 0x83fff0ffffffffff), (Nat.lor (Nat.shiftLeft (0x1afffafe7ffff77f) 64) 0x83fff0ffffffffff), (Nat.lor (Nat.shiftLeft (0x2100040080200080) 64) 0x7c00000000000000), (Nat.lor (Nat.shiftLeft (0x3bfffebaffcff7ff) 64) 0x80000f0000000000)]⟩
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma valid94 : v94.valid := by
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
def v95 : Bank := ⟨(Nat.lor (Nat.shiftLeft (0x2540458990405a84) 64) 0x7c000f1e00003e00),9,73,6,[(Nat.lor (Nat.shiftLeft (0x400010100000800) 64) 0x7ffff0e1ffffdfff), (Nat.lor (Nat.shiftLeft (0x1affbaf67ffff77b) 64) 0x83fff0e1ffffffff), (Nat.lor (Nat.shiftLeft (0x2100440880000084) 64) 0x7c00000000000000), (Nat.lor (Nat.shiftLeft (0x2100440880000084) 64) 0x7c00001e00002000), (Nat.lor (Nat.shiftLeft (0x3bffbef6fffff7fb) 64) 0x80000f0000000000)]⟩
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma valid95 : v95.valid := by
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
def v96 : Bank := ⟨(Nat.lor (Nat.shiftLeft (0x3d7b57bbbfc3de84) 64) 0x7c000fffff87fe00),14,74,8,[(Nat.lor (Nat.shiftLeft (0x40408810405204) 64) 0x3fff01e1fffffff), (Nat.lor (Nat.shiftLeft (0x295b8546ebca57b) 64) 0x80000001fc000000), (Nat.lor (Nat.shiftLeft (0x684b945423c2d7b) 64) 0xfc00000000001e00), (Nat.lor (Nat.shiftLeft (0x1030001009800000) 64) 0xe003800000), (Nat.lor (Nat.shiftLeft (0x2140048090405280) 64) 0xf01e0000000), (Nat.lor (Nat.shiftLeft (0x2140448890405284) 64) 0x3ffff1fffffffff), (Nat.lor (Nat.shiftLeft (0x3928440881020084) 64) 0x7c00000000000000)]⟩
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma valid96 : v96.valid := by
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
def v97 : Bank := ⟨(Nat.lor (Nat.shiftLeft (0x37701d919bc05fa8) 64) 0xfc000fe1e3801ff0),4,63,7,[(Nat.lor (Nat.shiftLeft (0x40008010405200) 64) 0x3801e00), (Nat.lor (Nat.shiftLeft (0xe8ffb6f663fad7f) 64) 0xfc00000000001e00), (Nat.lor (Nat.shiftLeft (0xe9ffb7f6ebfad7f) 64) 0xfc000001e0001e00), (Nat.lor (Nat.shiftLeft (0x1030001009800000) 64) 0x3fff0fe1fffe03f), (Nat.lor (Nat.shiftLeft (0x2140048090405280) 64) 0xf01e00001c0), (Nat.lor (Nat.shiftLeft (0x3120040081000080) 64) 0x7c00000000000000)]⟩
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma valid97 : v97.valid := by
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
def v98 : Bank := ⟨(Nat.lor (Nat.shiftLeft (0x3f7b9fb3bfc3ffb9) 64) 0xffff3fe1e387dff0),4,63,9,[(Nat.lor (Nat.shiftLeft (0x1110102e808400) 64) 0x1e0000000), (Nat.lor (Nat.shiftLeft (0x40008010405200) 64) 0x387de00), (Nat.lor (Nat.shiftLeft (0x684794d423c0d6e) 64) 0xfc00300000001e00), (Nat.lor (Nat.shiftLeft (0x1030001009800000) 64) 0x3fff0fe1ff8203f), (Nat.lor (Nat.shiftLeft (0x2140048090405280) 64) 0x3800f01e00001c0), (Nat.lor (Nat.shiftLeft (0x3928040081020080) 64) 0x7c00000000000000)]⟩
def stock98 := v98.av.sublists.filter (viable 9)
def xxv98p0 := expand 8 ((stock98.drop 0).take 1)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma xxv98p0c0 : ((xxv98p0.drop 0).take 8).all (fun l => !nopt 8 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma xxv98p0c1 : ((xxv98p0.drop 8).take 10).all (fun l => !nopt 8 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma xxv98p0c2 : ((xxv98p0.drop 18).take 9).all (fun l => !nopt 8 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma xxv98p0c3 : ((xxv98p0.drop 27).take 7).all (fun l => !nopt 8 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma xxv98p0c4 : ((xxv98p0.drop 34).take 10).all (fun l => !nopt 8 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma xxv98p0c5 : ((xxv98p0.drop 44).take 11).all (fun l => !nopt 8 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma xxv98p0c6 : ((xxv98p0.drop 55).take 6).all (fun l => !nopt 8 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma xxv98p0tail : (xxv98p0.drop 61).all (fun l => !nopt 8 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma xxv98p0all : xxv98p0.all (fun l => !nopt 8 l) = true := (all_next xxv98p0 (fun l => !nopt 8 l) 0 8 xxv98p0c0 (all_next xxv98p0 (fun l => !nopt 8 l) 8 10 xxv98p0c1 (all_next xxv98p0 (fun l => !nopt 8 l) 18 9 xxv98p0c2 (all_next xxv98p0 (fun l => !nopt 8 l) 27 7 xxv98p0c3 (all_next xxv98p0 (fun l => !nopt 8 l) 34 10 xxv98p0c4 (all_next xxv98p0 (fun l => !nopt 8 l) 44 11 xxv98p0c5 (all_next xxv98p0 (fun l => !nopt 8 l) 55 6 xxv98p0c6 xxv98p0tail)))))))
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma bank98root0 : ((stock98.drop 0).take 1).all (fun l => !nopt 9 l) = true := expand_refute 7 _ (by decide +kernel) xxv98p0all
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma end98 : (stock98.drop 1).all (fun l => !nopt 9 l)=true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma ex98 : excludes 9 v98.av = true := excludes_filter (all_next stock98 (fun l => !nopt 9 l) 0 1 bank98root0 end98)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma valid98 : v98.valid := by
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,ex98⟩
def v99 : Bank := ⟨(Nat.lor (Nat.shiftLeft (0x2dce67ef90735a84) 64) 0x7f9fff1e007ffe00),19,84,8,[(Nat.lor (Nat.shiftLeft (0x40008010405200) 64) 0x6000e1ffffffff), (Nat.lor (Nat.shiftLeft (0x400010100000800) 64) 0x7c00300000001e00), (Nat.lor (Nat.shiftLeft (0x12b5b8546fbca57b) 64) 0x806000e1fff801ff), (Nat.lor (Nat.shiftLeft (0x2140048090405280) 64) 0x3800f0000000000), (Nat.lor (Nat.shiftLeft (0x21c4648890405284) 64) 0x39fff1e00002000), (Nat.lor (Nat.shiftLeft (0x2908440880220084) 64) 0x7c00000000000000)]⟩
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma valid99 : v99.valid := by
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
def v100 : Bank := ⟨(Nat.lor (Nat.shiftLeft (0x2fceefef90777bff) 64) 0xff9fff1e007fffcf),19,85,8,[(Nat.lor (Nat.shiftLeft (0x40008010405200) 64) 0x6000e1fffffe30), (Nat.lor (Nat.shiftLeft (0x84600800000004) 64) 0x39ff01e0000200f), (Nat.lor (Nat.shiftLeft (0x600090100000928) 64) 0xfc00300000001e00), (Nat.lor (Nat.shiftLeft (0x10f530d47ffcd642) 64) 0x6000e1fffffe30), (Nat.lor (Nat.shiftLeft (0x2140048090405280) 64) 0x3800f00000001c0), (Nat.lor (Nat.shiftLeft (0x39395418efaa8484) 64) 0x7c00000000000000)]⟩
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma valid100 : v100.valid := by
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
def v101 : Bank := ⟨(Nat.lor (Nat.shiftLeft (0x27400dc590745bea) 64) 0xfc000f0000781fc0),6,63,6,[(Nat.lor (Nat.shiftLeft (0x40008010405200) 64) 0x781e00), (Nat.lor (Nat.shiftLeft (0x1ebffb3b6f8bad3d) 64) 0xfc00000000001e00), (Nat.lor (Nat.shiftLeft (0x1ebffb7f6fbfad7f) 64) 0xfc00000000781e00), (Nat.lor (Nat.shiftLeft (0x2100040080200080) 64) 0x7c00000000000000), (Nat.lor (Nat.shiftLeft (0x2140048090405280) 64) 0x3ffffffff87e1ff)]⟩
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma valid101 : v101.valid := by
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
def v102 : Bank := ⟨(Nat.lor (Nat.shiftLeft (0x37600d8191405ba8) 64) 0xfc000fe003801ff0),4,63,7,[(Nat.lor (Nat.shiftLeft (0x40008010405200) 64) 0x3801e00), (Nat.lor (Nat.shiftLeft (0x1020000001000000) 64) 0x3fff0ffffffe03f), (Nat.lor (Nat.shiftLeft (0x2140048090405280) 64) 0xf00000001c0), (Nat.lor (Nat.shiftLeft (0x3120040081000080) 64) 0x7c00000000000000)]⟩
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma valid102 : v102.valid := by
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
def v103 : Bank := ⟨(Nat.lor (Nat.shiftLeft (0x2f4a8fa390437bb9) 64) 0xfc000f000007dfc0),6,63,7,[(Nat.lor (Nat.shiftLeft (0x40008010405200) 64) 0x7de00), (Nat.lor (Nat.shiftLeft (0x80a822200032011) 64) 0x7c000), (Nat.lor (Nat.shiftLeft (0x16b5795d6fbc8d6e) 64) 0xfc00000000001e00), (Nat.lor (Nat.shiftLeft (0x2908040080020080) 64) 0x7c00000000000000)]⟩
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma valid103 : v103.valid := by
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
def v104 : Bank := ⟨(Nat.lor (Nat.shiftLeft (0x29cee6ee907772d7) 64) 0x39fcf1e007fe1cf),14,71,7,[(Nat.lor (Nat.shiftLeft (0x40408810405204) 64) 0x7c60f0fffffffe3f), (Nat.lor (Nat.shiftLeft (0x84200000000000) 64) 0x39fc00000000000), (Nat.lor (Nat.shiftLeft (0xc460cc10745246) 64) 0x7c60f0fffffffe3f), (Nat.lor (Nat.shiftLeft (0x37711d91ffc8dfa8) 64) 0x83800f00000001c0), (Nat.lor (Nat.shiftLeft (0x3f395d19efaa8dac) 64) 0x8000000000000000)]⟩
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma valid104 : v104.valid := by
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
def v105 : Bank := ⟨(Nat.lor (Nat.shiftLeft (0x37701d919bc05fa8) 64) 0xfc000fe1e3801ff0),4,63,7,[(Nat.lor (Nat.shiftLeft (0x40008010405200) 64) 0x3801e00), (Nat.lor (Nat.shiftLeft (0xe8ffb6f663fad7f) 64) 0xfc00000000001e00), (Nat.lor (Nat.shiftLeft (0x1030001009800000) 64) 0x3fff0fe1fffe03f), (Nat.lor (Nat.shiftLeft (0x2140048090405280) 64) 0xf01e00001c0), (Nat.lor (Nat.shiftLeft (0x215014909ac05680) 64) 0xf01e00001c0), (Nat.lor (Nat.shiftLeft (0x3120040081000080) 64) 0x7c00000000000000)]⟩
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma valid105 : v105.valid := by
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
def v106 : Bank := ⟨(Nat.lor (Nat.shiftLeft (0x2fceefef90777bff) 64) 0xff9fff1e007fffcf),0,63,9,[(Nat.lor (Nat.shiftLeft (0x40008010405200) 64) 0x7ffe00), (Nat.lor (Nat.shiftLeft (0x84200000000000) 64) 0x39ff00000000000), (Nat.lor (Nat.shiftLeft (0x84204400340042) 64) 0x780000), (Nat.lor (Nat.shiftLeft (0x163119116f888d28) 64) 0xfc00300000001e00), (Nat.lor (Nat.shiftLeft (0x2140048090405280) 64) 0x3800f00000001c0), (Nat.lor (Nat.shiftLeft (0x2140448890405284) 64) 0x3e0cfffff8021ff), (Nat.lor (Nat.shiftLeft (0x2908440880220084) 64) 0x7c00000000000000)]⟩
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma valid106 : v106.valid := by
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
def v107 : Bank := ⟨(Nat.lor (Nat.shiftLeft (0x37600d8191405ba8) 64) 0xffe03fe003801ff0),4,63,7,[(Nat.lor (Nat.shiftLeft (0x40008010405200) 64) 0x3801e00), (Nat.lor (Nat.shiftLeft (0xe9ffb7f6ebfad7f) 64) 0xfc00300000001e00), (Nat.lor (Nat.shiftLeft (0x1020000001000000) 64) 0x7fc0ffffffe03f), (Nat.lor (Nat.shiftLeft (0x2140048090405280) 64) 0x3800f00000001c0), (Nat.lor (Nat.shiftLeft (0x2140048090405280) 64) 0x3e03f00000001c0), (Nat.lor (Nat.shiftLeft (0x3120040081000080) 64) 0x7c00000000000000)]⟩
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma valid107 : v107.valid := by
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
def v108 : Bank := ⟨(Nat.lor (Nat.shiftLeft (0x397b06b2bdc3d280) 64) 0x3ff0fe1e387c000),37,73,7,[(Nat.lor (Nat.shiftLeft (0x6c4f9cd527c7f7f) 64) 0x800000000387c000), (Nat.lor (Nat.shiftLeft (0x1030001009800000) 64) 0x7c60f0fe1ff83fff), (Nat.lor (Nat.shiftLeft (0x27c4fdcdd27c7fff) 64) 0x83ff0f01e0000000), (Nat.lor (Nat.shiftLeft (0x27d5fdddfefcffff) 64) 0x83ff0f01e0000000), (Nat.lor (Nat.shiftLeft (0x3928040081020080) 64) 0x0)]⟩
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma valid108 : v108.valid := by
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
def v109 : Bank := ⟨(Nat.lor (Nat.shiftLeft (0x37701d919bc05fa8) 64) 0xfc000fe1e3801ff0),4,63,7,[(Nat.lor (Nat.shiftLeft (0x1010100a800400) 64) 0x1e0000000), (Nat.lor (Nat.shiftLeft (0x40008010405200) 64) 0x3801e00), (Nat.lor (Nat.shiftLeft (0xe8ffb6f663fad7f) 64) 0xfc00000000001e00), (Nat.lor (Nat.shiftLeft (0x1030001009800000) 64) 0x3fff0fe1fffe03f), (Nat.lor (Nat.shiftLeft (0x3120040081000080) 64) 0x7c00000000000000), (Nat.lor (Nat.shiftLeft (0x3160048091405280) 64) 0x7c000f01e00001c0)]⟩
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma valid109 : v109.valid := by
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
def v110 : Bank := ⟨(Nat.lor (Nat.shiftLeft (0xd722f67cd9d200) 64) 0x3ff0fe1e3ffc000),19,79,7,[(Nat.lor (Nat.shiftLeft (0x40008010405200) 64) 0x3800f01e0000000), (Nat.lor (Nat.shiftLeft (0x40008010405200) 64) 0x7c00f01e1fffffff), (Nat.lor (Nat.shiftLeft (0x84204440180000) 64) 0x7c00f01e1c783fff), (Nat.lor (Nat.shiftLeft (0x94201008800000) 64) 0x3ff00e003800000), (Nat.lor (Nat.shiftLeft (0x3f79dd99ffeeffff) 64) 0x83800f01e0000000)]⟩
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma valid110 : v110.valid := by
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
def v111 : Bank := ⟨(Nat.lor (Nat.shiftLeft (0x3bfdbc90ffeef7fb) 64) 0xffff3001e3ffdff0),48,109,9,[(Nat.lor (Nat.shiftLeft (0x200180002000528) 64) 0xfc00300000001e00), (Nat.lor (Nat.shiftLeft (0x486636f00110804) 64) 0x3fffffe1c00200f), (Nat.lor (Nat.shiftLeft (0x486636f403d0846) 64) 0x780000), (Nat.lor (Nat.shiftLeft (0x1070009019c05200) 64) 0x60000003ffde30), (Nat.lor (Nat.shiftLeft (0x2140048090405280) 64) 0x3800001e00001c0), (Nat.lor (Nat.shiftLeft (0x21511490fec8d680) 64) 0x3800001e00001c0), (Nat.lor (Nat.shiftLeft (0x3928040081220080) 64) 0x7c00000000000000)]⟩
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma valid111 : v111.valid := by
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
def v112 : Bank := ⟨(Nat.lor (Nat.shiftLeft (0x3f6a8fa391437bb9) 64) 0xfc000fe00387dff0),4,63,7,[(Nat.lor (Nat.shiftLeft (0x40008010405200) 64) 0x387de00), (Nat.lor (Nat.shiftLeft (0x695795d6ebc8d6e) 64) 0xfc00000000001e00), (Nat.lor (Nat.shiftLeft (0x80a822200032011) 64) 0x7c000), (Nat.lor (Nat.shiftLeft (0x1020000001000000) 64) 0x3fff0fffff8203f), (Nat.lor (Nat.shiftLeft (0x2140048090405280) 64) 0xf00000001c0), (Nat.lor (Nat.shiftLeft (0x3968048091425280) 64) 0x7c0000000387de00)]⟩
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma valid112 : v112.valid := by
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
def v113 : Bank := ⟨(Nat.lor (Nat.shiftLeft (0x37701d919bc05fa8) 64) 0xfc000fe1e3801ff0),4,63,7,[(Nat.lor (Nat.shiftLeft (0x40008010405200) 64) 0x3801e00), (Nat.lor (Nat.shiftLeft (0xe8ffb6f663fad7f) 64) 0xfc00000000001e00), (Nat.lor (Nat.shiftLeft (0x1030001009800000) 64) 0x3fff0fe1fffe03f), (Nat.lor (Nat.shiftLeft (0x2140048090405280) 64) 0xf01e00001c0), (Nat.lor (Nat.shiftLeft (0x3120040081000080) 64) 0x7c00000000000000), (Nat.lor (Nat.shiftLeft (0x313014108b800480) 64) 0x7c000001e0000000)]⟩
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma valid113 : v113.valid := by
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
def v114 : Bank := ⟨(Nat.lor (Nat.shiftLeft (0x27c42dc590745bea) 64) 0xff803f0000781fc0),6,63,7,[(Nat.lor (Nat.shiftLeft (0x40008010405200) 64) 0x781e00), (Nat.lor (Nat.shiftLeft (0x84204400340042) 64) 0x380300000780000), (Nat.lor (Nat.shiftLeft (0x1e3bdb3b6f8bad3d) 64) 0xfc00300000001e00), (Nat.lor (Nat.shiftLeft (0x2100040080200080) 64) 0x7c00000000000000), (Nat.lor (Nat.shiftLeft (0x2140048090405280) 64) 0x3ffcfffff87e1ff)]⟩
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma valid114 : v114.valid := by
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
def v115 : Bank := ⟨(Nat.lor (Nat.shiftLeft (0x37701d919bc05fa8) 64) 0xfc000fe1e3801ff0),4,63,7,[(Nat.lor (Nat.shiftLeft (0x1010100a800400) 64) 0x1e0000000), (Nat.lor (Nat.shiftLeft (0xe8ffb6f663fad7f) 64) 0xfc00000000001e00), (Nat.lor (Nat.shiftLeft (0x1030001009800000) 64) 0x3fff0fe1fffe03f), (Nat.lor (Nat.shiftLeft (0x2140048090405280) 64) 0xf01e00001c0), (Nat.lor (Nat.shiftLeft (0x3120040081000080) 64) 0x7c00000000000000), (Nat.lor (Nat.shiftLeft (0x3160048091405280) 64) 0x7c00000003801e00)]⟩
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma valid115 : v115.valid := by
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
def v116 : Bank := ⟨(Nat.lor (Nat.shiftLeft (0x3fffbff7fffffffb) 64) 0xffff3fe1e3ffdff0),55,71,9,[(Nat.lor (Nat.shiftLeft (0x1110106e888400) 64) 0x1e0000000), (Nat.lor (Nat.shiftLeft (0x84200000000000) 64) 0x3fff01e1c00200f), (Nat.lor (Nat.shiftLeft (0xc420c4507c5242) 64) 0x3ffde00), (Nat.lor (Nat.shiftLeft (0x600190102000d28) 64) 0xfc00300000001e00), (Nat.lor (Nat.shiftLeft (0x1070009019c05200) 64) 0x6000e003ffde30), (Nat.lor (Nat.shiftLeft (0x2140448890405284) 64) 0x380cf1ffc0021cf), (Nat.lor (Nat.shiftLeft (0x3928440881220084) 64) 0x7c00000000000000)]⟩
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma valid116 : v116.valid := by
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
def v117 : Bank := ⟨(Nat.lor (Nat.shiftLeft (0x37600d8191405ba8) 64) 0xffe03fe003801ff0),4,63,7,[(Nat.lor (Nat.shiftLeft (0x40008010405200) 64) 0x3801e00), (Nat.lor (Nat.shiftLeft (0xe9ffb7f6ebfad7f) 64) 0xfc00300000001e00), (Nat.lor (Nat.shiftLeft (0x1020000001000000) 64) 0x3fff0ffffffe03f), (Nat.lor (Nat.shiftLeft (0x2140048090405280) 64) 0x3800f00000001c0), (Nat.lor (Nat.shiftLeft (0x3120040081000080) 64) 0x7c00000000000000)]⟩
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma valid117 : v117.valid := by
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
def v118 : Bank := ⟨(Nat.lor (Nat.shiftLeft (0x3dff37f7fffbde80) 64) 0x7fff3fe1e3ffde00),58,88,9,[(Nat.lor (Nat.shiftLeft (0x1110106e888400) 64) 0x1e0000000), (Nat.lor (Nat.shiftLeft (0x40008010405200) 64) 0x3ffde00), (Nat.lor (Nat.shiftLeft (0xc420c450785200) 64) 0x3ffde00), (Nat.lor (Nat.shiftLeft (0x400110102000c00) 64) 0x7c00f01e1c003fff), (Nat.lor (Nat.shiftLeft (0x1230c8180984217f) 64) 0x806000e003800000), (Nat.lor (Nat.shiftLeft (0x21c4248090405280) 64) 0x3ff3f01e0000000), (Nat.lor (Nat.shiftLeft (0x3b28cc08812621ff) 64) 0xfc00c01e1c0021ff)]⟩
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma valid118 : v118.valid := by
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
def v119 : Bank := ⟨(Nat.lor (Nat.shiftLeft (0x27404d8990405bac) 64) 0xff80ff1e00003fcf),0,63,7,[(Nat.lor (Nat.shiftLeft (0x400800000004) 64) 0x3fff0ffffffe03f), (Nat.lor (Nat.shiftLeft (0x40008010405200) 64) 0x3e00), (Nat.lor (Nat.shiftLeft (0x1ebfbb776fbfad7b) 64) 0xfc00300000001e00), (Nat.lor (Nat.shiftLeft (0x2100440880000084) 64) 0x7c00000000000000), (Nat.lor (Nat.shiftLeft (0x2140048090405280) 64) 0x3800f00000001c0)]⟩
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma valid119 : v119.valid := by
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
def v120 : Bank := ⟨(Nat.lor (Nat.shiftLeft (0x2dce27e790735a80) 64) 0x7f9f3f00007fde00),9,73,8,[(Nat.lor (Nat.shiftLeft (0x84200000000000) 64) 0x39f300000000000), (Nat.lor (Nat.shiftLeft (0x400010100000800) 64) 0x7c60f0ffff803fff), (Nat.lor (Nat.shiftLeft (0x402036700110800) 64) 0xf0000000000), (Nat.lor (Nat.shiftLeft (0x80a022200030000) 64) 0x1f00000007c000), (Nat.lor (Nat.shiftLeft (0x1271d8987fccf77f) 64) 0x8060c0ffffffffff), (Nat.lor (Nat.shiftLeft (0x2908040080220080) 64) 0x7c00000000000000), (Nat.lor (Nat.shiftLeft (0x3371dc98ffccf7ff) 64) 0x83800f0000000000)]⟩
def stock120 := v120.av.sublists.filter (viable 8)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma bank120root0 : ((stock120.drop 0).take 1).all (fun l => !nopt 8 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma bank120root1 : ((stock120.drop 1).take 1).all (fun l => !nopt 8 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma bank120root2 : ((stock120.drop 2).take 1).all (fun l => !nopt 8 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma bank120root3 : ((stock120.drop 3).take 1).all (fun l => !nopt 8 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma bank120root4 : ((stock120.drop 4).take 1).all (fun l => !nopt 8 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma bank120root5 : ((stock120.drop 5).take 1).all (fun l => !nopt 8 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma bank120root6 : ((stock120.drop 6).take 1).all (fun l => !nopt 8 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma bank120root7 : ((stock120.drop 7).take 1).all (fun l => !nopt 8 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma bank120root8 : ((stock120.drop 8).take 1).all (fun l => !nopt 8 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma bank120root9 : ((stock120.drop 9).take 1).all (fun l => !nopt 8 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma end120 : (stock120.drop 10).all (fun l => !nopt 8 l)=true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma ex120 : excludes 8 v120.av = true := excludes_filter (all_next stock120 (fun l => !nopt 8 l) 0 1 bank120root0 (all_next stock120 (fun l => !nopt 8 l) 1 1 bank120root1 (all_next stock120 (fun l => !nopt 8 l) 2 1 bank120root2 (all_next stock120 (fun l => !nopt 8 l) 3 1 bank120root3 (all_next stock120 (fun l => !nopt 8 l) 4 1 bank120root4 (all_next stock120 (fun l => !nopt 8 l) 5 1 bank120root5 (all_next stock120 (fun l => !nopt 8 l) 6 1 bank120root6 (all_next stock120 (fun l => !nopt 8 l) 7 1 bank120root7 (all_next stock120 (fun l => !nopt 8 l) 8 1 bank120root8 (all_next stock120 (fun l => !nopt 8 l) 9 1 bank120root9 end120))))))))))
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma valid120 : v120.valid := by
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,ex120⟩
def v121 : Bank := ⟨(Nat.lor (Nat.shiftLeft (0x123058180b80052c) 64) 0xfc60f0001c00003f),0,63,7,[(Nat.lor (Nat.shiftLeft (0x1010100a800400) 64) 0x1c000000), (Nat.lor (Nat.shiftLeft (0x1020400801000004) 64) 0x7c00000000000000), (Nat.lor (Nat.shiftLeft (0x1030001009800000) 64) 0x60000000000030), (Nat.lor (Nat.shiftLeft (0x2fcfafe7f47ffbfb) 64) 0x839f0fffe3ffffff), (Nat.lor (Nat.shiftLeft (0x2fcfbfe7f67ffffb) 64) 0xfc00300000000000)]⟩
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma valid121 : v121.valid := by
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
def v122 : Bank := ⟨(Nat.lor (Nat.shiftLeft (0x27c42dc590745bea) 64) 0xff803f0000781fc0),6,63,7,[(Nat.lor (Nat.shiftLeft (0x40008010405200) 64) 0x781e00), (Nat.lor (Nat.shiftLeft (0x84204400340042) 64) 0x780000), (Nat.lor (Nat.shiftLeft (0xc4208010405200) 64) 0x380300000781e00), (Nat.lor (Nat.shiftLeft (0x1e3bdb3b6f8bad3d) 64) 0xfc00300000001e00), (Nat.lor (Nat.shiftLeft (0x2100040080200080) 64) 0x7c00000000000000), (Nat.lor (Nat.shiftLeft (0x2140048090405280) 64) 0x3ffcfffff87e1ff)]⟩
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma valid122 : v122.valid := by
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
def v123 : Bank := ⟨(Nat.lor (Nat.shiftLeft (0x3f6a8fa391437bb9) 64) 0xfc000fe00387dff0),4,63,8,[(Nat.lor (Nat.shiftLeft (0x40008010405200) 64) 0x387de00), (Nat.lor (Nat.shiftLeft (0x695795d6ebc8d6e) 64) 0xfc00000000001e00), (Nat.lor (Nat.shiftLeft (0x80a822200032011) 64) 0x7c000), (Nat.lor (Nat.shiftLeft (0x2140048090405280) 64) 0xf00000001c0), (Nat.lor (Nat.shiftLeft (0x3928040081020080) 64) 0x7c00000000000000)]⟩
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma valid123 : v123.valid := by
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
def v124 : Bank := ⟨(Nat.lor (Nat.shiftLeft (0x3f7b9fb3bfc3ffb9) 64) 0xfc000fe1e387dff0),4,63,8,[(Nat.lor (Nat.shiftLeft (0x40008010405200) 64) 0x387de00), (Nat.lor (Nat.shiftLeft (0x5110903ec0d600) 64) 0x1e387de00), (Nat.lor (Nat.shiftLeft (0x684794d423c0d6e) 64) 0xfc00000000001e00), (Nat.lor (Nat.shiftLeft (0x80b82222403a011) 64) 0x7c000), (Nat.lor (Nat.shiftLeft (0x1030001009800000) 64) 0x3fff0fe1ff8203f), (Nat.lor (Nat.shiftLeft (0x2140048090405280) 64) 0xf01e00001c0), (Nat.lor (Nat.shiftLeft (0x3928040081020080) 64) 0x7c00000000000000)]⟩
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma valid124 : v124.valid := by
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
def v125 : Bank := ⟨(Nat.lor (Nat.shiftLeft (0x37705d999bc05fac) 64) 0xfc000fffff803fff),0,63,8,[(Nat.lor (Nat.shiftLeft (0x1050180a800404) 64) 0x3fff01ffc7fe00f), (Nat.lor (Nat.shiftLeft (0x40008010405200) 64) 0x3803e00), (Nat.lor (Nat.shiftLeft (0xe8fbb67663fad7b) 64) 0xfc00000000001e00), (Nat.lor (Nat.shiftLeft (0x1030001009800000) 64) 0xe003800030), (Nat.lor (Nat.shiftLeft (0x2140048090405280) 64) 0xf01e00001c0), (Nat.lor (Nat.shiftLeft (0x3120440881000084) 64) 0x7c00000000000000)]⟩
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma valid125 : v125.valid := by
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
def v126 : Bank := ⟨(Nat.lor (Nat.shiftLeft (0x37701d919bc05fa8) 64) 0xffe03fe1e3801ff0),4,63,8,[(Nat.lor (Nat.shiftLeft (0x1010100a800400) 64) 0x1e0000000), (Nat.lor (Nat.shiftLeft (0x40008010405200) 64) 0x3801e00), (Nat.lor (Nat.shiftLeft (0xe8ffb6f663fad7f) 64) 0xfc00300000001e00), (Nat.lor (Nat.shiftLeft (0x1030001009800000) 64) 0x7fc0fe1fffe03f), (Nat.lor (Nat.shiftLeft (0x2140048090405280) 64) 0x3800f01e00001c0), (Nat.lor (Nat.shiftLeft (0x3120040081000080) 64) 0x7c00000000000000), (Nat.lor (Nat.shiftLeft (0x3120040081000080) 64) 0x7fe0300000000000)]⟩
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma valid126 : v126.valid := by
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
def v127 : Bank := ⟨(Nat.lor (Nat.shiftLeft (0x2f4acfab90437bbd) 64) 0xfc000f1e0007ffcf),0,63,8,[(Nat.lor (Nat.shiftLeft (0x40008010405200) 64) 0x7fe00), (Nat.lor (Nat.shiftLeft (0x80a822200032011) 64) 0x7c000), (Nat.lor (Nat.shiftLeft (0x16b539556fbc8d6a) 64) 0xfc00000000001e00), (Nat.lor (Nat.shiftLeft (0x2140048090405280) 64) 0xf00000001c0), (Nat.lor (Nat.shiftLeft (0x2908440880020084) 64) 0x7c00000000000000)]⟩
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma valid127 : v127.valid := by
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
def v128 : Bank := ⟨(Nat.lor (Nat.shiftLeft (0x3f7b9fb3bfc3ffb9) 64) 0xfc000fe1e387dff0),4,63,8,[(Nat.lor (Nat.shiftLeft (0x40008010405200) 64) 0x387de00), (Nat.lor (Nat.shiftLeft (0x684794d423c0d6e) 64) 0xfc00000000001e00), (Nat.lor (Nat.shiftLeft (0x81b92322e83a411) 64) 0x1e007c000), (Nat.lor (Nat.shiftLeft (0x1030001009800000) 64) 0x3fff0fe1ff8203f), (Nat.lor (Nat.shiftLeft (0x2140048090405280) 64) 0xf01e00001c0), (Nat.lor (Nat.shiftLeft (0x3928040081020080) 64) 0x7c00000000000000)]⟩
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma valid128 : v128.valid := by
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
def v129 : Bank := ⟨(Nat.lor (Nat.shiftLeft (0x3d7b17b3bfc3de80) 64) 0x7c000fe1e387de00),9,73,8,[(Nat.lor (Nat.shiftLeft (0x1110102e808400) 64) 0x1e0000000), (Nat.lor (Nat.shiftLeft (0x2c4e8cc507c737f) 64) 0x83fff01e1fffffff), (Nat.lor (Nat.shiftLeft (0x400110102000c00) 64) 0x7ffff01e1c783fff), (Nat.lor (Nat.shiftLeft (0x402032300010800) 64) 0xfe000000000), (Nat.lor (Nat.shiftLeft (0x1030001009800000) 64) 0xe003800000), (Nat.lor (Nat.shiftLeft (0x23c4ecccd07c73ff) 64) 0x80000f01e0000000), (Nat.lor (Nat.shiftLeft (0x3928040081020080) 64) 0x7c00000000000000)]⟩
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma valid129 : v129.valid := by
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
def v130 : Bank := ⟨(Nat.lor (Nat.shiftLeft (0x2bccec88906673ff) 64) 0xff9ff000007fffcf),44,64,8,[(Nat.lor (Nat.shiftLeft (0x40408810405204) 64) 0xc000007ffe0f), (Nat.lor (Nat.shiftLeft (0x84200000240042) 64) 0x780000), (Nat.lor (Nat.shiftLeft (0x200080000000128) 64) 0xfc603fffff801e30), (Nat.lor (Nat.shiftLeft (0x2140048090405280) 64) 0x3800000000001c0), (Nat.lor (Nat.shiftLeft (0x21c4248090405280) 64) 0x3ffffffff8001f0), (Nat.lor (Nat.shiftLeft (0x2908440880220084) 64) 0x7c00000000000000)]⟩
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma valid130 : v130.valid := by
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
def v131 : Bank := ⟨(Nat.lor (Nat.shiftLeft (0x3d7b57bbbfc3de84) 64) 0x7fffffffff87fe00),37,71,9,[(Nat.lor (Nat.shiftLeft (0x1110102e808400) 64) 0x1fc000000), (Nat.lor (Nat.shiftLeft (0x40008010405200) 64) 0x387fe00), (Nat.lor (Nat.shiftLeft (0x400110102000c00) 64) 0x7c00300000001e00), (Nat.lor (Nat.shiftLeft (0x1030001009800000) 64) 0x6000e003f801ff), (Nat.lor (Nat.shiftLeft (0x23c4acc4d07c73fb) 64) 0x83ffff01e0000000), (Nat.lor (Nat.shiftLeft (0x23c4ecccd07c73ff) 64) 0x83ffff1ffc002000), (Nat.lor (Nat.shiftLeft (0x3bacec4cc13e21ff) 64) 0xfc00000000000000)]⟩
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma valid131 : v131.valid := by
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
def v132 : Bank := ⟨(Nat.lor (Nat.shiftLeft (0x3dff37f7fffbde80) 64) 0x7fff3fe1e3ffde00),55,88,9,[(Nat.lor (Nat.shiftLeft (0x40008010405200) 64) 0x3ffde00), (Nat.lor (Nat.shiftLeft (0x84204440380000) 64) 0x780000), (Nat.lor (Nat.shiftLeft (0x400110102000c00) 64) 0x7c00300000001e00), (Nat.lor (Nat.shiftLeft (0x1230c8180984217f) 64) 0x806000e003800000), (Nat.lor (Nat.shiftLeft (0x21511490fec8d680) 64) 0x380cf1ffc0021ff), (Nat.lor (Nat.shiftLeft (0x21c4248090405280) 64) 0x3ffff1ffc0021ff), (Nat.lor (Nat.shiftLeft (0x3b28cc08812621ff) 64) 0xfc00000000000000)]⟩
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma valid132 : v132.valid := by
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
def v133 : Bank := ⟨(Nat.lor (Nat.shiftLeft (0x37701dd5dbfc5fea) 64) 0xfc000fe1e3f81ff0),4,63,8,[(Nat.lor (Nat.shiftLeft (0x1010544abc0442) 64) 0x1e0780000), (Nat.lor (Nat.shiftLeft (0x40008010405200) 64) 0x3f81e00), (Nat.lor (Nat.shiftLeft (0xe8ffb2b2603ad3d) 64) 0xfc00000000001e00), (Nat.lor (Nat.shiftLeft (0x1030001009800000) 64) 0x3fff0fe1f87e03f), (Nat.lor (Nat.shiftLeft (0x2140048090405280) 64) 0xf01e00001c0), (Nat.lor (Nat.shiftLeft (0x3120040081200080) 64) 0x7c00000000000000)]⟩
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma valid133 : v133.valid := by
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
def v134 : Bank := ⟨(Nat.lor (Nat.shiftLeft (0x357055999bc05e84) 64) 0x7c000fffff803e00),9,73,8,[(Nat.lor (Nat.shiftLeft (0x1010100a800400) 64) 0x1fc000000), (Nat.lor (Nat.shiftLeft (0x400010100000800) 64) 0xffe00000000), (Nat.lor (Nat.shiftLeft (0x400110102000c00) 64) 0x7ffff000007fdfff), (Nat.lor (Nat.shiftLeft (0xacfaae6747ff37b) 64) 0x83fff00003ffffff), (Nat.lor (Nat.shiftLeft (0x1030001009800000) 64) 0xe003800000), (Nat.lor (Nat.shiftLeft (0x2bcfaee6f47ff3fb) 64) 0x80000f01e0000000), (Nat.lor (Nat.shiftLeft (0x3120440881000084) 64) 0x7c00000000000000)]⟩
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma valid134 : v134.valid := by
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
def v135 : Bank := ⟨(Nat.lor (Nat.shiftLeft (0x33701c909bc057a8) 64) 0xffe03001e3801ff0),4,63,8,[(Nat.lor (Nat.shiftLeft (0x1010100a800400) 64) 0x1e0000000), (Nat.lor (Nat.shiftLeft (0x40008010405200) 64) 0x3801e00), (Nat.lor (Nat.shiftLeft (0xe8feb6f643fa97f) 64) 0x801fcffe1c7fe1ff), (Nat.lor (Nat.shiftLeft (0xe8ffb6f663fad7f) 64) 0xfc00300000001e00), (Nat.lor (Nat.shiftLeft (0x1030001009800000) 64) 0x7fcffe1fffe03f), (Nat.lor (Nat.shiftLeft (0x2140048090405280) 64) 0x3800001e00001c0), (Nat.lor (Nat.shiftLeft (0x3120040081000080) 64) 0x7c00000000000000)]⟩
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma valid135 : v135.valid := by
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
def v136 : Bank := ⟨(Nat.lor (Nat.shiftLeft (0x2fceafe790777bfb) 64) 0xff9f3f00007fdfc0),6,63,9,[(Nat.lor (Nat.shiftLeft (0x40008010405200) 64) 0x7fde00), (Nat.lor (Nat.shiftLeft (0x84200000000000) 64) 0x39f300000000000), (Nat.lor (Nat.shiftLeft (0x80a822200032011) 64) 0x1f00000007c000), (Nat.lor (Nat.shiftLeft (0x163159196f888d2c) 64) 0xfc00300000001e00), (Nat.lor (Nat.shiftLeft (0x2140048090405280) 64) 0x3e0cfffff8021ff), (Nat.lor (Nat.shiftLeft (0x2908040080220080) 64) 0x7c00000000000000)]⟩
def stock136 := v136.av.sublists.filter (viable 9)
def xxv136p0 := expand 8 ((stock136.drop 0).take 1)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma xxv136p0c0 : ((xxv136p0.drop 0).take 1).all (fun l => !nopt 8 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma xxv136p0c1 : ((xxv136p0.drop 1).take 3).all (fun l => !nopt 8 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma xxv136p0c2 : ((xxv136p0.drop 4).take 2).all (fun l => !nopt 8 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma xxv136p0c3 : ((xxv136p0.drop 6).take 2).all (fun l => !nopt 8 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma xxv136p0c4 : ((xxv136p0.drop 8).take 2).all (fun l => !nopt 8 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma xxv136p0c5 : ((xxv136p0.drop 10).take 3).all (fun l => !nopt 8 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma xxv136p0c6 : ((xxv136p0.drop 13).take 3).all (fun l => !nopt 8 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma xxv136p0c7 : ((xxv136p0.drop 16).take 2).all (fun l => !nopt 8 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma xxv136p0c8 : ((xxv136p0.drop 18).take 2).all (fun l => !nopt 8 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma xxv136p0c9 : ((xxv136p0.drop 20).take 2).all (fun l => !nopt 8 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma xxv136p0c10 : ((xxv136p0.drop 22).take 3).all (fun l => !nopt 8 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma xxv136p0c11 : ((xxv136p0.drop 25).take 3).all (fun l => !nopt 8 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma xxv136p0c12 : ((xxv136p0.drop 28).take 4).all (fun l => !nopt 8 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma xxv136p0c13 : ((xxv136p0.drop 32).take 4).all (fun l => !nopt 8 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma xxv136p0c14 : ((xxv136p0.drop 36).take 1).all (fun l => !nopt 8 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma xxv136p0tail : (xxv136p0.drop 37).all (fun l => !nopt 8 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma xxv136p0all : xxv136p0.all (fun l => !nopt 8 l) = true := (all_next xxv136p0 (fun l => !nopt 8 l) 0 1 xxv136p0c0 (all_next xxv136p0 (fun l => !nopt 8 l) 1 3 xxv136p0c1 (all_next xxv136p0 (fun l => !nopt 8 l) 4 2 xxv136p0c2 (all_next xxv136p0 (fun l => !nopt 8 l) 6 2 xxv136p0c3 (all_next xxv136p0 (fun l => !nopt 8 l) 8 2 xxv136p0c4 (all_next xxv136p0 (fun l => !nopt 8 l) 10 3 xxv136p0c5 (all_next xxv136p0 (fun l => !nopt 8 l) 13 3 xxv136p0c6 (all_next xxv136p0 (fun l => !nopt 8 l) 16 2 xxv136p0c7 (all_next xxv136p0 (fun l => !nopt 8 l) 18 2 xxv136p0c8 (all_next xxv136p0 (fun l => !nopt 8 l) 20 2 xxv136p0c9 (all_next xxv136p0 (fun l => !nopt 8 l) 22 3 xxv136p0c10 (all_next xxv136p0 (fun l => !nopt 8 l) 25 3 xxv136p0c11 (all_next xxv136p0 (fun l => !nopt 8 l) 28 4 xxv136p0c12 (all_next xxv136p0 (fun l => !nopt 8 l) 32 4 xxv136p0c13 (all_next xxv136p0 (fun l => !nopt 8 l) 36 1 xxv136p0c14 xxv136p0tail)))))))))))))))
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma bank136root0 : ((stock136.drop 0).take 1).all (fun l => !nopt 9 l) = true := expand_refute 7 _ (by decide +kernel) xxv136p0all
def xxv136p1 := expand 8 ((stock136.drop 1).take 1)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma xxv136p1c0 : ((xxv136p1.drop 0).take 1).all (fun l => !nopt 8 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma xxv136p1c1 : ((xxv136p1.drop 1).take 4).all (fun l => !nopt 8 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma xxv136p1c2 : ((xxv136p1.drop 5).take 5).all (fun l => !nopt 8 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma xxv136p1c3 : ((xxv136p1.drop 10).take 1).all (fun l => !nopt 8 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma xxv136p1c4 : ((xxv136p1.drop 11).take 1).all (fun l => !nopt 8 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma xxv136p1c5 : ((xxv136p1.drop 12).take 1).all (fun l => !nopt 8 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma xxv136p1c6 : ((xxv136p1.drop 13).take 1).all (fun l => !nopt 8 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma xxv136p1c7 : ((xxv136p1.drop 14).take 1).all (fun l => !nopt 8 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma xxv136p1c8 : ((xxv136p1.drop 15).take 1).all (fun l => !nopt 8 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma xxv136p1c9 : ((xxv136p1.drop 16).take 5).all (fun l => !nopt 8 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma xxv136p1c10 : ((xxv136p1.drop 21).take 5).all (fun l => !nopt 8 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma xxv136p1c11 : ((xxv136p1.drop 26).take 3).all (fun l => !nopt 8 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma xxv136p1c12 : ((xxv136p1.drop 29).take 4).all (fun l => !nopt 8 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma xxv136p1c13 : ((xxv136p1.drop 33).take 3).all (fun l => !nopt 8 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma xxv136p1c14 : ((xxv136p1.drop 36).take 1).all (fun l => !nopt 8 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma xxv136p1c15 : ((xxv136p1.drop 37).take 2).all (fun l => !nopt 8 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma xxv136p1c16 : ((xxv136p1.drop 39).take 5).all (fun l => !nopt 8 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma xxv136p1c17 : ((xxv136p1.drop 44).take 4).all (fun l => !nopt 8 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma xxv136p1c18 : ((xxv136p1.drop 48).take 3).all (fun l => !nopt 8 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma xxv136p1c19 : ((xxv136p1.drop 51).take 8).all (fun l => !nopt 8 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma xxv136p1c20 : ((xxv136p1.drop 59).take 3).all (fun l => !nopt 8 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma xxv136p1tail : (xxv136p1.drop 62).all (fun l => !nopt 8 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma xxv136p1all : xxv136p1.all (fun l => !nopt 8 l) = true := (all_next xxv136p1 (fun l => !nopt 8 l) 0 1 xxv136p1c0 (all_next xxv136p1 (fun l => !nopt 8 l) 1 4 xxv136p1c1 (all_next xxv136p1 (fun l => !nopt 8 l) 5 5 xxv136p1c2 (all_next xxv136p1 (fun l => !nopt 8 l) 10 1 xxv136p1c3 (all_next xxv136p1 (fun l => !nopt 8 l) 11 1 xxv136p1c4 (all_next xxv136p1 (fun l => !nopt 8 l) 12 1 xxv136p1c5 (all_next xxv136p1 (fun l => !nopt 8 l) 13 1 xxv136p1c6 (all_next xxv136p1 (fun l => !nopt 8 l) 14 1 xxv136p1c7 (all_next xxv136p1 (fun l => !nopt 8 l) 15 1 xxv136p1c8 (all_next xxv136p1 (fun l => !nopt 8 l) 16 5 xxv136p1c9 (all_next xxv136p1 (fun l => !nopt 8 l) 21 5 xxv136p1c10 (all_next xxv136p1 (fun l => !nopt 8 l) 26 3 xxv136p1c11 (all_next xxv136p1 (fun l => !nopt 8 l) 29 4 xxv136p1c12 (all_next xxv136p1 (fun l => !nopt 8 l) 33 3 xxv136p1c13 (all_next xxv136p1 (fun l => !nopt 8 l) 36 1 xxv136p1c14 (all_next xxv136p1 (fun l => !nopt 8 l) 37 2 xxv136p1c15 (all_next xxv136p1 (fun l => !nopt 8 l) 39 5 xxv136p1c16 (all_next xxv136p1 (fun l => !nopt 8 l) 44 4 xxv136p1c17 (all_next xxv136p1 (fun l => !nopt 8 l) 48 3 xxv136p1c18 (all_next xxv136p1 (fun l => !nopt 8 l) 51 8 xxv136p1c19 (all_next xxv136p1 (fun l => !nopt 8 l) 59 3 xxv136p1c20 xxv136p1tail)))))))))))))))))))))
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma bank136root1 : ((stock136.drop 1).take 1).all (fun l => !nopt 9 l) = true := expand_refute 7 _ (by decide +kernel) xxv136p1all
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma end136 : (stock136.drop 2).all (fun l => !nopt 9 l)=true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma ex136 : excludes 9 v136.av = true := excludes_filter (all_next stock136 (fun l => !nopt 9 l) 0 1 bank136root0 (all_next stock136 (fun l => !nopt 9 l) 1 1 bank136root1 end136))
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma valid136 : v136.valid := by
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,ex136⟩
def banks : List Bank := [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19, v20, v21, v22, v23, v24, v25, v26, v27, v28, v29, v30, v31, v32, v33, v34, v35, v36, v37, v38, v39, v40, v41, v42, v43, v44, v45, v46, v47, v48, v49, v50, v51, v52, v53, v54, v55, v56, v57, v58, v59, v60, v61, v62, v63, v64, v65, v66, v67, v68, v69, v70, v71, v72, v73, v74, v75, v76, v77, v78, v79, v80, v81, v82, v83, v84, v85, v86, v87, v88, v89, v90, v91, v92, v93, v94, v95, v96, v97, v98, v99, v100, v101, v102, v103, v104, v105, v106, v107, v108, v109, v110, v111, v112, v113, v114, v115, v116, v117, v118, v119, v120, v121, v122, v123, v124, v125, v126, v127, v128, v129, v130, v131, v132, v133, v134, v135, v136]
theorem certificates : ∀ b ∈ banks, b.valid := by
  intro b hb
  simp only [banks,List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact valid0
  · exact valid1
  · exact valid2
  · exact valid3
  · exact valid4
  · exact valid5
  · exact valid6
  · exact valid7
  · exact valid8
  · exact valid9
  · exact valid10
  · exact valid11
  · exact valid12
  · exact valid13
  · exact valid14
  · exact valid15
  · exact valid16
  · exact valid17
  · exact valid18
  · exact valid19
  · exact valid20
  · exact valid21
  · exact valid22
  · exact valid23
  · exact valid24
  · exact valid25
  · exact valid26
  · exact valid27
  · exact valid28
  · exact valid29
  · exact valid30
  · exact valid31
  · exact valid32
  · exact valid33
  · exact valid34
  · exact valid35
  · exact valid36
  · exact valid37
  · exact valid38
  · exact valid39
  · exact valid40
  · exact valid41
  · exact valid42
  · exact valid43
  · exact valid44
  · exact valid45
  · exact valid46
  · exact valid47
  · exact valid48
  · exact valid49
  · exact valid50
  · exact valid51
  · exact valid52
  · exact valid53
  · exact valid54
  · exact valid55
  · exact valid56
  · exact valid57
  · exact valid58
  · exact valid59
  · exact valid60
  · exact valid61
  · exact valid62
  · exact valid63
  · exact valid64
  · exact valid65
  · exact valid66
  · exact valid67
  · exact valid68
  · exact valid69
  · exact valid70
  · exact valid71
  · exact valid72
  · exact valid73
  · exact valid74
  · exact valid75
  · exact valid76
  · exact valid77
  · exact valid78
  · exact valid79
  · exact valid80
  · exact valid81
  · exact valid82
  · exact valid83
  · exact valid84
  · exact valid85
  · exact valid86
  · exact valid87
  · exact valid88
  · exact valid89
  · exact valid90
  · exact valid91
  · exact valid92
  · exact valid93
  · exact valid94
  · exact valid95
  · exact valid96
  · exact valid97
  · exact valid98
  · exact valid99
  · exact valid100
  · exact valid101
  · exact valid102
  · exact valid103
  · exact valid104
  · exact valid105
  · exact valid106
  · exact valid107
  · exact valid108
  · exact valid109
  · exact valid110
  · exact valid111
  · exact valid112
  · exact valid113
  · exact valid114
  · exact valid115
  · exact valid116
  · exact valid117
  · exact valid118
  · exact valid119
  · exact valid120
  · exact valid121
  · exact valid122
  · exact valid123
  · exact valid124
  · exact valid125
  · exact valid126
  · exact valid127
  · exact valid128
  · exact valid129
  · exact valid130
  · exact valid131
  · exact valid132
  · exact valid133
  · exact valid134
  · exact valid135
  · exact valid136
def routeKey (k : Nat) (l : List Nat) : Nat := l.foldl (fun t w => let z := w % 1000000007; (t + z*z*z) % 1000000007) ((k*24107) % 1000000007)
def bucket0 : List (Nat × Nat) := [(68103232, 0), (86987264, 0), (113109376, 3), (197207680, 104), (262452992, 0), (263309888, 0), (266462016, 21), (279257152, 0), (285855552, 0), (292588480, 3), (293692608, 3), (294399680, 37), (312019456, 7), (324488320, 3), (350258816, 0), (364447488, 3), (368763264, 1), (434561408, 3), (542453568, 0), (582660928, 3), (584218752, 79), (668986688, 3), (670206464, 67), (701854208, 3), (703591936, 3), (709184128, 4), (733284096, 3), (801372800, 0), (814536704, 1), (829269504, 0), (921744064, 0), (979037056, 3)]
def bucket1 : List (Nat × Nat) := [(343297, 0), (8066049, 3), (22506241, 2), (26378113, 30), (50283777, 0), (103787201, 3), (131473217, 0), (145694657, 0), (148242881, 0), (152980417, 3), (178277313, 120), (183186561, 3), (235063489, 3), (264912193, 3), (349225537, 0), (371133633, 3), (380954369, 7), (397005057, 0), (432133249, 1), (453570945, 16), (478286081, 3), (488431553, 3), (498057985, 0), (498872129, 3), (533712449, 3), (608149825, 3), (671323265, 28), (674750977, 0), (754230977, 1), (827996289, 3), (832887361, 41), (852224705, 17), (872702593, 0), (901414081, 3), (934236801, 3), (948750273, 0)]
def bucket2 : List (Nat × Nat) := [(10411138, 3), (48606210, 124), (53226370, 69), (132625730, 3), (160598210, 33), (221585730, 0), (224468930, 0), (226116994, 3), (239317570, 10), (267841602, 3), (273205442, 45), (300561218, 3), (320959106, 0), (382576002, 0), (411590402, 3), (508468930, 0), (518264578, 3), (604291138, 33), (617712322, 0), (637351042, 3), (674586882, 117), (721753026, 5), (797201474, 0), (798282306, 3), (818123650, 3), (818945026, 37), (880418370, 3)]
def bucket3 : List (Nat × Nat) := [(31380355, 0), (39284035, 133), (111113603, 33), (118683395, 3), (175228419, 5), (193284803, 4), (209746435, 0), (216485187, 21), (242856451, 20), (267392323, 0), (269910467, 16), (311426883, 3), (417568771, 3), (419425667, 0), (436541571, 3), (487662787, 28), (532611395, 3), (570570499, 1), (578403587, 3), (625678211, 7), (626945091, 3), (644968835, 7), (695427843, 7), (702822659, 120), (735124355, 33), (760411331, 3), (802556931, 0), (836910915, 124), (881493635, 3), (884387267, 33), (895678979, 3), (978116291, 0)]
def bucket4 : List (Nat × Nat) := [(40428868, 23), (48735620, 3), (77578244, 3), (113961732, 4), (115586756, 0), (133829828, 0), (174483588, 23), (208702276, 45), (221704068, 3), (233735428, 3), (289719812, 3), (307717188, 4), (347087236, 8), (362526596, 21), (385140228, 0), (405341508, 3), (407398340, 0), (461429508, 7), (461578180, 32), (496581316, 21), (657171076, 0), (670789444, 129), (747933380, 3), (750662340, 3), (825106564, 3), (865601092, 3), (920912196, 3), (963831428, 40), (972130052, 58), (984622276, 3)]
def bucket5 : List (Nat × Nat) := [(30329861, 3), (32824709, 7), (52439813, 0), (70936709, 4), (112493189, 2), (239036101, 3), (335210053, 0), (359887557, 0), (372038405, 33), (430645509, 33), (431777541, 61), (447258117, 0), (492790341, 3), (562441925, 3), (588564037, 3), (605847493, 0), (638319493, 93), (643228741, 0), (825713477, 44), (835972229, 3), (861120901, 2), (864334533, 0), (870956549, 3), (885766853, 2)]
def bucket6 : List (Nat × Nat) := [(10437894, 3), (42839558, 21), (47501958, 3), (62220998, 3), (63257414, 3), (67940422, 17), (70030790, 21), (102347462, 14), (113546630, 1), (113798278, 0), (152938502, 21), (154301126, 22), (169232262, 125), (175863174, 2), (178866118, 7), (212379142, 116), (307790022, 3), (312920838, 7), (338272070, 29), (345281926, 3), (430332806, 0), (475797958, 28), (497960902, 2), (567342534, 24), (586218886, 11), (692872710, 0), (740181318, 3), (740366854, 3), (819580678, 0), (843304454, 21), (856409030, 7), (887071942, 21), (915016134, 7), (939666438, 3), (957978502, 0), (985974854, 0), (997798726, 58)]
def bucket7 : List (Nat × Nat) := [(26060423, 0), (72316295, 3), (98601671, 10), (206910023, 131), (232656391, 10), (251905863, 3), (258857799, 3), (294721095, 41), (361771847, 3), (395594375, 3), (444935943, 0), (492817735, 3), (520418951, 3), (549175495, 3), (565913159, 0), (591721095, 3), (698815943, 3), (748660103, 45), (813775303, 0), (829677639, 3), (832634567, 3), (858030663, 64), (868326535, 7), (983923591, 29)]
def bucket8 : List (Nat × Nat) := [(20959880, 4), (115901576, 3), (118667592, 14), (178107208, 0), (185520520, 0), (186015496, 3), (222043464, 3), (254591944, 5), (280778760, 37), (298517000, 0), (311009992, 3), (314300424, 2), (324639112, 3), (357525256, 3), (379706760, 3), (382171208, 3), (508777800, 17), (581521032, 16), (583788936, 3), (587126792, 3), (602298888, 3), (623442376, 88), (648255112, 3), (705693768, 22), (736924488, 0), (778889800, 3), (862817416, 0), (869827272, 3), (902116680, 3), (914760968, 6), (958794184, 26), (970714184, 31), (970884424, 94), (990843144, 3)]
def bucket9 : List (Nat × Nat) := [(6031113, 0), (15535369, 3), (66821897, 3), (78266953, 11), (135219273, 3), (167001289, 4), (221442569, 3), (234035977, 2), (235636425, 68), (260449161, 3), (285125513, 3), (297268681, 108), (301056009, 4), (307613385, 3), (312707209, 21), (410443977, 0), (553032905, 3), (579379529, 10), (601502537, 45), (634312777, 3), (646017161, 3), (686812361, 52), (765174473, 3), (776451209, 0), (819266441, 41), (853087113, 3), (865907017, 0), (937032841, 13), (970290633, 3)]
def bucket10 : List (Nat × Nat) := [(90359434, 0), (127349514, 3), (211671754, 3), (237400458, 3), (246506826, 3), (278322826, 3), (389039818, 3), (402532874, 3), (477875402, 3), (507141066, 3), (526632906, 121), (534665098, 33), (551192522, 3), (592537546, 3), (640446922, 3), (643212938, 0), (670056970, 5), (688113354, 9), (689516618, 0), (741568138, 48), (762420490, 0), (772792266, 21), (777279562, 42), (798815626, 3), (805324106, 37), (816865546, 0), (931217034, 29), (977058890, 33), (989329162, 3), (996380426, 112)]
def bucket11 : List (Nat × Nat) := [(51975947, 7), (76788683, 3), (98051211, 3), (170279947, 3), (244724171, 3), (256004555, 7), (288341259, 16), (302435595, 2), (332011147, 3), (388385163, 135), (500637067, 45), (506093579, 35), (577802123, 14), (581513995, 3), (589001291, 1), (589252939, 21), (598515915, 3), (647779147, 4), (652166859, 0), (671921547, 28), (691546635, 4), (745987915, 0), (784994507, 0), (794549771, 3), (825601355, 4), (848889931, 3), (905787467, 124), (973579275, 0), (979947851, 3)]
def bucket12 : List (Nat × Nat) := [(20053708, 3), (46778572, 2), (62846348, 3), (66256396, 3), (126494476, 0), (137353292, 3), (200069068, 3), (282082060, 46), (306047756, 3), (382631116, 33), (396195788, 3), (501249548, 3), (528034380, 8), (589131788, 7), (598764748, 17), (632603788, 0), (704574284, 3), (734312460, 3), (771052172, 0), (784681292, 0), (851736588, 45), (933593868, 15)]
def bucket13 : List (Nat × Nat) := [(194838861, 1), (264138573, 3), (311591757, 3), (405592461, 7), (406773581, 3), (425357197, 11), (475577549, 3), (504424333, 3), (513892813, 73), (711699277, 69), (730046605, 124), (769841165, 3), (826980941, 2), (865075149, 3), (867001741, 7), (947404109, 0), (984232461, 21)]
def bucket14 : List (Nat × Nat) := [(13722062, 3), (17017998, 0), (23750926, 3), (33225614, 20), (54818254, 21), (99925710, 1), (112624974, 0), (197296910, 36), (232089998, 0), (250977934, 19), (257710862, 3), (277648270, 130), (325328014, 0), (331351630, 36), (333885646, 1), (391421070, 0), (413285006, 3), (425582158, 44), (433636366, 0), (441301838, 36), (446949838, 22), (493349070, 10), (553721614, 24), (769876430, 44), (795962382, 3), (885898638, 3), (906381454, 3), (931027406, 0), (962125198, 3), (999698254, 45)]
def bucket15 : List (Nat × Nat) := [(7420367, 3), (12305999, 2), (16146447, 3), (247088591, 33), (279960271, 5), (289444879, 3), (294986703, 11), (295388623, 3), (350316623, 7), (365986767, 3), (397212239, 3), (401221519, 134), (439921167, 111), (543221455, 0), (577266959, 4), (621340239, 0), (637035663, 0), (642557263, 30), (684529807, 3), (763743631, 0), (800571983, 7), (859179087, 7), (874981455, 0), (934564687, 3)]
def bucket16 : List (Nat × Nat) := [(8297808, 33), (28919952, 0), (49198864, 3), (54028624, 82), (65653776, 0), (196068816, 3), (232230672, 33), (238884048, 66), (262973776, 45), (293470672, 7), (361945616, 3), (393727632, 4), (428505168, 2), (452390736, 3), (466121680, 5), (523995024, 0), (534339728, 0), (538267408, 0), (573505872, 3), (720307536, 10), (731459216, 7), (769306256, 3), (779759248, 3), (783246032, 3), (793952208, 3), (860244560, 98), (861039120, 0), (937830352, 0), (938351440, 0)]
def bucket17 : List (Nat × Nat) := [(2685393, 21), (13723345, 118), (62830545, 14), (76235985, 54), (92289937, 0), (117398609, 106), (150504529, 0), (180559057, 23), (182038097, 112), (299586385, 0), (336718353, 134), (337690129, 33), (359560977, 0), (401814929, 0), (406146257, 3), (428514129, 10), (438398097, 3), (479980433, 45), (505951505, 0), (563708753, 3), (673840529, 33), (679015953, 3), (729478481, 3), (781502417, 3), (874861969, 7), (964466513, 0), (994446737, 0)]
def bucket18 : List (Nat × Nat) := [(11573650, 7), (60202002, 3), (69427474, 1), (116555602, 7), (142096594, 3), (165605522, 3), (198470610, 45), (229288466, 3), (271407122, 0), (286034578, 21), (313054162, 3), (345885970, 114), (383827986, 21), (420604882, 3), (450299538, 3), (455266578, 7), (497195858, 3), (524921362, 0), (542287762, 3), (615111506, 135), (622522194, 0), (751878802, 0), (767019538, 27), (779990290, 0), (806921554, 7), (847314258, 4), (874505490, 4), (898647890, 0), (918272978, 0), (951032210, 3)]
def bucket19 : List (Nat × Nat) := [(39219347, 112), (77615571, 2), (82122963, 50), (95219475, 3), (145037203, 6), (152236883, 3), (195895763, 0), (208175187, 23), (217344083, 3), (222485779, 3), (274720339, 16), (287517011, 3), (333202771, 3), (446731731, 0), (492472659, 35), (495355475, 3), (499205587, 3), (530272915, 21), (538268691, 0), (574351123, 44), (575380371, 1), (596319635, 98), (599944787, 3), (671171475, 3), (742978579, 3), (768074963, 45)]
def bucket20 : List (Nat × Nat) := [(4924308, 1), (45057620, 28), (58925780, 0), (77654100, 0), (81277140, 3), (84434964, 5), (102374100, 7), (107635348, 21), (155640724, 0), (284554708, 33), (347696148, 0), (481567764, 0), (536118996, 7), (596329812, 0), (601414164, 102), (620610644, 66), (628254356, 0), (632247764, 3), (658021588, 36), (682906836, 38), (739039380, 3), (755414932, 29), (770441364, 24), (793052884, 3), (810579924, 21), (876676180, 134), (928914388, 3), (931102356, 0), (947746836, 3), (979811924, 7), (990490196, 3), (994825172, 21)]
def bucket21 : List (Nat × Nat) := [(543509, 3), (22109653, 10), (37634581, 36), (70657429, 0), (74525333, 3), (81516245, 3), (92672341, 33), (182276885, 0), (219010709, 0), (223013845, 18), (240233365, 0), (240448405, 0), (424023253, 36), (446682261, 3), (448094485, 3), (470316117, 0), (485541333, 3), (497092501, 9), (504374613, 130), (541108437, 3), (563764693, 0), (606668309, 50), (658633429, 112), (664719253, 98), (676782229, 0), (678475413, 3), (691624341, 0), (734833173, 3), (738428437, 45), (799265685, 0), (812062357, 3), (865946005, 33), (885481365, 3), (906355029, 3), (923785813, 3), (955550549, 132), (980799253, 3), (996602773, 0)]
def bucket22 : List (Nat × Nat) := [(28319638, 3), (35826390, 0), (63235350, 14), (110869206, 3), (156042326, 23), (170192022, 3), (175288854, 3), (183675990, 36), (210620950, 3), (242872790, 3), (245149654, 104), (266347990, 10), (303603350, 0), (317730710, 36), (344829142, 3), (366126870, 3), (402680470, 21), (448587286, 3), (473814934, 33), (478140054, 21), (483490646, 3), (543182934, 3), (558638230, 16), (567744598, 76), (696631382, 56), (724603990, 0), (782853654, 2), (801593302, 3), (809100054, 33), (811164694, 7), (869283606, 0), (965820950, 24)]
def bucket23 : List (Nat × Nat) := [(13886551, 40), (56787927, 0), (65304855, 5), (90509271, 4), (91689623, 3), (99196375, 0), (168946007, 36), (176252951, 0), (181610071, 0), (220474583, 3), (235024151, 6), (280754967, 0), (357447959, 3), (383591319, 3), (413787351, 3), (421294103, 21), (489700119, 45), (491490007, 5), (544882135, 1), (584464983, 0), (740125335, 3), (747559191, 17), (750797911, 3), (819002775, 36), (830061591, 3), (859282647, 21), (891081559, 3), (974754647, 3)]
def bucket24 : List (Nat × Nat) := [(10395672, 2), (21818776, 3), (112418584, 75), (127759896, 0), (132918616, 3), (137677464, 3), (142507224, 3), (148912728, 0), (197622296, 33), (240449688, 0), (294479576, 7), (298394136, 6), (334747608, 4), (344124952, 0), (395667288, 99), (404861528, 3), (414550488, 3), (433790552, 0), (470908248, 0), (472651800, 3), (527203032, 33), (547453272, 3), (564416472, 9), (620491864, 21), (692798744, 3), (708221336, 36), (759007512, 3), (769695000, 5), (842276056, 36), (851253272, 2), (890672216, 3), (900566872, 33), (922186392, 13), (927225816, 21), (942181272, 109), (970895960, 33), (995653016, 3)]
def bucket25 : List (Nat × Nat) := [(29872729, 3), (84845849, 3), (138755545, 10), (139397081, 21), (205877209, 3), (212282713, 0), (228229977, 0), (230126873, 3), (231011033, 0), (237633625, 7), (260992281, 23), (274360281, 25), (279258009, 3), (303819673, 0), (316076889, 0), (410098137, 62), (425196953, 45), (426168729, 3), (434063833, 3), (438198745, 3), (504863513, 3), (517668825, 3), (553108761, 3), (559889625, 29), (583090009, 21), (615054617, 4), (627786457, 9), (650827033, 3), (675622169, 7), (686294745, 128), (708836761, 0), (722237337, 74), (723922201, 3), (799299865, 4), (803146393, 3), (908136665, 0), (938332697, 3), (954117337, 0), (957022425, 3), (963936857, 23)]
def bucket26 : List (Nat × Nat) := [(18240922, 3), (94667482, 0), (132159386, 3), (149862426, 3), (165647066, 0), (271850394, 81), (274790810, 0), (308849306, 50), (329927194, 17), (345977882, 0), (378963226, 0), (415340442, 3), (436831386, 7), (464993626, 3), (480566554, 1), (481256922, 0), (507871706, 3), (539307866, 3), (563887130, 97), (595357722, 10), (623673050, 0), (636963930, 92), (733493530, 0), (801077466, 0), (830139162, 0), (859292954, 4), (899626586, 38), (922136922, 3), (932143898, 0), (945770778, 14)]
def bucket27 : List (Nat × Nat) := [(27765339, 0), (56785819, 60), (81598555, 3), (85411227, 0), (120159195, 0), (182678747, 19), (207155163, 4), (269931931, 0), (307765915, 0), (347657627, 3), (350630299, 3), (350719963, 13), (356566939, 6), (399429531, 7), (412873819, 3), (428873819, 3), (467237403, 3), (511281051, 33), (566685147, 0), (586323867, 3), (609391195, 0), (663942427, 21), (738643227, 85), (811895067, 3), (918113179, 0)]
def bucket28 : List (Nat × Nat) := [(67656220, 3), (78304092, 1), (125736092, 33), (136445980, 3), (202501148, 66), (203159132, 0), (218262044, 3), (218883292, 16), (225768796, 4), (231679964, 3), (233606556, 39), (253743900, 3), (267631004, 33), (282400156, 3), (319165084, 10), (350837276, 85), (368398492, 0), (436635612, 28), (443368540, 3), (512135964, 0), (519543324, 1), (540759516, 70), (574651036, 23), (593941660, 36), (644400668, 36), (699549148, 3), (833394652, 0), (901680604, 0), (939885788, 3), (965154780, 45)]
def bucket29 : List (Nat × Nat) := [(31446045, 0), (145655197, 0), (151415517, 3), (209336221, 3), (215404829, 2), (258672733, 0), (291480285, 3), (365043229, 36), (406804509, 4), (407165341, 0), (410402333, 36), (410551005, 32), (424966557, 4), (497273437, 3), (592853213, 3), (606143901, 0), (628669021, 3), (703752349, 84), (731700509, 4), (840103837, 3), (852427421, 0), (867305245, 12), (869885021, 3), (875265309, 0), (888311965, 0), (937419165, 0), (986512797, 112), (991782749, 3)]
def bucket30 : List (Nat × Nat) := [(32704670, 0), (49614430, 14), (76739230, 3), (148948894, 0), (167176798, 85), (219973598, 3), (238538526, 3), (301169502, 3), (373326238, 7), (387564702, 4), (392257438, 3), (427697374, 0), (592201566, 0), (656223198, 3), (713088286, 7), (721097502, 3), (742807390, 3), (752362782, 7), (758151902, 0), (758592030, 0), (806945502, 3), (826161502, 3), (875382622, 17), (909518494, 3), (968903710, 3), (970080222, 3), (980318174, 3)]
def bucket31 : List (Nat × Nat) := [(9438047, 45), (11193823, 3), (62683935, 3), (86912351, 17), (127838943, 21), (136101727, 3), (150452575, 0), (172710687, 0), (179443615, 3), (183437919, 0), (238143967, 7), (261893663, 21), (276834591, 5), (333291551, 3), (336670175, 3), (339144927, 75), (375878751, 3), (474714015, 7), (493695583, 3), (622393631, 0), (665638111, 67), (668766943, 0), (699378143, 0), (750245471, 14), (753929375, 33), (768553503, 0), (805381855, 36), (820359391, 0), (848492383, 3), (863988959, 36), (931349855, 4), (934947679, 0), (949511903, 4), (956711583, 3)]
def bucket32 : List (Nat × Nat) := [(40062368, 3), (71123360, 0), (98797664, 75), (109927584, 126), (217348512, 3), (312910368, 36), (327754272, 3), (328449952, 0), (330982816, 34), (371159840, 0), (402514912, 111), (428219680, 0), (439055264, 87), (468417120, 4), (472562720, 3), (547851936, 73), (574159776, 14), (629646880, 0), (762748128, 0), (800769184, 86), (817299360, 23), (823427936, 3), (825714848, 0), (844397024, 30), (863400480, 0), (901269920, 1), (912110048, 4)]
def bucket33 : List (Nat × Nat) := [(37244577, 0), (71598561, 124), (134493345, 0), (149631073, 3), (173526369, 28), (241110305, 28), (263273249, 2), (268637089, 45), (345234209, 37), (364370849, 0), (456591073, 30), (498576737, 81), (524432993, 3), (645593569, 3), (694052961, 36), (704978785, 3), (719053089, 3), (755714081, 3), (857836897, 3), (875132129, 0), (907767009, 26), (928270945, 0), (939815969, 3), (985176097, 3), (999256609, 0)]
def bucket34 : List (Nat × Nat) := [(84029282, 107), (120763106, 3), (211057634, 3), (331247138, 3), (359416802, 0), (374552098, 8), (593376738, 3), (594989986, 3), (623343010, 92), (656902114, 0), (680015778, 0), (698254306, 120), (741893858, 0), (749235938, 29), (857302946, 107), (886005666, 13), (901185378, 3), (955736610, 7), (965369570, 17), (979987682, 7)]
def bucket35 : List (Nat × Nat) := [(39332259, 0), (57794723, 69), (63829347, 0), (76322339, 3), (105644195, 3), (137194083, 3), (147399267, 105), (150812451, 129), (205355747, 72), (227295651, 3), (235537059, 64), (272930595, 30), (352462435, 33), (361429987, 29), (387879075, 3), (417860323, 36), (469496995, 62), (500165347, 3), (596143907, 0), (639959395, 0), (643620259, 33), (671199011, 3), (713993187, 3), (773378403, 3), (866299875, 3), (869779555, 5), (875472163, 10), (920672931, 105), (980727651, 0), (981136419, 0)]
def bucket36 : List (Nat × Nat) := [(18087972, 3), (25761508, 3), (66368356, 4), (77992100, 21), (147586660, 3), (176895012, 7), (192666148, 0), (204977380, 36), (214214692, 3), (214346276, 44), (250110756, 3), (259802724, 7), (266334180, 14), (368284196, 3), (414654244, 3), (415832420, 23), (438937316, 113), (518206628, 0), (530486820, 3), (601139684, 0), (624834084, 0), (656415844, 3), (735602980, 3), (780541092, 14), (855395364, 3), (855792484, 3), (859051940, 3), (859953892, 1), (888955620, 33), (950168676, 7), (973716324, 0), (987007204, 3)]
def bucket37 : List (Nat × Nat) := [(11819173, 3), (11917413, 0), (27050533, 0), (67322213, 3), (131271397, 17), (177769509, 29), (200146533, 6), (224792485, 3), (245877349, 89), (285836517, 119), (347797029, 3), (351422309, 36), (456298917, 0), (501149669, 21), (538104613, 21), (581576613, 0), (630189541, 0), (644999845, 2), (675357797, 129), (760082405, 0), (796692709, 0), (806437477, 58), (885975333, 0), (903674341, 3), (918765349, 3), (938279589, 3), (943871781, 4), (947823845, 3), (979071781, 0), (981797541, 21), (994042341, 62)]
def bucket38 : List (Nat × Nat) := [(47563366, 5), (65619750, 9), (67023014, 0), (67747942, 2), (107629606, 3), (114035110, 55), (132763430, 3), (162744678, 80), (185607590, 18), (261065766, 30), (295578918, 9), (354565286, 21), (382930534, 0), (407274086, 3), (419447014, 3), (453397158, 3), (488400614, 0), (529538854, 9), (602537446, 15), (671099814, 124), (732745638, 0), (753714214, 0), (784348070, 7), (790879526, 14), (814047974, 3), (815974566, 36), (844079334, 0), (865689254, 78), (890335206, 3), (899142182, 0), (939199590, 0)]
def bucket39 : List (Nat × Nat) := [(61597799, 0), (100594663, 0), (132786087, 3), (164136551, 3), (266561895, 3), (283293863, 124), (291465511, 0), (317489191, 7), (325524007, 75), (362257831, 3), (401285991, 0), (439359143, 0), (456273383, 0), (458876647, 3), (497931623, 0), (502529255, 3), (525425447, 122), (610854631, 129), (720013863, 3), (731891559, 3), (744935207, 3), (834871463, 3), (875967655, 36), (893371879, 3), (972771239, 0)]
def bucket40 : List (Nat × Nat) := [(21741352, 31), (40011752, 37), (51553192, 0), (135939816, 3), (165904680, 29), (182500392, 0), (299289448, 36), (315939368, 3), (340754024, 0), (388893992, 111), (400252712, 0), (407488104, 0), (440726312, 77), (444434088, 0), (475673704, 3), (483160424, 1), (652256424, 3), (710152936, 43), (712716456, 0), (749544808, 21), (785611112, 0), (808151912, 21), (812814312, 3), (844330408, 3), (912213416, 3), (923729768, 0), (944934888, 8), (945779432, 3), (981716328, 135)]
def bucket41 : List (Nat × Nat) := [(18314665, 123), (56501673, 0), (66846377, 0), (90640361, 0), (99633385, 124), (134293993, 3), (140922793, 3), (242443497, 36), (250416169, 21), (258661417, 10), (272612905, 0), (275496105, 0), (318868777, 3), (327067881, 3), (348649385, 4), (386020905, 14), (391714665, 3), (393545769, 0), (437783977, 3), (476403433, 115), (652823465, 3), (680432041, 36), (807839209, 0), (850069353, 0), (863914025, 10), (886803177, 0), (975962281, 0), (997968745, 10)]
def bucket42 : List (Nat × Nat) := [(2158442, 33), (32027114, 3), (157009962, 0), (160425130, 3), (226010922, 3), (265017514, 3), (271007018, 3), (277307690, 96), (305624362, 4), (308533802, 0), (342579306, 4), (447931882, 136), (468595946, 3), (487372074, 106), (564557098, 0), (569897706, 0), (591920618, 3), (594575210, 0), (678451306, 3), (690450026, 0), (692524394, 33), (699877034, 3), (727477994, 3), (775432106, 33), (786272234, 4), (823834794, 36), (881213930, 3), (913439338, 0), (919616170, 3), (924203050, 3), (930283626, 3), (932520810, 3), (943419562, 0), (951327850, 3), (974167402, 36)]
def bucket43 : List (Nat × Nat) := [(4528811, 3), (13914667, 0), (65528427, 23), (91456043, 7), (159039979, 4), (167107627, 3), (220379947, 0), (225510763, 7), (245125547, 3), (304718443, 21), (324015659, 3), (327211499, 3), (331759595, 45), (349124331, 3), (374258155, 3), (387626155, 21), (404239403, 36), (407012139, 4), (431154539, 0), (441072619, 0), (473894187, 0), (485619883, 10), (523018027, 13), (542477675, 3), (557975595, 3), (627260331, 57), (755894379, 23), (759677611, 3), (771033579, 36), (873194731, 4), (910566251, 5), (932313643, 4), (993442027, 3), (999348331, 2)]
def bucket44 : List (Nat × Nat) := [(4564076, 44), (81357036, 3), (103466988, 0), (122095980, 5), (137454124, 90), (171458604, 3), (196812844, 3), (200112620, 0), (212478508, 20), (236489836, 3), (259529260, 0), (260748076, 0), (290186092, 0), (307003948, 3), (307023404, 3), (444328300, 3), (498285292, 0), (630282028, 3), (639591212, 3), (766920172, 14), (795552364, 0), (800600812, 0), (871498668, 91), (876740652, 44), (877085548, 5), (973386284, 3)]
def bucket45 : List (Nat × Nat) := [(51346925, 21), (114284589, 3), (118967597, 17), (121057965, 7), (123234797, 7), (140355181, 3), (196200301, 39), (203965677, 7), (226890349, 2), (263406317, 100), (358817197, 3), (374315117, 3), (396309101, 3), (430540589, 0), (456731117, 3), (485091821, 36), (517191149, 0), (545302637, 0), (612626605, 4), (664500525, 3), (719051757, 19), (743899885, 0), (791394029, 3), (816208685, 16), (836986541, 3), (851756845, 3), (856304941, 45), (873669677, 3), (880075181, 0), (894331629, 7), (897826157, 0), (898803501, 0), (912171501, 21), (925232365, 3), (928784749, 36)]
def bucket46 : List (Nat × Nat) := [(36245742, 47), (54890862, 4), (60891694, 3), (72950958, 8), (94932206, 98), (131205230, 45), (171986670, 18), (177998574, 2), (190495598, 14), (240718766, 0), (259093102, 5), (260609518, 3), (277149486, 9), (295585262, 21), (309884974, 3), (345748270, 41), (396653166, 134), (446621550, 3), (529109422, 0), (761035182, 3), (777258606, 14), (814067182, 10), (994995118, 3)]
def bucket47 : List (Nat × Nat) := [(6321583, 33), (19499887, 3), (48147183, 45), (48677871, 3), (81782383, 96), (93944111, 3), (113008495, 0), (124261679, 3), (258405423, 45), (331805935, 12), (390465327, 3), (397560111, 3), (401790255, 0), (401919855, 3), (443762799, 3), (446359407, 3), (472088111, 3), (504351727, 3), (632548207, 12), (647780143, 7), (653326063, 3), (673576815, 0), (682552559, 3), (684234415, 21), (755802543, 3), (760137519, 21), (787951663, 0), (791801775, 45), (792773551, 3), (819365807, 63), (867217775, 3), (920854447, 3), (961278831, 2), (965788143, 6)]
def bucket48 : List (Nat × Nat) := [(5760752, 0), (62012464, 3), (76949040, 3), (82869872, 3), (109193136, 4), (122318896, 3), (129294128, 11), (157314096, 3), (248846768, 0), (306420784, 3), (327492720, 13), (340826224, 3), (365472176, 3), (423945776, 112), (553794224, 0), (564152304, 3), (619477552, 98), (669272176, 2), (685942192, 3), (689098160, 3), (696532016, 17), (715040944, 5), (779034416, 3), (805423472, 59), (870293616, 41), (882466800, 4), (894452272, 3), (916934192, 0), (930491952, 97), (989099056, 53)]
def bucket49 : List (Nat × Nat) := [(31660337, 10), (64859121, 1), (83624881, 36), (127301873, 3), (243452401, 21), (248802993, 3), (262698929, 3), (281466225, 2), (317584817, 95), (415546481, 3), (433073521, 33), (434756721, 3), (617164209, 0), (617318769, 33), (641508785, 0), (757254193, 3), (765640753, 75), (813447665, 0), (849842801, 3), (856351281, 12), (867892721, 0), (875468721, 3), (926465201, 0), (970904753, 3)]
def bucket50 : List (Nat × Nat) := [(179099698, 3), (182434482, 3), (186606450, 21), (276323058, 46), (300969010, 3), (335877618, 3), (349777330, 0), (483329010, 3), (507974962, 3), (575850674, 3), (586557810, 3), (615809842, 3), (619096370, 0), (624594994, 21), (641461234, 3), (646864242, 0), (820517746, 3), (852038066, 5), (870094450, 4), (880824178, 3), (905995250, 3), (960546482, 36)]
def bucket51 : List (Nat × Nat) := [(5762035, 0), (65084211, 3), (97805747, 2), (100059955, 4), (120169011, 3), (138664819, 3), (165676531, 3), (170173875, 3), (215169971, 3), (231290419, 0), (319564787, 3), (333584115, 0), (385804211, 21), (431535027, 106), (464306611, 44), (533749747, 3), (626108723, 0), (629913971, 3), (651847219, 0), (682466355, 0), (749420339, 0), (779035699, 118), (785339635, 3), (806011571, 2), (859512179, 3), (902453875, 5), (911938483, 3), (912946227, 3), (935371699, 51)]
def bucket52 : List (Nat × Nat) := [(17541300, 2), (43787700, 33), (69132020, 0), (88103988, 66), (100025076, 1), (111270580, 3), (225932724, 3), (242108020, 3), (250834100, 3), (268178612, 3), (271374452, 3), (293287284, 3), (299692788, 13), (315165748, 3), (318421108, 3), (348402356, 21), (524132532, 3), (564612212, 4), (688147380, 0), (715196532, 21), (856027892, 0), (861377652, 66), (871723316, 0), (919217460, 3), (999206388, 3)]
def bucket53 : List (Nat × Nat) := [(31258037, 0), (47629941, 0), (68045173, 0), (74161653, 50), (108658741, 0), (144275573, 0), (150952885, 1), (151473973, 66), (180652789, 3), (182579381, 39), (222396469, 36), (283117173, 0), (290646389, 65), (300337781, 3), (305316725, 33), (315292341, 3), (360670069, 10), (377247989, 3), (392188597, 5), (423952245, 98), (430756469, 3), (437708405, 3), (442448245, 0), (461108789, 0), (473571701, 66), (476609333, 44), (492329013, 7), (494066165, 0), (549719413, 33), (552403701, 3), (604748789, 24), (625178997, 33), (711083125, 14), (740610101, 3), (750670133, 11), (772834485, 110), (804531701, 112), (820903605, 44), (847435317, 50), (912762421, 15), (917549237, 3)]
def bucket54 : List (Nat × Nat) := [(56557430, 3), (58447542, 3), (67397750, 7), (79155894, 71), (85940918, 2), (94628022, 0), (121879286, 6), (146330742, 127), (161429558, 8), (164377654, 2), (167610102, 0), (207569270, 100), (241676150, 3), (331330358, 0), (340472054, 3), (416725750, 112), (485131766, 45), (559079542, 36), (560826294, 3), (561728886, 3), (663201782, 10), (673085750, 3), (679925750, 14), (688062838, 0), (735556982, 3), (740639158, 0), (769031222, 58), (775379446, 3), (805660086, 1), (824238134, 0), (910901814, 3), (915775094, 0), (934703222, 8), (935547766, 3)]
def bucket55 : List (Nat × Nat) := [(8082999, 103), (29362359, 3), (35767863, 0), (47712503, 3), (78195447, 0), (84477431, 10), (116149623, 85), (130365303, 3), (168946423, 3), (289911223, 66), (322299063, 36), (400293175, 3), (402906359, 3), (409785783, 3), (451271607, 9), (490398455, 3), (547741815, 3), (655292535, 3), (662061111, 21), (701335607, 17), (701460663, 27), (707124727, 0), (767530807, 6), (787422007, 10), (815191735, 65), (839837687, 3), (865181559, 53), (895998519, 2), (941084663, 83), (955301815, 0), (955696375, 3), (971667255, 10), (989378615, 0), (991463671, 0), (998117047, 66)]
def bucket56 : List (Nat × Nat) := [(35765112, 0), (46680184, 3), (61126392, 3), (112025400, 49), (122132344, 3), (166831544, 0), (172116856, 4), (172477688, 0), (187116792, 36), (189178744, 0), (190278904, 4), (201531704, 0), (231586232, 7), (231884792, 0), (233065272, 112), (236009720, 106), (275968888, 12), (286436024, 33), (346082808, 3), (423686840, 15), (430583416, 0), (447158200, 0), (452031736, 3), (452842104, 0), (489425272, 3), (610486264, 2), (617739768, 0), (653624312, 0), (657646776, 15), (681419384, 0), (730128952, 33), (741156920, 1), (795019448, 3), (809038776, 44), (831007288, 98), (941271096, 0), (959368504, 2), (975933304, 3), (977666232, 3)]
def bucket57 : List (Nat × Nat) := [(6175417, 3), (14964025, 7), (59129209, 28), (65862137, 3), (66481849, 3), (72653305, 3), (97761977, 3), (104167481, 13), (142036921, 1), (152877049, 4), (193009721, 0), (276901817, 3), (277422777, 0), (279955641, 34), (364081337, 3), (496824761, 73), (519671225, 4), (527695353, 3), (562379385, 3), (593314937, 3), (673549369, 0), (743633273, 3), (745630521, 3), (855821625, 4), (924838521, 0), (936255417, 3), (946922425, 0)]
def bucket58 : List (Nat × Nat) := [(98603898, 3), (122499194, 28), (136368250, 0), (235231162, 3), (239799546, 1), (259007930, 3), (268371258, 3), (298540858, 0), (305345082, 0), (325747514, 16), (392402874, 3), (398136186, 10), (424080250, 3), (473405818, 3), (515557818, 14), (543499834, 35), (585671738, 0), (626407546, 1), (647423098, 0), (709803706, 99), (722023930, 3), (794005754, 3), (864665530, 3), (899406906, 98), (913163066, 3), (969520826, 3)]
def bucket59 : List (Nat × Nat) := [(82157883, 0), (96084795, 28), (145450939, 30), (221200443, 112), (455772859, 3), (477560443, 3), (497876219, 17), (520013627, 3), (559972795, 3), (571555963, 3), (591397307, 3), (628712827, 0), (628988603, 0), (645253755, 45), (687798459, 5), (733934011, 38), (798746555, 0), (850158203, 3), (862948539, 124), (904709435, 21)]
def bucket60 : List (Nat × Nat) := [(26014076, 3), (58257788, 3), (86166908, 3), (88661756, 7), (195868604, 0), (203591356, 3), (204767868, 3), (221903420, 30), (270037884, 0), (278776316, 1), (466535804, 4), (479708348, 3), (508398012, 33), (542018684, 3), (693583292, 0), (729502588, 3), (742651516, 0), (759776508, 0), (803675132, 3), (850292860, 0), (915174780, 3), (936508540, 3)]
def bucket61 : List (Nat × Nat) := [(42809917, 3), (50713277, 0), (59066493, 3), (86909949, 38), (96559485, 3), (125867837, 36), (150557501, 3), (161896381, 3), (207069501, 7), (208775549, 36), (234703165, 7), (256506429, 3), (354630525, 0), (363627069, 3), (368757885, 7), (398616829, 135), (422214461, 0), (605388669, 3), (609665405, 16), (649238141, 3), (668478205, 0), (705595901, 0), (745745789, 0), (782140925, 3), (826077629, 3), (839334397, 44), (850723581, 0), (857757629, 3), (899141501, 36), (922612861, 25), (975420477, 0)]
def bucket62 : List (Nat × Nat) := [(19930878, 3), (58115582, 3), (126742334, 29), (142716798, 3), (150223550, 0), (219973182, 7), (226000062, 116), (227280126, 0), (284956670, 0), (296047870, 3), (358902846, 3), (370753726, 5), (388810110, 21), (403836542, 36), (405271742, 0), (462917630, 0), (480330494, 3), (518916606, 3), (548107966, 3), (562309566, 3), (640784510, 10), (647558142, 3), (717161086, 0), (728136702, 3), (729313214, 0), (752356478, 3), (753987774, 3), (755410302, 58), (828234046, 120), (956217214, 3), (968471486, 0), (983574398, 3), (991081150, 4)]
def bucket63 : List (Nat × Nat) := [(21126655, 21), (109819775, 0), (133596543, 3), (174503615, 3), (217483583, 3), (265526783, 3), (308342015, 41), (329355135, 0), (349421311, 6), (390146431, 0), (496675391, 34), (503242495, 21), (512636287, 0), (580665535, 0), (625266239, 1), (713544511, 73), (715254207, 1), (733320895, 36), (743825919, 3), (759248511, 7), (773995519, 3), (784463487, 36), (888172415, 0), (893303231, 7), (916727871, 3), (938178943, 0), (967280831, 101), (974648575, 3)]
set_option maxRecDepth 100000 in
def routing : Array (List (Nat × Nat)) := #[bucket0, bucket1, bucket2, bucket3, bucket4, bucket5, bucket6, bucket7, bucket8, bucket9, bucket10, bucket11, bucket12, bucket13, bucket14, bucket15, bucket16, bucket17, bucket18, bucket19, bucket20, bucket21, bucket22, bucket23, bucket24, bucket25, bucket26, bucket27, bucket28, bucket29, bucket30, bucket31, bucket32, bucket33, bucket34, bucket35, bucket36, bucket37, bucket38, bucket39, bucket40, bucket41, bucket42, bucket43, bucket44, bucket45, bucket46, bucket47, bucket48, bucket49, bucket50, bucket51, bucket52, bucket53, bucket54, bucket55, bucket56, bucket57, bucket58, bucket59, bucket60, bucket61, bucket62, bucket63]
def chosenId (k : Nat) (l : List Nat) : Nat :=
  let h := routeKey k l
  (List.lookup h (routing.getD (h % 64) [])).getD 0
def covered (k : Nat) (l : List Nat) : Bool :=
  match banks[chosenId k l]? with
  | none => false
  | some b => b.fits k l
theorem covered_sound {k : Nat} {l : List Nat} (hx : covered k l = true)
    (bad : live bopP uopP M60 k l.toFinset) : False := by
  unfold covered at hx
  cases he : banks[chosenId k l]? with
  | none => simp [he] at hx
  | some b =>
    simp [he] at hx
    exact b.refute (certificates b (List.mem_of_getElem? he)) hx bad
def exception0 : List ℕ := [(Nat.lor (Nat.shiftLeft (0x40008010405200) 64) 0x3fffe00), (Nat.lor (Nat.shiftLeft (0x1110106e888400) 64) 0x1fc000000), (Nat.lor (Nat.shiftLeft (0x84200000000000) 64) 0x3fff00000000000), (Nat.lor (Nat.shiftLeft (0x600190102000d28) 64) 0xfc00300000001e00), (Nat.lor (Nat.shiftLeft (0x842044403c0042) 64) 0x780000), (Nat.lor (Nat.shiftLeft (0x1070009019c05200) 64) 0x6000e003fffe30), (Nat.lor (Nat.shiftLeft (0x1070409819c05204) 64) 0x60c0fe1ffffe3f), (Nat.lor (Nat.shiftLeft (0x2140048090405280) 64) 0x3800f01e00001c0), (Nat.lor (Nat.shiftLeft (0x3928440881220084) 64) 0x7c00000000000000)]
def exception1 : List ℕ := [(Nat.lor (Nat.shiftLeft (0x40008010405200) 64) 0x3fffe00), (Nat.lor (Nat.shiftLeft (0x1110106e888400) 64) 0x1fc000000), (Nat.lor (Nat.shiftLeft (0x600190102000d28) 64) 0xfc00300000001e00), (Nat.lor (Nat.shiftLeft (0x40408810405204) 64) 0xc01e1ffffe0f), (Nat.lor (Nat.shiftLeft (0x842044403c0042) 64) 0x780000), (Nat.lor (Nat.shiftLeft (0x1030001009800000) 64) 0x6000e003800030), (Nat.lor (Nat.shiftLeft (0x21c4248090405280) 64) 0x3ffff01e00001c0), (Nat.lor (Nat.shiftLeft (0x3928440881220084) 64) 0x7c00000000000000)]
def exception2 : List ℕ := [(Nat.lor (Nat.shiftLeft (0x40008010405200) 64) 0x3fffe00), (Nat.lor (Nat.shiftLeft (0x1110106e888400) 64) 0x1fc000000), (Nat.lor (Nat.shiftLeft (0x600190102000d28) 64) 0xfc00300000001e00), (Nat.lor (Nat.shiftLeft (0x84600800000004) 64) 0x3fff01e1c00200f), (Nat.lor (Nat.shiftLeft (0x842044403c0042) 64) 0x780000), (Nat.lor (Nat.shiftLeft (0x1070009019c05200) 64) 0x6000e003fffe30), (Nat.lor (Nat.shiftLeft (0x2140048090405280) 64) 0x3800f01e00001c0), (Nat.lor (Nat.shiftLeft (0x3928440881220084) 64) 0x7c00000000000000)]
def exception3 : List ℕ := [(Nat.lor (Nat.shiftLeft (0x40008010405200) 64) 0x3fffe00), (Nat.lor (Nat.shiftLeft (0x84200000000000) 64) 0x3fff00000000000), (Nat.lor (Nat.shiftLeft (0x600190102000d28) 64) 0xfc00300000001e00), (Nat.lor (Nat.shiftLeft (0x40408810405204) 64) 0xc01e1ffffe0f), (Nat.lor (Nat.shiftLeft (0x9530546ebc8442) 64) 0x1fc780000), (Nat.lor (Nat.shiftLeft (0x1030001009800000) 64) 0x6000e003800030), (Nat.lor (Nat.shiftLeft (0x2140048090405280) 64) 0x3800f01e00001c0), (Nat.lor (Nat.shiftLeft (0x3928440881220084) 64) 0x7c00000000000000)]
def exception4 : List ℕ := [(Nat.lor (Nat.shiftLeft (0x40008010405200) 64) 0x3fffe00), (Nat.lor (Nat.shiftLeft (0x600190102000d28) 64) 0xfc00300000001e00), (Nat.lor (Nat.shiftLeft (0x84600800000004) 64) 0x3fff01e1c00200f), (Nat.lor (Nat.shiftLeft (0x842044403c0042) 64) 0x780000), (Nat.lor (Nat.shiftLeft (0x1030001009800000) 64) 0x6000e003800030), (Nat.lor (Nat.shiftLeft (0x2140048090405280) 64) 0x3800f01e00001c0), (Nat.lor (Nat.shiftLeft (0x21511490fec8d680) 64) 0x3800f01fc0001c0), (Nat.lor (Nat.shiftLeft (0x3928440881220084) 64) 0x7c00000000000000)]
def exception5 : List ℕ := [(Nat.lor (Nat.shiftLeft (0x1110106e888400) 64) 0x1fc000000), (Nat.lor (Nat.shiftLeft (0x84200000000000) 64) 0x3fff00000000000), (Nat.lor (Nat.shiftLeft (0x600190102000d28) 64) 0xfc00300000001e00), (Nat.lor (Nat.shiftLeft (0x40408810405204) 64) 0xc01e1ffffe0f), (Nat.lor (Nat.shiftLeft (0xc420c4507c5242) 64) 0x3fffe00), (Nat.lor (Nat.shiftLeft (0x1030001009800000) 64) 0x6000e003800030), (Nat.lor (Nat.shiftLeft (0x2140048090405280) 64) 0x3800f01e00001c0), (Nat.lor (Nat.shiftLeft (0x3928440881220084) 64) 0x7c00000000000000)]
def exception6 : List ℕ := [(Nat.lor (Nat.shiftLeft (0x1110106e888400) 64) 0x1fc000000), (Nat.lor (Nat.shiftLeft (0x84200000000000) 64) 0x3fff00000000000), (Nat.lor (Nat.shiftLeft (0x600190102000d28) 64) 0xfc00300000001e00), (Nat.lor (Nat.shiftLeft (0x842044403c0042) 64) 0x780000), (Nat.lor (Nat.shiftLeft (0x1070009019c05200) 64) 0x6000e003fffe30), (Nat.lor (Nat.shiftLeft (0x1070409819c05204) 64) 0x60c0fe1ffffe3f), (Nat.lor (Nat.shiftLeft (0x2140048090405280) 64) 0x3800f01e00001c0), (Nat.lor (Nat.shiftLeft (0x3928440881220084) 64) 0x7c00000000000000)]
def exception7 : List ℕ := [(Nat.lor (Nat.shiftLeft (0x1110106e888400) 64) 0x1fc000000), (Nat.lor (Nat.shiftLeft (0x600190102000d28) 64) 0xfc00300000001e00), (Nat.lor (Nat.shiftLeft (0x84600800000004) 64) 0x3fff01e1c00200f), (Nat.lor (Nat.shiftLeft (0x842044403c0042) 64) 0x780000), (Nat.lor (Nat.shiftLeft (0x1070009019c05200) 64) 0x6000e003fffe30), (Nat.lor (Nat.shiftLeft (0x2140048090405280) 64) 0x3800f01e00001c0), (Nat.lor (Nat.shiftLeft (0x3928440881220084) 64) 0x7c00000000000000)]
def exception8 : List ℕ := [(Nat.lor (Nat.shiftLeft (0x84200000000000) 64) 0x3fff00000000000), (Nat.lor (Nat.shiftLeft (0x600190102000d28) 64) 0xfc00300000001e00), (Nat.lor (Nat.shiftLeft (0x40408810405204) 64) 0xc01e1ffffe0f), (Nat.lor (Nat.shiftLeft (0x9530546ebc8442) 64) 0x1fc780000), (Nat.lor (Nat.shiftLeft (0x1030001009800000) 64) 0x6000e003800030), (Nat.lor (Nat.shiftLeft (0x2140048090405280) 64) 0x3800f01e00001c0), (Nat.lor (Nat.shiftLeft (0x3928440881220084) 64) 0x7c00000000000000)]
def exception9 : List ℕ := [(Nat.lor (Nat.shiftLeft (0x40008010405200) 64) 0x3fffe00), (Nat.lor (Nat.shiftLeft (0x1110106e888400) 64) 0x1fc000000), (Nat.lor (Nat.shiftLeft (0x84200000000000) 64) 0x3fff00000000000), (Nat.lor (Nat.shiftLeft (0x600190102000d28) 64) 0xfc00300000001e00), (Nat.lor (Nat.shiftLeft (0x400800000004) 64) 0xc01e1c00200f), (Nat.lor (Nat.shiftLeft (0x80b82222403a011) 64) 0x1f00000007c000), (Nat.lor (Nat.shiftLeft (0x842044403c0042) 64) 0x780000), (Nat.lor (Nat.shiftLeft (0x1030001009800000) 64) 0x6000e003800030), (Nat.lor (Nat.shiftLeft (0x2140048090405280) 64) 0x3800f01e00001c0), (Nat.lor (Nat.shiftLeft (0x3928440881220084) 64) 0x7c00000000000000), (Nat.lor (Nat.shiftLeft (0x3968448891625284) 64) 0x7c00000003fffe00)]
def exception10 : List ℕ := [(Nat.lor (Nat.shiftLeft (0x40008010405200) 64) 0x3fffe00), (Nat.lor (Nat.shiftLeft (0x1110106e888400) 64) 0x1fc000000), (Nat.lor (Nat.shiftLeft (0x84200000000000) 64) 0x3fff00000000000), (Nat.lor (Nat.shiftLeft (0x600190102000d28) 64) 0xfc00300000001e00), (Nat.lor (Nat.shiftLeft (0x400800000004) 64) 0xc01e1c00200f), (Nat.lor (Nat.shiftLeft (0x842044403c0042) 64) 0x780000), (Nat.lor (Nat.shiftLeft (0x1070009019c05200) 64) 0x6000e003fffe30), (Nat.lor (Nat.shiftLeft (0x2140048090405280) 64) 0x3800f01e00001c0), (Nat.lor (Nat.shiftLeft (0x3928440881220084) 64) 0x7c00000000000000)]
def exception11 : List ℕ := [(Nat.lor (Nat.shiftLeft (0x40008010405200) 64) 0x3fffe00), (Nat.lor (Nat.shiftLeft (0x1110106e888400) 64) 0x1fc000000), (Nat.lor (Nat.shiftLeft (0x84200000000000) 64) 0x3fff00000000000), (Nat.lor (Nat.shiftLeft (0x600190102000d28) 64) 0xfc00300000001e00), (Nat.lor (Nat.shiftLeft (0x400800000004) 64) 0xc01e1c00200f), (Nat.lor (Nat.shiftLeft (0xc420c4507c5242) 64) 0x3fffe00), (Nat.lor (Nat.shiftLeft (0x1030001009800000) 64) 0x6000e003800030), (Nat.lor (Nat.shiftLeft (0x2140048090405280) 64) 0x3800f01e00001c0), (Nat.lor (Nat.shiftLeft (0x3928440881220084) 64) 0x7c00000000000000)]
def exception12 : List ℕ := [(Nat.lor (Nat.shiftLeft (0x40008010405200) 64) 0x3fffe00), (Nat.lor (Nat.shiftLeft (0x1110106e888400) 64) 0x1fc000000), (Nat.lor (Nat.shiftLeft (0x84200000000000) 64) 0x3fff00000000000), (Nat.lor (Nat.shiftLeft (0x600190102000d28) 64) 0xfc00300000001e00), (Nat.lor (Nat.shiftLeft (0x40408810405204) 64) 0xc01e1ffffe0f), (Nat.lor (Nat.shiftLeft (0x842044403c0042) 64) 0x780000), (Nat.lor (Nat.shiftLeft (0x1030001009800000) 64) 0x6000e003800030), (Nat.lor (Nat.shiftLeft (0x2140048090405280) 64) 0x3800f01e00001c0), (Nat.lor (Nat.shiftLeft (0x3928440881220084) 64) 0x7c00000000000000)]
def exception13 : List ℕ := [(Nat.lor (Nat.shiftLeft (0x40008010405200) 64) 0x3fffe00), (Nat.lor (Nat.shiftLeft (0x1110106e888400) 64) 0x1fc000000), (Nat.lor (Nat.shiftLeft (0x600190102000d28) 64) 0xfc00300000001e00), (Nat.lor (Nat.shiftLeft (0x400800000004) 64) 0xc01e1c00200f), (Nat.lor (Nat.shiftLeft (0x842044403c0042) 64) 0x780000), (Nat.lor (Nat.shiftLeft (0x1030001009800000) 64) 0x6000e003800030), (Nat.lor (Nat.shiftLeft (0x2140048090405280) 64) 0x3800f01e00001c0), (Nat.lor (Nat.shiftLeft (0x21c4248090405280) 64) 0x3ffff01e00001c0), (Nat.lor (Nat.shiftLeft (0x3928440881220084) 64) 0x7c00000000000000)]
def exception14 : List ℕ := [(Nat.lor (Nat.shiftLeft (0x40008010405200) 64) 0x3fffe00), (Nat.lor (Nat.shiftLeft (0x1110106e888400) 64) 0x1fc000000), (Nat.lor (Nat.shiftLeft (0x600190102000d28) 64) 0xfc00300000001e00), (Nat.lor (Nat.shiftLeft (0x400800000004) 64) 0xc01e1c00200f), (Nat.lor (Nat.shiftLeft (0x842044403c0042) 64) 0x780000), (Nat.lor (Nat.shiftLeft (0x1030001009800000) 64) 0x6000e003800030), (Nat.lor (Nat.shiftLeft (0x21c4248090405280) 64) 0x3ffff01e00001c0), (Nat.lor (Nat.shiftLeft (0x3928440881220084) 64) 0x7c00000000000000)]
def exception15 : List ℕ := [(Nat.lor (Nat.shiftLeft (0x40008010405200) 64) 0x3fffe00), (Nat.lor (Nat.shiftLeft (0x1110106e888400) 64) 0x1fc000000), (Nat.lor (Nat.shiftLeft (0x600190102000d28) 64) 0xfc00300000001e00), (Nat.lor (Nat.shiftLeft (0x84600800000004) 64) 0x3fff01e1c00200f), (Nat.lor (Nat.shiftLeft (0x842044403c0042) 64) 0x780000), (Nat.lor (Nat.shiftLeft (0x1030001009800000) 64) 0x6000e003800030), (Nat.lor (Nat.shiftLeft (0x2140048090405280) 64) 0x3800f01e00001c0), (Nat.lor (Nat.shiftLeft (0x3928440881220084) 64) 0x7c00000000000000)]
def exception16 : List ℕ := [(Nat.lor (Nat.shiftLeft (0x40008010405200) 64) 0x3fffe00), (Nat.lor (Nat.shiftLeft (0x84200000000000) 64) 0x3fff00000000000), (Nat.lor (Nat.shiftLeft (0x600190102000d28) 64) 0xfc00300000001e00), (Nat.lor (Nat.shiftLeft (0x400800000004) 64) 0xc01e1c00200f), (Nat.lor (Nat.shiftLeft (0x842044403c0042) 64) 0x780000), (Nat.lor (Nat.shiftLeft (0x1030001009800000) 64) 0x6000e003800030), (Nat.lor (Nat.shiftLeft (0x2140048090405280) 64) 0x3800f01e00001c0), (Nat.lor (Nat.shiftLeft (0x21511490fec8d680) 64) 0x3800f01fc0001c0), (Nat.lor (Nat.shiftLeft (0x3928440881220084) 64) 0x7c00000000000000)]
def exception17 : List ℕ := [(Nat.lor (Nat.shiftLeft (0x40008010405200) 64) 0x3fffe00), (Nat.lor (Nat.shiftLeft (0x84200000000000) 64) 0x3fff00000000000), (Nat.lor (Nat.shiftLeft (0x600190102000d28) 64) 0xfc00300000001e00), (Nat.lor (Nat.shiftLeft (0x400800000004) 64) 0xc01e1c00200f), (Nat.lor (Nat.shiftLeft (0x9530546ebc8442) 64) 0x1fc780000), (Nat.lor (Nat.shiftLeft (0x1030001009800000) 64) 0x6000e003800030), (Nat.lor (Nat.shiftLeft (0x2140048090405280) 64) 0x3800f01e00001c0), (Nat.lor (Nat.shiftLeft (0x3928440881220084) 64) 0x7c00000000000000)]
def exception18 : List ℕ := [(Nat.lor (Nat.shiftLeft (0x1110106e888400) 64) 0x1fc000000), (Nat.lor (Nat.shiftLeft (0x84200000000000) 64) 0x3fff00000000000), (Nat.lor (Nat.shiftLeft (0x600190102000d28) 64) 0xfc00300000001e00), (Nat.lor (Nat.shiftLeft (0x400800000004) 64) 0xc01e1c00200f), (Nat.lor (Nat.shiftLeft (0x842044403c0042) 64) 0x780000), (Nat.lor (Nat.shiftLeft (0x1070009019c05200) 64) 0x6000e003fffe30), (Nat.lor (Nat.shiftLeft (0x2140048090405280) 64) 0x3800f01e00001c0), (Nat.lor (Nat.shiftLeft (0x3928440881220084) 64) 0x7c00000000000000)]
def exception19 : List ℕ := [(Nat.lor (Nat.shiftLeft (0x1110106e888400) 64) 0x1fc000000), (Nat.lor (Nat.shiftLeft (0x84200000000000) 64) 0x3fff00000000000), (Nat.lor (Nat.shiftLeft (0x600190102000d28) 64) 0xfc00300000001e00), (Nat.lor (Nat.shiftLeft (0x40408810405204) 64) 0xc01e1ffffe0f), (Nat.lor (Nat.shiftLeft (0x842044403c0042) 64) 0x780000), (Nat.lor (Nat.shiftLeft (0x1030001009800000) 64) 0x6000e003800030), (Nat.lor (Nat.shiftLeft (0x2140048090405280) 64) 0x3800f01e00001c0), (Nat.lor (Nat.shiftLeft (0x3928440881220084) 64) 0x7c00000000000000)]
def exception20 : List ℕ := [(Nat.lor (Nat.shiftLeft (0x40008010405200) 64) 0x3fffe00), (Nat.lor (Nat.shiftLeft (0x1110106e888400) 64) 0x1fc000000), (Nat.lor (Nat.shiftLeft (0x84200000000000) 64) 0x3fff00000000000), (Nat.lor (Nat.shiftLeft (0x600190102000d28) 64) 0xfc00300000001e00), (Nat.lor (Nat.shiftLeft (0x400800000004) 64) 0xc01e1c00200f), (Nat.lor (Nat.shiftLeft (0x80b82222403a011) 64) 0x1f00000007c000), (Nat.lor (Nat.shiftLeft (0x842044403c0042) 64) 0x780000), (Nat.lor (Nat.shiftLeft (0x1030001009800000) 64) 0x6000e003800030), (Nat.lor (Nat.shiftLeft (0x2140048090405280) 64) 0x3800f01e00001c0), (Nat.lor (Nat.shiftLeft (0x3928440881220084) 64) 0x7c00000000000000)]
def exception21 : List ℕ := [(Nat.lor (Nat.shiftLeft (0x40008010405200) 64) 0x3fffe00), (Nat.lor (Nat.shiftLeft (0x1110106e888400) 64) 0x1fc000000), (Nat.lor (Nat.shiftLeft (0x84200000000000) 64) 0x3fff00000000000), (Nat.lor (Nat.shiftLeft (0x600190102000d28) 64) 0xfc00300000001e00), (Nat.lor (Nat.shiftLeft (0x400800000004) 64) 0xc01e1c00200f), (Nat.lor (Nat.shiftLeft (0x842044403c0042) 64) 0x780000), (Nat.lor (Nat.shiftLeft (0x1030001009800000) 64) 0x6000e003800030), (Nat.lor (Nat.shiftLeft (0x2140048090405280) 64) 0x3800f01e00001c0), (Nat.lor (Nat.shiftLeft (0x3928440881220084) 64) 0x7c00000000000000)]
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma kids0 : (kidsL 9 exception0).all (fun l => (covered 9 l)) = true := by decide +kernel
lemma impossible0 (bad : live bopP uopP M60 10 exception0.toFinset) : False := by
  have hn : exception0.Nodup := by decide +kernel
  obtain ⟨c,hc,_,livec⟩ := step_kidsL hn bad (by decide +kernel)
  have h := List.all_eq_true.mp kids0 c hc
  exact covered_sound h livec
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma kids1 : (kidsL 9 exception1).all (fun l => (covered 9 l)) = true := by decide +kernel
lemma impossible1 (bad : live bopP uopP M60 10 exception1.toFinset) : False := by
  have hn : exception1.Nodup := by decide +kernel
  obtain ⟨c,hc,_,livec⟩ := step_kidsL hn bad (by decide +kernel)
  have h := List.all_eq_true.mp kids1 c hc
  exact covered_sound h livec
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma kids2 : (kidsL 9 exception2).all (fun l => (covered 9 l)) = true := by decide +kernel
lemma impossible2 (bad : live bopP uopP M60 10 exception2.toFinset) : False := by
  have hn : exception2.Nodup := by decide +kernel
  obtain ⟨c,hc,_,livec⟩ := step_kidsL hn bad (by decide +kernel)
  have h := List.all_eq_true.mp kids2 c hc
  exact covered_sound h livec
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma kids3 : (kidsL 9 exception3).all (fun l => (covered 9 l)) = true := by decide +kernel
lemma impossible3 (bad : live bopP uopP M60 10 exception3.toFinset) : False := by
  have hn : exception3.Nodup := by decide +kernel
  obtain ⟨c,hc,_,livec⟩ := step_kidsL hn bad (by decide +kernel)
  have h := List.all_eq_true.mp kids3 c hc
  exact covered_sound h livec
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma kids4 : (kidsL 9 exception4).all (fun l => (covered 9 l)) = true := by decide +kernel
lemma impossible4 (bad : live bopP uopP M60 10 exception4.toFinset) : False := by
  have hn : exception4.Nodup := by decide +kernel
  obtain ⟨c,hc,_,livec⟩ := step_kidsL hn bad (by decide +kernel)
  have h := List.all_eq_true.mp kids4 c hc
  exact covered_sound h livec
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma kids5 : (kidsL 9 exception5).all (fun l => (covered 9 l)) = true := by decide +kernel
lemma impossible5 (bad : live bopP uopP M60 10 exception5.toFinset) : False := by
  have hn : exception5.Nodup := by decide +kernel
  obtain ⟨c,hc,_,livec⟩ := step_kidsL hn bad (by decide +kernel)
  have h := List.all_eq_true.mp kids5 c hc
  exact covered_sound h livec
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma kids6 : (kidsL 9 exception6).all (fun l => (covered 9 l)) = true := by decide +kernel
lemma impossible6 (bad : live bopP uopP M60 10 exception6.toFinset) : False := by
  have hn : exception6.Nodup := by decide +kernel
  obtain ⟨c,hc,_,livec⟩ := step_kidsL hn bad (by decide +kernel)
  have h := List.all_eq_true.mp kids6 c hc
  exact covered_sound h livec
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma kids7 : (kidsL 9 exception7).all (fun l => (covered 9 l)) = true := by decide +kernel
lemma impossible7 (bad : live bopP uopP M60 10 exception7.toFinset) : False := by
  have hn : exception7.Nodup := by decide +kernel
  obtain ⟨c,hc,_,livec⟩ := step_kidsL hn bad (by decide +kernel)
  have h := List.all_eq_true.mp kids7 c hc
  exact covered_sound h livec
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma kids8 : (kidsL 9 exception8).all (fun l => (covered 9 l)) = true := by decide +kernel
lemma impossible8 (bad : live bopP uopP M60 10 exception8.toFinset) : False := by
  have hn : exception8.Nodup := by decide +kernel
  obtain ⟨c,hc,_,livec⟩ := step_kidsL hn bad (by decide +kernel)
  have h := List.all_eq_true.mp kids8 c hc
  exact covered_sound h livec
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma kids9 : (kidsL 10 exception9).all (fun l => (covered 10 l)) = true := by decide +kernel
lemma impossible9 (bad : live bopP uopP M60 11 exception9.toFinset) : False := by
  have hn : exception9.Nodup := by decide +kernel
  obtain ⟨c,hc,_,livec⟩ := step_kidsL hn bad (by decide +kernel)
  have h := List.all_eq_true.mp kids9 c hc
  exact covered_sound h livec
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma kids10 : (kidsL 10 exception10).all (fun l => ((covered 10 l) || ((l.toFinset == exception0.toFinset) || (l.toFinset == exception2.toFinset)))) = true := by decide +kernel
lemma impossible10 (bad : live bopP uopP M60 11 exception10.toFinset) : False := by
  have hn : exception10.Nodup := by decide +kernel
  obtain ⟨c,hc,_,livec⟩ := step_kidsL hn bad (by decide +kernel)
  have h := List.all_eq_true.mp kids10 c hc
  simp only [Bool.or_eq_true,beq_iff_eq] at h
  rcases h with h | h | h
  · exact covered_sound h livec
  · rw [h] at livec
    exact impossible0 livec
  · rw [h] at livec
    exact impossible2 livec
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma kids11 : (kidsL 10 exception11).all (fun l => ((covered 10 l) || (l.toFinset == exception5.toFinset))) = true := by decide +kernel
lemma impossible11 (bad : live bopP uopP M60 11 exception11.toFinset) : False := by
  have hn : exception11.Nodup := by decide +kernel
  obtain ⟨c,hc,_,livec⟩ := step_kidsL hn bad (by decide +kernel)
  have h := List.all_eq_true.mp kids11 c hc
  simp only [Bool.or_eq_true,beq_iff_eq] at h
  rcases h with h | h
  · exact covered_sound h livec
  · rw [h] at livec
    exact impossible5 livec
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma kids12 : (kidsL 10 exception12).all (fun l => ((covered 10 l) || ((l.toFinset == exception1.toFinset) || ((l.toFinset == exception3.toFinset) || (l.toFinset == exception5.toFinset))))) = true := by decide +kernel
lemma impossible12 (bad : live bopP uopP M60 11 exception12.toFinset) : False := by
  have hn : exception12.Nodup := by decide +kernel
  obtain ⟨c,hc,_,livec⟩ := step_kidsL hn bad (by decide +kernel)
  have h := List.all_eq_true.mp kids12 c hc
  simp only [Bool.or_eq_true,beq_iff_eq] at h
  rcases h with h | h | h | h
  · exact covered_sound h livec
  · rw [h] at livec
    exact impossible1 livec
  · rw [h] at livec
    exact impossible3 livec
  · rw [h] at livec
    exact impossible5 livec
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma kids13 : (kidsL 10 exception13).all (fun l => (covered 10 l)) = true := by decide +kernel
lemma impossible13 (bad : live bopP uopP M60 11 exception13.toFinset) : False := by
  have hn : exception13.Nodup := by decide +kernel
  obtain ⟨c,hc,_,livec⟩ := step_kidsL hn bad (by decide +kernel)
  have h := List.all_eq_true.mp kids13 c hc
  exact covered_sound h livec
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma kids14 : (kidsL 10 exception14).all (fun l => ((covered 10 l) || (l.toFinset == exception1.toFinset))) = true := by decide +kernel
lemma impossible14 (bad : live bopP uopP M60 11 exception14.toFinset) : False := by
  have hn : exception14.Nodup := by decide +kernel
  obtain ⟨c,hc,_,livec⟩ := step_kidsL hn bad (by decide +kernel)
  have h := List.all_eq_true.mp kids14 c hc
  simp only [Bool.or_eq_true,beq_iff_eq] at h
  rcases h with h | h
  · exact covered_sound h livec
  · rw [h] at livec
    exact impossible1 livec
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma kids15 : (kidsL 10 exception15).all (fun l => ((covered 10 l) || ((l.toFinset == exception2.toFinset) || ((l.toFinset == exception4.toFinset) || (l.toFinset == exception7.toFinset))))) = true := by decide +kernel
lemma impossible15 (bad : live bopP uopP M60 11 exception15.toFinset) : False := by
  have hn : exception15.Nodup := by decide +kernel
  obtain ⟨c,hc,_,livec⟩ := step_kidsL hn bad (by decide +kernel)
  have h := List.all_eq_true.mp kids15 c hc
  simp only [Bool.or_eq_true,beq_iff_eq] at h
  rcases h with h | h | h | h
  · exact covered_sound h livec
  · rw [h] at livec
    exact impossible2 livec
  · rw [h] at livec
    exact impossible4 livec
  · rw [h] at livec
    exact impossible7 livec
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma kids16 : (kidsL 10 exception16).all (fun l => ((covered 10 l) || (l.toFinset == exception4.toFinset))) = true := by decide +kernel
lemma impossible16 (bad : live bopP uopP M60 11 exception16.toFinset) : False := by
  have hn : exception16.Nodup := by decide +kernel
  obtain ⟨c,hc,_,livec⟩ := step_kidsL hn bad (by decide +kernel)
  have h := List.all_eq_true.mp kids16 c hc
  simp only [Bool.or_eq_true,beq_iff_eq] at h
  rcases h with h | h
  · exact covered_sound h livec
  · rw [h] at livec
    exact impossible4 livec
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma kids17 : (kidsL 10 exception17).all (fun l => ((covered 10 l) || ((l.toFinset == exception3.toFinset) || (l.toFinset == exception8.toFinset)))) = true := by decide +kernel
lemma impossible17 (bad : live bopP uopP M60 11 exception17.toFinset) : False := by
  have hn : exception17.Nodup := by decide +kernel
  obtain ⟨c,hc,_,livec⟩ := step_kidsL hn bad (by decide +kernel)
  have h := List.all_eq_true.mp kids17 c hc
  simp only [Bool.or_eq_true,beq_iff_eq] at h
  rcases h with h | h | h
  · exact covered_sound h livec
  · rw [h] at livec
    exact impossible3 livec
  · rw [h] at livec
    exact impossible8 livec
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma kids18 : (kidsL 10 exception18).all (fun l => ((covered 10 l) || ((l.toFinset == exception6.toFinset) || (l.toFinset == exception7.toFinset)))) = true := by decide +kernel
lemma impossible18 (bad : live bopP uopP M60 11 exception18.toFinset) : False := by
  have hn : exception18.Nodup := by decide +kernel
  obtain ⟨c,hc,_,livec⟩ := step_kidsL hn bad (by decide +kernel)
  have h := List.all_eq_true.mp kids18 c hc
  simp only [Bool.or_eq_true,beq_iff_eq] at h
  rcases h with h | h | h
  · exact covered_sound h livec
  · rw [h] at livec
    exact impossible6 livec
  · rw [h] at livec
    exact impossible7 livec
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma kids19 : (kidsL 10 exception19).all (fun l => ((covered 10 l) || (l.toFinset == exception8.toFinset))) = true := by decide +kernel
lemma impossible19 (bad : live bopP uopP M60 11 exception19.toFinset) : False := by
  have hn : exception19.Nodup := by decide +kernel
  obtain ⟨c,hc,_,livec⟩ := step_kidsL hn bad (by decide +kernel)
  have h := List.all_eq_true.mp kids19 c hc
  simp only [Bool.or_eq_true,beq_iff_eq] at h
  rcases h with h | h
  · exact covered_sound h livec
  · rw [h] at livec
    exact impossible8 livec
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma kids20 : (kidsL 11 exception20).all (fun l => ((covered 11 l) || (l.toFinset == exception9.toFinset))) = true := by decide +kernel
lemma impossible20 (bad : live bopP uopP M60 12 exception20.toFinset) : False := by
  have hn : exception20.Nodup := by decide +kernel
  obtain ⟨c,hc,_,livec⟩ := step_kidsL hn bad (by decide +kernel)
  have h := List.all_eq_true.mp kids20 c hc
  simp only [Bool.or_eq_true,beq_iff_eq] at h
  rcases h with h | h
  · exact covered_sound h livec
  · rw [h] at livec
    exact impossible9 livec
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma kids21 : (kidsL 11 exception21).all (fun l => ((covered 11 l) || ((l.toFinset == exception10.toFinset) || ((l.toFinset == exception11.toFinset) || ((l.toFinset == exception12.toFinset) || ((l.toFinset == exception13.toFinset) || ((l.toFinset == exception14.toFinset) || ((l.toFinset == exception15.toFinset) || ((l.toFinset == exception16.toFinset) || ((l.toFinset == exception17.toFinset) || ((l.toFinset == exception18.toFinset) || (l.toFinset == exception19.toFinset)))))))))))) = true := by decide +kernel
lemma impossible21 (bad : live bopP uopP M60 12 exception21.toFinset) : False := by
  have hn : exception21.Nodup := by decide +kernel
  obtain ⟨c,hc,_,livec⟩ := step_kidsL hn bad (by decide +kernel)
  have h := List.all_eq_true.mp kids21 c hc
  simp only [Bool.or_eq_true,beq_iff_eq] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h
  · exact covered_sound h livec
  · rw [h] at livec
    exact impossible10 livec
  · rw [h] at livec
    exact impossible11 livec
  · rw [h] at livec
    exact impossible12 livec
  · rw [h] at livec
    exact impossible13 livec
  · rw [h] at livec
    exact impossible14 livec
  · rw [h] at livec
    exact impossible15 livec
  · rw [h] at livec
    exact impossible16 livec
  · rw [h] at livec
    exact impossible17 livec
  · rw [h] at livec
    exact impossible18 livec
  · rw [h] at livec
    exact impossible19 livec
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma bankCover : ROOTS.all (fun l => ((covered 12 l) || ((l.toFinset == exception20.toFinset) || (l.toFinset == exception21.toFinset)))) = true := by decide +kernel
theorem roots_no_live (l : List ℕ) (hl : l ∈ ROOTS) (_ : l.Nodup) (bad : live bopP uopP M60 12 l.toFinset) : False := by
  have h := List.all_eq_true.mp bankCover l hl
  simp only [Bool.or_eq_true,beq_iff_eq] at h
  rcases h with h | h | h
  · exact covered_sound h bad
  · rw [h] at bad
    exact impossible20 bad
  · rw [h] at bad
    exact impossible21 bad
theorem refute_core (C : Circuit) (hF : ∀ g ∈ C.gates, okGateN g) (hs : C.size ≤ 12)
    (hrep : PEqualNP.Represents.Represents (fun u v : Fin 6 => (2009737202 : ℕ).testBit (6 * u.val + v.val)) C) : False := by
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

end PEqualNP.Outside.V_meta_125266__k13
namespace PEqualNP.Outside.V_meta_125266__k13.Finish
open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds PEqualNP.Represents
theorem lower (D : Circuit) (hf : FanInTwo D) (hrep : Represents (fun (i j : Fin 6) => Nat.testBit 2009737202 (6*i.val+j.val)) D) : 13 ≤ D.size := by
  by_contra h
  have hs : D.size ≤ 12 := by omega
  exact refute_core D (fun g hg => ⟨(hf g hg).1, (hf g hg).2, by simp [NT]⟩) hs hrep
end PEqualNP.Outside.V_meta_125266__k13.Finish
namespace PEqualNP.Outside.V_meta_125266__k13
def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [10, 1]⟩, ⟨.or, [11, 12]⟩, ⟨.or, [11, 2]⟩, ⟨.or, [13, 7]⟩, ⟨.or, [5, 15]⟩, ⟨.and, [14, 12]⟩, ⟨.or, [17, 5]⟩, ⟨.not, [18]⟩, ⟨.or, [6, 19]⟩, ⟨.and, [20, 16]⟩, ⟨.or, [6, 8]⟩, ⟨.and, [4, 22]⟩, ⟨.or, [21, 23]⟩], 24⟩
theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
end PEqualNP.Outside.V_meta_125266__k13

open PEqualNP.Outside.V_meta_125266__k13 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.V_meta_125266__k13 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 2009737202 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 2009737202 (6 * i.val + j.val)) C →
  13 ≤ C.size) := by
  refine ⟨⟨witness, basis, ?_, ?_, ?_⟩, fun C hb _ hr => Finish.lower C hb hr⟩
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · unfold PEqualNP.Represents.Represents
    decide +kernel
