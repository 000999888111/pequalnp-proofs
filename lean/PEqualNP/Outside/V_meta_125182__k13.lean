import Mathlib
import PEqualNP.Defs
import PEqualNP.Defs.MetaComplexityLgpMono
import PEqualNP.Defs.NestedCoverCircuit
import PEqualNP.Defs.Represents


namespace PEqualNP.Outside.V_meta_125182__k13_aux
namespace Table124797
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

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem build_mono {k n : ℕ} {av : Finset α} (h : build bop uop goal k av) (hle : k ≤ n) :
    build bop uop goal n av := by
  induction hle with
  | refl => exact h
  | step _ ih => exact Or.inl ih

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ins_perm (w : ℕ) (l : List ℕ) : (ins w l).Perm (w :: l) := by
  induction l with
  | nil => exact .refl _
  | cons x xs ih =>
    unfold ins
    by_cases h : Nat.ble w x = true
    · simp [h]
    · simp only [h]
      exact (ih.cons x).trans (.swap _ _ _)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ins_toFinset (w : ℕ) (l : List ℕ) : (ins w l).toFinset = insert w l.toFinset := by
  ext x; simp [(ins_perm w l).mem_iff]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ins_nodup {w : ℕ} {l : List ℕ} (hw : w ∉ l) (hn : l.Nodup) : (ins w l).Nodup :=
  (ins_perm w l).nodup_iff.mpr (List.nodup_cons.mpr ⟨hw, hn⟩)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mem_ins {w x : ℕ} {l : List ℕ} : x ∈ ins w l ↔ x = w ∨ x ∈ l := by
  simpa using (ins_perm w l).mem_iff (a := x)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ins_length (w : ℕ) (l : List ℕ) : (ins w l).length = l.length + 1 := by
  simpa using (ins_perm w l).length_eq

def sortL : List ℕ → List ℕ
  | [] => []
  | x :: xs => ins x (sortL xs)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sortL_perm (l : List ℕ) : (sortL l).Perm l := by
  induction l with
  | nil => exact .refl _
  | cons x xs ih => exact (ins_perm x (sortL xs)).trans (ih.cons x)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sortL_toFinset (l : List ℕ) : (sortL l).toFinset = l.toFinset := by
  ext x; simp [(sortL_perm l).mem_iff]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sortL_nodup {l : List ℕ} (hn : l.Nodup) : (sortL l).Nodup :=
  (sortL_perm l).nodup_iff.mpr hn

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem singleton_list {goal : ℕ} {ws : List ℕ} (hn : ws.Nodup) (hs : ws.toFinset = {goal}) :
    ws = [goal] := by
  have hc := List.toFinset_card_of_nodup hn; rw [hs] at hc
  cases ws with
  | nil => simp at hc
  | cons w ws =>
    cases ws with
    | nil => simpa using hs
    | cons => simp at hc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem all_first {β : Type} (L : List β) (f : β → Bool) (c : ℕ)
    (h1 : (L.take c).all f = true) (h2 : (L.drop c).all f = true) : L.all f = true := by
  rw [← List.take_append_drop c L, List.all_append, h1, h2]; rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem all_next {β : Type} (L : List β) (f : β → Bool) (s c : ℕ)
    (h1 : ((L.drop s).take c).all f = true) (h2 : (L.drop (s + c)).all f = true) :
    (L.drop s).all f = true := by
  have h2' : ((L.drop s).drop c).all f = true := by rwa [List.drop_drop]
  rw [← List.take_append_drop c (L.drop s), List.all_append, h1, h2']; rfl

end Lists

section FastP

def P : ℕ := 0x40
def M60 : ℕ := 0xffffffffffffffff
def P60 : ℕ := 0x10000000000000000
def M2 : ℕ := 0xffffffffffffffffffffffffffffffff
def NGOAL : ℕ := 0xffffffffffffffff0000000000000000
def NT : Bool := true

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hM60_def : M60 = 2 ^ P - 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hP60_def : P60 = 2 ^ P := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hM2_def : M2 = 2 ^ (2 * P) - 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hNGOAL_def : M2 ^^^ M60 = NGOAL := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hM60_proper : M60 ≠ 0 ∧ M60 ≠ M2 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma land_eq (a b : ℕ) : Nat.land a b = a &&& b := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lor_eq (a b : ℕ) : Nat.lor a b = a ||| b := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma xor_eq (a b : ℕ) : Nat.xor a b = a ^^^ b := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma shr_eq (a b : ℕ) : Nat.shiftRight a b = a >>> b := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mod_eq (a b : ℕ) : Nat.mod a b = a % b := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma testBit_M60 (r : ℕ) : M60.testBit r = decide (r < P) := by
  rw [hM60_def, Nat.testBit_two_pow_sub_one]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma testBit_M2 (r : ℕ) : M2.testBit r = decide (r < 2 * P) := by
  rw [hM2_def, Nat.testBit_two_pow_sub_one]

def bopP (a b : ℕ) : Finset ℕ := ({a &&& b, a ||| b} : Finset ℕ).filter (fun z => z ≠ 0 ∧ z ≠ M2)
def uopP (a : ℕ) : Finset ℕ := if NT then ({M2 ^^^ a} : Finset ℕ).filter (fun z => z ≠ 0 ∧ z ≠ M2) else ∅

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bopP_comm (a b : ℕ) : bopP a b = bopP b a := by
  simp [bopP, Nat.and_comm, Nat.or_comm, Finset.pair_comm]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ncuts_nil (d : Bool) : ncuts d [] = 0 := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ncuts_cons (d : Bool) (w : ℕ) (ws : List ℕ) : ncuts d (w :: ws) = (nsep d w) ||| ncuts d ws := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ncuts_append (d : Bool) (l1 l2 : List ℕ) :
    ncuts d (l1 ++ l2) = ncuts d l1 ||| ncuts d l2 := by
  induction l1 with
  | nil => simp [ncuts_nil]
  | cons x xs ih => simp [ncuts_cons, ih, Nat.or_assoc]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem testBit_nsep0 (x r : ℕ) :
    (nsep0 x).testBit r = (decide (r < P) && (x.testBit r && !(x.testBit (P + r)))) := by
  unfold nsep0
  rw [land_eq, mod_eq, xor_eq, mod_eq, shr_eq, hP60_def, Nat.testBit_land,
      Nat.testBit_mod_two_pow, Nat.testBit_xor, testBit_M60, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  by_cases h : r < P <;> simp [h]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem testBit_nsepA (x r : ℕ) :
    (nsepA x).testBit r = (decide (r < P) && (!(x.testBit r) && x.testBit (P + r))) := by
  unfold nsepA
  rw [land_eq, xor_eq, mod_eq, mod_eq, shr_eq, hP60_def, Nat.testBit_land,
      Nat.testBit_xor, testBit_M60, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  by_cases h : r < P <;> simp [h]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem testBit_nsep1 (x r : ℕ) :
    (nsep1 x).testBit r = (decide (r < P) && (x.testBit r != x.testBit (P + r))) := by
  unfold nsep1
  rw [xor_eq, mod_eq, mod_eq, shr_eq, hP60_def, Nat.testBit_xor,
      Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  by_cases h : r < P <;> simp [h]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem testBit_ncuts (d : Bool) (ws : List ℕ) (r : ℕ) :
    (ncuts d ws).testBit r = ws.any (fun w => (nsep d w).testBit r) := by
  induction ws with
  | nil => simp [ncuts_nil]
  | cons w ws ih => simp [ncuts_cons, ih]

def len (ws : List ℕ) : ℕ := List.rec (motive := fun _ => ℕ) 0 (fun _ _ ih => Nat.succ ih) ws
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem len_eq (ws : List ℕ) : len ws = ws.length := by
  induction ws with
  | nil => rfl
  | cons _ _ ih => change len _ + 1 = _ + 1; rw [ih]

def memN (w : ℕ) (ws : List ℕ) : Bool :=
  List.rec (motive := fun _ => Bool) false (fun x _ ih => Bool.rec ih true (Nat.beq w x)) ws

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem orB_eq (x y : Bool) : orB x y = (x || y) := by cases x <;> rfl

def frc (w : ℕ) (k : ℕ → Bool) : Bool :=
  Nat.rec (motive := fun _ => Bool) (k Nat.zero) (fun m _ => k (Nat.succ m)) w
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem frc_eq (w : ℕ) (k : ℕ → Bool) : frc w k = k w := by cases w <;> rfl

def frcT {α : Type} (w : ℕ) (k : ℕ → α) : α :=
  Nat.rec (motive := fun _ => α) (k Nat.zero) (fun m _ => k (Nat.succ m)) w
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem revK_eq (xs : List ℕ) : ∀ acc k, revK xs acc k = k (xs.reverse ++ acc) := by
  induction xs with
  | nil => intro _ _; rfl
  | cons x xs ih => intro acc k; change revK xs (x :: acc) k = _; rw [ih]; simp

def insK (w : ℕ) (l : List ℕ) (k : List ℕ → Bool) : Bool :=
  List.rec (motive := fun _ => (List ℕ → Bool) → Bool) (fun k => k [w])
    (fun x xs ih k => Bool.rec (ih (fun l2 => k (x :: l2))) (k (w :: x :: xs)) (Nat.ble w x)) l k
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem insK_eq (w : ℕ) (l : List ℕ) : ∀ k, insK w l k = k (ins w l) := by
  induction l with
  | nil => intro _; rfl
  | cons x xs ih =>
    intro k
    change Bool.rec (motive := fun _ => Bool) (insK w xs (fun l2 => k (x :: l2))) (k (w :: x :: xs)) (Nat.ble w x) = _
    rw [brec, ih]; by_cases h : Nat.ble w x = true <;> simp [ins, h]

def call (next : List ℕ → Bool) (c : List ℕ) : Bool := Bool.rec false true (next c)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem stepF_eq (k1 : ℕ) (next : List ℕ → Bool) (ws : List ℕ) :
    stepF k1 next ws = ((ws == [M60]) || (kidsL k1 ws).any next) := by
  unfold stepF kidsL bScan uScan
  rw [orB_eq, isGoal_eq]
  congr 1
  simp only [brec, orB_eq, outerAux_eq, uAux_eq]
  cases NT <;> cases Nat.beq (len ws) (Nat.succ (Nat.succ k1)) <;>
    cases Nat.beq (ncuts false ws) M60 <;> simp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bopP_sep (r : ℕ) (_hr : r < P) (a b z : ℕ) (hz : z ∈ bopP a b)
    (hd : z.testBit r ≠ z.testBit (P + r)) :
    a.testBit r ≠ a.testBit (P + r) ∨ b.testBit r ≠ b.testBit (P + r) := by
  simp only [bopP, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz.1 with rfl | rfl <;> revert hd <;>
    simp only [Nat.testBit_land, Nat.testBit_lor] <;>
    cases a.testBit r <;> cases a.testBit (P + r) <;> cases b.testBit r <;> cases b.testBit (P + r) <;> simp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bopP_mon (r : ℕ) (a b z : ℕ) (hz : z ∈ bopP a b)
    (hd : z.testBit r = true ∧ z.testBit (P + r) = false) :
    (a.testBit r = true ∧ a.testBit (P + r) = false) ∨ (b.testBit r = true ∧ b.testBit (P + r) = false) := by
  simp only [bopP, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz.1 with rfl | rfl <;> revert hd <;>
    simp only [Nat.testBit_land, Nat.testBit_lor] <;>
    cases a.testBit r <;> cases a.testBit (P + r) <;> cases b.testBit r <;> cases b.testBit (P + r) <;> simp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bopP_anti (r : ℕ) (a b z : ℕ) (hz : z ∈ bopP a b)
    (hd : z.testBit r = false ∧ z.testBit (P + r) = true) :
    (a.testBit r = false ∧ a.testBit (P + r) = true) ∨ (b.testBit r = false ∧ b.testBit (P + r) = true) := by
  simp only [bopP, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz.1 with rfl | rfl <;> revert hd <;>
    simp only [Nat.testBit_land, Nat.testBit_lor] <;>
    cases a.testBit r <;> cases a.testBit (P + r) <;> cases b.testBit r <;> cases b.testBit (P + r) <;> simp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma disjPair_of_live {k : ℕ} {ws : List ℕ} (hn : ws.Nodup)
    (h : live bopP uopP M60 k ws.toFinset) (hc : ws.length = k) : disjPair ws = true := by
  unfold disjPair; rw [brec]
  by_cases h0 : Nat.beq (ncuts false ws) M60 = true
  · simp only [h0, ↓reduceIte]
  · simp only [h0, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨R, S, hR, hS, hdisj, hcov⟩ := live_slack1_split k ws.toFinset h (by rw [List.toFinset_card_of_nodup hn, hc])
    exact disjPairGo_of_split ws hn R S 0 0 hR hS hdisj (fun r hr => Or.inr (Or.inr (hcov r hr))) (fun _ _ => ⟨by simp, by simp⟩)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hNGOAL_inv (x : ℕ) (hx : M2 ^^^ x = M60) : x = NGOAL := by
  rw [← hNGOAL_def, ← hx, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ncuts_ins (d : Bool) (w : ℕ) (l : List ℕ) : ncuts d (ins w l) = nsep d w ||| ncuts d l := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [testBit_ncuts, Nat.testBit_lor, testBit_ncuts]
  cases h : (nsep d w).testBit r
  · simp only [Bool.false_or]; apply Bool.eq_iff_iff.mpr; simp [(ins_perm w l).mem_iff, h]
  · simp only [Bool.true_or]; apply Bool.eq_iff_iff.mpr; simp [(ins_perm w l).mem_iff, h]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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

end CircP
end Table124797
namespace Projection124797
variable {R : ℕ → ℕ}
def op (d : Bool) (a b : ℕ) : ℕ := bif d then a ||| b else a &&& b
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma op_comm (d : Bool) (a b : ℕ) : op d a b = op d b a := by
  cases d <;> simp [op, Nat.and_comm, Nat.or_comm]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma op_bit (d : Bool) (a b i : ℕ) : (op d a b).testBit i =
    bif d then a.testBit i || b.testBit i else a.testBit i && b.testBit i := by
  cases d <;> simp [op]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma op_self (d : Bool) (a : ℕ) : op d a a = a := by cases d <;> simp [op]
def Al (R : ℕ → ℕ) (d : Bool) (a b : ℕ) : Prop := (R a &&& R b) ≤ (bif d then 1 else 0)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Al.symm {d : Bool} {a b : ℕ} (h : Al R d a b) : Al R d b a := by unfold Al at *; rwa [Nat.and_comm]
def Z0 : ℕ → ℕ := fun _ => 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma al0 (d : Bool) (a b : ℕ) : Al Z0 d a b := by simp [Al, Z0]
inductive Sol (R : ℕ → ℕ) (m T : ℕ) : ℕ → Set ℕ → Prop
  | done {q : ℕ} {S : Set ℕ} : T ∈ S → Sol R m T q S
  | un {q : ℕ} {S : Set ℕ} {a : ℕ} : a ∈ S → Sol R m T q (insert (a ^^^ m) S) → Sol R m T (q + 1) S
  | bi {q : ℕ} {S : Set ℕ} {d : Bool} {a b : ℕ} : a ∈ S → b ∈ S → Al R d a b →
      Sol R m T q (insert (op d a b) S) → Sol R m T (q + 1) S
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Sol.mono {m T q : ℕ} {S : Set ℕ} (h : Sol R m T q S) :
    ∀ {q' : ℕ} {S' : Set ℕ}, q ≤ q' → S ⊆ S' → Sol R m T q' S' := by
  induction h with
  | done h => intro q' S' _ hs; exact .done (hs h)
  | un h _ ih =>
    intro q' S' hq hs
    obtain ⟨r, rfl⟩ : ∃ r, q' = r + 1 := ⟨q' - 1, by omega⟩
    exact .un (hs h) (ih (by omega) (Set.insert_subset_insert hs))
  | bi h1 h2 ha _ ih =>
    intro q' S' hq hs
    obtain ⟨r, rfl⟩ : ∃ r, q' = r + 1 := ⟨q' - 1, by omega⟩
    exact .bi (hs h1) (hs h2) ha (ih (by omega) (Set.insert_subset_insert hs))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Sol.rel {R' : ℕ → ℕ} {m T q : ℕ} {S : Set ℕ} (h : Sol R m T q S) (hR : ∀ d a b, Al R d a b → Al R' d a b) : Sol R' m T q S := by
  induction h with
  | done h => exact .done h
  | un h _ ih => exact .un h ih
  | bi h1 h2 ha _ ih => exact .bi h1 h2 (hR _ _ _ ha) ih
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Sol.to0 {m T q : ℕ} {S : Set ℕ} (h : Sol R m T q S) : Sol Z0 m T q S := h.rel fun d a b _ => al0 d a b
inductive Live (R : ℕ → ℕ) (m T : ℕ) : ℕ → ℕ → Finset ℕ → Prop
  | stop : Live R m T 0 0 {T}
  | un {k t : ℕ} {a : ℕ} {U : Finset ℕ} : Live R m T k t (insert (a ^^^ m) U) →
      Live R m T (k + 1) (t + 1) (insert a U)
  | bi {k t : ℕ} {d : Bool} {a b : ℕ} {U : Finset ℕ} : a ≠ b → Al R d a b → Live R m T k t (insert (op d a b) U) →
      Live R m T (k + 1) t (insert a (insert b U))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Live.sol {m T k t : ℕ} {S : Finset ℕ} (h : Live R m T k t S) : Sol Z0 m T k (S : Set ℕ) := by
  induction h with
  | stop => exact .done (by simp)
  | @un k t a U _ ih =>
    refine .un (a := a) (by simp) (ih.mono le_rfl ?_)
    intro x hx; simp at hx ⊢; tauto
  | @bi k t d a b U _ _ _ ih =>
    refine .bi (d := d) (a := a) (b := b) (by simp) (by simp) (al0 _ _ _) (ih.mono le_rfl ?_)
    intro x hx; simp at hx ⊢; tauto
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Sol.live {m T q : ℕ} {S : Set ℕ} (h : Sol R m T q S) :
    ∃ k ≤ q, ∃ t, ∃ S0 : Finset ℕ, (S0 : Set ℕ) ⊆ S ∧ Live R m T k t S0 := by
  induction h with
  | @done q S h => exact ⟨0, by omega, 0, {T}, by simpa using h, .stop⟩
  | @un q S a ha _ ih =>
    obtain ⟨k, hk, t, S1, hs, hl⟩ := ih
    by_cases hg : a ^^^ m ∈ S1
    · refine ⟨k + 1, by omega, t + 1, insert a (S1.erase (a ^^^ m)), ?_, .un (by rwa [Finset.insert_erase hg])⟩
      intro x hx
      simp at hx
      rcases hx with rfl | ⟨h1, h2⟩
      · exact ha
      · exact (hs h1).resolve_left h2
    · exact ⟨k, by omega, t, S1, fun x hx => (hs hx).resolve_left (fun e => hg (e ▸ hx)), hl⟩
  | @bi q S d a b ha hb hal _ ih =>
    obtain ⟨k, hk, t, S1, hs, hl⟩ := ih
    by_cases hg : op d a b ∈ S1
    · by_cases hab : a = b
      · subst hab; rw [op_self] at hs
        exact ⟨k, by omega, t, S1, fun x hx => (hs hx).elim (fun e => e ▸ ha) id, hl⟩
      refine ⟨k + 1, by omega, t, insert a (insert b (S1.erase (op d a b))), ?_, .bi hab hal (by rwa [Finset.insert_erase hg])⟩
      intro x hx
      simp at hx
      rcases hx with rfl | rfl | ⟨h1, h2⟩
      · exact ha
      · exact hb
      · exact (hs h1).resolve_left h2
    · exact ⟨k, by omega, t, S1, fun x hx => (hs hx).resolve_left (fun e => hg (e ▸ hx)), hl⟩
def C (m : ℕ) (S : Set ℕ) : Set ℕ := S ∪ {0, m}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma C_mono {m : ℕ} {S S' : Set ℕ} (h : S ⊆ S') : C m S ⊆ C m S' := Set.union_subset_union_left _ h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_C (m : ℕ) (S : Set ℕ) : S ⊆ C m S := Set.subset_union_left
def Un (m a : ℕ) (S S' : Finset ℕ) : Prop := ∃ U, S = insert a U ∧ S' = insert (a ^^^ m) U
def Bi (R : ℕ → ℕ) (d : Bool) (a b : ℕ) (S S' : Finset ℕ) : Prop :=
  a ≠ b ∧ ∃ U, S = insert a (insert b U) ∧ S' = insert (op d a b) U ∧ Al R d a b
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Un.live {m T a k t : ℕ} {S S' : Finset ℕ} (h : Un m a S S') (hl : Live R m T k t S') :
    Live R m T (k + 1) (t + 1) S := by obtain ⟨U, rfl, rfl⟩ := h; exact .un hl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Bi.live {m T a b k t : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') (hl : Live R m T k t S') :
    Live R m T (k + 1) t S := by obtain ⟨hab, U, rfl, rfl, hal⟩ := h; exact .bi hab hal hl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Bi.symm {a b : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') : Bi R d b a S S' := by
  obtain ⟨hab, U, rfl, rfl, hal⟩ := h
  exact ⟨hab.symm, U, Finset.insert_comm _ _ _, by rw [op_comm], hal.symm⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Un.sub {m a : ℕ} {S S' : Finset ℕ} (h : Un m a S S') : a ∈ S ∧ S' ⊆ insert (a ^^^ m) S := by
  obtain ⟨U, rfl, rfl⟩ := h
  exact ⟨by simp, Finset.insert_subset_insert _ (Finset.subset_insert _ _)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Bi.sub {a b : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') :
    a ∈ S ∧ b ∈ S ∧ S' ⊆ insert (op d a b) S := by
  obtain ⟨_, U, rfl, rfl, _⟩ := h
  refine ⟨by simp, by simp, Finset.insert_subset_insert _ ?_⟩
  intro x hx; simp [hx]
def Min (R : ℕ → ℕ) (m T k t : ℕ) (S : Finset ℕ) : Prop := Live R m T k t S ∧ ∀ q < k, ¬ Sol Z0 m T q (C m S)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Un.sol {m T a q : ℕ} {S S' : Finset ℕ} (h : Un m a S S') (hs : Sol Z0 m T q (C m S')) :
    Sol Z0 m T (q + 1) (C m S) := by
  obtain ⟨ha, hsub⟩ := h.sub
  refine .un (a := a) (sub_C _ _ (by simpa using ha)) (hs.mono le_rfl ?_)
  intro x hx
  rcases hx with hx | hx
  · have := hsub hx; simp at this
    rcases this with rfl | h'
    · exact Or.inl rfl
    · exact Or.inr (Or.inl h')
  · exact Or.inr (Or.inr hx)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Bi.sol {m T a b q : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') (hs : Sol Z0 m T q (C m S')) :
    Sol Z0 m T (q + 1) (C m S) := by
  obtain ⟨ha, hb, hsub⟩ := h.sub
  refine .bi (d := d) (a := a) (b := b) (sub_C _ _ (by simpa using ha)) (sub_C _ _ (by simpa using hb)) (al0 _ _ _) (hs.mono le_rfl ?_)
  intro x hx
  rcases hx with hx | hx
  · have := hsub hx; simp at this
    rcases this with rfl | h'
    · exact Or.inl rfl
    · exact Or.inr (Or.inl h')
  · exact Or.inr (Or.inr hx)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Un.min {m T a k t : ℕ} {S S' : Finset ℕ} (h : Un m a S S') (hl : Live R m T k t S')
    (hm : ∀ q < k + 1, ¬ Sol Z0 m T q (C m S)) : Min R m T k t S' :=
  ⟨hl, fun q hq hs => hm (q + 1) (by omega) (h.sol hs)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Bi.min {m T a b k t : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') (hl : Live R m T k t S')
    (hm : ∀ q < k + 1, ¬ Sol Z0 m T q (C m S)) : Min R m T k t S' :=
  ⟨hl, fun q hq hs => hm (q + 1) (by omega) (h.sol hs)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Un.fresh {m T a k t : ℕ} {S S' : Finset ℕ} (h : Un m a S S') (hl : Live R m T k t S')
    (hm : ∀ q < k + 1, ¬ Sol Z0 m T q (C m S)) : a ^^^ m ∉ C m S := by
  intro hg
  apply hm k (by omega)
  refine hl.sol.mono le_rfl fun x hx => ?_
  have := h.sub.2 hx; simp at this
  rcases this with rfl | h'
  · exact hg
  · exact Or.inl h'
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Bi.fresh {m T a b k t : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') (hl : Live R m T k t S')
    (hm : ∀ q < k + 1, ¬ Sol Z0 m T q (C m S)) : op d a b ∉ C m S := by
  intro hg
  apply hm k (by omega)
  refine hl.sol.mono le_rfl fun x hx => ?_
  have := h.sub.2.2 hx; simp at this
  rcases this with rfl | h'
  · exact hg
  · exact Or.inl h'
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Min.size {m T : ℕ} : ∀ {k t : ℕ} {S : Finset ℕ}, Min R m T k t S → S.card + t ≤ k + 1 ∧ t ≤ k := by
  intro k t S ⟨hl, hm⟩
  induction hl with
  | stop => simp
  | @un k t a U hl ih =>
    have hu : Un m a (insert a U) (insert (a ^^^ m) U) := ⟨U, rfl, rfl⟩
    have ih := ih (hu.min hl hm).2
    have hf : a ^^^ m ∉ U := fun h => hu.fresh hl hm (sub_C _ _ (by simp [h]))
    have h1 := Finset.card_insert_le a U
    rw [Finset.card_insert_of_notMem hf] at ih; omega
  | @bi k t d a b U hab hal hl ih =>
    have hu : Bi R d a b (insert a (insert b U)) (insert (op d a b) U) := ⟨hab, U, rfl, rfl, hal⟩
    have ih := ih (hu.min hl hm).2
    have hf : op d a b ∉ U := fun h => hu.fresh hl hm (sub_C _ _ (by simp [h]))
    have h1 := Finset.card_insert_le a (insert b U)
    have h2 := Finset.card_insert_le b U
    rw [Finset.card_insert_of_notMem hf] at ih; omega
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma and_op (d : Bool) (a b n : ℕ) : op d a b &&& n = op d (a &&& n) (b &&& n) := by
  apply Nat.eq_of_testBit_eq; intro i
  cases d <;> simp [op_bit] <;> grind
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma and_neg {m n : ℕ} (hn : n &&& m = n) (a : ℕ) : (a ^^^ m) &&& n = (a &&& n) ^^^ n := by
  apply Nat.eq_of_testBit_eq; intro i
  have := congrArg (fun x => x.testBit i) hn
  simp at this ⊢
  grind
abbrev Cst (n x : ℕ) : Prop := x &&& n = 0 ∨ x &&& n = n
def Im (n : ℕ) (S : Finset ℕ) : Set ℕ := (fun x => x &&& n) '' (S : Set ℕ)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Im_mem {n x : ℕ} {S : Finset ℕ} (h : x ∈ S) : x &&& n ∈ C n (Im n S) := Or.inl ⟨x, by simpa using h, rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Cst_mem {n x : ℕ} {S : Set ℕ} (h : Cst n x) : x &&& n ∈ C n S := by
  rcases h with h | h <;> simp [C, h]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Cst_neg {m n a : ℕ} (hn : n &&& m = n) : Cst n (a ^^^ m) ↔ Cst n a := by
  unfold Cst; rw [and_neg hn]
  constructor
  · rintro (h | h)
    · right; have := congrArg (· ^^^ n) h; simpa using this
    · left; have := congrArg (· ^^^ n) h; simpa using this
  · rintro (h | h) <;> simp [h]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma op_cst {n a b : ℕ} (d : Bool) (ha : Cst n a) :
    op d a b &&& n = 0 ∨ op d a b &&& n = n ∨ op d a b &&& n = b &&& n := by
  rw [and_op]
  rcases ha with h | h <;> rw [h] <;> cases d
  · left; simp [op]
  · right; right; simp [op]
  · right; right; apply Nat.eq_of_testBit_eq; intro i; simp [op]
  · right; left; apply Nat.eq_of_testBit_eq; intro i; simp [op]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma op_cst2 {n a b : ℕ} (d : Bool) (ha : Cst n a) (hb : Cst n b) : Cst n (op d a b) := by
  rcases op_cst (b := b) d ha with h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · unfold Cst at hb ⊢; rw [h]; exact hb
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma op_cst_mem {n a b : ℕ} {S : Finset ℕ} (d : Bool) (h : Cst n a ∨ Cst n b) (ha : a ∈ S) (hb : b ∈ S) :
    op d a b &&& n ∈ C n (Im n S) := by
  rcases h with h | h
  · rcases op_cst (b := b) d h with e | e | e <;> rw [e]
    · simp [C]
    · simp [C]
    · exact Im_mem hb
  · rw [op_comm]
    rcases op_cst (b := a) d h with e | e | e <;> rw [e]
    · simp [C]
    · simp [C]
    · exact Im_mem ha
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma C_Im_sub {n g : ℕ} {S S' : Finset ℕ} {Q : Set ℕ} (h : S' ⊆ insert g S) (hg : g &&& n ∈ Q)
    (hQ : C n (Im n S) ⊆ Q) : C n (Im n S') ⊆ Q := by
  rintro x (⟨y, hy, rfl⟩ | hx)
  · have := h hy; simp at this
    rcases this with rfl | h'
    · exact hg
    · exact hQ (Im_mem h')
  · exact hQ (Or.inr hx)
section proj
variable {m T n : ℕ} (hn : n &&& m = n)
include hn
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Un.im {a q : ℕ} {S S' : Finset ℕ} (h : Un m a S S') (hs : Sol Z0 n (T &&& n) q (C n (Im n S'))) :
    Sol Z0 n (T &&& n) (q + 1) (C n (Im n S)) := by
  obtain ⟨ha, hsub⟩ := h.sub
  refine .un (Im_mem ha) (hs.mono le_rfl (C_Im_sub hsub ?_ (Set.subset_insert _ _)))
  rw [and_neg hn]; exact Or.inl rfl
omit hn in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Bi.im {a b q : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') (hs : Sol Z0 n (T &&& n) q (C n (Im n S'))) :
    Sol Z0 n (T &&& n) (q + 1) (C n (Im n S)) := by
  obtain ⟨ha, hb, hsub⟩ := h.sub
  refine .bi (d := d) (Im_mem ha) (Im_mem hb) (al0 _ _ _) (hs.mono le_rfl (C_Im_sub hsub ?_ (Set.subset_insert _ _)))
  rw [and_op]; exact Or.inl rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Un.kill {a q : ℕ} {S S' : Finset ℕ} (h : Un m a S S') (hc : Cst n a) (hs : Sol Z0 n (T &&& n) q (C n (Im n S'))) :
    Sol Z0 n (T &&& n) q (C n (Im n S)) :=
  hs.mono le_rfl (C_Im_sub h.sub.2 (Cst_mem ((Cst_neg hn).2 hc)) subset_rfl)
omit hn in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Bi.kill {a b q : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') (hc : Cst n a ∨ Cst n b)
    (hs : Sol Z0 n (T &&& n) q (C n (Im n S'))) : Sol Z0 n (T &&& n) q (C n (Im n S)) :=
  hs.mono le_rfl (C_Im_sub h.sub.2.2 (op_cst_mem d hc h.sub.1 h.sub.2.1) subset_rfl)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Min.const (hT0 : T &&& n ≠ 0) (hT1 : T &&& n ≠ n) {k t : ℕ} {S : Finset ℕ} (h : Min R m T k t S) :
    ∃ q, q + (S.filter (Cst n)).card ≤ k ∧ Sol Z0 n (T &&& n) q (C n (Im n S)) := by
  obtain ⟨hl, hm⟩ := h
  induction hl with
  | stop =>
    refine ⟨0, ?_, .done (Im_mem (by simp))⟩
    rw [Finset.filter_eq_empty_iff.2]; · simp
    intro x hx; simp at hx; subst hx
    rintro (h | h); exacts [hT0 h, hT1 h]
  | @un k t a U hl ih =>
    have hu : Un m a (insert a U) (insert (a ^^^ m) U) := ⟨U, rfl, rfl⟩
    obtain ⟨q, hq, hs⟩ := ih (hu.min hl hm).2
    have h1 : (U.filter (Cst n)).card ≤ ((insert (a ^^^ m) U).filter (Cst n)).card :=
      Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_insert _ _))
    by_cases hc : Cst n a
    · refine ⟨q, ?_, hu.kill hn hc hs⟩
      rw [Finset.filter_insert, ite_eq_left hc]
      have := Finset.card_insert_le a (U.filter (Cst n)); omega
    · refine ⟨q + 1, ?_, hu.im hn hs⟩
      rw [Finset.filter_insert, ite_eq_right hc]; omega
  | @bi k t d a b U hab hal hl ih =>
    have hu : Bi R d a b (insert a (insert b U)) (insert (op d a b) U) := ⟨hab, U, rfl, rfl, hal⟩
    obtain ⟨q, hq, hs⟩ := ih (hu.min hl hm).2
    have hf : op d a b ∉ U := fun h => hu.fresh hl hm (sub_C _ _ (by simp [h]))
    have h1 : (U.filter (Cst n)).card ≤ ((insert (op d a b) U).filter (Cst n)).card :=
      Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_insert _ _))
    have ca := Finset.card_insert_le a (U.filter (Cst n))
    have cb := Finset.card_insert_le b (U.filter (Cst n))
    by_cases hca : Cst n a
    · refine ⟨q, ?_, hu.kill (Or.inl hca) hs⟩
      rw [Finset.filter_insert, ite_eq_left hca, Finset.filter_insert]
      by_cases hcb : Cst n b
      · rw [ite_eq_left hcb]
        rw [Finset.filter_insert, ite_eq_left (op_cst2 d hca hcb), Finset.card_insert_of_notMem (by simp [hf])] at hq
        have := Finset.card_insert_le a (insert b (U.filter (Cst n))); omega
      · rw [ite_eq_right hcb]; omega
    · rw [Finset.filter_insert, ite_eq_right hca, Finset.filter_insert]
      by_cases hcb : Cst n b
      · refine ⟨q, ?_, hu.kill (Or.inr hcb) hs⟩
        rw [ite_eq_left hcb]; omega
      · refine ⟨q + 1, ?_, hu.im hs⟩
        rw [ite_eq_right hcb]; omega
end proj
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Min.proper {m T k t : ℕ} (hT : T &&& m = T) (hT0 : T ≠ 0) (hT1 : T ≠ m) {S : Finset ℕ} (hS : ∀ x ∈ S, x &&& m = x)
    (h : Min R m T k t S) : 0 ∉ S ∧ m ∉ S := by
  obtain ⟨q, hq, hs⟩ := h.const (n := m) (by simp) (by rwa [hT]) (by rwa [hT])
  have hi : Im m S = (S : Set ℕ) := by
    ext x; constructor
    · rintro ⟨y, hy, rfl⟩; have := hS y hy; simp only; rw [this]; exact hy
    · intro hx; exact ⟨x, hx, hS x hx⟩
  rw [hi, hT] at hs
  have key : ∀ x ∈ S, ¬ Cst m x := by
    intro x hx hc
    have : 0 < (S.filter (Cst m)).card := Finset.card_pos.2 ⟨x, by simp [hx, hc]⟩
    exact h.2 q (by omega) hs
  exact ⟨fun h0 => key 0 h0 (Or.inl (by simp)), fun h1 => key m h1 (Or.inr (by simp))⟩
def sepb (N : ℕ) (d : Bool) (w i : ℕ) : Bool :=
  bif d then xor (w.testBit i) (w.testBit (N + i)) else w.testBit i && !w.testBit (N + i)
def pos' (t : ℕ) : Bool := decide (0 < t)
section cov
variable {N m T i : ℕ} (m1 : m.testBit i = true) (m2 : m.testBit (N + i) = true)
  (t1 : T.testBit i = true) (t2 : T.testBit (N + i) = false)
include t1 t2 m1 m2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Live.cov {k t : ℕ} {S : Finset ℕ} (h : Live R m T k t S) : ∃ w ∈ S, sepb N (pos' t) w i = true := by
  induction h with
  | stop => exact ⟨T, by simp, by simp [sepb, pos', t1, t2]⟩
  | @un k t a U _ ih =>
    obtain ⟨w, hw, hs⟩ := ih
    have weak : sepb N true w i = true := by
      revert hs; cases pos' t <;> simp [sepb] <;> cases w.testBit i <;> cases w.testBit (N + i) <;> simp
    simp at hw
    rcases hw with rfl | hw
    · refine ⟨a, by simp, ?_⟩
      revert weak; simp [sepb, pos', m1, m2]
    · exact ⟨w, by simp [hw], by simpa [pos'] using weak⟩
  | @bi k t d a b U _ _ _ ih =>
    obtain ⟨w, hw, hs⟩ := ih
    simp at hw
    rcases hw with rfl | hw
    · by_cases ha : sepb N (pos' t) a i = true
      · exact ⟨a, by simp, ha⟩
      · refine ⟨b, by simp, ?_⟩
        revert hs ha
        unfold sepb; simp only [op_bit]
        cases pos' t <;> cases d <;> cases a.testBit i <;> cases a.testBit (N + i) <;> cases b.testBit i <;>
          cases b.testBit (N + i) <;> simp
    · exact ⟨w, by simp [hw], hs⟩
end cov

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
section circuit
variable (m : ℕ)
def gv (w : List ℕ) (g : Gate) : ℕ := match g.op, g.inputs with
  | .and, [] => m
  | .and, [i] => w.getD i 0
  | .and, i :: j :: _ => w.getD i 0 &&& w.getD j 0
  | .or, [] => 0
  | .or, [i] => w.getD i 0
  | .or, i :: j :: _ => w.getD i 0 ||| w.getD j 0
  | .not, [] => m
  | .not, i :: _ => w.getD i 0 ^^^ m
  | _, _ => 0
def ex (gs : List Gate) (w : List ℕ) : List ℕ := gs.foldl (fun w g => w ++ [gv m w g]) w
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma getD_mem {S : Set ℕ} {w : List ℕ} (hw : ∀ x ∈ w, x ∈ S) (h0 : 0 ∈ S) (i : ℕ) : w.getD i 0 ∈ S := by
  rw [List.getD_eq_getElem?_getD]
  by_cases h : i < w.length
  · rw [List.getElem?_eq_getElem h]; exact hw _ (List.getElem_mem h)
  · rw [List.getElem?_eq_none (by omega)]; exact h0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ex_sol {T : ℕ} (gs : List Gate) : ∀ (w : List ℕ) (S : Set ℕ), (∀ x ∈ w, x ∈ S) → 0 ∈ S → m ∈ S →
    (∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) →
    (∃ i, (ex m gs w).getD i 0 = T) → Sol Z0 m T gs.length S := by
  induction gs with
  | nil =>
    rintro w S hw h0 _ _ ⟨i, rfl⟩
    exact .done (getD_mem hw h0 i)
  | cons g gs ih =>
    intro w S hw h0 hm hg hT
    have hgs := fun x hx => hg x (List.mem_cons_of_mem _ hx)
    have rd := fun i => getD_mem hw h0 i
    have stay : gv m w g ∈ S → Sol Z0 m T (g :: gs).length S := fun h =>
      (ih (w ++ [gv m w g]) S (fun x hx => by
        simp only [List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | rfl
        · exact hw x hx
        · exact h) h0 hm hgs hT).mono (by simp) subset_rfl
    have go : Sol Z0 m T gs.length (insert (gv m w g) S) := ih (w ++ [gv m w g]) _ (fun x hx => by
        simp only [List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | rfl
        · exact Or.inr (hw x hx)
        · exact Or.inl rfl) (Or.inr h0) (Or.inr hm) hgs hT
    obtain ⟨hop, hlen⟩ := hg g List.mem_cons_self
    obtain ⟨o, l⟩ := g
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
    rcases hop with rfl | rfl | rfl
    · match l with
      | [] => exact stay hm
      | [i] => exact stay (rd i)
      | i :: j :: _ => exact .bi (d := false) (rd i) (rd j) (al0 _ _ _) go
    · match l with
      | [] => exact stay h0
      | [i] => exact stay (rd i)
      | i :: j :: _ => exact .bi (d := true) (rd i) (rd j) (al0 _ _ _) go
    · match l with
      | [] => exact stay hm
      | i :: _ => exact .un (rd i) go
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gv_sub {w : List ℕ} (hw : ∀ x ∈ w, x &&& m = x) (g : Gate) : gv m w g &&& m = gv m w g := by
  have rd : ∀ i, w.getD i 0 &&& m = w.getD i 0 := fun i => getD_mem (S := {x | x &&& m = x}) hw (by simp) i
  unfold gv
  split
  · simp
  · exact rd _
  · rw [Nat.and_assoc, rd]
  · simp
  · exact rd _
  · rw [Nat.and_or_distrib_right, rd, rd]
  · simp
  · rw [and_neg (Nat.and_self m), rd]
  · simp
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ex_sub {gs : List Gate} : ∀ {w : List ℕ}, (∀ x ∈ w, x &&& m = x) → ∀ x ∈ ex m gs w, x &&& m = x := by
  induction gs with
  | nil => intro w hw; exact hw
  | cons g gs ih =>
    intro w hw
    refine ih (w := w ++ [gv m w g]) fun x hx => ?_
    simp only [List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · exact hw x hx
    · exact gv_sub m hw g
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma getD_map (w : List ℕ) (b i : ℕ) : (w.map (fun x => x.testBit b)).getD i false = (w.getD i 0).testBit b := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases w[i]? <;> simp
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gv_bit {b : ℕ} (hb : m.testBit b = true) (w : List ℕ) (g : Gate)
    (hg : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) :
    (gv m w g).testBit b = g.op.eval (g.inputs.map fun i => (w.map (fun x => x.testBit b)).getD i false) := by
  have e1 : ∀ l, GateOp.and.eval l = l.all id := fun _ => rfl
  have e2 : ∀ l, GateOp.or.eval l = l.any id := fun _ => rfl
  have e3 : ∀ l, GateOp.not.eval l = !(l.headD false) := fun _ => rfl
  obtain ⟨o, l⟩ := g
  obtain ⟨hop, hlen⟩ := hg
  simp only [getD_map]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  simp only at hlen
  rcases hop with rfl | rfl | rfl
  · match l, hlen with
    | [], _ => simp [gv, e1, hb]
    | [i], _ => simp [gv, e1]
    | [i, j], _ => simp [gv, e1]
  · match l, hlen with
    | [], _ => simp [gv, e2]
    | [i], _ => simp [gv, e2]
    | [i, j], _ => simp [gv, e2]
  · match l, hlen with
    | [], _ => simp [gv, e3, hb]
    | [i], _ => simp [gv, e3, hb]
    | [i, j], _ => simp [gv, e3, hb]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ex_bit {b : ℕ} (hb : m.testBit b = true) (gs : List Gate) : ∀ (w : List ℕ),
    (∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) →
    (ex m gs w).map (fun x => x.testBit b) =
      gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) (w.map (fun x => x.testBit b)) := by
  induction gs with
  | nil => intro w _; rfl
  | cons g gs ih =>
    intro w hg
    rw [List.foldl_cons, ← gv_bit m hb w g (hg g List.mem_cons_self)]
    have := ih (w ++ [gv m w g]) (fun x hx => hg x (List.mem_cons_of_mem _ hx))
    rw [List.map_append] at this
    exact this
end circuit

end Projection124797

namespace Projection124797
open Table124797
abbrev Available (A : Finset Nat) (x : Nat) := x = 0 ∨ x = M2 ∨ x ∈ A

def StepFrom (A : Finset Nat) (z : Nat) : Prop :=
  Available A z ∨ (∃ a ∈ A, ∃ b ∈ A, a ≠ b ∧ z ∈ bopP a b) ∨ ∃ a ∈ A, z ∈ uopP a

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma stepNot {A : Finset Nat} {a : Nat} (ha : Available A a) : StepFrom A (a ^^^ M2) := by
  by_cases c : Available A (a ^^^ M2)
  · exact Or.inl c
  right; right
  rcases ha with rfl | rfl | ha
  · exact False.elim (c (Or.inr (Or.inl (by simp))))
  · exact False.elim (c (Or.inl (by simp)))
  refine ⟨a, ha, ?_⟩
  have h0 : a ^^^ M2 ≠ 0 := fun h => c (Or.inl h)
  have h1 : a ^^^ M2 ≠ M2 := fun h => c (Or.inr (Or.inl h))
  simp only [uopP, NT, ite_true, Finset.mem_filter, Finset.mem_singleton]
  exact ⟨Nat.xor_comm _ _,h0,h1⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma stepBinary {A : Finset Nat} {a b : Nat} (d : Bool)
    (ha : Available A a) (hb : Available A b)
    (ca : a &&& M2 = a) (cb : b &&& M2 = b) : StepFrom A (op d a b) := by
  by_cases c : Available A (op d a b)
  · exact Or.inl c
  have fa : a ||| M2 = M2 := by
    apply Nat.eq_of_testBit_eq; intro i
    have h := congrArg (fun x : Nat => x.testBit i) ca
    simp only [Nat.testBit_and, Nat.testBit_or] at h ⊢
    cases v : a.testBit i <;> cases u : M2.testBit i <;> simp_all
  have fb : b ||| M2 = M2 := by
    apply Nat.eq_of_testBit_eq; intro i
    have h := congrArg (fun x : Nat => x.testBit i) cb
    simp only [Nat.testBit_and, Nat.testBit_or] at h ⊢
    cases v : b.testBit i <;> cases u : M2.testBit i <;> simp_all
  have pair : a ∈ A ∧ b ∈ A := by
    constructor
    · rcases ha with rfl | rfl | h
      · cases d <;> simp [op,Available] at c <;> tauto
      · rw [Nat.and_comm] at cb; rw [Nat.or_comm] at fb
        cases d <;> simp [op,Available,cb,fb] at c <;> tauto
      · exact h
    · rcases hb with rfl | rfl | h
      · cases d <;> simp [op,Available] at c <;> tauto
      · cases d <;> simp [op,Available,ca,fa] at c <;> tauto
      · exact h
  have ne : a ≠ b := by rintro rfl; rw [op_self] at c; exact c ha
  have z0 : op d a b ≠ 0 := fun h => c (Or.inl h)
  have z1 : op d a b ≠ M2 := fun h => c (Or.inr (Or.inl h))
  refine Or.inr (Or.inl ⟨a,pair.1,b,pair.2,ne,?_⟩)
  cases d <;> simp [op,bopP] at z0 z1 ⊢ <;> tauto

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma packBuild {f : Nat → Nat} {m T : Nat} (goal : f T = M60)
    (neg : ∀ a, f (a ^^^ m) = (f a ^^^ M2))
    (bin : ∀ d a b, f (op d a b) = op d (f a) (f b))
    (bound : ∀ a, f a &&& M2 = f a)
    {q : Nat} {S : Set Nat} (hs : Sol Z0 m T q S) :
    ∀ A : Finset Nat, (∀ a ∈ S, Available A (f a)) → build bopP uopP M60 q A := by
  induction hs with
  | done h => intro A ha; have hh := ha _ h; rw [goal] at hh
              rcases hh with h | h | h
              · exact False.elim (hM60_proper.1 h)
              · exact False.elim (hM60_proper.2 h)
              · exact build_mono (k := 0) h (Nat.zero_le _)
  | @un q S a ha tail ih =>
    intro A hav
    have st := stepNot (hav a ha)
    rw [← neg] at st
    rcases st with base | ⟨x,hx,y,hy,ne,h⟩ | ⟨x,hx,h⟩
    · exact Or.inl (ih A (fun w hw => hw.elim (fun e => e ▸ base) (hav w)))
    · refine Or.inr (Or.inl ⟨x,hx,y,hy,ne,_,h,ih _ ?_⟩)
      intro w hw; rcases hw with rfl | hw
      · exact Or.inr (Or.inr (by simp))
      · rcases hav w hw with h | h | h <;> simp [Available, *]
    · refine Or.inr (Or.inr ⟨x,hx,_,h,ih _ ?_⟩)
      intro w hw; rcases hw with rfl | hw
      · exact Or.inr (Or.inr (by simp))
      · rcases hav w hw with h | h | h <;> simp [Available, *]
  | @bi q S d a b ha hb _ tail ih =>
    intro A hav
    have st := stepBinary d (hav a ha) (hav b hb) (bound a) (bound b)
    rw [← bin] at st
    rcases st with base | ⟨x,hx,y,hy,ne,h⟩ | ⟨x,hx,h⟩
    · exact Or.inl (ih A (fun w hw => hw.elim (fun e => e ▸ base) (hav w)))
    · refine Or.inr (Or.inl ⟨x,hx,y,hy,ne,_,h,ih _ ?_⟩)
      intro w hw; rcases hw with rfl | hw
      · exact Or.inr (Or.inr (by simp))
      · rcases hav w hw with h | h | h <;> simp [Available, *]
    · refine Or.inr (Or.inr ⟨x,hx,_,h,ih _ ?_⟩)
      intro w hw; rcases hw with rfl | hw
      · exact Or.inr (Or.inr (by simp))
      · rcases hav w hw with h | h | h <;> simp [Available, *]

def pack (rows : List Nat) (x : Nat) : Nat := enc (rows.map (fun k => x.testBit k))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pack_bit (rows : List Nat) (x i : Nat) : (pack rows x).testBit i =
    ((rows[i]?).map (fun k => x.testBit k)).getD false := by
  simp [pack, testBit_enc, List.getD_eq_getElem?_getD, List.getElem?_map]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pack_zero (rows : List Nat) : pack rows 0 = 0 := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [pack_bit]; cases rows[i]? <;> simp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pack_xor (rows : List Nat) (a b : Nat) : pack rows (a ^^^ b) = pack rows a ^^^ pack rows b := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_xor, pack_bit, pack_bit, pack_bit]
  cases rows[i]? <;> simp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pack_op (rows : List Nat) (d : Bool) (a b : Nat) : pack rows (op d a b) = op d (pack rows a) (pack rows b) := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [op_bit, pack_bit, pack_bit, pack_bit]
  cases d <;> cases rows[i]? <;> simp [op]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pack_bound (rows : List Nat) (len : rows.length = 128) (x : Nat) :
    pack rows x &&& M2 = pack rows x := by
  apply Nat.eq_of_testBit_eq; intro i
  have mask : M2 = 2^128-1 := by decide +kernel
  rw [Nat.testBit_and, mask, Nat.testBit_two_pow_sub_one, pack_bit]
  by_cases h : i < 128
  · simp [h]
  · rw [List.getElem?_eq_none (by omega)]; simp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma projectedBuild {rows : List Nat} (hlen : rows.length = 128)
    {m T : Nat} (hm : pack rows m = M2) (ht : pack rows T = M60)
    {S : Set Nat} {q : Nat} (hs : Sol Z0 m T q S)
    (A : Finset Nat) (hav : ∀ a ∈ S, Available A (pack rows a)) : build bopP uopP M60 q A :=
  packBuild ht (fun a => by rw [pack_xor, hm]) (pack_op rows) (pack_bound rows hlen) hs A hav
def rootAt (fuel : Nat) (l : List ℕ) : Bool :=
  !l.isEmpty && Nat.ble l.length (fuel + 1) &&
    Nat.beq (ncuts (NT && !Nat.beq l.length (fuel + 1)) l) M60 &&
    (if NT && Nat.beq l.length fuel then disjPair l else true)
def checkedBank (fuel : Nat) (xs : List Nat) := (xs.sublists.filter (rootAt fuel)).all (fun l => !nopt fuel l)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma noBuild {k : Nat} {xs : List Nat} (hnd : xs.Nodup) (hc : checkedBank k xs = true)
    (hb : build bopP uopP M60 k xs.toFinset) : False := by
  obtain ⟨S, hS, hlive⟩ := compress hb
  let l := xs.filter (fun x => decide (x ∈ S))
  have hl_sub : l ∈ xs.sublists := List.mem_sublists.mpr List.filter_sublist
  have hl_nd : l.Nodup := hnd.filter _
  have hl_fs : l.toFinset = S := by
    ext x; simp only [l, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    exact ⟨fun h => h.2, fun h => ⟨List.mem_toFinset.mp (hS h), h⟩⟩
  have hlive' : live bopP uopP M60 k l.toFinset := hl_fs ▸ hlive
  have hcard : l.length ≤ k + 1 := by rw [← List.toFinset_card_of_nodup hl_nd]; exact live_card hlive'
  have hne : l.isEmpty = false := by
    cases hl : l
    · exfalso
      have h1 := ncuts1_of_live hlive'
      rw [hl, ncuts_nil] at h1; exact hM60_proper.1 h1.symm
    · rfl
  have hok : rootAt k l = true := by
    unfold rootAt
    simp only [hne, Bool.not_false, Bool.true_and, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq]
    refine ⟨⟨hcard, ?_⟩, ?_⟩
    · cases hnt : NT
      · simp only [Bool.false_and]; exact ncuts0_of_live hl_nd hlive' (Or.inl hnt)
      · cases hlen : Nat.beq l.length (k + 1)
        · simp only [Bool.not_false, Bool.and_self]; exact ncuts1_of_live hlive'
        · simp only [Bool.not_true, Bool.and_false]; exact ncuts0_of_live hl_nd hlive' (Or.inr (Nat.beq_eq.mp hlen))
    · split_ifs with h
      · exact disjPair_of_live hl_nd hlive' h.2
      · rfl
  have hl_root : l ∈ xs.sublists.filter (rootAt k) := List.mem_filter.mpr ⟨hl_sub, hok⟩
  have no := List.all_eq_true.mp hc l hl_root
  rw [nopt_complete k l hl_nd hlive'] at no
  contradiction
end Projection124797

namespace Projection124797
open Table124797
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma localExcludes {k t m T n cap budget : Nat} {S : Finset Nat} {rows xs : List Nat}
    (hk : k ≤ budget) (hn : n &&& m = n) (h0 : T &&& n ≠ 0) (h1 : T &&& n ≠ n)
    (save : budget ≤ cap + (S.filter (Cst n)).card) (length : rows.length = 128)
    (hm : pack rows n = M2) (ht : pack rows (T &&& n) = M60) (nd : xs.Nodup)
    (inputs : ∀ a ∈ S, Available xs.toFinset (pack rows (a &&& n)))
    (checked : checkedBank cap xs = true) (h : Min Z0 m T k t S) : False := by
  obtain ⟨q,hq,hs⟩ := h.const hn h0 h1
  apply noBuild nd checked
  apply build_mono (k := q) _ (by omega)
  apply projectedBuild length hm ht hs xs.toFinset
  rintro x (⟨a,ha,rfl⟩ | hx)
  · exact inputs a ha
  · rcases hx with rfl | hx
    · exact Or.inl (pack_zero rows)
    · have eq : x = n := hx
      exact Or.inr (Or.inl (eq ▸ hm))

def full36 : Nat := 68719476735
def target36 : Nat := 6169492835
def roots36 : List Nat := [63, 4032, 258048, 16515072, 1056964608, 67645734912, 1090785345, 2181570690, 4363141380, 8726282760, 17452565520, 34905131040]
def validPairs : List (Nat × Nat) := [(1,7), (6,7), (2,14), (0,2), (0,18), (0,3), (2,26), (0,4), (1,31), (18,23), (7,13), (1,2), (6,18), (1,3), (7,25), (1,4), (10,34), (7,11), (12,18), (8,9), (14,16), (13,31), (2,5), (18,24), (9,10), (18,30), (3,5), (25,31), (4,5)]
def rootsOK (l : List Nat) : Bool := validPairs.all (fun p =>
  l.any (fun w => w.testBit p.1 != w.testBit p.2))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Sol.agrees {q m T : Nat} {S : Set Nat} (h : Sol Z0 m T q S)
    (i j : Nat) (hm : m.testBit i = m.testBit j) :
    (∀ a ∈ S, a.testBit i = a.testBit j) → T.testBit i = T.testBit j := by
  induction h with
  | done h => exact fun hs => hs _ h
  | un ha _ ih =>
    intro hs; apply ih
    rintro a (rfl | h)
    · simp [Nat.testBit_xor, hs _ ha, hm]
    · exact hs a h
  | bi ha hb _ _ ih =>
    intro hs; apply ih
    rintro a (rfl | h)
    · simp [op_bit, hs _ ha, hs _ hb]
    · exact hs a h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootCases {cap q : Nat} (hq : q ≤ cap)
    (h : Sol Z0 full36 target36 q (C full36 (roots36.toFinset : Set Nat)))
    (close : ∀ l ∈ roots36.sublists.filter rootsOK, ∀ k ≤ cap, ∀ t,
      ¬ Min Z0 full36 target36 k t l.toFinset) : False := by
  classical
  let W : Set Nat := roots36.toFinset
  have hex : ∃ q, Sol Z0 full36 target36 q (C full36 W) := ⟨q,h⟩
  obtain ⟨k,hk,t,S,hS,live⟩ := (Nat.find_spec hex).live
  have le : k ≤ cap := le_trans hk ((Nat.find_min' hex h).trans hq)
  have hc : C full36 (S : Set Nat) ⊆ C full36 W := by
    rintro x (hx | hx)
    · exact hS hx
    · exact Or.inr hx
  have hm : Min Z0 full36 target36 k t S :=
    ⟨live,fun q' hq' hs => Nat.find_min hex (lt_of_lt_of_le hq' hk) (hs.mono le_rfl hc)⟩
  have stock : ∀ x ∈ roots36, x &&& full36 = x := by decide +kernel
  have bounded : ∀ x ∈ S, x &&& full36 = x := by
    intro x hx
    rcases hS hx with a | b
    · exact stock x (List.mem_toFinset.mp a)
    · rcases b with rfl | b
      · simp
      · have eq : x = full36 := b
        simp [eq]
  obtain ⟨no0,no1⟩ := hm.proper (by decide +kernel) (by decide +kernel) (by decide +kernel) bounded
  let l := roots36.filter (fun x => decide (x ∈ S))
  have eq : l.toFinset = S := by
    ext x; change x ∈ (roots36.filter _).toFinset ↔ _
    simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    refine ⟨And.right,fun hx => ⟨?_,hx⟩⟩
    rcases hS hx with a | b
    · exact List.mem_toFinset.mp a
    · rcases b with rfl | b
      · exact False.elim (no0 hx)
      · have eq : x = full36 := b
        exact False.elim (no1 (eq ▸ hx))
  have vp : ∀ p ∈ validPairs, full36.testBit p.1 = full36.testBit p.2 ∧
      target36.testBit p.1 ≠ target36.testBit p.2 := by decide +kernel
  have ok : rootsOK l = true := by
    apply List.all_eq_true.mpr
    intro p hp
    by_contra! hbad
    have same : ∀ w ∈ l, w.testBit p.1 = w.testBit p.2 := by
      simpa using hbad
    apply (vp p hp).2
    exact live.sol.agrees _ _ (vp p hp).1 (fun a ha => same a (List.mem_toFinset.mp (eq ▸ ha)))
  exact close l (List.mem_filter.mpr ⟨List.mem_sublists.mpr List.filter_sublist,ok⟩) k le t (eq ▸ hm)
end Projection124797

namespace Projection124797
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents
def row36 (i : Fin 36) : Fin 6 := ⟨i.val / 6, by omega⟩
def col36 (i : Fin 36) : Fin 6 := ⟨i.val % 6, by omega⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma circuitSol (D : Circuit) (fan : FanInTwo D)
    (rep : Represents (fun i j : Fin 6 => target36.testBit (6*i.val+j.val)) D) :
    Sol Z0 full36 target36 D.size (C full36 (roots36.toFinset : Set Nat)) := by
  obtain ⟨gs,o⟩ := D
  have bounded : ∀ x ∈ roots36, x &&& full36 = x := by decide +kernel
  have init : ∀ i : Fin 36, roots36.map (fun x => x.testBit i.val) = oneEach (row36 i) (col36 i) := by decide +kernel
  have idx : ∀ i : Fin 36, 6*(row36 i).val+(col36 i).val = i.val := by decide +kernel
  have hsub := getD_mem (S := {x | x &&& full36 = x}) (ex_sub full36 (gs := gs) bounded) (by simp) o
  have hout : (ex full36 gs roots36).getD o 0 = target36 := by
    apply Nat.eq_of_testBit_eq; intro k
    by_cases h : k < 36
    · have mask : full36.testBit k = true := by
        have eq : full36 = 2^36-1 := by decide
        rw [eq, Nat.testBit_two_pow_sub_one]; exact decide_eq_true h
      rw [← getD_map, ex_bit full36 mask gs roots36 fan, init ⟨k,h⟩]
      have he := rep (row36 ⟨k,h⟩) (col36 ⟨k,h⟩)
      dsimp only at he
      rw [idx ⟨k,h⟩] at he
      exact he
    · have m : full36.testBit k = false := by
        have eq : full36 = 2^36-1 := by decide
        rw [eq, Nat.testBit_two_pow_sub_one]; simp [h]
      have ht : target36 &&& full36 = target36 := by decide
      have hb := congrArg (fun x : Nat => x.testBit k) hsub
      have hbt := congrArg (fun x : Nat => x.testBit k) ht
      simp only [Nat.testBit_and,m,Bool.and_false] at hb hbt
      exact hb.symm.trans hbt
  exact ex_sol full36 gs roots36 _ (fun x hx => Or.inl (List.mem_toFinset.mpr hx))
    (Or.inr (Set.mem_insert _ _)) (Or.inr (Set.mem_insert_of_mem _ rfl)) fan ⟨o,hout⟩
end Projection124797


namespace Projection124797
open Table124797
def xs0 : List Nat := [(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xffffffff 48) 0xfff18c63ffff) 48) 0xfffffff0001f),(Nat.lor (Nat.shiftLeft 0x210840000 48) 0x7fe0),(Nat.lor (Nat.shiftLeft 0xc63180000 48) 0xf8000),(Nat.lor (Nat.shiftLeft 0x42108ffff 48) 0xfffffff003ff),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xffffffff 48) 0xfff8c6310000) 48) 0x7c00)]
def root0_27 : List Nat := [(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xffffffff 48) 0xfff18c63ffff) 48) 0xfffffff0001f),(Nat.lor (Nat.shiftLeft 0x210840000 48) 0x7fe0),(Nat.lor (Nat.shiftLeft 0x42108ffff 48) 0xfffffff003ff),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xffffffff 48) 0xfff8c6310000) 48) 0x7c00)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma no_root0_27 : nopt 6 root0_27 = false := by decide +kernel
def root0_29 : List Nat := [(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xffffffff 48) 0xfff18c63ffff) 48) 0xfffffff0001f),(Nat.lor (Nat.shiftLeft 0xc63180000 48) 0xf8000),(Nat.lor (Nat.shiftLeft 0x42108ffff 48) 0xfffffff003ff),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xffffffff 48) 0xfff8c6310000) 48) 0x7c00)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma no_root0_29 : nopt 6 root0_29 = false := by decide +kernel
def root0_30 : List Nat := [(Nat.lor (Nat.shiftLeft 0x210840000 48) 0x7fe0),(Nat.lor (Nat.shiftLeft 0xc63180000 48) 0xf8000),(Nat.lor (Nat.shiftLeft 0x42108ffff 48) 0xfffffff003ff),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xffffffff 48) 0xfff8c6310000) 48) 0x7c00)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma no_root0_30 : nopt 6 root0_30 = false := by decide +kernel
def root0_31 : List Nat := [(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xffffffff 48) 0xfff18c63ffff) 48) 0xfffffff0001f),(Nat.lor (Nat.shiftLeft 0x210840000 48) 0x7fe0),(Nat.lor (Nat.shiftLeft 0xc63180000 48) 0xf8000),(Nat.lor (Nat.shiftLeft 0x42108ffff 48) 0xfffffff003ff),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xffffffff 48) 0xfff8c6310000) 48) 0x7c00)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma no_root0_31 : nopt 6 root0_31 = false := by decide +kernel
def viable0 : List (List Nat) := [root0_27,root0_29,root0_30,root0_31]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check0 : checkedBank 6 xs0 = true := by
  have hc : ((xs0.sublists.filter (rootAt 6)).all (fun l => viable0.contains l)) = true := by decide +kernel
  apply List.all_eq_true.mpr
  intro l hl
  have hm := List.contains_iff_mem.mp (List.all_eq_true.mp hc l hl)
  have no : viable0.all (fun l => !nopt 6 l) = true := by
    simp only [viable0,List.all_cons,List.all_nil, no_root0_27, no_root0_29, no_root0_30, no_root0_31]
    rfl
  exact List.all_eq_true.mp no l hm
def support3071 : List Nat := [63,4032,258048,16515072,1056964608,67645734912,1090785345,2181570690,4363141380,8726282760,34905131040]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma close3071 (k : Nat) (hk : k ≤ 12) (t : Nat)
    (h : Min Z0 full36 target36 k t support3071.toFinset) : False := by
  let rows : List Nat := [1,1,1,1,1,25,25,25,25,25,27,27,27,27,27,10,10,10,10,10,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,3,4,28,7,9,3,4,28,7,9,3,4,28,7,9,3,4,28,7,9,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]
  apply localExcludes (n := 436209306) (cap := 6) (rows := rows) (xs := xs0) hk
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) check0 h
def xs1 : List Nat := [(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xffffffff 48) 0xfff33333ffff) 48) 0xfffffff0000f),(Nat.lor (Nat.shiftLeft 0x444440000 48) 0xff0),(Nat.lor (Nat.shiftLeft 0x888880000 48) 0xff000),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xffffffff 48) 0xfff111110000) 48) 0xf0f0),(Nat.lor (Nat.shiftLeft 0x666660000 48) 0xf0000)]
def root1_27 : List Nat := [(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xffffffff 48) 0xfff33333ffff) 48) 0xfffffff0000f),(Nat.lor (Nat.shiftLeft 0x444440000 48) 0xff0),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xffffffff 48) 0xfff111110000) 48) 0xf0f0),(Nat.lor (Nat.shiftLeft 0x666660000 48) 0xf0000)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma no_root1_27 : nopt 6 root1_27 = false := by decide +kernel
def root1_29 : List Nat := [(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xffffffff 48) 0xfff33333ffff) 48) 0xfffffff0000f),(Nat.lor (Nat.shiftLeft 0x888880000 48) 0xff000),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xffffffff 48) 0xfff111110000) 48) 0xf0f0),(Nat.lor (Nat.shiftLeft 0x666660000 48) 0xf0000)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma no_root1_29 : nopt 6 root1_29 = false := by decide +kernel
def root1_30 : List Nat := [(Nat.lor (Nat.shiftLeft 0x444440000 48) 0xff0),(Nat.lor (Nat.shiftLeft 0x888880000 48) 0xff000),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xffffffff 48) 0xfff111110000) 48) 0xf0f0),(Nat.lor (Nat.shiftLeft 0x666660000 48) 0xf0000)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma no_root1_30 : nopt 6 root1_30 = false := by decide +kernel
def root1_31 : List Nat := [(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xffffffff 48) 0xfff33333ffff) 48) 0xfffffff0000f),(Nat.lor (Nat.shiftLeft 0x444440000 48) 0xff0),(Nat.lor (Nat.shiftLeft 0x888880000 48) 0xff000),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xffffffff 48) 0xfff111110000) 48) 0xf0f0),(Nat.lor (Nat.shiftLeft 0x666660000 48) 0xf0000)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma no_root1_31 : nopt 6 root1_31 = false := by decide +kernel
def viable1 : List (List Nat) := [root1_27,root1_29,root1_30,root1_31]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check1 : checkedBank 6 xs1 = true := by
  have hc : ((xs1.sublists.filter (rootAt 6)).all (fun l => viable1.contains l)) = true := by decide +kernel
  apply List.all_eq_true.mpr
  intro l hl
  have hm := List.contains_iff_mem.mp (List.all_eq_true.mp hc l hl)
  have no : viable1.all (fun l => !nopt 6 l) = true := by
    simp only [viable1,List.all_cons,List.all_nil, no_root1_27, no_root1_29, no_root1_30, no_root1_31]
    rfl
  exact List.all_eq_true.mp no l hm
def support3583 : List Nat := [63,4032,258048,16515072,1056964608,67645734912,1090785345,2181570690,4363141380,17452565520,34905131040]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma close3583 (k : Nat) (hk : k ≤ 12) (t : Nat)
    (h : Min Z0 full36 target36 k t support3583.toFinset) : False := by
  let rows : List Nat := [21,21,21,21,24,24,24,24,27,27,27,27,6,6,6,6,10,10,10,10,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,18,22,28,9,18,22,28,9,18,22,28,9,18,22,28,9,18,22,28,9,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18]
  apply localExcludes (n := 425985600) (cap := 6) (rows := rows) (xs := xs1) hk
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) check1 h
def support3839 : List Nat := [63,4032,258048,16515072,1056964608,67645734912,1090785345,2181570690,8726282760,17452565520,34905131040]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma close3839 (k : Nat) (hk : k ≤ 12) (t : Nat)
    (h : Min Z0 full36 target36 k t support3839.toFinset) : False := by
  let rows : List Nat := [32,32,32,32,11,11,11,11,8,8,8,8,5,5,5,5,1,1,1,1,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,35,31,7,2,35,31,7,2,35,31,7,2,35,31,7,2,35,31,7,2,35,35,35,35,35,35,35,35,35,35,35,35,35,35,35,35,35,35,35,35,35,35,35,35,35,35,35,35,35,35,35,35,35,35,35,35,35,35,35,35,35,35,35,35]
  apply localExcludes (n := 40802191782) (cap := 6) (rows := rows) (xs := xs1) hk
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) check1 h
def support3967 : List Nat := [63,4032,258048,16515072,1056964608,67645734912,1090785345,4363141380,8726282760,17452565520,34905131040]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma close3967 (k : Nat) (hk : k ≤ 12) (t : Nat)
    (h : Min Z0 full36 target36 k t support3967.toFinset) : False := by
  let rows : List Nat := [19,19,19,19,24,24,24,24,25,25,25,25,6,6,6,6,10,10,10,10,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,18,22,28,7,18,22,28,7,18,22,28,7,18,22,28,7,18,22,28,7,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18]
  apply localExcludes (n := 323749056) (cap := 6) (rows := rows) (xs := xs1) hk
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) check1 h
def support4031 : List Nat := [63,4032,258048,16515072,1056964608,67645734912,2181570690,4363141380,8726282760,17452565520,34905131040]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma close4031 (k : Nat) (hk : k ≤ 12) (t : Nat)
    (h : Min Z0 full36 target36 k t support4031.toFinset) : False := by
  let rows : List Nat := [30,30,30,30,11,11,11,11,6,6,6,6,23,23,23,23,21,21,21,21,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,35,33,9,18,35,33,9,18,35,33,9,18,35,33,9,18,35,33,9,18,35,35,35,35,35,35,35,35,35,35,35,35,35,35,35,35,35,35,35,35,35,35,35,35,35,35,35,35,35,35,35,35,35,35,35,35,35,35,35,35,35,35,35,35]
  apply localExcludes (n := 44034165312) (cap := 6) (rows := rows) (xs := xs1) hk
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) check1 h
def xs2 : List Nat := [(Nat.lor (Nat.shiftLeft 0x666660000 48) 0xf00),(Nat.lor (Nat.shiftLeft 0x888880000 48) 0xff000),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xffffffff 48) 0xfff111110000) 48) 0xff00),(Nat.lor (Nat.shiftLeft 0x22222ffff 48) 0xffffffff000f),(Nat.lor (Nat.shiftLeft 0xccccc0000 48) 0xf0)]
def root2_15 : List Nat := [(Nat.lor (Nat.shiftLeft 0x666660000 48) 0xf00),(Nat.lor (Nat.shiftLeft 0x888880000 48) 0xff000),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xffffffff 48) 0xfff111110000) 48) 0xff00),(Nat.lor (Nat.shiftLeft 0x22222ffff 48) 0xffffffff000f)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma no_root2_15 : nopt 6 root2_15 = false := by decide +kernel
def root2_23 : List Nat := [(Nat.lor (Nat.shiftLeft 0x666660000 48) 0xf00),(Nat.lor (Nat.shiftLeft 0x888880000 48) 0xff000),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xffffffff 48) 0xfff111110000) 48) 0xff00),(Nat.lor (Nat.shiftLeft 0xccccc0000 48) 0xf0)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma no_root2_23 : nopt 6 root2_23 = false := by decide +kernel
def root2_27 : List Nat := [(Nat.lor (Nat.shiftLeft 0x666660000 48) 0xf00),(Nat.lor (Nat.shiftLeft 0x888880000 48) 0xff000),(Nat.lor (Nat.shiftLeft 0x22222ffff 48) 0xffffffff000f),(Nat.lor (Nat.shiftLeft 0xccccc0000 48) 0xf0)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma no_root2_27 : nopt 6 root2_27 = false := by decide +kernel
def root2_31 : List Nat := [(Nat.lor (Nat.shiftLeft 0x666660000 48) 0xf00),(Nat.lor (Nat.shiftLeft 0x888880000 48) 0xff000),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xffffffff 48) 0xfff111110000) 48) 0xff00),(Nat.lor (Nat.shiftLeft 0x22222ffff 48) 0xffffffff000f),(Nat.lor (Nat.shiftLeft 0xccccc0000 48) 0xf0)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma no_root2_31 : nopt 6 root2_31 = false := by decide +kernel
def viable2 : List (List Nat) := [root2_15,root2_23,root2_27,root2_31]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check2 : checkedBank 6 xs2 = true := by
  have hc : ((xs2.sublists.filter (rootAt 6)).all (fun l => viable2.contains l)) = true := by decide +kernel
  apply List.all_eq_true.mpr
  intro l hl
  have hm := List.contains_iff_mem.mp (List.all_eq_true.mp hc l hl)
  have no : viable2.all (fun l => !nopt 6 l) = true := by
    simp only [viable2,List.all_cons,List.all_nil, no_root2_15, no_root2_23, no_root2_27, no_root2_31]
    rfl
  exact List.all_eq_true.mp no l hm
def support4087 : List Nat := [63,4032,258048,1056964608,67645734912,1090785345,2181570690,4363141380,8726282760,17452565520,34905131040]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma close4087 (k : Nat) (hk : k ≤ 12) (t : Nat)
    (h : Min Z0 full36 target36 k t support4087.toFinset) : False := by
  let rows : List Nat := [23,23,23,23,21,21,21,21,30,30,30,30,6,6,6,6,11,11,11,11,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,18,35,33,9,18,35,33,9,18,35,33,9,18,35,33,9,18,35,33,9,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18]
  apply localExcludes (n := 44034165312) (cap := 6) (rows := rows) (xs := xs2) hk
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) check2 h
def support4093 : List Nat := [63,258048,16515072,1056964608,67645734912,1090785345,2181570690,4363141380,8726282760,17452565520,34905131040]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma close4093 (k : Nat) (hk : k ≤ 12) (t : Nat)
    (h : Min Z0 full36 target36 k t support4093.toFinset) : False := by
  let rows : List Nat := [6,6,6,6,10,10,10,10,21,21,21,21,27,27,27,27,24,24,24,24,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,9,18,22,28,9,18,22,28,9,18,22,28,9,18,22,28,9,18,22,28,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9]
  apply localExcludes (n := 425985600) (cap := 6) (rows := rows) (xs := xs2) hk
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) check2 h
def support4094 : List Nat := [4032,258048,16515072,1056964608,67645734912,1090785345,2181570690,4363141380,8726282760,17452565520,34905131040]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma close4094 (k : Nat) (hk : k ≤ 12) (t : Nat)
    (h : Min Z0 full36 target36 k t support4094.toFinset) : False := by
  let rows : List Nat := [5,5,5,5,1,1,1,1,32,32,32,32,8,8,8,8,11,11,11,11,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,2,35,31,7,2,35,31,7,2,35,31,7,2,35,31,7,2,35,31,7,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2]
  apply localExcludes (n := 40802191782) (cap := 6) (rows := rows) (xs := xs2) hk
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) check2 h
def xs3 : List Nat := [(Nat.lor (Nat.shiftLeft 0x666660000 48) 0xf00),(Nat.lor (Nat.shiftLeft 0x888880000 48) 0xff000),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xffffffff 48) 0xfff111110000) 48) 0xff00),(Nat.lor (Nat.shiftLeft 0xccccc0000 48) 0xf0)]
def root3_15 : List Nat := [(Nat.lor (Nat.shiftLeft 0x666660000 48) 0xf00),(Nat.lor (Nat.shiftLeft 0x888880000 48) 0xff000),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xffffffff 48) 0xfff111110000) 48) 0xff00),(Nat.lor (Nat.shiftLeft 0xccccc0000 48) 0xf0)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma no_root3_15 : nopt 6 root3_15 = false := by decide +kernel
def viable3 : List (List Nat) := [root3_15]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check3 : checkedBank 6 xs3 = true := by
  have hc : ((xs3.sublists.filter (rootAt 6)).all (fun l => viable3.contains l)) = true := by decide +kernel
  apply List.all_eq_true.mpr
  intro l hl
  have hm := List.contains_iff_mem.mp (List.all_eq_true.mp hc l hl)
  have no : viable3.all (fun l => !nopt 6 l) = true := by
    simp only [viable3,List.all_cons,List.all_nil, no_root3_15]
    rfl
  exact List.all_eq_true.mp no l hm
def support2039 : List Nat := [63,4032,258048,1056964608,67645734912,1090785345,2181570690,4363141380,8726282760,17452565520]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma close2039 (k : Nat) (hk : k ≤ 12) (t : Nat)
    (h : Min Z0 full36 target36 k t support2039.toFinset) : False := by
  let rows : List Nat := [23,23,23,23,21,21,21,21,30,30,30,30,6,6,6,6,11,11,11,11,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,18,35,33,9,18,35,33,9,18,35,33,9,18,35,33,9,18,35,33,9,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18]
  apply localExcludes (n := 44034165312) (cap := 6) (rows := rows) (xs := xs3) hk
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) check3 h
def xs4 : List Nat := [(Nat.lor (Nat.shiftLeft 0x222220000 48) 0xff00),(Nat.lor (Nat.shiftLeft 0xccccc0000 48) 0xf0000),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xffffffff 48) 0xfff999990000) 48) 0xf000),(Nat.lor (Nat.shiftLeft 0x222220000 48) 0xf00f0)]
def root4_15 : List Nat := [(Nat.lor (Nat.shiftLeft 0x222220000 48) 0xff00),(Nat.lor (Nat.shiftLeft 0xccccc0000 48) 0xf0000),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xffffffff 48) 0xfff999990000) 48) 0xf000),(Nat.lor (Nat.shiftLeft 0x222220000 48) 0xf00f0)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma no_root4_15 : nopt 6 root4_15 = false := by decide +kernel
def viable4 : List (List Nat) := [root4_15]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check4 : checkedBank 6 xs4 = true := by
  have hc : ((xs4.sublists.filter (rootAt 6)).all (fun l => viable4.contains l)) = true := by decide +kernel
  apply List.all_eq_true.mpr
  intro l hl
  have hm := List.contains_iff_mem.mp (List.all_eq_true.mp hc l hl)
  have no : viable4.all (fun l => !nopt 6 l) = true := by
    simp only [viable4,List.all_cons,List.all_nil, no_root4_15]
    rfl
  exact List.all_eq_true.mp no l hm
def support2045 : List Nat := [63,258048,16515072,1056964608,67645734912,1090785345,2181570690,4363141380,8726282760,17452565520]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma close2045 (k : Nat) (hk : k ≤ 12) (t : Nat)
    (h : Min Z0 full36 target36 k t support2045.toFinset) : False := by
  let rows : List Nat := [11,11,11,11,6,6,6,6,23,23,23,23,21,21,21,21,30,30,30,30,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11,9,18,35,33,9,18,35,33,9,18,35,33,9,18,35,33,9,18,35,33,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9]
  apply localExcludes (n := 44034165312) (cap := 6) (rows := rows) (xs := xs4) hk
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) check4 h
def support2046 : List Nat := [4032,258048,16515072,1056964608,67645734912,1090785345,2181570690,4363141380,8726282760,17452565520]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma close2046 (k : Nat) (hk : k ≤ 12) (t : Nat)
    (h : Min Z0 full36 target36 k t support2046.toFinset) : False := by
  let rows : List Nat := [5,5,5,5,1,1,1,1,32,32,32,32,8,8,8,8,11,11,11,11,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,2,35,31,7,2,35,31,7,2,35,31,7,2,35,31,7,2,35,31,7,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2]
  apply localExcludes (n := 40802191782) (cap := 6) (rows := rows) (xs := xs3) hk
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) check3 h
def xs5 : List Nat := [(Nat.lor (Nat.shiftLeft 0x318c60000 48) 0x7c00),(Nat.lor (Nat.shiftLeft 0xc63180000 48) 0xf8000),(Nat.lor (Nat.shiftLeft 0x42108ffff 48) 0xfffffff07c1f),(Nat.lor (Nat.shiftLeft 0xa52940000 48) 0x3e0)]
def root5_15 : List Nat := [(Nat.lor (Nat.shiftLeft 0x318c60000 48) 0x7c00),(Nat.lor (Nat.shiftLeft 0xc63180000 48) 0xf8000),(Nat.lor (Nat.shiftLeft 0x42108ffff 48) 0xfffffff07c1f),(Nat.lor (Nat.shiftLeft 0xa52940000 48) 0x3e0)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma no_root5_15 : nopt 6 root5_15 = false := by decide +kernel
def viable5 : List (List Nat) := [root5_15]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check5 : checkedBank 6 xs5 = true := by
  have hc : ((xs5.sublists.filter (rootAt 6)).all (fun l => viable5.contains l)) = true := by decide +kernel
  apply List.all_eq_true.mpr
  intro l hl
  have hm := List.contains_iff_mem.mp (List.all_eq_true.mp hc l hl)
  have no : viable5.all (fun l => !nopt 6 l) = true := by
    simp only [viable5,List.all_cons,List.all_nil, no_root5_15]
    rfl
  exact List.all_eq_true.mp no l hm
def support3055 : List Nat := [63,4032,258048,16515072,67645734912,1090785345,2181570690,4363141380,8726282760,34905131040]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma close3055 (k : Nat) (hk : k ≤ 12) (t : Nat)
    (h : Min Z0 full36 target36 k t support3055.toFinset) : False := by
  let rows : List Nat := [25,25,25,25,25,27,27,27,27,27,1,1,1,1,1,10,10,10,10,10,25,25,25,25,25,25,25,25,25,25,25,25,25,25,25,25,25,25,25,25,25,25,25,25,25,25,25,25,25,25,25,25,25,25,25,25,25,25,25,25,25,25,25,25,28,4,3,7,9,28,4,3,7,9,28,4,3,7,9,28,4,3,7,9,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28]
  apply localExcludes (n := 436209306) (cap := 6) (rows := rows) (xs := xs5) hk
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) check5 h
def xs6 : List Nat := [(Nat.lor (Nat.shiftLeft 0x6318c0000 48) 0x3e0),(Nat.lor (Nat.shiftLeft 0x842100000 48) 0xffc00),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xffffffff 48) 0xfff084210000) 48) 0x7fe0),(Nat.lor (Nat.shiftLeft 0xc6318ffff 48) 0xfffffff0001f)]
def root6_15 : List Nat := [(Nat.lor (Nat.shiftLeft 0x6318c0000 48) 0x3e0),(Nat.lor (Nat.shiftLeft 0x842100000 48) 0xffc00),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xffffffff 48) 0xfff084210000) 48) 0x7fe0),(Nat.lor (Nat.shiftLeft 0xc6318ffff 48) 0xfffffff0001f)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma no_root6_15 : nopt 6 root6_15 = false := by decide +kernel
def viable6 : List (List Nat) := [root6_15]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check6 : checkedBank 6 xs6 = true := by
  have hc : ((xs6.sublists.filter (rootAt 6)).all (fun l => viable6.contains l)) = true := by decide +kernel
  apply List.all_eq_true.mpr
  intro l hl
  have hm := List.contains_iff_mem.mp (List.all_eq_true.mp hc l hl)
  have no : viable6.all (fun l => !nopt 6 l) = true := by
    simp only [viable6,List.all_cons,List.all_nil, no_root6_15]
    rfl
  exact List.all_eq_true.mp no l hm
def support3063 : List Nat := [63,4032,258048,1056964608,67645734912,1090785345,2181570690,4363141380,8726282760,34905131040]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma close3063 (k : Nat) (hk : k ≤ 12) (t : Nat)
    (h : Min Z0 full36 target36 k t support3063.toFinset) : False := by
  let rows : List Nat := [21,21,21,21,21,30,30,30,30,30,6,6,6,6,6,10,10,10,10,10,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,18,22,34,33,9,18,22,34,33,9,18,22,34,33,9,18,22,34,33,9,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18]
  apply localExcludes (n := 26850100800) (cap := 6) (rows := rows) (xs := xs6) hk
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) check6 h
def support3067 : List Nat := [63,4032,16515072,1056964608,67645734912,1090785345,2181570690,4363141380,8726282760,34905131040]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma close3067 (k : Nat) (hk : k ≤ 12) (t : Nat)
    (h : Min Z0 full36 target36 k t support3067.toFinset) : False := by
  let rows : List Nat := [13,13,13,13,13,15,15,15,15,15,1,1,1,1,1,10,10,10,10,10,13,13,13,13,13,13,13,13,13,13,13,13,13,13,13,13,13,13,13,13,13,13,13,13,13,13,13,13,13,13,13,13,13,13,13,13,13,13,13,13,13,13,13,13,16,4,3,7,9,16,4,3,7,9,16,4,3,7,9,16,4,3,7,9,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16]
  apply localExcludes (n := 108186) (cap := 6) (rows := rows) (xs := xs5) hk
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) check5 h
def xs7 : List Nat := [(Nat.lor (Nat.shiftLeft 0x666660000 48) 0xf00),(Nat.lor (Nat.shiftLeft 0x888880000 48) 0xff000),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xffffffff 48) 0xfff111110000) 48) 0xff00),(Nat.lor (Nat.shiftLeft 0x22222ffff 48) 0xffffffff000f)]
def root7_15 : List Nat := [(Nat.lor (Nat.shiftLeft 0x666660000 48) 0xf00),(Nat.lor (Nat.shiftLeft 0x888880000 48) 0xff000),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xffffffff 48) 0xfff111110000) 48) 0xff00),(Nat.lor (Nat.shiftLeft 0x22222ffff 48) 0xffffffff000f)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma no_root7_15 : nopt 6 root7_15 = false := by decide +kernel
def viable7 : List (List Nat) := [root7_15]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check7 : checkedBank 6 xs7 = true := by
  have hc : ((xs7.sublists.filter (rootAt 6)).all (fun l => viable7.contains l)) = true := by decide +kernel
  apply List.all_eq_true.mpr
  intro l hl
  have hm := List.contains_iff_mem.mp (List.all_eq_true.mp hc l hl)
  have no : viable7.all (fun l => !nopt 6 l) = true := by
    simp only [viable7,List.all_cons,List.all_nil, no_root7_15]
    rfl
  exact List.all_eq_true.mp no l hm
def support3069 : List Nat := [63,258048,16515072,1056964608,67645734912,1090785345,2181570690,4363141380,8726282760,34905131040]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma close3069 (k : Nat) (hk : k ≤ 12) (t : Nat)
    (h : Min Z0 full36 target36 k t support3069.toFinset) : False := by
  let rows : List Nat := [6,6,6,6,10,10,10,10,21,21,21,21,27,27,27,27,24,24,24,24,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,9,18,22,28,9,18,22,28,9,18,22,28,9,18,22,28,9,18,22,28,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9]
  apply localExcludes (n := 425985600) (cap := 6) (rows := rows) (xs := xs7) hk
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) check7 h
def xs8 : List Nat := [(Nat.lor (Nat.shiftLeft 0x210840000 48) 0x7fe0),(Nat.lor (Nat.shiftLeft 0xc63180000 48) 0xf8000),(Nat.lor (Nat.shiftLeft 0x42108ffff 48) 0xfffffff003ff),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xffffffff 48) 0xfff8c6310000) 48) 0x7c00)]
def root8_15 : List Nat := [(Nat.lor (Nat.shiftLeft 0x210840000 48) 0x7fe0),(Nat.lor (Nat.shiftLeft 0xc63180000 48) 0xf8000),(Nat.lor (Nat.shiftLeft 0x42108ffff 48) 0xfffffff003ff),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xffffffff 48) 0xfff8c6310000) 48) 0x7c00)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma no_root8_15 : nopt 6 root8_15 = false := by decide +kernel
def viable8 : List (List Nat) := [root8_15]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check8 : checkedBank 6 xs8 = true := by
  have hc : ((xs8.sublists.filter (rootAt 6)).all (fun l => viable8.contains l)) = true := by decide +kernel
  apply List.all_eq_true.mpr
  intro l hl
  have hm := List.contains_iff_mem.mp (List.all_eq_true.mp hc l hl)
  have no : viable8.all (fun l => !nopt 6 l) = true := by
    simp only [viable8,List.all_cons,List.all_nil, no_root8_15]
    rfl
  exact List.all_eq_true.mp no l hm
def support3070 : List Nat := [4032,258048,16515072,1056964608,67645734912,1090785345,2181570690,4363141380,8726282760,34905131040]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma close3070 (k : Nat) (hk : k ≤ 12) (t : Nat)
    (h : Min Z0 full36 target36 k t support3070.toFinset) : False := by
  let rows : List Nat := [1,1,1,1,1,25,25,25,25,25,27,27,27,27,27,10,10,10,10,10,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,3,4,28,7,9,3,4,28,7,9,3,4,28,7,9,3,4,28,7,9,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]
  apply localExcludes (n := 436209306) (cap := 6) (rows := rows) (xs := xs8) hk
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) check8 h
def support3551 : List Nat := [63,4032,258048,16515072,1056964608,1090785345,2181570690,4363141380,17452565520,34905131040]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma close3551 (k : Nat) (hk : k ≤ 12) (t : Nat)
    (h : Min Z0 full36 target36 k t support3551.toFinset) : False := by
  let rows : List Nat := [30,30,30,30,30,6,6,6,6,6,10,10,10,10,10,21,21,21,21,21,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,34,33,9,18,22,34,33,9,18,22,34,33,9,18,22,34,33,9,18,22,34,34,34,34,34,34,34,34,34,34,34,34,34,34,34,34,34,34,34,34,34,34,34,34,34,34,34,34,34,34,34,34,34,34,34,34,34,34,34,34,34,34,34,34]
  apply localExcludes (n := 26850100800) (cap := 6) (rows := rows) (xs := xs8) hk
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) check8 h
def xs9 : List Nat := [(Nat.lor (Nat.shiftLeft 0x222220000 48) 0xff00),(Nat.lor (Nat.shiftLeft 0xccccc0000 48) 0xf0000),(Nat.lor (Nat.shiftLeft 0x44444ffff 48) 0xfffffff00f0f),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xffffffff 48) 0xfff999990000) 48) 0xf000)]
def root9_15 : List Nat := [(Nat.lor (Nat.shiftLeft 0x222220000 48) 0xff00),(Nat.lor (Nat.shiftLeft 0xccccc0000 48) 0xf0000),(Nat.lor (Nat.shiftLeft 0x44444ffff 48) 0xfffffff00f0f),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xffffffff 48) 0xfff999990000) 48) 0xf000)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma no_root9_15 : nopt 6 root9_15 = false := by decide +kernel
def viable9 : List (List Nat) := [root9_15]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check9 : checkedBank 6 xs9 = true := by
  have hc : ((xs9.sublists.filter (rootAt 6)).all (fun l => viable9.contains l)) = true := by decide +kernel
  apply List.all_eq_true.mpr
  intro l hl
  have hm := List.contains_iff_mem.mp (List.all_eq_true.mp hc l hl)
  have no : viable9.all (fun l => !nopt 6 l) = true := by
    simp only [viable9,List.all_cons,List.all_nil, no_root9_15]
    rfl
  exact List.all_eq_true.mp no l hm
def support3567 : List Nat := [63,4032,258048,16515072,67645734912,1090785345,2181570690,4363141380,17452565520,34905131040]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma close3567 (k : Nat) (hk : k ≤ 12) (t : Nat)
    (h : Min Z0 full36 target36 k t support3567.toFinset) : False := by
  let rows : List Nat := [24,24,24,24,27,27,27,27,6,6,6,6,10,10,10,10,21,21,21,21,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,28,9,18,22,28,9,18,22,28,9,18,22,28,9,18,22,28,9,18,22,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28]
  apply localExcludes (n := 425985600) (cap := 6) (rows := rows) (xs := xs9) hk
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) check9 h
def xs10 : List Nat := [(Nat.lor (Nat.shiftLeft 0x444440000 48) 0xff0),(Nat.lor (Nat.shiftLeft 0x888880000 48) 0xff000),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xffffffff 48) 0xfff111110000) 48) 0xf0f0),(Nat.lor (Nat.shiftLeft 0x666660000 48) 0xf0000)]
def root10_15 : List Nat := [(Nat.lor (Nat.shiftLeft 0x444440000 48) 0xff0),(Nat.lor (Nat.shiftLeft 0x888880000 48) 0xff000),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xffffffff 48) 0xfff111110000) 48) 0xf0f0),(Nat.lor (Nat.shiftLeft 0x666660000 48) 0xf0000)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma no_root10_15 : nopt 6 root10_15 = false := by decide +kernel
def viable10 : List (List Nat) := [root10_15]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check10 : checkedBank 6 xs10 = true := by
  have hc : ((xs10.sublists.filter (rootAt 6)).all (fun l => viable10.contains l)) = true := by decide +kernel
  apply List.all_eq_true.mpr
  intro l hl
  have hm := List.contains_iff_mem.mp (List.all_eq_true.mp hc l hl)
  have no : viable10.all (fun l => !nopt 6 l) = true := by
    simp only [viable10,List.all_cons,List.all_nil, no_root10_15]
    rfl
  exact List.all_eq_true.mp no l hm
def support3575 : List Nat := [63,4032,258048,1056964608,67645734912,1090785345,2181570690,4363141380,17452565520,34905131040]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma close3575 (k : Nat) (hk : k ≤ 12) (t : Nat)
    (h : Min Z0 full36 target36 k t support3575.toFinset) : False := by
  let rows : List Nat := [21,21,21,21,24,24,24,24,27,27,27,27,6,6,6,6,10,10,10,10,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,18,22,28,9,18,22,28,9,18,22,28,9,18,22,28,9,18,22,28,9,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18]
  apply localExcludes (n := 425985600) (cap := 6) (rows := rows) (xs := xs10) hk
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) check10 h
def support3579 : List Nat := [63,4032,16515072,1056964608,67645734912,1090785345,2181570690,4363141380,17452565520,34905131040]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma close3579 (k : Nat) (hk : k ≤ 12) (t : Nat)
    (h : Min Z0 full36 target36 k t support3579.toFinset) : False := by
  let rows : List Nat := [12,12,12,12,15,15,15,15,6,6,6,6,10,10,10,10,21,21,21,21,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,16,9,18,22,16,9,18,22,16,9,18,22,16,9,18,22,16,9,18,22,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16]
  apply localExcludes (n := 6657600) (cap := 6) (rows := rows) (xs := xs9) hk
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) check9 h
def xs11 : List Nat := [(Nat.lor (Nat.shiftLeft 0x666660000 48) 0xf00),(Nat.lor (Nat.shiftLeft 0x888880000 48) 0xff000),(Nat.lor (Nat.shiftLeft 0x22222ffff 48) 0xffffffff000f),(Nat.lor (Nat.shiftLeft 0xccccc0000 48) 0xf0)]
def root11_15 : List Nat := [(Nat.lor (Nat.shiftLeft 0x666660000 48) 0xf00),(Nat.lor (Nat.shiftLeft 0x888880000 48) 0xff000),(Nat.lor (Nat.shiftLeft 0x22222ffff 48) 0xffffffff000f),(Nat.lor (Nat.shiftLeft 0xccccc0000 48) 0xf0)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma no_root11_15 : nopt 6 root11_15 = false := by decide +kernel
def viable11 : List (List Nat) := [root11_15]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check11 : checkedBank 6 xs11 = true := by
  have hc : ((xs11.sublists.filter (rootAt 6)).all (fun l => viable11.contains l)) = true := by decide +kernel
  apply List.all_eq_true.mpr
  intro l hl
  have hm := List.contains_iff_mem.mp (List.all_eq_true.mp hc l hl)
  have no : viable11.all (fun l => !nopt 6 l) = true := by
    simp only [viable11,List.all_cons,List.all_nil, no_root11_15]
    rfl
  exact List.all_eq_true.mp no l hm
def support3581 : List Nat := [63,258048,16515072,1056964608,67645734912,1090785345,2181570690,4363141380,17452565520,34905131040]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma close3581 (k : Nat) (hk : k ≤ 12) (t : Nat)
    (h : Min Z0 full36 target36 k t support3581.toFinset) : False := by
  let rows : List Nat := [6,6,6,6,10,10,10,10,21,21,21,21,27,27,27,27,24,24,24,24,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,9,18,22,28,9,18,22,28,9,18,22,28,9,18,22,28,9,18,22,28,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9]
  apply localExcludes (n := 425985600) (cap := 6) (rows := rows) (xs := xs11) hk
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) check11 h
def support3582 : List Nat := [4032,258048,16515072,1056964608,67645734912,1090785345,2181570690,4363141380,17452565520,34905131040]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma close3582 (k : Nat) (hk : k ≤ 12) (t : Nat)
    (h : Min Z0 full36 target36 k t support3582.toFinset) : False := by
  let rows : List Nat := [0,0,0,0,0,6,6,6,6,6,10,10,10,10,10,21,21,21,21,21,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,3,9,18,22,4,3,9,18,22,4,3,9,18,22,4,3,9,18,22,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4]
  apply localExcludes (n := 6555225) (cap := 6) (rows := rows) (xs := xs8) hk
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) check8 h
def support3807 : List Nat := [63,4032,258048,16515072,1056964608,1090785345,2181570690,8726282760,17452565520,34905131040]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma close3807 (k : Nat) (hk : k ≤ 12) (t : Nat)
    (h : Min Z0 full36 target36 k t support3807.toFinset) : False := by
  let rows : List Nat := [32,32,32,32,11,11,11,11,8,8,8,8,5,5,5,5,1,1,1,1,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,35,31,7,2,35,31,7,2,35,31,7,2,35,31,7,2,35,31,7,2,35,35,35,35,35,35,35,35,35,35,35,35,35,35,35,35,35,35,35,35,35,35,35,35,35,35,35,35,35,35,35,35,35,35,35,35,35,35,35,35,35,35,35,35]
  apply localExcludes (n := 40802191782) (cap := 6) (rows := rows) (xs := xs10) hk
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) check10 h
def support3823 : List Nat := [63,4032,258048,16515072,67645734912,1090785345,2181570690,8726282760,17452565520,34905131040]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma close3823 (k : Nat) (hk : k ≤ 12) (t : Nat)
    (h : Min Z0 full36 target36 k t support3823.toFinset) : False := by
  let rows : List Nat := [26,26,26,26,25,25,25,25,8,8,8,8,10,10,10,10,1,1,1,1,26,26,26,26,26,26,26,26,26,26,26,26,26,26,26,26,26,26,26,26,26,26,26,26,26,26,26,26,26,26,26,26,26,26,26,26,26,26,26,26,26,26,26,26,28,7,2,4,28,7,2,4,28,7,2,4,28,7,2,4,28,7,2,4,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28]
  apply localExcludes (n := 369100182) (cap := 6) (rows := rows) (xs := xs4) hk
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) check4 h
def support3831 : List Nat := [63,4032,258048,1056964608,67645734912,1090785345,2181570690,8726282760,17452565520,34905131040]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma close3831 (k : Nat) (hk : k ≤ 12) (t : Nat)
    (h : Min Z0 full36 target36 k t support3831.toFinset) : False := by
  let rows : List Nat := [20,20,20,20,21,21,21,21,0,0,0,0,30,30,30,30,32,32,32,32,20,20,20,20,20,20,20,20,20,20,20,20,20,20,20,20,20,20,20,20,20,20,20,20,20,20,20,20,20,20,20,20,20,20,20,20,20,20,20,20,20,20,20,20,18,2,3,33,18,2,3,33,18,2,3,33,18,2,3,33,18,2,3,33,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18]
  apply localExcludes (n := 13962051597) (cap := 6) (rows := rows) (xs := xs3) hk
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) check3 h
def support3835 : List Nat := [63,4032,16515072,1056964608,67645734912,1090785345,2181570690,8726282760,17452565520,34905131040]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma close3835 (k : Nat) (hk : k ≤ 12) (t : Nat)
    (h : Min Z0 full36 target36 k t support3835.toFinset) : False := by
  let rows : List Nat := [14,14,14,14,13,13,13,13,8,8,8,8,10,10,10,10,1,1,1,1,14,14,14,14,14,14,14,14,14,14,14,14,14,14,14,14,14,14,14,14,14,14,14,14,14,14,14,14,14,14,14,14,14,14,14,14,14,14,14,14,14,14,14,14,16,7,2,4,16,7,2,4,16,7,2,4,16,7,2,4,16,7,2,4,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16]
  apply localExcludes (n := 91542) (cap := 6) (rows := rows) (xs := xs4) hk
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) check4 h
def support3837 : List Nat := [63,258048,16515072,1056964608,67645734912,1090785345,2181570690,8726282760,17452565520,34905131040]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma close3837 (k : Nat) (hk : k ≤ 12) (t : Nat)
    (h : Min Z0 full36 target36 k t support3837.toFinset) : False := by
  let rows : List Nat := [11,11,11,11,8,8,8,8,5,5,5,5,1,1,1,1,32,32,32,32,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11,7,2,35,31,7,2,35,31,7,2,35,31,7,2,35,31,7,2,35,31,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7]
  apply localExcludes (n := 40802191782) (cap := 6) (rows := rows) (xs := xs9) hk
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) check9 h
def support3838 : List Nat := [4032,258048,16515072,1056964608,67645734912,1090785345,2181570690,8726282760,17452565520,34905131040]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma close3838 (k : Nat) (hk : k ≤ 12) (t : Nat)
    (h : Min Z0 full36 target36 k t support3838.toFinset) : False := by
  let rows : List Nat := [5,5,5,5,1,1,1,1,32,32,32,32,8,8,8,8,11,11,11,11,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,2,35,31,7,2,35,31,7,2,35,31,7,2,35,31,7,2,35,31,7,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2]
  apply localExcludes (n := 40802191782) (cap := 6) (rows := rows) (xs := xs11) hk
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) check11 h
def support3935 : List Nat := [63,4032,258048,16515072,1056964608,1090785345,4363141380,8726282760,17452565520,34905131040]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma close3935 (k : Nat) (hk : k ≤ 12) (t : Nat)
    (h : Min Z0 full36 target36 k t support3935.toFinset) : False := by
  let rows : List Nat := [30,30,30,30,30,6,6,6,6,6,10,10,10,10,10,19,19,19,19,19,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,34,31,7,18,22,34,31,7,18,22,34,31,7,18,22,34,31,7,18,22,34,34,34,34,34,34,34,34,34,34,34,34,34,34,34,34,34,34,34,34,34,34,34,34,34,34,34,34,34,34,34,34,34,34,34,34,34,34,34,34,34,34,34,34]
  apply localExcludes (n := 20406076608) (cap := 6) (rows := rows) (xs := xs8) hk
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) check8 h
def support3951 : List Nat := [63,4032,258048,16515072,67645734912,1090785345,4363141380,8726282760,17452565520,34905131040]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma close3951 (k : Nat) (hk : k ≤ 12) (t : Nat)
    (h : Min Z0 full36 target36 k t support3951.toFinset) : False := by
  let rows : List Nat := [24,24,24,24,25,25,25,25,6,6,6,6,10,10,10,10,19,19,19,19,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,28,7,18,22,28,7,18,22,28,7,18,22,28,7,18,22,28,7,18,22,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28]
  apply localExcludes (n := 323749056) (cap := 6) (rows := rows) (xs := xs9) hk
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) check9 h
def support3959 : List Nat := [63,4032,258048,1056964608,67645734912,1090785345,4363141380,8726282760,17452565520,34905131040]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma close3959 (k : Nat) (hk : k ≤ 12) (t : Nat)
    (h : Min Z0 full36 target36 k t support3959.toFinset) : False := by
  let rows : List Nat := [19,19,19,19,24,24,24,24,25,25,25,25,6,6,6,6,10,10,10,10,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,18,22,28,7,18,22,28,7,18,22,28,7,18,22,28,7,18,22,28,7,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18]
  apply localExcludes (n := 323749056) (cap := 6) (rows := rows) (xs := xs10) hk
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) check10 h
def support3963 : List Nat := [63,4032,16515072,1056964608,67645734912,1090785345,4363141380,8726282760,17452565520,34905131040]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma close3963 (k : Nat) (hk : k ≤ 12) (t : Nat)
    (h : Min Z0 full36 target36 k t support3963.toFinset) : False := by
  let rows : List Nat := [12,12,12,12,13,13,13,13,6,6,6,6,10,10,10,10,19,19,19,19,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,16,7,18,22,16,7,18,22,16,7,18,22,16,7,18,22,16,7,18,22,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16]
  apply localExcludes (n := 5059776) (cap := 6) (rows := rows) (xs := xs9) hk
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) check9 h
def support3965 : List Nat := [63,258048,16515072,1056964608,67645734912,1090785345,4363141380,8726282760,17452565520,34905131040]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma close3965 (k : Nat) (hk : k ≤ 12) (t : Nat)
    (h : Min Z0 full36 target36 k t support3965.toFinset) : False := by
  let rows : List Nat := [6,6,6,6,10,10,10,10,19,19,19,19,25,25,25,25,24,24,24,24,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,7,18,22,28,7,18,22,28,7,18,22,28,7,18,22,28,7,18,22,28,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7]
  apply localExcludes (n := 323749056) (cap := 6) (rows := rows) (xs := xs11) hk
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) check11 h
def support3966 : List Nat := [4032,258048,16515072,1056964608,67645734912,1090785345,4363141380,8726282760,17452565520,34905131040]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma close3966 (k : Nat) (hk : k ≤ 12) (t : Nat)
    (h : Min Z0 full36 target36 k t support3966.toFinset) : False := by
  let rows : List Nat := [1,1,1,1,26,26,26,26,25,25,25,25,8,8,8,8,10,10,10,10,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,4,28,7,2,4,28,7,2,4,28,7,2,4,28,7,2,4,28,7,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2]
  apply localExcludes (n := 369100182) (cap := 6) (rows := rows) (xs := xs10) hk
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) check10 h
def support3999 : List Nat := [63,4032,258048,16515072,1056964608,2181570690,4363141380,8726282760,17452565520,34905131040]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma close3999 (k : Nat) (hk : k ≤ 12) (t : Nat)
    (h : Min Z0 full36 target36 k t support3999.toFinset) : False := by
  let rows : List Nat := [30,30,30,30,11,11,11,11,6,6,6,6,23,23,23,23,21,21,21,21,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,35,33,9,18,35,33,9,18,35,33,9,18,35,33,9,18,35,33,9,18,35,35,35,35,35,35,35,35,35,35,35,35,35,35,35,35,35,35,35,35,35,35,35,35,35,35,35,35,35,35,35,35,35,35,35,35,35,35,35,35,35,35,35,35]
  apply localExcludes (n := 44034165312) (cap := 6) (rows := rows) (xs := xs10) hk
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) check10 h
def support4015 : List Nat := [63,4032,258048,16515072,67645734912,2181570690,4363141380,8726282760,17452565520,34905131040]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma close4015 (k : Nat) (hk : k ≤ 12) (t : Nat)
    (h : Min Z0 full36 target36 k t support4015.toFinset) : False := by
  let rows : List Nat := [24,24,24,24,27,27,27,27,6,6,6,6,10,10,10,10,21,21,21,21,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,28,9,18,22,28,9,18,22,28,9,18,22,28,9,18,22,28,9,18,22,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28]
  apply localExcludes (n := 425985600) (cap := 6) (rows := rows) (xs := xs4) hk
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) check4 h
def support4023 : List Nat := [63,4032,258048,1056964608,67645734912,2181570690,4363141380,8726282760,17452565520,34905131040]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma close4023 (k : Nat) (hk : k ≤ 12) (t : Nat)
    (h : Min Z0 full36 target36 k t support4023.toFinset) : False := by
  let rows : List Nat := [23,23,23,23,21,21,21,21,30,30,30,30,6,6,6,6,11,11,11,11,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,18,35,33,9,18,35,33,9,18,35,33,9,18,35,33,9,18,35,33,9,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18]
  apply localExcludes (n := 44034165312) (cap := 6) (rows := rows) (xs := xs11) hk
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) check11 h
def support4027 : List Nat := [63,4032,16515072,1056964608,67645734912,2181570690,4363141380,8726282760,17452565520,34905131040]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma close4027 (k : Nat) (hk : k ≤ 12) (t : Nat)
    (h : Min Z0 full36 target36 k t support4027.toFinset) : False := by
  let rows : List Nat := [12,12,12,12,15,15,15,15,6,6,6,6,10,10,10,10,21,21,21,21,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,16,9,18,22,16,9,18,22,16,9,18,22,16,9,18,22,16,9,18,22,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16]
  apply localExcludes (n := 6657600) (cap := 6) (rows := rows) (xs := xs4) hk
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) check4 h
def support4029 : List Nat := [63,258048,16515072,1056964608,67645734912,2181570690,4363141380,8726282760,17452565520,34905131040]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma close4029 (k : Nat) (hk : k ≤ 12) (t : Nat)
    (h : Min Z0 full36 target36 k t support4029.toFinset) : False := by
  let rows : List Nat := [6,6,6,6,1,1,1,1,0,0,0,0,19,19,19,19,21,21,21,21,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,7,9,3,18,7,9,3,18,7,9,3,18,7,9,3,18,7,9,3,18,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7]
  apply localExcludes (n := 2884299) (cap := 6) (rows := rows) (xs := xs10) hk
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) check10 h
def support4030 : List Nat := [4032,258048,16515072,1056964608,67645734912,2181570690,4363141380,8726282760,17452565520,34905131040]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma close4030 (k : Nat) (hk : k ≤ 12) (t : Nat)
    (h : Min Z0 full36 target36 k t support4030.toFinset) : False := by
  let rows : List Nat := [0,0,0,0,32,32,32,32,30,30,30,30,20,20,20,20,21,21,21,21,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,3,33,18,2,3,33,18,2,3,33,18,2,3,33,18,2,3,33,18,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2]
  apply localExcludes (n := 13962051597) (cap := 6) (rows := rows) (xs := xs10) hk
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) check10 h
def xs12 : List Nat := [(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x3 48) 0xc30c30c0000) 48) 0xfff000),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xc 48) 0x30c30c300000) 48) 0xfff000000),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xfffffff0 48) 0x410410410000) 48) 0x3f03f000),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x4 48) 0x10410410ffff) 48) 0xfff000fc003f),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1 48) 0x41041040000) 48) 0xfc0000fc0)]
def root12_31 : List Nat := [(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x3 48) 0xc30c30c0000) 48) 0xfff000),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xc 48) 0x30c30c300000) 48) 0xfff000000),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xfffffff0 48) 0x410410410000) 48) 0x3f03f000),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x4 48) 0x10410410ffff) 48) 0xfff000fc003f),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1 48) 0x41041040000) 48) 0xfc0000fc0)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma no_root12_31 : nopt 7 root12_31 = false := by decide +kernel
def viable12 : List (List Nat) := [root12_31]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check12 : checkedBank 7 xs12 = true := by
  have hc : ((xs12.sublists.filter (rootAt 7)).all (fun l => viable12.contains l)) = true := by decide +kernel
  apply List.all_eq_true.mpr
  intro l hl
  have hm := List.contains_iff_mem.mp (List.all_eq_true.mp hc l hl)
  have no : viable12.all (fun l => !nopt 7 l) = true := by
    simp only [viable12,List.all_cons,List.all_nil, no_root12_31]
    rfl
  exact List.all_eq_true.mp no l hm
def support3039 : List Nat := [63,4032,258048,16515072,1056964608,1090785345,2181570690,4363141380,8726282760,34905131040]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma close3039 (k : Nat) (hk : k ≤ 12) (t : Nat)
    (h : Min Z0 full36 target36 k t support3039.toFinset) : False := by
  let rows : List Nat := [30,30,30,30,30,30,32,32,32,32,32,32,5,5,5,5,5,5,0,0,0,0,0,0,23,23,23,23,23,23,20,20,20,20,20,20,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,35,34,2,4,18,22,35,34,2,4,18,22,35,34,2,4,18,22,35,34,2,4,18,22,35,34,2,4,18,22,35,34,2,4,18,22,35,35,35,35,35,35,35,35,35,35,35,35,35,35,35,35,35,35,35,35,35,35,35,35,35,35,35,35]
  apply localExcludes (n := 56922210357) (cap := 7) (rows := rows) (xs := xs12) hk
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) check12 h
def xs13 : List Nat := [(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x4081020 48) 0x408102040000) 48) 0x7ffffc000),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x183060c1 48) 0x83060c180001) 48) 0xfff800000000),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x60c18306 48) 0xc1830607ffe) 48) 0x0),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x20408102 48) 0x40810208000) 48) 0x3f8001fc07f),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x8102040 48) 0x8102040800fe) 48) 0xfe03f80),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xd1a3468d 48) 0x1a3468d10000) 48) 0x7f0000000),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x60c1830 48) 0x60c183067f01) 48) 0xfc0000000000)]
def root13_63 : List Nat := [(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x4081020 48) 0x408102040000) 48) 0x7ffffc000),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x183060c1 48) 0x83060c180001) 48) 0xfff800000000),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x60c18306 48) 0xc1830607ffe) 48) 0x0),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x20408102 48) 0x40810208000) 48) 0x3f8001fc07f),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x8102040 48) 0x8102040800fe) 48) 0xfe03f80),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xd1a3468d 48) 0x1a3468d10000) 48) 0x7f0000000)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma no_root13_63 : nopt 8 root13_63 = false := by decide +kernel
def root13_95 : List Nat := [(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x4081020 48) 0x408102040000) 48) 0x7ffffc000),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x183060c1 48) 0x83060c180001) 48) 0xfff800000000),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x60c18306 48) 0xc1830607ffe) 48) 0x0),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x20408102 48) 0x40810208000) 48) 0x3f8001fc07f),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x8102040 48) 0x8102040800fe) 48) 0xfe03f80),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x60c1830 48) 0x60c183067f01) 48) 0xfc0000000000)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma no_root13_95 : nopt 8 root13_95 = false := by decide +kernel
def root13_111 : List Nat := [(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x4081020 48) 0x408102040000) 48) 0x7ffffc000),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x183060c1 48) 0x83060c180001) 48) 0xfff800000000),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x60c18306 48) 0xc1830607ffe) 48) 0x0),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x20408102 48) 0x40810208000) 48) 0x3f8001fc07f),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xd1a3468d 48) 0x1a3468d10000) 48) 0x7f0000000),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x60c1830 48) 0x60c183067f01) 48) 0xfc0000000000)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma no_root13_111 : nopt 8 root13_111 = false := by decide +kernel
def root13_119 : List Nat := [(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x4081020 48) 0x408102040000) 48) 0x7ffffc000),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x183060c1 48) 0x83060c180001) 48) 0xfff800000000),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x60c18306 48) 0xc1830607ffe) 48) 0x0),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x8102040 48) 0x8102040800fe) 48) 0xfe03f80),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xd1a3468d 48) 0x1a3468d10000) 48) 0x7f0000000),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x60c1830 48) 0x60c183067f01) 48) 0xfc0000000000)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma no_root13_119 : nopt 8 root13_119 = false := by decide +kernel
def root13_127 : List Nat := [(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x4081020 48) 0x408102040000) 48) 0x7ffffc000),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x183060c1 48) 0x83060c180001) 48) 0xfff800000000),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x60c18306 48) 0xc1830607ffe) 48) 0x0),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x20408102 48) 0x40810208000) 48) 0x3f8001fc07f),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x8102040 48) 0x8102040800fe) 48) 0xfe03f80),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xd1a3468d 48) 0x1a3468d10000) 48) 0x7f0000000),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x60c1830 48) 0x60c183067f01) 48) 0xfc0000000000)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma no_root13_127 : nopt 8 root13_127 = false := by decide +kernel
def viable13 : List (List Nat) := [root13_63,root13_95,root13_111,root13_119,root13_127]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check13 : checkedBank 8 xs13 = true := by
  have hc : ((xs13.sublists.filter (rootAt 8)).all (fun l => viable13.contains l)) = true := by decide +kernel
  apply List.all_eq_true.mpr
  intro l hl
  have hm := List.contains_iff_mem.mp (List.all_eq_true.mp hc l hl)
  have no : viable13.all (fun l => !nopt 8 l) = true := by
    simp only [viable13,List.all_cons,List.all_nil, no_root13_63, no_root13_95, no_root13_111, no_root13_119, no_root13_127]
    rfl
  exact List.all_eq_true.mp no l hm
def support4063 : List Nat := [63,4032,258048,16515072,1056964608,1090785345,2181570690,4363141380,8726282760,17452565520,34905131040]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma close4063 (k : Nat) (hk : k ≤ 12) (t : Nat)
    (h : Min Z0 full36 target36 k t support4063.toFinset) : False := by
  let rows : List Nat := [30,30,30,30,30,30,30,32,32,32,32,32,32,32,6,6,6,6,6,6,6,8,8,8,8,8,8,8,10,10,10,10,10,10,10,0,0,0,0,0,0,0,1,1,1,1,1,1,1,20,20,20,20,20,20,20,19,19,19,19,19,19,19,30,34,31,7,2,4,18,22,34,31,7,2,4,18,22,34,31,7,2,4,18,22,34,31,7,2,4,18,22,34,31,7,2,4,18,22,34,31,7,2,4,18,22,34,31,7,2,4,18,22,34,31,7,2,4,18,22,34,31,7,2,4,18,22,34]
  apply localExcludes (n := 24702092759) (cap := 8) (rows := rows) (xs := xs13) hk
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) check13 h
def xs14 : List Nat := [(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x18181818 48) 0x181818180000) 48) 0xffff00),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x20202020 48) 0x202020200000) 48) 0xffffff000000),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xc0c0c0c0 48) 0xc0c0c0c0ffff) 48) 0x0),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x40404040 48) 0x404040400000) 48) 0xff00ff00ff),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x8a8a8a8a 48) 0x8a8a8a8a0000) 48) 0xff0000000000),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x34343434 48) 0x34343434ff00) 48) 0x0)]
def root14_63 : List Nat := [(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x18181818 48) 0x181818180000) 48) 0xffff00),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x20202020 48) 0x202020200000) 48) 0xffffff000000),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xc0c0c0c0 48) 0xc0c0c0c0ffff) 48) 0x0),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x40404040 48) 0x404040400000) 48) 0xff00ff00ff),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x8a8a8a8a 48) 0x8a8a8a8a0000) 48) 0xff0000000000),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x34343434 48) 0x34343434ff00) 48) 0x0)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma no_root14_63 : nopt 8 root14_63 = false := by decide +kernel
def viable14 : List (List Nat) := [root14_63]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check14 : checkedBank 8 xs14 = true := by
  have hc : ((xs14.sublists.filter (rootAt 8)).all (fun l => viable14.contains l)) = true := by decide +kernel
  apply List.all_eq_true.mpr
  intro l hl
  have hm := List.contains_iff_mem.mp (List.all_eq_true.mp hc l hl)
  have no : viable14.all (fun l => !nopt 8 l) = true := by
    simp only [viable14,List.all_cons,List.all_nil, no_root14_63]
    rfl
  exact List.all_eq_true.mp no l hm
def support2015 : List Nat := [63,4032,258048,16515072,1056964608,1090785345,2181570690,4363141380,8726282760,17452565520]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma close2015 (k : Nat) (hk : k ≤ 12) (t : Nat)
    (h : Min Z0 full36 target36 k t support2015.toFinset) : False := by
  let rows : List Nat := [30,30,30,30,30,30,30,30,5,5,5,5,5,5,5,5,0,0,0,0,0,0,0,0,11,11,11,11,11,11,11,11,6,6,6,6,6,6,6,6,10,10,10,10,10,10,10,10,23,23,23,23,23,23,23,23,21,21,21,21,21,21,21,21,35,34,33,4,3,9,18,22,35,34,33,4,3,9,18,22,35,34,33,4,3,9,18,22,35,34,33,4,3,9,18,22,35,34,33,4,3,9,18,22,35,34,33,4,3,9,18,22,35,34,33,4,3,9,18,22,35,34,33,4,3,9,18,22]
  apply localExcludes (n := 61218229881) (cap := 8) (rows := rows) (xs := xs14) hk
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) check14 h
def xs15 : List Nat := [(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xc183060 48) 0xc183060c00ff) 48) 0xfc0000000000),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x70e1c387 48) 0xe1c38707f00) 48) 0x0),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x10204081 48) 0x20408108001) 48) 0xfc000fe0007f),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x4081020 48) 0x408102047f00) 48) 0x7f0003f80),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x48912244 48) 0x891224480000) 48) 0x3f8001fc000)]
def root15_31 : List Nat := [(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xc183060 48) 0xc183060c00ff) 48) 0xfc0000000000),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x70e1c387 48) 0xe1c38707f00) 48) 0x0),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x10204081 48) 0x20408108001) 48) 0xfc000fe0007f),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x4081020 48) 0x408102047f00) 48) 0x7f0003f80),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x48912244 48) 0x891224480000) 48) 0x3f8001fc000)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma no_root15_31 : nopt 8 root15_31 = false := by decide +kernel
def viable15 : List (List Nat) := [root15_31]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check15 : checkedBank 8 xs15 = true := by
  have hc : ((xs15.sublists.filter (rootAt 8)).all (fun l => viable15.contains l)) = true := by decide +kernel
  apply List.all_eq_true.mpr
  intro l hl
  have hm := List.contains_iff_mem.mp (List.all_eq_true.mp hc l hl)
  have no : viable15.all (fun l => !nopt 8 l) = true := by
    simp only [viable15,List.all_cons,List.all_nil, no_root15_31]
    rfl
  exact List.all_eq_true.mp no l hm
def support3051 : List Nat := [63,4032,16515072,67645734912,1090785345,2181570690,4363141380,8726282760,34905131040]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma close3051 (k : Nat) (hk : k ≤ 12) (t : Nat)
    (h : Min Z0 full36 target36 k t support3051.toFinset) : False := by
  let rows : List Nat := [14,14,14,14,14,14,14,13,13,13,13,13,13,13,15,15,15,15,15,15,15,26,26,26,26,26,26,26,25,25,25,25,25,25,25,27,27,27,27,27,27,27,8,8,8,8,8,8,8,10,10,10,10,10,10,10,1,1,1,1,1,1,1,14,16,28,7,9,2,4,3,16,28,7,9,2,4,3,16,28,7,9,2,4,3,16,28,7,9,2,4,3,16,28,7,9,2,4,3,16,28,7,9,2,4,3,16,28,7,9,2,4,3,16,28,7,9,2,4,3,16,28,7,9,2,4,3,16]
  apply localExcludes (n := 503441310) (cap := 8) (rows := rows) (xs := xs15) hk
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) check15 h
def xs16 : List Nat := [(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xfffffff0 48) 0xc30c30c3ffff) 48) 0xfff000000fff),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x3 48) 0xc30c30c0000) 48) 0xfff000),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xc 48) 0x30c30c300000) 48) 0xfff000000),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1 48) 0x4104104ffff) 48) 0xfff03f00003f),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x4 48) 0x104104100000) 48) 0x3ffc0),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xfffffff8 48) 0x618618610000) 48) 0xfc0000),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x2 48) 0x8a28a28a0000) 48) 0xfc0000000)]
def root16_59 : List Nat := [(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xfffffff0 48) 0xc30c30c3ffff) 48) 0xfff000000fff),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x3 48) 0xc30c30c0000) 48) 0xfff000),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1 48) 0x4104104ffff) 48) 0xfff03f00003f),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x4 48) 0x104104100000) 48) 0x3ffc0),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xfffffff8 48) 0x618618610000) 48) 0xfc0000)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma no_root16_59 : nopt 7 root16_59 = false := by decide +kernel
def root16_61 : List Nat := [(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xfffffff0 48) 0xc30c30c3ffff) 48) 0xfff000000fff),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xc 48) 0x30c30c300000) 48) 0xfff000000),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1 48) 0x4104104ffff) 48) 0xfff03f00003f),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x4 48) 0x104104100000) 48) 0x3ffc0),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xfffffff8 48) 0x618618610000) 48) 0xfc0000)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma no_root16_61 : nopt 7 root16_61 = false := by decide +kernel
def root16_62 : List Nat := [(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x3 48) 0xc30c30c0000) 48) 0xfff000),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xc 48) 0x30c30c300000) 48) 0xfff000000),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1 48) 0x4104104ffff) 48) 0xfff03f00003f),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x4 48) 0x104104100000) 48) 0x3ffc0),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xfffffff8 48) 0x618618610000) 48) 0xfc0000)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma no_root16_62 : nopt 7 root16_62 = false := by decide +kernel
def root16_63 : List Nat := [(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xfffffff0 48) 0xc30c30c3ffff) 48) 0xfff000000fff),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x3 48) 0xc30c30c0000) 48) 0xfff000),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xc 48) 0x30c30c300000) 48) 0xfff000000),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1 48) 0x4104104ffff) 48) 0xfff03f00003f),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x4 48) 0x104104100000) 48) 0x3ffc0),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xfffffff8 48) 0x618618610000) 48) 0xfc0000)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma no_root16_63 : nopt 7 root16_63 = false := by decide +kernel
def root16_91 : List Nat := [(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xfffffff0 48) 0xc30c30c3ffff) 48) 0xfff000000fff),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x3 48) 0xc30c30c0000) 48) 0xfff000),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1 48) 0x4104104ffff) 48) 0xfff03f00003f),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x4 48) 0x104104100000) 48) 0x3ffc0),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x2 48) 0x8a28a28a0000) 48) 0xfc0000000)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma no_root16_91 : nopt 7 root16_91 = false := by decide +kernel
def root16_93 : List Nat := [(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xfffffff0 48) 0xc30c30c3ffff) 48) 0xfff000000fff),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xc 48) 0x30c30c300000) 48) 0xfff000000),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1 48) 0x4104104ffff) 48) 0xfff03f00003f),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x4 48) 0x104104100000) 48) 0x3ffc0),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x2 48) 0x8a28a28a0000) 48) 0xfc0000000)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma no_root16_93 : nopt 7 root16_93 = false := by decide +kernel
def root16_94 : List Nat := [(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x3 48) 0xc30c30c0000) 48) 0xfff000),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xc 48) 0x30c30c300000) 48) 0xfff000000),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1 48) 0x4104104ffff) 48) 0xfff03f00003f),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x4 48) 0x104104100000) 48) 0x3ffc0),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x2 48) 0x8a28a28a0000) 48) 0xfc0000000)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma no_root16_94 : nopt 7 root16_94 = false := by decide +kernel
def root16_95 : List Nat := [(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xfffffff0 48) 0xc30c30c3ffff) 48) 0xfff000000fff),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x3 48) 0xc30c30c0000) 48) 0xfff000),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xc 48) 0x30c30c300000) 48) 0xfff000000),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1 48) 0x4104104ffff) 48) 0xfff03f00003f),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x4 48) 0x104104100000) 48) 0x3ffc0),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x2 48) 0x8a28a28a0000) 48) 0xfc0000000)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma no_root16_95 : nopt 7 root16_95 = false := by decide +kernel
def root16_107 : List Nat := [(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xfffffff0 48) 0xc30c30c3ffff) 48) 0xfff000000fff),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x3 48) 0xc30c30c0000) 48) 0xfff000),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1 48) 0x4104104ffff) 48) 0xfff03f00003f),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xfffffff8 48) 0x618618610000) 48) 0xfc0000),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x2 48) 0x8a28a28a0000) 48) 0xfc0000000)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma no_root16_107 : nopt 7 root16_107 = false := by decide +kernel
def root16_109 : List Nat := [(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xfffffff0 48) 0xc30c30c3ffff) 48) 0xfff000000fff),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xc 48) 0x30c30c300000) 48) 0xfff000000),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1 48) 0x4104104ffff) 48) 0xfff03f00003f),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xfffffff8 48) 0x618618610000) 48) 0xfc0000),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x2 48) 0x8a28a28a0000) 48) 0xfc0000000)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma no_root16_109 : nopt 7 root16_109 = false := by decide +kernel
def root16_110 : List Nat := [(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x3 48) 0xc30c30c0000) 48) 0xfff000),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xc 48) 0x30c30c300000) 48) 0xfff000000),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1 48) 0x4104104ffff) 48) 0xfff03f00003f),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xfffffff8 48) 0x618618610000) 48) 0xfc0000),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x2 48) 0x8a28a28a0000) 48) 0xfc0000000)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma no_root16_110 : nopt 7 root16_110 = false := by decide +kernel
def root16_111 : List Nat := [(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xfffffff0 48) 0xc30c30c3ffff) 48) 0xfff000000fff),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x3 48) 0xc30c30c0000) 48) 0xfff000),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xc 48) 0x30c30c300000) 48) 0xfff000000),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1 48) 0x4104104ffff) 48) 0xfff03f00003f),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xfffffff8 48) 0x618618610000) 48) 0xfc0000),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x2 48) 0x8a28a28a0000) 48) 0xfc0000000)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma no_root16_111 : nopt 7 root16_111 = false := by decide +kernel
def root16_115 : List Nat := [(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xfffffff0 48) 0xc30c30c3ffff) 48) 0xfff000000fff),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x3 48) 0xc30c30c0000) 48) 0xfff000),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x4 48) 0x104104100000) 48) 0x3ffc0),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xfffffff8 48) 0x618618610000) 48) 0xfc0000),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x2 48) 0x8a28a28a0000) 48) 0xfc0000000)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma no_root16_115 : nopt 7 root16_115 = false := by decide +kernel
def root16_117 : List Nat := [(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xfffffff0 48) 0xc30c30c3ffff) 48) 0xfff000000fff),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xc 48) 0x30c30c300000) 48) 0xfff000000),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x4 48) 0x104104100000) 48) 0x3ffc0),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xfffffff8 48) 0x618618610000) 48) 0xfc0000),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x2 48) 0x8a28a28a0000) 48) 0xfc0000000)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma no_root16_117 : nopt 7 root16_117 = false := by decide +kernel
def root16_118 : List Nat := [(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x3 48) 0xc30c30c0000) 48) 0xfff000),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xc 48) 0x30c30c300000) 48) 0xfff000000),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x4 48) 0x104104100000) 48) 0x3ffc0),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xfffffff8 48) 0x618618610000) 48) 0xfc0000),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x2 48) 0x8a28a28a0000) 48) 0xfc0000000)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma no_root16_118 : nopt 7 root16_118 = false := by decide +kernel
def root16_119 : List Nat := [(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xfffffff0 48) 0xc30c30c3ffff) 48) 0xfff000000fff),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x3 48) 0xc30c30c0000) 48) 0xfff000),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xc 48) 0x30c30c300000) 48) 0xfff000000),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x4 48) 0x104104100000) 48) 0x3ffc0),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xfffffff8 48) 0x618618610000) 48) 0xfc0000),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x2 48) 0x8a28a28a0000) 48) 0xfc0000000)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma no_root16_119 : nopt 7 root16_119 = false := by decide +kernel
def root16_123 : List Nat := [(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xfffffff0 48) 0xc30c30c3ffff) 48) 0xfff000000fff),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x3 48) 0xc30c30c0000) 48) 0xfff000),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1 48) 0x4104104ffff) 48) 0xfff03f00003f),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x4 48) 0x104104100000) 48) 0x3ffc0),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xfffffff8 48) 0x618618610000) 48) 0xfc0000),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x2 48) 0x8a28a28a0000) 48) 0xfc0000000)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma no_root16_123 : nopt 7 root16_123 = false := by decide +kernel
def root16_125 : List Nat := [(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xfffffff0 48) 0xc30c30c3ffff) 48) 0xfff000000fff),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xc 48) 0x30c30c300000) 48) 0xfff000000),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1 48) 0x4104104ffff) 48) 0xfff03f00003f),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x4 48) 0x104104100000) 48) 0x3ffc0),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xfffffff8 48) 0x618618610000) 48) 0xfc0000),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x2 48) 0x8a28a28a0000) 48) 0xfc0000000)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma no_root16_125 : nopt 7 root16_125 = false := by decide +kernel
def root16_126 : List Nat := [(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x3 48) 0xc30c30c0000) 48) 0xfff000),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xc 48) 0x30c30c300000) 48) 0xfff000000),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1 48) 0x4104104ffff) 48) 0xfff03f00003f),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x4 48) 0x104104100000) 48) 0x3ffc0),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xfffffff8 48) 0x618618610000) 48) 0xfc0000),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x2 48) 0x8a28a28a0000) 48) 0xfc0000000)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma no_root16_126 : nopt 7 root16_126 = false := by decide +kernel
def root16_127 : List Nat := [(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xfffffff0 48) 0xc30c30c3ffff) 48) 0xfff000000fff),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x3 48) 0xc30c30c0000) 48) 0xfff000),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xc 48) 0x30c30c300000) 48) 0xfff000000),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1 48) 0x4104104ffff) 48) 0xfff03f00003f),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x4 48) 0x104104100000) 48) 0x3ffc0),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xfffffff8 48) 0x618618610000) 48) 0xfc0000),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x2 48) 0x8a28a28a0000) 48) 0xfc0000000)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma no_root16_127 : nopt 7 root16_127 = false := by decide +kernel
def viable16 : List (List Nat) := [root16_59,root16_61,root16_62,root16_63,root16_91,root16_93,root16_94,root16_95,root16_107,root16_109,root16_110,root16_111,root16_115,root16_117,root16_118,root16_119,root16_123,root16_125,root16_126,root16_127]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check16 : checkedBank 7 xs16 = true := by
  have hc : ((xs16.sublists.filter (rootAt 7)).all (fun l => viable16.contains l)) = true := by decide +kernel
  apply List.all_eq_true.mpr
  intro l hl
  have hm := List.contains_iff_mem.mp (List.all_eq_true.mp hc l hl)
  have no : viable16.all (fun l => !nopt 7 l) = true := by
    simp only [viable16,List.all_cons,List.all_nil, no_root16_59, no_root16_61, no_root16_62, no_root16_63, no_root16_91, no_root16_93, no_root16_94, no_root16_95, no_root16_107, no_root16_109, no_root16_110, no_root16_111, no_root16_115, no_root16_117, no_root16_118, no_root16_119, no_root16_123, no_root16_125, no_root16_126, no_root16_127]
    rfl
  exact List.all_eq_true.mp no l hm
def support4095 : List Nat := [63,4032,258048,16515072,1056964608,67645734912,1090785345,2181570690,4363141380,8726282760,17452565520,34905131040]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma close4095 (k : Nat) (hk : k ≤ 12) (t : Nat)
    (h : Min Z0 full36 target36 k t support4095.toFinset) : False := by
  let rows : List Nat := [0,0,0,0,0,0,1,1,1,1,1,1,19,19,19,19,19,19,21,21,21,21,21,21,6,6,6,6,6,6,10,10,10,10,10,10,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3,4,18,22,7,9,3,4,18,22,7,9,3,4,18,22,7,9,3,4,18,22,7,9,3,4,18,22,7,9,3,4,18,22,7,9,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]
  apply localExcludes (n := 7079643) (cap := 7) (rows := rows) (xs := xs16) hk
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) check16 h
def xs17 : List Nat := [(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xffffffff 48) 0xf92492490000) 48) 0x7e00),(Nat.lor (Nat.shiftLeft 0x24924920000 48) 0x1f8000),(Nat.lor (Nat.shiftLeft 0x49249240000 48) 0x7e00000),(Nat.lor (Nat.shiftLeft 0x4924924ffff 48) 0xfffff8038e07),(Nat.lor (Nat.shiftLeft 0x24924920000 48) 0xe07038)]
def root17_31 : List Nat := [(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xffffffff 48) 0xf92492490000) 48) 0x7e00),(Nat.lor (Nat.shiftLeft 0x24924920000 48) 0x1f8000),(Nat.lor (Nat.shiftLeft 0x49249240000 48) 0x7e00000),(Nat.lor (Nat.shiftLeft 0x4924924ffff 48) 0xfffff8038e07),(Nat.lor (Nat.shiftLeft 0x24924920000 48) 0xe07038)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma no_root17_31 : nopt 7 root17_31 = false := by decide +kernel
def viable17 : List (List Nat) := [root17_31]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check17 : checkedBank 7 xs17 = true := by
  have hc : ((xs17.sublists.filter (rootAt 7)).all (fun l => viable17.contains l)) = true := by decide +kernel
  apply List.all_eq_true.mpr
  intro l hl
  have hm := List.contains_iff_mem.mp (List.all_eq_true.mp hc l hl)
  have no : viable17.all (fun l => !nopt 7 l) = true := by
    simp only [viable17,List.all_cons,List.all_nil, no_root17_31]
    rfl
  exact List.all_eq_true.mp no l hm
def support2031 : List Nat := [63,4032,258048,16515072,67645734912,1090785345,2181570690,4363141380,8726282760,17452565520]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma close2031 (k : Nat) (hk : k ≤ 12) (t : Nat)
    (h : Min Z0 full36 target36 k t support2031.toFinset) : False := by
  let rows : List Nat := [24,24,24,26,26,26,29,29,29,30,30,30,32,32,32,0,0,0,5,5,5,20,20,20,23,23,23,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,35,2,18,35,2,18,35,2,18,35,2,18,35,2,18,35,2,18,35,2,18,35,2,18,35,2,18,35,35,35,35,35,35,35,35,35,35,35,35,35,35,35,35,35,35,35,35,35,35,35,35,35,35,35,35,35,35,35,35,35,35,35,35,35]
  apply localExcludes (n := 40358903845) (cap := 7) (rows := rows) (xs := xs17) hk
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) check17 h
def support2043 : List Nat := [63,4032,16515072,1056964608,67645734912,1090785345,2181570690,4363141380,8726282760,17452565520]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma close2043 (k : Nat) (hk : k ≤ 12) (t : Nat)
    (h : Min Z0 full36 target36 k t support2043.toFinset) : False := by
  let rows : List Nat := [12,12,12,14,14,14,17,17,17,30,30,30,32,32,32,0,0,0,5,5,5,20,20,20,23,23,23,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,35,2,18,35,2,18,35,2,18,35,2,18,35,2,18,35,2,18,35,2,18,35,2,18,35,2,18,35,35,35,35,35,35,35,35,35,35,35,35,35,35,35,35,35,35,35,35,35,35,35,35,35,35,35,35,35,35,35,35,35,35,35,35,35]
  apply localExcludes (n := 39738298405) (cap := 7) (rows := rows) (xs := xs17) hk
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) check17 h
def xs18 : List Nat := [(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xf0c30c30 48) 0xc30c30c3f000) 48) 0xfff),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x30c30c3 48) 0xc30c30c0000) 48) 0xfff000),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x4104104 48) 0x104104100000) 48) 0x3ffff000000),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x8208208 48) 0x208208200fff) 48) 0xfc0000000000),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1041041 48) 0x4104104f000) 48) 0xfc003f00003f),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x8208208 48) 0x208208200000) 48) 0x3f000fc0fc0),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x69a69a6 48) 0x9a69a69a0fc0) 48) 0x0)]
def root18_119 : List Nat := [(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xf0c30c30 48) 0xc30c30c3f000) 48) 0xfff),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x30c30c3 48) 0xc30c30c0000) 48) 0xfff000),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x4104104 48) 0x104104100000) 48) 0x3ffff000000),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1041041 48) 0x4104104f000) 48) 0xfc003f00003f),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x8208208 48) 0x208208200000) 48) 0x3f000fc0fc0),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x69a69a6 48) 0x9a69a69a0fc0) 48) 0x0)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma no_root18_119 : nopt 8 root18_119 = false := by decide +kernel
def root18_123 : List Nat := [(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xf0c30c30 48) 0xc30c30c3f000) 48) 0xfff),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x30c30c3 48) 0xc30c30c0000) 48) 0xfff000),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x8208208 48) 0x208208200fff) 48) 0xfc0000000000),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1041041 48) 0x4104104f000) 48) 0xfc003f00003f),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x8208208 48) 0x208208200000) 48) 0x3f000fc0fc0),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x69a69a6 48) 0x9a69a69a0fc0) 48) 0x0)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma no_root18_123 : nopt 8 root18_123 = false := by decide +kernel
def root18_125 : List Nat := [(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xf0c30c30 48) 0xc30c30c3f000) 48) 0xfff),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x4104104 48) 0x104104100000) 48) 0x3ffff000000),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x8208208 48) 0x208208200fff) 48) 0xfc0000000000),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1041041 48) 0x4104104f000) 48) 0xfc003f00003f),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x8208208 48) 0x208208200000) 48) 0x3f000fc0fc0),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x69a69a6 48) 0x9a69a69a0fc0) 48) 0x0)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma no_root18_125 : nopt 8 root18_125 = false := by decide +kernel
def root18_126 : List Nat := [(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x30c30c3 48) 0xc30c30c0000) 48) 0xfff000),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x4104104 48) 0x104104100000) 48) 0x3ffff000000),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x8208208 48) 0x208208200fff) 48) 0xfc0000000000),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1041041 48) 0x4104104f000) 48) 0xfc003f00003f),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x8208208 48) 0x208208200000) 48) 0x3f000fc0fc0),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x69a69a6 48) 0x9a69a69a0fc0) 48) 0x0)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma no_root18_126 : nopt 8 root18_126 = false := by decide +kernel
def root18_127 : List Nat := [(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xf0c30c30 48) 0xc30c30c3f000) 48) 0xfff),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x30c30c3 48) 0xc30c30c0000) 48) 0xfff000),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x4104104 48) 0x104104100000) 48) 0x3ffff000000),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x8208208 48) 0x208208200fff) 48) 0xfc0000000000),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1041041 48) 0x4104104f000) 48) 0xfc003f00003f),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x8208208 48) 0x208208200000) 48) 0x3f000fc0fc0),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x69a69a6 48) 0x9a69a69a0fc0) 48) 0x0)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma no_root18_127 : nopt 8 root18_127 = false := by decide +kernel
def viable18 : List (List Nat) := [root18_119,root18_123,root18_125,root18_126,root18_127]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check18 : checkedBank 8 xs18 = true := by
  have hc : ((xs18.sublists.filter (rootAt 8)).all (fun l => viable18.contains l)) = true := by decide +kernel
  apply List.all_eq_true.mpr
  intro l hl
  have hm := List.contains_iff_mem.mp (List.all_eq_true.mp hc l hl)
  have no : viable18.all (fun l => !nopt 8 l) = true := by
    simp only [viable18,List.all_cons,List.all_nil, no_root18_119, no_root18_123, no_root18_125, no_root18_126, no_root18_127]
    rfl
  exact List.all_eq_true.mp no l hm
def support2047 : List Nat := [63,4032,258048,16515072,1056964608,67645734912,1090785345,2181570690,4363141380,8726282760,17452565520]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma close2047 (k : Nat) (hk : k ≤ 12) (t : Nat)
    (h : Min Z0 full36 target36 k t support2047.toFinset) : False := by
  let rows : List Nat := [32,32,32,32,32,32,30,30,30,30,30,30,5,5,5,5,5,5,0,0,0,0,0,0,8,8,8,8,8,8,11,11,11,11,11,11,6,6,6,6,6,6,20,20,20,20,20,20,23,23,23,23,23,23,21,21,21,21,21,21,32,32,32,32,35,33,2,3,9,18,35,33,2,3,9,18,35,33,2,3,9,18,35,33,2,3,9,18,35,33,2,3,9,18,35,33,2,3,9,18,35,33,2,3,9,18,35,33,2,3,9,18,35,33,2,3,9,18,35,33,2,3,9,18,35,35,35,35]
  apply localExcludes (n := 48330181485) (cap := 8) (rows := rows) (xs := xs18) hk
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) check18 h
def xs19 : List Nat := [(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x381c0e0 48) 0x70381c0e0000) 48) 0xff8000000),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xc060301 48) 0x80c06030003f) 48) 0xfff000000000),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x70381c0e 48) 0x70381c07fc0) 48) 0x0),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x10080402 48) 0x10080408000) 48) 0x1ffff80001ff),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xa0d06834 48) 0x1a0d0683003f) 48) 0xe00000000000),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x5028140 48) 0xa05028147fc0) 48) 0x3fe00),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x4a251289 48) 0x44a251280000) 48) 0x7fc0000)]
def root19_63 : List Nat := [(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x381c0e0 48) 0x70381c0e0000) 48) 0xff8000000),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xc060301 48) 0x80c06030003f) 48) 0xfff000000000),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x70381c0e 48) 0x70381c07fc0) 48) 0x0),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x10080402 48) 0x10080408000) 48) 0x1ffff80001ff),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xa0d06834 48) 0x1a0d0683003f) 48) 0xe00000000000),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x5028140 48) 0xa05028147fc0) 48) 0x3fe00)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma no_root19_63 : nopt 8 root19_63 = false := by decide +kernel
def root19_95 : List Nat := [(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x381c0e0 48) 0x70381c0e0000) 48) 0xff8000000),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xc060301 48) 0x80c06030003f) 48) 0xfff000000000),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x70381c0e 48) 0x70381c07fc0) 48) 0x0),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x10080402 48) 0x10080408000) 48) 0x1ffff80001ff),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xa0d06834 48) 0x1a0d0683003f) 48) 0xe00000000000),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x4a251289 48) 0x44a251280000) 48) 0x7fc0000)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma no_root19_95 : nopt 8 root19_95 = false := by decide +kernel
def root19_111 : List Nat := [(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x381c0e0 48) 0x70381c0e0000) 48) 0xff8000000),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xc060301 48) 0x80c06030003f) 48) 0xfff000000000),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x70381c0e 48) 0x70381c07fc0) 48) 0x0),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x10080402 48) 0x10080408000) 48) 0x1ffff80001ff),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x5028140 48) 0xa05028147fc0) 48) 0x3fe00),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x4a251289 48) 0x44a251280000) 48) 0x7fc0000)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma no_root19_111 : nopt 8 root19_111 = false := by decide +kernel
def root19_119 : List Nat := [(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x381c0e0 48) 0x70381c0e0000) 48) 0xff8000000),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xc060301 48) 0x80c06030003f) 48) 0xfff000000000),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x70381c0e 48) 0x70381c07fc0) 48) 0x0),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xa0d06834 48) 0x1a0d0683003f) 48) 0xe00000000000),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x5028140 48) 0xa05028147fc0) 48) 0x3fe00),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x4a251289 48) 0x44a251280000) 48) 0x7fc0000)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma no_root19_119 : nopt 8 root19_119 = false := by decide +kernel
def root19_127 : List Nat := [(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x381c0e0 48) 0x70381c0e0000) 48) 0xff8000000),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xc060301 48) 0x80c06030003f) 48) 0xfff000000000),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x70381c0e 48) 0x70381c07fc0) 48) 0x0),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x10080402 48) 0x10080408000) 48) 0x1ffff80001ff),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xa0d06834 48) 0x1a0d0683003f) 48) 0xe00000000000),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x5028140 48) 0xa05028147fc0) 48) 0x3fe00),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x4a251289 48) 0x44a251280000) 48) 0x7fc0000)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma no_root19_127 : nopt 8 root19_127 = false := by decide +kernel
def viable19 : List (List Nat) := [root19_63,root19_95,root19_111,root19_119,root19_127]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check19 : checkedBank 8 xs19 = true := by
  have hc : ((xs19.sublists.filter (rootAt 8)).all (fun l => viable19.contains l)) = true := by decide +kernel
  apply List.all_eq_true.mpr
  intro l hl
  have hm := List.contains_iff_mem.mp (List.all_eq_true.mp hc l hl)
  have no : viable19.all (fun l => !nopt 8 l) = true := by
    simp only [viable19,List.all_cons,List.all_nil, no_root19_63, no_root19_95, no_root19_111, no_root19_119, no_root19_127]
    rfl
  exact List.all_eq_true.mp no l hm
def support4079 : List Nat := [63,4032,258048,16515072,67645734912,1090785345,2181570690,4363141380,8726282760,17452565520,34905131040]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma close4079 (k : Nat) (hk : k ≤ 12) (t : Nat)
    (h : Min Z0 full36 target36 k t support4079.toFinset) : False := by
  let rows : List Nat := [26,26,26,26,26,26,26,26,26,25,25,25,25,25,25,25,25,25,27,27,27,27,27,27,27,27,27,32,32,32,32,32,32,32,32,32,8,8,8,8,8,8,8,8,8,10,10,10,10,10,10,10,10,10,1,1,1,1,1,1,1,1,1,26,28,34,31,33,7,9,2,4,3,28,34,31,33,7,9,2,4,3,28,34,31,33,7,9,2,4,3,28,34,31,33,7,9,2,4,3,28,34,31,33,7,9,2,4,3,28,34,31,33,7,9,2,4,3,28,34,31,33,7,9,2,4,3,28]
  apply localExcludes (n := 32715573150) (cap := 8) (rows := rows) (xs := xs19) hk
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) check19 h
def support4091 : List Nat := [63,4032,16515072,1056964608,67645734912,1090785345,2181570690,4363141380,8726282760,17452565520,34905131040]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma close4091 (k : Nat) (hk : k ≤ 12) (t : Nat)
    (h : Min Z0 full36 target36 k t support4091.toFinset) : False := by
  let rows : List Nat := [14,14,14,14,14,14,14,14,14,13,13,13,13,13,13,13,13,13,15,15,15,15,15,15,15,15,15,32,32,32,32,32,32,32,32,32,8,8,8,8,8,8,8,8,8,10,10,10,10,10,10,10,10,10,1,1,1,1,1,1,1,1,1,14,16,34,31,33,7,9,2,4,3,16,34,31,33,7,9,2,4,3,16,34,31,33,7,9,2,4,3,16,34,31,33,7,9,2,4,3,16,34,31,33,7,9,2,4,3,16,34,31,33,7,9,2,4,3,16,34,31,33,7,9,2,4,3,16]
  apply localExcludes (n := 32212379550) (cap := 8) (rows := rows) (xs := xs19) hk
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) check19 h
def xs20 : List Nat := [(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x183060 48) 0xc183060c0000) 48) 0x7f0000000),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x204081 48) 0x20408100001) 48) 0xfff800000000),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xc18306 48) 0xc18306000fe) 48) 0x0),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x408102 48) 0x4081020ff00) 48) 0x3fff01fc07f),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xff8f1e3c 48) 0x78f1e3c70001) 48) 0xfc0000000000)]
def root20_31 : List Nat := [(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x183060 48) 0xc183060c0000) 48) 0x7f0000000),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x204081 48) 0x20408100001) 48) 0xfff800000000),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xc18306 48) 0xc18306000fe) 48) 0x0),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x408102 48) 0x4081020ff00) 48) 0x3fff01fc07f),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xff8f1e3c 48) 0x78f1e3c70001) 48) 0xfc0000000000)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma no_root20_31 : nopt 8 root20_31 = false := by decide +kernel
def viable20 : List (List Nat) := [root20_31]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check20 : checkedBank 8 xs20 = true := by
  have hc : ((xs20.sublists.filter (rootAt 8)).all (fun l => viable20.contains l)) = true := by decide +kernel
  apply List.all_eq_true.mpr
  intro l hl
  have hm := List.contains_iff_mem.mp (List.all_eq_true.mp hc l hl)
  have no : viable20.all (fun l => !nopt 8 l) = true := by
    simp only [viable20,List.all_cons,List.all_nil, no_root20_31]
    rfl
  exact List.all_eq_true.mp no l hm
def support3563 : List Nat := [63,4032,16515072,67645734912,1090785345,2181570690,4363141380,17452565520,34905131040]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma close3563 (k : Nat) (hk : k ≤ 12) (t : Nat)
    (h : Min Z0 full36 target36 k t support3563.toFinset) : False := by
  let rows : List Nat := [12,12,12,12,12,12,12,15,15,15,15,15,15,15,24,24,24,24,24,24,24,27,27,27,27,27,27,27,30,30,30,30,30,30,30,6,6,6,6,6,6,6,10,10,10,10,10,10,10,21,21,21,21,21,21,21,12,12,12,12,12,12,12,12,16,28,34,33,9,18,22,16,28,34,33,9,18,22,16,28,34,33,9,18,22,16,28,34,33,9,18,22,16,28,34,33,9,18,22,16,28,34,33,9,18,22,16,28,34,33,9,18,22,16,28,34,33,9,18,22,16,16,16,16,16,16,16,16]
  apply localExcludes (n := 27269633600) (cap := 8) (rows := rows) (xs := xs20) hk
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) check20 h
def support3947 : List Nat := [63,4032,16515072,67645734912,1090785345,4363141380,8726282760,17452565520,34905131040]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma close3947 (k : Nat) (hk : k ≤ 12) (t : Nat)
    (h : Min Z0 full36 target36 k t support3947.toFinset) : False := by
  let rows : List Nat := [12,12,12,12,12,12,12,13,13,13,13,13,13,13,24,24,24,24,24,24,24,25,25,25,25,25,25,25,30,30,30,30,30,30,30,6,6,6,6,6,6,6,10,10,10,10,10,10,10,19,19,19,19,19,19,19,12,12,12,12,12,12,12,12,16,28,34,31,7,18,22,16,28,34,31,7,18,22,16,28,34,31,7,18,22,16,28,34,31,7,18,22,16,28,34,31,7,18,22,16,28,34,31,7,18,22,16,28,34,31,7,18,22,16,28,34,31,7,18,22,16,16,16,16,16,16,16,16]
  apply localExcludes (n := 20724921536) (cap := 8) (rows := rows) (xs := xs20) hk
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) check20 h
def xs21 : List Nat := [(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xe0e0e0e 48) 0xe0e0e0e0000) 48) 0xff000000),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x70707070 48) 0x707070700000) 48) 0xff00000000),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x80808080 48) 0x80808080ffff) 48) 0xff0000000000),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x10101010 48) 0x101010100000) 48) 0xff00ff0000ff),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x25252525 48) 0x25252525ff00) 48) 0x0),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xc8c8c8c8 48) 0xc8c8c8c80000) 48) 0xff0000)]
def root21_63 : List Nat := [(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xe0e0e0e 48) 0xe0e0e0e0000) 48) 0xff000000),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x70707070 48) 0x707070700000) 48) 0xff00000000),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x80808080 48) 0x80808080ffff) 48) 0xff0000000000),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x10101010 48) 0x101010100000) 48) 0xff00ff0000ff),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x25252525 48) 0x25252525ff00) 48) 0x0),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xc8c8c8c8 48) 0xc8c8c8c80000) 48) 0xff0000)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma no_root21_63 : nopt 9 root21_63 = false := by decide +kernel
def viable21 : List (List Nat) := [root21_63]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check21 : checkedBank 9 xs21 = true := by
  have hc : ((xs21.sublists.filter (rootAt 9)).all (fun l => viable21.contains l)) = true := by decide +kernel
  apply List.all_eq_true.mpr
  intro l hl
  have hm := List.contains_iff_mem.mp (List.all_eq_true.mp hc l hl)
  have no : viable21.all (fun l => !nopt 9 l) = true := by
    simp only [viable21,List.all_cons,List.all_nil, no_root21_63]
    rfl
  exact List.all_eq_true.mp no l hm
def support2027 : List Nat := [63,4032,16515072,67645734912,1090785345,2181570690,4363141380,8726282760,17452565520]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma close2027 (k : Nat) (hk : k ≤ 12) (t : Nat)
    (h : Min Z0 full36 target36 k t support2027.toFinset) : False := by
  let rows : List Nat := [26,26,26,26,26,26,26,26,29,29,29,29,29,29,29,29,27,27,27,27,27,27,27,27,32,32,32,32,32,32,32,32,5,5,5,5,5,5,5,5,8,8,8,8,8,8,8,8,11,11,11,11,11,11,11,11,10,10,10,10,10,10,10,10,28,35,34,33,2,4,3,9,28,35,34,33,2,4,3,9,28,35,34,33,2,4,3,9,28,35,34,33,2,4,3,9,28,35,34,33,2,4,3,9,28,35,34,33,2,4,3,9,28,35,34,33,2,4,3,9,28,35,34,33,2,4,3,9]
  apply localExcludes (n := 65431146300) (cap := 9) (rows := rows) (xs := xs21) hk
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) check21 h
def xs22 : List Nat := [(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x870e1c38 48) 0x70e1c3870000) 48) 0x7f0000000),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x183060c1 48) 0x83060c180001) 48) 0xfff800000000),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x60c18306 48) 0xc1830607ffe) 48) 0x0),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x81020408 48) 0x1020408180fe) 48) 0x3f80000007f),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xa142850 48) 0xa142850a7f00) 48) 0x1fc000),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x54a952a5 48) 0x4a952a540000) 48) 0xfe00000)]
def root22_63 : List Nat := [(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x870e1c38 48) 0x70e1c3870000) 48) 0x7f0000000),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x183060c1 48) 0x83060c180001) 48) 0xfff800000000),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x60c18306 48) 0xc1830607ffe) 48) 0x0),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x81020408 48) 0x1020408180fe) 48) 0x3f80000007f),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xa142850 48) 0xa142850a7f00) 48) 0x1fc000),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x54a952a5 48) 0x4a952a540000) 48) 0xfe00000)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma no_root22_63 : nopt 9 root22_63 = false := by decide +kernel
def viable22 : List (List Nat) := [root22_63]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check22 : checkedBank 9 xs22 = true := by
  have hc : ((xs22.sublists.filter (rootAt 9)).all (fun l => viable22.contains l)) = true := by decide +kernel
  apply List.all_eq_true.mpr
  intro l hl
  have hm := List.contains_iff_mem.mp (List.all_eq_true.mp hc l hl)
  have no : viable22.all (fun l => !nopt 9 l) = true := by
    simp only [viable22,List.all_cons,List.all_nil, no_root22_63]
    rfl
  exact List.all_eq_true.mp no l hm
def support3819 : List Nat := [63,4032,16515072,67645734912,1090785345,2181570690,8726282760,17452565520,34905131040]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma close3819 (k : Nat) (hk : k ≤ 12) (t : Nat)
    (h : Min Z0 full36 target36 k t support3819.toFinset) : False := by
  let rows : List Nat := [29,29,29,29,29,29,29,26,26,26,26,26,26,26,25,25,25,25,25,25,25,27,27,27,27,27,27,27,32,32,32,32,32,32,32,11,11,11,11,11,11,11,8,8,8,8,8,8,8,5,5,5,5,5,5,5,1,1,1,1,1,1,1,29,35,31,33,7,9,2,3,35,31,33,7,9,2,3,35,31,33,7,9,2,3,35,31,33,7,9,2,3,35,31,33,7,9,2,3,35,31,33,7,9,2,3,35,31,33,7,9,2,3,35,31,33,7,9,2,3,35,31,33,7,9,2,3,35]
  apply localExcludes (n := 50163878830) (cap := 9) (rows := rows) (xs := xs22) hk
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) check22 h
def xs23 : List Nat := [(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xff842108 48) 0x421084210000) 48) 0x7fff00000),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x18c631 48) 0x8c6318c60000) 48) 0x1ff800000000),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x6318c6 48) 0x318c6318007f) 48) 0xe00000000000),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x210842 48) 0x10842108ff80) 48) 0xf801f0001f),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x84210 48) 0x842108420003) 48) 0xe0003e0003e0),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x5294a5 48) 0x294a52940000) 48) 0x7c0007c00)]
def root23_63 : List Nat := [(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xff842108 48) 0x421084210000) 48) 0x7fff00000),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x18c631 48) 0x8c6318c60000) 48) 0x1ff800000000),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x6318c6 48) 0x318c6318007f) 48) 0xe00000000000),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x210842 48) 0x10842108ff80) 48) 0xf801f0001f),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x84210 48) 0x842108420003) 48) 0xe0003e0003e0),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x5294a5 48) 0x294a52940000) 48) 0x7c0007c00)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma no_root23_63 : nopt 9 root23_63 = false := by decide +kernel
def viable23 : List (List Nat) := [root23_63]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check23 : checkedBank 9 xs23 = true := by
  have hc : ((xs23.sublists.filter (rootAt 9)).all (fun l => viable23.contains l)) = true := by decide +kernel
  apply List.all_eq_true.mpr
  intro l hl
  have hm := List.contains_iff_mem.mp (List.all_eq_true.mp hc l hl)
  have no : viable23.all (fun l => !nopt 9 l) = true := by
    simp only [viable23,List.all_cons,List.all_nil, no_root23_63]
    rfl
  exact List.all_eq_true.mp no l hm
def support4011 : List Nat := [63,4032,16515072,67645734912,2181570690,4363141380,8726282760,17452565520,34905131040]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma close4011 (k : Nat) (hk : k ≤ 12) (t : Nat)
    (h : Min Z0 full36 target36 k t support4011.toFinset) : False := by
  let rows : List Nat := [26,26,26,26,26,29,29,29,29,29,27,27,27,27,27,24,24,24,24,24,20,20,20,20,20,23,23,23,23,23,21,21,21,21,21,32,32,32,32,32,30,30,30,30,30,5,5,5,5,5,0,0,0,0,0,26,26,26,26,26,26,26,26,26,18,35,33,2,3,18,35,33,2,3,18,35,33,2,3,18,35,33,2,3,18,35,33,2,3,18,35,33,2,3,18,35,33,2,3,18,35,33,2,3,18,35,33,2,3,18,35,33,2,3,18,35,33,2,3,18,18,18,18,18,18,18,18,18]
  apply localExcludes (n := 49085153325) (cap := 9) (rows := rows) (xs := xs23) hk
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) check23 h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pack_inj_mask (rows : List Nat) (m : Nat) (cover : ∀ i, m.testBit i = true → i ∈ rows)
    {x y : Nat} (hx : x &&& m = x) (hy : y &&& m = y) (eq : pack rows x = pack rows y) : x = y := by
  apply Nat.eq_of_testBit_eq
  intro i
  cases h : m.testBit i with
  | false =>
    have u := congrArg (fun z : Nat => z.testBit i) hx
    have v := congrArg (fun z : Nat => z.testBit i) hy
    simp [Nat.testBit_and, h] at u v
    exact u.trans v.symm
  | true =>
    obtain ⟨j,hj,hij⟩ := List.getElem_of_mem (cover i h)
    have z := congrArg (fun z : Nat => z.testBit j) eq
    simpa [pack_bit, List.getElem?_eq_getElem hj, hij] using z

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma packLive {m T : Nat} (rows : List Nat) (cover : ∀ i, m.testBit i = true → i ∈ rows)
    (pm : pack rows m = M2) (pt : pack rows T = M60)
    {k t : Nat} {S : Finset Nat} (h : Min Z0 m T k t S)
    (hb : ∀ x ∈ S, x &&& m = x) : live bopP uopP M60 k (S.image (pack rows)) := by
  obtain ⟨hl, hm⟩ := h
  induction hl with
  | stop => simp [live, pt]
  | @un k t a U tail ih =>
    let z := a ^^^ m
    have hu : Un m a (insert a U) (insert z U) := ⟨U, rfl, rfl⟩
    have ha := hb a (Finset.mem_insert_self _ _)
    have hz : z &&& m = z := by
      apply Nat.eq_of_testBit_eq; intro i
      have hh := congrArg (fun q : Nat => q.testBit i) ha
      simp only [z,Nat.testBit_and,Nat.testBit_xor] at hh ⊢
      cases h₁ : a.testBit i <;> cases h₂ : m.testBit i <;> simp_all
    have fresh := hu.fresh tail hm
    have freshP : pack rows z ∉ (insert a U).image (pack rows) := by
      intro hx
      obtain ⟨b,hb',e⟩ := Finset.mem_image.mp hx
      apply fresh; apply Or.inl; change z ∈ _; rw [← pack_inj_mask rows m cover (hb b hb') hz e]; exact hb'
    have sep0 : pack rows z ≠ 0 := by
      intro eq
      have e := pack_inj_mask rows m cover hz (x := z) (y := 0) (by simp) (eq.trans (pack_zero rows).symm)
      exact fresh (Or.inr (Or.inl e))
    have sep1 : pack rows z ≠ M2 := by
      intro eq
      have e := pack_inj_mask rows m cover hz (x := z) (y := m) (by simp) (eq.trans pm.symm)
      exact fresh (Or.inr (Or.inr e))
    have hop : pack rows z ∈ uopP (pack rows a) := by
      simp only [uopP, NT, ite_true, Finset.mem_filter, Finset.mem_singleton]
      exact ⟨by simp [z, pack_xor, pm, Nat.xor_comm], sep0,sep1⟩
    have next := ih (by
      intro v hv; rcases Finset.mem_insert.mp hv with rfl | hv
      · exact hz
      · exact hb _ (Finset.mem_insert_of_mem hv)) (hu.min tail hm).2
    exact Or.inr (Or.inr ⟨pack rows a, by simp,pack rows z,hop,freshP,U.image (pack rows),
      by simp, by simpa using next⟩)
  | @bi k t d a b U hab hal tail ih =>
    let z := op d a b
    have hu : Bi Z0 d a b (insert a (insert b U)) (insert z U) := ⟨hab,U,rfl,rfl,hal⟩
    have ha := hb a (Finset.mem_insert_self _ _)
    have hb' := hb b (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    have hz : z &&& m = z := by rw [and_op,ha,hb']
    have fresh := hu.fresh tail hm
    have freshP : pack rows z ∉ (insert a (insert b U)).image (pack rows) := by
      intro hx
      obtain ⟨v,hv,e⟩ := Finset.mem_image.mp hx
      apply fresh; apply Or.inl; change z ∈ _; rw [← pack_inj_mask rows m cover (hb v hv) hz e]; exact hv
    have sep0 : pack rows z ≠ 0 := by
      intro eq
      have e := pack_inj_mask rows m cover hz (x := z) (y := 0) (by simp) (eq.trans (pack_zero rows).symm)
      exact fresh (Or.inr (Or.inl e))
    have sep1 : pack rows z ≠ M2 := by
      intro eq
      have e := pack_inj_mask rows m cover hz (x := z) (y := m) (by simp) (eq.trans pm.symm)
      exact fresh (Or.inr (Or.inr e))
    have hop : pack rows z ∈ bopP (pack rows a) (pack rows b) := by
      simp only [bopP, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      refine ⟨?_,sep0,sep1⟩
      dsimp only [z]; rw [pack_op]; cases d <;> simp [op]
    have next := ih (by
      intro v hv; rcases Finset.mem_insert.mp hv with rfl | hv
      · exact hz
      · exact hb _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hv))) (hu.min tail hm).2
    exact Or.inr (Or.inl ⟨pack rows a,by simp, pack rows b,by simp,
      fun e => hab (pack_inj_mask rows m cover ha hb' e),pack rows z,hop,freshP,U.image (pack rows),
      by simp,by simpa using next⟩)
def separates (pairs : List (Nat × Nat)) (l : List Nat) := pairs.all (fun p =>
  l.any (fun w => w.testBit p.1 != w.testBit p.2))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma maskCases {m T cap q : Nat} (roots : List Nat) (pairs : List (Nat × Nat))
    (stock : ∀ x ∈ roots, x &&& m = x) (ht : T &&& m = T) (h0 : T ≠ 0) (h1 : T ≠ m)
    (vp : ∀ p ∈ pairs, m.testBit p.1 = m.testBit p.2 ∧ T.testBit p.1 ≠ T.testBit p.2)
    (hq : q ≤ cap) (h : Sol Z0 m T q (C m (roots.toFinset : Set Nat)))
    (close : ∀ l ∈ roots.sublists.filter (separates pairs), ∀ k ≤ cap, ∀ t,
      ¬ Min Z0 m T k t l.toFinset) : False := by
  classical
  let W : Set Nat := roots.toFinset
  have hex : ∃ q, Sol Z0 m T q (C m W) := ⟨q,h⟩
  obtain ⟨k,hk,t,S,hS,live⟩ := (Nat.find_spec hex).live
  have le : k ≤ cap := le_trans hk ((Nat.find_min' hex h).trans hq)
  have hc : C m (S : Set Nat) ⊆ C m W := by
    rintro x (hx | hx)
    · exact hS hx
    · exact Or.inr hx
  have hm : Min Z0 m T k t S :=
    ⟨live,fun q' hq' hs => Nat.find_min hex (lt_of_lt_of_le hq' hk) (hs.mono le_rfl hc)⟩
  have bounded : ∀ x ∈ S, x &&& m = x := by
    intro x hx
    rcases hS hx with a | b
    · exact stock x (List.mem_toFinset.mp a)
    · rcases b with rfl | b
      · simp
      · have eq : x = m := b
        simp [eq]
  obtain ⟨no0,no1⟩ := hm.proper ht h0 h1 bounded
  let l := roots.filter (fun x => decide (x ∈ S))
  have eq : l.toFinset = S := by
    ext x; change x ∈ (roots.filter _).toFinset ↔ _
    simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    refine ⟨And.right,fun hx => ⟨?_,hx⟩⟩
    rcases hS hx with a | b
    · exact List.mem_toFinset.mp a
    · rcases b with rfl | b
      · exact False.elim (no0 hx)
      · have eq : x = m := b
        exact False.elim (no1 (eq ▸ hx))
  have ok : (separates pairs) l = true := by
    apply List.all_eq_true.mpr
    intro p hp
    by_contra! hbad
    have same : ∀ w ∈ l, w.testBit p.1 = w.testBit p.2 := by
      simpa using hbad
    apply (vp p hp).2
    exact live.sol.agrees _ _ (vp p hp).1 (fun a ha => same a (List.mem_toFinset.mp (eq ▸ ha)))
  exact close l (List.mem_filter.mpr ⟨List.mem_sublists.mpr List.filter_sublist,ok⟩) k le t (eq ▸ hm)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma maskCover36 {m : Nat} (rows : List Nat) (mb : m < 2^36)
    (checked : ∀ i : Fin 36, m.testBit i.val = true → i.val ∈ rows) :
    ∀ i : Nat, m.testBit i = true → i ∈ rows := by
  intro i hi
  by_cases sm : i < 36
  · exact checked ⟨i,sm⟩ hi
  · have le : 2^36 ≤ 2^i := Nat.pow_le_pow_right (by decide) (by omega)
    simp [Nat.testBit_lt_two_pow (mb.trans_le le)] at hi
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma packedDirect {m T k t cap : Nat} {S : Finset Nat} (rows xs : List Nat)
    (mcover : ∀ i, m.testBit i = true → i ∈ rows)
    (pm : pack rows m = M2) (pt : pack rows T = M60)
    (bounded : ∀ x ∈ S, x &&& m = x) (hx : S.image (pack rows) = xs.toFinset)
    (nd : xs.Nodup) (no : nopt cap xs = false) (hk : k ≤ cap)
    (h : Min Z0 m T k t S) : False := by
  have hh := packLive rows mcover pm pt h bounded
  rw [hx] at hh
  have bigger : live bopP uopP M60 cap xs.toFinset := by
    clear no
    induction hk with
    | refl => exact hh
    | step _ ih => exact Or.inl ih
  have yes := nopt_complete cap xs nd bigger
  simp [no] at yes

def submask : Nat := 67612438462
def subtarget : Nat := 5066911010
def subroots : List Nat := [66571993088,3968,62,34896742432,4362092804,17448371216,2181046402,8724185608]
def subpairs : List (Nat × Nat) := [(17,16),(17,28),(17,35),(17,34),(17,31),(17,33),(17,7),(17,9),(17,2),(17,4),(17,3),(14,16),(14,28),(14,35),(14,34),(14,31),(14,33),(14,7),(14,9),(14,2),(14,4),(14,3),(13,16),(13,28),(13,35),(13,34),(13,31),(13,33),(13,7),(13,9),(13,2),(13,4),(13,3),(15,16),(15,28),(15,35),(15,34),(15,31),(15,33),(15,7),(15,9),(15,2),(15,4),(15,3),(29,16),(29,28),(29,35),(29,34),(29,31),(29,33),(29,7),(29,9),(29,2),(29,4),(29,3),(26,16),(26,28),(26,35),(26,34),(26,31),(26,33),(26,7),(26,9),(26,2),(26,4),(26,3),(25,16),(25,28),(25,35),(25,34),(25,31),(25,33),(25,7),(25,9),(25,2),(25,4),(25,3),(27,16),(27,28),(27,35),(27,34),(27,31),(27,33),(27,7),(27,9),(27,2),(27,4),(27,3),(32,16),(32,28),(32,35),(32,34),(32,31),(32,33),(32,7),(32,9),(32,2),(32,4),(32,3),(11,16),(11,28),(11,35),(11,34),(11,31),(11,33),(11,7),(11,9),(11,2),(11,4),(11,3),(8,16),(8,28),(8,35),(8,34),(8,31),(8,33),(8,7),(8,9),(8,2),(8,4),(8,3),(10,16),(10,28),(10,35),(10,34),(10,31),(10,33),(10,7),(10,9),(10,2),(10,4),(10,3),(5,16),(5,28),(5,35),(5,34),(5,31),(5,33),(5,7),(5,9),(5,2),(5,4),(5,3),(1,16),(1,28),(1,35),(1,34),(1,31),(1,33),(1,7),(1,9),(1,2),(1,4),(1,3)]
def substock508 : List Nat := [66571993088,3968,62,34896742432,4362092804,17448371216,2181046402]
def xs25 : List Nat := [(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xe0e0e0e 48) 0xe0e0e0e0000) 48) 0xff000000),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x70707070 48) 0x707070700000) 48) 0xff00000000),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x80808080 48) 0x80808080ffff) 48) 0xff0000000000),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x10101010 48) 0x101010100000) 48) 0xff00ff0000ff),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x2020202 48) 0x202020200ff) 48) 0xff0000ff00),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x25252525 48) 0x25252525ff00) 48) 0x0)]
def root25_63 : List Nat := [(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xe0e0e0e 48) 0xe0e0e0e0000) 48) 0xff000000),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x70707070 48) 0x707070700000) 48) 0xff00000000),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x80808080 48) 0x80808080ffff) 48) 0xff0000000000),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x10101010 48) 0x101010100000) 48) 0xff00ff0000ff),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x2020202 48) 0x202020200ff) 48) 0xff0000ff00),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x25252525 48) 0x25252525ff00) 48) 0x0)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma no_root25_63 : nopt 9 root25_63 = false := by decide +kernel
def viable25 : List (List Nat) := [root25_63]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check25 : checkedBank 9 xs25 = true := by
  have hc : ((xs25.sublists.filter (rootAt 9)).all (fun l => viable25.contains l)) = true := by decide +kernel
  apply List.all_eq_true.mpr
  intro l hl
  have hm := List.contains_iff_mem.mp (List.all_eq_true.mp hc l hl)
  have no : viable25.all (fun l => !nopt 9 l) = true := by
    simp only [viable25,List.all_cons,List.all_nil, no_root25_63]
    rfl
  exact List.all_eq_true.mp no l hm
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma subclose508 (k : Nat) (hk : k ≤ 10) (t : Nat)
    (h : Min Z0 submask subtarget k t substock508.toFinset) : False := by
  let rows : List Nat := [17,17,17,17,17,17,17,17,14,14,14,14,14,14,14,14,15,15,15,15,15,15,15,15,5,5,5,5,5,5,5,5,32,32,32,32,32,32,32,32,11,11,11,11,11,11,11,11,8,8,8,8,8,8,8,8,10,10,10,10,10,10,10,10,16,2,4,3,35,34,33,9,16,2,4,3,35,34,33,9,16,2,4,3,35,34,33,9,16,2,4,3,35,34,33,9,16,2,4,3,35,34,33,9,16,2,4,3,35,34,33,9,16,2,4,3,35,34,33,9,16,2,4,3,35,34,33,9]
  apply localExcludes (n := 64424759100) (cap := 9) (rows := rows) (xs := xs25) hk
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) check25 h
def substock764 : List Nat := [66571993088,3968,62,34896742432,4362092804,17448371216,8724185608]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma subclose764 (k : Nat) (hk : k ≤ 10) (t : Nat)
    (h : Min Z0 submask subtarget k t substock764.toFinset) : False := by
  let rows : List Nat := [14,14,14,14,14,14,14,13,13,13,13,13,13,13,26,26,26,26,26,26,26,25,25,25,25,25,25,25,32,32,32,32,32,32,32,8,8,8,8,8,8,8,10,10,10,10,10,10,10,1,1,1,1,1,1,1,14,14,14,14,14,14,14,14,16,28,34,31,7,2,4,16,28,34,31,7,2,4,16,28,34,31,7,2,4,16,28,34,31,7,2,4,16,28,34,31,7,2,4,16,28,34,31,7,2,4,16,28,34,31,7,2,4,16,28,34,31,7,2,4,16,16,16,16,16,16,16,16]
  apply localExcludes (n := 23991510422) (cap := 8) (rows := rows) (xs := xs20) hk
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) check20 h
def substock892 : List Nat := [66571993088,3968,62,34896742432,4362092804,2181046402,8724185608]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma subclose892 (k : Nat) (hk : k ≤ 10) (t : Nat)
    (h : Min Z0 submask subtarget k t substock892.toFinset) : False := by
  let rows : List Nat := [14,14,14,14,14,14,14,13,13,13,13,13,13,13,15,15,15,15,15,15,15,26,26,26,26,26,26,26,25,25,25,25,25,25,25,27,27,27,27,27,27,27,8,8,8,8,8,8,8,10,10,10,10,10,10,10,1,1,1,1,1,1,1,14,16,28,7,9,2,4,3,16,28,7,9,2,4,3,16,28,7,9,2,4,3,16,28,7,9,2,4,3,16,28,7,9,2,4,3,16,28,7,9,2,4,3,16,28,7,9,2,4,3,16,28,7,9,2,4,3,16,28,7,9,2,4,3,16]
  apply localExcludes (n := 503441310) (cap := 8) (rows := rows) (xs := xs15) hk
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) check15 h
def substock956 : List Nat := [66571993088,3968,62,34896742432,17448371216,2181046402,8724185608]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma subclose956 (k : Nat) (hk : k ≤ 10) (t : Nat)
    (h : Min Z0 submask subtarget k t substock956.toFinset) : False := by
  let rows : List Nat := [17,17,17,17,17,17,17,17,14,14,14,14,14,14,14,14,15,15,15,15,15,15,15,15,5,5,5,5,5,5,5,5,32,32,32,32,32,32,32,32,11,11,11,11,11,11,11,11,8,8,8,8,8,8,8,8,10,10,10,10,10,10,10,10,16,2,4,3,35,34,33,9,16,2,4,3,35,34,33,9,16,2,4,3,35,34,33,9,16,2,4,3,35,34,33,9,16,2,4,3,35,34,33,9,16,2,4,3,35,34,33,9,16,2,4,3,35,34,33,9,16,2,4,3,35,34,33,9]
  apply localExcludes (n := 64424759100) (cap := 9) (rows := rows) (xs := xs21) hk
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) check21 h
def substock988 : List Nat := [66571993088,3968,62,4362092804,17448371216,2181046402,8724185608]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma subclose988 (k : Nat) (hk : k ≤ 10) (t : Nat)
    (h : Min Z0 submask subtarget k t substock988.toFinset) : False := by
  let rows : List Nat := [14,14,14,14,14,14,14,14,17,17,17,17,17,17,17,17,15,15,15,15,15,15,15,15,32,32,32,32,32,32,32,32,5,5,5,5,5,5,5,5,8,8,8,8,8,8,8,8,11,11,11,11,11,11,11,11,10,10,10,10,10,10,10,10,16,35,34,33,2,4,3,9,16,35,34,33,2,4,3,9,16,35,34,33,2,4,3,9,16,35,34,33,2,4,3,9,16,35,34,33,2,4,3,9,16,35,34,33,2,4,3,9,16,35,34,33,2,4,3,9,16,35,34,33,2,4,3,9]
  apply localExcludes (n := 64424759100) (cap := 9) (rows := rows) (xs := xs21) hk
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) check21 h
def substock1020 : List Nat := [66571993088,3968,62,34896742432,4362092804,17448371216,2181046402,8724185608]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ruleOutParts {k : Nat} (w : List Nat) (parts : List (List (List Nat)))
    (target : (w == [M60]) = false) (split : kidsL (k+1) w = parts.flatten)
    (rejected : parts.all (fun block => block.all (fun child => !nopt (k+1) child)) = true) :
    nopt (k+2) w = false := by
  change stepF (k+1) (nopt (k+1)) w = false
  rw [stepF_eq, target, Bool.false_or, split]
  cases h : parts.flatten.any (nopt (k+1)) with
  | false => rfl
  | true =>
    obtain ⟨c, hc, hgood⟩ := List.any_eq_true.mp h
    obtain ⟨l, hl, hmem⟩ := List.mem_flatten.mp hc
    have denied := List.all_eq_true.mp (List.all_eq_true.mp rejected l hl) c hmem
    simp [hgood] at denied

def root24_255 : List Nat := [(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x3c0e0888 48) 0xbc911220000) 48) 0x7c00000),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xc0301030 48) 0xf01202400000) 48) 0x7ff8000000),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1c0e741 48) 0x42044080000) 48) 0xff8000000000),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x4000080 48) 0x840100201ff) 48) 0x78038001803),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x402101 48) 0x4004008fe00) 48) 0x1c7c0600c),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xa83424e 48) 0x84a8950000) 48) 0x7e00000000),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x50141810 48) 0x510300600000) 48) 0xf80000038070),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xa1288420 48) 0xa23807000000) 48) 0x3c0780)]
def children_root24_255 := kidsL 9 root24_255
def block_root24_255_0 := ((children_root24_255).drop 0).take 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma denied_block_root24_255_0 : block_root24_255_0.all (fun c => !nopt 9 c) = true := by decide +kernel
def block_root24_255_3 := ((children_root24_255).drop 3).take 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma denied_block_root24_255_3 : block_root24_255_3.all (fun c => !nopt 9 c) = true := by decide +kernel
def block_root24_255_6 := ((children_root24_255).drop 6).take 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma denied_block_root24_255_6 : block_root24_255_6.all (fun c => !nopt 9 c) = true := by decide +kernel
def block_root24_255_9 := ((children_root24_255).drop 9).take 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma denied_block_root24_255_9 : block_root24_255_9.all (fun c => !nopt 9 c) = true := by decide +kernel
def block_root24_255_12 := ((children_root24_255).drop 12).take 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma denied_block_root24_255_12 : block_root24_255_12.all (fun c => !nopt 9 c) = true := by decide +kernel
def block_root24_255_15 := ((children_root24_255).drop 15).take 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma denied_block_root24_255_15 : block_root24_255_15.all (fun c => !nopt 9 c) = true := by decide +kernel
def block_root24_255_18 := ((children_root24_255).drop 18).take 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma denied_block_root24_255_18 : block_root24_255_18.all (fun c => !nopt 9 c) = true := by decide +kernel
def block_root24_255_21 := ((children_root24_255).drop 21).take 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma denied_block_root24_255_21 : block_root24_255_21.all (fun c => !nopt 9 c) = true := by decide +kernel
def block_root24_255_24 := ((children_root24_255).drop 24).take 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma denied_block_root24_255_24 : block_root24_255_24.all (fun c => !nopt 9 c) = true := by decide +kernel
def block_root24_255_27 := ((children_root24_255).drop 27).take 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma denied_block_root24_255_27 : block_root24_255_27.all (fun c => !nopt 9 c) = true := by decide +kernel
def block_root24_255_30 := ((children_root24_255).drop 30).take 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma denied_block_root24_255_30 : block_root24_255_30.all (fun c => !nopt 9 c) = true := by decide +kernel
def block_root24_255_33 := ((children_root24_255).drop 33).take 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma denied_block_root24_255_33 : block_root24_255_33.all (fun c => !nopt 9 c) = true := by decide +kernel
def block_root24_255_36 := ((children_root24_255).drop 36).take 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma denied_block_root24_255_36 : block_root24_255_36.all (fun c => !nopt 9 c) = true := by decide +kernel
def block_root24_255_39 := ((children_root24_255).drop 39).take 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma denied_block_root24_255_39 : block_root24_255_39.all (fun c => !nopt 9 c) = true := by decide +kernel
def block_root24_255_42 := ((children_root24_255).drop 42).take 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma denied_block_root24_255_42 : block_root24_255_42.all (fun c => !nopt 9 c) = true := by decide +kernel
def block_root24_255_45 := ((children_root24_255).drop 45).take 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma denied_block_root24_255_45 : block_root24_255_45.all (fun c => !nopt 9 c) = true := by decide +kernel
def block_root24_255_48 := ((children_root24_255).drop 48).take 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma denied_block_root24_255_48 : block_root24_255_48.all (fun c => !nopt 9 c) = true := by decide +kernel
def block_root24_255_51 := ((children_root24_255).drop 51).take 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma denied_block_root24_255_51 : block_root24_255_51.all (fun c => !nopt 9 c) = true := by decide +kernel
def block_root24_255_54 := ((children_root24_255).drop 54).take 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma denied_block_root24_255_54 : block_root24_255_54.all (fun c => !nopt 9 c) = true := by decide +kernel
def block_root24_255_57 := ((children_root24_255).drop 57).take 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma denied_block_root24_255_57 : block_root24_255_57.all (fun c => !nopt 9 c) = true := by decide +kernel
def block_root24_255_60 := ((children_root24_255).drop 60).take 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma denied_block_root24_255_60 : block_root24_255_60.all (fun c => !nopt 9 c) = true := by decide +kernel
def block_root24_255_63 := ((children_root24_255).drop 63).take 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma denied_block_root24_255_63 : block_root24_255_63.all (fun c => !nopt 9 c) = true := by decide +kernel
def block_root24_255_66 := ((children_root24_255).drop 66).take 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma denied_block_root24_255_66 : block_root24_255_66.all (fun c => !nopt 9 c) = true := by decide +kernel
def block_root24_255_69 := ((children_root24_255).drop 69).take 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma denied_block_root24_255_69 : block_root24_255_69.all (fun c => !nopt 9 c) = true := by decide +kernel
def block_root24_255_72 := ((children_root24_255).drop 72).take 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma denied_block_root24_255_72 : block_root24_255_72.all (fun c => !nopt 9 c) = true := by decide +kernel
def block_root24_255_75 := ((children_root24_255).drop 75).take 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma denied_block_root24_255_75 : block_root24_255_75.all (fun c => !nopt 9 c) = true := by decide +kernel
def block_root24_255_78 := ((children_root24_255).drop 78).take 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma denied_block_root24_255_78 : block_root24_255_78.all (fun c => !nopt 9 c) = true := by decide +kernel
def block_root24_255_81 := ((children_root24_255).drop 81).take 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma denied_block_root24_255_81 : block_root24_255_81.all (fun c => !nopt 9 c) = true := by decide +kernel
def block_root24_255_84 := ((children_root24_255).drop 84).take 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma denied_block_root24_255_84 : block_root24_255_84.all (fun c => !nopt 9 c) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma no_root24_255 : nopt 10 root24_255 = false := by
  apply ruleOutParts (k := 8) root24_255 [block_root24_255_0, block_root24_255_3, block_root24_255_6, block_root24_255_9, block_root24_255_12, block_root24_255_15, block_root24_255_18, block_root24_255_21, block_root24_255_24, block_root24_255_27, block_root24_255_30, block_root24_255_33, block_root24_255_36, block_root24_255_39, block_root24_255_42, block_root24_255_45, block_root24_255_48, block_root24_255_51, block_root24_255_54, block_root24_255_57, block_root24_255_60, block_root24_255_63, block_root24_255_66, block_root24_255_69, block_root24_255_72, block_root24_255_75, block_root24_255_78, block_root24_255_81, block_root24_255_84] (by decide +kernel) (by decide +kernel)
  simp only [List.all_cons, List.all_nil, denied_block_root24_255_0, denied_block_root24_255_3, denied_block_root24_255_6, denied_block_root24_255_9, denied_block_root24_255_12, denied_block_root24_255_15, denied_block_root24_255_18, denied_block_root24_255_21, denied_block_root24_255_24, denied_block_root24_255_27, denied_block_root24_255_30, denied_block_root24_255_33, denied_block_root24_255_36, denied_block_root24_255_39, denied_block_root24_255_42, denied_block_root24_255_45, denied_block_root24_255_48, denied_block_root24_255_51, denied_block_root24_255_54, denied_block_root24_255_57, denied_block_root24_255_60, denied_block_root24_255_63, denied_block_root24_255_66, denied_block_root24_255_69, denied_block_root24_255_72, denied_block_root24_255_75, denied_block_root24_255_78, denied_block_root24_255_81, denied_block_root24_255_84]
  rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma subclose1020 (k : Nat) (hk : k ≤ 10) (t : Nat)
    (h : Min Z0 submask subtarget k t substock1020.toFinset) : False := by
  let rows : List Nat := [17,17,14,14,13,13,13,15,15,15,15,29,29,26,26,25,25,25,27,27,27,27,32,32,32,32,32,11,11,11,8,8,8,10,10,10,10,10,10,5,5,5,5,1,1,1,1,1,17,17,17,17,17,17,17,17,17,14,14,14,14,14,14,14,16,35,16,2,16,31,7,16,33,9,3,28,35,28,2,28,31,7,28,33,9,3,35,34,31,33,2,35,7,9,7,9,2,16,28,34,7,9,4,35,2,4,3,31,7,2,4,3,28,34,31,33,7,9,2,4,3,28,35,34,31,33,7,9]
  exact packedDirect rows root24_255 (maskCover36 rows (by decide +kernel) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) no_root24_255 hk h
def subtested : List (List Nat) := [substock508,substock764,substock892,substock956,substock988,substock1020]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma subexclude (q : Nat) (hq : q ≤ 10) (hs : Sol Z0 submask subtarget q (C submask (subroots.toFinset : Set Nat))) : False := by
  apply maskCases subroots subpairs (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hq hs
  intro l hl k hk t hm
  have hc : (subroots.sublists.filter (separates subpairs)).all (fun l => subtested.contains l) = true := by decide +kernel
  have mem := List.contains_iff_mem.mp (List.all_eq_true.mp hc l hl)
  simp only [subtested, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl
  · exact subclose508 k hk t hm
  · exact subclose764 k hk t hm
  · exact subclose892 k hk t hm
  · exact subclose956 k hk t hm
  · exact subclose988 k hk t hm
  · exact subclose1020 k hk t hm
def support4075 : List Nat := [63,4032,16515072,67645734912,1090785345,2181570690,4363141380,8726282760,17452565520,34905131040]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma close4075 (k : Nat) (hk : k ≤ 12) (t : Nat)
    (h : Min Z0 full36 target36 k t support4075.toFinset) : False := by
  obtain ⟨q,hq,hs⟩ := h.const (n := submask) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hc : (support4075.toFinset.filter (Cst submask)).card = 2 := by decide +kernel
  apply subexclude q (by omega)
  apply hs.mono le_rfl
  rintro x (⟨a,ha,rfl⟩ | hcon)
  · have maps : ∀ a ∈ support4075.toFinset, a &&& submask = 0 ∨ a &&& submask ∈ subroots := by decide +kernel
    rcases maps a ha with eq | hm
    · exact Or.inr (Or.inl eq)
    · exact Or.inl (List.mem_toFinset.mpr hm)
  · exact Or.inr hcon
def tested : List (List Nat) := [support3071,support3583,support3839,support3967,support4031,support4087,support4093,support4094,support2039,support2045,support2046,support3055,support3063,support3067,support3069,support3070,support3551,support3567,support3575,support3579,support3581,support3582,support3807,support3823,support3831,support3835,support3837,support3838,support3935,support3951,support3959,support3963,support3965,support3966,support3999,support4015,support4023,support4027,support4029,support4030,support3039,support4063,support2015,support3051,support4095,support2031,support2043,support2047,support4079,support4091,support3563,support3947,support2027,support3819,support4011,support4075]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma allCases : (roots36.sublists.filter rootsOK).all (fun l => tested.contains l) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem excludes (q : Nat) (hq : q ≤ 12) : ¬ Sol Z0 full36 target36 q (C full36 (roots36.toFinset : Set Nat)) := by
  intro hs
  apply rootCases hq hs
  intro l hl k hk t hm
  have mem := List.contains_iff_mem.mp (List.all_eq_true.mp allCases l hl)
  simp only [tested, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact close3071 k hk t hm
  · exact close3583 k hk t hm
  · exact close3839 k hk t hm
  · exact close3967 k hk t hm
  · exact close4031 k hk t hm
  · exact close4087 k hk t hm
  · exact close4093 k hk t hm
  · exact close4094 k hk t hm
  · exact close2039 k hk t hm
  · exact close2045 k hk t hm
  · exact close2046 k hk t hm
  · exact close3055 k hk t hm
  · exact close3063 k hk t hm
  · exact close3067 k hk t hm
  · exact close3069 k hk t hm
  · exact close3070 k hk t hm
  · exact close3551 k hk t hm
  · exact close3567 k hk t hm
  · exact close3575 k hk t hm
  · exact close3579 k hk t hm
  · exact close3581 k hk t hm
  · exact close3582 k hk t hm
  · exact close3807 k hk t hm
  · exact close3823 k hk t hm
  · exact close3831 k hk t hm
  · exact close3835 k hk t hm
  · exact close3837 k hk t hm
  · exact close3838 k hk t hm
  · exact close3935 k hk t hm
  · exact close3951 k hk t hm
  · exact close3959 k hk t hm
  · exact close3963 k hk t hm
  · exact close3965 k hk t hm
  · exact close3966 k hk t hm
  · exact close3999 k hk t hm
  · exact close4015 k hk t hm
  · exact close4023 k hk t hm
  · exact close4027 k hk t hm
  · exact close4029 k hk t hm
  · exact close4030 k hk t hm
  · exact close3039 k hk t hm
  · exact close4063 k hk t hm
  · exact close2015 k hk t hm
  · exact close3051 k hk t hm
  · exact close4095 k hk t hm
  · exact close2031 k hk t hm
  · exact close2043 k hk t hm
  · exact close2047 k hk t hm
  · exact close4079 k hk t hm
  · exact close4091 k hk t hm
  · exact close3563 k hk t hm
  · exact close3947 k hk t hm
  · exact close2027 k hk t hm
  · exact close3819 k hk t hm
  · exact close4011 k hk t hm
  · exact close4075 k hk t hm
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lower (D : Circuit) (fan : FanInTwo D)
    (rep : Represents (fun i j : Fin 6 => target36.testBit (6*i.val+j.val)) D) : 13 ≤ D.size := by
  by_contra! h
  exact excludes D.size (by omega) (circuitSol D fan rep)
end Projection124797

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
namespace Value124797
def witness : Circuit := ⟨[⟨.or, [7, 9]⟩, ⟨.or, [5, 10]⟩, ⟨.or, [1, 6]⟩, ⟨.or, [8, 14]⟩, ⟨.or, [8, 9]⟩, ⟨.or, [3, 12]⟩, ⟨.and, [14, 17]⟩, ⟨.or, [13, 18]⟩, ⟨.and, [0, 16]⟩, ⟨.or, [19, 20]⟩, ⟨.and, [13, 15]⟩, ⟨.not, [21]⟩, ⟨.or, [22, 23]⟩], 24⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem upper : FanInTwo witness ∧ NestedCover.ReadsBack 12 witness ∧
    PEqualNP.NotBracket.notCount witness ≤ 1 ∧ witness.size = 13 ∧
    PEqualNP.Represents.Represents (fun i j : Fin 6 => (6169492835 : Nat).testBit (6*i.val+j.val)) witness := by
  refine ⟨?_, ?_, by decide, by decide, ?_⟩
  · simp [witness, FanInTwo]
  · unfold NestedCover.ReadsBack
    decide +kernel
  · unfold PEqualNP.Represents.Represents
    decide +kernel
end Value124797

end PEqualNP.Outside.V_meta_125182__k13_aux

open PEqualNP.Outside.V_meta_125182__k13_aux

namespace PEqualNP.Outside.V_meta_125182__k13

theorem priorBoundAtAllNotCounts : ((∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  PEqualNP.NotBracket.notCount C ≤ 1 ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 6169492835 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  True →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 6169492835 (6 * i.val + j.val)) C →
  13 ≤ C.size)) := by
  obtain ⟨hf, hb, hn, hs, hr⟩ := Value124797.upper
  exact ⟨⟨Value124797.witness, hf, hb, hn, hs.le, hr⟩,
    fun D hD _ _ hrep => Projection124797.lower D hD hrep⟩
end PEqualNP.Outside.V_meta_125182__k13

theorem PEqualNP.Outside.V_meta_125182__k13 : ((∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 6169492835 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 6169492835 (6 * i.val + j.val)) C →
  13 ≤ C.size)) := by
  constructor
  · obtain ⟨C, hf, hb, _, hs, hr⟩ := PEqualNP.Outside.V_meta_125182__k13.priorBoundAtAllNotCounts.1
    exact ⟨C, hf, hb, hs, hr⟩
  · intro C hf hb hr
    exact PEqualNP.Outside.V_meta_125182__k13.priorBoundAtAllNotCounts.2 C hf hb trivial hr
