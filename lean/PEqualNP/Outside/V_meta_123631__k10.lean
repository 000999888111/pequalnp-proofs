import Mathlib.Tactic.IntervalCases
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_123631__k10_aux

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
def M60 : ℕ := 9223372036854775807
def P60 : ℕ := 9223372036854775808
def M2 : ℕ := 0x3fffffffffffffffffffffffffffffff
def NGOAL : ℕ := 0x3fffffffffffffff8000000000000000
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

def rows2P : List (Fin 5 × Fin 5) :=
  [(0, 1), (0, 1), (0, 1), (0, 1), (0, 1), (0, 1), (0, 1), (0, 1), (0, 1), (0, 1), (1, 1), (1, 1),
   (1, 1), (1, 2), (1, 2), (1, 2), (1, 2), (1, 2), (1, 2), (2, 1), (2, 1), (2, 1), (2, 1), (2, 2),
   (2, 2), (2, 2), (2, 2), (2, 2), (2, 2), (3, 0), (3, 0), (3, 0), (3, 0), (3, 0), (3, 0), (3, 0),
   (3, 0), (3, 0), (3, 0), (3, 1), (3, 1), (3, 1), (3, 2), (3, 2), (3, 2), (3, 2), (3, 2), (3, 2),
   (4, 0), (4, 0), (4, 0), (4, 0), (4, 0), (4, 0), (4, 0), (4, 3), (4, 3), (4, 3), (4, 3), (4, 3),
   (4, 3), (4, 3), (4, 3), (0, 0), (0, 2), (0, 3), (0, 4), (1, 4), (3, 3), (3, 4), (4, 1), (4, 2),
   (4, 4), (1, 3), (4, 1), (4, 4), (0, 0), (0, 2), (0, 3), (1, 3), (1, 4), (4, 4), (1, 4), (2, 3),
   (4, 1), (4, 4), (0, 0), (0, 2), (0, 3), (2, 0), (2, 4), (4, 2), (0, 0), (0, 3), (0, 4), (1, 0),
   (1, 3), (2, 0), (2, 3), (2, 4), (3, 3), (3, 4), (3, 3), (3, 4), (4, 1), (0, 2), (0, 3), (1, 0),
   (3, 3), (3, 4), (4, 2), (0, 0), (0, 2), (0, 4), (1, 0), (4, 1), (4, 2), (4, 4), (0, 2), (0, 3),
   (0, 4), (2, 3), (3, 3), (4, 1), (4, 2), (4, 4)]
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

def INP2P : List ℕ := [0x4080180058208000000000007fc00, 0x4880292401000807f007fe0000000, 0x1c3860071c0700780000000000003ff, 0x200000e06080000000000001ff80000, 0x40030f0000000300000ffffe0000000, 0x68014552108c2127f80000000000000, 0x8080100001004400000038000781fff, 0x10514200088020810000fc001f87e000, 0x212220a84427092c0000000000000000, 0x3838410008320dc07fff000000000000]
def okRoot (l : List ℕ) : Bool :=
  !l.isEmpty && Nat.ble l.length (9 + 1) &&
    Nat.beq (ncuts (NT && !Nat.beq l.length (9 + 1)) l) M60 &&
    (if NT && Nat.beq l.length 9 then disjPair l else true)
def ROOTS : List (List ℕ) := INP2P.sublists.filter okRoot

lemma hX2P_len : X2P.length = 2 * P := by decide +kernel
lemma hX2P_wlen : ∀ w ∈ X2P, w.length = 10 := by decide +kernel
lemma hINP2P_nd : INP2P.Nodup := by decide +kernel
lemma hINP2P_cov : (List.range 10).all (fun i =>
    let x := beh X2P i
    Nat.beq x 0 || Nat.beq x M2 || INP2P.contains x) = true := by decide +kernel
lemma hGOAL_eq : enc (rows2P.map (fun p => (9672898 : ℕ).testBit (5 * p.1.val + p.2.val))) = M60 := by decide +kernel

namespace Certificate

private def field (blob width i : ℕ) : ℕ := (blob >>> (width * i)) &&& ((2 ^ width) - 1)

private def count : ℕ → ℕ
  | 25 => 2
  | 35 => 4
  | 37 => 38
  | 47 => 40
  | 48 => 2
  | 49 => 197
  | 59 => 290
  | 60 => 33
  | 61 => 572
  | 70 => 6
  | 71 => 830
  | 72 => 144
  | 73 => 700
  | 82 => 14
  | 83 => 1040
  | 84 => 161
  | 85 => 335
  | 94 => 19
  | 95 => 374
  | 96 => 33
  | 97 => 48
  | 106 => 5
  | 107 => 26
  | 108 => 1
  | 109 => 1
  | _ => 0

private def offsets : ℕ → ℕ
  | 25 => 0x20010008004002001000800400200100080040020010004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400000000000000000000000000000000000000000000000000000000000000000000000
  | 35 => 0x400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004001800c0060030018008004002001000800400200080040020010008004002001000800400200100080040020010000000000000
  | 37 => 0x260128090048023011808c04002000f807c03c01e00f007803a01d00e807403801c00e007003401800b805c02c01600b005802c016009804801e00e006803401800b005802c01600a004802400e007003801c00c005002801400a005002801400a0040020004002000
  | 47 => 0x28014009c04c0250120090042021010808003e01c00d806c03601b00c006003001400a004c0240110088044020010008003c01e00f007803c01e00e006803001800b005802801400a005002801200900480200100060020010006003001800c0060030010008000000
  | 48 => 0x20010008004002001000400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800000000000000000000000000000000000
  | 49 => 0xc506103081820bb05c02d81680ab05282881440a004f826c130091046822810e08303e81e40f207803a01bc0dc06703201840bc05a02c81540a204f0260124090045022010c07a03901c00d805c02b01500a004e02200f006c03401700a003801a00b0028010006000
  | 59 => 0x12208d846422611008584142000fa07983c01d40e307083781b60d906803341900c306082f816e0b405782a814c0a104b824411608604182040fe07a03781ac0cc06102d01580a204d025012408804001e80dc06802e014808803e01c00a804401a00d004801c006000
  | 60 => 0x21010008004001f00f807c03c01d00e807403a01d00d806803401900c806402e01700b005802a01400a004c026012008004001e00e007003801c00e006003001400800400200100080040020010007003801c00a005001000800200100080040020010008000000000
  | 61 => 0x23c11788a044421b10a88303f41f30f407843b21d10e086e03641a90c9063430a17a0b905ac2c615b0ab854c29c14209a84b824011808984302020f907883801a40cd06302d81660ac055026811608403e81dc0e606f032816c09e04601c00b404c02000d803c00a000
  | 70 => 0x6003001800c006003001800c006003001800c005002801400a005002801400a005002801400a005002801400a005002001000800400200100080040020010008004002000c006003001800c0040020010008004002000800400000000000000000000000000000000
  | 71 => 0x33e19a0c9462230617d0ba45bc2d01610af056c2a614f0a3450627c13a099c4be25512288c844621910407e03e01e40eb87203781a70cb86382f816e0ae052827e12e09104682180fb076838c1ba0cc06282f81640a404b82180f006c02f814408c03a0160060016000
  | 72 => 0x90047823411a08d045020c10408003e01e80f007203881b80da06c03581a80d206903401a00c806203081840be05f02f016c0a805202881340960460220110088044022010807c03b01b00cc05e02e01600a404c026011807802a013009804801c0080030010004000
  | 73 => 0x2bc1588a8452c29014309d44d825e129093447e230112887442a20a10107f83ee1eb0ed87243781ad0d4066031417a0b4856429613e09b04b023c11608883fc1da0e506d834c1980c605b82ac14a09904982100fc07a036017c0a804d01e80dc06802600d004400c000
  | 82 => 0xe007003801c00e006803001800c006003001800b005002000e007003801c00e007003801c00e007003801c00e007003001800c006003001800c006003001400a0040020010008003001800c0040020010008004002001000800200100080040020000000000000000
  | 83 => 0x4102010fd47c23d21e30ec874c39b1c60e146d435f1a38cd064a31417f0b985a82c81590a9453a28f13e89b44c025111e08b04322070fb87ac3b01c80dd86a83381860bb05982b815109f04b022e10507a03901a20c3057829412c08603c01980ae04501b808c026000
  | 84 => 0xa104f027813809b04d825812a093048824011c08e04582100fe07e03e81e80ec07303781b40d406503281800be05802a815009e04e026012408e04201f00f407803c01d80e406a02e01680a4046022011008804201e00d806c03001300880340100060030010006000
  | 85 => 0x14f0a5851c27c13509684a424a11c08c044821e10407e83e01e60ef07603981c00d9069033818e0c005e82f41700b505882ac14a0a204f826412a08f046822411208304001e40ee07303581940ba0560270130094045021010007203501780a404601b009803000c000
  | 94 => 0x13009804c02401100880400200100080040020010007803801c00e007003801c00e006803001800c006003001800c006002c01600b0050024012008003801c00e007003801c00e00700300140060030010004002001000800400200100080000000000000000000000
  | 95 => 0x1760b685942b41530a4851427813909a84c42541250910474230116088041c2040fe07d83d01e40ea07383901c00db06a03401960c506002e41640ab052828c13c09a04b024411a08503f01d80d806603101740ae04f02300f8072030016009c03c018008803000c000
  | 96 => 0x21010008004001f00f006c03401900c806403201900c005402a0130090048024010007803801c00e007003801c00e006803001800c006002c01400900480240120090048024012009004802400e006003001400a005001800c00600300180040020010008004000000
  | 97 => 0x3001800c005e02e01680b405602b01580ac05602b01580ac05602801400a0050028013809c04e027013809c04a025012808c04402100f807803c01e00e806c03201900c006003001800b8058026013008804401e00d005002401000600300100080030010004000000
  | 106 => 0x5002801400a004002001000800400200100080040020010008004002001000800300180080040020010008004002001000800400200080040020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 107 => 0x1a00c806403201800c006003001800c006003001700b805c02e01700b005802c01600b005802c01600b005802a0140098048024012008804402000f007803c01e00f007003801c00c0058024012008003801c00e0070028010008003001800c0020010000000000000
  | 108 => 0x10008004002001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 109 => 0x10008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | _ => 0

private def hashes : ℕ → ℕ → ℕ
  | 25, 0 => 0xc84574
  | 35, 0 => 0x7e86a64dd0fc
  | 37, 0 => 0xfd4fa5f01e7de73e4ddd5d44c44b5ca7ba62a24a139df9607ff7fe7c178477076075a72c6ff67f61e53b4d847146d34330c1230b509b099026
  | 47, 0 => 0xf9ef73f2cee1e67e55e4dd8ad65d2cd27d14cdfbeebdcbd2b36b35b34b0aaaca44a3e9638bc73a6c868a61d5af46e39b33d3172e82ca27a0dc06204a
  | 48, 0 => 0xeb6281
  | 49, 0 => 0xadcad7ac2abdabbab3ab2a219f49e59da9c29ba9b49a699a99197793692691191090f90c9028f68dc8d18b78b089f86b86284183482582280f7e27ac7ab79278e75a74b7467447237126fd6e96dd6ac6ab6a965763961f6185f458756e55755455455254253d53a53851e4c548d48747c47346d46646246045e44843d41740a3e83a039b34832c3123063033012dc2cc2cc2c028f28e28b26123a23521b1fd1ee1e31bf1bd1b919519119014f12110b0fd0f10eb0ea0e60e308404203f00b004
  | 49, 1 => 0xffbff4fe6f78f3af34f2af1bf17f09eddec5ec3e99e98e7ee65e39e2ee27e22e1de19e0de04e03debdd2dc8dc3dc1dc1da6da3d8dd3ed07ce3cb8ca1c9ec9dc7ac60c55c29c23c18c16c14c0fc04bffbe5bcbbc6b9bb8db88b4eb4cb42b37b26b1eb18af7af3add
  | 59, 0 => 0x76873573473472b7286f66f56f36e96e76e06df6cd6cb6c66c46b86b26af69e67a66866264f64363162b62762060f5ff5f85ec5eb5e35e05d35bf5ae5ab58c57356e56055654f53252f52451f4e24cf4c44ad47947246e46b46142d42541d4113e93e23d43be39f39639438538337c35934d33833532a3163153022f32f12e72d52d32bb2b629c29328c28a28927926025423e23520d1f71ed1e71de1db1d41cc1b219819218a1621601441440ef0e80cb0c60ba0ac07905805704303702e013
  | 59, 1 => 0xe26e12e0be09e03e02ddcddcddcddbdd5dcbdc8da5d8bd88d78d60d5dd5bd50d4fd39d35d26d22d21d1bd11cd1ccdcbdca0c9dc70c58c47c38c06bfcbf7bf1becbdfbd2bd0bcabc9bb4badba6b76b71b6eb6eb42b24b22b0eb07b01aecac0aa3a87a86a63a63a60a57a52a48a45a3ea22a1b9eb9dd9d29cf9ce9be9b599999498597a97a97996693a92d92a91b9198fe8f48f28ed8e38e38dd8d68d48cd8b08a88a48a189989187a87385f85784584383482d8208188067fa7cd7c47be78076d
  | 59, 2 => 0xff8ff5fe6fe6fe5fe2fdbfbbf92f7ef7df6cf69f5ff4ff17f06f04eeeee7ecdeccec8eb1eacea4ea2e99e87e6ce65e54e51e4f
  | 60, 0 => 0xfcff12e65e28cdaccfc86c12b79b77af8a7da289b591a8fd8fb86f8146d56c467f65862f61842236f3552f92e92db27d0ad
  | 61, 0 => 0x3d03cd3cb3b63ad3a239c39839037d36f3693463253083033002fd2f12ef2e72de2db2d72d52cc2c12bf2be2bd2bd2ab2a32a129c29128127e27727426d26726425f25c25a25924624223f21d21b21621521120a2032011fc1fa1f71f01ea1e91e81dd1d61d11d01cf1ce1c41ba1b61aa1a619c19c19b19719318f18117f17f17116516516515a13a13212a1261111100e40e20e00cd0c30bd0bc0bc0b70b60b30a90a309b09209008207807606e06506105605404704604403e02e02a020015
  | 61, 1 => 0x73b73973873572a71c70f6ff6f76ed6ec6e16dd6d26ca6bd6b66b06ae6aa6a76a36a369669469369169069068d68a68367b67867667266f66a66865e65c65865164a6496426306206186086035fe5ee5e95da5d75c85c45bd5bc5b95b55b25aa5aa5a35a259759559259159158f58056355f55853452f52c51651351250c4fa4f24bd4bd4ae4ac4a34a34a149f49748a48948848748548248247f47e47e46e46846646445044c44b44a4474444424414384364324274264184003f23e73dc3da
  | 61, 2 => 0xb12b10b10b0db0db0baf9aefaecaeaae8ae6ad4acdabaab4aada9fa88a88a82a73a73a68a66a5ea4ca4aa44a3fa3da3ca30a2ca23a17a079f59db9d79c79bd9b79af9ad96996796395d95b93c93092f92c92691f91d91a91290c9059038fe8f68f48e68e58e48e48dc8db8da8d08c88c68bd8b68a389188f88d88b87c87587486a86886485c85a84e84d84a84684584383c83581380d8048048038017e97e77e07de7c67bc7af7ac7a279578a78577b77177076e76b76b75f75a75775575273d
  | 61, 3 => 0xe5ee5ae59e54e51e49e35e34e33e2ce1be1ae05dfadf5de8de0ddadd3dd1dcedcadc8dc0dbcd9ed9ad95d89d85d81d79d6bd6ad67d4dd4dd48d46d3ad38d2fd2bd23d1bd11d11cfacf7cf7cf7cf1cdfcdecddcdacd9cd8cd7cd2ccfccecc4cbfcb4cb3ca7ca7c89c87c87c80c6dc6dc66c66c54c47c3cc3ac2dc20c19c13c06c04c01bffbffbfdbf9bf9bf7befbedbecbeabe5be3be3bdfbdcbd9bd9bd5bd3bcebcabc3bc2bb7ba2b9bb94b81b78b68b65b55b53b4eb4eb4bb34b2eb29b21b14
  | 61, 4 => 0xfdffdefdbfd8fd1fd0fcbfc6fc5fc4fc4fc2fc1fb7fb7fb5fa8fa7f99f8ff68f61f53f52f51f47f3bf21f1ff1df05f03f00eededfeccecaec9ec0ebbeb2eaaea8ea6e99e94e8ee87e7fe7fe7de7be7ae78e73e72e6de6be65e61
  | 70, 0 => 0xd218e358c46e2f1254
  | 71, 0 => 0x25a25a25024d24924524424123f23a23323122622422121921521321320b1f71f41ec1e61e51d51d41cc1cb1c61c51c41c11b31ae1ad1a31a21a119d19819118d18b18a18918316c16b16516416116015915514d14714713d13d13412e12611611611010f10d1051040fc0fb0f50f20f20ef0e10dc0d10cd0c60c40c40c10bf0be0bd0bc0ba0b90b60af0ac0ac0ac0a90a409e09d09808708608208007f07406f06906906506405b05b05a05705304803803203202e02701f01b01000a008004
  | 71, 1 => 0x51151050b5035004fe4fd4fc4f84f84f44f44e94e14dc4d24ca4c64c24bb4ba4b24a84a349c49a48f48548047546745845644f44743c43b43843442c42642542542141f41f41741140a4094054013f83f33ef3db3d63d43c03af3ad3ab39938f38c38b37f37e37e37b37437336b36b35835234e34633f33333032732632431e31831531430c3093073042f72f12ec2ea2e82e72e62e22d32ca2c72c12c12b52af2ab2a529c29a29729629529429028928628628328228227d27526e266264260
  | 71, 2 => 0x74874774374073a73972e72d72872672471f71871371270f70d7096fd6fa6f66f66f66f36f36eb6e56e16d96d66d06cd6c56c46c26c06bf6bf6b46b06ad6a86a66a56a36a26a169969669469269068e68967f67f67967566466365d65465364e64463c63363162f62a62562462461861461160b60a6086036036025f45ef5ee5eb5e95e75dc5da5da5d85d65c35be5af5ac5a45a459958e58857f57e57c57657456455c55955254c54754454154053353252c52952752652252251d51c51b518
  | 71, 3 => 0x99f99999499399098e98c98497f97396e96d96b96396095c93f93392b92892492391891290b9079079048ff8f98f18ee8eb8e98e78e68e58e28d68ca8c48b98b38b28a98a38a28a18a189c89a89789388e88b88a87b87387186f86085f85d85b85b85784984583e83e83783582882581d81c81a81581481481281180a80a8098078048038007f87f77f07ef7ea7e97e77e47e27df7da7c97c97c77c57c17bf7bf7bd7b97b17b179c79a78577b77977977977977577276e76d76775e75b754752
  | 71, 4 => 0xc1ec19c12c0abfcbf3bf0bd5bd1bccbcbbc9bbbbb4badbaaba6ba3ba2ba1b98b98b96b8bb88b6fb63b62b57b4db4db47b43b22b1fb1eb18b15b0eb05b04b02b00affafaaf8af3ae9ae5ae2ae1adfadeadbad8ad7accaccac7abcab8ab4aafaacaa8aa6aa6a9fa9ca94a94a93a8ea8da8ba85a83a81a7fa7ba78a77a6ba61a5fa57a55a51a50a50a4fa4ba47a3fa3ea37a30a2fa2ea26a1ea0fa039fd9fd9fc9f79f39f09ed9e89e39de9db9d99d69d49cf9cb9c09b69b19ae9ac9a69a59a59a2
  | 71, 5 => 0xee0ed0ec9ec7ec2ec2ebeebdebcebaeb6eaaea7ea7ea5ea4e94e93e91e89e89e88e82e7be78e6de67e5be58e57e55e54e47e43e3de38e33e31e2ee2ce1fe1ee18e14e0ee0de06e04dfcdefde4de3de2de1de0ddeddddd9dd5dd1dcddc1dbfdbedb5db4da4d9ad7dd79d5bd4dd48d47d38d37d33d2cd26d21d20d1dd1ad17d14d0fd0bd09d03d01cf3cf0ce5cdbcdacd2cc8cc2cbbcb9cb7cb3ca0c9fc99c94c94c90c90c8fc8cc8cc8ac86c81c7bc7ac78c6fc6ec6ac64c5fc58c46c36c32c29
  | 71, 6 => 0xfffff7ff4ff3feffedfebfe1fcafc6fbdfbcfb9fb5fb4fb2facfacf94f8ff8ff88f86f85f84f7ef7ef77f77f76f75f74f6cf68f68f67f67f64f62f5ef55f51f4cf48f43f3af37f33f2cf2bf17f0ff07f07f06f04efceecee6ee6ee2ee1
  | 72, 0 => 0xdf8df5ddbdd2db8d87d50d42d36d28d28d1ad15d0ecf1cb2c9fc80c66c07bedb98b7eae7a73a72a70a59a24a239d097a9418e08b689c89887e87e8758708648568518378357fd7b279879778976f74272c72a72872570b6e86c05b158757a57256d56053d5245234ed4da4d14c64c44b74ac4aa4764634614494123f53c43b93883843793553542e92de2cb2bf2a529e28d28427a27326b26025a25124e24d24023320719015915214e14013813412f12612410a0c40c20b908207f055021007
  | 72, 1 => 0xfcafbcf85effed8ec5ebeeabea8ea6ea3e8ee8ce5ce2ae10
  | 73, 0 => 0x35734932e32d30f30b2ff2f52f52f52f12f12d92d72d52d02c62c12c12c02be2bb2b42ae2a72a62a429529429329128728227727126e26d26426125d25b25625424b23d23b22922322121720f1fd1f81f51f11e31e21df1d71d61d41d41cc1c61c51c51c41bc19f19c19518518216c16415413e13b13a12712212112011e11d11010e10a1031030f50f00ea0e90e60d70d60cf0cc0c70c60c30ab09f09c09c09708f08a08208207e07b07707607106e06606405604b04a03803702201c01c012
  | 73, 1 => 0x68567a67767067066966766366166166065965364e64964764564464363d63561f61a61260f60f6055f55eb5ea5de5db5db5d35d15c45c15bf5a759d59c59858d58c58157557257256756355e54152c52150f50e5075004f94f54f44f44f24e64de4db4d64ce4cc4c84c24c04c04b94b14aa4a849849749448a48948448248147e47746845c45244243b43543442142041e41b41a41941740f40d3f33ed3eb3e83e33c73b93b43b03ae3aa3a039e39439038e38b386383382382371371369368
  | 73, 2 => 0x91790c90b90a9079008fe8fc8fc8fa8f18ef8e68e28e18df8d58d38ce8cc8c58c28c08bb8b48b38b28b18ae8ad8aa8a98a88a089e88f88c88c88287b87987587286e86d86b85f85885584d84784584583e83d82d82c82b82482081b80e80b8088088077ee7ed7e57da7d67d57c87c77bf7b97b67ae7ad7a979a79878978077c77977877376876575f75f75e74e74a74874574073473072f72571770f70f70a6da6d76d46d46c06bd6ba6ba6b46ab6a66a66a46a269c69169168c68b68a686685
  | 73, 3 => 0xb8bb84b74b6cb62b4db4ab48b42b3fb30b2fb2bb29b22b20b1db12b11b01b01afdafcaf9af9af8af7ae9ae5ae3adeaddad6ad3accac3ac0abaab6aaeaacaabaaaaa9aa8aa1aa0a99a98a92a92a91a87a86a85a7ea79a77a6da6ba67a63a62a60a52a51a4ea4ba38a35a34a31a30a2ea21a1ba1aa16a0ca06a06a04a009ed9e39de9c99c29bf9ba9b29ae9aa9aa9a099b99999899499099098d98b98897a97797396195d95995995895695595594d94694393f93b93993993493392a92692591a
  | 73, 4 => 0xea8ea6e94e91e8fe8ce8be8ae8ae83e83e71e6de64e59e57e51e51e4ae4ae3fe3ae38e23e1ee1ee1ce16e0fe07e02e02e00e00dfcdfadf6df5df2df0debde7de6ddfddfdc3db9db2da9d9ed95d76d6fd6dd6bd69d68d63d5cd59d55d51d4fd4ad49d38d38d37d31d2ad29d21d1ed1ed1dd09d07d04d03d00cffcf2cebce9ce6cdfcd7cd7cd1cc1cc1cbdcbccacca8ca7ca0c86c85c75c6ac69c5bc56c50c4dc40c3fc2dc28c21c1fc19c19c17c0cc07c07bffbf8bf2beabdabd6bd4bcabbcba5
  | 73, 5 => 0xffdff0feefecfe5fe4fdefddfd9fcafc4fb7fb2fabfa8fa7fa2fa1f98f96f91f91f8ef8df87f87f83f7df77f6af6af65f63f5bf55f53f4af40f2cf29f1cf14f14f12efaef4ef2ee1edced1ec4ec4ec3ec2eb6eafeaeeabeaaea9
  | 82, 0 => 0xefcea7d1acccc9cc81c7b8ea68963451d46724d120
  | 83, 0 => 0x1ea1e61dc1d91d61cd1cb1c41bf1be1bd1bc1b61b01ae1ac1a91a61a219419118d18c18518318217c17817817617517316316215f15c15915314e14c14813f13813713213012712612512411d11511110f1071061061051040ff0ff0ff0fd0fc0e80e60e00df0dd0d90d60d30cf0bf0bf0b90af0af0af0ae0ae0aa0a70a50a409d09b09709409208d08708007b07707406806506106105e05e05d05a05a05804b04904703d03803102a028028027027027021016015015011010010009004003
  | 83, 1 => 0x3f23ef3ec3e73e63dd3d43d13d03c83c53c03bb3b83b63b53a43a33a13a139939739338f38538438438437e37b37937437337236d36c36936936936636535535335234d34c34433533133032f32f3233203173163103093083003002f82f52ea2ea2e42e22e22e12df2dc2db2da2d72d72d42d32cb2c92c32c02b42af2a42a029f29128d28928428227a27126a26826125e25d25a25825124e24a24324224223c23c23c23323022b22b22021a21821321121020e20b2021ff1fe1fc1fb1f31eb
  | 83, 2 => 0x5e25dd5dd5db5d95d75d25ca5c25c15bc5bb5b95b25ae5ab5a55a15a059d59d59a59558e58b58957d57056356056055d55c54b54554553d53a53953753052b51050e50c5085014fc4fc4eb4e94e94e94e44df4da4d84d14cd4ca4ca4c94c84c44c34c24bd4bd4b64b34ae4a74a349a49849549249148c48a48a48748448047d47546e46e46846045a45945545245144e44d44b44b44844444444444444343c43c43c43a43a43743743643543543442442441940e40e4094013ff3ff3fc3fa3f6
  | 83, 3 => 0x7e87e47e17d97cb7ca7c57c37c27bf7bf7af79e79d79679179178f78778478277f77b77677477277276e76c76976976476275775774d74974374074073c73973472a72772471f71171070d7087087037037027016fe6fe6fb6fa6f36f26ee6ec6d86cf6c86c86c26b96b26b06ac6a96a86a76a169e69e69b69a69369268668468467066b66b66966265d65965865365164d64d64564163d63d63b63663162d62b62962362162061d61b61a61761060f60f60e6046036015f75ee5ed5ea5e75e2
  | 83, 4 => 0x9c99c79c39b79b49b39af9ae9ac9a89a69a19a099c99b98a98998498097e97897897696f96996796095b95994d94794793f93c93792992592292091f91891691690e9059059048ff8fc8e98e78e48e38db8da8d68d48d18d18d18cf8cd8cb8c68c48c38c28c08b68b58b58ac8a88a68a289e89b89b89488f88e88c88888487d87d87d87a87887487287186a86886786485c85c85a84984684584083d83a83483383282b82582382281d81c81681081080d80d8098037ff7fc7fb7fb7f37f17ef
  | 83, 5 => 0xbc4bc4bbfbbfbbbbb6bb6bb5bb4bb0badbabbaaba2ba2ba1b9fb9eb9eb9ab9ab8fb8ab88b81b81b78b6fb6cb69b67b67b66b61b5ab58b55b54b51b50b50b4cb4ab46b34b33b2cb1db1cb1ab12b0bb09b07b05b01afdaf6af5af3af1aeeaedaeaaeaae9ae8ae5ae1adfadeadbad9ad8ad1ac9ac2ac0abfabcab9ab1aa8aa3a9ea95a93a8ea8aa87a85a7ea79a79a79a74a74a5fa4aa3fa3da3ba35a33a2aa25a19a17a12a0da0da0ca079fc9f59f39ef9ef9e99e69dd9dd9dc9db9da9d69d39cc
  | 83, 6 => 0xd72d6dd6cd6ad69d67d66d60d5fd55d54d52d4ed4cd4cd4ad49d49d45d44d44d40d3ed2dd29d28d26d23d1fd1dd0ed08d03cffcfecfecfbcf8cf1cefcedce9ce8ce7ce4cdecdecd8cd4cd3cd3ccecc9cc5cc2cc0cc0cbecb2cb0cb0cb0ca9ca3ca2c9ec9cc9cc98c91c8fc8ec8dc8ac89c88c7ac73c73c6bc66c63c61c5dc59c51c50c4fc4dc4ac43c3cc3bc39c37c36c35c2fc2ec2cc27c22c1dc15c13c13c12c07bfcbf7bf5bf3beebecbebbe8be7be4bddbddbdbbdabd7bd6bd6bd2bcdbca
  | 83, 7 => 0xfaefa9fa6fa2fa2f92f8ff8bf89f88f81f7ff7bf7af72f6ff66f65f5ff5af59f55f55f54f51f4cf4af47f47f44f43f3ff39f35f32f31f30f2ff2ff2ef2af25f12f12f0bf0bef7ef3ee9ee0edfedfedbedaed0ecaec9ec3ebdebcebcebcebaeb6eb3ea3ea3ea2ea0e9ae94e91e90e8de8ce89e81e80e7de7ae75e66e5fe5be5be59e50e4ce40e40e3ae37e32e2ce2be22e17e13e07e07e06dffdf8defde9de8de3de1ddddd9dd9dd6dcddcddc9dc2dbbdbadb8da3da0d88d84d7cd7bd78d74d73
  | 83, 8 => 0xffbff9ff4ff3feafe8fe6fe5fe1fdefdefd4fd3fd0fb8fb8
  | 84, 0 => 0xc47c36bdaba1b97b85b6bb68b4eb4eb34b2bb17afdaecad4ad2abaa89a6fa54a4da33a2ca21a12a079bd9b59a398c98096693893493391e91a9199148fa8df8c589487a86986884f84e8077c87c77bc7ae78a77d74173272c72171870a6f76e96d46cf69466f5d659c59557b57256754d53853052651e5165075054e84ae49749048a47d47046946445d44a4243663273233042ea2e82ce26d25324a23823723021e2151fb1ca19d19419318517916b16b15d15113411c0ab0a906003f02d025
  | 84, 1 => 0xfdbfd5fc1f53f51f37eb3eb2e98e88e83e4ce32e13decdd2d84d6ed54cf9cdfcc1cbecb3ca7c99c94c94c87c7ac76c6dc61
  | 85, 0 => 0x5b15ad5a95a358e58e58656a55151451251250e4f84f44df4d84d14c54c44c14bb4b14a749948d48a47a47347145b45944f44744043e43142d42c42641c41a3f43e63e33e23d93cf3c63c039f38735734433e33b3133073062f82f42d22b829f26826725925525224e2462382252112091f51f21e71e11dc1c21ae1ab1aa1a419418616716416114a14714613912f12c11e11a10f1041000f50ef0ee0e00d40d10c50c50b80b10ae0ac0ab0a908e06e06705a05404f04703b035023019017012
  | 85, 1 => 0xcceccbcc6cbdcafcaeca3c9bc70c56c55c51c4ec38c30c1dc0fbf9bdfbcdbbdbb1badbadb97b8db7ab76b63b58b56b42b3cb37b29b24b21b0eb03affafeae2ad8ad1acfac5abbaacaa9a9fa75a6fa5da4aa49a48a41a2ea1ea14a0ba0aa05a049f29eb9e597c97b96b96596293c92c9278da8d78d78c58ae8ab8a989488d88d87d8738708668648468368228127ee7e17de7b97aa78f78e78c78475e75274e7497387347247127117036dd6c56b469b69968563e6386376326186005e65df5c5
  | 85, 2 => 0xfffffcff4fe0fb5faef94f8df79f73f72f6cf66f65f60f59f55f3bf3af2cf24f21f1df19f06f03efcef9ef5eecedaecfec5ec4ebaeb5ea3e87e7ae78e59e4ae2ae29e24e24e22e1ce17e0fe07df5dd9dd8dd2daddaada8d91d8cd82d65d4ed4dd3dd34d2fd2ed22d19d16d08d05d02d00cfacebcd3cd1
  | 94, 0 => 0xf42f12ea0cc5c82aecaa68b57e47b47276d24c74b84514453e039618f
  | 95, 0 => 0x4d04cc4bb4ad4aa4a948f48b48748447647547447147046045f45745244543742941c41b4104073df3c23c23c13a839c39a39238b37e37d37635e35a34c32f32931d31d31c3133023002f12e52dd2db2d72d02d02ca2c72ab2a72a729d29528c28a28527a26f26125424923c23522e22922822421820a2041e41da1d21cb1a919f19a18c18317c17b17217116c15915515314d13c13813311611010a0ff0fc0f80f80f00d80c60bd0b80ad0a008907106705a05705004103f03402902402200e
  | 95, 1 => 0xb1cb15afaaf5ae6aaeaa5aa2a8ca89a88a86a72a5ea3ba38a36a28a25a1fa1ea129e89d89d59b799b98696f96896294993893092892690c8e18d98d38d28cf8c68c58b78b189188186e85d85c85384283f83983683282481b7f87e87e67d27c37bc7b87a97a479778f78077577276c75d75175074373973372871971670b7016fd6fc6eb6d16c76c46ab6a867766466366264a6386216066025ff5f05d45cf5ba5b259f59a58957556155954153652b52552451250a5035014fa4f14d74d64d3
  | 95, 2 => 0xff1fe8fe5fe1fdffdafcafc9fc4fbafb1fadfabfa4f9ff8bf82f75f73f6bf5ff5ff5cf58f57f53f51f4df38f36f2ef19f0df04f03efeef7ef0eedeecee2edeecbec4ec2eaae8de8ce81e77e76e71e6be66e57e54e45e41e16e0be06df0decde4dc2dbcda5da5d8bd7fd75d72d6ed56d4ed4bd35d18d16d0dd07cf7ce0cd2cb7caeca9c97c82c6cc69c5fc5cc53c20c00bfabedbe8bd2bcfbcbbbdbbdbb9bb5bb5b98b93b8bb83b71b5cb51b45b43b39b2e
  | 96, 0 => 0xfe4f17efdeb1e97e90e76e21cd7cbdcacc92c24c07bc0b36b17ad6a978fb88c7bc76a73347044d4183962f52db19c182079
  | 97, 0 => 0xf51f25eeee73e4dc31c21c08ac89559518b689c85f8357e27ca7876e26aa69c66c64a5c94d54924784724553f83df36736432131d2fd2f12c829125221c21b1b11901090d2097047
  | 106, 0 => 0xf3bb15a9f7dd72e
  | 107, 0 => 0xfc3f14d3fbe69619198da8a37c074a7215e153b5324c54b448843e3d92fb2d028520317c1540cd
  | 108, 0 => 0xeda
  | 109, 0 => 0x695
  | _, _ => 0

private def pages : ℕ → ℕ → ℕ
  | 25, 0 => 0x2364b1fc6c9042
  | 35, 0 => 0x8e9ce3872909a24469
  | 37, 0 => 0x8d974701587a38ba158d920661c841742a068d98c92158d9ec90198d9e8903b8d99090158d964903f8d9206e188d9f090158d9e4903f8d984903c862a490428d9746e168d9dcba158d9f490158d92076128d9e0ba158d9207c0f8d97090198d920741587a3c90158d988903b8a9742a068d9207e098d96090408d98c90168d96c901a8d9206c198d96c92198d92c6e158d92c6619862a4963f8d9786e158d960923f8d984923b8d92c760f
  | 47, 0 => 0x8534d89212d0563a690ec21a8698ab40d32a802422acf34429a66984389911d2c08a2acf62c70b02190960292a7fa4662cf64421a668911602b1c39806831c2c42d9e868434d8b1c3685210cf3951242588433d871d36856891c36c70dc158e1a43d1667b1238680ec599e6995bfd210867a12426900c70b4228533ce708681ce10cf604299ebf
  | 48, 0 => 0x8dc54ba1587c20ba15
  | 49, 0 => 0x862a4bc370ac652061248ee18a9479207f0c54998a415862a4b0491fc315261248ee366324054010c5492c760f8ca40ba380ac65206c2411a10c42f0dc2b0c549747015862a4d8482343152632411a10c42c1247f0862184923b862a4903718c55887d240563658248ec1f1b2c12070158ab10f05d0ac3d1c582405618a9240cc39086217470158d96090340cc6520632485618a9319242b19481ec90198d96490370ac39208f24056365b240581f1b2c92066198d920661807c20b0480a81a18a94115c2b19481e8903b8d9206615094315288240fe10c4319242b1948174a43f862a4ba521fc652064240563661240cc2d0c549909015862a514481fc315281240fe3662240cc2b192d92032038d96c90150846cec6124056365d198581f1b3c9206e1584310c8480ac652059240fe36762e8541f0c52a3c90158d9e490330cc3152822b06618a92c9207f0c54994ac30862a4b05518464ba370a80e10c42c9207f1b2e8cc2a10
  | 49, 1 => 0x8ca40d8482246520582410218a936120890c549609040862a4c6482246c96330a83e18a9240fc571b240ec1e098ca40c6480b42188582410218a9319202d1b2e8dc2a008d960903b084652065290ee18a9431207f0c54994a43b8ca40b6480d431525b2406a18a5471742b194816c92198d9d0b0481fc3152481b066367430920770c5496c921984310c6480b4652048208a618a9241045319481b09032862a4d848194315263240ca10c42d920350c54a082a138d9e890330ac661880240fe10c42d924331b2f0cc2a0f862a50e481fc315282260ee18a9258dc2b19481747e30862a496330cc31525d1f8c23658240cc351b2c1246e158d98490340ac6cb0481f8023661240ec011b2c12466198631100481fc315282240fe3674319202b1b8618c90308d974681507c315289240fe18a92e95c611b3a960903b8ca40d84818431526c240c218a931920611b3d9202a0f842fd1e480ac65205e1b8563290331482b1948160923f
  | 49, 2 => 0x8ca40f8480ac6e1880240fe32903c9207f1b2e1202a0f862a506481fc652061240f218c431920610c54984903c862a50c4809c65205d1b85a18a92e8dc2d0c54a00903f862a4cc481846cea5b240563290411982b1b2c1206e168ca40c0520cc6520772e85618a9411982b1b3c920760f862a4c0520cc218861240f210bf471742b1b2c120780f8c960903f01c31525f240c23261240ec0708621746e168d9dcb0480ac6cec582406636481b854131b240cc32098d9d0b6480cc65207d2405636752e8cc2b0c549f49015862a4903b0946520782e85618a93c1742b0c5492072308ca40b8480cc3152481f03e36481b0541f0c5498098308d96c921507c31525c2406636782c1202b0c5492074158ca40c4481dc315262240ee10c43e9202b19319202a038d9d0ba370ac2188782e85618a9250dc610e48238ba158a960901503421885c240663661248cc2b0c549207e098d96c901900465204a1f8a610c431120770c549287e29
  | 49, 3 => 0x10c549206e188cc30c6481846cb2481d83e2ea93e9202b17549e0ba15
  | 59, 0 => 0x843f5dc29843b58a298434cb01484389709092c8490158e240d02960aa52229843695a90909a4b048843fdb4918532552909f369709c8e278da158536d529084399c2229536956908e3ccb0308433d20858436966908e1b490158e2a4d02984398ba22a24559e5893b3d64908ebf52029843695e908534d52908e4092080843698aab8433d4c908e1a43a018433d0c028536952908e1a4902298b3d7090752a522299333d669093369569098470b03096c70b022843d1b49084398e6488533cda1595b6952908436956916d2a5228e8e1609e4d853fdb4908e2e0b0228e3695690612a5202984358e6488e1b4d248843d9b491843bd52918433d906d8433cb0218e1604401a2421a6588e1603c158433d8e588439dc21584340da15843917090
  | 59, 1 => 0x8e244d2298436920688e384da158e1cc9015843c152918ab3d529192c7090228e1bcda158ab858815a0470b048843ed20298433d8a1d8e1b4ba159536d529085369529193b69529084399ac488e27900698434d90588e16090238ab10ba158433d56978434cb4158433cb4228ab3cb01484419b4ab843b15229843696491953fd200184340b022843698a909933cb04d84358d2488e160a048843f9da2984401b490853e9202990a78b015843f98a2997b3cda4d8ab99c2159096090158432552919b484b015843698aa98ab98ba158436d529197c70da159333d6491843857e158436988ab8439ce648842fcba15843713c868434d52918e3f920298438588228436952918439dc615843ad56298e2e0d2308439da44884310ba22853696490
  | 59, 2 => 0x8e1b42a01843698a919536952918433d4e90a24219e6d8e1c090158536988a984409d0906d2ad208e6d2a5208d8433cdc15a1c84b0488439cd2488434cd2018439dac4890b84b0158433d904e8533cd21d8433cd21e8ab99a448853ad52299dc219e5884415b4a990974b015843bd56908e9603a159336952918ab3d90588e278b02284350b015843cdcc308433d5298a2470b01d8e1b490228536920698e16090228ab3cb4158440dd0908e1b49e15853b588298ab48d248843d5b490842ad20868b33d52908ab40b015843f58a298e36952918e2f100159a470da15389b49015843994630843615690843a178908e279003099484b01584340d21d843f9b4908433cd01d843e9222997c84b0158534cb0158533cb022a1c70da488e1609025
  | 59, 3 => 0x84325569084399b89e88369529090ae0b01590b8cb0158436d56908436952928433cb02d8433cda14852a520868b33cb0158533d4a90843dd9e908eaa4d229853f58829843e59e918536152908434d5690843e19e909540d20588ebb55229853f5b49085b3cb0308e1cc90228e384b022909602a018436956908436988918e3b952298e174b0228fc7090158433d2286843695c908433d7e018e1603a148ab3cd20160aad2029843a17c9074aa520299bca8b0158e278d2308434d880196c70da158e1ccda488533d881d8e1ccb0488e3f522298433d881e8e1b49a488533d529797b4cb04d85419b4a9909609e15853e59e908e2e0da1584348e64897c70b022853f5da299a484b015843692269853698890843695890752ad20298533d2086
  | 59, 4 => 0x8439cde15842a52286843fdb69097b3cb0508433d4a918439cba158ab3d569088b6952908436152918536956908eb6952908e2acd229843f5b4918ab98d2489736970908e3b55629843b98a298e1683a158e2e10069909a490158433ce601a0c219e588e1609e22853d9b490853bd5290339609015843993c868e3b5708096c84b0158ab3d88019a470b0228ea40d229389609022909609a48
  | 60, 0 => 0x1268dc64ba1593431525d184315280240fe1d08481742b0a54a40520b8dc64b6480cd1618a9431221908529742b1b8c9746e158d429206914c9a18a94105610a9480a4170854a44520a86421f25d0ac6a1090348a637192c1207f1b8c984903b8dc20ba1d0ac661091348a63719319202b0f84160901586c29526914d1618a9410562f15549742b0c5498c903086c21526914c662a902e8562b0c549742b1b8a960901584241165d0ac2156901482a2b08621742b0c842acd229
  | 61, 0 => 0x8ca411c61240ee18a9240dc2a09862a4ba481b8c23661240cc2a00862a51c58240fe370c2e8dc5215862a51c61240ee3290411746e15862a52063240c23290250dc5215862a5045d1b85618a9240cc32098ca40e85b2406618a9250dc52158ca40ba371605618a92c1206e32862a500481f8ee10c42c120780f862a4ba371605632902e9207e298ca4094331486618a9240dc5615862a4ba481f8a618a9250cc52198c960903b0780e32903a9746615862a4903315866365d198541e008ca40d6482203e10a94820c903f862a500572405618a935920880f8d9d4b0481985610c44818c9030842a52061240f232902d9242a0f8cb8520631485632903c1609015862c8b0481b8c210b2481207215862a490360a83e10a9482189013862a4b6490a83e18e15498c5215862a4f0582405610a9481746e168ca40b048220fe329030920883b842a52080240fe18a92c120883f862a4c248220ee3290319745215862a50c481b85632902c158a419842a52066240c218a9319745215862a4b0562906632903a1746e15862a4b054240c218a9319206630862a50c481986610a948208cc15842a520602906610b24818c903f
  | 61, 1 => 0x8ca40b8480a83e18a9240f4520f84310ba330a84218a92e1202a0f84310b2481d83e18a92c12088378d9d0c2481985610a92d92032038dc30c248198c22ea93c16090158cac92063240563690319205215862a4903718022370c2d920521984295208f2405610a948208ac19842a52059240fe36742e8cc2a0f8ca40b648160663290240fc52088ca40ea5b2405610c42e1202a0f8ca40b0481b85a18a92d9205819862a4903f14822370c40120760f862a4b0481b85a365b240541e00862a494331803e3290240e452158ca40f2481d83e18a941920760f862a490391485610a948194ac30862a5044c1985632902e93076298ca40b0481e03e3290301305215862a4ba4c1d8a63290351206630862a4c6481b8c218a92c120780f862a4c04c1485610a948160aa308ca40ee582405618a93512066308ca40b6481906632903b1609019842a4ba370a80e18a92d92064198ca40d8481f8a679194823c90158ca40c6481f8a610bf4716090158cc212063240c232902c15ca415862a4d8481f8a6790c54a3c9015862a4c6481f8a618a9401207e15864215263240c218a92c15ca4158ca411c58240fe10c42c1206e16
  | 61, 2 => 0x862a4c0520a83e32903c9206619862a51c5b2406632b248160903f8cac92061240ee3658240cc2c0f8da40b0481f8a618a94192066198da40c2481d8a610c4311206615862a4c248198ca18a940920760f84310b6480a84236762c1202a0f842a520632485632904198c901584310ba330b03e18c4319205215862a50663240563290351206632862a4c2481b8c218a9351206632862a500481d8de32902e8cc2a108d92066150782610a948208ae158ca40c2481f8a618a92e8cc2a108ca40cc481485632902c920760f862a500481b8c236742d9202a0f862a4c2481f8a632904018c9015862a4cc481485618a92c920760f8ca40c648228563258240dc2a03862a500562605610a948220903f8dc30b6481803e18a94018c9015862a4c648228563290471746e158ca40c256290563290319489015862a51c5d1b8563258240cc3203862a4c256290563658240cc2a10862a4c661240c232da4818c90158ca40ca521985610a948174a43f862a4c652240563290351207e29862a4ca521985618a9401207e29862a4d4481f8a610a9481909015862a500481f8663290240f4520f842a5208a240fe10a948204903f
  | 61, 3 => 0x86310b0481f8a618c4309207629862a50661240ee10aa4818c9015862a490330a84a18a9401206e1984310b0481a0662aa9481e0ba158ca40c6482185618a9401202a138ca40ca561485618b2401206e15862a4c6482185618a932958521584310b2481b85632e14816c5219862a4ba4c198c2329040160903f8ca410061240ee32902c1208a3f8ca40c2481985a18e15496c521984310b6480b03e18a940160903f862a50061240ee10c42c9206619862a5004c240ee18a92c1208a3f842a5205d1c05618a9309206616842a5206c2411a10a94818c9046842a520481b8c632902c148903f8ca40c252240ee3290311206615862a4b6481b8c232da48160903f8cb692061240ee18a92c148903f862a4c252240ee18a9311206615862a4b6481903e32902d9202a108ca40ec6124056330c319205215862a4b6480a84218cf54a00903f8ca40b6481f8a632902e8cc2c0f862a510481d83e18a92d9207e29862a4ba330b03e370c401206e158ca40f2481b85632902e948760f862a506481b8563290301482a0f862a4ba521d83e32904716c9019862a4c65b240c210c43092066168dc3100481986632903b1742a0f
  | 61, 4 => 0x8ca40ba521b85632da481746e1584310c6480a80218a9329207629862a51e481d83e18a92c124760f8cc30b0481b8c218a92e9486e158ca40b0481c05610a948224903f842a5205d2b8c232902e9486619862a4b0481c05618a92e94866198d9e490330a83e3290331745215862a504560a83e18a9401207e33862a502481b85618a93317452158ca40d2481b8c2330c2c1207e298cc30c2481d8a63290240ec5211862a4b6482203e18a9349206e308c98490330a80e2ac43c1609015862a4903b1484618a93096c9030862a502481986618a92d9309030842a5206c240c210a94818c90308cac9205d1b85636902e8dc5215862a500481f83e10c42c124760f8ca40d2481f8a632902c1206819862a4d2481f8a618a92c12068198ca4102632405610c42c1207015862a502632405632902c9206e158c97466150780e18c42c1206e30862a4b2481b85632902d9202c0f8ca40b052260ee32902c9206619862a4b6480b03e10a9481786e15862a4b052260ee18a9309208833862a4b2481986618a9240cc300f842a5208f240fe10a948198a415842a52058248fe10a948184923b8ca410661240ee2aa9481f49015
  | 61, 5 => 0x84310c2481a05632903a960903b842c9205d2b85618c42d920521984310b0481f80210c4309207600842a52048208a63658240d02a0f862a4b057240c210c42c12466198d960903b07802330c2e8dc5215842a5206c240ca10a94818c9032862a500481f8de18c440120760f8ca40f6480a83e18a941120760f842a520820a84d5290240dc600a8ca41005b2406610c42e8d02a0f8d96490330a83e18a94016c90199e465208e2e856330848200903f9e431528e2e85632902d9489019864215280240fe10a94821c903f8ca40b048230fe32da4816c9019862a4b6522406610a948208983b862a4b048230fd5290240fc520a862a52080240fe32902e8ec5219862a4ba3b148663290319202a008ca40c6481805618a9319202a0086310ba371485610a9481747e30862a4c6481805632b24816c90198638552801b85636902d9205219842a92058240fe10aa48184903b8c96c90150780e18e154a006619843112080240fe3290401746e158ca40ba451b85632902c120863f8ca40c248218ee10a948208903f862a5005d1b85618a92e9146e15862a4b048218fe18a930920863b8ca40ca481d8a632902c124760f
  | 61, 6 => 0x862a512632405636742c120760f8cc30c248198c218a92e958600f862a490331804632903612052158ca40d6481803e3290319205215862a4d8481485618a935920600f862a4c6481485618c42d920600f8ca4090331486e32902c120661a8cc30b6481486618a9240cc521b862a4b0481986a32903612076298ca40c6481d8a632902c1246e15862a4d8481d8a63290309206815862a51e481b85618a93192076298ca40b0481f80232903092076008ca4090351486618a92c1246e15842a520632405a32902c1207e308ca40c2481d8c210c42f0cc2a0f862a4c2481a05618a92c1207e008cc3100481d83e18a9309207600862a490351486632902c1246619862a4c648180a610aa481746e15862a4b0481f8c218a9309207630862a490331883e18a9479206619842a52086240fe18a92c1246619842a52065290ee32903a18c90158ca40ba431b85610a94816c901a862a4ba431b85618c43092066308ca40ba561486632902e8d02a0f84310b0481986a10a548238ba15862a4ba561486632902e8ec600f862a4ba340a83e18a92e8ec600f8ca40d6481486610a94816c921984310b0491b85618a9359205219
  | 61, 7 => 0x862a4c6481486618a92c1589830862a4b0481d84218a9240ec560f862a4ba371805618a93196090308ca40d4481d8a632902e8cc6019842a52060260c210a9481709019862a4d4481d8a618a92e8cc60198d96090370a80232902e8fc5215862a500481d86610a948188903b862a4ba3f1485632904096c90198633d5263240c218c4401206e158d96090330c80232903a160903f8ca40e861240ee18a94096c9019862a504481b85610a9319202a0386311004819866330c2d920600f84310ba370a80218a941120661984310b0481d84218a5471609015842a5204a1b8c218a9449206e158ca40c0481486618a92c1208c37862a4c0481486618a943120760f862a4c256240c210b2481206e17862a490351803e10aa4816c90198dc30c6481485618a93292066308ca40f4481985632904119466158ca40ba571485610a9481287e29862a50465198563290319205815862a4ba571485632902d9208619842a5206c2411232902f0cc2a0f862a4c6481605610a94816090408ca40ca601485610a94818c9044862a4b648218656490240dc2a0a842a520481f8ae32904498c9015862a4bc330a83e18a9329805215
  | 61, 8 => 0x8ca40c2491985610a94817c903084310b6490a83e18a9431206e308ca40b6480c80236742c1206e1584310f0582405610a92c1207e03862a4c24919856370c2c1206e30842a4c2481d80e32904718c90158ca40b6481806618a931920600f862a4b6480c80210b2481286e15862a51c632405618a92d92060198d9d0b048198661c90471609015862a500562406632902d94898158dc30b0481f8a618a9258cc2a0f8dc30c2481d8a618a92d94898158ca4090371485e18a9240dc52178ca40b0481f8b2329030920762c862a4b0481f8b218a930920762c8cc3100481b85610c430924661584310b6480c8023290359207e298d96092330a83e330c401206619862a4903b0782610a9481f49015862a4d6481f8a618a94392066198ca40b0481f8a618a930120600f8ca40943b1483e3290411802a0f862a4b0481f8a632902c1207e328ca40d8481486618a9250ec520f842a520782e85632902e8dc2a00862a504600a83e32903192052198ca40b0481d84210a9481207230862a4b0481f8ca32902e8dc6015862a4d8481486618a92e8dc2a00
  | 70, 0 => 0x8436956908e16090229096090158436952918e1b49015853695290
  | 71, 0 => 0x842a5204a1850e10d32c12238ed54a009146843695290894219eb848429b4a94800610ab482002b3c8433d52919c4219e9e2c4713c802c05638a9348a4031c6d2e120588433d52910ec2188bb240c210e64f1606108679cc902284369529015421eccf488a610e1699602b1c79aa4b0298e33d709040421c2cf2c08a10e86e240910870aad20298e278b0520ac7170581d8a610da55a402b0879b1052158e3693c580ac2204e61485610e1620742b087733d52298e34cb0480ac719e582408a38ed548a403087933d20588438552970ac21a4582408a10da5c288b10a7eaa5202990aa4b0480ac2188b84005610d32e9602b1c5c2c4b0298433cba581147e10cf2405610da5924003087333d3c308ca70c2480ac713c5b1485610c42e8742b2a72a40b015843e5c2900acbe38902c0c210a94b9742b086b16090158436988b80ac219eb84813a10dc4821891087438520158436952914842952902c0c210cf2c07429085a2410c48
  | 71, 1 => 0x8433cb04918421a0580e85610a5481742b0a67aa520296f2c920480ac713c691485610ff74240910859240ba3084345569014c71c2902c0c210fa480a4030876b3d7080953fd20480ac2152912c0c210da4f2002b0862278b0308436990902c47120803492210fc2c1202b088233d5229752a520481842204c4148564ce554a402b2667aad20298433d9090404219eb84aa0210f467a40532a91960901584369205a0ac21dab8510a65cda54a40911c5c264b01584345709040421b49e4b16210cf54a44611c4f1609a298433d889e184712258148563890348a403328ab3cb0159336970902c4219eab488a610cf54a78c6cf54a451c298a3456a9014c21986d2405610cf4f25901339333cb01590c20b0480ac299aa9480a638a9401a4911567aa5200184369446924421a090400564cda4f1602b08742410c48843f5cc9e14c716269240a638cf55a40532f8ab3cb015843313c581848520582405610e6369202b087fb712048
  | 71, 2 => 0x8e3b4b0481850e2acf2c12210cd54a4452c154a4090308433d5a9014c21c2c4588a610da6228891266d2a52001843492086244715258240fd9e9e47160610873348901d90b4cb0480acf99eb84e0a62ae1679602b0874395529092c70901d0ac29b4902c05610c45897453398433cb04884369529100c7170581486654e554a402b1c34960901d85341529014c70b0481988a2ad22c1202b0867aacd2298533d20800ac299ea94ca4210cf59a40531567974b0158433d529414c21ccb8510a610cf641603b086d2ad20298e2813c580ac71b4a94800610da5c240c32a6d2e120588e3c4b0290ac7204902c0a610ed67aac5319862009015843854a900ac219e5a0e85610fd54a44532f95240b015843856490184219eaf480a610e65da785308659609015843915290244219eb8401a610d2349203b0867b1556298434cb04811470b0481103e10e854a410508692e0b03084310da480ac21a6582785610da5c2410108679609e22
  | 71, 3 => 0x8433d22800ac70b0491485610cf54a6523156996090158cb3cb0481fc21a6b82c056551c4f1602b1c70aa520308433d705811421c6d32c05638a24b12053086b96090158440db4902c4559e582785610da67aad211c682a520298436988b82c421dae65c0a639082c120450854a792c8084369a49e2c421a6d22c1224ccf59278b1086eaad202995369529000c219ec45c20210cf2c0c0051c4816090228433cda6924421b4a94f25a10cf54a4453086b33cb0489933cb0480ac21b4bc481624b0867a7861086d2e1205b843695690244219e7f2405610e7369202b0868aa538808434d529e2c421bab84820210e72c1202b086516090158433d789040451bca9480a610d32c05403086796044018533d649014c21d0d2481225ecf369202b086d2a5200d8533cb01d0ac21b4b85124210cf2c0782b086d2e138588e2a4b0481149a389e2c0567cdd5c240530873b3c901567a38da480ac219eb84e201c2b2480dc2b1c482009030
  | 71, 4 => 0x843b5a0a914c220ccf558a610d62c120451c4f1606015852a520800ac21fabb4f0a610cf5c25cb1088133d20808433d649114c21dab84820210cf54a750108679a43a018a3696a9007c21b4c85c16210cf62a405308732a546298e3f5202900c21c0b8480a65f146d2a5210a70aa5202984419b4b82c4219ea32c0c214da54a402b0875aa452018434cd2480ac219ec85c2024ccf5d240b13495240b0158433cd248114f9b4a94e122110667ae101438e2e0b02984379529e2c421b4b24f16238bb34920530876b11004890c70b0480ac259e58240c2610867960613c8e278b01596c21a6580acb610cf2c08a10cf59279011c4f1603a15844059e58184219ec5548a610da55a40b1086d278b04d843492c8024421a6582692210da489602b086d240d2018e2c4b04818421b4a94e186386d240742b34952a4b015843b5882900c21a0a9488a610cf55a410108679609e4d8e160901d0ac219e9e4013610e65c1a4530867b115629
  | 71, 5 => 0x84341206914c21b4ab480ce39152c1202b08622c50048842f1629014c21ccb84820210cf481a053156933cb0488e258d24814c219e58240be10e854a40bb08733493c2984398b048114219eb8481b610a94817445086d2ed44488433d3c86184bdb4902c1364b1c4f0a42b086d31162488e2ed624814c21cc9e4005610cf482180308733697090843713c58184215690348a5bcb248160911c4f1a4b02997b3d208026c21b4ba4816210cf4f1b42b2a48160a415843cdcca914c299ea9488a654ff4816091086d2ad200f93b3d529014c6520632405610e65e2405308733693c15843cd9e5818421ccd32405610cf5d24101086d31152018e2a4d24818421cccf2408a2acf54a78b108682a4d229843b5569014c219ec4369222acf2c054030876a8890305c1c4b0290ac219e6d2405610cf549a0531c5cae0b02989c219e480ac71fa90401227cda5c240672e67aa53c2997c7120800ac2204da4816210d24f1a4531c76aa49030
  | 71, 6 => 0x843a17a90244559e692405610a948a002b0858a58ba2984399c29018421889e4005614cf549a453308e16052158433d5690154219ec40e8067d086d2e121448e240b02984331569014c29b4a9480a610da55aa5210867af920808e404b0290ac21fccf480a638da54a78b11c48200ba1584385529114b3cf058240564d0867aad21086d2a522158433d529700c21b4c44f0565b15679602b0869b1090159338564900ac219ec42408a10e64817461087ebb50048843e9204818429dacf548a63aa92c0a42b2f679609a1d8437d5290184220cda548064258240742b0867ae0d230843e59e9000c2170b1482022acf2c13491085ea410c488e430b048184a9caa94816210e6511206108662e12080932c9205d0ac713e9e2c0a610cc2c12045086d2e16290843a1c2a9484219eb7481622acf5c1602b087ebb4520185345529014c219e9e4d962891c54960530870aa5202297c70b01d0ac7152802e85610da62240031c481a49030
  | 71, 7 => 0x67a38b04811455cc582405610cf55a403b1554a40ba15843b5cc48184713c992c05610d154a44530867960a04884369529e404220acf548a614da54a4091087337120488e16090240ac71e6581485638e12c0742b0870b112c2984409629014c999ea9488a610cf5c291211c5c200b015843bd70902c455cccf2405610e6349203b085f96090158e174b01d0ac21dca9488a610c44b174533d8e16090159d4219e902c42188a2240c210e85c240b1146d2a520378cb74b0480cc219e9e2c14e32902c1207f0a67a40d2298ca40c2481dc71b4b82c05610da5c2408f2f8433cda158438562901842204e6480a64cda54a78b11c369205215843d59e9014c7178581485610ce54a4053086e240d2488e28cb0290ac219ebf2405610e158a58531c5416090158436944962447520581485610da5c278b11c67aa52229843a19eb848421fcab480a610da682a5210858a40ba3084310b04811471c29040056389e2c0c0530867ae13c80
  | 71, 8 => 0x8e408b0290ac21529e4d9625ecf48160a7348e1603a1597b9552900ac9610d32405610d2369202b1c48200a41592c219e48114219e6f36854e258240742b0a6d2a52058842c520862450210cf2c12210cf62a44531c5c1a452158434cd258244219e6d2e8562acf621202b0867aad203084359a658244719e9e2c0c214cf54a4101086d2a520058433d3c8034c21fac44012210c45c160610a67b1152298433cb04811c21a49e2c0c19eab4823852cf54a411a298433d529e4dc21b4a9488a610a948218030854a4090318433d4a9000c29b4cf54a41b4902c1346f08732410c4897b4cb0480ac559858240565ecf2c12045086e2c520486d2e1208e2c4862a58240562ae154a402b1c5c1609a29843f5882900cbd9e582785610cf622e0610a6eaa520298e254b6290ac21d0903492210d854a4002cf5c2411c808439da6480ac71da8024056790867aad21438e160901d8e2acb0290ab4d1c58240566b1c2c0a42b087eb692001
  | 71, 9 => 0x852a5206914c21b4b14b12210cf5e2002b268e2e0b015843693c5818429b4a94803e10dd54a44530874395201584369569000c219e9e400c1b4a948238030a76aa52029a2421b4902c471fa90240c212cf401202b087eb412029843719e9e2c421baa94f18610cf481605d1c2c1204c15843ad52481847120581485210da54a40c7448433d20808436952912442a0ccf548a632902e8dc2b086c96090158436988bb24421faab480a64258240a42b1c4e96052158e3f53c5814c70da582405610e8482082b1c2c120441da1c219e6d244219ea14f1628f086d2a52108679609025843d9b49000c70b04f0e85610cf489a4530877aa520018533d889014c70b0481005610cf2c1204f1c5496052148433d589014c713c58148662ac42c1202b25843697090a2c219eb8484f9baa94f0a610ed62120610855a40b030843859e6d0ac219e732405610da4b1a4912a4f1605215843b52c8024421a2a94f16e10da54a40191c679b49015
  | 71, 10 => 0x843fdb49000cf238b82c05610cf4f16c611c5c1603a158e2a4b4290ad0e389e2c0a614cf54a40550a662a52029853f59e9014c859e582405610cf5f96091268533d52909547170580ac21e6a94b0a610fd769206108622590048842a5208003c21c0a94f0a610cf55a40531c3692066158433d889114c962acf2405610d35c240b120679609015843f5b89024421f2cf4f1622acf3496091086d3497058843993c6914c21b4c44b12210da54a400f0a67a40b0308434d3c580ac219e9e2c08a10cf5924055194816c901984369529007470b01d0a806389d2c1202b086d2a522588433d5c9014c21b4c44f16210bb511206108699b490158e1b4901507c70b0481405610d36216091448433cb01d8433cda48114661858240c210d32c1202b0867960902285369529019c70b0481105610cf54a450108679b49e15842a5469614c219ec44f20210b14b20091194e1609019752a5202900c219e9e4316210cd55a4053086d33d5291
  | 71, 11 => 0x842ed208624472106d24056671c2c0a42b0a67aa5201d8e3b5705814cbe10d32c05610cf54a403d0867aa5262997c219e5811421a4cf3692210cf4ea002b0a7b33d20298439978290ac21b4a94800610e6518a42b1c2c120522284369529119c71206d24056330c2e8a42b08742e1208084349706914c70b04f14856389e400a42b1c84278b0308e1a4901d0ac21e2da4816238b82c0c02b086db6952904f1c4b0290ac219e7e240565ee154a406108732a53c8084409b4580ac21d0da5c24210f167a41010854a44d22985421b4a948421fae84812210cf54a78db1c4816852158433cda1500c716c58148565b1c2c0742b1c4f258b02984399b4a94f421b4a94883e30cf2c1202b1067aa52029a1470b0480ac219e702405638a9369202b0876aa5222984354b0480acbe58cf54a423858269203b1c8620090159a39552900ac21a0ab480a610cf54a48530864ae1205860aa5202900c714469240a610ed69200910867aad3290
  | 71, 12 => 0x210cf5da79011c54a64ba158433d709028c21f2902e85610c45e0a42b086228c52159bc70b0290ac70b04f240564ccf54a40550874240ba158e385529040465385d0a83e4d19481742b1c5da00901588b3d529014c84b0481985638582407c2b0864aa520018533d5290184219e9e348c210fd6212061086daa520018ab3d70902c421bca9482025b08679b42b08742ed20488e278b0370ac219e733692214cf55a40531d67aa520298433d529115421b8b44812210da54a400908679ccb0489333d649000c2198a9488a610f3730a42b08733843a15843f59e9114c219ea54f16210e6692e053268433d52918433cda4d244b99eb8480a62acf4f1602b278533d52908436920580a49638b81485610e65c2002b212c1202a0f8e2e0d25814c21cc5d0e8562acf62160910867a4100148433d706d0ac219ea94d2462acf2c1202b0867a44b03084399b4b80ac21a6a94800610fd6d278b13c8533d5290
  | 72, 0 => 0x862a51e48148564d0c549745215a1c6610902e8a618a9401206e15a1c3210a92e8a618a9401206619a2c3152802405639194817452158cc212058240fe330848184903b8e431525d14856190854960903f864215261240ee37192d9202a0f9246610901485610a9480a414019243210a9148564d1b8c960901586421528240056510c842a4ba15862a4b6481803e3719309206615842a5185d148564d0859240ba15934315258240c235084816052158dc64ba330a83e3d1c549745215862a4c248198c2330848200d2488642152803492233084818c90158cc1d20481485619085498c90158ca40b6481486619075492052158742120582405618a92d92052199f4652069240a619085917452158cc212258148563308481a452019f4315269240a61908549a45201862a500481d83e10a9480a410078dc32105d1485633084ca40ba158cc2120822e85633084812852158642152992e856190854a08ba159342152902e8c219085492852158ca40ba371485618a92e8dc52158dc66105d1485610903a174521586c2952581485610a948200903f8dc213c581485619085296090158cc21205d180a61908549746029
  | 72, 1 => 0x86421f25824056330848174601586421525d180563290471745215862a51c5d1485653084817452158cc51205d14856791984240ba158a431525d14856790c842a4ba158cc21205d0e856471c481745215934215290410561908549743a1586421ec5d1485637082c1203a158dc64b0481d83e3290319205215862a4c648148563308482085215864215282148564d1984240ba159343210a92e8561908559605215934652058290562f155496090158cc32105d148564d0c54960a415842a520371485e190854a1900488cc220c5d148564d0c54a00901586421885d14856590c5496090308cc2120802e856190854a00ba158cc21205b2406619085496c90198cc21205d290568b0854a4104158cc21b4902e856190854974a41586421b4a92e8567d194817452159f431525d1485610a94818c9030854215290348a633154816090158ac3152582405637084817452159fc65205d148567f0c5497452158cc21205d1b856109045960901597c2152901485e1908549746e158cc2120581481e19085496052078dc21525d148562b086216090158d429205814856329047920521593465205d148562b0854a40ba15
  | 72, 2 => 0x9846e10581485637192c1206e158dc64b0481986618a92c1206e308cc21205a14856330848120521786421525a1485619085492052178ca40b0481f8a63290309207629a2c2152904312218a92c1207e29862a4c2481d8a61b0854960521597c65205d148565f0c549745215
  | 73, 0 => 0x842a5208e319202b0c54a0cc2481985610a94816c90300cc315258240fc7629842c920481a8541f194817476290a83e10c42c1206619004215290401589019862a4ba3b148541f19481d0b0481d83e10a94816ca44c0ac6520582b9205215842a520481b8a42f1948200c2481985618a92c15c90290ac31885d198a42a0f842a52058240fc590c54a00c2481985610a948184903b1643152802612066158cc212080240dc2b1959240b6480a83e10b248174ac1507c6d205b240a42a0f864215280240dc2b1948184a4481985632da4818490330ac216490240cc2a11862a4b056240c01f0c54984a4481985633084820090330cc31c2a9400cc2a0f54a40903714854150854a40d6481f8a6190854a0090330cc215290439206619862a52080240dc2b0854a40c0481803e10a948160903f14aa52048198a4320a842a5204a1d8a41f1948200ba330a83e10a948208c01507c315290401206619842a52058240fc650854a40d8481486618a940174661507c2152902e8dc2a00842a52063240a4330854a40b056260c210a948160903b084215290240ec560f842a5205d1b8c02b0854a40c658240c232902e948661507c65b4902e8cc2a0f8cc30b048198c01f0c54974a4330a83e10a9481a8903b14c2152902e8cc60198cac92061240cc2b0855240b0481b85636903092066290ac215290401207619
  | 73, 1 => 0x842a52048198ac330855240ba330a83e10a948200ae480ac21529035920880f8ca40ba56148541f194817486330a83e10b248160903b1bc661861240cc52158dc30b0481d8a41f0c54974ac290a83e3290240cc521508c31525d218cc2a0f842c92058240dc610c5492066290a846329035920521507c2152902d9242a0f843855290318a42b0859240b0562605632902c120762c07c2152903c16090158ca40b0481b854010c549ac90290a83e18c42d920521507c652058240dc6015862a4b0481d8b01f1c54a40c6481485618a92c1206e150042152902c120883f862a4b0481b8c02b0854a40c248220ee10c42c124661507c652058240cc3200842a52086240dc2b194816090331806610a94818cba290ac65206b240ec520f862a4b04819864010854a40b0562906610a948160a848184315258240cc6019842a52063240cc61198617466290a83e18a935920762907c2152904312066198ca40b0481f8a42b1948184903b1485632904016c901507c315258240fc5215862a4c2481d8a42b1948160a44c1985618a94016c901507c31525829130661554a4090331803c150854a410c481b8c232902d948901507c65b4902d9202a0f842a52061248cc2b194820cc2481985618a92d948901507c652058240fc7629842a52063240c01f0854a40b6480c80210c42c1206e15004318861240cc5215
  | 73, 2 => 0x842a52058240dc2d0854a4094331803e10aa4816c901507c7152902c1207e298e2a52061240ec530854a4106481d83e32902c15898290ac315258240dc6029842a520481c8a42b0854a41044c1985632903196090290ac216490240cc2e0f862a4b056260a42b194816c90430a83e18a93196090290ac2152902e9307629842a52063240dc6119481d0b0481b85610a948160903c07c65205d198a43215842a52060260a42b0c5496c90430a83e10a9481a8903318431525d198a43215842a5205b240c83319481d0b048198656490240cc2a0f054659e903192052158ca40b0481f8a433194816090441d83e18cf5498c90290ac215290361207e299e4215290479202b0c54960903f1486618a92c120883b07c215290319207e29842a52080240fc2b086f2a52058240c210a948160ae520ac2152902e9206e30842a5208e2c1207f0854a411c61240ee10aa4818490330ac66185b240a42a0f842a520822e8dc2b0854a4094371485610a9481609037194215290401207e3b8ca40c256240a42b19481849043198563290240d4521507c2152902e8dc5815862a4c256240a42b0c5498490431985610a9481206e2b0ac652065240cc5215862a49035148541f194816092330a83e10a948174903f14c215290250cc5219862a4ca48198a42b0c54a3c90330a83e18a92c124661507c215258240ec1e03
  | 73, 3 => 0x842a4b0481b85407194818490331805618a9240ec520f044661880240cc2a0f862a4c24819854010854a411c5d1b85610a948184ac520ac659e902c1207e29842a5206330920611967a40c2481d8a618a93092066300ac21bcb2481609015842a52063291202b085496090330c80e18cf54960903f14c319ea9309207629843695290319202b0854a40ca521985610a948200903f14c2164902e9206e15842a5206a240fc53194818c90290a83e10de54a40ba290ac6e1858240dc5215842a52080240fc33194816c90290c85618a931920521507c31525b240a432158ca40ba330a83c010854a40903d1483e32902c1206e2c0ac6e1858240cc52198ca40ba33180541f0854a40b8480a83e18a92e8cc2a0f004315258240dc5815862a4ba33180541f0854a40b048220de32902c120662c0cc6520752c1206615862a500481d8541f086218490330a80218a92c120662c0cc65208e2c120760f8ca41025b240541f1b2c12066150780210b254a40c6480ac31528e2c120760f862a5025b240541f0854a4090371802210b24816090370cc318880240cc2a0f862a50448198541f1948174903b1483e32902c12066320cc652060240a42a0f862a4ba481d8a41f1948160903b1b8a610c42e8cc2a0f004315258240cc6419842a5205b240b0330c5498090290a83e10a9481207e29044315258240ec6e29
  | 73, 4 => 0x8ca40b056290541f194817490331486618a92c158a41507c31525d240cc5219842a52083240dc2b0854a40ba521d83e10a94818cb648184315286240cc2a0f862a500481d8a41f0854a40c0520a83e10a948238b6480cc2164902d920760f8ca40e85d198541f0854a4106481986610b2481206e1504421c2b2481606e15842c952902c1207f08592a52061240ee38b24816090370ac215290309206632842a52081240ec1f1948194ba331485632902d9202a0f0046552903192052158ca40b648180541f0868aa52080240ee32902c1206e290cc3152652e8cc5215862a4b6480a83c010c5496c90300a83e38a9481746e290ac315286240cc600f862a4b0481b8a4331b3a16090330a83e370c2c120663007c218890319205215842a52083319202b085924094330a83e10a9481849037184215290351206632862a50056240541f0c5916090371485610a948200903b1bc6520612c12076298ca40b04c240ec530859240c6481b85610a94817466150843152612c12076298633d5258240dc610c5496098481d8a610a9482009037184652048198a42e0f842a52061240fc53194818c90331485610a94819890290ac2152902c920760f842a520802b1302b0c5492066290b83e3290240ec520f044315263240cc5215842a52080319202b194818490330a80210c42d9202a0f004215290319208a15
  | 73, 5 => 0x8434552902d920610c5492866290a83e32902e8cc581507c215290401202a13862a4b048198c81f194816090330a84210b24820090370ac2164902c1207e378ca40c05d148541f0854a40c6482185618a92e8cc581507c215290329585215862a4b04819854210c54980ba290a83e18a9240cc561507c659e902e8dc52158ca40c6481b8a42b0854a40ba4c198c232902c1207e3314c652061240ec66298633d525d1b8a42b19481a890331485610e154a40b6290cc315263240dc5215862a4b0481f8cc530854a410058240fe18a930920763314c21529040184903b842a5208026120770854a40b048228fe10a94818490330b465208e2c1206e15862a4d448198a42b1c54a40b6481486618a92c1206e3007c31528e2c1206e15842a5205b240dc610c549849033180a618a94012066190ac2152902c148903f842a5206129120770854a40c4481985632904716090330cc2152902d920640f8436952902c1207f086d2a52061240ee33084818c90290ac31528e2c12066198ca40e861240cc2b0854a40b6480a84232902c1207e2907c3210a93192052158ca40c2481d8a41f194817490371485610cf54a4100481fc315258240fc520f862c8b048198c01f0c54984903b1483e18a92e9206e290ac21529044120760f842a5205b240fc53086216090330a84210a948174661607c315290319205215
  | 73, 6 => 0x8ca410058240ec1f085498490330a80e32dd4816090290cc652058240cc2c0f862a50058240ec1f1967a40b6481486610de54a4100480ac315258240cc2c0f862a52058240fc530c54a40c2481d8a610a948200903f07c319ea92d92052198ca40b052240ec1f08592a5205d1b85632da48160903b07c21baa9481849030842a52069240fc530854a40b0481a06618a92c148903b07c6520762c1202a0f842a52081319202b1b8618490331485610c4481609037184319ea940120760f842a52059240dc2b194816c903b1483e10a92e8cc2a0f01c6520481b8a42a088ca40c248198b02b1970a40b0371485618a92d920762907c6552902c1207e298caa52061240ec530854a40b6480b03e18a9240dc5215044315261240cc58158638552581b8a42b0854a40b052260ee10a948184904419c2152902c9206619862a4b648180a41f194812066290c82232e14816066290cc216490309206e15862a4903314864110c70aa4b0331486610c42c120661607c2188902c1207e29843112061240ec530854a410661240ee32902e9606e290ac315248198541e09862a4ba48198c01f19481d0b6480a83e370c2e8cc521507c31525d2c0dc5215842a52080240dc331959240b0481d83e329041174661507c6d2058240ec520f842c92061240cc33194812866290a83e18a92c1206e331843152822e8cc2a0f
  | 73, 7 => 0x862a4d2481d8a41f0870aa520801b85618cf5496c903007c2164a94816c90198ca40c2481b8a42b0870aa520801986632902e8dc66290ac315261240dc52158aaa520782c1202b085496c90150780e18a92e8dc66290ac215290401746e158ca40c248198a4330854a40ba451b85610a94816090431fc21529030920863b842c9205d260cc2b0c5496090441983e18a93092066290cc215290329207629842a5208f240ec1f1948160903f1b8a618a9309609033184315258261206630842a52058248ec1f1984240b0481b8c210a948174a4370ac21b4a9481746e15862a500481b8a42b0c54960903f1b8a61908549609037184318858240ec520f842c9205b240dc2b0854a40b0481c056370c2d920521507c65205d1b8a42a0f842a5205d290cc3319481a890331486618a9240cc600f044315280240cc52198ca40c661240a42b194816cb0481486610a948208ac1507c31525d1b8a42a0f842a52080240fc670c54a40b0481b8c218a93512066290cc215290409206e158ca40b648160541f0854a40cc5d1485618a93198490290ac31525b2c12052198cc212058240fc530c67aa4c248198c2330848184903b14c31525b240b02a0f842a5205b241101f0854a40d2481b8c2190854960903f14c3210a9309207629842a520481d8a4230854a40c25b240c210a94820490330cc2152902d9309030
  | 73, 8 => 0x862a51c5b240541f1948200b0481986618a941920661507c652058291206e15842a5206b240a4330862240b6481486632da4816090370ac6520612e8cc5215862a50058240cc33194817498331485618a92c14890370ac2152902c15c9030862a4c25d198a42b0c549749833148563308481746e290ac652058291206619842a92058240ec1f196d240b0481986618b24816090370ac3210a92e8dc5215862a4b052240cc330c67aa500481b85610a948200903f1bc65205b240dc5215843112080240ec1f0859240d2481b85632902c120863b07c31525b240dc5215842a52082240ec1f0c54a40ba371485618cf54a0090330cc3152582410c760f8ca40b648198a4330c5496c90331486610a948200b6480cc65208e309206615862a4c248198c01f3c842a5208e2e85618a94718490330ac6564902c1206e158da40b0481b8a42b0854a40b6522406610a94816090461fc21b4a94816c9019862a500481d8cc1f086eaa520802406632903196c90290ac6564902c12066198da40b048198a433194816c90290c83e32a9481746e290ac661858240ec520f862a4c65b240a42b0c54a0090331803e18a92d920521907c2152902e8ec52198c96090330a83c070c5496cb0481803e10a94818c901500465208e2e8cc2a0f84311205d1b8a42b0854a40c6481805618a947174661507c652069240ec520f
  | 73, 9 => 0x862a4d2481b8a42b0854a4090331804618a93096c90290ac31525b2612052159e431528e2c1202b0c54a0090330c83e32903492066290cc215290361205215842a5206b240c01f0854a40c6481485610c44816c903007c315269240cc5219862a52061240cc611970a40b6290a83e33084816c90290cc215290240cc521b8cb752061240a42b0c5920090330a83e10a94816090330d431c2a92d8a42a0f86421525b240a433086216490330a83e32902c12076290cc215290361207629862a4b0481d8a4330854a411e481b85610a94818c903b14c2152902c1246e158ca40ba5b148541f0854a40c2481a05618a94816c90290cc2152902c1207e008cc212080240ec1f0854a40c2481d80210a9481206a290cc318858240dc5215842a52063240c0530c54974b6290a83e10a948160903f184215290309207630842a52048198c41f0854a411e4819866190854a00903b07c2152902c1246619862a4b648198c01f0c621609033148655290240ec520f05465ba902e8a42a0f862a52080240ec1f0854a40ba431b85610c448184903318465c290308cc52158ca410058240dc2b1954a40b6481486610a948174ac290cc652058241146e15842a5205d1a0541f1948238b6480a83e18e15498466290ac6e1880240cc2a0f862a50058240dc2b0854a40ba3b1803e18a92c1208a370ac652079240cc2a0f
  | 73, 10 => 0x842a5205d1f8a42b0867aa52063240c210c44820090370ac315281240cc2a0f842a92058240cc3319481a490331803e32902c12086370ac2152904096c9019842a52082240dc2b0c549a490331803e18a92c12086370ac2188904012066198cc21205b240c01f1948160ac481486632902c120681507c6520582410c6619842a52082240cc331948160903b0780219085496c903007c214a90471609015862a4b056240a4331948160903b1803e18a92c120681507c3152582410c6619842a52089240dc2b0c54960903b0780232b248174661507c6d205d198a42a0f862a4b0481d8c01f0854a40b048230de10a94818090290cc21529043120760f842a520612b120610c54a40b6481803e10a9481206a3007c2164902c15c9015862a500481b8cc2b0854a40ca48198c232902c920661507c661858240dc521586310b048198c01f0854a4104651985610a948174ae290ac315259240cc2a0f842a52063240b02b0854a40b64821866330c2c12066290cc2152902f0cc2a0f842a52065300a42b0854a4112632405633084818490331842152902e958600f862a500481b8541f19481a490371485610c42c120681507c218858240ec1e008ca40c25b240a42b194816c9848148561908549849033184f23290471609015
  | 82, 0 => 0x22acf2c1202b086d2a520018433d569014c21b4b84816210cf5c24101086996090158433cb048114713c581485610cf369202b0867a78b0308e160901d0ac219ea9488a614cf54a40531c5c1605215
  | 83, 0 => 0x8e33d70902c0a610d267960901d6eaa52061240a65b086d240b0158e2a4b04818056791c481609015844199e802405610d05496052158433d64904012210cf54a4054298e240b0480e85610e86d2a5204896c219e904005610cf3692066158433d56901485610f667a4090308cc21205d1485610ed692a490298436920582692238cf4f1605215842a52a5b1485610c45c1605215953695290240564ca948160a41586421525d1485632dd2c1202a0f843493c58148565f2667aa520586eac920582403e10cf5c288b0298433d208026922790867aa53c5867ac0b0481d8a5bab0481609029842a520864012210da5c240b015842a53c992c05628da54a40660f8433d64901480610cf4f16066308433d529e2c076551c4816090158433cb01d0a806110670aa452158432552902c12210f667a78b0298433d3a582405610cf5c24100159e47152582405610cf5da78b0298433cda480a83e10a9482006e158433d88b81485610cf2c12050159333d52902905610a94b241004884369a4902c1224d19679609015842f520802405610cf2c12044158e2a4b0480e85610cf54a4520298e278b048148564ccf59240b048
  | 83, 1 => 0x8434570902c0a610eb54920521567ae11c581485610da4816c2a0f8433d3c902c0c25ecf54a40903084399a4a9240a610cf481685215842a5385d0a83e5ccf54a4090298433d6890240c24d0854a40ba158433d6c58148565b08679603a15843492069240a610cf4f258b02992c7152481485619086d16090158439952802405685086796090159333d70902c0a638a93496090298e240b0481805610fd5da40902997c21b4a94816210d04816052158433d526d2405610cf2c134901d8436938580a83e190867a00901567aa5208e240c1b4902c134660f842a520802905638962c12052158433d90a92c0a610e66d2a490158433d4469240a65f0867aa520809333d3c5814856790867ae0b0158433d38800a83e10da481a490158e3b55258240a62acf2c1203a158433d70580e85610ed4820090158433d529e2c0c210ed621205215842ad20581485610f64816090308436952902905610cf549685215a1c219e9e2c0a610bb4816090308437952902c1228d0867aa5202984419b4582405610a94e184521567aa53c8e2c0a610e854a4100488436964902c12210d2549a490298533d52901480639082c1203a15
  | 83, 2 => 0x8431152802405610bc54a405215842a546901485610bb5112052158439552901485638b1549609029843999e480e85610dc48160901592c215290240c210da692a52048842c5208024056330c2c12052158ca40ba330a83e4b0867ae052158433d36902c12238cf54a4052018433d7090308a610cc4820090158433d70692c0a610da622a490158e2ed52481485610fd6916090298436962902405610da5c240b0298e278b0290a83e10fd54a409030842a520800a80610e66924090298533d52581485610cf54a40a2488433d2086240c26708679605215842a538612405610cf5c2410029843b59eb82c0a64b1c4812052158439920802405610dc481609030843693c58148565ea94816090308434cb0481485610e154a4052018e240d258240a610cf2c12052228436952900a80610b4481609030843f5b4582405610cf481b49015842a520821485610cf2c13c52158433d3c801485610cf54a40902a843f5529e2c0a64d0870aa520158433cd2480e85610cf64240b02984399b4902405638fd4812052158433d70581805610cf5c254b0298ab3d52902c12210a94e200901592c219ea94f0a55290471609030
  | 83, 3 => 0x8433d3c5b1485610a94b17452158433d70a2480a65b0854a4100158436970902c12238a94f16052158433d709c2c0a610bb54a40903097c219e902c0c211066d2a490158434552901480610f967a4090159e421c2a94805638902c12060298433d70904012210cc2c1203a15843cd52901485610da4f160901596c21b4a94805610e154a403a158431120802405610cf54a8cb029843a19e902405610cf54a64ba1584385b4a948161b4a9481849033842a520822405610f670a40521568aa520481d8a6250867aa520488433cb04f2405610fd7692052158433d3c802405632903092066158433d88a2240a64ccf54a405201843355290240c210b854a4100158e2d4b04814856790854a40ba158e36952902c12210e167aa520808436988902405610e62c1203a158433d76802405610a9481743a158433cb0480f85638cf54a410048842a52a801985610da54a40ba588e2a4b0481d8a610f64817452158436970a94805614cf4816052158433d52911480610cf4f1606e158e278b03314855b4b0481609033844059ea92c0a610cf54a41005d843496290240a610da54a88b0488433d20862405610cf5daa53c29
  | 83, 4 => 0x8433d88b82c0a610da58240b0489333d52902c14a2acf2c12052158434552902d8a610d267a78b0298642152802405610ed67aa5004897b8552901485610c42c1203a158433d529e480c210fd7312052158433d60904012210a9511a490298e27920581485610cf4f200b0158433d52691480610da67ae120588433d529e4c96210a94e2002a0f8436952902c0de10a94b96090158433d529e4b0a610e154a4060158436952901480632902d9202a0f8438552992c05610f367aa4b02984345529c2c0a610cf4f160a4158433d70581d8a610dd5c240b0298433d5290400de10cf54a55004870aa5208e1485610cf5e240b0298433d20582992210da67a78b0158438552961485610d054a4052158433d48902405610ed54a8890298434d9e582405610ef4816090158439552902405638a94c96090158433d7a904012210d154a410048843e520582405610cf5c240b629843b59ea91480610cf55a4090298433d6a90240c210cf621203a15842a5205d180564cda54a40b0488441952802405610e84816090158433d70b12c0a610cf54a5c90158ca70b0480a83e4d194816090158433d5290148355290471745215
  | 83, 5 => 0x8439976481485610cf4f1a45215843f588481485610da481a4b04867a38b0480e8565f1c549605215843859e902c0c210d854a409015843b58858240a610da54a4090019f33d529c240a6471c2c12052158436952902c14a38cf48160903084345529c2c12210cf48200d248843755290308a610fd6d2409015842a52086240c210cf59278b0298437152902405610d24816090308439952902e8a638a92c12052198433d529b4812210cf54a4100528433d205d2c0c210d24b1609029842a5206d240565ecf54960a41597b6920582405610e654a8890298433d70992c05610cf55a40b0298433d4458240c210cf4f1609a298436952903092210cf4896052158433d20691480654da54a40b04897b3d20802405610cf54a70c229843715290240c210a94f240b030843456a5814855b490471609015843692c582405610cf54a00d248842a5205a1485610d2549609030842a520481485e38994816090158440952901485610a94f258b0298433d6269240a610da54a41004867a411c802405610cf4b20090158433d70904016210cf54a54b62954a40c2481d8a639084f16052158cc2120802405632cf2c1207629
  | 83, 6 => 0x8436952902c00610cf5d240b0298433d2a58240c24b08679203a158433d7090400ce10cf55a40520f8436952902d92210cf5c16052198433cd2582407610e667a7852158433d52904000610d32c12066158433cb0481988a38fd4816090298433d88a91480610dd54a410048843855290180a610a548160901597c219ea9480c25f1c4816052158433d529c3092210b24816090308438562a9480a610cf50278b0158436970902c03e10da54a892048843699ea9480067ccf5c2406629843c59e581485614a948160521597b3d5258268a610da54a70b048844099e902c0a5bca9481205215842a5205d180a610ed5c240b0298433d529d2c0a638902c12052198433d70904003e7cdd54a40902997b3cb0480e85610a9482189015843455258240ee10dd54a4052018433d52952d92210cf54a7100488434cb0480a83e10cf52a409015842c552902e8a610cf2c120440f95240b0481485610fd6924090298434552902d9225ecf48160a4158433d6490240c228cf5aa40520f8433d90b82c0a610a94da40b04892c21b4902405638b52c0a42a0f97c519ea9480a610e670aa52029844199eb82c0a614cf54a405215
  | 83, 7 => 0x842e162902c0a668e154a40521584395b4902c05638e154960521584385529948055b4a94823890158433170902c0a610da54a589015844199ea91480610da5c2a520588433d8890401224d0867ae12058842a5205d240c1c2a9480dc52158433d529d2c12210cf48218b048843995269240a610cf5c2a5208059240b0481b85638a92e9605215843313c5814856590867aa52048842a548902405610a94ca40ba158434d52582405610cf5c2c52029842a520822e85610cf549609022934219e9e2c05610c4589609029842a520631485610a94812852158439970902c0a610cf54a550033843692058240c210cf622405201843d920802405610d154a4100338436988a92c12210cf55a406629843b5cca9240a610a9481205615842ed20802405610c45d92052158433d2080240c210ed679609030843993c58148559eb2481206e158433d88a94012238a92c120760f97c2152902c0c210cf5da8890298433d5258240fe10f66d240901597b3d2058268a610dc67a40b0488437552903092210ef54a4090158433d20824005610e15aa4052158433d88b1240a610da5c240b0338e278b0330a83e10e667ae12029
  | 83, 8 => 0x8433cda480e85610d25c1605215842a520632405610cf62160901d8433d4490240c210a948174b0308433cb0480e8564ccf54a78b0298433cb0491485610cf54a71000f8cb3cb0481d83e10cf4e16090308433d52972c1222acf2c1202a0f843859ea9480c210b2481745215843b552904012210cf5125890298e38520581485610cf5c278b029842a54458240c210e570aa52015843456a90148565f2667aa4b015843815290240a638cf54a409030842a522581485610a9481a45201843419ea9480a65ea9482009015843113c581485611066d2a4b048843e59e902c12210d254a4090306d240b0481b85610da54a40c23384369529007805d4a9481205215843992069240a65b086d2a520588e2e0b04814856110667aa500488e240ba581485610d254a589029843693c902c056871c5496090298434d2058240565eda54a4090158433d20582408a10ed54a4052019f4219eb8480a610fd76960902954a411c80240565b0867aa520808433d56a9480a610a94b20090158e33d529e2c0a5b4a948120760f8433d52911485610cf4f24100158e288b0481485610e154a4090308433d889e1485610da62240b048
  | 83, 9 => 0x8433d3c5818056691c481605215843719ea94812210fd589609029843fdb4902405520712c12052158439952904012210cf54a4054018433d20802406610da54a78b02967a791c581485610e84820090158433152901480610d154a40903b843f59e90148064d0867aa520018433d5290369224ccf5c16052158e240b0371485638952c12052158433d529e400a610fd5d9205215843455290240c2389648160902984399b4a94812214cf54a4090298433d609e2c0a610e86d24090159e4219eb8481619ea92c1346e29a1c219eb82c0a65ea948160a4158433d70902c07610cf5d9a490298436952902d83e5f2667a40b0158433d2058180062acf2c12066158437552904003e10e154a4052199a471525814856790867a78b0158e2c0b0481485610a948120600884345529e2c0a610cf2c1206000549c4b0481485610cf4816c90308433d3c580e85610c94816090158a33d52901b8a610e1592405215842a520803492238cf5c16052159f3695290240ce10da54a70b00fa1c712058240a628d154a40902997b3d52902905638a92c0dc52158433d7090238a610da54a4066018433d6258240c210b1481a49029
  | 83, 10 => 0x8433d2069240c1bca9481609029842a52061240ee10d354a409015843b52c58240a610cf54a4090228e16090290e8562b086796090158e240b0481b8564b0867ae120298433d529e4012210a948218b048842a52061240c210cf4b1a490298e2e0b0290a83e38902c14852158433d4a902c12211066796090308433d52901483210e56d2a520158ab3d2058240564b0867a7852159f421b4a94812210cf5dac4902996c219e902c0c2490854a405215842a52080240ee14cf54a40b0298433d3c692c0a610fd621609029843696a902405610cf54a40903f8433d529e2c0de10a94820090308433d52901481610da54a40903b843f5b4902c12210cf549a49030842c552904012210a94820900158e2a4b0481b8565f086d240b015843695290240c210cf5cae0b0298433152904012210fd67a4100488e2a4b0521485610cf5c240b03068ac92048198559e902c1346e2997c219e904005638a92c12066198436962a9481222acf54960901567ae1208e2c0a610ed67aa490308434570581485638904012052158436920582406610cf54a78c2298e3b4b0481485639084816090308a38552901483d82a9481205215
  | 83, 11 => 0x842a54496240a59ea94823852018434920802405632cf2c1206e158e16090290a80210e667a409030a1c21c2a9480a638902d9205215a24219e902c0a610cf54a78b05267ac92058240de10c954a409015844059e581485610da67aa53c588433d20802e85610cf54a912048843d9b4902c12238a9401609015932a5205d1485610ef54a40b0488436944582405610cf54a40c6298436976902c12232cf2c12066198433d5291240a638b12c120521584385b4a92c05610f667a4100488e28920481485610dd54a78b029843a152902c1224ccf5924090158e2a4b05224056870854a40ba298433d76904012238da549609015842a520582408a389c2c1205215864219e58240c210cf54a78b6298433d88bb240a610da54a4090478e38552901485638b82c0cc52159e4219ea94800610a94f24100158e2a4b0290a80610cf4fa78b0296d2a520481b85610cf54a403a018437952901485610ed48160903070ac920330a83e8f0867aa52029a24219ea92c0a610da54a78b048843d99e90148065f08679603a158e2a5205d1485610cf54a00ba15843a19ea94812210dd54960901984369529e4805610a948160903f
  | 83, 12 => 0x843f5cc90240a610da54a4090199ec219e582405638ed5492052158433d52912c0a65b1c549605215843312058240c25ecf54a4100488433d889e2c0a638952c0cc52158ca40b0481d83e10b14b1609029843699eb82c05687086d240b0488533d5290198a610de54a4090156d2a5208e2c12210da59240901597c9952902c05610a94816060018e2a4b04d240a610e154a5920299c4219e902c12210cf622a490308e24100582405610cf369205215a1c219e904012210cf58a4090308433d78581485610cf519605215842a5205b240c19ea94823900489542120582405610cf5416090158f470b0481485610e648160903084385b4902c05638b02c0cc5215894219e902405638902c14890158a421c2a9480a638b85496052158433d6296240a638da481609015842a52c902e8a610e167a4100158433d3c58180a64ce154a405215842a54490240c214cf54a40520f97c999ea94805610cf54a7900588433d529018005bab2481202a0f8a3455290198a64cb24816090158e240b0290a80610dd54a4090308e33d20802405610a94e160903084b3cb0481485610da48174b015984219e581485610cf55a405201
  | 83, 13 => 0x8e464b048148565ecf54a40b0528433d2a5b1485610d154a78b0338433d70994816239062c1205215842a5205d1b8562acf54a4090159333d2058290564b086d2a52048a2c219ea94812228da54a40900f8433d3c58240c25b0867aa520308431952901485610c44b1609029843b59e802405610a9481605207843f552904012210b854a40b030a1c219e58240765b1c4816052158433d5658148565f0854a4100158433d20864012210fd58a4090298433d3c992c05610bb481a490298436920581b85610dd581605215843692c902c12238902c13490298433cb0481205639085c16052158433d8890240c210da5aa402a0f843cd9e581485610e1679603a158e2a4d2481485610cf482006e158433d2a802405610d267ae0b0298433d5290319225f086d2a52015842a520802406610cf4b2410048843b544481485638cf2c1203a158433d8896240a610cf54a405207843f552901480610cf5c2a5203084371b4902c12210c45496090308e2e120581485610cf5c200b01584348b0480e8565eda54a40b048842c52058240c24ccf54960a4159336920582405610cf54a40520e842c920802405610cf2e9603a15
  | 83, 14 => 0x67a411c58240c1a2b24816090338cc212058240c210a948174a4158433d52901480610cf2c13c3a158436952902e85638fd2c12052158433cb0481005610cf54a44662984399c2901485619085496090308433d5258148524d1c54960901584399529e2c0a610cf4f1605219842ed6290240a610f167a40b0298437552902406610a94e16090198436920582905610cf54a410480843fdb4902c12210da5daa520488433d529e308ce11026796052158e240b6290a83e10e6481745215843e9204814856150867aa520298433d20802905610a9481a490308437d52901485610cf5c1a45215843999ea94f0a6390c2c12052158433d52911483e10e6511205215842a52c69240a610e65da409029844195258240c210ed6916090298e254b0481985610a94e174521584399c2a91485654da4816090158e270b0290a83e2aa9481609015843b55290240c210cf64278b0298433d52a04f1625b0854a40b0308438552901b85628dd54a40520f8433552901480610ed54a5890298e240d2481485610e65497452158438552901986610da4820090158433d7058268a67ccf54a786629843112058240c2110667aa49030
  | 83, 15 => 0x8437952902c0a6551c5496090158ca40b0481b8564b0867a409030934219eb82c05629086d2a52048843496258240a610dc6d2a5204884369529e48162710854a40b0488434d52902c12210c4481745215a1c2152904012210da481602a019336952902405632902c120661984369a4a92c12210cf54a4052048434152901480610da2c1202a008433d529e48202250854a4090158439970581485610da4816c9015843315290240c210fd67a4090308433d20800a80610c451120521584375529e2c03e10cf54a6520018e16090330e85610e56d2a520588433cb0481305687086d2a520488e270b0480a83e7d0867aa53c298433d20581485210e154a4100159347120582405610cf54a78b60f8433d00480a80210e1622a452159c4219ea94812210e158a40521597b3d2058240c210da5124090158438552902905610da4e160901584385b4a94805610cc54a78b029843999eb81485610cf4e9605215843f59e9e2c0a610a948200ba1584311525d148564d0867aa53c588e36952902405610cf4e2009015842c5205d1485610a94816c90198434cb0480e8563858240742a0f8433cda582405610cf2c120441d
  | 83, 16 => 0x8e42120802405610cf4aa00661584419525d1485638f62c12052158433d529e238a610cf54a7932158e38552902c0a610d267a4100488436952901b85610ed7312052158e2ecb0481485610e16224052158433d3c581803e10da54a5920486d2a52058240de10cc5c1605215
  | 84, 0 => 0x8e42152902e8a42b0c842a4b0481486619085916090290ac315258240cc600f842a5205b240c01f1b86420b0481485633084ca40b0480ac3210a94c96090159342152902c12061194816090371485618a92c1206e290ac66109e4816052158ca40b048198a4332f842a5205829056190854a78b0290ac315258240cc52198dc661058240a42b08481d0b0481485610a9481849033182a5208f471205215842a5203714854110883aa5204814856330848160903b14c2152902d9205219864215258240ec533086421525814856330848160903014cfa10a9481a49029864215258240c0530854a4100481d83e10b24816090370ac2152902e8dc52159f4219ea94c9202b258cc212048148564b0c842a490290ac6610903496090298642152692c120532f8ca40b048148565f0c5496090290ac652058240ec520f8cc212058240c02b0a842a520581485618a92c120762907c3210a92c12060158ca411c58240a42b0c54a38b0481485653084816090290acbe10a9480a42a08842a520331485c1f198a240b04814856791984240b0480ac5218a92c12052159e43210a92c1202b1984240b0480e856471c4816090290ac3210a92c1203a1586421ec58240a42b0854a40b0481b8c210a948160903f14c215290309207629842a5204814854151984240b6480a83e5f0854a40ba290ac3210a92d9202a0f
  | 84, 1 => 0x86421525b240a42b0c842a5205d1485637084816090290ac6610a9481745215934215290401202b1984240b0481b85619085496090370ac6610902c14852158cc212058240cc330c842a4b0521485619085496090330cc6e10a92c120521599c6610902c0a42b2c842a52058240c233084818490290ac6610902e8cc5215864215261240a42b0c842a4ba331485633084820090290ac3210a94012052159f42152902e8a42b1984240ba290a83e190854974521507c6610902c0dc52158ca40b648148541f0c842a4b0371485618a92d920521507c9a32902c12052158ac2152902c1202b26862a4b048148567f0854a40ba290ad0e3308481609029a1c3210a92c12053198424090290a822330870a40b0290ac652061240cc521586421524814854110c8438552581485618a93092066290ac7232902c12052158e4315258240a42b1984240ba5814856190854974b0290ac65205d198a42a0f862a4ba33148541f198433d205d14856330848160903b07c3210cf549745215864215258240ec1f288642152582405633084817490290ac21528c2c12052159342164902c1202b0c842a4ba481485610a94823c90290ac9a10a9481745215842a52080240dc2b2f8cc2120581485637192c120661507c7a38a92c120521597c3210a92c0a42b0854a410048198668b0854a4100480ac6610902c1205219
  | 84, 2 => 0x49a3308481609015842a5208e2e8a42b2686421525824056290854a40ba290ac661090309206615864215261240cc2b1986420b04814856330848174661507c3210a92e8cc2a0f842a520481485c1f0854a40c648148563308481a490290ac3210a93492052158cc220c58240a42b2d8cc212058148565b0c842a4b0290ac3210c42c12052158cc2170902c0a42b0c842e1525814856330848200b0480ac3210a94016090158cc212058291202b148433d52992c12233086d240b0480ac3210a92c148901586421b4a92c1202b3e8ca40b0481485618a940120661507c6610902c0a42a019f4315258240a42b26842a5205829056190854960521500c6610902d9205215
  | 85, 0 => 0x8cc212058240cc600f842a5205d290cc2a0f8436952902e8cc2a0f862a50048198a42a0f8ca40b658240a42a0f864215258240cc600f842c9205b240cc2a0f862a4b658240a42a0f842c95290309206615862a52058240cc600f842a52081240cc2a0f8cb752058240a42a0f843455290401206615842a52069240cc600f842a520582410c6e158cb3d205b240a42a0f8633d525b240a42a0f842a520582b1205219842a52058240d02a0f842a520582410c6619842a52058240ec1e00842a52058240ec600f842c952902e8cc2a0f842a52080240dc66158ca40c258240cc52158ca40b04c240cc5215862a4c258240cc5215862a4b04c240cc52158cc212058240dc5215843112058240cc600f842a52059240cc2a0f864215258240dc52158ca409033148541e088cb852058198a42a0f8cc212058240cc5219862a49033148541e08863855258198a42a0f864215258240cc5219862a52058240dc52158cb3d2061240cc5215842a52080240dc2a0f8633d5261240cc5215842c92061240cc2a0f842a52069240dc52158ca40ba58198a42a0f862a52058240cc5219842a520612d9205215842a5205b2612052159e4215290471609015862a4ba58198a42a0f842a52080240cc320f842a52069240cc5219842c92080240cc2a0f8438552902d8a42a0f8caa52058240dc52158437552903092052158cb3d205d198a42a0f8e2a5205b240a42a0f842a52058240ec52198633d525d198a42a0f8caa52058240cc52198ca411c58240cc2a0f843112058240dc5215842a5205d2d8a42a0f
  | 85, 1 => 0x842a520612b1205215842a520612410c6615862a5205b240a42a0f842a520481a8a42a0f842a52065240cc5215842a5208f240cc2a0f842a52058248cc2a0f86310b048198a42a0f842c920582b1202a0f8caa5205b240a42a0f8cc212061240cc5215842a5205d2b0a42a0f842a5205d218cc2a0f864215261240cc5215842a52048198a42a118ca410058240cc2a0f842a5206b240a42a0f84311205b240a42a0f862a50058240cc2a0f842a52058240ec580f842a52058240dc2a00862a52061240cc5215842a52058240dc60158ca40b052240cc2a0f8cb692058240cc2a0f862a4b052240cc2a0f842a52058240cc3200842a52058240cc60198cc21205d198a42a0f842a5206b240ec520f862c92058240cc2a0f86421525d198a42a0f8633d5280240cc2a0f8ca40b648198a42a0f842a52058240fc5215842a52061240ec5215842c92069240cc2a0f862a4b648198a42a0f842a520802d9202a0f8caa52061240cc5215862a5205d198a42a0f842a52058291306615842a5205b291202a0f8436952902d9202a0f843112061240cc5215842a52083309206615842a52058240fc7629843755290401202a0f8cac92058240cc2a0f8da40b048198a42a0f842a5205d1d8a42a0f8caa5205d198a42a0f842a520582b920521584311205d198a42a0f842a52080309206615842a52080261206615842c952902d9202a0f842a520582b120600f842a52061291206615843695290309206615843855290400cc2a0f8ca40c248198a42a0f862a4c248198a42a0f842a520802e8cc2a0f
  | 85, 2 => 0x842a52086240cc2a0f8633d5258240ec520f842a52080240ec520f842a520652e8cc5215842a5205b240541e00842a5205b240c02a0f842a52086240cc600f842a52058240dc521984310b048198541e00842a520802b1202a0f842c92058240dc5215842a520612c12076298433d52902c1206e30842a520582612076298ca40b048198a43215842a52048198a42e0f862a4b048198a43215842a52063240cc5215842a520481d8a41e088cc212080240cc2a0f842a52061240cc2a00842a52061240cc6015864215280240cc2a0f8e2a52058240ec520f8433d52902c1207e298433d529030920762954a409033148541e0a862a52080240cc2a0f842a52063240a42a0f842a5205b240a43215842a5205d198541e00842a52058240dc5815842a5205d198c02a0f842a52080240ec2a0f842a52058240cc5819842a5208e2c120760f8434552902c1207629842a92058240cc2a0f842a520812d9202a0f843112080240cc2a0f8ca40b056240a42a0f8ca40b048218cc2a0f842a52082240cc2a0f862a4b056240a42a0f862a4b048218cc2a0f842a5205d240ec520f842a52058240cc6419842a52060240a42a0f842a52058240ec6e29842a52058240dc6029842a520582b1305215842a520632c1205215842a5205b2410c2a0f8cc30b048198a42a0f842a5205d198a432158433d5290319205215842a52058240fc5219842a5205824110760f8ca40d248198a42a0f862a4d248198a42a0f8cc21205b240a42a0f86421525b240a42a0f8ca40b0481d8a42a0f862a4b0481d8a42a0f
  | 85, 3 => 0x842c92058240cc320f842a52080240cc5219842a5205d1b8a42a0f842a5206a240cc5219842a52063309205215842a5205b2c12052198433d5290309206630842a5205b240b02a0f8ca40b0481d8cc520f862a4b0481d8cc520f842a520802c120760f8437552902c1205219842a52058240cc2c0f8433d52902d9205219862a4b048198c0520f842a5205829120760f8436952902c120760f8ca40e858240cc2a0f8433d529040120760f8434552902c1206630842a5205b240ec520f842a520481b8a42a08842a52061240cc58158438552902c0dc5215842a5205b240c0520f8e2a52058240dc5215842a52048198a432088438552902c0cc5219842a5205d240cc600f842a5205d2c0dc52158e2a52058240cc5219842a52058240dc6630842c952902c120760f842a520822e8cc2a0f842a5204a198a42a0f842a52058240cc640f8433d64902c1206e15842a5205d198b02a0f842a52058240cc2a10842a520602e8a42a0f842a52048198ac2a0f8433d52902e8dc5215842a52063240dc5215842a52058240fc6629842a52061240ec6629842a5206a240cc5215842a52058240dc600f842a5208e2c1206e15842a52061240cc6029842a52080240cc3215842a5208e2c1206619842c92058240ec660f8437952902c1205215842a52058240fc520f842c92058240cc600f842a52061240ec520f842a5205d240dc52158ca40b048198541e008ca40b048198c02a0f862a4b048198541e00842a520582b1482a0f842a5205d240cc52198cb3d2058240ec520f862a4b048198c02a0f
  | 85, 4 => 0x8e2a52061240cc5215842a52083240cc2a0f842a520802c1206619842a52058291206e158436952902c1206e15842a520612e8cc5215842a5205d260cc5215842c92048198541e088438564902c0cc2a0f8ca40b0481b8a42a0f842a520582912066198433d5290401206e158e2c92058240cc2a0f8436952902c1206619862a4b0481b8a42a0f842a5205b240dc52158ca40b048198a4320f8433d5290401206619842a520582410c760f8e2a5205d198a42a0f862a4b048198a4320f842a5205b240cc5219842a52061240cc600f862c8b048198a42a0f842a5208e309206615842c952902c1206e15842a52080240ec660f8633d5258240cc600f8cc212058240ec520f842a520632d9205215842a52080240cc600f842c952902c1206619842a5205b240a4320f8434564902c1206615864215258240ec520f842a5205b2c120600f842a4b048198541e03842a5208e2e8cc2a0f8434552902e8cc5215862a52058240ec520f842c9205d240cc2a0f8437552902c120600f842a52069240ec520f8433d52902d920600f842c92058240dc66158dc30b048198a42a0f842a52061240dc52158ca40b048198b02a0f842a5205d1b8cc52158caa52058240ec520f862a4b048198b02a0f842a5205824110660f842a52061240cc52198cb3d2058240dc5215842a520612c1206630842a520582612066308633d5258240dc5215842c92058240dc2a0f842a52080240dc5215842a52058240fc6e29843112058240ec520f8cb3d2058240cc5219842a52048198c01e088633d5258240cc5219
  | 85, 5 => 0x862a51c58240cc2a0f842a5205b240cc600f8437564902c1202a0f843112058240cc52198437552902e8a42a0f8ca40ba48198a42a0f862a4ba48198a42a0f8ca40b0481b8cc5215843855290308cc5215862a4b0481b8cc5215842a520802c1206e15842a52058241146e15842a5208e2d9202a0f8434552902d9205215842c92058261206615
  | 94, 0 => 0x210da54a40b0488433d52904012210cf54a4052018433d70902c0a610cf4f1605215842a520802405610da54a4090158433cb0480e85610da4816090158433d20802405610e154a405215842a5205d1485610a94816090308433d70581485610cf54a4090308e240b0481485610cf54a78b0298e2a4b0481485610cf481609030
  | 95, 0 => 0x8433d6290240a42b0854a40b6481485610e64816090290ac219ea9481489015843699ea9481202b0867960901d0a83e38902c120661507c2152a24812052158433d5290148540308662a4b0481485610fd6796090290ac21baa9481205215842a53858240a42b268433d52582405610da4816090330ac21cccf4812052158433d529e2c0cc1f0867a4100481985610cf4816c521507c21cca92c1205215842a52058240dc2b0c8433cb0481485638a92c120661507c2152902c1485215843692058240541f2f8433d52902c0a610cf4a96090330ac2152902c12066198433d3858148541ecf481609a331483e10ed4816090290ac21cccf5492052158433d2080240541f0870aa520331485610dd54960521507c219e903492052158433d5290240dc2b0867aa520521485610a94818490290ac6610cf2c1205215844199e58240a42b0867aa520481986610cf59240b04814c2152902e8cc52158e240b033148541f2d8433d20581485610e154a40521507b3d5258268cc520f843455258240cc2b0854a4100481485610cf481609a4814c219ea9349205215842a5205d148541f086d2a520481485610cf5c240b0290ac519ea9480cc520f842a520581b8a42b1c5496066290a83e10a94b240b04814c21dacf54920521596c219ea92c0a42b1c84240b0481485610cf4a96066290ac21a4cf481609029
  | 95, 1 => 0x843b59ea92c12053086d2a520481985610cf58240b04814c21baa9480a42a0f97b3d5258240a42b0854a70b0290a83e10da48160661507c215290401202a0f67aa4b0481d8a41edd54a40b0481483e10cf54a40b03714c219ea92c12060158433d52952c120533c8433d20582405610a9481a490290ac21a2a94816090298433d2080198541f0867a40b0480e8559ea94716090290ac21b4a9481202a0f844195258240a42b0868aa520481985610a94818466290ac21daa948120521596c2152902c0a42b2667aa52058240a610cf5c240b04814cf210cf549609015843112058240a42b088333d52481485610cf54960901d0ac219e9e2c120521596c219ea9480a42b085c2a520581485610f66796090290ac21c2cf54a40b02967aa52061240cc530867aecb0481485638cf54a40b04814c2152952c0cc52158433d8890240a42b196796090330a83e10cf54a40ba5814c21529040160901567ac92058240cc1f0867ae152901485610c45496090290ab3d60902c1206629842c52058240a42b0867aa54458240a610a948160a4480ac2198902c12052158433cb048198742b086d2a520582405610d267aa5204814c21a2a9480cc52158433d3858240541f268433d20582405610a948160521500b4552902c12066298433d5290401202b0867b1152481485610dd54960901507b695290240cc2a0f
  | 95, 2 => 0x8433d5296240a42b0867ae152902c0a6790854a40b0480ab3d5258240dc5215842a52080198541f0854a40b0480e85610cf54a54b03314c219ea94f1605215843d92058240a42b0868aa52058198a610bb4816090290ac21b4a9480cc2a0f8433d2058240c0530867aa520802c12210cf622a4b04814cf210cf54a4090156d2a52058240cc1f0867aa520480e85632902c120661507c219ea948160a4488433d6a58240a42b086d33d52902c12210f667a4090290ac219eb84816066298433d52902c0a4030867aa4b0481d8a610dd54a40b04814c219ea94816c90298433d3c58198a42b0867ac55258240a610cf5c240b02907c2152902d9202a0f8433d52a248120530867aa53858240a610cf5daa490290ac219e9e2c0a42a0f843755290240541f0854a70b0480a83e4d0854a40b0480ac9610cf4812052158433d20692c120530867aa52058240de10cf54a40902900c219ea948160a429843315290240a42b087eb3d2048148564d0867aa520480ac215290309206615843f55258240a42b2f67a40b048148564b0867aa490290ac219ea9481849029843855290198541f0867aa4d258240a610cf4816090300ac215290401206615842a5205b148541f086d2a52058240a59e904716090290ac219e962c12052158cc212058240a42b0c842a4b0481485610a948174661507c219ea9482009029
  | 95, 3 => 0x8433d525d2c0a42acf54a4090371485610cf54a78b04814b3d6058240cc52158433d529e480a42b0854a40b0481d8a610cf54960903b07c21baa948160900f9f4219ea948120530867aa5205b2403e10a948160903014c219e9e2c0cc2a0f8433d6a90240a42b0858aa52058240a610cc54a40b04814c219ea9481207629843f59e902c120530867aa538582403e4d0867aa520582442176a948120521597c219e902c0a42b0867aa52048180a610cf58aa5204814c21cca94816090298433d2058240a4330866aa520481485610cf54a40c24819c219eb52c0a42a0f97c219ea92c0a42b086d2a52058240ce10e667aa5204814c21baa948160520f8433d529040120670867aa5205b1483e4b0854a4090290ac219ea92c1205219842a520692c12053086d2a520582403e10cf54a54b04819cf99ea9481206629843f55290240a42b0867aa538581483e10cf54a40662900c21a2a9481609033843b552902c120530867aa520802403e5ea94816090290ac219e9948160901554a40b0481d8a41f088333d5258240a610a94816090300ab3d2058240dc52158433d5290308cc530867aa520290780552904716090290acb610cf54a40b029842a52c58240a42b0867a792058148565ecf54a4090290ab3d5290240ec520f8433d88902c120530867aa520481805610cf54a64b0480ab3d5290471205215
  | 95, 4 => 0x8433d7058148541f0867a40b0521485610cf5daa5204814c21c2a94812052158433d5290240ec1ed154a4090331485610cf54a78b03314c219ea948120600f842a5205d240a42b1c4816090290a83e10cf5496090370ac715258240cc52158433d5258290a42b086d240b0481485610cf5496090330cc219ea94f160520f8433d2080240a42b0876b3cb0481485610fd54a40b04814cbe10a948160521592c219ea948120531467aa520481483e38a92c120521507c219e902c0dc52158433d2a58240a42b0854a40b0481486610cf4b240b04814c219eb5480a42a0f97c219ea9480a42b0859240b048148565ecf54a40b04814c219eb02c12052159333d2058240a42b0867aa520481486610cf54a40b0481850e10cf4816090298433d52581b8a42acf54a411c58240a610cf5924090290ac21a2a92c1205215843859e902c0a42b1c67a40b048148564ccf5496090290ac21b4a948160660f843492058240a42b0867ae0b04814856790867aa52058244219e902e9605215a1c219ea92c120530867aa520801983e10a94ca40b0480ac219e902c12066308433d52902c1203b087b33d2058240a610cf5116090290aaa52058240dc52158433d76902c120530870b3d52581485610a94f240b0290ac719ea92c12052158433d52902411c530867aa532902405610d25496090290ac219e902c120600f
  | 95, 5 => 0x210cf549609a4814b755290240a42a0f8433d20802c1202b2654a40b0481485610cf54a652058244219ea9480dc52156d240b048198541f0867aa52c90240a610d154a4090290ac219eb02c0cc521567aa52058240dc530867a40b0522405610cf5c2a4b0290ad0e10a9481609029843699e902c1202b148433d5290240a610cf54a79205814c7210a92c12052158433d205814854032667aa520481485610d267aa4b04814c21a2a92c0cc5215842a5204814854110870aa520581485552903092066290ac219e58240a42a008cb3cb048198a42b0867a40b6481485638a94816090290ac219ea9401609015a1c219ea948120530867ac4b04814855c2a9480cc521507c219ea2481205215842a5205d2c0a42b0867aa4b0522405564902c120661507c21b4cf549609015842a52058240cc610867a70b0481485610e167aa520290ac219eb82c0cc5215842a54458240a42b0867aa4b0290a80638cf54a4090290ac21a4a94812052158433d52902e8a42b0854a40b0481d83d9eb248120661507c219ea94812066308433cb048148742b0867a40b0481b85638902c12066290ac2152902c120600f
  | 96, 0 => 0x8cc2152902c12052158cc212058240cc5215864215258240cc5215842a52080240cc2a0f9f42152902c12052158cc212058240a42a0f864215258240a42a0f9f4219ea94812052158ca40b048198a42a0f862a4b048198a42a0f8cc219e902c1205215864219ea92c1205215842a5205b240a42a0f842a52033148541e089342152902c1205215842a52061240cc52158e42152902c1205215842c92058240cc2a0f842a5205d198a42a0f842a52048148541e08842a52058240cc600f8a4219ea9481609029842a52058240dc5215842a52058240cc521997c2152902c1205215842a52058240ec520f842a5208e2c12052158a42152902c12052158cc212058240cc2a0f864215258240cc2a0f8cc212058198a42a0f864215258198a42a0f8642152902c1205215
  | 97, 0 => 0x842a52058240cc581507c219ea94816090371485610cf54a40b048198a4330854a40b0481d8cc520f842a52058240cc602907c2152902c12066150780210a9481609033180541f0867aa52058240ec520f842a52058240cc52190ac2152902c15890290a83e10a9481609043198541f1984240b048198a42a0f864215258240cc521507c3152902c12066290a83e10a9481a49033148541f0854a40b0481d8a42a0f8caa52058240cc521507c2188902c12066290a83e10a948200b048198541f0854a40b052240cc2a0f8436952902c120661507c219ea94820090330a83e10a94816c9033148541f08592a52058240cc2a0f842a52061240cc521507c659e902c12066290a83e18cf549609033148541f0854a410048198a42a0f842a5205b2c120521507c21baa94816090290a83e10cf54a40b648148541f0854a40c258240cc5215842a520582612066290ac215290240cc52150782210e154a40b033148541f1c54a40b048198a42a0f8433d52903092066290ac2152902e96066290a83e10cf59240b048198541f0867aa5205d198a42a0f842a5208e2c120661507c21a2a94816090331485610a9481749033148541f0854a40b0481b8cc5215842a52058240dc521507c2152902c12066290c83e10b2481609033148541f0867aa52058240cc600f
  | 106, 0 => 0x4219ea9481609029842a52058240a42b0867aa520481485610cf4816090290ac219ea92c1205215
  | 107, 0 => 0x67a40b048198a42a0f67aa4b048198a42a0f8433d52902c120660f8433d52902c0cc520f8433d52902c1206629842a52058240cc2a0f8433d52902c120520f8433d5290240cc2a0f842a52058198a42a0f8433d5290198a42a0f67aa52058240cc520f8433d2058240cc2a0f842a52058240cc52158433d5258240cc2a0f8433d5290240cc5215842a52058240a42a0f8433d2058198a42a0f8433d5290240a42a0f8433d5258198a42a0f54a40b048198a42a0f8433d52902c120521567aa52048198a42a0f8433d2058240cc52158433d2058240a42a0f8433d5258240cc52158433d5258240a42a0f
  | 108, 0 => 0x10854a40b048198a42a0f
  | 109, 0 => 0x210cf54a40b048198a42a0f
  | _, _ => 0

private def pool : ℕ → ℕ
  | 0 => 0x1020060016082000000000001ff0000008000104010008000007fe000000000008280000000800003ffff8000000000020a0000000200000007fe00000000000000000000001fffc01ff800000000000000000000007fff0000000000000000000000000001fe00000000000ffc0000000000000007f80000000000000000000000000000001fc01ff800000000000000000000000000ff801fffffff00000000000000000003f1ff80000000000000000000000000003ffe0000000000000000000000000000e0001e07ffc0000000000000000000007fe00003ff0000000000000000000001ff8000000000000000000000000000000000003ff
  | 1 => 0x1040800020080040003f000000000000410200008020010000007fe000000001040800020080040000000000000000004880392459208ffff007fe007ffff0012200e49164823fffc01ff801ff000004880392459208807f007fe007ffff0012200e4916482201fc01ff801ff000004880292401000ffff007fe00003ff0012200a49004003fffc01ff80000000004880292401000807f007fe00003ff0012200a4900400201fc01ff80000000004880292401000807f0000000000000010a2aa181400a00003fffffffff0000040801800582087f8000000007ffff0010200600160821fe000000001ff000004080180058208000000000007ffff
  | 2 => 0x71e380bcf01c01e01fc01ff800000001c78e02f3c07007807f0000000003ff071e380bcf01c01e01fc0000000000001c78e01f1c5f20f800000000007ffff070e1801c701c01ffe00000000000ffc1c3860071c070078000007fe00003ff070e1801c701c01e0000000000000ffc1c3860071c070078000000000000000051e280b4b00c01601fc01ff8000000014302004080200500000000000000000316380acf01c00e01fc01ff800000000c106002180600300000000000000000116280a4b00c00601fff1ff800000000458a0292c03001807f007fe00000000116280a4b00c00601fc000000000000041820010c030018000000000000000
  | 3 => 0x812203e5936482201fc01fffffff000204880e96481000ffff007ffff803ff0812203a59204003fffc01ffffe00000204880e96481000807f007ffff803ff0812203a5920400201fc01ffffe00000204080f860d82087f8000001fffffff0810203e18360821fe0000007ffff000204080f860d8208000000001fffffff0810203e18360820000000007ffff000200000e060800007f8000001ff803ff0800003818200001fe0000007fe00000200000e06080000000000001ff803ff0800003818200000000000007fe000001c78e03f3c5f20f807f007fe007ffff071e380bcf01c01ffffc01ff80000ffc1c78e02f3c07007807f007fe00003ff
  | 4 => 0x1104cbc0020080c40003ffff8000000044112500080201100000000000000001012e3ca490040c201ffffff8000000040438f1800582380000ffffe007fc001000c3c0000000c1fe03ffff80000ffc40030f0000000307f80ffffe00000001000c3c0000000c00003ffff80000ffc40030f0000000300000ffffe0000000100041400000004000000000000000003c78e0ff7cdf20f807f007fffffffff0f1e383fdf37c83e000000007ffffffc3c78e0ef7c87007807f007ffff803ff0f0e1839df21c01e000000007fe00ffc204880f964d9208ffff007fffffffff0812203e59364823fffc01fffffff000204880f964d9208807f007fffffffff
  | 5 => 0x1a00d3f4943708e9fe03fe007ffff00068034f52108c2327f80ffffe00003ff1a00d3d4842308c9fe03ffff80000000680145f2708c2127f8000001ff803ff1a00517c9c230849fe0000007fe0000068014552108c2127f80007fe00000001a00515484230849fe00000000000ffc68014552108c2127f800000000000001810e3fe183608e00003fffffffff00060030fe060800300000fffffff800001800c3f4103608e00003fffffffff00060030fd040d82380000ff801ffffc00171efbcbcf01c0de01ffffff80000ffc5c3b6f071c070378000ffffe00003ff170e5941c701c05e0000000000000ffc445baf292c03031807fffffe0000000
  | 6 => 0x1b04dbd4862388cdfe03ffff800000006c116552188e2137f80007fe00000001b0459548623884dfe000000000000006849c5fb74dd21affff007ffffffc001a12717edd23484bfffc01ffffe000006849c57b34dd21affff007fe007fc001a12715ecd23484bfffc01ff800000006849c57b348d212ffff0000000000001a12715ecd23484a0003fffffffffffc6843cffa70dc23a7f80fffffffffc001a10f3d6843708e9fe03ffff801ff0006841c5fa70dc21a7f8000001fffffff1a10717e9c370869fe0000007ffff0006841c55a10dc21a7f8000000007ffff1a10715684370869fe000000001ff00068034ff2708c2327f80fffffff80000
  | 7 => 0x1f0e5955c723c85ffe000000000000007c316556188e2177f800000000000001e1af3ffdd3748fbfe03fffffffffffc786bcfff74dd23eff8003ffffffffff1e1af3ffdd3748fbfe000fffffe07ffc786bcfff74dd23eff8003ffe07fffff1e1af3ffdd3748fbfe000fff81e07ffc786bcfff74dd23e8000ffffffffffff1e1af3ffdd3748fa00000ffffffffffc786bcfff74dd23e800003fffff81fff1e1af3ffdd3748fa00000fff81fffffc786bcfff74dd23e800003ffe0781fff1b16795ecf23c84ffffc01ff800000006c59e57b3c8f213ffff0000000000001b16795ecf23c84e0003fffffffffffc6c1965531c8f213ff80000000000000
  | 8 => 0x1f1efbffdf37c8fffe03fffffffffffc7c7befff7cdf23f8000ffffffffffff1f1efbffdf37c8fe0003fe007ffffffc7c7befff7cdf23f8000fc7fff87e0001f1efbffdf37c8fe00000fff81e07ffc7c79e5ff7cdf21fffff007fffffffff1f1e797fdf37c87ffe0000007ffffffc7c79e5ff7c8f217ffff007ffff803ff1f1e795fcf37c87ffffc01ff801ffffc7c79e57f3c8f217ffff007fe00003ff1f1e795fcf23c85ffffc000000000ffc7c79e57f3c8f217ffff0000000000001f1e7957c737c87ffe000000001ffffc7c3b6f571c8f237ff80ffffe00003ff1f0e597ddf23c85ffe0000007fe00ffc7c3965571c8f217ff800000000003ff
  | 9 => 0x3032e7ca494051c201ffffff81e07ffcc0831f0001004700000ffffe0781fff2830243e1876192000000e007ffffffca08010e06180440000003801ff81fff273e3c0bcf41d11e01fc0fff81e07ffc9cb870071d07447800003ffe0781fff272e1c01c741d11e00000e0001e07ffc849030000902441000003ffe0781fff21240c000240910400000e0001e07ffc80c890292501440807f03ffe0781fff203024060056192000000e0001fffffc80821a0001004600000ffffe0781fff202086800040118000000fff81e07ffc8080100001004400000ffffe0781fff202004000040110000000fff81e07ffc8080100001004400000038000781fff
  | 10 => 0x414708006300c2060003f1fffe1f800105162a0088020a10000ffffff87e00041458a80220082840003f1fffe1f80010514200088020810000ffffff87e00041450800220082040003f1fffe1f80010514200088020810000fc001f87e3ff41450800220082040003f0007e1f8001051420008802081000000000000000040418280200002800003fffffe1f80010104000080000800000fc7fff87e00040410000200002000003f0007e1f8000fcb975571d8f657ff80038000781fff3a20d7d4846319c9fe03ffff81e07ffce8815552118c6527f80038000781fff373effcbcf41d1de01ffffff81e07ffcdcbb7f071d074778000ffffe0781fff
  | 11 => 0x60610400204013000003fe007ffffffd7d3f6f579c8f2b7ff80ffffff87e3ff5f4f5955e723ca5ffe03f0007e1f8ffd6d176f52988e2b37f80ffffff87e0005b455954a6238a4dfe03f0007e1f80015d3f6f079c070b78000ffffff87e3ff5157ebca6b00c2c601fffffffe1f800145172f0088020b10000ffffff87e0005041c3c0200002c00003fffffe1f80012554a0f8e8da2890000fc001ffffc00494508383a2082040003f0007fff80011d7ce02fbc07087807ffc7fff87e3ff474f1801e701c21e0003f1fffe1f8ffd1d3c60079c070878000fc001f87e3ff4157280a6b00c20601fff1fffe1f80010554a018885a2890000fc001f87fc00
  | 12 => 0x848882a1109c24b000000000000000020200000002209000000007fe000000080800000008824000000000000000001edddf57bbd8f6d3ffffffffffffffff7a73755eed635b4bfffffffffffffffde1c59578a1886d07fffffffffffffff7871655e28621b41fffffffffffff001c5973f0089024f10000ffffffffffff7061c7c0204013c00003fffffffffffdaddcf07bbd8f6c3ffff00001fffffff61650c00224093040003fffffffffffd8594300089024c10000ff801fffffff60618680204013800003fffffffffffd8184100081004c07fff007fe00000006061040020401301fffc0000000000018184100081004c00000ffffffffffff
  | 13 => 0x9080c3c0008824c00003ffff8000000232628afc62f8b2c000000001ffffc008c8882b918bc24b0000000007fe000021e7aeaaf7e7792f807f007fe00003ff878e9aa1d79de4be000001ff80000ffe1e3a6a875e7792f80000000000003ff878e9aa1d79de4be00000000000000021e3860071e2790780000000000003ff878c9aa1969da4bc0000000000000002167aaaad6e7392d807f007fe0000000858e8aa1539ce4b6000000000000000216322a844a7292d0000007fe0000000858c8aa1129ca4b40000000000000002126a8aad667192c807f007fe00000008498a2a7109e2cb000000000001ff00212220a84427092c0000007fe0000000
  | 14 => 0xa7ae9ea1d7ddf5be00000e0001e07ffe92a21a844370d6c000003ffe0781fffa4a886a110dc35b000000e0001e07ffe828010000320d40000003ffe0781fffa0a0040000c8350000000e0001e07ffe7e7befff7effb3f8000ffffffffffff9f9efbffdfbfecfe0003fe007ffffffe7e3b6fd75effb3fff800000000003ff9f8cdbf596bfacfdfe000000000000027a234fd652fcb3e7f80000000000000978edbe1d79de4fe0003ffff80000ffe5e3b6f875e7793f80000000000003ff958ccbe1129ca4f40003ffff8000000256332f844a7293d00000000000000009488c3e1109c24f00003ffff8000000252230f84427093c0000000000000000
  | 15 => 0xc7cf9aa1f79de6be0003f0007e1f8fff17362a84ca729ad0000fc7fff87e000c5cd8aa1329ca6b40003f0007e1f800317362a84ca729ad0000000000000000c1c508002288a6040003f1fffe1f8003071420008a229810000fc001f87e000bfbeffffdffffdfffffc0fff81e07ffefefbffff7ffff7fffff038000781fffbfbe7d7fdffffd7ffffc000001e07ffefaebdfff77fdf7effff03ffe0781fffbebaf7ffddff7dfbfffc0e0001e07ffefae9d5ff77fdf5effff000000781fffb4a8c7e110dc35f00003ffff81e07ffebef8f0ff7ffff4fffff000000781fffaeba343fddff7d3bfffc000001e07ffe9eba7a875f77d6f800003ffe0781fff
  | 16 => 0xe0e1040020c83701fffffe007fffffff838410008320dc07ffffc001f87e000e0e1040020c83701fffc0fff81e07fff838410008320dc07fff038000781fffe0e1040020c83701fffc01ff80000fff838410008320dc07fff007fe0000000e0e1040020c83701fffc000000000fff838410008320dc07fff000000000000e0e1040020c8370001fc0000000000037f7feffffeffbbffffffc7fff87e000dfdffbffffbfeefffffff0007e1f80037f7de5fffeffb9fffff00001f87e000d7cfdbe1f79de6fe0003fffffe1f8fff57372f84ca729bd0000ffffff87e000cfdf383fffbfee3ffffc00007e1f80031f3e6a87de779af8000fc7fff87e3ff
  | 17 => 0xe4fba6ab79dc77b201ffffffffffffff93a61a84c370dec7fff038000781fffe4e986a130dc37b1fffc01ff8000000393a61a84c370dec7fff000000000000e1e50c0022c8b705fffffe007fffffff879430008b22dc17ffffc7fff87e000e1e50c0022c8b705fffff0007e1f8003879430008b22dc17ffffc0000000000e1e50c0022c8b705fffc0e0001e07fff879430008b22dc17fff007fe0000000e1e50c0022c8b705fffc00000000000383cc9029a721dc0ffff007fe0000000e0f1a6aa38dc37a001ffffffffffffff83c69aa8e370de8007ffffffffffc00e0e3040061c87703fffc01ff8000000383861a008320de07fff007fe0000000
  | 18 => 0xf0e1c7c020c837c1ffffffff80000003c38515008320dd07fff000000000000efff3c3fffffff3ffffc00007fffffff9ffcf02fbf27dc7ffff007fe00003ffe7ef9ea1f7ddf7bffffc01ff80000fff9fbe7a87df77defffff0000000003ffe7ef1c01e7c9f71ffffff0007e1f8fff9fbc70079f27dc7ffff038000781fffe7ef1c01e7c9f71ffffc01ff80000fff9fbc70079f27dc7ffff0000000003ffe5ffaeab7bdcf7b601ffffffffffffff97fcb0adef73dcd807f00001fffffffe5ed8ea132dcb7b5fffff0007e1f800397b63a84cb72ded7fff007fe0000000e5ed8ea132dcb7b5fffc00000000000397b430048b22dc57fff000000000000
  | 19 => 0xfae1d7d4a4eb3fc9ffffffff80000003eb85555293acfd27fff000000000000f8f1e7fe38fe3fe1ffffffffffffffffe3c79ff8e3f8ff87ffffffffffffc00f8e1c7f430fe3fe1fe03ffffffffffffe3871fd0c3f8ff87f80fffffffffc00f8e1c7f430fe3fe1fe03fe007fffffffe3871fd0c3f8ff87f80ff801ffffc00f5edcfe132dcb7f5fffffffffe1f8003d7b73f84cb72dfd7fffffffe0000000f4e9c7e130dc37f1ffffffff81e07fffd3a71f84c370dfc7fffffffe0000000f1e5cfc022c8b7c5fffffffffe1f8003c7973f008b22df17fffffffe0000000f1e54d4022c8b745fffc000000000003c3871f008320df07fffffffe0781fff
  | 20 => 0xfffffffffffffffffffffe007ffffffffffdf5fffffffdfffff00001fffffffffef5d55e7ebff5ffffc000000000fffffb77fd6dbfefff7f80ffffffffffffffeddff5b6ffbffdfe03fe007ffffffffbefdffff7fdffefffffffffffffffffee9d7f5b4ff3ff9fe03fffffffffffffba75fd6d3fcffe7f80ff801fffffff
  | _ => 0

private def state (g i : ℕ) : List ℕ :=
  let n := g % 11
  let p := field (pages g (i / 64)) (9 * n) (i % 64)
  (List.range n).map fun k =>
    let j := field p 9 k
    field (pool (j / 16)) 126 (j % 16)

private def stateKey (ws : List ℕ) : ℕ :=
  (ws.map fun w => (w % 100000007 + 317) ^ 3 % 100000007).sum % 4096

private def probes : ℕ := 4
private def seek (g key : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, lo, _ => lo
  | fuel + 1, lo, hi =>
      if lo < hi then
        let m := (lo + hi) / 2
        if field (hashes g (m / 128)) 12 (m % 128) < key then seek g key fuel (m + 1) hi
        else seek g key fuel lo m
      else lo

private def firstCandidate (g : ℕ) (ws : List ℕ) : ℕ :=
  let key := stateKey ws
  let b := key / 64
  let cuts := offsets g
  seek g key 8 (field cuts 13 b) (field cuts 13 (b + 1))

private def has (t : ℕ) (ws : List ℕ) : Bool :=
  let g := 11 * t + ws.length
  let start := firstCandidate g ws
  decide (ws.length < 11) &&
    (List.range probes).any (fun e => decide (start + e < count g) && state g (start + e) == ws)

private theorem has_imp {t : ℕ} {ws : List ℕ} (h : has t ws = true) :
    ∃ g, g / 11 = t ∧ g < 11 * (t + 1) ∧ ∃ i < count g, state g i = ws := by
  simp only [has, Bool.and_eq_true] at h
  have hlen : ws.length < 11 := of_decide_eq_true h.1
  obtain ⟨e, _, he⟩ := List.any_eq_true.mp h.2
  simp only [Bool.and_eq_true] at he
  exact ⟨11 * t + ws.length, by omega, by omega, firstCandidate (11 * t + ws.length) ws + e,
    of_decide_eq_true he.1, beq_iff_eq.mp he.2⟩

private def edgeOffsets : ℕ → ℕ → ℕ
  | 25, 0 => 0x0
  | 35, 0 => 0x0
  | 37, 0 => 0xc00c00c00b00b00b00b00a00a00a00a009009008008007007007007005005005005004004003002001001001001000
  | 37, 1 => 0xd00d00d00c00c00c00c
  | 47, 0 => 0x1000f00f00e00d00d00d00c00b00a00a00a00a009008008008007007007006006004003003003002002001000000000
  | 47, 1 => 0x16016016014013012012011010
  | 48, 0 => 0x2001000
  | 49, 0 => 0x1b01a01a01901601601501501501401201101101100f00f00d00c00b009008007006005003003002002002002001000
  | 49, 1 => 0x4504404404404304203f03d03c03c03b03a03a03a03903803803703503203002e02c02b02902802702602302202001e
  | 49, 2 => 0x6306306206106106105f05f05d05d05b05805605305004e04e04e04d04d04c04c04c04b04b04b04b049048047047046
  | 49, 3 => 0x8108008007f07f07c07c07807707607507207007007007006f06e06d06c06b069068067066066066066066066065065
  | 49, 4 => 0xa70a60a50a40a20a10a00a009f09d09a09a09809709509309209109009008f08d08d08c08b08a088085082082081081
  | 49, 5 => 0xc80c70c60c40c40c30c30c20c20c10c00c00c00bf0bf0bc0bc0bb0bb0b90b90b80b60b40b40b40b40b30b10b00ac0a8
  | 49, 6 => 0xcf0cd0cd0cb0ca0c9
  | 59, 0 => 0x1101101001001001001000f00f00f00d00c00c00c00c00b00b00b00b00b00b00b00b00b009006005002002002000000
  | 59, 1 => 0x1f01f01d01c01c01c01c01c01c01b01b01b01b01b01b01a01a01a01a01a019019018018018018017017017016012011
  | 59, 2 => 0x2402402402302302302302302302302302302302302302302302302302302102102002002002002002001f01f01f01f
  | 59, 3 => 0x3503503503403403303303303303203203003002f02f02f02f02f02f02f02d02d02c02b029029029029026024024024
  | 59, 4 => 0x4604604604604504504504504504504504404204204204204204204204204204204203e03e03a03a03a038036035035
  | 59, 5 => 0x5f05f05e05d05c05c05c05c05c05c05b05a05a05705705705505104e04e04e04e04e04e04e04a04a04a04a048048048
  | 59, 6 => 0x7106f06b068068068068068068066065065063063063062062062062062062062062062062062062062062062062062
  | 59, 7 => 0x7e07e07e07e07e07e07e07d07b07b079078078077077077077076076076076076075074074071071071071071071071
  | 59, 8 => 0x8b08b08a08a08908908908908908908908908908908908608608508208108108108108108108108007e07e07e07e07e
  | 59, 9 => 0x8c08c08c
  | 60, 0 => 0x1f01b01901901801701501401401301301301301301201101001000f00d00d00c00a008008006004002002002000000
  | 60, 1 => 0x21020
  | 61, 0 => 0x2e02d02a02702702402402402001f01c01c01901601501401301101001000f00e00d00d00b008006005004002000000
  | 61, 1 => 0x6a06506305d05c05b05b05a05905805705204f04d04d04c04b04804804704604404204103f03d03c037036035034033
  | 61, 2 => 0x9809709509509209209109008f08c08b08a08708608508308208108007f07f07b07a07907707607407307207006f06b
  | 61, 3 => 0xdc0db0d90d60d30d20ce0cd0cc0c90c90c80c50c40c10c00bd0ba0ba0b80b60b30af0af0ac0aa0a60a009f09e09b09a
  | 61, 4 => 0x1051051031001000fd0fd0fc0fb0fb0fa0f90f80f70f70f50f40ee0ee0ee0ec0ea0e90e90e70e70e60e30e20e10e00df
  | 61, 5 => 0x13d13a13a13a13a13413313213112e12d12c12912412112111f11e11e11d11c11b11a11811111011010e10d10a10a106
  | 61, 6 => 0x16f16e16d16a16916916916716616316215f15d15c15915915915715615515315114e14c14b14914714614614314113f
  | 61, 7 => 0x19919919919919519419118e18e18c18c18c18b18a18618618418418418418118117e17e17e17b17a179176173171170
  | 61, 8 => 0x1d81d71d71d61d51d21d21cf1ce1cb1cb1c71c71c31c21c11bd1ba1b91b61b31b01ae1ad1aa1a61a51a31a019d19d19a
  | 61, 9 => 0x20f20f20b20a2092062052031ff1fe1fd1fb1f71f51f01ef1ed1ec1eb1ea1e91e81e81e71e61e51e31df1de1dd1dc1da
  | 61, 10 => 0x22b22a22822822722722722322221e21e21c21b21b21b21a21a21a218218217217217217217216216216215215214211
  | 61, 11 => 0x26326126126125d25925725124f24c24624624424324224123e23c23b23b23b23923323323223123022f22e22d22c22c
  | 61, 12 => 0x29a29629529129028d28d28d28a28928828728628328127e27e27b27b27a27a27827527227127026e26d26d26a266266
  | 61, 13 => 0x2d32cf2ce2cc2cb2ca2c92c92c82c72c62c52c42c12c12c02bd2bc2bc2b82b72b42b32b22ae2aa2a92a52a22a029f29d
  | 61, 14 => 0x2f42f32f22f12f02ef2ed2ed2ec2ec2ea2e82e52e42e42e22e12e12df2df2dd2db2da2d72d72d62d62d62d52d52d32d3
  | 61, 15 => 0x32d32b32832732632632632532432132132031931831731431331331331230c3093063063043033023012fd2fb2f82f5
  | 61, 16 => 0x36436436336336235f35b35b35535434f34c34b34a34a34834734634534434334233f33b33a33a33733633433333232e
  | 61, 17 => 0x39a39739639339338f38a38638538238138037f37e37d37937937937837437137036f36d369368367366364
  | 70, 0 => 0x3903002601c013009000
  | 71, 0 => 0x2602502202102102002001f01e01e01c01c01a01901601401401401001001000f00f00e00e00b00a00a007006000000
  | 71, 1 => 0x4c04a04904904804504404304204103e03e03a03a03803503303102f02f02d02b02b02b02b02b02b02b02b02b029027
  | 71, 2 => 0x6206206206206206105f05e05e05d05d05b05b05b05b05b05a05705605205205205205205205204f04e04e04d04c04c
  | 71, 3 => 0x7f07907507407407307207207207106e06d06c06b06b06b06b06a069069069069069067067067065063063063062062
  | 71, 4 => 0x9e09e09b09909909609609509509409209209108c08b08b08b08a08a08a08908808508208208208108108108008007f
  | 71, 5 => 0xc20c00bd0bd0bc0bc0bc0b90b90b90b90b60b50b40b20b10af0ae0ae0ad0aa0aa0aa0a70a60a60a50a40a30a20a009e
  | 71, 6 => 0xe80e70e70e70e70e70e50e50e40e40e20e20e10e10dc0d70d50d50d40d30cd0cd0c80c70c60c60c60c40c40c40c40c3
  | 71, 7 => 0x1051051041031031021021021010ff0ff0ff0fd0fc0fa0f80f80f80f70f70f70f60f60f60f10f10ef0ee0ec0eb0ea0e9
  | 71, 8 => 0x12512512512512412412312312111f11f11c11b11811811811811611511311211211010f10d10c10c10a107107107106
  | 71, 9 => 0x14614514414314214214214013e13e13e13713713713513513213113013013012f12f12c129128128128126125125125
  | 71, 10 => 0x16a16916816816616416316216015f15f15c15b15915815615415314e14e14e14d14b14b14b14a149149149148148148
  | 71, 11 => 0x18118118018018018017d17c17c17c17b17a17817717617617417417417417417317117117016c16c16b16b16b16a16a
  | 71, 12 => 0x1a71a51a319f19f19d19c19a19819819619619519419319319319319319219119018f18c18c18c18b18a187186183182
  | 71, 13 => 0x1c61c31c21c21c11c11bf1be1bd1b81b81b81b71b51b31b21b21af1af1af1af1af1af1af1ac1ac1aa1a91a91a81a71a7
  | 71, 14 => 0x1e41e41e21df1dd1dd1db1da1da1d91d91d91d71d61d41d41d41d21d21d11d11d01d01cd1cc1cb1c91c91c81c81c71c7
  | 71, 15 => 0x20c20a2062022012012011ff1ff1fe1fe1fd1fb1fa1f71f71f71f51f51f31f31f11ee1eb1e81e61e61e61e51e51e41e4
  | 71, 16 => 0x22d22b22822822422222222122022021f21f21f21e21d21d21b21a21921921921921621621421421321020f20f20f20c
  | 71, 17 => 0x24f24f24f24c24c24b24a24a24924724524524524324124023e23c23a23a23923823823623523523523223123122f22d
  | 71, 18 => 0x27627327327126f26f26f26e26c26926626326125f25f25d25c25c25925825825825825725525225225225225225024f
  | 71, 19 => 0x28928928828828828828828828528428228028028028027e27d27d27c27b27b27a27a27a27a279277277277276276276
  | 71, 20 => 0x2af2ae2ad2ab2a92a22a22a22a12a12a12a12a12a12a029c29b29b29a29929929629629529529529529529329228f28d
  | 71, 21 => 0x2c62c62c62c32c22c22c12c02bd2bc2bb2bb2ba2ba2ba2ba2ba2ba2b92b92b82b72b62b52b52b52b32b32b22b22b12b0
  | 71, 22 => 0x2eb2ea2e92e52e52e42e32e32de2de2da2da2da2da2da2d92d92d82d72d52d52d52d12d12d12d02cf2cf2cc2cc2cc2cb
  | 71, 23 => 0x30c30b30b3073063053023023013003002fe2fe2fb2fa2fa2fa2f92f92f82f82f82f72f62f22f12ef2eb2eb2eb2eb2eb
  | 71, 24 => 0x33033032e32c32932832732432132032032031e31d31c31c31b31b31b31b31a31731631531431331231131130d30d30c
  | 71, 25 => 0x34f34f34f34e34d34d34d34c34a34934934834834634434334334233f33f33e33e33b33a33a338337337335334331
  | 72, 0 => 0x4003f03803803502e02e02e02d02b02b02902001f01f01f01f01f01f01f01d01d01600f00d00c00b004004001001000
  | 72, 1 => 0x7d07a07a07107106806506506406306306206105e05e05b05b05905805805104e04e04d04b04a048048041041041040
  | 72, 2 => 0xa10a00a00a009f09e09e09c09c09c09c09c09c09609309008d08d08d08d08c08b08a08908908908808508408308207e
  | 72, 3 => 0xce0ce0ce0cd0cc0cc0cc0ca0ca0c80c60c60c40c20c10bf0bc0b50ac0ac0ab0ab0ab0aa0a90a60a60a40a40a30a30a1
  | 72, 4 => 0x1021020fe0fb0f20f20f20f20f20ea0e30e10d70d00cf0cf0cf
  | 73, 0 => 0x5705305104f04d04a04704604304203f03d03903603502e02b02802302101e01d01801701400f00d00a008005002000
  | 73, 1 => 0xb50b30b00ac0ab0a80a109f09c09609309008b08908408308007e07c07807607407307006e06a06806706205e05c05a
  | 73, 2 => 0x12412011e11b11411010d1081061051010ff0fb0f80f60f10ee0ea0e80e30e20e00dc0da0d50d30cf0cc0ca0c30bb0b8
  | 73, 3 => 0x18d18c18a18718418318318017c17717417317216e16b16616416416215d15515214f14b14814814013c13713412d126
  | 73, 4 => 0x1f91f51f11ec1ea1ea1e61e31df1dc1da1d71d41cf1cd1cb1c81c61c31c11bd1ba1b71b31af1a81a41a119c19919218f
  | 73, 5 => 0x25425225025025024e24c24924424123f23e23a23823523223022922422121e21b21821521220c20b2092062032011fc
  | 73, 6 => 0x2d22cd2c72c22bf2bd2bb2b52b22ab2a82a52a329829729429228e28e28b28628227f27b27627426e26a26826325e25a
  | 73, 7 => 0x32832532031d31631331030f30e30d30a30a3073043033033022fe2fd2fc2f82f62f62f02ee2eb2e82e52df2dc2d92d5
  | 73, 8 => 0x38c38338037c37a37937737437036e36c36b36836736336236135d35c35935635435034b34a34634233f33d33632f32c
  | 73, 9 => 0x3de3da3d53d03ce3ca3c93c63c53c13be3be3b93b73b43b43b33b23b23b03ae3ab3a43a33a03a039e39b394391391390
  | 73, 10 => 0x43e43e43b43743543443142d42a42542242041f41e41c41941340e40c40a4084044034003ff3fc3f63f43f13ea3e63e2
  | 73, 11 => 0x49849449349048d48648548448147e47d47a47347046c46b46946646446246245f45d45945645445144f44d44a445441
  | 73, 12 => 0x4fc4f74f14ee4ec4e84e64e14e04dc4db4db4d64d44cd4c94c64c44c24ba4b54af4ad4ab4a94a74a44a14a149e49b498
  | 73, 13 => 0x55655355354c54a54854854153d53a53853753353253053052c52752251c51a51651451350d50b5095055035024fe4fd
  | 73, 14 => 0x5a459e59a59959559258d58c58b58a58758658458257e57c57a57757557457157056f56c56a56656356255f55d55b558
  | 73, 15 => 0x5f25f15f05ef5ed5ec5eb5e75e25df5de5dc5da5d85d55d35d25cf5cb5c85c65c45c25bd5b85b65b25b15ae5aa5a75a4
  | 73, 16 => 0x64564264063d63a63763563262e62b62762662362362262061d61b61a61761561461160f6096076005fe5fb5f85f75f5
  | 73, 17 => 0x69569369068c68a68768468368167e67967667567066f66b66966766766666165f65d65b65965865665264f64c64a647
  | 73, 18 => 0x6f06e96e66e16e06df6da6d76d56d36d16cc6c96c66c56c56c36c16bf6be6bb6ba6b76b46b06ad6ac6a86a56a269d697
  | 73, 19 => 0x74f74d74b74774474173f73c73973673473172f72d72c72972972872372172071971571270d70b7087027016fc6f96f2
  | 73, 20 => 0x7b87b67b37b17ae7ac7aa7a97a67a379c79779479178c78578278077d77977777577377076d76a76375c75b758756753
  | 73, 21 => 0x81a81781681481180f80c8098078048017fc7fa7f87f57ee7ec7e97e27e07db7d77d37cc7c97c77c07bf7bd
  | 82, 0 => 0x10d0f90e40cf0be0ad09908507406004e03802300e000
  | 83, 0 => 0x4604604304304204003a03903503302902902802702602602502302202201f01b01a01801601401300d009004002000
  | 83, 1 => 0xa70a20a20a109d09b09a09709509008c08908808708508506f06f06d06a06a06706406404f04e04c04c04b049047046
  | 83, 2 => 0xe50e40e30e20e00e00de0dd0dc0d90d60d30ce0cd0cd0ca0c50c50c40c20c10bf0be0bd0bc0bc0bc0b90b70b50b00ab
  | 83, 3 => 0x11f11d11d11d11c11b11911711611311210f10e1081051010ff0ff0fe0fd0fb0f70f50f40f40f10ef0e80e80e70e60e5
  | 83, 4 => 0x15c15a15715615415214e14e14d14a14714614314214013e13b13a13713713613612f12d12b129125124121121120120
  | 83, 5 => 0x19f19d19b19a19919719119019018f18d18a18618518417d17c17c17917617517517317016f16e16a16716416215f15d
  | 83, 6 => 0x1f31ee1ed1e71e41e21e11dd1db1d81d51cf1cc1c51c21be1be1bc1bb1b91b61b11ac1ab1aa1aa1a91a71a61a41a21a1
  | 83, 7 => 0x22622522222222021f21c21b21921821521321221020f20c20a2092092052032022001ff1fd1fd1fd1fc1fc1fb1f61f4
  | 83, 8 => 0x26526426426125f25b25a25a25a25925225225124e24c24b24924824224024023b23823623623423323122e22b228228
  | 83, 9 => 0x2a62a62a52a42a42a129d29a29829229028f28f28f28d28928428028028027f27e27a27927326f26f26d26c26a269267
  | 83, 10 => 0x2df2dd2db2d72d62d12cb2c82c72c62c52c32c32c32c22c02be2bd2b92b82b62b32b22b02b02af2ac2ac2ac2a92a82a8
  | 83, 11 => 0x31831531231030d30b3083073063033012fe2fd2fa2fa2f72f72f52f32f02ef2ed2ea2e92e82e72e52e42e32e32e22e0
  | 83, 12 => 0x35135034c34934834734534333d33b33b33833833733633333133032e32d32c32b32a32832532432432332031d31b319
  | 83, 13 => 0x3a039d39d39939739539439338d38938638538438137b37a37937437336f36f36e36c36a36936736135e35d358357355
  | 83, 14 => 0x3da3d93d83d33d33d13cf3cd3cb3ca3c93c73c53c23be3bc3ba3b93b93b83b63b53b23b03af3ae3ad3ad3ab3a83a73a3
  | 83, 15 => 0x40a4094074054054044034023ff3fe3fb3fa3fa3f93f93f73f53f43f43f13f03ef3ef3ed3eb3e83e63e43e33e13e13de
  | 83, 16 => 0x44344344244043d43b43843743543443243243142e42c42b42942442242142142141c41b41841841641541341240f40c
  | 83, 17 => 0x48f48d48948548448447f47d47b47947847847747647547046e46c46946746646546446346045d458450449449445444
  | 83, 18 => 0x4c64c54c44c34c04bf4be4be4bb4ba4b94b74b74b54b34b24ad4ac4aa4a84a64a44a24a149f49f49e49d499496494493
  | 83, 19 => 0x4fc4fa4f94f94f64f54f34ef4ef4ec4eb4e94e54e54de4db4d84d84d74d74d54d54d54d34d14cf4cf4cd4cc4cc4cb4cb
  | 83, 20 => 0x52d52d52a52952652452252051f51e51d51c51b51751751751651551451351050e50c50a50a5075075075045015014ff
  | 83, 21 => 0x56556456055e55d55b55755455255054f54e54e54c54b54954654554153f53d53b53a53953853653653453052f52f52f
  | 83, 22 => 0x5ae5ac5a95a75a55a55a35a35a259f59e59d59959759259059058858758658558458258157d57857557357056f56c568
  | 83, 23 => 0x5e45e05de5dd5dc5d85d85d75d45d45d35d25d05cd5cb5ca5ca5c55c45c35c25c15be5bc5ba5b75b65b65b55b45b15af
  | 83, 24 => 0x61d61a61961561461361261161060e60c60b6096076046026015ff5fe5fc5f95f85f65f55f15f15ef5ef5ed5ec5ea5e5
  | 83, 25 => 0x65565465365164f64d64c64c64a64864464263e63d63b63b63a63963963563363162e62c62962862762562261f61f61e
  | 83, 26 => 0x69c69a69869769468e68968868868668568368368168067b67967767367167066e66d66966466466266266165e65e658
  | 83, 27 => 0x6cd6cd6cc6ca6c86c76c36c06bf6bd6bc6bc6bb6bb6bb6b96b76b36b26b16ac6ab6a96a86a76a66a46a36a36a36a16a0
  | 83, 28 => 0x6ff6fc6f96f66f46f26f26ef6ef6ee6ed6ed6eb6ea6e96e46e36e36e36e36e36e26db6da6d66d46d46d36d26d16cf6cf
  | 83, 29 => 0x74274174073e73a73573273072c72a72772572272071d71c71b71771771671571371070f70d70a709706704701700700
  | 83, 30 => 0x77c77c77b77b77677677577377276f76f76d76c76b76b76b76a76a76776576276075c75c75b75b75975575074d747743
  | 83, 31 => 0x7c87c47bf7be7bc7ba7ba7b87b67b67b37af7af7ab7a97a47a37a079c79c79a79a79779779679378f78d78b787784781
  | 83, 32 => 0x7e17df7de7dd7dd7db7da7d77d57d47d27ce7cc7cc7c97c97c9
  | 84, 0 => 0x7f07e07d07b07907807706706606305105004d04a04904704604504204103e03b03a037035028017009008005003000
  | 84, 1 => 0x13913913812711c11a1191181151030ec0eb0db0db0da0c80c50c30b80b80b70b50b50a70a70a50a40a20a009408d07f
  | 84, 2 => 0x1c11bf1bf1b01ae1ae19d19c19b19919718a17d17b17817617317217016f16d16b16816115515414d14c14b13f13b13b
  | 84, 3 => 0x21821521321120e20a2062042011ff1fc1fa1f91f71f71f71f71f71f61f41f21f21f21f21e31e31d21cf1ca1c51c31c2
  | 84, 4 => 0x26326226025d25a25925725525524524424324224224224124124123f23d23c23c23b23a23923722622222021c218218
  | 84, 5 => 0x267266
  | 85, 0 => 0x9108d08807f07a07506c06706305f05d05505104b04704103c03803402e02c02802402201f01d01601501200b003000
  | 85, 1 => 0x13e13713513012b12612411e11b11711311010e1081010fd0f90f30ea0e50db0d40d20ce0c90c20bc0b30ac0a809f098
  | 85, 2 => 0x1d61d11ca1c51c31bc1b81b51b11aa1a41a119b19719118f18918217d17b17316f16b16616315d15715415114c145142
  | 85, 3 => 0x29028b28527e27727326a26225f25c25825024d24924223c23723122b22621b21520e2062001f71ed1e61e41dd1dc1da
  | 85, 4 => 0x34b34734233c33b33533132d32632031a3113093022fc2f52ee2ea2e32de2d92d12cc2c62c02ba2b42ad2a92a529e296
  | 85, 5 => 0x3fa3f73f53f03e63e13de3d73cb3c63c33c03bd3b73b03a93a139c39539138738237e37c37737336e36a365360357350
  | 85, 6 => 0x4ac4a74a049c49949648d48848347e47747246d46846445d45b45745144f44b44644443f43642a4234174104094063fe
  | 85, 7 => 0x54454253f53853453152e52952451d51951750e5095044fd4fa4ef4ec4ea4e34da4d54d04ce4ca4c34bf4b94b54b34af
  | 85, 8 => 0x5d65d55d05cd5c65c25c15bb5b85b65b05ad5ab5a259b59559258f58758357c57757456e56856656255b55555054a546
  | 85, 9 => 0x66365f65b65465064d64564063f63963262e62d62a62261b61661260d60c6056005fc5f95f45f05ec5e95e45e05de5db
  | 85, 10 => 0x6b16aa6a66a569f69d69568b68568267a67566e669668665
  | 94, 0 => 0x2222061eb1c81aa18d1731581351180fb0e10c20a708e07405603a01e000
  | 95, 0 => 0x8208108007807507106e06a06506205d05a05605104f04e04d04604003903703102c02702201f01901401100a006000
  | 95, 1 => 0x1081050fe0fb0f50f00ec0e70e10df0d90d70d40cf0cd0c60c10c00bd0b70b00ab0a80a20a109e09c09509108f08a084
  | 95, 2 => 0x19b19419318d18b18517e17c17517116c16616315d15515314e14914314013b13613112e12c12811e11c11911110f10d
  | 95, 3 => 0x21120e20b2092062042012001ff1fb1f61f01ee1eb1e31e01dd1d71d51d21ce1cc1ca1c41c01bb1b71b51ad1a91a319d
  | 95, 4 => 0x2e02dc2d92d62d42d02cb2c72c02bc2b62b22af2a92a529e29c29729429128f28928228027e27827426f24822221c217
  | 95, 5 => 0x37136c36736636335a35735434f34b34734433f33933232f32c32531c31a31831130c3063012fe2fa2f72f42f02eb2e5
  | 95, 6 => 0x3f83f43f03ee3e73e43e23dd3d83d33ce3ca3c53c13be3b93b83b53ae3ac3a83a339f39c39839238e38c38638137a375
  | 95, 7 => 0x47f47b47647546e46b46746446045c45645445144c44944744043d43943542f42b42541e41a41441040d4094053fe3fb
  | 95, 8 => 0x50c5095075025004fc4f74f64f04ea4e84e44de4db4d84d24ce4c94c34c04b94b54af4ae4a84a349b49649048b486484
  | 95, 9 => 0x58d58958558057e57b57857757156e56b56756555e55a55755154b54754053c53953553152e52b52452151c515512510
  | 95, 10 => 0x60d6096086026015fd5f65ef5ed5e85e65e05db5d85d75d05ce5ca5c65c45c15ba5b45b05a95a359f59d597594591590
  | 95, 11 => 0x67266e66c66566265e65b65965264f64c64964564263e63763262d62861f61a615614
  | 96, 0 => 0x15114e13a13613313012f1120f00ec0e80d00ce0c50ad0aa09d08908807307205303a03601d01801500e007006005000
  | 96, 1 => 0x158154
  | 97, 0 => 0x10a0ff0f70ec0e50de0d40cd0c30ba0b10ab0a309b09208a07e07206a06305a05404f04803e03702a01f01400a006000
  | 97, 1 => 0x1b61ac1a019718d18717816e16615c15014613c13212611b111
  | 106, 0 => 0xe50b808605902a000
  | 107, 0 => 0xbb0b80b40ac0a309b09008808207907306c06705f05805104904203b03503102101a01300c006000
  | 108, 0 => 0x2a000
  | 109, 0 => 0x10000
  | _, _ => 0

private def edgePages : ℕ → ℕ → ℕ
  | 37, 0 => 0x180030006000c00180030006004c00180030026004c009801
  | 47, 0 => 0x80010032000400080090002006400880090012000400c8011002200640008009002200040008019003
  | 48, 0 => 0x1009a024
  | 49, 0 => 0x401480010022025400680950012001402a80050012025403c802d009a00d401e8091011a018404a8045005a02140428081001a01e403a803d005200940228075009201c4046808900fa0144020808d010a01e4014806500f201e401c8079004a01b402e806d00d201e403a8059007a0204034807500ea025
  | 49, 1 => 0x4016800100320054018800100920144014802d0052003404a805d007200b4012802501220074034802100c201f400e8029004a01b403e801d001a0064008801500220094016800d010a002403c806500ea00240168039000a019400e800900da025403e806d010200f40068009001a0014004800500f2021
  | 49, 2 => 0x4036805d005200b402c807d00d20194048808900ca00b402e806d00b202040188019008201c4018801500420234040805500b201540288061009a0134022804900c201240208021010a00740228055009a010403080390072015402c804d0112024401a8045010a0014018801100c2011400e8025007200b
  | 49, 3 => 0x807100c200e403a8055009a01b4018806900f20114032806500ba017
  | 59, 0 => 0x30486008c04982130306044c0b9820303c600cc069816303a6054c0e98133044a0ad00098263008606cc10980730446068c0f18023044a2a500018133016606cc0c181f30346088c049810304e6004c029816304a602cc0a181930386038c019807300e6070c089816303c6010c0818173018602cc071802
  | 59, 1 => 0x30146074c0318123022605cc041800304a604cc0a1816300a605cc1318003002606cc09180930386014c041823304e604cc09180a304e6028c0b180e30186068c07980d30186040c02982030486064c0f982530106080c01980b30106090c0b980e304a6078c0b982430206034c13180a302e608cc129823
  | 59, 2 => 0x300e6004c0e982630186010c02981630066008c0a981b
  | 60, 0 => 0x20015092a2f9442284e5026a221000289f516ea1b5000288b503aa1ad434a001509aa0a900028605180800542628b35134800544ca001512280054452001
  | 61, 0 => 0x514ea275457287950e8a171425a80d5000a1fd45da81d50faa17d44ea8a35164a12145ca8ba5170a2a9449a82650d8a24544f289a512aa259448286a516ea24d412a8685122a27144ca8b6516aa29143fa87f5168a06943ea87d50e2a2bd459a8ab500ca22d40128ae514ca00d43da8715162a2b5457a8ab
  | 61, 1 => 0x5044a0a940f28435152a30d420a8135066a021425283250e2a30d41e281d514ea2c1452286750eca295450a88450b2a24146228b35092a0e5428a811510aa14d40aa83d50e8a2c545ca882515aa281442285750d4a0a544fa8105048a201444a8625034a2a145528765030a20943ca82f509ca05d44028a5
  | 61, 2 => 0x5014a015400a809513aa22d44128665164a2fd45e280b510ca2c145b287750fca201432a87950f0a2f945828b550eaa1f141ca8835178a24d410a80f5112a199456281c517aa2ed432a8985008a07542d28a85174a1f942d28475064a2a145c287c5128a00d451a8bf515ca11943228a25048a009431a836
  | 61, 3 => 0x5004a231453a81a5098a0c940128415082a041453a83c5000a03d439a8115058a155420a8725030a05d41e283c50e0a16d40b28145016a16d43328135024a2f140b289750caa00141428bc5028a24946128815002a1ed42fa80e509aa1a5408284c5122a30546028395112a261417a8835044a021421a806
  | 61, 4 => 0x515ca0f1455a8075048a2f5406a8215150a055458285550a4a2ed428a8115016a2054312812501ea02d430a8445012a28d40728a2504ca09540ca80d5148a2e5432284550c6a2d1400283750f0a285450287a512aa07d40da81d5000a0d1420a8c2511ea02942228b2509aa27d45da83c5166a3094472805
  | 61, 5 => 0x50cea18541028865002a16942528375068a0a140aa8755170a0d9419a832505ea0614392811502ca23d422a84e502ea1c1408a814511ca189407a81650dea03945fa8c3501ea051437280d516ca069409280d516aa28545f280c517ea2f543928185176a105457a870502ea04140aa8675154a28145f2809
  | 61, 6 => 0x507ea051402a82150eea1bd4392820512ea029410a87550dca10941fa83550b4a1c143da8205124a01540fa8965188a0a541ea8415078a10141da831507ca0e9418289e5182a0b9427a81b5136a241414a8b4504ea21943b289a5180a0ad43028b750f6a011411a8355016a00544a2849502aa1dd45d2821
  | 61, 7 => 0x50fca129424a8af5030a0b141a281450f8a2ad40ba8445158a17d40628075162a07540328125024a2b5423a85e50cca1ed423288c514aa245443a82e5056a195422a8125166a251423a846508aa1d145da82d5060a0c5413a89750fca1c5413a89250f8a0b1414280b50eca08d42128165014a00945ca823
  | 61, 8 => 0x517ea09142d284e50c0a12d414285c5178a309408a8235040a22142f286d515ea17942da8365156a169409a833509ea0e540b282650eea11d41ca814504aa1d542c2856508ca20d4462810509ea1394092872505aa0f942028415030a0e5405a81950cea1c141ea82d5074a0ed461a83c502ea0b141ba816
  | 61, 9 => 0x5118a2fd437a86e50c2a2e5425a83750aaa18543b288850daa2a540328585096a0d142b286c50d0a17542a28355032a0c5429a80b5154a12140e28525002a0c543b28515102a0c1455286650caa12d45e28a850a6a0b1413a8b35092a14142ea83150a2a149461282d5150a1cd432286350c4a129427a844
  | 61, 10 => 0x50aaa1b943e287f50a8a109413284050faa14d40b28ba507aa1ed429280a5080a1f9428a88f507ca2e94332854507ea09541da87750eaa19d42c2847508ea17141aa8535028a2e142928055076a1f142f2851511ca0e945c286550a0a1b14202856508ca1c5423282f507aa1c542828685076a1c9438284d
  | 61, 11 => 0x506aa0a14522806509ca1cd440a8765054a021436a8895094a2bd41928ab50e2a2cd40228985072a131459a80450bea2fd40e28b15104a201456a81d5092a1fd43ea85c5084a18943f287c50eca1ed43ca85c507ea2b1424286950d6a30d40228495130a11d423a846508ca11545ca86650aaa1bd43f2865
  | 61, 12 => 0x5114a1d14212837516ca2b5439a88f50fca261431a85b50b0a18d43a283f5068a2d543128945008a1cd447287c50f2a15942c2894512ea249443285650e8a0e5429282350a8a0b145828585168a23d447288150aca13d441a8525040a141413a85550d6a29d45ea869514aa07140ea84e5118a13d461a874
  | 61, 13 => 0x5118a11d43128835124a1a14372846500ea28944fa86b5054a08944428065082a14945f287a5070a16542ba8515078a199432a82f5176a179442a8195060a20d443285d50c2a171449a82d510aa151428285e50f0a21141c28965136a27944e288d5034a16d459a8945104a2c545a286450c8a20144d2899
  | 61, 14 => 0x1442a826507ca299449a81950baa20d44ba86c50dea031445a8a3509aa1ad448a81e511aa229453a885504aa0e942628a5
  | 70, 0 => 0x20b741fe8259033203040b8829d011a061420281e500c20764206838906920e840bc8019084203b420a82d102a20a8406e843908020e64024815500520a9417a80d903da053417c8239070a0d54102823d03c20d440f8833d05fa0b6406a842906620144020842505ca0c3
  | 71, 0 => 0x41e4845903a207a40928281046a10741d08031086a070405a83c100520b04004809108320e7406281dd023a0e3407e8159073a0eb41c68449079a0c841e283f1054211c41c480a9070a040405a8191050a0fe501ea005035a0414032817d057a01d40788129030a00941c883d906ea067407a83dd0432007
  | 71, 1 => 0x42168299049a0a2400282210313188503aa065025a01f41ae8269017a05b40ea82150832063424081b902b201a403683cd00ba05641b0844d03fa10240fe8225009a01c4024821102da0ab41de843d0822094423681e90242112401c821102d20164168801508320bc40648461038a095423a82a90372021
  | 71, 2 => 0x410a819508ca03840e08069052a0ac408481bd07da0344160815d04d203b40f28275055207140a2804d01ba0d2401680c904ba1164180842500da02d41508149052206d40108069016a117401c82450762024422481750272110413681a505aa06841248099000210f412e817d0642059404681d106d20cb
  | 71, 3 => 0x408a83b104d20cb401c821d02420e3418e8109031a01440e480c105ea02041d2828d005a0b3408c8119037a06041168485026206d423882cd045a0e64164820d0512069400c8435041206240d080a1020205841be829907aa083402a82b9041200441ea828905aa0ad4068803d0012042411480bd05a2029
  | 71, 4 => 0x409e8191010a0dc416484350572088415a80f9030a02740908345000201f411a82ad032a044421c817d05920af403c817d01a20c54032841501ea018400e8169019a0a341f08249029a07442008335062209d4188827104ca09e41b0826101f20514022818102b202c41388135070200940ac83f1007a0fb
  | 71, 5 => 0x407481f901720ac411683f90152016401081050252020420e8301070204a5024a001401209540dc80cd038a0ec40e080a18c8280d411683f9017a0a140de82e5029a04d408680c5037a0a441e4822101f20a74010839906e20f54126826d016202b410c809101a20b841d68175033200c41ae83d901220b8
  | 71, 6 => 0x415c806507d210441ac834d03a20d041b681c10202053409a8369024205d410e833903520a0420a819d06b2047411a83ad06320a641e48181066a058423c833103320cb408682b506520f04200818100ca0ec411a839505c200341f8831902ea03f413e811d0422050418e8241061a06141c8835d0812056
  | 71, 7 => 0x423c82a507f202c410080bd058207d41ce8295027a090421e815d056211441668059825280c409682a1039a0e2422281ed055208b63d4a045081209d4180c7a540821134000814105c20ed412c824103aa065409c837902b210241a2838d048a0b840b2845d043a04141148369087209741b88481050a0f2
  | 71, 8 => 0x406e82cd039a11c40ee8411058a02f41ca83e503720f14172834d03620c1416e836505b20a540c883d904aa12041bc83d1011211d422e83a9083a0cd423c822503ba0f14124847906820ef41188465022a0b14044827d05a2081422c83a9043a11540a4845103a211b41dc81a987c2806501281ad050a05e
  | 71, 9 => 0x404e80fd07f202e40ac80e9066300650308249039a0d240168279085a08141768201085200a41968265085a07f41888381084a0a740128261061a0ba41388375015a0c26248a011035a0df412a81f5001207c4190843507ea03840fa8315047a1034076832103ca07842428239080a0764218844505f2043
  | 71, 10 => 0x404e831907520b040068361072a0e4407681b502b20374228841d00fa0c040b4828d01430335036846901320e6417e808500320a64220801106fa06d413e80a5002a0bb413c815904e207c403c801904ca0c14038841d03aa0444118824508aa8175016a07107b2090423083e9009a08a416e804904c2109
  | 71, 11 => 0x4194842900fa0e5408c8235019a0da41148065087207c4042807900ba00440868051039205c423e8269079a80e500ea05109020b8401082fd086a015400282d5082a0d541ba806107ea0ba419280f9004a100419e8179008a0fa41f2803506da039414e818d008205c423e80d907e20c9401e8441019200d
  | 71, 12 => 0x40aa835d01920fa40a2829106aa0f7411683510262118404e83ad08ba0514184811906920164050806d027a0394142815d001203141a280fd08aa003419e8161089a05a40fc843d029211c4054829101720c940f6815907020d6404a83b9024a0f440a0834d04a2025419c841904220d041288281063a042
  | 71, 13 => 0x8001409a0d840bc804500da024500ca0810162090423481b101aa0ff
  | 72, 0 => 0x6456c5418eeb23763dcc591905b0516450a03140eb07263b6c8b58f4315f6402c1394072812501ca01d4003066642ac5b9866b06061cac0bd88da81e502ac4d540fb11c6260c82181c314963e4c80981d312c6400c0d58a231ef63f6a03d41028035016c5998b1b15b503cc52d8a3308163c0a03140ca81f
  | 72, 1 => 0x500aa00582331cd502ca07d865303e63cec779810b00b62e2c11140f30c16068c789890b2276424c4b9841a81e61eca02940d3041607ec0ed81cb0a0501aa06d4012814502aa011410280a612ec841861b22e5010c48186ab079501aa0418beb177503ea049837281860eec751846b0045010c7658843230
  | 72, 2 => 0x5008c6f9408281160e8c28d8ac31c26124c6e98abb1d5613ac5598dfb089636ec6658a9a808502ca00182430765008a02582128165034c08540b30056188c2f58b6a80a6092c10d81ba808603cc0254092807502ac06940228066026a011402b0945006a055848a80f646aa011400a8176098c745904a806
  | 72, 3 => 0x501aa045914a81b5022c8c9839b03d63f4c15d40431776470c77185cb06c6058c1358d3b0ee61bcc58585bb141635cc699880b0dd6020c05940d322560cec0a5823b19e61d0c21940f30d862bac88d89e31ab6338c3f586bb00d500ea04d8b3b16562cea0758b2a819501ea0198532816501ea015409a80f
  | 72, 4 => 0x191b2818
  | 73, 0 => 0x6004c7958adb20c6406c5cd8b1320b6402c5cd8a2b2086400c78d8cc310a61c6c04990331ff62e4c7f98fbb05e640ac7f58f0b1f06390c7f18e1b20263f6c5518fd30c66190c22d89fb134627cc7918deb139617ec315843b1386264c7e58fab1f863e8c55183ab0bb6330c3f18a7b0746078c2dd8f8b00f
  | 73, 1 => 0x612cc39d90f321c60bac08584cb0e56436c59983ab15262fac19183a31506436c58d845b0926126c37584630d96030c8418de31d962eec7f9843b089611ec35d90b316662a2c5318e2315c62d8c861909b15c6130c8598b1b21262c4c7b18adb2106012c7dd908b20d601ec571907b20a63a0c5299073207
  | 73, 2 => 0x62f6c3c58c0b1146080c2b987f318c6460c8ad8f330ad61fac8bd915311f6356c84d817b00e6030c6198f9315a63d6c8658bdb0e662ecc3e58c4b22760e0c6118f7b159637cc09d830b17e63d2c7a991332226208c28d8e8b0486442c8818ec317961bec279876b09d639ac085821317762aac87d90eb022
  | 73, 3 => 0x6326c7c98dd31196344c6e98fcb1a1613cc5ad8f7b1b76088c45d8cbb1b763eac659845b2266090c43584b316860bac21d91130426212c5b191c316c618cc24991331646118c58191db2336434c2c588130b06202c2fd844b22262bec6b990c3011645cc5c991bb22d6432c7598fb3182631cc7cd8f1b13d
  | 73, 4 => 0x6022c03984c31cb63f6c54d805b126632ec041806b1cb642ec68191cb11a6434c6058bb31eb646ec69d886319a6230c6c9805b19363f0c8bd82c31a26018c021811b1ae6430c7ad916b19e620ec64988b31af6014c01d800b070600ac8e982a31f46454c00d82931976008c7198ba30cd6040c6ad909b003
  | 73, 5 => 0x62eac199911b225625ec6f187931cd630ec4a183131b3631ac065891b1bb60bec6c18dcb1ba6306c07180ab2396162c60980db014643cc87d80d3013646ac851904b1f36410c5618d3b1126358c4dd834b1b6636ec6018da30ae62f8c8098abb12b6344c18190e321d63e6c8018ab319e621ec691899b065
  | 73, 6 => 0x61e4c23d8ecb0f36210c50981531c361bec28d87ab08b6282c1f98ebb05f6336c85d8e5301c6280c8ed8d6319a6058c0a58a3308a6056c0a18e8309d61e4c21d89e31d46276c6a58ca32176382c05589d32336348c649813b2316468c0958e1b1986042c299811b0206396c3d58e8b18b631ec349894b1bd
  | 73, 7 => 0x608ec571840b0e160e2c13182332016106c215901b0cd6040c035807304b608ac00189b30e06088c64d82430426208c29981eb009626ac10581db234620ac0fd81cb23161f8c5398f230d26362c0e181ab002606cc0c991631d063bec0c18b9302f6130c28d87ab09361eec51d8413062634ac0c5816b09d
  | 73, 8 => 0x613cc76182ab0f26132c7f987bb1cc6010c2598fd305c60b2c57982bb0e0646cc269864b00660a6c6418f5305b60acc0b980eb1c863e4c5698fc305a60aac7dd893b0f3638ac161829311f63dec5658fa3051609cc5cd914b090617cc141819b1ea6388c06d846320b6110c831811b0106022c0518f6b04d
  | 73, 9 => 0x6418c319851b05a63bac5b9862b13c60b2c0a58d6b2116048c78d8d0316a615ec1f582732126154c80d836b068617ec84184eb05563b6c1b1833b1d062f2c70d8d4320d6152c1e9834b0656080c0498d1b1c860c6c77d87e31d660c0c08982d30f56332c065850b06260bec0618bcb20460bac2998af300c
  | 73, 10 => 0x63e8c1e98e3306d643ec07d8e9b02660a6c1ad8bf31da6088c7c581e313d62f4c2d990d317f6184c1a185c321d604ec0fd820b11563dcc09183231756078c7cd8f5b169642ec5e185d308e60eac4ed81cb03b6226c7a1839b1df6408c37d8b831ec63cac4bd8b7305d63cec789864314160b8c0b1828b0ac
  | 73, 11 => 0x6208c645843317d6110c2158ae3162639cc81981d31d563e6c329912b2326106c5898dd3183645ec8b98e4b1ff636ec60191530246410c7298c530ce6150c20983f31796062c73990fb07263d6c305912b1866404c7e183fb07c60d4c2118fb30246400c7058c2b0cb6148c0b58e4b0c7643ac0c18c231fb
  | 73, 12 => 0x6008c27984b303c62b0c69986e323b6354c3ad832313d6432c1a991cb0e96166c26d84ab0e06134c13d8f3323462aec1618d0b0676414c1f98fe3123633ac86d90b303c62acc67186b3233633ec38984a3091609ec24d847b10461b4c23586cb15360a4c65984930896208c24183c323461a0c231845b087
  | 73, 13 => 0x60e8c2b989eb01e6160c2b591630ab623cc2b18553173625ec08584cb22761e8c065854b00f61dac50582e310d6000c2a1852307d61c6c39d8f6b13c60b2c395884b0a16104c8858d9b0a5613ec08987bb1ad6146c27588230096144c27183db1f060dec26583f31956440c6c1836320f6104c4a1879b1a8
  | 73, 14 => 0x617ac1e183731116180c09980330b86044c8b180c31d86178c2ed85ab1726168c20189831c763a4c1918ac323760fec07188730d460eac6e58abb22f640cc84589631c0639ec1918ab322d60f8c055885b0d1636cc54d915323863fec3e9906b0306262c1b985930a0637cc07d83cb2366452c25d83bb232
  | 73, 15 => 0x6032c18184fb21c613ac7358f3b1386052c0f5866b098619ec331840308e60fac2cd8f0b0b66228c62586730cb615ec04983a30ae62acc0dd86330936090c0298eeb18b6268c0b185fb12f611ec109803b1db630ec7898993029618ec08986430c56322c229861b1da6016c00d84330c6617ec411800b0c4
  | 73, 16 => 0x63eac14991730ab6060c6a5848b22b6076c36d88f31996088c00d8f8b0de61b0c51984530dd61aec64586e30d6616cc2118f830906188c10586ab17261b4c36586930496328c2f581db079624ac74d869b19063d2c351868b0b36108c639852b21f61a4c10d852b21e6146c74589fb02c61a0c46d84fb21d
  | 73, 17 => 0x61e6c719816b0f561e4c17984730a461a2c7f586b3133635ec81d89631c063f8c6558153025627cc26d825b0ef63eec4d5867b148635ac51d8dd31f960b0c3c187531de612ac11582bb0cc625cc50d87730e86350c4218a130ed61cec3958af30ec61c8c4d9875b0e26184c68d80eb09a6128c8c1820b1b7
  | 73, 18 => 0x607cc0d19123017620cc3ed90831bc63a8c3bd81eb0a0629ac5bd835b1906066c09181d3008628ac3e9807b0bb6178c8398e9303862eac2dd85cb20f606cc0ad80230db60f4c81d8e7b0356414c18d81930286062c3d98b6b01661aac2d5818308e6150c351902b0dc626ec6c987a3000641cc4c18e3b0f7
  | 73, 19 => 0x6350c33185e30bb621cc42d874b1a3631cc19d839b03260bec0a991031c96438c2d580a3151621ac4258af31916210c719886310761ccc7d9837b19960d8c0ad8d2b1b361e0c19d814319b604ac6c1875314c6174c2bd874b02e6184c1018c4b0b961fec5ed8a5b0b761fcc5e9880b0fd6018c529853b215
  | 73, 20 => 0x61fec6798adb0b761fcc67188db02261d4c32186eb10d61bcc47586cb0da6232c45d8ae31936230c45987cb1f66390c5b9862b0d76212c361859316f6180c14d869b050622ac44d8eab03c6446c1dd888301e61a0c449887b0f16214c211837b1ad619ec445827b06c606cc189910b1ce643cc06d85a3127
  | 73, 21 => 0x610ac2a9896b080639cc1b5898312c6004c2b5846b1686254c1b18b331ed6252c3558e4b068624ec719895b12662d8c47d895306762c6c4a5894312362f2c48988f31216100c481804b1f761dac3b9892b1e66462c2e9867310e60b6c3ad834b1b261cec3a187831606174c32d885b05661c4c1958d7b0b9
  | 73, 22 => 0x6240c5dd8ff31406274c46988131036272c12589fb1386208c22989f30f4610cc285822b17163b8c39189cb0736086c5c187f30ff626ec4cd88a30e36108c721832309763aac1c9818b1346264c005845320b6110c2b1839b06363aec6558ddb0866160c5ad897b0a660e0c0b589730806220c0dd900b212
  | 73, 23 => 0x6222c25188e315563c6c55d8a9b11f6122c7e588cb1da63eac45d8a8b1ed62a4c6e1852b14c631ec6d5863b09f6156c06983b31246200c3e18a6b1e660f0c6358a53145640cc2958a4b1446290c50d84031476284c5f5893b10860f4c7fd85c309f616ac50589e31916276c415825b0ec63f4c4898ea30ef
  | 73, 24 => 0x624ac8c181fb22e6156c2d58c4316762cac8ad81cb11d60eac2f188e307463e6c2e58b2315f6002c5858aeb08161c2c58185a312e6152c4558a930bc62a0c7ad85cb20660dac4758ceb1296254c44d861b0a161aac7fd834315a62b2c4458a6b027624ac26984831fa6244c5618ab313d61f8c211858b1a3
  | 73, 25 => 0x63a2c1718f3b1386112c10986c31776012c4d58043055639ac17582cb0ef62e8c4d18b2300a61bcc5398a7b16061b4c5d18f1313262bec01d86c315161a0c5c589b31b8619ec5c18a5b1c4628ec5218dab12d6198c36d8b7315e628cc4718aab2006298c34185a31426286c731867b121638ac3318b5b168
  | 73, 26 => 0x603cc06d8a5309e61dcc5498c5b18760e0c52584db0ec6314c6158b530e3629ac8c18623014614ec19986530c1628ac25987431866308c5518a231de612ac771872313162dec1858e9b0c9617cc8ad85eb16b61dcc181863b0b8627ec24982430de6306c6018a8317c6432c4f984630da6018c5a1874305a
  | 73, 27 => 0x633ec5fd842301d62a0c5f1916b1a7633cc5ed8a7b06f6206c7218ceb166634cc6718bd314e63e0c40980eb1a56336c5e58aab0ae63d8c3fd88831996010c6898cbb154623ec64d8d0b196623ec65586fb194620ac6758b1b19a6324c5d98c13103624ec01186db17c63cac3fd8ae317062b6c63d8c6b18c
  | 73, 28 => 0x6232c6e98dbb11f6372c6d988fb1b8636ac4798da301e6300c00d88bb18c606ec06d87831b16366c6c18bcb0f46364c6bd8c4b18e6390c05187531b162d2c681835307b616cc3c5873315a6306c7e5908b1ae6356c72d8acb18063e2c7d5906b1a9620ac6b58d431c66358c6918c0b10a6162c40d80631aa
  | 73, 29 => 0x6362c85989531ca6382c68188531c76380c7098dfb1bd6092c6f182f31356236c31d87d31ba6232c4ad8bc316a60d4c0b98bfb11461f2c5d58bd317b60f6c46981731e16370c28d82d3226637ac10d914304c62cec6dd805b117624cc6ed90231b56244c27582ab2226240c78182331656236c2e187d3183
  | 73, 30 => 0x623ac09188e3184636cc7698cb319763b8c3818eeb1db6002c7698c9b1d96012c1798da303763aec8118beb12d625cc2a58ea300960bcc5a58e5307f6144c371889310c62e8c34990db12a6272c6d18c6311063a4c73d80131d1639ac5f5853313562d2c70583e309c61acc43d883b1ce6392c5c98e631c5
  | 73, 31 => 0x625ac3cd83d314363cac52d8f2304963bac62d80531786314c1fd82db1aa626ec4618e6314863c4c1c18a33175634cc69d851314060b6c8158f230436450c78182530716310c76d8c3b227600ec6198dcb1a16344c5e18c2b07c60acc67d899b1166242c7158a1b1de626cc5d58ce319e6138c4e982b31fd
  | 73, 32 => 0x18f931ef62a8c7b58f6314b6168c4b5890b1d6629ec6e582c312b631ec3dd8a431ee63d0c79d8533146636cc149893318d
  | 82, 0 => 0x54aca2a1573aac95534a971545200450a8ac6941729f65070a72145eab175122a0814f329125462ac514f72a80543c800949ba833560ca88155c2af454ccac01590284e556ea0614cf2a745448a94d588295b5434a6c900028cf55f8a2894a5a897561caaf94902b3753a4aacd55e29ec5290ac2d5182ae5
  | 82, 1 => 0x5402a73d47caa445136a0d9574a98e52c8a1e94e0a93c5186a1494092b2554b6abf952020015188a3654ec28cd548ea8d957b2a395644a919589aad7516aa10d489a8dd506eaba1515291952aea041418a92a54dea59d52d28e55504a5bd51aa8af55aaab3d5022a3c53cea46d4cca00354bca425000ab36
  | 82, 2 => 0x5194a065504299055baa48541da82b5270a1d149b292650cea92d4e3aaec5360a0194f6aa025118a8e948ba83e509ea2cd001aa0751aaabe950ba8f6502aa8ad4042a2f524ea439468a9ff531aa8dd48b2a3251daa079002295252e6abdd50aa82a5026a38149eab1c5060a7e14682ae3535ea5b548c2aba
  | 82, 3 => 0x5140a5e1452aaa5537ca6554a6aa755658a95d4cd2a5951ceaafd52a29545302ab6d41d200055c8aca14d8aa77400aa00d455a0025442a6cd4e9a93e540aa115540a9ae538ca2554a7a8885262a6a543428f151388015450a9fd5580a84d5622ae65256a93144c28f353d6a4c9437a9b555bca78546f29d9
  | 82, 4 => 0x29aa542caaa94d2a8be5424aad9001a9ea53fca16146fa8b1
  | 83, 0 => 0x5636a045467a8a1526eaa7555ea89d52a2a35d56ca92451f2aa694a6a8d155aea4d146828cb50fca249464aac4554caa6555f288d567aaa4d4352807541aaa4953228da52eca1a555828ec519ca3ad582a8505328aa294042a465034a48d4682abc502eab35463a9315598aaad401a8fd504ea171492a8e9
  | 83, 1 => 0x607ac01d827306555dac13583d307560d4c105598b010601ec1b183cb00160fca5b948829f25046a8a959ca816544aa1cd454a8e76052c1ed838b02f60ecc0ed808b04560caabb5826302c60d2c0f980c30726018c1ad83bb00060faa77d4a0aa2252caa27940ca9635204ac5983130855328a8f9499a9e0
  | 83, 2 => 0x55fea47d41e2a64537eabb1442a962523cabad444a83a514eac854af2ab95306a13d4beaafe51daa25957da8345056a2d14bc28e051d4abd9587aae55206a42d4a9a9e45230a3694cea87e52a0a55548aa95b5142acd5417aa9d5228a10957728e450f2a2c156f2b085558a095516300660f8c185818b078
  | 83, 3 => 0x515eac35567a857524aa475585a8a8509aa4f14c0293a5394a1294bfaacd560eab254ce2995521cac4d4fc29045590a1ad50ca977513aac0d561284b5488a12555f2af553a0a915486282c55f6a0f54cca8fc51e4aaf14c4a8fa560ea3dd521a824520ea92581330685072a5995242a9b5576a24955d2a95
  | 83, 4 => 0x55dca585836306b60e6aba9574a87154eca4e9573a9be524ea919444a9345246a1bd433a95853e8a4bd5392ae55192a2114cc28665612ac9d4a8a89f50bea4a1535a98655c2ac5545a2ad850c6acc9589294450c2ac798352b3160d2ab5956aa9a5522eac95400a9165282a74145baad450bca619428ab0e
  | 83, 5 => 0x51e0a1154e428995616a405445280752d8a5514b5aa1454fca15d4b12881549caca550ea93b5072a6f54ba28ce53e8a675465a9b95116aced4b7a80552d2abf5428280f5102a55557da8ee50e8a5b54b52a1852cea015522284950e2a9ed530a92c5050a6ad561296450dcabc1494a8255350a001546aadf
  | 83, 6 => 0x5666a0ad46f2975504cc1c559d280755e4a6314e528ae5146a77155028ab52bca41942b2b1f5646a039436297551a6a8514b82819516ea5a549d281652f8ace54bdab38550eaa55434a96b5028ac614f528c452aca2d14a929d05482aa15519aaed5128aa39c99b0255664a9955872986525ea07544d2b20
  | 83, 7 => 0x5678a5094c5a80b5076acd946faa0e53f0a4114c42ab15204e53d815280f52b4a76d45ca8b85636a56d43429ee566aa67d535a99b502ca659481ba1a50fac1e183b2834535aaccd49c298b534caa894c0ab0a53fca355420a9e952e6acc14a52a7d60eac1c9406b04053f8a0254b8ab2d55a2a88d4a3283d
  | 83, 8 => 0x5042a8b54d229b65344c1f983ea9c450aea75559a2a0a5028a06d4d3ab32501eaa11828302e5662a33154ba89f501caaf54de28625194a7b54e4a9d95228a2c946428c25064a02948ca99a530ea1dd4fca80b532ea24d4e0a8c05380a859429298d5048aac948828215422a06d4c229ba5560a4c140228ce
  | 83, 9 => 0x54d2a02555928e151c4a87d4eba8b85022a6c944e2a1e505ee629819295a5538a0b14afa8d8504ea77941328c551acac9949aa86652b2a379469aa3d53bca08d4ac2a6f51d6a7354312ab6503ea3114ab282d51c0a3a951da90350c0acf14dfa9b050bec1fd59d28dc503aa6214cf2820527ea25541428db
  | 83, 10 => 0x6116c225442308a6110c12550e29fa50d4a7bd543aa3e51d8a119440a9f7521ea7854bd28d35370a319574289451dea399492aa6152e8a9bd475a8946072c0b5831283d5340a1d151daae160e0a0358222a4d5106a70d42daa1f5044a7e956a283652d4aa09513a8355268a6e54a828a45068a5094e3a968
  | 83, 11 => 0x54d8a1914b128bf50eca8a94372a0a544eaa9d5002800543aa3a548f29155428a88945ba9595260a5d54552a1f52aaa4a94d0a90f5106a5b944f293050c0a445482a9915254a171488290253bca26542d290d51fea95558228595218a5a54ee297f54aaa5754c9289852c6a42958f2870547ca915426a88a
  | 83, 12 => 0x541ca67150aaa33543aa8314742a795184ac314e728935436a2b54bda8865488a581553aa42547aa23d499a8535264a2754932a3e55aca1f1565292d53aca57d4c5a92b5242a4a5595aaf350f4a505595286a541eaca5505284b5404a30d4ffaafd5306a1d94aba9bb5412a4714faa8db54cea2c94912b37
  | 83, 13 => 0x52a8a6d951229125200a359447baa86036c0094f4287d5594a6e144829435014a1e14f7a8ba5136a96944ca8b95194a2695002a1a538aa3c554028c55164a51544bb043600aa4ed53fa8025338a489464289653aca50949c287b6002c001805a87850c4a7ad49b2935549ca17d43328c55494a37d50ba8cd
  | 83, 14 => 0x5546a0c5460a87b544ca39945b2970516ca3ed52ba96e52c6a8f54fa2a6f54dca95152ea8ba52d8a51546428dc5646a75947729c752d0a8d1488aa98524aa5894aaa8af5554a8e951ba8d65184a57143ba8dc5154a2a14f4aaa5545eac71471ab1952b0a5d14082a29520aaa2559728a6512ca97d4a32a0f
  | 83, 15 => 0x527ca3bd48e2867550ca92d460aa185504a4054f4a8e653a4a79d4c128435594c041806a81751f4a7bd556a98c601ec031463a8f7518ca2b54be300e6014a0fd4aca89e53c2a5e949aaa7b520ea605529a9315556ac9946c2a6351dea3a14bf295f51dca87157fab395064a30153b28bf53f6a55d578a96a
  | 83, 16 => 0x54f4a5715692a8350d6aa8d5052a185078a40d5082921539ea6b142f29855240a8114212a9f5476a39154f290754a8a9d14a7aacc5496a6d54d02a625224a4014d8a9fd550aa97d41629ad5350a175428a9cf5584ab8541229a650b6a2e5437aa9652f6a659563a80c54f0a8fd4f8aa755320a9f94cd2a66
  | 83, 17 => 0x5518a755474a8fe50fea36149aa8fb5272ac3147c307a6030c0a14c7a8785238a4d947aa9cb53e4a70943b29c95380aa55563a85350a0a4b9557288b54e4a50147c30176104a6f556e2872602cc0518182a1d60a2a9fd4b32adc5640a3c14d72a705040a4fd4e2b0035670a6e9438292b554ca8654852a69
  | 83, 18 => 0x565cac9959ba9085478a461481a83f5438a46943fa94b546aaaf548a2b11553ea58554f28d451a4a7814d1a88f6044c08551fa9da528aa48948529b45574a8ed56b2b12525ca76559daa8b52fcabbd485aa8c5466a42554a2a88551eabad442383f6040a56980f289d5612aa454a7294c5206ac15546a94a
  | 83, 19 => 0x5178a4f15112b2a5402a491553a8735080aafd571a97a55c0aca155ca9b7563ea75548f29f7516aa9754242ac35570a6cd58d292f5310a80155ba9ae54e0ac5d55a29a95628a5394b92ad954c0a7dd48aa8f555a8a5a1569a92c53eaa9e1414a98a5240a275593aaa95272a5c948eaa695120a5a55502b04
  | 83, 20 => 0x5536a109588a96d51baa6d54b5aa6d6062c0bd51a2a2952c8aa8d5412a27544ca47d42aaa28555aab155792ada5284ac054a9a99852f8a659816b058516ca24157929485320a5194d02ada5270a1ed50ca943516ca5b1514298c502ea625509aa085280aac5574aa385180a7c950328bf5326a0295742ac3
  | 83, 21 => 0x54aeabd141729835088abe94ec2af760e8c09159e298254faab694c5a9c753bea69957928e2712ec0dd4eeb0345300aca94e82965712cc0d94edb0335348ac09521a9a25308a9854ea2aea55e0a13d4bea8445646aa6554baa4c5380abfd4bbaa455154a58151c2ab55314ac594bb2a4155a0a2ed57c28a9
  | 83, 22 => 0x52e0a3794efa8fb5356a99d52928465216ab7d47aaa4a5648a7854baa9a35636acb581eb03b5648a34d59ea90353b4a70d4b8a9935232a98d4eca8615116a3e14132a1b5600a81541c29ba51d8aa6941aa99d5406aaed4c72a5a536ca13158129a755f8a7f5419aaf951a4a531460aa59530aaa414e4a997
  | 83, 23 => 0x530eab295702b3d5656a8b142ea87b51a4a14d4c7a8595394a16956c2a065384a9c548d2b345370a46553bab21558ca1594dbaa875506a9d5510a854521ea2dd47da8fe53f6a6ed40829f4501ca6d1539aa6852caacb14d7a913535aac05569a9ac5668a7b5481ab3053d8a609426a98f53d6a12d534ab24
  | 83, 24 => 0x5606aa91539aa0c5516a84d408aa1d5004a9214392a105592aac94f828ac53c6a0dd594aa0d506ca6b143729d454d0a75d50a29d255e6a9f54e7aaf15254a82144829cc560aa1b5500a9915062a68550c280455aca51d413a9d15578a0514e6aa7e5046a795543a9c25008a70553daa7650d2a68d4f12a7a
  | 83, 25 => 0x53e2aad940faa40503ca7c15512aa150f8a83d40c2a625122a83557ca8295064a89543029ec561aa9f544528a55010a8e5444a81a5388a8cd424aa9b565ea2394f3ab0a5140a055517281353aca11d56d2af253c8a0754a02a985512ab555282843552caa195302a0b706cc1bd4eda9dd5378aa154ed2adf
  | 83, 26 => 0x52c0a3315262a4b53bca7955582a065582c11d8233012555ea899512aa045520a2f941f2a5b54d4a80d4522aaf5090a7bd4fd298655fea72d42f285c53e6a3d14a52a5855faa9f1524a85b5266a7c958ca95753e2ac61458a82d548ea0a95182ae7508ca0d54a9aaf5562aaa9142aaaa1525aa90d428a94c
  | 83, 27 => 0x5336a8c1575a998508ea57d569a9b85590a64d56929f955e2a6454aca88d5648ab0554ca8225630a03153039f760a0c199526a9fc5492a34943aa9285412a1394e8aa81517aaac943d297750b2a601579ab0a50e2a84152529e250e0abf5481aa0b523ea9094f5a9ed5524e3e9825aa656090a8b5508a84c
  | 83, 28 => 0x60b2c159579287c555aa38552b28f25104aa21440305760aaabc951faa6c54a4ab2d5672a8c54f2abbd58ca8045376aa3982f2a505002a5254e62a7c511aa4c15702a4e52f6a19540e2ae655baaa114b029b0510aa57543ca8f354c6a9b942aaa3f5044ab7d505aaf15668a68543aa99f509caad156daa38
  | 83, 29 => 0x5550aa355712a515532a9a9587ab0852f2a9b54632a4250aaa9c543528215174a7354ebaa3d5396abc94112b03562aa98157aaa5f508eac0582eb05c608aace5406a8ad5134a6f14e2393560b6aa7182d299951f8aa5144128875618aa4d4432a5e51aaa1055172b1c51c6a971443aa8f5100a2d54b2aa8e
  | 83, 30 => 0x53baa37553e285055e4a4b54202a4150deaa59548aaa951aec13982fab3853caa431457290d50c6a1a545c38a6611aaa1154e29dd5548ac75527a8e15650a29d563290650ceaa19579ab0d5202a2f15392ab1554ea5a5451a84a51feace14f1291f54dca9514512ac051faacb955628a65324a3cd4582a6c
  | 83, 31 => 0x2ac85286abd5830a944555ca87d44b282c5666ab0546729e05632a7ed4e929f35660a47541229f05544ac754712b265398a1914842ab3715cc239532a95a
  | 84, 0 => 0x6004c1d9838307560a0c1d18383072609ec1c583fb9e673c2e74984639a9719ce261c0538af60a4e8d1c253a9e7396e681843b9c5736ec211cc838c1710ae281c97ba6072cce3b58023958742ae725ccfb0867388e6d9841b98f73d8e9a1c973a5e731ce55dc313030748cc08182db0816100e8fd80f305a
  | 84, 1 => 0x7016c07d80e30196044c055810b0816100e611c82b8ca70b8eaa9cdfb9b37144e451ca5b0867226e111ca6b08770dac1f9813308260a2e1ddc7eb8c770aaea89cddb9376026e6b5c4eb910728cc20dc87383c7290c211c33b07d7500c10983e3a7b607ec1ed83d30126092c18d83cba806036c1e183bba7b
  | 84, 2 => 0x6046e935d4b38f770aec149d4db99960c6c07d80e3a717494c075d35ba616034e8e9d4eb9fc7084ead1d0b3812714ec23d82330016032c055800302774bee955d27b013744ee88dca238ba72c6e241cdab004745ae4c5c7639127530e899cbc3a31741ac025d163a226010e80dce739b27020e24dcf93abb
  | 84, 3 => 0x728ac021c58b96860dae0c5c32b9167486e78d81e3a357482e9fdcf138506108e2e1c31b08c6006e83dccb393e73ace87d80ebaae70c0e8f9d183aac73b4e5b5c51b0877192c00dc7039937278e731d0f301a754ee16dd1bb9d86074e8add5239d172cee27984238c4600ec1c181730066094ea25d40ba73
  | 84, 4 => 0x6008e5f181cb058610ac0e181ab018723ae765cc5ba0674a6c0adc11b92073dce7a5d0db02373d0e605caeb08c72f6eabdd54ba9a6056e9d5c0d39397086c149ce03954611ec045808300d7468c09d805ba177348e635ca53009716ae5bd837383470d6e92dd1e3a48750ce7a9c29b08770d0e3a1cceb988
  | 84, 5 => 0x6010e5d5c54303860aee35181b3037606ac155c6830336068c0b1840b0596052ea61814308060ace27d821303f7522c1e9820b03e6050c1cd805b82b704ee06d81e3ab97566ea8dc3eb85f7452e26d8023047723cc095819306f6054c239846b024608ce085c0eb8146074eac1d55b9c17070e071ce9b8e7
  | 84, 6 => 0x6114e005c4439d77214c1b9c47b902708ce099c47396a72d8e14984338fe6014c221cd53883739ae411836b88b71f6e0f9c11388a72bee595c27b08372b4e3d5811b038606ac15182eb05360b8ea81cbbb8e3730ae1e9c1d38df7254e7e5cee300972fae2b1cc4b97271bae601c3a383771b6e491cfab9d4
  | 84, 7 => 0x60c8e54182d3034608ac1c1823b85960bcc1b1835b06060a8c14dc1438c87252e34dc24b871724ee845c75306e7504e73dc733a0e603ae775c613923719ee115c3539977244c0add05b8e560dae9f1ce438e47412c069c1a304160cee1b1828304f6088c101c18b03e60c0c191813b04d6098c0f581db00e
  | 84, 8 => 0x6044c171810b05960aec15982ab0546032e911cc638cb7570e45dc9c3a1371aec04dd1eb82c752eea1d81e395974f4c0e980b3026602ec22d829b0157132c19d83230736028c2098343089609cc17d806b003609cc11583ab87d60c0c1cdcb0304b6040c0ddcae3048603cc0d1836306772aac16d81bb06b
  | 84, 9 => 0xc1a9d0d307c60f6c1a583cb0777438c08181b3a19603cc0cd832ba046096e80582439517250c1b9ca6394060dae471c84b8d1740aea29c79ba7874b6e80982930166028c18582fb05d
  | 85, 0 => 0x7500e9edc4fba1a74b4e045d19b98874f4e6d5c99398774f2e9d1c0c3a3b70a8e6bdd37397974e4e9b1c37b969741ae4a1d0c39a074dee6c1d28380872e0e199caf3a6974cee821d1db800700ae065cb5ba4a7420e681d03ba04748ce351d0e396072aae85dd2e3a037238e105d5cb9907352e98dd2d385d
  | 85, 1 => 0x70e4e9b1c103a457336e649d46b99374d6e075ce2ba1774b8e889ca03a2d70cae06dcdbb9d27498e9bdc52382571ecea1dcdab93b730ee915c50b8f07394e651cc1ba8674fee07dd3c3a2670bee6bdce33a63702ce8e1cc6ba0f74a4e985c2db814736eea0dd3eba767384ea09d3e39097156e0d5ce03aa8
  | 85, 2 => 0x74fae0b9c8839e97106e8c9d3e38317166e0b1c26390e73d0ea51cd23a3172a2e0adce5b9e67526e9d5d26b9a9752aea41d353a8c71bce421cab39a77330ea51cceba2c7298e09dce2b9e1720ae691ccb3982711ae431c3aba727498e689ccaba8d732ce9c5c10b9cb71fae765cceb99372fce21dcb8b906
  | 85, 3 => 0x7090e291cdd3a6c73fae285cda3aae754eea75d24b83870b4eab5d52ba85748ee379c56ba6273bce6b9d563aa47382ea39cf8baaa7544ea11d2f3a60745ee421cf3b8ad701aea99d4fba4274eeea71d2c3a597542e6c9d4bb9d073a6e455d1c38b57506e0c9c8a3888746cea09c1a38b9709ce44dd19b8b1
  | 85, 4 => 0x7512e799c04b806726ce4e9c7739e573b6e021cf23a6e726ee829cf1b9d874c6e145c5aba8373ace01dcecbaa97502e785c9a39df74b4e135d0338b174fae731c01b8d1725cea4dd4d3a7373a4eae1c95b9d07382e941d37b9bd7372e499d5b3ab27096e9ddc54b9c6756aeac5d2739d072ece369cf8ba72
  | 85, 5 => 0x7484eaedd043aa1741ae0d1c18b9097522ea61c3eb8997468ea81c1838c57406e0c9c17390372c8e0b1c5b387d720ee58dc1538d173f8e08dc0d3a887536e8d1c0738267044e3b9c79b8f972aee095c77b9527040e7f9cfd38ea7296e7edcd1b9f371cae8f5ca33a1b73f0e671cf6b8167022e7d1c03baaf
  | 85, 6 => 0x74a6e411d123a1e70a2e135c81ba1d7250e00dccfbaa07060e375d11384e7098e2d9c7738357132e669c24b845726ce3cdc1aba167090e3bdd0a38017080e471c6b398f749ae119c1f391b731ce111c1e3a68703ce241c3239b97424ea85c1539867006e861d083aa07050e349cc23801742ee83dc1d3837
  | 85, 7 => 0x7196e019c22b93d735ae089c263a357456e181c2db8397084e981d5bb99874a8e6b9d36b85e70b0e011c1eb8547152e965c2b3a3170b8e155d28b94470f8e9a1c0f3a2d70ace8b1c1039a87454e885c5939a67214e8a1d0fb85370a0eaedd3c389b735ee965c29384f74f0e015d2c38a5744ceae1c5539a1
  | 85, 8 => 0x737ee0c9d25ba3e70e2e1a9d3bba787476e0a1c34b90174eae471d1d3811709ae6edc173a43746ee1b5c33b8ba705ae0bdc35b8657082e041d02ba607004e69dd3239de717ee005c20394071f6e6d9d39b86870c6e02dd01385f738ce965c04b849727ee6cdc13384e7478e8c1c0438487362e095d1cba2e
  | 85, 9 => 0x716ee975c4438837212e5d1c7739ec752ce209cf5ba6674ace219c40b8617518e1c1cf3b84774c8e951c1838697198e781d49b84074b8e949c14ba9870dce0a9c943a4a70f0e545ce4ba8970f6e1d9c14b9d57510e5d1d48ba4970f4e1d1d2738787298e711d40b87570e4e091ce1ba7e716ee9c1c0b3851
  | 85, 10 => 0x7144e275ca2387c70c4e191c38ba00756ce5a9d433a7970d4e4e1cffbab272bee9fdd3a3894755ee545d38b8947552e531d35b83a70e2e801d53385270a6e9a5c1bb86a71aee7fdd4fb84f70a0e99dc47b88b7212e5d1c7cba9b711ce229cbb399973e0e0a1c34b9237534e501d30b88d710ee0edc713a99
  | 85, 11 => 0x714ee071c8c38137190e309c9b381a7212e2add4eb8c67180e995c0cb879722ae369c5c3a5b70e6e435c5cb8b37156e5d1c373907701ce2d5c58b85d7206e029c5938aa738ee5d9d4738567128e3f1d06380770f0ea51d46b8ac7150eaedd04380470cce291c50b86f71deeae9c51b89e7024e39dc75b813
  | 85, 12 => 0x7100e7adc4b3897724ce1f9c5eba2f712ae009d5bb8d3719ee6add5a38cc744eeae5d5838c870f6e4fdc47b8347172eab9c3d38b2744ae239d5abaac7196e755d11b8b67566eaadc613876722ee4f5c11b88b7062e2cdd53b8747570e2a9cf73a207114eac5d5238ca718ee88dc9d39ec7160e215c64b8c4
  | 85, 13 => 0x704ee075c5db8bc7178e3e1c78b9537292e2edc7b38f072a4e295d28b84b703ee061c663a4f7036e051c7538e57086ea3dc07b8e671c8e9e1d1db83d71c6e375c62b81070fcea31d23b9417222e385c6e388c751ee4edc17b89171bee36dd21380b7008e35dd4e389b7000e365c6ab8c37264e0bdc6a38d0
  | 85, 14 => 0x721ee269d5d3913721ce7b1c5839637334e2b1c73396a70a6e9e5d34b85e7218e419c5a38e274aee0cdd3838a871c8e565cafb85074e8e99dc2c390a7208e5d9d32b857720ae3f5c60b81771c4e031ce1b8fc74bee0adc10b90271f6e359d02ba5e712ae559c23ba6272c2e3f9c7aba027152e961c7e3a55
  | 85, 15 => 0x70c6e161c9c3a9c70bee151cd438f071e2e4ddc76b92a7248e739d45ba927252e48dc80ba057084e2f5c6f3870733ce539c93b92274eee809c1eb9207096e129c92b91f701ee335cc3b8197122e349c62b9017508e359c20b83974d4e185d42b9917284e45dceab87d720ee0e1c8b397970e6e451c883964
  | 85, 16 => 0x705ae529ca2b9097522e3b1d59b9e5710ae261c6938e37252eaa9c81386b70c0ea55c433aad7378e5e9c6fb927756cea99c7f386870bce349c6eb9237544e3edc32b85b7520e205d52b9b872e6e4fdc9eb93673aae3e5c4cb85a727ce4f1d4eba497556e76dc42b9b171ece3e1c6db9227270eac9d4fb8f5
  | 85, 17 => 0x71d2e791cb7b9687224ea8dc80389c715ee5b5cb3b94373a6e7c5cb6396574cae665cf8396a72bee9e1c02b8a972bae10dc8cb89172c0e571c7fba6671f4e0fdc4bb95a74b6e565c4db8547000e555ca838f274ace4d5c4bb93470f2e3a5c7a39b97134e535ca439b57216e0bdca3b8737296e519c5d390b
  | 85, 18 => 0x73f4e62dc0d3a88752ce5b9c4c398d7310e175cfa395e7178e605c2bb95b71b4e619c97392f730ae601c0aba927126e609cbf391a702ee2f9c49388472f6e551c963891725ae4c1c7a397d72eae231cbd39737284e445ca7380d72ace779d36b97772e4e055ce73a8b72e2e031d2bb88970fee485cb8396b
  | 85, 19 => 0x72aee669cac39b172a4e54dc8f3a077480e4cdcd6398a706ce361ca7b8ae714ce6a1c9339497134e5fdcd339a17268e4adce3ba657286e691cceb9317182e339c4938b77112e0cdcd1b99c751ee0b5c9639a27336e1bdc9839fe732ee96dc90b866725ae2f1ccb39937182e211d2eb87f74e0e655cc93969
  | 85, 20 => 0x7118e769ce8b8187024e071c75b91873aee735c8db8f773ace731d0eb9ca7360eae9ce7b9c872a8ea3dc61b9a6744ae5b1cb6b8c67342e84dcf73a2072cae59dc6039bf7376e591cb339bd7424e6f1cdc39917282e679c56b961717ee9b5caf39ba7368e5a5d0a3997728ee829cad38b87366e6b5d11b93a
  | 85, 21 => 0x7306e4c9c85b92c7344e5c1c523a3971f0e7a5c0539c273d0ea59cb739c07468e039ccdb96b7142e8a9c78b90f7328e335cf1b97971dae435cf539e27138e5e1d14ba9e72c4e611cf03a84744ee63dcc83995737ae6e9d1738f873b2e339c5f3a9974aee9f9cc939b47442e3c5cc1b8cd73b0e3b5cee39d4
  | 85, 22 => 0x73c0ea89d27b9b6736ee0a5cf7b8ec7134e6c1d0039ff74a2ea71c02b9af73fae5fdd5d39df70f2e625ceeb8d27488e1ddc8eb9aa71d0e381cfdb9f874ece651c9db90b7232e5f5ce7b86d7346e385c6cb9f973eae939cc3399f7340e5d5ce43a3d70cee5edcce38dc71aae7b9ce3b99971b4e7cdcf6b80f
  | 85, 23 => 0x7436e10dc8cb92c74dce51dc8b3a1c7432e6f9c1fb8967430e6c9c68b92f7426e4adce9b91573fae729c87ba0c720ae97dce4b9cb7422e82dcd5b9397414e435d0839fc725ee839d04b954701ee30dc7a3a0c71fae955ce239c5740ce029ce13a07734ae7d9c4039be71fee3c9d023a01734ae3e9c74b984
  | 85, 24 => 0x7260e771c75394d73f6e385c92ba307456eaadcedba1670b4e561d1539fe7372e525c96ba2e7428e54dcea38e5750ee521caeb9f871b8e47dd143a2474ece77dce8394372b6e839ca6b9f3724ae365d10b9fa7424e525d12ba207256e7c1cf8b9217412e9e9ca4397b73dae47dc6aba1f743ce705d473943
  | 85, 25 => 0x7448ea5dd58b9677180e605d25ba4373e8e40dcb33a487482e7c9d51b900753ce589d233a3f73ece0fdc9ab97f73deea61c3738667176e8f5c5d393b7264e8f9d1bba1d72cce8f1d1abab373cae3cdc4cb9587472e791c77b9537470e8cdc2eba367464e2add48b9ef716ce2c1cb739317234e0edc5a3824
  | 85, 26 => 0x38827402e8fdc683a1972b8e541d29b9c770aee56dc7a3a0f74a4e8e9c1cbab07320e941c74b8c870f6e025c653888746ce529c9f38c270ece32dc0338c77316e20dd1939457278e7e5c853a28756ae5b5c633a4c748ae1bdcfab904
  | 94, 0 => 0x64ecc5b180bb38d6618c9ad928b40c60decce9807b21262e8c2ada02b257662cc85d40031ec67fcc00d95ca80365dccb7d948b0ba65ccc1a99acb32b65a2c0ed9dfb339655ccff1953b3296504c5c996cb1d26598cbe998e323b62bac3dd9e9b17960f6cdcd40231656390c269858b25263e0c28588db25b
  | 94, 1 => 0x635ac1e9918b2026698c4d58f5327d62aac1d58b3b30b64f4cde984e336a6074c91d98eb2e36406c9f9898b001500cc85580b318d6298cbed993b2866630cac1934305e612ace1d9b0330761e4c1a5822b3ce6024c315840b020640ecf2d845b12460bace399ee339d6762c30180730ea6816cf2191c32f2
  | 94, 2 => 0x672ec2dd9c633f6677aced19a5338164a8c3e1825330f6456c73584c336c62a8c8e98f9b8726124c61995a316d6658c1f5a0031a36164c161930b35e6494a00185033a6679acfa5991b3fb64dccccd829b34866acc8f994a30ad673cc215830b3e76060ce019b933d5644cc36d9f330a66510ce3d994335d
  | 94, 3 => 0x628ccd9d860b02167cac4759b8b0e46028c3cd97cb1fe6296c3bd9eb34046114cc4191530bb6498c3b18fdb317612cc6a59ea332a6232c6bd894389f6200c331a06b2a661b0cb79c3e302f70fcc09d9e4b3f470c2c2f985eb84860e8cbb591830d263d0c795847b89d631ecf15989b0fe633ac425840304e
  | 94, 4 => 0x61c2cee981f3347636ec22583230156780c011403b152649cc11d8c2b03c6664cc7d9c9306e6228cfb1932310667a4cbad94b316163fac84d87733026696c2e19b0b15162f8c159816b3f2628ec2b981cb3196066cc95a07b30560c4cdbd82930e964e8c45d9ebb28d62aecc4990230df638ad02197eb352
  | 94, 5 => 0x66d0c88986d32d26530c39594cb0b56010c82180eb196614ac7e997a31ca61ecc3b59ef302964f6c71985630d566a8c84195631136196cb059fd33f862d6ca2d854b40263f0c5d9849a80c62f6c3c18de307260d8cdad82033505006c2e586a32c6632ecd699a032b860a8a03588ab3c35010cf0591fa805
  | 94, 6 => 0x613ac6718c3b088641ac7018efb11c6486c3f581131f460d6c4b9854280a637cc97d9bdb145613ca02593ab1eb65e6caa992b304b6284c0b1403330166b6c6d98e8b32263c6c16588d30996350c4c1846b13a604acb41951b17e6622c9fd402320b63b6c41d9f530fc67e6c50589cb0bf61d6e105802b1e9
  | 94, 7 => 0x61a0ca499b6b138645ec73d8fab3756586c111888b2f060b4cce186b31ee61e2a0259f5b2b56754cbf9939b2c763eecb4d96530b06712c9c59a6b10d641cc6c58ee327061b8c695893a80c6032cb399f133a26082a005911b3ed6412cc01405b0026192a00981b32786512c7e59d73181656cc98d81fb19f
  | 94, 8 => 0x1997b01365dec8819bb321862b0cea597631d96400caa581a32e16750cba58d330c260cecd199f031f661f6a0299fbb2c8619ccb59990329365c8c859871320a
  | 95, 0 => 0x66b2ce79844b0426292c4bd94d386a70d2c2ed9f8b32e609ac49d94ab3496038c57d80832906714c62180d3309649ae1a1c33382b63c2c0318c2331a6488cdc197fb14a6626c619804333c61c0c0b9886b2886674c1c99d9b39c6358c50998fb3d9681eca0999b33cc66fad0399cb30a46274c721803b408
  | 95, 1 => 0x670ec5f982b30c160e2cac98acb2bf6716ccc195030bb6012c1359a1387170decacd9bfb0a06472c0199bd300a608ec0e59573385675aca818df316c6000c10d81bb87070dcce519c8b3a5666cc9b59b5303c6066cf6d953b28164b0c9898cab86d70d8c23dc3db34160beca799b031c962b8c0b5810b11b
  | 95, 2 => 0x674ac1f19beb17f67d2ce1986a306d63df0341c3d33fd70f2cde591eb2c06738cc05837306265b2c73994bb28c70f0e1d9847b8826050c17d942b02460cec1699cab011819ae1dd9f838756758cf11960339160c6c15d9e63060651ccd4588a30526576cb3189a3393679ac17185cb07966aec9dd8e23362
  | 95, 3 => 0x6432cc71889b24567a2cf1d8b733cf64fac2d98d2b3c26464c645806b18e6382cf759cab2b767c8c2f58f4b2ff661ec24d985b1806230c0c5902b40061e0cee189a33a667bec2458553194660cce5184133046764cc79803322867f6cf419f43406676ac6d9874b0876148cbe99f1b3d866f8ce9d94fb3c6
  | 95, 4 => 0x67c2c9698da30326366e225c43b01c6772c6fd8c6302e655ac9f585b32cd6452cc259eeb011663ecf6592e31e37108e205852b2246658e0598d1304f644ac53d95f33be67b4c0418dab17d67acc02d856310a6386c6c599430266584c819967b3d46152c30d98ab3247100e1fd990b39a63a2ce91883309b
  | 95, 5 => 0x61aec341815b0cf60a0d011900b0d5669ec7719aeb026646acbf1974311c61d4c5a586730c4711ae2318eab3ca6568c92d811b3be65eac52d805b0cb6776c7999a6387463a8c0a99e4b136617ec7899a5301e618ccf1585ab3346480cd158b031cc6044c3a9861388b7110c395c1932606778c7ad8573339
  | 95, 6 => 0x60d6c8e18843000627ac8b1921b0fb61e2c03d82c387d7120cf91910b3f461d6cdc19c0b01461ecc7dd9c0300360a6ca298f3b06563c8c00587730df6244c5719b9b0ed66e4e23dc47302a617cc3698ffb36c6818d0258cfb1246304c39d86b303d61ccd0158bfb32366bec34d92f31b260aad02581fb207
  | 95, 7 => 0x603ec08d95f301e607acffd8cdb2ea6256c47d81db0856472c539920b29a6108c47981d333d64ace255c4a3803632cc9019ccb2246740c1fd929b11060aed0399ac3035649ecaad908b090641ec1f58bdb3746436ccf9c49b40d620ece5d9983272608cc78582830ef638cce21907338f7124e24587e338c
  | 95, 8 => 0x70e8e26985a385b7106e16dc1338437032e239c2ab84a604ee139c4f3862707ae021c46386c6272e221c3b380c7036e251c40b8237028ced208d38996166e26183bb379613cc9ad8a4303762ccc15590631d76248c27589c32a16484ca71932b13e6266ce29966b19762c4c685896304660c6c1f19b1b353
  | 95, 9 => 0x6056c78585432766210c10d8a4317364eac5498a3b3bf60bcc5458a331646564e0b9c09b893703ce249c06b860705ee1f5c4d30b470bce219c2f3873708ce069c1a3856709ac0bdc08b80a7140e1918813839711ae1b58a0b88b70f0e039c0e38957108e095c0bb3bd7098e049c03b81d7122e02dc2fb83a
  | 95, 10 => 0x653ec1258f8b355612cc5d9933310c65cec2318df313d62e6c599940327367cec219870316e6318c9c59f3330d6114c7a993841277138c379c4db09f647acaf5935327c62c2c55d8c531c967a6c1bd85931bc615eca118adb38b670ac1a98f7b25e615ac6dd8a8306964fec2e1860b16a657ec96d84132a5
  | 95, 11 => 0x6280c4858cc312065c4c6c188732d86372c31d87fb0186174c9f19543105634ec66583fb084615f0509c0131267000c8f59e2311661bac3f58d332f062eac3e58d031926156c9a995430a76806cec199833ad6206c1dd84fb3ac7140c409c4f332d60e8c271955318567f8c25590cb05b6546c5f18f83170
  | 95, 12 => 0x63a6cb8593cb2dd628acc3186232a265aec17589fb1d96478c73d8c830f365a6c31987334016214c3b19bc32bc6208cb3995d40ee708ac2cd881b126666ac3799feb3f066fccbd986cb23961aeca6d961b26761cec4b997930e461e8c729963b0306348c48187cb10e6384c6ed8dfb1b56548c57999db0cd
  | 95, 13 => 0x6472e07d892b15f61d0e22990d311d63f4cbf9830b11963f0c85198ab05d627ec7d992fb1ee801ec6b9c06b80b61b0c98989630cf6018e029c04313661a4e18d9c8312a62c6cb6d8cdb14463bcc3e9927b051700ec331887b1db609ccffd891b13b63b4c2f18eab3646094cd7180d340761e4cc458eeb252
  | 95, 14 => 0x64c0c2618a63114622ecd95858b1436302c88190b38177028c4258cb33456740ccb190eb28e62dec559975321c6436c3d598731ba6736e0b1880320b6100c12190c320a61fcc82199a33996262c84d9b2b20460e0c1ed89bb210648ac1e990330e362eec37584433376400c7d5894316b643ccc91985b112
  | 95, 15 => 0x6586c99d92cb3ff62dec6ed8d8319264bac4ed8a232ea7054e079c0eb0b762d0c6e1c0e381b7048cd9189932b46496c69d89f315b63e2c64d8d233826330c5d5924b17d6296cd999a6b0a66490c8d9891b19b62acc651921333163b0ced99be304962e2c62d8bbb1166338cbb1917b1996220c4cd88f3222
  | 95, 16 => 0x62e2c7c58d5b3756048c7d19e431d4617ccebd87c31ac6602c97194b328d61eec6bd9ddb2956312cd998e1b1a9653ac799945b39862c0c77d9d8b16965c2c9e58cd33b0650ac9dd9d1b07e673ec5e19c4b0db674ec71d8d5b3556308c54d839b17a6140c8a196332496384c6818dcb33f63aec6098e0339d
  | 95, 17 => 0x6588c7c98cf32cf63a0c8b1a05b2c8656acbd980fb0ef6402cb05a0533bb6252c4d5c14b827654ac73991ab1956396cf8d824b1c7641acf719bab2a967b0c62d8c9b355704ae08d8ceb8376354ca798e0b0c86388ca85885b1e2675ec7fd8c7b29963f2cf39949b3bb6538c6c9906333f633ecf2d94db292
  | 95, 18 => 0x6478c97d80bb08367eac8cd937b012643ecbbd97232036734cc89975b05b62bac7b59cc31cc6238c039974b2dd63f8ce999c9b2e566b4e0d1c18b221617ac06d969314a62a8cee18fe324a65b8cd41921b40b60ecc89d96b30a2638cc7eda05316767c4c8f99a3b3f96084c539a01b1bd63d8cc8d9c33340
  | 95, 19 => 0x6512c115997b3206498cb8199730196312ca1d916b35b676acc6d98931796506c8b58163314660ac5c993733446490c97590e312b604ac2e197eb16460e2c5a990bb2396706cabd931b020642acc899d2330265e2c59590932c964c2cdad92cb23663b4c77988fb8397070c7a580db1e8630cc06191a3250
  | 95, 20 => 0x6202cad9840b3766502cdd192332b16784c9558b4326d6798cd8d9ac326c66aec6f5c20383e66a6c9a195db22e60e0cd85858b35266b8c621914b30d66a8cd398c1b1ad7022e0f5918384b6610cd058d533466670cdf992ab239631ac1659a1b37764b0ccf99ddb29060a2c91d97bb04b6664cc959223073
  | 95, 21 => 0x64e4ca818cf328f61c6ce0997132d864d2e135c25380161cacef18f9b0a764d8c66994bb2fc6396cb5186cb3e1619aca459a2318d6132cd0d9f633846756c77594632e86584c72d929b2656508ca19846b38467aece858e9b283680ccd6d9b7b39663a4ca89834308b66dae119c21b810665acda19b731cd
  | 95, 22 => 0x602ac4bd851b03866d2c131843333c65aacf1d858322662d6c30d90a321e707ecb15c2938506772c3a19ddc09c70a2ccd5c27b2bd6580cb2d985328f63a0cc19885b2b96278c25d993308e6128cadd8643011618ecb6997c32b36562ca1d8dc32b066eecead9d0b06865aec3019d431376226cf4584b3202
  | 95, 23 => 0x61fecfa192838097088cd2587d32c5606ac449977323960dac34d9a432c462a0cbe59ef32e6676ecfe58a4b2416596c7c9971b35167a4c45d917323b70ace155c35b3ca6474cb7d868b16263dacb7191cb09160b8cb95999b3ef6608cc8596d33d0678cc8d196ab3cf6776c8c596a31216178c4c9915b2d1
  | 95, 24 => 0x65bccfcd98a30e9610ecc6d88d31c8600eceed8c1b31763d4cfe9844333767eec4b59f5b37f62f4cd799d93040660ecfc99f2b15964b6c329833315a60f0cc419f8b2e06012c371855307966accfbd81f315370bce16dc08325463c0c7598a6b85d70b4c4959ed314365f6cfb19ebb2526606c8dd8a032f8
  | 95, 25 => 0x1995b1a16706c191985319e664ec41984db13065e2c7c18b832ed6610c0a197632f066f6c4b5966b407649ac18190eb388669ecca99f731296804c59d92330f564d2cc699b13073657cd00597ab3186314c48988db31660a6c415c30385f
  | 96, 0 => 0x805903f206a4087700b0245c0d38197002e0ca091c10e7031047608c3815820702b6049406281bf00ae07ac0bd704503c204340b48190e01205940518194e016036400f7026e049c24b89f701ce031c4ec0027132e009c28b89c70f4e1de0a738987000e13dc4db87970eae1a1c33387d7120e0c5c3f3838
  | 96, 1 => 0x829ae0ee02340b982190426094b82d82110382068b80681b8e22a011c009706d008200cb835800303aa07140c77041023206ab8968097049a05ab82180d70512082b8478279050e00a410480bae0160474069700d0076001b83380350049c18414b81cb030a07d412a705100ba0904065827b03f9c214135
  | 96, 2 => 0x70b3014e03dc0fb815ce25a03fc0378157014a022c07e81a5034e02e3804819f02a9c16b85870aee0fe030c138822f00e603bc05b819900560a04113820ce08607fc0638098e152030405770a7012a06c40298143037a039c04d813f02f2087c0fd7041036a044b897807f00ea01b383c80450406071c11c
  | 96, 3 => 0x8100e056078c0c070790096020b85980490516098b835821b02be095b83070b0e175c29388970aee169c283887810701d9c33c08280fae1960374090808f02ee04cc05580df039e05d383b8245028dc4b401081f1028a08fb8287056e03e025b81170c8e189c24384b70f6e209c1bc07580b0e172039406a
  | 96, 4 => 0x8051005dc23c0ce801ae109c43388370d6e091c3538717080e1a5c37b83e703f013a00fc0138292e15201dc05e70cf025e063407080d1025a042c0f78102e062062c0278084e1720134147826ce0da08840b1825ee0ce089401c801d0521c29c03880b4e19604a40c4825101b601e388580cd024e04240f6
  | 96, 5 => 0x70e8e23dc3e380a70e0e201c14b86e70fee09e05640a98148e21604c4095806b02da05fc125813ce08a09f4048
  | 97, 0 => 0x81a1033608cc0cb8283047a019c09b81d905260a4409080e9045e04ac03e8125038e03dc139818f030a0a3c145821f02ba0984113805100c606a408f81c104da098c0fd8147041a00bc0ca81a3044605040b8825f04ae08fc0ff801b032a06e410b81710276094400b819302d60924116822903b207cc0b3
  | 97, 1 => 0x8165042200fc01c827102b6080c0ea81cb037603e40d7816101c600f401b801504de021c14681d103920964006826702a209fc0e681c304fe00c4016828d00220444044814d03e6009c00e8001010209d40e2826704de0a6411e81b704b2003c004829500f608cc0d68005053a08dc07a8235050a04e4127
  | 97, 2 => 0x8061019e060c0188215040a00dc004805f017e05f4124802d041e080403c801702f6090c10581fd00ee01c400080b30472046401181f500d20a5414c80a1045a065c00881e9001a018402f8015015208a4141811103ca013c02582750232008c04981690426013402480f704e6008404b811b05020244056
  | 97, 3 => 0x829701c2036c04080b303d6024c144827b01a20334095807d0156061c0f0808b015a09e413580cf00f602a40ef808904ee099405f80870142076c033826904ba02f405a807300d6045c0eb829b02ba098412a809f00a6023c0df806f049a09040428083028e00ac13e819104a6088c0e98217007a003c034
  | 97, 4 => 0x807f01d6011c01d8115007203040828153047601d40728041006a027407880af01f6030c0c48149046201b406a8033004a042c084814b01be02dc0bf822b00ca069401480190206040404d80df027a08ac02a80b90176002c04c80ed013e08740588013000e0274078809501ba05bc0988207008a029c001
  | 97, 5 => 0x80d7019604d402180f300b6079c0d9818b030204fc0ba817f00ca01540aa80d3019205440c1817d03be076c09b814d029e058c0af8113028a06740d280bb0032002c064812f0252048407480ef02da061c04680ff012e046c02e812d024e039c03581170432096c07e806300b2045401f80c7020e0564123
  | 97, 6 => 0x2088410d81b503e209f406c81b903a6050409d81cd042a083c0e881ad032e044413b81b704d2053c0b381c3040a08040e481e903ca099412e814f03de07b40eb81990496086412d81a70352047c0f181cf0326090c0cf811d031a06240b7814302ee015c0ab
  | 106, 0 => 0x723ee59dc99300a71a0e571cb9b92f6012e5a9c9f38007226e495c4238977038e035cb1b8b37112c001c36b83670bae235c01b864721ee591c8230017030e0d5c47b8207058e275c2d38e370f6e419cb4b912600ae3fdc19391572a0e185ca1b00b72b0e549c99b9617202e289cab388a7018e5d5ca53874
  | 106, 1 => 0x72aee525c73389271aee011c34384270aee48dc62b94d7278c021c2938fb7122e589c1db80a6018e465c5739027078e069cb338497290e3a5c1fb96e717ee255c1bb01071d4e30980238857098e05dc4c381270e4e471c0139166006e0a9c9738217060e0f5caa390971d6e239c8bb8c670c0c039c883846
  | 106, 2 => 0x702ae42dcb8b8b27100c045c563894800ce325c5bb86b71bae19dc5eb9688040e20e000388270a2e18e00e395f71d8e2d5c1c394b8010e4b1c68b85e720ae54dc9bb0078024e265cb939227174e435c2a380e601ae135c14400571e4e13dc02b8c771b6e1c5c22b8f5719ac019c6038937152e189c2fb8b0
  | 106, 3 => 0x391a71e2e429c67392b7190e445c2cb8ef725ae1fdc69b8b17186e3ddc70b8e8727ae41dc4fb84e704ce485c2e38be70cac03dcb2b8fd6004e155c81b8ed70cce2a9c433012
  | 107, 0 => 0x7254e329c9c396d723ce019c0eb8e472c0e5b1c8db951719ee575c84401072b3005a00ac01972bce025c5c39477094e1b9c60b8438016e29dc8eb95572e8e101ca2b8c47274e3f9ca0b8a3729ce569c18b82e7218e4d9c4e3827703ee401c93b8e77268e56dca638ab7096e299c94b93f7074e461c9038dc
  | 107, 1 => 0x8026e1e9c43b8bb70b0e1a5c03b87c7248e2d1c04384872e0e1d9c57b8537088e141c2db96b7072e3d1c23b8257285007e00f38147066e0f9c4438fa729ee0a5c2b384171f2e03dc9ab931703ce0d1c79b87e71aae3c1ca2401b80350035c05b8787280e065c9338137046e0b5c3cb86f7002e4a1c08b86c
  | 107, 2 => 0xe5bdc1138cc7020e1ddc7e38bc705ee3e1c7738f671a8e365c72b89671c0e359c6f3914721ce2d9c5cb8cb70eae361c543939714ae279c5238e271bf201e00238ad8006e205c4d38a0728ce241c15b8247142e4c1c6d38d270e0e1f5c39b88c7116e26dc9db86a7036e05a0014001
  | 108, 0 => 0x2412481f8031208e4114017903d203a4054805801d204e40cc014904d2062400c00f9055207640a401d90392096410c82c9041001e415c8298019204240bc011901f2012401c00a905f209e4014009
  | 109, 0 => 0x9019205a40ac80d9011204a408c81b9013206a4144800900d202e417482d
  | _, _ => 0

private def edgeOffset (g i : ℕ) : ℕ :=
  field (edgeOffsets g (i / 32)) 12 (i % 32)

private def edgeCode (g i : ℕ) : ℕ :=
  field (edgePages g (i / 64)) 15 (i % 64)

private def refs (g i : ℕ) : List ℕ :=
  let lo := edgeOffset g i
  (List.range (edgeOffset g (i + 1) - lo)).map fun j => edgeCode g (lo + j)

private def refGroup (t c : ℕ) : ℕ := 11 * t + c / 2048
private def refIndex (c : ℕ) : ℕ := c % 2048

private def refValid (t c : ℕ) : Bool :=
  decide (c / 2048 < 11) && decide (refIndex c < count (refGroup t c))

private theorem refValid_imp {t c : ℕ} (h : refValid t c = true) :
    refGroup t c / 11 = t ∧ refGroup t c < 11 * (t + 1) ∧ refIndex c < count (refGroup t c) := by
  simp only [refValid, Bool.and_eq_true, decide_eq_true_eq] at h
  refine ⟨?_, ?_, h.2⟩ <;> unfold refGroup <;> omega

private def refState (t c : ℕ) : List ℕ := state (refGroup t c) (refIndex c)

private def stateCheck (g i : ℕ) : Bool :=
  match g / 11 with
  | 0 => !nopt 0 (state g i)
  | 1 => !nopt 1 (state g i)
  | k + 2 =>
      let ws := state g i
      let rs := refs g i
      (!isGoal ws && rs.all (refValid (k + 1))) &&
        (kidsL (k + 1) ws == rs.map (refState (k + 1)))

private theorem noNopt (validated : ∀ g < 110, ∀ i < count g, stateCheck g i = true) :
    ∀ t ≤ 9, ∀ g, g / 11 = t → g < 110 → ∀ i < count g, nopt t (state g i) = false := by
  intro t
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    intro ht g hgt hg i hi
    have checked := validated g hg i hi
    cases t with
    | zero =>
      simpa [stateCheck, hgt] using checked
    | succ t =>
      cases t with
      | zero =>
        simpa [stateCheck, hgt] using checked
      | succ k =>
        simp only [stateCheck, hgt, Bool.and_eq_true, Bool.not_eq_true'] at checked
        have transition (c : List ℕ) (hc : c ∈ kidsL (k + 1) (state g i)) :
            nopt (k + 1) c = false := by
          rw [beq_iff_eq.mp checked.2] at hc
          obtain ⟨r, hr, hrc⟩ := List.mem_map.mp hc
          have valid := refValid_imp (List.all_eq_true.mp checked.1.2 r hr)
          rw [← hrc]
          exact ih (k + 1) (by omega) (by omega) (refGroup (k + 1) r) valid.1
            (by omega) (refIndex r) valid.2.2
        change stepF (k + 1) (nopt (k + 1)) (state g i) = false
        rw [stepF_eq, ← isGoal_eq, checked.1.1, Bool.false_or]
        apply List.any_eq_false.mpr
        intro c hc
        simp [transition c hc]

private def span (f : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, _ => true
  | n + 1, i => f i && span f n (i + 1)

private theorem span_ok {f n o} (h : span f n o = true) : ∀ i, o ≤ i → i < o + n → f i = true := by
  induction n generalizing o with
  | zero => omega
  | succ n ih =>
    simp only [span, Bool.and_eq_true] at h
    intro i hi hj
    rcases Nat.eq_or_lt_of_le hi with rfl | hi
    · exact h.1
    · exact ih h.2 i (by omega) (by omega)

private theorem span_join {f a o b} (ha : span f a o = true) (hb : span f b (o + a) = true) :
    span f (a + b) o = true := by
  induction a generalizing o with
  | zero => simpa using hb
  | succ a ih =>
    simp only [span, Bool.and_eq_true] at ha
    rw [Nat.succ_add, span, Bool.and_eq_true]
    exact ⟨ha.1, ih ha.2 (by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hb)⟩


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p25_0 : span (stateCheck 25) 2 0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem level25 : span (stateCheck 25) 2 0 = true := p25_0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p35_0 : span (stateCheck 35) 4 0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem level35 : span (stateCheck 35) 4 0 = true := p35_0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p37_0 : span (stateCheck 37) 38 0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem level37 : span (stateCheck 37) 38 0 = true := p37_0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p47_0 : span (stateCheck 47) 40 0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem level47 : span (stateCheck 47) 40 0 = true := p47_0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p48_0 : span (stateCheck 48) 2 0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem level48 : span (stateCheck 48) 2 0 = true := p48_0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p49_0 : span (stateCheck 49) 48 0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p49_48 : span (stateCheck 49) 48 48 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p49_96 : span (stateCheck 49) 48 96 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p49_144 : span (stateCheck 49) 48 144 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p49_192 : span (stateCheck 49) 5 192 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem level49 : span (stateCheck 49) 197 0 = true := (@span_join (stateCheck 49) 96 0 101 (@span_join (stateCheck 49) 48 0 48 p49_0 p49_48) (@span_join (stateCheck 49) 48 96 53 p49_96 (@span_join (stateCheck 49) 48 144 5 p49_144 p49_192)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p59_0 : span (stateCheck 59) 48 0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p59_48 : span (stateCheck 59) 48 48 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p59_96 : span (stateCheck 59) 48 96 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p59_144 : span (stateCheck 59) 48 144 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p59_192 : span (stateCheck 59) 48 192 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p59_240 : span (stateCheck 59) 48 240 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p59_288 : span (stateCheck 59) 2 288 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem level59 : span (stateCheck 59) 290 0 = true := (@span_join (stateCheck 59) 144 0 146 (@span_join (stateCheck 59) 48 0 96 p59_0 (@span_join (stateCheck 59) 48 48 48 p59_48 p59_96)) (@span_join (stateCheck 59) 96 144 50 (@span_join (stateCheck 59) 48 144 48 p59_144 p59_192) (@span_join (stateCheck 59) 48 240 2 p59_240 p59_288)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p60_0 : span (stateCheck 60) 33 0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem level60 : span (stateCheck 60) 33 0 = true := p60_0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p61_0 : span (stateCheck 61) 48 0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p61_48 : span (stateCheck 61) 48 48 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p61_96 : span (stateCheck 61) 48 96 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p61_144 : span (stateCheck 61) 48 144 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p61_192 : span (stateCheck 61) 48 192 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p61_240 : span (stateCheck 61) 48 240 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p61_288 : span (stateCheck 61) 48 288 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p61_336 : span (stateCheck 61) 48 336 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p61_384 : span (stateCheck 61) 48 384 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p61_432 : span (stateCheck 61) 48 432 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p61_480 : span (stateCheck 61) 48 480 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p61_528 : span (stateCheck 61) 44 528 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem level61 : span (stateCheck 61) 572 0 = true := (@span_join (stateCheck 61) 288 0 284 (@span_join (stateCheck 61) 144 0 144 (@span_join (stateCheck 61) 48 0 96 p61_0 (@span_join (stateCheck 61) 48 48 48 p61_48 p61_96)) (@span_join (stateCheck 61) 48 144 96 p61_144 (@span_join (stateCheck 61) 48 192 48 p61_192 p61_240))) (@span_join (stateCheck 61) 144 288 140 (@span_join (stateCheck 61) 48 288 96 p61_288 (@span_join (stateCheck 61) 48 336 48 p61_336 p61_384)) (@span_join (stateCheck 61) 48 432 92 p61_432 (@span_join (stateCheck 61) 48 480 44 p61_480 p61_528))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p70_0 : span (stateCheck 70) 6 0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem level70 : span (stateCheck 70) 6 0 = true := p70_0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p71_0 : span (stateCheck 71) 48 0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p71_48 : span (stateCheck 71) 48 48 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p71_96 : span (stateCheck 71) 48 96 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p71_144 : span (stateCheck 71) 48 144 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p71_192 : span (stateCheck 71) 48 192 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p71_240 : span (stateCheck 71) 48 240 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p71_288 : span (stateCheck 71) 48 288 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p71_336 : span (stateCheck 71) 48 336 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p71_384 : span (stateCheck 71) 48 384 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p71_432 : span (stateCheck 71) 48 432 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p71_480 : span (stateCheck 71) 48 480 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p71_528 : span (stateCheck 71) 48 528 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p71_576 : span (stateCheck 71) 48 576 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p71_624 : span (stateCheck 71) 48 624 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p71_672 : span (stateCheck 71) 48 672 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p71_720 : span (stateCheck 71) 48 720 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p71_768 : span (stateCheck 71) 48 768 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p71_816 : span (stateCheck 71) 14 816 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem level71 : span (stateCheck 71) 830 0 = true := (@span_join (stateCheck 71) 432 0 398 (@span_join (stateCheck 71) 192 0 240 (@span_join (stateCheck 71) 96 0 96 (@span_join (stateCheck 71) 48 0 48 p71_0 p71_48) (@span_join (stateCheck 71) 48 96 48 p71_96 p71_144)) (@span_join (stateCheck 71) 96 192 144 (@span_join (stateCheck 71) 48 192 48 p71_192 p71_240) (@span_join (stateCheck 71) 48 288 96 p71_288 (@span_join (stateCheck 71) 48 336 48 p71_336 p71_384)))) (@span_join (stateCheck 71) 192 432 206 (@span_join (stateCheck 71) 96 432 96 (@span_join (stateCheck 71) 48 432 48 p71_432 p71_480) (@span_join (stateCheck 71) 48 528 48 p71_528 p71_576)) (@span_join (stateCheck 71) 96 624 110 (@span_join (stateCheck 71) 48 624 48 p71_624 p71_672) (@span_join (stateCheck 71) 48 720 62 p71_720 (@span_join (stateCheck 71) 48 768 14 p71_768 p71_816)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p72_0 : span (stateCheck 72) 48 0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p72_48 : span (stateCheck 72) 48 48 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p72_96 : span (stateCheck 72) 48 96 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem level72 : span (stateCheck 72) 144 0 = true := (@span_join (stateCheck 72) 48 0 96 p72_0 (@span_join (stateCheck 72) 48 48 48 p72_48 p72_96))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p73_0 : span (stateCheck 73) 48 0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p73_48 : span (stateCheck 73) 48 48 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p73_96 : span (stateCheck 73) 48 96 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p73_144 : span (stateCheck 73) 48 144 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p73_192 : span (stateCheck 73) 48 192 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p73_240 : span (stateCheck 73) 48 240 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p73_288 : span (stateCheck 73) 48 288 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p73_336 : span (stateCheck 73) 48 336 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p73_384 : span (stateCheck 73) 48 384 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p73_432 : span (stateCheck 73) 48 432 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p73_480 : span (stateCheck 73) 48 480 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p73_528 : span (stateCheck 73) 48 528 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p73_576 : span (stateCheck 73) 48 576 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p73_624 : span (stateCheck 73) 48 624 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p73_672 : span (stateCheck 73) 28 672 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem level73 : span (stateCheck 73) 700 0 = true := (@span_join (stateCheck 73) 336 0 364 (@span_join (stateCheck 73) 144 0 192 (@span_join (stateCheck 73) 48 0 96 p73_0 (@span_join (stateCheck 73) 48 48 48 p73_48 p73_96)) (@span_join (stateCheck 73) 96 144 96 (@span_join (stateCheck 73) 48 144 48 p73_144 p73_192) (@span_join (stateCheck 73) 48 240 48 p73_240 p73_288))) (@span_join (stateCheck 73) 192 336 172 (@span_join (stateCheck 73) 96 336 96 (@span_join (stateCheck 73) 48 336 48 p73_336 p73_384) (@span_join (stateCheck 73) 48 432 48 p73_432 p73_480)) (@span_join (stateCheck 73) 96 528 76 (@span_join (stateCheck 73) 48 528 48 p73_528 p73_576) (@span_join (stateCheck 73) 48 624 28 p73_624 p73_672))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p82_0 : span (stateCheck 82) 14 0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem level82 : span (stateCheck 82) 14 0 = true := p82_0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p83_0 : span (stateCheck 83) 48 0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p83_48 : span (stateCheck 83) 48 48 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p83_96 : span (stateCheck 83) 48 96 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p83_144 : span (stateCheck 83) 48 144 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p83_192 : span (stateCheck 83) 48 192 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p83_240 : span (stateCheck 83) 48 240 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p83_288 : span (stateCheck 83) 48 288 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p83_336 : span (stateCheck 83) 48 336 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p83_384 : span (stateCheck 83) 48 384 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p83_432 : span (stateCheck 83) 48 432 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p83_480 : span (stateCheck 83) 48 480 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p83_528 : span (stateCheck 83) 48 528 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p83_576 : span (stateCheck 83) 48 576 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p83_624 : span (stateCheck 83) 48 624 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p83_672 : span (stateCheck 83) 48 672 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p83_720 : span (stateCheck 83) 48 720 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p83_768 : span (stateCheck 83) 48 768 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p83_816 : span (stateCheck 83) 48 816 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p83_864 : span (stateCheck 83) 48 864 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p83_912 : span (stateCheck 83) 48 912 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p83_960 : span (stateCheck 83) 48 960 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p83_1008 : span (stateCheck 83) 32 1008 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem level83 : span (stateCheck 83) 1040 0 = true := (@span_join (stateCheck 83) 528 0 512 (@span_join (stateCheck 83) 240 0 288 (@span_join (stateCheck 83) 96 0 144 (@span_join (stateCheck 83) 48 0 48 p83_0 p83_48) (@span_join (stateCheck 83) 48 96 96 p83_96 (@span_join (stateCheck 83) 48 144 48 p83_144 p83_192))) (@span_join (stateCheck 83) 144 240 144 (@span_join (stateCheck 83) 48 240 96 p83_240 (@span_join (stateCheck 83) 48 288 48 p83_288 p83_336)) (@span_join (stateCheck 83) 48 384 96 p83_384 (@span_join (stateCheck 83) 48 432 48 p83_432 p83_480)))) (@span_join (stateCheck 83) 240 528 272 (@span_join (stateCheck 83) 96 528 144 (@span_join (stateCheck 83) 48 528 48 p83_528 p83_576) (@span_join (stateCheck 83) 48 624 96 p83_624 (@span_join (stateCheck 83) 48 672 48 p83_672 p83_720))) (@span_join (stateCheck 83) 144 768 128 (@span_join (stateCheck 83) 48 768 96 p83_768 (@span_join (stateCheck 83) 48 816 48 p83_816 p83_864)) (@span_join (stateCheck 83) 48 912 80 p83_912 (@span_join (stateCheck 83) 48 960 32 p83_960 p83_1008)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p84_0 : span (stateCheck 84) 48 0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p84_48 : span (stateCheck 84) 48 48 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p84_96 : span (stateCheck 84) 48 96 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p84_144 : span (stateCheck 84) 17 144 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem level84 : span (stateCheck 84) 161 0 = true := (@span_join (stateCheck 84) 96 0 65 (@span_join (stateCheck 84) 48 0 48 p84_0 p84_48) (@span_join (stateCheck 84) 48 96 17 p84_96 p84_144))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p85_0 : span (stateCheck 85) 48 0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p85_48 : span (stateCheck 85) 48 48 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p85_96 : span (stateCheck 85) 48 96 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p85_144 : span (stateCheck 85) 48 144 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p85_192 : span (stateCheck 85) 48 192 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p85_240 : span (stateCheck 85) 48 240 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p85_288 : span (stateCheck 85) 47 288 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem level85 : span (stateCheck 85) 335 0 = true := (@span_join (stateCheck 85) 144 0 191 (@span_join (stateCheck 85) 48 0 96 p85_0 (@span_join (stateCheck 85) 48 48 48 p85_48 p85_96)) (@span_join (stateCheck 85) 96 144 95 (@span_join (stateCheck 85) 48 144 48 p85_144 p85_192) (@span_join (stateCheck 85) 48 240 47 p85_240 p85_288)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p94_0 : span (stateCheck 94) 19 0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem level94 : span (stateCheck 94) 19 0 = true := p94_0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p95_0 : span (stateCheck 95) 48 0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p95_48 : span (stateCheck 95) 48 48 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p95_96 : span (stateCheck 95) 48 96 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p95_144 : span (stateCheck 95) 48 144 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p95_192 : span (stateCheck 95) 48 192 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p95_240 : span (stateCheck 95) 48 240 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p95_288 : span (stateCheck 95) 48 288 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p95_336 : span (stateCheck 95) 38 336 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem level95 : span (stateCheck 95) 374 0 = true := (@span_join (stateCheck 95) 192 0 182 (@span_join (stateCheck 95) 96 0 96 (@span_join (stateCheck 95) 48 0 48 p95_0 p95_48) (@span_join (stateCheck 95) 48 96 48 p95_96 p95_144)) (@span_join (stateCheck 95) 96 192 86 (@span_join (stateCheck 95) 48 192 48 p95_192 p95_240) (@span_join (stateCheck 95) 48 288 38 p95_288 p95_336)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p96_0 : span (stateCheck 96) 33 0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem level96 : span (stateCheck 96) 33 0 = true := p96_0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p97_0 : span (stateCheck 97) 48 0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem level97 : span (stateCheck 97) 48 0 = true := p97_0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p106_0 : span (stateCheck 106) 5 0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem level106 : span (stateCheck 106) 5 0 = true := p106_0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p107_0 : span (stateCheck 107) 26 0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem level107 : span (stateCheck 107) 26 0 = true := p107_0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p108_0 : span (stateCheck 108) 1 0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem level108 : span (stateCheck 108) 1 0 = true := p108_0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p109_0 : span (stateCheck 109) 1 0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem level109 : span (stateCheck 109) 1 0 = true := p109_0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def groups : List ℕ := [25, 35, 37, 47, 48, 49, 59, 60, 61, 70, 71, 72, 73, 82, 83, 84, 85, 94, 95, 96, 97, 106, 107, 108, 109]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem groups_ok : ∀ g : Fin 110, 0 < count g.val → g.val ∈ groups := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked (g : ℕ) (hg : g < 110) (i : ℕ) (hi : i < count g) :
    stateCheck g i = true := by
  have positive : 0 < count g := Nat.zero_lt_of_lt hi
  have pm : g ∈ groups := groups_ok ⟨g, hg⟩ positive
  simp only [groups, List.mem_cons, List.not_mem_nil, or_false] at pm
  rcases pm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact span_ok level25 i (by omega) (by simpa [count] using hi)
  · exact span_ok level35 i (by omega) (by simpa [count] using hi)
  · exact span_ok level37 i (by omega) (by simpa [count] using hi)
  · exact span_ok level47 i (by omega) (by simpa [count] using hi)
  · exact span_ok level48 i (by omega) (by simpa [count] using hi)
  · exact span_ok level49 i (by omega) (by simpa [count] using hi)
  · exact span_ok level59 i (by omega) (by simpa [count] using hi)
  · exact span_ok level60 i (by omega) (by simpa [count] using hi)
  · exact span_ok level61 i (by omega) (by simpa [count] using hi)
  · exact span_ok level70 i (by omega) (by simpa [count] using hi)
  · exact span_ok level71 i (by omega) (by simpa [count] using hi)
  · exact span_ok level72 i (by omega) (by simpa [count] using hi)
  · exact span_ok level73 i (by omega) (by simpa [count] using hi)
  · exact span_ok level82 i (by omega) (by simpa [count] using hi)
  · exact span_ok level83 i (by omega) (by simpa [count] using hi)
  · exact span_ok level84 i (by omega) (by simpa [count] using hi)
  · exact span_ok level85 i (by omega) (by simpa [count] using hi)
  · exact span_ok level94 i (by omega) (by simpa [count] using hi)
  · exact span_ok level95 i (by omega) (by simpa [count] using hi)
  · exact span_ok level96 i (by omega) (by simpa [count] using hi)
  · exact span_ok level97 i (by omega) (by simpa [count] using hi)
  · exact span_ok level106 i (by omega) (by simpa [count] using hi)
  · exact span_ok level107 i (by omega) (by simpa [count] using hi)
  · exact span_ok level108 i (by omega) (by simpa [count] using hi)
  · exact span_ok level109 i (by omega) (by simpa [count] using hi)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rootMem : ROOTS.all (has 9) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem roots_checked : ROOTS.all (fun l => !nopt 9 l) = true := by
  apply List.all_eq_true.mpr
  intro root hroot
  obtain ⟨g, hgt, hg, i, hi, he⟩ := has_imp (List.all_eq_true.mp rootMem root hroot)
  simp [← he, noNopt checked 9 (by decide) g hgt (by omega) i hi]

end Certificate

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma roots_ok : ROOTS.all (fun l => !nopt 9 l) = true := Certificate.roots_checked

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma roots_no_live : ∀ l ∈ ROOTS, l.Nodup → ¬ live bopP uopP M60 9 l.toFinset := by
  intro l hl hnd hlive; have h1 := nopt_complete 9 l hnd hlive
  have h2 := List.all_eq_true.mp roots_ok l hl; rw [h1] at h2; exact Bool.noConfusion h2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem refute_core (C : Circuit) (hF : ∀ g ∈ C.gates, okGateN g) (hs : C.size ≤ 9)
    (hrep : PEqualNP.Represents.Represents (fun u v : Fin 5 => (9672898 : ℕ).testBit (5 * u.val + v.val)) C) : False := by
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
  have hlive' : live bopP uopP M60 9 l.toFinset := hl_fs ▸ hlive
  have hcard : l.length ≤ 9 + 1 := by rw [← List.toFinset_card_of_nodup hl_nd]; exact live_card hlive'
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
      · cases hlen : Nat.beq l.length (9 + 1)
        · simp only [Bool.not_false, Bool.and_self]; exact ncuts1_of_live hlive'
        · simp only [Bool.not_true, Bool.and_false]; exact ncuts0_of_live hl_nd hlive' (Or.inr (Nat.beq_eq.mp hlen))
    · split_ifs with h
      · exact disjPair_of_live hl_nd hlive' h.2
      · rfl
  have hl_root : l ∈ ROOTS := List.mem_filter.mpr ⟨hl_sub, hok⟩
  exact roots_no_live l hl_root hl_nd hlive'

end CircP
end PEqualNP.Outside.V_meta_123631__k10_aux

namespace PEqualNP.Outside.V_meta_123631__k10_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem refutes_any_small (C : Circuit) (hF : FanInTwo C) (hs : C.size ≤ 9)
    (hrep : PEqualNP.Represents.Represents
      (fun u v : Fin 5 => (9672898 : ℕ).testBit (5 * u.val + v.val)) C) : False := by
  exact refute_core C (fun g hg => ⟨(hF g hg).1, (hF g hg).2,
    fun ht => False.elim (by simpa [NT] using ht)⟩) hs hrep

end PEqualNP.Outside.V_meta_123631__k10_aux


namespace PEqualNP.Outside.V_meta_123631__k10_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open PEqualNP.MetaComplexity.NestedCover

def tenGateMonotone : Circuit where
  gates := [
    ⟨.or,  [3, 8]⟩,
    ⟨.or,  [5, 0]⟩,
    ⟨.or,  [6, 4]⟩,
    ⟨.or,  [12, 3]⟩,
    ⟨.or,  [1, 10]⟩,
    ⟨.or,  [12, 7]⟩,
    ⟨.or,  [2, 14]⟩,
    ⟨.and, [11, 13]⟩,
    ⟨.and, [15, 16]⟩,
    ⟨.or,  [18, 17]⟩]
  output := 19

theorem exists_at_ten : ∃ C : Circuit, FanInTwo C ∧ ReadsBack 10 C ∧ C.size ≤ 10 ∧
    PEqualNP.Represents.Represents
      (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9672898 (5 * i.val + j.val)) C := by
  refine ⟨tenGateMonotone, ?_, ?_, by decide, by decide +kernel⟩
  · simp [FanInTwo, tenGateMonotone]
  · unfold ReadsBack gateAt
    decide +kernel

end PEqualNP.Outside.V_meta_123631__k10_aux



theorem PEqualNP.Outside.V_meta_123631__k10 : ((∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9672898 (5 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C →
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9672898 (5 * i.val + j.val)) C →
  10 ≤ C.size)) := by
  refine ⟨PEqualNP.Outside.V_meta_123631__k10_aux.exists_at_ten, ?_⟩
  intro C legal _back computes
  by_contra! short
  exact PEqualNP.Outside.V_meta_123631__k10_aux.refutes_any_small C legal (by omega) computes
