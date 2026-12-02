import Mathlib
import PEqualNP.Defs
import PEqualNP.Defs.MetaComplexityLgpMono
import PEqualNP.Defs.NestedCoverCircuit
import PEqualNP.Defs.Represents
import PEqualNP.Defs.NotBracket

namespace PEqualNP.Outside.L_meta_130738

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

def P : ℕ := 96
def M60 : ℕ := 79228162514264337593543950335
def P60 : ℕ := 79228162514264337593543950336
def M2 : ℕ := 6277101735386680763835789423207666416102355444464034512895
def NGOAL : ℕ := 6277101735386680763835789423128438253588091106870490562560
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

section Step3

def andB (x y : Bool) : Bool := Bool.rec false y x
theorem andB_eq (x y : Bool) : andB x y = (x && y) := by cases x <;> rfl

def frcB (b : Bool) (k : Bool → Bool) : Bool := Bool.rec (k false) (k true) b
theorem frcB_eq (b : Bool) (k : Bool → Bool) : frcB b k = k b := by cases b <;> rfl

def notZ (v : ℕ) : Bool := Bool.rec true false (Nat.beq v 0)
theorem notZ_eq (v : ℕ) : notZ v = !(Nat.beq v 0) := by unfold notZ; cases Nat.beq v 0 <;> rfl

def confl (ntw : ℕ) (t : ℕ) : Bool := andB (notZ (Nat.land (nsep0 t) ntw)) (notZ (Nat.land (nsepA t) ntw))

def anyConfl (ntw : ℕ) (l : List ℕ) : Bool :=
  List.rec (motive := fun _ => Bool) false (fun t _ ih => Bool.rec ih true (confl ntw t)) l

theorem anyConfl_eq (ntw : ℕ) (l : List ℕ) : anyConfl ntw l = l.any (confl ntw) := by
  induction l with
  | nil => rfl
  | cons t tl ih =>
    change Bool.rec (motive := fun _ => Bool) (anyConfl ntw tl) true (confl ntw t) = _
    rw [brec, ih, List.any_cons]; cases confl ntw t <;> simp

def twiceL (l : List ℕ) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun x tl ih => Nat.lor ih (Nat.land (ncuts true tl) (nsep1 x))) l

theorem twiceL_nil : twiceL [] = 0 := rfl
theorem twiceL_cons (x : ℕ) (tl : List ℕ) :
    twiceL (x :: tl) = twiceL tl ||| (ncuts true tl &&& nsep1 x) := rfl

theorem nsep_true (x : ℕ) : nsep true x = nsep1 x := rfl
theorem nsep_false (x : ℕ) : nsep false x = nsep0 x := rfl

theorem testBit_cut1 (l : List ℕ) (i : ℕ) :
    (ncuts true l).testBit i = l.any (fun w => (nsep1 w).testBit i) := by
  rw [testBit_ncuts]; rfl

theorem ncuts_perm (d : Bool) {l1 l2 : List ℕ} (h : l1.Perm l2) : ncuts d l1 = ncuts d l2 := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [testBit_ncuts, testBit_ncuts]
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true]
  constructor
  · rintro ⟨w, hw, hb⟩; exact ⟨w, h.mem_iff.mp hw, hb⟩
  · rintro ⟨w, hw, hb⟩; exact ⟨w, h.mem_iff.mpr hw, hb⟩

theorem twiceL_append (l1 l2 : List ℕ) :
    twiceL (l1 ++ l2) = twiceL l1 ||| twiceL l2 ||| (ncuts true l1 &&& ncuts true l2) := by
  induction l1 with
  | nil => simp [twiceL_nil, ncuts_nil]
  | cons x tl ih =>
    rw [List.cons_append, twiceL_cons, twiceL_cons, ih, ncuts_append, ncuts_cons, nsep_true]
    apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_lor, Nat.testBit_land]
    cases (twiceL tl).testBit i <;> cases (twiceL l2).testBit i <;> cases (ncuts true tl).testBit i <;>
      cases (ncuts true l2).testBit i <;> cases (nsep1 x).testBit i <;> rfl

theorem twiceL_perm {l1 l2 : List ℕ} (h : l1.Perm l2) : twiceL l1 = twiceL l2 := by
  induction h with
  | nil => rfl
  | cons x _ ih => rw [twiceL_cons, twiceL_cons, ih, ncuts_perm true ‹_›]
  | swap x y l =>
    simp only [twiceL_cons, ncuts_cons, nsep_true]
    apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_lor, Nat.testBit_land]
    cases (twiceL l).testBit i <;> cases (ncuts true l).testBit i <;> cases (nsep1 x).testBit i <;>
      cases (nsep1 y).testBit i <;> rfl
  | trans _ _ ih1 ih2 => rw [ih1, ih2]

theorem twiceL_split (l1 : List ℕ) (t : ℕ) (l2 : List ℕ) (i : ℕ)
    (ht : (nsep1 t).testBit i = true)
    (ho : (l1.any (fun w => (nsep1 w).testBit i) || l2.any (fun w => (nsep1 w).testBit i)) = true) :
    (twiceL (l1 ++ t :: l2)).testBit i = true := by
  rw [twiceL_append, twiceL_cons]
  simp only [Nat.testBit_lor, Nat.testBit_land, ncuts_cons, nsep_true, testBit_cut1, ht]
  cases h1 : l1.any (fun w => (nsep1 w).testBit i) <;> cases h2 : l2.any (fun w => (nsep1 w).testBit i) <;>
    simp [h1, h2] at ho ⊢

theorem sep0_sep1 {w i : ℕ} (h : (nsep0 w).testBit i = true) : (nsep1 w).testBit i = true := by
  rw [testBit_nsep0] at h; rw [testBit_nsep1]
  cases hp : decide (i < P) <;> cases h1 : w.testBit i <;> cases h2 : w.testBit (P + i) <;> simp_all

theorem sepA_sep1 {w i : ℕ} (h : (nsepA w).testBit i = true) : (nsep1 w).testBit i = true := by
  rw [testBit_nsepA] at h; rw [testBit_nsep1]
  cases hp : decide (i < P) <;> cases h1 : w.testBit i <;> cases h2 : w.testBit (P + i) <;> simp_all

theorem sep0_sepA {w i : ℕ} (h0 : (nsep0 w).testBit i = true) (hA : (nsepA w).testBit i = true) : False := by
  rw [testBit_nsep0] at h0; rw [testBit_nsepA] at hA
  cases hp : decide (i < P) <;> cases h1 : w.testBit i <;> cases h2 : w.testBit (P + i) <;> simp_all

theorem sep1_lt {w i : ℕ} (h : (nsep1 w).testBit i = true) : i < P := by
  rw [testBit_nsep1] at h
  by_contra hlt; simp [hlt] at h

theorem beqM_bit {x i : ℕ} (h : Nat.beq x M60 = true) (hi : i < P) : x.testBit i = true := by
  have hx : x = M60 := Nat.eq_of_beq_eq_true h
  rw [hx, testBit_M60]; simp [hi]

theorem go_cons_cases (w : ℕ) (rest : List ℕ) (r0 sA : ℕ) (h : disjPairGo (w :: rest) r0 sA = true) :
    Nat.beq (Nat.lor r0 sA) M60 = true ∨ disjPairGo rest (Nat.lor r0 (nsep0 w)) sA = true ∨
      disjPairGo rest r0 (Nat.lor sA (nsepA w)) = true := by
  change (frcT (nsep0 w) (fun w0 => frcT (nsepA w) (fun wA => frcT (ncuts true rest) (fun suf =>
      fun r0 sA => Bool.rec (frc (Nat.lor r0 w0) (fun r1 => frc (Nat.lor sA wA) (fun s1 =>
        Bool.rec (Bool.rec (orB
          (Bool.rec false (disjPairGo rest r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) M60))
          (Bool.rec false (disjPairGo rest r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) M60)))
          (Bool.rec false (disjPairGo rest r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) M60))
          (Nat.beq s1 sA))
          (Bool.rec false (disjPairGo rest r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) M60))
          (Nat.beq r1 r0))))
        true (Nat.beq (Nat.lor r0 sA) M60))))) r0 sA = true at h
  simp only [frcT_eq, frc_eq, brec, orB_eq] at h
  by_cases hdone : Nat.beq (Nat.lor r0 sA) M60 = true
  · exact Or.inl hdone
  · right
    simp only [hdone, Bool.false_eq_true, ↓reduceIte] at h
    split_ifs at h <;>
      (try simp only [Bool.or_false, Bool.false_or, Bool.or_eq_true, Bool.false_eq_true] at h) <;>
      first
        | exact Or.inl h
        | exact Or.inr h
        | (rcases h with h | h
           · exact Or.inl h
           · exact Or.inr h)

theorem go_cover : ∀ (ws : List ℕ) (r0 sA : ℕ), disjPairGo ws r0 sA = true →
    ∀ i, i < P → (r0.testBit i || sA.testBit i || ws.any (fun w => (nsep1 w).testBit i)) = true := by
  intro ws; induction ws with
  | nil =>
    intro r0 sA h i hi
    change Nat.beq (Nat.lor r0 sA) M60 = true at h
    have hb := beqM_bit h hi
    rw [lor_eq, Nat.testBit_lor] at hb; simp [hb]
  | cons w rest ih =>
    intro r0 sA h i hi
    rcases go_cons_cases w rest r0 sA h with h1 | h1 | h1
    · have hb := beqM_bit h1 hi
      rw [lor_eq, Nat.testBit_lor] at hb; simp [hb]
    · have hb := ih _ _ h1 i hi
      rw [lor_eq, Nat.testBit_lor] at hb
      rw [List.any_cons]
      cases h0 : (nsep0 w).testBit i
      · simp only [h0, Bool.or_false] at hb
        cases hr : r0.testBit i <;> cases hs : sA.testBit i <;> simp_all
      · simp [sep0_sep1 h0]
    · have hb := ih _ _ h1 i hi
      rw [lor_eq, Nat.testBit_lor] at hb
      rw [List.any_cons]
      cases h0 : (nsepA w).testBit i
      · simp only [h0, Bool.or_false] at hb
        cases hr : r0.testBit i <;> cases hs : sA.testBit i <;> simp_all
      · simp [sepA_sep1 h0]

theorem go_single : ∀ (ws : List ℕ) (r0 sA : ℕ), disjPairGo ws r0 sA = true →
    ∀ (l1 : List ℕ) (t : ℕ) (l2 : List ℕ), ws = l1 ++ t :: l2 →
      (∀ i, i < P → (r0.testBit i || sA.testBit i || l1.any (fun w => (nsep1 w).testBit i) ||
          l2.any (fun w => (nsep1 w).testBit i)) = false → (nsep0 t).testBit i = true) ∨
      (∀ i, i < P → (r0.testBit i || sA.testBit i || l1.any (fun w => (nsep1 w).testBit i) ||
          l2.any (fun w => (nsep1 w).testBit i)) = false → (nsepA t).testBit i = true) := by
  intro ws; induction ws with
  | nil => intro _ _ _ l1 t l2 hs; simp at hs
  | cons w rest ih =>
    intro r0 sA h l1 t l2 hs
    rcases go_cons_cases w rest r0 sA h with h1 | h1 | h1
    · left; intro i hi hx
      have hb := beqM_bit h1 hi
      rw [lor_eq, Nat.testBit_lor] at hb
      simp only [Bool.or_eq_false_iff] at hx
      simp [hx.1.1.1, hx.1.1.2] at hb
    · cases l1 with
      | nil =>
        have hwt : w = t := (List.cons.inj hs).1
        have hrest : rest = l2 := (List.cons.inj hs).2
        left; intro i hi hx
        have hb := go_cover _ _ _ h1 i hi
        rw [lor_eq, Nat.testBit_lor, hwt, hrest] at hb
        simp only [List.any_nil, Bool.or_false, Bool.or_eq_false_iff] at hx
        cases h0 : (nsep0 t).testBit i
        · simp [hx.1.1, hx.1.2, hx.2, h0] at hb
        · rfl
      | cons x l1' =>
        have hwx : w = x := (List.cons.inj hs).1
        have hrest : rest = l1' ++ t :: l2 := (List.cons.inj hs).2
        have key : ∀ i, (r0.testBit i || sA.testBit i || (x :: l1').any (fun w => (nsep1 w).testBit i) ||
            l2.any (fun w => (nsep1 w).testBit i)) = false →
            ((Nat.lor r0 (nsep0 w)).testBit i || sA.testBit i || l1'.any (fun w => (nsep1 w).testBit i) ||
            l2.any (fun w => (nsep1 w).testBit i)) = false := by
          intro i hx
          rw [List.any_cons, ← hwx] at hx
          simp only [Bool.or_eq_false_iff] at hx
          obtain ⟨⟨⟨hr, hq⟩, hx1, hl1⟩, hl2⟩ := hx
          have h0 : (nsep0 w).testBit i = false := by
            cases h0 : (nsep0 w).testBit i
            · rfl
            · have h1' := sep0_sep1 h0; rw [hx1] at h1'; exact absurd h1' (by simp)
          rw [lor_eq, Nat.testBit_lor]; simp [hr, hq, h0, hl1, hl2]
        rcases ih _ _ h1 l1' t l2 hrest with hL | hR
        · left; intro i hi hx; exact hL i hi (key i hx)
        · right; intro i hi hx; exact hR i hi (key i hx)
    · cases l1 with
      | nil =>
        have hwt : w = t := (List.cons.inj hs).1
        have hrest : rest = l2 := (List.cons.inj hs).2
        right; intro i hi hx
        have hb := go_cover _ _ _ h1 i hi
        rw [lor_eq, Nat.testBit_lor, hwt, hrest] at hb
        simp only [List.any_nil, Bool.or_false, Bool.or_eq_false_iff] at hx
        cases h0 : (nsepA t).testBit i
        · simp [hx.1.1, hx.1.2, hx.2, h0] at hb
        · rfl
      | cons x l1' =>
        have hwx : w = x := (List.cons.inj hs).1
        have hrest : rest = l1' ++ t :: l2 := (List.cons.inj hs).2
        have key : ∀ i, (r0.testBit i || sA.testBit i || (x :: l1').any (fun w => (nsep1 w).testBit i) ||
            l2.any (fun w => (nsep1 w).testBit i)) = false →
            (r0.testBit i || (Nat.lor sA (nsepA w)).testBit i || l1'.any (fun w => (nsep1 w).testBit i) ||
            l2.any (fun w => (nsep1 w).testBit i)) = false := by
          intro i hx
          rw [List.any_cons, ← hwx] at hx
          simp only [Bool.or_eq_false_iff] at hx
          obtain ⟨⟨⟨hr, hq⟩, hx1, hl1⟩, hl2⟩ := hx
          have h0 : (nsepA w).testBit i = false := by
            cases h0 : (nsepA w).testBit i
            · rfl
            · have h1' := sepA_sep1 h0; rw [hx1] at h1'; exact absurd h1' (by simp)
          rw [lor_eq, Nat.testBit_lor]; simp [hr, hq, h0, hl1, hl2]
        rcases ih _ _ h1 l1' t l2 hrest with hL | hR
        · left; intro i hi hx; exact hL i hi (key i hx)
        · right; intro i hi hx; exact hR i hi (key i hx)
theorem cut1_hi (l : List ℕ) (i : ℕ) (hi : ¬ i < P) : (ncuts true l).testBit i = false := by
  rw [testBit_cut1]
  cases h : l.any (fun w => (nsep1 w).testBit i)
  · rfl
  · obtain ⟨w, _, hw⟩ := List.any_eq_true.mp h
    exact absurd (sep1_lt hw) hi

theorem cut1_eq_of_cover (c : List ℕ) (h : ∀ i, i < P → c.any (fun w => (nsep1 w).testBit i) = true) :
    ncuts true c = M60 := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [testBit_M60]
  by_cases hi : i < P
  · rw [testBit_cut1, h i hi]; simp [hi]
  · rw [cut1_hi c i hi]; simp [hi]

theorem disjPair_facts (c : List ℕ) (h : disjPair c = true) :
    (∀ i, i < P → c.any (fun w => (nsep1 w).testBit i) = true) ∧
    ∀ (l1 : List ℕ) (t : ℕ) (l2 : List ℕ), c = l1 ++ t :: l2 →
      (∀ i, i < P → (l1.any (fun w => (nsep1 w).testBit i) || l2.any (fun w => (nsep1 w).testBit i)) = false →
        (nsep0 t).testBit i = true) ∨
      (∀ i, i < P → (l1.any (fun w => (nsep1 w).testBit i) || l2.any (fun w => (nsep1 w).testBit i)) = false →
        (nsepA t).testBit i = true) := by
  unfold disjPair at h; rw [brec] at h
  by_cases hm : Nat.beq (ncuts false c) M60 = true
  · have hbit : ∀ i, i < P → c.any (fun w => (nsep0 w).testBit i) = true := by
      intro i hi
      have hb := beqM_bit hm hi
      rw [testBit_ncuts] at hb; exact hb
    refine ⟨?_, ?_⟩
    · intro i hi
      obtain ⟨w, hw, hb⟩ := List.any_eq_true.mp (hbit i hi)
      exact List.any_eq_true.mpr ⟨w, hw, sep0_sep1 hb⟩
    · intro l1 t l2 hc; left; intro i hi hx
      obtain ⟨w, hw, hb⟩ := List.any_eq_true.mp (hbit i hi)
      rw [hc, List.mem_append, List.mem_cons] at hw
      simp only [Bool.or_eq_false_iff] at hx
      rcases hw with hw | hwt | hw
      · have h1 : l1.any (fun w => (nsep1 w).testBit i) = true := List.any_eq_true.mpr ⟨w, hw, sep0_sep1 hb⟩
        rw [hx.1] at h1; exact absurd h1 (by simp)
      · rw [← hwt]; exact hb
      · have h1 : l2.any (fun w => (nsep1 w).testBit i) = true := List.any_eq_true.mpr ⟨w, hw, sep0_sep1 hb⟩
        rw [hx.2] at h1; exact absurd h1 (by simp)
  · simp only [hm, Bool.false_eq_true, ↓reduceIte] at h
    have hc := go_cover c 0 0 h
    have hs := go_single c 0 0 h
    refine ⟨?_, ?_⟩
    · intro i hi
      have h1 := hc i hi
      simpa only [Nat.zero_testBit, Bool.false_or] using h1
    · intro l1 t l2 hcl
      rcases hs l1 t l2 hcl with hL | hR
      · left; intro i hi hx
        apply hL i hi; simpa only [Nat.zero_testBit, Bool.false_or] using hx
      · right; intro i hi hx
        apply hR i hi; simpa only [Nat.zero_testBit, Bool.false_or] using hx

theorem bit_of_ne_zero (x : ℕ) (h : Nat.beq x 0 = false) : ∃ i, x.testBit i = true := by
  by_contra hne
  have hz : x = 0 := by
    apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.zero_testBit]
    cases hb : x.testBit i
    · rfl
    · exact absurd ⟨i, hb⟩ hne
  rw [hz] at h; exact absurd h (by decide)

theorem confl_false_of (c : List ℕ) (hd : disjPair c = true) (t : ℕ) (ht : t ∈ c) :
    confl (Nat.xor M60 (twiceL c)) t = false := by
  obtain ⟨l1, l2, hc⟩ := List.append_of_mem ht
  cases hcf : confl (Nat.xor M60 (twiceL c)) t
  · rfl
  · exfalso
    unfold confl at hcf
    rw [andB_eq, notZ_eq, notZ_eq] at hcf
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcf
    obtain ⟨i, hi⟩ := bit_of_ne_zero _ hcf.1
    obtain ⟨j, hj⟩ := bit_of_ne_zero _ hcf.2
    rw [land_eq, Nat.testBit_land, xor_eq, Nat.testBit_xor] at hi hj
    have hi0 : (nsep0 t).testBit i = true := by
      cases h1 : (nsep0 t).testBit i
      · rw [h1] at hi; simp at hi
      · rfl
    have hjA : (nsepA t).testBit j = true := by
      cases h1 : (nsepA t).testBit j
      · rw [h1] at hj; simp at hj
      · rfl
    have hiP : i < P := sep1_lt (sep0_sep1 hi0)
    have hjP : j < P := sep1_lt (sepA_sep1 hjA)
    have hiT : (twiceL c).testBit i = false := by
      rw [hi0, testBit_M60] at hi; simpa [hiP] using hi
    have hjT : (twiceL c).testBit j = false := by
      rw [hjA, testBit_M60] at hj; simpa [hjP] using hj
    have hXi : (l1.any (fun w => (nsep1 w).testBit i) || l2.any (fun w => (nsep1 w).testBit i)) = false := by
      cases hx : (l1.any (fun w => (nsep1 w).testBit i) || l2.any (fun w => (nsep1 w).testBit i))
      · rfl
      · have h2 := twiceL_split l1 t l2 i (sep0_sep1 hi0) hx
        rw [← hc, hiT] at h2; exact absurd h2 (by simp)
    have hXj : (l1.any (fun w => (nsep1 w).testBit j) || l2.any (fun w => (nsep1 w).testBit j)) = false := by
      cases hx : (l1.any (fun w => (nsep1 w).testBit j) || l2.any (fun w => (nsep1 w).testBit j))
      · rfl
      · have h2 := twiceL_split l1 t l2 j (sepA_sep1 hjA) hx
        rw [← hc, hjT] at h2; exact absurd h2 (by simp)
    rcases (disjPair_facts c hd).2 l1 t l2 hc with hL | hR
    · exact sep0_sepA (hL j hjP hXj) hjA
    · exact sep0_sepA hi0 (hR i hiP hXi)

def addK (ex : List ℕ) (o t : ℕ) (k : ℕ → ℕ → Bool) : Bool :=
  List.rec (motive := fun _ => ℕ → ℕ → Bool) (fun o t => k o t)
    (fun x _ ih o t => frc (nsep1 x) (fun sx => frc (Nat.lor t (Nat.land o sx)) (fun t2 =>
      frc (Nat.lor o sx) (fun o2 => ih o2 t2)))) ex o t

theorem addK_eq : ∀ (ex l : List ℕ) (k : ℕ → ℕ → Bool),
    addK ex (ncuts true l) (twiceL l) k = k (ncuts true (ex.reverse ++ l)) (twiceL (ex.reverse ++ l)) := by
  intro ex; induction ex with
  | nil => intro l k; rfl
  | cons x tl ih =>
    intro l k
    change frc (nsep1 x) (fun sx => frc (Nat.lor (twiceL l) (Nat.land (ncuts true l) sx)) (fun t2 =>
      frc (Nat.lor (ncuts true l) sx) (fun o2 => addK tl o2 t2 k))) = _
    simp only [frc_eq]
    have e1 : Nat.lor (ncuts true l) (nsep1 x) = ncuts true (x :: l) := by
      rw [ncuts_cons, nsep_true, lor_eq, Nat.lor_comm]
    have e2 : Nat.lor (twiceL l) (Nat.land (ncuts true l) (nsep1 x)) = twiceL (x :: l) := rfl
    rw [e1, e2, ih (x :: l) k]
    simp

def polOK (oR tR : ℕ) (pre mid post ex : List ℕ) : Bool :=
  addK ex oR tR (fun o t =>
    Bool.rec false
      (frc (Nat.xor M60 t) (fun ntw =>
        Bool.rec (Bool.rec (Bool.rec (Bool.rec true false (anyConfl ntw post)) false (anyConfl ntw mid)) false
          (anyConfl ntw pre)) false (anyConfl ntw ex)))
      (Nat.beq o M60))

theorem mem_rOf {t : ℕ} {pre mid post : List ℕ} : t ∈ rOf pre mid post ↔ t ∈ pre ∨ t ∈ mid ∨ t ∈ post := by
  unfold rOf; simp

theorem polOK_true (pre mid post ex c : List ℕ) (hp : c.Perm (ex.reverse ++ rOf pre mid post))
    (hd : disjPair c = true) :
    polOK (ncuts true (rOf pre mid post)) (twiceL (rOf pre mid post)) pre mid post ex = true := by
  unfold polOK; rw [addK_eq]
  simp only [brec, frc_eq, anyConfl_eq]
  have hU : ncuts true (ex.reverse ++ rOf pre mid post) = M60 := by
    rw [← ncuts_perm true hp]; exact cut1_eq_of_cover c (disjPair_facts c hd).1
  have hT : twiceL (ex.reverse ++ rOf pre mid post) = twiceL c := (twiceL_perm hp).symm
  have hno : ∀ l : List ℕ, (∀ t ∈ l, t ∈ c) → l.any (confl (Nat.xor M60 (twiceL c))) = false := by
    intro l hl
    cases h : l.any (confl (Nat.xor M60 (twiceL c)))
    · rfl
    · obtain ⟨t, ht, hcf⟩ := List.any_eq_true.mp h
      rw [confl_false_of c hd t (hl t ht)] at hcf; exact absurd hcf (by simp)
  have hex : ∀ t ∈ ex, t ∈ c := fun t ht => hp.mem_iff.mpr (List.mem_append.mpr (Or.inl (List.mem_reverse.mpr ht)))
  have hpre : ∀ t ∈ pre, t ∈ c := fun t ht => hp.mem_iff.mpr (List.mem_append.mpr (Or.inr (mem_rOf.mpr (Or.inl ht))))
  have hmid : ∀ t ∈ mid, t ∈ c := fun t ht => hp.mem_iff.mpr (List.mem_append.mpr (Or.inr (mem_rOf.mpr (Or.inr (Or.inl ht)))))
  have hpost : ∀ t ∈ post, t ∈ c := fun t ht => hp.mem_iff.mpr (List.mem_append.mpr (Or.inr (mem_rOf.mpr (Or.inr (Or.inr ht)))))
  rw [hU, hT, hno ex hex, hno pre hpre, hno mid hmid, hno post hpost]
  simp

def flagB (d x : Bool) : Bool := Bool.rec false x d
theorem flagB_eq (d x : Bool) : flagB d x = (d && x) := by cases d <;> rfl

def impB (f x : Bool) : Bool := Bool.rec true x f
theorem impB_eq (f x : Bool) : impB f x = (!f || x) := by cases f <;> rfl

def vOK (g cT pT cS pS : Bool) : Bool := andB (andB g (impB cT pT)) (impB cS pS)

theorem vOK_keep (g cT pT cS pS : Bool) (c : List ℕ) (next : List ℕ → Bool)
    (hT : cT = true → pT = Nat.beq (ncuts false c) M60)
    (hS : cS = true → disjPair c = true → pS = true)
    (hx : cT = true → cS = false) :
    (vOK g cT pT cS pS && (keepChk false cS c).any next) = (if g = true then keepChk cT cS c else []).any next := by
  unfold vOK keepChk; rw [andB_eq, andB_eq, impB_eq, impB_eq]
  cases g
  · simp
  · cases cT
    · cases cS
      · simp
      · cases hdp : disjPair c
        · simp
        · have hps := hS rfl hdp
          simp [hps]
    · have hcs := hx rfl
      have hpt := hT rfl
      subst hcs; rw [hpt]
      cases Nat.beq (ncuts false c) M60 <;> simp

def sel4 (F v1 v2 v3 v4 x1 x2 x3 x4 : Bool) : Bool :=
  Bool.rec false
    (Bool.rec false
      (orB (Bool.rec false x1 v1) (orB (Bool.rec false x2 v2) (orB (Bool.rec false x3 v3) (Bool.rec false x4 v4)))) F)
    (orB v1 (orB v2 (orB v3 v4)))

theorem sel4_eq (F v1 v2 v3 v4 x1 x2 x3 x4 : Bool) :
    sel4 F v1 v2 v3 v4 x1 x2 x3 x4 = (F && ((v1 && x1) || ((v2 && x2) || ((v3 && x3) || (v4 && x4))))) := by
  unfold sel4; cases F <;> cases v1 <;> cases v2 <;> cases v3 <;> cases v4 <;> rfl

def sel2 (F v1 v2 x1 x2 : Bool) : Bool :=
  Bool.rec false (Bool.rec false (orB (Bool.rec false x1 v1) (Bool.rec false x2 v2)) F) (orB v1 v2)

theorem sel2_eq (F v1 v2 x1 x2 : Bool) : sel2 F v1 v2 x1 x2 = (F && ((v1 && x1) || (v2 && x2))) := by
  unfold sel2; cases F <;> cases v1 <;> cases v2 <;> rfl

theorem beq_succ_false (n m : ℕ) (h : Nat.beq n m = true) : Nat.beq (Nat.succ n) m = false := by
  have hnm : n = m := Nat.eq_of_beq_eq_true h
  subst hnm
  cases hh : Nat.beq (Nat.succ n) n
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true hh) (Nat.succ_ne_self n)

theorem flag_excl (d : Bool) (n m : ℕ) (h : (d && Nat.beq n m) = true) : (d && Nat.beq (Nat.succ n) m) = false := by
  cases d
  · rfl
  · simp only [Bool.true_and] at h ⊢; exact beq_succ_false n m h

theorem flag_d (d x : Bool) (h : (d && x) = true) : d = true := by cases d <;> simp_all

theorem lor3_eq (x y z : ℕ) : Nat.lor (Nat.lor x y) z = x ||| (z ||| y) := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [lor_eq, Nat.testBit_lor]
  cases x.testBit i <;> cases y.testBit i <;> cases z.testBit i <;> rfl

theorem lor4_eq (x y z u : ℕ) : Nat.lor (Nat.lor (Nat.lor x y) z) u = x ||| (z ||| (u ||| y)) := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [lor_eq, Nat.testBit_lor]
  cases x.testBit i <;> cases y.testBit i <;> cases z.testBit i <;> cases u.testBit i <;> rfl

def bOne3 (d : Bool) (maxNext sz : ℕ) (next : List ℕ → Bool) (ws : List ℕ)
    (a b sa sb base a0 b0 base0 tbase : ℕ) (pre mid post : List ℕ) (w : ℕ) : Bool :=
  frc w (fun w2 =>
  frc (Nat.lor (nsep d w2) base) (fun sw =>
  frc (Nat.lor (nsep0 w2) base0) (fun s0 =>
  frcB (vOK (andB (Nat.ble (Nat.sub sz 1) maxNext) (Nat.beq sw M60)) false true
        (flagB d (Nat.beq sz maxNext)) (polOK base tbase pre mid post [w2])) (fun v1 =>
  frcB (vOK (andB (Nat.ble sz maxNext) (Nat.beq (Nat.lor sw sa) M60))
        (flagB d (Nat.beq sz maxNext)) (Nat.beq (Nat.lor s0 a0) M60)
        (flagB d (Nat.beq (Nat.succ sz) maxNext)) (polOK base tbase pre mid post [a, w2])) (fun v2 =>
  frcB (vOK (andB (Nat.ble sz maxNext) (Nat.beq (Nat.lor sw sb) M60))
        (flagB d (Nat.beq sz maxNext)) (Nat.beq (Nat.lor s0 b0) M60)
        (flagB d (Nat.beq (Nat.succ sz) maxNext)) (polOK base tbase pre mid post [b, w2])) (fun v3 =>
  frcB (vOK (Nat.ble (Nat.succ sz) maxNext)
        (flagB d (Nat.beq (Nat.succ sz) maxNext)) (Nat.beq (Nat.lor (Nat.lor s0 a0) b0) M60)
        (flagB d (Nat.beq (Nat.succ (Nat.succ sz)) maxNext)) (polOK base tbase pre mid post [b, a, w2])) (fun v4 =>
    sel4 (isFresh w2 ws) v1 v2 v3 v4
      (revK mid post (fun m => revK pre m (fun r =>
        insK w2 r (fun c => callChk false (flagB d (Nat.beq sz maxNext)) next c))))
      (revK mid post (fun m => revK pre m (fun r =>
        insK a r (fun r1 => insK w2 r1 (fun c => callChk false (flagB d (Nat.beq (Nat.succ sz) maxNext)) next c)))))
      (revK mid post (fun m => revK pre m (fun r =>
        insK b r (fun r1 => insK w2 r1 (fun c => callChk false (flagB d (Nat.beq (Nat.succ sz) maxNext)) next c)))))
      (revK mid post (fun m => revK pre m (fun r =>
        insK b r (fun r1 => insK a r1 (fun r2 => insK w2 r2 (fun c =>
          callChk false (flagB d (Nat.beq (Nat.succ (Nat.succ sz)) maxNext)) next c)))))))))))))

theorem bOne3_eq (d : Bool) (maxNext sz : ℕ) (next : List ℕ → Bool) (ws : List ℕ)
    (a b sa sb base a0 b0 base0 tbase : ℕ) (pre mid post : List ℕ) (w : ℕ)
    (ha0 : a0 = nsep0 a) (hb0 : b0 = nsep0 b) (hbase0 : base0 = ncuts false (rOf pre mid post))
    (hbase : d = true → base = ncuts true (rOf pre mid post))
    (htb : d = true → tbase = twiceL (rOf pre mid post)) :
    bOne3 d maxNext sz next ws a b sa sb base a0 b0 base0 tbase pre mid post w =
      (kidsBOne d maxNext sz ws a b sa sb base (rOf pre mid post) w).any next := by
  subst ha0 hb0 hbase0
  unfold bOne3 kidsBOne
  simp only [frc_eq, frcB_eq, revK_eq, insK_eq, callChk_eq, sel4_eq, andB_eq, flagB_eq]
  rw [vOK_keep, vOK_keep, vOK_keep, vOK_keep]
  · cases isFresh w ws <;> simp [rOf, List.any_append]

  · intro hf
    rw [ncuts_ins, ncuts_ins, ncuts_ins]
    congr 1
    exact lor4_eq _ _ _ _
  · intro hf hd
    have hdt := flag_d _ _ hf
    rw [hbase hdt, htb hdt]
    exact polOK_true pre mid post [b, a, w] _ (by
      simpa [rOf] using (ins_perm w _).trans (((ins_perm a _).trans ((ins_perm b _).cons a)).cons w)) hd
  · intro hf; exact flag_excl d _ _ hf

  · intro hf
    rw [ncuts_ins, ncuts_ins]
    congr 1
    exact lor3_eq _ _ _
  · intro hf hd
    have hdt := flag_d _ _ hf
    rw [hbase hdt, htb hdt]
    exact polOK_true pre mid post [b, w] _ (by
      simpa [rOf] using (ins_perm w _).trans ((ins_perm b _).cons w)) hd
  · intro hf; exact flag_excl d _ _ hf

  · intro hf
    rw [ncuts_ins, ncuts_ins]
    congr 1
    exact lor3_eq _ _ _
  · intro hf hd
    have hdt := flag_d _ _ hf
    rw [hbase hdt, htb hdt]
    exact polOK_true pre mid post [a, w] _ (by
      simpa [rOf] using (ins_perm w _).trans ((ins_perm a _).cons w)) hd
  · intro hf; exact flag_excl d _ _ hf

  · intro hf; exact absurd hf (by simp)
  · intro hf hd
    have hdt := flag_d _ _ hf
    rw [hbase hdt, htb hdt]
    exact polOK_true pre mid post [w] _ (by simpa [rOf] using ins_perm w _) hd
  · intro hf; exact absurd hf (by simp)

def uOne3 (d : Bool) (maxNext sz : ℕ) (next : List ℕ → Bool) (ws : List ℕ)
    (a base base0 tbase : ℕ) (pre post : List ℕ) : Bool :=
  frc (nneg a) (fun w2 =>
  frc (Nat.lor (nsep0 w2) base0) (fun s0 =>
  frcB (vOK (andB (Nat.ble sz maxNext) (Nat.beq (Nat.lor (nsep d w2) base) M60))
        (flagB d (Nat.beq sz maxNext)) (Nat.beq s0 M60)
        (flagB d (Nat.beq (Nat.succ sz) maxNext)) (polOK base tbase pre [] post [w2])) (fun u1 =>
  frcB (vOK (Nat.ble (Nat.succ sz) maxNext)
        (flagB d (Nat.beq (Nat.succ sz) maxNext)) (Nat.beq (Nat.lor s0 (nsep0 a)) M60)
        (flagB d (Nat.beq (Nat.succ (Nat.succ sz)) maxNext)) (polOK base tbase pre [] post [a, w2])) (fun u2 =>
    sel2 (isFresh w2 ws) u1 u2
      (revK pre post (fun r =>
        insK w2 r (fun c => callChk false (flagB d (Nat.beq (Nat.succ sz) maxNext)) next c)))
      (revK pre post (fun r =>
        insK a r (fun r1 => insK w2 r1 (fun c =>
          callChk false (flagB d (Nat.beq (Nat.succ (Nat.succ sz)) maxNext)) next c))))))))

theorem rOf_nil_mid (pre post : List ℕ) : rOf pre [] post = pre.reverse ++ post := by simp [rOf]

theorem uOne3_eq (d : Bool) (maxNext sz : ℕ) (next : List ℕ → Bool) (ws : List ℕ)
    (a base base0 tbase : ℕ) (pre post : List ℕ)
    (hbase0 : base0 = ncuts false (pre.reverse ++ post))
    (hbase : d = true → base = ncuts true (pre.reverse ++ post))
    (htb : d = true → tbase = twiceL (pre.reverse ++ post)) :
    uOne3 d maxNext sz next ws a base base0 tbase pre post =
      (kidsUOne d maxNext sz ws a base (pre.reverse ++ post)).any next := by
  subst hbase0
  unfold uOne3 kidsUOne
  simp only [frc_eq, frcB_eq, revK_eq, insK_eq, callChk_eq, sel2_eq, andB_eq, flagB_eq]
  rw [vOK_keep, vOK_keep]
  · cases isFresh (nneg a) ws <;> simp [List.any_append]

  · intro hf
    rw [ncuts_ins, ncuts_ins]
    congr 1
    exact lor3_eq _ _ _
  · intro hf hd
    have hdt := flag_d _ _ hf
    rw [hbase hdt, htb hdt, ← rOf_nil_mid]
    exact polOK_true pre [] post [a, nneg a] _ (by
      simpa [rOf] using (ins_perm (nneg a) _).trans ((ins_perm a _).cons (nneg a))) hd
  · intro hf; exact flag_excl d _ _ hf

  · intro hf
    rw [ncuts_ins]; rfl
  · intro hf hd
    have hdt := flag_d _ _ hf
    rw [hbase hdt, htb hdt, ← rOf_nil_mid]
    exact polOK_true pre [] post [nneg a] _ (by simpa [rOf] using ins_perm (nneg a) _) hd
  · intro hf; exact flag_excl d _ _ hf

theorem ncuts_rOf (d : Bool) (pre mid post : List ℕ) :
    ncuts d (rOf pre mid post) = Nat.lor (Nat.lor (ncuts d pre) (ncuts d mid)) (ncuts d post) := by
  unfold rOf
  rw [ncuts_append, ncuts_append, ncuts_perm d (List.reverse_perm pre), ncuts_perm d (List.reverse_perm mid)]
  apply Nat.eq_of_testBit_eq; intro i
  simp only [lor_eq, Nat.testBit_lor]
  cases (ncuts d pre).testBit i <;> cases (ncuts d mid).testBit i <;> cases (ncuts d post).testBit i <;> rfl

theorem twiceL_rOf (pre mid post : List ℕ) :
    twiceL (rOf pre mid post) =
      Nat.lor (Nat.lor (Nat.lor (twiceL pre) (twiceL mid)) (twiceL post))
        (Nat.lor (Nat.lor (Nat.land (ncuts true pre) (ncuts true mid)) (Nat.land (ncuts true pre) (ncuts true post)))
          (Nat.land (ncuts true mid) (ncuts true post))) := by
  unfold rOf
  rw [twiceL_append, twiceL_append, ncuts_append, twiceL_perm (List.reverse_perm pre),
    twiceL_perm (List.reverse_perm mid), ncuts_perm true (List.reverse_perm pre),
    ncuts_perm true (List.reverse_perm mid)]
  apply Nat.eq_of_testBit_eq; intro i
  simp only [lor_eq, land_eq, Nat.testBit_lor, Nat.testBit_land]
  cases (twiceL pre).testBit i <;> cases (twiceL mid).testBit i <;> cases (twiceL post).testBit i <;>
    cases (ncuts true pre).testBit i <;> cases (ncuts true mid).testBit i <;> cases (ncuts true post).testBit i <;> rfl

theorem ncuts_rev_app (d : Bool) (pre post : List ℕ) :
    ncuts d (pre.reverse ++ post) = Nat.lor (ncuts d pre) (ncuts d post) := by
  rw [ncuts_append, ncuts_perm d (List.reverse_perm pre)]; rfl

theorem twiceL_rev_app (pre post : List ℕ) :
    twiceL (pre.reverse ++ post) =
      Nat.lor (Nat.lor (twiceL pre) (twiceL post)) (Nat.land (ncuts true pre) (ncuts true post)) := by
  rw [twiceL_append, twiceL_perm (List.reverse_perm pre), ncuts_perm true (List.reverse_perm pre)]; rfl

theorem cut_step (d : Bool) (c : ℕ) (a : ℕ) (l : List ℕ) (h : c = ncuts d l) :
    Nat.lor c (nsep d a) = ncuts d (a :: l) := by
  rw [h, ncuts_cons, lor_eq, Nat.lor_comm]

theorem twice_step (d : Bool) (t c : ℕ) (a : ℕ) (l : List ℕ) (hc : c = ncuts d l) (ht : d = true → t = twiceL l) :
    d = true → Nat.lor t (Nat.land c (nsep d a)) = twiceL (a :: l) := by
  intro hd; subst hd; rw [ht rfl, hc]; rfl

theorem ite_or2 (x y z : Bool) : (if (x || y) = true then true else z) = ((x || y) || z) := by
  cases x <;> cases y <;> simp

theorem ite_or1 (x z : Bool) : (if x = true then true else z) = (x || z) := by
  cases x <;> simp

def bPair3 (d : Bool) (maxNext sz : ℕ) (next : List ℕ → Bool) (ws : List ℕ)
    (a b sa sb base a0 b0 base0 tbase : ℕ) (pre mid post : List ℕ) : Bool :=
  orB (bOne3 d maxNext sz next ws a b sa sb base a0 b0 base0 tbase pre mid post (Nat.land a b))
      (bOne3 d maxNext sz next ws a b sa sb base a0 b0 base0 tbase pre mid post (Nat.lor a b))

def innerAux3 (d : Bool) (Q : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ → List ℕ → List ℕ → Bool)
    (a sa a0 : ℕ) (pre : List ℕ) (preCut preCut0 preT : ℕ) (rest mid : List ℕ) (midCut midCut0 midT : ℕ) : Bool :=
  List.rec (motive := fun _ => List ℕ → ℕ → ℕ → ℕ → Bool) (fun _ _ _ _ => false)
    (fun b post ih mid midCut midCut0 midT =>
      Bool.rec (ih (b :: mid) (Nat.lor midCut (nsep d b)) (Nat.lor midCut0 (nsep false b))
          (Nat.lor midT (Nat.land midCut (nsep d b)))) true
        (Q a b sa (nsep d b) (Nat.lor (Nat.lor preCut midCut) (ncuts d post))
           a0 (nsep0 b) (Nat.lor (Nat.lor preCut0 midCut0) (ncuts false post))
           (Nat.lor (Nat.lor (Nat.lor preT midT) (twiceL post))
             (Nat.lor (Nat.lor (Nat.land preCut midCut) (Nat.land preCut (ncuts d post)))
               (Nat.land midCut (ncuts d post))))
           pre mid post))
    rest mid midCut midCut0 midT

theorem innerAux3_eq (d : Bool) (maxNext sz : ℕ) (next : List ℕ → Bool) (ws : List ℕ)
    (a : ℕ) (pre : List ℕ) (preCut preCut0 preT : ℕ)
    (hpc : preCut = ncuts d pre) (hp0 : preCut0 = ncuts false pre) (hpT : d = true → preT = twiceL pre) :
    ∀ rest mid midCut midCut0 midT, midCut = ncuts d mid → midCut0 = ncuts false mid →
      (d = true → midT = twiceL mid) →
      innerAux3 d (bPair3 d maxNext sz next ws) a (nsep d a) (nsep0 a) pre preCut preCut0 preT
          rest mid midCut midCut0 midT =
        (innerKids d maxNext sz ws a (nsep d a) pre preCut rest mid midCut).any next := by
  intro rest; induction rest with
  | nil => intro _ _ _ _ _ _ _; rfl
  | cons b post ih =>
    intro mid midCut midCut0 midT hmc hm0 hmT
    change Bool.rec (motive := fun _ => Bool)
      (innerAux3 d (bPair3 d maxNext sz next ws) a (nsep d a) (nsep0 a) pre preCut preCut0 preT post (b :: mid)
        (Nat.lor midCut (nsep d b)) (Nat.lor midCut0 (nsep false b)) (Nat.lor midT (Nat.land midCut (nsep d b)))) true
      (bPair3 d maxNext sz next ws a b (nsep d a) (nsep d b) (Nat.lor (Nat.lor preCut midCut) (ncuts d post))
        (nsep0 a) (nsep0 b) (Nat.lor (Nat.lor preCut0 midCut0) (ncuts false post))
        (Nat.lor (Nat.lor (Nat.lor preT midT) (twiceL post))
          (Nat.lor (Nat.lor (Nat.land preCut midCut) (Nat.land preCut (ncuts d post)))
            (Nat.land midCut (ncuts d post))))
        pre mid post) = _
    have hbase0 : Nat.lor (Nat.lor preCut0 midCut0) (ncuts false post) = ncuts false (rOf pre mid post) := by
      rw [hp0, hm0, ncuts_rOf]
    have hbase : d = true → Nat.lor (Nat.lor preCut midCut) (ncuts d post) = ncuts true (rOf pre mid post) := by
      intro hd; subst hd; rw [hpc, hmc, ncuts_rOf]
    have htb : d = true → Nat.lor (Nat.lor (Nat.lor preT midT) (twiceL post))
        (Nat.lor (Nat.lor (Nat.land preCut midCut) (Nat.land preCut (ncuts d post)))
          (Nat.land midCut (ncuts d post))) = twiceL (rOf pre mid post) := by
      intro hd; subst hd; rw [hpT rfl, hmT rfl, hpc, hmc, twiceL_rOf]
    rw [brec, ih (b :: mid) _ _ _ (cut_step d midCut b mid hmc) (cut_step false midCut0 b mid hm0)
      (twice_step d midT midCut b mid hmc hmT)]
    unfold bPair3
    rw [orB_eq,
      bOne3_eq d maxNext sz next ws a b (nsep d a) (nsep d b) _ _ _ _ _ pre mid post (Nat.land a b) rfl rfl hbase0 hbase htb,
      bOne3_eq d maxNext sz next ws a b (nsep d a) (nsep d b) _ _ _ _ _ pre mid post (Nat.lor a b) rfl rfl hbase0 hbase htb]
    simp only [innerKids, List.any_append, ite_or2]

def outerAux3 (d : Bool) (Q : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ → List ℕ → List ℕ → Bool)
    (ws pre : List ℕ) (preCut preCut0 preT : ℕ) : Bool :=
  List.rec (motive := fun _ => List ℕ → ℕ → ℕ → ℕ → Bool) (fun _ _ _ _ => false)
    (fun a rest ih pre preCut preCut0 preT =>
      Bool.rec (ih (a :: pre) (Nat.lor preCut (nsep d a)) (Nat.lor preCut0 (nsep false a))
          (Nat.lor preT (Nat.land preCut (nsep d a)))) true
        (innerAux3 d Q a (nsep d a) (nsep0 a) pre preCut preCut0 preT rest [] 0 0 0))
    ws pre preCut preCut0 preT

theorem outerAux3_eq (d : Bool) (maxNext sz : ℕ) (next : List ℕ → Bool) (ws : List ℕ) :
    ∀ rem pre preCut preCut0 preT, preCut = ncuts d pre → preCut0 = ncuts false pre →
      (d = true → preT = twiceL pre) →
      outerAux3 d (bPair3 d maxNext sz next ws) rem pre preCut preCut0 preT =
        (outerKids d maxNext sz ws rem pre preCut).any next := by
  intro rem; induction rem with
  | nil => intro _ _ _ _ _ _ _; rfl
  | cons a rest ih =>
    intro pre preCut preCut0 preT hpc hp0 hpT
    change Bool.rec (motive := fun _ => Bool)
      (outerAux3 d (bPair3 d maxNext sz next ws) rest (a :: pre) (Nat.lor preCut (nsep d a))
        (Nat.lor preCut0 (nsep false a)) (Nat.lor preT (Nat.land preCut (nsep d a)))) true
      (innerAux3 d (bPair3 d maxNext sz next ws) a (nsep d a) (nsep0 a) pre preCut preCut0 preT rest [] 0 0 0) = _
    rw [brec, ih (a :: pre) _ _ _ (cut_step d preCut a pre hpc) (cut_step false preCut0 a pre hp0)
        (twice_step d preT preCut a pre hpc hpT),
      innerAux3_eq d maxNext sz next ws a pre preCut preCut0 preT hpc hp0 hpT rest [] 0 0 0 rfl rfl (fun _ => rfl)]
    simp only [outerKids, List.any_append, ite_or1]

def uAux3 (d : Bool) (maxNext sz : ℕ) (next : List ℕ → Bool) (ws : List ℕ)
    (rest pre : List ℕ) (preCut preCut0 preT : ℕ) : Bool :=
  List.rec (motive := fun _ => List ℕ → ℕ → ℕ → ℕ → Bool) (fun _ _ _ _ => false)
    (fun a post ih pre preCut preCut0 preT =>
      Bool.rec (ih (a :: pre) (Nat.lor preCut (nsep d a)) (Nat.lor preCut0 (nsep false a))
          (Nat.lor preT (Nat.land preCut (nsep d a)))) true
        (uOne3 d maxNext sz next ws a (Nat.lor preCut (ncuts d post)) (Nat.lor preCut0 (ncuts false post))
          (Nat.lor (Nat.lor preT (twiceL post)) (Nat.land preCut (ncuts d post))) pre post))
    rest pre preCut preCut0 preT

theorem uAux3_eq (d : Bool) (maxNext sz : ℕ) (next : List ℕ → Bool) (ws : List ℕ) :
    ∀ rem pre preCut preCut0 preT, preCut = ncuts d pre → preCut0 = ncuts false pre →
      (d = true → preT = twiceL pre) →
      uAux3 d maxNext sz next ws rem pre preCut preCut0 preT =
        (uKids d maxNext sz ws rem pre preCut).any next := by
  intro rem; induction rem with
  | nil => intro _ _ _ _ _ _ _; rfl
  | cons a post ih =>
    intro pre preCut preCut0 preT hpc hp0 hpT
    change Bool.rec (motive := fun _ => Bool)
      (uAux3 d maxNext sz next ws post (a :: pre) (Nat.lor preCut (nsep d a))
        (Nat.lor preCut0 (nsep false a)) (Nat.lor preT (Nat.land preCut (nsep d a)))) true
      (uOne3 d maxNext sz next ws a (Nat.lor preCut (ncuts d post)) (Nat.lor preCut0 (ncuts false post))
        (Nat.lor (Nat.lor preT (twiceL post)) (Nat.land preCut (ncuts d post))) pre post) = _
    have hbase0 : Nat.lor preCut0 (ncuts false post) = ncuts false (pre.reverse ++ post) := by
      rw [hp0, ncuts_rev_app]
    have hbase : d = true → Nat.lor preCut (ncuts d post) = ncuts true (pre.reverse ++ post) := by
      intro hd; subst hd; rw [hpc, ncuts_rev_app]
    have htb : d = true → Nat.lor (Nat.lor preT (twiceL post)) (Nat.land preCut (ncuts d post)) =
        twiceL (pre.reverse ++ post) := by
      intro hd; subst hd; rw [hpT rfl, hpc, twiceL_rev_app]
    rw [brec, ih (a :: pre) _ _ _ (cut_step d preCut a pre hpc) (cut_step false preCut0 a pre hp0)
        (twice_step d preT preCut a pre hpc hpT),
      uOne3_eq d maxNext sz next ws a _ _ _ pre post hbase0 hbase htb]
    simp only [uKids, List.any_append, ite_or1]

def bScan3 (d : Bool) (maxNext : ℕ) (next : List ℕ → Bool) (ws : List ℕ) : Bool :=
  outerAux3 d (bPair3 d maxNext (len ws) next ws) ws [] 0 0 0

def uScan3 (d : Bool) (maxNext : ℕ) (next : List ℕ → Bool) (ws : List ℕ) : Bool :=
  uAux3 d maxNext (len ws) next ws ws [] 0 0 0

theorem bScan3_eq (d : Bool) (maxNext : ℕ) (next : List ℕ → Bool) (ws : List ℕ) :
    bScan3 d maxNext next ws = bScan d maxNext next ws := by
  unfold bScan3 bScan
  rw [outerAux3_eq d maxNext (len ws) next ws ws [] 0 0 0 rfl rfl (fun _ => rfl), outerAux_eq]

theorem uScan3_eq (d : Bool) (maxNext : ℕ) (next : List ℕ → Bool) (ws : List ℕ) :
    uScan3 d maxNext next ws = uScan d maxNext next ws := by
  unfold uScan3 uScan
  rw [uAux3_eq d maxNext (len ws) next ws ws [] 0 0 0 rfl rfl (fun _ => rfl), uAux_eq]

def stepF3 (k1 : ℕ) (next : List ℕ → Bool) (ws : List ℕ) : Bool :=
  let sz := len ws
  let cap := Nat.succ (Nat.succ k1)
  let tight := Bool.rec true (Nat.beq sz cap) NT
  orB (isGoal ws)
    (Bool.rec
      (orB (bScan3 true (Nat.succ k1) next ws)
           (uScan3 true (Nat.succ k1) next ws))
      (Bool.rec false (bScan3 false (Nat.succ k1) next ws)
        (Nat.beq (ncuts false ws) M60))
      tight)

theorem stepF3_eq (k1 : ℕ) (next : List ℕ → Bool) (ws : List ℕ) : stepF3 k1 next ws = stepF k1 next ws := by
  unfold stepF3 stepF
  simp only [bScan3_eq, uScan3_eq]

def nopt13 : ℕ → List ℕ → Bool :=
  Nat.rec (motive := fun _ => List ℕ → Bool)
    reach1
    (fun k ih ws => stepF3 (Nat.succ k) ih ws)

def nopt3 : ℕ → List ℕ → Bool
  | 0, ws => isGoal ws
  | k + 1, ws => nopt13 k ws

theorem nopt13_eq : ∀ k, nopt13 k = nopt1 k := by
  intro k; induction k with
  | zero => rfl
  | succ k ih =>
    funext ws
    change stepF3 (Nat.succ k) (nopt13 k) ws = stepF (Nat.succ k) (nopt1 k) ws
    rw [ih, stepF3_eq]

theorem nopt3_eq (k : ℕ) (ws : List ℕ) : nopt3 k ws = nopt k ws := by
  cases k with
  | zero => rfl
  | succ k =>
    change nopt13 k ws = nopt1 k ws
    rw [nopt13_eq]
end Step3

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

def rows2P : List (Fin 6 × Fin 6) := [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,3),(0,3),(0,3),(0,5),(0,5),(0,5),(0,5),(0,5),(1,0),(1,1),(1,1),(1,1),(1,2),(1,2),(1,2),(1,3),(2,1),(2,1),(2,5),(3,1),(3,1),(3,2),(3,3),(4,2),(4,3),(4,4),(4,4),(5,0),(0,3),(0,3),(0,5),(0,5),(1,0),(1,0),(1,0),(1,0),(1,1),(1,1),(1,2),(1,2),(1,3),(1,3),(1,3),(2,1),(2,1),(2,1),(2,1),(2,1),(2,5),(2,5),(2,5),(2,5),(2,5),(2,5),(2,5),(3,1),(3,1),(3,1),(3,1),(3,2),(3,2),(3,2),(3,2),(3,2),(3,3),(3,3),(3,3),(3,3),(4,2),(4,2),(4,2),(4,2),(4,2),(4,3),(4,3),(4,3),(4,3),(4,4),(4,4),(4,4),(4,4),(4,4),(4,4),(5,0),(5,0),(5,0),(5,0),(5,0),(5,0),(5,0),(0,1),(0,2),(0,4),(2,0),(3,0),(4,0),(0,1),(2,3),(5,3),(0,1),(1,5),(3,5),(4,5),(5,5),(1,4),(0,1),(4,1),(5,1),(0,2),(2,2),(5,2),(1,4),(0,1),(2,4),(1,5),(0,1),(3,4),(0,2),(2,3),(0,2),(2,3),(0,4),(5,4),(2,0),(0,2),(0,4),(0,2),(0,4),(1,5),(2,0),(3,0),(4,0),(1,4),(1,5),(1,4),(1,5),(1,5),(2,3),(5,3),(2,0),(2,2),(2,3),(4,1),(5,1),(2,0),(2,2),(2,3),(2,4),(3,5),(4,5),(5,5),(3,0),(3,5),(4,1),(5,1),(2,2),(3,0),(3,4),(3,5),(5,2),(3,0),(3,4),(3,5),(5,3),(2,2),(4,0),(4,1),(4,5),(5,2),(4,0),(4,1),(4,5),(5,3),(1,4),(2,4),(3,4),(4,0),(4,1),(4,5),(3,0),(4,0),(5,1),(5,2),(5,3),(5,4),(5,5)]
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

def INP2P : List ℕ := [0x3caa448247000000000000003c00003fff,0x8000000007c4001204400000000000001ffc0003fc000,0x10040203ce808250880088000000001ffe000001c00000,0x22001dc6400010004000810000003ffe00000001e000000,0x5c3b800881002000001102001fffc0000000001e0000000,0x64088442042038200000038fe000000000003c20000403f,0x8811001803000000243824100000001e03e0c0006c38000,0x1000442200840014281c000200007c3e00003000281c0000,0x200402000109800050000180000783c00001c00c502001c0,0x403800880200142984a0400401f800000000000180000000,0x810221105c00684001003c00000000001fc0003001003e00,0xf80442211021000100122100fe0000000000000200000000]
def okRoot (l : List ℕ) : Bool :=
  !l.isEmpty && Nat.ble l.length (11 + 1) &&
    Nat.beq (ncuts (NT && !Nat.beq l.length (11 + 1)) l) M60 &&
    (if NT && Nat.beq l.length 11 then disjPair l else true)
set_option maxRecDepth 100000 in
def ROOTS : List (List ℕ) := INP2P.sublists.filter okRoot

lemma hX2P_len : X2P.length = 2 * P := by decide +kernel
lemma hX2P_wlen : ∀ w ∈ X2P, w.length = 12 := by decide +kernel
lemma hINP2P_nd : INP2P.Nodup := by decide +kernel
lemma hINP2P_cov : (List.range 12).all (fun i =>
    let x := beh X2P i
    Nat.beq x 0 || Nat.beq x M2 || INP2P.contains x) = true := by decide +kernel
lemma hGOAL_eq : enc (rows2P.map (fun p => (1547314153 : ℕ).testBit (6 * p.1.val + p.2.val))) = M60 := by decide +kernel

def R1 : List (List ℕ) := expand 10 ROOTS
lemma ng0 : ROOTS.all (fun ws => !(ws == [M60])) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p0_w : {_u : Unit // ((R1.drop 0).take 148).all (fun c => !nopt3 10 c) = true} := ⟨(), by decide +kernel⟩
lemma p0 : ((R1.drop 0).take 148).all (fun c => !nopt 10 c) = true := by
  have h := p0_w.2; simp only [nopt3_eq] at h; exact h
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p1_w : {_u : Unit // ((R1.drop 148).take 49).all (fun c => !nopt3 10 c) = true} := ⟨p0_w.1, by decide +kernel⟩
lemma p1 : ((R1.drop 148).take 49).all (fun c => !nopt 10 c) = true := by
  have h := p1_w.2; simp only [nopt3_eq] at h; exact h
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p2_w : {_u : Unit // ((R1.drop 197).take 2).all (fun c => !nopt3 10 c) = true} := ⟨p1_w.1, by decide +kernel⟩
lemma p2 : ((R1.drop 197).take 2).all (fun c => !nopt 10 c) = true := by
  have h := p2_w.2; simp only [nopt3_eq] at h; exact h
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p3_w : {_u : Unit // ((R1.drop 199).take 1).all (fun c => !nopt3 10 c) = true} := ⟨p2_w.1, by decide +kernel⟩
lemma p3 : ((R1.drop 199).take 1).all (fun c => !nopt 10 c) = true := by
  have h := p3_w.2; simp only [nopt3_eq] at h; exact h
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p4_w : {_u : Unit // ((R1.drop 200).take 2).all (fun c => !nopt3 10 c) = true} := ⟨p3_w.1, by decide +kernel⟩
lemma p4 : ((R1.drop 200).take 2).all (fun c => !nopt 10 c) = true := by
  have h := p4_w.2; simp only [nopt3_eq] at h; exact h
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p5_w : {_u : Unit // ((R1.drop 202).take 2).all (fun c => !nopt3 10 c) = true} := ⟨p4_w.1, by decide +kernel⟩
lemma p5 : ((R1.drop 202).take 2).all (fun c => !nopt 10 c) = true := by
  have h := p5_w.2; simp only [nopt3_eq] at h; exact h
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p6_w : {_u : Unit // ((R1.drop 204).take 2).all (fun c => !nopt3 10 c) = true} := ⟨p5_w.1, by decide +kernel⟩
lemma p6 : ((R1.drop 204).take 2).all (fun c => !nopt 10 c) = true := by
  have h := p6_w.2; simp only [nopt3_eq] at h; exact h
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p7_w : {_u : Unit // ((R1.drop 206).take 2).all (fun c => !nopt3 10 c) = true} := ⟨p6_w.1, by decide +kernel⟩
lemma p7 : ((R1.drop 206).take 2).all (fun c => !nopt 10 c) = true := by
  have h := p7_w.2; simp only [nopt3_eq] at h; exact h
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p8_w : {_u : Unit // ((R1.drop 208).take 2).all (fun c => !nopt3 10 c) = true} := ⟨p7_w.1, by decide +kernel⟩
lemma p8 : ((R1.drop 208).take 2).all (fun c => !nopt 10 c) = true := by
  have h := p8_w.2; simp only [nopt3_eq] at h; exact h
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p9_w : {_u : Unit // ((R1.drop 210).take 3).all (fun c => !nopt3 10 c) = true} := ⟨p8_w.1, by decide +kernel⟩
lemma p9 : ((R1.drop 210).take 3).all (fun c => !nopt 10 c) = true := by
  have h := p9_w.2; simp only [nopt3_eq] at h; exact h
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p10_w : {_u : Unit // (R1.drop 213).all (fun c => !nopt3 10 c) = true} := ⟨p9_w.1, by decide +kernel⟩
lemma p10 : (R1.drop 213).all (fun c => !nopt 10 c) = true := by
  have h := p10_w.2; simp only [nopt3_eq] at h; exact h
lemma tail_10 : (R1.drop 213).all (fun c => !nopt 10 c) = true := p10
lemma tail_9 : (R1.drop 210).all (fun c => !nopt 10 c) = true := all_next R1 (fun c => !nopt 10 c) 210 3 p9 tail_10
lemma tail_8 : (R1.drop 208).all (fun c => !nopt 10 c) = true := all_next R1 (fun c => !nopt 10 c) 208 2 p8 tail_9
lemma tail_7 : (R1.drop 206).all (fun c => !nopt 10 c) = true := all_next R1 (fun c => !nopt 10 c) 206 2 p7 tail_8
lemma tail_6 : (R1.drop 204).all (fun c => !nopt 10 c) = true := all_next R1 (fun c => !nopt 10 c) 204 2 p6 tail_7
lemma tail_5 : (R1.drop 202).all (fun c => !nopt 10 c) = true := all_next R1 (fun c => !nopt 10 c) 202 2 p5 tail_6
lemma tail_4 : (R1.drop 200).all (fun c => !nopt 10 c) = true := all_next R1 (fun c => !nopt 10 c) 200 2 p4 tail_5
lemma tail_3 : (R1.drop 199).all (fun c => !nopt 10 c) = true := all_next R1 (fun c => !nopt 10 c) 199 1 p3 tail_4
lemma tail_2 : (R1.drop 197).all (fun c => !nopt 10 c) = true := all_next R1 (fun c => !nopt 10 c) 197 2 p2 tail_3
lemma tail_1 : (R1.drop 148).all (fun c => !nopt 10 c) = true := all_next R1 (fun c => !nopt 10 c) 148 49 p1 tail_2
lemma leaf_ok : R1.all (fun c => !nopt 10 c) = true := all_first R1 (fun c => !nopt 10 c) 148 (by simpa using p0) tail_1
lemma roots_ok : ROOTS.all (fun l => !nopt 11 l) = true := expand_refute 9 ROOTS ng0 leaf_ok
lemma roots_no_live : ∀ l ∈ ROOTS, l.Nodup → ¬ live bopP uopP M60 11 l.toFinset := by
  intro l hl hnd hlive; have h1 := nopt_complete 11 l hnd hlive
  have h2 := List.all_eq_true.mp roots_ok l hl; rw [h1] at h2; exact Bool.noConfusion h2

theorem refute_core (C : Circuit) (hF : ∀ g ∈ C.gates, okGateN g) (hs : C.size ≤ 11)
    (hrep : PEqualNP.Represents.Represents (fun u v : Fin 6 => (1547314153 : ℕ).testBit (6 * u.val + v.val)) C) : False := by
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
end PEqualNP.Outside.L_meta_130738

theorem PEqualNP.Outside.L_meta_130738 : ((∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.NotBracket.notCount C ≤ 1 →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 1547314153 (6 * i.val + j.val)) C →
  12 ≤ C.size)) := by
  intro C hC _ _ hrep
  by_contra hlt
  exact PEqualNP.Outside.L_meta_130738.refute_core C (fun g hg => ⟨(hC g hg).1, (hC g hg).2, by simp [PEqualNP.Outside.L_meta_130738.NT]⟩) (by omega) hrep
