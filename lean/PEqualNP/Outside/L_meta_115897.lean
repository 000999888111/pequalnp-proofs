import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_115897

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

def P : ℕ := 136
def M60 : ℕ := 0xffffffffffffffffffffffffffffffffff
def P60 : ℕ := 0x10000000000000000000000000000000000
def M2 : ℕ := 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
def NGOAL : ℕ := 0xffffffffffffffffffffffffffffffffff0000000000000000000000000000000000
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

def bOneS (d : Bool) (maxNext sz : ℕ) (next : List ℕ → Bool) (ws : List ℕ)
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

def anyP (d : Bool) (maxNext sz w base sa sb : ℕ) : Bool :=
  orB (Bool.rec false (Nat.beq (Nat.lor (nsep d w) base) M60) (Nat.ble (Nat.sub sz 1) maxNext))
    (orB (Bool.rec false
        (orB (Nat.beq (Nat.lor (Nat.lor (nsep d w) base) sa) M60) (Nat.beq (Nat.lor (Nat.lor (nsep d w) base) sb) M60))
        (Nat.ble sz maxNext))
      (Nat.ble (Nat.succ sz) maxNext))

def bOne (d : Bool) (maxNext sz : ℕ) (next : List ℕ → Bool) (ws : List ℕ)
    (a b sa sb base : ℕ) (pre mid post : List ℕ) (w : ℕ) : Bool :=
  Bool.rec false (bOneS d maxNext sz next ws a b sa sb base pre mid post w) (anyP d maxNext sz w base sa sb)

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

theorem bOneS_eq (d : Bool) (maxNext sz : ℕ) (next : List ℕ → Bool) (ws : List ℕ)
    (a b sa sb base : ℕ) (pre mid post : List ℕ) (w : ℕ) :
    bOneS d maxNext sz next ws a b sa sb base pre mid post w =
      (kidsBOne d maxNext sz ws a b sa sb base (rOf pre mid post) w).any next := by
  unfold bOneS kidsBOne rOf
  simp only [brec, frc_eq, revK_eq, insK_eq, orB_eq, callChk_eq]
  cases isFresh w ws
  · simp
  · simp only [↓reduceIte, List.any_append]
    cases d <;>
    (cases Nat.ble (Nat.sub sz 1) maxNext <;> cases Nat.beq (Nat.lor (nsep _ w) base) M60 <;>
     cases Nat.ble sz maxNext <;> cases Nat.beq (Nat.lor (Nat.lor (nsep _ w) base) sa) M60 <;>
     cases Nat.beq (Nat.lor (Nat.lor (nsep _ w) base) sb) M60 <;>
     cases Nat.ble (Nat.succ sz) maxNext <;> simp [Bool.or_assoc])

theorem bOne_eq (d : Bool) (maxNext sz : ℕ) (next : List ℕ → Bool) (ws : List ℕ)
    (a b sa sb base : ℕ) (pre mid post : List ℕ) (w : ℕ) :
    bOne d maxNext sz next ws a b sa sb base pre mid post w =
      (kidsBOne d maxNext sz ws a b sa sb base (rOf pre mid post) w).any next := by
  unfold bOne
  rw [bOneS_eq]
  cases h : anyP d maxNext sz w base sa sb
  · show false = _
    revert h
    unfold anyP kidsBOne
    simp only [orB_eq, brec]
    cases isFresh w ws
    · simp
    · cases Nat.ble (Nat.sub sz 1) maxNext <;> cases Nat.beq (Nat.lor (nsep d w) base) M60 <;>
      cases Nat.ble sz maxNext <;> cases Nat.beq (Nat.lor (Nat.lor (nsep d w) base) sa) M60 <;>
      cases Nat.beq (Nat.lor (Nat.lor (nsep d w) base) sb) M60 <;>
      cases Nat.ble (Nat.succ sz) maxNext <;> simp
  · rfl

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
    ∃ c ∈ kidsL (k + 1) ws, c.Nodup ∧ live bopP uopP M60 (k + 1) c.toFinset ∧
      (∀ Q : ℕ → Prop, (∀ w ∈ ws, Q w) → (∀ a b, Q a → Q b → ∀ z ∈ bopP a b, Q z) →
        (∀ a, Q a → ∀ z ∈ uopP a, Q z) → ∀ w ∈ c, Q w) := by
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
        ∃ c ∈ outerKids d (k + 2) ws.length ws ws [] 0, c.Nodup ∧ live bopP uopP M60 (k + 1) c.toFinset ∧
          (∀ Q : ℕ → Prop, (∀ w ∈ ws, Q w) → (∀ a b, Q a → Q b → ∀ z ∈ bopP a b, Q z) →
            (∀ a, Q a → ∀ z ∈ uopP a, Q z) → ∀ w ∈ c, Q w) := by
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
      have hQ : ∀ Q : ℕ → Prop, (∀ w ∈ ws, Q w) → (∀ a b, Q a → Q b → ∀ z ∈ bopP a b, Q z) →
          (∀ a, Q a → ∀ z ∈ uopP a, Q z) → ∀ w ∈ c, Q w := by
        intro Q hQw hQb _ w hw
        have hw' : w ∈ insert z rest := by rw [← hfc]; exact List.mem_toFinset.mpr hw
        rcases Finset.mem_insert.mp hw' with hwz | hwr
        · rw [hwz]; exact hQb a b (hQw a (by rw [hws]; simp)) (hQw b (by rw [hws]; simp)) z hz'
        · exact hQw w (List.mem_toFinset.mp (by rw [hset]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hwr)))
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
      exact ⟨c, hmem, hnc, hlive_c, hQ⟩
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
      · obtain ⟨c, hc, hrest⟩ := go hws hs hz (fun _ _ hfc => ncuts1_of_live (hfc ▸ tail))
        exact ⟨c, List.mem_append_left _ hc, hrest⟩
      · obtain ⟨c, hc, hrest⟩ := go hws (by rw [hs, Finset.insert_comm]) (bopP_comm a b ▸ hz) (fun _ _ hfc => ncuts1_of_live (hfc ▸ tail))
        exact ⟨c, List.mem_append_left _ hc, hrest⟩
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
    have hQ : ∀ Q : ℕ → Prop, (∀ w ∈ ws, Q w) → (∀ a b, Q a → Q b → ∀ z ∈ bopP a b, Q z) →
        (∀ a, Q a → ∀ z ∈ uopP a, Q z) → ∀ w ∈ c, Q w := by
      intro Q hQw _ hQu w hw
      have hw' : w ∈ insert (M2 ^^^ a) rest := by rw [← hfc]; exact List.mem_toFinset.mpr hw
      rcases Finset.mem_insert.mp hw' with hwz | hwr
      · rw [hwz]; exact hQu a (hQw a (List.mem_toFinset.mp ha)) (M2 ^^^ a) hz
      · exact hQw w (List.mem_toFinset.mp (by rw [hs]; exact Finset.mem_insert_of_mem hwr))
    exact ⟨c, List.mem_append_right _ hmem_un, hnc, hlive_c, hQ⟩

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
        obtain ⟨c, hc, hnc, hlc, _⟩ := step_kidsL hn h hg
        exact ⟨c, hc, ih c hnc hlc⟩

section Tight

lemma hPv : P = 136 := rfl

def Cons (w : ℕ) : Prop :=
  ∀ r, r < P → (w.testBit r = w.testBit (r % 8)) ∧ (w.testBit (P + r) = w.testBit (P + r / 8 * 8))

def consB (w : ℕ) : Bool :=
  (List.range P).all (fun r => (w.testBit r == w.testBit (r % 8)) && (w.testBit (P + r) == w.testBit (P + r / 8 * 8)))

theorem cons_of_consB {w : ℕ} (h : consB w = true) : Cons w := by
  intro r hr
  have h1 := List.all_eq_true.mp h r (List.mem_range.mpr hr)
  simpa using h1

theorem cons_bop {a b z : ℕ} (ha : Cons a) (hb : Cons b) (hz : z ∈ bopP a b) : Cons z := by
  have hzop := (Finset.mem_filter.mp hz).1
  simp only [Finset.mem_insert, Finset.mem_singleton] at hzop
  intro r hr
  rcases hzop with rfl | rfl
  · exact ⟨by rw [Nat.testBit_land, Nat.testBit_land, (ha r hr).1, (hb r hr).1],
           by rw [Nat.testBit_land, Nat.testBit_land, (ha r hr).2, (hb r hr).2]⟩
  · exact ⟨by rw [Nat.testBit_lor, Nat.testBit_lor, (ha r hr).1, (hb r hr).1],
           by rw [Nat.testBit_lor, Nat.testBit_lor, (ha r hr).2, (hb r hr).2]⟩

def twosGo (ws : List ℕ) : ℕ → ℕ → ℕ :=
  List.rec (motive := fun _ => ℕ → ℕ → ℕ) (fun _ tw => tw)
    (fun w _ ih on tw => ih (Nat.lor on (nsep0 w)) (Nat.lor tw (Nat.land on (nsep0 w)))) ws

theorem twosGo_cons (x : ℕ) (tl : List ℕ) (on tw : ℕ) :
    twosGo (x :: tl) on tw = twosGo tl (on ||| nsep0 x) (tw ||| (on &&& nsep0 x)) := rfl

theorem twosGo_spec : ∀ (ws : List ℕ) (on tw r : ℕ), (twosGo ws on tw).testBit r = false →
    tw.testBit r = false ∧ (on.testBit r = true → ∀ w ∈ ws, (nsep0 w).testBit r = false) ∧
    (∀ w ∈ ws, ∀ w' ∈ ws, (nsep0 w).testBit r = true → (nsep0 w').testBit r = true → w = w') := by
  intro ws; induction ws with
  | nil =>
    intro on tw r h
    exact ⟨h, fun _ w hw => absurd hw List.not_mem_nil, fun w hw => absurd hw List.not_mem_nil⟩
  | cons x tl ih =>
    intro on tw r h
    rw [twosGo_cons] at h
    obtain ⟨h1, h2, h3⟩ := ih _ _ r h
    rw [Nat.testBit_lor, Nat.testBit_land, Bool.or_eq_false_iff] at h1
    rw [Nat.testBit_lor] at h2
    refine ⟨h1.1, ?_, ?_⟩
    · intro hon w hw
      rcases List.mem_cons.mp hw with e | hw1
      · rw [e]; have h4 := h1.2; rw [hon, Bool.true_and] at h4; exact h4
      · exact h2 (by rw [hon]; rfl) w hw1
    · intro w hw w' hw' hs hs'
      rcases List.mem_cons.mp hw with e1 | hw1 <;> rcases List.mem_cons.mp hw' with e2 | hw2
      · rw [e1, e2]
      · rw [e1] at hs; have h4 := h2 (by rw [hs]; simp) w' hw2; rw [hs'] at h4; exact Bool.noConfusion h4
      · rw [e2] at hs'; have h4 := h2 (by rw [hs']; simp) w hw1; rw [hs] at h4; exact Bool.noConfusion h4
      · exact h3 w hw1 w' hw2 hs hs'

def twos (ws : List ℕ) : ℕ := twosGo ws 0 0

def orsh (sh : List ℕ) : ℕ → ℕ :=
  List.rec (motive := fun _ => ℕ → ℕ) (fun x => x)
    (fun s _ ih x => ih (Nat.lor x (Nat.shiftRight x s))) sh

theorem orsh_cons (s : ℕ) (t : List ℕ) (x : ℕ) : orsh (s :: t) x = orsh t (x ||| (x >>> s)) := rfl

theorem orsh_spec : ∀ (sh : List ℕ) (x i : ℕ), (orsh sh x).testBit i = true →
    ∃ e, e ≤ sh.sum ∧ x.testBit (i + e) = true := by
  intro sh; induction sh with
  | nil => intro x i h; exact ⟨0, Nat.zero_le _, h⟩
  | cons s t ih =>
    intro x i h
    rw [orsh_cons] at h
    obtain ⟨e, he, hb⟩ := ih _ _ h
    rw [Nat.testBit_lor, Nat.testBit_shiftRight, Bool.or_eq_true] at hb
    rcases hb with hb | hb
    · exact ⟨e, by rw [List.sum_cons]; omega, hb⟩
    · exact ⟨s + e, by rw [List.sum_cons]; omega, by rw [show i + (s + e) = s + (i + e) by omega]; exact hb⟩

theorem orsh_spec_dvd (d : ℕ) : ∀ (sh : List ℕ), (∀ s ∈ sh, d ∣ s) → ∀ (x i : ℕ),
    (orsh sh x).testBit i = true → ∃ e, d ∣ e ∧ x.testBit (i + e) = true := by
  intro sh; induction sh with
  | nil => intro _ x i h; exact ⟨0, Nat.dvd_zero _, h⟩
  | cons s t ih =>
    intro hd x i h
    rw [orsh_cons] at h
    obtain ⟨e, he, hb⟩ := ih (fun s' hs' => hd s' (List.mem_cons_of_mem _ hs')) _ _ h
    rw [Nat.testBit_lor, Nat.testBit_shiftRight, Bool.or_eq_true] at hb
    rcases hb with hb | hb
    · exact ⟨e, he, hb⟩
    · exact ⟨s + e, Nat.dvd_add (hd s List.mem_cons_self) he, by rw [show i + (s + e) = s + (i + e) by omega]; exact hb⟩

def SHR : List ℕ := [1,2,4]
def SHC : List ℕ := [8,16,32,64,8]
def LM : ℕ := 0x101010101010101010101010101010101
lemma hSHR : SHR.sum ≤ 7 := by decide
lemma hSHC : ∀ s ∈ SHC, 8 ∣ s := by decide
lemma hLMb : (List.range P).all (fun i => !(LM.testBit i) || Nat.beq (i % 8) 0) = true := by decide +kernel
lemma hLMlt : LM < 2 ^ P := by rw [← hP60_def]; decide +kernel

def sgB (u : ℕ) : ℕ := Nat.lor (Nat.land (orsh SHR u) LM) (Nat.shiftLeft (orsh SHC u) P)

def sgZ (u : ℕ) : ℕ := Bool.rec (sgB u) 0 (Nat.beq u 0)

def sg (nu w : ℕ) : ℕ := sgZ (Nat.land (nsep0 w) nu)

theorem sg_cases (nu w : ℕ) : sg nu w = 0 ∨
    sg nu w = ((orsh SHR ((nsep0 w) &&& nu)) &&& LM) ||| ((orsh SHC ((nsep0 w) &&& nu)) <<< P) := by
  unfold sg sgZ
  cases Nat.beq (Nat.land (nsep0 w) nu) 0
  · right; rfl
  · left; rfl

theorem sg_low {nu w i : ℕ} (hi : i < P) (h : (sg nu w).testBit i = true) :
    ∃ r, r < P ∧ r / 8 = i / 8 ∧ ((nsep0 w) &&& nu).testBit r = true := by
  rcases sg_cases nu w with h0 | h0
  · rw [h0, Nat.zero_testBit] at h; exact Bool.noConfusion h
  rw [h0, Nat.testBit_lor, Nat.testBit_shiftLeft] at h
  have hge : decide (i ≥ P) = false := by simp; omega
  rw [hge, Bool.false_and, Bool.or_false, Nat.testBit_land, Bool.and_eq_true] at h
  obtain ⟨e, he, hb⟩ := orsh_spec SHR _ i h.1
  have hlm := List.all_eq_true.mp hLMb i (List.mem_range.mpr hi)
  rw [h.2] at hlm
  have him : i % 8 = 0 := by simpa using hlm
  have hsr := hSHR
  have hb2 := hb
  rw [Nat.testBit_land, Bool.and_eq_true, testBit_nsep0] at hb2
  have hrP : i + e < P := by
    have h5 := hb2.1; simp only [Bool.and_eq_true, decide_eq_true_eq] at h5; exact h5.1
  exact ⟨i + e, hrP, by omega, hb⟩

theorem sg_high {nu w j : ℕ} (h : (sg nu w).testBit (P + j) = true) :
    ∃ r, r < P ∧ r % 8 = j % 8 ∧ ((nsep0 w) &&& nu).testBit r = true := by
  rcases sg_cases nu w with h0 | h0
  · rw [h0, Nat.zero_testBit] at h; exact Bool.noConfusion h
  rw [h0, Nat.testBit_lor, Nat.testBit_shiftLeft, Nat.testBit_land] at h
  have hlm : LM.testBit (P + j) = false :=
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hLMlt (Nat.pow_le_pow_right (by decide) (Nat.le_add_right P j)))
  have hge : decide (P + j ≥ P) = true := by simp
  rw [hlm, Bool.and_false, Bool.false_or, hge, Bool.true_and, Nat.add_sub_cancel_left] at h
  obtain ⟨e, ⟨c, rfl⟩, hb⟩ := orsh_spec_dvd 8 SHC hSHC _ j h
  have hb2 := hb
  rw [Nat.testBit_land, Bool.and_eq_true, testBit_nsep0] at hb2
  have hrP : j + 8 * c < P := by
    have h5 := hb2.1; simp only [Bool.and_eq_true, decide_eq_true_eq] at h5; exact h5.1
  exact ⟨j + 8 * c, hrP, by omega, hb⟩

def confV (v : ℕ) : Bool :=
  Bool.rec (Bool.rec true false (Nat.beq (Nat.shiftRight v P) 0)) false (Nat.beq (Nat.mod v P60) 0)

def conf (x y : ℕ) : Bool := confV (Nat.land x y)

theorem conf_true {x y : ℕ} (h : conf x y = true) :
    (∃ i, i < P ∧ x.testBit i = true ∧ y.testBit i = true) ∧
    (∃ j, x.testBit (P + j) = true ∧ y.testBit (P + j) = true) := by
  unfold conf confV at h
  cases hb1 : Nat.beq (Nat.mod (Nat.land x y) P60) 0
  · cases hb2 : Nat.beq (Nat.shiftRight (Nat.land x y) P) 0
    · have n1 : (x &&& y) % 2 ^ P ≠ 0 := by rw [← hP60_def]; exact Nat.ne_of_beq_eq_false hb1
      have n2 : (x &&& y) >>> P ≠ 0 := Nat.ne_of_beq_eq_false hb2
      obtain ⟨i, hi⟩ := Nat.exists_testBit_of_ne_zero n1
      obtain ⟨j, hj⟩ := Nat.exists_testBit_of_ne_zero n2
      rw [Nat.testBit_mod_two_pow, Nat.testBit_land] at hi
      rw [Nat.testBit_shiftRight, Nat.testBit_land] at hj
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hi hj
      exact ⟨⟨i, hi.1, hi.2.1, hi.2.2⟩, ⟨j, hj.1, hj.2⟩⟩
    · rw [hb1, hb2] at h; exact Bool.noConfusion h
  · rw [hb1] at h; exact Bool.noConfusion h

theorem cons_uop {a z : ℕ} (ha : Cons a) (hz : z ∈ uopP a) : Cons z := by
  unfold uopP at hz
  split at hz
  · have hz' := (Finset.mem_filter.mp hz).1
    rw [Finset.mem_singleton] at hz'
    subst hz'
    intro r hr
    have h1 : r % 8 ≤ r := Nat.mod_le _ _
    have h2 : r / 8 * 8 ≤ r := Nat.div_mul_le_self r 8
    have e1 : M2.testBit r = true := by rw [testBit_M2]; exact decide_eq_true (by omega)
    have e2 : M2.testBit (r % 8) = true := by rw [testBit_M2]; exact decide_eq_true (by omega)
    have e3 : M2.testBit (P + r) = true := by rw [testBit_M2]; exact decide_eq_true (by omega)
    have e4 : M2.testBit (P + r / 8 * 8) = true := by rw [testBit_M2]; exact decide_eq_true (by omega)
    exact ⟨by rw [Nat.testBit_xor, Nat.testBit_xor, e1, e2, (ha r hr).1],
           by rw [Nat.testBit_xor, Nat.testBit_xor, e3, e4, (ha r hr).2]⟩
  · simp at hz

abbrev Sp (x r : ℕ) : Prop := x.testBit r = true ∧ x.testBit (P + r) = false

def Uq (s : Finset ℕ) (x r : ℕ) : Prop := r < P ∧ Sp x r ∧ ∀ w ∈ s, Sp w r → w = x

def Cf (s : Finset ℕ) (x y : ℕ) : Prop :=
  ∃ r1 r2 r3 r4, Uq s x r1 ∧ Uq s y r2 ∧ Uq s x r3 ∧ Uq s y r4 ∧
    r1 / 8 = r2 / 8 ∧ r3 % 8 = r4 % 8

theorem Cf_symm {s : Finset ℕ} {x y : ℕ} (h : Cf s x y) : Cf s y x := by
  obtain ⟨r1, r2, r3, r4, h1, h2, h3, h4, e1, e2⟩ := h
  exact ⟨r2, r1, r4, r3, h2, h1, h4, h3, e1.symm, e2.symm⟩

theorem live_sp {k : ℕ} {s : Finset ℕ} (h : live bopP uopP M60 k s) (htg : NT = false ∨ s.card = k + 1)
    {r : ℕ} (hr : r < P) : ∃ w ∈ s, Sp w r := by
  have hgd : Sp M60 r := by
    refine ⟨?_, ?_⟩
    · rw [testBit_M60]; simp [hr]
    · rw [testBit_M60]; simp
  rcases htg with hnt | hc
  · exact live_separates (fun w => Sp w r) hgd (fun a b z hz hd => bopP_mon r a b z hz hd)
      (fun a z hz _ => by simp [uopP, hnt] at hz) h
  · exact live_tight (fun w => Sp w r) hgd (fun a b z hz hd => bopP_mon r a b z hz hd) h hc

theorem uq_keep {rest : Finset ℕ} {a b z w r : ℕ} (hz : z ∈ bopP a b) (hwa : w ≠ a) (hwb : w ≠ b)
    (h : Uq (insert a (insert b rest)) w r) : Uq (insert z rest) w r := by
  obtain ⟨hr, hsp, hu⟩ := h
  refine ⟨hr, hsp, fun v hv hvs => ?_⟩
  rcases Finset.mem_insert.mp hv with rfl | hv
  · rcases bopP_mon r a b v hz hvs with h1 | h1
    · exact absurd (hu a (by simp) h1).symm hwa
    · exact absurd (hu b (by simp) h1).symm hwb
  · exact hu v (by simp [hv]) hvs

theorem uq_drop {k : ℕ} {rest : Finset ℕ} {a b z r : ℕ}
    (tail : live bopP uopP M60 k (insert z rest)) (htg : NT = false ∨ (insert z rest).card = k + 1) (har : a ∉ rest)
    (h : Uq (insert a (insert b rest)) a r) : Uq (insert z rest) z r := by
  obtain ⟨hr, _, hu⟩ := h
  obtain ⟨w, hw, hws⟩ := live_sp tail htg hr
  have hwz : w = z := by
    rcases Finset.mem_insert.mp hw with e | hw'
    · exact e
    · exact absurd ((hu w (by simp [hw']) hws) ▸ hw') har
  refine ⟨hr, hwz ▸ hws, fun v hv hvs => ?_⟩
  rcases Finset.mem_insert.mp hv with e | hv'
  · exact e
  · exact absurd ((hu v (by simp [hv']) hvs) ▸ hv') har

theorem cf_keep {rest : Finset ℕ} {a b z x y : ℕ} (hz : z ∈ bopP a b) (hxa : x ≠ a) (hxb : x ≠ b)
    (hya : y ≠ a) (hyb : y ≠ b) (h : Cf (insert a (insert b rest)) x y) : Cf (insert z rest) x y := by
  obtain ⟨r1, r2, r3, r4, h1, h2, h3, h4, e1, e2⟩ := h
  exact ⟨r1, r2, r3, r4, uq_keep hz hxa hxb h1, uq_keep hz hya hyb h2, uq_keep hz hxa hxb h3,
    uq_keep hz hya hyb h4, e1, e2⟩

theorem cf_drop {k : ℕ} {rest : Finset ℕ} {a b z y : ℕ} (hz : z ∈ bopP a b)
    (tail : live bopP uopP M60 k (insert z rest)) (htg : NT = false ∨ (insert z rest).card = k + 1)
    (har : a ∉ rest) (hya : y ≠ a) (hyb : y ≠ b)
    (h : Cf (insert a (insert b rest)) a y) : Cf (insert z rest) z y := by
  obtain ⟨r1, r2, r3, r4, h1, h2, h3, h4, e1, e2⟩ := h
  exact ⟨r1, r2, r3, r4, uq_drop tail htg har h1, uq_keep hz hya hyb h2, uq_drop tail htg har h3,
    uq_keep hz hya hyb h4, e1, e2⟩

theorem cf_both {k : ℕ} {rest : Finset ℕ} {a b z : ℕ} (hab : a ≠ b) (hz : z ∈ bopP a b)
    (tail : live bopP uopP M60 k (insert z rest)) (htg : NT = false ∨ (insert z rest).card = k + 1)
    (har : a ∉ rest) (hcb : Cons b)
    (h : Cf (insert a (insert b rest)) a b) : False := by
  obtain ⟨r1, r2, r3, r4, h1, h2, h3, h4, e1, e2⟩ := h
  have z1 : Sp z r1 := (uq_drop tail htg har h1).2.1
  have z3 : Sp z r3 := (uq_drop tail htg har h3).2.1
  have nb1 : ¬ Sp b r1 := fun hs => hab (h1.2.2 b (by simp) hs).symm
  have nb3 : ¬ Sp b r3 := fun hs => hab (h3.2.2 b (by simp) hs).symm
  have sb2 : Sp b r2 := h2.2.1
  have sb4 : Sp b r4 := h4.2.1
  have hzop := (Finset.mem_filter.mp hz).1
  simp only [Finset.mem_insert, Finset.mem_singleton] at hzop
  rcases hzop with rfl | rfl
  · have hb1 : b.testBit r1 = true := by
      have := z1.1; rw [Nat.testBit_land, Bool.and_eq_true] at this; exact this.2
    have hb1' : b.testBit (P + r1) = true := by
      cases hh : b.testBit (P + r1)
      · exact absurd ⟨hb1, hh⟩ nb1
      · rfl
    have c1 := (hcb r1 h1.1).2
    have c2 := (hcb r2 h2.1).2
    rw [c1, e1, ← c2, sb2.2] at hb1'
    exact Bool.noConfusion hb1'
  · have hb3' : b.testBit (P + r3) = false := by
      have := z3.2; rw [Nat.testBit_lor, Bool.or_eq_false_iff] at this; exact this.2
    have hb3 : b.testBit r3 = false := by
      cases hh : b.testBit r3
      · rfl
      · exact absurd ⟨hh, hb3'⟩ nb3
    have c3 := (hcb r3 h3.1).1
    have c4 := (hcb r4 h4.1).1
    rw [c3, e2, ← c4, sb4.1] at hb3
    exact Bool.noConfusion hb3

theorem cnt_s (rest : Finset ℕ) (a b : ℕ) :
    (insert a (insert b rest)).card ≤
      rest.card + (if a ∈ rest then 0 else 1) + (if b ∈ rest then 0 else 1) := by
  have h1 := Finset.card_insert_le a (insert b rest)
  have h2 := Finset.card_insert_le b rest
  split_ifs with ha hb hb
  · rw [Finset.insert_eq_of_mem (Finset.mem_insert_of_mem ha), Finset.insert_eq_of_mem hb]; omega
  · rw [Finset.insert_eq_of_mem (Finset.mem_insert_of_mem ha)]; omega
  · rw [Finset.insert_eq_of_mem hb] at h1 ⊢; omega
  · omega

theorem cnt_q (Q : Finset ℕ) (a b : ℕ) :
    Q.card ≤ ((Q.erase a).erase b).card + (if a ∈ Q then 1 else 0) + (if b ∈ Q then 1 else 0) := by
  have h1 : Q.card ≤ (Q.erase a).card + (if a ∈ Q then 1 else 0) := by
    split_ifs with h
    · exact (Finset.card_erase_add_one h).ge
    · rw [Finset.erase_eq_of_notMem h]; omega
  have h2 : (Q.erase a).card ≤ ((Q.erase a).erase b).card + (if b ∈ Q then 1 else 0) := by
    by_cases h : b ∈ Q.erase a
    · have h3 := Finset.card_erase_add_one h
      have hb : b ∈ Q := Finset.mem_of_mem_erase h
      rw [if_pos hb]; omega
    · rw [Finset.erase_eq_of_notMem h]; split_ifs <;> omega
  omega

theorem clique_bound : ∀ k (s : Finset ℕ), live bopP uopP M60 k s → (NT = false ∨ s.card = k + 1) →
    (∀ w ∈ s, Cons w) →
    ∀ Q : Finset ℕ, Q ⊆ s → (∀ x ∈ Q, ∀ y ∈ Q, x ≠ y → Cf s x y) → Q.card + s.card ≤ k + 2 := by
  intro k; induction k with
  | zero =>
    intro s h _ _ Q hQ _; change s = {M60} at h; subst h
    have h1 := Finset.card_le_card hQ
    rw [Finset.card_singleton] at h1 ⊢; omega
  | succ k ih =>
    intro s h htg hcons Q hQ hcl
    rcases h with skip | ⟨a, _, b, _, hab, z, hz, hout, rest, rfl, tail⟩ | ⟨a, _, z, hz, hout, rest, rfl, tail⟩
    · have htg' : NT = false ∨ s.card = k + 1 := by
        rcases htg with h1 | h1
        · exact Or.inl h1
        · have := live_card skip; omega
      have := ih s skip htg' hcons Q hQ hcl; omega
    · have hzr : z ∉ rest := fun hm => hout (by simp [hm])
      have htg' : NT = false ∨ (insert z rest).card = k + 1 := by
        rcases htg with h1 | h1
        · exact Or.inl h1
        · right
          have ht := live_card tail; rw [Finset.card_insert_of_notMem hzr] at ht
          have h1' := Finset.card_insert_le a (insert b rest)
          have h2' := Finset.card_insert_le b rest
          rw [Finset.card_insert_of_notMem hzr]; omega
      have hcons' : ∀ w ∈ insert z rest, Cons w := by
        intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw
        · exact cons_bop (hcons a (by simp)) (hcons b (by simp)) hz
        · exact hcons w (by simp [hw])
      have hQ0 : ∀ w ∈ (Q.erase a).erase b, w ∈ rest ∧ w ≠ a ∧ w ≠ b ∧ w ∈ Q := by
        intro w hw
        obtain ⟨hwb, hw1⟩ := Finset.mem_erase.mp hw
        obtain ⟨hwa, hwQ⟩ := Finset.mem_erase.mp hw1
        have h3 := hQ hwQ
        simp only [Finset.mem_insert] at h3
        rcases h3 with e | e | e
        · exact absurd e hwa
        · exact absurd e hwb
        · exact ⟨e, hwa, hwb, hwQ⟩
      have hcl0 : ∀ x ∈ (Q.erase a).erase b, ∀ y ∈ (Q.erase a).erase b, x ≠ y →
          Cf (insert z rest) x y := by
        intro x hx y hy hxy
        obtain ⟨_, hxa, hxb, hxQ⟩ := hQ0 x hx
        obtain ⟨_, hya, hyb, hyQ⟩ := hQ0 y hy
        exact cf_keep hz hxa hxb hya hyb (hcl x hxQ y hyQ hxy)
      have hQ0sub : (Q.erase a).erase b ⊆ insert z rest :=
        fun w hw => Finset.mem_insert_of_mem (hQ0 w hw).1
      have hzQ0 : z ∉ (Q.erase a).erase b := fun hm => hzr (hQ0 z hm).1
      have hcs' : (insert z rest).card = rest.card + 1 := Finset.card_insert_of_notMem hzr
      have noz : ((Q.erase a).erase b).card + (rest.card + 1) ≤ k + 2 := by
        have h3 := ih _ tail htg' hcons' _ hQ0sub hcl0; rwa [hcs'] at h3
      have withz : (∀ x ∈ (Q.erase a).erase b, Cf (insert z rest) z x) →
          ((Q.erase a).erase b).card + 1 + (rest.card + 1) ≤ k + 2 := by
        intro hz'
        have hclz : ∀ x ∈ insert z ((Q.erase a).erase b), ∀ y ∈ insert z ((Q.erase a).erase b),
            x ≠ y → Cf (insert z rest) x y := by
          intro x hx y hy hxy
          rcases Finset.mem_insert.mp hx with rfl | hx' <;> rcases Finset.mem_insert.mp hy with rfl | hy'
          · exact absurd rfl hxy
          · exact hz' y hy'
          · exact Cf_symm (hz' x hx')
          · exact hcl0 x hx' y hy' hxy
        have h3 := ih _ tail htg' hcons' (insert z ((Q.erase a).erase b))
          (Finset.insert_subset_insert z (fun w hw => (hQ0 w hw).1)) hclz
        rwa [Finset.card_insert_of_notMem hzQ0, hcs'] at h3
      have za : a ∈ Q → a ∉ rest → ∀ x ∈ (Q.erase a).erase b, Cf (insert z rest) z x := by
        intro h1 h2 x hx
        obtain ⟨_, hxa, hxb, hxQ⟩ := hQ0 x hx
        exact cf_drop hz tail htg' h2 hxa hxb (hcl a h1 x hxQ (Ne.symm hxa))
      have zb : b ∈ Q → b ∉ rest → ∀ x ∈ (Q.erase a).erase b, Cf (insert z rest) z x := by
        intro h1 h2 x hx
        obtain ⟨_, hxa, hxb, hxQ⟩ := hQ0 x hx
        have h' : Cf (insert b (insert a rest)) b x := by
          rw [Finset.insert_comm]; exact hcl b h1 x hxQ (Ne.symm hxb)
        exact cf_drop (bopP_comm a b ▸ hz) tail htg' h2 hxb hxa h'
      have hs := cnt_s rest a b
      have hq := cnt_q Q a b
      by_cases haQ : a ∈ Q <;> by_cases hbQ : b ∈ Q <;> by_cases har : a ∈ rest <;>
        by_cases hbr : b ∈ rest <;>
        simp only [haQ, hbQ, har, hbr, if_true, if_false] at hs hq <;>
        first
          | omega
          | (have h3 := withz (za haQ har); omega)
          | (have h3 := withz (zb hbQ hbr); omega)
          | exact (cf_both hab hz tail htg' har (hcons b (by simp)) (hcl a haQ b hbQ hab)).elim
    · rcases htg with h1 | h1
      · exact absurd hz (by simp [uopP, h1])
      · exfalso
        have hzr : z ∉ rest := fun hm => hout (by simp [hm])
        have ht := live_card tail; rw [Finset.card_insert_of_notMem hzr] at ht
        have h1' := Finset.card_insert_le a rest; omega

theorem uq_of_bits {ws : List ℕ} {x r : ℕ} (hx : x ∈ ws) (hr : r < P)
    (hu : ((nsep0 x) &&& (M60 ^^^ twos ws)).testBit r = true) : Uq ws.toFinset x r := by
  rw [Nat.testBit_land, Nat.testBit_xor, testBit_M60, Bool.and_eq_true] at hu
  have hd : decide (r < P) = true := by simp [hr]
  rw [hd] at hu
  have htw : (twos ws).testBit r = false := by
    have h2 := hu.2; cases hb : (twos ws).testBit r
    · rfl
    · rw [hb] at h2; exact Bool.noConfusion h2
  have hsx : Sp x r := by
    have h1 := hu.1
    rw [testBit_nsep0, hd, Bool.true_and, Bool.and_eq_true] at h1
    exact ⟨h1.1, by simpa using h1.2⟩
  refine ⟨hr, hsx, fun w hw hws => ?_⟩
  have hso : (nsep0 w).testBit r = true := by rw [testBit_nsep0, hd, hws.1, hws.2]; rfl
  exact (twosGo_spec ws 0 0 r htw).2.2 w (List.mem_toFinset.mp hw) x hx hso hu.1

theorem cf_of_conf {ws : List ℕ} {x y : ℕ} (hx : x ∈ ws) (hy : y ∈ ws)
    (h : conf (sg (M60 ^^^ twos ws) x) (sg (M60 ^^^ twos ws) y) = true) : Cf ws.toFinset x y := by
  obtain ⟨⟨i, hi, hxi, hyi⟩, ⟨j, hxj, hyj⟩⟩ := conf_true h
  obtain ⟨r1, hr1, hrow1, hu1⟩ := sg_low hi hxi
  obtain ⟨r2, hr2, hrow2, hu2⟩ := sg_low hi hyi
  obtain ⟨r3, hr3, hcol3, hu3⟩ := sg_high hxj
  obtain ⟨r4, hr4, hcol4, hu4⟩ := sg_high hyj
  exact ⟨r1, r2, r3, r4, uq_of_bits hx hr1 hu1, uq_of_bits hy hr2 hu2, uq_of_bits hx hr3 hu3,
    uq_of_bits hy hr4 hu4, by omega, by omega⟩

theorem conf_comm (x y : ℕ) : conf x y = conf y x := by
  unfold conf; rw [land_eq, land_eq, Nat.and_comm]

def nbrs (s : ℕ) (l : List ℕ) : List ℕ :=
  List.rec (motive := fun _ => List ℕ) [] (fun y _ ih => Bool.rec ih (y :: ih) (conf s y)) l

theorem nbrs_eq (s : ℕ) (l : List ℕ) : nbrs s l = l.filter (fun y => conf s y) := by
  induction l with
  | nil => rfl
  | cons y tl ih =>
    change Bool.rec (motive := fun _ => List ℕ) (nbrs s tl) (y :: nbrs s tl) (conf s y) = _
    rw [brec, ih, List.filter_cons]

def clq : ℕ → List ℕ → Bool :=
  Nat.rec (motive := fun _ => List ℕ → Bool) (fun _ => true)
    (fun _ ihq l => List.rec (motive := fun _ => Bool) false
      (fun y tl ihl => Bool.rec ihl true (ihq (nbrs y tl))) l)

theorem clq_cons (q y : ℕ) (tl : List ℕ) :
    clq (q + 1) (y :: tl) = (clq q (nbrs y tl) || clq (q + 1) tl) := by
  change Bool.rec (motive := fun _ => Bool) (clq (q + 1) tl) true (clq q (nbrs y tl)) = _
  cases clq q (nbrs y tl) <;> rfl

theorem clq_spec : ∀ (q : ℕ) (l : List ℕ), clq q l = true →
    ∃ sub : List ℕ, sub.Sublist l ∧ sub.length = q ∧ sub.Pairwise (fun x y => conf x y = true) := by
  intro q; induction q with
  | zero => intro l _; exact ⟨[], List.nil_sublist l, rfl, List.Pairwise.nil⟩
  | succ q ihq =>
    intro l; induction l with
    | nil => intro h; exact Bool.noConfusion h
    | cons y tl ihl =>
      intro h; rw [clq_cons, Bool.or_eq_true] at h
      rcases h with h | h
      · obtain ⟨sub, hs, hl, hp⟩ := ihq _ h
        rw [nbrs_eq] at hs
        refine ⟨y :: sub, (hs.trans List.filter_sublist).cons₂ y, by simp [hl],
          List.pairwise_cons.mpr ⟨fun x hx => ?_, hp⟩⟩
        exact (List.mem_filter.mp (hs.subset hx)).2
      · obtain ⟨sub, hs, hl, hp⟩ := ihl h
        exact ⟨sub, hs.cons y, hl, hp⟩

def cSel (q s : ℕ) (acc : List ℕ) (ih : List ℕ → Bool) : Bool :=
  Bool.rec (Bool.rec (ih (s :: acc)) false (clq q (nbrs s acc))) (ih acc) (Nat.beq s 0)

def cGo (q nu : ℕ) (ws : List ℕ) : List ℕ → Bool :=
  List.rec (motive := fun _ => List ℕ → Bool) (fun _ => true)
    (fun w _ ih acc => cSel q (sg nu w) acc ih) ws

theorem cGo_cons (q nu w : ℕ) (tl acc : List ℕ) : cGo q nu (w :: tl) acc =
    (if Nat.beq (sg nu w) 0 = true then cGo q nu tl acc
     else if clq q (nbrs (sg nu w) acc) = true then false else cGo q nu tl (sg nu w :: acc)) := by
  change cSel q (sg nu w) acc (cGo q nu tl) = _
  unfold cSel; rw [brec, brec]

theorem cGo_false (q nu : ℕ) : ∀ (ws pre : List ℕ), cGo q nu ws (pre.map (sg nu)) = false →
    ∃ l : List ℕ, l.Sublist (ws.reverse ++ pre) ∧ l.length = q + 1 ∧
      l.Pairwise (fun x y => conf (sg nu x) (sg nu y) = true) := by
  intro ws; induction ws with
  | nil => intro pre h; exact Bool.noConfusion h
  | cons w tl ih =>
    intro pre h
    rw [cGo_cons] at h
    split_ifs at h with h0 h1
    · obtain ⟨l, hs, hl, hp⟩ := ih pre h
      refine ⟨l, ?_, hl, hp⟩
      rw [List.reverse_cons, List.append_assoc]
      exact hs.trans (List.append_sublist_append_left _ |>.mpr (List.sublist_append_right _ _))
    · obtain ⟨sub, hs, hl, hp⟩ := clq_spec q _ h1
      rw [nbrs_eq] at hs
      obtain ⟨l', hl', rfl⟩ := List.sublist_map_iff.mp (hs.trans List.filter_sublist)
      refine ⟨w :: l', ?_, by simpa using hl, List.pairwise_cons.mpr ⟨fun x hx => ?_, ?_⟩⟩
      · rw [List.reverse_cons, List.append_assoc]
        exact List.sublist_append_of_sublist_right (hl'.cons₂ w)
      · exact (List.mem_filter.mp (hs.subset (List.mem_map_of_mem hx))).2
      · exact List.pairwise_map.mp hp
    · obtain ⟨l, hs, hl, hp⟩ := ih (w :: pre) h
      refine ⟨l, ?_, hl, hp⟩
      rw [List.reverse_cons, List.append_assoc]; exact hs

theorem pw_all {R : ℕ → ℕ → Prop} (hs : ∀ x y, R x y → R y x) :
    ∀ l : List ℕ, l.Pairwise R → ∀ x ∈ l, ∀ y ∈ l, x ≠ y → R x y := by
  intro l; induction l with
  | nil => intro _ x hx; exact absurd hx List.not_mem_nil
  | cons a tl ih =>
    intro hp x hx y hy hxy
    obtain ⟨h1, h2⟩ := List.pairwise_cons.mp hp
    rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hy with rfl | hy'
    · exact absurd rfl hxy
    · exact h1 y hy'
    · exact hs _ _ (h1 x hx')
    · exact ih h2 x hx' y hy' hxy

def cTest (q : ℕ) (ws : List ℕ) : Bool := cGo q (Nat.xor M60 (twos ws)) ws []

theorem cTest_of_live {k q : ℕ} {ws : List ℕ} (hn : ws.Nodup)
    (h : live bopP uopP M60 k ws.toFinset) (htg : NT = false ∨ ws.length = k + 1) (hc : k + 2 ≤ q + ws.length)
    (hcons : ∀ w ∈ ws, Cons w) : cTest q ws = true := by
  cases hb : cTest q ws
  · exfalso
    have hb' : cGo q (M60 ^^^ twos ws) ws (([] : List ℕ).map (sg (M60 ^^^ twos ws))) = false := hb
    obtain ⟨l, hs, hl, hp⟩ := cGo_false q _ ws [] hb'
    rw [List.append_nil] at hs
    have hsub : ∀ x ∈ l, x ∈ ws := fun x hx => List.mem_reverse.mp (hs.subset hx)
    have hnd : l.Nodup := (List.nodup_reverse.mpr hn).sublist hs
    have hall : ∀ x ∈ l, ∀ y ∈ l, x ≠ y →
        conf (sg (M60 ^^^ twos ws) x) (sg (M60 ^^^ twos ws) y) = true :=
      pw_all (fun x y hxy => by rw [conf_comm]; exact hxy) l hp
    have hcl : ∀ x ∈ l.toFinset, ∀ y ∈ l.toFinset, x ≠ y → Cf ws.toFinset x y := by
      intro x hx y hy hxy
      have hx' := List.mem_toFinset.mp hx
      have hy' := List.mem_toFinset.mp hy
      exact cf_of_conf (hsub x hx') (hsub y hy') (hall x hx' y hy' hxy)
    have htg' : NT = false ∨ ws.toFinset.card = k + 1 := by
      rw [List.toFinset_card_of_nodup hn]; exact htg
    have h3 := clique_bound k ws.toFinset h htg' (fun w hw => hcons w (List.mem_toFinset.mp hw)) l.toFinset
      (fun x hx => List.mem_toFinset.mpr (hsub x (List.mem_toFinset.mp hx))) hcl
    rw [List.toFinset_card_of_nodup hnd, List.toFinset_card_of_nodup hn, hl] at h3
    omega
  · rfl

def tOK (k : ℕ) (c : List ℕ) : Bool :=
  Bool.rec (cTest (Nat.sub (Nat.succ (Nat.succ k)) (len c)) c)
    (Bool.rec true (cTest 1 c) (Nat.beq (len c) (Nat.succ k))) NT
def gnext (k : ℕ) (next : List ℕ → Bool) (c : List ℕ) : Bool := Bool.rec false (next c) (tOK k c)

theorem tOK_of_live {k : ℕ} {ws : List ℕ} (hn : ws.Nodup) (h : live bopP uopP M60 k ws.toFinset)
    (hcons : ∀ w ∈ ws, Cons w) : tOK k ws = true := by
  unfold tOK
  cases hnt : NT
  · show cTest (Nat.sub (Nat.succ (Nat.succ k)) (len ws)) ws = true
    apply cTest_of_live hn h (Or.inl hnt) _ hcons
    rw [len_eq]
    change k + 2 ≤ (k + 2 - ws.length) + ws.length
    omega
  · show Bool.rec true (cTest 1 ws) (Nat.beq (len ws) (Nat.succ k)) = true
    cases hb : Nat.beq (len ws) (Nat.succ k)
    · rfl
    · have hl : ws.length = k + 1 := by rw [← len_eq]; exact Nat.eq_of_beq_eq_true hb
      exact cTest_of_live hn h (Or.inr hl) (by omega) hcons

def noptG1 : ℕ → List ℕ → Bool :=
  Nat.rec (motive := fun _ => List ℕ → Bool)
    reach1
    (fun k ih ws => stepF (Nat.succ k) (gnext (Nat.succ k) ih) ws)

def noptG : ℕ → List ℕ → Bool
  | 0, ws => isGoal ws
  | k + 1, ws => noptG1 k ws

theorem gnext_true {k : ℕ} {next : List ℕ → Bool} {c : List ℕ} (h : gnext k next c = true) : next c = true := by
  unfold gnext at h
  cases ht : tOK k c
  · rw [ht] at h; exact Bool.noConfusion h
  · rw [ht] at h; exact h

theorem noptG_complete : ∀ k (ws : List ℕ), ws.Nodup → live bopP uopP M60 k ws.toFinset →
    (∀ w ∈ ws, Cons w) → noptG k ws = true := by
  intro k; induction k with
  | zero => intro ws hn h _; simp [noptG, isGoal_eq, singleton_list hn h]
  | succ k ih =>
    cases k with
    | zero => exact fun ws hn h _ => reach1_complete hn h
    | succ k =>
      intro ws hn h hcs
      change stepF (k + 1) (gnext (k + 1) (noptG (k + 1))) ws = true
      rw [stepF_eq, Bool.or_eq_true]
      by_cases hg : ws = [M60]
      · left; simp [hg]
      · right; rw [List.any_eq_true]
        obtain ⟨c, hc, hnc, hlc, hQ⟩ := step_kidsL hn h hg
        have hcc : ∀ w ∈ c, Cons w := hQ Cons hcs (fun a b ha hb z hz => cons_bop ha hb hz) (fun a ha z hz => cons_uop ha hz)
        refine ⟨c, hc, ?_⟩
        have h1 := ih c hnc hlc hcc
        unfold gnext
        rw [h1, tOK_of_live hnc hlc hcc]

theorem gnext_of_live {k : ℕ} {ws : List ℕ} (hn : ws.Nodup) (h : live bopP uopP M60 k ws.toFinset)
    (hcons : ∀ w ∈ ws, Cons w) : gnext k (noptG k) ws = true := by
  unfold gnext
  rw [noptG_complete k ws hn h hcons, tOK_of_live hn h hcons]

theorem expand_refuteG (k : ℕ) (L : List (List ℕ))
    (h1 : L.all (fun ws => !(ws == [M60])) = true)
    (h2 : (expand (k + 1) L).all (fun c => !gnext (k + 1) (noptG (k + 1)) c) = true) :
    L.all (fun ws => !noptG (k + 2) ws) = true := by
  rw [List.all_eq_true]; intro ws hws
  change !stepF (k + 1) (gnext (k + 1) (noptG (k + 1))) ws = true
  rw [stepF_eq]
  have hng : (ws == [M60]) = false := by simpa using List.all_eq_true.mp h1 ws hws
  rw [hng, Bool.false_or, Bool.not_eq_true']
  cases h : (kidsL (k + 1) ws).any (gnext (k + 1) (noptG (k + 1)))
  · rfl
  · exfalso
    obtain ⟨c, hc, hnc⟩ := List.any_eq_true.mp h
    have hm : c ∈ expand (k + 1) L := List.mem_flatMap.mpr ⟨ws, hws, hc⟩
    have h3 := List.all_eq_true.mp h2 c hm
    rw [hnc] at h3; exact Bool.noConfusion h3

theorem guard_all (k : ℕ) (L : List (List ℕ)) (h : L.all (fun c => !noptG k c) = true) :
    L.all (fun c => !gnext k (noptG k) c) = true := by
  rw [List.all_eq_true] at h ⊢
  intro c hc
  have h3 := h c hc
  cases hg : gnext k (noptG k) c
  · rfl
  · rw [gnext_true hg] at h3; exact Bool.noConfusion h3

theorem refute_filter (k : ℕ) (L : List (List ℕ))
    (h : (L.filter (tOK k)).all (fun c => !noptG k c) = true) :
    L.all (fun c => !gnext k (noptG k) c) = true := by
  rw [List.all_eq_true] at h ⊢
  intro c hc
  cases ht : tOK k c
  · unfold gnext; rw [ht]; rfl
  · have h3 := h c (List.mem_filter.mpr ⟨hc, ht⟩)
    cases hg : gnext k (noptG k) c
    · rfl
    · rw [gnext_true hg] at h3; exact Bool.noConfusion h3

def forceL (l : List ℕ) : (List ℕ → Bool) → Bool :=
  List.rec (motive := fun _ => (List ℕ → Bool) → Bool) (fun k => k [])
    (fun x _ ih k => frc x (fun v => ih (fun l2 => k (v :: l2)))) l

theorem forceL_eq : ∀ (l : List ℕ) (k : List ℕ → Bool), forceL l k = k l := by
  intro l; induction l with
  | nil => intro k; rfl
  | cons x xs ih =>
    intro k
    have h0 : forceL (x :: xs) k = frc x (fun v => forceL xs (fun l2 => k (v :: l2))) := rfl
    rw [h0, frc_eq, ih]

theorem unforce_all (k : ℕ) (L : List (List ℕ))
    (h : L.all (fun c => !forceL c (gnext k (noptG k))) = true) :
    L.all (fun c => !gnext k (noptG k) c) = true := by
  rw [List.all_eq_true] at h ⊢
  intro c hc
  have h3 := h c hc
  rw [forceL_eq] at h3; exact h3

end Tight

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

def applyPerm (π : List ℕ) (x : ℕ) : ℕ :=
  enc ((π.map fun i => x.testBit i) ++ (π.map fun i => x.testBit (P + i)))

def okPermPair (pp : List ℕ × List ℕ) : Bool :=
  Nat.beq pp.1.length P && Nat.beq pp.2.length P &&
  (List.range P).all (fun i =>
    Nat.ble (pp.1.getD i 0 + 1) P && Nat.ble (pp.2.getD i 0 + 1) P &&
    Nat.beq (pp.1.getD (pp.2.getD i 0) 0) i && Nat.beq (pp.2.getD (pp.1.getD i 0) 0) i)

lemma testBit_applyPerm {π : List ℕ} (hlen : π.length = P) (x r : ℕ) :
    (applyPerm π x).testBit r =
      if r < P then x.testBit (π.getD r 0)
      else if r < 2 * P then x.testBit (P + π.getD (r - P) 0)
      else false := by
  unfold applyPerm; rw [testBit_enc]
  simp only [List.getD_eq_getElem?_getD]
  by_cases h1 : r < P
  · simp only [h1, ↓reduceIte]
    have hlen1 : (π.map fun i => x.testBit i).length = P := by simp [hlen]
    rw [List.getElem?_append_left (by omega), List.getElem?_map, List.getElem?_eq_getElem (by omega)]
    simp
  · simp only [h1, ↓reduceIte]
    have hlen1 : (π.map fun i => x.testBit i).length = P := by simp [hlen]
    rw [List.getElem?_append_right (by omega), hlen1]
    by_cases h2 : r < 2 * P
    · simp only [h2, ↓reduceIte]
      rw [List.getElem?_map, List.getElem?_eq_getElem (by omega)]
      simp
    · simp only [h2, ↓reduceIte]
      rw [List.getElem?_eq_none (by simp [hlen]; omega)]; rfl

lemma applyPerm_zero {π : List ℕ} (hlen : π.length = P) : applyPerm π 0 = 0 := by
  apply Nat.eq_of_testBit_eq; intro r; rw [testBit_applyPerm hlen]; split_ifs <;> simp

lemma applyPerm_M2 {π : List ℕ} (hlen : π.length = P) (hbnd : ∀ i < P, π.getD i 0 < P) :
    applyPerm π M2 = M2 := by
  apply Nat.eq_of_testBit_eq; intro r; rw [testBit_applyPerm hlen]
  by_cases h1 : r < P
  · have := hbnd r h1
    have hlt1 : π.getD r 0 < 2 * P := by omega
    have hlt2 : r < 2 * P := by omega
    simp only [h1, ↓reduceIte, testBit_M2, hlt1, hlt2, decide_true]
  · by_cases h2 : r < 2 * P
    · have := hbnd (r - P) (by omega)
      have hlt1 : P + π.getD (r - P) 0 < 2 * P := by omega
      simp only [h1, h2, ↓reduceIte, testBit_M2, hlt1, decide_true]
    · simp only [h1, h2, ↓reduceIte, testBit_M2, decide_false]

lemma applyPerm_M60 {π : List ℕ} (hlen : π.length = P) (hbnd : ∀ i < P, π.getD i 0 < P) :
    applyPerm π M60 = M60 := by
  apply Nat.eq_of_testBit_eq; intro r; rw [testBit_applyPerm hlen]
  by_cases h1 : r < P
  · have hlt1 : π.getD r 0 < P := hbnd r h1
    simp only [h1, ↓reduceIte, testBit_M60, hlt1, decide_true]
  · by_cases h2 : r < 2 * P
    · have hnot : ¬ (P + π.getD (r - P) 0 < P) := by omega
      simp only [h1, h2, ↓reduceIte, testBit_M60, hnot, decide_false]
    · simp only [h1, h2, ↓reduceIte, testBit_M60, decide_false]

lemma applyPerm_and {π : List ℕ} (hlen : π.length = P) (a b : ℕ) :
    applyPerm π (a &&& b) = applyPerm π a &&& applyPerm π b := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_land, testBit_applyPerm hlen, testBit_applyPerm hlen, testBit_applyPerm hlen]
  split_ifs <;> simp

lemma applyPerm_or {π : List ℕ} (hlen : π.length = P) (a b : ℕ) :
    applyPerm π (a ||| b) = applyPerm π a ||| applyPerm π b := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_lor, testBit_applyPerm hlen, testBit_applyPerm hlen, testBit_applyPerm hlen]
  split_ifs <;> simp

lemma applyPerm_xorM2 {π : List ℕ} (hlen : π.length = P) (hbnd : ∀ i < P, π.getD i 0 < P) (a : ℕ) :
    applyPerm π (M2 ^^^ a) = M2 ^^^ applyPerm π a := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_xor, testBit_M2, testBit_applyPerm hlen, testBit_applyPerm hlen]
  by_cases h1 : r < P
  · have := hbnd r h1
    have hlt1 : π.getD r 0 < 2 * P := by omega
    have hlt2 : r < 2 * P := by omega
    simp only [h1, ↓reduceIte, Nat.testBit_xor, testBit_M2, hlt1, hlt2, decide_true]
  · by_cases h2 : r < 2 * P
    · have := hbnd (r - P) (by omega)
      have hlt1 : P + π.getD (r - P) 0 < 2 * P := by omega
      simp only [h1, h2, ↓reduceIte, Nat.testBit_xor, testBit_M2, hlt1, decide_true]
    · simp only [h1, h2, ↓reduceIte, decide_false, Bool.false_xor]

lemma okPermPair_elim {pp : List ℕ × List ℕ} (h : okPermPair pp = true) :
    pp.1.length = P ∧ pp.2.length = P ∧
    (∀ i < P, pp.1.getD i 0 < P ∧ pp.2.getD i 0 < P ∧
      pp.1.getD (pp.2.getD i 0) 0 = i ∧ pp.2.getD (pp.1.getD i 0) 0 = i) := by
  unfold okPermPair at h
  simp only [Bool.and_eq_true, Nat.beq_eq, List.all_eq_true, List.mem_range, Nat.ble_eq] at h
  refine ⟨h.1.1, h.1.2, fun i hi => ?_⟩
  have := h.2 i hi
  exact ⟨by omega, by omega, this.1.2, this.2⟩

lemma hpow2P_pos : 0 < 2 ^ (2 * P) := Nat.pos_of_ne_zero (by positivity)

lemma applyPerm_inv {pp : List ℕ × List ℕ} (h : okPermPair pp = true) {x : ℕ}
    (hx : x ≤ M2) : applyPerm pp.2 (applyPerm pp.1 x) = x := by
  obtain ⟨hl1, hl2, hall⟩ := okPermPair_elim h
  have hlt : x < 2 ^ (2 * P) := by have := hM2_def; have := hpow2P_pos; omega
  apply Nat.eq_of_testBit_eq; intro r
  rw [testBit_applyPerm hl2]
  by_cases h1 : r < P
  · obtain ⟨_, hb2, h12, _⟩ := hall r h1
    simp only [h1, ↓reduceIte, testBit_applyPerm hl1, hb2, h12]
  · by_cases h2 : r < 2 * P
    · obtain ⟨_, hb2, h12, _⟩ := hall (r - P) (by omega)
      simp only [h1, h2, ↓reduceIte, testBit_applyPerm hl1]
      have hnot : ¬ (P + pp.2.getD (r - P) 0 < P) := by omega
      have hlt2 : P + pp.2.getD (r - P) 0 < 2 * P := by omega
      simp only [hnot, hlt2, ↓reduceIte, Nat.add_sub_cancel_left, h12, Nat.add_sub_cancel' (Nat.le_of_not_lt h1)]
    · simp only [h1, h2, ↓reduceIte]
      symm; exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by omega) (Nat.le_of_not_lt h2)))

lemma bopP_le_M2 {a b z : ℕ} (ha : a ≤ M2) (hb : b ≤ M2) (hz : z ∈ bopP a b) : z ≤ M2 := by
  have hp := hpow2P_pos
  have ha' : a < 2 ^ (2 * P) := by rw [hM2_def] at ha; omega
  have hb' : b < 2 ^ (2 * P) := by rw [hM2_def] at hb; omega
  simp only [bopP, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
  have hlt : z < 2 ^ (2 * P) := by
    rcases hz.1 with rfl | rfl
    · exact Nat.and_lt_two_pow _ hb'
    · exact Nat.or_lt_two_pow ha' hb'
  rw [hM2_def]; omega

lemma uopP_le_M2 {a z : ℕ} (ha : a ≤ M2) (hz : z ∈ uopP a) : z ≤ M2 := by
  unfold uopP at hz; split at hz
  · simp only [Finset.mem_filter, Finset.mem_singleton] at hz
    have hp := hpow2P_pos
    have ha' : a < 2 ^ (2 * P) := by rw [hM2_def] at ha; omega
    have hm' : M2 < 2 ^ (2 * P) := by rw [hM2_def]; omega
    have hlt : z < 2 ^ (2 * P) := by rw [hz.1]; exact Nat.xor_lt_two_pow hm' ha'
    rw [hM2_def]; omega
  · simp at hz

theorem live_applyPerm {pp : List ℕ × List ℕ} (hp : okPermPair pp = true) :
    ∀ k (s : Finset ℕ), (∀ x ∈ s, x ≤ M2) → live bopP uopP M60 k s →
      live bopP uopP M60 k (s.image (applyPerm pp.1)) := by
  obtain ⟨hl1, _, hall⟩ := okPermPair_elim hp
  have hbnd : ∀ i < P, pp.1.getD i 0 < P := fun i hi => (hall i hi).1
  have hinj : ∀ x y, x ≤ M2 → y ≤ M2 → applyPerm pp.1 x = applyPerm pp.1 y → x = y := fun x y hx hy heq => by
    rw [← applyPerm_inv hp hx, ← applyPerm_inv hp hy, heq]
  intro k; induction k with
  | zero =>
    intro s _ h; change s = {M60} at h; subst h
    change ({M60} : Finset ℕ).image (applyPerm pp.1) = {M60}
    simp [applyPerm_M60 hl1 hbnd]
  | succ k ih =>
    intro s hbd h
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, hout, rest, rfl, tail⟩ | ⟨a, ha, z, hz, hout, rest, rfl, tail⟩
    · exact Or.inl (ih s hbd skip)
    · have ha_le : a ≤ M2 := hbd a (by simp)
      have hb_le : b ≤ M2 := hbd b (by simp)
      have hz_le : z ≤ M2 := bopP_le_M2 ha_le hb_le hz
      have hrest_le : ∀ x ∈ rest, x ≤ M2 := fun x hx => hbd x (by simp [hx])
      have htail_le : ∀ x ∈ insert z rest, x ≤ M2 := fun x hx => by
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact hz_le
        · exact hrest_le x hx'
      have hab' : applyPerm pp.1 a ≠ applyPerm pp.1 b := fun he => hab (hinj a b ha_le hb_le he)
      have hz' : applyPerm pp.1 z ∈ bopP (applyPerm pp.1 a) (applyPerm pp.1 b) := by
        simp only [bopP, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz ⊢
        refine ⟨?_, fun h0 => hz.2.1 (hinj z 0 hz_le (Nat.zero_le _) (by rw [h0, applyPerm_zero hl1])),
                    fun h1 => hz.2.2 (hinj z M2 hz_le (le_refl _) (by rw [h1, applyPerm_M2 hl1 hbnd]))⟩
        rcases hz.1 with rfl | rfl
        · exact Or.inl (applyPerm_and hl1 a b)
        · exact Or.inr (applyPerm_or hl1 a b)
      have hout' : applyPerm pp.1 z ∉ (insert a (insert b rest)).image (applyPerm pp.1) := by
        intro hm; obtain ⟨u, hu, hue⟩ := Finset.mem_image.mp hm
        exact hout ((hinj u z (hbd u hu) hz_le hue) ▸ hu)
      refine Or.inr (Or.inl ⟨applyPerm pp.1 a, Finset.mem_image_of_mem _ (by simp),
        applyPerm pp.1 b, Finset.mem_image_of_mem _ (by simp), hab', applyPerm pp.1 z, hz', hout',
        rest.image (applyPerm pp.1), by simp [Finset.image_insert], ?_⟩)
      simpa [Finset.image_insert] using ih (insert z rest) htail_le tail
    · have ha_le : a ≤ M2 := hbd a (by simp)
      have hz_le : z ≤ M2 := uopP_le_M2 ha_le hz
      have hrest_le : ∀ x ∈ rest, x ≤ M2 := fun x hx => hbd x (by simp [hx])
      have htail_le : ∀ x ∈ insert z rest, x ≤ M2 := fun x hx => by
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact hz_le
        · exact hrest_le x hx'
      have hz' : applyPerm pp.1 z ∈ uopP (applyPerm pp.1 a) := by
        unfold uopP at hz ⊢; split at hz
        · rename_i hnt; simp only [hnt, ↓reduceIte, Finset.mem_filter, Finset.mem_singleton] at hz ⊢
          exact ⟨by rw [hz.1, applyPerm_xorM2 hl1 hbnd],
            fun h0 => hz.2.1 (hinj z 0 hz_le (Nat.zero_le _) (by rw [h0, applyPerm_zero hl1])),
            fun h1 => hz.2.2 (hinj z M2 hz_le (le_refl _) (by rw [h1, applyPerm_M2 hl1 hbnd]))⟩
        · simp at hz
      have hout' : applyPerm pp.1 z ∉ (insert a rest).image (applyPerm pp.1) := by
        intro hm; obtain ⟨u, hu, hue⟩ := Finset.mem_image.mp hm
        exact hout ((hinj u z (hbd u hu) hz_le hue) ▸ hu)
      refine Or.inr (Or.inr ⟨applyPerm pp.1 a, Finset.mem_image_of_mem _ (by simp),
        applyPerm pp.1 z, hz', hout', rest.image (applyPerm pp.1), by simp [Finset.image_insert], ?_⟩)
      simpa [Finset.image_insert] using ih (insert z rest) htail_le tail

lemma map_applyPerm_nodup {pp : List ℕ × List ℕ} (hp : okPermPair pp = true)
    {ws : List ℕ} (hn : ws.Nodup) (hbd : ∀ x ∈ ws, x ≤ M2) :
    (ws.map (applyPerm pp.1)).Nodup := by
  induction ws with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨hx, hxs⟩ := List.nodup_cons.mp hn
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih hxs (fun y hy => hbd y (List.mem_cons_of_mem _ hy))⟩
    intro hm; obtain ⟨y, hy, hyx⟩ := List.mem_map.mp hm
    have hxy : y = x := by
      rw [← applyPerm_inv hp (hbd y (List.mem_cons_of_mem _ hy)), ← applyPerm_inv hp (hbd x (by simp)), hyx]
    exact hx (hxy ▸ hy)

def encM (π : List ℕ) (y : ℕ) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0
    (fun i _ ih => Nat.add (Nat.mod (Nat.shiftRight y i) 2) (Nat.mul 2 ih)) π

theorem encM_eq (π : List ℕ) (y : ℕ) : encM π y = enc (π.map fun i => y.testBit i) := by
  induction π with
  | nil => rfl
  | cons i t ih =>
    show (y >>> i) % 2 + 2 * encM t y = _
    rw [ih, List.map_cons]
    simp only [enc]
    rw [Nat.toNat_testBit, Nat.shiftRight_eq_div_pow]

theorem enc_append (l1 l2 : List Bool) : enc (l1 ++ l2) = enc l1 + 2 ^ l1.length * enc l2 := by
  induction l1 with
  | nil => simp [enc]
  | cons b t ih =>
    simp only [List.cons_append, enc, ih, List.length_cons, pow_succ]
    ring

def applyPermF (π : List ℕ) (x : ℕ) : ℕ :=
  Nat.add (encM π x) (Nat.mul (Nat.pow 2 (len π)) (encM π (Nat.shiftRight x P)))

theorem applyPermF_eq (π : List ℕ) (x : ℕ) : applyPermF π x = applyPerm π x := by
  unfold applyPermF applyPerm
  rw [enc_append, List.length_map, encM_eq, encM_eq, len_eq]
  show enc _ + 2 ^ π.length * enc (π.map fun i => (x >>> P).testBit i) = _
  simp only [Nat.testBit_shiftRight]

def covWits (Auts : List (List ℕ × List ℕ)) (T : List (List ℕ)) :
    List (List ℕ) → List (ℕ × ℕ) → Bool
  | [], [] => true
  | c :: cs, (wi, ri) :: ws =>
      match T[ri]? with
      | some rep =>
          (if c == rep then true else
            match Auts[wi]? with
            | some pp => sortL (c.map (applyPermF pp.1)) == rep
            | none => false) && covWits Auts T cs ws
      | none => false
  | _, _ => false

lemma covWits_mem {Auts : List (List ℕ × List ℕ)} {T : List (List ℕ)} :
    ∀ {L : List (List ℕ)} {W : List (ℕ × ℕ)}, covWits Auts T L W = true →
      ∀ c ∈ L, c ∈ T ∨ ∃ pp ∈ Auts, sortL (c.map (applyPerm pp.1)) ∈ T := by
  intro L; induction L with
  | nil => intro _ _ c hc; simp at hc
  | cons x xs ih =>
    intro W h c hc
    cases W with
    | nil => simp [covWits] at h
    | cons wr ws =>
      rcases wr with ⟨wi, ri⟩
      unfold covWits at h
      cases hrep : T[ri]? with
      | none => simp [hrep] at h
      | some rep =>
        simp only [hrep, Bool.and_eq_true] at h
        rcases List.mem_cons.mp hc with rfl | hc'
        · have hrm : rep ∈ T := List.mem_of_getElem? hrep
          by_cases heq : (c == rep) = true
          · left; exact (beq_iff_eq.mp heq) ▸ hrm
          · have h1 := h.1
            have hneq : (c == rep) = false := Bool.eq_false_iff.mpr heq
            simp only [hneq, Bool.false_eq_true, ↓reduceIte] at h1
            cases hget : Auts[wi]? with
            | none => simp [hget] at h1
            | some pp =>
              simp only [hget] at h1
              have e : c.map (applyPermF pp.1) = c.map (applyPerm pp.1) :=
                List.map_congr_left (fun x _ => applyPermF_eq _ _)
              rw [e] at h1
              right; exact ⟨pp, List.mem_of_getElem? hget, (beq_iff_eq.mp h1) ▸ hrm⟩
        · exact ih h.2 c hc'

def kidsT (k : ℕ) (L : List (List ℕ)) : List (List ℕ) := (expand (k + 1) L).filter (tOK (k + 1))

def lvA (k : ℕ) (L : List (List ℕ)) : Bool :=
  L.all (fun ws => !(ws == [M60])) && (kidsT k L).all (fun c => c.all (fun x => Nat.ble x M2))

def Cov (Auts : List (List ℕ × List ℕ)) (T L : List (List ℕ)) : Prop :=
  ∀ c ∈ L, c ∈ T ∨ ∃ pp ∈ Auts, sortL (c.map (applyPerm pp.1)) ∈ T

lemma cov_of {Auts : List (List ℕ × List ℕ)} {T L : List (List ℕ)} {W : List (ℕ × ℕ)}
    (h : covWits Auts T L W = true) : Cov Auts T L := covWits_mem h

lemma aut_step {k : ℕ} {L T : List (List ℕ)} {Auts : List (List ℕ × List ℕ)}
    (hlv : lvA k L = true) (hCov : Cov Auts T (kidsT k L))
    (hTc : T.all (fun r => r.all consB) = true)
    (hAuts : Auts.all okPermPair = true)
    (hReps : ∀ r ∈ T, r.Nodup → (∀ w ∈ r, Cons w) → ¬ live bopP uopP M60 (k + 1) r.toFinset) :
    ∀ ws ∈ L, ws.Nodup → (∀ w ∈ ws, Cons w) → ¬ live bopP uopP M60 (k + 2) ws.toFinset := by
  unfold lvA at hlv
  simp only [Bool.and_eq_true] at hlv
  obtain ⟨hng, hBnd⟩ := hlv
  intro ws hws hn hcs hlive
  have hne : ws ≠ [M60] := by
    intro he; have := List.all_eq_true.mp hng ws hws; simp [he] at this
  obtain ⟨c, hc, hnc, hlc, hQ⟩ := step_kidsL hn hlive hne
  have hcc : ∀ w ∈ c, Cons w := hQ Cons hcs (fun a b ha hb z hz => cons_bop ha hb hz) (fun a ha z hz => cons_uop ha hz)
  have hce : c ∈ kidsT k L :=
    List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨ws, hws, hc⟩, tOK_of_live hnc hlc hcc⟩
  rcases hCov c hce with hcmem | ⟨pp, hpp, hr_mem⟩
  · exact hReps c hcmem hnc hcc hlc
  · have hcbd : ∀ x ∈ c, x ≤ M2 := by
      intro x hx; have := List.all_eq_true.mp (List.all_eq_true.mp hBnd c hce) x hx
      exact Nat.ble_eq.mp this
    have hpok : okPermPair pp = true := List.all_eq_true.mp hAuts pp hpp
    have hr_nd : (sortL (c.map (applyPerm pp.1))).Nodup := sortL_nodup (map_applyPerm_nodup hpok hnc hcbd)
    have hr_fs : (sortL (c.map (applyPerm pp.1))).toFinset = c.toFinset.image (applyPerm pp.1) := by
      ext u; simp [sortL_toFinset]
    have hr_live : live bopP uopP M60 (k + 1) (sortL (c.map (applyPerm pp.1))).toFinset := by
      rw [hr_fs]; exact live_applyPerm hpok (k + 1) c.toFinset (fun x hx => hcbd x (List.mem_toFinset.mp hx)) hlc
    have hr_cons : ∀ w ∈ sortL (c.map (applyPerm pp.1)), Cons w := fun w hw =>
      cons_of_consB (List.all_eq_true.mp (List.all_eq_true.mp hTc _ hr_mem) w hw)
    exact hReps _ hr_mem hr_nd hr_cons hr_live

def NoLive (k : ℕ) (L : List (List ℕ)) : Prop :=
  ∀ r ∈ L, r.Nodup → (∀ w ∈ r, Cons w) → ¬ live bopP uopP M60 k r.toFinset

theorem nl_next {k : ℕ} (L : List (List ℕ)) (s c : ℕ)
    (h1 : NoLive k ((L.drop s).take c)) (h2 : NoLive k (L.drop (s + c))) : NoLive k (L.drop s) := by
  intro x hx
  rw [← List.take_append_drop c (L.drop s), List.mem_append, List.drop_drop] at hx
  rcases hx with hx | hx
  · exact h1 x hx
  · exact h2 x hx

theorem no_live_of_gnext {k : ℕ} {L : List (List ℕ)} (h : L.all (fun c => !gnext k (noptG k) c) = true) :
    ∀ r ∈ L, r.Nodup → (∀ w ∈ r, Cons w) → ¬ live bopP uopP M60 k r.toFinset := by
  intro r hr hn hc hl
  have h1 := gnext_of_live hn hl hc
  have h2 := List.all_eq_true.mp h r hr
  rw [h1] at h2; exact Bool.noConfusion h2

def rows2P : List (Fin 5 × Fin 5) := [(1,0),(1,2),(2,1),(2,2),(3,0),(3,3),(4,1),(4,3),(1,0),(1,2),(2,1),(2,2),(3,0),(3,3),(4,1),(4,3),(1,0),(1,2),(2,1),(2,2),(3,0),(3,3),(4,1),(4,3),(1,0),(1,2),(2,1),(2,2),(3,0),(3,3),(4,1),(4,3),(1,0),(1,2),(2,1),(2,2),(3,0),(3,3),(4,1),(4,3),(1,0),(1,2),(2,1),(2,2),(3,0),(3,3),(4,1),(4,3),(1,0),(1,2),(2,1),(2,2),(3,0),(3,3),(4,1),(4,3),(1,0),(1,2),(2,1),(2,2),(3,0),(3,3),(4,1),(4,3),(1,0),(1,2),(2,1),(2,2),(3,0),(3,3),(4,1),(4,3),(1,0),(1,2),(2,1),(2,2),(3,0),(3,3),(4,1),(4,3),(1,0),(1,2),(2,1),(2,2),(3,0),(3,3),(4,1),(4,3),(1,0),(1,2),(2,1),(2,2),(3,0),(3,3),(4,1),(4,3),(1,0),(1,2),(2,1),(2,2),(3,0),(3,3),(4,1),(4,3),(1,0),(1,2),(2,1),(2,2),(3,0),(3,3),(4,1),(4,3),(1,0),(1,2),(2,1),(2,2),(3,0),(3,3),(4,1),(4,3),(1,0),(1,2),(2,1),(2,2),(3,0),(3,3),(4,1),(4,3),(1,0),(1,2),(2,1),(2,2),(3,0),(3,3),(4,1),(4,3),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,2),(0,2),(0,2),(0,2),(0,2),(0,2),(0,2),(0,2),(0,3),(0,3),(0,3),(0,3),(0,3),(0,3),(0,3),(0,3),(0,4),(0,4),(0,4),(0,4),(0,4),(0,4),(0,4),(0,4),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,3),(1,3),(1,3),(1,3),(1,3),(1,3),(1,3),(1,3),(1,4),(1,4),(1,4),(1,4),(1,4),(1,4),(1,4),(1,4),(2,0),(2,0),(2,0),(2,0),(2,0),(2,0),(2,0),(2,0),(2,3),(2,3),(2,3),(2,3),(2,3),(2,3),(2,3),(2,3),(2,4),(2,4),(2,4),(2,4),(2,4),(2,4),(2,4),(2,4),(3,1),(3,1),(3,1),(3,1),(3,1),(3,1),(3,1),(3,1),(3,2),(3,2),(3,2),(3,2),(3,2),(3,2),(3,2),(3,2),(3,4),(3,4),(3,4),(3,4),(3,4),(3,4),(3,4),(3,4),(4,0),(4,0),(4,0),(4,0),(4,0),(4,0),(4,0),(4,0),(4,2),(4,2),(4,2),(4,2),(4,2),(4,2),(4,2),(4,2),(4,4),(4,4),(4,4),(4,4),(4,4),(4,4),(4,4),(4,4)]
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

def INP2P : List ℕ := [0xffffffffff0000000000000000000000000000000000,0xffffff00000000000303030303030303030303030303030303,0xff0000ff0000ff000000a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0,0xffffff00000000000000000c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c,0xff0000000000ff000000ff004444444444444444444444444444444444,0xffffff00000000000000000000003030303030303030303030303030303030,0xff0000000000ff00000000000000ff1111111111111111111111111111111111,0xff0000ff000000000000000000ff00000a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a,0xff0000ff0000ff0000ff0000ff000000000000000000000000000000000000000000,0xffffff0000000000000000000000000000c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0]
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
lemma hGOAL_eq : enc (rows2P.map (fun p => (10786976 : ℕ).testBit (5 * p.1.val + p.2.val))) = M60 := by decide +kernel

set_option maxRecDepth 100000 in
lemma hINPc : INP2P.all consB = true := by decide +kernel
def Auts : List (List ℕ × List ℕ) := [([17,16,21,20,19,18,23,22,25,24,29,28,27,26,31,30,1,0,5,4,3,2,7,6,9,8,13,12,11,10,15,14,33,32,37,36,35,34,39,38,49,48,53,52,51,50,55,54,41,40,45,44,43,42,47,46,57,56,61,60,59,58,63,62,97,96,101,100,99,98,103,102,89,88,93,92,91,90,95,94,105,104,109,108,107,106,111,110,73,72,77,76,75,74,79,78,65,64,69,68,67,66,71,70,81,80,85,84,83,82,87,86,121,120,125,124,123,122,127,126,113,112,117,116,115,114,119,118,129,128,133,132,131,130,135,134],[17,16,21,20,19,18,23,22,25,24,29,28,27,26,31,30,1,0,5,4,3,2,7,6,9,8,13,12,11,10,15,14,33,32,37,36,35,34,39,38,49,48,53,52,51,50,55,54,41,40,45,44,43,42,47,46,57,56,61,60,59,58,63,62,97,96,101,100,99,98,103,102,89,88,93,92,91,90,95,94,105,104,109,108,107,106,111,110,73,72,77,76,75,74,79,78,65,64,69,68,67,66,71,70,81,80,85,84,83,82,87,86,121,120,125,124,123,122,127,126,113,112,117,116,115,114,119,118,129,128,133,132,131,130,135,134]),([10,11,8,9,14,15,12,13,2,3,0,1,6,7,4,5,18,19,16,17,22,23,20,21,26,27,24,25,30,31,28,29,34,35,32,33,38,39,36,37,66,67,64,65,70,71,68,69,74,75,72,73,78,79,76,77,82,83,80,81,86,87,84,85,42,43,40,41,46,47,44,45,50,51,48,49,54,55,52,53,58,59,56,57,62,63,60,61,114,115,112,113,118,119,116,117,122,123,120,121,126,127,124,125,130,131,128,129,134,135,132,133,90,91,88,89,94,95,92,93,98,99,96,97,102,103,100,101,106,107,104,105,110,111,108,109],[10,11,8,9,14,15,12,13,2,3,0,1,6,7,4,5,18,19,16,17,22,23,20,21,26,27,24,25,30,31,28,29,34,35,32,33,38,39,36,37,66,67,64,65,70,71,68,69,74,75,72,73,78,79,76,77,82,83,80,81,86,87,84,85,42,43,40,41,46,47,44,45,50,51,48,49,54,55,52,53,58,59,56,57,62,63,60,61,114,115,112,113,118,119,116,117,122,123,120,121,126,127,124,125,130,131,128,129,134,135,132,133,90,91,88,89,94,95,92,93,98,99,96,97,102,103,100,101,106,107,104,105,110,111,108,109]),([29,28,25,24,31,30,27,26,21,20,17,16,23,22,19,18,5,4,1,0,7,6,3,2,13,12,9,8,15,14,11,10,37,36,33,32,39,38,35,34,101,100,97,96,103,102,99,98,93,92,89,88,95,94,91,90,109,108,105,104,111,110,107,106,53,52,49,48,55,54,51,50,45,44,41,40,47,46,43,42,61,60,57,56,63,62,59,58,125,124,121,120,127,126,123,122,117,116,113,112,119,118,115,114,133,132,129,128,135,134,131,130,77,76,73,72,79,78,75,74,69,68,65,64,71,70,67,66,85,84,81,80,87,86,83,82],[19,18,23,22,17,16,21,20,27,26,31,30,25,24,29,28,11,10,15,14,9,8,13,12,3,2,7,6,1,0,5,4,35,34,39,38,33,32,37,36,75,74,79,78,73,72,77,76,67,66,71,70,65,64,69,68,83,82,87,86,81,80,85,84,123,122,127,126,121,120,125,124,115,114,119,118,113,112,117,116,131,130,135,134,129,128,133,132,51,50,55,54,49,48,53,52,43,42,47,46,41,40,45,44,59,58,63,62,57,56,61,60,99,98,103,102,97,96,101,100,91,90,95,94,89,88,93,92,107,106,111,110,105,104,109,108]),([19,18,23,22,17,16,21,20,27,26,31,30,25,24,29,28,11,10,15,14,9,8,13,12,3,2,7,6,1,0,5,4,35,34,39,38,33,32,37,36,75,74,79,78,73,72,77,76,67,66,71,70,65,64,69,68,83,82,87,86,81,80,85,84,123,122,127,126,121,120,125,124,115,114,119,118,113,112,117,116,131,130,135,134,129,128,133,132,51,50,55,54,49,48,53,52,43,42,47,46,41,40,45,44,59,58,63,62,57,56,61,60,99,98,103,102,97,96,101,100,91,90,95,94,89,88,93,92,107,106,111,110,105,104,109,108],[29,28,25,24,31,30,27,26,21,20,17,16,23,22,19,18,5,4,1,0,7,6,3,2,13,12,9,8,15,14,11,10,37,36,33,32,39,38,35,34,101,100,97,96,103,102,99,98,93,92,89,88,95,94,91,90,109,108,105,104,111,110,107,106,53,52,49,48,55,54,51,50,45,44,41,40,47,46,43,42,61,60,57,56,63,62,59,58,125,124,121,120,127,126,123,122,117,116,113,112,119,118,115,114,133,132,129,128,135,134,131,130,77,76,73,72,79,78,75,74,69,68,65,64,71,70,67,66,85,84,81,80,87,86,83,82]),([4,5,6,7,0,1,2,3,12,13,14,15,8,9,10,11,28,29,30,31,24,25,26,27,20,21,22,23,16,17,18,19,36,37,38,39,32,33,34,35,92,93,94,95,88,89,90,91,100,101,102,103,96,97,98,99,108,109,110,111,104,105,106,107,116,117,118,119,112,113,114,115,124,125,126,127,120,121,122,123,132,133,134,135,128,129,130,131,44,45,46,47,40,41,42,43,52,53,54,55,48,49,50,51,60,61,62,63,56,57,58,59,68,69,70,71,64,65,66,67,76,77,78,79,72,73,74,75,84,85,86,87,80,81,82,83],[4,5,6,7,0,1,2,3,12,13,14,15,8,9,10,11,28,29,30,31,24,25,26,27,20,21,22,23,16,17,18,19,36,37,38,39,32,33,34,35,92,93,94,95,88,89,90,91,100,101,102,103,96,97,98,99,108,109,110,111,104,105,106,107,116,117,118,119,112,113,114,115,124,125,126,127,120,121,122,123,132,133,134,135,128,129,130,131,44,45,46,47,40,41,42,43,52,53,54,55,48,49,50,51,60,61,62,63,56,57,58,59,68,69,70,71,64,65,66,67,76,77,78,79,72,73,74,75,84,85,86,87,80,81,82,83]),([31,30,27,26,29,28,25,24,23,22,19,18,21,20,17,16,15,14,11,10,13,12,9,8,7,6,3,2,5,4,1,0,39,38,35,34,37,36,33,32,127,126,123,122,125,124,121,120,119,118,115,114,117,116,113,112,135,134,131,130,133,132,129,128,79,78,75,74,77,76,73,72,71,70,67,66,69,68,65,64,87,86,83,82,85,84,81,80,103,102,99,98,101,100,97,96,95,94,91,90,93,92,89,88,111,110,107,106,109,108,105,104,55,54,51,50,53,52,49,48,47,46,43,42,45,44,41,40,63,62,59,58,61,60,57,56],[31,30,27,26,29,28,25,24,23,22,19,18,21,20,17,16,15,14,11,10,13,12,9,8,7,6,3,2,5,4,1,0,39,38,35,34,37,36,33,32,127,126,123,122,125,124,121,120,119,118,115,114,117,116,113,112,135,134,131,130,133,132,129,128,79,78,75,74,77,76,73,72,71,70,67,66,69,68,65,64,87,86,83,82,85,84,81,80,103,102,99,98,101,100,97,96,95,94,91,90,93,92,89,88,111,110,107,106,109,108,105,104,55,54,51,50,53,52,49,48,47,46,43,42,45,44,41,40,63,62,59,58,61,60,57,56]),([14,15,12,13,10,11,8,9,6,7,4,5,2,3,0,1,30,31,28,29,26,27,24,25,22,23,20,21,18,19,16,17,38,39,36,37,34,35,32,33,118,119,116,117,114,115,112,113,126,127,124,125,122,123,120,121,134,135,132,133,130,131,128,129,94,95,92,93,90,91,88,89,102,103,100,101,98,99,96,97,110,111,108,109,106,107,104,105,70,71,68,69,66,67,64,65,78,79,76,77,74,75,72,73,86,87,84,85,82,83,80,81,46,47,44,45,42,43,40,41,54,55,52,53,50,51,48,49,62,63,60,61,58,59,56,57],[14,15,12,13,10,11,8,9,6,7,4,5,2,3,0,1,30,31,28,29,26,27,24,25,22,23,20,21,18,19,16,17,38,39,36,37,34,35,32,33,118,119,116,117,114,115,112,113,126,127,124,125,122,123,120,121,134,135,132,133,130,131,128,129,94,95,92,93,90,91,88,89,102,103,100,101,98,99,96,97,110,111,108,109,106,107,104,105,70,71,68,69,66,67,64,65,78,79,76,77,74,75,72,73,86,87,84,85,82,83,80,81,46,47,44,45,42,43,40,41,54,55,52,53,50,51,48,49,62,63,60,61,58,59,56,57]),([57,59,62,58,56,60,63,61,129,131,134,130,128,132,135,133,81,83,86,82,80,84,87,85,105,107,110,106,104,108,111,109,33,35,38,34,32,36,39,37,121,123,126,122,120,124,127,125,97,99,102,98,96,100,103,101,17,19,22,18,16,20,23,21,41,43,46,42,40,44,47,45,89,91,94,90,88,92,95,93,9,11,14,10,8,12,15,13,113,115,118,114,112,116,119,117,65,67,70,66,64,68,71,69,1,3,6,2,0,4,7,5,49,51,54,50,48,52,55,53,73,75,78,74,72,76,79,77,25,27,30,26,24,28,31,29],[108,104,107,105,109,111,106,110,84,80,83,81,85,87,82,86,60,56,59,57,61,63,58,62,132,128,131,129,133,135,130,134,36,32,35,33,37,39,34,38,68,64,67,65,69,71,66,70,116,112,115,113,117,119,114,118,4,0,3,1,5,7,2,6,100,96,99,97,101,103,98,102,124,120,123,121,125,127,122,126,20,16,19,17,21,23,18,22,76,72,75,73,77,79,74,78,52,48,51,49,53,55,50,54,28,24,27,25,29,31,26,30,92,88,91,89,93,95,90,94,44,40,43,41,45,47,42,46,12,8,11,9,13,15,10,14]),([56,60,63,61,57,59,62,58,128,132,135,133,129,131,134,130,104,108,111,109,105,107,110,106,80,84,87,85,81,83,86,82,32,36,39,37,33,35,38,34,112,116,119,117,113,115,118,114,64,68,71,69,65,67,70,66,0,4,7,5,1,3,6,2,48,52,55,53,49,51,54,50,72,76,79,77,73,75,78,74,24,28,31,29,25,27,30,26,120,124,127,125,121,123,126,122,96,100,103,101,97,99,102,98,16,20,23,21,17,19,22,18,40,44,47,45,41,43,46,42,88,92,95,93,89,91,94,90,8,12,15,13,9,11,14,10],[56,60,63,61,57,59,62,58,128,132,135,133,129,131,134,130,104,108,111,109,105,107,110,106,80,84,87,85,81,83,86,82,32,36,39,37,33,35,38,34,112,116,119,117,113,115,118,114,64,68,71,69,65,67,70,66,0,4,7,5,1,3,6,2,48,52,55,53,49,51,54,50,72,76,79,77,73,75,78,74,24,28,31,29,25,27,30,26,120,124,127,125,121,123,126,122,96,100,103,101,97,99,102,98,16,20,23,21,17,19,22,18,40,44,47,45,41,43,46,42,88,92,95,93,89,91,94,90,8,12,15,13,9,11,14,10]),([134,130,129,131,135,133,128,132,62,58,57,59,63,61,56,60,86,82,81,83,87,85,80,84,110,106,105,107,111,109,104,108,38,34,33,35,39,37,32,36,46,42,41,43,47,45,40,44,94,90,89,91,95,93,88,92,14,10,9,11,15,13,8,12,126,122,121,123,127,125,120,124,102,98,97,99,103,101,96,100,22,18,17,19,23,21,16,20,54,50,49,51,55,53,48,52,78,74,73,75,79,77,72,76,30,26,25,27,31,29,24,28,118,114,113,115,119,117,112,116,70,66,65,67,71,69,64,68,6,2,1,3,7,5,0,4],[134,130,129,131,135,133,128,132,62,58,57,59,63,61,56,60,86,82,81,83,87,85,80,84,110,106,105,107,111,109,104,108,38,34,33,35,39,37,32,36,46,42,41,43,47,45,40,44,94,90,89,91,95,93,88,92,14,10,9,11,15,13,8,12,126,122,121,123,127,125,120,124,102,98,97,99,103,101,96,100,22,18,17,19,23,21,16,20,54,50,49,51,55,53,48,52,78,74,73,75,79,77,72,76,30,26,25,27,31,29,24,28,118,114,113,115,119,117,112,116,70,66,65,67,71,69,64,68,6,2,1,3,7,5,0,4]),([135,133,128,132,134,130,129,131,63,61,56,60,62,58,57,59,111,109,104,108,110,106,105,107,87,85,80,84,86,82,81,83,39,37,32,36,38,34,33,35,55,53,48,52,54,50,49,51,79,77,72,76,78,74,73,75,31,29,24,28,30,26,25,27,119,117,112,116,118,114,113,115,71,69,64,68,70,66,65,67,7,5,0,4,6,2,1,3,47,45,40,44,46,42,41,43,95,93,88,92,94,90,89,91,15,13,8,12,14,10,9,11,127,125,120,124,126,122,121,123,103,101,96,100,102,98,97,99,23,21,16,20,22,18,17,19],[82,86,85,87,83,81,84,80,106,110,109,111,107,105,108,104,130,134,133,135,131,129,132,128,58,62,61,63,59,57,60,56,34,38,37,39,35,33,36,32,90,94,93,95,91,89,92,88,42,46,45,47,43,41,44,40,10,14,13,15,11,9,12,8,74,78,77,79,75,73,76,72,50,54,53,55,51,49,52,48,26,30,29,31,27,25,28,24,98,102,101,103,99,97,100,96,122,126,125,127,123,121,124,120,18,22,21,23,19,17,20,16,66,70,69,71,67,65,68,64,114,118,117,119,115,113,116,112,2,6,5,7,3,1,4,0]),([83,81,84,80,82,86,85,87,107,105,108,104,106,110,109,111,59,57,60,56,58,62,61,63,131,129,132,128,130,134,133,135,35,33,36,32,34,38,37,39,99,97,100,96,98,102,101,103,123,121,124,120,122,126,125,127,19,17,20,16,18,22,21,23,67,65,68,64,66,70,69,71,115,113,116,112,114,118,117,119,3,1,4,0,2,6,5,7,91,89,92,88,90,94,93,95,43,41,44,40,42,46,45,47,11,9,12,8,10,14,13,15,75,73,76,72,74,78,77,79,51,49,52,48,50,54,53,55,27,25,28,24,26,30,29,31],[83,81,84,80,82,86,85,87,107,105,108,104,106,110,109,111,59,57,60,56,58,62,61,63,131,129,132,128,130,134,133,135,35,33,36,32,34,38,37,39,99,97,100,96,98,102,101,103,123,121,124,120,122,126,125,127,19,17,20,16,18,22,21,23,67,65,68,64,66,70,69,71,115,113,116,112,114,118,117,119,3,1,4,0,2,6,5,7,91,89,92,88,90,94,93,95,43,41,44,40,42,46,45,47,11,9,12,8,10,14,13,15,75,73,76,72,74,78,77,79,51,49,52,48,50,54,53,55,27,25,28,24,26,30,29,31]),([108,104,107,105,109,111,106,110,84,80,83,81,85,87,82,86,60,56,59,57,61,63,58,62,132,128,131,129,133,135,130,134,36,32,35,33,37,39,34,38,68,64,67,65,69,71,66,70,116,112,115,113,117,119,114,118,4,0,3,1,5,7,2,6,100,96,99,97,101,103,98,102,124,120,123,121,125,127,122,126,20,16,19,17,21,23,18,22,76,72,75,73,77,79,74,78,52,48,51,49,53,55,50,54,28,24,27,25,29,31,26,30,92,88,91,89,93,95,90,94,44,40,43,41,45,47,42,46,12,8,11,9,13,15,10,14],[57,59,62,58,56,60,63,61,129,131,134,130,128,132,135,133,81,83,86,82,80,84,87,85,105,107,110,106,104,108,111,109,33,35,38,34,32,36,39,37,121,123,126,122,120,124,127,125,97,99,102,98,96,100,103,101,17,19,22,18,16,20,23,21,41,43,46,42,40,44,47,45,89,91,94,90,88,92,95,93,9,11,14,10,8,12,15,13,113,115,118,114,112,116,119,117,65,67,70,66,64,68,71,69,1,3,6,2,0,4,7,5,49,51,54,50,48,52,55,53,73,75,78,74,72,76,79,77,25,27,30,26,24,28,31,29]),([82,86,85,87,83,81,84,80,106,110,109,111,107,105,108,104,130,134,133,135,131,129,132,128,58,62,61,63,59,57,60,56,34,38,37,39,35,33,36,32,90,94,93,95,91,89,92,88,42,46,45,47,43,41,44,40,10,14,13,15,11,9,12,8,74,78,77,79,75,73,76,72,50,54,53,55,51,49,52,48,26,30,29,31,27,25,28,24,98,102,101,103,99,97,100,96,122,126,125,127,123,121,124,120,18,22,21,23,19,17,20,16,66,70,69,71,67,65,68,64,114,118,117,119,115,113,116,112,2,6,5,7,3,1,4,0],[135,133,128,132,134,130,129,131,63,61,56,60,62,58,57,59,111,109,104,108,110,106,105,107,87,85,80,84,86,82,81,83,39,37,32,36,38,34,33,35,55,53,48,52,54,50,49,51,79,77,72,76,78,74,73,75,31,29,24,28,30,26,25,27,119,117,112,116,118,114,113,115,71,69,64,68,70,66,65,67,7,5,0,4,6,2,1,3,47,45,40,44,46,42,41,43,95,93,88,92,94,90,89,91,15,13,8,12,14,10,9,11,127,125,120,124,126,122,121,123,103,101,96,100,102,98,97,99,23,21,16,20,22,18,17,19]),([109,111,106,110,108,104,107,105,85,87,82,86,84,80,83,81,133,135,130,134,132,128,131,129,61,63,58,62,60,56,59,57,37,39,34,38,36,32,35,33,77,79,74,78,76,72,75,73,53,55,50,54,52,48,51,49,29,31,26,30,28,24,27,25,93,95,90,94,92,88,91,89,45,47,42,46,44,40,43,41,13,15,10,14,12,8,11,9,69,71,66,70,68,64,67,65,117,119,114,118,116,112,115,113,5,7,2,6,4,0,3,1,101,103,98,102,100,96,99,97,125,127,122,126,124,120,123,121,21,23,18,22,20,16,19,17],[109,111,106,110,108,104,107,105,85,87,82,86,84,80,83,81,133,135,130,134,132,128,131,129,61,63,58,62,60,56,59,57,37,39,34,38,36,32,35,33,77,79,74,78,76,72,75,73,53,55,50,54,52,48,51,49,29,31,26,30,28,24,27,25,93,95,90,94,92,88,91,89,45,47,42,46,44,40,43,41,13,15,10,14,12,8,11,9,69,71,66,70,68,64,67,65,117,119,114,118,116,112,115,113,5,7,2,6,4,0,3,1,101,103,98,102,100,96,99,97,125,127,122,126,124,120,123,121,21,23,18,22,20,16,19,17])]
def spread (z : ℕ) : ℕ := (Nat.lor (Nat.shiftLeft (Nat.land (Nat.mul (Nat.mod (Nat.shiftRight z 0) 128) 0x40810204081) 0x1010101010101) 0) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.mul (Nat.mod (Nat.shiftRight z 7) 128) 0x40810204081) 0x1010101010101) 56) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.mul (Nat.mod (Nat.shiftRight z 14) 128) 0x40810204081) 0x1010101010101) 112) 0)))
def blow (v : ℕ) : ℕ := Nat.lor (Nat.mul (Nat.mod v 256) LM) (Nat.shiftLeft (Nat.mul (spread (Nat.shiftRight v 8)) 255) P)
set_option maxRecDepth 100000 in
def T1c : List (List ℕ) := [[0x1f00,0xe003,0x248a0,0x71f0c,0x82244,0x410111,0x90040a,0x1c000c0],[0xe003,0xff03,0x248a0,0x7000c,0x82244,0x380030,0x410111,0x90040a],[0x1f00,0xe003,0x248a0,0x7000c,0x82244,0x411f11,0x90040a,0x1c000c0],[0x1f00,0xe003,0x248a0,0x7000c,0x82244,0x381f30,0x410111,0x90040a],[0xe003,0xff03,0x248a0,0x7000c,0x82244,0x410111,0x90040a,0x1c000c0],[0xe003,0x82244,0x380030,0x410111,0x90040a,0x127900c,0x1c000c0],[0x1f00,0xe003,0x248a0,0x7000c,0x82244,0x380030,0x410111,0x901f0a],[0xe003,0x7000c,0x82244,0x380030,0x410111,0x90040a,0x124f003,0x1c000c0],[0x1f00,0xe003,0x7000c,0x748ac,0x82244,0x410111,0x90040a,0x1c000c0],[0x1f00,0xe003,0x248a0,0x7000c,0x82244,0x38e033,0x410111,0x90040a],[0x1f00,0xe003,0x248a0,0x7e00f,0x82244,0x410111,0x90040a,0x1c000c0],[0x1f00,0xe003,0x7000c,0x748ac,0x82244,0x380030,0x410111,0x90040a],[0x1f00,0xe003,0x7000c,0x82244,0x410111,0x4349b1,0x90040a,0x1c000c0],[0x1f00,0xe003,0x248a0,0x7000c,0x82244,0x410111,0x90040a,0x1c248e0],[0x1f00,0xe003,0x82244,0xa6ae4,0x380030,0x410111,0x90040a,0x1c000c0],[0x1f00,0xe003,0x7000c,0x82244,0x380030,0x410111,0x4349b1,0x90040a],[0x1f00,0xe003,0x82244,0x380030,0x410111,0x90040a,0x924caa,0x1c000c0],[0x1f00,0xe003,0x7000c,0x82244,0x380030,0x410111,0x90040a,0x924caa],[0x1f00,0xe003,0x248a0,0x7000c,0x82244,0x3f003c,0x410111,0x90040a],[0x1f00,0xe003,0x248a0,0x7000c,0x82244,0x410111,0xb8043a],[0x1f00,0xe003,0x248a0,0x7000c,0x82244,0x380030,0x410111,0xb8043a],[0x1f00,0xe003,0x248a0,0x7000c,0x82244,0x410111,0x90040a,0xb8043a],[0x1f00,0xe003,0x82244,0x380030,0x410111,0x4349b1,0x90040a,0x1c000c0],[0xe003,0x7000c,0x82244,0x380030,0x410111,0x90040a,0xdb6fff,0x1c000c0],[0x1f00,0xe003,0x248a0,0x82244,0x410111,0x90040a,0x1c000c0,0x1c7ffcf],[0x1f00,0xe003,0x7000c,0x82244,0x380030,0x410111,0x90040a,0x1fdb75f],[0x1f00,0xe003,0x248a0,0x7000c,0x82244,0x3fff3f,0x410111,0x90040a],[0x1f00,0xe003,0x82244,0x380030,0x410111,0x90040a,0x1c000c0,0x1fdb75f],[0x1f00,0xe003,0x7000c,0x82244,0x380030,0x410111,0x1249000,0x126d8a0],[0x1f00,0xe003,0x82244,0x380030,0x410111,0x90040a,0x1b4940a,0x1c000c0],[0x1f00,0xe003,0x82244,0x380030,0x410111,0x901f0a,0x1249000,0x1c000c0],[0x1f00,0xe003,0x7000c,0x410111,0x90040a,0x1249000,0x126d8a0,0x1c000c0],[0x1f00,0xe003,0x82244,0x380030,0x410111,0x90040a,0x12cb244,0x1c000c0],[0x1f00,0xe003,0x82244,0x380030,0x410111,0x90040a,0x1249000,0x1e490c0],[0x1f00,0xe003,0x82244,0x380030,0x90040a,0x1249000,0x1659111,0x1c000c0],[0x1f00,0xe003,0x82244,0x380030,0x410111,0x90040a,0x1659111,0x1c000c0],[0x1f00,0xe003,0x248a0,0x7000c,0x82244,0x410111,0x13c9030],[0x1f00,0xe003,0x82244,0x380030,0x411f11,0x90040a,0x1249000,0x1c000c0],[0x1f00,0xe003,0x82244,0x380030,0x410111,0x90040a,0x124f003,0x1c000c0],[0xe003,0x82244,0x380030,0x410111,0x90040a,0x1249f00,0x1c000c0],[0x1f00,0xe003,0x82244,0x380030,0x410111,0x90040a,0x1249f00,0x1c000c0],[0x1f00,0xe003,0x7000c,0x410111,0x4349b1,0x90040a,0x1249000,0x1c000c0],[0x1f00,0xe003,0x7000c,0x82244,0x410111,0x4349b1,0x1249000,0x1c000c0],[0x1f00,0xe003,0x82244,0x380030,0x90040a,0xd1051b,0x1249000,0x1c000c0],[0x1f00,0xe003,0x7000c,0x82244,0x380030,0x410111,0x4349b1,0x1249000],[0x1f00,0xe003,0x82244,0x380030,0x790131,0x90040a,0x1249000,0x1c000c0],[0x1f00,0xe003,0x7000c,0x410111,0x90040a,0x1249000,0x1c248e0],[0x1f00,0xe003,0x7000c,0x410111,0x90040a,0x1249000,0x1c000c0,0x1c248e0],[0x1f00,0xe003,0x82244,0x380030,0x492355,0x90040a,0x1249000,0x1c000c0],[0x1f00,0xe003,0x7000c,0x410111,0x90040a,0x924caa,0x1249000,0x1c000c0],[0x1f00,0xe003,0x7000c,0x748ac,0x82244,0x380030,0x90040a,0x1249000],[0x1f00,0xe003,0x82244,0x380030,0x410111,0x90040a,0xdb6fff,0x1c000c0],[0x1f00,0xe003,0x7000c,0x82244,0x380030,0x410111,0x1249000,0x1fdb75f],[0x1f00,0xe003,0x7000c,0x410111,0x90040a,0x1249000,0x1c000c0,0x1fdb75f],[0x1f00,0xe003,0x82244,0x380030,0x90040a,0x1249000,0x1befeee,0x1c000c0],[0x1f00,0xe003,0x7000c,0x82244,0x380030,0x410111,0x1249000,0x1b4940a],[0x1f00,0xe003,0x7000c,0x82244,0x380030,0x410111,0x90040a,0x1b4940a],[0x1f00,0xe003,0x7000c,0x82244,0x410111,0x90040a,0x1249000,0x13c9030],[0x1f00,0xe003,0x7000c,0x380030,0x410111,0x90040a,0x1249000,0x12cb244],[0x1f00,0xe003,0x7000c,0x82244,0x380030,0x410111,0x90040a,0x12cb244],[0x1f00,0xe003,0x7000c,0x410111,0x90040a,0x1249000,0x12cb244,0x1c000c0],[0x1f00,0xe003,0x7000c,0x82244,0x380030,0x410111,0x90040a,0x1659111],[0x1f00,0xe003,0x82244,0x410111,0x90040a,0x127900c,0x1c000c0],[0x1f00,0xe003,0x7000c,0x82244,0x380030,0x410111,0x901f0a,0x1249000],[0x1f00,0xe003,0x7000c,0x82244,0x380030,0x410111,0x90040a,0x124f003],[0x1f00,0xe003,0x82244,0x380030,0x410111,0x90040a,0x127900c],[0x1f00,0xe003,0x7000c,0x82244,0x380030,0x411f11,0x90040a,0x1249000],[0x1f00,0xe003,0x7000c,0x82244,0x380030,0x410111,0x90040a,0x127900c],[0xe003,0x7000c,0x82244,0x380030,0x410111,0x90040a,0x1249f00],[0x1f00,0xe003,0x7000c,0x82244,0x380030,0x410111,0x90040a,0x1249f00],[0x1f00,0xe003,0x7000c,0x82244,0x410111,0x90040a,0xb8043a,0x1249000],[0x1f00,0xe003,0x7000c,0x380030,0x410111,0x90040a,0x98264e,0x1249000],[0x1f00,0xe003,0x7000c,0x82244,0x380030,0x410111,0x98264e,0x1249000],[0x1f00,0xe003,0x7000c,0x410111,0x90040a,0x98264e,0x1249000,0x1c000c0],[0x1f00,0xe003,0x7000c,0x82244,0x380030,0x410111,0xd1051b,0x1249000],[0x1f00,0xe003,0x7000c,0x410111,0x90040a,0x1249000,0x1c000c0,0x1c822c4],[0x1f00,0xe003,0x7000c,0x410111,0x492355,0x90040a,0x1249000,0x1c000c0],[0x1f00,0xe003,0x7000c,0x380030,0x410111,0x492355,0x90040a,0x1249000],[0x1f00,0xe003,0x82244,0x380030,0x47011d,0x90040a,0x1249000],[0x1f00,0xe003,0x7000c,0x82244,0x380030,0x47011d,0x90040a,0x1249000],[0x1f00,0xe003,0x7000c,0x82244,0x380030,0x410111,0x90040a,0xdb6fff],[0x1f00,0xe003,0x7000c,0x82244,0x380030,0x410111,0x1249000,0x16ffbf5],[0x1f00,0xe003,0x7000c,0x380030,0x410111,0x90040a,0x1249000,0x1fdb75f],[0x1f00,0xe003,0x7000c,0x410111,0x90040a,0x1249000,0x1c000c0,0x1f7ddbb],[0x1f00,0xe003,0x82244,0x380030,0x410111,0x90040a,0x127900c,0x1c000c0],[0xe003,0x7000c,0x82244,0x380030,0x410111,0x90040a,0x1249f00,0x1c000c0],[0x1f00,0xe003,0x248a0,0x82244,0x410111,0x90040a,0x127900c,0x1c000c0],[0x1f00,0xe003,0x7000c,0x380030,0x410111,0x90040a,0x1249000,0x1c822c4],[0x1f00,0xe003,0x82244,0x380030,0x47011d,0x90040a,0x1249000,0x1c000c0],[0x1f00,0xe003,0x248a0,0x7000c,0x82244,0x410111,0x90040a,0x13c9030],[0x2000,0xe003,0x248a0,0x7000c,0x82244,0x380030,0x410111,0x90040a,0x1c000c0],[0xe003,0x248a0,0x7000c,0x82244,0x380030,0x410111,0x1d004ca],[0xe003,0x7000c,0x748ac,0x82244,0x380030,0x410111,0x90040a,0x1c000c0],[0xe003,0x248a0,0x7000c,0x82244,0x380030,0x410111,0x47011d,0x90040a,0x1c000c0],[0xe003,0x7000c,0x82244,0x380030,0x410111,0x4349b1,0x90040a,0x1c000c0],[0xe003,0x248a0,0x7000c,0x7e00f,0x82244,0x380030,0x410111,0x90040a,0x1c000c0],[0x1,0xe003,0x248a0,0x7000c,0x82244,0x380030,0x410111,0x90040a,0x1c000c0],[0xe003,0x248a0,0x7000c,0x82244,0x380030,0x410111,0x41e113,0x90040a,0x1c000c0],[0xe003,0x7000c,0x82244,0x380030,0x410111,0x90040a,0x924caa,0x1c000c0],[0xe003,0x248a0,0x7000c,0x82244,0x380030,0x3f003c,0x410111,0x90040a,0x1c000c0],[0xe003,0x7000c,0x82244,0x380030,0x410111,0x90040a,0x1c000c0,0x1fdb75f],[0xe003,0x248a0,0x7000c,0x82244,0x380030,0x3fff3f,0x410111,0x90040a,0x1c000c0],[0x1f00,0xe003,0x248a0,0x7000c,0x82244,0x380030,0x410111,0x90040a,0x1c01fc0],[0xe003,0xff03,0x248a0,0x7000c,0x82244,0x380030,0x410111,0x90040a,0x1c000c0],[0x100,0xe003,0x248a0,0x7000c,0x82244,0x380030,0x410111,0x90040a,0x1c000c0],[0xe003,0x248a0,0x7000c,0x82244,0x380030,0x410111,0x90040a,0x1e490c0],[0x1f00,0xe003,0x248a0,0x7000c,0x82244,0x380030,0x410111,0x901f0a,0x1c000c0],[0xe003,0x248a0,0x7000c,0x82244,0x380030,0x410111,0x411f11,0x90040a,0x1c000c0],[0x1f00,0xe003,0x248a0,0x7000c,0x82244,0x380030,0x410111,0x1d004ca],[0x1f00,0xe003,0x7000c,0x748ac,0x82244,0x380030,0x410111,0x90040a,0x1c000c0],[0x1f00,0xe003,0x248a0,0x7000c,0x82244,0x380030,0x410111,0x90040a,0x1c101d1],[0x1f00,0xe003,0x248a0,0x7000c,0x82244,0x380030,0x410111,0x90040a,0x1c822c4],[0xe003,0x248a0,0x7000c,0x82244,0x380030,0x410111,0x90040a,0xdb6fff,0x1c000c0],[0x1f00,0xe003,0x248a0,0x7000c,0x82244,0x380030,0x3fff3f,0x410111,0x90040a],[0x1f00,0xe003,0x7000c,0x82244,0x380030,0x410111,0x90040a,0x1c000c0,0x1fdb75f],[0x1f00,0xe003,0x248a0,0x7000c,0x82244,0x380030,0x410111,0x90040a,0x1e490c0],[0x1000,0xe003,0x248a0,0x7000c,0x82244,0x380030,0x410111,0x90040a,0x1c000c0],[0xe003,0x248a0,0x7000c,0x82244,0x380030,0x410111,0x90040a,0x1249f00,0x1c000c0],[0x1f00,0xe003,0x248a0,0x7000c,0x82244,0x380030,0x410111,0x1249000,0x1d004ca],[0x1f00,0xe003,0x7000c,0x82244,0x380030,0x410111,0x90040a,0x1249000,0x1c248e0]]
def T1 : List (List ℕ) := T1c.map (fun st => st.map blow)
set_option maxRecDepth 100000 in
def W1 : List (ℕ × ℕ) := [(1,0),(0,1),(2,2),(0,3),(1,4),(1,2),(0,3),(2,4),(11,5),(0,6),(12,7),(12,5),(0,6),(11,7),(1,8),(0,9),(1,10),(2,8),(0,9),(2,10),(0,11),(2,12),(1,12),(1,13),(3,14),(0,15),(4,16),(0,17),(2,13),(0,18),(0,18),(0,19),(0,20),(0,21),(0,11),(3,16),(0,17),(4,14),(0,15),(0,19),(0,20),(0,21),(4,22),(3,22),(11,23),(3,24),(0,25),(2,26),(0,25),(1,26),(3,27),(4,27),(14,28),(12,29),(4,30),(8,31),(12,32),(12,33),(12,34),(12,35),(14,36),(4,37),(12,38),(4,39),(4,40),(12,40),(8,41),(13,42),(12,43),(14,44),(4,45),(12,30),(2,41),(1,42),(12,45),(4,43),(0,44),(4,29),(0,28),(2,46),(2,47),(8,47),(12,48),(8,49),(10,50),(4,33),(0,50),(4,48),(2,49),(4,32),(2,31),(0,36),(4,38),(12,37),(4,35),(4,34),(12,51),(14,52),(0,52),(8,53),(2,53),(12,54),(4,54),(4,51),(13,28),(11,29),(11,33),(11,34),(11,35),(3,30),(7,31),(11,32),(13,36),(3,37),(11,38),(3,39),(3,40),(11,40),(11,43),(13,44),(7,41),(14,42),(3,45),(11,30),(0,50),(2,42),(1,41),(1,46),(7,47),(1,47),(3,48),(1,49),(3,32),(1,31),(11,45),(7,49),(11,48),(0,36),(3,38),(11,37),(3,43),(0,44),(3,29),(0,28),(9,50),(3,33),(3,35),(3,34),(11,51),(13,52),(1,53),(11,54),(0,52),(7,53),(3,54),(3,51),(12,55),(12,56),(12,57),(12,58),(12,59),(11,60),(12,61),(11,62),(0,63),(12,64),(12,65),(0,66),(12,67),(0,68),(0,69),(12,69),(12,70),(12,71),(12,72),(11,73),(12,74),(2,62),(0,64),(12,63),(11,75),(0,72),(0,71),(2,76),(0,77),(0,59),(0,58),(11,76),(12,77),(0,70),(2,75),(0,57),(0,78),(0,79),(12,79),(0,65),(0,67),(12,66),(2,73),(0,74),(0,56),(0,55),(0,61),(2,60),(12,80),(12,81),(0,82),(8,82),(11,83),(0,81),(2,83),(0,80),(11,55),(11,56),(12,60),(11,61),(11,57),(11,58),(11,59),(11,65),(0,66),(11,67),(12,62),(0,63),(11,64),(0,68),(0,69),(11,69),(12,73),(11,74),(11,70),(11,71),(11,72),(1,62),(0,64),(11,63),(12,75),(11,77),(12,76),(0,78),(0,79),(11,79),(0,65),(0,67),(11,66),(1,76),(0,77),(0,72),(0,71),(0,59),(0,58),(1,75),(0,70),(0,57),(0,74),(1,73),(0,61),(1,60),(0,56),(0,55),(11,80),(11,81),(12,83),(0,82),(7,82),(1,83),(0,81),(0,80),(11,84),(12,84),(11,85),(1,86),(11,87),(12,87),(11,88),(0,89),(12,88),(0,89),(3,3),(0,4),(5,2),(0,0),(1,1),(7,5),(3,6),(9,7),(0,2),(9,5),(1,6),(7,7),(1,3),(5,4),(1,11),(0,10),(3,9),(3,19),(3,20),(3,21),(5,13),(1,18),(3,18),(0,8),(0,14),(1,15),(5,12),(0,12),(6,16),(1,17),(0,13),(5,8),(1,9),(5,10),(3,17),(0,16),(6,22),(0,22),(6,14),(3,15),(3,11),(1,19),(1,21),(1,20),(7,23),(5,26),(1,25),(0,24),(0,27),(3,25),(6,27),(0,26),(4,3),(0,4),(8,5),(4,6),(10,7),(6,2),(0,0),(2,1),(10,5),(2,6),(8,7),(0,2),(2,3),(6,4),(4,19),(4,20),(4,21),(2,11),(0,10),(4,9),(6,13),(2,18),(4,18),(2,15),(0,14),(5,22),(0,22),(4,17),(0,16),(0,8),(5,16),(2,17),(6,12),(0,12),(0,13),(6,8),(2,9),(6,10),(4,15),(5,14),(2,19),(2,21),(2,20),(4,11),(8,23),(6,26),(0,27),(2,25),(0,24),(5,27),(4,25),(0,26),(13,5),(6,6),(14,7),(6,3),(3,4),(14,5),(5,6),(13,7),(5,3),(4,4),(4,2),(3,2),(3,0),(5,1),(6,19),(6,21),(6,20),(2,22),(1,22),(5,15),(1,14),(6,17),(1,16),(5,18),(6,18),(5,11),(4,13),(3,10),(6,9),(5,19),(5,21),(5,20),(5,17),(2,16),(6,15),(2,14),(3,13),(6,11),(4,10),(5,9),(4,12),(3,12),(3,8),(4,8),(13,23),(1,27),(4,26),(2,27),(3,26),(5,25),(6,25),(1,24),(0,90),(6,91),(1,92),(13,92),(2,93),(8,94),(13,94),(0,95),(0,90),(5,91),(2,92),(14,92),(1,93),(7,94),(14,94),(0,95),(0,96),(0,97),(0,96),(0,97),(11,98),(13,98),(1,99),(3,90),(4,91),(8,92),(0,92),(5,93),(2,94),(1,94),(13,95),(2,96),(2,97),(5,94),(0,94),(8,95),(4,98),(0,98),(8,99),(5,96),(5,97),(1,96),(1,97),(7,98),(8,98),(0,99),(1,90),(2,91),(5,92),(10,92),(0,93),(3,96),(3,97),(11,94),(10,94),(3,95),(4,90),(3,91),(7,92),(0,92),(6,93),(3,98),(0,98),(7,99),(6,94),(0,94),(7,95),(6,96),(6,97),(4,96),(4,97),(2,90),(1,91),(6,92),(9,92),(0,93),(12,94),(9,94),(4,95),(4,94),(3,94),(11,95),(6,90),(0,91),(11,92),(3,92),(4,93),(5,90),(0,91),(12,92),(4,92),(3,93),(13,100),(5,101),(0,100),(7,101),(8,100),(2,101),(0,100),(8,101),(7,100),(1,101),(3,100),(9,101),(4,100),(10,101),(11,100),(0,101),(5,102),(0,103),(2,104),(7,105),(4,106),(2,107),(2,102),(1,103),(1,104),(8,105),(3,106),(1,107),(1,102),(2,103),(0,104),(9,105),(0,106),(0,107),(0,104),(10,105),(0,106),(0,107),(0,102),(5,103),(6,108),(1,109),(5,110),(5,108),(2,109),(6,110),(6,111),(5,111),(4,108),(2,110),(0,109),(3,111),(0,111),(4,111),(2,108),(5,109),(4,110),(2,111),(3,108),(1,110),(0,109),(0,111),(1,111),(1,108),(6,109),(3,110),(0,108),(0,110),(3,109),(0,108),(0,110),(4,109),(7,112),(5,113),(0,114),(2,113),(0,114),(1,113),(3,114),(4,114),(0,113),(13,31),(9,32),(6,30),(10,28),(9,29),(10,36),(6,37),(9,38),(9,33),(6,39),(6,40),(9,40),(9,34),(9,35),(8,42),(13,41),(14,50),(5,46),(5,47),(13,47),(6,33),(9,48),(13,49),(6,43),(1,44),(5,41),(0,42),(6,29),(1,28),(9,45),(6,45),(9,30),(9,43),(10,44),(5,49),(6,48),(6,35),(6,34),(6,32),(5,31),(3,50),(1,36),(9,37),(6,38),(9,51),(13,53),(1,52),(10,52),(6,54),(5,53),(6,51),(9,54),(10,58),(10,59),(8,62),(4,63),(10,64),(10,57),(10,55),(10,56),(10,65),(4,66),(10,67),(4,68),(4,69),(10,69),(8,60),(10,61),(4,70),(10,72),(10,71),(6,75),(4,57),(8,76),(10,77),(4,71),(4,72),(6,73),(4,74),(4,56),(4,55),(10,70),(6,76),(4,77),(4,59),(4,58),(8,75),(6,62),(4,64),(10,63),(8,73),(10,74),(4,61),(6,60),(4,78),(10,79),(4,79),(4,65),(10,66),(4,67),(10,80),(14,82),(4,81),(2,82),(10,81),(6,83),(4,80),(8,83),(13,62),(6,63),(14,64),(14,58),(14,59),(14,65),(6,66),(14,67),(13,60),(14,61),(14,57),(6,68),(6,69),(14,69),(14,55),(14,56),(6,70),(4,73),(6,74),(6,71),(6,72),(6,56),(6,55),(4,75),(13,76),(14,77),(6,57),(14,72),(14,71),(6,78),(14,79),(6,79),(6,77),(4,76),(6,61),(4,60),(13,75),(6,65),(6,67),(14,66),(14,74),(13,73),(6,59),(6,58),(14,70),(4,62),(14,63),(6,64),(14,80),(6,81),(10,82),(4,83),(13,83),(5,82),(6,80),(14,81),(13,8),(8,12),(13,12),(14,11),(9,14),(14,15),(13,13),(8,2),(12,16),(14,17),(8,8),(10,9),(13,10),(14,9),(8,10),(10,1),(8,0),(8,13),(9,16),(10,17),(10,11),(13,2),(12,14),(10,15),(10,19),(10,20),(10,21),(14,18),(10,18),(13,4),(10,3),(6,5),(4,7),(10,6),(12,22),(9,22),(8,4),(14,3),(14,19),(14,20),(14,21),(4,5),(14,6),(6,7),(14,25),(9,24),(10,25),(8,26),(9,27),(13,26),(4,23),(12,27),(8,86),(10,89),(14,89),(4,85),(6,87),(4,87),(6,88),(6,84),(4,88),(4,84),(9,58),(9,59),(9,57),(9,55),(9,56),(7,62),(3,63),(9,64),(9,65),(3,66),(9,67),(3,68),(3,69),(9,69),(7,60),(9,61),(9,72),(9,71),(3,70),(5,75),(3,57),(7,76),(9,77),(9,70),(3,72),(3,71),(5,76),(3,77),(3,59),(3,58),(7,75),(5,62),(3,64),(9,63),(7,73),(9,74),(5,73),(3,74),(3,56),(3,55),(3,61),(5,60),(3,78),(9,79),(3,79),(3,65),(9,66),(3,67),(9,80),(13,82),(1,82),(9,81),(3,81),(5,83),(3,80),(7,83),(14,31),(10,32),(9,36),(5,37),(10,38),(5,30),(9,28),(10,29),(10,33),(5,39),(5,40),(10,40),(10,34),(10,35),(13,50),(7,42),(14,41),(6,46),(6,47),(14,47),(5,33),(10,48),(14,49),(2,44),(5,43),(5,45),(6,49),(5,48),(5,35),(5,34),(6,41),(0,42),(5,29),(2,28),(10,45),(10,30),(10,43),(9,44),(5,32),(6,31),(4,50),(2,36),(10,37),(5,38),(10,51),(14,53),(5,54),(2,52),(9,52),(6,53),(5,51),(10,54),(13,65),(5,66),(13,67),(14,60),(13,61),(14,62),(5,63),(13,64),(13,58),(13,59),(13,57),(5,68),(5,69),(13,69),(13,55),(13,56),(5,78),(13,79),(5,79),(5,74),(3,73),(3,75),(5,77),(3,76),(5,61),(3,60),(13,77),(14,76),(14,75),(5,65),(5,67),(13,66),(13,74),(14,73),(5,70),(5,71),(5,72),(5,56),(5,55),(5,57),(13,72),(13,71),(5,59),(5,58),(13,70),(3,62),(13,63),(5,64),(13,80),(3,83),(14,83),(5,81),(9,82),(6,82),(5,80),(13,81),(13,11),(10,14),(13,15),(14,8),(7,12),(14,12),(14,13),(7,2),(11,16),(13,17),(9,19),(9,20),(9,21),(14,10),(9,9),(7,13),(13,18),(9,18),(14,4),(9,3),(9,17),(10,16),(5,5),(3,7),(9,6),(11,22),(10,22),(7,8),(13,9),(7,10),(9,1),(7,0),(9,11),(14,2),(11,14),(9,15),(7,4),(13,3),(13,19),(13,20),(13,21),(3,5),(13,6),(5,7),(13,25),(7,26),(10,27),(10,24),(9,25),(14,26),(3,23),(11,27),(9,89),(7,86),(13,89),(3,85),(5,87),(5,88),(3,87),(5,84),(3,88),(3,84),(7,34),(7,35),(7,33),(8,28),(7,29),(0,30),(8,36),(0,37),(7,38),(0,39),(0,40),(7,40),(11,31),(7,32),(1,50),(8,44),(7,43),(7,45),(3,36),(0,38),(7,37),(11,49),(7,48),(5,42),(0,41),(0,48),(0,49),(0,32),(0,31),(0,46),(11,47),(0,47),(0,45),(7,30),(11,41),(10,42),(0,43),(3,44),(0,29),(3,28),(0,35),(0,34),(12,50),(0,33),(7,51),(7,54),(0,53),(8,52),(3,52),(0,54),(0,51),(11,53),(9,60),(7,61),(7,55),(7,56),(7,65),(1,66),(7,67),(7,57),(9,62),(1,63),(7,64),(1,68),(1,69),(7,69),(7,58),(7,59),(7,74),(9,73),(1,78),(1,79),(7,79),(9,75),(1,65),(1,67),(7,66),(7,77),(9,76),(7,70),(0,62),(1,64),(7,63),(7,71),(7,72),(1,77),(0,76),(1,74),(0,73),(1,61),(0,60),(0,75),(1,72),(1,71),(1,59),(1,58),(1,56),(1,55),(1,70),(1,57),(7,80),(9,83),(7,81),(0,83),(3,82),(1,81),(1,80),(11,82),(7,84),(9,84),(7,85),(7,88),(9,87),(3,89),(7,87),(0,86),(9,88),(1,89),(10,60),(8,61),(8,65),(2,66),(8,67),(8,55),(8,56),(10,62),(2,63),(8,64),(8,57),(2,68),(2,69),(8,69),(8,58),(8,59),(2,78),(2,79),(8,79),(8,74),(10,73),(10,75),(2,65),(2,67),(8,66),(8,77),(10,76),(2,74),(0,73),(2,77),(0,76),(2,61),(0,60),(0,75),(8,70),(0,62),(2,64),(8,63),(8,71),(8,72),(2,71),(2,72),(2,56),(2,55),(2,70),(2,59),(2,58),(2,57),(8,80),(10,83),(0,83),(8,81),(2,81),(4,82),(2,80),(12,82),(12,36),(2,37),(14,38),(10,31),(14,32),(14,34),(14,35),(2,30),(14,33),(2,39),(2,40),(14,40),(12,28),(14,29),(8,50),(5,44),(2,43),(4,49),(2,48),(2,35),(2,34),(2,45),(14,48),(10,49),(4,46),(4,47),(10,47),(2,33),(11,42),(10,41),(14,45),(6,50),(5,36),(2,38),(14,37),(12,44),(14,43),(4,41),(3,42),(2,29),(5,28),(2,32),(4,31),(14,30),(14,51),(2,54),(10,53),(14,54),(5,52),(4,53),(2,51),(12,52),(12,19),(12,21),(12,20),(8,15),(14,14),(7,22),(14,22),(2,5),(0,7),(12,6),(12,17),(14,16),(8,11),(10,10),(12,9),(8,18),(12,18),(10,4),(12,3),(11,13),(7,16),(8,17),(10,8),(10,13),(11,2),(11,12),(10,12),(8,19),(8,21),(8,20),(0,5),(2,7),(8,6),(12,15),(7,14),(8,9),(11,10),(8,1),(10,0),(11,8),(11,4),(8,3),(12,11),(10,2),(14,27),(11,26),(8,25),(7,27),(7,24),(10,26),(0,23),(12,25),(12,89),(10,86),(8,89),(0,85),(2,88),(2,84),(0,87),(2,87),(0,88),(0,84),(8,34),(8,35),(8,33),(7,28),(8,29),(7,36),(0,37),(8,38),(0,30),(0,39),(0,40),(8,40),(12,31),(8,32),(2,50),(7,44),(8,43),(8,45),(4,36),(0,38),(8,37),(12,49),(8,48),(0,48),(0,49),(6,42),(0,41),(0,32),(0,31),(0,46),(12,47),(0,47),(0,45),(8,30),(12,41),(9,42),(4,44),(0,43),(0,35),(0,34),(11,50),(0,29),(4,28),(0,33),(8,51),(8,54),(0,53),(7,52),(0,54),(4,52),(0,51),(12,53),(8,84),(10,84),(8,85),(8,88),(10,87),(4,89),(8,87),(0,86),(10,88),(2,89),(13,34),(13,35),(11,36),(1,37),(13,38),(9,31),(13,32),(13,33),(1,30),(1,39),(1,40),(13,40),(11,28),(13,29),(9,49),(13,48),(5,50),(13,45),(6,36),(1,38),(13,37),(11,44),(13,43),(7,50),(3,49),(1,48),(6,44),(1,43),(1,35),(1,34),(1,45),(3,46),(3,47),(9,47),(1,33),(12,42),(9,41),(4,42),(3,41),(1,32),(3,31),(1,29),(6,28),(13,30),(13,51),(13,54),(1,54),(9,53),(3,53),(6,52),(1,51),(11,52),(8,22),(13,22),(11,19),(11,21),(11,20),(7,15),(13,14),(1,5),(0,7),(11,6),(11,17),(13,16),(7,17),(8,16),(7,19),(7,21),(7,20),(0,5),(1,7),(7,6),(11,15),(8,14),(7,11),(7,18),(11,18),(9,10),(11,9),(9,4),(11,3),(12,13),(9,13),(9,8),(12,2),(12,12),(9,12),(12,10),(7,9),(12,4),(7,3),(11,11),(7,1),(9,0),(12,8),(9,2),(13,27),(8,27),(12,26),(7,25),(9,26),(8,24),(0,23),(11,25),(11,89),(7,89),(9,86),(0,85),(1,88),(1,84),(0,88),(0,84),(0,87),(1,87),(13,84),(14,84),(13,85),(13,88),(14,87),(6,89),(14,88),(13,87),(5,89),(3,86),(11,108),(7,110),(13,109),(12,108),(8,110),(14,109),(9,111),(10,111),(7,104),(5,105),(7,107),(11,106),(7,108),(8,109),(11,110),(11,111),(10,103),(7,102),(7,111),(12,111),(9,108),(13,110),(10,109),(14,111),(11,104),(2,105),(11,107),(7,106),(8,108),(7,109),(12,110),(9,103),(8,102),(8,111),(13,111),(10,108),(14,110),(9,109),(12,104),(1,105),(12,107),(8,106),(8,103),(9,102),(13,108),(11,109),(9,110),(7,103),(10,102),(14,108),(12,109),(10,110),(9,104),(0,105),(13,106),(9,107),(13,114),(7,113),(8,114),(8,113),(7,114),(9,113),(10,113),(0,112),(11,114),(7,115),(8,115),(9,115),(10,115),(0,116),(0,117),(6,118),(5,118),(5,119),(6,119),(5,115),(4,118),(1,119),(0,119),(2,119),(2,118),(4,119),(2,115),(3,118),(0,119),(3,119),(1,118),(1,115),(0,118),(0,118),(0,115)]
set_option maxRecDepth 100000 in
def T2c : List (List ℕ) := [[0xe003,0x7000c,0x380030,0x410111,0x12cb244,0x1b4940a,0x1c000c0],[0xe003,0x7000c,0x82244,0x380030,0x410111,0x1b4940a,0x1e490c0],[0x1f00,0xe003,0x248a0,0x71f0c,0x82244,0x410111,0x1d004ca],[0xe003,0x7000c,0x82244,0x380030,0x410111,0x1b4940a,0x1d004ca],[0xe003,0x7000c,0x380030,0x410111,0x98264e,0x1b4940a,0x1c000c0],[0xe003,0xff03,0x248a0,0x7000c,0x82244,0x410111,0xb8043a],[0xe003,0x7000c,0x82244,0x410111,0x90040a,0x13c9030,0x1e490c0],[0xe003,0x82244,0x410111,0x90040a,0x127900c,0x13c9030,0x1c000c0],[0xe003,0x82244,0x380030,0x410111,0x90040a,0x127900c,0x1e490c0],[0xe003,0x7000c,0x410111,0x90040a,0x12cb244,0x13c9030,0x1c000c0],[0x1f00,0xe003,0x248a0,0x83f44,0x380030,0x47011d,0x90040a],[0x1f00,0xe003,0x248a0,0x7000c,0x82244,0x411f11,0x1d004ca],[0xe003,0x7000c,0x380030,0x410111,0x126d8a0,0x1b4940a,0x1c000c0],[0xe003,0x82244,0x380030,0x90040a,0x127900c,0x1659111,0x1c000c0],[0x1f00,0xe003,0x248a0,0x71f0c,0x82244,0x410111,0xb8043a],[0x1f00,0xe003,0x248a0,0x7000c,0x82244,0x410111,0xb81f3a],[0xe003,0x7000c,0x82244,0x380030,0x90040a,0x1659111,0x1c101d1],[0xe003,0x7000c,0x380030,0x410111,0x98264e,0x12cb244,0x1c000c0],[0xe003,0x82244,0x380030,0x47011d,0x90040a,0x1659111,0x1c000c0],[0xe003,0x7000c,0x380030,0x410111,0x924caa,0x1b4940a,0x1c000c0],[0xe003,0x82244,0x380030,0x410111,0x90040a,0x167911d,0x1c000c0],[0xe003,0xff03,0x248a0,0x7000c,0x82244,0x410111,0x1d004ca],[0xe003,0x7000c,0x748ac,0x82244,0x380030,0x90040a,0x1e490c0],[0xe003,0x248a0,0x7000c,0x82244,0x380030,0x411f11,0xb8043a],[0xe003,0x7000c,0x82244,0x380030,0x410111,0x4349b1,0x901f0a],[0xe003,0x82244,0xa6ae4,0x380030,0x411f11,0x90040a,0x1c000c0],[0xe003,0x82244,0x380030,0x410111,0x90040a,0x127f00f,0x1c000c0],[0xe003,0x82244,0x380030,0x411f11,0x435fb1,0x90040a,0x1c000c0],[0xe003,0x7000c,0x82244,0x380030,0x411f11,0x90040a,0x924caa],[0xe003,0x82244,0x380030,0x411f11,0x90040a,0x924caa,0x1c000c0],[0xe003,0x7000c,0x748ac,0x82244,0x380030,0x410111,0x901f0a],[0xe003,0x82244,0x380030,0x492355,0x90040a,0x127900c,0x1c000c0],[0xe003,0x7000c,0x410111,0x90040a,0x924caa,0x13c9030,0x1c000c0],[0xe003,0x7000c,0x82244,0x410111,0x4349b1,0x13c9030,0x1c000c0],[0xe003,0x7000c,0x410111,0x4349b1,0x90040a,0x13c9030,0x1c000c0],[0xe003,0x7000c,0x410111,0x90040a,0x13c9030,0x1c000c0,0x1c248e0],[0xe003,0x82244,0x380030,0x790131,0x90040a,0x127900c,0x1c000c0],[0xe003,0x7000c,0x748ac,0x82244,0x410111,0x901f0a,0x1c000c0],[0xe003,0x7000c,0x82244,0x380030,0x410111,0x901f0a,0x925faa],[0xe003,0x7000c,0x82244,0xa6ae4,0x380030,0x411f11,0x90040a],[0xe003,0x7000c,0x82244,0x410111,0x4349b1,0x901f0a,0x1c000c0],[0xe003,0x7000c,0x82244,0x380030,0x410111,0x4349b1,0x1e490c0],[0xe003,0x82244,0x380030,0x90040a,0xd1051b,0x127900c,0x1c000c0],[0xe003,0x82244,0x380030,0x90040a,0x127900c,0x167911d,0x1c000c0],[0xe003,0x7000c,0x748ac,0x82244,0x380030,0x411f11,0x90040a],[0xe003,0x7000c,0x748ac,0x83f44,0x410111,0x90040a,0x1c000c0],[0xe003,0x7000c,0x82244,0x380030,0x411f11,0x435fb1,0x90040a],[0xe003,0x82244,0x380030,0x411f11,0x90040a,0x1c000c0,0x1fdb75f],[0xe003,0x7000c,0x410111,0x90040a,0x13c9030,0x1c000c0,0x1fdb75f],[0xe003,0x7000c,0x82244,0x380030,0x410111,0x901f0a,0x1fdb75f],[0xe003,0x82244,0x380030,0x90040a,0x127900c,0x1befeee,0x1c000c0],[0xe003,0x7000c,0x82244,0x380030,0x410111,0x1e490c0,0x1fdb75f],[0xe003,0x82244,0x380030,0x410111,0x90040a,0xd86ff3,0x1c000c0],[0xe003,0x7000c,0x82244,0x380030,0x411f11,0x90040a,0x1fdb75f],[0xe003,0x248a0,0x7000c,0x82244,0x380030,0x411f11,0x901f0a],[0x1f00,0xe003,0x248a0,0x7000c,0x82244,0x411f11,0xb8043a],[0xe003,0x82244,0x380030,0x411f11,0x4349b1,0x90040a,0x1c000c0],[0xe003,0x82244,0x380030,0x47011d,0x90040a,0x127900c,0x1c000c0],[0xe003,0x7000c,0x82244,0x380030,0x411f11,0x4349b1,0x90040a],[0xe003,0x7000c,0x82244,0x380030,0x410111,0x901f0a,0x924caa],[0xe003,0x82244,0x380030,0x47011d,0x90040a,0x124f003,0x1c000c0],[0x1f00,0xe003,0x248a0,0x82244,0x410111,0xb8043a,0x1f800f0],[0x1f00,0xe003,0x248a0,0x7000c,0x82244,0x47011d,0x1d004ca],[0x1f00,0xe003,0x248a0,0x382274,0x410111,0xb8043a,0x1c000c0],[0x1f00,0xe003,0x7000c,0x748ac,0x82244,0x410111,0x1d004ca],[0x1f00,0x248a0,0x7e00f,0x82244,0x38e033,0x410111,0x90040a],[0x1f00,0xe003,0x248a0,0x7e00f,0x82244,0x410111,0xb8043a],[0x1f00,0xe003,0x248a0,0x82244,0x410111,0x1d004ca,0x1f800f0],[0x1f00,0x248a0,0x7e00f,0x82244,0x3f003c,0x410111,0x90040a],[0x1f00,0xe003,0x248a0,0x7e00f,0x82244,0x410111,0x1d004ca],[0x1f00,0xe003,0x248a0,0x7000c,0x82244,0x1c101d1,0x1d004ca],[0x1f00,0xe003,0x7000c,0x748ac,0x82244,0x410111,0xb8043a],[0x1f00,0xe003,0x82244,0xa6ae4,0x380030,0x47011d,0x90040a],[0x1f00,0xe003,0x7000c,0x82244,0x4349b1,0x924caa,0x1c000c0],[0x1f00,0xe003,0x7000c,0x82244,0x4349b1,0xd1051b,0x1c000c0],[0x1f00,0xe003,0x7000c,0x82244,0x410111,0x4349b1,0x1d004ca],[0x1f00,0xe003,0x248a0,0x82244,0xf224c,0x410111,0xb8043a],[0x1f00,0xe003,0x7000c,0x82244,0x3a48b0,0x4349b1,0x90040a],[0x1f00,0xe003,0x248a0,0x7000c,0x82244,0x410111,0xba4cba],[0x1f00,0xe003,0x7000c,0x82244,0x380030,0x4349b1,0x924caa],[0x1f00,0xe003,0x82244,0xa6ae4,0x380030,0x90040a,0x1c101d1],[0x1f00,0xe003,0x82244,0x380030,0x4349b1,0x47011d,0x90040a],[0x1f00,0xe003,0x7000c,0x380030,0x410111,0x924caa,0x98264e],[0x1f00,0xe003,0x7000c,0x82244,0x410111,0x4349b1,0xb8043a],[0x1f00,0xe003,0x7000c,0x82244,0x380030,0x4349b1,0xd1051b],[0x1f00,0xe003,0x82244,0x380030,0x90040a,0x924caa,0x1c101d1],[0x1f00,0xe003,0x82244,0x380030,0x47011d,0x90040a,0x924caa],[0x1f00,0xe003,0x7000c,0x410111,0x924caa,0x98264e,0x1c000c0],[0xe003,0x82244,0x380030,0x47011d,0x90040a,0x167911d,0x1c000c0],[0x1f00,0xe003,0x248a0,0x82244,0x47011d,0xb8043a],[0x1f00,0xe003,0x248a0,0x7000c,0x82244,0x47011d,0xb8043a],[0x1f00,0xe003,0x248a0,0x82244,0x410111,0x47011d,0xb8043a],[0x1f00,0xe003,0x82244,0x380030,0x47011d,0x4749bd,0x90040a],[0xe003,0x82244,0x380030,0x47011d,0x90040a,0xdb6fff,0x1c000c0],[0x1f00,0xe003,0x248a0,0x82244,0x410111,0x1d004ca,0x1f8fff3],[0x1f00,0xe003,0x7000c,0x82244,0x410111,0xb8043a,0x1fdb75f],[0x1f00,0xe003,0x248a0,0x82244,0x410111,0xb8043a,0x1f8fff3],[0x1f00,0xe003,0x82244,0x380030,0x47011d,0x90040a,0x1fdb75f],[0x1f00,0xe003,0x82244,0x380030,0x90040a,0x1c101d1,0x1fdb75f],[0x1f00,0xe003,0x248a0,0x7000c,0x82244,0x2ffb35,0x410111],[0x1f00,0xe003,0x248a0,0x71f0c,0x82244,0x410111,0x1e490c0],[0xe003,0x7000c,0x82244,0x380030,0x410111,0x1249f00,0x126d8a0],[0x1f00,0xe003,0x82244,0x410111,0x13c9030,0x1b4940a,0x1c000c0],[0x1f00,0xe003,0x7000c,0x90040a,0x1249000,0x1659111,0x1c248e0],[0x1f00,0xe003,0x82244,0x380030,0x410111,0x1b4940a,0x1e490c0],[0x1f00,0xe003,0x7000c,0x380030,0x410111,0x126d8a0,0x12cb244],[0x1f00,0xe003,0x7000c,0x410111,0x126d8a0,0x12cb244,0x1c000c0],[0xe003,0xff03,0x248a0,0x7000c,0x82244,0x410111,0x13c9030],[0x1f00,0xe003,0x248a0,0x7000c,0x82244,0x410111,0x13ed8b0],[0x1f00,0xe003,0x7000c,0x82244,0x4349b1,0x126d8a0,0x1c000c0],[0x1f00,0xe003,0x7000c,0x410111,0x90040a,0x1659111,0x1c248e0],[0x1f00,0xe003,0x7000c,0x82244,0x380030,0x4349b1,0x126d8a0],[0x1f00,0xe003,0x82244,0x410111,0x90040a,0x13c9030,0x1e490c0],[0x1f00,0xe003,0x248a0,0x82244,0x410111,0x127900c,0x1e490c0],[0xe003,0x82244,0x380030,0x410111,0x901f0a,0x1249f00,0x1c000c0],[0x1f00,0xe003,0x410111,0x90040a,0x12cb244,0x13c9030,0x1c000c0],[0x1f00,0xe003,0x248a0,0x83f44,0x380030,0x90040a,0x127900c],[0x1f00,0xe003,0x7000c,0x411f11,0x90040a,0x1249000,0x1c248e0],[0x1f00,0xe003,0x248a0,0x71f0c,0x82244,0x410111,0x13c9030],[0xe003,0x7000c,0x410111,0x90040a,0x1249f00,0x126d8a0,0x1c000c0],[0x1f00,0xe003,0x82244,0x380030,0x90040a,0x126d8a0,0x127900c],[0x1f00,0xe003,0x7000c,0x410111,0x126d8a0,0x1b4940a,0x1c000c0],[0x1f00,0xe003,0x7000c,0x410111,0x90040a,0x1249000,0x1c25fe0],[0xe003,0xff03,0x248a0,0x7000c,0x82244,0x410111,0x1e490c0],[0x1f00,0xe003,0x7000c,0x410111,0x924caa,0x126d8a0,0x1c000c0],[0x1f00,0xe003,0x7000c,0x82244,0x4349b1,0x1659111,0x1c000c0],[0x1f00,0xe003,0x248a0,0x7000c,0x82244,0x411f11,0x1e490c0],[0xe003,0x82244,0x380030,0x410111,0x90040a,0x1249f00,0x1e490c0],[0x1f00,0xe003,0x248a0,0x82244,0x410111,0x127900c,0x13c9030],[0x1f00,0xe003,0x82244,0x380030,0x90040a,0x1659111,0x1e490c0],[0xe003,0x82244,0x380030,0x90040a,0x1249f00,0x1659111,0x1c000c0],[0x1f00,0xe003,0x248a0,0x7000c,0x82244,0x410111,0x13c9f30],[0x1f00,0xe003,0x7000c,0x410111,0x1249000,0x1b4940a,0x1c248e0],[0xe003,0x82244,0x380030,0x411f11,0x90040a,0x1659111,0x1c000c0],[0xe003,0x82244,0x380030,0x410111,0x90040a,0x124ff03,0x1c000c0],[0x1f00,0xe003,0x7000c,0x410111,0x924caa,0x1b4940a,0x1c000c0],[0x1f00,0xe003,0x7000c,0x410111,0x90040a,0x1b4940a,0x1c248e0],[0x1f00,0xe003,0x7000c,0x82244,0x380030,0x4349b1,0x1659111],[0x1f00,0xe003,0x82244,0x380030,0x90040a,0x1659111,0x1c101d1],[0x1f00,0xe003,0x248a0,0x7000c,0x82244,0x411f11,0x13c9030],[0xe003,0x82244,0x380030,0x411f11,0x90040a,0x124f003,0x1c000c0],[0xe003,0x82244,0x380030,0x411f11,0x90040a,0x1659f11,0x1c000c0],[0x1f00,0xe003,0x248a0,0x7e00f,0x82244,0x410111,0x13c9030],[0x1f00,0xe003,0x248a0,0x7e00f,0x82244,0x410111,0x1e490c0],[0x1f00,0xe003,0x82244,0x380030,0x3a48b0,0x90040a,0x1e490c0],[0x1f00,0xe003,0x248a0,0x82244,0x410111,0x1e490c0,0x1e790cc],[0x1f00,0xe003,0x82244,0xa6ae4,0x380030,0x90040a,0x127900c],[0x1f00,0xe003,0x7000c,0x82244,0x410111,0x4349b1,0x1e490c0],[0x1f00,0xe003,0x82244,0xa6ae4,0x380030,0x90040a,0x1e490c0],[0x1f00,0xe003,0x7000c,0x82244,0x410111,0x4349b1,0x13c9030],[0x1f00,0xe003,0x82244,0x3a48b0,0x90040a,0x127900c],[0x1f00,0xe003,0x82244,0x380030,0x3a48b0,0x90040a,0x127900c],[0x1f00,0xe003,0x248a0,0x82244,0xf224c,0x410111,0x13c9030],[0x1f00,0xe003,0x248a0,0x82244,0x410111,0x47011d,0x13c9030],[0x1f00,0xe003,0x248a0,0x82244,0x410111,0x13c9030,0x13f903c],[0x1f00,0xe003,0x82244,0x380030,0x90040a,0x924caa,0x1e490c0],[0x1f00,0xe003,0x82244,0x380030,0x90040a,0x924caa,0x127900c],[0x1f00,0xe003,0x82244,0x380030,0x90040a,0x127900c,0x127d8ac],[0xe003,0x82244,0x380030,0x411f11,0x90040a,0xdb6fff,0x1c000c0],[0x1f00,0xe003,0x248a0,0x82244,0x410111,0x1e490c0,0x1f8fff3],[0x1f00,0xe003,0x7000c,0x82244,0x410111,0x13c9030,0x1fdb75f],[0x1f00,0xe003,0x248a0,0x82244,0x410111,0x13c9030,0x1f8fff3],[0x1f00,0xe003,0x82244,0x380030,0x90040a,0x127900c,0x1fdb75f],[0x1f00,0xe003,0x82244,0x380030,0x90040a,0x1e490c0,0x1fdb75f],[0x1f00,0xe003,0x248a0,0x7000c,0x82244,0x1b6f3f,0x410111],[0xe003,0x82244,0x380030,0x411f11,0x90040a,0x1249f00,0x1c000c0],[0x1f00,0xe003,0x7000c,0x410111,0x901f0a,0x1249000,0x1c248e0],[0x1f00,0xe003,0x248a0,0x7000c,0x82244,0x1c101d1,0x1e490c0],[0x1f00,0xe003,0x248a0,0x82244,0x410111,0x1c700cc,0x1e490c0],[0x1f00,0xe003,0x248a0,0x82244,0x3f003c,0x410111,0x13c9030],[0x1f00,0xe003,0x7000c,0x410111,0x90040a,0x124f003,0x1c248e0],[0xe003,0x7000c,0x748ac,0x82244,0x380030,0x90040a,0x1249f00],[0xe003,0x7000c,0x82244,0x380030,0x410111,0x4349b1,0x1249f00],[0xe003,0x82244,0x380030,0x90040a,0xd1051b,0x1249f00,0x1c000c0],[0xe003,0x82244,0x380030,0x790131,0x90040a,0x1249f00,0x1c000c0],[0xe003,0x82244,0x380030,0x90040a,0x1249f00,0x1659f11,0x1c000c0],[0xe003,0x7000c,0x410111,0x90040a,0x924caa,0x1249f00,0x1c000c0],[0xe003,0x82244,0x380030,0x492355,0x90040a,0x1249f00,0x1c000c0],[0xe003,0x7000c,0x82244,0x410111,0x4349b1,0x1249f00,0x1c000c0],[0xe003,0x7000c,0x410111,0x4349b1,0x90040a,0x1249f00,0x1c000c0],[0xe003,0x7000c,0x410111,0x90040a,0x1249f00,0x126dfa0,0x1c000c0],[0xe003,0x7000c,0x410111,0x90040a,0x1249f00,0x1c248e0],[0xe003,0x7000c,0x410111,0x90040a,0x1249f00,0x1c000c0,0x1c248e0],[0xe003,0x7000c,0x82244,0x380030,0x410111,0x1249f00,0x126dfa0],[0xe003,0x82244,0x380030,0x90040a,0x1249f00,0x1befeee,0x1c000c0],[0xe003,0x7000c,0x410111,0x90040a,0x1249f00,0x1c000c0,0x1fdb75f],[0xe003,0x7000c,0x82244,0x380030,0x410111,0x1249f00,0x1fdb75f],[0xe003,0x82244,0x380030,0x410111,0x90040a,0xdb60ff,0x1c000c0],[0x1f00,0xe003,0x7000c,0x410111,0x90040a,0x1249f00,0x1c248e0],[0x1f00,0xe003,0x7000c,0x4349b1,0xd1051b,0x1249000,0x1c000c0],[0x1f00,0xe003,0x7000c,0x4349b1,0x492355,0x1249000,0x1c000c0],[0x1f00,0xe003,0x7000c,0x82244,0x3a48b0,0x4349b1,0x1249000],[0x1f00,0xe003,0x7000c,0x410111,0xd1051b,0x1249000,0x1c248e0],[0x1f00,0xe003,0x7000c,0x90040a,0xd1051b,0x1249000,0x1c248e0],[0x1f00,0xe003,0x82244,0x380030,0xd1051b,0x1249000,0x1c101d1],[0x1f00,0xe003,0x7000c,0x380030,0x4349b1,0x492355,0x1249000],[0x1f00,0xe003,0x7000c,0x410111,0x97040e,0x1249000,0x1c248e0],[0x1f00,0xe003,0x7000c,0x410111,0x90040a,0x1249000,0x1c2e8e3],[0x1f00,0xe003,0x7000c,0x410111,0x90040a,0xdb6fff,0x1c248e0],[0x1f00,0xe003,0x7000c,0x410111,0x1249000,0x16ffbf5,0x1c248e0],[0x1f00,0xe003,0x7000c,0x90040a,0x1249000,0x1befeee,0x1c248e0],[0x1f00,0xe003,0x7000c,0x3db71f,0x410111,0x90040a,0x1249000],[0x1f00,0xe003,0x248a0,0x71f0c,0x82244,0x90040a,0x1e490c0],[0xe003,0x7000c,0x82244,0x380030,0x410111,0x1249f00,0x1b4940a],[0x1f00,0xe003,0x82244,0x410111,0x90040a,0x1279f0c,0x1c000c0],[0x1f00,0xe003,0x82244,0x380030,0x47011d,0x1249000,0x1b4940a],[0x1f00,0xe003,0x7000c,0x380030,0x410111,0x12cb244,0x1b4940a],[0x1f00,0xe003,0x7000c,0x82244,0x410111,0x13c9030,0x1b4940a],[0x1f00,0xe003,0x7000c,0x410111,0x12cb244,0x1b4940a,0x1c000c0],[0xe003,0xff03,0x82244,0x380030,0x410111,0x90040a,0x127900c],[0xe003,0x7000c,0x82244,0x380030,0x410111,0x901f0a,0x1b4940a],[0xe003,0x7000c,0x82244,0x380030,0x410111,0x90040a,0x124ff03],[0x1f00,0xe003,0x82244,0x380030,0x47011d,0x90040a,0x1b4940a],[0x1f00,0xe003,0x7000c,0x380030,0x410111,0x98264e,0x1b4940a],[0x1f00,0xe003,0x7000c,0x82244,0x410111,0xb8043a,0x1b4940a],[0x1f00,0xe003,0x7000c,0x410111,0x98264e,0x1b4940a,0x1c000c0],[0x1f00,0xe003,0x83f44,0x380030,0x410111,0x90040a,0x127900c],[0x1f00,0xe003,0x82244,0x411f11,0x90040a,0x127900c,0x1c000c0],[0xe003,0x7000c,0x82244,0x410111,0x90040a,0x1249f00,0x13c9030],[0x1f00,0xe003,0x82244,0x410111,0x90040a,0x127900c,0x1e490c0],[0x1f00,0xe003,0x82244,0x47011d,0x90040a,0x1249000,0x13c9030],[0x1f00,0xe003,0x82244,0x410111,0x90040a,0x127900c,0x13c9030],[0x1f00,0xe003,0x7000c,0x410111,0x90040a,0x12cb244,0x13c9030],[0x1f00,0xe003,0x82244,0x381f30,0x410111,0x90040a,0x127900c],[0x1f00,0xe003,0x82244,0x410111,0x90040a,0x127900c,0x1c01fc0],[0xe003,0x7000c,0x380030,0x410111,0x90040a,0x1249f00,0x12cb244],[0x1f00,0xe003,0x82244,0x90040a,0x127900c,0x1659111,0x1c000c0],[0x1f00,0xe003,0x7000c,0x410111,0xb8043a,0x1249000,0x126d8a0],[0x1f00,0xe003,0x7000c,0x380030,0x410111,0x126d8a0,0x1b4940a],[0xe003,0xff03,0x248a0,0x7000c,0x82244,0x90040a,0x1e490c0],[0xe003,0xff03,0x248a0,0x82244,0x410111,0x13c9030,0x1c000c0],[0x1f00,0xe003,0x82244,0x380030,0x47011d,0x90040a,0x12cb244],[0x1f00,0xe003,0x82244,0x380030,0x410111,0x90040a,0x12fb24c],[0x1f00,0xe003,0x7000c,0x380030,0x410111,0x924caa,0x126d8a0],[0x1f00,0xe003,0x7000c,0x380030,0x410111,0x98264e,0x12cb244],[0x1f00,0xe003,0x248a0,0x82244,0x410111,0x13c9030,0x1c01fc0],[0xe003,0x7000c,0x410111,0x90040a,0x1249f00,0x12cb244,0x1c000c0],[0x1f00,0xe003,0x82244,0x380030,0x410111,0x90040a,0x1279f0c],[0x1f00,0xe003,0x82244,0x380030,0x90040a,0x127900c,0x1659111],[0x1f00,0xe003,0x82244,0x380030,0x471f1d,0x90040a,0x1249000],[0xe003,0x7000c,0x82244,0x380030,0x411f11,0x90040a,0x1659111],[0xe003,0xff03,0x82244,0x410111,0x90040a,0x127900c,0x1c000c0],[0xe003,0x7000c,0x82244,0x380030,0x410111,0x90040a,0x1279f0c],[0x1f00,0xe003,0x82244,0x380030,0x47011d,0x90040a,0x1659111],[0x1f00,0xe003,0x82244,0x380030,0x410111,0x90040a,0x167911d],[0x1f00,0xe003,0x7000c,0x380030,0x410111,0x924caa,0x1b4940a],[0x1f00,0xe003,0x7000c,0x410111,0x98264e,0x12cb244,0x1c000c0],[0x1f00,0xe003,0x83f44,0x410111,0x90040a,0x127900c,0x1c000c0],[0xe003,0x7000c,0x82244,0x380030,0x410111,0x901f0a,0x127900c],[0x1f00,0xe003,0x82244,0x410111,0x901f0a,0x127900c,0x1c000c0],[0xe003,0x7000c,0x82244,0x380030,0x410111,0x901f0a,0x124f003],[0xe003,0x7000c,0x82244,0x380030,0x410111,0x901f0a,0x1b49f0a],[0x1f00,0xe003,0x8e247,0x410111,0x90040a,0x127900c,0x1c000c0],[0x1f00,0xe003,0x248a0,0x82244,0x410111,0x13c9030,0x1c101d1],[0x1f00,0xe003,0x248a0,0x82244,0x410111,0x13c9030,0x1c822c4],[0x1f00,0xe003,0x82244,0x410111,0x90040a,0x127f00f,0x1c000c0],[0x1f00,0xe003,0x248a0,0x82244,0x410111,0x13c9030,0x1fc90f0],[0x1f00,0xe003,0x82244,0x410111,0x90040a,0x127900c,0x1c0e0c3],[0x1f00,0xe003,0x248a0,0x82244,0x410111,0x13c9030,0x1c0e0c3],[0x1f00,0xe003,0x82244,0x492355,0x90040a,0x127900c,0x1c000c0],[0x1f00,0xe003,0x410111,0x492355,0x90040a,0x127900c,0x1c000c0],[0x1f00,0xe003,0x82244,0x410111,0x98264e,0x127900c,0x1c000c0],[0x1f00,0xe003,0x410111,0x90040a,0x98264e,0x127900c,0x1c000c0],[0x1f00,0xe003,0x410111,0x90040a,0x127900c,0x1c000c0,0x1c822c4],[0x1f00,0xe003,0x82244,0x410111,0xd1051b,0x127900c,0x1c000c0],[0x1f00,0xe003,0x82244,0x90040a,0xd1051b,0x127900c,0x1c000c0],[0x1f00,0xe003,0x82244,0x90040a,0x127900c,0x167911d,0x1c000c0],[0x1f00,0xe003,0x82244,0x410111,0x90040a,0x127900c,0x1d004ca],[0x1f00,0xe003,0x82244,0x410111,0x90040a,0x127900c,0x1e790cc],[0xe003,0x7000c,0x82244,0x380030,0x410111,0x901f0a,0xdb6fff],[0x1f00,0xe003,0x248a0,0x82244,0x3fff3f,0x410111,0x13c9030],[0x1f00,0xe003,0x410111,0x90040a,0x127900c,0x1c000c0,0x1f7ddbb],[0x1f00,0xe003,0x82244,0x90040a,0x127900c,0x1befeee,0x1c000c0],[0x1f00,0xe003,0x82244,0x410111,0x127900c,0x16ffbf5,0x1c000c0],[0x1f00,0xe003,0x82244,0x410111,0x90040a,0xd86ff3,0x1c000c0],[0x1f00,0xe003,0x82244,0x3fff3f,0x410111,0x90040a,0x127900c],[0x1f00,0xe003,0x248a0,0x82244,0x410111,0x13c9030,0x1e490c0],[0xe003,0x7000c,0x82244,0x380030,0x410111,0x901f0a,0x1249f00],[0x1f00,0xe003,0x82244,0x380030,0x47011d,0x901f0a,0x1249000],[0x1f00,0xe003,0x82244,0x380030,0x410111,0x901f0a,0x127900c],[0xe003,0x7000c,0x82244,0x380030,0x411f11,0x90040a,0x124f003],[0x1f00,0xe003,0x248a0,0x82244,0x410111,0x13c9030,0x1f800f0],[0x1f00,0xe003,0x82244,0x47011d,0x90040a,0x127900c,0x1c000c0],[0x1f00,0xe003,0x82244,0x410111,0x90040a,0x127900c,0x1c700cc],[0x1f00,0xe003,0x82244,0x380030,0x47011d,0x90040a,0x124f003],[0x1f00,0xe003,0x82244,0x380030,0x410111,0x90040a,0x127f00f],[0xe003,0x82244,0x380030,0x411f11,0x90040a,0x127900c],[0x1f00,0xe003,0x82244,0x380030,0x411f11,0x90040a,0x127900c],[0xe003,0x7000c,0x82244,0x380030,0x411f11,0x90040a,0x127900c],[0xe003,0x7000c,0x82244,0x380030,0x411f11,0x90040a,0x1659f11],[0x1f00,0xe003,0x7000c,0x748ac,0x82244,0x90040a,0x1e490c0],[0x1f00,0xe003,0x82244,0x38e033,0x410111,0x90040a,0x127900c],[0x1f00,0xe003,0x248a0,0x7e00f,0x82244,0x90040a,0x1e490c0],[0x1f00,0xe003,0x248a0,0x82244,0x410111,0x1e490c0,0x1fc90f0],[0x1f00,0xe003,0x82244,0x380030,0x492355,0x90040a,0x127900c],[0x1f00,0xe003,0x7000c,0x410111,0x90040a,0x924caa,0x13c9030],[0x1f00,0xe003,0x82244,0x380030,0x410111,0x98264e,0x127900c],[0x1f00,0xe003,0x7000c,0x410111,0x4349b1,0x90040a,0x13c9030],[0x1f00,0xe003,0x82244,0x380030,0x790131,0x90040a,0x127900c],[0x1f00,0xe003,0x82244,0x410111,0x90040a,0xb8043a,0x127900c],[0x1f00,0xe003,0x82244,0x410111,0x90040a,0x127900c,0x13f903c],[0x1f00,0xe003,0x82244,0x380030,0x410111,0xd1051b,0x127900c],[0x1f00,0xe003,0x82244,0x380030,0x90040a,0xd1051b,0x127900c],[0x1f00,0xe003,0x82244,0x380030,0x90040a,0x127900c,0x167911d],[0xe003,0x7000c,0x82244,0x380030,0x411f11,0x90040a,0xdb6fff],[0x1f00,0xe003,0x248a0,0x82244,0x410111,0x1c7ffcf,0x1e490c0],[0x1f00,0xe003,0x7000c,0x410111,0x90040a,0x13c9030,0x1fdb75f],[0x1f00,0xe003,0x82244,0x410111,0x90040a,0x127900c,0x1c7ffcf],[0x1f00,0xe003,0x82244,0x380030,0x90040a,0x127900c,0x1befeee],[0x1f00,0xe003,0x82244,0x380030,0x410111,0x127900c,0x16ffbf5],[0x1f00,0xe003,0x82244,0x380030,0x410111,0x90040a,0xd86ff3],[0xe003,0x7000c,0x82244,0x380030,0x411f11,0x90040a,0x1249f00],[0x1f00,0xe003,0x248a0,0x82244,0x410111,0x1e490c0,0x1f800f0],[0x1f00,0xe003,0x82244,0x3f003c,0x410111,0x90040a,0x127900c],[0x1f00,0xe003,0x82244,0x380030,0x47011d,0x90040a,0x127900c],[0xe003,0x7000c,0x410111,0x90040a,0x98264e,0x1249f00,0x1c000c0],[0xe003,0x7000c,0x82244,0x380030,0x410111,0xd1051b,0x1249f00],[0xe003,0x7000c,0x82244,0x410111,0x90040a,0xb8043a,0x1249f00],[0xe003,0x7000c,0x380030,0x410111,0x90040a,0x98264e,0x1249f00],[0xe003,0x7000c,0x82244,0x380030,0x410111,0x98264e,0x1249f00],[0xe003,0x7000c,0x82244,0x380030,0x410111,0x1249f00,0x1b49f0a],[0xe003,0x7000c,0x410111,0x90040a,0x1249f00,0x1c000c0,0x1c822c4],[0xe003,0x7000c,0x380030,0x410111,0x492355,0x90040a,0x1249f00],[0xe003,0x7000c,0x410111,0x492355,0x90040a,0x1249f00,0x1c000c0],[0xe003,0x82244,0x380030,0x47011d,0x90040a,0x1249f00],[0xe003,0x7000c,0x82244,0x380030,0x47011d,0x90040a,0x1249f00],[0xe003,0x7000c,0x410111,0x90040a,0x1249f00,0x12cbf44,0x1c000c0],[0xe003,0x7000c,0x380030,0x410111,0x90040a,0x1249f00,0x12cbf44],[0xe003,0x7000c,0x82244,0x380030,0x410111,0x1249f00,0x16ffbf5],[0xe003,0x7000c,0x410111,0x90040a,0x1249f00,0x1c000c0,0x1f7ddbb],[0xe003,0x7000c,0x380030,0x410111,0x90040a,0x1249f00,0x1fdb75f],[0xe003,0x7000c,0x82244,0x380030,0x410111,0x90040a,0xdb60ff],[0x1f00,0xe003,0x82244,0x380030,0x47011d,0x90040a,0x1249f00],[0x1f00,0xe003,0x7000c,0x748ac,0x82244,0x1249000,0x1d004ca],[0x1f00,0xe003,0x7000c,0x410111,0x98264e,0xb8043a,0x1249000],[0x1f00,0xe003,0x7000c,0x410111,0x4349b1,0xb8043a,0x1249000],[0x1f00,0xe003,0x7000c,0x380030,0x98264e,0xd1051b,0x1249000],[0x1f00,0xe003,0x7000c,0x3a48b0,0x4349b1,0x90040a,0x1249000],[0x1f00,0xe003,0x82244,0x380030,0x47011d,0x98264e,0x1249000],[0x1f00,0xe003,0x7000c,0x380030,0x492355,0x98264e,0x1249000],[0x1f00,0xe003,0x7000c,0x380030,0x492355,0xd1051b,0x1249000],[0x1f00,0xe003,0x82244,0x380030,0x7f013d,0x90040a,0x1249000],[0x1f00,0xe003,0x82244,0x380030,0x47011d,0x90040a,0x167911d],[0x1f00,0xe003,0x82244,0x380030,0x47011d,0x90040a,0xdb6fff],[0x1f00,0xe003,0x82244,0x380030,0x47011d,0x1249000,0x16ffbf5],[0x1f00,0xe003,0x7000c,0x410111,0xb8043a,0x1249000,0x1fdb75f],[0x1f00,0xe003,0x82244,0x380030,0x90040a,0x1249000,0x1b8fee2],[0xe003,0x82244,0x380030,0x411f11,0x90040a,0x127900c,0x1c000c0],[0x1f00,0xe003,0x82244,0x790131,0x90040a,0x127900c,0x1c000c0],[0xe003,0x82244,0x380030,0x47011d,0x90040a,0x1249f00,0x1c000c0],[0xe003,0x7000c,0x380030,0x410111,0x90040a,0x1249f00,0x1c822c4],[0x1f00,0xe003,0x82244,0x410111,0x90040a,0x127900c,0x1c248e0],[0x1f00,0xe003,0x82244,0x3a48b0,0x410111,0x90040a,0x127900c],[0x1f00,0xe003,0x7000c,0x790131,0x90040a,0x1249000,0x1c822c4],[0x1f00,0xe003,0x248a0,0x7000c,0x382274,0x1249000,0x1c101d1],[0xe003,0x248a0,0x7000c,0x82244,0x380030,0x410111,0x90040a,0x1c100c0],[0x2000,0xe003,0x248a0,0x7000c,0x382274,0x410111,0x90040a,0x1c000c0],[0x2000,0x248a0,0x7000c,0x8e247,0x380030,0x410111,0x90040a,0x1c000c0],[0x2000,0xe003,0x248a0,0x7000c,0x82244,0x410111,0xb8043a,0x1c000c0],[0x2000,0xe003,0x248a0,0x7000c,0x82244,0x380030,0x410111,0x1d004ca],[0x2000,0xe003,0x248a0,0x7000c,0x82244,0x380030,0x90040a,0x1c101d1],[0xe003,0x248a0,0x382274,0x47011d,0x90040a,0x1c000c0],[0xe003,0x7000c,0x748ac,0x82244,0x410111,0xb8043a,0x1c000c0],[0xe003,0x248a0,0x7000c,0x82244,0x8e247,0x380030,0x90040a,0x1c101d1],[0xe003,0x7000c,0x82244,0xa6ae4,0x380030,0x90040a,0x1c101d1],[0xe003,0x7000c,0x82244,0x410111,0x4349b1,0xb8043a,0x1c000c0],[0xe003,0x248a0,0x7000c,0x7e00f,0x82244,0x380030,0x410111,0x1d004ca],[0xe003,0x248a0,0x7000c,0x382274,0x90040a,0x1c101d1],[0xe003,0x7000c,0x748ac,0x382274,0x410111,0x90040a,0x1c000c0],[0xe003,0x7000c,0x748ac,0x82244,0x380030,0x410111,0x1d004ca],[0xe003,0x248a0,0x7000c,0x82244,0x380030,0x382274,0x90040a,0x1c101d1],[0xe003,0x82244,0xa6ae4,0x380030,0x47011d,0x90040a,0x1c000c0],[0xe003,0x7000c,0x82244,0x380030,0x410111,0x4349b1,0x1d004ca],[0xe003,0x248a0,0x7000c,0x7e00f,0x82244,0x380030,0x90040a,0x1c101d1],[0x1,0xe003,0x248a0,0x7000c,0x82244,0x380030,0x410111,0x1d004ca],[0xe003,0x248a0,0x7000c,0x82244,0x380030,0x410111,0x41e113,0x1d004ca],[0x1,0xe003,0x248a0,0x7000c,0x82244,0x380030,0x90040a,0x1c101d1],[0xe003,0x248a0,0x7000c,0x82244,0x380030,0x410111,0x1d004ca,0x1d0e4cb],[0x1,0xe003,0x248a0,0x7000c,0x82244,0x410111,0xb8043a,0x1c000c0],[0xe003,0x248a0,0x7000c,0x82244,0x380030,0x3a48b0,0x90040a,0x1c101d1],[0xe003,0x82244,0x380030,0x47011d,0x90040a,0x924caa,0x1c000c0],[0xe003,0x7000c,0x82244,0x380030,0x90040a,0x924caa,0x1c101d1],[0xe003,0x248a0,0x7000c,0x82244,0x380030,0x3f003c,0x410111,0x1d004ca],[0xe003,0x248a0,0x7000c,0x82244,0x380030,0x47011d,0x1d004ca],[0xe003,0x7000c,0x748ac,0x82244,0x380030,0x90040a,0x1c101d1],[0xe003,0x248a0,0x7000c,0x82244,0x380030,0x410111,0x47011d,0x1d004ca],[0x1,0xe003,0x248a0,0x82244,0x380030,0x47011d,0x90040a,0x1c000c0],[0xe003,0x248a0,0x7000c,0x82244,0x380030,0x410111,0x1d004ca,0x1d704ce],[0x1,0xe003,0x748ac,0x82244,0x380030,0x410111,0x90040a,0x1c000c0],[0xe003,0x248a0,0x7000c,0x82244,0x380030,0x410111,0x790131,0x1d004ca],[0xe003,0x82244,0x380030,0x410111,0x4749bd,0x90040a,0x1c000c0],[0xe003,0x82244,0x380030,0x47011d,0x4749bd,0x90040a,0x1c000c0],[0xe003,0x248a0,0x7000c,0x82244,0x380030,0x410111,0x1d004ca,0x1d105db],[0xe003,0x7000c,0x82244,0x380030,0x410111,0x1d004ca,0x1fdb75f],[0xe003,0x248a0,0x7000c,0x82244,0x380030,0x410111,0x1d004ca,0x1fdb75f],[0xe003,0x7000c,0x82244,0x380030,0x90040a,0x1c101d1,0x1fdb75f],[0xe003,0x248a0,0x7000c,0x82244,0x380030,0x410111,0x1d004ca,0x1f7ddbb],[0xe003,0x82244,0x380030,0x47011d,0x90040a,0x1c000c0,0x1fdb75f],[0xe003,0x248a0,0x7000c,0x82244,0x380030,0x410111,0x1befeee,0x1d004ca],[0xe003,0x82244,0x380030,0x410111,0x90040a,0x1c000c0,0x1f8b753],[0xe003,0x248a0,0x7000c,0x82244,0x2ffb35,0x380030,0x410111,0x1d004ca],[0xe003,0x82244,0x380030,0x4349b1,0x47011d,0x90040a,0x1c000c0],[0xe003,0x248a0,0x7000c,0x82244,0x380030,0x410111,0xd1051b,0x1d004ca],[0xe003,0x82244,0x380030,0x410111,0x4349b1,0x47011d,0x90040a,0x1c000c0],[0xe003,0x7000c,0x7e8af,0x82244,0x380030,0x410111,0x90040a,0x1c000c0],[0xe003,0x82244,0x380030,0x410111,0x47011d,0x4749bd,0x90040a,0x1c000c0],[0xe003,0x7000c,0x748ac,0x82244,0x380030,0x90040a,0x1c000c0,0x1c101d1],[0xe003,0x248a0,0x7000c,0x82244,0x380030,0x410111,0xb8043a,0x1c101d1],[0xe003,0x248a0,0x7000c,0x82244,0x380030,0x410111,0x97040e,0x1d004ca],[0xe003,0x7000c,0x82244,0x380030,0x410111,0x90040a,0x924caa,0x1d004ca],[0xe003,0x248a0,0x7000c,0x82244,0x380030,0x410111,0x924caa,0x1d004ca],[0xe003,0x248a0,0x7000c,0x82244,0x380030,0x1c101d1,0x1d004ca],[0xe003,0x7000c,0x748ac,0x82244,0x380030,0x47011d,0x90040a,0x1c000c0],[0xe003,0x248a0,0x7000c,0x82244,0x380030,0x410111,0xb8043a,0x1d004ca],[0xe003,0x248a0,0x7000c,0x82244,0x380030,0x410111,0x90e40b,0x1d004ca],[0xe003,0x7000c,0x82244,0x380030,0x410111,0x4349b1,0x90040a,0x1c101d1],[0xe003,0x248a0,0x7000c,0x82244,0x380030,0x410111,0x98264e,0x1d004ca],[0xe003,0x7000c,0x748ac,0x82244,0x380030,0x410111,0x90040a,0x1d004ca],[0xe003,0x7000c,0x748ac,0x380030,0x382274,0x410111,0x90040a,0x1c000c0],[0xe003,0x7000c,0x748ac,0x82244,0x380030,0x410111,0xb8043a,0x1c000c0],[0xe003,0x7000c,0x748ac,0x82244,0x410111,0x90040a,0xb8043a,0x1c000c0],[0xe003,0x7000c,0x748ac,0x82244,0x380030,0x410111,0x90040a,0x1c101d1],[0xe003,0x7000c,0x748ac,0x82244,0x380030,0x410111,0x1c000c0,0x1d004ca],[0xe003,0x82244,0x380030,0x410111,0x47011d,0x90040a,0x1c000c0,0x1fdb75f],[0xe003,0x248a0,0x7000c,0x82244,0x380030,0x3fff3f,0x410111,0x1d004ca],[0xe003,0x7000c,0x82244,0x380030,0x410111,0x90040a,0x1c000c0,0x1f8b753],[0xe003,0x7000c,0x380030,0x382274,0x410111,0x90040a,0x1c000c0,0x1fdb75f],[0xe003,0x7000c,0x82244,0x380030,0x410111,0x90040a,0x1d004ca,0x1fdb75f],[0xe003,0x7000c,0x82244,0x380030,0x47011d,0x90040a,0x1c000c0,0x1fdb75f],[0xe003,0x7000c,0x82244,0x380030,0x410111,0xb8043a,0x1c000c0,0x1fdb75f],[0xe003,0x7000c,0x82244,0x380030,0x410111,0x90040a,0x1c101d1,0x1fdb75f],[0xe003,0x7000c,0x380030,0x410111,0x924caa,0x98264e,0x1c000c0],[0xe003,0x7000c,0x380030,0x410111,0x90040a,0x924caa,0x98264e,0x1c000c0],[0xe003,0x7000c,0x82244,0x380030,0x4349b1,0xd1051b,0x1c000c0],[0xe003,0x7000c,0x82244,0x380030,0x410111,0x4349b1,0xd1051b,0x1c000c0],[0x3,0x248a0,0x7000c,0x82244,0x380030,0x410111,0x90040a,0x1c000c0],[0xe003,0x248a0,0x7000c,0x82244,0x380030,0x410111,0x90040a,0x1c000c8],[0xe003,0x248a0,0x7000c,0x82244,0x380030,0x410111,0x90040a,0x1c000c1],[0xe003,0x248a0,0x7000c,0x82244,0x380030,0x410111,0x90040a,0x1c000c4],[0x1,0x248a0,0x7000c,0x82244,0x380030,0x41e113,0x90040a,0x1c000c0],[0xa003,0x7000c,0x82244,0x380030,0x410111,0x90040a,0x1c000c0,0x1fdb75f],[0xe003,0x7000c,0x82244,0x380030,0x410111,0x90040a,0x1c000c0,0x1fdf75f],[0xe003,0x82244,0x380030,0x410111,0x90040a,0x1c000c0,0x1f8fff3,0x1fdb75f],[0xe003,0x7000c,0x380030,0x410111,0x90040a,0x1c000c0,0x1f7ddbb,0x1fdb75f],[0xe003,0x7000c,0x82244,0x380030,0x3fff3f,0x410111,0x90040a,0x1fdb75f],[0xe003,0x7000c,0x82244,0x380030,0x410111,0x16ffbf5,0x1c000c0,0x1fdb75f],[0xe003,0x248a0,0x7000c,0x82244,0x380030,0x410111,0x90040a,0x1c000c0],[0xa003,0x248a0,0x7000c,0x82244,0x380030,0x410111,0x90040a,0x1c000c0],[0xe003,0x7000c,0x82244,0x380030,0x410111,0x126d8a0,0x1b4940a,0x1c000c0],[0xe003,0x7000c,0x380030,0x410111,0x90040a,0x126d8a0,0x12cb244,0x1c000c0],[0x1f00,0xe003,0x248a0,0x71f0c,0x82244,0x410111,0xb8043a,0x1c000c0],[0x1f00,0xe003,0x248a0,0x7000c,0x82244,0x381f30,0x90040a,0x1c101d1],[0x1f00,0xe003,0x248a0,0x7000c,0x82244,0x381f30,0x410111,0x1d004ca],[0x1f00,0xe003,0x248a0,0x7000c,0x82244,0x380030,0x410111,0x1d01fca],[0xe003,0x71f0c,0x748ac,0x82244,0x380030,0x410111,0x90040a,0x1c000c0],[0xe003,0x7000c,0x75fac,0x82244,0x380030,0x410111,0x90040a,0x1c000c0],[0xe003,0xff03,0x248a0,0x7000c,0x382274,0x410111,0x90040a,0x1c000c0],[0xe003,0xff03,0x248a0,0x7000c,0x82244,0x410111,0xb8043a,0x1c000c0],[0xe003,0xff03,0x248a0,0x7000c,0x82244,0x380030,0x410111,0x1d004ca],[0xe003,0x248a0,0x7000c,0x82244,0x380030,0x410111,0x90040a,0x1c400c0],[0xe003,0x248a0,0x7000c,0x82244,0x380030,0x410111,0x90040a,0x1c001c0],[0xe003,0x248a0,0x7000c,0x82244,0x380030,0x410111,0x90040a,0x1c080c0],[0x100,0xe003,0x248a0,0x7000c,0x82244,0x410111,0xb8043a,0x1c000c0],[0x100,0xe003,0x248a0,0x7000c,0x382274,0x410111,0x90040a,0x1c000c0],[0x100,0xe003,0x248a0,0x7000c,0x82244,0x380030,0x410111,0x1d004ca],[0x100,0xe003,0x248a0,0x7000c,0x82244,0x380030,0x90040a,0x1c101d1],[0xe003,0x7000c,0x748ac,0x82244,0x410111,0x90040a,0x13c9030,0x1c000c0],[0xe003,0x7000c,0x748ac,0x82244,0x380030,0x410111,0x901f0a,0x1c000c0],[0xe003,0x7000c,0x748ac,0x83f44,0x380030,0x410111,0x90040a,0x1c000c0],[0xe003,0x7000c,0x748ac,0x82244,0x380030,0x410111,0x90040a,0x1e490c0],[0xe003,0x248a0,0x7000c,0x82244,0x380030,0x411f11,0x1d004ca],[0xe003,0x248a0,0x7000c,0x82244,0x380030,0x410111,0x901f0a,0x1c101d1],[0xe003,0x7000c,0x748ac,0x82244,0x380030,0x411f11,0x90040a,0x1c000c0],[0xe003,0x82244,0x380030,0x410111,0x90040a,0x127900c,0x127d8ac,0x1c000c0],[0xe003,0x7000c,0x82244,0x380030,0x410111,0x901f0a,0x1c000c0,0x1fdb75f],[0xe003,0x7000c,0x82244,0x380030,0x410111,0x90040a,0x1e490c0,0x1fdb75f],[0xe003,0x7000c,0x82244,0x380030,0x411f11,0x90040a,0x1c000c0,0x1fdb75f],[0xe003,0x82244,0x380030,0x410111,0x90040a,0x127900c,0x1c000c0,0x1fdb75f],[0xe003,0x7000c,0x82244,0x380030,0x410111,0x90040a,0x1c000c0,0x1fda05f],[0xe003,0x248a0,0x7000c,0x83f44,0x380030,0x411f11,0x90040a,0x1c000c0],[0xe003,0x248a0,0x7000c,0x82244,0x380030,0x411f11,0x901f0a,0x1c000c0],[0x1f00,0xe003,0x248a0,0x7000c,0x83f44,0x380030,0x90040a,0x1c101d1],[0x1f00,0xe003,0x248a0,0x7000c,0x82244,0x411f11,0xb8043a,0x1c000c0],[0x1f00,0xe003,0x248a0,0x7000c,0x82244,0x380030,0x411f11,0x1d004ca],[0xe003,0x248a0,0x7000c,0x82244,0x380030,0x410111,0x127900c,0x1d004ca],[0xe003,0x248a0,0x7000c,0x82244,0x380030,0x410111,0x124f003,0x1d004ca],[0xe003,0x248a0,0x7000c,0x82244,0x380030,0x410111,0x411f11,0x1d004ca],[0xe003,0x248a0,0x7000c,0x82244,0x380030,0x410111,0x901f0a,0x1d004ca],[0xe003,0x248a0,0x7000c,0x82244,0x380030,0x410111,0x1d004ca,0x1d01fca],[0x1f00,0xe003,0x248a0,0x382274,0x47011d,0x90040a,0x1c000c0],[0x1f00,0xe003,0x7000c,0x748ac,0x82244,0x410111,0xb8043a,0x1c000c0],[0x1f00,0xe003,0x248a0,0x82244,0x382274,0x47011d,0x90040a,0x1c000c0],[0x1f00,0xe003,0x248a0,0x82244,0x47011d,0xb8043a,0x1c000c0],[0x1f00,0xe003,0x7000c,0x748ac,0x382274,0x410111,0x90040a,0x1c000c0],[0x1f00,0xe003,0x248a0,0x82244,0x410111,0x47011d,0xb8043a,0x1c000c0],[0x1f00,0xe003,0x248a0,0x7000c,0x382274,0x90040a,0x1c101d1],[0x1f00,0xe003,0x248a0,0x7000c,0x82244,0x382274,0x90040a,0x1c101d1],[0x1f00,0xe003,0x7000c,0x748ac,0x82244,0x380030,0x410111,0x1d004ca],[0x1f00,0xe003,0x248a0,0x7000c,0x82244,0x380030,0x47011d,0x1d004ca],[0x1f00,0xe003,0x248a0,0x7000c,0x82244,0x90040a,0xb8043a,0x1c101d1],[0x1f00,0xe003,0x248a0,0x7000c,0x82244,0x410111,0xb8043a,0x1c101d1],[0x1f00,0xe003,0x7000c,0x748ac,0x82244,0x380030,0x90040a,0x1c101d1],[0xe003,0x248a0,0x7000c,0x82244,0x380030,0x410111,0xdb6fff,0x1d004ca],[0x1f00,0xe003,0x248a0,0x82244,0x410111,0xb8043a,0x1c000c0,0x1f8fff3],[0x1f00,0xe003,0x7000c,0x82244,0x380030,0x410111,0x1d004ca,0x1fdb75f],[0x1f00,0xe003,0x248a0,0x7000c,0x82244,0x90040a,0x1c101d1,0x1c7ffcf],[0x1f00,0xe003,0x7000c,0x82244,0x380030,0x90040a,0x1c101d1,0x1fdb75f],[0x1f00,0xe003,0x248a0,0x7000c,0x82244,0x3fff3f,0x410111,0xb8043a],[0x1f00,0xe003,0x82244,0x380030,0x47011d,0x90040a,0x1c000c0,0x1fdb75f],[0x1f00,0xe003,0x82244,0x380030,0x410111,0x90040a,0x1c000c0,0x1f8b753],[0x1f00,0xe003,0x248a0,0x7000c,0x82244,0x380030,0x1c101d1,0x1d004ca],[0x1f00,0xe003,0x248a0,0x7000c,0x82244,0x410111,0xb8043a,0x1d004ca],[0x6003,0x248a0,0x7000c,0x82244,0x380030,0x410111,0x90040a,0x1c000c0],[0xe003,0x7000c,0x82244,0x380030,0x410111,0x90040a,0x1c000c0,0x1fdbf5f],[0xe003,0x248a0,0x7000c,0x82244,0x380030,0x410111,0x901f0a,0x1e490c0],[0x1f00,0xe003,0x248a0,0x7000c,0x82244,0x410111,0xb8043a,0x1e490c0],[0xe003,0x248a0,0x7000c,0x82244,0x380030,0x410111,0x90040a,0x1c010c0],[0x1000,0xe003,0x248a0,0x7000c,0x82244,0x380030,0x410111,0x1d004ca],[0xe003,0x248a0,0x7000c,0x82244,0x380030,0x410111,0x1249f00,0x1d004ca],[0xe003,0x7000c,0x82244,0x380030,0x410111,0x90040a,0x1249f00,0x1c248e0],[0x1f00,0xe003,0x248a0,0x382274,0x47011d,0x90040a,0x1249000,0x1c000c0],[0x1f00,0xe003,0x248a0,0x7000c,0x382274,0x90040a,0x1249000,0x1c101d1],[0x1f00,0xe003,0x82244,0x380030,0x410111,0x97040e,0x1249000,0x1c248e0],[0x1f00,0xe003,0x82244,0x3a48b0,0x410111,0x97040e,0x1249000,0x1c000c0]]
def T2 : List (List ℕ) := T2c.map (fun st => st.map blow)
set_option maxRecDepth 100000 in
def W2 : List (ℕ × ℕ) := [(9,0),(7,1),(9,1),(7,0),(5,2),(0,2),(11,3),(12,4),(12,3),(11,4),(0,5),(0,5),(7,6),(9,1),(7,7),(9,8),(7,9),(1,10),(0,11),(11,0),(7,12),(11,9),(12,13),(0,14),(0,15),(7,16),(9,17),(7,18),(11,19),(7,20),(0,21),(2,22),(11,23),(7,24),(13,25),(0,26),(13,27),(11,28),(13,29),(7,30),(0,31),(0,32),(6,33),(0,34),(0,35),(0,36),(9,37),(7,38),(11,39),(9,40),(4,41),(0,42),(0,20),(0,43),(11,44),(12,45),(11,46),(13,47),(0,48),(7,49),(0,50),(4,51),(0,52),(11,53),(12,7),(12,8),(12,13),(0,54),(0,55),(0,15),(8,56),(1,57),(7,58),(11,59),(0,60),(0,26),(7,3),(0,45),(0,37),(6,61),(5,62),(0,63),(0,64),(11,4),(7,34),(12,42),(0,65),(3,61),(0,66),(9,17),(8,41),(8,33),(6,67),(1,68),(0,69),(11,16),(0,44),(0,30),(4,67),(2,70),(0,71),(1,39),(0,40),(1,72),(5,73),(0,74),(0,75),(11,35),(9,36),(3,76),(1,77),(1,78),(0,25),(2,79),(6,74),(2,77),(0,80),(0,58),(0,24),(0,81),(0,82),(0,83),(0,84),(0,29),(4,78),(6,73),(4,79),(0,85),(0,28),(0,59),(0,86),(0,82),(1,87),(7,19),(7,32),(12,31),(0,68),(1,2),(0,5),(0,10),(0,14),(1,21),(1,11),(0,55),(12,60),(0,15),(12,88),(1,64),(0,66),(1,69),(1,62),(0,71),(0,72),(1,75),(3,80),(0,83),(0,78),(0,76),(0,89),(0,90),(0,91),(3,85),(0,86),(0,92),(12,93),(1,94),(0,95),(0,96),(0,97),(3,98),(1,99),(12,18),(0,23),(12,20),(0,90),(1,70),(9,22),(12,57),(0,91),(0,81),(0,56),(8,26),(0,87),(4,84),(1,93),(0,93),(7,51),(9,51),(6,94),(0,94),(0,53),(0,49),(0,97),(0,95),(11,48),(9,50),(3,96),(0,47),(0,98),(13,100),(0,101),(4,102),(2,103),(4,104),(0,105),(1,106),(7,107),(4,108),(6,109),(0,110),(4,111),(8,112),(8,102),(9,113),(0,114),(8,115),(2,116),(0,117),(8,118),(0,119),(1,120),(0,115),(3,105),(0,121),(11,122),(9,123),(0,124),(6,125),(9,126),(0,127),(4,128),(12,122),(0,112),(0,129),(0,104),(0,130),(7,131),(0,121),(0,132),(6,106),(0,129),(0,133),(8,134),(0,135),(0,136),(4,137),(0,138),(1,100),(0,107),(0,116),(0,118),(1,123),(1,126),(0,139),(12,140),(0,131),(12,141),(0,142),(1,143),(3,144),(1,145),(0,146),(1,147),(3,148),(0,149),(0,108),(0,150),(0,151),(0,152),(0,153),(0,154),(3,155),(0,156),(0,157),(12,158),(1,159),(0,160),(0,161),(0,162),(3,163),(1,164),(7,128),(9,113),(0,165),(11,120),(4,139),(0,166),(8,133),(0,140),(0,134),(6,167),(6,168),(4,169),(0,170),(2,171),(7,172),(8,173),(8,174),(0,134),(8,175),(12,176),(8,177),(0,177),(0,176),(6,178),(0,179),(0,180),(0,181),(12,182),(0,182),(0,174),(7,183),(12,179),(9,178),(4,172),(0,173),(8,134),(0,175),(11,171),(4,183),(12,180),(8,184),(0,185),(7,186),(0,184),(4,186),(0,187),(12,185),(8,130),(8,127),(7,101),(0,165),(0,114),(12,119),(4,131),(0,188),(8,142),(0,179),(1,146),(0,189),(5,109),(8,143),(0,178),(0,190),(0,125),(0,147),(0,173),(4,191),(5,148),(0,189),(0,192),(4,111),(13,168),(0,172),(2,193),(4,194),(0,195),(0,149),(0,137),(7,108),(0,174),(7,191),(5,144),(0,196),(11,132),(11,136),(11,103),(11,110),(0,117),(12,150),(0,166),(11,170),(0,181),(0,188),(11,188),(0,122),(11,193),(11,192),(11,196),(1,150),(0,170),(11,166),(0,197),(0,196),(11,117),(0,192),(0,193),(0,110),(0,103),(0,136),(0,132),(11,197),(11,122),(11,198),(11,199),(11,200),(0,200),(0,199),(0,198),(0,201),(8,152),(0,182),(1,151),(0,177),(5,155),(6,190),(0,124),(8,169),(0,176),(1,156),(3,195),(0,135),(11,197),(11,138),(13,153),(0,171),(11,194),(2,167),(1,197),(0,158),(0,198),(13,159),(0,186),(2,200),(0,160),(8,161),(0,185),(1,162),(0,184),(5,163),(0,199),(9,202),(0,203),(12,204),(0,205),(0,206),(0,207),(1,208),(11,209),(0,210),(11,211),(0,212),(0,213),(0,214),(1,215),(11,216),(12,217),(0,218),(1,219),(0,220),(0,221),(0,222),(0,207),(11,223),(12,224),(0,225),(1,226),(0,227),(0,222),(0,228),(0,206),(9,229),(13,230),(0,231),(0,232),(0,233),(0,234),(8,235),(0,236),(7,237),(1,238),(7,239),(3,228),(0,208),(0,240),(12,241),(11,242),(0,243),(0,244),(0,245),(1,246),(6,235),(0,241),(0,247),(7,248),(0,217),(0,249),(7,250),(0,204),(7,251),(0,224),(6,230),(0,252),(6,253),(6,254),(0,255),(6,256),(0,257),(6,258),(0,259),(0,260),(0,261),(0,262),(0,263),(0,264),(0,265),(0,266),(0,267),(0,268),(7,269),(6,270),(0,271),(0,272),(0,273),(0,274),(0,275),(12,219),(12,226),(13,276),(0,277),(1,249),(0,278),(0,279),(11,210),(0,280),(0,250),(0,211),(4,281),(1,282),(1,283),(0,284),(0,285),(2,202),(0,209),(0,216),(0,223),(2,229),(0,286),(0,287),(11,288),(0,279),(11,280),(0,237),(11,289),(2,290),(0,291),(2,292),(0,285),(4,293),(0,294),(0,295),(0,296),(0,297),(0,232),(0,298),(0,299),(0,300),(0,301),(0,302),(0,244),(0,303),(11,304),(4,305),(0,306),(0,307),(0,308),(0,309),(0,310),(11,238),(11,221),(13,276),(0,311),(1,247),(0,239),(0,287),(11,240),(0,288),(0,248),(0,242),(4,312),(1,255),(0,313),(0,314),(12,315),(11,316),(11,317),(11,318),(11,319),(0,211),(11,320),(12,321),(11,322),(12,323),(0,324),(0,325),(11,325),(0,242),(12,326),(1,323),(0,322),(0,319),(0,318),(0,327),(1,321),(0,317),(11,327),(0,316),(1,315),(11,242),(1,326),(11,211),(0,320),(11,328),(12,329),(0,330),(7,330),(1,329),(0,328),(0,331),(11,203),(12,236),(11,218),(11,225),(0,311),(0,277),(1,204),(0,332),(0,237),(9,290),(12,282),(0,317),(1,267),(9,333),(0,299),(0,334),(0,214),(11,291),(12,283),(0,318),(1,265),(0,335),(0,297),(0,334),(0,336),(0,213),(9,292),(0,319),(1,264),(0,337),(0,338),(0,296),(0,339),(0,234),(8,281),(7,285),(0,315),(1,302),(0,262),(1,336),(0,215),(13,312),(12,255),(0,316),(1,261),(0,301),(0,340),(1,246),(8,254),(0,321),(7,232),(1,298),(1,341),(0,263),(11,337),(8,258),(0,323),(7,341),(1,294),(0,260),(1,339),(3,233),(11,313),(12,257),(0,322),(1,259),(0,295),(0,340),(0,245),(11,205),(11,212),(11,220),(7,227),(11,231),(0,239),(11,342),(0,278),(11,284),(0,324),(0,332),(11,332),(2,333),(7,335),(11,338),(0,284),(11,278),(11,341),(0,338),(0,335),(0,231),(0,227),(0,341),(9,333),(0,220),(0,342),(11,239),(0,212),(0,205),(11,343),(11,344),(0,345),(7,345),(0,346),(0,344),(0,343),(11,243),(11,244),(13,253),(0,325),(1,252),(0,314),(0,304),(0,269),(0,343),(13,305),(0,328),(1,273),(0,344),(0,309),(11,275),(12,307),(0,330),(2,272),(0,345),(0,306),(8,270),(0,329),(1,308),(0,271),(0,347),(0,348),(1,349),(0,349),(0,350),(1,350),(5,351),(0,351),(11,352),(12,351),(0,350),(1,348),(0,353),(0,349),(4,354),(12,347),(0,352),(7,355),(1,355),(9,356),(0,357),(9,358),(9,359),(0,356),(0,358),(0,360),(0,359),(0,360),(2,361),(1,362),(13,362),(0,363),(10,364),(13,365),(0,366),(0,359),(8,367),(2,368),(14,369),(10,370),(9,371),(14,372),(0,373),(0,374),(0,375),(0,376),(0,377),(14,359),(0,367),(8,368),(0,369),(0,370),(0,364),(1,365),(14,366),(14,374),(14,375),(3,371),(0,372),(10,373),(10,376),(14,377),(1,378),(0,379),(9,380),(10,381),(0,382),(1,358),(0,383),(10,384),(0,385),(3,386),(0,387),(13,358),(14,383),(0,384),(14,385),(3,380),(0,381),(14,382),(9,386),(14,387),(4,388),(0,389),(2,356),(12,390),(9,391),(14,392),(8,356),(4,390),(3,391),(0,392),(14,393),(14,394),(0,393),(0,394),(10,395),(14,396),(0,395),(0,396),(9,397),(14,398),(3,397),(0,398),(4,399),(0,400),(13,401),(7,402),(13,403),(13,390),(0,404),(13,405),(5,383),(2,406),(6,407),(13,386),(7,408),(7,409),(7,410),(12,356),(2,411),(0,412),(7,413),(11,376),(7,414),(11,415),(7,416),(0,368),(7,417),(0,418),(0,362),(0,419),(0,420),(0,384),(0,421),(0,406),(0,369),(0,417),(0,422),(13,423),(4,424),(0,425),(0,426),(7,427),(5,428),(6,429),(11,430),(11,385),(6,370),(7,413),(1,357),(1,363),(14,370),(0,413),(0,385),(1,371),(0,401),(0,403),(0,390),(1,364),(0,431),(0,432),(0,365),(0,433),(0,434),(0,415),(0,372),(11,402),(12,416),(7,402),(0,404),(9,416),(7,435),(1,373),(1,366),(0,373),(0,366),(11,436),(2,436),(8,437),(1,438),(10,438),(0,437),(8,386),(8,376),(0,439),(0,388),(0,386),(8,374),(0,378),(0,376),(0,374),(11,408),(12,414),(0,439),(4,389),(2,408),(8,375),(3,379),(0,414),(0,375),(1,380),(0,380),(1,381),(0,431),(0,432),(1,409),(1,431),(1,432),(0,381),(0,409),(6,382),(5,382),(7,410),(9,410),(8,410),(10,410),(0,382),(0,382),(1,397),(1,428),(1,423),(0,440),(0,441),(0,397),(0,428),(0,423),(1,440),(1,441),(1,395),(1,430),(0,426),(1,393),(0,429),(1,427),(0,395),(0,430),(1,426),(0,393),(0,427),(1,429),(1,442),(0,442),(0,443),(1,444),(1,443),(0,445),(0,444),(0,446),(11,394),(12,394),(7,396),(9,398),(8,396),(10,398),(12,447),(11,447),(0,424),(0,424),(11,448),(8,449),(7,449),(4,450),(3,450),(2,451),(2,452),(1,451),(1,452),(0,453),(0,453),(1,454),(2,454),(1,455),(2,455),(0,456),(0,457),(0,456),(0,457),(0,458),(0,458),(11,459),(4,460),(8,461),(10,459),(0,460),(4,462),(4,463),(4,464),(4,465),(0,463),(0,462),(0,465),(0,464),(1,466),(13,467),(2,466),(14,467),(8,468),(0,469),(9,470),(13,471),(10,472),(7,468),(0,469),(10,470),(14,471),(9,472),(11,455),(3,473),(12,455),(4,473),(13,474),(0,475),(10,476),(0,475),(9,476),(3,477),(4,477),(11,478),(0,479),(1,480),(0,480),(5,481),(3,482),(2,481),(0,482),(3,483),(1,453),(0,483),(0,453),(11,484),(12,485),(4,486),(2,487),(8,485),(10,484),(0,487),(0,486),(1,450),(0,458),(2,463),(0,481),(14,485),(0,451),(1,457),(1,462),(1,482),(14,484),(0,452),(2,456),(0,464),(0,470),(0,483),(0,486),(0,465),(0,453),(0,488),(2,489),(1,490),(3,491),(1,492),(2,493),(1,494),(0,495),(0,496),(0,497),(0,498),(0,499),(1,500),(0,501),(14,502),(1,503),(0,504),(0,505),(0,506),(1,507),(3,508),(4,509),(0,454),(0,455),(0,468),(0,472),(0,467),(5,498),(2,510),(0,493),(0,490),(0,501),(0,497),(11,469),(11,466),(0,465),(0,487),(0,471),(4,494),(1,491),(2,499),(0,511),(1,496),(0,500),(6,502),(5,502),(0,512),(4,502),(2,502),(1,512),(3,502),(1,502),(2,512),(0,502),(0,502),(5,512),(11,475),(12,475),(11,477),(12,477),(4,503),(3,503),(2,505),(0,507),(1,505),(0,507),(1,476),(0,476),(0,474),(0,513),(1,508),(0,508),(1,506),(1,504),(0,506),(0,504),(0,514),(0,514),(0,515),(0,515),(5,516),(7,516),(2,516),(8,516),(1,516),(9,516),(10,516),(0,516),(6,517),(5,517),(4,517),(2,517),(3,517),(1,517),(0,517),(0,517),(6,518),(5,518),(5,519),(6,519),(4,518),(1,519),(0,519),(2,519),(2,518),(4,519),(3,518),(0,519),(3,519),(1,518),(0,518),(0,518),(13,515),(0,517),(0,518),(2,520),(8,521),(0,521),(1,515),(0,519),(11,522),(1,523),(0,522)]
set_option maxRecDepth 100000 in
lemma hAuts : Auts.all okPermPair = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def tc0_w : {_u : Unit // T1.all (fun r => r.all consB) = true} := ⟨(), by decide +kernel⟩
lemma tc0 : T1.all (fun r => r.all consB) = true := tc0_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def lv0_0_w : {_u : Unit // (lvA 8 ((ROOTS.drop 0).take 36) && covWits Auts T1 (kidsT 8 ((ROOTS.drop 0).take 36)) ((W1.drop 0).take 1624)) = true} := ⟨tc0_w.1, by decide +kernel⟩
lemma lv0_0 : (lvA 8 ((ROOTS.drop 0).take 36) && covWits Auts T1 (kidsT 8 ((ROOTS.drop 0).take 36)) ((W1.drop 0).take 1624)) = true := lv0_0_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def tc1_w : {_u : Unit // T2.all (fun r => r.all consB) = true} := ⟨lv0_0_w.1, by decide +kernel⟩
lemma tc1 : T2.all (fun r => r.all consB) = true := tc1_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def lv1_0_w : {_u : Unit // (lvA 7 ((T1.drop 0).take 120) && covWits Auts T2 (kidsT 7 ((T1.drop 0).take 120)) ((W2.drop 0).take 1227)) = true} := ⟨tc1_w.1, by decide +kernel⟩
lemma lv1_0 : (lvA 7 ((T1.drop 0).take 120) && covWits Auts T2 (kidsT 7 ((T1.drop 0).take 120)) ((W2.drop 0).take 1227)) = true := lv1_0_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p0_w : {_u : Unit // ((T2.drop 0).take 286).all (fun c => !forceL c (gnext 8 (noptG 8))) = true} := ⟨lv1_0_w.1, by decide +kernel⟩
lemma p0 : ((T2.drop 0).take 286).all (fun c => !forceL c (gnext 8 (noptG 8))) = true := p0_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p1_w : {_u : Unit // ((T2.drop 286).take 81).all (fun c => !forceL c (gnext 8 (noptG 8))) = true} := ⟨p0_w.1, by decide +kernel⟩
lemma p1 : ((T2.drop 286).take 81).all (fun c => !forceL c (gnext 8 (noptG 8))) = true := p1_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p2_w : {_u : Unit // ((T2.drop 367).take 19).all (fun c => !forceL c (gnext 8 (noptG 8))) = true} := ⟨p1_w.1, by decide +kernel⟩
lemma p2 : ((T2.drop 367).take 19).all (fun c => !forceL c (gnext 8 (noptG 8))) = true := p2_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p3_w : {_u : Unit // ((T2.drop 386).take 31).all (fun c => !forceL c (gnext 8 (noptG 8))) = true} := ⟨p2_w.1, by decide +kernel⟩
lemma p3 : ((T2.drop 386).take 31).all (fun c => !forceL c (gnext 8 (noptG 8))) = true := p3_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p4_w : {_u : Unit // ((T2.drop 417).take 71).all (fun c => !forceL c (gnext 8 (noptG 8))) = true} := ⟨p3_w.1, by decide +kernel⟩
lemma p4 : ((T2.drop 417).take 71).all (fun c => !forceL c (gnext 8 (noptG 8))) = true := p4_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p5_w : {_u : Unit // (T2.drop 488).all (fun c => !forceL c (gnext 8 (noptG 8))) = true} := ⟨p4_w.1, by decide +kernel⟩
lemma p5 : (T2.drop 488).all (fun c => !forceL c (gnext 8 (noptG 8))) = true := p5_w.2
lemma tail_5 : (T2.drop 488).all (fun c => !forceL c (gnext 8 (noptG 8))) = true := p5
lemma tail_4 : (T2.drop 417).all (fun c => !forceL c (gnext 8 (noptG 8))) = true := all_next T2 (fun c => !forceL c (gnext 8 (noptG 8))) 417 71 p4 tail_5
lemma tail_3 : (T2.drop 386).all (fun c => !forceL c (gnext 8 (noptG 8))) = true := all_next T2 (fun c => !forceL c (gnext 8 (noptG 8))) 386 31 p3 tail_4
lemma tail_2 : (T2.drop 367).all (fun c => !forceL c (gnext 8 (noptG 8))) = true := all_next T2 (fun c => !forceL c (gnext 8 (noptG 8))) 367 19 p2 tail_3
lemma tail_1 : (T2.drop 286).all (fun c => !forceL c (gnext 8 (noptG 8))) = true := all_next T2 (fun c => !forceL c (gnext 8 (noptG 8))) 286 81 p1 tail_2
lemma leaf_f : T2.all (fun c => !forceL c (gnext 8 (noptG 8))) = true := all_first T2 (fun c => !forceL c (gnext 8 (noptG 8))) 286 (by simpa using p0) tail_1
lemma leaf_ok : T2.all (fun c => !gnext 8 (noptG 8) c) = true := unforce_all 8 T2 leaf_f
lemma no2 : ∀ r ∈ T2, r.Nodup → (∀ w ∈ r, Cons w) → ¬ live bopP uopP M60 8 r.toFinset := no_live_of_gnext leaf_ok
lemma nq1_1 : NoLive 9 (T1.drop 120) := by
  intro r hr; rw [List.drop_eq_nil_of_le (by decide +kernel)] at hr; exact absurd hr List.not_mem_nil
lemma nq1_0 : NoLive 9 (T1.drop 0) := nl_next T1 0 120 (aut_step (Bool.and_eq_true_iff.mp lv1_0).1 (cov_of (Bool.and_eq_true_iff.mp lv1_0).2) tc1 hAuts no2) nq1_1
lemma no1 : ∀ r ∈ T1, r.Nodup → (∀ w ∈ r, Cons w) → ¬ live bopP uopP M60 9 r.toFinset := by simpa [NoLive] using nq1_0
lemma nq0_1 : NoLive 10 (ROOTS.drop 36) := by
  intro r hr; rw [List.drop_eq_nil_of_le (by decide +kernel)] at hr; exact absurd hr List.not_mem_nil
lemma nq0_0 : NoLive 10 (ROOTS.drop 0) := nl_next ROOTS 0 36 (aut_step (Bool.and_eq_true_iff.mp lv0_0).1 (cov_of (Bool.and_eq_true_iff.mp lv0_0).2) tc0 hAuts no1) nq0_1
lemma no0 : ∀ r ∈ ROOTS, r.Nodup → (∀ w ∈ r, Cons w) → ¬ live bopP uopP M60 10 r.toFinset := by simpa [NoLive] using nq0_0
lemma roots_no_live : ∀ l ∈ ROOTS, l.Nodup → ¬ live bopP uopP M60 10 l.toFinset := by
  intro l hl hnd
  exact no0 l hl hnd (fun w hw => cons_of_consB (List.all_eq_true.mp hINPc w
    ((List.mem_sublists.mp (List.mem_filter.mp hl).1).subset hw)))

theorem refute_core (C : Circuit) (hF : ∀ g ∈ C.gates, okGateN g) (hs : C.size ≤ 10)
    (hrep : PEqualNP.Represents.Represents (fun (u : Fin 5) (v : Fin 5) => (10786976 : ℕ).testBit (5 * u.val + v.val)) C) : False := by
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
end PEqualNP.Outside.L_meta_115897

theorem PEqualNP.Outside.L_meta_115897 : (¬ (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 10786976 (5 * i.val + j.val)) C)) := by
  rintro ⟨C, hC, _, hs, hrep⟩
  exact PEqualNP.Outside.L_meta_115897.refute_core C (fun g hg => ⟨(hC g hg).1, (hC g hg).2, by simp [PEqualNP.Outside.L_meta_115897.NT]⟩) hs hrep
