import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_123704__k10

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

def P : ℕ := 0x1f
def M60 : ℕ := 0x7fffffff
def P60 : ℕ := 0x80000000
def M2 : ℕ := 0x3fffffffffffffff
def NGOAL : ℕ := 0x3fffffff80000000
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

def rows2P : List (Fin 5 × Fin 5) := [(4,3),(2,1),(0,0),(3,1),(4,3),(4,1),(3,1),(0,0),(4,3),(3,2),(4,3),(3,2),(3,0),(4,3),(2,1),(3,1),(2,1),(4,1),(0,0),(0,0),(3,2),(3,0),(4,1),(2,1),(4,0),(1,0),(1,0),(3,2),(1,0),(3,0),(3,2),(3,3),(0,1),(0,4),(3,3),(4,4),(0,1),(1,1),(2,0),(1,3),(3,4),(4,2),(2,2),(3,4),(2,3),(2,4),(0,1),(2,0),(1,1),(0,3),(0,2),(1,2),(2,0),(4,2),(1,1),(4,4),(1,4),(1,1),(3,3),(2,0),(3,3),(4,2)]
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

def INP2P : List ℕ := [0x64013000c0084,0x180290a00000000,0x241403100c3c06a,0x34900a016000000,0x8108040372c1084,0x810b44000814002,0x14000904e8309a48,0x1402108480002511,0x202c060048100a00,0x20a0020801422531]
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
lemma hGOAL_eq : enc (rows2P.map (fun p => (11765793 : ℕ).testBit (5 * p.1.val + p.2.val))) = M60 := by decide +kernel

def initial0 : List ℕ := [0x64013000c0084,0x180290a00000000,0x241403100c3c06a,0x34900a016000000,0x8108040372c1084,0x810b44000814002,0x14000904e8309a48,0x1402108480002511]
def initial1 : List ℕ := [0x64013000c0084,0x180290a00000000,0x241403100c3c06a,0x34900a016000000,0x8108040372c1084,0x810b44000814002,0x14000904e8309a48,0x202c060048100a00]
def initial2 : List ℕ := [0x64013000c0084,0x180290a00000000,0x241403100c3c06a,0x34900a016000000,0x810b44000814002,0x14000904e8309a48,0x1402108480002511,0x202c060048100a00]
def initial3 : List ℕ := [0x64013000c0084,0x180290a00000000,0x34900a016000000,0x8108040372c1084,0x810b44000814002,0x14000904e8309a48,0x1402108480002511,0x202c060048100a00]
def initial4 : List ℕ := [0x64013000c0084,0x241403100c3c06a,0x34900a016000000,0x8108040372c1084,0x810b44000814002,0x14000904e8309a48,0x1402108480002511,0x202c060048100a00]
def initial5 : List ℕ := [0x64013000c0084,0x180290a00000000,0x241403100c3c06a,0x34900a016000000,0x8108040372c1084,0x810b44000814002,0x1402108480002511,0x20a0020801422531]
def initial6 : List ℕ := [0x64013000c0084,0x180290a00000000,0x241403100c3c06a,0x34900a016000000,0x8108040372c1084,0x14000904e8309a48,0x1402108480002511,0x20a0020801422531]
def initial7 : List ℕ := [0x180290a00000000,0x241403100c3c06a,0x8108040372c1084,0x810b44000814002,0x14000904e8309a48,0x1402108480002511,0x20a0020801422531]
def initial8 : List ℕ := [0x64013000c0084,0x180290a00000000,0x241403100c3c06a,0x8108040372c1084,0x810b44000814002,0x14000904e8309a48,0x1402108480002511,0x20a0020801422531]
def initial9 : List ℕ := [0x180290a00000000,0x241403100c3c06a,0x34900a016000000,0x8108040372c1084,0x810b44000814002,0x14000904e8309a48,0x1402108480002511,0x20a0020801422531]
def initial10 : List ℕ := [0x64013000c0084,0x180290a00000000,0x241403100c3c06a,0x34900a016000000,0x8108040372c1084,0x810b44000814002,0x202c060048100a00,0x20a0020801422531]
def initial11 : List ℕ := [0x64013000c0084,0x180290a00000000,0x241403100c3c06a,0x34900a016000000,0x8108040372c1084,0x14000904e8309a48,0x202c060048100a00,0x20a0020801422531]
def initial12 : List ℕ := [0x180290a00000000,0x241403100c3c06a,0x8108040372c1084,0x810b44000814002,0x14000904e8309a48,0x202c060048100a00,0x20a0020801422531]
def initial13 : List ℕ := [0x64013000c0084,0x180290a00000000,0x241403100c3c06a,0x8108040372c1084,0x810b44000814002,0x14000904e8309a48,0x202c060048100a00,0x20a0020801422531]
def initial14 : List ℕ := [0x180290a00000000,0x241403100c3c06a,0x34900a016000000,0x8108040372c1084,0x810b44000814002,0x14000904e8309a48,0x202c060048100a00,0x20a0020801422531]
def initial15 : List ℕ := [0x64013000c0084,0x180290a00000000,0x241403100c3c06a,0x34900a016000000,0x810b44000814002,0x1402108480002511,0x202c060048100a00,0x20a0020801422531]
def initial16 : List ℕ := [0x64013000c0084,0x180290a00000000,0x34900a016000000,0x8108040372c1084,0x810b44000814002,0x1402108480002511,0x202c060048100a00,0x20a0020801422531]
def initial17 : List ℕ := [0x64013000c0084,0x241403100c3c06a,0x34900a016000000,0x8108040372c1084,0x810b44000814002,0x1402108480002511,0x202c060048100a00,0x20a0020801422531]
def initial18 : List ℕ := [0x64013000c0084,0x180290a00000000,0x241403100c3c06a,0x34900a016000000,0x14000904e8309a48,0x1402108480002511,0x202c060048100a00,0x20a0020801422531]
def initial19 : List ℕ := [0x64013000c0084,0x180290a00000000,0x34900a016000000,0x8108040372c1084,0x14000904e8309a48,0x1402108480002511,0x202c060048100a00,0x20a0020801422531]
def initial20 : List ℕ := [0x64013000c0084,0x241403100c3c06a,0x34900a016000000,0x8108040372c1084,0x14000904e8309a48,0x1402108480002511,0x202c060048100a00,0x20a0020801422531]
def initial21 : List ℕ := [0x180290a00000000,0x241403100c3c06a,0x810b44000814002,0x14000904e8309a48,0x1402108480002511,0x202c060048100a00,0x20a0020801422531]
def initial22 : List ℕ := [0x64013000c0084,0x180290a00000000,0x241403100c3c06a,0x810b44000814002,0x14000904e8309a48,0x1402108480002511,0x202c060048100a00,0x20a0020801422531]
def initial23 : List ℕ := [0x180290a00000000,0x241403100c3c06a,0x34900a016000000,0x810b44000814002,0x14000904e8309a48,0x1402108480002511,0x202c060048100a00,0x20a0020801422531]
def initial24 : List ℕ := [0x180290a00000000,0x8108040372c1084,0x810b44000814002,0x14000904e8309a48,0x1402108480002511,0x202c060048100a00,0x20a0020801422531]
def initial25 : List ℕ := [0x64013000c0084,0x180290a00000000,0x8108040372c1084,0x810b44000814002,0x14000904e8309a48,0x1402108480002511,0x202c060048100a00,0x20a0020801422531]
def initial26 : List ℕ := [0x241403100c3c06a,0x8108040372c1084,0x810b44000814002,0x14000904e8309a48,0x1402108480002511,0x202c060048100a00,0x20a0020801422531]
def initial27 : List ℕ := [0x64013000c0084,0x241403100c3c06a,0x8108040372c1084,0x810b44000814002,0x14000904e8309a48,0x1402108480002511,0x202c060048100a00,0x20a0020801422531]
def initial28 : List ℕ := [0x180290a00000000,0x241403100c3c06a,0x8108040372c1084,0x810b44000814002,0x14000904e8309a48,0x1402108480002511,0x202c060048100a00,0x20a0020801422531]
def initial29 : List ℕ := [0x180290a00000000,0x34900a016000000,0x8108040372c1084,0x810b44000814002,0x14000904e8309a48,0x1402108480002511,0x202c060048100a00,0x20a0020801422531]
def initial30 : List ℕ := [0x241403100c3c06a,0x34900a016000000,0x8108040372c1084,0x810b44000814002,0x14000904e8309a48,0x1402108480002511,0x202c060048100a00,0x20a0020801422531]
def initial31 : List ℕ := [0x64013000c0084,0x241403100c3c06a,0x34900a016000000,0x8108040372c1084,0x810b44000814002,0x14000904e8309a48,0x1402108480002511,0x202c060048100a00,0x20a0020801422531]
def initial32 : List ℕ := [0x64013000c0084,0x180290a00000000,0x241403100c3c06a,0x34900a016000000,0x8108040372c1084,0x810b44000814002,0x14000904e8309a48,0x1402108480002511,0x202c060048100a00,0x20a0020801422531]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h_initial : ROOTS = [initial0, initial1, initial2, initial3, initial4, initial5, initial6, initial7, initial8, initial9, initial10, initial11, initial12, initial13, initial14, initial15, initial16, initial17, initial18, initial19, initial20, initial21, initial22, initial23, initial24, initial25, initial26, initial27, initial28, initial29, initial30, initial31, initial32] := by decide +kernel
theorem no_of_children (k : ℕ) (ws : List ℕ) (hgoal : (ws == [M60]) = false)
    (hcheck : (kidsL (k+1) ws).all (fun c => !nopt (k+1) c) = true) : nopt (k+2) ws = false := by
  have h := expand_refute k [ws] (by simp [hgoal]) (by simpa [expand] using hcheck)
  simpa using h

def hardWord0 : ℕ := 0x2511
def hardWord1 : ℕ := 0x8048
def hardWord2 : ℕ := 0xc0084
def hardWord3 : ℕ := 0x420020
def hardWord4 : ℕ := 0x814002
def hardWord5 : ℕ := 0x16000000
def hardWord6 : ℕ := 0x48100a00
def hardWord7 : ℕ := 0x90000000000
def hardWord8 : ℕ := 0x64013000c0084
def hardWord9 : ℕ := 0x80000800000000
def hardWord10 : ℕ := 0x180290a00000000
def hardWord11 : ℕ := 0x241403100c3c06a
def hardWord12 : ℕ := 0x247403300cfc0ee
def hardWord13 : ℕ := 0x34900a016000000
def hardWord14 : ℕ := 0x34940b116c3c06a
def hardWord15 : ℕ := 0x34f40b3160c0084
def hardWord16 : ℕ := 0x3c1693b00c3c06a
def hardWord17 : ℕ := 0x810804000000000
def hardWord18 : ℕ := 0x8108040372c1084
def hardWord19 : ℕ := 0x810b44000814002
def hardWord20 : ℕ := 0x810b44037ad5086
def hardWord21 : ℕ := 0x990a94a372c1084
def hardWord22 : ℕ := 0x990bd4a00814002
def hardWord23 : ℕ := 0xa51c07137efd0ee
def hardWord24 : ℕ := 0xa51f47100c3c06a
def hardWord25 : ℕ := 0x14000904e8309a48
def hardWord26 : ℕ := 0x1402108480002511
def hardWord27 : ℕ := 0x14021984e830bf59
def hardWord28 : ℕ := 0x14064917e83c9acc
def hardWord29 : ℕ := 0x14065097800c2595
def hardWord30 : ℕ := 0x1580290ee8309a48
def hardWord31 : ℕ := 0x1582398e80002511
def hardWord32 : ℕ := 0x16414935e8f3da6a
def hardWord33 : ℕ := 0x164350b580c3e57b
def hardWord34 : ℕ := 0x174909a4fe309a48
def hardWord35 : ℕ := 0x174b10a496002511
def hardWord36 : ℕ := 0x1c108944ff3c9acc
def hardWord37 : ℕ := 0x1c10bd44e8b1da4a
def hardWord38 : ℕ := 0x1c1290c4b72c3595
def hardWord39 : ℕ := 0x1c12b4c480816513
def hardWord40 : ℕ := 0x1f5ffdf7febddace
def hardWord41 : ℕ := 0x1fd3f9ffb7eff5ff
def hardWord42 : ℕ := 0x202c060048100a00
def hardWord43 : ℕ := 0x202e4613481c0a84
def hardWord44 : ℕ := 0x20a0020801422531
def hardWord45 : ℕ := 0x20a6421b014e25b5
def hardWord46 : ℕ := 0x20ac060849522f31
def hardWord47 : ℕ := 0x21a02b0a01422531
def hardWord48 : ℕ := 0x21ac2f0a48100a00
def hardWord49 : ℕ := 0x226d463148d3ca6a
def hardWord50 : ℕ := 0x22e1423901c3e57b
def hardWord51 : ℕ := 0x236d06a05e100a00
def hardWord52 : ℕ := 0x23e902a817422531
def hardWord53 : ℕ := 0x283c86407f3c1a84
def hardWord54 : ℕ := 0x283cb64048914a02
def hardWord55 : ℕ := 0x28b08248376e35b5
def hardWord56 : ℕ := 0x28b0b64801c36533
def hardWord57 : ℕ := 0x2bfdef7b7fffdaee
def hardWord58 : ℕ := 0x2bfff6fb17cf65b7
def hardWord59 : ℕ := 0x342e1684c8102f11
def hardWord60 : ℕ := 0x34a00b0ce972bf79
def hardWord61 : ℕ := 0x37ef4bbfff7ebffd
def hardWord62 : ℕ := 0x37ef7fbfc8d3ef7b
def hardWord63 : ℕ := 0x3dbebfceff3c3f95
def hardWord64 : ℕ := 0x3e7fd6f5ffffffff
def hardState0 : List ℕ := [hardWord0, hardWord8, hardWord11, hardWord13, hardWord18, hardWord19, hardWord25, hardWord42]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hardCert0 : nopt 8 hardState0 = false := by decide +kernel
def hardState1 : List ℕ := [hardWord0, hardWord8, hardWord11, hardWord13, hardWord18, hardWord19, hardWord25, hardWord42, hardWord44]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hardCert1 : nopt 8 hardState1 = false := by decide +kernel
def hardState2 : List ℕ := [hardWord0, hardWord11, hardWord18, hardWord19, hardWord25, hardWord42, hardWord44]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hardCert2 : nopt 8 hardState2 = false := by decide +kernel
def hardState3 : List ℕ := [hardWord1, hardWord10, hardWord18, hardWord19, hardWord25, hardWord42, hardWord44]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hardCert3 : nopt 8 hardState3 = false := by decide +kernel
def hardState4 : List ℕ := [hardWord2, hardWord11, hardWord13, hardWord18, hardWord19, hardWord25, hardWord26, hardWord42, hardWord44]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hardCert4 : nopt 8 hardState4 = false := by decide +kernel
def hardState5 : List ℕ := [hardWord3, hardWord10, hardWord18, hardWord19, hardWord25, hardWord26, hardWord44]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hardCert5 : nopt 8 hardState5 = false := by decide +kernel
def hardState6 : List ℕ := [hardWord4, hardWord8, hardWord11, hardWord13, hardWord18, hardWord25, hardWord26, hardWord42, hardWord44]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hardCert6 : nopt 8 hardState6 = false := by decide +kernel
def hardState7 : List ℕ := [hardWord4, hardWord11, hardWord18, hardWord19, hardWord25, hardWord26, hardWord42, hardWord44]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hardCert7 : nopt 8 hardState7 = false := by decide +kernel
def hardState8 : List ℕ := [hardWord4, hardWord18, hardWord19, hardWord25, hardWord26, hardWord42, hardWord44]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hardCert8 : nopt 8 hardState8 = false := by decide +kernel
def hardState9 : List ℕ := [hardWord5, hardWord8, hardWord11, hardWord18, hardWord19, hardWord25, hardWord26, hardWord42, hardWord44]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hardCert9 : nopt 8 hardState9 = false := by decide +kernel
def hardState10 : List ℕ := [hardWord6, hardWord8, hardWord11, hardWord13, hardWord18, hardWord19, hardWord25, hardWord26, hardWord44]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hardCert10 : nopt 8 hardState10 = false := by decide +kernel
def hardState11 : List ℕ := [hardWord6, hardWord8, hardWord11, hardWord13, hardWord18, hardWord19, hardWord26, hardWord44]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hardCert11 : nopt 8 hardState11 = false := by decide +kernel
def hardState12 : List ℕ := [hardWord6, hardWord11, hardWord18, hardWord19, hardWord25, hardWord26, hardWord44]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hardCert12 : nopt 8 hardState12 = false := by decide +kernel
def hardState13 : List ℕ := [hardWord7, hardWord11, hardWord18, hardWord19, hardWord25, hardWord26, hardWord44]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hardCert13 : nopt 8 hardState13 = false := by decide +kernel
def hardState14 : List ℕ := [hardWord8, hardWord11, hardWord13, hardWord18, hardWord19, hardWord25, hardWord26, hardWord42, hardWord46]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hardCert14 : nopt 8 hardState14 = false := by decide +kernel
def hardState15 : List ℕ := [hardWord8, hardWord11, hardWord13, hardWord18, hardWord19, hardWord25, hardWord26, hardWord42, hardWord55]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hardCert15 : nopt 8 hardState15 = false := by decide +kernel
def hardState16 : List ℕ := [hardWord8, hardWord11, hardWord13, hardWord18, hardWord19, hardWord25, hardWord26, hardWord43, hardWord44]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hardCert16 : nopt 8 hardState16 = false := by decide +kernel
def hardState17 : List ℕ := [hardWord8, hardWord11, hardWord13, hardWord18, hardWord19, hardWord25, hardWord26, hardWord44, hardWord46]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hardCert17 : nopt 8 hardState17 = false := by decide +kernel
def hardState18 : List ℕ := [hardWord8, hardWord11, hardWord13, hardWord18, hardWord19, hardWord25, hardWord26, hardWord44, hardWord49]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hardCert18 : nopt 8 hardState18 = false := by decide +kernel
def hardState19 : List ℕ := [hardWord8, hardWord11, hardWord13, hardWord18, hardWord19, hardWord25, hardWord26, hardWord44, hardWord51]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hardCert19 : nopt 8 hardState19 = false := by decide +kernel
def hardState20 : List ℕ := [hardWord8, hardWord11, hardWord13, hardWord18, hardWord19, hardWord25, hardWord26, hardWord44, hardWord53]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hardCert20 : nopt 8 hardState20 = false := by decide +kernel
def hardState21 : List ℕ := [hardWord8, hardWord11, hardWord13, hardWord18, hardWord19, hardWord25, hardWord26, hardWord44, hardWord54]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hardCert21 : nopt 8 hardState21 = false := by decide +kernel
def hardState22 : List ℕ := [hardWord8, hardWord11, hardWord13, hardWord18, hardWord19, hardWord25, hardWord26, hardWord46]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hardCert22 : nopt 8 hardState22 = false := by decide +kernel
def hardState23 : List ℕ := [hardWord8, hardWord11, hardWord13, hardWord18, hardWord19, hardWord25, hardWord27, hardWord42, hardWord44]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hardCert23 : nopt 8 hardState23 = false := by decide +kernel
def hardState24 : List ℕ := [hardWord8, hardWord11, hardWord13, hardWord18, hardWord19, hardWord25, hardWord29, hardWord42, hardWord44]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hardCert24 : nopt 8 hardState24 = false := by decide +kernel
def hardState25 : List ℕ := [hardWord8, hardWord11, hardWord13, hardWord18, hardWord19, hardWord25, hardWord33, hardWord42, hardWord44]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hardCert25 : nopt 8 hardState25 = false := by decide +kernel
def hardState26 : List ℕ := [hardWord8, hardWord11, hardWord13, hardWord18, hardWord19, hardWord25, hardWord35, hardWord42, hardWord44]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hardCert26 : nopt 8 hardState26 = false := by decide +kernel
def hardState27 : List ℕ := [hardWord8, hardWord11, hardWord13, hardWord18, hardWord19, hardWord25, hardWord38, hardWord42, hardWord44]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hardCert27 : nopt 8 hardState27 = false := by decide +kernel
def hardState28 : List ℕ := [hardWord8, hardWord11, hardWord13, hardWord18, hardWord19, hardWord25, hardWord39, hardWord42, hardWord44]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hardCert28 : nopt 8 hardState28 = false := by decide +kernel
def hardState29 : List ℕ := [hardWord8, hardWord11, hardWord13, hardWord18, hardWord19, hardWord26, hardWord27, hardWord42, hardWord44]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hardCert29 : nopt 8 hardState29 = false := by decide +kernel
def hardState30 : List ℕ := [hardWord8, hardWord11, hardWord13, hardWord18, hardWord19, hardWord27, hardWord42, hardWord44]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hardCert30 : nopt 8 hardState30 = false := by decide +kernel
def hardState31 : List ℕ := [hardWord8, hardWord11, hardWord13, hardWord18, hardWord20, hardWord25, hardWord26, hardWord42, hardWord44]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hardCert31 : nopt 8 hardState31 = false := by decide +kernel
def hardState32 : List ℕ := [hardWord8, hardWord11, hardWord13, hardWord18, hardWord25, hardWord26, hardWord37, hardWord42, hardWord44]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hardCert32 : nopt 8 hardState32 = false := by decide +kernel
def hardState33 : List ℕ := [hardWord8, hardWord11, hardWord13, hardWord18, hardWord25, hardWord26, hardWord39, hardWord42, hardWord44]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hardCert33 : nopt 8 hardState33 = false := by decide +kernel
def hardState34 : List ℕ := [hardWord8, hardWord11, hardWord13, hardWord18, hardWord25, hardWord26, hardWord42, hardWord44, hardWord54]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hardCert34 : nopt 8 hardState34 = false := by decide +kernel
def hardState35 : List ℕ := [hardWord8, hardWord11, hardWord13, hardWord18, hardWord25, hardWord26, hardWord42, hardWord44, hardWord56]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hardCert35 : nopt 8 hardState35 = false := by decide +kernel
def hardState36 : List ℕ := [hardWord8, hardWord11, hardWord13, hardWord18, hardWord25, hardWord26, hardWord44, hardWord54]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hardCert36 : nopt 8 hardState36 = false := by decide +kernel
def hardState37 : List ℕ := [hardWord8, hardWord11, hardWord13, hardWord18, hardWord25, hardWord39, hardWord42, hardWord44]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hardCert37 : nopt 8 hardState37 = false := by decide +kernel
def hardState38 : List ℕ := [hardWord8, hardWord11, hardWord13, hardWord19, hardWord20, hardWord25, hardWord26, hardWord42, hardWord44]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hardCert38 : nopt 8 hardState38 = false := by decide +kernel
def hardState39 : List ℕ := [hardWord8, hardWord11, hardWord13, hardWord20, hardWord25, hardWord26, hardWord42, hardWord44]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hardCert39 : nopt 8 hardState39 = false := by decide +kernel
def hardState40 : List ℕ := [hardWord8, hardWord11, hardWord14, hardWord18, hardWord19, hardWord25, hardWord26, hardWord42, hardWord44]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hardCert40 : nopt 8 hardState40 = false := by decide +kernel
def hardState41 : List ℕ := [hardWord8, hardWord11, hardWord15, hardWord18, hardWord19, hardWord25, hardWord26, hardWord42, hardWord44]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hardCert41 : nopt 8 hardState41 = false := by decide +kernel
def hardState42 : List ℕ := [hardWord8, hardWord11, hardWord18, hardWord19, hardWord25, hardWord26, hardWord34, hardWord42, hardWord44]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hardCert42 : nopt 8 hardState42 = false := by decide +kernel
def hardState43 : List ℕ := [hardWord8, hardWord11, hardWord18, hardWord19, hardWord25, hardWord26, hardWord35, hardWord42, hardWord44]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hardCert43 : nopt 8 hardState43 = false := by decide +kernel
def hardState44 : List ℕ := [hardWord8, hardWord11, hardWord18, hardWord19, hardWord25, hardWord26, hardWord42, hardWord44, hardWord51]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hardCert44 : nopt 8 hardState44 = false := by decide +kernel
def hardState45 : List ℕ := [hardWord8, hardWord11, hardWord18, hardWord19, hardWord25, hardWord26, hardWord42, hardWord44, hardWord52]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hardCert45 : nopt 8 hardState45 = false := by decide +kernel
def hardState46 : List ℕ := [hardWord8, hardWord11, hardWord18, hardWord19, hardWord25, hardWord26, hardWord44, hardWord51]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hardCert46 : nopt 8 hardState46 = false := by decide +kernel
def hardState47 : List ℕ := [hardWord8, hardWord11, hardWord18, hardWord19, hardWord25, hardWord35, hardWord42, hardWord44]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hardCert47 : nopt 8 hardState47 = false := by decide +kernel
def hardState48 : List ℕ := [hardWord8, hardWord12, hardWord13, hardWord18, hardWord19, hardWord25, hardWord26, hardWord42, hardWord44]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hardCert48 : nopt 8 hardState48 = false := by decide +kernel
def hardState49 : List ℕ := [hardWord8, hardWord13, hardWord14, hardWord18, hardWord19, hardWord25, hardWord26, hardWord42, hardWord44]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hardCert49 : nopt 8 hardState49 = false := by decide +kernel
def hardState50 : List ℕ := [hardWord8, hardWord14, hardWord18, hardWord19, hardWord25, hardWord26, hardWord42, hardWord44]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hardCert50 : nopt 8 hardState50 = false := by decide +kernel
def hardState51 : List ℕ := [hardWord9, hardWord11, hardWord18, hardWord19, hardWord25, hardWord42, hardWord44]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hardCert51 : nopt 8 hardState51 = false := by decide +kernel
def hardState52 : List ℕ := [hardWord10, hardWord11, hardWord18, hardWord19, hardWord25, hardWord26, hardWord39, hardWord44]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hardCert52 : nopt 8 hardState52 = false := by decide +kernel
def hardState53 : List ℕ := [hardWord10, hardWord11, hardWord18, hardWord19, hardWord25, hardWord26, hardWord40]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hardCert53 : nopt 8 hardState53 = false := by decide +kernel
def hardState54 : List ℕ := [hardWord10, hardWord11, hardWord18, hardWord19, hardWord25, hardWord26, hardWord47]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hardCert54 : nopt 8 hardState54 = false := by decide +kernel
def hardState55 : List ℕ := [hardWord10, hardWord11, hardWord18, hardWord19, hardWord25, hardWord26, hardWord55]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hardCert55 : nopt 8 hardState55 = false := by decide +kernel
def hardState56 : List ℕ := [hardWord10, hardWord11, hardWord18, hardWord19, hardWord25, hardWord26, hardWord56]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hardCert56 : nopt 8 hardState56 = false := by decide +kernel
def hardState57 : List ℕ := [hardWord10, hardWord11, hardWord18, hardWord19, hardWord25, hardWord26, hardWord60]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hardCert57 : nopt 8 hardState57 = false := by decide +kernel
def hardState58 : List ℕ := [hardWord10, hardWord11, hardWord18, hardWord19, hardWord25, hardWord31, hardWord44]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hardCert58 : nopt 8 hardState58 = false := by decide +kernel
def hardState59 : List ℕ := [hardWord10, hardWord11, hardWord18, hardWord19, hardWord25, hardWord33, hardWord44]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hardCert59 : nopt 8 hardState59 = false := by decide +kernel
def hardState60 : List ℕ := [hardWord10, hardWord11, hardWord18, hardWord19, hardWord25, hardWord38, hardWord44]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hardCert60 : nopt 8 hardState60 = false := by decide +kernel
def hardState61 : List ℕ := [hardWord10, hardWord11, hardWord18, hardWord19, hardWord25, hardWord39, hardWord44]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hardCert61 : nopt 8 hardState61 = false := by decide +kernel
def hardState62 : List ℕ := [hardWord10, hardWord11, hardWord18, hardWord19, hardWord25, hardWord40, hardWord42]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hardCert62 : nopt 8 hardState62 = false := by decide +kernel
def hardState63 : List ℕ := [hardWord10, hardWord11, hardWord18, hardWord19, hardWord25, hardWord41, hardWord44]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hardCert63 : nopt 8 hardState63 = false := by decide +kernel
def hardState64 : List ℕ := [hardWord10, hardWord11, hardWord18, hardWord19, hardWord25, hardWord42, hardWord44, hardWord54]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hardCert64 : nopt 8 hardState64 = false := by decide +kernel
def hardState65 : List ℕ := [hardWord10, hardWord11, hardWord18, hardWord19, hardWord25, hardWord42, hardWord46]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hardCert65 : nopt 8 hardState65 = false := by decide +kernel
def hardState66 : List ℕ := [hardWord10, hardWord11, hardWord18, hardWord19, hardWord25, hardWord42, hardWord47]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hardCert66 : nopt 8 hardState66 = false := by decide +kernel
def hardState67 : List ℕ := [hardWord10, hardWord11, hardWord18, hardWord19, hardWord25, hardWord42, hardWord55]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hardCert67 : nopt 8 hardState67 = false := by decide +kernel
def hardState68 : List ℕ := [hardWord10, hardWord11, hardWord18, hardWord19, hardWord25, hardWord42, hardWord56]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hardCert68 : nopt 8 hardState68 = false := by decide +kernel
def hardState69 : List ℕ := [hardWord10, hardWord11, hardWord18, hardWord19, hardWord25, hardWord42, hardWord60]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hardCert69 : nopt 8 hardState69 = false := by decide +kernel
def hardState70 : List ℕ := [hardWord10, hardWord11, hardWord18, hardWord19, hardWord25, hardWord44, hardWord48]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hardCert70 : nopt 8 hardState70 = false := by decide +kernel
def hardState71 : List ℕ := [hardWord10, hardWord11, hardWord18, hardWord19, hardWord25, hardWord44, hardWord49]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hardCert71 : nopt 8 hardState71 = false := by decide +kernel
def hardState72 : List ℕ := [hardWord10, hardWord11, hardWord18, hardWord19, hardWord25, hardWord44, hardWord53]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hardCert72 : nopt 8 hardState72 = false := by decide +kernel
def hardState73 : List ℕ := [hardWord10, hardWord11, hardWord18, hardWord19, hardWord25, hardWord44, hardWord54]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hardCert73 : nopt 8 hardState73 = false := by decide +kernel
def hardState74 : List ℕ := [hardWord10, hardWord11, hardWord18, hardWord19, hardWord25, hardWord44, hardWord57]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hardCert74 : nopt 8 hardState74 = false := by decide +kernel
def hardState75 : List ℕ := [hardWord10, hardWord11, hardWord18, hardWord19, hardWord26, hardWord27, hardWord44]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hardCert75 : nopt 8 hardState75 = false := by decide +kernel
def hardState76 : List ℕ := [hardWord10, hardWord11, hardWord18, hardWord19, hardWord26, hardWord30, hardWord44]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hardCert76 : nopt 8 hardState76 = false := by decide +kernel
def hardState77 : List ℕ := [hardWord10, hardWord11, hardWord18, hardWord19, hardWord26, hardWord36, hardWord44]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hardCert77 : nopt 8 hardState77 = false := by decide +kernel
def hardState78 : List ℕ := [hardWord10, hardWord11, hardWord18, hardWord19, hardWord26, hardWord37, hardWord44]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hardCert78 : nopt 8 hardState78 = false := by decide +kernel
def hardState79 : List ℕ := [hardWord10, hardWord11, hardWord18, hardWord19, hardWord26, hardWord44, hardWord58]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hardCert79 : nopt 8 hardState79 = false := by decide +kernel
def hardState80 : List ℕ := [hardWord10, hardWord11, hardWord18, hardWord19, hardWord26, hardWord44, hardWord60]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hardCert80 : nopt 8 hardState80 = false := by decide +kernel
def hardState81 : List ℕ := [hardWord10, hardWord11, hardWord18, hardWord19, hardWord30, hardWord42, hardWord44]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hardCert81 : nopt 8 hardState81 = false := by decide +kernel
def hardState82 : List ℕ := [hardWord10, hardWord11, hardWord18, hardWord19, hardWord36, hardWord42, hardWord44]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hardCert82 : nopt 8 hardState82 = false := by decide +kernel
def hardState83 : List ℕ := [hardWord10, hardWord11, hardWord18, hardWord19, hardWord37, hardWord42, hardWord44]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hardCert83 : nopt 8 hardState83 = false := by decide +kernel
def hardState84 : List ℕ := [hardWord10, hardWord11, hardWord18, hardWord19, hardWord42, hardWord44, hardWord58]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hardCert84 : nopt 8 hardState84 = false := by decide +kernel
def hardState85 : List ℕ := [hardWord10, hardWord11, hardWord18, hardWord19, hardWord42, hardWord44, hardWord60]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hardCert85 : nopt 8 hardState85 = false := by decide +kernel
def hardState86 : List ℕ := [hardWord10, hardWord11, hardWord18, hardWord22, hardWord25, hardWord26, hardWord44]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hardCert86 : nopt 8 hardState86 = false := by decide +kernel
def hardState87 : List ℕ := [hardWord10, hardWord11, hardWord18, hardWord22, hardWord25, hardWord42, hardWord44]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hardCert87 : nopt 8 hardState87 = false := by decide +kernel
def hardState88 : List ℕ := [hardWord10, hardWord11, hardWord18, hardWord25, hardWord26, hardWord37, hardWord44]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hardCert88 : nopt 8 hardState88 = false := by decide +kernel
def hardState89 : List ℕ := [hardWord10, hardWord11, hardWord18, hardWord25, hardWord26, hardWord39, hardWord44]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hardCert89 : nopt 8 hardState89 = false := by decide +kernel
def hardState90 : List ℕ := [hardWord10, hardWord11, hardWord18, hardWord25, hardWord26, hardWord44, hardWord56]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hardCert90 : nopt 8 hardState90 = false := by decide +kernel
def hardState91 : List ℕ := [hardWord10, hardWord11, hardWord18, hardWord25, hardWord26, hardWord44, hardWord61]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hardCert91 : nopt 8 hardState91 = false := by decide +kernel
def hardState92 : List ℕ := [hardWord10, hardWord11, hardWord18, hardWord25, hardWord37, hardWord42, hardWord44]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hardCert92 : nopt 8 hardState92 = false := by decide +kernel
def hardState93 : List ℕ := [hardWord10, hardWord11, hardWord18, hardWord25, hardWord39, hardWord44]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hardCert93 : nopt 8 hardState93 = false := by decide +kernel
def hardState94 : List ℕ := [hardWord10, hardWord11, hardWord18, hardWord25, hardWord42, hardWord44, hardWord54]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hardCert94 : nopt 8 hardState94 = false := by decide +kernel
def hardState95 : List ℕ := [hardWord10, hardWord11, hardWord18, hardWord25, hardWord42, hardWord44, hardWord56]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hardCert95 : nopt 8 hardState95 = false := by decide +kernel
def hardState96 : List ℕ := [hardWord10, hardWord11, hardWord18, hardWord25, hardWord42, hardWord44, hardWord61]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hardCert96 : nopt 8 hardState96 = false := by decide +kernel
def hardState97 : List ℕ := [hardWord10, hardWord11, hardWord18, hardWord25, hardWord44, hardWord54]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hardCert97 : nopt 8 hardState97 = false := by decide +kernel
def hardState98 : List ℕ := [hardWord10, hardWord11, hardWord19, hardWord20, hardWord25, hardWord26, hardWord44]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hardCert98 : nopt 8 hardState98 = false := by decide +kernel
def hardState99 : List ℕ := [hardWord10, hardWord11, hardWord19, hardWord20, hardWord25, hardWord42, hardWord44]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hardCert99 : nopt 8 hardState99 = false := by decide +kernel
def hardState100 : List ℕ := [hardWord10, hardWord11, hardWord19, hardWord21, hardWord25, hardWord26, hardWord44]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hardCert100 : nopt 8 hardState100 = false := by decide +kernel
def hardState101 : List ℕ := [hardWord10, hardWord11, hardWord19, hardWord21, hardWord25, hardWord42, hardWord44]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hardCert101 : nopt 8 hardState101 = false := by decide +kernel
def hardState102 : List ℕ := [hardWord10, hardWord11, hardWord19, hardWord23, hardWord25, hardWord26, hardWord44]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hardCert102 : nopt 8 hardState102 = false := by decide +kernel
def hardState103 : List ℕ := [hardWord10, hardWord11, hardWord19, hardWord23, hardWord25, hardWord42, hardWord44]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hardCert103 : nopt 8 hardState103 = false := by decide +kernel
def hardState104 : List ℕ := [hardWord10, hardWord11, hardWord19, hardWord25, hardWord26, hardWord36, hardWord44]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hardCert104 : nopt 8 hardState104 = false := by decide +kernel
def hardState105 : List ℕ := [hardWord10, hardWord11, hardWord19, hardWord25, hardWord26, hardWord38, hardWord44]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hardCert105 : nopt 8 hardState105 = false := by decide +kernel
def hardState106 : List ℕ := [hardWord10, hardWord11, hardWord19, hardWord25, hardWord26, hardWord44, hardWord55]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hardCert106 : nopt 8 hardState106 = false := by decide +kernel
def hardState107 : List ℕ := [hardWord10, hardWord11, hardWord19, hardWord25, hardWord26, hardWord44, hardWord62]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hardCert107 : nopt 8 hardState107 = false := by decide +kernel
def hardState108 : List ℕ := [hardWord10, hardWord11, hardWord19, hardWord25, hardWord26, hardWord55]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hardCert108 : nopt 8 hardState108 = false := by decide +kernel
def hardState109 : List ℕ := [hardWord10, hardWord11, hardWord19, hardWord25, hardWord42, hardWord44, hardWord53]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hardCert109 : nopt 8 hardState109 = false := by decide +kernel
def hardState110 : List ℕ := [hardWord10, hardWord11, hardWord19, hardWord25, hardWord42, hardWord44, hardWord55]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hardCert110 : nopt 8 hardState110 = false := by decide +kernel
def hardState111 : List ℕ := [hardWord10, hardWord11, hardWord19, hardWord25, hardWord42, hardWord44, hardWord62]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hardCert111 : nopt 8 hardState111 = false := by decide +kernel
def hardState112 : List ℕ := [hardWord10, hardWord11, hardWord19, hardWord25, hardWord42, hardWord55]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hardCert112 : nopt 8 hardState112 = false := by decide +kernel
def hardState113 : List ℕ := [hardWord10, hardWord11, hardWord19, hardWord26, hardWord36, hardWord44]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hardCert113 : nopt 8 hardState113 = false := by decide +kernel
def hardState114 : List ℕ := [hardWord10, hardWord16, hardWord18, hardWord19, hardWord25, hardWord26, hardWord44]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hardCert114 : nopt 8 hardState114 = false := by decide +kernel
def hardState115 : List ℕ := [hardWord10, hardWord16, hardWord18, hardWord19, hardWord25, hardWord42, hardWord44]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hardCert115 : nopt 8 hardState115 = false := by decide +kernel
def hardState116 : List ℕ := [hardWord10, hardWord18, hardWord19, hardWord23, hardWord25, hardWord26, hardWord44]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hardCert116 : nopt 8 hardState116 = false := by decide +kernel
def hardState117 : List ℕ := [hardWord10, hardWord18, hardWord19, hardWord23, hardWord25, hardWord42, hardWord44]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hardCert117 : nopt 8 hardState117 = false := by decide +kernel
def hardState118 : List ℕ := [hardWord10, hardWord18, hardWord19, hardWord24, hardWord25, hardWord26, hardWord44]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hardCert118 : nopt 8 hardState118 = false := by decide +kernel
def hardState119 : List ℕ := [hardWord10, hardWord18, hardWord19, hardWord24, hardWord25, hardWord42, hardWord44]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hardCert119 : nopt 8 hardState119 = false := by decide +kernel
def hardState120 : List ℕ := [hardWord10, hardWord18, hardWord19, hardWord25, hardWord26, hardWord32, hardWord44]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hardCert120 : nopt 8 hardState120 = false := by decide +kernel
def hardState121 : List ℕ := [hardWord10, hardWord18, hardWord19, hardWord25, hardWord26, hardWord33, hardWord44]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hardCert121 : nopt 8 hardState121 = false := by decide +kernel
def hardState122 : List ℕ := [hardWord10, hardWord18, hardWord19, hardWord25, hardWord26, hardWord44, hardWord63]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hardCert122 : nopt 8 hardState122 = false := by decide +kernel
def hardState123 : List ℕ := [hardWord10, hardWord18, hardWord19, hardWord25, hardWord42, hardWord44, hardWord49]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hardCert123 : nopt 8 hardState123 = false := by decide +kernel
def hardState124 : List ℕ := [hardWord10, hardWord18, hardWord19, hardWord25, hardWord42, hardWord44, hardWord50]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hardCert124 : nopt 8 hardState124 = false := by decide +kernel
def hardState125 : List ℕ := [hardWord10, hardWord18, hardWord19, hardWord25, hardWord42, hardWord44, hardWord63]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hardCert125 : nopt 8 hardState125 = false := by decide +kernel
def hardState126 : List ℕ := [hardWord11, hardWord12, hardWord13, hardWord18, hardWord19, hardWord25, hardWord26, hardWord42, hardWord44]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hardCert126 : nopt 8 hardState126 = false := by decide +kernel
def hardState127 : List ℕ := [hardWord11, hardWord13, hardWord15, hardWord18, hardWord19, hardWord25, hardWord26, hardWord42, hardWord44]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hardCert127 : nopt 8 hardState127 = false := by decide +kernel
def hardState128 : List ℕ := [hardWord11, hardWord13, hardWord18, hardWord19, hardWord25, hardWord26, hardWord28, hardWord42, hardWord44]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hardCert128 : nopt 8 hardState128 = false := by decide +kernel
def hardState129 : List ℕ := [hardWord11, hardWord13, hardWord18, hardWord19, hardWord25, hardWord26, hardWord29, hardWord42, hardWord44]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hardCert129 : nopt 8 hardState129 = false := by decide +kernel
def hardState130 : List ℕ := [hardWord11, hardWord13, hardWord18, hardWord19, hardWord25, hardWord26, hardWord42, hardWord43, hardWord44]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hardCert130 : nopt 8 hardState130 = false := by decide +kernel
def hardState131 : List ℕ := [hardWord11, hardWord13, hardWord18, hardWord19, hardWord25, hardWord26, hardWord42, hardWord44, hardWord45]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hardCert131 : nopt 8 hardState131 = false := by decide +kernel
def hardState132 : List ℕ := [hardWord11, hardWord13, hardWord18, hardWord19, hardWord25, hardWord26, hardWord43, hardWord44]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hardCert132 : nopt 8 hardState132 = false := by decide +kernel
def hardState133 : List ℕ := [hardWord11, hardWord13, hardWord18, hardWord19, hardWord25, hardWord29, hardWord42, hardWord44]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hardCert133 : nopt 8 hardState133 = false := by decide +kernel
def hardState134 : List ℕ := [hardWord11, hardWord15, hardWord18, hardWord19, hardWord25, hardWord26, hardWord42, hardWord44]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hardCert134 : nopt 8 hardState134 = false := by decide +kernel
def hardState135 : List ℕ := [hardWord11, hardWord16, hardWord18, hardWord19, hardWord25, hardWord26, hardWord44]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hardCert135 : nopt 8 hardState135 = false := by decide +kernel
def hardState136 : List ℕ := [hardWord11, hardWord16, hardWord18, hardWord19, hardWord25, hardWord42, hardWord44]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hardCert136 : nopt 8 hardState136 = false := by decide +kernel
def hardState137 : List ℕ := [hardWord11, hardWord17, hardWord18, hardWord19, hardWord25, hardWord26, hardWord42, hardWord44]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hardCert137 : nopt 8 hardState137 = false := by decide +kernel
def hardState138 : List ℕ := [hardWord11, hardWord18, hardWord19, hardWord20, hardWord25, hardWord26, hardWord42, hardWord44]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hardCert138 : nopt 8 hardState138 = false := by decide +kernel
def hardState139 : List ℕ := [hardWord11, hardWord18, hardWord19, hardWord21, hardWord25, hardWord26, hardWord44]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hardCert139 : nopt 8 hardState139 = false := by decide +kernel
def hardState140 : List ℕ := [hardWord11, hardWord18, hardWord19, hardWord21, hardWord25, hardWord42, hardWord44]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hardCert140 : nopt 8 hardState140 = false := by decide +kernel
def hardState141 : List ℕ := [hardWord11, hardWord18, hardWord19, hardWord22, hardWord25, hardWord26, hardWord44]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hardCert141 : nopt 8 hardState141 = false := by decide +kernel
def hardState142 : List ℕ := [hardWord11, hardWord18, hardWord19, hardWord22, hardWord25, hardWord42, hardWord44]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hardCert142 : nopt 8 hardState142 = false := by decide +kernel
def hardState143 : List ℕ := [hardWord11, hardWord18, hardWord19, hardWord24, hardWord25, hardWord26, hardWord42, hardWord44]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hardCert143 : nopt 8 hardState143 = false := by decide +kernel
def hardState144 : List ℕ := [hardWord11, hardWord18, hardWord19, hardWord25, hardWord26, hardWord31, hardWord44]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hardCert144 : nopt 8 hardState144 = false := by decide +kernel
def hardState145 : List ℕ := [hardWord11, hardWord18, hardWord19, hardWord25, hardWord26, hardWord37, hardWord42, hardWord44]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hardCert145 : nopt 8 hardState145 = false := by decide +kernel
def hardState146 : List ℕ := [hardWord11, hardWord18, hardWord19, hardWord25, hardWord26, hardWord39, hardWord42, hardWord44]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hardCert146 : nopt 8 hardState146 = false := by decide +kernel
def hardState147 : List ℕ := [hardWord11, hardWord18, hardWord19, hardWord25, hardWord26, hardWord40, hardWord42]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hardCert147 : nopt 8 hardState147 = false := by decide +kernel
def hardState148 : List ℕ := [hardWord11, hardWord18, hardWord19, hardWord25, hardWord26, hardWord41, hardWord44]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hardCert148 : nopt 8 hardState148 = false := by decide +kernel
def hardState149 : List ℕ := [hardWord11, hardWord18, hardWord19, hardWord25, hardWord26, hardWord42, hardWord44, hardWord54]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hardCert149 : nopt 8 hardState149 = false := by decide +kernel
def hardState150 : List ℕ := [hardWord11, hardWord18, hardWord19, hardWord25, hardWord26, hardWord42, hardWord44, hardWord56]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hardCert150 : nopt 8 hardState150 = false := by decide +kernel
def hardState151 : List ℕ := [hardWord11, hardWord18, hardWord19, hardWord25, hardWord26, hardWord42, hardWord44, hardWord61]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hardCert151 : nopt 8 hardState151 = false := by decide +kernel
def hardState152 : List ℕ := [hardWord11, hardWord18, hardWord19, hardWord25, hardWord26, hardWord42, hardWord46]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hardCert152 : nopt 8 hardState152 = false := by decide +kernel
def hardState153 : List ℕ := [hardWord11, hardWord18, hardWord19, hardWord25, hardWord26, hardWord42, hardWord55]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hardCert153 : nopt 8 hardState153 = false := by decide +kernel
def hardState154 : List ℕ := [hardWord11, hardWord18, hardWord19, hardWord25, hardWord26, hardWord42, hardWord56]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hardCert154 : nopt 8 hardState154 = false := by decide +kernel
def hardState155 : List ℕ := [hardWord11, hardWord18, hardWord19, hardWord25, hardWord26, hardWord42, hardWord60]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hardCert155 : nopt 8 hardState155 = false := by decide +kernel
def hardState156 : List ℕ := [hardWord11, hardWord18, hardWord19, hardWord25, hardWord26, hardWord44, hardWord46]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hardCert156 : nopt 8 hardState156 = false := by decide +kernel
def hardState157 : List ℕ := [hardWord11, hardWord18, hardWord19, hardWord25, hardWord26, hardWord44, hardWord47]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hardCert157 : nopt 8 hardState157 = false := by decide +kernel
def hardState158 : List ℕ := [hardWord11, hardWord18, hardWord19, hardWord25, hardWord26, hardWord44, hardWord49]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hardCert158 : nopt 8 hardState158 = false := by decide +kernel
def hardState159 : List ℕ := [hardWord11, hardWord18, hardWord19, hardWord25, hardWord26, hardWord44, hardWord53]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hardCert159 : nopt 8 hardState159 = false := by decide +kernel
def hardState160 : List ℕ := [hardWord11, hardWord18, hardWord19, hardWord25, hardWord26, hardWord44, hardWord54]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hardCert160 : nopt 8 hardState160 = false := by decide +kernel
def hardState161 : List ℕ := [hardWord11, hardWord18, hardWord19, hardWord25, hardWord26, hardWord44, hardWord59]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hardCert161 : nopt 8 hardState161 = false := by decide +kernel
def hardState162 : List ℕ := [hardWord11, hardWord18, hardWord19, hardWord25, hardWord26, hardWord44, hardWord64]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hardCert162 : nopt 8 hardState162 = false := by decide +kernel
def hardState163 : List ℕ := [hardWord11, hardWord18, hardWord19, hardWord25, hardWord26, hardWord46]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hardCert163 : nopt 8 hardState163 = false := by decide +kernel
def hardState164 : List ℕ := [hardWord11, hardWord18, hardWord19, hardWord25, hardWord26, hardWord47]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hardCert164 : nopt 8 hardState164 = false := by decide +kernel
def hardState165 : List ℕ := [hardWord11, hardWord18, hardWord19, hardWord25, hardWord27, hardWord42, hardWord44]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hardCert165 : nopt 8 hardState165 = false := by decide +kernel
def hardState166 : List ℕ := [hardWord11, hardWord18, hardWord19, hardWord25, hardWord30, hardWord42, hardWord44]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hardCert166 : nopt 8 hardState166 = false := by decide +kernel
def hardState167 : List ℕ := [hardWord11, hardWord18, hardWord19, hardWord25, hardWord33, hardWord42, hardWord44]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hardCert167 : nopt 8 hardState167 = false := by decide +kernel
def hardState168 : List ℕ := [hardWord11, hardWord18, hardWord19, hardWord25, hardWord38, hardWord42, hardWord44]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hardCert168 : nopt 8 hardState168 = false := by decide +kernel
def hardState169 : List ℕ := [hardWord11, hardWord18, hardWord19, hardWord25, hardWord39, hardWord42, hardWord44]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hardCert169 : nopt 8 hardState169 = false := by decide +kernel
def hardState170 : List ℕ := [hardWord11, hardWord18, hardWord19, hardWord25, hardWord42, hardWord44, hardWord48]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hardCert170 : nopt 8 hardState170 = false := by decide +kernel
def hardState171 : List ℕ := [hardWord11, hardWord18, hardWord19, hardWord25, hardWord42, hardWord44, hardWord57]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hardCert171 : nopt 8 hardState171 = false := by decide +kernel
def hardState172 : List ℕ := [hardWord11, hardWord18, hardWord19, hardWord25, hardWord42, hardWord44, hardWord59]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hardCert172 : nopt 8 hardState172 = false := by decide +kernel
def hardState173 : List ℕ := [hardWord11, hardWord18, hardWord19, hardWord25, hardWord42, hardWord44, hardWord64]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hardCert173 : nopt 8 hardState173 = false := by decide +kernel
def hardState174 : List ℕ := [hardWord11, hardWord18, hardWord19, hardWord26, hardWord27, hardWord42, hardWord44]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hardCert174 : nopt 8 hardState174 = false := by decide +kernel
def hardState175 : List ℕ := [hardWord11, hardWord18, hardWord19, hardWord26, hardWord36, hardWord42, hardWord44]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hardCert175 : nopt 8 hardState175 = false := by decide +kernel
def hardState176 : List ℕ := [hardWord11, hardWord18, hardWord19, hardWord26, hardWord37, hardWord42, hardWord44]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hardCert176 : nopt 8 hardState176 = false := by decide +kernel
def hardState177 : List ℕ := [hardWord11, hardWord18, hardWord19, hardWord26, hardWord42, hardWord44, hardWord58]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hardCert177 : nopt 8 hardState177 = false := by decide +kernel
def hardState178 : List ℕ := [hardWord11, hardWord18, hardWord19, hardWord26, hardWord42, hardWord44, hardWord60]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hardCert178 : nopt 8 hardState178 = false := by decide +kernel
def hardState179 : List ℕ := [hardWord11, hardWord18, hardWord19, hardWord27, hardWord42, hardWord44]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hardCert179 : nopt 8 hardState179 = false := by decide +kernel
def hardState180 : List ℕ := [hardWord11, hardWord18, hardWord19, hardWord30, hardWord42, hardWord44]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hardCert180 : nopt 8 hardState180 = false := by decide +kernel
def hardState181 : List ℕ := [hardWord11, hardWord18, hardWord22, hardWord25, hardWord26, hardWord44]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hardCert181 : nopt 8 hardState181 = false := by decide +kernel
def hardState182 : List ℕ := [hardWord11, hardWord18, hardWord22, hardWord25, hardWord42, hardWord44]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hardCert182 : nopt 8 hardState182 = false := by decide +kernel
def hardState183 : List ℕ := [hardWord11, hardWord18, hardWord25, hardWord26, hardWord37, hardWord42, hardWord44]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hardCert183 : nopt 8 hardState183 = false := by decide +kernel
def hardState184 : List ℕ := [hardWord11, hardWord18, hardWord25, hardWord26, hardWord39, hardWord42, hardWord44]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hardCert184 : nopt 8 hardState184 = false := by decide +kernel
def hardState185 : List ℕ := [hardWord11, hardWord18, hardWord25, hardWord26, hardWord42, hardWord44, hardWord54]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hardCert185 : nopt 8 hardState185 = false := by decide +kernel
def hardState186 : List ℕ := [hardWord11, hardWord18, hardWord25, hardWord26, hardWord42, hardWord44, hardWord56]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hardCert186 : nopt 8 hardState186 = false := by decide +kernel
def hardState187 : List ℕ := [hardWord11, hardWord18, hardWord25, hardWord26, hardWord42, hardWord44, hardWord61]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hardCert187 : nopt 8 hardState187 = false := by decide +kernel
def hardState188 : List ℕ := [hardWord11, hardWord18, hardWord25, hardWord26, hardWord44, hardWord54]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hardCert188 : nopt 8 hardState188 = false := by decide +kernel
def hardState189 : List ℕ := [hardWord11, hardWord18, hardWord25, hardWord39, hardWord42, hardWord44]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hardCert189 : nopt 8 hardState189 = false := by decide +kernel
def hardState190 : List ℕ := [hardWord11, hardWord19, hardWord20, hardWord25, hardWord26, hardWord42, hardWord44]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hardCert190 : nopt 8 hardState190 = false := by decide +kernel
def hardState191 : List ℕ := [hardWord11, hardWord19, hardWord23, hardWord25, hardWord26, hardWord42, hardWord44]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hardCert191 : nopt 8 hardState191 = false := by decide +kernel
def hardState192 : List ℕ := [hardWord11, hardWord19, hardWord25, hardWord26, hardWord38, hardWord42, hardWord44]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hardCert192 : nopt 8 hardState192 = false := by decide +kernel
def hardState193 : List ℕ := [hardWord11, hardWord19, hardWord25, hardWord26, hardWord42, hardWord44, hardWord53]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hardCert193 : nopt 8 hardState193 = false := by decide +kernel
def hardState194 : List ℕ := [hardWord11, hardWord19, hardWord25, hardWord26, hardWord42, hardWord44, hardWord62]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hardCert194 : nopt 8 hardState194 = false := by decide +kernel
def hardState195 : List ℕ := [hardWord12, hardWord13, hardWord18, hardWord19, hardWord25, hardWord26, hardWord42, hardWord44]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hardCert195 : nopt 8 hardState195 = false := by decide +kernel
def hardState196 : List ℕ := [hardWord18, hardWord19, hardWord23, hardWord25, hardWord26, hardWord42, hardWord44]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hardCert196 : nopt 8 hardState196 = false := by decide +kernel
def hardState197 : List ℕ := [hardWord18, hardWord19, hardWord25, hardWord26, hardWord32, hardWord42, hardWord44]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hardCert197 : nopt 8 hardState197 = false := by decide +kernel
def hardState198 : List ℕ := [hardWord18, hardWord19, hardWord25, hardWord26, hardWord33, hardWord42, hardWord44]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hardCert198 : nopt 8 hardState198 = false := by decide +kernel
def hardState199 : List ℕ := [hardWord18, hardWord19, hardWord25, hardWord26, hardWord42, hardWord44, hardWord49]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hardCert199 : nopt 8 hardState199 = false := by decide +kernel
def hardState200 : List ℕ := [hardWord18, hardWord19, hardWord25, hardWord26, hardWord42, hardWord44, hardWord50]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hardCert200 : nopt 8 hardState200 = false := by decide +kernel
def hardState201 : List ℕ := [hardWord18, hardWord19, hardWord25, hardWord26, hardWord42, hardWord44, hardWord63]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hardCert201 : nopt 8 hardState201 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootCert0 : nopt 9 initial0 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootCert1 : nopt 9 initial1 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootCert2 : nopt 9 initial2 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootCert3 : nopt 9 initial3 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootCert4 : nopt 9 initial4 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootCert5 : nopt 9 initial5 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootCert6 : nopt 9 initial6 = false := by decide +kernel

def hardFront7 : List (List ℕ) := [hardState114, hardState135, hardState100, hardState139, hardState181, hardState86, hardState141, hardState13, hardState76, hardState58, hardState144, hardState164, hardState54, hardState157, hardState102, hardState116, hardState118, hardState120, hardState59, hardState121, hardState5, hardState98, hardState113, hardState77, hardState104, hardState60, hardState105, hardState108, hardState55, hardState106, hardState78, hardState88, hardState93, hardState61, hardState89, hardState52, hardState56, hardState90, hardState75, hardState57, hardState80, hardState162, hardState122, hardState107, hardState91, hardState79, hardState74, hardState53]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hardTransition7 : kidsL 8 initial7 = hardFront7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootCert7 : nopt 9 initial7 = false := by
  apply no_of_children 7 _ (by decide +kernel)
  rw [hardTransition7]
  simp [hardFront7, hardCert114, hardCert135, hardCert100, hardCert139, hardCert181, hardCert86, hardCert141, hardCert13, hardCert76, hardCert58, hardCert144, hardCert164, hardCert54, hardCert157, hardCert102, hardCert116, hardCert118, hardCert120, hardCert59, hardCert121, hardCert5, hardCert98, hardCert113, hardCert77, hardCert104, hardCert60, hardCert105, hardCert108, hardCert55, hardCert106, hardCert78, hardCert88, hardCert93, hardCert61, hardCert89, hardCert52, hardCert56, hardCert90, hardCert75, hardCert57, hardCert80, hardCert162, hardCert122, hardCert107, hardCert91, hardCert79, hardCert74, hardCert53]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootCert8 : nopt 9 initial8 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootCert9 : nopt 9 initial9 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootCert10 : nopt 9 initial10 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootCert11 : nopt 9 initial11 = false := by decide +kernel

def hardFront12 : List (List ℕ) := [hardState115, hardState136, hardState101, hardState140, hardState182, hardState87, hardState142, hardState180, hardState81, hardState166, hardState70, hardState170, hardState51, hardState66, hardState103, hardState117, hardState119, hardState3, hardState71, hardState123, hardState124, hardState99, hardState82, hardState72, hardState109, hardState112, hardState67, hardState110, hardState83, hardState92, hardState97, hardState73, hardState94, hardState64, hardState68, hardState95, hardState69, hardState85, hardState65, hardState173, hardState125, hardState111, hardState96, hardState84, hardState63, hardState62]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hardTransition12 : kidsL 8 initial12 = hardFront12 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootCert12 : nopt 9 initial12 = false := by
  apply no_of_children 7 _ (by decide +kernel)
  rw [hardTransition12]
  simp [hardFront12, hardCert115, hardCert136, hardCert101, hardCert140, hardCert182, hardCert87, hardCert142, hardCert180, hardCert81, hardCert166, hardCert70, hardCert170, hardCert51, hardCert66, hardCert103, hardCert117, hardCert119, hardCert3, hardCert71, hardCert123, hardCert124, hardCert99, hardCert82, hardCert72, hardCert109, hardCert112, hardCert67, hardCert110, hardCert83, hardCert92, hardCert97, hardCert73, hardCert94, hardCert64, hardCert68, hardCert95, hardCert69, hardCert85, hardCert65, hardCert173, hardCert125, hardCert111, hardCert96, hardCert84, hardCert63, hardCert62]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootCert13 : nopt 9 initial13 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootCert14 : nopt 9 initial14 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootCert15 : nopt 9 initial15 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootCert16 : nopt 9 initial16 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootCert17 : nopt 9 initial17 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootCert18 : nopt 9 initial18 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootCert19 : nopt 9 initial19 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootCert20 : nopt 9 initial20 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootCert21 : nopt 9 initial21 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootCert22 : nopt 9 initial22 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootCert23 : nopt 9 initial23 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootCert24 : nopt 9 initial24 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootCert25 : nopt 9 initial25 = false := by decide +kernel

def hardFront26 : List (List ℕ) := [hardState191, hardState196, hardState8, hardState7, hardState143, hardState197, hardState167, hardState198, hardState158, hardState199, hardState200, hardState137, hardState190, hardState138, hardState175, hardState168, hardState192, hardState159, hardState193, hardState153, hardState176, hardState183, hardState145, hardState189, hardState169, hardState184, hardState146, hardState188, hardState160, hardState185, hardState149, hardState154, hardState186, hardState150, hardState179, hardState165, hardState174, hardState12, hardState155, hardState178, hardState161, hardState172, hardState2, hardState163, hardState152, hardState156, hardState201, hardState194, hardState187, hardState151, hardState177, hardState171, hardState148, hardState147]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hardTransition26 : kidsL 8 initial26 = hardFront26 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootCert26 : nopt 9 initial26 = false := by
  apply no_of_children 7 _ (by decide +kernel)
  rw [hardTransition26]
  simp [hardFront26, hardCert191, hardCert196, hardCert8, hardCert7, hardCert143, hardCert197, hardCert167, hardCert198, hardCert158, hardCert199, hardCert200, hardCert137, hardCert190, hardCert138, hardCert175, hardCert168, hardCert192, hardCert159, hardCert193, hardCert153, hardCert176, hardCert183, hardCert145, hardCert189, hardCert169, hardCert184, hardCert146, hardCert188, hardCert160, hardCert185, hardCert149, hardCert154, hardCert186, hardCert150, hardCert179, hardCert165, hardCert174, hardCert12, hardCert155, hardCert178, hardCert161, hardCert172, hardCert2, hardCert163, hardCert152, hardCert156, hardCert201, hardCert194, hardCert187, hardCert151, hardCert177, hardCert171, hardCert148, hardCert147]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootCert27 : nopt 9 initial27 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootCert28 : nopt 9 initial28 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootCert29 : nopt 9 initial29 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootCert30 : nopt 9 initial30 = false := by decide +kernel

def hardFront31 : List (List ℕ) := [hardState195, hardState48, hardState126, hardState134, hardState41, hardState127, hardState4, hardState128, hardState133, hardState24, hardState129, hardState132, hardState16, hardState130, hardState131, hardState50, hardState40, hardState49, hardState6, hardState25, hardState18, hardState9, hardState42, hardState47, hardState26, hardState43, hardState46, hardState19, hardState44, hardState45, hardState39, hardState31, hardState38, hardState27, hardState20, hardState15, hardState32, hardState37, hardState28, hardState33, hardState36, hardState21, hardState34, hardState35, hardState30, hardState23, hardState29, hardState11, hardState10, hardState0, hardState1, hardState22, hardState14, hardState17]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hardTransition31 : kidsL 8 initial31 = hardFront31 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootCert31 : nopt 9 initial31 = false := by
  apply no_of_children 7 _ (by decide +kernel)
  rw [hardTransition31]
  simp [hardFront31, hardCert195, hardCert48, hardCert126, hardCert134, hardCert41, hardCert127, hardCert4, hardCert128, hardCert133, hardCert24, hardCert129, hardCert132, hardCert16, hardCert130, hardCert131, hardCert50, hardCert40, hardCert49, hardCert6, hardCert25, hardCert18, hardCert9, hardCert42, hardCert47, hardCert26, hardCert43, hardCert46, hardCert19, hardCert44, hardCert45, hardCert39, hardCert31, hardCert38, hardCert27, hardCert20, hardCert15, hardCert32, hardCert37, hardCert28, hardCert33, hardCert36, hardCert21, hardCert34, hardCert35, hardCert30, hardCert23, hardCert29, hardCert11, hardCert10, hardCert0, hardCert1, hardCert22, hardCert14, hardCert17]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootCert32 : nopt 9 initial32 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma roots_ok : ROOTS.all (fun l => !nopt 9 l) = true := by
  simp [h_initial, rootCert0, rootCert1, rootCert2, rootCert3, rootCert4, rootCert5, rootCert6, rootCert7, rootCert8, rootCert9, rootCert10, rootCert11, rootCert12, rootCert13, rootCert14, rootCert15, rootCert16, rootCert17, rootCert18, rootCert19, rootCert20, rootCert21, rootCert22, rootCert23, rootCert24, rootCert25, rootCert26, rootCert27, rootCert28, rootCert29, rootCert30, rootCert31, rootCert32]

lemma roots_no_live : ∀ l ∈ ROOTS, l.Nodup → ¬ live bopP uopP M60 9 l.toFinset := by
  intro l hl hnd hlive; have h1 := nopt_complete 9 l hnd hlive
  have h2 := List.all_eq_true.mp roots_ok l hl; rw [h1] at h2; exact Bool.noConfusion h2

theorem beh_rep (rows : List (Fin 5 × Fin 5)) (G : Fin 5 → Fin 5 → Bool)
    (C : Circuit) (hrep : PEqualNP.Represents.Represents G C) :
    beh (stepAll C.gates (rows.map oneRow)) C.output = enc (rows.map fun p => G p.1 p.2) := by
  rw [beh, stepAll_eq, List.map_map, List.map_map]
  apply congrArg enc
  apply List.map_congr_left
  intro p _
  exact hrep p.1 p.2

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 100000 in
theorem refute_core (C : Circuit) (hF : ∀ g ∈ C.gates, okGateN g) (hs : C.size ≤ 9)
    (hrep : PEqualNP.Represents.Represents (fun u v : Fin 5 => (11765793 : ℕ).testBit (5 * u.val + v.val)) C) : False := by
  have hinv : ∀ i, inAvail INP2P.toFinset (beh X2P i) := by
    intro i; by_cases h : i < 10
    · have hm := List.all_eq_true.mp hINP2P_cov i (List.mem_range.mpr h)
      simp only [Bool.or_eq_true, Nat.beq_eq, List.contains_iff_mem] at hm
      rcases hm with (h0 | h1) | hmem
      · exact Or.inl h0
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr (List.mem_toFinset.mpr hmem))
    · exact Or.inl (beh_beyond hX2P_wlen (Nat.le_of_not_lt h))
  have hfin : beh (stepAll C.gates X2P) C.output = M60 :=
    (beh_rep rows2P _ C hrep).trans hGOAL_eq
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
end PEqualNP.Outside.V_meta_123704__k10

namespace PEqualNP.Outside.V_meta_123704__k10

private def witness : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨.or, [6, 8]⟩, ⟨.and, [10, 4]⟩, ⟨.or, [6, 7]⟩, ⟨.and, [12, 3]⟩, ⟨.or, [11, 13]⟩, ⟨.or, [14, 5]⟩, ⟨.not, [2]⟩, ⟨.and, [15, 16]⟩, ⟨.and, [6, 2]⟩, ⟨.or, [17, 18]⟩], 19⟩

theorem proof :
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.FanInTwo C ∧
      PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧ C.size ≤ 10 ∧
      PEqualNP.Represents.Represents
        (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 11765793 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, by decide +kernel, by decide +kernel, by decide +kernel⟩
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.V_meta_123704__k10

theorem PEqualNP.Outside.V_meta_123704__k10 : ((∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 11765793 (5 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C →
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 11765793 (5 * i.val + j.val)) C →
  10 ≤ C.size)) := by
  refine ⟨PEqualNP.Outside.V_meta_123704__k10.proof, ?_⟩
  intro C hF _ hrep
  by_contra h
  have hs : C.size ≤ 9 := by omega
  exact PEqualNP.Outside.V_meta_123704__k10.refute_core C (fun g hg =>
    ⟨(hF g hg).1, (hF g hg).2, by simp [PEqualNP.Outside.V_meta_123704__k10.NT]⟩) hs hrep
