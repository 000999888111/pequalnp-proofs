import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_124086__k11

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

def P : ℕ := 126
def M60 : ℕ := 85070591730234615865843651857942052863
def P60 : ℕ := 85070591730234615865843651857942052864
def M2 : ℕ := 7237005577332262213973186563042994240829374041602535252466099000494570602495
def NGOAL : ℕ := 7237005577332262213973186563042994240744303449872300636600255348636628549632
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

inductive BT (α : Type) where
  | empty : BT α
  | leaf : α → BT α
  | node : ℕ → BT α → BT α → BT α

def btGet {α : Type} : BT α → ℕ → Option α
  | .empty, _ => none
  | .leaf a, 0 => some a
  | .leaf _, _ + 1 => none
  | .node m l r, n => Bool.rec (btGet r (Nat.sub n m)) (btGet l n) (Nat.blt n m)

def btToList {α : Type} : BT α → List α
  | .empty => []
  | .leaf a => [a]
  | .node _ l r => btToList l ++ btToList r

lemma btGet_mem {α : Type} : ∀ (t : BT α) (n : ℕ) (a : α), btGet t n = some a → a ∈ btToList t := by
  intro t; induction t with
  | empty => intro _ _ h; simp [btGet] at h
  | leaf x => intro n a h; cases n <;> simp [btGet, btToList] at h ⊢; exact h.symm
  | node m l r ihl ihr =>
    intro n a h
    change Bool.rec (motive := fun _ => Option α) (btGet r (Nat.sub n m)) (btGet l n) (Nat.blt n m) = some a at h
    rw [brec] at h; split at h
    · exact List.mem_append_left _ (ihl _ _ h)
    · exact List.mem_append_right _ (ihr _ _ h)

def covWits (Auts : List (List ℕ × List ℕ)) (T : BT (List ℕ)) :
    List (List ℕ) → List (ℕ × ℕ) → Bool
  | [], [] => true
  | c :: cs, (wi, ri) :: ws =>
      match btGet T ri with
      | some rep =>
          (if c == rep then true else
            match Auts[wi]? with
            | some pp => sortL (c.map (applyPerm pp.1)) == rep
            | none => false) && covWits Auts T cs ws
      | none => false
  | _, _ => false

lemma covWits_mem {Auts : List (List ℕ × List ℕ)} {T : BT (List ℕ)} :
    ∀ {L : List (List ℕ)} {W : List (ℕ × ℕ)}, covWits Auts T L W = true →
      ∀ c ∈ L, c ∈ btToList T ∨ ∃ pp ∈ Auts, sortL (c.map (applyPerm pp.1)) ∈ btToList T := by
  intro L; induction L with
  | nil => intro _ _ c hc; simp at hc
  | cons x xs ih =>
    intro W h c hc
    cases W with
    | nil => simp [covWits] at h
    | cons wr ws =>
      rcases wr with ⟨wi, ri⟩
      unfold covWits at h
      cases hrep : btGet T ri with
      | none => simp [hrep] at h
      | some rep =>
        simp only [hrep, Bool.and_eq_true] at h
        rcases List.mem_cons.mp hc with rfl | hc'
        · have hrm : rep ∈ btToList T := btGet_mem T ri rep hrep
          by_cases heq : (c == rep) = true
          · left; exact (beq_iff_eq.mp heq) ▸ hrm
          · have h1 := h.1
            have hneq : (c == rep) = false := Bool.eq_false_iff.mpr heq
            simp only [hneq, Bool.false_eq_true, ↓reduceIte] at h1
            cases hget : Auts[wi]? with
            | none => simp [hget] at h1
            | some pp =>
              simp only [hget] at h1
              right; exact ⟨pp, List.mem_of_getElem? hget, (beq_iff_eq.mp h1) ▸ hrm⟩
        · exact ih h.2 c hc'

lemma aut_step_no_live {k : ℕ} {L : List (List ℕ)} {T : BT (List ℕ)} {Auts : List (List ℕ × List ℕ)} {W : List (ℕ × ℕ)}
    (hng : L.all (fun ws => !(ws == [M60])) = true)
    (hAuts : Auts.all okPermPair = true)
    (hBnd : (expand (k + 1) L).all (fun c => c.all (fun x => Nat.ble x M2)) = true)
    (hCov : covWits Auts T (expand (k + 1) L) W = true)
    (hReps : ∀ r ∈ btToList T, r.Nodup → ¬ live bopP uopP M60 (k + 1) r.toFinset) :
    ∀ ws ∈ L, ws.Nodup → ¬ live bopP uopP M60 (k + 2) ws.toFinset := by
  intro ws hws hn hlive
  have hne : ws ≠ [M60] := by
    intro he; have := List.all_eq_true.mp hng ws hws; simp [he] at this
  obtain ⟨c, hc, hnc, hlc⟩ := step_kidsL hn hlive hne
  have hce : c ∈ expand (k + 1) L := List.mem_flatMap.mpr ⟨ws, hws, hc⟩
  rcases covWits_mem hCov c hce with hcmem | ⟨pp, hpp, hr_mem⟩
  · exact hReps c hcmem hnc hlc
  · have hcbd : ∀ x ∈ c, x ≤ M2 := by
      intro x hx; have := List.all_eq_true.mp (List.all_eq_true.mp hBnd c hce) x hx
      exact Nat.ble_eq.mp this
    have hpok : okPermPair pp = true := List.all_eq_true.mp hAuts pp hpp
    let r := sortL (c.map (applyPerm pp.1))
    have hr_nd : r.Nodup := sortL_nodup (map_applyPerm_nodup hpok hnc hcbd)
    have hr_fs : r.toFinset = c.toFinset.image (applyPerm pp.1) := by
      ext u; simp [r, sortL_toFinset]
    have hr_live : live bopP uopP M60 (k + 1) r.toFinset := by
      rw [hr_fs]; exact live_applyPerm hpok (k + 1) c.toFinset (fun x hx => hcbd x (List.mem_toFinset.mp hx)) hlc
    exact hReps r hr_mem hr_nd hr_live

def rows2P : List (Fin 5 × Fin 5) := [(0,1),(4,0),(0,0),(0,0),(0,0),(1,0),(2,0),(3,0),(1,1),(2,1),(3,1),(4,2),(4,3),(4,4),(1,2),(1,3),(2,2),(2,4),(3,3),(3,4),(0,1),(0,1),(0,1),(1,1),(2,1),(3,1),(4,2),(4,3),(4,4),(4,2),(4,3),(4,4),(1,2),(1,3),(2,2),(2,4),(3,3),(3,4),(1,2),(1,3),(2,2),(2,4),(3,3),(3,4),(0,0),(0,0),(0,0),(0,0),(0,1),(0,1),(0,1),(1,0),(2,0),(3,0),(1,0),(2,0),(3,0),(1,1),(2,1),(3,1),(4,0),(4,0),(4,0),(4,0),(4,0),(4,0),(1,0),(1,0),(2,0),(2,0),(3,0),(3,0),(1,0),(1,0),(2,0),(2,0),(3,0),(3,0),(1,1),(1,1),(2,1),(2,1),(3,1),(3,1),(1,1),(1,1),(2,1),(2,1),(3,1),(3,1),(1,2),(1,3),(2,2),(2,4),(3,3),(3,4),(1,2),(1,3),(2,2),(2,4),(3,3),(3,4),(1,2),(1,3),(2,2),(2,4),(3,3),(3,4),(1,2),(1,3),(2,2),(2,4),(3,3),(3,4),(4,2),(4,2),(4,3),(4,3),(4,4),(4,4),(4,2),(4,2),(4,3),(4,3),(4,4),(4,4),(4,1),(4,1),(0,2),(0,3),(0,4),(1,4),(2,3),(3,2),(1,4),(2,3),(3,2),(0,2),(0,3),(0,4),(0,2),(0,3),(0,2),(0,4),(0,3),(0,4),(0,2),(0,3),(0,4),(4,1),(4,1),(4,1),(3,2),(2,3),(1,4),(4,1),(4,1),(4,1),(1,4),(1,4),(2,3),(2,3),(3,2),(3,2),(3,2),(2,3),(3,2),(1,4),(2,3),(1,4),(4,1),(1,4),(2,3),(3,2),(1,4),(2,3),(3,2),(0,4),(0,3),(0,2),(4,1),(4,1),(4,1),(0,4),(0,3),(0,2),(0,2),(0,3),(0,4),(1,4),(2,3),(3,2),(0,2),(0,3),(0,2),(0,4),(0,3),(0,4),(2,3),(3,2),(1,4),(3,2),(1,4),(2,3),(0,2),(0,3),(0,2),(0,4),(0,3),(0,4),(2,3),(3,2),(1,4),(3,2),(1,4),(2,3),(0,3),(0,2),(0,4),(0,2),(0,4),(0,3),(0,4),(0,4),(0,3),(0,3),(0,2),(0,2),(2,3),(3,2),(1,4),(3,2),(1,4),(2,3),(4,1),(4,1),(4,1),(4,1),(4,1),(4,1),(0,3),(0,4),(0,2),(0,4),(0,2),(0,3),(1,4),(2,3),(1,4),(3,2),(2,3),(3,2)]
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

def INP2P : List ℕ := [0x3ffff1f8f000000000fe,0xfc00000000000070040038e00000c000000003ffc0000e07000003f00701,0xfc00000000000070040038e00000fffc000000000003f0000000fc003802,0x3f000fff03f03f1f8e0000001ffe0700000000000000000007f0000070001d,0x14001400050050020004a80c4000048000030c30c30c30c024800c30080c120,0x14a0140d452852830824a80c412884c30c28a28a000000000000a28900a2000,0x48002100084084040009123020000900000c30c30c30c300490030c01030240,0x4a102132185285249049123020924920c312492480000000000049248049000,0xa0000a0002802808001205c0100012000030c30c30c30c009200c30020c0480,0xa1400ac0a2852858609205c01045321030c5145140000000000014524014800]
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
lemma hGOAL_eq : enc (rows2P.map (fun p => (31317475 : ℕ).testBit (5 * p.1.val + p.2.val))) = M60 := by decide +kernel

def w0 : ℕ := 0x7000000700001
def w1 : ℕ := 0x3f000000000000002
def w2 : ℕ := 0x3ffff1f8f000000000fe
def w3 : ℕ := 0xfc00000000000070040038e00000c0000000000000000000000000000000
def w4 : ℕ := 0xfc00000000000070040038e00000c000000003ffc0000e07000003f00701
def w5 : ℕ := 0xfc00000000000070040038e00000c000000003fffffffffff00003f007ff
def w6 : ℕ := 0xfc00000000000070040038e00000fffc000000000003f0000000fc003802
def w7 : ℕ := 0xfc00000000000070040038e00000fffc000000003ffff1f8f000fc0038fe
def w8 : ℕ := 0xfc00000000000070040038e00000fffc000003ffc003fe070000fff03f03
def w9 : ℕ := 0x3f000fff03f03f1f8e0000001ffe0700000000000000000007f0000070001d
def w10 : ℕ := 0x3f000fff03f03f1f8e0000001ffe070000000000003ffff1fff000007000ff
def w11 : ℕ := 0x3ffc0fff03f03f1ffe040038fffe07c000000003ffc0000e07f00003f0071d
def w12 : ℕ := 0x3ffc0fff03f03f1ffe040038fffe07fffc000000000003f007f000fc70381f
def w13 : ℕ := 0x14001400050050020004a80c400004800000000000000000000000000000000
def w14 : ℕ := 0x14001400050050020004a80c4000048000030c30c30c30c024800c30080c120
def w15 : ℕ := 0x14001400050050020004a80c4000048000030c30c30fffff3f8f0c30080c1fe
def w16 : ℕ := 0x140fd400050050020704e80fce00048c00030c30fffc30c0e4f00c303f0c721
def w17 : ℕ := 0x140fd400050050020704e80fce00048fffc30c30c30c30ff24800c3fc80f922
def w18 : ℕ := 0x14a0140d452852830824a80c412884c30c28a28a000000000000a28900a2000
def w19 : ℕ := 0x14a0140d452852830824a80c412884c30c28a28a0003ffff1f8fa28900a20fe
def w20 : ℕ := 0x14afd40d452852830f24e80fcf2884cf0c28a28a3ffc0000e070a2893fa2701
def w21 : ℕ := 0x14afd40d452852830f24e80fcf2884cfffe8a28a0000003f0000a28fc0a3802
def w22 : ℕ := 0x17f014fff53f53f3f8e4a80c41ffe4f000030c30c30c30c024ff0c300f0c13d
def w23 : ℕ := 0x17f014fff53f53f3f8e4a80c41ffe4f30c28a28a00000000007fa28907a201d
def w24 : ℕ := 0x48002100084084040009123020000900000c30c30c30c300490030c01030240
def w25 : ℕ := 0x48002100084084040009123020000900000c30c30c33ffff5f8f30c010302fe
def w26 : ℕ := 0x480fe1000840840407095233ae00090c000c30c33ffcc300e97030c03f30741
def w27 : ℕ := 0x480fe1000840840407095233ae00090fffcc30c30c30c33f490030cfd033a42
def w28 : ℕ := 0x4a102132185285249049123020924920c312492480000000000049248049000
def w29 : ℕ := 0x4a102132185285249049123020924920c31249248003ffff1f8f492480490fe
def w30 : ℕ := 0x4a1fe1321852852497495233ae92492cc3124924bffc0000e0704924bf49701
def w31 : ℕ := 0x4a1fe1321852852497495233ae92492fffd249248000003f0000492fc04b802
def w32 : ℕ := 0x4bf021fff87f87f5f8e9123021ffe970000c30c30c30c300497f30c0173025d
def w33 : ℕ := 0x4bf021fff87f87f5f8e9123021ffe970c312492480000000007f4924874901d
def w34 : ℕ := 0x5c0035000d40d406000dba3c60000d80000f3cf3cf3cf3c06d803cf0183c360
def w35 : ℕ := 0x5ca0350d4d68d687082dba3c61288dc30c2cb2cb0c30c3004900b2c910b2240
def w36 : ℕ := 0x5e1035321d52d526904dba3c60924da0c3134d34c30c30c024804d34884d120
def w37 : ℕ := 0x5eb0353f5d7ad7a7986dba3c61bacde3cf3aebae800000000000ebad80eb000
def w38 : ℕ := 0x5ebff53f5d7ad7a79f6dfa3fefbacdefcf3aebaebfffffffffffebadbfeb7ff
def w39 : ℕ := 0x5ffff5fffd7fd7f7ffedfa3fefffedffffcf3cf3cf3cf3ff6dff3cffdf3fb7f
def w40 : ℕ := 0xa0000a0002802808001205c0100012000030c30c30c30c009200c30020c0480
def w41 : ℕ := 0xa0000a0002802808001205c0100012000030c30c30c3ffff9f8fc30020c04fe
def w42 : ℕ := 0xa00fca0002802808071245c39e00120c0030c30c3fff0c00f270c3003fc0781
def w43 : ℕ := 0xa00fca0002802808071245c39e00120ffff0c30c30c30c3f9200c30fe0c3c82
def w44 : ℕ := 0xa1400ac0a2852858609205c01045321030c5145140000000000014524014800
def w45 : ℕ := 0xa1400ac0a2852858609205c01045321030c514514003ffff1f8f145240148fe
def w46 : ℕ := 0xa1400ac0a2852858609205c01045321030f5d75d70c30c009200d75260d4c80
def w47 : ℕ := 0xa14fcac0a2852858679245c39e45321c30c514517ffc0000e07014527f14f01
def w48 : ℕ := 0xa14fcac0a2852858679245c39e45321fffc514514000003f0000145fc017802
def w49 : ℕ := 0xa3f00afff2bf2bf9f8f205c011fff2700030c30c30c30c00927fc30027c049d
def w50 : ℕ := 0xa3f00afff2bf2bf9f8f205c011fff27030c5145140000000007f1452471481d
def w51 : ℕ := 0xb4001e000780780a0016adcc500016800033cf3cf3cf3cc0b680cf3028cc5a0
def w52 : ℕ := 0xb4a01e0d47a87a8b0836adcc512896c30c38e38e30c30c009200e38920e2480
def w53 : ℕ := 0xb5401ec0a785785a6096adcc5045369030c71c71c30c30c024801c72481c920
def w54 : ℕ := 0xb5e01ecde7ad7adb68b6adcc516db6d33cedb6db400000000000b6db40b6800
def w55 : ℕ := 0xb5efdecde7ad7adb6fb6edcfdf6db6df3cedb6db7fffffffffffb6db7fb6fff
def w56 : ℕ := 0xb7ffdefff7bf7bfbfff6edcfdffff6fffff3cf3cf3cf3cffb6ffcf3fefcfdbf
def w57 : ℕ := 0xe8002b000ac0ac0c001b17f030001b00003cf3cf3cf3cf00db00f3c030f06c0
def w58 : ℕ := 0xea102b321ad2ad2c905b17f030925b20c332cb2cb0c30c009200cb24a0c9480
def w59 : ℕ := 0xeb502bf2bad7ad7cf0db17f030d77b30f3d75d75c000000000005d76c05d800
def w60 : ℕ := 0xfc0fff000fc0fc0e071ffffffe001f8fffffffffffffffffff80fffff8fffe2
def w61 : ℕ := 0xfff03ffffffffffff8ffbffc71fffff0003fffffffffffc0fffffff03ffc7fd
def w62 : ℕ := 0xfff03ffffffffffff8ffbffc71fffff3ffffffffc003ffff1f8fffffc0ff8fe
def w63 : ℕ := 0xfffffffffffffffffffffffffffffffffffffffffffc0000e070fffffffff01
def AUTS : List (List ℕ × List ℕ) := [([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95,96,97,98,99,100,101,102,103,104,105,106,107,108,109,110,111,112,113,114,115,116,117,118,119,120,121,122,123,124,125],[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95,96,97,98,99,100,101,102,103,104,105,106,107,108,109,110,111,112,113,114,115,116,117,118,119,120,121,122,123,124,125]),([0,1,2,4,3,6,5,7,9,8,10,11,13,12,16,17,14,15,19,18,20,22,21,24,23,25,26,28,27,29,31,30,34,35,32,33,37,36,40,41,38,39,43,42,44,46,45,47,49,48,50,52,51,53,55,54,56,58,57,59,60,62,61,64,63,65,68,69,66,67,71,70,74,75,72,73,77,76,80,81,78,79,83,82,86,87,84,85,89,88,92,93,90,91,95,94,98,99,96,97,101,100,104,105,102,103,107,106,110,111,108,109,113,112,115,114,118,119,116,117,121,120,124,125,122,123],[0,1,2,4,3,6,5,7,9,8,10,11,13,12,16,17,14,15,19,18,20,22,21,24,23,25,26,28,27,29,31,30,34,35,32,33,37,36,40,41,38,39,43,42,44,46,45,47,49,48,50,52,51,53,55,54,56,58,57,59,60,62,61,64,63,65,68,69,66,67,71,70,74,75,72,73,77,76,80,81,78,79,83,82,86,87,84,85,89,88,92,93,90,91,95,94,98,99,96,97,101,100,104,105,102,103,107,106,110,111,108,109,113,112,115,114,118,119,116,117,121,120,124,125,122,123]),([0,1,3,2,4,5,7,6,8,10,9,12,11,13,15,14,18,19,16,17,21,20,22,23,25,24,27,26,28,30,29,31,33,32,36,37,34,35,39,38,42,43,40,41,44,45,47,46,48,50,49,51,53,52,54,56,55,57,59,58,61,60,62,63,65,64,67,66,70,71,68,69,73,72,76,77,74,75,79,78,82,83,80,81,85,84,88,89,86,87,91,90,94,95,92,93,97,96,100,101,98,99,103,102,106,107,104,105,109,108,112,113,110,111,116,117,114,115,119,118,122,123,120,121,125,124],[0,1,3,2,4,5,7,6,8,10,9,12,11,13,15,14,18,19,16,17,21,20,22,23,25,24,27,26,28,30,29,31,33,32,36,37,34,35,39,38,42,43,40,41,44,45,47,46,48,50,49,51,53,52,54,56,55,57,59,58,61,60,62,63,65,64,67,66,70,71,68,69,73,72,76,77,74,75,79,78,82,83,80,81,85,84,88,89,86,87,91,90,94,95,92,93,97,96,100,101,98,99,103,102,106,107,104,105,109,108,112,113,110,111,116,117,114,115,119,118,122,123,120,121,125,124]),([0,1,3,4,2,7,5,6,10,8,9,12,13,11,18,19,15,14,17,16,21,22,20,25,23,24,27,28,26,30,31,29,36,37,33,32,35,34,42,43,39,38,41,40,44,47,45,46,50,48,49,53,51,52,56,54,55,59,57,58,61,62,60,65,63,64,70,71,67,66,69,68,76,77,73,72,75,74,82,83,79,78,81,80,88,89,85,84,87,86,94,95,91,90,93,92,100,101,97,96,99,98,106,107,103,102,105,104,112,113,109,108,111,110,117,116,119,118,114,115,123,122,125,124,120,121],[0,1,4,2,3,6,7,5,9,10,8,13,11,12,17,16,19,18,14,15,22,20,21,24,25,23,28,26,27,31,29,30,35,34,37,36,32,33,41,40,43,42,38,39,44,46,47,45,49,50,48,52,53,51,55,56,54,58,59,57,62,60,61,64,65,63,69,68,71,70,66,67,75,74,77,76,72,73,81,80,83,82,78,79,87,86,89,88,84,85,93,92,95,94,90,91,99,98,101,100,96,97,105,104,107,106,102,103,111,110,113,112,108,109,118,119,115,114,117,116,124,125,121,120,123,122]),([0,1,4,3,2,7,6,5,10,9,8,13,12,11,19,18,17,16,15,14,22,21,20,25,24,23,28,27,26,31,30,29,37,36,35,34,33,32,43,42,41,40,39,38,44,47,46,45,50,49,48,53,52,51,56,55,54,59,58,57,62,61,60,65,64,63,71,70,69,68,67,66,77,76,75,74,73,72,83,82,81,80,79,78,89,88,87,86,85,84,95,94,93,92,91,90,101,100,99,98,97,96,107,106,105,104,103,102,113,112,111,110,109,108,119,118,117,116,115,114,125,124,123,122,121,120],[0,1,4,3,2,7,6,5,10,9,8,13,12,11,19,18,17,16,15,14,22,21,20,25,24,23,28,27,26,31,30,29,37,36,35,34,33,32,43,42,41,40,39,38,44,47,46,45,50,49,48,53,52,51,56,55,54,59,58,57,62,61,60,65,64,63,71,70,69,68,67,66,77,76,75,74,73,72,83,82,81,80,79,78,89,88,87,86,85,84,95,94,93,92,91,90,101,100,99,98,97,96,107,106,105,104,103,102,113,112,111,110,109,108,119,118,117,116,115,114,125,124,123,122,121,120]),([0,1,4,2,3,6,7,5,9,10,8,13,11,12,17,16,19,18,14,15,22,20,21,24,25,23,28,26,27,31,29,30,35,34,37,36,32,33,41,40,43,42,38,39,44,46,47,45,49,50,48,52,53,51,55,56,54,58,59,57,62,60,61,64,65,63,69,68,71,70,66,67,75,74,77,76,72,73,81,80,83,82,78,79,87,86,89,88,84,85,93,92,95,94,90,91,99,98,101,100,96,97,105,104,107,106,102,103,111,110,113,112,108,109,118,119,115,114,117,116,124,125,121,120,123,122],[0,1,3,4,2,7,5,6,10,8,9,12,13,11,18,19,15,14,17,16,21,22,20,25,23,24,27,28,26,30,31,29,36,37,33,32,35,34,42,43,39,38,41,40,44,47,45,46,50,48,49,53,51,52,56,54,55,59,57,58,61,62,60,65,63,64,70,71,67,66,69,68,76,77,73,72,75,74,82,83,79,78,81,80,88,89,85,84,87,86,94,95,91,90,93,92,100,101,97,96,99,98,106,107,103,102,105,104,112,113,109,108,111,110,117,116,119,118,114,115,123,122,125,124,120,121])]
set_option maxRecDepth 100000 in noncomputable def hAUTS_w : {_u : Unit // AUTS.all okPermPair = true} := ⟨(), by decide +kernel⟩
lemma hAUTS : AUTS.all okPermPair = true := hAUTS_w.2
lemma ng0 : ROOTS.all (fun ws => !(ws == [M60])) = true := by decide +kernel
def R1_bt : BT (List ℕ) := BT.node 191 (BT.node 95 (BT.node 47 (BT.node 23 (BT.node 11 (BT.node 5 (BT.node 2 (BT.node 1 (BT.leaf [w2,w5,w6,w9,w14,w18,w24,w28]) (BT.leaf [w4,w5,w6,w9,w14,w18,w24,w28])) (BT.node 1 (BT.leaf [w4,w7,w9,w14,w18,w24,w28]) (BT.node 1 (BT.leaf [w2,w4,w7,w9,w14,w18,w24,w28]) (BT.leaf [w4,w6,w7,w9,w14,w18,w24,w28])))) (BT.node 3 (BT.node 1 (BT.leaf [w2,w4,w6,w10,w14,w18,w24,w28]) (BT.node 1 (BT.leaf [w4,w6,w9,w14,w18,w25,w28]) (BT.leaf [w2,w4,w6,w9,w14,w18,w25,w28]))) (BT.node 1 (BT.leaf [w4,w6,w9,w14,w15,w18,w24,w28]) (BT.node 1 (BT.leaf [w2,w4,w6,w9,w14,w18,w24,w29]) (BT.leaf [w4,w6,w9,w14,w18,w19,w24,w28]))))) (BT.node 6 (BT.node 3 (BT.node 1 (BT.leaf [w2,w4,w6,w11,w14,w18,w24,w28]) (BT.node 1 (BT.leaf [w2,w6,w9,w14,w18,w26,w28]) (BT.leaf [w2,w4,w6,w9,w14,w18,w26,w28]))) (BT.node 1 (BT.leaf [w2,w6,w9,w14,w16,w18,w24,w28]) (BT.node 1 (BT.leaf [w2,w4,w6,w9,w14,w18,w24,w30]) (BT.leaf [w2,w6,w9,w14,w18,w20,w24,w28])))) (BT.node 3 (BT.node 1 (BT.leaf [w2,w4,w6,w12,w14,w18,w24,w28]) (BT.node 1 (BT.leaf [w2,w4,w9,w12,w14,w18,w24,w28]) (BT.leaf [w2,w4,w6,w9,w14,w18,w27,w28]))) (BT.node 1 (BT.leaf [w2,w4,w9,w14,w17,w18,w24,w28]) (BT.node 1 (BT.leaf [w2,w4,w9,w14,w18,w24,w31]) (BT.leaf [w2,w4,w6,w9,w14,w18,w24,w31])))))) (BT.node 12 (BT.node 6 (BT.node 3 (BT.node 1 (BT.leaf [w2,w4,w9,w14,w18,w21,w24,w28]) (BT.node 1 (BT.leaf [w2,w4,w6,w9,w14,w18,w28,w32]) (BT.leaf [w2,w4,w6,w14,w18,w22,w24,w28]))) (BT.node 1 (BT.leaf [w2,w4,w6,w9,w14,w18,w24,w33]) (BT.node 1 (BT.leaf [w2,w4,w6,w9,w14,w18,w28,w34]) (BT.leaf [w2,w4,w6,w9,w14,w28,w35])))) (BT.node 3 (BT.node 1 (BT.leaf [w2,w4,w6,w9,w14,w18,w24,w36]) (BT.node 1 (BT.leaf [w2,w4,w6,w9,w14,w18,w28,w35]) (BT.leaf [w2,w4,w6,w9,w14,w18,w24,w37]))) (BT.node 1 (BT.leaf [w4,w6,w9,w14,w18,w24,w28,w63]) (BT.node 1 (BT.leaf [w2,w6,w9,w14,w18,w24,w28,w62]) (BT.leaf [w2,w4,w9,w14,w18,w24,w28,w61]))))) (BT.node 6 (BT.node 3 (BT.node 1 (BT.leaf [w2,w4,w6,w14,w18,w24,w28,w60]) (BT.node 1 (BT.leaf [w2,w4,w6,w9,w14,w18,w28,w56]) (BT.leaf [w2,w4,w6,w9,w14,w18,w24,w55]))) (BT.node 1 (BT.leaf [w2,w5,w6,w9,w14,w18,w24,w44]) (BT.node 1 (BT.leaf [w4,w5,w6,w9,w14,w18,w24,w44]) (BT.leaf [w4,w7,w9,w14,w18,w24,w44])))) (BT.node 3 (BT.node 1 (BT.leaf [w2,w4,w7,w9,w14,w18,w24,w44]) (BT.node 1 (BT.leaf [w4,w6,w7,w9,w14,w18,w24,w44]) (BT.leaf [w2,w4,w6,w10,w14,w18,w24,w44]))) (BT.node 1 (BT.leaf [w4,w6,w9,w14,w25,w28,w44]) (BT.node 1 (BT.leaf [w2,w4,w6,w9,w14,w25,w28,w44]) (BT.leaf [w4,w6,w9,w14,w15,w18,w24,w44]))))))) (BT.node 24 (BT.node 12 (BT.node 6 (BT.node 3 (BT.node 1 (BT.leaf [w2,w4,w6,w9,w14,w19,w24,w44]) (BT.node 1 (BT.leaf [w4,w6,w9,w14,w18,w19,w24,w44]) (BT.leaf [w2,w4,w6,w9,w14,w18,w24,w45]))) (BT.node 1 (BT.leaf [w4,w6,w9,w14,w18,w24,w44,w45]) (BT.node 1 (BT.leaf [w2,w4,w6,w9,w14,w18,w25,w44]) (BT.leaf [w2,w4,w6,w11,w14,w18,w24,w44])))) (BT.node 3 (BT.node 1 (BT.leaf [w2,w6,w9,w14,w26,w28,w44]) (BT.node 1 (BT.leaf [w2,w4,w6,w9,w14,w26,w28,w44]) (BT.leaf [w2,w6,w9,w14,w16,w18,w24,w44]))) (BT.node 1 (BT.leaf [w2,w4,w6,w9,w14,w20,w24,w44]) (BT.node 1 (BT.leaf [w2,w6,w9,w14,w18,w20,w24,w44]) (BT.leaf [w2,w4,w6,w9,w14,w18,w24,w47]))))) (BT.node 6 (BT.node 3 (BT.node 1 (BT.leaf [w2,w6,w9,w14,w18,w24,w44,w47]) (BT.node 1 (BT.leaf [w2,w4,w6,w9,w14,w18,w26,w44]) (BT.leaf [w2,w4,w6,w12,w14,w18,w24,w44]))) (BT.node 1 (BT.leaf [w2,w4,w9,w12,w14,w18,w24,w44]) (BT.node 1 (BT.leaf [w2,w4,w6,w9,w14,w27,w28,w44]) (BT.leaf [w2,w4,w9,w14,w17,w18,w24,w44])))) (BT.node 3 (BT.node 1 (BT.leaf [w2,w4,w9,w14,w21,w24,w44]) (BT.node 1 (BT.leaf [w2,w4,w6,w9,w14,w21,w24,w44]) (BT.leaf [w2,w4,w9,w14,w18,w21,w24,w44]))) (BT.node 1 (BT.leaf [w2,w4,w6,w9,w14,w18,w24,w48]) (BT.node 1 (BT.leaf [w2,w4,w6,w9,w14,w18,w27,w44]) (BT.leaf [w2,w4,w9,w14,w17,w24,w28,w44])))))) (BT.node 12 (BT.node 6 (BT.node 3 (BT.node 1 (BT.leaf [w2,w4,w6,w9,w14,w28,w32,w44]) (BT.node 1 (BT.leaf [w2,w4,w6,w14,w18,w22,w24,w44]) (BT.leaf [w2,w4,w6,w9,w14,w23,w24,w44]))) (BT.node 1 (BT.leaf [w2,w4,w6,w14,w18,w24,w50]) (BT.node 1 (BT.leaf [w2,w4,w6,w9,w14,w18,w24,w50]) (BT.leaf [w2,w4,w6,w14,w18,w24,w44,w50])))) (BT.node 3 (BT.node 1 (BT.leaf [w2,w4,w6,w9,w14,w18,w28,w49]) (BT.node 1 (BT.leaf [w2,w4,w6,w14,w18,w24,w32,w44]) (BT.leaf [w2,w4,w6,w9,w14,w18,w24,w53]))) (BT.node 1 (BT.leaf [w2,w4,w6,w9,w14,w18,w28,w51]) (BT.node 1 (BT.leaf [w2,w4,w6,w9,w14,w28,w34,w44]) (BT.leaf [w2,w4,w6,w9,w14,w18,w24,w54]))))) (BT.node 6 (BT.node 3 (BT.node 1 (BT.leaf [w2,w4,w6,w9,w14,w24,w44,w54]) (BT.node 1 (BT.leaf [w2,w4,w6,w9,w14,w18,w28,w52]) (BT.leaf [w4,w6,w9,w14,w18,w24,w44,w63]))) (BT.node 1 (BT.leaf [w2,w6,w9,w14,w18,w24,w44,w62]) (BT.node 1 (BT.leaf [w2,w4,w9,w14,w18,w24,w44,w61]) (BT.leaf [w2,w4,w6,w14,w18,w24,w44,w60])))) (BT.node 3 (BT.node 1 (BT.leaf [w2,w4,w6,w9,w14,w28,w39,w44]) (BT.node 1 (BT.leaf [w2,w4,w6,w9,w14,w24,w44,w55]) (BT.leaf [w2,w4,w6,w9,w14,w18,w24,w38]))) (BT.node 1 (BT.leaf [w2,w4,w6,w9,w14,w18,w28,w39]) (BT.node 1 (BT.leaf [w2,w5,w6,w14,w18,w24,w28,w40]) (BT.leaf [w4,w5,w6,w14,w18,w24,w28,w40])))))))) (BT.node 48 (BT.node 24 (BT.node 12 (BT.node 6 (BT.node 3 (BT.node 1 (BT.leaf [w4,w7,w14,w18,w24,w28,w40]) (BT.node 1 (BT.leaf [w2,w4,w7,w14,w18,w24,w28,w40]) (BT.leaf [w4,w6,w7,w14,w18,w24,w28,w40]))) (BT.node 1 (BT.leaf [w4,w6,w14,w18,w24,w41,w44]) (BT.node 1 (BT.leaf [w2,w4,w6,w14,w18,w24,w41,w44]) (BT.leaf [w4,w6,w14,w15,w18,w24,w28,w40])))) (BT.node 3 (BT.node 1 (BT.leaf [w2,w4,w6,w14,w18,w24,w29,w40]) (BT.node 1 (BT.leaf [w4,w6,w14,w18,w19,w24,w28,w40]) (BT.leaf [w2,w4,w6,w14,w18,w24,w28,w41]))) (BT.node 1 (BT.leaf [w2,w6,w14,w18,w24,w42,w44]) (BT.node 1 (BT.leaf [w2,w4,w6,w14,w18,w24,w42,w44]) (BT.leaf [w2,w6,w14,w16,w18,w24,w28,w40]))))) (BT.node 6 (BT.node 3 (BT.node 1 (BT.leaf [w2,w4,w6,w14,w18,w24,w30,w40]) (BT.node 1 (BT.leaf [w2,w6,w14,w18,w20,w24,w28,w40]) (BT.leaf [w2,w4,w6,w14,w18,w24,w28,w42]))) (BT.node 1 (BT.leaf [w2,w4,w6,w14,w18,w24,w43,w44]) (BT.node 1 (BT.leaf [w2,w4,w14,w17,w18,w24,w28,w40]) (BT.leaf [w2,w4,w6,w14,w18,w24,w31,w40])))) (BT.node 3 (BT.node 1 (BT.leaf [w2,w4,w6,w14,w18,w24,w28,w43]) (BT.node 1 (BT.leaf [w2,w4,w14,w17,w24,w28,w40,w44]) (BT.leaf [w2,w4,w6,w14,w18,w24,w44,w46]))) (BT.node 1 (BT.leaf [w2,w4,w6,w14,w18,w24,w44,w51]) (BT.node 1 (BT.leaf [w2,w4,w6,w14,w18,w24,w36,w40]) (BT.leaf [w2,w4,w6,w14,w18,w24,w28,w51])))))) (BT.node 12 (BT.node 6 (BT.node 3 (BT.node 1 (BT.leaf [w2,w4,w6,w14,w18,w24,w44,w57]) (BT.node 1 (BT.leaf [w2,w4,w6,w14,w18,w24,w37,w40]) (BT.leaf [w4,w6,w14,w18,w24,w28,w40,w63]))) (BT.node 1 (BT.leaf [w2,w6,w14,w18,w24,w28,w40,w62]) (BT.node 1 (BT.leaf [w2,w4,w14,w18,w24,w28,w40,w61]) (BT.leaf [w2,w4,w6,w14,w18,w24,w39,w44])))) (BT.node 3 (BT.node 1 (BT.leaf [w2,w4,w6,w14,w18,w24,w38,w40]) (BT.node 1 (BT.leaf [w2,w4,w6,w14,w18,w24,w28,w39]) (BT.leaf [w2,w5,w9,w14,w18,w24,w28,w40]))) (BT.node 1 (BT.leaf [w4,w5,w9,w14,w18,w24,w28,w40]) (BT.node 1 (BT.leaf [w2,w4,w10,w14,w18,w24,w28,w40]) (BT.leaf [w4,w9,w14,w18,w24,w41,w44]))))) (BT.node 6 (BT.node 3 (BT.node 1 (BT.leaf [w2,w4,w9,w14,w18,w24,w41,w44]) (BT.node 1 (BT.leaf [w4,w9,w14,w15,w18,w24,w28,w40]) (BT.leaf [w2,w4,w9,w14,w18,w24,w29,w40]))) (BT.node 1 (BT.leaf [w4,w9,w14,w18,w19,w24,w28,w40]) (BT.node 1 (BT.leaf [w2,w4,w9,w14,w18,w24,w28,w41]) (BT.leaf [w2,w9,w14,w16,w18,w24,w28,w40])))) (BT.node 3 (BT.node 1 (BT.leaf [w2,w4,w9,w14,w18,w24,w30,w40]) (BT.node 1 (BT.leaf [w2,w9,w14,w18,w20,w24,w28,w40]) (BT.leaf [w2,w4,w9,w14,w18,w24,w44,w49]))) (BT.node 1 (BT.leaf [w2,w4,w14,w18,w22,w24,w28,w40]) (BT.node 1 (BT.leaf [w2,w4,w9,w14,w18,w24,w33,w40]) (BT.leaf [w2,w4,w9,w14,w18,w24,w28,w49]))))))) (BT.node 24 (BT.node 12 (BT.node 6 (BT.node 3 (BT.node 1 (BT.leaf [w2,w4,w14,w18,w24,w28,w40,w49]) (BT.node 1 (BT.leaf [w2,w4,w9,w14,w18,w24,w44,w51]) (BT.leaf [w2,w4,w9,w14,w24,w44,w52]))) (BT.node 1 (BT.leaf [w2,w4,w9,w14,w18,w24,w36,w40]) (BT.node 1 (BT.leaf [w2,w4,w9,w14,w18,w24,w44,w52]) (BT.leaf [w2,w4,w9,w14,w18,w24,w28,w51])))) (BT.node 3 (BT.node 1 (BT.leaf [w2,w4,w9,w14,w18,w24,w44,w57]) (BT.node 1 (BT.leaf [w2,w4,w9,w14,w18,w24,w37,w40]) (BT.leaf [w2,w4,w9,w14,w18,w24,w28,w52]))) (BT.node 1 (BT.leaf [w4,w9,w14,w18,w24,w28,w40,w63]) (BT.node 1 (BT.leaf [w2,w9,w14,w18,w24,w28,w40,w62]) (BT.leaf [w2,w4,w14,w18,w24,w28,w40,w60]))))) (BT.node 6 (BT.node 3 (BT.node 1 (BT.leaf [w2,w4,w9,w14,w18,w24,w39,w44]) (BT.node 1 (BT.leaf [w2,w4,w9,w14,w18,w24,w38,w40]) (BT.leaf [w2,w4,w9,w14,w18,w24,w28,w39]))) (BT.node 1 (BT.leaf [w4,w7,w9,w14,w18,w24,w28,w40]) (BT.node 1 (BT.leaf [w4,w6,w9,w14,w18,w24,w41,w44]) (BT.leaf [w2,w6,w9,w14,w18,w24,w42,w44])))) (BT.node 3 (BT.node 1 (BT.leaf [w2,w4,w9,w14,w18,w24,w31,w40]) (BT.node 1 (BT.leaf [w2,w4,w6,w14,w18,w24,w33,w40]) (BT.leaf [w2,w4,w6,w9,w14,w24,w44,w52]))) (BT.node 1 (BT.leaf [w1,w6,w9,w14,w18,w24,w28,w44]) (BT.node 1 (BT.leaf [w2,w7,w9,w14,w18,w24,w28,w44]) (BT.leaf [w6,w10,w14,w18,w24,w28,w44])))))) (BT.node 12 (BT.node 6 (BT.node 3 (BT.node 1 (BT.leaf [w2,w6,w10,w14,w18,w24,w28,w44]) (BT.node 1 (BT.leaf [w6,w9,w10,w14,w18,w24,w28,w44]) (BT.leaf [w6,w9,w14,w18,w25,w28,w44]))) (BT.node 1 (BT.leaf [w2,w6,w9,w14,w18,w25,w28,w44]) (BT.node 1 (BT.leaf [w6,w9,w14,w15,w18,w24,w28,w44]) (BT.leaf [w2,w6,w9,w14,w18,w24,w29,w44])))) (BT.node 3 (BT.node 1 (BT.leaf [w6,w9,w14,w18,w19,w24,w28,w44]) (BT.node 1 (BT.leaf [w2,w6,w9,w14,w18,w24,w28,w45]) (BT.leaf [w6,w9,w14,w18,w24,w28,w44,w45]))) (BT.node 1 (BT.leaf [w2,w6,w12,w14,w18,w24,w28,w44]) (BT.node 1 (BT.leaf [w2,w9,w12,w14,w18,w24,w28,w44]) (BT.leaf [w2,w6,w9,w14,w18,w27,w28,w44]))))) (BT.node 6 (BT.node 3 (BT.node 1 (BT.leaf [w2,w9,w14,w17,w18,w24,w28,w44]) (BT.node 1 (BT.leaf [w2,w9,w14,w18,w21,w24,w28,w44]) (BT.leaf [w2,w6,w9,w14,w18,w28,w32,w44]))) (BT.node 1 (BT.leaf [w2,w6,w14,w18,w22,w24,w28,w44]) (BT.node 1 (BT.leaf [w2,w6,w14,w18,w24,w28,w44,w50]) (BT.leaf [w2,w6,w9,w14,w18,w28,w34,w44])))) (BT.node 3 (BT.node 1 (BT.leaf [w2,w6,w9,w14,w28,w35,w44]) (BT.node 1 (BT.leaf [w2,w6,w9,w14,w18,w24,w36,w44]) (BT.leaf [w2,w6,w9,w14,w18,w28,w35,w44]))) (BT.node 1 (BT.leaf [w2,w6,w9,w14,w18,w24,w28,w53]) (BT.node 1 (BT.leaf [w2,w6,w9,w14,w18,w24,w37,w44]) (BT.leaf [w2,w6,w9,w14,w18,w24,w28,w54]))))))))) (BT.node 95 (BT.node 47 (BT.node 23 (BT.node 11 (BT.node 5 (BT.node 2 (BT.node 1 (BT.leaf [w2,w6,w9,w14,w18,w24,w44,w59]) (BT.leaf [w6,w9,w14,w18,w24,w28,w44,w63])) (BT.node 1 (BT.leaf [w2,w9,w14,w18,w24,w28,w44,w61]) (BT.node 1 (BT.leaf [w2,w6,w14,w18,w24,w28,w44,w60]) (BT.leaf [w2,w6,w9,w14,w18,w28,w39,w44])))) (BT.node 3 (BT.node 1 (BT.leaf [w2,w6,w9,w14,w18,w24,w44,w55]) (BT.node 1 (BT.leaf [w2,w6,w9,w14,w18,w24,w28,w38]) (BT.leaf [w3,w6,w9,w14,w18,w24,w28,w44]))) (BT.node 1 (BT.leaf [w6,w11,w14,w18,w24,w28,w44]) (BT.node 1 (BT.leaf [w4,w6,w11,w14,w18,w24,w28,w44]) (BT.leaf [w6,w9,w11,w14,w18,w24,w28,w44]))))) (BT.node 6 (BT.node 3 (BT.node 1 (BT.leaf [w6,w9,w14,w18,w26,w28,w44]) (BT.node 1 (BT.leaf [w4,w6,w9,w14,w18,w26,w28,w44]) (BT.leaf [w6,w9,w14,w16,w18,w24,w28,w44]))) (BT.node 1 (BT.leaf [w4,w6,w9,w14,w18,w24,w30,w44]) (BT.node 1 (BT.leaf [w6,w9,w14,w18,w20,w24,w28,w44]) (BT.leaf [w4,w6,w9,w14,w18,w24,w28,w47])))) (BT.node 3 (BT.node 1 (BT.leaf [w6,w9,w14,w18,w24,w28,w44,w47]) (BT.node 1 (BT.leaf [w4,w6,w12,w14,w18,w24,w28,w44]) (BT.leaf [w4,w9,w12,w14,w18,w24,w28,w44]))) (BT.node 1 (BT.leaf [w4,w6,w9,w14,w18,w27,w28,w44]) (BT.node 1 (BT.leaf [w4,w9,w14,w17,w18,w24,w28,w44]) (BT.leaf [w4,w9,w14,w18,w24,w31,w44])))))) (BT.node 12 (BT.node 6 (BT.node 3 (BT.node 1 (BT.leaf [w4,w6,w9,w14,w18,w24,w31,w44]) (BT.node 1 (BT.leaf [w4,w9,w14,w18,w21,w24,w28,w44]) (BT.leaf [w4,w6,w9,w14,w18,w24,w28,w48]))) (BT.node 1 (BT.leaf [w4,w6,w9,w14,w18,w28,w32,w44]) (BT.node 1 (BT.leaf [w4,w6,w14,w18,w22,w24,w28,w44]) (BT.leaf [w4,w6,w14,w18,w24,w28,w44,w50])))) (BT.node 3 (BT.node 1 (BT.leaf [w4,w6,w9,w14,w18,w28,w34,w44]) (BT.node 1 (BT.leaf [w4,w6,w9,w14,w28,w35,w44]) (BT.leaf [w4,w6,w9,w14,w18,w24,w36,w44]))) (BT.node 1 (BT.leaf [w4,w6,w9,w14,w18,w28,w35,w44]) (BT.node 1 (BT.leaf [w4,w6,w9,w14,w18,w24,w28,w53]) (BT.leaf [w4,w6,w9,w14,w18,w24,w37,w44]))))) (BT.node 6 (BT.node 3 (BT.node 1 (BT.leaf [w4,w6,w9,w14,w18,w24,w28,w54]) (BT.node 1 (BT.leaf [w4,w6,w9,w14,w18,w24,w44,w59]) (BT.leaf [w6,w9,w14,w18,w24,w28,w44,w62]))) (BT.node 1 (BT.leaf [w4,w9,w14,w18,w24,w28,w44,w61]) (BT.node 1 (BT.leaf [w4,w6,w14,w18,w24,w28,w44,w60]) (BT.leaf [w4,w6,w9,w14,w18,w28,w39,w44])))) (BT.node 3 (BT.node 1 (BT.leaf [w4,w6,w9,w14,w18,w24,w44,w55]) (BT.node 1 (BT.leaf [w4,w6,w9,w14,w18,w24,w28,w38]) (BT.leaf [w4,w7,w9,w14,w18,w24,w28,w44]))) (BT.node 1 (BT.leaf [w4,w6,w10,w14,w18,w24,w28,w44]) (BT.node 1 (BT.leaf [w4,w6,w9,w14,w18,w25,w28,w44]) (BT.leaf [w2,w6,w11,w14,w18,w24,w28,w44]))))))) (BT.node 24 (BT.node 12 (BT.node 6 (BT.node 3 (BT.node 1 (BT.leaf [w2,w6,w9,w14,w18,w26,w28,w44]) (BT.node 1 (BT.leaf [w2,w4,w9,w14,w18,w24,w31,w44]) (BT.leaf [w2,w4,w6,w14,w18,w24,w28,w50]))) (BT.node 1 (BT.leaf [w2,w4,w6,w9,w14,w28,w35,w44]) (BT.node 1 (BT.leaf [w1,w6,w14,w18,w24,w28,w40,w44]) (BT.leaf [w2,w7,w14,w18,w24,w28,w40,w44])))) (BT.node 3 (BT.node 1 (BT.leaf [w6,w14,w18,w24,w28,w41,w44]) (BT.node 1 (BT.leaf [w2,w6,w14,w18,w24,w28,w41,w44]) (BT.leaf [w6,w14,w15,w18,w24,w28,w40,w44]))) (BT.node 1 (BT.leaf [w2,w6,w14,w18,w24,w28,w40,w45]) (BT.node 1 (BT.leaf [w6,w14,w18,w19,w24,w28,w40,w44]) (BT.leaf [w2,w6,w14,w18,w24,w28,w43,w44]))))) (BT.node 6 (BT.node 3 (BT.node 1 (BT.leaf [w2,w14,w17,w18,w24,w28,w40,w44]) (BT.node 1 (BT.leaf [w2,w6,w14,w18,w24,w28,w44,w46]) (BT.leaf [w2,w6,w14,w18,w24,w28,w44,w51]))) (BT.node 1 (BT.leaf [w2,w6,w14,w18,w24,w28,w40,w53]) (BT.node 1 (BT.leaf [w2,w6,w14,w18,w24,w28,w40,w54]) (BT.leaf [w6,w14,w18,w24,w28,w40,w44,w63])))) (BT.node 3 (BT.node 1 (BT.leaf [w2,w14,w18,w24,w28,w40,w44,w61]) (BT.node 1 (BT.leaf [w2,w6,w14,w18,w24,w28,w39,w44]) (BT.leaf [w2,w6,w14,w18,w24,w28,w38,w40]))) (BT.node 1 (BT.leaf [w3,w6,w14,w18,w24,w28,w40,w44]) (BT.node 1 (BT.leaf [w3,w4,w6,w14,w18,w24,w28,w40,w44]) (BT.leaf [w4,w6,w8,w14,w18,w24,w28,w40,w44])))))) (BT.node 12 (BT.node 6 (BT.node 3 (BT.node 1 (BT.leaf [w6,w14,w18,w24,w28,w42,w44]) (BT.node 1 (BT.leaf [w4,w6,w14,w18,w24,w28,w42,w44]) (BT.leaf [w6,w14,w16,w18,w24,w28,w40,w44]))) (BT.node 1 (BT.leaf [w4,w6,w14,w18,w24,w28,w40,w47]) (BT.node 1 (BT.leaf [w6,w14,w18,w20,w24,w28,w40,w44]) (BT.leaf [w4,w6,w14,w18,w24,w28,w43,w44])))) (BT.node 3 (BT.node 1 (BT.leaf [w4,w14,w17,w18,w24,w28,w40,w44]) (BT.node 1 (BT.leaf [w4,w6,w14,w17,w18,w24,w28,w40,w44]) (BT.leaf [w4,w6,w14,w18,w24,w28,w40,w48]))) (BT.node 1 (BT.leaf [w4,w6,w14,w18,w21,w24,w28,w40,w44]) (BT.node 1 (BT.leaf [w4,w6,w14,w18,w24,w28,w44,w46]) (BT.leaf [w4,w6,w14,w18,w24,w28,w44,w51]))))) (BT.node 6 (BT.node 3 (BT.node 1 (BT.leaf [w4,w6,w14,w18,w24,w28,w40,w53]) (BT.node 1 (BT.leaf [w4,w6,w14,w18,w24,w28,w40,w54]) (BT.leaf [w6,w14,w18,w24,w28,w40,w44,w62]))) (BT.node 1 (BT.leaf [w4,w14,w18,w24,w28,w40,w44,w61]) (BT.node 1 (BT.leaf [w4,w6,w14,w18,w24,w28,w40,w44,w61]) (BT.leaf [w4,w6,w14,w18,w24,w28,w39,w44])))) (BT.node 3 (BT.node 1 (BT.leaf [w4,w6,w14,w18,w24,w28,w38,w40]) (BT.node 1 (BT.leaf [w4,w7,w14,w18,w24,w28,w40,w44]) (BT.leaf [w4,w6,w7,w14,w18,w24,w28,w40,w44]))) (BT.node 1 (BT.leaf [w4,w6,w14,w18,w24,w28,w41,w44]) (BT.node 1 (BT.leaf [w2,w3,w6,w14,w18,w24,w28,w40,w44]) (BT.leaf [w2,w6,w8,w14,w18,w24,w28,w40,w44])))))))) (BT.node 48 (BT.node 24 (BT.node 12 (BT.node 6 (BT.node 3 (BT.node 1 (BT.leaf [w2,w6,w14,w18,w24,w28,w42,w44]) (BT.node 1 (BT.leaf [w2,w4,w6,w14,w18,w24,w28,w40,w48]) (BT.leaf [w2,w4,w6,w14,w18,w24,w28,w46]))) (BT.node 1 (BT.leaf [w2,w4,w6,w14,w18,w24,w28,w40,w44,w61]) (BT.node 1 (BT.leaf [w10,w14,w18,w24,w28,w40,w44]) (BT.leaf [w2,w10,w14,w18,w24,w28,w40,w44])))) (BT.node 3 (BT.node 1 (BT.leaf [w9,w10,w14,w18,w24,w28,w40,w44]) (BT.node 1 (BT.leaf [w9,w14,w18,w24,w28,w41,w44]) (BT.leaf [w2,w9,w14,w18,w24,w28,w41,w44]))) (BT.node 1 (BT.leaf [w9,w14,w15,w18,w24,w28,w40,w44]) (BT.node 1 (BT.leaf [w2,w9,w14,w18,w24,w28,w40,w45]) (BT.leaf [w9,w14,w18,w19,w24,w28,w40,w44]))))) (BT.node 6 (BT.node 3 (BT.node 1 (BT.leaf [w2,w9,w14,w18,w24,w28,w44,w49]) (BT.node 1 (BT.leaf [w2,w14,w18,w22,w24,w28,w40,w44]) (BT.leaf [w2,w9,w14,w18,w24,w28,w44,w51]))) (BT.node 1 (BT.leaf [w2,w9,w14,w18,w24,w44,w58]) (BT.node 1 (BT.leaf [w2,w9,w14,w18,w24,w28,w40,w53]) (BT.leaf [w2,w9,w14,w18,w24,w28,w44,w52])))) (BT.node 3 (BT.node 1 (BT.leaf [w2,w9,w14,w18,w24,w28,w40,w54]) (BT.node 1 (BT.leaf [w9,w14,w18,w24,w28,w40,w44,w63]) (BT.leaf [w2,w14,w18,w24,w28,w40,w44,w60]))) (BT.node 1 (BT.leaf [w2,w9,w14,w18,w24,w28,w39,w44]) (BT.node 1 (BT.leaf [w2,w9,w14,w18,w24,w28,w38,w40]) (BT.leaf [w9,w11,w14,w18,w24,w28,w40,w44])))))) (BT.node 12 (BT.node 6 (BT.node 3 (BT.node 1 (BT.leaf [w9,w14,w16,w18,w24,w28,w40,w44]) (BT.node 1 (BT.leaf [w4,w9,w14,w18,w24,w28,w40,w47]) (BT.leaf [w9,w14,w18,w20,w24,w28,w40,w44]))) (BT.node 1 (BT.leaf [w4,w9,w14,w18,w24,w28,w44,w49]) (BT.node 1 (BT.leaf [w4,w14,w18,w22,w24,w28,w40,w44]) (BT.leaf [w4,w9,w14,w18,w24,w28,w44,w51])))) (BT.node 3 (BT.node 1 (BT.leaf [w4,w9,w14,w18,w24,w44,w58]) (BT.node 1 (BT.leaf [w4,w9,w14,w18,w24,w28,w40,w53]) (BT.leaf [w4,w9,w14,w18,w24,w28,w44,w52]))) (BT.node 1 (BT.leaf [w4,w9,w14,w18,w24,w28,w40,w54]) (BT.node 1 (BT.leaf [w9,w14,w18,w24,w28,w40,w44,w62]) (BT.leaf [w4,w14,w18,w24,w28,w40,w44,w60]))))) (BT.node 6 (BT.node 3 (BT.node 1 (BT.leaf [w4,w9,w14,w18,w24,w28,w39,w44]) (BT.node 1 (BT.leaf [w4,w9,w14,w18,w24,w28,w38,w40]) (BT.leaf [w4,w10,w14,w18,w24,w28,w40,w44]))) (BT.node 1 (BT.leaf [w4,w9,w14,w18,w24,w28,w41,w44]) (BT.node 1 (BT.leaf [w2,w4,w9,w14,w18,w24,w44,w58]) (BT.leaf [w1,w9,w14,w18,w24,w28,w40,w44])))) (BT.node 3 (BT.node 1 (BT.leaf [w6,w10,w14,w18,w24,w28,w40,w44]) (BT.node 1 (BT.leaf [w6,w9,w14,w18,w24,w28,w41,w44]) (BT.leaf [w2,w6,w9,w14,w18,w24,w44,w58]))) (BT.node 1 (BT.leaf [w3,w9,w14,w18,w24,w28,w40,w44]) (BT.node 1 (BT.leaf [w3,w4,w9,w14,w18,w24,w28,w40,w44]) (BT.leaf [w3,w6,w9,w14,w18,w24,w28,w40,w44]))))))) (BT.node 24 (BT.node 12 (BT.node 6 (BT.node 3 (BT.node 1 (BT.leaf [w4,w8,w9,w14,w18,w24,w28,w40,w44]) (BT.node 1 (BT.leaf [w0,w4,w6,w14,w18,w24,w28,w40,w44]) (BT.leaf [w6,w11,w14,w18,w24,w28,w40,w44]))) (BT.node 1 (BT.leaf [w4,w6,w11,w14,w18,w24,w28,w40,w44]) (BT.node 1 (BT.leaf [w6,w9,w11,w14,w18,w24,w28,w40,w44]) (BT.leaf [w6,w9,w14,w18,w24,w28,w42,w44])))) (BT.node 3 (BT.node 1 (BT.leaf [w4,w6,w9,w14,w18,w24,w28,w42,w44]) (BT.node 1 (BT.leaf [w6,w9,w14,w16,w18,w24,w28,w40,w44]) (BT.leaf [w4,w9,w14,w18,w24,w28,w40,w48]))) (BT.node 1 (BT.leaf [w4,w6,w9,w14,w18,w24,w28,w40,w48]) (BT.node 1 (BT.leaf [w4,w9,w14,w18,w21,w24,w28,w40,w44]) (BT.leaf [w4,w6,w9,w14,w18,w24,w28,w44,w49]))))) (BT.node 6 (BT.node 3 (BT.node 1 (BT.leaf [w4,w6,w14,w18,w22,w24,w28,w40,w44]) (BT.node 1 (BT.leaf [w4,w6,w14,w18,w23,w24,w28,w40,w44]) (BT.leaf [w4,w6,w9,w13,w18,w24,w28,w40,w44]))) (BT.node 1 (BT.leaf [w4,w6,w9,w14,w18,w24,w28,w44,w46]) (BT.node 1 (BT.leaf [w4,w6,w9,w14,w18,w24,w44,w58]) (BT.leaf [w4,w6,w9,w14,w18,w24,w28,w40,w53])))) (BT.node 3 (BT.node 1 (BT.leaf [w4,w6,w9,w14,w18,w24,w28,w44,w52]) (BT.node 1 (BT.leaf [w6,w9,w14,w18,w24,w28,w40,w44,w62]) (BT.leaf [w4,w9,w14,w18,w24,w28,w40,w44,w61]))) (BT.node 1 (BT.leaf [w4,w6,w14,w18,w24,w28,w40,w44,w60]) (BT.node 1 (BT.leaf [w4,w6,w9,w14,w18,w24,w28,w39,w44]) (BT.leaf [w4,w6,w9,w14,w18,w24,w28,w38,w40])))))) (BT.node 12 (BT.node 6 (BT.node 3 (BT.node 1 (BT.leaf [w2,w5,w6,w9,w14,w18,w24,w28,w40,w44]) (BT.node 1 (BT.leaf [w4,w7,w9,w14,w18,w24,w28,w40,w44]) (BT.leaf [w2,w4,w7,w9,w14,w18,w24,w28,w40,w44]))) (BT.node 1 (BT.leaf [w4,w6,w10,w14,w18,w24,w28,w40,w44]) (BT.node 1 (BT.leaf [w2,w4,w6,w10,w14,w18,w24,w28,w40,w44]) (BT.leaf [w4,w6,w9,w14,w18,w24,w28,w41,w44])))) (BT.node 3 (BT.node 1 (BT.leaf [w2,w4,w6,w9,w14,w18,w24,w28,w41,w44]) (BT.node 1 (BT.leaf [w2,w4,w6,w9,w14,w18,w24,w28,w40,w45]) (BT.leaf [w2,w3,w9,w14,w18,w24,w28,w40,w44]))) (BT.node 1 (BT.leaf [w2,w8,w9,w14,w18,w24,w28,w40,w44]) (BT.node 1 (BT.leaf [w2,w4,w8,w9,w14,w18,w24,w28,w40,w44]) (BT.leaf [w2,w6,w8,w9,w14,w18,w24,w28,w40,w44]))))) (BT.node 6 (BT.node 3 (BT.node 1 (BT.leaf [w0,w2,w4,w6,w14,w18,w24,w28,w40,w44]) (BT.node 1 (BT.leaf [w2,w6,w11,w14,w18,w24,w28,w40,w44]) (BT.leaf [w2,w6,w9,w14,w18,w24,w28,w42,w44]))) (BT.node 1 (BT.leaf [w2,w4,w9,w14,w18,w24,w28,w40,w48]) (BT.node 1 (BT.leaf [w2,w4,w6,w14,w18,w22,w24,w28,w40,w44]) (BT.leaf [w2,w4,w6,w14,w18,w24,w28,w40,w50])))) (BT.node 3 (BT.node 1 (BT.leaf [w2,w4,w6,w9,w14,w18,w24,w28,w40,w50]) (BT.node 1 (BT.leaf [w2,w4,w6,w14,w18,w23,w24,w28,w40,w44]) (BT.leaf [w2,w4,w6,w9,w14,w18,w24,w28,w46]))) (BT.node 1 (BT.leaf [w2,w4,w6,w9,w14,w18,w24,w28,w40,w46]) (BT.node 1 (BT.leaf [w2,w4,w6,w9,w14,w18,w24,w28,w44,w46]) (BT.leaf [w2,w4,w6,w9,w14,w18,w24,w44,w58])))))))))
def R1_reps : List (List ℕ) := btToList R1_bt
def WITS1 : List (ℕ × ℕ) := [(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(1,6),(1,7),(0,8),(1,9),(0,10),(0,6),(0,7),(1,8),(0,9),(1,10),(0,11),(1,12),(1,13),(0,14),(1,15),(0,16),(0,12),(0,13),(1,14),(0,15),(1,16),(0,17),(0,18),(1,19),(0,20),(1,21),(1,22),(0,23),(0,19),(1,20),(0,21),(0,22),(1,23),(1,24),(0,25),(1,26),(0,24),(1,25),(0,26),(0,27),(1,27),(1,28),(0,29),(1,30),(0,28),(0,30),(1,29),(0,31),(1,31),(0,32),(0,33),(0,34),(0,35),(1,36),(1,37),(0,36),(0,37),(2,38),(2,39),(2,40),(2,41),(2,42),(2,43),(3,44),(3,45),(2,46),(2,47),(2,48),(2,49),(2,50),(2,51),(2,52),(3,53),(3,54),(2,55),(2,56),(2,57),(2,58),(2,59),(2,60),(2,61),(2,62),(3,63),(2,64),(2,65),(2,66),(2,67),(2,68),(2,69),(3,70),(3,71),(2,72),(2,73),(2,74),(2,75),(2,76),(0,77),(2,78),(2,79),(0,80),(3,81),(2,82),(2,83),(0,84),(2,85),(2,86),(2,87),(2,88),(4,89),(3,90),(2,91),(0,92),(5,38),(5,39),(5,40),(5,41),(5,42),(5,43),(5,49),(5,50),(4,44),(4,45),(5,46),(5,47),(5,48),(5,51),(5,52),(5,58),(5,59),(4,53),(4,54),(5,55),(5,56),(5,57),(5,60),(5,61),(5,62),(5,68),(4,63),(5,64),(5,65),(5,66),(5,67),(5,69),(4,70),(5,74),(5,75),(5,76),(4,71),(5,72),(5,73),(1,77),(5,78),(5,79),(5,83),(5,82),(1,80),(4,81),(1,84),(5,85),(5,86),(5,87),(5,88),(5,91),(3,89),(4,90),(1,92),(0,93),(0,94),(0,95),(0,96),(0,97),(5,98),(5,99),(0,100),(1,101),(0,102),(2,98),(2,99),(1,100),(0,101),(1,102),(0,103),(5,104),(5,105),(0,106),(1,107),(0,108),(2,104),(2,105),(1,106),(0,107),(1,108),(0,109),(5,110),(0,111),(1,112),(2,110),(1,111),(0,112),(0,113),(3,114),(5,115),(2,116),(5,116),(0,117),(0,118),(5,119),(1,117),(0,120),(1,120),(2,115),(1,118),(2,119),(0,121),(0,122),(0,123),(5,124),(5,125),(2,124),(2,125),(0,126),(0,127),(0,128),(0,129),(5,130),(5,131),(0,132),(1,133),(0,134),(2,130),(2,131),(1,132),(0,133),(1,134),(0,135),(0,136),(1,137),(0,138),(1,136),(0,137),(1,138),(5,139),(0,140),(1,141),(2,139),(1,140),(0,141),(0,142),(0,143),(2,144),(5,144),(5,145),(0,146),(5,147),(0,148),(5,149),(2,145),(2,147),(1,146),(0,150),(1,150),(0,151),(1,148),(2,149),(1,151),(0,152),(0,153),(0,154),(5,155),(5,156),(2,155),(2,156),(0,157),(0,158),(5,159),(2,159),(5,160),(2,160),(1,161),(0,161),(1,162),(0,162),(5,163),(2,163),(0,38),(0,39),(0,40),(0,41),(0,42),(0,43),(1,44),(1,45),(0,46),(0,47),(0,48),(0,51),(0,49),(0,50),(0,52),(1,53),(1,54),(0,55),(0,56),(0,57),(0,60),(0,58),(0,59),(0,61),(0,62),(1,63),(0,64),(0,65),(0,66),(0,67),(0,69),(1,70),(0,68),(1,71),(0,72),(0,73),(2,77),(0,78),(0,74),(0,75),(0,76),(2,80),(1,81),(0,79),(2,84),(0,82),(0,83),(0,85),(0,86),(0,87),(0,88),(5,89),(1,90),(2,92),(0,91),(1,38),(1,39),(1,40),(1,41),(1,42),(1,43),(1,51),(0,44),(0,45),(1,46),(1,47),(1,48),(1,49),(1,50),(1,52),(1,60),(0,53),(0,54),(1,55),(1,56),(1,57),(1,58),(1,59),(1,61),(1,62),(1,69),(0,70),(0,63),(1,64),(1,65),(1,66),(1,67),(1,68),(5,77),(1,78),(0,71),(1,72),(1,73),(1,74),(1,75),(1,76),(0,81),(5,80),(5,84),(1,79),(1,82),(1,83),(1,85),(1,86),(1,87),(1,88),(5,92),(2,89),(0,90),(1,91),(0,164),(0,165),(0,166),(0,167),(0,168),(1,169),(1,170),(0,171),(1,172),(0,173),(0,169),(0,170),(1,171),(0,172),(1,173),(0,174),(0,175),(0,176),(0,177),(1,178),(0,179),(0,180),(0,178),(1,179),(1,180),(1,181),(0,182),(0,181),(1,182),(0,183),(0,184),(1,184),(1,185),(0,186),(1,187),(0,188),(0,185),(0,187),(1,186),(0,189),(1,189),(0,190),(1,191),(1,188),(1,190),(0,191),(0,192),(0,193),(0,194),(5,195),(1,196),(2,195),(0,196),(0,197),(0,198),(0,199),(0,200),(0,201),(1,202),(1,203),(0,204),(1,205),(0,206),(0,202),(0,203),(1,204),(0,205),(1,206),(0,207),(0,208),(0,209),(0,210),(1,211),(0,212),(1,213),(1,214),(0,215),(0,211),(1,212),(0,213),(0,214),(1,215),(0,216),(1,217),(0,218),(0,217),(1,218),(0,219),(0,220),(1,220),(1,221),(0,222),(1,223),(0,224),(0,221),(0,223),(1,222),(0,225),(1,225),(0,226),(1,227),(1,224),(1,226),(0,227),(0,228),(0,229),(0,230),(5,231),(1,232),(2,231),(0,232),(0,233),(0,234),(0,235),(1,236),(0,236),(0,237),(1,238),(0,238),(1,239),(0,239),(0,240),(1,241),(0,241),(2,0),(2,1),(2,2),(2,3),(2,4),(2,5),(3,6),(3,7),(2,8),(3,9),(2,10),(2,6),(2,7),(3,8),(2,9),(3,10),(2,11),(3,12),(3,13),(2,14),(3,15),(2,16),(2,12),(2,13),(3,14),(2,15),(3,16),(2,17),(2,18),(3,19),(2,20),(3,21),(3,22),(2,23),(2,19),(3,20),(2,21),(2,22),(3,23),(3,24),(2,25),(3,26),(2,24),(3,25),(2,26),(2,27),(3,27),(3,28),(2,29),(3,30),(2,28),(2,30),(3,29),(2,31),(3,31),(2,32),(2,33),(2,34),(2,35),(3,36),(3,37),(2,36),(2,37),(4,38),(4,39),(4,40),(4,41),(4,42),(4,43),(4,49),(4,50),(4,51),(5,44),(5,45),(4,46),(4,47),(4,48),(4,52),(4,58),(4,59),(4,60),(5,53),(5,54),(4,55),(4,56),(4,57),(4,61),(4,62),(4,68),(4,69),(5,70),(5,63),(4,64),(4,65),(4,66),(4,67),(4,74),(4,75),(4,76),(3,77),(4,78),(5,71),(4,72),(4,73),(4,79),(4,83),(4,82),(5,81),(3,80),(3,84),(4,85),(4,86),(4,87),(4,88),(4,91),(3,92),(1,89),(5,90),(2,93),(2,94),(2,95),(2,96),(2,97),(4,98),(4,99),(2,100),(3,101),(2,102),(2,103),(0,98),(0,99),(3,100),(2,101),(3,102),(4,104),(4,105),(2,106),(3,107),(2,108),(2,109),(0,104),(0,105),(3,106),(2,107),(3,108),(4,110),(2,111),(3,112),(2,113),(1,114),(0,110),(3,111),(2,112),(4,115),(2,118),(4,119),(0,116),(4,116),(2,117),(3,117),(2,120),(3,120),(0,119),(3,118),(0,115),(2,121),(2,122),(2,123),(4,124),(4,125),(2,126),(0,124),(0,125),(2,127),(2,128),(2,129),(4,130),(4,131),(2,132),(3,133),(2,134),(2,135),(0,130),(0,131),(3,132),(2,133),(3,134),(2,136),(3,137),(2,138),(3,136),(2,137),(3,138),(4,139),(2,140),(3,141),(2,142),(2,143),(0,139),(3,140),(2,141),(2,148),(4,149),(0,144),(4,144),(4,145),(2,146),(4,147),(2,151),(0,145),(0,147),(3,146),(2,150),(3,150),(0,149),(3,148),(3,151),(2,152),(2,153),(2,154),(4,155),(4,156),(2,157),(0,155),(0,156),(2,158),(4,159),(0,159),(4,160),(0,160),(3,161),(2,161),(3,162),(2,162),(4,163),(0,163),(3,38),(3,39),(3,40),(3,41),(3,42),(3,43),(3,51),(3,49),(3,50),(2,44),(2,45),(3,46),(3,47),(3,48),(3,52),(3,60),(3,58),(3,59),(2,53),(2,54),(3,55),(3,56),(3,57),(3,61),(3,62),(3,69),(2,70),(3,68),(2,63),(3,64),(3,65),(3,66),(3,67),(4,77),(3,78),(3,74),(3,75),(3,76),(2,71),(3,72),(3,73),(2,81),(4,80),(4,84),(3,79),(3,83),(3,82),(3,85),(3,86),(3,87),(3,88),(4,92),(3,91),(0,89),(2,90),(2,164),(2,165),(2,166),(2,167),(2,168),(3,169),(3,170),(2,171),(3,172),(2,173),(2,174),(2,175),(2,169),(2,170),(3,171),(2,172),(3,173),(2,176),(2,177),(3,178),(2,179),(2,180),(2,178),(3,179),(3,180),(3,181),(2,182),(2,183),(2,181),(3,182),(2,188),(2,184),(3,184),(3,185),(2,186),(3,187),(2,190),(3,191),(2,185),(2,187),(3,186),(2,189),(3,189),(3,188),(2,191),(3,190),(2,192),(2,193),(2,194),(4,195),(3,196),(2,197),(0,195),(2,196),(2,198),(2,199),(2,200),(2,201),(3,202),(3,203),(2,204),(3,205),(2,206),(2,207),(2,208),(2,202),(2,203),(3,204),(2,205),(3,206),(2,209),(2,210),(3,211),(2,212),(3,213),(3,214),(2,215),(2,216),(2,211),(3,212),(2,213),(2,214),(3,215),(3,217),(2,218),(2,219),(2,217),(3,218),(2,224),(2,220),(3,220),(3,221),(2,222),(3,223),(2,226),(3,227),(2,221),(2,223),(3,222),(2,225),(3,225),(3,224),(2,227),(3,226),(2,228),(2,229),(2,230),(4,231),(3,232),(2,233),(0,231),(2,232),(2,234),(2,235),(3,236),(2,236),(2,237),(3,238),(2,238),(3,239),(2,239),(2,240),(3,241),(2,241),(5,0),(5,1),(5,2),(5,3),(5,4),(5,5),(4,6),(4,7),(5,8),(4,9),(5,10),(5,6),(5,7),(4,8),(5,9),(4,10),(5,11),(4,12),(4,13),(5,14),(4,15),(5,16),(5,12),(5,13),(4,14),(5,15),(4,16),(5,17),(5,18),(4,19),(5,20),(4,21),(4,22),(5,23),(5,19),(4,20),(5,21),(5,22),(4,23),(4,24),(5,25),(4,26),(5,24),(4,25),(5,26),(5,27),(4,27),(4,28),(5,29),(4,30),(5,28),(5,30),(4,29),(5,31),(4,31),(5,32),(5,33),(5,34),(5,35),(4,36),(4,37),(5,36),(5,37),(5,93),(5,94),(5,95),(5,96),(5,97),(5,103),(3,98),(3,99),(5,100),(4,101),(5,102),(1,98),(1,99),(4,100),(5,101),(4,102),(5,109),(3,104),(3,105),(5,106),(4,107),(5,108),(1,104),(1,105),(4,106),(5,107),(4,108),(5,113),(0,114),(3,110),(5,111),(4,112),(1,110),(4,111),(5,112),(3,119),(5,118),(1,119),(4,118),(3,115),(1,116),(3,116),(5,117),(4,117),(5,120),(4,120),(1,115),(5,121),(5,122),(5,123),(5,126),(3,124),(3,125),(1,124),(1,125),(5,127),(5,128),(5,129),(5,135),(3,130),(3,131),(5,132),(4,133),(5,134),(1,130),(1,131),(4,132),(5,133),(4,134),(5,136),(4,137),(5,138),(4,136),(5,137),(4,138),(5,142),(5,143),(3,139),(5,140),(4,141),(1,139),(4,140),(5,141),(3,149),(5,148),(5,151),(1,149),(4,148),(4,151),(1,144),(3,144),(3,145),(5,146),(3,147),(1,145),(1,147),(4,146),(5,150),(4,150),(5,152),(5,153),(5,154),(5,157),(3,155),(3,156),(1,155),(1,156),(5,158),(3,159),(1,159),(3,160),(1,160),(4,161),(5,161),(4,162),(5,162),(3,163),(1,163),(5,164),(5,165),(5,166),(5,167),(5,168),(5,174),(5,175),(4,169),(4,170),(5,171),(4,172),(5,173),(5,169),(5,170),(4,171),(5,172),(4,173),(5,176),(5,177),(4,178),(5,179),(5,180),(5,178),(4,179),(4,180),(5,183),(4,181),(5,182),(5,181),(4,182),(5,188),(4,191),(5,190),(4,188),(5,191),(4,190),(5,184),(4,184),(4,185),(5,186),(4,187),(5,185),(5,187),(4,186),(5,189),(4,189),(5,192),(5,193),(5,194),(5,197),(3,195),(4,196),(1,195),(5,196),(5,198),(5,199),(5,200),(5,201),(5,207),(5,208),(4,202),(4,203),(5,204),(4,205),(5,206),(5,202),(5,203),(4,204),(5,205),(4,206),(5,209),(5,210),(5,216),(4,211),(5,212),(4,213),(4,214),(5,215),(5,211),(4,212),(5,213),(5,214),(4,215),(5,219),(4,217),(5,218),(5,217),(4,218),(5,224),(4,227),(5,226),(4,224),(5,227),(4,226),(5,220),(4,220),(4,221),(5,222),(4,223),(5,221),(5,223),(4,222),(5,225),(4,225),(5,228),(5,229),(5,230),(5,233),(3,231),(4,232),(1,231),(5,232),(5,234),(5,235),(4,236),(5,236),(5,237),(4,238),(5,238),(4,239),(5,239),(5,240),(4,241),(5,241),(0,242),(0,243),(5,244),(5,245),(0,246),(5,247),(0,248),(2,244),(2,245),(1,246),(2,247),(1,248),(0,244),(0,245),(3,246),(0,247),(3,248),(5,249),(0,250),(2,249),(1,250),(0,249),(3,250),(5,251),(2,252),(5,252),(2,253),(0,252),(4,252),(0,253),(5,253),(2,254),(5,254),(4,253),(0,254),(4,254),(2,251),(1,252),(3,252),(1,253),(3,253),(1,254),(3,254),(0,251),(0,255),(0,256),(5,257),(5,258),(2,257),(2,258),(0,257),(0,258),(0,259),(0,260),(0,261),(5,262),(5,263),(0,264),(5,265),(0,266),(2,262),(2,263),(1,264),(2,265),(1,266),(0,262),(0,263),(3,264),(0,265),(3,266),(5,267),(0,268),(0,269),(5,270),(0,271),(2,267),(1,268),(1,269),(2,270),(1,271),(0,267),(3,268),(3,269),(0,270),(3,271),(5,272),(2,273),(5,273),(2,274),(0,273),(4,273),(0,274),(5,274),(2,275),(5,275),(4,274),(0,275),(4,275),(2,272),(1,273),(3,273),(1,274),(3,274),(1,275),(3,275),(0,272),(0,276),(0,277),(0,278),(5,279),(5,280),(2,279),(2,280),(0,279),(0,280),(0,281),(0,282),(5,283),(2,283),(0,283),(0,284),(0,285),(5,286),(2,286),(0,286),(5,287),(2,287),(0,287),(5,288),(2,288),(0,288),(0,289),(0,290),(0,291),(0,292),(5,293),(5,294),(0,295),(5,296),(0,297),(2,293),(2,294),(1,295),(2,296),(1,297),(0,293),(0,294),(3,295),(0,296),(3,297),(5,298),(0,299),(2,298),(1,299),(0,298),(3,299),(2,300),(5,300),(4,301),(2,302),(5,303),(0,300),(4,300),(5,301),(0,302),(4,303),(3,301),(2,303),(5,302),(2,304),(5,304),(1,301),(0,303),(4,302),(0,304),(4,304),(1,300),(3,300),(2,301),(1,302),(3,303),(0,301),(1,303),(3,302),(1,304),(3,304),(0,305),(0,306),(5,307),(5,308),(2,307),(2,308),(0,307),(0,308),(0,309),(0,310),(5,311),(0,312),(1,310),(2,311),(1,312),(3,310),(0,311),(3,312),(5,313),(0,314),(2,313),(1,314),(0,313),(3,314),(2,315),(5,315),(4,316),(2,317),(5,318),(0,315),(4,315),(5,316),(0,317),(4,318),(3,316),(2,318),(5,317),(2,319),(5,319),(1,316),(0,318),(4,317),(0,319),(4,319),(1,315),(3,315),(2,316),(1,317),(3,318),(0,316),(1,318),(3,317),(1,319),(3,319),(0,320),(0,321),(5,322),(5,323),(2,322),(2,323),(0,322),(0,323),(0,324),(5,325),(2,325),(0,325),(4,326),(5,326),(3,326),(1,326),(2,326),(0,326),(0,327),(0,328),(5,329),(2,329),(0,329),(4,330),(5,330),(3,330),(1,330),(2,330),(0,330),(0,331),(0,332),(0,333),(0,334),(0,335),(0,336),(0,337),(0,338),(5,339),(5,340),(0,341),(2,339),(2,340),(1,341),(0,339),(0,340),(3,341),(5,342),(5,343),(0,344),(2,342),(2,343),(1,344),(0,342),(0,343),(3,344),(5,345),(0,346),(0,347),(2,345),(1,346),(1,347),(0,345),(3,346),(3,347),(0,348),(5,349),(4,350),(2,351),(5,352),(5,350),(0,351),(4,352),(3,350),(2,352),(5,351),(1,350),(0,352),(4,351),(1,348),(2,349),(2,350),(1,351),(3,352),(0,350),(1,352),(3,351),(3,348),(0,349),(0,353),(0,354),(0,355),(5,356),(5,357),(2,356),(2,357),(0,356),(0,357),(0,358),(0,359),(0,360),(0,361),(0,362),(5,363),(5,364),(5,365),(2,363),(2,364),(2,365),(0,363),(0,364),(0,365),(0,366),(0,367),(0,368),(0,369),(0,370),(0,371),(5,372),(2,372),(0,372),(5,373),(2,373),(0,373),(0,374),(5,375),(5,376),(0,377),(1,374),(2,375),(2,376),(1,377),(3,374),(0,375),(0,376),(3,377),(5,378),(5,379),(5,380),(4,381),(5,381),(3,381),(1,381),(2,378),(2,379),(2,380),(2,381),(0,381),(0,378),(0,379),(0,380)]
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def hBnd1_w : {_u : Unit // (expand 9 ROOTS).all (fun c => c.all (fun x => Nat.ble x M2)) = true} := ⟨hAUTS_w.1, by decide +kernel⟩
lemma hBnd1 : (expand 9 ROOTS).all (fun c => c.all (fun x => Nat.ble x M2)) = true := hBnd1_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def hCov1_w : {_u : Unit // covWits AUTS R1_bt (expand 9 ROOTS) WITS1 = true} := ⟨hBnd1_w.1, by decide +kernel⟩
lemma hCov1 : covWits AUTS R1_bt (expand 9 ROOTS) WITS1 = true := hCov1_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p0_w : {_u : Unit // ((R1_reps.drop 0).take 12).all (fun c => !nopt 9 c) = true} := ⟨hCov1_w.1, by decide +kernel⟩
lemma p0 : ((R1_reps.drop 0).take 12).all (fun c => !nopt 9 c) = true := p0_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p1_w : {_u : Unit // ((R1_reps.drop 12).take 16).all (fun c => !nopt 9 c) = true} := ⟨p0_w.1, by decide +kernel⟩
lemma p1 : ((R1_reps.drop 12).take 16).all (fun c => !nopt 9 c) = true := p1_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p2_w : {_u : Unit // ((R1_reps.drop 28).take 16).all (fun c => !nopt 9 c) = true} := ⟨p1_w.1, by decide +kernel⟩
lemma p2 : ((R1_reps.drop 28).take 16).all (fun c => !nopt 9 c) = true := p2_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p3_w : {_u : Unit // ((R1_reps.drop 44).take 22).all (fun c => !nopt 9 c) = true} := ⟨p2_w.1, by decide +kernel⟩
lemma p3 : ((R1_reps.drop 44).take 22).all (fun c => !nopt 9 c) = true := p3_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p4_w : {_u : Unit // ((R1_reps.drop 66).take 32).all (fun c => !nopt 9 c) = true} := ⟨p3_w.1, by decide +kernel⟩
lemma p4 : ((R1_reps.drop 66).take 32).all (fun c => !nopt 9 c) = true := p4_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p5_w : {_u : Unit // ((R1_reps.drop 98).take 34).all (fun c => !nopt 9 c) = true} := ⟨p4_w.1, by decide +kernel⟩
lemma p5 : ((R1_reps.drop 98).take 34).all (fun c => !nopt 9 c) = true := p5_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p6_w : {_u : Unit // ((R1_reps.drop 132).take 45).all (fun c => !nopt 9 c) = true} := ⟨p5_w.1, by decide +kernel⟩
lemma p6 : ((R1_reps.drop 132).take 45).all (fun c => !nopt 9 c) = true := p6_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p7_w : {_u : Unit // ((R1_reps.drop 177).take 30).all (fun c => !nopt 9 c) = true} := ⟨p6_w.1, by decide +kernel⟩
lemma p7 : ((R1_reps.drop 177).take 30).all (fun c => !nopt 9 c) = true := p7_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p8_w : {_u : Unit // ((R1_reps.drop 207).take 41).all (fun c => !nopt 9 c) = true} := ⟨p7_w.1, by decide +kernel⟩
lemma p8 : ((R1_reps.drop 207).take 41).all (fun c => !nopt 9 c) = true := p8_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p9_w : {_u : Unit // ((R1_reps.drop 248).take 45).all (fun c => !nopt 9 c) = true} := ⟨p8_w.1, by decide +kernel⟩
lemma p9 : ((R1_reps.drop 248).take 45).all (fun c => !nopt 9 c) = true := p9_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p10_w : {_u : Unit // ((R1_reps.drop 293).take 18).all (fun c => !nopt 9 c) = true} := ⟨p9_w.1, by decide +kernel⟩
lemma p10 : ((R1_reps.drop 293).take 18).all (fun c => !nopt 9 c) = true := p10_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p11_w : {_u : Unit // ((R1_reps.drop 311).take 20).all (fun c => !nopt 9 c) = true} := ⟨p10_w.1, by decide +kernel⟩
lemma p11 : ((R1_reps.drop 311).take 20).all (fun c => !nopt 9 c) = true := p11_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p12_w : {_u : Unit // ((R1_reps.drop 331).take 5).all (fun c => !nopt 9 c) = true} := ⟨p11_w.1, by decide +kernel⟩
lemma p12 : ((R1_reps.drop 331).take 5).all (fun c => !nopt 9 c) = true := p12_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p13_w : {_u : Unit // ((R1_reps.drop 336).take 6).all (fun c => !nopt 9 c) = true} := ⟨p12_w.1, by decide +kernel⟩
lemma p13 : ((R1_reps.drop 336).take 6).all (fun c => !nopt 9 c) = true := p13_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p14_w : {_u : Unit // ((R1_reps.drop 342).take 8).all (fun c => !nopt 9 c) = true} := ⟨p13_w.1, by decide +kernel⟩
lemma p14 : ((R1_reps.drop 342).take 8).all (fun c => !nopt 9 c) = true := p14_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p15_w : {_u : Unit // ((R1_reps.drop 350).take 9).all (fun c => !nopt 9 c) = true} := ⟨p14_w.1, by decide +kernel⟩
lemma p15 : ((R1_reps.drop 350).take 9).all (fun c => !nopt 9 c) = true := p15_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p16_w : {_u : Unit // ((R1_reps.drop 359).take 8).all (fun c => !nopt 9 c) = true} := ⟨p15_w.1, by decide +kernel⟩
lemma p16 : ((R1_reps.drop 359).take 8).all (fun c => !nopt 9 c) = true := p16_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p17_w : {_u : Unit // ((R1_reps.drop 367).take 11).all (fun c => !nopt 9 c) = true} := ⟨p16_w.1, by decide +kernel⟩
lemma p17 : ((R1_reps.drop 367).take 11).all (fun c => !nopt 9 c) = true := p17_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p18_w : {_u : Unit // (R1_reps.drop 378).all (fun c => !nopt 9 c) = true} := ⟨p17_w.1, by decide +kernel⟩
lemma p18 : (R1_reps.drop 378).all (fun c => !nopt 9 c) = true := p18_w.2
lemma tail_18 : (R1_reps.drop 378).all (fun c => !nopt 9 c) = true := p18
lemma tail_17 : (R1_reps.drop 367).all (fun c => !nopt 9 c) = true := all_next R1_reps (fun c => !nopt 9 c) 367 11 p17 tail_18
lemma tail_16 : (R1_reps.drop 359).all (fun c => !nopt 9 c) = true := all_next R1_reps (fun c => !nopt 9 c) 359 8 p16 tail_17
lemma tail_15 : (R1_reps.drop 350).all (fun c => !nopt 9 c) = true := all_next R1_reps (fun c => !nopt 9 c) 350 9 p15 tail_16
lemma tail_14 : (R1_reps.drop 342).all (fun c => !nopt 9 c) = true := all_next R1_reps (fun c => !nopt 9 c) 342 8 p14 tail_15
lemma tail_13 : (R1_reps.drop 336).all (fun c => !nopt 9 c) = true := all_next R1_reps (fun c => !nopt 9 c) 336 6 p13 tail_14
lemma tail_12 : (R1_reps.drop 331).all (fun c => !nopt 9 c) = true := all_next R1_reps (fun c => !nopt 9 c) 331 5 p12 tail_13
lemma tail_11 : (R1_reps.drop 311).all (fun c => !nopt 9 c) = true := all_next R1_reps (fun c => !nopt 9 c) 311 20 p11 tail_12
lemma tail_10 : (R1_reps.drop 293).all (fun c => !nopt 9 c) = true := all_next R1_reps (fun c => !nopt 9 c) 293 18 p10 tail_11
lemma tail_9 : (R1_reps.drop 248).all (fun c => !nopt 9 c) = true := all_next R1_reps (fun c => !nopt 9 c) 248 45 p9 tail_10
lemma tail_8 : (R1_reps.drop 207).all (fun c => !nopt 9 c) = true := all_next R1_reps (fun c => !nopt 9 c) 207 41 p8 tail_9
lemma tail_7 : (R1_reps.drop 177).all (fun c => !nopt 9 c) = true := all_next R1_reps (fun c => !nopt 9 c) 177 30 p7 tail_8
lemma tail_6 : (R1_reps.drop 132).all (fun c => !nopt 9 c) = true := all_next R1_reps (fun c => !nopt 9 c) 132 45 p6 tail_7
lemma tail_5 : (R1_reps.drop 98).all (fun c => !nopt 9 c) = true := all_next R1_reps (fun c => !nopt 9 c) 98 34 p5 tail_6
lemma tail_4 : (R1_reps.drop 66).all (fun c => !nopt 9 c) = true := all_next R1_reps (fun c => !nopt 9 c) 66 32 p4 tail_5
lemma tail_3 : (R1_reps.drop 44).all (fun c => !nopt 9 c) = true := all_next R1_reps (fun c => !nopt 9 c) 44 22 p3 tail_4
lemma tail_2 : (R1_reps.drop 28).all (fun c => !nopt 9 c) = true := all_next R1_reps (fun c => !nopt 9 c) 28 16 p2 tail_3
lemma tail_1 : (R1_reps.drop 12).all (fun c => !nopt 9 c) = true := all_next R1_reps (fun c => !nopt 9 c) 12 16 p1 tail_2
lemma leaf_ok : R1_reps.all (fun c => !nopt 9 c) = true := all_first R1_reps (fun c => !nopt 9 c) 12 (by simpa using p0) tail_1
lemma r1_no_live : ∀ r ∈ btToList R1_bt, r.Nodup → ¬ live bopP uopP M60 9 r.toFinset := by
  intro r hr hnd hlive; have h1 := nopt_complete 9 r hnd hlive
  have h2 := List.all_eq_true.mp leaf_ok r hr; rw [h1] at h2; exact Bool.noConfusion h2
lemma roots_no_live : ∀ l ∈ ROOTS, l.Nodup → ¬ live bopP uopP M60 10 l.toFinset :=
  aut_step_no_live (k := 8) ng0 hAUTS hBnd1 hCov1 r1_no_live

theorem refute_core (C : Circuit) (hF : ∀ g ∈ C.gates, okGateN g) (hs : C.size ≤ 10)
    (hrep : PEqualNP.Represents.Represents (fun u v : Fin 5 => (31317475 : ℕ).testBit (5 * u.val + v.val)) C) : False := by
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

def wit_circuit : Circuit :=
  ⟨[⟨.and, [6, 4]⟩,
    ⟨.or, [0, 1]⟩,
    ⟨.or, [0, 2]⟩,
    ⟨.or, [0, 3]⟩,
    ⟨.and, [9, 11]⟩,
    ⟨.or, [10, 14]⟩,
    ⟨.and, [8, 12]⟩,
    ⟨.or, [15, 16]⟩,
    ⟨.and, [7, 13]⟩,
    ⟨.or, [17, 18]⟩,
    ⟨.not, [19]⟩], 20⟩

theorem wit_gates : FanInTwo wit_circuit := by
  intro g hg
  simp only [wit_circuit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by simp⟩

theorem wit_reads : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 wit_circuit := by
  decide +kernel

theorem wit_rep : PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 31317475 (5 * i.val + j.val)) wit_circuit := by
  decide +kernel

end PEqualNP.Outside.V_meta_124086__k11

theorem PEqualNP.Outside.V_meta_124086__k11 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 31317475 (5 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C →
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 31317475 (5 * i.val + j.val)) C →
  11 ≤ C.size) :=
  ⟨⟨PEqualNP.Outside.V_meta_124086__k11.wit_circuit, PEqualNP.Outside.V_meta_124086__k11.wit_gates, PEqualNP.Outside.V_meta_124086__k11.wit_reads, by decide, PEqualNP.Outside.V_meta_124086__k11.wit_rep⟩,
   fun C hC _ hrep => by
    have hno : ¬ C.size ≤ 10 := fun hs =>
      PEqualNP.Outside.V_meta_124086__k11.refute_core C (fun g hg => ⟨(hC g hg).1, (hC g hg).2, by simp [PEqualNP.Outside.V_meta_124086__k11.NT]⟩) hs hrep
    omega⟩
