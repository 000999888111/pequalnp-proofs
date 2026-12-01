import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_123926__k12.Search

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

def P : ℕ := 60
def M60 : ℕ := 1152921504606846975
def P60 : ℕ := 1152921504606846976
def M2 : ℕ := (1152921504606846975 * 1152921504606846976 + 1152921504606846975)
def NGOAL : ℕ := (1152921504606846975 * 1152921504606846976 + 0)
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
  Nat.land M60 (Nat.land x (Nat.xor M60 (Nat.shiftRight x P)))

def nsepA (x : ℕ) : ℕ :=
  Nat.land M60 (Nat.land (Nat.xor M60 x) (Nat.shiftRight x P))

def nsep1 (x : ℕ) : ℕ :=
  Nat.land M60 (Nat.xor x (Nat.shiftRight x P))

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
  simp only [nsep0, land_eq, xor_eq, shr_eq, Nat.testBit_land, Nat.testBit_xor,
    Nat.testBit_shiftRight, testBit_M60]
  by_cases h : r < P <;> simp [h]


theorem testBit_nsepA (x r : ℕ) :
    (nsepA x).testBit r = (decide (r < P) && (!(x.testBit r) && x.testBit (P + r))) := by
  simp only [nsepA, land_eq, xor_eq, shr_eq, Nat.testBit_land, Nat.testBit_xor,
    Nat.testBit_shiftRight, testBit_M60]
  by_cases h : r < P <;> simp [h]


theorem testBit_nsep1 (x r : ℕ) :
    (nsep1 x).testBit r = (decide (r < P) && (x.testBit r != x.testBit (P + r))) := by
  simp only [nsep1, land_eq, xor_eq, shr_eq, Nat.testBit_land, Nat.testBit_xor,
    Nat.testBit_shiftRight, testBit_M60]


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

def rows2P : List (Fin 5 × Fin 5) := [(0, 0), (0, 0), (0, 0), (0, 0), (0, 2), (0, 2), (0, 2), (0, 3), (0, 3), (0, 3), (0, 3), (1, 1), (1, 1), (1, 1), (1, 1), (1, 2), (1, 2), (1, 2), (1, 3), (1, 3), (1, 3), (1, 3), (2, 0), (2, 0), (2, 0), (2, 1), (2, 1), (2, 1), (2, 2), (2, 2), (2, 3), (2, 3), (2, 3), (3, 0), (3, 0), (3, 0), (3, 0), (3, 1), (3, 1), (3, 1), (3, 1), (3, 4), (3, 4), (3, 4), (3, 4), (3, 4), (4, 2), (4, 2), (4, 2), (4, 2), (4, 4), (4, 4), (4, 4), (4, 4), (4, 4), (4, 4), (4, 4), (4, 2), (3, 4), (4, 4), (0, 1), (0, 4), (1, 0), (4, 0), (0, 1), (0, 4), (3, 2), (0, 1), (0, 4), (3, 3), (4, 3), (0, 1), (1, 0), (1, 4), (4, 1), (1, 0), (1, 4), (3, 2), (1, 0), (1, 4), (3, 3), (4, 3), (1, 0), (2, 4), (4, 0), (0, 1), (2, 4), (4, 1), (2, 4), (3, 2), (2, 4), (3, 3), (4, 3), (1, 0), (3, 2), (3, 3), (4, 0), (0, 1), (3, 2), (3, 3), (4, 1), (0, 4), (1, 4), (2, 4), (3, 2), (3, 3), (3, 2), (4, 0), (4, 1), (4, 3), (0, 4), (1, 4), (2, 4), (4, 0), (4, 1), (4, 3), (1, 0), (3, 3), (1, 0), (3, 2)]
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

def INP2P : List ℕ := [(1128236402608563 * 1152921504606846976 + 2047), (362544176644861956 * 1152921504606846976 + 4192256), (4512397138067456 * 1152921504606846976 + 8585740288), (720699964540453440 * 1152921504606846976 + 288300736305954816), (64036729880855560 * 1152921504606846976 + 864620759710957568), (369435984263417868 * 1152921504606846976 + 128878379023), (18297110604564625 * 1152921504606846976 + 2061819213824), (576549005828423744 * 1152921504606846976 + 145170720044056688), (180742709981480448 * 1152921504606846976 + 7520126848), (7896693928960290 * 1152921504606846976 + 1007748586345070592)]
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
lemma hGOAL_eq : enc (rows2P.map (fun p => (21609933 : ℕ).testBit (5 * p.1.val + p.2.val))) = M60 := by decide +kernel





namespace Restriction

variable {α β : Type} [DecidableEq α] [DecidableEq β]
variable {B : α → α → Finset α} {U : α → Finset α} {g : α}

theorem build_avail {b : Nat} {s t : Finset α} (h : build B U g b s) (st : s ⊆ t) :
    build B U g b t := by
  induction b generalizing s t with
  | zero => exact st h
  | succ b ih =>
    rcases h with old | ⟨a,ha,b,hb,ab,z,hz,h⟩ | ⟨a,ha,z,hz,h⟩
    · exact Or.inl (ih old st)
    · exact Or.inr (Or.inl ⟨a,st ha,b,st hb,ab,z,hz,ih h (Finset.insert_subset_insert _ st)⟩)
    · exact Or.inr (Or.inr ⟨a,st ha,z,hz,ih h (Finset.insert_subset_insert _ st)⟩)

def avail (f : α → β) (constants : Finset β) (s : Finset α) : Finset β :=
  s.image f ∪ constants

def count (f : α → β) (constants : Finset β) (s : Finset α) : Nat :=
  (s.filter (fun x => f x ∈ constants)).card

theorem count_insert_le (f : α → β) (C : Finset β) (x : α) (s : Finset α) :
    count f C (insert x s) ≤ count f C s + (if f x ∈ C then 1 else 0) := by
  unfold count
  by_cases h : f x ∈ C
  · simpa [Finset.filter_insert,h] using (Finset.card_insert_le x (s.filter (fun u => f u ∈ C)))
  · simp [Finset.filter_insert,h]

theorem count_insert (f : α → β) (C : Finset β) (x : α) (s : Finset α) (h : x ∉ s) :
    count f C (insert x s) = count f C s + (if f x ∈ C then 1 else 0) := by
  unfold count
  by_cases hx : f x ∈ C
  · have no : x ∉ s.filter (fun u => f u ∈ C) := by simp [h]
    simp [Finset.filter_insert,hx,Finset.card_insert_of_notMem no]
  · simp [Finset.filter_insert,hx]

theorem avail_insert (f : α → β) (C : Finset β) (x : α) (s : Finset α) :
    avail f C (insert x s) = insert (f x) (avail f C s) := by
  ext y; simp [avail, or_assoc]

theorem avail_mem {f : α → β} {C : Finset β} {x : α} {s : Finset α} (h : x ∈ s) :
    f x ∈ avail f C s := Finset.mem_union_left _ (Finset.mem_image_of_mem _ h)

theorem avail_mono (f : α → β) (C : Finset β) {s t : Finset α} (h : s ⊆ t) :
    avail f C s ⊆ avail f C t := by
  intro x hx
  rcases Finset.mem_union.mp hx with hl | hr
  · rcases Finset.mem_image.mp hl with ⟨z,hz,rfl⟩;exact avail_mem (h hz)
  · exact Finset.mem_union_right _ hr

theorem gate_elimination (f : α → β) (C : Finset β)
    (B' : β → β → Finset β) (U' : β → Finset β)
    (goal : f g ∉ C)
    (both : ∀ a b, ∀ z ∈ B a b, f a ∈ C → f b ∈ C → f z ∈ C)
    (bin : ∀ a b, ∀ z ∈ B a b,
      f z ∈ C ∨ f z = f a ∨ f z = f b ∨
      (f a ∉ C ∧ f b ∉ C ∧ f a ≠ f b ∧ f z ∈ B' (f a) (f b)))
    (un : ∀ a, ∀ z ∈ U a,
      f z ∈ C ∨ f z = f a ∨ (f a ∉ C ∧ f z ∈ U' (f a)))
    {k : Nat} {s : Finset α} (h : live B U g k s) :
    ∃ b : Nat, b + count f C s ≤ k ∧ build B' U' (f g) b (avail f C s) := by
  induction k generalizing s with
  | zero =>
    change s = {g} at h; subst s
    exact ⟨0,by simp [count, goal],avail_mem (Finset.mem_singleton_self g)⟩
  | succ k ih =>
    rcases h with old | ⟨a,ha,b,hb,_,z,hz,hout,r,hs,tail⟩ | ⟨a,ha,z,hz,hout,r,hs,tail⟩
    · obtain ⟨b,hle,proof⟩ := ih old
      exact ⟨b, by omega,proof⟩
    · obtain ⟨d,hd,proof⟩ := ih tail
      have hzout : z ∉ r := fun hz' => hout (by rw [hs]; simp [hz'])
      have rh : r ⊆ s := by intro x hx;rw [hs];simp [hx]
      have lift : avail f C (insert z r) ⊆ insert (f z) (avail f C s) := by
        rw [avail_insert]; exact Finset.insert_subset_insert _ (avail_mono f C rh)
      have ca := count_insert_le f C a (insert b r)
      have cb := count_insert_le f C b r
      have cz := count_insert f C z r hzout
      rw [← hs] at ca
      have le1 : count f C s ≤ count f C (insert z r) + 1 := by
        by_cases hA : f a ∈ C <;> by_cases hB : f b ∈ C
        · have hZ := both a b z hz hA hB; simp only [hA,hB,hZ,if_true] at ca cb cz;omega
        · by_cases hZ : f z ∈ C <;> simp_all only [if_true,if_false] <;> omega
        · by_cases hZ : f z ∈ C <;> simp_all only [if_true,if_false] <;> omega
        · by_cases hZ : f z ∈ C <;> simp_all only [if_true,if_false] <;> omega
      have free (v : f z ∈ avail f C s) :
          ∃ b : Nat, b + count f C s ≤ k + 1 ∧ build B' U' (f g) b (avail f C s) :=
        ⟨d,by omega,build_avail proof ((Finset.insert_eq_of_mem v) ▸ lift)⟩
      rcases bin a b z hz with c | x | y | hard
      · exact free (Finset.mem_union_right _ c)
      · exact free (x ▸ avail_mem ha)
      · exact free (y ▸ avail_mem hb)
      · have le0 : count f C s ≤ count f C (insert z r) := by
          have hA := hard.1;have hB := hard.2.1
          by_cases hZ : f z ∈ C <;> simp_all only [if_true,if_false] <;> omega
        exact ⟨d+1,by omega,Or.inr (Or.inl ⟨f a,avail_mem ha,f b,avail_mem hb,hard.2.2.1,
          f z,hard.2.2.2,build_avail proof lift⟩)⟩
    · obtain ⟨d,hd,proof⟩ := ih tail
      have hzout : z ∉ r := fun hz' => hout (by rw [hs]; simp [hz'])
      have rh : r ⊆ s := by intro x hx;rw [hs];simp [hx]
      have lift : avail f C (insert z r) ⊆ insert (f z) (avail f C s) := by
        rw [avail_insert];exact Finset.insert_subset_insert _ (avail_mono f C rh)
      have ca := count_insert_le f C a r
      have cz := count_insert f C z r hzout
      rw [← hs] at ca
      have le1 : count f C s ≤ count f C (insert z r) + 1 := by
        by_cases hA : f a ∈ C <;> by_cases hZ : f z ∈ C <;> simp_all only [if_true,if_false] <;> omega
      have free (v : f z ∈ avail f C s) :
          ∃ b : Nat, b + count f C s ≤ k + 1 ∧ build B' U' (f g) b (avail f C s) :=
        ⟨d,by omega,build_avail proof ((Finset.insert_eq_of_mem v) ▸ lift)⟩
      rcases un a z hz with c | x | hard
      · exact free (Finset.mem_union_right _ c)
      · exact free (x ▸ avail_mem ha)
      · have le0 : count f C s ≤ count f C (insert z r) := by
          have hA := hard.1
          by_cases hZ : f z ∈ C <;> simp_all only [if_true,if_false] <;> omega
        exact ⟨d+1,by omega,Or.inr (Or.inr ⟨f a,avail_mem ha,f z,hard.2,build_avail proof lift⟩)⟩

end Restriction

namespace Restriction
variable {ι : Type} [Fintype ι] [DecidableEq ι]
abbrev Truth (ι : Type) := ι → Bool
def low : Truth ι := fun _ => false
def high : Truth ι := fun _ => true
def conjunction (a b : Truth ι) : Truth ι := fun i => a i && b i
def disjunction (a b : Truth ι) : Truth ι := fun i => a i || b i
def negation (a : Truth ι) : Truth ι := fun i => !a i
def consts : Finset (Truth ι) := {low, high}
def binary (a b : Truth ι) : Finset (Truth ι) := {conjunction a b, disjunction a b}
def unary (a : Truth ι) : Finset (Truth ι) := {negation a}
def restrictBits (loc : ι → Nat) (w : Nat) : Truth ι := fun i => w.testBit (loc i)

theorem conjunction_low_left (a : Truth ι) : conjunction low a = low := by funext i;simp [conjunction,low]
theorem conjunction_low_right (a : Truth ι) : conjunction a low = low := by funext i;simp [conjunction,low]
theorem conjunction_high_left (a : Truth ι) : conjunction high a = a := by funext i;simp [conjunction,high]
theorem conjunction_high_right (a : Truth ι) : conjunction a high = a := by funext i;simp [conjunction,high]
theorem disjunction_low_left (a : Truth ι) : disjunction low a = a := by funext i;simp [disjunction,low]
theorem disjunction_low_right (a : Truth ι) : disjunction a low = a := by funext i;simp [disjunction,low]
theorem disjunction_high_left (a : Truth ι) : disjunction high a = high := by funext i;simp [disjunction,high]
theorem disjunction_high_right (a : Truth ι) : disjunction a high = high := by funext i;simp [disjunction,high]
theorem conjunction_self (a : Truth ι) : conjunction a a = a := by funext i;simp [conjunction]
theorem disjunction_self (a : Truth ι) : disjunction a a = a := by funext i;simp [disjunction]

theorem bool_cc {a b z : Truth ι} (hz : z ∈ binary a b) (ha : a ∈ consts) (hb : b ∈ consts) :
    z ∈ consts := by
  simp only [binary, consts, Finset.mem_insert, Finset.mem_singleton] at *
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> rcases hz with rfl|rfl <;>
    simp [conjunction_low_left,conjunction_high_left,disjunction_low_left,disjunction_high_left]

theorem bool_bin {a b z : Truth ι} (hz : z ∈ binary a b) :
    z ∈ consts ∨ z = a ∨ z = b ∨ (a ∉ consts ∧ b ∉ consts ∧ a ≠ b ∧ z ∈ binary a b) := by
  by_cases ha : a ∈ consts
  · simp only [consts,Finset.mem_insert,Finset.mem_singleton] at ha
    simp only [binary, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases ha with rfl|rfl <;> rcases hz with rfl|rfl <;>
      simp [consts,conjunction_low_left,conjunction_high_left,disjunction_low_left,disjunction_high_left]
  by_cases hb : b ∈ consts
  · simp only [consts,Finset.mem_insert,Finset.mem_singleton] at hb
    simp only [binary, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hb with rfl|rfl <;> rcases hz with rfl|rfl <;>
      simp [consts,conjunction_low_right,conjunction_high_right,disjunction_low_right,disjunction_high_right]
  by_cases ab : a = b
  · subst b
    simp only [binary,Finset.mem_insert,Finset.mem_singleton,conjunction_self,disjunction_self,or_self] at hz
    exact Or.inr (Or.inl hz)
  exact Or.inr (Or.inr (Or.inr ⟨ha,hb,ab,hz⟩))

theorem bool_un {a z : Truth ι} (hz : z ∈ unary a) :
    z ∈ consts ∨ z = a ∨ (a ∉ consts ∧ z ∈ unary a) := by
  by_cases ha : a ∈ consts
  · left
    have he : z = negation a := Finset.mem_singleton.mp hz
    rcases Finset.mem_insert.mp ha with rfl|h
    · exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr he)
    · have := Finset.mem_singleton.mp h;subst a;exact Finset.mem_insert.mpr (Or.inl he)
  exact Or.inr (Or.inr ⟨ha,hz⟩)

theorem bits_bin (loc : ι → Nat) {a b z} (hz : z ∈ bopP a b) :
    restrictBits loc z ∈ binary (restrictBits loc a) (restrictBits loc b) := by
  rcases Finset.mem_insert.mp (Finset.mem_filter.mp hz).1 with rfl | hh
  · apply Finset.mem_insert.mpr;left;funext i;simp [restrictBits,conjunction,Nat.testBit_land]
  · have e := Finset.mem_singleton.mp hh;subst z
    apply Finset.mem_insert_of_mem;apply Finset.mem_singleton.mpr;funext i;simp [restrictBits,disjunction,Nat.testBit_lor]

theorem bits_un (loc : ι → Nat) (bound : ∀ i, loc i < 2*P) {a z} (hz : z ∈ uopP a) :
    restrictBits loc z ∈ unary (restrictBits loc a) := by
  unfold uopP at hz;split at hz
  · have he := Finset.mem_singleton.mp (Finset.mem_filter.mp hz).1;subst z
    apply Finset.mem_singleton.mpr;funext i;simp [restrictBits,negation,Nat.testBit_xor,testBit_M2,bound]
  · simp at hz

theorem boolean_gate_elimination (loc : ι → Nat) (bound : ∀ i, loc i < 2*P)
    (goal : restrictBits loc M60 ∉ consts) {k s} (h : live bopP uopP M60 k s) :
    ∃ b : Nat, b + count (restrictBits loc) consts s ≤ k ∧
      build binary unary (restrictBits loc M60) b (avail (restrictBits loc) consts s) :=
  gate_elimination (restrictBits loc) consts binary unary goal
    (fun _ _ _ hz => bool_cc (bits_bin loc hz)) (fun _ _ _ hz => bool_bin (bits_bin loc hz))
    (fun _ _ hz => bool_un (bits_un loc bound hz)) h

end Restriction

namespace Ternary

def binary (a b : ℕ) : Finset ℕ := {a &&& b, a ||| b}
def unary (a : ℕ) : Finset ℕ := {a ^^^ 255}
def raw : List ℕ := [0,255,170,204,240]

def edges (ws : List ℕ) : List ℕ :=
  ws.flatMap (fun a => (a ^^^ 255) :: ws.flatMap (fun b => [a &&& b,a ||| b]))

theorem from_bin {a b z : ℕ} {ws : List ℕ} (ha : a ∈ ws) (hb : b ∈ ws) (hg : z ∈ binary a b) :
    z ∈ edges ws := by
  apply List.mem_flatMap.mpr
  refine ⟨a, ha, List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨b, hb, ?_⟩)⟩
  simpa [binary] using hg

theorem from_un {a z : ℕ} {ws : List ℕ} (ha : a ∈ ws) (hg : z ∈ unary a) : z ∈ edges ws := by
  obtain rfl := Finset.mem_singleton.mp hg
  exact List.mem_flatMap.mpr ⟨a,ha,by simp⟩

def good (mask : ℕ) : ℕ → List ℕ → Bool
  | 0, ws => ws.all mask.testBit
  | k+1, ws => good mask k ws &&
    (edges ws).all (fun z => ws.contains z || good mask k (z :: ws))

theorem good_sound {mask target : ℕ} (k : ℕ) (ws : List ℕ) (h : good mask k ws = true)
    (b : build binary unary target k ws.toFinset) : mask.testBit target = true := by
  induction k generalizing ws with
  | zero =>
    change target ∈ ws.toFinset at b
    exact List.all_eq_true.mp h target (List.mem_toFinset.mp b)
  | succ k ih =>
    simp only [good, Bool.and_eq_true, List.all_eq_true] at h
    have next : ∀ z ∈ edges ws, build binary unary target k (insert z ws.toFinset) → mask.testBit target = true := by
      intro z hz hb
      by_cases hm : z ∈ ws
      · rw [Finset.insert_eq_of_mem (List.mem_toFinset.mpr hm)] at hb
        exact ih ws h.1 hb
      · have hzok := h.2 z hz
        simp [hm] at hzok
        exact ih (z::ws) hzok (by simpa using hb)
    rcases b with skip | ⟨a, ha, b, hb, _, z, hg, ht⟩ | ⟨a, ha, z, hg, ht⟩
    · exact ih ws h.1 skip
    · exact next z (from_bin (List.mem_toFinset.mp ha) (List.mem_toFinset.mp hb) hg) ht
    · exact next z (from_un (List.mem_toFinset.mp ha) hg) ht

theorem lift_build {α β : Type} [DecidableEq α] [DecidableEq β]
    (up : α → β) (B : α → α → Finset α) (U : α → Finset α) (b : β → β → Finset β) (u : β → Finset β)
    (hb : ∀ x y v, v ∈ b (up x) (up y) → ∃ w ∈ B x y, up w = v)
    (hu : ∀ x v, v ∈ u (up x) → ∃ w ∈ U x, up w = v)
    {k : ℕ} {t : β} {s : Finset β} (h : build b u t k s) {av : Finset α}
    (hs : s ⊆ av.image up) : ∃ g, up g = t ∧ build B U g k av := by
  induction k generalizing s av with
  | zero =>
    obtain ⟨a,ha,he⟩ := Finset.mem_image.mp (hs h)
    exact ⟨a,he,ha⟩
  | succ k ih =>
    rcases h with skip | ⟨x, hx, y, hy, hxy, z, hz, ht⟩ | ⟨x, hx, z, hz, ht⟩
    · obtain ⟨g,hg,hh⟩ := ih skip hs; exact ⟨g,hg,Or.inl hh⟩
    · obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp (hs hx)
      obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp (hs hy)
      obtain ⟨v,hv,rfl⟩ := hb a c z hz
      have hh : insert (up v) s ⊆ (insert v av).image up := by
        rw [Finset.image_insert]; exact Finset.insert_subset_insert _ hs
      obtain ⟨g,hg,hh⟩ := ih ht hh
      exact ⟨g,hg,Or.inr (Or.inl ⟨a,ha,c,hc,fun he => hxy (congrArg up he),v,hv,hh⟩)⟩
    · obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp (hs hx)
      obtain ⟨v,hv,rfl⟩ := hu a z hz
      have hh : insert (up v) s ⊆ (insert v av).image up := by
        rw [Finset.image_insert]; exact Finset.insert_subset_insert _ hs
      obtain ⟨g,hg,hh⟩ := ih ht hh
      exact ⟨g,hg,Or.inr (Or.inr ⟨a,ha,v,hv,hh⟩)⟩

end Ternary

namespace Four

def catalogue : ℕ → List ℕ
  | 0 => [65527]
  | 1 => [59379, 59381, 61299, 61301]
  | 2 => [41953, 42101, 42469, 42609, 42821, 42849, 44593, 44629, 49779, 50147, 50657, 50801, 50979, 51041, 52787, 52817]
  | 3 => [33329, 33377, 33569, 33873, 33889, 34113, 34337, 34369, 41009, 41057, 41729, 42405, 42497, 43605, 49233, 49249, 50115, 50433, 50689, 52275]
  | _ => []

def sub (x y : ℕ) : Bool := Nat.beq (x &&& y) x
def mark (w x : ℕ) : ℕ := w ||| 2^x
def digits (w : ℕ) : List ℕ := (List.range 16).filter w.testBit
def box (w : ℕ) : Finset ℕ := (digits w).toFinset
def bad (k w : ℕ) : Bool := (catalogue k).any (sub w)
def plus (a : ℕ) : Finset ℕ := {a ^^^ 15}

theorem sub_mem {w v a : ℕ} (h : sub w v = true) (ha : w.testBit a = true) :
    v.testBit a = true := by
  have he := congrArg (fun t : ℕ => t.testBit a) (Nat.beq_eq.mp h)
  simpa [Nat.testBit_land, ha] using he

theorem digit_iff {a w : ℕ} : a ∈ digits w ↔ a < 16 ∧ w.testBit a = true := by simp [digits]
theorem boxed {a w : ℕ} : a ∈ box w ↔ a < 16 ∧ w.testBit a = true := by simp [box, digit_iff]
theorem box_sub {w v : ℕ} (h : sub w v = true) : box w ⊆ box v := by
  intro a ha
  obtain ⟨hlt, ht⟩ := boxed.mp ha
  exact boxed.mpr ⟨hlt,sub_mem h ht⟩

theorem add_box {w z : ℕ} (hz : z < 16) : insert z (box w) ⊆ box (mark w z) := by
  intro a ha
  rw [boxed]
  rcases Finset.mem_insert.mp ha with rfl | hs
  · exact ⟨hz,by simp [mark, Nat.testBit_lor, Nat.testBit_two_pow]⟩
  · obtain ⟨hlt,ht⟩ := boxed.mp hs
    exact ⟨hlt,by simp [mark,Nat.testBit_lor,ht]⟩

def successors (k w : ℕ) : Bool :=
  bad k w && (digits w).all (fun a => bad k (mark w (a ^^^ 15)) &&
    (digits w).all (fun b => bad k (mark w (a &&& b)) && bad k (mark w (a ||| b))))

def levels : ℕ → Bool
  | 0 => (catalogue 0).all fun w => !w.testBit 3
  | k+1 => (catalogue (k+1)).all fun w => successors k w

set_option maxHeartbeats 0 in
theorem hlevels : ∀ k ∈ List.range 4, levels k = true := by decide +kernel

theorem excluded (k : ℕ) (hk : k < 4) {v : ℕ} (hv : v ∈ catalogue k)
    {av : Finset ℕ} (hin : av ⊆ box v) : ¬ build Ternary.binary plus 3 k av := by
  intro hb
  have ok := hlevels k (List.mem_range.mpr hk)
  induction k generalizing v av with
  | zero =>
    have hx : v.testBit 3 = false := by simpa using List.all_eq_true.mp ok v hv
    exact Bool.noConfusion ((boxed.mp (hin hb)).2.symm.trans hx)
  | succ k ih =>
    have hvok : successors k v = true := List.all_eq_true.mp ok v hv
    simp only [successors, Bool.and_eq_true, List.all_eq_true] at hvok
    have rel {q : ℕ} {ss : Finset ℕ} (hq : bad k q = true) (hss : ss ⊆ box q) :
        ¬ build Ternary.binary plus 3 k ss := by
      obtain ⟨mm,hmm,subm⟩ := List.any_eq_true.mp hq
      intro hu
      exact ih (by omega) hmm (hss.trans (box_sub subm)) hu (hlevels k (List.mem_range.mpr (by omega)))
    rcases hb with skip | ⟨a,ha,b,hb,_,z,hz,hh⟩ | ⟨a,ha,z,hz,hh⟩
    · exact rel hvok.1 hin skip
    · have aa := hin ha
      have bb := hin hb
      have h1 := ((hvok.2 a (List.mem_toFinset.mp aa)).2 b (List.mem_toFinset.mp bb))
      have al := (boxed.mp aa).1
      have bl := (boxed.mp bb).1
      have step (z : ℕ) (hlt : z < 16) (hzbad : bad k (mark v z) = true) :
          ¬ build Ternary.binary plus 3 k (insert z av) :=
        rel hzbad ((Finset.insert_subset_insert _ hin).trans (add_box hlt))
      rcases (show z = (a &&& b) ∨ z = (a ||| b) by simpa [Ternary.binary] using hz) with h | h
      · apply step _ ((Nat.and_le_left ..).trans_lt al) h1.1; simpa [h] using hh
      · apply step _ (show (a ||| b) < 2^4 from Nat.or_lt_two_pow al bl) h1.2; simpa [h] using hh
    · obtain rfl := Finset.mem_singleton.mp hz
      have aa := hin ha
      have small : a ^^^ 15 < 2^4 := Nat.xor_lt_two_pow (boxed.mp aa).1 (by decide)
      exact rel (hvok.2 a (List.mem_toFinset.mp aa)).1
        ((Finset.insert_subset_insert _ hin).trans (add_box small)) hh

theorem bad_blocks {k w : ℕ} {av : Finset ℕ} (hk : k < 4) (h : bad k w = true)
    (hav : av ⊆ box w) : ¬ build Ternary.binary plus 3 k av := by
  obtain ⟨v,hv,hs⟩ := List.any_eq_true.mp h
  exact excluded k hk hv (hav.trans (box_sub hs))

end Four

namespace Four
open Restriction

def code (v : Truth (Fin 4)) : ℕ :=
  (v 0).toNat + 2*((v 1).toNat + 2*((v 2).toNat + 2*(v 3).toNat))

theorem code_injective : ∀ a b : Truth (Fin 4), code a = code b → a = b := by decide +kernel
theorem code_conj : ∀ a b : Truth (Fin 4), code (conjunction a b) = (code a &&& code b) := by decide +kernel
theorem code_disj : ∀ a b : Truth (Fin 4), code (disjunction a b) = (code a ||| code b) := by decide +kernel
theorem code_neg : ∀ a : Truth (Fin 4), code (negation a) = (code a ^^^ 15) := by decide +kernel
theorem code_lt : ∀ a : Truth (Fin 4), code a < 16 := by decide +kernel
theorem code_const : ∀ a : Truth (Fin 4), a ∈ consts ↔ code a = 0 ∨ code a = 15 := by decide +kernel

theorem encode_build {b : ℕ} {s : Finset (Truth (Fin 4))} {g : Truth (Fin 4)}
    (h : build Restriction.binary Restriction.unary g b s) :
    build Ternary.binary plus (code g) b (s.image code) := by
  induction b generalizing s with
  | zero => exact Finset.mem_image_of_mem code h
  | succ b ih =>
    rcases h with skip | ⟨a,ha,b,hb,hab,z,hz,ht⟩ | ⟨a,ha,z,hz,ht⟩
    · exact Or.inl (ih skip)
    · refine Or.inr (Or.inl ⟨code a,Finset.mem_image_of_mem _ ha,code b,Finset.mem_image_of_mem _ hb,
          fun he => hab (code_injective a b he),code z,?_,?_⟩)
      · rcases Finset.mem_insert.mp hz with rfl | hs
        · simp [Ternary.binary, code_conj]
        · obtain rfl := Finset.mem_singleton.mp hs
          simp [Ternary.binary, code_disj]
      · simpa using ih ht
    · refine Or.inr (Or.inr ⟨code a,Finset.mem_image_of_mem _ ha,code z,?_,?_⟩)
      · obtain rfl := Finset.mem_singleton.mp hz
        simp [plus,code_neg]
      · simpa using ih ht

structure Quad where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ

def loc (q : Quad) : Fin 4 → ℕ := ![q.a,q.b,q.c,q.d]
def sample (q : Quad) (w : ℕ) : ℕ :=
  (w.testBit q.a).toNat + 2*((w.testBit q.b).toNat + 2*((w.testBit q.c).toNat + 2*(w.testBit q.d).toNat))

theorem code_sample (q : Quad) (w : ℕ) : code (restrictBits (loc q) w) = sample q w := rfl

def stamped (q : Quad) : List ℕ → ℕ
  | [] => 32769
  | w :: ws => mark (stamped q ws) (sample q w)

theorem one_seen {q : Quad} {w : ℕ} {ws : List ℕ} (hm : w ∈ ws) :
    (stamped q ws).testBit (sample q w) = true := by
  induction ws with
  | nil => simp at hm
  | cons v vs ih =>
    rcases List.mem_cons.mp hm with rfl | h
    · simp [stamped,mark,Nat.testBit_lor,Nat.testBit_two_pow]
    · simp [stamped,mark,Nat.testBit_lor,ih h]

theorem constants_seen (q : Quad) (ws : List ℕ) :
    (stamped q ws).testBit 0 = true ∧ (stamped q ws).testBit 15 = true := by
  induction ws with
  | nil => change (32769 : ℕ).testBit 0 = true ∧ (32769 : ℕ).testBit 15 = true; decide
  | cons v vs ih => simp only [stamped,mark,Nat.testBit_lor,ih.1,ih.2,Bool.true_or,and_self]

def constant (q : Quad) (w : ℕ) : Bool := let s := sample q w; (s == 0) || (s == 15)

theorem count_code {q : Quad} {ws : List ℕ} (hn : ws.Nodup) :
    count (restrictBits (loc q)) consts ws.toFinset = (ws.filter (constant q)).length := by
  have he : (ws.toFinset.filter fun x => restrictBits (loc q) x ∈ consts) =
      (ws.filter (constant q)).toFinset := by
    ext w; simp [code_const, code_sample, constant]
  rw [count,he,List.toFinset_card_of_nodup (hn.filter _)]

theorem available_code (q : Quad) (ws : List ℕ) :
    (avail (restrictBits (loc q)) consts ws.toFinset).image code ⊆ box (stamped q ws) := by
  intro v hv
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hv
  apply boxed.mpr; refine ⟨code_lt p,?_⟩
  rcases Finset.mem_union.mp hp with hg | hc
  · obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hg
    rw [code_sample]
    exact one_seen (List.mem_toFinset.mp hw)
  · rcases (code_const p).mp hc with h | h
    · rw [h]; exact (constants_seen q ws).1
    · rw [h]; exact (constants_seen q ws).2

def reject (q : Quad) (k : ℕ) (ws : List ℕ) : Bool :=
  let c := (ws.filter (constant q)).length
  (k < c) || bad (k-c) (stamped q ws)

theorem reject_sound {q : Quad} (hi : ∀ i, loc q i < 2*P)
    (hg : sample q M60 = 3) {k : ℕ} {ws : List ℕ} (hn : ws.Nodup)
    (hl : live bopP uopP M60 k ws.toFinset) : reject q k ws = false := by
  have ht : restrictBits (loc q) M60 ∉ consts := by
    intro hh; rcases (code_const _).mp hh with h | h <;> rw [code_sample,hg] at h <;> contradiction
  obtain ⟨b,hb,run⟩ := boolean_gate_elimination (loc q) hi ht hl
  rw [count_code hn] at hb
  have hrun := encode_build run
  rw [code_sample,hg] at hrun
  unfold reject
  simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, not_lt]
  refine ⟨by omega,?_⟩
  generalize he : k - (List.filter (constant q) ws).length = e
  by_cases h : e < 4
  · cases g : bad e (stamped q ws) with
    | false => rfl
    | true => exact False.elim (bad_blocks h g (available_code q ws) (build_mono hrun (by omega)))
  · obtain ⟨m,rfl⟩ : ∃ m, e = m+4 := ⟨e-4,by omega⟩
    rfl

end Four

namespace Four

def Valid (q : Quad) : Prop := (∀ i, loc q i < 2*P) ∧ sample q M60 = 3
instance (q : Quad) : Decidable (Valid q) := by unfold Valid; infer_instance

def sweep (q : Quad) : List ℕ → ℕ → ℕ → (ℕ → ℕ → Bool) → Bool
  | [], c, m, f => f c m
  | x::xs, c, m, f => frcT (sample q x) (fun v =>
    Bool.rec (frcT (mark m v) (fun h => sweep q xs c h f)) (sweep q xs (c+1) m f)
      ((v == 0) || (v == 15)))

theorem mark_fixed {m v : ℕ} (hm : m.testBit v = true) : mark m v = m := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [mark,Nat.testBit_lor,Nat.testBit_two_pow]
  by_cases he : j = v
  · subst j; simp [hm]
  · simp [Ne.symm he]

theorem sweep_eq (q : Quad) (ws : List ℕ) (c m : ℕ) (f : ℕ → ℕ → Bool)
    (h0 : m.testBit 0 = true) (hF : m.testBit 15 = true) :
    sweep q ws c m f = f (c+(ws.filter (constant q)).length) (m ||| stamped q ws) := by
  induction ws generalizing c m with
  | nil =>
    simp only [sweep,List.filter_nil,List.length_nil,Nat.add_zero,stamped]
    have he : (32769 : ℕ) = (2^0 ||| 2^15) := by decide
    rw [he,← Nat.or_assoc,show m ||| 2^0 = m from mark_fixed h0,
      show m ||| 2^15 = m from mark_fixed hF]
  | cons x xs ih =>
    rw [sweep,frcT_eq]
    by_cases hh : sample q x = 0 ∨ sample q x = 15
    · have hv : ((sample q x == 0) || (sample q x == 15)) = true := by simpa using hh
      have hc : constant q x = true := by simpa [constant] using hh
      have hmark : mark m (sample q x) = m := by rcases hh with h | h; exact h ▸ mark_fixed h0; exact h ▸ mark_fixed hF
      simp only [hv,ih _ _ h0 hF, List.filter_cons_of_pos hc,List.length_cons,stamped]
      rw [show m ||| mark (stamped q xs) (sample q x) = mark m (sample q x) ||| stamped q xs by
        simp only [mark,Nat.or_left_comm,Nat.or_assoc,Nat.or_comm]]
      rw [hmark]; congr 1; omega
    · have hv : ((sample q x == 0) || (sample q x == 15)) = false := by simpa using hh
      have hc : constant q x = false := by simpa [constant] using hh
      have f0 : (mark m (sample q x)).testBit 0 = true := by simp only [mark,Nat.testBit_lor,h0,Bool.true_or]
      have fF : (mark m (sample q x)).testBit 15 = true := by simp only [mark,Nat.testBit_lor,hF,Bool.true_or]
      simp only [hv,frcT_eq,ih _ _ f0 fF,List.filter_cons_of_neg (by simpa using hc : ¬ constant q x = true),stamped]
      simp only [mark,Nat.or_left_comm,Nat.or_assoc,Nat.or_comm]

def block (q : Quad) (k : ℕ) (ws : List ℕ) : Bool :=
  sweep q ws 0 32769 (fun c m => decide (k < c) || bad (k-c) m)

theorem block_eq (q : Quad) (k : ℕ) (ws : List ℕ) : block q k ws = reject q k ws := by
  unfold block
  rw [sweep_eq _ _ _ _ _ (by decide) (by decide)]
  have hsize : 32769 ||| stamped q ws = stamped q ws := by
    obtain ⟨h0,hF⟩ := constants_seen q ws
    rw [Nat.or_comm,show (32769 : ℕ) = (2^0 ||| 2^15) by decide,← Nat.or_assoc,
      show stamped q ws ||| 2^0 = _ from mark_fixed h0,
      show stamped q ws ||| 2^15 = _ from mark_fixed hF]
  simp [hsize,reject]

structure Packed where
  q : Quad
  mask : ℕ
  target : ℕ

def costFilter (f : Packed) : List ℕ → ℕ → Bool
  | [], _ => true
  | w :: ws, room =>
    frcT (Nat.land w f.mask) (fun a =>
      Bool.rec
        (Bool.rec (match room with
          | 0 => false
          | b+1 => costFilter f ws b)
          (costFilter f ws room) (Nat.beq a 0 || Nat.beq a f.mask))
        false (Nat.beq a f.target))

def guarded (f : Packed) (k : ℕ) (ws : List ℕ) : Bool :=
  Bool.rec false (block f.q k ws) (costFilter f ws (len ws+3-k))

def cut1 (fs : List Packed) : ℕ → List ℕ → Bool :=
  Nat.rec (motive := fun _ => List ℕ → Bool) reach1 (fun j rest ws =>
    Bool.rec (stepF (j+1) rest ws) false
      (Nat.ble (j+2) (len ws+1) && fs.any (fun f => guarded f (j+2) ws)))

def cut (fs : List Packed) : ℕ → List ℕ → Bool
  | 0, ws => isGoal ws
  | k+1, ws => cut1 fs k ws

theorem cut_complete (fs : List Packed) (ok : fs.all (fun f => decide (Valid f.q)) = true) :
    ∀ k ws, ws.Nodup → live bopP uopP M60 k ws.toFinset → cut fs k ws = true := by
  intro k; induction k with
  | zero => intro ws hn h; simp [cut,isGoal_eq,singleton_list hn h]
  | succ k ih =>
    cases k with
    | zero => exact fun ws nd h => reach1_complete nd h
    | succ k =>
      intro ws nd h
      change Bool.rec (motive := fun _ => Bool) (stepF (k+1) (cut fs (k+1)) ws) false
        (Nat.ble (k+2) (len ws+1) && fs.any (fun f => guarded f (k+2) ws)) = true
      have hno : fs.any (fun f => guarded f (k+2) ws) = false := by
        cases e : fs.any (fun f => guarded f (k+2) ws) with
        | false => rfl
        | true =>
          obtain ⟨q,hq,hb⟩ := List.any_eq_true.mp e
          have hval : Valid q.q := of_decide_eq_true (List.all_eq_true.mp ok q hq)
          unfold guarded at hb
          rw [block_eq q.q, reject_sound hval.1 hval.2 nd h] at hb
          have hv (v : Bool) : Bool.rec (motive := fun _ => Bool) false false v = false := by cases v <;> rfl
          rw [hv] at hb
          contradiction
      rw [hno, Bool.and_false]
      change stepF (k+1) (cut fs (k+1)) ws = true
      rw [stepF_eq,Bool.or_eq_true]
      by_cases hg : ws = [M60]
      · exact Or.inl (by simp [hg])
      · obtain ⟨c,hc,nc,lc⟩ := step_kidsL nd h hg
        exact Or.inr (List.any_eq_true.mpr ⟨c,hc,ih c nc lc⟩)

end Four
open Four
def boxes : List Packed := [⟨⟨0,11,60,62⟩,5764607523034236929,2049⟩,
⟨⟨28,41,83,66⟩,(8388672*1152921504606846976+2199291691008),2199291691008⟩,
⟨⟨7,37,60,69⟩,(513*1152921504606846976+137438953600),137438953600⟩,
⟨⟨25,50,83,74⟩,(8404992*1152921504606846976+1125899940397056),1125899940397056⟩,
⟨⟨18,33,62,69⟩,(516*1152921504606846976+8590196736),8590196736⟩,
⟨⟨33,46,66,63⟩,(72*1152921504606846976+70377334112256),70377334112256⟩,
⟨⟨7,50,61,70⟩,(1026*1152921504606846976+1125899906842752),1125899906842752⟩,
⟨⟨22,50,83,63⟩,(8388616*1152921504606846976+1125899911036928),1125899911036928⟩,
⟨⟨11,25,61,63⟩,(10*1152921504606846976+33556480),33556480⟩,
⟨⟨18,50,73,70⟩,(9216*1152921504606846976+1125899907104768),1125899907104768⟩,
⟨⟨30,41,83,69⟩,(8389120*1152921504606846976+2200096997376),2200096997376⟩,
⟨⟨4,37,60,66⟩,(65*1152921504606846976+137438953488),137438953488⟩,
⟨⟨0,41,63,74⟩,(16392*1152921504606846976+2199023255553),2199023255553⟩,
⟨⟨11,50,73,74⟩,(24576*1152921504606846976+1125899906844672),1125899906844672⟩,
⟨⟨15,33,62,66⟩,(68*1152921504606846976+8589967360),8589967360⟩,
⟨⟨0,22,73,69⟩,(8704*1152921504606846976+4194305),4194305⟩,
⟨⟨0,50,61,63⟩,(10*1152921504606846976+1125899906842625),1125899906842625⟩,
⟨⟨15,33,61,70⟩,(1026*1152921504606846976+8589967360),8589967360⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem validBoxes : boxes.all (fun f => decide (Valid f.q)) = true := by decide +kernel

namespace Four
theorem children_no (fs : List Packed) (k : ℕ) (ws : List ℕ) (hs : ws ≠ [M60])
    (ch : (kidsL (k+1) ws).all (fun c => !cut fs (k+1) c) = true) : !cut fs (k+2) ws = true := by
  have hno : (kidsL (k+1) ws).any (cut fs (k+1)) = false := by
    cases h : (kidsL (k+1) ws).any (cut fs (k+1)) with
    | false => rfl
    | true =>
      obtain ⟨c,hc,hy⟩ := List.any_eq_true.mp h
      have hh := List.all_eq_true.mp ch c hc
      simp [hy] at hh
  have ev : stepF (k+1) (cut fs (k+1)) ws = false := by
    rw [stepF_eq,hno]; simpa using hs
  change !(Bool.rec (motive := fun _ => Bool) (stepF (k+1) (cut fs (k+1)) ws) false
    (Nat.ble (k+2) (len ws+1) && fs.any (fun f => guarded f (k+2) ws))) = true
  rw [ev]
  cases (Nat.ble (k+2) (len ws+1) && fs.any (fun f => guarded f (k+2) ws)) <;> rfl

end Four
namespace Restriction

def ConstWords : Finset Nat := {0, M2}

def project (p : List Nat) (x : Nat) : Nat := enc (p.map x.testBit)

theorem bit_project (p : List Nat) (x r : Nat) :
    (project p x).testBit r = if r < p.length then x.testBit (p.getD r 0) else false := by
  rw [project,testBit_enc]
  simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
  by_cases h : r < p.length
  · simp [h,List.getElem?_eq_getElem h]
  · simp [h,List.getElem?_eq_none (Nat.le_of_not_lt h)]

private theorem top_of_reindex {p : List Nat} (len : p.length = 2*P) (a : Nat) :
    ∀ r, 2*P ≤ r → (project p a).testBit r = false := by
  intro r h; rw [bit_project]; simp [len,Nat.not_lt.mpr h]

theorem project_and (p : List Nat) (a b : Nat) : project p (a &&& b) = project p a &&& project p b := by
  apply Nat.eq_of_testBit_eq; intro r
  simp only [bit_project,Nat.testBit_land]
  split <;> simp

theorem project_or (p : List Nat) (a b : Nat) : project p (a ||| b) = project p a ||| project p b := by
  apply Nat.eq_of_testBit_eq; intro r
  simp only [bit_project,Nat.testBit_lor]
  split <;> simp

theorem project_xor (p : List Nat) (a b : Nat) : project p (a ^^^ b) = project p a ^^^ project p b := by
  apply Nat.eq_of_testBit_eq; intro r
  simp only [bit_project,Nat.testBit_xor]
  split <;> simp

private theorem word_cases {a b z : Nat} (ha : ∀ r, 2*P ≤ r → a.testBit r = false)
    (hb : ∀ r, 2*P ≤ r → b.testBit r = false) (hz : z=a&&&b ∨ z=a|||b) :
    z ∈ ConstWords ∨ z = a ∨ z = b ∨ (a ∉ ConstWords ∧ b ∉ ConstWords ∧ a ≠ b ∧ z ∈ bopP a b) := by
  by_cases hc : z ∈ ConstWords
  · exact Or.inl hc
  by_cases ca : a ∈ ConstWords
  · rcases Finset.mem_insert.mp ca with az|ao
    · subst a; rcases hz with rfl|rfl <;> simp [ConstWords]
    · have e := Finset.mem_singleton.mp ao;subst a
      rcases hz with rfl|rfl <;> simp [ConstWords,Nat.and_comm M2 b,Nat.or_comm M2 b,land_M2 hb,lor_M2 hb]
  by_cases cb : b ∈ ConstWords
  · rcases Finset.mem_insert.mp cb with bz|bo
    · subst b; rcases hz with rfl|rfl <;> simp [ConstWords]
    · have e := Finset.mem_singleton.mp bo;subst b
      rcases hz with rfl|rfl <;> simp [ConstWords,land_M2 ha,lor_M2 ha]
  by_cases ab : a=b
  · subst b; rcases hz with rfl|rfl <;> simp
  refine Or.inr (Or.inr (Or.inr ⟨ca,cb,ab,?_⟩))
  apply Finset.mem_filter.mpr
  refine ⟨?_,?_⟩
  · simpa using hz
  · simpa [ConstWords] using hc

theorem restrict_word_gates (p : List Nat) (len : p.length = 2*P) (goal : project p M60 = M60) (top : project p M2 = M2)
    {k s} (hl : live bopP uopP M60 k s) :
    ∃ d : Nat, d + count (project p) ConstWords s ≤ k ∧
      build bopP uopP M60 d (avail (project p) ConstWords s) := by
  have pos : project p M60 ∉ ConstWords := by rw [goal];decide +kernel
  have hbin {a b z : Nat} (h : z ∈ bopP a b) :
      project p z = project p a &&& project p b ∨ project p z = project p a ||| project p b := by
    rcases Finset.mem_insert.mp (Finset.mem_filter.mp h).1 with rfl|ho
    · exact Or.inl (project_and p _ _)
    · have e := Finset.mem_singleton.mp ho;subst z;exact Or.inr (project_or p _ _)
  have both : ∀ a b, ∀ z ∈ bopP a b, project p a ∈ ConstWords → project p b ∈ ConstWords → project p z ∈ ConstWords := by
    intro a b z hz ha hb
    have eqn := hbin hz
    simp only [ConstWords,Finset.mem_insert,Finset.mem_singleton] at ha hb ⊢
    rcases ha with ha|ha <;> rcases hb with hb|hb <;> rcases eqn with eqn|eqn <;>
      simp [eqn,ha,hb]
  have un : ∀ a, ∀ z ∈ uopP a, project p z ∈ ConstWords ∨ project p z = project p a ∨
      (project p a ∉ ConstWords ∧ project p z ∈ uopP (project p a)) := by
    intro a z hz
    unfold uopP at hz;split at hz
    · rename_i nt
      have e := Finset.mem_singleton.mp (Finset.mem_filter.mp hz).1;subst z
      rw [project_xor p, top]
      by_cases c : M2 ^^^ project p a ∈ ConstWords
      · exact Or.inl c
      by_cases ca : project p a ∈ ConstWords
      · simp only [ConstWords,Finset.mem_insert,Finset.mem_singleton] at ca c
        rcases ca with c1|c1 <;> simp [c1] at c
      refine Or.inr (Or.inr ⟨ca,?_⟩)
      simp [uopP,nt,ConstWords] at c ⊢;exact c
    · simp at hz
  obtain ⟨d,c,ab⟩ := gate_elimination (project p) ConstWords bopP uopP pos both
    (fun a b z hz => word_cases (top_of_reindex len a) (top_of_reindex len b) (hbin hz)) un hl
  exact ⟨d,c,goal ▸ ab⟩


def minorOK (k : Nat) (l : List Nat) : Bool :=
  (Nat.ble (len l) (k+1) && Nat.beq (ncuts true l) M60) && nopt k l

theorem minor_impossible (k : Nat) (ls : List Nat) (nd : ls.Nodup)
    (no : ls.sublists.all (fun w => !minorOK k w) = true) :
    ¬build bopP uopP M60 k ls.toFinset := by
  intro run
  obtain ⟨S,sub,h⟩ := compress run
  let l := ls.filter (fun x => decide (x ∈ S))
  have mem : l ∈ ls.sublists := List.mem_sublists.mpr List.filter_sublist
  have eqn : l.toFinset = S := by
    ext x; simp only [l,List.mem_toFinset,List.mem_filter,decide_eq_true_eq]
    exact ⟨fun q => q.2,fun q => ⟨List.mem_toFinset.mp (sub q),q⟩⟩
  have hl := eqn ▸ h
  have nod : l.Nodup := nd.filter _
  have term := nopt_complete k l nod hl
  have card := live_card hl
  rw [List.toFinset_card_of_nodup nod] at card
  have lenOK : Nat.ble (len l) (k+1) = true := Nat.ble_eq.mpr (by simpa [len_eq] using card)
  have sep := ncuts1_of_live hl
  have hc := List.all_eq_true.mp no l mem
  simp [minorOK,term,sep,lenOK] at hc

theorem minor_bound (p signals ws : List Nat) (k cost : Nat) (len : p.length = 2*P)
    (goal : project p M60 = M60) (top : project p M2 = M2)
    (savings : cost ≤ count (project p) ConstWords ws.toFinset)
    (av : avail (project p) ConstWords ws.toFinset ⊆ signals.toFinset)
    (no : ¬build bopP uopP M60 k signals.toFinset) :
    ¬live bopP uopP M60 (k+cost) ws.toFinset := by
  intro h
  obtain ⟨b,bd,hh⟩ := restrict_word_gates p len goal top h
  exact no (build_mono (build_avail hh av) (by omega))

end Restriction

namespace Restriction

def BoundedWord (a : Nat) := ∀ r, 2*P ≤ r → a.testBit r = false

theorem bounded_bin {x y z : Nat} (bx : BoundedWord x) (byy : BoundedWord y) (hz : z ∈ bopP x y) :
    BoundedWord z := by
  have h := (Finset.mem_filter.mp hz).1
  simp only [Finset.mem_insert,Finset.mem_singleton] at h
  intro r hr
  rcases h with rfl | rfl <;> simp [Nat.testBit_land,Nat.testBit_lor,bx r hr,byy r hr]

theorem bounded_un {x z : Nat} (bx : BoundedWord x) (hz : z ∈ uopP x) : BoundedWord z := by
  unfold uopP at hz
  split at hz
  · have h := Finset.mem_singleton.mp (Finset.mem_filter.mp hz).1
    rw [h]; intro r hr
    simp [Nat.testBit_xor,testBit_M2,Nat.not_lt.mpr hr,bx r hr]
  · simp at hz

theorem build_trim_constants {s t : Finset Nat} {k : Nat}
    (run : build bopP uopP M60 k s) (bounded : ∀ a ∈ s, BoundedWord a)
    (kept : ∀ a ∈ s, a ∈ ConstWords ∨ a ∈ t) : build bopP uopP M60 k t := by
  induction k generalizing s t with
  | zero =>
    rcases kept M60 run with hc | ht
    · exact False.elim ((by decide +kernel : M60 ∉ ConstWords) hc)
    · exact ht
  | succ k ih =>
    rcases run with skip | ⟨a,ha,b,hb,ne,z,hz,tail⟩ | ⟨a,ha,z,hz,tail⟩
    · exact Or.inl (ih skip bounded kept)
    · have bz := bounded_bin (bounded a ha) (bounded b hb) hz
      have extend : ∀ c ∈ insert z s, BoundedWord c := by
        intro c hc; rcases Finset.mem_insert.mp hc with rfl | h; exact bz; exact bounded c h
      by_cases already : z ∈ s
      · rw [Finset.insert_eq_of_mem already] at tail; exact Or.inl (ih tail bounded kept)
      have op := (Finset.mem_filter.mp hz).1
      simp only [Finset.mem_insert,Finset.mem_singleton] at op
      have ac : a ∉ ConstWords := by
        intro v; rcases Finset.mem_insert.mp v with v | v
        · subst a; rcases op with he | he
          · simpa [he] using (Finset.mem_filter.mp hz).2.1
          · exact already (by simpa [he] using hb)
        · have e := Finset.mem_singleton.mp v; subst a; rcases op with he | he
          · exact already (by simpa [he,Nat.and_comm M2 b,land_M2 (bounded b hb)] using hb)
          · simpa [he,Nat.or_comm M2 b,lor_M2 (bounded b hb)] using (Finset.mem_filter.mp hz).2.2
      have bc : b ∉ ConstWords := by
        intro v; rcases Finset.mem_insert.mp v with v | v
        · subst b; rcases op with he | he
          · simpa [he] using (Finset.mem_filter.mp hz).2.1
          · exact already (by simpa [he] using ha)
        · have e := Finset.mem_singleton.mp v; subst b; rcases op with he | he
          · exact already (by simpa [he,land_M2 (bounded a ha)] using ha)
          · simpa [he,lor_M2 (bounded a ha)] using (Finset.mem_filter.mp hz).2.2
      apply Or.inr; apply Or.inl
      refine ⟨a,(kept _ ha).resolve_left ac,b,(kept _ hb).resolve_left bc,ne,z,hz,ih tail extend ?_⟩
      intro c hc
      rcases Finset.mem_insert.mp hc with rfl | hm
      · exact Or.inr (Finset.mem_insert_self _ _)
      · exact (kept c hm).imp_right (fun h => Finset.mem_insert_of_mem h)
    · have ac : a ∉ ConstWords := by
        unfold uopP at hz
        split at hz
        · have e := Finset.mem_singleton.mp (Finset.mem_filter.mp hz).1
          have n := (Finset.mem_filter.mp hz).2
          intro ca; rcases Finset.mem_insert.mp ca with ca | ca
          · subst a; simp [e] at n
          · have v := Finset.mem_singleton.mp ca; subst a; simp [e] at n
        · simp at hz
      have bz := bounded_un (bounded a ha) hz
      apply Or.inr; apply Or.inr
      refine ⟨a,(kept _ ha).resolve_left ac,z,hz,ih tail ?_ ?_⟩
      · intro c hc;rcases Finset.mem_insert.mp hc with rfl | h;exact bz;exact bounded c h
      · intro c hc;rcases Finset.mem_insert.mp hc with rfl | hm
        · exact Or.inr (Finset.mem_insert_self _ _)
        · exact (kept c hm).imp_right (fun h => Finset.mem_insert_of_mem h)

theorem minor_bound_trim (p signals ws : List Nat) (k cost : Nat) (len : p.length = 2*P)
    (goal : project p M60 = M60) (top : project p M2 = M2)
    (savings : cost ≤ count (project p) ConstWords ws.toFinset)
    (av : (ws.toFinset.image (project p)) ⊆ ConstWords ∪ signals.toFinset)
    (no : ¬build bopP uopP M60 k signals.toFinset) :
    ¬live bopP uopP M60 (k+cost) ws.toFinset := by
  intro h
  obtain ⟨b,bd,hh⟩ := restrict_word_gates p len goal top h
  apply no
  apply build_mono _ (by omega : b ≤ k)
  apply build_trim_constants hh
  · intro a ha
    rcases Finset.mem_union.mp ha with inp | const
    · obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp inp
      intro r hr;rw [bit_project];simp [len,Nat.not_lt.mpr hr]
    · rcases Finset.mem_insert.mp const with hz | hv
      · subst a;intro r hr;simp
      · have e := Finset.mem_singleton.mp hv;subst a;intro r hr;simp [testBit_M2,Nat.not_lt.mpr hr]
  · intro a ha
    rcases Finset.mem_union.mp ha with inp | const
    · exact Finset.mem_union.mp (av inp)
    · exact Or.inl const


end Restriction

namespace Restriction
def cutMinorOK (boxes : List Four.Packed) (k : Nat) (l : List Nat) : Bool :=
  (Nat.ble (len l) (k+1) && Nat.beq (ncuts true l) M60) && Four.cut boxes k l

theorem cut_minor_impossible (boxes : List Four.Packed) (valid : boxes.all (fun f => decide (Four.Valid f.q)) = true) (k : Nat) (ls : List Nat) (nd : ls.Nodup)
    (no : ls.sublists.all (fun w => !cutMinorOK boxes k w) = true) :
    ¬build bopP uopP M60 k ls.toFinset := by
  intro run
  obtain ⟨S,sub,h⟩ := compress run
  let l := ls.filter (fun x => decide (x ∈ S))
  have mem : l ∈ ls.sublists := List.mem_sublists.mpr List.filter_sublist
  have eqn : l.toFinset = S := by
    ext x; simp only [l,List.mem_toFinset,List.mem_filter,decide_eq_true_eq]
    exact ⟨fun q => q.2,fun q => ⟨List.mem_toFinset.mp (sub q),q⟩⟩
  have hl := eqn ▸ h
  have nod : l.Nodup := nd.filter _
  have term := Four.cut_complete boxes valid k l nod hl
  have card := live_card hl
  rw [List.toFinset_card_of_nodup nod] at card
  have lenOK : Nat.ble (len l) (k+1) = true := Nat.ble_eq.mpr (by simpa [len_eq] using card)
  have sep := ncuts1_of_live hl
  have hc := List.all_eq_true.mp no l mem
  simp [cutMinorOK,term,sep,lenOK] at hc



end Restriction

namespace Restriction

def eligible (k : Nat) (l : List Nat) : Bool :=
  Nat.ble (len l) (k+1) && Nat.beq (ncuts true l) M60

theorem build_cases (k : Nat) (sources : List Nat) (nd : sources.Nodup) (cases : List (List Nat))
    (cover : sources.sublists.all (fun l => !eligible k l || cases.contains l) = true)
    (impossible : ∀ l ∈ cases, ¬live bopP uopP M60 k l.toFinset) :
    ¬build bopP uopP M60 k sources.toFinset := by
  intro h
  obtain ⟨s,sub,hl⟩ := compress h
  let l := sources.filter (fun w => decide (w ∈ s))
  have he : l.toFinset = s := by
    ext x;simp only [l,List.mem_toFinset,List.mem_filter,decide_eq_true_eq]
    exact ⟨fun h => h.2,fun h => ⟨List.mem_toFinset.mp (sub h),h⟩⟩
  have liveL := he ▸ hl
  have card := live_card liveL
  rw [List.toFinset_card_of_nodup (nd.filter _)] at card
  have lenOK : Nat.ble (len l) (k+1) = true := Nat.ble_eq.mpr (by simpa [len_eq] using card)
  have eh : eligible k l = true := by simp [eligible,lenOK,ncuts1_of_live liveL]
  have existsIn := List.all_eq_true.mp cover l (List.mem_sublists.mpr List.filter_sublist)
  simp [eh] at existsIn
  exact impossible l existsIn liveL


end Restriction
open Restriction Four
private abbrev CW (p : Bool) := {_u : Unit // p = true}
private def mchain {p q : Bool} (prev : CW p) (h : q = true) : CW q := ⟨prev.1,h⟩
private noncomputable def startM : CW true := ⟨(),rfl⟩
private def root1 : List Nat := [(1128236402608563*1152921504606846976+2047),(362544176644861956*1152921504606846976+4192256),(4512397138067456*1152921504606846976+8585740288),(720699964540453440*1152921504606846976+288300736305954816),(369435984263417868*1152921504606846976+128878379023),(18297110604564625*1152921504606846976+2061819213824),(576549005828423744*1152921504606846976+145170720044056688),(180742709981480448*1152921504606846976+7520126848)]
private def inputs2 : List Nat := [(11892329107434048*1152921504606846976+1121256639040556928),(73223146194404388*1152921504606846976+1025703489902099463),(486542055874936971*1152921504606846976+13518508355760135),(743535551769629073*1152921504606846976+109071657494217600)]
private abbrev ok4 := fun w => !minorOK 7 w
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def cert5 : CW ((((inputs2.sublists).drop 0).take 16).all ok4) := mchain startM (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def cert6 : CW (((inputs2.sublists).drop 16).all ok4) := mchain cert5 (by decide +kernel)
private theorem part7 : ((inputs2.sublists).drop 0).all ok4 = true := all_next _ _ 0 16 cert5.2 cert6.2
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem noBuild3 : ¬build bopP uopP M60 7 inputs2.toFinset := minor_impossible 7 inputs2 (by decide +kernel) (by simpa using part7)
private def select8 : List Nat := [18,18,18,50,50,50,50,0,0,0,7,7,18,18,50,0,0,7,7,7,18,18,18,50,50,50,50,0,0,0,7,7,18,18,50,0,0,7,7,7,18,18,18,50,50,50,50,0,0,0,7,7,18,18,50,0,0,7,7,7,62,73,70,73,63,70,61,62,63,61,70,61,63,61,62,73,70,62,73,63,62,73,70,73,63,70,61,62,63,61,70,61,63,61,62,73,70,62,73,63,62,73,70,73,63,70,61,62,63,61,70,61,63,61,62,73,70,62,73,63]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem minor9 : ¬live bopP uopP M60 11 root1.toFinset := by
  apply minor_bound_trim select8 inputs2 root1 7 4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact noBuild3
private def root10 : List Nat := [(1128236402608563*1152921504606846976+2047),(362544176644861956*1152921504606846976+4192256),(4512397138067456*1152921504606846976+8585740288),(64036729880855560*1152921504606846976+864620759710957568),(369435984263417868*1152921504606846976+128878379023),(18297110604564625*1152921504606846976+2061819213824),(576549005828423744*1152921504606846976+145170720044056688),(180742709981480448*1152921504606846976+7520126848)]
private def inputs11 : List Nat := [(145707836744161928*1152921504606846976+13774734219218688),(145707836744161928*1152921504606846976+219001561445081292),(389580446085054741*1152921504606846976+870376724771193648),(617633221777630306*1152921504606846976+868085333797945584)]
private abbrev ok13 := fun w => !minorOK 7 w
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def cert14 : CW ((((inputs11.sublists).drop 0).take 16).all ok13) := mchain cert6 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def cert15 : CW (((inputs11.sublists).drop 16).all ok13) := mchain cert14 (by decide +kernel)
private theorem part16 : ((inputs11.sublists).drop 0).all ok13 = true := all_next _ _ 0 16 cert14.2 cert15.2
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem noBuild12 : ¬build bopP uopP M60 7 inputs11.toFinset := minor_impossible 7 inputs11 (by decide +kernel) (by simpa using part16)
private def select17 : List Nat := [41,41,33,33,4,4,0,0,46,46,50,50,41,33,4,0,46,50,41,41,33,33,4,4,0,0,46,46,50,50,41,33,4,0,46,50,41,41,33,33,4,4,0,0,46,46,50,50,41,33,4,0,46,50,41,41,33,33,4,4,66,61,66,63,66,61,61,63,66,63,61,63,63,61,63,66,61,66,66,61,66,63,66,61,61,63,66,63,61,63,63,61,63,66,61,66,66,61,66,63,66,61,61,63,66,63,61,63,63,61,63,66,61,66,66,61,66,63,66,61]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem minor18 : ¬live bopP uopP M60 11 root10.toFinset := by
  apply minor_bound_trim select17 inputs11 root10 7 4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact noBuild12
private def root19 : List Nat := [(1128236402608563*1152921504606846976+2047),(362544176644861956*1152921504606846976+4192256),(720699964540453440*1152921504606846976+288300736305954816),(64036729880855560*1152921504606846976+864620759710957568),(369435984263417868*1152921504606846976+128878379023),(18297110604564625*1152921504606846976+2061819213824),(576549005828423744*1152921504606846976+145170720044056688),(180742709981480448*1152921504606846976+7520126848)]
private def inputs20 : List Nat := [(217309884379759626*1152921504606846976+895117667869682712),(550718411768308875*1152921504606846976+4511300511076359),(581299157835714864*1152921504606846976+135240059191419000),(914707685224264113*1152921504606846976+145100488872952704)]
private abbrev ok22 := fun w => !minorOK 7 w
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def cert23 : CW ((((inputs20.sublists).drop 0).take 16).all ok22) := mchain cert15 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def cert24 : CW (((inputs20.sublists).drop 16).all ok22) := mchain cert23 (by decide +kernel)
private theorem part25 : ((inputs20.sublists).drop 0).all ok22 = true := all_next _ _ 0 16 cert23.2 cert24.2
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem noBuild21 : ¬build bopP uopP M60 7 inputs20.toFinset := minor_impossible 7 inputs20 (by decide +kernel) (by simpa using part25)
private def select26 : List Nat := [50,50,50,33,33,41,41,30,30,30,22,22,50,33,33,41,41,30,22,22,50,50,50,33,33,41,41,30,30,30,22,22,50,33,33,41,41,30,22,22,50,50,50,33,33,41,41,30,30,30,22,22,50,33,33,41,41,30,22,22,70,63,83,63,69,69,83,70,69,83,63,83,69,70,83,70,63,63,70,69,70,63,83,63,69,69,83,70,69,83,63,83,69,70,83,70,63,63,70,69,70,63,83,63,69,69,83,70,69,83,63,83,69,70,83,70,63,63,70,69]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem minor27 : ¬live bopP uopP M60 11 root19.toFinset := by
  apply minor_bound_trim select26 inputs20 root19 7 4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact noBuild21
private def root28 : List Nat := [(1128236402608563*1152921504606846976+2047),(4512397138067456*1152921504606846976+8585740288),(720699964540453440*1152921504606846976+288300736305954816),(64036729880855560*1152921504606846976+864620759710957568),(369435984263417868*1152921504606846976+128878379023),(18297110604564625*1152921504606846976+2061819213824),(576549005828423744*1152921504606846976+145170720044056688),(180742709981480448*1152921504606846976+7520126848)]
private def inputs29 : List Nat := [(147150401502751880*1152921504606846976+13774734219218688),(227577784857430092*1152921504606846976+271061436589682703),(329406144173384850*1152921504606846976+868085333797945584),(657849112486613604*1152921504606846976+868085333797945584)]
private abbrev ok31 := fun w => !minorOK 7 w
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def cert32 : CW ((((inputs29.sublists).drop 0).take 16).all ok31) := mchain cert24 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def cert33 : CW (((inputs29.sublists).drop 16).all ok31) := mchain cert32 (by decide +kernel)
private theorem part34 : ((inputs29.sublists).drop 0).all ok31 = true := all_next _ _ 0 16 cert32.2 cert33.2
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem noBuild30 : ¬build bopP uopP M60 7 inputs29.toFinset := minor_impossible 7 inputs29 (by decide +kernel) (by simpa using part34)
private def select35 : List Nat := [11,11,11,11,0,0,0,0,50,50,50,50,11,11,0,0,50,50,11,11,11,11,0,0,0,0,50,50,50,50,11,11,0,0,50,50,11,11,11,11,0,0,0,0,50,50,50,50,11,11,0,0,50,50,11,11,11,11,0,0,73,62,60,74,62,61,60,63,73,61,63,74,61,63,73,74,62,60,73,62,60,74,62,61,60,63,73,61,63,74,61,63,73,74,62,60,73,62,60,74,62,61,60,63,73,61,63,74,61,63,73,74,62,60,73,62,60,74,62,61]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem minor36 : ¬live bopP uopP M60 11 root28.toFinset := by
  apply minor_bound_trim select35 inputs29 root28 7 4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact noBuild30
private def root37 : List Nat := [(362544176644861956*1152921504606846976+4192256),(4512397138067456*1152921504606846976+8585740288),(720699964540453440*1152921504606846976+288300736305954816),(64036729880855560*1152921504606846976+864620759710957568),(369435984263417868*1152921504606846976+128878379023),(18297110604564625*1152921504606846976+2061819213824),(576549005828423744*1152921504606846976+145170720044056688),(180742709981480448*1152921504606846976+7520126848)]
private def select38 : List Nat := [0,0,0,0,11,11,11,11,50,50,50,50,0,0,11,11,50,50,0,0,0,0,11,11,11,11,50,50,50,50,0,0,11,11,50,50,0,0,0,0,11,11,11,11,50,50,50,50,0,0,11,11,50,50,0,0,0,0,11,11,61,60,62,63,60,73,62,74,61,73,74,63,73,74,61,63,60,62,61,60,62,63,60,73,62,74,61,73,74,63,73,74,61,63,60,62,61,60,62,63,60,73,62,74,61,73,74,63,73,74,61,63,60,62,61,60,62,63,60,73]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem minor39 : ¬live bopP uopP M60 11 root37.toFinset := by
  apply minor_bound_trim select38 inputs29 root37 7 4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact noBuild30
private def root40 : List Nat := [(1128236402608563*1152921504606846976+2047),(362544176644861956*1152921504606846976+4192256),(4512397138067456*1152921504606846976+8585740288),(720699964540453440*1152921504606846976+288300736305954816),(64036729880855560*1152921504606846976+864620759710957568),(369435984263417868*1152921504606846976+128878379023),(18297110604564625*1152921504606846976+2061819213824),(576549005828423744*1152921504606846976+145170720044056688),(180742709981480448*1152921504606846976+7520126848)]
private def inputs41 : List Nat := [(18408325394214088*1152921504606846976+1081003548811988960),(41105315589144866*1152921504606846976+504419650954592736),(146384718055670276*1152921504606846976+592346528765906432),(339468167973093648*1152921504606846976+17873695112949760),(666992385827812417*1152921504606846976+2111064204439552),(795045011239539239*1152921504606846976+54044260681908255)]
private def initial43 : List Nat := [(18408325394214088*1152921504606846976+1081003548811988960),(41105315589144866*1152921504606846976+504419650954592736),(146384718055670276*1152921504606846976+592346528765906432),(339468167973093648*1152921504606846976+17873695112949760),(666992385827812417*1152921504606846976+2111064204439552)]
private def select44 : List Nat := [16,16,16,0,0,0,0,5,5,5,9,9,16,16,0,5,5,9,9,9,16,16,16,0,0,0,0,5,5,5,9,9,16,16,0,5,5,9,9,9,16,16,16,0,0,0,0,5,5,5,9,9,16,16,0,5,5,9,9,9,68,64,62,64,61,62,63,68,61,63,62,63,61,63,68,64,62,68,64,61,68,64,62,64,61,62,63,68,61,63,62,63,61,63,68,64,62,68,64,61,68,64,62,64,61,62,63,68,61,63,62,63,61,63,68,64,62,68,64,61]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem minor45 : ¬live bopP uopP M60 8 initial43.toFinset := by
  apply minor_bound_trim select44 inputs2 initial43 7 1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact noBuild3
private def initial46 : List Nat := [(18408325394214088*1152921504606846976+1081003548811988960),(41105315589144866*1152921504606846976+504419650954592736),(146384718055670276*1152921504606846976+592346528765906432),(666992385827812417*1152921504606846976+2111064204439552),(795045011239539239*1152921504606846976+54044260681908255)]
private def select47 : List Nat := [12,12,12,12,5,5,5,5,0,0,0,0,12,12,5,5,0,0,12,12,12,12,5,5,5,5,0,0,0,0,12,12,5,5,0,0,12,12,12,12,5,5,5,5,0,0,0,0,12,12,5,5,0,0,12,12,12,12,5,5,64,68,66,60,68,63,66,61,64,63,61,60,63,61,64,60,68,66,64,68,66,60,68,63,66,61,64,63,61,60,63,61,64,60,68,66,64,68,66,60,68,63,66,61,64,63,61,60,63,61,64,60,68,66,64,68,66,60,68,63]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem minor48 : ¬live bopP uopP M60 8 initial46.toFinset := by
  apply minor_bound_trim select47 inputs29 initial46 7 1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact noBuild30
private def initial49 : List Nat := [(41105315589144866*1152921504606846976+504419650954592736),(146384718055670276*1152921504606846976+592346528765906432),(339468167973093648*1152921504606846976+17873695112949760),(666992385827812417*1152921504606846976+2111064204439552),(795045011239539239*1152921504606846976+54044260681908255)]
private def select50 : List Nat := [5,5,5,5,12,12,12,12,0,0,0,0,5,5,12,12,0,0,5,5,5,5,12,12,12,12,0,0,0,0,5,5,12,12,0,0,5,5,5,5,12,12,12,12,0,0,0,0,5,5,12,12,0,0,5,5,5,5,12,12,63,66,68,61,66,64,68,60,63,64,60,61,64,60,63,61,66,68,63,66,68,61,66,64,68,60,63,64,60,61,64,60,63,61,66,68,63,66,68,61,66,64,68,60,63,64,60,61,64,60,63,61,66,68,63,66,68,61,66,64]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem minor51 : ¬live bopP uopP M60 8 initial49.toFinset := by
  apply minor_bound_trim select50 inputs29 initial49 7 1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact noBuild30
private def initial52 : List Nat := [(18408325394214088*1152921504606846976+1081003548811988960),(41105315589144866*1152921504606846976+504419650954592736),(146384718055670276*1152921504606846976+592346528765906432),(339468167973093648*1152921504606846976+17873695112949760),(666992385827812417*1152921504606846976+2111064204439552),(795045011239539239*1152921504606846976+54044260681908255)]
private def boxes53 : List Packed := [⟨⟨0,12,60,64⟩,(17*1152921504606846976+4097),4097⟩,⟨⟨0,9,62,63⟩,(12*1152921504606846976+513),513⟩,⟨⟨0,5,61,63⟩,(10*1152921504606846976+33),33⟩,⟨⟨5,9,66,63⟩,(72*1152921504606846976+544),544⟩,⟨⟨0,16,62,64⟩,(20*1152921504606846976+65537),65537⟩,⟨⟨9,16,63,64⟩,(24*1152921504606846976+66048),66048⟩,⟨⟨5,12,66,68⟩,(320*1152921504606846976+4128),4128⟩,⟨⟨5,9,61,62⟩,6917529027641082400,544⟩,⟨⟨12,16,60,62⟩,5764607523034304512,69632⟩,⟨⟨12,16,68,64⟩,(272*1152921504606846976+69632),69632⟩,⟨⟨0,9,60,63⟩,(9*1152921504606846976+513),513⟩,⟨⟨0,5,60,61⟩,3458764513820540961,33⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem valid54 : boxes53.all (fun f => decide (Valid f.q)) = true := by decide +kernel
private abbrev branches56 := kidsL 7 initial52
private abbrev gateOK55 := fun w => !cut boxes53 7 w
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def cert57 : CW ((((branches56).drop 0).take 12).all gateOK55) := mchain cert33 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def cert58 : CW ((((branches56).drop 12).take 12).all gateOK55) := mchain cert57 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def cert59 : CW ((((branches56).drop 24).take 12).all gateOK55) := mchain cert58 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def cert60 : CW ((((branches56).drop 36).take 12).all gateOK55) := mchain cert59 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def cert61 : CW ((((branches56).drop 48).take 12).all gateOK55) := mchain cert60 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def cert62 : CW ((((branches56).drop 60).take 12).all gateOK55) := mchain cert61 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def cert63 : CW ((((branches56).drop 72).take 12).all gateOK55) := mchain cert62 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def cert64 : CW ((((branches56).drop 84).take 12).all gateOK55) := mchain cert63 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def cert65 : CW ((((branches56).drop 96).take 12).all gateOK55) := mchain cert64 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def cert66 : CW ((((branches56).drop 108).take 12).all gateOK55) := mchain cert65 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def cert67 : CW ((((branches56).drop 120).take 12).all gateOK55) := mchain cert66 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def cert68 : CW (((branches56).drop 132).all gateOK55) := mchain cert67 (by decide +kernel)
private theorem part69 : ((branches56).drop 120).all gateOK55 = true := all_next _ _ 120 12 cert67.2 cert68.2
private theorem part70 : ((branches56).drop 108).all gateOK55 = true := all_next _ _ 108 12 cert66.2 part69
private theorem part71 : ((branches56).drop 96).all gateOK55 = true := all_next _ _ 96 12 cert65.2 part70
private theorem part72 : ((branches56).drop 84).all gateOK55 = true := all_next _ _ 84 12 cert64.2 part71
private theorem part73 : ((branches56).drop 72).all gateOK55 = true := all_next _ _ 72 12 cert63.2 part72
private theorem part74 : ((branches56).drop 60).all gateOK55 = true := all_next _ _ 60 12 cert62.2 part73
private theorem part75 : ((branches56).drop 48).all gateOK55 = true := all_next _ _ 48 12 cert61.2 part74
private theorem part76 : ((branches56).drop 36).all gateOK55 = true := all_next _ _ 36 12 cert60.2 part75
private theorem part77 : ((branches56).drop 24).all gateOK55 = true := all_next _ _ 24 12 cert59.2 part76
private theorem part78 : ((branches56).drop 12).all gateOK55 = true := all_next _ _ 12 12 cert58.2 part77
private theorem part79 : ((branches56).drop 0).all gateOK55 = true := all_next _ _ 0 12 cert57.2 part78
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem noStart80 : ¬live bopP uopP M60 8 initial52.toFinset := by
  intro h
  have yes := cut_complete boxes53 valid54 8 initial52 (by decide +kernel) h
  have no := Four.children_no boxes53 6 initial52 (by decide +kernel) (by simpa using part79)
  simp [yes] at no
private def domain81 : List (List Nat) := [initial43,initial46,initial49,initial52]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem noBuild42 : ¬build bopP uopP M60 8 inputs41.toFinset := by
  apply build_cases 8 inputs41 (by decide +kernel) domain81 (by decide +kernel)
  intro l hl
  simp only [domain81,List.mem_cons,List.not_mem_nil,or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl
  · exact minor45
  · exact minor48
  · exact minor51
  · exact noStart80

private def select82 : List Nat := [50,50,50,50,50,0,0,0,0,7,7,7,11,11,11,11,18,18,18,50,50,0,0,0,7,7,7,7,11,11,11,18,18,18,18,50,50,50,50,50,0,0,0,0,7,7,7,11,11,11,11,18,18,18,50,50,0,0,0,7,74,63,70,61,73,63,60,61,62,70,60,61,74,60,62,73,70,62,73,60,62,74,70,73,74,63,62,73,63,70,61,74,63,60,61,74,63,70,61,73,63,60,61,62,70,60,61,74,60,62,73,70,62,73,60,62,74,70,73,74]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem minor83 : ¬live bopP uopP M60 11 root40.toFinset := by
  apply minor_bound_trim select82 inputs41 root40 8 3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact noBuild42
private def root84 : List Nat := [(1128236402608563*1152921504606846976+2047),(362544176644861956*1152921504606846976+4192256),(4512397138067456*1152921504606846976+8585740288),(720699964540453440*1152921504606846976+288300736305954816),(369435984263417868*1152921504606846976+128878379023),(18297110604564625*1152921504606846976+2061819213824),(576549005828423744*1152921504606846976+145170720044056688),(7896693928960290*1152921504606846976+1007748586345070592)]
private def inputs85 : List Nat := [(18408325394214088*1152921504606846976+1081003548811988960),(41105315589144866*1152921504606846976+504419650954592736),(298439085134219416*1152921504606846976+54044260681908255),(339468167973093648*1152921504606846976+17873695112949760),(666992385827812417*1152921504606846976+2111064204439552)]
private def initial87 : List Nat := [(18408325394214088*1152921504606846976+1081003548811988960),(41105315589144866*1152921504606846976+504419650954592736),(298439085134219416*1152921504606846976+54044260681908255),(339468167973093648*1152921504606846976+17873695112949760),(666992385827812417*1152921504606846976+2111064204439552)]
private def boxes88 : List Packed := [⟨⟨0,9,62,63⟩,(12*1152921504606846976+513),513⟩,⟨⟨0,16,62,64⟩,(20*1152921504606846976+65537),65537⟩,⟨⟨12,16,60,62⟩,5764607523034304512,69632⟩,⟨⟨5,9,61,62⟩,6917529027641082400,544⟩,⟨⟨5,9,66,63⟩,(72*1152921504606846976+544),544⟩,⟨⟨9,16,61,68⟩,(258*1152921504606846976+66048),66048⟩,⟨⟨0,16,63,64⟩,(24*1152921504606846976+65537),65537⟩,⟨⟨12,16,60,66⟩,(65*1152921504606846976+69632),69632⟩,⟨⟨0,12,60,64⟩,(17*1152921504606846976+4097),4097⟩,⟨⟨0,5,61,63⟩,(10*1152921504606846976+33),33⟩,⟨⟨9,16,63,64⟩,(24*1152921504606846976+66048),66048⟩,⟨⟨5,12,66,68⟩,(320*1152921504606846976+4128),4128⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem valid89 : boxes88.all (fun f => decide (Valid f.q)) = true := by decide +kernel
private abbrev branches91 := kidsL 7 initial87
private abbrev gateOK90 := fun w => !cut boxes88 7 w
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def cert92 : CW ((((branches91).drop 0).take 12).all gateOK90) := mchain cert68 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def cert93 : CW ((((branches91).drop 12).take 12).all gateOK90) := mchain cert92 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def cert94 : CW ((((branches91).drop 24).take 12).all gateOK90) := mchain cert93 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def cert95 : CW ((((branches91).drop 36).take 12).all gateOK90) := mchain cert94 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def cert96 : CW ((((branches91).drop 48).take 12).all gateOK90) := mchain cert95 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def cert97 : CW ((((branches91).drop 60).take 12).all gateOK90) := mchain cert96 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def cert98 : CW ((((branches91).drop 72).take 12).all gateOK90) := mchain cert97 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def cert99 : CW ((((branches91).drop 84).take 6).all gateOK90) := mchain cert98 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def cert100 : CW (((branches91).drop 90).all gateOK90) := mchain cert99 (by decide +kernel)
private theorem part101 : ((branches91).drop 84).all gateOK90 = true := all_next _ _ 84 6 cert99.2 cert100.2
private theorem part102 : ((branches91).drop 72).all gateOK90 = true := all_next _ _ 72 12 cert98.2 part101
private theorem part103 : ((branches91).drop 60).all gateOK90 = true := all_next _ _ 60 12 cert97.2 part102
private theorem part104 : ((branches91).drop 48).all gateOK90 = true := all_next _ _ 48 12 cert96.2 part103
private theorem part105 : ((branches91).drop 36).all gateOK90 = true := all_next _ _ 36 12 cert95.2 part104
private theorem part106 : ((branches91).drop 24).all gateOK90 = true := all_next _ _ 24 12 cert94.2 part105
private theorem part107 : ((branches91).drop 12).all gateOK90 = true := all_next _ _ 12 12 cert93.2 part106
private theorem part108 : ((branches91).drop 0).all gateOK90 = true := all_next _ _ 0 12 cert92.2 part107
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem noStart109 : ¬live bopP uopP M60 8 initial87.toFinset := by
  intro h
  have yes := cut_complete boxes88 valid89 8 initial87 (by decide +kernel) h
  have no := Four.children_no boxes88 6 initial87 (by decide +kernel) (by simpa using part108)
  simp [yes] at no
private def domain110 : List (List Nat) := [initial87]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem noBuild86 : ¬build bopP uopP M60 8 inputs85.toFinset := by
  apply build_cases 8 inputs85 (by decide +kernel) domain110 (by decide +kernel)
  intro l hl
  simp only [domain110,List.mem_cons,List.not_mem_nil,or_false] at hl
  subst l;exact noStart109

private def select111 : List Nat := [50,50,50,50,50,0,0,0,0,7,7,7,11,11,11,11,18,18,18,50,50,0,0,0,7,7,7,7,11,11,11,18,18,18,18,50,50,50,50,50,0,0,0,0,7,7,7,11,11,11,11,18,18,18,50,50,0,0,0,7,74,63,70,61,73,63,60,61,62,70,60,61,74,60,62,73,70,62,73,60,62,74,70,73,74,63,62,73,63,70,61,74,63,60,61,74,63,70,61,73,63,60,61,62,70,60,61,74,60,62,73,70,62,73,60,62,74,70,73,74]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem minor112 : ¬live bopP uopP M60 11 root84.toFinset := by
  apply minor_bound_trim select111 inputs85 root84 8 3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact noBuild86
private def root113 : List Nat := [(1128236402608563*1152921504606846976+2047),(362544176644861956*1152921504606846976+4192256),(4512397138067456*1152921504606846976+8585740288),(64036729880855560*1152921504606846976+864620759710957568),(369435984263417868*1152921504606846976+128878379023),(18297110604564625*1152921504606846976+2061819213824),(576549005828423744*1152921504606846976+145170720044056688),(7896693928960290*1152921504606846976+1007748586345070592)]
private def select114 : List Nat := [18,18,18,0,0,7,7,41,41,41,33,33,18,0,0,7,7,41,33,33,18,18,18,0,0,7,7,41,41,41,33,33,18,0,0,7,7,41,33,33,18,18,18,0,0,7,7,41,41,41,33,33,18,0,0,7,7,41,33,33,73,62,69,62,61,61,69,73,61,69,62,69,61,73,69,73,62,62,73,61,73,62,69,62,61,61,69,73,61,69,62,69,61,73,69,73,62,62,73,61,73,62,69,62,61,61,69,73,61,69,62,69,61,73,69,73,62,62,73,61]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem minor115 : ¬live bopP uopP M60 11 root113.toFinset := by
  apply minor_bound_trim select114 inputs20 root113 7 4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact noBuild21
private def root116 : List Nat := [(1128236402608563*1152921504606846976+2047),(362544176644861956*1152921504606846976+4192256),(720699964540453440*1152921504606846976+288300736305954816),(64036729880855560*1152921504606846976+864620759710957568),(369435984263417868*1152921504606846976+128878379023),(18297110604564625*1152921504606846976+2061819213824),(576549005828423744*1152921504606846976+145170720044056688),(7896693928960290*1152921504606846976+1007748586345070592)]
private def inputs117 : List Nat := [(1128726196682834*1152921504606846976+868084225121812928),(148662908027536644*1152921504606846976+67554264995463175),(239038384040454020*1152921504606846976+864829667046068160),(289500153948180571*1152921504606846976+270218142313611327),(624382966618212384*1152921504606846976+216297851668401720)]
private def initial119 : List Nat := [(1128726196682834*1152921504606846976+868084225121812928),(148662908027536644*1152921504606846976+67554264995463175),(239038384040454020*1152921504606846976+864829667046068160),(289500153948180571*1152921504606846976+270218142313611327),(624382966618212384*1152921504606846976+216297851668401720)]
private def boxes120 : List Packed := [⟨⟨3,12,60,65⟩,(33*1152921504606846976+4104),4104⟩,⟨⟨9,12,67,65⟩,(160*1152921504606846976+4608),4608⟩,⟨⟨12,15,60,61⟩,3458764513820577792,36864⟩,⟨⟨3,15,61,65⟩,(34*1152921504606846976+32776),32776⟩,⟨⟨9,17,62,65⟩,(36*1152921504606846976+131584),131584⟩,⟨⟨12,17,67,62⟩,(132*1152921504606846976+135168),135168⟩,⟨⟨3,9,60,65⟩,(33*1152921504606846976+520),520⟩,⟨⟨0,12,60,65⟩,(33*1152921504606846976+4097),4097⟩,⟨⟨0,12,60,62⟩,5764607523034238977,4097⟩,⟨⟨3,15,60,61⟩,3458764513820573704,32776⟩,⟨⟨3,9,60,67⟩,(129*1152921504606846976+520),520⟩,⟨⟨0,6,61,62⟩,6917529027641081921,65⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem valid121 : boxes120.all (fun f => decide (Valid f.q)) = true := by decide +kernel
private abbrev branches123 := kidsL 7 initial119
private abbrev gateOK122 := fun w => !cut boxes120 7 w
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def cert124 : CW ((((branches123).drop 0).take 12).all gateOK122) := mchain cert100 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def cert125 : CW ((((branches123).drop 12).take 12).all gateOK122) := mchain cert124 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def cert126 : CW ((((branches123).drop 24).take 12).all gateOK122) := mchain cert125 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def cert127 : CW ((((branches123).drop 36).take 12).all gateOK122) := mchain cert126 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def cert128 : CW ((((branches123).drop 48).take 12).all gateOK122) := mchain cert127 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def cert129 : CW ((((branches123).drop 60).take 12).all gateOK122) := mchain cert128 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def cert130 : CW ((((branches123).drop 72).take 12).all gateOK122) := mchain cert129 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def cert131 : CW ((((branches123).drop 84).take 6).all gateOK122) := mchain cert130 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def cert132 : CW (((branches123).drop 90).all gateOK122) := mchain cert131 (by decide +kernel)
private theorem part133 : ((branches123).drop 84).all gateOK122 = true := all_next _ _ 84 6 cert131.2 cert132.2
private theorem part134 : ((branches123).drop 72).all gateOK122 = true := all_next _ _ 72 12 cert130.2 part133
private theorem part135 : ((branches123).drop 60).all gateOK122 = true := all_next _ _ 60 12 cert129.2 part134
private theorem part136 : ((branches123).drop 48).all gateOK122 = true := all_next _ _ 48 12 cert128.2 part135
private theorem part137 : ((branches123).drop 36).all gateOK122 = true := all_next _ _ 36 12 cert127.2 part136
private theorem part138 : ((branches123).drop 24).all gateOK122 = true := all_next _ _ 24 12 cert126.2 part137
private theorem part139 : ((branches123).drop 12).all gateOK122 = true := all_next _ _ 12 12 cert125.2 part138
private theorem part140 : ((branches123).drop 0).all gateOK122 = true := all_next _ _ 0 12 cert124.2 part139
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem noStart141 : ¬live bopP uopP M60 8 initial119.toFinset := by
  intro h
  have yes := cut_complete boxes120 valid121 8 initial119 (by decide +kernel) h
  have no := Four.children_no boxes120 6 initial119 (by decide +kernel) (by simpa using part140)
  simp [yes] at no
private def domain142 : List (List Nat) := [initial119]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem noBuild118 : ¬build bopP uopP M60 8 inputs117.toFinset := by
  apply build_cases 8 inputs117 (by decide +kernel) domain142 (by decide +kernel)
  intro l hl
  simp only [domain142,List.mem_cons,List.not_mem_nil,or_false] at hl
  subst l;exact noStart141

private def select143 : List Nat := [33,33,33,41,41,41,46,46,46,50,50,50,30,30,30,28,28,22,22,33,33,41,41,46,46,50,50,30,30,28,28,28,22,22,22,33,33,33,41,41,41,46,46,46,50,50,50,30,30,30,28,28,22,22,33,33,41,41,46,46,69,66,63,69,66,83,66,70,63,70,63,83,69,70,83,66,83,63,83,70,83,70,63,69,83,69,66,66,63,69,70,63,69,66,70,69,66,63,69,66,83,66,70,63,70,63,83,69,70,83,66,83,63,83,70,83,70,63,69,83]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem minor144 : ¬live bopP uopP M60 11 root116.toFinset := by
  apply minor_bound_trim select143 inputs117 root116 8 3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact noBuild118
private def root145 : List Nat := [(1128236402608563*1152921504606846976+2047),(4512397138067456*1152921504606846976+8585740288),(720699964540453440*1152921504606846976+288300736305954816),(64036729880855560*1152921504606846976+864620759710957568),(369435984263417868*1152921504606846976+128878379023),(18297110604564625*1152921504606846976+2061819213824),(576549005828423744*1152921504606846976+145170720044056688),(7896693928960290*1152921504606846976+1007748586345070592)]
private def select146 : List Nat := [18,18,11,11,33,33,37,37,0,0,7,7,18,11,33,37,0,7,18,18,11,11,33,33,37,37,0,0,7,7,18,11,33,37,0,7,18,18,11,11,33,33,37,37,0,0,7,7,18,11,33,37,0,7,18,18,11,11,33,33,62,69,62,60,62,69,69,60,62,60,69,60,60,69,60,62,69,62,62,69,62,60,62,69,69,60,62,60,69,60,60,69,60,62,69,62,62,69,62,60,62,69,69,60,62,60,69,60,60,69,60,62,69,62,62,69,62,60,62,69]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem minor147 : ¬live bopP uopP M60 11 root145.toFinset := by
  apply minor_bound_trim select146 inputs11 root145 7 4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact noBuild12
private def root148 : List Nat := [(362544176644861956*1152921504606846976+4192256),(4512397138067456*1152921504606846976+8585740288),(720699964540453440*1152921504606846976+288300736305954816),(64036729880855560*1152921504606846976+864620759710957568),(369435984263417868*1152921504606846976+128878379023),(18297110604564625*1152921504606846976+2061819213824),(576549005828423744*1152921504606846976+145170720044056688),(7896693928960290*1152921504606846976+1007748586345070592)]
private def select149 : List Nat := [7,7,0,0,37,37,33,33,11,11,18,18,7,0,37,33,11,18,7,7,0,0,37,37,33,33,11,11,18,18,7,0,37,33,11,18,7,7,0,0,37,37,33,33,11,11,18,18,7,0,37,33,11,18,7,7,0,0,37,37,60,69,60,62,60,69,69,62,60,62,69,62,62,69,62,60,69,60,60,69,60,62,60,69,69,62,60,62,69,62,62,69,62,60,69,60,60,69,60,62,60,69,69,62,60,62,69,62,62,69,62,60,69,60,60,69,60,62,60,69]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem minor150 : ¬live bopP uopP M60 11 root148.toFinset := by
  apply minor_bound_trim select149 inputs11 root148 7 4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact noBuild12
private def root151 : List Nat := [(1128236402608563*1152921504606846976+2047),(362544176644861956*1152921504606846976+4192256),(4512397138067456*1152921504606846976+8585740288),(720699964540453440*1152921504606846976+288300736305954816),(64036729880855560*1152921504606846976+864620759710957568),(369435984263417868*1152921504606846976+128878379023),(18297110604564625*1152921504606846976+2061819213824),(576549005828423744*1152921504606846976+145170720044056688),(7896693928960290*1152921504606846976+1007748586345070592)]
private def inputs152 : List Nat := [(1128726196682834*1152921504606846976+868084225121812928),(148662908027536644*1152921504606846976+67554264995463175),(239038384040454020*1152921504606846976+864829667046068160),(289500153948180571*1152921504606846976+270218142313611327),(378746903764415113*1152921504606846976+985162821169152),(624382966618212384*1152921504606846976+17873695247167488)]
private def initial154 : List Nat := [(1128726196682834*1152921504606846976+868084225121812928),(148662908027536644*1152921504606846976+67554264995463175),(239038384040454020*1152921504606846976+864829667046068160),(289500153948180571*1152921504606846976+270218142313611327),(378746903764415113*1152921504606846976+985162821169152)]
private def select155 : List Nat := [9,9,9,0,0,3,3,12,12,12,17,17,9,0,0,3,3,12,17,17,9,9,9,0,0,3,3,12,12,12,17,17,9,0,0,3,3,12,17,17,9,9,9,0,0,3,3,12,12,12,17,17,9,0,0,3,3,12,17,17,67,62,65,62,60,60,65,67,60,65,62,65,60,67,65,67,62,62,67,60,67,62,65,62,60,60,65,67,60,65,62,65,60,67,65,67,62,62,67,60,67,62,65,62,60,60,65,67,60,65,62,65,60,67,65,67,62,62,67,60]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem minor156 : ¬live bopP uopP M60 8 initial154.toFinset := by
  apply minor_bound_trim select155 inputs20 initial154 7 1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact noBuild21
private def initial157 : List Nat := [(1128726196682834*1152921504606846976+868084225121812928),(148662908027536644*1152921504606846976+67554264995463175),(239038384040454020*1152921504606846976+864829667046068160),(378746903764415113*1152921504606846976+985162821169152),(624382966618212384*1152921504606846976+17873695247167488)]
private def select158 : List Nat := [3,3,0,0,15,15,17,17,6,6,9,9,3,0,15,17,6,9,3,3,0,0,15,15,17,17,6,6,9,9,3,0,15,17,6,9,3,3,0,0,15,15,17,17,6,6,9,9,3,0,15,17,6,9,3,3,0,0,15,15,61,65,61,62,61,65,65,62,61,62,65,62,62,65,62,61,65,61,61,65,61,62,61,65,65,62,61,62,65,62,62,65,62,61,65,61,61,65,61,62,61,65,65,62,61,62,65,62,62,65,62,61,65,61,61,65,61,62,61,65]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem minor159 : ¬live bopP uopP M60 8 initial157.toFinset := by
  apply minor_bound_trim select158 inputs11 initial157 7 1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact noBuild12
private def initial160 : List Nat := [(1128726196682834*1152921504606846976+868084225121812928),(148662908027536644*1152921504606846976+67554264995463175),(289500153948180571*1152921504606846976+270218142313611327),(378746903764415113*1152921504606846976+985162821169152),(624382966618212384*1152921504606846976+17873695247167488)]
private def select161 : List Nat := [9,9,6,6,17,17,15,15,0,0,3,3,9,6,17,15,0,3,9,9,6,6,17,17,15,15,0,0,3,3,9,6,17,15,0,3,9,9,6,6,17,17,15,15,0,0,3,3,9,6,17,15,0,3,9,9,6,6,17,17,62,65,62,61,62,65,65,61,62,61,65,61,61,65,61,62,65,62,62,65,62,61,62,65,65,61,62,61,65,61,61,65,61,62,65,62,62,65,62,61,62,65,65,61,62,61,65,61,61,65,61,62,65,62,62,65,62,61,62,65]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem minor162 : ¬live bopP uopP M60 8 initial160.toFinset := by
  apply minor_bound_trim select161 inputs11 initial160 7 1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact noBuild12
private def initial163 : List Nat := [(1128726196682834*1152921504606846976+868084225121812928),(148662908027536644*1152921504606846976+67554264995463175),(239038384040454020*1152921504606846976+864829667046068160),(289500153948180571*1152921504606846976+270218142313611327),(378746903764415113*1152921504606846976+985162821169152),(624382966618212384*1152921504606846976+17873695247167488)]
private def boxes164 : List Packed := [⟨⟨3,15,61,65⟩,(34*1152921504606846976+32776),32776⟩,⟨⟨9,12,67,65⟩,(160*1152921504606846976+4608),4608⟩,⟨⟨0,3,60,61⟩,3458764513820540937,9⟩,⟨⟨6,9,67,62⟩,(132*1152921504606846976+576),576⟩,⟨⟨9,17,62,65⟩,(36*1152921504606846976+131584),131584⟩,⟨⟨0,6,61,62⟩,6917529027641081921,65⟩,⟨⟨3,12,60,65⟩,(33*1152921504606846976+4104),4104⟩,⟨⟨3,9,60,67⟩,(129*1152921504606846976+520),520⟩,⟨⟨12,17,67,62⟩,(132*1152921504606846976+135168),135168⟩,⟨⟨12,15,60,61⟩,3458764513820577792,36864⟩,⟨⟨3,15,60,65⟩,(33*1152921504606846976+32776),32776⟩,⟨⟨3,17,61,65⟩,(34*1152921504606846976+131080),131080⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem valid165 : boxes164.all (fun f => decide (Valid f.q)) = true := by decide +kernel
private abbrev branches167 := kidsL 7 initial163
private abbrev gateOK166 := fun w => !cut boxes164 7 w
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def cert168 : CW ((((branches167).drop 0).take 12).all gateOK166) := mchain cert132 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def cert169 : CW ((((branches167).drop 12).take 12).all gateOK166) := mchain cert168 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def cert170 : CW ((((branches167).drop 24).take 12).all gateOK166) := mchain cert169 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def cert171 : CW ((((branches167).drop 36).take 12).all gateOK166) := mchain cert170 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def cert172 : CW ((((branches167).drop 48).take 12).all gateOK166) := mchain cert171 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def cert173 : CW ((((branches167).drop 60).take 12).all gateOK166) := mchain cert172 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def cert174 : CW ((((branches167).drop 72).take 12).all gateOK166) := mchain cert173 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def cert175 : CW ((((branches167).drop 84).take 12).all gateOK166) := mchain cert174 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def cert176 : CW ((((branches167).drop 96).take 12).all gateOK166) := mchain cert175 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def cert177 : CW ((((branches167).drop 108).take 12).all gateOK166) := mchain cert176 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def cert178 : CW ((((branches167).drop 120).take 12).all gateOK166) := mchain cert177 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def cert179 : CW (((branches167).drop 132).all gateOK166) := mchain cert178 (by decide +kernel)
private theorem part180 : ((branches167).drop 120).all gateOK166 = true := all_next _ _ 120 12 cert178.2 cert179.2
private theorem part181 : ((branches167).drop 108).all gateOK166 = true := all_next _ _ 108 12 cert177.2 part180
private theorem part182 : ((branches167).drop 96).all gateOK166 = true := all_next _ _ 96 12 cert176.2 part181
private theorem part183 : ((branches167).drop 84).all gateOK166 = true := all_next _ _ 84 12 cert175.2 part182
private theorem part184 : ((branches167).drop 72).all gateOK166 = true := all_next _ _ 72 12 cert174.2 part183
private theorem part185 : ((branches167).drop 60).all gateOK166 = true := all_next _ _ 60 12 cert173.2 part184
private theorem part186 : ((branches167).drop 48).all gateOK166 = true := all_next _ _ 48 12 cert172.2 part185
private theorem part187 : ((branches167).drop 36).all gateOK166 = true := all_next _ _ 36 12 cert171.2 part186
private theorem part188 : ((branches167).drop 24).all gateOK166 = true := all_next _ _ 24 12 cert170.2 part187
private theorem part189 : ((branches167).drop 12).all gateOK166 = true := all_next _ _ 12 12 cert169.2 part188
private theorem part190 : ((branches167).drop 0).all gateOK166 = true := all_next _ _ 0 12 cert168.2 part189
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem noStart191 : ¬live bopP uopP M60 8 initial163.toFinset := by
  intro h
  have yes := cut_complete boxes164 valid165 8 initial163 (by decide +kernel) h
  have no := Four.children_no boxes164 6 initial163 (by decide +kernel) (by simpa using part190)
  simp [yes] at no
private def domain192 : List (List Nat) := [initial154,initial157,initial160,initial163]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem noBuild153 : ¬build bopP uopP M60 8 inputs152.toFinset := by
  apply build_cases 8 inputs152 (by decide +kernel) domain192 (by decide +kernel)
  intro l hl
  simp only [domain192,List.mem_cons,List.not_mem_nil,or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl
  · exact minor156
  · exact minor159
  · exact minor162
  · exact noStart191

private def select193 : List Nat := [0,0,0,7,7,7,11,11,11,18,18,18,41,41,41,37,37,33,33,0,0,7,7,11,11,18,18,41,41,37,37,37,33,33,33,0,0,0,7,7,7,11,11,11,18,18,18,41,41,41,37,37,33,33,0,0,7,7,11,11,61,60,62,61,60,69,60,73,62,73,62,69,61,73,69,60,69,62,69,73,69,73,62,61,69,61,60,60,62,61,73,62,61,60,73,61,60,62,61,60,69,60,73,62,73,62,69,61,73,69,60,69,62,69,73,69,73,62,61,69]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem minor194 : ¬live bopP uopP M60 11 root151.toFinset := by
  apply minor_bound_trim select193 inputs152 root151 8 3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact noBuild153
private def root195 : List Nat := [(1128236402608563*1152921504606846976+2047),(362544176644861956*1152921504606846976+4192256),(4512397138067456*1152921504606846976+8585740288),(720699964540453440*1152921504606846976+288300736305954816),(369435984263417868*1152921504606846976+128878379023),(18297110604564625*1152921504606846976+2061819213824),(180742709981480448*1152921504606846976+7520126848),(7896693928960290*1152921504606846976+1007748586345070592)]
private def select196 : List Nat := [46,46,50,50,33,33,41,41,0,0,4,4,46,50,33,41,0,4,46,46,50,50,33,33,41,41,0,0,4,4,46,50,33,41,0,4,46,46,50,50,33,33,41,41,0,0,4,4,46,50,33,41,0,4,46,46,50,50,33,33,63,66,63,61,63,66,66,61,63,61,66,61,61,66,61,63,66,63,63,66,63,61,63,66,66,61,63,61,66,61,61,66,61,63,66,63,63,66,63,61,63,66,66,61,63,61,66,61,61,66,61,63,66,63,63,66,63,61,63,66]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem minor197 : ¬live bopP uopP M60 11 root195.toFinset := by
  apply minor_bound_trim select196 inputs11 root195 7 4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact noBuild12
private def root198 : List Nat := [(1128236402608563*1152921504606846976+2047),(362544176644861956*1152921504606846976+4192256),(4512397138067456*1152921504606846976+8585740288),(64036729880855560*1152921504606846976+864620759710957568),(369435984263417868*1152921504606846976+128878379023),(18297110604564625*1152921504606846976+2061819213824),(180742709981480448*1152921504606846976+7520126848),(7896693928960290*1152921504606846976+1007748586345070592)]
private def select199 : List Nat := [15,15,15,0,0,4,4,41,41,41,33,33,15,0,0,4,4,41,33,33,15,15,15,0,0,4,4,41,41,41,33,33,15,0,0,4,4,41,33,33,15,15,15,0,0,4,4,41,41,41,33,33,15,0,0,4,4,41,33,33,73,62,66,62,61,61,66,73,61,66,62,66,61,73,66,73,62,62,73,61,73,62,66,62,61,61,66,73,61,66,62,66,61,73,66,73,62,62,73,61,73,62,66,62,61,61,66,73,61,66,62,66,61,73,66,73,62,62,73,61]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem minor200 : ¬live bopP uopP M60 11 root198.toFinset := by
  apply minor_bound_trim select199 inputs20 root198 7 4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact noBuild21
private def root201 : List Nat := [(1128236402608563*1152921504606846976+2047),(362544176644861956*1152921504606846976+4192256),(720699964540453440*1152921504606846976+288300736305954816),(64036729880855560*1152921504606846976+864620759710957568),(369435984263417868*1152921504606846976+128878379023),(18297110604564625*1152921504606846976+2061819213824),(180742709981480448*1152921504606846976+7520126848),(7896693928960290*1152921504606846976+1007748586345070592)]
private def select202 : List Nat := [28,28,22,22,41,41,33,33,50,50,46,46,28,22,41,33,50,46,28,28,22,22,41,41,33,33,50,50,46,46,28,22,41,33,50,46,28,28,22,22,41,41,33,33,50,50,46,46,28,22,41,33,50,46,28,28,22,22,41,41,83,66,83,63,83,66,66,63,83,63,66,63,63,66,63,83,66,83,83,66,83,63,83,66,66,63,83,63,66,63,63,66,63,83,66,83,83,66,83,63,83,66,66,63,83,63,66,63,63,66,63,83,66,83,83,66,83,63,83,66]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem minor203 : ¬live bopP uopP M60 11 root201.toFinset := by
  apply minor_bound_trim select202 inputs11 root201 7 4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact noBuild12
private def root204 : List Nat := [(1128236402608563*1152921504606846976+2047),(4512397138067456*1152921504606846976+8585740288),(720699964540453440*1152921504606846976+288300736305954816),(64036729880855560*1152921504606846976+864620759710957568),(369435984263417868*1152921504606846976+128878379023),(18297110604564625*1152921504606846976+2061819213824),(180742709981480448*1152921504606846976+7520126848),(7896693928960290*1152921504606846976+1007748586345070592)]
private def select205 : List Nat := [15,15,11,11,33,33,37,37,0,0,4,4,15,11,33,37,0,4,15,15,11,11,33,33,37,37,0,0,4,4,15,11,33,37,0,4,15,15,11,11,33,33,37,37,0,0,4,4,15,11,33,37,0,4,15,15,11,11,33,33,62,66,62,60,62,66,66,60,62,60,66,60,60,66,60,62,66,62,62,66,62,60,62,66,66,60,62,60,66,60,60,66,60,62,66,62,62,66,62,60,62,66,66,60,62,60,66,60,60,66,60,62,66,62,62,66,62,60,62,66]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem minor206 : ¬live bopP uopP M60 11 root204.toFinset := by
  apply minor_bound_trim select205 inputs11 root204 7 4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact noBuild12
private def root207 : List Nat := [(362544176644861956*1152921504606846976+4192256),(4512397138067456*1152921504606846976+8585740288),(720699964540453440*1152921504606846976+288300736305954816),(64036729880855560*1152921504606846976+864620759710957568),(369435984263417868*1152921504606846976+128878379023),(18297110604564625*1152921504606846976+2061819213824),(180742709981480448*1152921504606846976+7520126848),(7896693928960290*1152921504606846976+1007748586345070592)]
private def select208 : List Nat := [4,4,0,0,37,37,33,33,11,11,15,15,4,0,37,33,11,15,4,4,0,0,37,37,33,33,11,11,15,15,4,0,37,33,11,15,4,4,0,0,37,37,33,33,11,11,15,15,4,0,37,33,11,15,4,4,0,0,37,37,60,66,60,62,60,66,66,62,60,62,66,62,62,66,62,60,66,60,60,66,60,62,60,66,66,62,60,62,66,62,62,66,62,60,66,60,60,66,60,62,60,66,66,62,60,62,66,62,62,66,62,60,66,60,60,66,60,62,60,66]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem minor209 : ¬live bopP uopP M60 11 root207.toFinset := by
  apply minor_bound_trim select208 inputs11 root207 7 4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact noBuild12
private def root210 : List Nat := [(1128236402608563*1152921504606846976+2047),(362544176644861956*1152921504606846976+4192256),(4512397138067456*1152921504606846976+8585740288),(720699964540453440*1152921504606846976+288300736305954816),(64036729880855560*1152921504606846976+864620759710957568),(369435984263417868*1152921504606846976+128878379023),(18297110604564625*1152921504606846976+2061819213824),(180742709981480448*1152921504606846976+7520126848),(7896693928960290*1152921504606846976+1007748586345070592)]
private def select211 : List Nat := [0,0,0,4,4,4,11,11,11,15,15,15,41,41,41,37,37,33,33,0,0,4,4,11,11,15,15,41,41,37,37,37,33,33,33,0,0,0,4,4,4,11,11,11,15,15,15,41,41,41,37,37,33,33,0,0,4,4,11,11,61,60,62,61,60,66,60,73,62,73,62,66,61,73,66,60,66,62,66,73,66,73,62,61,66,61,60,60,62,61,73,62,61,60,73,61,60,62,61,60,66,60,73,62,73,62,66,61,73,66,60,66,62,66,73,66,73,62,61,66]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem minor212 : ¬live bopP uopP M60 11 root210.toFinset := by
  apply minor_bound_trim select211 inputs152 root210 8 3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact noBuild153
private def root213 : List Nat := [(1128236402608563*1152921504606846976+2047),(362544176644861956*1152921504606846976+4192256),(4512397138067456*1152921504606846976+8585740288),(720699964540453440*1152921504606846976+288300736305954816),(369435984263417868*1152921504606846976+128878379023),(576549005828423744*1152921504606846976+145170720044056688),(180742709981480448*1152921504606846976+7520126848),(7896693928960290*1152921504606846976+1007748586345070592)]
private def select214 : List Nat := [50,50,50,50,0,0,0,0,11,11,11,11,50,50,0,0,11,11,50,50,50,50,0,0,0,0,11,11,11,11,50,50,0,0,11,11,50,50,50,50,0,0,0,0,11,11,11,11,50,50,0,0,11,11,50,50,50,50,0,0,74,63,61,73,63,60,61,62,74,60,62,73,60,62,74,73,63,61,74,63,61,73,63,60,61,62,74,60,62,73,60,62,74,73,63,61,74,63,61,73,63,60,61,62,74,60,62,73,60,62,74,73,63,61,74,63,61,73,63,60]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem minor215 : ¬live bopP uopP M60 11 root213.toFinset := by
  apply minor_bound_trim select214 inputs29 root213 7 4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact noBuild30
private def root216 : List Nat := [(1128236402608563*1152921504606846976+2047),(362544176644861956*1152921504606846976+4192256),(4512397138067456*1152921504606846976+8585740288),(64036729880855560*1152921504606846976+864620759710957568),(369435984263417868*1152921504606846976+128878379023),(576549005828423744*1152921504606846976+145170720044056688),(180742709981480448*1152921504606846976+7520126848),(7896693928960290*1152921504606846976+1007748586345070592)]
private def select217 : List Nat := [37,37,33,33,4,4,0,0,15,15,11,11,37,33,4,0,15,11,37,37,33,33,4,4,0,0,15,15,11,11,37,33,4,0,15,11,37,37,33,33,4,4,0,0,15,15,11,11,37,33,4,0,15,11,37,37,33,33,4,4,66,60,66,62,66,60,60,62,66,62,60,62,62,60,62,66,60,66,66,60,66,62,66,60,60,62,66,62,60,62,62,60,62,66,60,66,66,60,66,62,66,60,60,62,66,62,60,62,62,60,62,66,60,66,66,60,66,62,66,60]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem minor218 : ¬live bopP uopP M60 11 root216.toFinset := by
  apply minor_bound_trim select217 inputs11 root216 7 4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact noBuild12
private def root219 : List Nat := [(1128236402608563*1152921504606846976+2047),(362544176644861956*1152921504606846976+4192256),(720699964540453440*1152921504606846976+288300736305954816),(64036729880855560*1152921504606846976+864620759710957568),(369435984263417868*1152921504606846976+128878379023),(576549005828423744*1152921504606846976+145170720044056688),(180742709981480448*1152921504606846976+7520126848),(7896693928960290*1152921504606846976+1007748586345070592)]
private def select220 : List Nat := [25,25,28,28,50,50,46,46,41,41,37,37,25,28,50,46,41,37,25,25,28,28,50,50,46,46,41,41,37,37,25,28,50,46,41,37,25,25,28,28,50,50,46,46,41,41,37,37,25,28,50,46,41,37,25,25,28,28,50,50,83,74,83,66,83,74,74,66,83,66,74,66,66,74,66,83,74,83,83,74,83,66,83,74,74,66,83,66,74,66,66,74,66,83,74,83,83,74,83,66,83,74,74,66,83,66,74,66,66,74,66,83,74,83,83,74,83,66,83,74]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem minor221 : ¬live bopP uopP M60 11 root219.toFinset := by
  apply minor_bound_trim select220 inputs11 root219 7 4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact noBuild12
private def root222 : List Nat := [(1128236402608563*1152921504606846976+2047),(4512397138067456*1152921504606846976+8585740288),(720699964540453440*1152921504606846976+288300736305954816),(64036729880855560*1152921504606846976+864620759710957568),(369435984263417868*1152921504606846976+128878379023),(576549005828423744*1152921504606846976+145170720044056688),(180742709981480448*1152921504606846976+7520126848),(7896693928960290*1152921504606846976+1007748586345070592)]
private def select223 : List Nat := [11,11,15,15,0,0,4,4,33,33,37,37,11,15,0,4,33,37,11,11,15,15,0,0,4,4,33,33,37,37,11,15,0,4,33,37,11,11,15,15,0,0,4,4,33,33,37,37,11,15,0,4,33,37,11,11,15,15,0,0,62,60,62,66,62,60,60,66,62,66,60,66,66,60,66,62,60,62,62,60,62,66,62,60,60,66,62,66,60,66,66,60,66,62,60,62,62,60,62,66,62,60,60,66,62,66,60,66,66,60,66,62,60,62,62,60,62,66,62,60]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem minor224 : ¬live bopP uopP M60 11 root222.toFinset := by
  apply minor_bound_trim select223 inputs11 root222 7 4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact noBuild12
private def root225 : List Nat := [(362544176644861956*1152921504606846976+4192256),(4512397138067456*1152921504606846976+8585740288),(720699964540453440*1152921504606846976+288300736305954816),(64036729880855560*1152921504606846976+864620759710957568),(369435984263417868*1152921504606846976+128878379023),(576549005828423744*1152921504606846976+145170720044056688),(180742709981480448*1152921504606846976+7520126848),(7896693928960290*1152921504606846976+1007748586345070592)]
private def select226 : List Nat := [0,0,0,0,50,50,50,50,11,11,11,11,0,0,50,50,11,11,0,0,0,0,50,50,50,50,11,11,11,11,0,0,50,50,11,11,0,0,0,0,50,50,50,50,11,11,11,11,0,0,50,50,11,11,0,0,0,0,50,50,60,61,63,62,61,74,63,73,60,74,73,62,74,73,60,62,61,63,60,61,63,62,61,74,63,73,60,74,73,62,74,73,60,62,61,63,60,61,63,62,61,74,63,73,60,74,73,62,74,73,60,62,61,63,60,61,63,62,61,74]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem minor227 : ¬live bopP uopP M60 11 root225.toFinset := by
  apply minor_bound_trim select226 inputs29 root225 7 4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact noBuild30
private def root228 : List Nat := [(1128236402608563*1152921504606846976+2047),(362544176644861956*1152921504606846976+4192256),(4512397138067456*1152921504606846976+8585740288),(720699964540453440*1152921504606846976+288300736305954816),(64036729880855560*1152921504606846976+864620759710957568),(369435984263417868*1152921504606846976+128878379023),(576549005828423744*1152921504606846976+145170720044056688),(180742709981480448*1152921504606846976+7520126848),(7896693928960290*1152921504606846976+1007748586345070592)]
private def inputs229 : List Nat := [(564059348926720*1152921504606846976+1151795604960079872),(9007268550410304*1152921504606846976+1125762476019200),(38985672842806660*1152921504606846976+33105611261312),(148636929645266952*1152921504606846976+865781846007367695),(220984795030079528*1152921504606846976+135291699696),(378630042768708129*1152921504606846976+16890560212898304),(922365381677430423*1152921504606846976+1879048207)]
private def initial231 : List Nat := [(564059348926720*1152921504606846976+1151795604960079872),(9007268550410304*1152921504606846976+1125762476019200),(38985672842806660*1152921504606846976+33105611261312),(148636929645266952*1152921504606846976+865781846007367695),(220984795030079528*1152921504606846976+135291699696),(378630042768708129*1152921504606846976+16890560212898304)]
private def boxes232 : List Packed := [⟨⟨0,4,61,63⟩,(10*1152921504606846976+17),17⟩,⟨⟨12,13,60,61⟩,3458764513820553216,12288⟩,⟨⟨4,7,61,62⟩,6917529027641082000,144⟩,⟨⟨0,14,62,68⟩,(260*1152921504606846976+16385),16385⟩,⟨⟨7,14,63,68⟩,(264*1152921504606846976+16512),16512⟩,⟨⟨10,13,62,66⟩,(68*1152921504606846976+9216),9216⟩,⟨⟨4,9,60,66⟩,(65*1152921504606846976+528),528⟩,⟨⟨9,13,60,66⟩,(65*1152921504606846976+8704),8704⟩,⟨⟨4,11,63,66⟩,(72*1152921504606846976+2064),2064⟩,⟨⟨10,13,66,68⟩,(320*1152921504606846976+9216),9216⟩,⟨⟨0,7,62,63⟩,(12*1152921504606846976+129),129⟩,⟨⟨0,11,61,66⟩,(66*1152921504606846976+2049),2049⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem valid233 : boxes232.all (fun f => decide (Valid f.q)) = true := by decide +kernel
private abbrev branches235 := kidsL 8 initial231
private abbrev gateOK234 := fun w => !cut boxes232 8 w
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def cert236 : CW ((((branches235).drop 0).take 12).all gateOK234) := mchain cert179 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def cert237 : CW ((((branches235).drop 12).take 12).all gateOK234) := mchain cert236 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def cert238 : CW ((((branches235).drop 24).take 12).all gateOK234) := mchain cert237 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def cert239 : CW ((((branches235).drop 36).take 12).all gateOK234) := mchain cert238 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def cert240 : CW ((((branches235).drop 48).take 12).all gateOK234) := mchain cert239 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def cert241 : CW ((((branches235).drop 60).take 12).all gateOK234) := mchain cert240 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def cert242 : CW ((((branches235).drop 72).take 12).all gateOK234) := mchain cert241 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def cert243 : CW ((((branches235).drop 84).take 12).all gateOK234) := mchain cert242 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def cert244 : CW ((((branches235).drop 96).take 12).all gateOK234) := mchain cert243 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def cert245 : CW ((((branches235).drop 108).take 12).all gateOK234) := mchain cert244 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def cert246 : CW ((((branches235).drop 120).take 12).all gateOK234) := mchain cert245 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def cert247 : CW (((branches235).drop 132).all gateOK234) := mchain cert246 (by decide +kernel)
private theorem part248 : ((branches235).drop 120).all gateOK234 = true := all_next _ _ 120 12 cert246.2 cert247.2
private theorem part249 : ((branches235).drop 108).all gateOK234 = true := all_next _ _ 108 12 cert245.2 part248
private theorem part250 : ((branches235).drop 96).all gateOK234 = true := all_next _ _ 96 12 cert244.2 part249
private theorem part251 : ((branches235).drop 84).all gateOK234 = true := all_next _ _ 84 12 cert243.2 part250
private theorem part252 : ((branches235).drop 72).all gateOK234 = true := all_next _ _ 72 12 cert242.2 part251
private theorem part253 : ((branches235).drop 60).all gateOK234 = true := all_next _ _ 60 12 cert241.2 part252
private theorem part254 : ((branches235).drop 48).all gateOK234 = true := all_next _ _ 48 12 cert240.2 part253
private theorem part255 : ((branches235).drop 36).all gateOK234 = true := all_next _ _ 36 12 cert239.2 part254
private theorem part256 : ((branches235).drop 24).all gateOK234 = true := all_next _ _ 24 12 cert238.2 part255
private theorem part257 : ((branches235).drop 12).all gateOK234 = true := all_next _ _ 12 12 cert237.2 part256
private theorem part258 : ((branches235).drop 0).all gateOK234 = true := all_next _ _ 0 12 cert236.2 part257
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem noStart259 : ¬live bopP uopP M60 9 initial231.toFinset := by
  intro h
  have yes := cut_complete boxes232 valid233 9 initial231 (by decide +kernel) h
  have no := Four.children_no boxes232 7 initial231 (by decide +kernel) (by simpa using part258)
  simp [yes] at no
private def initial260 : List Nat := [(564059348926720*1152921504606846976+1151795604960079872),(9007268550410304*1152921504606846976+1125762476019200),(38985672842806660*1152921504606846976+33105611261312),(148636929645266952*1152921504606846976+865781846007367695),(378630042768708129*1152921504606846976+16890560212898304),(922365381677430423*1152921504606846976+1879048207)]
private def select261 : List Nat := [4,4,7,7,11,11,10,10,14,14,13,13,4,7,11,10,14,13,4,4,7,7,11,11,10,10,14,14,13,13,4,7,11,10,14,13,4,4,7,7,11,11,10,10,14,14,13,13,4,7,11,10,14,13,4,4,7,7,11,11,63,66,63,68,63,66,66,68,63,68,66,68,68,66,68,63,66,63,63,66,63,68,63,66,66,68,63,68,66,68,68,66,68,63,66,63,63,66,63,68,63,66,66,68,63,68,66,68,68,66,68,63,66,63,63,66,63,68,63,66]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem minor262 : ¬live bopP uopP M60 9 initial260.toFinset := by
  apply minor_bound_trim select261 inputs11 initial260 7 2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact noBuild12
private def initial263 : List Nat := [(564059348926720*1152921504606846976+1151795604960079872),(38985672842806660*1152921504606846976+33105611261312),(148636929645266952*1152921504606846976+865781846007367695),(220984795030079528*1152921504606846976+135291699696),(378630042768708129*1152921504606846976+16890560212898304),(922365381677430423*1152921504606846976+1879048207)]
private def inputs264 : List Nat := [(4578918455641160*1152921504606846976+67555089628200975),(22912210770925160*1152921504606846976+1081003548578154480),(145258972295741700*1152921504606846976+868191977533916928),(378762073281403425*1152921504606846976+985162653382656),(1082149751684614423*1152921504606846976+54044226321383439)]
private def boxes266 : List Packed := [⟨⟨4,11,65,67⟩,(160*1152921504606846976+2064),2064⟩,⟨⟨4,16,63,67⟩,(136*1152921504606846976+65552),65552⟩,⟨⟨4,8,65,63⟩,(40*1152921504606846976+272),272⟩,⟨⟨11,14,61,67⟩,(130*1152921504606846976+18432),18432⟩,⟨⟨0,8,62,63⟩,(12*1152921504606846976+257),257⟩,⟨⟨4,8,61,62⟩,6917529027641082128,272⟩,⟨⟨4,14,62,67⟩,(132*1152921504606846976+16400),16400⟩,⟨⟨0,11,60,61⟩,3458764513820542977,2049⟩,⟨⟨0,14,61,62⟩,6917529027641098241,16385⟩,⟨⟨0,4,61,63⟩,(10*1152921504606846976+17),17⟩,⟨⟨11,14,60,62⟩,5764607523034253312,18432⟩,⟨⟨0,16,61,67⟩,(130*1152921504606846976+65537),65537⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem valid267 : boxes266.all (fun f => decide (Valid f.q)) = true := by decide +kernel
private abbrev ok268 := fun w => !cutMinorOK boxes266 8 w
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def cert269 : CW ((((inputs264.sublists).drop 0).take 16).all ok268) := mchain cert247 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def cert270 : CW ((((inputs264.sublists).drop 16).take 16).all ok268) := mchain cert269 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def cert271 : CW (((inputs264.sublists).drop 32).all ok268) := mchain cert270 (by decide +kernel)
private theorem part272 : ((inputs264.sublists).drop 16).all ok268 = true := all_next _ _ 16 16 cert270.2 cert271.2
private theorem part273 : ((inputs264.sublists).drop 0).all ok268 = true := all_next _ _ 0 16 cert269.2 part272
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem noBuild265 : ¬build bopP uopP M60 8 inputs264.toFinset := cut_minor_impossible boxes266 valid267 8 inputs264 (by decide +kernel) (by simpa using part273)
private def select274 : List Nat := [0,0,0,0,4,4,4,4,7,7,7,9,9,9,10,10,11,11,0,0,4,4,7,7,7,9,9,9,10,10,10,10,11,11,11,11,0,0,0,0,4,4,4,4,7,7,7,9,9,9,10,10,11,11,0,0,4,4,7,7,60,61,62,63,61,65,63,66,62,65,63,60,65,66,62,66,63,66,65,66,60,62,60,61,66,61,62,63,60,61,65,63,60,61,62,65,60,61,62,63,61,65,63,66,62,65,63,60,65,66,62,66,63,66,65,66,60,62,60,61]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem minor275 : ¬live bopP uopP M60 9 initial263.toFinset := by
  apply minor_bound_trim select274 inputs264 initial263 8 1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact noBuild265
private def initial276 : List Nat := [(9007268550410304*1152921504606846976+1125762476019200),(38985672842806660*1152921504606846976+33105611261312),(148636929645266952*1152921504606846976+865781846007367695),(220984795030079528*1152921504606846976+135291699696),(378630042768708129*1152921504606846976+16890560212898304),(922365381677430423*1152921504606846976+1879048207)]
private def select277 : List Nat := [13,13,14,14,10,10,11,11,7,7,4,4,13,14,10,11,7,4,13,13,14,14,10,10,11,11,7,7,4,4,13,14,10,11,7,4,13,13,14,14,10,10,11,11,7,7,4,4,13,14,10,11,7,4,13,13,14,14,10,10,68,66,68,63,68,66,66,63,68,63,66,63,63,66,63,68,66,68,68,66,68,63,68,66,66,63,68,63,66,63,63,66,63,68,66,68,68,66,68,63,68,66,66,63,68,63,66,63,63,66,63,68,66,68,68,66,68,63,68,66]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem minor278 : ¬live bopP uopP M60 9 initial276.toFinset := by
  apply minor_bound_trim select277 inputs11 initial276 7 2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact noBuild12
private def initial279 : List Nat := [(564059348926720*1152921504606846976+1151795604960079872),(9007268550410304*1152921504606846976+1125762476019200),(38985672842806660*1152921504606846976+33105611261312),(148636929645266952*1152921504606846976+865781846007367695),(220984795030079528*1152921504606846976+135291699696),(378630042768708129*1152921504606846976+16890560212898304),(922365381677430423*1152921504606846976+1879048207)]
private abbrev branches281 := kidsL 8 initial279
private abbrev gateOK280 := fun w => !cut boxes232 8 w
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def cert282 : CW ((((branches281).drop 0).take 12).all gateOK280) := mchain cert271 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def cert283 : CW ((((branches281).drop 12).take 12).all gateOK280) := mchain cert282 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def cert284 : CW ((((branches281).drop 24).take 12).all gateOK280) := mchain cert283 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def cert285 : CW ((((branches281).drop 36).take 12).all gateOK280) := mchain cert284 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def cert286 : CW ((((branches281).drop 48).take 12).all gateOK280) := mchain cert285 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def cert287 : CW ((((branches281).drop 60).take 12).all gateOK280) := mchain cert286 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def cert288 : CW ((((branches281).drop 72).take 12).all gateOK280) := mchain cert287 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def cert289 : CW ((((branches281).drop 84).take 12).all gateOK280) := mchain cert288 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def cert290 : CW ((((branches281).drop 96).take 12).all gateOK280) := mchain cert289 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def cert291 : CW ((((branches281).drop 108).take 12).all gateOK280) := mchain cert290 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def cert292 : CW ((((branches281).drop 120).take 12).all gateOK280) := mchain cert291 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def cert293 : CW ((((branches281).drop 132).take 12).all gateOK280) := mchain cert292 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def cert294 : CW ((((branches281).drop 144).take 12).all gateOK280) := mchain cert293 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def cert295 : CW ((((branches281).drop 156).take 12).all gateOK280) := mchain cert294 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def cert296 : CW ((((branches281).drop 168).take 12).all gateOK280) := mchain cert295 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def cert297 : CW ((((branches281).drop 180).take 2).all gateOK280) := mchain cert296 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def cert298 : CW (((branches281).drop 182).all gateOK280) := mchain cert297 (by decide +kernel)
private theorem part299 : ((branches281).drop 180).all gateOK280 = true := all_next _ _ 180 2 cert297.2 cert298.2
private theorem part300 : ((branches281).drop 168).all gateOK280 = true := all_next _ _ 168 12 cert296.2 part299
private theorem part301 : ((branches281).drop 156).all gateOK280 = true := all_next _ _ 156 12 cert295.2 part300
private theorem part302 : ((branches281).drop 144).all gateOK280 = true := all_next _ _ 144 12 cert294.2 part301
private theorem part303 : ((branches281).drop 132).all gateOK280 = true := all_next _ _ 132 12 cert293.2 part302
private theorem part304 : ((branches281).drop 120).all gateOK280 = true := all_next _ _ 120 12 cert292.2 part303
private theorem part305 : ((branches281).drop 108).all gateOK280 = true := all_next _ _ 108 12 cert291.2 part304
private theorem part306 : ((branches281).drop 96).all gateOK280 = true := all_next _ _ 96 12 cert290.2 part305
private theorem part307 : ((branches281).drop 84).all gateOK280 = true := all_next _ _ 84 12 cert289.2 part306
private theorem part308 : ((branches281).drop 72).all gateOK280 = true := all_next _ _ 72 12 cert288.2 part307
private theorem part309 : ((branches281).drop 60).all gateOK280 = true := all_next _ _ 60 12 cert287.2 part308
private theorem part310 : ((branches281).drop 48).all gateOK280 = true := all_next _ _ 48 12 cert286.2 part309
private theorem part311 : ((branches281).drop 36).all gateOK280 = true := all_next _ _ 36 12 cert285.2 part310
private theorem part312 : ((branches281).drop 24).all gateOK280 = true := all_next _ _ 24 12 cert284.2 part311
private theorem part313 : ((branches281).drop 12).all gateOK280 = true := all_next _ _ 12 12 cert283.2 part312
private theorem part314 : ((branches281).drop 0).all gateOK280 = true := all_next _ _ 0 12 cert282.2 part313
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem noStart315 : ¬live bopP uopP M60 9 initial279.toFinset := by
  intro h
  have yes := cut_complete boxes232 valid233 9 initial279 (by decide +kernel) h
  have no := Four.children_no boxes232 7 initial279 (by decide +kernel) (by simpa using part314)
  simp [yes] at no
private def domain316 : List (List Nat) := [initial231,initial260,initial263,initial276,initial279]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem noBuild230 : ¬build bopP uopP M60 9 inputs229.toFinset := by
  apply build_cases 9 inputs229 (by decide +kernel) domain316 (by decide +kernel)
  intro l hl
  simp only [domain316,List.mem_cons,List.not_mem_nil,or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl
  · exact noStart259
  · exact minor262
  · exact minor275
  · exact minor278
  · exact noStart315

private def select317 : List Nat := [46,46,46,46,37,37,37,33,33,7,0,4,18,11,15,37,33,33,7,7,0,0,4,18,18,11,11,15,46,46,46,37,37,37,33,33,33,7,7,7,7,0,0,0,0,4,4,4,4,4,18,18,18,18,11,11,11,11,15,15,70,74,63,66,74,69,60,63,62,70,63,66,70,74,66,66,69,66,69,60,60,62,60,69,62,60,62,62,69,60,62,70,63,62,70,74,60,74,63,66,62,70,74,69,66,70,74,63,69,62,74,63,66,60,70,63,69,66,70,74]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem minor318 : ¬live bopP uopP M60 11 root228.toFinset := by
  apply minor_bound_trim select317 inputs229 root228 9 2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact noBuild230
private def root319 : List Nat := [(1128236402608563*1152921504606846976+2047),(362544176644861956*1152921504606846976+4192256),(4512397138067456*1152921504606846976+8585740288),(720699964540453440*1152921504606846976+288300736305954816),(18297110604564625*1152921504606846976+2061819213824),(576549005828423744*1152921504606846976+145170720044056688),(180742709981480448*1152921504606846976+7520126848),(7896693928960290*1152921504606846976+1007748586345070592)]
private def select320 : List Nat := [50,50,50,50,11,11,11,11,0,0,0,0,50,50,11,11,0,0,50,50,50,50,11,11,11,11,0,0,0,0,50,50,11,11,0,0,50,50,50,50,11,11,11,11,0,0,0,0,50,50,11,11,0,0,50,50,50,50,11,11,63,74,73,61,74,62,73,60,63,62,60,61,62,60,63,61,74,73,63,74,73,61,74,62,73,60,63,62,60,61,62,60,63,61,74,73,63,74,73,61,74,62,73,60,63,62,60,61,62,60,63,61,74,73,63,74,73,61,74,62]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem minor321 : ¬live bopP uopP M60 11 root319.toFinset := by
  apply minor_bound_trim select320 inputs29 root319 7 4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact noBuild30
private def root322 : List Nat := [(1128236402608563*1152921504606846976+2047),(362544176644861956*1152921504606846976+4192256),(4512397138067456*1152921504606846976+8585740288),(64036729880855560*1152921504606846976+864620759710957568),(18297110604564625*1152921504606846976+2061819213824),(576549005828423744*1152921504606846976+145170720044056688),(180742709981480448*1152921504606846976+7520126848),(7896693928960290*1152921504606846976+1007748586345070592)]
private def select323 : List Nat := [33,33,37,37,15,15,11,11,4,4,0,0,33,37,15,11,4,0,33,33,37,37,15,15,11,11,4,4,0,0,33,37,15,11,4,0,33,33,37,37,15,15,11,11,4,4,0,0,33,37,15,11,4,0,33,33,37,37,15,15,66,62,66,60,66,62,62,60,66,60,62,60,60,62,60,66,62,66,66,62,66,60,66,62,62,60,66,60,62,60,60,62,60,66,62,66,66,62,66,60,66,62,62,60,66,60,62,60,60,62,60,66,62,66,66,62,66,60,66,62]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem minor324 : ¬live bopP uopP M60 11 root322.toFinset := by
  apply minor_bound_trim select323 inputs11 root322 7 4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact noBuild12
private def root325 : List Nat := [(1128236402608563*1152921504606846976+2047),(362544176644861956*1152921504606846976+4192256),(720699964540453440*1152921504606846976+288300736305954816),(64036729880855560*1152921504606846976+864620759710957568),(18297110604564625*1152921504606846976+2061819213824),(576549005828423744*1152921504606846976+145170720044056688),(180742709981480448*1152921504606846976+7520126848),(7896693928960290*1152921504606846976+1007748586345070592)]
private def select326 : List Nat := [22,22,28,28,50,50,46,46,41,41,33,33,22,28,50,46,41,33,22,22,28,28,50,50,46,46,41,41,33,33,22,28,50,46,41,33,22,22,28,28,50,50,46,46,41,41,33,33,22,28,50,46,41,33,22,22,28,28,50,50,83,63,83,66,83,63,63,66,83,66,63,66,66,63,66,83,63,83,83,63,83,66,83,63,63,66,83,66,63,66,66,63,66,83,63,83,83,63,83,66,83,63,63,66,83,66,63,66,66,63,66,83,63,83,83,63,83,66,83,63]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem minor327 : ¬live bopP uopP M60 11 root325.toFinset := by
  apply minor_bound_trim select326 inputs11 root325 7 4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact noBuild12
private def root328 : List Nat := [(1128236402608563*1152921504606846976+2047),(4512397138067456*1152921504606846976+8585740288),(720699964540453440*1152921504606846976+288300736305954816),(64036729880855560*1152921504606846976+864620759710957568),(18297110604564625*1152921504606846976+2061819213824),(576549005828423744*1152921504606846976+145170720044056688),(180742709981480448*1152921504606846976+7520126848),(7896693928960290*1152921504606846976+1007748586345070592)]
private def select329 : List Nat := [11,11,11,11,50,50,50,50,0,0,0,0,11,11,50,50,0,0,11,11,11,11,50,50,50,50,0,0,0,0,11,11,50,50,0,0,11,11,11,11,50,50,50,50,0,0,0,0,11,11,50,50,0,0,11,11,11,11,50,50,62,73,74,60,73,63,74,61,62,63,61,60,63,61,62,60,73,74,62,73,74,60,73,63,74,61,62,63,61,60,63,61,62,60,73,74,62,73,74,60,73,63,74,61,62,63,61,60,63,61,62,60,73,74,62,73,74,60,73,63]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem minor330 : ¬live bopP uopP M60 11 root328.toFinset := by
  apply minor_bound_trim select329 inputs29 root328 7 4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact noBuild30
private def root331 : List Nat := [(362544176644861956*1152921504606846976+4192256),(4512397138067456*1152921504606846976+8585740288),(720699964540453440*1152921504606846976+288300736305954816),(64036729880855560*1152921504606846976+864620759710957568),(18297110604564625*1152921504606846976+2061819213824),(576549005828423744*1152921504606846976+145170720044056688),(180742709981480448*1152921504606846976+7520126848),(7896693928960290*1152921504606846976+1007748586345070592)]
private def select332 : List Nat := [0,0,4,4,11,11,15,15,37,37,33,33,0,4,11,15,37,33,0,0,4,4,11,11,15,15,37,37,33,33,0,4,11,15,37,33,0,0,4,4,11,11,15,15,37,37,33,33,0,4,11,15,37,33,0,0,4,4,11,11,60,62,60,66,60,62,62,66,60,66,62,66,66,62,66,60,62,60,60,62,60,66,60,62,62,66,60,66,62,66,66,62,66,60,62,60,60,62,60,66,60,62,62,66,60,66,62,66,66,62,66,60,62,60,60,62,60,66,60,62]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem minor333 : ¬live bopP uopP M60 11 root331.toFinset := by
  apply minor_bound_trim select332 inputs11 root331 7 4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact noBuild12
private def root334 : List Nat := [(1128236402608563*1152921504606846976+2047),(362544176644861956*1152921504606846976+4192256),(4512397138067456*1152921504606846976+8585740288),(720699964540453440*1152921504606846976+288300736305954816),(64036729880855560*1152921504606846976+864620759710957568),(18297110604564625*1152921504606846976+2061819213824),(576549005828423744*1152921504606846976+145170720044056688),(180742709981480448*1152921504606846976+7520126848),(7896693928960290*1152921504606846976+1007748586345070592)]
private def select335 : List Nat := [46,46,46,46,33,33,33,37,37,18,11,15,7,0,4,33,37,37,18,18,11,11,15,7,7,0,0,4,46,46,46,33,33,33,37,37,37,18,18,18,18,11,11,11,11,15,15,15,15,15,7,7,7,7,0,0,0,0,4,4,70,63,74,66,63,69,62,74,60,70,74,66,70,63,66,66,69,66,69,62,62,60,62,69,60,62,60,60,69,62,60,70,74,60,70,63,62,63,74,66,60,70,63,69,66,70,63,74,69,60,63,74,66,62,70,74,69,66,70,63]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem minor336 : ¬live bopP uopP M60 11 root334.toFinset := by
  apply minor_bound_trim select335 inputs229 root334 9 2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact noBuild230
private def root337 : List Nat := [(1128236402608563*1152921504606846976+2047),(362544176644861956*1152921504606846976+4192256),(4512397138067456*1152921504606846976+8585740288),(720699964540453440*1152921504606846976+288300736305954816),(369435984263417868*1152921504606846976+128878379023),(18297110604564625*1152921504606846976+2061819213824),(576549005828423744*1152921504606846976+145170720044056688),(180742709981480448*1152921504606846976+7520126848),(7896693928960290*1152921504606846976+1007748586345070592)]
private def inputs338 : List Nat := [(18408325394214088*1152921504606846976+1081003548811988960),(41105315589144866*1152921504606846976+504419650954592736),(146384718055670276*1152921504606846976+592346528765906432),(298439085134219416*1152921504606846976+54044260681908255),(339468167973093648*1152921504606846976+17873695112949760),(666992385827812417*1152921504606846976+2111064204439552)]
private def initial340 : List Nat := [(18408325394214088*1152921504606846976+1081003548811988960),(41105315589144866*1152921504606846976+504419650954592736),(146384718055670276*1152921504606846976+592346528765906432),(298439085134219416*1152921504606846976+54044260681908255),(339468167973093648*1152921504606846976+17873695112949760)]
private def select341 : List Nat := [0,0,0,0,5,5,5,5,12,12,12,12,0,0,5,5,12,12,0,0,0,0,5,5,5,5,12,12,12,12,0,0,5,5,12,12,0,0,0,0,5,5,5,5,12,12,12,12,0,0,5,5,12,12,0,0,0,0,5,5,60,61,63,64,61,66,63,68,60,66,68,64,66,68,60,64,61,63,60,61,63,64,61,66,63,68,60,66,68,64,66,68,60,64,61,63,60,61,63,64,61,66,63,68,60,66,68,64,66,68,60,64,61,63,60,61,63,64,61,66]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem minor342 : ¬live bopP uopP M60 8 initial340.toFinset := by
  apply minor_bound_trim select341 inputs29 initial340 7 1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact noBuild30
private def initial343 : List Nat := [(18408325394214088*1152921504606846976+1081003548811988960),(41105315589144866*1152921504606846976+504419650954592736),(146384718055670276*1152921504606846976+592346528765906432),(339468167973093648*1152921504606846976+17873695112949760),(666992385827812417*1152921504606846976+2111064204439552)]
private def select344 : List Nat := [16,16,16,0,0,0,0,5,5,5,9,9,16,16,0,5,5,9,9,9,16,16,16,0,0,0,0,5,5,5,9,9,16,16,0,5,5,9,9,9,16,16,16,0,0,0,0,5,5,5,9,9,16,16,0,5,5,9,9,9,68,64,62,64,61,62,63,68,61,63,62,63,61,63,68,64,62,68,64,61,68,64,62,64,61,62,63,68,61,63,62,63,61,63,68,64,62,68,64,61,68,64,62,64,61,62,63,68,61,63,62,63,61,63,68,64,62,68,64,61]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem minor345 : ¬live bopP uopP M60 8 initial343.toFinset := by
  apply minor_bound_trim select344 inputs2 initial343 7 1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact noBuild3
private def initial346 : List Nat := [(18408325394214088*1152921504606846976+1081003548811988960),(41105315589144866*1152921504606846976+504419650954592736),(298439085134219416*1152921504606846976+54044260681908255),(339468167973093648*1152921504606846976+17873695112949760),(666992385827812417*1152921504606846976+2111064204439552)]
private def boxes347 : List Packed := [⟨⟨0,9,62,63⟩,(12*1152921504606846976+513),513⟩,⟨⟨0,16,62,64⟩,(20*1152921504606846976+65537),65537⟩,⟨⟨12,16,60,62⟩,5764607523034304512,69632⟩,⟨⟨5,9,61,62⟩,6917529027641082400,544⟩,⟨⟨5,9,66,63⟩,(72*1152921504606846976+544),544⟩,⟨⟨9,16,61,68⟩,(258*1152921504606846976+66048),66048⟩,⟨⟨0,16,63,64⟩,(24*1152921504606846976+65537),65537⟩,⟨⟨12,16,60,66⟩,(65*1152921504606846976+69632),69632⟩,⟨⟨0,12,60,64⟩,(17*1152921504606846976+4097),4097⟩,⟨⟨0,5,61,63⟩,(10*1152921504606846976+33),33⟩,⟨⟨9,16,63,64⟩,(24*1152921504606846976+66048),66048⟩,⟨⟨5,12,66,68⟩,(320*1152921504606846976+4128),4128⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem valid348 : boxes347.all (fun f => decide (Valid f.q)) = true := by decide +kernel
private abbrev branches350 := kidsL 7 initial346
private abbrev gateOK349 := fun w => !cut boxes347 7 w
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def cert351 : CW ((((branches350).drop 0).take 12).all gateOK349) := mchain cert298 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def cert352 : CW ((((branches350).drop 12).take 12).all gateOK349) := mchain cert351 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def cert353 : CW ((((branches350).drop 24).take 12).all gateOK349) := mchain cert352 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def cert354 : CW ((((branches350).drop 36).take 12).all gateOK349) := mchain cert353 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def cert355 : CW ((((branches350).drop 48).take 12).all gateOK349) := mchain cert354 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def cert356 : CW ((((branches350).drop 60).take 12).all gateOK349) := mchain cert355 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def cert357 : CW ((((branches350).drop 72).take 12).all gateOK349) := mchain cert356 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def cert358 : CW ((((branches350).drop 84).take 6).all gateOK349) := mchain cert357 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def cert359 : CW (((branches350).drop 90).all gateOK349) := mchain cert358 (by decide +kernel)
private theorem part360 : ((branches350).drop 84).all gateOK349 = true := all_next _ _ 84 6 cert358.2 cert359.2
private theorem part361 : ((branches350).drop 72).all gateOK349 = true := all_next _ _ 72 12 cert357.2 part360
private theorem part362 : ((branches350).drop 60).all gateOK349 = true := all_next _ _ 60 12 cert356.2 part361
private theorem part363 : ((branches350).drop 48).all gateOK349 = true := all_next _ _ 48 12 cert355.2 part362
private theorem part364 : ((branches350).drop 36).all gateOK349 = true := all_next _ _ 36 12 cert354.2 part363
private theorem part365 : ((branches350).drop 24).all gateOK349 = true := all_next _ _ 24 12 cert353.2 part364
private theorem part366 : ((branches350).drop 12).all gateOK349 = true := all_next _ _ 12 12 cert352.2 part365
private theorem part367 : ((branches350).drop 0).all gateOK349 = true := all_next _ _ 0 12 cert351.2 part366
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem noStart368 : ¬live bopP uopP M60 8 initial346.toFinset := by
  intro h
  have yes := cut_complete boxes347 valid348 8 initial346 (by decide +kernel) h
  have no := Four.children_no boxes347 6 initial346 (by decide +kernel) (by simpa using part367)
  simp [yes] at no
private def initial369 : List Nat := [(18408325394214088*1152921504606846976+1081003548811988960),(146384718055670276*1152921504606846976+592346528765906432),(298439085134219416*1152921504606846976+54044260681908255),(339468167973093648*1152921504606846976+17873695112949760),(666992385827812417*1152921504606846976+2111064204439552)]
private def select370 : List Nat := [0,0,0,0,12,12,12,12,5,5,5,5,0,0,12,12,5,5,0,0,0,0,12,12,12,12,5,5,5,5,0,0,12,12,5,5,0,0,0,0,12,12,12,12,5,5,5,5,0,0,12,12,5,5,0,0,0,0,12,12,61,60,64,63,60,68,64,66,61,68,66,63,68,66,61,63,60,64,61,60,64,63,60,68,64,66,61,68,66,63,68,66,61,63,60,64,61,60,64,63,60,68,64,66,61,68,66,63,68,66,61,63,60,64,61,60,64,63,60,68]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem minor371 : ¬live bopP uopP M60 8 initial369.toFinset := by
  apply minor_bound_trim select370 inputs29 initial369 7 1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact noBuild30
private def initial372 : List Nat := [(18408325394214088*1152921504606846976+1081003548811988960),(41105315589144866*1152921504606846976+504419650954592736),(146384718055670276*1152921504606846976+592346528765906432),(298439085134219416*1152921504606846976+54044260681908255),(339468167973093648*1152921504606846976+17873695112949760),(666992385827812417*1152921504606846976+2111064204439552)]
private abbrev branches374 := kidsL 7 initial372
private abbrev gateOK373 := fun w => !cut boxes347 7 w
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def cert375 : CW ((((branches374).drop 0).take 12).all gateOK373) := mchain cert359 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def cert376 : CW ((((branches374).drop 12).take 12).all gateOK373) := mchain cert375 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def cert377 : CW ((((branches374).drop 24).take 12).all gateOK373) := mchain cert376 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def cert378 : CW ((((branches374).drop 36).take 12).all gateOK373) := mchain cert377 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def cert379 : CW ((((branches374).drop 48).take 12).all gateOK373) := mchain cert378 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def cert380 : CW ((((branches374).drop 60).take 12).all gateOK373) := mchain cert379 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def cert381 : CW ((((branches374).drop 72).take 12).all gateOK373) := mchain cert380 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def cert382 : CW ((((branches374).drop 84).take 12).all gateOK373) := mchain cert381 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def cert383 : CW ((((branches374).drop 96).take 12).all gateOK373) := mchain cert382 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def cert384 : CW ((((branches374).drop 108).take 12).all gateOK373) := mchain cert383 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def cert385 : CW ((((branches374).drop 120).take 12).all gateOK373) := mchain cert384 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def cert386 : CW (((branches374).drop 132).all gateOK373) := mchain cert385 (by decide +kernel)
private theorem part387 : ((branches374).drop 120).all gateOK373 = true := all_next _ _ 120 12 cert385.2 cert386.2
private theorem part388 : ((branches374).drop 108).all gateOK373 = true := all_next _ _ 108 12 cert384.2 part387
private theorem part389 : ((branches374).drop 96).all gateOK373 = true := all_next _ _ 96 12 cert383.2 part388
private theorem part390 : ((branches374).drop 84).all gateOK373 = true := all_next _ _ 84 12 cert382.2 part389
private theorem part391 : ((branches374).drop 72).all gateOK373 = true := all_next _ _ 72 12 cert381.2 part390
private theorem part392 : ((branches374).drop 60).all gateOK373 = true := all_next _ _ 60 12 cert380.2 part391
private theorem part393 : ((branches374).drop 48).all gateOK373 = true := all_next _ _ 48 12 cert379.2 part392
private theorem part394 : ((branches374).drop 36).all gateOK373 = true := all_next _ _ 36 12 cert378.2 part393
private theorem part395 : ((branches374).drop 24).all gateOK373 = true := all_next _ _ 24 12 cert377.2 part394
private theorem part396 : ((branches374).drop 12).all gateOK373 = true := all_next _ _ 12 12 cert376.2 part395
private theorem part397 : ((branches374).drop 0).all gateOK373 = true := all_next _ _ 0 12 cert375.2 part396
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem noStart398 : ¬live bopP uopP M60 8 initial372.toFinset := by
  intro h
  have yes := cut_complete boxes347 valid348 8 initial372 (by decide +kernel) h
  have no := Four.children_no boxes347 6 initial372 (by decide +kernel) (by simpa using part397)
  simp [yes] at no
private def domain399 : List (List Nat) := [initial340,initial343,initial346,initial369,initial372]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem noBuild339 : ¬build bopP uopP M60 8 inputs338.toFinset := by
  apply build_cases 8 inputs338 (by decide +kernel) domain399 (by decide +kernel)
  intro l hl
  simp only [domain399,List.mem_cons,List.not_mem_nil,or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl
  · exact minor342
  · exact minor345
  · exact noStart368
  · exact minor371
  · exact noStart398

private def select400 : List Nat := [50,50,50,50,50,0,0,0,0,7,7,7,11,11,11,11,18,18,18,50,50,0,0,0,7,7,7,7,11,11,11,18,18,18,18,50,50,50,50,50,0,0,0,0,7,7,7,11,11,11,11,18,18,18,50,50,0,0,0,7,74,63,70,61,73,63,60,61,62,70,60,61,74,60,62,73,70,62,73,60,62,74,70,73,74,63,62,73,63,70,61,74,63,60,61,74,63,70,61,73,63,60,61,62,70,60,61,74,60,62,73,70,62,73,60,62,74,70,73,74]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem minor401 : ¬live bopP uopP M60 11 root337.toFinset := by
  apply minor_bound_trim select400 inputs338 root337 8 3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact noBuild339
private def root402 : List Nat := [(1128236402608563*1152921504606846976+2047),(362544176644861956*1152921504606846976+4192256),(4512397138067456*1152921504606846976+8585740288),(64036729880855560*1152921504606846976+864620759710957568),(369435984263417868*1152921504606846976+128878379023),(18297110604564625*1152921504606846976+2061819213824),(576549005828423744*1152921504606846976+145170720044056688),(180742709981480448*1152921504606846976+7520126848),(7896693928960290*1152921504606846976+1007748586345070592)]
private def inputs403 : List Nat := [(1128726196682834*1152921504606846976+868084225121812928),(148662908027536644*1152921504606846976+67554264995463175),(239038384040454020*1152921504606846976+864829667046068160),(289500153948180571*1152921504606846976+270218142313611327),(378746903764415113*1152921504606846976+985162821169152),(624382966618212384*1152921504606846976+216297851668401720)]
private def initial405 : List Nat := [(1128726196682834*1152921504606846976+868084225121812928),(148662908027536644*1152921504606846976+67554264995463175),(239038384040454020*1152921504606846976+864829667046068160),(289500153948180571*1152921504606846976+270218142313611327),(378746903764415113*1152921504606846976+985162821169152)]
private def select406 : List Nat := [9,9,9,0,0,3,3,12,12,12,17,17,9,0,0,3,3,12,17,17,9,9,9,0,0,3,3,12,12,12,17,17,9,0,0,3,3,12,17,17,9,9,9,0,0,3,3,12,12,12,17,17,9,0,0,3,3,12,17,17,67,62,65,62,60,60,65,67,60,65,62,65,60,67,65,67,62,62,67,60,67,62,65,62,60,60,65,67,60,65,62,65,60,67,65,67,62,62,67,60,67,62,65,62,60,60,65,67,60,65,62,65,60,67,65,67,62,62,67,60]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem minor407 : ¬live bopP uopP M60 8 initial405.toFinset := by
  apply minor_bound_trim select406 inputs20 initial405 7 1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact noBuild21
private def initial408 : List Nat := [(1128726196682834*1152921504606846976+868084225121812928),(148662908027536644*1152921504606846976+67554264995463175),(239038384040454020*1152921504606846976+864829667046068160),(289500153948180571*1152921504606846976+270218142313611327),(624382966618212384*1152921504606846976+216297851668401720)]
private def boxes409 : List Packed := [⟨⟨3,12,60,65⟩,(33*1152921504606846976+4104),4104⟩,⟨⟨9,12,67,65⟩,(160*1152921504606846976+4608),4608⟩,⟨⟨12,17,67,62⟩,(132*1152921504606846976+135168),135168⟩,⟨⟨0,3,60,61⟩,3458764513820540937,9⟩,⟨⟨12,15,60,61⟩,3458764513820577792,36864⟩,⟨⟨0,6,61,62⟩,6917529027641081921,65⟩,⟨⟨0,15,60,61⟩,3458764513820573697,32769⟩,⟨⟨3,15,61,65⟩,(34*1152921504606846976+32776),32776⟩,⟨⟨9,17,62,65⟩,(36*1152921504606846976+131584),131584⟩,⟨⟨3,9,60,67⟩,(129*1152921504606846976+520),520⟩,⟨⟨6,9,67,65⟩,(160*1152921504606846976+576),576⟩,⟨⟨6,12,67,65⟩,(160*1152921504606846976+4160),4160⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem valid410 : boxes409.all (fun f => decide (Valid f.q)) = true := by decide +kernel
private abbrev branches412 := kidsL 7 initial408
private abbrev gateOK411 := fun w => !cut boxes409 7 w
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def cert413 : CW ((((branches412).drop 0).take 12).all gateOK411) := mchain cert386 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def cert414 : CW ((((branches412).drop 12).take 12).all gateOK411) := mchain cert413 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def cert415 : CW ((((branches412).drop 24).take 12).all gateOK411) := mchain cert414 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def cert416 : CW ((((branches412).drop 36).take 12).all gateOK411) := mchain cert415 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def cert417 : CW ((((branches412).drop 48).take 12).all gateOK411) := mchain cert416 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def cert418 : CW ((((branches412).drop 60).take 12).all gateOK411) := mchain cert417 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def cert419 : CW ((((branches412).drop 72).take 12).all gateOK411) := mchain cert418 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def cert420 : CW ((((branches412).drop 84).take 6).all gateOK411) := mchain cert419 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def cert421 : CW (((branches412).drop 90).all gateOK411) := mchain cert420 (by decide +kernel)
private theorem part422 : ((branches412).drop 84).all gateOK411 = true := all_next _ _ 84 6 cert420.2 cert421.2
private theorem part423 : ((branches412).drop 72).all gateOK411 = true := all_next _ _ 72 12 cert419.2 part422
private theorem part424 : ((branches412).drop 60).all gateOK411 = true := all_next _ _ 60 12 cert418.2 part423
private theorem part425 : ((branches412).drop 48).all gateOK411 = true := all_next _ _ 48 12 cert417.2 part424
private theorem part426 : ((branches412).drop 36).all gateOK411 = true := all_next _ _ 36 12 cert416.2 part425
private theorem part427 : ((branches412).drop 24).all gateOK411 = true := all_next _ _ 24 12 cert415.2 part426
private theorem part428 : ((branches412).drop 12).all gateOK411 = true := all_next _ _ 12 12 cert414.2 part427
private theorem part429 : ((branches412).drop 0).all gateOK411 = true := all_next _ _ 0 12 cert413.2 part428
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem noStart430 : ¬live bopP uopP M60 8 initial408.toFinset := by
  intro h
  have yes := cut_complete boxes409 valid410 8 initial408 (by decide +kernel) h
  have no := Four.children_no boxes409 6 initial408 (by decide +kernel) (by simpa using part429)
  simp [yes] at no
private def initial431 : List Nat := [(1128726196682834*1152921504606846976+868084225121812928),(239038384040454020*1152921504606846976+864829667046068160),(289500153948180571*1152921504606846976+270218142313611327),(378746903764415113*1152921504606846976+985162821169152),(624382966618212384*1152921504606846976+216297851668401720)]
private def select432 : List Nat := [17,17,15,15,9,9,6,6,3,3,0,0,17,15,9,6,3,0,17,17,15,15,9,9,6,6,3,3,0,0,17,15,9,6,3,0,17,17,15,15,9,9,6,6,3,3,0,0,17,15,9,6,3,0,17,17,15,15,9,9,65,62,65,61,65,62,62,61,65,61,62,61,61,62,61,65,62,65,65,62,65,61,65,62,62,61,65,61,62,61,61,62,61,65,62,65,65,62,65,61,65,62,62,61,65,61,62,61,61,62,61,65,62,65,65,62,65,61,65,62]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem minor433 : ¬live bopP uopP M60 8 initial431.toFinset := by
  apply minor_bound_trim select432 inputs11 initial431 7 1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact noBuild12
private def initial434 : List Nat := [(148662908027536644*1152921504606846976+67554264995463175),(239038384040454020*1152921504606846976+864829667046068160),(289500153948180571*1152921504606846976+270218142313611327),(378746903764415113*1152921504606846976+985162821169152),(624382966618212384*1152921504606846976+216297851668401720)]
private def select435 : List Nat := [15,15,17,17,3,3,0,0,9,9,6,6,15,17,3,0,9,6,15,15,17,17,3,3,0,0,9,9,6,6,15,17,3,0,9,6,15,15,17,17,3,3,0,0,9,9,6,6,15,17,3,0,9,6,15,15,17,17,3,3,65,61,65,62,65,61,61,62,65,62,61,62,62,61,62,65,61,65,65,61,65,62,65,61,61,62,65,62,61,62,62,61,62,65,61,65,65,61,65,62,65,61,61,62,65,62,61,62,62,61,62,65,61,65,65,61,65,62,65,61]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem minor436 : ¬live bopP uopP M60 8 initial434.toFinset := by
  apply minor_bound_trim select435 inputs11 initial434 7 1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact noBuild12
private def initial437 : List Nat := [(1128726196682834*1152921504606846976+868084225121812928),(148662908027536644*1152921504606846976+67554264995463175),(239038384040454020*1152921504606846976+864829667046068160),(289500153948180571*1152921504606846976+270218142313611327),(378746903764415113*1152921504606846976+985162821169152),(624382966618212384*1152921504606846976+216297851668401720)]
private abbrev branches439 := kidsL 7 initial437
private abbrev gateOK438 := fun w => !cut boxes409 7 w
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def cert440 : CW ((((branches439).drop 0).take 12).all gateOK438) := mchain cert421 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def cert441 : CW ((((branches439).drop 12).take 12).all gateOK438) := mchain cert440 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def cert442 : CW ((((branches439).drop 24).take 12).all gateOK438) := mchain cert441 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def cert443 : CW ((((branches439).drop 36).take 12).all gateOK438) := mchain cert442 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def cert444 : CW ((((branches439).drop 48).take 12).all gateOK438) := mchain cert443 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def cert445 : CW ((((branches439).drop 60).take 12).all gateOK438) := mchain cert444 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def cert446 : CW ((((branches439).drop 72).take 12).all gateOK438) := mchain cert445 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def cert447 : CW ((((branches439).drop 84).take 12).all gateOK438) := mchain cert446 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def cert448 : CW ((((branches439).drop 96).take 12).all gateOK438) := mchain cert447 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def cert449 : CW ((((branches439).drop 108).take 12).all gateOK438) := mchain cert448 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def cert450 : CW ((((branches439).drop 120).take 12).all gateOK438) := mchain cert449 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def cert451 : CW (((branches439).drop 132).all gateOK438) := mchain cert450 (by decide +kernel)
private theorem part452 : ((branches439).drop 120).all gateOK438 = true := all_next _ _ 120 12 cert450.2 cert451.2
private theorem part453 : ((branches439).drop 108).all gateOK438 = true := all_next _ _ 108 12 cert449.2 part452
private theorem part454 : ((branches439).drop 96).all gateOK438 = true := all_next _ _ 96 12 cert448.2 part453
private theorem part455 : ((branches439).drop 84).all gateOK438 = true := all_next _ _ 84 12 cert447.2 part454
private theorem part456 : ((branches439).drop 72).all gateOK438 = true := all_next _ _ 72 12 cert446.2 part455
private theorem part457 : ((branches439).drop 60).all gateOK438 = true := all_next _ _ 60 12 cert445.2 part456
private theorem part458 : ((branches439).drop 48).all gateOK438 = true := all_next _ _ 48 12 cert444.2 part457
private theorem part459 : ((branches439).drop 36).all gateOK438 = true := all_next _ _ 36 12 cert443.2 part458
private theorem part460 : ((branches439).drop 24).all gateOK438 = true := all_next _ _ 24 12 cert442.2 part459
private theorem part461 : ((branches439).drop 12).all gateOK438 = true := all_next _ _ 12 12 cert441.2 part460
private theorem part462 : ((branches439).drop 0).all gateOK438 = true := all_next _ _ 0 12 cert440.2 part461
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem noStart463 : ¬live bopP uopP M60 8 initial437.toFinset := by
  intro h
  have yes := cut_complete boxes409 valid410 8 initial437 (by decide +kernel) h
  have no := Four.children_no boxes409 6 initial437 (by decide +kernel) (by simpa using part462)
  simp [yes] at no
private def domain464 : List (List Nat) := [initial405,initial408,initial431,initial434,initial437]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem noBuild404 : ¬build bopP uopP M60 8 inputs403.toFinset := by
  apply build_cases 8 inputs403 (by decide +kernel) domain464 (by decide +kernel)
  intro l hl
  simp only [domain464,List.mem_cons,List.not_mem_nil,or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl
  · exact minor407
  · exact noStart430
  · exact minor433
  · exact minor436
  · exact noStart463

private def select465 : List Nat := [0,0,0,4,4,4,11,11,11,15,15,15,41,41,41,37,37,33,33,0,0,4,4,11,11,15,15,41,41,37,37,37,33,33,33,0,0,0,4,4,4,11,11,11,15,15,15,41,41,41,37,37,33,33,0,0,4,4,11,11,61,60,62,61,60,66,60,73,62,73,62,66,61,73,66,60,66,62,66,73,66,73,62,61,66,61,60,60,62,61,73,62,61,60,73,61,60,62,61,60,66,60,73,62,73,62,66,61,73,66,60,66,62,66,73,66,73,62,61,66]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem minor466 : ¬live bopP uopP M60 11 root402.toFinset := by
  apply minor_bound_trim select465 inputs403 root402 8 3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact noBuild404
private def root467 : List Nat := [(1128236402608563*1152921504606846976+2047),(362544176644861956*1152921504606846976+4192256),(720699964540453440*1152921504606846976+288300736305954816),(64036729880855560*1152921504606846976+864620759710957568),(369435984263417868*1152921504606846976+128878379023),(18297110604564625*1152921504606846976+2061819213824),(576549005828423744*1152921504606846976+145170720044056688),(180742709981480448*1152921504606846976+7520126848),(7896693928960290*1152921504606846976+1007748586345070592)]
private def select468 : List Nat := [33,33,33,41,41,41,46,46,46,50,50,50,30,30,30,28,28,22,22,33,33,41,41,46,46,50,50,30,30,28,28,28,22,22,22,33,33,33,41,41,41,46,46,46,50,50,50,30,30,30,28,28,22,22,33,33,41,41,46,46,69,66,63,69,66,83,66,70,63,70,63,83,69,70,83,66,83,63,83,70,83,70,63,69,83,69,66,66,63,69,70,63,69,66,70,69,66,63,69,66,83,66,70,63,70,63,83,69,70,83,66,83,63,83,70,83,70,63,69,83]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem minor469 : ¬live bopP uopP M60 11 root467.toFinset := by
  apply minor_bound_trim select468 inputs403 root467 8 3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact noBuild404
private def root470 : List Nat := [(1128236402608563*1152921504606846976+2047),(4512397138067456*1152921504606846976+8585740288),(720699964540453440*1152921504606846976+288300736305954816),(64036729880855560*1152921504606846976+864620759710957568),(369435984263417868*1152921504606846976+128878379023),(18297110604564625*1152921504606846976+2061819213824),(576549005828423744*1152921504606846976+145170720044056688),(180742709981480448*1152921504606846976+7520126848),(7896693928960290*1152921504606846976+1007748586345070592)]
private def select471 : List Nat := [37,37,37,41,41,41,46,46,46,50,50,50,18,18,18,15,15,11,11,37,37,41,41,46,46,50,50,18,18,15,15,15,11,11,11,37,37,37,41,41,41,46,46,46,50,50,50,18,18,18,15,15,11,11,37,37,41,41,46,46,69,66,74,69,66,73,66,70,74,70,74,73,69,70,73,66,73,74,73,70,73,70,74,69,73,69,66,66,74,69,70,74,69,66,70,69,66,74,69,66,73,66,70,74,70,74,73,69,70,73,66,73,74,73,70,73,70,74,69,73]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem minor472 : ¬live bopP uopP M60 11 root470.toFinset := by
  apply minor_bound_trim select471 inputs403 root470 8 3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact noBuild404
private def root473 : List Nat := [(362544176644861956*1152921504606846976+4192256),(4512397138067456*1152921504606846976+8585740288),(720699964540453440*1152921504606846976+288300736305954816),(64036729880855560*1152921504606846976+864620759710957568),(369435984263417868*1152921504606846976+128878379023),(18297110604564625*1152921504606846976+2061819213824),(576549005828423744*1152921504606846976+145170720044056688),(180742709981480448*1152921504606846976+7520126848),(7896693928960290*1152921504606846976+1007748586345070592)]
private def select474 : List Nat := [33,33,33,41,41,41,46,46,46,50,50,50,7,7,7,4,4,0,0,33,33,41,41,46,46,50,50,7,7,4,4,4,0,0,0,33,33,33,41,41,41,46,46,46,50,50,50,7,7,7,4,4,0,0,33,33,41,41,46,46,69,66,63,69,66,61,66,70,63,70,63,61,69,70,61,66,61,63,61,70,61,70,63,69,61,69,66,66,63,69,70,63,69,66,70,69,66,63,69,66,61,66,70,63,70,63,61,69,70,61,66,61,63,61,70,61,70,63,69,61]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem minor475 : ¬live bopP uopP M60 11 root473.toFinset := by
  apply minor_bound_trim select474 inputs403 root473 8 3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact noBuild404
private def root476 : List Nat := [(1128236402608563*1152921504606846976+2047),(362544176644861956*1152921504606846976+4192256),(4512397138067456*1152921504606846976+8585740288),(720699964540453440*1152921504606846976+288300736305954816),(64036729880855560*1152921504606846976+864620759710957568),(369435984263417868*1152921504606846976+128878379023),(18297110604564625*1152921504606846976+2061819213824),(576549005828423744*1152921504606846976+145170720044056688),(180742709981480448*1152921504606846976+7520126848),(7896693928960290*1152921504606846976+1007748586345070592)]
private def inputs477 : List Nat := [(17665913520640*1152921504606846976+1152358555710418944),(5139944199168162*1152921504606846976+558446482844328160),(37176778065709828*1152921504606846976+529827180514048),(218855591576584264*1152921504606846976+2190433551328),(301742861151895696*1152921504606846976+560750946683904),(443895968510951448*1152921504606846976+576460760624939039),(632305385964846375*1152921504606846976+7516192799),(666708813831017537*1152921504606846976+17484433957065728)]
private def initial479 : List Nat := [(17665913520640*1152921504606846976+1152358555710418944),(5139944199168162*1152921504606846976+558446482844328160),(37176778065709828*1152921504606846976+529827180514048),(218855591576584264*1152921504606846976+2190433551328),(301742861151895696*1152921504606846976+560750946683904),(443895968510951448*1152921504606846976+576460760624939039)]
private def select480 : List Nat := [0,0,0,0,5,5,5,5,10,10,10,10,0,0,5,5,10,10,0,0,0,0,5,5,5,5,10,10,10,10,0,0,5,5,10,10,0,0,0,0,5,5,5,5,10,10,10,10,0,0,5,5,10,10,0,0,0,0,5,5,60,61,63,64,61,66,63,67,60,66,67,64,66,67,60,64,61,63,60,61,63,64,61,66,63,67,60,66,67,64,66,67,60,64,61,63,60,61,63,64,61,66,63,67,60,66,67,64,66,67,60,64,61,63,60,61,63,64,61,66]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem minor481 : ¬live bopP uopP M60 9 initial479.toFinset := by
  apply minor_bound_trim select480 inputs29 initial479 7 2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact noBuild30
private def initial482 : List Nat := [(17665913520640*1152921504606846976+1152358555710418944),(5139944199168162*1152921504606846976+558446482844328160),(37176778065709828*1152921504606846976+529827180514048),(218855591576584264*1152921504606846976+2190433551328),(443895968510951448*1152921504606846976+576460760624939039),(632305385964846375*1152921504606846976+7516192799)]
private def select483 : List Nat := [10,10,11,11,5,5,8,8,13,13,12,12,10,11,5,8,13,12,10,10,11,11,5,5,8,8,13,13,12,12,10,11,5,8,13,12,10,10,11,11,5,5,8,8,13,13,12,12,10,11,5,8,13,12,10,10,11,11,5,5,67,66,67,69,67,66,66,69,67,69,66,69,69,66,69,67,66,67,67,66,67,69,67,66,66,69,67,69,66,69,69,66,69,67,66,67,67,66,67,69,67,66,66,69,67,69,66,69,69,66,69,67,66,67,67,66,67,69,67,66]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem minor484 : ¬live bopP uopP M60 9 initial482.toFinset := by
  apply minor_bound_trim select483 inputs11 initial482 7 2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact noBuild12
private def initial485 : List Nat := [(17665913520640*1152921504606846976+1152358555710418944),(5139944199168162*1152921504606846976+558446482844328160),(37176778065709828*1152921504606846976+529827180514048),(301742861151895696*1152921504606846976+560750946683904),(443895968510951448*1152921504606846976+576460760624939039),(632305385964846375*1152921504606846976+7516192799)]
private def select486 : List Nat := [5,5,5,5,0,0,0,0,10,10,10,10,5,5,0,0,10,10,5,5,5,5,0,0,0,0,10,10,10,10,5,5,0,0,10,10,5,5,5,5,0,0,0,0,10,10,10,10,5,5,0,0,10,10,5,5,5,5,0,0,66,63,61,67,63,60,61,64,66,60,64,67,60,64,66,67,63,61,66,63,61,67,63,60,61,64,66,60,64,67,60,64,66,67,63,61,66,63,61,67,63,60,61,64,66,60,64,67,60,64,66,67,63,61,66,63,61,67,63,60]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem minor487 : ¬live bopP uopP M60 9 initial485.toFinset := by
  apply minor_bound_trim select486 inputs29 initial485 7 2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact noBuild30
private def initial488 : List Nat := [(5139944199168162*1152921504606846976+558446482844328160),(37176778065709828*1152921504606846976+529827180514048),(218855591576584264*1152921504606846976+2190433551328),(301742861151895696*1152921504606846976+560750946683904),(443895968510951448*1152921504606846976+576460760624939039),(632305385964846375*1152921504606846976+7516192799)]
private def select489 : List Nat := [12,12,13,13,8,8,5,5,11,11,10,10,12,13,8,5,11,10,12,12,13,13,8,8,5,5,11,11,10,10,12,13,8,5,11,10,12,12,13,13,8,8,5,5,11,11,10,10,12,13,8,5,11,10,12,12,13,13,8,8,69,66,69,67,69,66,66,67,69,67,66,67,67,66,67,69,66,69,69,66,69,67,69,66,66,67,69,67,66,67,67,66,67,69,66,69,69,66,69,67,69,66,66,67,69,67,66,67,67,66,67,69,66,69,69,66,69,67,69,66]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem minor490 : ¬live bopP uopP M60 9 initial488.toFinset := by
  apply minor_bound_trim select489 inputs11 initial488 7 2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact noBuild12
private def initial491 : List Nat := [(17665913520640*1152921504606846976+1152358555710418944),(5139944199168162*1152921504606846976+558446482844328160),(37176778065709828*1152921504606846976+529827180514048),(218855591576584264*1152921504606846976+2190433551328),(301742861151895696*1152921504606846976+560750946683904),(443895968510951448*1152921504606846976+576460760624939039),(632305385964846375*1152921504606846976+7516192799)]
private def boxes492 : List Packed := [⟨⟨8,12,66,69⟩,(576*1152921504606846976+4352),4352⟩,⟨⟨10,11,67,64⟩,(144*1152921504606846976+3072),3072⟩,⟨⟨0,10,60,64⟩,(17*1152921504606846976+1025),1025⟩,⟨⟨5,8,62,66⟩,(68*1152921504606846976+288),288⟩,⟨⟨11,13,67,69⟩,(640*1152921504606846976+10240),10240⟩,⟨⟨12,13,60,61⟩,3458764513820553216,12288⟩,⟨⟨5,13,66,63⟩,(72*1152921504606846976+8224),8224⟩,⟨⟨5,8,66,63⟩,(72*1152921504606846976+288),288⟩,⟨⟨5,10,66,67⟩,(192*1152921504606846976+1056),1056⟩,⟨⟨0,5,61,63⟩,(10*1152921504606846976+33),33⟩,⟨⟨0,8,62,63⟩,(12*1152921504606846976+257),257⟩,⟨⟨11,14,64,69⟩,(528*1152921504606846976+18432),18432⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem valid493 : boxes492.all (fun f => decide (Valid f.q)) = true := by decide +kernel
private abbrev branches495 := kidsL 8 initial491
private abbrev gateOK494 := fun w => !cut boxes492 8 w
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def cert496 : CW ((((branches495).drop 0).take 12).all gateOK494) := mchain cert451 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def cert497 : CW ((((branches495).drop 12).take 12).all gateOK494) := mchain cert496 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def cert498 : CW ((((branches495).drop 24).take 12).all gateOK494) := mchain cert497 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def cert499 : CW ((((branches495).drop 36).take 12).all gateOK494) := mchain cert498 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def cert500 : CW ((((branches495).drop 48).take 12).all gateOK494) := mchain cert499 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def cert501 : CW ((((branches495).drop 60).take 12).all gateOK494) := mchain cert500 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def cert502 : CW ((((branches495).drop 72).take 12).all gateOK494) := mchain cert501 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def cert503 : CW ((((branches495).drop 84).take 12).all gateOK494) := mchain cert502 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def cert504 : CW ((((branches495).drop 96).take 12).all gateOK494) := mchain cert503 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def cert505 : CW ((((branches495).drop 108).take 12).all gateOK494) := mchain cert504 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def cert506 : CW ((((branches495).drop 120).take 12).all gateOK494) := mchain cert505 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def cert507 : CW ((((branches495).drop 132).take 12).all gateOK494) := mchain cert506 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def cert508 : CW ((((branches495).drop 144).take 12).all gateOK494) := mchain cert507 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def cert509 : CW ((((branches495).drop 156).take 12).all gateOK494) := mchain cert508 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def cert510 : CW ((((branches495).drop 168).take 12).all gateOK494) := mchain cert509 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def cert511 : CW ((((branches495).drop 180).take 2).all gateOK494) := mchain cert510 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def cert512 : CW (((branches495).drop 182).all gateOK494) := mchain cert511 (by decide +kernel)
private theorem part513 : ((branches495).drop 180).all gateOK494 = true := all_next _ _ 180 2 cert511.2 cert512.2
private theorem part514 : ((branches495).drop 168).all gateOK494 = true := all_next _ _ 168 12 cert510.2 part513
private theorem part515 : ((branches495).drop 156).all gateOK494 = true := all_next _ _ 156 12 cert509.2 part514
private theorem part516 : ((branches495).drop 144).all gateOK494 = true := all_next _ _ 144 12 cert508.2 part515
private theorem part517 : ((branches495).drop 132).all gateOK494 = true := all_next _ _ 132 12 cert507.2 part516
private theorem part518 : ((branches495).drop 120).all gateOK494 = true := all_next _ _ 120 12 cert506.2 part517
private theorem part519 : ((branches495).drop 108).all gateOK494 = true := all_next _ _ 108 12 cert505.2 part518
private theorem part520 : ((branches495).drop 96).all gateOK494 = true := all_next _ _ 96 12 cert504.2 part519
private theorem part521 : ((branches495).drop 84).all gateOK494 = true := all_next _ _ 84 12 cert503.2 part520
private theorem part522 : ((branches495).drop 72).all gateOK494 = true := all_next _ _ 72 12 cert502.2 part521
private theorem part523 : ((branches495).drop 60).all gateOK494 = true := all_next _ _ 60 12 cert501.2 part522
private theorem part524 : ((branches495).drop 48).all gateOK494 = true := all_next _ _ 48 12 cert500.2 part523
private theorem part525 : ((branches495).drop 36).all gateOK494 = true := all_next _ _ 36 12 cert499.2 part524
private theorem part526 : ((branches495).drop 24).all gateOK494 = true := all_next _ _ 24 12 cert498.2 part525
private theorem part527 : ((branches495).drop 12).all gateOK494 = true := all_next _ _ 12 12 cert497.2 part526
private theorem part528 : ((branches495).drop 0).all gateOK494 = true := all_next _ _ 0 12 cert496.2 part527
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem noStart529 : ¬live bopP uopP M60 9 initial491.toFinset := by
  intro h
  have yes := cut_complete boxes492 valid493 9 initial491 (by decide +kernel) h
  have no := Four.children_no boxes492 7 initial491 (by decide +kernel) (by simpa using part528)
  simp [yes] at no
private def initial530 : List Nat := [(17665913520640*1152921504606846976+1152358555710418944),(5139944199168162*1152921504606846976+558446482844328160),(37176778065709828*1152921504606846976+529827180514048),(218855591576584264*1152921504606846976+2190433551328),(301742861151895696*1152921504606846976+560750946683904),(666708813831017537*1152921504606846976+17484433957065728)]
private def select531 : List Nat := [11,11,11,0,0,0,0,5,5,5,8,8,11,11,0,5,5,8,8,8,11,11,11,0,0,0,0,5,5,5,8,8,11,11,0,5,5,8,8,8,11,11,11,0,0,0,0,5,5,5,8,8,11,11,0,5,5,8,8,8,67,64,62,64,61,62,63,67,61,63,62,63,61,63,67,64,62,67,64,61,67,64,62,64,61,62,63,67,61,63,62,63,61,63,67,64,62,67,64,61,67,64,62,64,61,62,63,67,61,63,62,63,61,63,67,64,62,67,64,61]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem minor532 : ¬live bopP uopP M60 9 initial530.toFinset := by
  apply minor_bound_trim select531 inputs2 initial530 7 2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact noBuild3
private def initial533 : List Nat := [(17665913520640*1152921504606846976+1152358555710418944),(5139944199168162*1152921504606846976+558446482844328160),(218855591576584264*1152921504606846976+2190433551328),(301742861151895696*1152921504606846976+560750946683904),(443895968510951448*1152921504606846976+576460760624939039),(666708813831017537*1152921504606846976+17484433957065728)]
private def select534 : List Nat := [0,0,0,0,0,5,5,5,5,8,8,8,10,10,10,10,11,11,11,0,0,5,5,5,8,8,8,8,10,10,10,11,11,11,11,0,0,0,0,0,5,5,5,5,8,8,8,10,10,10,10,11,11,11,0,0,5,5,5,8,60,61,62,63,64,61,66,63,67,62,66,63,60,66,67,64,62,67,64,66,67,60,62,64,60,61,67,64,61,62,63,60,61,66,63,60,61,62,63,64,61,66,63,67,62,66,63,60,66,67,64,62,67,64,66,67,60,62,64,60]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem minor535 : ¬live bopP uopP M60 9 initial533.toFinset := by
  apply minor_bound_trim select534 inputs85 initial533 8 1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact noBuild86
private def initial536 : List Nat := [(17665913520640*1152921504606846976+1152358555710418944),(37176778065709828*1152921504606846976+529827180514048),(218855591576584264*1152921504606846976+2190433551328),(301742861151895696*1152921504606846976+560750946683904),(443895968510951448*1152921504606846976+576460760624939039),(666708813831017537*1152921504606846976+17484433957065728)]
private def select537 : List Nat := [0,0,0,0,10,10,10,10,5,5,5,5,0,0,10,10,5,5,0,0,0,0,10,10,10,10,5,5,5,5,0,0,10,10,5,5,0,0,0,0,10,10,10,10,5,5,5,5,0,0,10,10,5,5,0,0,0,0,10,10,61,60,64,63,60,67,64,66,61,67,66,63,67,66,61,63,60,64,61,60,64,63,60,67,64,66,61,67,66,63,67,66,61,63,60,64,61,60,64,63,60,67,64,66,61,67,66,63,67,66,61,63,60,64,61,60,64,63,60,67]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem minor538 : ¬live bopP uopP M60 9 initial536.toFinset := by
  apply minor_bound_trim select537 inputs29 initial536 7 2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact noBuild30
private def initial539 : List Nat := [(17665913520640*1152921504606846976+1152358555710418944),(5139944199168162*1152921504606846976+558446482844328160),(37176778065709828*1152921504606846976+529827180514048),(218855591576584264*1152921504606846976+2190433551328),(301742861151895696*1152921504606846976+560750946683904),(443895968510951448*1152921504606846976+576460760624939039),(666708813831017537*1152921504606846976+17484433957065728)]
private def select540 : List Nat := [0,0,0,0,0,5,5,5,5,8,8,8,10,10,10,10,11,11,11,0,0,5,5,5,8,8,8,8,10,10,10,11,11,11,11,0,0,0,0,0,5,5,5,5,8,8,8,10,10,10,10,11,11,11,0,0,5,5,5,8,60,61,62,63,64,61,66,63,67,62,66,63,60,66,67,64,62,67,64,66,67,60,62,64,60,61,67,64,61,62,63,60,61,66,63,60,61,62,63,64,61,66,63,67,62,66,63,60,66,67,64,62,67,64,66,67,60,62,64,60]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem minor541 : ¬live bopP uopP M60 9 initial539.toFinset := by
  apply minor_bound_trim select540 inputs338 initial539 8 1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact noBuild339
private def initial542 : List Nat := [(17665913520640*1152921504606846976+1152358555710418944),(5139944199168162*1152921504606846976+558446482844328160),(37176778065709828*1152921504606846976+529827180514048),(218855591576584264*1152921504606846976+2190433551328),(632305385964846375*1152921504606846976+7516192799),(666708813831017537*1152921504606846976+17484433957065728)]
private def select543 : List Nat := [10,10,10,10,5,5,5,5,0,0,0,0,10,10,5,5,0,0,10,10,10,10,5,5,5,5,0,0,0,0,10,10,5,5,0,0,10,10,10,10,5,5,5,5,0,0,0,0,10,10,5,5,0,0,10,10,10,10,5,5,64,67,66,60,67,63,66,61,64,63,61,60,63,61,64,60,67,66,64,67,66,60,67,63,66,61,64,63,61,60,63,61,64,60,67,66,64,67,66,60,67,63,66,61,64,63,61,60,63,61,64,60,67,66,64,67,66,60,67,63]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem minor544 : ¬live bopP uopP M60 9 initial542.toFinset := by
  apply minor_bound_trim select543 inputs29 initial542 7 2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact noBuild30
private def initial545 : List Nat := [(17665913520640*1152921504606846976+1152358555710418944),(5139944199168162*1152921504606846976+558446482844328160),(37176778065709828*1152921504606846976+529827180514048),(301742861151895696*1152921504606846976+560750946683904),(632305385964846375*1152921504606846976+7516192799),(666708813831017537*1152921504606846976+17484433957065728)]
private def select546 : List Nat := [5,5,5,5,10,10,10,10,0,0,0,0,5,5,10,10,0,0,5,5,5,5,10,10,10,10,0,0,0,0,5,5,10,10,0,0,5,5,5,5,10,10,10,10,0,0,0,0,5,5,10,10,0,0,5,5,5,5,10,10,63,66,67,61,66,64,67,60,63,64,60,61,64,60,63,61,66,67,63,66,67,61,66,64,67,60,63,64,60,61,64,60,63,61,66,67,63,66,67,61,66,64,67,60,63,64,60,61,64,60,63,61,66,67,63,66,67,61,66,64]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem minor547 : ¬live bopP uopP M60 9 initial545.toFinset := by
  apply minor_bound_trim select546 inputs29 initial545 7 2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact noBuild30
private def initial548 : List Nat := [(5139944199168162*1152921504606846976+558446482844328160),(37176778065709828*1152921504606846976+529827180514048),(218855591576584264*1152921504606846976+2190433551328),(301742861151895696*1152921504606846976+560750946683904),(632305385964846375*1152921504606846976+7516192799),(666708813831017537*1152921504606846976+17484433957065728)]
private def select549 : List Nat := [5,5,5,8,8,8,10,10,10,11,11,11,14,14,14,12,12,13,13,5,5,8,8,10,10,11,11,14,14,12,12,12,13,13,13,5,5,5,8,8,8,10,10,10,11,11,11,14,14,14,12,12,13,13,5,5,8,8,10,10,63,66,67,63,66,69,66,64,67,64,67,69,63,64,69,66,69,67,69,64,69,64,67,63,69,63,66,66,67,63,64,67,63,66,64,63,66,67,63,66,69,66,64,67,64,67,69,63,64,69,66,69,67,69,64,69,64,67,63,69]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem minor550 : ¬live bopP uopP M60 9 initial548.toFinset := by
  apply minor_bound_trim select549 inputs117 initial548 8 1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact noBuild118
private def initial551 : List Nat := [(17665913520640*1152921504606846976+1152358555710418944),(5139944199168162*1152921504606846976+558446482844328160),(37176778065709828*1152921504606846976+529827180514048),(218855591576584264*1152921504606846976+2190433551328),(301742861151895696*1152921504606846976+560750946683904),(632305385964846375*1152921504606846976+7516192799),(666708813831017537*1152921504606846976+17484433957065728)]
private def select552 : List Nat := [0,0,0,0,0,5,5,5,5,8,8,8,10,10,10,10,11,11,11,0,0,5,5,5,8,8,8,8,10,10,10,11,11,11,11,0,0,0,0,0,5,5,5,5,8,8,8,10,10,10,10,11,11,11,0,0,5,5,5,8,60,61,62,63,64,61,66,63,67,62,66,63,60,66,67,64,62,67,64,66,67,60,62,64,60,61,67,64,61,62,63,60,61,66,63,60,61,62,63,64,61,66,63,67,62,66,63,60,66,67,64,62,67,64,66,67,60,62,64,60]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem minor553 : ¬live bopP uopP M60 9 initial551.toFinset := by
  apply minor_bound_trim select552 inputs41 initial551 8 1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact noBuild42
private def initial554 : List Nat := [(17665913520640*1152921504606846976+1152358555710418944),(5139944199168162*1152921504606846976+558446482844328160),(218855591576584264*1152921504606846976+2190433551328),(443895968510951448*1152921504606846976+576460760624939039),(632305385964846375*1152921504606846976+7516192799),(666708813831017537*1152921504606846976+17484433957065728)]
private def select555 : List Nat := [11,11,10,10,13,13,12,12,5,5,8,8,11,10,13,12,5,8,11,11,10,10,13,13,12,12,5,5,8,8,11,10,13,12,5,8,11,11,10,10,13,13,12,12,5,5,8,8,11,10,13,12,5,8,11,11,10,10,13,13,67,69,67,66,67,69,69,66,67,66,69,66,66,69,66,67,69,67,67,69,67,66,67,69,69,66,67,66,69,66,66,69,66,67,69,67,67,69,67,66,67,69,69,66,67,66,69,66,66,69,66,67,69,67,67,69,67,66,67,69]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem minor556 : ¬live bopP uopP M60 9 initial554.toFinset := by
  apply minor_bound_trim select555 inputs11 initial554 7 2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact noBuild12
private def initial557 : List Nat := [(17665913520640*1152921504606846976+1152358555710418944),(37176778065709828*1152921504606846976+529827180514048),(218855591576584264*1152921504606846976+2190433551328),(443895968510951448*1152921504606846976+576460760624939039),(632305385964846375*1152921504606846976+7516192799),(666708813831017537*1152921504606846976+17484433957065728)]
private def select558 : List Nat := [10,10,10,10,0,0,0,0,5,5,5,5,10,10,0,0,5,5,10,10,10,10,0,0,0,0,5,5,5,5,10,10,0,0,5,5,10,10,10,10,0,0,0,0,5,5,5,5,10,10,0,0,5,5,10,10,10,10,0,0,67,64,60,66,64,61,60,63,67,61,63,66,61,63,67,66,64,60,67,64,60,66,64,61,60,63,67,61,63,66,61,63,67,66,64,60,67,64,60,66,64,61,60,63,67,61,63,66,61,63,67,66,64,60,67,64,60,66,64,61]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem minor559 : ¬live bopP uopP M60 9 initial557.toFinset := by
  apply minor_bound_trim select558 inputs29 initial557 7 2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact noBuild30
private def initial560 : List Nat := [(17665913520640*1152921504606846976+1152358555710418944),(5139944199168162*1152921504606846976+558446482844328160),(37176778065709828*1152921504606846976+529827180514048),(218855591576584264*1152921504606846976+2190433551328),(443895968510951448*1152921504606846976+576460760624939039),(632305385964846375*1152921504606846976+7516192799),(666708813831017537*1152921504606846976+17484433957065728)]
private abbrev branches562 := kidsL 8 initial560
private abbrev gateOK561 := fun w => !cut boxes492 8 w
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def cert563 : CW ((((branches562).drop 0).take 12).all gateOK561) := mchain cert512 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def cert564 : CW ((((branches562).drop 12).take 12).all gateOK561) := mchain cert563 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def cert565 : CW ((((branches562).drop 24).take 12).all gateOK561) := mchain cert564 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def cert566 : CW ((((branches562).drop 36).take 12).all gateOK561) := mchain cert565 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def cert567 : CW ((((branches562).drop 48).take 12).all gateOK561) := mchain cert566 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def cert568 : CW ((((branches562).drop 60).take 12).all gateOK561) := mchain cert567 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def cert569 : CW ((((branches562).drop 72).take 12).all gateOK561) := mchain cert568 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def cert570 : CW ((((branches562).drop 84).take 12).all gateOK561) := mchain cert569 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def cert571 : CW ((((branches562).drop 96).take 12).all gateOK561) := mchain cert570 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def cert572 : CW ((((branches562).drop 108).take 12).all gateOK561) := mchain cert571 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def cert573 : CW ((((branches562).drop 120).take 12).all gateOK561) := mchain cert572 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def cert574 : CW ((((branches562).drop 132).take 12).all gateOK561) := mchain cert573 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def cert575 : CW ((((branches562).drop 144).take 12).all gateOK561) := mchain cert574 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def cert576 : CW ((((branches562).drop 156).take 12).all gateOK561) := mchain cert575 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def cert577 : CW ((((branches562).drop 168).take 12).all gateOK561) := mchain cert576 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def cert578 : CW ((((branches562).drop 180).take 2).all gateOK561) := mchain cert577 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def cert579 : CW (((branches562).drop 182).all gateOK561) := mchain cert578 (by decide +kernel)
private theorem part580 : ((branches562).drop 180).all gateOK561 = true := all_next _ _ 180 2 cert578.2 cert579.2
private theorem part581 : ((branches562).drop 168).all gateOK561 = true := all_next _ _ 168 12 cert577.2 part580
private theorem part582 : ((branches562).drop 156).all gateOK561 = true := all_next _ _ 156 12 cert576.2 part581
private theorem part583 : ((branches562).drop 144).all gateOK561 = true := all_next _ _ 144 12 cert575.2 part582
private theorem part584 : ((branches562).drop 132).all gateOK561 = true := all_next _ _ 132 12 cert574.2 part583
private theorem part585 : ((branches562).drop 120).all gateOK561 = true := all_next _ _ 120 12 cert573.2 part584
private theorem part586 : ((branches562).drop 108).all gateOK561 = true := all_next _ _ 108 12 cert572.2 part585
private theorem part587 : ((branches562).drop 96).all gateOK561 = true := all_next _ _ 96 12 cert571.2 part586
private theorem part588 : ((branches562).drop 84).all gateOK561 = true := all_next _ _ 84 12 cert570.2 part587
private theorem part589 : ((branches562).drop 72).all gateOK561 = true := all_next _ _ 72 12 cert569.2 part588
private theorem part590 : ((branches562).drop 60).all gateOK561 = true := all_next _ _ 60 12 cert568.2 part589
private theorem part591 : ((branches562).drop 48).all gateOK561 = true := all_next _ _ 48 12 cert567.2 part590
private theorem part592 : ((branches562).drop 36).all gateOK561 = true := all_next _ _ 36 12 cert566.2 part591
private theorem part593 : ((branches562).drop 24).all gateOK561 = true := all_next _ _ 24 12 cert565.2 part592
private theorem part594 : ((branches562).drop 12).all gateOK561 = true := all_next _ _ 12 12 cert564.2 part593
private theorem part595 : ((branches562).drop 0).all gateOK561 = true := all_next _ _ 0 12 cert563.2 part594
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem noStart596 : ¬live bopP uopP M60 9 initial560.toFinset := by
  intro h
  have yes := cut_complete boxes492 valid493 9 initial560 (by decide +kernel) h
  have no := Four.children_no boxes492 7 initial560 (by decide +kernel) (by simpa using part595)
  simp [yes] at no
private def initial597 : List Nat := [(17665913520640*1152921504606846976+1152358555710418944),(5139944199168162*1152921504606846976+558446482844328160),(301742861151895696*1152921504606846976+560750946683904),(443895968510951448*1152921504606846976+576460760624939039),(632305385964846375*1152921504606846976+7516192799),(666708813831017537*1152921504606846976+17484433957065728)]
private def select598 : List Nat := [8,8,5,5,12,12,13,13,10,10,11,11,8,5,12,13,10,11,8,8,5,5,12,12,13,13,10,10,11,11,8,5,12,13,10,11,8,8,5,5,12,12,13,13,10,10,11,11,8,5,12,13,10,11,8,8,5,5,12,12,66,69,66,67,66,69,69,67,66,67,69,67,67,69,67,66,69,66,66,69,66,67,66,69,69,67,66,67,69,67,67,69,67,66,69,66,66,69,66,67,66,69,69,67,66,67,69,67,67,69,67,66,69,66,66,69,66,67,66,69]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem minor599 : ¬live bopP uopP M60 9 initial597.toFinset := by
  apply minor_bound_trim select598 inputs11 initial597 7 2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact noBuild12
private def initial600 : List Nat := [(17665913520640*1152921504606846976+1152358555710418944),(37176778065709828*1152921504606846976+529827180514048),(301742861151895696*1152921504606846976+560750946683904),(443895968510951448*1152921504606846976+576460760624939039),(632305385964846375*1152921504606846976+7516192799),(666708813831017537*1152921504606846976+17484433957065728)]
private def select601 : List Nat := [5,5,8,8,10,10,11,11,12,12,13,13,5,8,10,11,12,13,5,5,8,8,10,10,11,11,12,12,13,13,5,8,10,11,12,13,5,5,8,8,10,10,11,11,12,12,13,13,5,8,10,11,12,13,5,5,8,8,10,10,66,67,66,69,66,67,67,69,66,69,67,69,69,67,69,66,67,66,66,67,66,69,66,67,67,69,66,69,67,69,69,67,69,66,67,66,66,67,66,69,66,67,67,69,66,69,67,69,69,67,69,66,67,66,66,67,66,69,66,67]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem minor602 : ¬live bopP uopP M60 9 initial600.toFinset := by
  apply minor_bound_trim select601 inputs11 initial600 7 2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact noBuild12
private def initial603 : List Nat := [(17665913520640*1152921504606846976+1152358555710418944),(5139944199168162*1152921504606846976+558446482844328160),(37176778065709828*1152921504606846976+529827180514048),(301742861151895696*1152921504606846976+560750946683904),(443895968510951448*1152921504606846976+576460760624939039),(632305385964846375*1152921504606846976+7516192799),(666708813831017537*1152921504606846976+17484433957065728)]
private abbrev branches605 := kidsL 8 initial603
private abbrev gateOK604 := fun w => !cut boxes492 8 w
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def cert606 : CW ((((branches605).drop 0).take 12).all gateOK604) := mchain cert579 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def cert607 : CW ((((branches605).drop 12).take 12).all gateOK604) := mchain cert606 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def cert608 : CW ((((branches605).drop 24).take 12).all gateOK604) := mchain cert607 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def cert609 : CW ((((branches605).drop 36).take 12).all gateOK604) := mchain cert608 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def cert610 : CW ((((branches605).drop 48).take 12).all gateOK604) := mchain cert609 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def cert611 : CW ((((branches605).drop 60).take 12).all gateOK604) := mchain cert610 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def cert612 : CW ((((branches605).drop 72).take 12).all gateOK604) := mchain cert611 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def cert613 : CW ((((branches605).drop 84).take 12).all gateOK604) := mchain cert612 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def cert614 : CW ((((branches605).drop 96).take 12).all gateOK604) := mchain cert613 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def cert615 : CW ((((branches605).drop 108).take 12).all gateOK604) := mchain cert614 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def cert616 : CW ((((branches605).drop 120).take 12).all gateOK604) := mchain cert615 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def cert617 : CW ((((branches605).drop 132).take 12).all gateOK604) := mchain cert616 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def cert618 : CW ((((branches605).drop 144).take 12).all gateOK604) := mchain cert617 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def cert619 : CW ((((branches605).drop 156).take 12).all gateOK604) := mchain cert618 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def cert620 : CW ((((branches605).drop 168).take 12).all gateOK604) := mchain cert619 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def cert621 : CW ((((branches605).drop 180).take 2).all gateOK604) := mchain cert620 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def cert622 : CW (((branches605).drop 182).all gateOK604) := mchain cert621 (by decide +kernel)
private theorem part623 : ((branches605).drop 180).all gateOK604 = true := all_next _ _ 180 2 cert621.2 cert622.2
private theorem part624 : ((branches605).drop 168).all gateOK604 = true := all_next _ _ 168 12 cert620.2 part623
private theorem part625 : ((branches605).drop 156).all gateOK604 = true := all_next _ _ 156 12 cert619.2 part624
private theorem part626 : ((branches605).drop 144).all gateOK604 = true := all_next _ _ 144 12 cert618.2 part625
private theorem part627 : ((branches605).drop 132).all gateOK604 = true := all_next _ _ 132 12 cert617.2 part626
private theorem part628 : ((branches605).drop 120).all gateOK604 = true := all_next _ _ 120 12 cert616.2 part627
private theorem part629 : ((branches605).drop 108).all gateOK604 = true := all_next _ _ 108 12 cert615.2 part628
private theorem part630 : ((branches605).drop 96).all gateOK604 = true := all_next _ _ 96 12 cert614.2 part629
private theorem part631 : ((branches605).drop 84).all gateOK604 = true := all_next _ _ 84 12 cert613.2 part630
private theorem part632 : ((branches605).drop 72).all gateOK604 = true := all_next _ _ 72 12 cert612.2 part631
private theorem part633 : ((branches605).drop 60).all gateOK604 = true := all_next _ _ 60 12 cert611.2 part632
private theorem part634 : ((branches605).drop 48).all gateOK604 = true := all_next _ _ 48 12 cert610.2 part633
private theorem part635 : ((branches605).drop 36).all gateOK604 = true := all_next _ _ 36 12 cert609.2 part634
private theorem part636 : ((branches605).drop 24).all gateOK604 = true := all_next _ _ 24 12 cert608.2 part635
private theorem part637 : ((branches605).drop 12).all gateOK604 = true := all_next _ _ 12 12 cert607.2 part636
private theorem part638 : ((branches605).drop 0).all gateOK604 = true := all_next _ _ 0 12 cert606.2 part637
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem noStart639 : ¬live bopP uopP M60 9 initial603.toFinset := by
  intro h
  have yes := cut_complete boxes492 valid493 9 initial603 (by decide +kernel) h
  have no := Four.children_no boxes492 7 initial603 (by decide +kernel) (by simpa using part638)
  simp [yes] at no
private def initial640 : List Nat := [(5139944199168162*1152921504606846976+558446482844328160),(218855591576584264*1152921504606846976+2190433551328),(301742861151895696*1152921504606846976+560750946683904),(443895968510951448*1152921504606846976+576460760624939039),(632305385964846375*1152921504606846976+7516192799),(666708813831017537*1152921504606846976+17484433957065728)]
private def select641 : List Nat := [11,11,11,5,5,8,8,14,14,14,13,13,11,5,5,8,8,14,13,13,11,11,11,5,5,8,8,14,14,14,13,13,11,5,5,8,8,14,13,13,11,11,11,5,5,8,8,14,14,14,13,13,11,5,5,8,8,14,13,13,64,67,69,67,63,63,69,64,63,69,67,69,63,64,69,64,67,67,64,63,64,67,69,67,63,63,69,64,63,69,67,69,63,64,69,64,67,67,64,63,64,67,69,67,63,63,69,64,63,69,67,69,63,64,69,64,67,67,64,63]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem minor642 : ¬live bopP uopP M60 9 initial640.toFinset := by
  apply minor_bound_trim select641 inputs20 initial640 7 2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact noBuild21
private def initial643 : List Nat := [(17665913520640*1152921504606846976+1152358555710418944),(5139944199168162*1152921504606846976+558446482844328160),(218855591576584264*1152921504606846976+2190433551328),(301742861151895696*1152921504606846976+560750946683904),(443895968510951448*1152921504606846976+576460760624939039),(632305385964846375*1152921504606846976+7516192799),(666708813831017537*1152921504606846976+17484433957065728)]
private def select644 : List Nat := [5,5,5,8,8,8,10,10,10,11,11,11,14,14,14,12,12,13,13,5,5,8,8,10,10,11,11,14,14,12,12,12,13,13,13,5,5,5,8,8,8,10,10,10,11,11,11,14,14,14,12,12,13,13,5,5,8,8,10,10,63,66,67,63,66,69,66,64,67,64,67,69,63,64,69,66,69,67,69,64,69,64,67,63,69,63,66,66,67,63,64,67,63,66,64,63,66,67,63,66,69,66,64,67,64,67,69,63,64,69,66,69,67,69,64,69,64,67,63,69]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem minor645 : ¬live bopP uopP M60 9 initial643.toFinset := by
  apply minor_bound_trim select644 inputs152 initial643 8 1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact noBuild153
private def initial646 : List Nat := [(37176778065709828*1152921504606846976+529827180514048),(218855591576584264*1152921504606846976+2190433551328),(301742861151895696*1152921504606846976+560750946683904),(443895968510951448*1152921504606846976+576460760624939039),(632305385964846375*1152921504606846976+7516192799),(666708813831017537*1152921504606846976+17484433957065728)]
private def select647 : List Nat := [13,13,12,12,11,11,10,10,8,8,5,5,13,12,11,10,8,5,13,13,12,12,11,11,10,10,8,8,5,5,13,12,11,10,8,5,13,13,12,12,11,11,10,10,8,8,5,5,13,12,11,10,8,5,13,13,12,12,11,11,69,67,69,66,69,67,67,66,69,66,67,66,66,67,66,69,67,69,69,67,69,66,69,67,67,66,69,66,67,66,66,67,66,69,67,69,69,67,69,66,69,67,67,66,69,66,67,66,66,67,66,69,67,69,69,67,69,66,69,67]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem minor648 : ¬live bopP uopP M60 9 initial646.toFinset := by
  apply minor_bound_trim select647 inputs11 initial646 7 2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact noBuild12
private def initial649 : List Nat := [(17665913520640*1152921504606846976+1152358555710418944),(37176778065709828*1152921504606846976+529827180514048),(218855591576584264*1152921504606846976+2190433551328),(301742861151895696*1152921504606846976+560750946683904),(443895968510951448*1152921504606846976+576460760624939039),(632305385964846375*1152921504606846976+7516192799),(666708813831017537*1152921504606846976+17484433957065728)]
private abbrev branches651 := kidsL 8 initial649
private abbrev gateOK650 := fun w => !cut boxes492 8 w
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def cert652 : CW ((((branches651).drop 0).take 12).all gateOK650) := mchain cert622 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def cert653 : CW ((((branches651).drop 12).take 12).all gateOK650) := mchain cert652 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def cert654 : CW ((((branches651).drop 24).take 12).all gateOK650) := mchain cert653 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def cert655 : CW ((((branches651).drop 36).take 12).all gateOK650) := mchain cert654 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def cert656 : CW ((((branches651).drop 48).take 12).all gateOK650) := mchain cert655 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def cert657 : CW ((((branches651).drop 60).take 12).all gateOK650) := mchain cert656 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def cert658 : CW ((((branches651).drop 72).take 12).all gateOK650) := mchain cert657 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def cert659 : CW ((((branches651).drop 84).take 12).all gateOK650) := mchain cert658 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def cert660 : CW ((((branches651).drop 96).take 12).all gateOK650) := mchain cert659 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def cert661 : CW ((((branches651).drop 108).take 12).all gateOK650) := mchain cert660 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def cert662 : CW ((((branches651).drop 120).take 12).all gateOK650) := mchain cert661 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def cert663 : CW ((((branches651).drop 132).take 12).all gateOK650) := mchain cert662 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def cert664 : CW ((((branches651).drop 144).take 12).all gateOK650) := mchain cert663 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def cert665 : CW ((((branches651).drop 156).take 12).all gateOK650) := mchain cert664 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def cert666 : CW ((((branches651).drop 168).take 12).all gateOK650) := mchain cert665 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def cert667 : CW ((((branches651).drop 180).take 2).all gateOK650) := mchain cert666 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def cert668 : CW (((branches651).drop 182).all gateOK650) := mchain cert667 (by decide +kernel)
private theorem part669 : ((branches651).drop 180).all gateOK650 = true := all_next _ _ 180 2 cert667.2 cert668.2
private theorem part670 : ((branches651).drop 168).all gateOK650 = true := all_next _ _ 168 12 cert666.2 part669
private theorem part671 : ((branches651).drop 156).all gateOK650 = true := all_next _ _ 156 12 cert665.2 part670
private theorem part672 : ((branches651).drop 144).all gateOK650 = true := all_next _ _ 144 12 cert664.2 part671
private theorem part673 : ((branches651).drop 132).all gateOK650 = true := all_next _ _ 132 12 cert663.2 part672
private theorem part674 : ((branches651).drop 120).all gateOK650 = true := all_next _ _ 120 12 cert662.2 part673
private theorem part675 : ((branches651).drop 108).all gateOK650 = true := all_next _ _ 108 12 cert661.2 part674
private theorem part676 : ((branches651).drop 96).all gateOK650 = true := all_next _ _ 96 12 cert660.2 part675
private theorem part677 : ((branches651).drop 84).all gateOK650 = true := all_next _ _ 84 12 cert659.2 part676
private theorem part678 : ((branches651).drop 72).all gateOK650 = true := all_next _ _ 72 12 cert658.2 part677
private theorem part679 : ((branches651).drop 60).all gateOK650 = true := all_next _ _ 60 12 cert657.2 part678
private theorem part680 : ((branches651).drop 48).all gateOK650 = true := all_next _ _ 48 12 cert656.2 part679
private theorem part681 : ((branches651).drop 36).all gateOK650 = true := all_next _ _ 36 12 cert655.2 part680
private theorem part682 : ((branches651).drop 24).all gateOK650 = true := all_next _ _ 24 12 cert654.2 part681
private theorem part683 : ((branches651).drop 12).all gateOK650 = true := all_next _ _ 12 12 cert653.2 part682
private theorem part684 : ((branches651).drop 0).all gateOK650 = true := all_next _ _ 0 12 cert652.2 part683
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem noStart685 : ¬live bopP uopP M60 9 initial649.toFinset := by
  intro h
  have yes := cut_complete boxes492 valid493 9 initial649 (by decide +kernel) h
  have no := Four.children_no boxes492 7 initial649 (by decide +kernel) (by simpa using part684)
  simp [yes] at no
private def initial686 : List Nat := [(5139944199168162*1152921504606846976+558446482844328160),(37176778065709828*1152921504606846976+529827180514048),(218855591576584264*1152921504606846976+2190433551328),(301742861151895696*1152921504606846976+560750946683904),(443895968510951448*1152921504606846976+576460760624939039),(632305385964846375*1152921504606846976+7516192799),(666708813831017537*1152921504606846976+17484433957065728)]
private def select687 : List Nat := [5,5,5,8,8,8,10,10,10,11,11,11,14,14,14,12,12,13,13,5,5,8,8,10,10,11,11,14,14,12,12,12,13,13,13,5,5,5,8,8,8,10,10,10,11,11,11,14,14,14,12,12,13,13,5,5,8,8,10,10,63,66,67,63,66,69,66,64,67,64,67,69,63,64,69,66,69,67,69,64,69,64,67,63,69,63,66,66,67,63,64,67,63,66,64,63,66,67,63,66,69,66,64,67,64,67,69,63,64,69,66,69,67,69,64,69,64,67,63,69]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem minor688 : ¬live bopP uopP M60 9 initial686.toFinset := by
  apply minor_bound_trim select687 inputs403 initial686 8 1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact noBuild404
private def initial689 : List Nat := [(17665913520640*1152921504606846976+1152358555710418944),(5139944199168162*1152921504606846976+558446482844328160),(37176778065709828*1152921504606846976+529827180514048),(218855591576584264*1152921504606846976+2190433551328),(301742861151895696*1152921504606846976+560750946683904),(443895968510951448*1152921504606846976+576460760624939039),(632305385964846375*1152921504606846976+7516192799),(666708813831017537*1152921504606846976+17484433957065728)]
private abbrev branches691 := kidsL 8 initial689
private abbrev gateOK690 := fun w => !cut boxes492 8 w
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def cert692 : CW ((((branches691).drop 0).take 12).all gateOK690) := mchain cert668 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def cert693 : CW ((((branches691).drop 12).take 12).all gateOK690) := mchain cert692 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def cert694 : CW ((((branches691).drop 24).take 12).all gateOK690) := mchain cert693 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def cert695 : CW ((((branches691).drop 36).take 12).all gateOK690) := mchain cert694 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def cert696 : CW ((((branches691).drop 48).take 12).all gateOK690) := mchain cert695 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def cert697 : CW ((((branches691).drop 60).take 12).all gateOK690) := mchain cert696 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def cert698 : CW ((((branches691).drop 72).take 12).all gateOK690) := mchain cert697 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def cert699 : CW ((((branches691).drop 84).take 12).all gateOK690) := mchain cert698 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def cert700 : CW ((((branches691).drop 96).take 12).all gateOK690) := mchain cert699 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def cert701 : CW ((((branches691).drop 108).take 12).all gateOK690) := mchain cert700 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def cert702 : CW ((((branches691).drop 120).take 12).all gateOK690) := mchain cert701 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def cert703 : CW ((((branches691).drop 132).take 12).all gateOK690) := mchain cert702 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def cert704 : CW ((((branches691).drop 144).take 12).all gateOK690) := mchain cert703 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def cert705 : CW ((((branches691).drop 156).take 12).all gateOK690) := mchain cert704 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def cert706 : CW ((((branches691).drop 168).take 12).all gateOK690) := mchain cert705 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def cert707 : CW ((((branches691).drop 180).take 12).all gateOK690) := mchain cert706 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def cert708 : CW ((((branches691).drop 192).take 12).all gateOK690) := mchain cert707 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def cert709 : CW ((((branches691).drop 204).take 12).all gateOK690) := mchain cert708 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def cert710 : CW ((((branches691).drop 216).take 12).all gateOK690) := mchain cert709 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def cert711 : CW ((((branches691).drop 228).take 12).all gateOK690) := mchain cert710 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def cert712 : CW (((branches691).drop 240).all gateOK690) := mchain cert711 (by decide +kernel)
private theorem part713 : ((branches691).drop 228).all gateOK690 = true := all_next _ _ 228 12 cert711.2 cert712.2
private theorem part714 : ((branches691).drop 216).all gateOK690 = true := all_next _ _ 216 12 cert710.2 part713
private theorem part715 : ((branches691).drop 204).all gateOK690 = true := all_next _ _ 204 12 cert709.2 part714
private theorem part716 : ((branches691).drop 192).all gateOK690 = true := all_next _ _ 192 12 cert708.2 part715
private theorem part717 : ((branches691).drop 180).all gateOK690 = true := all_next _ _ 180 12 cert707.2 part716
private theorem part718 : ((branches691).drop 168).all gateOK690 = true := all_next _ _ 168 12 cert706.2 part717
private theorem part719 : ((branches691).drop 156).all gateOK690 = true := all_next _ _ 156 12 cert705.2 part718
private theorem part720 : ((branches691).drop 144).all gateOK690 = true := all_next _ _ 144 12 cert704.2 part719
private theorem part721 : ((branches691).drop 132).all gateOK690 = true := all_next _ _ 132 12 cert703.2 part720
private theorem part722 : ((branches691).drop 120).all gateOK690 = true := all_next _ _ 120 12 cert702.2 part721
private theorem part723 : ((branches691).drop 108).all gateOK690 = true := all_next _ _ 108 12 cert701.2 part722
private theorem part724 : ((branches691).drop 96).all gateOK690 = true := all_next _ _ 96 12 cert700.2 part723
private theorem part725 : ((branches691).drop 84).all gateOK690 = true := all_next _ _ 84 12 cert699.2 part724
private theorem part726 : ((branches691).drop 72).all gateOK690 = true := all_next _ _ 72 12 cert698.2 part725
private theorem part727 : ((branches691).drop 60).all gateOK690 = true := all_next _ _ 60 12 cert697.2 part726
private theorem part728 : ((branches691).drop 48).all gateOK690 = true := all_next _ _ 48 12 cert696.2 part727
private theorem part729 : ((branches691).drop 36).all gateOK690 = true := all_next _ _ 36 12 cert695.2 part728
private theorem part730 : ((branches691).drop 24).all gateOK690 = true := all_next _ _ 24 12 cert694.2 part729
private theorem part731 : ((branches691).drop 12).all gateOK690 = true := all_next _ _ 12 12 cert693.2 part730
private theorem part732 : ((branches691).drop 0).all gateOK690 = true := all_next _ _ 0 12 cert692.2 part731
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem noStart733 : ¬live bopP uopP M60 9 initial689.toFinset := by
  intro h
  have yes := cut_complete boxes492 valid493 9 initial689 (by decide +kernel) h
  have no := Four.children_no boxes492 7 initial689 (by decide +kernel) (by simpa using part732)
  simp [yes] at no
private def domain734 : List (List Nat) := [initial479,initial482,initial485,initial488,initial491,initial530,initial533,initial536,initial539,initial542,initial545,initial548,initial551,initial554,initial557,initial560,initial597,initial600,initial603,initial640,initial643,initial646,initial649,initial686,initial689]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem noBuild478 : ¬build bopP uopP M60 9 inputs477.toFinset := by
  apply build_cases 9 inputs477 (by decide +kernel) domain734 (by decide +kernel)
  intro l hl
  simp only [domain734,List.mem_cons,List.not_mem_nil,or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact minor481
  · exact minor484
  · exact minor487
  · exact minor490
  · exact noStart529
  · exact minor532
  · exact minor535
  · exact minor538
  · exact minor541
  · exact minor544
  · exact minor547
  · exact minor550
  · exact minor553
  · exact minor556
  · exact minor559
  · exact noStart596
  · exact minor599
  · exact minor602
  · exact noStart639
  · exact minor642
  · exact minor645
  · exact minor648
  · exact noStart685
  · exact minor688
  · exact noStart733

private def select735 : List Nat := [50,50,50,50,50,0,0,0,7,7,11,18,37,33,41,0,7,7,11,11,11,18,18,18,37,37,33,33,41,41,50,50,50,0,0,0,0,7,7,7,7,11,11,11,11,18,18,18,18,37,37,37,37,37,33,33,33,33,33,41,74,63,70,61,73,63,60,62,70,69,74,70,74,63,61,61,60,61,60,62,73,62,73,69,60,69,62,69,73,69,60,62,69,74,70,73,69,74,63,62,73,63,70,61,69,74,63,60,61,63,70,61,62,73,74,70,60,61,73,74]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem minor736 : ¬live bopP uopP M60 11 root476.toFinset := by
  apply minor_bound_trim select735 inputs477 root476 9 2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact noBuild478
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem roots_no_live : ∀ l ∈ ROOTS, l.Nodup → ¬live bopP uopP M60 11 l.toFinset := by
  intro l mem _
  have roots : ROOTS = [root1,root10,root19,root28,root37,root40,root84,root113,root116,root145,root148,root151,root195,root198,root201,root204,root207,root210,root213,root216,root219,root222,root225,root228,root319,root322,root325,root328,root331,root334,root337,root402,root467,root470,root473,root476] := by decide +kernel
  rw [roots] at mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact minor9
  · exact minor18
  · exact minor27
  · exact minor36
  · exact minor39
  · exact minor83
  · exact minor112
  · exact minor115
  · exact minor144
  · exact minor147
  · exact minor150
  · exact minor194
  · exact minor197
  · exact minor200
  · exact minor203
  · exact minor206
  · exact minor209
  · exact minor212
  · exact minor215
  · exact minor218
  · exact minor221
  · exact minor224
  · exact minor227
  · exact minor318
  · exact minor321
  · exact minor324
  · exact minor327
  · exact minor330
  · exact minor333
  · exact minor336
  · exact minor401
  · exact minor466
  · exact minor469
  · exact minor472
  · exact minor475
  · exact minor736
theorem refute_core (C : Circuit) (hF : ∀ g ∈ C.gates, okGateN g) (hs : C.size ≤ 11)
    (hrep : PEqualNP.Represents.Represents (fun u v : Fin 5 => (21609933 : ℕ).testBit (5 * u.val + v.val)) C) : False := by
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
  exact roots_no_live l hl_root hl_nd hlive'


end CircP
end PEqualNP.Outside.V_meta_123926__k12.Search

namespace PEqualNP.Outside.V_meta_123926__k12.Witness
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit := ⟨[
  ⟨.or, [5, 0]⟩,
  ⟨.or, [6, 1]⟩,
  ⟨.or, [9, 4]⟩,
  ⟨.or, [10, 2]⟩,
  ⟨.and, [11, 10]⟩,
  ⟨.or, [13, 11]⟩,
  ⟨.or, [14, 12]⟩,
  ⟨.or, [15, 8]⟩,
  ⟨.or, [16, 15]⟩,
  ⟨.and, [17, 16]⟩,
  ⟨.not, [19]⟩,
  ⟨.and, [20, 18]⟩], 21⟩

theorem basis : FanInTwo circuit := by simp [FanInTwo, circuit]
theorem earlier : NestedCover.ReadsBack 10 circuit := by
  unfold NestedCover.ReadsBack NestedCover.gateAt
  decide +kernel
theorem table : PEqualNP.Represents.Represents (fun (i j : Fin 5) => Nat.testBit 21609933 (5*i.val+j.val)) circuit := by
  unfold PEqualNP.Represents.Represents
  decide +kernel
end PEqualNP.Outside.V_meta_123926__k12.Witness

theorem PEqualNP.Outside.V_meta_123926__k12 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 21609933 (5 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C →
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 21609933 (5 * i.val + j.val)) C →
  12 ≤ C.size) := by
  refine ⟨⟨PEqualNP.Outside.V_meta_123926__k12.Witness.circuit, PEqualNP.Outside.V_meta_123926__k12.Witness.basis, PEqualNP.Outside.V_meta_123926__k12.Witness.earlier, by decide, PEqualNP.Outside.V_meta_123926__k12.Witness.table⟩, ?_⟩
  intro C fan _ represents
  by_contra h
  have size : C.size ≤ 11 := by omega
  apply PEqualNP.Outside.V_meta_123926__k12.Search.refute_core C _ size represents
  intro g hg
  obtain ⟨op, ar⟩ := fan g hg
  exact ⟨op, ar, by simp [PEqualNP.Outside.V_meta_123926__k12.Search.NT]⟩
