import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_123979__k12.Search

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
def mkW (h l : ℕ) : ℕ := h * P60 + l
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


def rows2P : List (Fin 5 × Fin 5) := [(0, 1), (0, 1), (0, 1), (0, 1), (0, 2), (0, 2), (0, 2), (0, 2), (0, 3), (0, 3), (0, 3), (0, 3), (0, 3), (1, 0), (1, 0), (1, 1), (1, 1), (1, 1), (1, 2), (1, 2), (1, 2), (1, 3), (1, 3), (1, 3), (1, 3), (2, 0), (2, 0), (2, 0), (2, 0), (2, 4), (2, 4), (2, 4), (2, 4), (2, 4), (3, 0), (3, 0), (3, 0), (3, 1), (3, 1), (3, 1), (3, 1), (3, 4), (3, 4), (3, 4), (3, 4), (4, 0), (4, 0), (4, 0), (4, 2), (4, 2), (4, 2), (4, 2), (4, 4), (4, 4), (4, 4), (4, 4), (0, 1), (0, 1), (0, 1), (0, 1), (0, 0), (0, 4), (2, 1), (4, 1), (0, 0), (0, 4), (2, 2), (3, 2), (0, 0), (0, 4), (2, 3), (3, 3), (4, 3), (0, 0), (1, 4), (1, 4), (2, 1), (4, 1), (1, 4), (2, 2), (3, 2), (1, 4), (2, 3), (3, 3), (4, 3), (0, 0), (2, 1), (2, 2), (2, 3), (0, 4), (1, 4), (2, 1), (2, 2), (2, 3), (0, 0), (3, 2), (3, 3), (2, 1), (3, 2), (3, 3), (4, 1), (0, 4), (1, 4), (3, 2), (3, 3), (0, 0), (4, 1), (4, 3), (2, 2), (3, 2), (4, 1), (4, 3), (0, 4), (1, 4), (4, 1), (4, 3), (1, 4), (2, 2), (2, 3), (3, 2)]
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


def INP2P : List ℕ := [(mkW 35201585520913 246411367047168),(mkW 4541000773018419 1080863910568927231),(mkW 19211906325872652 1080865972153450511),(mkW 57633101010046984 72022409665839104),(mkW 81069192415330304 33546240),(mkW 85574991602827810 67586996402388992),(mkW 326669930021788672 31465216),(mkW 432627192150164548 17146314752),(mkW 577051018258286720 35167192219648),(mkW 721429475070836928 4222124652495088)]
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
lemma hGOAL_eq : enc (rows2P.map (fun p => (22660590 : ℕ).testBit (5 * p.1.val + p.2.val))) = M60 := by decide +kernel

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


abbrev Quad := ℕ × ℕ × ℕ × ℕ

def loc (q : Quad) : Fin 4 → ℕ := ![q.1, q.2.1, q.2.2.1, q.2.2.2]
def sample (q : Quad) (w : ℕ) : ℕ :=
  (w.testBit q.1).toNat + 2 * ((w.testBit q.2.1).toNat + 2 * ((w.testBit q.2.2.1).toNat + 2 * (w.testBit q.2.2.2).toNat))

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
    · simp [stamped, mark, Nat.testBit_lor, Nat.testBit_two_pow]
    · simp [stamped, mark, Nat.testBit_lor, ih h]

theorem constants_seen (q : Quad) (ws : List ℕ) :
    (stamped q ws).testBit 0 = true ∧ (stamped q ws).testBit 15 = true := by
  induction ws with
  | nil => change (32769 : ℕ).testBit 0 = true ∧ (32769 : ℕ).testBit 15 = true; decide
  | cons v vs ih => simp only [stamped, mark, Nat.testBit_lor, ih.1, ih.2, Bool.true_or, and_self]

def constant (q : Quad) (w : ℕ) : Bool := let s := sample q w; (s == 0) || (s == 15)

theorem count_code {q : Quad} {ws : List ℕ} (hn : ws.Nodup) :
    count (restrictBits (loc q)) consts ws.toFinset = (ws.filter (constant q)).length := by
  have he : (ws.toFinset.filter fun x => restrictBits (loc q) x ∈ consts) =
      (ws.filter (constant q)).toFinset := by
    ext w; simp [code_const, code_sample, constant]
  rw [count, he, List.toFinset_card_of_nodup (hn.filter _)]

theorem available_code (q : Quad) (ws : List ℕ) :
    (avail (restrictBits (loc q)) consts ws.toFinset).image code ⊆ box (stamped q ws) := by
  intro v hv
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hv
  apply boxed.mpr; refine ⟨code_lt p, ?_⟩
  rcases Finset.mem_union.mp hp with hg | hc
  · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hg
    rw [code_sample]
    exact one_seen (List.mem_toFinset.mp hw)
  · rcases (code_const p).mp hc with h | h
    · rw [h]; exact (constants_seen q ws).1
    · rw [h]; exact (constants_seen q ws).2

def reject (q : Quad) (k : ℕ) (ws : List ℕ) : Bool :=
  let c := (ws.filter (constant q)).length
  (k < c) || bad (k - c) (stamped q ws)

theorem reject_sound {q : Quad} (hi : ∀ i, loc q i < 2 * P)
    (hg : sample q M60 = 3) {k : ℕ} {ws : List ℕ} (hn : ws.Nodup)
    (hl : live bopP uopP M60 k ws.toFinset) : reject q k ws = false := by
  have ht : restrictBits (loc q) M60 ∉ consts := by
    intro hh; rcases (code_const _).mp hh with h | h <;> rw [code_sample, hg] at h <;> contradiction
  obtain ⟨b, hb, run⟩ := boolean_gate_elimination (loc q) hi ht hl
  rw [count_code hn] at hb
  have hrun := encode_build run
  rw [code_sample, hg] at hrun
  unfold reject
  simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, not_lt]
  refine ⟨by omega, ?_⟩
  generalize he : k - (List.filter (constant q) ws).length = e
  by_cases h : e < 4
  · cases g : bad e (stamped q ws) with
    | false => rfl
    | true => exact False.elim (bad_blocks h g (available_code q ws) (build_mono hrun (by omega)))
  · obtain ⟨m, rfl⟩ : ∃ m, e = m + 4 := ⟨e - 4, by omega⟩
    rfl

end Four

namespace Four

def validQuad (q : Quad) : Bool :=
  Nat.blt q.1 (2 * P) && Nat.blt q.2.1 (2 * P) &&
  Nat.blt q.2.2.1 (2 * P) && Nat.blt q.2.2.2 (2 * P) &&
  Nat.beq (sample q M60) 3

theorem validQuad_sound {q : Quad} (h : validQuad q = true) :
    (∀ i, loc q i < 2 * P) ∧ sample q M60 = 3 := by
  unfold validQuad at h
  simp only [Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, hs⟩ := h
  refine ⟨?_, hs⟩
  intro i
  fin_cases i <;> simp [loc, h1, h2, h3, h4]

def sweep (q : Quad) : List ℕ → ℕ → ℕ → (ℕ → ℕ → Bool) → Bool
  | [], c, m, f => f c m
  | x :: xs, c, m, f => frcT (sample q x) (fun v =>
    Bool.rec (frcT (mark m v) (fun h => sweep q xs c h f)) (sweep q xs (c + 1) m f)
      ((v == 0) || (v == 15)))

theorem mark_fixed {m v : ℕ} (hm : m.testBit v = true) : mark m v = m := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [mark, Nat.testBit_lor, Nat.testBit_two_pow]
  by_cases he : j = v
  · subst j; simp [hm]
  · simp [Ne.symm he]

theorem sweep_eq (q : Quad) (ws : List ℕ) (c m : ℕ) (f : ℕ → ℕ → Bool)
    (h0 : m.testBit 0 = true) (hF : m.testBit 15 = true) :
    sweep q ws c m f = f (c + (ws.filter (constant q)).length) (m ||| stamped q ws) := by
  induction ws generalizing c m with
  | nil =>
    simp only [sweep, List.filter_nil, List.length_nil, Nat.add_zero, stamped]
    have he : (32769 : ℕ) = (2 ^ 0 ||| 2 ^ 15) := by decide
    rw [he, ← Nat.or_assoc, show m ||| 2 ^ 0 = m from mark_fixed h0,
      show m ||| 2 ^ 15 = m from mark_fixed hF]
  | cons x xs ih =>
    rw [sweep, frcT_eq]
    by_cases hh : sample q x = 0 ∨ sample q x = 15
    · have hv : ((sample q x == 0) || (sample q x == 15)) = true := by simpa using hh
      have hc : constant q x = true := by simpa [constant] using hh
      have hmark : mark m (sample q x) = m := by rcases hh with h | h; exact h ▸ mark_fixed h0; exact h ▸ mark_fixed hF
      simp only [hv, ih _ _ h0 hF, List.filter_cons_of_pos hc, List.length_cons, stamped]
      rw [show m ||| mark (stamped q xs) (sample q x) = mark m (sample q x) ||| stamped q xs by
        simp only [mark, Nat.or_left_comm, Nat.or_assoc, Nat.or_comm]]
      rw [hmark]; congr 1; omega
    · have hv : ((sample q x == 0) || (sample q x == 15)) = false := by simpa using hh
      have hc : constant q x = false := by simpa [constant] using hh
      have f0 : (mark m (sample q x)).testBit 0 = true := by simp only [mark, Nat.testBit_lor, h0, Bool.true_or]
      have fF : (mark m (sample q x)).testBit 15 = true := by simp only [mark, Nat.testBit_lor, hF, Bool.true_or]
      simp only [hv, frcT_eq, ih _ _ f0 fF, List.filter_cons_of_neg (by simpa using hc : ¬ constant q x = true), stamped]
      simp only [mark, Nat.or_left_comm, Nat.or_assoc, Nat.or_comm]

def block (q : Quad) (k : ℕ) (ws : List ℕ) : Bool :=
  sweep q ws 0 32769 (fun c m => decide (k < c) || bad (k - c) m)

theorem block_eq (q : Quad) (k : ℕ) (ws : List ℕ) : block q k ws = reject q k ws := by
  unfold block
  rw [sweep_eq _ _ _ _ _ (by decide) (by decide)]
  have hsize : 32769 ||| stamped q ws = stamped q ws := by
    obtain ⟨h0, hF⟩ := constants_seen q ws
    rw [Nat.or_comm, show (32769 : ℕ) = (2 ^ 0 ||| 2 ^ 15) by decide, ← Nat.or_assoc,
      show stamped q ws ||| 2 ^ 0 = _ from mark_fixed h0,
      show stamped q ws ||| 2 ^ 15 = _ from mark_fixed hF]
  simp [hsize, reject]

abbrev Packed := Quad × ℕ × ℕ

def costFilter (f : Packed) : List ℕ → ℕ → Bool
  | [], _ => true
  | w :: ws, room =>
    frcT (Nat.land w f.2.1) (fun a =>
      Bool.rec
        (Bool.rec (match room with
          | 0 => false
          | b + 1 => costFilter f ws b)
          (costFilter f ws room) (Nat.beq a 0 || Nat.beq a f.2.1))
        false (Nat.beq a f.2.2))

def guarded (f : Packed) (k : ℕ) (ws : List ℕ) : Bool :=
  Bool.rec false (block f.1 k ws) (costFilter f ws (len ws + 3 - k))

def cut1 (fs : List Packed) : ℕ → List ℕ → Bool :=
  Nat.rec (motive := fun _ => List ℕ → Bool) reach1 (fun j rest ws =>
    Bool.rec (stepF (j + 1) rest ws) false
      (Nat.ble (j + 2) (len ws + 1) && fs.any (fun f => guarded f (j + 2) ws)))

def cut (fs : List Packed) : ℕ → List ℕ → Bool
  | 0, ws => isGoal ws
  | k + 1, ws => cut1 fs k ws

theorem cut_complete (fs : List Packed) (ok : fs.all (fun f => validQuad f.1) = true) :
    ∀ k ws, ws.Nodup → live bopP uopP M60 k ws.toFinset → cut fs k ws = true := by
  intro k; induction k with
  | zero => intro ws hn h; simp [cut, isGoal_eq, singleton_list hn h]
  | succ k ih =>
    cases k with
    | zero => exact fun ws nd h => reach1_complete nd h
    | succ k =>
      intro ws nd h
      change Bool.rec (motive := fun _ => Bool) (stepF (k + 1) (cut fs (k + 1)) ws) false
        (Nat.ble (k + 2) (len ws + 1) && fs.any (fun f => guarded f (k + 2) ws)) = true
      have hno : fs.any (fun f => guarded f (k + 2) ws) = false := by
        cases e : fs.any (fun f => guarded f (k + 2) ws) with
        | false => rfl
        | true =>
          obtain ⟨q, hq, hb⟩ := List.any_eq_true.mp e
          have hval := validQuad_sound (List.all_eq_true.mp ok q hq)
          unfold guarded at hb
          rw [block_eq q.1, reject_sound hval.1 hval.2 nd h] at hb
          have hv (v : Bool) : Bool.rec (motive := fun _ => Bool) false false v = false := by cases v <;> rfl
          rw [hv] at hb
          contradiction
      rw [hno, Bool.and_false]
      change stepF (k + 1) (cut fs (k + 1)) ws = true
      rw [stepF_eq, Bool.or_eq_true]
      by_cases hg : ws = [M60]
      · exact Or.inl (by simp [hg])
      · obtain ⟨c, hc, nc, lc⟩ := step_kidsL nd h hg
        exact Or.inr (List.any_eq_true.mpr ⟨c, hc, ih c nc lc⟩)

theorem children_no (fs : List Packed) (k : ℕ) (ws : List ℕ) (hs : ws ≠ [M60])
    (ch : (kidsL (k + 1) ws).all (fun c => !cut fs (k + 1) c) = true) : !cut fs (k + 2) ws = true := by
  have hno : (kidsL (k + 1) ws).any (cut fs (k + 1)) = false := by
    cases h : (kidsL (k + 1) ws).any (cut fs (k + 1)) with
    | false => rfl
    | true =>
      obtain ⟨c, hc, hy⟩ := List.any_eq_true.mp h
      have hh := List.all_eq_true.mp ch c hc
      simp [hy] at hh
  have ev : stepF (k + 1) (cut fs (k + 1)) ws = false := by
    rw [stepF_eq, hno]; simpa using hs
  change !(Bool.rec (motive := fun _ => Bool) (stepF (k + 1) (cut fs (k + 1)) ws) false
    (Nat.ble (k + 2) (len ws + 1) && fs.any (fun f => guarded f (k + 2) ws))) = true
  rw [ev]
  cases (Nat.ble (k + 2) (len ws + 1) && fs.any (fun f => guarded f (k + 2) ws)) <;> rfl

theorem step_split (fs : List Packed) (ok : fs.all (fun f => validQuad f.1) = true)
    (k : ℕ) (ws : List ℕ) (hng : ws ≠ [M60]) (nd : ws.Nodup)
    (hard : List (List ℕ))
    (hcheck : (kidsL (k + 1) ws).all (fun c => Bool.rec (!cut fs (k + 1) c) true (hard.contains c)) = true)
    (hhard : ∀ c ∈ hard, ¬live bopP uopP M60 (k + 1) c.toFinset) :
    ¬live bopP uopP M60 (k + 2) ws.toFinset := by
  intro h
  obtain ⟨c, hc, hnc, hlc⟩ := step_kidsL nd h hng
  have h1 := List.all_eq_true.mp hcheck c hc
  cases hm : hard.contains c with
  | true =>
    exact hhard c (List.contains_iff_mem.mp hm) hlc
  | false =>
    rw [hm] at h1
    change (!cut fs (k + 1) c) = true at h1
    have hyes := cut_complete fs ok (k + 1) c hnc hlc
    simp [hyes] at h1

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

theorem cut_minor_impossible (boxes : List Four.Packed) (valid : boxes.all (fun f => Four.validQuad f.1) = true) (k : Nat) (ls : List Nat) (nd : ls.Nodup)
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

namespace Restriction

def nodupB : List ℕ → Bool
  | [] => true
  | x :: xs => !(memN x xs) && nodupB xs

theorem nodup_of_nodupB : ∀ ws : List ℕ, nodupB ws = true → ws.Nodup
  | [], _ => List.nodup_nil
  | x :: xs, h => by
    simp only [nodupB, Bool.and_eq_true, Bool.not_eq_true', memN_eq] at h
    exact List.nodup_cons.mpr ⟨fun hm => Bool.noConfusion ((List.contains_iff_mem.mpr hm).symm.trans h.1), nodup_of_nodupB xs h.2⟩

def trimGo (p s : List ℕ) : List ℕ → ℕ → Bool
  | [], c => Nat.beq c 0
  | x :: xs, c =>
    frc (project p x) (fun y =>
      Bool.rec
        (Bool.rec false (trimGo p s xs c) (memN y s))
        (trimGo p s xs (Nat.sub c 1))
        (orB (Nat.beq y 0) (Nat.beq y M2)))

theorem trimGo_sound (p s : List ℕ) :
    ∀ (ws : List ℕ) (c : ℕ), ws.Nodup → trimGo p s ws c = true →
      c ≤ count (project p) ConstWords ws.toFinset ∧
      (ws.toFinset.image (project p)) ⊆ ConstWords ∪ s.toFinset
  | [], c, _, h => by
    simp only [trimGo, Nat.beq_eq] at h
    subst h
    exact ⟨Nat.zero_le _, by simp⟩
  | x :: xs, c, hnd, h => by
    obtain ⟨hx_nr, hxs_nd⟩ := List.nodup_cons.mp hnd
    have hx_not_fs : x ∉ xs.toFinset := by simpa using hx_nr
    unfold trimGo at h
    rw [frc_eq, brec, orB_eq] at h
    by_cases hc : (Nat.beq (project p x) 0 || Nat.beq (project p x) M2) = true
    · simp only [hc, ↓reduceIte] at h
      obtain ⟨hcnt, hsub⟩ := trimGo_sound p s xs (Nat.sub c 1) hxs_nd h
      have hconst : project p x ∈ ConstWords := by
        simp only [Bool.or_eq_true, Nat.beq_eq] at hc
        simp only [ConstWords, Finset.mem_insert, Finset.mem_singleton]
        exact hc
      constructor
      · rw [List.toFinset_cons, count_insert _ _ _ _ hx_not_fs]
        simp only [hconst, ↓reduceIte]
        change c - 1 ≤ _ at hcnt
        omega
      · rw [List.toFinset_cons, Finset.image_insert]
        exact Finset.insert_subset (Finset.mem_union_left _ hconst) hsub
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
      rw [brec] at h
      by_cases hm : memN (project p x) s = true
      · simp only [hm, ↓reduceIte] at h
        obtain ⟨hcnt, hsub⟩ := trimGo_sound p s xs c hxs_nd h
        have hms : project p x ∈ s.toFinset := by
          rw [memN_eq, List.contains_iff_mem] at hm
          exact List.mem_toFinset.mpr hm
        constructor
        · rw [List.toFinset_cons, count_insert _ _ _ _ hx_not_fs]
          have : count (project p) ConstWords xs.toFinset ≤
              count (project p) ConstWords xs.toFinset + (if project p x ∈ ConstWords then 1 else 0) :=
            Nat.le_add_right _ _
          omega
        · rw [List.toFinset_cons, Finset.image_insert]
          exact Finset.insert_subset (Finset.mem_union_right _ hms) hsub
      · simp only [hm, Bool.false_eq_true, ↓reduceIte] at h

def checkSel (p : List ℕ) : Bool :=
  Nat.beq (len p) (2 * P) && Nat.beq (project p M60) M60 && Nat.beq (project p M2) M2

def checkTrim (p s ws : List ℕ) (c : ℕ) : Bool :=
  nodupB ws && trimGo p s ws c

theorem minor_bound_fast (p s ws : List ℕ) (k c : ℕ)
    (hsel : checkSel p = true)
    (hok : checkTrim p s ws c = true)
    (no : ¬build bopP uopP M60 k s.toFinset) :
    ¬live bopP uopP M60 (k + c) ws.toFinset := by
  unfold checkSel at hsel
  unfold checkTrim at hok
  simp only [Bool.and_eq_true, Nat.beq_eq, len_eq] at hsel hok
  obtain ⟨⟨hlen, hgoal⟩, htop⟩ := hsel
  obtain ⟨hnd, hgo⟩ := hok
  obtain ⟨hsav, hav⟩ := trimGo_sound p s ws c (nodup_of_nodupB ws hnd) hgo
  exact minor_bound_trim p s ws k c hlen hgoal htop hsav hav no

end Restriction

open Restriction Four
private abbrev CW (p : Bool) := {_u : Unit // p = true}
private def mchain {p q : Bool} (prev : CW p) (h : q = true) : CW q := ⟨prev.1,h⟩
private noncomputable def startM : CW true := ⟨(),rfl⟩
private def repN : ℕ → List ℕ → List ℕ | 0, _ => [] | n + 1, xs => xs ++ repN n xs
private def rep60 (xs : List ℕ) : List ℕ := (repN 16 xs).take 60
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem MT (p : List ℕ) (hp : checkSel p = true) (s ws : List ℕ) (k c : ℕ) (no : ¬build bopP uopP M60 k s.toFinset) (hok : checkTrim p s ws c = true := by decide +kernel) : ¬live bopP uopP M60 (k + c) ws.toFinset := minor_bound_fast p s ws k c hp hok no
private def x0 : ℕ := (mkW 55452822319187202 446282299717595523)
private def x1 : ℕ := (mkW 427017738115214610 580401955491810816)
private def x2 : ℕ := (mkW 581184808517374152 540960236765676000)
private def x3 : ℕ := (mkW 952749724313401560 18045202044305436)
private def u1 : List ℕ := [x0,x1,x2,x3]
private def b3 : List Packed := [((2, 5, 60, 63), (mkW 9 36), 36),((2, 9, 60, 64), (mkW 17 516), 516),((0, 9, 60, 61), (mkW 3 513), 513)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem v4 : b3.all (fun f => validQuad f.1) = true := by decide +kernel
private abbrev ok5 := fun w => !cutMinorOK b3 7 w
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def c6 : CW (((u1.sublists).drop 0).all ok5) := mchain startM (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem nb2 : ¬build bopP uopP M60 7 u1.toFinset := cut_minor_impossible b3 v4 7 u1 (by decide +kernel) (by simpa using c6.2)
private def x4 : ℕ := (mkW 145707836744161928 13774734219218688)
private def x5 : ℕ := (mkW 145707836744161928 219001561445081292)
private def x6 : ℕ := (mkW 389580446085054741 870376724771193648)
private def x7 : ℕ := (mkW 617633221777630306 868085333797945584)
private def u7 : List ℕ := [x4,x5,x6,x7]
private abbrev ok9 := fun w => !minorOK 7 w
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def c10 : CW (((u7.sublists).drop 0).all ok9) := mchain c6 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem nb8 : ¬build bopP uopP M60 7 u7.toFinset := minor_impossible 7 u7 (by decide +kernel) (by simpa using c10.2)
private def x8 : ℕ := (mkW 22518291335909408 2247401768206336)
private def x9 : ℕ := (mkW 23803141846118496 576464063723223152)
private def x10 : ℕ := (mkW 74876746691840770 4380866658176)
private def x11 : ℕ := (mkW 74876746691840770 135354279954415619)
private def x12 : ℕ := (mkW 288311783115457544 434316854896100876)
private def x13 : ℕ := (mkW 289596633625666632 33776997271339008)
private def x14 : ℕ := (mkW 765929832953430165 6786306033107328)
private def u11 : List ℕ := [x8,x9,x10,x11,x12,x13,x14]
private def q13 : List ℕ := [x8,x9,x10,x11,x12,x13]
private def s0 : List ℕ := rep60 [2,2,4,4,4,14,14,18,18,20,20,20,2,2,4,14,14,18,18,20] ++ rep60 [60,63,60,65,66,60,65,65,63,60,63,66,65,66,63,63,66,60,66,65]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp0 : checkSel s0 = true := by decide +kernel
private def q14 : List ℕ := [x8,x9,x10,x11,x13,x14]
private def s1 : List ℕ := rep60 [2,2,0,0,20,20,23,23,7,7,9,9,2,0,20,23,7,9] ++ rep60 [60,63,60,61,60,63,63,61,60,61,63,61,61,63,61,60,63,60]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp1 : checkSel s1 = true := by decide +kernel
private def q15 : List ℕ := [x8,x9,x10,x12,x13,x14]
private def s2 : List ℕ := rep60 [0,0,4,4,7,7,11,11,14,14,16,16,0,4,7,11,14,16] ++ rep60 [60,61,60,65,60,61,61,65,60,65,61,65,65,61,65,60,61,60]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp2 : checkSel s2 = true := by decide +kernel
private def q16 : List ℕ := [x8,x10,x11,x12,x13,x14]
private def s3 : List ℕ := rep60 [4,4,0,0,14,14,16,16,7,7,11,11,4,0,14,16,7,11] ++ rep60 [60,65,60,61,60,65,65,61,60,61,65,61,61,65,61,60,65,60]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp3 : checkSel s3 = true := by decide +kernel
private def q17 : List ℕ := [x8,x9,x10,x11,x12,x13,x14]
private def b18 : List Packed := [((2, 20, 63, 60), (mkW 9 1048580), 1048580),((0, 7, 60, 61), (mkW 3 129), 129),((4, 20, 60, 66), (mkW 65 1048592), 1048592),((7, 14, 65, 60), (mkW 33 16512), 16512),((7, 20, 60, 66), (mkW 65 1048704), 1048704),((4, 14, 65, 60), (mkW 33 16400), 16400)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem v19 : b18.all (fun f => validQuad f.1) = true := by decide +kernel
private abbrev g20 := kidsL 8 q17
private abbrev o21 := fun w => !cut b18 8 w
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def c22 : CW ((((g20).drop 0).take 24).all o21) := mchain c10 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def c23 : CW ((((g20).drop 24).take 24).all o21) := mchain c22 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def c24 : CW (((g20).drop 48).all o21) := mchain c23 (by decide +kernel)
private theorem p25 : ((g20).drop 24).all o21 = true := all_next _ _ 24 24 c23.2 c24.2
private theorem p26 : ((g20).drop 0).all o21 = true := all_next _ _ 0 24 c22.2 p25
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem ns27 : ¬live bopP uopP M60 9 q17.toFinset := by
  intro h
  have yes := cut_complete b18 v19 9 q17 (by decide +kernel) h
  have no := Four.children_no b18 7 q17 (by decide +kernel) (by simpa using p26)
  simp [yes] at no
private def d28 : List (List ℕ) := [q13,q14,q15,q16,q17]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem nb12 : ¬build bopP uopP M60 9 u11.toFinset := by
  apply build_cases 9 u11 (by decide +kernel) d28 (by decide +kernel)
  intro l hl
  simp only [d28, List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl
  · exact MT s0 sp0 u1 q13 7 2 nb2
  · exact MT s1 sp1 u7 q14 7 2 nb8
  · exact MT s2 sp2 u7 q15 7 2 nb8
  · exact MT s3 sp3 u7 q16 7 2 nb8
  · exact ns27
private def x15 : ℕ := (mkW 286603704541333 2001118007714688)
private def x16 : ℕ := (mkW 41236359168544776 1009053021092453388)
private def x17 : ℕ := (mkW 146411039259428098 141863517115318275)
private def x18 : ℕ := (mkW 452744895846223650 277078943473536)
private def x19 : ℕ := (mkW 699890005056081992 17732955745542144)
private def u29 : List ℕ := [x15,x16,x17,x18,x19]
private def b31 : List Packed := [((7, 4, 60, 65), (mkW 33 144), 144),((4, 13, 60, 66), (mkW 65 8208), 8208),((2, 13, 60, 63), (mkW 9 8196), 8196),((7, 0, 60, 61), (mkW 3 129), 129)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem v32 : b31.all (fun f => validQuad f.1) = true := by decide +kernel
private abbrev ok33 := fun w => !cutMinorOK b31 8 w
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def c34 : CW ((((u29.sublists).drop 0).take 16).all ok33) := mchain c24 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def c35 : CW (((u29.sublists).drop 16).all ok33) := mchain c34 (by decide +kernel)
private theorem p36 : ((u29.sublists).drop 0).all ok33 = true := all_next _ _ 0 16 c34.2 c35.2
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem nb30 : ¬build bopP uopP M60 8 u29.toFinset := cut_minor_impossible b31 v32 8 u29 (by decide +kernel) (by simpa using p36)
private def x20 : ℕ := (mkW 642390814622216 33780909922059148)
private def x21 : ℕ := (mkW 19925662392394312 1116892707854221312)
private def x22 : ℕ := (mkW 38303136837861397 549487378559)
private def x23 : ℕ := (mkW 293015523772351618 252465465964675075)
private def x24 : ℕ := (mkW 374115647768120706 17042430246784)
private def x25 : ℕ := (mkW 720577057608470560 36011204835000320)
private def x26 : ℕ := (mkW 739860329186242656 13675175885936)
private def u37 : List ℕ := [x20,x21,x22,x23,x24,x25,x26]
private def q39 : List ℕ := [x20,x21,x22,x23,x24,x26]
private def b40 : List Packed := [((4, 16, 60, 65), (mkW 33 65552), 65552),((10, 14, 61, 65), (mkW 34 17408), 17408),((10, 16, 68, 65), (mkW 288 66560), 66560),((7, 24, 68, 63), (mkW 264 16777344), 16777344)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem v41 : b40.all (fun f => validQuad f.1) = true := by decide +kernel
private abbrev g42 := kidsL 8 q39
private abbrev o43 := fun w => !cut b40 8 w
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def c44 : CW ((((g42).drop 0).take 24).all o43) := mchain c35 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def c45 : CW ((((g42).drop 24).take 24).all o43) := mchain c44 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def c46 : CW (((g42).drop 48).all o43) := mchain c45 (by decide +kernel)
private theorem p47 : ((g42).drop 24).all o43 = true := all_next _ _ 24 24 c45.2 c46.2
private theorem p48 : ((g42).drop 0).all o43 = true := all_next _ _ 0 24 c44.2 p47
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem ns49 : ¬live bopP uopP M60 9 q39.toFinset := by
  intro h
  have yes := cut_complete b40 v41 9 q39 (by decide +kernel) h
  have no := Four.children_no b40 7 q39 (by decide +kernel) (by simpa using p48)
  simp [yes] at no
private def q50 : List ℕ := [x20,x21,x22,x23,x25,x26]
private def s4 : List ℕ := rep60 [7,7,10,10,10,16,16,19,19,24,24,24,7,7,10,16,16,19,19,24] ++ rep60 [68,63,68,65,66,68,65,65,63,68,63,66,65,66,63,63,66,68,66,65]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp4 : checkSel s4 = true := by decide +kernel
private def q51 : List ℕ := [x20,x21,x23,x24,x25,x26]
private def s5 : List ℕ := rep60 [2,2,4,4,4,16,16,19,19,24,24,24,2,2,4,16,16,19,19,24] ++ rep60 [60,63,60,65,66,60,65,65,63,60,63,66,65,66,63,63,66,60,66,65]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp5 : checkSel s5 = true := by decide +kernel
private def q52 : List ℕ := [x20,x22,x23,x24,x25,x26]
private def b53 : List Packed := [((24, 10, 68, 66), (mkW 320 16778240), 16778240),((24, 4, 66, 60), (mkW 65 16777232), 16777232),((24, 7, 68, 63), (mkW 264 16777344), 16777344),((24, 2, 63, 60), (mkW 9 16777220), 16777220)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem v54 : b53.all (fun f => validQuad f.1) = true := by decide +kernel
private abbrev g55 := kidsL 8 q52
private abbrev o56 := fun w => !cut b53 8 w
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def c57 : CW ((((g55).drop 0).take 24).all o56) := mchain c46 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def c58 : CW ((((g55).drop 24).take 24).all o56) := mchain c57 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def c59 : CW (((g55).drop 48).all o56) := mchain c58 (by decide +kernel)
private theorem p60 : ((g55).drop 24).all o56 = true := all_next _ _ 24 24 c58.2 c59.2
private theorem p61 : ((g55).drop 0).all o56 = true := all_next _ _ 0 24 c57.2 p60
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem ns62 : ¬live bopP uopP M60 9 q52.toFinset := by
  intro h
  have yes := cut_complete b53 v54 9 q52 (by decide +kernel) h
  have no := Four.children_no b53 7 q52 (by decide +kernel) (by simpa using p61)
  simp [yes] at no
private def q63 : List ℕ := [x20,x21,x22,x23,x24,x25,x26]
private def b64 : List Packed := [((16, 10, 68, 65), (mkW 288 66560), 66560),((16, 4, 65, 60), (mkW 33 65552), 65552),((24, 2, 60, 63), (mkW 9 16777220), 16777220),((24, 7, 68, 63), (mkW 264 16777344), 16777344)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem v65 : b64.all (fun f => validQuad f.1) = true := by decide +kernel
private abbrev g66 := kidsL 8 q63
private abbrev o67 := fun w => !cut b64 8 w
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def c68 : CW ((((g66).drop 0).take 24).all o67) := mchain c59 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def c69 : CW ((((g66).drop 24).take 24).all o67) := mchain c68 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def c70 : CW (((g66).drop 48).all o67) := mchain c69 (by decide +kernel)
private theorem p71 : ((g66).drop 24).all o67 = true := all_next _ _ 24 24 c69.2 c70.2
private theorem p72 : ((g66).drop 0).all o67 = true := all_next _ _ 0 24 c68.2 p71
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem ns73 : ¬live bopP uopP M60 9 q63.toFinset := by
  intro h
  have yes := cut_complete b64 v65 9 q63 (by decide +kernel) h
  have no := Four.children_no b64 7 q63 (by decide +kernel) (by simpa using p72)
  simp [yes] at no
private def d74 : List (List ℕ) := [q39,q50,q51,q52,q63]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem nb38 : ¬build bopP uopP M60 9 u37.toFinset := by
  apply build_cases 9 u37 (by decide +kernel) d74 (by decide +kernel)
  intro l hl
  simp only [d74, List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl
  · exact ns49
  · exact MT s4 sp4 u1 q50 7 2 nb2
  · exact MT s5 sp5 u1 q51 7 2 nb2
  · exact ns62
  · exact ns73
private def x27 : ℕ := (mkW 286603704541333 1134911469917831295)
private def x28 : ℕ := (mkW 964987502474332768 3848391360624)
private def u75 : List ℕ := [x27,x16,x17,x18,x19,x28]
private def b77 : List Packed := [((7, 0, 61, 60), (mkW 3 129), 129),((2, 13, 60, 63), (mkW 9 8196), 8196),((7, 4, 60, 65), (mkW 33 144), 144),((13, 4, 66, 60), (mkW 65 8208), 8208)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem v78 : b77.all (fun f => validQuad f.1) = true := by decide +kernel
private abbrev ok79 := fun w => !cutMinorOK b77 8 w
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def c80 : CW ((((u75.sublists).drop 0).take 16).all ok79) := mchain c70 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def c81 : CW ((((u75.sublists).drop 16).take 16).all ok79) := mchain c80 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def c82 : CW ((((u75.sublists).drop 32).take 16).all ok79) := mchain c81 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def c83 : CW (((u75.sublists).drop 48).all ok79) := mchain c82 (by decide +kernel)
private theorem p84 : ((u75.sublists).drop 32).all ok79 = true := all_next _ _ 32 16 c82.2 c83.2
private theorem p85 : ((u75.sublists).drop 16).all ok79 = true := all_next _ _ 16 16 c81.2 p84
private theorem p86 : ((u75.sublists).drop 0).all ok79 = true := all_next _ _ 0 16 c80.2 p85
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem nb76 : ¬build bopP uopP M60 8 u75.toFinset := cut_minor_impossible b77 v78 8 u75 (by decide +kernel) (by simpa using p86)
private def x29 : ℕ := (mkW 45599019510272673 140187732545504)
private def x30 : ℕ := (mkW 74349122318016578 99083044134060130)
private def x31 : ℕ := (mkW 144327669843624196 145834888686436740)
private def x32 : ℕ := (mkW 385106860205794378 2111062325587968)
private def x33 : ℕ := (mkW 722215624890779924 33776997221793792)
private def x34 : ℕ := (mkW 888645692934933528 864797162607742488)
private def u87 : List ℕ := [x29,x30,x31,x32,x33,x34]
private def q89 : List ℕ := [x29,x30,x31,x32,x33,x34]
private def b90 : List Packed := [((18, 7, 60, 62), (mkW 5 262272), 262272),((12, 5, 60, 61), (mkW 3 4128), 4128),((0, 7, 60, 62), (mkW 5 129), 129),((3, 7, 60, 63), (mkW 9 136), 136)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem v91 : b90.all (fun f => validQuad f.1) = true := by decide +kernel
private abbrev g92 := kidsL 8 q89
private abbrev o93 := fun w => !cut b90 8 w
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def c94 : CW ((((g92).drop 0).take 24).all o93) := mchain c83 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def c95 : CW ((((g92).drop 24).take 24).all o93) := mchain c94 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def c96 : CW (((g92).drop 48).all o93) := mchain c95 (by decide +kernel)
private theorem p97 : ((g92).drop 24).all o93 = true := all_next _ _ 24 24 c95.2 c96.2
private theorem p98 : ((g92).drop 0).all o93 = true := all_next _ _ 0 24 c94.2 p97
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem ns99 : ¬live bopP uopP M60 9 q89.toFinset := by
  intro h
  have yes := cut_complete b90 v91 9 q89 (by decide +kernel) h
  have no := Four.children_no b90 7 q89 (by decide +kernel) (by simpa using p98)
  simp [yes] at no
private def d100 : List (List ℕ) := [q89]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem nb88 : ¬build bopP uopP M60 9 u87.toFinset := by
  apply build_cases 9 u87 (by decide +kernel) d100 (by decide +kernel)
  intro l hl
  simp only [d100, List.mem_cons, List.not_mem_nil, or_false] at hl
  subst hl
  exact ns99
private def x35 : ℕ := (mkW 2536920144479056 1134915627845158848)
private def x36 : ℕ := (mkW 189797714410753028 583222774988277254)
private def x37 : ℕ := (mkW 368612857335354224 9007439775006776)
private def x38 : ℕ := (mkW 555873651601628196 272682641848320)
private def x39 : ℕ := (mkW 594510932860739723 17733194119839807)
private def x40 : ℕ := (mkW 594510932860739723 432593506347835776)
private def u101 : List ℕ := [x35,x36,x37,x38,x39,x40]
private abbrev ok103 := fun w => !minorOK 6 w
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def c104 : CW ((((u101.sublists).drop 0).take 16).all ok103) := mchain c96 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def c105 : CW ((((u101.sublists).drop 16).take 16).all ok103) := mchain c104 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def c106 : CW ((((u101.sublists).drop 32).take 16).all ok103) := mchain c105 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def c107 : CW (((u101.sublists).drop 48).all ok103) := mchain c106 (by decide +kernel)
private theorem p108 : ((u101.sublists).drop 32).all ok103 = true := all_next _ _ 32 16 c106.2 c107.2
private theorem p109 : ((u101.sublists).drop 16).all ok103 = true := all_next _ _ 16 16 c105.2 p108
private theorem p110 : ((u101.sublists).drop 0).all ok103 = true := all_next _ _ 0 16 c104.2 p109
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem nb102 : ¬build bopP uopP M60 6 u101.toFinset := minor_impossible 6 u101 (by decide +kernel) (by simpa using p110)
private def x41 : ℕ := (mkW 144718957974258213 31559312349360159)
private def x42 : ℕ := (mkW 144718957974258213 688594002844946016)
private def u111 : List ℕ := [x0,x41,x42,x1,x2,x3]
private abbrev ok113 := fun w => !minorOK 5 w
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def c114 : CW ((((u111.sublists).drop 0).take 16).all ok113) := mchain c107 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def c115 : CW ((((u111.sublists).drop 16).take 16).all ok113) := mchain c114 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def c116 : CW ((((u111.sublists).drop 32).take 16).all ok113) := mchain c115 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def c117 : CW (((u111.sublists).drop 48).all ok113) := mchain c116 (by decide +kernel)
private theorem p118 : ((u111.sublists).drop 32).all ok113 = true := all_next _ _ 32 16 c116.2 c117.2
private theorem p119 : ((u111.sublists).drop 16).all ok113 = true := all_next _ _ 16 16 c115.2 p118
private theorem p120 : ((u111.sublists).drop 0).all ok113 = true := all_next _ _ 0 16 c114.2 p119
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem nb112 : ¬build bopP uopP M60 5 u111.toFinset := minor_impossible 5 u111 (by decide +kernel) (by simpa using p120)
private def u121 : List ℕ := [x0,x41,x1,x2,x3]
private abbrev ok123 := fun w => !minorOK 6 w
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def c124 : CW ((((u121.sublists).drop 0).take 16).all ok123) := mchain c117 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def c125 : CW (((u121.sublists).drop 16).all ok123) := mchain c124 (by decide +kernel)
private theorem p126 : ((u121.sublists).drop 0).all ok123 = true := all_next _ _ 0 16 c124.2 c125.2
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem nb122 : ¬build bopP uopP M60 6 u121.toFinset := minor_impossible 6 u121 (by decide +kernel) (by simpa using p126)
private def x43 : ℕ := (mkW 18129868705762592 1009083395604488064)
private def x44 : ℕ := (mkW 146671392392290971 1136894995236184575)
private def x45 : ℕ := (mkW 365495394775486468 54254544159774727)
private def x46 : ℕ := (mkW 640754717439069536 72061717208629368)
private def x47 : ℕ := (mkW 988120243508793412 17732955745542144)
private def u127 : List ℕ := [x43,x44,x45,x46,x47]
private def b129 : List Packed := [((0, 16, 60, 62), (mkW 5 65537), 65537),((3, 9, 60, 65), (mkW 33 520), 520),((3, 16, 60, 66), (mkW 65 65544), 65544),((11, 16, 62, 65), (mkW 36 67584), 67584)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem v130 : b129.all (fun f => validQuad f.1) = true := by decide +kernel
private abbrev ok131 := fun w => !cutMinorOK b129 7 w
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def c132 : CW ((((u127.sublists).drop 0).take 16).all ok131) := mchain c125 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def c133 : CW (((u127.sublists).drop 16).all ok131) := mchain c132 (by decide +kernel)
private theorem p134 : ((u127.sublists).drop 0).all ok131 = true := all_next _ _ 0 16 c132.2 c133.2
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem nb128 : ¬build bopP uopP M60 7 u127.toFinset := cut_minor_impossible b129 v130 7 u127 (by decide +kernel) (by simpa using p134)
private def x48 : ℕ := (mkW 119403260833630485 866661453544226816)
private def x49 : ℕ := (mkW 374115647768120706 252482508394921859)
private def u135 : List ℕ := [x20,x21,x22,x48,x49,x25,x26]
private def q137 : List ℕ := [x20,x21,x22,x48,x25,x26]
private def s6 : List ℕ := rep60 [7,7,10,10,10,14,14,19,19,21,21,21,7,7,10,14,14,19,19,21] ++ rep60 [61,63,61,65,66,61,65,65,63,61,63,66,65,66,63,63,66,61,66,65]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp6 : checkSel s6 = true := by decide +kernel
private def q138 : List ℕ := [x20,x21,x22,x49,x25,x26]
private def s7 : List ℕ := rep60 [7,7,7,10,10,10,10,14,14,16,16,19,19,21,21,21,24,24,24,7,7,10,14,14,14,16,16,16,19,19,19,21,21,24,24] ++ rep60 [61,68,63,61,68,65,66,61,65,68,65,65,63,61,63,66,68,63,66,65,66,63,68,63,66,61,63,66,61,68,66,68,65,61,65]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp7 : checkSel s7 = true := by decide +kernel
private def q139 : List ℕ := [x20,x21,x22,x48,x49,x25,x26]
private def b140 : List Packed := [((21, 10, 66, 61), (mkW 66 2098176), 2098176)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem v141 : b140.all (fun f => validQuad f.1) = true := by decide +kernel
private abbrev g142 := kidsL 7 q139
private abbrev o143 := fun w => !cut b140 7 w
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def c144 : CW ((((g142).drop 0).take 24).all o143) := mchain c133 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def c145 : CW ((((g142).drop 24).take 24).all o143) := mchain c144 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def c146 : CW (((g142).drop 48).all o143) := mchain c145 (by decide +kernel)
private theorem p147 : ((g142).drop 24).all o143 = true := all_next _ _ 24 24 c145.2 c146.2
private theorem p148 : ((g142).drop 0).all o143 = true := all_next _ _ 0 24 c144.2 p147
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem ns149 : ¬live bopP uopP M60 8 q139.toFinset := by
  intro h
  have yes := cut_complete b140 v141 8 q139 (by decide +kernel) h
  have no := Four.children_no b140 6 q139 (by decide +kernel) (by simpa using p148)
  simp [yes] at no
private def d150 : List (List ℕ) := [q137,q138,q139]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem nb136 : ¬build bopP uopP M60 8 u135.toFinset := by
  apply build_cases 8 u135 (by decide +kernel) d150 (by decide +kernel)
  intro l hl
  simp only [d150, List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl
  · exact MT s6 sp6 u121 q137 6 2 nb122
  · exact MT s7 sp7 u127 q138 7 1 nb128
  · exact ns149
private def x50 : ℕ := (mkW 952749724313401560 559005438809981436)
private def u151 : List ℕ := [x0,x42,x1,x2,x50]
private abbrev ok153 := fun w => !minorOK 6 w
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def c154 : CW ((((u151.sublists).drop 0).take 16).all ok153) := mchain c146 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def c155 : CW (((u151.sublists).drop 16).all ok153) := mchain c154 (by decide +kernel)
private theorem p156 : ((u151.sublists).drop 0).all ok153 = true := all_next _ _ 0 16 c154.2 c155.2
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem nb152 : ¬build bopP uopP M60 6 u151.toFinset := minor_impossible 6 u151 (by decide +kernel) (by simpa using p156)
private def u157 : List ℕ := [x20,x21,x22,x48,x23,x49,x25,x26]
private def q159 : List ℕ := [x20,x21,x22,x48,x23,x25]
private def s8 : List ℕ := rep60 [14,14,16,16,16,4,4,0,0,10,10,10,14,14,16,4,4,0,0,10] ++ rep60 [65,61,65,60,68,65,60,60,61,65,61,68,60,68,61,61,68,65,68,60]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp8 : checkSel s8 = true := by decide +kernel
private def q160 : List ℕ := [x20,x21,x22,x48,x23,x49,x25]
private def s9 : List ℕ := rep60 [4,4,10,10,10,14,14,0,0,16,16,16,4,4,10,14,14,0,0,16] ++ rep60 [65,60,65,61,68,65,61,61,60,65,60,68,61,68,60,60,68,65,68,61]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp9 : checkSel s9 = true := by decide +kernel
private def q161 : List ℕ := [x20,x21,x22,x48,x25,x26]
private def q162 : List ℕ := [x20,x21,x22,x23,x25,x26]
private def q163 : List ℕ := [x21,x22,x48,x23,x25,x26]
private def s10 : List ℕ := rep60 [21,21,24,24,24,2,2,0,0,7,7,7,21,21,24,2,2,0,0,7] ++ rep60 [63,61,63,60,68,63,60,60,61,63,61,68,60,68,61,61,68,63,68,60]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp10 : checkSel s10 = true := by decide +kernel
private def q164 : List ℕ := [x20,x21,x22,x48,x23,x25,x26]
private def s11 : List ℕ := rep60 [14,14,21,21,21,7,7,19,19,10,10,10,14,14,21,7,7,19,19,10] ++ rep60 [61,65,61,63,66,61,63,63,65,61,65,66,63,66,65,65,66,61,66,63]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp11 : checkSel s11 = true := by decide +kernel
private def q165 : List ℕ := [x20,x21,x22,x49,x25,x26]
private def q166 : List ℕ := [x20,x21,x22,x48,x49,x25,x26]
private def b167 : List Packed := [((7, 21, 63, 61), (mkW 10 2097280), 2097280)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem v168 : b167.all (fun f => validQuad f.1) = true := by decide +kernel
private abbrev g169 := kidsL 7 q166
private abbrev o170 := fun w => !cut b167 7 w
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def c171 : CW ((((g169).drop 0).take 24).all o170) := mchain c155 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def c172 : CW ((((g169).drop 24).take 24).all o170) := mchain c171 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def c173 : CW (((g169).drop 48).all o170) := mchain c172 (by decide +kernel)
private theorem p174 : ((g169).drop 24).all o170 = true := all_next _ _ 24 24 c172.2 c173.2
private theorem p175 : ((g169).drop 0).all o170 = true := all_next _ _ 0 24 c171.2 p174
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem ns176 : ¬live bopP uopP M60 8 q166.toFinset := by
  intro h
  have yes := cut_complete b167 v168 8 q166 (by decide +kernel) h
  have no := Four.children_no b167 6 q166 (by decide +kernel) (by simpa using p175)
  simp [yes] at no
private def q177 : List ℕ := [x20,x21,x22,x23,x49,x25,x26]
private def q178 : List ℕ := [x21,x22,x48,x23,x49,x25,x26]
private def s12 : List ℕ := rep60 [2,2,7,7,7,21,21,0,0,24,24,24,2,2,7,21,21,0,0,24] ++ rep60 [63,60,63,61,68,63,61,61,60,63,60,68,61,68,60,60,68,63,68,61]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp12 : checkSel s12 = true := by decide +kernel
private def q179 : List ℕ := [x20,x21,x22,x48,x23,x49,x25,x26]
private def b180 : List Packed := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem v181 : b180.all (fun f => validQuad f.1) = true := by decide +kernel
private abbrev g182 := kidsL 7 q179
private abbrev o183 := fun w => !cut b180 7 w
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def c184 : CW ((((g182).drop 0).take 24).all o183) := mchain c173 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def c185 : CW (((g182).drop 24).all o183) := mchain c184 (by decide +kernel)
private theorem p186 : ((g182).drop 0).all o183 = true := all_next _ _ 0 24 c184.2 c185.2
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem ns187 : ¬live bopP uopP M60 8 q179.toFinset := by
  intro h
  have yes := cut_complete b180 v181 8 q179 (by decide +kernel) h
  have no := Four.children_no b180 6 q179 (by decide +kernel) (by simpa using p186)
  simp [yes] at no
private def d188 : List (List ℕ) := [q159,q160,q161,q162,q163,q164,q165,q166,q177,q178,q179]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem nb158 : ¬build bopP uopP M60 8 u157.toFinset := by
  apply build_cases 8 u157 (by decide +kernel) d188 (by decide +kernel)
  intro l hl
  simp only [d188, List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact MT s8 sp8 u121 q159 6 2 nb122
  · exact MT s9 sp9 u151 q160 6 2 nb152
  · exact MT s6 sp6 u121 q161 6 2 nb122
  · exact MT s4 sp4 u121 q162 6 2 nb122
  · exact MT s10 sp10 u121 q163 6 2 nb122
  · exact MT s11 sp11 u121 q164 6 2 nb122
  · exact MT s7 sp7 u127 q165 7 1 nb128
  · exact ns176
  · exact MT s5 sp5 u121 q177 6 2 nb122
  · exact MT s12 sp12 u151 q178 6 2 nb152
  · exact ns187
private def x51 : ℕ := (mkW 427017738115214610 1026684255209406339)
private def u189 : List ℕ := [x42,x1,x51,x2,x3]
private abbrev ok191 := fun w => !minorOK 6 w
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def c192 : CW ((((u189.sublists).drop 0).take 16).all ok191) := mchain c185 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def c193 : CW (((u189.sublists).drop 16).all ok191) := mchain c192 (by decide +kernel)
private theorem p194 : ((u189.sublists).drop 0).all ok191 = true := all_next _ _ 0 16 c192.2 c193.2
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem nb190 : ¬build bopP uopP M60 6 u189.toFinset := minor_impossible 6 u189 (by decide +kernel) (by simpa using p194)
private def u195 : List ℕ := [x42,x1,x51,x2]
private abbrev ok197 := fun w => !minorOK 6 w
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def c198 : CW (((u195.sublists).drop 0).all ok197) := mchain c193 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem nb196 : ¬build bopP uopP M60 6 u195.toFinset := minor_impossible 6 u195 (by decide +kernel) (by simpa using c198.2)
private def u199 : List ℕ := [x41,x42,x1,x3]
private abbrev ok201 := fun w => !minorOK 6 w
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def c202 : CW (((u199.sublists).drop 0).all ok201) := mchain c198 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem nb200 : ¬build bopP uopP M60 6 u199.toFinset := minor_impossible 6 u199 (by decide +kernel) (by simpa using c202.2)
private def u203 : List ℕ := [x41,x42,x1,x51]
private abbrev ok205 := fun w => !minorOK 6 w
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def c206 : CW (((u203.sublists).drop 0).all ok205) := mchain c202 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem nb204 : ¬build bopP uopP M60 6 u203.toFinset := minor_impossible 6 u203 (by decide +kernel) (by simpa using c206.2)
private def u207 : List ℕ := [x20,x21,x22,x48,x24,x49,x25,x26]
private def q209 : List ℕ := [x20,x21,x22,x48,x24,x26]
private def q210 : List ℕ := [x20,x21,x22,x24,x49,x26]
private def q211 : List ℕ := [x20,x21,x22,x48,x24,x49,x26]
private def q212 : List ℕ := [x20,x21,x22,x48,x25,x26]
private def q213 : List ℕ := [x20,x21,x48,x24,x25,x26]
private def q214 : List ℕ := [x20,x22,x48,x24,x25,x26]
private def q215 : List ℕ := [x20,x21,x22,x48,x24,x25,x26]
private def q216 : List ℕ := [x20,x21,x22,x49,x25,x26]
private def q217 : List ℕ := [x20,x21,x22,x48,x49,x25,x26]
private def b218 : List Packed := [((14, 10, 65, 61), (mkW 34 17408), 17408)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem v219 : b218.all (fun f => validQuad f.1) = true := by decide +kernel
private abbrev g220 := kidsL 7 q217
private abbrev o221 := fun w => !cut b218 7 w
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def c222 : CW ((((g220).drop 0).take 24).all o221) := mchain c206 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def c223 : CW ((((g220).drop 24).take 24).all o221) := mchain c222 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def c224 : CW (((g220).drop 48).all o221) := mchain c223 (by decide +kernel)
private theorem p225 : ((g220).drop 24).all o221 = true := all_next _ _ 24 24 c223.2 c224.2
private theorem p226 : ((g220).drop 0).all o221 = true := all_next _ _ 0 24 c222.2 p225
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem ns227 : ¬live bopP uopP M60 8 q217.toFinset := by
  intro h
  have yes := cut_complete b218 v219 8 q217 (by decide +kernel) h
  have no := Four.children_no b218 6 q217 (by decide +kernel) (by simpa using p226)
  simp [yes] at no
private def q228 : List ℕ := [x20,x21,x24,x49,x25,x26]
private def q229 : List ℕ := [x20,x22,x24,x49,x25,x26]
private def q230 : List ℕ := [x20,x21,x22,x24,x49,x25,x26]
private def q231 : List ℕ := [x20,x21,x48,x24,x49,x25,x26]
private def s13 : List ℕ := rep60 [16,16,24,24,24,2,2,19,19,4,4,4,16,16,24,2,2,19,19,4] ++ rep60 [60,65,60,63,66,60,63,63,65,60,65,66,63,66,65,65,66,60,66,63]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp13 : checkSel s13 = true := by decide +kernel
private def q232 : List ℕ := [x20,x22,x48,x24,x49,x25,x26]
private def q233 : List ℕ := [x20,x21,x22,x48,x24,x49,x25,x26]
private def b234 : List Packed := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem v235 : b234.all (fun f => validQuad f.1) = true := by decide +kernel
private abbrev g236 := kidsL 7 q233
private abbrev o237 := fun w => !cut b234 7 w
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def c238 : CW ((((g236).drop 0).take 24).all o237) := mchain c224 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def c239 : CW (((g236).drop 24).all o237) := mchain c238 (by decide +kernel)
private theorem p240 : ((g236).drop 0).all o237 = true := all_next _ _ 0 24 c238.2 c239.2
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem ns241 : ¬live bopP uopP M60 8 q233.toFinset := by
  intro h
  have yes := cut_complete b234 v235 8 q233 (by decide +kernel) h
  have no := Four.children_no b234 6 q233 (by decide +kernel) (by simpa using p240)
  simp [yes] at no
private def d242 : List (List ℕ) := [q209,q210,q211,q212,q213,q214,q215,q216,q217,q228,q229,q230,q231,q232,q233]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem nb208 : ¬build bopP uopP M60 8 u207.toFinset := by
  apply build_cases 8 u207 (by decide +kernel) d242 (by decide +kernel)
  intro l hl
  simp only [d242, List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact MT s8 sp8 u189 q209 6 2 nb190
  · exact MT s8 sp8 u195 q210 6 2 nb196
  · exact MT s8 sp8 u189 q211 6 2 nb190
  · exact MT s6 sp6 u121 q212 6 2 nb122
  · exact MT s8 sp8 u199 q213 6 2 nb200
  · exact MT s10 sp10 u189 q214 6 2 nb190
  · exact MT s6 sp6 u121 q215 6 2 nb122
  · exact MT s7 sp7 u127 q216 7 1 nb128
  · exact ns227
  · exact MT s8 sp8 u203 q228 6 2 nb204
  · exact MT s10 sp10 u195 q229 6 2 nb196
  · exact MT s5 sp5 u121 q230 6 2 nb122
  · exact MT s13 sp13 u121 q231 6 2 nb122
  · exact MT s10 sp10 u189 q232 6 2 nb190
  · exact ns241
private def x52 : ℕ := (mkW 208925086487939147 4785925043263680)
private def x53 : ℕ := (mkW 288681933984192016 16892759336057856)
private def x54 : ℕ := (mkW 288681933984192016 432943804857975576)
private def x55 : ℕ := (mkW 655314484134715812 117114481905131526)
private def x56 : ℕ := (mkW 655314484134715812 577516416617939936)
private def u243 : List ℕ := [x52,x53,x54,x55,x56]
private abbrev ok245 := fun w => !minorOK 7 w
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def c246 : CW ((((u243.sublists).drop 0).take 16).all ok245) := mchain c239 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def c247 : CW (((u243.sublists).drop 16).all ok245) := mchain c246 (by decide +kernel)
private theorem p248 : ((u243.sublists).drop 0).all ok245 = true := all_next _ _ 0 16 c246.2 c247.2
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem nb244 : ¬build bopP uopP M60 7 u243.toFinset := minor_impossible 7 u243 (by decide +kernel) (by simpa using p248)
private def x57 : ℕ := (mkW 208925086487939147 558512328652849183)
private def x58 : ℕ := (mkW 288681933984192016 611592214951885857)
private def u249 : List ℕ := [x52,x57,x54,x58,x55]
private def b251 : List Packed := [((1, 6, 60, 62), (mkW 5 66), 66),((13, 8, 64, 62), (mkW 20 8448), 8448),((3, 11, 60, 64), (mkW 17 2056), 2056)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem v252 : b251.all (fun f => validQuad f.1) = true := by decide +kernel
private abbrev ok253 := fun w => !cutMinorOK b251 7 w
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def c254 : CW ((((u249.sublists).drop 0).take 16).all ok253) := mchain c247 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def c255 : CW (((u249.sublists).drop 16).all ok253) := mchain c254 (by decide +kernel)
private theorem p256 : ((u249.sublists).drop 0).all ok253 = true := all_next _ _ 0 16 c254.2 c255.2
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem nb250 : ¬build bopP uopP M60 7 u249.toFinset := cut_minor_impossible b251 v252 7 u249 (by decide +kernel) (by simpa using p256)
private def x59 : ℕ := (mkW 2536920144479056 1136912346867244993)
private def u257 : List ℕ := [x59,x36,x37,x39]
private abbrev ok259 := fun w => !minorOK 7 w
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def c260 : CW (((u257.sublists).drop 0).all ok259) := mchain c255 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem nb258 : ¬build bopP uopP M60 7 u257.toFinset := minor_impossible 7 u257 (by decide +kernel) (by simpa using c260.2)
private def u261 : List ℕ := [x52,x57,x54,x58,x56]
private def b263 : List Packed := [((6, 1, 60, 62), (mkW 5 66), 66),((10, 8, 64, 62), (mkW 20 1280), 1280),((3, 11, 64, 60), (mkW 17 2056), 2056),((5, 8, 64, 62), (mkW 20 288), 288)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem v264 : b263.all (fun f => validQuad f.1) = true := by decide +kernel
private abbrev ok265 := fun w => !cutMinorOK b263 7 w
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def c266 : CW ((((u261.sublists).drop 0).take 16).all ok265) := mchain c260 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def c267 : CW (((u261.sublists).drop 16).all ok265) := mchain c266 (by decide +kernel)
private theorem p268 : ((u261.sublists).drop 0).all ok265 = true := all_next _ _ 0 16 c266.2 c267.2
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem nb262 : ¬build bopP uopP M60 7 u261.toFinset := cut_minor_impossible b263 v264 7 u261 (by decide +kernel) (by simpa using p268)
private def x60 : ℕ := (mkW 45599019510272673 43206409178607617)
private def x61 : ℕ := (mkW 144327669843624196 1118612893512991135)
private def u269 : List ℕ := [x29,x60,x30,x61,x33]
private def b271 : List Packed := [((12, 9, 60, 63), (mkW 9 4608), 4608),((18, 9, 60, 64), (mkW 17 262656), 262656),((5, 12, 61, 60), (mkW 3 4128), 4128),((21, 2, 61, 62), (mkW 6 2097156), 2097156)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem v272 : b271.all (fun f => validQuad f.1) = true := by decide +kernel
private abbrev ok273 := fun w => !cutMinorOK b271 8 w
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def c274 : CW ((((u269.sublists).drop 0).take 16).all ok273) := mchain c267 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def c275 : CW (((u269.sublists).drop 16).all ok273) := mchain c274 (by decide +kernel)
private theorem p276 : ((u269.sublists).drop 0).all ok273 = true := all_next _ _ 0 16 c274.2 c275.2
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem nb270 : ¬build bopP uopP M60 8 u269.toFinset := cut_minor_impossible b271 v272 8 u269 (by decide +kernel) (by simpa using p276)
private def x62 : ℕ := (mkW 74349122318016578 1143918703396520063)
private def u277 : List ℕ := [x29,x60,x62,x31,x32,x33]
private def b279 : List Packed := [((18, 9, 60, 64), (mkW 17 262656), 262656),((9, 12, 60, 63), (mkW 9 4608), 4608),((7, 18, 60, 62), (mkW 5 262272), 262272),((1, 15, 61, 62), (mkW 6 32770), 32770)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem v280 : b279.all (fun f => validQuad f.1) = true := by decide +kernel
private abbrev ok281 := fun w => !cutMinorOK b279 8 w
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def c282 : CW ((((u277.sublists).drop 0).take 16).all ok281) := mchain c275 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def c283 : CW ((((u277.sublists).drop 16).take 16).all ok281) := mchain c282 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def c284 : CW ((((u277.sublists).drop 32).take 16).all ok281) := mchain c283 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def c285 : CW (((u277.sublists).drop 48).all ok281) := mchain c284 (by decide +kernel)
private theorem p286 : ((u277.sublists).drop 32).all ok281 = true := all_next _ _ 32 16 c284.2 c285.2
private theorem p287 : ((u277.sublists).drop 16).all ok281 = true := all_next _ _ 16 16 c283.2 p286
private theorem p288 : ((u277.sublists).drop 0).all ok281 = true := all_next _ _ 0 16 c282.2 p287
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem nb278 : ¬build bopP uopP M60 8 u277.toFinset := cut_minor_impossible b279 v280 8 u277 (by decide +kernel) (by simpa using p288)
private def u289 : List ℕ := [x52,x57,x54,x58]
private abbrev ok291 := fun w => !minorOK 7 w
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def c292 : CW (((u289.sublists).drop 0).all ok291) := mchain c285 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem nb290 : ¬build bopP uopP M60 7 u289.toFinset := minor_impossible 7 u289 (by decide +kernel) (by simpa using c292.2)
private def x63 : ℕ := (mkW 9860626444265732 1008806316564035584)
private def x64 : ℕ := (mkW 47570448960137228 272680762802190)
private def x65 : ℕ := (mkW 115060660974519368 66572386304)
private def x66 : ℕ := (mkW 144115188076155027 60334313472)
private def x67 : ℕ := (mkW 144115188076155027 144115119356381183)
private def x68 : ℕ := (mkW 378392823218585696 8725724307398768)
private def x69 : ℕ := (mkW 582843044351969024 135107988821116800)
private def x70 : ℕ := (mkW 883885029111906848 1008815052461688833)
private def u293 : List ℕ := [x63,x64,x65,x66,x67,x68,x69,x70]
private def q295 : List ℕ := [x63,x64,x65,x66,x67,x68,x69]
private def s14 : List ℕ := rep60 [14,15,15,16,16,0,4,4,1,1,11,13,13,12,12,14,14,15,16,0,0,4,1,11,11,13,12] ++ rep60 [65,65,60,65,62,60,65,60,60,62,62,65,62,60,62,60,62,62,60,65,62,62,65,65,60,60,65]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp14 : checkSel s14 = true := by decide +kernel
private def q296 : List ℕ := [x63,x64,x65,x68,x69,x70]
private def s15 : List ℕ := rep60 [1,1,7,7,7,15,15,16,16,12,12,12,1,1,7,15,15,16,16,12] ++ rep60 [60,62,60,69,68,60,69,69,62,60,62,68,69,68,62,62,68,60,68,69]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp15 : checkSel s15 = true := by decide +kernel
private def q297 : List ℕ := [x63,x65,x66,x68,x69,x70]
private def s16 : List ℕ := rep60 [1,1,4,4,12,12,13,13,15,15,16,16,1,4,12,13,15,16] ++ rep60 [60,62,60,65,60,62,62,65,60,65,62,65,65,62,65,60,62,60]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp16 : checkSel s16 = true := by decide +kernel
private def q298 : List ℕ := [x63,x64,x65,x66,x68,x69,x70]
private def s17 : List ℕ := rep60 [11,12,12,13,13,0,1,1,4,4,14,16,16,15,15,11,11,12,13,0,0,1,4,14,14,16,15] ++ rep60 [62,62,60,62,65,60,62,60,60,65,65,62,65,60,65,60,65,65,60,62,65,65,62,62,60,60,62]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp17 : checkSel s17 = true := by decide +kernel
private def q299 : List ℕ := [x63,x64,x67,x68,x69,x70]
private def s18 : List ℕ := rep60 [0,1,1,4,4,4,14,15,15,16,16,17,17,18,18,18,0,0,0,1,1,4,14,14,14,15,15,16,16,17,17,18] ++ rep60 [60,60,63,60,65,66,65,60,65,65,63,63,66,60,63,66,65,63,66,65,66,63,60,63,66,63,66,60,66,60,65,65]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp18 : checkSel s18 = true := by decide +kernel
private def q300 : List ℕ := [x64,x65,x67,x68,x69,x70]
private def s19 : List ℕ := rep60 [12,12,13,13,1,1,4,4,16,16,15,15,12,13,1,4,16,15] ++ rep60 [62,60,62,65,62,60,60,65,62,65,60,65,65,60,65,62,60,62]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp19 : checkSel s19 = true := by decide +kernel
private def q301 : List ℕ := [x63,x64,x65,x67,x68,x69,x70]
private def q302 : List ℕ := [x63,x66,x67,x68,x69,x70]
private def s20 : List ℕ := [0,11,14,17,17,12,12,15,15,18,18,18,1,1,1,16,16,16,4,4,4,13,13,13,0,0,0,0,11,11,11,11,14,14,14,14,17,17,17,12,12,12,15,15,15,18,18,1,1,16,16,4,4,13,13,0,11,14,17,17,60,62,65,63,66,60,62,60,65,60,63,66,60,62,63,62,63,65,60,65,66,62,65,66,62,63,65,66,60,63,65,66,60,62,63,66,60,62,65,63,65,66,62,63,66,62,65,65,66,60,66,62,63,60,63,60,62,65,63,66]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp20 : checkSel s20 = true := by decide +kernel
private def q303 : List ℕ := [x63,x64,x66,x67,x68,x69,x70]
private def s21 : List ℕ := [0,14,11,17,17,15,15,12,12,18,18,18,4,4,4,13,13,13,1,1,1,16,16,16,0,0,0,0,14,14,14,14,11,11,11,11,17,17,17,15,15,15,12,12,12,18,18,4,4,13,13,1,1,16,16,0,14,11,17,17,60,65,62,66,63,60,65,60,62,60,66,63,60,65,66,65,66,62,60,62,63,65,62,63,65,66,62,63,60,66,62,63,60,65,66,63,60,65,62,66,62,63,65,66,63,65,62,62,63,60,63,65,66,60,66,60,65,62,66,63]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp21 : checkSel s21 = true := by decide +kernel
private def q304 : List ℕ := [x65,x66,x67,x68,x69,x70]
private def s22 : List ℕ := rep60 [0,1,1,4,4,11,12,12,13,13,14,15,15,16,16,0,0,1,4,11,11,12,13,14,14,15,16] ++ rep60 [60,60,62,60,65,62,60,62,62,65,65,60,65,62,65,62,65,65,62,60,65,65,60,60,62,62,60]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp22 : checkSel s22 = true := by decide +kernel
private def q305 : List ℕ := [x63,x65,x66,x67,x68,x69,x70]
private def q306 : List ℕ := [x64,x65,x66,x67,x68,x69,x70]
private def q307 : List ℕ := [x63,x64,x65,x66,x67,x68,x69,x70]
private def b308 : List Packed := [((18, 7, 60, 70), (mkW 1025 262272), 262272),((18, 1, 60, 63), (mkW 9 262146), 262146),((17, 14, 69, 65), (mkW 544 147456), 147456),((7, 12, 60, 68), (mkW 257 4224), 4224)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem v309 : b308.all (fun f => validQuad f.1) = true := by decide +kernel
private abbrev g310 := kidsL 8 q307
private abbrev o311 := fun w => !cut b308 8 w
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def c312 : CW ((((g310).drop 0).take 24).all o311) := mchain c292 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def c313 : CW ((((g310).drop 24).take 24).all o311) := mchain c312 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def c314 : CW (((g310).drop 48).all o311) := mchain c313 (by decide +kernel)
private theorem p315 : ((g310).drop 24).all o311 = true := all_next _ _ 24 24 c313.2 c314.2
private theorem p316 : ((g310).drop 0).all o311 = true := all_next _ _ 0 24 c312.2 p315
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem ns317 : ¬live bopP uopP M60 9 q307.toFinset := by
  intro h
  have yes := cut_complete b308 v309 9 q307 (by decide +kernel) h
  have no := Four.children_no b308 7 q307 (by decide +kernel) (by simpa using p316)
  simp [yes] at no
private def d318 : List (List ℕ) := [q295,q296,q297,q298,q299,q300,q301,q302,q303,q304,q305,q306,q307]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem nb294 : ¬build bopP uopP M60 9 u293.toFinset := by
  apply build_cases 9 u293 (by decide +kernel) d318 (by decide +kernel)
  intro l hl
  simp only [d318, List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact MT s14 sp14 u243 q295 7 2 nb244
  · exact MT s15 sp15 u1 q296 7 2 nb2
  · exact MT s16 sp16 u7 q297 7 2 nb8
  · exact MT s17 sp17 u249 q298 7 2 nb250
  · exact MT s18 sp18 u257 q299 7 2 nb258
  · exact MT s19 sp19 u7 q300 7 2 nb8
  · exact MT s17 sp17 u261 q301 7 2 nb262
  · exact MT s20 sp20 u269 q302 8 1 nb270
  · exact MT s21 sp21 u277 q303 8 1 nb278
  · exact MT s22 sp22 u289 q304 7 2 nb290
  · exact MT s22 sp22 u261 q305 7 2 nb262
  · exact MT s22 sp22 u249 q306 7 2 nb250
  · exact ns317
private def x71 : ℕ := (mkW 636637630836561354 554474347070730723)
private def u319 : List ℕ := [x1,x71,x3]
private abbrev ok321 := fun w => !minorOK 6 w
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def c322 : CW (((u319.sublists).drop 0).all ok321) := mchain c314 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem nb320 : ¬build bopP uopP M60 6 u319.toFinset := minor_impossible 6 u319 (by decide +kernel) (by simpa using c322.2)
private def u323 : List ℕ := [x41,x1,x71,x3]
private abbrev ok325 := fun w => !minorOK 6 w
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def c326 : CW (((u323.sublists).drop 0).all ok325) := mchain c322 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem nb324 : ¬build bopP uopP M60 6 u323.toFinset := minor_impossible 6 u323 (by decide +kernel) (by simpa using c326.2)
private def x72 : ℕ := (mkW 192334634555232084 1141671053057591238)
private def u327 : List ℕ := [x72,x37,x38,x40]
private abbrev ok329 := fun w => !minorOK 7 w
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def c330 : CW (((u327.sublists).drop 0).all ok329) := mchain c326 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem nb328 : ¬build bopP uopP M60 7 u327.toFinset := minor_impossible 7 u327 (by decide +kernel) (by simpa using c330.2)
private def x73 : ℕ := (mkW 331318660610213015 252466011425521791)
private def u331 : List ℕ := [x20,x21,x48,x73,x24,x25,x26]
private def q333 : List ℕ := [x20,x21,x48,x73,x24]
private def q334 : List ℕ := [x20,x48,x73,x24,x25]
private def s23 : List ℕ := rep60 [21,21,24,24,24,4,4,0,0,10,10,10,21,21,24,4,4,0,0,10] ++ rep60 [66,61,66,60,68,66,60,60,61,66,61,68,60,68,61,61,68,66,68,60]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp23 : checkSel s23 = true := by decide +kernel
private def q335 : List ℕ := [x20,x21,x48,x73,x24,x25]
private def q336 : List ℕ := [x21,x48,x73,x24,x26]
private def s24 : List ℕ := rep60 [19,14,14,16,16,16,2,4,4,0,0,7,7,10,10,10,19,19,19,14,14,16,2,2,2,4,4,0,0,7,7,10] ++ rep60 [65,65,61,65,60,68,60,65,60,60,61,61,68,65,61,68,60,61,68,60,68,61,65,61,68,61,68,65,68,65,60,60]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp24 : checkSel s24 = true := by decide +kernel
private def q337 : List ℕ := [x20,x21,x48,x73,x24,x26]
private def q338 : List ℕ := [x20,x21,x48,x24,x25,x26]
private def q339 : List ℕ := [x48,x73,x24,x25,x26]
private def q340 : List ℕ := [x20,x48,x73,x24,x25,x26]
private def q341 : List ℕ := [x21,x48,x73,x24,x25,x26]
private def q342 : List ℕ := [x20,x21,x48,x73,x24,x25,x26]
private def b343 : List Packed := [((4, 16, 65, 60), (mkW 33 65552), 65552),((4, 24, 66, 60), (mkW 65 16777232), 16777232),((24, 0, 60, 63), (mkW 9 16777217), 16777217)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem v344 : b343.all (fun f => validQuad f.1) = true := by decide +kernel
private abbrev g345 := kidsL 7 q342
private abbrev o346 := fun w => !cut b343 7 w
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def c347 : CW ((((g345).drop 0).take 24).all o346) := mchain c330 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def c348 : CW (((g345).drop 24).all o346) := mchain c347 (by decide +kernel)
private theorem p349 : ((g345).drop 0).all o346 = true := all_next _ _ 0 24 c347.2 c348.2
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem ns350 : ¬live bopP uopP M60 8 q342.toFinset := by
  intro h
  have yes := cut_complete b343 v344 8 q342 (by decide +kernel) h
  have no := Four.children_no b343 6 q342 (by decide +kernel) (by simpa using p349)
  simp [yes] at no
private def d351 : List (List ℕ) := [q333,q334,q335,q336,q337,q338,q339,q340,q341,q342]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem nb332 : ¬build bopP uopP M60 8 u331.toFinset := by
  apply build_cases 8 u331 (by decide +kernel) d351 (by decide +kernel)
  intro l hl
  simp only [d351, List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact MT s8 sp8 u319 q333 6 2 nb320
  · exact MT s23 sp23 u319 q334 6 2 nb320
  · exact MT s8 sp8 u323 q335 6 2 nb324
  · exact MT s24 sp24 u327 q336 7 1 nb328
  · exact MT s9 sp9 u323 q337 6 2 nb324
  · exact MT s8 sp8 u199 q338 6 2 nb200
  · exact MT s10 sp10 u319 q339 6 2 nb320
  · exact MT s12 sp12 u323 q340 6 2 nb324
  · exact MT s10 sp10 u323 q341 6 2 nb324
  · exact ns350
private def x74 : ℕ := (mkW 1008202546632588762 1121362192257486816)
private def u352 : List ℕ := [x0,x2,x3,x74]
private abbrev ok354 := fun w => !minorOK 6 w
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def c355 : CW (((u352.sublists).drop 0).all ok354) := mchain c348 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem nb353 : ¬build bopP uopP M60 6 u352.toFinset := minor_impossible 6 u352 (by decide +kernel) (by simpa using c355.2)
private def u356 : List ℕ := [x0,x41,x2,x3,x74]
private abbrev ok358 := fun w => !minorOK 6 w
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def c359 : CW ((((u356.sublists).drop 0).take 16).all ok358) := mchain c355 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def c360 : CW (((u356.sublists).drop 16).all ok358) := mchain c359 (by decide +kernel)
private theorem p361 : ((u356.sublists).drop 0).all ok358 = true := all_next _ _ 0 16 c359.2 c360.2
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem nb357 : ¬build bopP uopP M60 6 u356.toFinset := minor_impossible 6 u356 (by decide +kernel) (by simpa using p361)
private def x75 : ℕ := (mkW 412418784605982103 17591917625343)
private def u362 : List ℕ := [x20,x21,x22,x48,x23,x75,x25,x26]
private def q364 : List ℕ := [x20,x21,x22,x48,x23,x75]
private def q365 : List ℕ := [x20,x21,x22,x48,x23,x25]
private def q366 : List ℕ := [x20,x22,x48,x23,x75,x25]
private def q367 : List ℕ := [x20,x21,x22,x48,x23,x75,x25]
private def q368 : List ℕ := [x20,x21,x22,x48,x75,x26]
private def q369 : List ℕ := [x20,x21,x22,x23,x75,x26]
private def q370 : List ℕ := [x21,x22,x48,x23,x75,x26]
private def q371 : List ℕ := [x20,x21,x22,x48,x23,x75,x26]
private def b372 : List Packed := [((14, 10, 65, 61), (mkW 34 17408), 17408),((14, 0, 66, 61), (mkW 66 16385), 16385),((7, 0, 60, 61), (mkW 3 129), 129),((4, 16, 60, 66), (mkW 65 65552), 65552)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem v373 : b372.all (fun f => validQuad f.1) = true := by decide +kernel
private abbrev g374 := kidsL 7 q371
private abbrev o375 := fun w => !cut b372 7 w
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def c376 : CW (((g374).drop 0).all o375) := mchain c360 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem ns377 : ¬live bopP uopP M60 8 q371.toFinset := by
  intro h
  have yes := cut_complete b372 v373 8 q371 (by decide +kernel) h
  have no := Four.children_no b372 6 q371 (by decide +kernel) (by simpa using c376.2)
  simp [yes] at no
private def q378 : List ℕ := [x20,x21,x22,x48,x25,x26]
private def q379 : List ℕ := [x20,x21,x22,x23,x25,x26]
private def q380 : List ℕ := [x21,x22,x48,x23,x25,x26]
private def q381 : List ℕ := [x20,x21,x22,x48,x23,x25,x26]
private def q382 : List ℕ := [x20,x22,x48,x75,x25,x26]
private def q383 : List ℕ := [x20,x21,x22,x48,x75,x25,x26]
private def q384 : List ℕ := [x20,x22,x23,x75,x25,x26]
private def q385 : List ℕ := [x20,x21,x22,x23,x75,x25,x26]
private def q386 : List ℕ := [x22,x48,x23,x75,x25,x26]
private def q387 : List ℕ := [x20,x22,x48,x23,x75,x25,x26]
private def b388 : List Packed := [((7, 21, 61, 63), (mkW 10 2097280), 2097280),((4, 16, 60, 65), (mkW 33 65552), 65552),((10, 21, 66, 61), (mkW 66 2098176), 2098176),((21, 0, 61, 65), (mkW 34 2097153), 2097153)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem v389 : b388.all (fun f => validQuad f.1) = true := by decide +kernel
private abbrev g390 := kidsL 7 q387
private abbrev o391 := fun w => !cut b388 7 w
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def c392 : CW (((g390).drop 0).all o391) := mchain c376 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem ns393 : ¬live bopP uopP M60 8 q387.toFinset := by
  intro h
  have yes := cut_complete b388 v389 8 q387 (by decide +kernel) h
  have no := Four.children_no b388 6 q387 (by decide +kernel) (by simpa using c392.2)
  simp [yes] at no
private def q394 : List ℕ := [x21,x22,x48,x23,x75,x25,x26]
private def q395 : List ℕ := [x20,x21,x22,x48,x23,x75,x25,x26]
private def b396 : List Packed := [((10, 0, 61, 60), (mkW 3 1025), 1025),((0, 7, 61, 60), (mkW 3 129), 129)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem v397 : b396.all (fun f => validQuad f.1) = true := by decide +kernel
private abbrev g398 := kidsL 7 q395
private abbrev o399 := fun w => !cut b396 7 w
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def c400 : CW ((((g398).drop 0).take 24).all o399) := mchain c392 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def c401 : CW (((g398).drop 24).all o399) := mchain c400 (by decide +kernel)
private theorem p402 : ((g398).drop 0).all o399 = true := all_next _ _ 0 24 c400.2 c401.2
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem ns403 : ¬live bopP uopP M60 8 q395.toFinset := by
  intro h
  have yes := cut_complete b396 v397 8 q395 (by decide +kernel) h
  have no := Four.children_no b396 6 q395 (by decide +kernel) (by simpa using p402)
  simp [yes] at no
private def d404 : List (List ℕ) := [q364,q365,q366,q367,q368,q369,q370,q371,q378,q379,q380,q381,q382,q383,q384,q385,q386,q387,q394,q395]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem nb363 : ¬build bopP uopP M60 8 u362.toFinset := by
  apply build_cases 8 u362 (by decide +kernel) d404 (by decide +kernel)
  intro l hl
  simp only [d404, List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact MT s8 sp8 u352 q364 6 2 nb353
  · exact MT s8 sp8 u121 q365 6 2 nb122
  · exact MT s23 sp23 u352 q366 6 2 nb353
  · exact MT s8 sp8 u356 q367 6 2 nb357
  · exact MT s6 sp6 u121 q368 6 2 nb122
  · exact MT s4 sp4 u121 q369 6 2 nb122
  · exact MT s6 sp6 u199 q370 6 2 nb200
  · exact ns377
  · exact MT s6 sp6 u121 q378 6 2 nb122
  · exact MT s4 sp4 u121 q379 6 2 nb122
  · exact MT s10 sp10 u121 q380 6 2 nb122
  · exact MT s11 sp11 u121 q381 6 2 nb122
  · exact MT s6 sp6 u121 q382 6 2 nb122
  · exact MT s6 sp6 u121 q383 6 2 nb122
  · exact MT s4 sp4 u121 q384 6 2 nb122
  · exact MT s4 sp4 u121 q385 6 2 nb122
  · exact MT s10 sp10 u352 q386 6 2 nb353
  · exact ns393
  · exact MT s10 sp10 u356 q394 6 2 nb357
  · exact ns403
private def u405 : List ℕ := [x35,x36,x37,x39,x40]
private def b407 : List Packed := [((11, 3, 65, 60), (mkW 33 2056), 2056),((11, 1, 62, 60), (mkW 5 2050), 2050),((11, 9, 62, 64), (mkW 20 2560), 2560),((3, 13, 65, 60), (mkW 33 8200), 8200)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem v408 : b407.all (fun f => validQuad f.1) = true := by decide +kernel
private abbrev ok409 := fun w => !cutMinorOK b407 7 w
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def c410 : CW ((((u405.sublists).drop 0).take 16).all ok409) := mchain c401 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def c411 : CW (((u405.sublists).drop 16).all ok409) := mchain c410 (by decide +kernel)
private theorem p412 : ((u405.sublists).drop 0).all ok409 = true := all_next _ _ 0 16 c410.2 c411.2
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem nb406 : ¬build bopP uopP M60 7 u405.toFinset := cut_minor_impossible b407 v408 7 u405 (by decide +kernel) (by simpa using p412)
private def u413 : List ℕ := [x0,x1,x3,x74]
private abbrev ok415 := fun w => !minorOK 6 w
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def c416 : CW (((u413.sublists).drop 0).all ok415) := mchain c411 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem nb414 : ¬build bopP uopP M60 6 u413.toFinset := minor_impossible 6 u413 (by decide +kernel) (by simpa using c416.2)
private def u417 : List ℕ := [x0,x41,x1,x3,x74]
private abbrev ok419 := fun w => !minorOK 6 w
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def c420 : CW ((((u417.sublists).drop 0).take 16).all ok419) := mchain c416 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def c421 : CW (((u417.sublists).drop 16).all ok419) := mchain c420 (by decide +kernel)
private theorem p422 : ((u417.sublists).drop 0).all ok419 = true := all_next _ _ 0 16 c420.2 c421.2
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem nb418 : ¬build bopP uopP M60 6 u417.toFinset := minor_impossible 6 u417 (by decide +kernel) (by simpa using p422)
private def x76 : ℕ := (mkW 740502720000864872 33794585097945084)
private def u423 : List ℕ := [x21,x22,x48,x23,x24,x25,x26,x76]
private def q425 : List ℕ := [x21,x22,x48,x23,x24,x26]
private def q426 : List ℕ := [x21,x22,x48,x23,x25,x26]
private def q427 : List ℕ := [x21,x48,x23,x24,x25,x26]
private def q428 : List ℕ := [x22,x48,x23,x24,x25,x26]
private def q429 : List ℕ := [x21,x22,x48,x23,x24,x25,x26]
private def q430 : List ℕ := [x21,x22,x48,x24,x26,x76]
private def b431 : List Packed := [((16, 10, 65, 68), (mkW 288 66560), 66560),((7, 21, 63, 61), (mkW 10 2097280), 2097280),((16, 4, 65, 60), (mkW 33 65552), 65552),((21, 4, 66, 60), (mkW 65 2097168), 2097168)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem v432 : b431.all (fun f => validQuad f.1) = true := by decide +kernel
private abbrev g433 := kidsL 7 q430
private abbrev o434 := fun w => !cut b431 7 w
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def c435 : CW ((((g433).drop 0).take 24).all o434) := mchain c421 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def c436 : CW (((g433).drop 24).all o434) := mchain c435 (by decide +kernel)
private theorem p437 : ((g433).drop 0).all o434 = true := all_next _ _ 0 24 c435.2 c436.2
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem ns438 : ¬live bopP uopP M60 8 q430.toFinset := by
  intro h
  have yes := cut_complete b431 v432 8 q430 (by decide +kernel) h
  have no := Four.children_no b431 6 q430 (by decide +kernel) (by simpa using p437)
  simp [yes] at no
private def q439 : List ℕ := [x21,x22,x23,x24,x26,x76]
private def s25 : List ℕ := rep60 [19,2,2,7,7,7,14,21,21,0,0,16,16,24,24,24,19,19,19,2,2,7,14,14,14,21,21,0,0,16,16,24] ++ rep60 [63,63,60,63,61,68,61,63,61,61,60,60,68,63,60,68,61,60,68,61,68,60,63,60,68,60,68,63,68,63,61,61]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp25 : checkSel s25 = true := by decide +kernel
private def q440 : List ℕ := [x21,x22,x48,x23,x24,x26,x76]
private def b441 : List Packed := [((10, 16, 65, 68), (mkW 288 66560), 66560),((10, 14, 61, 65), (mkW 34 17408), 17408)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem v442 : b441.all (fun f => validQuad f.1) = true := by decide +kernel
private abbrev g443 := kidsL 7 q440
private abbrev o444 := fun w => !cut b441 7 w
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def c445 : CW (((g443).drop 0).all o444) := mchain c436 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem ns446 : ¬live bopP uopP M60 8 q440.toFinset := by
  intro h
  have yes := cut_complete b441 v442 8 q440 (by decide +kernel) h
  have no := Four.children_no b441 6 q440 (by decide +kernel) (by simpa using c445.2)
  simp [yes] at no
private def q447 : List ℕ := [x21,x22,x48,x25,x26,x76]
private def q448 : List ℕ := [x21,x22,x23,x25,x26,x76]
private def s26 : List ℕ := rep60 [16,16,24,24,24,7,7,19,19,10,10,10,16,16,24,7,7,19,19,10] ++ rep60 [68,65,68,63,66,68,63,63,65,68,65,66,63,66,65,65,66,68,66,63]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp26 : checkSel s26 = true := by decide +kernel
private def q449 : List ℕ := [x21,x22,x48,x23,x25,x26,x76]
private def q450 : List ℕ := [x21,x48,x24,x25,x26,x76]
private def q451 : List ℕ := [x22,x48,x24,x25,x26,x76]
private def q452 : List ℕ := [x21,x22,x48,x24,x25,x26,x76]
private def b453 : List Packed := [((21, 7, 61, 63), (mkW 10 2097280), 2097280),((2, 21, 60, 63), (mkW 9 2097156), 2097156),((4, 21, 66, 60), (mkW 65 2097168), 2097168),((10, 16, 68, 65), (mkW 288 66560), 66560)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem v454 : b453.all (fun f => validQuad f.1) = true := by decide +kernel
private abbrev g455 := kidsL 7 q452
private abbrev o456 := fun w => !cut b453 7 w
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def c457 : CW (((g455).drop 0).all o456) := mchain c445 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem ns458 : ¬live bopP uopP M60 8 q452.toFinset := by
  intro h
  have yes := cut_complete b453 v454 8 q452 (by decide +kernel) h
  have no := Four.children_no b453 6 q452 (by decide +kernel) (by simpa using c457.2)
  simp [yes] at no
private def q459 : List ℕ := [x21,x23,x24,x25,x26,x76]
private def q460 : List ℕ := [x22,x23,x24,x25,x26,x76]
private def q461 : List ℕ := [x21,x22,x23,x24,x25,x26,x76]
private def b462 : List Packed := [((7, 24, 63, 68), (mkW 264 16777344), 16777344),((2, 24, 60, 63), (mkW 9 16777220), 16777220),((21, 10, 61, 66), (mkW 66 2098176), 2098176),((19, 24, 65, 63), (mkW 40 17301504), 17301504)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem v463 : b462.all (fun f => validQuad f.1) = true := by decide +kernel
private abbrev g464 := kidsL 7 q461
private abbrev o465 := fun w => !cut b462 7 w
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def c466 : CW (((g464).drop 0).all o465) := mchain c457 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem ns467 : ¬live bopP uopP M60 8 q461.toFinset := by
  intro h
  have yes := cut_complete b462 v463 8 q461 (by decide +kernel) h
  have no := Four.children_no b462 6 q461 (by decide +kernel) (by simpa using c466.2)
  simp [yes] at no
private def q468 : List ℕ := [x21,x48,x23,x24,x25,x26,x76]
private def q469 : List ℕ := [x22,x48,x23,x24,x25,x26,x76]
private def q470 : List ℕ := [x21,x22,x48,x23,x24,x25,x26,x76]
private def b471 : List Packed := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem v472 : b471.all (fun f => validQuad f.1) = true := by decide +kernel
private abbrev g473 := kidsL 7 q470
private abbrev o474 := fun w => !cut b471 7 w
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def c475 : CW (((g473).drop 0).all o474) := mchain c466 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem ns476 : ¬live bopP uopP M60 8 q470.toFinset := by
  intro h
  have yes := cut_complete b471 v472 8 q470 (by decide +kernel) h
  have no := Four.children_no b471 6 q470 (by decide +kernel) (by simpa using c475.2)
  simp [yes] at no
private def d477 : List (List ℕ) := [q425,q426,q427,q428,q429,q430,q439,q440,q447,q448,q449,q450,q451,q452,q459,q460,q461,q468,q469,q470]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem nb424 : ¬build bopP uopP M60 8 u423.toFinset := by
  apply build_cases 8 u423 (by decide +kernel) d477 (by decide +kernel)
  intro l hl
  simp only [d477, List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact MT s5 sp5 u199 q425 6 2 nb200
  · exact MT s10 sp10 u121 q426 6 2 nb122
  · exact MT s10 sp10 u121 q427 6 2 nb122
  · exact MT s10 sp10 u121 q428 6 2 nb122
  · exact MT s10 sp10 u121 q429 6 2 nb122
  · exact ns438
  · exact MT s25 sp25 u405 q439 7 1 nb406
  · exact ns446
  · exact MT s11 sp11 u413 q447 6 2 nb414
  · exact MT s26 sp26 u413 q448 6 2 nb414
  · exact MT s11 sp11 u417 q449 6 2 nb418
  · exact MT s10 sp10 u199 q450 6 2 nb200
  · exact MT s10 sp10 u189 q451 6 2 nb190
  · exact ns458
  · exact MT s13 sp13 u413 q459 6 2 nb414
  · exact MT s10 sp10 u151 q460 6 2 nb152
  · exact ns467
  · exact MT s13 sp13 u417 q468 6 2 nb418
  · exact MT s12 sp12 u121 q469 6 2 nb122
  · exact ns476
private def x77 : ℕ := (mkW 965274106178874101 1134911469917831295)
private def u478 : List ℕ := [x15,x16,x18,x19,x77]
private abbrev ok480 := fun w => !minorOK 7 w
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def c481 : CW ((((u478.sublists).drop 0).take 16).all ok480) := mchain c475 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def c482 : CW (((u478.sublists).drop 16).all ok480) := mchain c481 (by decide +kernel)
private theorem p483 : ((u478.sublists).drop 0).all ok480 = true := all_next _ _ 0 16 c481.2 c482.2
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem nb479 : ¬build bopP uopP M60 7 u478.toFinset := minor_impossible 7 u478 (by decide +kernel) (by simpa using p483)
private def x78 : ℕ := (mkW 295254858400016 1150669704825679872)
private def x79 : ℕ := (mkW 11840992957212678 1080863918919786503)
private def x80 : ℕ := (mkW 72198331526304841 69942133904233472)
private def x81 : ℕ := (mkW 150870888433297538 2247401768193024)
private def x82 : ℕ := (mkW 306287108616355888 2111328614221880)
private def x83 : ℕ := (mkW 834793403033278409 4397778076671)
private def x84 : ℕ := (mkW 929557029788844580 234897408)
private def u484 : List ℕ := [x78,x79,x80,x81,x82,x83,x84]
private def q486 : List ℕ := [x78,x79,x80,x81,x82,x84]
private def s27 : List ℕ := rep60 [0,0,6,6,6,12,12,13,13,10,10,10,0,0,6,12,12,13,13,10] ++ rep60 [60,61,60,68,67,60,68,68,61,60,61,67,68,67,61,61,67,60,67,68]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp27 : checkSel s27 = true := by decide +kernel
private def q487 : List ℕ := [x78,x79,x80,x81,x83,x84]
private def s28 : List ℕ := rep60 [3,3,0,0,6,6,6,12,12,12,13,13,13,10,10,10,11,11,11,3,3,3,0,0,0,6,6,12,12,13,13,10,10,11,11] ++ rep60 [60,64,60,61,60,68,67,60,64,68,64,68,61,60,61,67,64,61,67,68,61,67,64,68,67,64,61,61,67,60,67,64,68,60,68]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp28 : checkSel s28 = true := by decide +kernel
private def q488 : List ℕ := [x78,x80,x81,x82,x83,x84]
private def s29 : List ℕ := rep60 [0,0,3,3,6,6,6,10,10,10,11,11,11,12,12,12,13,13,13,0,0,0,3,3,3,6,6,10,10,11,11,12,12,13,13] ++ rep60 [60,61,60,64,60,67,68,60,61,67,61,67,64,60,64,68,61,64,68,67,64,68,61,67,68,61,64,64,68,60,68,61,67,60,67]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp29 : checkSel s29 = true := by decide +kernel
private def q489 : List ℕ := [x78,x79,x80,x81,x82,x83,x84]
private def b490 : List Packed := [((14, 6, 69, 60), (mkW 513 16448), 16448),((10, 6, 67, 60), (mkW 129 1088), 1088),((13, 6, 68, 62), (mkW 260 8256), 8256),((14, 0, 62, 60), (mkW 5 16385), 16385),((0, 10, 60, 61), (mkW 3 1025), 1025),((3, 12, 60, 64), (mkW 17 4104), 4104),((6, 11, 67, 65), (mkW 160 2112), 2112),((12, 6, 68, 60), (mkW 257 4160), 4160)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem v491 : b490.all (fun f => validQuad f.1) = true := by decide +kernel
private abbrev g492 := kidsL 7 q489
private abbrev o493 := fun w => !cut b490 7 w
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def c494 : CW ((((g492).drop 0).take 24).all o493) := mchain c482 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def c495 : CW (((g492).drop 24).all o493) := mchain c494 (by decide +kernel)
private theorem p496 : ((g492).drop 0).all o493 = true := all_next _ _ 0 24 c494.2 c495.2
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem ns497 : ¬live bopP uopP M60 8 q489.toFinset := by
  intro h
  have yes := cut_complete b490 v491 8 q489 (by decide +kernel) h
  have no := Four.children_no b490 6 q489 (by decide +kernel) (by simpa using p496)
  simp [yes] at no
private def d498 : List (List ℕ) := [q486,q487,q488,q489]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem nb485 : ¬build bopP uopP M60 8 u484.toFinset := by
  apply build_cases 8 u484 (by decide +kernel) d498 (by decide +kernel)
  intro l hl
  simp only [d498, List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl
  · exact MT s27 sp27 u151 q486 6 2 nb152
  · exact MT s28 sp28 u478 q487 7 1 nb479
  · exact MT s29 sp29 u478 q488 7 1 nb479
  · exact ns497
private def x85 : ℕ := (mkW 2465105134559492 1116892707854235648)
private def x86 : ℕ := (mkW 36028797020835842 1927392038912)
private def x87 : ℕ := (mkW 36028797020985491 36026597997283327)
private def x88 : ℕ := (mkW 145710728215529216 33776997206329216)
private def x89 : ℕ := (mkW 220971067835941408 34091417600)
private def x90 : ℕ := (mkW 300123020345810956 68199785758735)
private def x91 : ℕ := (mkW 671058959024521312 2181431304921200)
private def x92 : ℕ := (mkW 893456534615510233 1116894873063409664)
private def u499 : List ℕ := [x85,x86,x87,x88,x89,x90,x91,x92]
private def q501 : List ℕ := [x85,x87,x88,x89,x90,x91]
private def s30 : List ℕ := rep60 [11,11,14,14,17,17,17,0,0,0,16,16,16,4,4,4,13,13,13,11,11,11,14,14,14,17,17,0,0,16,16,4,4,13,13] ++ rep60 [60,62,60,65,60,63,66,60,62,63,62,63,65,60,65,66,62,65,66,63,65,66,62,63,66,62,65,65,66,60,66,62,63,60,63]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp30 : checkSel s30 = true := by decide +kernel
private def q502 : List ℕ := [x85,x86,x87,x88,x89,x90,x91]
private def s31 : List ℕ := rep60 [4,4,0,0,0,11,11,13,13,17,17,17,4,4,0,11,11,13,13,17] ++ rep60 [60,66,60,62,63,60,62,62,66,60,66,63,62,63,66,66,63,60,63,62]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp31 : checkSel s31 = true := by decide +kernel
private def q503 : List ℕ := [x85,x87,x88,x90,x91,x92]
private def s32 : List ℕ := rep60 [15,15,16,16,4,4,0,0,13,13,12,12,15,16,4,0,13,12] ++ rep60 [65,61,65,62,65,61,61,62,65,62,61,62,62,61,62,65,61,65]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp32 : checkSel s32 = true := by decide +kernel
private def q504 : List ℕ := [x85,x86,x87,x88,x90,x91,x92]
private def s33 : List ℕ := rep60 [14,14,11,11,17,17,17,4,4,4,13,13,13,0,0,0,16,16,16,14,14,14,11,11,11,17,17,4,4,13,13,0,0,16,16] ++ rep60 [60,65,60,62,60,66,63,60,65,66,65,66,62,60,62,63,65,62,63,66,62,63,65,66,63,65,62,62,63,60,63,65,66,60,66]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp33 : checkSel s33 = true := by decide +kernel
private def q505 : List ℕ := [x87,x88,x89,x90,x91,x92]
private def s34 : List ℕ := rep60 [12,12,13,13,0,0,4,4,16,16,15,15,12,13,0,4,16,15] ++ rep60 [62,61,62,65,62,61,61,65,62,65,61,65,65,61,65,62,61,62]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp34 : checkSel s34 = true := by decide +kernel
private def q506 : List ℕ := [x85,x87,x88,x89,x90,x91,x92]
private def s35 : List ℕ := rep60 [0,0,4,4,7,7,7,12,12,12,13,13,13,15,15,15,16,16,16,0,0,0,4,4,4,7,7,12,12,13,13,15,15,16,16] ++ rep60 [61,62,61,65,61,68,69,61,62,68,62,68,65,61,65,69,62,65,69,68,65,69,62,68,69,62,65,65,69,61,69,62,68,61,68]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp35 : checkSel s35 = true := by decide +kernel
private def q507 : List ℕ := [x86,x87,x88,x89,x90,x91,x92]
private def q508 : List ℕ := [x85,x86,x87,x88,x89,x90,x91,x92]
private def s36 : List ℕ := [11,11,11,14,14,14,17,17,17,17,0,16,4,13,7,0,0,16,16,16,4,4,13,13,13,7,7,7,11,11,11,11,11,14,14,14,14,14,17,17,17,17,0,0,0,0,0,16,16,16,16,4,4,4,4,4,13,13,13,13,60,62,68,60,65,69,60,63,66,70,60,62,60,62,60,62,63,63,65,69,65,66,65,66,68,68,69,70,63,65,66,69,70,62,63,66,68,70,62,65,68,69,65,66,68,69,70,60,66,68,70,62,63,68,69,70,60,63,69,70]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp36 : checkSel s36 = true := by decide +kernel
private def d509 : List (List ℕ) := [q501,q502,q503,q504,q505,q506,q507,q508]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem nb500 : ¬build bopP uopP M60 9 u499.toFinset := by
  apply build_cases 9 u499 (by decide +kernel) d509 (by decide +kernel)
  intro l hl
  simp only [d509, List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact MT s30 sp30 u29 q501 8 1 nb30
  · exact MT s31 sp31 u121 q502 6 3 nb122
  · exact MT s32 sp32 u7 q503 7 2 nb8
  · exact MT s33 sp33 u478 q504 7 2 nb479
  · exact MT s34 sp34 u7 q505 7 2 nb8
  · exact MT s35 sp35 u75 q506 8 1 nb76
  · exact MT s30 sp30 u478 q507 7 2 nb479
  · exact MT s36 sp36 u484 q508 8 1 nb485
private def u510 : List ℕ := [x15,x16,x18,x19,x28,x77]
private abbrev ok512 := fun w => !minorOK 7 w
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def c513 : CW ((((u510.sublists).drop 0).take 16).all ok512) := mchain c495 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def c514 : CW ((((u510.sublists).drop 16).take 16).all ok512) := mchain c513 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def c515 : CW ((((u510.sublists).drop 32).take 16).all ok512) := mchain c514 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def c516 : CW (((u510.sublists).drop 48).all ok512) := mchain c515 (by decide +kernel)
private theorem p517 : ((u510.sublists).drop 32).all ok512 = true := all_next _ _ 32 16 c515.2 c516.2
private theorem p518 : ((u510.sublists).drop 16).all ok512 = true := all_next _ _ 16 16 c514.2 p517
private theorem p519 : ((u510.sublists).drop 0).all ok512 = true := all_next _ _ 0 16 c513.2 p518
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem nb511 : ¬build bopP uopP M60 7 u510.toFinset := minor_impossible 7 u510 (by decide +kernel) (by simpa using p519)
private def x93 : ℕ := (mkW 1097468682287659773 31559312349360159)
private def u520 : List ℕ := [x0,x1,x2,x3,x93]
private abbrev ok522 := fun w => !minorOK 6 w
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def c523 : CW ((((u520.sublists).drop 0).take 16).all ok522) := mchain c516 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def c524 : CW (((u520.sublists).drop 16).all ok522) := mchain c523 (by decide +kernel)
private theorem p525 : ((u520.sublists).drop 0).all ok522 = true := all_next _ _ 0 16 c523.2 c524.2
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem nb521 : ¬build bopP uopP M60 6 u520.toFinset := minor_impossible 6 u520 (by decide +kernel) (by simpa using p525)
private def x94 : ℕ := (mkW 762595071506973568 4123168605120)
private def u526 : List ℕ := [x78,x79,x80,x81,x82,x94,x83,x84]
private def q528 : List ℕ := [x78,x79,x80,x81,x82,x84]
private def q529 : List ℕ := [x78,x79,x80,x81,x94,x84]
private def s37 : List ℕ := rep60 [3,3,0,0,12,12,13,13,10,10,11,11,3,0,12,13,10,11] ++ rep60 [60,64,60,61,60,64,64,61,60,61,64,61,61,64,61,60,64,60]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp37 : checkSel s37 = true := by decide +kernel
private def q530 : List ℕ := [x78,x79,x81,x82,x94,x84]
private def q531 : List ℕ := [x78,x80,x81,x82,x94,x84]
private def s38 : List ℕ := rep60 [0,0,3,3,10,10,11,11,12,12,13,13,0,3,10,11,12,13] ++ rep60 [60,61,60,64,60,61,61,64,60,64,61,64,64,61,64,60,61,60]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp38 : checkSel s38 = true := by decide +kernel
private def q532 : List ℕ := [x78,x79,x80,x81,x82,x94,x84]
private def s39 : List ℕ := rep60 [12,12,10,10,10,0,0,13,13,6,6,6,12,12,10,0,0,13,13,6] ++ rep60 [60,68,60,61,67,60,61,61,68,60,68,67,61,67,68,68,67,60,67,61]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp39 : checkSel s39 = true := by decide +kernel
private def q533 : List ℕ := [x78,x79,x80,x81,x83,x84]
private def q534 : List ℕ := [x78,x80,x81,x82,x83,x84]
private def q535 : List ℕ := [x78,x79,x80,x81,x82,x83,x84]
private def b536 : List Packed := [((6, 10, 60, 67), (mkW 129 1088), 1088),((6, 14, 69, 60), (mkW 513 16448), 16448),((6, 13, 62, 68), (mkW 260 8256), 8256),((6, 11, 64, 67), (mkW 144 2112), 2112)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem v537 : b536.all (fun f => validQuad f.1) = true := by decide +kernel
private abbrev g538 := kidsL 7 q535
private abbrev o539 := fun w => !cut b536 7 w
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def c540 : CW ((((g538).drop 0).take 24).all o539) := mchain c524 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def c541 : CW (((g538).drop 24).all o539) := mchain c540 (by decide +kernel)
private theorem p542 : ((g538).drop 0).all o539 = true := all_next _ _ 0 24 c540.2 c541.2
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem ns543 : ¬live bopP uopP M60 8 q535.toFinset := by
  intro h
  have yes := cut_complete b536 v537 8 q535 (by decide +kernel) h
  have no := Four.children_no b536 6 q535 (by decide +kernel) (by simpa using p542)
  simp [yes] at no
private def q544 : List ℕ := [x78,x79,x80,x81,x94,x83,x84]
private def q545 : List ℕ := [x78,x79,x81,x82,x94,x83,x84]
private def q546 : List ℕ := [x78,x80,x81,x82,x94,x83,x84]
private def q547 : List ℕ := [x78,x79,x80,x81,x82,x94,x83,x84]
private def b548 : List Packed := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem v549 : b548.all (fun f => validQuad f.1) = true := by decide +kernel
private abbrev g550 := kidsL 7 q547
private abbrev o551 := fun w => !cut b548 7 w
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def c552 : CW (((g550).drop 0).all o551) := mchain c541 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem ns553 : ¬live bopP uopP M60 8 q547.toFinset := by
  intro h
  have yes := cut_complete b548 v549 8 q547 (by decide +kernel) h
  have no := Four.children_no b548 6 q547 (by decide +kernel) (by simpa using c552.2)
  simp [yes] at no
private def d554 : List (List ℕ) := [q528,q529,q530,q531,q532,q533,q534,q535,q544,q545,q546,q547]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem nb527 : ¬build bopP uopP M60 8 u526.toFinset := by
  apply build_cases 8 u526 (by decide +kernel) d554 (by decide +kernel)
  intro l hl
  simp only [d554, List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact MT s27 sp27 u151 q528 6 2 nb152
  · exact MT s37 sp37 u7 q529 7 1 nb8
  · exact MT s27 sp27 u121 q530 6 2 nb122
  · exact MT s38 sp38 u7 q531 7 1 nb8
  · exact MT s39 sp39 u121 q532 6 2 nb122
  · exact MT s28 sp28 u478 q533 7 1 nb479
  · exact MT s29 sp29 u478 q534 7 1 nb479
  · exact ns543
  · exact MT s28 sp28 u510 q544 7 1 nb511
  · exact MT s27 sp27 u520 q545 6 2 nb521
  · exact MT s29 sp29 u510 q546 7 1 nb511
  · exact ns553
private def x95 : ℕ := (mkW 555873651601628196 128344076247889985)
private def u555 : List ℕ := [x35,x36,x37,x95,x40]
private def b557 : List Packed := [((1, 13, 60, 62), (mkW 5 8194), 8194),((3, 13, 60, 65), (mkW 33 8200), 8200),((3, 7, 60, 64), (mkW 17 136), 136),((6, 3, 65, 64), (mkW 48 72), 72)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem v558 : b557.all (fun f => validQuad f.1) = true := by decide +kernel
private abbrev ok559 := fun w => !cutMinorOK b557 7 w
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def c560 : CW ((((u555.sublists).drop 0).take 16).all ok559) := mchain c552 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def c561 : CW (((u555.sublists).drop 16).all ok559) := mchain c560 (by decide +kernel)
private theorem p562 : ((u555.sublists).drop 0).all ok559 = true := all_next _ _ 0 16 c560.2 c561.2
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem nb556 : ¬build bopP uopP M60 7 u555.toFinset := cut_minor_impossible b557 v558 7 u555 (by decide +kernel) (by simpa using p562)
private def u563 : List ℕ := [x36,x37,x95,x39]
private abbrev ok565 := fun w => !minorOK 7 w
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def c566 : CW (((u563.sublists).drop 0).all ok565) := mchain c561 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem nb564 : ¬build bopP uopP M60 7 u563.toFinset := minor_impossible 7 u563 (by decide +kernel) (by simpa using c566.2)
private def u567 : List ℕ := [x35,x36,x37,x95,x39]
private def b569 : List Packed := [((3, 7, 60, 64), (mkW 17 136), 136),((3, 11, 60, 65), (mkW 33 2056), 2056),((1, 11, 60, 62), (mkW 5 2050), 2050),((0, 1, 60, 62), (mkW 5 3), 3)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem v570 : b569.all (fun f => validQuad f.1) = true := by decide +kernel
private abbrev ok571 := fun w => !cutMinorOK b569 7 w
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def c572 : CW ((((u567.sublists).drop 0).take 16).all ok571) := mchain c566 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def c573 : CW (((u567.sublists).drop 16).all ok571) := mchain c572 (by decide +kernel)
private theorem p574 : ((u567.sublists).drop 0).all ok571 = true := all_next _ _ 0 16 c572.2 c573.2
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem nb568 : ¬build bopP uopP M60 7 u567.toFinset := cut_minor_impossible b569 v570 7 u567 (by decide +kernel) (by simpa using p574)
private def x96 : ℕ := (mkW 22664792608114050 4362877172416515)
private def x97 : ℕ := (mkW 132195976866015114 1094392079358889932)
private def x98 : ℕ := (mkW 288248335893008469 70931964730540095)
private def x99 : ℕ := (mkW 288248335893008469 216296753173917888)
private def x100 : ℕ := (mkW 842008376105724456 1108310942281728)
private def u575 : List ℕ := [x96,x97,x98,x99,x100]
private def b577 : List Packed := [((8, 15, 65, 61), (mkW 34 33024), 33024),((12, 4, 65, 60), (mkW 33 4112), 4112),((6, 0, 61, 60), (mkW 3 65), 65),((6, 8, 63, 61), (mkW 10 320), 320)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem v578 : b577.all (fun f => validQuad f.1) = true := by decide +kernel
private abbrev ok579 := fun w => !cutMinorOK b577 7 w
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def c580 : CW ((((u575.sublists).drop 0).take 16).all ok579) := mchain c573 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def c581 : CW (((u575.sublists).drop 16).all ok579) := mchain c580 (by decide +kernel)
private theorem p582 : ((u575.sublists).drop 0).all ok579 = true := all_next _ _ 0 16 c580.2 c581.2
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem nb576 : ¬build bopP uopP M60 7 u575.toFinset := cut_minor_impossible b577 v578 7 u575 (by decide +kernel) (by simpa using p582)
private def x101 : ℕ := (mkW 18594940649028098 17055415869443)
private def x102 : ℕ := (mkW 74310493666050056 865236898540160524)
private def x103 : ℕ := (mkW 153558324382531872 545461305344)
private def x104 : ℕ := (mkW 200045890876030498 882142580265492016)
private def x105 : ℕ := (mkW 288230376151859285 288229826395898367)
private def x106 : ℕ := (mkW 325420824524899413 121198755840)
private def x107 : ℕ := (mkW 590334743912907136 270215977671594432)
private def x108 : ℕ := (mkW 655347415050387592 4261470208)
private def u583 : List ℕ := [x101,x102,x103,x104,x105,x106,x107,x108]
private def q585 : List ℕ := [x101,x102,x103,x104,x105,x106]
private def s40 : List ℕ := rep60 [13,13,14,14,14,6,6,0,0,12,12,12,13,13,14,6,6,0,0,12] ++ rep60 [67,61,67,60,70,67,60,60,61,67,61,70,60,70,61,61,70,67,70,60]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp40 : checkSel s40 = true := by decide +kernel
private def q586 : List ℕ := [x101,x103,x104,x105,x106,x107]
private def s41 : List ℕ := rep60 [13,13,14,14,14,2,2,0,0,9,9,9,13,13,14,2,2,0,0,9] ++ rep60 [63,61,63,60,70,63,60,60,61,63,61,70,60,70,61,61,70,63,70,60]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp41 : checkSel s41 = true := by decide +kernel
private def q587 : List ℕ := [x101,x102,x103,x104,x105,x106,x107]
private def s42 : List ℕ := rep60 [15,13,13,14,14,14,4,2,2,0,0,11,11,9,9,9,15,15,15,13,13,14,4,4,4,2,2,0,0,11,11,9] ++ rep60 [63,63,61,63,60,70,60,63,60,60,61,61,70,63,61,70,60,61,70,60,70,61,63,61,70,61,70,63,70,63,60,60]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp42 : checkSel s42 = true := by decide +kernel
private def q588 : List ℕ := [x101,x102,x103,x104,x106,x108]
private def s43 : List ℕ := rep60 [15,13,13,14,14,14,4,6,6,0,0,11,11,12,12,12,15,15,15,13,13,14,4,4,4,6,6,0,0,11,11,12] ++ rep60 [67,67,61,67,60,70,60,67,60,60,61,61,70,67,61,70,60,61,70,60,70,61,67,61,70,61,70,67,70,67,60,60]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp43 : checkSel s43 = true := by decide +kernel
private def q589 : List ℕ := [x101,x102,x103,x104,x105,x106,x108]
private def q590 : List ℕ := [x101,x103,x104,x106,x107,x108]
private def s44 : List ℕ := rep60 [2,2,4,4,14,14,15,15,17,17,18,18,2,4,14,15,17,18] ++ rep60 [60,63,60,65,60,63,63,65,60,65,63,65,65,63,65,60,63,60]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp44 : checkSel s44 = true := by decide +kernel
private def q591 : List ℕ := [x101,x102,x103,x104,x106,x107,x108]
private def s45 : List ℕ := rep60 [18,18,9,9,2,2,15,15,11,11,4,4,14,14,14,17,17,17,18,18,9,9,2,2,15,15,11,11,4,4,14,17] ++ rep60 [63,65,63,70,63,60,63,65,65,70,65,60,63,70,60,65,70,60,70,60,65,60,65,70,70,60,63,60,63,70,65,63]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp45 : checkSel s45 = true := by decide +kernel
private def q592 : List ℕ := [x101,x102,x103,x105,x106,x107,x108]
private def s46 : List ℕ := rep60 [16,16,17,17,17,4,4,0,0,11,11,11,16,16,17,4,4,0,0,11] ++ rep60 [65,61,65,60,70,65,60,60,61,65,61,70,60,70,61,61,70,65,70,60]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp46 : checkSel s46 = true := by decide +kernel
private def q593 : List ℕ := [x101,x103,x104,x105,x106,x107,x108]
private def q594 : List ℕ := [x101,x102,x103,x104,x105,x106,x107,x108]
private def b595 : List Packed := [((11, 15, 65, 70), (mkW 1056 34816), 34816),((11, 15, 65, 61), (mkW 34 34816), 34816),((11, 18, 65, 60), (mkW 33 264192), 264192),((11, 9, 65, 70), (mkW 1056 2560), 2560)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem v596 : b595.all (fun f => validQuad f.1) = true := by decide +kernel
private abbrev g597 := kidsL 8 q594
private abbrev o598 := fun w => !cut b595 8 w
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def c599 : CW ((((g597).drop 0).take 24).all o598) := mchain c581 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def c600 : CW ((((g597).drop 24).take 24).all o598) := mchain c599 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def c601 : CW (((g597).drop 48).all o598) := mchain c600 (by decide +kernel)
private theorem p602 : ((g597).drop 24).all o598 = true := all_next _ _ 24 24 c600.2 c601.2
private theorem p603 : ((g597).drop 0).all o598 = true := all_next _ _ 0 24 c599.2 p602
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem ns604 : ¬live bopP uopP M60 9 q594.toFinset := by
  intro h
  have yes := cut_complete b595 v596 9 q594 (by decide +kernel) h
  have no := Four.children_no b595 7 q594 (by decide +kernel) (by simpa using p603)
  simp [yes] at no
private def d605 : List (List ℕ) := [q585,q586,q587,q588,q589,q590,q591,q592,q593,q594]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem nb584 : ¬build bopP uopP M60 9 u583.toFinset := by
  apply build_cases 9 u583 (by decide +kernel) d605 (by decide +kernel)
  intro l hl
  simp only [d605, List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact MT s40 sp40 u1 q585 7 2 nb2
  · exact MT s41 sp41 u1 q586 7 2 nb2
  · exact MT s42 sp42 u555 q587 7 2 nb556
  · exact MT s43 sp43 u563 q588 7 2 nb564
  · exact MT s43 sp43 u567 q589 7 2 nb568
  · exact MT s44 sp44 u7 q590 7 2 nb8
  · exact MT s45 sp45 u575 q591 7 2 nb576
  · exact MT s46 sp46 u121 q592 6 3 nb122
  · exact MT s42 sp42 u567 q593 7 2 nb568
  · exact ns604
private def x109 : ℕ := (mkW 412418784605982103 866678495974473600)
private def u606 : List ℕ := [x20,x21,x22,x23,x109,x25,x26]
private def q608 : List ℕ := [x20,x21,x22,x23,x25,x26]
private def q609 : List ℕ := [x20,x21,x109,x25,x26]
private def b610 : List Packed := [((24, 2, 63, 60), (mkW 9 16777220), 16777220),((24, 4, 66, 60), (mkW 65 16777232), 16777232),((7, 21, 63, 60), (mkW 9 2097280), 2097280),((10, 14, 65, 60), (mkW 33 17408), 17408)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem v611 : b610.all (fun f => validQuad f.1) = true := by decide +kernel
private abbrev g612 := kidsL 7 q609
private abbrev o613 := fun w => !cut b610 7 w
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def c614 : CW ((((g612).drop 0).take 24).all o613) := mchain c601 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def c615 : CW (((g612).drop 24).all o613) := mchain c614 (by decide +kernel)
private theorem p616 : ((g612).drop 0).all o613 = true := all_next _ _ 0 24 c614.2 c615.2
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem ns617 : ¬live bopP uopP M60 8 q609.toFinset := by
  intro h
  have yes := cut_complete b610 v611 8 q609 (by decide +kernel) h
  have no := Four.children_no b610 6 q609 (by decide +kernel) (by simpa using p616)
  simp [yes] at no
private def q618 : List ℕ := [x20,x21,x22,x109,x25,x26]
private def s47 : List ℕ := rep60 [7,7,7,10,10,10,10,16,16,14,14,19,19,24,24,24,21,21,21,7,7,10,16,16,16,14,14,14,19,19,19,24,24,21,21] ++ rep60 [68,61,63,68,61,65,66,68,65,61,65,65,63,68,63,66,61,63,66,65,66,63,61,63,66,68,63,66,68,61,66,61,65,68,65]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp47 : checkSel s47 = true := by decide +kernel
private def q619 : List ℕ := [x20,x21,x23,x109,x25,x26]
private def s48 : List ℕ := rep60 [16,16,16,24,24,24,24,7,7,2,2,19,19,10,10,10,4,4,4,16,16,24,7,7,7,2,2,2,19,19,19,10,10,4,4] ++ rep60 [68,60,65,68,60,63,66,68,63,60,63,63,65,68,65,66,60,65,66,63,66,65,60,65,66,68,65,66,68,60,66,60,63,68,63]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp48 : checkSel s48 = true := by decide +kernel
private def q620 : List ℕ := [x20,x21,x22,x23,x109,x25,x26]
private def b621 : List Packed := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem v622 : b621.all (fun f => validQuad f.1) = true := by decide +kernel
private abbrev g623 := kidsL 7 q620
private abbrev o624 := fun w => !cut b621 7 w
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def c625 : CW ((((g623).drop 0).take 24).all o624) := mchain c615 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def c626 : CW ((((g623).drop 24).take 24).all o624) := mchain c625 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def c627 : CW (((g623).drop 48).all o624) := mchain c626 (by decide +kernel)
private theorem p628 : ((g623).drop 24).all o624 = true := all_next _ _ 24 24 c626.2 c627.2
private theorem p629 : ((g623).drop 0).all o624 = true := all_next _ _ 0 24 c625.2 p628
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem ns630 : ¬live bopP uopP M60 8 q620.toFinset := by
  intro h
  have yes := cut_complete b621 v622 8 q620 (by decide +kernel) h
  have no := Four.children_no b621 6 q620 (by decide +kernel) (by simpa using p629)
  simp [yes] at no
private def d631 : List (List ℕ) := [q608,q609,q618,q619,q620]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem nb607 : ¬build bopP uopP M60 8 u606.toFinset := by
  apply build_cases 8 u606 (by decide +kernel) d631 (by decide +kernel)
  intro l hl
  simp only [d631, List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl
  · exact MT s4 sp4 u121 q608 6 2 nb122
  · exact ns617
  · exact MT s47 sp47 u127 q618 7 1 nb128
  · exact MT s48 sp48 u127 q619 7 1 nb128
  · exact ns630
private def u632 : List ℕ := [x35,x36,x37,x38,x95,x40]
private def b634 : List Packed := [((7, 3, 64, 60), (mkW 17 136), 136),((13, 1, 62, 60), (mkW 5 8194), 8194),((7, 11, 62, 60), (mkW 5 2176), 2176),((13, 3, 65, 60), (mkW 33 8200), 8200)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem v635 : b634.all (fun f => validQuad f.1) = true := by decide +kernel
private abbrev ok636 := fun w => !cutMinorOK b634 7 w
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def c637 : CW ((((u632.sublists).drop 0).take 16).all ok636) := mchain c627 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def c638 : CW ((((u632.sublists).drop 16).take 16).all ok636) := mchain c637 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def c639 : CW ((((u632.sublists).drop 32).take 16).all ok636) := mchain c638 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def c640 : CW (((u632.sublists).drop 48).all ok636) := mchain c639 (by decide +kernel)
private theorem p641 : ((u632.sublists).drop 32).all ok636 = true := all_next _ _ 32 16 c639.2 c640.2
private theorem p642 : ((u632.sublists).drop 16).all ok636 = true := all_next _ _ 16 16 c638.2 p641
private theorem p643 : ((u632.sublists).drop 0).all ok636 = true := all_next _ _ 0 16 c637.2 p642
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem nb633 : ¬build bopP uopP M60 7 u632.toFinset := cut_minor_impossible b634 v635 7 u632 (by decide +kernel) (by simpa using p643)
private def x110 : ℕ := (mkW 286191152799881 1010789841979367808)
private def x111 : ℕ := (mkW 146385201239491090 15815401259075072)
private def u644 : List ℕ := [x110,x43,x111,x44,x45,x47]
private abbrev ok646 := fun w => !minorOK 7 w
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def c647 : CW ((((u644.sublists).drop 0).take 16).all ok646) := mchain c640 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def c648 : CW ((((u644.sublists).drop 16).take 16).all ok646) := mchain c647 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def c649 : CW ((((u644.sublists).drop 32).take 16).all ok646) := mchain c648 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def c650 : CW (((u644.sublists).drop 48).all ok646) := mchain c649 (by decide +kernel)
private theorem p651 : ((u644.sublists).drop 32).all ok646 = true := all_next _ _ 32 16 c649.2 c650.2
private theorem p652 : ((u644.sublists).drop 16).all ok646 = true := all_next _ _ 16 16 c648.2 p651
private theorem p653 : ((u644.sublists).drop 0).all ok646 = true := all_next _ _ 0 16 c647.2 p652
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem nb645 : ¬build bopP uopP M60 7 u644.toFinset := minor_impossible 7 u644 (by decide +kernel) (by simpa using p653)
private def x112 : ℕ := (mkW 146671392392290971 141920554515891839)
private def u654 : List ℕ := [x110,x43,x111,x112,x46,x47]
private abbrev ok656 := fun w => !minorOK 7 w
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def c657 : CW ((((u654.sublists).drop 0).take 16).all ok656) := mchain c650 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def c658 : CW ((((u654.sublists).drop 16).take 16).all ok656) := mchain c657 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def c659 : CW ((((u654.sublists).drop 32).take 16).all ok656) := mchain c658 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def c660 : CW (((u654.sublists).drop 48).all ok656) := mchain c659 (by decide +kernel)
private theorem p661 : ((u654.sublists).drop 32).all ok656 = true := all_next _ _ 32 16 c659.2 c660.2
private theorem p662 : ((u654.sublists).drop 16).all ok656 = true := all_next _ _ 16 16 c658.2 p661
private theorem p663 : ((u654.sublists).drop 0).all ok656 = true := all_next _ _ 0 16 c657.2 p662
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem nb655 : ¬build bopP uopP M60 7 u654.toFinset := minor_impossible 7 u654 (by decide +kernel) (by simpa using p663)
private def x113 : ℕ := (mkW 740502720000864872 1116906383030107248)
private def u664 : List ℕ := [x20,x21,x22,x48,x23,x24,x25,x113]
private def q666 : List ℕ := [x20,x21,x22,x48,x23,x24]
private def q667 : List ℕ := [x20,x21,x22,x48,x23,x25]
private def q668 : List ℕ := [x20,x21,x48,x23,x24,x25]
private def q669 : List ℕ := [x20,x22,x48,x23,x24,x25]
private def q670 : List ℕ := [x20,x21,x22,x48,x23,x24,x25]
private def q671 : List ℕ := [x22,x48,x23,x24,x113]
private def b672 : List Packed := [((16, 10, 68, 63), (mkW 264 66560), 66560),((10, 14, 63, 61), (mkW 10 17408), 17408),((21, 7, 63, 61), (mkW 10 2097280), 2097280),((24, 2, 63, 60), (mkW 9 16777220), 16777220)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem v673 : b672.all (fun f => validQuad f.1) = true := by decide +kernel
private abbrev g674 := kidsL 7 q671
private abbrev o675 := fun w => !cut b672 7 w
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def c676 : CW ((((g674).drop 0).take 24).all o675) := mchain c660 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def c677 : CW (((g674).drop 24).all o675) := mchain c676 (by decide +kernel)
private theorem p678 : ((g674).drop 0).all o675 = true := all_next _ _ 0 24 c676.2 c677.2
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem ns679 : ¬live bopP uopP M60 8 q671.toFinset := by
  intro h
  have yes := cut_complete b672 v673 8 q671 (by decide +kernel) h
  have no := Four.children_no b672 6 q671 (by decide +kernel) (by simpa using p678)
  simp [yes] at no
private def q680 : List ℕ := [x20,x22,x48,x23,x24,x113]
private def s49 : List ℕ := rep60 [4,4,4,10,10,10,10,21,21,14,14,0,0,24,24,24,16,16,16,4,4,10,21,21,21,14,14,14,0,0,0,24,24,16,16] ++ rep60 [66,65,60,66,65,61,68,66,61,65,61,61,60,66,60,68,65,60,68,61,68,60,65,60,68,66,60,68,66,65,68,65,61,66,61]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp49 : checkSel s49 = true := by decide +kernel
private def q681 : List ℕ := [x21,x22,x48,x23,x24,x113]
private def q682 : List ℕ := [x20,x21,x22,x48,x23,x24,x113]
private def q683 : List ℕ := [x21,x22,x48,x23,x25,x113]
private def q684 : List ℕ := [x20,x21,x22,x48,x23,x25,x113]
private def q685 : List ℕ := [x21,x48,x23,x24,x25,x113]
private def b686 : List Packed := [((24, 7, 63, 68), (mkW 264 16777344), 16777344),((4, 21, 63, 65), (mkW 40 2097168), 2097168),((4, 16, 60, 65), (mkW 33 65552), 65552),((24, 2, 63, 60), (mkW 9 16777220), 16777220)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem v687 : b686.all (fun f => validQuad f.1) = true := by decide +kernel
private abbrev g688 := kidsL 7 q685
private abbrev o689 := fun w => !cut b686 7 w
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def c690 : CW ((((g688).drop 0).take 24).all o689) := mchain c677 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def c691 : CW (((g688).drop 24).all o689) := mchain c690 (by decide +kernel)
private theorem p692 : ((g688).drop 0).all o689 = true := all_next _ _ 0 24 c690.2 c691.2
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem ns693 : ¬live bopP uopP M60 8 q685.toFinset := by
  intro h
  have yes := cut_complete b686 v687 8 q685 (by decide +kernel) h
  have no := Four.children_no b686 6 q685 (by decide +kernel) (by simpa using p692)
  simp [yes] at no
private def q694 : List ℕ := [x20,x21,x48,x23,x24,x25,x113]
private def s50 : List ℕ := rep60 [4,4,4,10,10,10,10,14,14,21,21,0,0,16,16,16,24,24,24,4,4,10,14,14,14,21,21,21,0,0,0,16,16,24,24] ++ rep60 [65,66,60,65,66,61,68,65,61,66,61,61,60,65,60,68,66,60,68,61,68,60,66,60,68,65,60,68,65,66,68,66,61,65,61]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp50 : checkSel s50 = true := by decide +kernel
private def q695 : List ℕ := [x22,x48,x23,x24,x25,x113]
private def s51 : List ℕ := rep60 [21,21,21,24,24,24,24,4,4,2,2,0,0,10,10,10,7,7,7,21,21,24,4,4,4,2,2,2,0,0,0,10,10,7,7] ++ rep60 [66,63,61,66,63,60,68,66,60,63,60,60,61,66,61,68,63,61,68,60,68,61,63,61,68,66,61,68,66,63,68,63,60,66,60]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp51 : checkSel s51 = true := by decide +kernel
private def q696 : List ℕ := [x20,x22,x48,x23,x24,x25,x113]
private def b697 : List Packed := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem v698 : b697.all (fun f => validQuad f.1) = true := by decide +kernel
private abbrev g699 := kidsL 7 q696
private abbrev o700 := fun w => !cut b697 7 w
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def c701 : CW ((((g699).drop 0).take 24).all o700) := mchain c691 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def c702 : CW ((((g699).drop 24).take 24).all o700) := mchain c701 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def c703 : CW (((g699).drop 48).all o700) := mchain c702 (by decide +kernel)
private theorem p704 : ((g699).drop 24).all o700 = true := all_next _ _ 24 24 c702.2 c703.2
private theorem p705 : ((g699).drop 0).all o700 = true := all_next _ _ 0 24 c701.2 p704
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem ns706 : ¬live bopP uopP M60 8 q696.toFinset := by
  intro h
  have yes := cut_complete b697 v698 8 q696 (by decide +kernel) h
  have no := Four.children_no b697 6 q696 (by decide +kernel) (by simpa using p705)
  simp [yes] at no
private def q707 : List ℕ := [x21,x22,x48,x23,x24,x25,x113]
private def b708 : List Packed := [((7, 21, 63, 61), (mkW 10 2097280), 2097280),((2, 24, 63, 60), (mkW 9 16777220), 16777220)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem v709 : b708.all (fun f => validQuad f.1) = true := by decide +kernel
private abbrev g710 := kidsL 7 q707
private abbrev o711 := fun w => !cut b708 7 w
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def c712 : CW (((g710).drop 0).all o711) := mchain c703 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem ns713 : ¬live bopP uopP M60 8 q707.toFinset := by
  intro h
  have yes := cut_complete b708 v709 8 q707 (by decide +kernel) h
  have no := Four.children_no b708 6 q707 (by decide +kernel) (by simpa using c712.2)
  simp [yes] at no
private def q714 : List ℕ := [x20,x21,x22,x48,x23,x24,x25,x113]
private def b715 : List Packed := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem v716 : b715.all (fun f => validQuad f.1) = true := by decide +kernel
private abbrev g717 := kidsL 7 q714
private abbrev o718 := fun w => !cut b715 7 w
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def c719 : CW ((((g717).drop 0).take 24).all o718) := mchain c712 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def c720 : CW (((g717).drop 24).all o718) := mchain c719 (by decide +kernel)
private theorem p721 : ((g717).drop 0).all o718 = true := all_next _ _ 0 24 c719.2 c720.2
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem ns722 : ¬live bopP uopP M60 8 q714.toFinset := by
  intro h
  have yes := cut_complete b715 v716 8 q714 (by decide +kernel) h
  have no := Four.children_no b715 6 q714 (by decide +kernel) (by simpa using p721)
  simp [yes] at no
private def d723 : List (List ℕ) := [q666,q667,q668,q669,q670,q671,q680,q681,q682,q683,q684,q685,q694,q695,q696,q707,q714]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem nb665 : ¬build bopP uopP M60 8 u664.toFinset := by
  apply build_cases 8 u664 (by decide +kernel) d723 (by decide +kernel)
  intro l hl
  simp only [d723, List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact MT s8 sp8 u121 q666 6 2 nb122
  · exact MT s8 sp8 u121 q667 6 2 nb122
  · exact MT s8 sp8 u121 q668 6 2 nb122
  · exact MT s23 sp23 u121 q669 6 2 nb122
  · exact MT s8 sp8 u121 q670 6 2 nb122
  · exact ns679
  · exact MT s49 sp49 u127 q680 7 1 nb128
  · exact MT s24 sp24 u632 q681 7 1 nb633
  · exact MT s9 sp9 u121 q682 6 2 nb122
  · exact MT s24 sp24 u405 q683 7 1 nb406
  · exact MT s49 sp49 u644 q684 7 1 nb645
  · exact ns693
  · exact MT s50 sp50 u654 q694 7 1 nb655
  · exact MT s51 sp51 u127 q695 7 1 nb128
  · exact ns706
  · exact ns713
  · exact ns722
private def x114 : ℕ := (mkW 1152634900902305642 18010034689015680)
private def u724 : List ℕ := [x15,x16,x17,x18,x19,x28,x114]
private def b726 : List Packed := [((7, 4, 60, 65), (mkW 33 144), 144),((2, 13, 60, 63), (mkW 9 8196), 8196),((7, 0, 60, 61), (mkW 3 129), 129),((10, 16, 63, 61), (mkW 10 66560), 66560)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem v727 : b726.all (fun f => validQuad f.1) = true := by decide +kernel
private abbrev ok728 := fun w => !cutMinorOK b726 7 w
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def c729 : CW ((((u724.sublists).drop 0).take 16).all ok728) := mchain c720 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def c730 : CW ((((u724.sublists).drop 16).take 16).all ok728) := mchain c729 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def c731 : CW ((((u724.sublists).drop 32).take 16).all ok728) := mchain c730 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def c732 : CW ((((u724.sublists).drop 48).take 16).all ok728) := mchain c731 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def c733 : CW ((((u724.sublists).drop 64).take 16).all ok728) := mchain c732 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def c734 : CW ((((u724.sublists).drop 80).take 16).all ok728) := mchain c733 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def c735 : CW ((((u724.sublists).drop 96).take 16).all ok728) := mchain c734 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def c736 : CW (((u724.sublists).drop 112).all ok728) := mchain c735 (by decide +kernel)
private theorem p737 : ((u724.sublists).drop 96).all ok728 = true := all_next _ _ 96 16 c735.2 c736.2
private theorem p738 : ((u724.sublists).drop 80).all ok728 = true := all_next _ _ 80 16 c734.2 p737
private theorem p739 : ((u724.sublists).drop 64).all ok728 = true := all_next _ _ 64 16 c733.2 p738
private theorem p740 : ((u724.sublists).drop 48).all ok728 = true := all_next _ _ 48 16 c732.2 p739
private theorem p741 : ((u724.sublists).drop 32).all ok728 = true := all_next _ _ 32 16 c731.2 p740
private theorem p742 : ((u724.sublists).drop 16).all ok728 = true := all_next _ _ 16 16 c730.2 p741
private theorem p743 : ((u724.sublists).drop 0).all ok728 = true := all_next _ _ 0 16 c729.2 p742
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem nb725 : ¬build bopP uopP M60 7 u724.toFinset := cut_minor_impossible b726 v727 7 u724 (by decide +kernel) (by simpa using p743)
private def u744 : List ℕ := [x0,x1,x2,x3,x74]
private abbrev ok746 := fun w => !minorOK 6 w
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def c747 : CW ((((u744.sublists).drop 0).take 16).all ok746) := mchain c736 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def c748 : CW (((u744.sublists).drop 16).all ok746) := mchain c747 (by decide +kernel)
private theorem p749 : ((u744.sublists).drop 0).all ok746 = true := all_next _ _ 0 16 c747.2 c748.2
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem nb745 : ¬build bopP uopP M60 6 u744.toFinset := minor_impossible 6 u744 (by decide +kernel) (by simpa using p749)
private def x115 : ℕ := (mkW 151165833285046472 225620646694099212)
private def x116 : ℕ := (mkW 379042686446086677 284282014834565007)
private def x117 : ℕ := (mkW 530208519731133149 1094260136466381180)
private def x118 : ℕ := (mkW 773878818160760298 868639489772281968)
private def u750 : List ℕ := [x115,x116,x117,x118]
private abbrev ok752 := fun w => !minorOK 5 w
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def c753 : CW (((u750.sublists).drop 0).all ok752) := mchain c748 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem nb751 : ¬build bopP uopP M60 5 u750.toFinset := minor_impossible 5 u750 (by decide +kernel) (by simpa using c753.2)
private def x119 : ℕ := (mkW 200171780293445415 1134876302562541539)
private def u754 : List ℕ := [x0,x42,x119,x1,x2]
private abbrev ok756 := fun w => !minorOK 6 w
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def c757 : CW ((((u754.sublists).drop 0).take 16).all ok756) := mchain c753 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def c758 : CW (((u754.sublists).drop 16).all ok756) := mchain c757 (by decide +kernel)
private theorem p759 : ((u754.sublists).drop 0).all ok756 = true := all_next _ _ 0 16 c757.2 c758.2
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem nb755 : ¬build bopP uopP M60 6 u754.toFinset := minor_impossible 6 u754 (by decide +kernel) (by simpa using p759)
private def u760 : List ℕ := [x115,x116,x117]
private abbrev ok762 := fun w => !minorOK 5 w
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def c763 : CW (((u760.sublists).drop 0).all ok762) := mchain c758 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem nb761 : ¬build bopP uopP M60 5 u760.toFinset := minor_impossible 5 u760 (by decide +kernel) (by simpa using c763.2)
private def x120 : ℕ := (mkW 413061175420604319 1152907829430961039)
private def u764 : List ℕ := [x20,x21,x22,x48,x23,x24,x120,x25]
private def q766 : List ℕ := [x20,x21,x22,x48,x23,x24]
private def q767 : List ℕ := [x20,x21,x22,x48,x24,x120]
private def q768 : List ℕ := [x20,x21,x22,x23,x24,x120]
private def q769 : List ℕ := [x21,x22,x48,x23,x24,x120]
private def q770 : List ℕ := [x20,x21,x22,x48,x23,x24,x120]
private def q771 : List ℕ := [x20,x21,x22,x48,x23,x25]
private def q772 : List ℕ := [x20,x21,x48,x23,x24,x25]
private def q773 : List ℕ := [x20,x22,x48,x23,x24,x25]
private def q774 : List ℕ := [x20,x21,x22,x48,x23,x24,x25]
private def q775 : List ℕ := [x20,x21,x22,x48,x120,x25]
private def s52 : List ℕ := rep60 [10,10,7,7,21,21,21,10,7] ++ rep60 [61,66,61,63,61,66,63,63,66]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp52 : checkSel s52 = true := by decide +kernel
private def q776 : List ℕ := [x20,x21,x22,x23,x120,x25]
private def s53 : List ℕ := rep60 [10,10,7,7,24,24,24,10,7] ++ rep60 [68,66,68,63,68,66,63,63,66]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp53 : checkSel s53 = true := by decide +kernel
private def q777 : List ℕ := [x21,x22,x48,x23,x120,x25]
private def q778 : List ℕ := [x20,x21,x22,x48,x23,x120,x25]
private def q779 : List ℕ := [x20,x21,x48,x24,x120,x25]
private def q780 : List ℕ := [x20,x22,x48,x24,x120,x25]
private def q781 : List ℕ := [x20,x21,x22,x48,x24,x120,x25]
private def q782 : List ℕ := [x20,x21,x23,x24,x120,x25]
private def s54 : List ℕ := rep60 [4,4,2,2,24,24,24,4,2] ++ rep60 [60,66,60,63,60,66,63,63,66]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp54 : checkSel s54 = true := by decide +kernel
private def q783 : List ℕ := [x20,x22,x23,x24,x120,x25]
private def q784 : List ℕ := [x20,x21,x22,x23,x24,x120,x25]
private def q785 : List ℕ := [x21,x48,x23,x24,x120,x25]
private def q786 : List ℕ := [x20,x21,x48,x23,x24,x120,x25]
private def q787 : List ℕ := [x22,x48,x23,x24,x120,x25]
private def q788 : List ℕ := [x20,x22,x48,x23,x24,x120,x25]
private def q789 : List ℕ := [x21,x22,x48,x23,x24,x120,x25]
private def q790 : List ℕ := [x20,x21,x22,x48,x23,x24,x120,x25]
private def b791 : List Packed := [((4, 24, 66, 60), (mkW 65 16777232), 16777232),((21, 10, 61, 66), (mkW 66 2098176), 2098176),((16, 4, 65, 60), (mkW 33 65552), 65552),((10, 14, 61, 65), (mkW 34 17408), 17408)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem v792 : b791.all (fun f => validQuad f.1) = true := by decide +kernel
private abbrev g793 := kidsL 7 q790
private abbrev o794 := fun w => !cut b791 7 w
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def c795 : CW (((g793).drop 0).all o794) := mchain c763 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem ns796 : ¬live bopP uopP M60 8 q790.toFinset := by
  intro h
  have yes := cut_complete b791 v792 8 q790 (by decide +kernel) h
  have no := Four.children_no b791 6 q790 (by decide +kernel) (by simpa using c795.2)
  simp [yes] at no
private def d797 : List (List ℕ) := [q766,q767,q768,q769,q770,q771,q772,q773,q774,q775,q776,q777,q778,q779,q780,q781,q782,q783,q784,q785,q786,q787,q788,q789,q790]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem nb765 : ¬build bopP uopP M60 8 u764.toFinset := by
  apply build_cases 8 u764 (by decide +kernel) d797 (by decide +kernel)
  intro l hl
  simp only [d797, List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact MT s8 sp8 u121 q766 6 2 nb122
  · exact MT s9 sp9 u413 q767 6 2 nb414
  · exact MT s9 sp9 u352 q768 6 2 nb353
  · exact MT s25 sp25 u632 q769 7 1 nb633
  · exact MT s9 sp9 u744 q770 6 2 nb745
  · exact MT s8 sp8 u121 q771 6 2 nb122
  · exact MT s8 sp8 u121 q772 6 2 nb122
  · exact MT s23 sp23 u121 q773 6 2 nb122
  · exact MT s8 sp8 u121 q774 6 2 nb122
  · exact MT s52 sp52 u750 q775 5 3 nb751
  · exact MT s53 sp53 u750 q776 5 3 nb751
  · exact MT s10 sp10 u121 q777 6 2 nb122
  · exact MT s6 sp6 u754 q778 6 2 nb755
  · exact MT s10 sp10 u199 q779 6 2 nb200
  · exact MT s52 sp52 u760 q780 5 3 nb761
  · exact MT s52 sp52 u750 q781 5 3 nb751
  · exact MT s54 sp54 u750 q782 5 3 nb751
  · exact MT s54 sp54 u760 q783 5 3 nb761
  · exact MT s54 sp54 u750 q784 5 3 nb751
  · exact MT s10 sp10 u121 q785 6 2 nb122
  · exact MT s5 sp5 u754 q786 6 2 nb755
  · exact MT s10 sp10 u121 q787 6 2 nb122
  · exact MT s12 sp12 u121 q788 6 2 nb122
  · exact MT s10 sp10 u121 q789 6 2 nb122
  · exact ns796
private def x121 : ℕ := (mkW 35201585520913 246411367047168)
private def x122 : ℕ := (mkW 4541000773018419 1080863910568927231)
private def x123 : ℕ := (mkW 19211906325872652 1080865972153450511)
private def x124 : ℕ := (mkW 57633101010046984 72022409665839104)
private def x125 : ℕ := (mkW 81069192415330304 33546240)
private def x126 : ℕ := (mkW 85574991602827810 67586996402388992)
private def x127 : ℕ := (mkW 326669930021788672 31465216)
private def x128 : ℕ := (mkW 432627192150164548 17146314752)
private def r798 : List ℕ := [x121,x122,x123,x124,x125,x126,x127,x128]
private def s55 : List ℕ := rep60 [34,34,41,41,41,18,18,13,13,4,4,4,34,34,41,18,18,13,13,4] ++ rep60 [67,60,67,74,61,67,74,74,60,67,60,61,74,61,60,60,61,67,61,74]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp55 : checkSel s55 = true := by decide +kernel
private def x129 : ℕ := (mkW 577051018258286720 35167192219648)
private def r799 : List ℕ := [x121,x122,x123,x124,x125,x126,x127,x129]
private def s56 : List ℕ := rep60 [25,25,29,29,29,18,18,13,13,4,4,4,25,25,29,18,18,13,13,4] ++ rep60 [66,60,66,74,61,66,74,74,60,66,60,61,74,61,60,60,61,66,61,74]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp56 : checkSel s56 = true := by decide +kernel
private def r800 : List ℕ := [x121,x122,x123,x124,x126,x127,x128,x129]
private def s57 : List ℕ := rep60 [18,18,15,15,41,41,37,37,52,52,48,48,18,15,41,37,52,48] ++ rep60 [74,67,74,63,74,67,67,63,74,63,67,63,63,67,63,74,67,74]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp57 : checkSel s57 = true := by decide +kernel
private def r801 : List ℕ := [x121,x122,x123,x125,x126,x127,x128,x129]
private def s58 : List ℕ := rep60 [48,48,45,45,37,37,34,34,0,0,4,4,48,45,37,34,0,4] ++ rep60 [63,67,63,60,63,67,67,60,63,60,67,60,60,67,60,63,67,63]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp58 : checkSel s58 = true := by decide +kernel
private def r802 : List ℕ := [x121,x123,x124,x125,x126,x127,x128,x129]
private def s59 : List ℕ := rep60 [4,4,0,0,34,34,37,37,45,45,48,48,4,0,34,37,45,48] ++ rep60 [60,67,60,63,60,67,67,63,60,63,67,63,63,67,63,60,67,60]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp59 : checkSel s59 = true := by decide +kernel
private def r803 : List ℕ := [x121,x122,x123,x124,x125,x126,x127,x128,x129]
private def s60 : List ℕ := [48,48,18,18,4,4,4,37,37,15,15,0,0,0,34,34,45,45,13,13,41,41,41,52,52,52,48,48,48,18,18,18,4,4,37,37,37,15,15,15,0,0,34,34,34,45,45,45,13,13,13,41,41,52,52,48,48,18,18,4,67,63,67,74,67,60,61,67,63,63,74,63,60,61,67,60,63,60,60,74,67,74,61,63,74,61,60,74,61,63,60,61,63,74,60,74,61,67,60,61,67,74,63,74,61,67,74,61,67,63,61,63,60,67,60,67,63,67,74,67]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp60 : checkSel s60 = true := by decide +kernel
private def x130 : ℕ := (mkW 721429475070836928 4222124652495088)
private def r804 : List ℕ := [x121,x122,x123,x124,x125,x126,x128,x130]
private def s61 : List ℕ := rep60 [34,34,41,41,41,21,21,13,13,8,8,8,34,34,41,21,21,13,13,8] ++ rep60 [71,60,71,74,61,71,74,74,60,71,60,61,74,61,60,60,61,71,61,74]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp61 : checkSel s61 = true := by decide +kernel
private def r805 : List ℕ := [x121,x122,x123,x124,x125,x127,x128,x130]
private def s62 : List ℕ := rep60 [41,41,37,37,4,4,0,0,48,48,52,52,41,37,4,0,48,52] ++ rep60 [67,61,67,63,67,61,61,63,67,63,61,63,63,61,63,67,61,67]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp62 : checkSel s62 = true := by decide +kernel
private def r806 : List ℕ := [x121,x122,x124,x125,x126,x127,x128,x130]
private def s63 : List ℕ := rep60 [37,37,34,34,48,48,45,45,4,4,0,0,37,34,48,45,4,0] ++ rep60 [67,63,67,60,67,63,63,60,67,60,63,60,60,63,60,67,63,67]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp63 : checkSel s63 = true := by decide +kernel
private def r807 : List ℕ := [x122,x123,x124,x125,x126,x127,x128,x130]
private def s64 : List ℕ := rep60 [34,34,37,37,4,4,0,0,48,48,45,45,34,37,4,0,48,45] ++ rep60 [67,60,67,63,67,60,60,63,67,63,60,63,63,60,63,67,60,67]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp64 : checkSel s64 = true := by decide +kernel
private def r808 : List ℕ := [x121,x122,x123,x124,x125,x126,x127,x128,x130]
private def s65 : List ℕ := [37,37,34,34,41,41,41,48,48,45,45,52,52,52,18,18,15,15,13,13,4,4,4,0,0,0,37,37,37,34,34,34,41,41,48,48,48,45,45,45,52,52,18,18,18,15,15,15,13,13,13,4,4,0,0,37,37,34,34,41,67,63,67,60,67,74,61,67,63,63,60,63,74,61,67,74,63,74,74,60,67,60,61,63,60,61,74,60,61,63,74,61,63,60,74,60,61,67,74,61,67,60,63,60,61,67,60,61,67,63,61,63,74,67,74,67,63,67,60,67]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp65 : checkSel s65 = true := by decide +kernel
private def r809 : List ℕ := [x121,x122,x123,x124,x125,x126,x129,x130]
private def s66 : List ℕ := rep60 [25,25,29,29,29,21,21,13,13,8,8,8,25,25,29,21,21,13,13,8] ++ rep60 [70,60,70,74,61,70,74,74,60,70,60,61,74,61,60,60,61,70,61,74]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp66 : checkSel s66 = true := by decide +kernel
private def r810 : List ℕ := [x121,x122,x123,x124,x125,x127,x129,x130]
private def s67 : List ℕ := rep60 [52,52,41,41,29,29,29,0,0,0,37,37,37,4,4,4,48,48,48,52,52,52,41,41,41,29,29,0,0,37,37,4,4,48,48] ++ rep60 [61,63,61,67,61,62,66,61,63,62,63,62,67,61,67,66,63,67,66,62,67,66,63,62,66,63,67,67,66,61,66,63,62,61,62]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp67 : checkSel s67 = true := by decide +kernel
private def r811 : List ℕ := [x121,x122,x124,x125,x126,x127,x129,x130]
private def s68 : List ℕ := rep60 [25,25,29,29,29,15,15,13,13,0,0,0,25,25,29,15,15,13,13,0] ++ rep60 [62,60,62,74,61,62,74,74,60,62,60,61,74,61,60,60,61,62,61,74]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp68 : checkSel s68 = true := by decide +kernel
private def r812 : List ℕ := [x122,x123,x124,x125,x126,x127,x129,x130]
private def s69 : List ℕ := rep60 [45,45,34,34,25,25,25,0,0,0,37,37,37,4,4,4,48,48,48,45,45,45,34,34,34,25,25,0,0,37,37,4,4,48,48] ++ rep60 [60,63,60,67,60,62,66,60,63,62,63,62,67,60,67,66,63,67,66,62,67,66,63,62,66,63,67,67,66,60,66,63,62,60,62]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp69 : checkSel s69 = true := by decide +kernel
private def r813 : List ℕ := [x121,x122,x123,x124,x125,x126,x127,x129,x130]
private def s70 : List ℕ := [37,37,15,15,0,0,0,18,18,18,4,4,4,4,34,34,25,25,25,13,13,41,41,41,29,29,29,29,37,37,37,37,15,15,15,15,0,0,0,18,18,18,4,4,34,34,34,34,25,25,25,13,13,13,13,41,41,41,29,29,62,67,62,74,62,60,61,67,66,74,67,66,60,61,67,60,62,66,60,60,74,67,74,61,62,66,74,61,66,60,74,61,67,66,60,61,67,66,74,62,60,61,62,74,62,66,74,61,67,74,61,62,67,66,61,62,66,60,67,60]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp70 : checkSel s70 = true := by decide +kernel
private def r814 : List ℕ := [x121,x122,x123,x124,x126,x128,x129,x130]
private def s71 : List ℕ := rep60 [18,18,15,15,21,21,21,41,41,41,37,37,37,52,52,52,48,48,48,18,18,18,15,15,15,21,21,41,41,37,37,52,52,48,48] ++ rep60 [74,67,74,63,74,71,72,74,67,71,67,71,63,74,63,72,67,63,72,71,63,72,67,71,72,67,63,63,72,74,72,67,71,74,71]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp71 : checkSel s71 = true := by decide +kernel
private def r815 : List ℕ := [x121,x122,x123,x125,x126,x128,x129,x130]
private def s72 : List ℕ := rep60 [45,45,52,52,52,21,21,13,13,8,8,8,45,45,52,21,21,13,13,8] ++ rep60 [72,60,72,74,61,72,74,74,60,72,60,61,74,61,60,60,61,72,61,74]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp72 : checkSel s72 = true := by decide +kernel
private def r816 : List ℕ := [x121,x123,x124,x125,x126,x128,x129,x130]
private def s73 : List ℕ := rep60 [4,4,0,0,8,8,8,34,34,34,37,37,37,45,45,45,48,48,48,4,4,4,0,0,0,8,8,34,34,37,37,45,45,48,48] ++ rep60 [60,67,60,63,60,71,72,60,67,71,67,71,63,60,63,72,67,63,72,71,63,72,67,71,72,67,63,63,72,60,72,67,71,60,71]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp73 : checkSel s73 = true := by decide +kernel
private def r817 : List ℕ := [x121,x122,x123,x124,x125,x126,x128,x129,x130]
private def s74 : List ℕ := [37,37,34,34,41,41,41,25,25,25,29,29,29,29,15,15,21,21,21,13,13,0,0,0,8,8,8,8,37,37,37,37,34,34,34,34,41,41,41,25,25,25,29,29,15,15,15,15,21,21,21,13,13,13,13,0,0,0,8,8,71,62,71,60,71,74,61,62,70,60,62,70,74,61,62,74,71,70,74,74,60,62,60,61,71,70,60,61,70,74,60,61,62,70,74,61,62,70,60,71,74,61,71,60,71,70,60,61,62,60,61,71,62,70,61,71,70,74,62,74]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp74 : checkSel s74 = true := by decide +kernel
private def r818 : List ℕ := [x121,x122,x123,x124,x127,x128,x129,x130]
private def s75 : List ℕ := rep60 [15,15,18,18,18,41,41,37,37,29,29,29,15,15,18,41,41,37,37,29] ++ rep60 [74,62,74,67,66,74,67,67,62,74,62,66,67,66,62,62,66,74,66,67]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp75 : checkSel s75 = true := by decide +kernel
private def r819 : List ℕ := [x121,x122,x123,x125,x127,x128,x129,x130]
private def s76 : List ℕ := rep60 [52,52,48,48,0,0,4,4,37,37,41,41,52,48,0,4,37,41] ++ rep60 [63,61,63,67,63,61,61,67,63,67,61,67,67,61,67,63,61,63]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp76 : checkSel s76 = true := by decide +kernel
private def r820 : List ℕ := [x121,x123,x124,x125,x127,x128,x129,x130]
private def s77 : List ℕ := rep60 [0,0,4,4,4,41,41,37,37,29,29,29,0,0,4,41,41,37,37,29] ++ rep60 [61,62,61,67,66,61,67,67,62,61,62,66,67,66,62,62,66,61,66,67]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp77 : checkSel s77 = true := by decide +kernel
private def r821 : List ℕ := [x121,x122,x123,x124,x125,x127,x128,x129,x130]
private def s78 : List ℕ := rep60 [4,4,0,0,8,8,8,41,41,41,37,37,37,52,52,52,48,48,48,4,4,4,0,0,0,8,8,41,41,37,37,52,52,48,48] ++ rep60 [61,67,61,63,61,71,72,61,67,71,67,71,63,61,63,72,67,63,72,71,63,72,67,71,72,67,63,63,72,61,72,67,71,61,71]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp78 : checkSel s78 = true := by decide +kernel
private def r822 : List ℕ := [x121,x122,x124,x126,x127,x128,x129,x130]
private def s79 : List ℕ := rep60 [15,15,18,18,52,52,48,48,41,41,37,37,15,18,52,48,41,37] ++ rep60 [74,63,74,67,74,63,63,67,74,67,63,67,67,63,67,74,63,74]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp79 : checkSel s79 = true := by decide +kernel
private def r823 : List ℕ := [x122,x123,x124,x126,x127,x128,x129,x130]
private def s80 : List ℕ := [13,18,15,21,21,4,4,0,0,8,8,8,34,34,34,37,37,37,45,45,45,48,48,48,13,13,13,13,18,18,18,18,15,15,15,15,21,21,21,4,4,4,0,0,0,8,8,34,34,37,37,45,45,48,48,13,18,15,21,21,60,67,63,71,72,60,67,60,63,60,71,72,60,67,71,67,71,63,60,63,72,67,63,72,67,71,63,72,60,71,63,72,60,67,71,72,60,67,63,71,63,72,67,71,72,67,63,63,72,60,72,67,71,60,71,60,67,63,71,72]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp80 : checkSel s80 = true := by decide +kernel
private def r824 : List ℕ := [x121,x122,x123,x124,x126,x127,x128,x129,x130]
private def s81 : List ℕ := rep60 [52,52,41,41,29,29,29,15,15,15,37,37,37,18,18,18,48,48,48,52,52,52,41,41,41,29,29,15,15,37,37,18,18,48,48] ++ rep60 [74,63,74,67,74,62,66,74,63,62,63,62,67,74,67,66,63,67,66,62,67,66,63,62,66,63,67,67,66,74,66,63,62,74,62]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp81 : checkSel s81 = true := by decide +kernel
private def r825 : List ℕ := [x121,x122,x125,x126,x127,x128,x129,x130]
private def s82 : List ℕ := rep60 [45,45,52,52,52,15,15,13,13,0,0,0,45,45,52,15,15,13,13,0] ++ rep60 [63,60,63,74,61,63,74,74,60,63,60,61,74,61,60,60,61,63,61,74]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp82 : checkSel s82 = true := by decide +kernel
private def r826 : List ℕ := [x122,x123,x125,x126,x127,x128,x129,x130]
private def s83 : List ℕ := rep60 [45,45,48,48,0,0,4,4,37,37,34,34,45,48,0,4,37,34] ++ rep60 [63,60,63,67,63,60,60,67,63,67,60,67,67,60,67,63,60,63]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp83 : checkSel s83 = true := by decide +kernel
private def r827 : List ℕ := [x121,x122,x123,x125,x126,x127,x128,x129,x130]
private def s84 : List ℕ := [48,48,45,45,52,52,52,37,37,34,34,41,41,41,15,15,18,18,13,13,0,0,0,4,4,4,48,48,48,45,45,45,52,52,37,37,37,34,34,34,41,41,15,15,15,18,18,18,13,13,13,0,0,4,4,48,48,45,45,52,63,67,63,60,63,74,61,63,67,67,60,67,74,61,63,74,67,74,74,60,63,60,61,67,60,61,74,60,61,67,74,61,67,60,74,60,61,63,74,61,63,60,67,60,61,63,60,61,63,67,61,67,74,63,74,63,67,63,60,63]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp84 : checkSel s84 = true := by decide +kernel
private def r828 : List ℕ := [x121,x124,x125,x126,x127,x128,x129,x130]
private def s85 : List ℕ := rep60 [0,0,4,4,45,45,48,48,34,34,37,37,0,4,45,48,34,37] ++ rep60 [60,63,60,67,60,63,63,67,60,67,63,67,67,63,67,60,63,60]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp85 : checkSel s85 = true := by decide +kernel
private def r829 : List ℕ := [x121,x122,x124,x125,x126,x127,x128,x129,x130]
private def s86 : List ℕ := [48,48,45,45,52,52,52,25,25,25,29,29,29,29,18,18,15,15,15,13,13,4,4,4,0,0,0,0,48,48,48,48,45,45,45,45,52,52,52,25,25,25,29,29,18,18,18,18,15,15,15,13,13,13,13,4,4,4,0,0,63,66,63,60,63,74,61,66,62,60,66,62,74,61,66,74,63,62,74,74,60,66,60,61,63,62,60,61,62,74,60,61,66,62,74,61,66,62,60,63,74,61,63,60,63,62,60,61,66,60,61,63,66,62,61,63,62,74,66,74]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp86 : checkSel s86 = true := by decide +kernel
private def r830 : List ℕ := [x123,x124,x125,x126,x127,x128,x129,x130]
private def s87 : List ℕ := rep60 [0,0,4,4,4,34,34,37,37,25,25,25,0,0,4,34,34,37,37,25] ++ rep60 [60,62,60,67,66,60,67,67,62,60,62,66,67,66,62,62,66,60,66,67]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp87 : checkSel s87 = true := by decide +kernel
private def r831 : List ℕ := [x121,x123,x124,x125,x126,x127,x128,x129,x130]
private def r832 : List ℕ := [x122,x123,x124,x125,x126,x127,x128,x129,x130]
private def r833 : List ℕ := [x121,x122,x123,x124,x125,x126,x127,x128,x129,x130]
private def b834 : List Packed := [((41, 37, 74, 71), (mkW 18432 2336462209024), 2336462209024),((41, 37, 61, 71), (mkW 2050 2336462209024), 2336462209024),((41, 52, 74, 67), (mkW 16512 4505798650626048), 4505798650626048),((41, 29, 74, 62), (mkW 16388 2199560126464), 2199560126464)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem v835 : b834.all (fun f => validQuad f.1) = true := by decide +kernel
private def x131 : ℕ := (mkW 35201585520913 0)
private def ch836 : List ℕ := [x131,x123,x124,x125,x126,x127,x128,x129,x130]
private def ch837 : List ℕ := [x131,x122,x123,x124,x125,x126,x127,x128,x129,x130]
private def s88 : List ℕ := rep60 [13,15,15,18,18,18,34,41,41,37,37,25,25,29,29,29,13,13,13,15,15,18,34,34,34,41,41,37,37,25,25,29] ++ rep60 [74,74,62,74,67,66,67,74,67,67,62,62,66,74,62,66,67,62,66,67,66,62,74,62,66,62,66,74,66,74,67,67]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp88 : checkSel s88 = true := by decide +kernel
private def ch838 : List ℕ := [x131,x121,x122,x123,x124,x125,x126,x127,x128,x129,x130]
private def x132 : ℕ := (mkW 4541000773018419 1081110321935974399)
private def ch839 : List ℕ := [x121,x122,x132,x123,x124,x125,x126,x127,x128,x129,x130]
private def x133 : ℕ := (mkW 19247107911393565 1081112383520497679)
private def ch840 : List ℕ := [x121,x122,x123,x133,x124,x125,x126,x127,x128,x129,x130]
private def s89 : List ℕ := rep60 [4,4,8,8,8,52,52,48,48,29,29,29,4,4,8,52,52,48,48,29] ++ rep60 [61,66,61,72,70,61,72,72,66,61,66,70,72,70,66,66,70,61,70,72]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp89 : checkSel s89 = true := by decide +kernel
private def x134 : ℕ := 246290604621824
private def ch841 : List ℕ := [x134,x121,x122,x123,x124,x125,x126,x127,x128,x129,x130]
private def x135 : ℕ := (mkW 57668302595567897 72022530428264448)
private def ch842 : List ℕ := [x121,x122,x123,x124,x135,x125,x126,x127,x128,x129,x130]
private def x136 : ℕ := 24576
private def ch843 : List ℕ := [x136,x122,x123,x124,x126,x127,x128,x129,x130]
private def ch844 : List ℕ := [x136,x121,x122,x123,x124,x125,x126,x127,x128,x129,x130]
private def x137 : ℕ := (mkW 81104394000851217 246411400568832)
private def ch845 : List ℕ := [x121,x122,x123,x124,x125,x137,x126,x127,x128,x129,x130]
private def x138 : ℕ := (mkW 326705131607309585 246411398512384)
private def ch846 : List ℕ := [x121,x122,x123,x124,x125,x126,x127,x138,x128,x129,x130]
private def x139 : ℕ := 503316480
private def ch847 : List ℕ := [x139,x122,x123,x124,x125,x126,x127,x129,x130]
private def ch848 : List ℕ := [x139,x121,x122,x123,x124,x125,x126,x127,x128,x129,x130]
private def x140 : ℕ := (mkW 432662393735685461 246428010045440)
private def ch849 : List ℕ := [x121,x122,x123,x124,x125,x126,x127,x128,x140,x129,x130]
private def s90 : List ℕ := rep60 [0,0,8,8,8,41,41,37,37,52,52,52,0,0,8,41,41,37,37,52] ++ rep60 [61,63,61,71,72,61,71,71,63,61,63,72,71,72,63,63,72,61,72,71]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp90 : checkSel s90 = true := by decide +kernel
private def x141 : ℕ := 120259084288
private def ch850 : List ℕ := [x141,x121,x122,x123,x124,x125,x126,x127,x128,x129,x130]
private def x142 : ℕ := (mkW 577086219843807633 281458300182528)
private def ch851 : List ℕ := [x121,x122,x123,x124,x125,x126,x127,x128,x129,x142,x130]
private def s91 : List ℕ := rep60 [4,4,0,0,0,52,52,48,48,29,29,29,4,4,0,52,52,48,48,29] ++ rep60 [61,66,61,63,62,61,63,63,66,61,66,62,63,62,66,66,62,61,62,63]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp91 : checkSel s91 = true := by decide +kernel
private def x143 : ℕ := (mkW 721464676656357841 4468536019542256)
private def ch852 : List ℕ := [x121,x122,x123,x124,x125,x126,x127,x128,x129,x130,x143]
private def s92 : List ℕ := rep60 [0,0,8,8,8,41,41,37,37,29,29,29,0,0,8,41,41,37,37,29] ++ rep60 [61,62,61,71,70,61,71,71,62,61,62,70,71,70,62,62,70,61,70,71]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp92 : checkSel s92 = true := by decide +kernel
private def x144 : ℕ := 1080863910568919055
private def ch853 : List ℕ := [x144,x121,x124,x125,x126,x127,x128,x129,x130]
private def s93 : List ℕ := [13,13,45,45,25,25,25,52,52,52,29,29,29,29,18,18,4,4,4,48,48,21,21,21,8,8,8,8,13,13,13,13,45,45,45,45,25,25,25,52,52,52,29,29,18,18,18,18,4,4,4,48,48,48,48,21,21,21,8,8,60,74,60,72,60,66,70,74,61,72,74,61,66,70,74,66,60,61,66,66,72,74,72,70,60,61,72,70,61,66,72,70,74,61,66,70,74,61,72,60,66,70,60,72,60,61,72,70,74,72,70,60,74,61,70,60,61,66,74,66]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp93 : checkSel s93 = true := by decide +kernel
private def ch854 : List ℕ := [x144,x121,x122,x123,x124,x125,x126,x127,x128,x129,x130]
private def x145 : ℕ := (mkW 23752907098891071 1080865972153458687)
private def ch855 : List ℕ := [x121,x122,x123,x145,x124,x125,x126,x127,x128,x129,x130]
private def s94 : List ℕ := rep60 [18,18,21,21,21,52,52,48,48,29,29,29,18,18,21,52,52,48,48,29] ++ rep60 [74,66,74,72,70,74,72,72,66,74,66,70,72,70,66,66,70,74,70,72]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp94 : checkSel s94 = true := by decide +kernel
private def x146 : ℕ := (mkW 62174101783065403 1152886320234766335)
private def ch856 : List ℕ := [x121,x122,x123,x124,x146,x125,x126,x127,x128,x129,x130]
private def x147 : ℕ := (mkW 4505799187497506 0)
private def ch857 : List ℕ := [x121,x147,x123,x124,x125,x127,x128,x129,x130]
private def ch858 : List ℕ := [x121,x147,x122,x123,x124,x125,x126,x127,x128,x129,x130]
private def x148 : ℕ := 7936
private def ch859 : List ℕ := [x148,x121,x123,x124,x125,x126,x128,x129,x130]
private def ch860 : List ℕ := [x148,x121,x122,x123,x124,x125,x126,x127,x128,x129,x130]
private def x149 : ℕ := (mkW 331210930794807091 1080863910600384511)
private def ch861 : List ℕ := [x121,x122,x123,x124,x125,x126,x127,x149,x128,x129,x130]
private def x150 : ℕ := (mkW 437168192923182967 1080863927715241983)
private def ch862 : List ℕ := [x121,x122,x123,x124,x125,x126,x127,x128,x150,x129,x130]
private def s95 : List ℕ := rep60 [15,15,21,21,21,41,41,37,37,52,52,52,15,15,21,41,41,37,37,52] ++ rep60 [74,63,74,71,72,74,71,71,63,74,63,72,71,72,63,63,72,74,72,71]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp95 : checkSel s95 = true := by decide +kernel
private def x151 : ℕ := (mkW 581592019031305139 1080899077761146879)
private def ch863 : List ℕ := [x121,x122,x123,x124,x125,x126,x127,x128,x129,x151,x130]
private def s96 : List ℕ := rep60 [18,18,15,15,15,52,52,48,48,29,29,29,18,18,15,52,52,48,48,29] ++ rep60 [74,66,74,63,62,74,63,63,66,74,66,62,63,62,66,66,62,74,62,63]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp96 : checkSel s96 = true := by decide +kernel
private def x152 : ℕ := 240
private def ch864 : List ℕ := [x152,x121,x123,x124,x125,x126,x127,x128,x129]
private def s97 : List ℕ := [13,13,34,34,25,25,25,41,41,41,29,29,29,29,15,15,0,0,0,37,37,21,21,21,8,8,8,8,13,13,13,13,34,34,34,34,25,25,25,41,41,41,29,29,15,15,15,15,0,0,0,37,37,37,37,21,21,21,8,8,60,74,60,71,60,62,70,74,61,71,74,61,62,70,74,62,60,61,62,62,71,74,71,70,60,61,71,70,61,62,71,70,74,61,62,70,74,61,71,60,62,70,60,71,60,61,71,70,74,71,70,60,74,61,70,60,61,62,74,62]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp97 : checkSel s97 = true := by decide +kernel
private def ch865 : List ℕ := [x152,x121,x122,x123,x124,x125,x126,x127,x128,x129,x130]
private def x153 : ℕ := (mkW 725970475843855347 1085086035221422079)
private def ch866 : List ℕ := [x121,x122,x123,x124,x125,x126,x127,x128,x129,x130,x153]
private def s98 : List ℕ := rep60 [15,15,21,21,21,41,41,37,37,29,29,29,15,15,21,41,41,37,37,29] ++ rep60 [74,62,74,71,70,74,71,71,62,74,62,70,71,70,62,62,70,74,70,71]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp98 : checkSel s98 = true := by decide +kernel
private def x154 : ℕ := (mkW 19211766672261128 0)
private def ch867 : List ℕ := [x121,x122,x154,x123,x124,x125,x126,x127,x128,x129,x130]
private def x155 : ℕ := (mkW 57633240663658508 1152888381819289615)
private def ch868 : List ℕ := [x121,x122,x123,x124,x155,x125,x126,x127,x128,x129,x130]
private def x156 : ℕ := 229376
private def ch869 : List ℕ := [x156,x121,x122,x123,x124,x125,x126,x127,x128,x129,x130]
private def x157 : ℕ := (mkW 100281098741202956 1080865972186767375)
private def ch870 : List ℕ := [x121,x122,x123,x124,x125,x126,x157,x127,x128,x129,x130]
private def s99 : List ℕ := rep60 [4,4,8,8,8,45,45,48,48,25,25,25,4,4,8,45,45,48,48,25] ++ rep60 [60,66,60,72,70,60,72,72,66,60,66,70,72,70,66,66,70,60,70,72]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp99 : checkSel s99 = true := by decide +kernel
private def x158 : ℕ := (mkW 104786897928700462 1148452968555839503)
private def ch871 : List ℕ := [x121,x122,x123,x124,x125,x126,x158,x127,x128,x129,x130]
private def x159 : ℕ := (mkW 345881836347661324 1080865972184915727)
private def ch872 : List ℕ := [x121,x122,x123,x124,x125,x126,x127,x159,x128,x129,x130]
private def x160 : ℕ := (mkW 139653611524 0)
private def ch873 : List ℕ := [x160,x121,x122,x124,x125,x126,x127,x129,x130]
private def s100 : List ℕ := [48,48,18,18,4,4,4,21,21,21,8,8,8,8,45,45,25,25,25,13,13,52,52,52,29,29,29,29,48,48,48,48,18,18,18,18,4,4,4,21,21,21,8,8,45,45,45,45,25,25,25,13,13,13,13,52,52,52,29,29,66,72,66,74,66,60,61,72,70,74,72,70,60,61,72,60,66,70,60,60,74,72,74,61,66,70,74,61,70,60,74,61,72,70,60,61,72,70,74,66,60,61,66,74,66,70,74,61,72,74,61,66,72,70,61,66,70,60,72,60]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp100 : checkSel s100 = true := by decide +kernel
private def ch874 : List ℕ := [x160,x121,x122,x123,x124,x125,x126,x127,x128,x129,x130]
private def x161 : ℕ := (mkW 451838958822425676 1080865989299765263)
private def ch875 : List ℕ := [x121,x122,x123,x124,x125,x126,x127,x128,x161,x129,x130]
private def x162 : ℕ := 2061584302080
private def ch876 : List ℕ := [x162,x121,x122,x124,x125,x126,x127,x128,x130]
private def ch877 : List ℕ := [x162,x121,x122,x123,x124,x125,x126,x127,x128,x129,x130]
private def x163 : ℕ := (mkW 596262924584159372 1080899077761368079)
private def ch878 : List ℕ := [x121,x122,x123,x124,x125,x126,x127,x128,x129,x163,x130]
private def x164 : ℕ := (mkW 740641381396709580 1085088096805945599)
private def ch879 : List ℕ := [x121,x122,x123,x124,x125,x126,x127,x128,x129,x130,x164]
private def x165 : ℕ := (mkW 138702293425377288 72022409699385344)
private def ch880 : List ℕ := [x121,x122,x123,x124,x125,x126,x165,x127,x128,x129,x130]
private def x166 : ℕ := 67553994410557440
private def ch881 : List ℕ := [x166,x121,x122,x123,x125,x127,x128,x129,x130]
private def s101 : List ℕ := [13,13,15,15,18,18,18,0,0,0,4,4,4,4,34,34,41,41,41,37,37,25,25,25,29,29,29,29,13,13,13,13,15,15,15,15,18,18,18,0,0,0,4,4,34,34,34,34,41,41,41,37,37,37,37,25,25,25,29,29,74,60,74,62,74,67,66,60,61,62,60,61,67,66,60,67,74,61,67,67,62,60,62,66,74,61,62,66,61,67,62,66,60,61,67,66,60,61,62,74,67,66,74,62,74,61,62,66,60,62,66,74,60,61,66,74,61,67,60,67]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp101 : checkSel s101 = true := by decide +kernel
private def ch882 : List ℕ := [x166,x121,x122,x123,x124,x125,x126,x127,x128,x129,x130]
private def x167 : ℕ := (mkW 143208092612874794 72055411657670656)
private def ch883 : List ℕ := [x121,x122,x123,x124,x125,x126,x167,x127,x128,x129,x130]
private def x168 : ℕ := (mkW 38421334337785856 0)
private def ch884 : List ℕ := [x121,x122,x123,x168,x125,x126,x128,x129,x130]
private def ch885 : List ℕ := [x121,x122,x123,x168,x124,x125,x126,x127,x128,x129,x130]
private def x169 : ℕ := (mkW 345881696694049800 72022409697304320)
private def ch886 : List ℕ := [x121,x122,x123,x124,x125,x126,x127,x169,x128,x129,x130]
private def x170 : ℕ := (mkW 490260293160211532 72022426812153856)
private def ch887 : List ℕ := [x121,x122,x123,x124,x125,x126,x127,x128,x170,x129,x130]
private def x171 : ℕ := (mkW 634684119268333704 72057576858058752)
private def ch888 : List ℕ := [x121,x122,x123,x124,x125,x126,x127,x128,x129,x171,x130]
private def x172 : ℕ := 4222124650659840
private def ch889 : List ℕ := [x172,x121,x122,x123,x125,x126,x127,x128,x129]
private def s102 : List ℕ := [37,37,34,34,41,41,41,25,25,25,29,29,29,29,15,15,18,18,18,13,13,0,0,0,4,4,4,4,37,37,37,37,34,34,34,34,41,41,41,25,25,25,29,29,15,15,15,15,18,18,18,13,13,13,13,0,0,0,4,4,67,62,67,60,67,74,61,62,66,60,62,66,74,61,62,74,67,66,74,74,60,62,60,61,67,66,60,61,66,74,60,61,62,66,74,61,62,66,60,67,74,61,67,60,67,66,60,61,62,60,61,67,62,66,61,67,66,74,62,74]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp102 : checkSel s102 = true := by decide +kernel
private def ch890 : List ℕ := [x172,x121,x122,x123,x124,x125,x126,x127,x128,x129,x130]
private def x173 : ℕ := (mkW 779062576080883912 72022409667674352)
private def ch891 : List ℕ := [x121,x122,x123,x124,x125,x126,x127,x128,x129,x130,x173]
private def x174 : ℕ := (mkW 81069192415330304 0)
private def ch892 : List ℕ := [x121,x122,x123,x124,x174,x127,x128,x129,x130]
private def ch893 : List ℕ := [x121,x122,x123,x124,x174,x126,x127,x128,x129,x130]
private def s103 : List ℕ := rep60 [13,34,34,25,25,25,15,0,0,37,37,18,18,4,4,4,13,13,13,34,34,25,15,15,15,0,0,37,37,18,18,4] ++ rep60 [60,60,67,60,62,66,62,60,62,62,67,67,66,60,67,66,62,67,66,62,66,67,60,67,66,67,66,60,66,60,62,62]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp103 : checkSel s103 = true := by decide +kernel
private def ch894 : List ℕ := [x121,x122,x123,x124,x174,x125,x126,x127,x128,x129,x130]
private def x175 : ℕ := (mkW 85574991602827810 67586996435935232)
private def ch895 : List ℕ := [x121,x122,x123,x124,x125,x126,x175,x127,x128,x129,x130]
private def x176 : ℕ := 31457280
private def ch896 : List ℕ := [x176,x121,x122,x123,x124,x126,x128,x129,x130]
private def ch897 : List ℕ := [x176,x121,x122,x123,x124,x125,x126,x127,x128,x129,x130]
private def x177 : ℕ := (mkW 407739122437118976 33554176)
private def ch898 : List ℕ := [x121,x122,x123,x124,x125,x126,x127,x177,x128,x129,x130]
private def x178 : ℕ := (mkW 513696384565494852 17179860992)
private def ch899 : List ℕ := [x121,x122,x123,x124,x125,x126,x127,x128,x178,x129,x130]
private def s104 : List ℕ := rep60 [0,0,8,8,8,34,34,37,37,45,45,45,0,0,8,34,34,37,37,45] ++ rep60 [60,63,60,71,72,60,71,71,63,60,63,72,71,72,63,63,72,60,72,71]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp104 : checkSel s104 = true := by decide +kernel
private def x179 : ℕ := (mkW 658120210673617024 35167225765888)
private def ch900 : List ℕ := [x121,x122,x123,x124,x125,x126,x127,x128,x129,x179,x130]
private def s105 : List ℕ := rep60 [4,4,0,0,0,45,45,48,48,25,25,25,4,4,0,45,45,48,48,25] ++ rep60 [60,66,60,63,62,60,63,63,66,60,66,62,63,62,66,66,62,60,62,63]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp105 : checkSel s105 = true := by decide +kernel
private def x180 : ℕ := 1835008
private def ch901 : List ℕ := [x180,x121,x122,x123,x124,x125,x126,x127,x128,x129,x130]
private def x181 : ℕ := (mkW 802498667486167232 4222124684206320)
private def ch902 : List ℕ := [x121,x122,x123,x124,x125,x126,x127,x128,x129,x130,x181]
private def s106 : List ℕ := rep60 [0,0,8,8,8,34,34,37,37,25,25,25,0,0,8,34,34,37,37,25] ++ rep60 [60,62,60,71,70,60,71,71,62,60,62,70,71,70,62,62,70,60,70,71]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp106 : checkSel s106 = true := by decide +kernel
private def x182 : ℕ := (mkW 412244921624616482 67586996433854208)
private def ch903 : List ℕ := [x121,x122,x123,x124,x125,x126,x127,x182,x128,x129,x130]
private def x183 : ℕ := 16642998272
private def ch904 : List ℕ := [x183,x121,x122,x123,x124,x125,x127,x129,x130]
private def ch905 : List ℕ := [x183,x121,x122,x123,x124,x125,x126,x127,x128,x129,x130]
private def x184 : ℕ := (mkW 518202183752992358 67586996905705472)
private def ch906 : List ℕ := [x121,x122,x123,x124,x125,x126,x127,x128,x184,x129,x130]
private def x185 : ℕ := 32985348833280
private def ch907 : List ℕ := [x185,x121,x122,x123,x124,x125,x127,x128,x130]
private def s107 : List ℕ := [13,13,18,18,15,15,15,4,4,4,0,0,0,0,45,45,52,52,52,48,48,25,25,25,29,29,29,29,13,13,13,13,18,18,18,18,15,15,15,4,4,4,0,0,45,45,45,45,52,52,52,48,48,48,48,25,25,25,29,29,74,60,74,66,74,63,62,60,61,66,60,61,63,62,60,63,74,61,63,63,66,60,66,62,74,61,66,62,61,63,66,62,60,61,63,62,60,61,66,74,63,62,74,66,74,61,66,62,60,66,62,74,60,61,62,74,61,63,60,63]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp107 : checkSel s107 = true := by decide +kernel
private def ch908 : List ℕ := [x185,x121,x122,x123,x124,x125,x126,x127,x128,x129,x130]
private def x186 : ℕ := (mkW 662626009861114530 67589178245775360)
private def ch909 : List ℕ := [x121,x122,x123,x124,x125,x126,x127,x128,x129,x186,x130]
private def x187 : ℕ := (mkW 807004466673664738 71809121054884080)
private def ch910 : List ℕ := [x121,x122,x123,x124,x125,x126,x127,x128,x129,x130,x187]
private def x188 : ℕ := (mkW 288230385014277120 0)
private def ch911 : List ℕ := [x121,x122,x123,x124,x125,x126,x188,x129,x130]
private def ch912 : List ℕ := [x121,x122,x123,x124,x125,x126,x188,x127,x128,x129,x130]
private def x189 : ℕ := (mkW 471066737157676100 17177779968)
private def ch913 : List ℕ := [x121,x122,x123,x124,x125,x126,x127,x128,x189,x129,x130]
private def x190 : ℕ := (mkW 18210669725696 0)
private def ch914 : List ℕ := [x190,x121,x122,x123,x124,x125,x126,x128,x130]
private def s108 : List ℕ := [48,48,45,45,52,52,52,25,25,25,29,29,29,29,18,18,21,21,21,13,13,4,4,4,8,8,8,8,48,48,48,48,45,45,45,45,52,52,52,25,25,25,29,29,18,18,18,18,21,21,21,13,13,13,13,4,4,4,8,8,72,66,72,60,72,74,61,66,70,60,66,70,74,61,66,74,72,70,74,74,60,66,60,61,72,70,60,61,70,74,60,61,66,70,74,61,66,70,60,72,74,61,72,60,72,70,60,61,66,60,61,72,66,70,61,72,70,74,66,74]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp108 : checkSel s108 = true := by decide +kernel
private def ch915 : List ℕ := [x190,x121,x122,x123,x124,x125,x126,x127,x128,x129,x130]
private def x191 : ℕ := (mkW 903702737610349696 35167223684864)
private def ch916 : List ℕ := [x121,x122,x123,x124,x125,x126,x127,x128,x129,x130,x191]
private def x192 : ℕ := (mkW 1048099405092625600 4222124683960304)
private def ch917 : List ℕ := [x121,x122,x123,x124,x125,x126,x127,x128,x129,x130,x192]
private def x193 : ℕ := (mkW 1009678210408451268 35184338534400)
private def ch918 : List ℕ := [x121,x122,x123,x124,x125,x126,x127,x128,x129,x130,x193]
private def x194 : ℕ := (mkW 144396667482275904 0)
private def ch919 : List ℕ := [x121,x122,x123,x124,x125,x126,x194,x127,x129]
private def s109 : List ℕ := [37,37,15,15,0,0,0,21,21,21,8,8,8,8,34,34,25,25,25,13,13,41,41,41,29,29,29,29,37,37,37,37,15,15,15,15,0,0,0,21,21,21,8,8,34,34,34,34,25,25,25,13,13,13,13,41,41,41,29,29,62,71,62,74,62,60,61,71,70,74,71,70,60,61,71,60,62,70,60,60,74,71,74,61,62,70,74,61,70,60,74,61,71,70,60,61,71,70,74,62,60,61,62,74,62,70,74,61,71,74,61,62,71,70,61,62,70,60,71,60]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp109 : checkSel s109 = true := by decide +kernel
private def ch920 : List ℕ := [x121,x122,x123,x124,x125,x126,x194,x127,x128,x129,x130]
private def x195 : ℕ := (mkW 1009659999738725572 4222141798809840)
private def ch921 : List ℕ := [x121,x122,x123,x124,x125,x126,x127,x128,x129,x130,x195]
private def x196 : ℕ := (mkW 577032807588561024 0)
private def ch922 : List ℕ := [x121,x122,x123,x124,x125,x126,x127,x128,x196]
private def ch923 : List ℕ := [x121,x122,x123,x124,x125,x126,x127,x128,x196,x129,x130]
private def x197 : ℕ := (mkW 721447685740562624 4257291844714736)
private def ch924 : List ℕ := [x121,x122,x123,x124,x125,x126,x127,x128,x129,x130,x197]
private def x198 : ℕ := (mkW 1152886303021326062 1152675093239799807)
private def ch925 : List ℕ := [x121,x122,x123,x124,x125,x126,x127,x128,x129,x130,x198]
private def x199 : ℕ := (mkW 1148380503833828556 72057594037919744)
private def ch926 : List ℕ := [x121,x122,x123,x124,x125,x126,x127,x128,x129,x130,x199]
private def x200 : ℕ := (mkW 1133709598280974323 72055532453396464)
private def ch927 : List ℕ := [x121,x122,x123,x124,x125,x126,x127,x128,x129,x130,x200]
private def x201 : ℕ := (mkW 1095288403596799991 1080899094941007871)
private def ch928 : List ℕ := [x121,x122,x123,x124,x125,x126,x127,x128,x129,x130,x201]
private def x202 : ℕ := (mkW 1071852312191516671 1152921504573300735)
private def ch929 : List ℕ := [x121,x122,x123,x124,x125,x126,x127,x128,x129,x130,x202]
private def x203 : ℕ := (mkW 1067346513004019165 1085334508204457983)
private def ch930 : List ℕ := [x121,x122,x123,x124,x125,x126,x127,x128,x129,x130,x203]
private def x204 : ℕ := (mkW 826251574585058303 1152921504575381759)
private def ch931 : List ℕ := [x121,x122,x123,x124,x125,x126,x127,x128,x129,x130,x204]
private def x205 : ℕ := (mkW 720294312456682427 1152921487460532223)
private def ch932 : List ℕ := [x121,x122,x123,x124,x125,x126,x127,x128,x129,x205,x130]
private def x206 : ℕ := (mkW 575870486348560255 1152886337414627327)
private def ch933 : List ℕ := [x121,x122,x123,x124,x125,x126,x127,x128,x206,x129,x130]
private def x207 : ℕ := (mkW 431492029536010047 1148699379954351887)
private def ch934 : List ℕ := [x121,x122,x123,x124,x125,x126,x127,x207,x128,x129,x130]
private def ch935 : List ℕ := [x132,x123,x124,x125,x126,x127,x128,x129,x130]
private def ch936 : List ℕ := [x121,x132,x123,x124,x125,x126,x127,x128,x129,x130]
private def ch937 : List ℕ := [x122,x132,x123,x124,x125,x126,x127,x128,x129,x130]
private def ch938 : List ℕ := [x122,x123,x135,x125,x126,x127,x128,x129,x130]
private def s110 : List ℕ := [13,18,18,18,15,15,15,21,21,21,21,34,41,37,45,52,48,25,29,34,41,41,37,37,37,45,52,52,48,48,48,25,25,29,29,29,13,13,13,13,13,13,13,18,18,18,18,18,15,15,15,15,15,21,21,21,21,34,34,34,74,74,67,66,74,63,62,74,71,72,70,67,74,67,63,74,67,66,74,71,67,71,71,63,62,72,63,72,63,72,66,62,70,66,62,70,67,71,63,72,66,62,70,71,63,72,62,70,67,71,72,66,70,67,63,66,62,74,63,72]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp110 : checkSel s110 = true := by decide +kernel
private def ch939 : List ℕ := [x122,x123,x124,x137,x126,x127,x128,x129,x130]
private def x208 : ℕ := (mkW 85610193188348723 67833407769436160)
private def ch940 : List ℕ := [x121,x122,x123,x124,x125,x208,x127,x128,x129,x130]
private def s111 : List ℕ := [13,13,34,34,25,25,25,41,41,41,29,29,29,29,15,15,0,0,0,37,37,18,18,18,4,4,4,4,13,13,13,13,34,34,34,34,25,25,25,41,41,41,29,29,15,15,15,15,0,0,0,37,37,37,37,18,18,18,4,4,60,74,60,67,60,62,66,74,61,67,74,61,62,66,74,62,60,61,62,62,67,74,67,66,60,61,67,66,61,62,67,66,74,61,62,66,74,61,67,60,62,66,60,67,60,61,67,66,74,67,66,60,74,61,66,60,61,62,74,62]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp111 : checkSel s111 = true := by decide +kernel
private def ch941 : List ℕ := [x122,x123,x124,x125,x126,x208,x127,x128,x129,x130]
private def ch942 : List ℕ := [x121,x122,x123,x124,x125,x126,x208,x127,x128,x129,x130]
private def b943 : List Packed := [((25, 13, 61, 60), (mkW 3 33562624), 33562624),((37, 48, 71, 63), (mkW 2056 281612415664128), 281612415664128),((37, 48, 72, 67), (mkW 4224 281612415664128), 281612415664128),((37, 48, 67, 62), (mkW 132 281612415664128), 281612415664128),((37, 48, 66, 63), (mkW 72 281612415664128), 281612415664128),((15, 37, 70, 62), (mkW 1028 137438986240), 137438986240)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem v944 : b943.all (fun f => validQuad f.1) = true := by decide +kernel
private def x209 : ℕ := 17146314752
private def ch945 : List ℕ := [x209,x121,x122,x123,x124,x125,x126,x127,x129,x130]
private def hl946 : List (List ℕ) := [ch945]
private abbrev g947 := kidsL 9 ch942
private abbrev so948 (c : List ℕ) : Bool := Bool.rec (motive := fun _ => Bool) (!cut b943 9 c) true (hl946.contains c)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def c949 : CW (((g947).drop 0).all so948) := mchain c795 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sd950 : ¬live bopP uopP M60 10 ch942.toFinset := by
  apply Four.step_split b943 v944 8 ch942 (by decide +kernel) (by decide +kernel) hl946 c949.2
  intro c hc
  simp only [hl946, List.mem_cons, List.not_mem_nil, or_false] at hc
  subst hc
  exact MT s55 sp55 u111 ch945 5 4 nb112
private def ch951 : List ℕ := [x122,x123,x124,x125,x126,x127,x140,x129,x130]
private def s112 : List ℕ := [4,4,4,4,0,0,0,8,8,8,8,34,41,37,45,52,48,25,29,0,8,34,34,41,41,37,37,37,45,45,52,52,48,48,48,25,25,25,29,29,29,4,4,4,4,4,0,0,0,0,0,8,8,8,8,34,34,34,34,34,60,61,67,66,60,63,62,60,71,72,70,60,61,67,60,61,67,60,61,61,61,67,71,67,71,71,63,62,63,72,63,72,63,72,66,66,62,70,66,62,70,71,63,72,62,70,67,71,72,66,70,67,63,66,62,61,63,72,66,62]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp112 : checkSel s112 = true := by decide +kernel
private def ch952 : List ℕ := [x122,x123,x124,x125,x126,x127,x128,x140,x129,x130]
private def s113 : List ℕ := [45,45,45,34,34,34,25,25,25,25,0,37,4,48,8,0,0,37,37,37,4,4,48,48,48,8,8,8,45,45,45,45,45,34,34,34,34,34,25,25,25,25,0,0,0,0,0,37,37,37,37,4,4,4,4,4,48,48,48,48,60,63,72,60,67,71,60,62,66,70,60,63,60,63,60,63,62,62,67,71,67,66,67,66,72,72,71,70,62,67,66,71,70,63,62,66,72,70,63,67,72,71,67,66,72,71,70,60,66,72,70,63,62,72,71,70,60,62,71,70]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp113 : checkSel s113 = true := by decide +kernel
private def ch953 : List ℕ := [x122,x123,x124,x125,x126,x127,x128,x142,x130]
private def s114 : List ℕ := [13,15,15,15,18,18,18,21,21,21,21,45,52,48,34,41,37,25,29,45,52,52,48,48,48,34,41,41,37,37,37,25,25,29,29,29,13,13,13,13,13,13,13,15,15,15,15,15,18,18,18,18,18,21,21,21,21,45,45,45,74,74,63,62,74,67,66,74,72,71,70,63,74,63,67,74,63,62,74,72,63,72,72,67,66,71,67,71,67,71,62,66,70,62,66,70,63,72,67,71,62,66,70,72,67,71,66,70,63,72,71,62,70,63,67,62,66,74,67,71]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp114 : checkSel s114 = true := by decide +kernel
private def ch954 : List ℕ := [x121,x145,x124,x125,x126,x127,x128,x129,x130]
private def s115 : List ℕ := [13,13,18,18,15,15,21,21,21,4,4,0,8,34,41,37,45,52,48,4,0,0,8,8,8,34,34,41,41,41,37,37,45,45,52,52,52,48,48,13,13,13,13,13,18,18,18,18,18,15,15,15,15,15,21,21,21,21,4,4,74,60,74,67,74,63,74,71,72,60,61,60,60,60,74,67,60,74,67,67,61,63,61,71,72,67,71,61,67,71,71,63,63,72,61,63,72,63,72,61,67,71,63,72,60,61,71,63,72,60,61,67,71,72,60,61,67,63,74,71]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp115 : checkSel s115 = true := by decide +kernel
private def x210 : ℕ := (mkW 85610193188348723 1080863910602473471)
private def ch955 : List ℕ := [x121,x122,x123,x124,x126,x210,x127,x128,x129,x130]
private def ch956 : List ℕ := [x121,x123,x124,x125,x126,x210,x127,x128,x129,x130]
private def ch957 : List ℕ := [x121,x122,x123,x124,x125,x126,x210,x127,x128,x129,x130]
private def b958 : List Packed := [((37, 48, 63, 66), (mkW 72 281612415664128), 281612415664128),((37, 48, 67, 62), (mkW 132 281612415664128), 281612415664128),((37, 48, 72, 67), (mkW 4224 281612415664128), 281612415664128),((37, 48, 63, 71), (mkW 2056 281612415664128), 281612415664128),((37, 34, 70, 71), (mkW 3072 154618822656), 154618822656)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem v959 : b958.all (fun f => validQuad f.1) = true := by decide +kernel
private def x211 : ℕ := 31465216
private def ch960 : List ℕ := [x211,x121,x122,x123,x124,x125,x126,x128,x129,x130]
private def hl961 : List (List ℕ) := [ch960]
private abbrev g962 := kidsL 9 ch957
private abbrev so963 (c : List ℕ) : Bool := Bool.rec (motive := fun _ => Bool) (!cut b958 9 c) true (hl961.contains c)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def c964 : CW (((g962).drop 0).all so963) := mchain c949 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sd965 : ¬live bopP uopP M60 10 ch957.toFinset := by
  apply Four.step_split b958 v959 8 ch957 (by decide +kernel) (by decide +kernel) hl961 c964.2
  intro c hc
  simp only [hl961, List.mem_cons, List.not_mem_nil, or_false] at hc
  subst hc
  exact MT s68 sp68 u111 ch960 5 4 nb112
private def x212 : ℕ := (mkW 85610193188348723 1148450906971316223)
private def ch966 : List ℕ := [x121,x123,x124,x125,x212,x127,x128,x129,x130]
private def ch967 : List ℕ := [x121,x122,x123,x124,x125,x212,x127,x128,x129,x130]
private def ch968 : List ℕ := [x121,x123,x124,x125,x126,x212,x127,x128,x129,x130]
private def ch969 : List ℕ := [x121,x123,x124,x125,x126,x149,x128,x129,x130]
private def s116 : List ℕ := [4,4,4,0,0,0,8,8,8,8,34,37,45,48,25,34,34,37,37,37,45,45,48,48,48,25,25,25,4,4,4,4,4,0,0,0,0,0,8,8,8,8,34,34,34,34,34,37,37,37,37,45,45,45,45,45,48,48,48,48,60,67,66,60,63,62,60,71,72,70,60,67,60,67,60,67,71,71,63,62,63,72,63,72,66,66,62,70,71,63,72,62,70,67,71,72,66,70,67,63,66,62,63,72,66,62,70,60,72,66,70,67,71,66,62,70,60,71,62,70]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp116 : checkSel s116 = true := by decide +kernel
private def ch970 : List ℕ := [x121,x123,x124,x125,x126,x127,x149,x128,x129,x130]
private def ch971 : List ℕ := [x121,x123,x124,x125,x126,x127,x128,x129,x153]
private def s117 : List ℕ := [13,13,15,15,18,18,21,21,21,0,0,4,8,45,52,48,34,41,37,0,4,4,8,8,8,45,45,52,52,52,48,48,34,34,41,41,41,37,37,13,13,13,13,13,15,15,15,15,15,18,18,18,18,18,21,21,21,21,0,0,74,60,74,63,74,67,74,72,71,60,61,60,60,60,74,63,60,74,63,63,61,67,61,72,71,63,72,61,63,72,72,67,67,71,61,67,71,67,71,61,63,72,67,71,60,61,72,67,71,60,61,63,72,71,60,61,63,67,74,72]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp117 : checkSel s117 = true := by decide +kernel
private def ch972 : List ℕ := [x121,x122,x155,x125,x126,x127,x128,x129,x130]
private def s118 : List ℕ := [48,48,18,18,4,4,4,15,15,15,0,0,0,0,45,45,25,25,25,13,13,52,52,52,29,29,29,29,48,48,48,48,18,18,18,18,4,4,4,15,15,15,0,0,45,45,45,45,25,25,25,13,13,13,13,52,52,52,29,29,66,63,66,74,66,60,61,63,62,74,63,62,60,61,63,60,66,62,60,60,74,63,74,61,66,62,74,61,62,60,74,61,63,62,60,61,63,62,74,66,60,61,66,74,66,62,74,61,63,74,61,66,63,62,61,66,62,60,63,60]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp118 : checkSel s118 = true := by decide +kernel
private def ch973 : List ℕ := [x121,x122,x123,x155,x125,x126,x127,x128,x129,x130]
private def ch974 : List ℕ := [x121,x122,x124,x155,x125,x126,x127,x128,x129,x130]
private def ch975 : List ℕ := [x121,x122,x124,x126,x157,x127,x128,x129,x130]
private def s119 : List ℕ := [13,34,34,34,45,45,45,25,25,25,25,18,4,48,15,0,37,21,8,18,4,4,48,48,48,15,0,0,37,37,37,21,21,8,8,8,13,13,13,13,13,13,13,34,34,34,34,34,45,45,45,45,45,25,25,25,25,18,18,18,60,60,67,71,60,63,72,60,66,62,70,67,60,67,63,60,67,71,60,66,67,66,66,63,72,62,63,62,63,62,71,72,70,71,72,70,67,66,63,62,71,72,70,66,63,62,72,70,67,66,62,71,70,67,63,71,72,60,63,62]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp119 : checkSel s119 = true := by decide +kernel
private def ch976 : List ℕ := [x121,x122,x123,x124,x125,x126,x159,x128,x129,x130]
private def ch977 : List ℕ := [x121,x122,x124,x125,x126,x127,x159,x128,x129,x130]
private def s120 : List ℕ := [13,13,15,15,21,21,21,0,0,0,8,8,8,8,34,34,41,41,41,37,37,25,25,25,29,29,29,29,13,13,13,13,15,15,15,15,21,21,21,0,0,0,8,8,34,34,34,34,41,41,41,37,37,37,37,25,25,25,29,29,74,60,74,62,74,71,70,60,61,62,60,61,71,70,60,71,74,61,71,71,62,60,62,70,74,61,62,70,61,71,62,70,60,61,71,70,60,61,62,74,71,70,74,62,74,61,62,70,60,62,70,74,60,61,70,74,61,71,60,71]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp120 : checkSel s120 = true := by decide +kernel
private def ch978 : List ℕ := [x121,x122,x124,x125,x126,x127,x161,x129,x130]
private def ch979 : List ℕ := [x121,x122,x123,x124,x125,x126,x127,x161,x129,x130]
private def ch980 : List ℕ := [x121,x122,x124,x125,x126,x127,x128,x161,x129,x130]
private def ch981 : List ℕ := [x121,x122,x124,x125,x126,x127,x128,x163,x130]
private def ch982 : List ℕ := [x121,x122,x123,x125,x167,x127,x128,x129,x130]
private def s121 : List ℕ := [13,13,34,34,45,45,25,25,25,41,41,52,29,18,4,48,15,0,37,41,52,52,29,29,29,18,18,4,4,4,48,48,15,15,0,0,0,37,37,13,13,13,13,13,34,34,34,34,34,45,45,45,45,45,25,25,25,25,41,41,60,74,60,67,60,63,60,66,62,74,61,74,74,74,60,67,74,60,67,67,61,63,61,66,62,67,66,61,67,66,66,63,63,62,61,63,62,63,62,61,67,66,63,62,74,61,66,63,62,74,61,67,66,62,74,61,67,63,60,66]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp121 : checkSel s121 = true := by decide +kernel
private def ch983 : List ℕ := [x121,x122,x123,x125,x126,x169,x128,x129,x130]
private def ch984 : List ℕ := [x121,x122,x123,x124,x125,x126,x169,x128,x129,x130]
private def ch985 : List ℕ := [x121,x122,x123,x125,x126,x127,x169,x128,x129,x130]
private def ch986 : List ℕ := [x121,x122,x123,x124,x125,x126,x127,x170,x129,x130]
private def ch987 : List ℕ := [x121,x122,x123,x125,x126,x127,x128,x170,x129,x130]
private def s122 : List ℕ := [13,13,45,45,25,25,25,52,52,52,29,29,29,29,18,18,4,4,4,48,48,15,15,15,0,0,0,0,13,13,13,13,45,45,45,45,25,25,25,52,52,52,29,29,18,18,18,18,4,4,4,48,48,48,48,15,15,15,0,0,60,74,60,63,60,66,62,74,61,63,74,61,66,62,74,66,60,61,66,66,63,74,63,62,60,61,63,62,61,66,63,62,74,61,66,62,74,61,63,60,66,62,60,63,60,61,63,62,74,63,62,60,74,61,62,60,61,66,74,66]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp122 : checkSel s122 = true := by decide +kernel
private def ch988 : List ℕ := [x121,x122,x123,x125,x126,x127,x128,x129,x173]
private def ch989 : List ℕ := [x121,x122,x123,x124,x175,x127,x128,x129,x130]
private def ch990 : List ℕ := [x121,x122,x123,x124,x125,x175,x127,x128,x129,x130]
private def ch991 : List ℕ := [x121,x122,x123,x124,x126,x175,x127,x128,x129,x130]
private def ch992 : List ℕ := [x121,x122,x123,x124,x126,x177,x128,x129,x130]
private def s123 : List ℕ := [18,18,18,15,15,15,21,21,21,21,41,37,52,48,29,41,41,37,37,37,52,52,48,48,48,29,29,29,18,18,18,18,18,15,15,15,15,15,21,21,21,21,41,41,41,41,41,37,37,37,37,52,52,52,52,52,48,48,48,48,74,67,66,74,63,62,74,71,72,70,74,67,74,67,74,67,71,71,63,62,63,72,63,72,66,66,62,70,71,63,72,62,70,67,71,72,66,70,67,63,66,62,63,72,66,62,70,74,72,66,70,67,71,66,62,70,74,71,62,70]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp123 : checkSel s123 = true := by decide +kernel
private def ch993 : List ℕ := [x121,x122,x123,x124,x126,x127,x177,x128,x129,x130]
private def ch994 : List ℕ := [x121,x122,x123,x124,x126,x127,x128,x129,x181]
private def s124 : List ℕ := [13,45,45,45,34,34,34,25,25,25,25,15,0,37,18,4,48,21,8,15,0,0,37,37,37,18,4,4,48,48,48,21,21,8,8,8,13,13,13,13,13,13,13,45,45,45,45,45,34,34,34,34,34,25,25,25,25,15,15,15,60,60,63,72,60,67,71,60,62,66,70,63,60,63,67,60,63,72,60,62,63,62,62,67,71,66,67,66,67,66,72,71,70,72,71,70,63,62,67,66,72,71,70,62,67,66,71,70,63,62,66,72,70,63,67,72,71,60,67,66]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp124 : checkSel s124 = true := by decide +kernel
private def ch995 : List ℕ := [x121,x122,x123,x124,x125,x127,x184,x129,x130]
private def s125 : List ℕ := [52,52,52,41,41,41,29,29,29,29,0,37,4,48,8,0,0,37,37,37,4,4,48,48,48,8,8,8,52,52,52,52,52,41,41,41,41,41,29,29,29,29,0,0,0,0,0,37,37,37,37,4,4,4,4,4,48,48,48,48,61,63,72,61,67,71,61,62,66,70,61,63,61,63,61,63,62,62,67,71,67,66,67,66,72,72,71,70,62,67,66,71,70,63,62,66,72,70,63,67,72,71,67,66,72,71,70,61,66,72,70,63,62,72,71,70,61,62,71,70]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp125 : checkSel s125 = true := by decide +kernel
private def ch996 : List ℕ := [x121,x122,x123,x124,x125,x127,x128,x184,x129,x130]
private def ch997 : List ℕ := [x121,x122,x123,x124,x125,x127,x128,x186,x130]
private def s126 : List ℕ := [13,13,45,45,34,34,25,25,25,52,52,41,29,15,0,37,18,4,48,52,41,41,29,29,29,15,15,0,0,0,37,37,18,18,4,4,4,48,48,13,13,13,13,13,45,45,45,45,45,34,34,34,34,34,25,25,25,25,52,52,60,74,60,63,60,67,60,62,66,74,61,74,74,74,60,63,74,60,63,63,61,67,61,62,66,63,62,61,63,62,62,67,67,66,61,67,66,67,66,61,63,62,67,66,74,61,62,67,66,74,61,63,62,66,74,61,63,67,60,62]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp126 : checkSel s126 = true := by decide +kernel
private def ch998 : List ℕ := [x121,x122,x123,x124,x125,x126,x189,x129,x130]
private def ch999 : List ℕ := [x121,x122,x123,x124,x125,x126,x127,x189,x129,x130]
private def ch1000 : List ℕ := [x121,x122,x123,x124,x125,x126,x128,x189,x129,x130]
private def ch1001 : List ℕ := [x121,x122,x123,x124,x125,x126,x128,x130,x191]
private def ch1002 : List ℕ := [x121,x122,x123,x124,x125,x126,x127,x128,x130,x191]
private def ch1003 : List ℕ := [x121,x122,x123,x124,x125,x126,x128,x129,x130,x191]
private def ch1004 : List ℕ := [x121,x122,x123,x124,x125,x126,x127,x128,x129,x192]
private def s127 : List ℕ := [13,13,18,18,21,21,21,4,4,4,8,8,8,8,45,45,52,52,52,48,48,25,25,25,29,29,29,29,13,13,13,13,18,18,18,18,21,21,21,4,4,4,8,8,45,45,45,45,52,52,52,48,48,48,48,25,25,25,29,29,74,60,74,66,74,72,70,60,61,66,60,61,72,70,60,72,74,61,72,72,66,60,66,70,74,61,66,70,61,72,66,70,60,61,72,70,60,61,66,74,72,70,74,66,74,61,66,70,60,66,70,74,60,61,70,74,61,72,60,72]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp127 : checkSel s127 = true := by decide +kernel
private def ch1005 : List ℕ := [x121,x122,x123,x124,x125,x126,x128,x129,x130,x192]
private def ch1006 : List ℕ := [x121,x122,x123,x124,x125,x126,x127,x128,x130,x193]
private def ch1007 : List ℕ := [x121,x122,x123,x124,x125,x126,x127,x129,x130,x193]
private def ch1008 : List ℕ := [x121,x122,x123,x124,x125,x126,x127,x129,x195]
private def ch1009 : List ℕ := [x121,x122,x123,x124,x125,x126,x127,x128,x129,x195]
private def ch1010 : List ℕ := [x121,x122,x123,x124,x125,x126,x127,x129,x130,x195]
private def ch1011 : List ℕ := [x121,x122,x123,x124,x125,x126,x127,x128,x197]
private def ch1012 : List ℕ := [x121,x122,x123,x124,x125,x126,x127,x128,x129,x197]
private def ch1013 : List ℕ := [x121,x122,x123,x124,x125,x126,x127,x128,x130,x197]
private def ch1014 : List ℕ := [x122,x123,x124,x125,x126,x127,x128,x129,x130,x198]
private def ch1015 : List ℕ := [x121,x123,x124,x125,x126,x127,x128,x129,x130,x199]
private def ch1016 : List ℕ := [x121,x122,x124,x125,x126,x127,x128,x129,x130,x200]
private def ch1017 : List ℕ := [x121,x122,x123,x125,x126,x127,x128,x129,x130,x201]
private def s128 : List ℕ := [13,13,34,34,45,45,45,41,41,41,52,52,52,52,15,15,0,0,0,37,37,21,21,21,8,8,8,8,13,13,13,13,34,34,34,34,45,45,45,41,41,41,52,52,15,15,15,15,0,0,0,37,37,37,37,21,21,21,8,8,60,74,60,71,60,63,72,74,61,71,74,61,63,72,74,63,60,61,63,63,71,74,71,72,60,61,71,72,61,63,71,72,74,61,63,72,74,61,71,60,63,72,60,71,60,61,71,72,74,71,72,60,74,61,72,60,61,63,74,63]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp128 : checkSel s128 = true := by decide +kernel
private def ch1018 : List ℕ := [x121,x122,x123,x124,x126,x127,x128,x129,x130,x202]
private def ch1019 : List ℕ := [x121,x122,x123,x124,x125,x127,x128,x129,x130,x203]
private def ch1020 : List ℕ := [x121,x122,x123,x124,x125,x126,x128,x129,x130,x204]
private def ch1021 : List ℕ := [x121,x122,x123,x124,x125,x126,x127,x129,x205,x130]
private def ch1022 : List ℕ := [x121,x122,x123,x124,x125,x126,x127,x128,x206,x130]
private def s129 : List ℕ := [13,13,45,45,34,34,34,52,52,52,41,41,41,41,18,18,4,4,4,48,48,21,21,21,8,8,8,8,13,13,13,13,45,45,45,45,34,34,34,52,52,52,41,41,18,18,18,18,4,4,4,48,48,48,48,21,21,21,8,8,60,74,60,72,60,67,71,74,61,72,74,61,67,71,74,67,60,61,67,67,72,74,72,71,60,61,72,71,61,67,72,71,74,61,67,71,74,61,72,60,67,71,60,72,60,61,72,71,74,72,71,60,74,61,71,60,61,67,74,67]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp129 : checkSel s129 = true := by decide +kernel
private def ch1023 : List ℕ := [x121,x122,x123,x124,x125,x126,x127,x207,x128,x129]
private def ch1024 : List ℕ := [x121,x122,x145,x124,x125,x126,x127,x128,x129,x130]
private def b1025 : List Packed := [((0, 13, 62, 60), (mkW 5 8193), 8193),((0, 13, 63, 60), (mkW 9 8193), 8193),((0, 37, 63, 60), (mkW 9 137438953473), 137438953473),((0, 4, 63, 60), (mkW 9 17), 17),((0, 37, 63, 61), (mkW 10 137438953473), 137438953473),((0, 15, 63, 60), (mkW 9 32769), 32769)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem v1026 : b1025.all (fun f => validQuad f.1) = true := by decide +kernel
private def ch1027 : List ℕ := [x131,x145,x124,x125,x126,x127,x128,x129,x130]
private def ch1028 : List ℕ := [x122,x145,x135,x125,x126,x127,x128,x129,x130]
private def ch1029 : List ℕ := [x122,x145,x124,x137,x126,x127,x128,x129,x130]
private def ch1030 : List ℕ := [x122,x145,x124,x125,x126,x127,x128,x142,x130]
private def ch1031 : List ℕ := [x121,x145,x124,x126,x210,x127,x128,x129,x130]
private def x213 : ℕ := (mkW 104822099514221375 1080865972186775551)
private def ch1032 : List ℕ := [x121,x122,x124,x126,x213,x127,x128,x129,x130]
private def ch1033 : List ℕ := [x121,x122,x145,x125,x126,x127,x128,x129,x173]
private def ch1034 : List ℕ := [x121,x122,x145,x124,x126,x177,x128,x129,x130]
private def ch1035 : List ℕ := [x121,x122,x145,x124,x125,x127,x184,x129,x130]
private def s130 : List ℕ := [52,52,52,41,41,41,29,29,29,29,15,37,18,48,21,15,15,37,37,37,18,18,48,48,48,21,21,21,52,52,52,52,52,41,41,41,41,41,29,29,29,29,15,15,15,15,15,37,37,37,37,18,18,18,18,18,48,48,48,48,74,63,72,74,67,71,74,62,66,70,74,63,74,63,74,63,62,62,67,71,67,66,67,66,72,72,71,70,62,67,66,71,70,63,62,66,72,70,63,67,72,71,67,66,72,71,70,74,66,72,70,63,62,72,71,70,74,62,71,70]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp130 : checkSel s130 = true := by decide +kernel
private def hl1036 : List (List ℕ) := [ch1027,ch1028,ch1029,ch1030,ch1031,ch1032,ch1033,ch1034,ch1035]
private abbrev g1037 := kidsL 9 ch1024
private abbrev so1038 (c : List ℕ) : Bool := Bool.rec (motive := fun _ => Bool) (!cut b1025 9 c) true (hl1036.contains c)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def c1039 : CW (((g1037).drop 0).all so1038) := mchain c964 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sd1040 : ¬live bopP uopP M60 10 ch1024.toFinset := by
  apply Four.step_split b1025 v1026 8 ch1024 (by decide +kernel) (by decide +kernel) hl1036 c1039.2
  intro c hc
  simp only [hl1036, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact MT s88 sp88 u101 ch1027 6 3 nb102
  · exact MT s110 sp110 u293 ch1028 9 0 nb294
  · exact MT s127 sp127 u331 ch1029 8 1 nb332
  · exact MT s114 sp114 u293 ch1030 9 0 nb294
  · exact MT s100 sp100 u423 ch1031 8 1 nb424
  · exact MT s100 sp100 u423 ch1032 8 1 nb424
  · exact MT s108 sp108 u331 ch1033 8 1 nb332
  · exact MT s123 sp123 u484 ch1034 8 1 nb485
  · exact MT s130 sp130 u484 ch1035 8 1 nb485
private def ch1041 : List ℕ := [x121,x122,x123,x124,x125,x126,x149,x128,x129,x130]
private def b1042 : List Packed := [((8, 13, 60, 70), (mkW 1025 8448), 8448),((8, 0, 60, 71), (mkW 2049 257), 257),((8, 4, 60, 72), (mkW 4097 272), 272),((8, 13, 60, 71), (mkW 2049 8448), 8448),((8, 13, 60, 72), (mkW 4097 8448), 8448),((8, 21, 60, 70), (mkW 1025 2097408), 2097408)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem v1043 : b1042.all (fun f => validQuad f.1) = true := by decide +kernel
private def ch1044 : List ℕ := [x131,x123,x124,x125,x126,x149,x128,x129,x130]
private def ch1045 : List ℕ := [x122,x123,x135,x125,x126,x149,x128,x129,x130]
private def ch1046 : List ℕ := [x122,x123,x124,x137,x126,x149,x128,x129,x130]
private def ch1047 : List ℕ := [x122,x123,x124,x125,x126,x149,x128,x142,x130]
private def ch1048 : List ℕ := [x121,x123,x124,x126,x210,x149,x128,x129,x130]
private def ch1049 : List ℕ := [x121,x122,x124,x125,x126,x149,x128,x163,x130]
private def ch1050 : List ℕ := [x121,x122,x123,x125,x126,x149,x128,x129,x173]
private def x214 : ℕ := (mkW 412280123210137395 1080863910602473471)
private def ch1051 : List ℕ := [x121,x122,x123,x124,x126,x214,x128,x129,x130]
private def ch1052 : List ℕ := [x121,x122,x123,x124,x125,x149,x184,x129,x130]
private def hl1053 : List (List ℕ) := [ch1044,ch1045,ch1046,ch1047,ch1048,ch1049,ch1050,ch1051,ch1052]
private abbrev g1054 := kidsL 9 ch1041
private abbrev so1055 (c : List ℕ) : Bool := Bool.rec (motive := fun _ => Bool) (!cut b1042 9 c) true (hl1053.contains c)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def c1056 : CW (((g1054).drop 0).all so1055) := mchain c1039 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sd1057 : ¬live bopP uopP M60 10 ch1041.toFinset := by
  apply Four.step_split b1042 v1043 8 ch1041 (by decide +kernel) (by decide +kernel) hl1053 c1056.2
  intro c hc
  simp only [hl1053, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact MT s88 sp88 u101 ch1044 6 3 nb102
  · exact MT s110 sp110 u293 ch1045 9 0 nb294
  · exact MT s101 sp101 u331 ch1046 8 1 nb332
  · exact MT s114 sp114 u293 ch1047 9 0 nb294
  · exact MT s70 sp70 u423 ch1048 8 1 nb424
  · exact MT s102 sp102 u331 ch1049 8 1 nb332
  · exact MT s86 sp86 u331 ch1050 8 1 nb332
  · exact MT s70 sp70 u423 ch1051 8 1 nb424
  · exact MT s130 sp130 u484 ch1052 8 1 nb485
private def ch1058 : List ℕ := [x121,x122,x123,x124,x125,x126,x127,x184,x129,x130]
private def b1059 : List Packed := [((13, 29, 70, 74), (mkW 17408 536879104), 536879104),((52, 29, 61, 66), (mkW 66 4503600164241408), 4503600164241408),((13, 29, 62, 74), (mkW 16388 536879104), 536879104),((13, 29, 74, 66), (mkW 16448 536879104), 536879104),((41, 29, 61, 62), (mkW 6 2199560126464), 2199560126464),((25, 29, 61, 74), (mkW 16386 570425344), 570425344)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem v1060 : b1059.all (fun f => validQuad f.1) = true := by decide +kernel
private def ch1061 : List ℕ := [x122,x123,x124,x137,x126,x127,x184,x129,x130]
private def s131 : List ℕ := [13,13,15,15,21,21,21,0,0,0,8,8,8,8,34,34,41,41,41,37,37,45,45,45,52,52,52,52,13,13,13,13,15,15,15,15,21,21,21,0,0,0,8,8,34,34,34,34,41,41,41,37,37,37,37,45,45,45,52,52,74,60,74,63,74,71,72,60,61,63,60,61,71,72,60,71,74,61,71,71,63,60,63,72,74,61,63,72,61,71,63,72,60,61,71,72,60,61,63,74,71,72,74,63,74,61,63,72,60,63,72,74,60,61,72,74,61,71,60,71]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp131 : checkSel s131 = true := by decide +kernel
private def ch1062 : List ℕ := [x122,x123,x124,x125,x208,x127,x184,x129,x130]
private def s132 : List ℕ := [37,37,34,34,41,41,41,45,45,45,52,52,52,52,15,15,21,21,21,13,13,0,0,0,8,8,8,8,37,37,37,37,34,34,34,34,41,41,41,45,45,45,52,52,15,15,15,15,21,21,21,13,13,13,13,0,0,0,8,8,71,63,71,60,71,74,61,63,72,60,63,72,74,61,63,74,71,72,74,74,60,63,60,61,71,72,60,61,72,74,60,61,63,72,74,61,63,72,60,71,74,61,71,60,71,72,60,61,63,60,61,71,63,72,61,71,72,74,63,74]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp132 : checkSel s132 = true := by decide +kernel
private def x215 : ℕ := (mkW 518237385338513271 67833407769436160)
private def ch1063 : List ℕ := [x122,x123,x124,x125,x126,x127,x215,x129,x130]
private def ch1064 : List ℕ := [x121,x123,x124,x125,x126,x149,x184,x129,x130]
private def ch1065 : List ℕ := [x121,x122,x124,x126,x157,x127,x184,x129,x130]
private def ch1066 : List ℕ := [x121,x122,x124,x125,x126,x127,x184,x163,x130]
private def ch1067 : List ℕ := [x121,x122,x123,x125,x126,x127,x184,x129,x173]
private def s133 : List ℕ := [48,48,45,45,52,52,52,34,34,34,41,41,41,41,18,18,21,21,21,13,13,4,4,4,8,8,8,8,48,48,48,48,45,45,45,45,52,52,52,34,34,34,41,41,18,18,18,18,21,21,21,13,13,13,13,4,4,4,8,8,72,67,72,60,72,74,61,67,71,60,67,71,74,61,67,74,72,71,74,74,60,67,60,61,72,71,60,61,71,74,60,61,67,71,74,61,67,71,60,72,74,61,72,60,72,71,60,61,67,60,61,72,67,71,61,72,71,74,67,74]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp133 : checkSel s133 = true := by decide +kernel
private def ch1068 : List ℕ := [x121,x122,x123,x124,x174,x127,x184,x129,x130]
private def ch1069 : List ℕ := [x121,x122,x123,x124,x126,x127,x184,x129,x181]
private def hl1070 : List (List ℕ) := [ch1061,ch1062,ch1063,ch1064,ch1065,ch1066,ch1067,ch1068,ch1069]
private abbrev g1071 := kidsL 9 ch1058
private abbrev so1072 (c : List ℕ) : Bool := Bool.rec (motive := fun _ => Bool) (!cut b1059 9 c) true (hl1070.contains c)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def c1073 : CW (((g1071).drop 0).all so1072) := mchain c1056 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sd1074 : ¬live bopP uopP M60 10 ch1058.toFinset := by
  apply Four.step_split b1059 v1060 8 ch1058 (by decide +kernel) (by decide +kernel) hl1070 c1073.2
  intro c hc
  simp only [hl1070, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact MT s131 sp131 u331 ch1061 8 1 nb332
  · exact MT s132 sp132 u423 ch1062 8 1 nb424
  · exact MT s132 sp132 u423 ch1063 8 1 nb424
  · exact MT s116 sp116 u484 ch1064 8 1 nb485
  · exact MT s119 sp119 u293 ch1065 9 0 nb294
  · exact MT s132 sp132 u331 ch1066 8 1 nb332
  · exact MT s133 sp133 u331 ch1067 8 1 nb332
  · exact MT s103 sp103 u101 ch1068 6 3 nb102
  · exact MT s124 sp124 u293 ch1069 9 0 nb294
private def hl1075 : List (List ℕ) := [ch836,ch837,ch838,ch839,ch840,ch841,ch842,ch843,ch844,ch845,ch846,ch847,ch848,ch849,ch850,ch851,ch852,ch853,ch854,ch855,ch856,ch857,ch858,ch859,ch860,ch861,ch862,ch863,ch864,ch865,ch866,ch867,ch868,ch869,ch870,ch871,ch872,ch873,ch874,ch875,ch876,ch877,ch878,ch879,ch880,ch881,ch882,ch883,ch884,ch885,ch886,ch887,ch888,ch889,ch890,ch891,ch892,ch893,ch894,ch895,ch896,ch897,ch898,ch899,ch900,ch901,ch902,ch903,ch904,ch905,ch906,ch907,ch908,ch909,ch910,ch911,ch912,ch913,ch914,ch915,ch916,ch917,ch918,ch919,ch920,ch921,ch922,ch923,ch924,ch925,ch926,ch927,ch928,ch929,ch930,ch931,ch932,ch933,ch934,ch935,ch936,ch937,ch938,ch939,ch940,ch941,ch942,ch951,ch952,ch953,ch954,ch955,ch956,ch957,ch966,ch967,ch968,ch969,ch970,ch971,ch972,ch973,ch974,ch975,ch976,ch977,ch978,ch979,ch980,ch981,ch982,ch983,ch984,ch985,ch986,ch987,ch988,ch989,ch990,ch991,ch992,ch993,ch994,ch995,ch996,ch997,ch998,ch999,ch1000,ch1001,ch1002,ch1003,ch1004,ch1005,ch1006,ch1007,ch1008,ch1009,ch1010,ch1011,ch1012,ch1013,ch1014,ch1015,ch1016,ch1017,ch1018,ch1019,ch1020,ch1021,ch1022,ch1023,ch1024,ch1041,ch1058]
private abbrev g1076 := kidsL 10 r833
private abbrev so1077 (c : List ℕ) : Bool := Bool.rec (motive := fun _ => Bool) (!cut b834 10 c) true (hl1075.contains c)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def c1078 : CW ((((g1076).drop 0).take 24).all so1077) := mchain c1073 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def c1079 : CW ((((g1076).drop 24).take 24).all so1077) := mchain c1078 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def c1080 : CW ((((g1076).drop 48).take 24).all so1077) := mchain c1079 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def c1081 : CW ((((g1076).drop 72).take 24).all so1077) := mchain c1080 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def c1082 : CW ((((g1076).drop 96).take 24).all so1077) := mchain c1081 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def c1083 : CW ((((g1076).drop 120).take 24).all so1077) := mchain c1082 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def c1084 : CW ((((g1076).drop 144).take 24).all so1077) := mchain c1083 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def c1085 : CW ((((g1076).drop 168).take 24).all so1077) := mchain c1084 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def c1086 : CW (((g1076).drop 192).all so1077) := mchain c1085 (by decide +kernel)
private theorem p1087 : ((g1076).drop 168).all so1077 = true := all_next _ _ 168 24 c1085.2 c1086.2
private theorem p1088 : ((g1076).drop 144).all so1077 = true := all_next _ _ 144 24 c1084.2 p1087
private theorem p1089 : ((g1076).drop 120).all so1077 = true := all_next _ _ 120 24 c1083.2 p1088
private theorem p1090 : ((g1076).drop 96).all so1077 = true := all_next _ _ 96 24 c1082.2 p1089
private theorem p1091 : ((g1076).drop 72).all so1077 = true := all_next _ _ 72 24 c1081.2 p1090
private theorem p1092 : ((g1076).drop 48).all so1077 = true := all_next _ _ 48 24 c1080.2 p1091
private theorem p1093 : ((g1076).drop 24).all so1077 = true := all_next _ _ 24 24 c1079.2 p1092
private theorem p1094 : ((g1076).drop 0).all so1077 = true := all_next _ _ 0 24 c1078.2 p1093
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sd1095 : ¬live bopP uopP M60 11 r833.toFinset := by
  apply Four.step_split b834 v835 9 r833 (by decide +kernel) (by decide +kernel) hl1075 p1094
  intro c hc
  simp only [hl1075, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact MT s67 sp67 u75 ch836 8 2 nb76
  · exact MT s88 sp88 u101 ch837 6 4 nb102
  · exact MT s77 sp77 u111 ch838 5 5 nb112
  · exact MT s75 sp75 u111 ch839 5 5 nb112
  · exact MT s89 sp89 u111 ch840 5 5 nb112
  · exact MT s68 sp68 u111 ch841 5 5 nb112
  · exact MT s77 sp77 u111 ch842 5 5 nb112
  · exact MT s73 sp73 u75 ch843 8 2 nb76
  · exact MT s87 sp87 u111 ch844 5 5 nb112
  · exact MT s77 sp77 u111 ch845 5 5 nb112
  · exact MT s77 sp77 u111 ch846 5 5 nb112
  · exact MT s73 sp73 u75 ch847 8 2 nb76
  · exact MT s55 sp55 u111 ch848 5 5 nb112
  · exact MT s90 sp90 u111 ch849 5 5 nb112
  · exact MT s68 sp68 u111 ch850 5 5 nb112
  · exact MT s91 sp91 u111 ch851 5 5 nb112
  · exact MT s92 sp92 u111 ch852 5 5 nb112
  · exact MT s93 sp93 u37 ch853 9 1 nb38
  · exact MT s56 sp56 u111 ch854 5 5 nb112
  · exact MT s94 sp94 u111 ch855 5 5 nb112
  · exact MT s75 sp75 u111 ch856 5 5 nb112
  · exact MT s71 sp71 u75 ch857 8 2 nb76
  · exact MT s87 sp87 u111 ch858 5 5 nb112
  · exact MT s69 sp69 u75 ch859 8 2 nb76
  · exact MT s68 sp68 u111 ch860 5 5 nb112
  · exact MT s75 sp75 u111 ch861 5 5 nb112
  · exact MT s95 sp95 u111 ch862 5 5 nb112
  · exact MT s96 sp96 u111 ch863 5 5 nb112
  · exact MT s97 sp97 u37 ch864 9 1 nb38
  · exact MT s68 sp68 u111 ch865 5 5 nb112
  · exact MT s98 sp98 u111 ch866 5 5 nb112
  · exact MT s68 sp68 u111 ch867 5 5 nb112
  · exact MT s56 sp56 u111 ch868 5 5 nb112
  · exact MT s56 sp56 u111 ch869 5 5 nb112
  · exact MT s99 sp99 u111 ch870 5 5 nb112
  · exact MT s99 sp99 u111 ch871 5 5 nb112
  · exact MT s56 sp56 u111 ch872 5 5 nb112
  · exact MT s100 sp100 u37 ch873 9 1 nb38
  · exact MT s56 sp56 u111 ch874 5 5 nb112
  · exact MT s55 sp55 u111 ch875 5 5 nb112
  · exact MT s86 sp86 u37 ch876 9 1 nb38
  · exact MT s68 sp68 u111 ch877 5 5 nb112
  · exact MT s56 sp56 u111 ch878 5 5 nb112
  · exact MT s66 sp66 u111 ch879 5 5 nb112
  · exact MT s87 sp87 u111 ch880 5 5 nb112
  · exact MT s101 sp101 u37 ch881 9 1 nb38
  · exact MT s68 sp68 u111 ch882 5 5 nb112
  · exact MT s87 sp87 u111 ch883 5 5 nb112
  · exact MT s74 sp74 u37 ch884 9 1 nb38
  · exact MT s68 sp68 u111 ch885 5 5 nb112
  · exact MT s68 sp68 u111 ch886 5 5 nb112
  · exact MT s55 sp55 u111 ch887 5 5 nb112
  · exact MT s68 sp68 u111 ch888 5 5 nb112
  · exact MT s102 sp102 u37 ch889 9 1 nb38
  · exact MT s68 sp68 u111 ch890 5 5 nb112
  · exact MT s68 sp68 u111 ch891 5 5 nb112
  · exact MT s78 sp78 u75 ch892 8 2 nb76
  · exact MT s103 sp103 u101 ch893 6 4 nb102
  · exact MT s87 sp87 u111 ch894 5 5 nb112
  · exact MT s87 sp87 u111 ch895 5 5 nb112
  · exact MT s81 sp81 u75 ch896 8 2 nb76
  · exact MT s68 sp68 u111 ch897 5 5 nb112
  · exact MT s87 sp87 u111 ch898 5 5 nb112
  · exact MT s104 sp104 u111 ch899 5 5 nb112
  · exact MT s105 sp105 u111 ch900 5 5 nb112
  · exact MT s68 sp68 u111 ch901 5 5 nb112
  · exact MT s106 sp106 u111 ch902 5 5 nb112
  · exact MT s87 sp87 u111 ch903 5 5 nb112
  · exact MT s78 sp78 u75 ch904 8 2 nb76
  · exact MT s55 sp55 u111 ch905 5 5 nb112
  · exact MT s104 sp104 u111 ch906 5 5 nb112
  · exact MT s107 sp107 u37 ch907 9 1 nb38
  · exact MT s68 sp68 u111 ch908 5 5 nb112
  · exact MT s105 sp105 u111 ch909 5 5 nb112
  · exact MT s106 sp106 u111 ch910 5 5 nb112
  · exact MT s70 sp70 u37 ch911 9 1 nb38
  · exact MT s68 sp68 u111 ch912 5 5 nb112
  · exact MT s55 sp55 u111 ch913 5 5 nb112
  · exact MT s108 sp108 u37 ch914 9 1 nb38
  · exact MT s68 sp68 u111 ch915 5 5 nb112
  · exact MT s68 sp68 u111 ch916 5 5 nb112
  · exact MT s68 sp68 u111 ch917 5 5 nb112
  · exact MT s82 sp82 u111 ch918 5 5 nb112
  · exact MT s109 sp109 u37 ch919 9 1 nb38
  · exact MT s68 sp68 u111 ch920 5 5 nb112
  · exact MT s61 sp61 u111 ch921 5 5 nb112
  · exact MT s56 sp56 u121 ch922 6 4 nb122
  · exact MT s68 sp68 u111 ch923 5 5 nb112
  · exact MT s68 sp68 u111 ch924 5 5 nb112
  · exact MT s77 sp77 u111 ch925 5 5 nb112
  · exact MT s75 sp75 u111 ch926 5 5 nb112
  · exact MT s56 sp56 u111 ch927 5 5 nb112
  · exact MT s68 sp68 u111 ch928 5 5 nb112
  · exact MT s87 sp87 u111 ch929 5 5 nb112
  · exact MT s87 sp87 u111 ch930 5 5 nb112
  · exact MT s68 sp68 u111 ch931 5 5 nb112
  · exact MT s55 sp55 u111 ch932 5 5 nb112
  · exact MT s68 sp68 u111 ch933 5 5 nb112
  · exact MT s68 sp68 u111 ch934 5 5 nb112
  · exact MT s101 sp101 u135 ch935 8 2 nb136
  · exact MT s101 sp101 u157 ch936 8 2 nb158
  · exact MT s101 sp101 u207 ch937 8 2 nb208
  · exact MT s110 sp110 u293 ch938 9 1 nb294
  · exact MT s101 sp101 u331 ch939 8 2 nb332
  · exact MT s111 sp111 u362 ch940 8 2 nb363
  · exact MT s102 sp102 u423 ch941 8 2 nb424
  · exact sd950
  · exact MT s112 sp112 u499 ch951 9 1 nb500
  · exact MT s113 sp113 u526 ch952 8 2 nb527
  · exact MT s114 sp114 u293 ch953 9 1 nb294
  · exact MT s115 sp115 u583 ch954 9 1 nb584
  · exact MT s70 sp70 u423 ch955 8 2 nb424
  · exact MT s101 sp101 u362 ch956 8 2 nb363
  · exact sd965
  · exact MT s101 sp101 u606 ch966 8 2 nb607
  · exact MT s102 sp102 u664 ch967 8 2 nb665
  · exact MT s70 sp70 u664 ch968 8 2 nb665
  · exact MT s116 sp116 u484 ch969 8 2 nb485
  · exact MT s116 sp116 u526 ch970 8 2 nb527
  · exact MT s117 sp117 u583 ch971 9 1 nb584
  · exact MT s118 sp118 u135 ch972 8 2 nb136
  · exact MT s118 sp118 u207 ch973 8 2 nb208
  · exact MT s118 sp118 u157 ch974 8 2 nb158
  · exact MT s119 sp119 u293 ch975 9 1 nb294
  · exact MT s109 sp109 u362 ch976 8 2 nb363
  · exact MT s120 sp120 u423 ch977 8 2 nb424
  · exact MT s102 sp102 u135 ch978 8 2 nb136
  · exact MT s102 sp102 u157 ch979 8 2 nb158
  · exact MT s102 sp102 u207 ch980 8 2 nb208
  · exact MT s102 sp102 u331 ch981 8 2 nb332
  · exact MT s121 sp121 u583 ch982 9 1 nb584
  · exact MT s100 sp100 u135 ch983 8 2 nb136
  · exact MT s100 sp100 u157 ch984 8 2 nb158
  · exact MT s100 sp100 u207 ch985 8 2 nb208
  · exact MT s86 sp86 u362 ch986 8 2 nb363
  · exact MT s122 sp122 u423 ch987 8 2 nb424
  · exact MT s86 sp86 u331 ch988 8 2 nb332
  · exact MT s111 sp111 u135 ch989 8 2 nb136
  · exact MT s111 sp111 u157 ch990 8 2 nb158
  · exact MT s111 sp111 u207 ch991 8 2 nb208
  · exact MT s123 sp123 u484 ch992 8 2 nb485
  · exact MT s123 sp123 u526 ch993 8 2 nb527
  · exact MT s124 sp124 u293 ch994 9 1 nb294
  · exact MT s125 sp125 u484 ch995 8 2 nb485
  · exact MT s125 sp125 u526 ch996 8 2 nb527
  · exact MT s126 sp126 u583 ch997 9 1 nb584
  · exact MT s120 sp120 u664 ch998 8 2 nb665
  · exact MT s97 sp97 u664 ch999 8 2 nb665
  · exact MT s120 sp120 u664 ch1000 8 2 nb665
  · exact MT s109 sp109 u135 ch1001 8 2 nb136
  · exact MT s109 sp109 u207 ch1002 8 2 nb208
  · exact MT s109 sp109 u157 ch1003 8 2 nb158
  · exact MT s127 sp127 u423 ch1004 8 2 nb424
  · exact MT s100 sp100 u362 ch1005 8 2 nb363
  · exact MT s111 sp111 u423 ch1006 8 2 nb424
  · exact MT s102 sp102 u362 ch1007 8 2 nb363
  · exact MT s101 sp101 u664 ch1008 8 2 nb665
  · exact MT s101 sp101 u664 ch1009 8 2 nb665
  · exact MT s111 sp111 u664 ch1010 8 2 nb665
  · exact MT s70 sp70 u135 ch1011 8 2 nb136
  · exact MT s70 sp70 u157 ch1012 8 2 nb158
  · exact MT s70 sp70 u207 ch1013 8 2 nb208
  · exact MT s69 sp69 u724 ch1014 7 3 nb725
  · exact MT s73 sp73 u724 ch1015 7 3 nb725
  · exact MT s107 sp107 u764 ch1016 8 2 nb765
  · exact MT s128 sp128 u764 ch1017 8 2 nb765
  · exact MT s71 sp71 u724 ch1018 7 3 nb725
  · exact MT s67 sp67 u724 ch1019 7 3 nb725
  · exact MT s120 sp120 u764 ch1020 8 2 nb765
  · exact MT s111 sp111 u764 ch1021 8 2 nb765
  · exact MT s129 sp129 u764 ch1022 8 2 nb765
  · exact MT s101 sp101 u764 ch1023 8 2 nb765
  · exact sd1040
  · exact sd1057
  · exact sd1074
private def rootList : List (List ℕ) := [r798,r799,r800,r801,r802,r803,r804,r805,r806,r807,r808,r809,r810,r811,r812,r813,r814,r815,r816,r817,r818,r819,r820,r821,r822,r823,r824,r825,r826,r827,r828,r829,r830,r831,r832,r833]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem roots_no_live : ∀ l ∈ ROOTS, l.Nodup → ¬live bopP uopP M60 11 l.toFinset := by
  have hcov : ROOTS.all (fun l => rootList.contains l) = true := by decide +kernel
  intro l mem _
  have hm : l ∈ rootList := List.contains_iff_mem.mp (List.all_eq_true.mp hcov l mem)
  simp only [rootList, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact MT s55 sp55 u1 r798 7 4 nb2
  · exact MT s56 sp56 u1 r799 7 4 nb2
  · exact MT s57 sp57 u7 r800 7 4 nb8
  · exact MT s58 sp58 u7 r801 7 4 nb8
  · exact MT s59 sp59 u7 r802 7 4 nb8
  · exact MT s60 sp60 u11 r803 9 2 nb12
  · exact MT s61 sp61 u1 r804 7 4 nb2
  · exact MT s62 sp62 u7 r805 7 4 nb8
  · exact MT s63 sp63 u7 r806 7 4 nb8
  · exact MT s64 sp64 u7 r807 7 4 nb8
  · exact MT s65 sp65 u11 r808 9 2 nb12
  · exact MT s66 sp66 u1 r809 7 4 nb2
  · exact MT s67 sp67 u29 r810 8 3 nb30
  · exact MT s68 sp68 u1 r811 7 4 nb2
  · exact MT s69 sp69 u29 r812 8 3 nb30
  · exact MT s70 sp70 u37 r813 9 2 nb38
  · exact MT s71 sp71 u29 r814 8 3 nb30
  · exact MT s72 sp72 u1 r815 7 4 nb2
  · exact MT s73 sp73 u29 r816 8 3 nb30
  · exact MT s74 sp74 u37 r817 9 2 nb38
  · exact MT s75 sp75 u1 r818 7 4 nb2
  · exact MT s76 sp76 u7 r819 7 4 nb8
  · exact MT s77 sp77 u1 r820 7 4 nb2
  · exact MT s78 sp78 u75 r821 8 3 nb76
  · exact MT s79 sp79 u7 r822 7 4 nb8
  · exact MT s80 sp80 u87 r823 9 2 nb88
  · exact MT s81 sp81 u75 r824 8 3 nb76
  · exact MT s82 sp82 u1 r825 7 4 nb2
  · exact MT s83 sp83 u7 r826 7 4 nb8
  · exact MT s84 sp84 u11 r827 9 2 nb12
  · exact MT s85 sp85 u7 r828 7 4 nb8
  · exact MT s86 sp86 u37 r829 9 2 nb38
  · exact MT s87 sp87 u1 r830 7 4 nb2
  · exact MT s69 sp69 u75 r831 8 3 nb76
  · exact MT s73 sp73 u75 r832 8 3 nb76
  · exact sd1095

theorem refute_core (C : Circuit) (hF : ∀ g ∈ C.gates, okGateN g) (hs : C.size ≤ 11)
    (hrep : PEqualNP.Represents.Represents (fun u v : Fin 5 => (22660590 : ℕ).testBit (5 * u.val + v.val)) C) : False := by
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
end PEqualNP.Outside.V_meta_123979__k12.Search

namespace PEqualNP.Outside.V_meta_123979__k12.Witness
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit := ⟨[
  ⟨.or, [2, 9]⟩,
  ⟨.or, [3, 10]⟩,
  ⟨.or, [4, 10]⟩,
  ⟨.or, [5, 12]⟩,
  ⟨.or, [0, 6]⟩,
  ⟨.or, [8, 14]⟩,
  ⟨.or, [1, 7]⟩,
  ⟨.or, [8, 16]⟩,
  ⟨.and, [15, 13]⟩,
  ⟨.and, [17, 11]⟩,
  ⟨.or, [18, 19]⟩,
  ⟨.not, [20]⟩], 21⟩

theorem basis : FanInTwo circuit := by simp [FanInTwo, circuit]
theorem earlier : NestedCover.ReadsBack 10 circuit := by
  unfold NestedCover.ReadsBack NestedCover.gateAt
  decide +kernel
theorem table : PEqualNP.Represents.Represents (fun (i j : Fin 5) => Nat.testBit 22660590 (5 * i.val + j.val)) circuit := by
  unfold PEqualNP.Represents.Represents
  decide +kernel
end PEqualNP.Outside.V_meta_123979__k12.Witness

theorem PEqualNP.Outside.V_meta_123979__k12 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 22660590 (5 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C →
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 22660590 (5 * i.val + j.val)) C →
  12 ≤ C.size) := by
  refine ⟨⟨PEqualNP.Outside.V_meta_123979__k12.Witness.circuit, PEqualNP.Outside.V_meta_123979__k12.Witness.basis, PEqualNP.Outside.V_meta_123979__k12.Witness.earlier, by decide, PEqualNP.Outside.V_meta_123979__k12.Witness.table⟩, ?_⟩
  intro C fan _ represents
  by_contra h
  have size : C.size ≤ 11 := by omega
  apply PEqualNP.Outside.V_meta_123979__k12.Search.refute_core C _ size represents
  intro g hg
  obtain ⟨op, ar⟩ := fan g hg
  exact ⟨op, ar, by simp [PEqualNP.Outside.V_meta_123979__k12.Search.NT]⟩
