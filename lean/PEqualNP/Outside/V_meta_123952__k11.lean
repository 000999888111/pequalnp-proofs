import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_123952__k11.Search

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

def P : ℕ := 58
def M60 : ℕ := 288230376151711743
def P60 : ℕ := 288230376151711744
def M2 : ℕ := (72057594037927935 * 1152921504606846976 + 1152921504606846975)
def NGOAL : ℕ := (72057594037927935 * 1152921504606846976 + 864691128455135232)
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

def applyPerm (π : List ℕ) (x : ℕ) : ℕ :=
  enc ((π.map fun i => x.testBit i) ++ (π.map fun i => x.testBit (P + i)))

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

def rows2P : List (Fin 5 × Fin 5) := [(0,0), (0,0), (0,0), (0,0), (0,1), (0,1), (0,1), (0,3), (0,3), (0,3), (0,3), (1,1), (1,1), (1,1), (1,2), (1,2), (1,2), (1,2), (1,3), (1,3), (1,3), (1,3), (2,1), (2,1), (2,1), (2,2), (2,2), (2,2), (2,2), (2,3), (2,3), (2,3), (2,3), (3,0), (3,0), (3,0), (3,0), (3,1), (3,1), (3,1), (3,4), (3,4), (3,4), (3,4), (3,4), (4,0), (4,0), (4,0), (4,0), (4,2), (4,2), (4,2), (4,2), (4,4), (4,4), (4,4), (4,4), (4,4), (0,2), (0,4), (1,0), (2,0), (0,2), (0,4), (4,1), (0,2), (0,4), (3,3), (4,3), (1,0), (1,4), (4,1), (0,2), (1,0), (1,4), (3,2), (1,0), (1,4), (3,3), (4,3), (2,0), (2,4), (4,1), (0,2), (2,0), (2,4), (3,2), (2,0), (2,4), (3,3), (4,3), (1,0), (2,0), (3,2), (3,3), (3,2), (3,3), (4,1), (0,4), (1,4), (2,4), (3,2), (3,3), (1,0), (2,0), (4,1), (4,3), (0,2), (3,2), (4,1), (4,3), (0,4), (1,4), (2,4), (4,1), (4,3)]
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

def INP2P : List ℕ := [(2392812188340332 * 1152921504606846976 + 864691128455137279), (4512947623912961 * 1152921504606846976 + 4192256), (9025895703511042 * 1152921504606846976 + 8585740288), (288201499771008 * 1152921504606846976 + 35175782154240), (55837737022392592 * 1152921504606846976 + 288195191779622912), (26394873635331 * 1152921504606846976 + 527894430351375), (18612670278141968 * 1152921504606846976 + 962102048880), (424454513528868 * 1152921504606846976 + 296674625956593664), (37229551227240832 * 1152921504606846976 + 8056997760), (15764523145380936 * 1152921504606846976 + 855718014060855296)]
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
lemma hGOAL_eq : enc (rows2P.map (fun p => (22657483 : ℕ).testBit (5 * p.1.val + p.2.val))) = M60 := by decide +kernel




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
namespace Restriction

variable {β : Type} [DecidableEq β]

def abstractSearch (B : β → β → List β) (U : β → List β) (g : β) : Nat → List β → Bool
  | 0, A => A.contains g
  | k+1, A =>
    let go := fun z => (!A.contains z) && abstractSearch B U g k (z::A)
    abstractSearch B U g k A || A.any (fun a => A.any (fun b => (B a b).any go)) ||
      A.any (fun a => (U a).any go)

theorem abstract_complete {B : β → β → Finset β} {U : β → Finset β} {g : β}
    {L : β → β → List β} {M : β → List β}
    (binL : ∀ a b, ∀ z ∈ B a b, z ∈ L a b) (unL : ∀ a, ∀ z ∈ U a, z ∈ M a)
    (k : Nat) (A : List β) (h : build B U g k A.toFinset) :
    abstractSearch L M g k A = true := by
  induction k generalizing A with
  | zero => simpa [abstractSearch,build] using h
  | succ k ih =>
    simp only [abstractSearch,Bool.or_eq_true,List.any_eq_true,Bool.and_eq_true,Bool.not_eq_true']
    rcases h with old | ⟨a,ha,b,hb,_,z,hz,tail⟩ | ⟨a,ha,z,hz,tail⟩
    · exact Or.inl (Or.inl (ih A old))
    · by_cases mem : z ∈ A
      · have zmem : z ∈ A.toFinset := List.mem_toFinset.mpr mem
        exact Or.inl (Or.inl (ih A (by simpa [Finset.insert_eq_of_mem zmem] using tail)))
      · refine Or.inl (Or.inr ⟨a, List.mem_toFinset.mp ha,b,List.mem_toFinset.mp hb,z,?_,?_,?_⟩)
        · exact binL a b z hz
        · simpa using mem
        · apply ih; simpa using tail
    · by_cases mem : z ∈ A
      · have zmem : z ∈ A.toFinset := List.mem_toFinset.mpr mem
        exact Or.inl (Or.inl (ih A (by simpa [Finset.insert_eq_of_mem zmem] using tail)))
      · refine Or.inr ⟨a,List.mem_toFinset.mp ha,z,?_,?_,?_⟩
        · exact unL a z hz
        · simpa using mem
        · apply ih;simpa using tail

def availableB {ι : Type} (a b : Truth ι) := [conjunction a b,disjunction a b]
def availableU {ι : Type} (a : Truth ι) := [negation a]
lemma availB_ok {ι : Type} [Fintype ι] [DecidableEq ι] (a b : Truth ι) (z) (h : z ∈ binary a b) : z ∈ availableB a b := by simpa [binary,availableB] using h
lemma availU_ok {ι : Type} [Fintype ι] [DecidableEq ι] (a : Truth ι) (z) (h : z ∈ unary a) : z ∈ availableU a := by simpa [unary,availableU] using h

def four (k : Nat) : Truth (Fin 4) := fun i => k.testBit i.val

def inputs4 (a b : Nat) : List (Truth (Fin 4)) := [low,high,four a,four b]

private theorem no_3_56 : abstractSearch availableB availableU (four 3) 3 (inputs4 5 6) = false := by decide +kernel
private theorem no_3_59 : abstractSearch availableB availableU (four 3) 3 (inputs4 5 9) = false := by decide +kernel
private theorem no_3_106 : abstractSearch availableB availableU (four 3) 3 (inputs4 10 6) = false := by decide +kernel
private theorem no_3_109 : abstractSearch availableB availableU (four 3) 3 (inputs4 10 9) = false := by decide +kernel

theorem xor_needs_four {a b : Nat} (ha : a=5 ∨ a=10) (hb : b=6 ∨ b=9)
    {k : Nat} {A : Finset (Truth (Fin 4))} (hin : A ⊆ (inputs4 a b).toFinset)
    (h : build binary unary (four 3) k A) : 4 ≤ k := by
  by_contra! small
  have e := abstract_complete availB_ok availU_ok 3 (inputs4 a b)
    (build_mono (build_avail h hin) (by omega))
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> simp [no_3_56,no_3_59,no_3_106,no_3_109] at e

theorem face_bound (loc : Fin 4 → Nat) (bound : ∀ i, loc i < 2*P)
    (goal : restrictBits loc M60 = four 3)
    {a b : Nat} (ha : a=5 ∨ a=10) (hb : b=6 ∨ b=9)
    {k : Nat} {s : Finset Nat} (hin : avail (restrictBits loc) consts s ⊆ (inputs4 a b).toFinset)
    (hl : live bopP uopP M60 k s) : count (restrictBits loc) consts s + 4 ≤ k := by
  have nc : restrictBits loc M60 ∉ consts := by rw [goal]; decide +kernel
  obtain ⟨d, budget, abstract⟩ := boolean_gate_elimination loc bound nc hl
  rw [goal] at abstract
  have req := xor_needs_four ha hb hin abstract
  omega

end Restriction
namespace Restriction

structure Box4 where
  loc : Fin 4 → Nat
  mask : Nat
  s5 : Nat
  s10 : Nat
  s6 : Nat
  s9 : Nat

def Box4.Valid (f : Box4) : Prop := (∀ i, f.loc i < 2*P) ∧ restrictBits f.loc M60 = four 3 ∧
  restrictBits f.loc f.mask = high ∧ restrictBits f.loc f.s5 = four 5 ∧
  restrictBits f.loc f.s10 = four 10 ∧ restrictBits f.loc f.s6 = four 6 ∧ restrictBits f.loc f.s9 = four 9

instance (f : Box4) : Decidable f.Valid := by unfold Box4.Valid; infer_instance

def observed (f : Box4) (w : Nat) : Nat := Nat.land w f.mask

def cTest (f : Box4) (w : Nat) : Bool := (observed f w == 0) || (observed f w == f.mask)

def pickA (f : Box4) (ws : List Nat) : Nat × Nat :=
  if ws.any (fun w => observed f w == f.s10) then (10,f.s10) else (5,f.s5)

def pickB (f : Box4) (ws : List Nat) : Nat × Nat :=
  if ws.any (fun w => observed f w == f.s9) then (9,f.s9) else (6,f.s6)

def allows (f : Box4) (a b : Nat) (w : Nat) : Bool :=
  cTest f w || observed f w == a || observed f w == b

def blocks (f : Box4) (k : Nat) (ws : List Nat) : Bool :=
  Nat.blt k ((ws.filter (cTest f)).length+4) &&
    ws.all (allows f (pickA f ws).2 (pickB f ws).2)

theorem observed_val {f : Box4} (hf : f.Valid) {w v} (h : observed f w = v) :
    restrictBits f.loc w = restrictBits f.loc v := by
  funext i
  have hm := congrFun hf.2.2.1 i
  change f.mask.testBit (f.loc i) = true at hm
  subst v
  simp [observed,restrictBits,Nat.testBit_land,hm]

theorem const_sound {f : Box4} (hf : f.Valid) {w} (c : cTest f w = true) :
    restrictBits f.loc w ∈ consts := by
  rw [cTest,Bool.or_eq_true] at c
  rcases c with cz | co
  · have he := observed_val hf (beq_iff_eq.mp cz)
    have hz : restrictBits f.loc 0 = low := by funext i;simp [restrictBits,low]
    simp [consts,he,hz]
  · have he := observed_val hf (beq_iff_eq.mp co)
    simp [consts,he,hf.2.2.1]

theorem blocks_sound {f : Box4} (hf : f.Valid) {k ws} (nd : ws.Nodup)
    (hl : live bopP uopP M60 k ws.toFinset) : blocks f k ws = false := by
  cases h : blocks f k ws
  · rfl
  · exfalso
    obtain ⟨small,ok⟩ := Bool.and_eq_true_iff.mp h
    have cBound : (ws.filter (cTest f)).length ≤ count (restrictBits f.loc) consts ws.toFinset := by
      rw [← List.toFinset_card_of_nodup (nd.filter _)]
      apply Finset.card_le_card
      intro w hw
      obtain ⟨hm, hc⟩ := List.mem_filter.mp (List.mem_toFinset.mp hw)
      exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hm,const_sound hf hc⟩
    have aOK : (pickA f ws).1 = 5 ∨ (pickA f ws).1 = 10 := by unfold pickA;split <;> simp
    have bOK : (pickB f ws).1 = 6 ∨ (pickB f ws).1 = 9 := by unfold pickB;split <;> simp
    have aPr : restrictBits f.loc (pickA f ws).2 = four (pickA f ws).1 := by
      unfold pickA;split
      · exact hf.2.2.2.2.1
      · exact hf.2.2.2.1
    have bPr : restrictBits f.loc (pickB f ws).2 = four (pickB f ws).1 := by
      unfold pickB;split
      · exact hf.2.2.2.2.2.2
      · exact hf.2.2.2.2.2.1
    have constSub : consts ⊆ (inputs4 (pickA f ws).1 (pickB f ws).1).toFinset := by
      intro z hz
      simp only [consts, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> simp [inputs4]
    have inputSub : avail (restrictBits f.loc) consts ws.toFinset ⊆
        (inputs4 (pickA f ws).1 (pickB f ws).1).toFinset := by
      intro z hz
      rcases Finset.mem_union.mp hz with himg|hc
      · obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp himg
        have good := List.all_eq_true.mp ok w (List.mem_toFinset.mp hw)
        simp only [allows,Bool.or_eq_true,beq_iff_eq] at good
        rcases good with (c|a)|b
        · exact constSub (const_sound hf c)
        · have he := (observed_val hf a).trans aPr
          simp [inputs4,he]
        · have he := (observed_val hf b).trans bPr
          simp [inputs4,he]
      · exact constSub hc
    have necessary := face_bound f.loc hf.1 hf.2.1 aOK bOK inputSub hl
    have sk := Nat.blt_eq.mp small
    omega

theorem faces_sound {fs : List Box4} (ok : fs.all (fun f => decide f.Valid) = true)
    {k ws} (nd : ws.Nodup) (hl : live bopP uopP M60 k ws.toFinset) :
    fs.any (fun f => blocks f k ws) = false := by
  cases h : fs.any (fun f => blocks f k ws)
  · rfl
  · obtain ⟨f,hf,hb⟩ := List.any_eq_true.mp h
    have good : f.Valid := of_decide_eq_true (List.all_eq_true.mp ok f hf)
    rw [blocks_sound good nd hl] at hb
    contradiction

end Restriction
namespace Restriction

def cut1 (fs : List Box4) : Nat → List Nat → Bool :=
  Nat.rec (motive := fun _ => List Nat → Bool) reach1 (fun j rest ws =>
    Bool.rec (stepF (j+1) rest ws) false
      (Nat.ble (j+2) (len ws+1) && fs.any (fun f => blocks f (j+2) ws)))

def cut (fs : List Box4) : Nat → List Nat → Bool
  | 0, ws => isGoal ws
  | k+1, ws => cut1 fs k ws

theorem cut_complete (fs : List Box4) (ok : fs.all (fun f => decide f.Valid) = true) :
    ∀ k ws, ws.Nodup → live bopP uopP M60 k ws.toFinset → cut fs k ws = true := by
  intro k; induction k with
  | zero => intro ws hn h; simp [cut,isGoal_eq,singleton_list hn h]
  | succ k ih =>
    cases k with
    | zero => exact fun ws nd h => reach1_complete nd h
    | succ k =>
      intro ws nd h
      change Bool.rec (motive := fun _ => Bool) (stepF (k+1) (cut fs (k+1)) ws) false
        (Nat.ble (k+2) (len ws+1) && fs.any (fun f => blocks f (k+2) ws)) = true
      rw [faces_sound ok nd h, Bool.and_false]
      change stepF (k+1) (cut fs (k+1)) ws = true
      rw [stepF_eq,Bool.or_eq_true]
      by_cases hg : ws = [M60]
      · exact Or.inl (by simp [hg])
      · obtain ⟨c,hc,nc,lc⟩ := step_kidsL nd h hg
        exact Or.inr (List.any_eq_true.mpr ⟨c,hc,ih c nc lc⟩)

end Restriction
open Restriction
def boxes : List Box4 := [⟨![11,45,60,64],(17*1152921504606846976+35184372090880),(1*1152921504606846976+2048),(16*1152921504606846976+35184372088832),(1*1152921504606846976+35184372088832),(16*1152921504606846976+2048)⟩,
  ⟨![25,40,81,75],(2129920*1152921504606846976+1099545182208),(2097152*1152921504606846976+33554432),(32768*1152921504606846976+1099511627776),(2097152*1152921504606846976+1099511627776),(32768*1152921504606846976+33554432)⟩,
  ⟨![0,25,58,61],(2*1152921504606846976+288230376185266177),288230376151711745,(2*1152921504606846976+33554432),288230376185266176,(2*1152921504606846976+1)⟩,
  ⟨![18,33,60,67],(129*1152921504606846976+8590196736),(1*1152921504606846976+262144),(128*1152921504606846976+8589934592),(1*1152921504606846976+8589934592),(128*1152921504606846976+262144)⟩,
  ⟨![29,53,81,68],(2097408*1152921504606846976+9007199791611904),(2097152*1152921504606846976+536870912),(256*1152921504606846976+9007199254740992),(2097152*1152921504606846976+9007199254740992),(256*1152921504606846976+536870912)⟩,
  ⟨![4,53,59,64],(16*1152921504606846976+585467951558164496),576460752303423504,(16*1152921504606846976+9007199254740992),585467951558164480,(16*1152921504606846976+16)⟩,
  ⟨![37,49,75,64],(32784*1152921504606846976+563087392374784),(32768*1152921504606846976+137438953472),(16*1152921504606846976+562949953421312),(32768*1152921504606846976+562949953421312),(16*1152921504606846976+137438953472)⟩,
  ⟨![7,40,59,67],(128*1152921504606846976+576461851815051392),576460752303423616,(128*1152921504606846976+1099511627776),576461851815051264,(128*1152921504606846976+128)⟩,
  ⟨![11,53,70,64],(1040*1152921504606846976+9007199254743040),(1024*1152921504606846976+2048),(16*1152921504606846976+9007199254740992),(1024*1152921504606846976+9007199254740992),(16*1152921504606846976+2048)⟩,
  ⟨![7,49,58,68],(256*1152921504606846976+288793326105133184),288230376151711872,(256*1152921504606846976+562949953421312),288793326105133056,(256*1152921504606846976+128)⟩,
  ⟨![22,45,61,64],(18*1152921504606846976+35184376283136),(2*1152921504606846976+4194304),(16*1152921504606846976+35184372088832),(2*1152921504606846976+35184372088832),(16*1152921504606846976+4194304)⟩,
  ⟨![14,33,60,75],(32769*1152921504606846976+8589950976),(1*1152921504606846976+16384),(32768*1152921504606846976+8589934592),(1*1152921504606846976+8589934592),(32768*1152921504606846976+16384)⟩,
  ⟨![29,45,61,68],(258*1152921504606846976+35184908959744),(2*1152921504606846976+536870912),(256*1152921504606846976+35184372088832),(2*1152921504606846976+35184372088832),(256*1152921504606846976+536870912)⟩,
  ⟨![18,40,70,67],(1152*1152921504606846976+1099511889920),(1024*1152921504606846976+262144),(128*1152921504606846976+1099511627776),(1024*1152921504606846976+1099511627776),(128*1152921504606846976+262144)⟩,
  ⟨![4,49,58,64],(16*1152921504606846976+288793326105133072),288230376151711760,(16*1152921504606846976+562949953421312),288793326105133056,(16*1152921504606846976+16)⟩,
  ⟨![29,33,61,67],(130*1152921504606846976+9126805504),(2*1152921504606846976+536870912),(128*1152921504606846976+8589934592),(2*1152921504606846976+8589934592),(128*1152921504606846976+536870912)⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem validBoxes : boxes.all (fun f => decide f.Valid) = true := by decide +kernel
private def inw0 : Nat := (2392812188340332*1152921504606846976+864691128455137279)
private def inw1 : Nat := (4512947623912961*1152921504606846976+4192256)
private def inw2 : Nat := (9025895703511042*1152921504606846976+8585740288)
private def inw3 : Nat := (288201499771008*1152921504606846976+35175782154240)
private def inw4 : Nat := (55837737022392592*1152921504606846976+288195191779622912)
private def inw5 : Nat := (26394873635331*1152921504606846976+527894430351375)
private def inw6 : Nat := (18612670278141968*1152921504606846976+962102048880)
private def inw7 : Nat := (424454513528868*1152921504606846976+296674625956593664)
private def inw8 : Nat := (37229551227240832*1152921504606846976+8056997760)
private def inw9 : Nat := (15764523145380936*1152921504606846976+855718014060855296)
private def rsrc0 : List Nat := [inw0,inw1,inw2,inw3,inw5,inw6,inw7,inw8]
private def rsrc1 : List Nat := [inw0,inw1,inw2,inw4,inw5,inw6,inw7,inw8]
private def rsrc2 : List Nat := [inw0,inw3,inw4,inw5,inw6,inw7,inw8]
private def rsrc3 : List Nat := [inw0,inw1,inw3,inw4,inw5,inw6,inw7,inw8]
private def rsrc4 : List Nat := [inw0,inw2,inw3,inw4,inw5,inw6,inw7,inw8]
private def rsrc5 : List Nat := [inw1,inw2,inw3,inw4,inw5,inw6,inw7,inw8]
private def rsrc6 : List Nat := [inw0,inw1,inw2,inw3,inw4,inw5,inw6,inw7,inw8]
private def rsrc7 : List Nat := [inw0,inw1,inw2,inw3,inw5,inw6,inw7,inw9]
private def rsrc8 : List Nat := [inw0,inw1,inw2,inw4,inw5,inw6,inw7,inw9]
private def rsrc9 : List Nat := [inw0,inw3,inw4,inw5,inw6,inw7,inw9]
private def rsrc10 : List Nat := [inw0,inw1,inw3,inw4,inw5,inw6,inw7,inw9]
private def rsrc11 : List Nat := [inw0,inw2,inw3,inw4,inw5,inw6,inw7,inw9]
private def rsrc12 : List Nat := [inw1,inw2,inw3,inw4,inw5,inw6,inw7,inw9]
private def rsrc13 : List Nat := [inw0,inw1,inw2,inw3,inw4,inw5,inw6,inw7,inw9]
private def rsrc14 : List Nat := [inw0,inw1,inw2,inw3,inw5,inw6,inw8,inw9]
private def rsrc15 : List Nat := [inw0,inw1,inw2,inw4,inw5,inw6,inw8,inw9]
private def rsrc16 : List Nat := [inw0,inw3,inw4,inw5,inw6,inw8,inw9]
private def rsrc17 : List Nat := [inw0,inw1,inw3,inw4,inw5,inw6,inw8,inw9]
private def rsrc18 : List Nat := [inw0,inw2,inw3,inw4,inw5,inw6,inw8,inw9]
private def rsrc19 : List Nat := [inw1,inw2,inw3,inw4,inw5,inw6,inw8,inw9]
private def rsrc20 : List Nat := [inw0,inw1,inw2,inw3,inw4,inw5,inw6,inw8,inw9]
private def rsrc21 : List Nat := [inw0,inw1,inw2,inw3,inw5,inw7,inw8,inw9]
private def rsrc22 : List Nat := [inw0,inw1,inw2,inw4,inw5,inw7,inw8,inw9]
private def rsrc23 : List Nat := [inw0,inw3,inw4,inw5,inw7,inw8,inw9]
private def rsrc24 : List Nat := [inw0,inw1,inw3,inw4,inw5,inw7,inw8,inw9]
private def rsrc25 : List Nat := [inw0,inw2,inw3,inw4,inw5,inw7,inw8,inw9]
private def rsrc26 : List Nat := [inw1,inw2,inw3,inw4,inw5,inw7,inw8,inw9]
private def rsrc27 : List Nat := [inw0,inw1,inw2,inw3,inw4,inw5,inw7,inw8,inw9]
private def rsrc28 : List Nat := [inw0,inw1,inw2,inw3,inw6,inw7,inw8,inw9]
private def rsrc29 : List Nat := [inw0,inw1,inw2,inw4,inw6,inw7,inw8,inw9]
private def rsrc30 : List Nat := [inw0,inw3,inw4,inw6,inw7,inw8,inw9]
private def rsrc31 : List Nat := [inw0,inw1,inw3,inw4,inw6,inw7,inw8,inw9]
private def rsrc32 : List Nat := [inw0,inw2,inw3,inw4,inw6,inw7,inw8,inw9]
private def rsrc33 : List Nat := [inw1,inw2,inw3,inw4,inw6,inw7,inw8,inw9]
private def rsrc34 : List Nat := [inw0,inw1,inw2,inw3,inw4,inw6,inw7,inw8,inw9]
private def rsrc35 : List Nat := [inw0,inw1,inw2,inw3,inw5,inw6,inw7,inw8,inw9]
private def rsrc36 : List Nat := [inw0,inw1,inw2,inw4,inw5,inw6,inw7,inw8,inw9]
private def rsrc37 : List Nat := [inw0,inw3,inw4,inw5,inw6,inw7,inw8,inw9]
private def rsrc38 : List Nat := [inw0,inw1,inw3,inw4,inw5,inw6,inw7,inw8,inw9]
private def rsrc39 : List Nat := [inw0,inw2,inw3,inw4,inw5,inw6,inw7,inw8,inw9]
private def rsrc40 : List Nat := [inw1,inw2,inw3,inw4,inw5,inw6,inw7,inw8,inw9]
private def rsrc41 : List Nat := [inw0,inw1,inw2,inw3,inw4,inw5,inw6,inw7,inw8,inw9]
private def fastRoots : List (List Nat) := [rsrc0,rsrc1,rsrc2,rsrc3,rsrc4,rsrc5,rsrc6,rsrc7,rsrc8,rsrc9,rsrc10,rsrc11,rsrc12,rsrc13,rsrc14,rsrc15,rsrc16,rsrc17,rsrc18,rsrc19,rsrc20,rsrc21,rsrc22,rsrc23,rsrc24,rsrc25,rsrc26,rsrc27,rsrc28,rsrc29,rsrc30,rsrc31,rsrc32,rsrc33,rsrc34,rsrc35,rsrc36,rsrc37,rsrc38,rsrc39,rsrc40,rsrc41]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sameRoots : ROOTS = fastRoots := by decide +kernel
private abbrev checked := fun ws => !cut boxes 10 ws
private abbrev W (p : Bool) := {_u : Unit // p = true}
private def chain {p q : Bool} (prev : W p) (h : q = true) : W q := ⟨prev.1,h⟩
private noncomputable def startW : W true := ⟨(),rfl⟩

private theorem liftCut (fs : List Box4) (j : Nat) (ws : List Nat) (ng : (ws == [M60]) = false)
    (h : (kidsL (j+1) ws).all (fun c => !cut fs (j+1) c) = true) : (!cut fs (j+2) ws) = true := by
  have base : (!stepF (j+1) (cut fs (j+1)) ws) = true := by
    rw [stepF_eq,ng,Bool.false_or,List.not_any_eq_all_not];exact h
  change (!Bool.rec (motive := fun _ => Bool) (stepF (j+1) (cut fs (j+1)) ws) false
    (Nat.ble (j+2) (len ws+1) && fs.any (fun f => blocks f (j+2) ws))) = true
  cases (Nat.ble (j+2) (len ws+1) && fs.any (fun f => blocks f (j+2) ws))
  · exact base
  · rfl
private abbrev fw (l : List (List Nat)) (k i n : Nat) :=
  ((l.drop i).take n).all (fun c => !cut boxes k c)
private abbrev ft (l : List (List Nat)) (k i : Nat) :=
  (l.drop i).all (fun c => !cut boxes k c)
private theorem fj {l k i n} (h : fw l k i n = true) (t : ft l k (i+n) = true) :
    ft l k i = true := all_next l _ i n h t
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def f0 : W (((fastRoots.drop 0).take 1).all checked) := chain startW (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def f1 : W (((fastRoots.drop 1).take 1).all checked) := chain f0 (by decide +kernel)
private def top2 := kidsL 9 (rsrc2)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def xw0 : W (fw top2 9 0 16) := chain f1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def xw1 : W (fw top2 9 16 16) := chain xw0 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def xw2 : W (fw top2 9 32 16) := chain xw1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def xw3 : W (fw top2 9 48 16) := chain xw2 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def xw4 : W (fw top2 9 64 13) := chain xw3 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def xw5 : W (ft top2 9 77) := chain xw4 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def f2 : W (((fastRoots.drop 2).take 1).all checked) := chain xw5 (by
  have same : ((fastRoots.drop 2).take 1) = [rsrc2] := by decide +kernel
  have fin := liftCut boxes 8 (rsrc2) (by decide +kernel) (fj xw0.2 (fj xw1.2 (fj xw2.2 (fj xw3.2 (fj xw4.2 xw5.2)))))
  rw [same]
  simpa only [List.all_cons,List.all_nil,Bool.and_true] using fin)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def f3 : W (((fastRoots.drop 3).take 1).all checked) := chain f2 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def f4 : W (((fastRoots.drop 4).take 1).all checked) := chain f3 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def f5 : W (((fastRoots.drop 5).take 1).all checked) := chain f4 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def f6 : W (((fastRoots.drop 6).take 1).all checked) := chain f5 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def f7 : W (((fastRoots.drop 7).take 1).all checked) := chain f6 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def f8 : W (((fastRoots.drop 8).take 1).all checked) := chain f7 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def f9 : W (((fastRoots.drop 9).take 1).all checked) := chain f8 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def f10 : W (((fastRoots.drop 10).take 1).all checked) := chain f9 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def f11 : W (((fastRoots.drop 11).take 1).all checked) := chain f10 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def f12 : W (((fastRoots.drop 12).take 1).all checked) := chain f11 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def f13 : W (((fastRoots.drop 13).take 1).all checked) := chain f12 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def f14 : W (((fastRoots.drop 14).take 1).all checked) := chain f13 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def f15 : W (((fastRoots.drop 15).take 1).all checked) := chain f14 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def f16 : W (((fastRoots.drop 16).take 1).all checked) := chain f15 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def f17 : W (((fastRoots.drop 17).take 1).all checked) := chain f16 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def f18 : W (((fastRoots.drop 18).take 1).all checked) := chain f17 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def f19 : W (((fastRoots.drop 19).take 1).all checked) := chain f18 (by decide +kernel)
private def top20 := kidsL 9 (rsrc20)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def xw6 : W (fw top20 9 0 6) := chain f19 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def xw7 : W (fw top20 9 6 3) := chain xw6 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def xw8 : W (ft top20 9 9) := chain xw7 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def f20 : W (((fastRoots.drop 20).take 1).all checked) := chain xw8 (by
  have same : ((fastRoots.drop 20).take 1) = [rsrc20] := by decide +kernel
  have fin := liftCut boxes 8 (rsrc20) (by decide +kernel) (fj xw6.2 (fj xw7.2 xw8.2))
  rw [same]
  simpa only [List.all_cons,List.all_nil,Bool.and_true] using fin)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def f21 : W (((fastRoots.drop 21).take 1).all checked) := chain f20 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def f22 : W (((fastRoots.drop 22).take 1).all checked) := chain f21 (by decide +kernel)
private def top23 := kidsL 9 (rsrc23)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def xw9 : W (fw top23 9 0 16) := chain f22 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def xw10 : W (fw top23 9 16 16) := chain xw9 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def xw11 : W (fw top23 9 32 16) := chain xw10 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def xw12 : W (fw top23 9 48 16) := chain xw11 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def xw13 : W (fw top23 9 64 11) := chain xw12 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def xw14 : W (ft top23 9 75) := chain xw13 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def f23 : W (((fastRoots.drop 23).take 1).all checked) := chain xw14 (by
  have same : ((fastRoots.drop 23).take 1) = [rsrc23] := by decide +kernel
  have fin := liftCut boxes 8 (rsrc23) (by decide +kernel) (fj xw9.2 (fj xw10.2 (fj xw11.2 (fj xw12.2 (fj xw13.2 xw14.2)))))
  rw [same]
  simpa only [List.all_cons,List.all_nil,Bool.and_true] using fin)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def f24 : W (((fastRoots.drop 24).take 1).all checked) := chain f23 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def f25 : W (((fastRoots.drop 25).take 1).all checked) := chain f24 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def f26 : W (((fastRoots.drop 26).take 1).all checked) := chain f25 (by decide +kernel)
private def top27 := kidsL 9 (rsrc27)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def xw15 : W (fw top27 9 0 6) := chain f26 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def xw16 : W (fw top27 9 6 5) := chain xw15 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def xw17 : W (ft top27 9 11) := chain xw16 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def f27 : W (((fastRoots.drop 27).take 1).all checked) := chain xw17 (by
  have same : ((fastRoots.drop 27).take 1) = [rsrc27] := by decide +kernel
  have fin := liftCut boxes 8 (rsrc27) (by decide +kernel) (fj xw15.2 (fj xw16.2 xw17.2))
  rw [same]
  simpa only [List.all_cons,List.all_nil,Bool.and_true] using fin)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def f28 : W (((fastRoots.drop 28).take 1).all checked) := chain f27 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def f29 : W (((fastRoots.drop 29).take 1).all checked) := chain f28 (by decide +kernel)
private def top30 := kidsL 9 (rsrc30)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def xw18 : W (fw top30 9 0 15) := chain f29 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def xw19 : W (fw top30 9 15 16) := chain xw18 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def xw20 : W (fw top30 9 31 16) := chain xw19 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def xw21 : W (fw top30 9 47 16) := chain xw20 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def xw22 : W (fw top30 9 63 16) := chain xw21 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def xw23 : W (fw top30 9 79 2) := chain xw22 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def xw24 : W (ft top30 9 81) := chain xw23 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def f30 : W (((fastRoots.drop 30).take 1).all checked) := chain xw24 (by
  have same : ((fastRoots.drop 30).take 1) = [rsrc30] := by decide +kernel
  have fin := liftCut boxes 8 (rsrc30) (by decide +kernel) (fj xw18.2 (fj xw19.2 (fj xw20.2 (fj xw21.2 (fj xw22.2 (fj xw23.2 xw24.2))))))
  rw [same]
  simpa only [List.all_cons,List.all_nil,Bool.and_true] using fin)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def f31 : W (((fastRoots.drop 31).take 1).all checked) := chain f30 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def f32 : W (((fastRoots.drop 32).take 1).all checked) := chain f31 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def f33 : W (((fastRoots.drop 33).take 1).all checked) := chain f32 (by decide +kernel)
private def top34 := kidsL 9 (rsrc34)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def xw25 : W (fw top34 9 0 7) := chain f33 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def xw26 : W (fw top34 9 7 3) := chain xw25 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def xw27 : W (ft top34 9 10) := chain xw26 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def f34 : W (((fastRoots.drop 34).take 1).all checked) := chain xw27 (by
  have same : ((fastRoots.drop 34).take 1) = [rsrc34] := by decide +kernel
  have fin := liftCut boxes 8 (rsrc34) (by decide +kernel) (fj xw25.2 (fj xw26.2 xw27.2))
  rw [same]
  simpa only [List.all_cons,List.all_nil,Bool.and_true] using fin)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def f35 : W (((fastRoots.drop 35).take 1).all checked) := chain f34 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def f36 : W (((fastRoots.drop 36).take 1).all checked) := chain f35 (by decide +kernel)
private def top37 := kidsL 9 (rsrc37)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def xw28 : W (fw top37 9 0 13) := chain f36 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def xw29 : W (fw top37 9 13 7) := chain xw28 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def xw30 : W (fw top37 9 20 7) := chain xw29 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def xw31 : W (fw top37 9 27 12) := chain xw30 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def xw32 : W (fw top37 9 39 6) := chain xw31 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def xw33 : W (fw top37 9 45 16) := chain xw32 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def xw34 : W (fw top37 9 61 13) := chain xw33 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def xw35 : W (ft top37 9 74) := chain xw34 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def f37 : W (((fastRoots.drop 37).take 1).all checked) := chain xw35 (by
  have same : ((fastRoots.drop 37).take 1) = [rsrc37] := by decide +kernel
  have fin := liftCut boxes 8 (rsrc37) (by decide +kernel) (fj xw28.2 (fj xw29.2 (fj xw30.2 (fj xw31.2 (fj xw32.2 (fj xw33.2 (fj xw34.2 xw35.2)))))))
  rw [same]
  simpa only [List.all_cons,List.all_nil,Bool.and_true] using fin)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def f38 : W (((fastRoots.drop 38).take 1).all checked) := chain f37 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def f39 : W (((fastRoots.drop 39).take 1).all checked) := chain f38 (by decide +kernel)
private def top40 := kidsL 9 (rsrc40)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def xw36 : W (fw top40 9 0 9) := chain f39 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def xw37 : W (fw top40 9 9 2) := chain xw36 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def xw38 : W (ft top40 9 11) := chain xw37 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def f40 : W (((fastRoots.drop 40).take 1).all checked) := chain xw38 (by
  have same : ((fastRoots.drop 40).take 1) = [rsrc40] := by decide +kernel
  have fin := liftCut boxes 8 (rsrc40) (by decide +kernel) (fj xw36.2 (fj xw37.2 xw38.2))
  rw [same]
  simpa only [List.all_cons,List.all_nil,Bool.and_true] using fin)
namespace Restriction

def ConstWords : Finset Nat := {0, M2}

private theorem top_of_reindex {p : List Nat} (len : p.length = P) (a : Nat) :
    ∀ r, 2*P ≤ r → (applyPerm p a).testBit r = false := by
  intro r large;rw [testBit_applyPerm len]
  have hp : ¬ r < P := by omega
  have h2 : ¬ r < 2*P := by omega
  simp [hp,h2]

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

theorem restrict_word_gates (p : List Nat) (len : p.length = P) (indices : ∀ i < P, p.getD i 0 < P)
    {k s} (hl : live bopP uopP M60 k s) :
    ∃ d : Nat, d + count (applyPerm p) ConstWords s ≤ k ∧
      build bopP uopP M60 d (avail (applyPerm p) ConstWords s) := by
  have goal := applyPerm_M60 len indices
  have pos : applyPerm p M60 ∉ ConstWords := by rw [goal];decide +kernel
  have hbin {a b z : Nat} (h : z ∈ bopP a b) :
      applyPerm p z = applyPerm p a &&& applyPerm p b ∨ applyPerm p z = applyPerm p a ||| applyPerm p b := by
    rcases Finset.mem_insert.mp (Finset.mem_filter.mp h).1 with rfl|ho
    · exact Or.inl (applyPerm_and len _ _)
    · have e := Finset.mem_singleton.mp ho;subst z;exact Or.inr (applyPerm_or len _ _)
  have both : ∀ a b, ∀ z ∈ bopP a b, applyPerm p a ∈ ConstWords → applyPerm p b ∈ ConstWords → applyPerm p z ∈ ConstWords := by
    intro a b z hz ha hb
    have eqn := hbin hz
    simp only [ConstWords,Finset.mem_insert,Finset.mem_singleton] at ha hb ⊢
    rcases ha with ha|ha <;> rcases hb with hb|hb <;> rcases eqn with eqn|eqn <;>
      simp [eqn,ha,hb]
  have un : ∀ a, ∀ z ∈ uopP a, applyPerm p z ∈ ConstWords ∨ applyPerm p z = applyPerm p a ∨
      (applyPerm p a ∉ ConstWords ∧ applyPerm p z ∈ uopP (applyPerm p a)) := by
    intro a z hz
    unfold uopP at hz;split at hz
    · rename_i nt
      have e := Finset.mem_singleton.mp (Finset.mem_filter.mp hz).1;subst z
      rw [applyPerm_xorM2 len indices]
      by_cases c : M2 ^^^ applyPerm p a ∈ ConstWords
      · exact Or.inl c
      by_cases ca : applyPerm p a ∈ ConstWords
      · simp only [ConstWords,Finset.mem_insert,Finset.mem_singleton] at ca c
        rcases ca with c1|c1 <;> simp [c1] at c
      refine Or.inr (Or.inr ⟨ca,?_⟩)
      simp [uopP,nt,ConstWords] at c ⊢;exact c
    · simp at hz
  obtain ⟨d,c,ab⟩ := gate_elimination (applyPerm p) ConstWords bopP uopP pos both
    (fun a b z hz => word_cases (top_of_reindex len a) (top_of_reindex len b) (hbin hz)) un hl
  exact ⟨d,c,goal ▸ ab⟩

theorem check_words {L : List Nat} (nd : L.Nodup) (k : Nat)
    (no : L.sublists.all (fun l => !nopt k l) = true) : ¬build bopP uopP M60 k L.toFinset := by
  intro run
  obtain ⟨S,sub,hl⟩ := compress run
  let l := L.filter (fun x => decide (x ∈ S))
  have mem : l ∈ L.sublists := List.mem_sublists.mpr List.filter_sublist
  have eqn : l.toFinset = S := by
    ext x; simp only [l,List.mem_toFinset,List.mem_filter,decide_eq_true_eq]
    exact ⟨fun h => h.2,fun h => ⟨List.mem_toFinset.mp (sub h),h⟩⟩
  have yes := nopt_complete k l (nd.filter _) (eqn ▸ hl)
  have ex := List.all_eq_true.mp no l mem
  simp [yes] at ex

end Restriction
namespace MinorProof
open Restriction
private def reindex : List Nat := [0,1,2,7,8,9,14,15,16,17,18,19,20,33,35,36,40,41,43,44,0,1,2,7,8,9,14,15,16,17,18,19,20,33,35,36,40,41,43,44,0,1,2,7,8,9,14,15,16,17,18,19,20,33,35,36,40,41]
private def sources : List Nat := [0,(2569561124636961*1152921504606846976+63058151501520903),(4664476370800786*1152921504606846976+289285908321010624),(10142042365764616*1152921504606846976+7942879573974072),(14786452630221960*1152921504606846976+279224267819704320),(18039429602754582*1152921504606846976+864760397753745471),(39231711804951393*1152921504606846976+8936839033397184),(54681514176725572*1152921504606846976+792634565210341376),(72057594037927935*1152921504606846976+1152921504606846975)]

private theorem allThree : 3 ≤ count (applyPerm reindex) ConstWords ((rsrc41).toFinset) := by decide +kernel
private theorem validIndex (i : Nat) (hi : i<P) : reindex.getD i 0 < P := by
  have ok : (List.range P).all (fun i => Nat.blt (reindex.getD i 0) P) = true := by decide +kernel
  exact Nat.blt_eq.mp (List.all_eq_true.mp ok i (List.mem_range.mpr hi))
private theorem subsetInputs : avail (applyPerm reindex) ConstWords ((rsrc41).toFinset) ⊆ sources.toFinset := by decide +kernel
private def maybeMinor (ws : List Nat) : Bool :=
  (Nat.ble (len ws) 8 && Nat.beq (ncuts true ws) M60) && nopt 7 ws
private theorem noBuild (no : sources.sublists.all (fun ws => !maybeMinor ws) = true) :
    ¬build bopP uopP M60 7 sources.toFinset := by
  intro run
  obtain ⟨S,sub,h⟩ := compress run
  let l := sources.filter (fun x => decide (x ∈ S))
  have mem : l ∈ sources.sublists := List.mem_sublists.mpr List.filter_sublist
  have nd : l.Nodup := (by decide +kernel : sources.Nodup).filter _
  have eqn : l.toFinset = S := by
    ext x;simp only [l,List.mem_toFinset,List.mem_filter,decide_eq_true_eq]
    exact ⟨fun q => q.2,fun q => ⟨List.mem_toFinset.mp (sub q),q⟩⟩
  have hl := eqn ▸ h
  have term := nopt_complete 7 l nd hl
  have card := live_card hl
  rw [List.toFinset_card_of_nodup nd] at card
  have lenOK : Nat.ble (len l) 8 = true := Nat.ble_eq.mpr (by simpa [len_eq] using card)
  have sep := ncuts1_of_live hl
  have hc := List.all_eq_true.mp no l mem
  simp [maybeMinor,term,sep,lenOK] at hc
private abbrev okm (i n : Nat) := ((sources.sublists.drop i).take n).all (fun w => !maybeMinor w)
private abbrev suffm (i : Nat) := (sources.sublists.drop i).all (fun w => !maybeMinor w)
private theorem nxt {i n} (h : okm i n = true) (t : suffm (i+n) = true) : suffm i = true := all_next _ _ i n h t
private abbrev W (p : Bool) := {_u : Unit // p=true}
private def chain {p q : Bool} (prev : W p) (h : q=true) : W q := ⟨prev.1,h⟩
private noncomputable def first : W true := ⟨(),rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def m0 : W (okm 0 8) := chain first (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def m8 : W (okm 8 8) := chain m0 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def m16 : W (okm 16 8) := chain m8 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def m24 : W (okm 24 8) := chain m16 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def m32 : W (okm 32 8) := chain m24 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def m40 : W (okm 40 8) := chain m32 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def m48 : W (okm 48 8) := chain m40 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def m56 : W (okm 56 8) := chain m48 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def m64 : W (okm 64 8) := chain m56 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def m72 : W (okm 72 8) := chain m64 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def m80 : W (okm 80 8) := chain m72 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def m88 : W (okm 88 8) := chain m80 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def m96 : W (okm 96 8) := chain m88 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def m104 : W (okm 104 8) := chain m96 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def m112 : W (okm 112 8) := chain m104 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def m120 : W (okm 120 8) := chain m112 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def m128 : W (okm 128 8) := chain m120 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def m136 : W (okm 136 8) := chain m128 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def m144 : W (okm 144 8) := chain m136 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def m152 : W (okm 152 8) := chain m144 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def m160 : W (okm 160 8) := chain m152 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def m168 : W (okm 168 8) := chain m160 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def m176 : W (okm 176 8) := chain m168 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def m184 : W (okm 184 8) := chain m176 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def m192 : W (okm 192 8) := chain m184 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def m200 : W (okm 200 8) := chain m192 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def m208 : W (okm 208 8) := chain m200 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def m216 : W (okm 216 8) := chain m208 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def m224 : W (okm 224 8) := chain m216 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def m232 : W (okm 232 8) := chain m224 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def m240 : W (okm 240 8) := chain m232 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def m248 : W (okm 248 8) := chain m240 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def m256 : W (okm 256 8) := chain m248 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def m264 : W (okm 264 8) := chain m256 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def m272 : W (okm 272 8) := chain m264 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def m280 : W (okm 280 8) := chain m272 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def m288 : W (okm 288 8) := chain m280 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def m296 : W (okm 296 8) := chain m288 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def m304 : W (okm 304 8) := chain m296 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def m312 : W (okm 312 8) := chain m304 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def m320 : W (okm 320 8) := chain m312 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def m328 : W (okm 328 8) := chain m320 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def m336 : W (okm 336 8) := chain m328 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def m344 : W (okm 344 8) := chain m336 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def m352 : W (okm 352 8) := chain m344 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def m360 : W (okm 360 8) := chain m352 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def m368 : W (okm 368 8) := chain m360 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def m376 : W (okm 376 8) := chain m368 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def m384 : W (okm 384 8) := chain m376 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def m392 : W (okm 392 8) := chain m384 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def m400 : W (okm 400 8) := chain m392 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def m408 : W (okm 408 8) := chain m400 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def m416 : W (okm 416 8) := chain m408 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def m424 : W (okm 424 8) := chain m416 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def m432 : W (okm 432 8) := chain m424 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def m440 : W (okm 440 8) := chain m432 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def m448 : W (okm 448 8) := chain m440 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def m456 : W (okm 456 8) := chain m448 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def m464 : W (okm 464 8) := chain m456 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def m472 : W (okm 472 8) := chain m464 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def m480 : W (okm 480 8) := chain m472 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def m488 : W (okm 488 8) := chain m480 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def m496 : W (okm 496 8) := chain m488 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def m504 : W (okm 504 8) := chain m496 (by decide +kernel)
private theorem endm504 : suffm 504 = true := nxt m504.2 (by decide +kernel : suffm 512 = true)
private theorem endm496 : suffm 496 = true := nxt m496.2 endm504
private theorem endm488 : suffm 488 = true := nxt m488.2 endm496
private theorem endm480 : suffm 480 = true := nxt m480.2 endm488
private theorem endm472 : suffm 472 = true := nxt m472.2 endm480
private theorem endm464 : suffm 464 = true := nxt m464.2 endm472
private theorem endm456 : suffm 456 = true := nxt m456.2 endm464
private theorem endm448 : suffm 448 = true := nxt m448.2 endm456
private theorem endm440 : suffm 440 = true := nxt m440.2 endm448
private theorem endm432 : suffm 432 = true := nxt m432.2 endm440
private theorem endm424 : suffm 424 = true := nxt m424.2 endm432
private theorem endm416 : suffm 416 = true := nxt m416.2 endm424
private theorem endm408 : suffm 408 = true := nxt m408.2 endm416
private theorem endm400 : suffm 400 = true := nxt m400.2 endm408
private theorem endm392 : suffm 392 = true := nxt m392.2 endm400
private theorem endm384 : suffm 384 = true := nxt m384.2 endm392
private theorem endm376 : suffm 376 = true := nxt m376.2 endm384
private theorem endm368 : suffm 368 = true := nxt m368.2 endm376
private theorem endm360 : suffm 360 = true := nxt m360.2 endm368
private theorem endm352 : suffm 352 = true := nxt m352.2 endm360
private theorem endm344 : suffm 344 = true := nxt m344.2 endm352
private theorem endm336 : suffm 336 = true := nxt m336.2 endm344
private theorem endm328 : suffm 328 = true := nxt m328.2 endm336
private theorem endm320 : suffm 320 = true := nxt m320.2 endm328
private theorem endm312 : suffm 312 = true := nxt m312.2 endm320
private theorem endm304 : suffm 304 = true := nxt m304.2 endm312
private theorem endm296 : suffm 296 = true := nxt m296.2 endm304
private theorem endm288 : suffm 288 = true := nxt m288.2 endm296
private theorem endm280 : suffm 280 = true := nxt m280.2 endm288
private theorem endm272 : suffm 272 = true := nxt m272.2 endm280
private theorem endm264 : suffm 264 = true := nxt m264.2 endm272
private theorem endm256 : suffm 256 = true := nxt m256.2 endm264
private theorem endm248 : suffm 248 = true := nxt m248.2 endm256
private theorem endm240 : suffm 240 = true := nxt m240.2 endm248
private theorem endm232 : suffm 232 = true := nxt m232.2 endm240
private theorem endm224 : suffm 224 = true := nxt m224.2 endm232
private theorem endm216 : suffm 216 = true := nxt m216.2 endm224
private theorem endm208 : suffm 208 = true := nxt m208.2 endm216
private theorem endm200 : suffm 200 = true := nxt m200.2 endm208
private theorem endm192 : suffm 192 = true := nxt m192.2 endm200
private theorem endm184 : suffm 184 = true := nxt m184.2 endm192
private theorem endm176 : suffm 176 = true := nxt m176.2 endm184
private theorem endm168 : suffm 168 = true := nxt m168.2 endm176
private theorem endm160 : suffm 160 = true := nxt m160.2 endm168
private theorem endm152 : suffm 152 = true := nxt m152.2 endm160
private theorem endm144 : suffm 144 = true := nxt m144.2 endm152
private theorem endm136 : suffm 136 = true := nxt m136.2 endm144
private theorem endm128 : suffm 128 = true := nxt m128.2 endm136
private theorem endm120 : suffm 120 = true := nxt m120.2 endm128
private theorem endm112 : suffm 112 = true := nxt m112.2 endm120
private theorem endm104 : suffm 104 = true := nxt m104.2 endm112
private theorem endm96 : suffm 96 = true := nxt m96.2 endm104
private theorem endm88 : suffm 88 = true := nxt m88.2 endm96
private theorem endm80 : suffm 80 = true := nxt m80.2 endm88
private theorem endm72 : suffm 72 = true := nxt m72.2 endm80
private theorem endm64 : suffm 64 = true := nxt m64.2 endm72
private theorem endm56 : suffm 56 = true := nxt m56.2 endm64
private theorem endm48 : suffm 48 = true := nxt m48.2 endm56
private theorem endm40 : suffm 40 = true := nxt m40.2 endm48
private theorem endm32 : suffm 32 = true := nxt m32.2 endm40
private theorem endm24 : suffm 24 = true := nxt m24.2 endm32
private theorem endm16 : suffm 16 = true := nxt m16.2 endm24
private theorem endm8 : suffm 8 = true := nxt m8.2 endm16
private theorem endm0 : suffm 0 = true := nxt m0.2 endm8

theorem major_root41 : ¬live bopP uopP M60 10 (rsrc41).toFinset := by
  intro h
  obtain ⟨d,cost,small⟩ := restrict_word_gates reindex (by decide +kernel) validIndex h
  have bound := allThree
  exact noBuild endm0 (build_mono (build_avail small subsetInputs) (by omega))
end MinorProof

private abbrev accepted (ws : List Nat) := (ws == rsrc41) || checked ws
private theorem accept_chunk {i : Nat} (h : ((fastRoots.drop i).take 1).all checked = true) :
    ((fastRoots.drop i).take 1).all accepted = true := by
  apply List.all_eq_true.mpr
  intro ws mem
  simp only [accepted, List.all_eq_true.mp h ws mem, Bool.or_true]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem last_accepted : (fastRoots.drop 41).all accepted = true := by decide +kernel
private theorem doneR40 : (fastRoots.drop 40).all accepted = true := all_next _ _ 40 1 (accept_chunk f40.2) last_accepted
private theorem doneR39 : (fastRoots.drop 39).all accepted = true := all_next _ _ 39 1 (accept_chunk f39.2) doneR40
private theorem doneR38 : (fastRoots.drop 38).all accepted = true := all_next _ _ 38 1 (accept_chunk f38.2) doneR39
private theorem doneR37 : (fastRoots.drop 37).all accepted = true := all_next _ _ 37 1 (accept_chunk f37.2) doneR38
private theorem doneR36 : (fastRoots.drop 36).all accepted = true := all_next _ _ 36 1 (accept_chunk f36.2) doneR37
private theorem doneR35 : (fastRoots.drop 35).all accepted = true := all_next _ _ 35 1 (accept_chunk f35.2) doneR36
private theorem doneR34 : (fastRoots.drop 34).all accepted = true := all_next _ _ 34 1 (accept_chunk f34.2) doneR35
private theorem doneR33 : (fastRoots.drop 33).all accepted = true := all_next _ _ 33 1 (accept_chunk f33.2) doneR34
private theorem doneR32 : (fastRoots.drop 32).all accepted = true := all_next _ _ 32 1 (accept_chunk f32.2) doneR33
private theorem doneR31 : (fastRoots.drop 31).all accepted = true := all_next _ _ 31 1 (accept_chunk f31.2) doneR32
private theorem doneR30 : (fastRoots.drop 30).all accepted = true := all_next _ _ 30 1 (accept_chunk f30.2) doneR31
private theorem doneR29 : (fastRoots.drop 29).all accepted = true := all_next _ _ 29 1 (accept_chunk f29.2) doneR30
private theorem doneR28 : (fastRoots.drop 28).all accepted = true := all_next _ _ 28 1 (accept_chunk f28.2) doneR29
private theorem doneR27 : (fastRoots.drop 27).all accepted = true := all_next _ _ 27 1 (accept_chunk f27.2) doneR28
private theorem doneR26 : (fastRoots.drop 26).all accepted = true := all_next _ _ 26 1 (accept_chunk f26.2) doneR27
private theorem doneR25 : (fastRoots.drop 25).all accepted = true := all_next _ _ 25 1 (accept_chunk f25.2) doneR26
private theorem doneR24 : (fastRoots.drop 24).all accepted = true := all_next _ _ 24 1 (accept_chunk f24.2) doneR25
private theorem doneR23 : (fastRoots.drop 23).all accepted = true := all_next _ _ 23 1 (accept_chunk f23.2) doneR24
private theorem doneR22 : (fastRoots.drop 22).all accepted = true := all_next _ _ 22 1 (accept_chunk f22.2) doneR23
private theorem doneR21 : (fastRoots.drop 21).all accepted = true := all_next _ _ 21 1 (accept_chunk f21.2) doneR22
private theorem doneR20 : (fastRoots.drop 20).all accepted = true := all_next _ _ 20 1 (accept_chunk f20.2) doneR21
private theorem doneR19 : (fastRoots.drop 19).all accepted = true := all_next _ _ 19 1 (accept_chunk f19.2) doneR20
private theorem doneR18 : (fastRoots.drop 18).all accepted = true := all_next _ _ 18 1 (accept_chunk f18.2) doneR19
private theorem doneR17 : (fastRoots.drop 17).all accepted = true := all_next _ _ 17 1 (accept_chunk f17.2) doneR18
private theorem doneR16 : (fastRoots.drop 16).all accepted = true := all_next _ _ 16 1 (accept_chunk f16.2) doneR17
private theorem doneR15 : (fastRoots.drop 15).all accepted = true := all_next _ _ 15 1 (accept_chunk f15.2) doneR16
private theorem doneR14 : (fastRoots.drop 14).all accepted = true := all_next _ _ 14 1 (accept_chunk f14.2) doneR15
private theorem doneR13 : (fastRoots.drop 13).all accepted = true := all_next _ _ 13 1 (accept_chunk f13.2) doneR14
private theorem doneR12 : (fastRoots.drop 12).all accepted = true := all_next _ _ 12 1 (accept_chunk f12.2) doneR13
private theorem doneR11 : (fastRoots.drop 11).all accepted = true := all_next _ _ 11 1 (accept_chunk f11.2) doneR12
private theorem doneR10 : (fastRoots.drop 10).all accepted = true := all_next _ _ 10 1 (accept_chunk f10.2) doneR11
private theorem doneR9 : (fastRoots.drop 9).all accepted = true := all_next _ _ 9 1 (accept_chunk f9.2) doneR10
private theorem doneR8 : (fastRoots.drop 8).all accepted = true := all_next _ _ 8 1 (accept_chunk f8.2) doneR9
private theorem doneR7 : (fastRoots.drop 7).all accepted = true := all_next _ _ 7 1 (accept_chunk f7.2) doneR8
private theorem doneR6 : (fastRoots.drop 6).all accepted = true := all_next _ _ 6 1 (accept_chunk f6.2) doneR7
private theorem doneR5 : (fastRoots.drop 5).all accepted = true := all_next _ _ 5 1 (accept_chunk f5.2) doneR6
private theorem doneR4 : (fastRoots.drop 4).all accepted = true := all_next _ _ 4 1 (accept_chunk f4.2) doneR5
private theorem doneR3 : (fastRoots.drop 3).all accepted = true := all_next _ _ 3 1 (accept_chunk f3.2) doneR4
private theorem doneR2 : (fastRoots.drop 2).all accepted = true := all_next _ _ 2 1 (accept_chunk f2.2) doneR3
private theorem doneR1 : (fastRoots.drop 1).all accepted = true := all_next _ _ 1 1 (accept_chunk f1.2) doneR2
private theorem doneR0 : (fastRoots.drop 0).all accepted = true := all_next _ _ 0 1 (accept_chunk f0.2) doneR1
theorem roots_no_live : ∀ l ∈ ROOTS, l.Nodup → ¬live bopP uopP M60 10 l.toFinset := by
  intro l mem nd hl
  have hm : l ∈ fastRoots := sameRoots ▸ mem
  by_cases last : l = rsrc41
  · exact MinorProof.major_root41 (last ▸ hl)
  · have yes := cut_complete boxes validBoxes 10 l nd hl
    have no := List.all_eq_true.mp doneR0 l (by simpa using hm)
    change ((l == rsrc41) || !cut boxes 10 l) = true at no
    rw [yes,Bool.not_true,Bool.or_false] at no
    exact last (beq_iff_eq.mp no)
theorem refute_core (C : Circuit) (hF : ∀ g ∈ C.gates, okGateN g) (hs : C.size ≤ 10)
    (hrep : PEqualNP.Represents.Represents (fun u v : Fin 5 => (22657483 : ℕ).testBit (5 * u.val + v.val)) C) : False := by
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
end PEqualNP.Outside.V_meta_123952__k11.Search

namespace PEqualNP.Outside.V_meta_123952__k11.Witness
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit := ⟨[
  ⟨.or, [6, 3]⟩,
  ⟨.or, [7, 4]⟩,
  ⟨.or, [8, 0]⟩,
  ⟨.or, [11, 5]⟩,
  ⟨.or, [11, 8]⟩,
  ⟨.and, [13, 12]⟩,
  ⟨.or, [15, 10]⟩,
  ⟨.and, [16, 14]⟩,
  ⟨.or, [16, 14]⟩,
  ⟨.not, [17]⟩,
  ⟨.and, [19, 18]⟩], 20⟩

theorem basis : FanInTwo circuit := by simp [FanInTwo, circuit]
theorem earlier : NestedCover.ReadsBack 10 circuit := by
  unfold NestedCover.ReadsBack NestedCover.gateAt
  decide +kernel
theorem table : PEqualNP.Represents.Represents (fun (i j : Fin 5) => Nat.testBit 22657483 (5*i.val+j.val)) circuit := by
  unfold PEqualNP.Represents.Represents
  decide +kernel
end PEqualNP.Outside.V_meta_123952__k11.Witness

theorem PEqualNP.Outside.V_meta_123952__k11 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 22657483 (5 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C →
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 22657483 (5 * i.val + j.val)) C →
  11 ≤ C.size) := by
  refine ⟨⟨PEqualNP.Outside.V_meta_123952__k11.Witness.circuit, PEqualNP.Outside.V_meta_123952__k11.Witness.basis, PEqualNP.Outside.V_meta_123952__k11.Witness.earlier, by decide, PEqualNP.Outside.V_meta_123952__k11.Witness.table⟩, ?_⟩
  intro C fan _ represents
  by_contra h
  have size : C.size ≤ 10 := by omega
  apply PEqualNP.Outside.V_meta_123952__k11.Search.refute_core C _ size represents
  intro g hg
  obtain ⟨op, ar⟩ := fan g hg
  exact ⟨op, ar, by simp [PEqualNP.Outside.V_meta_123952__k11.Search.NT]⟩
