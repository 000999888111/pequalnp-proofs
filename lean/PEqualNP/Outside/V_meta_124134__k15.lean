import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_124134__k15.Search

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

def P : ℕ := 64
def M60 : ℕ := (15*1152921504606846976+1152921504606846975)
def P60 : ℕ := (16*1152921504606846976+0)
def M2 : ℕ := ((255*1152921504606846976+1152921504606846975)*1152921504606846976+1152921504606846975)
def NGOAL : ℕ := ((255*1152921504606846976+1152921504606846960)*1152921504606846976+0)
def NT : Bool := false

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

def rows2P : List (Fin 6 × Fin 6) := [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,5),(0,5),(0,5),(0,5),(0,5),(0,5),(1,0),(1,0),(1,0),(1,0),(1,0),(1,0),(1,2),(1,2),(1,2),(1,2),(1,2),(1,2),(1,5),(1,5),(1,5),(1,5),(1,5),(1,5),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2),(2,3),(2,3),(2,3),(2,3),(2,3),(2,3),(3,0),(3,0),(3,0),(3,0),(3,0),(3,0),(3,2),(3,2),(3,2),(3,2),(3,2),(3,2),(3,3),(3,3),(3,3),(3,3),(3,3),(3,3),(4,1),(5,1),(0,1),(1,4),(0,2),(0,3),(1,3),(2,0),(2,5),(3,5),(0,2),(0,3),(1,3),(2,0),(2,5),(3,5),(0,2),(0,3),(1,3),(2,0),(2,5),(3,5),(0,2),(0,3),(1,3),(2,0),(2,5),(3,5),(0,2),(0,3),(1,3),(2,0),(2,5),(3,5),(0,2),(0,3),(1,3),(2,0),(2,5),(3,5),(0,2),(0,3),(1,3),(2,0),(2,5),(3,5),(0,2),(0,3),(1,3),(2,0),(2,5),(3,5),(0,2),(0,3),(1,3),(2,0),(2,5),(3,5),(0,2),(0,3),(1,3),(2,0),(2,5),(3,5),(1,1),(1,1),(0,2),(1,1)]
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

def INP2P : List ℕ := [((64*1152921504606846976+878416384462359604)*1152921504606846976+4095),((177*1152921504606846976+18300341342965832)*1152921504606846976+1073737728),((6*1152921504606846976+109802048057794944)*1152921504606846976+4396972769280),((8*1152921504606846976+146402730743726592)*1152921504606846976+1152917106560335872),(1*1152921504606846976+0),(2*1152921504606846976+0),((2*1152921504606846976+36600682685931648)*1152921504606846976+277076930457663),((176*1152921504606846976+7)*1152921504606846976+0),((64*1152921504606846976+292805461487453200)*1152921504606846976+17732991195021312),((1*1152921504606846976+603911264317872224)*1152921504606846976+1134911435424399360),(8*1152921504606846976+0),((12*1152921504606846976+219604096115589888)*1152921504606846976+1056968640)]
lemma hX2P_len : X2P.length = 2 * P := by decide +kernel
lemma hX2P_wlen : ∀ w ∈ X2P, w.length = 12 := by decide +kernel
lemma hINP2P_nd : INP2P.Nodup := by decide +kernel
lemma hINP2P_cov : (List.range 12).all (fun i =>
    let x := beh X2P i
    Nat.beq x 0 || Nat.beq x M2 || INP2P.contains x) = true := by decide +kernel
lemma hGOAL_eq : enc (rows2P.map (fun p => (2188758371 : ℕ).testBit (6 * p.1.val + p.2.val))) = M60 := by decide +kernel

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

end Restriction
open Restriction
private def reindex : List Nat := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,0,29,33,56]
private def lost : List (Nat × Nat) := [((1*1152921504606846976+0),60),((2*1152921504606846976+0),61),(((176*1152921504606846976+7)*1152921504606846976+0),62),((8*1152921504606846976+0),63)]
private def dropped : List Nat := lost.map Prod.fst
private def smallBank : List Nat := [((16*1152921504606846976+878416384462359601)*1152921504606846976+4095),((129*1152921504606846976+18300341342965826)*1152921504606846976+1073737728),((70*1152921504606846976+109802048057794948)*1152921504606846976+4396972769280),((40*1152921504606846976+146402730743726600)*1152921504606846976+1152917106560335872),((66*1152921504606846976+36600682685931649)*1152921504606846976+277076930457663),((16*1152921504606846976+292805461487453204)*1152921504606846976+17732991195021312),((129*1152921504606846976+603911264317872232)*1152921504606846976+1134911435424399360),((44*1152921504606846976+219604096115589890)*1152921504606846976+1056968640)]
private def minorRoots : List (List Nat) := [[((16*1152921504606846976+878416384462359601)*1152921504606846976+4095),((129*1152921504606846976+18300341342965826)*1152921504606846976+1073737728),((70*1152921504606846976+109802048057794948)*1152921504606846976+4396972769280),((40*1152921504606846976+146402730743726600)*1152921504606846976+1152917106560335872),((66*1152921504606846976+36600682685931649)*1152921504606846976+277076930457663),((16*1152921504606846976+292805461487453204)*1152921504606846976+17732991195021312),((129*1152921504606846976+603911264317872232)*1152921504606846976+1134911435424399360),((44*1152921504606846976+219604096115589890)*1152921504606846976+1056968640)]]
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

end Restriction

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem minorRootList : smallBank.sublists.filter (fun w => ncuts false w == M60) = minorRoots := by decide +kernel
private theorem lostProof : lost.all (fun q => Nat.blt q.2 P &&
    INP2P.all (fun w => !(nsep false w).testBit q.2 || w == q.1)) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem fourDropped {S : Finset Nat} (sub : S ⊆ INP2P.toFinset) {k : Nat}
    (hl : live bopP uopP M60 k S) : 4 ≤ count (applyPerm reindex) ConstWords S := by
  let l := INP2P.filter (fun x => decide (x ∈ S))
  have nd : l.Nodup := hINP2P_nd.filter _
  have eqn : l.toFinset = S := by
    ext x;simp only [l,List.mem_toFinset,List.mem_filter,decide_eq_true_eq]
    exact ⟨fun h => h.2,fun h => ⟨List.mem_toFinset.mp (sub h),h⟩⟩
  have sep := ncuts0_of_live nd (eqn ▸ hl) (Or.inl (by decide +kernel))
  have cm : ∀ w ∈ dropped, applyPerm reindex w ∈ ConstWords := by decide +kernel
  have subset : dropped.toFinset ⊆ S.filter (fun w => applyPerm reindex w ∈ ConstWords) := by
    intro w mem
    have wm := List.mem_toFinset.mp mem
    obtain ⟨q,hq,eq⟩ := List.mem_map.mp wm
    subst w
    obtain ⟨small,uniq⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp lostProof q hq)
    have hi := Nat.blt_eq.mp small
    have obs : (ncuts false l).testBit q.2 = true := by rw [sep,testBit_M60];simp [hi]
    rw [testBit_ncuts] at obs
    obtain ⟨a,ha,yes⟩ := List.any_eq_true.mp obs
    have inH : a ∈ INP2P := (List.mem_filter.mp ha).1
    have only := List.all_eq_true.mp uniq a inH
    simp [yes] at only
    exact Finset.mem_filter.mpr ⟨only ▸ (eqn ▸ (List.mem_toFinset.mpr ha : a ∈ l.toFinset)),cm _ wm⟩
  have h4 : dropped.toFinset.card = 4 := by decide +kernel
  simpa only [count,h4] using Finset.card_le_card subset
private theorem validIndex (i : Nat) (h : i<P) : reindex.getD i 0 < P := by
  have all : (List.range P).all (fun i => Nat.blt (reindex.getD i 0) P) = true := by decide +kernel
  exact Nat.blt_eq.mp (List.all_eq_true.mp all i (List.mem_range.mpr h))
private theorem allSources : avail (applyPerm reindex) ConstWords INP2P.toFinset ⊆ ConstWords ∪ smallBank.toFinset := by decide +kernel
private theorem trimFull {k : Nat} {S : Finset Nat} (sub : S ⊆ INP2P.toFinset)
    (run : build bopP uopP M60 k (avail (applyPerm reindex) ConstWords S)) :
    build bopP uopP M60 k smallBank.toFinset := by
  apply build_trim_constants run
  · intro a ha
    rcases Finset.mem_union.mp ha with inp|cc
    · obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp inp
      intro r hr
      rw [testBit_applyPerm (by decide +kernel)]
      simp [show ¬r<P by omega,show ¬r<2*P by omega]
    · rcases Finset.mem_insert.mp cc with h|h
      · subst a;intro r hr;simp
      · have e := Finset.mem_singleton.mp h;subst a;intro r hr;simp [testBit_M2,Nat.not_lt.mpr hr]
  · intro a ha
    exact Finset.mem_union.mp (allSources (avail_mono (applyPerm reindex) ConstWords sub ha))
namespace Tight

variable {α : Type} [DecidableEq α]
inductive Tree (B : α → α → Finset α) : Finset α → α → Prop
  | leaf (x : α) : Tree B {x} x
  | node {l r : Finset α} {a b z : α} : Tree B l a → Tree B r b →
      Disjoint l r → z ∈ B a b → Tree B (l ∪ r) z

def substSet (z a b : α) (s : Finset α) : Finset α :=
  if z ∈ s then insert a (insert b (s.erase z)) else s

theorem subst_mem {z a b u : α} {s : Finset α} :
    u ∈ substSet z a b s ↔ (u ∈ s ∧ u ≠ z) ∨ (z ∈ s ∧ (u = a ∨ u = b)) := by
  by_cases hz : z ∈ s <;> simp [substSet, hz] <;> grind

theorem subst_union {z a b : α} {s t : Finset α} :
    substSet z a b (s ∪ t) = substSet z a b s ∪ substSet z a b t := by
  ext x
  simp only [subst_mem, Finset.mem_union]
  grind

theorem subset_children {s t v : Finset α} (h : s ∪ t ⊆ v) : s ⊆ v ∧ t ⊆ v := by
  exact ⟨(Finset.subset_union_left.trans h), (Finset.subset_union_right.trans h)⟩

theorem subst_disjoint {s t : Finset α} {z a b : α} (hd : Disjoint s t)
    (ha : a ∉ s ∪ t) (hb : b ∉ s ∪ t) :
    Disjoint (substSet z a b s) (substSet z a b t) := by
  rw [Finset.disjoint_left] at hd ⊢
  simp only [Finset.mem_union, not_or] at ha hb
  intro x hx hy
  rw [subst_mem] at hx hy
  grind

theorem graft {B : α → α → Finset α} {z a b : α} (hab : a ≠ b) (hg : z ∈ B a b)
    {s : Finset α} {y : α} (t : Tree B s y) (ha : a ∉ s) (hb : b ∉ s) :
    Tree B (substSet z a b s) y := by
  induction t with
  | leaf x =>
    by_cases hx : z = x
    · subst x
      have ht := Tree.node (Tree.leaf (B := B) a) (Tree.leaf (B := B) b)
        (show Disjoint ({a} : Finset α) {b} by simpa using hab) hg
      simpa [substSet] using ht
    · simpa [substSet, hx] using (Tree.leaf (B := B) x)
  | node tl tr hd hop ihl ihr =>
    rw [subst_union]
    have hu := subst_disjoint (z := z) hd ha hb
    simp only [Finset.mem_union, not_or] at ha hb
    exact .node (ihl ha.1 hb.1) (ihr ha.2 hb.2) hu hop

theorem tree_of_live {B : α → α → Finset α} {U : α → Finset α} {goal : α}
    {k : ℕ} {s : Finset α} (h : live B U goal k s) (hc : s.card = k + 1) : Tree B s goal := by
  induction k generalizing s with
  | zero =>
    change s = {goal} at h
    simpa [h] using (Tree.leaf (B := B) goal)
  | succ k ih =>
    rcases h with skip | ⟨a, _, b, _, hab, z, hz, hout, r, rfl, tail⟩ |
      ⟨a, _, z, _, hout, r, rfl, tail⟩
    · have := live_card skip
      omega
    · have hzr : z ∉ r := fun hh => hout (by simp [hh])
      have ht := live_card tail
      rw [Finset.card_insert_of_notMem hzr] at ht
      have h1 := Finset.card_insert_le a (insert b r)
      have h2 := Finset.card_insert_le b r
      have hr : (insert z r).card = k + 1 := by rw [Finset.card_insert_of_notMem hzr]; omega
      have ha : a ∉ insert b r := by
        intro ha
        rw [Finset.insert_eq_of_mem ha] at hc
        omega
      have hb : b ∉ r := by
        intro hb
        rw [Finset.insert_eq_of_mem hb] at hc
        have h3 := Finset.card_insert_le a r
        omega
      have haz : a ≠ z := by rintro rfl; exact hout (by simp)
      have hbz : b ≠ z := by rintro rfl; exact hout (by simp)
      have har : a ∉ r := fun hh => ha (by simp [hh])
      have ht' := graft hab hz (ih tail hr) (by simp [haz, har]) (by simp [hbz, hb])
      simpa [substSet, Finset.erase_insert hzr] using ht'
    · have hzr : z ∉ r := fun hh => hout (by simp [hh])
      have ht := live_card tail
      rw [Finset.card_insert_of_notMem hzr] at ht
      have h1 := Finset.card_insert_le a r
      omega

end Tight
namespace Tight

structure Tiles (s : Finset ℕ) (z : ℕ) where
  row : ℕ → ℕ → Prop
  col : ℕ → ℕ → Prop
  row_ok : ∀ {i w}, row i w → w ∈ s ∧ w.testBit i = true
  col_ok : ∀ {j w}, col j w → w ∈ s ∧ w.testBit j = false
  cell : ∀ {i j}, z.testBit i = true → z.testBit j = false → ∃! w, row i w ∧ col j w

def Tiles.leaf (w : ℕ) : Tiles {w} w where
  row i v := v = w ∧ w.testBit i = true
  col j v := v = w ∧ w.testBit j = false
  row_ok := by rintro i v ⟨rfl, hi⟩; exact ⟨by simp, hi⟩
  col_ok := by rintro j v ⟨rfl, hj⟩; exact ⟨by simp, hj⟩
  cell := by intro i j hi hj; exact ⟨w, ⟨⟨rfl, hi⟩, ⟨rfl, hj⟩⟩, fun v hv => hv.1.1⟩

theorem unique_left {l r : Finset ℕ} (hd : Disjoint l r)
    {x y : ℕ} (a : Tiles l x) (b : Tiles r y) (i j : ℕ)
    (h : ∃! w, a.row i w ∧ a.col j w) :
    ∃! w, (a.row i w ∨ b.row i w) ∧ a.col j w := by
  rw [Finset.disjoint_left] at hd
  obtain ⟨w, ⟨hp, hn⟩, hu⟩ := h
  refine ⟨w, ⟨Or.inl hp, hn⟩, ?_⟩
  rintro v ⟨ha | hb, hc⟩
  · exact hu v ⟨ha, hc⟩
  · exact False.elim (hd (a.col_ok hc).1 (b.row_ok hb).1)

theorem unique_col_left {l r : Finset ℕ} (hd : Disjoint l r)
    {x y : ℕ} (a : Tiles l x) (b : Tiles r y) (i j : ℕ)
    (h : ∃! w, a.row i w ∧ a.col j w) :
    ∃! w, a.row i w ∧ (a.col j w ∨ b.col j w) := by
  rw [Finset.disjoint_left] at hd
  obtain ⟨w, ⟨hp, hn⟩, hu⟩ := h
  refine ⟨w, ⟨hp, Or.inl hn⟩, ?_⟩
  rintro v ⟨hr, ha | hb⟩
  · exact hu v ⟨hr, ha⟩
  · exact False.elim (hd (a.row_ok hr).1 (b.col_ok hb).1)

def Tiles.meet {l r : Finset ℕ} {x y : ℕ} (hd : Disjoint l r) (a : Tiles l x) (b : Tiles r y) :
    Tiles (l ∪ r) (x &&& y) where
  row i w := a.row i w ∨ b.row i w
  col j w := if x.testBit j then b.col j w else a.col j w
  row_ok := by
    rintro i w (hw | hw)
    · exact ⟨Finset.mem_union_left _ (a.row_ok hw).1, (a.row_ok hw).2⟩
    · exact ⟨Finset.mem_union_right _ (b.row_ok hw).1, (b.row_ok hw).2⟩
  col_ok := by
    intro j w hw
    split at hw
    · exact ⟨Finset.mem_union_right _ (b.col_ok hw).1, (b.col_ok hw).2⟩
    · exact ⟨Finset.mem_union_left _ (a.col_ok hw).1, (a.col_ok hw).2⟩
  cell := by
    intro i j hi hj
    simp only [Nat.testBit_land, Bool.and_eq_true] at hi
    cases hx : x.testBit j with
    | false => simpa only [hx, Bool.false_eq_true, if_false] using unique_left hd a b i j (a.cell hi.1 hx)
    | true =>
      have hy : y.testBit j = false := by simpa [Nat.testBit_land, hx] using hj
      simpa only [hx, if_true, or_comm (a := b.row i _)] using unique_left hd.symm b a i j (b.cell hi.2 hy)

def Tiles.join {l r : Finset ℕ} {x y : ℕ} (hd : Disjoint l r) (a : Tiles l x) (b : Tiles r y) :
    Tiles (l ∪ r) (x ||| y) where
  row i w := if x.testBit i then a.row i w else b.row i w
  col j w := a.col j w ∨ b.col j w
  row_ok := by
    intro i w hw
    split at hw
    · exact ⟨Finset.mem_union_left _ (a.row_ok hw).1, (a.row_ok hw).2⟩
    · exact ⟨Finset.mem_union_right _ (b.row_ok hw).1, (b.row_ok hw).2⟩
  col_ok := by
    rintro j w (hw | hw)
    · exact ⟨Finset.mem_union_left _ (a.col_ok hw).1, (a.col_ok hw).2⟩
    · exact ⟨Finset.mem_union_right _ (b.col_ok hw).1, (b.col_ok hw).2⟩
  cell := by
    intro i j hi hj
    simp only [Nat.testBit_lor, Bool.or_eq_false_iff] at hj
    cases hx : x.testBit i with
    | true => simpa only [hx, if_true] using unique_col_left hd a b i j (a.cell hx hj.1)
    | false =>
      have hy : y.testBit i = true := by simpa [Nat.testBit_lor, hx] using hi
      simpa only [hx, Bool.false_eq_true, if_false, or_comm (a := b.col j _)] using
        unique_col_left hd.symm b a i j (b.cell hy hj.2)

theorem tiles_exist {s : Finset ℕ} {w : ℕ} (t : Tree bopP s w) : Nonempty (Tiles s w) := by
  induction t with
  | leaf w => exact ⟨Tiles.leaf w⟩
  | node tl tr hd hop ihl ihr =>
    obtain ⟨a⟩ := ihl
    obtain ⟨b⟩ := ihr
    simp only [bopP, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hop
    rcases hop.1 with rfl | rfl
    · exact ⟨Tiles.meet hd a b⟩
    · exact ⟨Tiles.join hd a b⟩

end Tight
namespace Tight

def thin (n : ℕ) : Bool := Nat.beq (n &&& (n - 1)) 0
def single (n : ℕ) : ℕ := Bool.rec 0 n (thin n)

theorem one_index {n k j : ℕ} (ht : thin n = true) (hk : n.testBit k = true)
    (hj : n.testBit j = true) : k = j := by
  have hn : n ≠ 0 := by rintro rfl; simp at hk
  obtain ⟨s, rfl⟩ := (Nat.and_sub_one_eq_zero_iff_isPowerOfTwo hn).mp (Nat.beq_eq.mp ht)
  simp only [Nat.testBit_two_pow, decide_eq_true_eq] at hk hj
  omega

theorem thin_intro {n : ℕ} (h : ∀ k j, n.testBit k = true → n.testBit j = true → k = j) :
    thin n = true := by
  by_cases hn : n = 0
  · simp [thin, hn]
  · have hk := Nat.testBit_log2 hn
    apply Nat.beq_eq.mpr
    apply (Nat.and_sub_one_eq_zero_iff_isPowerOfTwo hn).mpr
    refine ⟨n.log2, Nat.eq_of_testBit_eq fun j => ?_⟩
    rw [Nat.testBit_two_pow]
    by_cases h1 : n.testBit j = true
    · simp [h1, h n.log2 j hk h1]
    · have hne : n.log2 ≠ j := by rintro rfl; exact h1 hk
      simp [hne, Bool.eq_false_iff.mpr h1]

theorem single_bit {n k : ℕ} (h : (single n).testBit k = true) : thin n = true ∧ n.testBit k = true := by
  cases ht : thin n <;> simp_all [single]

def profile (v : Bool) (ws : List ℕ) (i : ℕ) : ℕ := enc (ws.map fun w => w.testBit i == v)

theorem prof_bit {ws : List ℕ} {i k : ℕ} {v : Bool} :
    (profile v ws i).testBit k = true ↔ ∃ w, ws[k]? = some w ∧ w.testBit i = v := by
  simp only [profile, testBit_enc, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases h : ws[k]? <;> simp

def forced (q : ℕ) : List ℕ → ℕ
  | [] => 0
  | c :: cs => single (q &&& c) ||| forced q cs

theorem forced_bit {q k : ℕ} {cs : List ℕ} (h : (forced q cs).testBit k = true) :
    ∃ c ∈ cs, (single (q &&& c)).testBit k = true := by
  induction cs with
  | nil => simp [forced] at h
  | cons c cs ih =>
    simp only [forced, Nat.testBit_lor, Bool.or_eq_true] at h
    rcases h with hl | hr
    · exact ⟨c, by simp, hl⟩
    · obtain ⟨u, hu, hb⟩ := ih hr
      exact ⟨u, by simp [hu], hb⟩

theorem forced_cell {ws : List ℕ} {z i j k : ℕ} (T : Tiles ws.toFinset z)
    (hi : z.testBit i = true) (hj : z.testBit j = false)
    (h : (single (profile true ws i &&& profile false ws j)).testBit k = true) :
    ∃ w, ws[k]? = some w ∧ T.row i w ∧ T.col j w := by
  obtain ⟨ht, hk⟩ := single_bit h
  obtain ⟨v, hv, _⟩ := T.cell hi hj
  obtain ⟨hr, hp⟩ := T.row_ok hv.1
  obtain ⟨_, hn⟩ := T.col_ok hv.2
  obtain ⟨m, hm⟩ := List.mem_iff_getElem?.mp (List.mem_toFinset.mp hr)
  have hh : (profile true ws i &&& profile false ws j).testBit m = true := by
    rw [Nat.testBit_land, Bool.and_eq_true]
    exact ⟨prof_bit.mpr ⟨v, hm, hp⟩, prof_bit.mpr ⟨v, hm, hn⟩⟩
  have he := one_index ht hk hh
  exact ⟨v, he ▸ hm, hv⟩

end Tight
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem smallExcluded (no : ∀ ws ∈ minorRoots, ws.Nodup → ¬live bopP uopP M60 10 ws.toFinset) :
    ¬build bopP uopP M60 10 smallBank.toFinset := by
  intro run
  obtain ⟨S,sub,h⟩ := compress run
  let l := smallBank.filter (fun x => decide (x ∈ S))
  have mem : l ∈ smallBank.sublists := List.mem_sublists.mpr List.filter_sublist
  have nd : l.Nodup := (by decide +kernel : smallBank.Nodup).filter _
  have eqn : l.toFinset = S := by
    ext x;simp only [l,List.mem_toFinset,List.mem_filter,decide_eq_true_eq]
    exact ⟨fun z => z.2,fun z => ⟨List.mem_toFinset.mp (sub z),z⟩⟩
  have hl := eqn ▸ h
  have sep := ncuts0_of_live nd hl (Or.inl (by decide +kernel))
  have member : l ∈ minorRoots := by
    rw [←minorRootList]
    exact List.mem_filter.mpr ⟨mem,beq_iff_eq.mpr sep⟩
  exact no l member nd hl
namespace Geometry

open Tight

def labels (i j : Nat) (ws : List Nat) : Nat := enc (ws.map fun w => w.testBit i && !w.testBit j)

theorem label_eq (i j : Nat) (ws : List Nat) :
    labels i j ws = profile true ws i &&& profile false ws j := by
  apply Nat.eq_of_testBit_eq
  intro k
  simp only [labels, profile, Nat.testBit_land, testBit_enc, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases ws[k]? with
  | none => rfl
  | some w => cases w.testBit i <;> cases w.testBit j <;> rfl

def clash (r c r₁ r₂ c₁ c₂ : Nat) (ws : List Nat) : Bool :=
  frcT (labels r c₁ ws) (fun a =>
  frcT (labels r c₂ ws) (fun b =>
    a != b && a != 0 && b != 0 && thin a && thin b &&
      (a == labels r₁ c ws) && (b == labels r₂ c ws)))

theorem uniqueIndex {a : Nat} (pos : a ≠ 0) (small : thin a = true) : a = 2^a.log2 := by
  obtain ⟨q, h⟩ := (Nat.and_sub_one_eq_zero_iff_isPowerOfTwo pos).mp (Nat.beq_eq.mp small)
  rw [h, Nat.log2_two_pow]

theorem clash_no {r c r₁ r₂ c₁ c₂ : Nat} {ws : List Nat} (nd : ws.Nodup)
    (hr : M60.testBit r = true) (hr1 : M60.testBit r₁ = true) (hr2 : M60.testBit r₂ = true)
    (hc : M60.testBit c = false) (hc1 : M60.testBit c₁ = false) (hc2 : M60.testBit c₂ = false)
    (T : Tiles ws.toFinset M60) : clash r c r₁ r₂ c₁ c₂ ws = false := by
  apply Bool.eq_false_iff.mpr
  intro yes
  simp only [clash,frcT_eq,Bool.and_eq_true,bne_iff_ne,beq_iff_eq] at yes
  rcases yes with ⟨⟨⟨⟨⟨⟨diff,apos⟩,bpos⟩,athin⟩,bthin⟩,ac⟩,bc⟩
  let a := labels r c₁ ws
  let b := labels r c₂ ws
  have abit : a.testBit a.log2 = true := Nat.testBit_log2 apos
  have bbit : b.testBit b.log2 = true := Nat.testBit_log2 bpos
  have da : a.log2 ≠ b.log2 := by
    intro he
    exact diff ((uniqueIndex apos athin).trans (he ▸ (uniqueIndex bpos bthin).symm))
  have use {i j k} (hp : M60.testBit i = true) (hn : M60.testBit j = false) {v : Nat}
      (hv : labels i j ws = v) (ht : thin v = true) (hk : v.testBit k = true) :
      ∃ w, ws[k]? = some w ∧ T.row i w ∧ T.col j w := by
    apply forced_cell T hp hn
    rw [←label_eq,hv,single,ht]
    exact hk
  obtain ⟨u,hu,ur,_⟩ := use hr hc1 (rfl : labels r c₁ ws = a) athin abit
  obtain ⟨u',hu',_,uc⟩ := use hr1 hc ac.symm athin abit
  obtain ⟨v,hv,vr,_⟩ := use hr hc2 (rfl : labels r c₂ ws = b) bthin bbit
  obtain ⟨v',hv',_,vc⟩ := use hr2 hc bc.symm bthin bbit
  have eu := Option.some.inj (hu.symm.trans hu'); subst u'
  have ev := Option.some.inj (hv.symm.trans hv'); subst v'
  have eqn := (T.cell hr hc).unique ⟨ur,uc⟩ ⟨vr,vc⟩
  have inBounds : a.log2 < ws.length := by
    by_contra! large
    simp [List.getElem?_eq_none large] at hu
  exact da (nd.eq_of_getElem?_eq inBounds (hu.trans ((congrArg some eqn).trans hv.symm)))

def row (n : Nat) : Nat := (n%10)*6
def col (n : Nat) : Nat := P+n%6
theorem row_positive (n : Nat) : M60.testBit (row n) = true := by
  rw [testBit_M60,decide_eq_true_eq]
  have h := Nat.mod_lt n (by decide : 0 < 10)
  change n%10*6 < 64
  omega
theorem col_negative (n : Nat) : M60.testBit (col n) = false := by
  rw [testBit_M60]; simp [col]

def badAt (code : Nat) (ws : List Nat) : Bool :=
  clash (row (code % 16)) (col ((code >>> 4) % 8))
    (row ((code >>> 7) % 16)) (row ((code >>> 11) % 16))
    (col ((code >>> 15) % 8)) (col ((code >>> 18) % 8)) ws

theorem badAt_no {ws : List Nat} {k} (nd : ws.Nodup) (hl : live bopP uopP M60 k ws.toFinset)
    (ln : len ws = k+1) (code : Nat) : badAt code ws = false := by
  have ht := tree_of_live hl (by rw [List.toFinset_card_of_nodup nd]; simpa [len_eq] using ln)
  obtain ⟨T⟩ := tiles_exist ht
  exact clash_no nd (row_positive _) (row_positive _) (row_positive _)
    (col_negative _) (col_negative _) (col_negative _) T

end Geometry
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

namespace ProofTable

def weight (ws : List Nat) : Nat :=
  List.rec (motive := fun _ => Nat) 7 (fun w _ h => w + 17*h) ws

def number (t : BT Nat) (i : Nat) : Nat := (btGet t i).getD 0

def entry (t : BT Nat) (b i : Nat) : Nat :=
  (number t (i / 8) >>> (b * (i%8))) % (2^b)

structure Layer where
  bucketN : Nat
  slots : Nat
  shiftBits : Nat
  certBits : Nat
  offs : BT Nat
  tags : BT Nat
  numBad : Nat
  whyBad : BT Nat
  rows : BT (List Nat)

def route (L : Layer) (n : Nat) : Nat :=
  let d := entry L.offs L.shiftBits (n%L.bucketN)
  entry L.tags L.certBits ((n/L.bucketN+d)%L.slots)

def checks (rows : BT (List Nat)) (p : List Nat → Bool) : Bool :=
  (btToList rows).all (fun ws => decide ws.Nodup && !p ws)

theorem check_node {t u : BT (List Nat)} {n p} (l : checks t p = true)
    (r : checks u p = true) : checks (.node n t u) p = true := by
  simpa only [checks,btToList,List.all_append,Bool.and_eq_true] using And.intro l r

theorem reject {t k p} (good : checks t p = true)
    (sound : ∀ ws, ws.Nodup → live bopP uopP M60 k ws.toFinset → p ws = true)
    {ws} (mem : ws ∈ btToList t) : ¬live bopP uopP M60 k ws.toFinset := by
  intro hl
  have h := Bool.and_eq_true_iff.mp (List.all_eq_true.mp good ws mem)
  have hy := sound ws (of_decide_eq_true h.1) hl
  simp [hy] at h

inductive WireTable where
  | none
  | branch (key a b c : Nat) (l r : WireTable)

def slow (G : List (List Nat × List Nat)) (i x : Nat) : Nat :=
  match G[i]? with
  | none => x
  | some pp => applyPerm pp.1 x

def wireGood (G : List (List Nat × List Nat)) : WireTable → Bool
  | .none => true
  | .branch x a b c l r => (slow G 1 x == a && slow G 2 x == b && slow G 3 x == c) &&
    (wireGood G l && wireGood G r)

def wireRead (G : List (List Nat × List Nat)) (i x : Nat) : WireTable → Nat
  | .none => slow G i x
  | .branch key a b c l r =>
    if x = key then if i=1 then a else if i=2 then b else if i=3 then c else slow G i x
    else if x < key then wireRead G i x l else wireRead G i x r

theorem wireRead_eq {G i x t} (h : wireGood G t = true) : wireRead G i x t = slow G i x := by
  induction t with
  | none => rfl
  | branch key a b c l r ihl ihr =>
    simp only [wireGood,Bool.and_eq_true,beq_iff_eq] at h
    by_cases e : x = key
    · subst x
      simp only [wireRead,ite_true]
      split
      · rename_i u;subst i; exact h.1.1.1.symm
      · split
        · rename_i u;subst i;exact h.1.1.2.symm
        · split
          · rename_i u;subst i;exact h.1.2.symm
          · rfl
    · simp only [wireRead,e,ite_false]
      split
      · exact ihl h.2.1
      · exact ihr h.2.2

theorem wireGood_at {G t} (v : wireGood G t = true) (i pp) (h : G[i]? = some pp) (x : Nat) :
    wireRead G i x t = applyPerm pp.1 x := by rw [wireRead_eq v];simp [slow,h]

def admissible (G : List (List Nat × List Nat)) (speed : Nat → Nat → Nat) (k : Nat) (L : Layer) (ws : List Nat) : Bool :=
  let s := sortL ws
  let tag := route L (weight s)
  if tag<L.numBad then
    !(len ws == k+1 && Geometry.badAt (entry L.whyBad 21 tag) ws)
  else
    let idx := tag-L.numBad
    match btGet L.rows (idx / 4) with
    | none => true
    | some r =>
      if idx % 4=0 then !(s == r) else
        match G[idx % 4]? with
        | none => true
        | some pp =>
          !(ws.all (fun x => Nat.ble x M2) && (sortL (ws.map (speed (idx % 4))) == r))

theorem admissible_ok {G : List (List Nat × List Nat)} (valid : G.all okPermPair = true)
    {speed : Nat → Nat → Nat} (same : ∀ i pp, G[i]? = some pp → ∀ x, speed i x = applyPerm pp.1 x)
    {k : Nat} {L : Layer} (no : ∀ r ∈ btToList L.rows, ¬live bopP uopP M60 k r.toFinset)
    (ws : List Nat) (nd : ws.Nodup) (hl : live bopP uopP M60 k ws.toFinset) :
    admissible G speed k L ws = true := by
  simp only [admissible]
  split
  · rename_i cut
    cases h : (len ws == k+1)
    · simp [h]
    · have ln : len ws = k+1 := beq_iff_eq.mp h
      simp [h,Geometry.badAt_no nd hl ln]
  · split
    · rfl
    · rename_i r found
      have dead := no r (btGet_mem _ _ r found)
      split
      · simp only [Bool.not_eq_true',Bool.eq_false_iff]
        intro e
        have eqn := beq_iff_eq.mp e
        exact dead (eqn ▸ (sortL_toFinset ws ▸ hl))
      · split
        · rfl
        · rename_i pp hp
          simp only [Bool.not_eq_true',Bool.eq_false_iff]
          intro h
          have he := Bool.and_eq_true_iff.mp h
          have hb : ∀ x ∈ ws.toFinset, x ≤ M2 := by
            intro x hx; exact Nat.ble_eq.mp (List.all_eq_true.mp he.1 x (List.mem_toFinset.mp hx))
          have orbit := live_applyPerm (List.all_eq_true.mp valid pp (List.mem_of_getElem? hp)) k _ hb hl
          have eqn := beq_iff_eq.mp he.2
          have eqf := funext (same _ pp hp)
          rw [eqf] at eqn
          apply dead
          rw [←eqn,sortL_toFinset]
          have same : (ws.map (applyPerm pp.1)).toFinset = ws.toFinset.image (applyPerm pp.1) := by ext x; simp
          rw [same];exact orbit

theorem advance {k : Nat} {p : List Nat → Bool}
    (base : ∀ ws, ws.Nodup → live bopP uopP M60 (k+1) ws.toFinset → p ws = true)
    (ws : List Nat) (nd : ws.Nodup) (hl : live bopP uopP M60 (k+2) ws.toFinset) :
    stepF (k+1) p ws = true := by
  rw [stepF_eq,Bool.or_eq_true]
  by_cases g : ws = [M60]
  · left; simp [g]
  · right
    obtain ⟨c,hc,ndc,lc⟩ := step_kidsL nd hl g
    exact List.any_eq_true.mpr ⟨c,hc,base c ndc lc⟩

end ProofTable
open ProofTable
private def s0 : Nat := 4032
private def s1 : Nat := 258048
private def s2 : Nat := 16515072
private def s3 : Nat := 4329327038400
private def s4 : Nat := 4329327292416
private def s5 : Nat := 277076930199552
private def s6 : Nat := 17732923532771328
private def s7 : Nat := (1*1152921504606846976+63)
private def s8 : Nat := (1*1152921504606846976+4095)
private def s9 : Nat := (2*1152921504606846976+4330383998976)
private def s10 : Nat := (3*1152921504606846976+1057226751)
private def s11 : Nat := (10*1152921504606846976+1134907107154329600)
private def s12 : Nat := (12*1152921504606846976+1152644426602905600)
private def s13 : Nat := (12*1152921504606846976+1152644426602909632)
private def s14 : Nat := (585610922974906400*1152921504606846976+0)
private def s15 : Nat := ((16*1152921504606846976+292805461487453200)*1152921504606846976+0)
private def s16 : Nat := ((16*1152921504606846976+292805461487453204)*1152921504606846976+17732991195021312)
private def s17 : Nat := ((16*1152921504606846976+292805461487453204)*1152921504606846976+17732991195025344)
private def s18 : Nat := ((16*1152921504606846976+292805461487453204)*1152921504606846976+17732991195279360)
private def s19 : Nat := ((16*1152921504606846976+292805461487453204)*1152921504606846976+17737320522055680)
private def s20 : Nat := ((16*1152921504606846976+292805461487453204)*1152921504606846976+18010068125220864)
private def s21 : Nat := ((16*1152921504606846976+292805461487453205)*1152921504606846976+17732991195021375)
private def s22 : Nat := ((16*1152921504606846976+292805461487453206)*1152921504606846976+17732992251985920)
private def s23 : Nat := ((16*1152921504606846976+292805461487453206)*1152921504606846976+17737321579020288)
private def s24 : Nat := ((16*1152921504606846976+292805461487453212)*1152921504606846976+1152640097292386304)
private def s25 : Nat := ((16*1152921504606846976+292805461487453212)*1152921504606846976+1152644426619420672)
private def s26 : Nat := ((16*1152921504606846976+292805461487453214)*1152921504606846976+1152640098349350912)
private def s27 : Nat := ((16*1152921504606846976+878416384462359601)*1152921504606846976+4095)
private def s28 : Nat := ((16*1152921504606846976+878416384462359601)*1152921504606846976+262143)
private def s29 : Nat := ((16*1152921504606846976+878416384462359601)*1152921504606846976+16519167)
private def s30 : Nat := ((16*1152921504606846976+878416384462359603)*1152921504606846976+1056968703)
private def s31 : Nat := ((16*1152921504606846976+878416384462359604)*1152921504606846976+17732991195021312)
private def s32 : Nat := ((16*1152921504606846976+878416384462359605)*1152921504606846976+17732991195025407)
private def s33 : Nat := ((16*1152921504606846976+878416384462359609)*1152921504606846976+1134911435424403455)
private def s34 : Nat := ((40*1152921504606846976+146402730743726600)*1152921504606846976+1152917106560335872)
private def s35 : Nat := ((40*1152921504606846976+146402730743726600)*1152921504606846976+1152917106560339904)
private def s36 : Nat := ((40*1152921504606846976+146402730743726600)*1152921504606846976+1152917106560593920)
private def s37 : Nat := ((40*1152921504606846976+146402730743726600)*1152921504606846976+1152917106576850944)
private def s38 : Nat := ((40*1152921504606846976+146402730743726600)*1152921504606846976+1152921435887370240)
private def s39 : Nat := ((40*1152921504606846976+146402730743726600)*1152921504606846976+1152921435887374272)
private def s40 : Nat := ((40*1152921504606846976+146402730743726600)*1152921504606846976+1152921435887628288)
private def s41 : Nat := ((40*1152921504606846976+146402730743726601)*1152921504606846976+1152917106560335935)
private def s42 : Nat := ((40*1152921504606846976+146402730743726602)*1152921504606846976+1152917107617300480)
private def s43 : Nat := ((40*1152921504606846976+146402730743726602)*1152921504606846976+1152917107617304512)
private def s44 : Nat := ((40*1152921504606846976+146402730743726602)*1152921504606846976+1152921436944334848)
private def s45 : Nat := ((40*1152921504606846976+146402730743726604)*1152921504606846976+1152917174206070784)
private def s46 : Nat := ((40*1152921504606846976+146402730743726604)*1152921504606846976+1152921503533105152)
private def s47 : Nat := ((44*1152921504606846976+219604096115589890)*1152921504606846976+1056968640)
private def s48 : Nat := ((44*1152921504606846976+219604096115589890)*1152921504606846976+1057226688)
private def s49 : Nat := ((44*1152921504606846976+219604096115589890)*1152921504606846976+1073483712)
private def s50 : Nat := ((44*1152921504606846976+219604096115589890)*1152921504606846976+4330384003008)
private def s51 : Nat := ((44*1152921504606846976+219604096115589890)*1152921504606846976+4330384261056)
private def s52 : Nat := ((44*1152921504606846976+219604096115589890)*1152921504606846976+277077987168192)
private def s53 : Nat := ((44*1152921504606846976+219604096115589890)*1152921504606846976+17732924589739968)
private def s54 : Nat := ((44*1152921504606846976+219604096115589891)*1152921504606846976+1056968703)
private def s55 : Nat := ((44*1152921504606846976+219604096115589894)*1152921504606846976+68702703552)
private def s56 : Nat := ((44*1152921504606846976+219604096115589894)*1152921504606846976+4398029737920)
private def s57 : Nat := ((44*1152921504606846976+219604096115589896)*1152921504606846976+1152917106560335872)
private def s58 : Nat := ((44*1152921504606846976+219604096115589898)*1152921504606846976+1134907107154333632)
private def s59 : Nat := ((44*1152921504606846976+219604096115589898)*1152921504606846976+1152917107617304512)
private def s60 : Nat := ((44*1152921504606846976+219604096115589898)*1152921504606846976+1152917107617562560)
private def s61 : Nat := ((44*1152921504606846976+219604096115589898)*1152921504606846976+1152917107633819584)
private def s62 : Nat := ((44*1152921504606846976+219604096115589898)*1152921504606846976+1152921436944338880)
private def s63 : Nat := ((44*1152921504606846976+219604096115589899)*1152921504606846976+1152917107617304575)
private def s64 : Nat := ((44*1152921504606846976+219604096115589902)*1152921504606846976+1152917175263039424)
private def s65 : Nat := ((44*1152921504606846976+219604096115589902)*1152921504606846976+1152921504590073792)
private def s66 : Nat := ((56*1152921504606846976+439208192231179804)*1152921504606846976+1152917174222585856)
private def s67 : Nat := ((56*1152921504606846976+1024819115206086201)*1152921504606846976+1152917106560339967)
private def s68 : Nat := ((56*1152921504606846976+1024819115206086205)*1152921504606846976+1152917174222589951)
private def s69 : Nat := ((60*1152921504606846976+512409557603043094)*1152921504606846976+17732992251989952)
private def s70 : Nat := ((60*1152921504606846976+512409557603043102)*1152921504606846976+1152917175279554496)
private def s71 : Nat := ((60*1152921504606846976+1098020480577949491)*1152921504606846976+1056968703)
private def s72 : Nat := ((60*1152921504606846976+1098020480577949499)*1152921504606846976+1152917107617304575)
private def s73 : Nat := ((60*1152921504606846976+1098020480577949503)*1152921504606846976+1152917175279554559)
private def s74 : Nat := ((66*1152921504606846976+36600682685931649)*1152921504606846976+277076930457663)
private def s75 : Nat := ((66*1152921504606846976+36600682685931649)*1152921504606846976+277076930461695)
private def s76 : Nat := ((66*1152921504606846976+36600682685931649)*1152921504606846976+277076946972735)
private def s77 : Nat := ((66*1152921504606846976+36600682685931649)*1152921504606846976+281406257492031)
private def s78 : Nat := ((66*1152921504606846976+36600682685931649)*1152921504606846976+18010000463228991)
private def s79 : Nat := ((66*1152921504606846976+36600682685931651)*1152921504606846976+277077987422271)
private def s80 : Nat := ((66*1152921504606846976+36600682685931651)*1152921504606846976+281407314456639)
private def s81 : Nat := ((66*1152921504606846976+36600682685931653)*1152921504606846976+277144576192575)
private def s82 : Nat := ((66*1152921504606846976+36600682685931653)*1152921504606846976+281473903226943)
private def s83 : Nat := ((66*1152921504606846976+36600682685931657)*1152921504606846976+1135184183027822655)
private def s84 : Nat := ((70*1152921504606846976+109802048057794945)*1152921504606846976+277076930457663)
private def s85 : Nat := ((70*1152921504606846976+109802048057794948)*1152921504606846976+4396972769280)
private def s86 : Nat := ((70*1152921504606846976+109802048057794948)*1152921504606846976+4396972773312)
private def s87 : Nat := ((70*1152921504606846976+109802048057794948)*1152921504606846976+4396973027328)
private def s88 : Nat := ((70*1152921504606846976+109802048057794948)*1152921504606846976+4396989284352)
private def s89 : Nat := ((70*1152921504606846976+109802048057794948)*1152921504606846976+281473902968832)
private def s90 : Nat := ((70*1152921504606846976+109802048057794948)*1152921504606846976+17737320505540608)
private def s91 : Nat := ((70*1152921504606846976+109802048057794949)*1152921504606846976+4396972769343)
private def s92 : Nat := ((70*1152921504606846976+109802048057794949)*1152921504606846976+281473903226943)
private def s93 : Nat := ((70*1152921504606846976+109802048057794949)*1152921504606846976+281473919742015)
private def s94 : Nat := ((70*1152921504606846976+109802048057794949)*1152921504606846976+18014397435998271)
private def s95 : Nat := ((70*1152921504606846976+109802048057794950)*1152921504606846976+4398029733888)
private def s96 : Nat := ((70*1152921504606846976+109802048057794950)*1152921504606846976+4398029737920)
private def s97 : Nat := ((70*1152921504606846976+109802048057794951)*1152921504606846976+281474960195583)
private def s98 : Nat := ((70*1152921504606846976+109802048057794956)*1152921504606846976+1134911503070134272)
private def s99 : Nat := ((70*1152921504606846976+109802048057794956)*1152921504606846976+1134911503070138304)
private def s100 : Nat := ((70*1152921504606846976+109802048057794957)*1152921504606846976+1135188580000591935)
private def s101 : Nat := ((70*1152921504606846976+109802048057794958)*1152921504606846976+1134911504127098880)
private def s102 : Nat := ((82*1152921504606846976+329406144173384853)*1152921504606846976+18010068125478975)
private def s103 : Nat := ((82*1152921504606846976+915017067148291249)*1152921504606846976+277076930461695)
private def s104 : Nat := ((82*1152921504606846976+915017067148291253)*1152921504606846976+18010068125483007)
private def s105 : Nat := ((86*1152921504606846976+402607509545248148)*1152921504606846976+17737320522055680)
private def s106 : Nat := ((86*1152921504606846976+402607509545248149)*1152921504606846976+18014397452513343)
private def s107 : Nat := ((86*1152921504606846976+988218432520154549)*1152921504606846976+4396972773375)
private def s108 : Nat := ((86*1152921504606846976+988218432520154549)*1152921504606846976+281473903230975)
private def s109 : Nat := ((86*1152921504606846976+988218432520154549)*1152921504606846976+18014397452517375)
private def s110 : Nat := ((106*1152921504606846976+183003413429658249)*1152921504606846976+1152917106560593983)
private def s111 : Nat := ((110*1152921504606846976+256204778801521538)*1152921504606846976+1056968640)
private def s112 : Nat := ((110*1152921504606846976+256204778801521539)*1152921504606846976+277077987426303)
private def s113 : Nat := ((110*1152921504606846976+256204778801521540)*1152921504606846976+4396972769280)
private def s114 : Nat := ((110*1152921504606846976+256204778801521542)*1152921504606846976+4398029737920)
private def s115 : Nat := ((110*1152921504606846976+256204778801521542)*1152921504606846976+4398029995968)
private def s116 : Nat := ((110*1152921504606846976+256204778801521542)*1152921504606846976+4398046252992)
private def s117 : Nat := ((110*1152921504606846976+256204778801521542)*1152921504606846976+281474959937472)
private def s118 : Nat := ((110*1152921504606846976+256204778801521542)*1152921504606846976+17737321562509248)
private def s119 : Nat := ((110*1152921504606846976+256204778801521543)*1152921504606846976+4398029737983)
private def s120 : Nat := ((110*1152921504606846976+256204778801521543)*1152921504606846976+281474960195583)
private def s121 : Nat := ((110*1152921504606846976+256204778801521547)*1152921504606846976+1152917107617562623)
private def s122 : Nat := ((110*1152921504606846976+256204778801521548)*1152921504606846976+1152921503533105152)
private def s123 : Nat := ((110*1152921504606846976+256204778801521549)*1152921504606846976+1152921503533363263)
private def s124 : Nat := ((110*1152921504606846976+256204778801521550)*1152921504606846976+1134911504127102912)
private def s125 : Nat := ((110*1152921504606846976+256204778801521550)*1152921504606846976+1152921504590073792)
private def s126 : Nat := ((110*1152921504606846976+256204778801521551)*1152921504606846976+1152921504590331903)
private def s127 : Nat := ((126*1152921504606846976+549010240288974742)*1152921504606846976+17737321579024320)
private def s128 : Nat := ((126*1152921504606846976+1134621163263881143)*1152921504606846976+4398029737983)
private def s129 : Nat := ((129*1152921504606846976+18300341342965826)*1152921504606846976+1073737728)
private def s130 : Nat := ((129*1152921504606846976+18300341342965834)*1152921504606846976+1134911436498137088)
private def s131 : Nat := ((129*1152921504606846976+603911264317872232)*1152921504606846976+1134911435424399360)
private def s132 : Nat := ((129*1152921504606846976+603911264317872232)*1152921504606846976+1134911435424403392)
private def s133 : Nat := ((129*1152921504606846976+603911264317872232)*1152921504606846976+1134911435424657408)
private def s134 : Nat := ((129*1152921504606846976+603911264317872232)*1152921504606846976+1134911435440914432)
private def s135 : Nat := ((129*1152921504606846976+603911264317872232)*1152921504606846976+1135188512354598912)
private def s136 : Nat := ((129*1152921504606846976+603911264317872232)*1152921504606846976+1152644358957170688)
private def s137 : Nat := ((129*1152921504606846976+603911264317872233)*1152921504606846976+1134911435424399423)
private def s138 : Nat := ((129*1152921504606846976+603911264317872234)*1152921504606846976+1134911436481363968)
private def s139 : Nat := ((129*1152921504606846976+603911264317872234)*1152921504606846976+1134911436498137088)
private def s140 : Nat := ((129*1152921504606846976+603911264317872234)*1152921504606846976+1134911436498141120)
private def s141 : Nat := ((129*1152921504606846976+603911264317872234)*1152921504606846976+1135188513428336640)
private def s142 : Nat := ((129*1152921504606846976+603911264317872234)*1152921504606846976+1152644360030908416)
private def s143 : Nat := ((129*1152921504606846976+603911264317872235)*1152921504606846976+1134911436498137151)
private def s144 : Nat := ((129*1152921504606846976+603911264317872236)*1152921504606846976+1134911503070134272)
private def s145 : Nat := ((129*1152921504606846976+603911264317872238)*1152921504606846976+1134911504143872000)
private def s146 : Nat := ((145*1152921504606846976+311105802830419030)*1152921504606846976+17732992252243968)
private def s147 : Nat := ((145*1152921504606846976+896716725805325425)*1152921504606846976+4095)
private def s148 : Nat := ((145*1152921504606846976+896716725805325427)*1152921504606846976+1073741823)
private def s149 : Nat := ((145*1152921504606846976+896716725805325432)*1152921504606846976+1134911435424399360)
private def s150 : Nat := ((145*1152921504606846976+896716725805325433)*1152921504606846976+1134911435424403455)
private def s151 : Nat := ((145*1152921504606846976+896716725805325433)*1152921504606846976+1135188512354603007)
private def s152 : Nat := ((145*1152921504606846976+896716725805325435)*1152921504606846976+1134911436498141183)
private def s153 : Nat := ((145*1152921504606846976+896716725805325436)*1152921504606846976+1152644426619420672)
private def s154 : Nat := ((145*1152921504606846976+896716725805325437)*1152921504606846976+1152644426619424767)
private def s155 : Nat := ((145*1152921504606846976+896716725805325438)*1152921504606846976+1152644427676643328)
private def s156 : Nat := ((145*1152921504606846976+896716725805325439)*1152921504606846976+1152644427676647423)
private def s157 : Nat := ((169*1152921504606846976+164703072086692426)*1152921504606846976+1152917107634073600)
private def s158 : Nat := ((169*1152921504606846976+750313995061598824)*1152921504606846976+1152921435887370240)
private def s159 : Nat := ((169*1152921504606846976+750313995061598826)*1152921504606846976+1152921436961107968)
private def s160 : Nat := ((173*1152921504606846976+237904437458555714)*1152921504606846976+1073741760)
private def s161 : Nat := ((173*1152921504606846976+237904437458555722)*1152921504606846976+1152917107634077632)
private def s162 : Nat := ((173*1152921504606846976+823515360433462122)*1152921504606846976+1134911436481368000)
private def s163 : Nat := ((173*1152921504606846976+823515360433462122)*1152921504606846976+1134911436498141120)
private def s164 : Nat := ((173*1152921504606846976+823515360433462122)*1152921504606846976+1152921436944338880)
private def s165 : Nat := ((173*1152921504606846976+823515360433462122)*1152921504606846976+1152921436961112000)
private def s166 : Nat := ((185*1152921504606846976+1043119456549052025)*1152921504606846976+1152921435887374335)
private def s167 : Nat := ((189*1152921504606846976+1116320821920915323)*1152921504606846976+1152921436944338943)
private def s168 : Nat := ((195*1152921504606846976+54901024028897475)*1152921504606846976+277078003937343)
private def s169 : Nat := ((195*1152921504606846976+640511947003803881)*1152921504606846976+1135188512354857023)
private def s170 : Nat := ((195*1152921504606846976+640511947003803883)*1152921504606846976+1135188513428336703)
private def s171 : Nat := ((199*1152921504606846976+128102389400760774)*1152921504606846976+4398046507008)
private def s172 : Nat := ((199*1152921504606846976+128102389400760775)*1152921504606846976+281474976706623)
private def s173 : Nat := ((199*1152921504606846976+713713312375667180)*1152921504606846976+1134911503070134272)
private def s174 : Nat := ((199*1152921504606846976+713713312375667181)*1152921504606846976+1135188580000591935)
private def s175 : Nat := ((199*1152921504606846976+713713312375667182)*1152921504606846976+1134911504143872000)
private def s176 : Nat := ((199*1152921504606846976+713713312375667183)*1152921504606846976+1135188581074071615)
private def s177 : Nat := ((211*1152921504606846976+933317408491257081)*1152921504606846976+1135188512354861055)
private def s178 : Nat := ((215*1152921504606846976+1006518773863120381)*1152921504606846976+1134911503070138367)
private def s179 : Nat := ((239*1152921504606846976+274505120144487366)*1152921504606846976+4398046511040)
private def s180 : Nat := ((239*1152921504606846976+860116043119393774)*1152921504606846976+1134911504127102912)
private def s181 : Nat := ((239*1152921504606846976+860116043119393774)*1152921504606846976+1134911504143876032)
private def s182 : Nat := ((255*1152921504606846976+1152921504606846975)*1152921504606846976+1134911504127102975)
private def symmetries : List (List Nat × List Nat) := [([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63]),([29, 28, 27, 26, 25, 24, 11, 10, 9, 8, 7, 6, 17, 16, 15, 14, 13, 12, 47, 46, 45, 44, 43, 42, 5, 4, 3, 2, 1, 0, 59, 58, 57, 56, 55, 54, 41, 40, 39, 38, 37, 36, 23, 22, 21, 20, 19, 18, 53, 52, 51, 50, 49, 48, 35, 34, 33, 32, 31, 30, 61, 60, 63, 62],[29, 28, 27, 26, 25, 24, 11, 10, 9, 8, 7, 6, 17, 16, 15, 14, 13, 12, 47, 46, 45, 44, 43, 42, 5, 4, 3, 2, 1, 0, 59, 58, 57, 56, 55, 54, 41, 40, 39, 38, 37, 36, 23, 22, 21, 20, 19, 18, 53, 52, 51, 50, 49, 48, 35, 34, 33, 32, 31, 30, 61, 60, 63, 62]),([33, 34, 35, 30, 31, 32, 39, 40, 41, 36, 37, 38, 51, 52, 53, 48, 49, 50, 45, 46, 47, 42, 43, 44, 57, 58, 59, 54, 55, 56, 3, 4, 5, 0, 1, 2, 9, 10, 11, 6, 7, 8, 21, 22, 23, 18, 19, 20, 15, 16, 17, 12, 13, 14, 27, 28, 29, 24, 25, 26, 62, 63, 60, 61],[33, 34, 35, 30, 31, 32, 39, 40, 41, 36, 37, 38, 51, 52, 53, 48, 49, 50, 45, 46, 47, 42, 43, 44, 57, 58, 59, 54, 55, 56, 3, 4, 5, 0, 1, 2, 9, 10, 11, 6, 7, 8, 21, 22, 23, 18, 19, 20, 15, 16, 17, 12, 13, 14, 27, 28, 29, 24, 25, 26, 62, 63, 60, 61]),([56, 55, 54, 59, 58, 57, 38, 37, 36, 41, 40, 39, 50, 49, 48, 53, 52, 51, 20, 19, 18, 23, 22, 21, 32, 31, 30, 35, 34, 33, 26, 25, 24, 29, 28, 27, 8, 7, 6, 11, 10, 9, 44, 43, 42, 47, 46, 45, 14, 13, 12, 17, 16, 15, 2, 1, 0, 5, 4, 3, 63, 62, 61, 60],[56, 55, 54, 59, 58, 57, 38, 37, 36, 41, 40, 39, 50, 49, 48, 53, 52, 51, 20, 19, 18, 23, 22, 21, 32, 31, 30, 35, 34, 33, 26, 25, 24, 29, 28, 27, 8, 7, 6, 11, 10, 9, 44, 43, 42, 47, 46, 45, 14, 13, 12, 17, 16, 15, 2, 1, 0, 5, 4, 3, 63, 62, 61, 60])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem validSymmetries : symmetries.all okPermPair = true := by decide +kernel
private def s183 : Nat := 4329327034368
private def s184 : Nat := (2*1152921504606846976+1056964608)
private def s185 : Nat := (2*1152921504606846976+1056968640)
private def s186 : Nat := (4*1152921504606846976+67645734912)
private def s187 : Nat := (4*1152921504606846976+4396972769280)
private def s188 : Nat := (8*1152921504606846976+1134907106097364992)
private def s189 : Nat := (8*1152921504606846976+1134911435424399360)
private def s190 : Nat := ((4*1152921504606846976+73201365371863296)*1152921504606846976+0)
private def s191 : Nat := ((16*1152921504606846976+292805461487453204)*1152921504606846976+17737320522059712)
private def s192 : Nat := ((16*1152921504606846976+292805461487453204)*1152921504606846976+17737320522313728)
private def s193 : Nat := ((16*1152921504606846976+292805461487453205)*1152921504606846976+17732991195025407)
private def s194 : Nat := ((16*1152921504606846976+878416384462359601)*1152921504606846976+4329327038463)
private def s195 : Nat := ((16*1152921504606846976+878416384462359601)*1152921504606846976+4329327296511)
private def s196 : Nat := ((16*1152921504606846976+878416384462359601)*1152921504606846976+277076930203647)
private def s197 : Nat := ((16*1152921504606846976+878416384462359601)*1152921504606846976+17732923532775423)
private def s198 : Nat := ((16*1152921504606846976+878416384462359603)*1152921504606846976+4330384003071)
private def s199 : Nat := ((16*1152921504606846976+878416384462359605)*1152921504606846976+67645739007)
private def s200 : Nat := ((16*1152921504606846976+878416384462359605)*1152921504606846976+17732991195283455)
private def s201 : Nat := ((16*1152921504606846976+878416384462359605)*1152921504606846976+17737320522059775)
private def s202 : Nat := ((16*1152921504606846976+878416384462359605)*1152921504606846976+18010068125224959)
private def s203 : Nat := ((16*1152921504606846976+878416384462359607)*1152921504606846976+17732992251990015)
private def s204 : Nat := ((16*1152921504606846976+878416384462359609)*1152921504606846976+1134907106097369087)
private def s205 : Nat := ((16*1152921504606846976+878416384462359611)*1152921504606846976+1134907107154333695)
private def s206 : Nat := ((16*1152921504606846976+878416384462359613)*1152921504606846976+1152640097292390399)
private def s207 : Nat := ((16*1152921504606846976+878416384462359613)*1152921504606846976+1152644426619424767)
private def s208 : Nat := ((40*1152921504606846976+146402730743726592)*1152921504606846976+0)
private def s209 : Nat := ((40*1152921504606846976+146402730743726605)*1152921504606846976+1152917174206070847)
private def s210 : Nat := ((44*1152921504606846976+219604096115589891)*1152921504606846976+4330384003071)
private def s211 : Nat := ((44*1152921504606846976+219604096115589895)*1152921504606846976+68702703615)
private def s212 : Nat := ((60*1152921504606846976+1098020480577949495)*1152921504606846976+17732992251990015)
private def s213 : Nat := ((66*1152921504606846976+36600682685931648)*1152921504606846976+0)
private def s214 : Nat := ((66*1152921504606846976+36600682685931649)*1152921504606846976+281406257496063)
private def s215 : Nat := ((66*1152921504606846976+36600682685931649)*1152921504606846976+18010000463233023)
private def s216 : Nat := ((66*1152921504606846976+36600682685931651)*1152921504606846976+277077987426303)
private def s217 : Nat := ((66*1152921504606846976+36600682685931659)*1152921504606846976+1135184184084787263)
private def s218 : Nat := ((70*1152921504606846976+109802048057794948)*1152921504606846976+17737320505544640)
private def s219 : Nat := ((70*1152921504606846976+109802048057794949)*1152921504606846976+281473903230975)
private def s220 : Nat := ((70*1152921504606846976+109802048057794951)*1152921504606846976+281474960191551)
private def s221 : Nat := ((86*1152921504606846976+988218432520154549)*1152921504606846976+17737320522059775)
private def s222 : Nat := ((126*1152921504606846976+1134621163263881143)*1152921504606846976+17737321579024383)
private def s223 : Nat := ((129*1152921504606846976+18300341342965824)*1152921504606846976+0)
private def s224 : Nat := ((129*1152921504606846976+18300341342965826)*1152921504606846976+1073741760)
private def s225 : Nat := ((129*1152921504606846976+18300341342965826)*1152921504606846976+4330400772096)
private def s226 : Nat := ((129*1152921504606846976+18300341342965826)*1152921504606846976+4330400776128)
private def s227 : Nat := ((129*1152921504606846976+18300341342965826)*1152921504606846976+277078003937280)
private def s228 : Nat := ((129*1152921504606846976+18300341342965826)*1152921504606846976+17732924606509056)
private def s229 : Nat := ((129*1152921504606846976+18300341342965826)*1152921504606846976+17732924606513088)
private def s230 : Nat := ((129*1152921504606846976+18300341342965827)*1152921504606846976+1073737791)
private def s231 : Nat := ((129*1152921504606846976+18300341342965827)*1152921504606846976+1073741823)
private def s232 : Nat := ((129*1152921504606846976+18300341342965830)*1152921504606846976+68719472640)
private def s233 : Nat := ((129*1152921504606846976+18300341342965831)*1152921504606846976+68719472703)
private def s234 : Nat := ((129*1152921504606846976+18300341342965834)*1152921504606846976+1134907107171102720)
private def s235 : Nat := ((129*1152921504606846976+603911264317872226)*1152921504606846976+1073737728)
private def s236 : Nat := ((129*1152921504606846976+603911264317872232)*1152921504606846976+1152644358957174720)
private def s237 : Nat := ((129*1152921504606846976+603911264317872233)*1152921504606846976+1134911435424403455)
private def s238 : Nat := ((129*1152921504606846976+603911264317872235)*1152921504606846976+1134911436498141183)
private def s239 : Nat := ((129*1152921504606846976+603911264317872236)*1152921504606846976+1134911503070138304)
private def s240 : Nat := ((129*1152921504606846976+603911264317872237)*1152921504606846976+1134911503070134335)
private def s241 : Nat := ((145*1152921504606846976+896716725805325431)*1152921504606846976+17732992252248063)
private def s242 : Nat := ((145*1152921504606846976+896716725805325433)*1152921504606846976+1134911435424661503)
private def s243 : Nat := ((145*1152921504606846976+896716725805325433)*1152921504606846976+1134911435440918527)
private def s244 : Nat := ((145*1152921504606846976+896716725805325433)*1152921504606846976+1152644358957174783)
private def s245 : Nat := ((145*1152921504606846976+896716725805325435)*1152921504606846976+1134911436481368063)
private def s246 : Nat := ((145*1152921504606846976+896716725805325437)*1152921504606846976+1134911503070138367)
private def s247 : Nat := ((189*1152921504606846976+1116320821920915323)*1152921504606846976+1134911436481368063)
private def s248 : Nat := ((215*1152921504606846976+1006518773863120381)*1152921504606846976+1135188580000595967)
private def wires : WireTable := (.branch s219 s140 s201 s62 (.branch s41 s22 s232 s83 (.branch s22 s41 s83 s232 (.branch s12 s12 s10 s10 (.branch s184 s7 s188 s186 (.branch s183 s183 s0 s0 (.branch s1 s1 s6 s6 (.branch s0 s0 s183 s183 .none .none) (.branch s2 s5 s5 s2 .none .none)) (.branch s6 s6 s1 s1 (.branch s5 s2 s2 s5 .none .none) .none)) (.branch s187 s189 s8 s185 (.branch s186 s188 s7 s184 (.branch s185 s8 s189 s187 .none .none) .none) (.branch s189 s187 s185 s8 (.branch s188 s186 s184 s7 .none .none) .none))) (.branch s19 s38 s75 s224 (.branch s16 s34 s74 s129 (.branch s190 s14 s14 s190 (.branch s14 s190 s190 s14 .none .none) .none) (.branch s18 s36 s78 s228 (.branch s17 s35 s77 s225 .none .none) .none)) (.branch s20 s37 s76 s227 (.branch s192 s40 s215 s229 (.branch s191 s39 s214 s226 .none .none) .none) (.branch s193 s43 s82 s130 (.branch s21 s42 s81 s234 .none .none) .none)))) (.branch s201 s62 s219 s140 (.branch s196 s49 s88 s135 (.branch s28 s48 s90 s136 (.branch s27 s47 s85 s131 (.branch s24 s45 s79 s230 .none .none) .none) (.branch s195 s51 s218 s236 (.branch s29 s52 s89 s134 .none .none) .none)) (.branch s31 s57 s84 s235 (.branch s198 s210 s99 s239 (.branch s197 s53 s87 s133 .none .none) .none) (.branch s200 s60 s94 s142 (.branch s32 s59 s92 s139 .none .none) .none))) (.branch s208 s15 s223 s213 (.branch s205 s211 s101 s240 (.branch s203 s63 s100 s145 (.branch s202 s61 s93 s141 .none .none) .none) (.branch s207 s65 s97 s238 (.branch s206 s64 s220 s143 .none .none) .none)) (.branch s36 s18 s228 s78 (.branch s35 s17 s225 s77 (.branch s34 s16 s129 s74 .none .none) .none) (.branch s38 s19 s224 s75 (.branch s37 s20 s227 s76 .none .none) .none))))) (.branch s69 s67 s169 s171 (.branch s56 s33 s237 s96 (.branch s49 s196 s135 s88 (.branch s46 s25 s231 s216 (.branch s43 s193 s130 s82 (.branch s42 s21 s234 s81 .none .none) (.branch s45 s24 s230 s79 .none .none)) (.branch s48 s28 s136 s90 (.branch s47 s27 s131 s85 .none .none) .none)) (.branch s53 s197 s133 s87 (.branch s52 s29 s134 s89 (.branch s50 s194 s132 s86 .none .none) .none) (.branch s55 s204 s137 s95 (.branch s54 s30 s144 s98 .none .none) .none))) (.branch s62 s201 s140 s219 (.branch s59 s32 s139 s92 (.branch s58 s199 s138 s91 (.branch s57 s31 s235 s84 .none .none) .none) (.branch s61 s202 s141 s93 (.branch s60 s200 s142 s94 .none .none) .none)) (.branch s65 s207 s238 s97 (.branch s64 s206 s143 s220 (.branch s63 s203 s145 s100 .none .none) .none) (.branch s67 s69 s171 s169 (.branch s66 s66 s168 s168 .none .none) .none)))) (.branch s81 s234 s21 s42 (.branch s75 s224 s19 s38 (.branch s72 s212 s175 s174 (.branch s71 s71 s173 s173 (.branch s70 s68 s170 s172 .none .none) .none) (.branch s74 s129 s16 s34 (.branch s213 s223 s15 s208 .none .none) .none)) (.branch s214 s226 s191 s39 (.branch s77 s225 s17 s35 (.branch s76 s227 s20 s37 .none .none) .none) (.branch s79 s230 s24 s45 (.branch s78 s228 s18 s36 .none .none) .none))) (.branch s87 s133 s197 s53 (.branch s217 s233 s26 s209 (.branch s83 s232 s22 s41 (.branch s82 s130 s193 s43 .none .none) .none) (.branch s86 s132 s194 s50 (.branch s85 s131 s27 s47 .none .none) .none)) (.branch s90 s136 s28 s48 (.branch s89 s134 s29 s52 (.branch s88 s135 s196 s49 .none .none) .none) (.branch s92 s139 s32 s59 (.branch s91 s138 s199 s58 .none .none) .none)))))) (.branch s237 s96 s56 s33 (.branch s121 s241 s155 s123 (.branch s108 s163 s221 s164 (.branch s102 s157 s102 s157 (.branch s96 s237 s33 s56 (.branch s94 s142 s200 s60 (.branch s93 s141 s202 s61 .none .none) (.branch s95 s137 s204 s55 .none .none)) (.branch s98 s144 s30 s54 (.branch s97 s238 s207 s65 .none .none) .none)) (.branch s105 s158 s103 s160 (.branch s104 s161 s106 s159 (.branch s103 s160 s105 s158 .none .none) .none) (.branch s107 s162 s107 s162 (.branch s106 s159 s104 s161 .none .none) .none))) (.branch s115 s242 s244 s118 (.branch s112 s148 s153 s122 (.branch s111 s147 s149 s113 (.branch s110 s146 s146 s110 .none .none) .none) (.branch s114 s150 s150 s114 (.branch s113 s149 s147 s111 .none .none) .none)) (.branch s118 s244 s242 s115 (.branch s117 s243 s243 s117 (.branch s116 s151 s151 s116 .none .none) .none) (.branch s120 s152 s154 s125 (.branch s119 s245 s246 s124 .none .none) .none)))) (.branch s227 s76 s37 s20 (.branch s127 s166 s177 s179 (.branch s124 s246 s245 s119 (.branch s123 s155 s241 s121 (.branch s122 s153 s148 s112 .none .none) .none) (.branch s126 s156 s156 s126 (.branch s125 s154 s152 s120 .none .none) .none)) (.branch s129 s74 s34 s16 (.branch s223 s213 s208 s15 (.branch s128 s247 s178 s180 .none .none) .none) (.branch s226 s214 s39 s191 (.branch s224 s75 s38 s19 .none .none) .none))) (.branch s132 s86 s50 s194 (.branch s130 s82 s43 s193 (.branch s231 s216 s46 s25 (.branch s230 s79 s45 s24 .none .none) .none) (.branch s131 s85 s47 s27 (.branch s235 s84 s57 s31 .none .none) .none)) (.branch s135 s88 s49 s196 (.branch s134 s89 s52 s29 (.branch s133 s87 s53 s197 .none .none) .none) (.branch s137 s95 s55 s204 (.branch s136 s90 s48 s28 .none .none) .none))))) (.branch s155 s123 s121 s241 (.branch s241 s121 s123 s155 (.branch s143 s220 s64 s206 (.branch s140 s219 s62 s201 (.branch s139 s92 s59 s32 (.branch s138 s91 s58 s199 .none .none) .none) (.branch s142 s94 s60 s200 (.branch s141 s93 s61 s202 .none .none) .none)) (.branch s145 s100 s63 s203 (.branch s144 s98 s54 s30 (.branch s238 s97 s65 s207 .none .none) .none) (.branch s148 s112 s122 s153 (.branch s146 s110 s110 s146 .none .none) .none))) (.branch s244 s118 s115 s242 (.branch s242 s115 s118 s244 (.branch s150 s114 s114 s150 (.branch s149 s113 s111 s147 .none .none) .none) (.branch s151 s116 s116 s151 (.branch s243 s117 s117 s243 .none .none) .none)) (.branch s153 s122 s112 s148 (.branch s152 s120 s125 s154 (.branch s245 s119 s124 s246 .none .none) .none) (.branch s154 s125 s120 s152 (.branch s246 s124 s119 s245 .none .none) .none)))) (.branch s168 s168 s66 s66 (.branch s161 s104 s159 s106 (.branch s158 s105 s160 s103 (.branch s157 s102 s157 s102 (.branch s156 s126 s126 s156 .none .none) .none) (.branch s160 s103 s158 s105 (.branch s159 s106 s161 s104 .none .none) .none)) (.branch s164 s221 s163 s108 (.branch s163 s108 s164 s221 (.branch s162 s107 s162 s107 .none .none) .none) (.branch s166 s127 s179 s177 (.branch s165 s109 s165 s109 .none .none) .none))) (.branch s175 s174 s72 s212 (.branch s171 s169 s67 s69 (.branch s170 s172 s70 s68 (.branch s169 s171 s69 s67 .none .none) .none) (.branch s173 s173 s71 s71 (.branch s172 s170 s68 s70 .none .none) .none)) (.branch s179 s177 s166 s127 (.branch s177 s179 s127 s166 (.branch s176 s176 s73 s73 .none .none) .none) (.branch s181 s248 s167 s222 (.branch s180 s178 s247 s128 .none .none) .none)))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem validWires : wireGood symmetries wires = true := by decide +kernel
private def fastWord (i w : Nat) := wireRead symmetries i w wires
private theorem fast_eq (i pp) (h : symmetries[i]? = some pp) (x : Nat) : fastWord i x = applyPerm pp.1 x := wireGood_at validWires i pp h x
private def disp3a0 : BT Nat := (.leaf 17707520)
private def disp3 : BT Nat := disp3a0
private def tags3a0 : BT Nat := (.node 2 (.node 1 (.leaf 1913680256) (.leaf 117440515)) (.node 1 (.leaf 537134439) (.leaf 417908)))
private def tags3 : BT Nat := tags3a0
private def bad3a0 : BT Nat := (.node 1 (.leaf ((83614725983440*1152921504606846976+10807656022052096)*1152921504606846976+434197348816556723)) (.leaf 858114))
private def bad3 : BT Nat := bad3a0
private def refs3 : BT (List Nat) := .empty
private def level3 : Layer := ⟨7,29,4,4,disp3,tags3,9,bad3,refs3⟩
private def disp4a0 : BT Nat := (.node 6 (.node 3 (.node 1 (.leaf 37015815208) (.node 1 (.leaf 80601958560) (.leaf 107374230818))) (.node 1 (.leaf 36641678086) (.node 1 (.leaf 34562115587) (.leaf 755920732224)))) (.node 3 (.node 1 (.leaf 8607761617) (.node 1 (.leaf 34363965632) (.leaf 34360924545))) (.node 2 (.node 1 (.leaf 10739811331) (.leaf 178393314)) (.node 1 (.leaf 7866449921) (.leaf 1148032)))))
private def disp4 : BT Nat := disp4a0
private def tags4a0 : BT Nat := (.node 16 (.node 8 (.node 4 (.node 2 (.node 1 (.leaf 1281328660480) (.leaf 18063802368)) (.node 1 (.leaf 930666332160) (.leaf 11379361257553966))) (.node 2 (.node 1 (.leaf 1879057024) (.leaf 172142368279694)) (.node 1 (.leaf 15331600148135973) (.leaf 12384898975281536)))) (.node 4 (.node 2 (.node 1 (.leaf 9932393389) (.leaf 52944128)) (.node 1 (.leaf 18874368) (.leaf 23245462518025640))) (.node 2 (.node 1 (.leaf 15200208430727168) (.leaf 893354218112)) (.node 1 (.leaf 927791087616) (.leaf 24769808078422016))))) (.node 8 (.node 4 (.node 2 (.node 1 (.leaf 4503702706592685) (.leaf 15399666712400768)) (.node 1 (.leaf 13511833524633639) (.leaf 255094057080485))) (.node 2 (.node 1 (.leaf 12121957107815205) (.leaf 153545245335)) (.node 1 (.leaf 15199648743101952) (.leaf 27185260234626203)))) (.node 4 (.node 2 (.node 1 (.leaf 25333687765158295) (.leaf 18775260629680155)) (.node 1 (.leaf 7262444416) (.leaf 41523201312456744))) (.node 2 (.node 1 (.leaf 242790206275614) (.leaf 4644365312)) (.node 1 (.leaf 7319635026252416) (.leaf 14919101570877450))))))
private def tags4a1 : BT Nat := (.node 12 (.node 6 (.node 3 (.node 1 (.leaf 251964619571535) (.node 1 (.leaf 25527781975054386) (.leaf 9235922121365787))) (.node 1 (.leaf 257137007660688) (.node 1 (.leaf 25425106936856630) (.leaf 24206848095703168)))) (.node 3 (.node 1 (.leaf 383273) (.node 1 (.leaf 211451708969618) (.leaf 13516144708))) (.node 1 (.leaf 26622036689404928) (.node 1 (.leaf 21023933633396753) (.leaf 43910101924315153))))) (.node 6 (.node 3 (.node 1 (.leaf 28825737163669504) (.node 1 (.leaf 197930003284001) (.leaf 47850756242692864))) (.node 1 (.leaf 8446664507547776) (.node 1 (.leaf 163464922683008) (.leaf 20830914957443072)))) (.node 3 (.node 1 (.leaf 31525403550466078) (.node 1 (.leaf 25452118305850927) (.leaf 20830503104661651))) (.node 2 (.node 1 (.leaf 25334372826170496) (.leaf 927713582336)) (.node 1 (.leaf 240575217664) (.leaf 23))))))
private def tags4 : BT Nat := (.node 32 tags4a0 tags4a1)
private def bad4a0 : BT Nat := (.node 4 (.node 2 (.node 1 (.leaf ((13248502869185*1152921504606846976+543353060035206680)*1152921504606846976+183253491326685875)) (.leaf ((14899919742275*1152921504606846976+302903984363703552)*1152921504606846976+443204552366326181))) (.node 1 (.leaf ((48430341557445*1152921504606846976+515383676806480320)*1152921504606846976+639726888025176256)) (.leaf ((72370501864656*1152921504606846976+380668698970638746)*1152921504606846976+1350961302176134)))) (.node 2 (.node 1 (.leaf ((85564646908179*1152921504606846976+13590564264238618)*1152921504606846976+76364412397042243)) (.leaf ((106380619085208*1152921504606846976+106410785808340610)*1152921504606846976+640867124910864978))) (.node 1 (.leaf ((106783943749784*1152921504606846976+250596411381438635)*1152921504606846976+28289897893468197)) (.node 1 (.leaf ((123970934434268*1152921504606846976+86393067567857723)*1152921504606846976+171147271881901008)) (.leaf (16259260664123*1152921504606846976+747630266682317095))))))
private def bad4 : BT Nat := bad4a0
private def rows4b0 : BT (List Nat) := (.node 1 (.leaf [s16,s27,s126,s141]) (.node 1 (.leaf [s16,s27,s126,s159,s176]) (.leaf [s20,s27,s126,s139])))
private def rows4b1 : BT (List Nat) := (.node 1 (.leaf [s13,s73,s74,s129]) (.node 1 (.leaf [s16,s126,s129,s151]) (.leaf [s32,s126,s129,s135])))
private def rows4b2 : BT (List Nat) := (.node 1 (.leaf [s20,s126,s129,s150]) (.leaf [s70,s102,s126,s129,s150]))
private def refs4 : BT (List Nat) := (.node 3 rows4b0 (.node 3 rows4b1 rows4b2))
private def level4 : Layer := ⟨101,449,5,7,disp4,tags4,69,bad4,refs4⟩
private def disp5a0 : BT Nat := (.node 16 (.node 8 (.node 4 (.node 2 (.node 1 (.leaf 568567838605313) (.leaf 720575961904447489)) (.node 1 (.leaf 5506148073480) (.leaf 651056040703426817))) (.node 2 (.node 1 (.leaf 866661466194247683) (.leaf (1*1152921504606846976+1087619310228341513))) (.node 1 (.leaf 72341268206583813) (.leaf 2252933768937986)))) (.node 4 (.node 2 (.node 1 (.leaf (1*1152921504606846976+72342384762945536)) (.leaf 360296770594408456)) (.node 1 (.leaf 144132797710204930) (.leaf 288538282726719488))) (.node 2 (.node 1 (.leaf 1080871620219772928) (.leaf 73184597752506435)) (.node 1 (.leaf 290484375139649024) (.leaf 51607306240))))) (.node 8 (.node 4 (.node 2 (.node 1 (.leaf 566339321075204) (.leaf 144989299955599105)) (.node 1 (.leaf 73188042566861058) (.leaf 360859737812041731))) (.node 2 (.node 1 (.leaf 1696572362458624) (.leaf 294682001280000)) (.node 1 (.leaf 578718049759134235) (.leaf 577875823802134784)))) (.node 4 (.node 2 (.node 1 (.leaf 217590121321529345) (.leaf 152841067056726017)) (.node 1 (.leaf 218707195187956225) (.leaf 6609971511817))) (.node 2 (.node 1 (.leaf 721422564567679747) (.leaf 217298870999187477)) (.node 1 (.leaf 10423370433103119) (.leaf 144115291222835712))))))
private def disp5a1 : BT Nat := (.node 16 (.node 8 (.node 4 (.node 2 (.node 1 (.leaf 144396663455810305) (.leaf 72062022266847744)) (.node 1 (.leaf 6756529067917568) (.leaf 216177180177662221))) (.node 2 (.node 1 (.leaf 286972535505921) (.leaf 77134060699386115)) (.node 1 (.leaf 576752122968670720) (.leaf (1*1152921504606846976+797139393331593507))))) (.node 4 (.node 2 (.node 1 (.leaf 290771493552784913) (.leaf 362545267914637316)) (.node 1 (.leaf 72620553505280002) (.leaf (2*1152921504606846976+650210525238198528)))) (.node 2 (.node 1 (.leaf 72623842543927312) (.leaf (1*1152921504606846976+144117434360595970))) (.node 1 (.leaf 3378799505582336) (.leaf 432663361776858371))))) (.node 8 (.node 4 (.node 2 (.node 1 (.leaf (1*1152921504606846976+216527971614195718)) (.leaf 391230396672)) (.node 1 (.leaf 4785100459999232) (.leaf 849939668738086))) (.node 2 (.node 1 (.leaf 146944240168143633) (.leaf 216764341533607461)) (.node 1 (.leaf 360288043255335170) (.leaf (2*1152921504606846976+720580347066515712))))) (.node 4 (.node 2 (.node 1 (.leaf 362549674282320129) (.leaf (6*1152921504606846976+505818238354260488))) (.node 1 (.leaf (2*1152921504606846976+4272728174363257)) (.leaf 2537698994031872))) (.node 2 (.node 1 (.leaf 217017254393546240) (.leaf 290764892321874432)) (.node 1 (.leaf 792666545988961280) (.leaf 12666421247934979))))))
private def disp5a2 : BT Nat := (.node 12 (.node 6 (.node 3 (.node 1 (.leaf 2319282361607) (.node 1 (.leaf 216172807984713216) (.leaf 507234400908870401))) (.node 1 (.leaf 1015885096995520520) (.node 1 (.leaf 144130585803358226) (.leaf 78813234802458753)))) (.node 3 (.node 1 (.leaf (3*1152921504606846976+375245743687992836)) (.node 1 (.leaf 441400051257314049) (.leaf (5*1152921504606846976+288839239377092870)))) (.node 1 (.leaf (1*1152921504606846976+291329951272076800)) (.node 1 (.leaf (1*1152921504606846976+465559615876838921)) (.leaf 73187930696843264))))) (.node 6 (.node 3 (.node 1 (.leaf (2*1152921504606846976+72058809598279687)) (.node 1 (.leaf (1*1152921504606846976+369023594521821184)) (.leaf (3*1152921504606846976+1460151813080583)))) (.node 1 (.leaf 219834168803066901) (.node 1 (.leaf (5*1152921504606846976+517131113694168349)) (.leaf 1081186539939168769)))) (.node 3 (.node 1 (.leaf 3239170801863173) (.node 1 (.leaf 75729967689907493) (.leaf 72339318359267585))) (.node 2 (.node 1 (.leaf 224058561313908751) (.leaf 165294084298572296)) (.node 1 (.leaf 936756505024137728) (.leaf 17315135557))))))
private def disp5 : BT Nat := (.node 32 disp5a0 (.node 32 disp5a1 disp5a2))
private def tags5a0 : BT Nat := (.node 16 (.node 8 (.node 4 (.node 2 (.node 1 (.leaf (552*1152921504606846976+3553632877578836)) (.leaf (1008*1152921504606846976+469595864448424537))) (.node 1 (.leaf (280*1152921504606846976+868517843652590692)) (.leaf 15954220941347))) (.node 2 (.node 1 (.leaf 346850296615403520) (.leaf (760*1152921504606846976+615869665509419238))) (.node 1 (.leaf (144*1152921504606846976+4746363570784)) (.leaf (768*1152921504606846976+1239770659864660))))) (.node 4 (.node 2 (.node 1 (.leaf (673*1152921504606846976+307758953042280448)) (.leaf (272*1152921504606846976+616187142910027872))) (.node 1 (.leaf 2430143230427205) (.leaf (1160*1152921504606846976+631742284102107136)))) (.node 2 (.node 1 (.leaf (56*1152921504606846976+736340888314235471)) (.leaf (736*1152921504606846976+579422026096967764))) (.node 1 (.leaf (1*1152921504606846976+360287983083768258)) (.leaf (3529*1152921504606846976+363248216542327828)))))) (.node 8 (.node 4 (.node 2 (.node 1 (.leaf (769*1152921504606846976+577903324309799043)) (.leaf (209*1152921504606846976+559856138435166243))) (.node 1 (.leaf (3*1152921504606846976+309201498900284485)) (.leaf (1*1152921504606846976+559155818263527012)))) (.node 2 (.node 1 (.leaf (304*1152921504606846976+1231499487835171)) (.leaf (297*1152921504606846976+559053982704861305))) (.node 1 (.leaf (769*1152921504606846976+576460752321529465)) (.leaf (553*1152921504606846976+972777532396947093))))) (.node 4 (.node 2 (.node 1 (.leaf (3440*1152921504606846976+1103458817763704922)) (.leaf (282*1152921504606846976+37263553158496098))) (.node 1 (.leaf 19210667160551493) (.leaf (1989*1152921504606846976+541681003198425088)))) (.node 2 (.node 1 (.leaf (321*1152921504606846976+363252968145044575)) (.leaf (928*1152921504606846976+630506353013598208))) (.node 1 (.leaf (105*1152921504606846976+363665820784044062)) (.leaf (272*1152921504606846976+974085118435091001)))))))
private def tags5a1 : BT Nat := (.node 16 (.node 8 (.node 4 (.node 2 (.node 1 (.leaf (361*1152921504606846976+1028021725365478484)) (.leaf (521*1152921504606846976+648523238207962745))) (.node 1 (.leaf (283*1152921504606846976+867148548888609913)) (.leaf (768*1152921504606846976+10874307515532020)))) (.node 2 (.node 1 (.leaf (552*1152921504606846976+2962922413020792)) (.leaf (553*1152921504606846976+796898476021514309))) (.node 1 (.leaf (1*1152921504606846976+91309229296009797)) (.leaf (1*1152921504606846976+705909222453295706))))) (.node 4 (.node 2 (.node 1 (.leaf (2744*1152921504606846976+9269963860)) (.leaf (672*1152921504606846976+1233597419749922))) (.node 1 (.leaf (272*1152921504606846976+3731953335233035)) (.leaf 206158430292))) (.node 2 (.node 1 (.leaf 540432009498215424) (.leaf (761*1152921504606846976+810651575058956409))) (.node 1 (.leaf (553*1152921504606846976+360293745334748244)) (.leaf (273*1152921504606846976+93036151301211136)))))) (.node 8 (.node 4 (.node 2 (.node 1 (.leaf 3805693893148898) (.leaf (384*1152921504606846976+12884919296))) (.node 1 (.leaf (136*1152921504606846976+3696764251058757)) (.leaf (3312*1152921504606846976+1236205963445378)))) (.node 2 (.node 1 (.leaf (1*1152921504606846976+364269233074339840)) (.leaf (265*1152921504606846976+362823169143521315))) (.node 1 (.leaf (769*1152921504606846976+650946628128079872)) (.leaf (1*1152921504606846976+648524466956271616))))) (.node 4 (.node 2 (.node 1 (.leaf 634024804717981736) (.leaf (280*1152921504606846976+1697180633057364))) (.node 1 (.leaf 725976260476715043) (.leaf (552*1152921504606846976+793870910092276332)))) (.node 2 (.node 1 (.leaf (761*1152921504606846976+887105978657450079)) (.leaf (768*1152921504606846976+630506297204200031))) (.node 1 (.leaf (161*1152921504606846976+379504834990082570)) (.leaf (802*1152921504606846976+39132525081198692)))))))
private def tags5a2 : BT Nat := (.node 16 (.node 8 (.node 4 (.node 2 (.node 1 (.leaf (968*1152921504606846976+613727608694429726)) (.leaf (673*1152921504606846976+361486515951675461))) (.node 1 (.leaf (217*1152921504606846976+1029256069153340928)) (.leaf (279*1152921504606846976+183524101280284672)))) (.node 2 (.node 1 (.leaf (1089*1152921504606846976+96027856071606312)) (.leaf (912*1152921504606846976+35184372106819))) (.node 1 (.leaf (6*1152921504606846976+666532761114771540)) (.leaf (864*1152921504606846976+2955550472030208))))) (.node 4 (.node 2 (.node 1 (.leaf (2056*1152921504606846976+343336532205855744)) (.leaf (41*1152921504606846976+561408369422805105))) (.node 1 (.leaf (672*1152921504606846976+1301821785374789)) (.leaf (768*1152921504606846976+595706603858083840)))) (.node 2 (.node 1 (.leaf (449*1152921504606846976+235984276623196303)) (.leaf (152*1152921504606846976+2962097219061348))) (.node 1 (.leaf (272*1152921504606846976+2427726265319491)) (.leaf (800*1152921504606846976+452789995237845040)))))) (.node 8 (.node 4 (.node 2 (.node 1 (.leaf (716*1152921504606846976+378302370993475673)) (.leaf (280*1152921504606846976+631737748600963072))) (.node 1 (.leaf (672*1152921504606846976+1414195055738880)) (.leaf 667755280739647060))) (.node 2 (.node 1 (.leaf 631914761244639625) (.leaf (577*1152921504606846976+739827575640328781))) (.node 1 (.leaf (1*1152921504606846976+451600358578332990)) (.leaf (1113*1152921504606846976+828667076861593635))))) (.node 4 (.node 2 (.node 1 (.leaf (144*1152921504606846976+1871643675206769)) (.leaf (273*1152921504606846976+797207502806850560))) (.node 1 (.leaf (705*1152921504606846976+92253437735018114)) (.leaf (896*1152921504606846976+2959818752035412)))) (.node 2 (.node 1 (.leaf (768*1152921504606846976+2432463328545349)) (.leaf (673*1152921504606846976+760615767896024576))) (.node 1 (.leaf (672*1152921504606846976+14118027264)) (.leaf (272*1152921504606846976+8346815955069)))))))
private def tags5a3 : BT Nat := (.node 16 (.node 8 (.node 4 (.node 2 (.node 1 (.leaf (693*1152921504606846976+54049805370916933)) (.leaf 616749263536032256)) (.node 1 (.leaf 3912066966749202) (.leaf (760*1152921504606846976+3941968937527391)))) (.node 2 (.node 1 (.leaf 10034491497949268) (.leaf (281*1152921504606846976+360294890330662435))) (.node 1 (.leaf (1060*1152921504606846976+1101836206115703990)) (.leaf (1*1152921504606846976+364861938583426117))))) (.node 4 (.node 2 (.node 1 (.leaf (280*1152921504606846976+3349112422924310)) (.leaf 22402559682560)) (.node 1 (.leaf (969*1152921504606846976+364094410725572096)) (.leaf (280*1152921504606846976+4670106944861804)))) (.node 2 (.node 1 (.leaf (320*1152921504606846976+6495760334969)) (.leaf (409*1152921504606846976+364545338836797028))) (.node 1 (.leaf (281*1152921504606846976+90079607792861292)) (.leaf (865*1152921504606846976+670473409179690528)))))) (.node 8 (.node 4 (.node 2 (.node 1 (.leaf 3347957774836224) (.leaf (704*1152921504606846976+630510544929965091))) (.node 1 (.leaf (773*1152921504606846976+598281934977949766)) (.leaf (672*1152921504606846976+2962097236344852)))) (.node 2 (.node 1 (.leaf (864*1152921504606846976+633463363389925410)) (.leaf (672*1152921504606846976+596909400847606307))) (.node 1 (.leaf (705*1152921504606846976+850482419273888325)) (.leaf (801*1152921504606846976+127332242589500963))))) (.node 4 (.node 2 (.node 1 (.leaf (553*1152921504606846976+707032362315939840)) (.leaf (872*1152921504606846976+129056769422973535))) (.node 1 (.leaf (1*1152921504606846976+579416240641829497)) (.leaf (921*1152921504606846976+812666157798361701)))) (.node 2 (.node 1 (.leaf (673*1152921504606846976+1027383665002563161)) (.leaf (673*1152921504606846976+373519715542301293))) (.node 1 (.leaf (673*1152921504606846976+95145139198079523)) (.leaf (801*1152921504606846976+561969543922880512)))))))
private def tags5a4 : BT Nat := (.node 16 (.node 8 (.node 4 (.node 2 (.node 1 (.leaf (408*1152921504606846976+957190851952090196)) (.leaf (233*1152921504606846976+361699819091395690))) (.node 1 (.leaf (688*1152921504606846976+506835633663135839)) (.leaf (2952*1152921504606846976+613723412116861524)))) (.node 2 (.node 1 (.leaf 612494295555911749) (.leaf (3133*1152921504606846976+486396536356404264))) (.node 1 (.leaf (873*1152921504606846976+362020675835701332)) (.leaf (672*1152921504606846976+6533057103429))))) (.node 4 (.node 2 (.node 1 (.leaf (568*1152921504606846976+4752940204066)) (.leaf (672*1152921504606846976+920740254796976646))) (.node 1 (.leaf 342279348822779904) (.leaf 579979271014187116))) (.node 2 (.node 1 (.leaf (1*1152921504606846976+579417554498922531)) (.leaf (1*1152921504606846976+849737788705369635))) (.node 1 (.leaf 2341025663413) (.leaf (7*1152921504606846976+471754479033692782)))))) (.node 8 (.node 4 (.node 2 (.node 1 (.leaf 5780086493796) (.leaf (280*1152921504606846976+1031893804792032768))) (.node 1 (.leaf (321*1152921504606846976+579423661271565396)) (.leaf (152*1152921504606846976+10533321419040829)))) (.node 2 (.node 1 (.leaf 2392699437070) (.leaf (849*1152921504606846976+558452882151047263))) (.node 1 (.leaf (673*1152921504606846976+90078877935010255)) (.leaf (281*1152921504606846976+360294842137313280))))) (.node 4 (.node 2 (.node 1 (.leaf (1*1152921504606846976+361512837497225296)) (.leaf (553*1152921504606846976+592405883637762627))) (.node 1 (.leaf (536*1152921504606846976+6871947684406)) (.leaf (864*1152921504606846976+256183198505025605)))) (.node 2 (.node 1 (.leaf 3701876214251574) (.leaf (320*1152921504606846976+18087983))) (.node 1 (.leaf 3377699720527942) (.leaf (578*1152921504606846976+46414123797315619)))))))
private def tags5a5 : BT Nat := (.node 16 (.node 8 (.node 4 (.node 2 (.node 1 (.leaf 923114185949234) (.leaf (769*1152921504606846976+583679679110621184))) (.node 1 (.leaf 1233888828519090) (.leaf (272*1152921504606846976+2964420812603392)))) (.node 2 (.node 1 (.leaf (3233*1152921504606846976+811881793613743124)) (.leaf (272*1152921504606846976+633461844720239175))) (.node 1 (.leaf (712*1152921504606846976+2434598337636864)) (.leaf 508660471739522169)))) (.node 4 (.node 2 (.node 1 (.leaf (320*1152921504606846976+1238889515712596)) (.leaf 4292493416878164)) (.node 1 (.leaf (768*1152921504606846976+2958520238997538)) (.leaf (1*1152921504606846976+372536878027243546)))) (.node 2 (.node 1 (.leaf (3024*1152921504606846976+1025093161764972)) (.leaf (770*1152921504606846976+273317995928933935))) (.node 1 (.leaf (808*1152921504606846976+634939587673001029)) (.leaf (3417*1152921504606846976+219566222227670641)))))) (.node 8 (.node 4 (.node 2 (.node 1 (.leaf (969*1152921504606846976+363666563272323168)) (.leaf (276*1152921504606846976+310502438564625690))) (.node 1 (.leaf (689*1152921504606846976+363244844728246304)) (.leaf (1*1152921504606846976+705905436860366003)))) (.node 2 (.node 1 (.leaf (704*1152921504606846976+93597936428826624)) (.leaf (952*1152921504606846976+793872274662096930))) (.node 1 (.leaf (552*1152921504606846976+615450821907990016)) (.leaf (865*1152921504606846976+360287976641301061))))) (.node 4 (.node 2 (.node 1 (.leaf (3385*1152921504606846976+365254745556303890)) (.leaf (769*1152921504606846976+270851442883988052))) (.node 1 (.leaf (281*1152921504606846976+583005058408906823)) (.leaf (281*1152921504606846976+373841320252344320)))) (.node 2 (.node 1 (.leaf (933*1152921504606846976+1136143168041386070)) (.leaf (553*1152921504606846976+577874260166121984))) (.node 1 (.leaf (766*1152921504606846976+491321999613755477)) (.leaf (760*1152921504606846976+22060579)))))))
private def tags5a6 : BT Nat := (.node 16 (.node 8 (.node 4 (.node 2 (.node 1 (.leaf (429*1152921504606846976+777053458415113300)) (.leaf (1969*1152921504606846976+885683909378746478))) (.node 1 (.leaf (561*1152921504606846976+576463100062626851)) (.leaf (552*1152921504606846976+724554459200667682)))) (.node 2 (.node 1 (.leaf (65*1152921504606846976+91273201376559193)) (.leaf (673*1152921504606846976+373343062864484465))) (.node 1 (.leaf (768*1152921504606846976+633883998532184099)) (.leaf (2592*1152921504606846976+720603771767406221))))) (.node 4 (.node 2 (.node 1 (.leaf (761*1152921504606846976+94047840171514473)) (.leaf (49*1152921504606846976+360292718572778496))) (.node 1 (.leaf (1*1152921504606846976+360681596187085450)) (.leaf (272*1152921504606846976+9290063384971810)))) (.node 2 (.node 1 (.leaf (3089*1152921504606846976+1128787366541568261)) (.leaf (1512*1152921504606846976+21356926711941198))) (.node 1 (.leaf (283*1152921504606846976+886547263454754352)) (.leaf (769*1152921504606846976+1030622989345882131)))))) (.node 8 (.node 4 (.node 2 (.node 1 (.leaf (553*1152921504606846976+417427404563987968)) (.leaf 633641060692918383)) (.node 1 (.leaf (968*1152921504606846976+3383486670221346)) (.leaf (272*1152921504606846976+3377711064330240)))) (.node 2 (.node 1 (.leaf (280*1152921504606846976+11547980715311104)) (.leaf (3249*1152921504606846976+92504455895318624))) (.node 1 (.leaf (1544*1152921504606846976+2451155171977283)) (.leaf (272*1152921504606846976+613721016438417017))))) (.node 4 (.node 2 (.node 1 (.leaf 633906048763314969) (.leaf (240*1152921504606846976+612496150293139552))) (.node 1 (.leaf 1044835169013614112) (.leaf (857*1152921504606846976+811865861119843011)))) (.node 2 (.node 1 (.leaf (672*1152921504606846976+14623235413114900)) (.leaf (553*1152921504606846976+559684897834455553))) (.node 1 (.leaf (281*1152921504606846976+565954591351903262)) (.leaf (1009*1152921504606846976+612496084140349545)))))))
private def tags5a7 : BT Nat := (.node 16 (.node 8 (.node 4 (.node 2 (.node 1 (.leaf (865*1152921504606846976+793871595808010413)) (.leaf (632*1152921504606846976+615867468632311760))) (.node 1 (.leaf (352*1152921504606846976+630506397870114916)) (.leaf (872*1152921504606846976+724101318374343780)))) (.node 2 (.node 1 (.leaf (768*1152921504606846976+345616091614062626)) (.leaf (769*1152921504606846976+1128928113683120163))) (.node 1 (.leaf (3560*1152921504606846976+540438499897706496)) (.leaf (281*1152921504606846976+91273014148333668))))) (.node 4 (.node 2 (.node 1 (.leaf (280*1152921504606846976+631946988141979666)) (.leaf (689*1152921504606846976+93027491102369792))) (.node 1 (.leaf (1768*1152921504606846976+1202387368855140)) (.leaf (321*1152921504606846976+576467354079733694)))) (.node 2 (.node 1 (.leaf (800*1152921504606846976+632938212364439648)) (.leaf 1125899933609556)) (.node 1 (.leaf (553*1152921504606846976+576466537624414308)) (.leaf (3464*1152921504606846976+3377699742591062)))))) (.node 8 (.node 4 (.node 2 (.node 1 (.leaf (1008*1152921504606846976+522422317477795840)) (.leaf (970*1152921504606846976+559645044834828288))) (.node 1 (.leaf (276*1152921504606846976+81739068823568384)) (.leaf (3*1152921504606846976+919618684879529567)))) (.node 2 (.node 1 (.leaf (768*1152921504606846976+11978408056)) (.leaf (769*1152921504606846976+1039176202168883295))) (.node 1 (.leaf (285*1152921504606846976+453744539131534336)) (.leaf (282*1152921504606846976+433407972037361760))))) (.node 4 (.node 2 (.node 1 (.leaf 613723352229487106) (.leaf 3840868993739912)) (.node 1 (.leaf (680*1152921504606846976+3805697506559488)) (.leaf (761*1152921504606846976+363249234562314821)))) (.node 2 (.node 1 (.leaf 83313887318) (.leaf (2944*1152921504606846976+634028157476816421))) (.node 1 (.leaf (138*1152921504606846976+129061056525384704)) (.leaf (281*1152921504606846976+846688080609683460)))))))
private def tags5a8 : BT Nat := (.node 16 (.node 8 (.node 4 (.node 2 (.node 1 (.leaf (768*1152921504606846976+868666978070646784)) (.leaf (802*1152921504606846976+633637774980143616))) (.node 1 (.leaf (280*1152921504606846976+11015124919823432)) (.leaf (232*1152921504606846976+3384309700379756)))) (.node 2 (.node 1 (.leaf (673*1152921504606846976+370948838422245897)) (.leaf (1041*1152921504606846976+651658152009306658))) (.node 1 (.leaf 20771381) (.leaf (768*1152921504606846976+634044747817735680))))) (.node 4 (.node 2 (.node 1 (.leaf (1*1152921504606846976+90071997267050530)) (.leaf (1*1152921504606846976+795801446460247040))) (.node 1 (.leaf (865*1152921504606846976+72064122430443564)) (.leaf (232*1152921504606846976+846692005578574436)))) (.node 2 (.node 1 (.leaf (3*1152921504606846976+738591706970303033)) (.leaf (1*1152921504606846976+360287993035227244))) (.node 1 (.leaf 1238336267135011) (.leaf (688*1152921504606846976+614269407279972404)))))) (.node 8 (.node 4 (.node 2 (.node 1 (.leaf (2131*1152921504606846976+1136145169081996800)) (.leaf (694*1152921504606846976+1136455231384121940))) (.node 1 (.leaf (745*1152921504606846976+490191088509001216)) (.leaf (760*1152921504606846976+632304537843131481)))) (.node 2 (.node 1 (.leaf (433*1152921504606846976+1029255035696528498)) (.leaf (896*1152921504606846976+723919463318335889))) (.node 1 (.leaf (865*1152921504606846976+577660743910722125)) (.leaf (682*1152921504606846976+93245951127109727))))) (.node 4 (.node 2 (.node 1 (.leaf (1801*1152921504606846976+472637458302902868)) (.leaf (800*1152921504606846976+1136989649863488612))) (.node 1 (.leaf (1*1152921504606846976+793867395198407252)) (.leaf (166*1152921504606846976+793161314118116447)))) (.node 2 (.node 1 (.leaf (865*1152921504606846976+364193448404771936)) (.leaf (873*1152921504606846976+651549993701736578))) (.node 1 (.leaf (3377*1152921504606846976+360783311461172224)) (.leaf (278*1152921504606846976+972785846401910292)))))))
private def tags5a9 : BT Nat := (.node 12 (.node 6 (.node 3 (.node 1 (.leaf (1728*1152921504606846976+8796093022303)) (.node 1 (.leaf (713*1152921504606846976+558448694953820229)) (.leaf (769*1152921504606846976+576466540073889792)))) (.node 1 (.leaf (632*1152921504606846976+2955487285135360)) (.node 1 (.leaf (672*1152921504606846976+3518446482361925)) (.leaf (3608*1152921504606846976+5785186765335))))) (.node 3 (.node 1 (.leaf (24*1152921504606846976+3344936792489984)) (.node 1 (.leaf (6*1152921504606846976+253650670917720148)) (.leaf 4754394699264))) (.node 1 (.leaf (760*1152921504606846976+631740559397286400)) (.node 1 (.leaf (969*1152921504606846976+579592164237919289)) (.leaf (633*1152921504606846976+451591422181376031)))))) (.node 6 (.node 3 (.node 1 (.leaf (1032*1152921504606846976+1218780756705376)) (.node 1 (.leaf (1*1152921504606846976+450364709103523924)) (.leaf (272*1152921504606846976+612489549322585772)))) (.node 1 (.leaf 4861460480) (.node 1 (.leaf (2225*1152921504606846976+650780866418573394)) (.leaf (1001*1152921504606846976+363391076160277061))))) (.node 3 (.node 1 (.leaf (552*1152921504606846976+633219722971509360)) (.node 1 (.leaf 669917875551646292) (.leaf (971*1152921504606846976+848084109488554044)))) (.node 2 (.node 1 (.leaf (672*1152921504606846976+630510544910811165)) (.leaf (280*1152921504606846976+793705436120656292))) (.node 1 (.leaf (553*1152921504606846976+560141738419446868)) (.leaf 3917010214400))))))
private def tags5 : BT Nat := (.node 160 (.node 64 (.node 32 tags5a0 tags5a1) (.node 32 tags5a2 (.node 32 tags5a3 tags5a4))) (.node 64 (.node 32 tags5a5 tags5a6) (.node 32 tags5a7 (.node 32 tags5a8 tags5a9))))
private def bad5a0 : BT Nat := (.node 9 (.node 4 (.node 2 (.node 1 (.leaf ((5646139847873*1152921504606846976+322641395624253080)*1152921504606846976+183253491326685875)) (.leaf ((9921378954434*1152921504606846976+145910461639287448)*1152921504606846976+210345470719996595))) (.node 1 (.leaf ((13798260093955*1152921504606846976+150872278208105640)*1152921504606846976+434197348816599731)) (.leaf ((14871331222531*1152921504606846976+303044790504459432)*1152921504606846976+452211755941204384)))) (.node 2 (.node 1 (.leaf ((18747675011587*1152921504606846976+525304574770005632)*1152921504606846976+496240616752132501)) (.leaf ((23956265258181*1152921504606846976+506411657712490952)*1152921504606846976+642572492520699953))) (.node 1 (.leaf ((48430879629579*1152921504606846976+13585742623558976)*1152921504606846976+803435512040962744)) (.node 1 (.leaf ((53103536518155*1152921504606846976+374016100929408257)*1152921504606846976+443068762644908418)) (.leaf ((71820880022736*1152921504606846976+371098412541544857)*1152921504606846976+787255647608912697)))))) (.node 5 (.node 2 (.node 1 (.leaf ((72372783584400*1152921504606846976+524783956017662362)*1152921504606846976+49342806814632531)) (.leaf ((84989121290515*1152921504606846976+13661988211531418)*1152921504606846976+193458063609971667))) (.node 1 (.leaf ((105956893701144*1152921504606846976+83892776933116322)*1152921504606846976+587175730585647682)) (.node 1 (.leaf ((106399946646872*1152921504606846976+217487901458471211)*1152921504606846976+13327736549149648)) (.leaf ((106509065711768*1152921504606846976+244509512107608363)*1152921504606846976+28289897893468432))))) (.node 2 (.node 1 (.leaf ((110501776520345*1152921504606846976+106411061055479427)*1152921504606846976+76373746164442050)) (.leaf ((111061733122457*1152921504606846976+238775000807818275)*1152921504606846976+171164904995984006))) (.node 1 (.leaf ((123477013193180*1152921504606846976+72318281413189299)*1152921504606846976+184447011797115842)) (.node 1 (.leaf ((130074086106589*1152921504606846976+590234059711758523)*1152921504606846976+747630261548488711)) (.leaf 1065941))))))
private def bad5 : BT Nat := bad5a0
private def rows5b0 : BT (List Nat) := (.node 1 (.leaf [s16,s27,s126,s129,s135]) (.node 1 (.leaf [s20,s27,s126,s129,s131]) (.leaf [s27,s70,s102,s126,s129,s131])))
private def rows5b1 : BT (List Nat) := (.node 1 (.leaf [s27,s61,s74,s85,s155]) (.node 1 (.leaf [s27,s59,s76,s85,s155]) (.leaf [s27,s59,s74,s88,s155])))
private def rows5b2 : BT (List Nat) := (.node 1 (.leaf [s5,s16,s27,s126,s139]) (.node 1 (.leaf [s16,s27,s65,s74,s139]) (.leaf [s16,s27,s74,s125,s141])))
private def rows5b3 : BT (List Nat) := (.node 1 (.leaf [s20,s27,s74,s125,s139]) (.node 1 (.leaf [s27,s37,s74,s114,s155]) (.leaf [s27,s34,s74,s116,s155])))
private def rows5b4 : BT (List Nat) := (.node 1 (.leaf [s27,s34,s76,s114,s155]) (.node 1 (.leaf [s16,s27,s59,s82,s139]) (.leaf [s16,s27,s43,s92,s139])))
private def rows5b5 : BT (List Nat) := (.node 1 (.leaf [s16,s27,s92,s126,s139,s157]) (.node 1 (.leaf [s16,s27,s92,s126,s139,s159]) (.leaf [s16,s27,s59,s92,s141])))
private def rows5b6 : BT (List Nat) := (.node 1 (.leaf [s16,s27,s59,s92,s159,s176]) (.node 1 (.leaf [s20,s27,s59,s92,s139]) (.leaf [s27,s47,s66,s92,s142])))
private def rows5b7 : BT (List Nat) := (.node 1 (.leaf [s27,s37,s47,s92,s155]) (.node 1 (.leaf [s27,s34,s49,s92,s155]) (.leaf [s27,s34,s47,s93,s155])))
private def rows5b8 : BT (List Nat) := (.node 1 (.leaf [s16,s27,s34,s97,s139]) (.node 1 (.leaf [s16,s27,s34,s126,s139,s172]) (.leaf [s16,s27,s34,s126,s139,s176])))
private def rows5b9 : BT (List Nat) := (.node 1 (.leaf [s16,s27,s110,s114,s141]) (.node 1 (.leaf [s16,s27,s112,s122,s141]) (.leaf [s16,s27,s34,s120,s141])))
private def rows5b10 : BT (List Nat) := (.node 1 (.leaf [s16,s27,s47,s123,s159,s176]) (.node 1 (.leaf [s16,s27,s34,s120,s159,s176]) (.leaf [s20,s27,s110,s114,s139])))
private def rows5b11 : BT (List Nat) := (.node 1 (.leaf [s20,s27,s112,s122,s139]) (.node 1 (.leaf [s20,s27,s34,s120,s139]) (.leaf [s27,s34,s102,s114,s155,s170])))
private def rows5b12 : BT (List Nat) := (.node 1 (.leaf [s2,s34,s74,s114,s156]) (.node 1 (.leaf [s10,s16,s34,s92,s139]) (.leaf [s59,s74,s88,s129,s154])))
private def rows5b13 : BT (List Nat) := (.node 1 (.leaf [s59,s70,s74,s92,s129,s154]) (.node 1 (.leaf [s59,s73,s74,s92,s129,s154]) (.leaf [s16,s70,s74,s126,s129,s150])))
private def rows5b14 : BT (List Nat) := (.node 1 (.leaf [s16,s65,s74,s129,s150]) (.node 1 (.leaf [s16,s74,s125,s129,s151]) (.leaf [s16,s59,s74,s126,s129,s154])))
private def rows5b15 : BT (List Nat) := (.node 1 (.leaf [s16,s65,s74,s129,s154]) (.node 1 (.leaf [s13,s32,s59,s74,s129]) (.leaf [s32,s65,s74,s129,s153])))
private def rows5b16 : BT (List Nat) := (.node 1 (.leaf [s32,s74,s125,s129,s154,s157]) (.node 1 (.leaf [s32,s59,s74,s126,s129,s154]) (.leaf [s32,s74,s125,s129,s154,s161])))
private def rows5b17 : BT (List Nat) := (.node 1 (.leaf [s32,s65,s74,s129,s154]) (.node 1 (.leaf [s20,s74,s125,s129,s150]) (.leaf [s70,s74,s102,s125,s129,s150])))
private def rows5b18 : BT (List Nat) := (.node 1 (.leaf [s66,s74,s125,s129,s154]) (.node 1 (.leaf [s68,s74,s125,s129,s154]) (.leaf [s73,s74,s125,s129,s154])))
private def rows5b19 : BT (List Nat) := (.node 1 (.leaf [s34,s76,s114,s129,s154]) (.node 1 (.leaf [s16,s59,s82,s129,s150]) (.leaf [s16,s59,s82,s129,s154])))
private def rows5b20 : BT (List Nat) := (.node 1 (.leaf [s32,s59,s82,s129,s153]) (.node 1 (.leaf [s32,s59,s82,s129,s154]) (.leaf [s16,s92,s126,s129,s150,s157])))
private def rows5b21 : BT (List Nat) := (.node 1 (.leaf [s16,s59,s92,s129,s151]) (.node 1 (.leaf [s32,s59,s92,s129,s135]) (.leaf [s20,s59,s92,s129,s150])))
private def rows5b22 : BT (List Nat) := (.node 1 (.leaf [s59,s70,s92,s102,s129,s150]) (.node 1 (.leaf [s59,s92,s102,s129,s154]) (.leaf [s59,s92,s104,s129,s154])))
private def rows5b23 : BT (List Nat) := (.node 1 (.leaf [s34,s49,s92,s129,s154]) (.node 1 (.leaf [s59,s66,s92,s129,s154]) (.leaf [s59,s68,s92,s129,s154])))
private def rows5b24 : BT (List Nat) := (.node 1 (.leaf [s16,s110,s114,s129,s151]) (.node 1 (.leaf [s16,s112,s122,s129,s151]) (.leaf [s32,s110,s114,s129,s135])))
private def rows5b25 : BT (List Nat) := (.node 1 (.leaf [s32,s112,s122,s129,s135]) (.node 1 (.leaf [s20,s110,s114,s129,s150]) (.leaf [s20,s112,s122,s129,s150])))
private def rows5b26 : BT (List Nat) := (.node 1 (.leaf [s34,s102,s120,s129,s154]) (.node 1 (.leaf [s34,s104,s120,s129,s154]) (.leaf [s34,s109,s120,s129,s154])))
private def rows5b27 : BT (List Nat) := (.node 1 (.leaf [s32,s59,s92,s139,s168]) (.leaf [s32,s59,s92,s102,s139]))
private def refs5 : BT (List Nat) := (.node 42 (.node 21 (.node 9 (.node 3 rows5b0 (.node 3 rows5b1 rows5b2)) (.node 6 (.node 3 rows5b3 rows5b4) (.node 3 rows5b5 rows5b6))) (.node 9 (.node 3 rows5b7 (.node 3 rows5b8 rows5b9)) (.node 6 (.node 3 rows5b10 rows5b11) (.node 3 rows5b12 rows5b13)))) (.node 21 (.node 9 (.node 3 rows5b14 (.node 3 rows5b15 rows5b16)) (.node 6 (.node 3 rows5b17 rows5b18) (.node 3 rows5b19 rows5b20))) (.node 9 (.node 3 rows5b21 (.node 3 rows5b22 rows5b23)) (.node 6 (.node 3 rows5b24 rows5b25) (.node 3 rows5b26 rows5b27)))))
private def level5 : Layer := ⟨709,2503,8,9,disp5,tags5,145,bad5,refs5⟩
private def disp6a0 : BT Nat := (.node 16 (.node 8 (.node 4 (.node 2 (.node 1 (.leaf (24*1152921504606846976+306315143673840144)) (.leaf (88*1152921504606846976+352049880634369))) (.node 1 (.leaf (32*1152921504606846976+212892939208704)) (.leaf 162235208959001108))) (.node 2 (.node 1 (.leaf (232*1152921504606846976+36415895844687362)) (.leaf (32*1152921504606846976+252412757175177737))) (.node 1 (.leaf (176*1152921504606846976+703055360298335745)) (.leaf 36029210812225537)))) (.node 4 (.node 2 (.node 1 (.leaf (32*1152921504606846976+18015228381888523)) (.leaf 72656763316338702)) (.node 1 (.leaf (40*1152921504606846976+54501142122201095)) (.leaf (248*1152921504606846976+216313657577981445)))) (.node 2 (.node 1 (.leaf (8*1152921504606846976+18331882492002365)) (.leaf (120*1152921504606846976+252201580342806528))) (.node 1 (.leaf (64*1152921504606846976+126102511178220032)) (.leaf (88*1152921504606846976+1055531297407552)))))) (.node 8 (.node 4 (.node 2 (.node 1 (.leaf (33*1152921504606846976+504651099748174858)) (.leaf (352*1152921504606846976+141704124448258))) (.node 1 (.leaf (48*1152921504606846976+288230994895438336)) (.leaf (72*1152921504606846976+18086830180927488)))) (.node 2 (.node 1 (.leaf 865009437071649795) (.leaf (208*1152921504606846976+36310479640743936))) (.node 1 (.leaf (120*1152921504606846976+612808201536019970)) (.leaf (144*1152921504606846976+70574902614016))))) (.node 4 (.node 2 (.node 1 (.leaf (40*1152921504606846976+90247986350917120)) (.leaf (8*1152921504606846976+73944306810889))) (.node 1 (.leaf (48*1152921504606846976+270428321499580939)) (.leaf (24*1152921504606846976+378585082777567234)))) (.node 2 (.node 1 (.leaf 666919913872429568) (.leaf (256*1152921504606846976+36064189294839300))) (.node 1 (.leaf (104*1152921504606846976+35462337266718)) (.leaf (48*1152921504606846976+18049653885108225)))))))
private def disp6a1 : BT Nat := (.node 16 (.node 8 (.node 4 (.node 2 (.node 1 (.leaf (240*1152921504606846976+18366243170942981)) (.leaf (256*1152921504606846976+360604907776510976))) (.node 1 (.leaf 216172782271863303) (.leaf (104*1152921504606846976+649469012656278543)))) (.node 2 (.node 1 (.leaf (104*1152921504606846976+324294564506764840)) (.leaf (120*1152921504606846976+216243497542625802))) (.node 1 (.leaf 288618163380159488) (.leaf (24*1152921504606846976+576496280676600836))))) (.node 4 (.node 2 (.node 1 (.leaf (16*1152921504606846976+288969320174721027)) (.leaf (32*1152921504606846976+144151062870232091))) (.node 1 (.leaf (24*1152921504606846976+36134487575232513)) (.leaf (8*1152921504606846976+1653734747149892)))) (.node 2 (.node 1 (.leaf 457607305501202) (.leaf (224*1152921504606846976+234820499321389067))) (.node 1 (.leaf 198161475986785296) (.leaf (88*1152921504606846976+378972246158349824)))))) (.node 8 (.node 4 (.node 2 (.node 1 (.leaf (96*1152921504606846976+90986787034369027)) (.leaf (80*1152921504606846976+126100789835084291))) (.node 1 (.leaf (24*1152921504606846976+70464308741)) (.leaf (32*1152921504606846976+528246620555776)))) (.node 2 (.node 1 (.leaf (152*1152921504606846976+234257551382282242)) (.leaf 317072743071782)) (.node 1 (.leaf (56*1152921504606846976+630680641313976899)) (.leaf (480*1152921504606846976+270215977643034143))))) (.node 4 (.node 2 (.node 1 (.leaf (24*1152921504606846976+18190320907059200)) (.leaf (56*1152921504606846976+486740677297209857))) (.node 1 (.leaf (16*1152921504606846976+35946863002633)) (.leaf 72057938441666560))) (.node 2 (.node 1 (.leaf (8*1152921504606846976+360569513886092803)) (.leaf 541065416524170278)) (.node 1 (.leaf 422350710116867) (.leaf (824*1152921504606846976+18577555293488132)))))))
private def disp6a2 : BT Nat := (.node 16 (.node 8 (.node 4 (.node 2 (.node 1 (.leaf (312*1152921504606846976+883023010947673093)) (.leaf (48*1152921504606846976+72169675504748679))) (.node 1 (.leaf (904*1152921504606846976+108086597215323161)) (.leaf (88*1152921504606846976+450923668609698304)))) (.node 2 (.node 1 (.leaf (48*1152921504606846976+162130687308600335)) (.leaf (264*1152921504606846976+288300884216513536))) (.node 1 (.leaf (328*1152921504606846976+54500804573267968)) (.leaf (40*1152921504606846976+73995208542403104))))) (.node 4 (.node 2 (.node 1 (.leaf (24*1152921504606846976+918734393642597001)) (.leaf (24*1152921504606846976+90072543913843712))) (.node 1 (.leaf (48*1152921504606846976+1055532242960414)) (.leaf (48*1152921504606846976+792703905174915596)))) (.node 2 (.node 1 (.leaf (168*1152921504606846976+510067848885043715)) (.leaf (640*1152921504606846976+594475219666609163))) (.node 1 (.leaf (24*1152921504606846976+414367449604948495)) (.leaf (136*1152921504606846976+432662503018201611)))))) (.node 8 (.node 4 (.node 2 (.node 1 (.leaf (160*1152921504606846976+986469565728294)) (.leaf (624*1152921504606846976+72058831526733824))) (.node 1 (.leaf 180145496923847680) (.leaf (136*1152921504606846976+73183839824127488)))) (.node 2 (.node 1 (.leaf 216807824973365779) (.leaf 270532843149459991)) (.node 1 (.leaf (464*1152921504606846976+36204859137982978)) (.leaf (24*1152921504606846976+198513392984793099))))) (.node 4 (.node 2 (.node 1 (.leaf (8*1152921504606846976+216313658518343756)) (.leaf (8*1152921504606846976+598137955687434))) (.node 1 (.leaf (16*1152921504606846976+559114856891940864)) (.leaf (112*1152921504606846976+2427724090573317)))) (.node 2 (.node 1 (.leaf (320*1152921504606846976+36065701391246849)) (.leaf (48*1152921504606846976+18507255134302214))) (.node 1 (.leaf (56*1152921504606846976+36134627030599693)) (.leaf (40*1152921504606846976+73641785749145107)))))))
private def disp6a3 : BT Nat := (.node 16 (.node 8 (.node 4 (.node 2 (.node 1 (.leaf (8*1152921504606846976+1092434731999763)) (.leaf (24*1152921504606846976+72234287122878469))) (.node 1 (.leaf (272*1152921504606846976+847661892905484319)) (.leaf (368*1152921504606846976+180355229303963672)))) (.node 2 (.node 1 (.leaf (568*1152921504606846976+360745505273677333)) (.leaf (32*1152921504606846976+1786706400785))) (.node 1 (.leaf 108298184618676231) (.leaf (168*1152921504606846976+288688188258779139))))) (.node 4 (.node 2 (.node 1 (.leaf (88*1152921504606846976+180391237910003714)) (.leaf (336*1152921504606846976+90073574040142369))) (.node 1 (.leaf 72375628324667408) (.leaf (64*1152921504606846976+684547899409061909)))) (.node 2 (.node 1 (.leaf (72*1152921504606846976+18929948104635432)) (.leaf (8*1152921504606846976+198264624452218882))) (.node 1 (.leaf (288*1152921504606846976+72972458047057433)) (.leaf (224*1152921504606846976+18823710605585950)))))) (.node 8 (.node 4 (.node 2 (.node 1 (.leaf (96*1152921504606846976+1161498474852386)) (.leaf (32*1152921504606846976+270533256942977097))) (.node 1 (.leaf 972848721213259888) (.leaf 126206347397569024))) (.node 2 (.node 1 (.leaf (520*1152921504606846976+72129476899645449)) (.leaf (560*1152921504606846976+41300540803612))) (.node 1 (.leaf (176*1152921504606846976+179152897735168)) (.leaf (8*1152921504606846976+360956886250433053))))) (.node 4 (.node 2 (.node 1 (.leaf (8*1152921504606846976+126101823184966144)) (.leaf (152*1152921504606846976+252803084203066397))) (.node 1 (.leaf (88*1152921504606846976+758434809561745432)) (.leaf 54044982237223424))) (.node 2 (.node 1 (.leaf (640*1152921504606846976+564943355642374)) (.leaf (496*1152921504606846976+342274054597390353))) (.node 1 (.leaf (88*1152921504606846976+468379792232943104)) (.leaf (616*1152921504606846976+671106785299399174)))))))
private def disp6a4 : BT Nat := (.node 16 (.node 8 (.node 4 (.node 2 (.node 1 (.leaf (144*1152921504606846976+54712248356585993)) (.leaf (24*1152921504606846976+524669357395057705))) (.node 1 (.leaf 1008806385921558530) (.leaf 60728226225601074))) (.node 2 (.node 1 (.leaf 360539827078718472) (.leaf (8*1152921504606846976+140832118931968))) (.node 1 (.leaf 234188970015330817) (.leaf (136*1152921504606846976+468376835684565533))))) (.node 4 (.node 2 (.node 1 (.leaf 70368751256595) (.leaf (120*1152921504606846976+325776157136128557))) (.node 1 (.leaf (41*1152921504606846976+830246728364228096)) (.leaf (568*1152921504606846976+846677008861888570)))) (.node 2 (.node 1 (.leaf (40*1152921504606846976+848858985651259905)) (.leaf (1880*1152921504606846976+937242540653986356))) (.node 1 (.leaf (25*1152921504606846976+162270326360643603)) (.leaf 324330716857634976))))) (.node 8 (.node 4 (.node 2 (.node 1 (.leaf (144*1152921504606846976+216702199781426177)) (.leaf (144*1152921504606846976+144783691682421317))) (.node 1 (.leaf (64*1152921504606846976+36452110203617295)) (.leaf (32*1152921504606846976+73194188323348)))) (.node 2 (.node 1 (.leaf (128*1152921504606846976+360815762480305684)) (.leaf 216243568959291392)) (.node 1 (.leaf (2*1152921504606846976+144186382930985998)) (.leaf (376*1152921504606846976+702634387468732990))))) (.node 4 (.node 2 (.node 1 (.leaf (25*1152921504606846976+108157801880879617)) (.leaf (424*1152921504606846976+358765560322))) (.node 1 (.leaf (72*1152921504606846976+180781015586571294)) (.leaf (432*1152921504606846976+289848872837056512)))) (.node 2 (.node 1 (.leaf (96*1152921504606846976+1832061385335823)) (.leaf 126382275817637888)) (.node 1 (.leaf 54508245059633156) (.leaf (408*1152921504606846976+2005784493032449)))))))
private def disp6a5 : BT Nat := (.node 16 (.node 8 (.node 4 (.node 2 (.node 1 (.leaf (296*1152921504606846976+470978004781631040)) (.leaf (128*1152921504606846976+162343446299541509))) (.node 1 (.leaf (56*1152921504606846976+18683246254499391)) (.leaf (52*1152921504606846976+378303333858803750)))) (.node 2 (.node 1 (.leaf (57*1152921504606846976+864763353040420865)) (.leaf 216248791768498244)) (.node 1 (.leaf (8*1152921504606846976+36169535046811672)) (.leaf (24*1152921504606846976+882919450724285441))))) (.node 4 (.node 2 (.node 1 (.leaf (289*1152921504606846976+162236720383789078)) (.leaf (40*1152921504606846976+54782275247672391))) (.node 1 (.leaf (144*1152921504606846976+558769679066204160)) (.leaf (72*1152921504606846976+72796466123375108)))) (.node 2 (.node 1 (.leaf (72*1152921504606846976+144186589092512781)) (.leaf (24*1152921504606846976+864832093981245441))) (.node 1 (.leaf (48*1152921504606846976+144291179729782797)) (.leaf (48*1152921504606846976+793479570645588992)))))) (.node 8 (.node 4 (.node 2 (.node 1 (.leaf (224*1152921504606846976+18793058902227456)) (.leaf (40*1152921504606846976+811352858676713553))) (.node 1 (.leaf (32*1152921504606846976+306247601554991180)) (.leaf (8*1152921504606846976+201572986086490112)))) (.node 2 (.node 1 (.leaf (16*1152921504606846976+378443134146464257)) (.leaf (256*1152921504606846976+324681385636801030))) (.node 1 (.leaf (8*1152921504606846976+73359695789691904)) (.leaf 73412604814444563)))) (.node 4 (.node 2 (.node 1 (.leaf (24*1152921504606846976+252412687129820191)) (.leaf 234363377363191296)) (.node 1 (.leaf (24*1152921504606846976+109178824635205769)) (.leaf (72*1152921504606846976+109707773691836930)))) (.node 2 (.node 1 (.leaf (8*1152921504606846976+72128518175850574)) (.leaf (120*1152921504606846976+273034438395298871))) (.node 1 (.leaf (304*1152921504606846976+1027559727648770628)) (.leaf (128*1152921504606846976+54078517742176780)))))))
private def disp6a6 : BT Nat := (.node 16 (.node 8 (.node 4 (.node 2 (.node 1 (.leaf 414478569670248983) (.leaf (24*1152921504606846976+72163148765385216))) (.node 1 (.leaf (256*1152921504606846976+866450349207916033)) (.leaf (8*1152921504606846976+936748725177499700)))) (.node 2 (.node 1 (.leaf (560*1152921504606846976+72762244760338956)) (.leaf (42*1152921504606846976+216595068689318941))) (.node 1 (.leaf (224*1152921504606846976+612491198591927874)) (.leaf (208*1152921504606846976+540574214139677696))))) (.node 4 (.node 2 (.node 1 (.leaf (8*1152921504606846976+396318902882522207)) (.leaf 92921938900421664)) (.node 1 (.leaf (521*1152921504606846976+612630355565609479)) (.leaf (1424*1152921504606846976+144299712221302274)))) (.node 2 (.node 1 (.leaf (56*1152921504606846976+192502702088148992)) (.leaf (232*1152921504606846976+54219736535287827))) (.node 1 (.leaf (98*1152921504606846976+90318840021650540)) (.leaf (16*1152921504606846976+162658529398812193)))))) (.node 8 (.node 4 (.node 2 (.node 1 (.leaf (112*1152921504606846976+289111086041666584)) (.leaf (1*1152921504606846976+703335953198013440))) (.node 1 (.leaf (752*1152921504606846976+72209139200)) (.leaf (112*1152921504606846976+126734108668729116)))) (.node 2 (.node 1 (.leaf (8*1152921504606846976+334147150094533178)) (.leaf (48*1152921504606846976+18402599001942052))) (.node 1 (.leaf (1072*1152921504606846976+18202140119925760)) (.leaf (121*1152921504606846976+39830361962189316))))) (.node 4 (.node 2 (.node 1 (.leaf (8*1152921504606846976+633002313128607767)) (.leaf (160*1152921504606846976+144574577931469839))) (.node 1 (.leaf (134*1152921504606846976+182571708786409495)) (.leaf (88*1152921504606846976+1126450870617600)))) (.node 2 (.node 1 (.leaf (64*1152921504606846976+162727859985847829)) (.leaf (384*1152921504606846976+612561774989357658))) (.node 1 (.leaf (504*1152921504606846976+234187180899044877)) (.leaf (121*1152921504606846976+792712561816820252)))))))
private def disp6a7 : BT Nat := (.node 3 (.node 1 (.leaf (73*1152921504606846976+991004642182434816)) (.node 1 (.leaf (448*1152921504606846976+423531020030976)) (.leaf (216*1152921504606846976+234259415801540612)))) (.node 2 (.node 1 (.leaf (8*1152921504606846976+37016779356897840)) (.leaf (728*1152921504606846976+162271630550630403))) (.node 1 (.leaf (1*1152921504606846976+90207370188168193)) (.leaf 598150068568098))))
private def disp6 : BT Nat := (.node 128 (.node 64 (.node 32 disp6a0 disp6a1) (.node 32 disp6a2 disp6a3)) (.node 64 (.node 32 disp6a4 disp6a5) (.node 32 disp6a6 disp6a7)))
private def tags6a0 : BT Nat := (.node 16 (.node 8 (.node 4 (.node 2 (.node 1 (.leaf (16652096*1152921504606846976+973278922697400958)) (.leaf (12195009*1152921504606846976+721971426910797926))) (.node 1 (.leaf (12191810*1152921504606846976+72057834988272561)) (.leaf (13502169*1152921504606846976+72533090198810756)))) (.node 2 (.node 1 (.leaf (3546176*1152921504606846976+1647644057452592)) (.leaf (10422336*1152921504606846976+1010618990671747100))) (.node 1 (.leaf (12196290*1152921504606846976+901899289563465949)) (.leaf (1411*1152921504606846976+216173358113480730))))) (.node 4 (.node 2 (.node 1 (.leaf (17570176*1152921504606846976+973270342720240013)) (.leaf (10356480*1152921504606846976+1010372502553213576))) (.node 1 (.leaf (1792*1152921504606846976+18164568027893760)) (.leaf (8786880*1152921504606846976+974167543059112015)))) (.node 2 (.node 1 (.leaf (3938753*1152921504606846976+362100644074516507)) (.leaf (10361217*1152921504606846976+721315525489297740))) (.node 1 (.leaf (8781835*1152921504606846976+109881472757854287)) (.leaf (8786882*1152921504606846976+109265952616652889)))))) (.node 8 (.node 4 (.node 2 (.node 1 (.leaf (3670018*1152921504606846976+541822502603618326)) (.leaf (95551490*1152921504606846976+685022708026900559))) (.node 1 (.leaf (5056*1152921504606846976+1795399526438969)) (.leaf (9045696*1152921504606846976+1016987482237093988)))) (.node 2 (.node 1 (.leaf (1410*1152921504606846976+541909956941635663)) (.leaf (3695938*1152921504606846976+144590976080574492))) (.node 1 (.leaf (12325058*1152921504606846976+540432728491956313)) (.leaf (169084675*1152921504606846976+540907627593539611))))) (.node 4 (.node 2 (.node 1 (.leaf (14815042*1152921504606846976+542420181973104668)) (.leaf (12322562*1152921504606846976+540924781533501519))) (.node 1 (.leaf (158866754*1152921504606846976+541910506762610703)) (.leaf (3539405*1152921504606846976+36504361681084483)))) (.node 2 (.node 1 (.leaf (3678144*1152921504606846976+1010267146695134207)) (.leaf (10356482*1152921504606846976+108579762871515215))) (.node 1 (.leaf (138025408*1152921504606846976+1008808206434203743)) (.leaf (3676066*1152921504606846976+1127888537111396468)))))))
private def tags6a1 : BT Nat := (.node 16 (.node 8 (.node 4 (.node 2 (.node 1 (.leaf (13507648*1152921504606846976+685022811105925198)) (.leaf (3670019*1152921504606846976+253996953103292518))) (.node 1 (.leaf (83136*1152921504606846976+988529046209998948)) (.leaf (3671744*1152921504606846976+937249456024353274)))) (.node 2 (.node 1 (.leaf (17045888*1152921504606846976+973129595276550227)) (.leaf (661122*1152921504606846976+1097348021248751695))) (.node 1 (.leaf (3544002*1152921504606846976+1081939259042095132)) (.leaf (10359747*1152921504606846976+217562797205325851))))) (.node 4 (.node 2 (.node 1 (.leaf (8787842*1152921504606846976+1053234394703126570)) (.leaf (10356480*1152921504606846976+1009986084186258456))) (.node 1 (.leaf (126617216*1152921504606846976+505987254204991743)) (.leaf (3409611*1152921504606846976+253381014506758144)))) (.node 2 (.node 1 (.leaf (10361088*1152921504606846976+973956995713527895)) (.leaf (8786880*1152921504606846976+1009281529030932507))) (.node 1 (.leaf (116523010*1152921504606846976+116847300038418459)) (.leaf (3675778*1152921504606846976+540696517011488835)))))) (.node 8 (.node 4 (.node 2 (.node 1 (.leaf (40130*1152921504606846976+540925356893814851)) (.leaf (8787544*1152921504606846976+434140156300099663))) (.node 1 (.leaf (8786880*1152921504606846976+1010443072280098844)) (.leaf (16389056*1152921504606846976+1178676578383884)))) (.node 2 (.node 1 (.leaf (10361219*1152921504606846976+253679563717443663)) (.leaf (3544002*1152921504606846976+541611422413545539))) (.node 1 (.leaf (12327682*1152921504606846976+108095599941392411)) (.leaf (3671808*1152921504606846976+493337563988047))))) (.node 4 (.node 2 (.node 1 (.leaf (3540354*1152921504606846976+1047464449910405142)) (.leaf (6031040*1152921504606846976+649011804210518303))) (.node 1 (.leaf (10356483*1152921504606846976+614249738606272579)) (.leaf (13374402*1152921504606846976+541822142040406044)))) (.node 2 (.node 1 (.leaf (8783616*1152921504606846976+1024877654937073731)) (.leaf (10359744*1152921504606846976+793126828922533916))) (.node 1 (.leaf (10361243*1152921504606846976+974167534469281882)) (.leaf (10358979*1152921504606846976+614125863495065689)))))))
private def tags6a2 : BT Nat := (.node 16 (.node 8 (.node 4 (.node 2 (.node 1 (.leaf (11536128*1152921504606846976+1008806911904247900)) (.leaf (3673984*1152921504606846976+1179356747587667))) (.node 1 (.leaf (13371458*1152921504606846976+540930025579405391)) (.leaf (14816192*1152921504606846976+974167543015480426)))) (.node 2 (.node 1 (.leaf (3602112*1152921504606846976+973956994958542875)) (.leaf (13502208*1152921504606846976+1010618990411833443))) (.node 1 (.leaf (148378498*1152921504606846976+540924820245241935)) (.leaf (9833152*1152921504606846976+1010566110808013506))))) (.node 4 (.node 2 (.node 1 (.leaf (3715008*1152921504606846976+900725431739793487)) (.leaf (13502147*1152921504606846976+720576518819993679))) (.node 1 (.leaf (3721410*1152921504606846976+540924777385326695)) (.leaf (10359744*1152921504606846976+974167697767915614)))) (.node 2 (.node 1 (.leaf (12061313*1152921504606846976+1010794465914419279)) (.leaf (3540736*1152921504606846976+252694967913340956))) (.node 1 (.leaf (7341760*1152921504606846976+1010266700181987430)) (.leaf (8949826*1152921504606846976+577651128590800924)))))) (.node 8 (.node 4 (.node 2 (.node 1 (.leaf (9176832*1152921504606846976+1020243496612900906)) (.leaf (3724226*1152921504606846976+937716533617158172))) (.node 1 (.leaf (3543232*1152921504606846976+1010601398232268848)) (.leaf (3676609*1152921504606846976+540924777230030927)))) (.node 2 (.node 1 (.leaf (90965699*1152921504606846976+797665758950776860)) (.leaf (120719104*1152921504606846976+1794648565823515))) (.node 1 (.leaf (12196610*1152921504606846976+108086391488905319)) (.leaf (10359746*1152921504606846976+540925120806580300))))) (.node 4 (.node 2 (.node 1 (.leaf (10361280*1152921504606846976+973957003762345984)) (.leaf (3732637*1152921504606846976+468867913592395801))) (.node 1 (.leaf (1729*1152921504606846976+361705873279606784)) (.leaf (3540674*1152921504606846976+541822623076743168)))) (.node 2 (.node 1 (.leaf (8788416*1152921504606846976+123377369012303)) (.leaf (3730817*1152921504606846976+577661763143643263))) (.node 1 (.leaf (7079683*1152921504606846976+145769661252925532)) (.leaf (3675714*1152921504606846976+864692004885688422)))))))
private def tags6a3 : BT Nat := (.node 16 (.node 8 (.node 4 (.node 2 (.node 1 (.leaf (12193664*1152921504606846976+1010196339746725916)) (.leaf (13563074*1152921504606846976+108579651345117278))) (.node 1 (.leaf (10356482*1152921504606846976+1082331295129864271)) (.leaf (1841536*1152921504606846976+974765436652517404)))) (.node 2 (.node 1 (.leaf (3732032*1152921504606846976+793109382765350979)) (.leaf (13369344*1152921504606846976+1009299138258630684))) (.node 1 (.leaf (13500419*1152921504606846976+505019640972474368)) (.leaf (3670041*1152921504606846976+577850535118372931))))) (.node 4 (.node 2 (.node 1 (.leaf (8783616*1152921504606846976+1794515119669263)) (.leaf (10356586*1152921504606846976+1548791094280192))) (.node 1 (.leaf (1*1152921504606846976+1082044134245589020)) (.leaf (10884738*1152921504606846976+541892106839392256)))) (.node 2 (.node 1 (.leaf (12191490*1152921504606846976+542244921228283904)) (.leaf (128062978*1152921504606846976+1058628349481558083))) (.node 1 (.leaf (11747458*1152921504606846976+541615820418109519)) (.leaf (3*1152921504606846976+264551525781765354)))))) (.node 8 (.node 4 (.node 2 (.node 1 (.leaf (1894786*1152921504606846976+108578972580765743)) (.leaf (12326659*1152921504606846976+144696306022119527))) (.node 1 (.leaf (2947778*1152921504606846976+1045328571263932790)) (.leaf (3540736*1152921504606846976+1009985233883465807)))) (.node 2 (.node 1 (.leaf (3676544*1152921504606846976+1178676796536860)) (.leaf (3538945*1152921504606846976+1082042818962260068))) (.node 1 (.leaf (2*1152921504606846976+720593773083549724)) (.leaf (5057*1152921504606846976+576460752303480832))))) (.node 4 (.node 2 (.node 1 (.leaf (107480706*1152921504606846976+108086542861568000)) (.leaf (8781824*1152921504606846976+496328622735751))) (.node 1 (.leaf (1755*1152921504606846976+252694401229316097)) (.leaf (80746307*1152921504606846976+253380831454829637)))) (.node 2 (.node 1 (.leaf (3670080*1152921504606846976+505582066776203292)) (.leaf (10359170*1152921504606846976+542094210707227226))) (.node 1 (.leaf (13548672*1152921504606846976+15728226898997516)) (.leaf (10354690*1152921504606846976+552958476628787200)))))))
private def tags6a4 : BT Nat := (.node 16 (.node 8 (.node 4 (.node 2 (.node 1 (.leaf (3540674*1152921504606846976+794217020571834396)) (.leaf (3544003*1152921504606846976+144608568266594304))) (.node 1 (.leaf (3544003*1152921504606846976+216648003158563016)) (.leaf (8833602*1152921504606846976+1081357170810814478)))) (.node 2 (.node 1 (.leaf (10354691*1152921504606846976+216419751654750313)) (.leaf (15471556*1152921504606846976+73517977940716182))) (.node 1 (.leaf (14884992*1152921504606846976+1009289767067773022)) (.leaf (8789058*1152921504606846976+541822416813455388))))) (.node 4 (.node 2 (.node 1 (.leaf (13375762*1152921504606846976+578449245186109519)) (.leaf (1837505*1152921504606846976+721965963926364924))) (.node 1 (.leaf (112067520*1152921504606846976+541259028936948230)) (.leaf (3542915*1152921504606846976+217362651691513935)))) (.node 2 (.node 1 (.leaf (3933931*1152921504606846976+468375082918535195)) (.leaf (11539395*1152921504606846976+258887580492394563))) (.node 1 (.leaf (3675074*1152921504606846976+1081358415923743972)) (.leaf (3968*1152921504606846976+1010390492850059291)))))) (.node 8 (.node 4 (.node 2 (.node 1 (.leaf (4290*1152921504606846976+541830620406349903)) (.leaf (3735426*1152921504606846976+540432840475598951))) (.node 1 (.leaf (14811175*1152921504606846976+938314427168618575)) (.leaf (67372800*1152921504606846976+972777751834757147)))) (.node 2 (.node 1 (.leaf (12322571*1152921504606846976+1117386259552065543)) (.leaf (2492096*1152921504606846976+974589746741440512))) (.node 1 (.leaf (6293698*1152921504606846976+108097386492098588)) (.leaf (12328001*1152921504606846976+252677281451923535))))) (.node 4 (.node 2 (.node 1 (.leaf (4288*1152921504606846976+974536738116497455)) (.leaf (180002112*1152921504606846976+1010442793891455004))) (.node 1 (.leaf (3675074*1152921504606846976+540925112451461148)) (.leaf (13369346*1152921504606846976+540924768812064796)))) (.node 2 (.node 1 (.leaf (3674306*1152921504606846976+541822494097594420)) (.leaf (79566720*1152921504606846976+263886393573404))) (.node 1 (.leaf (8788354*1152921504606846976+108579213115865116)) (.leaf (3674306*1152921504606846976+938138634157088796)))))))
private def tags6a5 : BT Nat := (.node 16 (.node 8 (.node 4 (.node 2 (.node 1 (.leaf (1411*1152921504606846976+663771450246830159)) (.leaf (10359362*1152921504606846976+542091771446947932))) (.node 1 (.leaf (3539392*1152921504606846976+1008806995565527107)) (.leaf (124782340*1152921504606846976+49927303018453102)))) (.node 2 (.node 1 (.leaf (8783595*1152921504606846976+162692777174558747)) (.leaf (8787776*1152921504606846976+1009299130058709853))) (.node 1 (.leaf (10359746*1152921504606846976+540907399574237274)) (.leaf (3540672*1152921504606846976+1010196342484045916))))) (.node 4 (.node 2 (.node 1 (.leaf (13369346*1152921504606846976+109265849302499355)) (.leaf (3613700*1152921504606846976+72057840147496987))) (.node 1 (.leaf (135924226*1152921504606846976+1046137064539762716)) (.leaf (6528*1152921504606846976+1010882873193977935)))) (.node 2 (.node 1 (.leaf (12189699*1152921504606846976+540907184939284480)) (.leaf (9572565*1152921504606846976+434140199463749659))) (.node 1 (.leaf (3542018*1152921504606846976+541910777267771475)) (.leaf (8786649*1152921504606846976+1008806892056803374)))))) (.node 8 (.node 4 (.node 2 (.node 1 (.leaf (10355394*1152921504606846976+542226934067681280)) (.leaf (3675072*1152921504606846976+4200595456343))) (.node 1 (.leaf (1792*1152921504606846976+493260292321307)) (.leaf (14816194*1152921504606846976+108526196148459647)))) (.node 2 (.node 1 (.leaf (12195686*1152921504606846976+830228276846477340)) (.leaf (3671839*1152921504606846976+937206695329849423))) (.node 1 (.leaf (1447140*1152921504606846976+721966006975285870)) (.leaf (17041090*1152921504606846976+1046630195248921452))))) (.node 4 (.node 2 (.node 1 (.leaf (3700059*1152921504606846976+398111402541379678)) (.leaf (121117763*1152921504606846976+936748954735927351))) (.node 1 (.leaf (123212995*1152921504606846976+614477947583207519)) (.leaf (7345731*1152921504606846976+614143429990998095)))) (.node 2 (.node 1 (.leaf (8781824*1152921504606846976+1010196099228557391)) (.leaf (10362370*1152921504606846976+108590200921315355))) (.node 1 (.leaf (11536130*1152921504606846976+541980351238778907)) (.leaf (3671808*1152921504606846976+1010425596628564047)))))))
private def tags6a6 : BT Nat := (.node 16 (.node 8 (.node 4 (.node 2 (.node 1 (.leaf (2568706*1152921504606846976+937241546284234779)) (.leaf (8788352*1152921504606846976+793108764180928579))) (.node 1 (.leaf (10356480*1152921504606846976+492866963036273)) (.leaf (51648064*1152921504606846976+975065185270523932)))) (.node 2 (.node 1 (.leaf (3675751*1152921504606846976+1548241334231062)) (.leaf (8781827*1152921504606846976+540924906192322588))) (.node 1 (.leaf (3544323*1152921504606846976+620723105102356522)) (.leaf 11072706762752)))) (.node 4 (.node 2 (.node 1 (.leaf (10360642*1152921504606846976+109741027681632256)) (.leaf (11802370*1152921504606846976+540431957280979033))) (.node 1 (.leaf (4290*1152921504606846976+109477144537251907)) (.leaf (6293442*1152921504606846976+131589869771352064)))) (.node 2 (.node 1 (.leaf (13369347*1152921504606846976+722370472204966881)) (.leaf (161742850*1152921504606846976+108086605918683230))) (.node 1 (.leaf (126877711*1152921504606846976+793847395585677364)) (.leaf (90441410*1152921504606846976+1045310334782568527)))))) (.node 8 (.node 4 (.node 2 (.node 1 (.leaf (3*1152921504606846976+614072846347458639)) (.leaf (2690*1152921504606846976+1082570541883400192))) (.node 1 (.leaf (49728*1152921504606846976+474989023199254)) (.leaf (13150466*1152921504606846976+902848820621265007)))) (.node 2 (.node 1 (.leaf (2055*1152921504606846976+866679045905973276)) (.leaf (10356482*1152921504606846976+540924773371430939))) (.node 1 (.leaf (3571776*1152921504606846976+1010443068912083042)) (.leaf (42534082*1152921504606846976+541821970191276099))))) (.node 4 (.node 2 (.node 1 (.leaf (3676043*1152921504606846976+468873496907274307)) (.leaf (15468226*1152921504606846976+1045327929548157031))) (.node 1 (.leaf (123078402*1152921504606846976+116935492678771623)) (.leaf (5531010*1152921504606846976+564093677555736604)))) (.node 2 (.node 1 (.leaf (3673346*1152921504606846976+37208152382516471)) (.leaf (10884071*1152921504606846976+217967417350060122))) (.node 1 (.leaf (3675073*1152921504606846976+289866694510303299)) (.leaf (8788611*1152921504606846976+220694214726440987)))))))
private def tags6a7 : BT Nat := (.node 16 (.node 8 (.node 4 (.node 2 (.node 1 (.leaf (28182275*1152921504606846976+181534448741874274)) (.leaf (91624386*1152921504606846976+109265960992714752))) (.node 1 (.leaf (3671936*1152921504606846976+974167878129602653)) (.leaf (12064578*1152921504606846976+540907204295942697)))) (.node 2 (.node 1 (.leaf (11534360*1152921504606846976+972777519512188950)) (.leaf (11671360*1152921504606846976+474989354549327))) (.node 1 (.leaf (12231488*1152921504606846976+493156848244749)) (.leaf (1731*1152921504606846976+613879870158593094))))) (.node 4 (.node 2 (.node 1 (.leaf (104339266*1152921504606846976+685726060460900352)) (.leaf (3693760*1152921504606846976+1010160915225671732))) (.node 1 (.leaf (63964930*1152921504606846976+108931718261561434)) (.leaf (3540736*1152921504606846976+794035240317384731)))) (.node 2 (.node 1 (.leaf (10884965*1152921504606846976+72444862930149465)) (.leaf (152048578*1152921504606846976+540932516874344475))) (.node 1 (.leaf (13375042*1152921504606846976+1118071976875844124)) (.leaf (11538626*1152921504606846976+325658276064850008)))))) (.node 8 (.node 4 (.node 2 (.node 1 (.leaf (3676544*1152921504606846976+685022815686025295)) (.leaf (13374422*1152921504606846976+397601572647022671))) (.node 1 (.leaf (3545472*1152921504606846976+1010196777950830685)) (.leaf (5954*1152921504606846976+685286788599702148)))) (.node 2 (.node 1 (.leaf (10359744*1152921504606846976+1425943210035227)) (.leaf (3544002*1152921504606846976+109265840754448463))) (.node 1 (.leaf (10356482*1152921504606846976+541915712239755353)) (.leaf (3676544*1152921504606846976+1008935758368814396))))) (.node 4 (.node 2 (.node 1 (.leaf (95951961*1152921504606846976+432821352488034383)) (.leaf (11143040*1152921504606846976+973270826621286427))) (.node 1 (.leaf (10362112*1152921504606846976+17241218614364239)) (.leaf (13504741*1152921504606846976+659038714332241247)))) (.node 2 (.node 1 (.leaf (14815938*1152921504606846976+902726113426590257)) (.leaf (8786114*1152921504606846976+1103373740051429493))) (.node 1 (.leaf (8787712*1152921504606846976+1010178747623596059)) (.leaf (11405058*1152921504606846976+540925215379585051)))))))
private def tags6a8 : BT Nat := (.node 16 (.node 8 (.node 4 (.node 2 (.node 1 (.leaf (1449024*1152921504606846976+551550794827038747)) (.leaf (46930370*1152921504606846976+108582580156184655))) (.node 1 (.leaf (14816192*1152921504606846976+1009299871288662515)) (.leaf (149685952*1152921504606846976+505881142528894174)))) (.node 2 (.node 1 (.leaf (3540736*1152921504606846976+1636837923954755)) (.leaf (3540674*1152921504606846976+109476852476731471))) (.node 1 (.leaf (9701056*1152921504606846976+974414546414475343)) (.leaf (3698820*1152921504606846976+73858929121091663))))) (.node 4 (.node 2 (.node 1 (.leaf (1984003*1152921504606846976+851532852017573988)) (.leaf (2496066*1152921504606846976+540907752139043776))) (.node 1 (.leaf (7122217*1152921504606846976+360781436493659084)) (.leaf (3676608*1152921504606846976+1014875861234620416)))) (.node 2 (.node 1 (.leaf (10360770*1152921504606846976+540431955674691584)) (.leaf (12193027*1152921504606846976+793108755855773728))) (.node 1 (.leaf (9832128*1152921504606846976+972777760147637345)) (.leaf (8817024*1152921504606846976+973270345040107604)))))) (.node 8 (.node 4 (.node 2 (.node 1 (.leaf (75264*1152921504606846976+1010196677186871375)) (.leaf (94111811*1152921504606846976+72551335236677659))) (.node 1 (.leaf (3675650*1152921504606846976+541980858050553923)) (.leaf (10354689*1152921504606846976+576707721844285518)))) (.node 2 (.node 1 (.leaf (3676928*1152921504606846976+1008810877903908943)) (.leaf (13502210*1152921504606846976+540906944546986051))) (.node 1 (.leaf (12194752*1152921504606846976+972777760030332928)) (.leaf (5312*1152921504606846976+1009282106313932800))))) (.node 4 (.node 2 (.node 1 (.leaf (5505024*1152921504606846976+420884480)) (.leaf (3407872*1152921504606846976+1009289861460394086))) (.node 1 (.leaf (42991616*1152921504606846976+1009299774282662015)) (.leaf (174331136*1152921504606846976+123953087650926)))) (.node 2 (.node 1 (.leaf (18355139*1152921504606846976+405588820036716660)) (.leaf (3544002*1152921504606846976+540924768539514880))) (.node 1 (.leaf (10355586*1152921504606846976+543035599151726614)) (.leaf (11574080*1152921504606846976+1009299473760780381)))))))
private def tags6a9 : BT Nat := (.node 16 (.node 8 (.node 4 (.node 2 (.node 1 (.leaf (14812864*1152921504606846976+492821844911382)) (.leaf (1729*1152921504606846976+36029037755293809))) (.node 1 (.leaf (11540930*1152921504606846976+542226358374236160)) (.leaf (1835043*1152921504606846976+901811452690724943)))) (.node 2 (.node 1 (.leaf (1839296*1152921504606846976+726491467804)) (.leaf (11599875*1152921504606846976+793108764076197888))) (.node 1 (.leaf (3544256*1152921504606846976+1566108779851844)) (.leaf (1840960*1152921504606846976+972777519939985521))))) (.node 4 (.node 2 (.node 1 (.leaf (12191426*1152921504606846976+721966170084927488)) (.leaf (12456260*1152921504606846976+74134047516948763))) (.node 1 (.leaf (12328834*1152921504606846976+540432754542852096)) (.leaf (2752515*1152921504606846976+614143215230251609)))) (.node 2 (.node 1 (.leaf (14946496*1152921504606846976+793126347672125440)) (.leaf (78118912*1152921504606846976+670132338715))) (.node 1 (.leaf (14811139*1152921504606846976+1118282490285449295)) (.leaf (1793*1152921504606846976+360287970189697696)))))) (.node 8 (.node 4 (.node 2 (.node 1 (.leaf (22549442*1152921504606846976+541822494442664052)) (.leaf (81411*1152921504606846976+442338372997091356))) (.node 1 (.leaf (119935936*1152921504606846976+988857671337695505)) (.leaf (11670464*1152921504606846976+492581540804687)))) (.node 2 (.node 1 (.leaf (159645705*1152921504606846976+288230379725258780)) (.leaf (3648*1152921504606846976+1009281984440242203))) (.node 1 (.leaf (10356495*1152921504606846976+974167878066518083)) (.leaf (8132736*1152921504606846976+1009298898113736704))))) (.node 4 (.node 2 (.node 1 (.leaf 1010794680658640998) (.leaf (3544002*1152921504606846976+542051115118680498))) (.node 1 (.leaf (1729*1152921504606846976+36521957906241564)) (.leaf (3538944*1152921504606846976+1009721110318684187)))) (.node 2 (.node 1 (.leaf (13111489*1152921504606846976+1080865748903003342)) (.leaf (3538956*1152921504606846976+118862189342891252))) (.node 1 (.leaf (116393728*1152921504606846976+1565936876310607)) (.leaf (1794*1152921504606846976+685737218668699727)))))))
private def tags6a10 : BT Nat := (.node 16 (.node 8 (.node 4 (.node 2 (.node 1 (.leaf (169350338*1152921504606846976+540907519946694758)) (.leaf (1966103*1152921504606846976+37120191276048413))) (.node 1 (.leaf (10361922*1152921504606846976+1009299653683894390)) (.leaf (9216576*1152921504606846976+1015404400241335137)))) (.node 2 (.node 1 (.leaf (8128711*1152921504606846976+325442445250659202)) (.leaf (11670018*1152921504606846976+721965723196753999))) (.node 1 (.leaf (13505472*1152921504606846976+1390014999244800)) (.leaf (3538947*1152921504606846976+216665603958693888))))) (.node 4 (.node 2 (.node 1 (.leaf (13108992*1152921504606846976+504671302053972047)) (.leaf (11671299*1152921504606846976+720586557890793500))) (.node 1 (.leaf (3600323*1152921504606846976+145505099974801435)) (.leaf (139465664*1152921504606846976+649908361080531406)))) (.node 2 (.node 1 (.leaf (11798210*1152921504606846976+180636987643009091)) (.leaf (3671810*1152921504606846976+684548260383217743))) (.node 1 (.leaf (10361216*1152921504606846976+1009281434793441373)) (.leaf (10354691*1152921504606846976+649697211902490691)))))) (.node 8 (.node 4 (.node 2 (.node 1 (.leaf (10360768*1152921504606846976+613915487172225052)) (.leaf (14817088*1152921504606846976+1009299141448830976))) (.node 1 (.leaf (11567040*1152921504606846976+1015879071436996636)) (.leaf (12195392*1152921504606846976+915028724597824)))) (.node 2 (.node 1 (.leaf (3544322*1152921504606846976+613949933082435636)) (.leaf (11011800*1152921504606846976+361466878916309080))) (.node 1 (.leaf (39007*1152921504606846976+14865638057050868)) (.leaf (11669697*1152921504606846976+55451252661682278))))) (.node 4 (.node 2 (.node 1 (.leaf (82708227*1152921504606846976+167864885064030236)) (.leaf (3675778*1152921504606846976+540432187640619023))) (.node 1 (.leaf (47715266*1152921504606846976+540925120940744806)) (.leaf (6952578*1152921504606846976+908003889691924508)))) (.node 2 (.node 1 (.leaf (12846785*1152921504606846976+576954330377150541)) (.leaf (3678016*1152921504606846976+492736159512689))) (.node 1 (.leaf (10490209*1152921504606846976+542227234765668400)) (.leaf (3675072*1152921504606846976+972777751721484288)))))))
private def tags6a11 : BT Nat := (.node 16 (.node 8 (.node 4 (.node 2 (.node 1 (.leaf (960*1152921504606846976+974431374264752155)) (.leaf (4288*1152921504606846976+1008806316531048536))) (.node 1 (.leaf (3545344*1152921504606846976+1010477814786502689)) (.leaf (5888*1152921504606846976+1636649029132299)))) (.node 2 (.node 1 (.leaf (10354688*1152921504606846976+1010196099242776576)) (.leaf (65280*1152921504606846976+1010196340136794112))) (.node 1 (.leaf (6018*1152921504606846976+541903196331705101)) (.leaf (3540672*1152921504606846976+1010267267209887744))))) (.node 4 (.node 2 (.node 1 (.leaf (12195651*1152921504606846976+73447617685753923)) (.leaf 14391289650927710)) (.node 1 (.leaf (8783616*1152921504606846976+718517991424)) (.leaf (76572416*1152921504606846976+1008807330223022127)))) (.node 2 (.node 1 (.leaf (6291456*1152921504606846976+970776016896)) (.leaf (3677440*1152921504606846976+1010284063188000835))) (.node 1 (.leaf (168432576*1152921504606846976+1009298897740396595)) (.leaf (2*1152921504606846976+125960284291666013)))))) (.node 8 (.node 4 (.node 2 (.node 1 (.leaf (3407874*1152921504606846976+108578972383576064)) (.leaf (14812162*1152921504606846976+109268787295057920))) (.node 1 (.leaf (103024386*1152921504606846976+108845226310819923)) (.leaf (161480704*1152921504606846976+1794402976585728)))) (.node 2 (.node 1 (.leaf (10356483*1152921504606846976+145909780505065551)) (.leaf (10356480*1152921504606846976+1028651178893908541))) (.node 1 (.leaf (14823170*1152921504606846976+561508072770515011)) (.leaf (2112*1152921504606846976+482144816269312))))) (.node 4 (.node 2 (.node 1 (.leaf (12344320*1152921504606846976+793618696835932296)) (.leaf (83232453*1152921504606846976+577851531823471625))) (.node 1 (.leaf (8839362*1152921504606846976+130252597125847107)) (.leaf (2140*1152921504606846976+434140732098402383)))) (.node 2 (.node 1 (.leaf (123555073*1152921504606846976+252201819890049126)) (.leaf (3544002*1152921504606846976+721966608121280540))) (.node 1 (.leaf (12222784*1152921504606846976+21727320540940355)) (.leaf (6569*1152921504606846976+793126339078205794)))))))
private def tags6a12 : BT Nat := (.node 16 (.node 8 (.node 4 (.node 2 (.node 1 (.leaf (3676611*1152921504606846976+217352139939422310)) (.leaf (13371138*1152921504606846976+865183950463657984))) (.node 1 (.leaf (6817539*1152921504606846976+252201819827346778)) (.leaf (3544642*1152921504606846976+542438181639977048)))) (.node 2 (.node 1 (.leaf (10373122*1152921504606846976+540907184918310991)) (.leaf (16255083*1152921504606846976+108579462324631585))) (.node 1 (.leaf (11016450*1152921504606846976+218213716330682415)) (.leaf (82056128*1152921504606846976+973692527993612401))))) (.node 4 (.node 2 (.node 1 (.leaf (1728*1152921504606846976+1390377869303836)) (.leaf (12191426*1152921504606846976+109722704994631680))) (.node 1 (.leaf (8783554*1152921504606846976+722564742597785727)) (.leaf (3540767*1152921504606846976+360767254528424003)))) (.node 2 (.node 1 (.leaf (8198978*1152921504606846976+541278553799555139)) (.leaf (52954883*1152921504606846976+793812455825552465))) (.node 1 (.leaf (13375296*1152921504606846976+1027964207464890396)) (.leaf (66719936*1152921504606846976+973956427905399248)))))) (.node 8 (.node 4 (.node 2 (.node 1 (.leaf (76713318*1152921504606846976+757097550649022492)) (.leaf (8918545*1152921504606846976+468709197014540367))) (.node 1 (.leaf (50860994*1152921504606846976+398305363063117891)) (.leaf (3538946*1152921504606846976+542226599110719516)))) (.node 2 (.node 1 (.leaf (3540736*1152921504606846976+493217195915343)) (.leaf (160959875*1152921504606846976+72550855295017027))) (.node 1 (.leaf (8787778*1152921504606846976+110373950873198671)) (.leaf (2885698*1152921504606846976+540696516818399345))))) (.node 4 (.node 2 (.node 1 (.leaf (169744832*1152921504606846976+1010706848149463107)) (.leaf (12191490*1152921504606846976+541611310467676188))) (.node 1 (.leaf (10356112*1152921504606846976+1953308344457238)) (.leaf (147367200*1152921504606846976+758152850143654001)))) (.node 2 (.node 1 (.leaf (113246210*1152921504606846976+541892347525460047)) (.leaf (3670047*1152921504606846976+701893726108181873))) (.node 1 (.leaf (14555520*1152921504606846976+1565704675635228)) (.leaf (4332802*1152921504606846976+540432198294206531)))))))
private def tags6a13 : BT Nat := (.node 16 (.node 8 (.node 4 (.node 2 (.node 1 (.leaf (10418949*1152921504606846976+540929664802257026)) (.leaf (74586496*1152921504606846976+1009985276795214128))) (.node 1 (.leaf (3678144*1152921504606846976+1010231730390614084)) (.leaf (12190695*1152921504606846976+1010460377525311601)))) (.node 2 (.node 1 (.leaf (15207041*1152921504606846976+577850775632404569)) (.leaf (3806787*1152921504606846976+253995982222581852))) (.node 1 (.leaf (13369344*1152921504606846976+685045342839795739)) (.leaf (10360384*1152921504606846976+1548997512851549))))) (.node 4 (.node 2 (.node 1 (.leaf (4290*1152921504606846976+540924536493893660)) (.leaf (15253760*1152921504606846976+973253187421261132))) (.node 1 (.leaf (13375232*1152921504606846976+1009668574640029729)) (.leaf (4327168*1152921504606846976+1009194143819293768)))) (.node 2 (.node 1 (.leaf (1243*1152921504606846976+1009299576676579356)) (.leaf (3708749*1152921504606846976+937927639816083470))) (.node 1 (.leaf (5890*1152921504606846976+1010794470439912377)) (.leaf (3671822*1152921504606846976+1548353322145871)))))) (.node 8 (.node 4 (.node 2 (.node 1 (.leaf (8640*1152921504606846976+1009986578052864079)) (.leaf (3544578*1152921504606846976+548037062465421339))) (.node 1 (.leaf (3753986*1152921504606846976+542069334256703576)) (.leaf (13506369*1152921504606846976+36521915468380188)))) (.node 2 (.node 1 (.leaf (8789056*1152921504606846976+1081341889029427300)) (.leaf (10360035*1152921504606846976+648994212011931727))) (.node 1 (.leaf (3540739*1152921504606846976+217562659392989212)) (.leaf (1731*1152921504606846976+217739371766366235))))) (.node 4 (.node 2 (.node 1 (.leaf (4325378*1152921504606846976+109476749309569118)) (.leaf (11015106*1152921504606846976+939000763156543516))) (.node 1 (.leaf (48895618*1152921504606846976+109740649451935870)) (.leaf (12197186*1152921504606846976+542649361440602179)))) (.node 2 (.node 1 (.leaf (3676611*1152921504606846976+1009650982097420383)) (.leaf (3671808*1152921504606846976+973270977242888259))) (.node 1 (.leaf (922562*1152921504606846976+540925013025519718)) (.leaf (157292928*1152921504606846976+973957212294772736)))))))
private def tags6a14 : BT Nat := (.node 16 (.node 8 (.node 4 (.node 2 (.node 1 (.leaf (13375083*1152921504606846976+542227037012813852)) (.leaf (10354690*1152921504606846976+130023847335488567))) (.node 1 (.leaf (4331266*1152921504606846976+108086923913912348)) (.leaf (6356224*1152921504606846976+1008894853091850268)))) (.node 2 (.node 1 (.leaf (10355586*1152921504606846976+1009299786538555419)) (.leaf (3671746*1152921504606846976+1008806995417036913))) (.node 1 (.leaf (10358979*1152921504606846976+612965423109060698)) (.leaf (54585346*1152921504606846976+558904326295263232))))) (.node 4 (.node 2 (.node 1 (.leaf (10360323*1152921504606846976+686623699918552256)) (.leaf (3544640*1152921504606846976+1009387700816494663))) (.node 1 (.leaf (3670018*1152921504606846976+540432728378603633)) (.leaf (3670016*1152921504606846976+974368323859085391)))) (.node 2 (.node 1 (.leaf (8918592*1152921504606846976+1010196812193232965)) (.leaf 580783047899181)) (.node 1 (.leaf (78080*1152921504606846976+394446876)) (.leaf (145620994*1152921504606846976+902356574419289046)))))) (.node 8 (.node 4 (.node 2 (.node 1 (.leaf (3538946*1152921504606846976+542244397237146913)) (.leaf (29*1152921504606846976+1045328227335305243))) (.node 1 (.leaf (10356416*1152921504606846976+973270779636619264)) (.leaf (10354688*1152921504606846976+1009985560179305222)))) (.node 2 (.node 1 (.leaf (10361943*1152921504606846976+432346148489973829)) (.leaf (84149952*1152921504606846976+20424760257206324))) (.node 1 (.leaf (68425473*1152921504606846976+397713911480062767)) (.leaf (3540738*1152921504606846976+1081357462440771652))))) (.node 4 (.node 2 (.node 1 (.leaf (154798146*1152921504606846976+541821982548422656)) (.leaf (5508992*1152921504606846976+474989140684879))) (.node 1 (.leaf (3540738*1152921504606846976+541610863677669443)) (.leaf (116658369*1152921504606846976+583076290760939520)))) (.node 2 (.node 1 (.leaf (8786889*1152921504606846976+434140156300198260)) (.leaf (10401411*1152921504606846976+793847631158867982))) (.node 1 (.leaf (13107200*1152921504606846976+3589811155900416)) (.leaf (3702301*1152921504606846976+828662331717400591)))))))
private def tags6a15 : BT Nat := (.node 16 (.node 8 (.node 4 (.node 2 (.node 1 (.leaf (5056*1152921504606846976+212077008592896)) (.leaf (4327170*1152921504606846976+542244526362779751))) (.node 1 (.leaf (12845057*1152921504606846976+578009956054394982)) (.leaf (3671811*1152921504606846976+722476575190212608)))) (.node 2 (.node 1 (.leaf (3543424*1152921504606846976+973271217522008106)) (.leaf (78648257*1152921504606846976+504403158676604928))) (.node 1 (.leaf (10360640*1152921504606846976+1021262263283271708)) (.leaf (14157571*1152921504606846976+144618429726709084))))) (.node 4 (.node 2 (.node 1 (.leaf (1816*1152921504606846976+11628668975769693)) (.leaf (13371456*1152921504606846976+973270784107655230))) (.node 1 (.leaf (14814159*1152921504606846976+1178908393402444)) (.leaf (10359761*1152921504606846976+432838921634766876)))) (.node 2 (.node 1 (.leaf (8787520*1152921504606846976+973252749162609360)) (.leaf (3675089*1152921504606846976+517809358002559003))) (.node 1 (.leaf (110102208*1152921504606846976+1010601298695178365)) (.leaf (10362242*1152921504606846976+555368520432651034)))))) (.node 8 (.node 4 (.node 2 (.node 1 (.leaf (3544007*1152921504606846976+290025460887347279)) (.leaf (12196224*1152921504606846976+1009281460173013071))) (.node 1 (.leaf (12058624*1152921504606846976+1010795350245507185)) (.leaf (12320768*1152921504606846976+1389783125385264)))) (.node 2 (.node 1 (.leaf (3543266*1152921504606846976+1046225128251357184)) (.leaf (10359744*1152921504606846976+240518377499))) (.node 1 (.leaf (3686912*1152921504606846976+1009298898172306756)) (.leaf (1837120*1152921504606846976+879025592399))))) (.node 4 (.node 2 (.node 1 (.leaf (3675074*1152921504606846976+1046699885270721177)) (.leaf (3674306*1152921504606846976+540432195920232476))) (.node 1 (.leaf (3670016*1152921504606846976+1337977310165059)) (.leaf (13502208*1152921504606846976+1010425893673284509)))) (.node 2 (.node 1 (.leaf (1841536*1152921504606846976+240635664384)) (.leaf (3544002*1152921504606846976+181332302110302208))) (.node 1 (.leaf (3675088*1152921504606846976+902109940481579035)) (.leaf (10355650*1152921504606846976+686535249647206427)))))))
private def tags6a16 : BT Nat := (.node 16 (.node 8 (.node 4 (.node 2 (.node 1 (.leaf (114952835*1152921504606846976+627496259919261775)) (.leaf (6953346*1152921504606846976+541822416704479299))) (.node 1 (.leaf (63571715*1152921504606846976+252202292378443838)) (.leaf (14948096*1152921504606846976+974572684128082013)))) (.node 2 (.node 1 (.leaf (10356098*1152921504606846976+144591191042848856)) (.leaf (5314*1152921504606846976+541998630630907983))) (.node 1 (.leaf (3677248*1152921504606846976+1010201047030874215)) (.leaf (157423362*1152921504606846976+540924948873535488))))) (.node 4 (.node 2 (.node 1 (.leaf (4329664*1152921504606846976+1023267325501027418)) (.leaf (1805*1152921504606846976+1081357170500667407))) (.node 1 (.leaf (10403231*1152921504606846976+830422228926703695)) (.leaf (2690*1152921504606846976+542420550958505984)))) (.node 2 (.node 1 (.leaf (10373598*1152921504606846976+864691372844783705)) (.leaf (6336514*1152921504606846976+1046021546839275980))) (.node 1 (.leaf (3675648*1152921504606846976+1010600960358281310)) (.leaf (4224*1152921504606846976+973041643102072859)))))) (.node 8 (.node 4 (.node 2 (.node 1 (.leaf (2*1152921504606846976+1009316730778583392)) (.leaf (17041154*1152921504606846976+109476852690651215))) (.node 1 (.leaf (10354690*1152921504606846976+542068793522966556)) (.leaf (10360340*1152921504606846976+540926563835844636)))) (.node 2 (.node 1 (.leaf (10361282*1152921504606846976+544655033699508314)) (.leaf (75040002*1152921504606846976+542422930441691226))) (.node 1 (.leaf (10409474*1152921504606846976+866503699571245135)) (.leaf (3676608*1152921504606846976+974170423400857684))))) (.node 4 (.node 2 (.node 1 (.leaf (3671744*1152921504606846976+1009300873542836303)) (.leaf (3546048*1152921504606846976+612490081990662206))) (.node 1 (.leaf (10430848*1152921504606846976+1009991435778316355)) (.leaf (3592487*1152921504606846976+1046630586489298972)))) (.node 2 (.node 1 (.leaf (10407746*1152921504606846976+1081356736637573199)) (.leaf (7426*1152921504606846976+433984520929311495))) (.node 1 (.leaf (8786882*1152921504606846976+561437738834884687)) (.leaf (3546944*1152921504606846976+5469556819)))))))
private def tags6a17 : BT Nat := (.node 16 (.node 8 (.node 4 (.node 2 (.node 1 (.leaf (8788160*1152921504606846976+1181391001909678)) (.leaf (8783618*1152921504606846976+540432633969145937))) (.node 1 (.leaf (120456960*1152921504606846976+1583300892301312)) (.leaf (3*1152921504606846976+218372046218854479)))) (.node 2 (.node 1 (.leaf (8783555*1152921504606846976+73447617373581396)) (.leaf (10359744*1152921504606846976+1008806319408445519))) (.node 1 (.leaf (10441793*1152921504606846976+578044813664845925)) (.leaf (10416002*1152921504606846976+559238681056147456))))) (.node 4 (.node 2 (.node 1 (.leaf (3671808*1152921504606846976+2234886345777285)) (.leaf (3747106*1152921504606846976+757995201502380111))) (.node 1 (.leaf (12596736*1152921504606846976+1009986006956537856)) (.leaf (1994496*1152921504606846976+1618713220671488)))) (.node 2 (.node 1 (.leaf (5056*1152921504606846976+973727833039831158)) (.leaf (2890818*1152921504606846976+540872438821478422))) (.node 1 (.leaf (13371136*1152921504606846976+1010196855570724966)) (.leaf (8781824*1152921504606846976+1009307095155222607)))))) (.node 8 (.node 4 (.node 2 (.node 1 (.leaf (6296768*1152921504606846976+1028570940264597606)) (.leaf (11539392*1152921504606846976+1011814821282416640))) (.node 1 (.leaf (64618529*1152921504606846976+434457434338099292)) (.leaf (3671811*1152921504606846976+217967777972058112)))) (.node 2 (.node 1 (.leaf (8781826*1152921504606846976+554137264645529627)) (.leaf (3670016*1152921504606846976+973270341520457807))) (.node 1 (.leaf (11534338*1152921504606846976+108773218348904543)) (.leaf (8783618*1152921504606846976+577921144380774479))))) (.node 4 (.node 2 (.node 1 (.leaf (10354690*1152921504606846976+540909624367413315)) (.leaf (3674688*1152921504606846976+1009386858976641117))) (.node 1 (.leaf (13371089*1152921504606846976+720594353772509260)) (.leaf (4288*1152921504606846976+12085835843296423)))) (.node 2 (.node 1 (.leaf (8783554*1152921504606846976+121140025504039014)) (.leaf (6291457*1152921504606846976+360745607546699878))) (.node 1 (.leaf (10359774*1152921504606846976+108614388914585667)) (.leaf (1971341*1152921504606846976+217563243697326967)))))))
private def tags6a18 : BT Nat := (.node 16 (.node 8 (.node 4 (.node 2 (.node 1 (.leaf (5696*1152921504606846976+36292680141142099)) (.leaf (10360066*1152921504606846976+541347431498090538))) (.node 1 (.leaf (3540738*1152921504606846976+541822614583277596)) (.leaf (8783616*1152921504606846976+23521886944272463)))) (.node 2 (.node 1 (.leaf (10358995*1152921504606846976+1390461696663619)) (.leaf (10360642*1152921504606846976+901212738729179169))) (.node 1 (.leaf (2890112*1152921504606846976+973960559781426088)) (.leaf (5069*1152921504606846976+866451025664571450))))) (.node 4 (.node 2 (.node 1 (.leaf (14816896*1152921504606846976+1008806557846134811)) (.leaf (12061248*1152921504606846976+1009281537574930459))) (.node 1 (.leaf (3673345*1152921504606846976+37419258439712796)) (.leaf (3675916*1152921504606846976+446525545157548111)))) (.node 2 (.node 1 (.leaf (135140290*1152921504606846976+540907184943405123)) (.leaf (3540672*1152921504606846976+1009300237887530298))) (.node 1 (.leaf (8783170*1152921504606846976+108297738281607220)) (.leaf (11799106*1152921504606846976+109723435139074075)))))) (.node 8 (.node 4 (.node 2 (.node 1 (.leaf (12320832*1152921504606846976+1009282027486240796)) (.leaf (8788353*1152921504606846976+37419464811143270))) (.node 1 (.leaf (12849472*1152921504606846976+1016864517109454942)) (.leaf (3671811*1152921504606846976+612982903848205652)))) (.node 2 (.node 1 (.leaf (12980418*1152921504606846976+540924777129494550)) (.leaf (160696066*1152921504606846976+181868983312611417))) (.node 1 (.leaf (13375299*1152921504606846976+87644848177340538)) (.leaf (153806208*1152921504606846976+433525357384935452))))) (.node 4 (.node 2 (.node 1 (.leaf (17045762*1152921504606846976+108572908187711510)) (.leaf (1794*1152921504606846976+1046225772420792347))) (.node 1 (.leaf (10356417*1152921504606846976+583990454241177679)) (.leaf (9724995*1152921504606846976+217352034494506011)))) (.node 2 (.node 1 (.leaf (3938434*1152921504606846976+865184388416223260)) (.leaf (3540739*1152921504606846976+613880088349532253))) (.node 1 (.leaf (11011776*1152921504606846976+1010794809411112982)) (.leaf (3674368*1152921504606846976+1548791102765084)))))))
private def tags6a19 : BT Nat := (.node 16 (.node 8 (.node 4 (.node 2 (.node 1 (.leaf (3673666*1152921504606846976+685040240255250525)) (.leaf (164632386*1152921504606846976+144615517800528485))) (.node 1 (.leaf (10354691*1152921504606846976+216665647122274332)) (.leaf (12195650*1152921504606846976+1054413466477070415)))) (.node 2 (.node 1 (.leaf (3545474*1152921504606846976+109900215878348828)) (.leaf (3671746*1152921504606846976+902268716513977504))) (.node 1 (.leaf (1811*1152921504606846976+433524921017098319)) (.leaf (54137794*1152921504606846976+685947612049864719))))) (.node 4 (.node 2 (.node 1 (.leaf (11015107*1152921504606846976+722159993285147708)) (.leaf (9967178*1152921504606846976+458075725438998))) (.node 1 (.leaf (3412928*1152921504606846976+1010196102315716635)) (.leaf (12065765*1152921504606846976+37208491462684731)))) (.node 2 (.node 1 (.leaf (10430786*1152921504606846976+109275079644340313)) (.leaf (12846722*1152921504606846976+1045591818185611291))) (.node 1 (.leaf (12456128*1152921504606846976+973271071497287782)) (.leaf (12191488*1152921504606846976+493260242035479)))))) (.node 8 (.node 4 (.node 2 (.node 1 (.leaf (5793280*1152921504606846976+974262676584822863)) (.leaf (3677250*1152921504606846976+541505757670015055))) (.node 1 (.leaf (8788352*1152921504606846976+1010882873563107395)) (.leaf (28444225*1152921504606846976+379316883205318684)))) (.node 2 (.node 1 (.leaf (13373648*1152921504606846976+1082254578147268675)) (.leaf (12191424*1152921504606846976+1010600951909711951))) (.node 1 (.leaf (3542018*1152921504606846976+541769537306132559)) (.leaf (8783554*1152921504606846976+540925069497628691))))) (.node 4 (.node 2 (.node 1 (.leaf (8786880*1152921504606846976+1009299868734431260)) (.leaf (56579*1152921504606846976+220588481330729053))) (.node 1 (.leaf (73666*1152921504606846976+560916407244554351)) (.leaf (37*1152921504606846976+469553038043066470)))) (.node 2 (.node 1 (.leaf (16647938*1152921504606846976+685040480764952576)) (.leaf (3676608*1152921504606846976+1031605789867014144))) (.node 1 (.leaf (3540736*1152921504606846976+1389783083384832)) (.leaf (10354724*1152921504606846976+613668801686274127)))))))
private def tags6a20 : BT Nat := (.node 16 (.node 8 (.node 4 (.node 2 (.node 1 (.leaf (11539395*1152921504606846976+721660093233527424)) (.leaf (10356480*1152921504606846976+974783260888399872))) (.node 1 (.leaf (13108994*1152921504606846976+542085620772769871)) (.leaf (3673536*1152921504606846976+504905978794403919)))) (.node 2 (.node 1 (.leaf (5509314*1152921504606846976+109476977307664412)) (.leaf (17066626*1152921504606846976+289620288138698845))) (.node 1 (.leaf (8781826*1152921504606846976+540432634220699676)) (.leaf (11798282*1152921504606846976+397126240110254198))))) (.node 4 (.node 2 (.node 1 (.leaf (10360704*1152921504606846976+216665603954579549)) (.leaf (1731*1152921504606846976+129285216043851829))) (.node 1 (.leaf (1708995*1152921504606846976+1125974339150342582)) (.leaf (10356419*1152921504606846976+252694280932618268)))) (.node 2 (.node 1 (.leaf (3671811*1152921504606846976+217563343114940499)) (.leaf (10376450*1152921504606846976+1080864787170228272))) (.node 1 (.leaf (3675075*1152921504606846976+216173735878846492)) (.leaf (3543232*1152921504606846976+973271071430156336)))))) (.node 8 (.node 4 (.node 2 (.node 1 (.leaf (114037711*1152921504606846976+1081954868639569011)) (.leaf (8783553*1152921504606846976+1082043497848037418))) (.node 1 (.leaf (3678338*1152921504606846976+108579212838887534)) (.leaf (10356449*1152921504606846976+324260059590920220)))) (.node 2 (.node 1 (.leaf (5243840*1152921504606846976+1010566218668709915)) (.leaf (3679233*1152921504606846976+540679062306217999))) (.node 1 (.leaf (10356416*1152921504606846976+1009282104812509212)) (.leaf (11535296*1152921504606846976+216666042045356032))))) (.node 4 (.node 2 (.node 1 (.leaf (3538946*1152921504606846976+541822708644632624)) (.leaf (12325826*1152921504606846976+541892109645543424))) (.node 1 (.leaf (10360064*1152921504606846976+807567290470)) (.leaf (13370306*1152921504606846976+540924536502300700)))) (.node 2 (.node 1 (.leaf (10354688*1152921504606846976+240849655808)) (.leaf (128012866*1152921504606846976+542227406564696143))) (.node 1 (.leaf (3675072*1152921504606846976+977545680715460687)) (.leaf (46011330*1152921504606846976+109476414604081180)))))))
private def tags6a21 : BT Nat := (.node 16 (.node 8 (.node 4 (.node 2 (.node 1 (.leaf (10359779*1152921504606846976+613545879466571944)) (.leaf (15468290*1152921504606846976+1046224896365066319))) (.node 1 (.leaf (10359746*1152921504606846976+541779870842286169)) (.leaf (5952*1152921504606846976+587157643251801)))) (.node 2 (.node 1 (.leaf (3670018*1152921504606846976+685040515175053391)) (.leaf (10880704*1152921504606846976+1010091225023305747))) (.node 1 (.leaf (3671745*1152921504606846976+36644764162095132)) (.leaf (8130754*1152921504606846976+938138745826318364))))) (.node 4 (.node 2 (.node 1 (.leaf (3671808*1152921504606846976+1011006138981863452)) (.leaf (8788352*1152921504606846976+974431425635973147))) (.node 1 (.leaf (7341826*1152921504606846976+108579969246353487)) (.leaf (10361220*1152921504606846976+72304125399930907)))) (.node 2 (.node 1 (.leaf (8783552*1152921504606846976+973253393629966364)) (.leaf (3671810*1152921504606846976+866679277883009114))) (.node 1 (.leaf (13108930*1152921504606846976+109898618265408829)) (.leaf (10359746*1152921504606846976+181762707010148380)))))) (.node 8 (.node 4 (.node 2 (.node 1 (.leaf (3675073*1152921504606846976+507341294238988355)) (.leaf (3676610*1152921504606846976+542085861622316015))) (.node 1 (.leaf (12320796*1152921504606846976+398129005007523840)) (.leaf (35653376*1152921504606846976+19967578185195599)))) (.node 2 (.node 1 (.leaf (10096837*1152921504606846976+938561490867191876)) (.leaf (69339202*1152921504606846976+109406492205011023))) (.node 1 (.leaf (14812930*1152921504606846976+557733449352503847)) (.leaf (4291*1152921504606846976+542420749902675995))))) (.node 4 (.node 2 (.node 1 (.leaf (2*1152921504606846976+541822313788661827)) (.leaf (4864*1152921504606846976+1009317469342570524))) (.node 1 (.leaf (3543232*1152921504606846976+493466090137627)) (.leaf (10354691*1152921504606846976+626053808346103808)))) (.node 2 (.node 1 (.leaf (3543257*1152921504606846976+865853003125545039)) (.leaf (11669696*1152921504606846976+1009985869660063811))) (.node 1 (.leaf (3544579*1152921504606846976+252694735983026292)) (.leaf (3546209*1152921504606846976+180619652920086607)))))))
private def tags6a22 : BT Nat := (.node 16 (.node 8 (.node 4 (.node 2 (.node 1 (.leaf (12063682*1152921504606846976+541048360733454424)) (.leaf (14813250*1152921504606846976+540925258379790449))) (.node 1 (.leaf (7424258*1152921504606846976+109423629456022001)) (.leaf (12193984*1152921504606846976+475989960484963)))) (.node 2 (.node 1 (.leaf (3675072*1152921504606846976+1010267146909091916)) (.leaf (8783618*1152921504606846976+541822417018976283))) (.node 1 (.leaf (2885698*1152921504606846976+866083514016129113)) (.leaf (3540736*1152921504606846976+1583709174265935))))) (.node 4 (.node 2 (.node 1 (.leaf (3540738*1152921504606846976+109634503856781340)) (.leaf (1792*1152921504606846976+253855820259948634))) (.node 1 (.leaf (3671810*1152921504606846976+541909939761727516)) (.leaf (10361218*1152921504606846976+324734403043555444)))) (.node 2 (.node 1 (.leaf (156448577*1152921504606846976+339230364440662043)) (.leaf (12062593*1152921504606846976+912577291127781455))) (.node 1 (.leaf (10356482*1152921504606846976+541523349541543989)) (.leaf (10356482*1152921504606846976+145575915160762461)))))) (.node 8 (.node 4 (.node 2 (.node 1 (.leaf (3675970*1152921504606846976+542068741836431460)) (.leaf (8789059*1152921504606846976+144572825712359452))) (.node 1 (.leaf (13428930*1152921504606846976+901212747482585155)) (.leaf (14160834*1152921504606846976+181534010027579392)))) (.node 2 (.node 1 (.leaf (12193986*1152921504606846976+540925468749232863)) (.leaf (11667203*1152921504606846976+612983015626311707))) (.node 1 (.leaf (12210114*1152921504606846976+722230284589785115)) (.leaf (12453633*1152921504606846976+72532986790821888))))) (.node 4 (.node 2 (.node 1 (.leaf (10358976*1152921504606846976+974818857690775645)) (.leaf (8781826*1152921504606846976+540432765087178831))) (.node 1 (.leaf (8783555*1152921504606846976+612983105250293788)) (.leaf (918914*1152921504606846976+562405308987662449)))) (.node 2 (.node 1 (.leaf (11667202*1152921504606846976+109265308157534287)) (.leaf (6530*1152921504606846976+685039965515778062))) (.node 1 (.leaf (3544866*1152921504606846976+469556284761471066)) (.leaf (169608960*1152921504606846976+834083606792271)))))))
private def tags6a23 : BT Nat := (.node 6 (.node 3 (.node 1 (.leaf (3543746*1152921504606846976+1045803362500565050)) (.node 1 (.leaf (3671810*1152921504606846976+541821737981968411)) (.leaf (13371074*1152921504606846976+685761004444844059)))) (.node 1 (.leaf (6165699*1152921504606846976+217984940602556495)) (.node 1 (.leaf (1864067*1152921504606846976+109634787370788864)) (.leaf (16385730*1152921504606846976+181798526848655387))))) (.node 3 (.node 1 (.leaf (2*1152921504606846976+900720609166805020)) (.node 1 (.leaf (3677248*1152921504606846976+974403989384781852)) (.leaf (1795*1152921504606846976+217827324190728285)))) (.node 1 (.leaf (7232*1152921504606846976+500690390966299)) (.node 1 (.leaf (9045696*1152921504606846976+973270289876060160)) (.leaf 1185763983886424)))))
private def tags6 : BT Nat := (.node 384 (.node 192 (.node 96 (.node 32 tags6a0 (.node 32 tags6a1 tags6a2)) (.node 32 tags6a3 (.node 32 tags6a4 tags6a5))) (.node 96 (.node 32 tags6a6 (.node 32 tags6a7 tags6a8)) (.node 32 tags6a9 (.node 32 tags6a10 tags6a11)))) (.node 192 (.node 96 (.node 32 tags6a12 (.node 32 tags6a13 tags6a14)) (.node 32 tags6a15 (.node 32 tags6a16 tags6a17))) (.node 96 (.node 32 tags6a18 (.node 32 tags6a19 tags6a20)) (.node 32 tags6a21 (.node 32 tags6a22 tags6a23)))))
private def bad6a0 : BT Nat := (.node 8 (.node 4 (.node 2 (.node 1 (.leaf ((6140061095105*1152921504606846976+326617229703845528)*1152921504606846976+183253491326685875)) (.leaf ((13525529552194*1152921504606846976+511722850911585792)*1152921504606846976+307089309287107283))) (.node 1 (.leaf ((14596453198147*1152921504606846976+302904052814744872)*1152921504606846976+451274971562479776)) (.leaf ((17921832031363*1152921504606846976+524741618609014272)*1152921504606846976+488240570114879696)))) (.node 2 (.node 1 (.leaf ((23922039351364*1152921504606846976+533432716475090560)*1152921504606846976+639762140783321505)) (.leaf ((24518906007109*1152921504606846976+533398082110739912)*1152921504606846976+786687749852936504))) (.node 1 (.leaf ((50328450523531*1152921504606846976+85785587338710065)*1152921504606846976+434052762997803432)) (.leaf ((70446355598541*1152921504606846976+590295611722811849)*1152921504606846976+643140365201029328))))) (.node 4 (.node 2 (.node 1 (.leaf ((71872419632336*1152921504606846976+380668698970638746)*1152921504606846976+11550375153240371)) (.leaf ((83614726395088*1152921504606846976+596841550340805266)*1152921504606846976+65597994502207795))) (.node 1 (.leaf ((85514987122707*1152921504606846976+373950130200267810)*1152921504606846976+434959310368899460)) (.leaf ((106382766769496*1152921504606846976+106410785807387042)*1152921504606846976+587175730585647682)))) (.node 2 (.node 1 (.leaf ((106485846033752*1152921504606846976+235502304531368195)*1152921504606846976+28241519146965141)) (.leaf ((108158870811672*1152921504606846976+611025291176974507)*1152921504606846976+58337357422404546))) (.node 1 (.leaf ((111182529229977*1152921504606846976+322091599920419859)*1152921504606846976+171164904995984006)) (.node 1 (.leaf ((123421175510170*1152921504606846976+322655139291250707)*1152921504606846976+229500621039649414)) (.leaf ((143068246722592*1152921504606846976+106413800457376827)*1152921504606846976+792666326508115975)))))))
private def bad6 : BT Nat := bad6a0
private def rows6b0 : BT (List Nat) := (.node 1 (.leaf [s8,s16,s59,s74,s85,s139]) (.node 1 (.leaf [s8,s16,s34,s74,s114,s139]) (.leaf [s8,s16,s34,s74,s120,s139])))
private def rows6b1 : BT (List Nat) := (.node 1 (.leaf [s8,s16,s34,s47,s92,s139]) (.node 1 (.leaf [s8,s16,s34,s92,s112,s139]) (.leaf [s8,s16,s34,s92,s120,s139])))
private def rows6b2 : BT (List Nat) := (.node 1 (.leaf [s2,s27,s59,s74,s85,s155]) (.node 1 (.leaf [s2,s27,s34,s74,s114,s155]) (.leaf [s2,s27,s34,s47,s92,s155])))
private def rows6b3 : BT (List Nat) := (.node 1 (.leaf [s25,s27,s59,s74,s85,s129]) (.node 1 (.leaf [s27,s61,s74,s85,s129,s153]) (.leaf [s27,s59,s76,s85,s129,s153])))
private def rows6b4 : BT (List Nat) := (.node 1 (.leaf [s16,s27,s85,s121,s129,s135]) (.node 1 (.leaf [s20,s27,s85,s121,s129,s131]) (.leaf [s27,s70,s85,s102,s121,s129,s131])))
private def rows6b5 : BT (List Nat) := (.node 1 (.leaf [s27,s59,s74,s88,s129,s153]) (.node 1 (.leaf [s5,s16,s27,s126,s129,s131]) (.leaf [s27,s59,s70,s74,s92,s129,s153])))
private def rows6b6 : BT (List Nat) := (.node 1 (.leaf [s16,s27,s70,s74,s126,s129,s131]) (.node 1 (.leaf [s16,s27,s65,s74,s129,s131]) (.leaf [s16,s27,s74,s125,s129,s135])))
private def rows6b7 : BT (List Nat) := (.node 1 (.leaf [s12,s16,s27,s59,s74,s129]) (.node 1 (.leaf [s16,s27,s59,s74,s126,s129,s153]) (.leaf [s16,s27,s65,s74,s129,s153])))
private def rows6b8 : BT (List Nat) := (.node 1 (.leaf [s20,s27,s74,s125,s129,s131]) (.node 1 (.leaf [s27,s70,s74,s102,s125,s129,s131]) (.leaf [s27,s59,s74,s102,s125,s129,s153])))
private def rows6b9 : BT (List Nat) := (.node 1 (.leaf [s12,s27,s47,s66,s74,s129]) (.node 1 (.leaf [s25,s27,s34,s74,s114,s129]) (.leaf [s25,s27,s34,s74,s125,s129])))
private def rows6b10 : BT (List Nat) := (.node 1 (.leaf [s25,s27,s59,s74,s122,s129]) (.node 1 (.leaf [s25,s27,s59,s74,s125,s129]) (.leaf [s27,s37,s74,s114,s129,s153])))
private def rows6b11 : BT (List Nat) := (.node 1 (.leaf [s27,s34,s74,s116,s129,s153]) (.node 1 (.leaf [s27,s66,s74,s125,s129,s153]) (.leaf [s27,s70,s74,s125,s129,s153])))
private def rows6b12 : BT (List Nat) := (.node 1 (.leaf [s27,s34,s76,s114,s129,s153]) (.node 1 (.leaf [s16,s27,s59,s82,s129,s131]) (.leaf [s16,s27,s59,s82,s129,s153])))
private def rows6b13 : BT (List Nat) := (.node 1 (.leaf [s16,s27,s92,s126,s129,s131,s157]) (.node 1 (.leaf [s16,s27,s34,s92,s126,s129,s139]) (.leaf [s16,s27,s59,s92,s129,s135])))
private def rows6b14 : BT (List Nat) := (.node 1 (.leaf [s20,s27,s59,s92,s129,s131]) (.node 1 (.leaf [s27,s59,s70,s92,s102,s129,s131]) (.leaf [s27,s59,s92,s102,s129,s153])))
private def rows6b15 : BT (List Nat) := (.node 1 (.leaf [s24,s27,s47,s92,s129,s158]) (.node 1 (.leaf [s27,s47,s66,s92,s129,s136]) (.leaf [s25,s27,s34,s47,s92,s129])))
private def rows6b16 : BT (List Nat) := (.node 1 (.leaf [s27,s37,s47,s92,s129,s153]) (.node 1 (.leaf [s27,s34,s49,s92,s129,s153]) (.leaf [s27,s59,s66,s92,s129,s153])))
private def rows6b17 : BT (List Nat) := (.node 1 (.leaf [s27,s34,s47,s93,s129,s153]) (.node 1 (.leaf [s16,s27,s47,s123,s129,s135]) (.leaf [s16,s27,s110,s114,s129,s135])))
private def rows6b18 : BT (List Nat) := (.node 1 (.leaf [s16,s27,s112,s122,s129,s135]) (.node 1 (.leaf [s16,s27,s34,s120,s129,s135]) (.leaf [s16,s27,s47,s100,s129,s158])))
private def rows6b19 : BT (List Nat) := (.node 1 (.leaf [s20,s27,s47,s123,s129,s131]) (.node 1 (.leaf [s20,s27,s110,s114,s129,s131]) (.leaf [s20,s27,s112,s122,s129,s131])))
private def rows6b20 : BT (List Nat) := (.node 1 (.leaf [s20,s27,s34,s120,s129,s131]) (.node 1 (.leaf [s27,s34,s102,s120,s129,s153]) (.leaf [s27,s47,s66,s94,s129,s131])))
private def rows6b21 : BT (List Nat) := (.node 1 (.leaf [s27,s34,s106,s120,s129,s153]) (.node 1 (.leaf [s16,s27,s59,s74,s85,s130]) (.leaf [s16,s27,s59,s74,s85,s139])))
private def rows6b22 : BT (List Nat) := (.node 1 (.leaf [s16,s27,s63,s74,s85,s139]) (.node 1 (.leaf [s16,s27,s60,s74,s85,s139]) (.leaf [s16,s27,s61,s74,s85,s139])))
private def rows6b23 : BT (List Nat) := (.node 1 (.leaf [s16,s27,s64,s74,s85,s139]) (.node 1 (.leaf [s16,s27,s62,s74,s85,s139]) (.leaf [s21,s27,s59,s74,s85,s139])))
private def rows6b24 : BT (List Nat) := (.node 1 (.leaf [s17,s27,s59,s74,s85,s139]) (.node 1 (.leaf [s18,s27,s59,s74,s85,s139]) (.leaf [s22,s27,s59,s74,s85,s139])))
private def rows6b25 : BT (List Nat) := (.node 1 (.leaf [s27,s61,s74,s85,s131,s146]) (.node 1 (.leaf [s19,s27,s59,s74,s85,s139]) (.leaf [s20,s27,s59,s74,s85,s139])))
private def rows6b26 : BT (List Nat) := (.node 1 (.leaf [s24,s27,s59,s74,s85,s139]) (.node 1 (.leaf [s26,s27,s59,s74,s85,s139]) (.leaf [s27,s59,s76,s85,s131,s146])))
private def rows6b27 : BT (List Nat) := (.node 1 (.leaf [s18,s27,s59,s85,s131,s168]) (.node 1 (.leaf [s16,s27,s59,s74,s91,s139]) (.leaf [s16,s27,s59,s74,s86,s139])))
private def rows6b28 : BT (List Nat) := (.node 1 (.leaf [s16,s27,s59,s74,s87,s139]) (.node 1 (.leaf [s16,s27,s59,s74,s88,s139]) (.leaf [s27,s59,s74,s88,s131,s146])))
private def rows6b29 : BT (List Nat) := (.node 1 (.leaf [s16,s27,s59,s74,s95,s139]) (.node 1 (.leaf [s16,s27,s34,s74,s96,s139]) (.leaf [s5,s16,s27,s74,s125,s139])))
private def rows6b30 : BT (List Nat) := (.node 1 (.leaf [s5,s16,s27,s59,s92,s139]) (.node 1 (.leaf [s5,s16,s27,s110,s114,s139]) (.leaf [s5,s16,s27,s112,s122,s139])))
private def rows6b31 : BT (List Nat) := (.node 1 (.leaf [s5,s16,s27,s34,s120,s139]) (.node 1 (.leaf [s16,s27,s59,s74,s89,s139]) (.leaf [s16,s27,s59,s74,s90,s139])))
private def rows6b32 : BT (List Nat) := (.node 1 (.leaf [s16,s27,s34,s74,s114,s130]) (.node 1 (.leaf [s16,s27,s34,s74,s125,s130]) (.leaf [s16,s27,s59,s74,s122,s130])))
private def rows6b33 : BT (List Nat) := (.node 1 (.leaf [s16,s27,s59,s74,s125,s130]) (.node 1 (.leaf [s16,s27,s59,s74,s98,s139]) (.leaf [s16,s27,s59,s74,s101,s139])))
private def rows6b34 : BT (List Nat) := (.node 1 (.leaf [s16,s27,s34,s74,s120,s139,s155]) (.node 1 (.leaf [s16,s27,s34,s56,s74,s139]) (.leaf [s16,s27,s59,s74,s113,s139])))
private def rows6b35 : BT (List Nat) := (.node 1 (.leaf [s16,s27,s34,s74,s114,s139]) (.node 1 (.leaf [s16,s27,s41,s74,s114,s139]) (.leaf [s16,s27,s35,s74,s114,s139])))
private def rows6b36 : BT (List Nat) := (.node 1 (.leaf [s16,s27,s36,s74,s114,s139]) (.node 1 (.leaf [s16,s27,s37,s74,s114,s139]) (.leaf [s16,s27,s42,s74,s114,s139])))
private def rows6b37 : BT (List Nat) := (.node 1 (.leaf [s16,s27,s45,s74,s114,s139]) (.node 1 (.leaf [s16,s27,s38,s74,s114,s139]) (.leaf [s16,s27,s44,s74,s114,s139])))
private def rows6b38 : BT (List Nat) := (.node 1 (.leaf [s16,s27,s57,s74,s114,s139]) (.node 1 (.leaf [s16,s27,s34,s74,s119,s139]) (.leaf [s16,s27,s34,s74,s115,s139])))
private def rows6b39 : BT (List Nat) := (.node 1 (.leaf [s16,s27,s34,s74,s116,s139]) (.node 1 (.leaf [s16,s27,s52,s74,s122,s139]) (.leaf [s16,s27,s34,s74,s117,s139])))
private def rows6b40 : BT (List Nat) := (.node 1 (.leaf [s16,s27,s34,s74,s120,s139]) (.node 1 (.leaf [s16,s27,s59,s74,s120,s139]) (.leaf [s16,s27,s34,s74,s118,s139])))
private def rows6b41 : BT (List Nat) := (.node 1 (.leaf [s16,s27,s34,s74,s124,s139]) (.node 1 (.leaf [s16,s27,s34,s74,s125,s139]) (.leaf [s16,s27,s34,s74,s126,s139])))
private def rows6b42 : BT (List Nat) := (.node 1 (.leaf [s16,s27,s67,s74,s125,s139]) (.node 1 (.leaf [s16,s27,s74,s125,s139,s157]) (.leaf [s16,s27,s66,s74,s125,s139])))
private def rows6b43 : BT (List Nat) := (.node 1 (.leaf [s16,s27,s74,s125,s139,s158]) (.node 1 (.leaf [s16,s27,s74,s125,s139,s159]) (.leaf [s16,s27,s59,s74,s123,s139])))
private def rows6b44 : BT (List Nat) := (.node 1 (.leaf [s16,s27,s59,s74,s125,s139]) (.node 1 (.leaf [s16,s27,s59,s74,s126,s139]) (.leaf [s16,s27,s72,s74,s125,s139])))
private def rows6b45 : BT (List Nat) := (.node 1 (.leaf [s16,s27,s74,s125,s139,s161]) (.node 1 (.leaf [s16,s27,s70,s74,s125,s139]) (.leaf [s16,s27,s74,s125,s139,s164])))
private def rows6b46 : BT (List Nat) := (.node 1 (.leaf [s16,s27,s74,s125,s139,s165]) (.node 1 (.leaf [s16,s27,s34,s74,s114,s143]) (.leaf [s16,s27,s34,s74,s114,s140])))
private def rows6b47 : BT (List Nat) := (.node 1 (.leaf [s16,s27,s34,s74,s114,s145]) (.node 1 (.leaf [s16,s27,s34,s74,s114,s141]) (.leaf [s16,s27,s34,s74,s114,s155,s170])))
private def rows6b48 : BT (List Nat) := (.node 1 (.leaf [s16,s27,s34,s74,s114,s142]) (.node 1 (.leaf [s21,s27,s34,s74,s114,s139]) (.leaf [s17,s27,s34,s74,s114,s139])))
private def rows6b49 : BT (List Nat) := (.node 1 (.leaf [s18,s27,s34,s74,s114,s139]) (.node 1 (.leaf [s22,s27,s34,s74,s114,s139]) (.leaf [s27,s37,s74,s114,s131,s146])))
private def rows6b50 : BT (List Nat) := (.node 1 (.leaf [s27,s34,s74,s116,s131,s146]) (.node 1 (.leaf [s19,s27,s34,s74,s114,s139]) (.leaf [s23,s27,s34,s74,s114,s139])))
private def rows6b51 : BT (List Nat) := (.node 1 (.leaf [s20,s27,s34,s74,s114,s139]) (.node 1 (.leaf [s27,s34,s74,s102,s114,s139,s155]) (.leaf [s24,s27,s34,s74,s114,s139])))
private def rows6b52 : BT (List Nat) := (.node 1 (.leaf [s16,s27,s34,s75,s114,s139]) (.node 1 (.leaf [s16,s27,s59,s92,s103,s139]) (.leaf [s16,s27,s34,s103,s120,s139])))
private def rows6b53 : BT (List Nat) := (.node 1 (.leaf [s16,s27,s34,s76,s114,s139]) (.node 1 (.leaf [s16,s27,s34,s79,s114,s139]) (.leaf [s16,s27,s59,s92,s139,s168])))
private def rows6b54 : BT (List Nat) := (.node 1 (.leaf [s16,s27,s34,s120,s139,s168]) (.node 1 (.leaf [s16,s27,s34,s81,s114,s139]) (.leaf [s16,s27,s34,s77,s114,s139])))
private def rows6b55 : BT (List Nat) := (.node 1 (.leaf [s16,s27,s34,s80,s114,s139]) (.node 1 (.leaf [s16,s27,s34,s47,s82,s139]) (.leaf [s16,s27,s34,s84,s114,s139])))
private def rows6b56 : BT (List Nat) := (.node 1 (.leaf [s16,s27,s34,s89,s112,s139]) (.node 1 (.leaf [s16,s27,s34,s59,s92,s139,s172]) (.leaf [s6,s27,s47,s66,s92,s139])))
private def rows6b57 : BT (List Nat) := (.node 1 (.leaf [s16,s27,s59,s92,s102,s139]) (.node 1 (.leaf [s16,s27,s59,s92,s139,s169]) (.leaf [s16,s27,s59,s92,s139,s170])))
private def rows6b58 : BT (List Nat) := (.node 1 (.leaf [s16,s27,s34,s59,s92,s139,s176]) (.node 1 (.leaf [s16,s27,s34,s92,s120,s139,s155]) (.leaf [s16,s27,s34,s47,s92,s139])))
private def rows6b59 : BT (List Nat) := (.node 1 (.leaf [s16,s27,s41,s47,s92,s139]) (.node 1 (.leaf [s16,s27,s35,s47,s92,s139]) (.leaf [s16,s27,s36,s47,s92,s139])))
private def rows6b60 : BT (List Nat) := (.node 1 (.leaf [s16,s27,s37,s47,s92,s139]) (.node 1 (.leaf [s16,s27,s42,s47,s92,s139]) (.leaf [s16,s27,s47,s92,s123,s139,s157])))
private def rows6b61 : BT (List Nat) := (.node 1 (.leaf [s16,s27,s45,s47,s92,s139]) (.node 1 (.leaf [s16,s27,s38,s47,s92,s139]) (.leaf [s16,s27,s40,s47,s92,s139])))
private def rows6b62 : BT (List Nat) := (.node 1 (.leaf [s16,s27,s47,s92,s123,s139,s159]) (.node 1 (.leaf [s16,s27,s34,s54,s92,s139]) (.leaf [s16,s27,s34,s48,s92,s139])))
private def rows6b63 : BT (List Nat) := (.node 1 (.leaf [s16,s27,s34,s49,s92,s139]) (.node 1 (.leaf [s16,s27,s34,s92,s111,s139]) (.leaf [s16,s27,s34,s55,s92,s139])))
private def rows6b64 : BT (List Nat) := (.node 1 (.leaf [s16,s27,s34,s50,s92,s139]) (.node 1 (.leaf [s16,s27,s34,s51,s92,s139]) (.leaf [s16,s27,s34,s52,s92,s139])))
private def rows6b65 : BT (List Nat) := (.node 1 (.leaf [s16,s27,s34,s92,s120,s139]) (.node 1 (.leaf [s16,s27,s34,s92,s120,s139,s157]) (.leaf [s16,s27,s34,s92,s120,s139,s159])))
private def rows6b66 : BT (List Nat) := (.node 1 (.leaf [s16,s27,s34,s53,s92,s139]) (.node 1 (.leaf [s16,s27,s34,s58,s92,s139]) (.leaf [s16,s27,s34,s92,s121,s139])))
private def rows6b67 : BT (List Nat) := (.node 1 (.leaf [s16,s27,s34,s92,s125,s139]) (.node 1 (.leaf [s16,s27,s34,s92,s126,s139]) (.leaf [s16,s27,s59,s67,s92,s139])))
private def rows6b68 : BT (List Nat) := (.node 1 (.leaf [s16,s27,s59,s92,s139,s157]) (.node 1 (.leaf [s16,s27,s59,s92,s110,s139]) (.leaf [s16,s27,s59,s66,s92,s139])))
private def rows6b69 : BT (List Nat) := (.node 1 (.leaf [s16,s27,s59,s92,s139,s158]) (.node 1 (.leaf [s16,s27,s59,s92,s139,s159]) (.leaf [s16,s27,s34,s47,s92,s143])))
private def rows6b70 : BT (List Nat) := (.node 1 (.leaf [s16,s27,s34,s47,s92,s140]) (.node 1 (.leaf [s16,s27,s34,s47,s92,s145]) (.leaf [s16,s27,s34,s47,s92,s141])))
private def rows6b71 : BT (List Nat) := (.node 1 (.leaf [s16,s27,s34,s47,s92,s155,s170]) (.node 1 (.leaf [s16,s27,s34,s47,s92,s155,s176]) (.leaf [s16,s27,s34,s47,s92,s159,s176])))
private def rows6b72 : BT (List Nat) := (.node 1 (.leaf [s16,s27,s34,s47,s92,s142]) (.node 1 (.leaf [s16,s27,s34,s108,s120,s139]) (.leaf [s16,s27,s34,s120,s139,s172])))
private def rows6b73 : BT (List Nat) := (.node 1 (.leaf [s16,s27,s34,s78,s114,s139]) (.node 1 (.leaf [s16,s27,s34,s102,s114,s139,s170]) (.leaf [s16,s27,s34,s102,s120,s139])))
private def rows6b74 : BT (List Nat) := (.node 1 (.leaf [s16,s27,s34,s106,s120,s139]) (.node 1 (.leaf [s16,s27,s34,s83,s114,s139]) (.leaf [s16,s27,s34,s120,s139,s169])))
private def rows6b75 : BT (List Nat) := (.node 1 (.leaf [s16,s27,s34,s120,s139,s170]) (.node 1 (.leaf [s16,s27,s34,s120,s139,s174]) (.leaf [s16,s27,s34,s120,s139,s176])))
private def rows6b76 : BT (List Nat) := (.node 1 (.leaf [s16,s28,s34,s74,s114,s139]) (.node 1 (.leaf [s2,s34,s74,s114,s129,s154]) (.leaf [s2,s34,s74,s114,s148,s153])))
private def rows6b77 : BT (List Nat) := (.node 1 (.leaf [s2,s32,s34,s74,s114,s139]) (.node 1 (.leaf [s2,s34,s74,s114,s146,s150]) (.leaf [s29,s34,s74,s114,s129,s153])))
private def rows6b78 : BT (List Nat) := (.node 1 (.leaf [s16,s29,s34,s74,s114,s139]) (.node 1 (.leaf [s16,s34,s74,s114,s139,s147]) (.leaf [s16,s30,s34,s74,s114,s139])))
private def rows6b79 : BT (List Nat) := (.node 1 (.leaf [s16,s59,s74,s91,s129,s150]) (.node 1 (.leaf [s16,s59,s74,s86,s129,s150]) (.leaf [s16,s59,s74,s87,s129,s150])))
private def rows6b80 : BT (List Nat) := (.node 1 (.leaf [s16,s59,s74,s88,s129,s150]) (.node 1 (.leaf [s16,s59,s74,s95,s129,s150]) (.leaf [s16,s34,s74,s96,s129,s150])))
private def rows6b81 : BT (List Nat) := (.node 1 (.leaf [s16,s34,s74,s96,s129,s152]) (.node 1 (.leaf [s16,s59,s70,s74,s92,s129,s150]) (.leaf [s16,s59,s74,s92,s129,s152])))
private def rows6b82 : BT (List Nat) := (.node 1 (.leaf [s16,s59,s74,s92,s129,s154]) (.node 1 (.leaf [s32,s59,s74,s92,s129,s150]) (.leaf [s32,s59,s74,s92,s129,s139])))
private def rows6b83 : BT (List Nat) := (.node 1 (.leaf [s32,s59,s74,s92,s129,s153]) (.node 1 (.leaf [s32,s59,s74,s92,s129,s154]) (.leaf [s16,s59,s74,s102,s125,s129,s150])))
private def rows6b84 : BT (List Nat) := (.node 1 (.leaf [s16,s33,s59,s74,s122,s129]) (.node 1 (.leaf [s16,s33,s59,s74,s125,s129]) (.leaf [s16,s59,s74,s99,s129,s150])))
private def rows6b85 : BT (List Nat) := (.node 1 (.leaf [s16,s34,s74,s114,s129,s150]) (.node 1 (.leaf [s16,s41,s74,s114,s129,s150]) (.leaf [s16,s35,s74,s114,s129,s150])))
private def rows6b86 : BT (List Nat) := (.node 1 (.leaf [s16,s36,s74,s114,s129,s150]) (.node 1 (.leaf [s16,s37,s74,s114,s129,s150]) (.leaf [s16,s42,s74,s114,s129,s150])))
private def rows6b87 : BT (List Nat) := (.node 1 (.leaf [s16,s45,s74,s114,s129,s150]) (.node 1 (.leaf [s16,s38,s74,s114,s129,s150]) (.leaf [s16,s39,s74,s114,s129,s150])))
private def rows6b88 : BT (List Nat) := (.node 1 (.leaf [s16,s57,s74,s114,s129,s150]) (.node 1 (.leaf [s16,s34,s74,s119,s129,s150]) (.leaf [s16,s34,s74,s115,s129,s150])))
private def rows6b89 : BT (List Nat) := (.node 1 (.leaf [s16,s34,s74,s116,s129,s150]) (.node 1 (.leaf [s16,s34,s74,s117,s129,s150]) (.leaf [s16,s34,s74,s120,s129,s150])))
private def rows6b90 : BT (List Nat) := (.node 1 (.leaf [s16,s59,s74,s120,s129,s150]) (.node 1 (.leaf [s16,s34,s74,s126,s129,s150]) (.leaf [s16,s67,s74,s125,s129,s150])))
private def rows6b91 : BT (List Nat) := (.node 1 (.leaf [s16,s74,s125,s129,s150,s157]) (.node 1 (.leaf [s16,s66,s74,s125,s129,s150]) (.leaf [s16,s74,s125,s129,s150,s158])))
private def rows6b92 : BT (List Nat) := (.node 1 (.leaf [s16,s74,s125,s129,s150,s166]) (.node 1 (.leaf [s16,s59,s74,s123,s129,s150]) (.leaf [s16,s59,s74,s125,s129,s150])))
private def rows6b93 : BT (List Nat) := (.node 1 (.leaf [s16,s59,s74,s126,s129,s150]) (.node 1 (.leaf [s16,s72,s74,s125,s129,s150]) (.leaf [s16,s74,s125,s129,s150,s161])))
private def rows6b94 : BT (List Nat) := (.node 1 (.leaf [s16,s70,s74,s125,s129,s150]) (.node 1 (.leaf [s16,s74,s125,s129,s150,s164]) (.leaf [s16,s74,s125,s129,s150,s167])))
private def rows6b95 : BT (List Nat) := (.node 1 (.leaf [s16,s59,s74,s114,s129,s152]) (.node 1 (.leaf [s16,s34,s74,s120,s129,s152]) (.leaf [s16,s34,s74,s125,s129,s152])))
private def rows6b96 : BT (List Nat) := (.node 1 (.leaf [s16,s59,s74,s122,s129,s152]) (.node 1 (.leaf [s16,s59,s74,s125,s129,s152]) (.leaf [s16,s59,s74,s114,s129,s154])))
private def rows6b97 : BT (List Nat) := (.node 1 (.leaf [s16,s59,s74,s122,s129,s154]) (.node 1 (.leaf [s16,s59,s74,s125,s129,s154]) (.leaf [s32,s59,s74,s114,s129,s150])))
private def rows6b98 : BT (List Nat) := (.node 1 (.leaf [s32,s59,s74,s122,s129,s150]) (.node 1 (.leaf [s32,s59,s74,s125,s129,s150]) (.leaf [s32,s59,s74,s122,s129,s153])))
private def rows6b99 : BT (List Nat) := (.node 1 (.leaf [s32,s59,s74,s125,s129,s153]) (.node 1 (.leaf [s32,s59,s74,s125,s129,s154]) (.leaf [s16,s59,s92,s103,s129,s150])))
private def rows6b100 : BT (List Nat) := (.node 1 (.leaf [s16,s59,s92,s129,s150,s168]) (.node 1 (.leaf [s16,s59,s92,s102,s129,s150]) (.leaf [s16,s59,s92,s129,s150,s169])))
private def rows6b101 : BT (List Nat) := (.node 1 (.leaf [s16,s59,s92,s129,s150,s177]) (.node 1 (.leaf [s16,s59,s92,s110,s129,s150]) (.leaf [s32,s34,s92,s114,s129,s150])))
private def rows6b102 : BT (List Nat) := (.node 1 (.leaf [s32,s34,s92,s112,s129,s150]) (.node 1 (.leaf [s32,s34,s92,s120,s129,s150]) (.leaf [s32,s34,s59,s92,s129,s150])))
private def rows6b103 : BT (List Nat) := (.node 1 (.leaf [s32,s34,s92,s112,s129,s139]) (.node 1 (.leaf [s32,s34,s92,s120,s129,s139]) (.leaf [s32,s34,s59,s92,s129,s139])))
private def rows6b104 : BT (List Nat) := (.node 1 (.leaf [s32,s34,s92,s112,s129,s153]) (.node 1 (.leaf [s32,s34,s92,s120,s129,s153]) (.leaf [s32,s34,s92,s120,s129,s154])))
private def refs6 : BT (List Nat) := (.node 156 (.node 78 (.node 39 (.node 18 (.node 9 (.node 3 rows6b0 (.node 3 rows6b1 rows6b2)) (.node 3 rows6b3 (.node 3 rows6b4 rows6b5))) (.node 9 (.node 3 rows6b6 (.node 3 rows6b7 rows6b8)) (.node 6 (.node 3 rows6b9 rows6b10) (.node 3 rows6b11 rows6b12)))) (.node 18 (.node 9 (.node 3 rows6b13 (.node 3 rows6b14 rows6b15)) (.node 3 rows6b16 (.node 3 rows6b17 rows6b18))) (.node 9 (.node 3 rows6b19 (.node 3 rows6b20 rows6b21)) (.node 6 (.node 3 rows6b22 rows6b23) (.node 3 rows6b24 rows6b25))))) (.node 39 (.node 18 (.node 9 (.node 3 rows6b26 (.node 3 rows6b27 rows6b28)) (.node 3 rows6b29 (.node 3 rows6b30 rows6b31))) (.node 9 (.node 3 rows6b32 (.node 3 rows6b33 rows6b34)) (.node 6 (.node 3 rows6b35 rows6b36) (.node 3 rows6b37 rows6b38)))) (.node 18 (.node 9 (.node 3 rows6b39 (.node 3 rows6b40 rows6b41)) (.node 3 rows6b42 (.node 3 rows6b43 rows6b44))) (.node 9 (.node 3 rows6b45 (.node 3 rows6b46 rows6b47)) (.node 6 (.node 3 rows6b48 rows6b49) (.node 3 rows6b50 rows6b51)))))) (.node 78 (.node 39 (.node 18 (.node 9 (.node 3 rows6b52 (.node 3 rows6b53 rows6b54)) (.node 3 rows6b55 (.node 3 rows6b56 rows6b57))) (.node 9 (.node 3 rows6b58 (.node 3 rows6b59 rows6b60)) (.node 6 (.node 3 rows6b61 rows6b62) (.node 3 rows6b63 rows6b64)))) (.node 18 (.node 9 (.node 3 rows6b65 (.node 3 rows6b66 rows6b67)) (.node 3 rows6b68 (.node 3 rows6b69 rows6b70))) (.node 9 (.node 3 rows6b71 (.node 3 rows6b72 rows6b73)) (.node 6 (.node 3 rows6b74 rows6b75) (.node 3 rows6b76 rows6b77))))) (.node 39 (.node 18 (.node 9 (.node 3 rows6b78 (.node 3 rows6b79 rows6b80)) (.node 3 rows6b81 (.node 3 rows6b82 rows6b83))) (.node 9 (.node 3 rows6b84 (.node 3 rows6b85 rows6b86)) (.node 6 (.node 3 rows6b87 rows6b88) (.node 3 rows6b89 rows6b90)))) (.node 21 (.node 9 (.node 3 rows6b91 (.node 3 rows6b92 rows6b93)) (.node 6 (.node 3 rows6b94 rows6b95) (.node 3 rows6b96 rows6b97))) (.node 9 (.node 3 rows6b98 (.node 3 rows6b99 rows6b100)) (.node 6 (.node 3 rows6b101 rows6b102) (.node 3 rows6b103 rows6b104)))))))
private def level6 : Layer := ⟨1847,5981,9,11,disp6,tags6,136,bad6,refs6⟩
private def disp7a0 : BT Nat := (.node 16 (.node 8 (.node 4 (.node 2 (.node 1 (.leaf 2251902911791123) (.leaf 242665751427)) (.node 1 (.leaf 34378614529) (.leaf 1126176137478145))) (.node 2 (.node 1 (.leaf 1130676178912262) (.leaf 2256232494661639)) (.node 1 (.leaf 21995345510537) (.leaf 1710840373903873)))) (.node 4 (.node 2 (.node 1 (.leaf 567348002045953) (.leaf 8444355601777027)) (.node 1 (.leaf 5651490049933319) (.leaf 189150628200456))) (.node 2 (.node 1 (.leaf 1139678164255874) (.leaf 22128220964224)) (.node 1 (.leaf 607205566972033) (.leaf 19329502468))))) (.node 8 (.node 4 (.node 2 (.node 1 (.leaf 2251835784071296) (.leaf 1688849860280321)) (.node 1 (.leaf 21528712820459017) (.leaf 11821959226589442))) (.node 2 (.node 1 (.leaf 4399925707904) (.leaf 1125934285458817)) (.node 1 (.leaf 2916008733999360) (.leaf 1141211198914573)))) (.node 4 (.node 2 (.node 1 (.leaf 1693734850805888) (.leaf 1169880374067330)) (.node 1 (.leaf 2252185826033666) (.leaf 563431262486784))) (.node 2 (.node 1 (.leaf 1183452474949632) (.leaf 3949514488562434)) (.node 1 (.leaf 2256404823933057) (.leaf 8444455463993355))))))
private def disp7a1 : BT Nat := (.node 16 (.node 8 (.node 4 (.node 2 (.node 1 (.leaf 448018777348) (.leaf 594079878512768)) (.node 1 (.leaf 3378563013149440) (.leaf 3953844098777092))) (.node 2 (.node 1 (.leaf 562987268064010) (.leaf 4467359514624)) (.node 1 (.leaf 5163549540352385) (.leaf 5070951125385737)))) (.node 4 (.node 2 (.node 1 (.leaf 4503875048669186) (.leaf 1693316630446080)) (.node 1 (.leaf 563134370683776) (.leaf 11865931634475268))) (.node 2 (.node 1 (.leaf 35443982344) (.leaf 35184640524302)) (.node 1 (.leaf 4398046511492) (.leaf 1688850135154817))))) (.node 8 (.node 4 (.node 2 (.node 1 (.leaf 584974545748743) (.leaf 7327147389649152)) (.node 1 (.leaf 1728741784977540) (.leaf 2814750849237376))) (.node 2 (.node 1 (.leaf 275414810638) (.leaf 35803931625624)) (.node 1 (.leaf 590304331776011) (.leaf 1126141230433920)))) (.node 4 (.node 2 (.node 1 (.leaf 44188242641152) (.leaf 4569573282187786)) (.node 1 (.leaf 31234344402949) (.leaf 26392309926157))) (.node 2 (.node 1 (.leaf 8864812499073) (.leaf 1710840638079104)) (.node 1 (.leaf 15221948233583746) (.leaf 1125900712280832))))))
private def disp7a2 : BT Nat := (.node 16 (.node 8 (.node 4 (.node 2 (.node 1 (.leaf 1702216069382286) (.leaf 4534767401877632)) (.node 1 (.leaf 6262886951305218) (.leaf 1688953207932064))) (.node 2 (.node 1 (.leaf 2269427972195585) (.leaf 30788475322897)) (.node 1 (.leaf 2256577698644107) (.leaf 6192488421277699)))) (.node 4 (.node 2 (.node 1 (.leaf 1200770047312384) (.leaf 16365371856650371)) (.node 1 (.leaf 52777101459458) (.leaf 92359801061778))) (.node 2 (.node 1 (.leaf 1688853094072328) (.leaf 646583714578709)) (.node 1 (.leaf 6764298615406607) (.leaf 16334485681389696))))) (.node 8 (.node 4 (.node 2 (.node 1 (.leaf 4534422253045024) (.leaf 629025116537474)) (.node 1 (.leaf 2251801434851457) (.leaf 3377699724787712))) (.node 2 (.node 1 (.leaf 11838821548545) (.leaf 585043539919109)) (.node 1 (.leaf 1126002988155531) (.leaf 5068061698768914)))) (.node 4 (.node 2 (.node 1 (.leaf 568176391749633) (.leaf 4467839763074)) (.node 1 (.leaf 92531314409728) (.leaf 602533458429840))) (.node 2 (.node 1 (.leaf 4405413806482) (.leaf 8444698662372994)) (.node 1 (.leaf 10705087085183003) (.leaf 7881644555894786))))))
private def disp7a3 : BT Nat := (.node 16 (.node 8 (.node 4 (.node 2 (.node 1 (.leaf 1157000035631876) (.leaf 624562064900096)) (.node 1 (.leaf 2251799820129283) (.leaf 15243629505282433))) (.node 2 (.node 1 (.leaf 5691072185402374) (.leaf 17574766999322624)) (.node 1 (.leaf 550039062404) (.leaf 5058135590670)))) (.node 4 (.node 2 (.node 1 (.leaf 730284601377152) (.leaf 48413947232898)) (.node 1 (.leaf 92806476742657) (.leaf 15300941792313346))) (.node 2 (.node 1 (.leaf 2823649482621056) (.leaf 2251805450865061)) (.node 1 (.leaf 572571189904017) (.leaf 310059860506))))) (.node 8 (.node 4 (.node 2 (.node 1 (.leaf 1161118932304131) (.leaf 3395399012336513)) (.node 1 (.leaf 10133523826540680) (.leaf 1288637291479060))) (.node 2 (.node 1 (.leaf 9631724275254144) (.leaf 68736256524)) (.node 1 (.leaf 13423658141528) (.leaf 1728466915442823)))) (.node 4 (.node 2 (.node 1 (.leaf 567362522957952) (.leaf 1689196980913154)) (.node 1 (.leaf 1196268653232136) (.leaf 6759970896921351))) (.node 2 (.node 1 (.leaf 1693557144420357) (.leaf 1126005160951810)) (.node 1 (.leaf 20899826533319315) (.leaf 28746456634492676))))))
private def disp7a4 : BT Nat := (.node 12 (.node 6 (.node 3 (.node 1 (.leaf 611708314389377) (.node 1 (.leaf 4547683234842241) (.leaf 598137013026822))) (.node 1 (.leaf 8796097495315) (.node 1 (.leaf 7952672105725999) (.leaf 5066657760281216)))) (.node 3 (.node 1 (.leaf 21955392058933760) (.node 1 (.leaf 562985152037414) (.leaf 1152460021011201))) (.node 1 (.leaf 567795261702659) (.node 1 (.leaf 4433584901262) (.leaf 1710840634131972))))) (.node 6 (.node 3 (.node 1 (.leaf 10203538328141825) (.node 1 (.leaf 563740510568833) (.leaf 4676433166598))) (.node 1 (.leaf 2867667887194763) (.node 1 (.leaf 9011703874375553) (.leaf 1147892834288654)))) (.node 3 (.node 1 (.leaf 563877674746124) (.node 1 (.leaf 12443415539323009) (.leaf 3369935799897874))) (.node 2 (.node 1 (.leaf 607239935099395) (.leaf 3434878639047809)) (.node 1 (.leaf 8457478874353920) (.leaf 21991574749220))))))
private def disp7 : BT Nat := (.node 64 (.node 32 disp7a0 disp7a1) (.node 32 disp7a2 (.node 32 disp7a3 disp7a4)))
private def tags7a0 : BT Nat := (.node 16 (.node 8 (.node 4 (.node 2 (.node 1 (.leaf (169355457*1152921504606846976+504403270129348620)) (.leaf (193724416*1152921504606846976+468666195738961920))) (.node 1 (.leaf (1313689*1152921504606846976+829313809448538125)) (.leaf (1706339*1152921504606846976+504410124757069870)))) (.node 2 (.node 1 (.leaf (15*1152921504606846976+180360743697252365)) (.leaf (2995*1152921504606846976+977721396236910629))) (.node 1 (.leaf (3146560*1152921504606846976+216824259983536194)) (.leaf (6029341*1152921504606846976+1009035410950719501))))) (.node 4 (.node 2 (.node 1 (.leaf (31*1152921504606846976+558345748480)) (.leaf (5112641*1152921504606846976+504614693994782730))) (.node 1 (.leaf (6032256*1152921504606846976+576460752303517708)) (.leaf (193203072*1152921504606846976+433084436234483209)))) (.node 2 (.node 1 (.leaf (6072193*1152921504606846976+180143985149370434)) (.leaf (26476545*1152921504606846976+180143985094819886))) (.node 1 (.leaf 469191994170693678) (.leaf (339520*1152921504606846976+468374833743423488)))))) (.node 8 (.node 4 (.node 2 (.node 1 (.leaf (1*1152921504606846976+180144302976925742)) (.leaf (1576448*1152921504606846976+433313237732190208))) (.node 1 (.leaf (6029312*1152921504606846976+900720363615316032)) (.leaf (186124608*1152921504606846976+432345564382892098)))) (.node 2 (.node 1 (.leaf (2944*1152921504606846976+111720593408)) (.leaf (133169153*1152921504606846976+648518681541738544))) (.node 1 (.leaf (4849664*1152921504606846976+433154907866738690)) (.leaf (171445121*1152921504606846976+184067145712365581))))) (.node 4 (.node 2 (.node 1 (.leaf (4850352*1152921504606846976+639230067532197934)) (.leaf (3148672*1152921504606846976+26071722952376320))) (.node 1 (.leaf (769*1152921504606846976+649169815763757056)) (.leaf (1577537*1152921504606846976+189591384326406160)))) (.node 2 (.node 1 (.leaf (180095552*1152921504606846976+433313134460037452)) (.leaf (1706818*1152921504606846976+497131512623104555))) (.node 1 (.leaf (72320321*1152921504606846976+937923001104992302)) (.leaf (8651584*1152921504606846976+490998514025783364)))))))
private def tags7a1 : BT Nat := (.node 16 (.node 8 (.node 4 (.node 2 (.node 1 (.leaf (38582784*1152921504606846976+488095519860613354)) (.leaf (187567745*1152921504606846976+205894341388926989))) (.node 1 (.leaf (1704728*1152921504606846976+216413111358351406)) (.leaf (66272432*1152921504606846976+360952822642059330)))) (.node 2 (.node 1 (.leaf (6030145*1152921504606846976+505547045545782418)) (.leaf (1704768*1152921504606846976+579755799849562290))) (.node 1 (.leaf (1575808*1152921504606846976+432574661007374382)) (.leaf (6554432*1152921504606846976+468585785361201165))))) (.node 4 (.node 2 (.node 1 (.leaf (4850497*1152921504606846976+505212613727119424)) (.leaf (4852609*1152921504606846976+505212794015189008))) (.node 1 (.leaf (7077920*1152921504606846976+800145511217627157)) (.leaf (8653696*1152921504606846976+487251859506032706)))) (.node 2 (.node 1 (.leaf (6029632*1152921504606846976+472446429194)) (.leaf (6096769*1152921504606846976+504403158265495598))) (.node 1 (.leaf (8650752*1152921504606846976+276825018)) (.leaf (1705985*1152921504606846976+504624211642361893)))))) (.node 8 (.node 4 (.node 2 (.node 1 (.leaf 510749193629742) (.leaf (1047*1152921504606846976+1080864460375064622))) (.node 1 (.leaf (6029314*1152921504606846976+72708900213856256)) (.leaf 10309132963833869))) (.node 2 (.node 1 (.leaf (7077888*1152921504606846976+468374361246531584)) (.leaf (8741568*1152921504606846976+652835123200))) (.node 1 (.leaf (1703937*1152921504606846976+505206214259402807)) (.leaf (4865*1152921504606846976+865500369013178368))))) (.node 4 (.node 2 (.node 1 (.leaf (1706432*1152921504606846976+379932899278885)) (.leaf (189666048*1152921504606846976+54552576))) (.node 1 (.leaf (4849664*1152921504606846976+11269994184704)) (.leaf (832*1152921504606846976+28785987559620620)))) (.node 2 (.node 1 (.leaf (2368*1152921504606846976+2814378021)) (.leaf (104375623*1152921504606846976+504614736947103781))) (.node 1 (.leaf (46926722*1152921504606846976+72339393418981376)) (.leaf (6029354*1152921504606846976+288231009374175248)))))))
private def tags7a2 : BT Nat := (.node 16 (.node 8 (.node 4 (.node 2 (.node 1 (.leaf (6029312*1152921504606846976+228810283321344)) (.leaf 923765800949538816)) (.node 1 (.leaf (2622231*1152921504606846976+73218790178947072)) (.leaf 432345564506735418))) (.node 2 (.node 1 (.leaf (4720960*1152921504606846976+20653226417088512)) (.leaf (832*1152921504606846976+469605814269640704))) (.node 1 (.leaf (1706825*1152921504606846976+936977816140931072)) (.leaf (6030082*1152921504606846976+72867229733490688))))) (.node 4 (.node 2 (.node 1 (.leaf (6033675*1152921504606846976+504403476197957678)) (.leaf (1573633*1152921504606846976+180953225655293404))) (.node 1 (.leaf (106692608*1152921504606846976+194081175109632)) (.leaf (6030144*1152921504606846976+432345672566466614)))) (.node 2 (.node 1 (.leaf (834*1152921504606846976+234934987915277)) (.leaf (1442625*1152921504606846976+180144096894087214))) (.node 1 (.leaf (20135681*1152921504606846976+181316064540382690)) (.leaf (4852032*1152921504606846976+651022829639695)))))) (.node 8 (.node 4 (.node 2 (.node 1 (.leaf (6685537*1152921504606846976+936959942882062384)) (.leaf (128977794*1152921504606846976+73028754918608909))) (.node 1 (.leaf (142870857*1152921504606846976+793619092023044161)) (.leaf (4849665*1152921504606846976+504631942638039053)))) (.node 2 (.node 1 (.leaf 468374464325771276) (.leaf (6132929*1152921504606846976+793449200439289856))) (.node 1 (.leaf (10166144*1152921504606846976+412097069759688750)) (.leaf (2946*1152921504606846976+433506751640335678))))) (.node 4 (.node 2 (.node 1 (.leaf (1573632*1152921504606846976+432345681919832064)) (.leaf (769*1152921504606846976+504403235767871500))) (.node 1 (.leaf (3521*1152921504606846976+505212914412578816)) (.leaf (12718209*1152921504606846976+505212965809629196)))) (.node 2 (.node 1 (.leaf (1704768*1152921504606846976+228698611610397)) (.leaf (1706926*1152921504606846976+36205285869641792))) (.node 1 (.leaf (1575233*1152921504606846976+828877878857936933)) (.leaf (1706352*1152921504606846976+685356495780472863)))))))
private def tags7a3 : BT Nat := (.node 16 (.node 8 (.node 4 (.node 2 (.node 1 (.leaf (1575844*1152921504606846976+1081093158936248332)) (.leaf (5768000*1152921504606846976+468603380386853653))) (.node 1 (.leaf (7209793*1152921504606846976+504403553452843084)) (.leaf (6029312*1152921504606846976+469183713524150284)))) (.node 2 (.node 1 (.leaf (1704704*1152921504606846976+229093710870534)) (.leaf (197135234*1152921504606846976+73412750864361496))) (.node 1 (.leaf (1*1152921504606846976+504403158502875149)) (.leaf (81134336*1152921504606846976+109473511424))))) (.node 4 (.node 2 (.node 1 (.leaf (1703936*1152921504606846976+468374472961912888)) (.leaf (6032258*1152921504606846976+801869432145052034))) (.node 1 (.leaf (4853184*1152921504606846976+369865454129530)) (.leaf (27525952*1152921504606846976+54527442)))) (.node 2 (.node 1 (.leaf (2097984*1152921504606846976+27704360318348850)) (.leaf (6069633*1152921504606846976+180373001483610125))) (.node 1 (.leaf (134755713*1152921504606846976+959917631741366592)) (.leaf (8653696*1152921504606846976+496979654238933047)))))) (.node 8 (.node 4 (.node 2 (.node 1 (.leaf (39*1152921504606846976+591836323061456909)) (.leaf (6031680*1152921504606846976+468374473070921741))) (.node 1 (.leaf (4850536*1152921504606846976+381257967855267853)) (.leaf (4850518*1152921504606846976+577621836636975116)))) (.node 2 (.node 1 (.leaf (1703937*1152921504606846976+673403558846005340)) (.leaf (132252673*1152921504606846976+180372786785550336))) (.node 1 (.leaf (6029312*1152921504606846976+960320379516928)) (.leaf (8519681*1152921504606846976+828662331536834615))))) (.node 4 (.node 2 (.node 1 (.leaf (57920*1152921504606846976+468374679355154445)) (.leaf (6032256*1152921504606846976+1161402106511373))) (.node 1 (.leaf (2885996*1152921504606846976+1080864022431033344)) (.leaf (106957696*1152921504606846976+468585785612855308)))) (.node 2 (.node 1 (.leaf (8651584*1152921504606846976+468585776771260471)) (.leaf (1576449*1152921504606846976+504636581303287821))) (.node 1 (.leaf 432996793093980206) (.leaf (8653697*1152921504606846976+121544413380964418)))))))
private def tags7a4 : BT Nat := (.node 16 (.node 8 (.node 4 (.node 2 (.node 1 (.leaf (799*1152921504606846976+792862628027424834)) (.leaf (6033024*1152921504606846976+468603162901137455))) (.node 1 (.leaf (2369*1152921504606846976+648518346341351483)) (.leaf (2949*1152921504606846976+548823428027645952)))) (.node 2 (.node 1 (.leaf (4849664*1152921504606846976+809352227192869)) (.leaf (2945*1152921504606846976+504403158320048140))) (.node 1 (.leaf (12672*1152921504606846976+809704416535468)) (.leaf (833*1152921504606846976+180144303077588992))))) (.node 4 (.node 2 (.node 1 (.leaf (6029312*1152921504606846976+1161556993769472)) (.leaf (1573634*1152921504606846976+72057697117237248))) (.node 1 (.leaf (10092544*1152921504606846976+18225900072020034)) (.leaf 18167162115981312))) (.node 2 (.node 1 (.leaf (4849665*1152921504606846976+505071790377234443)) (.leaf (1*1152921504606846976+324259173171150861))) (.node 1 (.leaf (8654528*1152921504606846976+1231679243030528)) (.leaf (6610624*1152921504606846976+809240738398220)))))) (.node 8 (.node 4 (.node 2 (.node 1 (.leaf (1*1152921504606846976+180151424791871488)) (.leaf (3200*1152921504606846976+9680906616832))) (.node 1 (.leaf (8659228*1152921504606846976+144343886494457869)) (.leaf 13176685063045120))) (.node 2 (.node 1 (.leaf (1704768*1152921504606846976+468585862616055808)) (.leaf (1575816*1152921504606846976+829929080819381083))) (.node 1 (.leaf (7734080*1152921504606846976+175921860444173)) (.leaf (1704820*1152921504606846976+72057594201640997))))) (.node 4 (.node 2 (.node 1 (.leaf (8520448*1152921504606846976+433154918698807342)) (.leaf (6060865*1152921504606846976+793284531393269826))) (.node 1 (.leaf (7340034*1152921504606846976+72289199439597589)) (.leaf (1*1152921504606846976+180144096973764621)))) (.node 2 (.node 1 (.leaf (191365889*1152921504606846976+181306701709500416)) (.leaf (5113280*1152921504606846976+968884224))) (.node 1 (.leaf (1706880*1152921504606846976+449836466546282509)) (.leaf (7209793*1152921504606846976+504403269985112114)))))))
private def tags7a5 : BT Nat := (.node 16 (.node 8 (.node 4 (.node 2 (.node 1 (.leaf (6032256*1152921504606846976+469183704883789834)) (.leaf (2232449*1152921504606846976+505564354406541358))) (.node 1 (.leaf (1725377*1152921504606846976+145276667546406925)) (.leaf (113119296*1152921504606846976+163577856)))) (.node 2 (.node 1 (.leaf (2944*1152921504606846976+1059806064030916654)) (.leaf (4908098*1152921504606846976+72057594037927964))) (.node 1 (.leaf (161483905*1152921504606846976+504614367631769600)) (.leaf (640*1152921504606846976+432574374315294757))))) (.node 4 (.node 2 (.node 1 (.leaf (1*1152921504606846976+505212716806307840)) (.leaf (5114753*1152921504606846976+181305464510819809))) (.node 1 (.leaf (768*1152921504606846976+395459954206)) (.leaf (705*1152921504606846976+505652598662110109)))) (.node 2 (.node 1 (.leaf (1575808*1152921504606846976+468593447578767416)) (.leaf (1706304*1152921504606846976+433154916609974318))) (.node 1 (.leaf (202113024*1152921504606846976+211214915432461)) (.leaf (1574272*1152921504606846976+433489056370786304)))))) (.node 8 (.node 4 (.node 2 (.node 1 (.leaf (105382721*1152921504606846976+829471572149430272)) (.leaf (2944*1152921504606846976+469183704988727342))) (.node 1 (.leaf (3295392*1152921504606846976+360974529301839885)) (.leaf (168787776*1152921504606846976+229016246292885)))) (.node 2 (.node 1 (.leaf (6029312*1152921504606846976+469538042596651054)) (.leaf (1577793*1152921504606846976+207130398541479982))) (.node 1 (.leaf (5190273*1152921504606846976+828675117327422604)) (.leaf (8650753*1152921504606846976+829471572187152429))))) (.node 4 (.node 2 (.node 1 (.leaf (99905*1152921504606846976+504403270092040205)) (.leaf (1313664*1152921504606846976+318058342439))) (.node 1 (.leaf (6029360*1152921504606846976+1009017566737297761)) (.leaf 650910933975086))) (.node 2 (.node 1 (.leaf (1706881*1152921504606846976+508537717122951168)) (.leaf (107613632*1152921504606846976+1117544829845344302))) (.node 1 (.leaf (4224*1152921504606846976+563345174417408)) (.leaf (167642136*1152921504606846976+73042902485397550)))))))
private def tags7a6 : BT Nat := (.node 16 (.node 8 (.node 4 (.node 2 (.node 1 (.leaf (75008*1152921504606846976+651228712040460)) (.leaf (2*1152921504606846976+87204466222170114))) (.node 1 (.leaf (6065570*1152921504606846976+864691446282850342)) (.leaf (1703936*1152921504606846976+468374361523380224)))) (.node 2 (.node 1 (.leaf (6029313*1152921504606846976+504403158267875374)) (.leaf (7208961*1152921504606846976+180148915771877376))) (.node 1 (.leaf 318058369070) (.leaf (6117696*1152921504606846976+103079215150))))) (.node 4 (.node 2 (.node 1 (.leaf 813140388347929) (.leaf (6557207*1152921504606846976+792647604923033624))) (.node 1 (.leaf (1704066*1152921504606846976+72708822984032302)) (.leaf (6032515*1152921504606846976+541593305901721600)))) (.node 2 (.node 1 (.leaf (168821376*1152921504606846976+469034798422257718)) (.leaf (1708161*1152921504606846976+26523673657606144))) (.node 1 (.leaf (152870720*1152921504606846976+432557139465474060)) (.leaf (1575232*1152921504606846976+9328668966967)))))) (.node 8 (.node 4 (.node 2 (.node 1 (.leaf 318058266624) (.leaf 395329929216)) (.node 1 (.leaf (7424526*1152921504606846976+756605132591867917)) (.leaf (1311553*1152921504606846976+504403158458434316)))) (.node 2 (.node 1 (.leaf (9177902*1152921504606846976+900948727206772801)) (.leaf (20712320*1152921504606846976+809730184357901))) (.node 1 (.leaf (804*1152921504606846976+577699412436920345)) (.leaf (1714240*1152921504606846976+809807544057915))))) (.node 4 (.node 2 (.node 1 (.leaf (72641600*1152921504606846976+577269996153995264)) (.leaf (4853184*1152921504606846976+468374928358375501))) (.node 1 (.leaf (7211328*1152921504606846976+432556670615290676)) (.leaf (2944*1152921504606846976+111723810816)))) (.node 2 (.node 1 (.leaf (1703936*1152921504606846976+211424332742693)) (.leaf (1704704*1152921504606846976+480935396830609485))) (.node 1 (.leaf (6032256*1152921504606846976+950081125638144)) (.leaf (6040448*1152921504606846976+233532190359598)))))))
private def tags7a7 : BT Nat := (.node 16 (.node 8 (.node 4 (.node 2 (.node 1 (.leaf (13634434*1152921504606846976+72057989405630530)) (.leaf (1704704*1152921504606846976+809240788805986))) (.node 1 (.leaf 490945539718774784) (.leaf (6685505*1152921504606846976+504403255049193488)))) (.node 2 (.node 1 (.leaf (6032833*1152921504606846976+864691592311736332)) (.leaf (1575827*1152921504606846976+216982340500484096))) (.node 1 (.leaf (191105346*1152921504606846976+72057989175021836)) (.leaf (1597312*1152921504606846976+23731858974011405))))) (.node 4 (.node 2 (.node 1 (.leaf (2368*1152921504606846976+469183708943902732)) (.leaf (832*1152921504606846976+155283520))) (.node 1 (.leaf (4850496*1152921504606846976+395329929715)) (.leaf (2944*1152921504606846976+756616746358839296)))) (.node 2 (.node 1 (.leaf (4849664*1152921504606846976+432345564282187776)) (.leaf (4224*1152921504606846976+211106232533004))) (.node 1 (.leaf 898739279495168) (.leaf (769*1152921504606846976+180355203151691776)))))) (.node 8 (.node 4 (.node 2 (.node 1 (.leaf (3713920*1152921504606846976+1365490555496448)) (.leaf (112071208*1152921504606846976+72057705862361100))) (.node 1 (.leaf (6030145*1152921504606846976+648518449476997133)) (.leaf (6086081*1152921504606846976+504632174566255982)))) (.node 2 (.node 1 (.leaf (6030195*1152921504606846976+1116906924206551040)) (.leaf (6131968*1152921504606846976+1478733835))) (.node 1 (.leaf (7082113*1152921504606846976+181024075590641725)) (.leaf (1573696*1152921504606846976+1080864228396759082))))) (.node 4 (.node 2 (.node 1 (.leaf (6030087*1152921504606846976+216383889856290862)) (.leaf (89001408*1152921504606846976+444638648135081997))) (.node 1 (.leaf (6033472*1152921504606846976+469025383849752155)) (.leaf (6030145*1152921504606846976+504632329185103927)))) (.node 2 (.node 1 (.leaf (6033089*1152921504606846976+199478364550516782)) (.leaf (4852034*1152921504606846976+36838510073817101))) (.node 1 (.leaf (7736193*1152921504606846976+180808320095905805)) (.leaf (3200*1152921504606846976+469535763508307980)))))))
private def tags7a8 : BT Nat := (.node 16 (.node 8 (.node 4 (.node 2 (.node 1 (.leaf (3146560*1152921504606846976+1733206)) (.leaf (140247809*1152921504606846976+504614367707267072))) (.node 1 (.leaf (6030144*1152921504606846976+216185778684915990)) (.leaf (1538816*1152921504606846976+493777873033963532)))) (.node 2 (.node 1 (.leaf (1444736*1152921504606846976+469025375440097334)) (.leaf (100097836*1152921504606846976+576637232578814018))) (.node 1 (.leaf (6056557*1152921504606846976+651228904296513)) (.leaf (1573696*1152921504606846976+433489452238338981))))) (.node 4 (.node 2 (.node 1 (.leaf (31328576*1152921504606846976+469535557244971054)) (.leaf (210039710*1152921504606846976+1045723643583213593))) (.node 1 (.leaf (4852032*1152921504606846976+469183997214289933)) (.leaf (6033537*1152921504606846976+504600162899877934)))) (.node 2 (.node 1 (.leaf (1706880*1152921504606846976+432996586973323276)) (.leaf (1704960*1152921504606846976+901248008937632642))) (.node 1 (.leaf (93851136*1152921504606846976+441265232099282990)) (.leaf (6033545*1152921504606846976+1025378473767747596)))))) (.node 8 (.node 4 (.node 2 (.node 1 (.leaf (126652546*1152921504606846976+72286299062560822)) (.leaf (3276801*1152921504606846976+505564242544521229))) (.node 1 (.leaf (6640064*1152921504606846976+809549795739723)) (.leaf (6557824*1152921504606846976+469183919632154679)))) (.node 2 (.node 1 (.leaf (4194432*1152921504606846976+383483571303688959)) (.leaf (3279782*1152921504606846976+311135876015044621))) (.node 1 (.leaf (1793345*1152921504606846976+519268555666059277)) (.leaf (7734016*1152921504606846976+901740272457707533))))) (.node 4 (.node 2 (.node 1 (.leaf (1703937*1152921504606846976+505212398823614535)) (.leaf (116133889*1152921504606846976+649328016396148790))) (.node 1 (.leaf (84811393*1152921504606846976+504403160404590638)) (.leaf (68290368*1152921504606846976+432345564227594240)))) (.node 2 (.node 1 (.leaf (9089*1152921504606846976+532656209056200728)) (.leaf (2304*1152921504606846976+229016439190633))) (.node 1 (.leaf (6029314*1152921504606846976+36838501433569326)) (.leaf (16*1152921504606846976+649187176055046144)))))))
private def tags7a9 : BT Nat := (.node 16 (.node 8 (.node 4 (.node 2 (.node 1 (.leaf 211578913929253) (.leaf 11138729340965)) (.node 1 (.leaf (4852033*1152921504606846976+181292450759862284)) (.leaf (4853900*1152921504606846976+397126007921862702)))) (.node 2 (.node 1 (.leaf (4105*1152921504606846976+720804750697787438)) (.leaf (6030081*1152921504606846976+504403269937416668))) (.node 1 (.leaf (6029313*1152921504606846976+505564242737391616)) (.leaf (10092545*1152921504606846976+180143987330383872))))) (.node 4 (.node 2 (.node 1 (.leaf (2945*1152921504606846976+649327698568622080)) (.leaf (7209729*1152921504606846976+180802652739756063))) (.node 1 (.leaf (3456*1152921504606846976+472446435341)) (.leaf (1703957*1152921504606846976+1081686714633683021)))) (.node 2 (.node 1 (.leaf (8871744*1152921504606846976+468386876936538148)) (.leaf (832*1152921504606846976+72057594105131045))) (.node 1 (.leaf (6029312*1152921504606846976+14214598123175936)) (.leaf (2368*1152921504606846976+80)))))) (.node 8 (.node 4 (.node 2 (.node 1 (.leaf (6033537*1152921504606846976+864700637563154445)) (.leaf (1573632*1152921504606846976+468374466600383466))) (.node 1 (.leaf (186777600*1152921504606846976+242992296230912)) (.leaf (6029312*1152921504606846976+276850734)))) (.node 2 (.node 1 (.leaf (4718592*1152921504606846976+50436108)) (.leaf (10048*1152921504606846976+472677089280))) (.node 1 (.leaf (4850432*1152921504606846976+432345679327657984)) (.leaf (6029312*1152921504606846976+468374361403215884))))) (.node 4 (.node 2 (.node 1 (.leaf (2371*1152921504606846976+252210864852041782)) (.leaf (204342117*1152921504606846976+1009351786119907340))) (.node 1 (.leaf (4719424*1152921504606846976+468603454957289509)) (.leaf (6030187*1152921504606846976+36040934598425985)))) (.node 2 (.node 1 (.leaf 449199196340224047) (.leaf (6553600*1152921504606846976+1277965))) (.node 1 (.leaf (1706880*1152921504606846976+361238257473710080)) (.leaf 472640710722))))))
private def tags7a10 : BT Nat := (.node 16 (.node 8 (.node 4 (.node 2 (.node 1 (.leaf (8556160*1152921504606846976+908408028603088896)) (.leaf 20002431228182541)) (.node 1 (.leaf (1572864*1152921504606846976+468378046328547328)) (.leaf (1572878*1152921504606846976+620195141612732416)))) (.node 2 (.node 1 (.leaf (172232832*1152921504606846976+433165078502572032)) (.leaf (6029312*1152921504606846976+468374928412901422))) (.node 1 (.leaf (3276800*1152921504606846976+211106287153198)) (.leaf (6030144*1152921504606846976+6052270399647757))))) (.node 4 (.node 2 (.node 1 (.leaf (197001984*1152921504606846976+477992460182730752)) (.leaf (3586*1152921504606846976+216172885465705369))) (.node 1 (.leaf (1703937*1152921504606846976+504403158492212318)) (.leaf (1704769*1152921504606846976+504403313039507469)))) (.node 2 (.node 1 (.leaf (1708457*1152921504606846976+720576258261479437)) (.leaf (128255104*1152921504606846976+468585467479064589))) (.node 1 (.leaf (21626880*1152921504606846976+432358749778280461)) (.leaf (1706881*1152921504606846976+504614376167255156)))))) (.node 8 (.node 4 (.node 2 (.node 1 (.leaf (4850496*1152921504606846976+433154809525174285)) (.leaf (216009044*1152921504606846976+973006217930604590))) (.node 1 (.leaf (6030016*1152921504606846976+469191719347402818)) (.leaf (1573633*1152921504606846976+180965724064953369)))) (.node 2 (.node 1 (.leaf (20387*1152921504606846976+937910202066316564)) (.leaf (119800449*1152921504606846976+211501419880461))) (.node 1 (.leaf (2946*1152921504606846976+656597474946137)) (.leaf (1576129*1152921504606846976+180953225706445136))))) (.node 4 (.node 2 (.node 1 (.leaf (1704706*1152921504606846976+54923122708672594)) (.leaf (1573505*1152921504606846976+504614659690291212))) (.node 1 (.leaf (1710721*1152921504606846976+187374774140366848)) (.leaf (1706881*1152921504606846976+973006613118021669)))) (.node 2 (.node 1 (.leaf (39060333*1152921504606846976+324910479258495022)) (.leaf (7209007*1152921504606846976+792862232835809326))) (.node 1 (.leaf (1*1152921504606846976+519039973196902400)) (.leaf (105536*1152921504606846976+469025272324726821)))))))
private def tags7a11 : BT Nat := (.node 16 (.node 8 (.node 4 (.node 2 (.node 1 (.leaf (167006762*1152921504606846976+144344453430116389)) (.leaf (4417*1152921504606846976+562146528442030839))) (.node 1 (.leaf (1704768*1152921504606846976+433471859325991412)) (.leaf (8650754*1152921504606846976+36204719035052078)))) (.node 2 (.node 1 (.leaf (58458113*1152921504606846976+505212496819369984)) (.leaf (1703938*1152921504606846976+456042238829395981))) (.node 1 (.leaf (1575240*1152921504606846976+468814483918186542)) (.leaf (2944*1152921504606846976+468603394786240524))))) (.node 4 (.node 2 (.node 1 (.leaf (2944*1152921504606846976+317882106453)) (.leaf (8650754*1152921504606846976+72057599884922880))) (.node 1 (.leaf (7341376*1152921504606846976+432345882055147520)) (.leaf (131072769*1152921504606846976+181111666996439053)))) (.node 2 (.node 1 (.leaf (8651548*1152921504606846976+936749195094749250)) (.leaf (1575232*1152921504606846976+433154955587644134))) (.node 1 (.leaf (3200*1152921504606846976+664122253378007)) (.leaf (170917888*1152921504606846976+650910886133806)))))) (.node 8 (.node 4 (.node 2 (.node 1 (.leaf (2368*1152921504606846976+1161187358146560)) (.leaf (29623151*1152921504606846976+360287970344904750))) (.node 1 (.leaf 468374472915681280) (.leaf (1310720*1152921504606846976+432586546307158016)))) (.node 2 (.node 1 (.leaf (4849708*1152921504606846976+288242453755031552)) (.leaf (832*1152921504606846976+12833573875724))) (.node 1 (.leaf (1573650*1152921504606846976+1081004965884930085)) (.leaf (6133632*1152921504606846976+474954405813252133))))) (.node 4 (.node 2 (.node 1 (.leaf (1722240*1152921504606846976+1020346983540749)) (.leaf (8654912*1152921504606846976+469377438283988992))) (.node 1 (.leaf (1971040*1152921504606846976+1116892819420610561)) (.leaf (165284787*1152921504606846976+529067798236852224)))) (.node 2 (.node 1 (.leaf (2368*1152921504606846976+686095448746021)) (.leaf (2368*1152921504606846976+433331293632096295))) (.node 1 (.leaf (4859264*1152921504606846976+432522050893012992)) (.leaf (1572864*1152921504606846976+468374670639390720)))))))
private def tags7a12 : BT Nat := (.node 16 (.node 8 (.node 4 (.node 2 (.node 1 (.leaf (2498*1152921504606846976+62294326197166080)) (.leaf (1703936*1152921504606846976+193001518))) (.node 1 (.leaf (4225*1152921504606846976+505212399016570926)) (.leaf (1024*1152921504606846976+433168672261957632)))) (.node 2 (.node 1 (.leaf (8653696*1152921504606846976+7241382064128)) (.leaf (165901568*1152921504606846976+562950009704458))) (.node 1 (.leaf (15076800*1152921504606846976+468603386137243685)) (.leaf (9347713*1152921504606846976+202345985364477964))))) (.node 4 (.node 2 (.node 1 (.leaf (2100100*1152921504606846976+361255858306250145)) (.leaf (1806993*1152921504606846976+612489729727815690))) (.node 1 (.leaf (1780352*1152921504606846976+4820525369000001)) (.leaf (2992*1152921504606846976+577125029179824141)))) (.node 2 (.node 1 (.leaf (8726144*1152921504606846976+468611967427307557)) (.leaf (139068161*1152921504606846976+865658810549692428))) (.node 1 (.leaf (528257*1152921504606846976+505353531499240065)) (.leaf (6029952*1152921504606846976+468603171334352962)))))) (.node 8 (.node 4 (.node 2 (.node 1 (.leaf (20185088*1152921504606846976+468814566789244974)) (.leaf (6029313*1152921504606846976+180381685815206282))) (.node 1 (.leaf (7082161*1152921504606846976+360516674939681674)) (.leaf (785*1152921504606846976+973006696391663688)))) (.node 2 (.node 1 (.leaf (1678977*1152921504606846976+504403158827532325)) (.leaf (2369*1152921504606846976+504403497685379118))) (.node 1 (.leaf (66060288*1152921504606846976+767838868606025741)) (.leaf (9309056*1152921504606846976+469183705038979072))))) (.node 4 (.node 2 (.node 1 (.leaf (23855873*1152921504606846976+504632062938998830)) (.leaf (6057645*1152921504606846976+108720109479112714))) (.node 1 (.leaf (6029313*1152921504606846976+504614367770208268)) (.leaf (4132225*1152921504606846976+361097322572087342)))) (.node 2 (.node 1 (.leaf (1576448*1152921504606846976+229016518881293)) (.leaf (7212353*1152921504606846976+180144096763969591))) (.node 1 (.leaf 106631817262) (.leaf (50561*1152921504606846976+793178892184584217)))))))
private def tags7a13 : BT Nat := (.node 16 (.node 8 (.node 4 (.node 2 (.node 1 (.leaf (1799699*1152921504606846976+504631968508411941)) (.leaf 469183705592722250)) (.node 1 (.leaf (80384*1152921504606846976+17257934509572096)) (.leaf (1572864*1152921504606846976+5335154688)))) (.node 2 (.node 1 (.leaf (6030081*1152921504606846976+829313242387017728)) (.leaf (1707457*1152921504606846976+721226954398134285))) (.node 1 (.leaf (4850496*1152921504606846976+469183713666662995)) (.leaf (1311553*1152921504606846976+505054464336537600))))) (.node 4 (.node 2 (.node 1 (.leaf (1703957*1152921504606846976+37189984532324352)) (.leaf (1707136*1152921504606846976+432345675896717349))) (.node 1 (.leaf (2368*1152921504606846976+468374364077686797)) (.leaf (20448064*1152921504606846976+433506968923652142)))) (.node 2 (.node 1 (.leaf (6030145*1152921504606846976+504632251871416341)) (.leaf (210766720*1152921504606846976+493021587541354542))) (.node 1 (.leaf (6032256*1152921504606846976+489789486979350541)) (.leaf (2945*1152921504606846976+504403162745036855)))))) (.node 8 (.node 4 (.node 2 (.node 1 (.leaf 111862087680) (.leaf (1*1152921504606846976+828662769522835456))) (.node 1 (.leaf (6122816*1152921504606846976+0)) (.leaf (6032306*1152921504606846976+540432279206364544)))) (.node 2 (.node 1 (.leaf (3585*1152921504606846976+505054206588092416)) (.leaf (1786560*1152921504606846976+445750913268914188))) (.node 1 (.leaf (1704576*1152921504606846976+472632065683171699)) (.leaf (5507393*1152921504606846976+877111609829386265))))) (.node 4 (.node 2 (.node 1 (.leaf (100142529*1152921504606846976+182150156003190821)) (.leaf (186263938*1152921504606846976+176085225494574))) (.node 1 (.leaf (7343653*1152921504606846976+216543120018399269)) (.leaf (6131584*1152921504606846976+469271960510117943)))) (.node 2 (.node 1 (.leaf (6077057*1152921504606846976+504403476286107661)) (.leaf (6030094*1152921504606846976+72497965627554477))) (.node 1 (.leaf (4852608*1152921504606846976+809352499849253)) (.leaf (5112576*1152921504606846976+432356920121192460)))))))
private def tags7a14 : BT Nat := (.node 16 (.node 8 (.node 4 (.node 2 (.node 1 (.leaf (41041536*1152921504606846976+468585570558306317)) (.leaf (790*1152921504606846976+649169652412345130))) (.node 1 (.leaf (1572865*1152921504606846976+180373001617827886)) (.leaf (6032832*1152921504606846976+469535548797641490)))) (.node 2 (.node 1 (.leaf (18356608*1152921504606846976+540652261387298841)) (.leaf (3585*1152921504606846976+809240558886942))) (.node 1 (.leaf (2944*1152921504606846976+122311)) (.leaf (6032257*1152921504606846976+530122940184855073))))) (.node 4 (.node 2 (.node 1 (.leaf (1706332*1152921504606846976+1080864228627185710)) (.leaf (2989*1152921504606846976+864884642749218862))) (.node 1 (.leaf (3584*1152921504606846976+21286545115754496)) (.leaf (6555969*1152921504606846976+880004594536460)))) (.node 2 (.node 1 (.leaf (109316416*1152921504606846976+985166656540727)) (.leaf (2944*1152921504606846976+51766194176))) (.node 1 (.leaf (4853888*1152921504606846976+111824338944)) (.leaf (1727936*1152921504606846976+111826882606)))))) (.node 8 (.node 4 (.node 2 (.node 1 (.leaf (8913730*1152921504606846976+72866834650591244)) (.leaf (6030145*1152921504606846976+360529966053484638))) (.node 1 (.leaf (98753*1152921504606846976+180144380424749102)) (.leaf (6032897*1152921504606846976+180953543673380864)))) (.node 2 (.node 1 (.leaf (63049153*1152921504606846976+505383407470469157)) (.leaf (4911681*1152921504606846976+504614698835034124))) (.node 1 (.leaf (8389376*1152921504606846976+468374833693175874)) (.leaf (1442560*1152921504606846976+360463892050188344))))) (.node 4 (.node 2 (.node 1 (.leaf (8522624*1152921504606846976+468550601148493149)) (.leaf (4850304*1152921504606846976+897313157414967))) (.node 1 (.leaf (1703937*1152921504606846976+180148434873876528)) (.leaf (4161*1152921504606846976+180179487296481280)))) (.node 2 (.node 1 (.leaf (1706880*1152921504606846976+967570425407538)) (.leaf (2*1152921504606846976+72708504921571328))) (.node 1 (.leaf 967687492626469) (.leaf (6029312*1152921504606846976+432345667462084645)))))))
private def tags7a15 : BT Nat := (.node 16 (.node 8 (.node 4 (.node 2 (.node 1 (.leaf (832*1152921504606846976+432345680648863790)) (.leaf (262144*1152921504606846976+88080384))) (.node 1 (.leaf (1573569*1152921504606846976+612489549602525221)) (.leaf 228810154971462))) (.node 2 (.node 1 (.leaf (6031680*1152921504606846976+469025830526335032)) (.leaf (19268417*1152921504606846976+180953225929799133))) (.node 1 (.leaf (4849665*1152921504606846976+180373233319637168)) (.leaf (1575809*1152921504606846976+205283692011085879))))) (.node 4 (.node 2 (.node 1 (.leaf (4849664*1152921504606846976+374246505209902)) (.leaf (7210048*1152921504606846976+281793915781120))) (.node 1 (.leaf (1708160*1152921504606846976+433515341713346606)) (.leaf (6554434*1152921504606846976+72057989175115832)))) (.node 2 (.node 1 (.leaf (1704818*1152921504606846976+865500875974584332)) (.leaf (1441792*1152921504606846976+468603265905752076))) (.node 1 (.leaf 809240788824064) (.leaf (4852609*1152921504606846976+648518458243911726)))))) (.node 8 (.node 4 (.node 2 (.node 1 (.leaf (1*1152921504606846976+528434170301607936)) (.leaf (2993*1152921504606846976+109054073193365504))) (.node 1 (.leaf (4849665*1152921504606846976+505476393493622835)) (.leaf (1721409*1152921504606846976+937540482727176192)))) (.node 2 (.node 1 (.leaf (4097*1152921504606846976+181287872324792320)) (.leaf (2944*1152921504606846976+897201488266217))) (.node 1 (.leaf (6554433*1152921504606846976+504631856814231598)) (.leaf (1706304*1152921504606846976+967673466941440))))) (.node 4 (.node 2 (.node 1 (.leaf (6043457*1152921504606846976+829471572204007470)) (.leaf (1706304*1152921504606846976+469025409699165500))) (.node 1 (.leaf (2368*1152921504606846976+468586034469273666)) (.leaf 39))) (.node 2 (.node 1 (.leaf 449779815734599693) (.leaf (7211328*1152921504606846976+468586034572380160))) (.node 1 (.leaf (6583873*1152921504606846976+829823630516746277)) (.leaf (8654977*1152921504606846976+55767625090822274)))))))
private def tags7a16 : BT Nat := (.node 16 (.node 8 (.node 4 (.node 2 (.node 1 (.leaf (191236417*1152921504606846976+360464450450358272)) (.leaf (2944*1152921504606846976+23962813672269870))) (.node 1 (.leaf (1573697*1152921504606846976+864920222167863308)) (.leaf (7733248*1152921504606846976+436163068792207397)))) (.node 2 (.node 1 (.leaf (4850496*1152921504606846976+469517956418709504)) (.leaf (6032256*1152921504606846976+1135434734239756))) (.node 1 (.leaf (4849701*1152921504606846976+648729564511473664)) (.leaf (51*1152921504606846976+432539181353272544))))) (.node 4 (.node 2 (.node 1 (.leaf (4158657*1152921504606846976+504403158265522189)) (.leaf (262146*1152921504606846976+360287970189733888))) (.node 1 (.leaf (768*1152921504606846976+9308439826163712)) (.leaf (6032256*1152921504606846976+468374363805116420)))) (.node 2 (.node 1 (.leaf (180*1152921504606846976+145153127052552204)) (.leaf (1704400*1152921504606846976+361255652091260088))) (.node 1 (.leaf (51*1152921504606846976+1045644354384848909)) (.leaf (2621440*1152921504606846976+103079239731)))))) (.node 8 (.node 4 (.node 2 (.node 1 (.leaf (8652288*1152921504606846976+429547088722)) (.leaf (39*1152921504606846976+793284926387519501))) (.node 1 (.leaf (10223616*1152921504606846976+5700340724887598)) (.leaf (6116224*1152921504606846976+490294331172210754)))) (.node 2 (.node 1 (.leaf (4850497*1152921504606846976+865658836227289143)) (.leaf (6032513*1152921504606846976+505212871269941248))) (.node 1 (.leaf (6076288*1152921504606846976+281947477665804)) (.leaf (8391552*1152921504606846976+563061817192448))))) (.node 4 (.node 2 (.node 1 (.leaf (1576384*1152921504606846976+50407437)) (.leaf (154160267*1152921504606846976+649679825799311372))) (.node 1 (.leaf (1*1152921504606846976+792633646279319589)) (.leaf (1704704*1152921504606846976+111826755597)))) (.node 2 (.node 1 (.leaf (6030145*1152921504606846976+504403261395118080)) (.leaf (8392202*1152921504606846976+76526120987658240))) (.node 1 (.leaf (4609*1152921504606846976+504614737137369088)) (.leaf 468603712776962048))))))
private def tags7a17 : BT Nat := (.node 16 (.node 8 (.node 4 (.node 2 (.node 1 (.leaf (88351424*1152921504606846976+756604737499041865)) (.leaf (6554432*1152921504606846976+395329956506))) (.node 1 (.leaf (6036352*1152921504606846976+469183704938342413)) (.leaf (1*1152921504606846976+649327674736644173)))) (.node 2 (.node 1 (.leaf (6033568*1152921504606846976+612489549322387496)) (.leaf (214564864*1152921504606846976+229360036479031))) (.node 1 (.leaf (5509953*1152921504606846976+792875847932471342)) (.leaf (200803072*1152921504606846976+215469969664037))))) (.node 4 (.node 2 (.node 1 (.leaf (1704769*1152921504606846976+829612627364676262)) (.leaf (4853185*1152921504606846976+523649405092418485))) (.node 1 (.leaf (1708077*1152921504606846976+289391924341770240)) (.leaf (2944*1152921504606846976+135168)))) (.node 2 (.node 1 (.leaf 228698469004094) (.leaf (4850432*1152921504606846976+213037111))) (.node 1 (.leaf (4852608*1152921504606846976+432556773595760695)) (.leaf (6029440*1152921504606846976+396317162345619502)))))) (.node 8 (.node 4 (.node 2 (.node 1 (.leaf (60031004*1152921504606846976+540431955334791168)) (.leaf (2944*1152921504606846976+288230376151846971))) (.node 1 (.leaf (7340032*1152921504606846976+360288365326725120)) (.leaf (31*1152921504606846976+396317317065080832)))) (.node 2 (.node 1 (.leaf (2368*1152921504606846976+444836016319103306)) (.leaf (181486490*1152921504606846976+216401480725393454))) (.node 1 (.leaf (6161159*1152921504606846976+792854931450196014)) (.leaf (1704704*1152921504606846976+361405466377801740))))) (.node 4 (.node 2 (.node 1 (.leaf (164105665*1152921504606846976+252852601879937037)) (.leaf (1703946*1152921504606846976+720576043483660334))) (.node 1 (.leaf (146146112*1152921504606846976+192937984)) (.leaf (31*1152921504606846976+1116892707587907621)))) (.node 2 (.node 1 (.leaf (98569344*1152921504606846976+21111396347414061)) (.leaf (3072*1152921504606846976+506856472613))) (.node 1 (.leaf (19*1152921504606846976+936748729254281216)) (.leaf (4897921*1152921504606846976+505212828475570188)))))))
private def tags7a18 : BT Nat := (.node 16 (.node 8 (.node 4 (.node 2 (.node 1 (.leaf (1706304*1152921504606846976+11014942001987597)) (.leaf (47453633*1152921504606846976+505089648708575297))) (.node 1 (.leaf (6029324*1152921504606846976+217158305582153765)) (.leaf (4852034*1152921504606846976+72058066484330496)))) (.node 2 (.node 1 (.leaf (12848001*1152921504606846976+505769533546676270)) (.leaf (833*1152921504606846976+504403158320021504))) (.node 1 (.leaf 468386215410929677) (.leaf (4983104*1152921504606846976+468374472915793976))))) (.node 4 (.node 2 (.node 1 (.leaf (1796865*1152921504606846976+397126110950852654)) (.leaf (101712704*1152921504606846976+809240558043173))) (.node 1 (.leaf (6029350*1152921504606846976+865353412413470784)) (.leaf (100037*1152921504606846976+72937757313185309)))) (.node 2 (.node 1 (.leaf (8522048*1152921504606846976+1161084346060800)) (.leaf (29887360*1152921504606846976+659956084770418))) (.node 1 (.leaf (59248768*1152921504606846976+229093610188800)) (.leaf (1*1152921504606846976+1354598379947499)))))) (.node 8 (.node 4 (.node 2 (.node 1 (.leaf (768*1152921504606846976+37)) (.leaf (8651778*1152921504606846976+72866937725544476))) (.node 1 (.leaf (182979456*1152921504606846976+440895483951562764)) (.leaf (1704768*1152921504606846976+383439750935179277)))) (.node 2 (.node 1 (.leaf (2944*1152921504606846976+1145743892893759501)) (.leaf (2944*1152921504606846976+317882183113))) (.node 1 (.leaf (6032897*1152921504606846976+180144096764045312)) (.leaf (797*1152921504606846976+648518458065054574))))) (.node 4 (.node 2 (.node 1 (.leaf (107452353*1152921504606846976+504440627612300730)) (.leaf (833*1152921504606846976+504403716611244078))) (.node 1 (.leaf (2369*1152921504606846976+504403596398297138)) (.leaf (7342976*1152921504606846976+54526018)))) (.node 2 (.node 1 (.leaf (61080256*1152921504606846976+432345564227592192)) (.leaf (205786048*1152921504606846976+468374472918298661))) (.node 1 (.leaf (1345*1152921504606846976+505054072903084032)) (.leaf 650910925588086))))))
private def tags7a19 : BT Nat := (.node 2 (.node 1 (.leaf (4224*1152921504606846976+433031659483299852)) (.leaf (1706893*1152921504606846976+252852607733727232))) (.node 1 (.leaf (2368*1152921504606846976+468374756383550342)) (.node 1 (.leaf (130682944*1152921504606846976+820006199889957)) (.leaf (106368*1152921504606846976+26637)))))
private def tags7 : BT Nat := (.node 320 (.node 160 (.node 64 (.node 32 tags7a0 tags7a1) (.node 32 tags7a2 (.node 32 tags7a3 tags7a4))) (.node 64 (.node 32 tags7a5 tags7a6) (.node 32 tags7a7 (.node 32 tags7a8 tags7a9)))) (.node 160 (.node 64 (.node 32 tags7a10 tags7a11) (.node 32 tags7a12 (.node 32 tags7a13 tags7a14))) (.node 64 (.node 32 tags7a15 tags7a16) (.node 32 tags7a17 (.node 32 tags7a18 tags7a19)))))
private def bad7a0 : BT Nat := (.node 5 (.node 2 (.node 1 (.leaf ((13765376633155*1152921504606846976+86308608254002688)*1152921504606846976+325103744532386483)) (.leaf ((15198017458307*1152921504606846976+511723400667696424)*1152921504606846976+470226154012381376))) (.node 1 (.leaf ((24024984759877*1152921504606846976+528894475772221896)*1152921504606846976+642576890883881009)) (.node 1 (.leaf ((59209505754699*1152921504606846976+511727798716222497)*1152921504606846976+434043593322314553)) (.leaf ((71820880022736*1152921504606846976+371098412575117826)*1152921504606846976+10358500257956147))))) (.node 2 (.node 1 (.leaf ((83615000060048*1152921504606846976+597404534385529498)*1152921504606846976+65663965199870547)) (.leaf ((85566795190419*1152921504606846976+511732165928373266)*1152921504606846976+443060512445006226))) (.node 1 (.leaf ((106416455435608*1152921504606846976+217487901458456195)*1152921504606846976+13230729606072708)) (.node 1 (.leaf ((110862553972889*1152921504606846976+166857812304010899)*1152921504606846976+30563689013451045)) (.leaf ((29*1152921504606846976+576722470554984115)*1152921504606846976+373598217634096082))))))
private def bad7 : BT Nat := bad7a0
private def rows7b0 : BT (List Nat) := (.node 1 (.leaf [s7,s16,s27,s59,s74,s85,s139]) (.node 1 (.leaf [s7,s16,s27,s34,s74,s114,s139]) (.leaf [s7,s16,s27,s34,s47,s92,s139])))
private def rows7b1 : BT (List Nat) := (.node 1 (.leaf [s7,s16,s59,s74,s85,s129,s150]) (.node 1 (.leaf [s7,s32,s59,s74,s85,s129,s131]) (.leaf [s7,s16,s59,s85,s103,s129,s131])))
private def rows7b2 : BT (List Nat) := (.node 1 (.leaf [s7,s16,s34,s74,s114,s129,s150]) (.node 1 (.leaf [s7,s32,s34,s74,s114,s129,s131]) (.leaf [s7,s16,s34,s47,s92,s129,s150])))
private def rows7b3 : BT (List Nat) := (.node 1 (.leaf [s7,s32,s34,s47,s92,s129,s131]) (.node 1 (.leaf [s15,s16,s27,s59,s74,s85,s139]) (.leaf [s15,s16,s27,s34,s74,s114,s139])))
private def rows7b4 : BT (List Nat) := (.node 1 (.leaf [s15,s16,s27,s34,s47,s92,s139]) (.node 1 (.leaf [s15,s16,s59,s74,s85,s129,s150]) (.leaf [s15,s32,s59,s74,s85,s129,s131])))
private def rows7b5 : BT (List Nat) := (.node 1 (.leaf [s15,s16,s34,s74,s114,s129,s150]) (.node 1 (.leaf [s15,s32,s34,s74,s114,s129,s131]) (.leaf [s15,s16,s34,s47,s92,s129,s150])))
private def rows7b6 : BT (List Nat) := (.node 1 (.leaf [s15,s32,s34,s47,s92,s129,s131]) (.node 1 (.leaf [s14,s16,s27,s59,s74,s85,s139]) (.leaf [s14,s16,s27,s34,s74,s114,s139])))
private def rows7b7 : BT (List Nat) := (.node 1 (.leaf [s14,s16,s27,s34,s47,s92,s139]) (.node 1 (.leaf [s14,s16,s59,s74,s85,s129,s150]) (.leaf [s14,s16,s34,s74,s114,s129,s150])))
private def rows7b8 : BT (List Nat) := (.node 1 (.leaf [s0,s16,s27,s59,s74,s85,s139]) (.node 1 (.leaf [s0,s16,s27,s34,s74,s114,s139]) (.leaf [s0,s16,s27,s34,s47,s92,s139])))
private def rows7b9 : BT (List Nat) := (.node 1 (.leaf [s0,s16,s59,s74,s85,s129,s150]) (.node 1 (.leaf [s0,s32,s59,s74,s85,s129,s131]) (.leaf [s0,s16,s34,s74,s114,s129,s150])))
private def rows7b10 : BT (List Nat) := (.node 1 (.leaf [s8,s16,s59,s74,s85,s129,s131]) (.node 1 (.leaf [s8,s16,s34,s74,s114,s129,s131]) (.leaf [s8,s16,s34,s74,s120,s129,s131])))
private def rows7b11 : BT (List Nat) := (.node 1 (.leaf [s8,s16,s34,s47,s92,s129,s131]) (.node 1 (.leaf [s8,s16,s34,s92,s112,s129,s131]) (.leaf [s8,s16,s34,s92,s120,s129,s131])))
private def rows7b12 : BT (List Nat) := (.node 1 (.leaf [s8,s16,s34,s47,s74,s85,s139]) (.node 1 (.leaf [s8,s16,s34,s74,s85,s112,s139]) (.leaf [s1,s16,s27,s59,s74,s85,s139])))
private def rows7b13 : BT (List Nat) := (.node 1 (.leaf [s1,s16,s27,s59,s85,s131,s168]) (.node 1 (.leaf [s1,s16,s27,s34,s74,s114,s139]) (.leaf [s1,s16,s27,s34,s47,s92,s139])))
private def rows7b14 : BT (List Nat) := (.node 1 (.leaf [s2,s27,s59,s74,s85,s129,s153]) (.node 1 (.leaf [s2,s27,s34,s74,s114,s129,s153]) (.leaf [s2,s27,s34,s47,s92,s129,s153])))
private def rows7b15 : BT (List Nat) := (.node 1 (.leaf [s2,s16,s27,s59,s74,s85,s139]) (.node 1 (.leaf [s2,s27,s59,s74,s85,s131,s146]) (.leaf [s2,s27,s34,s47,s74,s85,s155])))
private def rows7b16 : BT (List Nat) := (.node 1 (.leaf [s2,s16,s27,s34,s74,s114,s139]) (.node 1 (.leaf [s2,s27,s34,s74,s114,s131,s146]) (.leaf [s2,s16,s27,s34,s47,s92,s139])))
private def rows7b17 : BT (List Nat) := (.node 1 (.leaf [s16,s27,s43,s74,s85,s129,s131]) (.node 1 (.leaf [s16,s27,s59,s74,s85,s129,s131]) (.leaf [s16,s27,s63,s74,s85,s129,s131])))
private def rows7b18 : BT (List Nat) := (.node 1 (.leaf [s16,s27,s60,s74,s85,s129,s131]) (.node 1 (.leaf [s16,s27,s61,s74,s85,s129,s131]) (.leaf [s16,s27,s70,s74,s85,s121,s129,s131])))
private def rows7b19 : BT (List Nat) := (.node 1 (.leaf [s16,s27,s64,s74,s85,s129,s131]) (.node 1 (.leaf [s16,s27,s62,s74,s85,s129,s131]) (.leaf [s16,s27,s59,s74,s85,s129,s137])))
private def rows7b20 : BT (List Nat) := (.node 1 (.leaf [s16,s27,s59,s74,s85,s129,s149]) (.node 1 (.leaf [s16,s27,s59,s74,s85,s129,s132]) (.leaf [s16,s27,s59,s74,s85,s129,s133])))
private def rows7b21 : BT (List Nat) := (.node 1 (.leaf [s16,s27,s59,s74,s85,s129,s134]) (.node 1 (.leaf [s16,s27,s59,s74,s85,s129,s138]) (.leaf [s16,s27,s59,s74,s85,s129,s152])))
private def rows7b22 : BT (List Nat) := (.node 1 (.leaf [s16,s27,s59,s74,s85,s129,s144]) (.node 1 (.leaf [s16,s27,s59,s74,s85,s129,s135]) (.leaf [s16,s27,s59,s74,s85,s129,s136])))
private def rows7b23 : BT (List Nat) := (.node 1 (.leaf [s16,s27,s59,s74,s85,s121,s129,s153]) (.node 1 (.leaf [s16,s27,s59,s74,s85,s129,s154]) (.leaf [s16,s27,s59,s74,s85,s129,s155])))
private def rows7b24 : BT (List Nat) := (.node 1 (.leaf [s21,s27,s59,s74,s85,s129,s131]) (.node 1 (.leaf [s27,s31,s59,s74,s85,s129,s131]) (.leaf [s17,s27,s59,s74,s85,s129,s131])))
private def rows7b25 : BT (List Nat) := (.node 1 (.leaf [s27,s32,s59,s74,s85,s129,s150]) (.node 1 (.leaf [s27,s32,s59,s74,s85,s129,s139]) (.leaf [s27,s32,s59,s74,s85,s129,s153])))
private def rows7b26 : BT (List Nat) := (.node 1 (.leaf [s27,s32,s59,s74,s85,s129,s154]) (.node 1 (.leaf [s18,s27,s59,s74,s85,s129,s131]) (.leaf [s22,s27,s59,s74,s85,s129,s131])))
private def rows7b27 : BT (List Nat) := (.node 1 (.leaf [s19,s27,s59,s74,s85,s129,s131]) (.node 1 (.leaf [s27,s59,s74,s85,s105,s129,s153]) (.leaf [s20,s27,s59,s74,s85,s129,s131])))
private def rows7b28 : BT (List Nat) := (.node 1 (.leaf [s27,s59,s70,s74,s85,s102,s129,s131]) (.node 1 (.leaf [s27,s59,s74,s85,s102,s129,s153]) (.leaf [s24,s27,s59,s74,s85,s129,s131])))
private def rows7b29 : BT (List Nat) := (.node 1 (.leaf [s24,s27,s47,s74,s85,s129,s158]) (.node 1 (.leaf [s27,s47,s66,s74,s85,s129,s136]) (.leaf [s25,s27,s34,s47,s74,s85,s129])))
private def rows7b30 : BT (List Nat) := (.node 1 (.leaf [s27,s37,s47,s74,s85,s129,s153]) (.node 1 (.leaf [s27,s34,s49,s74,s85,s129,s153]) (.leaf [s27,s59,s69,s74,s85,s129,s153])))
private def rows7b31 : BT (List Nat) := (.node 1 (.leaf [s27,s59,s66,s74,s85,s129,s153]) (.node 1 (.leaf [s27,s59,s70,s74,s85,s129,s153]) (.leaf [s16,s27,s59,s75,s85,s129,s131])))
private def rows7b32 : BT (List Nat) := (.node 1 (.leaf [s16,s27,s59,s76,s85,s129,s131]) (.node 1 (.leaf [s27,s34,s47,s76,s85,s129,s153]) (.leaf [s16,s27,s59,s79,s85,s129,s131])))
private def rows7b33 : BT (List Nat) := (.node 1 (.leaf [s16,s27,s59,s81,s85,s129,s131]) (.node 1 (.leaf [s16,s27,s59,s77,s85,s129,s131]) (.leaf [s16,s27,s59,s78,s85,s129,s131])))
private def rows7b34 : BT (List Nat) := (.node 1 (.leaf [s16,s27,s59,s85,s102,s121,s129,s131]) (.node 1 (.leaf [s16,s27,s59,s83,s85,s129,s131]) (.leaf [s16,s27,s47,s83,s85,s129,s158])))
private def rows7b35 : BT (List Nat) := (.node 1 (.leaf [s16,s27,s47,s85,s110,s129,s135]) (.node 1 (.leaf [s27,s47,s66,s78,s85,s129,s131]) (.leaf [s20,s27,s47,s85,s110,s129,s131])))
private def rows7b36 : BT (List Nat) := (.node 1 (.leaf [s27,s34,s85,s102,s112,s129,s153]) (.node 1 (.leaf [s16,s27,s59,s74,s91,s129,s131]) (.leaf [s16,s27,s59,s74,s86,s129,s131])))
private def rows7b37 : BT (List Nat) := (.node 1 (.leaf [s16,s27,s59,s74,s87,s129,s131]) (.node 1 (.leaf [s16,s27,s59,s74,s88,s129,s131]) (.leaf [s27,s34,s47,s74,s88,s129,s153])))
private def rows7b38 : BT (List Nat) := (.node 1 (.leaf [s16,s27,s59,s74,s95,s129,s131]) (.node 1 (.leaf [s16,s27,s34,s74,s96,s129,s131]) (.leaf [s5,s16,s27,s74,s125,s129,s131])))
private def rows7b39 : BT (List Nat) := (.node 1 (.leaf [s5,s16,s27,s59,s92,s129,s131]) (.node 1 (.leaf [s5,s16,s27,s110,s114,s129,s131]) (.leaf [s5,s16,s27,s112,s122,s129,s131])))
private def rows7b40 : BT (List Nat) := (.node 1 (.leaf [s16,s27,s59,s74,s89,s129,s131]) (.node 1 (.leaf [s16,s27,s59,s70,s74,s92,s129,s131]) (.leaf [s16,s27,s59,s74,s92,s129,s150])))
private def rows7b41 : BT (List Nat) := (.node 1 (.leaf [s16,s27,s59,s74,s92,s129,s139]) (.node 1 (.leaf [s16,s27,s59,s74,s92,s129,s153]) (.leaf [s27,s32,s59,s74,s92,s129,s131])))
private def rows7b42 : BT (List Nat) := (.node 1 (.leaf [s16,s27,s59,s74,s90,s129,s131]) (.node 1 (.leaf [s16,s27,s59,s74,s102,s125,s129,s131]) (.leaf [s16,s27,s59,s74,s98,s129,s131])))
private def rows7b43 : BT (List Nat) := (.node 1 (.leaf [s16,s27,s59,s74,s113,s129,s131]) (.node 1 (.leaf [s16,s27,s34,s74,s114,s129,s131]) (.leaf [s16,s27,s41,s74,s114,s129,s131])))
private def rows7b44 : BT (List Nat) := (.node 1 (.leaf [s16,s27,s35,s74,s114,s129,s131]) (.node 1 (.leaf [s16,s27,s36,s74,s114,s129,s131]) (.leaf [s16,s27,s37,s74,s114,s129,s131])))
private def rows7b45 : BT (List Nat) := (.node 1 (.leaf [s16,s27,s42,s74,s114,s129,s131]) (.node 1 (.leaf [s16,s27,s45,s74,s114,s129,s131]) (.leaf [s16,s27,s38,s74,s114,s129,s131])))
private def rows7b46 : BT (List Nat) := (.node 1 (.leaf [s16,s27,s57,s74,s114,s129,s131]) (.node 1 (.leaf [s16,s27,s34,s74,s119,s129,s131]) (.leaf [s16,s27,s34,s74,s115,s129,s131])))
private def rows7b47 : BT (List Nat) := (.node 1 (.leaf [s16,s27,s34,s74,s116,s129,s131]) (.node 1 (.leaf [s16,s27,s52,s74,s122,s129,s131]) (.leaf [s16,s27,s34,s74,s117,s129,s131])))
private def rows7b48 : BT (List Nat) := (.node 1 (.leaf [s16,s27,s34,s74,s120,s129,s131]) (.node 1 (.leaf [s16,s27,s59,s74,s120,s129,s131]) (.leaf [s16,s27,s34,s74,s126,s129,s131])))
private def rows7b49 : BT (List Nat) := (.node 1 (.leaf [s16,s27,s67,s74,s125,s129,s131]) (.node 1 (.leaf [s16,s27,s74,s125,s129,s131,s157]) (.leaf [s16,s27,s66,s74,s125,s129,s131])))
private def rows7b50 : BT (List Nat) := (.node 1 (.leaf [s16,s27,s74,s125,s129,s131,s158]) (.node 1 (.leaf [s16,s27,s59,s74,s123,s129,s131]) (.leaf [s16,s27,s59,s74,s125,s129,s131])))
private def rows7b51 : BT (List Nat) := (.node 1 (.leaf [s16,s27,s59,s74,s126,s129,s131]) (.node 1 (.leaf [s16,s27,s72,s74,s125,s129,s131]) (.leaf [s16,s27,s74,s125,s129,s131,s161])))
private def rows7b52 : BT (List Nat) := (.node 1 (.leaf [s16,s27,s70,s74,s125,s129,s131]) (.node 1 (.leaf [s16,s27,s74,s125,s129,s131,s164]) (.leaf [s16,s27,s34,s74,s114,s129,s137])))
private def rows7b53 : BT (List Nat) := (.node 1 (.leaf [s16,s27,s34,s74,s114,s129,s149]) (.node 1 (.leaf [s16,s27,s34,s74,s114,s129,s132]) (.leaf [s16,s27,s59,s74,s114,s129,s150])))
private def rows7b54 : BT (List Nat) := (.node 1 (.leaf [s16,s27,s34,s74,s120,s129,s150]) (.node 1 (.leaf [s16,s27,s34,s74,s125,s129,s150]) (.leaf [s16,s27,s59,s74,s122,s129,s150])))
private def rows7b55 : BT (List Nat) := (.node 1 (.leaf [s16,s27,s59,s74,s125,s129,s150]) (.node 1 (.leaf [s16,s27,s34,s74,s114,s129,s133]) (.leaf [s16,s27,s34,s74,s114,s129,s134])))
private def rows7b56 : BT (List Nat) := (.node 1 (.leaf [s16,s27,s34,s74,s114,s129,s138]) (.node 1 (.leaf [s16,s27,s59,s74,s114,s129,s139]) (.leaf [s16,s27,s34,s74,s120,s129,s139])))
private def rows7b57 : BT (List Nat) := (.node 1 (.leaf [s16,s27,s34,s74,s125,s129,s139]) (.node 1 (.leaf [s16,s27,s59,s74,s122,s129,s139]) (.leaf [s16,s27,s59,s74,s125,s129,s139])))
private def rows7b58 : BT (List Nat) := (.node 1 (.leaf [s16,s27,s34,s74,s114,s129,s152]) (.node 1 (.leaf [s16,s27,s34,s74,s114,s129,s144]) (.leaf [s16,s27,s47,s74,s98,s129,s158])))
private def rows7b59 : BT (List Nat) := (.node 1 (.leaf [s16,s27,s38,s47,s74,s129,s173]) (.node 1 (.leaf [s16,s27,s34,s74,s114,s129,s135]) (.leaf [s16,s27,s34,s74,s114,s129,s136])))
private def rows7b60 : BT (List Nat) := (.node 1 (.leaf [s12,s16,s27,s34,s47,s74,s129]) (.node 1 (.leaf [s16,s27,s46,s47,s74,s129,s153]) (.leaf [s16,s27,s34,s56,s74,s129,s153])))
private def rows7b61 : BT (List Nat) := (.node 1 (.leaf [s16,s27,s59,s74,s114,s129,s153]) (.node 1 (.leaf [s16,s27,s34,s74,s120,s129,s153]) (.leaf [s16,s27,s34,s74,s125,s129,s153])))
private def rows7b62 : BT (List Nat) := (.node 1 (.leaf [s16,s27,s59,s74,s122,s129,s153]) (.node 1 (.leaf [s16,s27,s59,s74,s125,s129,s153]) (.leaf [s16,s27,s34,s74,s114,s129,s154])))
private def rows7b63 : BT (List Nat) := (.node 1 (.leaf [s16,s27,s34,s74,s114,s129,s155]) (.node 1 (.leaf [s21,s27,s34,s74,s114,s129,s131]) (.leaf [s27,s31,s34,s74,s114,s129,s131])))
private def rows7b64 : BT (List Nat) := (.node 1 (.leaf [s17,s27,s34,s74,s114,s129,s131]) (.node 1 (.leaf [s27,s32,s59,s74,s114,s129,s131]) (.leaf [s27,s32,s34,s74,s120,s129,s131])))
private def rows7b65 : BT (List Nat) := (.node 1 (.leaf [s27,s32,s34,s74,s125,s129,s131]) (.node 1 (.leaf [s27,s32,s59,s74,s122,s129,s131]) (.leaf [s27,s32,s59,s74,s125,s129,s131])))
private def rows7b66 : BT (List Nat) := (.node 1 (.leaf [s27,s32,s34,s74,s114,s129,s150]) (.node 1 (.leaf [s27,s32,s34,s74,s114,s129,s139]) (.leaf [s27,s32,s34,s74,s114,s129,s153])))
private def rows7b67 : BT (List Nat) := (.node 1 (.leaf [s27,s32,s34,s74,s114,s129,s154]) (.node 1 (.leaf [s18,s27,s34,s74,s114,s129,s131]) (.leaf [s22,s27,s34,s74,s114,s129,s131])))
private def rows7b68 : BT (List Nat) := (.node 1 (.leaf [s19,s27,s34,s74,s114,s129,s131]) (.node 1 (.leaf [s27,s34,s74,s105,s114,s129,s153]) (.leaf [s20,s27,s34,s74,s114,s129,s131])))
private def rows7b69 : BT (List Nat) := (.node 1 (.leaf [s27,s34,s74,s102,s114,s129,s153]) (.node 1 (.leaf [s24,s27,s34,s74,s114,s129,s131]) (.leaf [s27,s47,s66,s74,s122,s129,s153])))
private def rows7b70 : BT (List Nat) := (.node 1 (.leaf [s27,s34,s69,s74,s114,s129,s153]) (.node 1 (.leaf [s27,s34,s74,s114,s127,s129,s153]) (.leaf [s27,s34,s66,s74,s114,s129,s153])))
private def rows7b71 : BT (List Nat) := (.node 1 (.leaf [s16,s27,s59,s92,s103,s129,s131]) (.node 1 (.leaf [s16,s27,s59,s92,s129,s131,s168]) (.leaf [s16,s27,s34,s47,s82,s129,s153])))
private def rows7b72 : BT (List Nat) := (.node 1 (.leaf [s16,s27,s59,s92,s102,s129,s131]) (.node 1 (.leaf [s16,s27,s59,s92,s129,s131,s169]) (.leaf [s16,s27,s59,s92,s110,s129,s131])))
private def rows7b73 : BT (List Nat) := (.node 1 (.leaf [s16,s27,s34,s47,s92,s129,s137]) (.node 1 (.leaf [s16,s27,s34,s47,s92,s129,s149]) (.leaf [s16,s27,s34,s47,s92,s129,s132])))
private def rows7b74 : BT (List Nat) := (.node 1 (.leaf [s16,s27,s34,s92,s114,s129,s150]) (.node 1 (.leaf [s16,s27,s34,s92,s112,s129,s150]) (.leaf [s16,s27,s34,s92,s120,s129,s150])))
private def rows7b75 : BT (List Nat) := (.node 1 (.leaf [s16,s27,s34,s59,s92,s129,s150]) (.node 1 (.leaf [s16,s27,s34,s47,s92,s129,s133]) (.leaf [s16,s27,s34,s47,s92,s129,s134])))
private def rows7b76 : BT (List Nat) := (.node 1 (.leaf [s16,s27,s34,s47,s92,s129,s138]) (.node 1 (.leaf [s16,s27,s34,s47,s92,s123,s129,s139]) (.leaf [s16,s27,s34,s92,s114,s129,s139])))
private def rows7b77 : BT (List Nat) := (.node 1 (.leaf [s16,s27,s34,s92,s112,s129,s139]) (.node 1 (.leaf [s16,s27,s34,s92,s120,s129,s139]) (.leaf [s16,s27,s34,s59,s92,s129,s139])))
private def rows7b78 : BT (List Nat) := (.node 1 (.leaf [s16,s27,s34,s47,s92,s129,s152]) (.node 1 (.leaf [s16,s27,s34,s47,s92,s129,s144]) (.leaf [s16,s27,s34,s47,s92,s129,s135])))
private def rows7b79 : BT (List Nat) := (.node 1 (.leaf [s16,s27,s34,s47,s92,s129,s136]) (.node 1 (.leaf [s16,s27,s34,s92,s114,s129,s153]) (.leaf [s16,s27,s34,s92,s112,s129,s153])))
private def rows7b80 : BT (List Nat) := (.node 1 (.leaf [s16,s27,s34,s92,s120,s129,s153]) (.node 1 (.leaf [s16,s27,s34,s59,s92,s129,s153]) (.leaf [s16,s27,s34,s47,s92,s129,s154])))
private def rows7b81 : BT (List Nat) := (.node 1 (.leaf [s16,s27,s34,s47,s92,s129,s155]) (.node 1 (.leaf [s21,s27,s34,s47,s92,s129,s131]) (.leaf [s27,s31,s34,s47,s92,s129,s131])))
private def rows7b82 : BT (List Nat) := (.node 1 (.leaf [s17,s27,s34,s47,s92,s129,s131]) (.node 1 (.leaf [s27,s32,s34,s92,s114,s129,s131]) (.leaf [s27,s32,s34,s92,s112,s129,s131])))
private def rows7b83 : BT (List Nat) := (.node 1 (.leaf [s27,s32,s34,s92,s120,s129,s131]) (.node 1 (.leaf [s27,s32,s34,s59,s92,s129,s131]) (.leaf [s27,s32,s34,s47,s92,s129,s150])))
private def rows7b84 : BT (List Nat) := (.node 1 (.leaf [s27,s32,s34,s47,s92,s129,s139]) (.node 1 (.leaf [s27,s32,s34,s47,s92,s129,s153]) (.leaf [s27,s32,s34,s47,s92,s129,s154])))
private def rows7b85 : BT (List Nat) := (.node 1 (.leaf [s18,s27,s34,s47,s92,s129,s131]) (.node 1 (.leaf [s22,s27,s34,s47,s92,s129,s131]) (.leaf [s19,s27,s34,s47,s92,s129,s131])))
private def rows7b86 : BT (List Nat) := (.node 1 (.leaf [s27,s34,s47,s92,s105,s129,s153]) (.node 1 (.leaf [s20,s27,s34,s47,s92,s129,s131]) (.leaf [s27,s34,s47,s92,s102,s129,s153])))
private def rows7b87 : BT (List Nat) := (.node 1 (.leaf [s27,s34,s47,s92,s106,s129,s153]) (.node 1 (.leaf [s24,s27,s34,s47,s92,s129,s131]) (.leaf [s27,s34,s47,s69,s92,s129,s153])))
private def rows7b88 : BT (List Nat) := (.node 1 (.leaf [s27,s34,s47,s66,s92,s129,s153]) (.node 1 (.leaf [s16,s27,s59,s74,s85,s139,s148]) (.leaf [s16,s27,s34,s74,s114,s139,s148])))
private def rows7b89 : BT (List Nat) := (.node 1 (.leaf [s16,s27,s34,s47,s92,s139,s148]) (.node 1 (.leaf [s4,s16,s27,s34,s47,s92,s139]) (.leaf [s9,s16,s27,s34,s74,s114,s139])))
private def rows7b90 : BT (List Nat) := (.node 1 (.leaf [s16,s27,s59,s74,s85,s107,s139]) (.node 1 (.leaf [s16,s27,s59,s74,s85,s139,s171]) (.leaf [s16,s27,s59,s74,s85,s103,s139])))
private def rows7b91 : BT (List Nat) := (.node 1 (.leaf [s16,s27,s59,s74,s85,s139,s168]) (.node 1 (.leaf [s16,s27,s59,s74,s85,s92,s139]) (.leaf [s16,s27,s59,s74,s85,s139,s146])))
private def rows7b92 : BT (List Nat) := (.node 1 (.leaf [s16,s27,s59,s74,s85,s102,s139]) (.node 1 (.leaf [s11,s16,s27,s59,s74,s85,s139]) (.leaf [s16,s27,s59,s74,s85,s139,s150])))
private def rows7b93 : BT (List Nat) := (.node 1 (.leaf [s16,s27,s59,s74,s85,s139,s152]) (.node 1 (.leaf [s16,s27,s59,s74,s85,s139,s173]) (.leaf [s16,s27,s59,s74,s85,s139,s175])))
private def rows7b94 : BT (List Nat) := (.node 1 (.leaf [s16,s27,s59,s74,s85,s139,s169]) (.node 1 (.leaf [s16,s27,s59,s74,s85,s139,s170]) (.leaf [s16,s27,s59,s74,s85,s139,s153])))
private def rows7b95 : BT (List Nat) := (.node 1 (.leaf [s16,s27,s59,s74,s85,s139,s155]) (.node 1 (.leaf [s16,s27,s59,s74,s85,s139,s160]) (.leaf [s16,s27,s59,s74,s85,s139,s162])))
private def rows7b96 : BT (List Nat) := (.node 1 (.leaf [s16,s27,s59,s74,s85,s139,s163]) (.node 1 (.leaf [s16,s27,s59,s74,s85,s139,s157]) (.leaf [s16,s27,s59,s74,s85,s139,s159])))
private def rows7b97 : BT (List Nat) := (.node 1 (.leaf [s16,s27,s59,s74,s85,s139,s165]) (.node 1 (.leaf [s16,s27,s34,s74,s107,s114,s139]) (.leaf [s16,s27,s34,s47,s92,s107,s139])))
private def rows7b98 : BT (List Nat) := (.node 1 (.leaf [s16,s27,s34,s74,s114,s139,s171]) (.node 1 (.leaf [s16,s27,s34,s47,s92,s139,s171]) (.leaf [s5,s16,s27,s34,s74,s114,s139])))
private def rows7b99 : BT (List Nat) := (.node 1 (.leaf [s16,s27,s34,s74,s103,s114,s139]) (.node 1 (.leaf [s16,s27,s34,s74,s114,s139,s168]) (.leaf [s16,s27,s34,s74,s92,s114,s139])))
private def rows7b100 : BT (List Nat) := (.node 1 (.leaf [s16,s27,s34,s74,s92,s112,s139]) (.node 1 (.leaf [s16,s27,s34,s74,s92,s120,s139]) (.leaf [s16,s27,s34,s59,s74,s92,s139])))
private def rows7b101 : BT (List Nat) := (.node 1 (.leaf [s16,s27,s59,s74,s92,s139]) (.node 1 (.leaf [s6,s16,s27,s34,s74,s114,s139]) (.leaf [s16,s27,s32,s34,s74,s114,s139])))
private def rows7b102 : BT (List Nat) := (.node 1 (.leaf [s16,s27,s34,s74,s114,s139,s146]) (.node 1 (.leaf [s16,s27,s34,s74,s105,s114,s139]) (.leaf [s16,s27,s34,s74,s102,s114,s139])))
private def rows7b103 : BT (List Nat) := (.node 1 (.leaf [s16,s27,s34,s74,s114,s139,s150]) (.node 1 (.leaf [s16,s27,s34,s74,s114,s139,s152]) (.leaf [s16,s27,s34,s74,s114,s139,s173])))
private def rows7b104 : BT (List Nat) := (.node 1 (.leaf [s16,s27,s34,s74,s114,s139,s175]) (.node 1 (.leaf [s16,s27,s34,s74,s114,s139,s169]) (.leaf [s16,s27,s34,s74,s114,s139,s170])))
private def rows7b105 : BT (List Nat) := (.node 1 (.leaf [s16,s27,s34,s74,s114,s139,s153]) (.node 1 (.leaf [s16,s27,s34,s74,s114,s139,s155]) (.leaf [s16,s27,s34,s71,s74,s114,s139])))
private def rows7b106 : BT (List Nat) := (.node 1 (.leaf [s16,s27,s34,s74,s114,s139,s160]) (.node 1 (.leaf [s16,s27,s34,s74,s114,s128,s139]) (.leaf [s16,s27,s34,s74,s114,s139,s179])))
private def rows7b107 : BT (List Nat) := (.node 1 (.leaf [s16,s27,s34,s74,s112,s114,s139]) (.node 1 (.leaf [s16,s27,s34,s74,s114,s120,s139]) (.leaf [s16,s27,s34,s69,s74,s114,s139])))
private def rows7b108 : BT (List Nat) := (.node 1 (.leaf [s16,s27,s34,s74,s114,s127,s139]) (.node 1 (.leaf [s16,s27,s34,s74,s114,s139,s162]) (.leaf [s16,s27,s34,s74,s114,s139,s163])))
private def rows7b109 : BT (List Nat) := (.node 1 (.leaf [s16,s27,s34,s74,s114,s139,s180]) (.node 1 (.leaf [s16,s27,s34,s74,s114,s139,s181]) (.leaf [s16,s27,s34,s67,s74,s114,s139])))
private def rows7b110 : BT (List Nat) := (.node 1 (.leaf [s16,s27,s34,s74,s114,s139,s157]) (.node 1 (.leaf [s16,s27,s34,s74,s110,s114,s139]) (.leaf [s16,s27,s34,s66,s74,s114,s139])))
private def rows7b111 : BT (List Nat) := (.node 1 (.leaf [s16,s27,s34,s74,s114,s139,s158]) (.node 1 (.leaf [s16,s27,s34,s74,s114,s139,s159]) (.leaf [s16,s27,s34,s59,s74,s114,s139])))
private def rows7b112 : BT (List Nat) := (.node 1 (.leaf [s16,s27,s34,s74,s114,s122,s139]) (.node 1 (.leaf [s16,s27,s34,s74,s114,s125,s139]) (.leaf [s16,s27,s59,s74,s114,s139])))
private def rows7b113 : BT (List Nat) := (.node 1 (.leaf [s16,s27,s34,s74,s112,s120,s139]) (.node 1 (.leaf [s16,s27,s34,s74,s112,s122,s139]) (.leaf [s16,s27,s34,s74,s120,s139])))
private def rows7b114 : BT (List Nat) := (.node 1 (.leaf [s16,s27,s34,s59,s74,s122,s139]) (.node 1 (.leaf [s16,s27,s34,s59,s74,s125,s139]) (.leaf [s16,s27,s34,s74,s122,s125,s139])))
private def rows7b115 : BT (List Nat) := (.node 1 (.leaf [s16,s27,s34,s74,s125,s139]) (.node 1 (.leaf [s16,s27,s59,s74,s122,s139]) (.leaf [s16,s27,s59,s74,s125,s139])))
private def rows7b116 : BT (List Nat) := (.node 1 (.leaf [s16,s27,s34,s47,s92,s103,s139]) (.node 1 (.leaf [s16,s27,s34,s47,s92,s139,s168]) (.leaf [s16,s27,s34,s47,s92,s108,s139])))
private def rows7b117 : BT (List Nat) := (.node 1 (.leaf [s16,s27,s34,s47,s92,s139,s172]) (.node 1 (.leaf [s6,s16,s27,s34,s47,s92,s139]) (.leaf [s16,s27,s32,s34,s47,s92,s139])))
private def rows7b118 : BT (List Nat) := (.node 1 (.leaf [s16,s27,s34,s47,s92,s139,s146]) (.node 1 (.leaf [s16,s27,s34,s47,s92,s105,s139]) (.leaf [s16,s27,s34,s47,s92,s102,s139])))
private def rows7b119 : BT (List Nat) := (.node 1 (.leaf [s16,s27,s34,s47,s92,s106,s139]) (.node 1 (.leaf [s16,s27,s34,s47,s92,s139,s150]) (.leaf [s16,s27,s34,s47,s92,s139,s152])))
private def rows7b120 : BT (List Nat) := (.node 1 (.leaf [s16,s27,s34,s47,s92,s139,s173]) (.node 1 (.leaf [s16,s27,s34,s47,s92,s139,s175]) (.leaf [s16,s27,s34,s47,s92,s139,s176])))
private def rows7b121 : BT (List Nat) := (.node 1 (.leaf [s16,s27,s34,s47,s92,s139,s153]) (.node 1 (.leaf [s16,s27,s34,s47,s92,s139,s155]) (.leaf [s16,s27,s34,s47,s71,s92,s139])))
private def rows7b122 : BT (List Nat) := (.node 1 (.leaf [s16,s27,s34,s47,s69,s92,s139]) (.node 1 (.leaf [s16,s27,s34,s47,s66,s92,s139]) (.leaf [s16,s27,s34,s92,s114,s139])))
private def rows7b123 : BT (List Nat) := (.node 1 (.leaf [s16,s27,s34,s92,s112,s139]) (.node 1 (.leaf [s16,s27,s34,s92,s120,s139]) (.leaf [s16,s27,s34,s59,s92,s139])))
private def rows7b124 : BT (List Nat) := (.node 1 (.leaf [s1,s16,s34,s74,s114,s129,s150]) (.node 1 (.leaf [s2,s16,s34,s74,s114,s129,s150]) (.leaf [s16,s34,s74,s114,s129,s148,s150])))
private def rows7b125 : BT (List Nat) := (.node 1 (.leaf [s16,s34,s74,s114,s129,s139,s148]) (.node 1 (.leaf [s16,s34,s74,s114,s129,s148,s152]) (.leaf [s16,s34,s74,s114,s129,s148,s153])))
private def rows7b126 : BT (List Nat) := (.node 1 (.leaf [s3,s16,s34,s74,s114,s129,s150]) (.node 1 (.leaf [s16,s34,s74,s107,s114,s129,s150]) (.leaf [s16,s34,s74,s114,s129,s150,s171])))
private def rows7b127 : BT (List Nat) := (.node 1 (.leaf [s16,s34,s74,s103,s114,s129,s150]) (.node 1 (.leaf [s16,s34,s74,s114,s129,s150,s168]) (.leaf [s16,s34,s74,s92,s114,s129,s150])))
private def rows7b128 : BT (List Nat) := (.node 1 (.leaf [s16,s34,s74,s92,s120,s129,s150]) (.node 1 (.leaf [s16,s34,s59,s74,s92,s129,s150]) (.leaf [s16,s59,s74,s92,s129,s150])))
private def rows7b129 : BT (List Nat) := (.node 1 (.leaf [s16,s34,s74,s114,s129,s146,s150]) (.node 1 (.leaf [s16,s34,s74,s102,s114,s129,s150]) (.leaf [s16,s34,s74,s114,s129,s150,s152])))
private def rows7b130 : BT (List Nat) := (.node 1 (.leaf [s16,s34,s74,s114,s129,s150,s173]) (.node 1 (.leaf [s16,s34,s74,s114,s129,s150,s178]) (.leaf [s16,s34,s74,s114,s129,s150,s177])))
private def rows7b131 : BT (List Nat) := (.node 1 (.leaf [s16,s34,s74,s114,s129,s150,s182]) (.node 1 (.leaf [s16,s59,s74,s114,s129,s150]) (.leaf [s16,s34,s74,s120,s129,s150])))
private def rows7b132 : BT (List Nat) := (.node 1 (.leaf [s16,s59,s74,s122,s129,s150]) (.leaf [s16,s59,s74,s125,s129,s150]))
private def refs7 : BT (List Nat) := (.node 198 (.node 99 (.node 48 (.node 24 (.node 12 (.node 6 (.node 3 rows7b0 rows7b1) (.node 3 rows7b2 rows7b3)) (.node 6 (.node 3 rows7b4 rows7b5) (.node 3 rows7b6 rows7b7))) (.node 12 (.node 6 (.node 3 rows7b8 rows7b9) (.node 3 rows7b10 rows7b11)) (.node 6 (.node 3 rows7b12 rows7b13) (.node 3 rows7b14 rows7b15)))) (.node 24 (.node 12 (.node 6 (.node 3 rows7b16 rows7b17) (.node 3 rows7b18 rows7b19)) (.node 6 (.node 3 rows7b20 rows7b21) (.node 3 rows7b22 rows7b23))) (.node 12 (.node 6 (.node 3 rows7b24 rows7b25) (.node 3 rows7b26 rows7b27)) (.node 6 (.node 3 rows7b28 rows7b29) (.node 3 rows7b30 (.node 3 rows7b31 rows7b32)))))) (.node 48 (.node 24 (.node 12 (.node 6 (.node 3 rows7b33 rows7b34) (.node 3 rows7b35 rows7b36)) (.node 6 (.node 3 rows7b37 rows7b38) (.node 3 rows7b39 rows7b40))) (.node 12 (.node 6 (.node 3 rows7b41 rows7b42) (.node 3 rows7b43 rows7b44)) (.node 6 (.node 3 rows7b45 rows7b46) (.node 3 rows7b47 rows7b48)))) (.node 24 (.node 12 (.node 6 (.node 3 rows7b49 rows7b50) (.node 3 rows7b51 rows7b52)) (.node 6 (.node 3 rows7b53 rows7b54) (.node 3 rows7b55 rows7b56))) (.node 12 (.node 6 (.node 3 rows7b57 rows7b58) (.node 3 rows7b59 rows7b60)) (.node 6 (.node 3 rows7b61 rows7b62) (.node 3 rows7b63 (.node 3 rows7b64 rows7b65))))))) (.node 99 (.node 48 (.node 24 (.node 12 (.node 6 (.node 3 rows7b66 rows7b67) (.node 3 rows7b68 rows7b69)) (.node 6 (.node 3 rows7b70 rows7b71) (.node 3 rows7b72 rows7b73))) (.node 12 (.node 6 (.node 3 rows7b74 rows7b75) (.node 3 rows7b76 rows7b77)) (.node 6 (.node 3 rows7b78 rows7b79) (.node 3 rows7b80 rows7b81)))) (.node 24 (.node 12 (.node 6 (.node 3 rows7b82 rows7b83) (.node 3 rows7b84 rows7b85)) (.node 6 (.node 3 rows7b86 rows7b87) (.node 3 rows7b88 rows7b89))) (.node 12 (.node 6 (.node 3 rows7b90 rows7b91) (.node 3 rows7b92 rows7b93)) (.node 6 (.node 3 rows7b94 rows7b95) (.node 3 rows7b96 (.node 3 rows7b97 rows7b98)))))) (.node 51 (.node 24 (.node 12 (.node 6 (.node 3 rows7b99 rows7b100) (.node 3 rows7b101 rows7b102)) (.node 6 (.node 3 rows7b103 rows7b104) (.node 3 rows7b105 rows7b106))) (.node 12 (.node 6 (.node 3 rows7b107 rows7b108) (.node 3 rows7b109 rows7b110)) (.node 6 (.node 3 rows7b111 rows7b112) (.node 3 rows7b113 (.node 3 rows7b114 rows7b115))))) (.node 24 (.node 12 (.node 6 (.node 3 rows7b116 rows7b117) (.node 3 rows7b118 rows7b119)) (.node 6 (.node 3 rows7b120 rows7b121) (.node 3 rows7b122 rows7b123))) (.node 12 (.node 6 (.node 3 rows7b124 rows7b125) (.node 3 rows7b126 rows7b127)) (.node 6 (.node 3 rows7b128 rows7b129) (.node 3 rows7b130 (.node 3 rows7b131 rows7b132))))))))
private def level7 : Layer := ⟨1223,4903,7,11,disp7,tags7,78,bad7,refs7⟩
private def disp8a0 : BT Nat := (.node 16 (.node 8 (.node 4 (.node 2 (.node 1 (.leaf 3382132175143043) (.leaf 4508306926211206)) (.node 1 (.leaf 598306940158211) (.leaf 4400730866048))) (.node 2 (.node 1 (.leaf 13511418466811947) (.leaf 8448649541453704)) (.node 1 (.leaf 1688987876131328) (.leaf 25930953901851147)))) (.node 4 (.node 2 (.node 1 (.leaf 7318349396705796) (.leaf 344671225233)) (.node 1 (.leaf 664348278227073) (.leaf 8444697366239491))) (.node 2 (.node 1 (.leaf 10133752269506944) (.leaf 580610936537090)) (.node 1 (.leaf 562955059987076) (.leaf 8532211038996243))))) (.node 8 (.node 4 (.node 2 (.node 1 (.leaf 4535279338509958) (.leaf 2270714319800340)) (.node 1 (.leaf 572124351725607) (.leaf 7890822370526084))) (.node 2 (.node 1 (.leaf 2815064105156759) (.leaf 11303391850430516)) (.node 1 (.leaf 1742454015394180) (.leaf 4512479747014746)))) (.node 4 (.node 2 (.node 1 (.leaf 123179674635056) (.leaf 2279186945393664)) (.node 1 (.leaf 18622156252954755) (.leaf 1161310570048512))) (.node 2 (.node 1 (.leaf 16888533507817730) (.leaf 1605286987087893)) (.node 1 (.leaf 5634722601172994) (.leaf 2005820885827726))))))
private def disp8a1 : BT Nat := (.node 3 (.node 1 (.leaf 12416272194191364) (.node 1 (.leaf 20267475021512719) (.leaf 180319907270403))) (.node 2 (.node 1 (.leaf 1218948513808894) (.leaf 20301428345094169)) (.node 1 (.leaf 928027085112604) (.leaf 295173))))
private def disp8 : BT Nat := (.node 32 disp8a0 disp8a1)
private def tags8a0 : BT Nat := (.node 16 (.node 8 (.node 4 (.node 2 (.node 1 (.leaf (20504*1152921504606846976+99362891591861259)) (.leaf (193160*1152921504606846976+19211939568736260))) (.node 1 (.leaf (23556*1152921504606846976+4658643664628213)) (.leaf (3212*1152921504606846976+5138022341410142)))) (.node 2 (.node 1 (.leaf (24596*1152921504606846976+340182864291185668)) (.leaf (12757*1152921504606846976+28231611589875738))) (.node 1 (.leaf (11288*1152921504606846976+19163392866541592)) (.leaf (4*1152921504606846976+319760175605578369))))) (.node 4 (.node 2 (.node 1 (.leaf (9*1152921504606846976+4503602852411392)) (.leaf (415762*1152921504606846976+27025995823321100))) (.node 1 (.leaf (614404*1152921504606846976+436867859868561412)) (.leaf (20484*1152921504606846976+4897229097682572)))) (.node 2 (.node 1 (.leaf (4*1152921504606846976+378321065007959533)) (.leaf (132100*1152921504606846976+707078344230830097))) (.node 1 (.leaf (395267*1152921504606846976+9007220732723211)) (.leaf (25116*1152921504606846976+4117)))))) (.node 8 (.node 4 (.node 2 (.node 1 (.leaf (482304*1152921504606846976+288231031152637952)) (.leaf (4096*1152921504606846976+27134847466082519))) (.node 1 (.leaf (26026*1152921504606846976+4762057885894193)) (.leaf (238970*1152921504606846976+19162310466612228)))) (.node 2 (.node 1 (.leaf (17412*1152921504606846976+291612478217920529)) (.leaf (11281*1152921504606846976+609137147456612369))) (.node 1 (.leaf (17802*1152921504606846976+323135863705833586)) (.leaf (4108*1152921504606846976+4525602749433860))))) (.node 4 (.node 2 (.node 1 (.leaf (4099*1152921504606846976+13751189296407857)) (.leaf (4632*1152921504606846976+315271340997240421))) (.node 1 (.leaf (4096*1152921504606846976+4517051773677571)) (.leaf (11268*1152921504606846976+28147850936344580)))) (.node 2 (.node 1 (.leaf (4100*1152921504606846976+299489401321291797)) (.leaf (322572*1152921504606846976+22753306514802688))) (.node 1 (.leaf (12300*1152921504606846976+27332777853607940)) (.leaf (618508*1152921504606846976+27034818015627264)))))))
private def tags8a1 : BT Nat := (.node 16 (.node 8 (.node 4 (.node 2 (.node 1 (.leaf (648459*1152921504606846976+133986540652072964)) (.leaf (6*1152921504606846976+4518997106115596))) (.node 1 (.leaf (22124*1152921504606846976+13605363324555281)) (.leaf (24576*1152921504606846976+27025995828564286)))) (.node 2 (.node 1 (.leaf (13316*1152921504606846976+167777778260775432)) (.leaf (14601*1152921504606846976+310767066487459840))) (.node 1 (.leaf (604164*1152921504606846976+19275556604350947)) (.leaf (4108*1152921504606846976+4527801772290081))))) (.node 4 (.node 2 (.node 1 (.leaf (25617*1152921504606846976+19154010124587012)) (.leaf (17425*1152921504606846976+489991877634822485))) (.node 1 (.leaf (183676*1152921504606846976+468378782940546048)) (.leaf (337920*1152921504606846976+518505495480242448)))) (.node 2 (.node 1 (.leaf (97283*1152921504606846976+113737904464872452)) (.leaf (4100*1152921504606846976+607749419020))) (.node 1 (.leaf (16396*1152921504606846976+23055885899578385)) (.leaf (12430*1152921504606846976+19145350389436440)))))) (.node 8 (.node 4 (.node 2 (.node 1 (.leaf (3242*1152921504606846976+4637744354146316)) (.leaf (12*1152921504606846976+27130462349562054))) (.node 1 (.leaf (12*1152921504606846976+4522654253977937)) (.leaf (21022*1152921504606846976+27430928551796740)))) (.node 2 (.node 1 (.leaf (4118*1152921504606846976+3391009828373062)) (.leaf (3076*1152921504606846976+142146647048536068))) (.node 1 (.leaf (4113*1152921504606846976+689074399693300802)) (.leaf (140309*1152921504606846976+14093104127689732))))) (.node 4 (.node 2 (.node 1 (.leaf (21525*1152921504606846976+592577401272164369)) (.leaf (17425*1152921504606846976+481179654223323160))) (.node 1 (.leaf (24580*1152921504606846976+3418993723444236)) (.leaf (206860*1152921504606846976+19613101404354572)))) (.node 2 (.node 1 (.leaf (20484*1152921504606846976+233239405898280964)) (.leaf (21051*1152921504606846976+19155694804940815))) (.node 1 (.leaf (4100*1152921504606846976+100209508191569924)) (.leaf (26186*1152921504606846976+13841178508343320)))))))
private def tags8a2 : BT Nat := (.node 16 (.node 8 (.node 4 (.node 2 (.node 1 (.leaf (339980*1152921504606846976+4619314657605648)) (.leaf (17423*1152921504606846976+19788458398605316))) (.node 1 (.leaf (636450*1152921504606846976+667788548213064806)) (.leaf (12292*1152921504606846976+4514613091656810)))) (.node 2 (.node 1 (.leaf (151922*1152921504606846976+23648300389385240)) (.leaf (17412*1152921504606846976+218427905176491025))) (.node 1 (.leaf (12296*1152921504606846976+19144700762010105)) (.leaf (4120*1152921504606846976+19144700898494575))))) (.node 4 (.node 2 (.node 1 (.leaf (3076*1152921504606846976+177971798950817809)) (.leaf (4100*1152921504606846976+19143615225807874))) (.node 1 (.leaf (215044*1152921504606846976+28576956819719182)) (.leaf (247*1152921504606846976+367260518580506)))) (.node 2 (.node 1 (.leaf (17662*1152921504606846976+4508023447883776)) (.leaf (21507*1152921504606846976+13962282130216018))) (.node 1 (.leaf (17408*1152921504606846976+507799553978667194)) (.leaf (4113*1152921504606846976+18734659940364)))))) (.node 8 (.node 4 (.node 2 (.node 1 (.leaf (528396*1152921504606846976+23657096902052881)) (.leaf (20484*1152921504606846976+4987384747806874))) (.node 1 (.leaf (20956*1152921504606846976+4526707629363294)) (.leaf (82956*1152921504606846976+13515273841686540)))) (.node 2 (.node 1 (.leaf (17432*1152921504606846976+23897087457374232)) (.leaf (4110*1152921504606846976+4508015931699212))) (.node 1 (.leaf (4100*1152921504606846976+350159291627343884)) (.leaf (21578*1152921504606846976+13537191478173742))))) (.node 4 (.node 2 (.node 1 (.leaf (468996*1152921504606846976+19160107900219392)) (.leaf (17433*1152921504606846976+205396471875383320))) (.node 1 (.leaf (4107*1152921504606846976+668797743105328140)) (.leaf (12292*1152921504606846976+722832183349287226)))) (.node 2 (.node 1 (.leaf (4116*1152921504606846976+513414308908629009)) (.leaf (4416*1152921504606846976+620389779830210563))) (.node 1 (.leaf (4108*1152921504606846976+295004729301609476)) (.leaf (518432*1152921504606846976+4299173332)))))))
private def tags8a3 : BT Nat := (.node 10 (.node 5 (.node 2 (.node 1 (.leaf (4114*1152921504606846976+352419869289455640)) (.leaf (24593*1152921504606846976+19153510813743621))) (.node 1 (.leaf (476164*1152921504606846976+65328601265882132)) (.node 1 (.leaf (632*1152921504606846976+547191778560073732)) (.leaf (12288*1152921504606846976+13515196928622592))))) (.node 2 (.node 1 (.leaf (11288*1152921504606846976+385057772439343326)) (.leaf (12598*1152921504606846976+4517246911119390))) (.node 1 (.leaf (331780*1152921504606846976+217710079762806801)) (.node 1 (.leaf (12288*1152921504606846976+601234967632082948)) (.leaf (4096*1152921504606846976+627126263164720148)))))) (.node 5 (.node 2 (.node 1 (.leaf (4386*1152921504606846976+4320158724)) (.leaf (623*1152921504606846976+650783946983211012))) (.node 1 (.leaf (17408*1152921504606846976+19144701338119193)) (.node 1 (.leaf (4116*1152921504606846976+4531091719347204)) (.leaf (4221*1152921504606846976+13577906113495052))))) (.node 3 (.node 1 (.leaf (370688*1152921504606846976+3382102083119106)) (.node 1 (.leaf (505860*1152921504606846976+4507323364037632)) (.leaf (560152*1152921504606846976+504408118970565636)))) (.node 1 (.leaf (17426*1152921504606846976+185777900933366787)) (.node 1 (.leaf (543345*1152921504606846976+4507997691707404)) (.leaf 166))))))
private def tags8 : BT Nat := (.node 64 (.node 32 tags8a0 tags8a1) (.node 32 tags8a2 tags8a3))
private def bad8a0 : BT Nat := (.node 2 (.node 1 (.leaf ((24025118977539*1152921504606846976+525304568562435584)*1152921504606846976+488240505277158067)) (.leaf ((72372649103568*1152921504606846976+380105744721500617)*1152921504606846976+643140365200837032))) (.node 1 (.leaf ((106483698299924*1152921504606846976+85719826257793554)*1152921504606846976+443060512008716883)) (.leaf 2027240037157)))
private def bad8 : BT Nat := bad8a0
private def rows8b0 : BT (List Nat) := (.node 1 (.leaf [s7,s16,s27,s59,s74,s85,s129,s131]) (.node 1 (.leaf [s7,s16,s27,s34,s74,s114,s129,s131]) (.leaf [s7,s16,s27,s34,s47,s92,s129,s131])))
private def rows8b1 : BT (List Nat) := (.node 1 (.leaf [s7,s16,s27,s34,s47,s74,s85,s139]) (.node 1 (.leaf [s7,s16,s34,s47,s74,s85,s129,s150]) (.leaf [s7,s32,s34,s47,s74,s85,s129,s131])))
private def rows8b2 : BT (List Nat) := (.node 1 (.leaf [s7,s16,s34,s47,s85,s103,s129,s131]) (.node 1 (.leaf [s15,s16,s27,s59,s74,s85,s129,s131]) (.leaf [s15,s16,s27,s34,s74,s114,s129,s131])))
private def rows8b3 : BT (List Nat) := (.node 1 (.leaf [s15,s16,s27,s34,s47,s92,s129,s131]) (.node 1 (.leaf [s15,s16,s27,s34,s47,s74,s85,s139]) (.leaf [s15,s16,s34,s47,s74,s85,s129,s150])))
private def rows8b4 : BT (List Nat) := (.node 1 (.leaf [s15,s32,s34,s47,s74,s85,s129,s131]) (.node 1 (.leaf [s14,s16,s27,s59,s74,s85,s129,s131]) (.leaf [s14,s16,s27,s34,s74,s114,s129,s131])))
private def rows8b5 : BT (List Nat) := (.node 1 (.leaf [s14,s16,s27,s34,s47,s74,s85,s139]) (.node 1 (.leaf [s14,s16,s34,s47,s74,s85,s129,s150]) (.leaf [s0,s16,s27,s59,s74,s85,s129,s131])))
private def rows8b6 : BT (List Nat) := (.node 1 (.leaf [s0,s16,s27,s34,s74,s114,s129,s131]) (.node 1 (.leaf [s0,s16,s27,s34,s47,s92,s129,s131]) (.leaf [s0,s16,s34,s71,s74,s85,s129,s131])))
private def rows8b7 : BT (List Nat) := (.node 1 (.leaf [s8,s16,s34,s47,s74,s85,s129,s131]) (.node 1 (.leaf [s8,s16,s34,s74,s85,s112,s129,s131]) (.leaf [s1,s16,s27,s59,s74,s85,s129,s131])))
private def rows8b8 : BT (List Nat) := (.node 1 (.leaf [s1,s16,s27,s34,s74,s114,s129,s131]) (.node 1 (.leaf [s1,s16,s27,s34,s47,s92,s129,s131]) (.leaf [s1,s16,s27,s34,s47,s85,s131,s168])))
private def rows8b9 : BT (List Nat) := (.node 1 (.leaf [s2,s16,s27,s59,s74,s85,s129,s131]) (.node 1 (.leaf [s2,s27,s34,s47,s74,s85,s129,s153]) (.leaf [s2,s16,s27,s34,s74,s114,s129,s131])))
private def rows8b10 : BT (List Nat) := (.node 1 (.leaf [s2,s16,s27,s34,s47,s74,s85,s139]) (.node 1 (.leaf [s2,s27,s34,s47,s74,s85,s131,s146]) (.leaf [s16,s27,s59,s74,s85,s129,s131,s148])))
private def rows8b11 : BT (List Nat) := (.node 1 (.leaf [s16,s27,s34,s74,s114,s129,s131,s148]) (.node 1 (.leaf [s16,s27,s34,s47,s92,s129,s131,s148]) (.leaf [s16,s27,s59,s74,s85,s107,s129,s131])))
private def rows8b12 : BT (List Nat) := (.node 1 (.leaf [s16,s27,s59,s74,s85,s129,s131,s171]) (.node 1 (.leaf [s16,s27,s59,s74,s85,s103,s129,s131]) (.leaf [s16,s27,s59,s74,s85,s129,s131,s168])))
private def rows8b13 : BT (List Nat) := (.node 1 (.leaf [s16,s27,s59,s74,s85,s92,s129,s131]) (.node 1 (.leaf [s16,s27,s32,s59,s74,s85,s129,s131]) (.leaf [s16,s27,s59,s74,s85,s129,s131,s146])))
private def rows8b14 : BT (List Nat) := (.node 1 (.leaf [s16,s27,s59,s74,s85,s105,s129,s131]) (.node 1 (.leaf [s16,s27,s59,s74,s85,s102,s129,s131]) (.leaf [s16,s27,s59,s74,s85,s129,s131,s150])))
private def rows8b15 : BT (List Nat) := (.node 1 (.leaf [s16,s27,s59,s74,s85,s129,s131,s139]) (.node 1 (.leaf [s16,s27,s59,s74,s85,s129,s131,s173]) (.leaf [s16,s27,s59,s74,s85,s129,s131,s169])))
private def rows8b16 : BT (List Nat) := (.node 1 (.leaf [s16,s27,s41,s47,s74,s85,s129,s131]) (.node 1 (.leaf [s16,s27,s35,s47,s74,s85,s129,s131]) (.leaf [s16,s27,s36,s47,s74,s85,s129,s131])))
private def rows8b17 : BT (List Nat) := (.node 1 (.leaf [s16,s27,s37,s47,s74,s85,s129,s131]) (.node 1 (.leaf [s16,s27,s42,s47,s74,s85,s129,s131]) (.leaf [s16,s27,s45,s47,s74,s85,s129,s131])))
private def rows8b18 : BT (List Nat) := (.node 1 (.leaf [s16,s27,s38,s47,s74,s85,s129,s131]) (.node 1 (.leaf [s16,s27,s47,s57,s74,s85,s129,s131]) (.leaf [s16,s27,s34,s54,s74,s85,s129,s131])))
private def rows8b19 : BT (List Nat) := (.node 1 (.leaf [s16,s27,s59,s71,s74,s85,s129,s131]) (.node 1 (.leaf [s16,s27,s34,s48,s74,s85,s129,s131]) (.leaf [s16,s27,s34,s49,s74,s85,s129,s131])))
private def rows8b20 : BT (List Nat) := (.node 1 (.leaf [s16,s27,s59,s74,s85,s129,s131,s160]) (.node 1 (.leaf [s16,s27,s34,s74,s85,s111,s129,s131]) (.leaf [s16,s27,s34,s55,s74,s85,s129,s131])))
private def rows8b21 : BT (List Nat) := (.node 1 (.leaf [s16,s27,s34,s50,s74,s85,s129,s131]) (.node 1 (.leaf [s16,s27,s59,s74,s85,s114,s129,s131]) (.leaf [s16,s27,s34,s52,s74,s85,s129,s131])))
private def rows8b22 : BT (List Nat) := (.node 1 (.leaf [s16,s27,s59,s74,s85,s112,s129,s131]) (.node 1 (.leaf [s16,s27,s34,s74,s85,s120,s129,s131]) (.leaf [s16,s27,s34,s53,s74,s85,s129,s131])))
private def rows8b23 : BT (List Nat) := (.node 1 (.leaf [s16,s27,s59,s69,s74,s85,s129,s131]) (.node 1 (.leaf [s16,s27,s34,s58,s74,s85,s129,s131]) (.leaf [s16,s27,s59,s74,s85,s129,s131,s162])))
private def rows8b24 : BT (List Nat) := (.node 1 (.leaf [s16,s27,s34,s74,s85,s121,s129,s131]) (.node 1 (.leaf [s16,s27,s34,s74,s85,s125,s129,s131]) (.leaf [s16,s27,s59,s67,s74,s85,s129,s131])))
private def rows8b25 : BT (List Nat) := (.node 1 (.leaf [s16,s27,s59,s74,s85,s129,s131,s157]) (.node 1 (.leaf [s16,s27,s59,s74,s85,s110,s129,s131]) (.leaf [s16,s27,s59,s66,s74,s85,s129,s131])))
private def rows8b26 : BT (List Nat) := (.node 1 (.leaf [s16,s27,s59,s74,s85,s129,s131,s158]) (.node 1 (.leaf [s16,s27,s59,s72,s74,s85,s129,s131]) (.leaf [s16,s27,s59,s74,s85,s129,s131,s161])))
private def rows8b27 : BT (List Nat) := (.node 1 (.leaf [s16,s27,s59,s74,s85,s121,s129,s131]) (.node 1 (.leaf [s16,s27,s59,s70,s74,s85,s129,s131]) (.leaf [s16,s27,s59,s74,s85,s129,s131,s164])))
private def rows8b28 : BT (List Nat) := (.node 1 (.leaf [s16,s27,s59,s74,s85,s122,s129,s131]) (.node 1 (.leaf [s16,s27,s59,s74,s85,s125,s129,s131]) (.leaf [s16,s27,s47,s59,s74,s85,s129,s150])))
private def rows8b29 : BT (List Nat) := (.node 1 (.leaf [s16,s27,s34,s74,s85,s114,s129,s150]) (.node 1 (.leaf [s16,s27,s34,s74,s85,s112,s129,s150]) (.leaf [s16,s27,s34,s59,s74,s85,s129,s150])))
private def rows8b30 : BT (List Nat) := (.node 1 (.leaf [s16,s27,s59,s74,s85,s129,s150]) (.node 1 (.leaf [s16,s27,s47,s59,s74,s85,s129,s139]) (.leaf [s16,s27,s34,s74,s85,s112,s129,s139])))
private def rows8b31 : BT (List Nat) := (.node 1 (.leaf [s16,s27,s34,s59,s74,s85,s129,s139]) (.node 1 (.leaf [s16,s27,s59,s74,s85,s129,s139]) (.leaf [s16,s27,s47,s59,s74,s85,s129,s153])))
private def rows8b32 : BT (List Nat) := (.node 1 (.leaf [s16,s27,s34,s74,s85,s112,s129,s153]) (.node 1 (.leaf [s16,s27,s59,s74,s85,s129,s153]) (.leaf [s27,s32,s47,s59,s74,s85,s129,s131])))
private def rows8b33 : BT (List Nat) := (.node 1 (.leaf [s27,s32,s34,s74,s85,s114,s129,s131]) (.node 1 (.leaf [s27,s32,s34,s74,s85,s112,s129,s131]) (.leaf [s27,s32,s34,s59,s74,s85,s129,s131])))
private def rows8b34 : BT (List Nat) := (.node 1 (.leaf [s27,s32,s59,s74,s85,s129,s131]) (.node 1 (.leaf [s27,s32,s34,s47,s74,s85,s129,s150]) (.leaf [s27,s32,s34,s47,s74,s85,s129,s139])))
private def rows8b35 : BT (List Nat) := (.node 1 (.leaf [s27,s32,s34,s47,s74,s85,s129,s153]) (.node 1 (.leaf [s27,s32,s34,s47,s74,s85,s129,s154]) (.leaf [s27,s34,s47,s74,s85,s105,s129,s153])))
private def rows8b36 : BT (List Nat) := (.node 1 (.leaf [s27,s34,s47,s74,s85,s102,s129,s153]) (.node 1 (.leaf [s27,s34,s47,s69,s74,s85,s129,s153]) (.leaf [s27,s34,s47,s66,s74,s85,s129,s153])))
private def rows8b37 : BT (List Nat) := (.node 1 (.leaf [s27,s32,s34,s47,s85,s92,s129,s131]) (.node 1 (.leaf [s16,s27,s34,s74,s107,s114,s129,s131]) (.leaf [s16,s27,s34,s74,s114,s129,s131,s171])))
private def rows8b38 : BT (List Nat) := (.node 1 (.leaf [s5,s16,s27,s34,s74,s114,s129,s131]) (.node 1 (.leaf [s16,s27,s34,s74,s103,s114,s129,s131]) (.leaf [s16,s27,s34,s74,s114,s129,s131,s168])))
private def rows8b39 : BT (List Nat) := (.node 1 (.leaf [s16,s27,s34,s74,s92,s114,s129,s131]) (.node 1 (.leaf [s16,s27,s34,s74,s92,s112,s129,s131]) (.leaf [s16,s27,s34,s74,s92,s120,s129,s131])))
private def rows8b40 : BT (List Nat) := (.node 1 (.leaf [s16,s27,s34,s59,s74,s92,s129,s131]) (.node 1 (.leaf [s16,s27,s59,s74,s92,s129,s131]) (.leaf [s16,s27,s34,s47,s74,s92,s129,s150])))
private def rows8b41 : BT (List Nat) := (.node 1 (.leaf [s16,s27,s34,s47,s74,s92,s129,s139]) (.node 1 (.leaf [s16,s27,s34,s47,s74,s92,s129,s153]) (.leaf [s16,s27,s32,s34,s74,s114,s129,s131])))
private def rows8b42 : BT (List Nat) := (.node 1 (.leaf [s16,s27,s34,s74,s114,s129,s131,s146]) (.node 1 (.leaf [s16,s27,s34,s74,s105,s114,s129,s131]) (.leaf [s16,s27,s34,s74,s102,s114,s129,s131])))
private def rows8b43 : BT (List Nat) := (.node 1 (.leaf [s16,s27,s34,s74,s114,s129,s131,s150]) (.node 1 (.leaf [s16,s27,s34,s74,s114,s129,s131,s173]) (.leaf [s16,s27,s34,s74,s114,s129,s131,s169])))
private def rows8b44 : BT (List Nat) := (.node 1 (.leaf [s16,s27,s34,s74,s114,s128,s129,s131]) (.node 1 (.leaf [s16,s27,s34,s74,s114,s129,s131,s179]) (.leaf [s16,s27,s34,s74,s112,s114,s129,s131])))
private def rows8b45 : BT (List Nat) := (.node 1 (.leaf [s16,s27,s34,s74,s114,s120,s129,s131]) (.node 1 (.leaf [s16,s27,s34,s74,s110,s114,s129,s131]) (.leaf [s16,s27,s59,s74,s114,s129,s131])))
private def rows8b46 : BT (List Nat) := (.node 1 (.leaf [s16,s27,s34,s74,s112,s120,s129,s131]) (.node 1 (.leaf [s16,s27,s34,s74,s112,s122,s129,s131]) (.leaf [s16,s27,s34,s74,s120,s129,s131])))
private def rows8b47 : BT (List Nat) := (.node 1 (.leaf [s16,s27,s59,s74,s122,s129,s131]) (.node 1 (.leaf [s16,s27,s59,s74,s125,s129,s131]) (.leaf [s16,s27,s34,s47,s74,s114,s129,s150])))
private def rows8b48 : BT (List Nat) := (.node 1 (.leaf [s16,s27,s34,s47,s74,s122,s129,s150]) (.node 1 (.leaf [s16,s27,s34,s74,s114,s129,s150]) (.leaf [s16,s27,s34,s74,s114,s129,s139])))
private def rows8b49 : BT (List Nat) := (.node 1 (.leaf [s16,s27,s34,s47,s74,s122,s129,s153]) (.node 1 (.leaf [s16,s27,s34,s74,s114,s129,s153]) (.leaf [s27,s32,s34,s74,s114,s129,s131])))
private def rows8b50 : BT (List Nat) := (.node 1 (.leaf [s16,s27,s34,s47,s92,s129,s150]) (.node 1 (.leaf [s16,s27,s34,s47,s92,s129,s139]) (.leaf [s16,s27,s34,s47,s92,s129,s153])))
private def rows8b51 : BT (List Nat) := (.node 1 (.leaf [s27,s32,s34,s47,s92,s129,s131]) (.node 1 (.leaf [s16,s27,s59,s74,s85,s139]) (.leaf [s16,s27,s34,s74,s114,s139])))
private def rows8b52 : BT (List Nat) := (.node 1 (.leaf [s16,s27,s34,s47,s92,s139]) (.leaf [s16,s34,s74,s114,s129,s150]))
private def refs8 : BT (List Nat) := (.node 78 (.node 39 (.node 18 (.node 9 (.node 3 rows8b0 (.node 3 rows8b1 rows8b2)) (.node 3 rows8b3 (.node 3 rows8b4 rows8b5))) (.node 9 (.node 3 rows8b6 (.node 3 rows8b7 rows8b8)) (.node 6 (.node 3 rows8b9 rows8b10) (.node 3 rows8b11 rows8b12)))) (.node 18 (.node 9 (.node 3 rows8b13 (.node 3 rows8b14 rows8b15)) (.node 3 rows8b16 (.node 3 rows8b17 rows8b18))) (.node 9 (.node 3 rows8b19 (.node 3 rows8b20 rows8b21)) (.node 6 (.node 3 rows8b22 rows8b23) (.node 3 rows8b24 rows8b25))))) (.node 39 (.node 18 (.node 9 (.node 3 rows8b26 (.node 3 rows8b27 rows8b28)) (.node 3 rows8b29 (.node 3 rows8b30 rows8b31))) (.node 9 (.node 3 rows8b32 (.node 3 rows8b33 rows8b34)) (.node 6 (.node 3 rows8b35 rows8b36) (.node 3 rows8b37 rows8b38)))) (.node 21 (.node 9 (.node 3 rows8b39 (.node 3 rows8b40 rows8b41)) (.node 6 (.node 3 rows8b42 rows8b43) (.node 3 rows8b44 rows8b45))) (.node 9 (.node 3 rows8b46 (.node 3 rows8b47 rows8b48)) (.node 6 (.node 3 rows8b49 rows8b50) (.node 3 rows8b51 rows8b52))))))
private def level8 : Layer := ⟨307,929,7,10,disp8,tags8,26,bad8,refs8⟩
private def disp9a0 : BT Nat := (.node 1 (.leaf 5626138624) (.node 1 (.leaf 1311240184132) (.leaf 2685664018589)))
private def disp9 : BT Nat := disp9a0
private def tags9a0 : BT Nat := (.node 4 (.node 2 (.node 1 (.leaf 38078432899389213) (.leaf 11408543390491941)) (.node 1 (.leaf 10366401820022272) (.leaf 14636707662057894))) (.node 2 (.node 1 (.leaf 16116591620201486) (.leaf 23686104494463003)) (.node 1 (.leaf 44268690784783048) (.node 1 (.leaf 25335038625226905) (.leaf 37572477902031)))))
private def tags9 : BT Nat := tags9a0
private def bad9 : BT Nat := .empty
private def rows9b0 : BT (List Nat) := (.node 1 (.leaf [s7,s16,s27,s34,s47,s74,s85,s129,s131]) (.node 1 (.leaf [s15,s16,s27,s34,s47,s74,s85,s129,s131]) (.leaf [s14,s16,s27,s34,s47,s74,s85,s129,s131])))
private def rows9b1 : BT (List Nat) := (.node 1 (.leaf [s0,s16,s27,s34,s47,s74,s85,s129,s131]) (.node 1 (.leaf [s1,s16,s27,s34,s47,s74,s85,s129,s131]) (.leaf [s2,s16,s27,s34,s47,s74,s85,s129,s131])))
private def rows9b2 : BT (List Nat) := (.node 1 (.leaf [s16,s27,s34,s47,s74,s85,s129,s131,s148]) (.node 1 (.leaf [s16,s27,s34,s47,s74,s85,s107,s129,s131]) (.leaf [s16,s27,s34,s47,s74,s85,s129,s131,s171])))
private def rows9b3 : BT (List Nat) := (.node 1 (.leaf [s16,s27,s34,s47,s74,s85,s103,s129,s131]) (.node 1 (.leaf [s16,s27,s34,s47,s74,s85,s129,s131,s168]) (.leaf [s16,s27,s34,s47,s74,s85,s92,s129,s131])))
private def rows9b4 : BT (List Nat) := (.node 1 (.leaf [s16,s27,s34,s47,s74,s85,s129,s131,s146]) (.node 1 (.leaf [s16,s27,s34,s47,s74,s85,s102,s129,s131]) (.leaf [s16,s27,s34,s47,s74,s85,s129,s131,s150])))
private def rows9b5 : BT (List Nat) := (.node 1 (.leaf [s16,s27,s34,s47,s74,s85,s129,s131,s173]) (.node 1 (.leaf [s16,s27,s47,s59,s74,s85,s129,s131]) (.leaf [s16,s27,s34,s74,s85,s114,s129,s131])))
private def rows9b6 : BT (List Nat) := (.node 1 (.leaf [s16,s27,s34,s74,s85,s112,s129,s131]) (.node 1 (.leaf [s16,s27,s34,s59,s74,s85,s129,s131]) (.leaf [s16,s27,s59,s74,s85,s129,s131])))
private def rows9b7 : BT (List Nat) := (.leaf [s16,s27,s34,s74,s114,s129,s131])
private def refs9 : BT (List Nat) := (.node 12 (.node 6 (.node 3 rows9b0 rows9b1) (.node 3 rows9b2 rows9b3)) (.node 6 (.node 3 rows9b4 rows9b5) (.node 3 rows9b6 rows9b7)))
private def level9 : Layer := ⟨23,71,6,7,disp9,tags9,0,bad9,refs9⟩

private abbrev W (p : Bool) := {_u : Unit // p = true}
private def seqW {p q : Bool} (previous : W p) (h : q = true) : W q := ⟨previous.1,h⟩
private noncomputable def firstW : W true := ⟨(),rfl⟩
private theorem dead3 (w : List Nat) : w ∈ btToList level3.rows → ¬live bopP uopP M60 3 w.toFinset := by
  simp [level3,refs3,btToList]
private def sound3 : ∀ ws, ws.Nodup → live bopP uopP M60 3 ws.toFinset → admissible symmetries fastWord 3 level3 ws = true := admissible_ok validSymmetries fast_eq dead3
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q4x0 : W (checks rows4b0 (stepF 3 (admissible symmetries fastWord 3 level3))) := seqW firstW (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q4x1 : W (checks rows4b1 (stepF 3 (admissible symmetries fastWord 3 level3))) := seqW q4x0 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q4x2 : W (checks rows4b2 (stepF 3 (admissible symmetries fastWord 3 level3))) := seqW q4x1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem check4 : checks refs4 (stepF 3 (admissible symmetries fastWord 3 level3)) = true := (check_node q4x0.2 (check_node q4x1.2 q4x2.2))
private theorem dead4 (w : List Nat) (hw : w ∈ btToList level4.rows) : ¬live bopP uopP M60 4 w.toFinset := reject check4 (advance sound3) hw
private def sound4 : ∀ ws, ws.Nodup → live bopP uopP M60 4 ws.toFinset → admissible symmetries fastWord 4 level4 ws = true := admissible_ok validSymmetries fast_eq dead4
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q5x0 : W (checks rows5b0 (stepF 4 (admissible symmetries fastWord 4 level4))) := seqW q4x2 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q5x1 : W (checks rows5b1 (stepF 4 (admissible symmetries fastWord 4 level4))) := seqW q5x0 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q5x2 : W (checks rows5b2 (stepF 4 (admissible symmetries fastWord 4 level4))) := seqW q5x1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q5x3 : W (checks rows5b3 (stepF 4 (admissible symmetries fastWord 4 level4))) := seqW q5x2 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q5x4 : W (checks rows5b4 (stepF 4 (admissible symmetries fastWord 4 level4))) := seqW q5x3 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q5x5 : W (checks rows5b5 (stepF 4 (admissible symmetries fastWord 4 level4))) := seqW q5x4 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q5x6 : W (checks rows5b6 (stepF 4 (admissible symmetries fastWord 4 level4))) := seqW q5x5 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q5x7 : W (checks rows5b7 (stepF 4 (admissible symmetries fastWord 4 level4))) := seqW q5x6 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q5x8 : W (checks rows5b8 (stepF 4 (admissible symmetries fastWord 4 level4))) := seqW q5x7 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q5x9 : W (checks rows5b9 (stepF 4 (admissible symmetries fastWord 4 level4))) := seqW q5x8 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q5x10 : W (checks rows5b10 (stepF 4 (admissible symmetries fastWord 4 level4))) := seqW q5x9 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q5x11 : W (checks rows5b11 (stepF 4 (admissible symmetries fastWord 4 level4))) := seqW q5x10 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q5x12 : W (checks rows5b12 (stepF 4 (admissible symmetries fastWord 4 level4))) := seqW q5x11 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q5x13 : W (checks rows5b13 (stepF 4 (admissible symmetries fastWord 4 level4))) := seqW q5x12 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q5x14 : W (checks rows5b14 (stepF 4 (admissible symmetries fastWord 4 level4))) := seqW q5x13 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q5x15 : W (checks rows5b15 (stepF 4 (admissible symmetries fastWord 4 level4))) := seqW q5x14 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q5x16 : W (checks rows5b16 (stepF 4 (admissible symmetries fastWord 4 level4))) := seqW q5x15 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q5x17 : W (checks rows5b17 (stepF 4 (admissible symmetries fastWord 4 level4))) := seqW q5x16 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q5x18 : W (checks rows5b18 (stepF 4 (admissible symmetries fastWord 4 level4))) := seqW q5x17 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q5x19 : W (checks rows5b19 (stepF 4 (admissible symmetries fastWord 4 level4))) := seqW q5x18 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q5x20 : W (checks rows5b20 (stepF 4 (admissible symmetries fastWord 4 level4))) := seqW q5x19 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q5x21 : W (checks rows5b21 (stepF 4 (admissible symmetries fastWord 4 level4))) := seqW q5x20 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q5x22 : W (checks rows5b22 (stepF 4 (admissible symmetries fastWord 4 level4))) := seqW q5x21 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q5x23 : W (checks rows5b23 (stepF 4 (admissible symmetries fastWord 4 level4))) := seqW q5x22 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q5x24 : W (checks rows5b24 (stepF 4 (admissible symmetries fastWord 4 level4))) := seqW q5x23 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q5x25 : W (checks rows5b25 (stepF 4 (admissible symmetries fastWord 4 level4))) := seqW q5x24 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q5x26 : W (checks rows5b26 (stepF 4 (admissible symmetries fastWord 4 level4))) := seqW q5x25 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q5x27 : W (checks rows5b27 (stepF 4 (admissible symmetries fastWord 4 level4))) := seqW q5x26 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem check5 : checks refs5 (stepF 4 (admissible symmetries fastWord 4 level4)) = true := (check_node (check_node (check_node (check_node q5x0.2 (check_node q5x1.2 q5x2.2)) (check_node (check_node q5x3.2 q5x4.2) (check_node q5x5.2 q5x6.2))) (check_node (check_node q5x7.2 (check_node q5x8.2 q5x9.2)) (check_node (check_node q5x10.2 q5x11.2) (check_node q5x12.2 q5x13.2)))) (check_node (check_node (check_node q5x14.2 (check_node q5x15.2 q5x16.2)) (check_node (check_node q5x17.2 q5x18.2) (check_node q5x19.2 q5x20.2))) (check_node (check_node q5x21.2 (check_node q5x22.2 q5x23.2)) (check_node (check_node q5x24.2 q5x25.2) (check_node q5x26.2 q5x27.2)))))
private theorem dead5 (w : List Nat) (hw : w ∈ btToList level5.rows) : ¬live bopP uopP M60 5 w.toFinset := reject check5 (advance sound4) hw
private def sound5 : ∀ ws, ws.Nodup → live bopP uopP M60 5 ws.toFinset → admissible symmetries fastWord 5 level5 ws = true := admissible_ok validSymmetries fast_eq dead5
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q6x0 : W (checks rows6b0 (stepF 5 (admissible symmetries fastWord 5 level5))) := seqW q5x27 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q6x1 : W (checks rows6b1 (stepF 5 (admissible symmetries fastWord 5 level5))) := seqW q6x0 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q6x2 : W (checks rows6b2 (stepF 5 (admissible symmetries fastWord 5 level5))) := seqW q6x1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q6x3 : W (checks rows6b3 (stepF 5 (admissible symmetries fastWord 5 level5))) := seqW q6x2 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q6x4 : W (checks rows6b4 (stepF 5 (admissible symmetries fastWord 5 level5))) := seqW q6x3 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q6x5 : W (checks rows6b5 (stepF 5 (admissible symmetries fastWord 5 level5))) := seqW q6x4 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q6x6 : W (checks rows6b6 (stepF 5 (admissible symmetries fastWord 5 level5))) := seqW q6x5 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q6x7 : W (checks rows6b7 (stepF 5 (admissible symmetries fastWord 5 level5))) := seqW q6x6 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q6x8 : W (checks rows6b8 (stepF 5 (admissible symmetries fastWord 5 level5))) := seqW q6x7 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q6x9 : W (checks rows6b9 (stepF 5 (admissible symmetries fastWord 5 level5))) := seqW q6x8 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q6x10 : W (checks rows6b10 (stepF 5 (admissible symmetries fastWord 5 level5))) := seqW q6x9 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q6x11 : W (checks rows6b11 (stepF 5 (admissible symmetries fastWord 5 level5))) := seqW q6x10 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q6x12 : W (checks rows6b12 (stepF 5 (admissible symmetries fastWord 5 level5))) := seqW q6x11 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q6x13 : W (checks rows6b13 (stepF 5 (admissible symmetries fastWord 5 level5))) := seqW q6x12 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q6x14 : W (checks rows6b14 (stepF 5 (admissible symmetries fastWord 5 level5))) := seqW q6x13 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q6x15 : W (checks rows6b15 (stepF 5 (admissible symmetries fastWord 5 level5))) := seqW q6x14 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q6x16 : W (checks rows6b16 (stepF 5 (admissible symmetries fastWord 5 level5))) := seqW q6x15 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q6x17 : W (checks rows6b17 (stepF 5 (admissible symmetries fastWord 5 level5))) := seqW q6x16 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q6x18 : W (checks rows6b18 (stepF 5 (admissible symmetries fastWord 5 level5))) := seqW q6x17 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q6x19 : W (checks rows6b19 (stepF 5 (admissible symmetries fastWord 5 level5))) := seqW q6x18 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q6x20 : W (checks rows6b20 (stepF 5 (admissible symmetries fastWord 5 level5))) := seqW q6x19 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q6x21 : W (checks rows6b21 (stepF 5 (admissible symmetries fastWord 5 level5))) := seqW q6x20 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q6x22 : W (checks rows6b22 (stepF 5 (admissible symmetries fastWord 5 level5))) := seqW q6x21 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q6x23 : W (checks rows6b23 (stepF 5 (admissible symmetries fastWord 5 level5))) := seqW q6x22 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q6x24 : W (checks rows6b24 (stepF 5 (admissible symmetries fastWord 5 level5))) := seqW q6x23 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q6x25 : W (checks rows6b25 (stepF 5 (admissible symmetries fastWord 5 level5))) := seqW q6x24 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q6x26 : W (checks rows6b26 (stepF 5 (admissible symmetries fastWord 5 level5))) := seqW q6x25 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q6x27 : W (checks rows6b27 (stepF 5 (admissible symmetries fastWord 5 level5))) := seqW q6x26 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q6x28 : W (checks rows6b28 (stepF 5 (admissible symmetries fastWord 5 level5))) := seqW q6x27 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q6x29 : W (checks rows6b29 (stepF 5 (admissible symmetries fastWord 5 level5))) := seqW q6x28 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q6x30 : W (checks rows6b30 (stepF 5 (admissible symmetries fastWord 5 level5))) := seqW q6x29 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q6x31 : W (checks rows6b31 (stepF 5 (admissible symmetries fastWord 5 level5))) := seqW q6x30 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q6x32 : W (checks rows6b32 (stepF 5 (admissible symmetries fastWord 5 level5))) := seqW q6x31 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q6x33 : W (checks rows6b33 (stepF 5 (admissible symmetries fastWord 5 level5))) := seqW q6x32 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q6x34 : W (checks rows6b34 (stepF 5 (admissible symmetries fastWord 5 level5))) := seqW q6x33 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q6x35 : W (checks rows6b35 (stepF 5 (admissible symmetries fastWord 5 level5))) := seqW q6x34 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q6x36 : W (checks rows6b36 (stepF 5 (admissible symmetries fastWord 5 level5))) := seqW q6x35 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q6x37 : W (checks rows6b37 (stepF 5 (admissible symmetries fastWord 5 level5))) := seqW q6x36 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q6x38 : W (checks rows6b38 (stepF 5 (admissible symmetries fastWord 5 level5))) := seqW q6x37 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q6x39 : W (checks rows6b39 (stepF 5 (admissible symmetries fastWord 5 level5))) := seqW q6x38 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q6x40 : W (checks rows6b40 (stepF 5 (admissible symmetries fastWord 5 level5))) := seqW q6x39 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q6x41 : W (checks rows6b41 (stepF 5 (admissible symmetries fastWord 5 level5))) := seqW q6x40 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q6x42 : W (checks rows6b42 (stepF 5 (admissible symmetries fastWord 5 level5))) := seqW q6x41 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q6x43 : W (checks rows6b43 (stepF 5 (admissible symmetries fastWord 5 level5))) := seqW q6x42 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q6x44 : W (checks rows6b44 (stepF 5 (admissible symmetries fastWord 5 level5))) := seqW q6x43 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q6x45 : W (checks rows6b45 (stepF 5 (admissible symmetries fastWord 5 level5))) := seqW q6x44 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q6x46 : W (checks rows6b46 (stepF 5 (admissible symmetries fastWord 5 level5))) := seqW q6x45 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q6x47 : W (checks rows6b47 (stepF 5 (admissible symmetries fastWord 5 level5))) := seqW q6x46 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q6x48 : W (checks rows6b48 (stepF 5 (admissible symmetries fastWord 5 level5))) := seqW q6x47 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q6x49 : W (checks rows6b49 (stepF 5 (admissible symmetries fastWord 5 level5))) := seqW q6x48 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q6x50 : W (checks rows6b50 (stepF 5 (admissible symmetries fastWord 5 level5))) := seqW q6x49 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q6x51 : W (checks rows6b51 (stepF 5 (admissible symmetries fastWord 5 level5))) := seqW q6x50 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q6x52 : W (checks rows6b52 (stepF 5 (admissible symmetries fastWord 5 level5))) := seqW q6x51 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q6x53 : W (checks rows6b53 (stepF 5 (admissible symmetries fastWord 5 level5))) := seqW q6x52 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q6x54 : W (checks rows6b54 (stepF 5 (admissible symmetries fastWord 5 level5))) := seqW q6x53 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q6x55 : W (checks rows6b55 (stepF 5 (admissible symmetries fastWord 5 level5))) := seqW q6x54 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q6x56 : W (checks rows6b56 (stepF 5 (admissible symmetries fastWord 5 level5))) := seqW q6x55 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q6x57 : W (checks rows6b57 (stepF 5 (admissible symmetries fastWord 5 level5))) := seqW q6x56 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q6x58 : W (checks rows6b58 (stepF 5 (admissible symmetries fastWord 5 level5))) := seqW q6x57 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q6x59 : W (checks rows6b59 (stepF 5 (admissible symmetries fastWord 5 level5))) := seqW q6x58 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q6x60 : W (checks rows6b60 (stepF 5 (admissible symmetries fastWord 5 level5))) := seqW q6x59 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q6x61 : W (checks rows6b61 (stepF 5 (admissible symmetries fastWord 5 level5))) := seqW q6x60 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q6x62 : W (checks rows6b62 (stepF 5 (admissible symmetries fastWord 5 level5))) := seqW q6x61 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q6x63 : W (checks rows6b63 (stepF 5 (admissible symmetries fastWord 5 level5))) := seqW q6x62 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q6x64 : W (checks rows6b64 (stepF 5 (admissible symmetries fastWord 5 level5))) := seqW q6x63 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q6x65 : W (checks rows6b65 (stepF 5 (admissible symmetries fastWord 5 level5))) := seqW q6x64 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q6x66 : W (checks rows6b66 (stepF 5 (admissible symmetries fastWord 5 level5))) := seqW q6x65 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q6x67 : W (checks rows6b67 (stepF 5 (admissible symmetries fastWord 5 level5))) := seqW q6x66 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q6x68 : W (checks rows6b68 (stepF 5 (admissible symmetries fastWord 5 level5))) := seqW q6x67 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q6x69 : W (checks rows6b69 (stepF 5 (admissible symmetries fastWord 5 level5))) := seqW q6x68 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q6x70 : W (checks rows6b70 (stepF 5 (admissible symmetries fastWord 5 level5))) := seqW q6x69 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q6x71 : W (checks rows6b71 (stepF 5 (admissible symmetries fastWord 5 level5))) := seqW q6x70 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q6x72 : W (checks rows6b72 (stepF 5 (admissible symmetries fastWord 5 level5))) := seqW q6x71 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q6x73 : W (checks rows6b73 (stepF 5 (admissible symmetries fastWord 5 level5))) := seqW q6x72 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q6x74 : W (checks rows6b74 (stepF 5 (admissible symmetries fastWord 5 level5))) := seqW q6x73 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q6x75 : W (checks rows6b75 (stepF 5 (admissible symmetries fastWord 5 level5))) := seqW q6x74 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q6x76 : W (checks rows6b76 (stepF 5 (admissible symmetries fastWord 5 level5))) := seqW q6x75 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q6x77 : W (checks rows6b77 (stepF 5 (admissible symmetries fastWord 5 level5))) := seqW q6x76 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q6x78 : W (checks rows6b78 (stepF 5 (admissible symmetries fastWord 5 level5))) := seqW q6x77 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q6x79 : W (checks rows6b79 (stepF 5 (admissible symmetries fastWord 5 level5))) := seqW q6x78 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q6x80 : W (checks rows6b80 (stepF 5 (admissible symmetries fastWord 5 level5))) := seqW q6x79 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q6x81 : W (checks rows6b81 (stepF 5 (admissible symmetries fastWord 5 level5))) := seqW q6x80 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q6x82 : W (checks rows6b82 (stepF 5 (admissible symmetries fastWord 5 level5))) := seqW q6x81 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q6x83 : W (checks rows6b83 (stepF 5 (admissible symmetries fastWord 5 level5))) := seqW q6x82 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q6x84 : W (checks rows6b84 (stepF 5 (admissible symmetries fastWord 5 level5))) := seqW q6x83 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q6x85 : W (checks rows6b85 (stepF 5 (admissible symmetries fastWord 5 level5))) := seqW q6x84 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q6x86 : W (checks rows6b86 (stepF 5 (admissible symmetries fastWord 5 level5))) := seqW q6x85 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q6x87 : W (checks rows6b87 (stepF 5 (admissible symmetries fastWord 5 level5))) := seqW q6x86 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q6x88 : W (checks rows6b88 (stepF 5 (admissible symmetries fastWord 5 level5))) := seqW q6x87 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q6x89 : W (checks rows6b89 (stepF 5 (admissible symmetries fastWord 5 level5))) := seqW q6x88 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q6x90 : W (checks rows6b90 (stepF 5 (admissible symmetries fastWord 5 level5))) := seqW q6x89 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q6x91 : W (checks rows6b91 (stepF 5 (admissible symmetries fastWord 5 level5))) := seqW q6x90 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q6x92 : W (checks rows6b92 (stepF 5 (admissible symmetries fastWord 5 level5))) := seqW q6x91 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q6x93 : W (checks rows6b93 (stepF 5 (admissible symmetries fastWord 5 level5))) := seqW q6x92 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q6x94 : W (checks rows6b94 (stepF 5 (admissible symmetries fastWord 5 level5))) := seqW q6x93 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q6x95 : W (checks rows6b95 (stepF 5 (admissible symmetries fastWord 5 level5))) := seqW q6x94 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q6x96 : W (checks rows6b96 (stepF 5 (admissible symmetries fastWord 5 level5))) := seqW q6x95 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q6x97 : W (checks rows6b97 (stepF 5 (admissible symmetries fastWord 5 level5))) := seqW q6x96 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q6x98 : W (checks rows6b98 (stepF 5 (admissible symmetries fastWord 5 level5))) := seqW q6x97 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q6x99 : W (checks rows6b99 (stepF 5 (admissible symmetries fastWord 5 level5))) := seqW q6x98 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q6x100 : W (checks rows6b100 (stepF 5 (admissible symmetries fastWord 5 level5))) := seqW q6x99 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q6x101 : W (checks rows6b101 (stepF 5 (admissible symmetries fastWord 5 level5))) := seqW q6x100 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q6x102 : W (checks rows6b102 (stepF 5 (admissible symmetries fastWord 5 level5))) := seqW q6x101 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q6x103 : W (checks rows6b103 (stepF 5 (admissible symmetries fastWord 5 level5))) := seqW q6x102 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q6x104 : W (checks rows6b104 (stepF 5 (admissible symmetries fastWord 5 level5))) := seqW q6x103 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem check6 : checks refs6 (stepF 5 (admissible symmetries fastWord 5 level5)) = true := (check_node (check_node (check_node (check_node (check_node (check_node q6x0.2 (check_node q6x1.2 q6x2.2)) (check_node q6x3.2 (check_node q6x4.2 q6x5.2))) (check_node (check_node q6x6.2 (check_node q6x7.2 q6x8.2)) (check_node (check_node q6x9.2 q6x10.2) (check_node q6x11.2 q6x12.2)))) (check_node (check_node (check_node q6x13.2 (check_node q6x14.2 q6x15.2)) (check_node q6x16.2 (check_node q6x17.2 q6x18.2))) (check_node (check_node q6x19.2 (check_node q6x20.2 q6x21.2)) (check_node (check_node q6x22.2 q6x23.2) (check_node q6x24.2 q6x25.2))))) (check_node (check_node (check_node (check_node q6x26.2 (check_node q6x27.2 q6x28.2)) (check_node q6x29.2 (check_node q6x30.2 q6x31.2))) (check_node (check_node q6x32.2 (check_node q6x33.2 q6x34.2)) (check_node (check_node q6x35.2 q6x36.2) (check_node q6x37.2 q6x38.2)))) (check_node (check_node (check_node q6x39.2 (check_node q6x40.2 q6x41.2)) (check_node q6x42.2 (check_node q6x43.2 q6x44.2))) (check_node (check_node q6x45.2 (check_node q6x46.2 q6x47.2)) (check_node (check_node q6x48.2 q6x49.2) (check_node q6x50.2 q6x51.2)))))) (check_node (check_node (check_node (check_node (check_node q6x52.2 (check_node q6x53.2 q6x54.2)) (check_node q6x55.2 (check_node q6x56.2 q6x57.2))) (check_node (check_node q6x58.2 (check_node q6x59.2 q6x60.2)) (check_node (check_node q6x61.2 q6x62.2) (check_node q6x63.2 q6x64.2)))) (check_node (check_node (check_node q6x65.2 (check_node q6x66.2 q6x67.2)) (check_node q6x68.2 (check_node q6x69.2 q6x70.2))) (check_node (check_node q6x71.2 (check_node q6x72.2 q6x73.2)) (check_node (check_node q6x74.2 q6x75.2) (check_node q6x76.2 q6x77.2))))) (check_node (check_node (check_node (check_node q6x78.2 (check_node q6x79.2 q6x80.2)) (check_node q6x81.2 (check_node q6x82.2 q6x83.2))) (check_node (check_node q6x84.2 (check_node q6x85.2 q6x86.2)) (check_node (check_node q6x87.2 q6x88.2) (check_node q6x89.2 q6x90.2)))) (check_node (check_node (check_node q6x91.2 (check_node q6x92.2 q6x93.2)) (check_node (check_node q6x94.2 q6x95.2) (check_node q6x96.2 q6x97.2))) (check_node (check_node q6x98.2 (check_node q6x99.2 q6x100.2)) (check_node (check_node q6x101.2 q6x102.2) (check_node q6x103.2 q6x104.2)))))))
private theorem dead6 (w : List Nat) (hw : w ∈ btToList level6.rows) : ¬live bopP uopP M60 6 w.toFinset := reject check6 (advance sound5) hw
private def sound6 : ∀ ws, ws.Nodup → live bopP uopP M60 6 ws.toFinset → admissible symmetries fastWord 6 level6 ws = true := admissible_ok validSymmetries fast_eq dead6
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q7x0 : W (checks rows7b0 (stepF 6 (admissible symmetries fastWord 6 level6))) := seqW q6x104 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q7x1 : W (checks rows7b1 (stepF 6 (admissible symmetries fastWord 6 level6))) := seqW q7x0 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q7x2 : W (checks rows7b2 (stepF 6 (admissible symmetries fastWord 6 level6))) := seqW q7x1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q7x3 : W (checks rows7b3 (stepF 6 (admissible symmetries fastWord 6 level6))) := seqW q7x2 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q7x4 : W (checks rows7b4 (stepF 6 (admissible symmetries fastWord 6 level6))) := seqW q7x3 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q7x5 : W (checks rows7b5 (stepF 6 (admissible symmetries fastWord 6 level6))) := seqW q7x4 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q7x6 : W (checks rows7b6 (stepF 6 (admissible symmetries fastWord 6 level6))) := seqW q7x5 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q7x7 : W (checks rows7b7 (stepF 6 (admissible symmetries fastWord 6 level6))) := seqW q7x6 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q7x8 : W (checks rows7b8 (stepF 6 (admissible symmetries fastWord 6 level6))) := seqW q7x7 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q7x9 : W (checks rows7b9 (stepF 6 (admissible symmetries fastWord 6 level6))) := seqW q7x8 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q7x10 : W (checks rows7b10 (stepF 6 (admissible symmetries fastWord 6 level6))) := seqW q7x9 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q7x11 : W (checks rows7b11 (stepF 6 (admissible symmetries fastWord 6 level6))) := seqW q7x10 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q7x12 : W (checks rows7b12 (stepF 6 (admissible symmetries fastWord 6 level6))) := seqW q7x11 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q7x13 : W (checks rows7b13 (stepF 6 (admissible symmetries fastWord 6 level6))) := seqW q7x12 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q7x14 : W (checks rows7b14 (stepF 6 (admissible symmetries fastWord 6 level6))) := seqW q7x13 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q7x15 : W (checks rows7b15 (stepF 6 (admissible symmetries fastWord 6 level6))) := seqW q7x14 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q7x16 : W (checks rows7b16 (stepF 6 (admissible symmetries fastWord 6 level6))) := seqW q7x15 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q7x17 : W (checks rows7b17 (stepF 6 (admissible symmetries fastWord 6 level6))) := seqW q7x16 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q7x18 : W (checks rows7b18 (stepF 6 (admissible symmetries fastWord 6 level6))) := seqW q7x17 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q7x19 : W (checks rows7b19 (stepF 6 (admissible symmetries fastWord 6 level6))) := seqW q7x18 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q7x20 : W (checks rows7b20 (stepF 6 (admissible symmetries fastWord 6 level6))) := seqW q7x19 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q7x21 : W (checks rows7b21 (stepF 6 (admissible symmetries fastWord 6 level6))) := seqW q7x20 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q7x22 : W (checks rows7b22 (stepF 6 (admissible symmetries fastWord 6 level6))) := seqW q7x21 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q7x23 : W (checks rows7b23 (stepF 6 (admissible symmetries fastWord 6 level6))) := seqW q7x22 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q7x24 : W (checks rows7b24 (stepF 6 (admissible symmetries fastWord 6 level6))) := seqW q7x23 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q7x25 : W (checks rows7b25 (stepF 6 (admissible symmetries fastWord 6 level6))) := seqW q7x24 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q7x26 : W (checks rows7b26 (stepF 6 (admissible symmetries fastWord 6 level6))) := seqW q7x25 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q7x27 : W (checks rows7b27 (stepF 6 (admissible symmetries fastWord 6 level6))) := seqW q7x26 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q7x28 : W (checks rows7b28 (stepF 6 (admissible symmetries fastWord 6 level6))) := seqW q7x27 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q7x29 : W (checks rows7b29 (stepF 6 (admissible symmetries fastWord 6 level6))) := seqW q7x28 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q7x30 : W (checks rows7b30 (stepF 6 (admissible symmetries fastWord 6 level6))) := seqW q7x29 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q7x31 : W (checks rows7b31 (stepF 6 (admissible symmetries fastWord 6 level6))) := seqW q7x30 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q7x32 : W (checks rows7b32 (stepF 6 (admissible symmetries fastWord 6 level6))) := seqW q7x31 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q7x33 : W (checks rows7b33 (stepF 6 (admissible symmetries fastWord 6 level6))) := seqW q7x32 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q7x34 : W (checks rows7b34 (stepF 6 (admissible symmetries fastWord 6 level6))) := seqW q7x33 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q7x35 : W (checks rows7b35 (stepF 6 (admissible symmetries fastWord 6 level6))) := seqW q7x34 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q7x36 : W (checks rows7b36 (stepF 6 (admissible symmetries fastWord 6 level6))) := seqW q7x35 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q7x37 : W (checks rows7b37 (stepF 6 (admissible symmetries fastWord 6 level6))) := seqW q7x36 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q7x38 : W (checks rows7b38 (stepF 6 (admissible symmetries fastWord 6 level6))) := seqW q7x37 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q7x39 : W (checks rows7b39 (stepF 6 (admissible symmetries fastWord 6 level6))) := seqW q7x38 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q7x40 : W (checks rows7b40 (stepF 6 (admissible symmetries fastWord 6 level6))) := seqW q7x39 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q7x41 : W (checks rows7b41 (stepF 6 (admissible symmetries fastWord 6 level6))) := seqW q7x40 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q7x42 : W (checks rows7b42 (stepF 6 (admissible symmetries fastWord 6 level6))) := seqW q7x41 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q7x43 : W (checks rows7b43 (stepF 6 (admissible symmetries fastWord 6 level6))) := seqW q7x42 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q7x44 : W (checks rows7b44 (stepF 6 (admissible symmetries fastWord 6 level6))) := seqW q7x43 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q7x45 : W (checks rows7b45 (stepF 6 (admissible symmetries fastWord 6 level6))) := seqW q7x44 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q7x46 : W (checks rows7b46 (stepF 6 (admissible symmetries fastWord 6 level6))) := seqW q7x45 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q7x47 : W (checks rows7b47 (stepF 6 (admissible symmetries fastWord 6 level6))) := seqW q7x46 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q7x48 : W (checks rows7b48 (stepF 6 (admissible symmetries fastWord 6 level6))) := seqW q7x47 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q7x49 : W (checks rows7b49 (stepF 6 (admissible symmetries fastWord 6 level6))) := seqW q7x48 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q7x50 : W (checks rows7b50 (stepF 6 (admissible symmetries fastWord 6 level6))) := seqW q7x49 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q7x51 : W (checks rows7b51 (stepF 6 (admissible symmetries fastWord 6 level6))) := seqW q7x50 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q7x52 : W (checks rows7b52 (stepF 6 (admissible symmetries fastWord 6 level6))) := seqW q7x51 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q7x53 : W (checks rows7b53 (stepF 6 (admissible symmetries fastWord 6 level6))) := seqW q7x52 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q7x54 : W (checks rows7b54 (stepF 6 (admissible symmetries fastWord 6 level6))) := seqW q7x53 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q7x55 : W (checks rows7b55 (stepF 6 (admissible symmetries fastWord 6 level6))) := seqW q7x54 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q7x56 : W (checks rows7b56 (stepF 6 (admissible symmetries fastWord 6 level6))) := seqW q7x55 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q7x57 : W (checks rows7b57 (stepF 6 (admissible symmetries fastWord 6 level6))) := seqW q7x56 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q7x58 : W (checks rows7b58 (stepF 6 (admissible symmetries fastWord 6 level6))) := seqW q7x57 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q7x59 : W (checks rows7b59 (stepF 6 (admissible symmetries fastWord 6 level6))) := seqW q7x58 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q7x60 : W (checks rows7b60 (stepF 6 (admissible symmetries fastWord 6 level6))) := seqW q7x59 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q7x61 : W (checks rows7b61 (stepF 6 (admissible symmetries fastWord 6 level6))) := seqW q7x60 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q7x62 : W (checks rows7b62 (stepF 6 (admissible symmetries fastWord 6 level6))) := seqW q7x61 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q7x63 : W (checks rows7b63 (stepF 6 (admissible symmetries fastWord 6 level6))) := seqW q7x62 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q7x64 : W (checks rows7b64 (stepF 6 (admissible symmetries fastWord 6 level6))) := seqW q7x63 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q7x65 : W (checks rows7b65 (stepF 6 (admissible symmetries fastWord 6 level6))) := seqW q7x64 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q7x66 : W (checks rows7b66 (stepF 6 (admissible symmetries fastWord 6 level6))) := seqW q7x65 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q7x67 : W (checks rows7b67 (stepF 6 (admissible symmetries fastWord 6 level6))) := seqW q7x66 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q7x68 : W (checks rows7b68 (stepF 6 (admissible symmetries fastWord 6 level6))) := seqW q7x67 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q7x69 : W (checks rows7b69 (stepF 6 (admissible symmetries fastWord 6 level6))) := seqW q7x68 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q7x70 : W (checks rows7b70 (stepF 6 (admissible symmetries fastWord 6 level6))) := seqW q7x69 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q7x71 : W (checks rows7b71 (stepF 6 (admissible symmetries fastWord 6 level6))) := seqW q7x70 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q7x72 : W (checks rows7b72 (stepF 6 (admissible symmetries fastWord 6 level6))) := seqW q7x71 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q7x73 : W (checks rows7b73 (stepF 6 (admissible symmetries fastWord 6 level6))) := seqW q7x72 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q7x74 : W (checks rows7b74 (stepF 6 (admissible symmetries fastWord 6 level6))) := seqW q7x73 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q7x75 : W (checks rows7b75 (stepF 6 (admissible symmetries fastWord 6 level6))) := seqW q7x74 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q7x76 : W (checks rows7b76 (stepF 6 (admissible symmetries fastWord 6 level6))) := seqW q7x75 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q7x77 : W (checks rows7b77 (stepF 6 (admissible symmetries fastWord 6 level6))) := seqW q7x76 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q7x78 : W (checks rows7b78 (stepF 6 (admissible symmetries fastWord 6 level6))) := seqW q7x77 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q7x79 : W (checks rows7b79 (stepF 6 (admissible symmetries fastWord 6 level6))) := seqW q7x78 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q7x80 : W (checks rows7b80 (stepF 6 (admissible symmetries fastWord 6 level6))) := seqW q7x79 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q7x81 : W (checks rows7b81 (stepF 6 (admissible symmetries fastWord 6 level6))) := seqW q7x80 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q7x82 : W (checks rows7b82 (stepF 6 (admissible symmetries fastWord 6 level6))) := seqW q7x81 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q7x83 : W (checks rows7b83 (stepF 6 (admissible symmetries fastWord 6 level6))) := seqW q7x82 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q7x84 : W (checks rows7b84 (stepF 6 (admissible symmetries fastWord 6 level6))) := seqW q7x83 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q7x85 : W (checks rows7b85 (stepF 6 (admissible symmetries fastWord 6 level6))) := seqW q7x84 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q7x86 : W (checks rows7b86 (stepF 6 (admissible symmetries fastWord 6 level6))) := seqW q7x85 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q7x87 : W (checks rows7b87 (stepF 6 (admissible symmetries fastWord 6 level6))) := seqW q7x86 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q7x88 : W (checks rows7b88 (stepF 6 (admissible symmetries fastWord 6 level6))) := seqW q7x87 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q7x89 : W (checks rows7b89 (stepF 6 (admissible symmetries fastWord 6 level6))) := seqW q7x88 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q7x90 : W (checks rows7b90 (stepF 6 (admissible symmetries fastWord 6 level6))) := seqW q7x89 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q7x91 : W (checks rows7b91 (stepF 6 (admissible symmetries fastWord 6 level6))) := seqW q7x90 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q7x92 : W (checks rows7b92 (stepF 6 (admissible symmetries fastWord 6 level6))) := seqW q7x91 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q7x93 : W (checks rows7b93 (stepF 6 (admissible symmetries fastWord 6 level6))) := seqW q7x92 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q7x94 : W (checks rows7b94 (stepF 6 (admissible symmetries fastWord 6 level6))) := seqW q7x93 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q7x95 : W (checks rows7b95 (stepF 6 (admissible symmetries fastWord 6 level6))) := seqW q7x94 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q7x96 : W (checks rows7b96 (stepF 6 (admissible symmetries fastWord 6 level6))) := seqW q7x95 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q7x97 : W (checks rows7b97 (stepF 6 (admissible symmetries fastWord 6 level6))) := seqW q7x96 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q7x98 : W (checks rows7b98 (stepF 6 (admissible symmetries fastWord 6 level6))) := seqW q7x97 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q7x99 : W (checks rows7b99 (stepF 6 (admissible symmetries fastWord 6 level6))) := seqW q7x98 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q7x100 : W (checks rows7b100 (stepF 6 (admissible symmetries fastWord 6 level6))) := seqW q7x99 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q7x101 : W (checks rows7b101 (stepF 6 (admissible symmetries fastWord 6 level6))) := seqW q7x100 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q7x102 : W (checks rows7b102 (stepF 6 (admissible symmetries fastWord 6 level6))) := seqW q7x101 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q7x103 : W (checks rows7b103 (stepF 6 (admissible symmetries fastWord 6 level6))) := seqW q7x102 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q7x104 : W (checks rows7b104 (stepF 6 (admissible symmetries fastWord 6 level6))) := seqW q7x103 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q7x105 : W (checks rows7b105 (stepF 6 (admissible symmetries fastWord 6 level6))) := seqW q7x104 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q7x106 : W (checks rows7b106 (stepF 6 (admissible symmetries fastWord 6 level6))) := seqW q7x105 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q7x107 : W (checks rows7b107 (stepF 6 (admissible symmetries fastWord 6 level6))) := seqW q7x106 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q7x108 : W (checks rows7b108 (stepF 6 (admissible symmetries fastWord 6 level6))) := seqW q7x107 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q7x109 : W (checks rows7b109 (stepF 6 (admissible symmetries fastWord 6 level6))) := seqW q7x108 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q7x110 : W (checks rows7b110 (stepF 6 (admissible symmetries fastWord 6 level6))) := seqW q7x109 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q7x111 : W (checks rows7b111 (stepF 6 (admissible symmetries fastWord 6 level6))) := seqW q7x110 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q7x112 : W (checks rows7b112 (stepF 6 (admissible symmetries fastWord 6 level6))) := seqW q7x111 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q7x113 : W (checks rows7b113 (stepF 6 (admissible symmetries fastWord 6 level6))) := seqW q7x112 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q7x114 : W (checks rows7b114 (stepF 6 (admissible symmetries fastWord 6 level6))) := seqW q7x113 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q7x115 : W (checks rows7b115 (stepF 6 (admissible symmetries fastWord 6 level6))) := seqW q7x114 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q7x116 : W (checks rows7b116 (stepF 6 (admissible symmetries fastWord 6 level6))) := seqW q7x115 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q7x117 : W (checks rows7b117 (stepF 6 (admissible symmetries fastWord 6 level6))) := seqW q7x116 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q7x118 : W (checks rows7b118 (stepF 6 (admissible symmetries fastWord 6 level6))) := seqW q7x117 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q7x119 : W (checks rows7b119 (stepF 6 (admissible symmetries fastWord 6 level6))) := seqW q7x118 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q7x120 : W (checks rows7b120 (stepF 6 (admissible symmetries fastWord 6 level6))) := seqW q7x119 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q7x121 : W (checks rows7b121 (stepF 6 (admissible symmetries fastWord 6 level6))) := seqW q7x120 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q7x122 : W (checks rows7b122 (stepF 6 (admissible symmetries fastWord 6 level6))) := seqW q7x121 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q7x123 : W (checks rows7b123 (stepF 6 (admissible symmetries fastWord 6 level6))) := seqW q7x122 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q7x124 : W (checks rows7b124 (stepF 6 (admissible symmetries fastWord 6 level6))) := seqW q7x123 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q7x125 : W (checks rows7b125 (stepF 6 (admissible symmetries fastWord 6 level6))) := seqW q7x124 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q7x126 : W (checks rows7b126 (stepF 6 (admissible symmetries fastWord 6 level6))) := seqW q7x125 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q7x127 : W (checks rows7b127 (stepF 6 (admissible symmetries fastWord 6 level6))) := seqW q7x126 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q7x128 : W (checks rows7b128 (stepF 6 (admissible symmetries fastWord 6 level6))) := seqW q7x127 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q7x129 : W (checks rows7b129 (stepF 6 (admissible symmetries fastWord 6 level6))) := seqW q7x128 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q7x130 : W (checks rows7b130 (stepF 6 (admissible symmetries fastWord 6 level6))) := seqW q7x129 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q7x131 : W (checks rows7b131 (stepF 6 (admissible symmetries fastWord 6 level6))) := seqW q7x130 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q7x132 : W (checks rows7b132 (stepF 6 (admissible symmetries fastWord 6 level6))) := seqW q7x131 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem check7 : checks refs7 (stepF 6 (admissible symmetries fastWord 6 level6)) = true := (check_node (check_node (check_node (check_node (check_node (check_node (check_node q7x0.2 q7x1.2) (check_node q7x2.2 q7x3.2)) (check_node (check_node q7x4.2 q7x5.2) (check_node q7x6.2 q7x7.2))) (check_node (check_node (check_node q7x8.2 q7x9.2) (check_node q7x10.2 q7x11.2)) (check_node (check_node q7x12.2 q7x13.2) (check_node q7x14.2 q7x15.2)))) (check_node (check_node (check_node (check_node q7x16.2 q7x17.2) (check_node q7x18.2 q7x19.2)) (check_node (check_node q7x20.2 q7x21.2) (check_node q7x22.2 q7x23.2))) (check_node (check_node (check_node q7x24.2 q7x25.2) (check_node q7x26.2 q7x27.2)) (check_node (check_node q7x28.2 q7x29.2) (check_node q7x30.2 (check_node q7x31.2 q7x32.2)))))) (check_node (check_node (check_node (check_node (check_node q7x33.2 q7x34.2) (check_node q7x35.2 q7x36.2)) (check_node (check_node q7x37.2 q7x38.2) (check_node q7x39.2 q7x40.2))) (check_node (check_node (check_node q7x41.2 q7x42.2) (check_node q7x43.2 q7x44.2)) (check_node (check_node q7x45.2 q7x46.2) (check_node q7x47.2 q7x48.2)))) (check_node (check_node (check_node (check_node q7x49.2 q7x50.2) (check_node q7x51.2 q7x52.2)) (check_node (check_node q7x53.2 q7x54.2) (check_node q7x55.2 q7x56.2))) (check_node (check_node (check_node q7x57.2 q7x58.2) (check_node q7x59.2 q7x60.2)) (check_node (check_node q7x61.2 q7x62.2) (check_node q7x63.2 (check_node q7x64.2 q7x65.2))))))) (check_node (check_node (check_node (check_node (check_node (check_node q7x66.2 q7x67.2) (check_node q7x68.2 q7x69.2)) (check_node (check_node q7x70.2 q7x71.2) (check_node q7x72.2 q7x73.2))) (check_node (check_node (check_node q7x74.2 q7x75.2) (check_node q7x76.2 q7x77.2)) (check_node (check_node q7x78.2 q7x79.2) (check_node q7x80.2 q7x81.2)))) (check_node (check_node (check_node (check_node q7x82.2 q7x83.2) (check_node q7x84.2 q7x85.2)) (check_node (check_node q7x86.2 q7x87.2) (check_node q7x88.2 q7x89.2))) (check_node (check_node (check_node q7x90.2 q7x91.2) (check_node q7x92.2 q7x93.2)) (check_node (check_node q7x94.2 q7x95.2) (check_node q7x96.2 (check_node q7x97.2 q7x98.2)))))) (check_node (check_node (check_node (check_node (check_node q7x99.2 q7x100.2) (check_node q7x101.2 q7x102.2)) (check_node (check_node q7x103.2 q7x104.2) (check_node q7x105.2 q7x106.2))) (check_node (check_node (check_node q7x107.2 q7x108.2) (check_node q7x109.2 q7x110.2)) (check_node (check_node q7x111.2 q7x112.2) (check_node q7x113.2 (check_node q7x114.2 q7x115.2))))) (check_node (check_node (check_node (check_node q7x116.2 q7x117.2) (check_node q7x118.2 q7x119.2)) (check_node (check_node q7x120.2 q7x121.2) (check_node q7x122.2 q7x123.2))) (check_node (check_node (check_node q7x124.2 q7x125.2) (check_node q7x126.2 q7x127.2)) (check_node (check_node q7x128.2 q7x129.2) (check_node q7x130.2 (check_node q7x131.2 q7x132.2))))))))
private theorem dead7 (w : List Nat) (hw : w ∈ btToList level7.rows) : ¬live bopP uopP M60 7 w.toFinset := reject check7 (advance sound6) hw
private def sound7 : ∀ ws, ws.Nodup → live bopP uopP M60 7 ws.toFinset → admissible symmetries fastWord 7 level7 ws = true := admissible_ok validSymmetries fast_eq dead7
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q8x0 : W (checks rows8b0 (stepF 7 (admissible symmetries fastWord 7 level7))) := seqW q7x132 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q8x1 : W (checks rows8b1 (stepF 7 (admissible symmetries fastWord 7 level7))) := seqW q8x0 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q8x2 : W (checks rows8b2 (stepF 7 (admissible symmetries fastWord 7 level7))) := seqW q8x1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q8x3 : W (checks rows8b3 (stepF 7 (admissible symmetries fastWord 7 level7))) := seqW q8x2 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q8x4 : W (checks rows8b4 (stepF 7 (admissible symmetries fastWord 7 level7))) := seqW q8x3 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q8x5 : W (checks rows8b5 (stepF 7 (admissible symmetries fastWord 7 level7))) := seqW q8x4 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q8x6 : W (checks rows8b6 (stepF 7 (admissible symmetries fastWord 7 level7))) := seqW q8x5 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q8x7 : W (checks rows8b7 (stepF 7 (admissible symmetries fastWord 7 level7))) := seqW q8x6 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q8x8 : W (checks rows8b8 (stepF 7 (admissible symmetries fastWord 7 level7))) := seqW q8x7 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q8x9 : W (checks rows8b9 (stepF 7 (admissible symmetries fastWord 7 level7))) := seqW q8x8 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q8x10 : W (checks rows8b10 (stepF 7 (admissible symmetries fastWord 7 level7))) := seqW q8x9 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q8x11 : W (checks rows8b11 (stepF 7 (admissible symmetries fastWord 7 level7))) := seqW q8x10 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q8x12 : W (checks rows8b12 (stepF 7 (admissible symmetries fastWord 7 level7))) := seqW q8x11 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q8x13 : W (checks rows8b13 (stepF 7 (admissible symmetries fastWord 7 level7))) := seqW q8x12 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q8x14 : W (checks rows8b14 (stepF 7 (admissible symmetries fastWord 7 level7))) := seqW q8x13 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q8x15 : W (checks rows8b15 (stepF 7 (admissible symmetries fastWord 7 level7))) := seqW q8x14 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q8x16 : W (checks rows8b16 (stepF 7 (admissible symmetries fastWord 7 level7))) := seqW q8x15 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q8x17 : W (checks rows8b17 (stepF 7 (admissible symmetries fastWord 7 level7))) := seqW q8x16 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q8x18 : W (checks rows8b18 (stepF 7 (admissible symmetries fastWord 7 level7))) := seqW q8x17 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q8x19 : W (checks rows8b19 (stepF 7 (admissible symmetries fastWord 7 level7))) := seqW q8x18 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q8x20 : W (checks rows8b20 (stepF 7 (admissible symmetries fastWord 7 level7))) := seqW q8x19 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q8x21 : W (checks rows8b21 (stepF 7 (admissible symmetries fastWord 7 level7))) := seqW q8x20 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q8x22 : W (checks rows8b22 (stepF 7 (admissible symmetries fastWord 7 level7))) := seqW q8x21 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q8x23 : W (checks rows8b23 (stepF 7 (admissible symmetries fastWord 7 level7))) := seqW q8x22 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q8x24 : W (checks rows8b24 (stepF 7 (admissible symmetries fastWord 7 level7))) := seqW q8x23 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q8x25 : W (checks rows8b25 (stepF 7 (admissible symmetries fastWord 7 level7))) := seqW q8x24 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q8x26 : W (checks rows8b26 (stepF 7 (admissible symmetries fastWord 7 level7))) := seqW q8x25 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q8x27 : W (checks rows8b27 (stepF 7 (admissible symmetries fastWord 7 level7))) := seqW q8x26 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q8x28 : W (checks rows8b28 (stepF 7 (admissible symmetries fastWord 7 level7))) := seqW q8x27 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q8x29 : W (checks rows8b29 (stepF 7 (admissible symmetries fastWord 7 level7))) := seqW q8x28 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q8x30 : W (checks rows8b30 (stepF 7 (admissible symmetries fastWord 7 level7))) := seqW q8x29 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q8x31 : W (checks rows8b31 (stepF 7 (admissible symmetries fastWord 7 level7))) := seqW q8x30 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q8x32 : W (checks rows8b32 (stepF 7 (admissible symmetries fastWord 7 level7))) := seqW q8x31 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q8x33 : W (checks rows8b33 (stepF 7 (admissible symmetries fastWord 7 level7))) := seqW q8x32 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q8x34 : W (checks rows8b34 (stepF 7 (admissible symmetries fastWord 7 level7))) := seqW q8x33 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q8x35 : W (checks rows8b35 (stepF 7 (admissible symmetries fastWord 7 level7))) := seqW q8x34 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q8x36 : W (checks rows8b36 (stepF 7 (admissible symmetries fastWord 7 level7))) := seqW q8x35 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q8x37 : W (checks rows8b37 (stepF 7 (admissible symmetries fastWord 7 level7))) := seqW q8x36 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q8x38 : W (checks rows8b38 (stepF 7 (admissible symmetries fastWord 7 level7))) := seqW q8x37 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q8x39 : W (checks rows8b39 (stepF 7 (admissible symmetries fastWord 7 level7))) := seqW q8x38 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q8x40 : W (checks rows8b40 (stepF 7 (admissible symmetries fastWord 7 level7))) := seqW q8x39 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q8x41 : W (checks rows8b41 (stepF 7 (admissible symmetries fastWord 7 level7))) := seqW q8x40 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q8x42 : W (checks rows8b42 (stepF 7 (admissible symmetries fastWord 7 level7))) := seqW q8x41 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q8x43 : W (checks rows8b43 (stepF 7 (admissible symmetries fastWord 7 level7))) := seqW q8x42 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q8x44 : W (checks rows8b44 (stepF 7 (admissible symmetries fastWord 7 level7))) := seqW q8x43 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q8x45 : W (checks rows8b45 (stepF 7 (admissible symmetries fastWord 7 level7))) := seqW q8x44 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q8x46 : W (checks rows8b46 (stepF 7 (admissible symmetries fastWord 7 level7))) := seqW q8x45 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q8x47 : W (checks rows8b47 (stepF 7 (admissible symmetries fastWord 7 level7))) := seqW q8x46 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q8x48 : W (checks rows8b48 (stepF 7 (admissible symmetries fastWord 7 level7))) := seqW q8x47 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q8x49 : W (checks rows8b49 (stepF 7 (admissible symmetries fastWord 7 level7))) := seqW q8x48 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q8x50 : W (checks rows8b50 (stepF 7 (admissible symmetries fastWord 7 level7))) := seqW q8x49 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q8x51 : W (checks rows8b51 (stepF 7 (admissible symmetries fastWord 7 level7))) := seqW q8x50 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q8x52 : W (checks rows8b52 (stepF 7 (admissible symmetries fastWord 7 level7))) := seqW q8x51 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem check8 : checks refs8 (stepF 7 (admissible symmetries fastWord 7 level7)) = true := (check_node (check_node (check_node (check_node (check_node q8x0.2 (check_node q8x1.2 q8x2.2)) (check_node q8x3.2 (check_node q8x4.2 q8x5.2))) (check_node (check_node q8x6.2 (check_node q8x7.2 q8x8.2)) (check_node (check_node q8x9.2 q8x10.2) (check_node q8x11.2 q8x12.2)))) (check_node (check_node (check_node q8x13.2 (check_node q8x14.2 q8x15.2)) (check_node q8x16.2 (check_node q8x17.2 q8x18.2))) (check_node (check_node q8x19.2 (check_node q8x20.2 q8x21.2)) (check_node (check_node q8x22.2 q8x23.2) (check_node q8x24.2 q8x25.2))))) (check_node (check_node (check_node (check_node q8x26.2 (check_node q8x27.2 q8x28.2)) (check_node q8x29.2 (check_node q8x30.2 q8x31.2))) (check_node (check_node q8x32.2 (check_node q8x33.2 q8x34.2)) (check_node (check_node q8x35.2 q8x36.2) (check_node q8x37.2 q8x38.2)))) (check_node (check_node (check_node q8x39.2 (check_node q8x40.2 q8x41.2)) (check_node (check_node q8x42.2 q8x43.2) (check_node q8x44.2 q8x45.2))) (check_node (check_node q8x46.2 (check_node q8x47.2 q8x48.2)) (check_node (check_node q8x49.2 q8x50.2) (check_node q8x51.2 q8x52.2))))))
private theorem dead8 (w : List Nat) (hw : w ∈ btToList level8.rows) : ¬live bopP uopP M60 8 w.toFinset := reject check8 (advance sound7) hw
private def sound8 : ∀ ws, ws.Nodup → live bopP uopP M60 8 ws.toFinset → admissible symmetries fastWord 8 level8 ws = true := admissible_ok validSymmetries fast_eq dead8
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q9x0 : W (checks rows9b0 (stepF 8 (admissible symmetries fastWord 8 level8))) := seqW q8x52 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q9x1 : W (checks rows9b1 (stepF 8 (admissible symmetries fastWord 8 level8))) := seqW q9x0 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q9x2 : W (checks rows9b2 (stepF 8 (admissible symmetries fastWord 8 level8))) := seqW q9x1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q9x3 : W (checks rows9b3 (stepF 8 (admissible symmetries fastWord 8 level8))) := seqW q9x2 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q9x4 : W (checks rows9b4 (stepF 8 (admissible symmetries fastWord 8 level8))) := seqW q9x3 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q9x5 : W (checks rows9b5 (stepF 8 (admissible symmetries fastWord 8 level8))) := seqW q9x4 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q9x6 : W (checks rows9b6 (stepF 8 (admissible symmetries fastWord 8 level8))) := seqW q9x5 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def q9x7 : W (checks rows9b7 (stepF 8 (admissible symmetries fastWord 8 level8))) := seqW q9x6 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem check9 : checks refs9 (stepF 8 (admissible symmetries fastWord 8 level8)) = true := (check_node (check_node (check_node q9x0.2 q9x1.2) (check_node q9x2.2 q9x3.2)) (check_node (check_node q9x4.2 q9x5.2) (check_node q9x6.2 q9x7.2)))
private theorem dead9 (w : List Nat) (hw : w ∈ btToList level9.rows) : ¬live bopP uopP M60 9 w.toFinset := reject check9 (advance sound8) hw
private def sound9 : ∀ ws, ws.Nodup → live bopP uopP M60 9 ws.toFinset → admissible symmetries fastWord 9 level9 ws = true := admissible_ok validSymmetries fast_eq dead9
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def finalW : W (minorRoots.all (fun w => !stepF 9 (admissible symmetries fastWord 9 level9) w)) := seqW q9x7 (by decide +kernel)
private theorem completeMinor (w : List Nat) (hw : w ∈ minorRoots) (nd : w.Nodup) : ¬live bopP uopP M60 10 w.toFinset := by
  intro hl
  have a := advance sound9 w nd hl
  have b := List.all_eq_true.mp finalW.2 w hw
  simp [a] at b
theorem refute_core (C : Circuit) (hF : ∀ g ∈ C.gates, okGateN g) (hs : C.size ≤ 14)
    (hrep : PEqualNP.Represents.Represents (fun u v : Fin 6 => (2188758371 : ℕ).testBit (6 * u.val + v.val)) C) : False := by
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
  have used := fourDropped hS hlive
  obtain ⟨d, cost, projected⟩ := restrict_word_gates reindex (by decide +kernel) validIndex hlive
  exact smallExcluded completeMinor (build_mono (trimFull hS projected) (by omega))

end CircP
end PEqualNP.Outside.V_meta_124134__k15.Search

namespace PEqualNP.Outside.V_meta_124134__k15.Witness
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit := ⟨[
  ⟨.or, [4, 5]⟩,
  ⟨.or, [8, 10]⟩,
  ⟨.or, [6, 2]⟩,
  ⟨.or, [13, 0]⟩,
  ⟨.or, [7, 1]⟩,
  ⟨.or, [9, 1]⟩,
  ⟨.or, [11, 3]⟩,
  ⟨.and, [14, 3]⟩,
  ⟨.or, [18, 14]⟩,
  ⟨.or, [19, 15]⟩,
  ⟨.or, [21, 12]⟩,
  ⟨.or, [21, 17]⟩,
  ⟨.and, [22, 16]⟩,
  ⟨.and, [23, 20]⟩,
  ⟨.or, [25, 24]⟩], 26⟩

theorem basis : Monotone2 circuit := by simp [Monotone2, circuit]
theorem earlier : NestedCover.ReadsBack 12 circuit := by
  unfold NestedCover.ReadsBack NestedCover.gateAt
  decide +kernel
theorem table : PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 2188758371 (6*i.val+j.val)) circuit := by
  unfold PEqualNP.Represents.Represents
  decide +kernel
end PEqualNP.Outside.V_meta_124134__k15.Witness

theorem PEqualNP.Outside.V_meta_124134__k15 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 2188758371 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 2188758371 (6 * i.val + j.val)) C →
  15 ≤ C.size) := by
  refine ⟨⟨PEqualNP.Outside.V_meta_124134__k15.Witness.circuit, PEqualNP.Outside.V_meta_124134__k15.Witness.basis, PEqualNP.Outside.V_meta_124134__k15.Witness.earlier, by decide, PEqualNP.Outside.V_meta_124134__k15.Witness.table⟩, ?_⟩
  intro C fan _ represents
  by_contra h
  have size : C.size ≤ 14 := by omega
  apply PEqualNP.Outside.V_meta_124134__k15.Search.refute_core C _ size represents
  intro g hg
  obtain ⟨op, ar⟩ := fan g hg
  rcases op with h | h
  · exact ⟨Or.inl h, ar, by simp [h]⟩
  · have eq : g.op = PEqualNP.CircuitLowerBounds.GateOp.or := h
    exact ⟨Or.inr (Or.inl eq), ar, by simp [eq]⟩
