import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_115621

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
def M2 : ℕ := 85070591730234615865843651857942052863
def NGOAL : ℕ := 85070591730234615856620279821087277056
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

def rows2P : List (Fin 5 × Fin 5) := [(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(3,0),(3,0),(3,0),(3,0),(3,2),(3,2),(4,3),(4,3),(1,0),(2,0),(1,0),(2,0),(1,0),(2,0),(1,0),(2,0),(1,1),(2,1),(3,0),(3,2),(3,2),(3,2),(4,3),(4,3),(4,3),(4,3),(1,0),(2,0),(1,1),(2,1),(1,1),(2,1),(1,1),(2,1),(1,1),(2,1),(3,2),(3,2),(4,3),(4,3),(0,1),(0,1),(0,1),(0,1),(0,1),(3,0),(3,0),(3,0),(3,0),(3,0),(3,0),(3,2),(3,2),(3,2),(3,2),(3,2),(3,2),(0,0),(0,2),(0,3),(0,4),(3,1),(4,1),(0,0),(3,3),(3,4),(4,0),(0,2),(4,2),(0,3),(4,4),(0,0),(0,0),(1,2),(2,2),(1,3),(2,3),(1,4),(2,4),(1,2),(2,2),(3,1),(3,1),(3,3),(3,4),(3,3),(4,0),(4,1),(4,2),(4,0),(4,0),(1,3),(2,3),(1,4),(2,4),(3,1),(3,1),(4,1),(4,1),(1,2),(2,2),(1,3),(2,3),(3,3),(3,4),(4,0),(4,2),(4,4),(0,2),(0,3),(0,4),(4,1),(4,2),(4,4),(0,0),(0,3),(0,4),(4,0),(4,1),(4,4)]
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

def INP2P : List ℕ := [0xa0a002a80000000015500554000,0x141400550000000002aa00aa8000,0x60600f8000c87ff80c000f000fc0,0x450600406186017e000c000e000c00,0x20838060a06084200003000f0003000,0x71c000000006a278007c0000000003f,0x90080019000612081f80003013fc3c0,0x102001e0218000180007c3fc00c0003f,0x24924018041810840000000000000000,0x38e38181f000151000003000f0003000]
def okRoot (l : List ℕ) : Bool :=
  !l.isEmpty && Nat.ble l.length (9 + 1) &&
    Nat.beq (ncuts (NT && !Nat.beq l.length (9 + 1)) l) M60 &&
    (if NT && Nat.beq l.length 9 then disjPair l else true)
set_option maxRecDepth 100000 in
def ROOTS : List (List ℕ) := INP2P.sublists.filter okRoot

lemma hX2P_len : X2P.length = 2 * P := by decide +kernel
lemma hX2P_wlen : ∀ w ∈ X2P, w.length = 10 := by decide +kernel
lemma hINP2P_nd : INP2P.Nodup := by decide +kernel
lemma hINP2P_cov : (List.range 10).all (fun i =>
    let x := beh X2P i
    Nat.beq x 0 || Nat.beq x M2 || INP2P.contains x) = true := by decide +kernel
lemma hGOAL_eq : enc (rows2P.map (fun p => (8555618 : ℕ).testBit (5 * p.1.val + p.2.val))) = M60 := by decide +kernel

def w0 : ℕ := 0x3003fc000
def w1 : ℕ := 0x3000f0003000
def w2 : ℕ := 0x7c0000000003f
def w3 : ℕ := 0x7e000c000e000c00
def w4 : ℕ := 0x7ff80c000f000fc0
def w5 : ℕ := 0x60018000087e000c000e000c00
def w6 : ℕ := 0xa0a002a80000000015500554000
def w7 : ℕ := 0x141400550000000002aa00aa8000
def w8 : ℕ := 0x141400550000000032aaf0aab000
def w9 : ℕ := 0x1414005500000007c2aa00aa803f
def w10 : ℕ := 0x1414005500007e000eaa0eaa8c00
def w11 : ℕ := 0x1e1e007f8000000003ff00ffc000
def w12 : ℕ := 0x20600b8000487ff80c000f000fc0
def w13 : ℕ := 0x4000040000800000000000000000
def w14 : ℕ := 0x60600f8000c87ff80c000f000fc0
def w15 : ℕ := 0x60600f8000c87ff83c00ff003fc0
def w16 : ℕ := 0x450600406186017e000c000e000c00
def w17 : ℕ := 0x450600406186017e003c00fe003c00
def w18 : ℕ := 0x450600406186017e07cc000e000c3f
def w19 : ℕ := 0x450e0a406b86017e000d550e554c00
def w20 : ℕ := 0x451614407586017e000eaa0eaa8c00
def w21 : ℕ := 0x451e1e407f86017e000fff0effcc00
def w22 : ℕ := 0x4566604fe186c97ff80c000f000fc0
def w23 : ℕ := 0x1000000000060208000000000000000
def w24 : ℕ := 0x10000000000602081f80000010003c0
def w25 : ℕ := 0x14506004061e621fe000c000e000c00
def w26 : ℕ := 0x20838060a06084200003000f0003000
def w27 : ℕ := 0x20838060a0608420007f000f000303f
def w28 : ℕ := 0x2083a0e0a2e884200003155f0557000
def w29 : ℕ := 0x2083c160a570842000032aaf0aab000
def w30 : ℕ := 0x2083e1e0a7f8842000033fff0fff000
def w31 : ℕ := 0x20878060e0608c200003000f0003000
def w32 : ℕ := 0x20878660f8608ca7ff83c00ff003fc0
def w33 : ℕ := 0x24d3e064a678e437e003c00fe003c00
def w34 : ℕ := 0x30838060a06686280003000f0003000
def w35 : ℕ := 0x30c3e660be7ea6bffffcfff0fffcfff
def w36 : ℕ := 0x718787e0f9e68ee81ffc3ff01ffc3ff
def w37 : ℕ := 0x71c000000006a278007c0000000003f
def w38 : ℕ := 0x71c000000006a278007f000f000303f
def w39 : ℕ := 0x71c000000006a27fe07cc000e000c3f
def w40 : ℕ := 0x71c0a0a002aea278007c1550055403f
def w41 : ℕ := 0x71c141400556a278007c2aa00aa803f
def w42 : ℕ := 0x71c1e1e007fea278007c3ff00ffc03f
def w43 : ℕ := 0x71c38060a066a678007f000f000303f
def w44 : ℕ := 0x71c3a0e0a2eea678007f155f055703f
def w45 : ℕ := 0x71c3c160a576a678007f2aaf0aab03f
def w46 : ℕ := 0x71c400004006aa78007c0000000003f
def w47 : ℕ := 0x71c60600f806aefffffcc000f000fff
def w48 : ℕ := 0x71c78660f866aeffffffc00ff003fff
def w49 : ℕ := 0x71c7e7e0fffeaefffffcfff0fffcfff
def w50 : ℕ := 0x75d06004061ee27fe07cc000e000c3f
def w51 : ℕ := 0x75d0e0a406bee27fe07cd550e554c3f
def w52 : ℕ := 0x75d16144075ee27fe07ceaa0eaa8c3f
def w53 : ℕ := 0x75d3e064a67ee67fe07fc00fe003c3f
def w54 : ℕ := 0x75d66604fe1eeefffffcc000f000fff
def w55 : ℕ := 0x80080019000010001f80003013fc3c0
def w56 : ℕ := 0x90080019000612081f80003013fc3c0
def w57 : ℕ := 0x90080019000612081f83003f13ff3c0
def w58 : ℕ := 0x90080019000612081ffc003013fc3ff
def w59 : ℕ := 0x900800190006120fff80c030f3fcfc0
def w60 : ℕ := 0x9008a0b902ae12081f80157017fc3c0
def w61 : ℕ := 0x90094159055612081f802ab01bfc3c0
def w62 : ℕ := 0x9009e1f907fe12081f803ff01ffc3c0
def w63 : ℕ := 0x900e0619f8061e8fff80c030f3fcfc0
def w64 : ℕ := 0x9458601d061e721fff80c030f3fcfc0
def w65 : ℕ := 0xb08b8079a06696281f83003f13ff3c0
def w66 : ℕ := 0xb08f8679f8669eafff83c03ff3fffc0
def w67 : ℕ := 0xf1c800190006b2781ffc003013fc3ff
def w68 : ℕ := 0xf1cb8079a066b6781fff003f13ff3ff
def w69 : ℕ := 0xf1ce0619f806befffffcc030f3fcfff
def w70 : ℕ := 0xf5d8601d061ef27ffffcc030f3fcfff
def w71 : ℕ := 0x102001e0218000180007c3fc00c0003f
def w72 : ℕ := 0x102001e0218000180007f3fcf0c0303f
def w73 : ℕ := 0x10200bea21aa80180007c3fd00d5403f
def w74 : ℕ := 0x102015f421d500180007c3fe00ea803f
def w75 : ℕ := 0x10201ffe21ff80180007c3ff00ffc03f
def w76 : ℕ := 0x102041e0258000980007c3fc00c0003f
def w77 : ℕ := 0x102061e02f8000d87fffcffc0fc00fff
def w78 : ℕ := 0x106507e061e186197e07cffc0ec00c3f
def w79 : ℕ := 0x112001e0218060388007c3fc00c0003f
def w80 : ℕ := 0x122839e62b86085a0007f3fcf0c0303f
def w81 : ℕ := 0x122879e62f8608da7ffffffcffc03fff
def w82 : ℕ := 0x173c01e021806a3f8007c3fc00c0003f
def w83 : ℕ := 0x173c39e62b866a7f8007f3fcf0c0303f
def w84 : ℕ := 0x177d07e061e1ee3ffe07cffc0ec00c3f
def w85 : ℕ := 0x18618181f000051000003000f0003000
def w86 : ℕ := 0x1861bfe7fbe785587ff83fffffffffc0
def w87 : ℕ := 0x192081e1b180613881ffc3ff01ffc3ff
def w88 : ℕ := 0x1b6d9f87f067ef338007f3fff0fff03f
def w89 : ℕ := 0x1b6dbfe7fbe7ef7bffffffffffffffff
def w90 : ℕ := 0x20820000000010000000000000000000
def w91 : ℕ := 0x208260600f8010c87ff80c000f000fc0
def w92 : ℕ := 0x20c70600406196017e000c000e000c00
def w93 : ℕ := 0x24924018041810840000000000000000
def w94 : ℕ := 0x24924a1a043a90840000015500554000
def w95 : ℕ := 0x2492541c045d1084000002aa00aa8000
def w96 : ℕ := 0x24925e1e047f9084000003ff00ffc000
def w97 : ℕ := 0x249260780f9810cc7ff80c000f000fc0
def w98 : ℕ := 0x24d74618447996857e000c000e000c00
def w99 : ℕ := 0x25924018041870a48000000000000000
def w100 : ℕ := 0x269a781e0e1e18c600003000f0003000
def w101 : ℕ := 0x269a787e0f9e18ce7ff83c00ff003fc0
def w102 : ℕ := 0x279e000000007a278007c0000000003f
def w103 : ℕ := 0x279e401804187aa78007c0000000003f
def w104 : ℕ := 0x279e60780f987aefffffcc000f000fff
def w105 : ℕ := 0x279e781e0e1e7ae78007f000f000303f
def w106 : ℕ := 0x279e7e7e0ffffaefffffcfff0fffcfff
def w107 : ℕ := 0x27df46184479fea7fe07cc000e000c3f
def w108 : ℕ := 0x298280019000712081f80003013fc3c0
def w109 : ℕ := 0x2d92c019941871a481f80003013fc3c0
def w110 : ℕ := 0x2d92e0799f9871ecfff80c030f3fcfc0
def w111 : ℕ := 0x2f9ec01994187ba781ffc003013fc3ff
def w112 : ℕ := 0x2fdffe1fde7fffe7fff83c03ff3fffc0
def w113 : ℕ := 0x30a201e0218010180007c3fc00c0003f
def w114 : ℕ := 0x34b241f82598109c0007c3fc00c0003f
def w115 : ℕ := 0x34b261f82f9810dc7fffcffc0fc00fff
def w116 : ℕ := 0x36ff1f9e607f9e170007f3fcf0c0303f
def w117 : ℕ := 0x36ff7ffe6fff9edf7e07fffcfec03c3f
def w118 : ℕ := 0x37be41f825987abf8007c3fc00c0003f
def w119 : ℕ := 0x37ff7ffe6ffffefffe07fffcfec03c3f
def w120 : ℕ := 0x38a2f9ffbf9e11d801f833fff1fff3c0
def w121 : ℕ := 0x38e38181f000151000003000f0003000
def w122 : ℕ := 0x38e38181f00015107e003c00fe003c00
def w123 : ℕ := 0x38e381e1f18015180007f3fcf0c0303f
def w124 : ℕ := 0x38e3c181f400159000003000f0003000
def w125 : ℕ := 0x38e3c7f9f5f995987ff80fff0fffcfc0
def w126 : ℕ := 0x38e3e1e1ff8015d87ff83c00ff003fc0
def w127 : ℕ := 0x38e3e1e1ff8015d87ffffffcffc03fff
def w128 : ℕ := 0x38e3ffffffff95d87ff83fffffffffc0
def w129 : ℕ := 0x38e78781f06197117e003c00fe003c00
def w130 : ℕ := 0x38e787e1f1e197197e07fffcfec03c3f
def w131 : ℕ := 0x38e7e7e1ffe197d97ff83c00ff003fc0
def w132 : ℕ := 0x39e38181f000753080003000f0003000
def w133 : ℕ := 0x39e38181f000753081f83003f13ff3c0
def w134 : ℕ := 0x39e3e1e1ff8075f8fff83c03ff3fffc0
def w135 : ℕ := 0x39e78781f061f731fff83c03ff3fffc0
def w136 : ℕ := 0x3aebf9e7ff861dda7ff83c00ff003fc0
def w137 : ℕ := 0x3cf3c199f418159400003000f0003000
def w138 : ℕ := 0x3cf3c1f9f598159c0007f3fcf0c0303f
def w139 : ℕ := 0x3cf3e1f9ff9815dc7ff83c00ff003fc0
def w140 : ℕ := 0x3cf7c799f47997957e003c00fe003c00
def w141 : ℕ := 0x3df3c199f41875b481f83003f13ff3c0
def w142 : ℕ := 0x3df78799f079f7358007c3ff00ffc03f
def w143 : ℕ := 0x3df7c7f9f5f9f7bdffffcfff0fffcfff
def w144 : ℕ := 0x3fbaf9ffbf9e79fe81fff3fff1fff3ff
def w145 : ℕ := 0x3fff8181f0007f378007f000f000303f
def w146 : ℕ := 0x3fff8781f061ff37fe07fc00fe003c3f
def w147 : ℕ := 0x3fff9f9ff07fff378007f3fff0fff03f
def w148 : ℕ := 0x3fffc199f4187fb78007f000f000303f
def w149 : ℕ := 0x3fffdf9ff47fffb78007f3fff0fff03f
set_option maxRecDepth 100000 in
def AUTS : List (List ℕ × List ℕ) := [([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62],[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62]),([0,1,2,3,4,5,6,7,8,9,10,11,12,13,15,14,17,16,19,18,21,20,23,22,24,25,26,27,28,29,30,31,33,32,35,34,37,36,39,38,41,40,43,42,45,44,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62],[0,1,2,3,4,5,6,7,8,9,10,11,12,13,15,14,17,16,19,18,21,20,23,22,24,25,26,27,28,29,30,31,33,32,35,34,37,36,39,38,41,40,43,42,45,44,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62])]
set_option maxRecDepth 100000 in noncomputable def hAUTS_w : {_u : Unit // AUTS.all okPermPair = true} := ⟨(), by decide +kernel⟩
lemma hAUTS : AUTS.all okPermPair = true := hAUTS_w.2
lemma ng0 : ROOTS.all (fun ws => !(ws == [M60])) = true := by decide +kernel
set_option maxRecDepth 100000 in
def R1_bt : BT (List ℕ) := BT.node 192 (BT.node 96 (BT.node 48 (BT.node 24 (BT.node 12 (BT.node 6 (BT.node 3 (BT.node 1 (BT.leaf [w11,w14,w16,w26,w37,w56,w71]) (BT.node 1 (BT.leaf [w6,w14,w20,w26,w37,w56,w71]) (BT.leaf [w6,w7,w16,w26,w37,w56,w77]))) (BT.node 1 (BT.leaf [w6,w7,w14,w26,w50,w56,w71]) (BT.node 1 (BT.leaf [w6,w7,w14,w16,w26,w67,w71]) (BT.leaf [w11,w14,w16,w26,w37,w56,w93])))) (BT.node 3 (BT.node 1 (BT.leaf [w6,w7,w16,w26,w37,w56,w97]) (BT.node 1 (BT.leaf [w11,w14,w16,w26,w37,w71,w93]) (BT.leaf [w6,w7,w14,w26,w50,w71,w93]))) (BT.node 1 (BT.leaf [w6,w7,w14,w16,w26,w71,w103]) (BT.node 1 (BT.leaf [w11,w14,w16,w37,w56,w71,w93]) (BT.leaf [w6,w14,w20,w37,w56,w71,w93]))))) (BT.node 6 (BT.node 3 (BT.node 1 (BT.leaf [w6,w14,w16,w37,w56,w71,w95]) (BT.node 1 (BT.leaf [w6,w7,w16,w37,w56,w77,w93]) (BT.leaf [w6,w7,w16,w37,w56,w71,w97]))) (BT.node 1 (BT.leaf [w6,w7,w14,w50,w56,w71,w93]) (BT.node 1 (BT.leaf [w6,w7,w14,w16,w67,w71,w93]) (BT.leaf [w6,w7,w14,w16,w56,w71,w103])))) (BT.node 3 (BT.node 1 (BT.leaf [w11,w14,w26,w37,w56,w71,w93]) (BT.node 1 (BT.leaf [w6,w14,w26,w37,w56,w71,w95]) (BT.leaf [w6,w7,w14,w26,w67,w71,w93]))) (BT.node 1 (BT.leaf [w6,w7,w14,w26,w56,w71,w103]) (BT.node 1 (BT.leaf [w11,w14,w16,w26,w56,w71,w121]) (BT.leaf [w6,w14,w20,w26,w56,w71,w121])))))) (BT.node 12 (BT.node 6 (BT.node 3 (BT.node 1 (BT.leaf [w6,w14,w16,w29,w56,w71,w121]) (BT.node 1 (BT.leaf [w6,w7,w16,w32,w56,w71,w121]) (BT.leaf [w6,w7,w14,w26,w56,w71,w129]))) (BT.node 1 (BT.leaf [w6,w7,w14,w16,w26,w71,w133]) (BT.node 1 (BT.leaf [w11,w16,w26,w37,w56,w71,w121]) (BT.leaf [w6,w16,w29,w37,w56,w71,w121])))) (BT.node 3 (BT.node 1 (BT.leaf [w6,w7,w16,w43,w56,w71,w121]) (BT.node 1 (BT.leaf [w6,w7,w16,w26,w37,w56,w123]) (BT.leaf [w3,w14,w26,w37,w56,w71,w121]))) (BT.node 1 (BT.leaf [w16,w32,w37,w56,w71,w121]) (BT.node 1 (BT.leaf [w14,w16,w32,w37,w56,w71,w121]) (BT.leaf [w16,w26,w32,w37,w56,w71,w121]))))) (BT.node 6 (BT.node 3 (BT.node 1 (BT.leaf [w14,w16,w26,w47,w56,w71,w121]) (BT.node 1 (BT.leaf [w16,w26,w37,w47,w56,w71,w121]) (BT.leaf [w16,w26,w37,w56,w63,w71,w121]))) (BT.node 1 (BT.leaf [w14,w16,w26,w37,w56,w77,w121]) (BT.node 1 (BT.leaf [w14,w16,w26,w37,w56,w71,w126]) (BT.leaf [w16,w26,w37,w56,w71,w121,w126])))) (BT.node 3 (BT.node 1 (BT.leaf [w14,w16,w26,w37,w56,w71,w121,w126]) (BT.node 1 (BT.leaf [w14,w16,w33,w37,w56,w71,w121]) (BT.leaf [w14,w26,w33,w37,w56,w71,w121]))) (BT.node 1 (BT.leaf [w14,w26,w50,w56,w71,w121]) (BT.node 1 (BT.leaf [w14,w16,w26,w50,w56,w71,w121]) (BT.leaf [w14,w26,w37,w50,w56,w71,w121]))))))) (BT.node 24 (BT.node 12 (BT.node 6 (BT.node 3 (BT.node 1 (BT.leaf [w14,w16,w26,w37,w64,w71,w121]) (BT.node 1 (BT.leaf [w14,w26,w37,w56,w64,w71,w121]) (BT.leaf [w14,w16,w26,w37,w56,w78,w121]))) (BT.node 1 (BT.leaf [w14,w26,w37,w56,w71,w78,w121]) (BT.node 1 (BT.leaf [w14,w26,w37,w56,w71,w129]) (BT.leaf [w14,w16,w26,w37,w56,w71,w129])))) (BT.node 3 (BT.node 1 (BT.leaf [w14,w26,w37,w56,w71,w121,w129]) (BT.node 1 (BT.leaf [w14,w16,w43,w56,w71,w121]) (BT.leaf [w14,w16,w26,w43,w56,w71,w121]))) (BT.node 1 (BT.leaf [w14,w16,w37,w43,w56,w71,w121]) (BT.node 1 (BT.leaf [w14,w16,w26,w37,w65,w71,w121]) (BT.leaf [w14,w16,w37,w56,w65,w71,w121]))))) (BT.node 6 (BT.node 3 (BT.node 1 (BT.leaf [w14,w16,w26,w37,w56,w80,w121]) (BT.node 1 (BT.leaf [w14,w16,w37,w56,w71,w80,w121]) (BT.leaf [w1,w14,w16,w37,w56,w71,w121]))) (BT.node 1 (BT.leaf [w14,w16,w23,w26,w56,w71,w121]) (BT.node 1 (BT.leaf [w14,w16,w26,w37,w67,w71,w121]) (BT.leaf [w14,w16,w26,w56,w71,w82,w121])))) (BT.node 3 (BT.node 1 (BT.leaf [w14,w16,w26,w37,w56,w71,w145]) (BT.node 1 (BT.leaf [w14,w16,w26,w56,w71,w121,w145]) (BT.leaf [w14,w16,w26,w37,w56,w87,w121]))) (BT.node 1 (BT.leaf [w14,w16,w26,w37,w71,w87,w121]) (BT.node 1 (BT.leaf [w14,w16,w26,w37,w71,w121,w133]) (BT.leaf [w14,w16,w26,w37,w56,w121,w123])))))) (BT.node 12 (BT.node 6 (BT.node 3 (BT.node 1 (BT.leaf [w16,w26,w37,w56,w71,w121,w147]) (BT.node 1 (BT.leaf [w14,w26,w37,w56,w71,w121,w144]) (BT.leaf [w14,w16,w37,w56,w71,w121,w143]))) (BT.node 1 (BT.leaf [w14,w16,w26,w56,w71,w121,w128]) (BT.node 1 (BT.leaf [w14,w16,w26,w37,w71,w117,w121]) (BT.leaf [w14,w16,w26,w37,w56,w112,w121])))) (BT.node 3 (BT.node 1 (BT.leaf [w14,w16,w26,w37,w49,w56,w71]) (BT.node 1 (BT.leaf [w14,w19,w26,w37,w56,w71,w121]) (BT.leaf [w14,w16,w28,w37,w56,w71,w121]))) (BT.node 1 (BT.leaf [w6,w16,w32,w37,w56,w71,w121]) (BT.node 1 (BT.leaf [w6,w14,w26,w50,w56,w71,w121]) (BT.leaf [w6,w14,w26,w37,w56,w71,w129]))))) (BT.node 6 (BT.node 3 (BT.node 1 (BT.leaf [w6,w14,w16,w43,w56,w71,w121]) (BT.node 1 (BT.leaf [w11,w14,w16,w26,w37,w56,w71,w121]) (BT.leaf [w6,w11,w14,w16,w26,w37,w56,w71,w121]))) (BT.node 1 (BT.leaf [w6,w14,w20,w26,w37,w56,w71,w121]) (BT.node 1 (BT.leaf [w6,w7,w14,w19,w26,w37,w56,w71,w121]) (BT.leaf [w6,w14,w16,w20,w26,w37,w56,w71,w121])))) (BT.node 3 (BT.node 1 (BT.leaf [w6,w14,w16,w29,w37,w56,w71,w121]) (BT.node 1 (BT.leaf [w6,w7,w14,w16,w28,w37,w56,w71,w121]) (BT.leaf [w6,w14,w16,w26,w29,w37,w56,w71,w121]))) (BT.node 1 (BT.leaf [w6,w7,w14,w16,w26,w40,w56,w71,w121]) (BT.node 1 (BT.leaf [w3,w6,w7,w14,w26,w37,w56,w71,w121]) (BT.leaf [w6,w7,w16,w32,w37,w56,w71,w121])))))))) (BT.node 48 (BT.node 24 (BT.node 12 (BT.node 6 (BT.node 3 (BT.node 1 (BT.leaf [w6,w7,w14,w16,w32,w37,w56,w71,w121]) (BT.node 1 (BT.leaf [w6,w7,w16,w26,w32,w37,w56,w71,w121]) (BT.leaf [w6,w7,w16,w26,w37,w56,w77,w121]))) (BT.node 1 (BT.leaf [w6,w7,w14,w16,w26,w37,w56,w77,w121]) (BT.node 1 (BT.leaf [w6,w7,w16,w26,w37,w56,w71,w77,w121]) (BT.leaf [w6,w7,w14,w26,w50,w56,w71,w121])))) (BT.node 3 (BT.node 1 (BT.leaf [w6,w7,w14,w16,w26,w50,w56,w71,w121]) (BT.node 1 (BT.leaf [w6,w7,w14,w26,w37,w50,w56,w71,w121]) (BT.leaf [w6,w7,w14,w26,w37,w56,w64,w71,w121]))) (BT.node 1 (BT.leaf [w6,w7,w14,w26,w37,w56,w71,w129]) (BT.node 1 (BT.leaf [w6,w7,w14,w16,w26,w37,w56,w71,w129]) (BT.leaf [w6,w7,w14,w26,w37,w56,w71,w121,w129]))))) (BT.node 6 (BT.node 3 (BT.node 1 (BT.leaf [w6,w7,w14,w16,w43,w56,w71,w121]) (BT.node 1 (BT.leaf [w6,w7,w14,w16,w26,w43,w56,w71,w121]) (BT.leaf [w6,w7,w14,w16,w37,w43,w56,w71,w121]))) (BT.node 1 (BT.leaf [w1,w6,w7,w14,w16,w37,w56,w71]) (BT.node 1 (BT.leaf [w1,w6,w7,w14,w16,w26,w37,w56,w71]) (BT.leaf [w1,w6,w7,w14,w16,w37,w56,w71,w121])))) (BT.node 3 (BT.node 1 (BT.leaf [w6,w7,w14,w16,w26,w67,w71,w121]) (BT.node 1 (BT.leaf [w6,w7,w14,w16,w26,w37,w67,w71,w121]) (BT.leaf [w6,w7,w14,w16,w26,w56,w67,w71,w121]))) (BT.node 1 (BT.leaf [w2,w6,w7,w14,w16,w26,w56,w71,w121]) (BT.node 1 (BT.leaf [w6,w7,w14,w16,w26,w37,w71,w133]) (BT.leaf [w6,w7,w14,w16,w26,w37,w56,w71,w133])))))) (BT.node 12 (BT.node 6 (BT.node 3 (BT.node 1 (BT.leaf [w6,w7,w14,w16,w26,w37,w71,w121,w133]) (BT.node 1 (BT.leaf [w6,w7,w14,w16,w26,w37,w56,w123]) (BT.leaf [w6,w7,w14,w16,w26,w37,w56,w71,w123]))) (BT.node 1 (BT.leaf [w6,w7,w14,w16,w26,w37,w56,w121,w123]) (BT.node 1 (BT.leaf [w11,w14,w16,w26,w56,w93,w121]) (BT.leaf [w6,w7,w16,w32,w56,w93,w121])))) (BT.node 3 (BT.node 1 (BT.leaf [w6,w7,w16,w26,w56,w97,w121]) (BT.node 1 (BT.leaf [w6,w7,w14,w26,w56,w93,w129]) (BT.leaf [w6,w7,w14,w16,w26,w93,w133]))) (BT.node 1 (BT.leaf [w6,w7,w14,w16,w26,w56,w137]) (BT.node 1 (BT.leaf [w11,w16,w26,w37,w56,w93,w121]) (BT.leaf [w6,w16,w26,w37,w61,w93,w121]))))) (BT.node 6 (BT.node 3 (BT.node 1 (BT.leaf [w6,w7,w16,w26,w37,w56,w137]) (BT.node 1 (BT.leaf [w16,w32,w37,w56,w93,w121]) (BT.leaf [w14,w16,w32,w37,w56,w93,w121]))) (BT.node 1 (BT.leaf [w16,w26,w32,w37,w56,w93,w121]) (BT.node 1 (BT.leaf [w14,w16,w26,w47,w56,w93,w121]) (BT.leaf [w16,w26,w37,w47,w56,w93,w121])))) (BT.node 3 (BT.node 1 (BT.leaf [w16,w26,w37,w56,w63,w93,w121]) (BT.node 1 (BT.leaf [w16,w26,w37,w56,w97,w121]) (BT.leaf [w14,w16,w26,w37,w56,w97,w121]))) (BT.node 1 (BT.leaf [w16,w26,w37,w56,w93,w97,w121]) (BT.node 1 (BT.leaf [w14,w16,w26,w37,w56,w93,w126]) (BT.leaf [w16,w26,w37,w56,w93,w121,w126]))))))) (BT.node 24 (BT.node 12 (BT.node 6 (BT.node 3 (BT.node 1 (BT.leaf [w14,w16,w33,w37,w56,w93,w121]) (BT.node 1 (BT.leaf [w14,w26,w33,w37,w56,w93,w121]) (BT.leaf [w14,w16,w26,w50,w56,w93,w121]))) (BT.node 1 (BT.leaf [w14,w16,w26,w37,w64,w93,w121]) (BT.node 1 (BT.leaf [w14,w26,w37,w56,w64,w93,w121]) (BT.leaf [w14,w16,w26,w37,w56,w98,w121])))) (BT.node 3 (BT.node 1 (BT.leaf [w14,w26,w37,w56,w93,w98,w121]) (BT.node 1 (BT.leaf [w14,w26,w37,w56,w93,w129]) (BT.leaf [w14,w16,w26,w37,w56,w93,w129]))) (BT.node 1 (BT.leaf [w14,w26,w37,w56,w93,w121,w129]) (BT.node 1 (BT.leaf [w14,w16,w26,w43,w56,w93,w121]) (BT.leaf [w14,w16,w26,w37,w65,w93,w121]))))) (BT.node 6 (BT.node 3 (BT.node 1 (BT.leaf [w14,w16,w37,w56,w65,w93,w121]) (BT.node 1 (BT.leaf [w14,w16,w26,w37,w56,w100,w121]) (BT.leaf [w14,w16,w37,w56,w93,w100,w121]))) (BT.node 1 (BT.leaf [w14,w16,w23,w26,w56,w93,w121]) (BT.node 1 (BT.leaf [w14,w16,w26,w56,w93,w103,w121]) (BT.leaf [w14,w16,w26,w37,w56,w93,w145])))) (BT.node 3 (BT.node 1 (BT.leaf [w14,w16,w26,w56,w93,w121,w145]) (BT.node 1 (BT.leaf [w14,w16,w26,w37,w56,w109,w121]) (BT.leaf [w14,w16,w26,w37,w93,w109,w121]))) (BT.node 1 (BT.leaf [w14,w16,w26,w37,w93,w121,w133]) (BT.node 1 (BT.leaf [w14,w16,w26,w37,w56,w137]) (BT.leaf [w14,w16,w26,w37,w56,w93,w137])))))) (BT.node 12 (BT.node 6 (BT.node 3 (BT.node 1 (BT.leaf [w14,w16,w26,w37,w56,w121,w137]) (BT.node 1 (BT.leaf [w16,w26,w37,w56,w93,w121,w147]) (BT.leaf [w14,w26,w37,w56,w93,w121,w144]))) (BT.node 1 (BT.leaf [w14,w16,w37,w56,w93,w121,w143]) (BT.node 1 (BT.leaf [w14,w16,w26,w56,w93,w121,w128]) (BT.leaf [w14,w16,w26,w37,w93,w117,w121])))) (BT.node 3 (BT.node 1 (BT.leaf [w14,w16,w26,w37,w56,w89,w121]) (BT.node 1 (BT.leaf [w14,w16,w26,w37,w49,w56,w93]) (BT.leaf [w14,w16,w26,w37,w60,w93,w121]))) (BT.node 1 (BT.leaf [w6,w16,w32,w37,w56,w93,w121]) (BT.node 1 (BT.leaf [w6,w16,w26,w37,w56,w97,w121]) (BT.leaf [w6,w14,w26,w37,w56,w93,w129]))))) (BT.node 6 (BT.node 3 (BT.node 1 (BT.leaf [w6,w14,w16,w26,w37,w56,w137]) (BT.node 1 (BT.leaf [w11,w14,w16,w26,w71,w93,w121]) (BT.leaf [w6,w14,w16,w26,w74,w93,w121]))) (BT.node 1 (BT.leaf [w6,w7,w14,w26,w71,w93,w129]) (BT.node 1 (BT.leaf [w6,w7,w14,w16,w26,w71,w137]) (BT.leaf [w11,w16,w26,w37,w71,w93,w121])))) (BT.node 3 (BT.node 1 (BT.leaf [w6,w7,w16,w43,w71,w93,w121]) (BT.node 1 (BT.leaf [w6,w7,w16,w26,w71,w103,w121]) (BT.leaf [w6,w7,w16,w26,w37,w93,w123]))) (BT.node 1 (BT.leaf [w6,w7,w16,w26,w37,w71,w137]) (BT.node 1 (BT.leaf [w14,w22,w26,w37,w71,w93,w121]) (BT.leaf [w16,w26,w32,w37,w71,w93,w121]))))))))) (BT.node 96 (BT.node 48 (BT.node 24 (BT.node 12 (BT.node 6 (BT.node 3 (BT.node 1 (BT.leaf [w14,w16,w26,w47,w71,w93,w121]) (BT.node 1 (BT.leaf [w16,w26,w37,w47,w71,w93,w121]) (BT.leaf [w16,w26,w37,w71,w93,w97,w121]))) (BT.node 1 (BT.leaf [w14,w16,w26,w37,w71,w93,w126]) (BT.node 1 (BT.leaf [w16,w26,w37,w71,w93,w121,w126]) (BT.leaf [w14,w16,w33,w37,w71,w93,w121])))) (BT.node 3 (BT.node 1 (BT.leaf [w14,w26,w33,w37,w71,w93,w121]) (BT.node 1 (BT.leaf [w14,w26,w50,w71,w93,w121]) (BT.leaf [w14,w16,w26,w50,w71,w93,w121]))) (BT.node 1 (BT.leaf [w14,w26,w37,w50,w71,w93,w121]) (BT.node 1 (BT.leaf [w14,w16,w26,w37,w78,w93,w121]) (BT.leaf [w14,w26,w37,w71,w78,w93,w121]))))) (BT.node 6 (BT.node 3 (BT.node 1 (BT.leaf [w14,w16,w26,w37,w71,w98,w121]) (BT.node 1 (BT.leaf [w14,w26,w37,w71,w93,w98,w121]) (BT.leaf [w14,w26,w37,w71,w93,w129]))) (BT.node 1 (BT.leaf [w14,w16,w26,w37,w71,w93,w129]) (BT.node 1 (BT.leaf [w14,w26,w37,w71,w93,w121,w129]) (BT.leaf [w14,w16,w43,w71,w93,w121])))) (BT.node 3 (BT.node 1 (BT.leaf [w14,w16,w26,w43,w71,w93,w121]) (BT.node 1 (BT.leaf [w14,w16,w37,w43,w71,w93,w121]) (BT.leaf [w14,w16,w26,w37,w80,w93,w121]))) (BT.node 1 (BT.leaf [w14,w16,w37,w71,w80,w93,w121]) (BT.node 1 (BT.leaf [w14,w16,w26,w37,w71,w100,w121]) (BT.leaf [w14,w16,w37,w71,w93,w100,w121])))))) (BT.node 12 (BT.node 6 (BT.node 3 (BT.node 1 (BT.leaf [w14,w16,w26,w71,w82,w93,w121]) (BT.node 1 (BT.leaf [w14,w16,w26,w71,w103,w121]) (BT.leaf [w14,w16,w26,w37,w71,w103,w121]))) (BT.node 1 (BT.leaf [w14,w16,w26,w71,w93,w103,w121]) (BT.node 1 (BT.leaf [w14,w16,w26,w37,w71,w93,w145]) (BT.leaf [w14,w16,w26,w71,w93,w121,w145])))) (BT.node 3 (BT.node 1 (BT.leaf [w14,w16,w26,w37,w71,w114,w121]) (BT.node 1 (BT.leaf [w14,w16,w26,w37,w93,w114,w121]) (BT.leaf [w14,w16,w26,w37,w93,w121,w123]))) (BT.node 1 (BT.leaf [w14,w16,w26,w37,w71,w137]) (BT.node 1 (BT.leaf [w14,w16,w26,w37,w71,w93,w137]) (BT.leaf [w14,w16,w26,w37,w71,w121,w137]))))) (BT.node 6 (BT.node 3 (BT.node 1 (BT.leaf [w16,w26,w37,w71,w93,w121,w147]) (BT.node 1 (BT.leaf [w14,w26,w37,w71,w93,w121,w144]) (BT.leaf [w14,w16,w37,w71,w93,w121,w143]))) (BT.node 1 (BT.leaf [w14,w16,w26,w71,w93,w121,w128]) (BT.node 1 (BT.leaf [w14,w16,w26,w37,w93,w112,w121]) (BT.leaf [w14,w16,w26,w37,w71,w89,w121])))) (BT.node 3 (BT.node 1 (BT.leaf [w14,w16,w26,w37,w49,w71,w93]) (BT.node 1 (BT.leaf [w14,w16,w26,w37,w73,w93,w121]) (BT.leaf [w6,w14,w26,w50,w71,w93,w121]))) (BT.node 1 (BT.leaf [w6,w14,w26,w37,w71,w93,w129]) (BT.node 1 (BT.leaf [w6,w14,w16,w43,w71,w93,w121]) (BT.leaf [w6,w14,w16,w26,w71,w103,w121]))))))) (BT.node 24 (BT.node 12 (BT.node 6 (BT.node 3 (BT.node 1 (BT.leaf [w6,w14,w16,w26,w37,w71,w137]) (BT.node 1 (BT.leaf [w11,w14,w16,w56,w71,w93,w121]) (BT.leaf [w6,w14,w20,w56,w71,w93,w121]))) (BT.node 1 (BT.leaf [w6,w14,w16,w56,w71,w95,w121]) (BT.node 1 (BT.leaf [w6,w7,w16,w56,w71,w97,w121]) (BT.leaf [w11,w14,w26,w56,w71,w93,w121])))) (BT.node 3 (BT.node 1 (BT.leaf [w6,w14,w29,w56,w71,w93,w121]) (BT.node 1 (BT.leaf [w6,w14,w26,w56,w71,w95,w121]) (BT.leaf [w6,w7,w14,w26,w71,w93,w133]))) (BT.node 1 (BT.leaf [w6,w7,w14,w26,w56,w71,w137]) (BT.node 1 (BT.leaf [w11,w16,w37,w56,w71,w93,w121]) (BT.leaf [w6,w16,w37,w56,w71,w95,w121]))))) (BT.node 6 (BT.node 3 (BT.node 1 (BT.leaf [w6,w7,w16,w56,w71,w103,w121]) (BT.node 1 (BT.leaf [w14,w16,w47,w56,w71,w93,w121]) (BT.leaf [w16,w37,w47,w56,w71,w93,w121]))) (BT.node 1 (BT.leaf [w16,w37,w56,w63,w71,w93,w121]) (BT.node 1 (BT.leaf [w14,w16,w37,w56,w77,w93,w121]) (BT.leaf [w16,w37,w56,w71,w97,w121])))) (BT.node 3 (BT.node 1 (BT.leaf [w14,w16,w37,w56,w71,w97,w121]) (BT.node 1 (BT.leaf [w16,w37,w56,w71,w93,w97,w121]) (BT.leaf [w14,w16,w37,w56,w71,w93,w126]))) (BT.node 1 (BT.leaf [w16,w37,w56,w71,w93,w121,w126]) (BT.node 1 (BT.leaf [w14,w50,w56,w71,w93,w121]) (BT.leaf [w14,w16,w50,w56,w71,w93,w121])))))) (BT.node 12 (BT.node 6 (BT.node 3 (BT.node 1 (BT.leaf [w14,w37,w50,w56,w71,w93,w121]) (BT.node 1 (BT.leaf [w14,w16,w37,w64,w71,w93,w121]) (BT.leaf [w14,w37,w56,w64,w71,w93,w121]))) (BT.node 1 (BT.leaf [w14,w16,w37,w56,w78,w93,w121]) (BT.node 1 (BT.leaf [w14,w37,w56,w71,w78,w93,w121]) (BT.leaf [w14,w16,w37,w56,w71,w98,w121])))) (BT.node 3 (BT.node 1 (BT.leaf [w14,w37,w56,w71,w93,w98,w121]) (BT.node 1 (BT.leaf [w14,w16,w37,w56,w71,w93,w129]) (BT.leaf [w14,w16,w23,w56,w71,w93,w121]))) (BT.node 1 (BT.leaf [w14,w16,w37,w67,w71,w93,w121]) (BT.node 1 (BT.leaf [w14,w16,w56,w71,w82,w93,w121]) (BT.leaf [w14,w16,w56,w71,w103,w121]))))) (BT.node 6 (BT.node 3 (BT.node 1 (BT.leaf [w14,w16,w37,w56,w71,w103,w121]) (BT.node 1 (BT.leaf [w14,w16,w56,w71,w93,w103,w121]) (BT.leaf [w14,w16,w37,w56,w71,w93,w145]))) (BT.node 1 (BT.leaf [w14,w16,w56,w71,w93,w121,w145]) (BT.node 1 (BT.leaf [w14,w16,w37,w56,w87,w93,w121]) (BT.leaf [w14,w16,w37,w71,w87,w93,w121])))) (BT.node 3 (BT.node 1 (BT.leaf [w14,w16,w37,w56,w71,w109,w121]) (BT.node 1 (BT.leaf [w14,w16,w37,w71,w93,w109,w121]) (BT.leaf [w14,w16,w37,w56,w71,w114,w121]))) (BT.node 1 (BT.leaf [w14,w16,w37,w56,w93,w114,w121]) (BT.node 1 (BT.leaf [w14,w16,w37,w56,w71,w90,w121]) (BT.leaf [w14,w16,w37,w56,w71,w93,w137])))))))) (BT.node 48 (BT.node 24 (BT.node 12 (BT.node 6 (BT.node 3 (BT.node 1 (BT.leaf [w16,w37,w56,w71,w93,w121,w147]) (BT.node 1 (BT.leaf [w14,w37,w56,w71,w93,w121,w144]) (BT.leaf [w14,w16,w56,w71,w93,w121,w128]))) (BT.node 1 (BT.leaf [w14,w16,w37,w71,w93,w117,w121]) (BT.node 1 (BT.leaf [w14,w16,w37,w56,w93,w112,w121]) (BT.leaf [w14,w16,w37,w56,w71,w89,w121])))) (BT.node 3 (BT.node 1 (BT.leaf [w14,w16,w37,w49,w56,w71,w93]) (BT.node 1 (BT.leaf [w14,w19,w37,w56,w71,w93,w121]) (BT.leaf [w14,w16,w37,w56,w71,w94,w121]))) (BT.node 1 (BT.leaf [w6,w16,w37,w56,w71,w97,w121]) (BT.node 1 (BT.leaf [w6,w14,w50,w56,w71,w93,w121]) (BT.leaf [w6,w14,w16,w56,w71,w103,w121]))))) (BT.node 6 (BT.node 3 (BT.node 1 (BT.leaf [w11,w26,w37,w56,w71,w93,w121]) (BT.node 1 (BT.leaf [w6,w29,w37,w56,w71,w93,w121]) (BT.leaf [w6,w26,w37,w56,w71,w95,w121]))) (BT.node 1 (BT.leaf [w6,w7,w43,w56,w71,w93,w121]) (BT.node 1 (BT.leaf [w6,w7,w26,w56,w71,w103,w121]) (BT.leaf [w6,w7,w26,w37,w56,w93,w123])))) (BT.node 3 (BT.node 1 (BT.leaf [w6,w7,w26,w37,w56,w71,w137]) (BT.node 1 (BT.leaf [w26,w32,w37,w56,w71,w93,w121]) (BT.leaf [w14,w26,w47,w56,w71,w93,w121]))) (BT.node 1 (BT.leaf [w26,w37,w47,w56,w71,w93,w121]) (BT.node 1 (BT.leaf [w26,w37,w63,w71,w93,w121]) (BT.leaf [w14,w26,w37,w63,w71,w93,w121])))))) (BT.node 12 (BT.node 6 (BT.node 3 (BT.node 1 (BT.leaf [w26,w37,w56,w63,w71,w93,w121]) (BT.node 1 (BT.leaf [w13,w14,w26,w37,w56,w71,w121]) (BT.leaf [w26,w37,w56,w71,w93,w97,w121]))) (BT.node 1 (BT.leaf [w14,w26,w37,w56,w71,w93,w126]) (BT.node 1 (BT.leaf [w26,w37,w56,w71,w93,w121,w126]) (BT.leaf [w14,w43,w56,w71,w93,w121])))) (BT.node 3 (BT.node 1 (BT.leaf [w14,w26,w43,w56,w71,w93,w121]) (BT.node 1 (BT.leaf [w14,w37,w43,w56,w71,w93,w121]) (BT.leaf [w14,w26,w37,w65,w71,w93,w121]))) (BT.node 1 (BT.leaf [w14,w37,w56,w65,w71,w93,w121]) (BT.node 1 (BT.leaf [w14,w26,w37,w56,w80,w93,w121]) (BT.leaf [w14,w37,w56,w71,w80,w93,w121]))))) (BT.node 6 (BT.node 3 (BT.node 1 (BT.leaf [w14,w26,w37,w56,w71,w100,w121]) (BT.node 1 (BT.leaf [w14,w37,w56,w71,w93,w100,w121]) (BT.leaf [w14,w23,w26,w56,w71,w93,w121]))) (BT.node 1 (BT.leaf [w14,w26,w37,w67,w71,w93,w121]) (BT.node 1 (BT.leaf [w14,w26,w56,w71,w82,w93,w121]) (BT.leaf [w14,w26,w56,w71,w103,w121])))) (BT.node 3 (BT.node 1 (BT.leaf [w14,w26,w37,w56,w71,w103,w121]) (BT.node 1 (BT.leaf [w14,w26,w56,w71,w93,w103,w121]) (BT.leaf [w14,w26,w37,w56,w71,w93,w145]))) (BT.node 1 (BT.leaf [w14,w26,w56,w71,w93,w121,w145]) (BT.node 1 (BT.leaf [w14,w26,w37,w56,w87,w93,w121]) (BT.leaf [w14,w26,w37,w71,w87,w93,w121]))))))) (BT.node 24 (BT.node 12 (BT.node 6 (BT.node 3 (BT.node 1 (BT.leaf [w14,w26,w37,w56,w71,w109,w121]) (BT.node 1 (BT.leaf [w14,w26,w37,w71,w93,w109,w121]) (BT.leaf [w14,w26,w37,w71,w93,w121,w133]))) (BT.node 1 (BT.leaf [w14,w26,w37,w56,w71,w114,w121]) (BT.node 1 (BT.leaf [w14,w26,w37,w56,w93,w114,w121]) (BT.leaf [w14,w26,w37,w56,w93,w121,w123])))) (BT.node 3 (BT.node 1 (BT.leaf [w14,w26,w37,w56,w71,w137]) (BT.node 1 (BT.leaf [w14,w26,w37,w56,w71,w93,w137]) (BT.leaf [w14,w26,w37,w56,w71,w121,w137]))) (BT.node 1 (BT.leaf [w26,w37,w56,w71,w93,w121,w147]) (BT.node 1 (BT.leaf [w14,w37,w56,w71,w93,w121,w143]) (BT.leaf [w14,w26,w56,w71,w93,w121,w128]))))) (BT.node 6 (BT.node 3 (BT.node 1 (BT.leaf [w14,w26,w37,w71,w93,w117,w121]) (BT.node 1 (BT.leaf [w14,w26,w37,w56,w93,w112,w121]) (BT.leaf [w14,w26,w37,w56,w71,w89,w121]))) (BT.node 1 (BT.leaf [w14,w26,w37,w49,w56,w71,w93]) (BT.node 1 (BT.leaf [w14,w28,w37,w56,w71,w93,w121]) (BT.leaf [w14,w26,w37,w56,w71,w94,w121])))) (BT.node 3 (BT.node 1 (BT.leaf [w6,w26,w37,w63,w71,w93,w121]) (BT.node 1 (BT.leaf [w6,w14,w43,w56,w71,w93,w121]) (BT.leaf [w6,w14,w26,w56,w71,w103,w121]))) (BT.node 1 (BT.leaf [w6,w14,w26,w37,w56,w71,w137]) (BT.node 1 (BT.leaf [w16,w32,w37,w56,w71,w93,w121]) (BT.leaf [w16,w26,w37,w63,w71,w93,w121])))))) (BT.node 12 (BT.node 6 (BT.node 3 (BT.node 1 (BT.leaf [w16,w26,w37,w56,w71,w97,w121]) (BT.node 1 (BT.leaf [w14,w26,w50,w56,w71,w93,w121]) (BT.leaf [w14,w26,w37,w56,w71,w93,w129]))) (BT.node 1 (BT.leaf [w14,w16,w43,w56,w71,w93,w121]) (BT.node 1 (BT.leaf [w14,w16,w23,w26,w71,w93,w121]) (BT.leaf [w14,w16,w26,w56,w82,w93,w121])))) (BT.node 3 (BT.node 1 (BT.leaf [w14,w16,w26,w56,w71,w103,w121]) (BT.node 1 (BT.leaf [w14,w16,w26,w37,w56,w71,w137]) (BT.leaf [w11,w14,w16,w26,w37,w56,w71,w93,w121]))) (BT.node 1 (BT.leaf [w6,w14,w20,w26,w37,w56,w71,w93,w121]) (BT.node 1 (BT.leaf [w6,w14,w16,w29,w37,w56,w71,w93,w121]) (BT.leaf [w6,w14,w16,w26,w37,w56,w71,w95,w121]))))) (BT.node 6 (BT.node 3 (BT.node 1 (BT.leaf [w6,w7,w16,w32,w37,w56,w71,w93,w121]) (BT.node 1 (BT.leaf [w6,w7,w16,w26,w37,w56,w77,w93,w121]) (BT.leaf [w6,w7,w16,w26,w37,w56,w71,w97,w121]))) (BT.node 1 (BT.leaf [w6,w7,w14,w26,w50,w56,w71,w93,w121]) (BT.node 1 (BT.leaf [w6,w7,w14,w26,w37,w56,w71,w93,w129]) (BT.leaf [w6,w7,w14,w16,w43,w56,w71,w93,w121])))) (BT.node 3 (BT.node 1 (BT.leaf [w1,w6,w7,w14,w16,w37,w56,w71,w93]) (BT.node 1 (BT.leaf [w6,w7,w14,w16,w26,w67,w71,w93,w121]) (BT.leaf [w6,w7,w14,w16,w26,w56,w71,w103,w121]))) (BT.node 1 (BT.leaf [w6,w7,w14,w16,w26,w37,w71,w93,w133]) (BT.node 1 (BT.leaf [w6,w7,w14,w16,w26,w37,w56,w93,w123]) (BT.leaf [w6,w7,w14,w16,w26,w37,w56,w71,w137])))))))))
def R1_reps : List (List ℕ) := btToList R1_bt
set_option maxRecDepth 100000 in
def WITS1 : List (ℕ × ℕ) := [(0,0),(1,1),(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(0,7),(0,8),(0,9),(0,10),(1,11),(1,12),(0,11),(0,12),(0,13),(0,14),(0,15),(0,16),(0,17),(0,18),(1,19),(0,19),(0,20),(0,21),(0,22),(1,23),(1,24),(0,23),(0,24),(0,25),(0,26),(0,27),(0,28),(1,29),(0,29),(0,30),(0,31),(0,32),(0,33),(0,34),(0,35),(0,36),(0,37),(0,38),(0,39),(0,40),(0,41),(0,42),(0,43),(0,44),(0,45),(0,46),(0,47),(0,48),(0,49),(0,50),(0,51),(0,52),(0,53),(0,54),(0,55),(0,56),(0,57),(0,58),(0,59),(0,60),(0,61),(0,62),(0,63),(0,64),(0,65),(0,66),(0,67),(0,68),(0,69),(0,70),(0,71),(0,72),(0,73),(0,74),(0,75),(0,76),(0,77),(0,78),(0,79),(0,80),(0,81),(0,82),(0,83),(0,84),(1,79),(1,80),(1,81),(1,82),(1,83),(1,84),(0,85),(0,86),(1,86),(1,87),(0,88),(1,89),(1,90),(0,91),(1,92),(0,93),(0,87),(1,88),(0,89),(0,90),(1,91),(0,92),(1,93),(0,94),(0,95),(0,96),(0,97),(0,98),(0,99),(0,100),(0,101),(0,102),(0,103),(0,104),(0,105),(0,106),(0,107),(0,108),(0,109),(0,110),(0,111),(0,112),(0,113),(0,114),(0,115),(0,116),(0,117),(0,118),(0,119),(0,120),(0,121),(0,122),(0,123),(0,124),(0,125),(0,126),(0,127),(0,128),(0,129),(0,130),(1,131),(0,131),(0,132),(0,133),(0,134),(0,135),(0,136),(0,137),(0,138),(0,139),(0,140),(0,141),(0,142),(0,143),(0,144),(0,145),(0,146),(0,147),(0,148),(0,149),(0,150),(0,151),(0,152),(0,153),(0,154),(0,155),(0,156),(0,157),(0,158),(0,159),(0,160),(0,161),(0,162),(0,163),(0,164),(0,165),(0,166),(0,167),(0,168),(0,169),(0,170),(0,171),(0,172),(0,173),(0,174),(0,175),(0,176),(0,177),(0,178),(0,179),(0,180),(1,176),(1,177),(1,178),(1,179),(1,180),(0,181),(1,182),(0,182),(0,183),(0,184),(0,185),(0,186),(0,187),(0,188),(0,189),(0,190),(0,191),(0,192),(0,193),(0,194),(0,195),(0,196),(0,197),(0,198),(0,199),(0,200),(0,201),(0,202),(0,203),(0,204),(0,205),(0,206),(0,207),(0,208),(0,209),(0,210),(0,211),(0,212),(0,213),(0,214),(0,215),(0,216),(0,217),(0,218),(0,219),(0,220),(0,221),(0,222),(0,223),(0,224),(0,225),(0,226),(0,227),(0,228),(0,229),(0,230),(0,231),(0,232),(0,233),(0,234),(0,235),(0,236),(0,237),(0,238),(0,239),(0,240),(1,235),(1,236),(1,237),(1,238),(1,239),(1,240),(0,241),(1,242),(1,243),(0,242),(0,243),(0,244),(0,245),(1,246),(1,247),(0,246),(0,247),(0,248),(0,249),(0,250),(1,251),(0,251),(0,252),(0,253),(0,254),(0,255),(0,256),(0,257),(0,258),(0,259),(0,260),(0,261),(0,262),(0,263),(0,264),(0,265),(0,266),(0,267),(0,268),(0,269),(0,270),(0,271),(0,272),(0,273),(0,274),(0,275),(0,276),(0,277),(0,278),(0,279),(0,280),(0,281),(0,282),(0,283),(0,284),(0,285),(0,286),(0,287),(0,288),(0,289),(0,290),(0,291),(0,292),(0,293),(0,294),(0,295),(0,296),(0,297),(0,298),(0,299),(1,295),(1,296),(1,297),(1,298),(1,299),(0,300),(1,301),(1,302),(0,301),(0,302),(0,303),(0,304),(0,305),(0,306),(0,307),(0,308),(0,309),(0,310),(0,311),(0,312),(0,313),(0,314),(0,315),(0,316),(0,317),(0,318),(0,319),(0,320),(0,321),(0,322),(0,323),(0,324),(0,325),(0,326),(0,327),(0,328),(0,329),(0,330),(0,331),(0,332),(0,333),(0,334),(0,335),(0,336),(0,337),(0,338),(0,339),(0,340),(0,341),(0,342),(0,343),(0,344),(0,345),(0,346),(0,347),(0,348),(0,349),(0,350),(0,351),(0,352),(0,353),(0,354),(0,355),(0,356),(0,357),(1,352),(1,353),(1,354),(1,355),(1,356),(1,357),(0,358),(0,359),(0,360),(0,361),(0,362),(0,363),(0,364),(0,365),(0,366),(0,367),(0,368),(1,369),(1,370),(1,371),(0,369),(0,370),(0,371),(0,372),(0,373),(0,374),(0,375),(0,376),(0,377),(0,378),(0,379),(0,380),(0,381),(0,382),(0,383)]
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def hBnd1_w : {_u : Unit // (expand 8 ROOTS).all (fun c => c.all (fun x => Nat.ble x M2)) = true} := ⟨hAUTS_w.1, by decide +kernel⟩
lemma hBnd1 : (expand 8 ROOTS).all (fun c => c.all (fun x => Nat.ble x M2)) = true := hBnd1_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def hCov1_w : {_u : Unit // covWits AUTS R1_bt (expand 8 ROOTS) WITS1 = true} := ⟨hBnd1_w.1, by decide +kernel⟩
lemma hCov1 : covWits AUTS R1_bt (expand 8 ROOTS) WITS1 = true := hCov1_w.2
set_option maxRecDepth 100000 in
def R2_bt : BT (List ℕ) := BT.node 671 (BT.node 335 (BT.node 167 (BT.node 83 (BT.node 41 (BT.node 20 (BT.node 10 (BT.node 5 (BT.node 2 (BT.node 1 (BT.leaf [w14,w21,w26,w37,w56,w71]) (BT.leaf [w11,w16,w26,w37,w56,w77])) (BT.node 1 (BT.leaf [w11,w14,w26,w50,w56,w71]) (BT.node 1 (BT.leaf [w11,w14,w16,w26,w67,w71]) (BT.leaf [w6,w20,w26,w37,w56,w77])))) (BT.node 2 (BT.node 1 (BT.leaf [w6,w14,w20,w26,w67,w71]) (BT.leaf [w6,w7,w26,w50,w56,w77])) (BT.node 1 (BT.leaf [w6,w7,w16,w26,w67,w77]) (BT.node 1 (BT.leaf [w11,w16,w26,w37,w56,w97]) (BT.leaf [w11,w14,w26,w50,w71,w93]))))) (BT.node 5 (BT.node 2 (BT.node 1 (BT.leaf [w11,w14,w16,w26,w71,w103]) (BT.leaf [w14,w21,w37,w56,w71,w93])) (BT.node 1 (BT.leaf [w14,w16,w37,w56,w71,w96]) (BT.node 1 (BT.leaf [w11,w16,w37,w56,w77,w93]) (BT.leaf [w11,w16,w37,w56,w71,w97])))) (BT.node 2 (BT.node 1 (BT.leaf [w11,w14,w50,w56,w71,w93]) (BT.leaf [w11,w14,w16,w67,w71,w93])) (BT.node 1 (BT.leaf [w11,w14,w16,w56,w71,w103]) (BT.node 1 (BT.leaf [w14,w19,w37,w56,w71,w95]) (BT.leaf [w6,w20,w37,w56,w77,w93])))))) (BT.node 10 (BT.node 5 (BT.node 2 (BT.node 1 (BT.leaf [w6,w20,w37,w56,w71,w97]) (BT.leaf [w6,w14,w20,w67,w71,w93])) (BT.node 1 (BT.leaf [w6,w14,w20,w56,w71,w103]) (BT.node 1 (BT.leaf [w6,w16,w37,w56,w77,w95]) (BT.leaf [w6,w14,w50,w56,w71,w95])))) (BT.node 2 (BT.node 1 (BT.leaf [w6,w14,w16,w67,w71,w95]) (BT.leaf [w6,w7,w50,w56,w77,w93])) (BT.node 1 (BT.leaf [w6,w7,w16,w67,w77,w93]) (BT.node 1 (BT.leaf [w14,w26,w37,w56,w71,w96]) (BT.leaf [w11,w14,w26,w67,w71,w93]))))) (BT.node 5 (BT.node 2 (BT.node 1 (BT.leaf [w11,w14,w26,w56,w71,w103]) (BT.leaf [w6,w14,w26,w67,w71,w95])) (BT.node 1 (BT.leaf [w14,w21,w26,w56,w71,w121]) (BT.node 1 (BT.leaf [w14,w16,w30,w56,w71,w121]) (BT.leaf [w11,w16,w32,w56,w71,w121])))) (BT.node 3 (BT.node 1 (BT.leaf [w11,w14,w26,w56,w71,w129]) (BT.node 1 (BT.leaf [w11,w14,w16,w26,w71,w133]) (BT.leaf [w14,w19,w29,w56,w71,w121]))) (BT.node 1 (BT.leaf [w6,w20,w32,w56,w71,w121]) (BT.node 1 (BT.leaf [w6,w14,w20,w26,w71,w133]) (BT.leaf [w6,w14,w29,w56,w71,w129]))))))) (BT.node 21 (BT.node 10 (BT.node 5 (BT.node 2 (BT.node 1 (BT.leaf [w6,w14,w16,w29,w71,w133]) (BT.leaf [w6,w7,w32,w56,w71,w129])) (BT.node 1 (BT.leaf [w6,w7,w16,w32,w71,w133]) (BT.node 1 (BT.leaf [w16,w30,w37,w56,w71,w121]) (BT.leaf [w11,w16,w43,w56,w71,w121])))) (BT.node 2 (BT.node 1 (BT.leaf [w11,w16,w26,w37,w56,w123]) (BT.leaf [w6,w16,w29,w37,w56,w123])) (BT.node 1 (BT.leaf [w6,w7,w16,w43,w56,w123]) (BT.node 1 (BT.leaf [w14,w26,w39,w56,w71,w121]) (BT.leaf [w14,w26,w37,w59,w71,w121]))))) (BT.node 5 (BT.node 2 (BT.node 1 (BT.leaf [w14,w26,w37,w56,w71,w122]) (BT.leaf [w14,w26,w37,w56,w71,w121,w122])) (BT.node 1 (BT.leaf [w3,w32,w37,w56,w71,w121]) (BT.node 1 (BT.leaf [w3,w14,w43,w56,w71,w121]) (BT.leaf [w1,w3,w14,w37,w56,w71,w121])))) (BT.node 3 (BT.node 1 (BT.leaf [w3,w14,w26,w37,w71,w121,w133]) (BT.node 1 (BT.leaf [w3,w14,w26,w37,w56,w121,w123]) (BT.leaf [w16,w32,w50,w56,w71,w121]))) (BT.node 1 (BT.leaf [w32,w37,w50,w56,w71,w121]) (BT.node 1 (BT.leaf [w16,w32,w37,w64,w71,w121]) (BT.leaf [w32,w37,w56,w64,w71,w121])))))) (BT.node 10 (BT.node 5 (BT.node 2 (BT.node 1 (BT.leaf [w16,w32,w37,w56,w78,w121]) (BT.leaf [w32,w37,w56,w71,w78,w121])) (BT.node 1 (BT.leaf [w32,w37,w56,w71,w129]) (BT.node 1 (BT.leaf [w16,w32,w37,w56,w71,w129]) (BT.leaf [w32,w37,w56,w71,w121,w129])))) (BT.node 2 (BT.node 1 (BT.leaf [w16,w32,w48,w56,w71,w121]) (BT.leaf [w16,w37,w48,w56,w71,w121])) (BT.node 1 (BT.leaf [w16,w37,w56,w66,w71,w121]) (BT.node 1 (BT.leaf [w16,w32,w37,w56,w81,w121]) (BT.leaf [w16,w32,w37,w56,w71,w121,w136]))))) (BT.node 5 (BT.node 2 (BT.node 1 (BT.leaf [w16,w23,w32,w56,w71,w121]) (BT.leaf [w16,w32,w37,w67,w71,w121])) (BT.node 1 (BT.leaf [w16,w32,w56,w71,w82,w121]) (BT.node 1 (BT.leaf [w16,w32,w37,w56,w71,w145]) (BT.leaf [w16,w32,w56,w71,w121,w145])))) (BT.node 3 (BT.node 1 (BT.leaf [w16,w32,w37,w56,w87,w121]) (BT.node 1 (BT.leaf [w16,w32,w37,w71,w87,w121]) (BT.leaf [w16,w32,w37,w71,w121,w133]))) (BT.node 1 (BT.leaf [w16,w32,w37,w56,w121,w123]) (BT.node 1 (BT.leaf [w32,w37,w56,w71,w121,w144]) (BT.leaf [w16,w37,w56,w71,w121,w142])))))))) (BT.node 42 (BT.node 21 (BT.node 10 (BT.node 5 (BT.node 2 (BT.node 1 (BT.leaf [w16,w32,w56,w71,w121,w128]) (BT.leaf [w16,w32,w37,w71,w117,w121])) (BT.node 1 (BT.leaf [w16,w32,w37,w56,w112,w121]) (BT.node 1 (BT.leaf [w16,w32,w37,w49,w56,w71]) (BT.leaf [w16,w32,w47,w56,w71,w121])))) (BT.node 2 (BT.node 1 (BT.leaf [w16,w32,w37,w56,w77,w121]) (BT.leaf [w16,w32,w37,w56,w71,w121,w126])) (BT.node 1 (BT.leaf [w14,w32,w50,w56,w71,w121]) (BT.node 1 (BT.leaf [w14,w32,w37,w56,w71,w129]) (BT.leaf [w14,w32,w37,w56,w71,w121,w129]))))) (BT.node 5 (BT.node 2 (BT.node 1 (BT.leaf [w14,w16,w48,w56,w71,w121]) (BT.leaf [w14,w16,w32,w37,w71,w121,w133])) (BT.node 1 (BT.leaf [w14,w16,w32,w37,w56,w121,w123]) (BT.node 1 (BT.leaf [w26,w32,w50,w56,w71,w121]) (BT.leaf [w26,w32,w37,w56,w71,w129])))) (BT.node 3 (BT.node 1 (BT.leaf [w16,w32,w43,w56,w71,w121]) (BT.node 1 (BT.leaf [w16,w32,w37,w56,w80,w121]) (BT.leaf [w16,w26,w47,w56,w71,w126]))) (BT.node 1 (BT.leaf [w14,w26,w47,w56,w71,w129]) (BT.node 1 (BT.leaf [w26,w37,w47,w56,w71,w129]) (BT.leaf [w16,w43,w47,w56,w71,w121])))))) (BT.node 10 (BT.node 5 (BT.node 2 (BT.node 1 (BT.leaf [w16,w26,w47,w56,w71,w145]) (BT.leaf [w26,w50,w56,w63,w71,w121])) (BT.node 1 (BT.leaf [w26,w37,w63,w64,w71,w121]) (BT.node 1 (BT.leaf [w26,w37,w56,w63,w71,w129]) (BT.leaf [w16,w43,w56,w63,w71,w121])))) (BT.node 2 (BT.node 1 (BT.leaf [w16,w26,w37,w56,w77,w126]) (BT.leaf [w16,w26,w37,w56,w77,w121,w126])) (BT.node 1 (BT.leaf [w14,w26,w50,w56,w77,w121]) (BT.node 1 (BT.leaf [w14,w26,w37,w56,w77,w129]) (BT.leaf [w14,w26,w37,w56,w77,w121,w129]))))) (BT.node 5 (BT.node 2 (BT.node 1 (BT.leaf [w14,w16,w43,w56,w77,w121]) (BT.leaf [w1,w14,w16,w37,w56,w77,w121])) (BT.node 1 (BT.leaf [w14,w16,w26,w37,w77,w121,w133]) (BT.node 1 (BT.leaf [w14,w16,w26,w37,w56,w121,w127]) (BT.leaf [w14,w26,w50,w56,w71,w126])))) (BT.node 3 (BT.node 1 (BT.leaf [w14,w16,w43,w56,w71,w126]) (BT.node 1 (BT.leaf [w26,w50,w56,w71,w121,w126]) (BT.leaf [w16,w43,w56,w71,w121,w126]))) (BT.node 1 (BT.leaf [w16,w26,w56,w71,w126,w145]) (BT.node 1 (BT.leaf [w16,w26,w37,w56,w123,w126]) (BT.leaf [w14,w26,w37,w56,w71,w126,w129]))))))) (BT.node 21 (BT.node 10 (BT.node 5 (BT.node 2 (BT.node 1 (BT.leaf [w1,w14,w16,w37,w56,w71,w126]) (BT.leaf [w14,w16,w26,w37,w71,w126,w133])) (BT.node 1 (BT.leaf [w14,w16,w26,w37,w56,w123,w126]) (BT.node 1 (BT.leaf [w14,w33,w50,w56,w71,w121]) (BT.leaf [w14,w33,w37,w64,w71,w121])))) (BT.node 2 (BT.node 1 (BT.leaf [w14,w33,w37,w56,w78,w121]) (BT.leaf [w14,w16,w53,w56,w71,w121])) (BT.node 1 (BT.leaf [w14,w33,w43,w56,w71,w121]) (BT.node 1 (BT.leaf [w14,w33,w37,w65,w71,w121]) (BT.leaf [w14,w33,w37,w56,w80,w121]))))) (BT.node 5 (BT.node 2 (BT.node 1 (BT.leaf [w14,w26,w53,w56,w71,w121]) (BT.leaf [w14,w50,w53,w56,w71,w121])) (BT.node 1 (BT.leaf [w14,w26,w50,w65,w71,w121]) (BT.node 1 (BT.leaf [w14,w50,w56,w65,w71,w121]) (BT.leaf [w14,w26,w50,w56,w80,w121])))) (BT.node 3 (BT.node 1 (BT.leaf [w14,w50,w56,w71,w80,w121]) (BT.node 1 (BT.leaf [w1,w14,w50,w56,w71,w121]) (BT.leaf [w14,w26,w50,w70,w71,w121]))) (BT.node 1 (BT.leaf [w14,w26,w56,w71,w84,w121]) (BT.node 1 (BT.leaf [w14,w26,w50,w56,w71,w146]) (BT.leaf [w14,w26,w56,w71,w121,w146])))))) (BT.node 10 (BT.node 5 (BT.node 2 (BT.node 1 (BT.leaf [w14,w26,w50,w56,w87,w121]) (BT.leaf [w14,w26,w50,w71,w87,w121])) (BT.node 1 (BT.leaf [w14,w26,w50,w71,w121,w133]) (BT.node 1 (BT.leaf [w14,w26,w50,w56,w121,w123]) (BT.leaf [w26,w50,w56,w71,w121,w147])))) (BT.node 2 (BT.node 1 (BT.leaf [w14,w50,w56,w71,w121,w143]) (BT.leaf [w14,w26,w56,w71,w120,w121])) (BT.node 1 (BT.leaf [w14,w26,w50,w71,w117,w121]) (BT.node 1 (BT.leaf [w14,w26,w50,w56,w112,w121]) (BT.leaf [w14,w26,w49,w50,w56,w71]))))) (BT.node 5 (BT.node 2 (BT.node 1 (BT.leaf [w14,w26,w50,w64,w71,w121]) (BT.leaf [w14,w26,w50,w56,w71,w129])) (BT.node 1 (BT.leaf [w14,w43,w50,w56,w71,w121]) (BT.node 1 (BT.leaf [w14,w26,w50,w67,w71,w121]) (BT.leaf [w14,w26,w50,w56,w71,w145])))) (BT.node 3 (BT.node 1 (BT.leaf [w14,w26,w37,w56,w71,w146]) (BT.node 1 (BT.leaf [w14,w26,w37,w64,w78,w121]) (BT.leaf [w14,w26,w37,w64,w71,w129]))) (BT.node 1 (BT.leaf [w14,w16,w43,w64,w71,w121]) (BT.node 1 (BT.leaf [w14,w43,w56,w64,w71,w121]) (BT.leaf [w14,w37,w64,w65,w71,w121]))))))))) (BT.node 84 (BT.node 42 (BT.node 21 (BT.node 10 (BT.node 5 (BT.node 2 (BT.node 1 (BT.leaf [w14,w26,w37,w64,w87,w121]) (BT.leaf [w14,w26,w37,w56,w78,w129])) (BT.node 1 (BT.leaf [w14,w16,w43,w56,w78,w121]) (BT.node 1 (BT.leaf [w5,w26,w37,w56,w71,w121]) (BT.leaf [w14,w43,w56,w71,w78,w121])))) (BT.node 2 (BT.node 1 (BT.leaf [w14,w37,w56,w78,w80,w121]) (BT.leaf [w14,w26,w37,w78,w87,w121])) (BT.node 1 (BT.leaf [w14,w26,w37,w56,w71,w129,w131]) (BT.node 1 (BT.leaf [w14,w43,w56,w71,w129]) (BT.leaf [w14,w26,w43,w56,w71,w129]))))) (BT.node 5 (BT.node 2 (BT.node 1 (BT.leaf [w14,w37,w43,w56,w71,w129]) (BT.leaf [w14,w26,w37,w65,w71,w129])) (BT.node 1 (BT.leaf [w14,w37,w56,w65,w71,w129]) (BT.node 1 (BT.leaf [w14,w26,w37,w56,w80,w129]) (BT.leaf [w14,w37,w56,w71,w80,w129])))) (BT.node 3 (BT.node 1 (BT.leaf [w1,w14,w37,w56,w71,w129]) (BT.node 1 (BT.leaf [w14,w23,w26,w56,w71,w129]) (BT.leaf [w14,w26,w37,w67,w71,w129]))) (BT.node 1 (BT.leaf [w14,w26,w56,w71,w82,w129]) (BT.node 1 (BT.leaf [w14,w26,w56,w71,w129,w146]) (BT.leaf [w14,w26,w37,w56,w87,w129])))))) (BT.node 10 (BT.node 5 (BT.node 2 (BT.node 1 (BT.leaf [w14,w26,w37,w71,w87,w129]) (BT.leaf [w14,w26,w37,w71,w129,w135])) (BT.node 1 (BT.leaf [w14,w26,w37,w56,w129,w130]) (BT.node 1 (BT.leaf [w26,w37,w56,w71,w129,w147]) (BT.leaf [w14,w37,w56,w71,w129,w143])))) (BT.node 2 (BT.node 1 (BT.leaf [w14,w26,w56,w71,w128,w129]) (BT.leaf [w14,w26,w37,w71,w117,w129])) (BT.node 1 (BT.leaf [w14,w26,w37,w56,w112,w129]) (BT.node 1 (BT.leaf [w14,w26,w36,w37,w56,w71]) (BT.leaf [w14,w16,w43,w56,w71,w129]))))) (BT.node 5 (BT.node 2 (BT.node 1 (BT.leaf [w14,w43,w56,w71,w121,w129]) (BT.leaf [w14,w26,w56,w71,w129,w145])) (BT.node 1 (BT.leaf [w14,w26,w37,w71,w129,w133]) (BT.node 1 (BT.leaf [w14,w26,w37,w56,w123,w129]) (BT.leaf [w16,w43,w48,w56,w71,w121])))) (BT.node 3 (BT.node 1 (BT.leaf [w14,w43,w53,w56,w71,w121]) (BT.node 1 (BT.leaf [w14,w16,w43,w68,w71,w121]) (BT.leaf [w14,w16,w56,w71,w83,w121]))) (BT.node 1 (BT.leaf [w14,w16,w43,w56,w87,w121]) (BT.node 1 (BT.leaf [w14,w16,w43,w71,w87,w121]) (BT.leaf [w14,w16,w43,w71,w121,w133]))))))) (BT.node 21 (BT.node 10 (BT.node 5 (BT.node 2 (BT.node 1 (BT.leaf [w14,w16,w43,w56,w121,w123]) (BT.leaf [w16,w43,w56,w71,w121,w147])) (BT.node 1 (BT.leaf [w14,w43,w56,w71,w121,w144]) (BT.node 1 (BT.leaf [w14,w16,w56,w71,w121,w125]) (BT.leaf [w14,w16,w43,w71,w117,w121])))) (BT.node 2 (BT.node 1 (BT.leaf [w14,w16,w43,w56,w112,w121]) (BT.leaf [w14,w16,w43,w49,w56,w71])) (BT.node 1 (BT.leaf [w14,w16,w43,w65,w71,w121]) (BT.node 1 (BT.leaf [w14,w16,w43,w67,w71,w121]) (BT.leaf [w14,w16,w37,w65,w80,w121]))))) (BT.node 5 (BT.node 2 (BT.node 1 (BT.leaf [w14,w16,w37,w65,w87,w121]) (BT.leaf [w14,w16,w37,w80,w87,w121])) (BT.node 1 (BT.leaf [w15,w16,w37,w56,w71,w121]) (BT.node 1 (BT.leaf [w14,w15,w16,w37,w56,w71,w121]) (BT.leaf [w14,w16,w38,w56,w71,w121])))) (BT.node 3 (BT.node 1 (BT.leaf [w14,w25,w26,w56,w71,w121]) (BT.node 1 (BT.leaf [w14,w16,w34,w56,w71,w121]) (BT.leaf [w14,w16,w26,w56,w79,w121]))) (BT.node 1 (BT.leaf [w14,w16,w26,w56,w71,w132]) (BT.node 1 (BT.leaf [w14,w16,w26,w67,w71,w145]) (BT.leaf [w14,w16,w26,w71,w133,w145])))))) (BT.node 10 (BT.node 5 (BT.node 2 (BT.node 1 (BT.leaf [w14,w16,w26,w37,w123,w133]) (BT.leaf [w14,w16,w26,w55,w71,w121])) (BT.node 1 (BT.leaf [w14,w16,w26,w71,w119,w121]) (BT.node 1 (BT.leaf [w19,w32,w37,w56,w71,w121]) (BT.leaf [w14,w19,w43,w56,w71,w121])))) (BT.node 2 (BT.node 1 (BT.leaf [w14,w28,w50,w56,w71,w121]) (BT.leaf [w14,w28,w37,w56,w71,w129])) (BT.node 1 (BT.leaf [w6,w32,w37,w56,w71,w129]) (BT.node 1 (BT.leaf [w6,w14,w43,w56,w71,w129]) (BT.leaf [w14,w21,w26,w37,w56,w71,w121]))))) (BT.node 5 (BT.node 2 (BT.node 1 (BT.leaf [w11,w14,w21,w26,w37,w56,w71,w121]) (BT.leaf [w14,w16,w21,w26,w37,w56,w71,w121])) (BT.node 1 (BT.leaf [w14,w16,w30,w37,w56,w71,w121]) (BT.node 1 (BT.leaf [w11,w14,w16,w30,w37,w56,w71,w121]) (BT.leaf [w14,w16,w26,w30,w37,w56,w71,w121])))) (BT.node 3 (BT.node 1 (BT.leaf [w11,w14,w16,w26,w42,w56,w71,w121]) (BT.node 1 (BT.leaf [w3,w11,w14,w26,w37,w56,w71,w121]) (BT.leaf [w11,w16,w32,w37,w56,w71,w121]))) (BT.node 1 (BT.leaf [w11,w14,w16,w32,w37,w56,w71,w121]) (BT.node 1 (BT.leaf [w11,w16,w26,w32,w37,w56,w71,w121]) (BT.leaf [w11,w16,w26,w37,w56,w77,w121])))))))) (BT.node 42 (BT.node 21 (BT.node 10 (BT.node 5 (BT.node 2 (BT.node 1 (BT.leaf [w11,w14,w16,w26,w37,w56,w77,w121]) (BT.leaf [w11,w16,w26,w37,w56,w71,w77,w121])) (BT.node 1 (BT.leaf [w11,w14,w26,w50,w56,w71,w121]) (BT.node 1 (BT.leaf [w11,w14,w16,w26,w50,w56,w71,w121]) (BT.leaf [w11,w14,w26,w37,w50,w56,w71,w121])))) (BT.node 2 (BT.node 1 (BT.leaf [w11,w14,w26,w37,w56,w64,w71,w121]) (BT.leaf [w11,w14,w26,w37,w56,w71,w129])) (BT.node 1 (BT.leaf [w11,w14,w16,w26,w37,w56,w71,w129]) (BT.node 1 (BT.leaf [w11,w14,w26,w37,w56,w71,w121,w129]) (BT.leaf [w11,w14,w16,w43,w56,w71,w121]))))) (BT.node 5 (BT.node 2 (BT.node 1 (BT.leaf [w11,w14,w16,w26,w43,w56,w71,w121]) (BT.leaf [w11,w14,w16,w37,w43,w56,w71,w121])) (BT.node 1 (BT.leaf [w1,w11,w14,w16,w37,w56,w71]) (BT.node 1 (BT.leaf [w1,w11,w14,w16,w26,w37,w56,w71]) (BT.leaf [w1,w11,w14,w16,w37,w56,w71,w121])))) (BT.node 3 (BT.node 1 (BT.leaf [w11,w14,w16,w26,w67,w71,w121]) (BT.node 1 (BT.leaf [w11,w14,w16,w26,w37,w67,w71,w121]) (BT.leaf [w11,w14,w16,w26,w56,w67,w71,w121]))) (BT.node 1 (BT.leaf [w2,w11,w14,w16,w26,w56,w71,w121]) (BT.node 1 (BT.leaf [w11,w14,w16,w26,w37,w71,w133]) (BT.leaf [w11,w14,w16,w26,w37,w56,w71,w133])))))) (BT.node 10 (BT.node 5 (BT.node 2 (BT.node 1 (BT.leaf [w11,w14,w16,w26,w37,w71,w121,w133]) (BT.leaf [w11,w14,w16,w26,w37,w56,w123])) (BT.node 1 (BT.leaf [w11,w14,w16,w26,w37,w56,w71,w123]) (BT.node 1 (BT.leaf [w11,w14,w16,w26,w37,w56,w121,w123]) (BT.leaf [w11,w14,w19,w26,w37,w56,w71,w121])))) (BT.node 2 (BT.node 1 (BT.leaf [w11,w14,w16,w28,w37,w56,w71,w121]) (BT.leaf [w11,w14,w16,w26,w40,w56,w71,w121])) (BT.node 1 (BT.leaf [w6,w14,w21,w26,w37,w56,w71,w121]) (BT.node 1 (BT.leaf [w6,w14,w16,w30,w37,w56,w71,w121]) (BT.leaf [w6,w11,w16,w32,w37,w56,w71,w121]))))) (BT.node 5 (BT.node 2 (BT.node 1 (BT.leaf [w6,w11,w16,w26,w37,w56,w77,w121]) (BT.leaf [w6,w11,w14,w26,w50,w56,w71,w121])) (BT.node 1 (BT.leaf [w6,w11,w14,w26,w37,w56,w71,w129]) (BT.node 1 (BT.leaf [w6,w11,w14,w16,w43,w56,w71,w121]) (BT.leaf [w1,w6,w11,w14,w16,w37,w56,w71])))) (BT.node 3 (BT.node 1 (BT.leaf [w6,w11,w14,w16,w26,w67,w71,w121]) (BT.node 1 (BT.leaf [w6,w11,w14,w16,w26,w37,w71,w133]) (BT.leaf [w6,w11,w14,w16,w26,w37,w56,w123]))) (BT.node 1 (BT.leaf [w14,w19,w21,w26,w37,w56,w71,w121]) (BT.node 1 (BT.leaf [w14,w19,w29,w37,w56,w71,w121]) (BT.leaf [w6,w14,w20,w28,w37,w56,w71,w121]))))))) (BT.node 21 (BT.node 10 (BT.node 5 (BT.node 2 (BT.node 1 (BT.leaf [w14,w19,w26,w29,w37,w56,w71,w121]) (BT.leaf [w6,w14,w20,w26,w40,w56,w71,w121])) (BT.node 1 (BT.leaf [w6,w20,w32,w37,w56,w71,w121]) (BT.node 1 (BT.leaf [w6,w14,w20,w32,w37,w56,w71,w121]) (BT.leaf [w6,w20,w26,w32,w37,w56,w71,w121])))) (BT.node 2 (BT.node 1 (BT.leaf [w6,w20,w26,w37,w56,w77,w121]) (BT.leaf [w6,w14,w20,w26,w37,w56,w77,w121])) (BT.node 1 (BT.leaf [w6,w20,w26,w37,w56,w71,w77,w121]) (BT.node 1 (BT.leaf [w6,w14,w20,w26,w52,w56,w71,w121]) (BT.leaf [w6,w14,w20,w43,w56,w71,w121]))))) (BT.node 5 (BT.node 2 (BT.node 1 (BT.leaf [w6,w14,w20,w26,w43,w56,w71,w121]) (BT.leaf [w6,w14,w20,w37,w43,w56,w71,w121])) (BT.node 1 (BT.leaf [w1,w6,w14,w20,w37,w56,w71]) (BT.node 1 (BT.leaf [w1,w6,w14,w20,w26,w37,w56,w71]) (BT.leaf [w1,w6,w14,w20,w37,w56,w71,w121])))) (BT.node 3 (BT.node 1 (BT.leaf [w6,w14,w20,w26,w67,w71,w121]) (BT.node 1 (BT.leaf [w6,w14,w20,w26,w37,w67,w71,w121]) (BT.leaf [w6,w14,w20,w26,w56,w67,w71,w121]))) (BT.node 1 (BT.leaf [w2,w6,w14,w20,w26,w56,w71,w121]) (BT.node 1 (BT.leaf [w6,w14,w20,w26,w37,w71,w133]) (BT.leaf [w6,w14,w20,w26,w37,w56,w71,w133])))))) (BT.node 10 (BT.node 5 (BT.node 2 (BT.node 1 (BT.leaf [w6,w14,w20,w26,w37,w71,w121,w133]) (BT.leaf [w6,w14,w20,w26,w37,w56,w123])) (BT.node 1 (BT.leaf [w6,w14,w20,w26,w37,w56,w71,w123]) (BT.node 1 (BT.leaf [w6,w14,w20,w26,w37,w56,w121,w123]) (BT.leaf [w6,w14,w20,w29,w37,w56,w71,w121])))) (BT.node 2 (BT.node 1 (BT.leaf [w6,w14,w20,w26,w41,w56,w71,w121]) (BT.leaf [w6,w14,w19,w29,w37,w56,w71,w121])) (BT.node 1 (BT.leaf [w6,w7,w19,w32,w37,w56,w71,w121]) (BT.node 1 (BT.leaf [w6,w7,w19,w26,w37,w56,w77,w121]) (BT.leaf [w6,w7,w14,w26,w51,w56,w71,w121]))))) (BT.node 5 (BT.node 2 (BT.node 1 (BT.leaf [w6,w7,w14,w19,w43,w56,w71,w121]) (BT.leaf [w1,w6,w7,w14,w19,w37,w56,w71])) (BT.node 1 (BT.leaf [w6,w7,w14,w19,w26,w67,w71,w121]) (BT.node 1 (BT.leaf [w6,w7,w14,w19,w26,w37,w71,w133]) (BT.leaf [w6,w7,w14,w19,w26,w37,w56,w123])))) (BT.node 3 (BT.node 1 (BT.leaf [w14,w19,w20,w26,w37,w56,w71,w121]) (BT.node 1 (BT.leaf [w14,w16,w19,w29,w37,w56,w71,w121]) (BT.leaf [w6,w16,w20,w32,w37,w56,w71,w121]))) (BT.node 1 (BT.leaf [w6,w16,w20,w26,w37,w56,w77,w121]) (BT.node 1 (BT.leaf [w6,w14,w20,w26,w50,w56,w71,w121]) (BT.leaf [w6,w14,w20,w26,w37,w56,w71,w129])))))))))) (BT.node 168 (BT.node 84 (BT.node 42 (BT.node 21 (BT.node 10 (BT.node 5 (BT.node 2 (BT.node 1 (BT.leaf [w6,w14,w16,w20,w43,w56,w71,w121]) (BT.leaf [w1,w6,w14,w16,w20,w37,w56,w71])) (BT.node 1 (BT.leaf [w6,w14,w16,w20,w26,w67,w71,w121]) (BT.node 1 (BT.leaf [w6,w14,w16,w20,w26,w37,w71,w133]) (BT.leaf [w6,w14,w16,w20,w26,w37,w56,w123])))) (BT.node 2 (BT.node 1 (BT.leaf [w14,w16,w28,w30,w37,w56,w71,w121]) (BT.leaf [w6,w14,w16,w29,w40,w56,w71,w121])) (BT.node 1 (BT.leaf [w3,w6,w14,w29,w37,w56,w71,w121]) (BT.node 1 (BT.leaf [w6,w16,w29,w37,w56,w77,w121]) (BT.leaf [w6,w14,w16,w29,w37,w56,w77,w121]))))) (BT.node 5 (BT.node 2 (BT.node 1 (BT.leaf [w6,w16,w29,w37,w56,w71,w77,w121]) (BT.leaf [w6,w14,w29,w50,w56,w71,w121])) (BT.node 1 (BT.leaf [w6,w14,w16,w29,w50,w56,w71,w121]) (BT.node 1 (BT.leaf [w6,w14,w29,w37,w50,w56,w71,w121]) (BT.leaf [w6,w14,w29,w37,w56,w64,w71,w121])))) (BT.node 3 (BT.node 1 (BT.leaf [w6,w14,w29,w37,w56,w71,w129]) (BT.node 1 (BT.leaf [w6,w14,w16,w29,w37,w56,w71,w129]) (BT.leaf [w6,w14,w29,w37,w56,w71,w121,w129]))) (BT.node 1 (BT.leaf [w6,w14,w16,w29,w45,w56,w71,w121]) (BT.node 1 (BT.leaf [w1,w6,w14,w16,w29,w37,w56,w71]) (BT.leaf [w6,w14,w16,w29,w67,w71,w121])))))) (BT.node 10 (BT.node 5 (BT.node 2 (BT.node 1 (BT.leaf [w6,w14,w16,w29,w37,w67,w71,w121]) (BT.leaf [w6,w14,w16,w29,w56,w67,w71,w121])) (BT.node 1 (BT.leaf [w2,w6,w14,w16,w29,w56,w71,w121]) (BT.node 1 (BT.leaf [w6,w14,w16,w29,w37,w71,w133]) (BT.leaf [w6,w14,w16,w29,w37,w56,w71,w133])))) (BT.node 2 (BT.node 1 (BT.leaf [w6,w14,w16,w29,w37,w71,w121,w133]) (BT.leaf [w6,w14,w16,w29,w37,w56,w123])) (BT.node 1 (BT.leaf [w6,w14,w16,w29,w37,w56,w71,w123]) (BT.node 1 (BT.leaf [w6,w14,w16,w29,w37,w56,w121,w123]) (BT.leaf [w6,w14,w16,w29,w41,w56,w71,w121]))))) (BT.node 5 (BT.node 2 (BT.node 1 (BT.leaf [w6,w7,w16,w28,w37,w56,w77,w121]) (BT.leaf [w6,w7,w14,w28,w50,w56,w71,w121])) (BT.node 1 (BT.leaf [w6,w7,w14,w28,w37,w56,w71,w129]) (BT.node 1 (BT.leaf [w6,w7,w14,w16,w44,w56,w71,w121]) (BT.leaf [w1,w6,w7,w14,w16,w37,w56,w71])))) (BT.node 3 (BT.node 1 (BT.leaf [w6,w7,w14,w16,w28,w67,w71,w121]) (BT.node 1 (BT.leaf [w6,w7,w14,w16,w28,w37,w71,w133]) (BT.leaf [w6,w7,w14,w16,w28,w37,w56,w123]))) (BT.node 1 (BT.leaf [w14,w16,w28,w29,w37,w56,w71,w121]) (BT.node 1 (BT.leaf [w6,w16,w29,w32,w37,w56,w71,w121]) (BT.leaf [w6,w16,w26,w29,w37,w56,w77,w121]))))))) (BT.node 21 (BT.node 10 (BT.node 5 (BT.node 2 (BT.node 1 (BT.leaf [w6,w14,w26,w29,w50,w56,w71,w121]) (BT.leaf [w6,w14,w26,w29,w37,w56,w71,w129])) (BT.node 1 (BT.leaf [w6,w14,w16,w29,w43,w56,w71,w121]) (BT.node 1 (BT.leaf [w6,w14,w16,w26,w29,w67,w71,w121]) (BT.leaf [w6,w14,w16,w26,w29,w37,w71,w133])))) (BT.node 2 (BT.node 1 (BT.leaf [w6,w14,w16,w26,w29,w37,w56,w123]) (BT.leaf [w6,w7,w16,w32,w40,w56,w71,w121])) (BT.node 1 (BT.leaf [w6,w7,w16,w26,w40,w56,w77,w121]) (BT.node 1 (BT.leaf [w6,w7,w14,w26,w40,w56,w71,w129]) (BT.leaf [w1,w6,w7,w14,w16,w40,w56,w71]))))) (BT.node 5 (BT.node 2 (BT.node 1 (BT.leaf [w6,w7,w14,w16,w26,w40,w71,w133]) (BT.leaf [w6,w7,w14,w16,w26,w40,w56,w123])) (BT.node 1 (BT.leaf [w6,w10,w14,w26,w37,w56,w71,w121]) (BT.node 1 (BT.leaf [w6,w7,w14,w26,w39,w56,w71,w121]) (BT.leaf [w6,w7,w14,w26,w37,w59,w71,w121])))) (BT.node 3 (BT.node 1 (BT.leaf [w6,w7,w14,w26,w37,w56,w71,w122]) (BT.node 1 (BT.leaf [w3,w6,w7,w32,w37,w56,w71,w121]) (BT.leaf [w3,w6,w7,w26,w37,w56,w77,w121]))) (BT.node 1 (BT.leaf [w3,w6,w7,w14,w43,w56,w71,w121]) (BT.node 1 (BT.leaf [w1,w3,w6,w7,w14,w37,w56,w71]) (BT.leaf [w3,w6,w7,w14,w26,w67,w71,w121])))))) (BT.node 10 (BT.node 5 (BT.node 2 (BT.node 1 (BT.leaf [w3,w6,w7,w14,w26,w37,w71,w133]) (BT.leaf [w3,w6,w7,w14,w26,w37,w56,w123])) (BT.node 1 (BT.leaf [w6,w7,w16,w32,w50,w56,w71,w121]) (BT.node 1 (BT.leaf [w6,w7,w32,w37,w56,w64,w71,w121]) (BT.leaf [w6,w7,w32,w37,w56,w71,w129])))) (BT.node 2 (BT.node 1 (BT.leaf [w6,w7,w16,w32,w37,w56,w71,w129]) (BT.leaf [w6,w7,w32,w37,w56,w71,w121,w129])) (BT.node 1 (BT.leaf [w1,w6,w7,w16,w32,w37,w56,w71]) (BT.node 1 (BT.leaf [w6,w7,w16,w32,w56,w67,w71,w121]) (BT.leaf [w2,w6,w7,w16,w32,w56,w71,w121]))))) (BT.node 5 (BT.node 2 (BT.node 1 (BT.leaf [w6,w7,w16,w32,w37,w71,w133]) (BT.leaf [w6,w7,w16,w32,w37,w56,w71,w133])) (BT.node 1 (BT.leaf [w6,w7,w16,w32,w37,w71,w121,w133]) (BT.node 1 (BT.leaf [w6,w7,w16,w32,w37,w56,w123]) (BT.leaf [w6,w7,w16,w32,w37,w56,w71,w123])))) (BT.node 3 (BT.node 1 (BT.leaf [w6,w7,w16,w32,w37,w56,w121,w123]) (BT.node 1 (BT.leaf [w6,w7,w16,w32,w37,w56,w77,w121]) (BT.leaf [w6,w7,w14,w32,w50,w56,w71,w121]))) (BT.node 1 (BT.leaf [w6,w7,w14,w32,w37,w56,w71,w129]) (BT.node 1 (BT.leaf [w6,w7,w14,w16,w32,w67,w71,w121]) (BT.leaf [w6,w7,w14,w16,w32,w37,w71,w133])))))))) (BT.node 42 (BT.node 21 (BT.node 10 (BT.node 5 (BT.node 2 (BT.node 1 (BT.leaf [w6,w7,w14,w16,w32,w37,w56,w123]) (BT.leaf [w6,w7,w26,w32,w37,w56,w71,w129])) (BT.node 1 (BT.leaf [w6,w7,w16,w32,w43,w56,w71,w121]) (BT.node 1 (BT.leaf [w6,w7,w16,w26,w32,w37,w71,w133]) (BT.leaf [w6,w7,w16,w26,w32,w37,w56,w123])))) (BT.node 2 (BT.node 1 (BT.leaf [w6,w7,w26,w50,w56,w77,w121]) (BT.leaf [w6,w7,w16,w26,w50,w56,w77,w121])) (BT.node 1 (BT.leaf [w6,w7,w26,w37,w50,w56,w77,w121]) (BT.node 1 (BT.leaf [w6,w7,w26,w37,w56,w64,w77,w121]) (BT.leaf [w6,w7,w16,w26,w37,w56,w77,w129]))))) (BT.node 5 (BT.node 2 (BT.node 1 (BT.leaf [w6,w7,w16,w37,w43,w56,w77,w121]) (BT.leaf [w1,w6,w7,w16,w37,w56,w77])) (BT.node 1 (BT.leaf [w1,w6,w7,w16,w26,w37,w56,w77]) (BT.node 1 (BT.leaf [w1,w6,w7,w16,w37,w56,w77,w121]) (BT.leaf [w6,w7,w16,w26,w67,w77,w121])))) (BT.node 3 (BT.node 1 (BT.leaf [w6,w7,w16,w26,w37,w67,w77,w121]) (BT.node 1 (BT.leaf [w6,w7,w16,w26,w56,w67,w77,w121]) (BT.leaf [w2,w6,w7,w16,w26,w56,w77,w121]))) (BT.node 1 (BT.leaf [w6,w7,w16,w26,w37,w56,w77,w133]) (BT.node 1 (BT.leaf [w6,w7,w14,w26,w50,w56,w77,w121]) (BT.leaf [w6,w7,w14,w26,w37,w56,w77,w129])))))) (BT.node 10 (BT.node 5 (BT.node 2 (BT.node 1 (BT.leaf [w1,w6,w7,w14,w16,w37,w56,w77]) (BT.leaf [w6,w7,w14,w16,w26,w67,w77,w121])) (BT.node 1 (BT.leaf [w6,w7,w14,w16,w26,w37,w77,w133]) (BT.node 1 (BT.leaf [w6,w7,w26,w50,w56,w71,w77,w121]) (BT.leaf [w6,w7,w16,w43,w56,w71,w77,w121])))) (BT.node 2 (BT.node 1 (BT.leaf [w1,w6,w7,w16,w37,w56,w71,w77]) (BT.leaf [w6,w7,w16,w26,w67,w71,w77,w121])) (BT.node 1 (BT.leaf [w6,w7,w16,w26,w37,w56,w77,w123]) (BT.node 1 (BT.leaf [w1,w6,w7,w14,w50,w56,w71]) (BT.leaf [w1,w6,w7,w14,w26,w50,w56,w71]))))) (BT.node 5 (BT.node 2 (BT.node 1 (BT.leaf [w1,w6,w7,w14,w50,w56,w71,w121]) (BT.leaf [w6,w7,w14,w26,w56,w70,w71,w121])) (BT.node 1 (BT.leaf [w6,w7,w14,w26,w50,w71,w133]) (BT.node 1 (BT.leaf [w6,w7,w14,w26,w50,w56,w71,w133]) (BT.leaf [w6,w7,w14,w26,w50,w71,w121,w133])))) (BT.node 3 (BT.node 1 (BT.leaf [w6,w7,w14,w26,w50,w56,w71,w123]) (BT.node 1 (BT.leaf [w6,w7,w14,w26,w50,w56,w71,w129]) (BT.leaf [w1,w6,w7,w14,w16,w50,w56,w71]))) (BT.node 1 (BT.leaf [w6,w7,w14,w16,w26,w50,w71,w133]) (BT.node 1 (BT.leaf [w6,w7,w14,w43,w50,w56,w71,w121]) (BT.leaf [w1,w6,w7,w14,w37,w50,w56,w71]))))))) (BT.node 21 (BT.node 10 (BT.node 5 (BT.node 2 (BT.node 1 (BT.leaf [w6,w7,w14,w26,w50,w67,w71,w121]) (BT.leaf [w6,w7,w14,w26,w37,w50,w71,w133])) (BT.node 1 (BT.leaf [w6,w7,w14,w26,w37,w50,w56,w123]) (BT.node 1 (BT.leaf [w4,w6,w7,w26,w37,w56,w71,w121]) (BT.leaf [w6,w7,w14,w43,w56,w64,w71,w121])))) (BT.node 2 (BT.node 1 (BT.leaf [w1,w6,w7,w14,w37,w56,w64,w71]) (BT.leaf [w6,w7,w14,w26,w64,w67,w71,w121])) (BT.node 1 (BT.leaf [w6,w7,w14,w26,w37,w64,w71,w133]) (BT.node 1 (BT.leaf [w6,w7,w14,w26,w37,w56,w71,w135]) (BT.leaf [w6,w7,w14,w26,w37,w56,w64,w123]))))) (BT.node 5 (BT.node 2 (BT.node 1 (BT.leaf [w6,w7,w14,w43,w56,w71,w129]) (BT.leaf [w6,w7,w14,w26,w43,w56,w71,w129])) (BT.node 1 (BT.leaf [w6,w7,w14,w37,w43,w56,w71,w129]) (BT.node 1 (BT.leaf [w1,w6,w7,w14,w37,w56,w71,w129]) (BT.leaf [w6,w7,w14,w26,w67,w71,w129])))) (BT.node 3 (BT.node 1 (BT.leaf [w6,w7,w14,w26,w37,w67,w71,w129]) (BT.node 1 (BT.leaf [w6,w7,w14,w26,w56,w67,w71,w129]) (BT.leaf [w2,w6,w7,w14,w26,w56,w71,w129]))) (BT.node 1 (BT.leaf [w6,w7,w14,w16,w43,w56,w71,w129]) (BT.node 1 (BT.leaf [w6,w7,w14,w16,w26,w67,w71,w129]) (BT.leaf [w6,w7,w14,w43,w56,w71,w121,w129])))))) (BT.node 10 (BT.node 5 (BT.node 2 (BT.node 1 (BT.leaf [w6,w7,w14,w26,w67,w71,w121,w129]) (BT.leaf [w6,w7,w14,w26,w37,w71,w129,w133])) (BT.node 1 (BT.leaf [w6,w7,w14,w26,w37,w56,w123,w129]) (BT.node 1 (BT.leaf [w1,w6,w7,w14,w16,w43,w56,w71]) (BT.leaf [w6,w7,w14,w16,w43,w71,w133])))) (BT.node 2 (BT.node 1 (BT.leaf [w6,w7,w14,w16,w43,w56,w71,w133]) (BT.leaf [w6,w7,w14,w16,w43,w71,w121,w133])) (BT.node 1 (BT.leaf [w6,w7,w14,w16,w43,w56,w123]) (BT.node 1 (BT.leaf [w6,w7,w14,w16,w43,w56,w71,w123]) (BT.leaf [w6,w7,w14,w16,w43,w56,w121,w123]))))) (BT.node 5 (BT.node 2 (BT.node 1 (BT.leaf [w6,w7,w14,w16,w26,w43,w71,w133]) (BT.leaf [w6,w7,w14,w16,w26,w43,w56,w123])) (BT.node 1 (BT.leaf [w6,w7,w14,w16,w43,w67,w71,w121]) (BT.node 1 (BT.leaf [w6,w7,w14,w16,w37,w43,w71,w133]) (BT.leaf [w6,w7,w14,w16,w37,w43,w56,w123])))) (BT.node 3 (BT.node 1 (BT.leaf [w1,w6,w8,w14,w16,w37,w56,w71]) (BT.node 1 (BT.leaf [w1,w6,w7,w15,w16,w37,w56,w71]) (BT.leaf [w1,w6,w7,w14,w17,w37,w56,w71]))) (BT.node 1 (BT.leaf [w1,w6,w7,w14,w16,w38,w56,w71]) (BT.node 1 (BT.leaf [w1,w6,w7,w14,w16,w37,w57,w71]) (BT.leaf [w1,w6,w7,w14,w16,w37,w56,w72]))))))))) (BT.node 84 (BT.node 42 (BT.node 21 (BT.node 10 (BT.node 5 (BT.node 2 (BT.node 1 (BT.leaf [w1,w6,w7,w14,w16,w67,w71]) (BT.leaf [w1,w6,w7,w14,w16,w37,w67,w71])) (BT.node 1 (BT.leaf [w1,w6,w7,w14,w16,w56,w67,w71]) (BT.node 1 (BT.leaf [w1,w2,w6,w7,w14,w16,w56,w71]) (BT.leaf [w6,w7,w14,w17,w26,w37,w56,w71])))) (BT.node 2 (BT.node 1 (BT.leaf [w6,w7,w14,w16,w26,w37,w57,w71]) (BT.leaf [w6,w7,w14,w16,w26,w37,w56,w72])) (BT.node 1 (BT.leaf [w1,w6,w7,w14,w16,w26,w67,w71]) (BT.node 1 (BT.leaf [w6,w8,w14,w16,w37,w56,w71,w121]) (BT.leaf [w6,w7,w15,w16,w37,w56,w71,w121]))))) (BT.node 5 (BT.node 2 (BT.node 1 (BT.leaf [w6,w7,w14,w16,w38,w56,w71,w121]) (BT.leaf [w1,w6,w7,w14,w16,w67,w71,w121])) (BT.node 1 (BT.leaf [w1,w6,w7,w14,w16,w37,w71,w133]) (BT.node 1 (BT.leaf [w1,w6,w7,w14,w16,w37,w56,w123]) (BT.leaf [w6,w7,w14,w26,w67,w70,w71,w121])))) (BT.node 3 (BT.node 1 (BT.leaf [w6,w7,w14,w16,w26,w67,w71,w123]) (BT.node 1 (BT.leaf [w6,w7,w14,w16,w26,w37,w67,w123]) (BT.leaf [w6,w7,w14,w16,w26,w67,w71,w133]))) (BT.node 1 (BT.leaf [w6,w9,w14,w16,w26,w56,w71,w121]) (BT.node 1 (BT.leaf [w6,w7,w14,w18,w26,w56,w71,w121]) (BT.leaf [w6,w7,w14,w16,w27,w56,w71,w121])))))) (BT.node 10 (BT.node 5 (BT.node 2 (BT.node 1 (BT.leaf [w6,w7,w14,w16,w26,w58,w71,w121]) (BT.leaf [w2,w6,w7,w14,w16,w26,w71,w133])) (BT.node 1 (BT.leaf [w2,w6,w7,w14,w16,w26,w56,w123]) (BT.node 1 (BT.leaf [w6,w7,w14,w26,w37,w71,w133,w135]) (BT.leaf [w6,w7,w14,w16,w26,w37,w123,w133])))) (BT.node 2 (BT.node 1 (BT.leaf [w11,w16,w32,w56,w93,w121]) (BT.leaf [w11,w16,w26,w56,w97,w121])) (BT.node 1 (BT.leaf [w11,w14,w26,w56,w93,w129]) (BT.node 1 (BT.leaf [w11,w14,w16,w26,w93,w133]) (BT.leaf [w11,w14,w16,w26,w56,w137]))))) (BT.node 5 (BT.node 2 (BT.node 1 (BT.leaf [w6,w7,w32,w56,w93,w129]) (BT.leaf [w6,w7,w16,w32,w93,w133])) (BT.node 1 (BT.leaf [w6,w7,w16,w32,w56,w137]) (BT.node 1 (BT.leaf [w16,w26,w37,w62,w93,w121]) (BT.leaf [w11,w16,w26,w37,w56,w137])))) (BT.node 3 (BT.node 1 (BT.leaf [w6,w16,w26,w37,w61,w137]) (BT.node 1 (BT.leaf [w16,w32,w50,w56,w93,w121]) (BT.leaf [w16,w32,w37,w64,w93,w121]))) (BT.node 1 (BT.leaf [w32,w37,w56,w64,w93,w121]) (BT.node 1 (BT.leaf [w16,w32,w37,w56,w98,w121]) (BT.leaf [w32,w37,w56,w93,w98,w121]))))))) (BT.node 21 (BT.node 10 (BT.node 5 (BT.node 2 (BT.node 1 (BT.leaf [w32,w37,w56,w93,w129]) (BT.leaf [w16,w32,w37,w56,w93,w129])) (BT.node 1 (BT.leaf [w32,w37,w56,w93,w121,w129]) (BT.node 1 (BT.leaf [w16,w32,w48,w56,w93,w121]) (BT.leaf [w16,w37,w56,w66,w93,w121])))) (BT.node 2 (BT.node 1 (BT.leaf [w16,w32,w37,w56,w101,w121]) (BT.leaf [w16,w37,w56,w93,w101,w121])) (BT.node 1 (BT.leaf [w16,w23,w32,w56,w93,w121]) (BT.node 1 (BT.leaf [w16,w32,w56,w93,w103,w121]) (BT.leaf [w16,w32,w37,w56,w93,w145]))))) (BT.node 5 (BT.node 2 (BT.node 1 (BT.leaf [w16,w32,w56,w93,w121,w145]) (BT.leaf [w16,w32,w37,w56,w109,w121])) (BT.node 1 (BT.leaf [w16,w32,w37,w93,w109,w121]) (BT.node 1 (BT.leaf [w16,w32,w37,w93,w121,w133]) (BT.leaf [w16,w32,w37,w56,w137])))) (BT.node 3 (BT.node 1 (BT.leaf [w16,w32,w37,w56,w93,w137]) (BT.node 1 (BT.leaf [w16,w32,w37,w56,w121,w137]) (BT.leaf [w32,w37,w56,w93,w121,w144]))) (BT.node 1 (BT.leaf [w16,w37,w56,w93,w121,w142]) (BT.node 1 (BT.leaf [w16,w32,w56,w93,w121,w128]) (BT.leaf [w16,w32,w37,w93,w117,w121])))))) (BT.node 10 (BT.node 5 (BT.node 2 (BT.node 1 (BT.leaf [w16,w32,w37,w56,w89,w121]) (BT.leaf [w16,w32,w37,w49,w56,w93])) (BT.node 1 (BT.leaf [w16,w32,w47,w56,w93,w121]) (BT.node 1 (BT.leaf [w16,w32,w37,w56,w97,w121]) (BT.leaf [w14,w32,w37,w56,w93,w129])))) (BT.node 2 (BT.node 1 (BT.leaf [w14,w16,w32,w37,w56,w137]) (BT.leaf [w26,w32,w37,w56,w93,w129])) (BT.node 1 (BT.leaf [w16,w32,w43,w56,w93,w121]) (BT.node 1 (BT.leaf [w16,w32,w37,w56,w100,w121]) (BT.leaf [w16,w26,w37,w56,w101,w121]))))) (BT.node 5 (BT.node 2 (BT.node 1 (BT.leaf [w16,w26,w32,w37,w56,w137]) (BT.leaf [w16,w26,w47,w56,w97,w121])) (BT.node 1 (BT.leaf [w16,w26,w47,w56,w93,w126]) (BT.node 1 (BT.leaf [w14,w26,w47,w56,w93,w129]) (BT.leaf [w14,w16,w24,w26,w93,w121])))) (BT.node 3 (BT.node 1 (BT.leaf [w14,w16,w26,w47,w56,w137]) (BT.node 1 (BT.leaf [w26,w37,w47,w56,w93,w129]) (BT.leaf [w16,w26,w47,w56,w93,w145]))) (BT.node 1 (BT.leaf [w16,w26,w37,w47,w56,w137]) (BT.node 1 (BT.leaf [w26,w37,w63,w64,w93,w121]) (BT.leaf [w26,w37,w56,w63,w93,w129])))))))) (BT.node 42 (BT.node 21 (BT.node 10 (BT.node 5 (BT.node 2 (BT.node 1 (BT.leaf [w16,w26,w37,w56,w110,w121]) (BT.leaf [w16,w26,w37,w56,w63,w137])) (BT.node 1 (BT.leaf [w16,w33,w37,w56,w97,w121]) (BT.node 1 (BT.leaf [w26,w33,w37,w56,w97,w121]) (BT.leaf [w16,w26,w50,w56,w97,w121])))) (BT.node 2 (BT.node 1 (BT.leaf [w16,w26,w37,w64,w97,w121]) (BT.leaf [w26,w37,w56,w64,w97,w121])) (BT.node 1 (BT.leaf [w16,w26,w37,w56,w97,w129]) (BT.node 1 (BT.leaf [w26,w37,w56,w97,w121,w129]) (BT.leaf [w16,w26,w43,w56,w97,w121]))))) (BT.node 5 (BT.node 2 (BT.node 1 (BT.leaf [w16,w26,w37,w65,w97,w121]) (BT.leaf [w16,w37,w56,w65,w97,w121])) (BT.node 1 (BT.leaf [w16,w37,w56,w97,w101,w121]) (BT.node 1 (BT.leaf [w16,w23,w26,w56,w97,w121]) (BT.leaf [w16,w26,w56,w97,w104,w121])))) (BT.node 3 (BT.node 1 (BT.leaf [w16,w26,w37,w56,w97,w145]) (BT.node 1 (BT.leaf [w16,w26,w56,w97,w121,w145]) (BT.leaf [w16,w26,w37,w97,w121,w133]))) (BT.node 1 (BT.leaf [w16,w26,w37,w56,w97,w139]) (BT.node 1 (BT.leaf [w16,w26,w37,w56,w121,w139]) (BT.leaf [w26,w37,w56,w97,w121,w144])))))) (BT.node 10 (BT.node 5 (BT.node 2 (BT.node 1 (BT.leaf [w16,w37,w56,w97,w121,w143]) (BT.leaf [w16,w26,w56,w97,w121,w128])) (BT.node 1 (BT.leaf [w16,w26,w37,w97,w117,w121]) (BT.node 1 (BT.leaf [w16,w26,w37,w56,w88,w121]) (BT.leaf [w16,w26,w37,w49,w56,w97])))) (BT.node 2 (BT.node 1 (BT.leaf [w16,w26,w37,w56,w97,w126]) (BT.leaf [w14,w26,w37,w56,w97,w129])) (BT.node 1 (BT.leaf [w14,w16,w26,w37,w56,w139]) (BT.node 1 (BT.leaf [w26,w37,w56,w93,w97,w129]) (BT.leaf [w16,w37,w56,w97,w100,w121]))))) (BT.node 5 (BT.node 2 (BT.node 1 (BT.leaf [w16,w26,w56,w97,w103,w121]) (BT.leaf [w16,w26,w37,w56,w97,w137])) (BT.node 1 (BT.leaf [w16,w26,w56,w93,w126,w145]) (BT.node 1 (BT.leaf [w16,w26,w37,w56,w126,w137]) (BT.leaf [w14,w33,w50,w56,w93,w121])))) (BT.node 3 (BT.node 1 (BT.leaf [w14,w33,w37,w64,w93,w121]) (BT.node 1 (BT.leaf [w14,w33,w37,w56,w98,w121]) (BT.leaf [w14,w16,w33,w37,w56,w137]))) (BT.node 1 (BT.leaf [w14,w33,w43,w56,w93,w121]) (BT.node 1 (BT.leaf [w14,w33,w37,w65,w93,w121]) (BT.leaf [w14,w33,w37,w56,w100,w121]))))))) (BT.node 21 (BT.node 10 (BT.node 5 (BT.node 2 (BT.node 1 (BT.leaf [w14,w26,w33,w37,w56,w137]) (BT.leaf [w14,w26,w50,w64,w93,w121])) (BT.node 1 (BT.leaf [w14,w26,w50,w56,w98,w121]) (BT.node 1 (BT.leaf [w14,w26,w50,w56,w93,w129]) (BT.leaf [w14,w16,w26,w50,w56,w137])))) (BT.node 2 (BT.node 1 (BT.leaf [w14,w26,w37,w64,w98,w121]) (BT.leaf [w14,w26,w37,w64,w93,w129])) (BT.node 1 (BT.leaf [w14,w16,w26,w37,w64,w137]) (BT.node 1 (BT.leaf [w14,w37,w64,w65,w93,w121]) (BT.leaf [w14,w26,w37,w64,w109,w121]))))) (BT.node 5 (BT.node 2 (BT.node 1 (BT.leaf [w14,w26,w37,w56,w64,w137]) (BT.leaf [w14,w26,w37,w56,w98,w129])) (BT.node 1 (BT.leaf [w14,w16,w26,w37,w56,w140]) (BT.node 1 (BT.leaf [w14,w37,w56,w98,w100,w121]) (BT.leaf [w14,w26,w56,w98,w103,w121])))) (BT.node 3 (BT.node 1 (BT.leaf [w14,w26,w37,w98,w109,w121]) (BT.node 1 (BT.leaf [w14,w26,w37,w56,w98,w137]) (BT.leaf [w14,w26,w37,w56,w93,w140]))) (BT.node 1 (BT.leaf [w14,w26,w43,w56,w93,w129]) (BT.node 1 (BT.leaf [w14,w26,w37,w65,w93,w129]) (BT.leaf [w14,w37,w56,w65,w93,w129])))))) (BT.node 10 (BT.node 5 (BT.node 2 (BT.node 1 (BT.leaf [w14,w26,w37,w56,w100,w129]) (BT.leaf [w14,w37,w56,w93,w100,w129])) (BT.node 1 (BT.leaf [w14,w23,w26,w56,w93,w129]) (BT.node 1 (BT.leaf [w14,w26,w56,w93,w103,w129]) (BT.leaf [w14,w26,w56,w93,w129,w146])))) (BT.node 2 (BT.node 1 (BT.leaf [w14,w26,w37,w56,w109,w129]) (BT.leaf [w14,w26,w37,w93,w109,w129])) (BT.node 1 (BT.leaf [w14,w26,w37,w93,w129,w135]) (BT.node 1 (BT.leaf [w14,w26,w37,w56,w129,w140]) (BT.leaf [w26,w37,w56,w93,w129,w147]))))) (BT.node 5 (BT.node 2 (BT.node 1 (BT.leaf [w14,w37,w56,w93,w129,w143]) (BT.leaf [w14,w26,w56,w93,w128,w129])) (BT.node 1 (BT.leaf [w14,w26,w37,w93,w117,w129]) (BT.node 1 (BT.leaf [w14,w26,w37,w56,w89,w129]) (BT.leaf [w14,w26,w36,w37,w56,w93])))) (BT.node 3 (BT.node 1 (BT.leaf [w14,w26,w56,w93,w129,w145]) (BT.node 1 (BT.leaf [w14,w26,w37,w93,w129,w133]) (BT.leaf [w14,w26,w37,w56,w129,w137]))) (BT.node 1 (BT.leaf [w14,w16,w43,w65,w93,w121]) (BT.node 1 (BT.leaf [w14,w16,w43,w56,w100,w121]) (BT.leaf [w14,w16,w26,w43,w56,w137]))))))))))) (BT.node 335 (BT.node 167 (BT.node 83 (BT.node 41 (BT.node 20 (BT.node 10 (BT.node 5 (BT.node 2 (BT.node 1 (BT.leaf [w14,w16,w37,w65,w100,w121]) (BT.leaf [w14,w16,w26,w37,w65,w137])) (BT.node 1 (BT.leaf [w14,w16,w37,w65,w109,w121]) (BT.node 1 (BT.leaf [w14,w16,w37,w56,w65,w137]) (BT.leaf [w14,w16,w56,w100,w103,w121])))) (BT.node 2 (BT.node 1 (BT.leaf [w14,w16,w37,w100,w109,w121]) (BT.leaf [w14,w25,w26,w56,w93,w121])) (BT.node 1 (BT.leaf [w14,w16,w34,w56,w93,w121]) (BT.node 1 (BT.leaf [w14,w16,w26,w56,w99,w121]) (BT.leaf [w14,w16,w26,w56,w93,w132]))))) (BT.node 5 (BT.node 2 (BT.node 1 (BT.leaf [w14,w16,w23,w26,w56,w137]) (BT.leaf [w14,w16,w26,w103,w109,w121])) (BT.node 1 (BT.leaf [w14,w16,w26,w56,w103,w137]) (BT.node 1 (BT.leaf [w14,w16,w26,w93,w133,w145]) (BT.leaf [w14,w16,w26,w56,w137,w145])))) (BT.node 2 (BT.node 1 (BT.leaf [w14,w16,w26,w37,w109,w137]) (BT.leaf [w14,w16,w26,w37,w133,w137])) (BT.node 1 (BT.leaf [w16,w26,w37,w56,w137,w139]) (BT.node 1 (BT.leaf [w14,w26,w37,w56,w137,w140]) (BT.leaf [w14,w16,w26,w56,w137,w148])))))) (BT.node 10 (BT.node 5 (BT.node 2 (BT.node 1 (BT.leaf [w14,w16,w26,w37,w137,w141]) (BT.leaf [w16,w26,w37,w56,w137,w147])) (BT.node 1 (BT.leaf [w14,w26,w37,w56,w137,w144]) (BT.node 1 (BT.leaf [w14,w16,w37,w56,w137,w143]) (BT.leaf [w14,w16,w26,w56,w128,w137])))) (BT.node 2 (BT.node 1 (BT.leaf [w14,w16,w26,w37,w117,w137]) (BT.leaf [w14,w16,w26,w35,w37,w56])) (BT.node 1 (BT.leaf [w16,w32,w37,w60,w93,w121]) (BT.node 1 (BT.leaf [w16,w26,w37,w60,w97,w121]) (BT.leaf [w14,w26,w37,w60,w93,w129]))))) (BT.node 5 (BT.node 2 (BT.node 1 (BT.leaf [w14,w16,w26,w37,w60,w137]) (BT.leaf [w6,w32,w37,w56,w93,w129])) (BT.node 1 (BT.leaf [w6,w16,w32,w37,w56,w137]) (BT.node 1 (BT.leaf [w14,w16,w26,w75,w93,w121]) (BT.leaf [w11,w14,w26,w71,w93,w129])))) (BT.node 3 (BT.node 1 (BT.leaf [w11,w14,w16,w26,w71,w137]) (BT.node 1 (BT.leaf [w6,w14,w26,w74,w93,w129]) (BT.leaf [w6,w14,w16,w26,w74,w137]))) (BT.node 1 (BT.leaf [w11,w16,w43,w71,w93,w121]) (BT.node 1 (BT.leaf [w11,w16,w26,w71,w103,w121]) (BT.leaf [w11,w16,w26,w37,w93,w123]))))))) (BT.node 21 (BT.node 10 (BT.node 5 (BT.node 2 (BT.node 1 (BT.leaf [w11,w16,w26,w37,w71,w137]) (BT.leaf [w6,w7,w16,w43,w93,w123])) (BT.node 1 (BT.leaf [w6,w7,w16,w43,w71,w137]) (BT.node 1 (BT.leaf [w14,w26,w54,w71,w93,w121]) (BT.leaf [w14,w26,w37,w71,w93,w131])))) (BT.node 2 (BT.node 1 (BT.leaf [w14,w22,w43,w71,w93,w121]) (BT.leaf [w14,w22,w26,w71,w103,w121])) (BT.node 1 (BT.leaf [w14,w22,w26,w37,w71,w137]) (BT.node 1 (BT.leaf [w26,w32,w50,w71,w93,w121]) (BT.leaf [w26,w32,w37,w71,w93,w129]))))) (BT.node 5 (BT.node 2 (BT.node 1 (BT.leaf [w16,w32,w43,w71,w93,w121]) (BT.leaf [w16,w32,w37,w80,w93,w121])) (BT.node 1 (BT.leaf [w16,w32,w37,w71,w100,w121]) (BT.node 1 (BT.leaf [w16,w26,w32,w71,w103,w121]) (BT.leaf [w16,w26,w32,w37,w71,w137])))) (BT.node 3 (BT.node 1 (BT.leaf [w16,w26,w47,w71,w93,w126]) (BT.node 1 (BT.leaf [w14,w26,w47,w71,w93,w129]) (BT.leaf [w14,w16,w26,w47,w71,w137]))) (BT.node 1 (BT.leaf [w26,w37,w47,w71,w93,w129]) (BT.node 1 (BT.leaf [w16,w43,w47,w71,w93,w121]) (BT.leaf [w16,w26,w47,w71,w103,w121])))))) (BT.node 10 (BT.node 5 (BT.node 2 (BT.node 1 (BT.leaf [w16,w26,w47,w71,w93,w145]) (BT.leaf [w16,w26,w37,w47,w71,w137])) (BT.node 1 (BT.leaf [w26,w50,w71,w93,w97,w121]) (BT.node 1 (BT.leaf [w26,w37,w71,w93,w97,w129]) (BT.leaf [w16,w43,w71,w93,w97,w121])))) (BT.node 2 (BT.node 1 (BT.leaf [w16,w37,w71,w97,w100,w121]) (BT.leaf [w16,w26,w71,w97,w103,w121])) (BT.node 1 (BT.leaf [w16,w26,w37,w97,w114,w121]) (BT.node 1 (BT.leaf [w16,w26,w37,w71,w97,w137]) (BT.leaf [w14,w26,w50,w71,w93,w126]))))) (BT.node 5 (BT.node 2 (BT.node 1 (BT.leaf [w14,w16,w43,w71,w93,w126]) (BT.leaf [w14,w16,w26,w71,w103,w126])) (BT.node 1 (BT.leaf [w26,w50,w71,w93,w121,w126]) (BT.node 1 (BT.leaf [w16,w43,w71,w93,w121,w126]) (BT.leaf [w16,w26,w71,w103,w121,w126])))) (BT.node 3 (BT.node 1 (BT.leaf [w16,w26,w71,w93,w126,w145]) (BT.node 1 (BT.leaf [w16,w26,w37,w93,w123,w126]) (BT.leaf [w16,w26,w37,w71,w126,w137]))) (BT.node 1 (BT.leaf [w14,w33,w50,w71,w93,w121]) (BT.node 1 (BT.leaf [w14,w33,w37,w78,w93,w121]) (BT.leaf [w14,w33,w37,w71,w98,w121])))))))) (BT.node 42 (BT.node 21 (BT.node 10 (BT.node 5 (BT.node 2 (BT.node 1 (BT.leaf [w14,w16,w53,w71,w93,w121]) (BT.leaf [w14,w16,w33,w71,w103,w121])) (BT.node 1 (BT.leaf [w14,w16,w33,w37,w71,w137]) (BT.node 1 (BT.leaf [w14,w33,w43,w71,w93,w121]) (BT.leaf [w14,w33,w37,w80,w93,w121])))) (BT.node 2 (BT.node 1 (BT.leaf [w14,w33,w37,w71,w100,w121]) (BT.leaf [w14,w26,w53,w71,w93,w121])) (BT.node 1 (BT.leaf [w14,w26,w33,w71,w103,w121]) (BT.node 1 (BT.leaf [w14,w26,w33,w37,w71,w137]) (BT.leaf [w14,w50,w53,w71,w93,w121]))))) (BT.node 5 (BT.node 2 (BT.node 1 (BT.leaf [w14,w26,w50,w80,w93,w121]) (BT.leaf [w14,w50,w71,w80,w93,w121])) (BT.node 1 (BT.leaf [w14,w26,w50,w71,w100,w121]) (BT.node 1 (BT.leaf [w14,w50,w71,w93,w100,w121]) (BT.leaf [w14,w26,w71,w84,w93,w121])))) (BT.node 3 (BT.node 1 (BT.leaf [w14,w26,w50,w71,w107,w121]) (BT.node 1 (BT.leaf [w14,w26,w71,w93,w107,w121]) (BT.leaf [w14,w26,w50,w71,w93,w146]))) (BT.node 1 (BT.leaf [w14,w26,w71,w93,w121,w146]) (BT.node 1 (BT.leaf [w14,w26,w50,w71,w114,w121]) (BT.leaf [w14,w26,w50,w93,w114,w121])))))) (BT.node 10 (BT.node 5 (BT.node 2 (BT.node 1 (BT.leaf [w14,w26,w50,w93,w121,w123]) (BT.leaf [w14,w26,w50,w71,w137])) (BT.node 1 (BT.leaf [w14,w26,w50,w71,w93,w137]) (BT.node 1 (BT.leaf [w14,w26,w50,w71,w121,w137]) (BT.leaf [w26,w50,w71,w93,w121,w147])))) (BT.node 2 (BT.node 1 (BT.leaf [w14,w50,w71,w93,w121,w143]) (BT.leaf [w14,w26,w71,w93,w120,w121])) (BT.node 1 (BT.leaf [w14,w26,w50,w93,w112,w121]) (BT.node 1 (BT.leaf [w14,w26,w50,w71,w89,w121]) (BT.leaf [w14,w26,w49,w50,w71,w93]))))) (BT.node 5 (BT.node 2 (BT.node 1 (BT.leaf [w14,w26,w50,w71,w98,w121]) (BT.leaf [w14,w26,w50,w71,w93,w129])) (BT.node 1 (BT.leaf [w14,w16,w26,w71,w107,w121]) (BT.node 1 (BT.leaf [w14,w16,w26,w50,w71,w137]) (BT.leaf [w14,w43,w50,w71,w93,w121])))) (BT.node 3 (BT.node 1 (BT.leaf [w14,w26,w50,w71,w103,w121]) (BT.node 1 (BT.leaf [w14,w26,w50,w71,w93,w145]) (BT.leaf [w14,w26,w37,w71,w93,w146]))) (BT.node 1 (BT.leaf [w14,w26,w37,w50,w71,w137]) (BT.node 1 (BT.leaf [w14,w26,w37,w78,w98,w121]) (BT.leaf [w14,w26,w37,w78,w93,w129]))))))) (BT.node 21 (BT.node 10 (BT.node 5 (BT.node 2 (BT.node 1 (BT.leaf [w14,w16,w43,w78,w93,w121]) (BT.leaf [w14,w16,w26,w78,w103,w121])) (BT.node 1 (BT.leaf [w14,w16,w26,w37,w78,w137]) (BT.node 1 (BT.leaf [w14,w43,w71,w78,w93,w121]) (BT.leaf [w14,w37,w78,w80,w93,w121])))) (BT.node 2 (BT.node 1 (BT.leaf [w14,w26,w71,w78,w103,w121]) (BT.leaf [w14,w26,w37,w78,w114,w121])) (BT.node 1 (BT.leaf [w14,w26,w37,w71,w78,w137]) (BT.node 1 (BT.leaf [w14,w26,w37,w71,w98,w129]) (BT.leaf [w14,w16,w43,w71,w98,w121]))))) (BT.node 5 (BT.node 2 (BT.node 1 (BT.leaf [w14,w16,w26,w37,w71,w140]) (BT.leaf [w14,w43,w71,w93,w98,w121])) (BT.node 1 (BT.leaf [w14,w37,w71,w98,w100,w121]) (BT.node 1 (BT.leaf [w14,w26,w71,w98,w103,w121]) (BT.leaf [w14,w26,w37,w98,w114,w121])))) (BT.node 3 (BT.node 1 (BT.leaf [w14,w26,w37,w71,w98,w137]) (BT.node 1 (BT.leaf [w14,w26,w37,w71,w93,w140]) (BT.leaf [w14,w43,w71,w93,w129]))) (BT.node 1 (BT.leaf [w14,w26,w43,w71,w93,w129]) (BT.node 1 (BT.leaf [w14,w37,w43,w71,w93,w129]) (BT.leaf [w14,w26,w37,w80,w93,w129])))))) (BT.node 10 (BT.node 5 (BT.node 2 (BT.node 1 (BT.leaf [w14,w37,w71,w80,w93,w129]) (BT.leaf [w14,w26,w37,w71,w100,w129])) (BT.node 1 (BT.leaf [w14,w37,w71,w93,w100,w129]) (BT.node 1 (BT.leaf [w14,w26,w71,w82,w93,w129]) (BT.leaf [w14,w26,w71,w103,w129])))) (BT.node 2 (BT.node 1 (BT.leaf [w14,w26,w37,w71,w103,w129]) (BT.leaf [w14,w26,w71,w93,w103,w129])) (BT.node 1 (BT.leaf [w14,w26,w71,w93,w129,w146]) (BT.node 1 (BT.leaf [w14,w26,w37,w71,w114,w129]) (BT.leaf [w14,w26,w37,w93,w114,w129]))))) (BT.node 5 (BT.node 2 (BT.node 1 (BT.leaf [w14,w26,w37,w93,w129,w130]) (BT.leaf [w14,w26,w37,w71,w129,w140])) (BT.node 1 (BT.leaf [w26,w37,w71,w93,w129,w147]) (BT.node 1 (BT.leaf [w14,w37,w71,w93,w129,w143]) (BT.leaf [w14,w26,w71,w93,w128,w129])))) (BT.node 3 (BT.node 1 (BT.leaf [w14,w26,w37,w93,w112,w129]) (BT.node 1 (BT.leaf [w14,w26,w37,w71,w89,w129]) (BT.leaf [w14,w26,w36,w37,w71,w93]))) (BT.node 1 (BT.leaf [w14,w16,w43,w71,w93,w129]) (BT.node 1 (BT.leaf [w14,w16,w26,w71,w103,w129]) (BT.leaf [w14,w43,w71,w93,w121,w129]))))))))) (BT.node 84 (BT.node 42 (BT.node 21 (BT.node 10 (BT.node 5 (BT.node 2 (BT.node 1 (BT.leaf [w14,w26,w71,w103,w121,w129]) (BT.leaf [w14,w26,w71,w93,w129,w145])) (BT.node 1 (BT.leaf [w14,w26,w37,w93,w123,w129]) (BT.node 1 (BT.leaf [w14,w26,w37,w71,w129,w137]) (BT.leaf [w16,w43,w48,w71,w93,w121])))) (BT.node 2 (BT.node 1 (BT.leaf [w14,w43,w53,w71,w93,w121]) (BT.leaf [w14,w16,w71,w83,w93,w121])) (BT.node 1 (BT.leaf [w14,w16,w43,w71,w105,w121]) (BT.node 1 (BT.leaf [w14,w16,w71,w93,w105,w121]) (BT.leaf [w14,w16,w43,w71,w114,w121]))))) (BT.node 5 (BT.node 2 (BT.node 1 (BT.leaf [w14,w16,w43,w93,w114,w121]) (BT.leaf [w14,w16,w43,w93,w121,w123])) (BT.node 1 (BT.leaf [w14,w16,w43,w71,w137]) (BT.node 1 (BT.leaf [w14,w16,w43,w71,w93,w137]) (BT.leaf [w14,w16,w43,w71,w121,w137])))) (BT.node 3 (BT.node 1 (BT.leaf [w16,w43,w71,w93,w121,w147]) (BT.node 1 (BT.leaf [w14,w43,w71,w93,w121,w144]) (BT.leaf [w14,w16,w71,w93,w121,w125]))) (BT.node 1 (BT.leaf [w14,w16,w43,w93,w112,w121]) (BT.node 1 (BT.leaf [w14,w16,w43,w71,w89,w121]) (BT.leaf [w14,w16,w43,w49,w71,w93])))))) (BT.node 10 (BT.node 5 (BT.node 2 (BT.node 1 (BT.leaf [w14,w16,w43,w71,w100,w121]) (BT.leaf [w14,w16,w26,w71,w105,w121])) (BT.node 1 (BT.leaf [w14,w16,w26,w43,w71,w137]) (BT.node 1 (BT.leaf [w14,w16,w43,w71,w103,w121]) (BT.leaf [w14,w16,w37,w43,w71,w137])))) (BT.node 2 (BT.node 1 (BT.leaf [w14,w16,w37,w80,w100,w121]) (BT.leaf [w14,w16,w26,w80,w103,w121])) (BT.node 1 (BT.leaf [w14,w16,w26,w37,w80,w137]) (BT.node 1 (BT.leaf [w14,w16,w71,w80,w103,w121]) (BT.leaf [w14,w16,w37,w80,w114,w121]))))) (BT.node 5 (BT.node 2 (BT.node 1 (BT.leaf [w14,w16,w37,w71,w80,w137]) (BT.leaf [w14,w16,w71,w100,w103,w121])) (BT.node 1 (BT.leaf [w14,w16,w37,w100,w114,w121]) (BT.node 1 (BT.leaf [w14,w16,w26,w71,w118,w121]) (BT.leaf [w14,w16,w26,w71,w82,w137])))) (BT.node 3 (BT.node 1 (BT.leaf [w16,w26,w71,w103,w104,w121]) (BT.node 1 (BT.leaf [w14,w26,w71,w103,w107,w121]) (BT.leaf [w14,w16,w71,w103,w105,w121]))) (BT.node 1 (BT.leaf [w14,w16,w26,w103,w121,w123]) (BT.node 1 (BT.leaf [w14,w16,w26,w71,w103,w148]) (BT.leaf [w14,w16,w26,w71,w121,w148]))))))) (BT.node 21 (BT.node 10 (BT.node 5 (BT.node 2 (BT.node 1 (BT.leaf [w16,w26,w71,w103,w121,w147]) (BT.leaf [w14,w26,w71,w103,w121,w144])) (BT.node 1 (BT.leaf [w14,w16,w71,w103,w121,w143]) (BT.node 1 (BT.leaf [w14,w16,w26,w103,w112,w121]) (BT.leaf [w14,w16,w26,w71,w86,w121])))) (BT.node 2 (BT.node 1 (BT.leaf [w14,w16,w26,w49,w71,w103]) (BT.leaf [w14,w16,w26,w71,w103,w145])) (BT.node 1 (BT.leaf [w14,w16,w26,w37,w71,w148]) (BT.node 1 (BT.leaf [w14,w16,w26,w71,w103,w137]) (BT.leaf [w14,w16,w26,w71,w137,w145]))))) (BT.node 5 (BT.node 2 (BT.node 1 (BT.leaf [w14,w16,w26,w37,w114,w137]) (BT.leaf [w14,w16,w26,w37,w123,w137])) (BT.node 1 (BT.leaf [w16,w26,w37,w71,w137,w139]) (BT.node 1 (BT.leaf [w14,w26,w37,w71,w137,w140]) (BT.leaf [w14,w16,w26,w71,w137,w148])))) (BT.node 3 (BT.node 1 (BT.leaf [w14,w16,w26,w37,w137,w138]) (BT.node 1 (BT.leaf [w16,w26,w37,w71,w137,w147]) (BT.leaf [w14,w26,w37,w71,w137,w144]))) (BT.node 1 (BT.leaf [w14,w16,w37,w71,w137,w143]) (BT.node 1 (BT.leaf [w14,w16,w26,w71,w128,w137]) (BT.leaf [w14,w16,w26,w37,w112,w137])))))) (BT.node 10 (BT.node 5 (BT.node 2 (BT.node 1 (BT.leaf [w14,w16,w26,w35,w37,w71]) (BT.leaf [w14,w26,w50,w73,w93,w121])) (BT.node 1 (BT.leaf [w14,w26,w37,w73,w93,w129]) (BT.node 1 (BT.leaf [w14,w16,w43,w73,w93,w121]) (BT.leaf [w14,w16,w26,w73,w103,w121])))) (BT.node 2 (BT.node 1 (BT.leaf [w14,w16,w26,w37,w73,w137]) (BT.leaf [w6,w14,w26,w50,w71,w137])) (BT.node 1 (BT.leaf [w6,w14,w43,w71,w93,w129]) (BT.node 1 (BT.leaf [w6,w14,w26,w71,w103,w129]) (BT.leaf [w6,w14,w16,w43,w71,w137]))))) (BT.node 5 (BT.node 2 (BT.node 1 (BT.leaf [w14,w21,w56,w71,w93,w121]) (BT.leaf [w14,w16,w56,w71,w96,w121])) (BT.node 1 (BT.leaf [w11,w16,w56,w71,w97,w121]) (BT.node 1 (BT.leaf [w14,w19,w56,w71,w95,w121]) (BT.leaf [w6,w20,w56,w71,w97,w121])))) (BT.node 3 (BT.node 1 (BT.leaf [w14,w30,w56,w71,w93,w121]) (BT.node 1 (BT.leaf [w0,w14,w26,w71,w93,w121]) (BT.leaf [w14,w26,w56,w71,w96,w121]))) (BT.node 1 (BT.leaf [w11,w14,w26,w71,w93,w133]) (BT.node 1 (BT.leaf [w11,w14,w26,w56,w71,w137]) (BT.leaf [w14,w28,w56,w71,w95,w121])))))))) (BT.node 42 (BT.node 21 (BT.node 10 (BT.node 5 (BT.node 2 (BT.node 1 (BT.leaf [w6,w14,w29,w71,w93,w133]) (BT.leaf [w6,w14,w29,w56,w71,w137])) (BT.node 1 (BT.leaf [w6,w14,w26,w71,w95,w133]) (BT.node 1 (BT.leaf [w16,w37,w56,w71,w96,w121]) (BT.leaf [w11,w16,w56,w71,w103,w121])))) (BT.node 2 (BT.node 1 (BT.leaf [w16,w47,w56,w71,w97,w121]) (BT.leaf [w16,w47,w56,w71,w93,w126])) (BT.node 1 (BT.leaf [w14,w16,w56,w71,w104,w121]) (BT.node 1 (BT.leaf [w16,w47,w56,w71,w103,w121]) (BT.leaf [w16,w47,w56,w71,w93,w145]))))) (BT.node 5 (BT.node 2 (BT.node 1 (BT.leaf [w16,w37,w56,w71,w104,w121]) (BT.leaf [w50,w56,w63,w71,w93,w121])) (BT.node 1 (BT.leaf [w37,w63,w64,w71,w93,w121]) (BT.node 1 (BT.leaf [w16,w56,w63,w71,w103,w121]) (BT.leaf [w16,w37,w56,w71,w110,w121])))) (BT.node 3 (BT.node 1 (BT.leaf [w16,w37,w56,w77,w97,w121]) (BT.node 1 (BT.leaf [w16,w37,w56,w77,w93,w126]) (BT.leaf [w14,w50,w56,w77,w93,w121]))) (BT.node 1 (BT.leaf [w14,w16,w56,w77,w103,w121]) (BT.node 1 (BT.leaf [w16,w50,w56,w71,w97,w121]) (BT.leaf [w37,w50,w56,w71,w97,w121])))))) (BT.node 10 (BT.node 5 (BT.node 2 (BT.node 1 (BT.leaf [w16,w37,w64,w71,w97,w121]) (BT.leaf [w37,w56,w64,w71,w97,w121])) (BT.node 1 (BT.leaf [w16,w37,w56,w78,w97,w121]) (BT.node 1 (BT.leaf [w37,w56,w71,w78,w97,w121]) (BT.leaf [w16,w37,w56,w71,w97,w129])))) (BT.node 2 (BT.node 1 (BT.leaf [w16,w23,w56,w71,w97,w121]) (BT.leaf [w16,w37,w67,w71,w97,w121])) (BT.node 1 (BT.leaf [w16,w56,w71,w82,w97,w121]) (BT.node 1 (BT.leaf [w16,w56,w71,w97,w104,w121]) (BT.leaf [w16,w37,w56,w71,w97,w145]))))) (BT.node 5 (BT.node 2 (BT.node 1 (BT.leaf [w16,w56,w71,w97,w121,w145]) (BT.leaf [w16,w37,w56,w87,w97,w121])) (BT.node 1 (BT.leaf [w16,w37,w71,w87,w97,w121]) (BT.node 1 (BT.leaf [w16,w37,w56,w97,w115,w121]) (BT.leaf [w16,w37,w56,w71,w97,w139])))) (BT.node 3 (BT.node 1 (BT.leaf [w37,w56,w71,w97,w121,w144]) (BT.node 1 (BT.leaf [w16,w56,w71,w97,w121,w128]) (BT.leaf [w16,w37,w71,w97,w117,w121]))) (BT.node 1 (BT.leaf [w16,w37,w56,w97,w112,w121]) (BT.node 1 (BT.leaf [w16,w37,w56,w71,w88,w121]) (BT.leaf [w16,w37,w49,w56,w71,w97]))))))) (BT.node 21 (BT.node 10 (BT.node 5 (BT.node 2 (BT.node 1 (BT.leaf [w16,w37,w56,w71,w97,w126]) (BT.leaf [w14,w50,w56,w71,w97,w121])) (BT.node 1 (BT.leaf [w50,w56,w71,w93,w97,w121]) (BT.node 1 (BT.leaf [w16,w56,w71,w97,w103,w121]) (BT.leaf [w16,w37,w56,w97,w114,w121])))) (BT.node 2 (BT.node 1 (BT.leaf [w16,w37,w56,w71,w97,w137]) (BT.leaf [w14,w50,w56,w71,w93,w126])) (BT.node 1 (BT.leaf [w14,w16,w56,w71,w103,w126]) (BT.node 1 (BT.leaf [w50,w56,w71,w93,w121,w126]) (BT.leaf [w16,w56,w71,w103,w121,w126]))))) (BT.node 5 (BT.node 2 (BT.node 1 (BT.leaf [w16,w56,w71,w93,w126,w145]) (BT.leaf [w14,w50,w70,w71,w93,w121])) (BT.node 1 (BT.leaf [w14,w56,w71,w84,w93,w121]) (BT.node 1 (BT.leaf [w14,w50,w56,w71,w107,w121]) (BT.leaf [w14,w56,w71,w93,w107,w121])))) (BT.node 3 (BT.node 1 (BT.leaf [w14,w50,w56,w71,w93,w146]) (BT.node 1 (BT.leaf [w14,w50,w56,w87,w93,w121]) (BT.leaf [w14,w50,w71,w87,w93,w121]))) (BT.node 1 (BT.leaf [w14,w50,w56,w71,w109,w121]) (BT.node 1 (BT.leaf [w14,w50,w71,w93,w109,w121]) (BT.leaf [w14,w50,w56,w71,w114,w121])))))) (BT.node 10 (BT.node 5 (BT.node 2 (BT.node 1 (BT.leaf [w14,w50,w56,w93,w114,w121]) (BT.leaf [w14,w50,w56,w71,w90,w121])) (BT.node 1 (BT.leaf [w14,w50,w56,w71,w93,w137]) (BT.node 1 (BT.leaf [w50,w56,w71,w93,w121,w147]) (BT.leaf [w14,w56,w71,w93,w120,w121])))) (BT.node 2 (BT.node 1 (BT.leaf [w14,w50,w71,w93,w117,w121]) (BT.leaf [w14,w50,w56,w93,w112,w121])) (BT.node 1 (BT.leaf [w14,w50,w56,w71,w89,w121]) (BT.node 1 (BT.leaf [w14,w49,w50,w56,w71,w93]) (BT.leaf [w14,w50,w64,w71,w93,w121]))))) (BT.node 5 (BT.node 2 (BT.node 1 (BT.leaf [w14,w50,w56,w71,w98,w121]) (BT.leaf [w14,w50,w56,w71,w93,w129])) (BT.node 1 (BT.leaf [w14,w16,w56,w71,w107,w121]) (BT.node 1 (BT.leaf [w14,w50,w67,w71,w93,w121]) (BT.leaf [w14,w50,w56,w71,w103,w121])))) (BT.node 3 (BT.node 1 (BT.leaf [w14,w50,w56,w71,w93,w145]) (BT.node 1 (BT.leaf [w14,w37,w64,w78,w93,w121]) (BT.leaf [w14,w37,w64,w71,w98,w121]))) (BT.node 1 (BT.leaf [w14,w37,w64,w71,w93,w129]) (BT.node 1 (BT.leaf [w14,w16,w64,w71,w103,w121]) (BT.leaf [w14,w56,w64,w71,w103,w121])))))))))) (BT.node 168 (BT.node 84 (BT.node 42 (BT.node 21 (BT.node 10 (BT.node 5 (BT.node 2 (BT.node 1 (BT.leaf [w14,w37,w64,w87,w93,w121]) (BT.leaf [w14,w37,w64,w71,w109,w121])) (BT.node 1 (BT.leaf [w14,w37,w56,w78,w98,w121]) (BT.node 1 (BT.leaf [w14,w37,w56,w78,w93,w129]) (BT.leaf [w14,w16,w56,w78,w103,w121])))) (BT.node 2 (BT.node 1 (BT.leaf [w14,w56,w71,w78,w103,w121]) (BT.leaf [w14,w37,w78,w87,w93,w121])) (BT.node 1 (BT.leaf [w14,w37,w56,w78,w114,w121]) (BT.node 1 (BT.leaf [w14,w37,w56,w71,w98,w129]) (BT.leaf [w14,w56,w71,w98,w103,w121]))))) (BT.node 5 (BT.node 2 (BT.node 1 (BT.leaf [w14,w37,w71,w98,w109,w121]) (BT.leaf [w14,w37,w56,w98,w114,w121])) (BT.node 1 (BT.leaf [w14,w37,w56,w71,w98,w137]) (BT.node 1 (BT.leaf [w14,w16,w56,w71,w103,w129]) (BT.leaf [w14,w25,w56,w71,w93,w121])))) (BT.node 3 (BT.node 1 (BT.leaf [w14,w16,w56,w79,w93,w121]) (BT.node 1 (BT.leaf [w14,w16,w56,w71,w99,w121]) (BT.leaf [w14,w16,w56,w71,w93,w132]))) (BT.node 1 (BT.leaf [w14,w16,w67,w71,w103,w121]) (BT.node 1 (BT.leaf [w14,w16,w67,w71,w93,w145]) (BT.leaf [w14,w16,w56,w71,w118,w121])))))) (BT.node 10 (BT.node 5 (BT.node 2 (BT.node 1 (BT.leaf [w16,w56,w71,w103,w104,w121]) (BT.leaf [w14,w56,w71,w103,w107,w121])) (BT.node 1 (BT.leaf [w14,w16,w56,w87,w103,w121]) (BT.node 1 (BT.leaf [w14,w16,w71,w87,w103,w121]) (BT.leaf [w14,w16,w71,w103,w111,w121])))) (BT.node 2 (BT.node 1 (BT.leaf [w14,w16,w56,w71,w103,w148]) (BT.leaf [w16,w56,w71,w103,w121,w147])) (BT.node 1 (BT.leaf [w14,w56,w71,w103,w121,w144]) (BT.node 1 (BT.leaf [w14,w16,w71,w103,w117,w121]) (BT.leaf [w14,w16,w56,w103,w112,w121]))))) (BT.node 5 (BT.node 2 (BT.node 1 (BT.leaf [w14,w16,w56,w71,w86,w121]) (BT.leaf [w14,w16,w49,w56,w71,w103])) (BT.node 1 (BT.leaf [w14,w16,w56,w71,w103,w145]) (BT.node 1 (BT.leaf [w14,w16,w71,w103,w109,w121]) (BT.leaf [w14,w16,w56,w71,w103,w137])))) (BT.node 3 (BT.node 1 (BT.leaf [w14,w16,w37,w87,w109,w121]) (BT.node 1 (BT.leaf [w14,w16,w37,w87,w114,w121]) (BT.leaf [w14,w16,w37,w109,w114,w121]))) (BT.node 1 (BT.leaf [w14,w16,w37,w71,w109,w137]) (BT.node 1 (BT.leaf [w14,w16,w37,w56,w114,w137]) (BT.leaf [w16,w37,w56,w71,w91,w121]))))))) (BT.node 21 (BT.node 10 (BT.node 5 (BT.node 2 (BT.node 1 (BT.leaf [w14,w37,w56,w71,w92,w121]) (BT.leaf [w14,w16,w56,w71,w102,w121])) (BT.node 1 (BT.leaf [w14,w16,w37,w71,w108,w121]) (BT.node 1 (BT.leaf [w14,w16,w37,w56,w113,w121]) (BT.leaf [w14,w16,w55,w71,w93,w121])))) (BT.node 2 (BT.node 1 (BT.leaf [w14,w16,w71,w93,w119,w121]) (BT.leaf [w14,w16,w37,w56,w71,w85])) (BT.node 1 (BT.leaf [w14,w16,w37,w56,w71,w106]) (BT.node 1 (BT.leaf [w19,w37,w56,w71,w97,w121]) (BT.leaf [w14,w19,w56,w71,w103,w121]))))) (BT.node 5 (BT.node 2 (BT.node 1 (BT.leaf [w14,w50,w56,w71,w94,w121]) (BT.leaf [w30,w37,w56,w71,w93,w121])) (BT.node 1 (BT.leaf [w26,w37,w56,w71,w96,w121]) (BT.node 1 (BT.leaf [w11,w43,w56,w71,w93,w121]) (BT.leaf [w11,w26,w56,w71,w103,w121])))) (BT.node 3 (BT.node 1 (BT.leaf [w11,w26,w37,w56,w93,w123]) (BT.node 1 (BT.leaf [w11,w26,w37,w56,w71,w137]) (BT.leaf [w28,w37,w56,w71,w95,w121]))) (BT.node 1 (BT.leaf [w6,w29,w56,w71,w103,w121]) (BT.node 1 (BT.leaf [w6,w29,w37,w56,w93,w123]) (BT.leaf [w6,w29,w37,w56,w71,w137])))))) (BT.node 10 (BT.node 5 (BT.node 2 (BT.node 1 (BT.leaf [w6,w43,w56,w71,w95,w121]) (BT.leaf [w6,w26,w37,w56,w95,w123])) (BT.node 1 (BT.leaf [w6,w7,w43,w56,w93,w123]) (BT.node 1 (BT.leaf [w6,w7,w43,w56,w71,w137]) (BT.leaf [w32,w43,w56,w71,w93,w121])))) (BT.node 2 (BT.node 1 (BT.leaf [w32,w37,w56,w80,w93,w121]) (BT.leaf [w32,w37,w56,w71,w100,w121])) (BT.node 1 (BT.leaf [w26,w37,w66,w71,w93,w121]) (BT.node 1 (BT.leaf [w26,w32,w56,w71,w103,w121]) (BT.leaf [w26,w32,w37,w56,w71,w137]))))) (BT.node 5 (BT.node 2 (BT.node 1 (BT.leaf [w26,w47,w56,w71,w93,w126]) (BT.leaf [w14,w26,w47,w56,w71,w137])) (BT.node 1 (BT.leaf [w43,w47,w56,w71,w93,w121]) (BT.node 1 (BT.leaf [w26,w47,w56,w71,w103,w121]) (BT.leaf [w26,w47,w56,w71,w93,w145])))) (BT.node 3 (BT.node 1 (BT.leaf [w26,w37,w69,w71,w93,w121]) (BT.node 1 (BT.leaf [w26,w37,w47,w56,w71,w137]) (BT.leaf [w43,w63,w71,w93,w121]))) (BT.node 1 (BT.leaf [w26,w43,w63,w71,w93,w121]) (BT.node 1 (BT.leaf [w37,w43,w63,w71,w93,w121]) (BT.leaf [w26,w37,w63,w80,w93,w121])))))))) (BT.node 42 (BT.node 21 (BT.node 10 (BT.node 5 (BT.node 2 (BT.node 1 (BT.leaf [w37,w63,w71,w80,w93,w121]) (BT.leaf [w26,w37,w63,w71,w100,w121])) (BT.node 1 (BT.leaf [w37,w63,w71,w93,w100,w121]) (BT.node 1 (BT.leaf [w23,w26,w63,w71,w93,w121]) (BT.leaf [w26,w63,w71,w82,w93,w121])))) (BT.node 2 (BT.node 1 (BT.leaf [w26,w63,w71,w103,w121]) (BT.leaf [w26,w37,w63,w71,w103,w121])) (BT.node 1 (BT.leaf [w26,w63,w71,w93,w103,w121]) (BT.node 1 (BT.leaf [w26,w37,w63,w71,w93,w145]) (BT.leaf [w26,w63,w71,w93,w121,w145]))))) (BT.node 5 (BT.node 2 (BT.node 1 (BT.leaf [w13,w26,w37,w63,w71,w121]) (BT.leaf [w26,w37,w71,w93,w110,w121])) (BT.node 1 (BT.leaf [w26,w37,w71,w93,w121,w134]) (BT.node 1 (BT.leaf [w26,w37,w63,w71,w114,w121]) (BT.leaf [w26,w37,w63,w93,w114,w121])))) (BT.node 3 (BT.node 1 (BT.leaf [w26,w37,w63,w93,w121,w123]) (BT.node 1 (BT.leaf [w26,w37,w63,w71,w137]) (BT.leaf [w26,w37,w63,w71,w93,w137]))) (BT.node 1 (BT.leaf [w26,w37,w63,w71,w121,w137]) (BT.node 1 (BT.leaf [w37,w63,w71,w93,w121,w143]) (BT.leaf [w26,w63,w71,w93,w121,w128])))))) (BT.node 10 (BT.node 5 (BT.node 2 (BT.node 1 (BT.leaf [w26,w37,w71,w93,w116,w121]) (BT.leaf [w26,w37,w63,w93,w112,w121])) (BT.node 1 (BT.leaf [w26,w37,w63,w71,w89,w121]) (BT.node 1 (BT.leaf [w26,w37,w49,w63,w71,w93]) (BT.leaf [w14,w43,w63,w71,w93,w121])))) (BT.node 2 (BT.node 1 (BT.leaf [w14,w26,w63,w71,w103,w121]) (BT.leaf [w14,w26,w37,w63,w71,w137])) (BT.node 1 (BT.leaf [w43,w56,w63,w71,w93,w121]) (BT.node 1 (BT.leaf [w26,w56,w63,w71,w103,w121]) (BT.leaf [w26,w37,w56,w63,w71,w137]))))) (BT.node 5 (BT.node 2 (BT.node 1 (BT.leaf [w14,w31,w37,w56,w71,w121]) (BT.leaf [w14,w26,w46,w56,w71,w121])) (BT.node 1 (BT.leaf [w14,w26,w37,w56,w76,w121]) (BT.node 1 (BT.leaf [w14,w26,w37,w56,w71,w124]) (BT.leaf [w13,w14,w43,w56,w71,w121])))) (BT.node 3 (BT.node 1 (BT.leaf [w43,w56,w71,w93,w97,w121]) (BT.node 1 (BT.leaf [w37,w56,w71,w97,w100,w121]) (BT.leaf [w26,w56,w71,w97,w103,w121]))) (BT.node 1 (BT.leaf [w26,w37,w56,w97,w114,w121]) (BT.node 1 (BT.leaf [w26,w37,w56,w71,w97,w137]) (BT.leaf [w14,w43,w56,w71,w93,w126]))))))) (BT.node 21 (BT.node 10 (BT.node 5 (BT.node 2 (BT.node 1 (BT.leaf [w14,w26,w56,w71,w103,w126]) (BT.leaf [w43,w56,w71,w93,w121,w126])) (BT.node 1 (BT.leaf [w26,w56,w71,w103,w121,w126]) (BT.node 1 (BT.leaf [w26,w56,w71,w93,w126,w145]) (BT.leaf [w26,w37,w56,w93,w123,w126])))) (BT.node 2 (BT.node 1 (BT.leaf [w26,w37,w56,w71,w126,w137]) (BT.leaf [w43,w48,w56,w71,w93,w121])) (BT.node 1 (BT.leaf [w14,w43,w68,w71,w93,w121]) (BT.node 1 (BT.leaf [w14,w56,w71,w83,w93,w121]) (BT.leaf [w14,w43,w56,w71,w105,w121]))))) (BT.node 5 (BT.node 2 (BT.node 1 (BT.leaf [w14,w56,w71,w93,w105,w121]) (BT.leaf [w14,w43,w56,w87,w93,w121])) (BT.node 1 (BT.leaf [w14,w43,w71,w87,w93,w121]) (BT.node 1 (BT.leaf [w14,w43,w56,w71,w109,w121]) (BT.leaf [w14,w43,w71,w93,w109,w121])))) (BT.node 3 (BT.node 1 (BT.leaf [w14,w43,w71,w93,w121,w133]) (BT.node 1 (BT.leaf [w14,w43,w56,w71,w114,w121]) (BT.leaf [w14,w43,w56,w93,w114,w121]))) (BT.node 1 (BT.leaf [w14,w43,w56,w93,w121,w123]) (BT.node 1 (BT.leaf [w14,w43,w56,w71,w137]) (BT.leaf [w14,w43,w56,w71,w93,w137])))))) (BT.node 10 (BT.node 5 (BT.node 2 (BT.node 1 (BT.leaf [w14,w43,w56,w71,w121,w137]) (BT.leaf [w43,w56,w71,w93,w121,w147])) (BT.node 1 (BT.leaf [w14,w56,w71,w93,w121,w125]) (BT.node 1 (BT.leaf [w14,w43,w71,w93,w117,w121]) (BT.leaf [w14,w43,w56,w93,w112,w121])))) (BT.node 2 (BT.node 1 (BT.leaf [w14,w43,w56,w71,w89,w121]) (BT.leaf [w14,w43,w49,w56,w71,w93])) (BT.node 1 (BT.leaf [w14,w43,w65,w71,w93,w121]) (BT.node 1 (BT.leaf [w14,w43,w56,w71,w100,w121]) (BT.leaf [w14,w26,w56,w71,w105,w121]))))) (BT.node 5 (BT.node 2 (BT.node 1 (BT.leaf [w14,w26,w43,w56,w71,w137]) (BT.leaf [w14,w43,w67,w71,w93,w121])) (BT.node 1 (BT.leaf [w14,w43,w56,w71,w103,w121]) (BT.node 1 (BT.leaf [w14,w37,w43,w56,w71,w137]) (BT.leaf [w14,w37,w65,w80,w93,w121])))) (BT.node 3 (BT.node 1 (BT.leaf [w14,w37,w65,w71,w100,w121]) (BT.node 1 (BT.leaf [w14,w26,w65,w71,w103,w121]) (BT.leaf [w14,w26,w37,w65,w71,w137]))) (BT.node 1 (BT.leaf [w14,w56,w65,w71,w103,w121]) (BT.node 1 (BT.leaf [w14,w37,w65,w87,w93,w121]) (BT.leaf [w14,w37,w65,w71,w109,w121]))))))))) (BT.node 84 (BT.node 42 (BT.node 21 (BT.node 10 (BT.node 5 (BT.node 2 (BT.node 1 (BT.leaf [w14,w37,w56,w65,w71,w137]) (BT.leaf [w14,w37,w56,w80,w100,w121])) (BT.node 1 (BT.leaf [w14,w26,w56,w80,w103,w121]) (BT.node 1 (BT.leaf [w14,w26,w37,w56,w80,w137]) (BT.leaf [w14,w56,w71,w80,w103,w121])))) (BT.node 2 (BT.node 1 (BT.leaf [w14,w37,w80,w87,w93,w121]) (BT.leaf [w14,w37,w56,w80,w114,w121])) (BT.node 1 (BT.leaf [w14,w37,w56,w71,w80,w137]) (BT.node 1 (BT.leaf [w14,w56,w71,w100,w103,w121]) (BT.leaf [w14,w37,w71,w100,w109,w121]))))) (BT.node 5 (BT.node 2 (BT.node 1 (BT.leaf [w14,w37,w56,w100,w114,w121]) (BT.leaf [w14,w34,w56,w71,w93,w121])) (BT.node 1 (BT.leaf [w14,w26,w56,w79,w93,w121]) (BT.node 1 (BT.leaf [w14,w26,w56,w71,w99,w121]) (BT.leaf [w14,w26,w56,w71,w93,w132])))) (BT.node 3 (BT.node 1 (BT.leaf [w14,w23,w26,w56,w71,w137]) (BT.node 1 (BT.leaf [w14,w26,w67,w71,w103,w121]) (BT.leaf [w14,w26,w67,w71,w93,w145]))) (BT.node 1 (BT.leaf [w14,w26,w37,w67,w71,w137]) (BT.node 1 (BT.leaf [w14,w26,w56,w71,w118,w121]) (BT.leaf [w14,w26,w56,w71,w82,w137])))))) (BT.node 10 (BT.node 5 (BT.node 2 (BT.node 1 (BT.leaf [w26,w56,w71,w103,w104,w121]) (BT.leaf [w14,w56,w71,w103,w105,w121])) (BT.node 1 (BT.leaf [w14,w26,w56,w87,w103,w121]) (BT.node 1 (BT.leaf [w14,w26,w71,w87,w103,w121]) (BT.leaf [w14,w26,w71,w103,w111,w121])))) (BT.node 2 (BT.node 1 (BT.leaf [w14,w26,w71,w103,w121,w133]) (BT.leaf [w14,w26,w56,w103,w121,w123])) (BT.node 1 (BT.leaf [w14,w26,w56,w71,w103,w148]) (BT.node 1 (BT.leaf [w14,w26,w56,w71,w121,w148]) (BT.leaf [w26,w56,w71,w103,w121,w147]))))) (BT.node 5 (BT.node 2 (BT.node 1 (BT.leaf [w14,w56,w71,w103,w121,w143]) (BT.leaf [w14,w26,w71,w103,w117,w121])) (BT.node 1 (BT.leaf [w14,w26,w56,w103,w112,w121]) (BT.node 1 (BT.leaf [w14,w26,w56,w71,w86,w121]) (BT.leaf [w14,w26,w49,w56,w71,w103])))) (BT.node 3 (BT.node 1 (BT.leaf [w14,w26,w56,w71,w103,w145]) (BT.node 1 (BT.leaf [w14,w26,w37,w56,w71,w148]) (BT.leaf [w14,w26,w71,w103,w109,w121]))) (BT.node 1 (BT.leaf [w14,w26,w56,w71,w103,w137]) (BT.node 1 (BT.leaf [w14,w26,w71,w93,w133,w145]) (BT.leaf [w14,w26,w56,w71,w137,w145]))))))) (BT.node 21 (BT.node 10 (BT.node 5 (BT.node 2 (BT.node 1 (BT.leaf [w14,w26,w37,w87,w109,w121]) (BT.leaf [w14,w26,w37,w56,w87,w137])) (BT.node 1 (BT.leaf [w14,w26,w37,w87,w114,w121]) (BT.node 1 (BT.leaf [w14,w26,w37,w71,w87,w137]) (BT.leaf [w14,w26,w37,w109,w114,w121])))) (BT.node 2 (BT.node 1 (BT.leaf [w14,w26,w37,w71,w109,w137]) (BT.leaf [w14,w26,w37,w93,w123,w133])) (BT.node 1 (BT.leaf [w14,w26,w37,w71,w133,w137]) (BT.node 1 (BT.leaf [w14,w26,w37,w56,w114,w137]) (BT.leaf [w14,w26,w37,w56,w123,w137]))))) (BT.node 5 (BT.node 2 (BT.node 1 (BT.leaf [w26,w37,w56,w71,w137,w139]) (BT.leaf [w14,w26,w56,w71,w137,w148])) (BT.node 1 (BT.leaf [w14,w26,w37,w71,w137,w141]) (BT.node 1 (BT.leaf [w14,w26,w37,w56,w137,w138]) (BT.leaf [w26,w37,w56,w71,w137,w147])))) (BT.node 3 (BT.node 1 (BT.leaf [w14,w37,w56,w71,w137,w143]) (BT.node 1 (BT.leaf [w14,w26,w56,w71,w128,w137]) (BT.leaf [w14,w26,w37,w71,w117,w137]))) (BT.node 1 (BT.leaf [w14,w26,w37,w56,w112,w137]) (BT.node 1 (BT.leaf [w14,w26,w35,w37,w56,w71]) (BT.leaf [w26,w37,w56,w71,w121,w149])))))) (BT.node 10 (BT.node 5 (BT.node 2 (BT.node 1 (BT.leaf [w14,w26,w55,w71,w93,w121]) (BT.leaf [w14,w26,w71,w93,w119,w121])) (BT.node 1 (BT.leaf [w12,w26,w37,w56,w71,w121]) (BT.node 1 (BT.leaf [w28,w37,w63,w71,w93,w121]) (BT.leaf [w14,w28,w56,w71,w103,w121])))) (BT.node 2 (BT.node 1 (BT.leaf [w14,w28,w37,w56,w71,w137]) (BT.leaf [w26,w37,w63,w71,w94,w121])) (BT.node 1 (BT.leaf [w14,w43,w56,w71,w94,w121]) (BT.node 1 (BT.leaf [w6,w43,w63,w71,w93,w121]) (BT.leaf [w6,w26,w63,w71,w103,w121]))))) (BT.node 5 (BT.node 2 (BT.node 1 (BT.leaf [w6,w26,w37,w63,w71,w137]) (BT.leaf [w6,w14,w43,w56,w71,w137])) (BT.node 1 (BT.leaf [w32,w37,w56,w71,w93,w129]) (BT.node 1 (BT.leaf [w16,w32,w56,w82,w93,w121]) (BT.leaf [w16,w32,w56,w71,w103,w121])))) (BT.node 3 (BT.node 1 (BT.leaf [w16,w32,w37,w56,w71,w137]) (BT.node 1 (BT.leaf [w16,w43,w63,w71,w93,w121]) (BT.leaf [w16,w26,w63,w82,w93,w121]))) (BT.node 1 (BT.leaf [w16,w26,w63,w71,w103,w121]) (BT.node 1 (BT.leaf [w16,w26,w37,w63,w71,w137]) (BT.leaf [w16,w43,w56,w71,w97,w121])))))))) (BT.node 42 (BT.node 21 (BT.node 10 (BT.node 5 (BT.node 2 (BT.node 1 (BT.leaf [w16,w26,w56,w82,w97,w121]) (BT.leaf [w14,w26,w50,w56,w71,w137])) (BT.node 1 (BT.leaf [w14,w43,w56,w71,w93,w129]) (BT.node 1 (BT.leaf [w14,w23,w26,w71,w93,w129]) (BT.leaf [w14,w26,w56,w82,w93,w129])))) (BT.node 2 (BT.node 1 (BT.leaf [w14,w26,w56,w71,w103,w129]) (BT.leaf [w14,w16,w43,w56,w71,w137])) (BT.node 1 (BT.leaf [w14,w25,w26,w71,w93,w121]) (BT.node 1 (BT.leaf [w14,w16,w34,w71,w93,w121]) (BT.leaf [w14,w16,w26,w71,w99,w121]))))) (BT.node 5 (BT.node 2 (BT.node 1 (BT.leaf [w14,w16,w26,w71,w93,w132]) (BT.leaf [w14,w16,w23,w26,w71,w137])) (BT.node 1 (BT.leaf [w14,w16,w26,w56,w82,w137]) (BT.node 1 (BT.leaf [w14,w21,w26,w37,w56,w71,w93,w121]) (BT.leaf [w14,w16,w30,w37,w56,w71,w93,w121])))) (BT.node 3 (BT.node 1 (BT.leaf [w14,w16,w26,w37,w56,w71,w96,w121]) (BT.node 1 (BT.leaf [w11,w16,w32,w37,w56,w71,w93,w121]) (BT.leaf [w11,w16,w26,w37,w56,w77,w93,w121]))) (BT.node 1 (BT.leaf [w11,w16,w26,w37,w56,w71,w97,w121]) (BT.node 1 (BT.leaf [w11,w14,w26,w50,w56,w71,w93,w121]) (BT.leaf [w11,w14,w26,w37,w56,w71,w93,w129])))))) (BT.node 10 (BT.node 5 (BT.node 2 (BT.node 1 (BT.leaf [w11,w14,w16,w43,w56,w71,w93,w121]) (BT.leaf [w1,w11,w14,w16,w37,w56,w71,w93])) (BT.node 1 (BT.leaf [w11,w14,w16,w26,w67,w71,w93,w121]) (BT.node 1 (BT.leaf [w11,w14,w16,w26,w56,w71,w103,w121]) (BT.leaf [w11,w14,w16,w26,w37,w71,w93,w133])))) (BT.node 2 (BT.node 1 (BT.leaf [w11,w14,w16,w26,w37,w56,w93,w123]) (BT.leaf [w11,w14,w16,w26,w37,w56,w71,w137])) (BT.node 1 (BT.leaf [w14,w19,w29,w37,w56,w71,w93,w121]) (BT.node 1 (BT.leaf [w14,w19,w26,w37,w56,w71,w95,w121]) (BT.leaf [w6,w20,w32,w37,w56,w71,w93,w121]))))) (BT.node 5 (BT.node 2 (BT.node 1 (BT.leaf [w6,w20,w26,w37,w56,w77,w93,w121]) (BT.leaf [w6,w20,w26,w37,w56,w71,w97,w121])) (BT.node 1 (BT.leaf [w6,w14,w20,w43,w56,w71,w93,w121]) (BT.node 1 (BT.leaf [w1,w6,w14,w20,w37,w56,w71,w93]) (BT.leaf [w6,w14,w20,w26,w67,w71,w93,w121])))) (BT.node 3 (BT.node 1 (BT.leaf [w6,w14,w20,w26,w56,w71,w103,w121]) (BT.node 1 (BT.leaf [w6,w14,w20,w26,w37,w71,w93,w133]) (BT.leaf [w6,w14,w20,w26,w37,w56,w93,w123]))) (BT.node 1 (BT.leaf [w6,w14,w20,w26,w37,w56,w71,w137]) (BT.node 1 (BT.leaf [w14,w16,w28,w37,w56,w71,w95,w121]) (BT.leaf [w6,w16,w29,w37,w56,w77,w93,w121]))))))) (BT.node 21 (BT.node 10 (BT.node 5 (BT.node 2 (BT.node 1 (BT.leaf [w6,w16,w29,w37,w56,w71,w97,w121]) (BT.leaf [w6,w14,w29,w50,w56,w71,w93,w121])) (BT.node 1 (BT.leaf [w6,w14,w29,w37,w56,w71,w93,w129]) (BT.node 1 (BT.leaf [w6,w14,w16,w29,w67,w71,w93,w121]) (BT.leaf [w6,w14,w16,w29,w56,w71,w103,w121])))) (BT.node 2 (BT.node 1 (BT.leaf [w6,w14,w16,w29,w37,w71,w93,w133]) (BT.leaf [w6,w14,w16,w29,w37,w56,w93,w123])) (BT.node 1 (BT.leaf [w6,w14,w16,w29,w37,w56,w71,w137]) (BT.node 1 (BT.leaf [w6,w16,w32,w37,w56,w71,w95,w121]) (BT.leaf [w6,w16,w26,w37,w56,w77,w95,w121]))))) (BT.node 5 (BT.node 2 (BT.node 1 (BT.leaf [w6,w14,w26,w50,w56,w71,w95,w121]) (BT.leaf [w6,w14,w26,w37,w56,w71,w95,w129])) (BT.node 1 (BT.leaf [w6,w14,w16,w43,w56,w71,w95,w121]) (BT.node 1 (BT.leaf [w1,w6,w14,w16,w37,w56,w71,w95]) (BT.leaf [w6,w14,w16,w26,w67,w71,w95,w121])))) (BT.node 3 (BT.node 1 (BT.leaf [w6,w14,w16,w26,w37,w71,w95,w133]) (BT.node 1 (BT.leaf [w6,w14,w16,w26,w37,w56,w95,w123]) (BT.leaf [w6,w7,w32,w37,w56,w71,w93,w129]))) (BT.node 1 (BT.leaf [w6,w7,w16,w32,w56,w71,w103,w121]) (BT.node 1 (BT.leaf [w6,w7,w16,w32,w37,w71,w93,w133]) (BT.leaf [w6,w7,w16,w32,w37,w56,w93,w123])))))) (BT.node 10 (BT.node 5 (BT.node 2 (BT.node 1 (BT.leaf [w6,w7,w16,w32,w37,w56,w71,w137]) (BT.leaf [w6,w7,w26,w50,w56,w77,w93,w121])) (BT.node 1 (BT.leaf [w1,w6,w7,w16,w37,w56,w77,w93]) (BT.node 1 (BT.leaf [w6,w7,w16,w26,w67,w77,w93,w121]) (BT.leaf [w6,w7,w16,w26,w37,w56,w77,w137])))) (BT.node 2 (BT.node 1 (BT.leaf [w6,w7,w16,w43,w56,w71,w97,w121]) (BT.leaf [w1,w6,w7,w16,w37,w56,w71,w97])) (BT.node 1 (BT.leaf [w6,w7,w16,w26,w37,w56,w97,w123]) (BT.node 1 (BT.leaf [w1,w6,w7,w14,w50,w56,w71,w93]) (BT.leaf [w6,w7,w14,w26,w50,w71,w93,w133]))))) (BT.node 5 (BT.node 2 (BT.node 1 (BT.leaf [w6,w7,w14,w26,w50,w56,w71,w137]) (BT.leaf [w6,w7,w14,w43,w56,w71,w93,w129])) (BT.node 1 (BT.leaf [w6,w7,w14,w26,w67,w71,w93,w129]) (BT.node 1 (BT.leaf [w6,w7,w14,w26,w56,w71,w103,w129]) (BT.leaf [w6,w7,w14,w16,w43,w71,w93,w133])))) (BT.node 3 (BT.node 1 (BT.leaf [w6,w7,w14,w16,w43,w56,w93,w123]) (BT.node 1 (BT.leaf [w6,w7,w14,w16,w43,w56,w71,w137]) (BT.leaf [w1,w6,w7,w14,w16,w67,w71,w93]))) (BT.node 1 (BT.leaf [w1,w6,w7,w14,w16,w56,w71,w103]) (BT.node 1 (BT.leaf [w6,w7,w14,w16,w26,w67,w71,w137]) (BT.leaf [w6,w7,w14,w16,w26,w71,w103,w133])))))))))))
def R2_reps : List (List ℕ) := btToList R2_bt
set_option maxRecDepth 100000 in
def WITS2 : List (ℕ × ℕ) := [(0,0),(0,1),(0,2),(0,3),(0,0),(0,4),(0,5),(0,1),(1,4),(0,4),(0,6),(0,7),(0,2),(0,6),(0,3),(1,5),(0,5),(0,7),(0,8),(0,8),(0,9),(0,10),(0,9),(0,10),(0,11),(0,12),(0,13),(0,14),(0,15),(0,16),(0,17),(0,11),(1,18),(0,19),(0,20),(0,21),(0,22),(0,18),(0,12),(0,23),(0,24),(0,25),(0,13),(1,19),(1,23),(0,19),(0,23),(0,26),(0,27),(0,14),(1,20),(0,20),(0,15),(1,24),(0,24),(0,26),(0,16),(1,21),(1,25),(0,21),(0,25),(0,27),(0,17),(1,22),(0,22),(0,28),(0,29),(0,30),(0,28),(0,31),(0,29),(1,31),(0,31),(0,30),(0,32),(0,33),(0,34),(0,35),(0,36),(0,32),(1,37),(0,38),(0,39),(0,37),(0,33),(0,40),(0,41),(0,34),(1,38),(0,38),(0,42),(0,43),(0,35),(1,40),(0,40),(0,42),(0,36),(1,39),(1,41),(0,39),(0,41),(0,43),(0,44),(0,45),(0,46),(0,44),(0,47),(0,45),(0,48),(0,46),(1,47),(0,47),(0,48),(0,49),(0,50),(0,51),(0,52),(0,53),(0,54),(0,55),(0,56),(0,57),(0,53),(0,58),(0,59),(0,60),(0,61),(0,62),(0,63),(0,64),(0,65),(0,66),(0,67),(0,68),(0,69),(0,70),(0,71),(0,72),(0,73),(0,74),(0,75),(0,76),(0,77),(0,78),(0,79),(0,80),(0,81),(0,82),(0,83),(0,84),(0,85),(0,86),(0,53),(0,87),(0,88),(0,89),(0,90),(0,91),(0,92),(0,93),(0,94),(0,95),(0,96),(0,97),(0,98),(0,99),(0,87),(0,100),(0,101),(0,93),(0,102),(0,103),(0,68),(0,104),(0,105),(0,106),(0,107),(0,108),(0,69),(0,88),(0,109),(0,110),(0,111),(0,112),(0,113),(0,114),(0,115),(0,116),(0,117),(0,100),(0,109),(0,118),(0,119),(0,120),(0,121),(0,122),(0,123),(0,89),(0,110),(0,124),(0,125),(0,126),(0,127),(0,117),(0,128),(0,129),(0,130),(0,131),(0,132),(0,133),(0,134),(0,135),(0,90),(0,96),(0,105),(0,111),(0,118),(0,120),(0,135),(0,136),(0,137),(0,138),(0,139),(0,140),(0,141),(0,142),(0,143),(0,144),(0,145),(0,146),(0,147),(0,148),(0,149),(0,150),(0,151),(0,152),(0,153),(0,154),(0,155),(0,58),(0,128),(0,156),(0,157),(0,131),(0,59),(0,158),(0,159),(0,160),(0,161),(0,60),(0,129),(0,156),(0,162),(0,163),(0,164),(0,61),(0,106),(0,165),(0,166),(0,167),(0,62),(0,130),(0,162),(0,168),(0,169),(0,63),(0,170),(0,171),(0,172),(0,143),(0,173),(0,64),(0,91),(0,97),(0,101),(0,102),(0,107),(0,112),(0,174),(0,175),(0,176),(0,177),(0,178),(0,179),(0,180),(0,181),(0,182),(0,183),(0,184),(0,185),(0,161),(0,186),(0,187),(0,188),(0,189),(0,190),(0,191),(0,192),(0,193),(0,194),(0,195),(0,196),(0,65),(0,157),(0,163),(0,168),(0,197),(0,66),(0,92),(0,113),(0,124),(0,198),(0,182),(0,199),(0,145),(0,200),(0,201),(0,54),(0,93),(0,202),(0,108),(0,114),(0,119),(0,121),(0,131),(0,203),(0,164),(0,165),(0,169),(0,171),(0,175),(0,197),(0,198),(0,204),(0,205),(0,206),(0,207),(0,208),(0,209),(0,210),(0,211),(0,212),(0,213),(0,214),(0,215),(0,98),(0,132),(0,135),(0,176),(0,216),(0,103),(0,68),(0,158),(0,177),(0,217),(0,133),(0,137),(0,178),(0,216),(0,218),(0,69),(0,138),(0,166),(0,179),(0,219),(0,99),(0,134),(0,139),(0,180),(0,218),(0,140),(0,172),(0,181),(0,205),(0,220),(0,221),(0,222),(0,223),(0,55),(0,115),(0,125),(0,141),(0,182),(0,72),(0,224),(0,183),(0,225),(0,226),(0,227),(0,73),(0,159),(0,184),(0,217),(0,228),(0,74),(0,143),(0,185),(0,205),(0,75),(0,104),(0,160),(0,161),(0,228),(0,76),(0,122),(0,199),(0,145),(0,229),(0,77),(0,146),(0,167),(0,187),(0,206),(0,219),(0,78),(0,147),(0,173),(0,188),(0,207),(0,220),(0,56),(0,79),(0,94),(0,116),(0,126),(0,148),(0,200),(0,208),(0,229),(0,230),(0,57),(0,80),(0,95),(0,123),(0,127),(0,117),(0,149),(0,201),(0,209),(0,230),(0,150),(0,191),(0,210),(0,81),(0,211),(0,151),(0,192),(0,83),(0,193),(0,231),(0,84),(0,153),(0,194),(0,213),(0,232),(0,85),(0,154),(0,195),(0,214),(0,86),(0,155),(0,215),(0,233),(0,234),(0,235),(0,236),(0,233),(0,237),(0,235),(0,236),(0,237),(0,238),(0,234),(0,238),(0,239),(0,240),(0,241),(0,242),(0,243),(0,244),(0,245),(0,246),(0,247),(0,248),(0,249),(0,250),(0,251),(0,252),(0,253),(0,254),(0,255),(0,256),(0,257),(0,258),(0,259),(0,260),(0,261),(0,262),(0,263),(0,264),(0,265),(0,266),(0,267),(0,268),(0,269),(0,270),(0,271),(0,272),(0,273),(0,274),(0,275),(0,276),(0,277),(0,278),(0,279),(0,280),(0,281),(0,282),(0,283),(0,284),(0,285),(0,286),(0,287),(0,288),(0,289),(0,239),(0,279),(1,290),(1,291),(0,292),(1,293),(0,294),(0,295),(0,296),(0,297),(0,298),(0,299),(0,300),(0,301),(0,302),(0,303),(0,304),(0,305),(0,306),(0,307),(0,308),(0,309),(0,310),(0,311),(0,312),(0,313),(0,314),(0,315),(0,316),(0,317),(0,276),(1,318),(1,319),(0,279),(0,320),(0,321),(0,322),(0,323),(0,324),(0,325),(0,326),(0,327),(0,328),(0,329),(0,241),(1,330),(0,331),(0,332),(0,333),(0,334),(0,335),(0,336),(0,337),(0,338),(0,339),(0,291),(0,320),(0,330),(0,242),(0,280),(1,340),(0,341),(0,342),(0,343),(0,344),(0,345),(0,346),(0,347),(0,348),(0,349),(0,350),(0,351),(0,352),(0,353),(0,354),(0,355),(0,356),(0,357),(0,358),(0,359),(0,360),(0,361),(0,362),(0,363),(0,364),(0,277),(1,318),(1,365),(0,292),(0,280),(0,366),(0,367),(0,368),(0,369),(0,370),(0,371),(0,372),(0,373),(0,293),(0,374),(0,244),(0,375),(0,376),(0,377),(0,378),(0,379),(0,354),(0,380),(0,381),(0,382),(0,278),(1,319),(1,365),(0,294),(0,341),(0,383),(0,384),(0,323),(0,385),(0,369),(0,386),(0,387),(0,388),(1,389),(0,389),(0,390),(0,391),(0,392),(0,246),(1,342),(0,342),(0,393),(0,394),(0,395),(0,396),(0,397),(0,398),(0,399),(0,247),(0,281),(1,281),(1,295),(0,321),(1,331),(0,383),(0,295),(1,321),(0,331),(1,383),(0,393),(0,400),(0,401),(0,402),(0,403),(0,404),(0,405),(0,406),(0,407),(0,408),(0,409),(0,410),(0,411),(0,412),(0,413),(0,248),(1,296),(0,296),(0,393),(0,414),(0,415),(0,416),(0,370),(0,417),(0,418),(0,419),(0,249),(1,297),(1,375),(0,297),(0,375),(0,420),(0,421),(0,405),(0,422),(0,423),(0,250),(0,282),(1,282),(1,298),(0,322),(1,332),(1,343),(0,366),(1,376),(0,384),(0,298),(1,322),(0,332),(0,343),(1,366),(0,376),(1,384),(0,424),(0,425),(0,426),(0,427),(0,394),(0,428),(0,429),(0,430),(0,431),(0,432),(0,433),(0,434),(0,435),(0,436),(0,437),(0,251),(1,299),(1,344),(0,299),(0,344),(0,394),(0,414),(0,438),(0,439),(0,440),(0,441),(0,442),(0,252),(1,300),(1,345),(0,300),(0,345),(0,443),(0,444),(0,445),(0,446),(0,436),(0,447),(0,253),(0,283),(1,283),(1,346),(0,367),(1,377),(0,323),(0,346),(1,367),(0,377),(1,323),(0,415),(0,424),(0,438),(0,443),(0,448),(0,449),(0,450),(0,451),(0,452),(0,453),(0,454),(0,455),(0,254),(1,333),(1,347),(0,333),(0,347),(0,400),(0,425),(0,456),(0,457),(0,458),(0,255),(1,348),(0,348),(0,426),(0,459),(0,460),(0,461),(0,462),(0,463),(0,256),(1,349),(0,349),(0,401),(0,464),(0,427),(0,465),(0,466),(0,467),(0,451),(0,468),(0,469),(0,470),(0,257),(0,284),(1,284),(1,350),(0,368),(1,378),(0,385),(0,350),(1,368),(0,378),(1,385),(0,402),(0,416),(0,420),(0,439),(0,471),(0,472),(0,473),(0,474),(0,475),(0,476),(0,477),(0,478),(0,469),(0,258),(1,334),(1,351),(0,334),(0,351),(0,403),(0,428),(0,456),(0,479),(0,370),(0,480),(0,259),(1,352),(0,352),(0,404),(0,481),(0,474),(0,482),(0,483),(0,484),(0,260),(0,285),(1,285),(1,302),(0,324),(1,335),(0,369),(0,302),(1,324),(0,335),(1,369),(0,395),(0,444),(0,465),(0,471),(0,479),(0,481),(0,485),(0,486),(0,487),(0,488),(0,489),(0,490),(0,491),(0,261),(1,303),(1,379),(0,303),(0,379),(0,421),(0,472),(0,485),(0,492),(0,493),(0,262),(1,304),(0,304),(0,429),(0,459),(0,473),(0,494),(0,370),(0,495),(0,496),(1,497),(0,497),(0,498),(0,499),(0,500),(0,501),(0,502),(0,263),(0,286),(1,286),(1,305),(0,325),(1,336),(0,386),(0,305),(1,325),(0,336),(1,386),(0,396),(0,430),(0,440),(0,445),(0,448),(0,457),(0,460),(0,466),(0,503),(0,504),(0,505),(0,506),(0,507),(0,508),(0,509),(0,264),(1,306),(1,354),(0,306),(0,354),(0,405),(0,431),(0,449),(0,485),(0,510),(1,511),(0,511),(0,512),(0,513),(0,265),(1,307),(0,307),(0,432),(0,450),(0,474),(0,514),(0,515),(0,516),(0,266),(0,287),(1,287),(1,308),(0,326),(1,337),(1,355),(0,371),(1,380),(0,308),(1,326),(0,337),(0,355),(1,371),(0,380),(0,397),(0,417),(0,433),(0,441),(0,446),(0,517),(0,475),(0,480),(0,482),(0,503),(0,510),(0,514),(0,518),(0,267),(1,309),(1,356),(0,309),(0,356),(0,434),(0,461),(0,476),(0,494),(0,504),(0,519),(0,268),(1,310),(1,357),(0,310),(0,357),(0,406),(0,435),(0,467),(0,451),(0,477),(0,505),(0,520),(1,521),(0,521),(0,522),(0,523),(0,524),(0,269),(1,311),(1,358),(0,311),(0,358),(0,407),(0,436),(0,478),(0,506),(0,525),(0,526),(0,270),(0,288),(1,288),(1,312),(0,327),(1,338),(1,359),(0,372),(1,381),(0,387),(0,312),(1,327),(0,338),(0,359),(1,372),(0,381),(1,387),(0,398),(0,408),(0,418),(0,422),(0,442),(0,452),(0,458),(0,462),(0,527),(0,486),(0,492),(0,495),(0,515),(0,525),(0,271),(1,313),(1,360),(0,313),(0,360),(0,409),(0,437),(0,453),(0,468),(0,469),(0,487),(0,370),(0,520),(0,272),(1,314),(1,361),(0,314),(0,361),(0,410),(0,454),(0,483),(0,488),(0,515),(0,528),(0,273),(0,289),(1,289),(1,315),(0,328),(1,339),(1,362),(0,373),(1,382),(0,388),(0,315),(1,328),(0,339),(0,362),(1,373),(0,382),(1,388),(0,399),(0,411),(0,419),(0,423),(0,463),(0,470),(0,489),(0,493),(0,496),(0,516),(0,519),(0,526),(0,274),(1,316),(1,363),(0,316),(0,363),(0,412),(0,447),(0,455),(0,490),(0,370),(0,518),(0,526),(0,275),(1,317),(1,364),(0,317),(0,364),(0,413),(0,484),(0,491),(0,516),(0,528),(0,529),(0,530),(0,531),(0,532),(0,533),(0,529),(0,534),(0,535),(0,536),(0,530),(0,531),(0,534),(0,532),(0,535),(0,533),(0,536),(0,537),(0,538),(0,537),(0,539),(0,538),(1,539),(0,539),(0,540),(0,541),(0,542),(0,543),(0,544),(0,545),(0,546),(0,547),(0,548),(0,549),(0,550),(0,551),(0,552),(0,553),(0,554),(0,555),(0,556),(0,557),(0,558),(0,559),(0,560),(0,561),(0,562),(0,563),(0,564),(0,565),(0,566),(0,567),(0,568),(0,569),(0,570),(0,571),(0,572),(0,573),(0,574),(0,575),(0,576),(0,568),(0,577),(0,578),(0,579),(0,580),(0,581),(0,582),(0,583),(0,584),(0,585),(0,586),(0,549),(0,587),(0,588),(0,589),(0,590),(0,591),(0,592),(0,593),(0,594),(0,595),(0,596),(0,597),(0,598),(0,575),(0,599),(0,600),(0,601),(0,602),(0,603),(0,587),(0,604),(0,605),(0,606),(0,607),(0,608),(0,609),(0,610),(0,611),(0,612),(0,569),(0,577),(0,613),(0,614),(0,615),(0,616),(0,617),(0,551),(0,618),(0,619),(0,578),(0,613),(0,615),(0,620),(0,621),(0,606),(0,589),(0,622),(0,623),(0,624),(0,625),(0,590),(0,626),(0,627),(0,628),(0,629),(0,540),(0,591),(0,622),(0,630),(0,631),(0,632),(0,633),(0,541),(0,592),(0,623),(0,630),(0,634),(0,635),(0,636),(0,542),(0,585),(0,593),(0,637),(0,638),(0,639),(0,543),(0,624),(0,631),(0,634),(0,640),(0,641),(0,544),(0,642),(0,643),(0,644),(0,645),(0,646),(0,545),(0,570),(0,572),(0,579),(0,582),(0,586),(0,614),(0,616),(0,647),(0,648),(0,649),(0,650),(0,651),(0,652),(0,653),(0,654),(0,655),(0,656),(0,657),(0,646),(0,658),(0,659),(0,660),(0,661),(0,662),(0,663),(0,664),(0,546),(0,594),(0,632),(0,635),(0,640),(0,641),(0,547),(0,595),(0,665),(0,666),(0,667),(0,573),(0,596),(0,626),(0,647),(0,668),(0,669),(0,670),(0,597),(0,627),(0,648),(0,668),(0,671),(0,672),(0,549),(0,598),(0,637),(0,649),(0,673),(0,674),(0,574),(0,575),(0,628),(0,650),(0,669),(0,671),(0,617),(0,551),(0,642),(0,651),(0,675),(0,676),(0,552),(0,600),(0,677),(0,652),(0,678),(0,679),(0,680),(0,681),(0,553),(0,618),(0,643),(0,653),(0,675),(0,682),(0,683),(0,554),(0,583),(0,602),(0,555),(0,603),(0,620),(0,665),(0,684),(0,685),(0,556),(0,587),(0,638),(0,655),(0,673),(0,557),(0,644),(0,656),(0,676),(0,682),(0,686),(0,558),(0,604),(0,666),(0,684),(0,687),(0,559),(0,571),(0,576),(0,581),(0,584),(0,588),(0,615),(0,688),(0,625),(0,629),(0,633),(0,636),(0,639),(0,641),(0,689),(0,670),(0,672),(0,674),(0,681),(0,690),(0,691),(0,692),(0,693),(0,694),(0,695),(0,696),(0,697),(0,560),(0,619),(0,645),(0,646),(0,683),(0,686),(0,561),(0,621),(0,606),(0,667),(0,685),(0,687),(0,659),(0,692),(0,562),(0,607),(0,693),(0,608),(0,660),(0,694),(0,564),(0,609),(0,661),(0,695),(0,565),(0,610),(0,662),(0,696),(0,566),(0,663),(0,567),(0,612),(0,698),(0,699),(0,700),(0,701),(0,698),(0,702),(0,703),(0,699),(0,700),(0,702),(0,701),(0,703),(0,704),(0,705),(0,706),(0,704),(0,707),(0,708),(0,705),(1,707),(0,707),(0,706),(1,708),(0,708),(0,709),(0,710),(0,711),(0,712),(0,709),(0,713),(0,714),(0,710),(0,711),(0,713),(0,712),(0,714),(0,715),(0,716),(0,717),(0,718),(0,719),(0,720),(0,721),(0,722),(0,723),(0,724),(0,725),(0,726),(0,727),(0,715),(0,728),(0,729),(0,730),(0,731),(0,732),(0,733),(0,734),(0,735),(0,736),(0,737),(0,738),(0,739),(0,740),(0,741),(0,727),(0,742),(0,716),(0,743),(0,744),(0,745),(0,746),(0,747),(0,748),(0,749),(0,750),(0,751),(0,752),(0,753),(0,754),(0,755),(0,756),(0,757),(0,758),(0,759),(0,760),(0,761),(0,762),(0,720),(0,715),(0,735),(0,742),(0,745),(0,760),(0,763),(0,764),(0,765),(0,766),(0,767),(0,768),(0,769),(0,770),(0,771),(0,772),(0,773),(0,774),(0,775),(0,776),(0,777),(0,778),(0,779),(0,780),(0,781),(0,782),(0,783),(0,784),(0,751),(0,785),(0,786),(0,754),(0,787),(0,788),(0,789),(0,790),(0,791),(0,792),(0,793),(0,752),(0,794),(0,795),(0,796),(0,797),(0,798),(0,799),(0,800),(0,768),(0,801),(0,802),(0,803),(0,753),(0,785),(0,794),(0,804),(0,805),(0,787),(0,806),(0,807),(0,808),(0,809),(0,770),(0,810),(0,811),(0,812),(0,721),(0,728),(0,730),(0,736),(0,716),(0,813),(0,814),(0,815),(0,816),(0,817),(0,818),(0,819),(0,820),(0,821),(0,822),(0,823),(0,792),(0,824),(0,825),(0,826),(0,827),(0,812),(0,828),(0,829),(0,830),(0,831),(0,832),(0,833),(0,834),(0,786),(0,795),(0,804),(0,835),(0,836),(0,806),(0,837),(0,838),(0,839),(0,772),(0,840),(0,841),(0,717),(0,842),(0,737),(0,743),(0,746),(0,754),(0,843),(0,796),(0,799),(0,805),(0,807),(0,813),(0,835),(0,837),(0,844),(0,845),(0,846),(0,847),(0,848),(0,849),(0,850),(0,851),(0,852),(0,853),(0,854),(0,855),(0,856),(0,857),(0,858),(0,722),(0,757),(0,760),(0,814),(0,859),(0,860),(0,861),(0,731),(0,789),(0,815),(0,862),(0,863),(0,723),(0,758),(0,764),(0,816),(0,864),(0,865),(0,866),(0,765),(0,800),(0,817),(0,844),(0,867),(0,868),(0,869),(0,724),(0,759),(0,766),(0,818),(0,859),(0,864),(0,860),(0,738),(0,767),(0,808),(0,819),(0,870),(0,846),(0,871),(0,768),(0,820),(0,844),(0,872),(0,873),(0,718),(0,725),(0,874),(0,744),(0,747),(0,755),(0,761),(0,797),(0,801),(0,787),(0,875),(0,821),(0,836),(0,838),(0,865),(0,867),(0,860),(0,876),(0,872),(0,877),(0,878),(0,879),(0,880),(0,881),(0,882),(0,883),(0,884),(0,885),(0,732),(0,790),(0,822),(0,862),(0,886),(0,887),(0,739),(0,809),(0,770),(0,823),(0,870),(0,846),(0,888),(0,733),(0,791),(0,792),(0,886),(0,887),(0,748),(0,839),(0,772),(0,889),(0,879),(0,773),(0,802),(0,825),(0,847),(0,868),(0,872),(0,740),(0,774),(0,810),(0,826),(0,848),(0,871),(0,890),(0,749),(0,775),(0,840),(0,849),(0,877),(0,891),(0,719),(0,726),(0,729),(0,734),(0,892),(0,756),(0,762),(0,776),(0,788),(0,793),(0,798),(0,803),(0,806),(0,893),(0,850),(0,861),(0,863),(0,866),(0,869),(0,873),(0,887),(0,894),(0,895),(0,896),(0,897),(0,898),(0,899),(0,900),(0,901),(0,741),(0,777),(0,811),(0,812),(0,851),(0,888),(0,890),(0,750),(0,778),(0,841),(0,852),(0,889),(0,879),(0,891),(0,779),(0,829),(0,853),(0,880),(0,896),(0,854),(0,881),(0,897),(0,780),(0,830),(0,882),(0,898),(0,831),(0,899),(0,782),(0,832),(0,856),(0,883),(0,900),(0,783),(0,833),(0,857),(0,784),(0,858),(0,885),(0,902),(0,903),(0,904),(0,905),(0,906),(0,902),(0,907),(0,903),(0,908),(0,909),(0,904),(0,908),(0,910),(0,905),(0,909),(0,906),(0,907),(0,910),(0,911),(0,912),(0,913),(0,911),(1,914),(0,915),(0,914),(0,912),(0,913),(1,915),(0,915),(0,916),(0,917),(0,918),(0,919),(0,920),(0,916),(1,921),(0,922),(0,923),(0,921),(0,918),(0,924),(0,919),(1,922),(1,924),(0,922),(0,924),(0,920),(1,923),(0,923),(0,925),(0,926),(0,925),(0,926),(0,927),(0,928),(0,929),(0,930),(0,931),(0,932),(0,933),(0,934),(0,935),(0,936),(0,937),(0,938),(0,939),(0,940),(0,941),(0,942),(0,943),(0,944),(0,945),(0,946),(0,947),(0,948),(0,949),(0,950),(0,932),(0,951),(0,952),(0,953),(0,954),(0,955),(0,936),(0,956),(0,957),(0,958),(0,959),(0,960),(0,961),(0,962),(0,963),(0,927),(0,937),(0,964),(0,965),(0,929),(0,966),(0,967),(0,968),(0,969),(0,928),(0,938),(0,964),(0,970),(0,971),(0,972),(0,973),(0,974),(0,933),(0,939),(0,965),(0,966),(0,970),(0,972),(0,975),(0,976),(0,977),(0,978),(0,979),(0,980),(0,981),(0,982),(0,983),(0,984),(0,985),(0,986),(0,987),(0,988),(0,989),(0,990),(0,991),(0,992),(0,993),(0,941),(0,994),(0,995),(0,996),(0,997),(0,942),(0,998),(0,999),(0,1000),(0,943),(0,994),(0,1001),(0,1002),(0,1003),(0,1004),(0,934),(0,944),(0,1005),(0,1006),(0,1007),(0,945),(0,1001),(0,1008),(0,1009),(0,1010),(0,946),(0,976),(0,1011),(0,1012),(0,1013),(0,995),(0,1002),(0,1008),(0,1014),(0,997),(0,1015),(0,978),(0,1016),(0,1017),(0,1018),(0,947),(0,996),(0,1003),(0,1009),(0,1014),(0,1019),(0,948),(0,1020),(0,1021),(0,1022),(0,1023),(0,949),(0,998),(0,1024),(0,1025),(0,950),(0,976),(0,1026),(0,935),(0,940),(0,929),(0,1027),(0,971),(0,973),(0,1004),(0,1005),(0,1010),(0,1011),(0,997),(0,1028),(0,1019),(0,1029),(0,1030),(0,1031),(0,1026),(0,1032),(0,1033),(0,1034),(0,1035),(0,1036),(0,1037),(0,1038),(0,930),(0,932),(0,999),(0,1024),(0,1039),(0,967),(0,1015),(0,978),(0,1040),(0,1041),(0,931),(0,952),(0,1000),(0,1025),(0,1039),(0,953),(0,974),(0,954),(0,980),(0,1006),(0,1029),(0,1042),(0,955),(0,981),(0,1012),(0,1030),(0,1043),(0,936),(0,982),(0,1007),(0,1042),(0,983),(0,1016),(0,1040),(0,1044),(0,1045),(0,984),(0,1013),(0,1026),(0,1043),(0,968),(0,985),(0,1017),(0,1044),(0,1046),(0,1047),(0,986),(0,1048),(0,1049),(0,1050),(0,1051),(0,969),(0,987),(0,1018),(0,1041),(0,1045),(0,1046),(0,988),(0,1033),(0,958),(0,1034),(0,959),(0,1052),(0,960),(0,990),(0,1035),(0,1053),(0,961),(0,991),(0,1036),(0,992),(0,1054),(0,963),(0,993),(0,1038),(0,1055),(0,1056),(0,1057),(0,1058),(0,1056),(0,1058),(0,1057),(0,1059),(0,1060),(0,1061),(0,1062),(0,1063),(0,1064),(0,1059),(1,1065),(0,1066),(0,1067),(0,1068),(0,1065),(0,1060),(0,1069),(0,1070),(0,1061),(1,1069),(0,1069),(0,1071),(0,1072),(0,1062),(1,1066),(0,1066),(0,1063),(1,1067),(1,1070),(0,1067),(0,1070),(0,1071),(0,1064),(1,1068),(0,1068),(0,1072),(0,1073),(0,1074),(0,1075),(0,1076),(0,1077),(0,1078),(0,1079),(0,1080),(0,1081),(0,1082),(0,1083),(0,1084),(0,1085),(0,1086),(0,1087),(0,1088),(0,1076),(0,1089),(0,1090),(0,1091),(0,1092),(0,1093),(0,1084),(0,1094),(0,1095),(0,1096),(0,1097),(0,1098),(0,1099),(0,1100),(0,1101),(0,1102),(0,1103),(0,1104),(0,1105),(0,1106),(0,1107),(0,1108),(0,1109),(0,1110),(0,1111),(0,1112),(0,1113),(0,1114),(0,1100),(0,1115),(0,1116),(0,1117),(0,1118),(0,1093),(0,1119),(0,1120),(0,1121),(0,1122),(0,1123),(0,1124),(0,1100),(0,1125),(0,1126),(0,1127),(0,1128),(0,1101),(0,1129),(0,1130),(0,1079),(0,1131),(0,1132),(0,1133),(0,1134),(0,1135),(0,1102),(0,1136),(0,1137),(0,1138),(0,1086),(0,1115),(0,1118),(0,1125),(0,1126),(0,1131),(0,1133),(0,1139),(0,1140),(0,1141),(0,1142),(0,1143),(0,1144),(0,1145),(0,1146),(0,1147),(0,1148),(0,1149),(0,1150),(0,1151),(0,1152),(0,1153),(0,1154),(0,1155),(0,1156),(0,1157),(0,1158),(0,1159),(0,1073),(0,1087),(0,1160),(0,1161),(0,1162),(0,1163),(0,1081),(0,1088),(0,1164),(0,1165),(0,1166),(0,1076),(0,1160),(0,1167),(0,1168),(0,1169),(0,1170),(0,1171),(0,1172),(0,1173),(0,1174),(0,1074),(0,1089),(0,1167),(0,1175),(0,1176),(0,1177),(0,1090),(0,1140),(0,1178),(0,1179),(0,1180),(0,1181),(0,1075),(0,1091),(0,1161),(0,1168),(0,1175),(0,1162),(0,1092),(0,1127),(0,1182),(0,1142),(0,1183),(0,1184),(0,1093),(0,1185),(0,1186),(0,1187),(0,1188),(0,1189),(0,1084),(0,1164),(0,1190),(0,1191),(0,1192),(0,1094),(0,1140),(0,1193),(0,1194),(0,1077),(0,1095),(0,1116),(0,1119),(0,1195),(0,1132),(0,1134),(0,1169),(0,1171),(0,1176),(0,1178),(0,1162),(0,1196),(0,1197),(0,1198),(0,1199),(0,1200),(0,1193),(0,1201),(0,1202),(0,1203),(0,1204),(0,1205),(0,1206),(0,1207),(0,1208),(0,1209),(0,1082),(0,1096),(0,1165),(0,1190),(0,1210),(0,1211),(0,1097),(0,1128),(0,1182),(0,1142),(0,1212),(0,1213),(0,1083),(0,1098),(0,1191),(0,1210),(0,1211),(0,1099),(0,1135),(0,1214),(0,1215),(0,1203),(0,1143),(0,1172),(0,1197),(0,1216),(0,1217),(0,1144),(0,1179),(0,1198),(0,1218),(0,1219),(0,1145),(0,1173),(0,1216),(0,1101),(0,1146),(0,1183),(0,1212),(0,1220),(0,1221),(0,1102),(0,1147),(0,1200),(0,1214),(0,1222),(0,1223),(0,1103),(0,1148),(0,1180),(0,1193),(0,1218),(0,1104),(0,1129),(0,1149),(0,1184),(0,1220),(0,1224),(0,1105),(0,1136),(0,1150),(0,1201),(0,1222),(0,1225),(0,1078),(0,1080),(0,1085),(0,1106),(0,1117),(0,1120),(0,1226),(0,1151),(0,1163),(0,1166),(0,1170),(0,1174),(0,1177),(0,1181),(0,1189),(0,1192),(0,1194),(0,1211),(0,1227),(0,1217),(0,1219),(0,1228),(0,1229),(0,1230),(0,1231),(0,1232),(0,1233),(0,1234),(0,1235),(0,1107),(0,1130),(0,1152),(0,1213),(0,1221),(0,1224),(0,1108),(0,1137),(0,1153),(0,1215),(0,1203),(0,1223),(0,1225),(0,1154),(0,1204),(0,1230),(0,1236),(0,1109),(0,1205),(0,1231),(0,1110),(0,1237),(0,1232),(0,1156),(0,1206),(0,1238),(0,1233),(0,1112),(0,1157),(0,1207),(0,1234),(0,1113),(0,1239),(0,1158),(0,1114),(0,1159),(0,1209),(0,1240),(0,1241),(0,1242),(0,1243),(0,1244),(0,1240),(0,1243),(0,1245),(0,1246),(0,1247),(0,1244),(0,1245),(0,1248),(0,1241),(0,1246),(0,1242),(0,1247),(0,1248),(0,1249),(0,1250),(0,1251),(0,1252),(0,1253),(0,1254),(0,1255),(0,1256),(0,1257),(0,1258),(0,1259),(0,1249),(0,1260),(0,1261),(0,1262),(0,1263),(0,1253),(0,1257),(0,1260),(0,1264),(0,1265),(0,1261),(0,1266),(0,1267),(0,1268),(0,1269),(0,1250),(0,1254),(0,1258),(0,1262),(0,1270),(0,1251),(0,1255),(0,1263),(0,1252),(0,1256),(0,1259),(0,1264),(0,1269),(0,1270),(0,1271),(0,1272),(0,1273),(0,1274),(0,1275),(0,1276),(0,1277),(0,1278),(0,1279),(0,1280),(0,1281),(0,1282),(0,1283),(0,1284),(0,1285),(0,1271),(1,1286),(1,1287),(0,1288),(0,1289),(0,1290),(0,1291),(0,1292),(0,1293),(0,1294),(0,1295),(0,1296),(0,1297),(0,1286),(0,1272),(1,1298),(0,1299),(0,1300),(0,1301),(0,1302),(0,1303),(0,1304),(0,1305),(0,1306),(0,1307),(0,1287),(0,1298),(0,1273),(0,1308),(0,1309),(0,1310),(0,1311),(0,1312),(0,1313),(0,1314),(0,1315),(0,1316),(0,1274),(1,1288),(1,1308),(0,1288),(0,1308),(0,1317),(0,1318),(0,1319),(0,1320),(0,1321),(0,1275),(1,1289),(1,1299),(1,1309),(0,1289),(0,1299),(0,1309),(0,1322),(0,1323),(0,1324),(0,1325),(0,1276),(1,1290),(1,1300),(0,1290),(0,1300),(0,1326),(0,1327),(0,1328),(0,1277),(1,1301),(1,1310),(0,1301),(0,1310),(0,1322),(0,1329),(0,1330),(0,1331),(0,1278),(1,1302),(1,1311),(0,1302),(0,1311),(0,1317),(0,1332),(0,1333),(0,1334),(0,1279),(1,1291),(1,1312),(0,1291),(0,1312),(0,1326),(0,1332),(0,1335),(0,1336),(0,1337),(0,1280),(1,1292),(1,1313),(0,1292),(0,1313),(0,1323),(0,1327),(0,1329),(0,1338),(0,1339),(0,1281),(1,1293),(1,1303),(1,1314),(0,1293),(0,1303),(0,1314),(0,1324),(0,1333),(0,1338),(0,1340),(0,1282),(1,1294),(1,1304),(0,1294),(0,1304),(0,1318),(0,1334),(0,1339),(0,1341),(0,1283),(1,1295),(1,1305),(1,1315),(0,1295),(0,1305),(0,1315),(0,1319),(0,1330),(0,1335),(0,1341),(0,1284),(1,1296),(1,1306),(1,1316),(0,1296),(0,1306),(0,1316),(0,1320),(0,1328),(0,1336),(0,1285),(1,1297),(1,1307),(0,1297),(0,1307),(0,1321),(0,1325),(0,1331),(0,1337),(0,370),(0,1340)]
set_option maxRecDepth 100000 in lemma ng1 : R1_reps.all (fun ws => !(ws == [M60])) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def hBnd2_w : {_u : Unit // (expand 7 R1_reps).all (fun c => c.all (fun x => Nat.ble x M2)) = true} := ⟨hCov1_w.1, by decide +kernel⟩
lemma hBnd2 : (expand 7 R1_reps).all (fun c => c.all (fun x => Nat.ble x M2)) = true := hBnd2_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def hCov2_w : {_u : Unit // covWits AUTS R2_bt (expand 7 R1_reps) WITS2 = true} := ⟨hBnd2_w.1, by decide +kernel⟩
lemma hCov2 : covWits AUTS R2_bt (expand 7 R1_reps) WITS2 = true := hCov2_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p0_w : {_u : Unit // ((R2_reps.drop 0).take 240).all (fun c => !nopt 7 c) = true} := ⟨hCov2_w.1, by decide +kernel⟩
lemma p0 : ((R2_reps.drop 0).take 240).all (fun c => !nopt 7 c) = true := p0_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p1_w : {_u : Unit // ((R2_reps.drop 240).take 13).all (fun c => !nopt 7 c) = true} := ⟨p0_w.1, by decide +kernel⟩
lemma p1 : ((R2_reps.drop 240).take 13).all (fun c => !nopt 7 c) = true := p1_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p2_w : {_u : Unit // ((R2_reps.drop 253).take 13).all (fun c => !nopt 7 c) = true} := ⟨p1_w.1, by decide +kernel⟩
lemma p2 : ((R2_reps.drop 253).take 13).all (fun c => !nopt 7 c) = true := p2_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p3_w : {_u : Unit // ((R2_reps.drop 266).take 12).all (fun c => !nopt 7 c) = true} := ⟨p2_w.1, by decide +kernel⟩
lemma p3 : ((R2_reps.drop 266).take 12).all (fun c => !nopt 7 c) = true := p3_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p4_w : {_u : Unit // ((R2_reps.drop 278).take 28).all (fun c => !nopt 7 c) = true} := ⟨p3_w.1, by decide +kernel⟩
lemma p4 : ((R2_reps.drop 278).take 28).all (fun c => !nopt 7 c) = true := p4_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p5_w : {_u : Unit // ((R2_reps.drop 306).take 30).all (fun c => !nopt 7 c) = true} := ⟨p4_w.1, by decide +kernel⟩
lemma p5 : ((R2_reps.drop 306).take 30).all (fun c => !nopt 7 c) = true := p5_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p6_w : {_u : Unit // ((R2_reps.drop 336).take 43).all (fun c => !nopt 7 c) = true} := ⟨p5_w.1, by decide +kernel⟩
lemma p6 : ((R2_reps.drop 336).take 43).all (fun c => !nopt 7 c) = true := p6_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p7_w : {_u : Unit // ((R2_reps.drop 379).take 42).all (fun c => !nopt 7 c) = true} := ⟨p6_w.1, by decide +kernel⟩
lemma p7 : ((R2_reps.drop 379).take 42).all (fun c => !nopt 7 c) = true := p7_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p8_w : {_u : Unit // ((R2_reps.drop 421).take 14).all (fun c => !nopt 7 c) = true} := ⟨p7_w.1, by decide +kernel⟩
lemma p8 : ((R2_reps.drop 421).take 14).all (fun c => !nopt 7 c) = true := p8_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p9_w : {_u : Unit // ((R2_reps.drop 435).take 34).all (fun c => !nopt 7 c) = true} := ⟨p8_w.1, by decide +kernel⟩
lemma p9 : ((R2_reps.drop 435).take 34).all (fun c => !nopt 7 c) = true := p9_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p10_w : {_u : Unit // ((R2_reps.drop 469).take 30).all (fun c => !nopt 7 c) = true} := ⟨p9_w.1, by decide +kernel⟩
lemma p10 : ((R2_reps.drop 469).take 30).all (fun c => !nopt 7 c) = true := p10_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p11_w : {_u : Unit // ((R2_reps.drop 499).take 13).all (fun c => !nopt 7 c) = true} := ⟨p10_w.1, by decide +kernel⟩
lemma p11 : ((R2_reps.drop 499).take 13).all (fun c => !nopt 7 c) = true := p11_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p12_w : {_u : Unit // ((R2_reps.drop 512).take 89).all (fun c => !nopt 7 c) = true} := ⟨p11_w.1, by decide +kernel⟩
lemma p12 : ((R2_reps.drop 512).take 89).all (fun c => !nopt 7 c) = true := p12_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p13_w : {_u : Unit // ((R2_reps.drop 601).take 330).all (fun c => !nopt 7 c) = true} := ⟨p12_w.1, by decide +kernel⟩
lemma p13 : ((R2_reps.drop 601).take 330).all (fun c => !nopt 7 c) = true := p13_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p14_w : {_u : Unit // ((R2_reps.drop 931).take 340).all (fun c => !nopt 7 c) = true} := ⟨p13_w.1, by decide +kernel⟩
lemma p14 : ((R2_reps.drop 931).take 340).all (fun c => !nopt 7 c) = true := p14_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p15_w : {_u : Unit // (R2_reps.drop 1271).all (fun c => !nopt 7 c) = true} := ⟨p14_w.1, by decide +kernel⟩
lemma p15 : (R2_reps.drop 1271).all (fun c => !nopt 7 c) = true := p15_w.2
lemma tail_15 : (R2_reps.drop 1271).all (fun c => !nopt 7 c) = true := p15
lemma tail_14 : (R2_reps.drop 931).all (fun c => !nopt 7 c) = true := all_next R2_reps (fun c => !nopt 7 c) 931 340 p14 tail_15
lemma tail_13 : (R2_reps.drop 601).all (fun c => !nopt 7 c) = true := all_next R2_reps (fun c => !nopt 7 c) 601 330 p13 tail_14
lemma tail_12 : (R2_reps.drop 512).all (fun c => !nopt 7 c) = true := all_next R2_reps (fun c => !nopt 7 c) 512 89 p12 tail_13
lemma tail_11 : (R2_reps.drop 499).all (fun c => !nopt 7 c) = true := all_next R2_reps (fun c => !nopt 7 c) 499 13 p11 tail_12
lemma tail_10 : (R2_reps.drop 469).all (fun c => !nopt 7 c) = true := all_next R2_reps (fun c => !nopt 7 c) 469 30 p10 tail_11
lemma tail_9 : (R2_reps.drop 435).all (fun c => !nopt 7 c) = true := all_next R2_reps (fun c => !nopt 7 c) 435 34 p9 tail_10
lemma tail_8 : (R2_reps.drop 421).all (fun c => !nopt 7 c) = true := all_next R2_reps (fun c => !nopt 7 c) 421 14 p8 tail_9
lemma tail_7 : (R2_reps.drop 379).all (fun c => !nopt 7 c) = true := all_next R2_reps (fun c => !nopt 7 c) 379 42 p7 tail_8
lemma tail_6 : (R2_reps.drop 336).all (fun c => !nopt 7 c) = true := all_next R2_reps (fun c => !nopt 7 c) 336 43 p6 tail_7
lemma tail_5 : (R2_reps.drop 306).all (fun c => !nopt 7 c) = true := all_next R2_reps (fun c => !nopt 7 c) 306 30 p5 tail_6
lemma tail_4 : (R2_reps.drop 278).all (fun c => !nopt 7 c) = true := all_next R2_reps (fun c => !nopt 7 c) 278 28 p4 tail_5
lemma tail_3 : (R2_reps.drop 266).all (fun c => !nopt 7 c) = true := all_next R2_reps (fun c => !nopt 7 c) 266 12 p3 tail_4
lemma tail_2 : (R2_reps.drop 253).all (fun c => !nopt 7 c) = true := all_next R2_reps (fun c => !nopt 7 c) 253 13 p2 tail_3
lemma tail_1 : (R2_reps.drop 240).all (fun c => !nopt 7 c) = true := all_next R2_reps (fun c => !nopt 7 c) 240 13 p1 tail_2
lemma leaf_ok : R2_reps.all (fun c => !nopt 7 c) = true := all_first R2_reps (fun c => !nopt 7 c) 240 (by simpa using p0) tail_1
lemma r2_no_live : ∀ r ∈ btToList R2_bt, r.Nodup → ¬ live bopP uopP M60 7 r.toFinset := by
  intro r hr hnd hlive; have h1 := nopt_complete 7 r hnd hlive
  have h2 := List.all_eq_true.mp leaf_ok r hr; rw [h1] at h2; exact Bool.noConfusion h2
lemma r1_no_live : ∀ r ∈ btToList R1_bt, r.Nodup → ¬ live bopP uopP M60 8 r.toFinset :=
  aut_step_no_live (k := 6) ng1 hAUTS hBnd2 hCov2 r2_no_live
lemma roots_no_live : ∀ l ∈ ROOTS, l.Nodup → ¬ live bopP uopP M60 9 l.toFinset :=
  aut_step_no_live (k := 7) ng0 hAUTS hBnd1 hCov1 r1_no_live

theorem refute_core (C : Circuit) (hF : ∀ g ∈ C.gates, okGateN g) (hs : C.size ≤ 9)
    (hrep : PEqualNP.Represents.Represents (fun u v : Fin 5 => (8555618 : ℕ).testBit (5 * u.val + v.val)) C) : False := by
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
end PEqualNP.Outside.L_meta_115621

theorem PEqualNP.Outside.L_meta_115621 : (¬ (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 9 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 8555618 (5 * i.val + j.val)) C)) := by
  rintro ⟨C, hC, _, hs, hrep⟩
  exact PEqualNP.Outside.L_meta_115621.refute_core C (fun g hg => ⟨(hC g hg).1, (hC g hg).2, by simp [PEqualNP.Outside.L_meta_115621.NT]⟩) hs hrep
