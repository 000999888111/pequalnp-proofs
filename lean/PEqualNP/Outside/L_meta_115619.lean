import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_115619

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

def P : ℕ := 62
def M60 : ℕ := 4611686018427387903
def P60 : ℕ := 4611686018427387904
def M2 : ℕ := 21267647932558653966460912964485513215
def NGOAL : ℕ := 21267647932558653961849226946058125312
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

def rows2P : List (Fin 5 × Fin 5) := [(2,2),(2,2),(0,0),(1,1),(0,0),(1,1),(0,0),(1,1),(0,0),(1,1),(2,0),(2,1),(2,2),(2,2),(3,3),(4,3),(3,3),(4,3),(0,0),(0,0),(1,1),(1,1),(0,0),(1,1),(2,0),(2,1),(2,0),(2,1),(2,2),(2,2),(3,3),(4,3),(2,0),(2,0),(2,1),(2,1),(3,3),(3,3),(4,3),(4,3),(3,3),(3,3),(4,3),(4,3),(0,0),(1,1),(0,0),(1,1),(0,0),(1,1),(0,0),(1,1),(0,0),(1,1),(2,0),(2,1),(2,0),(2,1),(2,0),(2,1),(2,0),(2,1),(2,3),(2,4),(0,1),(1,0),(0,2),(1,2),(0,3),(1,3),(0,4),(1,4),(1,0),(0,1),(3,2),(4,2),(2,3),(2,3),(3,4),(4,4),(3,0),(4,0),(3,1),(4,1),(1,0),(0,1),(2,3),(2,3),(2,4),(2,4),(0,2),(1,2),(3,2),(4,2),(3,0),(4,0),(3,1),(4,1),(0,3),(1,3),(0,3),(1,3),(3,0),(3,1),(4,0),(4,1),(1,2),(0,2),(1,3),(0,3),(1,4),(0,4),(2,3),(2,3),(2,4),(2,4),(0,1),(1,0),(0,2),(1,2),(0,3),(1,3),(0,4),(1,4)]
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

def INP2P : List ℕ := [0xc1500544000000033040014000,0x302a00a880000000cc080028000,0xf000003c03000ffc0000f3f003c03,0x100283002c02012aaaa00c0ab00aa8,0x200140c013010215555003054c0554,0xc00c003c000c0c0000000030003003,0x303303c00c0303040000ff0c003c000,0x550a8140420025500155000004c0154,0xaa05428081001aa002aa00000b002a8,0xc0cc0000300c0c08000000000000000]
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
lemma hGOAL_eq : enc (rows2P.map (fun p => (8657985 : ℕ).testBit (5 * p.1.val + p.2.val))) = M60 := by decide +kernel

def w0 : ℕ := 0x30003003
def w1 : ℕ := 0x33040014000
def w2 : ℕ := 0xcc080028000
def w3 : ℕ := 0xff0c003c000
def w4 : ℕ := 0x155000004c0154
def w5 : ℕ := 0x15555003054c0554
def w6 : ℕ := 0xc1500544000000033040014000
def w7 : ℕ := 0xc15005440000000ff0c003c000
def w8 : ℕ := 0x302a00a880000000cc080028000
def w9 : ℕ := 0x302a00a880000000cc0b002b003
def w10 : ℕ := 0x3c3f00fcc0000000ff0c003c000
def w11 : ℕ := 0x3000000c030007fc0000f3f003c03
def w12 : ℕ := 0xc0000030000008000000000000000
def w13 : ℕ := 0xf000003c03000ffc0000f3f003c03
def w14 : ℕ := 0xf000003c03000ffd5500f3f4c3d57
def w15 : ℕ := 0x100283002c02012aaaa00c0ab00aa8
def w16 : ℕ := 0x1002c3502d46012aaaa33c4ab14aa8
def w17 : ℕ := 0x100383a02e8a012aaaaccc8ab28aa8
def w18 : ℕ := 0x1003c3f02fce012aaaaffccab3caa8
def w19 : ℕ := 0x1f028303ec3201ffeaa00f3fb03eab
def w20 : ℕ := 0x200140c013010215555003054c0554
def w21 : ℕ := 0x200140c013010215555003354c3557
def w22 : ℕ := 0x200140c013010215555cc3854e8554
def w23 : ℕ := 0x200140c0130102157ff00305fc07fc
def w24 : ℕ := 0x2001c1d017450215555333454d4554
def w25 : ℕ := 0x200342e01b890215555cc3854e8554
def w26 : ℕ := 0x2003c3f01fcd0215555ff3c54fc554
def w27 : ℕ := 0x2f0140c3d33102ffd5500f3f4c3d57
def w28 : ℕ := 0x3003c3c03f03033ffff00f0ffc0ffc
def w29 : ℕ := 0x400800040000040000000000000000
def w30 : ℕ := 0x4f080007c03004ffc0000f3f003c03
def w31 : ℕ := 0x500a83042c02052aaaa00c0ab00aa8
def w32 : ℕ := 0xc00c003c000c0c0000000030003003
def w33 : ℕ := 0xc00c003c000c0c00000cc0b002b003
def w34 : ℕ := 0xc00c003c000c0c00155000304c3157
def w35 : ℕ := 0xc00cc17c054c0c0000033070017003
def w36 : ℕ := 0xc00f02bc0a8c0c00000cc0b002b003
def w37 : ℕ := 0xc00fc3fc0fcc0c00000ff0f003f003
def w38 : ℕ := 0xcf0c003fc03c0cffc0000f3f003c03
def w39 : ℕ := 0xd00e833c2c0e0d2aaaa00c3ab03aab
def w40 : ℕ := 0xd00f83bc2e8e0d2aaaacccbab2baab
def w41 : ℕ := 0xe00d40fc130d0e15555003354c3557
def w42 : ℕ := 0xe00f42fc1b8d0e15555cc3b54eb557
def w43 : ℕ := 0x10020140000001000155000004c0154
def w44 : ℕ := 0x1532bd7f4ef3e157fd55fffff4ffd57
def w45 : ℕ := 0x303303c00c0303040000ff0c003c000
def w46 : ℕ := 0x303303c00c0303040155ff0c04fc154
def w47 : ℕ := 0x30f303c03c03030c0000ff0c003c000
def w48 : ℕ := 0x30f303c03c03030ffc00fffff03fc03
def w49 : ℕ := 0x31332bf00ec32316aaaaffccab3caa8
def w50 : ℕ := 0x323317cc0d3313255555ff3c54fc554
def w51 : ℕ := 0x343383c04c0303440000ff0c003c000
def w52 : ℕ := 0x3c33c3c3cc03c3c40000ff0f003f003
def w53 : ℕ := 0x3f03ffffc3f0f3f003ffff0c0ffc3fc
def w54 : ℕ := 0x3f33ffffcff3f3f7fffffffffffffff
def w55 : ℕ := 0x510a0140020025100155000004c0154
def w56 : ℕ := 0x51fa3d7c3eff251ffd55fffcf4fcd54
def w57 : ℕ := 0x550a8140420025500155000004c0154
def w58 : ℕ := 0x550aa97042c02552abff00c0afc0bfc
def w59 : ℕ := 0x55fa81407e03255ffd5500f3f4c3d57
def w60 : ℕ := 0x55faa9737ecfe55ea800ffcfa03f803
def w61 : ℕ := 0x55fabd7f7effe55ffd55fffff4ffd57
def w62 : ℕ := 0x5d0ac143c200e5d00155000304c3157
def w63 : ℕ := 0x753b83c04e0327540155ff0c04fc154
def w64 : ℕ := 0xaa05428081001aa002aa00000b002a8
def w65 : ℕ := 0xaa05428081001aa002aa00030b032ab
def w66 : ℕ := 0xaa05428081001aa003ff00000fc03fc
def w67 : ℕ := 0xaa05568c81301aa157ff00305fc07fc
def w68 : ℕ := 0xaac54280b1001aa802aa00000b002a8
def w69 : ℕ := 0xaaf54280bd031aaffeaa00f3fb03eab
def w70 : ℕ := 0xaaf5568cbd331aafffff00f3ffc3fff
def w71 : ℕ := 0xaaf57ebfbdffdaaffeaafffffb3feab
def w72 : ℕ := 0xae05c280c1001ae002aa00000b002a8
def w73 : ℕ := 0xae05c283c100dae002aa00030b032ab
def w74 : ℕ := 0xae05d68fc130dae157ff00335fc37ff
def w75 : ℕ := 0xaef5c283fd03daeffeaa00f3fb03eab
def w76 : ℕ := 0xaef5febffdffdaeffeaafffffb3feab
def w77 : ℕ := 0xba3743c08d031ba402aaff0c0b3c2a8
def w78 : ℕ := 0xba3757cc8d331ba557ffff3c5ffc7fc
def w79 : ℕ := 0xbaf743c0bd031baffeaafffffb3feab
def w80 : ℕ := 0xbe37c3c3cd03dbe402aaff0f0b3f2ab
def w81 : ℕ := 0xc0cc0000300c0c08000000000000000
def w82 : ℕ := 0xc0cc0c15305c4c08000033040014000
def w83 : ℕ := 0xc0cc302a30ac8c080000cc080028000
def w84 : ℕ := 0xc0cc3c3f30fccc080000ff0c003c000
def w85 : ℕ := 0xc0fc00003c0f0c0ffc0000f3f003c03
def w86 : ℕ := 0xc1cc283032cc2c1aaaaa00c0ab00aa8
def w87 : ℕ := 0xc2cc140c313c1c295555003054c0554
def w88 : ℕ := 0xc4cc8000700c0c48000000000000000
def w89 : ℕ := 0xccccc003f00cccc8000000030003003
def w90 : ℕ := 0xcfccfc3ff3fcfcfbffff00f3ffc3fff
def w91 : ℕ := 0xd5ce8140720c2d580155000004c0154
def w92 : ℕ := 0xd5fe81407e0f2d5ffd5500f3f4c3d57
def w93 : ℕ := 0xeacd4280b10c1ea802aa00000b002a8
def w94 : ℕ := 0xeacd568cb13c1ea957ff00305fc07fc
def w95 : ℕ := 0xeafd4280bd0f1eaffeaa00f3fb03eab
def w96 : ℕ := 0xeecdc283f10cdee802aa00030b032ab
def w97 : ℕ := 0xf0ff03c03c0f0f0c0000ff0c003c000
def w98 : ℕ := 0xf3ff3ffc3fff3f3ffffffffcfffcffc
def w99 : ℕ := 0xfaff43c0bd0f1fac02aaff0c0b3c2a8
def w100 : ℕ := 0xfdffebf3fecfefdeaaaaffcfab3faab
def w101 : ℕ := 0xfeffd7cffd3fdfed5555ff3f54ff557
def w102 : ℕ := 0xff0fc3c0c3003ff003ff00000fc03fc
def w103 : ℕ := 0xff0fc3c3c300fff003ff00030fc33ff
def w104 : ℕ := 0xff0fffffc3fcfff003ffff0c0ffc3fc
def w105 : ℕ := 0xffcfc3c0f30c3ff803ff00000fc03fc
def w106 : ℕ := 0xffcffffff3fcfff803ffff0c0ffc3fc
set_option maxRecDepth 100000 in
def AUTS : List (List ℕ × List ℕ) := [([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61],[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61]),([0,1,2,3,4,5,6,7,8,9,10,11,13,12,15,14,17,16,19,18,21,20,22,23,24,25,26,27,28,29,31,30,33,32,35,34,38,39,36,37,42,43,40,41,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61],[0,1,2,3,4,5,6,7,8,9,10,11,13,12,15,14,17,16,19,18,21,20,22,23,24,25,26,27,28,29,31,30,33,32,35,34,38,39,36,37,42,43,40,41,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61]),([0,1,3,2,5,4,7,6,9,8,11,10,12,13,14,15,16,17,20,21,18,19,23,22,25,24,27,26,29,28,30,31,34,35,32,33,37,36,39,38,41,40,43,42,45,44,47,46,49,48,51,50,53,52,55,54,57,56,59,58,61,60],[0,1,3,2,5,4,7,6,9,8,11,10,12,13,14,15,16,17,20,21,18,19,23,22,25,24,27,26,29,28,30,31,34,35,32,33,37,36,39,38,41,40,43,42,45,44,47,46,49,48,51,50,53,52,55,54,57,56,59,58,61,60]),([0,1,3,2,5,4,7,6,9,8,11,10,13,12,15,14,17,16,21,20,19,18,23,22,25,24,27,26,29,28,31,30,35,34,33,32,39,38,37,36,43,42,41,40,45,44,47,46,49,48,51,50,53,52,55,54,57,56,59,58,61,60],[0,1,3,2,5,4,7,6,9,8,11,10,13,12,15,14,17,16,21,20,19,18,23,22,25,24,27,26,29,28,31,30,35,34,33,32,39,38,37,36,43,42,41,40,45,44,47,46,49,48,51,50,53,52,55,54,57,56,59,58,61,60])]
set_option maxRecDepth 100000 in noncomputable def hAUTS_w : {_u : Unit // AUTS.all okPermPair = true} := ⟨(), by decide +kernel⟩
lemma hAUTS : AUTS.all okPermPair = true := hAUTS_w.2
lemma ng0 : ROOTS.all (fun ws => !(ws == [M60])) = true := by decide +kernel
set_option maxRecDepth 100000 in
def R1_bt : BT (List ℕ) := BT.node 105 (BT.node 52 (BT.node 26 (BT.node 13 (BT.node 6 (BT.node 3 (BT.node 1 (BT.leaf [w10,w13,w15,w20,w32,w45,w57]) (BT.node 1 (BT.leaf [w6,w13,w15,w25,w32,w45,w57]) (BT.leaf [w6,w13,w15,w20,w36,w45,w57]))) (BT.node 1 (BT.leaf [w6,w8,w15,w20,w32,w48,w57]) (BT.node 1 (BT.leaf [w6,w8,w13,w15,w20,w45,w62]) (BT.leaf [w6,w8,w13,w15,w20,w32,w63])))) (BT.node 3 (BT.node 1 (BT.leaf [w10,w15,w20,w32,w45,w57,w64]) (BT.node 1 (BT.leaf [w6,w8,w15,w20,w32,w57,w77]) (BT.leaf [w0,w13,w15,w20,w45,w57,w64]))) (BT.node 2 (BT.node 1 (BT.leaf [w13,w15,w20,w32,w48,w57,w64]) (BT.leaf [w13,w15,w20,w32,w45,w57,w69])) (BT.node 1 (BT.leaf [w15,w20,w32,w45,w57,w59,w64]) (BT.leaf [w13,w15,w28,w32,w45,w57,w64]))))) (BT.node 6 (BT.node 3 (BT.node 1 (BT.leaf [w13,w15,w20,w39,w45,w57,w64]) (BT.node 1 (BT.leaf [w13,w15,w32,w41,w45,w57,w64]) (BT.leaf [w13,w15,w20,w32,w49,w57,w64]))) (BT.node 1 (BT.leaf [w13,w15,w32,w45,w50,w57,w64]) (BT.node 1 (BT.leaf [w13,w15,w32,w45,w57,w67]) (BT.leaf [w13,w15,w20,w32,w45,w57,w67])))) (BT.node 3 (BT.node 1 (BT.leaf [w13,w15,w32,w45,w57,w64,w67]) (BT.node 1 (BT.leaf [w13,w15,w20,w32,w52,w57,w64]) (BT.leaf [w13,w15,w20,w45,w52,w57,w64]))) (BT.node 2 (BT.node 1 (BT.leaf [w13,w15,w20,w45,w57,w73]) (BT.leaf [w13,w15,w20,w32,w45,w57,w73])) (BT.node 1 (BT.leaf [w13,w15,w20,w45,w57,w62,w64]) (BT.leaf [w13,w15,w20,w32,w57,w63,w64])))))) (BT.node 13 (BT.node 6 (BT.node 3 (BT.node 1 (BT.leaf [w13,w15,w20,w32,w45,w57,w102]) (BT.node 1 (BT.leaf [w15,w20,w32,w45,w57,w64,w104]) (BT.leaf [w13,w15,w32,w45,w57,w64,w100]))) (BT.node 1 (BT.leaf [w13,w15,w20,w45,w57,w64,w98]) (BT.node 1 (BT.leaf [w13,w15,w20,w32,w57,w64,w90]) (BT.leaf [w13,w15,w20,w32,w45,w57,w61])))) (BT.node 3 (BT.node 1 (BT.leaf [w13,w15,w24,w32,w45,w57,w64]) (BT.node 1 (BT.leaf [w13,w15,w20,w35,w45,w57,w64]) (BT.leaf [w6,w13,w15,w32,w45,w57,w67]))) (BT.node 2 (BT.node 1 (BT.leaf [w6,w13,w15,w20,w45,w57,w73]) (BT.leaf [w10,w13,w15,w20,w32,w45,w57,w64])) (BT.node 1 (BT.leaf [w6,w10,w13,w15,w20,w32,w45,w57,w64]) (BT.leaf [w6,w13,w15,w25,w32,w45,w57,w64]))))) (BT.node 6 (BT.node 3 (BT.node 1 (BT.leaf [w6,w8,w13,w15,w24,w32,w45,w57,w64]) (BT.node 1 (BT.leaf [w6,w13,w15,w17,w20,w32,w45,w57,w64]) (BT.leaf [w6,w13,w15,w20,w36,w45,w57,w64]))) (BT.node 1 (BT.leaf [w6,w8,w13,w15,w20,w35,w45,w57,w64]) (BT.node 1 (BT.leaf [w6,w13,w15,w20,w32,w36,w45,w57,w64]) (BT.leaf [w1,w8,w13,w15,w20,w32,w45,w57,w64])))) (BT.node 3 (BT.node 1 (BT.leaf [w0,w6,w8,w13,w15,w20,w45,w57,w64]) (BT.node 1 (BT.leaf [w6,w8,w15,w20,w32,w48,w57,w64]) (BT.leaf [w6,w8,w13,w15,w20,w32,w48,w57,w64]))) (BT.node 2 (BT.node 1 (BT.leaf [w6,w8,w15,w20,w32,w45,w48,w57,w64]) (BT.leaf [w6,w8,w13,w15,w20,w32,w45,w57,w69])) (BT.node 1 (BT.leaf [w6,w8,w13,w15,w20,w39,w45,w57,w64]) (BT.leaf [w6,w8,w13,w15,w32,w45,w57,w67]))))))) (BT.node 26 (BT.node 13 (BT.node 6 (BT.node 3 (BT.node 1 (BT.leaf [w6,w8,w13,w15,w20,w32,w45,w57,w67]) (BT.node 1 (BT.leaf [w6,w8,w13,w15,w32,w45,w57,w64,w67]) (BT.leaf [w4,w6,w8,w13,w15,w20,w32,w45,w64]))) (BT.node 1 (BT.leaf [w6,w8,w13,w15,w20,w45,w57,w73]) (BT.node 1 (BT.leaf [w6,w8,w13,w15,w20,w32,w45,w57,w73]) (BT.leaf [w6,w8,w13,w15,w20,w45,w57,w62,w64])))) (BT.node 3 (BT.node 1 (BT.leaf [w6,w8,w13,w15,w20,w32,w57,w77]) (BT.node 1 (BT.leaf [w6,w8,w13,w15,w20,w32,w45,w57,w77]) (BT.leaf [w6,w8,w13,w15,w20,w32,w57,w63,w64]))) (BT.node 2 (BT.node 1 (BT.leaf [w10,w13,w15,w20,w32,w57,w81]) (BT.leaf [w6,w8,w15,w20,w32,w57,w85])) (BT.node 1 (BT.leaf [w6,w8,w13,w15,w20,w62,w81]) (BT.leaf [w6,w8,w13,w15,w20,w32,w91]))))) (BT.node 6 (BT.node 3 (BT.node 1 (BT.leaf [w10,w13,w15,w20,w45,w57,w81]) (BT.node 1 (BT.leaf [w6,w13,w15,w25,w45,w57,w81]) (BT.leaf [w6,w13,w15,w20,w45,w57,w83]))) (BT.node 1 (BT.leaf [w6,w8,w15,w27,w45,w64,w81]) (BT.node 1 (BT.leaf [w6,w8,w13,w15,w20,w63,w81]) (BT.leaf [w6,w8,w13,w15,w20,w45,w91])))) (BT.node 3 (BT.node 1 (BT.leaf [w10,w13,w15,w32,w45,w57,w81]) (BT.node 1 (BT.leaf [w6,w13,w15,w36,w45,w57,w81]) (BT.leaf [w6,w13,w15,w32,w45,w57,w83]))) (BT.node 2 (BT.node 1 (BT.leaf [w6,w8,w19,w32,w45,w57,w81]) (BT.leaf [w10,w13,w15,w32,w45,w64,w81])) (BT.node 1 (BT.leaf [w6,w13,w17,w32,w45,w64,w81]) (BT.leaf [w6,w13,w15,w36,w45,w64,w81])))))) (BT.node 13 (BT.node 6 (BT.node 3 (BT.node 1 (BT.leaf [w6,w13,w15,w32,w45,w64,w83]) (BT.node 1 (BT.leaf [w6,w8,w13,w15,w45,w73,w81]) (BT.leaf [w6,w8,w13,w15,w32,w77,w81]))) (BT.node 1 (BT.leaf [w6,w8,w13,w15,w32,w45,w93]) (BT.node 1 (BT.leaf [w10,w15,w20,w32,w57,w64,w81]) (BT.leaf [w6,w8,w15,w20,w32,w57,w93])))) (BT.node 3 (BT.node 1 (BT.leaf [w13,w15,w20,w32,w57,w69,w81]) (BT.node 1 (BT.leaf [w15,w20,w32,w57,w59,w64,w81]) (BT.leaf [w15,w20,w32,w57,w64,w85]))) (BT.node 2 (BT.node 1 (BT.leaf [w13,w15,w20,w32,w57,w64,w85]) (BT.leaf [w15,w20,w32,w57,w64,w81,w85])) (BT.node 1 (BT.leaf [w13,w15,w28,w32,w57,w64,w81]) (BT.leaf [w13,w15,w20,w39,w57,w64,w81]))))) (BT.node 7 (BT.node 3 (BT.node 1 (BT.leaf [w13,w15,w32,w41,w57,w64,w81]) (BT.node 1 (BT.leaf [w13,w15,w32,w57,w67,w81]) (BT.leaf [w13,w15,w20,w32,w57,w67,w81]))) (BT.node 2 (BT.node 1 (BT.leaf [w13,w15,w32,w57,w64,w67,w81]) (BT.leaf [w13,w15,w20,w32,w57,w64,w86])) (BT.node 1 (BT.leaf [w13,w15,w32,w57,w64,w81,w87]) (BT.leaf [w13,w15,w20,w57,w73,w81])))) (BT.node 3 (BT.node 1 (BT.leaf [w13,w15,w20,w32,w57,w73,w81]) (BT.node 1 (BT.leaf [w13,w15,w20,w57,w62,w64,w81]) (BT.leaf [w13,w15,w20,w32,w57,w64,w89]))) (BT.node 2 (BT.node 1 (BT.leaf [w13,w15,w20,w57,w64,w81,w89]) (BT.leaf [w13,w15,w20,w32,w57,w81,w102])) (BT.node 1 (BT.leaf [w13,w15,w20,w32,w57,w93]) (BT.leaf [w13,w15,w20,w32,w57,w64,w91])))))))) (BT.node 53 (BT.node 26 (BT.node 13 (BT.node 6 (BT.node 3 (BT.node 1 (BT.leaf [w13,w15,w20,w32,w57,w81,w93]) (BT.node 1 (BT.leaf [w15,w20,w32,w57,w64,w81,w104]) (BT.leaf [w13,w15,w32,w57,w64,w81,w100]))) (BT.node 1 (BT.leaf [w13,w15,w20,w57,w64,w81,w98]) (BT.node 1 (BT.leaf [w13,w15,w20,w32,w57,w61,w81]) (BT.leaf [w13,w15,w20,w32,w54,w57,w64])))) (BT.node 3 (BT.node 1 (BT.leaf [w6,w15,w20,w32,w57,w64,w85]) (BT.node 1 (BT.leaf [w6,w13,w15,w32,w57,w67,w81]) (BT.leaf [w6,w13,w15,w20,w57,w73,w81]))) (BT.node 2 (BT.node 1 (BT.leaf [w6,w13,w15,w20,w32,w57,w93]) (BT.leaf [w10,w15,w20,w45,w57,w64,w81])) (BT.node 1 (BT.leaf [w6,w15,w20,w45,w57,w64,w83]) (BT.leaf [w6,w8,w15,w20,w57,w77,w81]))))) (BT.node 6 (BT.node 3 (BT.node 1 (BT.leaf [w6,w8,w15,w20,w45,w57,w93]) (BT.node 1 (BT.leaf [w13,w15,w27,w45,w57,w64,w81]) (BT.leaf [w13,w15,w20,w45,w57,w69,w81]))) (BT.node 1 (BT.leaf [w15,w20,w45,w57,w59,w64,w81]) (BT.node 1 (BT.leaf [w12,w13,w15,w20,w45,w57,w64]) (BT.leaf [w15,w20,w45,w57,w64,w81,w85])))) (BT.node 3 (BT.node 1 (BT.leaf [w13,w15,w28,w45,w57,w64,w81]) (BT.node 1 (BT.leaf [w13,w15,w20,w49,w57,w64,w81]) (BT.leaf [w13,w15,w45,w50,w57,w64,w81]))) (BT.node 2 (BT.node 1 (BT.leaf [w13,w15,w45,w57,w67,w81]) (BT.leaf [w13,w15,w20,w45,w57,w67,w81])) (BT.node 1 (BT.leaf [w13,w15,w45,w57,w64,w67,w81]) (BT.leaf [w4,w13,w15,w45,w57,w64,w81])))))) (BT.node 13 (BT.node 6 (BT.node 3 (BT.node 1 (BT.leaf [w13,w15,w20,w45,w57,w64,w86]) (BT.node 1 (BT.leaf [w13,w15,w45,w57,w64,w81,w87]) (BT.leaf [w13,w15,w20,w57,w63,w64,w81]))) (BT.node 1 (BT.leaf [w13,w15,w20,w45,w57,w64,w97]) (BT.node 1 (BT.leaf [w13,w15,w20,w57,w64,w81,w97]) (BT.leaf [w13,w15,w20,w45,w57,w81,w102])))) (BT.node 3 (BT.node 1 (BT.leaf [w13,w15,w20,w45,w57,w93]) (BT.node 1 (BT.leaf [w13,w15,w20,w45,w57,w64,w91]) (BT.leaf [w13,w15,w20,w45,w57,w81,w93]))) (BT.node 2 (BT.node 1 (BT.leaf [w15,w20,w45,w57,w64,w81,w104]) (BT.leaf [w13,w15,w45,w57,w64,w81,w100])) (BT.node 1 (BT.leaf [w13,w15,w20,w57,w64,w81,w90]) (BT.leaf [w13,w15,w20,w45,w57,w61,w81]))))) (BT.node 7 (BT.node 3 (BT.node 1 (BT.leaf [w13,w15,w20,w45,w54,w57,w64]) (BT.node 1 (BT.leaf [w13,w15,w24,w45,w57,w64,w81]) (BT.leaf [w13,w15,w20,w45,w57,w64,w82]))) (BT.node 2 (BT.node 1 (BT.leaf [w6,w13,w15,w45,w57,w67,w81]) (BT.leaf [w6,w13,w15,w20,w45,w57,w93])) (BT.node 1 (BT.leaf [w10,w15,w32,w45,w57,w64,w81]) (BT.leaf [w6,w15,w32,w45,w57,w64,w83])))) (BT.node 3 (BT.node 1 (BT.leaf [w6,w8,w15,w32,w57,w77,w81]) (BT.node 1 (BT.leaf [w6,w8,w15,w32,w45,w57,w93]) (BT.leaf [w13,w19,w32,w45,w57,w64,w81]))) (BT.node 2 (BT.node 1 (BT.leaf [w13,w15,w38,w45,w57,w64,w81]) (BT.leaf [w13,w15,w32,w45,w59,w64,w81])) (BT.node 1 (BT.leaf [w15,w32,w45,w57,w59,w64,w81]) (BT.leaf [w13,w15,w32,w45,w57,w69,w81]))))))) (BT.node 26 (BT.node 13 (BT.node 6 (BT.node 3 (BT.node 1 (BT.leaf [w15,w32,w45,w57,w64,w69,w81]) (BT.node 1 (BT.leaf [w15,w32,w45,w57,w64,w81,w85]) (BT.leaf [w13,w15,w39,w45,w57,w64,w81]))) (BT.node 1 (BT.leaf [w13,w32,w39,w45,w57,w64,w81]) (BT.node 1 (BT.leaf [w13,w15,w32,w49,w57,w64,w81]) (BT.leaf [w13,w32,w45,w49,w57,w64,w81])))) (BT.node 3 (BT.node 1 (BT.leaf [w13,w15,w32,w45,w58,w64,w81]) (BT.node 1 (BT.leaf [w13,w15,w32,w45,w57,w64,w86]) (BT.leaf [w13,w32,w45,w57,w64,w81,w86]))) (BT.node 2 (BT.node 1 (BT.leaf [w13,w15,w32,w52,w57,w64,w81]) (BT.leaf [w13,w15,w45,w52,w57,w64,w81])) (BT.node 1 (BT.leaf [w13,w15,w29,w45,w57,w64,w81]) (BT.leaf [w13,w15,w32,w45,w62,w64,w81]))))) (BT.node 6 (BT.node 3 (BT.node 1 (BT.leaf [w13,w15,w45,w57,w73,w81]) (BT.node 1 (BT.leaf [w13,w15,w32,w45,w57,w73,w81]) (BT.leaf [w13,w15,w45,w57,w64,w73,w81]))) (BT.node 1 (BT.leaf [w13,w15,w32,w45,w57,w64,w89]) (BT.node 1 (BT.leaf [w13,w15,w45,w57,w64,w81,w89]) (BT.leaf [w13,w15,w32,w57,w64,w77,w81])))) (BT.node 3 (BT.node 1 (BT.leaf [w13,w15,w32,w45,w57,w64,w97]) (BT.node 1 (BT.leaf [w13,w15,w32,w57,w64,w81,w97]) (BT.leaf [w13,w15,w32,w45,w57,w81,w102]))) (BT.node 2 (BT.node 1 (BT.leaf [w13,w15,w32,w45,w64,w81,w102]) (BT.leaf [w13,w15,w32,w45,w64,w81,w91])) (BT.node 1 (BT.leaf [w13,w15,w32,w45,w57,w93]) (BT.leaf [w13,w15,w32,w45,w57,w64,w93])))))) (BT.node 13 (BT.node 6 (BT.node 3 (BT.node 1 (BT.leaf [w13,w15,w32,w45,w57,w81,w93]) (BT.node 1 (BT.leaf [w15,w32,w45,w57,w64,w81,w104]) (BT.leaf [w13,w32,w45,w57,w64,w81,w100]))) (BT.node 1 (BT.leaf [w13,w15,w45,w57,w64,w81,w98]) (BT.node 1 (BT.leaf [w13,w15,w32,w57,w64,w81,w90]) (BT.leaf [w13,w15,w32,w45,w64,w71,w81])))) (BT.node 3 (BT.node 1 (BT.leaf [w13,w15,w32,w45,w57,w61,w81]) (BT.node 1 (BT.leaf [w13,w15,w32,w45,w54,w57,w64]) (BT.leaf [w13,w16,w32,w45,w57,w64,w81]))) (BT.node 2 (BT.node 1 (BT.leaf [w13,w15,w35,w45,w57,w64,w81]) (BT.leaf [w13,w15,w32,w45,w57,w64,w82])) (BT.node 1 (BT.leaf [w6,w13,w15,w45,w57,w73,w81]) (BT.leaf [w6,w13,w15,w32,w45,w57,w93]))))) (BT.node 7 (BT.node 3 (BT.node 1 (BT.leaf [w15,w20,w32,w45,w57,w64,w85]) (BT.node 1 (BT.leaf [w13,w15,w32,w45,w57,w67,w81]) (BT.leaf [w13,w15,w20,w45,w57,w73,w81]))) (BT.node 2 (BT.node 1 (BT.leaf [w13,w15,w20,w32,w45,w57,w93]) (BT.leaf [w10,w13,w15,w20,w32,w45,w57,w64,w81])) (BT.node 1 (BT.leaf [w6,w13,w15,w25,w32,w45,w57,w64,w81]) (BT.leaf [w6,w13,w15,w20,w36,w45,w57,w64,w81])))) (BT.node 3 (BT.node 1 (BT.leaf [w6,w13,w15,w20,w32,w45,w57,w64,w83]) (BT.node 1 (BT.leaf [w6,w8,w15,w20,w32,w48,w57,w64,w81]) (BT.leaf [w6,w8,w15,w20,w32,w45,w57,w64,w85]))) (BT.node 2 (BT.node 1 (BT.leaf [w6,w8,w13,w15,w32,w45,w57,w67,w81]) (BT.leaf [w6,w8,w13,w15,w20,w45,w57,w73,w81])) (BT.node 1 (BT.leaf [w6,w8,w13,w15,w20,w32,w57,w77,w81]) (BT.leaf [w6,w8,w13,w15,w20,w32,w45,w57,w93]))))))))
def R1_reps : List (List ℕ) := btToList R1_bt
set_option maxRecDepth 100000 in
def WITS1 : List (ℕ × ℕ) := [(0,0),(1,1),(1,2),(0,1),(0,2),(0,3),(0,4),(0,5),(2,0),(3,1),(3,2),(2,1),(2,2),(2,3),(2,4),(2,5),(0,6),(2,7),(0,7),(0,8),(0,9),(2,10),(0,11),(0,10),(2,11),(0,12),(2,12),(0,13),(2,14),(0,15),(2,16),(2,17),(2,18),(2,19),(2,13),(0,14),(2,15),(0,16),(0,17),(0,18),(0,19),(0,20),(0,21),(2,22),(2,23),(0,24),(0,22),(0,23),(2,24),(0,25),(2,25),(0,26),(2,26),(0,27),(2,28),(0,28),(0,29),(0,30),(2,31),(0,31),(2,32),(0,32),(0,33),(2,34),(0,34),(2,35),(0,35),(3,32),(1,32),(1,33),(3,34),(1,34),(3,35),(1,35),(0,36),(0,37),(1,37),(3,38),(2,39),(1,40),(1,38),(0,39),(3,40),(1,41),(0,42),(1,43),(0,44),(2,38),(3,39),(0,40),(0,38),(1,39),(2,40),(0,41),(1,42),(0,43),(1,44),(0,45),(0,46),(0,47),(0,48),(2,49),(0,49),(0,50),(2,51),(2,52),(2,53),(2,54),(2,50),(0,54),(0,51),(0,52),(0,53),(2,55),(2,56),(0,57),(0,55),(0,56),(2,57),(2,58),(2,59),(0,60),(0,58),(0,59),(2,60),(0,61),(0,62),(0,63),(0,64),(0,65),(1,66),(1,67),(0,66),(0,67),(2,68),(0,69),(0,70),(0,71),(1,72),(1,73),(0,72),(0,73),(0,74),(2,75),(3,76),(3,77),(3,78),(2,76),(2,77),(2,78),(2,79),(2,80),(2,81),(2,61),(2,62),(2,63),(2,64),(2,65),(3,66),(3,67),(2,66),(2,67),(0,68),(2,69),(2,70),(0,75),(1,76),(1,77),(1,78),(0,76),(0,77),(0,78),(0,79),(0,80),(0,81),(2,71),(3,72),(3,73),(2,72),(2,73),(2,74),(0,82),(2,83),(0,83),(2,84),(0,85),(0,84),(2,85),(0,86),(0,87),(0,88),(0,89),(2,89),(0,90),(2,91),(2,92),(2,93),(2,94),(0,95),(2,96),(2,90),(0,91),(0,92),(0,93),(0,94),(2,95),(0,96),(2,97),(2,98),(0,99),(0,97),(0,98),(2,99),(0,100),(0,101),(0,102),(2,102),(2,103),(0,104),(2,105),(0,103),(2,104),(0,105),(0,106),(2,107),(0,107),(0,108),(2,109),(0,109),(0,110),(0,111),(2,112),(0,112),(2,113),(0,113),(2,114),(0,114),(1,111),(3,112),(1,112),(3,113),(1,113),(3,114),(1,114),(0,115),(1,116),(0,116),(2,117),(0,117),(2,118),(0,118),(2,119),(0,119),(2,120),(0,121),(0,120),(2,121),(0,122),(0,123),(0,124),(2,124),(0,125),(2,126),(2,127),(2,128),(2,129),(2,130),(0,131),(2,132),(2,125),(0,126),(0,130),(0,127),(0,128),(0,129),(2,131),(0,132),(0,133),(2,133),(0,134),(0,135),(0,136),(2,136),(2,137),(0,138),(2,139),(0,137),(2,138),(0,139),(0,140),(2,141),(0,141),(0,142),(2,143),(0,143),(0,144),(2,145),(0,145),(0,146),(2,147),(0,147),(2,148),(0,148),(3,145),(1,145),(1,146),(3,147),(1,147),(3,148),(1,148),(0,149),(1,150),(0,150),(0,151),(0,152),(0,153),(0,154),(0,155),(0,156),(0,157),(0,158),(0,159),(0,160),(0,161),(0,162),(0,163),(0,164),(0,165),(0,166),(0,167),(0,168),(0,169),(0,170),(0,171),(0,172),(0,173),(0,174),(0,175),(0,176),(0,177),(0,178),(0,179),(0,180),(0,181),(0,182),(0,183),(0,184),(0,185),(2,186),(0,187),(0,188),(0,189),(0,190),(0,191),(0,192),(0,193),(0,194),(0,195),(0,196),(1,192),(1,193),(1,194),(1,195),(1,196),(2,149),(3,150),(2,150),(2,151),(2,152),(2,153),(2,154),(2,157),(2,158),(2,155),(2,156),(2,159),(2,160),(2,161),(2,162),(2,163),(2,164),(2,165),(2,166),(2,167),(2,168),(2,171),(2,172),(2,173),(2,169),(2,170),(2,174),(2,175),(2,176),(2,177),(2,178),(2,180),(2,179),(2,182),(2,183),(2,184),(2,181),(2,185),(0,186),(2,187),(2,188),(2,190),(2,189),(2,191),(2,192),(2,193),(2,194),(2,195),(2,196),(3,192),(3,193),(3,194),(3,195),(3,196),(0,197),(2,198),(0,198),(2,199),(0,199),(2,200),(0,200),(0,201),(3,202),(1,202),(1,203),(1,204),(2,202),(0,202),(0,203),(0,204),(0,205),(0,206),(2,207),(0,207),(2,208),(0,208),(2,209),(0,209),(2,210),(0,210)]
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def hBnd1_w : {_u : Unit // (expand 8 ROOTS).all (fun c => c.all (fun x => Nat.ble x M2)) = true} := ⟨hAUTS_w.1, by decide +kernel⟩
lemma hBnd1 : (expand 8 ROOTS).all (fun c => c.all (fun x => Nat.ble x M2)) = true := hBnd1_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def hCov1_w : {_u : Unit // covWits AUTS R1_bt (expand 8 ROOTS) WITS1 = true} := ⟨hBnd1_w.1, by decide +kernel⟩
lemma hCov1 : covWits AUTS R1_bt (expand 8 ROOTS) WITS1 = true := hCov1_w.2
set_option maxRecDepth 100000 in
def R2_bt : BT (List ℕ) := BT.node 339 (BT.node 169 (BT.node 84 (BT.node 42 (BT.node 21 (BT.node 10 (BT.node 5 (BT.node 2 (BT.node 1 (BT.leaf [w13,w15,w26,w32,w45,w57]) (BT.leaf [w13,w15,w20,w37,w45,w57])) (BT.node 1 (BT.leaf [w10,w15,w20,w32,w48,w57]) (BT.node 1 (BT.leaf [w10,w13,w15,w20,w45,w62]) (BT.leaf [w10,w13,w15,w20,w32,w63])))) (BT.node 2 (BT.node 1 (BT.leaf [w13,w15,w24,w36,w45,w57]) (BT.leaf [w6,w15,w25,w32,w48,w57])) (BT.node 1 (BT.leaf [w6,w13,w15,w25,w45,w62]) (BT.node 1 (BT.leaf [w6,w13,w15,w25,w32,w63]) (BT.leaf [w6,w15,w20,w36,w48,w57]))))) (BT.node 5 (BT.node 2 (BT.node 1 (BT.leaf [w6,w13,w15,w20,w36,w63]) (BT.leaf [w6,w8,w15,w20,w48,w62])) (BT.node 1 (BT.leaf [w10,w15,w26,w32,w45,w57,w64]) (BT.node 1 (BT.leaf [w10,w15,w20,w37,w45,w57,w64]) (BT.leaf [w3,w10,w15,w20,w32,w57,w64])))) (BT.node 3 (BT.node 1 (BT.leaf [w10,w15,w20,w32,w57,w77]) (BT.node 1 (BT.leaf [w13,w15,w21,w45,w57,w64]) (BT.leaf [w13,w15,w20,w45,w57,w65]))) (BT.node 1 (BT.leaf [w0,w13,w15,w45,w57,w67]) (BT.node 1 (BT.leaf [w15,w20,w32,w48,w57,w69]) (BT.leaf [w13,w15,w32,w48,w57,w67])))))) (BT.node 10 (BT.node 5 (BT.node 2 (BT.node 1 (BT.leaf [w13,w15,w20,w48,w57,w73]) (BT.leaf [w15,w20,w32,w45,w59,w69])) (BT.node 1 (BT.leaf [w13,w15,w32,w45,w59,w67]) (BT.node 1 (BT.leaf [w13,w15,w20,w45,w59,w73]) (BT.leaf [w15,w32,w45,w57,w59,w67])))) (BT.node 2 (BT.node 1 (BT.leaf [w15,w20,w45,w57,w59,w73]) (BT.leaf [w15,w20,w32,w57,w69,w77])) (BT.node 1 (BT.leaf [w15,w20,w32,w45,w59,w102]) (BT.node 1 (BT.leaf [w13,w28,w39,w45,w57,w64]) (BT.leaf [w13,w28,w32,w49,w57,w64]))))) (BT.node 5 (BT.node 2 (BT.node 1 (BT.leaf [w13,w15,w28,w45,w62,w64]) (BT.leaf [w13,w15,w28,w45,w57,w73])) (BT.node 1 (BT.leaf [w13,w15,w41,w50,w57,w64]) (BT.node 1 (BT.leaf [w13,w15,w41,w45,w57,w67]) (BT.leaf [w13,w15,w39,w45,w57,w67])))) (BT.node 3 (BT.node 1 (BT.leaf [w13,w15,w20,w45,w57,w74]) (BT.node 1 (BT.leaf [w13,w39,w41,w45,w57,w64]) (BT.leaf [w13,w32,w39,w45,w57,w67]))) (BT.node 1 (BT.leaf [w13,w15,w41,w52,w57,w64]) (BT.node 1 (BT.leaf [w13,w15,w41,w45,w57,w73]) (BT.leaf [w13,w15,w32,w45,w57,w74]))))))) (BT.node 21 (BT.node 10 (BT.node 5 (BT.node 2 (BT.node 1 (BT.leaf [w13,w15,w32,w50,w57,w67]) (BT.leaf [w13,w15,w32,w49,w57,w67])) (BT.node 1 (BT.leaf [w13,w15,w20,w49,w62,w64]) (BT.node 1 (BT.leaf [w13,w15,w20,w49,w57,w73]) (BT.leaf [w13,w32,w49,w50,w57,w64])))) (BT.node 2 (BT.node 1 (BT.leaf [w13,w32,w45,w49,w57,w67]) (BT.leaf [w13,w15,w50,w52,w57,w64])) (BT.node 1 (BT.leaf [w13,w15,w45,w50,w62,w64]) (BT.node 1 (BT.leaf [w13,w15,w45,w50,w57,w73]) (BT.leaf [w13,w32,w45,w58,w67]))))) (BT.node 5 (BT.node 2 (BT.node 1 (BT.leaf [w13,w15,w32,w45,w58,w67]) (BT.leaf [w13,w32,w45,w57,w58,w67])) (BT.node 1 (BT.leaf [w13,w15,w32,w52,w57,w67]) (BT.node 1 (BT.leaf [w13,w15,w45,w52,w57,w67]) (BT.leaf [w13,w15,w32,w45,w62,w67])))) (BT.node 3 (BT.node 1 (BT.leaf [w13,w15,w45,w57,w62,w67]) (BT.node 1 (BT.leaf [w13,w15,w45,w57,w67,w74]) (BT.leaf [w13,w15,w32,w57,w63,w67]))) (BT.node 1 (BT.leaf [w13,w15,w32,w57,w67,w78]) (BT.node 1 (BT.leaf [w15,w32,w45,w57,w67,w104]) (BT.leaf [w13,w32,w45,w57,w67,w101])))))) (BT.node 10 (BT.node 5 (BT.node 2 (BT.node 1 (BT.leaf [w13,w15,w45,w57,w67,w98]) (BT.leaf [w13,w15,w32,w57,w67,w90])) (BT.node 1 (BT.leaf [w13,w15,w32,w45,w67,w71]) (BT.node 1 (BT.leaf [w13,w15,w32,w45,w57,w60]) (BT.leaf [w13,w15,w20,w45,w58,w73])))) (BT.node 2 (BT.node 1 (BT.leaf [w13,w15,w45,w62,w64,w67]) (BT.leaf [w13,w15,w45,w57,w67,w73])) (BT.node 1 (BT.leaf [w13,w15,w32,w57,w67,w77]) (BT.node 1 (BT.leaf [w13,w15,w20,w52,w57,w73]) (BT.leaf [w13,w15,w45,w57,w73,w74]))))) (BT.node 5 (BT.node 2 (BT.node 1 (BT.leaf [w13,w15,w20,w57,w63,w73]) (BT.leaf [w13,w15,w20,w57,w73,w80])) (BT.node 1 (BT.leaf [w13,w15,w20,w45,w57,w103]) (BT.node 1 (BT.leaf [w13,w15,w20,w45,w62,w103]) (BT.leaf [w15,w20,w45,w57,w73,w104])))) (BT.node 3 (BT.node 1 (BT.leaf [w13,w15,w45,w62,w64,w100]) (BT.node 1 (BT.leaf [w13,w15,w45,w57,w73,w100]) (BT.leaf [w13,w15,w20,w57,w73,w90]))) (BT.node 1 (BT.leaf [w13,w15,w20,w45,w61,w62]) (BT.node 1 (BT.leaf [w13,w15,w20,w45,w56,w57]) (BT.leaf [w13,w15,w20,w45,w62,w73])))))))) (BT.node 42 (BT.node 21 (BT.node 10 (BT.node 5 (BT.node 2 (BT.node 1 (BT.leaf [w13,w15,w20,w57,w73,w77]) (BT.leaf [w13,w15,w20,w45,w62,w102])) (BT.node 1 (BT.leaf [w13,w15,w20,w32,w63,w102]) (BT.node 1 (BT.leaf [w13,w16,w32,w45,w57,w67]) (BT.leaf [w13,w15,w24,w45,w62,w64])))) (BT.node 2 (BT.node 1 (BT.leaf [w13,w15,w24,w45,w57,w73]) (BT.leaf [w13,w15,w35,w45,w57,w67])) (BT.node 1 (BT.leaf [w6,w13,w32,w45,w58,w67]) (BT.node 1 (BT.leaf [w13,w15,w26,w32,w45,w57,w64]) (BT.leaf [w10,w13,w15,w26,w32,w45,w57,w64]))))) (BT.node 5 (BT.node 2 (BT.node 1 (BT.leaf [w13,w15,w18,w20,w32,w45,w57,w64]) (BT.leaf [w13,w15,w20,w37,w45,w57,w64])) (BT.node 1 (BT.leaf [w10,w13,w15,w20,w37,w45,w57,w64]) (BT.node 1 (BT.leaf [w13,w15,w20,w32,w37,w45,w57,w64]) (BT.leaf [w3,w13,w15,w20,w32,w57,w64])))) (BT.node 3 (BT.node 1 (BT.leaf [w3,w10,w13,w15,w20,w32,w57,w64]) (BT.node 1 (BT.leaf [w3,w13,w15,w20,w32,w45,w57,w64]) (BT.leaf [w0,w10,w13,w15,w20,w45,w57,w64]))) (BT.node 1 (BT.leaf [w10,w15,w20,w32,w48,w57,w64]) (BT.node 1 (BT.leaf [w10,w13,w15,w20,w32,w48,w57,w64]) (BT.leaf [w10,w15,w20,w32,w45,w48,w57,w64])))))) (BT.node 10 (BT.node 5 (BT.node 2 (BT.node 1 (BT.leaf [w10,w13,w15,w20,w32,w45,w57,w69]) (BT.leaf [w10,w13,w15,w20,w39,w45,w57,w64])) (BT.node 1 (BT.leaf [w10,w13,w15,w32,w45,w57,w67]) (BT.node 1 (BT.leaf [w10,w13,w15,w20,w32,w45,w57,w67]) (BT.leaf [w10,w13,w15,w32,w45,w57,w64,w67])))) (BT.node 2 (BT.node 1 (BT.leaf [w4,w10,w13,w15,w20,w32,w45,w64]) (BT.leaf [w10,w13,w15,w20,w45,w57,w73])) (BT.node 1 (BT.leaf [w10,w13,w15,w20,w32,w45,w57,w73]) (BT.node 1 (BT.leaf [w10,w13,w15,w20,w45,w57,w62,w64]) (BT.leaf [w10,w13,w15,w20,w32,w57,w77]))))) (BT.node 5 (BT.node 2 (BT.node 1 (BT.leaf [w10,w13,w15,w20,w32,w45,w57,w77]) (BT.leaf [w10,w13,w15,w20,w32,w57,w63,w64])) (BT.node 1 (BT.leaf [w10,w13,w15,w24,w32,w45,w57,w64]) (BT.node 1 (BT.leaf [w10,w13,w15,w20,w35,w45,w57,w64]) (BT.leaf [w6,w13,w15,w26,w32,w45,w57,w64])))) (BT.node 3 (BT.node 1 (BT.leaf [w6,w13,w15,w20,w37,w45,w57,w64]) (BT.node 1 (BT.leaf [w3,w6,w13,w15,w20,w32,w57,w64]) (BT.leaf [w6,w10,w15,w20,w32,w48,w57,w64]))) (BT.node 1 (BT.leaf [w6,w10,w13,w15,w32,w45,w57,w67]) (BT.node 1 (BT.leaf [w6,w10,w13,w15,w20,w45,w57,w73]) (BT.leaf [w6,w10,w13,w15,w20,w32,w57,w77]))))))) (BT.node 21 (BT.node 10 (BT.node 5 (BT.node 2 (BT.node 1 (BT.leaf [w13,w16,w25,w32,w45,w57,w64]) (BT.leaf [w6,w13,w16,w25,w32,w45,w57,w64])) (BT.node 1 (BT.leaf [w13,w15,w16,w25,w32,w45,w57,w64]) (BT.node 1 (BT.leaf [w13,w15,w24,w26,w32,w45,w57,w64]) (BT.leaf [w13,w15,w24,w36,w45,w57,w64])))) (BT.node 2 (BT.node 1 (BT.leaf [w6,w13,w15,w25,w35,w45,w57,w64]) (BT.leaf [w13,w15,w24,w32,w36,w45,w57,w64])) (BT.node 1 (BT.leaf [w1,w13,w15,w25,w32,w45,w57,w64]) (BT.node 1 (BT.leaf [w0,w6,w13,w15,w25,w45,w57,w64]) (BT.leaf [w6,w15,w25,w32,w48,w57,w64]))))) (BT.node 5 (BT.node 2 (BT.node 1 (BT.leaf [w6,w13,w15,w25,w32,w48,w57,w64]) (BT.leaf [w6,w15,w25,w32,w45,w48,w57,w64])) (BT.node 1 (BT.leaf [w6,w13,w15,w25,w32,w45,w59,w64]) (BT.node 1 (BT.leaf [w6,w13,w15,w25,w32,w45,w57,w69]) (BT.leaf [w6,w13,w15,w25,w39,w45,w57,w64])))) (BT.node 3 (BT.node 1 (BT.leaf [w6,w13,w17,w32,w45,w57,w67]) (BT.node 1 (BT.leaf [w6,w13,w15,w25,w32,w45,w58,w64]) (BT.leaf [w6,w13,w17,w32,w45,w57,w64,w67]))) (BT.node 1 (BT.leaf [w4,w6,w13,w17,w20,w32,w45,w64]) (BT.node 1 (BT.leaf [w6,w13,w15,w25,w42,w45,w57,w64]) (BT.leaf [w4,w6,w13,w15,w25,w32,w45,w64])))))) (BT.node 11 (BT.node 5 (BT.node 2 (BT.node 1 (BT.leaf [w6,w13,w15,w25,w45,w62,w64]) (BT.leaf [w6,w13,w15,w25,w32,w45,w62,w64])) (BT.node 1 (BT.leaf [w6,w13,w15,w25,w45,w57,w62,w64]) (BT.node 1 (BT.leaf [w6,w13,w15,w25,w45,w57,w73]) (BT.leaf [w6,w13,w15,w25,w32,w45,w57,w73])))) (BT.node 3 (BT.node 1 (BT.leaf [w6,w13,w15,w25,w45,w57,w64,w73]) (BT.node 1 (BT.leaf [w6,w13,w15,w25,w32,w63,w64]) (BT.leaf [w6,w13,w15,w25,w32,w45,w63,w64]))) (BT.node 1 (BT.leaf [w6,w13,w15,w25,w32,w57,w63,w64]) (BT.node 1 (BT.leaf [w6,w13,w15,w25,w32,w57,w77]) (BT.leaf [w6,w13,w15,w25,w32,w45,w57,w77]))))) (BT.node 5 (BT.node 2 (BT.node 1 (BT.leaf [w6,w13,w15,w25,w32,w57,w64,w77]) (BT.leaf [w6,w13,w17,w25,w32,w45,w57,w64])) (BT.node 1 (BT.leaf [w6,w13,w15,w25,w36,w45,w57,w64]) (BT.node 1 (BT.leaf [w6,w13,w15,w24,w36,w45,w57,w64]) (BT.leaf [w6,w8,w15,w24,w32,w48,w57,w64])))) (BT.node 3 (BT.node 1 (BT.leaf [w6,w8,w13,w16,w32,w45,w57,w67]) (BT.node 1 (BT.leaf [w6,w8,w13,w15,w24,w45,w62,w64]) (BT.leaf [w6,w8,w13,w15,w24,w45,w57,w73]))) (BT.node 1 (BT.leaf [w6,w8,w13,w15,w24,w32,w63,w64]) (BT.node 1 (BT.leaf [w6,w8,w13,w15,w24,w32,w57,w77]) (BT.leaf [w13,w15,w24,w25,w32,w45,w57,w64]))))))))) (BT.node 85 (BT.node 42 (BT.node 21 (BT.node 10 (BT.node 5 (BT.node 2 (BT.node 1 (BT.leaf [w13,w15,w16,w20,w36,w45,w57,w64]) (BT.leaf [w6,w15,w17,w20,w32,w48,w57,w64])) (BT.node 1 (BT.leaf [w6,w13,w15,w25,w41,w45,w57,w64]) (BT.node 1 (BT.leaf [w6,w13,w15,w25,w32,w45,w57,w67]) (BT.leaf [w6,w13,w15,w20,w40,w45,w57,w64])))) (BT.node 2 (BT.node 1 (BT.leaf [w6,w13,w15,w17,w32,w45,w57,w67]) (BT.leaf [w6,w13,w15,w17,w20,w45,w62,w64])) (BT.node 1 (BT.leaf [w6,w13,w15,w17,w20,w45,w57,w73]) (BT.node 1 (BT.leaf [w6,w13,w15,w17,w20,w32,w63,w64]) (BT.leaf [w6,w13,w15,w17,w20,w32,w57,w77]))))) (BT.node 5 (BT.node 2 (BT.node 1 (BT.leaf [w13,w15,w20,w35,w37,w45,w57,w64]) (BT.leaf [w1,w13,w15,w20,w36,w45,w57,w64])) (BT.node 1 (BT.leaf [w6,w15,w20,w36,w48,w57,w64]) (BT.node 1 (BT.leaf [w6,w13,w15,w20,w36,w48,w57,w64]) (BT.leaf [w6,w15,w20,w36,w45,w48,w57,w64])))) (BT.node 3 (BT.node 1 (BT.leaf [w6,w13,w15,w20,w36,w45,w57,w69]) (BT.node 1 (BT.leaf [w6,w13,w15,w36,w45,w57,w67]) (BT.leaf [w6,w13,w15,w20,w36,w45,w57,w67]))) (BT.node 1 (BT.leaf [w6,w13,w15,w36,w45,w57,w64,w67]) (BT.node 1 (BT.leaf [w4,w6,w13,w15,w20,w36,w45,w64]) (BT.leaf [w6,w13,w15,w20,w36,w57,w77])))))) (BT.node 10 (BT.node 5 (BT.node 2 (BT.node 1 (BT.leaf [w6,w13,w15,w20,w36,w45,w57,w77]) (BT.leaf [w6,w13,w15,w20,w36,w57,w63,w64])) (BT.node 1 (BT.leaf [w6,w8,w15,w20,w35,w48,w57,w64]) (BT.node 1 (BT.leaf [w6,w8,w13,w15,w35,w45,w57,w67]) (BT.leaf [w6,w8,w13,w15,w20,w35,w57,w77])))) (BT.node 2 (BT.node 1 (BT.leaf [w13,w15,w20,w35,w36,w45,w57,w64]) (BT.leaf [w6,w15,w20,w32,w36,w48,w57,w64])) (BT.node 1 (BT.leaf [w6,w13,w15,w32,w36,w45,w57,w67]) (BT.node 1 (BT.leaf [w6,w13,w15,w20,w36,w45,w57,w73]) (BT.leaf [w6,w13,w15,w20,w32,w36,w57,w77]))))) (BT.node 5 (BT.node 2 (BT.node 1 (BT.leaf [w7,w13,w15,w20,w32,w45,w57,w64]) (BT.leaf [w6,w13,w15,w22,w32,w45,w57,w64])) (BT.node 1 (BT.leaf [w6,w13,w15,w20,w33,w45,w57,w64]) (BT.node 1 (BT.leaf [w1,w2,w13,w15,w20,w32,w57,w64]) (BT.leaf [w1,w8,w15,w20,w32,w48,w57,w64])))) (BT.node 3 (BT.node 1 (BT.leaf [w1,w8,w13,w15,w32,w45,w57,w67]) (BT.node 1 (BT.leaf [w1,w8,w13,w15,w20,w45,w57,w73]) (BT.leaf [w1,w8,w13,w15,w20,w32,w57,w77]))) (BT.node 1 (BT.leaf [w6,w9,w13,w15,w20,w45,w57,w64]) (BT.node 1 (BT.leaf [w6,w8,w13,w15,w21,w45,w57,w64]) (BT.leaf [w6,w8,w13,w15,w20,w45,w57,w65]))))))) (BT.node 21 (BT.node 10 (BT.node 5 (BT.node 2 (BT.node 1 (BT.leaf [w0,w6,w8,w15,w20,w48,w57,w64]) (BT.leaf [w0,w6,w8,w13,w15,w45,w57,w67])) (BT.node 1 (BT.leaf [w0,w6,w8,w13,w15,w20,w57,w77]) (BT.node 1 (BT.leaf [w6,w8,w15,w20,w39,w48,w57,w64]) (BT.leaf [w6,w8,w15,w32,w48,w57,w67])))) (BT.node 2 (BT.node 1 (BT.leaf [w6,w8,w15,w20,w32,w48,w57,w67]) (BT.leaf [w6,w8,w15,w32,w48,w57,w64,w67])) (BT.node 1 (BT.leaf [w4,w6,w8,w15,w20,w32,w48,w64]) (BT.node 1 (BT.leaf [w6,w8,w15,w20,w48,w57,w73]) (BT.leaf [w6,w8,w15,w20,w32,w48,w57,w73]))))) (BT.node 5 (BT.node 2 (BT.node 1 (BT.leaf [w6,w8,w15,w20,w48,w57,w62,w64]) (BT.leaf [w6,w8,w15,w20,w32,w48,w57,w79])) (BT.node 1 (BT.leaf [w6,w8,w15,w20,w32,w48,w57,w69]) (BT.node 1 (BT.leaf [w6,w8,w13,w15,w32,w48,w57,w67]) (BT.leaf [w6,w8,w13,w15,w20,w48,w57,w73])))) (BT.node 3 (BT.node 1 (BT.leaf [w6,w8,w13,w15,w20,w32,w57,w79]) (BT.node 1 (BT.leaf [w6,w8,w15,w32,w45,w48,w57,w67]) (BT.leaf [w6,w8,w15,w20,w45,w48,w57,w73]))) (BT.node 1 (BT.leaf [w6,w8,w15,w20,w32,w48,w57,w77]) (BT.node 1 (BT.leaf [w6,w8,w15,w20,w32,w45,w59,w69]) (BT.leaf [w6,w8,w13,w15,w32,w45,w59,w67])))))) (BT.node 11 (BT.node 5 (BT.node 2 (BT.node 1 (BT.leaf [w5,w6,w8,w13,w15,w32,w45,w64]) (BT.leaf [w6,w8,w13,w15,w20,w45,w59,w73])) (BT.node 1 (BT.leaf [w6,w8,w13,w15,w20,w32,w59,w77]) (BT.node 1 (BT.leaf [w6,w8,w13,w15,w41,w45,w57,w67]) (BT.leaf [w4,w6,w8,w13,w15,w41,w45,w64])))) (BT.node 3 (BT.node 1 (BT.leaf [w6,w8,w13,w15,w39,w45,w57,w67]) (BT.node 1 (BT.leaf [w6,w8,w13,w15,w20,w45,w57,w74]) (BT.leaf [w6,w8,w13,w15,w20,w39,w63,w64]))) (BT.node 1 (BT.leaf [w6,w8,w13,w15,w20,w39,w57,w77]) (BT.node 1 (BT.leaf [w6,w8,w13,w32,w45,w58,w67]) (BT.leaf [w6,w8,w13,w15,w32,w45,w58,w67]))))) (BT.node 5 (BT.node 2 (BT.node 1 (BT.leaf [w6,w8,w13,w32,w45,w57,w58,w67]) (BT.leaf [w6,w8,w13,w15,w45,w57,w62,w67])) (BT.node 1 (BT.leaf [w6,w8,w13,w15,w45,w57,w67,w74]) (BT.node 1 (BT.leaf [w6,w8,w13,w15,w32,w57,w63,w67]) (BT.leaf [w4,w6,w8,w13,w15,w32,w45,w67])))) (BT.node 3 (BT.node 1 (BT.leaf [w6,w8,w13,w15,w20,w45,w58,w73]) (BT.node 1 (BT.leaf [w6,w8,w13,w15,w20,w32,w58,w77]) (BT.leaf [w6,w8,w13,w15,w45,w57,w67,w73]))) (BT.node 1 (BT.leaf [w6,w8,w13,w15,w32,w57,w67,w77]) (BT.node 1 (BT.leaf [w6,w8,w14,w15,w20,w32,w45,w64]) (BT.leaf [w6,w8,w13,w15,w23,w32,w45,w57])))))))) (BT.node 42 (BT.node 21 (BT.node 10 (BT.node 5 (BT.node 2 (BT.node 1 (BT.leaf [w6,w8,w13,w15,w20,w34,w45,w64]) (BT.leaf [w6,w8,w13,w15,w20,w32,w46,w64])) (BT.node 1 (BT.leaf [w4,w6,w8,w13,w15,w20,w45,w73]) (BT.node 1 (BT.leaf [w4,w6,w8,w13,w15,w20,w32,w77]) (BT.leaf [w6,w8,w13,w15,w20,w62,w77])))) (BT.node 2 (BT.node 1 (BT.leaf [w6,w8,w13,w15,w20,w45,w62,w77]) (BT.leaf [w6,w8,w13,w15,w20,w57,w63,w73])) (BT.node 1 (BT.leaf [w6,w8,w13,w15,w20,w45,w62,w73]) (BT.node 1 (BT.leaf [w6,w8,w13,w15,w20,w32,w62,w77]) (BT.leaf [w6,w8,w13,w15,w20,w57,w73,w77]))))) (BT.node 5 (BT.node 2 (BT.node 1 (BT.leaf [w6,w8,w13,w15,w20,w57,w62,w77]) (BT.leaf [w6,w8,w13,w15,w20,w32,w63,w77])) (BT.node 1 (BT.leaf [w10,w15,w20,w32,w57,w85]) (BT.node 1 (BT.leaf [w10,w13,w15,w20,w62,w81]) (BT.leaf [w10,w13,w15,w20,w32,w91])))) (BT.node 3 (BT.node 1 (BT.leaf [w6,w8,w15,w20,w62,w85]) (BT.node 1 (BT.leaf [w13,w15,w26,w45,w57,w81]) (BT.leaf [w13,w15,w20,w45,w57,w84]))) (BT.node 1 (BT.leaf [w10,w15,w27,w45,w64,w81]) (BT.node 1 (BT.leaf [w10,w13,w15,w20,w63,w81]) (BT.leaf [w10,w13,w15,w20,w45,w91])))))) (BT.node 10 (BT.node 5 (BT.node 2 (BT.node 1 (BT.leaf [w13,w15,w24,w45,w57,w83]) (BT.leaf [w6,w17,w27,w45,w64,w81])) (BT.node 1 (BT.leaf [w6,w13,w15,w25,w63,w81]) (BT.node 1 (BT.leaf [w6,w13,w15,w25,w45,w91]) (BT.leaf [w6,w15,w27,w45,w64,w83])))) (BT.node 2 (BT.node 1 (BT.leaf [w6,w13,w15,w20,w63,w83]) (BT.leaf [w6,w8,w15,w27,w77,w81])) (BT.node 1 (BT.leaf [w6,w8,w15,w27,w45,w93]) (BT.node 1 (BT.leaf [w13,w15,w37,w45,w57,w81]) (BT.leaf [w13,w15,w32,w45,w57,w84]))))) (BT.node 5 (BT.node 2 (BT.node 1 (BT.leaf [w10,w19,w32,w45,w57,w81]) (BT.leaf [w13,w15,w35,w45,w57,w83])) (BT.node 1 (BT.leaf [w6,w19,w36,w45,w57,w81]) (BT.node 1 (BT.leaf [w6,w19,w32,w45,w57,w83]) (BT.leaf [w13,w18,w32,w45,w64,w81])))) (BT.node 3 (BT.node 1 (BT.leaf [w13,w15,w37,w45,w64,w81]) (BT.node 1 (BT.leaf [w13,w15,w32,w45,w64,w84]) (BT.leaf [w10,w13,w15,w45,w73,w81]))) (BT.node 1 (BT.leaf [w10,w13,w15,w32,w77,w81]) (BT.node 1 (BT.leaf [w10,w13,w15,w32,w45,w93]) (BT.leaf [w13,w16,w36,w45,w64,w81]))))))) (BT.node 21 (BT.node 10 (BT.node 5 (BT.node 2 (BT.node 1 (BT.leaf [w13,w16,w32,w45,w64,w83]) (BT.leaf [w6,w13,w17,w45,w73,w81])) (BT.node 1 (BT.leaf [w6,w13,w17,w32,w77,w81]) (BT.node 1 (BT.leaf [w6,w13,w17,w32,w45,w93]) (BT.leaf [w13,w15,w35,w45,w64,w83])))) (BT.node 2 (BT.node 1 (BT.leaf [w6,w13,w15,w36,w77,w81]) (BT.leaf [w6,w13,w15,w36,w45,w93])) (BT.node 1 (BT.leaf [w6,w13,w15,w45,w73,w83]) (BT.node 1 (BT.leaf [w6,w13,w15,w32,w77,w83]) (BT.leaf [w10,w15,w20,w32,w57,w93]))))) (BT.node 5 (BT.node 2 (BT.node 1 (BT.leaf [w15,w20,w32,w59,w69,w81]) (BT.leaf [w15,w20,w32,w57,w69,w85])) (BT.node 1 (BT.leaf [w13,w15,w32,w59,w67,w81]) (BT.node 1 (BT.leaf [w13,w15,w20,w59,w73,w81]) (BT.leaf [w13,w15,w20,w32,w59,w93])))) (BT.node 3 (BT.node 1 (BT.leaf [w13,w15,w20,w32,w57,w95]) (BT.node 1 (BT.leaf [w15,w32,w57,w59,w67,w81]) (BT.leaf [w15,w20,w57,w59,w73,w81]))) (BT.node 1 (BT.leaf [w15,w20,w32,w59,w81,w102]) (BT.node 1 (BT.leaf [w15,w20,w32,w57,w69,w93]) (BT.leaf [w15,w20,w32,w57,w64,w92])))))) (BT.node 11 (BT.node 5 (BT.node 2 (BT.node 1 (BT.leaf [w15,w20,w32,w57,w59,w93]) (BT.leaf [w15,w28,w32,w57,w64,w85])) (BT.node 1 (BT.leaf [w15,w20,w39,w57,w64,w85]) (BT.node 1 (BT.leaf [w15,w32,w41,w57,w64,w85]) (BT.leaf [w15,w32,w57,w67,w85])))) (BT.node 3 (BT.node 1 (BT.leaf [w15,w20,w32,w57,w67,w85]) (BT.node 1 (BT.leaf [w15,w32,w57,w64,w67,w85]) (BT.leaf [w15,w20,w57,w73,w85]))) (BT.node 1 (BT.leaf [w15,w20,w32,w57,w73,w85]) (BT.node 1 (BT.leaf [w15,w20,w57,w62,w64,w85]) (BT.leaf [w15,w20,w32,w57,w85,w102]))))) (BT.node 5 (BT.node 2 (BT.node 1 (BT.leaf [w15,w20,w32,w57,w85,w95]) (BT.leaf [w15,w32,w57,w64,w85,w100])) (BT.node 1 (BT.leaf [w15,w20,w57,w64,w85,w98]) (BT.node 1 (BT.leaf [w15,w20,w32,w57,w61,w85]) (BT.leaf [w15,w20,w32,w53,w57,w64])))) (BT.node 3 (BT.node 1 (BT.leaf [w13,w15,w32,w57,w67,w85]) (BT.node 1 (BT.leaf [w13,w15,w20,w57,w73,w85]) (BT.leaf [w15,w32,w57,w67,w81,w85]))) (BT.node 1 (BT.leaf [w15,w20,w57,w73,w81,w85]) (BT.node 1 (BT.leaf [w15,w20,w32,w57,w85,w93]) (BT.leaf [w13,w28,w39,w57,w64,w81])))))))))) (BT.node 170 (BT.node 85 (BT.node 42 (BT.node 21 (BT.node 10 (BT.node 5 (BT.node 2 (BT.node 1 (BT.leaf [w13,w28,w32,w57,w64,w86]) (BT.leaf [w13,w15,w28,w62,w64,w81])) (BT.node 1 (BT.leaf [w13,w15,w28,w57,w73,w81]) (BT.node 1 (BT.leaf [w13,w15,w28,w32,w64,w91]) (BT.leaf [w13,w15,w28,w32,w57,w93])))) (BT.node 2 (BT.node 1 (BT.leaf [w13,w15,w41,w57,w67,w81]) (BT.leaf [w13,w15,w41,w57,w64,w87])) (BT.node 1 (BT.leaf [w13,w15,w39,w57,w67,w81]) (BT.node 1 (BT.leaf [w13,w15,w20,w57,w74,w81]) (BT.leaf [w13,w15,w20,w39,w64,w91]))))) (BT.node 5 (BT.node 2 (BT.node 1 (BT.leaf [w13,w15,w20,w39,w57,w93]) (BT.leaf [w13,w39,w41,w57,w64,w81])) (BT.node 1 (BT.leaf [w13,w32,w39,w57,w67,w81]) (BT.node 1 (BT.leaf [w13,w15,w41,w57,w73,w81]) (BT.leaf [w13,w15,w41,w57,w64,w89])))) (BT.node 3 (BT.node 1 (BT.leaf [w13,w15,w32,w57,w74,w81]) (BT.node 1 (BT.leaf [w13,w15,w32,w41,w64,w91]) (BT.leaf [w13,w15,w32,w41,w57,w93]))) (BT.node 1 (BT.leaf [w13,w32,w58,w67,w81]) (BT.node 1 (BT.leaf [w13,w15,w32,w58,w67,w81]) (BT.leaf [w13,w32,w57,w58,w67,w81])))))) (BT.node 10 (BT.node 5 (BT.node 2 (BT.node 1 (BT.leaf [w13,w15,w32,w57,w67,w86]) (BT.leaf [w13,w32,w57,w67,w81,w86])) (BT.node 1 (BT.leaf [w13,w15,w32,w62,w67,w81]) (BT.node 1 (BT.leaf [w13,w15,w57,w62,w67,w81]) (BT.leaf [w13,w15,w57,w67,w74,w81])))) (BT.node 2 (BT.node 1 (BT.leaf [w13,w15,w32,w57,w67,w89]) (BT.leaf [w13,w15,w57,w67,w81,w89])) (BT.node 1 (BT.leaf [w13,w15,w32,w57,w67,w91]) (BT.node 1 (BT.leaf [w13,w15,w32,w67,w81,w91]) (BT.leaf [w13,w15,w32,w57,w67,w94]))))) (BT.node 5 (BT.node 2 (BT.node 1 (BT.leaf [w13,w15,w32,w57,w81,w94]) (BT.leaf [w15,w32,w57,w67,w81,w104])) (BT.node 1 (BT.leaf [w13,w32,w57,w67,w81,w101]) (BT.node 1 (BT.leaf [w13,w15,w57,w67,w81,w98]) (BT.leaf [w13,w15,w32,w67,w71,w81])))) (BT.node 3 (BT.node 1 (BT.leaf [w13,w15,w32,w57,w60,w81]) (BT.node 1 (BT.leaf [w13,w15,w32,w54,w57,w67]) (BT.leaf [w13,w15,w32,w57,w67,w87]))) (BT.node 1 (BT.leaf [w13,w15,w20,w58,w73,w81]) (BT.node 1 (BT.leaf [w13,w15,w20,w32,w58,w93]) (BT.leaf [w13,w15,w20,w32,w57,w94]))))))) (BT.node 21 (BT.node 10 (BT.node 5 (BT.node 2 (BT.node 1 (BT.leaf [w13,w15,w62,w64,w67,w81]) (BT.leaf [w13,w15,w57,w67,w73,w81])) (BT.node 1 (BT.leaf [w13,w15,w32,w64,w67,w91]) (BT.node 1 (BT.leaf [w13,w15,w32,w57,w67,w93]) (BT.leaf [w13,w15,w20,w57,w73,w87])))) (BT.node 2 (BT.node 1 (BT.leaf [w13,w15,w20,w57,w73,w86]) (BT.leaf [w13,w32,w57,w64,w86,w87])) (BT.node 1 (BT.leaf [w13,w15,w62,w64,w81,w87]) (BT.node 1 (BT.leaf [w13,w15,w57,w73,w81,w87]) (BT.leaf [w13,w15,w57,w64,w87,w89]))))) (BT.node 5 (BT.node 2 (BT.node 1 (BT.leaf [w13,w15,w32,w57,w87,w93]) (BT.leaf [w13,w15,w57,w73,w74,w81])) (BT.node 1 (BT.leaf [w13,w15,w20,w57,w81,w103]) (BT.node 1 (BT.leaf [w13,w15,w20,w62,w81,w103]) (BT.leaf [w13,w15,w20,w62,w93])))) (BT.node 3 (BT.node 1 (BT.leaf [w13,w15,w20,w57,w73,w91]) (BT.node 1 (BT.leaf [w13,w15,w20,w62,w81,w93]) (BT.leaf [w13,w15,w20,w57,w73,w96]))) (BT.node 1 (BT.leaf [w13,w15,w20,w57,w81,w96]) (BT.node 1 (BT.leaf [w15,w20,w57,w73,w81,w104]) (BT.leaf [w13,w15,w62,w64,w81,w100])))))) (BT.node 11 (BT.node 5 (BT.node 2 (BT.node 1 (BT.leaf [w13,w15,w57,w73,w81,w100]) (BT.leaf [w13,w15,w20,w61,w62,w81])) (BT.node 1 (BT.leaf [w13,w15,w20,w56,w57,w81]) (BT.node 1 (BT.leaf [w13,w15,w20,w54,w57,w73]) (BT.leaf [w13,w15,w20,w62,w73,w81])))) (BT.node 3 (BT.node 1 (BT.leaf [w13,w15,w20,w57,w73,w89]) (BT.node 1 (BT.leaf [w13,w15,w20,w32,w62,w93]) (BT.leaf [w13,w15,w20,w32,w57,w96]))) (BT.node 1 (BT.leaf [w13,w15,w20,w62,w81,w102]) (BT.node 1 (BT.leaf [w13,w15,w20,w57,w73,w93]) (BT.leaf [w13,w15,w20,w57,w62,w93]))))) (BT.node 5 (BT.node 2 (BT.node 1 (BT.leaf [w13,w15,w20,w57,w89,w93]) (BT.leaf [w13,w15,w20,w32,w91,w102])) (BT.node 1 (BT.leaf [w13,w15,w20,w32,w57,w105]) (BT.node 1 (BT.leaf [w15,w20,w32,w57,w93,w95]) (BT.leaf [w13,w15,w32,w57,w93,w94])))) (BT.node 3 (BT.node 1 (BT.leaf [w13,w15,w20,w57,w93,w96]) (BT.node 1 (BT.leaf [w13,w15,w20,w32,w91,w105]) (BT.leaf [w15,w20,w32,w57,w93,w104]))) (BT.node 1 (BT.leaf [w13,w15,w32,w64,w91,w100]) (BT.node 1 (BT.leaf [w13,w15,w32,w57,w93,w100]) (BT.leaf [w13,w15,w20,w57,w93,w98])))))))) (BT.node 42 (BT.node 21 (BT.node 10 (BT.node 5 (BT.node 2 (BT.node 1 (BT.leaf [w13,w15,w20,w32,w61,w91]) (BT.leaf [w13,w15,w20,w32,w44,w57])) (BT.node 1 (BT.leaf [w13,w15,w20,w32,w91,w93]) (BT.node 1 (BT.leaf [w6,w15,w32,w57,w67,w85]) (BT.leaf [w6,w15,w20,w57,w73,w85])))) (BT.node 2 (BT.node 1 (BT.leaf [w6,w13,w32,w58,w67,w81]) (BT.leaf [w6,w13,w15,w20,w62,w93])) (BT.node 1 (BT.leaf [w15,w20,w45,w57,w64,w84]) (BT.node 1 (BT.leaf [w10,w15,w20,w57,w77,w81]) (BT.leaf [w10,w15,w20,w45,w57,w93]))))) (BT.node 5 (BT.node 2 (BT.node 1 (BT.leaf [w6,w15,w20,w57,w77,w83]) (BT.leaf [w6,w8,w15,w20,w63,w93])) (BT.node 1 (BT.leaf [w19,w27,w45,w57,w64,w81]) (BT.node 1 (BT.leaf [w15,w27,w45,w59,w64,w81]) (BT.leaf [w13,w19,w45,w57,w67,w81])))) (BT.node 3 (BT.node 1 (BT.leaf [w13,w15,w45,w57,w70,w81]) (BT.node 1 (BT.leaf [w13,w15,w27,w45,w64,w91]) (BT.leaf [w13,w15,w27,w45,w57,w93]))) (BT.node 1 (BT.leaf [w15,w20,w45,w59,w69,w81]) (BT.node 1 (BT.leaf [w13,w15,w45,w59,w67,w81]) (BT.leaf [w13,w15,w20,w45,w59,w93])))))) (BT.node 10 (BT.node 5 (BT.node 2 (BT.node 1 (BT.leaf [w15,w45,w57,w59,w67,w81]) (BT.leaf [w15,w20,w57,w69,w77,w81])) (BT.node 1 (BT.leaf [w15,w20,w45,w59,w81,w102]) (BT.node 1 (BT.leaf [w15,w20,w45,w57,w69,w93]) (BT.leaf [w15,w20,w45,w57,w59,w93])))) (BT.node 2 (BT.node 1 (BT.leaf [w13,w15,w20,w47,w57,w64]) (BT.leaf [w13,w15,w20,w45,w57,w68])) (BT.node 1 (BT.leaf [w12,w13,w15,w45,w57,w67]) (BT.node 1 (BT.leaf [w15,w45,w57,w67,w81,w85]) (BT.leaf [w15,w20,w57,w64,w85,w97]))))) (BT.node 5 (BT.node 2 (BT.node 1 (BT.leaf [w15,w20,w45,w57,w85,w93]) (BT.leaf [w13,w28,w49,w57,w64,w81])) (BT.node 1 (BT.leaf [w13,w28,w45,w57,w64,w86]) (BT.node 1 (BT.leaf [w13,w15,w28,w45,w64,w91]) (BT.leaf [w13,w15,w28,w45,w57,w93])))) (BT.node 3 (BT.node 1 (BT.leaf [w13,w15,w50,w57,w67,w81]) (BT.node 1 (BT.leaf [w13,w15,w50,w57,w64,w87]) (BT.leaf [w13,w15,w49,w57,w67,w81]))) (BT.node 1 (BT.leaf [w13,w15,w20,w49,w64,w91]) (BT.node 1 (BT.leaf [w13,w15,w20,w49,w57,w93]) (BT.leaf [w13,w49,w50,w57,w64,w81]))))))) (BT.node 21 (BT.node 10 (BT.node 5 (BT.node 2 (BT.node 1 (BT.leaf [w13,w45,w49,w57,w67,w81]) (BT.leaf [w13,w15,w50,w57,w64,w97])) (BT.node 1 (BT.leaf [w13,w15,w43,w45,w64,w81]) (BT.node 1 (BT.leaf [w13,w15,w45,w50,w64,w91]) (BT.leaf [w13,w15,w45,w50,w57,w93])))) (BT.node 2 (BT.node 1 (BT.leaf [w13,w45,w58,w67,w81]) (BT.leaf [w13,w15,w45,w58,w67,w81])) (BT.node 1 (BT.leaf [w13,w45,w57,w58,w67,w81]) (BT.node 1 (BT.leaf [w4,w13,w45,w58,w64,w81]) (BT.leaf [w13,w15,w45,w57,w67,w86]))))) (BT.node 5 (BT.node 2 (BT.node 1 (BT.leaf [w13,w45,w57,w67,w81,w86]) (BT.leaf [w13,w15,w57,w63,w67,w81])) (BT.node 1 (BT.leaf [w13,w15,w57,w67,w78,w81]) (BT.node 1 (BT.leaf [w13,w15,w45,w57,w67,w97]) (BT.leaf [w13,w15,w57,w67,w81,w97])))) (BT.node 3 (BT.node 1 (BT.leaf [w13,w15,w45,w57,w67,w91]) (BT.node 1 (BT.leaf [w13,w15,w45,w67,w81,w91]) (BT.leaf [w13,w15,w45,w57,w67,w94]))) (BT.node 1 (BT.leaf [w13,w15,w45,w57,w81,w94]) (BT.node 1 (BT.leaf [w15,w45,w57,w67,w81,w104]) (BT.leaf [w13,w45,w57,w67,w81,w101])))))) (BT.node 11 (BT.node 5 (BT.node 2 (BT.node 1 (BT.leaf [w13,w15,w57,w67,w81,w90]) (BT.leaf [w13,w15,w45,w67,w71,w81])) (BT.node 1 (BT.leaf [w13,w15,w45,w57,w60,w81]) (BT.node 1 (BT.leaf [w13,w15,w45,w54,w57,w67]) (BT.leaf [w13,w15,w45,w57,w67,w87])))) (BT.node 3 (BT.node 1 (BT.leaf [w13,w15,w20,w45,w58,w93]) (BT.node 1 (BT.leaf [w13,w15,w20,w45,w57,w94]) (BT.leaf [w13,w15,w57,w67,w77,w81]))) (BT.node 1 (BT.leaf [w13,w15,w45,w64,w67,w91]) (BT.node 1 (BT.leaf [w13,w15,w45,w57,w67,w93]) (BT.leaf [w14,w15,w45,w57,w64,w81]))))) (BT.node 5 (BT.node 2 (BT.node 1 (BT.leaf [w13,w15,w45,w57,w66,w81]) (BT.leaf [w4,w13,w15,w45,w64,w91])) (BT.node 1 (BT.leaf [w4,w13,w15,w45,w57,w93]) (BT.node 1 (BT.leaf [w13,w45,w57,w64,w86,w87]) (BT.leaf [w13,w15,w57,w64,w87,w97])))) (BT.node 3 (BT.node 1 (BT.leaf [w13,w15,w45,w57,w87,w93]) (BT.node 1 (BT.leaf [w13,w15,w20,w63,w81,w102]) (BT.leaf [w13,w15,w20,w57,w77,w93]))) (BT.node 1 (BT.leaf [w13,w15,w20,w57,w63,w93]) (BT.node 1 (BT.leaf [w13,w15,w20,w57,w93,w97]) (BT.leaf [w13,w15,w20,w45,w91,w102]))))))))) (BT.node 85 (BT.node 42 (BT.node 21 (BT.node 10 (BT.node 5 (BT.node 2 (BT.node 1 (BT.leaf [w13,w15,w20,w45,w57,w105]) (BT.leaf [w15,w20,w45,w57,w93,w95])) (BT.node 1 (BT.leaf [w13,w15,w45,w57,w93,w94]) (BT.node 1 (BT.leaf [w13,w15,w20,w57,w93,w99]) (BT.leaf [w13,w15,w20,w45,w91,w105])))) (BT.node 2 (BT.node 1 (BT.leaf [w15,w20,w45,w57,w93,w104]) (BT.leaf [w13,w15,w45,w64,w91,w100])) (BT.node 1 (BT.leaf [w13,w15,w45,w57,w93,w100]) (BT.node 1 (BT.leaf [w13,w15,w20,w57,w90,w93]) (BT.leaf [w13,w15,w20,w45,w61,w91]))))) (BT.node 5 (BT.node 2 (BT.node 1 (BT.leaf [w13,w15,w20,w44,w45,w57]) (BT.leaf [w13,w15,w20,w45,w91,w93])) (BT.node 1 (BT.leaf [w15,w20,w45,w57,w64,w106]) (BT.node 1 (BT.leaf [w11,w15,w20,w45,w57,w64]) (BT.leaf [w13,w16,w45,w57,w67,w81])))) (BT.node 3 (BT.node 1 (BT.leaf [w13,w15,w24,w45,w64,w91]) (BT.node 1 (BT.leaf [w13,w15,w24,w45,w57,w93]) (BT.leaf [w13,w15,w45,w57,w67,w82]))) (BT.node 1 (BT.leaf [w6,w13,w45,w58,w67,w81]) (BT.node 1 (BT.leaf [w15,w32,w45,w57,w64,w84]) (BT.leaf [w10,w15,w32,w57,w77,w81])))))) (BT.node 10 (BT.node 5 (BT.node 2 (BT.node 1 (BT.leaf [w10,w15,w32,w45,w57,w93]) (BT.leaf [w6,w15,w32,w57,w77,w83])) (BT.node 1 (BT.leaf [w19,w38,w45,w57,w64,w81]) (BT.node 1 (BT.leaf [w19,w32,w45,w57,w69,w81]) (BT.leaf [w13,w19,w45,w57,w73,w81])))) (BT.node 2 (BT.node 1 (BT.leaf [w13,w19,w32,w45,w57,w93]) (BT.leaf [w13,w15,w45,w57,w75,w81])) (BT.node 1 (BT.leaf [w13,w15,w38,w45,w57,w93]) (BT.node 1 (BT.leaf [w15,w32,w45,w59,w69,w81]) (BT.leaf [w13,w15,w45,w59,w73,w81]))))) (BT.node 5 (BT.node 2 (BT.node 1 (BT.leaf [w13,w15,w32,w45,w59,w93]) (BT.leaf [w15,w45,w57,w59,w73,w81])) (BT.node 1 (BT.leaf [w15,w32,w45,w59,w81,w102]) (BT.node 1 (BT.leaf [w15,w32,w45,w57,w59,w93]) (BT.leaf [w15,w32,w57,w69,w77,w81])))) (BT.node 3 (BT.node 1 (BT.leaf [w15,w32,w45,w69,w81,w102]) (BT.node 1 (BT.leaf [w15,w32,w45,w57,w69,w93]) (BT.leaf [w15,w45,w57,w73,w81,w85]))) (BT.node 1 (BT.leaf [w15,w32,w57,w64,w85,w97]) (BT.node 1 (BT.leaf [w15,w32,w45,w64,w85,w91]) (BT.leaf [w15,w32,w45,w57,w85,w93]))))))) (BT.node 21 (BT.node 10 (BT.node 5 (BT.node 2 (BT.node 1 (BT.leaf [w13,w39,w49,w57,w64,w81]) (BT.leaf [w13,w39,w45,w58,w64,w81])) (BT.node 1 (BT.leaf [w13,w39,w45,w57,w64,w86]) (BT.node 1 (BT.leaf [w13,w15,w39,w45,w57,w93]) (BT.leaf [w13,w39,w52,w57,w64,w81])))) (BT.node 2 (BT.node 1 (BT.leaf [w13,w39,w45,w62,w64,w81]) (BT.leaf [w13,w39,w45,w57,w64,w89])) (BT.node 1 (BT.leaf [w13,w32,w39,w45,w57,w93]) (BT.node 1 (BT.leaf [w13,w32,w49,w58,w64,w81]) (BT.leaf [w13,w32,w49,w57,w64,w86]))))) (BT.node 5 (BT.node 2 (BT.node 1 (BT.leaf [w13,w15,w49,w57,w73,w81]) (BT.leaf [w13,w15,w32,w49,w57,w93])) (BT.node 1 (BT.leaf [w13,w49,w52,w57,w64,w81]) (BT.node 1 (BT.leaf [w13,w45,w49,w57,w73,w81]) (BT.leaf [w13,w32,w49,w57,w64,w97])))) (BT.node 3 (BT.node 1 (BT.leaf [w13,w32,w45,w49,w57,w93]) (BT.node 1 (BT.leaf [w13,w32,w45,w57,w67,w87]) (BT.leaf [w13,w15,w45,w58,w73,w81]))) (BT.node 1 (BT.leaf [w13,w15,w32,w45,w58,w93]) (BT.node 1 (BT.leaf [w13,w15,w45,w57,w73,w86]) (BT.leaf [w13,w45,w57,w73,w81,w86])))))) (BT.node 11 (BT.node 5 (BT.node 2 (BT.node 1 (BT.leaf [w13,w45,w57,w64,w86,w89]) (BT.leaf [w13,w32,w57,w64,w86,w97])) (BT.node 1 (BT.leaf [w13,w32,w45,w57,w87,w93]) (BT.node 1 (BT.leaf [w13,w15,w52,w62,w64,w81]) (BT.leaf [w13,w15,w52,w57,w73,w81])))) (BT.node 3 (BT.node 1 (BT.leaf [w13,w15,w52,w57,w64,w89]) (BT.node 1 (BT.leaf [w13,w15,w32,w52,w57,w93]) (BT.leaf [w13,w15,w52,w57,w64,w97]))) (BT.node 1 (BT.leaf [w13,w15,w45,w52,w57,w93]) (BT.node 1 (BT.leaf [w15,w30,w45,w57,w64,w81]) (BT.leaf [w13,w31,w45,w57,w64,w81]))))) (BT.node 5 (BT.node 2 (BT.node 1 (BT.leaf [w13,w15,w51,w57,w64,w81]) (BT.leaf [w13,w15,w45,w57,w72,w81])) (BT.node 1 (BT.leaf [w13,w15,w45,w57,w64,w88]) (BT.node 1 (BT.leaf [w13,w15,w29,w45,w57,w93]) (BT.leaf [w13,w15,w45,w62,w73,w81])))) (BT.node 3 (BT.node 1 (BT.leaf [w13,w15,w45,w62,w64,w89]) (BT.node 1 (BT.leaf [w13,w15,w32,w45,w62,w93]) (BT.leaf [w13,w15,w57,w73,w80,w81]))) (BT.node 1 (BT.leaf [w13,w15,w45,w57,w73,w97]) (BT.node 1 (BT.leaf [w13,w15,w57,w73,w81,w97]) (BT.leaf [w13,w15,w45,w73,w81,w103])))))))) (BT.node 42 (BT.node 21 (BT.node 10 (BT.node 5 (BT.node 2 (BT.node 1 (BT.leaf [w13,w15,w45,w73,w81,w91]) (BT.leaf [w13,w15,w45,w57,w73,w96])) (BT.node 1 (BT.leaf [w13,w15,w45,w57,w81,w96]) (BT.node 1 (BT.leaf [w15,w45,w57,w73,w81,w104]) (BT.leaf [w13,w45,w57,w73,w81,w101])))) (BT.node 2 (BT.node 1 (BT.leaf [w13,w15,w57,w73,w81,w90]) (BT.leaf [w13,w15,w45,w71,w73,w81])) (BT.node 1 (BT.leaf [w13,w15,w45,w56,w57,w81]) (BT.node 1 (BT.leaf [w13,w15,w45,w54,w57,w73]) (BT.leaf [w13,w15,w45,w57,w73,w89]))))) (BT.node 5 (BT.node 2 (BT.node 1 (BT.leaf [w13,w15,w32,w45,w57,w96]) (BT.leaf [w13,w15,w57,w73,w77,w81])) (BT.node 1 (BT.leaf [w13,w15,w45,w73,w81,w102]) (BT.node 1 (BT.leaf [w13,w15,w45,w57,w73,w93]) (BT.leaf [w13,w15,w57,w64,w89,w97])))) (BT.node 3 (BT.node 1 (BT.leaf [w13,w15,w45,w64,w89,w91]) (BT.node 1 (BT.leaf [w13,w15,w45,w57,w89,w93]) (BT.leaf [w13,w15,w32,w77,w81,w102]))) (BT.node 1 (BT.leaf [w13,w15,w32,w57,w77,w93]) (BT.node 1 (BT.leaf [w13,w15,w32,w64,w91,w97]) (BT.leaf [w13,w15,w32,w57,w93,w97])))))) (BT.node 10 (BT.node 5 (BT.node 2 (BT.node 1 (BT.leaf [w13,w15,w32,w45,w93,w102]) (BT.leaf [w13,w15,w32,w45,w91,w93])) (BT.node 1 (BT.leaf [w15,w32,w45,w57,w93,w95]) (BT.node 1 (BT.leaf [w13,w15,w45,w57,w93,w96]) (BT.leaf [w13,w15,w32,w57,w93,w99])))) (BT.node 2 (BT.node 1 (BT.leaf [w13,w15,w32,w45,w93,w105]) (BT.leaf [w15,w32,w45,w57,w93,w104])) (BT.node 1 (BT.leaf [w13,w32,w45,w57,w93,w101]) (BT.node 1 (BT.leaf [w13,w15,w45,w57,w93,w98]) (BT.leaf [w13,w15,w32,w57,w90,w93]))))) (BT.node 5 (BT.node 2 (BT.node 1 (BT.leaf [w13,w15,w32,w45,w71,w93]) (BT.leaf [w13,w15,w32,w44,w45,w57])) (BT.node 1 (BT.leaf [w13,w15,w45,w55,w64,w81]) (BT.node 1 (BT.leaf [w13,w15,w45,w64,w76,w81]) (BT.leaf [w13,w16,w45,w57,w73,w81])))) (BT.node 3 (BT.node 1 (BT.leaf [w13,w16,w32,w45,w57,w93]) (BT.node 1 (BT.leaf [w13,w15,w35,w45,w57,w93]) (BT.leaf [w13,w15,w45,w57,w73,w82]))) (BT.node 1 (BT.leaf [w15,w32,w45,w57,w67,w85]) (BT.node 1 (BT.leaf [w15,w20,w45,w57,w73,w85]) (BT.leaf [w13,w32,w45,w58,w67,w81]))))))) (BT.node 21 (BT.node 10 (BT.node 5 (BT.node 2 (BT.node 1 (BT.leaf [w13,w15,w20,w45,w62,w93]) (BT.leaf [w13,w15,w26,w32,w45,w57,w64,w81])) (BT.node 1 (BT.leaf [w13,w15,w20,w37,w45,w57,w64,w81]) (BT.node 1 (BT.leaf [w3,w13,w15,w20,w32,w57,w64,w81]) (BT.leaf [w13,w15,w20,w32,w45,w57,w64,w84])))) (BT.node 2 (BT.node 1 (BT.leaf [w10,w15,w20,w32,w48,w57,w64,w81]) (BT.leaf [w10,w15,w20,w32,w45,w57,w64,w85])) (BT.node 1 (BT.leaf [w10,w13,w15,w32,w45,w57,w67,w81]) (BT.node 1 (BT.leaf [w10,w13,w15,w20,w45,w57,w73,w81]) (BT.leaf [w10,w13,w15,w20,w32,w57,w77,w81]))))) (BT.node 5 (BT.node 2 (BT.node 1 (BT.leaf [w10,w13,w15,w20,w32,w45,w57,w93]) (BT.leaf [w13,w16,w25,w32,w45,w57,w64,w81])) (BT.node 1 (BT.leaf [w13,w15,w24,w36,w45,w57,w64,w81]) (BT.node 1 (BT.leaf [w13,w15,w24,w32,w45,w57,w64,w83]) (BT.leaf [w6,w15,w25,w32,w48,w57,w64,w81])))) (BT.node 3 (BT.node 1 (BT.leaf [w6,w15,w25,w32,w45,w57,w64,w85]) (BT.node 1 (BT.leaf [w6,w13,w17,w32,w45,w57,w67,w81]) (BT.leaf [w6,w13,w15,w25,w45,w62,w64,w81]))) (BT.node 1 (BT.leaf [w6,w13,w15,w25,w45,w57,w73,w81]) (BT.node 1 (BT.leaf [w6,w13,w15,w25,w32,w63,w64,w81]) (BT.leaf [w6,w13,w15,w25,w32,w57,w77,w81])))))) (BT.node 11 (BT.node 5 (BT.node 2 (BT.node 1 (BT.leaf [w6,w13,w15,w25,w32,w45,w64,w91]) (BT.leaf [w6,w13,w15,w25,w32,w45,w57,w93])) (BT.node 1 (BT.leaf [w13,w15,w20,w35,w45,w57,w64,w83]) (BT.node 1 (BT.leaf [w6,w15,w20,w36,w48,w57,w64,w81]) (BT.leaf [w6,w15,w20,w36,w45,w57,w64,w85])))) (BT.node 3 (BT.node 1 (BT.leaf [w6,w13,w15,w36,w45,w57,w67,w81]) (BT.node 1 (BT.leaf [w6,w13,w15,w20,w36,w57,w77,w81]) (BT.leaf [w6,w13,w15,w20,w36,w45,w57,w93]))) (BT.node 1 (BT.leaf [w6,w15,w20,w32,w48,w57,w64,w83]) (BT.node 1 (BT.leaf [w6,w13,w15,w32,w45,w57,w67,w83]) (BT.leaf [w6,w13,w15,w20,w45,w57,w73,w83]))))) (BT.node 5 (BT.node 2 (BT.node 1 (BT.leaf [w6,w13,w15,w20,w32,w57,w77,w83]) (BT.leaf [w6,w8,w15,w32,w48,w57,w67,w81])) (BT.node 1 (BT.leaf [w6,w8,w15,w20,w48,w57,w73,w81]) (BT.node 1 (BT.leaf [w6,w8,w15,w20,w32,w48,w57,w93]) (BT.leaf [w6,w8,w15,w32,w45,w57,w67,w85])))) (BT.node 3 (BT.node 1 (BT.leaf [w6,w8,w15,w20,w45,w57,w73,w85]) (BT.node 1 (BT.leaf [w6,w8,w15,w20,w32,w57,w77,w85]) (BT.leaf [w6,w8,w13,w32,w45,w58,w67,w81]))) (BT.node 1 (BT.leaf [w6,w8,w13,w15,w20,w62,w77,w81]) (BT.node 1 (BT.leaf [w6,w8,w13,w15,w20,w45,w62,w93]) (BT.leaf [w6,w8,w13,w15,w20,w32,w63,w93]))))))))))
def R2_reps : List (List ℕ) := btToList R2_bt
set_option maxRecDepth 100000 in
def WITS2 : List (ℕ × ℕ) := [(0,0),(0,1),(0,2),(0,3),(0,4),(0,0),(1,5),(0,6),(0,7),(0,8),(0,5),(0,1),(0,9),(0,10),(0,2),(1,6),(1,9),(0,6),(0,9),(0,11),(0,3),(1,7),(0,7),(0,11),(0,4),(1,8),(1,10),(0,8),(0,10),(2,12),(0,12),(0,13),(0,14),(2,15),(0,15),(0,15),(2,16),(0,16),(2,17),(0,17),(2,18),(0,18),(2,19),(0,19),(2,20),(0,20),(2,21),(0,21),(0,19),(0,22),(2,23),(2,24),(0,25),(0,26),(2,27),(0,28),(0,29),(0,30),(0,31),(0,32),(0,29),(2,33),(2,34),(0,35),(2,36),(0,37),(2,38),(0,39),(0,40),(0,41),(0,30),(2,33),(2,42),(0,43),(0,44),(0,45),(0,46),(2,47),(0,48),(0,49),(0,50),(0,18),(0,20),(0,23),(0,25),(0,35),(0,38),(0,43),(0,47),(0,51),(0,52),(0,53),(0,54),(0,55),(0,56),(0,57),(0,41),(0,58),(0,59),(0,60),(0,61),(0,62),(0,63),(0,64),(0,65),(0,66),(2,52),(0,34),(0,42),(2,67),(0,36),(2,53),(0,68),(0,69),(0,70),(2,39),(2,54),(0,39),(0,54),(2,71),(0,71),(2,48),(2,55),(0,48),(0,55),(0,21),(0,24),(0,26),(0,32),(2,31),(0,45),(2,49),(0,67),(2,68),(2,44),(0,50),(0,36),(0,72),(0,73),(0,74),(0,75),(2,76),(0,77),(2,78),(0,79),(0,80),(2,81),(0,82),(2,56),(0,40),(0,41),(0,71),(0,83),(2,69),(0,57),(2,84),(0,85),(0,75),(2,27),(2,70),(0,59),(2,84),(0,73),(0,86),(0,28),(0,85),(0,75),(0,86),(2,61),(0,61),(2,77),(0,77),(2,62),(0,78),(0,79),(2,63),(0,63),(2,64),(0,64),(2,80),(0,80),(2,65),(0,81),(2,87),(0,88),(0,89),(2,90),(0,90),(0,87),(0,90),(0,91),(2,88),(0,89),(2,92),(2,93),(0,94),(0,92),(0,93),(2,94),(0,95),(0,96),(0,97),(0,98),(0,99),(0,100),(0,101),(0,102),(0,103),(0,104),(2,105),(0,105),(0,106),(2,107),(2,108),(2,109),(2,110),(2,106),(0,110),(0,107),(0,108),(0,109),(2,111),(2,112),(0,113),(0,111),(0,112),(2,113),(2,114),(2,115),(0,116),(0,114),(0,115),(2,116),(2,117),(0,117),(0,118),(2,119),(0,119),(0,120),(0,121),(0,122),(2,123),(0,123),(2,124),(0,124),(2,125),(0,125),(0,126),(0,127),(0,128),(0,92),(0,119),(1,129),(1,130),(0,131),(1,132),(0,133),(0,134),(0,135),(0,136),(0,137),(0,138),(0,139),(0,140),(2,141),(0,142),(2,143),(2,144),(0,145),(0,146),(0,147),(0,148),(0,149),(0,150),(0,151),(0,152),(0,153),(0,154),(0,155),(0,156),(0,157),(0,158),(0,117),(1,159),(1,160),(2,127),(0,119),(0,161),(0,162),(2,163),(0,164),(0,165),(0,166),(0,167),(2,168),(0,94),(1,128),(1,169),(0,170),(2,171),(2,172),(2,146),(0,173),(0,174),(0,175),(0,176),(0,177),(0,178),(2,130),(2,161),(0,169),(0,130),(0,161),(2,169),(0,95),(0,120),(1,179),(0,180),(0,181),(0,182),(0,183),(2,184),(0,184),(0,173),(2,185),(2,186),(2,187),(2,188),(2,173),(0,188),(0,185),(0,186),(0,187),(2,189),(2,190),(0,191),(0,189),(0,190),(2,191),(0,118),(3,160),(1,160),(2,131),(0,131),(0,120),(0,192),(2,193),(0,193),(2,194),(0,194),(2,132),(0,132),(0,195),(0,97),(0,196),(2,197),(0,197),(2,198),(0,198),(2,199),(0,199),(1,200),(3,201),(1,201),(1,202),(2,133),(0,133),(0,180),(0,203),(0,204),(2,205),(0,205),(2,206),(0,206),(2,207),(0,207),(1,208),(0,208),(2,209),(0,209),(2,210),(0,210),(0,101),(3,134),(1,134),(2,134),(0,134),(0,211),(2,212),(0,212),(2,213),(0,213),(0,102),(0,122),(1,122),(3,135),(2,162),(1,170),(1,135),(0,162),(3,170),(1,181),(0,192),(1,196),(0,204),(2,135),(3,162),(0,170),(0,135),(1,162),(2,170),(0,181),(1,192),(0,196),(1,204),(0,214),(2,215),(2,216),(2,217),(2,218),(2,214),(0,218),(0,215),(0,216),(0,217),(0,211),(2,219),(2,220),(0,221),(0,219),(0,220),(2,221),(2,222),(0,222),(0,103),(3,136),(1,136),(1,182),(2,136),(0,136),(0,182),(0,211),(2,223),(0,223),(2,224),(0,224),(2,225),(0,225),(2,226),(0,226),(0,104),(3,137),(1,137),(1,183),(0,204),(2,137),(0,137),(0,183),(1,204),(2,227),(0,227),(2,228),(0,228),(2,229),(0,229),(0,105),(3,138),(1,139),(1,184),(2,138),(0,139),(0,184),(0,223),(0,230),(2,231),(2,232),(2,233),(2,234),(0,226),(0,106),(3,171),(1,140),(1,173),(2,171),(0,140),(0,173),(0,214),(2,235),(2,236),(0,237),(2,238),(0,239),(0,240),(0,107),(0,123),(1,123),(1,141),(0,163),(1,174),(1,185),(0,193),(1,197),(0,205),(0,141),(1,163),(0,174),(0,185),(1,193),(0,197),(1,205),(0,212),(0,215),(0,224),(0,227),(0,231),(0,237),(0,241),(0,242),(0,243),(0,244),(0,245),(0,246),(0,247),(0,108),(3,142),(1,172),(1,186),(2,142),(0,172),(0,186),(0,216),(2,242),(0,235),(0,247),(2,248),(0,238),(2,249),(0,109),(1,143),(1,187),(0,143),(0,187),(0,217),(2,243),(0,250),(0,251),(0,252),(2,253),(0,254),(0,255),(0,110),(1,144),(1,146),(1,188),(0,144),(0,146),(0,188),(0,218),(0,236),(0,247),(0,256),(0,257),(0,111),(0,124),(1,124),(3,147),(2,164),(1,176),(1,150),(0,165),(3,175),(0,206),(2,147),(3,164),(0,176),(0,150),(1,165),(2,175),(1,206),(0,219),(0,225),(0,228),(0,233),(0,248),(0,256),(0,238),(2,258),(2,259),(0,260),(0,112),(3,148),(1,151),(1,198),(2,148),(0,151),(0,198),(0,220),(0,261),(2,262),(0,113),(3,152),(1,149),(2,152),(0,149),(0,221),(2,250),(0,244),(2,263),(0,264),(0,114),(0,125),(1,125),(3,153),(2,166),(1,178),(1,156),(0,167),(3,177),(1,189),(0,194),(1,199),(0,207),(2,153),(3,166),(0,178),(0,156),(1,167),(2,177),(0,189),(1,194),(0,199),(1,207),(0,213),(0,234),(0,226),(0,240),(0,249),(2,239),(0,257),(0,258),(0,262),(0,264),(0,115),(3,154),(1,157),(1,190),(0,207),(2,154),(0,157),(0,190),(1,207),(0,229),(0,259),(0,265),(0,116),(3,158),(1,155),(1,191),(2,158),(0,155),(0,191),(2,251),(0,246),(2,263),(0,260),(0,266),(0,267),(0,268),(0,266),(0,269),(0,267),(0,269),(0,268),(0,270),(0,271),(2,272),(0,273),(0,274),(0,270),(1,275),(2,276),(0,277),(0,278),(0,275),(0,271),(2,279),(0,280),(0,272),(1,276),(1,279),(0,276),(0,279),(0,281),(0,282),(0,273),(1,277),(1,280),(0,277),(0,280),(2,281),(0,274),(1,278),(0,278),(2,282),(0,283),(0,284),(0,285),(0,283),(1,286),(0,287),(0,286),(0,284),(0,288),(0,285),(1,287),(1,288),(0,287),(0,288),(0,289),(0,290),(0,291),(0,292),(0,293),(0,294),(0,289),(1,295),(1,296),(0,297),(0,298),(0,299),(0,295),(0,290),(1,300),(0,301),(0,302),(0,296),(0,300),(0,291),(0,303),(0,304),(0,292),(1,297),(1,303),(0,297),(0,303),(0,293),(1,298),(1,301),(1,304),(0,298),(0,301),(0,304),(0,294),(1,299),(1,302),(0,299),(0,302),(2,305),(0,305),(0,305),(0,306),(0,307),(2,308),(2,309),(2,310),(0,311),(0,312),(0,313),(0,314),(2,315),(0,316),(0,317),(0,318),(2,318),(0,319),(2,320),(2,321),(2,322),(2,323),(2,319),(0,320),(0,321),(0,322),(0,323),(2,324),(2,325),(0,326),(0,324),(0,325),(2,326),(0,327),(2,327),(0,316),(2,328),(2,316),(0,328),(2,329),(0,329),(0,330),(2,331),(0,331),(0,332),(2,307),(0,307),(2,333),(0,333),(2,334),(0,334),(2,311),(0,311),(2,335),(0,335),(2,336),(0,336),(2,337),(0,337),(0,318),(0,338),(0,339),(0,340),(0,341),(0,342),(0,343),(0,319),(0,338),(2,344),(2,345),(0,346),(2,347),(0,348),(0,349),(0,320),(0,350),(2,351),(0,352),(0,353),(0,354),(0,355),(0,356),(0,308),(0,312),(0,321),(0,333),(0,335),(0,346),(0,351),(0,357),(0,358),(0,359),(0,360),(0,361),(0,362),(0,363),(0,354),(0,364),(0,365),(0,366),(0,367),(0,368),(0,369),(0,370),(0,371),(0,372),(0,373),(0,374),(0,375),(0,376),(0,322),(2,358),(0,344),(0,377),(2,378),(0,347),(2,379),(0,380),(0,323),(2,359),(0,381),(0,382),(0,383),(0,384),(0,339),(2,345),(2,377),(0,360),(2,385),(0,386),(2,380),(2,361),(0,387),(0,388),(0,389),(0,390),(0,391),(0,370),(0,309),(0,313),(0,324),(0,334),(0,336),(0,341),(2,340),(0,378),(2,381),(0,386),(2,388),(0,347),(0,392),(0,385),(0,389),(0,393),(2,394),(2,395),(0,396),(2,397),(0,398),(0,399),(0,400),(2,401),(0,402),(2,403),(0,404),(0,405),(0,325),(2,362),(0,352),(0,354),(0,406),(0,407),(2,408),(0,409),(0,326),(2,382),(0,363),(0,410),(2,411),(0,393),(0,412),(2,353),(2,365),(0,353),(0,365),(2,407),(0,407),(2,409),(0,409),(2,366),(2,390),(0,366),(0,390),(2,413),(2,399),(0,413),(0,399),(0,314),(0,327),(0,410),(0,393),(0,414),(0,415),(0,310),(0,317),(0,311),(0,416),(0,343),(2,342),(0,349),(2,355),(0,379),(2,383),(2,348),(0,356),(0,380),(0,417),(0,395),(0,408),(0,412),(0,409),(0,418),(0,415),(2,419),(0,420),(2,421),(0,422),(0,423),(2,424),(0,425),(2,315),(0,316),(2,384),(0,367),(2,411),(0,396),(0,414),(0,415),(0,337),(2,368),(0,391),(0,370),(0,397),(0,413),(0,399),(0,426),(2,371),(0,371),(2,400),(0,400),(2,420),(0,420),(0,329),(2,372),(0,401),(0,402),(0,421),(0,422),(0,330),(2,373),(0,373),(2,423),(0,423),(0,331),(2,374),(0,403),(0,424),(2,376),(0,376),(2,405),(0,405),(2,427),(0,427),(2,428),(0,428),(0,427),(0,429),(0,428),(2,430),(0,430),(0,431),(2,432),(0,432),(2,433),(0,433),(0,431),(2,434),(0,434),(0,432),(1,434),(0,434),(2,435),(0,433),(0,435),(0,436),(0,437),(2,438),(0,439),(0,440),(0,441),(2,437),(0,442),(2,443),(0,439),(2,444),(0,445),(2,446),(0,447),(2,448),(0,449),(0,450),(2,451),(0,451),(2,452),(0,452),(2,453),(0,453),(0,454),(2,455),(0,455),(0,456),(0,457),(0,458),(0,459),(0,456),(2,460),(2,461),(0,462),(0,463),(0,464),(0,465),(2,466),(0,467),(0,468),(0,469),(0,470),(0,438),(0,443),(0,445),(0,439),(0,452),(0,453),(0,462),(0,466),(0,471),(0,472),(0,473),(2,474),(0,475),(0,476),(0,477),(0,478),(0,479),(0,480),(0,481),(0,482),(0,483),(0,484),(0,485),(0,486),(0,487),(0,488),(0,489),(0,490),(2,472),(0,460),(0,491),(2,492),(0,493),(2,473),(2,474),(0,494),(0,495),(0,496),(0,497),(0,498),(0,474),(0,499),(0,500),(0,457),(2,461),(2,491),(0,475),(2,493),(2,476),(0,501),(0,502),(0,503),(0,484),(2,446),(2,494),(0,477),(0,504),(2,505),(0,506),(2,467),(2,479),(0,467),(0,479),(0,454),(2,480),(2,502),(0,480),(0,502),(2,507),(0,507),(0,447),(0,504),(0,508),(0,509),(2,440),(0,441),(0,444),(0,449),(0,510),(0,459),(2,458),(0,464),(2,469),(0,492),(2,495),(2,499),(2,463),(0,470),(0,500),(0,493),(0,511),(0,506),(0,512),(0,509),(2,513),(0,514),(2,515),(0,516),(0,517),(2,518),(0,519),(2,448),(2,496),(0,499),(0,481),(2,505),(0,508),(0,509),(0,455),(2,482),(0,503),(0,484),(0,507),(0,520),(2,485),(0,485),(2,514),(0,514),(0,521),(2,486),(0,515),(0,516),(2,487),(0,487),(2,517),(0,517),(2,488),(0,518),(0,522),(2,490),(0,490),(2,523),(0,524),(0,525),(2,526),(0,526),(0,523),(0,526),(0,527),(2,524),(0,525),(0,528),(0,529),(0,530),(0,528),(0,531),(0,529),(1,531),(0,531),(0,530),(0,532),(0,533),(0,534),(0,535),(0,532),(0,536),(0,537),(0,538),(0,539),(0,540),(0,541),(0,542),(0,543),(0,533),(0,538),(0,536),(0,544),(0,545),(0,546),(0,547),(0,548),(0,549),(0,550),(0,551),(0,552),(0,553),(0,554),(0,555),(0,556),(0,557),(0,558),(0,551),(0,559),(0,560),(0,561),(0,562),(0,563),(0,564),(0,565),(0,566),(0,552),(0,559),(2,567),(0,568),(0,569),(0,553),(0,560),(2,567),(0,570),(0,571),(0,572),(0,573),(2,574),(0,555),(0,575),(0,576),(0,577),(0,578),(0,563),(0,579),(0,580),(0,581),(0,582),(0,583),(0,584),(0,585),(0,586),(0,556),(0,575),(0,587),(0,588),(0,589),(0,534),(0,539),(0,541),(0,536),(0,547),(0,561),(0,564),(0,568),(0,570),(0,571),(0,590),(0,591),(0,592),(0,593),(0,594),(0,595),(0,596),(0,597),(0,598),(0,599),(0,600),(0,601),(0,602),(0,576),(0,587),(0,603),(0,604),(0,605),(0,606),(0,607),(0,557),(0,577),(0,588),(0,603),(0,604),(0,572),(0,608),(0,609),(0,610),(0,596),(0,544),(0,605),(0,611),(0,612),(0,565),(0,579),(0,591),(0,548),(0,573),(0,592),(0,608),(0,613),(0,614),(0,542),(0,545),(0,606),(0,611),(0,615),(0,549),(2,574),(0,594),(0,609),(0,613),(0,616),(0,535),(0,537),(0,540),(0,543),(0,617),(0,554),(0,558),(0,562),(0,566),(0,569),(0,578),(0,580),(0,586),(0,589),(0,604),(0,618),(0,619),(0,620),(0,621),(0,622),(0,623),(0,624),(0,625),(0,626),(0,546),(0,607),(0,612),(0,615),(0,550),(0,610),(0,596),(0,614),(0,616),(0,597),(0,621),(2,598),(2,622),(0,627),(0,623),(0,599),(0,624),(0,600),(0,628),(0,625),(0,602),(0,629),(0,630),(0,631),(0,632),(0,629),(0,632),(0,630),(0,631),(2,633),(0,633),(2,634),(0,634),(0,633),(0,635),(0,634),(2,636),(0,636),(2,637),(0,637),(0,638),(0,639),(0,640),(0,641),(0,642),(2,643),(0,643),(2,644),(0,644),(2,645),(0,645),(2,646),(0,646),(0,647),(0,637),(1,648),(1,649),(0,650),(0,651),(2,652),(0,653),(0,654),(0,655),(0,656),(0,657),(0,658),(2,648),(0,648),(0,638),(1,659),(0,660),(0,661),(2,662),(0,662),(2,663),(0,663),(2,664),(0,664),(2,649),(0,649),(0,659),(0,640),(0,665),(2,666),(0,666),(2,667),(0,667),(2,668),(0,668),(0,641),(3,650),(1,650),(1,660),(1,665),(2,650),(0,650),(0,660),(0,665),(2,669),(0,669),(2,670),(0,670),(2,671),(0,671),(0,642),(3,651),(1,651),(1,661),(2,651),(0,651),(0,661),(2,672),(0,672),(2,673),(0,673),(2,674),(0,674),(0,643),(1,652),(1,662),(1,666),(0,652),(0,662),(0,666),(0,669),(0,672),(0,675),(0,644),(3,653),(1,654),(1,667),(2,653),(0,654),(0,667),(0,670),(0,673),(2,676),(2,677),(0,645),(3,655),(1,656),(1,663),(1,668),(2,655),(0,656),(0,663),(0,668),(0,674),(0,676),(2,678),(0,646),(3,657),(1,658),(1,664),(2,657),(0,658),(0,664),(0,671),(0,677),(0,678)]
set_option maxRecDepth 100000 in lemma ng1 : R1_reps.all (fun ws => !(ws == [M60])) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def hBnd2_w : {_u : Unit // (expand 7 R1_reps).all (fun c => c.all (fun x => Nat.ble x M2)) = true} := ⟨hCov1_w.1, by decide +kernel⟩
lemma hBnd2 : (expand 7 R1_reps).all (fun c => c.all (fun x => Nat.ble x M2)) = true := hBnd2_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def hCov2_w : {_u : Unit // covWits AUTS R2_bt (expand 7 R1_reps) WITS2 = true} := ⟨hBnd2_w.1, by decide +kernel⟩
lemma hCov2 : covWits AUTS R2_bt (expand 7 R1_reps) WITS2 = true := hCov2_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p0_w : {_u : Unit // ((R2_reps.drop 0).take 96).all (fun c => !nopt 7 c) = true} := ⟨hCov2_w.1, by decide +kernel⟩
lemma p0 : ((R2_reps.drop 0).take 96).all (fun c => !nopt 7 c) = true := p0_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p1_w : {_u : Unit // ((R2_reps.drop 96).take 6).all (fun c => !nopt 7 c) = true} := ⟨p0_w.1, by decide +kernel⟩
lemma p1 : ((R2_reps.drop 96).take 6).all (fun c => !nopt 7 c) = true := p1_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p2_w : {_u : Unit // ((R2_reps.drop 102).take 5).all (fun c => !nopt 7 c) = true} := ⟨p1_w.1, by decide +kernel⟩
lemma p2 : ((R2_reps.drop 102).take 5).all (fun c => !nopt 7 c) = true := p2_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p3_w : {_u : Unit // ((R2_reps.drop 107).take 9).all (fun c => !nopt 7 c) = true} := ⟨p2_w.1, by decide +kernel⟩
lemma p3 : ((R2_reps.drop 107).take 9).all (fun c => !nopt 7 c) = true := p3_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p4_w : {_u : Unit // ((R2_reps.drop 116).take 19).all (fun c => !nopt 7 c) = true} := ⟨p3_w.1, by decide +kernel⟩
lemma p4 : ((R2_reps.drop 116).take 19).all (fun c => !nopt 7 c) = true := p4_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p5_w : {_u : Unit // ((R2_reps.drop 135).take 11).all (fun c => !nopt 7 c) = true} := ⟨p4_w.1, by decide +kernel⟩
lemma p5 : ((R2_reps.drop 135).take 11).all (fun c => !nopt 7 c) = true := p5_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p6_w : {_u : Unit // ((R2_reps.drop 146).take 20).all (fun c => !nopt 7 c) = true} := ⟨p5_w.1, by decide +kernel⟩
lemma p6 : ((R2_reps.drop 146).take 20).all (fun c => !nopt 7 c) = true := p6_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p7_w : {_u : Unit // ((R2_reps.drop 166).take 18).all (fun c => !nopt 7 c) = true} := ⟨p6_w.1, by decide +kernel⟩
lemma p7 : ((R2_reps.drop 166).take 18).all (fun c => !nopt 7 c) = true := p7_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p8_w : {_u : Unit // ((R2_reps.drop 184).take 23).all (fun c => !nopt 7 c) = true} := ⟨p7_w.1, by decide +kernel⟩
lemma p8 : ((R2_reps.drop 184).take 23).all (fun c => !nopt 7 c) = true := p8_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p9_w : {_u : Unit // ((R2_reps.drop 207).take 10).all (fun c => !nopt 7 c) = true} := ⟨p8_w.1, by decide +kernel⟩
lemma p9 : ((R2_reps.drop 207).take 10).all (fun c => !nopt 7 c) = true := p9_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p10_w : {_u : Unit // ((R2_reps.drop 217).take 11).all (fun c => !nopt 7 c) = true} := ⟨p9_w.1, by decide +kernel⟩
lemma p10 : ((R2_reps.drop 217).take 11).all (fun c => !nopt 7 c) = true := p10_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p11_w : {_u : Unit // ((R2_reps.drop 228).take 13).all (fun c => !nopt 7 c) = true} := ⟨p10_w.1, by decide +kernel⟩
lemma p11 : ((R2_reps.drop 228).take 13).all (fun c => !nopt 7 c) = true := p11_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p12_w : {_u : Unit // ((R2_reps.drop 241).take 15).all (fun c => !nopt 7 c) = true} := ⟨p11_w.1, by decide +kernel⟩
lemma p12 : ((R2_reps.drop 241).take 15).all (fun c => !nopt 7 c) = true := p12_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p13_w : {_u : Unit // ((R2_reps.drop 256).take 98).all (fun c => !nopt 7 c) = true} := ⟨p12_w.1, by decide +kernel⟩
lemma p13 : ((R2_reps.drop 256).take 98).all (fun c => !nopt 7 c) = true := p13_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p14_w : {_u : Unit // ((R2_reps.drop 354).take 286).all (fun c => !nopt 7 c) = true} := ⟨p13_w.1, by decide +kernel⟩
lemma p14 : ((R2_reps.drop 354).take 286).all (fun c => !nopt 7 c) = true := p14_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p15_w : {_u : Unit // (R2_reps.drop 640).all (fun c => !nopt 7 c) = true} := ⟨p14_w.1, by decide +kernel⟩
lemma p15 : (R2_reps.drop 640).all (fun c => !nopt 7 c) = true := p15_w.2
lemma tail_15 : (R2_reps.drop 640).all (fun c => !nopt 7 c) = true := p15
lemma tail_14 : (R2_reps.drop 354).all (fun c => !nopt 7 c) = true := all_next R2_reps (fun c => !nopt 7 c) 354 286 p14 tail_15
lemma tail_13 : (R2_reps.drop 256).all (fun c => !nopt 7 c) = true := all_next R2_reps (fun c => !nopt 7 c) 256 98 p13 tail_14
lemma tail_12 : (R2_reps.drop 241).all (fun c => !nopt 7 c) = true := all_next R2_reps (fun c => !nopt 7 c) 241 15 p12 tail_13
lemma tail_11 : (R2_reps.drop 228).all (fun c => !nopt 7 c) = true := all_next R2_reps (fun c => !nopt 7 c) 228 13 p11 tail_12
lemma tail_10 : (R2_reps.drop 217).all (fun c => !nopt 7 c) = true := all_next R2_reps (fun c => !nopt 7 c) 217 11 p10 tail_11
lemma tail_9 : (R2_reps.drop 207).all (fun c => !nopt 7 c) = true := all_next R2_reps (fun c => !nopt 7 c) 207 10 p9 tail_10
lemma tail_8 : (R2_reps.drop 184).all (fun c => !nopt 7 c) = true := all_next R2_reps (fun c => !nopt 7 c) 184 23 p8 tail_9
lemma tail_7 : (R2_reps.drop 166).all (fun c => !nopt 7 c) = true := all_next R2_reps (fun c => !nopt 7 c) 166 18 p7 tail_8
lemma tail_6 : (R2_reps.drop 146).all (fun c => !nopt 7 c) = true := all_next R2_reps (fun c => !nopt 7 c) 146 20 p6 tail_7
lemma tail_5 : (R2_reps.drop 135).all (fun c => !nopt 7 c) = true := all_next R2_reps (fun c => !nopt 7 c) 135 11 p5 tail_6
lemma tail_4 : (R2_reps.drop 116).all (fun c => !nopt 7 c) = true := all_next R2_reps (fun c => !nopt 7 c) 116 19 p4 tail_5
lemma tail_3 : (R2_reps.drop 107).all (fun c => !nopt 7 c) = true := all_next R2_reps (fun c => !nopt 7 c) 107 9 p3 tail_4
lemma tail_2 : (R2_reps.drop 102).all (fun c => !nopt 7 c) = true := all_next R2_reps (fun c => !nopt 7 c) 102 5 p2 tail_3
lemma tail_1 : (R2_reps.drop 96).all (fun c => !nopt 7 c) = true := all_next R2_reps (fun c => !nopt 7 c) 96 6 p1 tail_2
lemma leaf_ok : R2_reps.all (fun c => !nopt 7 c) = true := all_first R2_reps (fun c => !nopt 7 c) 96 (by simpa using p0) tail_1
lemma r2_no_live : ∀ r ∈ btToList R2_bt, r.Nodup → ¬ live bopP uopP M60 7 r.toFinset := by
  intro r hr hnd hlive; have h1 := nopt_complete 7 r hnd hlive
  have h2 := List.all_eq_true.mp leaf_ok r hr; rw [h1] at h2; exact Bool.noConfusion h2
lemma r1_no_live : ∀ r ∈ btToList R1_bt, r.Nodup → ¬ live bopP uopP M60 8 r.toFinset :=
  aut_step_no_live (k := 6) ng1 hAUTS hBnd2 hCov2 r2_no_live
lemma roots_no_live : ∀ l ∈ ROOTS, l.Nodup → ¬ live bopP uopP M60 9 l.toFinset :=
  aut_step_no_live (k := 7) ng0 hAUTS hBnd1 hCov1 r1_no_live

theorem refute_core (C : Circuit) (hF : ∀ g ∈ C.gates, okGateN g) (hs : C.size ≤ 9)
    (hrep : PEqualNP.Represents.Represents (fun u v : Fin 5 => (8657985 : ℕ).testBit (5 * u.val + v.val)) C) : False := by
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
end PEqualNP.Outside.L_meta_115619

theorem PEqualNP.Outside.L_meta_115619 : (¬ (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 9 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 8657985 (5 * i.val + j.val)) C)) := by
  rintro ⟨C, hC, _, hs, hrep⟩
  exact PEqualNP.Outside.L_meta_115619.refute_core C (fun g hg => ⟨(hC g hg).1, (hC g hg).2, by simp [PEqualNP.Outside.L_meta_115619.NT]⟩) hs hrep
