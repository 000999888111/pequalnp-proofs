import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_65163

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
def M2 : ℕ := 1329227995784915872903807060280344575
def NGOAL : ℕ := 1329227995784915871750885555673497600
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

def rows2P : List (Fin 5 × Fin 5) := [(0,0),(0,0),(0,0),(1,4),(2,4),(3,4),(4,4),(0,1),(0,2),(0,3),(3,0),(3,0),(4,0),(4,0),(0,1),(0,1),(0,2),(0,2),(0,3),(0,3),(0,1),(0,1),(0,2),(0,2),(0,3),(0,3),(1,4),(2,4),(1,4),(1,4),(1,4),(2,4),(2,4),(2,4),(3,0),(3,0),(3,0),(4,0),(4,0),(4,0),(3,4),(3,4),(3,4),(4,4),(4,4),(4,4),(1,4),(2,4),(3,0),(4,0),(3,4),(3,4),(4,4),(4,4),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,4),(1,0),(2,0),(0,4),(0,4),(0,4),(0,4),(0,4),(0,4),(0,4),(1,0),(2,0),(1,0),(2,0),(1,1),(2,1),(1,2),(2,2),(1,3),(2,3),(3,1),(4,1),(3,2),(4,2),(3,3),(4,3),(1,0),(2,0),(1,1),(1,2),(1,3),(2,1),(2,2),(2,3),(3,1),(3,2),(3,3),(4,1),(4,2),(4,3),(3,1),(3,2),(3,3),(4,1),(4,2),(4,3),(2,0),(1,0),(0,4),(0,4),(1,0),(2,0),(1,0),(2,0),(1,1),(1,2),(1,3),(2,1),(2,2),(2,3)]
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

def INP2P : List ℕ := [0x71c0150000000d071c00000c20,0x38e002a0000003238e000003040,0x30000000003f903cff03fc000078,0x30000000003f9fc0000003ffc387,0x3cc0000c003c06fc300fc00003c07,0x1d4800074055402000400074000008,0x24009249030c00000000000030c080,0x480124920c30000000000000c30100,0x9002492430c00000000000030c0200,0xe284003880aa804000800388000010]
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
lemma hGOAL_eq : enc (rows2P.map (fun p => (18399759 : ℕ).testBit (5 * p.1.val + p.2.val))) = M60 := by decide +kernel

def w0 : ℕ := 0x30c080
def w1 : ℕ := 0xf3c180
def w2 : ℕ := 0x400074000008
def w3 : ℕ := 0xc003fc000018
def w4 : ℕ := 0x71c0150000000d071c00000c20
def w5 : ℕ := 0x38e002a0000003238e000003040
def w6 : ℕ := 0x38e002a0000003238e00030f0c0
def w7 : ℕ := 0x38e002a0000003278e074003048
def w8 : ℕ := 0x3ffc03f0000003f3ffc00003c60
def w9 : ℕ := 0x30000000003f903cff03fc000078
def w10 : ℕ := 0x30000000003f9fc0000003ffc387
def w11 : ℕ := 0x30000000003f9ffcff03ffffc3ff
def w12 : ℕ := 0x3cc0000c003c06fc300fc00003c07
def w13 : ℕ := 0x3cc0000c003c06fc300fc0030fc87
def w14 : ℕ := 0x3cc0000c003c06fc340fc74003c0f
def w15 : ℕ := 0x1d4800074055402000400074000008
def w16 : ℕ := 0x1d4800074055402000c003fc000018
def w17 : ℕ := 0x1d4871c7555540200d471c74000c28
def w18 : ℕ := 0x1d4b8e076a5540203278e074003048
def w19 : ℕ := 0x1fcc0007c057c06fc340fc74003c0f
def w20 : ℕ := 0x24009249030c00000000000030c080
def w21 : ℕ := 0x2400f3c9170c00000d071c0030cca0
def w22 : ℕ := 0x24039e492b0c00003238e00030f0c0
def w23 : ℕ := 0x2403ffc93f0c00003f3ffc0030fce0
def w24 : ℕ := 0x27cc9249c30fc06fc300fc0030fc87
def w25 : ℕ := 0x3d48924f435d40200040007430c088
def w26 : ℕ := 0x480124920c30000000000000c30100
def w27 : ℕ := 0x480124920c30000000000003cf0300
def w28 : ℕ := 0x480175d21d3000000d071c00c30d20
def w29 : ℕ := 0x4803ae922e3000003238e000c33140
def w30 : ℕ := 0x4bcd2492cc33c06fc300fc00c33d07
def w31 : ℕ := 0x5d4924974c75402000400074c30108
def w32 : ℕ := 0x6c01b6db0f3c000000000000f3c180
def w33 : ℕ := 0x9002492430c00000000000030c0200
def w34 : ℕ := 0x9002492430c000000080038b0c0210
def w35 : ℕ := 0x900279e435c000000d071c030c0e20
def w36 : ℕ := 0x9003cf243ac000003238e0030c3240
def w37 : ℕ := 0x9003ffe43fc000003f3ffc030c3e60
def w38 : ℕ := 0x93ce4924f0c3c06fc300fc030c3e07
def w39 : ℕ := 0x9d4a492770d54020004000770c0208
def w40 : ℕ := 0xb402db6d33cc0000000000033cc280
def w41 : ℕ := 0xb403df6d3bcc00003238e0033cf2c0
def w42 : ℕ := 0xd8036db63cf0000000000003cf0300
def w43 : ℕ := 0xd8037df63df000000d071c03cf0f20
def w44 : ℕ := 0xd803efb63ef000003238e003cf3340
def w45 : ℕ := 0xdbcf6db6fcf3c06fc300fc03cf3f07
def w46 : ℕ := 0xdd4b6db77cf5402000400077cf0308
def w47 : ℕ := 0xe284003880aa804000800388000010
def w48 : ℕ := 0xe284003880aa80400080038b0c0210
def w49 : ℕ := 0xe28471f895aa80400d871f88000c30
def w50 : ℕ := 0xe2878e38aaaa804032b8e388003050
def w51 : ℕ := 0xe287fff8bfaa80403fbfff88003c70
def w52 : ℕ := 0xe3cc0038c0abc06fc380ff88003c17
def w53 : ℕ := 0xe684927983ae80400080038830c090
def w54 : ℕ := 0xea8524ba8cba804000800388c30110
def w55 : ℕ := 0xf286493cb0ea80400080038b0c0210
def w56 : ℕ := 0xf28679fcb5ea80400d871f8b0c0e30
def w57 : ℕ := 0xf287cf3cbaea804032b8e38b0c3250
def w58 : ℕ := 0xf3ce493cf0ebc06fc380ff8b0c3e17
def w59 : ℕ := 0xf686db7db3ee80400080038b3cc290
def w60 : ℕ := 0xfa876dbebcfa80400080038bcf0310
def w61 : ℕ := 0xfc03ffff3ffc000000000003ffc380
def w62 : ℕ := 0xffcc003fc0ffc06000c003fc000018
def w63 : ℕ := 0xffcc003fc0ffc06fc3c0fffc003c1f
def w64 : ℕ := 0xffcc71ffd5ffc0600dc71ffc000c38
def w65 : ℕ := 0xffcc927fc3ffc06000c003fc30c098
def w66 : ℕ := 0xffce493ff0ffc06000c003ff0c0218
def AUTS : List (List ℕ × List ℕ) := [([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59],[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59]),([0,1,2,3,4,6,5,7,8,9,12,13,10,11,14,15,16,17,18,19,21,20,23,22,25,24,26,27,28,29,30,31,32,33,37,38,39,34,35,36,43,44,45,40,41,42,46,47,49,48,52,53,50,51,54,55,56,57,58,59],[0,1,2,3,4,6,5,7,8,9,12,13,10,11,14,15,16,17,18,19,21,20,23,22,25,24,26,27,28,29,30,31,32,33,37,38,39,34,35,36,43,44,45,40,41,42,46,47,49,48,52,53,50,51,54,55,56,57,58,59]),([0,2,1,4,3,5,6,7,8,9,11,10,13,12,15,14,17,16,19,18,20,21,22,23,24,25,27,26,31,32,33,28,29,30,34,35,36,37,38,39,40,41,42,43,44,45,47,46,48,49,51,50,53,52,57,58,59,54,55,56],[0,2,1,4,3,5,6,7,8,9,11,10,13,12,15,14,17,16,19,18,20,21,22,23,24,25,27,26,31,32,33,28,29,30,34,35,36,37,38,39,40,41,42,43,44,45,47,46,48,49,51,50,53,52,57,58,59,54,55,56]),([0,1,2,3,4,6,5,8,9,7,12,13,10,11,16,17,18,19,14,15,23,22,25,24,21,20,26,27,29,30,28,32,33,31,38,39,37,35,36,34,44,45,43,41,42,40,46,47,49,48,52,53,50,51,55,56,54,58,59,57],[0,1,2,3,4,6,5,9,7,8,12,13,10,11,18,19,14,15,16,17,25,24,21,20,23,22,26,27,30,28,29,33,31,32,39,37,38,36,34,35,45,43,44,42,40,41,46,47,49,48,52,53,50,51,56,54,55,59,57,58]),([0,1,2,3,4,5,6,8,9,7,10,11,12,13,16,17,18,19,14,15,22,23,24,25,20,21,26,27,29,30,28,32,33,31,35,36,34,38,39,37,41,42,40,44,45,43,46,47,48,49,50,51,52,53,55,56,54,58,59,57],[0,1,2,3,4,5,6,9,7,8,10,11,12,13,18,19,14,15,16,17,24,25,20,21,22,23,26,27,30,28,29,33,31,32,36,34,35,39,37,38,42,40,41,45,43,44,46,47,48,49,50,51,52,53,56,54,55,59,57,58]),([0,1,2,3,4,6,5,7,9,8,12,13,10,11,14,15,18,19,16,17,21,20,25,24,23,22,26,27,28,30,29,31,33,32,37,39,38,34,36,35,43,45,44,40,42,41,46,47,49,48,52,53,50,51,54,56,55,57,59,58],[0,1,2,3,4,6,5,7,9,8,12,13,10,11,14,15,18,19,16,17,21,20,25,24,23,22,26,27,28,30,29,31,33,32,37,39,38,34,36,35,43,45,44,40,42,41,46,47,49,48,52,53,50,51,54,56,55,57,59,58]),([0,1,2,3,4,5,6,7,9,8,10,11,12,13,14,15,18,19,16,17,20,21,24,25,22,23,26,27,28,30,29,31,33,32,34,36,35,37,39,38,40,42,41,43,45,44,46,47,48,49,50,51,52,53,54,56,55,57,59,58],[0,1,2,3,4,5,6,7,9,8,10,11,12,13,14,15,18,19,16,17,20,21,24,25,22,23,26,27,28,30,29,31,33,32,34,36,35,37,39,38,40,42,41,43,45,44,46,47,48,49,50,51,52,53,54,56,55,57,59,58]),([0,1,2,3,4,6,5,8,7,9,12,13,10,11,16,17,14,15,18,19,23,22,21,20,25,24,26,27,29,28,30,32,31,33,38,37,39,35,34,36,44,43,45,41,40,42,46,47,49,48,52,53,50,51,55,54,56,58,57,59],[0,1,2,3,4,6,5,8,7,9,12,13,10,11,16,17,14,15,18,19,23,22,21,20,25,24,26,27,29,28,30,32,31,33,38,37,39,35,34,36,44,43,45,41,40,42,46,47,49,48,52,53,50,51,55,54,56,58,57,59]),([0,1,2,3,4,6,5,9,7,8,12,13,10,11,18,19,14,15,16,17,25,24,21,20,23,22,26,27,30,28,29,33,31,32,39,37,38,36,34,35,45,43,44,42,40,41,46,47,49,48,52,53,50,51,56,54,55,59,57,58],[0,1,2,3,4,6,5,8,9,7,12,13,10,11,16,17,18,19,14,15,23,22,25,24,21,20,26,27,29,30,28,32,33,31,38,39,37,35,36,34,44,45,43,41,42,40,46,47,49,48,52,53,50,51,55,56,54,58,59,57]),([0,2,1,4,3,6,5,7,8,9,13,12,11,10,15,14,17,16,19,18,21,20,23,22,25,24,27,26,31,32,33,28,29,30,37,38,39,34,35,36,43,44,45,40,41,42,47,46,49,48,53,52,51,50,57,58,59,54,55,56],[0,2,1,4,3,6,5,7,8,9,13,12,11,10,15,14,17,16,19,18,21,20,23,22,25,24,27,26,31,32,33,28,29,30,37,38,39,34,35,36,43,44,45,40,41,42,47,46,49,48,53,52,51,50,57,58,59,54,55,56]),([0,1,2,3,4,5,6,8,7,9,10,11,12,13,16,17,14,15,18,19,22,23,20,21,24,25,26,27,29,28,30,32,31,33,35,34,36,38,37,39,41,40,42,44,43,45,46,47,48,49,50,51,52,53,55,54,56,58,57,59],[0,1,2,3,4,5,6,8,7,9,10,11,12,13,16,17,14,15,18,19,22,23,20,21,24,25,26,27,29,28,30,32,31,33,35,34,36,38,37,39,41,40,42,44,43,45,46,47,48,49,50,51,52,53,55,54,56,58,57,59]),([0,1,2,3,4,5,6,9,7,8,10,11,12,13,18,19,14,15,16,17,24,25,20,21,22,23,26,27,30,28,29,33,31,32,36,34,35,39,37,38,42,40,41,45,43,44,46,47,48,49,50,51,52,53,56,54,55,59,57,58],[0,1,2,3,4,5,6,8,9,7,10,11,12,13,16,17,18,19,14,15,22,23,24,25,20,21,26,27,29,30,28,32,33,31,35,36,34,38,39,37,41,42,40,44,45,43,46,47,48,49,50,51,52,53,55,56,54,58,59,57]),([0,2,1,4,3,5,6,8,9,7,11,10,13,12,17,16,19,18,15,14,22,23,24,25,20,21,27,26,32,33,31,29,30,28,35,36,34,38,39,37,41,42,40,44,45,43,47,46,48,49,51,50,53,52,58,59,57,55,56,54],[0,2,1,4,3,5,6,9,7,8,11,10,13,12,19,18,15,14,17,16,24,25,20,21,22,23,27,26,33,31,32,30,28,29,36,34,35,39,37,38,42,40,41,45,43,44,47,46,48,49,51,50,53,52,59,57,58,56,54,55]),([0,2,1,4,3,5,6,7,9,8,11,10,13,12,15,14,19,18,17,16,20,21,24,25,22,23,27,26,31,33,32,28,30,29,34,36,35,37,39,38,40,42,41,43,45,44,47,46,48,49,51,50,53,52,57,59,58,54,56,55],[0,2,1,4,3,5,6,7,9,8,11,10,13,12,15,14,19,18,17,16,20,21,24,25,22,23,27,26,31,33,32,28,30,29,34,36,35,37,39,38,40,42,41,43,45,44,47,46,48,49,51,50,53,52,57,59,58,54,56,55]),([0,2,1,4,3,5,6,8,7,9,11,10,13,12,17,16,15,14,19,18,22,23,20,21,24,25,27,26,32,31,33,29,28,30,35,34,36,38,37,39,41,40,42,44,43,45,47,46,48,49,51,50,53,52,58,57,59,55,54,56],[0,2,1,4,3,5,6,8,7,9,11,10,13,12,17,16,15,14,19,18,22,23,20,21,24,25,27,26,32,31,33,29,28,30,35,34,36,38,37,39,41,40,42,44,43,45,47,46,48,49,51,50,53,52,58,57,59,55,54,56]),([0,2,1,4,3,5,6,9,7,8,11,10,13,12,19,18,15,14,17,16,24,25,20,21,22,23,27,26,33,31,32,30,28,29,36,34,35,39,37,38,42,40,41,45,43,44,47,46,48,49,51,50,53,52,59,57,58,56,54,55],[0,2,1,4,3,5,6,8,9,7,11,10,13,12,17,16,19,18,15,14,22,23,24,25,20,21,27,26,32,33,31,29,30,28,35,36,34,38,39,37,41,42,40,44,45,43,47,46,48,49,51,50,53,52,58,59,57,55,56,54]),([0,1,2,3,4,5,6,9,8,7,10,11,12,13,18,19,16,17,14,15,24,25,22,23,20,21,26,27,30,29,28,33,32,31,36,35,34,39,38,37,42,41,40,45,44,43,46,47,48,49,50,51,52,53,56,55,54,59,58,57],[0,1,2,3,4,5,6,9,8,7,10,11,12,13,18,19,16,17,14,15,24,25,22,23,20,21,26,27,30,29,28,33,32,31,36,35,34,39,38,37,42,41,40,45,44,43,46,47,48,49,50,51,52,53,56,55,54,59,58,57])]
set_option maxRecDepth 100000 in noncomputable def hAUTS_w : {_u : Unit // AUTS.all okPermPair = true} := ⟨(), by decide +kernel⟩
lemma hAUTS : AUTS.all okPermPair = true := hAUTS_w.2
lemma ng0 : ROOTS.all (fun ws => !(ws == [M60])) = true := by decide +kernel
def R1_bt : BT (List ℕ) := BT.node 11 (BT.node 5 (BT.node 2 (BT.node 1 (BT.leaf [w8,w9,w10,w12,w15,w20,w26,w33,w47]) (BT.leaf [w4,w8,w9,w10,w12,w15,w20,w26,w33,w47])) (BT.node 1 (BT.leaf [w4,w5,w9,w10,w12,w15,w20,w26,w33,w49]) (BT.node 1 (BT.leaf [w4,w9,w10,w12,w15,w20,w26,w36,w47]) (BT.leaf [w4,w5,w9,w10,w12,w15,w20,w26,w35,w47])))) (BT.node 3 (BT.node 1 (BT.leaf [w4,w9,w10,w12,w15,w20,w22,w26,w33,w47]) (BT.node 1 (BT.leaf [w4,w5,w11,w12,w15,w20,w26,w33,w47]) (BT.leaf [w4,w5,w9,w11,w12,w15,w20,w26,w33,w47]))) (BT.node 1 (BT.leaf [w4,w5,w10,w11,w12,w15,w20,w26,w33,w47]) (BT.node 1 (BT.leaf [w2,w4,w5,w9,w10,w12,w20,w26,w33,w47]) (BT.leaf [w0,w4,w5,w9,w10,w12,w15,w26,w33,w47]))))) (BT.node 5 (BT.node 2 (BT.node 1 (BT.leaf [w4,w5,w9,w10,w15,w20,w26,w33,w52]) (BT.leaf [w4,w5,w9,w10,w12,w15,w20,w26,w33,w52])) (BT.node 1 (BT.leaf [w4,w5,w9,w10,w15,w19,w20,w26,w33,w47]) (BT.node 1 (BT.leaf [w4,w5,w9,w10,w12,w15,w20,w26,w38,w47]) (BT.leaf [w4,w5,w9,w10,w12,w15,w20,w26,w55])))) (BT.node 3 (BT.node 1 (BT.leaf [w4,w5,w9,w10,w12,w15,w20,w26,w39,w47]) (BT.node 1 (BT.leaf [w4,w5,w9,w10,w12,w15,w20,w26,w33,w53]) (BT.leaf [w4,w5,w9,w10,w12,w20,w26,w33,w62]))) (BT.node 1 (BT.leaf [w4,w5,w9,w10,w12,w15,w20,w26,w33,w62]) (BT.node 1 (BT.leaf [w4,w5,w9,w10,w12,w15,w20,w42,w47]) (BT.leaf [w4,w5,w9,w10,w12,w15,w20,w26,w40,w47])))))
def R1_reps : List (List ℕ) := btToList R1_bt
def WITS1 : List (ℕ × ℕ) := [(0,0),(0,1),(1,1),(2,2),(3,3),(4,4),(1,5),(5,3),(6,4),(7,5),(1,3),(0,4),(8,5),(0,2),(9,2),(4,3),(3,4),(0,5),(6,3),(5,4),(10,5),(0,3),(1,4),(11,5),(1,2),(0,6),(0,7),(0,8),(0,9),(2,9),(0,10),(10,10),(11,10),(2,11),(2,12),(0,13),(4,14),(6,14),(0,14),(0,11),(0,12),(2,13),(12,15),(4,16),(2,17),(13,15),(6,16),(14,17),(2,15),(0,16),(15,17),(0,18),(0,19),(2,19),(11,20),(6,21),(4,21),(10,20),(0,21),(16,21),(4,15),(0,17),(12,16),(0,20),(10,21),(11,21),(6,15),(10,17),(13,16),(0,15),(11,17),(2,16)]
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def hBnd1_w : {_u : Unit // (expand 9 ROOTS).all (fun c => c.all (fun x => Nat.ble x M2)) = true} := ⟨hAUTS_w.1, by decide +kernel⟩
lemma hBnd1 : (expand 9 ROOTS).all (fun c => c.all (fun x => Nat.ble x M2)) = true := hBnd1_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def hCov1_w : {_u : Unit // covWits AUTS R1_bt (expand 9 ROOTS) WITS1 = true} := ⟨hBnd1_w.1, by decide +kernel⟩
lemma hCov1 : covWits AUTS R1_bt (expand 9 ROOTS) WITS1 = true := hCov1_w.2
def R2_bt : BT (List ℕ) := BT.node 84 (BT.node 42 (BT.node 21 (BT.node 10 (BT.node 5 (BT.node 2 (BT.node 1 (BT.leaf [w8,w9,w10,w12,w15,w20,w26,w33,w51]) (BT.leaf [w9,w10,w12,w15,w20,w26,w37,w47])) (BT.node 1 (BT.leaf [w8,w9,w10,w12,w15,w20,w26,w37,w47]) (BT.node 1 (BT.leaf [w9,w10,w12,w15,w20,w23,w26,w33,w47]) (BT.leaf [w8,w11,w12,w15,w20,w26,w33,w47])))) (BT.node 2 (BT.node 1 (BT.leaf [w8,w9,w11,w12,w15,w20,w26,w33,w47]) (BT.leaf [w8,w10,w11,w12,w15,w20,w26,w33,w47])) (BT.node 1 (BT.leaf [w2,w8,w9,w10,w12,w20,w26,w33,w47]) (BT.node 1 (BT.leaf [w0,w8,w9,w10,w12,w15,w26,w33,w47]) (BT.leaf [w8,w9,w10,w15,w20,w26,w33,w52]))))) (BT.node 5 (BT.node 2 (BT.node 1 (BT.leaf [w8,w9,w10,w12,w15,w20,w26,w33,w52]) (BT.leaf [w8,w9,w10,w15,w19,w20,w26,w33,w47])) (BT.node 1 (BT.leaf [w8,w9,w10,w12,w15,w20,w26,w38,w47]) (BT.node 1 (BT.leaf [w8,w9,w10,w12,w15,w20,w26,w55]) (BT.leaf [w8,w9,w10,w12,w15,w20,w26,w39,w47])))) (BT.node 3 (BT.node 1 (BT.leaf [w8,w9,w10,w12,w15,w20,w26,w33,w53]) (BT.node 1 (BT.leaf [w8,w9,w10,w12,w20,w26,w33,w62]) (BT.leaf [w8,w9,w10,w12,w15,w20,w26,w33,w62]))) (BT.node 1 (BT.leaf [w8,w9,w10,w12,w15,w20,w42,w47]) (BT.node 1 (BT.leaf [w8,w9,w10,w12,w15,w20,w26,w40,w47]) (BT.leaf [w8,w9,w10,w12,w15,w20,w26,w33,w49])))))) (BT.node 10 (BT.node 5 (BT.node 2 (BT.node 1 (BT.leaf [w8,w9,w10,w12,w15,w20,w26,w35,w47]) (BT.leaf [w4,w9,w10,w12,w15,w20,w26,w37,w47])) (BT.node 1 (BT.leaf [w4,w8,w11,w12,w15,w20,w26,w33,w47]) (BT.node 1 (BT.leaf [w4,w8,w9,w10,w15,w20,w26,w33,w52]) (BT.leaf [w4,w8,w9,w10,w12,w15,w20,w26,w55])))) (BT.node 2 (BT.node 1 (BT.leaf [w4,w8,w9,w10,w12,w20,w26,w33,w62]) (BT.leaf [w4,w8,w9,w10,w12,w15,w20,w42,w47])) (BT.node 1 (BT.leaf [w4,w9,w10,w12,w18,w20,w26,w33,w50]) (BT.node 1 (BT.leaf [w4,w9,w10,w12,w15,w20,w26,w36,w50]) (BT.leaf [w4,w9,w10,w12,w15,w20,w26,w36,w49]))))) (BT.node 5 (BT.node 2 (BT.node 1 (BT.leaf [w4,w5,w11,w12,w15,w20,w26,w33,w49]) (BT.leaf [w4,w5,w9,w10,w17,w20,w26,w33,w52])) (BT.node 1 (BT.leaf [w4,w5,w9,w10,w12,w17,w20,w26,w55]) (BT.node 1 (BT.leaf [w4,w5,w9,w10,w12,w20,w26,w33,w64]) (BT.leaf [w4,w5,w9,w10,w12,w15,w20,w42,w49])))) (BT.node 3 (BT.node 1 (BT.leaf [w4,w5,w9,w10,w12,w15,w20,w26,w56]) (BT.node 1 (BT.leaf [w9,w10,w12,w15,w20,w28,w36,w47]) (BT.leaf [w4,w9,w10,w12,w15,w20,w28,w36,w47]))) (BT.node 1 (BT.leaf [w9,w10,w12,w15,w20,w21,w26,w36,w47]) (BT.node 1 (BT.leaf [w9,w10,w12,w15,w20,w26,w35,w37,w47]) (BT.leaf [w4,w11,w12,w15,w20,w26,w36,w47]))))))) (BT.node 21 (BT.node 10 (BT.node 5 (BT.node 2 (BT.node 1 (BT.leaf [w4,w9,w11,w12,w15,w20,w26,w36,w47]) (BT.leaf [w4,w10,w11,w12,w15,w20,w26,w36,w47])) (BT.node 1 (BT.leaf [w2,w4,w9,w10,w12,w20,w26,w36,w47]) (BT.node 1 (BT.leaf [w0,w4,w9,w10,w12,w15,w26,w36,w47]) (BT.leaf [w4,w9,w10,w15,w20,w26,w36,w52])))) (BT.node 2 (BT.node 1 (BT.leaf [w4,w9,w10,w12,w15,w20,w26,w36,w52]) (BT.leaf [w4,w9,w10,w15,w19,w20,w26,w36,w47])) (BT.node 1 (BT.leaf [w4,w9,w10,w12,w15,w20,w29,w38,w47]) (BT.node 1 (BT.leaf [w4,w9,w10,w12,w15,w20,w29,w55]) (BT.leaf [w4,w9,w10,w12,w15,w20,w29,w39,w47]))))) (BT.node 5 (BT.node 2 (BT.node 1 (BT.leaf [w4,w9,w10,w12,w15,w20,w26,w36,w53]) (BT.leaf [w4,w9,w10,w12,w15,w20,w26,w36,w57])) (BT.node 1 (BT.leaf [w4,w9,w10,w12,w20,w26,w36,w62]) (BT.node 1 (BT.leaf [w4,w9,w10,w12,w15,w20,w26,w36,w62]) (BT.leaf [w4,w9,w10,w12,w15,w22,w42,w47])))) (BT.node 3 (BT.node 1 (BT.leaf [w4,w9,w10,w12,w15,w20,w29,w40,w47]) (BT.node 1 (BT.leaf [w4,w9,w10,w12,w15,w20,w44,w47]) (BT.leaf [w4,w9,w10,w12,w15,w20,w26,w41,w47]))) (BT.node 1 (BT.leaf [w4,w9,w10,w12,w15,w20,w29,w44,w47]) (BT.node 1 (BT.leaf [w4,w9,w10,w12,w15,w20,w29,w36,w47]) (BT.leaf [w4,w5,w11,w12,w15,w20,w26,w35,w47])))))) (BT.node 10 (BT.node 5 (BT.node 2 (BT.node 1 (BT.leaf [w4,w5,w9,w10,w15,w20,w26,w35,w52]) (BT.leaf [w4,w5,w9,w10,w12,w15,w20,w28,w55])) (BT.node 1 (BT.leaf [w4,w5,w9,w10,w12,w20,w26,w35,w62]) (BT.node 1 (BT.leaf [w4,w5,w9,w10,w12,w15,w21,w42,w47]) (BT.leaf [w4,w5,w9,w10,w12,w15,w20,w43,w47])))) (BT.node 2 (BT.node 1 (BT.leaf [w9,w10,w12,w15,w20,w26,w35,w36,w47]) (BT.leaf [w4,w11,w12,w15,w20,w22,w26,w33,w47])) (BT.node 1 (BT.leaf [w4,w9,w10,w15,w20,w22,w26,w33,w52]) (BT.node 1 (BT.leaf [w4,w9,w10,w12,w15,w20,w26,w36,w55]) (BT.leaf [w4,w9,w10,w12,w15,w20,w22,w26,w55]))))) (BT.node 5 (BT.node 2 (BT.node 1 (BT.leaf [w4,w9,w10,w12,w20,w22,w26,w33,w62]) (BT.leaf [w4,w9,w10,w12,w15,w20,w29,w42,w47])) (BT.node 1 (BT.leaf [w4,w9,w10,w12,w15,w20,w22,w42,w47]) (BT.node 1 (BT.leaf [w2,w4,w5,w11,w12,w20,w26,w33,w47]) (BT.leaf [w0,w4,w5,w11,w12,w15,w26,w33,w47])))) (BT.node 3 (BT.node 1 (BT.leaf [w4,w5,w11,w15,w20,w26,w33,w52]) (BT.node 1 (BT.leaf [w4,w5,w11,w12,w15,w20,w26,w33,w52]) (BT.leaf [w4,w5,w11,w15,w19,w20,w26,w33,w47]))) (BT.node 1 (BT.leaf [w4,w5,w11,w12,w15,w20,w26,w38,w47]) (BT.node 1 (BT.leaf [w4,w5,w11,w12,w15,w20,w26,w55]) (BT.leaf [w4,w5,w11,w12,w15,w20,w26,w39,w47])))))))) (BT.node 42 (BT.node 21 (BT.node 10 (BT.node 5 (BT.node 2 (BT.node 1 (BT.leaf [w4,w5,w11,w12,w15,w20,w26,w33,w53]) (BT.leaf [w4,w5,w11,w12,w20,w26,w33,w62])) (BT.node 1 (BT.leaf [w4,w5,w11,w12,w15,w20,w26,w33,w62]) (BT.node 1 (BT.leaf [w4,w5,w11,w12,w15,w20,w42,w47]) (BT.leaf [w4,w5,w11,w12,w15,w20,w26,w40,w47])))) (BT.node 2 (BT.node 1 (BT.leaf [w4,w5,w9,w11,w15,w20,w26,w33,w52]) (BT.leaf [w4,w5,w9,w11,w12,w15,w20,w26,w55])) (BT.node 1 (BT.leaf [w4,w5,w9,w11,w12,w20,w26,w33,w62]) (BT.node 1 (BT.leaf [w4,w5,w9,w11,w12,w15,w20,w42,w47]) (BT.leaf [w4,w5,w10,w11,w15,w20,w26,w33,w52]))))) (BT.node 5 (BT.node 2 (BT.node 1 (BT.leaf [w4,w5,w10,w11,w12,w15,w20,w26,w55]) (BT.leaf [w4,w5,w10,w11,w12,w20,w26,w33,w62])) (BT.node 1 (BT.leaf [w4,w5,w10,w11,w12,w15,w20,w42,w47]) (BT.node 1 (BT.leaf [w4,w7,w9,w10,w12,w20,w26,w33,w47]) (BT.leaf [w4,w5,w9,w10,w14,w20,w26,w33,w47])))) (BT.node 3 (BT.node 1 (BT.leaf [w4,w5,w9,w10,w12,w15,w20,w26,w34]) (BT.node 1 (BT.leaf [w4,w5,w9,w10,w12,w16,w20,w26,w33]) (BT.leaf [w2,w4,w5,w9,w10,w20,w26,w33,w52]))) (BT.node 1 (BT.leaf [w2,w4,w5,w9,w10,w12,w20,w42,w47]) (BT.node 1 (BT.leaf [w2,w4,w5,w9,w10,w12,w20,w26,w55]) (BT.leaf [w4,w6,w9,w10,w12,w15,w26,w33,w47])))))) (BT.node 10 (BT.node 5 (BT.node 2 (BT.node 1 (BT.leaf [w4,w5,w9,w10,w13,w15,w26,w33,w47]) (BT.leaf [w4,w5,w9,w10,w12,w15,w20,w26,w48])) (BT.node 1 (BT.leaf [w4,w5,w9,w10,w12,w15,w20,w27,w47]) (BT.node 1 (BT.leaf [w0,w4,w5,w9,w10,w15,w26,w33,w52]) (BT.leaf [w0,w4,w5,w9,w10,w12,w15,w26,w55])))) (BT.node 2 (BT.node 1 (BT.leaf [w0,w4,w5,w9,w10,w12,w26,w33,w62]) (BT.leaf [w0,w4,w5,w9,w10,w12,w15,w42,w47])) (BT.node 1 (BT.leaf [w4,w5,w9,w10,w19,w20,w26,w55]) (BT.node 1 (BT.leaf [w4,w5,w9,w10,w15,w20,w26,w39,w52]) (BT.leaf [w4,w5,w9,w10,w19,w20,w26,w33,w53]))))) (BT.node 5 (BT.node 2 (BT.node 1 (BT.leaf [w4,w5,w9,w10,w20,w26,w33,w63]) (BT.leaf [w4,w5,w9,w10,w15,w20,w26,w33,w63])) (BT.node 1 (BT.leaf [w4,w5,w9,w10,w19,w20,w26,w33,w63]) (BT.node 1 (BT.leaf [w4,w5,w9,w10,w15,w20,w42,w52]) (BT.leaf [w4,w5,w9,w10,w15,w20,w26,w40,w52])))) (BT.node 3 (BT.node 1 (BT.leaf [w4,w5,w9,w10,w15,w20,w26,w52,w58]) (BT.node 1 (BT.leaf [w4,w5,w9,w10,w19,w20,w26,w33,w52]) (BT.leaf [w4,w5,w9,w10,w15,w20,w26,w38,w52]))) (BT.node 1 (BT.leaf [w4,w5,w9,w10,w12,w19,w20,w26,w55]) (BT.node 1 (BT.leaf [w4,w5,w9,w10,w12,w20,w26,w33,w63]) (BT.leaf [w4,w5,w9,w10,w12,w15,w20,w42,w52]))))))) (BT.node 21 (BT.node 10 (BT.node 5 (BT.node 2 (BT.node 1 (BT.leaf [w4,w5,w9,w10,w12,w15,w20,w26,w58]) (BT.leaf [w4,w5,w9,w10,w15,w20,w26,w52,w55])) (BT.node 1 (BT.leaf [w4,w5,w9,w10,w19,w20,w26,w33,w62]) (BT.node 1 (BT.leaf [w4,w5,w9,w10,w15,w19,w20,w42,w47]) (BT.leaf [w4,w5,w9,w10,w15,w19,w20,w26,w55])))) (BT.node 2 (BT.node 1 (BT.leaf [w4,w5,w9,w10,w15,w20,w30,w38,w47]) (BT.leaf [w4,w5,w9,w10,w12,w15,w20,w30,w55])) (BT.node 1 (BT.leaf [w4,w5,w9,w10,w12,w20,w26,w38,w62]) (BT.node 1 (BT.leaf [w4,w5,w9,w10,w12,w15,w24,w42,w47]) (BT.leaf [w4,w5,w9,w10,w12,w15,w20,w45,w47]))))) (BT.node 5 (BT.node 2 (BT.node 1 (BT.leaf [w4,w5,w9,w10,w12,w20,w31,w55]) (BT.leaf [w4,w5,w9,w10,w12,w15,w20,w31,w55])) (BT.node 1 (BT.leaf [w4,w5,w9,w10,w12,w20,w25,w26,w55]) (BT.node 1 (BT.leaf [w4,w5,w9,w10,w12,w20,w26,w66]) (BT.leaf [w4,w5,w9,w10,w12,w15,w20,w26,w66])))) (BT.node 3 (BT.node 1 (BT.leaf [w4,w5,w9,w10,w12,w20,w26,w39,w66]) (BT.node 1 (BT.leaf [w4,w5,w9,w10,w12,w15,w32,w55]) (BT.leaf [w4,w5,w9,w10,w12,w15,w20,w32,w55]))) (BT.node 1 (BT.leaf [w4,w5,w9,w10,w12,w15,w20,w60]) (BT.node 1 (BT.leaf [w4,w5,w9,w10,w12,w15,w20,w26,w59]) (BT.leaf [w4,w5,w9,w10,w12,w15,w20,w54,w60])))))) (BT.node 10 (BT.node 5 (BT.node 2 (BT.node 1 (BT.leaf [w4,w5,w9,w10,w12,w15,w20,w54,w55]) (BT.leaf [w4,w5,w9,w10,w12,w20,w26,w39,w62])) (BT.node 1 (BT.leaf [w4,w5,w9,w10,w12,w15,w25,w42,w47]) (BT.node 1 (BT.leaf [w4,w5,w9,w10,w12,w15,w20,w46,w47]) (BT.leaf [w4,w5,w9,w10,w12,w20,w26,w39,w55])))) (BT.node 2 (BT.node 1 (BT.leaf [w4,w5,w9,w10,w12,w20,w26,w33,w65]) (BT.leaf [w4,w5,w9,w10,w12,w15,w20,w42,w54])) (BT.node 1 (BT.leaf [w4,w5,w9,w10,w12,w15,w20,w42,w53]) (BT.node 1 (BT.leaf [w3,w4,w5,w9,w10,w12,w20,w26,w33]) (BT.leaf [w4,w5,w9,w10,w20,w26,w33,w62,w63]))))) (BT.node 5 (BT.node 2 (BT.node 1 (BT.leaf [w4,w5,w9,w10,w12,w20,w42,w62]) (BT.leaf [w4,w5,w9,w10,w12,w20,w26,w40,w62])) (BT.node 1 (BT.leaf [w4,w5,w9,w10,w12,w20,w26,w62,w66]) (BT.node 1 (BT.leaf [w4,w5,w9,w10,w12,w15,w20,w42,w62]) (BT.leaf [w4,w9,w10,w12,w15,w20,w42,w44,w47])))) (BT.node 3 (BT.node 1 (BT.leaf [w1,w4,w5,w9,w10,w12,w15,w33,w47]) (BT.node 1 (BT.leaf [w4,w5,w9,w10,w12,w15,w20,w42,w60]) (BT.leaf [w4,w5,w9,w10,w12,w15,w47,w61]))) (BT.node 1 (BT.leaf [w4,w5,w9,w10,w12,w15,w20,w47,w61]) (BT.node 1 (BT.leaf [w4,w5,w9,w10,w12,w15,w32,w47,w61]) (BT.leaf [w4,w5,w9,w10,w12,w15,w32,w40,w47]))))))))
def R2_reps : List (List ℕ) := btToList R2_bt
def WITS2 : List (ℕ × ℕ) := [(2,0),(4,1),(4,2),(0,3),(6,1),(6,2),(10,3),(0,1),(0,2),(11,3),(0,0),(0,4),(0,5),(0,6),(0,7),(2,7),(0,8),(10,8),(11,8),(2,9),(2,10),(0,11),(4,12),(6,12),(0,12),(0,9),(0,10),(2,11),(12,13),(4,14),(2,15),(13,13),(6,14),(14,15),(2,13),(0,14),(15,15),(0,16),(0,17),(2,17),(11,18),(6,19),(4,19),(10,18),(0,19),(16,19),(4,13),(0,15),(12,14),(0,18),(10,19),(11,19),(6,13),(10,15),(13,14),(0,13),(11,15),(2,14),(2,20),(4,21),(6,21),(0,21),(0,20),(4,22),(6,22),(0,22),(0,23),(2,24),(0,24),(12,25),(13,25),(2,25),(0,26),(11,27),(10,27),(4,25),(0,27),(6,25),(0,25),(0,20),(1,28),(3,29),(5,29),(1,29),(4,30),(6,30),(0,30),(0,31),(2,32),(12,33),(13,33),(2,33),(0,34),(11,35),(10,35),(4,36),(0,35),(6,36),(0,36),(2,30),(10,37),(10,38),(0,39),(0,37),(0,38),(10,39),(0,1),(0,22),(1,40),(0,30),(0,41),(0,42),(0,43),(0,44),(2,44),(0,45),(10,45),(2,46),(2,47),(0,48),(4,49),(6,49),(0,46),(0,47),(2,48),(12,50),(4,51),(2,52),(13,50),(6,51),(14,52),(2,53),(0,54),(0,55),(2,55),(11,56),(6,57),(4,57),(10,58),(0,59),(4,60),(4,50),(0,52),(12,51),(0,58),(10,59),(6,60),(6,50),(10,52),(13,51),(0,53),(0,21),(9,29),(7,61),(1,61),(1,29),(4,38),(6,38),(0,22),(0,62),(2,63),(0,63),(12,64),(13,64),(2,36),(0,65),(11,66),(10,67),(4,64),(0,67),(6,64),(0,36),(4,68),(0,3),(5,39),(1,39),(0,69),(2,70),(0,70),(12,71),(13,72),(2,72),(0,73),(11,74),(10,74),(4,71),(6,59),(0,59),(0,75),(6,72),(0,72),(0,4),(0,23),(1,23),(2,31),(3,41),(4,62),(1,69),(5,41),(6,62),(7,69),(1,41),(0,62),(8,69),(0,31),(9,31),(4,41),(3,62),(0,69),(6,41),(5,62),(10,69),(0,41),(1,62),(11,69),(1,31),(0,76),(0,77),(10,77),(11,77),(2,76),(2,78),(2,79),(0,80),(4,81),(6,81),(0,81),(0,78),(0,79),(2,80),(12,82),(4,83),(2,84),(13,82),(6,83),(14,84),(2,82),(0,83),(15,84),(0,85),(0,86),(2,86),(11,87),(6,88),(4,88),(10,87),(0,88),(16,88),(4,82),(0,84),(12,83),(0,87),(10,88),(11,88),(6,82),(10,84),(13,83),(0,82),(11,84),(2,83),(0,5),(3,42),(5,42),(1,42),(4,42),(6,42),(0,42),(0,76),(2,76),(2,89),(0,89),(12,90),(13,90),(2,90),(0,91),(11,92),(10,92),(4,90),(0,92),(6,90),(0,90),(0,6),(3,43),(5,43),(1,43),(4,43),(6,43),(0,43),(0,77),(10,77),(11,77),(2,93),(0,93),(12,94),(13,94),(2,94),(0,95),(11,96),(10,96),(4,94),(0,96),(6,94),(0,94),(1,97),(0,97),(0,98),(12,99),(13,99),(2,99),(2,100),(0,7),(3,44),(5,44),(1,44),(4,44),(6,44),(0,44),(0,76),(0,101),(11,102),(10,102),(4,103),(0,102),(6,103),(0,103),(1,104),(0,104),(0,105),(12,106),(16,107),(4,107),(4,106),(0,8),(5,45),(1,45),(6,45),(0,45),(0,77),(2,108),(0,108),(13,109),(2,109),(0,110),(0,111),(6,109),(0,109),(0,9),(0,24),(1,24),(0,32),(3,46),(4,63),(1,70),(5,46),(6,63),(7,70),(1,46),(0,63),(8,70),(1,32),(4,46),(3,63),(0,70),(6,46),(5,63),(10,70),(0,46),(1,63),(11,70),(0,78),(0,89),(0,93),(0,101),(0,108),(10,108),(11,108),(12,112),(4,113),(2,114),(13,112),(6,113),(14,114),(2,112),(0,113),(15,114),(0,115),(0,116),(2,117),(11,118),(6,119),(4,119),(10,118),(0,119),(16,119),(4,120),(0,118),(10,119),(11,119),(6,120),(0,120),(0,10),(3,47),(5,47),(1,47),(4,47),(6,47),(0,47),(0,79),(0,121),(4,122),(6,122),(0,122),(12,123),(13,123),(2,123),(0,124),(11,125),(10,125),(4,126),(0,125),(6,126),(0,126),(0,11),(3,48),(5,48),(1,48),(4,48),(6,48),(0,48),(0,80),(12,127),(13,127),(2,127),(0,128),(0,116),(11,129),(10,129),(4,130),(0,129),(6,130),(0,130),(0,12),(7,49),(1,49),(10,49),(0,49),(0,81),(2,122),(10,131),(0,131),(0,122),(12,132),(13,132),(2,126),(0,133),(11,134),(10,135),(4,132),(0,135),(6,132),(0,126),(0,13),(0,25),(1,25),(0,33),(7,50),(10,64),(1,72),(1,50),(0,64),(7,72),(0,36),(1,33),(10,50),(7,64),(0,72),(0,50),(1,64),(10,72),(1,36),(0,82),(0,90),(0,94),(0,103),(0,109),(10,109),(0,112),(0,123),(0,130),(10,132),(0,132),(0,126),(10,136),(10,137),(0,138),(0,136),(0,137),(10,138),(0,139),(0,140),(2,141),(0,142),(0,143),(10,143),(10,144),(0,145),(4,146),(0,144),(10,145),(6,146),(0,14),(7,51),(1,51),(10,51),(0,51),(0,83),(2,127),(0,113),(14,147),(2,147),(0,148),(11,149),(10,150),(4,137),(0,150),(6,137),(0,140),(0,15),(3,71),(5,52),(1,52),(4,71),(6,52),(0,52),(0,84),(0,114),(4,151),(13,138),(2,138),(0,152),(11,153),(10,153),(0,154),(6,145),(0,145),(0,16),(0,26),(1,26),(3,54),(4,65),(1,73),(5,54),(6,65),(7,73),(1,54),(0,65),(8,73),(0,34),(4,54),(3,65),(0,73),(6,54),(5,65),(10,73),(0,54),(1,65),(11,73),(1,34),(0,85),(0,91),(0,95),(0,155),(0,110),(10,110),(11,110),(4,133),(6,133),(0,133),(0,115),(0,124),(0,156),(11,157),(6,158),(4,158),(10,157),(0,158),(16,158),(4,139),(0,152),(4,159),(0,157),(10,158),(11,158),(6,139),(10,152),(6,159),(0,139),(11,152),(0,159),(0,17),(3,55),(5,55),(1,55),(4,55),(6,55),(0,55),(0,86),(0,128),(0,116),(4,148),(6,148),(0,148),(11,160),(10,160),(4,140),(0,160),(6,140),(0,140),(0,18),(0,27),(1,27),(2,35),(1,56),(0,66),(1,75),(1,58),(0,67),(1,161),(0,35),(9,35),(0,56),(1,66),(0,75),(0,58),(1,67),(0,161),(1,35),(0,87),(0,92),(0,96),(0,102),(2,102),(0,111),(4,162),(2,118),(2,125),(0,129),(0,134),(0,135),(0,118),(0,125),(2,129),(12,142),(0,149),(2,154),(2,144),(0,150),(2,163),(0,157),(0,160),(2,160),(0,164),(0,165),(4,166),(4,142),(0,154),(2,149),(0,144),(0,163),(2,150),(0,19),(7,74),(1,57),(1,59),(10,74),(0,57),(0,59),(0,88),(2,119),(0,119),(14,153),(13,143),(2,145),(0,158),(0,167),(10,153),(0,165),(6,143),(0,145)]
set_option maxRecDepth 100000 in lemma ng1 : R1_reps.all (fun ws => !(ws == [M60])) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def hBnd2_w : {_u : Unit // (expand 8 R1_reps).all (fun c => c.all (fun x => Nat.ble x M2)) = true} := ⟨hCov1_w.1, by decide +kernel⟩
lemma hBnd2 : (expand 8 R1_reps).all (fun c => c.all (fun x => Nat.ble x M2)) = true := hBnd2_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def hCov2_w : {_u : Unit // covWits AUTS R2_bt (expand 8 R1_reps) WITS2 = true} := ⟨hBnd2_w.1, by decide +kernel⟩
lemma hCov2 : covWits AUTS R2_bt (expand 8 R1_reps) WITS2 = true := hCov2_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p0_w : {_u : Unit // ((R2_reps.drop 0).take 1).all (fun c => !nopt 8 c) = true} := ⟨hCov2_w.1, by decide +kernel⟩
lemma p0 : ((R2_reps.drop 0).take 1).all (fun c => !nopt 8 c) = true := p0_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p1_w : {_u : Unit // ((R2_reps.drop 1).take 1).all (fun c => !nopt 8 c) = true} := ⟨p0_w.1, by decide +kernel⟩
lemma p1 : ((R2_reps.drop 1).take 1).all (fun c => !nopt 8 c) = true := p1_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p2_w : {_u : Unit // ((R2_reps.drop 2).take 1).all (fun c => !nopt 8 c) = true} := ⟨p1_w.1, by decide +kernel⟩
lemma p2 : ((R2_reps.drop 2).take 1).all (fun c => !nopt 8 c) = true := p2_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p3_w : {_u : Unit // ((R2_reps.drop 3).take 1).all (fun c => !nopt 8 c) = true} := ⟨p2_w.1, by decide +kernel⟩
lemma p3 : ((R2_reps.drop 3).take 1).all (fun c => !nopt 8 c) = true := p3_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p4_w : {_u : Unit // ((R2_reps.drop 4).take 1).all (fun c => !nopt 8 c) = true} := ⟨p3_w.1, by decide +kernel⟩
lemma p4 : ((R2_reps.drop 4).take 1).all (fun c => !nopt 8 c) = true := p4_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p5_w : {_u : Unit // ((R2_reps.drop 5).take 1).all (fun c => !nopt 8 c) = true} := ⟨p4_w.1, by decide +kernel⟩
lemma p5 : ((R2_reps.drop 5).take 1).all (fun c => !nopt 8 c) = true := p5_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p6_w : {_u : Unit // ((R2_reps.drop 6).take 1).all (fun c => !nopt 8 c) = true} := ⟨p5_w.1, by decide +kernel⟩
lemma p6 : ((R2_reps.drop 6).take 1).all (fun c => !nopt 8 c) = true := p6_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p7_w : {_u : Unit // ((R2_reps.drop 7).take 1).all (fun c => !nopt 8 c) = true} := ⟨p6_w.1, by decide +kernel⟩
lemma p7 : ((R2_reps.drop 7).take 1).all (fun c => !nopt 8 c) = true := p7_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p8_w : {_u : Unit // ((R2_reps.drop 8).take 1).all (fun c => !nopt 8 c) = true} := ⟨p7_w.1, by decide +kernel⟩
lemma p8 : ((R2_reps.drop 8).take 1).all (fun c => !nopt 8 c) = true := p8_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p9_w : {_u : Unit // ((R2_reps.drop 9).take 1).all (fun c => !nopt 8 c) = true} := ⟨p8_w.1, by decide +kernel⟩
lemma p9 : ((R2_reps.drop 9).take 1).all (fun c => !nopt 8 c) = true := p9_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p10_w : {_u : Unit // ((R2_reps.drop 10).take 1).all (fun c => !nopt 8 c) = true} := ⟨p9_w.1, by decide +kernel⟩
lemma p10 : ((R2_reps.drop 10).take 1).all (fun c => !nopt 8 c) = true := p10_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p11_w : {_u : Unit // ((R2_reps.drop 11).take 1).all (fun c => !nopt 8 c) = true} := ⟨p10_w.1, by decide +kernel⟩
lemma p11 : ((R2_reps.drop 11).take 1).all (fun c => !nopt 8 c) = true := p11_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p12_w : {_u : Unit // ((R2_reps.drop 12).take 1).all (fun c => !nopt 8 c) = true} := ⟨p11_w.1, by decide +kernel⟩
lemma p12 : ((R2_reps.drop 12).take 1).all (fun c => !nopt 8 c) = true := p12_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p13_w : {_u : Unit // ((R2_reps.drop 13).take 1).all (fun c => !nopt 8 c) = true} := ⟨p12_w.1, by decide +kernel⟩
lemma p13 : ((R2_reps.drop 13).take 1).all (fun c => !nopt 8 c) = true := p13_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p14_w : {_u : Unit // ((R2_reps.drop 14).take 2).all (fun c => !nopt 8 c) = true} := ⟨p13_w.1, by decide +kernel⟩
lemma p14 : ((R2_reps.drop 14).take 2).all (fun c => !nopt 8 c) = true := p14_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p15_w : {_u : Unit // ((R2_reps.drop 16).take 1).all (fun c => !nopt 8 c) = true} := ⟨p14_w.1, by decide +kernel⟩
lemma p15 : ((R2_reps.drop 16).take 1).all (fun c => !nopt 8 c) = true := p15_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p16_w : {_u : Unit // ((R2_reps.drop 17).take 1).all (fun c => !nopt 8 c) = true} := ⟨p15_w.1, by decide +kernel⟩
lemma p16 : ((R2_reps.drop 17).take 1).all (fun c => !nopt 8 c) = true := p16_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p17_w : {_u : Unit // ((R2_reps.drop 18).take 1).all (fun c => !nopt 8 c) = true} := ⟨p16_w.1, by decide +kernel⟩
lemma p17 : ((R2_reps.drop 18).take 1).all (fun c => !nopt 8 c) = true := p17_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p18_w : {_u : Unit // ((R2_reps.drop 19).take 1).all (fun c => !nopt 8 c) = true} := ⟨p17_w.1, by decide +kernel⟩
lemma p18 : ((R2_reps.drop 19).take 1).all (fun c => !nopt 8 c) = true := p18_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p19_w : {_u : Unit // ((R2_reps.drop 20).take 2).all (fun c => !nopt 8 c) = true} := ⟨p18_w.1, by decide +kernel⟩
lemma p19 : ((R2_reps.drop 20).take 2).all (fun c => !nopt 8 c) = true := p19_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p20_w : {_u : Unit // ((R2_reps.drop 22).take 1).all (fun c => !nopt 8 c) = true} := ⟨p19_w.1, by decide +kernel⟩
lemma p20 : ((R2_reps.drop 22).take 1).all (fun c => !nopt 8 c) = true := p20_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p21_w : {_u : Unit // ((R2_reps.drop 23).take 1).all (fun c => !nopt 8 c) = true} := ⟨p20_w.1, by decide +kernel⟩
lemma p21 : ((R2_reps.drop 23).take 1).all (fun c => !nopt 8 c) = true := p21_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p22_w : {_u : Unit // ((R2_reps.drop 24).take 2).all (fun c => !nopt 8 c) = true} := ⟨p21_w.1, by decide +kernel⟩
lemma p22 : ((R2_reps.drop 24).take 2).all (fun c => !nopt 8 c) = true := p22_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p23_w : {_u : Unit // ((R2_reps.drop 26).take 2).all (fun c => !nopt 8 c) = true} := ⟨p22_w.1, by decide +kernel⟩
lemma p23 : ((R2_reps.drop 26).take 2).all (fun c => !nopt 8 c) = true := p23_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p24_w : {_u : Unit // ((R2_reps.drop 28).take 3).all (fun c => !nopt 8 c) = true} := ⟨p23_w.1, by decide +kernel⟩
lemma p24 : ((R2_reps.drop 28).take 3).all (fun c => !nopt 8 c) = true := p24_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p25_w : {_u : Unit // ((R2_reps.drop 31).take 1).all (fun c => !nopt 8 c) = true} := ⟨p24_w.1, by decide +kernel⟩
lemma p25 : ((R2_reps.drop 31).take 1).all (fun c => !nopt 8 c) = true := p25_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p26_w : {_u : Unit // ((R2_reps.drop 32).take 3).all (fun c => !nopt 8 c) = true} := ⟨p25_w.1, by decide +kernel⟩
lemma p26 : ((R2_reps.drop 32).take 3).all (fun c => !nopt 8 c) = true := p26_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p27_w : {_u : Unit // ((R2_reps.drop 35).take 2).all (fun c => !nopt 8 c) = true} := ⟨p26_w.1, by decide +kernel⟩
lemma p27 : ((R2_reps.drop 35).take 2).all (fun c => !nopt 8 c) = true := p27_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p28_w : {_u : Unit // ((R2_reps.drop 37).take 1).all (fun c => !nopt 8 c) = true} := ⟨p27_w.1, by decide +kernel⟩
lemma p28 : ((R2_reps.drop 37).take 1).all (fun c => !nopt 8 c) = true := p28_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p29_w : {_u : Unit // ((R2_reps.drop 38).take 2).all (fun c => !nopt 8 c) = true} := ⟨p28_w.1, by decide +kernel⟩
lemma p29 : ((R2_reps.drop 38).take 2).all (fun c => !nopt 8 c) = true := p29_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p30_w : {_u : Unit // ((R2_reps.drop 40).take 1).all (fun c => !nopt 8 c) = true} := ⟨p29_w.1, by decide +kernel⟩
lemma p30 : ((R2_reps.drop 40).take 1).all (fun c => !nopt 8 c) = true := p30_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p31_w : {_u : Unit // ((R2_reps.drop 41).take 1).all (fun c => !nopt 8 c) = true} := ⟨p30_w.1, by decide +kernel⟩
lemma p31 : ((R2_reps.drop 41).take 1).all (fun c => !nopt 8 c) = true := p31_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p32_w : {_u : Unit // ((R2_reps.drop 42).take 1).all (fun c => !nopt 8 c) = true} := ⟨p31_w.1, by decide +kernel⟩
lemma p32 : ((R2_reps.drop 42).take 1).all (fun c => !nopt 8 c) = true := p32_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p33_w : {_u : Unit // ((R2_reps.drop 43).take 1).all (fun c => !nopt 8 c) = true} := ⟨p32_w.1, by decide +kernel⟩
lemma p33 : ((R2_reps.drop 43).take 1).all (fun c => !nopt 8 c) = true := p33_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p34_w : {_u : Unit // ((R2_reps.drop 44).take 1).all (fun c => !nopt 8 c) = true} := ⟨p33_w.1, by decide +kernel⟩
lemma p34 : ((R2_reps.drop 44).take 1).all (fun c => !nopt 8 c) = true := p34_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p35_w : {_u : Unit // ((R2_reps.drop 45).take 1).all (fun c => !nopt 8 c) = true} := ⟨p34_w.1, by decide +kernel⟩
lemma p35 : ((R2_reps.drop 45).take 1).all (fun c => !nopt 8 c) = true := p35_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p36_w : {_u : Unit // ((R2_reps.drop 46).take 1).all (fun c => !nopt 8 c) = true} := ⟨p35_w.1, by decide +kernel⟩
lemma p36 : ((R2_reps.drop 46).take 1).all (fun c => !nopt 8 c) = true := p36_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p37_w : {_u : Unit // ((R2_reps.drop 47).take 2).all (fun c => !nopt 8 c) = true} := ⟨p36_w.1, by decide +kernel⟩
lemma p37 : ((R2_reps.drop 47).take 2).all (fun c => !nopt 8 c) = true := p37_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p38_w : {_u : Unit // ((R2_reps.drop 49).take 1).all (fun c => !nopt 8 c) = true} := ⟨p37_w.1, by decide +kernel⟩
lemma p38 : ((R2_reps.drop 49).take 1).all (fun c => !nopt 8 c) = true := p38_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p39_w : {_u : Unit // ((R2_reps.drop 50).take 1).all (fun c => !nopt 8 c) = true} := ⟨p38_w.1, by decide +kernel⟩
lemma p39 : ((R2_reps.drop 50).take 1).all (fun c => !nopt 8 c) = true := p39_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p40_w : {_u : Unit // ((R2_reps.drop 51).take 3).all (fun c => !nopt 8 c) = true} := ⟨p39_w.1, by decide +kernel⟩
lemma p40 : ((R2_reps.drop 51).take 3).all (fun c => !nopt 8 c) = true := p40_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p41_w : {_u : Unit // ((R2_reps.drop 54).take 1).all (fun c => !nopt 8 c) = true} := ⟨p40_w.1, by decide +kernel⟩
lemma p41 : ((R2_reps.drop 54).take 1).all (fun c => !nopt 8 c) = true := p41_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p42_w : {_u : Unit // ((R2_reps.drop 55).take 1).all (fun c => !nopt 8 c) = true} := ⟨p41_w.1, by decide +kernel⟩
lemma p42 : ((R2_reps.drop 55).take 1).all (fun c => !nopt 8 c) = true := p42_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p43_w : {_u : Unit // ((R2_reps.drop 56).take 1).all (fun c => !nopt 8 c) = true} := ⟨p42_w.1, by decide +kernel⟩
lemma p43 : ((R2_reps.drop 56).take 1).all (fun c => !nopt 8 c) = true := p43_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p44_w : {_u : Unit // ((R2_reps.drop 57).take 1).all (fun c => !nopt 8 c) = true} := ⟨p43_w.1, by decide +kernel⟩
lemma p44 : ((R2_reps.drop 57).take 1).all (fun c => !nopt 8 c) = true := p44_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p45_w : {_u : Unit // ((R2_reps.drop 58).take 1).all (fun c => !nopt 8 c) = true} := ⟨p44_w.1, by decide +kernel⟩
lemma p45 : ((R2_reps.drop 58).take 1).all (fun c => !nopt 8 c) = true := p45_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p46_w : {_u : Unit // ((R2_reps.drop 59).take 2).all (fun c => !nopt 8 c) = true} := ⟨p45_w.1, by decide +kernel⟩
lemma p46 : ((R2_reps.drop 59).take 2).all (fun c => !nopt 8 c) = true := p46_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p47_w : {_u : Unit // ((R2_reps.drop 61).take 1).all (fun c => !nopt 8 c) = true} := ⟨p46_w.1, by decide +kernel⟩
lemma p47 : ((R2_reps.drop 61).take 1).all (fun c => !nopt 8 c) = true := p47_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p48_w : {_u : Unit // ((R2_reps.drop 62).take 1).all (fun c => !nopt 8 c) = true} := ⟨p47_w.1, by decide +kernel⟩
lemma p48 : ((R2_reps.drop 62).take 1).all (fun c => !nopt 8 c) = true := p48_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p49_w : {_u : Unit // ((R2_reps.drop 63).take 2).all (fun c => !nopt 8 c) = true} := ⟨p48_w.1, by decide +kernel⟩
lemma p49 : ((R2_reps.drop 63).take 2).all (fun c => !nopt 8 c) = true := p49_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p50_w : {_u : Unit // ((R2_reps.drop 65).take 2).all (fun c => !nopt 8 c) = true} := ⟨p49_w.1, by decide +kernel⟩
lemma p50 : ((R2_reps.drop 65).take 2).all (fun c => !nopt 8 c) = true := p50_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p51_w : {_u : Unit // ((R2_reps.drop 67).take 2).all (fun c => !nopt 8 c) = true} := ⟨p50_w.1, by decide +kernel⟩
lemma p51 : ((R2_reps.drop 67).take 2).all (fun c => !nopt 8 c) = true := p51_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p52_w : {_u : Unit // ((R2_reps.drop 69).take 1).all (fun c => !nopt 8 c) = true} := ⟨p51_w.1, by decide +kernel⟩
lemma p52 : ((R2_reps.drop 69).take 1).all (fun c => !nopt 8 c) = true := p52_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p53_w : {_u : Unit // ((R2_reps.drop 70).take 2).all (fun c => !nopt 8 c) = true} := ⟨p52_w.1, by decide +kernel⟩
lemma p53 : ((R2_reps.drop 70).take 2).all (fun c => !nopt 8 c) = true := p53_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p54_w : {_u : Unit // ((R2_reps.drop 72).take 2).all (fun c => !nopt 8 c) = true} := ⟨p53_w.1, by decide +kernel⟩
lemma p54 : ((R2_reps.drop 72).take 2).all (fun c => !nopt 8 c) = true := p54_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p55_w : {_u : Unit // ((R2_reps.drop 74).take 2).all (fun c => !nopt 8 c) = true} := ⟨p54_w.1, by decide +kernel⟩
lemma p55 : ((R2_reps.drop 74).take 2).all (fun c => !nopt 8 c) = true := p55_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p56_w : {_u : Unit // ((R2_reps.drop 76).take 1).all (fun c => !nopt 8 c) = true} := ⟨p55_w.1, by decide +kernel⟩
lemma p56 : ((R2_reps.drop 76).take 1).all (fun c => !nopt 8 c) = true := p56_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p57_w : {_u : Unit // ((R2_reps.drop 77).take 1).all (fun c => !nopt 8 c) = true} := ⟨p56_w.1, by decide +kernel⟩
lemma p57 : ((R2_reps.drop 77).take 1).all (fun c => !nopt 8 c) = true := p57_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p58_w : {_u : Unit // ((R2_reps.drop 78).take 1).all (fun c => !nopt 8 c) = true} := ⟨p57_w.1, by decide +kernel⟩
lemma p58 : ((R2_reps.drop 78).take 1).all (fun c => !nopt 8 c) = true := p58_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p59_w : {_u : Unit // ((R2_reps.drop 79).take 1).all (fun c => !nopt 8 c) = true} := ⟨p58_w.1, by decide +kernel⟩
lemma p59 : ((R2_reps.drop 79).take 1).all (fun c => !nopt 8 c) = true := p59_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p60_w : {_u : Unit // ((R2_reps.drop 80).take 1).all (fun c => !nopt 8 c) = true} := ⟨p59_w.1, by decide +kernel⟩
lemma p60 : ((R2_reps.drop 80).take 1).all (fun c => !nopt 8 c) = true := p60_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p61_w : {_u : Unit // ((R2_reps.drop 81).take 1).all (fun c => !nopt 8 c) = true} := ⟨p60_w.1, by decide +kernel⟩
lemma p61 : ((R2_reps.drop 81).take 1).all (fun c => !nopt 8 c) = true := p61_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p62_w : {_u : Unit // ((R2_reps.drop 82).take 1).all (fun c => !nopt 8 c) = true} := ⟨p61_w.1, by decide +kernel⟩
lemma p62 : ((R2_reps.drop 82).take 1).all (fun c => !nopt 8 c) = true := p62_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p63_w : {_u : Unit // ((R2_reps.drop 83).take 1).all (fun c => !nopt 8 c) = true} := ⟨p62_w.1, by decide +kernel⟩
lemma p63 : ((R2_reps.drop 83).take 1).all (fun c => !nopt 8 c) = true := p63_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p64_w : {_u : Unit // ((R2_reps.drop 84).take 1).all (fun c => !nopt 8 c) = true} := ⟨p63_w.1, by decide +kernel⟩
lemma p64 : ((R2_reps.drop 84).take 1).all (fun c => !nopt 8 c) = true := p64_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p65_w : {_u : Unit // ((R2_reps.drop 85).take 1).all (fun c => !nopt 8 c) = true} := ⟨p64_w.1, by decide +kernel⟩
lemma p65 : ((R2_reps.drop 85).take 1).all (fun c => !nopt 8 c) = true := p65_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p66_w : {_u : Unit // ((R2_reps.drop 86).take 1).all (fun c => !nopt 8 c) = true} := ⟨p65_w.1, by decide +kernel⟩
lemma p66 : ((R2_reps.drop 86).take 1).all (fun c => !nopt 8 c) = true := p66_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p67_w : {_u : Unit // ((R2_reps.drop 87).take 1).all (fun c => !nopt 8 c) = true} := ⟨p66_w.1, by decide +kernel⟩
lemma p67 : ((R2_reps.drop 87).take 1).all (fun c => !nopt 8 c) = true := p67_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p68_w : {_u : Unit // ((R2_reps.drop 88).take 1).all (fun c => !nopt 8 c) = true} := ⟨p67_w.1, by decide +kernel⟩
lemma p68 : ((R2_reps.drop 88).take 1).all (fun c => !nopt 8 c) = true := p68_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p69_w : {_u : Unit // ((R2_reps.drop 89).take 1).all (fun c => !nopt 8 c) = true} := ⟨p68_w.1, by decide +kernel⟩
lemma p69 : ((R2_reps.drop 89).take 1).all (fun c => !nopt 8 c) = true := p69_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p70_w : {_u : Unit // ((R2_reps.drop 90).take 2).all (fun c => !nopt 8 c) = true} := ⟨p69_w.1, by decide +kernel⟩
lemma p70 : ((R2_reps.drop 90).take 2).all (fun c => !nopt 8 c) = true := p70_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p71_w : {_u : Unit // ((R2_reps.drop 92).take 1).all (fun c => !nopt 8 c) = true} := ⟨p70_w.1, by decide +kernel⟩
lemma p71 : ((R2_reps.drop 92).take 1).all (fun c => !nopt 8 c) = true := p71_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p72_w : {_u : Unit // ((R2_reps.drop 93).take 1).all (fun c => !nopt 8 c) = true} := ⟨p71_w.1, by decide +kernel⟩
lemma p72 : ((R2_reps.drop 93).take 1).all (fun c => !nopt 8 c) = true := p72_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p73_w : {_u : Unit // ((R2_reps.drop 94).take 1).all (fun c => !nopt 8 c) = true} := ⟨p72_w.1, by decide +kernel⟩
lemma p73 : ((R2_reps.drop 94).take 1).all (fun c => !nopt 8 c) = true := p73_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p74_w : {_u : Unit // ((R2_reps.drop 95).take 1).all (fun c => !nopt 8 c) = true} := ⟨p73_w.1, by decide +kernel⟩
lemma p74 : ((R2_reps.drop 95).take 1).all (fun c => !nopt 8 c) = true := p74_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p75_w : {_u : Unit // ((R2_reps.drop 96).take 1).all (fun c => !nopt 8 c) = true} := ⟨p74_w.1, by decide +kernel⟩
lemma p75 : ((R2_reps.drop 96).take 1).all (fun c => !nopt 8 c) = true := p75_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p76_w : {_u : Unit // ((R2_reps.drop 97).take 1).all (fun c => !nopt 8 c) = true} := ⟨p75_w.1, by decide +kernel⟩
lemma p76 : ((R2_reps.drop 97).take 1).all (fun c => !nopt 8 c) = true := p76_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p77_w : {_u : Unit // ((R2_reps.drop 98).take 1).all (fun c => !nopt 8 c) = true} := ⟨p76_w.1, by decide +kernel⟩
lemma p77 : ((R2_reps.drop 98).take 1).all (fun c => !nopt 8 c) = true := p77_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p78_w : {_u : Unit // ((R2_reps.drop 99).take 2).all (fun c => !nopt 8 c) = true} := ⟨p77_w.1, by decide +kernel⟩
lemma p78 : ((R2_reps.drop 99).take 2).all (fun c => !nopt 8 c) = true := p78_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p79_w : {_u : Unit // ((R2_reps.drop 101).take 1).all (fun c => !nopt 8 c) = true} := ⟨p78_w.1, by decide +kernel⟩
lemma p79 : ((R2_reps.drop 101).take 1).all (fun c => !nopt 8 c) = true := p79_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p80_w : {_u : Unit // ((R2_reps.drop 102).take 2).all (fun c => !nopt 8 c) = true} := ⟨p79_w.1, by decide +kernel⟩
lemma p80 : ((R2_reps.drop 102).take 2).all (fun c => !nopt 8 c) = true := p80_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p81_w : {_u : Unit // ((R2_reps.drop 104).take 2).all (fun c => !nopt 8 c) = true} := ⟨p80_w.1, by decide +kernel⟩
lemma p81 : ((R2_reps.drop 104).take 2).all (fun c => !nopt 8 c) = true := p81_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p82_w : {_u : Unit // ((R2_reps.drop 106).take 2).all (fun c => !nopt 8 c) = true} := ⟨p81_w.1, by decide +kernel⟩
lemma p82 : ((R2_reps.drop 106).take 2).all (fun c => !nopt 8 c) = true := p82_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p83_w : {_u : Unit // ((R2_reps.drop 108).take 1).all (fun c => !nopt 8 c) = true} := ⟨p82_w.1, by decide +kernel⟩
lemma p83 : ((R2_reps.drop 108).take 1).all (fun c => !nopt 8 c) = true := p83_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p84_w : {_u : Unit // ((R2_reps.drop 109).take 2).all (fun c => !nopt 8 c) = true} := ⟨p83_w.1, by decide +kernel⟩
lemma p84 : ((R2_reps.drop 109).take 2).all (fun c => !nopt 8 c) = true := p84_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p85_w : {_u : Unit // ((R2_reps.drop 111).take 1).all (fun c => !nopt 8 c) = true} := ⟨p84_w.1, by decide +kernel⟩
lemma p85 : ((R2_reps.drop 111).take 1).all (fun c => !nopt 8 c) = true := p85_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p86_w : {_u : Unit // ((R2_reps.drop 112).take 1).all (fun c => !nopt 8 c) = true} := ⟨p85_w.1, by decide +kernel⟩
lemma p86 : ((R2_reps.drop 112).take 1).all (fun c => !nopt 8 c) = true := p86_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p87_w : {_u : Unit // ((R2_reps.drop 113).take 2).all (fun c => !nopt 8 c) = true} := ⟨p86_w.1, by decide +kernel⟩
lemma p87 : ((R2_reps.drop 113).take 2).all (fun c => !nopt 8 c) = true := p87_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p88_w : {_u : Unit // ((R2_reps.drop 115).take 1).all (fun c => !nopt 8 c) = true} := ⟨p87_w.1, by decide +kernel⟩
lemma p88 : ((R2_reps.drop 115).take 1).all (fun c => !nopt 8 c) = true := p88_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p89_w : {_u : Unit // ((R2_reps.drop 116).take 1).all (fun c => !nopt 8 c) = true} := ⟨p88_w.1, by decide +kernel⟩
lemma p89 : ((R2_reps.drop 116).take 1).all (fun c => !nopt 8 c) = true := p89_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p90_w : {_u : Unit // ((R2_reps.drop 117).take 1).all (fun c => !nopt 8 c) = true} := ⟨p89_w.1, by decide +kernel⟩
lemma p90 : ((R2_reps.drop 117).take 1).all (fun c => !nopt 8 c) = true := p90_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p91_w : {_u : Unit // ((R2_reps.drop 118).take 1).all (fun c => !nopt 8 c) = true} := ⟨p90_w.1, by decide +kernel⟩
lemma p91 : ((R2_reps.drop 118).take 1).all (fun c => !nopt 8 c) = true := p91_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p92_w : {_u : Unit // ((R2_reps.drop 119).take 2).all (fun c => !nopt 8 c) = true} := ⟨p91_w.1, by decide +kernel⟩
lemma p92 : ((R2_reps.drop 119).take 2).all (fun c => !nopt 8 c) = true := p92_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p93_w : {_u : Unit // ((R2_reps.drop 121).take 1).all (fun c => !nopt 8 c) = true} := ⟨p92_w.1, by decide +kernel⟩
lemma p93 : ((R2_reps.drop 121).take 1).all (fun c => !nopt 8 c) = true := p93_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p94_w : {_u : Unit // ((R2_reps.drop 122).take 2).all (fun c => !nopt 8 c) = true} := ⟨p93_w.1, by decide +kernel⟩
lemma p94 : ((R2_reps.drop 122).take 2).all (fun c => !nopt 8 c) = true := p94_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p95_w : {_u : Unit // ((R2_reps.drop 124).take 1).all (fun c => !nopt 8 c) = true} := ⟨p94_w.1, by decide +kernel⟩
lemma p95 : ((R2_reps.drop 124).take 1).all (fun c => !nopt 8 c) = true := p95_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p96_w : {_u : Unit // ((R2_reps.drop 125).take 2).all (fun c => !nopt 8 c) = true} := ⟨p95_w.1, by decide +kernel⟩
lemma p96 : ((R2_reps.drop 125).take 2).all (fun c => !nopt 8 c) = true := p96_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p97_w : {_u : Unit // ((R2_reps.drop 127).take 2).all (fun c => !nopt 8 c) = true} := ⟨p96_w.1, by decide +kernel⟩
lemma p97 : ((R2_reps.drop 127).take 2).all (fun c => !nopt 8 c) = true := p97_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p98_w : {_u : Unit // ((R2_reps.drop 129).take 3).all (fun c => !nopt 8 c) = true} := ⟨p97_w.1, by decide +kernel⟩
lemma p98 : ((R2_reps.drop 129).take 3).all (fun c => !nopt 8 c) = true := p98_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p99_w : {_u : Unit // ((R2_reps.drop 132).take 3).all (fun c => !nopt 8 c) = true} := ⟨p98_w.1, by decide +kernel⟩
lemma p99 : ((R2_reps.drop 132).take 3).all (fun c => !nopt 8 c) = true := p99_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p100_w : {_u : Unit // ((R2_reps.drop 135).take 1).all (fun c => !nopt 8 c) = true} := ⟨p99_w.1, by decide +kernel⟩
lemma p100 : ((R2_reps.drop 135).take 1).all (fun c => !nopt 8 c) = true := p100_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p101_w : {_u : Unit // ((R2_reps.drop 136).take 1).all (fun c => !nopt 8 c) = true} := ⟨p100_w.1, by decide +kernel⟩
lemma p101 : ((R2_reps.drop 136).take 1).all (fun c => !nopt 8 c) = true := p101_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p102_w : {_u : Unit // ((R2_reps.drop 137).take 2).all (fun c => !nopt 8 c) = true} := ⟨p101_w.1, by decide +kernel⟩
lemma p102 : ((R2_reps.drop 137).take 2).all (fun c => !nopt 8 c) = true := p102_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p103_w : {_u : Unit // ((R2_reps.drop 139).take 1).all (fun c => !nopt 8 c) = true} := ⟨p102_w.1, by decide +kernel⟩
lemma p103 : ((R2_reps.drop 139).take 1).all (fun c => !nopt 8 c) = true := p103_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p104_w : {_u : Unit // ((R2_reps.drop 140).take 2).all (fun c => !nopt 8 c) = true} := ⟨p103_w.1, by decide +kernel⟩
lemma p104 : ((R2_reps.drop 140).take 2).all (fun c => !nopt 8 c) = true := p104_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p105_w : {_u : Unit // ((R2_reps.drop 142).take 1).all (fun c => !nopt 8 c) = true} := ⟨p104_w.1, by decide +kernel⟩
lemma p105 : ((R2_reps.drop 142).take 1).all (fun c => !nopt 8 c) = true := p105_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p106_w : {_u : Unit // ((R2_reps.drop 143).take 1).all (fun c => !nopt 8 c) = true} := ⟨p105_w.1, by decide +kernel⟩
lemma p106 : ((R2_reps.drop 143).take 1).all (fun c => !nopt 8 c) = true := p106_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p107_w : {_u : Unit // ((R2_reps.drop 144).take 1).all (fun c => !nopt 8 c) = true} := ⟨p106_w.1, by decide +kernel⟩
lemma p107 : ((R2_reps.drop 144).take 1).all (fun c => !nopt 8 c) = true := p107_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p108_w : {_u : Unit // ((R2_reps.drop 145).take 4).all (fun c => !nopt 8 c) = true} := ⟨p107_w.1, by decide +kernel⟩
lemma p108 : ((R2_reps.drop 145).take 4).all (fun c => !nopt 8 c) = true := p108_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p109_w : {_u : Unit // ((R2_reps.drop 149).take 4).all (fun c => !nopt 8 c) = true} := ⟨p108_w.1, by decide +kernel⟩
lemma p109 : ((R2_reps.drop 149).take 4).all (fun c => !nopt 8 c) = true := p109_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p110_w : {_u : Unit // ((R2_reps.drop 153).take 2).all (fun c => !nopt 8 c) = true} := ⟨p109_w.1, by decide +kernel⟩
lemma p110 : ((R2_reps.drop 153).take 2).all (fun c => !nopt 8 c) = true := p110_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p111_w : {_u : Unit // ((R2_reps.drop 155).take 1).all (fun c => !nopt 8 c) = true} := ⟨p110_w.1, by decide +kernel⟩
lemma p111 : ((R2_reps.drop 155).take 1).all (fun c => !nopt 8 c) = true := p111_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p112_w : {_u : Unit // ((R2_reps.drop 156).take 1).all (fun c => !nopt 8 c) = true} := ⟨p111_w.1, by decide +kernel⟩
lemma p112 : ((R2_reps.drop 156).take 1).all (fun c => !nopt 8 c) = true := p112_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p113_w : {_u : Unit // ((R2_reps.drop 157).take 1).all (fun c => !nopt 8 c) = true} := ⟨p112_w.1, by decide +kernel⟩
lemma p113 : ((R2_reps.drop 157).take 1).all (fun c => !nopt 8 c) = true := p113_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p114_w : {_u : Unit // ((R2_reps.drop 158).take 2).all (fun c => !nopt 8 c) = true} := ⟨p113_w.1, by decide +kernel⟩
lemma p114 : ((R2_reps.drop 158).take 2).all (fun c => !nopt 8 c) = true := p114_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p115_w : {_u : Unit // ((R2_reps.drop 160).take 2).all (fun c => !nopt 8 c) = true} := ⟨p114_w.1, by decide +kernel⟩
lemma p115 : ((R2_reps.drop 160).take 2).all (fun c => !nopt 8 c) = true := p115_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p116_w : {_u : Unit // ((R2_reps.drop 162).take 2).all (fun c => !nopt 8 c) = true} := ⟨p115_w.1, by decide +kernel⟩
lemma p116 : ((R2_reps.drop 162).take 2).all (fun c => !nopt 8 c) = true := p116_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p117_w : {_u : Unit // ((R2_reps.drop 164).take 1).all (fun c => !nopt 8 c) = true} := ⟨p116_w.1, by decide +kernel⟩
lemma p117 : ((R2_reps.drop 164).take 1).all (fun c => !nopt 8 c) = true := p117_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p118_w : {_u : Unit // ((R2_reps.drop 165).take 2).all (fun c => !nopt 8 c) = true} := ⟨p117_w.1, by decide +kernel⟩
lemma p118 : ((R2_reps.drop 165).take 2).all (fun c => !nopt 8 c) = true := p118_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p119_w : {_u : Unit // (R2_reps.drop 167).all (fun c => !nopt 8 c) = true} := ⟨p118_w.1, by decide +kernel⟩
lemma p119 : (R2_reps.drop 167).all (fun c => !nopt 8 c) = true := p119_w.2
lemma tail_119 : (R2_reps.drop 167).all (fun c => !nopt 8 c) = true := p119
lemma tail_118 : (R2_reps.drop 165).all (fun c => !nopt 8 c) = true := all_next R2_reps (fun c => !nopt 8 c) 165 2 p118 tail_119
lemma tail_117 : (R2_reps.drop 164).all (fun c => !nopt 8 c) = true := all_next R2_reps (fun c => !nopt 8 c) 164 1 p117 tail_118
lemma tail_116 : (R2_reps.drop 162).all (fun c => !nopt 8 c) = true := all_next R2_reps (fun c => !nopt 8 c) 162 2 p116 tail_117
lemma tail_115 : (R2_reps.drop 160).all (fun c => !nopt 8 c) = true := all_next R2_reps (fun c => !nopt 8 c) 160 2 p115 tail_116
lemma tail_114 : (R2_reps.drop 158).all (fun c => !nopt 8 c) = true := all_next R2_reps (fun c => !nopt 8 c) 158 2 p114 tail_115
lemma tail_113 : (R2_reps.drop 157).all (fun c => !nopt 8 c) = true := all_next R2_reps (fun c => !nopt 8 c) 157 1 p113 tail_114
lemma tail_112 : (R2_reps.drop 156).all (fun c => !nopt 8 c) = true := all_next R2_reps (fun c => !nopt 8 c) 156 1 p112 tail_113
lemma tail_111 : (R2_reps.drop 155).all (fun c => !nopt 8 c) = true := all_next R2_reps (fun c => !nopt 8 c) 155 1 p111 tail_112
lemma tail_110 : (R2_reps.drop 153).all (fun c => !nopt 8 c) = true := all_next R2_reps (fun c => !nopt 8 c) 153 2 p110 tail_111
lemma tail_109 : (R2_reps.drop 149).all (fun c => !nopt 8 c) = true := all_next R2_reps (fun c => !nopt 8 c) 149 4 p109 tail_110
lemma tail_108 : (R2_reps.drop 145).all (fun c => !nopt 8 c) = true := all_next R2_reps (fun c => !nopt 8 c) 145 4 p108 tail_109
lemma tail_107 : (R2_reps.drop 144).all (fun c => !nopt 8 c) = true := all_next R2_reps (fun c => !nopt 8 c) 144 1 p107 tail_108
lemma tail_106 : (R2_reps.drop 143).all (fun c => !nopt 8 c) = true := all_next R2_reps (fun c => !nopt 8 c) 143 1 p106 tail_107
lemma tail_105 : (R2_reps.drop 142).all (fun c => !nopt 8 c) = true := all_next R2_reps (fun c => !nopt 8 c) 142 1 p105 tail_106
lemma tail_104 : (R2_reps.drop 140).all (fun c => !nopt 8 c) = true := all_next R2_reps (fun c => !nopt 8 c) 140 2 p104 tail_105
lemma tail_103 : (R2_reps.drop 139).all (fun c => !nopt 8 c) = true := all_next R2_reps (fun c => !nopt 8 c) 139 1 p103 tail_104
lemma tail_102 : (R2_reps.drop 137).all (fun c => !nopt 8 c) = true := all_next R2_reps (fun c => !nopt 8 c) 137 2 p102 tail_103
lemma tail_101 : (R2_reps.drop 136).all (fun c => !nopt 8 c) = true := all_next R2_reps (fun c => !nopt 8 c) 136 1 p101 tail_102
lemma tail_100 : (R2_reps.drop 135).all (fun c => !nopt 8 c) = true := all_next R2_reps (fun c => !nopt 8 c) 135 1 p100 tail_101
lemma tail_99 : (R2_reps.drop 132).all (fun c => !nopt 8 c) = true := all_next R2_reps (fun c => !nopt 8 c) 132 3 p99 tail_100
lemma tail_98 : (R2_reps.drop 129).all (fun c => !nopt 8 c) = true := all_next R2_reps (fun c => !nopt 8 c) 129 3 p98 tail_99
lemma tail_97 : (R2_reps.drop 127).all (fun c => !nopt 8 c) = true := all_next R2_reps (fun c => !nopt 8 c) 127 2 p97 tail_98
lemma tail_96 : (R2_reps.drop 125).all (fun c => !nopt 8 c) = true := all_next R2_reps (fun c => !nopt 8 c) 125 2 p96 tail_97
lemma tail_95 : (R2_reps.drop 124).all (fun c => !nopt 8 c) = true := all_next R2_reps (fun c => !nopt 8 c) 124 1 p95 tail_96
lemma tail_94 : (R2_reps.drop 122).all (fun c => !nopt 8 c) = true := all_next R2_reps (fun c => !nopt 8 c) 122 2 p94 tail_95
lemma tail_93 : (R2_reps.drop 121).all (fun c => !nopt 8 c) = true := all_next R2_reps (fun c => !nopt 8 c) 121 1 p93 tail_94
lemma tail_92 : (R2_reps.drop 119).all (fun c => !nopt 8 c) = true := all_next R2_reps (fun c => !nopt 8 c) 119 2 p92 tail_93
lemma tail_91 : (R2_reps.drop 118).all (fun c => !nopt 8 c) = true := all_next R2_reps (fun c => !nopt 8 c) 118 1 p91 tail_92
lemma tail_90 : (R2_reps.drop 117).all (fun c => !nopt 8 c) = true := all_next R2_reps (fun c => !nopt 8 c) 117 1 p90 tail_91
lemma tail_89 : (R2_reps.drop 116).all (fun c => !nopt 8 c) = true := all_next R2_reps (fun c => !nopt 8 c) 116 1 p89 tail_90
lemma tail_88 : (R2_reps.drop 115).all (fun c => !nopt 8 c) = true := all_next R2_reps (fun c => !nopt 8 c) 115 1 p88 tail_89
lemma tail_87 : (R2_reps.drop 113).all (fun c => !nopt 8 c) = true := all_next R2_reps (fun c => !nopt 8 c) 113 2 p87 tail_88
lemma tail_86 : (R2_reps.drop 112).all (fun c => !nopt 8 c) = true := all_next R2_reps (fun c => !nopt 8 c) 112 1 p86 tail_87
lemma tail_85 : (R2_reps.drop 111).all (fun c => !nopt 8 c) = true := all_next R2_reps (fun c => !nopt 8 c) 111 1 p85 tail_86
lemma tail_84 : (R2_reps.drop 109).all (fun c => !nopt 8 c) = true := all_next R2_reps (fun c => !nopt 8 c) 109 2 p84 tail_85
lemma tail_83 : (R2_reps.drop 108).all (fun c => !nopt 8 c) = true := all_next R2_reps (fun c => !nopt 8 c) 108 1 p83 tail_84
lemma tail_82 : (R2_reps.drop 106).all (fun c => !nopt 8 c) = true := all_next R2_reps (fun c => !nopt 8 c) 106 2 p82 tail_83
lemma tail_81 : (R2_reps.drop 104).all (fun c => !nopt 8 c) = true := all_next R2_reps (fun c => !nopt 8 c) 104 2 p81 tail_82
lemma tail_80 : (R2_reps.drop 102).all (fun c => !nopt 8 c) = true := all_next R2_reps (fun c => !nopt 8 c) 102 2 p80 tail_81
lemma tail_79 : (R2_reps.drop 101).all (fun c => !nopt 8 c) = true := all_next R2_reps (fun c => !nopt 8 c) 101 1 p79 tail_80
lemma tail_78 : (R2_reps.drop 99).all (fun c => !nopt 8 c) = true := all_next R2_reps (fun c => !nopt 8 c) 99 2 p78 tail_79
lemma tail_77 : (R2_reps.drop 98).all (fun c => !nopt 8 c) = true := all_next R2_reps (fun c => !nopt 8 c) 98 1 p77 tail_78
lemma tail_76 : (R2_reps.drop 97).all (fun c => !nopt 8 c) = true := all_next R2_reps (fun c => !nopt 8 c) 97 1 p76 tail_77
lemma tail_75 : (R2_reps.drop 96).all (fun c => !nopt 8 c) = true := all_next R2_reps (fun c => !nopt 8 c) 96 1 p75 tail_76
lemma tail_74 : (R2_reps.drop 95).all (fun c => !nopt 8 c) = true := all_next R2_reps (fun c => !nopt 8 c) 95 1 p74 tail_75
lemma tail_73 : (R2_reps.drop 94).all (fun c => !nopt 8 c) = true := all_next R2_reps (fun c => !nopt 8 c) 94 1 p73 tail_74
lemma tail_72 : (R2_reps.drop 93).all (fun c => !nopt 8 c) = true := all_next R2_reps (fun c => !nopt 8 c) 93 1 p72 tail_73
lemma tail_71 : (R2_reps.drop 92).all (fun c => !nopt 8 c) = true := all_next R2_reps (fun c => !nopt 8 c) 92 1 p71 tail_72
lemma tail_70 : (R2_reps.drop 90).all (fun c => !nopt 8 c) = true := all_next R2_reps (fun c => !nopt 8 c) 90 2 p70 tail_71
lemma tail_69 : (R2_reps.drop 89).all (fun c => !nopt 8 c) = true := all_next R2_reps (fun c => !nopt 8 c) 89 1 p69 tail_70
lemma tail_68 : (R2_reps.drop 88).all (fun c => !nopt 8 c) = true := all_next R2_reps (fun c => !nopt 8 c) 88 1 p68 tail_69
lemma tail_67 : (R2_reps.drop 87).all (fun c => !nopt 8 c) = true := all_next R2_reps (fun c => !nopt 8 c) 87 1 p67 tail_68
lemma tail_66 : (R2_reps.drop 86).all (fun c => !nopt 8 c) = true := all_next R2_reps (fun c => !nopt 8 c) 86 1 p66 tail_67
lemma tail_65 : (R2_reps.drop 85).all (fun c => !nopt 8 c) = true := all_next R2_reps (fun c => !nopt 8 c) 85 1 p65 tail_66
lemma tail_64 : (R2_reps.drop 84).all (fun c => !nopt 8 c) = true := all_next R2_reps (fun c => !nopt 8 c) 84 1 p64 tail_65
lemma tail_63 : (R2_reps.drop 83).all (fun c => !nopt 8 c) = true := all_next R2_reps (fun c => !nopt 8 c) 83 1 p63 tail_64
lemma tail_62 : (R2_reps.drop 82).all (fun c => !nopt 8 c) = true := all_next R2_reps (fun c => !nopt 8 c) 82 1 p62 tail_63
lemma tail_61 : (R2_reps.drop 81).all (fun c => !nopt 8 c) = true := all_next R2_reps (fun c => !nopt 8 c) 81 1 p61 tail_62
lemma tail_60 : (R2_reps.drop 80).all (fun c => !nopt 8 c) = true := all_next R2_reps (fun c => !nopt 8 c) 80 1 p60 tail_61
lemma tail_59 : (R2_reps.drop 79).all (fun c => !nopt 8 c) = true := all_next R2_reps (fun c => !nopt 8 c) 79 1 p59 tail_60
lemma tail_58 : (R2_reps.drop 78).all (fun c => !nopt 8 c) = true := all_next R2_reps (fun c => !nopt 8 c) 78 1 p58 tail_59
lemma tail_57 : (R2_reps.drop 77).all (fun c => !nopt 8 c) = true := all_next R2_reps (fun c => !nopt 8 c) 77 1 p57 tail_58
lemma tail_56 : (R2_reps.drop 76).all (fun c => !nopt 8 c) = true := all_next R2_reps (fun c => !nopt 8 c) 76 1 p56 tail_57
lemma tail_55 : (R2_reps.drop 74).all (fun c => !nopt 8 c) = true := all_next R2_reps (fun c => !nopt 8 c) 74 2 p55 tail_56
lemma tail_54 : (R2_reps.drop 72).all (fun c => !nopt 8 c) = true := all_next R2_reps (fun c => !nopt 8 c) 72 2 p54 tail_55
lemma tail_53 : (R2_reps.drop 70).all (fun c => !nopt 8 c) = true := all_next R2_reps (fun c => !nopt 8 c) 70 2 p53 tail_54
lemma tail_52 : (R2_reps.drop 69).all (fun c => !nopt 8 c) = true := all_next R2_reps (fun c => !nopt 8 c) 69 1 p52 tail_53
lemma tail_51 : (R2_reps.drop 67).all (fun c => !nopt 8 c) = true := all_next R2_reps (fun c => !nopt 8 c) 67 2 p51 tail_52
lemma tail_50 : (R2_reps.drop 65).all (fun c => !nopt 8 c) = true := all_next R2_reps (fun c => !nopt 8 c) 65 2 p50 tail_51
lemma tail_49 : (R2_reps.drop 63).all (fun c => !nopt 8 c) = true := all_next R2_reps (fun c => !nopt 8 c) 63 2 p49 tail_50
lemma tail_48 : (R2_reps.drop 62).all (fun c => !nopt 8 c) = true := all_next R2_reps (fun c => !nopt 8 c) 62 1 p48 tail_49
lemma tail_47 : (R2_reps.drop 61).all (fun c => !nopt 8 c) = true := all_next R2_reps (fun c => !nopt 8 c) 61 1 p47 tail_48
lemma tail_46 : (R2_reps.drop 59).all (fun c => !nopt 8 c) = true := all_next R2_reps (fun c => !nopt 8 c) 59 2 p46 tail_47
lemma tail_45 : (R2_reps.drop 58).all (fun c => !nopt 8 c) = true := all_next R2_reps (fun c => !nopt 8 c) 58 1 p45 tail_46
lemma tail_44 : (R2_reps.drop 57).all (fun c => !nopt 8 c) = true := all_next R2_reps (fun c => !nopt 8 c) 57 1 p44 tail_45
lemma tail_43 : (R2_reps.drop 56).all (fun c => !nopt 8 c) = true := all_next R2_reps (fun c => !nopt 8 c) 56 1 p43 tail_44
lemma tail_42 : (R2_reps.drop 55).all (fun c => !nopt 8 c) = true := all_next R2_reps (fun c => !nopt 8 c) 55 1 p42 tail_43
lemma tail_41 : (R2_reps.drop 54).all (fun c => !nopt 8 c) = true := all_next R2_reps (fun c => !nopt 8 c) 54 1 p41 tail_42
lemma tail_40 : (R2_reps.drop 51).all (fun c => !nopt 8 c) = true := all_next R2_reps (fun c => !nopt 8 c) 51 3 p40 tail_41
lemma tail_39 : (R2_reps.drop 50).all (fun c => !nopt 8 c) = true := all_next R2_reps (fun c => !nopt 8 c) 50 1 p39 tail_40
lemma tail_38 : (R2_reps.drop 49).all (fun c => !nopt 8 c) = true := all_next R2_reps (fun c => !nopt 8 c) 49 1 p38 tail_39
lemma tail_37 : (R2_reps.drop 47).all (fun c => !nopt 8 c) = true := all_next R2_reps (fun c => !nopt 8 c) 47 2 p37 tail_38
lemma tail_36 : (R2_reps.drop 46).all (fun c => !nopt 8 c) = true := all_next R2_reps (fun c => !nopt 8 c) 46 1 p36 tail_37
lemma tail_35 : (R2_reps.drop 45).all (fun c => !nopt 8 c) = true := all_next R2_reps (fun c => !nopt 8 c) 45 1 p35 tail_36
lemma tail_34 : (R2_reps.drop 44).all (fun c => !nopt 8 c) = true := all_next R2_reps (fun c => !nopt 8 c) 44 1 p34 tail_35
lemma tail_33 : (R2_reps.drop 43).all (fun c => !nopt 8 c) = true := all_next R2_reps (fun c => !nopt 8 c) 43 1 p33 tail_34
lemma tail_32 : (R2_reps.drop 42).all (fun c => !nopt 8 c) = true := all_next R2_reps (fun c => !nopt 8 c) 42 1 p32 tail_33
lemma tail_31 : (R2_reps.drop 41).all (fun c => !nopt 8 c) = true := all_next R2_reps (fun c => !nopt 8 c) 41 1 p31 tail_32
lemma tail_30 : (R2_reps.drop 40).all (fun c => !nopt 8 c) = true := all_next R2_reps (fun c => !nopt 8 c) 40 1 p30 tail_31
lemma tail_29 : (R2_reps.drop 38).all (fun c => !nopt 8 c) = true := all_next R2_reps (fun c => !nopt 8 c) 38 2 p29 tail_30
lemma tail_28 : (R2_reps.drop 37).all (fun c => !nopt 8 c) = true := all_next R2_reps (fun c => !nopt 8 c) 37 1 p28 tail_29
lemma tail_27 : (R2_reps.drop 35).all (fun c => !nopt 8 c) = true := all_next R2_reps (fun c => !nopt 8 c) 35 2 p27 tail_28
lemma tail_26 : (R2_reps.drop 32).all (fun c => !nopt 8 c) = true := all_next R2_reps (fun c => !nopt 8 c) 32 3 p26 tail_27
lemma tail_25 : (R2_reps.drop 31).all (fun c => !nopt 8 c) = true := all_next R2_reps (fun c => !nopt 8 c) 31 1 p25 tail_26
lemma tail_24 : (R2_reps.drop 28).all (fun c => !nopt 8 c) = true := all_next R2_reps (fun c => !nopt 8 c) 28 3 p24 tail_25
lemma tail_23 : (R2_reps.drop 26).all (fun c => !nopt 8 c) = true := all_next R2_reps (fun c => !nopt 8 c) 26 2 p23 tail_24
lemma tail_22 : (R2_reps.drop 24).all (fun c => !nopt 8 c) = true := all_next R2_reps (fun c => !nopt 8 c) 24 2 p22 tail_23
lemma tail_21 : (R2_reps.drop 23).all (fun c => !nopt 8 c) = true := all_next R2_reps (fun c => !nopt 8 c) 23 1 p21 tail_22
lemma tail_20 : (R2_reps.drop 22).all (fun c => !nopt 8 c) = true := all_next R2_reps (fun c => !nopt 8 c) 22 1 p20 tail_21
lemma tail_19 : (R2_reps.drop 20).all (fun c => !nopt 8 c) = true := all_next R2_reps (fun c => !nopt 8 c) 20 2 p19 tail_20
lemma tail_18 : (R2_reps.drop 19).all (fun c => !nopt 8 c) = true := all_next R2_reps (fun c => !nopt 8 c) 19 1 p18 tail_19
lemma tail_17 : (R2_reps.drop 18).all (fun c => !nopt 8 c) = true := all_next R2_reps (fun c => !nopt 8 c) 18 1 p17 tail_18
lemma tail_16 : (R2_reps.drop 17).all (fun c => !nopt 8 c) = true := all_next R2_reps (fun c => !nopt 8 c) 17 1 p16 tail_17
lemma tail_15 : (R2_reps.drop 16).all (fun c => !nopt 8 c) = true := all_next R2_reps (fun c => !nopt 8 c) 16 1 p15 tail_16
lemma tail_14 : (R2_reps.drop 14).all (fun c => !nopt 8 c) = true := all_next R2_reps (fun c => !nopt 8 c) 14 2 p14 tail_15
lemma tail_13 : (R2_reps.drop 13).all (fun c => !nopt 8 c) = true := all_next R2_reps (fun c => !nopt 8 c) 13 1 p13 tail_14
lemma tail_12 : (R2_reps.drop 12).all (fun c => !nopt 8 c) = true := all_next R2_reps (fun c => !nopt 8 c) 12 1 p12 tail_13
lemma tail_11 : (R2_reps.drop 11).all (fun c => !nopt 8 c) = true := all_next R2_reps (fun c => !nopt 8 c) 11 1 p11 tail_12
lemma tail_10 : (R2_reps.drop 10).all (fun c => !nopt 8 c) = true := all_next R2_reps (fun c => !nopt 8 c) 10 1 p10 tail_11
lemma tail_9 : (R2_reps.drop 9).all (fun c => !nopt 8 c) = true := all_next R2_reps (fun c => !nopt 8 c) 9 1 p9 tail_10
lemma tail_8 : (R2_reps.drop 8).all (fun c => !nopt 8 c) = true := all_next R2_reps (fun c => !nopt 8 c) 8 1 p8 tail_9
lemma tail_7 : (R2_reps.drop 7).all (fun c => !nopt 8 c) = true := all_next R2_reps (fun c => !nopt 8 c) 7 1 p7 tail_8
lemma tail_6 : (R2_reps.drop 6).all (fun c => !nopt 8 c) = true := all_next R2_reps (fun c => !nopt 8 c) 6 1 p6 tail_7
lemma tail_5 : (R2_reps.drop 5).all (fun c => !nopt 8 c) = true := all_next R2_reps (fun c => !nopt 8 c) 5 1 p5 tail_6
lemma tail_4 : (R2_reps.drop 4).all (fun c => !nopt 8 c) = true := all_next R2_reps (fun c => !nopt 8 c) 4 1 p4 tail_5
lemma tail_3 : (R2_reps.drop 3).all (fun c => !nopt 8 c) = true := all_next R2_reps (fun c => !nopt 8 c) 3 1 p3 tail_4
lemma tail_2 : (R2_reps.drop 2).all (fun c => !nopt 8 c) = true := all_next R2_reps (fun c => !nopt 8 c) 2 1 p2 tail_3
lemma tail_1 : (R2_reps.drop 1).all (fun c => !nopt 8 c) = true := all_next R2_reps (fun c => !nopt 8 c) 1 1 p1 tail_2
lemma leaf_ok : R2_reps.all (fun c => !nopt 8 c) = true := all_first R2_reps (fun c => !nopt 8 c) 1 (by simpa using p0) tail_1
lemma r2_no_live : ∀ r ∈ btToList R2_bt, r.Nodup → ¬ live bopP uopP M60 8 r.toFinset := by
  intro r hr hnd hlive; have h1 := nopt_complete 8 r hnd hlive
  have h2 := List.all_eq_true.mp leaf_ok r hr; rw [h1] at h2; exact Bool.noConfusion h2
lemma r1_no_live : ∀ r ∈ btToList R1_bt, r.Nodup → ¬ live bopP uopP M60 9 r.toFinset :=
  aut_step_no_live (k := 7) ng1 hAUTS hBnd2 hCov2 r2_no_live
lemma roots_no_live : ∀ l ∈ ROOTS, l.Nodup → ¬ live bopP uopP M60 10 l.toFinset :=
  aut_step_no_live (k := 8) ng0 hAUTS hBnd1 hCov1 r1_no_live

theorem refute_core (C : Circuit) (hF : ∀ g ∈ C.gates, okGateN g) (hs : C.size ≤ 10)
    (hrep : PEqualNP.Represents.Represents (fun u v : Fin 5 => (18399759 : ℕ).testBit (5 * u.val + v.val)) C) : False := by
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
end PEqualNP.Outside.L_meta_65163

theorem PEqualNP.Outside.L_meta_65163 : (¬ (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18399759 (5 * i.val + j.val)) C)) := by
  rintro ⟨C, hC, _, hs, hrep⟩
  exact PEqualNP.Outside.L_meta_65163.refute_core C (fun g hg => by obtain ⟨hop, hl⟩ := hC g hg; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop; exact ⟨by rcases hop with h | h <;> simp [h], hl, fun _ => by rcases hop with h | h <;> simp [h]⟩) hs hrep
