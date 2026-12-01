import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_124004__k11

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

def P : ℕ := 128
def M60 : ℕ := 340282366920938463463374607431768211455
def P60 : ℕ := 340282366920938463463374607431768211456
def M2 : ℕ := 115792089237316195423570985008687907853269984665640564039457584007913129639935
def NGOAL : ℕ := 115792089237316195423570985008687907852929702298719625575994209400481361428480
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

def rows2P : List (Fin 5 × Fin 5) := [(0,0),(0,0),(0,3),(0,3),(0,3),(1,0),(1,4),(4,4),(0,1),(0,2),(0,1),(0,2),(0,1),(0,2),(0,3),(0,3),(2,0),(3,0),(2,1),(3,2),(2,4),(3,4),(4,1),(4,2),(1,0),(1,4),(4,4),(4,4),(1,0),(1,0),(1,4),(1,4),(2,0),(3,0),(2,0),(3,0),(2,1),(3,2),(2,1),(3,2),(2,1),(3,2),(2,4),(3,4),(2,4),(3,4),(4,1),(4,2),(4,1),(4,2),(4,1),(4,2),(0,0),(0,0),(0,3),(1,0),(1,0),(1,4),(1,4),(4,4),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,1),(0,2),(0,1),(0,2),(0,1),(0,2),(0,1),(0,2),(0,1),(0,2),(0,1),(0,2),(0,1),(0,2),(0,3),(0,3),(0,3),(0,3),(1,0),(1,0),(1,0),(1,0),(1,4),(1,4),(1,4),(1,4),(2,0),(3,0),(2,0),(3,0),(2,0),(3,0),(2,0),(3,0),(2,0),(3,0),(2,0),(3,0),(2,0),(3,0),(2,1),(3,2),(2,1),(3,2),(2,1),(3,2),(2,1),(3,2),(2,1),(3,2),(2,1),(3,2),(2,4),(3,4),(2,4),(3,4),(2,4),(3,4),(2,4),(3,4),(2,4),(3,4),(0,4),(4,0),(0,4),(1,3),(4,3),(1,3),(0,4),(0,4),(0,4),(0,4),(1,1),(1,2),(3,1),(2,2),(2,3),(3,3),(2,2),(3,1),(1,1),(1,2),(0,4),(0,4),(1,1),(1,2),(4,0),(1,3),(4,0),(4,3),(1,1),(1,2),(1,1),(1,2),(2,3),(3,3),(4,0),(4,0),(2,2),(3,1),(2,3),(3,3),(3,1),(2,2),(2,2),(3,1),(2,3),(3,3),(3,1),(2,2),(4,0),(4,0),(4,3),(4,3),(1,3),(4,3),(4,0),(0,4),(4,3),(4,0),(4,3),(1,3),(1,1),(1,2),(2,2),(3,1),(2,3),(3,3),(1,2),(1,1),(1,3),(1,3),(2,2),(3,1),(2,3),(3,3),(3,3),(2,3),(4,0),(4,0),(4,3),(4,3),(1,1),(1,2),(2,2),(3,1),(2,2),(3,1),(2,3),(3,3),(2,2),(3,1),(2,3),(3,3),(0,4),(0,4),(1,1),(1,2),(1,2),(1,1),(1,3),(1,3),(3,1),(2,2),(3,3),(2,3),(4,3),(4,3),(0,4),(0,4),(1,2),(1,1),(1,3),(1,3),(3,3),(2,3),(4,0),(4,0),(4,3),(4,3),(1,1),(1,2),(1,2),(1,1),(1,3),(1,3),(3,1),(2,2),(3,3),(2,3)]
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

def INP2P : List ℕ := [0xc003000000000800000003003c500000000000ffffff07000000000ff1f,0xc003000000000800000003003c5ffc000000f0000000e003c00ce3000c0,0xc0000000030000243000c05000002000003fff0f00003f1b0000f31030023,0x3c03000000f000076f000c0d0000120000000000000000080fc0000cc00080,0xfc0f00fc003003c38100000f2cc0c28000000000ff0000007800000f3000060,0x1240201242290088900049205046140000155400000055540005415000441500,0x218010218116004460008610a0892800002aa8000000aaa8000a82a000882a00,0x500100500aa80682800069a200029000aaaaaaaaa000000000002aaa002a0000,0xa00200a005540941400096510001600055555555500000000000155500150000,0xcc33c3cc0cc0cf330d3c30c30a00c03800000000000f0000004000000000c01c]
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
lemma hGOAL_eq : enc (rows2P.map (fun p => (23776815 : ℕ).testBit (5 * p.1.val + p.2.val))) = M60 := by decide +kernel

def w0 : ℕ := 0xf0000004000000000c01c
def w1 : ℕ := 0x155400000000000000015000040000
def w2 : ℕ := 0xc003000000000800000003003c500000000000000000000000000000000
def w3 : ℕ := 0xc003000000000800000003003c500000000000ffffff07000000000ff1f
def w4 : ℕ := 0xc003000000000800000003003c5ffc000000f0000000e003c00ce3000c0
def w5 : ℕ := 0xc003000000000800000003003c5ffc000000f0ffffffe703c00ce30ffdf
def w6 : ℕ := 0xc0000000030000243000c05000002000003fff0f00003f1b0000f31030023
def w7 : ℕ := 0xc0c003000300002c3000c053003c7000003fff0fffffff1f0000f3103ff3f
def w8 : ℕ := 0xc0c003000300002c3000c053003c7ffc003fffff00003ffb03c0fff3300e3
def w9 : ℕ := 0x3c03000000f000076f000c0d0000120000000000000000080fc0000cc00080
def w10 : ℕ := 0x3c03000000f000076f000c0d000012000003fff0f00003f9bfc00f3dc300a3
def w11 : ℕ := 0x3c0f003000f00007ef000c0d3003d700000000000ffffff87fc0000cc0ff9f
def w12 : ℕ := 0x3c0f003000f00007ef000c0d3003d7ffc000000f0000000e0ffc00cef000c0
def w13 : ℕ := 0x18010018002000420000000a088080000000000000000000000000000000000
def w14 : ℕ := 0xfc0f00fc003003c38100000f2cc0c28000000000ff0000007800000f3000060
def w15 : ℕ := 0xfc0fc0ff003003c38900000f2fc0fed000000000ffffffff7f00000f300ff7f
def w16 : ℕ := 0xfc0fc0ff003003c38900000f2fc0fedffc000000ff000000f803c00ff3000e0
def w17 : ℕ := 0xfccf00fc003303c3a53000cf7cc0c2a000003fffff00003f7b0000ff3030063
def w18 : ℕ := 0xffcf30fc003f03c3f7f000cffcc0c3a000000000ff000000f8fc000ffc000e0
def w19 : ℕ := 0x1240201242290088900049205046140000155400000055540005415000441500
def w20 : ℕ := 0x12402c127229008890804920507617c500155400000ffffff07541500044ff1f
def w21 : ℕ := 0x12402c127229008890804920507617c5ffd554000f0055540e057d50ce7415c0
def w22 : ℕ := 0x124c2012422930889243492c55461402001557fff0f05557f1b5415f31471523
def w23 : ℕ := 0x127c23124229f088976f492c5d4614120015540000005554080fc1500cc41580
def w24 : ℕ := 0x1fc0f01fc22b00bcb8104920f2ce1c28001554000ff0555407854150f3441560
def w25 : ℕ := 0x218010218116004460008610a0892800002aa8000000aaa8000a82a000882a00
def w26 : ℕ := 0x21801c21b116004460808610a0b92bc5002aa800000ffffff07a82a00088ff1f
def w27 : ℕ := 0x21801c21b116004460808610a0b92bc5ffeaa8000f00aaa80e0abea0ceb82ac0
def w28 : ℕ := 0x218c1021811630446243861ca5892802002aabfff0f0aaabf1ba82af318b2a23
def w29 : ℕ := 0x21bc13218116f044676f861cad892812002aa8000000aaa8080fc2a00cc82a80
def w30 : ℕ := 0x2fc0f02fc117007c78108610f2cd2c28002aa8000ff0aaa8078a82a0f3882a60
def w31 : ℕ := 0x33c03033c33f00ccf000cf30f0cf3c00003ffc000000fffc000fc3f000cc3f00
def w32 : ℕ := 0x33cc3c33f33f30ccf2c3cf3cf5ff3fc7fffffffffff0ffffffbfffffffff3fe3
def w33 : ℕ := 0x500100500aa80682800069a200029000aaaaaaaaa000000000002aaa002a0000
def w34 : ℕ := 0x50010c503aa80682808069a2003293c5aaaaaaaaa00ffffff0702aaa002aff1f
def w35 : ℕ := 0x50010c503aa80682808069a2003293c5ffeaaaaaaf0000000e003eaace3a00c0
def w36 : ℕ := 0x500d00500aa83682824369ae05029002aaaaabfff0f00003f1b02aaf312b0023
def w37 : ℕ := 0x503d03500aa8f682876f69ae0d029012aaaaaaaaa0000000080feaaa0cea0080
def w38 : ℕ := 0x524120524aa9068a900069a250469400aabffeaaa000555400056bfa006e1500
def w39 : ℕ := 0x5fc1f05fcaab06beb81069a2f2ce9c28aaaaaaaaaff0000007802aaaf32a0060
def w40 : ℕ := 0x5ffdff5ffaabf6bebfff69aefffe9fffaaaaaaaaafffffffffffeaaaffeaffff
def w41 : ℕ := 0x718110718bbe06c6e000efb2a08bb800aaaaaaaaa000aaa8000aaaaa00aa2a00
def w42 : ℕ := 0xa00200a005540941400096510001600055555555500000000000155500150000
def w43 : ℕ := 0xa0020ca03554094140809651003163c555555555500ffffff07015550015ff1f
def w44 : ℕ := 0xa0020ca03554094140809651003163c5ffd555555f0000000e003d55ce3500c0
def w45 : ℕ := 0xa00e00a0055439414243965d05016002555557fff0f00003f1b0155f31170023
def w46 : ℕ := 0xa03e03a00554f941476f965d0d0160125555555550000000080fd5550cd50080
def w47 : ℕ := 0xa18210a18556094560009651a0896800557ffd555000aaa8000a97f5009d2a00
def w48 : ℕ := 0xafc2f0afc557097d78109651f2cd6c28555555555ff0000007801555f3150060
def w49 : ℕ := 0xaffeffaff557f97d7fff965dfffd6fff555555555fffffffffffd555ffd5ffff
def w50 : ℕ := 0xb24220b2477d09c9d000df715047740055555555500055540005555500551500
def w51 : ℕ := 0xcc33c3cc0cc0cf330d3c30c30a00c03800000000000f0000004000000000c01c
def w52 : ℕ := 0xcc33cfcc3cc0cf330dbc30c30a30c3fd00000000000ffffff07000000000ff1f
def w53 : ℕ := 0xcc33cfcc3cc0cf330dbc30c30a30c3fdffc000000f0f00000e403c00ce30c0dc
def w54 : ℕ := 0xcc3fc3cc0cc0ff330f7f30cf0f00c03a00000000000f0000084fc0000cc0c09c
def w55 : ℕ := 0xcc3fc3cc0cc0ff330f7f30cf0f00c03a000003fff0ff0003f1f0000f3103c03f
def w56 : ℕ := 0xcff3f3cfccc3cf3f3d3c30c3facccc38000000000fff000007c00000f300c07c
def w57 : ℕ := 0xdc33c3dc0ee8cfb38d3c79e30a02d038aaaaaaaaa00f000000402aaa002ac01c
def w58 : ℕ := 0xde73e3de4ee9cfbb9d3c79e35a46d43800155400000f5554004541500044d51c
def w59 : ℕ := 0xde7fefde7ee9ffbb9fff79ef5f76d7ffffd557ffffff5557fff57d5fff77d5ff
def w60 : ℕ := 0xec33c3ec0dd4cf734d3cb6d30a01e03855555555500f0000004015550015c01c
def w61 : ℕ := 0xedb3d3ed8dd6cf776d3cb6d3aa89e838002aa800000faaa8004a82a00088ea1c
def w62 : ℕ := 0xedbfdfedbdd6ff776fffb6dfafb9ebffffeaabffffffaaabfffabeafffbbeaff
def w63 : ℕ := 0xf00300f00ffc0fc3c000fff30003f000fffffffff000000000003fff003f0000
def w64 : ℕ := 0xf03f0ff03ffcffc3c7efffff0d33f3d7fffffffff00ffffff87fffff0cffff9f
def w65 : ℕ := 0xffc3fcffffff0ffff890fff3f2ffffedfffffffffffffffff7f03ffff33fff7f
def w66 : ℕ := 0xfff3ffffffffcffffdbcfff3fafffffdfffffc000f0ffffc0e4ffff0cefcffdc
def w67 : ℕ := 0xfffff3ffcfffffffff7fffffffcffc3a003ffffff0fffffff1ffc3ff31cfff3f
def w68 : ℕ := 0xfffff3ffcfffffffff7fffffffcffc3afffffffffff000000f8fffffffff00e0
def AUTS : List (List ℕ × List ℕ) := [([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95,96,97,98,99,100,101,102,103,104,105,106,107,108,109,110,111,112,113,114,115,116,117,118,119,120,121,122,123,124,125,126,127],[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95,96,97,98,99,100,101,102,103,104,105,106,107,108,109,110,111,112,113,114,115,116,117,118,119,120,121,122,123,124,125,126,127]),([0,1,2,3,4,5,6,7,9,8,11,10,13,12,15,14,17,16,19,18,21,20,23,22,24,25,26,27,29,28,31,30,33,32,35,34,37,36,39,38,41,40,43,42,45,44,47,46,49,48,51,50,52,53,54,55,56,57,58,59,61,60,63,62,65,64,67,66,69,68,71,70,73,72,75,74,77,76,79,78,81,80,83,82,85,84,87,86,89,88,91,90,93,92,95,94,97,96,99,98,101,100,103,102,105,104,107,106,109,108,111,110,113,112,115,114,117,116,119,118,121,120,123,122,125,124,127,126],[0,1,2,3,4,5,6,7,9,8,11,10,13,12,15,14,17,16,19,18,21,20,23,22,24,25,26,27,29,28,31,30,33,32,35,34,37,36,39,38,41,40,43,42,45,44,47,46,49,48,51,50,52,53,54,55,56,57,58,59,61,60,63,62,65,64,67,66,69,68,71,70,73,72,75,74,77,76,79,78,81,80,83,82,85,84,87,86,89,88,91,90,93,92,95,94,97,96,99,98,101,100,103,102,105,104,107,106,109,108,111,110,113,112,115,114,117,116,119,118,121,120,123,122,125,124,127,126])]
set_option maxRecDepth 100000 in noncomputable def hAUTS_w : {_u : Unit // AUTS.all okPermPair = true} := ⟨(), by decide +kernel⟩
lemma hAUTS : AUTS.all okPermPair = true := hAUTS_w.2
lemma ng0 : ROOTS.all (fun ws => !(ws == [M60])) = true := by decide +kernel
def R1_bt : BT (List ℕ) := BT.node 397 (BT.node 198 (BT.node 99 (BT.node 49 (BT.node 24 (BT.node 12 (BT.node 6 (BT.node 3 (BT.node 1 (BT.leaf [w4,w7,w9,w14,w19,w25,w33]) (BT.node 1 (BT.leaf [w3,w4,w7,w9,w14,w19,w25,w33]) (BT.leaf [w4,w6,w7,w9,w14,w19,w25,w33]))) (BT.node 1 (BT.leaf [w3,w4,w6,w11,w14,w19,w25,w33]) (BT.node 1 (BT.leaf [w4,w6,w9,w11,w14,w19,w25,w33]) (BT.leaf [w3,w4,w6,w9,w15,w19,w25,w33])))) (BT.node 3 (BT.node 1 (BT.leaf [w4,w6,w9,w14,w15,w19,w25,w33]) (BT.node 1 (BT.leaf [w4,w6,w9,w14,w19,w26,w42]) (BT.leaf [w3,w4,w6,w9,w14,w19,w26,w42]))) (BT.node 1 (BT.leaf [w4,w6,w9,w14,w19,w20,w25,w33]) (BT.node 1 (BT.leaf [w3,w4,w6,w9,w14,w19,w26,w33]) (BT.leaf [w3,w4,w6,w9,w14,w19,w25,w34]))))) (BT.node 6 (BT.node 3 (BT.node 1 (BT.leaf [w4,w6,w9,w14,w19,w25,w33,w34]) (BT.node 1 (BT.leaf [w3,w4,w8,w9,w14,w19,w25,w33]) (BT.leaf [w3,w6,w8,w9,w14,w19,w25,w33]))) (BT.node 1 (BT.leaf [w3,w4,w6,w12,w14,w19,w25,w33]) (BT.node 1 (BT.leaf [w3,w4,w6,w9,w16,w19,w25,w33]) (BT.leaf [w3,w4,w6,w9,w14,w19,w27,w42])))) (BT.node 3 (BT.node 1 (BT.leaf [w3,w6,w9,w14,w19,w21,w25,w33]) (BT.node 1 (BT.leaf [w3,w4,w6,w9,w14,w19,w27,w33]) (BT.leaf [w3,w6,w9,w14,w19,w21,w25,w42]))) (BT.node 1 (BT.leaf [w3,w4,w6,w9,w14,w19,w25,w35]) (BT.node 1 (BT.leaf [w3,w4,w9,w10,w14,w19,w25,w33]) (BT.leaf [w3,w4,w6,w9,w17,w19,w25,w33])))))) (BT.node 12 (BT.node 6 (BT.node 3 (BT.node 1 (BT.leaf [w3,w4,w6,w9,w14,w19,w28,w42]) (BT.node 1 (BT.leaf [w3,w4,w9,w14,w19,w22,w25,w33]) (BT.leaf [w3,w4,w6,w9,w14,w19,w28,w33]))) (BT.node 1 (BT.leaf [w3,w4,w9,w14,w19,w22,w25,w42]) (BT.node 1 (BT.leaf [w3,w4,w6,w9,w14,w19,w25,w36]) (BT.leaf [w3,w4,w6,w9,w18,w19,w25,w33])))) (BT.node 3 (BT.node 1 (BT.leaf [w3,w4,w6,w14,w18,w19,w25,w33]) (BT.node 1 (BT.leaf [w3,w4,w6,w14,w19,w23,w25,w33]) (BT.leaf [w3,w4,w6,w9,w14,w19,w25,w37]))) (BT.node 1 (BT.leaf [w3,w4,w6,w14,w19,w25,w33,w37]) (BT.node 1 (BT.leaf [w3,w4,w6,w9,w13,w19,w25,w42]) (BT.leaf [w3,w4,w6,w9,w14,w19,w30,w42]))))) (BT.node 6 (BT.node 3 (BT.node 1 (BT.leaf [w3,w4,w6,w9,w19,w30,w33]) (BT.node 1 (BT.leaf [w3,w4,w6,w9,w14,w19,w30,w33]) (BT.leaf [w3,w4,w6,w9,w19,w24,w25,w42]))) (BT.node 1 (BT.leaf [w3,w4,w6,w9,w14,w19,w25,w39]) (BT.node 1 (BT.leaf [w3,w4,w6,w9,w19,w25,w33,w39]) (BT.leaf [w3,w4,w6,w9,w14,w19,w31,w33])))) (BT.node 3 (BT.node 1 (BT.leaf [w3,w4,w6,w9,w14,w19,w31,w42]) (BT.node 1 (BT.leaf [w3,w4,w6,w9,w14,w19,w42,w47]) (BT.leaf [w4,w6,w9,w14,w19,w25,w33,w68]))) (BT.node 2 (BT.node 1 (BT.leaf [w3,w6,w9,w14,w19,w25,w33,w67]) (BT.leaf [w3,w4,w9,w14,w19,w25,w33,w66])) (BT.node 1 (BT.leaf [w3,w4,w6,w14,w19,w25,w33,w65]) (BT.leaf [w3,w4,w6,w9,w19,w25,w33,w64]))))))) (BT.node 25 (BT.node 12 (BT.node 6 (BT.node 3 (BT.node 1 (BT.leaf [w3,w4,w6,w9,w14,w19,w42,w59]) (BT.node 1 (BT.leaf [w3,w4,w6,w9,w14,w19,w33,w59]) (BT.leaf [w3,w4,w6,w9,w14,w19,w25,w40]))) (BT.node 1 (BT.leaf [w4,w7,w9,w19,w25,w33,w42]) (BT.node 1 (BT.leaf [w3,w4,w7,w9,w19,w25,w33,w42]) (BT.leaf [w4,w6,w7,w9,w19,w25,w33,w42])))) (BT.node 3 (BT.node 1 (BT.leaf [w3,w4,w6,w11,w19,w25,w33,w42]) (BT.node 1 (BT.leaf [w4,w6,w9,w11,w19,w25,w33,w42]) (BT.leaf [w3,w4,w6,w9,w19,w26,w33,w42]))) (BT.node 1 (BT.leaf [w3,w4,w6,w9,w19,w25,w33,w43]) (BT.node 1 (BT.leaf [w4,w6,w9,w19,w25,w33,w34,w42]) (BT.leaf [w3,w4,w8,w9,w19,w25,w33,w42]))))) (BT.node 6 (BT.node 3 (BT.node 1 (BT.leaf [w3,w6,w8,w9,w19,w25,w33,w42]) (BT.node 1 (BT.leaf [w3,w4,w6,w12,w19,w25,w33,w42]) (BT.leaf [w3,w4,w6,w9,w19,w27,w33,w42]))) (BT.node 1 (BT.leaf [w3,w6,w9,w19,w21,w25,w33,w42]) (BT.node 1 (BT.leaf [w3,w4,w6,w9,w19,w25,w33,w44]) (BT.leaf [w3,w4,w9,w10,w19,w25,w33,w42])))) (BT.node 3 (BT.node 1 (BT.leaf [w3,w4,w6,w9,w19,w28,w33,w42]) (BT.node 1 (BT.leaf [w3,w4,w9,w19,w22,w25,w33,w42]) (BT.leaf [w3,w4,w6,w9,w19,w25,w33,w45]))) (BT.node 2 (BT.node 1 (BT.leaf [w3,w4,w6,w9,w19,w25,w33,w46]) (BT.leaf [w3,w4,w6,w19,w25,w33,w37,w42])) (BT.node 1 (BT.leaf [w3,w4,w6,w9,w19,w31,w33,w42]) (BT.leaf [w3,w4,w6,w9,w19,w33,w47])))))) (BT.node 12 (BT.node 6 (BT.node 3 (BT.node 1 (BT.leaf [w3,w4,w6,w9,w19,w25,w33,w47]) (BT.node 1 (BT.leaf [w3,w4,w6,w9,w19,w33,w42,w47]) (BT.leaf [w1,w3,w4,w6,w9,w19,w25,w33]))) (BT.node 1 (BT.leaf [w3,w4,w6,w9,w19,w25,w33,w63]) (BT.node 1 (BT.leaf [w4,w6,w9,w19,w25,w33,w42,w68]) (BT.leaf [w3,w6,w9,w19,w25,w33,w42,w67])))) (BT.node 3 (BT.node 1 (BT.leaf [w3,w4,w9,w19,w25,w33,w42,w66]) (BT.node 1 (BT.leaf [w3,w4,w6,w19,w25,w33,w42,w65]) (BT.leaf [w3,w4,w6,w9,w19,w33,w42,w59]))) (BT.node 1 (BT.leaf [w3,w4,w6,w9,w19,w25,w33,w40]) (BT.node 1 (BT.leaf [w3,w4,w7,w14,w19,w25,w33,w42]) (BT.leaf [w3,w4,w6,w15,w19,w25,w33,w42]))))) (BT.node 6 (BT.node 3 (BT.node 1 (BT.leaf [w4,w6,w14,w15,w19,w25,w33,w42]) (BT.node 1 (BT.leaf [w4,w6,w14,w19,w26,w33,w42]) (BT.leaf [w3,w4,w6,w14,w19,w26,w33,w42]))) (BT.node 1 (BT.leaf [w4,w6,w14,w19,w20,w25,w33,w42]) (BT.node 1 (BT.leaf [w3,w4,w6,w14,w19,w25,w33,w43]) (BT.leaf [w4,w6,w14,w19,w25,w33,w34,w42])))) (BT.node 3 (BT.node 1 (BT.leaf [w3,w4,w8,w14,w19,w25,w33,w42]) (BT.node 1 (BT.leaf [w3,w6,w8,w14,w19,w25,w33,w42]) (BT.leaf [w3,w4,w6,w16,w19,w25,w33,w42]))) (BT.node 2 (BT.node 1 (BT.leaf [w3,w4,w6,w14,w19,w27,w33,w42]) (BT.leaf [w3,w6,w14,w19,w21,w25,w33,w42])) (BT.node 1 (BT.leaf [w3,w4,w6,w14,w19,w25,w33,w44]) (BT.leaf [w3,w4,w6,w14,w19,w28,w33,w42])))))))) (BT.node 49 (BT.node 24 (BT.node 12 (BT.node 6 (BT.node 3 (BT.node 1 (BT.leaf [w3,w4,w14,w19,w22,w25,w33,w42]) (BT.node 1 (BT.leaf [w3,w4,w6,w14,w19,w30,w33,w42]) (BT.leaf [w3,w4,w6,w14,w19,w25,w33,w48]))) (BT.node 1 (BT.leaf [w3,w4,w6,w19,w25,w33,w39,w42]) (BT.node 1 (BT.leaf [w3,w4,w6,w14,w19,w31,w33,w42]) (BT.leaf [w3,w4,w6,w14,w19,w33,w42,w47])))) (BT.node 3 (BT.node 1 (BT.leaf [w3,w4,w6,w14,w19,w25,w33,w50]) (BT.node 1 (BT.leaf [w3,w4,w6,w14,w19,w25,w33,w63]) (BT.leaf [w4,w6,w14,w19,w25,w33,w42,w68]))) (BT.node 1 (BT.leaf [w3,w6,w14,w19,w25,w33,w42,w67]) (BT.node 1 (BT.leaf [w3,w4,w14,w19,w25,w33,w42,w66]) (BT.leaf [w3,w4,w6,w19,w25,w33,w42,w64]))))) (BT.node 6 (BT.node 3 (BT.node 1 (BT.leaf [w3,w4,w6,w14,w19,w33,w42,w59]) (BT.node 1 (BT.leaf [w3,w4,w6,w14,w19,w25,w33,w40]) (BT.leaf [w4,w8,w9,w14,w19,w25,w33,w42]))) (BT.node 1 (BT.leaf [w6,w8,w9,w14,w19,w25,w33,w42]) (BT.node 1 (BT.leaf [w4,w6,w9,w14,w19,w27,w33,w42]) (BT.leaf [w6,w9,w14,w19,w21,w25,w33,w42])))) (BT.node 3 (BT.node 1 (BT.leaf [w4,w9,w10,w14,w19,w25,w33,w42]) (BT.node 1 (BT.leaf [w4,w6,w9,w17,w19,w25,w33,w42]) (BT.leaf [w4,w6,w9,w14,w19,w28,w33,w42]))) (BT.node 1 (BT.leaf [w4,w9,w14,w19,w22,w25,w33,w42]) (BT.node 1 (BT.leaf [w4,w6,w9,w14,w19,w25,w33,w45]) (BT.leaf [w4,w6,w9,w18,w19,w25,w33,w42])))))) (BT.node 12 (BT.node 6 (BT.node 3 (BT.node 1 (BT.leaf [w4,w6,w14,w18,w19,w25,w33,w42]) (BT.node 1 (BT.leaf [w4,w6,w14,w19,w23,w25,w33,w42]) (BT.leaf [w4,w6,w9,w14,w19,w25,w33,w46]))) (BT.node 1 (BT.leaf [w4,w6,w14,w19,w25,w33,w37,w42]) (BT.node 1 (BT.leaf [w4,w6,w9,w14,w19,w30,w33,w42]) (BT.leaf [w4,w6,w9,w14,w19,w25,w33,w48])))) (BT.node 3 (BT.node 1 (BT.leaf [w4,w6,w9,w19,w25,w33,w39,w42]) (BT.node 1 (BT.leaf [w4,w6,w9,w14,w19,w31,w33,w42]) (BT.leaf [w4,w6,w9,w14,w19,w33,w42,w47]))) (BT.node 1 (BT.leaf [w4,w6,w9,w14,w19,w25,w33,w50]) (BT.node 1 (BT.leaf [w4,w6,w9,w14,w19,w25,w33,w63]) (BT.leaf [w6,w9,w14,w19,w25,w33,w42,w67]))))) (BT.node 6 (BT.node 3 (BT.node 1 (BT.leaf [w4,w9,w14,w19,w25,w33,w42,w66]) (BT.node 1 (BT.leaf [w4,w6,w14,w19,w25,w33,w42,w65]) (BT.leaf [w4,w6,w9,w19,w25,w33,w42,w64]))) (BT.node 1 (BT.leaf [w4,w6,w9,w14,w19,w33,w42,w59]) (BT.node 1 (BT.leaf [w4,w6,w9,w14,w19,w25,w33,w40]) (BT.leaf [w2,w4,w6,w9,w14,w19,w25,w33,w42])))) (BT.node 3 (BT.node 1 (BT.leaf [w4,w5,w6,w9,w14,w19,w25,w33,w42]) (BT.node 1 (BT.leaf [w4,w7,w9,w14,w19,w25,w33,w42]) (BT.leaf [w4,w6,w9,w14,w19,w26,w33,w42]))) (BT.node 2 (BT.node 1 (BT.leaf [w3,w4,w6,w12,w14,w19,w25,w33,w42]) (BT.leaf [w3,w4,w6,w9,w16,w19,w25,w33,w42])) (BT.node 1 (BT.leaf [w3,w4,w6,w9,w14,w19,w25,w33,w44]) (BT.leaf [w3,w4,w10,w14,w19,w25,w33,w42]))))))) (BT.node 25 (BT.node 12 (BT.node 6 (BT.node 3 (BT.node 1 (BT.leaf [w3,w4,w6,w9,w19,w30,w33,w42]) (BT.node 1 (BT.leaf [w3,w4,w6,w9,w14,w19,w33,w47]) (BT.leaf [w3,w4,w6,w9,w14,w19,w25,w33,w42,w67]))) (BT.node 1 (BT.leaf [w4,w7,w9,w14,w19,w33,w51]) (BT.node 1 (BT.leaf [w3,w4,w7,w9,w14,w19,w33,w51]) (BT.leaf [w4,w6,w7,w9,w14,w19,w33,w51])))) (BT.node 3 (BT.node 1 (BT.leaf [w3,w4,w6,w11,w14,w19,w33,w51]) (BT.node 1 (BT.leaf [w4,w6,w9,w11,w14,w19,w33,w51]) (BT.leaf [w3,w4,w6,w9,w15,w19,w33,w51]))) (BT.node 1 (BT.leaf [w4,w6,w9,w14,w15,w19,w33,w51]) (BT.node 1 (BT.leaf [w4,w6,w9,w14,w20,w33,w51]) (BT.leaf [w3,w4,w6,w9,w14,w20,w33,w51]))))) (BT.node 6 (BT.node 3 (BT.node 1 (BT.leaf [w4,w6,w9,w14,w19,w20,w33,w51]) (BT.node 1 (BT.leaf [w3,w4,w6,w9,w14,w19,w34,w51]) (BT.leaf [w4,w6,w9,w14,w19,w33,w34,w51]))) (BT.node 1 (BT.leaf [w3,w4,w6,w9,w14,w19,w33,w52]) (BT.node 1 (BT.leaf [w3,w4,w8,w9,w14,w19,w33,w51]) (BT.leaf [w3,w6,w8,w9,w14,w19,w33,w51])))) (BT.node 3 (BT.node 1 (BT.leaf [w3,w6,w12,w14,w19,w33,w51]) (BT.node 1 (BT.leaf [w3,w4,w6,w12,w14,w19,w33,w51]) (BT.leaf [w3,w6,w9,w12,w14,w19,w33,w51]))) (BT.node 2 (BT.node 1 (BT.leaf [w3,w4,w6,w9,w16,w19,w33,w51]) (BT.leaf [w3,w4,w6,w9,w14,w21,w33,w51])) (BT.node 1 (BT.leaf [w3,w6,w9,w14,w19,w21,w33,w51]) (BT.leaf [w3,w6,w9,w14,w19,w35,w51])))))) (BT.node 12 (BT.node 6 (BT.node 3 (BT.node 1 (BT.leaf [w3,w4,w6,w9,w14,w19,w35,w51]) (BT.node 1 (BT.leaf [w3,w6,w9,w14,w19,w33,w35,w51]) (BT.leaf [w3,w4,w6,w9,w14,w19,w33,w53]))) (BT.node 1 (BT.leaf [w3,w6,w9,w14,w19,w33,w51,w53]) (BT.node 1 (BT.leaf [w3,w4,w6,w9,w17,w19,w33,w51]) (BT.leaf [w3,w4,w6,w9,w14,w22,w33,w51])))) (BT.node 3 (BT.node 1 (BT.leaf [w3,w4,w9,w14,w19,w22,w33,w51]) (BT.node 1 (BT.leaf [w3,w4,w9,w14,w19,w36,w51]) (BT.leaf [w3,w4,w6,w9,w14,w19,w36,w51]))) (BT.node 1 (BT.leaf [w3,w4,w9,w14,w19,w33,w36,w51]) (BT.node 1 (BT.leaf [w3,w4,w6,w9,w14,w19,w33,w55]) (BT.leaf [w3,w4,w9,w14,w19,w33,w51,w55]))))) (BT.node 6 (BT.node 3 (BT.node 1 (BT.leaf [w3,w4,w6,w9,w18,w19,w33,w51]) (BT.node 1 (BT.leaf [w3,w4,w6,w14,w18,w19,w33,w51]) (BT.leaf [w3,w4,w6,w14,w23,w33,w51]))) (BT.node 1 (BT.leaf [w3,w4,w6,w9,w14,w23,w33,w51]) (BT.node 1 (BT.leaf [w3,w4,w6,w14,w19,w23,w33,w51]) (BT.leaf [w3,w4,w6,w9,w14,w19,w37,w51])))) (BT.node 3 (BT.node 1 (BT.leaf [w3,w4,w6,w14,w19,w33,w37,w51]) (BT.node 1 (BT.leaf [w3,w4,w6,w14,w19,w33,w51,w54]) (BT.leaf [w3,w4,w6,w9,w13,w25,w42,w51]))) (BT.node 2 (BT.node 1 (BT.leaf [w3,w4,w6,w9,w14,w24,w33,w51]) (BT.leaf [w3,w4,w6,w9,w14,w19,w39,w51])) (BT.node 1 (BT.leaf [w3,w4,w6,w9,w19,w33,w39,w51]) (BT.leaf [w3,w4,w6,w9,w19,w33,w56]))))))))) (BT.node 99 (BT.node 49 (BT.node 24 (BT.node 12 (BT.node 6 (BT.node 3 (BT.node 1 (BT.leaf [w3,w4,w6,w9,w14,w19,w33,w56]) (BT.node 1 (BT.leaf [w3,w4,w6,w9,w19,w33,w51,w56]) (BT.leaf [w3,w4,w6,w9,w14,w19,w33,w58]))) (BT.node 1 (BT.leaf [w3,w4,w6,w9,w14,w33,w51,w58]) (BT.node 1 (BT.leaf [w3,w4,w6,w9,w14,w19,w51,w57]) (BT.leaf [w4,w6,w9,w14,w19,w33,w51,w68])))) (BT.node 3 (BT.node 1 (BT.leaf [w3,w6,w9,w14,w19,w33,w51,w67]) (BT.node 1 (BT.leaf [w3,w4,w9,w14,w19,w33,w51,w66]) (BT.leaf [w3,w4,w6,w14,w19,w33,w51,w65]))) (BT.node 1 (BT.leaf [w3,w4,w6,w9,w19,w33,w51,w64]) (BT.node 1 (BT.leaf [w3,w4,w6,w9,w14,w33,w51,w62]) (BT.leaf [w3,w4,w6,w9,w14,w19,w49,w51]))))) (BT.node 6 (BT.node 3 (BT.node 1 (BT.leaf [w3,w4,w6,w9,w14,w19,w32,w33]) (BT.node 1 (BT.leaf [w4,w7,w9,w14,w19,w42,w51]) (BT.leaf [w3,w4,w7,w9,w14,w19,w42,w51]))) (BT.node 1 (BT.leaf [w4,w6,w7,w9,w14,w19,w42,w51]) (BT.node 1 (BT.leaf [w3,w4,w6,w11,w14,w19,w42,w51]) (BT.leaf [w4,w6,w9,w11,w14,w19,w42,w51])))) (BT.node 3 (BT.node 1 (BT.leaf [w3,w4,w6,w9,w15,w19,w42,w51]) (BT.node 1 (BT.leaf [w4,w6,w9,w14,w15,w19,w42,w51]) (BT.leaf [w3,w4,w6,w9,w14,w20,w42,w51]))) (BT.node 1 (BT.leaf [w3,w4,w6,w9,w14,w19,w43,w51]) (BT.node 1 (BT.leaf [w4,w6,w9,w14,w19,w42,w43,w51]) (BT.leaf [w3,w4,w6,w9,w14,w19,w42,w52])))))) (BT.node 12 (BT.node 6 (BT.node 3 (BT.node 1 (BT.leaf [w3,w4,w8,w9,w14,w19,w42,w51]) (BT.node 1 (BT.leaf [w3,w6,w8,w9,w14,w19,w42,w51]) (BT.leaf [w3,w6,w12,w14,w19,w42,w51]))) (BT.node 1 (BT.leaf [w3,w4,w6,w12,w14,w19,w42,w51]) (BT.node 1 (BT.leaf [w3,w6,w9,w12,w14,w19,w42,w51]) (BT.leaf [w3,w4,w6,w9,w16,w19,w42,w51])))) (BT.node 3 (BT.node 1 (BT.leaf [w3,w4,w6,w9,w14,w21,w42,w51]) (BT.node 1 (BT.leaf [w3,w6,w9,w14,w19,w21,w42,w51]) (BT.leaf [w3,w4,w6,w9,w14,w19,w44,w51]))) (BT.node 1 (BT.leaf [w3,w4,w6,w9,w14,w19,w42,w53]) (BT.node 1 (BT.leaf [w3,w6,w9,w14,w19,w42,w51,w53]) (BT.leaf [w3,w4,w6,w9,w17,w19,w42,w51]))))) (BT.node 6 (BT.node 3 (BT.node 1 (BT.leaf [w3,w4,w6,w9,w14,w22,w42,w51]) (BT.node 1 (BT.leaf [w3,w4,w9,w14,w19,w22,w42,w51]) (BT.leaf [w3,w4,w6,w9,w14,w19,w45,w51]))) (BT.node 1 (BT.leaf [w3,w4,w6,w9,w14,w19,w42,w55]) (BT.node 1 (BT.leaf [w3,w4,w9,w14,w19,w42,w51,w55]) (BT.leaf [w3,w4,w6,w9,w18,w19,w42,w51])))) (BT.node 3 (BT.node 1 (BT.leaf [w3,w4,w6,w14,w18,w19,w42,w51]) (BT.node 1 (BT.leaf [w3,w4,w6,w9,w14,w23,w42,w51]) (BT.leaf [w3,w4,w6,w9,w14,w19,w46,w51]))) (BT.node 2 (BT.node 1 (BT.leaf [w3,w4,w6,w14,w19,w42,w46,w51]) (BT.leaf [w3,w4,w6,w14,w19,w42,w51,w54])) (BT.node 1 (BT.leaf [w3,w4,w6,w9,w24,w42,w51]) (BT.leaf [w3,w4,w6,w9,w14,w24,w42,w51]))))))) (BT.node 25 (BT.node 12 (BT.node 6 (BT.node 3 (BT.node 1 (BT.leaf [w3,w4,w6,w9,w19,w24,w42,w51]) (BT.node 1 (BT.leaf [w3,w4,w6,w9,w14,w19,w48,w51]) (BT.leaf [w3,w4,w6,w9,w19,w42,w48,w51]))) (BT.node 1 (BT.leaf [w3,w4,w6,w9,w19,w42,w56]) (BT.node 1 (BT.leaf [w3,w4,w6,w9,w14,w19,w42,w56]) (BT.leaf [w3,w4,w6,w9,w19,w42,w51,w56])))) (BT.node 3 (BT.node 1 (BT.leaf [w3,w4,w6,w9,w14,w19,w42,w58]) (BT.node 1 (BT.leaf [w3,w4,w6,w9,w14,w33,w51,w61]) (BT.leaf [w3,w4,w6,w9,w14,w19,w60]))) (BT.node 1 (BT.leaf [w3,w4,w6,w9,w14,w19,w42,w60]) (BT.node 1 (BT.leaf [w3,w4,w6,w9,w14,w19,w51,w60]) (BT.leaf [w4,w6,w9,w14,w19,w42,w51,w68]))))) (BT.node 6 (BT.node 3 (BT.node 1 (BT.leaf [w3,w6,w9,w14,w19,w42,w51,w67]) (BT.node 1 (BT.leaf [w3,w4,w9,w14,w19,w42,w51,w66]) (BT.leaf [w3,w4,w6,w14,w19,w42,w51,w65]))) (BT.node 1 (BT.leaf [w3,w4,w6,w9,w19,w42,w51,w64]) (BT.node 1 (BT.leaf [w3,w4,w6,w9,w14,w33,w51,w59]) (BT.leaf [w3,w4,w6,w9,w14,w19,w40,w51])))) (BT.node 3 (BT.node 1 (BT.leaf [w3,w4,w6,w9,w14,w19,w32,w42]) (BT.node 1 (BT.leaf [w3,w4,w11,w14,w19,w25,w33,w51]) (BT.leaf [w4,w9,w11,w14,w19,w25,w33,w51]))) (BT.node 2 (BT.node 1 (BT.leaf [w3,w4,w9,w15,w19,w25,w33,w51]) (BT.leaf [w4,w9,w14,w15,w19,w25,w33,w51])) (BT.node 1 (BT.leaf [w4,w9,w14,w19,w26,w42,w51]) (BT.leaf [w3,w4,w9,w14,w19,w26,w42,w51])))))) (BT.node 12 (BT.node 6 (BT.node 3 (BT.node 1 (BT.leaf [w4,w9,w14,w19,w20,w25,w33,w51]) (BT.node 1 (BT.leaf [w3,w4,w9,w14,w19,w26,w33,w51]) (BT.leaf [w3,w4,w9,w14,w19,w25,w34,w51]))) (BT.node 1 (BT.leaf [w4,w9,w14,w19,w25,w33,w34,w51]) (BT.node 1 (BT.leaf [w3,w4,w9,w14,w19,w25,w33,w52]) (BT.leaf [w3,w4,w12,w14,w19,w25,w33,w51])))) (BT.node 3 (BT.node 1 (BT.leaf [w3,w9,w16,w19,w25,w33,w51]) (BT.node 1 (BT.leaf [w3,w4,w9,w16,w19,w25,w33,w51]) (BT.leaf [w3,w9,w14,w16,w19,w25,w33,w51]))) (BT.node 1 (BT.leaf [w3,w4,w9,w14,w19,w27,w42,w51]) (BT.node 1 (BT.leaf [w3,w9,w14,w19,w21,w25,w33,w51]) (BT.leaf [w3,w4,w9,w14,w19,w27,w33,w51]))))) (BT.node 6 (BT.node 3 (BT.node 1 (BT.leaf [w3,w9,w14,w19,w21,w25,w42,w51]) (BT.node 1 (BT.leaf [w3,w9,w14,w19,w25,w35,w51]) (BT.leaf [w3,w4,w9,w14,w19,w25,w35,w51]))) (BT.node 1 (BT.leaf [w3,w9,w14,w19,w25,w33,w35,w51]) (BT.node 1 (BT.leaf [w3,w4,w9,w14,w19,w25,w33,w53]) (BT.leaf [w3,w9,w14,w19,w25,w33,w51,w53])))) (BT.node 3 (BT.node 1 (BT.leaf [w3,w4,w9,w18,w19,w25,w33,w51]) (BT.node 1 (BT.leaf [w3,w4,w14,w18,w19,w25,w33,w51]) (BT.leaf [w3,w4,w14,w19,w23,w25,w33,w51]))) (BT.node 2 (BT.node 1 (BT.leaf [w3,w4,w9,w14,w19,w25,w37,w51]) (BT.leaf [w3,w4,w14,w19,w25,w33,w37,w51])) (BT.node 1 (BT.leaf [w3,w4,w14,w19,w25,w33,w54]) (BT.leaf [w3,w4,w9,w14,w19,w25,w33,w54])))))))) (BT.node 50 (BT.node 25 (BT.node 12 (BT.node 6 (BT.node 3 (BT.node 1 (BT.leaf [w3,w4,w14,w19,w25,w33,w51,w54]) (BT.node 1 (BT.leaf [w3,w4,w9,w13,w19,w25,w42,w51]) (BT.leaf [w3,w4,w9,w19,w24,w25,w42,w51]))) (BT.node 1 (BT.leaf [w3,w4,w9,w14,w19,w25,w39,w51]) (BT.node 1 (BT.leaf [w3,w4,w9,w19,w25,w33,w39,w51]) (BT.leaf [w3,w4,w9,w19,w25,w33,w51,w56])))) (BT.node 3 (BT.node 1 (BT.leaf [w3,w4,w9,w14,w19,w31,w33,w51]) (BT.node 1 (BT.leaf [w3,w4,w9,w14,w19,w31,w42,w51]) (BT.leaf [w3,w4,w9,w14,w19,w25,w33,w58]))) (BT.node 1 (BT.leaf [w3,w4,w9,w14,w19,w42,w51,w61]) (BT.node 1 (BT.leaf [w3,w4,w9,w14,w19,w33,w41,w51]) (BT.leaf [w3,w4,w9,w14,w19,w25,w33,w61]))))) (BT.node 6 (BT.node 3 (BT.node 1 (BT.leaf [w3,w4,w9,w14,w19,w33,w51,w61]) (BT.node 1 (BT.leaf [w3,w4,w9,w14,w19,w25,w51,w57]) (BT.leaf [w4,w9,w14,w19,w25,w33,w51,w68]))) (BT.node 1 (BT.leaf [w3,w9,w14,w19,w25,w33,w51,w67]) (BT.node 1 (BT.leaf [w3,w4,w14,w19,w25,w33,w51,w65]) (BT.leaf [w3,w4,w9,w19,w25,w33,w51,w64])))) (BT.node 3 (BT.node 1 (BT.leaf [w3,w4,w9,w14,w19,w42,w51,w59]) (BT.node 1 (BT.leaf [w3,w4,w9,w14,w19,w33,w51,w59]) (BT.leaf [w3,w4,w9,w14,w19,w25,w40,w51]))) (BT.node 2 (BT.node 1 (BT.leaf [w3,w4,w9,w14,w19,w25,w32,w33]) (BT.leaf [w6,w7,w9,w14,w19,w25,w33,w51])) (BT.node 1 (BT.leaf [w3,w6,w11,w14,w19,w25,w33,w51]) (BT.leaf [w6,w9,w11,w14,w19,w25,w33,w51])))))) (BT.node 12 (BT.node 6 (BT.node 3 (BT.node 1 (BT.leaf [w3,w6,w9,w15,w19,w25,w33,w51]) (BT.node 1 (BT.leaf [w6,w9,w14,w15,w19,w25,w33,w51]) (BT.leaf [w6,w9,w14,w19,w20,w25,w33,w51]))) (BT.node 1 (BT.leaf [w3,w6,w9,w14,w19,w25,w34,w51]) (BT.node 1 (BT.leaf [w6,w9,w14,w19,w25,w33,w34,w51]) (BT.leaf [w3,w9,w17,w19,w25,w33,w51])))) (BT.node 3 (BT.node 1 (BT.leaf [w3,w6,w9,w17,w19,w25,w33,w51]) (BT.node 1 (BT.leaf [w3,w9,w14,w17,w19,w25,w33,w51]) (BT.leaf [w3,w6,w9,w14,w19,w28,w42,w51]))) (BT.node 1 (BT.leaf [w3,w9,w14,w19,w22,w25,w33,w51]) (BT.node 1 (BT.leaf [w3,w6,w9,w14,w19,w28,w33,w51]) (BT.leaf [w3,w9,w14,w19,w22,w25,w42,w51]))))) (BT.node 6 (BT.node 3 (BT.node 1 (BT.leaf [w3,w9,w14,w19,w25,w36,w51]) (BT.node 1 (BT.leaf [w3,w6,w9,w14,w19,w25,w36,w51]) (BT.leaf [w3,w9,w14,w19,w25,w33,w36,w51]))) (BT.node 1 (BT.leaf [w3,w6,w9,w14,w19,w25,w33,w55]) (BT.node 1 (BT.leaf [w3,w9,w14,w19,w25,w33,w51,w55]) (BT.leaf [w3,w6,w9,w18,w19,w25,w33,w51])))) (BT.node 3 (BT.node 1 (BT.leaf [w3,w6,w14,w18,w19,w25,w33,w51]) (BT.node 1 (BT.leaf [w3,w6,w14,w19,w29,w42,w51]) (BT.leaf [w3,w6,w9,w14,w19,w29,w42,w51]))) (BT.node 2 (BT.node 1 (BT.leaf [w3,w6,w14,w19,w23,w25,w33,w51]) (BT.leaf [w3,w6,w9,w14,w19,w29,w33,w51])) (BT.node 1 (BT.leaf [w3,w6,w9,w14,w19,w25,w37,w51]) (BT.leaf [w3,w6,w14,w19,w25,w33,w37,w51]))))))) (BT.node 25 (BT.node 12 (BT.node 6 (BT.node 3 (BT.node 1 (BT.leaf [w3,w6,w14,w19,w25,w33,w51,w54]) (BT.node 1 (BT.leaf [w3,w6,w9,w13,w19,w25,w42,w51]) (BT.leaf [w3,w6,w9,w19,w24,w25,w42,w51]))) (BT.node 1 (BT.leaf [w3,w6,w9,w14,w19,w25,w39,w51]) (BT.node 1 (BT.leaf [w3,w6,w9,w19,w25,w33,w39,w51]) (BT.leaf [w3,w6,w9,w19,w25,w33,w51,w56])))) (BT.node 3 (BT.node 1 (BT.leaf [w3,w6,w9,w14,w19,w31,w33,w51]) (BT.node 1 (BT.leaf [w3,w6,w9,w14,w19,w31,w42,w51]) (BT.leaf [w3,w6,w9,w14,w19,w25,w33,w58]))) (BT.node 1 (BT.leaf [w3,w6,w9,w14,w19,w42,w51,w61]) (BT.node 1 (BT.leaf [w3,w6,w9,w14,w19,w33,w41,w51]) (BT.leaf [w3,w6,w9,w14,w19,w25,w33,w61]))))) (BT.node 6 (BT.node 3 (BT.node 1 (BT.leaf [w3,w6,w9,w14,w19,w33,w51,w61]) (BT.node 1 (BT.leaf [w3,w6,w9,w14,w19,w25,w51,w57]) (BT.leaf [w6,w9,w14,w19,w25,w33,w51,w68]))) (BT.node 1 (BT.leaf [w3,w9,w14,w19,w25,w33,w51,w66]) (BT.node 1 (BT.leaf [w3,w6,w14,w19,w25,w33,w51,w65]) (BT.leaf [w3,w6,w9,w19,w25,w33,w51,w64])))) (BT.node 3 (BT.node 1 (BT.leaf [w3,w6,w9,w14,w19,w42,w51,w59]) (BT.node 1 (BT.leaf [w3,w6,w9,w14,w19,w33,w51,w59]) (BT.leaf [w3,w6,w9,w14,w19,w25,w40,w51]))) (BT.node 2 (BT.node 1 (BT.leaf [w3,w6,w9,w14,w19,w25,w32,w33]) (BT.leaf [w4,w7,w9,w14,w19,w25,w33,w51])) (BT.node 1 (BT.leaf [w4,w6,w9,w14,w19,w26,w42,w51]) (BT.leaf [w3,w6,w12,w14,w19,w25,w33,w51])))))) (BT.node 12 (BT.node 6 (BT.node 3 (BT.node 1 (BT.leaf [w3,w6,w9,w16,w19,w25,w33,w51]) (BT.node 1 (BT.leaf [w3,w6,w9,w14,w19,w25,w35,w51]) (BT.leaf [w3,w4,w9,w17,w19,w25,w33,w51]))) (BT.node 1 (BT.leaf [w3,w4,w9,w14,w19,w25,w36,w51]) (BT.node 1 (BT.leaf [w3,w4,w6,w14,w19,w29,w42,w51]) (BT.leaf [w3,w4,w6,w14,w19,w25,w33,w54])))) (BT.node 3 (BT.node 1 (BT.leaf [w3,w4,w6,w9,w13,w19,w42,w51]) (BT.node 1 (BT.leaf [w3,w4,w6,w9,w19,w30,w33,w51]) (BT.leaf [w3,w4,w6,w9,w19,w25,w33,w56]))) (BT.node 1 (BT.leaf [w3,w4,w6,w9,w14,w19,w25,w57]) (BT.node 1 (BT.leaf [w4,w7,w9,w19,w33,w42,w51]) (BT.leaf [w3,w4,w7,w9,w19,w33,w42,w51]))))) (BT.node 6 (BT.node 3 (BT.node 1 (BT.leaf [w4,w6,w7,w9,w19,w33,w42,w51]) (BT.node 1 (BT.leaf [w3,w4,w6,w11,w19,w33,w42,w51]) (BT.leaf [w4,w6,w9,w11,w19,w33,w42,w51]))) (BT.node 1 (BT.leaf [w3,w4,w6,w9,w20,w33,w42,w51]) (BT.node 1 (BT.leaf [w3,w4,w6,w9,w19,w34,w42,w51]) (BT.leaf [w4,w6,w9,w19,w33,w34,w42,w51])))) (BT.node 3 (BT.node 1 (BT.leaf [w3,w4,w6,w9,w19,w33,w43,w51]) (BT.node 1 (BT.leaf [w4,w6,w9,w19,w33,w42,w43,w51]) (BT.leaf [w3,w4,w6,w9,w19,w33,w42,w52]))) (BT.node 2 (BT.node 1 (BT.leaf [w3,w4,w8,w9,w19,w33,w42,w51]) (BT.leaf [w3,w6,w8,w9,w19,w33,w42,w51])) (BT.node 1 (BT.leaf [w3,w6,w12,w19,w33,w42,w51]) (BT.leaf [w3,w4,w6,w12,w19,w33,w42,w51])))))))))) (BT.node 199 (BT.node 99 (BT.node 49 (BT.node 24 (BT.node 12 (BT.node 6 (BT.node 3 (BT.node 1 (BT.leaf [w3,w6,w9,w12,w19,w33,w42,w51]) (BT.node 1 (BT.leaf [w3,w4,w6,w9,w21,w33,w42,w51]) (BT.leaf [w3,w6,w9,w19,w21,w33,w42,w51]))) (BT.node 1 (BT.leaf [w3,w6,w9,w19,w35,w42,w51]) (BT.node 1 (BT.leaf [w3,w4,w6,w9,w19,w35,w42,w51]) (BT.leaf [w3,w6,w9,w19,w33,w35,w42,w51])))) (BT.node 3 (BT.node 1 (BT.leaf [w3,w4,w6,w9,w19,w33,w44,w51]) (BT.node 1 (BT.leaf [w3,w4,w6,w9,w19,w33,w42,w53]) (BT.leaf [w3,w6,w9,w19,w33,w42,w51,w53]))) (BT.node 1 (BT.leaf [w3,w4,w6,w9,w22,w33,w42,w51]) (BT.node 1 (BT.leaf [w3,w4,w9,w19,w22,w33,w42,w51]) (BT.leaf [w3,w4,w9,w19,w36,w42,w51]))))) (BT.node 6 (BT.node 3 (BT.node 1 (BT.leaf [w3,w4,w6,w9,w19,w36,w42,w51]) (BT.node 1 (BT.leaf [w3,w4,w9,w19,w33,w36,w42,w51]) (BT.leaf [w3,w4,w6,w9,w19,w33,w45,w51]))) (BT.node 1 (BT.leaf [w3,w4,w6,w9,w19,w33,w42,w55]) (BT.node 1 (BT.leaf [w3,w4,w9,w19,w33,w42,w51,w55]) (BT.leaf [w3,w4,w6,w9,w23,w33,w42,w51])))) (BT.node 3 (BT.node 1 (BT.leaf [w3,w4,w6,w9,w19,w37,w42,w51]) (BT.node 1 (BT.leaf [w3,w4,w6,w19,w33,w37,w42,w51]) (BT.leaf [w3,w4,w6,w9,w19,w33,w46,w51]))) (BT.node 1 (BT.leaf [w3,w4,w6,w19,w33,w42,w46,w51]) (BT.node 1 (BT.leaf [w3,w4,w6,w19,w33,w42,w51,w54]) (BT.leaf [w3,w4,w6,w9,w19,w38,w42,w51])))))) (BT.node 12 (BT.node 6 (BT.node 3 (BT.node 1 (BT.leaf [w1,w3,w4,w6,w9,w19,w33,w51]) (BT.node 1 (BT.leaf [w3,w4,w6,w9,w19,w33,w42,w58]) (BT.leaf [w3,w4,w6,w9,w33,w42,w51,w58]))) (BT.node 1 (BT.leaf [w3,w4,w6,w9,w19,w33,w51,w63]) (BT.node 1 (BT.leaf [w3,w4,w6,w9,w19,w42,w51,w63]) (BT.leaf [w3,w4,w6,w9,w19,w42,w51,w57])))) (BT.node 3 (BT.node 1 (BT.leaf [w3,w4,w6,w9,w19,w33,w60]) (BT.node 1 (BT.leaf [w3,w4,w6,w9,w19,w33,w42,w60]) (BT.leaf [w3,w4,w6,w9,w19,w33,w51,w60]))) (BT.node 1 (BT.leaf [w4,w6,w9,w19,w33,w42,w51,w68]) (BT.node 1 (BT.leaf [w3,w6,w9,w19,w33,w42,w51,w67]) (BT.leaf [w3,w4,w9,w19,w33,w42,w51,w66]))))) (BT.node 6 (BT.node 3 (BT.node 1 (BT.leaf [w3,w4,w6,w19,w33,w42,w51,w65]) (BT.node 1 (BT.leaf [w3,w4,w6,w9,w33,w42,w51,w59]) (BT.leaf [w3,w4,w6,w9,w19,w42,w49,w51]))) (BT.node 1 (BT.leaf [w3,w4,w6,w9,w19,w33,w40,w51]) (BT.node 1 (BT.leaf [w3,w4,w6,w9,w19,w32,w33,w42]) (BT.leaf [w3,w4,w7,w14,w19,w33,w42,w51])))) (BT.node 3 (BT.node 1 (BT.leaf [w3,w4,w6,w15,w19,w33,w42,w51]) (BT.node 1 (BT.leaf [w4,w6,w14,w15,w19,w33,w42,w51]) (BT.leaf [w4,w6,w14,w20,w33,w42,w51]))) (BT.node 2 (BT.node 1 (BT.leaf [w3,w4,w6,w14,w20,w33,w42,w51]) (BT.leaf [w4,w6,w14,w19,w20,w33,w42,w51])) (BT.node 1 (BT.leaf [w3,w4,w6,w14,w19,w34,w42,w51]) (BT.leaf [w4,w6,w14,w19,w33,w34,w42,w51]))))))) (BT.node 25 (BT.node 12 (BT.node 6 (BT.node 3 (BT.node 1 (BT.leaf [w3,w4,w6,w14,w19,w33,w43,w51]) (BT.node 1 (BT.leaf [w4,w6,w14,w19,w33,w42,w43,w51]) (BT.leaf [w3,w4,w6,w14,w19,w33,w42,w52]))) (BT.node 1 (BT.leaf [w3,w4,w8,w14,w19,w33,w42,w51]) (BT.node 1 (BT.leaf [w3,w6,w8,w14,w19,w33,w42,w51]) (BT.leaf [w3,w4,w6,w16,w19,w33,w42,w51])))) (BT.node 3 (BT.node 1 (BT.leaf [w3,w4,w6,w14,w21,w33,w42,w51]) (BT.node 1 (BT.leaf [w3,w6,w14,w19,w21,w33,w42,w51]) (BT.leaf [w3,w6,w14,w19,w35,w42,w51]))) (BT.node 1 (BT.leaf [w3,w4,w6,w14,w19,w35,w42,w51]) (BT.node 1 (BT.leaf [w3,w6,w14,w19,w33,w35,w42,w51]) (BT.leaf [w3,w4,w6,w14,w19,w33,w44,w51]))))) (BT.node 6 (BT.node 3 (BT.node 1 (BT.leaf [w3,w4,w6,w14,w19,w33,w42,w53]) (BT.node 1 (BT.leaf [w3,w6,w14,w19,w33,w42,w51,w53]) (BT.leaf [w3,w4,w6,w14,w22,w33,w42,w51]))) (BT.node 1 (BT.leaf [w3,w4,w14,w19,w22,w33,w42,w51]) (BT.node 1 (BT.leaf [w3,w4,w14,w19,w33,w36,w42,w51]) (BT.leaf [w3,w4,w6,w14,w19,w33,w42,w55])))) (BT.node 3 (BT.node 1 (BT.leaf [w3,w4,w14,w19,w33,w42,w51,w55]) (BT.node 1 (BT.leaf [w3,w4,w6,w14,w24,w33,w42,w51]) (BT.leaf [w3,w4,w6,w14,w19,w39,w42,w51]))) (BT.node 2 (BT.node 1 (BT.leaf [w3,w4,w6,w19,w33,w39,w42,w51]) (BT.leaf [w3,w4,w6,w14,w19,w33,w48,w51])) (BT.node 1 (BT.leaf [w3,w4,w6,w19,w33,w42,w48,w51]) (BT.leaf [w3,w4,w6,w19,w33,w42,w56])))))) (BT.node 12 (BT.node 6 (BT.node 3 (BT.node 1 (BT.leaf [w3,w4,w6,w14,w19,w33,w42,w56]) (BT.node 1 (BT.leaf [w3,w4,w6,w19,w33,w42,w51,w56]) (BT.leaf [w3,w4,w6,w14,w19,w33,w50,w51]))) (BT.node 1 (BT.leaf [w3,w4,w6,w14,w19,w33,w42,w58]) (BT.node 1 (BT.leaf [w3,w4,w6,w14,w33,w42,w51,w58]) (BT.leaf [w3,w4,w6,w14,w19,w33,w51,w63])))) (BT.node 3 (BT.node 1 (BT.leaf [w3,w4,w6,w14,w19,w42,w51,w63]) (BT.node 1 (BT.leaf [w3,w4,w6,w14,w19,w42,w51,w57]) (BT.leaf [w3,w4,w6,w14,w19,w33,w60]))) (BT.node 1 (BT.leaf [w3,w4,w6,w14,w19,w33,w42,w60]) (BT.node 1 (BT.leaf [w3,w4,w6,w14,w19,w33,w51,w60]) (BT.leaf [w4,w6,w14,w19,w33,w42,w51,w68]))))) (BT.node 6 (BT.node 3 (BT.node 1 (BT.leaf [w3,w6,w14,w19,w33,w42,w51,w67]) (BT.node 1 (BT.leaf [w3,w4,w14,w19,w33,w42,w51,w66]) (BT.leaf [w3,w4,w6,w19,w33,w42,w51,w64]))) (BT.node 1 (BT.leaf [w3,w4,w6,w14,w33,w42,w51,w59]) (BT.node 1 (BT.leaf [w3,w4,w6,w14,w19,w42,w49,w51]) (BT.leaf [w3,w4,w6,w14,w19,w33,w40,w51])))) (BT.node 3 (BT.node 1 (BT.leaf [w3,w4,w6,w14,w19,w32,w33,w42]) (BT.node 1 (BT.leaf [w4,w8,w9,w14,w19,w33,w42,w51]) (BT.leaf [w6,w8,w9,w14,w19,w33,w42,w51]))) (BT.node 2 (BT.node 1 (BT.leaf [w6,w9,w12,w14,w19,w33,w42,w51]) (BT.leaf [w4,w6,w9,w14,w21,w33,w42,w51])) (BT.node 1 (BT.leaf [w6,w9,w14,w19,w21,w33,w42,w51]) (BT.leaf [w6,w9,w14,w19,w33,w35,w42,w51])))))))) (BT.node 50 (BT.node 25 (BT.node 12 (BT.node 6 (BT.node 3 (BT.node 1 (BT.leaf [w4,w6,w9,w14,w19,w33,w42,w53]) (BT.node 1 (BT.leaf [w6,w9,w14,w19,w33,w42,w51,w53]) (BT.leaf [w4,w6,w9,w17,w19,w33,w42,w51]))) (BT.node 1 (BT.leaf [w4,w6,w9,w14,w22,w33,w42,w51]) (BT.node 1 (BT.leaf [w4,w9,w14,w19,w22,w33,w42,w51]) (BT.leaf [w4,w9,w14,w19,w36,w42,w51])))) (BT.node 3 (BT.node 1 (BT.leaf [w4,w6,w9,w14,w19,w36,w42,w51]) (BT.node 1 (BT.leaf [w4,w9,w14,w19,w33,w36,w42,w51]) (BT.leaf [w4,w6,w9,w14,w19,w33,w45,w51]))) (BT.node 1 (BT.leaf [w4,w6,w9,w14,w19,w33,w42,w55]) (BT.node 1 (BT.leaf [w4,w9,w14,w19,w33,w42,w51,w55]) (BT.leaf [w4,w6,w9,w18,w19,w33,w42,w51]))))) (BT.node 6 (BT.node 3 (BT.node 1 (BT.leaf [w4,w6,w14,w18,w19,w33,w42,w51]) (BT.node 1 (BT.leaf [w4,w6,w14,w23,w33,w42,w51]) (BT.leaf [w4,w6,w9,w14,w23,w33,w42,w51]))) (BT.node 1 (BT.leaf [w4,w6,w14,w19,w23,w33,w42,w51]) (BT.node 1 (BT.leaf [w4,w6,w9,w14,w19,w37,w42,w51]) (BT.leaf [w4,w6,w14,w19,w33,w37,w42,w51])))) (BT.node 3 (BT.node 1 (BT.leaf [w4,w6,w9,w14,w19,w33,w46,w51]) (BT.node 1 (BT.leaf [w4,w6,w14,w19,w33,w42,w46,w51]) (BT.leaf [w4,w6,w9,w14,w24,w33,w42,w51]))) (BT.node 2 (BT.node 1 (BT.leaf [w4,w6,w9,w14,w19,w39,w42,w51]) (BT.leaf [w4,w6,w9,w19,w33,w39,w42,w51])) (BT.node 1 (BT.leaf [w4,w6,w9,w14,w19,w33,w48,w51]) (BT.leaf [w4,w6,w9,w19,w33,w42,w48,w51])))))) (BT.node 12 (BT.node 6 (BT.node 3 (BT.node 1 (BT.leaf [w4,w6,w9,w14,w19,w33,w42,w56]) (BT.node 1 (BT.leaf [w4,w6,w9,w14,w19,w33,w50,w51]) (BT.leaf [w4,w6,w9,w14,w19,w33,w42,w58]))) (BT.node 1 (BT.leaf [w4,w6,w9,w14,w33,w42,w51,w58]) (BT.node 1 (BT.leaf [w4,w6,w9,w14,w19,w33,w51,w63]) (BT.leaf [w4,w6,w9,w14,w19,w42,w51,w63])))) (BT.node 3 (BT.node 1 (BT.leaf [w4,w6,w9,w14,w19,w33,w42,w60]) (BT.node 1 (BT.leaf [w6,w9,w14,w19,w33,w42,w51,w67]) (BT.leaf [w4,w9,w14,w19,w33,w42,w51,w66]))) (BT.node 1 (BT.leaf [w4,w6,w14,w19,w33,w42,w51,w65]) (BT.node 1 (BT.leaf [w4,w6,w9,w19,w33,w42,w51,w64]) (BT.leaf [w4,w6,w9,w14,w33,w42,w51,w59]))))) (BT.node 6 (BT.node 3 (BT.node 1 (BT.leaf [w4,w6,w9,w14,w19,w42,w49,w51]) (BT.node 1 (BT.leaf [w4,w6,w9,w14,w19,w33,w40,w51]) (BT.leaf [w4,w6,w9,w14,w19,w32,w33,w42]))) (BT.node 1 (BT.leaf [w4,w7,w9,w14,w19,w33,w42,w51]) (BT.node 1 (BT.leaf [w4,w6,w9,w14,w20,w33,w42,w51]) (BT.leaf [w4,w6,w9,w14,w19,w33,w42,w52])))) (BT.node 3 (BT.node 1 (BT.leaf [w3,w6,w12,w14,w19,w33,w42,w51]) (BT.node 1 (BT.leaf [w3,w6,w9,w14,w19,w35,w42,w51]) (BT.leaf [w3,w4,w9,w14,w19,w36,w42,w51]))) (BT.node 2 (BT.node 1 (BT.leaf [w3,w4,w6,w14,w23,w33,w42,w51]) (BT.leaf [w3,w4,w6,w9,w24,w33,w42,w51])) (BT.node 1 (BT.leaf [w3,w4,w6,w9,w19,w33,w42,w56]) (BT.leaf [w3,w4,w6,w9,w14,w19,w33,w60]))))))) (BT.node 25 (BT.node 12 (BT.node 6 (BT.node 3 (BT.node 1 (BT.leaf [w3,w4,w11,w19,w25,w33,w42,w51]) (BT.node 1 (BT.leaf [w4,w9,w11,w19,w25,w33,w42,w51]) (BT.leaf [w3,w4,w9,w19,w26,w33,w42,w51]))) (BT.node 1 (BT.leaf [w3,w4,w9,w19,w25,w33,w43,w51]) (BT.node 1 (BT.leaf [w4,w9,w19,w25,w33,w34,w42,w51]) (BT.leaf [w3,w4,w9,w19,w25,w33,w42,w52])))) (BT.node 3 (BT.node 1 (BT.leaf [w3,w4,w12,w19,w25,w33,w42,w51]) (BT.node 1 (BT.leaf [w3,w4,w9,w19,w27,w33,w42,w51]) (BT.leaf [w3,w9,w19,w21,w25,w33,w42,w51]))) (BT.node 1 (BT.leaf [w3,w9,w19,w25,w33,w44,w51]) (BT.node 1 (BT.leaf [w3,w4,w9,w19,w25,w33,w44,w51]) (BT.leaf [w3,w9,w19,w25,w33,w35,w42,w51]))))) (BT.node 6 (BT.node 3 (BT.node 1 (BT.leaf [w3,w4,w9,w19,w25,w33,w42,w53]) (BT.node 1 (BT.leaf [w3,w9,w19,w25,w33,w42,w51,w53]) (BT.leaf [w3,w4,w9,w19,w25,w33,w46,w51]))) (BT.node 1 (BT.leaf [w3,w4,w19,w25,w33,w37,w42,w51]) (BT.node 1 (BT.leaf [w3,w4,w19,w25,w33,w42,w54]) (BT.leaf [w3,w4,w9,w19,w25,w33,w42,w54])))) (BT.node 3 (BT.node 1 (BT.leaf [w3,w4,w19,w25,w33,w42,w51,w54]) (BT.node 1 (BT.leaf [w3,w4,w9,w19,w31,w33,w42,w51]) (BT.leaf [w3,w4,w9,w19,w25,w33,w47,w51]))) (BT.node 2 (BT.node 1 (BT.leaf [w1,w3,w4,w9,w19,w25,w33,w51]) (BT.leaf [w3,w4,w9,w19,w33,w41,w42,w51])) (BT.node 1 (BT.leaf [w3,w4,w9,w19,w25,w33,w42,w58]) (BT.leaf [w3,w4,w9,w19,w33,w42,w51,w61])))))) (BT.node 12 (BT.node 6 (BT.node 3 (BT.node 1 (BT.leaf [w3,w4,w9,w19,w25,w33,w51,w63]) (BT.node 1 (BT.leaf [w3,w4,w9,w19,w25,w33,w51,w60]) (BT.leaf [w4,w9,w19,w25,w33,w42,w51,w68]))) (BT.node 1 (BT.leaf [w3,w9,w19,w25,w33,w42,w51,w67]) (BT.node 1 (BT.leaf [w3,w4,w19,w25,w33,w42,w51,w65]) (BT.leaf [w3,w4,w9,w19,w33,w42,w51,w59])))) (BT.node 3 (BT.node 1 (BT.leaf [w3,w4,w9,w19,w25,w33,w40,w51]) (BT.node 1 (BT.leaf [w3,w4,w9,w19,w25,w32,w33,w42]) (BT.leaf [w6,w7,w9,w19,w25,w33,w42,w51]))) (BT.node 1 (BT.leaf [w3,w6,w11,w19,w25,w33,w42,w51]) (BT.node 1 (BT.leaf [w6,w9,w11,w19,w25,w33,w42,w51]) (BT.leaf [w3,w6,w9,w19,w25,w33,w43,w51]))))) (BT.node 6 (BT.node 3 (BT.node 1 (BT.leaf [w6,w9,w19,w25,w33,w34,w42,w51]) (BT.node 1 (BT.leaf [w3,w6,w9,w19,w28,w33,w42,w51]) (BT.leaf [w3,w9,w19,w22,w25,w33,w42,w51]))) (BT.node 1 (BT.leaf [w3,w9,w19,w25,w33,w45,w51]) (BT.node 1 (BT.leaf [w3,w6,w9,w19,w25,w33,w45,w51]) (BT.leaf [w3,w9,w19,w25,w33,w36,w42,w51])))) (BT.node 3 (BT.node 1 (BT.leaf [w3,w6,w9,w19,w25,w33,w42,w55]) (BT.node 1 (BT.leaf [w3,w9,w19,w25,w33,w42,w51,w55]) (BT.leaf [w3,w6,w9,w19,w29,w33,w42,w51]))) (BT.node 2 (BT.node 1 (BT.leaf [w3,w6,w9,w19,w25,w33,w46,w51]) (BT.leaf [w3,w6,w19,w25,w33,w37,w42,w51])) (BT.node 1 (BT.leaf [w3,w6,w19,w25,w33,w42,w51,w54]) (BT.leaf [w3,w6,w9,w19,w31,w33,w42,w51]))))))))) (BT.node 99 (BT.node 49 (BT.node 24 (BT.node 12 (BT.node 6 (BT.node 3 (BT.node 1 (BT.leaf [w3,w6,w9,w19,w25,w33,w47,w51]) (BT.node 1 (BT.leaf [w1,w3,w6,w9,w19,w25,w33,w51]) (BT.leaf [w3,w6,w9,w19,w33,w41,w42,w51]))) (BT.node 1 (BT.leaf [w3,w6,w9,w19,w25,w33,w42,w58]) (BT.node 1 (BT.leaf [w3,w6,w9,w19,w33,w42,w51,w61]) (BT.leaf [w3,w6,w9,w19,w25,w33,w51,w63])))) (BT.node 3 (BT.node 1 (BT.leaf [w3,w6,w9,w19,w25,w33,w51,w60]) (BT.node 1 (BT.leaf [w6,w9,w19,w25,w33,w42,w51,w68]) (BT.leaf [w3,w9,w19,w25,w33,w42,w51,w66]))) (BT.node 1 (BT.leaf [w3,w6,w19,w25,w33,w42,w51,w65]) (BT.node 1 (BT.leaf [w3,w6,w9,w19,w33,w42,w51,w59]) (BT.leaf [w3,w6,w9,w19,w25,w33,w40,w51]))))) (BT.node 6 (BT.node 3 (BT.node 1 (BT.leaf [w3,w6,w9,w19,w25,w32,w33,w42]) (BT.node 1 (BT.leaf [w4,w7,w9,w19,w25,w33,w42,w51]) (BT.leaf [w3,w6,w12,w19,w25,w33,w42,w51]))) (BT.node 1 (BT.leaf [w3,w6,w9,w19,w25,w33,w44,w51]) (BT.node 1 (BT.leaf [w3,w4,w9,w19,w25,w33,w45,w51]) (BT.leaf [w3,w4,w6,w19,w25,w33,w42,w54])))) (BT.node 3 (BT.node 1 (BT.leaf [w3,w4,w6,w9,w19,w33,w47,w51]) (BT.node 1 (BT.leaf [w1,w3,w4,w6,w9,w25,w33,w51]) (BT.leaf [w3,w4,w6,w9,w19,w25,w33,w60]))) (BT.node 1 (BT.leaf [w3,w4,w15,w19,w25,w33,w42,w51]) (BT.node 1 (BT.leaf [w4,w14,w15,w19,w25,w33,w42,w51]) (BT.leaf [w4,w14,w19,w26,w33,w42,w51])))))) (BT.node 12 (BT.node 6 (BT.node 3 (BT.node 1 (BT.leaf [w3,w4,w14,w19,w26,w33,w42,w51]) (BT.node 1 (BT.leaf [w4,w14,w19,w20,w25,w33,w42,w51]) (BT.leaf [w3,w4,w14,w19,w25,w33,w43,w51]))) (BT.node 1 (BT.leaf [w4,w14,w19,w25,w33,w34,w42,w51]) (BT.node 1 (BT.leaf [w3,w4,w14,w19,w25,w33,w42,w52]) (BT.leaf [w3,w16,w19,w25,w33,w42,w51])))) (BT.node 3 (BT.node 1 (BT.leaf [w3,w4,w16,w19,w25,w33,w42,w51]) (BT.node 1 (BT.leaf [w3,w14,w16,w19,w25,w33,w42,w51]) (BT.leaf [w3,w4,w14,w19,w27,w33,w42,w51]))) (BT.node 1 (BT.leaf [w3,w14,w19,w21,w25,w33,w42,w51]) (BT.node 1 (BT.leaf [w3,w14,w19,w25,w33,w44,w51]) (BT.leaf [w3,w4,w14,w19,w25,w33,w44,w51]))))) (BT.node 6 (BT.node 3 (BT.node 1 (BT.leaf [w3,w14,w19,w25,w33,w35,w42,w51]) (BT.node 1 (BT.leaf [w3,w4,w14,w19,w25,w33,w42,w53]) (BT.leaf [w3,w14,w19,w25,w33,w42,w51,w53]))) (BT.node 1 (BT.leaf [w3,w4,w14,w19,w25,w33,w48,w51]) (BT.node 1 (BT.leaf [w3,w4,w19,w25,w33,w39,w42,w51]) (BT.leaf [w3,w4,w19,w25,w33,w42,w51,w56])))) (BT.node 3 (BT.node 1 (BT.leaf [w3,w4,w14,w19,w31,w33,w42,w51]) (BT.node 1 (BT.leaf [w3,w4,w14,w19,w41,w42,w51]) (BT.leaf [w3,w4,w14,w19,w25,w33,w50,w51]))) (BT.node 2 (BT.node 1 (BT.leaf [w3,w4,w14,w19,w33,w41,w42,w51]) (BT.leaf [w3,w4,w14,w19,w25,w33,w42,w58])) (BT.node 1 (BT.leaf [w3,w4,w14,w19,w33,w42,w51,w61]) (BT.leaf [w3,w4,w14,w19,w25,w33,w51,w63]))))))) (BT.node 25 (BT.node 12 (BT.node 6 (BT.node 3 (BT.node 1 (BT.leaf [w3,w4,w14,w19,w25,w33,w51,w60]) (BT.node 1 (BT.leaf [w4,w14,w19,w25,w33,w42,w51,w68]) (BT.leaf [w3,w14,w19,w25,w33,w42,w51,w67]))) (BT.node 1 (BT.leaf [w3,w4,w19,w25,w33,w42,w51,w64]) (BT.node 1 (BT.leaf [w3,w4,w14,w19,w33,w42,w51,w59]) (BT.leaf [w3,w4,w14,w19,w25,w33,w40,w51])))) (BT.node 3 (BT.node 1 (BT.leaf [w3,w4,w14,w19,w25,w32,w33,w42]) (BT.node 1 (BT.leaf [w3,w6,w15,w19,w25,w33,w42,w51]) (BT.leaf [w6,w14,w15,w19,w25,w33,w42,w51]))) (BT.node 1 (BT.leaf [w6,w14,w19,w20,w25,w33,w42,w51]) (BT.node 1 (BT.leaf [w3,w6,w14,w19,w25,w33,w43,w51]) (BT.leaf [w6,w14,w19,w25,w33,w34,w42,w51]))))) (BT.node 6 (BT.node 3 (BT.node 1 (BT.leaf [w3,w14,w17,w19,w25,w33,w42,w51]) (BT.node 1 (BT.leaf [w3,w6,w14,w19,w28,w33,w42,w51]) (BT.leaf [w3,w14,w19,w22,w25,w33,w42,w51]))) (BT.node 1 (BT.leaf [w3,w14,w19,w25,w33,w36,w42,w51]) (BT.node 1 (BT.leaf [w3,w6,w14,w19,w25,w33,w42,w55]) (BT.leaf [w3,w14,w19,w25,w33,w42,w51,w55])))) (BT.node 3 (BT.node 1 (BT.leaf [w3,w6,w14,w19,w25,w33,w48,w51]) (BT.node 1 (BT.leaf [w3,w6,w19,w25,w33,w39,w42,w51]) (BT.leaf [w3,w6,w19,w25,w33,w42,w51,w56]))) (BT.node 2 (BT.node 1 (BT.leaf [w3,w6,w14,w19,w31,w33,w42,w51]) (BT.leaf [w3,w6,w14,w19,w41,w42,w51])) (BT.node 1 (BT.leaf [w3,w6,w14,w19,w25,w33,w50,w51]) (BT.leaf [w3,w6,w14,w19,w33,w41,w42,w51])))))) (BT.node 12 (BT.node 6 (BT.node 3 (BT.node 1 (BT.leaf [w3,w6,w14,w19,w25,w33,w42,w58]) (BT.node 1 (BT.leaf [w3,w6,w14,w19,w33,w42,w51,w61]) (BT.leaf [w3,w6,w14,w19,w25,w33,w51,w63]))) (BT.node 1 (BT.leaf [w3,w6,w14,w19,w25,w33,w51,w60]) (BT.node 1 (BT.leaf [w6,w14,w19,w25,w33,w42,w51,w68]) (BT.leaf [w3,w14,w19,w25,w33,w42,w51,w66])))) (BT.node 3 (BT.node 1 (BT.leaf [w3,w6,w19,w25,w33,w42,w51,w64]) (BT.node 1 (BT.leaf [w3,w6,w14,w19,w33,w42,w51,w59]) (BT.leaf [w3,w6,w14,w19,w25,w33,w40,w51]))) (BT.node 1 (BT.leaf [w3,w6,w14,w19,w25,w32,w33,w42]) (BT.node 1 (BT.leaf [w4,w6,w14,w19,w26,w33,w42,w51]) (BT.leaf [w3,w6,w16,w19,w25,w33,w42,w51]))))) (BT.node 6 (BT.node 3 (BT.node 1 (BT.leaf [w3,w6,w14,w19,w25,w33,w44,w51]) (BT.node 1 (BT.leaf [w3,w4,w6,w19,w25,w33,w42,w56]) (BT.leaf [w3,w4,w6,w14,w19,w41,w42,w51]))) (BT.node 1 (BT.leaf [w3,w4,w6,w14,w19,w25,w33,w60]) (BT.node 1 (BT.leaf [w9,w14,w16,w19,w25,w33,w42,w51]) (BT.leaf [w4,w9,w14,w19,w27,w33,w42,w51])))) (BT.node 3 (BT.node 1 (BT.leaf [w9,w14,w19,w21,w25,w33,w42,w51]) (BT.node 1 (BT.leaf [w9,w14,w19,w25,w33,w35,w42,w51]) (BT.leaf [w4,w9,w14,w19,w25,w33,w42,w53]))) (BT.node 2 (BT.node 1 (BT.leaf [w9,w14,w19,w25,w33,w42,w51,w53]) (BT.leaf [w4,w9,w18,w19,w25,w33,w42,w51])) (BT.node 1 (BT.leaf [w4,w14,w18,w19,w25,w33,w42,w51]) (BT.leaf [w4,w14,w19,w23,w25,w33,w42,w51])))))))) (BT.node 50 (BT.node 25 (BT.node 12 (BT.node 6 (BT.node 3 (BT.node 1 (BT.leaf [w4,w9,w14,w19,w25,w33,w46,w51]) (BT.node 1 (BT.leaf [w4,w14,w19,w25,w33,w37,w42,w51]) (BT.leaf [w4,w9,w14,w19,w25,w33,w42,w54]))) (BT.node 1 (BT.leaf [w4,w9,w14,w19,w25,w33,w48,w51]) (BT.node 1 (BT.leaf [w4,w9,w19,w25,w33,w39,w42,w51]) (BT.leaf [w4,w9,w14,w19,w31,w33,w42,w51])))) (BT.node 3 (BT.node 1 (BT.leaf [w4,w9,w14,w19,w41,w42,w51]) (BT.node 1 (BT.leaf [w4,w9,w14,w19,w25,w33,w50,w51]) (BT.leaf [w4,w9,w14,w19,w33,w41,w42,w51]))) (BT.node 1 (BT.leaf [w4,w9,w14,w19,w25,w33,w42,w58]) (BT.node 1 (BT.leaf [w4,w9,w14,w19,w33,w42,w51,w61]) (BT.leaf [w4,w9,w14,w19,w25,w33,w51,w63]))))) (BT.node 6 (BT.node 3 (BT.node 1 (BT.leaf [w9,w14,w19,w25,w33,w42,w51,w67]) (BT.node 1 (BT.leaf [w4,w14,w19,w25,w33,w42,w51,w65]) (BT.leaf [w4,w9,w19,w25,w33,w42,w51,w64]))) (BT.node 1 (BT.leaf [w4,w9,w14,w19,w33,w42,w51,w59]) (BT.node 1 (BT.leaf [w4,w9,w14,w19,w25,w33,w40,w51]) (BT.leaf [w4,w9,w14,w19,w25,w32,w33,w42])))) (BT.node 3 (BT.node 1 (BT.leaf [w4,w9,w14,w19,w26,w33,w42,w51]) (BT.node 1 (BT.leaf [w4,w9,w14,w19,w25,w33,w42,w52]) (BT.leaf [w3,w9,w16,w19,w25,w33,w42,w51]))) (BT.node 2 (BT.node 1 (BT.leaf [w3,w9,w14,w19,w25,w33,w44,w51]) (BT.leaf [w3,w4,w14,w19,w25,w33,w42,w54])) (BT.node 1 (BT.leaf [w3,w4,w9,w14,w19,w41,w42,w51]) (BT.leaf [w9,w17,w19,w25,w33,w42,w51])))))) (BT.node 12 (BT.node 6 (BT.node 3 (BT.node 1 (BT.leaf [w6,w9,w17,w19,w25,w33,w42,w51]) (BT.node 1 (BT.leaf [w9,w14,w17,w19,w25,w33,w42,w51]) (BT.leaf [w6,w9,w14,w19,w28,w33,w42,w51]))) (BT.node 1 (BT.leaf [w9,w14,w19,w22,w25,w33,w42,w51]) (BT.node 1 (BT.leaf [w9,w14,w19,w25,w33,w45,w51]) (BT.leaf [w6,w9,w14,w19,w25,w33,w45,w51])))) (BT.node 3 (BT.node 1 (BT.leaf [w9,w14,w19,w25,w33,w36,w42,w51]) (BT.node 1 (BT.leaf [w6,w9,w14,w19,w25,w33,w42,w55]) (BT.leaf [w9,w14,w19,w25,w33,w42,w51,w55]))) (BT.node 1 (BT.leaf [w6,w9,w18,w19,w25,w33,w42,w51]) (BT.node 1 (BT.leaf [w6,w14,w18,w19,w25,w33,w42,w51]) (BT.leaf [w6,w14,w19,w29,w33,w42,w51]))))) (BT.node 6 (BT.node 3 (BT.node 1 (BT.leaf [w6,w9,w14,w19,w29,w33,w42,w51]) (BT.node 1 (BT.leaf [w6,w14,w19,w23,w25,w33,w42,w51]) (BT.leaf [w6,w9,w14,w19,w25,w33,w46,w51]))) (BT.node 1 (BT.leaf [w6,w14,w19,w25,w33,w37,w42,w51]) (BT.node 1 (BT.leaf [w6,w9,w14,w19,w25,w33,w48,w51]) (BT.leaf [w6,w9,w19,w25,w33,w39,w42,w51])))) (BT.node 3 (BT.node 1 (BT.leaf [w6,w9,w14,w19,w31,w33,w42,w51]) (BT.node 1 (BT.leaf [w6,w9,w14,w19,w41,w42,w51]) (BT.leaf [w6,w9,w14,w19,w25,w33,w50,w51]))) (BT.node 2 (BT.node 1 (BT.leaf [w6,w9,w14,w19,w33,w41,w42,w51]) (BT.leaf [w6,w9,w14,w19,w25,w33,w42,w58])) (BT.node 1 (BT.leaf [w6,w9,w14,w19,w33,w42,w51,w61]) (BT.leaf [w6,w9,w14,w19,w25,w33,w51,w63]))))))) (BT.node 25 (BT.node 12 (BT.node 6 (BT.node 3 (BT.node 1 (BT.leaf [w9,w14,w19,w25,w33,w42,w51,w66]) (BT.node 1 (BT.leaf [w6,w14,w19,w25,w33,w42,w51,w65]) (BT.leaf [w6,w9,w19,w25,w33,w42,w51,w64]))) (BT.node 1 (BT.leaf [w6,w9,w14,w19,w33,w42,w51,w59]) (BT.node 1 (BT.leaf [w6,w9,w14,w19,w25,w33,w40,w51]) (BT.leaf [w6,w9,w14,w19,w25,w32,w33,w42])))) (BT.node 3 (BT.node 1 (BT.leaf [w3,w9,w17,w19,w25,w33,w42,w51]) (BT.node 1 (BT.leaf [w3,w9,w14,w19,w25,w33,w45,w51]) (BT.leaf [w3,w6,w14,w19,w29,w33,w42,w51]))) (BT.node 1 (BT.leaf [w3,w6,w9,w14,w19,w41,w42,w51]) (BT.node 1 (BT.leaf [w4,w9,w17,w19,w25,w33,w42,w51]) (BT.leaf [w4,w9,w14,w19,w25,w33,w45,w51]))))) (BT.node 6 (BT.node 3 (BT.node 1 (BT.leaf [w4,w6,w14,w19,w29,w33,w42,w51]) (BT.node 1 (BT.leaf [w4,w6,w9,w14,w19,w41,w42,w51]) (BT.leaf [w2,w6,w9,w14,w19,w25,w33,w42,w51]))) (BT.node 1 (BT.leaf [w5,w6,w9,w14,w19,w25,w33,w42,w51]) (BT.node 1 (BT.leaf [w3,w5,w6,w9,w14,w19,w25,w33,w42,w51]) (BT.leaf [w4,w5,w6,w9,w14,w19,w25,w33,w42,w51])))) (BT.node 3 (BT.node 1 (BT.leaf [w4,w7,w9,w14,w19,w25,w33,w42,w51]) (BT.node 1 (BT.leaf [w4,w6,w9,w14,w19,w26,w33,w42,w51]) (BT.leaf [w0,w3,w4,w6,w9,w14,w19,w25,w33,w42]))) (BT.node 2 (BT.node 1 (BT.leaf [w4,w6,w9,w14,w19,w25,w33,w42,w52]) (BT.leaf [w3,w6,w12,w14,w19,w25,w33,w42,w51])) (BT.node 1 (BT.leaf [w3,w6,w9,w16,w19,w25,w33,w42,w51]) (BT.leaf [w3,w6,w9,w14,w19,w25,w33,w44,w51])))))) (BT.node 12 (BT.node 6 (BT.node 3 (BT.node 1 (BT.leaf [w3,w4,w10,w14,w19,w25,w33,w42,w51]) (BT.node 1 (BT.leaf [w3,w4,w6,w10,w14,w19,w25,w33,w42,w51]) (BT.leaf [w3,w4,w9,w10,w14,w19,w25,w33,w42,w51]))) (BT.node 1 (BT.leaf [w3,w4,w9,w17,w19,w25,w33,w42,w51]) (BT.node 1 (BT.leaf [w3,w4,w9,w14,w19,w25,w33,w45,w51]) (BT.leaf [w3,w4,w6,w9,w14,w19,w25,w33,w42,w55])))) (BT.node 3 (BT.node 1 (BT.leaf [w3,w4,w6,w14,w19,w29,w33,w42,w51]) (BT.node 1 (BT.leaf [w3,w4,w6,w14,w19,w25,w33,w42,w54]) (BT.leaf [w3,w4,w6,w9,w14,w19,w25,w33,w42,w54]))) (BT.node 1 (BT.leaf [w3,w4,w6,w14,w19,w25,w33,w42,w51,w54]) (BT.node 1 (BT.leaf [w3,w4,w6,w9,w19,w30,w33,w42,w51]) (BT.leaf [w3,w4,w6,w9,w14,w19,w30,w33,w42,w51]))))) (BT.node 6 (BT.node 3 (BT.node 1 (BT.leaf [w3,w4,w6,w9,w19,w24,w25,w33,w42,w51]) (BT.node 1 (BT.leaf [w3,w4,w6,w9,w19,w25,w33,w39,w42,w51]) (BT.leaf [w3,w4,w6,w9,w19,w25,w33,w42,w56]))) (BT.node 1 (BT.leaf [w3,w4,w6,w9,w14,w19,w25,w33,w42,w56]) (BT.node 1 (BT.leaf [w3,w4,w6,w9,w19,w25,w33,w42,w51,w56]) (BT.leaf [w3,w4,w6,w9,w14,w19,w33,w47,w51])))) (BT.node 3 (BT.node 1 (BT.leaf [w3,w4,w6,w9,w14,w19,w25,w33,w47,w51]) (BT.node 1 (BT.leaf [w3,w4,w6,w9,w14,w19,w33,w42,w47,w51]) (BT.leaf [w3,w4,w6,w9,w14,w19,w41,w42,w51]))) (BT.node 2 (BT.node 1 (BT.leaf [w3,w4,w6,w9,w14,w19,w25,w33,w42,w58]) (BT.leaf [w3,w4,w6,w9,w14,w19,w25,w33,w60])) (BT.node 1 (BT.leaf [w3,w4,w6,w9,w14,w19,w25,w33,w42,w57]) (BT.leaf [w3,w4,w6,w9,w14,w19,w25,w33,w51,w60]))))))))))
def R1_reps : List (List ℕ) := btToList R1_bt
def WITS1 : List (ℕ × ℕ) := [(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(1,7),(1,8),(0,9),(0,10),(0,11),(0,12),(0,13),(0,14),(0,15),(0,16),(1,17),(0,18),(0,19),(1,20),(0,21),(0,22),(0,23),(1,24),(0,25),(0,26),(1,27),(0,28),(0,29),(0,30),(0,31),(0,32),(0,33),(1,34),(1,35),(0,36),(0,37),(1,38),(0,39),(0,40),(0,41),(1,42),(1,43),(0,44),(0,45),(0,46),(0,47),(0,48),(1,49),(0,50),(1,51),(1,0),(1,1),(1,2),(1,3),(1,4),(1,5),(1,6),(1,10),(0,7),(0,8),(1,9),(1,11),(1,12),(1,13),(1,14),(1,15),(1,16),(1,19),(0,20),(0,17),(1,18),(1,21),(1,22),(1,23),(1,26),(0,27),(0,24),(1,25),(1,28),(1,29),(1,30),(1,31),(1,32),(1,33),(1,36),(1,37),(0,38),(0,34),(0,35),(1,39),(1,40),(0,42),(1,41),(0,43),(1,44),(1,45),(1,46),(1,47),(1,48),(1,50),(0,49),(0,51),(0,52),(0,53),(0,54),(0,55),(0,56),(1,57),(0,57),(1,58),(0,59),(0,58),(1,59),(0,60),(0,61),(0,62),(1,63),(0,64),(0,63),(1,64),(1,65),(0,65),(0,66),(1,67),(0,68),(0,67),(1,68),(1,69),(0,69),(1,70),(0,71),(0,70),(1,71),(0,72),(1,72),(1,73),(1,74),(1,75),(0,76),(1,76),(0,73),(0,74),(0,75),(0,77),(1,77),(0,78),(0,79),(0,80),(0,81),(1,82),(0,82),(1,83),(0,83),(0,84),(0,85),(0,86),(1,87),(1,88),(0,89),(0,87),(0,88),(1,89),(1,90),(0,91),(0,90),(1,91),(0,92),(0,93),(0,94),(1,95),(0,96),(0,95),(1,96),(1,97),(0,97),(1,98),(0,99),(0,98),(1,99),(1,100),(0,100),(1,101),(0,102),(0,101),(1,102),(0,103),(1,103),(1,104),(0,105),(1,105),(0,104),(0,106),(1,106),(0,107),(0,108),(0,109),(0,110),(1,111),(0,111),(1,112),(0,112),(0,113),(0,114),(1,115),(0,116),(0,115),(1,116),(0,117),(0,118),(1,119),(0,120),(0,119),(1,120),(1,121),(0,121),(0,122),(0,123),(0,124),(1,124),(1,125),(0,126),(0,125),(1,126),(1,127),(0,127),(1,128),(0,129),(0,128),(1,129),(0,130),(1,130),(1,131),(0,132),(1,132),(0,131),(0,133),(1,133),(0,134),(0,135),(0,136),(0,137),(1,138),(0,138),(1,139),(0,139),(0,140),(0,141),(0,142),(1,143),(0,143),(0,144),(0,145),(1,146),(0,146),(0,147),(1,148),(0,148),(1,149),(0,149),(0,150),(0,151),(0,152),(0,153),(0,154),(0,155),(0,156),(0,157),(0,158),(0,159),(0,160),(0,161),(0,162),(0,163),(0,164),(0,165),(0,166),(0,167),(0,168),(0,169),(0,170),(0,171),(0,172),(0,173),(0,174),(0,175),(0,176),(0,177),(0,178),(0,179),(0,180),(0,181),(0,182),(0,183),(0,184),(0,185),(0,186),(0,187),(0,188),(0,189),(0,190),(0,191),(0,192),(1,193),(0,194),(0,195),(0,196),(0,197),(0,198),(0,199),(0,200),(0,201),(0,202),(0,203),(0,204),(0,205),(0,206),(0,207),(0,208),(0,209),(0,210),(1,211),(1,212),(1,213),(1,214),(1,215),(1,216),(1,217),(1,218),(1,219),(1,220),(1,221),(1,222),(1,223),(1,224),(1,225),(1,226),(1,227),(1,228),(1,229),(1,230),(1,231),(1,232),(1,233),(1,234),(1,235),(1,236),(1,237),(1,238),(1,239),(1,240),(1,241),(1,242),(1,243),(1,244),(1,245),(1,246),(1,247),(1,248),(1,249),(1,250),(1,251),(1,252),(1,253),(0,254),(1,255),(1,256),(1,257),(1,258),(1,259),(1,260),(1,261),(1,262),(0,263),(1,264),(1,265),(0,266),(0,267),(0,268),(0,269),(1,270),(1,271),(0,272),(0,273),(0,274),(0,275),(0,276),(0,277),(0,278),(0,279),(0,280),(1,281),(0,282),(0,283),(1,284),(0,285),(0,286),(0,287),(0,288),(0,289),(0,290),(0,291),(0,292),(0,293),(0,294),(0,295),(0,296),(0,297),(1,298),(1,299),(0,300),(0,301),(0,302),(0,303),(1,304),(0,305),(1,306),(0,307),(0,308),(0,309),(0,310),(0,311),(0,312),(0,313),(0,314),(1,315),(0,316),(1,317),(0,318),(0,319),(0,320),(0,321),(0,322),(0,323),(0,324),(0,325),(0,326),(0,327),(0,328),(0,329),(1,330),(0,331),(0,332),(1,333),(0,334),(0,335),(0,336),(0,337),(0,338),(0,339),(0,340),(1,341),(1,342),(0,343),(0,344),(0,345),(0,346),(0,347),(1,348),(1,349),(0,350),(0,351),(0,352),(0,353),(1,354),(0,355),(1,356),(0,357),(0,358),(0,359),(0,360),(0,361),(0,362),(0,363),(0,364),(1,365),(0,366),(1,367),(0,368),(0,369),(1,370),(0,371),(0,372),(0,373),(0,374),(0,375),(1,376),(0,377),(1,378),(0,379),(0,380),(0,381),(0,211),(0,212),(0,213),(0,214),(0,215),(0,216),(0,217),(0,218),(0,219),(0,220),(0,221),(0,222),(0,223),(0,224),(0,225),(0,226),(0,227),(0,228),(0,229),(0,230),(0,231),(0,232),(0,233),(0,234),(0,235),(0,236),(0,237),(0,238),(0,239),(0,240),(0,241),(0,242),(0,243),(0,244),(0,245),(0,246),(0,247),(0,248),(0,249),(0,250),(0,251),(0,252),(0,253),(1,254),(0,255),(0,256),(0,257),(0,258),(0,259),(0,260),(0,261),(0,262),(1,263),(0,264),(0,265),(1,151),(1,152),(1,153),(1,154),(1,155),(1,156),(1,157),(1,158),(1,159),(1,160),(1,161),(1,162),(1,163),(1,164),(1,165),(1,166),(1,167),(1,168),(1,169),(1,170),(1,171),(1,172),(1,173),(1,174),(1,175),(1,176),(1,177),(1,178),(1,179),(1,180),(1,181),(1,182),(1,183),(1,184),(1,185),(1,186),(1,187),(1,188),(1,189),(1,190),(1,191),(1,192),(0,193),(1,194),(1,195),(1,196),(1,197),(1,198),(1,199),(1,200),(1,201),(1,202),(1,203),(1,204),(1,205),(1,206),(1,207),(1,208),(1,209),(1,210),(1,266),(1,267),(1,268),(1,269),(1,273),(0,270),(0,271),(1,272),(1,274),(1,275),(1,276),(1,277),(1,278),(1,279),(1,280),(1,283),(0,284),(0,281),(1,282),(1,285),(1,286),(1,287),(1,288),(1,289),(1,290),(1,291),(1,292),(1,293),(1,294),(1,295),(1,296),(1,297),(0,299),(0,298),(1,300),(1,301),(1,302),(0,304),(1,303),(1,307),(1,308),(1,309),(1,305),(0,306),(1,310),(1,311),(1,312),(1,313),(1,314),(1,316),(0,315),(0,317),(1,318),(1,319),(1,320),(1,321),(1,322),(1,323),(1,324),(1,325),(1,326),(1,327),(1,328),(1,329),(1,332),(0,333),(0,330),(1,331),(1,334),(1,335),(1,336),(1,337),(1,338),(1,339),(1,340),(1,344),(0,341),(0,342),(1,343),(1,345),(1,346),(1,347),(0,349),(0,348),(1,350),(1,351),(1,352),(0,354),(1,353),(1,357),(1,358),(1,359),(1,355),(0,356),(1,360),(1,361),(1,362),(1,363),(1,364),(1,366),(0,365),(0,367),(1,368),(1,369),(0,370),(1,371),(1,372),(1,373),(1,374),(1,375),(0,376),(1,377),(1,379),(0,378),(1,380),(1,381),(0,382),(0,383),(0,384),(0,385),(0,386),(0,387),(0,388),(0,389),(0,390),(0,391),(0,392),(0,393),(0,394),(0,395),(0,396),(0,397),(0,398),(0,399),(0,400),(0,401),(0,402),(0,403),(0,404),(0,405),(0,406),(0,407),(0,408),(0,409),(0,410),(0,411),(0,412),(0,413),(0,414),(0,415),(0,416),(0,417),(0,418),(0,419),(0,420),(0,421),(0,422),(0,423),(0,424),(0,425),(0,426),(0,427),(0,428),(0,429),(0,430),(0,431),(0,432),(0,433),(1,434),(0,435),(0,436),(0,437),(0,438),(0,439),(0,440),(0,441),(0,442),(0,443),(0,444),(0,445),(0,446),(0,447),(0,448),(0,449),(0,450),(0,451),(0,452),(0,453),(0,454),(0,455),(0,456),(0,457),(0,458),(0,459),(0,460),(0,461),(0,462),(0,463),(0,464),(0,465),(0,466),(0,467),(0,468),(0,469),(0,470),(0,471),(0,472),(0,473),(0,474),(0,475),(0,476),(0,477),(0,478),(0,479),(0,480),(0,481),(0,482),(0,483),(0,484),(0,485),(1,486),(0,487),(0,488),(0,489),(0,490),(0,491),(0,492),(0,493),(0,494),(0,495),(0,496),(0,497),(0,498),(0,499),(0,500),(0,501),(0,502),(0,503),(0,504),(0,505),(0,506),(0,507),(0,508),(0,509),(0,510),(0,511),(0,512),(0,513),(0,514),(0,515),(0,516),(0,517),(0,518),(0,519),(0,520),(0,521),(0,522),(0,523),(0,524),(0,525),(0,526),(0,527),(0,528),(0,529),(0,530),(0,531),(1,532),(0,533),(0,534),(0,535),(0,536),(0,537),(0,538),(0,539),(0,540),(0,541),(0,542),(0,543),(0,544),(0,545),(1,382),(1,383),(1,384),(1,385),(1,386),(1,387),(1,390),(1,391),(1,388),(1,389),(1,392),(1,393),(1,394),(1,395),(1,396),(1,397),(1,398),(1,399),(1,403),(1,400),(1,401),(1,402),(1,404),(1,405),(1,406),(1,407),(1,411),(1,408),(1,409),(1,410),(1,412),(1,413),(1,414),(1,417),(1,418),(1,415),(1,416),(1,419),(1,421),(1,420),(1,422),(1,423),(1,425),(1,424),(1,427),(1,428),(1,429),(1,426),(1,430),(1,431),(1,432),(1,433),(0,434),(1,436),(1,435),(1,437),(1,438),(1,439),(1,440),(1,441),(1,442),(1,443),(1,446),(1,447),(1,444),(1,445),(1,448),(1,449),(1,450),(1,451),(1,452),(1,453),(1,457),(1,454),(1,455),(1,456),(1,458),(1,459),(1,460),(1,461),(1,462),(1,463),(1,464),(1,465),(1,468),(1,469),(1,466),(1,467),(1,470),(1,471),(1,472),(1,473),(1,474),(1,475),(1,477),(1,476),(1,479),(1,480),(1,481),(1,478),(1,482),(1,483),(1,484),(1,485),(0,486),(1,488),(1,487),(1,489),(1,490),(1,491),(1,492),(1,493),(1,494),(1,495),(1,496),(1,497),(1,498),(1,499),(1,500),(1,504),(1,501),(1,502),(1,503),(1,505),(1,506),(1,507),(1,508),(1,509),(1,510),(1,511),(1,514),(1,515),(1,512),(1,513),(1,516),(1,519),(1,520),(1,517),(1,518),(1,521),(1,522),(1,523),(1,524),(1,526),(1,525),(1,527),(1,528),(1,529),(1,530),(1,531),(0,532),(1,534),(1,533),(1,535),(1,536),(1,537),(1,538),(1,539),(1,540),(1,541),(1,542),(1,543),(1,544),(1,545),(0,546),(0,547),(1,548),(0,548),(1,549),(0,550),(0,549),(1,550),(0,551),(0,552),(1,553),(0,554),(0,553),(1,554),(1,555),(1,556),(0,557),(0,555),(0,556),(1,557),(0,558),(0,559),(1,560),(0,561),(0,560),(1,561),(0,562),(0,563),(0,564),(0,565),(1,565),(1,566),(0,567),(1,568),(0,569),(1,570),(1,567),(0,568),(0,566),(1,569),(0,570),(0,571),(1,571),(1,572),(0,572),(0,573),(0,574),(0,575),(1,576),(0,576),(1,577),(0,577),(0,578),(0,579),(0,580),(0,581),(1,582),(0,583),(0,582),(1,583),(1,584),(0,585),(0,584),(1,585),(1,586),(1,587),(0,588),(0,586),(0,587),(1,588),(0,589),(0,590),(1,591),(0,591),(1,592),(0,593),(0,592),(1,593),(0,594),(0,595),(1,595),(1,596),(0,597),(1,598),(0,599),(1,600),(1,597),(0,598),(0,596),(1,599),(0,600),(0,601),(1,601),(1,602),(0,602),(0,603),(0,604),(0,605),(1,606),(0,606),(1,607),(0,607),(0,608),(0,609),(0,610),(1,611),(0,611),(1,612),(0,612),(0,613),(1,614),(0,615),(1,615),(0,614),(1,616),(0,616),(0,617),(0,618),(1,619),(1,620),(0,621),(0,619),(0,620),(1,621),(1,622),(0,623),(0,622),(1,623),(0,624),(0,625),(0,626),(0,627),(1,628),(0,629),(0,628),(1,629),(1,630),(1,631),(0,632),(0,630),(0,631),(1,632),(0,633),(0,634),(1,635),(0,636),(0,635),(1,636),(0,637),(0,638),(1,638),(1,639),(0,640),(1,641),(0,642),(1,643),(0,639),(1,640),(0,641),(1,642),(0,643),(0,644),(1,644),(1,645),(0,645),(0,646),(0,647),(0,648),(1,649),(0,649),(1,650),(0,650),(0,651),(0,652),(0,653),(0,654),(1,654),(1,655),(0,656),(0,655),(1,656),(0,657),(1,658),(0,659),(0,658),(1,659),(0,660),(1,660),(0,661),(0,662),(1,663),(0,664),(0,663),(1,664),(0,665),(0,666),(1,666),(1,667),(0,668),(1,669),(0,670),(1,671),(0,667),(1,668),(0,669),(1,670),(0,671),(0,672),(1,672),(1,673),(0,673),(0,674),(0,675),(0,676),(1,677),(0,677),(1,678),(0,678),(0,679),(1,680),(0,680),(0,681),(1,682),(0,682),(0,683),(1,684),(0,684),(1,685),(0,685),(0,686),(1,687),(0,688),(0,687),(1,688),(0,689),(1,689),(0,690),(0,691),(0,692),(0,693),(0,694),(1,694),(1,695),(0,696),(0,695),(1,696),(0,697),(1,698),(0,699),(0,698),(1,699),(0,700),(1,700),(1,701),(0,702),(1,703),(0,704),(1,705),(0,701),(1,702),(0,703),(1,704),(0,705),(0,706),(1,706),(0,707),(0,708),(0,709),(1,710),(0,710),(1,711),(0,711),(0,712),(1,713),(0,713),(0,714),(0,715),(1,716),(0,716),(0,717),(1,718),(0,718),(0,719),(0,720),(0,721),(1,722),(0,723),(0,722),(1,723),(1,724),(1,725),(0,726),(0,724),(0,725),(1,726),(0,727),(0,728),(0,729),(0,730),(1,731),(1,732),(0,733),(0,731),(0,732),(1,733),(1,734),(0,735),(0,734),(1,735),(1,736),(0,737),(0,736),(1,737),(0,738),(1,738),(1,739),(0,740),(1,741),(0,742),(1,743),(0,739),(1,740),(0,741),(1,742),(0,743),(0,744),(1,744),(0,745),(0,746),(0,747),(1,748),(0,748),(1,749),(0,749),(0,750),(0,751),(1,752),(0,752),(1,753),(0,753),(1,754),(0,754),(0,755),(1,756),(0,756),(1,757),(0,757),(1,758),(0,758),(0,759),(0,760),(0,761),(0,762),(0,763),(1,764),(0,764),(0,765),(0,766),(0,767),(0,768),(1,769),(0,769),(0,770),(0,771),(0,772),(0,773),(1,774),(0,774),(0,775),(1,776),(0,776),(0,777),(0,778),(0,779),(1,780),(1,781),(0,782),(0,780),(0,781),(1,782),(0,783),(1,783),(0,784),(0,785),(0,786),(1,787),(1,788),(1,789),(1,790),(0,791),(0,790),(0,787),(0,788),(0,789),(1,791),(1,792),(0,793),(1,794),(0,792),(1,793),(0,794)]
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def hBnd1_w : {_u : Unit // (expand 9 ROOTS).all (fun c => c.all (fun x => Nat.ble x M2)) = true} := ⟨hAUTS_w.1, by decide +kernel⟩
lemma hBnd1 : (expand 9 ROOTS).all (fun c => c.all (fun x => Nat.ble x M2)) = true := hBnd1_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def hCov1_w : {_u : Unit // covWits AUTS R1_bt (expand 9 ROOTS) WITS1 = true} := ⟨hBnd1_w.1, by decide +kernel⟩
lemma hCov1 : covWits AUTS R1_bt (expand 9 ROOTS) WITS1 = true := hCov1_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p0_w : {_u : Unit // ((R1_reps.drop 0).take 60).all (fun c => !nopt 9 c) = true} := ⟨hCov1_w.1, by decide +kernel⟩
lemma p0 : ((R1_reps.drop 0).take 60).all (fun c => !nopt 9 c) = true := p0_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p1_w : {_u : Unit // ((R1_reps.drop 60).take 91).all (fun c => !nopt 9 c) = true} := ⟨p0_w.1, by decide +kernel⟩
lemma p1 : ((R1_reps.drop 60).take 91).all (fun c => !nopt 9 c) = true := p1_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p2_w : {_u : Unit // ((R1_reps.drop 151).take 21).all (fun c => !nopt 9 c) = true} := ⟨p1_w.1, by decide +kernel⟩
lemma p2 : ((R1_reps.drop 151).take 21).all (fun c => !nopt 9 c) = true := p2_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p3_w : {_u : Unit // ((R1_reps.drop 172).take 21).all (fun c => !nopt 9 c) = true} := ⟨p2_w.1, by decide +kernel⟩
lemma p3 : ((R1_reps.drop 172).take 21).all (fun c => !nopt 9 c) = true := p3_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p4_w : {_u : Unit // ((R1_reps.drop 193).take 18).all (fun c => !nopt 9 c) = true} := ⟨p3_w.1, by decide +kernel⟩
lemma p4 : ((R1_reps.drop 193).take 18).all (fun c => !nopt 9 c) = true := p4_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p5_w : {_u : Unit // ((R1_reps.drop 211).take 43).all (fun c => !nopt 9 c) = true} := ⟨p4_w.1, by decide +kernel⟩
lemma p5 : ((R1_reps.drop 211).take 43).all (fun c => !nopt 9 c) = true := p5_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p6_w : {_u : Unit // ((R1_reps.drop 254).take 26).all (fun c => !nopt 9 c) = true} := ⟨p5_w.1, by decide +kernel⟩
lemma p6 : ((R1_reps.drop 254).take 26).all (fun c => !nopt 9 c) = true := p6_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p7_w : {_u : Unit // ((R1_reps.drop 280).take 47).all (fun c => !nopt 9 c) = true} := ⟨p6_w.1, by decide +kernel⟩
lemma p7 : ((R1_reps.drop 280).take 47).all (fun c => !nopt 9 c) = true := p7_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p8_w : {_u : Unit // ((R1_reps.drop 327).take 55).all (fun c => !nopt 9 c) = true} := ⟨p7_w.1, by decide +kernel⟩
lemma p8 : ((R1_reps.drop 327).take 55).all (fun c => !nopt 9 c) = true := p8_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p9_w : {_u : Unit // ((R1_reps.drop 382).take 56).all (fun c => !nopt 9 c) = true} := ⟨p8_w.1, by decide +kernel⟩
lemma p9 : ((R1_reps.drop 382).take 56).all (fun c => !nopt 9 c) = true := p9_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p10_w : {_u : Unit // ((R1_reps.drop 438).take 98).all (fun c => !nopt 9 c) = true} := ⟨p9_w.1, by decide +kernel⟩
lemma p10 : ((R1_reps.drop 438).take 98).all (fun c => !nopt 9 c) = true := p10_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p11_w : {_u : Unit // ((R1_reps.drop 536).take 76).all (fun c => !nopt 9 c) = true} := ⟨p10_w.1, by decide +kernel⟩
lemma p11 : ((R1_reps.drop 536).take 76).all (fun c => !nopt 9 c) = true := p11_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p12_w : {_u : Unit // ((R1_reps.drop 612).take 27).all (fun c => !nopt 9 c) = true} := ⟨p11_w.1, by decide +kernel⟩
lemma p12 : ((R1_reps.drop 612).take 27).all (fun c => !nopt 9 c) = true := p12_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p13_w : {_u : Unit // ((R1_reps.drop 639).take 80).all (fun c => !nopt 9 c) = true} := ⟨p12_w.1, by decide +kernel⟩
lemma p13 : ((R1_reps.drop 639).take 80).all (fun c => !nopt 9 c) = true := p13_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p14_w : {_u : Unit // ((R1_reps.drop 719).take 41).all (fun c => !nopt 9 c) = true} := ⟨p13_w.1, by decide +kernel⟩
lemma p14 : ((R1_reps.drop 719).take 41).all (fun c => !nopt 9 c) = true := p14_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p15_w : {_u : Unit // ((R1_reps.drop 760).take 10).all (fun c => !nopt 9 c) = true} := ⟨p14_w.1, by decide +kernel⟩
lemma p15 : ((R1_reps.drop 760).take 10).all (fun c => !nopt 9 c) = true := p15_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p16_w : {_u : Unit // ((R1_reps.drop 770).take 14).all (fun c => !nopt 9 c) = true} := ⟨p15_w.1, by decide +kernel⟩
lemma p16 : ((R1_reps.drop 770).take 14).all (fun c => !nopt 9 c) = true := p16_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p17_w : {_u : Unit // (R1_reps.drop 784).all (fun c => !nopt 9 c) = true} := ⟨p16_w.1, by decide +kernel⟩
lemma p17 : (R1_reps.drop 784).all (fun c => !nopt 9 c) = true := p17_w.2
lemma tail_17 : (R1_reps.drop 784).all (fun c => !nopt 9 c) = true := p17
lemma tail_16 : (R1_reps.drop 770).all (fun c => !nopt 9 c) = true := all_next R1_reps (fun c => !nopt 9 c) 770 14 p16 tail_17
lemma tail_15 : (R1_reps.drop 760).all (fun c => !nopt 9 c) = true := all_next R1_reps (fun c => !nopt 9 c) 760 10 p15 tail_16
lemma tail_14 : (R1_reps.drop 719).all (fun c => !nopt 9 c) = true := all_next R1_reps (fun c => !nopt 9 c) 719 41 p14 tail_15
lemma tail_13 : (R1_reps.drop 639).all (fun c => !nopt 9 c) = true := all_next R1_reps (fun c => !nopt 9 c) 639 80 p13 tail_14
lemma tail_12 : (R1_reps.drop 612).all (fun c => !nopt 9 c) = true := all_next R1_reps (fun c => !nopt 9 c) 612 27 p12 tail_13
lemma tail_11 : (R1_reps.drop 536).all (fun c => !nopt 9 c) = true := all_next R1_reps (fun c => !nopt 9 c) 536 76 p11 tail_12
lemma tail_10 : (R1_reps.drop 438).all (fun c => !nopt 9 c) = true := all_next R1_reps (fun c => !nopt 9 c) 438 98 p10 tail_11
lemma tail_9 : (R1_reps.drop 382).all (fun c => !nopt 9 c) = true := all_next R1_reps (fun c => !nopt 9 c) 382 56 p9 tail_10
lemma tail_8 : (R1_reps.drop 327).all (fun c => !nopt 9 c) = true := all_next R1_reps (fun c => !nopt 9 c) 327 55 p8 tail_9
lemma tail_7 : (R1_reps.drop 280).all (fun c => !nopt 9 c) = true := all_next R1_reps (fun c => !nopt 9 c) 280 47 p7 tail_8
lemma tail_6 : (R1_reps.drop 254).all (fun c => !nopt 9 c) = true := all_next R1_reps (fun c => !nopt 9 c) 254 26 p6 tail_7
lemma tail_5 : (R1_reps.drop 211).all (fun c => !nopt 9 c) = true := all_next R1_reps (fun c => !nopt 9 c) 211 43 p5 tail_6
lemma tail_4 : (R1_reps.drop 193).all (fun c => !nopt 9 c) = true := all_next R1_reps (fun c => !nopt 9 c) 193 18 p4 tail_5
lemma tail_3 : (R1_reps.drop 172).all (fun c => !nopt 9 c) = true := all_next R1_reps (fun c => !nopt 9 c) 172 21 p3 tail_4
lemma tail_2 : (R1_reps.drop 151).all (fun c => !nopt 9 c) = true := all_next R1_reps (fun c => !nopt 9 c) 151 21 p2 tail_3
lemma tail_1 : (R1_reps.drop 60).all (fun c => !nopt 9 c) = true := all_next R1_reps (fun c => !nopt 9 c) 60 91 p1 tail_2
lemma leaf_ok : R1_reps.all (fun c => !nopt 9 c) = true := all_first R1_reps (fun c => !nopt 9 c) 60 (by simpa using p0) tail_1
lemma r1_no_live : ∀ r ∈ btToList R1_bt, r.Nodup → ¬ live bopP uopP M60 9 r.toFinset := by
  intro r hr hnd hlive; have h1 := nopt_complete 9 r hnd hlive
  have h2 := List.all_eq_true.mp leaf_ok r hr; rw [h1] at h2; exact Bool.noConfusion h2
lemma roots_no_live : ∀ l ∈ ROOTS, l.Nodup → ¬ live bopP uopP M60 10 l.toFinset :=
  aut_step_no_live (k := 8) ng0 hAUTS hBnd1 hCov1 r1_no_live

theorem refute_core (C : Circuit) (hF : ∀ g ∈ C.gates, okGateN g) (hs : C.size ≤ 10)
    (hrep : PEqualNP.Represents.Represents (fun u v : Fin 5 => (23776815 : ℕ).testBit (5 * u.val + v.val)) C) : False := by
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
  ⟨[⟨.or, [0, 5]⟩,
    ⟨.or, [9, 4]⟩,
    ⟨.or, [10, 11]⟩,
    ⟨.or, [10, 8]⟩,
    ⟨.and, [11, 13]⟩,
    ⟨.or, [6, 3]⟩,
    ⟨.or, [7, 2]⟩,
    ⟨.and, [15, 16]⟩,
    ⟨.or, [17, 12]⟩,
    ⟨.not, [14]⟩,
    ⟨.and, [18, 19]⟩], 20⟩

theorem wit_gates : FanInTwo wit_circuit := by
  intro g hg
  simp only [wit_circuit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by simp⟩

theorem wit_reads : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 wit_circuit := by
  decide +kernel

theorem wit_rep : PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 23776815 (5 * i.val + j.val)) wit_circuit := by
  decide +kernel

end PEqualNP.Outside.V_meta_124004__k11

theorem PEqualNP.Outside.V_meta_124004__k11 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 23776815 (5 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C →
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 23776815 (5 * i.val + j.val)) C →
  11 ≤ C.size) :=
  ⟨⟨PEqualNP.Outside.V_meta_124004__k11.wit_circuit, PEqualNP.Outside.V_meta_124004__k11.wit_gates, PEqualNP.Outside.V_meta_124004__k11.wit_reads, by decide, PEqualNP.Outside.V_meta_124004__k11.wit_rep⟩,
   fun C hC _ hrep => by
    have hno : ¬ C.size ≤ 10 := fun hs =>
      PEqualNP.Outside.V_meta_124004__k11.refute_core C (fun g hg => ⟨(hC g hg).1, (hC g hg).2, by simp [PEqualNP.Outside.V_meta_124004__k11.NT]⟩) hs hrep
    omega⟩
