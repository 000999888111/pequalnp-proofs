import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_123418

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

section Live

variable {α : Type} [DecidableEq α] (bop : α → α → Finset α) (goal : α)

def build : ℕ → Finset α → Prop
  | 0, av => goal ∈ av
  | k + 1, av => build k av ∨
      (∃ a ∈ av, ∃ b ∈ av, a ≠ b ∧ ∃ z ∈ bop a b, build k (insert z av))

def live : ℕ → Finset α → Prop
  | 0, s => s = {goal}
  | k + 1, s => live k s ∨
      (∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ ∃ z ∈ bop a b, z ∉ s ∧
        ∃ rest : Finset α, s = insert a (insert b rest) ∧ live k (insert z rest))

variable {bop goal}

theorem build_mono {k n : ℕ} {av : Finset α} (h : build bop goal k av) (hle : k ≤ n) :
    build bop goal n av := by
  induction hle with
  | refl => exact h
  | step _ ih => exact Or.inl ih

theorem compress {k : ℕ} {av : Finset α} (h : build bop goal k av) :
    ∃ s ⊆ av, live bop goal k s := by
  induction k generalizing av with
  | zero => exact ⟨{goal}, Finset.singleton_subset_iff.mpr h, rfl⟩
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩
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
        refine ⟨s, hs, Or.inr ⟨a, by simp [s], b, by simp [s], hab, z, hz,
          fun h => hzout (hs h), rest, rfl, ?_⟩⟩
        simpa [rest, Finset.insert_erase hzmem] using hrun

theorem live_card {k : ℕ} {s : Finset α} (h : live bop goal k s) : s.card ≤ k + 1 := by
  induction k generalizing s with
  | zero => change s = {goal} at h; simp [h]
  | succ k ih =>
    rcases h with skip | ⟨a, _, b, _, _, z, _, hout, rest, rfl, tail⟩
    · exact (ih skip).trans (by omega)
    · have hzr : z ∉ rest := fun hm => hout (by simp [hm])
      have ht := ih tail; rw [Finset.card_insert_of_notMem hzr] at ht
      have h1 := Finset.card_insert_le a (insert b rest)
      have h2 := Finset.card_insert_le b rest; omega

theorem first_live {k : ℕ} {s : Finset α} (h : live bop goal (k + 1) s) :
    s = {goal} ∨
    (∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ ∃ z ∈ bop a b, z ∉ s ∧
      ∃ rest : Finset α, s = insert a (insert b rest) ∧ live bop goal k (insert z rest)) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rcases h with skip | step
    · rcases ih skip with done | ⟨a, ha, b, hb, hab, z, hz, hn, r, hs, tail⟩
      · exact Or.inl done
      · exact Or.inr ⟨a, ha, b, hb, hab, z, hz, hn, r, hs, Or.inl tail⟩
    · exact Or.inr step

theorem live_separates (D : α → Prop) (hd : D goal)
    (hbop : ∀ a b, ∀ z ∈ bop a b, D z → D a ∨ D b)
    {k : ℕ} {s : Finset α} (h : live bop goal k s) : ∃ w ∈ s, D w := by
  induction k generalizing s with
  | zero => change s = {goal} at h; exact ⟨goal, by simp [h], hd⟩
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, _, z, hz, _, rest, rfl, tail⟩
    · exact ih skip
    · obtain ⟨w, hw, hD⟩ := ih tail
      rcases Finset.mem_insert.mp hw with rfl | hw
      · rcases hbop a b w hz hD with h | h
        · exact ⟨a, ha, h⟩
        · exact ⟨b, hb, h⟩
      · exact ⟨w, by simp [hw], hD⟩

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

theorem forall_first {β : Type} {P : β → Prop} (L : List β) (c : ℕ)
    (h1 : ∀ x ∈ L.take c, P x) (h2 : ∀ x ∈ L.drop c, P x) : ∀ x ∈ L, P x := by
  intro x hx; rw [← List.take_append_drop c L, List.mem_append] at hx
  exact hx.elim (h1 x) (h2 x)

theorem forall_next {β : Type} {P : β → Prop} (L : List β) (s c : ℕ)
    (h1 : ∀ x ∈ (L.drop s).take c, P x) (h2 : ∀ x ∈ L.drop (s + c), P x) :
    ∀ x ∈ L.drop s, P x := by
  intro x hx; rw [← List.take_append_drop c (L.drop s), List.mem_append, List.drop_drop] at hx
  exact hx.elim (h1 x) (h2 x)

lemma all_sub_drop_take {β : Type} {L : List β} {f : β → Bool} (h : L.all f = true) (s c : ℕ) :
    ((L.drop s).take c).all f = true :=
  List.all_eq_true.mpr (fun x hx => List.all_eq_true.mp h x (List.mem_of_mem_drop (List.mem_of_mem_take hx)))

lemma all_sub_drop {β : Type} {L : List β} {f : β → Bool} (h : L.all f = true) (s : ℕ) :
    (L.drop s).all f = true :=
  List.all_eq_true.mpr (fun x hx => List.all_eq_true.mp h x (List.mem_of_mem_drop hx))

end Lists

section FastP

def R : ℕ := 4
def C : ℕ := 6
def RC : ℕ := 24
def NT : ℕ := 13
def NF : ℕ := 11
def P : ℕ := 143
def M60 : ℕ := 0x7fffffffffffffffffffffffffffffffffff
def P60 : ℕ := 0x800000000000000000000000000000000000
def ALL2 : ℕ := 0x3fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
def T_CELLS : List ℕ := [2,3,4,5,8,9,10,11,12,13,14,18,19]
def F_CELLS : List ℕ := [0,1,6,7,15,16,17,20,21,22,23]
def T_MASKS : List (ℕ × ℕ) := [(1,0x7ff),(2,0x3ff800),(4,0x1ffc00000),(8,0xffe00000000),(16,0x7ff00000000000),(32,0x3ff80000000000000),(64,0x1ffc0000000000000000),(128,0xffe0000000000000000000),(256,0x7ff0000000000000000000000),(512,0x3ff8000000000000000000000000),(1024,0x1ffc000000000000000000000000000),(2048,0xffe000000000000000000000000000000),(4096,0x7ff000000000000000000000000000000000)]
def F_MASKS : List (ℕ × ℕ) := [(1,0x1002004008010020040080100200400801),(2,0x2004008010020040080100200400801002),(4,0x4008010020040080100200400801002004),(8,0x8010020040080100200400801002004008),(16,0x10020040080100200400801002004008010),(32,0x20040080100200400801002004008010020),(64,0x40080100200400801002004008010020040),(128,0x80100200400801002004008010020040080),(256,0x100200400801002004008010020040080100),(512,0x200400801002004008010020040080100200),(1024,0x400801002004008010020040080100200400)]
def T_GROUPS : List (ℕ × List (ℕ × ℕ)) := [(0xfffffffffff,[(1,0x7ff),(2,0x3ff800),(4,0x1ffc00000),(8,0xffe00000000)]),(0xfffffffffff00000000000,[(16,0x7ff00000000000),(32,0x3ff80000000000000),(64,0x1ffc0000000000000000),(128,0xffe0000000000000000000)]),(0xfffffffffff0000000000000000000000,[(256,0x7ff0000000000000000000000),(512,0x3ff8000000000000000000000000),(1024,0x1ffc000000000000000000000000000),(2048,0xffe000000000000000000000000000000)]),(0x7ff000000000000000000000000000000000,[(4096,0x7ff000000000000000000000000000000000)])]
def T_M : List ℕ := T_MASKS.map Prod.snd
def F_M : List ℕ := F_MASKS.map Prod.snd

lemma hRC_def : RC = R * C := by decide +kernel
lemma hP_def : P = NT * NF := by decide +kernel
lemma hP60_def : P60 = 2 ^ P := by decide +kernel
lemma hM60_def : M60 = 2 ^ P - 1 := by decide +kernel
lemma hALL2_def : ALL2 = 2 ^ (2 * P) - 1 := by decide +kernel
lemma hP_pos : 0 < P ∧ 0 < NT ∧ 0 < NF := by decide +kernel

lemma hT_CELLS : T_CELLS.length = NT ∧ (List.range NT).all (fun ti =>
    let c := T_CELLS.getD ti 0
    Nat.blt c RC && (819004 : ℕ).testBit c) = true := by decide +kernel
lemma hF_CELLS : F_CELLS.length = NF ∧ (List.range NF).all (fun fi =>
    let c := F_CELLS.getD fi 0
    Nat.blt c RC && !(819004 : ℕ).testBit c) = true := by decide +kernel

lemma hT_GROUPS : T_GROUPS.all (fun g => g.2.all (fun tm =>
    let ti := Nat.log2 tm.1
    tm.1 == 2 ^ ti && Nat.blt ti NT && Nat.blt tm.2 P60 &&
    (List.range P).all (fun p => !tm.2.testBit p || p / NF == ti))) = true := by decide +kernel
lemma hF_MASKS : F_MASKS.all (fun fm =>
    let fi := Nat.log2 fm.1
    fm.1 == 2 ^ fi && Nat.blt fi NF && Nat.blt fm.2 P60 &&
    (List.range P).all (fun p => !fm.2.testBit p || p % NF == fi)) = true := by decide +kernel

lemma land_eq (a b : ℕ) : Nat.land a b = a &&& b := rfl
lemma lor_eq (a b : ℕ) : Nat.lor a b = a ||| b := rfl
lemma xor_eq (a b : ℕ) : Nat.xor a b = a ^^^ b := rfl
lemma mod_eq (a b : ℕ) : Nat.mod a b = a % b := rfl
lemma shr_eq (a b : ℕ) : Nat.shiftRight a b = a >>> b := rfl

lemma testBit_M60 (i : ℕ) : M60.testBit i = decide (i < P) := by
  rw [hM60_def, Nat.testBit_two_pow_sub_one]

lemma testBit_ALL2 (i : ℕ) : ALL2.testBit i = decide (i < 2 * P) := by
  rw [hALL2_def, Nat.testBit_two_pow_sub_one]

lemma testBit_mod_P60 (x i : ℕ) : (x % P60).testBit i = (decide (i < P) && x.testBit i) := by
  rw [hP60_def, Nat.testBit_mod_two_pow]

lemma testBit_lt_P60 {x : ℕ} (hx : x < P60) {i : ℕ} (hi : P ≤ i) : x.testBit i = false := by
  rw [hP60_def] at hx
  exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) hi))

lemma testBit_lt_2P {x : ℕ} (hx : x < 2 ^ (2 * P)) {i : ℕ} (hi : 2 * P ≤ i) : x.testBit i = false :=
  Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) hi))

lemma lt_2P_of_testBit {x : ℕ} (h : ∀ i, 2 * P ≤ i → x.testBit i = false) : x < 2 ^ (2 * P) := by
  by_contra hge
  have hge' : 2 ^ (2 * P) ≤ x := Nat.le_of_not_lt hge
  have hpos : 0 < 2 ^ (2 * P) := Nat.two_pow_pos (2 * P)
  have hlog : 2 * P ≤ Nat.log2 x := (Nat.le_log2 (by omega)).mpr hge'
  have htb : x.testBit (Nat.log2 x) = true := Nat.testBit_log2 (by omega)
  rw [h (Nat.log2 x) hlog] at htb; exact Bool.noConfusion htb

def consistent (w : ℕ) : Prop :=
  w < 2 ^ (2 * P) ∧
  (∀ p q, p < P → q < P → p / NF = q / NF → w.testBit p = w.testBit q) ∧
  (∀ p q, p < P → q < P → p % NF = q % NF → w.testBit (P + p) = w.testBit (P + q))

lemma consistent_zero : consistent 0 := ⟨Nat.two_pow_pos _, fun _ _ _ _ _ => by simp, fun _ _ _ _ _ => by simp⟩

lemma consistent_ALL2 : consistent ALL2 := by
  refine ⟨by rw [hALL2_def]; have := Nat.two_pow_pos (2 * P); omega, ?_, ?_⟩
  · intro p q hp hq _; rw [testBit_ALL2, testBit_ALL2]; simp [show p < 2 * P by omega, show q < 2 * P by omega]
  · intro p q hp hq _; rw [testBit_ALL2, testBit_ALL2]; simp [show P + p < 2 * P by omega, show P + q < 2 * P by omega]

lemma consistent_M60 : consistent M60 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [hM60_def]
    have h1 : 2 ^ P ≤ 2 ^ (2 * P) := Nat.pow_le_pow_right (by omega) (by omega)
    have h2 : 0 < 2 ^ P := Nat.two_pow_pos P
    omega
  · intro p q hp hq _; rw [testBit_M60, testBit_M60]; simp [hp, hq]
  · intro p q hp hq _; rw [testBit_M60, testBit_M60]; simp [show ¬(P + p < P) by omega, show ¬(P + q < P) by omega]

lemma consistent_and {a b : ℕ} (ha : consistent a) (hb : consistent b) : consistent (a &&& b) := by
  refine ⟨lt_2P_of_testBit (fun i hi => by rw [Nat.testBit_land, testBit_lt_2P ha.1 hi]; rfl), ?_, ?_⟩
  · intro p q hp hq he; rw [Nat.testBit_land, Nat.testBit_land, ha.2.1 p q hp hq he, hb.2.1 p q hp hq he]
  · intro p q hp hq he; rw [Nat.testBit_land, Nat.testBit_land, ha.2.2 p q hp hq he, hb.2.2 p q hp hq he]

lemma consistent_or {a b : ℕ} (ha : consistent a) (hb : consistent b) : consistent (a ||| b) := by
  refine ⟨lt_2P_of_testBit (fun i hi => by rw [Nat.testBit_lor, testBit_lt_2P ha.1 hi, testBit_lt_2P hb.1 hi]; rfl), ?_, ?_⟩
  · intro p q hp hq he; rw [Nat.testBit_lor, Nat.testBit_lor, ha.2.1 p q hp hq he, hb.2.1 p q hp hq he]
  · intro p q hp hq he; rw [Nat.testBit_lor, Nat.testBit_lor, ha.2.2 p q hp hq he, hb.2.2 p q hp hq he]

def bopP (a b : ℕ) : Finset ℕ :=
  ({a &&& b, a ||| b} : Finset ℕ).filter (fun z => z % P60 ≠ 0 ∧ z >>> P ≠ M60)

theorem bopP_comm (a b : ℕ) : bopP a b = bopP b a := by
  simp [bopP, Nat.and_comm, Nat.or_comm, Finset.pair_comm]

theorem brec {α : Type} (f t : α) (c : Bool) :
    (Bool.rec (motive := fun _ => α) f t c) = if c = true then t else f := by
  cases c <;> rfl

def orB (x y : Bool) : Bool := Bool.rec y true x
theorem orB_eq (x y : Bool) : orB x y = (x || y) := by cases x <;> rfl

def frc (w : ℕ) (k : ℕ → Bool) : Bool :=
  Nat.rec (motive := fun _ => Bool) (k Nat.zero) (fun m _ => k (Nat.succ m)) w
theorem frc_eq (w : ℕ) (k : ℕ → Bool) : frc w k = k w := by cases w <;> rfl

def frcT {α : Type} (w : ℕ) (k : ℕ → α) : α :=
  Nat.rec (motive := fun _ => α) (k Nat.zero) (fun m _ => k (Nat.succ m)) w
theorem frcT_eq {α : Type} (w : ℕ) (k : ℕ → α) : frcT w k = k w := by cases w <;> rfl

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

def nsep (x : ℕ) : ℕ := Nat.land (Nat.mod x P60) (Nat.xor M60 (Nat.shiftRight x P))
def ncuts (ws : List ℕ) : ℕ := List.rec (motive := fun _ => ℕ) 0 (fun w _ ih => Nat.lor (nsep w) ih) ws
def isFresh (w : ℕ) (ws : List ℕ) : Bool :=
  Bool.rec (Bool.rec (Bool.rec true false (memN w ws)) false (Nat.beq (Nat.shiftRight w P) M60)) false (Nat.beq (Nat.mod w P60) 0)

lemma testBit_nsep (x p : ℕ) :
    (nsep x).testBit p = (decide (p < P) && x.testBit p && !(x.testBit (P + p))) := by
  unfold nsep
  rw [land_eq, mod_eq, xor_eq, shr_eq, Nat.testBit_land, testBit_mod_P60, Nat.testBit_xor, testBit_M60, Nat.testBit_shiftRight]
  cases decide (p < P) <;> cases x.testBit p <;> cases x.testBit (P + p) <;> rfl

lemma testBit_ncuts (ws : List ℕ) (p : ℕ) :
    (ncuts ws).testBit p = ws.any (fun w => (nsep w).testBit p) := by
  induction ws with
  | nil => simp [ncuts]
  | cons w rest ih => change (Nat.lor (nsep w) (ncuts rest)).testBit p = _; simp [ih]

lemma ncuts_append (xs ys : List ℕ) : ncuts (xs ++ ys) = Nat.lor (ncuts xs) (ncuts ys) := by
  apply Nat.eq_of_testBit_eq; intro p
  rw [lor_eq, Nat.testBit_lor, testBit_ncuts, testBit_ncuts, testBit_ncuts, List.any_append]

lemma ncuts_reverse (xs : List ℕ) : ncuts xs.reverse = ncuts xs := by
  apply Nat.eq_of_testBit_eq; intro p
  rw [testBit_ncuts, testBit_ncuts]; simp

lemma ncuts_ins (w : ℕ) (l : List ℕ) : ncuts (ins w l) = Nat.lor (nsep w) (ncuts l) := by
  apply Nat.eq_of_testBit_eq; intro p
  rw [lor_eq, Nat.testBit_lor, testBit_ncuts, testBit_ncuts]
  have hp : ∀ a, a ∈ ins w l ↔ a ∈ w :: l := fun a => (ins_perm w l).mem_iff
  cases h : (ins w l).any (fun x => (nsep x).testBit p)
  · symm; rw [Bool.or_eq_false_iff]; constructor
    · by_contra h1; have h1' : (nsep w).testBit p = true := by simpa using h1
      have : (ins w l).any (fun x => (nsep x).testBit p) = true :=
        List.any_eq_true.mpr ⟨w, (hp w).mpr (by simp), h1'⟩
      rw [h] at this; exact Bool.noConfusion this
    · cases ha : l.any (fun x => (nsep x).testBit p)
      · rfl
      · exfalso; obtain ⟨x, hx, hxp⟩ := List.any_eq_true.mp ha
        have : (ins w l).any (fun y => (nsep y).testBit p) = true :=
          List.any_eq_true.mpr ⟨x, (hp x).mpr (by simp [hx]), hxp⟩
        rw [h] at this; exact Bool.noConfusion this
  · symm; rw [Bool.or_eq_true]
    obtain ⟨x, hx, hxp⟩ := List.any_eq_true.mp h
    rcases List.mem_cons.mp ((hp x).mp hx) with rfl | hxl
    · exact Or.inl hxp
    · exact Or.inr (List.any_eq_true.mpr ⟨x, hxl, hxp⟩)

def uniqPairsGo (ws : List ℕ) (z1 z2 : ℕ) : ℕ :=
  List.rec (motive := fun _ => ℕ → ℕ → ℕ)
    (fun z1 z2 => Nat.land z1 (Nat.xor M60 z2))
    (fun w _ ih z1 z2 =>
      frcT (nsep w) (fun s =>
      frcT (Nat.lor z2 (Nat.land z1 s)) (fun z2' =>
      frcT (Nat.lor z1 s) (fun z1' => ih z1' z2'))))
    ws z1 z2

def maskBits (ms : List (ℕ × ℕ)) (u : ℕ) (acc : ℕ) : ℕ :=
  List.rec (motive := fun _ => ℕ → ℕ) (fun acc => acc)
    (fun p _ ih acc => Bool.rec (frcT (Nat.lor acc p.1) ih) (ih acc) (Nat.beq (Nat.land u p.2) 0))
    ms acc

def maskGroups (gs : List (ℕ × List (ℕ × ℕ))) (u : ℕ) (acc : ℕ) : ℕ :=
  List.rec (motive := fun _ => ℕ → ℕ) (fun acc => acc)
    (fun g _ ih acc => Bool.rec (frcT (maskBits g.2 u acc) ih) (ih acc) (Nat.beq (Nat.land u g.1) 0))
    gs acc

def fConflict (u1 u2 : ℕ) (ms : List ℕ) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun m _ ih => Bool.rec (Bool.rec true ih (Nat.beq (Nat.land u2 m) 0)) ih (Nat.beq (Nat.land u1 m) 0))
    ms

def pairConflict (ts1 u1 : ℕ) (rest : List (ℕ × ℕ)) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun p _ ih =>
      Bool.rec (Bool.rec ih true (fConflict u1 p.2 F_M)) ih (Nat.beq (Nat.land ts1 p.1) 0))
    rest

def buildSigsN (U : ℕ) (ns : List ℕ) (acc : List (ℕ × ℕ)) : Bool :=
  List.rec (motive := fun _ => List (ℕ × ℕ) → Bool)
    (fun _ => true)
    (fun s _ ih acc =>
      frc (Nat.land s U) (fun u =>
        Bool.rec
          (frc (maskGroups T_GROUPS u 0) (fun ts =>
            Bool.rec (ih ((ts, u) :: acc)) false (pairConflict ts u acc)))
          (ih acc)
          (Nat.beq u 0)))
    ns acc

def okLcaGo (ws : List ℕ) (z1 z2 : ℕ) (ns : List ℕ) : Bool :=
  List.rec (motive := fun _ => ℕ → ℕ → List ℕ → Bool)
    (fun z1 z2 ns =>
      frc (Nat.land z1 (Nat.xor M60 z2)) (fun U =>
        Bool.rec (buildSigsN U ns []) true (Nat.beq U 0)))
    (fun w _ ih z1 z2 ns =>
      frc (nsep w) (fun s =>
      frc (Nat.lor z2 (Nat.land z1 s)) (fun z2' =>
      frc (Nat.lor z1 s) (fun z1' => ih z1' z2' (s :: ns)))))
    ws z1 z2 ns

def okLcaCons (sw : ℕ) (r : List ℕ) : Bool := okLcaGo r sw 0 [sw]
def okLca (ws : List ℕ) : Bool := okLcaGo ws 0 0 []

lemma okLcaGo_eq (ws : List ℕ) : ∀ z1 z2 ns,
    okLcaGo ws z1 z2 ns =
      frc (uniqPairsGo ws z1 z2) (fun U => Bool.rec (buildSigsN U (ws.reverse.map nsep ++ ns) []) true (Nat.beq U 0)) := by
  induction ws with
  | nil => intro z1 z2 ns; rfl
  | cons w rest ih =>
    intro z1 z2 ns
    change frc (nsep w) (fun s => frc (Nat.lor z2 (Nat.land z1 s)) (fun z2' =>
      frc (Nat.lor z1 s) (fun z1' => okLcaGo rest z1' z2' (s :: ns)))) = _
    simp only [frc_eq]
    rw [ih, frc_eq]
    have hu : uniqPairsGo (w :: rest) z1 z2 = uniqPairsGo rest (Nat.lor z1 (nsep w)) (Nat.lor z2 (Nat.land z1 (nsep w))) := by
      change frcT (nsep w) (fun s => frcT (Nat.lor z2 (Nat.land z1 s)) (fun z2' =>
        frcT (Nat.lor z1 s) (fun z1' => uniqPairsGo rest z1' z2'))) = _
      simp only [frcT_eq]
    rw [hu]; simp [List.reverse_cons]

lemma okLcaCons_eq (w : ℕ) (r : List ℕ) : okLcaCons (nsep w) r = okLca (w :: r) := by
  unfold okLcaCons okLca
  change okLcaGo r (nsep w) 0 [nsep w] =
    frc (nsep w) (fun s => frc (Nat.lor 0 (Nat.land 0 s)) (fun z2' =>
      frc (Nat.lor 0 s) (fun z1' => okLcaGo r z1' z2' [s])))
  simp only [frc_eq, lor_eq, land_eq, Nat.zero_and, Nat.zero_or]

def mergeBip (ts u : ℕ) (comps : List (List (ℕ × ℕ) × List (ℕ × ℕ)))
    (newA newB : List (ℕ × ℕ)) (unhit : List (List (ℕ × ℕ) × List (ℕ × ℕ)))
    (k : List (List (ℕ × ℕ) × List (ℕ × ℕ)) → Bool) : Bool :=
  List.rec (motive := fun _ => List (ℕ × ℕ) → List (ℕ × ℕ) → List (List (ℕ × ℕ) × List (ℕ × ℕ)) → Bool)
    (fun newA newB unhit => k ((newA, newB) :: unhit))
    (fun comp _ ih newA newB unhit =>
      Bool.rec
        (Bool.rec
          (ih newA newB (comp :: unhit))
          (ih (comp.1 ++ newA) (comp.2 ++ newB) unhit)
          (pairConflict ts u comp.2))
        (Bool.rec
          (ih (comp.2 ++ newA) (comp.1 ++ newB) unhit)
          false
          (pairConflict ts u comp.2))
        (pairConflict ts u comp.1))
    comps newA newB unhit

def buildBipN (U : ℕ) (ns : List ℕ) (comps : List (List (ℕ × ℕ) × List (ℕ × ℕ))) : Bool :=
  List.rec (motive := fun _ => List (List (ℕ × ℕ) × List (ℕ × ℕ)) → Bool)
    (fun _ => true)
    (fun s _ ih comps =>
      frc (Nat.land s U) (fun u =>
        Bool.rec
          (frc (maskGroups T_GROUPS u 0) (fun ts =>
            mergeBip ts u comps [(ts, u)] [] [] ih))
          (ih comps)
          (Nat.beq u 0)))
    ns comps

def okBipGo (ws : List ℕ) (z1 z2 : ℕ) (ns : List ℕ) : Bool :=
  List.rec (motive := fun _ => ℕ → ℕ → List ℕ → Bool)
    (fun z1 z2 ns =>
      frc (Nat.land z1 (Nat.xor M60 z2)) (fun U =>
        Bool.rec (buildBipN U ns []) true (Nat.beq U 0)))
    (fun w _ ih z1 z2 ns =>
      frc (nsep w) (fun s =>
      frc (Nat.lor z2 (Nat.land z1 s)) (fun z2' =>
      frc (Nat.lor z1 s) (fun z1' => ih z1' z2' (s :: ns)))))
    ws z1 z2 ns

def okBipCons (sw : ℕ) (r : List ℕ) : Bool := okBipGo r sw 0 [sw]
def okBip (ws : List ℕ) : Bool := okBipGo ws 0 0 []

lemma okBipGo_eq (ws : List ℕ) : ∀ z1 z2 ns,
    okBipGo ws z1 z2 ns =
      frc (uniqPairsGo ws z1 z2) (fun U => Bool.rec (buildBipN U (ws.reverse.map nsep ++ ns) []) true (Nat.beq U 0)) := by
  induction ws with
  | nil => intro z1 z2 ns; rfl
  | cons w rest ih =>
    intro z1 z2 ns
    change frc (nsep w) (fun s => frc (Nat.lor z2 (Nat.land z1 s)) (fun z2' =>
      frc (Nat.lor z1 s) (fun z1' => okBipGo rest z1' z2' (s :: ns)))) = _
    simp only [frc_eq]
    rw [ih, frc_eq]
    have hu : uniqPairsGo (w :: rest) z1 z2 = uniqPairsGo rest (Nat.lor z1 (nsep w)) (Nat.lor z2 (Nat.land z1 (nsep w))) := by
      change frcT (nsep w) (fun s => frcT (Nat.lor z2 (Nat.land z1 s)) (fun z2' =>
        frcT (Nat.lor z1 s) (fun z1' => uniqPairsGo rest z1' z2'))) = _
      simp only [frcT_eq]
    rw [hu]; simp [List.reverse_cons]

lemma okBipCons_eq (w : ℕ) (r : List ℕ) : okBipCons (nsep w) r = okBip (w :: r) := by
  unfold okBipCons okBip
  change okBipGo r (nsep w) 0 [nsep w] =
    frc (nsep w) (fun s => frc (Nat.lor 0 (Nat.land 0 s)) (fun z2' =>
      frc (Nat.lor 0 s) (fun z1' => okBipGo r z1' z2' [s])))
  simp only [frc_eq, lor_eq, land_eq, Nat.zero_and, Nat.zero_or]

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
      (Nat.beq a M60)
      (fun b t2 _ => List.rec (motive := fun _ => Bool)
        (orB (Nat.beq (Nat.land a b) M60) (Nat.beq (Nat.lor a b) M60))
        (fun _ _ _ => false) t2)
      t)
    ws

def reach2 (ws : List ℕ) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun a t _ => List.rec (motive := fun _ => Bool)
      (Nat.beq a M60)
      (fun b t2 _ => List.rec (motive := fun _ => Bool)
        (orB (orB (Nat.beq a M60) (Nat.beq b M60))
             (orB (Nat.beq (Nat.land a b) M60) (Nat.beq (Nat.lor a b) M60)))
        (fun c t3 _ => List.rec (motive := fun _ => Bool)
          (orB (Nat.beq (Nat.land (Nat.land a b) c) M60)
          (orB (Nat.beq (Nat.lor (Nat.lor a b) c) M60)
          (orB (Nat.beq (Nat.lor (Nat.land a b) c) M60)
          (orB (Nat.beq (Nat.land (Nat.lor a b) c) M60)
          (orB (Nat.beq (Nat.lor (Nat.land a c) b) M60)
          (orB (Nat.beq (Nat.land (Nat.lor a c) b) M60)
          (orB (Nat.beq (Nat.lor (Nat.land b c) a) M60)
               (Nat.beq (Nat.land (Nat.lor b c) a) M60))))))))
          (fun _ _ _ => false) t3)
        t2)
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

def chkSlack (maxNext csz : ℕ) (sw : ℕ) (r : List ℕ) (k : Bool) : Bool :=
  Bool.rec k
    (Bool.rec
      (Bool.rec k (Bool.rec false k (okBipCons sw r)) (Nat.beq (Nat.succ csz) maxNext))
      (Bool.rec false k (okLcaCons sw r))
      (Nat.beq csz maxNext))
    (Nat.ble 4 maxNext)

def bOne (maxNext sz : ℕ) (next : List ℕ → Bool) (ws : List ℕ)
    (a b sa sb base : ℕ) (pre mid post : List ℕ) (w : ℕ) : Bool :=
  frc w (fun w2 =>
    Bool.rec false
      (frc (nsep w2) (fun sw =>
       revK mid post (fun m => revK pre m (fun r =>
        orB
          (Bool.rec false
            (Bool.rec false
              (chkSlack maxNext (Nat.sub sz 1) sw r (insK w2 r (fun c => call next c)))
              (Nat.beq (Nat.lor sw base) M60))
            (Nat.ble (Nat.sub sz 1) maxNext))
        (orB
          (Bool.rec false
            (Bool.rec false
              (chkSlack maxNext sz sw (a :: r) (insK a r (fun r1 => insK w2 r1 (fun c => call next c))))
              (Nat.beq (Nat.lor (Nat.lor sw base) sa) M60))
            (Nat.ble sz maxNext))
        (orB
          (Bool.rec false
            (Bool.rec false
              (chkSlack maxNext sz sw (b :: r) (insK b r (fun r1 => insK w2 r1 (fun c => call next c))))
              (Nat.beq (Nat.lor (Nat.lor sw base) sb) M60))
            (Nat.ble sz maxNext))
          (Bool.rec false
            (chkSlack maxNext (Nat.succ sz) sw (a :: b :: r) (insK b r (fun r1 => insK a r1 (fun r2 => insK w2 r2 (fun c => call next c)))))
            (Nat.ble (Nat.succ sz) maxNext))))))))
      (isFresh w2 ws))

def bOneT (chkL : Bool) (next : List ℕ → Bool) (ws : List ℕ) (base : ℕ) (pre mid post : List ℕ) (w : ℕ) : Bool :=
  frc w (fun w2 =>
    Bool.rec false
      (frc (nsep w2) (fun sw =>
        Bool.rec false
          (revK mid post (fun m => revK pre m (fun r =>
            Bool.rec (insK w2 r (fun c => call next c))
              (Bool.rec false (insK w2 r (fun c => call next c)) (okLcaCons sw r))
              chkL)))
          (Nat.beq (Nat.lor sw base) M60)))
      (isFresh w2 ws))

def bPair (maxNext sz : ℕ) (next : List ℕ → Bool) (ws : List ℕ)
    (a b sa sb base : ℕ) (pre mid post : List ℕ) : Bool :=
  orB (bOne maxNext sz next ws a b sa sb base pre mid post (Nat.land a b))
      (bOne maxNext sz next ws a b sa sb base pre mid post (Nat.lor a b))

def bPairT (chkL : Bool) (next : List ℕ → Bool) (ws : List ℕ)
    (a b _ _ base : ℕ) (pre mid post : List ℕ) : Bool :=
  orB (bOneT chkL next ws base pre mid post (Nat.land a b))
      (bOneT chkL next ws base pre mid post (Nat.lor a b))

def innerAux (F : ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ → List ℕ → List ℕ → Bool)
    (a sa : ℕ) (pre : List ℕ) (preCut : ℕ) (rest mid : List ℕ) (midCut : ℕ) : Bool :=
  List.rec (motive := fun _ => List ℕ → ℕ → Bool) (fun _ _ => false)
    (fun b post ih mid midCut =>
      frc (nsep b) (fun sb =>
      frc (Nat.lor (Nat.lor preCut midCut) (ncuts post)) (fun base =>
        Bool.rec (frc (Nat.lor midCut sb) (fun mc1 => ih (b :: mid) mc1)) true
          (F a b sa sb base pre mid post))))
    rest mid midCut

def outerAux (F : ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ → List ℕ → List ℕ → Bool)
    (ws pre : List ℕ) (preCut : ℕ) : Bool :=
  List.rec (motive := fun _ => List ℕ → ℕ → Bool) (fun _ _ => false)
    (fun a rest ih pre preCut =>
      frc (nsep a) (fun sa =>
        Bool.rec (frc (Nat.lor preCut sa) (fun pc1 => ih (a :: pre) pc1)) true
          (innerAux F a sa pre preCut rest [] 0)))
    ws pre preCut

def stepF (k1 : ℕ) (next : List ℕ → Bool) (ws : List ℕ) : Bool :=
  frc (len ws) (fun sz =>
    orB (isGoal ws)
      (Bool.rec
        (outerAux (bPair (Nat.succ k1) sz next ws) ws [] 0)
        (outerAux (bPairT (Nat.ble 4 (Nat.succ k1)) next ws) ws [] 0)
        (Nat.beq sz (Nat.succ (Nat.succ k1)))))

def nopt2 : ℕ → List ℕ → Bool :=
  Nat.rec (motive := fun _ => List ℕ → Bool)
    reach2
    (fun k ih ws => stepF (Nat.succ (Nat.succ k)) ih ws)

def nopt : ℕ → List ℕ → Bool
  | 0, ws => isGoal ws
  | 1, ws => reach1 ws
  | k + 2, ws => nopt2 k ws

def rOf (pre mid post : List ℕ) : List ℕ := pre.reverse ++ (mid.reverse ++ post)

def keepL (chkL : Bool) (raw c : List ℕ) : List (List ℕ) :=
  if chkL then (if okLca raw then [c] else []) else [c]

def keepS (maxNext csz : ℕ) (raw c : List ℕ) : List (List ℕ) :=
  if Nat.ble 4 maxNext then
    if Nat.beq csz maxNext then (if okLca raw then [c] else [])
    else if Nat.beq (Nat.succ csz) maxNext then (if okBip raw then [c] else [])
    else [c]
  else [c]

def kidsBOne (maxNext sz : ℕ) (ws : List ℕ) (a b sa sb base : ℕ) (r : List ℕ) (w : ℕ) : List (List ℕ) :=
  if isFresh w ws then
    let sw := nsep w
    (if Nat.ble (Nat.sub sz 1) maxNext && Nat.beq (Nat.lor sw base) M60 then
      keepS maxNext (Nat.sub sz 1) (w :: r) (ins w r) else []) ++
    (if Nat.ble sz maxNext && Nat.beq (Nat.lor (Nat.lor sw base) sa) M60 then
      keepS maxNext sz (w :: a :: r) (ins w (ins a r)) else []) ++
    (if Nat.ble sz maxNext && Nat.beq (Nat.lor (Nat.lor sw base) sb) M60 then
      keepS maxNext sz (w :: b :: r) (ins w (ins b r)) else []) ++
    (if Nat.ble (Nat.succ sz) maxNext then
      keepS maxNext (Nat.succ sz) (w :: a :: b :: r) (ins w (ins a (ins b r))) else [])
  else []

def kidsBOneT (chkL : Bool) (ws : List ℕ) (base : ℕ) (r : List ℕ) (w : ℕ) : List (List ℕ) :=
  if isFresh w ws && Nat.beq (Nat.lor (nsep w) base) M60 then keepL chkL (w :: r) (ins w r) else []

def innerKids (maxNext sz : ℕ) (tight : Bool) (ws : List ℕ) (a sa : ℕ) (pre : List ℕ) (preCut : ℕ) :
    List ℕ → List ℕ → ℕ → List (List ℕ)
  | [], _, _ => []
  | b :: post, mid, midCut =>
      let sb := nsep b
      let base := Nat.lor (Nat.lor preCut midCut) (ncuts post)
      let r := rOf pre mid post
      (if tight then kidsBOneT (Nat.ble 4 maxNext) ws base r (Nat.land a b) ++ kidsBOneT (Nat.ble 4 maxNext) ws base r (Nat.lor a b)
       else kidsBOne maxNext sz ws a b sa sb base r (Nat.land a b) ++ kidsBOne maxNext sz ws a b sa sb base r (Nat.lor a b)) ++
      innerKids maxNext sz tight ws a sa pre preCut post (b :: mid) (Nat.lor midCut sb)

def outerKids (maxNext sz : ℕ) (tight : Bool) (ws : List ℕ) : List ℕ → List ℕ → ℕ → List (List ℕ)
  | [], _, _ => []
  | a :: rest, pre, preCut =>
      let sa := nsep a
      innerKids maxNext sz tight ws a sa pre preCut rest [] 0 ++
      outerKids maxNext sz tight ws rest (a :: pre) (Nat.lor preCut sa)

def kidsL (k1 : ℕ) (ws : List ℕ) : List (List ℕ) :=
  let sz := len ws
  outerKids (Nat.succ k1) sz (Nat.beq sz (Nat.succ (Nat.succ k1))) ws ws [] 0

def expand (k1 : ℕ) (L : List (List ℕ)) : List (List ℕ) := L.flatMap (kidsL k1)

lemma keepL_any (chkL : Bool) (raw c : List ℕ) (next : List ℕ → Bool) :
    (Bool.rec (next c) (Bool.rec false (next c) (okLca raw)) chkL) = (keepL chkL raw c).any next := by
  unfold keepL; rw [brec]; cases chkL <;> cases okLca raw <;> simp

lemma chkSlack_eq (maxNext csz w : ℕ) (r c : List ℕ) (next : List ℕ → Bool) :
    chkSlack maxNext csz (nsep w) r (next c) = (keepS maxNext csz (w :: r) c).any next := by
  unfold chkSlack keepS
  simp only [brec, okLcaCons_eq, okBipCons_eq]
  cases Nat.ble 4 maxNext <;> cases Nat.beq csz maxNext <;> cases Nat.beq (Nat.succ csz) maxNext <;>
    cases okLca (w :: r) <;> cases okBip (w :: r) <;> simp

theorem bOne_eq (maxNext sz : ℕ) (next : List ℕ → Bool) (ws : List ℕ)
    (a b sa sb base : ℕ) (pre mid post : List ℕ) (w : ℕ) :
    bOne maxNext sz next ws a b sa sb base pre mid post w =
      (kidsBOne maxNext sz ws a b sa sb base (rOf pre mid post) w).any next := by
  unfold bOne kidsBOne rOf
  simp only [brec, frc_eq, revK_eq, insK_eq, orB_eq, call_eq, chkSlack_eq]
  cases isFresh w ws
  · simp
  · simp only [↓reduceIte, List.any_append]
    have harm : ∀ (b1 b2 : Bool) (L : List (List ℕ)),
        (if b1 = true then if b2 = true then L.any next else false else false) =
        (if (b1 && b2) = true then L else []).any next := by
      intro b1 b2 L; cases b1 <;> cases b2 <;> simp
    have harm4 : ∀ (b1 : Bool) (L : List (List ℕ)),
        (if b1 = true then L.any next else false) =
        (if b1 = true then L else []).any next := by
      intro b1 L; cases b1 <;> simp
    rw [harm, harm, harm, harm4]; simp [Bool.or_assoc]

theorem bOneT_eq (chkL : Bool) (next : List ℕ → Bool) (ws : List ℕ)
    (base : ℕ) (pre mid post : List ℕ) (w : ℕ) :
    bOneT chkL next ws base pre mid post w =
      (kidsBOneT chkL ws base (rOf pre mid post) w).any next := by
  unfold bOneT kidsBOneT keepL rOf
  simp only [brec, frc_eq, revK_eq, insK_eq, call_eq, okLcaCons_eq]
  cases isFresh w ws <;> cases Nat.beq (Nat.lor (nsep w) base) M60 <;> cases chkL <;> cases okLca (w :: (pre.reverse ++ (mid.reverse ++ post))) <;> simp

theorem innerAux_eq (maxNext sz : ℕ) (tight : Bool) (next : List ℕ → Bool) (ws : List ℕ)
    (a sa : ℕ) (pre : List ℕ) (preCut : ℕ) :
    ∀ rest mid midCut,
      innerAux (if tight then bPairT (Nat.ble 4 maxNext) next ws else bPair maxNext sz next ws) a sa pre preCut rest mid midCut =
        (innerKids maxNext sz tight ws a sa pre preCut rest mid midCut).any next := by
  intro rest; induction rest with
  | nil => intro _ _; rfl
  | cons b post ih =>
    intro mid midCut
    change frc (nsep b) (fun sb =>
      frc (Nat.lor (Nat.lor preCut midCut) (ncuts post)) (fun base =>
        Bool.rec (motive := fun _ => Bool)
          (frc (Nat.lor midCut sb) (fun mc1 =>
            innerAux (if tight then bPairT (Nat.ble 4 maxNext) next ws else bPair maxNext sz next ws) a sa pre preCut post (b :: mid) mc1))
          true
          ((if tight then bPairT (Nat.ble 4 maxNext) next ws else bPair maxNext sz next ws) a b sa sb base pre mid post))) = _
    simp only [frc_eq, brec, ih, innerKids, List.any_append]
    cases tight
    · simp only [Bool.false_eq_true, ↓reduceIte, bPair, orB_eq, bOne_eq, List.any_append]
      cases (kidsBOne maxNext sz ws a b sa (nsep b) (Nat.lor (Nat.lor preCut midCut) (ncuts post)) (rOf pre mid post) (Nat.land a b)).any next <;>
      cases (kidsBOne maxNext sz ws a b sa (nsep b) (Nat.lor (Nat.lor preCut midCut) (ncuts post)) (rOf pre mid post) (Nat.lor a b)).any next <;> simp
    · simp only [↓reduceIte, bPairT, orB_eq, bOneT_eq, List.any_append]
      cases (kidsBOneT (Nat.ble 4 maxNext) ws (Nat.lor (Nat.lor preCut midCut) (ncuts post)) (rOf pre mid post) (Nat.land a b)).any next <;>
      cases (kidsBOneT (Nat.ble 4 maxNext) ws (Nat.lor (Nat.lor preCut midCut) (ncuts post)) (rOf pre mid post) (Nat.lor a b)).any next <;> simp

theorem outerAux_eq (maxNext sz : ℕ) (tight : Bool) (next : List ℕ → Bool) (ws : List ℕ) :
    ∀ rem pre preCut,
      outerAux (if tight then bPairT (Nat.ble 4 maxNext) next ws else bPair maxNext sz next ws) rem pre preCut =
        (outerKids maxNext sz tight ws rem pre preCut).any next := by
  intro rem; induction rem with
  | nil => intro _ _; rfl
  | cons a rest ih =>
    intro pre preCut
    change frc (nsep a) (fun sa =>
      Bool.rec (motive := fun _ => Bool)
        (frc (Nat.lor preCut sa) (fun pc1 =>
          outerAux (if tight then bPairT (Nat.ble 4 maxNext) next ws else bPair maxNext sz next ws) rest (a :: pre) pc1))
        true
        (innerAux (if tight then bPairT (Nat.ble 4 maxNext) next ws else bPair maxNext sz next ws) a sa pre preCut rest [] 0)) = _
    simp only [frc_eq, brec, ih, innerAux_eq, outerKids, List.any_append]
    cases (innerKids maxNext sz tight ws a (nsep a) pre preCut rest [] 0).any next <;> simp

theorem stepF_eq (k1 : ℕ) (next : List ℕ → Bool) (ws : List ℕ) :
    stepF k1 next ws = ((ws == [M60]) || (kidsL k1 ws).any next) := by
  unfold stepF kidsL
  simp only [frc_eq, orB_eq, isGoal_eq, brec]
  congr 1
  cases h : Nat.beq (len ws) (Nat.succ (Nat.succ k1))
  · simpa [h] using outerAux_eq (Nat.succ k1) (len ws) false next ws ws [] 0
  · simpa [h] using outerAux_eq (Nat.succ k1) (len ws) true next ws ws [] 0

theorem expand_refute (k : ℕ) (L : List (List ℕ))
    (h1 : L.all (fun ws => !(ws == [M60])) = true)
    (h2 : (expand (k + 2) L).all (fun c => !nopt (k + 2) c) = true) :
    L.all (fun ws => !nopt (k + 3) ws) = true := by
  rw [List.all_eq_true]; intro ws hws
  change !stepF (k + 2) (nopt (k + 2)) ws = true
  rw [stepF_eq]
  have hng : (ws == [M60]) = false := by simpa using List.all_eq_true.mp h1 ws hws
  rw [hng, Bool.false_or, Bool.not_eq_true']
  cases h : (kidsL (k + 2) ws).any (nopt (k + 2))
  · rfl
  · exfalso
    obtain ⟨c, hc, hnc⟩ := List.any_eq_true.mp h
    have hm : c ∈ expand (k + 2) L := List.mem_flatMap.mpr ⟨ws, hws, hc⟩
    have := List.all_eq_true.mp h2 c hm
    simp [hnc] at this

lemma bopP_mon (p : ℕ) (a b z : ℕ) (hz : z ∈ bopP a b)
    (hd : z.testBit p = true ∧ z.testBit (P + p) = false) :
    (a.testBit p = true ∧ a.testBit (P + p) = false) ∨ (b.testBit p = true ∧ b.testBit (P + p) = false) := by
  simp only [bopP, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz.1 with rfl | rfl <;> revert hd <;>
    simp only [Nat.testBit_land, Nat.testBit_lor] <;>
    cases a.testBit p <;> cases a.testBit (P + p) <;> cases b.testBit p <;> cases b.testBit (P + p) <;> simp

lemma sep_of_live {k : ℕ} {s : Finset ℕ} (h : live bopP M60 k s) {p : ℕ} (hp : p < P) :
    ∃ w ∈ s, w.testBit p = true ∧ w.testBit (P + p) = false := by
  have hm1 : M60.testBit p = true := by rw [testBit_M60]; exact decide_eq_true hp
  have hm2 : M60.testBit (P + p) = false := by rw [testBit_M60]; exact decide_eq_false (by omega)
  exact live_separates (fun w => w.testBit p = true ∧ w.testBit (P + p) = false) ⟨hm1, hm2⟩ (bopP_mon p) h

lemma ncuts_of_live {k : ℕ} {ws : List ℕ} (h : live bopP M60 k ws.toFinset) : ncuts ws = M60 := by
  apply Nat.eq_of_testBit_eq; intro p
  rw [testBit_ncuts, testBit_M60]
  by_cases hp : p < P
  · simp only [hp, decide_true]
    obtain ⟨w, hw, h1, h2⟩ := sep_of_live h hp
    exact List.any_eq_true.mpr ⟨w, List.mem_toFinset.mp hw, by rw [testBit_nsep]; simp [hp, h1, h2]⟩
  · simp only [hp, decide_false]
    cases ha : ws.any (fun w => (nsep w).testBit p)
    · rfl
    · exfalso; obtain ⟨w, _, hw⟩ := List.any_eq_true.mp ha
      rw [testBit_nsep] at hw; simp [hp] at hw

def uniqSep (s : Finset ℕ) (u : ℕ) (p : ℕ) : Prop :=
  p < P ∧ u.testBit p = true ∧ u.testBit (P + p) = false ∧
  ∀ w ∈ s, w ≠ u → ¬(w.testBit p = true ∧ w.testBit (P + p) = false)

theorem live_tight_no_lca_conflict : ∀ k (s : Finset ℕ),
    (∀ x ∈ s, consistent x) →
    live bopP M60 k s → s.card = k + 1 →
    ∀ u ∈ s, ∀ v ∈ s, u ≠ v →
      ∀ p1 p2 q1 q2,
        uniqSep s u p1 → uniqSep s v p2 → p1 / NF = p2 / NF →
        uniqSep s u q1 → uniqSep s v q2 → q1 % NF = q2 % NF → False := by
  intro k; induction k with
  | zero =>
    intro s _ h _ u hu v hv huv _ _ _ _ _ _ _ _ _ _
    change s = {M60} at h; subst h
    simp only [Finset.mem_singleton] at hu hv; exact huv (hu.trans hv.symm)
  | succ k ih =>
    intro s hcons h hc u hu v hv huv p1 p2 q1 q2 hu1 hv2 hp12 hu3 hv4 hq12
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, hout, rest, rfl, tail⟩
    · have := live_card skip; omega
    · have hzr : z ∉ rest := fun hm => hout (by simp [hm])
      have htcard := live_card tail; rw [Finset.card_insert_of_notMem hzr] at htcard
      have h1 := Finset.card_insert_le a (insert b rest)
      have h2 := Finset.card_insert_le b rest
      have hrc : rest.card = k := by omega
      have ha_nr : a ∉ rest := by
        intro hm; rw [Finset.insert_comm, Finset.insert_eq_of_mem hm] at hc
        have := Finset.card_insert_le b rest; omega
      have hb_nr : b ∉ rest := by
        intro hm; rw [Finset.insert_eq_of_mem hm] at hc
        have := Finset.card_insert_le a rest; omega
      have ht_eq : (insert z rest).card = k + 1 := by rw [Finset.card_insert_of_notMem hzr, hrc]
      have hz_form : z = a &&& b ∨ z = a ||| b := by
        simp only [bopP, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz; exact hz.1
      have hcons_z : consistent z := by
        rcases hz_form with rfl | rfl
        · exact consistent_and (hcons a (by simp)) (hcons b (by simp))
        · exact consistent_or (hcons a (by simp)) (hcons b (by simp))
      have hcons_tail : ∀ x ∈ insert z rest, consistent x := by
        intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact hcons_z
        · exact hcons x (by simp [hx'])
      have transfer_same : ∀ x, x ∈ insert a (insert b rest) → (x = a ∨ x = b) →
          ∀ p0, uniqSep (insert a (insert b rest)) x p0 → uniqSep (insert z rest) z p0 := by
        intro x _ hxab p0 hux
        have hno_r : ∀ w ∈ rest, ¬(w.testBit p0 = true ∧ w.testBit (P + p0) = false) := by
          intro w hw
          have hwx : w ≠ x := by rcases hxab with rfl | rfl <;> (intro he; subst he; first | exact ha_nr hw | exact hb_nr hw)
          exact hux.2.2.2 w (by simp [hw]) hwx
        obtain ⟨w, hw, hwt, hwf⟩ := sep_of_live tail hux.1
        rcases Finset.mem_insert.mp hw with rfl | hwr
        · refine ⟨hux.1, hwt, hwf, fun y hy hyz => ?_⟩
          have hyr : y ∈ rest := (Finset.mem_insert.mp hy).resolve_left hyz
          exact hno_r y hyr
        · exact False.elim (hno_r w hwr ⟨hwt, hwf⟩)
      have transfer_rest : ∀ x ∈ rest, ∀ p0,
          uniqSep (insert a (insert b rest)) x p0 → uniqSep (insert z rest) x p0 := by
        intro x hxr p0 hux
        have hxa : a ≠ x := fun he => ha_nr (he ▸ hxr)
        have hxb : b ≠ x := fun he => hb_nr (he ▸ hxr)
        refine ⟨hux.1, hux.2.1, hux.2.2.1, fun y hy hyx => ?_⟩
        rcases Finset.mem_insert.mp hy with hyz | hyr
        · subst hyz; intro hsep
          rcases bopP_mon p0 a b y hz hsep with hma | hmb
          · exact hux.2.2.2 a (by simp) hxa hma
          · exact hux.2.2.2 b (by simp) hxb hmb
        · exact hux.2.2.2 y (by simp [hyr]) hyx
      have case_ab : ∀ (x y : ℕ), x ∈ insert a (insert b rest) → y ∈ insert a (insert b rest) →
          ((x = a ∧ y = b) ∨ (x = b ∧ y = a)) →
          uniqSep (insert a (insert b rest)) x p1 → uniqSep (insert a (insert b rest)) y p2 →
          uniqSep (insert a (insert b rest)) x q1 → uniqSep (insert a (insert b rest)) y q2 → False := by
        intro x y hx hy hxy hx1 hy2 hx3 hy4
        have hxy_ne : x ≠ y := by rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hab; exact hab.symm
        have hcy : consistent y := hcons y hy
        rcases hz_form with hz_and | hz_or
        · have hy_q1f : y.testBit (P + q1) = false := by
            rw [hcy.2.2 q1 q2 hx3.1 hy4.1 hq12]; exact hy4.2.2.1
          have hy_q1t : y.testBit q1 = false := by
            cases hyt : y.testBit q1
            · rfl
            · exact False.elim (hx3.2.2.2 y hy hxy_ne.symm ⟨hyt, hy_q1f⟩)
          have hz_q1t : z.testBit q1 = false := by
            rw [hz_and, Nat.testBit_land]; rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [hy_q1t]
          have hzx := (transfer_same x hx (by rcases hxy with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp) q1 hx3).2.1
          rw [hz_q1t] at hzx; exact Bool.noConfusion hzx
        · have hy_p1t : y.testBit p1 = true := by
            rw [hcy.2.1 p1 p2 hx1.1 hy2.1 hp12]; exact hy2.2.1
          have hy_p1f : y.testBit (P + p1) = true := by
            cases hyf : y.testBit (P + p1)
            · exact False.elim (hx1.2.2.2 y hy hxy_ne.symm ⟨hy_p1t, hyf⟩)
            · rfl
          have hz_p1f : z.testBit (P + p1) = true := by
            rw [hz_or, Nat.testBit_lor]; rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [hy_p1f]
          have hzx := (transfer_same x hx (by rcases hxy with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp) p1 hx1).2.2.1
          rw [hz_p1f] at hzx; exact Bool.noConfusion hzx
      rcases Finset.mem_insert.mp hu with hua | hu'
      · rcases Finset.mem_insert.mp hv with hva | hv'
        · exact huv (hua.trans hva.symm)
        · rcases Finset.mem_insert.mp hv' with hvb | hvr
          · exact case_ab u v hu hv (Or.inl ⟨hua, hvb⟩) hu1 hv2 hu3 hv4
          · exact ih (insert z rest) hcons_tail tail ht_eq z (by simp) v (by simp [hvr]) (fun he => hzr (he ▸ hvr))
              p1 p2 q1 q2 (transfer_same u hu (Or.inl hua) p1 hu1) (transfer_rest v hvr p2 hv2) hp12
              (transfer_same u hu (Or.inl hua) q1 hu3) (transfer_rest v hvr q2 hv4) hq12
      · rcases Finset.mem_insert.mp hu' with hub | hur
        · rcases Finset.mem_insert.mp hv with hva | hv'
          · exact case_ab u v hu hv (Or.inr ⟨hub, hva⟩) hu1 hv2 hu3 hv4
          · rcases Finset.mem_insert.mp hv' with hvb | hvr
            · exact huv (hub.trans hvb.symm)
            · exact ih (insert z rest) hcons_tail tail ht_eq z (by simp) v (by simp [hvr]) (fun he => hzr (he ▸ hvr))
                p1 p2 q1 q2 (transfer_same u hu (Or.inr hub) p1 hu1) (transfer_rest v hvr p2 hv2) hp12
                (transfer_same u hu (Or.inr hub) q1 hu3) (transfer_rest v hvr q2 hv4) hq12
        · rcases Finset.mem_insert.mp hv with hva | hv'
          · exact ih (insert z rest) hcons_tail tail ht_eq u (by simp [hur]) z (by simp) (fun he => hzr (he.symm ▸ hur))
              p1 p2 q1 q2 (transfer_rest u hur p1 hu1) (transfer_same v hv (Or.inl hva) p2 hv2) hp12
              (transfer_rest u hur q1 hu3) (transfer_same v hv (Or.inl hva) q2 hv4) hq12
          · rcases Finset.mem_insert.mp hv' with hvb | hvr
            · exact ih (insert z rest) hcons_tail tail ht_eq u (by simp [hur]) z (by simp) (fun he => hzr (he.symm ▸ hur))
                p1 p2 q1 q2 (transfer_rest u hur p1 hu1) (transfer_same v hv (Or.inr hvb) p2 hv2) hp12
                (transfer_rest u hur q1 hu3) (transfer_same v hv (Or.inr hvb) q2 hv4) hq12
            · exact ih (insert z rest) hcons_tail tail ht_eq u (by simp [hur]) v (by simp [hvr]) huv
                p1 p2 q1 q2 (transfer_rest u hur p1 hu1) (transfer_rest v hvr p2 hv2) hp12
                (transfer_rest u hur q1 hu3) (transfer_rest v hvr q2 hv4) hq12

lemma testBit_uniqPairsGo (p : ℕ) (hp : p < P) : ∀ (ws : List ℕ) (z1 z2 : ℕ),
    ws.Nodup →
    (uniqPairsGo ws z1 z2).testBit p = true →
    z1.testBit p = false → z2.testBit p = false →
    ∃ u ∈ ws, u.testBit p = true ∧ u.testBit (P + p) = false ∧
      ∀ w ∈ ws, w ≠ u → ¬(w.testBit p = true ∧ w.testBit (P + p) = false) := by
  intro ws; induction ws with
  | nil =>
    intro z1 z2 _ h hz1 _
    change (Nat.land z1 (Nat.xor M60 z2)).testBit p = true at h
    rw [land_eq, Nat.testBit_land, hz1] at h; simp at h
  | cons w rest ih =>
    intro z1 z2 hnd h hz1 hz2
    obtain ⟨hw_nr, hrest_nd⟩ := List.nodup_cons.mp hnd
    change (frcT (nsep w) (fun s => frcT (Nat.lor z2 (Nat.land z1 s)) (fun z2' =>
      frcT (Nat.lor z1 s) (fun z1' => uniqPairsGo rest z1' z2')))).testBit p = true at h
    simp only [frcT_eq] at h
    cases hsw : (nsep w).testBit p
    · have hz1' : (Nat.lor z1 (nsep w)).testBit p = false := by rw [lor_eq, Nat.testBit_lor, hz1, hsw]; rfl
      have hz2' : (Nat.lor z2 (Nat.land z1 (nsep w))).testBit p = false := by rw [lor_eq, land_eq, Nat.testBit_lor, Nat.testBit_land, hz2, hsw]; simp
      obtain ⟨u, hu, hut, huf, huniq⟩ := ih _ _ hrest_nd h hz1' hz2'
      refine ⟨u, List.mem_cons_of_mem _ hu, hut, huf, fun y hy hyu => ?_⟩
      rcases List.mem_cons.mp hy with rfl | hy'
      · intro ⟨h1, h2⟩; rw [testBit_nsep] at hsw; simp [hp, h1, h2] at hsw
      · exact huniq y hy' hyu
    · have hwsep : w.testBit p = true ∧ w.testBit (P + p) = false := by
        rw [testBit_nsep] at hsw; simp only [hp, decide_true, Bool.true_and, Bool.and_eq_true, Bool.not_eq_true'] at hsw; exact hsw
      have hstep : ∀ (L : List ℕ) (a1 a2 : ℕ), a1.testBit p = true →
          (uniqPairsGo L a1 a2).testBit p = true →
          a2.testBit p = false ∧ ∀ y ∈ L, ¬(y.testBit p = true ∧ y.testBit (P + p) = false) := by
        intro L; induction L with
        | nil =>
          intro a1 a2 _ hl
          change (Nat.land a1 (Nat.xor M60 a2)).testBit p = true at hl
          rw [land_eq, xor_eq, Nat.testBit_land, Nat.testBit_xor, testBit_M60, decide_eq_true hp] at hl
          cases ha2 : a2.testBit p <;> simp [ha2] at hl
          exact ⟨rfl, fun _ hy => by simp at hy⟩
        | cons y ys ihy =>
          intro a1 a2 ha1 hl
          change (frcT (nsep y) (fun s => frcT (Nat.lor a2 (Nat.land a1 s)) (fun a2' =>
            frcT (Nat.lor a1 s) (fun a1' => uniqPairsGo ys a1' a2')))).testBit p = true at hl
          simp only [frcT_eq] at hl
          have ha1' : (Nat.lor a1 (nsep y)).testBit p = true := by rw [lor_eq, Nat.testBit_lor, ha1]; rfl
          obtain ⟨ha2'f, hys⟩ := ihy _ _ ha1' hl
          rw [lor_eq, land_eq, Nat.testBit_lor, Nat.testBit_land, ha1] at ha2'f
          cases ha2v : a2.testBit p <;> cases hsy : (nsep y).testBit p <;> simp [ha2v, hsy] at ha2'f
          refine ⟨rfl, fun q hq => ?_⟩
          rcases List.mem_cons.mp hq with rfl | hq'
          · intro ⟨h1, h2⟩; rw [testBit_nsep] at hsy; simp [hp, h1, h2] at hsy
          · exact hys q hq'
      have hz1' : (Nat.lor z1 (nsep w)).testBit p = true := by rw [lor_eq, Nat.testBit_lor, hsw]; simp
      have hno_rest := (hstep rest _ _ hz1' h).2
      refine ⟨w, by simp, hwsep.1, hwsep.2, fun y hy hyw => ?_⟩
      rcases List.mem_cons.mp hy with rfl | hy'
      · exact False.elim (hyw rfl)
      · exact hno_rest y hy'

lemma uniqSep_of_U {ws : List ℕ} (hnd : ws.Nodup) {w p : ℕ} (hw : w ∈ ws)
    (hbit : (Nat.land (nsep w) (uniqPairsGo ws 0 0)).testBit p = true) : uniqSep ws.toFinset w p := by
  rw [land_eq, Nat.testBit_land, Bool.and_eq_true] at hbit
  have hns := hbit.1; rw [testBit_nsep] at hns
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hns
  obtain ⟨⟨hp, hwt⟩, hwf⟩ := hns
  obtain ⟨u, hu, hut, huf, huniq⟩ := testBit_uniqPairsGo p hp ws 0 0 hnd hbit.2 (by simp) (by simp)
  have heq : w = u := by by_contra hne; exact huniq w hw hne ⟨hwt, hwf⟩
  subst heq
  exact ⟨hp, hut, huf, fun y hy hyu => huniq y (List.mem_toFinset.mp hy) hyu⟩

lemma maskBits_sound (key : ℕ → ℕ) (u : ℕ) :
    ∀ (ms : List (ℕ × ℕ)) (acc : ℕ),
      (∀ m ∈ ms, ∃ k, m.1 = 2 ^ k ∧ ∀ p, m.2.testBit p = true → p < P ∧ key p = k) →
      (∀ k, acc.testBit k = true → ∃ p, u.testBit p = true ∧ key p = k) →
      ∀ k, (maskBits ms u acc).testBit k = true → ∃ p, u.testBit p = true ∧ key p = k := by
  intro ms; induction ms with
  | nil => intro acc _ hacc; exact hacc
  | cons m rest ih =>
    intro acc hms hacc
    obtain ⟨k0, hm1, hm2⟩ := hms m (by simp)
    have hrest : ∀ q ∈ rest, ∃ k, q.1 = 2 ^ k ∧ ∀ p, q.2.testBit p = true → p < P ∧ key p = k :=
      fun q hq => hms q (List.mem_cons_of_mem _ hq)
    change ∀ k, (Bool.rec (motive := fun _ => ℕ) (frcT (Nat.lor acc m.1) (maskBits rest u))
      (maskBits rest u acc) (Nat.beq (Nat.land u m.2) 0)).testBit k = true → _
    rw [brec]
    by_cases h0 : Nat.beq (Nat.land u m.2) 0 = true
    · simp only [h0, ↓reduceIte]; exact ih acc hrest hacc
    · simp only [h0, Bool.false_eq_true, ↓reduceIte, frcT_eq]
      apply ih (Nat.lor acc m.1) hrest
      intro k hk
      rw [lor_eq, Nat.testBit_lor, Bool.or_eq_true] at hk
      rcases hk with ha | hmbit
      · exact hacc k ha
      · rw [hm1, Nat.testBit_two_pow] at hmbit
        have heq : k0 = k := of_decide_eq_true hmbit
        subst heq
        have hne : Nat.land u m.2 ≠ 0 := fun he => h0 (Nat.beq_eq.mpr he)
        have htb := Nat.testBit_log2 hne
        rw [land_eq, Nat.testBit_land, Bool.and_eq_true] at htb
        exact ⟨Nat.log2 (Nat.land u m.2), htb.1, (hm2 _ htb.2).2⟩

lemma maskGroups_sound (key : ℕ → ℕ) (u : ℕ) :
    ∀ (gs : List (ℕ × List (ℕ × ℕ))) (acc : ℕ),
      (∀ g ∈ gs, ∀ m ∈ g.2, ∃ k, m.1 = 2 ^ k ∧ ∀ p, m.2.testBit p = true → p < P ∧ key p = k) →
      (∀ k, acc.testBit k = true → ∃ p, u.testBit p = true ∧ key p = k) →
      ∀ k, (maskGroups gs u acc).testBit k = true → ∃ p, u.testBit p = true ∧ key p = k := by
  intro gs; induction gs with
  | nil => intro acc _ hacc; exact hacc
  | cons g rest ih =>
    intro acc hgs hacc
    have hrest : ∀ q ∈ rest, ∀ m ∈ q.2, ∃ k, m.1 = 2 ^ k ∧ ∀ p, m.2.testBit p = true → p < P ∧ key p = k :=
      fun q hq => hgs q (List.mem_cons_of_mem _ hq)
    change ∀ k, (Bool.rec (motive := fun _ => ℕ) (frcT (maskBits g.2 u acc) (maskGroups rest u))
      (maskGroups rest u acc) (Nat.beq (Nat.land u g.1) 0)).testBit k = true → _
    rw [brec]
    by_cases h0 : Nat.beq (Nat.land u g.1) 0 = true
    · simp only [h0, ↓reduceIte]; exact ih acc hrest hacc
    · simp only [h0, Bool.false_eq_true, ↓reduceIte, frcT_eq]
      exact ih (maskBits g.2 u acc) hrest (maskBits_sound key u g.2 acc (hgs g (by simp)) hacc)

lemma hT_GROUPS_spec : ∀ g ∈ T_GROUPS, ∀ m ∈ g.2, ∃ ti, m.1 = 2 ^ ti ∧ ∀ p, m.2.testBit p = true → p < P ∧ p / NF = ti := by
  intro g hg m hm
  have h1 := List.all_eq_true.mp (List.all_eq_true.mp hT_GROUPS g hg) m hm
  simp only [Bool.and_eq_true, beq_iff_eq, Nat.blt_eq] at h1
  refine ⟨Nat.log2 m.1, h1.1.1.1, fun p hp => ?_⟩
  have hlt : p < P := by
    by_contra hge; rw [testBit_lt_P60 h1.1.2 (Nat.le_of_not_lt hge)] at hp; exact Bool.noConfusion hp
  have h2 := List.all_eq_true.mp h1.2 p (List.mem_range.mpr hlt)
  simp only [hp, Bool.not_true, Bool.false_or, beq_iff_eq] at h2
  exact ⟨hlt, h2⟩

lemma hF_M_spec : ∀ m ∈ F_M, ∃ fi, ∀ p, m.testBit p = true → p < P ∧ p % NF = fi := by
  intro m hm
  obtain ⟨fm, hfm, rfl⟩ := List.mem_map.mp hm
  have h1 := List.all_eq_true.mp hF_MASKS fm hfm
  simp only [Bool.and_eq_true, beq_iff_eq, Nat.blt_eq] at h1
  refine ⟨Nat.log2 fm.1, fun p hp => ?_⟩
  have hlt : p < P := by
    by_contra hge; rw [testBit_lt_P60 h1.1.2 (Nat.le_of_not_lt hge)] at hp; exact Bool.noConfusion hp
  have h2 := List.all_eq_true.mp h1.2 p (List.mem_range.mpr hlt)
  simp only [hp, Bool.not_true, Bool.false_or, beq_iff_eq] at h2
  exact ⟨hlt, h2⟩

lemma fConflict_false_of (u1 u2 : ℕ) (ms : List ℕ)
    (hno : ∀ m ∈ ms, Nat.land u1 m = 0 ∨ Nat.land u2 m = 0) :
    fConflict u1 u2 ms = false := by
  induction ms with
  | nil => rfl
  | cons m rest ih =>
    change Bool.rec (motive := fun _ => Bool)
      (Bool.rec true (fConflict u1 u2 rest) (Nat.beq (Nat.land u2 m) 0))
      (fConflict u1 u2 rest) (Nat.beq (Nat.land u1 m) 0) = false
    rw [brec, brec]
    have hih := ih (fun q hq => hno q (List.mem_cons_of_mem _ hq))
    rcases hno m (by simp) with h1 | h2
    · rw [Nat.beq_eq.mpr h1]; simp [hih]
    · rw [Nat.beq_eq.mpr h2]; cases Nat.beq (Nat.land u1 m) 0 <;> simp [hih]

lemma pairConflict_false_of (ts1 u1 : ℕ) (rest : List (ℕ × ℕ))
    (hno : ∀ p ∈ rest, Nat.land ts1 p.1 = 0 ∨ fConflict u1 p.2 F_M = false) :
    pairConflict ts1 u1 rest = false := by
  induction rest with
  | nil => rfl
  | cons p ps ih =>
    change Bool.rec (motive := fun _ => Bool)
      (Bool.rec (pairConflict ts1 u1 ps) true (fConflict u1 p.2 F_M))
      (pairConflict ts1 u1 ps) (Nat.beq (Nat.land ts1 p.1) 0) = false
    rw [brec, brec]
    have hih := ih (fun q hq => hno q (List.mem_cons_of_mem _ hq))
    rcases hno p (by simp) with h1 | h2
    · rw [Nat.beq_eq.mpr h1]; simp [hih]
    · rw [h2]; cases Nat.beq (Nat.land ts1 p.1) 0 <;> simp [hih]

lemma okLca_of_live {k : ℕ} {ws : List ℕ} (hnd : ws.Nodup) (hcons : ∀ x ∈ ws, consistent x)
    (h : live bopP M60 k ws.toFinset) (hc : ws.length = k + 1) : okLca ws = true := by
  unfold okLca; rw [okLcaGo_eq, frc_eq, brec, List.append_nil]
  set U := uniqPairsGo ws 0 0
  by_cases hU0 : Nat.beq U 0 = true
  · simp [hU0]
  · simp only [hU0, Bool.false_eq_true, ↓reduceIte]
    have hcard : ws.toFinset.card = k + 1 := by rw [List.toFinset_card_of_nodup hnd, hc]
    have hcons_fs : ∀ x ∈ ws.toFinset, consistent x := fun x hx => hcons x (List.mem_toFinset.mp hx)
    suffices hgo : ∀ (L : List ℕ) (acc : List (ℕ × ℕ)),
        L.Nodup → (∀ w ∈ L, w ∈ ws) →
        (∀ s ∈ acc, ∃ v ∈ ws, v ∉ L ∧
          (∀ ti, s.1.testBit ti = true → ∃ p, uniqSep ws.toFinset v p ∧ p / NF = ti) ∧
          (∀ q, s.2.testBit q = true → uniqSep ws.toFinset v q)) →
        buildSigsN U (L.map nsep) acc = true by
      exact hgo ws.reverse [] (List.nodup_reverse.mpr hnd) (fun _ hx => List.mem_reverse.mp hx) (fun _ hs => by simp at hs)
    intro L; induction L with
    | nil => intro _ _ _ _; rfl
    | cons w rest ih =>
      intro acc hLnd hsub hacc
      obtain ⟨hw_nr, hrest_nd⟩ := List.nodup_cons.mp hLnd
      have hw_ws : w ∈ ws := hsub w (by simp)
      have hsub_r : ∀ x ∈ rest, x ∈ ws := fun x hx => hsub x (List.mem_cons_of_mem _ hx)
      have hacc_r : ∀ s ∈ acc, ∃ v ∈ ws, v ∉ rest ∧
          (∀ ti, s.1.testBit ti = true → ∃ p, uniqSep ws.toFinset v p ∧ p / NF = ti) ∧
          (∀ q, s.2.testBit q = true → uniqSep ws.toFinset v q) := by
        intro s hs; obtain ⟨v, hv, hvL, h1, h2⟩ := hacc s hs
        exact ⟨v, hv, fun hm => hvL (List.mem_cons_of_mem _ hm), h1, h2⟩
      rw [List.map_cons]
      change frc (Nat.land (nsep w) U) (fun u =>
        Bool.rec (motive := fun _ => Bool)
          (frc (maskGroups T_GROUPS u 0) (fun ts =>
            Bool.rec (buildSigsN U (rest.map nsep) ((ts, u) :: acc)) false (pairConflict ts u acc)))
          (buildSigsN U (rest.map nsep) acc)
          (Nat.beq u 0)) = true
      simp only [frc_eq, brec]
      by_cases hu0 : Nat.beq (Nat.land (nsep w) U) 0 = true
      · simp only [hu0, ↓reduceIte]; exact ih acc hrest_nd hsub_r hacc_r
      · simp only [hu0, Bool.false_eq_true, ↓reduceIte]
        set u := Nat.land (nsep w) U
        set ts := maskGroups T_GROUPS u 0
        have hu_sep : ∀ q, u.testBit q = true → uniqSep ws.toFinset w q :=
          fun q hq => uniqSep_of_U hnd hw_ws hq
        have hts : ∀ ti, ts.testBit ti = true → ∃ p, uniqSep ws.toFinset w p ∧ p / NF = ti := by
          intro ti hti
          obtain ⟨p, hpu, hpk⟩ := maskGroups_sound (· / NF) u T_GROUPS 0 hT_GROUPS_spec (fun _ h0 => by simp at h0) ti hti
          exact ⟨p, hu_sep p hpu, hpk⟩
        have hpc : pairConflict ts u acc = false := by
          apply pairConflict_false_of; intro s hs
          by_cases hT0 : Nat.land ts s.1 = 0
          · exact Or.inl hT0
          · right; apply fConflict_false_of; intro m hm
            by_contra hboth; push Not at hboth
            obtain ⟨v, hv_ws, hvL, hvT, hvU⟩ := hacc s hs
            have hwv : w ≠ v := fun he => hvL (he ▸ by simp)
            set ti := Nat.log2 (Nat.land ts s.1)
            have htbT := Nat.testBit_log2 hT0
            rw [land_eq, Nat.testBit_land, Bool.and_eq_true] at htbT
            obtain ⟨p1, hp1, hp1k⟩ := hts ti htbT.1
            obtain ⟨p2, hp2, hp2k⟩ := hvT ti htbT.2
            obtain ⟨fi, hfm⟩ := hF_M_spec m hm
            set q1 := Nat.log2 (Nat.land u m)
            set q2 := Nat.log2 (Nat.land s.2 m)
            have htb1 := Nat.testBit_log2 hboth.1
            have htb2 := Nat.testBit_log2 hboth.2
            rw [land_eq, Nat.testBit_land, Bool.and_eq_true] at htb1 htb2
            have hq1 := hu_sep q1 htb1.1
            have hq2 := hvU q2 htb2.1
            have hq1k := (hfm q1 htb1.2).2
            have hq2k := (hfm q2 htb2.2).2
            exact live_tight_no_lca_conflict k ws.toFinset hcons_fs h hcard
              w (List.mem_toFinset.mpr hw_ws) v (List.mem_toFinset.mpr hv_ws) hwv
              p1 p2 q1 q2 hp1 hp2 (hp1k.trans hp2k.symm) hq1 hq2 (hq1k.trans hq2k.symm)
        simp only [hpc, Bool.false_eq_true, ↓reduceIte]
        apply ih ((ts, u) :: acc) hrest_nd hsub_r
        intro s hs
        rcases List.mem_cons.mp hs with rfl | hs'
        · exact ⟨w, hw_ws, hw_nr, hts, hu_sep⟩
        · exact hacc_r s hs'

def lcaConflict (s : Finset ℕ) (u v : ℕ) : Prop :=
  u ≠ v ∧
  (∃ p1 p2, uniqSep s u p1 ∧ uniqSep s v p2 ∧ p1 / NF = p2 / NF) ∧
  (∃ q1 q2, uniqSep s u q1 ∧ uniqSep s v q2 ∧ q1 % NF = q2 % NF)

theorem live_slack1_lca_bipartite : ∀ k (s : Finset ℕ),
    (∀ x ∈ s, consistent x) →
    live bopP M60 k s → s.card = k →
    ∃ col : ℕ → Bool, ∀ u ∈ s, ∀ v ∈ s, lcaConflict s u v → col u ≠ col v := by
  intro k; induction k with
  | zero =>
    intro s _ h hc
    change s = {M60} at h; subst h; simp at hc
  | succ k ih =>
    intro s hcons h hc
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, hout, rest, rfl, tail⟩
    · refine ⟨fun _ => false, fun u hu v hv ⟨huv, ⟨p1, p2, hu1, hv2, hp12⟩, ⟨q1, q2, hu3, hv4, hq12⟩⟩ => ?_⟩
      exact False.elim (live_tight_no_lca_conflict k s hcons skip hc u hu v hv huv p1 p2 q1 q2 hu1 hv2 hp12 hu3 hv4 hq12)
    · have hzr : z ∉ rest := fun hm => hout (by simp [hm])
      have htcard := live_card tail; rw [Finset.card_insert_of_notMem hzr] at htcard
      have hz_form : z = a &&& b ∨ z = a ||| b := by
        simp only [bopP, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz; exact hz.1
      have hcons_z : consistent z := by
        rcases hz_form with rfl | rfl
        · exact consistent_and (hcons a (by simp)) (hcons b (by simp))
        · exact consistent_or (hcons a (by simp)) (hcons b (by simp))
      have hcons_tail : ∀ x ∈ insert z rest, consistent x := by
        intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact hcons_z
        · exact hcons x (by simp [hx'])
      by_cases ha_r : a ∈ rest
      · have hb_nr : b ∉ rest := by
          intro hb_r
          have hs_eq : insert a (insert b rest) = rest := by
            rw [Finset.insert_eq_of_mem hb_r, Finset.insert_eq_of_mem ha_r]
          rw [hs_eq] at hc; omega
        have hrc : rest.card = k := by
          have hs_eq : insert a (insert b rest) = insert b rest := by
            rw [Finset.insert_comm, Finset.insert_eq_of_mem ha_r]
          rw [hs_eq, Finset.card_insert_of_notMem hb_nr] at hc; omega
        have ht_eq : (insert z rest).card = k + 1 := by rw [Finset.card_insert_of_notMem hzr, hrc]
        refine ⟨fun x => decide (x = a), fun u hu v hv ⟨huv, ⟨p1, p2, hu1, hv2, hp12⟩, ⟨q1, q2, hu3, hv4, hq12⟩⟩ => ?_⟩
        by_cases hua : u = a
        · subst hua; simp [Ne.symm huv]
        · by_cases hva : v = a
          · subst hva; simp [hua]
          · have transfer_b : ∀ p0, uniqSep (insert a (insert b rest)) b p0 → uniqSep (insert z rest) z p0 := by
              intro p0 hub
              have hno_r : ∀ w ∈ rest, ¬(w.testBit p0 = true ∧ w.testBit (P + p0) = false) := by
                intro w hw; exact hub.2.2.2 w (by simp [hw]) (fun he => hb_nr (he ▸ hw))
              obtain ⟨w, hw, hwt, hwf⟩ := sep_of_live tail hub.1
              rcases Finset.mem_insert.mp hw with rfl | hwr
              · refine ⟨hub.1, hwt, hwf, fun y hy hyz => hno_r y ((Finset.mem_insert.mp hy).resolve_left hyz)⟩
              · exact False.elim (hno_r w hwr ⟨hwt, hwf⟩)
            have transfer_r : ∀ x ∈ rest, x ≠ a → ∀ p0, uniqSep (insert a (insert b rest)) x p0 → uniqSep (insert z rest) x p0 := by
              intro x hxr hxa p0 hux
              have hxb : b ≠ x := fun he => hb_nr (he ▸ hxr)
              refine ⟨hux.1, hux.2.1, hux.2.2.1, fun y hy hyx => ?_⟩
              rcases Finset.mem_insert.mp hy with rfl | hyr
              · intro hsep; rcases bopP_mon p0 a b y hz hsep with hma | hmb
                · exact hux.2.2.2 a (by simp) (Ne.symm hxa) hma
                · exact hux.2.2.2 b (by simp) hxb hmb
              · exact hux.2.2.2 y (by simp [hyr]) hyx
            have hu' : u = b ∨ u ∈ rest := by
              rcases Finset.mem_insert.mp hu with h | h; exact absurd h hua
              exact Finset.mem_insert.mp h
            have hv' : v = b ∨ v ∈ rest := by
              rcases Finset.mem_insert.mp hv with h | h; exact absurd h hva
              exact Finset.mem_insert.mp h
            exfalso
            rcases hu' with rfl | hur <;> rcases hv' with rfl | hvr
            · exact huv rfl
            · exact live_tight_no_lca_conflict k (insert z rest) hcons_tail tail ht_eq
                z (by simp) v (by simp [hvr]) (fun he => hzr (he ▸ hvr))
                p1 p2 q1 q2 (transfer_b p1 hu1) (transfer_r v hvr hva p2 hv2) hp12
                (transfer_b q1 hu3) (transfer_r v hvr hva q2 hv4) hq12
            · exact live_tight_no_lca_conflict k (insert z rest) hcons_tail tail ht_eq
                u (by simp [hur]) z (by simp) (fun he => hzr (he.symm ▸ hur))
                p1 p2 q1 q2 (transfer_r u hur hua p1 hu1) (transfer_b p2 hv2) hp12
                (transfer_r u hur hua q1 hu3) (transfer_b q2 hv4) hq12
            · exact live_tight_no_lca_conflict k (insert z rest) hcons_tail tail ht_eq
                u (by simp [hur]) v (by simp [hvr]) huv
                p1 p2 q1 q2 (transfer_r u hur hua p1 hu1) (transfer_r v hvr hva p2 hv2) hp12
                (transfer_r u hur hua q1 hu3) (transfer_r v hvr hva q2 hv4) hq12
      · by_cases hb_r : b ∈ rest
        · have hrc : rest.card = k := by
            have hs_eq : insert a (insert b rest) = insert a rest := by rw [Finset.insert_eq_of_mem hb_r]
            rw [hs_eq, Finset.card_insert_of_notMem ha_r] at hc; omega
          have ht_eq : (insert z rest).card = k + 1 := by rw [Finset.card_insert_of_notMem hzr, hrc]
          refine ⟨fun x => decide (x = b), fun u hu v hv ⟨huv, ⟨p1, p2, hu1, hv2, hp12⟩, ⟨q1, q2, hu3, hv4, hq12⟩⟩ => ?_⟩
          by_cases hub : u = b
          · subst hub; simp [Ne.symm huv]
          · by_cases hvb : v = b
            · subst hvb; simp [hub]
            · have transfer_a : ∀ p0, uniqSep (insert a (insert b rest)) a p0 → uniqSep (insert z rest) z p0 := by
                intro p0 hua
                have hno_r : ∀ w ∈ rest, ¬(w.testBit p0 = true ∧ w.testBit (P + p0) = false) := by
                  intro w hw; exact hua.2.2.2 w (by simp [hw]) (fun he => ha_r (he ▸ hw))
                obtain ⟨w, hw, hwt, hwf⟩ := sep_of_live tail hua.1
                rcases Finset.mem_insert.mp hw with rfl | hwr
                · refine ⟨hua.1, hwt, hwf, fun y hy hyz => hno_r y ((Finset.mem_insert.mp hy).resolve_left hyz)⟩
                · exact False.elim (hno_r w hwr ⟨hwt, hwf⟩)
              have transfer_r : ∀ x ∈ rest, x ≠ b → ∀ p0, uniqSep (insert a (insert b rest)) x p0 → uniqSep (insert z rest) x p0 := by
                intro x hxr hxb p0 hux
                have hxa : a ≠ x := fun he => ha_r (he ▸ hxr)
                refine ⟨hux.1, hux.2.1, hux.2.2.1, fun y hy hyx => ?_⟩
                rcases Finset.mem_insert.mp hy with rfl | hyr
                · intro hsep; rcases bopP_mon p0 a b y hz hsep with hma | hmb
                  · exact hux.2.2.2 a (by simp) hxa hma
                  · exact hux.2.2.2 b (by simp) (Ne.symm hxb) hmb
                · exact hux.2.2.2 y (by simp [hyr]) hyx
              have hu' : u = a ∨ u ∈ rest := by
                rcases Finset.mem_insert.mp hu with h | h; exact Or.inl h
                rcases Finset.mem_insert.mp h with h2 | h2; exact absurd h2 hub; exact Or.inr h2
              have hv' : v = a ∨ v ∈ rest := by
                rcases Finset.mem_insert.mp hv with h | h; exact Or.inl h
                rcases Finset.mem_insert.mp h with h2 | h2; exact absurd h2 hvb; exact Or.inr h2
              exfalso
              rcases hu' with rfl | hur <;> rcases hv' with rfl | hvr
              · exact huv rfl
              · exact live_tight_no_lca_conflict k (insert z rest) hcons_tail tail ht_eq
                  z (by simp) v (by simp [hvr]) (fun he => hzr (he ▸ hvr))
                  p1 p2 q1 q2 (transfer_a p1 hu1) (transfer_r v hvr hvb p2 hv2) hp12
                  (transfer_a q1 hu3) (transfer_r v hvr hvb q2 hv4) hq12
              · exact live_tight_no_lca_conflict k (insert z rest) hcons_tail tail ht_eq
                  u (by simp [hur]) z (by simp) (fun he => hzr (he.symm ▸ hur))
                  p1 p2 q1 q2 (transfer_r u hur hub p1 hu1) (transfer_a p2 hv2) hp12
                  (transfer_r u hur hub q1 hu3) (transfer_a q2 hv4) hq12
              · exact live_tight_no_lca_conflict k (insert z rest) hcons_tail tail ht_eq
                  u (by simp [hur]) v (by simp [hvr]) huv
                  p1 p2 q1 q2 (transfer_r u hur hub p1 hu1) (transfer_r v hvr hvb p2 hv2) hp12
                  (transfer_r u hur hub q1 hu3) (transfer_r v hvr hvb q2 hv4) hq12
        · have ha_nbr : a ∉ insert b rest := by simp [hab, ha_r]
          have hrc : rest.card = k - 1 := by
            rw [Finset.card_insert_of_notMem ha_nbr, Finset.card_insert_of_notMem hb_r] at hc; omega
          have hk_pos : 1 ≤ k := by
            rw [Finset.card_insert_of_notMem ha_nbr, Finset.card_insert_of_notMem hb_r] at hc; omega
          have ht_eq : (insert z rest).card = k := by rw [Finset.card_insert_of_notMem hzr, hrc]; omega
          obtain ⟨col', hcol'⟩ := ih (insert z rest) hcons_tail tail ht_eq
          have transfer_same : ∀ x, x ∈ insert a (insert b rest) → (x = a ∨ x = b) →
              ∀ p0, uniqSep (insert a (insert b rest)) x p0 → uniqSep (insert z rest) z p0 := by
            intro x _ hxab p0 hux
            have hno_r : ∀ w ∈ rest, ¬(w.testBit p0 = true ∧ w.testBit (P + p0) = false) := by
              intro w hw
              have hwx : w ≠ x := by rcases hxab with rfl | rfl <;> (intro he; subst he; first | exact ha_r hw | exact hb_r hw)
              exact hux.2.2.2 w (by simp [hw]) hwx
            obtain ⟨w, hw, hwt, hwf⟩ := sep_of_live tail hux.1
            rcases Finset.mem_insert.mp hw with rfl | hwr
            · refine ⟨hux.1, hwt, hwf, fun y hy hyz => hno_r y ((Finset.mem_insert.mp hy).resolve_left hyz)⟩
            · exact False.elim (hno_r w hwr ⟨hwt, hwf⟩)
          have transfer_rest : ∀ x ∈ rest, ∀ p0,
              uniqSep (insert a (insert b rest)) x p0 → uniqSep (insert z rest) x p0 := by
            intro x hxr p0 hux
            have hxa : a ≠ x := fun he => ha_r (he ▸ hxr)
            have hxb : b ≠ x := fun he => hb_r (he ▸ hxr)
            refine ⟨hux.1, hux.2.1, hux.2.2.1, fun y hy hyx => ?_⟩
            rcases Finset.mem_insert.mp hy with rfl | hyr
            · intro hsep; rcases bopP_mon p0 a b y hz hsep with hma | hmb
              · exact hux.2.2.2 a (by simp) hxa hma
              · exact hux.2.2.2 b (by simp) hxb hmb
            · exact hux.2.2.2 y (by simp [hyr]) hyx
          have case_ab : ∀ (x y : ℕ), x ∈ insert a (insert b rest) → y ∈ insert a (insert b rest) →
              ((x = a ∧ y = b) ∨ (x = b ∧ y = a)) →
              ∀ p1 p2 q1 q2,
                uniqSep (insert a (insert b rest)) x p1 → uniqSep (insert a (insert b rest)) y p2 → p1 / NF = p2 / NF →
                uniqSep (insert a (insert b rest)) x q1 → uniqSep (insert a (insert b rest)) y q2 → q1 % NF = q2 % NF → False := by
            intro x y hx hy hxy p1 p2 q1 q2 hx1 hy2 hp12 hx3 hy4 hq12
            have hxy_ne : x ≠ y := by rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hab; exact hab.symm
            have hcy : consistent y := hcons y hy
            rcases hz_form with hz_and | hz_or
            · have hy_q1f : y.testBit (P + q1) = false := by rw [hcy.2.2 q1 q2 hx3.1 hy4.1 hq12]; exact hy4.2.2.1
              have hy_q1t : y.testBit q1 = false := by
                cases hyt : y.testBit q1; rfl; exact False.elim (hx3.2.2.2 y hy hxy_ne.symm ⟨hyt, hy_q1f⟩)
              have hz_q1t : z.testBit q1 = false := by
                rw [hz_and, Nat.testBit_land]; rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [hy_q1t]
              have hzx := (transfer_same x hx (by rcases hxy with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp) q1 hx3).2.1
              rw [hz_q1t] at hzx; exact Bool.noConfusion hzx
            · have hy_p1t : y.testBit p1 = true := by rw [hcy.2.1 p1 p2 hx1.1 hy2.1 hp12]; exact hy2.2.1
              have hy_p1f : y.testBit (P + p1) = true := by
                cases hyf : y.testBit (P + p1); exact False.elim (hx1.2.2.2 y hy hxy_ne.symm ⟨hy_p1t, hyf⟩); rfl
              have hz_p1f : z.testBit (P + p1) = true := by
                rw [hz_or, Nat.testBit_lor]; rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [hy_p1f]
              have hzx := (transfer_same x hx (by rcases hxy with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp) p1 hx1).2.2.1
              rw [hz_p1f] at hzx; exact Bool.noConfusion hzx
          refine ⟨fun x => if x = a ∨ x = b then col' z else col' x,
            fun u hu v hv ⟨huv, ⟨p1, p2, hu1, hv2, hp12⟩, ⟨q1, q2, hu3, hv4, hq12⟩⟩ => ?_⟩
          rcases Finset.mem_insert.mp hu with rfl | hu'
          · rcases Finset.mem_insert.mp hv with rfl | hv'
            · exact absurd rfl huv
            · rcases Finset.mem_insert.mp hv' with rfl | hvr
              · exact False.elim (case_ab u v hu hv (Or.inl ⟨rfl, rfl⟩) p1 p2 q1 q2 hu1 hv2 hp12 hu3 hv4 hq12)
              · have hvn : ¬(v = u ∨ v = b) := by rintro (rfl | rfl); exact ha_r hvr; exact hb_r hvr
                simp only [true_or, ↓reduceIte, hvn]
                exact hcol' z (by simp) v (by simp [hvr])
                  ⟨fun he => hzr (he ▸ hvr), ⟨p1, p2, transfer_same u hu (Or.inl rfl) p1 hu1, transfer_rest v hvr p2 hv2, hp12⟩,
                    ⟨q1, q2, transfer_same u hu (Or.inl rfl) q1 hu3, transfer_rest v hvr q2 hv4, hq12⟩⟩
          · rcases Finset.mem_insert.mp hu' with rfl | hur
            · rcases Finset.mem_insert.mp hv with rfl | hv'
              · exact False.elim (case_ab u v hu hv (Or.inr ⟨rfl, rfl⟩) p1 p2 q1 q2 hu1 hv2 hp12 hu3 hv4 hq12)
              · rcases Finset.mem_insert.mp hv' with rfl | hvr
                · exact absurd rfl huv
                · have hvn : ¬(v = a ∨ v = u) := by rintro (rfl | rfl); exact ha_r hvr; exact hb_r hvr
                  simp only [or_true, ↓reduceIte, hvn]
                  exact hcol' z (by simp) v (by simp [hvr])
                    ⟨fun he => hzr (he ▸ hvr), ⟨p1, p2, transfer_same u hu (Or.inr rfl) p1 hu1, transfer_rest v hvr p2 hv2, hp12⟩,
                      ⟨q1, q2, transfer_same u hu (Or.inr rfl) q1 hu3, transfer_rest v hvr q2 hv4, hq12⟩⟩
            · have hun : ¬(u = a ∨ u = b) := by rintro (rfl | rfl); exact ha_r hur; exact hb_r hur
              rcases Finset.mem_insert.mp hv with rfl | hv'
              · simp only [hun, true_or, ↓reduceIte]
                exact hcol' u (by simp [hur]) z (by simp)
                  ⟨fun he => hzr (he.symm ▸ hur), ⟨p1, p2, transfer_rest u hur p1 hu1, transfer_same v hv (Or.inl rfl) p2 hv2, hp12⟩,
                    ⟨q1, q2, transfer_rest u hur q1 hu3, transfer_same v hv (Or.inl rfl) q2 hv4, hq12⟩⟩
              · rcases Finset.mem_insert.mp hv' with rfl | hvr
                · simp only [hun, or_true, ↓reduceIte]
                  exact hcol' u (by simp [hur]) z (by simp)
                    ⟨fun he => hzr (he.symm ▸ hur), ⟨p1, p2, transfer_rest u hur p1 hu1, transfer_same v hv (Or.inr rfl) p2 hv2, hp12⟩,
                      ⟨q1, q2, transfer_rest u hur q1 hu3, transfer_same v hv (Or.inr rfl) q2 hv4, hq12⟩⟩
                · have hvn : ¬(v = a ∨ v = b) := by rintro (rfl | rfl); exact ha_r hvr; exact hb_r hvr
                  simp only [hun, hvn, ↓reduceIte]
                  exact hcol' u (by simp [hur]) v (by simp [hvr])
                    ⟨huv, ⟨p1, p2, transfer_rest u hur p1 hu1, transfer_rest v hvr p2 hv2, hp12⟩,
                      ⟨q1, q2, transfer_rest u hur q1 hu3, transfer_rest v hvr q2 hv4, hq12⟩⟩

lemma fConflict_true_ex (u1 u2 : ℕ) (ms : List ℕ) (h : fConflict u1 u2 ms = true) :
    ∃ m ∈ ms, Nat.land u1 m ≠ 0 ∧ Nat.land u2 m ≠ 0 := by
  induction ms with
  | nil => simp [fConflict] at h
  | cons m rest ih =>
    change Bool.rec (motive := fun _ => Bool)
      (Bool.rec true (fConflict u1 u2 rest) (Nat.beq (Nat.land u2 m) 0))
      (fConflict u1 u2 rest) (Nat.beq (Nat.land u1 m) 0) = true at h
    rw [brec, brec] at h
    by_cases h1 : Nat.beq (Nat.land u1 m) 0 = true
    · simp only [h1, ↓reduceIte] at h
      obtain ⟨q, hq, hq1, hq2⟩ := ih h
      exact ⟨q, List.mem_cons_of_mem _ hq, hq1, hq2⟩
    · simp only [h1, Bool.false_eq_true, ↓reduceIte] at h
      by_cases h2 : Nat.beq (Nat.land u2 m) 0 = true
      · simp only [h2, ↓reduceIte] at h
        obtain ⟨q, hq, hq1, hq2⟩ := ih h
        exact ⟨q, List.mem_cons_of_mem _ hq, hq1, hq2⟩
      · exact ⟨m, by simp, fun he => h1 (Nat.beq_eq.mpr he), fun he => h2 (Nat.beq_eq.mpr he)⟩

lemma pairConflict_true_ex (ts1 u1 : ℕ) (rest : List (ℕ × ℕ)) (h : pairConflict ts1 u1 rest = true) :
    ∃ s ∈ rest, Nat.land ts1 s.1 ≠ 0 ∧ fConflict u1 s.2 F_M = true := by
  induction rest with
  | nil => simp [pairConflict] at h
  | cons p ps ih =>
    change Bool.rec (motive := fun _ => Bool)
      (Bool.rec (pairConflict ts1 u1 ps) true (fConflict u1 p.2 F_M))
      (pairConflict ts1 u1 ps) (Nat.beq (Nat.land ts1 p.1) 0) = true at h
    rw [brec, brec] at h
    by_cases h1 : Nat.beq (Nat.land ts1 p.1) 0 = true
    · simp only [h1, ↓reduceIte] at h
      obtain ⟨s, hs, hs1, hs2⟩ := ih h
      exact ⟨s, List.mem_cons_of_mem _ hs, hs1, hs2⟩
    · simp only [h1, Bool.false_eq_true, ↓reduceIte] at h
      by_cases h2 : fConflict u1 p.2 F_M = true
      · exact ⟨p, by simp, fun he => h1 (Nat.beq_eq.mpr he), h2⟩
      · simp only [h2, Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨s, hs, hs1, hs2⟩ := ih h
        exact ⟨s, List.mem_cons_of_mem _ hs, hs1, hs2⟩

lemma okBip_of_live {k : ℕ} {ws : List ℕ} (hnd : ws.Nodup) (hcons : ∀ x ∈ ws, consistent x)
    (h : live bopP M60 k ws.toFinset) (hc : ws.length = k) : okBip ws = true := by
  unfold okBip; rw [okBipGo_eq, frc_eq, brec, List.append_nil]
  set U := uniqPairsGo ws 0 0
  by_cases hU0 : Nat.beq U 0 = true
  · simp [hU0]
  · simp only [hU0, Bool.false_eq_true, ↓reduceIte]
    have hcard : ws.toFinset.card = k := by rw [List.toFinset_card_of_nodup hnd, hc]
    have hcons_fs : ∀ x ∈ ws.toFinset, consistent x := fun x hx => hcons x (List.mem_toFinset.mp hx)
    obtain ⟨col, hcol⟩ := live_slack1_lca_bipartite k ws.toFinset hcons_fs h hcard
    let sigAt (L : List ℕ) (b : Bool) (s : ℕ × ℕ) : Prop :=
      ∃ v ∈ ws, v ∉ L ∧ col v = b ∧
        (∀ ti, s.1.testBit ti = true → ∃ p, uniqSep ws.toFinset v p ∧ p / NF = ti) ∧
        (∀ q, s.2.testBit q = true → uniqSep ws.toFinset v q)
    let compOk (L : List ℕ) (comp : List (ℕ × ℕ) × List (ℕ × ℕ)) : Prop :=
      ∃ b : Bool, (∀ s ∈ comp.1, sigAt L b s) ∧ (∀ s ∈ comp.2, sigAt L (!b) s)
    suffices hgo : ∀ (L : List ℕ) (comps : List (List (ℕ × ℕ) × List (ℕ × ℕ))),
        L.Nodup → (∀ w ∈ L, w ∈ ws) →
        (∀ comp ∈ comps, compOk L comp) →
        buildBipN U (L.map nsep) comps = true by
      exact hgo ws.reverse [] (List.nodup_reverse.mpr hnd) (fun _ hx => List.mem_reverse.mp hx) (fun _ hc => by simp at hc)
    intro L; induction L with
    | nil => intro _ _ _ _; rfl
    | cons w rest ih =>
      intro comps hLnd hsub hcomps
      obtain ⟨hw_nr, hrest_nd⟩ := List.nodup_cons.mp hLnd
      have hw_ws : w ∈ ws := hsub w (by simp)
      have hsub_r : ∀ x ∈ rest, x ∈ ws := fun x hx => hsub x (List.mem_cons_of_mem _ hx)
      have sig_weak : ∀ b s, sigAt (w :: rest) b s → sigAt rest b s := by
        intro b s ⟨v, hv, hvL, hcv, h1, h2⟩
        exact ⟨v, hv, fun hm => hvL (List.mem_cons_of_mem _ hm), hcv, h1, h2⟩
      have comp_weak : ∀ comp, compOk (w :: rest) comp → compOk rest comp := by
        intro comp ⟨b, hA, hB⟩; exact ⟨b, fun s hs => sig_weak b s (hA s hs), fun s hs => sig_weak (!b) s (hB s hs)⟩
      rw [List.map_cons]
      change frc (Nat.land (nsep w) U) (fun u =>
        Bool.rec (motive := fun _ => Bool)
          (frc (maskGroups T_GROUPS u 0) (fun ts =>
            mergeBip ts u comps [(ts, u)] [] [] (buildBipN U (rest.map nsep))))
          (buildBipN U (rest.map nsep) comps)
          (Nat.beq u 0)) = true
      simp only [frc_eq, brec]
      by_cases hu0 : Nat.beq (Nat.land (nsep w) U) 0 = true
      · simp only [hu0, ↓reduceIte]
        exact ih comps hrest_nd hsub_r (fun comp hc => comp_weak comp (hcomps comp hc))
      · simp only [hu0, Bool.false_eq_true, ↓reduceIte]
        set u := Nat.land (nsep w) U
        set ts := maskGroups T_GROUPS u 0
        have hu_sep : ∀ q, u.testBit q = true → uniqSep ws.toFinset w q :=
          fun q hq => uniqSep_of_U hnd hw_ws hq
        have hts : ∀ ti, ts.testBit ti = true → ∃ p, uniqSep ws.toFinset w p ∧ p / NF = ti := by
          intro ti hti
          obtain ⟨p, hpu, hpk⟩ := maskGroups_sound (· / NF) u T_GROUPS 0 hT_GROUPS_spec (fun _ h0 => by simp at h0) ti hti
          exact ⟨p, hu_sep p hpu, hpk⟩
        have hhit_col : ∀ (b : Bool) (side : List (ℕ × ℕ)),
            (∀ s ∈ side, sigAt (w :: rest) b s) →
            pairConflict ts u side = true → b = !(col w) := by
          intro b side hside hpc
          obtain ⟨s, hs, hT0, hf⟩ := pairConflict_true_ex ts u side hpc
          obtain ⟨m, hm, hm1, hm2⟩ := fConflict_true_ex u s.2 F_M hf
          obtain ⟨v, hv_ws, hvL, hcv, hvT, hvU⟩ := hside s hs
          have hwv : w ≠ v := fun he => hvL (he ▸ by simp)
          set ti := Nat.log2 (Nat.land ts s.1)
          have htbT := Nat.testBit_log2 hT0
          rw [land_eq, Nat.testBit_land, Bool.and_eq_true] at htbT
          obtain ⟨p1, hp1, hp1k⟩ := hts ti htbT.1
          obtain ⟨p2, hp2, hp2k⟩ := hvT ti htbT.2
          obtain ⟨fi, hfm⟩ := hF_M_spec m hm
          set q1 := Nat.log2 (Nat.land u m)
          set q2 := Nat.log2 (Nat.land s.2 m)
          have htb1 := Nat.testBit_log2 hm1
          have htb2 := Nat.testBit_log2 hm2
          rw [land_eq, Nat.testBit_land, Bool.and_eq_true] at htb1 htb2
          have hne : col w ≠ col v := hcol w (List.mem_toFinset.mpr hw_ws) v (List.mem_toFinset.mpr hv_ws)
            ⟨hwv, ⟨p1, p2, hp1, hp2, hp1k.trans hp2k.symm⟩,
              ⟨q1, q2, hu_sep q1 htb1.1, hvU q2 htb2.1, (hfm q1 htb1.2).2.trans (hfm q2 htb2.2).2.symm⟩⟩
          rw [hcv] at hne; cases hcw : col w <;> cases b <;> simp [hcw] at hne ⊢
        have hmerge : ∀ (cs : List (List (ℕ × ℕ) × List (ℕ × ℕ)))
            (newA newB : List (ℕ × ℕ)) (unhit : List (List (ℕ × ℕ) × List (ℕ × ℕ))),
            (∀ comp ∈ cs, compOk (w :: rest) comp) →
            (∀ s ∈ newA, sigAt rest (col w) s) →
            (∀ s ∈ newB, sigAt rest (!(col w)) s) →
            (∀ comp ∈ unhit, compOk rest comp) →
            mergeBip ts u cs newA newB unhit (buildBipN U (rest.map nsep)) = true := by
          intro cs; induction cs with
          | nil =>
            intro newA newB unhit _ hA hB hU
            change buildBipN U (rest.map nsep) ((newA, newB) :: unhit) = true
            apply ih ((newA, newB) :: unhit) hrest_nd hsub_r
            intro comp hc
            rcases List.mem_cons.mp hc with rfl | hc'
            · exact ⟨col w, hA, hB⟩
            · exact hU comp hc'
          | cons comp cs' ihm =>
            intro newA newB unhit hcs hA hB hU
            have hcs' : ∀ c ∈ cs', compOk (w :: rest) c := fun c hc => hcs c (List.mem_cons_of_mem _ hc)
            obtain ⟨b, hcA, hcB⟩ := hcs comp (by simp)
            change Bool.rec (motive := fun _ => Bool)
              (Bool.rec
                (mergeBip ts u cs' newA newB (comp :: unhit) (buildBipN U (rest.map nsep)))
                (mergeBip ts u cs' (comp.1 ++ newA) (comp.2 ++ newB) unhit (buildBipN U (rest.map nsep)))
                (pairConflict ts u comp.2))
              (Bool.rec
                (mergeBip ts u cs' (comp.2 ++ newA) (comp.1 ++ newB) unhit (buildBipN U (rest.map nsep)))
                false
                (pairConflict ts u comp.2))
              (pairConflict ts u comp.1) = true
            rw [brec]
            cases h1 : pairConflict ts u comp.1
            · simp only [Bool.false_eq_true, ↓reduceIte]; rw [brec]
              cases h2 : pairConflict ts u comp.2
              · simp only [Bool.false_eq_true, ↓reduceIte]
                apply ihm newA newB (comp :: unhit) hcs' hA hB
                intro c hc; rcases List.mem_cons.mp hc with rfl | hc'
                · exact comp_weak c ⟨b, hcA, hcB⟩
                · exact hU c hc'
              · simp only [↓reduceIte]
                have hb2 : (!b) = !(col w) := hhit_col (!b) comp.2 hcB h2
                have hb : b = col w := by revert hb2; cases b <;> cases col w <;> simp
                apply ihm (comp.1 ++ newA) (comp.2 ++ newB) unhit hcs'
                · intro s hs; rcases List.mem_append.mp hs with h | h
                  · exact sig_weak (col w) s (hb ▸ hcA s h)
                  · exact hA s h
                · intro s hs; rcases List.mem_append.mp hs with h | h
                  · exact sig_weak (!(col w)) s (hb2 ▸ hcB s h)
                  · exact hB s h
                · exact hU
            · simp only [↓reduceIte]; rw [brec]
              have hb1 : b = !(col w) := hhit_col b comp.1 hcA h1
              cases h2 : pairConflict ts u comp.2
              · simp only [Bool.false_eq_true, ↓reduceIte]
                have hb2 : (!b) = col w := by rw [hb1, Bool.not_not]
                apply ihm (comp.2 ++ newA) (comp.1 ++ newB) unhit hcs'
                · intro s hs; rcases List.mem_append.mp hs with h | h
                  · exact sig_weak (col w) s (hb2 ▸ hcB s h)
                  · exact hA s h
                · intro s hs; rcases List.mem_append.mp hs with h | h
                  · exact sig_weak (!(col w)) s (hb1 ▸ hcA s h)
                  · exact hB s h
                · exact hU
              · have hb2 : (!b) = !(col w) := hhit_col (!b) comp.2 hcB h2
                rw [hb1, Bool.not_not] at hb2
                cases hcw : col w <;> simp [hcw] at hb2
        exact hmerge comps [(ts, u)] [] [] hcomps
          (fun s hs => by rcases List.mem_singleton.mp hs with rfl; exact ⟨w, hw_ws, hw_nr, rfl, hts, hu_sep⟩)
          (fun _ hs => by simp at hs)
          (fun _ hc => by simp at hc)

lemma reach1_complete {ws : List ℕ} (hn : ws.Nodup)
    (h : live bopP M60 1 ws.toFinset) : reach1 ws = true := by
  rcases h with h0 | ⟨a, _, b, _, hab, z, hz, hout, rest, hs, tail⟩
  · have := singleton_list hn h0; subst this; simp [reach1]
  · change insert z rest = {M60} at tail
    have hzr : z ∉ rest := fun hm => hout (by rw [hs]; simp [hm])
    have hr0 : rest = ∅ := by
      have hc := congrArg Finset.card tail
      rw [Finset.card_insert_of_notMem hzr, Finset.card_singleton] at hc
      exact Finset.card_eq_zero.mp (by omega)
    subst hr0
    have hzg : z = M60 := Finset.singleton_injective (by simpa using tail)
    subst hzg
    have hs' : ws.toFinset = {a, b} := by simpa using hs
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

lemma nat_and_or_abs (a b : ℕ) : (a &&& b) ||| a = a ∧ (a ||| b) &&& a = a ∧ (a &&& b) &&& a = a &&& b ∧ (a ||| b) ||| a = a ||| b := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_land, Nat.testBit_lor]; cases a.testBit i <;> cases b.testBit i <;> rfl)

lemma reach2_pair {a b : ℕ} (hab : a ≠ b) (h : live bopP M60 2 {a, b}) :
    a = M60 ∨ b = M60 ∨ a &&& b = M60 ∨ a ||| b = M60 := by
  rcases h with h1 | ⟨x, hx, y, hy, hxy, z, hz, hout, rest, hs, tail⟩
  · have hr := reach1_complete (ws := [a, b]) (by simp [hab]) (by simpa using h1)
    simp only [reach1, orB_eq, Bool.or_eq_true, Nat.beq_eq, land_eq, lor_eq] at hr
    rcases hr with h | h; exact Or.inr (Or.inr (Or.inl h)); exact Or.inr (Or.inr (Or.inr h))
  · have hzr : z ∉ rest := fun hm => hout (by rw [hs]; simp [hm])
    have hxy_ab : (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
        first | exact absurd rfl hxy | exact Or.inl ⟨rfl, rfl⟩ | exact Or.inr ⟨rfl, rfl⟩
    have hz_op : z = a &&& b ∨ z = a ||| b := by
      simp only [bopP, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hxy_ab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hz.1
      · rcases hz.1 with he | he
        · left; rw [he, Nat.and_comm]
        · right; rw [he, Nat.or_comm]
    have hrest_sub : rest ⊆ {a, b} := fun u hu => hs.symm ▸ by simp [hu]
    have htcard : rest.card + 1 ≤ 2 := by have := live_card tail; rwa [Finset.card_insert_of_notMem hzr] at this
    by_cases ha_r : a ∈ rest
    · have hb_nr : b ∉ rest := by
        intro hb_r; have hsub : ({a, b} : Finset ℕ) ⊆ rest := fun u hu => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu; rcases hu with rfl | rfl <;> assumption
        have hc := Finset.card_le_card hsub; rw [Finset.card_pair hab] at hc; omega
      have hr_eq : rest = {a} := by
        ext u; constructor
        · intro hu; rcases Finset.mem_insert.mp (hrest_sub hu) with rfl | hu'
          · simp
          · exact False.elim (hb_nr ((Finset.mem_singleton.mp hu') ▸ hu))
        · intro hu; exact (Finset.mem_singleton.mp hu) ▸ ha_r
      subst hr_eq
      have hza : z ≠ a := fun he => hout (by simp [he])
      have hr := reach1_complete (ws := [z, a]) (by simp [hza]) (by simpa using tail)
      simp only [reach1, orB_eq, Bool.or_eq_true, Nat.beq_eq, land_eq, lor_eq] at hr
      have habs := nat_and_or_abs a b
      rcases hz_op with rfl | rfl <;> rcases hr with h | h
      · exact Or.inr (Or.inr (Or.inl (habs.2.2.1 ▸ h)))
      · exact Or.inl (habs.1 ▸ h)
      · exact Or.inl (habs.2.1 ▸ h)
      · exact Or.inr (Or.inr (Or.inr (habs.2.2.2 ▸ h)))
    · by_cases hb_r : b ∈ rest
      · have hr_eq : rest = {b} := by
          ext u; constructor
          · intro hu; rcases Finset.mem_insert.mp (hrest_sub hu) with rfl | hu'
            · exact False.elim (ha_r hu)
            · exact hu'
          · intro hu; exact (Finset.mem_singleton.mp hu) ▸ hb_r
        subst hr_eq
        have hzb : z ≠ b := fun he => hout (by simp [he])
        have hr := reach1_complete (ws := [z, b]) (by simp [hzb]) (by simpa using tail)
        simp only [reach1, orB_eq, Bool.or_eq_true, Nat.beq_eq, land_eq, lor_eq] at hr
        have habs := nat_and_or_abs b a
        rcases hz_op with rfl | rfl <;> rcases hr with h | h
        · rw [Nat.and_comm a b] at h; exact Or.inr (Or.inr (Or.inl (by rw [Nat.and_comm]; exact habs.2.2.1 ▸ h)))
        · rw [Nat.and_comm a b] at h; exact Or.inr (Or.inl (habs.1 ▸ h))
        · rw [Nat.or_comm a b] at h; exact Or.inr (Or.inl (habs.2.1 ▸ h))
        · rw [Nat.or_comm a b] at h; exact Or.inr (Or.inr (Or.inr (by rw [Nat.or_comm]; exact habs.2.2.2 ▸ h)))
      · have hr_eq : rest = ∅ := by
          ext u; simp only [Finset.notMem_empty, iff_false]; intro hu
          rcases Finset.mem_insert.mp (hrest_sub hu) with rfl | hu'
          · exact ha_r hu
          · exact hb_r ((Finset.mem_singleton.mp hu') ▸ hu)
        subst hr_eq
        have hr := reach1_complete (ws := [z]) (by simp) (by simpa using tail)
        simp only [reach1, Nat.beq_eq] at hr
        rcases hz_op with rfl | rfl
        · exact Or.inr (Or.inr (Or.inl hr))
        · exact Or.inr (Or.inr (Or.inr hr))

lemma reach2_complete {ws : List ℕ} (hn : ws.Nodup)
    (h : live bopP M60 2 ws.toFinset) : reach2 ws = true := by
  have hlen : ws.length ≤ 3 := by
    have := live_card h; rwa [List.toFinset_card_of_nodup hn] at this
  match ws with
  | [] =>
    have := live_separates (fun _ => True) trivial (fun _ _ _ _ _ => Or.inl trivial) h
    simp at this
  | [a] =>
    have h1 : live bopP M60 1 {a} := by
      rcases h with skip | ⟨x, hx, y, hy, hxy, _⟩
      · exact skip
      · simp at hx hy; exact False.elim (hxy (hx.trans hy.symm))
    have h0 : {a} = ({M60} : Finset ℕ) := by
      rcases h1 with h0 | ⟨x, hx, y, hy, hxy, _⟩
      · exact h0
      · simp at hx hy; exact False.elim (hxy (hx.trans hy.symm))
    have ha := Finset.singleton_injective h0; subst ha; simp [reach2]
  | [a, b] =>
    have hab : a ≠ b := by simpa using (List.nodup_cons.mp hn).1
    rcases reach2_pair hab (by simpa using h) with h1 | h1 | h1 | h1 <;>
      simp [reach2, orB_eq, h1]
  | [a, b, c] =>
    have hnd1 := List.nodup_cons.mp hn
    have hnd2 := List.nodup_cons.mp hnd1.2
    rcases h with skip | ⟨x, hx, y, hy, hxy, z, hz, hout, rest, hs, tail⟩
    · have := live_card skip
      rw [List.toFinset_card_of_nodup hn] at this; simp at this
    · have hzr : z ∉ rest := fun hm => hout (by rw [hs]; simp [hm])
      have hcard3 : (insert x (insert y rest)).card = 3 := by
        rw [← hs, List.toFinset_card_of_nodup hn]; rfl
      have htcard : rest.card + 1 ≤ 2 := by have := live_card tail; rwa [Finset.card_insert_of_notMem hzr] at this
      have hrc : rest.card = 1 := by
        have h1 := Finset.card_insert_le x (insert y rest)
        have h2 := Finset.card_insert_le y rest
        omega
      obtain ⟨u, hu_eq⟩ := Finset.card_eq_one.mp hrc
      subst hu_eq
      have hzu : z ≠ u := fun he => hzr (by simp [he])
      have hr := reach1_complete (ws := [z, u]) (by simp [hzu]) (by simpa using tail)
      simp only [reach1, orB_eq, Bool.or_eq_true, Nat.beq_eq, land_eq, lor_eq] at hr
      simp only [bopP, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
      have hxu : x ≠ u := by
        intro he; subst he
        have heq : insert x (insert y ({x} : Finset ℕ)) = insert y {x} := by ext q; simp [or_comm]
        have h1 : (insert x (insert y ({x} : Finset ℕ))).card ≤ 2 := by
          rw [heq]; have := Finset.card_insert_le y ({x} : Finset ℕ); simp at this; omega
        omega
      have hyu : y ≠ u := by
        intro he; subst he
        have heq : insert x (insert y ({y} : Finset ℕ)) = insert x {y} := by ext q; simp
        have h1 : (insert x (insert y ({y} : Finset ℕ))).card ≤ 2 := by
          rw [heq]; have := Finset.card_insert_le x ({y} : Finset ℕ); simp at this; omega
        omega
      have hperm : ∀ q, q ∈ ({x, y, u} : Finset ℕ) ↔ q = a ∨ q = b ∨ q = c := by
        intro q; have := congrArg (q ∈ ·) hs; simpa [or_assoc] using this.symm
      have hxa : x = a ∨ x = b ∨ x = c := (hperm x).mp (by simp)
      have hya : y = a ∨ y = b ∨ y = c := (hperm y).mp (by simp)
      have hua : u = a ∨ u = b ∨ u = c := (hperm u).mp (by simp)
      have h3ok : ∀ p q r : ℕ, (p &&& q) &&& r = M60 ∨ (p &&& q) ||| r = M60 ∨ (p ||| q) &&& r = M60 ∨ (p ||| q) ||| r = M60 →
          (p = a ∧ q = b ∧ r = c ∨ p = a ∧ q = c ∧ r = b ∨ p = b ∧ q = a ∧ r = c ∨
           p = b ∧ q = c ∧ r = a ∨ p = c ∧ q = a ∧ r = b ∨ p = c ∧ q = b ∧ r = a) →
          (a &&& b) &&& c = M60 ∨ (a ||| b) ||| c = M60 ∨ (a &&& b) ||| c = M60 ∨ (a ||| b) &&& c = M60 ∨
          (a &&& c) ||| b = M60 ∨ (a ||| c) &&& b = M60 ∨ (b &&& c) ||| a = M60 ∨ (b ||| c) &&& a = M60 := by
        intro p q r hor hpqr
        rcases hpqr with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
          rcases hor with h | h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
        · exact Or.inr (Or.inl h)
        · exact Or.inl (by refine Eq.trans ?_ h; apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_land]; cases p.testBit i <;> cases q.testBit i <;> cases r.testBit i <;> rfl)
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
        · exact Or.inr (Or.inl (by refine Eq.trans ?_ h; apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_lor]; cases p.testBit i <;> cases q.testBit i <;> cases r.testBit i <;> rfl))
        · exact Or.inl (by refine Eq.trans ?_ h; apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_land]; cases p.testBit i <;> cases q.testBit i <;> cases r.testBit i <;> rfl)
        · exact Or.inr (Or.inr (Or.inl (by rwa [Nat.and_comm] at h)))
        · exact Or.inr (Or.inr (Or.inr (Or.inl (by rwa [Nat.or_comm] at h))))
        · exact Or.inr (Or.inl (by refine Eq.trans ?_ h; apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_lor]; cases p.testBit i <;> cases q.testBit i <;> cases r.testBit i <;> rfl))
        · exact Or.inl (by refine Eq.trans ?_ h; apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_land]; cases p.testBit i <;> cases q.testBit i <;> cases r.testBit i <;> rfl)
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))
        · exact Or.inr (Or.inl (by refine Eq.trans ?_ h; apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_lor]; cases p.testBit i <;> cases q.testBit i <;> cases r.testBit i <;> rfl))
        · exact Or.inl (by refine Eq.trans ?_ h; apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_land]; cases p.testBit i <;> cases q.testBit i <;> cases r.testBit i <;> rfl)
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by rwa [Nat.and_comm] at h)))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by rwa [Nat.or_comm] at h))))))
        · exact Or.inr (Or.inl (by refine Eq.trans ?_ h; apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_lor]; cases p.testBit i <;> cases q.testBit i <;> cases r.testBit i <;> rfl))
        · exact Or.inl (by refine Eq.trans ?_ h; apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_land]; cases p.testBit i <;> cases q.testBit i <;> cases r.testBit i <;> rfl)
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by rwa [Nat.and_comm] at h)))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by rwa [Nat.or_comm] at h)))))))
        · exact Or.inr (Or.inl (by refine Eq.trans ?_ h; apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_lor]; cases p.testBit i <;> cases q.testBit i <;> cases r.testBit i <;> rfl))
      simp only [reach2, orB_eq, Bool.or_eq_true, Nat.beq_eq, land_eq, lor_eq]
      apply h3ok x y u
      · rcases hz.1 with rfl | rfl <;> rcases hr with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr h))
      · rcases hxa with rfl | rfl | rfl <;> rcases hya with rfl | rfl | rfl <;> rcases hua with rfl | rfl | rfl <;>
          first | exact absurd rfl hxy | exact absurd rfl hxu | exact absurd rfl hyu | simp
  | _ :: _ :: _ :: _ :: _ => simp [List.length_cons] at hlen; omega

lemma ncuts_rOf (pre mid post : List ℕ) :
    Nat.lor (Nat.lor (ncuts pre) (ncuts mid)) (ncuts post) = ncuts (rOf pre mid post) := by
  unfold rOf
  rw [ncuts_append, ncuts_append, ncuts_reverse, ncuts_reverse]
  simp only [lor_eq, Nat.or_assoc]

lemma mem_innerKids_app {maxNext sz a b : ℕ} {tight : Bool} {ws pre : List ℕ} :
    ∀ (l1 acc post c : List ℕ),
      (let r := rOf pre (l1.reverse ++ acc) post
       let base := ncuts r
       if tight then c ∈ kidsBOneT (Nat.ble 4 maxNext) ws base r (Nat.land a b) ∨ c ∈ kidsBOneT (Nat.ble 4 maxNext) ws base r (Nat.lor a b)
       else c ∈ kidsBOne maxNext sz ws a b (nsep a) (nsep b) base r (Nat.land a b) ∨ c ∈ kidsBOne maxNext sz ws a b (nsep a) (nsep b) base r (Nat.lor a b)) →
      c ∈ innerKids maxNext sz tight ws a (nsep a) pre (ncuts pre) (l1 ++ (b :: post)) acc (ncuts acc) := by
  intro l1; induction l1 with
  | nil =>
    intro acc post c hc
    simp only [List.nil_append, innerKids, List.mem_append, List.reverse_nil] at hc ⊢
    left
    have hbase : Nat.lor (Nat.lor (ncuts pre) (ncuts acc)) (ncuts post) = ncuts (rOf pre acc post) := ncuts_rOf pre acc post
    rw [hbase]; cases tight <;> simp_all
  | cons y ys ih =>
    intro acc post c hc
    simp only [List.cons_append, innerKids, List.mem_append]; right
    have hmc : Nat.lor (ncuts acc) (nsep y) = ncuts (y :: acc) := by
      change Nat.lor (ncuts acc) (nsep y) = Nat.lor (nsep y) (ncuts acc)
      simp only [lor_eq, Nat.or_comm]
    rw [hmc]
    apply ih (y :: acc) post c
    simpa [List.reverse_cons, List.append_assoc] using hc

lemma mem_outerKids_app {maxNext sz a b : ℕ} {tight : Bool} {ws : List ℕ} :
    ∀ (l0 acc l1 post c : List ℕ),
      (let r := rOf (l0.reverse ++ acc) l1.reverse post
       let base := ncuts r
       if tight then c ∈ kidsBOneT (Nat.ble 4 maxNext) ws base r (Nat.land a b) ∨ c ∈ kidsBOneT (Nat.ble 4 maxNext) ws base r (Nat.lor a b)
       else c ∈ kidsBOne maxNext sz ws a b (nsep a) (nsep b) base r (Nat.land a b) ∨ c ∈ kidsBOne maxNext sz ws a b (nsep a) (nsep b) base r (Nat.lor a b)) →
      c ∈ outerKids maxNext sz tight ws (l0 ++ (a :: (l1 ++ (b :: post)))) acc (ncuts acc) := by
  intro l0; induction l0 with
  | nil =>
    intro acc l1 post c hc
    simp only [List.nil_append, outerKids, List.mem_append, List.reverse_nil] at hc ⊢
    left
    exact mem_innerKids_app l1 [] post c (by simpa using hc)
  | cons y ys ih =>
    intro acc l1 post c hc
    simp only [List.cons_append, outerKids, List.mem_append]; right
    have hpc : Nat.lor (ncuts acc) (nsep y) = ncuts (y :: acc) := by
      change Nat.lor (ncuts acc) (nsep y) = Nat.lor (nsep y) (ncuts acc)
      simp only [lor_eq, Nat.or_comm]
    rw [hpc]
    apply ih (y :: acc) l1 post c
    simpa [List.reverse_cons, List.append_assoc] using hc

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

lemma isFresh_of_bop {w : ℕ} {ws : List ℕ} (hlo : w % P60 ≠ 0) (hhi : w >>> P ≠ M60) (hn : w ∉ ws) :
    isFresh w ws = true := by
  unfold isFresh; simp only [brec]
  have h1 : Nat.beq (Nat.mod w P60) 0 = false := by
    cases h : Nat.beq (Nat.mod w P60) 0; rfl; exact False.elim (hlo (Nat.beq_eq.mp h))
  have h2 : Nat.beq (Nat.shiftRight w P) M60 = false := by
    cases h : Nat.beq (Nat.shiftRight w P) M60; rfl; exact False.elim (hhi (Nat.beq_eq.mp h))
  have h3 : memN w ws = false := by
    rw [memN_eq]; cases h : ws.contains w; rfl; exact False.elim (hn (List.contains_iff_mem.mp h))
  simp only [h1, h2, h3, Bool.false_eq_true, ↓reduceIte]

lemma mem_keepL {k : ℕ} {chkL : Bool} {raw c : List ℕ}
    (hperm : c.Perm raw) (hnd : c.Nodup) (hcons : ∀ x ∈ c, consistent x) (hlive : live bopP M60 k c.toFinset)
    (htight : chkL = true → c.length = k + 1) :
    c ∈ keepL chkL raw c := by
  unfold keepL
  cases hchk : chkL
  · simp
  · have hnd_r : raw.Nodup := hperm.nodup_iff.mp hnd
    have hcons_r : ∀ x ∈ raw, consistent x := fun x hx => hcons x (hperm.mem_iff.mpr hx)
    have hfs_r : raw.toFinset = c.toFinset := by ext x; simp [hperm.mem_iff]
    have hlen_r : raw.length = k + 1 := by rw [← hperm.length_eq]; exact htight hchk
    simp only [↓reduceIte, okLca_of_live hnd_r hcons_r (hfs_r.symm ▸ hlive) hlen_r, List.mem_singleton]

lemma mem_keepS {k csz : ℕ} {raw c : List ℕ}
    (hperm : c.Perm raw) (hnd : c.Nodup) (hcons : ∀ x ∈ c, consistent x) (hlive : live bopP M60 k c.toFinset)
    (hlen : c.length = csz) :
    c ∈ keepS (k + 1) csz raw c := by
  unfold keepS
  have hnd_r : raw.Nodup := hperm.nodup_iff.mp hnd
  have hcons_r : ∀ x ∈ raw, consistent x := fun x hx => hcons x (hperm.mem_iff.mpr hx)
  have hfs_r : raw.toFinset = c.toFinset := by ext x; simp [hperm.mem_iff]
  have hlen_r : raw.length = csz := by rw [← hperm.length_eq, hlen]
  by_cases h4 : Nat.ble 4 (k + 1) = true
  · simp only [h4, ↓reduceIte]
    by_cases h0 : Nat.beq csz (k + 1) = true
    · have hcsz : csz = k + 1 := Nat.beq_eq.mp h0
      simp only [h0, ↓reduceIte, okLca_of_live hnd_r hcons_r (hfs_r.symm ▸ hlive) (hlen_r.trans hcsz), List.mem_singleton]
    · simp only [h0, Bool.false_eq_true, ↓reduceIte]
      by_cases h1 : Nat.beq (Nat.succ csz) (k + 1) = true
      · have hcsz : csz = k := Nat.succ.inj (Nat.beq_eq.mp h1)
        simp only [h1, ↓reduceIte, okBip_of_live hnd_r hcons_r (hfs_r.symm ▸ hlive) (hlen_r.trans hcsz), List.mem_singleton]
      · simp [h1]
  · simp [h4]

lemma step_kidsL {k : ℕ} {ws : List ℕ} (hn : ws.Nodup) (hcons : ∀ x ∈ ws, consistent x)
    (h : live bopP M60 (k + 1) ws.toFinset) (hng : ws ≠ [M60]) :
    ∃ c ∈ kidsL k ws, c.Nodup ∧ (∀ x ∈ c, consistent x) ∧ live bopP M60 k c.toFinset := by
  rcases first_live h with h0 | ⟨a, ha, b, hb, hab, z, hz, hout, rest, hs, tail⟩
  · exact False.elim (hng (singleton_list hn h0))
  · have ha_ws : a ∈ ws := List.mem_toFinset.mp ha
    have hb_ws : b ∈ ws := List.mem_toFinset.mp hb
    obtain ⟨l0, l1, post, hsplit⟩ := split_two ha_ws hb_ws hab
    have hcore : ∀ (a b : ℕ), a ∈ ws.toFinset → b ∈ ws.toFinset → a ≠ b → z ∈ bopP a b →
        ws.toFinset = insert a (insert b rest) → ws = l0 ++ (a :: (l1 ++ (b :: post))) →
        ∃ c ∈ kidsL k ws, c.Nodup ∧ (∀ x ∈ c, consistent x) ∧ live bopP M60 k c.toFinset := by
      intro a b ha hb hab hz hs hsp
      have hca : consistent a := hcons a (by rw [hsp]; simp)
      have hcb : consistent b := hcons b (by rw [hsp]; simp)
      have hz_op : (z = Nat.land a b ∨ z = Nat.lor a b) ∧ z % P60 ≠ 0 ∧ z >>> P ≠ M60 := by
        simp only [bopP, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
        exact ⟨hz.1, hz.2.1, hz.2.2⟩
      have hcons_z : consistent z := by
        rcases hz_op.1 with rfl | rfl
        · exact consistent_and hca hcb
        · exact consistent_or hca hcb
      have hzf : isFresh z ws = true :=
        isFresh_of_bop hz_op.2.1 hz_op.2.2 (fun hm => hout (List.mem_toFinset.mpr hm))
      let r := rOf l0.reverse l1.reverse post
      have hr_eq : r = l0 ++ (l1 ++ post) := by simp [r, rOf]
      have hperm_ws : ws.Perm (a :: b :: r) := by
        rw [hsp, hr_eq]
        have h1 : (l0 ++ a :: (l1 ++ b :: post)).Perm (a :: (l0 ++ (l1 ++ b :: post))) := List.perm_middle
        have h2 : (l0 ++ (l1 ++ b :: post)).Perm (b :: (l0 ++ (l1 ++ post))) := by
          simpa [List.append_assoc] using (List.perm_middle (l₁ := l0 ++ l1) (a := b) (l₂ := post))
        exact h1.trans (h2.cons a)
      have hnd_ab : (a :: b :: r).Nodup := hperm_ws.nodup_iff.mp hn
      have hnd1 := List.nodup_cons.mp hnd_ab
      have hnd2 := List.nodup_cons.mp hnd1.2
      have hab' : a ≠ b := fun he => hnd1.1 (by simp [he])
      have ha_nr : a ∉ r := fun hm => hnd1.1 (by simp [hm])
      have hb_nr : b ∉ r := hnd2.1
      have hnd_r : r.Nodup := hnd2.2
      have hcons_r : ∀ x ∈ r, consistent x := fun x hx =>
        hcons x (hperm_ws.mem_iff.mpr (by simp [hx]))
      have hlen_ws : ws.length = r.length + 2 := by simpa using hperm_ws.length_eq
      have hz_nr : z ∉ r := fun hm => hout (List.mem_toFinset.mpr (hperm_ws.mem_iff.mpr (by simp [hm])))
      have hz_na : z ≠ a := fun he => hout (he ▸ ha)
      have hz_nb : z ≠ b := fun he => hout (he ▸ hb)
      have hrest_sub : ∀ x, x ∈ rest → x = a ∨ x = b ∨ x ∈ r := by
        intro x hx
        have h1 : x ∈ ws := List.mem_toFinset.mp (hs.symm ▸ by simp [hx])
        simpa using hperm_ws.mem_iff.mp h1
      have hrest_has_r : ∀ x ∈ r, x ∈ rest := by
        intro x hx
        have h1 : x ∈ insert a (insert b rest) := hs ▸ List.mem_toFinset.mpr (hperm_ws.mem_iff.mpr (by simp [hx]))
        rcases Finset.mem_insert.mp h1 with rfl | h2
        · exact False.elim (ha_nr hx)
        · rcases Finset.mem_insert.mp h2 with rfl | h3
          · exact False.elim (hb_nr hx)
          · exact h3
      have hcard_tail : (insert z rest).card ≤ k + 1 := live_card tail
      have emit_c : ∀ (c : List ℕ), c.Nodup → (∀ x ∈ c, consistent x) → c.toFinset = insert z rest →
          (if Nat.beq ws.length (k + 2) then c ∈ kidsBOneT (Nat.ble 4 (k + 1)) ws (ncuts r) r z
           else c ∈ kidsBOne (k + 1) ws.length ws a b (nsep a) (nsep b) (ncuts r) r z) →
          ∃ c' ∈ kidsL k ws, c'.Nodup ∧ (∀ x ∈ c', consistent x) ∧ live bopP M60 k c'.toFinset := by
        intro c hc_nd hc_cons hc_fs hc_in
        refine ⟨c, ?_, hc_nd, hc_cons, hc_fs.symm ▸ tail⟩
        unfold kidsL; rw [len_eq]
        have hmem := mem_outerKids_app (maxNext := k + 1) (sz := ws.length) (a := a) (b := b)
          (tight := Nat.beq ws.length (k + 2)) (ws := ws) l0 [] l1 post c
        rw [← hsp] at hmem
        apply hmem
        simp only [List.append_nil]
        change (if Nat.beq ws.length (k + 2) = true then
            c ∈ kidsBOneT (Nat.ble 4 (k + 1)) ws (ncuts r) r (Nat.land a b) ∨ c ∈ kidsBOneT (Nat.ble 4 (k + 1)) ws (ncuts r) r (Nat.lor a b)
          else
            c ∈ kidsBOne (k + 1) ws.length ws a b (nsep a) (nsep b) (ncuts r) r (Nat.land a b) ∨ c ∈ kidsBOne (k + 1) ws.length ws a b (nsep a) (nsep b) (ncuts r) r (Nat.lor a b))
        cases htg : Nat.beq ws.length (k + 2)
        · simp only [htg, Bool.false_eq_true, ↓reduceIte] at hc_in ⊢
          rcases hz_op.1 with h1 | h2
          · left; exact h1 ▸ hc_in
          · right; exact h2 ▸ hc_in
        · simp only [htg, ↓reduceIte] at hc_in ⊢
          rcases hz_op.1 with h1 | h2
          · left; exact h1 ▸ hc_in
          · right; exact h2 ▸ hc_in
      by_cases ha_in : a ∈ rest <;> by_cases hb_in : b ∈ rest
      · set c := ins z (ins a (ins b r))
        have hc_nd : c.Nodup :=
          ins_nodup (by simp only [mem_ins, not_or]; exact ⟨hz_na, hz_nb, hz_nr⟩)
            (ins_nodup (by simp only [mem_ins, not_or]; exact ⟨hab', ha_nr⟩) (ins_nodup hb_nr hnd_r))
        have hc_cons : ∀ x ∈ c, consistent x := by
          intro x hx; simp only [c, mem_ins] at hx
          rcases hx with rfl | rfl | rfl | hxr
          · exact hcons_z
          · exact hca
          · exact hcb
          · exact hcons_r x hxr
        have hc_fs : c.toFinset = insert z rest := by
          ext x; simp only [c, ins_toFinset, Finset.mem_insert, List.mem_toFinset]
          constructor
          · rintro (rfl | rfl | rfl | hx)
            · exact Or.inl rfl
            · exact Or.inr ha_in
            · exact Or.inr hb_in
            · exact Or.inr (hrest_has_r x hx)
          · rintro (rfl | hx)
            · exact Or.inl rfl
            · rcases hrest_sub x hx with rfl | rfl | hxr
              · exact Or.inr (Or.inl rfl)
              · exact Or.inr (Or.inr (Or.inl rfl))
              · exact Or.inr (Or.inr (Or.inr hxr))
        have hc_len : c.length = ws.length + 1 := by simp [c, ins_length, hlen_ws]
        have hle : ws.length + 1 ≤ k + 1 := by rw [← hc_len, ← List.toFinset_card_of_nodup hc_nd, hc_fs]; exact hcard_tail
        apply emit_c c hc_nd hc_cons hc_fs
        have hnt : Nat.beq ws.length (k + 2) = false := by cases h : Nat.beq ws.length (k + 2); rfl; have := Nat.beq_eq.mp h; omega
        simp only [hnt, Bool.false_eq_true, ↓reduceIte, kidsBOne, hzf]
        apply List.mem_append_right
        have hble : Nat.ble (Nat.succ ws.length) (k + 1) = true := Nat.ble_eq.mpr hle
        simp only [hble, ↓reduceIte]
        have hperm_c : c.Perm (z :: a :: b :: r) :=
          (ins_perm z _).trans (((ins_perm a _).trans ((ins_perm b r).cons a)).cons z)
        exact mem_keepS hperm_c hc_nd hc_cons (hc_fs.symm ▸ tail) hc_len
      · set c := ins z (ins a r)
        have hc_nd : c.Nodup := ins_nodup (by simp only [mem_ins, not_or]; exact ⟨hz_na, hz_nr⟩) (ins_nodup ha_nr hnd_r)
        have hc_cons : ∀ x ∈ c, consistent x := by
          intro x hx; simp only [c, mem_ins] at hx
          rcases hx with rfl | rfl | hxr
          · exact hcons_z
          · exact hca
          · exact hcons_r x hxr
        have hc_fs : c.toFinset = insert z rest := by
          ext x; simp only [c, ins_toFinset, Finset.mem_insert, List.mem_toFinset]
          constructor
          · rintro (rfl | rfl | hx)
            · exact Or.inl rfl
            · exact Or.inr ha_in
            · exact Or.inr (hrest_has_r x hx)
          · rintro (rfl | hx)
            · exact Or.inl rfl
            · rcases hrest_sub x hx with rfl | rfl | hxr
              · exact Or.inr (Or.inl rfl)
              · exact False.elim (hb_in hx)
              · exact Or.inr (Or.inr hxr)
        have hc_len : c.length = ws.length := by simp [c, ins_length, hlen_ws]
        have hle : ws.length ≤ k + 1 := by rw [← hc_len, ← List.toFinset_card_of_nodup hc_nd, hc_fs]; exact hcard_tail
        have hcut : Nat.lor (Nat.lor (nsep z) (ncuts r)) (nsep a) = M60 := by
          have hnc := ncuts_of_live (hc_fs.symm ▸ tail)
          rw [show c = ins z (ins a r) from rfl, ncuts_ins, ncuts_ins] at hnc
          rw [← hnc]; simp only [lor_eq]; apply Nat.eq_of_testBit_eq; intro i
          simp only [Nat.testBit_lor]; cases (nsep z).testBit i <;> cases (nsep a).testBit i <;> cases (ncuts r).testBit i <;> rfl
        apply emit_c c hc_nd hc_cons hc_fs
        have hnt : Nat.beq ws.length (k + 2) = false := by cases h : Nat.beq ws.length (k + 2); rfl; have := Nat.beq_eq.mp h; omega
        simp only [hnt, Bool.false_eq_true, ↓reduceIte, kidsBOne, hzf]
        apply List.mem_append_left; apply List.mem_append_left; apply List.mem_append_right
        have hble : Nat.ble ws.length (k + 1) = true := Nat.ble_eq.mpr hle
        have hceq : Nat.beq (Nat.lor (Nat.lor (nsep z) (ncuts r)) (nsep a)) M60 = true := Nat.beq_eq.mpr hcut
        simp only [hble, hceq, Bool.and_self, ↓reduceIte]
        have hperm_c : c.Perm (z :: a :: r) := (ins_perm z _).trans ((ins_perm a r).cons z)
        exact mem_keepS hperm_c hc_nd hc_cons (hc_fs.symm ▸ tail) hc_len
      · set c := ins z (ins b r)
        have hc_nd : c.Nodup := ins_nodup (by simp only [mem_ins, not_or]; exact ⟨hz_nb, hz_nr⟩) (ins_nodup hb_nr hnd_r)
        have hc_cons : ∀ x ∈ c, consistent x := by
          intro x hx; simp only [c, mem_ins] at hx
          rcases hx with rfl | rfl | hxr
          · exact hcons_z
          · exact hcb
          · exact hcons_r x hxr
        have hc_fs : c.toFinset = insert z rest := by
          ext x; simp only [c, ins_toFinset, Finset.mem_insert, List.mem_toFinset]
          constructor
          · rintro (rfl | rfl | hx)
            · exact Or.inl rfl
            · exact Or.inr hb_in
            · exact Or.inr (hrest_has_r x hx)
          · rintro (rfl | hx)
            · exact Or.inl rfl
            · rcases hrest_sub x hx with rfl | rfl | hxr
              · exact False.elim (ha_in hx)
              · exact Or.inr (Or.inl rfl)
              · exact Or.inr (Or.inr hxr)
        have hc_len : c.length = ws.length := by simp [c, ins_length, hlen_ws]
        have hle : ws.length ≤ k + 1 := by rw [← hc_len, ← List.toFinset_card_of_nodup hc_nd, hc_fs]; exact hcard_tail
        have hcut : Nat.lor (Nat.lor (nsep z) (ncuts r)) (nsep b) = M60 := by
          have hnc := ncuts_of_live (hc_fs.symm ▸ tail)
          rw [show c = ins z (ins b r) from rfl, ncuts_ins, ncuts_ins] at hnc
          rw [← hnc]; simp only [lor_eq]; apply Nat.eq_of_testBit_eq; intro i
          simp only [Nat.testBit_lor]; cases (nsep z).testBit i <;> cases (nsep b).testBit i <;> cases (ncuts r).testBit i <;> rfl
        apply emit_c c hc_nd hc_cons hc_fs
        have hnt : Nat.beq ws.length (k + 2) = false := by cases h : Nat.beq ws.length (k + 2); rfl; have := Nat.beq_eq.mp h; omega
        simp only [hnt, Bool.false_eq_true, ↓reduceIte, kidsBOne, hzf]
        apply List.mem_append_left; apply List.mem_append_right
        have hble : Nat.ble ws.length (k + 1) = true := Nat.ble_eq.mpr hle
        have hceq : Nat.beq (Nat.lor (Nat.lor (nsep z) (ncuts r)) (nsep b)) M60 = true := Nat.beq_eq.mpr hcut
        simp only [hble, hceq, Bool.and_self, ↓reduceIte]
        have hperm_c : c.Perm (z :: b :: r) := (ins_perm z _).trans ((ins_perm b r).cons z)
        exact mem_keepS hperm_c hc_nd hc_cons (hc_fs.symm ▸ tail) hc_len
      · set c := ins z r
        have hc_nd : c.Nodup := ins_nodup hz_nr hnd_r
        have hc_cons : ∀ x ∈ c, consistent x := by
          intro x hx; simp only [c, mem_ins] at hx
          rcases hx with rfl | hxr
          · exact hcons_z
          · exact hcons_r x hxr
        have hc_fs : c.toFinset = insert z rest := by
          ext x; simp only [c, ins_toFinset, Finset.mem_insert, List.mem_toFinset]
          constructor
          · rintro (rfl | hx)
            · exact Or.inl rfl
            · exact Or.inr (hrest_has_r x hx)
          · rintro (rfl | hx)
            · exact Or.inl rfl
            · rcases hrest_sub x hx with rfl | rfl | hxr
              · exact False.elim (ha_in hx)
              · exact False.elim (hb_in hx)
              · exact Or.inr hxr
        have hc_len : c.length = ws.length - 1 := by simp [c, ins_length, hlen_ws]
        have hle : ws.length - 1 ≤ k + 1 := by rw [← hc_len, ← List.toFinset_card_of_nodup hc_nd, hc_fs]; exact hcard_tail
        have hcut : Nat.lor (nsep z) (ncuts r) = M60 := by
          have hnc := ncuts_of_live (hc_fs.symm ▸ tail)
          rwa [show c = ins z r from rfl, ncuts_ins] at hnc
        have hceq : Nat.beq (Nat.lor (nsep z) (ncuts r)) M60 = true := Nat.beq_eq.mpr hcut
        apply emit_c c hc_nd hc_cons hc_fs
        cases htg : Nat.beq ws.length (k + 2)
        · simp only [Bool.false_eq_true, ↓reduceIte, kidsBOne, hzf]
          apply List.mem_append_left; apply List.mem_append_left; apply List.mem_append_left
          have hble : Nat.ble (Nat.sub ws.length 1) (k + 1) = true := Nat.ble_eq.mpr hle
          simp only [hble, hceq, Bool.and_self, ↓reduceIte]
          exact mem_keepS (ins_perm z r) hc_nd hc_cons (hc_fs.symm ▸ tail) hc_len
        · simp only [↓reduceIte, kidsBOneT, hzf, hceq, Bool.and_self]
          have hweq := Nat.beq_eq.mp htg
          exact mem_keepL (ins_perm z r) hc_nd hc_cons (hc_fs.symm ▸ tail) (fun _ => by rw [hc_len, hweq]; rfl)
    rcases hsplit with hsp1 | hsp2
    · exact hcore a b ha hb hab hz hs hsp1
    · exact hcore b a hb ha hab.symm (bopP_comm a b ▸ hz) (by simpa [Finset.insert_comm] using hs) hsp2

theorem nopt_complete : ∀ (k : ℕ) (ws : List ℕ),
    ws.Nodup → (∀ x ∈ ws, consistent x) → live bopP M60 k ws.toFinset → nopt k ws = true := by
  intro k; induction k with
  | zero => intro ws hn _ h; rw [singleton_list hn h]; simp [nopt, isGoal]
  | succ k ih =>
    cases k with
    | zero => intro ws hn _ h; exact reach1_complete hn h
    | succ k =>
      cases k with
      | zero => intro ws hn _ h; exact reach2_complete hn h
      | succ k =>
        intro ws hn hcons h
        change stepF (k + 2) (nopt (k + 2)) ws = true
        rw [stepF_eq, Bool.or_eq_true]
        by_cases hgoal : ws = [M60]
        · left; simp [hgoal]
        · right
          obtain ⟨c, hc, hnc, hcc, hlc⟩ := step_kidsL hn hcons h hgoal
          exact List.any_eq_true.mpr ⟨c, hc, ih c hnc hcc hlc⟩

def dom (x y : ℕ) : Prop :=
  (∀ p < P, x.testBit p = true → y.testBit p = true) ∧
  (∀ p < P, y.testBit (P + p) = true → x.testBit (P + p) = true)

lemma dom_refl (x : ℕ) : dom x x := ⟨fun _ _ h => h, fun _ _ h => h⟩

lemma dom_trans {x y z : ℕ} (h1 : dom x y) (h2 : dom y z) : dom x z :=
  ⟨fun p hp hx => h2.1 p hp (h1.1 p hp hx), fun p hp hz => h1.2 p hp (h2.2 p hp hz)⟩

lemma dom_and {x1 y1 x2 y2 : ℕ} (h1 : dom x1 y1) (h2 : dom x2 y2) : dom (x1 &&& x2) (y1 &&& y2) := by
  refine ⟨fun p hp hx => ?_, fun p hp hy => ?_⟩
  · rw [Nat.testBit_land, Bool.and_eq_true] at hx ⊢
    exact ⟨h1.1 p hp hx.1, h2.1 p hp hx.2⟩
  · rw [Nat.testBit_land, Bool.and_eq_true] at hy ⊢
    exact ⟨h1.2 p hp hy.1, h2.2 p hp hy.2⟩

lemma dom_or {x1 y1 x2 y2 : ℕ} (h1 : dom x1 y1) (h2 : dom x2 y2) : dom (x1 ||| x2) (y1 ||| y2) := by
  refine ⟨fun p hp hx => ?_, fun p hp hy => ?_⟩
  · rw [Nat.testBit_lor, Bool.or_eq_true] at hx ⊢
    exact hx.imp (h1.1 p hp) (h2.1 p hp)
  · rw [Nat.testBit_lor, Bool.or_eq_true] at hy ⊢
    exact hy.imp (h1.2 p hp) (h2.2 p hp)

lemma dom_zero_of_lo {x : ℕ} (h : x % P60 = 0) : dom x 0 := by
  refine ⟨fun p hp hx => ?_, fun _ _ h0 => by simp at h0⟩
  have := congrArg (fun n => n.testBit p) h
  rw [testBit_mod_P60, Nat.zero_testBit, decide_eq_true hp, Bool.true_and, hx] at this
  exact Bool.noConfusion this

lemma dom_all_of_hi {x : ℕ} (h : x >>> P = M60) : dom x ALL2 := by
  refine ⟨fun p hp _ => by rw [testBit_ALL2]; exact decide_eq_true (by omega), fun p hp _ => ?_⟩
  have := congrArg (fun n => n.testBit p) h
  rw [Nat.testBit_shiftRight, testBit_M60, decide_eq_true hp] at this
  exact this

lemma eq_M60_of_dom {y : ℕ} (hy : y < 2 ^ (2 * P)) (hd : dom M60 y) : y = M60 := by
  apply Nat.eq_of_testBit_eq; intro i
  by_cases hi : i < P
  · rw [testBit_M60, decide_eq_true hi]
    exact hd.1 i hi (by rw [testBit_M60]; exact decide_eq_true hi)
  · by_cases hi2 : i < 2 * P
    · have hp : i - P < P := by omega
      have heq : P + (i - P) = i := by omega
      rw [testBit_M60, decide_eq_false hi]
      cases hyi : y.testBit i
      · rfl
      · have h1 := hd.2 (i - P) hp (heq.symm ▸ hyi)
        rw [heq, testBit_M60, decide_eq_false hi] at h1; exact Bool.noConfusion h1
    · rw [testBit_lt_2P hy (Nat.le_of_not_lt hi2), testBit_M60, decide_eq_false hi]

def holds (av : Finset ℕ) (x : ℕ) : Prop :=
  ∃ y, consistent y ∧ dom x y ∧ (y = 0 ∨ y = ALL2 ∨ y ∈ av)

lemma holds_insert {av : Finset ℕ} {x z : ℕ} (h : holds av x) : holds (insert z av) x := by
  obtain ⟨y, hyc, hd, hm⟩ := h
  exact ⟨y, hyc, hd, hm.imp_right (fun h2 => h2.imp_right (fun hm => Finset.mem_insert_of_mem hm))⟩

def reachable (av : Finset ℕ) (x : ℕ) : Prop :=
  holds av x ∨ ∃ a ∈ av, ∃ b ∈ av, a ≠ b ∧ ∃ w ∈ bopP a b, holds (insert w av) x

lemma and_reach {av : Finset ℕ} {x1 x2 : ℕ} (h1 : holds av x1) (h2 : holds av x2) :
    reachable av (x1 &&& x2) := by
  obtain ⟨a, hac, hda, ha⟩ := h1
  obtain ⟨b, hbc, hdb, hb⟩ := h2
  have hd : dom (x1 &&& x2) (a &&& b) := dom_and hda hdb
  rcases ha with rfl | rfl | ha
  · left; exact ⟨0, consistent_zero, by simpa using hd, Or.inl rfl⟩
  · left; exact ⟨b, hbc, dom_trans hd ⟨fun p hp h => by rw [Nat.testBit_land] at h; exact (Bool.and_eq_true _ _ ▸ h).2,
      fun p hp h => by rw [Nat.testBit_land, testBit_ALL2]; simp [show P + p < 2 * P by omega, h]⟩, hb⟩
  rcases hb with rfl | rfl | hb
  · left; exact ⟨0, consistent_zero, by simpa using hd, Or.inl rfl⟩
  · left; exact ⟨a, hac, dom_trans hd ⟨fun p hp h => by rw [Nat.testBit_land] at h; exact (Bool.and_eq_true _ _ ▸ h).1,
      fun p hp h => by rw [Nat.testBit_land, testBit_ALL2]; simp [show P + p < 2 * P by omega, h]⟩, Or.inr (Or.inr ha)⟩
  by_cases hab : a = b
  · subst hab; left; exact ⟨a, hac, by simpa using hd, Or.inr (Or.inr ha)⟩
  by_cases hzlo : (a &&& b) % P60 = 0
  · left; exact ⟨0, consistent_zero, dom_trans hd (dom_zero_of_lo hzlo), Or.inl rfl⟩
  by_cases hzhi : (a &&& b) >>> P = M60
  · left; exact ⟨ALL2, consistent_ALL2, dom_trans hd (dom_all_of_hi hzhi), Or.inr (Or.inl rfl)⟩
  right; refine ⟨a, ha, b, hb, hab, a &&& b, ?_, ⟨a &&& b, consistent_and hac hbc, hd, Or.inr (Or.inr (Finset.mem_insert_self _ _))⟩⟩
  simp [bopP, hzlo, hzhi]

lemma or_reach {av : Finset ℕ} {x1 x2 : ℕ} (h1 : holds av x1) (h2 : holds av x2) :
    reachable av (x1 ||| x2) := by
  obtain ⟨a, hac, hda, ha⟩ := h1
  obtain ⟨b, hbc, hdb, hb⟩ := h2
  have hd : dom (x1 ||| x2) (a ||| b) := dom_or hda hdb
  rcases ha with rfl | rfl | ha
  · left; exact ⟨b, hbc, by simpa using hd, hb⟩
  · left; exact ⟨ALL2, consistent_ALL2, dom_trans hd ⟨fun p hp _ => by rw [testBit_ALL2]; exact decide_eq_true (by omega),
      fun p hp _ => by rw [Nat.testBit_lor, testBit_ALL2]; simp [show P + p < 2 * P by omega]⟩, Or.inr (Or.inl rfl)⟩
  rcases hb with rfl | rfl | hb
  · left; exact ⟨a, hac, by simpa using hd, Or.inr (Or.inr ha)⟩
  · left; exact ⟨ALL2, consistent_ALL2, dom_trans hd ⟨fun p hp _ => by rw [testBit_ALL2]; exact decide_eq_true (by omega),
      fun p hp _ => by rw [Nat.testBit_lor, testBit_ALL2]; simp [show P + p < 2 * P by omega]⟩, Or.inr (Or.inl rfl)⟩
  by_cases hab : a = b
  · subst hab; left; exact ⟨a, hac, by simpa using hd, Or.inr (Or.inr ha)⟩
  by_cases hzlo : (a ||| b) % P60 = 0
  · left; exact ⟨0, consistent_zero, dom_trans hd (dom_zero_of_lo hzlo), Or.inl rfl⟩
  by_cases hzhi : (a ||| b) >>> P = M60
  · left; exact ⟨ALL2, consistent_ALL2, dom_trans hd (dom_all_of_hi hzhi), Or.inr (Or.inl rfl)⟩
  right; refine ⟨a, ha, b, hb, hab, a ||| b, ?_, ⟨a ||| b, consistent_or hac hbc, hd, Or.inr (Or.inr (Finset.mem_insert_self _ _))⟩⟩
  simp [bopP, hzlo, hzhi]

def stepB (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

def actN (w : List ℕ) (g : Gate) : ℕ :=
  match g.op with
  | .and => (g.inputs.map fun i => w.getD i 0).foldr (· &&& ·) ALL2
  | .or => (g.inputs.map fun i => w.getD i 0).foldr (· ||| ·) 0
  | _ => 0

def okGate (g : Gate) : Prop := (g.op = .and ∨ g.op = .or) ∧ g.inputs.length ≤ 2

lemma read_bitN (w : List ℕ) (i j : ℕ) : (w.map (·.testBit j)).getD i false = (w.getD i 0).testBit j := by
  by_cases h : i < w.length
  · simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem h]
  · simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_none (Nat.le_of_not_gt h)]

lemma actN_spec (w : List ℕ) (g : Gate) (hg : okGate g) (j : ℕ) (hj : j < 2 * P) :
    stepB (w.map (·.testBit j)) g = (w ++ [actN w g]).map (·.testBit j) := by
  obtain ⟨op, args⟩ := g; obtain ⟨hop, hlen⟩ := hg
  change op = .and ∨ op = .or at hop; change args.length ≤ 2 at hlen
  rcases args with _ | ⟨i, _ | ⟨k, _ | ⟨u, tail⟩⟩⟩ <;> simp at hlen
  all_goals rcases hop with rfl | rfl <;>
    simp only [stepB, actN, GateOp.eval, List.map_cons, List.map_nil, List.map_append,
      List.foldr_cons, List.foldr_nil, List.all_cons, List.all_nil, List.any_cons, List.any_nil,
      id_eq, Bool.and_true, Bool.or_false, read_bitN, Nat.testBit_land, Nat.testBit_lor,
      Nat.zero_testBit, testBit_ALL2, hj, decide_true]

lemma holds_read {av : Finset ℕ} {w : List ℕ} (hw : ∀ u ∈ w, holds av u) (i : ℕ) :
    holds av (w.getD i 0) := by
  by_cases h : i < w.length
  · exact hw _ (by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h])
  · rw [List.getD_eq_default _ _ (Nat.le_of_not_gt h)]
    exact ⟨0, consistent_zero, dom_refl 0, Or.inl rfl⟩

lemma gate_reach (w : List ℕ) (av : Finset ℕ) (hw : ∀ u ∈ w, holds av u)
    (g : Gate) (hg : okGate g) : reachable av (actN w g) := by
  obtain ⟨op, args⟩ := g; obtain ⟨hop, hlen⟩ := hg
  change op = .and ∨ op = .or at hop; change args.length ≤ 2 at hlen
  rcases args with _ | ⟨i, _ | ⟨k, _ | ⟨u, tail⟩⟩⟩ <;> simp at hlen
  all_goals rcases hop with rfl | rfl <;> simp only [actN, List.map_nil, List.map_cons, List.foldr_nil, List.foldr_cons]
  · exact Or.inl ⟨ALL2, consistent_ALL2, dom_refl _, Or.inr (Or.inl rfl)⟩
  · exact Or.inl ⟨0, consistent_zero, dom_refl _, Or.inl rfl⟩
  · exact and_reach (holds_read hw i) ⟨ALL2, consistent_ALL2, dom_refl _, Or.inr (Or.inl rfl)⟩
  · exact or_reach (holds_read hw i) ⟨0, consistent_zero, dom_refl _, Or.inl rfl⟩
  · exact and_reach (holds_read hw i) (by
      have hr := holds_read hw k
      obtain ⟨y, hyc, hd, hm⟩ := hr
      exact ⟨y, hyc, dom_trans ⟨fun p hp h => by rw [Nat.testBit_land] at h; exact (Bool.and_eq_true _ _ ▸ h).1,
        fun p hp h => by rw [Nat.testBit_land, testBit_ALL2, decide_eq_true (by omega), Bool.and_true]; exact h⟩ hd, hm⟩)
  · exact or_reach (holds_read hw i) (by simpa using holds_read hw k)

lemma compile (gs : List Gate) (out : ℕ) (hg : ∀ g ∈ gs, okGate g)
    (w : List ℕ) (av : Finset ℕ) (hw : ∀ u ∈ w, holds av u)
    (he : ∀ j < 2 * P, (gs.foldl stepB (w.map (·.testBit j))).getD out false = M60.testBit j) :
    build bopP M60 gs.length av := by
  induction gs generalizing w av with
  | nil =>
    have hdom : dom M60 (w.getD out 0) := by
      refine ⟨fun p hp _ => ?_, fun p hp h1 => ?_⟩
      · have h := he p (by omega); rw [List.foldl_nil, read_bitN, testBit_M60, decide_eq_true hp] at h; exact h
      · have h := he (P + p) (by omega); rw [List.foldl_nil, read_bitN, h1, testBit_M60, decide_eq_false (by omega)] at h
        exact Bool.noConfusion h
    obtain ⟨y, hyc, hdy, hym⟩ := holds_read hw out
    have hyM : y = M60 := eq_M60_of_dom hyc.1 (dom_trans hdom hdy)
    subst hyM
    rcases hym with h0 | h1 | hmem
    · exfalso; have htb := congrArg (fun n => n.testBit 0) h0
      rw [testBit_M60, decide_eq_true hP_pos.1, Nat.zero_testBit] at htb; exact Bool.noConfusion htb
    · exfalso; have htb := congrArg (fun n => n.testBit P) h1
      rw [testBit_M60, decide_eq_false (by omega), testBit_ALL2, decide_eq_true (by have := hP_pos.1; omega)] at htb
      exact Bool.noConfusion htb
    · exact hmem
  | cons g gs ih =>
    let z := actN w g
    have hnext : ∀ j < 2 * P, (gs.foldl stepB ((w ++ [z]).map (·.testBit j))).getD out false = M60.testBit j := by
      intro j hj
      have hs := actN_spec w g (hg g (by simp)) j hj
      simpa only [List.foldl_cons, hs] using he j hj
    have tail := ih (fun t ht => hg t (by simp [ht])) (w ++ [z])
    have cont (A : Finset ℕ) (hA : ∀ u ∈ w, holds A u) (hz : holds A z) :=
      tail A (fun u hu => by rcases List.mem_append.mp hu with h | h; exact hA u h; exact (List.mem_singleton.mp h) ▸ hz) hnext
    change build bopP M60 (gs.length + 1) av
    rcases gate_reach w av hw g (hg g (by simp)) with ex | ⟨a, ha, b, hb, hab, wnew, hwop, hrep⟩
    · exact Or.inl (cont av hw ex)
    · exact Or.inr ⟨a, ha, b, hb, hab, wnew, hwop, cont (insert wnew av) (fun u hu => holds_insert (hw u hu)) hrep⟩

def INP_RAW : List ℕ := [0x180300600c0180300600c0180300600c018000000000000000000000000fffffffffff,0x600c0180300600c0180300600c0180300600000000000000fffffffffff00000000000,0x380700e01c0380700e01c0380700e01c038000001ffffffff0000000000000000000000,0x3c0780f01e03c0780f01e03c0780f01e03c07ffffe000000000000000000000000000000,0x280500a0140280500a0140280500a01402800ffe000007ff0000000000000000000000,0x500a0140280500a0140280500a014028057ff000003ff8000000000000000000000000,0x40080100200400801002004008010020040000001ffc00000000000007ff000000007ff,0x8811022044088110220440881102204408800000000000000000003ff800000003ff800,0x11022044088110220440881102204408811000000000000000001ffc00000001ffc00000,0x22044088110220440881102204408811022000000000000000ffe00000000ffe00000000]
def INP : List ℕ := [0x180300600c0180300600c0180300600c018000000000000000000000000fffffffffff,0x280500a0140280500a0140280500a01402800ffe000007ff0000000000000000000000,0x500a0140280500a0140280500a014028057ff000003ff8000000000000000000000000,0x600c0180300600c0180300600c0180300600000000000000fffffffffff00000000000,0x380700e01c0380700e01c0380700e01c038000001ffffffff0000000000000000000000,0x40080100200400801002004008010020040000001ffc00000000000007ff000000007ff,0x8811022044088110220440881102204408800000000000000000003ff800000003ff800,0x11022044088110220440881102204408811000000000000000001ffc00000001ffc00000,0x22044088110220440881102204408811022000000000000000ffe00000000ffe00000000,0x3c0780f01e03c0780f01e03c0780f01e03c07ffffe000000000000000000000000000000]

def okCons (w : ℕ) : Bool :=
  Nat.blt w (2 ^ (2 * P)) &&
  (List.range P).all (fun p => w.testBit p == w.testBit ((p / NF) * NF)) &&
  (List.range P).all (fun p => w.testBit (P + p) == w.testBit (P + p % NF))

lemma consistent_of_okCons {w : ℕ} (h : okCons w = true) : consistent w := by
  unfold okCons at h
  simp only [Bool.and_eq_true, Nat.blt_eq] at h
  refine ⟨h.1.1, fun p q hp hq he => ?_, fun p q hp hq he => ?_⟩
  · have h1 := beq_iff_eq.mp (List.all_eq_true.mp h.1.2 p (List.mem_range.mpr hp))
    have h2 := beq_iff_eq.mp (List.all_eq_true.mp h.1.2 q (List.mem_range.mpr hq))
    rw [h1, h2, he]
  · have h1 := beq_iff_eq.mp (List.all_eq_true.mp h.2 p (List.mem_range.mpr hp))
    have h2 := beq_iff_eq.mp (List.all_eq_true.mp h.2 q (List.mem_range.mpr hq))
    rw [h1, h2, he]

set_option maxRecDepth 32000 in
lemma hINP_cons : INP.all okCons = true := by decide +kernel
lemma hINP_nd : INP.Nodup := by decide +kernel
lemma hINP_fs : INP_RAW.toFinset = INP.toFinset := by decide +kernel

lemma hINP_consistent : ∀ w ∈ INP, consistent w := fun w hw =>
  consistent_of_okCons (List.all_eq_true.mp hINP_cons w hw)

set_option maxRecDepth 32000 in
lemma sample_T : (List.range NT).all (fun ti =>
    let c := T_CELLS.getD ti 0
    INP_RAW.map (·.testBit (ti * NF)) ==
      (List.range R).map (fun r => r == c / C) ++ (List.range C).map (fun col => col == c % C)) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
lemma sample_F : (List.range NF).all (fun fi =>
    let c := F_CELLS.getD fi 0
    INP_RAW.map (·.testBit (P + fi)) ==
      (List.range R).map (fun r => r == c / C) ++ (List.range C).map (fun col => col == c % C)) = true := by
  decide +kernel

lemma oneEach_eq_range : ∀ (u : Fin 4) (v : Fin 6),
    PEqualNP.Represents.oneEach u v =
      (List.range R).map (fun r => r == u.val) ++ (List.range C).map (fun col => col == v.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
def ROOTS : List (List ℕ) :=
  INP.sublists.filter (fun ws =>
    Nat.ble ws.length (10 + 1) && !ws.isEmpty && Nat.beq (ncuts ws) M60 &&
    (if Nat.ble 4 (10 + 1) then
      if Nat.beq ws.length (10 + 1) then okLca ws
      else if Nat.beq (Nat.succ ws.length) (10 + 1) then okBip ws
      else true
     else true))

lemma hROOTS_cons : ∀ l ∈ ROOTS, ∀ x ∈ l, consistent x := by
  intro l hl x hx
  exact hINP_consistent x ((List.mem_sublists.mp (List.mem_filter.mp hl).1).subset hx)

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma roots_ok : ROOTS.all (fun l => !nopt 10 l) = true := by decide +kernel
lemma roots_no_live : ∀ l ∈ ROOTS, l.Nodup → (∀ x ∈ l, consistent x) → ¬ live bopP M60 10 l.toFinset := by
  intro l hl hnd hcons hlive; have h1 := nopt_complete 10 l hnd hcons hlive
  have h2 := List.all_eq_true.mp roots_ok l hl; rw [h1] at h2; exact Bool.noConfusion h2

theorem main : ¬ (PEqualNP.Represents.RepSizeAtMost (fun (u : Fin 4) (v : Fin 6) => (819004 : ℕ).testBit (6 * u.val + v.val)) 10) := by
  rintro ⟨Circ, hmono, hsize, hrep⟩
  have hg : ∀ g ∈ Circ.gates, okGate g := by
    intro g hgm; obtain ⟨hop, hlen⟩ := hmono g hgm
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
    exact ⟨hop, hlen⟩
  have hraw_cons : ∀ x ∈ INP_RAW, consistent x := fun x hx =>
    hINP_consistent x (List.mem_toFinset.mp (hINP_fs ▸ List.mem_toFinset.mpr hx))
  have he : ∀ j < 2 * P, (Circ.gates.foldl stepB (INP_RAW.map (·.testBit j))).getD Circ.output false = M60.testBit j := by
    intro j hj
    by_cases hjp : j < P
    · rw [testBit_M60, decide_eq_true hjp]
      set ti := j / NF
      have hti : ti < NT := by have := hP_def; have := hP_pos.2.2; exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm, ← hP_def]; exact hjp)
      have hmap : INP_RAW.map (·.testBit j) = INP_RAW.map (·.testBit (ti * NF)) := by
        apply List.map_congr_left; intro x hx
        have hlt : ti * NF < P := hP_def ▸ Nat.mul_lt_mul_of_pos_right hti hP_pos.2.2
        exact (hraw_cons x hx).2.1 j (ti * NF) hjp hlt (by rw [Nat.mul_div_cancel _ hP_pos.2.2])
      have hc := List.all_eq_true.mp hT_CELLS.2 ti (List.mem_range.mpr hti)
      simp only [Bool.and_eq_true, Nat.blt_eq] at hc
      set c := T_CELLS.getD ti 0
      have hcRC : c < 4 * 6 := hRC_def ▸ hc.1
      let u : Fin 4 := ⟨c / 6, Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hcRC)⟩
      let v : Fin 6 := ⟨c % 6, Nat.mod_lt c (by decide)⟩
      have hsamp := beq_iff_eq.mp (List.all_eq_true.mp sample_T ti (List.mem_range.mpr hti))
      have h1e : INP_RAW.map (·.testBit j) = PEqualNP.Represents.oneEach u v := by
        rw [hmap, hsamp, oneEach_eq_range u v]; rfl
      have hidx : 6 * u.val + v.val = c := Nat.div_add_mod c 6
      have hr := hrep u v
      dsimp only at hr
      rw [← h1e, hidx, hc.2] at hr
      exact hr
    · rw [testBit_M60, decide_eq_false hjp]
      set p := j - P
      have hp : p < P := by omega
      have hjp_eq : P + p = j := by omega
      set fi := p % NF
      have hfi : fi < NF := Nat.mod_lt p hP_pos.2.2
      have hmap : INP_RAW.map (·.testBit j) = INP_RAW.map (·.testBit (P + fi)) := by
        apply List.map_congr_left; intro x hx
        have hlt : fi < P := by have := hP_def; have := hP_pos.2.1; nlinarith
        rw [← hjp_eq]
        exact (hraw_cons x hx).2.2 p fi hp hlt (by rw [Nat.mod_eq_of_lt hfi])
      have hc := List.all_eq_true.mp hF_CELLS.2 fi (List.mem_range.mpr hfi)
      simp only [Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true'] at hc
      set c := F_CELLS.getD fi 0
      have hcRC : c < 4 * 6 := hRC_def ▸ hc.1
      let u : Fin 4 := ⟨c / 6, Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hcRC)⟩
      let v : Fin 6 := ⟨c % 6, Nat.mod_lt c (by decide)⟩
      have hsamp := beq_iff_eq.mp (List.all_eq_true.mp sample_F fi (List.mem_range.mpr hfi))
      have h1e : INP_RAW.map (·.testBit j) = PEqualNP.Represents.oneEach u v := by
        rw [hmap, hsamp, oneEach_eq_range u v]; rfl
      have hidx : 6 * u.val + v.val = c := Nat.div_add_mod c 6
      have hr := hrep u v
      dsimp only at hr
      rw [← h1e, hidx, hc.2] at hr
      exact hr
  have hraw_holds : ∀ u ∈ INP_RAW, holds INP.toFinset u := by
    intro u hu
    have huI : u ∈ INP := List.mem_toFinset.mp (hINP_fs ▸ List.mem_toFinset.mpr hu)
    exact ⟨u, hINP_consistent u huI, dom_refl u, Or.inr (Or.inr (List.mem_toFinset.mpr huI))⟩
  have hbuild := build_mono (compile Circ.gates Circ.output hg INP_RAW INP.toFinset hraw_holds he) hsize
  classical
  obtain ⟨s, hs, hlive⟩ := compress hbuild
  let ws := INP.filter (· ∈ s)
  have hws_fs : ws.toFinset = s := by
    ext x; simp only [ws, List.mem_toFinset, List.mem_filter, decide_eq_true_eq, and_iff_right_iff_imp]
    exact fun hx => List.mem_toFinset.mp (hs hx)
  have hws_nd : ws.Nodup := hINP_nd.filter _
  have hws_cons : ∀ x ∈ ws, consistent x := fun x hx => hINP_consistent x (List.mem_filter.mp hx).1
  have hws_live : live bopP M60 10 ws.toFinset := hws_fs.symm ▸ hlive
  have hws_len : ws.length ≤ 10 + 1 := by
    have := live_card hws_live; rwa [List.toFinset_card_of_nodup hws_nd] at this
  have hws_ne : ws.isEmpty = false := by
    cases hq : ws with
    | nil =>
      have := live_separates (fun _ => True) trivial (fun _ _ _ _ _ => Or.inl trivial) hws_live
      simp [hq] at this
    | cons _ _ => rfl
  have hws_mem : ws ∈ ROOTS := by
    unfold ROOTS; refine List.mem_filter.mpr ⟨List.mem_sublists.mpr (List.filter_sublist), ?_⟩
    have hnc : Nat.beq (ncuts ws) M60 = true := Nat.beq_eq.mpr (ncuts_of_live hws_live)
    have hble := Nat.ble_eq.mpr hws_len
    simp only [hble, hws_ne, hnc, Bool.not_false, Bool.true_and]
    split
    · split
      · rename_i h0
        exact okLca_of_live hws_nd hws_cons hws_live (Nat.beq_eq.mp h0)
      · split
        · rename_i h1
          exact okBip_of_live hws_nd hws_cons hws_live (Nat.succ.inj (Nat.beq_eq.mp h1))
        · rfl
    · rfl
  exact roots_no_live ws hws_mem hws_nd hws_cons hws_live

end FastP

end PEqualNP.Outside.L_meta_123418

theorem PEqualNP.Outside.L_meta_123418 : ¬ (PEqualNP.Represents.RepSizeAtMost (fun (u : Fin 4) (v : Fin 6) => (819004 : ℕ).testBit (6 * u.val + v.val)) 10) :=
  PEqualNP.Outside.L_meta_123418.main
