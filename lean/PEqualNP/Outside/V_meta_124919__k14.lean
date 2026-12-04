import PEqualNP.Defs.MetaComplexityLgpMono
import PEqualNP.Defs.NestedCoverCircuit
import PEqualNP.Defs.Represents
import PEqualNP.Defs.NotBracket

namespace PEqualNP.Outside.V_meta_124919__k14_aux

namespace OneNotParam
namespace Table124760
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

section Live

variable {α : Type} [DecidableEq α] (bop : α → α → Finset α) (uop : α → Finset α) (goal : α)

def build : ℕ → Bool → Finset α → Prop
  | 0, _, av => goal ∈ av
  | k + 1, u, av => build k u av ∨
      (∃ a ∈ av, ∃ b ∈ av, a ≠ b ∧ ∃ z ∈ bop a b, build k u (insert z av)) ∨
      (u = true ∧ ∃ a ∈ av, ∃ z ∈ uop a, build k false (insert z av))

def live : ℕ → Bool → Finset α → Prop
  | 0, _, s => s = {goal}
  | k + 1, u, s => live k u s ∨
      (∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ ∃ z ∈ bop a b, z ∉ s ∧
        ∃ rest : Finset α, s = insert a (insert b rest) ∧ live k u (insert z rest)) ∨
      (u = true ∧ ∃ a ∈ s, ∃ z ∈ uop a, z ∉ s ∧
        ∃ rest : Finset α, s = insert a rest ∧ live k false (insert z rest))

variable {bop uop goal}

theorem build_mono {k n : ℕ} {u : Bool} {av : Finset α} (h : build bop uop goal k u av) (hle : k ≤ n) :
    build bop uop goal n u av := by
  induction hle with
  | refl => exact h
  | step _ ih => exact Or.inl ih

theorem build_mono_u {k : ℕ} {av : Finset α} (h : build bop uop goal k false av) :
    build bop uop goal k true av := by
  induction k generalizing av with
  | zero => exact h
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩ | ⟨hf, _⟩
    · exact Or.inl (ih skip)
    · exact Or.inr (Or.inl ⟨a, ha, b, hb, hab, z, hz, ih tail⟩)
    · cases hf

theorem live_mono_u {k : ℕ} {s : Finset α} (h : live bop uop goal k false s) :
    live bop uop goal k true s := by
  induction k generalizing s with
  | zero => exact h
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, hout, rest, hs, tail⟩ | ⟨hf, _⟩
    · exact Or.inl (ih skip)
    · exact Or.inr (Or.inl ⟨a, ha, b, hb, hab, z, hz, hout, rest, hs, ih tail⟩)
    · cases hf

theorem compress {k : ℕ} {u : Bool} {av : Finset α} (h : build bop uop goal k u av) :
    ∃ s ⊆ av, live bop uop goal k u s := by
  induction k generalizing u av with
  | zero => exact ⟨{goal}, Finset.singleton_subset_iff.mpr h, rfl⟩
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩ | ⟨hu, a, ha, z, hz, tail⟩
    · obtain ⟨s, hs, hrun⟩ := ih skip
      exact ⟨s, hs, Or.inl hrun⟩
    · obtain ⟨t, ht, hrun⟩ := ih tail
      by_cases sub : t ⊆ av
      · exact ⟨t, sub, Or.inl hrun⟩
      · have hzmem : z ∈ t := by
          by_contra hn; apply sub; intro v hv
          rcases Finset.mem_insert.mp (ht hv) with rfl | ok
          · exact False.elim (hn hv)
          · exact ok
        have hzout : z ∉ av := fun hh => sub ((Finset.insert_eq_of_mem hh) ▸ ht)
        let rest := t.erase z
        have hrest : rest ⊆ av := by
          intro v hv; have hv' := Finset.mem_erase.mp hv
          exact (Finset.mem_insert.mp (ht hv'.2)).resolve_left hv'.1
        let s := insert a (insert b rest)
        have hs : s ⊆ av := Finset.insert_subset ha (Finset.insert_subset hb hrest)
        refine ⟨s, hs, Or.inr (Or.inl ⟨a, by simp [s], b, by simp [s], hab, z, hz,
          fun h => hzout (hs h), rest, rfl, ?_⟩)⟩
        simpa [rest, Finset.insert_erase hzmem] using hrun
    · subst hu
      obtain ⟨t, ht, hrun⟩ := ih tail
      by_cases sub : t ⊆ av
      · exact ⟨t, sub, Or.inl (live_mono_u hrun)⟩
      · have hzmem : z ∈ t := by
          by_contra hn; apply sub; intro v hv
          rcases Finset.mem_insert.mp (ht hv) with rfl | ok
          · exact False.elim (hn hv)
          · exact ok
        have hzout : z ∉ av := fun hh => sub ((Finset.insert_eq_of_mem hh) ▸ ht)
        let rest := t.erase z
        have hrest : rest ⊆ av := by
          intro v hv; have hv' := Finset.mem_erase.mp hv
          exact (Finset.mem_insert.mp (ht hv'.2)).resolve_left hv'.1
        let s := insert a rest
        have hs : s ⊆ av := Finset.insert_subset ha hrest
        refine ⟨s, hs, Or.inr (Or.inr ⟨rfl, a, by simp [s], z, hz,
          fun h => hzout (hs h), rest, rfl, ?_⟩)⟩
        simpa [rest, Finset.insert_erase hzmem] using hrun

theorem live_card {k : ℕ} {u : Bool} {s : Finset α} (h : live bop uop goal k u s) : s.card ≤ k + 1 := by
  induction k generalizing u s with
  | zero => change s = {goal} at h; simp [h]
  | succ k ih =>
    rcases h with skip | ⟨a, _, b, _, _, z, _, hout, rest, rfl, tail⟩ | ⟨_, a, _, z, _, hout, rest, rfl, tail⟩
    · exact (ih skip).trans (by omega)
    · have hzr : z ∉ rest := fun hm => hout (by simp [hm])
      have ht := ih tail; rw [Finset.card_insert_of_notMem hzr] at ht
      have h1 := Finset.card_insert_le a (insert b rest)
      have h2 := Finset.card_insert_le b rest; omega
    · have hzr : z ∉ rest := fun hm => hout (by simp [hm])
      have ht := ih tail; rw [Finset.card_insert_of_notMem hzr] at ht
      have h1 := Finset.card_insert_le a rest; omega

theorem first_live {k : ℕ} {u : Bool} {s : Finset α} (h : live bop uop goal (k + 1) u s) :
    s = {goal} ∨
    (∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ ∃ z ∈ bop a b, z ∉ s ∧
      ∃ rest : Finset α, s = insert a (insert b rest) ∧ live bop uop goal k u (insert z rest)) ∨
    (u = true ∧ ∃ a ∈ s, ∃ z ∈ uop a, z ∉ s ∧
      ∃ rest : Finset α, s = insert a rest ∧ live bop uop goal k false (insert z rest)) := by
  induction k generalizing u s with
  | zero =>
    rcases h with h0 | h1 | h2
    · exact Or.inl h0
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr h2)
  | succ k ih =>
    rcases h with skip | h1 | h2
    · rcases ih skip with h0 | ⟨a, ha, b, hb, hab, z, hz, hout, rest, hs, tail⟩ |
        ⟨hu, a, ha, z, hz, hout, rest, hs, tail⟩
      · exact Or.inl h0
      · exact Or.inr (Or.inl ⟨a, ha, b, hb, hab, z, hz, hout, rest, hs, Or.inl tail⟩)
      · exact Or.inr (Or.inr ⟨hu, a, ha, z, hz, hout, rest, hs, Or.inl tail⟩)
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr h2)

theorem live_separates (D : α → Prop) (hd : D goal)
    (hbop : ∀ a b, ∀ z ∈ bop a b, D z → D a ∨ D b)
    (huop : ∀ a, ∀ z ∈ uop a, D z → D a) :
    ∀ {k : ℕ} {u : Bool} {s : Finset α}, live bop uop goal k u s → ∃ w ∈ s, D w := by
  intro k; induction k with
  | zero => intro _ s h; change s = {goal} at h; exact ⟨goal, by simp [h], hd⟩
  | succ k ih =>
    intro u s h
    rcases h with skip | ⟨a, ha, b, hb, _, z, hz, _, rest, rfl, tail⟩ | ⟨_, a, ha, z, hz, _, rest, rfl, tail⟩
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

theorem live_separates0 (D : α → Prop) (hd : D goal)
    (hbop : ∀ a b, ∀ z ∈ bop a b, D z → D a ∨ D b) :
    ∀ {k : ℕ} {s : Finset α}, live bop uop goal k false s → ∃ w ∈ s, D w := by
  intro k; induction k with
  | zero => intro s h; change s = {goal} at h; exact ⟨goal, by simp [h], hd⟩
  | succ k ih =>
    intro s h
    rcases h with skip | ⟨a, ha, b, hb, _, z, hz, _, rest, rfl, tail⟩ | ⟨hf, _⟩
    · exact ih skip
    · obtain ⟨w, hw, hD⟩ := ih tail
      rcases Finset.mem_insert.mp hw with rfl | hw
      · rcases hbop a b w hz hD with h | h
        · exact ⟨a, ha, h⟩
        · exact ⟨b, hb, h⟩
      · exact ⟨w, by simp [hw], hD⟩
    · cases hf

theorem live_tight (D : α → Prop) (hd : D goal)
    (hbop : ∀ a b, ∀ z ∈ bop a b, D z → D a ∨ D b)
    {k : ℕ} {u : Bool} {s : Finset α} (h : live bop uop goal k u s) (hc : s.card = k + 1) : ∃ w ∈ s, D w := by
  induction k generalizing u s with
  | zero => change s = {goal} at h; exact ⟨goal, by simp [h], hd⟩
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, _, z, hz, hout, rest, rfl, tail⟩ | ⟨_, a, _, z, _, hout, rest, rfl, tail⟩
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

theorem live_tight_u0 {k : ℕ} {u : Bool} {s : Finset α}
    (h : live bop uop goal k u s) (hc : s.card = k + 1) : live bop uop goal k false s := by
  induction k generalizing u s with
  | zero => exact h
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, hout, rest, rfl, tail⟩ | ⟨_, a, ha, z, hz, hout, rest, rfl, tail⟩
    · have := live_card skip; omega
    · have hzr : z ∉ rest := fun hm => hout (by simp [hm])
      have ht := live_card tail; rw [Finset.card_insert_of_notMem hzr] at ht
      have h1 := Finset.card_insert_le a (insert b rest)
      have h2 := Finset.card_insert_le b rest
      have hcard' : (insert z rest).card = k + 1 := by rw [Finset.card_insert_of_notMem hzr]; omega
      exact Or.inr (Or.inl ⟨a, ha, b, hb, hab, z, hz, hout, rest, rfl, ih tail hcard'⟩)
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

theorem singleton_list {goal : ℕ} {ws : List ℕ} (hn : ws.Nodup) (hs : ws.toFinset = {goal}) :
    ws = [goal] := by
  have hc := List.toFinset_card_of_nodup hn; rw [hs] at hc
  cases ws with
  | nil => simp at hc
  | cons w ws =>
    cases ws with
    | nil => simpa using hs
    | cons => simp at hc

end Lists

section FastP

def P : ℕ := 324
def M60 : ℕ := Nat.sub (Nat.shiftLeft 1 324) 1
def P60 : ℕ := Nat.shiftLeft 1 324
def M2 : ℕ := Nat.sub (Nat.shiftLeft 1 648) 1
def NGOAL : ℕ := Nat.shiftLeft (Nat.sub (Nat.shiftLeft 1 324) 1) 324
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
def uopP (a : ℕ) : Finset ℕ := ({M2 ^^^ a} : Finset ℕ).filter (fun z => z ≠ 0 ∧ z ≠ M2)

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

def reach1 (u : Bool) (ws : List ℕ) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun a t _ => List.rec (motive := fun _ => Bool)
      (orB (Nat.beq a M60) (Bool.rec false (Nat.beq a NGOAL) u))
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

def callChk (d chkT chkS : Bool) (next1 next0 : List ℕ → Bool) (c : List ℕ) : Bool :=
  Bool.rec
    (call next0 c)
    (Bool.rec
      (Bool.rec (call next1 c) (Bool.rec false (call next1 c) (disjPair c)) chkS)
      (Bool.rec false (call next0 c) (Nat.beq (ncuts false c) M60))
      chkT)
    d

def uOne (maxNext sz : ℕ) (next0 : List ℕ → Bool) (ws : List ℕ)
    (a base : ℕ) (pre post : List ℕ) : Bool :=
  frc (nneg a) (fun w2 =>
    Bool.rec false
      (revK pre post (fun r =>
        orB
          (Bool.rec false
            (Bool.rec false (insK w2 r (fun c => call next0 c))
              (Nat.beq (Nat.lor (nsep false w2) base) M60))
            (Nat.ble sz maxNext))
          (Bool.rec false
            (Bool.rec false (insK a r (fun r1 => insK w2 r1 (fun c => call next0 c)))
              (Nat.beq (Nat.lor (Nat.lor (nsep false w2) base) (nsep false a)) M60))
            (Nat.ble (Nat.succ sz) maxNext))))
      (isFresh w2 ws))

def uAux (maxNext sz : ℕ) (next0 : List ℕ → Bool) (ws : List ℕ)
    (rest pre : List ℕ) (preCut : ℕ) : Bool :=
  List.rec (motive := fun _ => List ℕ → ℕ → Bool) (fun _ _ => false)
    (fun a post ih pre preCut =>
      Bool.rec (ih (a :: pre) (Nat.lor preCut (nsep false a))) true
        (uOne maxNext sz next0 ws a (Nat.lor preCut (ncuts false post)) pre post))
    rest pre preCut

def uScan (maxNext : ℕ) (next0 : List ℕ → Bool) (ws : List ℕ) : Bool :=
  uAux maxNext (len ws) next0 ws ws [] 0

def bOne (d : Bool) (maxNext sz : ℕ) (next1 next0 : List ℕ → Bool) (ws : List ℕ)
    (a b sa sb base : ℕ) (pre mid post : List ℕ) (w : ℕ) : Bool :=
  frc w (fun w2 =>
    Bool.rec false
      (revK mid post (fun m => revK pre m (fun r =>
        orB
          (Bool.rec false
            (Bool.rec false (insK w2 r (fun c => callChk d false (Nat.beq sz maxNext) next1 next0 c))
              (Nat.beq (Nat.lor (nsep d w2) base) M60))
            (Nat.ble (Nat.sub sz 1) maxNext))
        (orB
          (Bool.rec false
            (Bool.rec false (insK a r (fun r1 => insK w2 r1 (fun c => callChk d (Nat.beq sz maxNext) (Nat.beq (Nat.succ sz) maxNext) next1 next0 c)))
              (Nat.beq (Nat.lor (Nat.lor (nsep d w2) base) sa) M60))
            (Nat.ble sz maxNext))
        (orB
          (Bool.rec false
            (Bool.rec false (insK b r (fun r1 => insK w2 r1 (fun c => callChk d (Nat.beq sz maxNext) (Nat.beq (Nat.succ sz) maxNext) next1 next0 c)))
              (Nat.beq (Nat.lor (Nat.lor (nsep d w2) base) sb) M60))
            (Nat.ble sz maxNext))
          (Bool.rec false
            (insK b r (fun r1 => insK a r1 (fun r2 => insK w2 r2 (fun c => callChk d (Nat.beq (Nat.succ sz) maxNext) (Nat.beq (Nat.succ (Nat.succ sz)) maxNext) next1 next0 c))))
            (Nat.ble (Nat.succ sz) maxNext)))))))
      (isFresh w2 ws))

def bPair (d : Bool) (maxNext sz : ℕ) (next1 next0 : List ℕ → Bool) (ws : List ℕ)
    (a b sa sb base : ℕ) (pre mid post : List ℕ) : Bool :=
  orB (bOne d maxNext sz next1 next0 ws a b sa sb base pre mid post (Nat.land a b))
      (bOne d maxNext sz next1 next0 ws a b sa sb base pre mid post (Nat.lor a b))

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

def bScan (d : Bool) (maxNext : ℕ) (next1 next0 : List ℕ → Bool) (ws : List ℕ) : Bool :=
  outerAux d (bPair d maxNext (len ws) next1 next0 ws) ws [] 0

def stepF (u : Bool) (k1 : ℕ) (next1 next0 : List ℕ → Bool) (ws : List ℕ) : Bool :=
  let sz := len ws
  let cap := Nat.succ (Nat.succ k1)
  let tight := Bool.rec true (Nat.beq sz cap) u
  orB (isGoal ws)
    (Bool.rec
      (orB (bScan true (Nat.succ k1) next1 next0 ws)
           (uScan (Nat.succ k1) next0 ws))
      (Bool.rec false (bScan false (Nat.succ k1) next0 next0 ws)
        (Nat.beq (ncuts false ws) M60))
      tight)

def nopt0 : ℕ → List ℕ → Bool :=
  Nat.rec (motive := fun _ => List ℕ → Bool)
    (reach1 false)
    (fun k ih ws => stepF false (Nat.succ k) ih ih ws)

def nopt1 : ℕ → List ℕ → Bool :=
  Nat.rec (motive := fun _ => List ℕ → Bool)
    (reach1 true)
    (fun k ih ws => stepF true (Nat.succ k) ih (nopt0 k) ws)

def nopt : ℕ → Bool → List ℕ → Bool
  | 0, _, ws => isGoal ws
  | k + 1, false, ws => nopt0 k ws
  | k + 1, true, ws => nopt1 k ws

def rOf (pre mid post : List ℕ) : List ℕ := pre.reverse ++ (mid.reverse ++ post)

def keepChk (d chkT chkS : Bool) (c : List ℕ) : List (Bool × List ℕ) :=
  if !d then [(false, c)]
  else if chkT then (if Nat.beq (ncuts false c) M60 then [(false, c)] else [])
  else if chkS then (if disjPair c then [(true, c)] else [])
  else [(true, c)]

theorem callChk_eq (d chkT chkS : Bool) (next1 next0 : List ℕ → Bool) (c : List ℕ) :
    callChk d chkT chkS next1 next0 c = (keepChk d chkT chkS c).any (fun p => bif p.1 then next1 p.2 else next0 p.2) := by
  unfold callChk keepChk; simp only [brec, call_eq]
  cases d <;> cases chkT <;> cases chkS <;> cases Nat.beq (ncuts false c) M60 <;> cases disjPair c <;> simp

def kidsBOne (d : Bool) (maxNext sz : ℕ) (ws : List ℕ) (a b sa sb base : ℕ) (r : List ℕ) (w : ℕ) : List (Bool × List ℕ) :=
  if isFresh w ws then
    (if Nat.ble (Nat.sub sz 1) maxNext && Nat.beq (Nat.lor (nsep d w) base) M60 then keepChk d false (Nat.beq sz maxNext) (ins w r) else []) ++
    (if Nat.ble sz maxNext && Nat.beq (Nat.lor (Nat.lor (nsep d w) base) sa) M60 then keepChk d (Nat.beq sz maxNext) (Nat.beq (Nat.succ sz) maxNext) (ins w (ins a r)) else []) ++
    (if Nat.ble sz maxNext && Nat.beq (Nat.lor (Nat.lor (nsep d w) base) sb) M60 then keepChk d (Nat.beq sz maxNext) (Nat.beq (Nat.succ sz) maxNext) (ins w (ins b r)) else []) ++
    (if Nat.ble (Nat.succ sz) maxNext then keepChk d (Nat.beq (Nat.succ sz) maxNext) (Nat.beq (Nat.succ (Nat.succ sz)) maxNext) (ins w (ins a (ins b r))) else [])
  else []

def innerKids (d : Bool) (maxNext sz : ℕ) (ws : List ℕ) (a sa : ℕ) (pre : List ℕ) (preCut : ℕ) :
    List ℕ → List ℕ → ℕ → List (Bool × List ℕ)
  | [], _, _ => []
  | b :: post, mid, midCut =>
      let sb := nsep d b
      let base := Nat.lor (Nat.lor preCut midCut) (ncuts d post)
      let r := rOf pre mid post
      kidsBOne d maxNext sz ws a b sa sb base r (Nat.land a b) ++
      kidsBOne d maxNext sz ws a b sa sb base r (Nat.lor a b) ++
      innerKids d maxNext sz ws a sa pre preCut post (b :: mid) (Nat.lor midCut sb)

def outerKids (d : Bool) (maxNext sz : ℕ) (ws : List ℕ) : List ℕ → List ℕ → ℕ → List (Bool × List ℕ)
  | [], _, _ => []
  | a :: rest, pre, preCut =>
      let sa := nsep d a
      innerKids d maxNext sz ws a sa pre preCut rest [] 0 ++
      outerKids d maxNext sz ws rest (a :: pre) (Nat.lor preCut sa)

def kidsUOne (maxNext sz : ℕ) (ws : List ℕ) (a base : ℕ) (r : List ℕ) : List (Bool × List ℕ) :=
  let w := nneg a
  if isFresh w ws then
    (if Nat.ble sz maxNext && Nat.beq (Nat.lor (nsep false w) base) M60 then [(false, ins w r)] else []) ++
    (if Nat.ble (Nat.succ sz) maxNext && Nat.beq (Nat.lor (Nat.lor (nsep false w) base) (nsep false a)) M60 then [(false, ins w (ins a r))] else [])
  else []

def uKids (maxNext sz : ℕ) (ws : List ℕ) : List ℕ → List ℕ → ℕ → List (Bool × List ℕ)
  | [], _, _ => []
  | a :: post, pre, preCut =>
      kidsUOne maxNext sz ws a (Nat.lor preCut (ncuts false post)) (pre.reverse ++ post) ++
      uKids maxNext sz ws post (a :: pre) (Nat.lor preCut (nsep false a))

def kidsL (u : Bool) (k1 : ℕ) (ws : List ℕ) : List (Bool × List ℕ) :=
  let sz := len ws
  let cap := Nat.succ (Nat.succ k1)
  if !u || Nat.beq sz cap then
    if Nat.beq (ncuts false ws) M60 then outerKids false (Nat.succ k1) sz ws ws [] 0 else []
  else
    outerKids true (Nat.succ k1) sz ws ws [] 0 ++ uKids (Nat.succ k1) sz ws ws [] 0

lemma mem_ite_nil {α : Type} {p : α} {c : Bool} {l : List α} (h : p ∈ if c then l else []) : p ∈ l := by
  cases c <;> simp_all

lemma ite_any {α : Type} (c : Bool) (t : List α) (f : α → Bool) :
    (if c = true then t.any f else false) = (if c then t else []).any f := by
  cases c <;> simp

lemma ite_nest {α : Type} (c1 c2 : Bool) (t : List α) :
    (if c1 = true then if c2 = true then t else [] else []) = (if c1 && c2 then t else []) := by
  cases c1 <;> cases c2 <;> rfl

theorem bOne_eq (d : Bool) (maxNext sz : ℕ) (next1 next0 : List ℕ → Bool) (ws : List ℕ)
    (a b sa sb base : ℕ) (pre mid post : List ℕ) (w : ℕ) :
    bOne d maxNext sz next1 next0 ws a b sa sb base pre mid post w =
      (kidsBOne d maxNext sz ws a b sa sb base (rOf pre mid post) w).any
        (fun p => bif p.1 then next1 p.2 else next0 p.2) := by
  unfold bOne kidsBOne
  simp only [brec, frc_eq, revK_eq, insK_eq, orB_eq, callChk_eq, rOf]
  cases isFresh w ws
  · rfl
  · simp only [↓reduceIte, List.any_append, ite_any, ite_nest, Bool.or_assoc]

theorem bPair_eq (d : Bool) (maxNext sz : ℕ) (next1 next0 : List ℕ → Bool) (ws : List ℕ)
    (a b sa sb base : ℕ) (pre mid post : List ℕ) :
    bPair d maxNext sz next1 next0 ws a b sa sb base pre mid post =
      ((kidsBOne d maxNext sz ws a b sa sb base (rOf pre mid post) (Nat.land a b) ++
        kidsBOne d maxNext sz ws a b sa sb base (rOf pre mid post) (Nat.lor a b)).any
          (fun p => bif p.1 then next1 p.2 else next0 p.2)) := by
  unfold bPair
  rw [orB_eq, List.any_append, bOne_eq, bOne_eq]

theorem innerAux_eq (d : Bool) (maxNext sz : ℕ) (next1 next0 : List ℕ → Bool) (ws : List ℕ)
    (a sa : ℕ) (pre : List ℕ) (preCut : ℕ) :
    ∀ post mid midCut,
      innerAux d (bPair d maxNext sz next1 next0 ws) a sa pre preCut post mid midCut =
        (innerKids d maxNext sz ws a sa pre preCut post mid midCut).any
          (fun p => bif p.1 then next1 p.2 else next0 p.2) := by
  intro post; induction post with
  | nil => intro _ _; rfl
  | cons b post ih =>
    intro mid midCut
    change Bool.rec (motive := fun _ => Bool)
      (innerAux d (bPair d maxNext sz next1 next0 ws) a sa pre preCut post (b :: mid) (Nat.lor midCut (nsep d b))) true
      (bPair d maxNext sz next1 next0 ws a b sa (nsep d b) (Nat.lor (Nat.lor preCut midCut) (ncuts d post)) pre mid post) = _
    rw [brec, ih, bPair_eq]; simp only [innerKids, List.any_append, List.append_assoc]
    cases (kidsBOne d maxNext sz ws a b sa (nsep d b) (Nat.lor (Nat.lor preCut midCut) (ncuts d post)) (rOf pre mid post) (Nat.land a b)).any (fun p => bif p.1 then next1 p.2 else next0 p.2) <;>
    cases (kidsBOne d maxNext sz ws a b sa (nsep d b) (Nat.lor (Nat.lor preCut midCut) (ncuts d post)) (rOf pre mid post) (Nat.lor a b)).any (fun p => bif p.1 then next1 p.2 else next0 p.2) <;> simp

theorem outerAux_eq (d : Bool) (maxNext sz : ℕ) (next1 next0 : List ℕ → Bool) (ws : List ℕ) :
    ∀ rem pre preCut,
      outerAux d (bPair d maxNext sz next1 next0 ws) rem pre preCut =
        (outerKids d maxNext sz ws rem pre preCut).any
          (fun p => bif p.1 then next1 p.2 else next0 p.2) := by
  intro rem; induction rem with
  | nil => intro _ _; rfl
  | cons a rest ih =>
    intro pre preCut
    change Bool.rec (motive := fun _ => Bool)
      (outerAux d (bPair d maxNext sz next1 next0 ws) rest (a :: pre) (Nat.lor preCut (nsep d a))) true
      (innerAux d (bPair d maxNext sz next1 next0 ws) a (nsep d a) pre preCut rest [] 0) = _
    rw [brec, ih, innerAux_eq]; simp only [outerKids, List.any_append]
    cases (innerKids d maxNext sz ws a (nsep d a) pre preCut rest [] 0).any (fun p => bif p.1 then next1 p.2 else next0 p.2) <;> simp

theorem uOne_eq (maxNext sz : ℕ) (next0 : List ℕ → Bool) (ws : List ℕ)
    (a base : ℕ) (pre post : List ℕ) :
    uOne maxNext sz next0 ws a base pre post =
      (kidsUOne maxNext sz ws a base (pre.reverse ++ post)).any (fun p => next0 p.2) := by
  unfold uOne kidsUOne
  simp only [brec, frc_eq, revK_eq, insK_eq, orB_eq, call_eq]
  cases isFresh (nneg a) ws
  · simp
  · simp only [↓reduceIte, List.any_append]
    cases Nat.ble sz maxNext <;> cases Nat.beq (Nat.lor (nsep false (nneg a)) base) M60 <;>
    cases Nat.ble (Nat.succ sz) maxNext <;> cases Nat.beq (Nat.lor (Nat.lor (nsep false (nneg a)) base) (nsep false a)) M60 <;> simp

theorem uAux_eq (maxNext sz : ℕ) (next0 : List ℕ → Bool) (ws : List ℕ) :
    ∀ rem pre preCut,
      uAux maxNext sz next0 ws rem pre preCut =
        (uKids maxNext sz ws rem pre preCut).any (fun p => next0 p.2) := by
  intro rem; induction rem with
  | nil => intro _ _; rfl
  | cons a post ih =>
    intro pre preCut
    change Bool.rec (motive := fun _ => Bool)
      (uAux maxNext sz next0 ws post (a :: pre) (Nat.lor preCut (nsep false a))) true
      (uOne maxNext sz next0 ws a (Nat.lor preCut (ncuts false post)) pre post) = _
    rw [brec, ih, uOne_eq]; simp only [uKids, List.any_append]
    cases (kidsUOne maxNext sz ws a (Nat.lor preCut (ncuts false post)) (pre.reverse ++ post)).any (fun p => next0 p.2) <;> simp

lemma kidsUOne_false_fst (maxNext sz : ℕ) (ws : List ℕ) (a base : ℕ) (r : List ℕ) :
    ∀ p ∈ kidsUOne maxNext sz ws a base r, p.1 = false := by
  intro p hp; unfold kidsUOne at hp
  cases hfr : isFresh (nneg a) ws
  · simp [hfr] at hp
  · simp only [hfr, ↓reduceIte, List.mem_append] at hp
    rcases hp with h | h
    · exact (by simpa using mem_ite_nil h : p = (false, ins (nneg a) r)) ▸ rfl
    · exact (by simpa using mem_ite_nil h : p = (false, ins (nneg a) (ins a r))) ▸ rfl

lemma uKids_false_fst (maxNext sz : ℕ) (ws : List ℕ) :
    ∀ rem pre preCut p, p ∈ uKids maxNext sz ws rem pre preCut → p.1 = false := by
  intro rem; induction rem with
  | nil => intro _ _ p hp; simp [uKids] at hp
  | cons a post ih =>
    intro pre preCut p hp
    simp only [uKids, List.mem_append] at hp
    rcases hp with h | h
    · exact kidsUOne_false_fst _ _ _ _ _ _ p h
    · exact ih _ _ p h

lemma uKids_false (maxNext sz : ℕ) (ws : List ℕ) (next1 next0 : List ℕ → Bool)
    (rem pre : List ℕ) (preCut : ℕ) :
    (uKids maxNext sz ws rem pre preCut).any (fun p => next0 p.2) =
      (uKids maxNext sz ws rem pre preCut).any (fun p => bif p.1 then next1 p.2 else next0 p.2) := by
  rw [Bool.eq_iff_iff, List.any_eq_true, List.any_eq_true]
  constructor
  · rintro ⟨p, hp, hval⟩
    refine ⟨p, hp, ?_⟩
    rw [uKids_false_fst _ _ _ _ _ _ p hp]; exact hval
  · rintro ⟨p, hp, hval⟩
    refine ⟨p, hp, ?_⟩
    rw [uKids_false_fst _ _ _ _ _ _ p hp] at hval; exact hval

lemma keepChk_false_fst (chkT chkS : Bool) (c : List ℕ) :
    ∀ p ∈ keepChk false chkT chkS c, p.1 = false := by
  intro p hp; unfold keepChk at hp; simp at hp; subst hp; rfl

lemma kidsBOne_false_fst (maxNext sz : ℕ) (ws : List ℕ) (a b sa sb base : ℕ) (r : List ℕ) (w : ℕ) :
    ∀ p ∈ kidsBOne false maxNext sz ws a b sa sb base r w, p.1 = false := by
  intro p hp; unfold kidsBOne at hp
  cases hfr : isFresh w ws
  · simp [hfr] at hp
  · simp only [hfr, ↓reduceIte, List.mem_append] at hp
    rcases hp with ((h | h) | h) | h
    · exact keepChk_false_fst _ _ _ p (mem_ite_nil h)
    · exact keepChk_false_fst _ _ _ p (mem_ite_nil h)
    · exact keepChk_false_fst _ _ _ p (mem_ite_nil h)
    · exact keepChk_false_fst _ _ _ p (mem_ite_nil h)

lemma innerKids_false_fst (maxNext sz : ℕ) (ws : List ℕ) (a sa : ℕ) (pre : List ℕ) (preCut : ℕ) :
    ∀ post mid midCut p, p ∈ innerKids false maxNext sz ws a sa pre preCut post mid midCut → p.1 = false := by
  intro post; induction post with
  | nil => intro _ _ p hp; simp [innerKids] at hp
  | cons b post ih =>
    intro mid midCut p hp
    simp only [innerKids, List.mem_append] at hp
    rcases hp with (h | h) | h
    · exact kidsBOne_false_fst _ _ _ _ _ _ _ _ _ _ p h
    · exact kidsBOne_false_fst _ _ _ _ _ _ _ _ _ _ p h
    · exact ih _ _ p h

lemma outerKids_false_fst (maxNext sz : ℕ) (ws : List ℕ) :
    ∀ rem pre preCut p, p ∈ outerKids false maxNext sz ws rem pre preCut → p.1 = false := by
  intro rem; induction rem with
  | nil => intro _ _ p hp; simp [outerKids] at hp
  | cons a rest ih =>
    intro pre preCut p hp
    simp only [outerKids, List.mem_append] at hp
    rcases hp with h | h
    · exact innerKids_false_fst _ _ _ _ _ _ _ _ _ _ p h
    · exact ih _ _ p h

lemma outerKids_false_any (maxNext sz : ℕ) (ws : List ℕ) (next1 next0 : List ℕ → Bool)
    (rem pre : List ℕ) (preCut : ℕ) :
    (outerKids false maxNext sz ws rem pre preCut).any (fun p => next0 p.2) =
      (outerKids false maxNext sz ws rem pre preCut).any (fun p => bif p.1 then next1 p.2 else next0 p.2) := by
  rw [Bool.eq_iff_iff, List.any_eq_true, List.any_eq_true]
  constructor
  · rintro ⟨p, hp, hval⟩
    refine ⟨p, hp, ?_⟩
    rw [outerKids_false_fst _ _ _ _ _ _ p hp]; exact hval
  · rintro ⟨p, hp, hval⟩
    refine ⟨p, hp, ?_⟩
    rw [outerKids_false_fst _ _ _ _ _ _ p hp] at hval; exact hval

theorem stepF_eq (u : Bool) (k1 : ℕ) (next1 next0 : List ℕ → Bool) (ws : List ℕ) :
    stepF u k1 next1 next0 ws = ((ws == [M60]) || (kidsL u k1 ws).any (fun p => bif p.1 then next1 p.2 else next0 p.2)) := by
  unfold stepF kidsL bScan uScan
  rw [orB_eq, isGoal_eq]
  congr 1
  simp only [brec, orB_eq, outerAux_eq, uAux_eq]
  cases u <;> cases Nat.beq (len ws) (Nat.succ (Nat.succ k1)) <;>
    cases Nat.beq (ncuts false ws) M60
  · rfl
  · simp only [Bool.not_false, Bool.true_or, ↓reduceIte, Bool.cond_self]; exact outerKids_false_any _ _ _ _ _ _ _ _
  · rfl
  · simp only [Bool.not_false, Bool.true_or, ↓reduceIte, Bool.cond_self]; exact outerKids_false_any _ _ _ _ _ _ _ _
  · simp only [Bool.not_true, Bool.false_or, Bool.false_eq_true, ↓reduceIte, List.any_append]
    congr 1; exact uKids_false _ _ _ _ _ _ _ _
  · simp only [Bool.not_true, Bool.false_or, Bool.false_eq_true, ↓reduceIte, List.any_append]
    congr 1; exact uKids_false _ _ _ _ _ _ _ _
  · rfl
  · simp only [Bool.not_true, Bool.false_or, ↓reduceIte, Bool.cond_self]; exact outerKids_false_any _ _ _ _ _ _ _ _

lemma bopP_sep (r : ℕ) (_hr : r < P) (a b z : ℕ) (hz : z ∈ bopP a b)
    (hd : z.testBit r ≠ z.testBit (P + r)) :
    a.testBit r ≠ a.testBit (P + r) ∨ b.testBit r ≠ b.testBit (P + r) := by
  simp only [bopP, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz.1 with rfl | rfl <;> revert hd <;>
    simp only [Nat.testBit_land, Nat.testBit_lor] <;>
    cases a.testBit r <;> cases a.testBit (P + r) <;> cases b.testBit r <;> cases b.testBit (P + r) <;> simp

lemma uopP_sep (r : ℕ) (hr : r < P) (a z : ℕ) (hz : z ∈ uopP a)
    (hd : z.testBit r ≠ z.testBit (P + r)) : a.testBit r ≠ a.testBit (P + r) := by
  simp only [uopP, Finset.mem_filter, Finset.mem_singleton] at hz
  rcases hz with ⟨rfl, _⟩
  have hr1 : r < 2 * P := by omega
  have hr2 : P + r < 2 * P := by omega
  revert hd; simp only [Nat.testBit_xor, testBit_M2, hr1, hr2, decide_true]
  cases a.testBit r <;> cases a.testBit (P + r) <;> simp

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

lemma ncuts1_of_live {k : ℕ} {u : Bool} {ws : List ℕ} (h : live bopP uopP M60 k u ws.toFinset) :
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

lemma ncuts0_of_live {k : ℕ} {u : Bool} {ws : List ℕ} (hn : ws.Nodup)
    (h : live bopP uopP M60 k u ws.toFinset) (hc : u = false ∨ ws.length = k + 1) :
    ncuts false ws = M60 := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [testBit_ncuts, testBit_M60]
  by_cases hr : r < P
  · simp only [hr, decide_true, List.any_eq_true]
    have hgd : M60.testBit r = true ∧ M60.testBit (P + r) = false := by rw [testBit_M60, testBit_M60]; simp [hr]
    rcases hc with rfl | hc
    · obtain ⟨w, hw, hd⟩ := live_separates0 (fun w => w.testBit r = true ∧ w.testBit (P + r) = false)
        hgd (bopP_mon r) h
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

theorem live_slack1_split : ∀ k u (s : Finset ℕ), live bopP uopP M60 k u s → s.card = k →
    ∃ R S : Finset ℕ, R ⊆ s ∧ S ⊆ s ∧ Disjoint R S ∧
      ∀ r < P, (∃ w ∈ R, (nsep0 w).testBit r = true) ∨ (∃ w ∈ S, (nsepA w).testBit r = true) := by
  intro k; induction k with
  | zero => intro _ s h hc; change s = {M60} at h; simp [h] at hc
  | succ k ih =>
    intro u s h hc
    have hgd : ∀ r < P, M60.testBit r = true ∧ M60.testBit (P + r) = false := fun r hr => by
      rw [testBit_M60, testBit_M60]; simp [hr]
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, hout, rest, rfl, tail⟩ | ⟨_, a, ha, z, hz, hout, rest, rfl, tail⟩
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
        obtain ⟨R', S', hR', hS', hdisj, hcov⟩ := ih u (insert z rest) tail ht_eq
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
        simp only [uopP, Finset.mem_filter, Finset.mem_singleton] at hz; exact hz.1
      refine ⟨rest, {a}, fun u hu => by simp [hu], by simp, Finset.disjoint_singleton_right.mpr ha_nr, fun r hr => ?_⟩
      obtain ⟨w, hw, hd⟩ := live_tight (fun w => w.testBit r = true ∧ w.testBit (P + r) = false) (hgd r hr) (bopP_mon r) tail ht_eq
      rcases Finset.mem_insert.mp hw with rfl | hw'
      · right; refine ⟨a, by simp, ?_⟩
        rw [testBit_nsepA]; have hr1 : r < 2 * P := by omega
        have hr2 : P + r < 2 * P := by omega
        have hxor := congrArg (fun n => n.testBit r) hzeq
        have hxor2 := congrArg (fun n => n.testBit (P + r)) hzeq
        rw [Nat.testBit_xor, testBit_M2] at hxor hxor2
        simp only [hr1, hr2, decide_true, Bool.true_xor] at hxor hxor2
        rw [hxor] at hd; rw [hxor2] at hd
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
    · simp only [hr, decide_false]; have ⟨h1, h2⟩ := hhi r (Nat.le_of_not_lt hr); simp [h1, h2]
  | cons w rest ih =>
    intro hn R S r0 sA hR hS hdisj hcov hhi
    have hne_nr : w ∉ rest := (List.nodup_cons.mp hn).1
    have hrest_nd : rest.Nodup := (List.nodup_cons.mp hn).2
    have hsub_er : ∀ (T : Finset ℕ), T ⊆ (w :: rest).toFinset → T.erase w ⊆ rest.toFinset := by
      intro T hT u hu
      have hu' := Finset.mem_erase.mp hu
      exact List.mem_toFinset.mpr ((List.mem_cons.mp (List.mem_toFinset.mp (hT hu'.2))).resolve_left hu'.1)
    have hhi_r1 : ∀ r, P ≤ r → (Nat.lor r0 (nsep0 w)).testBit r = false ∧ sA.testBit r = false := by
      intro r hr; refine ⟨?_, (hhi r hr).2⟩
      rw [lor_eq, Nat.testBit_lor, (hhi r hr).1, testBit_nsep0]
      have : ¬ r < P := by omega
      simp [this]
    have hhi_s1 : ∀ r, P ≤ r → r0.testBit r = false ∧ (Nat.lor sA (nsepA w)).testBit r = false := by
      intro r hr; refine ⟨(hhi r hr).1, ?_⟩
      rw [lor_eq, Nat.testBit_lor, (hhi r hr).2, testBit_nsepA]
      have : ¬ r < P := by omega
      simp [this]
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
    dsimp only [disjPairGo]
    rw [frcT_eq, frcT_eq, frcT_eq, brec, frc_eq, frc_eq]
    by_cases hdone : Nat.beq (Nat.lor r0 sA) M60 = true
    · simp only [hdone, ↓reduceIte]
    · simp only [hdone, Bool.false_eq_true, ↓reduceIte]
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

lemma disjPair_of_live {k : ℕ} {u : Bool} {ws : List ℕ} (hn : ws.Nodup)
    (h : live bopP uopP M60 k u ws.toFinset) (hc : ws.length = k) : disjPair ws = true := by
  unfold disjPair; rw [brec]
  by_cases h0 : Nat.beq (ncuts false ws) M60 = true
  · simp only [h0, ↓reduceIte]
  · simp only [h0, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨R, S, hR, hS, hdisj, hcov⟩ := live_slack1_split k u ws.toFinset h (by rw [List.toFinset_card_of_nodup hn, hc])
    exact disjPairGo_of_split ws hn R S 0 0 hR hS hdisj (fun r hr => Or.inr (Or.inr (hcov r hr))) (fun _ _ => ⟨by simp, by simp⟩)

lemma hNGOAL_inv (x : ℕ) (hx : M2 ^^^ x = M60) : x = NGOAL := by
  rw [← hNGOAL_def, ← hx, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]

lemma reach1_complete {u : Bool} {ws : List ℕ} (hn : ws.Nodup)
    (h : live bopP uopP M60 1 u ws.toFinset) : reach1 u ws = true := by
  rcases h with h0 | ⟨a, ha, b, hb, hab, z, hz, hout, rest, hs, tail⟩ | ⟨rfl, a, ha, z, hz, hout, rest, hs, tail⟩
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
    simp only [uopP, Finset.mem_filter, Finset.mem_singleton] at hz
    have hae : a = NGOAL := hNGOAL_inv a hz.1.symm
    subst hae
    have := singleton_list hn hs'; subst this; simp [reach1, orB_eq]

lemma mem_innerKids_app {d : Bool} {maxNext sz a b : ℕ} {ws pre : List ℕ} {preCut : ℕ} :
    ∀ (l1 acc : List ℕ) (accCut : ℕ) (post : List ℕ) (c : Bool × List ℕ),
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
    ∀ (l0 acc : List ℕ) (accCut : ℕ) (l1 post : List ℕ) (c : Bool × List ℕ),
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

lemma mem_uKids_app {maxNext sz a : ℕ} {ws : List ℕ} :
    ∀ (l0 acc : List ℕ) (accCut : ℕ) (post : List ℕ) (c : Bool × List ℕ),
      c ∈ kidsUOne maxNext sz ws a (Nat.lor (Nat.lor accCut (ncuts false l0)) (ncuts false post))
            ((l0.reverse ++ acc).reverse ++ post) →
      c ∈ uKids maxNext sz ws (l0 ++ (a :: post)) acc accCut := by
  intro l0; induction l0 with
  | nil =>
    intro acc accCut post c hc
    simp only [List.nil_append, uKids, List.mem_append, List.reverse_nil, ncuts_nil, lor_eq, Nat.or_zero] at hc ⊢
    exact Or.inl hc
  | cons y ys ih =>
    intro acc accCut post c hc
    simp only [List.cons_append, uKids, List.mem_append]; right
    apply ih (y :: acc) (Nat.lor accCut (nsep false y)) post c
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
  have hb0 : Nat.beq w 0 = false := by
    cases h : Nat.beq w 0
    · rfl
    · exact absurd (Nat.beq_eq.mp h) h0
  have hb1 : Nat.beq w M2 = false := by
    cases h : Nat.beq w M2
    · rfl
    · exact absurd (Nat.beq_eq.mp h) h1
  have hbm : ws.contains w = false := by
    cases h : ws.contains w
    · rfl
    · exact absurd (List.contains_iff_mem.mp h) hm
  unfold isFresh; rw [hb0, hb1, memN_eq, hbm]

lemma ncuts_ins (d : Bool) (w : ℕ) (l : List ℕ) : ncuts d (ins w l) = nsep d w ||| ncuts d l := by
  apply Nat.eq_of_testBit_eq; intro r
  simp only [Nat.testBit_lor, testBit_ncuts]
  cases ncuts_w : (nsep d w).testBit r
  · rw [Bool.false_or, Bool.eq_iff_iff]
    simp only [List.any_eq_true, mem_ins]
    constructor
    · rintro ⟨x, hx, hxr⟩; rcases hx with rfl | hx
      · simp [ncuts_w] at hxr
      · exact ⟨x, hx, hxr⟩
    · rintro ⟨x, hx, hxr⟩; exact ⟨x, Or.inr hx, hxr⟩
  · simp only [Bool.true_or]
    rw [List.any_eq_true]; exact ⟨w, by simp [mem_ins], ncuts_w⟩

lemma step_kidsL {k : ℕ} {u : Bool} {ws : List ℕ} (hn : ws.Nodup)
    (h : live bopP uopP M60 (k + 2) u ws.toFinset) (hne : ws ≠ [M60]) :
    ∃ p ∈ kidsL u (k + 1) ws, p.2.Nodup ∧ live bopP uopP M60 (k + 1) p.1 p.2.toFinset := by
  have h1 := first_live h
  rcases h1 with h0 | ⟨a, ha, b, hb, hab, z, hz, hout, rest, hs, tail⟩ | ⟨rfl, a, ha, z, hz, hout, rest, hs, tail⟩
  · exfalso; exact hne (singleton_list hn h0)
  · have go : ∀ {d : Bool} {a b : ℕ} {l0 l1 post : List ℕ},
        ws = l0 ++ (a :: (l1 ++ (b :: post))) →
        ws.toFinset = insert a (insert b rest) →
        z ∈ bopP a b →
        (∀ c : List ℕ, c.Nodup → c.toFinset = insert z rest → ncuts d c = M60) →
        (d = true → u = true) →
        (d = true ∨ u = false ∨ rest.card = k + 1) →
        ∃ p ∈ outerKids d (k + 2) ws.length ws ws [] 0,
          p.2.Nodup ∧ live bopP uopP M60 (k + 1) p.1 p.2.toFinset := by
      intro d a b l0 l1 post hws hs' hz' hcut_fn hud hd_ok
      have hzprop := (Finset.mem_filter.mp hz').2
      have hzr : z ∉ rest := fun hm => hout (by rw [hs']; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
      have htcard := live_card tail
      rw [Finset.card_insert_of_notMem hzr] at htcard
      have hle : ws.length ≤ k + 3 := by
        rw [← List.toFinset_card_of_nodup hn, hs']
        have h1 := Finset.card_insert_le a (insert b rest)
        have h2 := Finset.card_insert_le b rest
        omega
      have hfr : isFresh z ws = true := isFresh_true hzprop.1 hzprop.2 (fun hm => hout (List.mem_toFinset.mpr hm))
      let r := l0 ++ (l1 ++ post)
      have hperm : ws.Perm (a :: (b :: r)) := by
        rw [hws]
        have h1 : (l0 ++ (a :: (l1 ++ (b :: post)))).Perm (a :: (l0 ++ (l1 ++ (b :: post)))) := List.perm_middle
        have h2 : (l0 ++ (l1 ++ (b :: post))).Perm (b :: (l0 ++ (l1 ++ post))) := by
          simp only [← List.append_assoc]; exact List.perm_middle
        exact h1.trans (h2.cons a)
      have habr := hperm.nodup_iff.mp hn
      have ha_nr : a ∉ r := fun hm => (List.nodup_cons.mp habr).1 (by simp [hm])
      have hb_nr : b ∉ r := (List.nodup_cons.mp (List.nodup_cons.mp habr).2).1
      have hr_nd : r.Nodup := (List.nodup_cons.mp (List.nodup_cons.mp habr).2).2
      have hr_len : ws.length = r.length + 2 := by simpa using hperm.length_eq
      have hbase_cut : Nat.lor (Nat.lor (Nat.lor 0 (ncuts d l0)) (ncuts d l1)) (ncuts d post) = ncuts d r := by
        simp [r, ncuts_append, lor_eq, Nat.or_assoc]
      have hab_ne : a ≠ b := fun h => (List.nodup_cons.mp habr).1 (by simp [h])
      have henne : ∀ v, v ∈ r ↔ v ∈ rest ∧ v ≠ a ∧ v ≠ b := by
        intro v
        have hbase : ws.toFinset = insert a (insert b r.toFinset) := by ext x; simp [hperm.mem_iff]
        have he : (v ∈ insert a (insert b r.toFinset)) ↔ v ∈ insert a (insert b rest) := by rw [← hbase, ← hs']
        simp only [Finset.mem_insert, List.mem_toFinset] at he
        constructor
        · intro hv
          have hna : v ≠ a := fun h => ha_nr (h ▸ hv)
          have hnb : v ≠ b := fun h => hb_nr (h ▸ hv)
          rcases he.mp (Or.inr (Or.inr hv)) with h1 | h2 | hr
          · exact absurd h1 hna
          · exact absurd h2 hnb
          · exact ⟨hr, hna, hnb⟩
        · rintro ⟨hv, hna, hnb⟩
          rcases he.mpr (Or.inr (Or.inr hv)) with h1 | h2 | hr
          · exact absurd h1 hna
          · exact absurd h2 hnb
          · exact hr
      have hchoose : ∃ kept : List ℕ, kept.Nodup ∧ kept.toFinset = rest ∧
          (kept = r ∨ (ws.length ≤ k + 2 ∧ kept = ins a r) ∨
           (ws.length ≤ k + 2 ∧ kept = ins b r) ∨ (ws.length + 1 ≤ k + 2 ∧ kept = ins a (ins b r))) := by
        by_cases ha' : a ∈ rest <;> by_cases hb' : b ∈ rest
        · have hnd1 := ins_nodup hb_nr hr_nd
          have ha_n2 : a ∉ ins b r := by simp [mem_ins, hab_ne, ha_nr]
          have hnd2 := ins_nodup ha_n2 hnd1
          have hfs : (ins a (ins b r)).toFinset = rest := by
            ext v; simp [ins_toFinset, henne]; by_cases h1 : v = a <;> by_cases h2 : v = b <;> simp_all
          have hrcard : rest.card = r.length + 2 := by rw [← hfs, List.toFinset_card_of_nodup hnd2, ins_length, ins_length]
          exact ⟨ins a (ins b r), hnd2, hfs, Or.inr (Or.inr (Or.inr ⟨by omega, rfl⟩))⟩
        · have hnd := ins_nodup ha_nr hr_nd
          have hfs : (ins a r).toFinset = rest := by
            ext v; simp [ins_toFinset, henne]; by_cases h1 : v = a <;> by_cases h2 : v = b <;> simp_all
          have hrcard : rest.card = r.length + 1 := by rw [← hfs, List.toFinset_card_of_nodup hnd, ins_length]
          exact ⟨ins a r, hnd, hfs, Or.inr (Or.inl ⟨by omega, rfl⟩)⟩
        · have hnd := ins_nodup hb_nr hr_nd
          have hfs : (ins b r).toFinset = rest := by
            ext v; simp [ins_toFinset, henne]; by_cases h1 : v = a <;> by_cases h2 : v = b <;> simp_all
          have hrcard : rest.card = r.length + 1 := by rw [← hfs, List.toFinset_card_of_nodup hnd, ins_length]
          exact ⟨ins b r, hnd, hfs, Or.inr (Or.inr (Or.inl ⟨by omega, rfl⟩))⟩
        · exact ⟨r, hr_nd, by ext v; simp [henne]; by_cases h1 : v = a <;> by_cases h2 : v = b <;> simp_all, Or.inl rfl⟩
      obtain ⟨kept, hnk, hfk, hform⟩ := hchoose
      have hz_nk : z ∉ kept := fun hm => hzr (hfk ▸ List.mem_toFinset.mpr hm)
      let c := ins z kept
      have hnc : c.Nodup := ins_nodup hz_nk hnk
      have hfc : c.toFinset = insert z rest := by rw [ins_toFinset, hfk]
      have hlive_c : live bopP uopP M60 (k + 1) u c.toFinset := hfc ▸ tail
      have hcut : ncuts d c = M60 := hcut_fn c hnc hfc
      have hlive0_chk : ∀ chkT : Bool, (d = true → chkT = true → c.length = k + 2) →
          live bopP uopP M60 (k + 1) (if !d || chkT then false else u) c.toFinset := by
        intro chkT hT
        cases d
        · simp only [Bool.not_false, Bool.true_or, ↓reduceIte]
          rcases hd_ok with h1 | rfl | hrc
          · cases h1
          · exact hlive_c
          · have hc_card : c.toFinset.card = k + 2 := by rw [hfc, Finset.card_insert_of_notMem hzr]; omega
            exact live_tight_u0 hlive_c hc_card
        · cases chkT
          · simp; exact hlive_c
          · simp only [Bool.not_true, Bool.false_or, ↓reduceIte]
            have hcl : c.length = k + 2 := hT rfl rfl
            have hc_card : c.toFinset.card = k + 2 := by rw [List.toFinset_card_of_nodup hnc, hcl]
            exact live_tight_u0 hlive_c hc_card
      have hmem_chk : ∀ chkT chkS : Bool,
          (d = true → chkT = true → c.length = k + 2) →
          (d = true → chkS = true → c.length = k + 1) →
          ∃ p ∈ keepChk d chkT chkS c, p.2 = c ∧
            live bopP uopP M60 (k + 1) p.1 p.2.toFinset := by
        intro chkT chkS hT hS
        unfold keepChk
        cases d
        · exact ⟨(false, c), by simp, rfl, hlive0_chk chkT hT⟩
        · have hu1 : u = true := hud rfl
          subst hu1
          cases chkT
          · simp only [Bool.not_true, ↓reduceIte, Bool.false_eq_true]
            cases chkS
            · exact ⟨(true, c), by simp, rfl, hlive_c⟩
            · have hd := disjPair_of_live hnc hlive_c (hS rfl rfl)
              exact ⟨(true, c), by simp [hd], rfl, hlive_c⟩
          · have hcl : c.length = k + 2 := hT rfl rfl
            have h0 := ncuts0_of_live hnc hlive_c (Or.inr hcl)
            refine ⟨(false, c), by simp [h0], rfl, ?_⟩
            simpa using hlive0_chk true hT
      have hbin : ∃ p ∈ kidsBOne d (k + 2) ws.length ws a b (nsep d a) (nsep d b) (ncuts d r) r z,
          p.2 = c ∧ live bopP uopP M60 (k + 1) p.1 p.2.toFinset := by
        unfold kidsBOne; simp only [hfr, ↓reduceIte]
        rcases hform with rfl | ⟨hkeep, rfl⟩ | ⟨hkeep, rfl⟩ | ⟨hkeep, rfl⟩
        · have hq : nsep d z ||| ncuts d r = M60 := by simpa [c, ncuts_ins] using hcut
          have hcond : (Nat.ble (Nat.sub ws.length 1) (k + 2) && Nat.beq (Nat.lor (nsep d z) (ncuts d r)) M60) = true := by
            simp [Nat.ble_eq, Nat.beq_eq, lor_eq, hle, hq]
          obtain ⟨p, hp, hpe, hpl⟩ := hmem_chk false (Nat.beq ws.length (k + 2)) (by simp)
            (fun _ h => by have heq : ws.length = k + 2 := Nat.beq_eq.mp h; simp [c, ins_length]; omega)
          refine ⟨p, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ ?_)), hpe, hpl⟩
          simp only [hcond, ↓reduceIte]; exact hp
        · have hq : (nsep d z ||| ncuts d r) ||| nsep d a = M60 := by
            have hc' : nsep d z ||| (nsep d a ||| ncuts d r) = M60 := by simpa [c, ncuts_ins] using hcut
            rw [← hc']; apply Nat.eq_of_testBit_eq; intro i
            simp only [Nat.testBit_lor]; cases (nsep d z).testBit i <;> cases (ncuts d r).testBit i <;> cases (nsep d a).testBit i <;> rfl
          have hcond : (Nat.ble ws.length (k + 2) && Nat.beq (Nat.lor (Nat.lor (nsep d z) (ncuts d r)) (nsep d a)) M60) = true := by
            simp [Nat.ble_eq, Nat.beq_eq, lor_eq, hkeep, hq]
          obtain ⟨p, hp, hpe, hpl⟩ := hmem_chk (Nat.beq ws.length (k + 2)) (Nat.beq (Nat.succ ws.length) (k + 2))
            (fun _ h => by have heq : ws.length = k + 2 := Nat.beq_eq.mp h; simp [c, ins_length]; omega)
            (fun _ h => by have heq : ws.length + 1 = k + 2 := Nat.beq_eq.mp h; simp [c, ins_length]; omega)
          refine ⟨p, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ ?_)), hpe, hpl⟩
          simp only [hcond, ↓reduceIte]; exact hp
        · have hq : (nsep d z ||| ncuts d r) ||| nsep d b = M60 := by
            have hc' : nsep d z ||| (nsep d b ||| ncuts d r) = M60 := by simpa [c, ncuts_ins] using hcut
            rw [← hc']; apply Nat.eq_of_testBit_eq; intro i
            simp only [Nat.testBit_lor]; cases (nsep d z).testBit i <;> cases (ncuts d r).testBit i <;> cases (nsep d b).testBit i <;> rfl
          have hcond : (Nat.ble ws.length (k + 2) && Nat.beq (Nat.lor (Nat.lor (nsep d z) (ncuts d r)) (nsep d b)) M60) = true := by
            simp [Nat.ble_eq, Nat.beq_eq, lor_eq, hkeep, hq]
          obtain ⟨p, hp, hpe, hpl⟩ := hmem_chk (Nat.beq ws.length (k + 2)) (Nat.beq (Nat.succ ws.length) (k + 2))
            (fun _ h => by have heq : ws.length = k + 2 := Nat.beq_eq.mp h; simp [c, ins_length]; omega)
            (fun _ h => by have heq : ws.length + 1 = k + 2 := Nat.beq_eq.mp h; simp [c, ins_length]; omega)
          refine ⟨p, List.mem_append_left _ (List.mem_append_right _ ?_), hpe, hpl⟩
          simp only [hcond, ↓reduceIte]; exact hp
        · have hcond : Nat.ble (Nat.succ ws.length) (k + 2) = true := Nat.ble_eq.mpr hkeep
          obtain ⟨p, hp, hpe, hpl⟩ := hmem_chk (Nat.beq (Nat.succ ws.length) (k + 2)) (Nat.beq (Nat.succ (Nat.succ ws.length)) (k + 2))
            (fun _ h => by have heq : ws.length + 1 = k + 2 := Nat.beq_eq.mp h; simp [c, ins_length]; omega)
            (fun _ h => by have heq : ws.length + 2 = k + 2 := Nat.beq_eq.mp h; simp [c, ins_length]; omega)
          refine ⟨p, List.mem_append_right _ ?_, hpe, hpl⟩
          simp only [hcond, ↓reduceIte]; exact hp
      obtain ⟨p, hpbin, hpe, hpl⟩ := hbin
      have hmem : p ∈ outerKids d (k + 2) ws.length ws ws [] 0 := by
        have htmp : p ∈ outerKids d (k + 2) ws.length ws (l0 ++ (a :: (l1 ++ (b :: post)))) [] 0 := by
          apply mem_outerKids_app l0 [] 0 l1 post p
          have hrEq : rOf (l0.reverse ++ []) l1.reverse post = r := by simp [rOf, r]
          rw [hrEq, hbase_cut, land_eq, lor_eq]
          have hzop := (Finset.mem_filter.mp hz').1
          simp only [Finset.mem_insert, Finset.mem_singleton] at hzop
          rcases hzop with rfl | rfl
          · exact Or.inl hpbin
          · exact Or.inr hpbin
        rwa [← hws] at htmp
      exact ⟨p, hmem, hpe ▸ hnc, hpl⟩
    unfold kidsL; simp only [len_eq]
    split_ifs with htight hcut0
    · simp only [Bool.or_eq_true, Bool.not_eq_true', Nat.beq_eq] at htight
      have hrc_or : u = false ∨ rest.card = k + 1 := by
        rcases htight with rfl | hlen
        · exact Or.inl rfl
        · right
          have hzr : z ∉ rest := fun hm => hout (by rw [hs]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
          have htcard := live_card tail; rw [Finset.card_insert_of_notMem hzr] at htcard
          have hwc : ws.length ≤ rest.card + 2 := by
            rw [← List.toFinset_card_of_nodup hn, hs]
            have h1 := Finset.card_insert_le a (insert b rest)
            have h2 := Finset.card_insert_le b rest; omega
          omega
      have hcut_child : ∀ c : List ℕ, c.Nodup → c.toFinset = insert z rest → ncuts false c = M60 := by
        intro c hnc hfc
        have hlc : live bopP uopP M60 (k + 1) u c.toFinset := hfc ▸ tail
        rcases hrc_or with rfl | hrc
        · exact ncuts0_of_live hnc hlc (Or.inl rfl)
        · have hzr : z ∉ rest := fun hm => hout (by rw [hs]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
          have hcl : c.length = k + 2 := by rw [← List.toFinset_card_of_nodup hnc, hfc, Finset.card_insert_of_notMem hzr]; omega
          exact ncuts0_of_live hnc hlc (Or.inr hcl)
      obtain ⟨l0, l1, post, hws | hws⟩ := split_two (List.mem_toFinset.mp ha) (List.mem_toFinset.mp hb) hab
      · exact go hws hs hz hcut_child (by simp) (Or.inr hrc_or)
      · exact go hws (by rw [hs, Finset.insert_comm]) (bopP_comm a b ▸ hz) hcut_child (by simp) (Or.inr hrc_or)
    · exfalso
      simp only [Bool.or_eq_true, Bool.not_eq_true', Nat.beq_eq] at htight
      have h0 := ncuts0_of_live hn h htight; simp [h0] at hcut0
    · obtain ⟨l0, l1, post, hws | hws⟩ := split_two (List.mem_toFinset.mp ha) (List.mem_toFinset.mp hb) hab
      · obtain ⟨p, hp, hnp, hlp⟩ := go hws hs hz (fun _ _ hfc => ncuts1_of_live (hfc ▸ tail))
          (fun _ => by cases u <;> simp at htight; rfl) (Or.inl rfl)
        exact ⟨p, List.mem_append_left _ hp, hnp, hlp⟩
      · obtain ⟨p, hp, hnp, hlp⟩ := go hws (by rw [hs, Finset.insert_comm]) (bopP_comm a b ▸ hz) (fun _ _ hfc => ncuts1_of_live (hfc ▸ tail))
          (fun _ => by cases u <;> simp at htight; rfl) (Or.inl rfl)
        exact ⟨p, List.mem_append_left _ hp, hnp, hlp⟩
  · have hz_eq : z = M2 ^^^ a ∧ z ≠ 0 ∧ z ≠ M2 := by
      simpa [uopP] using hz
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
    have hbase_cut : Nat.lor (Nat.lor 0 (ncuts false l0)) (ncuts false post) = ncuts false r := by
      simp [r, ncuts_append, lor_eq]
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
    have hlive_c : live bopP uopP M60 (k + 1) false c.toFinset := hfc ▸ tail
    have hcut : ncuts false c = M60 := ncuts0_of_live hnc hlive_c (Or.inl rfl)
    have hun : (false, c) ∈ kidsUOne (k + 2) ws.length ws a (ncuts false r) r := by
      unfold kidsUOne; rw [nneg, xor_eq]
      simp only [hfr, ↓reduceIte, List.mem_append]
      rcases hform with rfl | ⟨hkeep, rfl⟩
      · have hq : nsep false (M2 ^^^ a) ||| ncuts false r = M60 := by simpa [c, ncuts_ins] using hcut
        left
        have hcond : (Nat.ble ws.length (k + 2) && Nat.beq (Nat.lor (nsep false (M2 ^^^ a)) (ncuts false r)) M60) = true := by
          simp [Nat.ble_eq, Nat.beq_eq, lor_eq, hws_le, hq]
        simp only [hcond, ↓reduceIte]; exact List.mem_singleton_self _
      · right
        have hq : (nsep false (M2 ^^^ a) ||| ncuts false r) ||| nsep false a = M60 := by
          have hc' : nsep false (M2 ^^^ a) ||| (nsep false a ||| ncuts false r) = M60 := by simpa [c, ncuts_ins] using hcut
          rw [← hc']; apply Nat.eq_of_testBit_eq; intro i
          simp only [Nat.testBit_lor]; cases (nsep false (M2 ^^^ a)).testBit i <;> cases (ncuts false r).testBit i <;> cases (nsep false a).testBit i <;> rfl
        have hcond : (Nat.ble (Nat.succ ws.length) (k + 2) && Nat.beq (Nat.lor (Nat.lor (nsep false (M2 ^^^ a)) (ncuts false r)) (nsep false a)) M60) = true := by
          simp [Nat.ble_eq, Nat.beq_eq, lor_eq, hkeep, hq]
        simp only [hcond, ↓reduceIte]; exact List.mem_singleton_self _
    have hmem_un : (false, c) ∈ uKids (k + 2) ws.length ws ws [] 0 := by
      have htmp : (false, c) ∈ uKids (k + 2) ws.length ws (l0 ++ (a :: post)) [] 0 := by
        apply mem_uKids_app l0 [] 0 post (false, c); rw [hbase_cut]; simpa [r] using hun
      rwa [← hws] at htmp
    unfold kidsL; simp only [len_eq, Bool.not_true, Bool.false_or]
    have hne_cap : Nat.beq ws.length (k + 3) = false := by
      cases hb : Nat.beq ws.length (k + 3)
      · rfl
      · have := Nat.beq_eq.mp hb; omega
    simp only [hne_cap, Bool.false_eq_true, ↓reduceIte]
    exact ⟨(false, c), List.mem_append_right _ hmem_un, hnc, hlive_c⟩

theorem nopt_complete : ∀ k (u : Bool) (ws : List ℕ), ws.Nodup → live bopP uopP M60 k u ws.toFinset →
    nopt k u ws = true := by
  intro k; induction k with
  | zero => intro u ws hn h; simp [nopt, isGoal_eq, singleton_list hn h]
  | succ k ih =>
    cases k with
    | zero => exact fun u ws hn h => by cases u <;> exact reach1_complete hn h
    | succ k =>
      intro u ws hn h
      have hst : nopt (k + 2) u ws = stepF u (k + 1) (nopt (k + 1) true) (nopt (k + 1) false) ws := by
        cases u <;> rfl
      rw [hst, stepF_eq, Bool.or_eq_true]
      by_cases hg : ws = [M60]
      · left; simp [hg]
      · right; rw [List.any_eq_true]
        obtain ⟨⟨fst, snd⟩, hp, hnp, hlp⟩ := step_kidsL hn h hg
        refine ⟨(fst, snd), hp, ?_⟩
        cases fst <;> simp only [Bool.cond_true, Bool.cond_false]
        · exact ih false snd hnp hlp
        · exact ih true snd hnp hlp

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

end CircP
end Table124760
namespace Projection124760
variable {R : ℕ → ℕ}
def op (d : Bool) (a b : ℕ) : ℕ := bif d then a ||| b else a &&& b
lemma op_comm (d : Bool) (a b : ℕ) : op d a b = op d b a := by
  cases d <;> simp [op, Nat.and_comm, Nat.or_comm]
lemma op_bit (d : Bool) (a b i : ℕ) : (op d a b).testBit i =
    bif d then a.testBit i || b.testBit i else a.testBit i && b.testBit i := by
  cases d <;> simp [op]
lemma op_self (d : Bool) (a : ℕ) : op d a a = a := by cases d <;> simp [op]
def Al (R : ℕ → ℕ) (d : Bool) (a b : ℕ) : Prop := (R a &&& R b) ≤ (bif d then 1 else 0)
def Z0 : ℕ → ℕ := fun _ => 0
lemma al0 (d : Bool) (a b : ℕ) : Al Z0 d a b := by simp [Al, Z0]
inductive Sol (R : ℕ → ℕ) (m T : ℕ) : ℕ → ℕ → Set ℕ → Prop
  | done {q u : ℕ} {S : Set ℕ} : T ∈ S → Sol R m T q u S
  | un {q u : ℕ} {S : Set ℕ} {a : ℕ} : a ∈ S → Sol R m T q u (insert (a ^^^ m) S) → Sol R m T (q + 1) (u + 1) S
  | bi {q u : ℕ} {S : Set ℕ} {d : Bool} {a b : ℕ} : a ∈ S → b ∈ S → Al R d a b →
      Sol R m T q u (insert (op d a b) S) → Sol R m T (q + 1) u S
lemma Sol.mono {m T q u : ℕ} {S : Set ℕ} (h : Sol R m T q u S) :
    ∀ {q' u' : ℕ} {S' : Set ℕ}, q ≤ q' → u ≤ u' → S ⊆ S' → Sol R m T q' u' S' := by
  induction h with
  | done h => intro q' u' S' _ _ hs; exact .done (hs h)
  | un h _ ih =>
    intro q' u' S' hq hu hs
    obtain ⟨r, rfl⟩ : ∃ r, q' = r + 1 := ⟨q' - 1, by omega⟩
    obtain ⟨v, rfl⟩ : ∃ v, u' = v + 1 := ⟨u' - 1, by omega⟩
    exact .un (hs h) (ih (by omega) (by omega) (Set.insert_subset_insert hs))
  | bi h1 h2 ha _ ih =>
    intro q' u' S' hq hu hs
    obtain ⟨r, rfl⟩ : ∃ r, q' = r + 1 := ⟨q' - 1, by omega⟩
    exact .bi (hs h1) (hs h2) ha (ih (by omega) hu (Set.insert_subset_insert hs))
inductive Live (R : ℕ → ℕ) (m T : ℕ) : ℕ → ℕ → Finset ℕ → Prop
  | stop : Live R m T 0 0 {T}
  | un {k t : ℕ} {a : ℕ} {U : Finset ℕ} : Live R m T k t (insert (a ^^^ m) U) →
      Live R m T (k + 1) (t + 1) (insert a U)
  | bi {k t : ℕ} {d : Bool} {a b : ℕ} {U : Finset ℕ} : a ≠ b → Al R d a b → Live R m T k t (insert (op d a b) U) →
      Live R m T (k + 1) t (insert a (insert b U))
lemma Live.sol {m T k t : ℕ} {S : Finset ℕ} (h : Live R m T k t S) : Sol Z0 m T k t (S : Set ℕ) := by
  induction h with
  | stop => exact .done (by simp)
  | @un k t a U _ ih =>
    refine .un (a := a) (by simp) (ih.mono le_rfl le_rfl ?_)
    intro x hx; simp at hx ⊢; tauto
  | @bi k t d a b U _ _ _ ih =>
    refine .bi (d := d) (a := a) (b := b) (by simp) (by simp) (al0 _ _ _) (ih.mono le_rfl le_rfl ?_)
    intro x hx; simp at hx ⊢; tauto
lemma Sol.live {m T q u : ℕ} {S : Set ℕ} (h : Sol R m T q u S) :
    ∃ k ≤ q, ∃ t ≤ u, ∃ S0 : Finset ℕ, (S0 : Set ℕ) ⊆ S ∧ Live R m T k t S0 := by
  induction h with
  | @done q u S h => exact ⟨0, by omega, 0, by omega, {T}, by simpa using h, .stop⟩
  | @un q u S a ha _ ih =>
    obtain ⟨k, hk, t, ht, S1, hs, hl⟩ := ih
    by_cases hg : a ^^^ m ∈ S1
    · refine ⟨k + 1, by omega, t + 1, by omega, insert a (S1.erase (a ^^^ m)), ?_, .un (by rwa [Finset.insert_erase hg])⟩
      intro x hx
      simp at hx
      rcases hx with rfl | ⟨h1, h2⟩
      · exact ha
      · exact (hs h1).resolve_left h2
    · exact ⟨k, by omega, t, by omega, S1, fun x hx => (hs hx).resolve_left (fun e => hg (e ▸ hx)), hl⟩
  | @bi q u S d a b ha hb hal _ ih =>
    obtain ⟨k, hk, t, ht, S1, hs, hl⟩ := ih
    by_cases hg : op d a b ∈ S1
    · by_cases hab : a = b
      · subst hab; rw [op_self] at hs
        exact ⟨k, by omega, t, ht, S1, fun x hx => (hs hx).elim (fun e => e ▸ ha) id, hl⟩
      refine ⟨k + 1, by omega, t, ht, insert a (insert b (S1.erase (op d a b))), ?_, .bi hab hal (by rwa [Finset.insert_erase hg])⟩
      intro x hx
      simp at hx
      rcases hx with rfl | rfl | ⟨h1, h2⟩
      · exact ha
      · exact hb
      · exact (hs h1).resolve_left h2
    · exact ⟨k, by omega, t, ht, S1, fun x hx => (hs hx).resolve_left (fun e => hg (e ▸ hx)), hl⟩
def C (m : ℕ) (S : Set ℕ) : Set ℕ := S ∪ {0, m}
lemma sub_C (m : ℕ) (S : Set ℕ) : S ⊆ C m S := Set.subset_union_left
def Un (m a : ℕ) (S S' : Finset ℕ) : Prop := ∃ U, S = insert a U ∧ S' = insert (a ^^^ m) U
def Bi (R : ℕ → ℕ) (d : Bool) (a b : ℕ) (S S' : Finset ℕ) : Prop :=
  a ≠ b ∧ ∃ U, S = insert a (insert b U) ∧ S' = insert (op d a b) U ∧ Al R d a b
lemma Un.sub {m a : ℕ} {S S' : Finset ℕ} (h : Un m a S S') : a ∈ S ∧ S' ⊆ insert (a ^^^ m) S := by
  obtain ⟨U, rfl, rfl⟩ := h
  exact ⟨by simp, Finset.insert_subset_insert _ (Finset.subset_insert _ _)⟩
lemma Bi.sub {a b : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') :
    a ∈ S ∧ b ∈ S ∧ S' ⊆ insert (op d a b) S := by
  obtain ⟨_, U, rfl, rfl, _⟩ := h
  refine ⟨by simp, by simp, Finset.insert_subset_insert _ ?_⟩
  intro x hx; simp [hx]
def Min (R : ℕ → ℕ) (m T k t : ℕ) (S : Finset ℕ) : Prop :=
  Live R m T k t S ∧ ∀ q < k, ∀ u ≤ t, ¬ Sol Z0 m T q u (C m S)
lemma Un.sol {m T a q u : ℕ} {S S' : Finset ℕ} (h : Un m a S S') (hs : Sol Z0 m T q u (C m S')) :
    Sol Z0 m T (q + 1) (u + 1) (C m S) := by
  obtain ⟨ha, hsub⟩ := h.sub
  refine .un (a := a) (sub_C _ _ (by simpa using ha)) (hs.mono le_rfl le_rfl ?_)
  intro x hx
  rcases hx with hx | hx
  · have := hsub hx; simp at this
    rcases this with rfl | h'
    · exact Or.inl rfl
    · exact Or.inr (Or.inl h')
  · exact Or.inr (Or.inr hx)
lemma Bi.sol {m T a b q u : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') (hs : Sol Z0 m T q u (C m S')) :
    Sol Z0 m T (q + 1) u (C m S) := by
  obtain ⟨ha, hb, hsub⟩ := h.sub
  refine .bi (d := d) (a := a) (b := b) (sub_C _ _ (by simpa using ha)) (sub_C _ _ (by simpa using hb)) (al0 _ _ _) (hs.mono le_rfl le_rfl ?_)
  intro x hx
  rcases hx with hx | hx
  · have := hsub hx; simp at this
    rcases this with rfl | h'
    · exact Or.inl rfl
    · exact Or.inr (Or.inl h')
  · exact Or.inr (Or.inr hx)
lemma Un.min {m T a k t : ℕ} {S S' : Finset ℕ} (h : Un m a S S') (hl : Live R m T k t S')
    (hm : ∀ q < k + 1, ∀ u ≤ t + 1, ¬ Sol Z0 m T q u (C m S)) : Min R m T k t S' :=
  ⟨hl, fun q hq u hu hs => hm (q + 1) (by omega) (u + 1) (by omega) (h.sol hs)⟩
lemma Bi.min {m T a b k t : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') (hl : Live R m T k t S')
    (hm : ∀ q < k + 1, ∀ u ≤ t, ¬ Sol Z0 m T q u (C m S)) : Min R m T k t S' :=
  ⟨hl, fun q hq u hu hs => hm (q + 1) (by omega) u hu (h.sol hs)⟩
lemma Un.fresh {m T a k t : ℕ} {S S' : Finset ℕ} (h : Un m a S S') (hl : Live R m T k t S')
    (hm : ∀ q < k + 1, ∀ u ≤ t + 1, ¬ Sol Z0 m T q u (C m S)) : a ^^^ m ∉ C m S := by
  intro hg
  apply hm k (by omega) t (by omega)
  refine hl.sol.mono le_rfl le_rfl fun x hx => ?_
  have := h.sub.2 hx; simp at this
  rcases this with rfl | h'
  · exact hg
  · exact Or.inl h'
lemma Bi.fresh {m T a b k t : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') (hl : Live R m T k t S')
    (hm : ∀ q < k + 1, ∀ u ≤ t, ¬ Sol Z0 m T q u (C m S)) : op d a b ∉ C m S := by
  intro hg
  apply hm k (by omega) t le_rfl
  refine hl.sol.mono le_rfl le_rfl fun x hx => ?_
  have := h.sub.2.2 hx; simp at this
  rcases this with rfl | h'
  · exact hg
  · exact Or.inl h'
lemma and_op (d : Bool) (a b n : ℕ) : op d a b &&& n = op d (a &&& n) (b &&& n) := by
  apply Nat.eq_of_testBit_eq; intro i
  cases d <;> simp [op_bit] <;> grind
lemma and_neg {m n : ℕ} (hn : n &&& m = n) (a : ℕ) : (a ^^^ m) &&& n = (a &&& n) ^^^ n := by
  apply Nat.eq_of_testBit_eq; intro i
  have := congrArg (fun x => x.testBit i) hn
  simp at this ⊢
  grind
abbrev Cst (n x : ℕ) : Prop := x &&& n = 0 ∨ x &&& n = n
def Im (n : ℕ) (S : Finset ℕ) : Set ℕ := (fun x => x &&& n) '' (S : Set ℕ)
lemma Im_mem {n x : ℕ} {S : Finset ℕ} (h : x ∈ S) : x &&& n ∈ C n (Im n S) := Or.inl ⟨x, by simpa using h, rfl⟩
lemma Cst_mem {n x : ℕ} {S : Set ℕ} (h : Cst n x) : x &&& n ∈ C n S := by
  rcases h with h | h <;> simp [C, h]
lemma Cst_neg {m n a : ℕ} (hn : n &&& m = n) : Cst n (a ^^^ m) ↔ Cst n a := by
  unfold Cst; rw [and_neg hn]
  constructor
  · rintro (h | h)
    · right; have := congrArg (· ^^^ n) h; simpa using this
    · left; have := congrArg (· ^^^ n) h; simpa using this
  · rintro (h | h) <;> simp [h]
lemma op_cst {n a b : ℕ} (d : Bool) (ha : Cst n a) :
    op d a b &&& n = 0 ∨ op d a b &&& n = n ∨ op d a b &&& n = b &&& n := by
  rw [and_op]
  rcases ha with h | h <;> rw [h] <;> cases d
  · left; simp [op]
  · right; right; simp [op]
  · right; right; apply Nat.eq_of_testBit_eq; intro i; simp [op]
  · right; left; apply Nat.eq_of_testBit_eq; intro i; simp [op]
lemma op_cst2 {n a b : ℕ} (d : Bool) (ha : Cst n a) (hb : Cst n b) : Cst n (op d a b) := by
  rcases op_cst (b := b) d ha with h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · unfold Cst at hb ⊢; rw [h]; exact hb
lemma op_cst_mem {n a b : ℕ} {S : Finset ℕ} (d : Bool) (h : Cst n a ∨ Cst n b) (ha : a ∈ S) (hb : b ∈ S) :
    op d a b &&& n ∈ C n (Im n S) := by
  rcases h with h | h
  · rcases op_cst (b := b) d h with e | e | e <;> rw [e]
    · simp [C]
    · simp [C]
    · exact Im_mem hb
  · rw [op_comm]
    rcases op_cst (b := a) d h with e | e | e <;> rw [e]
    · simp [C]
    · simp [C]
    · exact Im_mem ha
lemma C_Im_sub {n g : ℕ} {S S' : Finset ℕ} {Q : Set ℕ} (h : S' ⊆ insert g S) (hg : g &&& n ∈ Q)
    (hQ : C n (Im n S) ⊆ Q) : C n (Im n S') ⊆ Q := by
  rintro x (⟨y, hy, rfl⟩ | hx)
  · have := h hy; simp at this
    rcases this with rfl | h'
    · exact hg
    · exact hQ (Im_mem h')
  · exact hQ (Or.inr hx)
section proj
variable {m T n : ℕ} (hn : n &&& m = n)
include hn
lemma Un.im {a q u : ℕ} {S S' : Finset ℕ} (h : Un m a S S') (hs : Sol Z0 n (T &&& n) q u (C n (Im n S'))) :
    Sol Z0 n (T &&& n) (q + 1) (u + 1) (C n (Im n S)) := by
  obtain ⟨ha, hsub⟩ := h.sub
  refine .un (Im_mem ha) (hs.mono le_rfl le_rfl (C_Im_sub hsub ?_ (Set.subset_insert _ _)))
  rw [and_neg hn]; exact Or.inl rfl
omit hn in
lemma Bi.im {a b q u : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') (hs : Sol Z0 n (T &&& n) q u (C n (Im n S'))) :
    Sol Z0 n (T &&& n) (q + 1) u (C n (Im n S)) := by
  obtain ⟨ha, hb, hsub⟩ := h.sub
  refine .bi (d := d) (Im_mem ha) (Im_mem hb) (al0 _ _ _) (hs.mono le_rfl le_rfl (C_Im_sub hsub ?_ (Set.subset_insert _ _)))
  rw [and_op]; exact Or.inl rfl
lemma Un.kill {a q u : ℕ} {S S' : Finset ℕ} (h : Un m a S S') (hc : Cst n a) (hs : Sol Z0 n (T &&& n) q u (C n (Im n S'))) :
    Sol Z0 n (T &&& n) q u (C n (Im n S)) :=
  hs.mono le_rfl le_rfl (C_Im_sub h.sub.2 (Cst_mem ((Cst_neg hn).2 hc)) subset_rfl)
omit hn in
lemma Bi.kill {a b q u : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') (hc : Cst n a ∨ Cst n b)
    (hs : Sol Z0 n (T &&& n) q u (C n (Im n S'))) : Sol Z0 n (T &&& n) q u (C n (Im n S)) :=
  hs.mono le_rfl le_rfl (C_Im_sub h.sub.2.2 (op_cst_mem d hc h.sub.1 h.sub.2.1) subset_rfl)
lemma Min.const (hT0 : T &&& n ≠ 0) (hT1 : T &&& n ≠ n) {k t : ℕ} {S : Finset ℕ} (h : Min R m T k t S) :
    ∃ q u, q + (S.filter (Cst n)).card ≤ k ∧ u ≤ t ∧ Sol Z0 n (T &&& n) q u (C n (Im n S)) := by
  obtain ⟨hl, hm⟩ := h
  induction hl with
  | stop =>
    refine ⟨0, 0, ?_, le_rfl, .done (Im_mem (by simp))⟩
    rw [Finset.filter_eq_empty_iff.2]; · simp
    intro x hx; simp at hx; subst hx
    rintro (h | h); exacts [hT0 h, hT1 h]
  | @un k t a U hl ih =>
    have hu : Un m a (insert a U) (insert (a ^^^ m) U) := ⟨U, rfl, rfl⟩
    obtain ⟨q, u, hq, hu', hs⟩ := ih (hu.min hl hm).2
    have h1 : (U.filter (Cst n)).card ≤ ((insert (a ^^^ m) U).filter (Cst n)).card :=
      Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_insert _ _))
    by_cases hc : Cst n a
    · refine ⟨q, u, ?_, by omega, hu.kill hn hc hs⟩
      rw [Finset.filter_insert, ite_eq_left hc]
      have := Finset.card_insert_le a (U.filter (Cst n)); omega
    · refine ⟨q + 1, u + 1, ?_, by omega, hu.im hn hs⟩
      rw [Finset.filter_insert, ite_eq_right hc]; omega
  | @bi k t d a b U hab hal hl ih =>
    have hu : Bi R d a b (insert a (insert b U)) (insert (op d a b) U) := ⟨hab, U, rfl, rfl, hal⟩
    obtain ⟨q, u, hq, hu', hs⟩ := ih (hu.min hl hm).2
    have hf : op d a b ∉ U := fun h => hu.fresh hl hm (sub_C _ _ (by simp [h]))
    have h1 : (U.filter (Cst n)).card ≤ ((insert (op d a b) U).filter (Cst n)).card :=
      Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_insert _ _))
    have ca := Finset.card_insert_le a (U.filter (Cst n))
    have cb := Finset.card_insert_le b (U.filter (Cst n))
    by_cases hca : Cst n a
    · refine ⟨q, u, ?_, hu', hu.kill (Or.inl hca) hs⟩
      rw [Finset.filter_insert, ite_eq_left hca, Finset.filter_insert]
      by_cases hcb : Cst n b
      · rw [ite_eq_left hcb]
        rw [Finset.filter_insert, ite_eq_left (op_cst2 d hca hcb), Finset.card_insert_of_notMem (by simp [hf])] at hq
        have := Finset.card_insert_le a (insert b (U.filter (Cst n))); omega
      · rw [ite_eq_right hcb]; omega
    · rw [Finset.filter_insert, ite_eq_right hca, Finset.filter_insert]
      by_cases hcb : Cst n b
      · refine ⟨q, u, ?_, hu', hu.kill (Or.inr hcb) hs⟩
        rw [ite_eq_left hcb]; omega
      · refine ⟨q + 1, u, ?_, hu', hu.im hs⟩
        rw [ite_eq_right hcb]; omega
end proj
lemma Min.proper {m T k t : ℕ} (hT : T &&& m = T) (hT0 : T ≠ 0) (hT1 : T ≠ m) {S : Finset ℕ} (hS : ∀ x ∈ S, x &&& m = x)
    (h : Min R m T k t S) : 0 ∉ S ∧ m ∉ S := by
  obtain ⟨q, u, hq, hu, hs⟩ := h.const (n := m) (by simp) (by rwa [hT]) (by rwa [hT])
  have hi : Im m S = (S : Set ℕ) := by
    ext x; constructor
    · rintro ⟨y, hy, rfl⟩; have := hS y hy; simp only; rw [this]; exact hy
    · intro hx; exact ⟨x, hx, hS x hx⟩
  rw [hi, hT] at hs
  have key : ∀ x ∈ S, ¬ Cst m x := by
    intro x hx hc
    have : 0 < (S.filter (Cst m)).card := Finset.card_pos.2 ⟨x, by simp [hx, hc]⟩
    exact h.2 q (by omega) u hu hs
  exact ⟨fun h0 => key 0 h0 (Or.inl (by simp)), fun h1 => key m h1 (Or.inr (by simp))⟩
section cov
variable {N m T i : ℕ} (m1 : m.testBit i = true) (m2 : m.testBit (N + i) = true)
  (t1 : T.testBit i = true) (t2 : T.testBit (N + i) = false)
include t1 t2 m1 m2
end cov

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
section circuit
variable (m : ℕ)
def gv (w : List ℕ) (g : Gate) : ℕ := match g.op, g.inputs with
  | .and, [] => m
  | .and, [i] => w.getD i 0
  | .and, i :: j :: _ => w.getD i 0 &&& w.getD j 0
  | .or, [] => 0
  | .or, [i] => w.getD i 0
  | .or, i :: j :: _ => w.getD i 0 ||| w.getD j 0
  | .not, [] => m
  | .not, i :: _ => w.getD i 0 ^^^ m
  | _, _ => 0
def ex (gs : List Gate) (w : List ℕ) : List ℕ := gs.foldl (fun w g => w ++ [gv m w g]) w
lemma getD_mem {S : Set ℕ} {w : List ℕ} (hw : ∀ x ∈ w, x ∈ S) (h0 : 0 ∈ S) (i : ℕ) : w.getD i 0 ∈ S := by
  rw [List.getD_eq_getElem?_getD]
  by_cases h : i < w.length
  · rw [List.getElem?_eq_getElem h]; exact hw _ (List.getElem_mem h)
  · rw [List.getElem?_eq_none (by omega)]; exact h0
abbrev notCountList (gs : List Gate) : ℕ := PEqualNP.NotBracket.notCount ⟨gs, 0⟩
lemma ex_sol {T : ℕ} (gs : List Gate) : ∀ (w : List ℕ) (S : Set ℕ), (∀ x ∈ w, x ∈ S) → 0 ∈ S → m ∈ S →
    (∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) →
    (∃ i, (ex m gs w).getD i 0 = T) → Sol Z0 m T gs.length (notCountList gs) S := by
  induction gs with
  | nil =>
    rintro w S hw h0 _ _ ⟨i, rfl⟩
    exact .done (getD_mem hw h0 i)
  | cons g gs ih =>
    intro w S hw h0 hm hg hT
    have hgs := fun x hx => hg x (List.mem_cons_of_mem _ hx)
    have rd := fun i => getD_mem hw h0 i
    have stay : notCountList gs ≤ notCountList (g :: gs) → gv m w g ∈ S →
        Sol Z0 m T (g :: gs).length (notCountList (g :: gs)) S := fun hnc h =>
      (ih (w ++ [gv m w g]) S (fun x hx => by
        simp only [List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | rfl
        · exact hw x hx
        · exact h) h0 hm hgs hT).mono (by simp) hnc subset_rfl
    have go : Sol Z0 m T gs.length (notCountList gs) (insert (gv m w g) S) := ih (w ++ [gv m w g]) _ (fun x hx => by
        simp only [List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | rfl
        · exact Or.inr (hw x hx)
        · exact Or.inl rfl) (Or.inr h0) (Or.inr hm) hgs hT
    obtain ⟨hop, hlen⟩ := hg g List.mem_cons_self
    obtain ⟨o, l⟩ := g
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
    rcases hop with rfl | rfl | rfl
    · have hnc_eq : notCountList ({ op := GateOp.and, inputs := l } :: gs) = notCountList gs := by
        unfold notCountList PEqualNP.NotBracket.notCount; rfl
      rw [hnc_eq]
      match l with
      | [] => exact stay (hnc_eq ▸ le_rfl) hm
      | [i] => exact stay (hnc_eq ▸ le_rfl) (rd i)
      | i :: j :: _ => exact .bi (d := false) (rd i) (rd j) (al0 _ _ _) go
    · have hnc_eq : notCountList ({ op := GateOp.or, inputs := l } :: gs) = notCountList gs := by
        unfold notCountList PEqualNP.NotBracket.notCount; rfl
      rw [hnc_eq]
      match l with
      | [] => exact stay (hnc_eq ▸ le_rfl) h0
      | [i] => exact stay (hnc_eq ▸ le_rfl) (rd i)
      | i :: j :: _ => exact .bi (d := true) (rd i) (rd j) (al0 _ _ _) go
    · have hnc_eq : notCountList ({ op := GateOp.not, inputs := l } :: gs) = notCountList gs + 1 := by
        unfold notCountList PEqualNP.NotBracket.notCount
        simp only [List.filter_cons]; rfl
      rw [hnc_eq]
      match l with
      | [] => exact stay (by omega) hm
      | i :: _ => exact .un (rd i) go
lemma gv_sub {w : List ℕ} (hw : ∀ x ∈ w, x &&& m = x) (g : Gate) : gv m w g &&& m = gv m w g := by
  have rd : ∀ i, w.getD i 0 &&& m = w.getD i 0 := fun i => getD_mem (S := {x | x &&& m = x}) hw (by simp) i
  unfold gv
  split
  · simp
  · exact rd _
  · rw [Nat.and_assoc, rd]
  · simp
  · exact rd _
  · rw [Nat.and_or_distrib_right, rd, rd]
  · simp
  · rw [and_neg (Nat.and_self m), rd]
  · simp
lemma ex_sub {gs : List Gate} : ∀ {w : List ℕ}, (∀ x ∈ w, x &&& m = x) → ∀ x ∈ ex m gs w, x &&& m = x := by
  induction gs with
  | nil => intro w hw; exact hw
  | cons g gs ih =>
    intro w hw
    refine ih (w := w ++ [gv m w g]) fun x hx => ?_
    simp only [List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · exact hw x hx
    · exact gv_sub m hw g
lemma getD_map (w : List ℕ) (b i : ℕ) : (w.map (fun x => x.testBit b)).getD i false = (w.getD i 0).testBit b := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases w[i]? <;> simp
lemma gv_bit {b : ℕ} (hb : m.testBit b = true) (w : List ℕ) (g : Gate)
    (hg : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) :
    (gv m w g).testBit b = g.op.eval (g.inputs.map fun i => (w.map (fun x => x.testBit b)).getD i false) := by
  have e1 : ∀ l, GateOp.and.eval l = l.all id := fun _ => rfl
  have e2 : ∀ l, GateOp.or.eval l = l.any id := fun _ => rfl
  have e3 : ∀ l, GateOp.not.eval l = !(l.headD false) := fun _ => rfl
  obtain ⟨o, l⟩ := g
  obtain ⟨hop, hlen⟩ := hg
  simp only [getD_map]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  simp only at hlen
  rcases hop with rfl | rfl | rfl
  · match l, hlen with
    | [], _ => simp [gv, e1, hb]
    | [i], _ => simp [gv, e1]
    | [i, j], _ => simp [gv, e1]
  · match l, hlen with
    | [], _ => simp [gv, e2]
    | [i], _ => simp [gv, e2]
    | [i, j], _ => simp [gv, e2]
  · match l, hlen with
    | [], _ => simp [gv, e3, hb]
    | [i], _ => simp [gv, e3, hb]
    | [i, j], _ => simp [gv, e3, hb]
lemma ex_bit {b : ℕ} (hb : m.testBit b = true) (gs : List Gate) : ∀ (w : List ℕ),
    (∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) →
    (ex m gs w).map (fun x => x.testBit b) =
      gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) (w.map (fun x => x.testBit b)) := by
  induction gs with
  | nil => intro w _; rfl
  | cons g gs ih =>
    intro w hg
    rw [List.foldl_cons, ← gv_bit m hb w g (hg g List.mem_cons_self)]
    have := ih (w ++ [gv m w g]) (fun x hx => hg x (List.mem_cons_of_mem _ hx))
    rw [List.map_append] at this
    exact this
end circuit

end Projection124760

namespace Projection124760
open Table124760
abbrev Available (A : Finset Nat) (x : Nat) := x = 0 ∨ x = M2 ∨ x ∈ A

lemma stepBinary {A : Finset Nat} {a b : Nat} (d : Bool)
    (ha : Available A a) (hb : Available A b)
    (ca : a &&& M2 = a) (cb : b &&& M2 = b) :
    Available A (op d a b) ∨ (∃ x ∈ A, ∃ y ∈ A, x ≠ y ∧ op d a b ∈ bopP x y) := by
  by_cases c : Available A (op d a b)
  · exact Or.inl c
  have fa : a ||| M2 = M2 := by
    apply Nat.eq_of_testBit_eq; intro i
    have h := congrArg (fun x : Nat => x.testBit i) ca
    simp only [Nat.testBit_and, Nat.testBit_or] at h ⊢
    cases v : a.testBit i <;> cases u : M2.testBit i <;> simp_all
  have fb : b ||| M2 = M2 := by
    apply Nat.eq_of_testBit_eq; intro i
    have h := congrArg (fun x : Nat => x.testBit i) cb
    simp only [Nat.testBit_and, Nat.testBit_or] at h ⊢
    cases v : b.testBit i <;> cases u : M2.testBit i <;> simp_all
  have pair : a ∈ A ∧ b ∈ A := by
    constructor
    · rcases ha with rfl | rfl | h
      · cases d <;> simp [op,Available] at c <;> tauto
      · rw [Nat.and_comm] at cb; rw [Nat.or_comm] at fb
        cases d <;> simp [op,Available,cb,fb] at c <;> tauto
      · exact h
    · rcases hb with rfl | rfl | h
      · cases d <;> simp [op,Available] at c <;> tauto
      · cases d <;> simp [op,Available,ca,fa] at c <;> tauto
      · exact h
  have ne : a ≠ b := by rintro rfl; rw [op_self] at c; exact c ha
  have z0 : op d a b ≠ 0 := fun h => c (Or.inl h)
  have z1 : op d a b ≠ M2 := fun h => c (Or.inr (Or.inl h))
  refine Or.inr ⟨a,pair.1,b,pair.2,ne,?_⟩
  cases d <;> simp [op,bopP] at z0 z1 ⊢ <;> tauto

lemma stepNot {A : Finset Nat} {a : Nat} (ha : Available A a) :
    Available A (a ^^^ M2) ∨ ∃ x ∈ A, a ^^^ M2 ∈ uopP x := by
  by_cases c : Available A (a ^^^ M2)
  · exact Or.inl c
  right
  rcases ha with rfl | rfl | ha
  · exact False.elim (c (Or.inr (Or.inl (by simp))))
  · exact False.elim (c (Or.inl (by simp)))
  refine ⟨a, ha, ?_⟩
  have h0 : a ^^^ M2 ≠ 0 := fun h => c (Or.inl h)
  have h1 : a ^^^ M2 ≠ M2 := fun h => c (Or.inr (Or.inl h))
  simp only [uopP, Finset.mem_filter, Finset.mem_singleton]
  exact ⟨Nat.xor_comm _ _,h0,h1⟩

lemma packBuild {f : Nat → Nat} {m T : Nat} (goal : f T = M60)
    (neg : ∀ a, f (a ^^^ m) = (f a ^^^ M2))
    (bin : ∀ d a b, f (op d a b) = op d (f a) (f b))
    (bound : ∀ a, f a &&& M2 = f a)
    {q t : Nat} {S : Set Nat} (hs : Sol Z0 m T q t S) :
    ∀ {u : Bool}, t ≤ (bif u then 1 else 0) →
    ∀ A : Finset Nat, (∀ a ∈ S, Available A (f a)) → build bopP uopP M60 q u A := by
  induction hs with
  | done h => intro u _ A ha; have hh := ha _ h; rw [goal] at hh
              rcases hh with h | h | h
              · exact False.elim (hM60_proper.1 h)
              · exact False.elim (hM60_proper.2 h)
              · exact build_mono (k := 0) h (Nat.zero_le _)
  | @un q t S a ha tail ih =>
    intro u htu A hav
    have hu : u = true := by cases u <;> simp at htu <;> rfl
    subst hu
    have ht0 : t ≤ (bif false then 1 else 0) := by simpa using htu
    have st := stepNot (hav a ha)
    rw [← neg] at st
    rcases st with base | ⟨x,hx,h⟩
    · exact Or.inl (build_mono_u (ih ht0 A (fun w hw => hw.elim (fun e => e ▸ base) (hav w))))
    · refine Or.inr (Or.inr ⟨rfl, x,hx,_,h,ih ht0 _ ?_⟩)
      intro w hw; rcases hw with rfl | hw
      · exact Or.inr (Or.inr (by simp))
      · rcases hav w hw with h | h | h <;> simp [Available, *]
  | @bi q t S d a b ha hb _ tail ih =>
    intro u htu A hav
    have st := stepBinary d (hav a ha) (hav b hb) (bound a) (bound b)
    rw [← bin] at st
    rcases st with base | ⟨x,hx,y,hy,ne,h⟩
    · exact Or.inl (ih htu A (fun w hw => hw.elim (fun e => e ▸ base) (hav w)))
    · refine Or.inr (Or.inl ⟨x,hx,y,hy,ne,_,h,ih htu _ ?_⟩)
      intro w hw; rcases hw with rfl | hw
      · exact Or.inr (Or.inr (by simp))
      · rcases hav w hw with h | h | h <;> simp [Available, *]

def pack (rows : List Nat) (x : Nat) : Nat := enc (rows.map (fun k => x.testBit k))

lemma pack_bit (rows : List Nat) (x i : Nat) : (pack rows x).testBit i =
    ((rows[i]?).map (fun k => x.testBit k)).getD false := by
  simp [pack, testBit_enc, List.getD_eq_getElem?_getD, List.getElem?_map]

lemma pack_zero (rows : List Nat) : pack rows 0 = 0 := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [pack_bit]; cases rows[i]? <;> simp

lemma pack_xor (rows : List Nat) (a b : Nat) : pack rows (a ^^^ b) = pack rows a ^^^ pack rows b := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_xor, pack_bit, pack_bit, pack_bit]
  cases rows[i]? <;> simp

lemma pack_op (rows : List Nat) (d : Bool) (a b : Nat) : pack rows (op d a b) = op d (pack rows a) (pack rows b) := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [op_bit, pack_bit, pack_bit, pack_bit]
  cases d <;> cases rows[i]? <;> simp [op]

lemma pack_bound (rows : List Nat) (len : rows.length = 648) (x : Nat) :
    pack rows x &&& M2 = pack rows x := by
  apply Nat.eq_of_testBit_eq; intro i
  have mask : M2 = 2^648-1 := by decide +kernel
  rw [Nat.testBit_and, mask, Nat.testBit_two_pow_sub_one, pack_bit]
  by_cases h : i < 648
  · simp [h]
  · rw [List.getElem?_eq_none (by omega)]; simp

lemma projectedBuild {rows : List Nat} (hlen : rows.length = 648)
    {m T : Nat} (hm : pack rows m = M2) (ht : pack rows T = M60)
    {S : Set Nat} {q t : Nat} (hs : Sol Z0 m T q t S) (ht1 : t ≤ 1)
    (A : Finset Nat) (hav : ∀ a ∈ S, Available A (pack rows a)) : build bopP uopP M60 q true A :=
  packBuild ht (fun a => by rw [pack_xor, hm]) (pack_op rows) (pack_bound rows hlen) hs (u := true) (by simpa using ht1) A hav

def rootAt (fuel : Nat) (l : List ℕ) : Bool :=
  !l.isEmpty && Nat.ble l.length (fuel + 1) &&
    Nat.beq (ncuts (!Nat.beq l.length (fuel + 1)) l) M60 &&
    (if Nat.beq l.length fuel then disjPair l else true)



end Projection124760

namespace Projection124760
open Table124760
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

lemma Sol.agrees {q u m T : Nat} {S : Set Nat} (h : Sol Z0 m T q u S)
    (i j : Nat) (hm : m.testBit i = m.testBit j) :
    (∀ a ∈ S, a.testBit i = a.testBit j) → T.testBit i = T.testBit j := by
  induction h with
  | done h => exact fun hs => hs _ h
  | un ha _ ih =>
    intro hs; apply ih
    rintro a (rfl | h)
    · simp [Nat.testBit_xor, hs _ ha, hm]
    · exact hs a h
  | bi ha hb _ _ ih =>
    intro hs; apply ih
    rintro a (rfl | h)
    · simp [op_bit, hs _ ha, hs _ hb]
    · exact hs a h

lemma rootCases {cap q u : Nat} (m T : Nat) (roots : List Nat) (vp : List (Nat × Nat))
    (hq : q ≤ cap) (hu : u ≤ 1)
    (hmT : T &&& m = T) (hT0 : T ≠ 0) (hT1 : T ≠ m)
    (hstock : ∀ x ∈ roots, x &&& m = x)
    (hvp : ∀ p ∈ vp, m.testBit p.1 = m.testBit p.2 ∧ T.testBit p.1 ≠ T.testBit p.2)
    (h : Sol Z0 m T q u (C m (roots.toFinset : Set Nat)))
    (close : ∀ l ∈ roots.sublists.filter (fun l => vp.all (fun p => l.any (fun w => w.testBit p.1 != w.testBit p.2))),
      ∀ k ≤ cap, ∀ t ≤ 1, ¬ Min Z0 m T k t l.toFinset) : False := by
  classical
  let W : Set Nat := roots.toFinset
  have hex : ∃ q, Sol Z0 m T q 1 (C m W) := ⟨q, h.mono le_rfl hu subset_rfl⟩
  obtain ⟨k,hk,t,ht1,S,hS,live⟩ := (Nat.find_spec hex).live
  have le : k ≤ cap := le_trans hk ((Nat.find_min' hex (h.mono le_rfl hu subset_rfl)).trans hq)
  have hc : C m (S : Set Nat) ⊆ C m W := by
    rintro x (hx | hx)
    · exact hS hx
    · exact Or.inr hx
  have hm : Min Z0 m T k t S :=
    ⟨live,fun q' hq' u' hu' hs => Nat.find_min hex (lt_of_lt_of_le hq' hk) (hs.mono le_rfl (hu'.trans ht1) hc)⟩
  have bounded : ∀ x ∈ S, x &&& m = x := by
    intro x hx
    rcases hS hx with a | b
    · exact hstock x (List.mem_toFinset.mp a)
    · rcases b with rfl | b
      · simp
      · have eq : x = m := b
        simp [eq]
  obtain ⟨no0,no1⟩ := hm.proper hmT hT0 hT1 bounded
  let l := roots.filter (fun x => decide (x ∈ S))
  have eq : l.toFinset = S := by
    ext x; change x ∈ (roots.filter _).toFinset ↔ _
    simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    refine ⟨And.right,fun hx => ⟨?_,hx⟩⟩
    rcases hS hx with a | b
    · exact List.mem_toFinset.mp a
    · rcases b with rfl | b
      · exact False.elim (no0 hx)
      · have eq : x = m := b
        exact False.elim (no1 (eq ▸ hx))
  have ok : (vp.all (fun p => l.any (fun w => w.testBit p.1 != w.testBit p.2))) = true := by
    apply List.all_eq_true.mpr
    intro p hp
    by_contra! hbad
    have same : ∀ w ∈ l, w.testBit p.1 = w.testBit p.2 := by
      simpa using hbad
    apply (hvp p hp).2
    exact live.sol.agrees _ _ (hvp p hp).1 (fun a ha => same a (List.mem_toFinset.mp (eq ▸ ha)))
  exact close l (List.mem_filter.mpr ⟨List.mem_sublists.mpr List.filter_sublist,ok⟩) k le t ht1 (eq ▸ hm)

def rectRows (os zs : List Nat) : List Nat :=
  let core := (os.flatMap fun o => zs.map fun z => o).take 324
  let core2 := (os.flatMap fun o => zs).take 324
  core ++ List.replicate (324 - core.length) (os.headD 0) ++
  core2 ++ List.replicate (324 - core2.length) (zs.headD 0)

lemma pack_inj_mask (rows : List Nat) (m : Nat) (cover : ∀ i, m.testBit i = true → i ∈ rows)
    {x y : Nat} (hx : x &&& m = x) (hy : y &&& m = y) (eq : pack rows x = pack rows y) : x = y := by
  apply Nat.eq_of_testBit_eq
  intro i
  cases h : m.testBit i with
  | false =>
    have u := congrArg (fun z : Nat => z.testBit i) hx
    have v := congrArg (fun z : Nat => z.testBit i) hy
    simp [Nat.testBit_and, h] at u v
    exact u.trans v.symm
  | true =>
    obtain ⟨j, hj, hij⟩ := List.getElem_of_mem (cover i h)
    have z := congrArg (fun z : Nat => z.testBit j) eq
    simpa [pack_bit, List.getElem?_eq_getElem hj, hij] using z

lemma maskCover36 {m : Nat} (rows : List Nat) (mb : m < 2^36)
    (checked : ∀ i : Fin 36, m.testBit i.val = true → i.val ∈ rows) :
    ∀ i : Nat, m.testBit i = true → i ∈ rows := by
  intro i hi
  by_cases sm : i < 36
  · exact checked ⟨i, sm⟩ hi
  · have le : 2^36 ≤ 2^i := Nat.pow_le_pow_right (by decide) (by omega)
    simp [Nat.testBit_lt_two_pow (mb.trans_le le)] at hi

end Projection124760
end OneNotParam


def phalf (v : Nat) : Nat :=
  if v % 2 = 0 then v / 2 else OneNotParam.Table124760.M60 ^^^ (v / 2)
def pword (lo hi : Nat) : Nat := phalf lo ||| (phalf hi <<< 324)

namespace FastRectangle

open OneNotParam.Table124760 OneNotParam.Projection124760

theorem nilPack (w : Nat) : pack [] w = 0 := rfl
theorem consPack (i : Nat) (xs : List Nat) (w : Nat) :
    pack (i::xs) w = (w.testBit i).toNat + 2 * pack xs w := rfl

theorem concat (xs ys : List Nat) (w : Nat) :
    pack (xs++ys) w = pack xs w + 2^xs.length * pack ys w := by
  induction xs with
  | nil => simp [nilPack]
  | cons x xs ih =>
    simp only [List.cons_append,consPack,ih,List.length_cons,pow_succ]
    ring

def fill (n : Nat) (bit : Bool) : Nat := if bit then 2^n-1 else 0

theorem fillPack (n i w : Nat) : pack (List.replicate n i) w = fill n (w.testBit i) := by
  induction n with
  | zero => simp [nilPack,fill]
  | succ n ih =>
    rw [List.replicate_succ,consPack,ih]
    have h : 0 < 2^n := Nat.two_pow_pos n
    cases w.testBit i <;> simp [fill,pow_succ]
    omega

def positive (step : Nat) (w : Nat) : List Nat → Nat
  | [] => 0
  | x::xs => (if w.testBit x then step-1 else 0) + step * positive step w xs

def copies (step word : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => word + step * copies step word n

theorem posPack (xs ys : List Nat) (w : Nat) :
    pack (xs.flatMap (fun o => ys.map (fun _ => o))) w = positive (2^ys.length) w xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.flatMap_cons,concat,ih,List.map_const',fillPack,List.length_replicate]
    rfl

theorem negPack (xs ys : List Nat) (w : Nat) :
    pack (xs.flatMap (fun _ => ys)) w = copies (2^ys.length) (pack ys w) xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.flatMap_cons,concat,ih]; rfl

theorem posLength (xs ys : List Nat) :
    (xs.flatMap (fun o => ys.map (fun _ => o))).length = xs.length * ys.length := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih,Nat.succ_mul,Nat.add_comm]

theorem negLength (xs ys : List Nat) :
    (xs.flatMap (fun _ => ys)).length = xs.length * ys.length := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih,Nat.succ_mul,Nat.add_comm]

theorem rowLen (xs ys : List Nat) : (rectRows xs ys).length = 648 := by
  simp only [rectRows,List.length_append,List.length_replicate,List.length_take,posLength,negLength]
  omega

def value (xs ys : List Nat) (w : Nat) :=
  let a := xs.length
  let b := ys.length
  let n := a*b
  if n ≤ 324 then
    (positive (2^b) w xs + 2^n * fill (324-n) (w.testBit (xs.headD 0))) +
    2^324 * (copies (2^b) (pack ys w) a + 2^n * fill (324-n) (w.testBit (ys.headD 0)))
  else pack (rectRows xs ys) w

theorem packed (xs ys : List Nat) (w : Nat) : pack (rectRows xs ys) w = value xs ys w := by
  unfold value
  dsimp only
  split
  next h =>
    have hp : (xs.flatMap (fun o => ys.map (fun _ => o))).length ≤ 324 := (posLength xs ys) ▸ h
    have hn : (xs.flatMap (fun _ => ys)).length ≤ 324 := (negLength xs ys) ▸ h
    simp only [rectRows,List.take_of_length_le hp,List.take_of_length_le hn,posLength,negLength,
      List.append_assoc]
    rw [concat, posLength,posPack,concat,List.length_replicate,fillPack,concat,negLength,negPack,fillPack]
    have e : 2^(xs.length*ys.length) * 2^(324-(xs.length*ys.length)) = (2:Nat)^324 := by
      rw [← pow_add]; congr 1; omega
    rw [← e]
    ring
  next => rfl

end FastRectangle

namespace ChainWide

open OneNotParam.Table124760
open OneNotParam.Projection124760

def ord (p q x : Nat) := x.testBit p = true → x.testBit q = true

theorem ord_bin {p q a b z : Nat} (oa : ord p q a) (ob : ord p q b)
    (h : z ∈ bopP a b) : ord p q z := by
  have hop := (Finset.mem_filter.mp h).1
  rw [Finset.mem_insert, Finset.mem_singleton] at hop
  rcases hop with rfl | rfl
  · intro hz
    simp only [Nat.testBit_and, Bool.and_eq_true] at hz ⊢
    exact ⟨oa hz.1, ob hz.2⟩
  · intro hz
    simp only [Nat.testBit_or, Bool.or_eq_true] at hz ⊢
    exact hz.imp oa ob

theorem ord_of_no_not {p q : Nat} (k : Nat) (s : Finset Nat)
    (ho : ∀ v ∈ s, ord p q v)
    (run : live bopP uopP M60 k false s) : ord p q M60 := by
  induction k generalizing s with
  | zero =>
    change s = {M60} at run
    exact ho _ (run ▸ Finset.mem_singleton_self _)
  | succ k ih =>
    rcases run with skip | ⟨a, ha, b, hb, _, z, hz, _, rest, heq, tail⟩ | ⟨now, _⟩
    · exact ih _ ho skip
    · apply ih _ ?_ tail
      intro v hv
      rcases Finset.mem_insert.mp hv with rfl | hv
      · exact ord_bin (ho _ ha) (ho _ hb) hz
      · apply ho; rw [heq]; simp [hv]
    · cases now

theorem flip_order {p q r s a : Nat}
    (mp : M2.testBit p = true) (mq : M2.testBit q = true)
    (mr : M2.testBit r = true) (ms : M2.testBit s = true)
    (middle : ord q r a) :
    ord p q (M2 ^^^ a) ∨ ord r s (M2 ^^^ a) := by
  unfold ord at *
  simp only [Nat.testBit_xor, mp, mq, mr, ms, Bool.true_xor]
  cases qa : a.testBit q <;> cases ra : a.testBit r <;> simp_all

theorem chain_impossible (p q r s : Nat)
    (mp : M2.testBit p = true) (mq : M2.testBit q = true)
    (mr : M2.testBit r = true) (ms : M2.testBit s = true)
    (tp : M60.testBit p = true) (tq : M60.testBit q = false)
    (tr : M60.testBit r = true) (ts : M60.testBit s = false)
    (k : Nat) (u : Bool) (bank : Finset Nat)
    (ho : ∀ v ∈ bank, ord p q v ∧ ord q r v ∧ ord r s v)
    (run : live bopP uopP M60 k u bank) : False := by
  induction k generalizing u bank with
  | zero =>
    change bank = {M60} at run; subst bank
    have d := (ho M60 (by simp)).1 tp
    rw [tq] at d; cases d
  | succ k ih =>
    rcases run with skip | ⟨a, ha, b, hb, _, z, hz, _, rest, heq, tail⟩
      | ⟨_, a, ha, z, hz, _, rest, heq, tail⟩
    · exact ih _ _ ho skip
    · apply ih _ _ ?_ tail
      intro v hv
      rcases Finset.mem_insert.mp hv with rfl | hv
      · have aa := ho _ ha
        have bb := ho _ hb
        exact ⟨ord_bin aa.1 bb.1 hz, ord_bin aa.2.1 bb.2.1 hz,
          ord_bin aa.2.2 bb.2.2 hz⟩
      · apply ho; rw [heq]; simp [hv]
    · have eq := Finset.mem_singleton.mp (Finset.mem_filter.mp hz).1
      subst z
      have hrest : ∀ v ∈ rest, ord p q v ∧ ord q r v ∧ ord r s v := by
        intro v hv; apply ho; rw [heq]; simp [hv]
      rcases flip_order mp mq mr ms (ho _ ha).2.1 with x | y
      · have bad := ord_of_no_not k _ (fun v hv =>
          (Finset.mem_insert.mp hv).elim (fun e => e ▸ x) (fun h => (hrest v h).1)) tail tp
        rw [tq] at bad; cases bad
      · have bad := ord_of_no_not k _ (fun v hv =>
          (Finset.mem_insert.mp hv).elim (fun e => e ▸ y) (fun h => (hrest v h).2.2)) tail tr
        rw [ts] at bad; cases bad

structure Four where
  p : Nat
  q : Nat
  r : Nat
  s : Nat

def verify (ws : List Nat) (f : Four) : Bool :=
  (M2.testBit f.p && M2.testBit f.q && M2.testBit f.r && M2.testBit f.s &&
    M60.testBit f.p && !M60.testBit f.q && M60.testBit f.r && !M60.testBit f.s) &&
    ws.all (fun x => (!x.testBit f.p || x.testBit f.q) &&
      (!x.testBit f.q || x.testBit f.r) && (!x.testBit f.r || x.testBit f.s))

theorem verified (ws : List Nat) (f : Four) (h : verify ws f = true)
    {k u} (livews : live bopP uopP M60 k u ws.toFinset) : False := by
  unfold verify at h
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨mp,mq⟩,mr⟩,ms⟩,tp⟩,tq⟩,tr⟩,ts⟩,ho⟩ := h
  apply chain_impossible f.p f.q f.r f.s mp mq mr ms tp tq tr ts k u ws.toFinset ?_ livews
  intro v hv
  obtain ⟨⟨a,b⟩,c⟩ := ho _ (List.mem_toFinset.mp hv)
  have imp (i j) (h : ((!v.testBit i) || v.testBit j) = true) : ord i j v := by
    intro yes
    simpa [yes] using h
  exact ⟨imp _ _ a, imp _ _ b, imp _ _ c⟩

def foldColumns (b : Nat) (x : Nat) (rounds : Nat) : Nat :=
  (Nat.rec (motive := fun _ => Nat → Nat → Nat) (fun _ v => v)
    (fun _ next stride v => next (stride + stride) (Nat.lor v (Nat.shiftRight v stride))) rounds) b x

def activeRows (x tops lows : Nat) : Nat :=
  Nat.land tops (Nat.lor x (Nat.add (Nat.land x lows) lows))

def lowSpot (x : Nat) := Nat.log2 (Nat.xor x (Nat.sub x 1))

def guess (a b : Nat) (ws : List Nat) : Option Four :=
  let lostAll := Nat.xor M60 (ncuts false ws)
  if Nat.beq lostAll 0 then none else
  if Nat.beq b 0 || Nat.beq a 0 then none else
  let colMask := Nat.sub (Nat.shiftLeft 1 b) 1
  let allBits := Nat.sub (Nat.shiftLeft 1 (Nat.mul a b)) 1
  let lost := Nat.land lostAll allBits
  let cols := Nat.land colMask (foldColumns b lost (Nat.log2 (a-1) + 1))
  let basis := Nat.div allBits colMask
  let tops := Nat.shiftLeft basis (b-1)
  let lows := Nat.xor allBits tops
  let back := Nat.xor M60 (ws.foldl (fun v w => Nat.lor v (nsepA w)) 0)
  let cross := Nat.land back (Nat.mul cols basis)
  let hits := Nat.land (activeRows lost tops lows) (activeRows cross tops lows)
  if Nat.beq hits 0 then none else
    let i := Nat.div (lowSpot hits) b
    let start := Nat.mul i b
    let j := Nat.log2 (Nat.land (Nat.shiftRight cross start) colMask)
    let l := Nat.log2 (Nat.land (Nat.shiftRight lost start) colMask)
    let h := Nat.div (lowSpot (Nat.land (Nat.shiftRight lost j) basis)) b
    let p := Nat.add (Nat.mul h b) j
    let q := Nat.add start l
    some ⟨p, P+p, q, P+q⟩

def kill (a b : Nat) (ws : List Nat) : Bool :=
  match guess a b ws with
  | none => false
  | some f => verify ws f

theorem noKill {a b ws k u} (h : live bopP uopP M60 k u ws.toFinset) : kill a b ws = false := by
  unfold kill
  split
  · rfl
  · rename_i f hf
    cases hv : verify ws f
    · rfl
    · exact False.elim (verified _ f hv h)

def reduced (a b : Nat) : Nat → Bool → List Nat → Bool
  | 0,u,ws => nopt 0 u ws
  | 1,u,ws => nopt 1 u ws
  | k+2,u,ws =>
    if k < 2 then nopt (k+2) u ws else if kill a b ws then false else
      (ws == [M60]) || (kidsL u (k+1) ws).any (fun c => reduced a b (k+1) c.1 c.2)

theorem reducedComplete (a b : Nat) (k : Nat) : ∀ u (ws : List Nat), ws.Nodup →
    live bopP uopP M60 k u ws.toFinset → reduced a b k u ws = true := by
  induction k with
  | zero => intro u ws hn h; exact nopt_complete 0 u ws hn h
  | succ k ih =>
    cases k with
    | zero =>
      intro u ws hn h; exact nopt_complete 1 u ws hn h
    | succ k =>
      intro u ws hn h
      rw [reduced]
      split
      · exact nopt_complete _ _ _ hn h
      · rw [noKill h]
        simp only [Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true, List.any_eq_true]
        by_cases hg : ws = [M60]
        · left; simp [hg]
        · right
          obtain ⟨c,hc,hnd,ht⟩ := step_kidsL hn h hg
          exact ⟨c, hc, ih c.1 c.2 hnd ht⟩

def goodBank (a b fuel : Nat) (xs : List Nat) :=
  (xs.sublists.filter (rootAt fuel)).all (fun l => !reduced a b fuel true l)

lemma noBuildFast (a b : Nat) {k : Nat} {xs : List Nat} (hnd : xs.Nodup) (hc : goodBank a b k xs = true)
    (hb : build bopP uopP M60 k true xs.toFinset) : False := by
  obtain ⟨S, hS, hlive⟩ := compress hb
  let l := xs.filter (fun x => decide (x ∈ S))
  have hl_sub : l ∈ xs.sublists := List.mem_sublists.mpr List.filter_sublist
  have hl_nd : l.Nodup := hnd.filter _
  have hl_fs : l.toFinset = S := by
    ext x; simp only [l, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    exact ⟨fun h => h.2, fun h => ⟨List.mem_toFinset.mp (hS h), h⟩⟩
  have hlive' : live bopP uopP M60 k true l.toFinset := hl_fs ▸ hlive
  have hcard : l.length ≤ k + 1 := by rw [← List.toFinset_card_of_nodup hl_nd]; exact live_card hlive'
  have hne : l.isEmpty = false := by
    cases hl : l
    · exfalso
      have h1 := ncuts1_of_live hlive'
      rw [hl, ncuts_nil] at h1; exact hM60_proper.1 h1.symm
    · rfl
  have hok : rootAt k l = true := by
    unfold rootAt
    simp only [hne, Bool.not_false, Bool.true_and, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq]
    refine ⟨⟨hcard, ?_⟩, ?_⟩
    · cases hlen : Nat.beq l.length (k + 1)
      · simp only [Bool.not_false]; exact ncuts1_of_live hlive'
      · simp only [Bool.not_true]; exact ncuts0_of_live hl_nd hlive' (Or.inr (Nat.beq_eq.mp hlen))
    · split_ifs with h
      · exact disjPair_of_live hl_nd hlive' h
      · rfl
  have hl_root : l ∈ xs.sublists.filter (rootAt k) := List.mem_filter.mpr ⟨hl_sub, hok⟩
  have no := List.all_eq_true.mp hc l hl_root
  rw [reducedComplete a b k true l hl_nd hlive'] at no
  contradiction

lemma localExcludesFast (a b : Nat) {k t m T n cap budget : Nat} {S : Finset Nat} {rows xs : List Nat}
    (hk : k ≤ budget) (ht1 : t ≤ 1) (hn : n &&& m = n) (h0 : T &&& n ≠ 0) (h1 : T &&& n ≠ n)
    (save : budget ≤ cap + (S.filter (Cst n)).card) (length : rows.length = 648)
    (hm : pack rows n = M2) (ht : pack rows (T &&& n) = M60) (nd : xs.Nodup)
    (inputs : ∀ a ∈ S, Available xs.toFinset (pack rows (a &&& n)))
    (checked : goodBank a b cap xs = true) (h : Min Z0 m T k t S) : False := by
  obtain ⟨q,u,hq,hu,hs⟩ := h.const hn h0 h1
  apply noBuildFast a b nd checked
  apply build_mono (k := q) _ (by omega)
  apply projectedBuild length hm ht hs (by omega) xs.toFinset
  rintro x (⟨a,ha,rfl⟩ | hx)
  · exact inputs a ha
  · rcases hx with rfl | hx
    · exact Or.inl (pack_zero rows)
    · have eq : x = n := hx
      exact Or.inr (Or.inl (eq ▸ hm))

end ChainWide

namespace WideGlue

open OneNotParam.Table124760
open OneNotParam.Projection124760
open ChainWide





end WideGlue

namespace ChunkGlue

open WideGlue ChainWide

end ChunkGlue

namespace RootGlue

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents
open OneNotParam.Projection124760 OneNotParam.Table124760

def full36 : Nat := 68719476735
def target36 : Nat := 14514288807
def roots36 : List Nat := [63, 4032, 258048, 16515072, 1056964608, 67645734912, 1090785345, 2181570690, 4363141380, 8726282760, 17452565520, 34905131040]
def row36 (i : Fin 36) : Fin 6 := ⟨i.val / 6, by omega⟩
def col36 (i : Fin 36) : Fin 6 := ⟨i.val % 6, by omega⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma circuitSol (D : Circuit) (fan : FanInTwo D)
    (rep : Represents (fun i j : Fin 6 => target36.testBit (6*i.val+j.val)) D) :
    Sol Z0 full36 target36 D.size (PEqualNP.NotBracket.notCount D) (C full36 (roots36.toFinset : Set Nat)) := by
  obtain ⟨gs,o⟩ := D
  have bounded : ∀ x ∈ roots36, x &&& full36 = x := by decide +kernel
  have init : ∀ i : Fin 36, roots36.map (fun x => x.testBit i.val) = oneEach (row36 i) (col36 i) := by decide +kernel
  have idx : ∀ i : Fin 36, 6*(row36 i).val+(col36 i).val = i.val := by decide +kernel
  have hsub := getD_mem (S := {x | x &&& full36 = x}) (ex_sub full36 (gs := gs) bounded) (by simp) o
  have hout : (ex full36 gs roots36).getD o 0 = target36 := by
    apply Nat.eq_of_testBit_eq; intro k
    by_cases h : k < 36
    · have mask : full36.testBit k = true := by
        have eq : full36 = 2^36-1 := by decide
        rw [eq, Nat.testBit_two_pow_sub_one]; exact decide_eq_true h
      rw [← getD_map, ex_bit full36 mask gs roots36 fan, init ⟨k,h⟩]
      have he := rep (row36 ⟨k,h⟩) (col36 ⟨k,h⟩)
      dsimp only at he
      rw [idx ⟨k,h⟩] at he
      exact he
    · have m : full36.testBit k = false := by
        have eq : full36 = 2^36-1 := by decide
        rw [eq, Nat.testBit_two_pow_sub_one]; simp [h]
      have ht : target36 &&& full36 = target36 := by decide
      have hb := congrArg (fun x : Nat => x.testBit k) hsub
      have hbt := congrArg (fun x : Nat => x.testBit k) ht
      simp only [Nat.testBit_and,m,Bool.and_false] at hb hbt
      exact hb.symm.trans hbt
  have hnc : notCountList gs = PEqualNP.NotBracket.notCount ⟨gs, o⟩ := rfl
  rw [← hnc]
  exact ex_sol full36 gs roots36 _ (fun x hx => Or.inl (List.mem_toFinset.mpr hx))
    (Or.inr (Set.mem_insert _ _)) (Or.inr (Set.mem_insert_of_mem _ rfl)) fan ⟨o,hout⟩

def rowStock : List Nat := [63,4032,258048,16515072,1056964608,67645734912]
def colStock : List Nat := [1090785345,2181570690,4363141380,8726282760,17452565520,34905131040]
def rowPairs : List (Nat × Nat) := [(0,6),(5,23),(1,25),(1,31),(6,12),(6,18),(6,24),(6,30),(17,23),(13,25),(13,31),(19,25),(19,31),(26,32)]
def colPairs : List (Nat × Nat) := [(6,7),(24,26),(0,3),(0,4),(6,11),(7,8),(1,3),(1,4),(19,23),(2,3),(2,4),(8,11),(33,34),(3,5),(4,5)]
def rowSets : List (List Nat) := [[63,4032,258048,16515072,1056964608],[63,4032,258048,16515072,67645734912],[63,4032,258048,1056964608,67645734912],[4032,16515072,1056964608,67645734912],[63,4032,16515072,1056964608,67645734912],[63,258048,16515072,1056964608,67645734912],[4032,258048,16515072,1056964608,67645734912],[63,4032,258048,16515072,1056964608,67645734912]]
def colSets : List (List Nat) := [[1090785345,2181570690,4363141380,8726282760,17452565520],[1090785345,2181570690,4363141380,8726282760,34905131040],[1090785345,2181570690,4363141380,17452565520,34905131040],[1090785345,2181570690,8726282760,17452565520,34905131040],[1090785345,4363141380,8726282760,17452565520,34905131040],[2181570690,4363141380,8726282760,17452565520,34905131040],[1090785345,2181570690,4363141380,8726282760,17452565520,34905131040]]
def supports : List Nat := [2015,2031,2039,2042,2043,2045,2046,2047,3039,3055,3063,3066,3067,3069,3070,3071,3551,3567,3575,3578,3579,3581,3582,3583,3807,3823,3831,3834,3835,3837,3838,3839,3935,3951,3959,3962,3963,3965,3966,3967,3999,4015,4023,4026,4027,4029,4030,4031,4063,4079,4087,4090,4091,4093,4094,4095]

def stock (m : Nat) : List Nat :=
  (roots36.zipIdx.filter (fun p => m.testBit p.2)).map Prod.fst

def obligation (m : Nat) : Prop :=
  ∀ k ≤ 13, ∀ t ≤ 1, ¬ Min Z0 full36 target36 k t (stock m).toFinset

def passes (ps : List (Nat × Nat)) (l : List Nat) : Bool :=
  ps.all (fun p => l.any (fun w => w.testBit p.1 != w.testBit p.2))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rowTest :
    (rowStock.sublists.filter (passes rowPairs)).all (fun l => rowSets.contains l) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem colTest :
    (colStock.sublists.filter (passes colPairs)).all (fun l => colSets.contains l) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem combineSets :
    ∀ r ∈ rowSets, ∀ c ∈ colSets, ∃ m ∈ supports, r ++ c = stock m := by decide +kernel

theorem splitPass {l r c : List Nat} (he : l = r ++ c)
    (hr : r.Sublist rowStock) (hc : c.Sublist colStock) (h : passes (rowPairs ++ colPairs) l = true) :
    passes rowPairs r = true ∧ passes colPairs c = true := by
  have hrow : ∀ p ∈ rowPairs, ∀ w ∈ colStock, w.testBit p.1 = w.testBit p.2 := by decide +kernel
  have hcol : ∀ p ∈ colPairs, ∀ w ∈ rowStock, w.testBit p.1 = w.testBit p.2 := by decide +kernel
  constructor
  · apply List.all_eq_true.mpr
    intro p hp
    have h1 := List.all_eq_true.mp h p (List.mem_append_left _ hp)
    obtain ⟨w, hw, sep⟩ := List.any_eq_true.mp h1
    rw [he, List.mem_append] at hw
    refine List.any_eq_true.mpr ⟨w, hw.resolve_right ?_, sep⟩
    intro hmem
    simp [hrow p hp w (hc.subset hmem)] at sep
  · apply List.all_eq_true.mpr
    intro p hp
    have h1 := List.all_eq_true.mp h p (List.mem_append_right _ hp)
    obtain ⟨w, hw, sep⟩ := List.any_eq_true.mp h1
    rw [he, List.mem_append] at hw
    refine List.any_eq_true.mpr ⟨w, hw.resolve_left ?_, sep⟩
    intro hmem
    simp [hcol p hp w (hr.subset hmem)] at sep

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem excludes (closed : ∀ m ∈ supports, obligation m)
    (q u : Nat) (hq : q ≤ 13) (hu : u ≤ 1)
    (hs : Sol Z0 full36 target36 q u (C full36 (roots36.toFinset : Set Nat))) : False := by
  apply rootCases full36 target36 roots36 (rowPairs ++ colPairs) hq hu
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hs
  intro l hl k hk t ht hm
  have hsub := List.mem_sublists.mp (List.mem_filter.mp hl).1
  change l.Sublist (rowStock ++ colStock) at hsub
  obtain ⟨r,c,he,hr,hc⟩ := List.sublist_append_iff.mp hsub
  obtain ⟨pr,pc⟩ := splitPass he hr hc (List.mem_filter.mp hl).2
  have hrow := List.contains_iff_mem.mp (List.all_eq_true.mp rowTest r
    (List.mem_filter.mpr ⟨List.mem_sublists.mpr hr,pr⟩))
  have hcol := List.contains_iff_mem.mp (List.all_eq_true.mp colTest c
    (List.mem_filter.mpr ⟨List.mem_sublists.mpr hc,pc⟩))
  obtain ⟨m,member,stockEq⟩ := combineSets r hrow c hcol
  exact closed m member k hk t ht (he.trans stockEq ▸ hm)

theorem lower (closed : ∀ m ∈ supports, obligation m) (D : Circuit) (fan : FanInTwo D)
    (hn : PEqualNP.NotBracket.notCount D ≤ 1)
    (rep : Represents (fun i j : Fin 6 => target36.testBit (6*i.val+j.val)) D) : 14 ≤ D.size := by
  by_contra! h
  exact excludes closed D.size (PEqualNP.NotBracket.notCount D) (by omega) hn (circuitSol D fan rep)

end RootGlue

namespace ChartGlue

open RootGlue
open OneNotParam.Projection124760
open OneNotParam.Table124760
open ChainWide

def Fits (s m k : Nat) (yes no xs : List Nat) : Prop :=
  let rows := rectRows yes no
  m &&& full36 = m ∧ target36 &&& m ≠ 0 ∧ target36 &&& m ≠ m ∧
  13 ≤ k + (((stock s).toFinset).filter (Cst m)).card ∧
  rows.length = 648 ∧ pack rows m = M2 ∧ pack rows (target36 &&& m) = M60 ∧
  xs.Nodup ∧ ∀ a ∈ (stock s).toFinset, Available xs.toFinset (pack rows (a &&& m))

def quickFits (s m k : Nat) (yes no xs : List Nat) : Prop :=
  m &&& full36 = m ∧ target36 &&& m ≠ 0 ∧ target36 &&& m ≠ m ∧
  13 ≤ k + (((stock s).toFinset).filter (Cst m)).card ∧
  648 = 648 ∧ FastRectangle.value yes no m = M2 ∧ FastRectangle.value yes no (target36 &&& m) = M60 ∧
  xs.Nodup ∧ ∀ a ∈ (stock s).toFinset, Available xs.toFinset (FastRectangle.value yes no (a &&& m))

instance (s m k : Nat) (yes no xs : List Nat) : Decidable (Fits s m k yes no xs) := by
  letI : Decidable (quickFits s m k yes no xs) := by unfold quickFits; infer_instance
  apply decidable_of_iff (quickFits s m k yes no xs)
  simp only [quickFits,Fits,FastRectangle.rowLen,FastRectangle.packed]

theorem certifies {s m k : Nat} {yes no xs : List Nat} (h : Fits s m k yes no xs)
    (checked : goodBank yes.length no.length k xs = true) : obligation s := by
  intro q hq t ht live
  obtain ⟨hn,h0,h1,save,length,hm,hg,nd,inputs⟩ := h
  exact localExcludesFast yes.length no.length (n := m) (cap := k) (rows := rectRows yes no) (xs := xs)
    hq ht hn h0 h1 save length hm hg nd inputs checked live

end ChartGlue

namespace TwinRow

open OneNotParam.Projection124760
open RootGlue

theorem repack {m T q u : Nat} {S : Set Nat} (rows : List Nat) (h : Sol Z0 m T q u S) :
    Sol Z0 (pack rows m) (pack rows T) q u ((pack rows) '' S) := by
  induction h with
  | done ht => exact .done ⟨_, ht, rfl⟩
  | @un q u s a ha _ ih =>
    refine .un (a := pack rows a) ⟨a, ha, rfl⟩ ?_
    simpa only [Set.image_insert_eq, pack_xor] using ih
  | @bi q u s d a b ha hb _ _ ih =>
    refine .bi (d := d) (a := pack rows a) (b := pack rows b)
      ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩ (al0 _ _ _) ?_
    simpa only [Set.image_insert_eq, pack_op] using ih

theorem eliminate {m n T k t : Nat} {S : Finset Nat} (rows : List Nat)
    (hn : n &&& m = n) (nz : T &&& n ≠ 0) (no : T &&& n ≠ n)
    (paid : 0 < (S.filter (Cst n)).card)
    (mask : pack rows n = m) (target : pack rows (T &&& n) = T)
    (roots : ∀ a ∈ S, pack rows (a &&& n) = 0 ∨ pack rows (a &&& n) = m ∨ pack rows (a &&& n) ∈ S)
    (h : Min Z0 m T k t S) : False := by
  obtain ⟨q,u,hq,hu,hs⟩ := h.const hn nz no
  have projected := repack rows hs
  rw [mask,target] at projected
  apply h.2 q (by omega) u hu
  apply projected.mono le_rfl le_rfl
  rintro x ⟨y,hy,rfl⟩
  rcases hy with ⟨a,ha,rfl⟩ | hy
  · rcases roots a ha with hz | ho | hb
    · simp [C,hz]
    · simp [C,ho]
    · exact sub_C m S hb
  · rcases hy with rfl | hy
    · simp [C,pack_zero]
    · have eq : y = n := hy
      simp [C,eq,mask]

def masks : List Nat := [4094,4030,3966,3838,3582,3070,2046,4091,4027,3963,3835,3579,3067,2043]

def removed (s : Nat) := if s.testBit 0 then 0 else 2

def kept (s : Nat) := if s.testBit 0 then 2 else 0

def remaining (s : Nat) := full36 ^^^ (63 <<< (6 * removed s))

def copies (s : Nat) : List Nat :=
  (List.range 36).map fun j => if j / 6 = removed s then 6 * kept s + j % 6 else j

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem twinFacts : ∀ s ∈ masks,
    remaining s &&& full36 = remaining s ∧ target36 &&& remaining s ≠ 0 ∧
    target36 &&& remaining s ≠ remaining s ∧ 0 < ((stock s).toFinset.filter (Cst (remaining s))).card ∧
    pack (copies s) (remaining s) = full36 ∧ pack (copies s) (target36 &&& remaining s) = target36 ∧
    ∀ a ∈ (stock s).toFinset, pack (copies s) (a &&& remaining s) = 0 ∨
      pack (copies s) (a &&& remaining s) = full36 ∨ pack (copies s) (a &&& remaining s) ∈ (stock s).toFinset := by
  decide +kernel

theorem closed {s : Nat} (hs : s ∈ masks) : obligation s := by
  intro k _ t _ h
  obtain ⟨hn,nz,no,paid,mask,target,input⟩ := twinFacts s hs
  exact eliminate (copies s) hn nz no paid mask target input h

end TwinRow

namespace FastStream

open ChainWide OneNotParam.Table124760
open OneNotParam.Projection124760

def scan (a b : Nat) : Nat → Bool → List Nat → Bool
  | 0,u,ws => nopt 0 u ws
  | 1,u,ws => nopt 1 u ws
  | k+2,u,ws =>
    if k < 2 then nopt (k+2) u ws else if kill a b ws then false else
      stepF u (k+1) (scan a b (k+1) true) (scan a b (k+1) false) ws

theorem same (a b k : Nat) (u : Bool) (ws : List Nat) :
    reduced a b k u ws = scan a b k u ws := by
  induction k generalizing u ws with
  | zero => rfl
  | succ k ih =>
    cases k with
    | zero => rfl
    | succ k =>
      rw [reduced, scan]
      split
      · rfl
      · split
        · rfl
        · rw [stepF_eq]
          congr 2
          funext p
          cases p with
          | mk v ys => cases v <;> exact ih _ _

def verify (a b cap : Nat) (xs : List Nat) :=
  (xs.sublists.filter (rootAt cap)).all (fun ws => !scan a b cap true ws)

theorem checked {a b cap : Nat} {xs : List Nat} (h : verify a b cap xs = true) :
    goodBank a b cap xs = true := by
  simpa only [goodBank,verify,same] using h

end FastStream

namespace CreditWords

open OneNotParam.Table124760

def pos (b : Nat) : Nat → Nat → Nat
  | 0,_ => 0
  | a+1,x => (pos b a (x >>> 1) <<< b) ||| (if x.testBit 0 then (1 <<< b)-1 else 0)

def wordStrip (b n x : Nat) : Nat :=
  if n = 1 then if Nat.testBit x 0 then Nat.sub (Nat.shiftLeft 1 b) 1 else 0
  else
    let spread := Nat.div (Nat.sub (Nat.shiftLeft 1 (Nat.mul (b-1) n)) 1)
      (Nat.sub (Nat.shiftLeft 1 (b-1)) 1)
    let col := Nat.sub (Nat.shiftLeft 1 b) 1
    let picks := Nat.div (Nat.sub (Nat.shiftLeft 1 (Nat.mul b n)) 1) col
    Nat.mul (Nat.land (Nat.mul (Nat.land x (Nat.sub (Nat.shiftLeft 1 n) 1)) spread) picks) col

def stripe (b a x : Nat) : Nat :=
  if b < 3 then pos b a x else
    let n := b-1
    if a ≤ n then wordStrip b a x
    else if a ≤ 2*n then
      Nat.lor (wordStrip b n x)
        (Nat.shiftLeft (wordStrip b (a-n) (Nat.shiftRight x n)) (Nat.mul b n))
    else pos b a x


def packed (a b x : Nat) : Nat :=
  let mask := (1 <<< (a*b))-1
  let fill := M60 ^^^ mask
  let neg := (x >>> a) * (mask/((1 <<< b)-1))
  (stripe b a x ||| (if x.testBit 0 then fill else 0)) |||
    ((neg ||| (if x.testBit a then fill else 0)) <<< 324)

def pool (a b : Nat) (xs : List Nat) := xs.map (packed a b)

end CreditWords

namespace Local2043
open CreditWords ChainWide
def bank := [pword 66571993088 13300543884,pword 2095104 26601087768,pword 68717379584 35468117024,pword 1984 53202175536,pword 2082406400 66502719421]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : goodBank 7 5 8 bank = true := FastStream.checked (by decide +kernel)
end Local2043

namespace Local2047
open CreditWords ChainWide
def bank := [pword 68182605824 10821964840,pword 4194048 12986357808,pword 4161536 35712483972,pword 68715282432 51945431232,pword 532709120 68178378493,pword 68719476481 64931789041]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : goodBank 5 7 8 bank = true := FastStream.checked (by decide +kernel)
end Local2047

namespace Local3551
open OneNotParam.Table124760 OneNotParam.Projection124760 ChainWide

def bank : List Nat := [pword 2031616 676500,pword 1984 811800,pword 2095104 1082400,pword 65472 2029501]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : goodBank 4 5 7 bank = true := by decide +kernel

end Local3551

namespace Local3575
open OneNotParam.Table124760 OneNotParam.Projection124760 ChainWide

def bank : List Nat := [pword 516096 49932,pword 8064 99864,pword 524161 332880,pword 516096 399456]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : goodBank 3 6 7 bank = true := by decide +kernel

end Local3575

namespace Local3581
open CreditWords ChainWide
def bank := [pword 2114445312 4363141380,pword 135291477888 17452565520,pword 33546240 26178848280,pword 137405923201 69810262080,pword 137405399040 104715393120]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : goodBank 6 6 8 bank = true := FastStream.checked (by decide +kernel)
end Local3581

namespace Local3823
open CreditWords ChainWide
def bank := [pword 135291477888 17452565520,pword 33546240 26178848280,pword 137438437249 34905131040,pword 33030144 74173403460,pword 137405399040 104715393120]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : goodBank 6 6 8 bank = true := FastStream.checked (by decide +kernel)
end Local3823

namespace Local3831
open OneNotParam.Table124760 OneNotParam.Projection124760 ChainWide

def bank : List Nat := [pword 135291469824 21815706900,pword 33546240 26178848280,pword 524160 34905131040,pword 137405399040 104715393120,pword 33030144 65447120701]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : goodBank 6 6 8 bank = true := by decide +kernel

end Local3831

namespace Local3837
open OneNotParam.Table124760 OneNotParam.Projection124760 ChainWide

def bank : List Nat := [pword 131041 279620,pword 7680 838860,pword 2088960 1118480,pword 480 1677720]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : goodBank 5 4 7 bank = true := by decide +kernel

end Local3837

namespace Local3965
open OneNotParam.Table124760 OneNotParam.Projection124760 ChainWide

def bank : List Nat := [pword 8064 149796,pword 458864 149796,pword 516096 299592,pword 64512 449389]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : goodBank 6 3 7 bank = true := by decide +kernel

end Local3965

namespace Local4079
open CreditWords ChainWide
def bank := [pword 68182605824 6493178904,pword 4194048 12986357808,pword 4161536 18397340228,pword 68719476481 43287859360,pword 68715282432 51945431232,pword 532709120 68178378493]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : goodBank 5 7 8 bank = true := FastStream.checked (by decide +kernel)
end Local4079

namespace Local4087
open CreditWords ChainWide
def bank := [pword 66571995072 4433514628,pword 67043328 13300543884,pword 68654464961 17734058512,pword 63488 44335146280,pword 68652367872 53202175536,pword 2082406400 66502719421]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : goodBank 7 5 8 bank = true := FastStream.checked (by decide +kernel)
end Local4087

namespace Local4093
open CreditWords ChainWide
def bank := [pword 65013696 8867029256,pword 66571993088 22167573140,pword 2095104 26601087768,pword 68717379584 35468117024,pword 2082406400 66502719421,pword 68719474689 62069204793]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : goodBank 7 5 8 bank = true := FastStream.checked (by decide +kernel)
end Local4093

namespace Families
open ChartGlue RootGlue ChainWide

theorem closed2015 : obligation 2015 :=
  certifies (m := 45812809728) (k := 7) (yes := [33,29,19]) (no := [35,31,25,27,23,21])
    (xs := Local3575.bank) (by decide +kernel) Local3575.checked
theorem closed2031 : obligation 2031 :=
  certifies (m := 596379840) (k := 7) (yes := [29,24,11,7,19,18]) (no := [25,6,23])
    (xs := Local3965.bank) (by decide +kernel) Local3965.checked
theorem closed2039 : obligation 2039 :=
  certifies (m := 45812809728) (k := 7) (yes := [19,29,33]) (no := [23,21,27,25,35,31])
    (xs := Local3575.bank) (by decide +kernel) Local3575.checked
theorem closed2045 : obligation 2045 :=
  certifies (m := 596379840) (k := 7) (yes := [11,7,29,24,18,19]) (no := [6,25,23])
    (xs := Local3965.bank) (by decide +kernel) Local3965.checked
theorem closed2047 : obligation 2047 :=
  certifies (m := 50175934464) (k := 8) (yes := [29,20,19,32,33]) (no := [26,25,27,23,21,35,31])
    (xs := Local2047.bank) (by decide +kernel) Local2047.checked
theorem closed3055 : obligation 3055 :=
  certifies (m := 869010624) (k := 8) (yes := [29,24,7,11,19,18]) (no := [28,25,10,6,22,23])
    (xs := Local3581.bank) (by decide +kernel) Local3581.checked
theorem closed3063 : obligation 3063 :=
  certifies (m := 869010624) (k := 8) (yes := [19,18,11,7,29,24]) (no := [22,23,10,6,28,25])
    (xs := Local3581.bank) (by decide +kernel) Local3581.checked
theorem closed3069 : obligation 3069 :=
  certifies (m := 869010624) (k := 8) (yes := [7,11,18,19,24,29]) (no := [10,6,22,23,28,25])
    (xs := Local3581.bank) (by decide +kernel) Local3581.checked
theorem closed3551 : obligation 3551 :=
  certifies (m := 45108166698) (k := 7) (yes := [33,19,1,5]) (no := [31,35,21,23,3])
    (xs := Local3551.bank) (by decide +kernel) Local3551.checked
theorem closed3567 : obligation 3567 :=
  certifies (m := 45812809728) (k := 7) (yes := [29,33,19]) (no := [27,25,31,35,21,23])
    (xs := Local3575.bank) (by decide +kernel) Local3575.checked
theorem closed3575 : obligation 3575 :=
  certifies (m := 45812809728) (k := 7) (yes := [19,33,29]) (no := [21,23,35,31,27,25])
    (xs := Local3575.bank) (by decide +kernel) Local3575.checked
theorem closed3581 : obligation 3581 :=
  certifies (m := 732695232) (k := 8) (yes := [7,11,18,19,24,29]) (no := [9,6,21,23,27,25])
    (xs := Local3581.bank) (by decide +kernel) Local3581.checked
theorem closed3583 : obligation 3583 :=
  certifies (m := 45812809770) (k := 8) (yes := [33,1,19,5,29]) (no := [3,21,27,25,31,23,35])
    (xs := Local4079.bank) (by decide +kernel) Local4079.checked
theorem closed3807 : obligation 3807 :=
  certifies (m := 41439725952) (k := 7) (yes := [32,29,11,7]) (no := [35,31,26,25,8])
    (xs := Local3551.bank) (by decide +kernel) Local3551.checked
theorem closed3823 : obligation 3823 :=
  certifies (m := 42530245056) (k := 8) (yes := [29,24,11,7,32,30]) (no := [26,25,8,6,35,31])
    (xs := Local3823.bank) (by decide +kernel) Local3823.checked
theorem closed3831 : obligation 3831 :=
  certifies (m := 49404185472) (k := 8) (yes := [20,19,7,11,32,33]) (no := [23,21,8,9,31,35])
    (xs := Local3831.bank) (by decide +kernel) Local3831.checked
theorem closed3837 : obligation 3837 :=
  certifies (m := 40812153216) (k := 7) (yes := [7,11,32,20,19]) (no := [8,31,35,23])
    (xs := Local3837.bank) (by decide +kernel) Local3837.checked
theorem closed3935 : obligation 3935 :=
  certifies (m := 45812809728) (k := 7) (yes := [33,19,29]) (no := [31,35,23,21,25,27])
    (xs := Local3575.bank) (by decide +kernel) Local3575.checked
theorem closed3951 : obligation 3951 :=
  certifies (m := 45812809728) (k := 7) (yes := [29,19,33]) (no := [25,27,21,23,31,35])
    (xs := Local3575.bank) (by decide +kernel) Local3575.checked
theorem closed3959 : obligation 3959 :=
  certifies (m := 596379840) (k := 7) (yes := [19,18,7,11,29,24]) (no := [23,6,25])
    (xs := Local3965.bank) (by decide +kernel) Local3965.checked
theorem closed3965 : obligation 3965 :=
  certifies (m := 596379840) (k := 7) (yes := [7,11,19,18,24,29]) (no := [6,23,25])
    (xs := Local3965.bank) (by decide +kernel) Local3965.checked
theorem closed3999 : obligation 3999 :=
  certifies (m := 46182170667) (k := 8) (yes := [30,33,18,19,0,1,5]) (no := [31,35,23,21,3])
    (xs := Local2043.bank) (by decide +kernel) Local2043.checked
theorem closed4015 : obligation 4015 :=
  certifies (m := 596379840) (k := 7) (yes := [24,29,18,19,7,11]) (no := [25,23,6])
    (xs := Local3965.bank) (by decide +kernel) Local3965.checked
theorem closed4023 : obligation 4023 :=
  certifies (m := 596379840) (k := 7) (yes := [18,19,24,29,11,7]) (no := [23,25,6])
    (xs := Local3965.bank) (by decide +kernel) Local3965.checked
theorem closed4029 : obligation 4029 :=
  certifies (m := 37590141120) (k := 7) (yes := [7,11,30,18,19]) (no := [6,31,35,23])
    (xs := Local3837.bank) (by decide +kernel) Local3837.checked
theorem closed4031 : obligation 4031 :=
  certifies (m := 38177343680) (k := 8) (yes := [18,24,30,7,19,11,29]) (no := [6,25,31,23,35])
    (xs := Local4087.bank) (by decide +kernel) Local4087.checked
theorem closed4063 : obligation 4063 :=
  certifies (m := 45812809770) (k := 8) (yes := [33,1,19,5,29]) (no := [3,21,27,31,25,35,23])
    (xs := Local2047.bank) (by decide +kernel) Local2047.checked
theorem closed4079 : obligation 4079 :=
  certifies (m := 50175934464) (k := 8) (yes := [29,20,19,32,33]) (no := [26,25,27,21,23,31,35])
    (xs := Local4079.bank) (by decide +kernel) Local4079.checked
theorem closed4087 : obligation 4087 :=
  certifies (m := 664537536) (k := 8) (yes := [19,18,20,11,7,29,24]) (no := [23,6,8,25,26])
    (xs := Local4087.bank) (by decide +kernel) Local4087.checked
theorem closed4093 : obligation 4093 :=
  certifies (m := 38177343680) (k := 8) (yes := [7,19,11,29,18,24,30]) (no := [25,31,23,35,6])
    (xs := Local4093.bank) (by decide +kernel) Local4093.checked
end Families

namespace Ledger
open RootGlue

def ready : List Nat := [2015,2031,2039,2043,2045,2046,2047,3055,3063,3067,3069,3070,3551,3567,3575,3579,3581,3582,3583,3807,3823,3831,3835,3837,3838,3935,3951,3959,3963,3965,3966,3999,4015,4023,4027,4029,4030,4031,4063,4079,4087,4091,4093,4094]
def pending : List Nat := [2042,3039,3066,3071,3578,3834,3839,3962,3967,4026,4090,4095]

theorem discharge {s : Nat} (found : s ∈ ready) : obligation s := by
  simp only [ready, List.mem_cons, List.not_mem_nil, or_false] at found
  rcases found with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Families.closed2015
  · exact Families.closed2031
  · exact Families.closed2039
  · exact TwinRow.closed (by decide)
  · exact Families.closed2045
  · exact TwinRow.closed (by decide)
  · exact Families.closed2047
  · exact Families.closed3055
  · exact Families.closed3063
  · exact TwinRow.closed (by decide)
  · exact Families.closed3069
  · exact TwinRow.closed (by decide)
  · exact Families.closed3551
  · exact Families.closed3567
  · exact Families.closed3575
  · exact TwinRow.closed (by decide)
  · exact Families.closed3581
  · exact TwinRow.closed (by decide)
  · exact Families.closed3583
  · exact Families.closed3807
  · exact Families.closed3823
  · exact Families.closed3831
  · exact TwinRow.closed (by decide)
  · exact Families.closed3837
  · exact TwinRow.closed (by decide)
  · exact Families.closed3935
  · exact Families.closed3951
  · exact Families.closed3959
  · exact TwinRow.closed (by decide)
  · exact Families.closed3965
  · exact TwinRow.closed (by decide)
  · exact Families.closed3999
  · exact Families.closed4015
  · exact Families.closed4023
  · exact TwinRow.closed (by decide)
  · exact Families.closed4029
  · exact TwinRow.closed (by decide)
  · exact Families.closed4031
  · exact Families.closed4063
  · exact Families.closed4079
  · exact Families.closed4087
  · exact TwinRow.closed (by decide)
  · exact Families.closed4093
  · exact TwinRow.closed (by decide)

theorem finish (other : ∀ m ∈ pending, obligation m) : ∀ m ∈ supports, obligation m := by
  intro m hm
  have all : ∀ i ∈ supports, i ∈ ready ∨ i ∈ pending := by decide +kernel
  exact (all m hm).elim discharge (other m)

end Ledger

end PEqualNP.Outside.V_meta_124919__k14_aux

namespace PEqualNP.Outside.V_meta_124919__k14_aux

namespace ZeroLift

open OneNotParam.Projection124760

theorem cutSol {m n T q u : Nat} {s : Set Nat} (hn : n &&& m = n)
    (run : Sol Z0 m T q u s) :
    Sol Z0 n (T &&& n) q u ((fun x => x &&& n) '' s) := by
  induction run with
  | done ht => exact .done ⟨_, ht, rfl⟩
  | @un q u s a ha _ ih =>
    refine .un (a := a &&& n) ?_ ?_
    · exact ⟨a, ha, rfl⟩
    · simpa only [Set.image_insert_eq, and_neg hn] using ih
  | @bi q u s d a b ha hb _ _ ih =>
    refine .bi (d := d) (a := a &&& n) (b := b &&& n) ?_ ?_ (al0 _ _ _) ?_
    · exact ⟨a, ha, rfl⟩
    · exact ⟨b, hb, rfl⟩
    · simpa only [Set.image_insert_eq, and_op] using ih

theorem cutAvailable {m n : Nat} {S : Finset Nat} (f : Nat → Nat)
    (hn : n &&& m = n) (low : ∀ x ∈ S, f x &&& n = x) :
    (fun x => x &&& n) '' C m (S.image f) ⊆ C n S := by
  rintro x ⟨y, (hy | hy), rfl⟩
  · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy
    change f z &&& n ∈ C n (S : Set Nat)
    rw [low z hz]
    exact sub_C n _ hz
  · rcases hy with rfl | hy
    · simp [C]
    · have h : y = m := hy
      change y &&& n ∈ C n (S : Set Nat)
      rw [h, Nat.and_comm, hn]
      simp [C]

theorem liftLive {n m T k t : Nat} {S : Finset Nat} (hn : n &&& m = n)
    (h : Min Z0 n T k t S) (f : Nat → Nat)
    (low : ∀ x ∈ S, f x &&& n = x) (bound : ∀ x ∈ S, f x &&& m = f x) :
    ∃ z, z &&& n = T ∧ z &&& m = z ∧ Live Z0 m z k t (S.image f) := by
  obtain ⟨live, minimal⟩ := h
  induction live generalizing f with
  | stop =>
    refine ⟨f T, low _ (by simp), bound _ (by simp), ?_⟩
    simpa using (Live.stop : Live Z0 m (f T) 0 0 {f T})
  | @un k t a U live ih =>
    have step : Un n a (insert a U) (insert (a ^^^ n) U) := ⟨U, rfl, rfl⟩
    have fresh : a ^^^ n ∉ U := fun hm => step.fresh live minimal (sub_C _ _ (by simp [hm]))
    let g (x : Nat) := if x = a ^^^ n then f a ^^^ m else f x
    have eqU : U.image g = U.image f := by
      apply Finset.image_congr
      intro x hx
      have ne : x ≠ a ^^^ n := fun e => fresh (e ▸ hx)
      simp [g, ne]
    have ha := low a (by simp)
    have hb := bound a (by simp)
    have gn : ∀ x ∈ insert (a ^^^ n) U, g x &&& n = x := by
      intro x hx
      by_cases e : x = a ^^^ n
      · subst x; simp [g, and_neg hn, ha]
      · simpa [g, e] using low x (Finset.mem_insert_of_mem (Finset.mem_of_mem_insert_of_ne hx e))
    have gm : ∀ x ∈ insert (a ^^^ n) U, g x &&& m = g x := by
      intro x hx
      by_cases e : x = a ^^^ n
      · subst x; simp [g, and_neg (Nat.and_self m), hb]
      · simpa [g, e] using bound x (Finset.mem_insert_of_mem (Finset.mem_of_mem_insert_of_ne hx e))
    obtain ⟨z, lz, bz, run⟩ := ih g gn gm (step.min live minimal).2
    rw [Finset.image_insert, eqU] at run
    simp only [g, ite_eq_left rfl] at run
    refine ⟨z, lz, bz, ?_⟩
    rw [Finset.image_insert]
    exact .un run
  | @bi k t d a b U ab allow live ih =>
    have step : Bi Z0 d a b (insert a (insert b U)) (insert (op d a b) U) := ⟨ab, U, rfl, rfl, allow⟩
    have fresh : op d a b ∉ U := fun hm => step.fresh live minimal (sub_C _ _ (by simp [hm]))
    let g (x : Nat) := if x = op d a b then op d (f a) (f b) else f x
    have eqU : U.image g = U.image f := by
      apply Finset.image_congr
      intro x hx
      have ne : x ≠ op d a b := fun e => fresh (e ▸ hx)
      simp [g, ne]
    have la := low a (by simp)
    have lb := low b (by simp)
    have ba := bound a (by simp)
    have bb := bound b (by simp)
    have gn : ∀ x ∈ insert (op d a b) U, g x &&& n = x := by
      intro x hx
      by_cases e : x = op d a b
      · subst x; simp [g, and_op, la, lb]
      · simpa [g, e] using low x (by simp [Finset.mem_of_mem_insert_of_ne hx e])
    have gm : ∀ x ∈ insert (op d a b) U, g x &&& m = g x := by
      intro x hx
      by_cases e : x = op d a b
      · subst x; simp [g, and_op, ba, bb]
      · simpa [g, e] using bound x (by simp [Finset.mem_of_mem_insert_of_ne hx e])
    obtain ⟨z, lz, bz, run⟩ := ih g gn gm (step.min live minimal).2
    rw [Finset.image_insert, eqU] at run
    simp only [g, ite_eq_left rfl] at run
    have distinct : f a ≠ f b := fun e => ab (la.symm.trans ((congrArg (fun x => x &&& n) e).trans lb))
    refine ⟨z, lz, bz, ?_⟩
    rw [Finset.image_insert, Finset.image_insert]
    exact .bi distinct (al0 _ _ _) run

theorem liftMin {n m T k t : Nat} {S : Finset Nat} (hn : n &&& m = n)
    (h : Min Z0 n T k t S) (f : Nat → Nat)
    (low : ∀ x ∈ S, f x &&& n = x) (bound : ∀ x ∈ S, f x &&& m = f x) :
    ∃ z, z &&& n = T ∧ z &&& m = z ∧ Min Z0 m z k t (S.image f) := by
  obtain ⟨z, lz, bz, run⟩ := liftLive hn h f low bound
  refine ⟨z, lz, bz, run, ?_⟩
  intro q hq u hu sol
  have proj := cutSol hn sol
  rw [lz] at proj
  exact h.2 q hq u hu (proj.mono le_rfl le_rfl (cutAvailable f hn low))

end ZeroLift

namespace CounterCore

open OneNotParam.Projection124760
open OneNotParam.Table124760
open ChainWide RootGlue

def half (n : Nat) : Nat := if n % 2 = 0 then n/2 else M60 ^^^ (n/2)

def word (lo hi : Nat) : Nat := half lo ||| ((half hi) <<< 324)

structure Machine where
  positives : Nat
  negatives : Nat
  cap : Nat
  bank : List Nat
  certified : goodBank positives negatives cap bank = true

structure Chart where
  area : Nat
  yes : List Nat
  no : List Nat
  machine : Machine

def Fits (M T : Nat) (S : Finset Nat) (c : Chart) : Prop :=
  let n := c.area
  let rows := rectRows c.yes c.no
  n &&& M = n ∧ T &&& n ≠ 0 ∧ T &&& n ≠ n ∧
  13 ≤ c.machine.cap + (S.filter (Cst n)).card ∧
  rows.length = 648 ∧ pack rows n = M2 ∧ pack rows (T &&& n) = M60 ∧
  c.machine.bank.Nodup ∧ ∀ a ∈ S, Available c.machine.bank.toFinset (pack rows (a &&& n))

def quickFits (M T : Nat) (S : Finset Nat) (c : Chart) : Prop :=
  let n := c.area
  n &&& M = n ∧ T &&& n ≠ 0 ∧ T &&& n ≠ n ∧
  13 ≤ c.machine.cap + (S.filter (Cst n)).card ∧
  648 = 648 ∧ FastRectangle.value c.yes c.no n = M2 ∧ FastRectangle.value c.yes c.no (T &&& n) = M60 ∧
  c.machine.bank.Nodup ∧ ∀ a ∈ S, Available c.machine.bank.toFinset (FastRectangle.value c.yes c.no (a &&& n))

instance (M T : Nat) (S : Finset Nat) (c : Chart) : Decidable (Fits M T S c) := by
  letI : Decidable (quickFits M T S c) := by unfold quickFits; infer_instance
  apply decidable_of_iff (quickFits M T S c)
  simp only [quickFits,Fits,FastRectangle.rowLen,FastRectangle.packed]

theorem chartRulesOut {M T k t : Nat} {S : Finset Nat} {c : Chart} (fit : Fits M T S c)
    (hk : k ≤ 13) (ht : t ≤ 1) (h : Min Z0 M T k t S) : False := by
  obtain ⟨hn,h0,h1,save,len,hm,hg,nd,input⟩ := fit
  exact localExcludesFast c.machine.positives c.machine.negatives (n := c.area) (cap := c.machine.cap)
    (rows := rectRows c.yes c.no) (xs := c.machine.bank) hk ht hn h0 h1 save len hm hg nd
    input c.machine.certified h

def Case (M T : Nat) (S : Finset Nat) : Prop :=
  ∀ k ≤ 13, ∀ t ≤ 1, ¬ Min Z0 M T k t S

theorem extendCases (s count M : Nat) (S : Finset Nat) (f : Nat → Nat)
    (fits : full36 &&& M = full36)
    (project : ∀ x ∈ (stock s).toFinset, f x &&& full36 = x)
    (inside : ∀ x ∈ (stock s).toFinset, f x &&& M = f x)
    (image : (stock s).toFinset.image f = S) (limit : M < 68719476736 * count)
    (closed : ∀ b : Fin count, Case M (target36 + 68719476736*b.val) S) : obligation s := by
  intro k hk t ht h
  obtain ⟨z,hz,hb,run⟩ := ZeroLift.liftMin fits h f project inside
  rw [image] at run
  have modEq : z % 2^36 = target36 := by
    rw [← Nat.and_two_pow_sub_one_eq_mod]
    exact hz
  change z % 68719476736 = target36 at modEq
  have small : z < count * 68719476736 := by
    rw [Nat.mul_comm]
    exact lt_of_le_of_lt (hb.symm.trans_le Nat.and_le_right) limit
  have hbnd := (Nat.div_lt_iff_lt_mul (by decide : 0 < 68719476736)).2 small
  have eq := Nat.mod_add_div z 68719476736
  rw [modEq] at eq
  exact closed ⟨z/68719476736,hbnd⟩ k hk t ht (eq.symm ▸ run)

end CounterCore

namespace PaidOracle

open OneNotParam.Projection124760
open OneNotParam.Table124760 ChainWide

def Strong (n T lower quota : Nat) (S : Finset Nat) : Prop :=
  ∀ q < lower, ∀ u ≤ quota, ¬ Sol Z0 n (T &&& n) q u (C n (Im n S))

def FreeOn (n z : Nat) (S : Finset Nat) : Prop :=
  z &&& n = 0 ∨ z &&& n = n ∨ ∃ w ∈ S, w &&& n = z &&& n

instance (n z : Nat) (S : Finset Nat) : Decidable (FreeOn n z S) := by
  unfold FreeOn
  infer_instance

theorem inStock {n z : Nat} {S : Finset Nat} (hz : FreeOn n z S) : z &&& n ∈ C n (Im n S) := by
  rcases hz with e | e | ⟨a,ha,e⟩
  · simp [C,e]
  · simp [C,e]
  · rw [← e]
    exact Im_mem ha

def price (n z bound : Nat) (S : Finset Nat) := if FreeOn n z S then bound else bound-1

theorem descendBinary {n m T bound quota a b : Nat} {S S' : Finset Nat} {d : Bool}
    (prior : Strong n T bound quota S) (step : Bi Z0 d a b S S') :
    Strong n T (price n (op d a b) bound S) quota S' := by
  intro q hq u hu sol
  unfold price at hq
  split at hq
  · rename_i free
    exact prior q hq u hu (sol.mono le_rfl le_rfl (C_Im_sub step.sub.2.2 (inStock free) subset_rfl))
  · exact prior (q+1) (by omega) u hu (step.im sol)

theorem descendUnary {n m T bound a : Nat} {S S' : Finset Nat} (hn : n &&& m = n)
    (prior : Strong n T bound 1 S) (step : Un m a S S') :
    Strong n T (price n (a ^^^ m) bound S) 0 S' := by
  intro q hq u hu sol
  unfold price at hq
  split at hq
  · rename_i free
    exact prior q hq u (by omega) (sol.mono le_rfl le_rfl (C_Im_sub step.sub.2 (inStock free) subset_rfl))
  · exact prior (q+1) (by omega) (u+1) (by omega) (step.im hn sol)


theorem start {n T bound : Nat} {S : Finset Nat} (rows xs : List Nat) (a b : Nat)
    (len : rows.length = 648) (mask : pack rows n = M2) (target : pack rows (T &&& n) = M60)
    (nd : xs.Nodup) (stocks : ∀ z ∈ S, Available xs.toFinset (pack rows (z &&& n)))
    (hc : goodBank a b bound xs = true) : Strong n T (bound+1) 1 S := by
  intro q hq u hu run
  apply noBuildFast a b nd hc
  apply build_mono (k := q) _ (by omega)
  apply projectedBuild len mask target run hu xs.toFinset
  rintro z (⟨v,hv,rfl⟩ | hz)
  · exact stocks v hv
  · rcases hz with rfl | hz
    · exact Or.inl (pack_zero rows)
    · have e : z = n := hz
      exact Or.inr (Or.inl (e ▸ mask))

end PaidOracle

namespace RawBounds

open OneNotParam.Projection124760

theorem cardBound {m T k t : Nat} {S : Finset Nat} (h : Min Z0 m T k t S) :
    S.card + t ≤ k+1 := by
  obtain ⟨run,small⟩ := h
  induction run with
  | stop => simp
  | @un k t a U tail ih =>
    have step : Un m a (insert a U) (insert (a ^^^ m) U) := ⟨U,rfl,rfl⟩
    have ne : a ^^^ m ∉ U := fun hit => step.fresh tail small (Or.inl (by simp [hit]))
    have bound := ih (step.min tail small).2
    rw [Finset.card_insert_of_notMem ne] at bound
    have base := Finset.card_insert_le a U
    omega
  | @bi k t d a b U hab hal tail ih =>
    have step : Bi Z0 d a b (insert a (insert b U)) (insert (op d a b) U) :=
      ⟨hab,U,rfl,rfl,hal⟩
    have ne : op d a b ∉ U := fun hit => step.fresh tail small (Or.inl (by simp [hit]))
    have bound := ih (step.min tail small).2
    rw [Finset.card_insert_of_notMem ne] at bound
    have b1 := Finset.card_insert_le b U
    have b2 := Finset.card_insert_le a (insert b U)
    omega

def inc (p q w : Nat) := w.testBit p = true → w.testBit q = true

theorem opInc {p q x y : Nat} (hx : inc p q x) (hy : inc p q y) (d : Bool) :
    inc p q (op d x y) := by
  unfold inc at *
  cases d <;> simp only [op_bit, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
    Bool.or_eq_true, Bool.cond_false, Bool.cond_true] <;> tauto

theorem monoSol {m T k t p q : Nat} {S : Set Nat} (run : Sol Z0 m T k t S)
    (ht : t = 0) (ok : ∀ x ∈ S, inc p q x) : inc p q T := by
  induction run with
  | done h => exact ok _ h
  | un _ _ _ => omega
  | @bi k t s d a b ha hb _ _ ih =>
    apply ih ht
    rintro x (rfl | h)
    · exact opInc (ok a ha) (ok b hb) d
    · exact ok x h

theorem negMid {m p q r s x : Nat} (mp : m.testBit p = true) (mq : m.testBit q = true)
    (mr : m.testBit r = true) (ms : m.testBit s = true) (h : inc q r x) :
    inc p q (x ^^^ m) ∨ inc r s (x ^^^ m) := by
  unfold inc at *
  simp only [Nat.testBit_xor,mp,mq,mr,ms,Bool.xor_true]
  cases hq : x.testBit q <;> cases hr : x.testBit r <;> simp_all

theorem chainSol {m T k t p q r s : Nat} {S : Set Nat}
    (mp : m.testBit p = true) (mq : m.testBit q = true)
    (mr : m.testBit r = true) (ms : m.testBit s = true)
    (tp : T.testBit p = true) (tq : T.testBit q = false)
    (tr : T.testBit r = true) (ts : T.testBit s = false)
    (run : Sol Z0 m T k t S) (ht : t ≤ 1)
    (ok : ∀ x ∈ S, inc p q x ∧ inc q r x ∧ inc r s x) : False := by
  induction run with
  | done h =>
    have bad := (ok _ h).1 tp
    rw [tq] at bad
    cases bad
  | @un k t W a ha tail _ =>
    rcases negMid mp mq mr ms (ok a ha).2.1 with front | back
    · have bad := monoSol tail (by omega) (fun x hx => hx.elim
        (fun e => e ▸ front) (fun h => (ok x h).1)) tp
      rw [tq] at bad
      cases bad
    · have bad := monoSol tail (by omega) (fun x hx => hx.elim
        (fun e => e ▸ back) (fun h => (ok x h).2.2)) tr
      rw [ts] at bad
      cases bad
  | @bi k t W d a b ha hb _ _ ih =>
    apply ih ht
    rintro x (rfl | h)
    · exact ⟨opInc (ok a ha).1 (ok b hb).1 d,opInc (ok a ha).2.1 (ok b hb).2.1 d,
        opInc (ok a ha).2.2 (ok b hb).2.2 d⟩
    · exact ok x h

end RawBounds

namespace PaidStep

open OneNotParam.Projection124760 PaidOracle

abbrev Credit := Nat × Nat
abbrev Move := Bool × Nat × Finset Nat

def valid (m T u : Nat) (S : Finset Nat) (L : List Credit) : Prop :=
  ∀ e ∈ L, e.1 &&& m = e.1 ∧ T &&& e.1 ≠ 0 ∧ T &&& e.1 ≠ e.1 ∧ Strong e.1 T e.2 u S

def advance (S : Finset Nat) (z : Nat) (L : List Credit) : List Credit :=
  L.map fun e => (e.1, price e.1 z e.2 S)

theorem validBi {m T u a b : Nat} {S S' : Finset Nat} {d : Bool} {L : List Credit}
    (hv : valid m T u S L) (step : Bi Z0 d a b S S') :
    valid m T u S' (advance S (op d a b) L) := by
  intro e he
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp he
  obtain ⟨hn,h0,h1,hb⟩ := hv w hw
  exact ⟨hn,h0,h1,descendBinary (m := m) hb step⟩

theorem validUn {m T a : Nat} {S S' : Finset Nat} {L : List Credit}
    (hv : valid m T 1 S L) (step : Un m a S S') :
    valid m T 0 S' (advance S (a ^^^ m) L) := by
  intro e he
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp he
  obtain ⟨hn,h0,h1,hb⟩ := hv w hw
  exact ⟨hn,h0,h1,descendUnary hn hb step⟩

def keeps (S : Finset Nat) (a : Nat) : Finset (Finset Nat) := {S,S.erase a}

def dropTwo (S : Finset Nat) (a b : Nat) : Finset (Finset Nat) :=
  (keeps S a).biUnion (keeps · b)

def unMoves (m : Nat) (S : Finset Nat) (a : Nat) : Finset Move :=
  let z := a ^^^ m
  if z = 0 ∨ z = m ∨ z ∈ S then ∅ else (keeps S a).image (fun U => (true,z,insert z U))

def biMoves (m : Nat) (S : Finset Nat) (a b : Nat) (d : Bool) : Finset Move :=
  let z := op d a b
  if a = b ∨ z = 0 ∨ z = m ∨ z ∈ S then ∅
  else (dropTwo S a b).image (fun U => (false,z,insert z U))

def moves (m : Nat) (S : Finset Nat) : Finset Move :=
  S.biUnion (unMoves m S) ∪ S.biUnion (fun a => S.biUnion (fun b => Finset.univ.biUnion (biMoves m S a b)))

private theorem keepMem (a : Nat) (V : Finset Nat) : V ∈ keeps (insert a V) a := by
  by_cases h : a ∈ V <;> simp [keeps,h]

private theorem dropMem (a b : Nat) (V : Finset Nat) : V ∈ dropTwo (insert a (insert b V)) a b :=
  Finset.mem_biUnion.mpr ⟨insert b V,keepMem a _,keepMem b _⟩

private theorem fresh {m z : Nat} {S : Finset Nat} (h : z ∉ C m (S : Set Nat)) :
    ¬ (z = 0 ∨ z = m ∨ z ∈ S) := by
  rintro (rfl|rfl|hs)
  · exact h (Or.inr (Or.inl rfl))
  · exact h (Or.inr (Or.inr rfl))
  · exact h (Or.inl hs)

private theorem unMem {m a : Nat} {V : Finset Nat}
    (good : a ^^^ m ∉ C m (insert a V : Finset Nat)) :
    (true,a ^^^ m,insert (a ^^^ m) V) ∈ moves m (insert a V) := by
  apply Finset.mem_union_left
  apply Finset.mem_biUnion.mpr
  refine ⟨a,by simp,?_⟩
  simp only [unMoves,if_neg (fresh good)]
  exact Finset.mem_image.mpr ⟨V,keepMem a _,rfl⟩

private theorem biMem {m a b : Nat} {d : Bool} {V : Finset Nat} (ne : a ≠ b)
    (good : op d a b ∉ C m (insert a (insert b V) : Finset Nat)) :
    (false,op d a b,insert (op d a b) V) ∈ moves m (insert a (insert b V)) := by
  apply Finset.mem_union_right
  apply Finset.mem_biUnion.mpr
  refine ⟨a,by simp,Finset.mem_biUnion.mpr ⟨b,by simp,Finset.mem_biUnion.mpr ⟨d,Finset.mem_univ _,?_⟩⟩⟩
  simp only [biMoves,if_neg (not_or.mpr ⟨ne,fresh good⟩)]
  exact Finset.mem_image.mpr ⟨V,dropMem a b _,rfl⟩

def Necessary (m T quota cap : Nat) (S : Finset Nat) (L : List Credit) : Prop :=
  ∃ k ≤ cap, ∃ t ≤ quota, Min Z0 m T k t S ∧ valid m T quota S L

def nextQuota (u : Nat) (un : Bool) : Nat := if un then 0 else u

theorem descend {m T k u : Nat} {S : Finset Nat} {L : List Credit}
    (hu : u ≤ 1) (no : T ∉ S) (h : Necessary m T u (k+1) S L) :
    ∃ p ∈ moves m S, (p.1 = true → u = 1) ∧
        Necessary m T (nextQuota u p.1) k p.2.2 (advance S p.2.1 L) := by
  obtain ⟨q,hq,t,ht,⟨run,small⟩,hv⟩ := h
  cases run with
  | stop => exact False.elim (no (by simp))
  | @un l v a V tail =>
    have step : Un m a (insert a V) (insert (a ^^^ m) V) := ⟨V,rfl,rfl⟩
    have ub : u = 1 := by omega
    subst u
    exact ⟨_,unMem (step.fresh tail small),fun _ => rfl,
      l,by omega,v,by change v ≤ 0; omega,step.min tail small,validUn hv step⟩
  | @bi l v d a b V ne perm tail =>
    have step : Bi Z0 d a b (insert a (insert b V)) (insert (op d a b) V) := ⟨ne,V,rfl,rfl,perm⟩
    exact ⟨_,biMem ne (step.fresh tail small),by simp,
      l,by omega,_,ht,step.min tail small,validBi hv step⟩

end PaidStep

namespace CreditStart

open OneNotParam.Table124760 OneNotParam.Projection124760
open CounterCore PaidStep PaidOracle
open RootGlue

def Fits (S : Finset Nat) (c : Chart) : Prop :=
  let n := c.area
  let rows := rectRows c.yes c.no
  n &&& M2 = n ∧ M60 &&& n ≠ 0 ∧ M60 &&& n ≠ n ∧
  rows.length = 648 ∧ pack rows n = M2 ∧ pack rows (M60 &&& n) = M60 ∧
  c.machine.bank.Nodup ∧ ∀ x ∈ S, Available c.machine.bank.toFinset (pack rows (x &&& n))

def quickFits (S : Finset Nat) (c : Chart) : Prop :=
  let n := c.area
  n &&& M2 = n ∧ M60 &&& n ≠ 0 ∧ M60 &&& n ≠ n ∧
  648 = 648 ∧ FastRectangle.value c.yes c.no n = M2 ∧ FastRectangle.value c.yes c.no (M60 &&& n) = M60 ∧
  c.machine.bank.Nodup ∧ ∀ x ∈ S, Available c.machine.bank.toFinset (FastRectangle.value c.yes c.no (x &&& n))

instance (S : Finset Nat) (c : Chart) : Decidable (Fits S c) := by
  letI : Decidable (quickFits S c) := by unfold quickFits; infer_instance
  apply decidable_of_iff (quickFits S c)
  simp only [quickFits,Fits,FastRectangle.rowLen,FastRectangle.packed]

def entries (cs : List Chart) : List Credit :=
  cs.map fun c => (c.area,c.machine.cap + 1)

theorem prepare {cs : List Chart} {S : Finset Nat} (ok : ∀ c ∈ cs, Fits S c) :
    valid M2 M60 1 S (entries cs) := by
  intro e he
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp he
  obtain ⟨hn,h0,h1,len,mask,goal,nd,inputs⟩ := ok c hc
  refine ⟨hn,h0,h1,?_⟩
  exact start (rectRows c.yes c.no) c.machine.bank c.machine.positives c.machine.negatives
    len mask goal nd inputs c.machine.certified

theorem noBuild {cap : Nat} {xs : List Nat} (nd : xs.Nodup)
    (subsets : ∀ l ∈ xs.sublists.filter (rootAt cap), l = xs)
    (closed : ¬ live bopP uopP M60 cap true xs.toFinset) :
    ¬ build bopP uopP M60 cap true xs.toFinset := by
  intro hb
  obtain ⟨S,hS,run⟩ := compress hb
  let l := xs.filter fun x => decide (x ∈ S)
  have ln := nd.filter (fun x => decide (x ∈ S))
  change l.Nodup at ln
  have leq : l.toFinset = S := by
    ext x
    simp only [l,List.mem_toFinset,List.mem_filter,decide_eq_true_eq]
    exact ⟨And.right, fun h => ⟨List.mem_toFinset.mp (hS h),h⟩⟩
  have hr : live bopP uopP M60 cap true l.toFinset := leq ▸ run
  have hc : l.length ≤ cap+1 := by rw [← List.toFinset_card_of_nodup ln]; exact live_card hr
  have nonempty : l.isEmpty = false := by
    cases e : l
    · exfalso
      have c := ncuts1_of_live hr
      rw [e,ncuts_nil] at c
      exact hM60_proper.1 c.symm
    · rfl
  have root : rootAt cap l = true := by
    unfold rootAt
    simp only [nonempty,Bool.not_false,Bool.true_and,Bool.and_eq_true,Nat.ble_eq,Nat.beq_eq]
    refine ⟨⟨hc,?_⟩,?_⟩
    · cases he : Nat.beq l.length (cap+1)
      · exact ncuts1_of_live hr
      · exact ncuts0_of_live ln hr (Or.inr (Nat.beq_eq.mp he))
    · split_ifs with h
      · exact disjPair_of_live ln hr h
      · rfl
  have hsub : l ∈ xs.sublists := List.mem_sublists.mpr List.filter_sublist
  exact closed (subsets l (List.mem_filter.mpr ⟨hsub,root⟩) ▸ hr)

theorem original {s m cap : Nat} {ys ns xs : List Nat}
    (fit : ChartGlue.Fits s m cap ys ns xs)
    (stop : ¬ build bopP uopP M60 cap true xs.toFinset) : obligation s := by
  intro k hk t ht h
  obtain ⟨hn,h0,h1,save,len,mask,tar,_,inputs⟩ := fit
  obtain ⟨q,u,hq,hu,sol⟩ := h.const hn h0 h1
  apply stop
  apply build_mono (k := q) _ (by omega)
  apply projectedBuild len mask tar sol (hu.trans ht) xs.toFinset
  rintro x (⟨v,hv,rfl⟩ | hx)
  · exact inputs v hv
  · rcases hx with rfl | hx
    · exact Or.inl (pack_zero _)
    · have eq : x = m := hx
      exact Or.inr (Or.inl (eq ▸ mask))

end CreditStart

namespace LiveCredit

open OneNotParam.Projection124760
open OneNotParam.Table124760
open PaidOracle

private theorem binaryOp {a b z : Nat} (mem : z ∈ bopP a b) :
    ∃ d, z = op d a b := by
  rcases Finset.mem_insert.mp (Finset.mem_filter.mp mem).1 with h | h
  · exact ⟨false,h⟩
  · exact ⟨true,Finset.mem_singleton.mp h⟩

theorem savings {n k : Nat} {flag : Bool} {S : Finset Nat}
    (hn : n &&& M2 = n) (nz : M60 &&& n ≠ 0) (no : M60 &&& n ≠ n)
    (run : live bopP uopP M60 k flag S) :
    ∃ q v, q + (S.filter (Cst n)).card ≤ k ∧ v ≤ (if flag then 1 else 0) ∧
      Sol Z0 n (M60 &&& n) q v (C n (Im n S)) := by
  induction k generalizing flag S with
  | zero =>
    change S = {M60} at run
    subst S
    refine ⟨0,0,?_,Nat.zero_le _,.done (Im_mem (by simp))⟩
    rw [Finset.filter_eq_empty_iff.2]
    · simp
    · intro x hx
      obtain rfl := Finset.mem_singleton.mp hx
      exact fun hc => hc.elim nz no
  | succ k ih =>
    rcases run with skip | ⟨a,ha,b,hb,ne,z,hz,fresh,U,heq,tail⟩
      | ⟨hf,a,ha,z,hz,fresh,U,heq,tail⟩
    · obtain ⟨q,v,hq,hv,hs⟩ := ih skip
      exact ⟨q,v,by omega,hv,hs⟩
    · obtain ⟨d,rfl⟩ := binaryOp hz
      subst S
      have step : Bi Z0 d a b (insert a (insert b U)) (insert (op d a b) U) :=
        ⟨ne,U,rfl,rfl,al0 d a b⟩
      obtain ⟨q,v,hq,hv,hs⟩ := ih tail
      have newWord : op d a b ∉ U := fun h => fresh (by simp [h])
      have count : (U.filter (Cst n)).card ≤ ((insert (op d a b) U).filter (Cst n)).card :=
        Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_insert _ _))
      have ca := Finset.card_insert_le a (U.filter (Cst n))
      have cb := Finset.card_insert_le b (U.filter (Cst n))
      by_cases ac : Cst n a
      · refine ⟨q,v,?_,hv,step.kill (Or.inl ac) hs⟩
        rw [Finset.filter_insert,ite_eq_left ac,Finset.filter_insert]
        by_cases bc : Cst n b
        · rw [ite_eq_left bc]
          rw [Finset.filter_insert,ite_eq_left (op_cst2 d ac bc),
            Finset.card_insert_of_notMem (by simp [newWord])] at hq
          have := Finset.card_insert_le a (insert b (U.filter (Cst n)))
          omega
        · rw [ite_eq_right bc]
          omega
      · rw [Finset.filter_insert,ite_eq_right ac,Finset.filter_insert]
        by_cases bc : Cst n b
        · refine ⟨q,v,?_,hv,step.kill (Or.inr bc) hs⟩
          rw [ite_eq_left bc]
          omega
        · refine ⟨q+1,v,?_,hv,step.im hs⟩
          rw [ite_eq_right bc]
          omega
    · subst flag
      have eq : z = a ^^^ M2 := (Finset.mem_singleton.mp (Finset.mem_filter.mp hz).1).trans (Nat.xor_comm _ _)
      subst z
      subst S
      have step : Un M2 a (insert a U) (insert (a ^^^ M2) U) := ⟨U,rfl,rfl⟩
      obtain ⟨q,v,hq,hv,hs⟩ := ih tail
      have count : (U.filter (Cst n)).card ≤ ((insert (a ^^^ M2) U).filter (Cst n)).card :=
        Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_insert _ _))
      by_cases ac : Cst n a
      · refine ⟨q,v,?_,by simpa using Nat.le_trans hv (by decide : 0 ≤ 1),step.kill hn ac hs⟩
        rw [Finset.filter_insert,ite_eq_left ac]
        have := Finset.card_insert_le a (U.filter (Cst n))
        omega
      · refine ⟨q+1,v+1,?_,by simpa using Nat.succ_le_succ hv,step.im hn hs⟩
        rw [Finset.filter_insert,ite_eq_right ac]
        omega

theorem rejects {n bound cap quota : Nat} {flag : Bool} {S : Finset Nat}
    (hn : n &&& M2 = n) (nz : M60 &&& n ≠ 0) (no : M60 &&& n ≠ n)
    (limit : (if flag then 1 else 0) ≤ quota)
    (localBound : Strong n M60 bound quota S)
    (cut : cap < bound + (S.filter (Cst n)).card) :
    ¬ live bopP uopP M60 cap flag S := by
  intro run
  obtain ⟨q,v,hq,hv,hs⟩ := savings hn nz no run
  exact localBound q (by omega) v (le_trans hv limit) hs

structure Chart where
  area : Nat
  rows : List Nat
  machine : CounterCore.Machine
  submask : area &&& M2 = area
  nonzero : M60 &&& area ≠ 0
  nonfull : M60 &&& area ≠ area
  length : rows.length = 648
  mask : pack rows area = M2
  target : pack rows (M60 &&& area) = M60
  unique : machine.bank.Nodup

def Chart.applies (c : Chart) (cap : Nat) (S : Finset Nat) : Prop :=
  cap ≤ c.machine.cap + (S.filter (Cst c.area)).card ∧
  ∀ v ∈ S, Available c.machine.bank.toFinset (pack c.rows (v &&& c.area))

instance (c : Chart) (cap : Nat) (S : Finset Nat) : Decidable (c.applies cap S) := by
  unfold Chart.applies
  infer_instance




end LiveCredit

namespace EmitCredit

open OneNotParam.Projection124760 OneNotParam.Table124760
open PaidOracle ChainWide

abbrev Credit := Nat × Nat
def quota (flag : Bool) : Nat := if flag then 1 else 0

def Sane (n : Nat) : Prop := n &&& M2 = n ∧ M60 &&& n ≠ 0 ∧ M60 &&& n ≠ n

def Valid (flag : Bool) (ws : List Nat) (credits : List Credit) :=
  ∀ e ∈ credits, Sane e.1 ∧ Strong e.1 M60 e.2 (quota flag) ws.toFinset

def accepts (cap : Nat) (ws : List Nat) (credits : List Credit) : Bool :=
  credits.all fun e => decide (e.2 + (ws.toFinset.filter (Cst e.1)).card ≤ cap)

theorem accepted {cap : Nat} {flag : Bool} {ws : List Nat} {credits : List Credit}
    (valid : Valid flag ws credits) (h : live bopP uopP M60 cap flag ws.toFinset) :
    accepts cap ws credits = true := by
  apply List.all_eq_true.mpr
  intro e he
  apply decide_eq_true
  by_contra! no
  obtain ⟨⟨hn,nz,nf⟩,lower⟩ := valid e he
  exact LiveCredit.rejects hn nz nf le_rfl lower no h

def fresh (p c : List Nat) := c.filter fun w => !p.contains w

def free (p : List Nat) (n w : Nat) : Bool :=
  let v := w &&& n
  v == 0 || v == n || p.any (fun x => x &&& n == v)

theorem freeProof {p n w} (h : free p n w = true) : FreeOn n w p.toFinset := by
  unfold free at h
  simp only [Bool.or_eq_true, beq_iff_eq, List.any_eq_true] at h
  rcases h with (h | h) | ⟨v,hv,eq⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr ⟨v,List.mem_toFinset.mpr hv,eq⟩)

private theorem zeroStrong (n quota : Nat) (s : Finset Nat) : Strong n M60 0 quota s :=
  fun _ h => (Nat.not_lt_zero _ h).elim

private theorem subfree {p c : List Nat} {n : Nat}
    (h : (fresh p c).all (free p n) = true) :
    C n (Im n c.toFinset) ⊆ C n (Im n p.toFinset) := by
  rintro v (⟨w,hw,rfl⟩ | fixed)
  · by_cases prior : w ∈ p
    · exact Im_mem (List.mem_toFinset.mpr prior)
    · have mem : w ∈ fresh p c := List.mem_filter.mpr ⟨List.mem_toFinset.mp hw,by simp [prior]⟩
      exact inStock (freeProof (List.all_eq_true.mp h _ mem))
  · exact Or.inr fixed

private theorem subsingle {p c : List Nat} {z : Nat} (one : fresh p c = [z]) :
    c.toFinset ⊆ insert z p.toFinset := by
  intro w wh
  by_cases prior : w ∈ p
  · exact Finset.mem_insert_of_mem (List.mem_toFinset.mpr prior)
  · have mem : w ∈ fresh p c := List.mem_filter.mpr ⟨List.mem_toFinset.mp wh,by simp [prior]⟩
    rw [one,List.mem_singleton] at mem
    exact Finset.mem_insert.mpr (Or.inl mem)

def generated (parent child : Bool) (p : List Nat) (z : Nat) : Bool :=
  (parent && !child && p.any (fun a => z == (a ^^^ M2))) ||
  p.any (fun a => p.any (fun b => z == (a &&& b) || z == (a ||| b)))

def Emitted (parent child : Bool) (p : List Nat) (z : Nat) : Prop :=
  (parent = true ∧ child = false ∧ ∃ a ∈ p, z = a ^^^ M2) ∨
  ∃ d, ∃ a ∈ p, ∃ b ∈ p, z = op d a b

theorem emitted {parent child p z} (h : generated parent child p z = true) :
    Emitted parent child p z := by
  unfold generated at h
  simp only [Bool.or_eq_true,Bool.and_eq_true,Bool.not_eq_true',List.any_eq_true,beq_iff_eq] at h
  rcases h with ⟨⟨a,b⟩,rest⟩ | ⟨a,ha,b,hb,rest⟩
  · exact Or.inl ⟨a,b,rest⟩
  · rcases rest with e | e
    · exact Or.inr ⟨false,a,ha,b,hb,e⟩
    · exact Or.inr ⟨true,a,ha,b,hb,e⟩

private theorem pay {parent child p c z n bound} (sane : Sane n)
    (le : quota child ≤ quota parent) (one : fresh p c = [z])
    (gate : Emitted parent child p z) (prior : Strong n M60 bound (quota parent) p.toFinset) :
    Strong n M60 (bound-1) (quota child) c.toFinset := by
  intro q hq u hu run
  have sub := subsingle one
  rcases gate with ⟨rfl,rfl,a,ha,rfl⟩ | ⟨d,a,ha,b,hb,rfl⟩
  · apply prior (q+1) (by omega) (u+1) (by simp [quota] at hu ⊢; omega)
    refine .un (Im_mem (List.mem_toFinset.mpr ha))
      (run.mono le_rfl le_rfl (C_Im_sub sub ?_ (Set.subset_insert _ _)))
    rw [and_neg sane.1]
    exact Or.inl rfl
  · apply prior (q+1) (by omega) u (hu.trans le)
    refine .bi (d := d) (Im_mem (List.mem_toFinset.mpr ha)) (Im_mem (List.mem_toFinset.mpr hb)) (al0 d _ _)
      (run.mono le_rfl le_rfl (C_Im_sub sub ?_ (Set.subset_insert _ _)))
    rw [and_op]
    exact Or.inl rfl

def clear (credits : List Credit) : List Credit := credits.map fun e => (e.1,0)

def price (p missing : List Nat) (paid : Bool) (e : Credit) : Credit :=
  (e.1, if missing.all (free p e.1) then e.2 else if paid then e.2-1 else 0)

def advance (parent child : Bool) (p c : List Nat) (credits : List Credit) : List Credit :=
  if child && !parent then clear credits else
  let missing := fresh p c
  match missing with
  | [] => credits
  | [z] =>
    if generated parent child p z then credits.map (price p missing true)
    else credits.map (price p missing false)
  | more => credits.map (price p more false)

private theorem quant {parent child : Bool} (x : (child && !parent) = false) :
    quota child ≤ quota parent := by cases parent <;> cases child <;> simp_all [quota]

private theorem retained {parent child p c n bound}
    (le : quota child ≤ quota parent) (noop : (fresh p c).all (free p n) = true)
    (prior : Strong n M60 bound (quota parent) p.toFinset) :
    Strong n M60 bound (quota child) c.toFinset :=
  fun q hq u hu run => prior q hq u (hu.trans le) (run.mono le_rfl le_rfl (subfree noop))

private theorem priced {parent child p c credits} (valid : Valid parent p credits)
    (le : quota child ≤ quota parent) (bought : Bool)
    (ok : bought = true → ∃ z, fresh p c = [z] ∧ Emitted parent child p z) :
    Valid child c (credits.map (price p (fresh p c) bought)) := by
  intro e mem
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp mem
  obtain ⟨sane,prev⟩ := valid v hv
  refine ⟨sane,?_⟩
  change Strong v.1 M60 (if (fresh p c).all (free p v.1) then v.2 else if bought then v.2-1 else 0) (quota child) c.toFinset
  cases h : (fresh p c).all (free p v.1)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    cases bought
    · exact zeroStrong _ _ _
    · obtain ⟨z,one,gate⟩ := ok rfl
      exact pay sane le one gate prev
  · exact retained le h prev

theorem advanced {parent child p c credits} (valid : Valid parent p credits) :
    Valid child c (advance parent child p c credits) := by
  unfold advance
  cases hq : child && !parent
  · have le := quant hq
    cases hx : fresh p c with
    | nil =>
      intro e he
      obtain ⟨sane,prev⟩ := valid e he
      exact ⟨sane,retained le (by rw [hx]; rfl) prev⟩
    | cons z rest =>
      cases rest with
      | nil =>
        cases h : generated parent child p z
        · simpa [hx,h] using priced (c := c) valid le false (by simp)
        · simpa [hx,h] using priced valid le true (fun _ => ⟨z,hx,emitted h⟩)
      | cons head tail =>
        simpa [hx] using priced (c := c) valid le false (by simp)
  · intro e he
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp he
    exact ⟨(valid v hv).1,zeroStrong _ _ _⟩

def scan (a b : Nat) : Nat → Bool → List Nat → List Credit → Bool
  | 0,u,ws,credits => accepts 0 ws credits && nopt 0 u ws
  | 1,u,ws,credits => accepts 1 ws credits && nopt 1 u ws
  | k+2,u,ws,credits =>
    if !accepts (k+2) ws credits then false else
    if k < 2 then nopt (k+2) u ws else if kill a b ws then false else
      stepF u (k+1)
        (fun c => scan a b (k+1) true c (advance u true ws c credits))
        (fun c => scan a b (k+1) false c (advance u false ws c credits)) ws

theorem complete (a b k : Nat) {u : Bool} {ws : List Nat} {credits : List Credit}
    (nd : ws.Nodup) (h : live bopP uopP M60 k u ws.toFinset) (valid : Valid u ws credits) :
    scan a b k u ws credits = true := by
  induction k generalizing u ws credits with
  | zero => simpa [scan,accepted valid h] using nopt_complete 0 u ws nd h
  | succ k ih =>
    cases k with
    | zero => simpa [scan,accepted valid h] using nopt_complete 1 u ws nd h
    | succ k =>
      rw [scan,accepted valid h]
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      split
      · exact nopt_complete _ _ _ nd h
      · rw [noKill h]
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [stepF_eq]
        by_cases goal : ws = [M60]
        · simp [goal]
        · obtain ⟨c,mem,nd',run⟩ := step_kidsL nd h goal
          simp only [Bool.or_eq_true, List.any_eq_true]
          refine Or.inr ⟨c,mem,?_⟩
          cases c with
          | mk used bank =>
            cases used <;> exact ih nd' run (advanced valid)

end EmitCredit

namespace Fast3039Five
open CreditStart CounterCore CreditWords
open OneNotParam.Table124760 OneNotParam.Projection124760
def bank := pool 9 11 [12316,38144,114784,147465,524370,676,3587]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c0 : Machine := ⟨5,7,7,pool 5 7 [266,532,706,2177,3096],FastStream.checked (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c1 : Machine := ⟨4,8,6,pool 4 8 [164,450,522,2305,3084],FastStream.checked (by decide +kernel)⟩
def book : List Chart := [⟨packed 9 11 888802,[88,11,77,66,55],[333,326,325,334,324,331,330],c0⟩,⟨packed 9 11 802710,[88,11,77,44,22],[333,326,325,334,324,328,327],c0⟩,⟨packed 9 11 409485,[88,0,77,33,22],[333,326,325,332,324,328,327],c0⟩,⟨packed 9 11 1035587,[88,66,0,11],[333,332,331,329,330,334,326,325],c1⟩,⟨packed 9 11 1044824,[88,66,33,44],[333,332,331,329,330,334,328,327],c1⟩]
def credits := entries book
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ready : EmitCredit.Valid true bank credits := by
  have started : PaidStep.valid M2 M60 1 bank.toFinset (entries book) := prepare (by decide +kernel)
  intro e he
  obtain ⟨hn,h0,h1,c⟩ := started e he
  exact ⟨⟨hn,h0,h1⟩,c⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem final (stop : ¬ live bopP uopP M60 10 true bank.toFinset) : RootGlue.obligation 3039 :=
  original (m := 64340868800) (cap := 10) (ys := [7,11,12,13,17,24,29,30,33])
    (ns := [6,9,10,15,16,25,27,28,31,34,35]) (xs := bank)
    (by decide +kernel) (noBuild (by decide +kernel) (by decide +kernel) stop)
end Fast3039Five
namespace Fast3039Five
open EmitCredit
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem denied : scan 9 11 10 true bank credits = false := by decide +kernel
theorem closed : RootGlue.obligation 3039 := by
  apply final
  intro h
  have yes := complete 9 11 10 (by decide +kernel : bank.Nodup) h ready
  rw [denied] at yes
  cases yes
end Fast3039Five

namespace QuickRegions

open CounterCore

structure Region (M : Nat) (S : Finset Nat) where
  target : Nat
  chart : Chart
  fit : Fits M target S chart

theorem changeTarget {M T : Nat} {S : Finset Nat} (r : Region M S)
    (eq : T &&& r.chart.area = r.target &&& r.chart.area) : Case M T S := by
  intro k hk t ht h
  apply chartRulesOut (c := r.chart) _ hk ht h
  unfold Fits
  dsimp only
  rw [eq]
  exact r.fit

end QuickRegions

namespace K3_3_140_2_2_6
open CounterCore ChainWide

def bank : List Nat := [word 516096 49932,word 8064 99864,word 524161 332880,word 516096 399456]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : goodBank 3 6 6 bank = true := by decide +kernel
def machine : Machine := ⟨3,6,6,bank,checked⟩
end K3_3_140_2_2_6

namespace K3_3_142_2_2_6
open CounterCore ChainWide

def bank : List Nat := [word 65473 135300,word 63488 405900,word 1984 1353000,word 2031616 1623600]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : goodBank 4 5 6 bank = true := by decide +kernel
def machine : Machine := ⟨4,5,6,bank,checked⟩
end K3_3_142_2_2_6

namespace K3_3_206_2_2_6
open CounterCore ChainWide

def bank : List Nat := [word 131041 279620,word 7680 838860,word 2088960 1118480,word 480 1677720]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : goodBank 5 4 6 bank = true := by decide +kernel
def machine : Machine := ⟨5,4,6,bank,checked⟩
end K3_3_206_2_2_6

namespace K3_3_213_2_2_6
open CounterCore ChainWide

def bank : List Nat := [word 7680 838860,word 2088960 1118480,word 480 1677720,word 1973760 1957341]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : goodBank 5 4 6 bank = true := by decide +kernel
def machine : Machine := ⟨5,4,6,bank,checked⟩
end K3_3_213_2_2_6

namespace K3_3_285_2_2_6
open CounterCore ChainWide

def bank : List Nat := [word 130560 279620,word 1966560 279620,word 1966080 1677720,word 122880 838861]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : goodBank 5 4 6 bank = true := by decide +kernel
def machine : Machine := ⟨5,4,6,bank,checked⟩
end K3_3_285_2_2_6

namespace K3_3_405_2_2_6
open CounterCore ChainWide

def bank : List Nat := [word 1966560 559240,word 7680 838860,word 2088960 1118480,word 130560 1957341]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : goodBank 5 4 6 bank = true := by decide +kernel
def machine : Machine := ⟨5,4,6,bank,checked⟩
end K3_3_405_2_2_6

namespace K3_4_1580_2_3_7
open CounterCore ChainWide

def bank : List Nat := [word 536838144 1082196484,word 536870657 4328785936,word 4161536 15150750776,word 32512 43287859360,word 68715282432 51945431232]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : goodBank 5 7 7 bank = true := by decide +kernel
def machine : Machine := ⟨5,7,7,bank,checked⟩
end K3_4_1580_2_3_7

namespace K3_4_1849_2_3_7
open CounterCore ChainWide

def bank : List Nat := [word 66571993088 13300543884,word 2095104 26601087768,word 68717379584 35468117024,word 1984 53202175536,word 2082406400 66502719421]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : goodBank 7 5 7 bank = true := by decide +kernel
def machine : Machine := ⟨7,5,7,bank,checked⟩
end K3_4_1849_2_3_7

namespace Regions3839
open CounterCore RootGlue
open OneNotParam.Projection124760

def wide : List Nat := [63,4032,258048,16515072,1056964608,67645734912,69810262081,139620524162,558482096648,1116964193296,2233928386592]
def stretch (x : Nat) : Nat :=
  if x = 1090785345 then 69810262081 else if x = 2181570690 then 139620524162 else if x = 8726282760 then 558482096648 else if x = 17452565520 then 1116964193296 else if x = 34905131040 then 2233928386592 else x


open QuickRegions

def r0 : Region 4398046511103 wide.toFinset :=
  ⟨14514288807,⟨2652152269184,[20,32,11,7,19],[38,8,41,23,35,37,31],K3_4_1580_2_3_7.machine⟩,by decide +kernel⟩
def r1 : Region 4398046511103 wide.toFinset :=
  ⟨151953242279,⟨2652779839488,[32,37,29],[38,26,25,31,41,35],K3_3_140_2_2_6.machine⟩,by decide +kernel⟩
def r2 : Region 4398046511103 wide.toFinset :=
  ⟨289392195751,⟨2543251095552,[38,20,29,24,18],[26,41,23,36],K3_3_405_2_2_6.machine⟩,by decide +kernel⟩
def r3 : Region 4398046511103 wide.toFinset :=
  ⟨358111672487,⟨2543241398592,[38,36,11,29,24],[41,8,6,26],K3_3_405_2_2_6.machine⟩,by decide +kernel⟩
def r4 : Region 4398046511103 wide.toFinset :=
  ⟨426831149223,⟨488669970432,[38,37,24,32,30],[36,26,25,31],K3_3_213_2_2_6.machine⟩,by decide +kernel⟩
def r5 : Region 4398046511103 wide.toFinset :=
  ⟨495550625959,⟨2652142307712,[38,32,11,37,7],[8,41,35,31],K3_3_213_2_2_6.machine⟩,by decide +kernel⟩
def r6 : Region 4398046511103 wide.toFinset :=
  ⟨564270102695,⟨3023668513536,[20,39,11],[38,8,9,21,41,23],K3_3_140_2_2_6.machine⟩,by decide +kernel⟩
def r7 : Region 4398046511103 wide.toFinset :=
  ⟨839148009639,⟨893571301389,[38,39,24,2,0],[36,26,27,3],K3_3_213_2_2_6.machine⟩,by decide +kernel⟩
def r8 : Region 4398046511103 wide.toFinset :=
  ⟨907867486375,⟨962072675214,[38,39,7,2,1],[37,8,9,3],K3_3_213_2_2_6.machine⟩,by decide +kernel⟩
def r9 : Region 4398046511103 wide.toFinset :=
  ⟨1114025916583,⟨1535450809728,[32,40,7],[38,8,10,34,37,31],K3_3_140_2_2_6.machine⟩,by decide +kernel⟩
def r10 : Region 4398046511103 wide.toFinset :=
  ⟨1251464870055,⟨1535450808342,[2,32,40,37,1],[38,4,34,31],K3_3_206_2_2_6.machine⟩,by decide +kernel⟩
def r11 : Region 4398046511103 wide.toFinset :=
  ⟨1388903823527,⟨1443461333013,[38,40,24,2,0],[36,26,28,4],K3_3_213_2_2_6.machine⟩,by decide +kernel⟩
def r12 : Region 4398046511103 wide.toFinset :=
  ⟨1457623300263,⟨1511828489622,[38,40,7,2,1],[37,8,10,4],K3_3_213_2_2_6.machine⟩,by decide +kernel⟩
def r13 : Region 4398046511103 wide.toFinset :=
  ⟨1663781730471,⟨1954210119708,[32,2,40,39,33],[38,34,4,3],K3_3_206_2_2_6.machine⟩,by decide +kernel⟩
def r14 : Region 4398046511103 wide.toFinset :=
  ⟨2213537544359,⟨2652152266752,[20,32,41,19],[38,23,35,37,31],K3_3_142_2_2_6.machine⟩,by decide +kernel⟩
def r15 : Region 4398046511103 wide.toFinset :=
  ⟨2350976497831,⟨2652152266752,[20,32,41,37,19],[38,23,35,31],K3_3_206_2_2_6.machine⟩,by decide +kernel⟩
def r16 : Region 4398046511103 wide.toFinset :=
  ⟨2488415451303,⟨2652142307712,[38,32,7,41,11],[8,37,31,35],K3_3_213_2_2_6.machine⟩,by decide +kernel⟩
def r17 : Region 4398046511103 wide.toFinset :=
  ⟨2694573881511,⟨977105060736,[38,32,37,7,33],[8,31,39,9],K3_3_285_2_2_6.machine⟩,by decide +kernel⟩
def r18 : Region 4398046511103 wide.toFinset :=
  ⟨2763293358247,⟨3023668510764,[2,20,39,41,5],[38,3,21,23],K3_3_206_2_2_6.machine⟩,by decide +kernel⟩
def r19 : Region 4398046511103 wide.toFinset :=
  ⟨3244329695399,⟨2652779841920,[38,32,37,7,41,11,29],[8,26,25,31,35],K3_4_1849_2_3_7.machine⟩,by decide +kernel⟩
def r20 : Region 4398046511103 wide.toFinset :=
  ⟨3313049172135,⟨3573426421812,[2,20,40,41,5],[38,4,22,23],K3_3_206_2_2_6.machine⟩,by decide +kernel⟩
def regions := [r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11,r12,r13,r14,r15,r16,r17,r18,r19,r20]
def ids : List Nat := [0,0,1,1,2,3,4,5,6,6,1,1,7,8,4,5,9,9,10,10,11,12,4,5,13,13,10,10,7,8,4,5,14,14,15,15,16,16,4,17,18,18,15,15,7,8,4,19,20,20,10,10,11,12,4,17,13,13,10,10,7,8,4,19]
def region (b : Nat) := regions.getD (ids.getD b 0) r0
def exceptions : List Nat := []

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cover : ∀ b : Fin 64, b.val ∉ exceptions →
    (target36 + 68719476736*b.val) &&& (region b.val).chart.area =
      (region b.val).target &&& (region b.val).chart.area := by decide +kernel

theorem close : obligation 3839 := by
  apply extendCases 3839 64 4398046511103 wide.toFinset stretch
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)
  intro b
  exact changeTarget (region b.val) (cover b (by simp [exceptions]))

end Regions3839

namespace K3_3_212_2_2_6
open CounterCore ChainWide

def bank : List Nat := [word 2033600 135300,word 1984 811800,word 2095104 1082400,word 2097089 1623600]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : goodBank 4 5 6 bank = true := by decide +kernel
def machine : Machine := ⟨4,5,6,bank,checked⟩
end K3_3_212_2_2_6

namespace K3_4_1337_2_3_7
open CounterCore ChainWide

def bank : List Nat := [word 135291469824 13089424140,word 33546240 26178848280,word 8064 87262827600,word 137405399040 104715393120,word 33030144 100352251741]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : goodBank 6 6 7 bank = true := by decide +kernel
def machine : Machine := ⟨6,6,7,bank,checked⟩
end K3_4_1337_2_3_7

namespace K3_4_2668_2_3_7
open CounterCore ChainWide

def bank : List Nat := [word 2114445312 4363141380,word 135291477888 17452565520,word 33546240 26178848280,word 137405923201 69810262080,word 137405399040 104715393120]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : goodBank 6 6 7 bank = true := by decide +kernel
def machine : Machine := ⟨6,6,7,bank,checked⟩
end K3_4_2668_2_3_7

namespace Regions3967
open CounterCore RootGlue
open OneNotParam.Projection124760

def wide : List Nat := [63,4032,258048,16515072,1056964608,67645734912,69810262081,4363141380,283604189704,17452565520,584660944928]
def stretch (x : Nat) : Nat :=
  if x = 1090785345 then 69810262081 else if x = 8726282760 then 283604189704 else if x = 34905131040 then 584660944928 else x


open QuickRegions

def r0 : Region 1099511627775 wide.toFinset :=
  ⟨14514288807,⟨756510623936,[19,7,24,18,29,11],[37,25,36,6,39,23],K3_4_2668_2_3_7.machine⟩,by decide +kernel⟩
def r1 : Region 1099511627775 wide.toFinset :=
  ⟨83233765543,⟨492847497920,[7,33,36,30],[37,31,38,9,6],K3_3_212_2_2_6.machine⟩,by decide +kernel⟩
def r2 : Region 1099511627775 wide.toFinset :=
  ⟨151953242279,⟨492847497227,[37,1,33,30,0],[31,38,3,36],K3_3_405_2_2_6.machine⟩,by decide +kernel⟩
def r3 : Region 1099511627775 wide.toFinset :=
  ⟨220672719015,⟨492847497920,[37,7,33,36,30],[31,38,9,6],K3_3_213_2_2_6.machine⟩,by decide +kernel⟩
def r4 : Region 1099511627775 wide.toFinset :=
  ⟨289392195751,⟨481220887232,[7,38,24],[37,25,27,9,36,6],K3_3_140_2_2_6.machine⟩,by decide +kernel⟩
def r5 : Region 1099511627775 wide.toFinset :=
  ⟨358111672487,⟨481036337867,[1,7,38,36,0],[37,3,9,6],K3_3_206_2_2_6.machine⟩,by decide +kernel⟩
def r6 : Region 1099511627775 wide.toFinset :=
  ⟨426831149223,⟨481220886539,[37,38,24,1,0],[36,25,27,3],K3_3_213_2_2_6.machine⟩,by decide +kernel⟩
def r7 : Region 1099511627775 wide.toFinset :=
  ⟨495550625959,⟨962777317418,[37,38,29,1,5],[39,25,27,3],K3_3_213_2_2_6.machine⟩,by decide +kernel⟩
def r8 : Region 1099511627775 wide.toFinset :=
  ⟨564270102695,⟨1007180840960,[19,39,33],[37,31,35,23,38,21],K3_3_140_2_2_6.machine⟩,by decide +kernel⟩
def r9 : Region 1099511627775 wide.toFinset :=
  ⟨701709056167,⟨793504382976,[37,39,30,19,18],[36,31,35,23],K3_3_213_2_2_6.machine⟩,by decide +kernel⟩
def r10 : Region 1099511627775 wide.toFinset :=
  ⟨839148009639,⟨962083684394,[1,19,38,39,5],[37,3,21,23],K3_3_206_2_2_6.machine⟩,by decide +kernel⟩
def r11 : Region 1099511627775 wide.toFinset :=
  ⟨1045306439847,⟨1007885484032,[37,19,38,33,39,29],[31,25,27,21,35,23],K3_4_1337_2_3_7.machine⟩,by decide +kernel⟩
def regions := [r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11]
def ids : List Nat := [0,1,2,3,4,5,6,7,8,8,9,3,10,5,6,11]
def region (b : Nat) := regions.getD (ids.getD b 0) r0
def exceptions : List Nat := []

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cover : ∀ b : Fin 16, b.val ∉ exceptions →
    (target36 + 68719476736*b.val) &&& (region b.val).chart.area =
      (region b.val).target &&& (region b.val).chart.area := by decide +kernel

theorem close : obligation 3967 := by
  apply extendCases 3967 16 1099511627775 wide.toFinset stretch
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)
  intro b
  exact changeTarget (region b.val) (cover b (by simp [exceptions]))

end Regions3967

namespace K3_3_204_2_3_6
open CounterCore ChainWide

def bank : List Nat := [word 2031616 405900,word 1984 811800,word 2095104 1082400,word 2097089 1623600,word 65472 2029501]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : goodBank 4 5 6 bank = true := by decide +kernel
def machine : Machine := ⟨4,5,6,bank,checked⟩
end K3_3_204_2_3_6

namespace K3_3_206_2_3_6
open CounterCore ChainWide

def bank : List Nat := [word 131041 279620,word 7680 838860,word 2088960 1118480,word 480 1677720,word 130560 1957341]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : goodBank 5 4 6 bank = true := by decide +kernel
def machine : Machine := ⟨5,4,6,bank,checked⟩
end K3_3_206_2_3_6

namespace K3_4_2131_3_3_7
open CounterCore ChainWide

def bank : List Nat := [word 68182605824 5410982420,word 536838144 6493178904,word 32512 19479536712,word 68182605824 60603003104,word 68719443969 67096182009,word 532676608 33548091005]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : goodBank 5 7 7 bank = true := by decide +kernel
def machine : Machine := ⟨5,7,7,bank,checked⟩
end K3_4_2131_3_3_7

namespace K3_4_2387_3_3_7
open CounterCore ChainWide

def bank : List Nat := [word 135291469824 21815706900,word 33546240 26178848280,word 8064 43631413800,word 137405399040 104715393120,word 137438945281 130894241401,word 33030144 65447120701]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : goodBank 6 6 7 bank = true := by decide +kernel
def machine : Machine := ⟨6,6,7,bank,checked⟩
end K3_4_2387_3_3_7

namespace K3_4_3239_3_3_7
open CounterCore ChainWide

def bank : List Nat := [word 2080438272 8867029256,word 67043328 13300543884,word 2033600 35468117024,word 68652367872 53202175536,word 66637004800 66502719421,word 68719411201 66502719421]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : goodBank 7 5 7 bank = true := by decide +kernel
def machine : Machine := ⟨7,5,7,bank,checked⟩
end K3_4_3239_3_3_7

namespace Regions4095
open CounterCore RootGlue
open OneNotParam.Projection124760

def wide : List Nat := [68719476799,137438957504,274878164992,549772328960,1100568592384,2266668990464,1090785345,2181570690,4363141380,8726282760,17452565520,34905131040]
def stretch (x : Nat) : Nat :=
  if x = 63 then 68719476799 else if x = 4032 then 137438957504 else if x = 258048 then 274878164992 else if x = 16515072 then 549772328960 else if x = 1056964608 then 1100568592384 else if x = 67645734912 then 2266668990464 else x


open QuickRegions

def r0 : Region 4398046511103 wide.toFinset :=
  ⟨151953242279,⟨1305753944389,[37,2,0,24],[36,40,26,8,6],K3_3_204_2_3_6.machine⟩,by decide +kernel⟩
def r1 : Region 4398046511103 wide.toFinset :=
  ⟨220672719015,⟨2414845362761,[36,37,33,30,0],[41,3,9,6],K3_3_206_2_3_6.machine⟩,by decide +kernel⟩
def r2 : Region 4398046511103 wide.toFinset :=
  ⟨426831149223,⟨2621003829824,[38,37,33,30,12],[41,15,9,6],K3_3_206_2_3_6.machine⟩,by decide +kernel⟩
def r3 : Region 4398046511103 wide.toFinset :=
  ⟨564270102695,⟨1787302774976,[39,19,18,7,11,24,29],[23,37,6,40,25],K3_4_3239_3_3_7.machine⟩,by decide +kernel⟩
def r4 : Region 4398046511103 wide.toFinset :=
  ⟨701709056167,⟨2895884059200,[39,37,33,30,18],[41,21,9,6],K3_3_206_2_3_6.machine⟩,by decide +kernel⟩
def r5 : Region 4398046511103 wide.toFinset :=
  ⟨1114025916583,⟨1305770721670,[40,2,1,7],[36,37,8,26,25],K3_3_204_2_3_6.machine⟩,by decide +kernel⟩
def r6 : Region 4398046511103 wide.toFinset :=
  ⟨1182745393319,⟨3380340588556,[36,40,33,32,2],[41,3,27,26],K3_3_206_2_3_6.machine⟩,by decide +kernel⟩
def r7 : Region 4398046511103 wide.toFinset :=
  ⟨1251464870055,⟨1305753944389,[40,37,2,0,24],[36,26,8,6],K3_3_206_2_3_6.machine⟩,by decide +kernel⟩
def r8 : Region 4398046511103 wide.toFinset :=
  ⟨1388903823527,⟨3586499067904,[38,40,33,32,14],[41,15,27,26],K3_3_206_2_3_6.machine⟩,by decide +kernel⟩
def r9 : Region 4398046511103 wide.toFinset :=
  ⟨1663781730471,⟨3861380071424,[39,40,33,32,20],[41,21,27,26],K3_3_206_2_3_6.machine⟩,by decide +kernel⟩
def r10 : Region 4398046511103 wide.toFinset :=
  ⟨2213537544359,⟨2854014681122,[41,5,1,19],[36,39,23,35,31],K3_3_204_2_3_6.machine⟩,by decide +kernel⟩
def r11 : Region 4398046511103 wide.toFinset :=
  ⟨2282257021095,⟨2922734160000,[41,11,7,19],[37,39,23,35,31],K3_3_204_2_3_6.machine⟩,by decide +kernel⟩
def r12 : Region 4398046511103 wide.toFinset :=
  ⟨2419695974567,⟨1511912395072,[37,14,12,24],[38,40,26,8,6],K3_3_204_2_3_6.machine⟩,by decide +kernel⟩
def r13 : Region 4398046511103 wide.toFinset :=
  ⟨2694573881511,⟨1786791592256,[37,20,18,24],[39,40,26,8,6],K3_3_204_2_3_6.machine⟩,by decide +kernel⟩
def r14 : Region 4398046511103 wide.toFinset :=
  ⟨2763293358247,⟨2854014681122,[39,41,5,1,19],[36,23,35,31],K3_3_206_2_3_6.machine⟩,by decide +kernel⟩
def r15 : Region 4398046511103 wide.toFinset :=
  ⟨2832012834983,⟨2922734160000,[39,41,11,7,19],[37,23,35,31],K3_3_206_2_3_6.machine⟩,by decide +kernel⟩
def r16 : Region 4398046511103 wide.toFinset :=
  ⟨2969451788455,⟨3060173250560,[39,41,17,13,19],[38,23,35,31],K3_3_206_2_3_6.machine⟩,by decide +kernel⟩
def r17 : Region 4398046511103 wide.toFinset :=
  ⟨3244329695399,⟨3894103506944,[39,19,41,33,29],[21,23,31,35,40,25,27],K3_4_2131_3_3_7.machine⟩,by decide +kernel⟩
def r18 : Region 4398046511103 wide.toFinset :=
  ⟨3313049172135,⟨3373797474310,[41,40,1,2,32],[36,31,25,26],K3_3_206_2_3_6.machine⟩,by decide +kernel⟩
def r19 : Region 4398046511103 wide.toFinset :=
  ⟨3381768648871,⟨3473051486336,[40,41,7,11,29],[37,25,31,35],K3_3_206_2_3_6.machine⟩,by decide +kernel⟩
def r20 : Region 4398046511103 wide.toFinset :=
  ⟨3519207602343,⟨1511912395072,[40,37,14,12,24],[38,26,8,6],K3_3_206_2_3_6.machine⟩,by decide +kernel⟩
def r21 : Region 4398046511103 wide.toFinset :=
  ⟨3794085509287,⟨1786791592256,[40,37,20,18,24],[39,26,8,6],K3_3_206_2_3_6.machine⟩,by decide +kernel⟩
def r22 : Region 4398046511103 wide.toFinset :=
  ⟨4343841323175,⟨3894103506944,[39,19,40,29,41,33],[23,21,25,27,31,35],K3_4_2387_3_3_7.machine⟩,by decide +kernel⟩
def regions := [r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11,r12,r13,r14,r15,r16,r17,r18,r19,r20,r21,r22]
def ids : List Nat := [0,0,0,1,0,0,2,1,3,3,4,1,3,3,2,1,5,6,7,1,8,6,7,1,9,6,7,1,8,6,7,1,10,11,0,12,10,11,0,13,14,15,14,16,14,15,14,17,18,19,7,20,18,19,7,21,14,15,7,20,14,15,7,22]
def region (b : Nat) := regions.getD (ids.getD b 0) r0
def exceptions : List Nat := [0,1,4,5]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cover : ∀ b : Fin 64, b.val ∉ exceptions →
    (target36 + 68719476736*b.val) &&& (region b.val).chart.area =
      (region b.val).target &&& (region b.val).chart.area := by decide +kernel

theorem close (other : ∀ b : Fin 64, b.val ∈ exceptions → Case 4398046511103 (target36 + 68719476736*b.val) wide.toFinset) : obligation 4095 := by
  apply extendCases 4095 64 4398046511103 wide.toFinset stretch
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)
  intro b
  by_cases e : b.val ∈ exceptions
  · exact other b e
  · exact changeTarget (region b.val) (cover b e)

end Regions4095

namespace CounterNull

open OneNotParam.Projection124760
open CounterCore RootGlue

def entries := [68719476799,137438957504,274878164992,549772328960,1100568592384,2266668990464,
  1090785345,2181570690,4363141380,8726282760,17452565520,34905131040]

def copies := (List.range 42).map fun i =>
  if i < 36 && i % 6 == 4 then 36+i/6 else i

def keep : Nat := 4398046511103 ^^^ 17452565520

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem closed : Case 4398046511103 target36 entries.toFinset := by
  intro k hk t ht h
  apply TwinRow.eliminate (n := keep) copies
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) h

end CounterNull

namespace Double4095
open OneNotParam.Projection124760
open CounterCore ChainWide RootGlue

private def bank0 : List Nat := [word 24 20,word 25 20]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked0 : goodBank 2 2 3 bank0 = true := by decide +kernel
private def machine0 : Machine := ⟨2, 2, 3, bank0, checked0⟩

private def bank1 : List Nat := [word 24 20,word 24 21]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked1 : goodBank 2 2 3 bank1 = true := by decide +kernel
private def machine1 : Machine := ⟨2, 2, 3, bank1, checked1⟩

private def bank2 : List Nat := [word 1973760 279620,word 123360 1118480,word 1966080 1677720,word 122880 1677721]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked2 : goodBank 5 4 5 bank2 = true := by decide +kernel
private def machine2 : Machine := ⟨5, 4, 5, bank2, checked2⟩

private def bank3 : List Nat := [word 65472 270600,word 2031616 405900,word 2033601 1082400,word 2031616 1623600]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked3 : goodBank 4 5 5 bank3 = true := by decide +kernel
private def machine3 : Machine := ⟨4, 5, 5, bank3, checked3⟩

private def bank4 : List Nat := [word 33553920 67372036,word 8556380160 673720360,word 130560 1886417008,word 8589934081 5389762880,word 8589803520 6467715456]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked4 : goodBank 4 8 6 bank4 = true := by decide +kernel
private def machine4 : Machine := ⟨4, 8, 6, bank4, checked4⟩

private def bank5 : List Nat := [word 4194048 1082196484,word 68186799873 8657571872,word 68182605824 19479536712,word 32512 30301501552,word 68719443968 34630287488]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked5 : goodBank 5 7 6 bank5 = true := by decide +kernel
private def machine5 : Machine := ⟨5, 7, 6, bank5, checked5⟩

def wide : List Nat := [68719476799,137438957504,274878164992,549772328960,1100568592384,2266668990464,1090785345,2181570690,4363141380,8726282760,17452565520,34905131040]
private def expanded : List Nat := [68719476799,137438957504,274878164992,549772328960,1100568592384,2266668990464,1090785345,4400228081794,8800456163588,17600912327176,17452565520,35219277219872]
private def stretch (x : Nat) : Nat :=
  if x = 2181570690 then 4400228081794 else if x = 4363141380 then 8800456163588 else if x = 8726282760 then 17600912327176 else if x = 34905131040 then 35219277219872 else x

private structure Piece where
  exampleTarget : Nat
  chart : Chart
  fits : Fits 140737488355327 exampleTarget expanded.toFinset chart

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def piece0 : Piece :=
  ⟨70658136373415, ⟨74835510165506, [46,1], [42,36], machine1⟩, by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def piece1 : Piece :=
  ⟨70451977943207, ⟨74904229642368, [46,7], [42,37], machine1⟩, by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def piece2 : Piece :=
  ⟨70726855850151, ⟨74904229642368, [46,7], [42,37], machine1⟩, by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def piece3 : Piece :=
  ⟨17675419809959, ⟨88029649698824, [44,36], [46,3], machine0⟩, by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def piece4 : Piece :=
  ⟨17950297716903, ⟨88029649698824, [44,36], [46,3], machine0⟩, by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def piece5 : Piece :=
  ⟨17881578240167, ⟨88235808161792, [44,38], [46,15], machine0⟩, by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def piece6 : Piece :=
  ⟨70658136373415, ⟨79233556676612, [46,2], [43,36], machine1⟩, by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def piece7 : Piece :=
  ⟨70451977943207, ⟨105690555222016, [46,11], [45,37], machine1⟩, by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def piece8 : Piece :=
  ⟨70726855850151, ⟨105690555222016, [46,11], [45,37], machine1⟩, by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def piece9 : Piece :=
  ⟨4481280276647, ⟨94637456883722, [42,36,1,33], [46,44,3,41,31], machine3⟩, by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def piece10 : Piece :=
  ⟨4756158183591, ⟨94637456883722, [42,36,1,33], [46,44,3,41,31], machine3⟩, by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def piece11 : Piece :=
  ⟨4687438706855, ⟨94843615354880, [42,38,13,33], [46,44,15,41,31], machine3⟩, by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def piece12 : Piece :=
  ⟨83852275906727, ⟨85905788371328, [46,42,43,7,32], [37,8,41,31], machine2⟩, by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def piece13 : Piece :=
  ⟨110034396543143, ⟨111601009557504, [46,42,45,19,29], [39,23,40,25], machine2⟩, by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def piece14 : Piece :=
  ⟨110309274450087, ⟨111601009557504, [46,42,45,19,29], [39,23,40,25], machine2⟩, by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def piece15 : Piece :=
  ⟨35267605854375, ⟨125455994716200, [45,36,5,33], [46,44,3,41,35], machine3⟩, by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def piece16 : Piece :=
  ⟨35542483761319, ⟨125455994716200, [45,36,5,33], [46,44,3,41,35], machine3⟩, by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def piece17 : Piece :=
  ⟨35473764284583, ⟨125662153310208, [45,38,17,33], [46,44,15,41,35], machine3⟩, by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def piece18 : Piece :=
  ⟨8879326787751, ⟨119984843917696, [43,29,11,7], [46,45,42,40,25,26,37,8], machine4⟩, by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def piece19 : Piece :=
  ⟨9085485217959, ⟨119984843917696, [43,29,11,7], [46,45,42,40,25,26,37,8], machine4⟩, by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def piece20 : Piece :=
  ⟨9154204694695, ⟨119984843917696, [43,29,11,7], [46,45,42,40,25,26,37,8], machine4⟩, by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def piece21 : Piece :=
  ⟨83233765543, ⟨99312528834572, [36,33,32,2,14], [46,41,38,44,3,15,43], machine5⟩, by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def piece22 : Piece :=
  ⟨289392195751, ⟨99312528834572, [38,33,32,14,2], [46,41,36,44,15,3,43], machine5⟩, by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def piece23 : Piece :=
  ⟨358111672487, ⟨99587409838092, [36,33,32,2,20], [46,41,39,44,3,21,43], machine5⟩, by decide +kernel⟩

private def map1 : List Nat := [21,9,18,9,3,3,3,3,15,9,15,9,3,3,3,3,1,7,1,7,1,7,1,7,1,13,1,13,1,13,1,13]
private def map4 : List Nat := [22,11,19,11,5,5,5,5,17,11,17,11,5,5,5,5,0,6,0,12,0,6,0,12,0,6,0,12,0,6,0,12]
private def map5 : List Nat := [23,10,20,10,4,4,4,4,16,10,16,10,4,4,4,4,2,8,2,8,2,8,2,8,2,14,2,14,2,14,2,14]

private def pieces : List Piece := [piece0,piece1,piece2,piece3,piece4,piece5,piece6,piece7,piece8,piece9,piece10,piece11,piece12,piece13,piece14,piece15,piece16,piece17,piece18,piece19,piece20,piece21,piece22,piece23]
private def pieceAt (xs : List Nat) (i : Nat) := pieces.getD (xs.getD i 0) piece0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem mask1 (e : Fin 32) :
    (target36 + 68719476736*1 + 4398046511104*e.val) &&& (pieceAt map1 e.val).chart.area =
    (pieceAt map1 e.val).exampleTarget &&& (pieceAt map1 e.val).chart.area := by
  fin_cases e <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem mask4 (e : Fin 32) :
    (target36 + 68719476736*4 + 4398046511104*e.val) &&& (pieceAt map4 e.val).chart.area =
    (pieceAt map4 e.val).exampleTarget &&& (pieceAt map4 e.val).chart.area := by
  fin_cases e <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem mask5 (e : Fin 32) :
    (target36 + 68719476736*5 + 4398046511104*e.val) &&& (pieceAt map5 e.val).chart.area =
    (pieceAt map5 e.val).exampleTarget &&& (pieceAt map5 e.val).chart.area := by
  fin_cases e <;> decide +kernel

private theorem usePiece (p : Piece) (T : Nat) (eq : T &&& p.chart.area = p.exampleTarget &&& p.chart.area) :
    Case 140737488355327 T expanded.toFinset := by
  intro k hk t ht h
  apply chartRulesOut (c := p.chart) (hk := hk) (ht := ht) (h := h)
  unfold Fits
  dsimp only
  rw [eq]
  exact p.fits

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem again (b : Nat)
    (sub : ∀ e : Fin 32, Case 140737488355327 (target36 + 68719476736*b + 4398046511104*e.val) expanded.toFinset) :
    Case 4398046511103 (target36 + 68719476736*b) wide.toFinset := by
  intro k hk t ht h
  obtain ⟨z, hz, hb, run⟩ := ZeroLift.liftMin (m := 140737488355327)
    (by decide +kernel) h stretch (by decide +kernel) (by decide +kernel)
  have im : wide.toFinset.image stretch = expanded.toFinset := by decide +kernel
  rw [im] at run
  have modEq : z % 2^42 = target36 + 68719476736*b := by
    rw [← Nat.and_two_pow_sub_one_eq_mod]
    exact hz
  change z % 4398046511104 = target36 + 68719476736*b at modEq
  have small : z < 32 * 4398046511104 := lt_of_le_of_lt (hb.symm.trans_le Nat.and_le_right) (by decide)
  have hbnd := (Nat.div_lt_iff_lt_mul (by decide : 0 < 4398046511104)).2 small
  have eq := Nat.mod_add_div z 4398046511104
  rw [modEq] at eq
  exact sub ⟨z/4398046511104,hbnd⟩ k hk t ht (eq.symm ▸ run)

theorem case1 : Case 4398046511103 (target36 + 68719476736*1) wide.toFinset :=
  again 1 (fun e => usePiece (pieceAt map1 e.val) _ (mask1 e))

theorem case4 : Case 4398046511103 (target36 + 68719476736*4) wide.toFinset :=
  again 4 (fun e => usePiece (pieceAt map4 e.val) _ (mask4 e))

theorem case5 : Case 4398046511103 (target36 + 68719476736*5) wide.toFinset :=
  again 5 (fun e => usePiece (pieceAt map5 e.val) _ (mask5 e))

theorem three (b : Fin 64) (hb : b.val ∈ [1,4,5]) : Case 4398046511103 (target36 + 68719476736*b.val) wide.toFinset := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with e | e | e
  · rw [e]; exact case1
  · rw [e]; exact case4
  · rw [e]; exact case5

end Double4095

namespace Join4095

open RootGlue

theorem closed : obligation 4095 := by
  apply Regions4095.close
  intro b hb
  change b.val ∈ (0 :: [1,4,5] : List Nat) at hb
  rcases List.mem_cons.mp hb with hz | hs
  · rw [hz]
    exact CounterNull.closed
  · exact Double4095.three b hs

end Join4095

namespace LeadCases

open RootGlue

def todo : List Nat := [2042,3066,3071,3578,3834,3962,4026,4090]

theorem allClosed (others : ∀ s ∈ todo, obligation s) : ∀ s ∈ supports, obligation s := by
  apply Ledger.finish
  intro s hs
  have partition : ∀ v ∈ Ledger.pending,
      v = 3039 ∨ v = 3839 ∨ v = 3967 ∨ v = 4095 ∨ v ∈ todo := by decide +kernel
  rcases partition s hs with rfl | rfl | rfl | rfl | done
  · exact Fast3039Five.closed
  · exact Regions3839.close
  · exact Regions3967.close
  · exact Join4095.closed
  · exact others s done

end LeadCases

namespace LayerCredit

open OneNotParam.Table124760 ChainWide
open EmitCredit

structure State where
  flag : Bool
  bank : List Nat
  credits : List Credit
deriving DecidableEq, BEq, ReflBEq, LawfulBEq

def passes (a b k : Nat) (s : State) : Bool :=
  accepts k s.bank s.credits && !(kill a b s.bank)

def advanceTo (s : State) (c : Bool × List Nat) : State :=
  ⟨c.1,c.2,advance s.flag c.1 s.bank c.2 s.credits⟩

def children (a b k : Nat) (s : State) : List State :=
  if passes a b (k+1) s then
    ((kidsL s.flag k s.bank).map (advanceTo s)).filter (passes a b k)
  else []


def noGoal (states : List State) : Bool :=
  states.all fun s => !(s.bank == [M60])

def Closed (k : Nat) (states : List State) : Prop :=
  ∀ s ∈ states, s.bank.Nodup → Valid s.flag s.bank s.credits →
    ¬ live bopP uopP M60 k s.flag s.bank.toFinset

theorem passing {a b k : Nat} {s : State} (ok : Valid s.flag s.bank s.credits)
    (run : live bopP uopP M60 k s.flag s.bank.toFinset) : passes a b k s = true := by
  simp only [passes,accepted ok run,noKill run,Bool.not_false,Bool.and_self]

theorem next {a b k : Nat} {s : State} (nd : s.bank.Nodup)
    (valid : Valid s.flag s.bank s.credits) (run : live bopP uopP M60 (k+2) s.flag s.bank.toFinset)
    (notDone : s.bank ≠ [M60]) :
    ∃ c ∈ children a b (k+1) s, c.bank.Nodup ∧ Valid c.flag c.bank c.credits ∧
      live bopP uopP M60 (k+1) c.flag c.bank.toFinset := by
  obtain ⟨c,mem,nd',run'⟩ := step_kidsL nd run notDone
  have v : Valid (advanceTo s c).flag (advanceTo s c).bank (advanceTo s c).credits := advanced valid
  have r : live bopP uopP M60 (k+1) (advanceTo s c).flag (advanceTo s c).bank.toFinset := run'
  refine ⟨advanceTo s c,?_,nd',v,r⟩
  rw [children,passing valid run]
  exact List.mem_filter.mpr ⟨List.mem_map.mpr ⟨c,mem,rfl⟩,passing v r⟩





end LayerCredit

namespace StrictSearch

open OneNotParam.Table124760 OneNotParam.Projection124760
open ChainWide

def speed (a b : Nat) : Nat → Bool → List Nat → Bool
  | 0,u,ws => nopt 0 u ws
  | 1,u,ws => nopt 1 u ws
  | k+2,u,ws =>
    if k < 2 then nopt (k+2) u ws else if kill a b ws then false else
      stepF u (k+1) (speed a b (k+1) true) (speed a b (k+1) false) ws

theorem speed_eq (a b : Nat) (k : Nat) : ∀ u ws, speed a b k u ws = reduced a b k u ws := by
  induction k with
  | zero => intro u ws; rfl
  | succ k ih =>
    cases k with
    | zero => intro u ws; rfl
    | succ k =>
      intro u ws
      rw [speed,reduced]
      by_cases small : k < 2
      · simp [small]
      simp only [small, ↓reduceIte]
      by_cases cut : kill a b ws = true
      · simp [cut]
      simp only [cut, ↓reduceIte, stepF_eq]
      have next : (fun p : Bool × List Nat => bif p.1 then speed a b (k+1) true p.2
          else speed a b (k+1) false p.2) = fun p => reduced a b (k+1) p.1 p.2 := by
        funext p
        obtain ⟨v,w⟩ := p
        cases v <;> simpa using ih _ w
      rw [next]

def test (a b k : Nat) (xs : List Nat) :=
  (xs.sublists.filter (rootAt k)).all fun ws => !speed a b k true ws

theorem tested {a b k xs} (h : test a b k xs = true) : goodBank a b k xs = true := by
  simpa [test,goodBank,speed_eq] using h

end StrictSearch

namespace SparseLayers

open ChainWide LayerCredit
open OneNotParam.Table124760

def bare (a b k : Nat) (ls : List State) : Bool :=
  ls.all fun s => !StrictSearch.speed a b k s.flag s.bank

theorem terminal {a b k : Nat} {ls : List State} (done : bare a b k ls = true) :
    Closed k ls := by
  intro s hs nd _ h
  have val := List.all_eq_true.mp done s hs
  rw [StrictSearch.speed_eq, reducedComplete a b k _ _ nd h] at val
  cases val

def gen (a b k : Nat) (ls : List State) : List State :=
  ls.flatMap (children a b k)

theorem transfer {a b k : Nat} {ss children : List State}
    (finish : noGoal ss = true) (equal : gen a b (k+1) ss = children) (hc : Closed (k+1) children) :
    Closed (k+2) ss := by
  intro s hs nd valid h
  have ng : s.bank ≠ [M60] := by
    intro eq
    have bad := List.all_eq_true.mp finish s hs
    simp [eq] at bad
  obtain ⟨c,found,nd',valid',next⟩ := LayerCredit.next (a := a) (b := b) nd valid h ng
  apply hc c _ nd' valid' next
  rw [← equal]
  exact List.mem_flatMap.mpr ⟨s,hs,found⟩



end SparseLayers

namespace SparsePick

open LayerCredit SparseLayers




def mk (a b : Nat) (masks : List Nat) (bank : List Nat) (code : Nat) :
    State := ⟨code.testBit 0,CreditWords.pool a b bank, masks.zipIdx.map
      (fun (mask,i) => (CreditWords.packed a b mask,(code >>> (1+4*i)) % 16))⟩

end SparsePick

namespace SparseCode

open SparsePick LayerCredit


def table (bits : Nat) (ws : List Nat) : Nat :=
  ws.foldr (fun w tail => w ||| (tail <<< bits)) 0


end SparseCode

namespace SparseIndex

open LayerCredit SparseLayers
open OneNotParam.Table124760 EmitCredit

def point (k : Nat) (s : State) : Prop :=
  s.bank.Nodup → Valid s.flag s.bank s.credits → ¬ live bopP uopP M60 k s.flag s.bank.toFinset

def range (k : Nat) (get : Nat → State) (lo hi : Nat) : Prop :=
  ∀ i, lo ≤ i → i < hi → point k (get i)

def rows (get : Nat → State) (lo len : Nat) :=
  (List.range' lo len).map get

theorem used {k lo len get} (ok : Closed k (rows get lo len)) : range k get lo (lo+len) := by
  intro i hlo hhi
  apply ok
  apply List.mem_map.mpr
  exact ⟨i,List.mem_range'_1.mpr ⟨hlo,hhi⟩,rfl⟩

theorem base {a b k lo len get} (h : bare a b k (rows get lo len) = true) :
    range k get lo (lo+len) := used (terminal h)

theorem followed {k n : Nat} {get : Nat → State} (ok : range k get 0 n) (ids : List Nat)
    (small : ids.all (fun i => Nat.blt i n) = true) : Closed k (ids.map get) := by
  intro s hs
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hs
  exact ok i (Nat.zero_le _) (Nat.blt_eq.mp (List.all_eq_true.mp small i hi))

theorem move (a b : Nat) {k n get next lo len} (h : range (k+1) next 0 n) (indices : List Nat)
    (small : indices.all (fun i => Nat.blt i n) = true) (goal : noGoal (rows get lo len) = true)
    (eq : gen a b (k+1) (rows get lo len) = indices.map next) :
    range (k+2) get lo (lo+len) := used (transfer goal eq (followed h indices small))

theorem join {k get lo mid hi} (l : range k get lo mid) (r : range k get mid hi) : range k get lo hi := by
  intro i hlo hhi
  by_cases h : i < mid
  · exact l i hlo h
  · exact r i (by omega) hhi

def reprice (previous : List Credit) (changed : Nat) : List Credit :=
  previous.zipIdx.map fun (e,i) => (e.1,if changed.testBit i then e.2-1 else e.2)

def subbank (bank : List Nat) (take : Nat) : List Nat :=
  (bank.zipIdx.filter (fun p => take.testBit p.2)).map Prod.fst

def insertWord (w : Nat) (ws : List Nat) : List Nat :=
  match ws with
  | [] => [w]
  | h :: t => if w ≤ h then w :: h :: t else h :: insertWord w t

def nextState (a b maskBits wordBits keepBits : Nat) (dict : Nat) (prior : Nat → State) (code : Nat) : State :=
  let flag := code.testBit 0
  let changed := (code >>> 1) % (1 <<< maskBits)
  let addr := (code >>> (1+maskBits)) % (1 <<< wordBits)
  let keep := (code >>> (1+maskBits+wordBits)) % (1 <<< keepBits)
  let old := prior (code >>> (1+maskBits+wordBits+keepBits))
  let word := (dict >>> (addr*(a+b))) % (1 <<< (a+b))
  ⟨flag,insertWord (CreditWords.packed a b word) (subbank old.bank keep),reprice old.credits changed⟩

def sequence : List Nat → Nat → List Nat
  | [],_ => []
  | x::xs,i =>
    if x % 2 = 0 then (x/2)::sequence xs i else
    let n := x/2+1
    List.range' i n ++ sequence xs (i+n)

end SparseIndex

namespace FastCredit

open OneNotParam.Table124760 OneNotParam.Projection124760
open ChainWide EmitCredit

def flat (n w : Nat) : Bool :=
  let v := Nat.land n w
  Nat.beq v 0 || Nat.beq v n

theorem flat_eq (n w : Nat) : flat n w = decide (Cst n w) := by
  unfold flat Cst
  rw [land_eq,Nat.and_comm n w]
  change ((w &&& n == 0) || (w &&& n == n)) = decide (w &&& n = 0 ∨ w &&& n = n)
  simp [Bool.beq_eq_decide_eq]

def within (n : Nat) : List Nat → Nat → Bool
  | [],_ => true
  | w::ws,left =>
    if flat n w then
      match left with
      | 0 => false
      | r+1 => within n ws r
    else within n ws left

theorem within_iff (n : Nat) (ws : List Nat) (left : Nat) :
    within n ws left = true ↔ ws.countP (flat n) ≤ left := by
  induction ws generalizing left with
  | nil => simp [within]
  | cons w ws ih =>
    cases left <;> cases h : flat n w <;> simp [within,h,ih]

theorem count_eq (n : Nat) {ws : List Nat} (nd : ws.Nodup) :
    ws.countP (flat n) = (ws.toFinset.filter (Cst n)).card := by
  have pred : flat n = (fun w => decide (Cst n w)) := funext (flat_eq n)
  rw [pred,List.filter_toFinset, List.toFinset_card_of_nodup (nd.filter _), List.countP_eq_length_filter]

def accepts (cap : Nat) (ws : List Nat) (cs : List Credit) : Bool :=
  cs.all fun e => Nat.ble e.2 cap && within e.1 ws (cap-e.2)

theorem accepted {cap : Nat} {u : Bool} {ws : List Nat} {cs : List Credit}
    (nd : ws.Nodup) (h : live bopP uopP M60 cap u ws.toFinset) (valid : Valid u ws cs) :
    accepts cap ws cs = true := by
  have prior := EmitCredit.accepted valid h
  apply List.all_eq_true.mpr
  intro e he
  have budget := of_decide_eq_true (List.all_eq_true.mp prior e he)
  simp only [Bool.and_eq_true,Nat.ble_eq]
  refine ⟨by omega,(within_iff _ _ _).mpr ?_⟩
  rw [count_eq _ nd]
  omega

abbrev Frame := Credit × List Nat

def frames (ws : List Nat) (cs : List Credit) : List Frame :=
  cs.map fun e => (e,ws.map fun w => w &&& e.1)

def shared (f : Frame) (w : Nat) : Bool :=
  let v := w &&& f.1.1
  Nat.beq v 0 || Nat.beq v f.1.1 || f.2.contains v

theorem shared_eq (p : List Nat) (e : Credit) (w : Nat) :
    shared (e,p.map fun x => x &&& e.1) w = free p e.1 w := by
  unfold shared free
  change ((w &&& e.1 == 0) || (w &&& e.1 == e.1) || (p.map (fun x => x &&& e.1)).contains (w &&& e.1)) = _
  simp only [List.contains_eq_any_beq,List.any_map,Function.comp_def,Bool.beq_eq_decide_eq]
  congr 1
  apply congrArg (fun f : Nat → Bool => p.any f)
  funext v
  by_cases h : w &&& e.1 = v &&& e.1
  · simp [h]
  · simp [h,Ne.symm h]

def single (z : Nat) (paid : Bool) (f : Frame) : Credit :=
  (f.1.1, if shared f z then f.1.2 else if paid then f.1.2-1 else 0)

theorem single_eq (p : List Nat) (e : Credit) (w : Nat) (paid : Bool) :
    single w paid (e,p.map fun x => x &&& e.1) = EmitCredit.price p [w] paid e := by
  simp only [single,EmitCredit.price,shared_eq,List.all_cons,List.all_nil,Bool.and_true]

def advance (parent child : Bool) (p c : List Nat) (cs : List Credit) (cache : List Frame) : List Credit :=
  if child && !parent then clear cs else
  let missing := fresh p c
  match missing with
  | [] => cs
  | [z] => if generated parent child p z then cache.map (single z true) else cache.map (single z false)
  | more => cs.map (EmitCredit.price p more false)

theorem advance_eq (parent child : Bool) (p c : List Nat) (cs : List Credit) :
    advance parent child p c cs (frames p cs) = EmitCredit.advance parent child p c cs := by
  unfold advance EmitCredit.advance
  cases hq : child && !parent
  · cases h : fresh p c with
    | nil => rfl
    | cons z rest =>
      cases rest with
      | nil => cases generated parent child p z <;> simp [frames,List.map_map,Function.comp_def,single_eq]
      | cons head tail => rfl
  · rfl



end FastCredit

namespace SparseFast

open LayerCredit SparseIndex
open OneNotParam.Table124760 ChainWide EmitCredit

def filterOne (a b k : Nat) (p : State) (cache : List FastCredit.Frame) (c : Bool × List Nat) : Option State :=
  if kill a b c.2 then none else
  let cs := FastCredit.advance p.flag c.1 p.bank c.2 p.credits cache
  if FastCredit.accepts k c.2 cs then some ⟨c.1,c.2,cs⟩ else none

def children (a b k : Nat) (p : State) : List State :=
  let cache := FastCredit.frames p.bank p.credits
  (kidsL p.flag k p.bank).filterMap (filterOne a b k p cache)

def gen (a b k : Nat) (ps : List State) := ps.flatMap (children a b k)

theorem descend {a b k : Nat} {s : State} (nd : s.bank.Nodup) (ok : Valid s.flag s.bank s.credits)
    (h : live bopP uopP M60 (k+2) s.flag s.bank.toFinset) (ng : s.bank ≠ [M60]) :
    ∃ c ∈ children a b (k+1) s, c.bank.Nodup ∧ Valid c.flag c.bank c.credits ∧
      live bopP uopP M60 (k+1) c.flag c.bank.toFinset := by
  obtain ⟨raw,hr,nd',tail⟩ := step_kidsL nd h ng
  let cs := EmitCredit.advance s.flag raw.1 s.bank raw.2 s.credits
  have ok' : Valid raw.1 raw.2 cs := advanced ok
  have pass := FastCredit.accepted nd' tail ok'
  refine ⟨⟨raw.1,raw.2,cs⟩,List.mem_filterMap.mpr ⟨raw,hr,?_⟩,nd',ok',tail⟩
  simp [filterOne,noKill tail,FastCredit.advance_eq,cs] at pass ⊢
  exact pass

theorem step {a b k : Nat} {ps known : List State} (ng : noGoal ps = true)
    (eq : gen a b (k+1) ps = known) (closed : Closed (k+1) known) : Closed (k+2) ps := by
  intro s hs nd ok h
  have ne : s.bank ≠ [M60] := by
    intro eq
    have caught := List.all_eq_true.mp ng s hs
    simp [eq] at caught
  obtain ⟨c,found,nd',valid',tail⟩ := descend (a := a) (b := b) nd ok h ne
  apply closed c _ nd' valid' tail
  rw [← eq]
  exact List.mem_flatMap.mpr ⟨s,hs,found⟩

theorem move (a b : Nat) {k n get next lo len} (h : range (k+1) next 0 n) (indices : List Nat)
    (small : indices.all (fun i => Nat.blt i n) = true) (goal : noGoal (rows get lo len) = true)
    (eq : gen a b (k+1) (rows get lo len) = indices.map next) :
    range (k+2) get lo (lo+len) := used (step goal eq (followed h indices small))

end SparseFast

namespace SM0b169f18b
open CreditWords CounterCore ChainWide
def bank := [pword 112 18724,pword 8064 37448,pword 57344 37448,pword 7280 56173]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : goodBank 5 3 6 bank = true := FastStream.checked (by decide +kernel)
def m : Machine := ⟨5,3,6,bank,checked⟩
end SM0b169f18b

namespace SM3fe46e011
open CreditWords CounterCore ChainWide
def bank := [pword 2031616 415641996,pword 65013696 554189328,pword 67106816 1108378656,pword 2080374784 1108378656,pword 1984 1801115317]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : goodBank 6 5 8 bank = true := FastStream.checked (by decide +kernel)
def m : Machine := ⟨6,5,8,bank,checked⟩
end SM3fe46e011

namespace SM864e94ee1
open CreditWords CounterCore ChainWide
def bank := [pword 480 279620,pword 122880 559240,pword 130560 1118480,pword 1966080 1118480,pword 480 1957341]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : goodBank 5 4 7 bank = true := FastStream.checked (by decide +kernel)
def m : Machine := ⟨5,4,7,bank,checked⟩
end SM864e94ee1

namespace SMf5f5610d9
open CreditWords CounterCore ChainWide
def bank := [pword 63488 138547332,pword 65472 831283992,pword 67043328 1108378656,pword 2080374784 1662567984,pword 65011712 1801115317]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : goodBank 6 5 8 bank = true := FastStream.checked (by decide +kernel)
def m : Machine := ⟨6,5,8,bank,checked⟩
end SMf5f5610d9

namespace Sparse2042
open CreditWords CreditStart CounterCore
open OneNotParam.Table124760 OneNotParam.Projection124760 PaidStep
def bank := [pword 36892925197465681920 1446803456761533460,pword 8589803520 1736164148113840152,pword 144115179485921280 2314885530818453536,pword 130560 21412691160070695208,pword 36749372959343247360 32408397431458349504,pword 560759486545920 27489265678469135741]
def book : List Chart := [
  ⟨packed 8 8 29683,[0,56,32,40,48,8],[329,324,330,325,328],SM3fe46e011.m⟩,
  ⟨packed 8 8 8031,[0,16,24,32,48,8],[325,324,327,326,328],SMf5f5610d9.m⟩,
  ⟨packed 8 8 10127,[0,56,16,24,8],[325,329,324,326],SM864e94ee1.m⟩,
  ⟨packed 8 8 13011,[0,56,32,48,8],[325,329,328],SM0b169f18b.m⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem validity : EmitCredit.Valid true bank (entries book) := by
  have v : valid M2 M60 1 bank.toFinset (entries book) := prepare (by decide +kernel)
  intro e he
  obtain ⟨h1,h2,h3,h4⟩ := v e he
  exact ⟨⟨h1,h2,h3⟩,h4⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem finish (excluded : ¬ live bopP uopP M60 10 true bank.toFinset) :
    RootGlue.obligation 2042 :=
  original (m := 50175934510) (cap := 10) (ys := [5,29,1,19,2,20,32,33]) (ns := [23,35,25,31,26,3,21,27]) (xs := bank)
    (by decide +kernel) (noBuild (by decide +kernel) (by decide +kernel) excluded)
end Sparse2042

namespace FastIndexP2042
open SparseIndex LayerCredit
def d := SparseCode.table 60 [27037867112923272,288704271074017281,585182210607053852,383515254341944510,900320194436291576,191947422487407657,639978301734353621,1101146737109552830,1007957463321474474,1048239]
def v10 (_ : Nat) : State := ⟨true,Sparse2042.bank,CreditStart.entries Sparse2042.book⟩
def v9 (i : Nat) : State := nextState 8 8 4 6 6 d v10
  ((SparseCode.table 60 [287924711679060045,1146412198402813949,914219315762298067,12424606] >>> (17*(i % 32))) % (1 <<< 17))
def v8 (i : Nat) : State := nextState 8 8 4 6 7 d v9
  (((if i < 32 then SparseCode.table 60 [803875483367370967,719484296870404033,506626079240679550,142601194477198997,1038574469494859324,193794094491422471,898371301508038779,1110379744367606875,715824860382468721,776021198418689147,179681958038543340,2743104825605] else (if i < 64 then SparseCode.table 60 [1130670064015112615,413372059559578313,1098571394986300412,935388892565928876,1038594186854263980,140947167899209547,963653723149226939,496096754235964045,724894725372348917,780805878842080607,501704774113776108,7553704245967] else SparseCode.table 60 [554706634683251499,913702612904101854,550544706630760526,647356862353543097,1078592300616510846,771481526])) >>> (22*(i % 32))) % (1 <<< 22))
def v7 (i : Nat) : State := nextState 8 8 4 6 7 d v8
  (((if i < 96 then (if i < 32 then SparseCode.table 60 [791511840592095799,124639542588702838,1116996932486522208,1092932492495698835,20219710199446545,881599100943399335,629143869624517182,541410888955866592,1109399294029360600,40205258775387162,913141066827414287,716449518296859742,542216135218509025,52182] else (if i < 64 then SparseCode.table 60 [809577516851911455,137983277185468334,542804872173270242,1109400668418936278,83274092742081602,913207037526604587,716950967539829822,1121289426000373091,1081959091627231130,146328200105819265,971794520654003167,647158400210145660,401856878975202532,160729] else SparseCode.table 60 [913291699924564779,178784088886711966,836117947126605158,1115738889352597212,255523451924911314,476516203350801195,701170921058049658,404865241660220775,796829441290659801,310400628317531403,1035012036914477867,935727578418750270,406932224789154792,308185])) else (if i < 128 then SparseCode.table 60 [913441233510836791,421217755968415550,1128836667316069738,529713016585145314,439621422603349349,913551712554695647,998338308374245950,410705847605747180,532952104549379033,480440244402191778,913575087378365371,782425027400545566,411585456936274925,452569] else (if i < 160 then SparseCode.table 60 [855056066568894623,358246668541344122,1133023414453999598,1111244137102266053,533643552034282969,1035223147448417247,467014784482524282,1134800225287759215,539288565196525022,610758214574792211,1035311104086194987,953601550281590078,1136999441890245617,585186] else SparseCode.table 60 [107597622690248767,1061687957447756095,643267570]))) >>> (25*(i % 32))) % (1 <<< 25))
set_option maxHeartbeats 0 in
theorem b7_0 : range 7 v7 0 40 := base (a := 8) (b := 8) (len := 40) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem b7_40 : range 7 v7 40 51 := base (a := 8) (b := 8) (len := 11) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem b7_51 : range 7 v7 51 70 := base (a := 8) (b := 8) (len := 19) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem b7_70 : range 7 v7 70 110 := base (a := 8) (b := 8) (len := 40) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem b7_110 : range 7 v7 110 131 := base (a := 8) (b := 8) (len := 21) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem b7_131 : range 7 v7 131 139 := base (a := 8) (b := 8) (len := 8) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem b7_139 : range 7 v7 139 166 := base (a := 8) (b := 8) (len := 27) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem h7 : range 7 v7 0 166 := (join (join b7_0 (join b7_40 b7_51)) (join (join b7_70 b7_110) (join b7_131 b7_139)))
set_option maxHeartbeats 0 in
theorem b8_0 : range 8 v8 0 6 := SparseFast.move 8 8 (len := 6) h7 (sequence [33,14,11,4,9] 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem b8_6 : range 8 v8 6 12 := SparseFast.move 8 8 (len := 6) h7 (sequence [3,6,3,26,48,3,34,1,38,1,36,56,11,18,5,20,1] 28) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem b8_12 : range 8 v8 12 18 := SparseFast.move 8 8 (len := 6) h7 (sequence [0,44,4,72,1,2,24,58,6,74,1,8,60,68,26,38,1,78,1,46,62,48,1,10,16,30,40,50,54,3,80,86,88,3,92,5,12,32,42,52,66,70,1,82,90,94,98,100,1] 46) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem b8_18 : range 8 v8 18 24 := SparseFast.move 8 8 (len := 6) h7 (sequence [14,36,1,56,7,0,72,1,2,122,74,1,4,1] 60) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem b8_24 : range 8 v8 24 30 := SparseFast.move 8 8 (len := 6) h7 (sequence [6,1,8,124,78,1,10,16,120,1,80,128,130,1,134,3,12,126,82,132,136,138,5,34,1] 68) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem b8_30 : range 8 v8 30 36 := SparseFast.move 8 8 (len := 6) h7 (sequence [36,148,9,22,1,24,150,156,1,26,38,160,3,28,3,30,40,120,1,162,166,5] 78) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem b8_36 : range 8 v8 36 42 := SparseFast.move 8 8 (len := 6) h7 (sequence [32,42,152,154,164,168,172,176,9,44,192,1,46,188,1,48,3] 93) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem b8_42 : range 8 v8 42 48 := SparseFast.move 8 8 (len := 6) h7 (sequence [50,54,194,196,134,3,52,190,198,202,56,148,3,160,1,58,122,150,208,60,68,124,210,62,188] 102) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem b8_48 : range 8 v8 48 54 := SparseFast.move 8 8 (len := 6) h7 (sequence [64,1,66,70,126,152,154,190,212,136,172,202,214,1,76,3,72,192,9,74,156,208,1,226,3,76,232,9] 107) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem b8_54 : range 8 v8 54 60 := SparseFast.move 8 8 (len := 6) h7 (sequence [222,5,250,5,78,210,160,9,224,226,3,80,220,162,194,1,228,1,244,252,254,5] 124) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem b8_60 : range 8 v8 60 66 := SparseFast.move 8 8 (len := 6) h7 (sequence [82,164,212,230,234,1,246,258,268,272,3,224,1,226,1,92,130,196,134,228,3,230,288,290,292] 142) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem b8_66 : range 8 v8 66 72 := SparseFast.move 8 8 (len := 6) h7 (sequence [94,132,168,136,234,288,292,1,96,3,260,1,98,138,172,302,1,268,304,1,100,198,202,272,290,292,102,104,140,178,274,1,144,5,182,206,1] 149) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem b8_72 : range 8 v8 72 78 := SparseFast.move 8 8 (len := 6) h7 (sequence [110,142,180,310,1,144,276,1,296,112,146,312,316,182,1,280,322,1,114,204,314,206,282,294,296,116,306,1,186,284,308,1,118,216,328,186,286,298,330] 160) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem b8_78 : range 8 v8 78 79 := SparseFast.move 8 8 (len := 1) h7 (sequence [] 166) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem h8 : range 8 v8 0 79 := (join (join (join b8_0 (join b8_6 b8_12)) (join (join b8_18 b8_24) (join b8_30 b8_36))) (join (join b8_42 (join b8_48 b8_54)) (join (join b8_60 b8_66) (join b8_72 b8_78))))
set_option maxHeartbeats 0 in
theorem b9_0 : range 9 v9 0 6 := SparseFast.move 8 8 (len := 6) h8 (sequence [35,0,2,3,16,15,4,6,36,17,8,10,5,46,7,12,14,38,56,58,74,3,48,3,66,82,3,16,1,60,76,88,19] 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem b9_6 : range 9 v9 6 12 := SparseFast.move 8 8 (len := 6) h8 (sequence [24,42,78,46,102,9,26,44,64,90,48,104,122,126,1,28,50,92,66,1,114,3,30,80,94,82,116,124,126,1,32,52,70,84,1,118,128,5,34,54,72,86,98,1,120,130,132,1,138,140,3] 61) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem h9 : range 9 v9 0 12 := (join b9_0 b9_6)
set_option maxHeartbeats 0 in
theorem b10_0 : range 10 v10 0 1 := SparseFast.move 8 8 (len := 1) h9 (sequence [23] 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem h10 : range 10 v10 0 1 := b10_0
theorem closed : RootGlue.obligation 2042 := Sparse2042.finish (fun run => h10 0 (by decide) (by decide) (by decide +kernel) Sparse2042.validity run)
end FastIndexP2042

namespace GateOrigin

open OneNotParam.Table124760 EmitCredit

def Origin (u : Bool) (ws : List Nat) (c : Bool × List Nat) : Prop :=
  ∃ w, generated u c.1 ws w = true ∧ ∀ x ∈ c.2, x = w ∨ x ∈ ws

theorem wasBinary {a b w : Nat} {ws : List Nat} (ha : a ∈ ws) (hb : b ∈ ws)
    (out : w = a &&& b ∨ w = a ||| b) (u v : Bool) : generated u v ws w = true := by
  simp only [generated,Bool.or_eq_true,Bool.and_eq_true,List.any_eq_true,beq_iff_eq]
  exact Or.inr ⟨a,ha,b,hb,out⟩

theorem kept {d t f : Bool} {bank : List Nat} {q : Bool × List Nat}
    (h : q ∈ keepChk d t f bank) : q.2 = bank := by
  unfold keepChk at h
  repeat first | split at h | exact (List.not_mem_nil h).elim | exact congrArg Prod.snd (List.mem_singleton.mp h)

theorem bin {u d : Bool} {maxNext sz a b sa sb base w : Nat} {ws r : List Nat} {q}
    (ha : a ∈ ws) (hb : b ∈ ws) (hr : r ⊆ ws) (out : w = a &&& b ∨ w = a ||| b)
    (h : q ∈ kidsBOne d maxNext sz ws a b sa sb base r w) : Origin u ws q := by
  unfold kidsBOne at h
  have h' := mem_ite_nil h
  simp only [List.mem_append,or_assoc] at h'
  refine ⟨w,wasBinary ha hb out _ _,?_⟩
  rcases h' with h | h | h | h <;> rw [kept (mem_ite_nil h)] <;> intro x hx <;> simp only [mem_ins] at hx
  · exact hx.imp_right (fun hi => hr hi)
  · exact hx.elim Or.inl (fun side => Or.inr (side.elim (fun eq => eq ▸ ha) (fun hi => hr hi)))
  · exact hx.elim Or.inl (fun side => Or.inr (side.elim (fun eq => eq ▸ hb) (fun hi => hr hi)))
  · rcases hx with eq | eq | eq | old
    · exact Or.inl eq
    · exact Or.inr (eq ▸ ha)
    · exact Or.inr (eq ▸ hb)
    · exact Or.inr (hr old)

theorem middle {u d : Bool} {maxNext sz a sa pc mc : Nat} {ws pre rest mid : List Nat} {q}
    (ha : a ∈ ws) (p : pre ⊆ ws) (r : rest ⊆ ws) (m : mid ⊆ ws)
    (h : q ∈ innerKids d maxNext sz ws a sa pre pc rest mid mc) : Origin u ws q := by
  induction rest generalizing mid mc with
  | nil => simp [innerKids] at h
  | cons b tail ih =>
    have ⟨hb,ht⟩ := List.cons_subset.mp r
    have hr : rOf pre mid tail ⊆ ws := by simp [rOf,p,m,ht]
    simp only [innerKids,List.mem_append,or_assoc] at h
    rcases h with h | h | h
    · exact bin ha hb hr (Or.inl rfl) h
    · exact bin ha hb hr (Or.inr rfl) h
    · exact ih ht (List.cons_subset.mpr ⟨hb,m⟩) h

theorem outer {u d : Bool} {maxNext sz pc : Nat} {ws pre rest : List Nat} {q}
    (p : pre ⊆ ws) (r : rest ⊆ ws) (h : q ∈ outerKids d maxNext sz ws rest pre pc) :
    Origin u ws q := by
  induction rest generalizing pre pc with
  | nil => simp [outerKids] at h
  | cons a tail ih =>
    have ⟨ha,ht⟩ := List.cons_subset.mp r
    simp only [outerKids,List.mem_append] at h
    rcases h with h | h
    · exact middle ha p ht (by simp) h
    · exact ih (List.cons_subset.mpr ⟨ha,p⟩) ht h

theorem un {maxNext sz a base : Nat} {ws r : List Nat} {q}
    (ha : a ∈ ws) (hr : r ⊆ ws) (h : q ∈ kidsUOne maxNext sz ws a base r) : Origin true ws q := by
  unfold kidsUOne at h
  have h' := mem_ite_nil h
  rw [List.mem_append] at h'
  have gate : generated true false ws (nneg a) = true := by
    simp only [generated,Bool.or_eq_true,Bool.and_eq_true,List.any_eq_true,beq_iff_eq]
    exact Or.inl ⟨⟨by decide,by decide⟩,a,ha,Nat.xor_comm _ _⟩
  rcases h' with h | h <;> obtain rfl := List.mem_singleton.mp (mem_ite_nil h) <;>
    refine ⟨nneg a,gate,?_⟩ <;> intro x hx <;> simp only [mem_ins] at hx
  · exact hx.imp_right (fun hi => hr hi)
  · exact hx.elim Or.inl (fun side => Or.inr (side.elim (fun eq => eq ▸ ha) (fun hi => hr hi)))

theorem unary {maxNext sz pc : Nat} {ws rest pre : List Nat} {q}
    (p : pre ⊆ ws) (r : rest ⊆ ws) (h : q ∈ uKids maxNext sz ws rest pre pc) :
    Origin true ws q := by
  induction rest generalizing pre pc with
  | nil => simp [uKids] at h
  | cons a tail ih =>
    have ⟨ha,ht⟩ := List.cons_subset.mp r
    simp only [uKids,List.mem_append] at h
    rcases h with h | h
    · exact un ha (by simp [p,ht]) h
    · exact ih (List.cons_subset.mpr ⟨ha,p⟩) ht h

theorem child {u : Bool} {k : Nat} {ws : List Nat} {c : Bool × List Nat} (h : c ∈ kidsL u k ws) :
    Origin u ws c := by
  unfold kidsL at h
  dsimp only at h
  split at h <;> rename_i hq
  · exact outer (by simp) (by simp) (mem_ite_nil h)
  · have hu : u = true := by cases u <;> simp_all
    rw [List.mem_append] at h
    exact h.elim (outer (by simp) (by simp)) (fun h => hu ▸ unary (by simp) (by simp) h)


end GateOrigin

namespace GateCredit

open OneNotParam.Table124760 ChainWide
open EmitCredit
open FastCredit (Frame frames single)

theorem uniqueList {w : Nat} {xs : List Nat} (nd : xs.Nodup) (all : ∀ x ∈ xs, x=w) :
    xs=[] ∨ xs=[w] := by
  cases xs with
  | nil => exact Or.inl rfl
  | cons z tail =>
    obtain rfl := all z (by simp)
    cases tail with
    | nil => exact Or.inr rfl
    | cons x xs =>
      obtain rfl := all x (by simp)
      simp at nd

def advance (u v : Bool) (p c : List Nat) (cs : List Credit) (fs : List Frame) : List Credit :=
  if v && !u then clear cs else
    match c.find? (fun w => !p.contains w) with
    | none => cs
    | some w => fs.map (single w true)

theorem advance_eq {u : Bool} {k : Nat} {p : List Nat} {c : Bool × List Nat}
    (mem : c ∈ kidsL u k p) (nd : c.2.Nodup) (cs : List Credit) :
    advance u c.1 p c.2 cs (frames p cs) = EmitCredit.advance u c.1 p c.2 cs := by
  obtain ⟨w,gate,all⟩ := GateOrigin.child mem
  have uniq : fresh p c.2 = [] ∨ fresh p c.2 = [w] := by
    refine uniqueList (nd.filter _) ?_
    intro x hx
    obtain ⟨xc,xp⟩ := List.mem_filter.mp hx
    rcases all x xc with hit | old
    · exact hit
    · simp [old] at xp
  have head : c.2.find? (fun w => !p.contains w) = (fresh p c.2).head? := List.head?_filter.symm
  rw [← FastCredit.advance_eq]
  unfold advance FastCredit.advance
  rw [head]
  cases c.1 && !u
  · rcases uniq with eq | eq
    · simp [eq]
    · simp [eq,gate]
  · rfl



end GateCredit

namespace GateFirst

open LayerCredit SparseIndex
open OneNotParam.Table124760 ChainWide EmitCredit

def one (a b k : Nat) (p : State) (fs : List FastCredit.Frame) (c : Bool × List Nat) : Option State :=
  let cs := GateCredit.advance p.flag c.1 p.bank c.2 p.credits fs
  if FastCredit.accepts k c.2 cs then
    if kill a b c.2 then none else some ⟨c.1,c.2,cs⟩
  else none

def next (a b k : Nat) (p : State) : List State :=
  let fs := FastCredit.frames p.bank p.credits
  (kidsL p.flag k p.bank).filterMap (one a b k p fs)

def children (a b k : Nat) (ps : List State) := ps.flatMap (next a b k)

theorem descend {a b k : Nat} {s : State} (nd : s.bank.Nodup) (ok : Valid s.flag s.bank s.credits)
    (h : live bopP uopP M60 (k+2) s.flag s.bank.toFinset) (ng : s.bank ≠ [M60]) :
    ∃ c ∈ next a b (k+1) s, c.bank.Nodup ∧ Valid c.flag c.bank c.credits ∧
      live bopP uopP M60 (k+1) c.flag c.bank.toFinset := by
  obtain ⟨raw,hr,good,tail⟩ := step_kidsL nd h ng
  let cs := EmitCredit.advance s.flag raw.1 s.bank raw.2 s.credits
  have valid : Valid raw.1 raw.2 cs := advanced ok
  have pass := FastCredit.accepted good tail valid
  refine ⟨⟨raw.1,raw.2,cs⟩,List.mem_filterMap.mpr ⟨raw,hr,?_⟩,good,valid,tail⟩
  simp [one,GateCredit.advance_eq hr good,noKill tail]
  exact ⟨pass,rfl⟩

theorem step {a b k : Nat} {ps known : List State} (ng : noGoal ps = true)
    (eq : children a b (k+1) ps = known) (closed : Closed (k+1) known) : Closed (k+2) ps := by
  intro s hs nd ok run
  have ne : s.bank ≠ [M60] := by
    intro eq
    have caught := List.all_eq_true.mp ng s hs
    simp [eq] at caught
  obtain ⟨c,found,nd',valid',tail⟩ := descend (a := a) (b := b) nd ok run ne
  apply closed c _ nd' valid' tail
  rw [← eq]
  exact List.mem_flatMap.mpr ⟨s,hs,found⟩

theorem move (a b : Nat) {k n get next lo len} (h : range (k+1) next 0 n) (indices : List Nat)
    (small : indices.all (fun i => Nat.blt i n) = true) (goal : noGoal (rows get lo len) = true)
    (eq : children a b (k+1) (rows get lo len) = indices.map next) :
    range (k+2) get lo (lo+len) := used (step goal eq (followed h indices small))

end GateFirst

namespace SemanticStart

open OneNotParam.Table124760 OneNotParam.Projection124760
open CounterCore PaidOracle EmitCredit

structure Model where
  cap : Nat
  bank : List Nat
  excludes : ¬ build bopP uopP M60 cap true bank.toFinset

def ordinary (m : Machine) (nd : m.bank.Nodup) : Model :=
  ⟨m.cap,m.bank,fun h => ChainWide.noBuildFast m.positives m.negatives nd m.certified h⟩

structure View where
  mask : Nat
  yes : List Nat
  no : List Nat
  model : Model

def geometric (S : Finset Nat) (v : View) : Prop :=
  let n := v.mask
  let rows := rectRows v.yes v.no
  (n &&& M2 = n ∧ M60 &&& n ≠ 0 ∧ M60 &&& n ≠ n) ∧
  rows.length = 648 ∧ pack rows n = M2 ∧ pack rows (M60 &&& n) = M60 ∧
  ∀ x ∈ S, Available v.model.bank.toFinset (pack rows (x &&& n))

def quickGeometric (S : Finset Nat) (v : View) : Prop :=
  let n := v.mask
  (n &&& M2 = n ∧ M60 &&& n ≠ 0 ∧ M60 &&& n ≠ n) ∧
  648 = 648 ∧ FastRectangle.value v.yes v.no n = M2 ∧ FastRectangle.value v.yes v.no (M60 &&& n) = M60 ∧
  ∀ x ∈ S, Available v.model.bank.toFinset (FastRectangle.value v.yes v.no (x &&& n))

instance (S : Finset Nat) (v : View) : Decidable (geometric S v) := by
  letI : Decidable (quickGeometric S v) := by unfold quickGeometric; infer_instance
  apply decidable_of_iff (quickGeometric S v)
  simp only [quickGeometric,geometric,FastRectangle.rowLen,FastRectangle.packed]

def credits (vs : List View) : List Credit := vs.map fun v => (v.mask,v.model.cap+1)

theorem ready {vs : List View} {ws : List Nat} (ok : ∀ v ∈ vs, geometric ws.toFinset v) :
    Valid true ws (credits vs) := by
  intro e he
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp he
  obtain ⟨sane,len,mask,goal,inputs⟩ := ok v hv
  refine ⟨sane,?_⟩
  intro q hq t ht run
  apply v.model.excludes
  apply build_mono (k := q) _ (by omega)
  apply projectedBuild len mask goal run (by simpa [quota] using ht) v.model.bank.toFinset
  rintro x (⟨y,hy,rfl⟩ | hx)
  · exact inputs y hy
  · rcases hx with rfl | hx
    · exact Or.inl (pack_zero _)
    · have eq : x = v.mask := hx
      exact Or.inr (Or.inl (eq ▸ mask))

end SemanticStart

namespace Q3_3_278_2_2_5
open CreditWords CounterCore ChainWide
def bank := [pword 2033600 270600,pword 63488 405900,pword 2033601 1082400,pword 2031616 1623600]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : goodBank 4 5 5 bank = true := FastStream.checked (by decide +kernel)
def m : Machine := ⟨4,5,5,bank,checked⟩
end Q3_3_278_2_2_5

namespace Q3_4_2154_2_3_7
open CreditWords CounterCore ChainWide
def bank := [pword 68182638336 4328785936,pword 536838144 6493178904,pword 68715314945 17315143744,pword 532676608 35712483972,pword 68182605824 60603003104]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : goodBank 5 7 7 bank = true := FastStream.checked (by decide +kernel)
def m : Machine := ⟨5,7,7,bank,checked⟩
end Q3_4_2154_2_3_7

namespace Q4_4_33830_3_3_8
open CreditWords CounterCore ChainWide
def bank := [pword 17171480576 985643689820216,pword 72022409665839104 5139427811205412,pword 35167192219648 7885149518561728,pword 72057576866443265 20276098762015872,pword 35167200604160 36328010281945104,pword 72022409665839104 63081196148493824]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : goodBank 5 11 8 bank = true := FastStream.checked (by decide +kernel)
def m : Machine := ⟨5,11,8,bank,checked⟩
end Q4_4_33830_3_3_8

namespace Q4_4_42574_3_3_8
open CreditWords CounterCore ChainWide
def bank := [pword 36749933718863347201 578721382704613384,pword 8556380160 2025524839466146844,pword 36749372959376670720 5787213827046133840,pword 562941363486720 6944656592455360608,pword 560759486676480 18519084246547628288,pword 36892925197465681920 27778626369821442432]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : goodBank 8 8 8 bank = true := FastStream.checked (by decide +kernel)
def m : Machine := ⟨8,8,8,bank,checked⟩
end Q4_4_42574_3_3_8

namespace Q3_4_1070_2_3_7
open CreditWords CounterCore ChainWide
def bank := [pword 68182638336 2164392968,pword 532676608 7575375388,pword 68186799873 17315143744,pword 4161536 38959073424,pword 68182605824 60603003104]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : goodBank 5 7 7 bank = true := FastStream.checked (by decide +kernel)
def m : Machine := ⟨5,7,7,bank,checked⟩
end Q3_4_1070_2_3_7

namespace Sub898864
open CreditWords CreditStart CounterCore
open OneNotParam.Table124760 OneNotParam.Projection124760 EmitCredit
def bank := pool 11 9 [98307,131100,214144,262368,303632,526080,528458]
def book : List Chart := [
  ⟨packed 11 9 518325,[18,45,0,36,63],[324,326,331,328,327,330,329],Q3_4_1070_2_3_7.m⟩,
  ⟨packed 11 9 572163,[0,72,9,81],[324,325,332,326,328],Q3_3_278_2_2_5.m⟩,
  ⟨packed 11 9 613635,[0,72,9,90],[324,325,332,327,329],Q3_3_278_2_2_5.m⟩,
  ⟨packed 11 9 679180,[18,72,27,90],[324,325,332,327,330],Q3_3_278_2_2_5.m⟩,
  ⟨packed 11 9 801632,[45,72,54,81],[324,325,332,326,331],Q3_3_278_2_2_5.m⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem validity : Valid true bank (entries book) := by
  have v : PaidStep.valid M2 M60 1 bank.toFinset (entries book) := prepare (by decide +kernel)
  intro e he
  obtain ⟨hn,h0,h1,h⟩ := v e he
  exact ⟨⟨hn,h0,h1⟩,h⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem finish (closed : ¬ live bopP uopP M60 10 true bank.toFinset) :
    ¬ build bopP uopP M60 10 true bank.toFinset := noBuild (by decide +kernel) (by decide +kernel) closed
end Sub898864

namespace Solve898864
open PEqualNP.Outside.V_meta_124919__k14_aux EmitCredit OneNotParam.Table124760
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check : scan 11 9 10 true Sub898864.bank (CreditStart.entries Sub898864.book) = false := by decide +kernel
theorem excludes : ¬ build bopP uopP M60 10 true Sub898864.bank.toFinset := Sub898864.finish (by
  intro h
  have yes := complete 11 9 10 (by decide +kernel) h Sub898864.validity
  rw [check] at yes
  cases yes)
def model : SemanticStart.Model := ⟨10,Sub898864.bank,excludes⟩
end Solve898864

namespace HybridTools

open SparseIndex LayerCredit SemanticStart
open OneNotParam.Table124760 OneNotParam.Projection124760
open EmitCredit

def Good (k : Nat) (s : State) (v : View) : Prop :=
  geometric s.bank.toFinset v ∧ k ≤ v.model.cap + (s.bank.toFinset.filter (Cst v.mask)).card

instance (k : Nat) (s : State) (v : View) : Decidable (Good k s v) := by unfold Good; infer_instance

theorem excluded {k : Nat} {s : State} (v : View) (eq : Good k s v) : point k s := by
  intro _ _ run
  have all : Valid true s.bank (credits [v]) := ready (by simpa using eq.1)
  obtain ⟨sane,strong⟩ := all (v.mask,v.model.cap+1) (by simp [credits])
  exact LiveCredit.rejects sane.1 sane.2.1 sane.2.2 (by cases s.flag <;> decide) strong
    (by change k < v.model.cap + 1 + (s.bank.toFinset.filter (Cst v.mask)).card; have h := eq.2; omega) run

theorem paid (a b k : Nat) (s : State) (check : EmitCredit.scan a b k s.flag s.bank s.credits = false) :
    point k s := by
  intro nd ok run
  rw [EmitCredit.complete a b k nd run ok] at check
  cases check

theorem bare (a b k : Nat) (s : State) (check : FastStream.scan a b k s.flag s.bank = false) :
    point k s := by
  intro nd _ run
  rw [← FastStream.same,ChainWide.reducedComplete a b k _ _ nd run] at check
  cases check


end HybridTools

namespace Fast3039Hybrid
open EmitCredit ChainWide OneNotParam.Table124760

def scan (lo a b : Nat) : Nat → Bool → List Nat → List Credit → Bool
  | 0,u,ws,_ => FastStream.scan a b 0 u ws
  | 1,u,ws,_ => FastStream.scan a b 1 u ws
  | k+2,u,ws,c =>
    if !accepts (k+2) ws c then false else
    if k+2 ≤ lo then FastStream.scan a b (k+2) u ws else
    if kill a b ws then false else
    stepF u (k+1) (fun v => scan lo a b (k+1) true v (advance u true ws v c))
        (fun v => scan lo a b (k+1) false v (advance u false ws v c)) ws

theorem complete (lo a b k : Nat) {u : Bool} {ws : List Nat} {credits : List Credit}
    (nd : ws.Nodup) (h : live bopP uopP M60 k u ws.toFinset) (valid : Valid u ws credits) :
    scan lo a b k u ws credits = true := by
  induction k generalizing u ws credits with
  | zero => exact nopt_complete 0 u ws nd h
  | succ k ih =>
    cases k with
    | zero => exact nopt_complete 1 u ws nd h
    | succ k =>
      rw [scan,accepted valid h]
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      split
      · rw [← FastStream.same]
        exact reducedComplete a b _ u ws nd h
      · rw [noKill h]
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [stepF_eq]
        by_cases goal : ws = [M60]
        · simp [goal]
        · obtain ⟨c,mem,nd',run⟩ := step_kidsL nd h goal
          simp only [Bool.or_eq_true, List.any_eq_true]
          refine Or.inr ⟨c,mem,?_⟩
          obtain ⟨v,xs⟩ := c
          cases v <;> exact ih nd' run (advanced valid)

end Fast3039Hybrid


namespace Q34350Strong
open CreditStart CreditWords CounterCore
open OneNotParam.Table124760 OneNotParam.Projection124760
def bank := [pword 137170518016 505390248594782236,pword 18410715276958498816 1443972138842234960,pword 36028659580010496 1732766566610681952,pword 18446673705233808385 4620710844295151872,pword 35958428275309568 9385818902474527240,pword 18410715276690587648 16172487955033031552]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c0 : Machine := ⟨5,5,7,pool 5 5 [193,262,336,536,644],FastStream.checked (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c1 : Machine := ⟨4,4,5,pool 4 4 [67,140,162,88],FastStream.checked (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c2 : Machine := ⟨4,6,7,pool 4 6 [65,161,328,386,512,524],FastStream.checked (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c3 : Machine := ⟨3,3,4,pool 3 3 [20,17,32,38],FastStream.checked (by decide +kernel)⟩
def book : List Chart := [⟨packed 7 9 50895,[9,18,54,0,27],[324,326,332,327,331],c0⟩,⟨packed 7 9 25933,[18,54,0,27],[325,330,327,331],c1⟩,⟨packed 7 9 30805,[18,54,0,36],[328,330,329,331],c1⟩,⟨packed 7 9 47206,[18,54,9,45],[328,330,329,332],c1⟩,⟨packed 7 9 24237,[45,18,0,27],[324,328,326,329,327,331],c2⟩,⟨packed 7 9 4774,[18,9,45],[324,329,326],c3⟩]
def credits := entries book
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ready : EmitCredit.Valid true bank credits := by
  have h : PaidStep.valid M2 M60 1 bank.toFinset (entries book) := prepare (by decide +kernel)
  intro e he
  obtain ⟨a,b,c,d⟩ := h e he
  exact ⟨⟨a,b,c⟩,d⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem core (stop : ¬ live bopP uopP M60 9 true bank.toFinset) : ¬ build bopP uopP M60 9 true bank.toFinset :=
  noBuild (by decide +kernel) (by decide +kernel) stop
end Q34350Strong

namespace Q34350Tree
open OneNotParam.Table124760 LayerCredit
open EmitCredit ChainWide

def Good (k : Nat) (s : State) :=
  s.bank.Nodup → Valid s.flag s.bank s.credits → ¬ live bopP uopP M60 k s.flag s.bank.toFinset

structure Node (k : Nat) where
  s : State
  ok : Good k s

def cover (a b k : Nat) (s : State) (ns : List (Node (k+1)))
    (no : s.bank ≠ [M60])
    (ok : ∀ x ∈ children a b (k+1) s, x ∈ ns.map Node.s) : Node (k+2) :=
  ⟨s,by
    intro nd valid h
    obtain ⟨c,hc,cd,cv,run⟩ := next (a := a) (b := b) nd valid h no
    obtain ⟨x,_,eq⟩ := List.mem_map.mp (ok _ hc)
    exact (eq ▸ x.ok : Good (k+1) c) cd cv run⟩

def decode (a b : Nat) (ms : List Nat) (f : Bool) (w ds : List Nat) : State :=
  ⟨f,CreditWords.pool a b w,ms.zip ds⟩

end Q34350Tree

namespace Q34350LocalSplit
open Q34350Strong Q34350Tree LayerCredit
open EmitCredit OneNotParam.Table124760
open CreditWords SemanticStart
def cut (s : State) (v : View) (h : HybridTools.Good 8 s v) : Node 8 :=
  ⟨s,HybridTools.excluded v h⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def m0 : Model := ordinary (⟨4,4,6,pool 4 4 [74,100,136,141],FastStream.checked (by decide +kernel)⟩ : CounterCore.Machine) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def m1 : Model := ordinary (⟨4,7,7,pool 4 7 [261,578,1032,1124,1928],FastStream.checked (by decide +kernel)⟩ : CounterCore.Machine) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def m2 : Model := ordinary (⟨3,5,6,pool 3 5 [37,130,196,246],FastStream.checked (by decide +kernel)⟩ : CounterCore.Machine) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def m3 : Model := ordinary (⟨5,7,7,pool 5 7 [276,456,1309,2178,3600],FastStream.checked (by decide +kernel)⟩ : CounterCore.Machine) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def m4 : Model := ordinary (⟨7,9,8,pool 7 9 [780,4688,7200,23125,32810,57408],FastStream.checked (by decide +kernel)⟩ : CounterCore.Machine) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def m5 : Model := ordinary (⟨6,6,7,pool 6 6 [274,548,904,2605,3120],FastStream.checked (by decide +kernel)⟩ : CounterCore.Machine) (by decide +kernel)
def checked (s : State) (h : Fast3039Hybrid.scan 7 7 9 8 s.flag s.bank s.credits = false) : Node 8 :=
  ⟨s,by
    intro nd ok run
    have yes := Fast3039Hybrid.complete 7 7 9 8 nd run ok
    rw [h] at yes
    cases yes⟩
def masks := credits.map Prod.fst
def state := decode 7 9 masks
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def n0 : Node 8 := cut (state true [1800,5964,6192,16409,33314,57408] [7,5,6,6,7,4]) (⟨packed 7 9 26061,[18,0,54,27],[324,330,331,327],m0⟩ : View) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def n1 : Node 8 := checked (state true [1800,5188,5964,6192,16409,33314,57408] [7,5,6,6,7,4]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def n2 : Node 8 := checked (state true [1800,5188,7992,16409,33314,57408] [8,6,6,6,7,4]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def n3 : Node 8 := cut (state true [5188,6192,16409,18201,33314,57408] [7,5,6,6,7,5]) (⟨packed 7 9 59343,[18,9,54,27],[324,330,332,325,327,326,331],m1⟩ : View) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def n4 : Node 8 := checked (state true [1800,5188,6192,16409,34602,57408] [7,6,6,6,7,5]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def n5 : Node 8 := cut (state true [1800,5188,6192,16409,33314,59208] [7,5,6,6,7,5]) (⟨packed 7 9 26057,[0,54,27],[324,330,331,325,327],m2⟩ : View) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def n6 : Node 8 := cut (state true [5188,6192,16409,33314,57408,59208] [7,5,6,6,7,5]) (⟨packed 7 9 26060,[18,27,54],[324,325,327,330,331],m2⟩ : View) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def n7 : Node 8 := checked (state true [1800,5188,6192,16409,33314,57408,59208] [7,5,6,6,7,5]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def n8 : Node 8 := cut (state true [1800,5188,6192,21597,33314,57408] [7,5,5,6,7,5]) (⟨packed 7 9 59343,[0,9,18,27,54],[324,325,326,327,330,331,332],m3⟩ : View) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def n9 : Node 8 := cut (state true [1800,6192,16409,21597,33314,57408] [7,5,5,6,7,5]) (⟨packed 7 9 59343,[18,9,0,54,27],[324,330,332,331,325,327,326],m3⟩ : View) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def n10 : Node 8 := checked (state true [1800,5188,6192,16409,21597,33314,57408] [7,5,5,6,7,5]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def n11 : Node 8 := cut (state true [1800,5188,6192,16409,38502,57408] [7,6,6,5,7,4]) (⟨packed 7 9 65535,[9,0,45,36,18,27,54],[324,328,329,325,326,327,330,332,331],m4⟩ : View) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def n12 : Node 8 := cut (state true [1800,6192,16409,33314,38502,57408] [7,6,6,5,7,4]) (⟨packed 7 9 63735,[18,0,9,54,36,45],[324,330,331,332,328,329],m5⟩ : View) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def n13 : Node 8 := checked (state true [1800,5188,6192,16409,33314,38502,57408] [7,6,6,5,7,4]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def n14 : Node 8 := cut (state true [1800,5188,6192,16409,33314,62532] [7,5,5,5,7,5]) (⟨packed 7 9 59343,[0,9,27,54],[324,325,326,330,331,332,327],m1⟩ : View) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def n15 : Node 8 := checked (state true [1800,5188,6192,16409,33314,57408,62532] [7,5,5,5,7,5]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def n16 : Node 8 := checked (state true [1800,5188,16409,22585,33314,57408] [8,6,5,6,7,5]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def n17 : Node 8 := checked (state true [1800,5188,16409,33314,39474,57408] [8,6,6,5,7,4]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def n18 : Node 8 := cut (state true [1800,5188,16409,33314,57408,63600] [8,6,5,5,7,5]) (⟨packed 7 9 30932,[18,36,54],[324,328,329,330,331],m2⟩ : View) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def n19 : Node 8 := checked (state true [1800,5188,6192,16409,49723,57408] [7,6,6,6,7,5]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def n20 : Node 8 := checked (state true [1800,5188,6192,33314,49723,57408] [7,6,6,6,7,5]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def n21 : Node 8 := checked (state true [1800,5188,6192,16409,33314,49723,57408] [7,6,6,6,7,5]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def n22 : Node 8 := cut (state true [1800,5188,6192,33314,57408,57433] [7,5,5,6,8,5]) (⟨packed 7 9 26061,[0,18,27,54],[324,325,327,331],m0⟩ : View) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def n23 : Node 8 := checked (state true [1800,5188,6192,16409,33314,57408,57433] [7,5,5,6,8,5]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def n24 : Node 8 := cut (state true [1800,5188,6192,16409,57408,57954] [7,6,6,5,7,5]) (⟨packed 7 9 47334,[9,18,45,54],[324,328,329,332],m0⟩ : View) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def n25 : Node 8 := checked (state true [1800,5188,6192,16409,33314,57408,57954] [7,6,6,5,7,5]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def result : Node 9 := cover 7 9 7 (⟨true,bank,credits⟩) [n0,n1,n2,n3,n4,n5,n6,n7,n8,n9,n10,n11,n12,n13,n14,n15,n16,n17,n18,n19,n20,n21,n22,n23,n24,n25]
  (by decide +kernel) (by decide +kernel)
theorem closed : ¬ build bopP uopP M60 9 true bank.toFinset := by
  apply core
  exact result.ok (by decide +kernel) ready
end Q34350LocalSplit

namespace Better3066
open CreditWords SemanticStart OneNotParam.Table124760
open OneNotParam.Projection124760

def bank := pool 14 16 [7864321,25165838,33554672,54797312,77664320,201328384,269517348,671219849,805320704]
def book : List View := [
  ⟨packed 14 16 260523482,[64,16,128,96,112,48,160],[324,326,333,336,327,337,328,335,334],(⟨9,Q34350Strong.bank,Q34350LocalSplit.closed⟩ : Model)⟩,
  ⟨packed 14 16 1015274254,[16,128,176,48,32,144,192],[324,327,337,339,325,338,326,333,336],(⟨9,Q34350Strong.bank,Q34350LocalSplit.closed⟩ : Model)⟩,
  ⟨packed 14 16 394657654,[16,32,64,80,96,128,144,160,176,192,208],[324,325,326,328,333,334,335,336,338],Solve898864.model⟩,
  ⟨packed 14 16 575563921,[64,176,112,0,208],[324,329,327,339,328,335,332],ordinary Q3_4_2154_2_3_7.m (by decide +kernel)⟩,
  ⟨packed 14 16 548100107,[16,176,48,0,192],[324,329,327,339,326,333,331],ordinary Q3_4_2154_2_3_7.m (by decide +kernel)⟩,
  ⟨packed 14 16 973533104,[128,64,176,112,144,80,160,208],[324,327,337,339,325,338,328,335],ordinary Q4_4_42574_3_3_8.m (by decide +kernel)⟩,
  ⟨packed 14 16 1010555649,[128,176,144,192,0],[324,329,325,338,330,326,336,331,327,337,339],ordinary Q4_4_33830_3_3_8.m (by decide +kernel)⟩,
  ⟨packed 14 16 554067978,[16,176,48,208],[324,327,339,328,334],ordinary Q3_3_278_2_2_5.m (by decide +kernel)⟩]
def fund := credits book
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem validity : EmitCredit.Valid true bank fund := ready (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem close (h : ¬ live bopP uopP M60 13 true bank.toFinset) : RootGlue.obligation 3066 :=
  CreditStart.original (m := 68719218687) (cap := 13) (ys := [33,2,20,32,0,18,24,30,1,19,7,5,29,11]) (ns := [4,22,28,34,10,3,21,27,9,26,8,6,25,31,23,35]) (xs := bank)
    (by decide +kernel) (CreditStart.noBuild (by decide +kernel) (by decide +kernel) h)
end Better3066

namespace GateFirstIndex3066
open SparseIndex LayerCredit
def d := SparseCode.table 60 [62778816517898255,89583879236616446,107598292814205006,143918445420164160,227508541046916865,243196319273391937,252203761210562383,278952423488497408,296710399577634625,323732008105706030,377850028459397732,432184594624001636,512884556283545380,539981000310626149,576300057704048421,804108254283169935,900172385620080654,1080881228842959535,1093500303442460417,1116910283617025857,1139709499057651697,1152727786540777217]
def v13 (_ : Nat) : State := ⟨true,Better3066.bank,Better3066.fund⟩
def v12 (i : Nat) : State := nextState 14 16 8 6 9 d v13
  ((SparseCode.table 60 [477939021788413985,1148708313226682224,589968819785507457,1146554228364345320,84934787128599565,1132867236506417148,616412136779521099,1007413080611257850,8373965] >>> (24*(i % 32))) % (1 <<< 24))
def v11 (i : Nat) : State := nextState 14 16 8 6 9 d v12
  (((if i < 32 then SparseCode.table 60 [873103225110987787,937868065732808521,847517891070650984,67760475089533984,332191000688688918,741697550316754927,554720087904753641,759086042166298102,1063751300435730799,1045973151004387419,1001351374259379751,502785575863650185,648242043779785954,179455807114760792,620904265438410902,20957767] else (if i < 64 then SparseCode.table 60 [310174539318274701,801597034402410931,236394059881486528,68094770631634594,679092274132743958,201856858165165927,72842367871896827,675806848474387962,1077658490085959031,1052236106672204119,1109876496175470167,431195967841716117,845084897624775077,486033785926000745,720121854106108506,66439495] else SparseCode.table 60 [941208503402275853,958912155686381202,240236119392222316,925067104425574163,776218894618449840,1055943330349432771,879149428690840507,858630327825252190,1093026944281538743,994833344711986359,180248557391])) >>> (29*(i % 32))) % (1 <<< 29))
def v10 (i : Nat) : State := nextState 14 16 8 6 9 d v11
  (((if i < 64 then (if i < 32 then SparseCode.table 60 [51671851749811853,351150590639512116,826727639114932464,569746727755532738,777231053639035658,1045497147267494963,974581301382525159,550813608258520117,605323412575687358,79429746944140125,461855335008808373,352296643229851107,472978835279624061,454295361487076950,668627730886015679,366989810486186502,679379546] else SparseCode.table 60 [774423584259739163,791271369799520828,827965693507504370,569746746075841354,993685383719570220,531875958427890875,714165185160205037,383270357122108463,245054116568315615,116655669711788510,462120313555226484,695555368739026903,476673013559361421,753700666084130132,713778783985301721,573624232676153958,1067411866]) else (if i < 96 then SparseCode.table 60 [89765974558821979,638197344675771133,242515338149416148,970061356892730196,1000756420115877202,1112840643757684051,1052393946432779611,198698378804516286,42412970577714414,368941067378979322,169733757779439282,697018842338606477,1059856360749430669,1069867811644079479,835396727261067220,1088728937841748397,2063500642] else SparseCode.table 60 [1096580771059011249,648115250876189381,863078747399316920,556147217927906148,1141212577039961493,1106085794608264790,681605704887097741,673767393153804031,517302348676833503,772173784691941366,400063855777710010,2817962])) >>> (31*(i % 32))) % (1 <<< 31))
def v9 (i : Nat) : State := nextState 14 16 8 6 9 d v10
  (((if i < 32 then SparseCode.table 60 [296067035861337293,1040214528559495532,138774284095737042,501546249366287312,957656624224324928,954963806281479435,974583069997323335,493611567270810037,749471345041819871,684178795043572573,466988962837530617,697172750344200144,483252603852349301,1068266716555296134,830557119994362623,1088443064833271391,2027910554] else SparseCode.table 60 [656355110105894079,31347056526047598,251469776950054107,1145557216710603632,1127920686259395522,817855858666030875,970084227037846765,420587232038187959,55038]) >>> (31*(i % 32))) % (1 <<< 31))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b9_0 : range 9 v9 0 10 := base (a := 14) (b := 16) (len := 10) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b9_10 : range 9 v9 10 19 := base (a := 14) (b := 16) (len := 9) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b9_19 : range 9 v9 19 48 := base (a := 14) (b := 16) (len := 29) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h9 : range 9 v9 0 48 := (join b9_0 (join b9_10 b9_19))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b10_0 : range 10 v10 0 4 := GateFirst.move 14 16 (len := 4) h9 (sequence [] 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b10_4 : range 10 v10 4 8 := GateFirst.move 14 16 (len := 4) h9 (sequence [1] 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b10_8 : range 10 v10 8 12 := GateFirst.move 14 16 (len := 4) h9 (sequence [1] 1) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b10_12 : range 10 v10 12 16 := GateFirst.move 14 16 (len := 4) h9 (sequence [1] 2) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b10_16 : range 10 v10 16 20 := GateFirst.move 14 16 (len := 4) h9 (sequence [0] 3) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b10_20 : range 10 v10 20 24 := GateFirst.move 14 16 (len := 4) h9 (sequence [2,1] 3) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b10_24 : range 10 v10 24 28 := GateFirst.move 14 16 (len := 4) h9 (sequence [6,4] 4) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b10_28 : range 10 v10 28 32 := GateFirst.move 14 16 (len := 4) h9 (sequence [1] 4) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b10_32 : range 10 v10 32 36 := GateFirst.move 14 16 (len := 4) h9 (sequence [9,10,5,18,10,1] 5) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b10_36 : range 10 v10 36 40 := GateFirst.move 14 16 (len := 4) h9 (sequence [3,16,20,26,28] 14) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b10_40 : range 10 v10 40 44 := GateFirst.move 14 16 (len := 4) h9 (sequence [3,32,34,28,34] 16) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b10_44 : range 10 v10 44 48 := GateFirst.move 14 16 (len := 4) h9 (sequence [3,8,32] 18) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b10_48 : range 10 v10 48 52 := GateFirst.move 14 16 (len := 4) h9 (sequence [3,10,3] 20) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b10_52 : range 10 v10 52 56 := GateFirst.move 14 16 (len := 4) h9 (sequence [12,42,5,14,48,52,16,44,50,52,1] 24) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b10_56 : range 10 v10 56 60 := GateFirst.move 14 16 (len := 4) h9 (sequence [18,1,56,20,44,56,1] 28) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b10_60 : range 10 v10 60 64 := GateFirst.move 14 16 (len := 4) h9 (sequence [22,3,24,60,26,28,44,34,56] 30) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b10_64 : range 10 v10 64 68 := GateFirst.move 14 16 (len := 4) h9 (sequence [36,1,54,38,40,64,58,54] 32) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b10_68 : range 10 v10 68 72 := GateFirst.move 14 16 (len := 4) h9 (sequence [] 33) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b10_72 : range 10 v10 72 76 := GateFirst.move 14 16 (len := 4) h9 (sequence [] 33) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b10_76 : range 10 v10 76 80 := GateFirst.move 14 16 (len := 4) h9 (sequence [] 33) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b10_80 : range 10 v10 80 84 := GateFirst.move 14 16 (len := 4) h9 (sequence [1] 33) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b10_84 : range 10 v10 84 88 := GateFirst.move 14 16 (len := 4) h9 (sequence [1] 34) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b10_88 : range 10 v10 88 92 := GateFirst.move 14 16 (len := 4) h9 (sequence [1,66,70] 35) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b10_92 : range 10 v10 92 96 := GateFirst.move 14 16 (len := 4) h9 (sequence [68,0,8] 36) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b10_96 : range 10 v10 96 100 := GateFirst.move 14 16 (len := 4) h9 (sequence [3,66,1,72,74,66,5] 36) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b10_100 : range 10 v10 100 104 := GateFirst.move 14 16 (len := 4) h9 (sequence [4,36,68,80,82,5,70,3] 42) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b10_104 : range 10 v10 104 108 := GateFirst.move 14 16 (len := 4) h9 (sequence [72,86,74,88,76,90,86,88,70,1] 47) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b10_108 : range 10 v10 108 112 := GateFirst.move 14 16 (len := 4) h9 (sequence [92,78,94,6] 48) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b10_112 : range 10 v10 112 116 := GateFirst.move 14 16 (len := 4) h9 (sequence [80,82] 48) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b10_116 : range 10 v10 116 118 := GateFirst.move 14 16 (len := 2) h9 (sequence [84] 48) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h10 : range 10 v10 0 118 := (join (join (join (join b10_0 (join b10_4 b10_8)) (join (join b10_12 b10_16) (join b10_20 b10_24))) (join (join (join b10_28 b10_32) (join b10_36 b10_40)) (join (join b10_44 b10_48) (join b10_52 b10_56)))) (join (join (join b10_60 (join b10_64 b10_68)) (join (join b10_72 b10_76) (join b10_80 b10_84))) (join (join (join b10_88 b10_92) (join b10_96 b10_100)) (join (join b10_104 b10_108) (join b10_112 b10_116)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b11_0 : range 11 v11 0 4 := GateFirst.move 14 16 (len := 4) h10 (sequence [7] 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b11_4 : range 11 v11 4 8 := GateFirst.move 14 16 (len := 4) h10 (sequence [0,2,4,11,8,3] 4) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b11_8 : range 11 v11 8 12 := GateFirst.move 14 16 (len := 4) h10 (sequence [5,10,20,1,12,30,1,14,22] 12) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b11_12 : range 11 v11 12 16 := GateFirst.move 14 16 (len := 4) h10 (sequence [24,3,16,7,18,1] 17) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b11_16 : range 11 v11 16 20 := GateFirst.move 14 16 (len := 4) h10 (sequence [38,1,46,48,1,26,34,28,36,1,42,1] 24) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b11_20 : range 11 v11 20 24 := GateFirst.move 14 16 (len := 4) h10 (sequence [19,56,7,72,5] 28) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b11_24 : range 11 v11 24 28 := GateFirst.move 14 16 (len := 4) h10 (sequence [58,76,1,60,90,1,62,78,80,5] 45) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b11_28 : range 11 v11 28 32 := GateFirst.move 14 16 (len := 4) h10 (sequence [64,11,66,1,102,5,68,3,70,82,72,112,102,3] 50) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b11_32 : range 11 v11 32 36 := GateFirst.move 14 16 (len := 4) h10 (sequence [84,94,100,114,126,74,86,96,108,116,124,126,88,98,1,110,118,3,16] 64) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b11_36 : range 11 v11 36 40 := GateFirst.move 14 16 (len := 4) h10 (sequence [3,38,134] 67) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b11_40 : range 11 v11 40 44 := GateFirst.move 14 16 (len := 4) h10 (sequence [15,42,146,1] 69) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b11_44 : range 11 v11 44 48 := GateFirst.move 14 16 (len := 4) h10 (sequence [138,142,1,140,144,148,1,0,7] 78) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b11_48 : range 11 v11 48 52 := GateFirst.move 14 16 (len := 4) h10 (sequence [158,2,3,138,1,160,4,162,168] 84) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b11_52 : range 11 v11 52 56 := GateFirst.move 14 16 (len := 4) h10 (sequence [170,142,1,164,134,5,166,1] 87) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b11_56 : range 11 v11 56 60 := GateFirst.move 14 16 (len := 4) h10 (sequence [176,182,172,174,1,180,1,8,56,158,10,58,0] 92) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b11_60 : range 11 v11 60 64 := GateFirst.move 14 16 (len := 4) h10 (sequence [12,60,160,1,14,62,162,1,16,1,164,1,18,166] 94) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b11_64 : range 11 v11 64 68 := GateFirst.move 14 16 (len := 4) h10 (sequence [20,76,2,22,78,168,1,24,80,170,26,86,138] 98) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b11_68 : range 11 v11 68 72 := GateFirst.move 14 16 (len := 4) h10 (sequence [28,88,172,3,30,90,4,6,32,92,188,190,196] 99) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b11_72 : range 11 v11 72 76 := GateFirst.move 14 16 (len := 4) h10 (sequence [34,96,142,36,98,174,1,192,7,178,1,38,204,134] 101) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b11_76 : range 11 v11 76 80 := GateFirst.move 14 16 (len := 4) h10 (sequence [206,176,3,136,208,210,178,1,194,214,116,118,42,180,1] 107) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b11_80 : range 11 v11 80 84 := GateFirst.move 14 16 (len := 4) h10 (sequence [46,182,1,48,50,216,222,198,202,3,220,1,54,1] 111) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b11_84 : range 11 v11 84 86 := GateFirst.move 14 16 (len := 2) h10 (sequence [52,128,152,184,224,226,1,200,130,154,186,228,54,1] 116) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h11 : range 11 v11 0 86 := (join (join (join (join b11_0 b11_4) (join b11_8 (join b11_12 b11_16))) (join (join b11_20 (join b11_24 b11_28)) (join b11_32 (join b11_36 b11_40)))) (join (join (join b11_44 b11_48) (join b11_52 (join b11_56 b11_60))) (join (join b11_64 (join b11_68 b11_72)) (join b11_76 (join b11_80 b11_84)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b12_0 : range 12 v12 0 4 := GateFirst.move 14 16 (len := 4) h11 (sequence [73,26,5] 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b12_4 : range 12 v12 4 8 := GateFirst.move 14 16 (len := 4) h11 (sequence [3,28,15,8,11,78,1,88,1,0,10,40,92,7,12,70,94,3] 40) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b12_8 : range 12 v12 8 12 := GateFirst.move 14 16 (len := 4) h11 (sequence [2,14,44,96,116,3,16,46,80,98,5,18,48,8,118,128,1,4,20,50,100,120,138,1] 64) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b12_12 : range 12 v12 12 16 := GateFirst.move 14 16 (len := 4) h11 (sequence [6,22,52,102,1,122,130,24,54,82,104,132,3,72,26,1,106,124,5,58,28,108,3] 71) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b12_16 : range 12 v12 16 20 := GateFirst.move 14 16 (len := 4) h11 (sequence [30,74,110,126,1,32,76,78,150,1,34,112,152,160,162,1,36,66,88,134,144,156] 80) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b12_20 : range 12 v12 20 21 := GateFirst.move 14 16 (len := 1) h11 (sequence [38,68,86,114,1,136,146,1,158,1] 83) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h12 : range 12 v12 0 21 := (join (join b12_0 (join b12_4 b12_8)) (join b12_12 (join b12_16 b12_20)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b13_0 : range 13 v13 0 1 := GateFirst.move 14 16 (len := 1) h12 (sequence [41] 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h13 : range 13 v13 0 1 := b13_0
theorem closed : RootGlue.obligation 3066 := Better3066.close (fun run => h13 0 (by decide) (by decide) (by decide +kernel) Better3066.validity run)
end GateFirstIndex3066

namespace PaidGuard

open OneNotParam.Projection124760 OneNotParam.Table124760
open RawBounds PaidStep

inductive Witness where
  | identical (p q : Nat)
  | monotone (p q : Nat)
  | alternating (p q r s : Nat)
  deriving Inhabited

def differs (m T p q : Nat) : Prop :=
  m.testBit p = true ∧ m.testBit q = true ∧ T.testBit p = true ∧ T.testBit q = false

instance (m T p q : Nat) : Decidable (differs m T p q) := by unfold differs; infer_instance

instance (p q w : Nat) : Decidable (inc p q w) := by unfold inc; infer_instance

def confirms (m T cap quota : Nat) (S : Finset Nat) : Witness → Prop
  | .identical p q => differs m T p q ∧ ∀ w ∈ S, w.testBit p = w.testBit q
  | .monotone p q => differs m T p q ∧ (quota = 0 ∨ cap < S.card) ∧ ∀ w ∈ S, inc p q w
  | .alternating p q r s => differs m T p q ∧ differs m T r s ∧
      ∀ w ∈ S, inc p q w ∧ inc q r w ∧ inc r s w

instance (m T cap quota : Nat) (S : Finset Nat) (f : Witness) : Decidable (confirms m T cap quota S f) := by
  cases f <;> unfold confirms <;> infer_instance

theorem invalid {m T k t cap quota : Nat} {S : Finset Nat} (f : Witness)
    (cf : confirms m T cap quota S f) (hk : k ≤ cap) (ht : t ≤ quota) (hu : quota ≤ 1)
    (live : Min Z0 m T k t S) : False := by
  cases f with
  | identical p q =>
    obtain ⟨⟨mp,mq,hp,hq⟩,all⟩ := cf
    have eq := live.1.sol.agrees p q (mp.trans mq.symm) all
    rw [hp,hq] at eq
    cases eq
  | monotone p q =>
    obtain ⟨⟨_,_,hp,hq⟩,limit,all⟩ := cf
    have hc := cardBound live
    have zero : t=0 := by omega
    have bad := monoSol live.1.sol zero all hp
    rw [hq] at bad
    cases bad
  | alternating p q r s =>
    obtain ⟨⟨mp,mq,hp,hq⟩,⟨mr,ms,hr,hs⟩,all⟩ := cf
    exact chainSol mp mq mr ms hp hq hr hs live.1.sol (ht.trans hu) all





end PaidGuard

namespace K3_3_401_2_2_6
open CounterCore ChainWide

def bank : List Nat := [word 2031616 676500,word 1984 811800,word 2095104 1082400,word 65472 2029501]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : goodBank 4 5 6 bank = true := StrictSearch.tested (by decide +kernel)
def machine : Machine := ⟨4,5,6,bank,checked⟩
end K3_3_401_2_2_6

namespace K3_4_1070_2_3_7
open CounterCore ChainWide

def bank : List Nat := [word 68182638336 2164392968,word 532676608 7575375388,word 68186799873 17315143744,word 4161536 38959073424,word 68182605824 60603003104]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : goodBank 5 7 7 bank = true := Q3_4_1070_2_3_7.checked
def machine : Machine := ⟨5,7,7,bank,checked⟩
end K3_4_1070_2_3_7

namespace K3_4_2154_2_3_7
open CounterCore ChainWide

def bank : List Nat := [word 68182638336 4328785936,word 536838144 6493178904,word 68715314945 17315143744,word 532676608 35712483972,word 68182605824 60603003104]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : goodBank 5 7 7 bank = true := Q3_4_2154_2_3_7.checked
def machine : Machine := ⟨5,7,7,bank,checked⟩
end K3_4_2154_2_3_7

namespace K3_4_2929_2_3_7
open CounterCore ChainWide

def bank : List Nat := [word 2097088 17734058512,word 66571993088 26601087768,word 68717379584 35468117024,word 2031616 39901631652,word 2080438272 66502719421]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : goodBank 7 5 7 bank = true := StrictSearch.tested (by decide +kernel)
def machine : Machine := ⟨7,5,7,bank,checked⟩
end K3_4_2929_2_3_7

namespace K4_4_25640_3_3_8
open CounterCore ChainWide

def bank : List Nat := [word 72022426837319680 704031207014440,word 8384512 1971287379640432,word 35167200604160 4576202845593860,word 17171480576 15770299037123456,word 72057594037923841 46184447180147264,word 72057576858058752 54069596698708992]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : goodBank 5 11 8 bank = true := StrictSearch.tested (by decide +kernel)
def machine : Machine := ⟨5,11,8,bank,checked⟩
end K4_4_25640_3_3_8

namespace K4_4_42567_3_3_8
open CounterCore ChainWide

def bank : List Nat := [word 143554428555886080 578721382704613384,word 8556380160 2025524839466146844,word 562941363486720 6944656592455360608,word 560759519969280 (65793 * 2^48 + 1103823438080),word (131070 * 2^48 + 0) (98689 * 2^48 + 142393223512448),word (130560 * 2^48 + 0) (109997 * 2^48 + 190961454788013)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : goodBank 8 8 8 bank = true := StrictSearch.tested (by decide +kernel)
def machine : Machine := ⟨8,8,8,bank,checked⟩
end K4_4_42567_3_3_8

namespace K4_4_58920_3_3_8
open CounterCore ChainWide

def bank : List Nat := [word 70231573658624 72198606942111748,word 35958565445304320 721986069421117480,word 523264 2021560994379128944,word 36028797018962945 5775888555368939840,word 137438429184 6931066266442727808,word (65535 * 2^48 + 281337537757184) 9241421688590303744]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : goodBank 7 9 8 bank = true := StrictSearch.tested (by decide +kernel)
def machine : Machine := ⟨7,9,8,bank,checked⟩
end K4_4_58920_3_3_8

namespace K5_4_960352_4_3_9
open CounterCore ChainWide
def bank : List Nat := [word (9007190673186823 * 2^48 + 279278100936705) (17609382707216 * 2^48 + 4402345676804),word (9007199254740991 * 2^48 + 281474974613505) (422625184973184 * 2^48 + 105656296243296),word 2251799811588096 (563500246630912 * 2^48 + 140875061657728),word (8998403170099200 * 2^48 + 0) (915687900775232 * 2^48 + 228921975193808),word (8787503087623 * 2^48 + 279275955550208) (2289219751938082 * 2^48 + 9354984563208),word (8388600 * 2^48 + 0) (3381001479785475 * 2^48 + 825439814400),word (9007199246352384 * 2^48 + 0) (4508001973047300 * 2^48 + 1100586419200)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : goodBank 10 10 9 bank = true := StrictSearch.tested (by decide +kernel)
def machine : Machine := ⟨10,10,9,bank,checked⟩
end K5_4_960352_4_3_9

namespace Counters3071
open CounterCore RootGlue
open OneNotParam.Projection124760

def wide : List Nat := [63,4032,258048,16515072,1056964608,67645734912,69810262081,139620524162,279241048324,558482096648,2233928386592]
def stretch (x : Nat) : Nat :=
  if x = 1090785345 then 69810262081 else if x = 2181570690 then 139620524162 else if x = 4363141380 then 279241048324 else if x = 8726282760 then 558482096648 else if x = 34905131040 then 2233928386592 else x

def fallback : Chart := ⟨3505562320896,[37,41,18,19,24,29],[40,36,22,23,28,25],K3_4_2668_2_3_7.machine⟩
def charts : List Chart := [
  fallback,
  ⟨3779585641975,[2,20,36,0,18,5,11,1,19,7],[40,4,22,10,38,8,6,41,23,37],K5_4_960352_4_3_9.machine⟩,
  ⟨1605629902871,[37,24,30,32,0,2,1],[40,36,38,28,26,25,34,31,4],K4_4_58920_3_3_8.machine⟩,
  ⟨3505548954816,[37,36,11,7,29,24],[40,41,10,6,28,25],K3_4_2668_2_3_7.machine⟩,
  ⟨3643021462901,[38,11,29,24,5,0,2],[40,41,36,10,6,8,28,26,4],K4_4_58920_3_3_8.machine⟩,
  ⟨3643021462848,[36,38,11,29,24],[40,41,10,6,8,28,26],K3_4_1580_2_3_7.machine⟩,
  ⟨1605629902848,[38,37,24,30,32],[40,36,28,26,25,34,31],K3_4_1580_2_3_7.machine⟩,
  ⟨3505548954816,[37,36,11,7,29,24],[40,41,10,6,28,25],K3_4_2668_2_3_7.machine⟩,
  ⟨1855878858459,[39,7,24,1,0],[40,37,36,10,6,9,28,25,27,4,3],K4_4_25640_3_3_8.machine⟩,
  ⟨1855425873627,[36,39,7,1,0],[40,37,10,6,9,4,3],K3_4_1580_2_3_7.machine⟩,
  ⟨1884416901147,[37,39,0,1,30,33],[40,36,4,3,34,31],K3_4_2668_2_3_7.machine⟩,
  ⟨3505548954816,[37,36,11,7,29,24],[40,41,10,6,28,25],K3_4_2668_2_3_7.machine⟩,
  ⟨1993351364637,[38,39,24,0,2],[40,36,28,26,27,4,3],K3_4_1580_2_3_7.machine⟩,
  ⟨1855425873627,[36,39,7,1,0],[40,37,10,6,9,4,3],K3_4_1580_2_3_7.machine⟩,
  ⟨1884416901147,[37,39,0,1,30,33],[40,36,4,3,34,31],K3_4_2668_2_3_7.machine⟩,
  ⟨3505548954816,[37,36,11,7,29,24],[40,41,10,6,28,25],K3_4_2668_2_3_7.machine⟩,
  ⟨1305670059219,[40,0,1,7],[4,10,36,6,37],K3_3_401_2_2_6.machine⟩,
  ⟨1511828489622,[40,2,1,7],[4,10,38,8,37],K3_3_401_2_2_6.machine⟩,
  ⟨1443461333013,[40,2,0,24],[4,28,38,26,36],K3_3_401_2_2_6.machine⟩,
  ⟨1954210119708,[40,33,32,2],[34,4,39,3,38],K3_3_401_2_2_6.machine⟩,
  ⟨1305670059219,[40,0,1,7],[4,10,36,6,37],K3_3_401_2_2_6.machine⟩,
  ⟨3435986944050,[40,5,1,19],[4,22,41,23,37],K3_3_401_2_2_6.machine⟩,
  ⟨1744830464025,[40,33,30,0],[34,4,39,3,36],K3_3_401_2_2_6.machine⟩,
  ⟨3367254363249,[40,36,11,5,0],[41,10,6,4],K3_3_405_2_2_6.machine⟩,
  ⟨1305670059219,[40,0,1,7],[4,10,36,6,37],K3_3_401_2_2_6.machine⟩,
  ⟨1511828489622,[40,2,1,7],[4,10,38,8,37],K3_3_401_2_2_6.machine⟩,
  ⟨1443461333013,[40,2,0,24],[4,28,38,26,36],K3_3_401_2_2_6.machine⟩,
  ⟨3573412793652,[40,2,5,11],[4,10,38,8,41],K3_3_401_2_2_6.machine⟩,
  ⟨1305670059219,[40,0,1,7],[4,10,36,6,37],K3_3_401_2_2_6.machine⟩,
  ⟨3435986944050,[40,5,1,19],[4,22,41,23,37],K3_3_401_2_2_6.machine⟩,
  ⟨3367254363249,[40,0,5,11],[4,10,36,6,41],K3_3_401_2_2_6.machine⟩,
  ⟨3367254363249,[40,36,11,5,0],[41,10,6,4],K3_3_405_2_2_6.machine⟩,
  ⟨3559467515955,[41,30,18,19,0,1,5],[40,36,37,34,31,35,22,23,4],K4_4_58920_3_3_8.machine⟩,
  ⟨3504706686144,[41,36,7,11,19,18],[40,37,10,6,22,23],K3_4_2668_2_3_7.machine⟩,
  ⟨3505562320896,[37,41,18,19,24,29],[40,36,22,23,28,25],K3_4_2668_2_3_7.machine⟩,
  ⟨3768847958016,[37,41,32,20,19],[40,38,34,31,35,22,23],K3_4_1580_2_3_7.machine⟩,
  ⟨3643035353088,[38,41,18,20,24,29],[40,36,22,23,28,26],K3_4_2668_2_3_7.machine⟩,
  ⟨3504706686144,[41,36,7,11,19,18],[40,37,10,6,22,23],K3_4_2668_2_3_7.machine⟩,
  ⟨3505562320896,[37,41,18,19,24,29],[40,36,22,23,28,25],K3_4_2668_2_3_7.machine⟩,
  ⟨1884416902848,[36,37,30,33,7],[40,39,34,31,10,6,9],K3_4_2154_2_3_7.machine⟩,
  ⟨3978213457977,[41,39,0,5,30,33],[40,36,4,3,34,35],K3_4_2668_2_3_7.machine⟩,
  ⟨3504706686144,[41,36,7,11,19,18],[40,37,10,6,22,23],K3_4_2668_2_3_7.machine⟩,
  ⟨1884416901147,[37,39,0,1,30,33],[40,36,4,3,34,31],K3_4_2668_2_3_7.machine⟩,
  ⟨2093796556830,[37,39,2,1,32,33],[40,38,4,3,34,31],K3_4_2668_2_3_7.machine⟩,
  ⟨3643035353088,[38,41,18,20,24,29],[40,36,22,23,28,26],K3_4_2668_2_3_7.machine⟩,
  ⟨3504706686144,[41,36,7,11,19,18],[40,37,10,6,22,23],K3_4_2668_2_3_7.machine⟩,
  ⟨1884416901147,[37,39,0,1,30,33],[40,36,4,3,34,31],K3_4_2668_2_3_7.machine⟩,
  ⟨1580933842368,[37,36,38,7,24],[40,10,6,8,28,25,26],K3_4_1070_2_3_7.machine⟩,
  ⟨1305670059219,[40,0,1,7],[4,10,36,6,37],K3_3_401_2_2_6.machine⟩,
  ⟨1511828489622,[40,2,1,7],[4,10,38,8,37],K3_3_401_2_2_6.machine⟩,
  ⟨1443461333013,[40,2,0,24],[4,28,38,26,36],K3_3_401_2_2_6.machine⟩,
  ⟨1954210119708,[40,33,32,2],[34,4,39,3,38],K3_3_401_2_2_6.machine⟩,
  ⟨1305670059219,[40,0,1,7],[4,10,36,6,37],K3_3_401_2_2_6.machine⟩,
  ⟨1305670059219,[40,36,7,1,0],[37,10,6,4],K3_3_405_2_2_6.machine⟩,
  ⟨1744830464025,[40,33,30,0],[34,4,39,3,36],K3_3_401_2_2_6.machine⟩,
  ⟨1884416902875,[40,36,37,7,0,1,30,33],[39,10,6,9,4,3,34,31],K4_4_42567_3_3_8.machine⟩,
  ⟨1305670059219,[40,0,1,7],[4,10,36,6,37],K3_3_401_2_2_6.machine⟩,
  ⟨1511828489622,[40,2,1,7],[4,10,38,8,37],K3_3_401_2_2_6.machine⟩,
  ⟨1443461333013,[40,2,0,24],[4,28,38,26,36],K3_3_401_2_2_6.machine⟩,
  ⟨1535450808342,[40,37,32,2,1],[38,34,31,4],K3_3_405_2_2_6.machine⟩,
  ⟨1305670059219,[40,0,1,7],[4,10,36,6,37],K3_3_401_2_2_6.machine⟩,
  ⟨1305670059219,[40,36,7,1,0],[37,10,6,4],K3_3_405_2_2_6.machine⟩,
  ⟨1305988825107,[40,37,24,0,1],[36,28,25,4],K3_3_405_2_2_6.machine⟩,
  ⟨1305988826323,[40,36,0,24,37,1,7],[4,28,10,6,25],K3_4_2929_2_3_7.machine⟩]

def exceptions : List Nat := [0]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fits (b : Fin 64) : b.val ∉ exceptions →
    Fits 4398046511103 (target36 + 68719476736*b.val) wide.toFinset (charts.getD b.val fallback) := by
  fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem close (other : ∀ b : Fin 64, b.val ∈ exceptions → Case 4398046511103 (target36 + 68719476736*b.val) wide.toFinset) : obligation 3071 := by
  apply extendCases 3071 64 4398046511103 wide.toFinset stretch
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)
  intro b
  by_cases e : b.val ∈ exceptions
  · exact other b e
  · intro k hk t ht h
    exact chartRulesOut (fits b e) hk ht h

end Counters3071

namespace TriCore

open OneNotParam.Projection124760 OneNotParam.Table124760
open CounterCore ChainWide PaidGuard PaidStep

theorem boundedXor {m w : Nat} (h : w &&& m = w) : (w ^^^ m) &&& m = w ^^^ m := by
  apply Nat.eq_of_testBit_eq
  intro i
  have hi := congrArg (fun a : Nat => a.testBit i) h
  simp only [Nat.testBit_and, Nat.testBit_xor] at hi ⊢
  cases a : w.testBit i <;> cases b : m.testBit i <;> simp_all

theorem boundedOp {m x y : Nat} (hx : x &&& m = x) (hy : y &&& m = y) (d : Bool) :
    op d x y &&& m = op d x y := by
  apply Nat.eq_of_testBit_eq
  intro i
  have h1 := congrArg (fun a : Nat => a.testBit i) hx
  have h2 := congrArg (fun a : Nat => a.testBit i) hy
  simp only [Nat.testBit_and,op_bit] at h1 h2 ⊢
  cases d <;> cases a : x.testBit i <;> cases b : y.testBit i <;> cases c : m.testBit i <;> simp_all

theorem permuteLive {m T k t : Nat} {S : Finset Nat} (rows : List Nat)
    (cover : ∀ i, m.testBit i = true → i ∈ rows) (pm : pack rows m = m) (pt : pack rows T = T)
    (h : Live Z0 m T k t S) (bound : ∀ w ∈ S, w &&& m = w) :
    Live Z0 m T k t (S.image (pack rows)) := by
  induction h with
  | stop => simpa [pt] using (Live.stop : Live Z0 m T 0 0 {T})
  | @un k t a U tail ih =>
    have ha := bound a (Finset.mem_insert_self _ _)
    have hb : ∀ w ∈ insert (a ^^^ m) U, w &&& m = w := by
      intro w hw
      rcases Finset.mem_insert.mp hw with rfl | hp
      · exact boundedXor ha
      · exact bound w (Finset.mem_insert_of_mem hp)
    simpa only [Finset.image_insert,pack_xor,pm] using (Live.un (a := pack rows a)
      (U := U.image (pack rows)) (by simpa only [Finset.image_insert,pack_xor,pm] using ih hb))
  | @bi k t d a b U ne _ tail ih =>
    have ha := bound a (Finset.mem_insert_self _ _)
    have hb := bound b (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    have fresh : pack rows a ≠ pack rows b := fun same => ne (pack_inj_mask rows m cover ha hb same)
    have hbnd : ∀ w ∈ insert (op d a b) U, w &&& m = w := by
      intro w hw
      rcases Finset.mem_insert.mp hw with rfl | hp
      · exact boundedOp ha hb d
      · exact bound w (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hp))
    simpa only [Finset.image_insert,pack_op] using (Live.bi (U := U.image (pack rows))
      fresh (al0 d (pack rows a) (pack rows b)) (by simpa only [Finset.image_insert,pack_op] using ih hbnd))

theorem permuteMin {m T k t : Nat} {S : Finset Nat} (rows undo : List Nat)
    (cover : ∀ i, m.testBit i = true → i ∈ rows) (pm : pack rows m = m) (pt : pack rows T = T)
    (qm : pack undo m = m) (qt : pack undo T = T)
    (facts : ∀ w ∈ S, w &&& m = w ∧ pack undo (pack rows w) = w)
    (h : Min Z0 m T k t S) : Min Z0 m T k t (S.image (pack rows)) := by
  refine ⟨permuteLive rows cover pm pt h.1 (fun w hw => (facts w hw).1),?_⟩
  intro q hq u hu sol
  have src := TwinRow.repack undo sol
  rw [qm,qt] at src
  apply h.2 q hq u hu
  apply src.mono le_rfl le_rfl
  rintro _ ⟨w,hw,rfl⟩
  rcases hw with hw | hw
  · obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hw
    rw [(facts a ha).2]
    exact sub_C m S ha
  · rcases hw with rfl | hw
    · simp [pack_zero,C]
    · have eq : w = m := hw
      simp [eq,qm,C]

structure RawBlock where
  mask : Nat
  goal : Nat
  cap : Nat
  stock : List Nat
  lower : ∀ k ≤ cap, ∀ t ≤ 1, ¬ Sol Z0 mask goal k t (C mask (stock.toFinset : Set Nat))

def packedFits (m T : Nat) (stock yes no xs : List Nat) : Prop :=
  let rows := rectRows yes no
  rows.length=648 ∧ pack rows m=M2 ∧ pack rows T=M60 ∧ xs.Nodup ∧
  ∀ w ∈ stock, Available xs.toFinset (pack rows w)

def quickPackedFits (m T : Nat) (stock yes no xs : List Nat) : Prop :=
  648=648 ∧ FastRectangle.value yes no m=M2 ∧ FastRectangle.value yes no T=M60 ∧ xs.Nodup ∧
  ∀ w ∈ stock, Available xs.toFinset (FastRectangle.value yes no w)

instance (m T : Nat) (stock yes no xs : List Nat) : Decidable (packedFits m T stock yes no xs) := by
  letI : Decidable (quickPackedFits m T stock yes no xs) := by unfold quickPackedFits; infer_instance
  apply decidable_of_iff (quickPackedFits m T stock yes no xs)
  simp only [quickPackedFits,packedFits,FastRectangle.rowLen,FastRectangle.packed]

def block (m T cap : Nat) (stock yes no xs : List Nat) (hf : packedFits m T stock yes no xs)
    (hc : goodBank yes.length no.length cap xs = true) : RawBlock :=
  ⟨m,T,cap,stock,by
    intro k hk t ht sol
    obtain ⟨len,hm,hT,nd,hS⟩ := hf
    apply noBuildFast yes.length no.length nd hc
    apply build_mono (k := k) _ hk
    apply projectedBuild len hm hT sol ht xs.toFinset
    rintro x (hx | hx)
    · exact hS x (List.mem_toFinset.mp hx)
    · rcases hx with rfl | hx
      · exact Or.inl (pack_zero _)
      · have eq : x = m := hx
        exact Or.inr (Or.inl (eq ▸ hm))⟩

structure SmallChart where
  area : Nat
  rows : List Nat
  block : RawBlock

def fits (m T cap : Nat) (S : Finset Nat) (c : SmallChart) : Prop :=
  let n := c.area
  n &&& m = n ∧ T &&& n ≠ 0 ∧ T &&& n ≠ n ∧ cap ≤ c.block.cap+(S.filter (Cst n)).card ∧
  pack c.rows n = c.block.mask ∧ pack c.rows (T &&& n) = c.block.goal ∧
  ∀ w ∈ S, let a := pack c.rows (w &&& n)
    a = 0 ∨ a = c.block.mask ∨ a ∈ c.block.stock

instance (m T cap : Nat) (S : Finset Nat) (c : SmallChart) : Decidable (fits m T cap S c) := by
  unfold fits
  infer_instance

theorem excludes {m T cap k t : Nat} {S : Finset Nat} {c : SmallChart} (ok : fits m T cap S c)
    (hk : k ≤ cap) (ht : t ≤ 1) (h : Min Z0 m T k t S) : False := by
  obtain ⟨hn,h0,h1,hk',hm,hT,hS⟩ := ok
  obtain ⟨q,u,lq,lu,sol⟩ := h.const hn h0 h1
  have little := TwinRow.repack c.rows sol
  rw [hm,hT] at little
  apply c.block.lower q (by omega) u (by omega)
  apply little.mono le_rfl le_rfl
  rintro _ ⟨w,hw,rfl⟩
  rcases hw with ⟨a,ha,rfl⟩ | hw
  · rcases hS a ha with hz | ho | hb
    · exact Or.inr (Or.inl hz)
    · exact Or.inr (Or.inr ho)
    · exact Or.inl (List.mem_toFinset.mpr hb)
  · rcases hw with rfl | hw
    · exact Or.inr (Or.inl (pack_zero c.rows))
    · have eq : w = c.area := hw
      exact Or.inr (Or.inr (eq ▸ hm))

end TriCore

namespace TriNodes

open OneNotParam.Projection124760 OneNotParam.Table124760
open TriCore PaidGuard PaidStep

def M : Nat := 1048575
def T : Nat := 969312
def yes : List Nat := [5,6,9,11,14,15,17,18,19]
def no : List Nat := [0,1,2,3,4,7,8,10,12,13,16]

def byPerm : List (List Nat) := [
  [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19],
  [0,2,1,3,4,6,5,7,12,14,13,15,8,10,9,11,16,18,17,19],
  [0,1,3,2,8,9,11,10,4,5,7,6,12,13,15,14,16,17,19,18],
  [0,3,1,2,8,11,9,10,12,15,13,14,4,7,5,6,16,19,17,18],
  [0,2,3,1,12,14,15,13,4,6,7,5,8,10,11,9,16,18,19,17],
  [0,3,2,1,12,15,14,13,8,11,10,9,4,7,6,5,16,19,18,17]]

def rows (r : Fin 6) : List Nat := byPerm.getD r.val []
def undo (r : Fin 6) : List Nat := rows (if r=3 then 4 else if r=4 then 3 else r)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem permFacts (r : Fin 6) :
    (∀ i : Fin 36, M.testBit i.val = true → i.val ∈ rows r) ∧
    pack (rows r) M = M ∧ pack (rows r) T = T ∧ pack (undo r) M = M ∧ pack (undo r) T = T := by
  fin_cases r <;> decide +kernel

structure Entry where
  cap : Nat
  quota : Nat
  wires : Finset Nat
  lower : ∀ k ≤ cap, ∀ t ≤ quota, ¬ Min Z0 M T k t wires

end TriNodes

namespace TriShort

open OneNotParam.Projection124760 OneNotParam.Table124760
open TriCore PaidGuard PaidStep TriNodes
open ChainWide

def zeros (b : Nat) := List.range b
def ones (n b : Nat) := (List.range (n-b)).map (b+·)
def wireBank (n b : Nat) (ws : List Nat) := ws.map (FastRectangle.value (ones n b) (zeros b))

def rotated (r : Fin 6) (c : SmallChart) : SmallChart :=
  ⟨pack (undo r) c.area,c.rows.map (fun j => (rows r).getD j 0),c.block⟩

end TriShort

namespace TriSpeed

open OneNotParam.Projection124760 PaidStep
open TriNodes TriShort

theorem drops (S : Finset Nat) (a b : Nat) : dropTwo S a b = dropTwo S b a := by
  have e : (S.erase a).erase b = (S.erase b).erase a := by
    ext x
    simp only [Finset.mem_erase]
    tauto
  ext x
  simp [dropTwo,keeps,e]
  tauto

theorem swaps (m : Nat) (S : Finset Nat) (a b : Nat) (d : Bool) :
    biMoves m S a b d = biMoves m S b a d := by
  by_cases h : a = b
  · subst a
    rfl
  · simp only [biMoves,h,Ne.symm h,false_or,op_comm d a b,drops S a b]

def parts (m : Nat) (ws : List Nat) (P : Move → Prop) : Prop :=
  (∀ a ∈ ws, ∀ p ∈ unMoves m ws.toFinset a, P p) ∧
  ∀ a ∈ ws, ∀ b ∈ ws, a < b → ∀ d : Bool, ∀ p ∈ biMoves m ws.toFinset a b d, P p

instance (m : Nat) (ws : List Nat) (P : Move → Prop) [DecidablePred P] : Decidable (parts m ws P) := by
  unfold parts
  infer_instance

theorem covered {m : Nat} {ws : List Nat} {P : Move → Prop} (proof : parts m ws P) :
    ∀ p ∈ moves m ws.toFinset, P p := by
  rintro p hp
  rcases Finset.mem_union.mp hp with u | v
  · obtain ⟨a,ha,small⟩ := Finset.mem_biUnion.mp u
    exact proof.1 a (List.mem_toFinset.mp ha) p small
  · obtain ⟨a,ha,v⟩ := Finset.mem_biUnion.mp v
    obtain ⟨b,hb,v⟩ := Finset.mem_biUnion.mp v
    obtain ⟨d,_,small⟩ := Finset.mem_biUnion.mp v
    rcases lt_trichotomy a b with less | eq | more
    · exact proof.2 a (List.mem_toFinset.mp ha) b (List.mem_toFinset.mp hb) less d p small
    · subst a
      simp [biMoves] at small
    · rw [swaps] at small
      exact proof.2 b (List.mem_toFinset.mp hb) a (List.mem_toFinset.mp ha) more d p small

end TriSpeed

namespace TriShape

open OneNotParam.Projection124760 OneNotParam.Table124760
open TriCore TriShort ChainWide

structure Domain where
  n : Nat
  b : Nat
  facts : let rows := rectRows (ones n b) (zeros b)
    rows.length=648 ∧ pack rows (2^n-1)=M2 ∧ pack rows (2^n-2^b)=M60

def domain (n b : Nat) (facts :
    FastRectangle.value (ones n b) (zeros b) (2^n-1)=M2 ∧
    FastRectangle.value (ones n b) (zeros b) (2^n-2^b)=M60 := by decide +kernel) : Domain :=
  ⟨n,b,FastRectangle.rowLen _ _,by simpa only [FastRectangle.packed] using facts.1,
    by simpa only [FastRectangle.packed] using facts.2⟩

def matrix (d : Domain) (k : Nat) (ws : List Nat)
    (checked : StrictSearch.test (ones d.n d.b).length (zeros d.b).length k
      (wireBank d.n d.b ws).dedup = true := by decide +kernel) : RawBlock :=
  block _ _ k ws (ones d.n d.b) (zeros d.b) (wireBank d.n d.b ws).dedup (by
    obtain ⟨len,mask,goal⟩ := d.facts
    refine ⟨len,mask,goal,List.nodup_dedup _,?_⟩
    intro w hw
    rw [FastRectangle.packed]
    exact Or.inr (Or.inr (List.mem_toFinset.mpr (List.mem_dedup.mpr (List.mem_map_of_mem hw)))) )
    (StrictSearch.tested checked)

def pick : Nat → Nat → List Nat → Nat × List Nat
  | 0,code,_ => (code,[])
  | n+1,code,ls =>
    let w := ls.getD (code % ls.length) 0
    let next := pick n (code/ls.length) (ls.erase w)
    (next.1,w::next.2)

def sample (c : RawBlock) (code : Nat) : SmallChart :=
  let b := (c.mask-c.goal+1).log2
  let left := pick b code TriNodes.no
  let right := pick (c.mask.log2+1-b) left.1 TriNodes.yes
  let rs := left.2 ++ right.2
  ⟨rs.foldl (fun m i => m ||| (1 <<< i)) 0,rs,c⟩

end TriShape

namespace TriScalar3071
open TriCore TriNodes TriShort TriSpeed TriShape

def d0 := domain 16 10
def m0 := matrix d0 6 [5130,10336,12928,18444,33872,49920]
def d1 := domain 16 9
def m1 := matrix d1 6 [2570,5216,9228,16976,39040,57600]
def d2 := domain 12 8
def m2 := matrix d2 6 [770,1184,1348,2696,3312]
def d3 := domain 9 6
def m3 := matrix d3 3 [74,140,336,416]
def d4 := domain 8 5
def m4 := matrix d4 3 [98,144,164,216]
def d5 := domain 7 4
def m5 := matrix d5 3 [50,84,104]
def m6 := matrix d1 6 [2594,9732,12672,20528,35136,50184,63984]
def m7 := matrix d1 6 [2570,5216,9228,16976,39040,57600,63872]
def m8 := matrix d1 6 [3082,4688,8707,17504,17788,39040,57600]
def m9 := matrix d1 6 [3592,5380,8770,20576,41344,51216,61920]
def m10 := matrix d5 3 [18,35,84,104]
def d6 := domain 9 5
def m11 := matrix d6 4 [50,104,137,324,400]
def d7 := domain 6 4
def m12 := matrix d7 3 [24,34,44]
def m13 := matrix d0 6 [3106,6664,9348,37056,49200,58160,62400]
def d8 := domain 20 11
def m14 := matrix d8 7 [14432,37896,115072,147522,264452,598032,933472,1034112]
def m15 := matrix d1 6 [3592,5380,8770,36960,51216,59792,61920]
def m16 := matrix d0 6 [3082,10784,12480,20492,33936,49920,62400]
def d9 := domain 10 7
def m17 := matrix d9 5 [64,138,268,720,864]
def m18 := matrix d6 4 [84,104,266,400]
def d10 := domain 11 7
def m19 := matrix d10 5 [138,1088,1292,1744,1888]
def d11 := domain 8 4
def m20 := matrix d11 4 [20,136,198,232]
def m21 := matrix d2 5 [266,1216,1548,2448,3808]
def m22 := matrix d11 4 [18,72,156,232]
def m23 := matrix d2 5 [1412,2240,2520,2578,3808]
def d12 := domain 15 9
def m24 := matrix d12 6 [1538,8576,12836,19720,29120,31216]
def d13 := domain 10 6
def m25 := matrix d13 5 [226,560,836,952]
def d14 := domain 12 7
def m26 := matrix d14 5 [706,1552,2536,3332,3696]
def d15 := domain 11 8
def m27 := matrix d15 5 [266,524,716,1424,1760]
def d16 := domain 4 2
def m28 := matrix d16 3 [6,10]
def m29 := matrix d8 7 [14338,49248,173072,196992,329796,545032,837216,984960]
def m30 := matrix d0 6 [3592,6276,9250,20528,41152,54064,58304]
def m31 := matrix d14 5 [194,900,1288,2576,3432,3696]
def m32 := matrix d10 5 [386,1088,1172,1624,1888]
def d17 := domain 14 8
def m33 := matrix d17 6 [1668,2338,10432,13064,15600]
def m34 := matrix d14 5 [396,522,1168,2336,3792,3936]
def m35 := matrix d5 2 [50,84,104]
def m36 := matrix d5 3 [50,77,84,104]
def d18 := domain 17 9
def m37 := matrix d18 6 [2570,21516,41552,80000,116064,129408]
def d19 := domain 18 9
def m38 := matrix d19 6 [41506,68740,153096,235824,254400]
def m39 := matrix d6 3 [98,336,420,472]
def d20 := domain 18 10
def m40 := matrix d20 6 [5130,43020,83024,135424,160128,232032,258944]
def m41 := matrix d5 3 [49,84,104,110]
def m42 := matrix d4 3 [21,98,164,216]
def m43 := matrix d17 4 [1796,4418,10760,13456,14560]
def m44 := matrix d11 3 [37,82,148,232]
def d21 := domain 6 3
def m45 := matrix d21 2 [25,42,52]
def m46 := matrix d4 3 [98,180,200,216]
def m47 := matrix d10 4 [450,1256,1676,1904]
def d22 := domain 13 7
def m48 := matrix d22 5 [898,3204,5416,6736,7264]
def m49 := matrix d8 6 [10250,167948,329808,550016,643424,943744,1017600]
def m50 := matrix d8 6 [6154,123840,172044,329872,545312,943296,1017600]
def m51 := matrix d4 3 [98,149,164,216]
def m52 := matrix d9 3 [204,266,656,864]
def d23 := domain 14 7
def m53 := matrix d23 5 [1668,2434,10832,13080,15456]
def d24 := domain 11 5
def m54 := matrix d24 5 [354,676,1224,1808,2008]
def m55 := matrix d24 5 [354,676,1224,1808]
def m56 := matrix d4 3 [100,177,200,222]
def m57 := matrix d22 4 [1186,2436,4872,7232,7792]
def m58 := matrix d17 5 [1412,2578,8472,13856,14808,16096]
def d25 := domain 13 6
def m59 := matrix d25 5 [1346,2832,4804,7336,7984]
def m60 := matrix d12 5 [1546,5152,10252,17040,29984,31168]
def d26 := domain 19 10
def m61 := matrix d26 6 [3088,83010,137476,306200,471648,508800]
def m62 := matrix d11 3 [52,168,209,238]
def m63 := matrix d26 6 [3082,86028,140560,309344,471616,508800]
def m64 := matrix d23 5 [392,2690,5664,9612,14672,15968]
def m65 := matrix d12 5 [1570,6660,17672,25912,28848,31168]
def d27 := domain 19 11
def m66 := matrix d27 6 [14376,21508,67842,311680,434288,468544,509824]
def m67 := matrix d20 6 [5130,37120,75788,148560,232032,258944]
def m68 := matrix d17 5 [2370,5636,8984,14480,15584]
def m69 := matrix d10 3 [546,1412,1736,1904]
def m70 := matrix d12 4 [1538,12836,19592,26928,29120]
def m71 := matrix d14 3 [1298,2692,3288,3936]
def m72 := matrix d8 6 [6192,105264,172066,329860,545288,943296,1017600]
def m73 := matrix d8 6 [6154,172044,329872,545312,943296,1017600,1042368]
def m74 := matrix d8 6 [45074,84036,99584,682136,815328,919040,1017600]
def m75 := matrix d8 6 [14348,49162,410240,623872,862800,930912,1034112]
def m76 := matrix d8 6 [14356,18690,426368,607744,893016,930912,1034112]
def m77 := matrix d8 6 [24768,172066,329860,545288,924720,1017600,1042368]
def m78 := matrix d8 6 [10250,167948,329808,549504,939104,1017600,1042304]
def m79 := matrix d11 3 [68,177,216,238]
def m80 := matrix d11 3 [154,212,232]
def m81 := matrix d26 6 [83010,137476,303120,306200,471648,508800]
def m82 := matrix d12 5 [3332,6240,8770,22040,26512,31200]
def m83 := matrix d3 4 [226,372,392,440]
def d28 := domain 12 6
def m84 := matrix d28 5 [450,1604,2832,3240,3888]
def d29 := domain 10 5
def m85 := matrix d29 4 [164,328,610,948,984]
def m86 := matrix d9 4 [356,390,712,880]
def d30 := domain 16 8
def m87 := matrix d30 5 [1824,6402,27204,46216,50992,63680]
def m88 := matrix d22 4 [450,5904,6796,7400,8048]
def m89 := matrix d28 4 [706,1424,2380,3688,4016]
def d31 := domain 15 7
def m90 := matrix d31 5 [1666,8592,14880,19780,29080,32352]
def m91 := matrix d13 3 [226,656,836,952]
def m92 := matrix d31 5 [914,7456,20616,26176,30876,32608]
def m93 := matrix d23 5 [3616,4754,9604,14680,15968]
def m94 := matrix d31 5 [3202,13604,23112,25488,31840]
def m95 := matrix d25 4 [706,5520,6476,7784,8112]

def atlas : Array SmallChart :=
  let ms : Array RawBlock := #[m0,m1,m2,m3,m4,m5,m6,m7,m8,m9,m10,m11,m12,m13,m14,m15,m16,m17,m18,m19,m20,m21,m22,m23,m24,m25,m26,m27,m28,m29,m30,m31,m32,m33,m34,m35,m36,m37,m38,m39,m40,m41,m42,m43,m44,m45,m46,m47,m48,m49,m50,m51,m52,m53,m54,m55,m56,m57,m58,m59,m60,m61,m62,m63,m64,m65,m66,m67,m68,m69,m70,m71,m72,m73,m74,m75,m76,m77,m78,m79,m80,m81,m82,m83,m84,m85,m86,m87,m88,m89,m90,m91,m92,m93,m94,m95]
  let refs : List Nat := [15588740051808,341883917551969,309346370799841,661981468898,656815457762,13311318243,15866572131,5820883203,
    1264438564,107305444,394838404,61881605,1219807780,321278499,774779812,756633508,
    15643219683,303903231093798,314877881095015,13087965795,309346370799847,2198741956,367150085,314818471951400,
    334059015127209,8570698,496881995,316975498,9529644,15500829612589,119242125673454,330972993972207,
    4288231624528,14381753760016,72049106993,5171374482,77019473011,325777364,1411421369973,4386924,
    1800262774,308060860823,4233228,1692053019381,90260179991544,13674262297,975397705946,203059818747,
    619036,13534670691,8096101731,1861283428,2145518500,4568143036528,311636165,456717419,
    7747402,14150025515,17369868,757079272983293,15531158549293,16079509306096,708638308,2001437860,
    309355205,7872749283,1370220196,279981898,4385868,12140224176990,864357123,4120236,
    974489476,2331928896031,2879546211,596964196,186004901,1088027428,1523812,37722996992,
    149520100,1321121476,109489253,38975641088,9553164,22543596,187525541,179535845,
    1983072752001,2416734915969,293410660,1925904292,273718373,2322327703906,3203,187525571,
    187525572,179535875,186004931,109489283,3173,203826150151045,14758860,2208924241958,
    7286825607,652865966652808,367150115,311636196,367150116,311636297,1261872522,37338813570475,
    310115555,391337324,13846701,769447054,1529889508,306555226607,6758159093712,452006385392017,
    479799042078098,974489523,311636195,29100305044,192861802,38958765,1259190286,6856654,
    28472717963765,179436581,310115525,372473381,235567751286,313208587350,314735234934,298720604215,
    110735363,311654147,1259227352,6864248,8113995064089,318480132,192490124,1937723552218,
    5760889727003,10835192,77569264032540,4417304855101,1733516510,475386894473631,61881635,309355235,
    2486713156,26467720856608,7124513829360,177433738,83462899537308,193051882,73670350293473,12700719857826,
    27686316,1174326268476835,28155666443588,372496069509,105749712527782,1690693646471,479799041865864,479799042078121,
    937116344,370952771,2044204804,69443662,769465112,38957037,48206404,240674629631114,
    69805630037158,2199563667911,2292647935847,59720145115563,708356174721964,695437539297677,479109008339886,2214775567,
    1829193968,943474198467057,969563617522,977055594,36134733304075,13697805,937159918,9518566392249,
    7694522963,1351912952628,10876846,77012927989,1440997897236,20549796,1264438611,40412742004,
    50768102966,69390584,9528588,194369508,372473411,192848868,7222870023,363348515,
    370952741,900684036443,163534982401911,22441293,586298025016,1349539951673,37170530114874,2147,
    72807958171,179436611,43941696068252,2117,22227722267613,66336486006,313894321014,772213767,
    1261872519,4051393671,4211062983,7124512210558,1858052103,11949,188151911999]
  (refs.map fun w => sample (ms.getD (w % 96) m0) (w/96)).toArray
end TriScalar3071

namespace TriQuick

open OneNotParam.Projection124760 OneNotParam.Table124760
open TriNodes PaidGuard RawBounds

theorem mapFacts (r : Fin 6) : (undo r).length=20 ∧
    ∀ i : Fin 20, ((undo r)[i.val]?).bind (fun j => (rows r)[j]?) = some i.val := by
  revert r
  decide +kernel

theorem inverse (r : Fin 6) {w : Nat} (valid : w &&& M = w) : pack (undo r) (pack (rows r) w) = w := by
  apply Nat.eq_of_testBit_eq
  intro i
  have facts := mapFacts r
  by_cases low : i < 20
  · have eq := facts.2 ⟨i,low⟩
    change ((undo r)[i]?).bind (fun j => (rows r)[j]?) = some i at eq
    rw [pack_bit]
    cases pick : (undo r)[i]? with
    | none => simp [pick] at eq
    | some j =>
      have hit : (rows r)[j]? = some i := by simpa [pick] using eq
      simp [pack_bit,hit]
  · have mask : M = 2^20-1 := by decide
    have missing : M.testBit i = false := by
      rw [mask,Nat.testBit_two_pow_sub_one]
      simp [low]
    have zero := congrArg (fun v : Nat => v.testBit i) valid
    simp [Nat.testBit_and,missing] at zero
    rw [pack_bit,List.getElem?_eq_none (by omega)]
    simpa using zero

theorem validPair (i : Fin 99) : differs M T (yes.getD (i.val/11) 0) (no.getD (i.val % 11) 0) := by
  revert i
  decide +kernel

def testPair (k v : Nat) (ws : List Nat) (j : Nat) : Prop :=
  let i := j % 99
  let p := yes.getD (i/11) 0
  let q := no.getD (i % 11) 0
  if j < 99 then ws.all (fun w => w.testBit p == w.testBit q) = true
  else (v=0 ∨ k<ws.toFinset.card) ∧ ws.all (fun w => !w.testBit p || w.testBit q) = true

instance (k v : Nat) (ws : List Nat) (j : Nat) : Decidable (testPair k v ws j) := by
  unfold testPair
  dsimp only
  split <;> infer_instance

theorem pairSound (k v : Nat) (ws : List Nat) (j : Nat) (h : testPair k v ws j) :
    confirms M T k v ws.toFinset (if j<99 then .identical (yes.getD ((j % 99)/11) 0) (no.getD ((j % 99) % 11) 0)
      else .monotone (yes.getD ((j % 99)/11) 0) (no.getD ((j % 99) % 11) 0)) := by
  have d := validPair ⟨j % 99,Nat.mod_lt _ (by decide)⟩
  unfold testPair at h
  dsimp only at h
  split
  next yes =>
    rw [ite_eq_left yes] at h
    exact ⟨d,fun w hw => beq_iff_eq.mp (List.all_eq_true.mp h w (List.mem_toFinset.mp hw))⟩
  next no =>
    rw [ite_eq_right no] at h
    refine ⟨d,h.1,?_⟩
    intro w hw hp
    have b := List.all_eq_true.mp h.2 w (List.mem_toFinset.mp hw)
    change (!w.testBit (TriNodes.yes.getD ((j % 99)/11) 0) ||
      w.testBit (TriNodes.no.getD ((j % 99) % 11) 0)) = true at b
    rw [hp] at b
    exact b

end TriQuick

namespace TriZipped

open OneNotParam.Projection124760 OneNotParam.Table124760
open PaidStep PaidGuard TriNodes TriCore
open TriShape TriScalar3071

abbrev Stamp := Bool × Nat × List Nat

def eraseWire (ws : List Nat) (w : Nat) := ws.filter (fun a => a != w)

theorem erase_eq (ws : List Nat) (w : Nat) : (eraseWire ws w).toFinset = ws.toFinset.erase w := by
  ext a
  simp [eraseWire,and_comm]

def asMove (s : Stamp) : Move := (s.1,s.2.1,s.2.2.toFinset)

def unary (ws : List Nat) (a : Nat) : List Stamp :=
  let z := a ^^^ M
  if z = 0 ∨ z = M ∨ z ∈ ws then [] else
    [(true,z,z::ws),(true,z,z::eraseWire ws a)]

def binary (ws : List Nat) (a b : Nat) (d : Bool) : List Stamp :=
  let z := op d a b
  if a = b ∨ z = 0 ∨ z = M ∨ z ∈ ws then [] else
    [(false,z,z::ws),(false,z,z::eraseWire ws a),(false,z,z::eraseWire ws b),
      (false,z,z::eraseWire (eraseWire ws a) b)]

theorem unary_eq (ws : List Nat) (a : Nat) :
    ((unary ws a).map asMove).toFinset = unMoves M ws.toFinset a := by
  unfold unary unMoves
  dsimp only
  simp only [List.mem_toFinset]
  split
  · rfl
  · simp [asMove,keeps,erase_eq]

theorem binary_eq (ws : List Nat) (a b : Nat) (d : Bool) :
    ((binary ws a b d).map asMove).toFinset = biMoves M ws.toFinset a b d := by
  unfold binary biMoves
  dsimp only
  simp only [List.mem_toFinset]
  split
  · rfl
  · ext x
    simp [asMove,dropTwo,keeps,erase_eq]
    tauto

def choices (ws : List Nat) : List Stamp :=
  ws.flatMap (unary ws) ++ ws.flatMap (fun a => ws.flatMap (fun b =>
    if a < b then binary ws a b false ++ binary ws a b true else []))

theorem reachable {ws : List Nat} {p : Move} (hp : p ∈ moves M ws.toFinset) :
    ∃ s ∈ choices ws, asMove s = p := by
  apply TriSpeed.covered (P := fun p => ∃ s ∈ choices ws, asMove s = p) ?_ p hp
  constructor
  · intro a ha p h
    rw [← unary_eq] at h
    obtain ⟨s,hs,eq⟩ := List.mem_map.mp (List.mem_toFinset.mp h)
    exact ⟨s,List.mem_append_left _ (List.mem_flatMap.mpr ⟨a,ha,hs⟩),eq⟩
  · intro a ha b hb less d p h
    rw [← binary_eq] at h
    obtain ⟨s,hs,eq⟩ := List.mem_map.mp (List.mem_toFinset.mp h)
    refine ⟨s,List.mem_append_right _ (List.mem_flatMap.mpr ⟨a,ha,List.mem_flatMap.mpr ⟨b,hb,?_⟩⟩),eq⟩
    simp only [less,↓reduceIte]
    cases d with
    | false => exact List.mem_append_left _ hs
    | true => exact List.mem_append_right _ hs

def enabled (k u : Nat) (s : Stamp) : Bool :=
  (!s.1 || u == 1) && Nat.ble s.2.2.toFinset.card (k+1)

def pair (j : Nat) : Witness :=
  let idx := j % 99
  let p := yes.getD (idx/11) 0
  let q := no.getD (idx % 11) 0
  if j < 99 then .identical p q else .monotone p q

def check (k u : Nat) (prior : Array Entry) (s : Stamp) (code : Nat) : Prop :=
  let S := s.2.2.toFinset
  let v := nextQuota u s.1
  if code<198 then TriQuick.testPair k v s.2.2 code else
  let a := code-198
  let rot : Fin 6 := ⟨a % 6,Nat.mod_lt _ (by decide)⟩
  if a/6<atlas.size then
    let cut := atlas.getD (a/6) (sample m0 0)
    fits M T k S (TriShort.rotated rot cut)
  else match prior[a/6-atlas.size]? with
  | none => False
  | some e => k ≤ e.cap ∧ v ≤ e.quota ∧
    (∀ w ∈ S, w &&& M = w) ∧ S.image (pack (rows rot)) = e.wires

instance (k u : Nat) (prior : Array Entry) (s : Stamp) (code : Nat) : Decidable (check k u prior s code) := by
  unfold check
  dsimp only
  split
  · infer_instance
  · split
    · infer_instance
    · split <;> infer_instance

def certified (pred : Stamp → Nat → Prop) [∀ s, DecidablePred (pred s)] : List Stamp → List Nat → Bool
  | [],_ => true
  | _::_,[] => false
  | a::as,b::bs => decide (pred a b) && certified pred as bs

theorem found {pred : Stamp → Nat → Prop} [∀ s, DecidablePred (pred s)] {ss : List Stamp}
    {codes : List Nat} (h : certified pred ss codes = true) {s : Stamp} (hs : s ∈ ss) : ∃ x, pred s x := by
  induction ss generalizing codes with
  | nil => simp at hs
  | cons a tail ih =>
    cases codes with
    | nil => cases h
    | cons b rest =>
      simp only [certified,Bool.and_eq_true,decide_eq_true_eq] at h
      obtain ⟨this,later⟩ := h
      rcases List.mem_cons.mp hs with rfl | inTail
      · exact ⟨b,this⟩
      · exact ih later inTail

def entry (k u : Nat) (ws : List Nat) (prior : Array Entry) (data : List Nat)
    (hu : u ≤ 1 := by decide) (nt : T ∉ ws.toFinset := by decide)
    (tested : certified (check k u prior) ((choices ws).filter (enabled k u)) data = true := by
      set_option maxRecDepth 100000 in
        set_option maxHeartbeats 0 in
          decide +kernel) : Entry :=
  ⟨k+1,u,ws.toFinset,by
    intro l hl t ht h
    have good : Necessary M T u (k+1) ws.toFinset [] := ⟨l,hl,t,ht,h,by simp [valid]⟩
    obtain ⟨p,hp,allowed,more⟩ := descend hu nt good
    obtain ⟨s,hs,rfl⟩ := reachable hp
    obtain ⟨q,hq,v,hv,run,_⟩ := more
    have quo : nextQuota u s.1 ≤ 1 := by cases s.1 <;> simp [nextQuota,hu]
    have len := RawBounds.cardBound run
    have use : enabled k u s = true := by
      simp only [enabled,Bool.and_eq_true,Nat.ble_eq]
      constructor
      · cases hz : s.1 with
        | false => simp
        | true => have e := allowed hz; simp [e]
      · change s.2.2.toFinset.card ≤ k+1
        change s.2.2.toFinset.card + v ≤ q+1 at len
        omega
    obtain ⟨code,checked⟩ := found tested (List.mem_filter.mpr ⟨hs,use⟩)
    unfold check at checked
    dsimp only at checked
    split at checked
    · exact invalid (pair code) (TriQuick.pairSound _ _ _ _ checked) hq hv quo run
    · split at checked
      · exact excludes checked hq (hv.trans quo) run
      · split at checked
        · exact checked
        · rename_i e he
          obtain ⟨kb,vb,back,same⟩ := checked
          obtain ⟨cov,hm,hT,qm,qT⟩ := permFacts ⟨(code-198) % 6,Nat.mod_lt _ (by decide)⟩
          have other := permuteMin _ _ (maskCover36 _ (by decide : M < 2^36) cov) hm hT qm qT (fun w hw => ⟨back w hw,TriQuick.inverse _ (back w hw)⟩) run
          rw [same] at other
          exact e.lower q (hq.trans kb) v (hv.trans vb) other⟩

end TriZipped

namespace TriZipValue
open TriCore TriNodes TriZipped

inductive Lookup where
  | tip (v : Nat)
  | fork (a b : Lookup)

open Lookup

def readBit : Lookup → Nat → Nat × Nat
  | .tip v,x => (v,x)
  | .fork a b,x => if x % 2 = 0 then readBit a (x/2) else readBit b (x/2)

def codebook : Lookup := (fork (fork (fork (fork (fork (fork (fork (fork (tip 60) (tip 28)) (fork (fork (fork (fork (tip 50) (tip 153)) (tip 9)) (tip 67)) (tip 53))) (tip 152)) (tip 117)) (fork (fork (fork (tip 46) (tip 159)) (tip 87)) (tip 75))) (fork (fork (fork (fork (tip 64) (fork (tip 91) (tip 108))) (fork (tip 174) (fork (tip 31) (tip 183)))) (tip 150)) (tip 23))) (fork (fork (fork (tip 15) (tip 163)) (fork (fork (fork (tip 84) (fork (fork (fork (fork (tip 197) (fork (tip 5) (tip 29))) (tip 175)) (tip 63)) (fork (tip 104) (tip 130)))) (fork (tip 36) (tip 13))) (tip 79))) (fork (tip 58) (tip 52)))) (fork (tip 198) (fork (fork (fork (fork (tip 4) (fork (tip 139) (fork (tip 40) (tip 38)))) (tip 137)) (fork (tip 76) (tip 1))) (fork (tip 39) (fork (fork (fork (fork (tip 115) (tip 93)) (tip 128)) (tip 98)) (tip 192))))))

def unpack : Nat → Nat → List Nat
  | 0,_ => []
  | n+1,x => if x≤1 then [] else
    let p := readBit codebook x
    if p.1 = 198 then (p.2 % 2048)::unpack n (p.2/2048) else p.1::unpack n p.2

def codes (data : List Nat) : List Nat := data.flatMap (unpack 66)

def p5 : Array Entry := [].toArray
def n54 := entry 4 1 [139810,193058,282436,559352,839676,983040] p5 (codes [4076167016814155315,15875522701368095,8765959829625])
def p6 : Array Entry := [n54].toArray
def n53 := entry 5 1 [240,139810,193058,282436,559240,839628,983040] p6 (codes [4577608180034362224,9182302291949445683,4544065173980834008,33439482])
def n52 := entry 5 1 [139810,193058,279620,282436,559352,983040] p6 (codes [1012605309059242001,32455940266013767729,56681723155404622284,943984804144117599,12951564353825478729,6746876877444213979,64679710648898253463,8084981435152659290,1924006846298])
def n51 := entry 5 1 [139810,193058,279620,282436,559240,559352,983040] p6 (codes [30220274476246005461,18310429156559082694,8989584894404506])
def n50 := entry 5 1 [193058,282436,559352,983040] p6 (codes [28416438813757273,19706931816332523425,1647014979845443054,24635518846555801,62966921370216681289,33712424376172625294,239576514327])
def n49 := entry 5 1 [139810,193058,282436,559352,983040] p6 (codes [7450530808788102217,6819229525699090001,49864170172725742,269612231005499209,6085142226912095305,35601352622631171864,25734525307917957,8179975809922288713,56697910703949338217,33706302295400463758,239576458263])
def n48 := entry 5 1 [139810,282436,559352,983040,1044480] p6 (codes [114233105419201609,35622088120768695369,52826625532758585,3042477906331200065,3225053582665126467,8898397724398152249,48683568119844460425,16043399873797942888,2005371737773633678,2004304727297095617,22959])
def p7 : Array Entry := [n53,n52,n51,n50,n49,n48].toArray
def n47 := entry 6 1 [240,3840,61440,139810,279620,559240,983280,986880] p7 (codes [9096804053743636073,24861918485101940,25146201776406186025,53110235088063871,517201])
def n46 := entry 6 1 [240,193058,282436,559240,983040] p7 (codes [28801269350403913,25856560327544950601,69645169880690529,105794812399931237,54411510753977020233,1590637797611026757,26413176436363129,25698842696011665,69239152039784365,34653266490249109,53653870615007145,14934207609])
def n45 := entry 6 1 [240,3840,193058,279620,559240,983040,1045026] p7 (codes [3712483772429052528,28208004569534132451,6875505786017803330,33788423546832694069,16585955981237512251,59705978058785369582,53690140512580480375,35621796042730262058,25853784758829002475,59066753365437129,17641857912577264449,29089952787407433607,914265])
def n44 := entry 6 1 [240,3840,193058,279620,456294,559240,983040] p7 (codes [8711949362905764464,440750064855919248,34158216657021782065,167368101219759313,60840615864333021081,1861663427830607564,13615043051960749713,32617360773073122007,16603734933778164,73655749823737039681,3488450653170478366,54967792797374353554,117432058])
def n43 := entry 6 1 [240,3840,193058,193266,279620,559240,983040] p7 (codes [5792747602535060420,1114289220081770291,5787959876508995413,64673725376871052601,16287955606393292841,32958424337523859180,153410646500028147,72688742590431741225,14725485902784570,1807286906476418257,2447982170715074692,16067292517216760227,3583])
def n42 := entry 6 0 [240,3840,193058,279620,559240,855517,983040] p7 (codes [56416010095469022832,5362329298583415874,36535839907489087675,397369934340543103,128205137526500649,4362894691820604429,7287350441511266186,5882562881969454738,15123053691019251870,16851810301153692506,4569621112054349559,63])
def n41 := entry 6 1 [240,139810,282436,559240,983040,1044480] p7 (codes [115693257832664065,117931771165035497,1063934731491298305,76760397062564917,49761717782612765697,51635340451659135289,50019370119759833897,12877310007439993326,303311856386213569,50391442901789697,17725259205182843689,34653060331818105,12926203291637713705,26756341088504953,4916517299551071209,3009330839])
def n40 := entry 6 1 [240,139810,279620,559240,986880,1044480] p7 (codes [217558612616549297,29349373692760985,1063936870385013681,76760545507374005,56356425941636838321,2176231050974473409,1869134703725098005,1609702507918603357,45869396431826093761,392988983840815499,51191385986679796273,15069987907363787725,33872788760056781,420309281089868697,50488767954613149,63145113891472465])
def n39 := entry 6 1 [240,3840,139810,279620,559240,1000516,1044480] p7 (codes [17423886312787754608,48069292178571898224,34236443406116552170,14700389265545675640,56282582839830245739,45890772263179227721,29144373174645177,9434441835622897,12215632038224977,20935385640337762777,8038518444818606182,8479208347707002791])
def n38 := entry 6 1 [240,3840,139810,279620,559240,983280,1044480] p7 (codes [3652975965308347485,1211365726439694131,14574847194964467523,73310936570035850615,12067319552102200207,231787928968571433,3481111706088876145,6269076763148864192,5874854708570885496,4380913124276801123,58196604121631363028,31332000616806])
def n37 := entry 6 1 [240,3840,139810,279620,559240,983040,1044480,1045026] p7 (codes [8153884442773384563,51395879141113212784,8726595461791170963,7103527879012520])
def n36 := entry 6 1 [240,139810,193058,282436,559240,983040] p7 (codes [7594074572572724225,35677062157462553,534804469898890241,34411540437514283817,33773231299372739009,8197310635486217282,49761715598106307369,48598109108588943,1555081512095421817,99095362187690116,6828233750349024041,1619901378133948168,49761843169680436554,54091354401871255320,66239170295745589,1002217684864396289])
def n35 := entry 6 1 [240,139810,193058,279620,559240,983040,986880] p7 (codes [50951561874087478448,69015653506952257002,6031056674730037486,7424809227284326969,1194187748023121379,11199193404230753,13142870771993686605,12728977067748337858,66384918094156802713,14999958307147457295,501892922340708046,51916702083737])
def n34 := entry 6 1 [240,139810,193058,279620,282436,559240,983040] p7 (codes [110308731368061872,4280256739808201993,68979904340805008840,24125286628155093196,49221347517409212633,1037049838091514249,3016804649766375797,59236151125816531736,103498445216127302,25484491747328461277,16410257609202296607,8069869611456377759])
def n33 := entry 6 1 [240,3840,193058,279620,559240,983040,991778] p7 (codes [34847770290208920176,17024318486436080848,1853984159717516663,134728952626981337,139273652692543841,54132306739581430237,24565193994441339757,25901880761384474268,6139193279783709906,17742367343282328246,59166666419213596264,53976059158460097000,29256498])
def n32 := entry 6 1 [240,3840,139810,279620,559240,983040,1045026] p7 (codes [4355971578195421808,2488088120723877232,194522215563517794,28946438317263235745,17409159800925819,54132306739581430237,66060604495154129561,51165556234791422425,25600182925397666457,35340644200341118350,25838226312908369799])
def n31 := entry 6 1 [240,3840,139810,193058,279620,559240,983040,1045026] p7 (codes [25925758901993106963,13382336085118832,27532221629240339697,14550987550195798834])
def n30 := entry 6 1 [240,3840,139810,193058,279620,456294,559240,983040] p7 (codes [107426023154019859,8246471265495281513,18324888620916279932,1116931561809016])
def n29 := entry 6 0 [240,3840,193058,279620,559240,908765,983040] p7 (codes [14104002523801603696,5362380421042269250,36608460638311514299,94275934004288127,256410286047997969,4364029390739704845,13054138622675391242,511319756095226063,27471594095694160655,9221112416113393647])
def n28 := entry 6 1 [240,3840,193058,279620,559240,983040,1044480] p7 (codes [464063770088521328,4976176237193818339,192900435962879842,1291655976788372085,49133969336863936064,48915699900842877921,3126658191293850593,38643473731142106466,24816075353292825681,1890136107693992649,17560793119284593625,29089952786413383559,913113])
def n27 := entry 6 1 [240,3840,193058,279620,559352,983040] p7 (codes [7553127812344491657,71360720365423881,1676730633554374281,603997905143777321,39494515014930770949,53689931327307351586,70970287542266016554,107534480618213534,52823237152705957,12904577788792907817,13523662883649114818,25698623652677673,13225751933446977,8871194688680642601,53653565672328241,14934206505])
def n26 := entry 6 1 [240,3840,139810,279620,559352,983040,1044480] p7 (codes [2977339264179531961,2415882775783095411,191140240851586125,25130125795306709953,379474301776863115,48571876941685426985,53881209407277715681,3153297229312280631,2937736513431722371,60989458110394642882,26029995473464391806,22])
def n25 := entry 6 1 [240,3840,139810,193058,279620,559352,983040] p7 (codes [47639017528723139233,47635721948330802291,1657521686542821849,613802498972876872,63797275876387489,69636826346263337,54132306739581954521,63121440275991001,36536650758236335753,13635677849789741882,54176265531057558119,64269170068866999394,3583])
def n24 := entry 6 1 [240,3840,61440,139810,282436,559352,983040] p7 (codes [35791473540313829,902183070046331877,75490212119857408,9096797400168518389,1562056520148607375,54105090541996336093,6071638866673261943,54137465665113893457,27850104998237318438,789802032405867456,8450863541389551012,60125213946])
def n23 := entry 6 1 [240,3840,61440,139810,279620,559352,699130,983040] p7 (codes [17748298102764443923,11521761880173938733,10057239801572676838,548412283950])
def n22 := entry 6 1 [240,3840,193058,279620,324676,559240,983040] p7 (codes [8711949363610407536,5252058005477633392,27519929746615983594,4563177821470632535,2976297491490501519,136624921641201393,1694122908207320545,98926458119228132,51482714983174857729,23558071971506765970,6393894387859834297,128310885554764151,15761464084877009])
def n21 := entry 6 1 [240,3840,140018,193058,279620,559240,983040] p7 (codes [59553629293472265156,17829577122913987321,6031188891003278197,6711272685037334305,8877325822747397674,54460168590392991198,12607657819591895,19974726140229609513,25582778307428864290,30513321571720202079,39166723377280657015,16067292517216760227,3583])
def n20 := entry 6 1 [240,3840,61680,193058,279620,559240,983040] p7 (codes [5752215207685272516,2416050039131791795,52884345881751236,285198716652695045,59886257270080040477,29264589708778663628,12428565774935453500,58901942831482155,1817103346289200585,50650273150800096388,1559475541521287287,54943188191389262607,229359])
def n19 := entry 6 1 [240,3840,193058,279620,559240,838860,983040] p7 (codes [464147925816562288,56328340759806529763,361742855367944719,4219964169100161189,19585211618813799221,32773508295832023772,49072967315301246067,6995011678108420909,10323777602318906760,4888522945210667723,12332925368471865119,1062476349757466783])
def n18 := entry 6 1 [240,3840,139810,193058,279620,559240,838860,983040] p7 (codes [7041585748249374227,19977016069640532607,15171940781567063185,2297956040253914390])
def n17 := entry 6 1 [240,3840,193058,279620,419430,559240,983040] p7 (codes [8711949366932296304,24575077769709579472,30448503185206471914,219010539046952827,6975132662176412533,3355635143430810460,26431790518849066,1740875217365666485,6810016939315743496,15976412299973223,6143912372996437137,2927167170054039386,15761464084878161])
def n16 := entry 6 1 [240,3840,139810,193058,279620,419430,559240,983040] p7 (codes [107426023122628115,66380060028474223409,4064070082255360167,4363013959587])
def n15 := entry 6 1 [240,3840,139810,279620,282436,559240,983040,1044480] p7 (codes [59417565192927440240,944782796135396808,126722781421565391,6813132169127973073,23023])
def n14 := entry 6 1 [240,3840,139810,193058,279620,559240,983040,1044480] p7 (codes [26682363639391350291,26664655378054616004,12332417327349669988,6139045228910628802,55507612419875])
def n13 := entry 6 1 [240,3840,139810,193058,279620,324676,559240,983040] p7 (codes [3409638807236668947,1713140867329749631,92879134420054026,11766209542015406417,272688369582])
def n12 := entry 6 1 [240,3840,61440,139810,279620,559352,699050,983040] p7 (codes [99722103666481427,466266454813304117,15107831273341946457,4244649010702926214,548412212161])
def p8 : Array Entry := [n47,n46,n45,n44,n43,n42,n41,n40,n39,n38,n37,n36,n35,n34,n33,n32,n31,n30,n29,n28,n27,n26,n25,n24,n23,n22,n21,n20,n19,n18,n17,n16,n15,n14,n13,n12].toArray
def n11 := entry 7 1 [240,3840,193058,279620,559240,983040] p8 (codes [29717160589133873,71311241486534705,1447047108936804393,8553142217383916394,27082970597079460334,49871860526187455793,6455101676703070557,34816062419736873,49817812933149304105,48736803452908284,795330164680243541,26413176436365577,25698527015917841,24422034815678705,1558516194219944793,4011904576804476584,28484])
def n10 := entry 7 1 [240,3840,139810,279620,559240,983040,1044480] p8 (codes [116667639725951409,184799532654789721,69657058341240079441,1063933958397182913,76760269824156613,67706262404974208081,66229035124093630809,1289296251704223953,16219276465541395882,2065158845465608686,52822867785515981,47097717905290372041,1551657633618995341,1396305433273566921,12464030330584705156,49317686778348920,51186667483142912553,30205699939932161105,33855234960278609,32223597896769004633,50488066800936025])
def n9 := entry 7 1 [240,3840,139810,193058,279620,559240,983040] p8 (codes [8422431252566903457,56667936655836073,69657058341233879705,534012819614288345,34094036663639964465,33767320324704528833,8359333569443292226,45116204166919371473,65228259599971901839,8112158077375191865,41737165394381257,8053947855512746489,521337705214549532,773061281385105193,18625209216774592,8368388073126963865,35601418593324050200,407942617006933069,8182219089057729177,34969520468265548665,27470454100417819608,14934206945])
def n8 := entry 7 1 [240,3840,61440,139810,279620,559352,983040] p8 (codes [7511750809011856321,225682184363172853,69655026623926756337,1517853992425333989,2416095801516059193,40178482372065864229,46033811034122516514,24991927223361611545,34816371657378129,41387327322683253893,47434981684310780,805463676157246141,48863300505363424385,53180716463323556902,2115751285701234263,64594165632860620461,19396759417702410785,3143562310972367857,2471324689108027941,529913222762447861,1002217578563953781])
def n7 := entry 7 1 [240,3840,61440,139810,279620,559240,983280] p8 (codes [4611686018367071169,87725486557364223,9113618204704892841,70472058910638173071,18292717059170053118,1407546853807257999,35523901725473070948,16113662492169620478,4979156993919374844,5666209562722408159,18292574932057294047,574265207140832422,44465014383562008273,1141451811449212804,40348355431752705765,15659656782544730])
def n6 := entry 7 1 [240,3840,61440,139810,279620,559240,983040,991778] p8 (codes [3468627447747269232,133655534113430643,846329458073758137,47490993177195981285,4272525117172881805,8292107177407621578,59705958679288864238,41260262439656867191,22397925553032746,54137465665151444233,797565602414275878,433199784444667849,196490281804277189,34920003916352924553,43386052128759018600,10481546898235625960,466309927])
def n5 := entry 7 1 [240,3840,61440,139810,279620,559240,983040,983280] p8 (codes [655132081249215581,23386212592913901789,69446927050888537025,4315986808107475422,12498444060032410561,11867368023549180,65433329757304752965,201364038239025565,71284684835963415001,66409062571713023732,12875827199517932232,933833665408675986,734356830518510529,10310894906278542947,64558944728370039342,122211380643287])
def n4 := entry 7 1 [240,3840,61440,139810,279620,419430,559240,983040] p8 (codes [3713187470845137520,67365943567238371,1054665586907244001,8527316911488771417,44089596679828844283,32661117814244463103,34348677793661871695,29853007976709257523,34392670258927639927,39346314869000518681,12951512582342851862,43511835555873436370,683535631521132495,8476624019586735267,182943516029502857,15761464084874657])
def n3 := entry 7 1 [240,3840,61440,139810,193058,279620,559240,983040] p8 (codes [73300651383270057584,27338336151768688,2576488663500014553,17024318486421806570,73635706398040202615,12258530837028653711,10558431006207528796,29261211214418407116,325141776996953916,8638503392760964097,118583974814830062,69309281402800610265,29986136537604460690,54060469828299801553,10608052049296377021,16901727040222240804,60125213946])
def n2 := entry 7 1 [240,3840,61440,139810,140018,279620,559240,983040] p8 (codes [143165361077523396,112629994586794181,48413394334606240001,8523787001789148226,19486113399500696085,127582697670739715,46484309675706457,2180272990886135085,26343968495261981450,12725263951958426721,32445225516926934484,19388740534048392673,2225309074183350111,7227036543608178033,15005596061832718713,54943188191389262607,229359])
def n1 := entry 7 1 [240,3840,4080,61440,139810,279620,559240,983040] p8 (codes [23450213594280429168,1207886274875377864,5281296300789056405,177715865992209633,733900619574053029,20778888014184527,11769557807248161613,45870363769250999780,139081659841602923,26684636078784660637,2880445250122188567,54137465665113892833,1009954140383751462,4888254402896405706,16067292517216760227,3583])
def n0 := entry 7 0 [240,3840,61440,139810,279620,489335,559240,983040] p8 (codes [9778913558847966832,644094607893969787,22963544152357692233,15246373173362402193,1535436541776998004,16098932434510841,1309084165913281617,20269125718444772,60392861397669955625,2616988535132161109,72698552068245617700,8934170903426011519,8476382528177034920,137374296914])
def p9 : Array Entry := [n11,n10,n9,n8,n7,n6,n5,n4,n3,n2,n1,n0].toArray
def root := entry 8 1 [240,3840,61440,139810,279620,559240,983040] p9 (codes [29329582407942973,228809201304599001,69623347599383192345,1271281791980911029,34070705481289217514,27082627549452934638,66084808162222782861,1280402139375745253,33221601620076036993,32382668340578316,8052905501037574389,512206776542009948,1035926235585272105,50900154554595358961,105570939825101225,128016518298786221,64578964130038749489,38678675075541940593,64710056144594778,17448928980276913005,53652202020215101,14934210885])

end TriZipValue


namespace Zero3071

open OneNotParam.Projection124760
open TriNodes CounterCore

def area : Nat := 3505562324211
def coords : List Nat := [40,37,41,36,10,7,11,6,22,19,23,18,28,25,29,24,4,1,5,0]
def wires : List Nat := [240,3840,61440,139810,279620,559240,983040]
def pairs : List (Nat × Nat) := [(5,1),(9,1),(14,2),(5,4),(6,4),(11,8),(17,1)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zero : Case 4398046511103 14514288807 Counters3071.wide.toFinset := by
  intro k hk t ht h
  have a : area &&& 4398046511103 = area := by decide
  have ny : 14514288807 &&& area ≠ 0 := by decide
  have nn : 14514288807 &&& area ≠ area := by decide
  obtain ⟨q,u,pay,cu,sol⟩ := h.const a ny nn
  have paid : (Counters3071.wide.toFinset.filter (Cst area)).card = 4 := by decide +kernel
  have pm : pack coords area = M := by decide +kernel
  have pt : pack coords (14514288807 &&& area) = T := by decide +kernel
  have raw := TwinRow.repack coords sol
  rw [pm,pt] at raw
  have includeW : ∀ w ∈ Counters3071.wide.toFinset,
      pack coords (w &&& area) = 0 ∨ pack coords (w &&& area) = M ∨ pack coords (w &&& area) ∈ wires := by decide +kernel
  have small : Sol Z0 M T q u (C M (wires.toFinset : Set Nat)) := by
    apply raw.mono le_rfl le_rfl
    rintro _ ⟨w,hw,rfl⟩
    rcases hw with ⟨v,hv,rfl⟩ | hw
    · rcases includeW v hv with hz | ho | hs
      · exact Or.inr (Or.inl hz)
      · exact Or.inr (Or.inr ho)
      · exact Or.inl (List.mem_toFinset.mpr hs)
    · rcases hw with rfl | hw
      · exact Or.inr (Or.inl (pack_zero coords))
      · have eq : w = area := hw
        exact Or.inr (Or.inr (eq ▸ pm))
  apply rootCases (cap := 9) M T wires pairs (by omega) (by omega)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) small
  have complete : wires.sublists.filter (fun l => pairs.all (fun p => l.any (fun w => w.testBit p.1 != w.testBit p.2))) = [wires] := by decide +kernel
  intro l hl
  rw [complete,List.mem_singleton] at hl
  subst l
  exact TriZipValue.root.lower

end Zero3071


namespace Closed3071

theorem close : RootGlue.obligation 3071 := by
  apply Counters3071.close
  intro b hb
  have eq : b.val = 0 := by simpa [Counters3071.exceptions] using hb
  rw [eq]
  exact Zero3071.zero

end Closed3071

namespace Q2_2_6_1_1_3
open CreditWords CounterCore ChainWide
def bank := [pword 24 20,pword 25 20]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : goodBank 2 2 3 bank = true := FastStream.checked (by decide +kernel)
def m : Machine := ⟨2,2,3,bank,checked⟩
end Q2_2_6_1_1_3

namespace Q2_3_10_1_2_4
open CreditWords CounterCore ChainWide
end Q2_3_10_1_2_4

namespace Q3_3_142_2_2_6
open CreditWords CounterCore ChainWide
def bank := [pword 65473 135300,pword 63488 405900,pword 1984 1353000,pword 2031616 1623600]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : goodBank 4 5 6 bank = true := K3_3_142_2_2_6.checked
def m : Machine := ⟨4,5,6,bank,checked⟩
end Q3_3_142_2_2_6

namespace Q3_4_1086_2_3_8
open CreditWords CounterCore ChainWide
def bank := [pword 135291477888 4363141380,pword 2146959360 13089424140,pword 135325024129 34905131040,pword 516096 78536544840,pword 135291469824 122167958640]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : goodBank 6 6 8 bank = true := FastStream.checked (by decide +kernel)
def m : Machine := ⟨6,6,8,bank,checked⟩
end Q3_4_1086_2_3_8

namespace Q3_4_1336_2_3_8
open CreditWords CounterCore ChainWide
def bank := [pword 68182605824 6493178904,pword 4194048 12986357808,pword 4161536 18397340228,pword 68719476481 43287859360,pword 68715282432 51945431232]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : goodBank 5 7 8 bank = true := FastStream.checked (by decide +kernel)
def m : Machine := ⟨5,7,8,bank,checked⟩
end Q3_4_1336_2_3_8

namespace Q3_4_2419_3_3_7
open CreditWords CounterCore ChainWide
end Q3_4_2419_3_3_7

namespace Q4_4_34606_3_3_9
open CreditWords CounterCore ChainWide
def bank := [pword 8556380160 2025524839466146844,pword 144115179485921280 2314885530818453536,pword 36749372959376670720 3472328296227680304,pword 36892927387932556801 9259542123273814144,pword 143552238122565120 19097805629252241672,pword 36749372959343247360 32408397431458349504]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : goodBank 8 8 9 bank = true := FastStream.checked (by decide +kernel)
def m : Machine := ⟨8,8,9,bank,checked⟩
end Q4_4_34606_3_3_9

namespace Q4_4_43134_3_3_8
open CreditWords CounterCore ChainWide
def bank := [pword 8796088827904 290499906672591364,pword 18303745989451677696 290499906672591364,pword 18303754717357932289 1161999626690365456,pword 1117103813820416 4066998693416279096,pword 8727373577984 11619996266903654560,pword 18445618173802708992 13943995520284385472]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : goodBank 9 7 8 bank = true := FastStream.checked (by decide +kernel)
def m : Machine := ⟨9,7,8,bank,checked⟩
end Q4_4_43134_3_3_8

namespace Q4_4_51822_3_3_8
open CreditWords CounterCore ChainWide
def bank := [pword 18303745989451677696 580999813345182728,pword 68715282432 871499720017774092,pword 142989356351651584 2323999253380730912,pword 1125831187365888 3485998880071096368,pword 18446735345803329281 9295997013522923648,pword 18445618173802708992 13943995520284385472]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : goodBank 9 7 8 bank = true := FastStream.checked (by decide +kernel)
def m : Machine := ⟨9,7,8,bank,checked⟩
end Q4_4_51822_3_3_8

namespace Credit3578
open CreditWords CreditStart CounterCore
open OneNotParam.Table124760 OneNotParam.Projection124760 PaidStep
def bank := pool 14 11 [98416,337928,394112,1085698,3673088,8389793,18874948,29372416]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem close (excluded : ¬ live bopP uopP M60 12 true bank.toFinset) :
    RootGlue.obligation 3578 :=
  original (m := 51266718703) (cap := 12) (ys := [0,1,2,5,33,30,32,18,19,20,24,29,7,11]) (ns := [3,31,35,21,23,27,25,26,9,6,8]) (xs := bank)
    (by decide +kernel) (noBuild (by decide +kernel) (by decide +kernel) excluded)
end Credit3578

namespace Prime3578
open SemanticStart CreditWords
def bank := Credit3578.bank
def book : List View := [⟨packed 14 11 3786846,[22,33,11,44,66,121],[324,326,325,329,331,330],ordinary Q3_4_1086_2_3_8.m (by decide +kernel)⟩,
⟨packed 14 11 33084535,[0,22,11,110,44,55,66,132],[324,329,331,330,325,332,333,334],ordinary Q4_4_34606_3_3_9.m (by decide +kernel)⟩,
⟨packed 14 11 2083098,[44,11,88,33,121],[324,327,329,330,325,328,326],ordinary Q3_4_1336_2_3_8.m (by decide +kernel)⟩,
⟨packed 14 11 508186,[11,33,44,88],[324,325,326,327,328],ordinary Q3_3_142_2_2_6.m (by decide +kernel)⟩,
⟨packed 14 11 33456015,[22,99,0,77,110,11,88,132,33,121,143],[324,327,329,332,331,334,333,330,328],Solve898864.model⟩,
⟨packed 14 11 13000841,[0,33,77,143],[324,327,328,332,333],ordinary Q3_3_278_2_2_5.m (by decide +kernel)⟩,
⟨packed 14 11 21389836,[22,33,99,143],[324,327,328,332,334],ordinary Q3_3_278_2_2_5.m (by decide +kernel)⟩,
⟨packed 14 11 32074877,[0,22,33,44,55,66,143,110,121],[324,326,332,333,334,329,331],ordinary Q4_4_43134_3_3_8.m (by decide +kernel)⟩,
⟨packed 14 11 81944,[33,44],[324,326],ordinary Q2_2_6_1_1_3.m (by decide +kernel)⟩,
⟨packed 14 11 3033612,[22,33,99,121],[324,327,328,329,331],ordinary Q3_3_278_2_2_5.m (by decide +kernel)⟩,
⟨packed 14 11 25066254,[11,33,22,121,132,143,88,99],[324,329,330,331,332,334,327,328],ordinary Q4_4_42574_3_3_8.m (by decide +kernel)⟩,
⟨packed 14 11 14581131,[0,11,33,77,88,110,121,132,143],[324,327,328,329,330,332,333],ordinary Q4_4_51822_3_3_8.m (by decide +kernel)⟩]
def fund := credits book
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem validity : EmitCredit.Valid true bank fund := ready (by decide +kernel)
end Prime3578

namespace DenseTools

open SparseIndex LayerCredit SemanticStart
open CreditWords

inductive Mode where
  | cut (v : View)
  | paid
  | plain
  | down

def check (a b k : Nat) (s : State) : Mode → Bool
  | .cut v => decide (HybridTools.Good k s v)
  | .paid => !EmitCredit.scan a b k s.flag s.bank s.credits
  | .plain => !FastStream.scan a b k s.flag s.bank
  | .down => true

def test (a b k : Nat) (s : Nat → State) : Nat → List Mode → Bool
  | _,[] => true
  | i,x::xs => check a b k (s i) x && test a b k s (i+1) xs

def pending : Nat → List Mode → List Nat
  | _,[] => []
  | i,.down::xs => i::pending (i+1) xs
  | i,_::xs => pending (i+1) xs

def Need (k : Nat) (s : Nat → State) : List Nat → Prop
  | [] => True
  | i::xs => point k (s i) ∧ Need k s xs

theorem part (a b k : Nat) (get : Nat → State) (i : Nat) (xs : List Mode)
    (h : test a b k get i xs = true) (more : Need k get (pending i xs)) :
    range k get i (i+xs.length) := by
  induction xs generalizing i with
  | nil =>
    intro j l r
    simp at r
    omega
  | cons x xs ih =>
    simp only [test,Bool.and_eq_true] at h
    have first : point k (get i) := by
      cases x with
      | cut v => exact HybridTools.excluded v (of_decide_eq_true h.1)
      | down => exact more.1
      | paid => exact HybridTools.paid a b k _ (by simpa [check] using h.1)
      | plain => exact HybridTools.bare a b k _ (by simpa [check] using h.1)
    have small : Need k get (pending (i+1) xs) := by cases x <;> first | exact more | exact more.2
    intro j lo hi
    by_cases eq : j=i
    · exact eq ▸ first
    · apply ih _ h.2 small j (by omega)
      simp at hi
      omega

theorem atPoint {k i : Nat} {s : Nat → State} (v : range k s i (i+1)) : point k (s i) :=
  v i (by omega) (by omega)

def model (a b k : Nat) (small : List Nat) (cert : FastStream.verify a b k (pool a b small) = true)
    (nd : (pool a b small).Nodup) : Model :=
  ordinary (⟨a,b,k,pool a b small,FastStream.checked cert⟩ : CounterCore.Machine) nd

def area (xs : List Nat) := xs.foldl (fun n j => n ||| (1 <<< j)) 0

def chart (ys ns : List Nat) (v : Model) : Mode :=
  .cut ⟨packed 14 11 (area ys ||| (area ns <<< 14)),ys.map (fun j => 11*j),ns.map (fun j => 324+j),v⟩

def decode (d stride n : Nat) : List Nat :=
  (List.range (n.log2 / stride + 1)).map fun j =>
    let i := (n >>> (stride*j)) % (1 <<< stride)
    (d >>> (25*(i-1))) % (1 <<< 25)

end DenseTools

namespace Dense3578
open SparseIndex LayerCredit DenseTools
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def m1 := model 5 6 8 [194,660,776,1040,1757] (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def m2 := model 5 7 8 [196,658,2121,3088,3864] (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def m3 := model 4 4 7 [74,100,136,169] (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def m4 := model 7 5 8 [296,592,774,2645,3168] (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def m5 := model 5 3 7 [70,88,144,149] (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def m6 := model 6 6 8 [134,549,2200,3104,3888] (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def m9 := model 7 6 8 [530,1029,2852,5176,6208,7288] (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def m11 := model 4 4 7 [69,134,136,238] (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def m13 := model 4 6 7 [170,549,776,972] (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def m14 := model 6 6 8 [146,424,1449,2308,3632] (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def m16 := model 5 8 8 [330,3141,5640,6160,6548] (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def m17 := model 5 8 8 [1541,2186,4872,7184,7380] (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def m19 := model 4 6 7 [41,354,580,904,972] (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def m21 := model 4 6 7 [41,322,612,904,1004] (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def m23 := model 3 3 5 [22,36,53] (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def m24 := model 3 5 6 [81,132,146,228] (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def m26 := model 4 6 7 [293,546,588,904] (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def m28 := model 8 7 8 [664,2117,4614,23600,24768,28896] (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def m29 := model 5 3 6 [70,88,144,149] (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def m30 := model 3 5 6 [37,130,196,246] (by decide +kernel) (by decide +kernel)
def dictionary := SparseCode.table 60 [1008817655513186416,412371871573541248,76001542294106177,139615543157179624,288271096644241532,472050096842835185,688190138026140709,740948366732576907,175309472001506335,703962546783720035,918151990185588,482873519487676428,35517802194894877]
def make (words price : Nat) := SparsePick.mk 14 11 [3786846,33084535,2083098,508186,33456015,13000841,21389836,32074877,81944,3033612,25066254,14581131] (decode dictionary 5 words) price
def v12 (_ : Nat) : State := ⟨true,Prime3578.bank,Prime3578.fund⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def xs11 := [make 947452612706 337314061938993,make 29608874082 337314061939507,make 29641379938 337314061939505,make 947450450017 299931203326289,make 947450482753 299931203326291,make 947453661249 299793764381011,make 947451563073 299931203334449,make 30318450052161 299931203334449,make 947551079489 302130226590515,make 950671641665 335115575423793,make 981810154561 299931203334963,make 952819125313 334977599599409,make 1050529631297 299930666464051]
def v11 (i : Nat) : State := (xs11[i]?).getD ⟨false,[],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def xs10 := [make 29608875139 299930666455345,make 29608876162 299930666455347,make 29608975490 299793227510067,make 29610122370 302129687613747,make 29608909922 299930666463505,make 947485118562 299930666463505,make 947591024738 302129689710865,make 29709537378 335115038552849,make 30682615906 299930666464019,make 29613264994 302129152848145,make 947624579170 302129152848145,make 29776646242 334977062728465,make 32830099554 299930129593107,make 29877309538 337313524937489,make 29641380995 299930666455343,make 29641382018 299930666455345,make 29641481346 299793227510065,make 29682441346 334977566036273,make 29641415778 299930666463503,make 948525305954 299930666463503,make 29644525666 302129689719569,make 951985606754 335115038544143,make 30715121762 299930666464017,make 29842706530 334977062727951,make 955206832226 334977062727951,make 32862605410 299930129593105,make 29883600994 337313524937489,make 947452614786 299930666454833,make 947451566145 262547807850289,make 29610973249 264746831106355,make 29708490817 297732179939633,make 30681569345 262547807850803,make 947454709825 262410368896817,make 952819191873 297594204115249,make 1050529697857 262547270979891,make 947452645474 299930666462991,make 950672788545 297732179947791,make 981811301441 262547807858961,make 952820173889 297594204123407,make 953892867137 297594204123407,make 1084889369665 262547270988049,make 981812351074 299930666463505,make 30681568353 262547807850801,make 981813399617 262410368905523,make 1027113979969 262547772199219,make 987178863681 297594204123921]
def v10 (i : Nat) : State := (xs10[i]?).getD ⟨false,[],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b10_0 : range 10 v10 0 5 := part 14 11 10 v10 0 [chart [3,5,1,11,8] [0,2,1,5,6,4] m1,.paid,chart [1,3,5,8,11] [0,1,2,3,4,5,6] m2,.paid,chart [1,3,5,11] [0,1,2,6] m3] (by decide +kernel) (True.intro)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b10_5 : range 10 v10 5 10 := part 14 11 10 v10 5 [.paid,chart [3,2,11,5,6,10,1] [0,5,7,2,6,1] m9,chart [2,5,6,3,1,13,12] [0,2,1,8,10] m4,.paid,chart [2,10,6,11] [0,5,7,2] m11] (by decide +kernel) (True.intro)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b10_10 : range 10 v10 10 15 := part 14 11 10 v10 10 [.paid,chart [2,5,6,3,11] [0,2,7] m5,chart [1,5,12,10] [0,1,8,9,5,6] m13,chart [2,3,1,6,11,10] [0,2,1,5,7,6] m14,chart [3,6,1,11,8] [0,2,1,5,6,4] m1] (by decide +kernel) (True.intro)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b10_15 : range 10 v10 15 20 := part 14 11 10 v10 15 [chart [6,3,9,11,8] [0,2,3,4,5,7,1,6] m16,chart [6,3,9,11] [0,2,3,4,5,7] m13,chart [1,3,8,11,9] [0,3,4,5,6,1,2,7] m17,chart [1,3,6,11] [0,1,2,6] m3,chart [3,6,1,11] [0,2,1,5,7,6] m19] (by decide +kernel) (True.intro)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b10_20 : range 10 v10 20 25 := part 14 11 10 v10 20 [chart [0,6,5,3,1,13,12] [0,2,1,8,9] m4,.paid,.paid,chart [3,1,6,11] [0,2,1,7,6,7] m21,chart [3,1,6,11] [0,2,1,5,6,7] m21] (by decide +kernel) (True.intro)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b10_25 : range 10 v10 25 30 := part 14 11 10 v10 25 [chart [0,6,5,1,12,10] [0,1,8,9,5,6] m6,.paid,chart [4,3,11] [0,2,5] m23,chart [3,4,8] [0,2,3,4,1] m24,chart [0,4,5,3,8,13,12] [0,2,1,8,9] m4] (by decide +kernel) (True.intro)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b10_30 : range 10 v10 30 35 := part 14 11 10 v10 30 [chart [2,4,6,3,9,13,12] [0,2,1,8,10] m4,chart [3,4,13,12] [0,2,8,3,4,1] m26,chart [3,4,8] [0,2,3,4,1] m24,chart [3,4,8] [0,2,3,4,1] m24,chart [3,4,8] [0,2,3,4,1] m24] (by decide +kernel) (True.intro)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b10_35 : range 10 v10 35 40 := part 14 11 10 v10 35 [chart [4,3,11] [0,2,5] m23,chart [2,4,6,3,1,13,12] [0,2,1,8,10] m4,chart [0,4,5,3,13,12,10,11] [0,2,8,9,1,5,6] m28,chart [2,4,6,3,11] [0,2,7] m29,chart [2,4,6,3,11] [0,2,7] m29] (by decide +kernel) (True.intro)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b10_40 : range 10 v10 40 45 := part 14 11 10 v10 40 [chart [0,12,10] [0,8,9,5,6] m30,chart [4,3,11] [0,2,5] m23,chart [3,4,13,11,8] [0,2,1,5,6,4] m1,chart [3,9,11] [0,3,4,5,7] m30,chart [3,9,13] [0,3,4,8,10] m30] (by decide +kernel) (True.intro)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b10_45 : range 10 v10 45 46 := part 14 11 10 v10 45 [chart [2,4,6,3,11] [0,2,7] m29] (by decide +kernel) (True.intro)
theorem h10 : range 10 v10 0 46 := (join (join (join b10_0 b10_5) (join b10_10 (join b10_15 b10_20))) (join (join b10_25 b10_30) (join b10_35 (join b10_40 b10_45))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g11_1 : range 11 v11 1 2 := move 14 11 (len := 1) h10 [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g11_2 : range 11 v11 2 3 := move 14 11 (len := 1) h10 [14,15,16,17,18,19,20,21,22,23,24,25,26] (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g11_4 : range 11 v11 4 5 := move 14 11 (len := 1) h10 [27,1,15,28,29,30,31,32,33,34] (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g11_7 : range 11 v11 7 8 := move 14 11 (len := 1) h10 [35,5,19,28,32,36,37,38,39,40] (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g11_10 : range 11 v11 10 11 := move 14 11 (len := 1) h10 [41,8,22,42,31,43,44,37,45,40] (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b11_0 : range 11 v11 0 5 := part 14 11 11 v11 0 [chart [3,1,4,11] [0,2,1,5,6,5] m21,.down,.down,chart [3,4,1,11,8] [0,2,1,5,6,4] m1,.down] (by decide +kernel) (⟨atPoint g11_1,⟨atPoint g11_2,⟨atPoint g11_4,True.intro⟩⟩⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b11_5 : range 11 v11 5 10 := part 14 11 11 v11 5 [chart [1,3,4,8,11] [0,1,2,3,4,5,6] m2,chart [1,3,4,11] [0,1,2,6] m3,.down,chart [0,4,5,3,1,13,12] [0,2,1,8,9] m4,chart [2,4,6,3,1,13,12] [0,2,1,8,10] m4] (by decide +kernel) (⟨atPoint g11_7,True.intro⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b11_10 : range 11 v11 10 13 := part 14 11 11 v11 10 [.down,chart [2,4,6,3,11] [0,2,7] m5,chart [0,4,5,1,12,10] [0,1,8,9,5,6] m6] (by decide +kernel) (⟨atPoint g11_10,True.intro⟩)
theorem h11 : range 11 v11 0 13 := (join b11_0 (join b11_5 b11_10))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g12_0 : range 12 v12 0 1 := move 14 11 (len := 1) h11 [0,1,2,3,4,5,6,7,8,9,10,11,12] (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b12_0 : range 12 v12 0 1 := part 14 11 12 v12 0 [.down] (by decide +kernel) (⟨atPoint g12_0,True.intro⟩)
theorem h12 : range 12 v12 0 1 := b12_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem closed : RootGlue.obligation 3578 := Credit3578.close (fun h => h12 0 (by decide) (by decide) (by decide +kernel) Prime3578.validity h)
end Dense3578

namespace SM617aabb9d
open CreditWords CounterCore ChainWide
def bank := [pword 57344 18724,pword 1008 37448,pword 64512 37448,pword 896 56173]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : goodBank 5 3 6 bank = true := FastStream.checked (by decide +kernel)
def m : Machine := ⟨5,3,6,bank,checked⟩
end SM617aabb9d

namespace Sparse3834
open CreditWords CreditStart CounterCore
open OneNotParam.Table124760 OneNotParam.Projection124760 PaidStep
def bank := [pword 8589803520 1736164148113840152,pword 36749372959343247360 10127624197330734220,pword 2190433320960 16204198715729174752,pword 36893485948395847680 18519084246547628288,pword 2190433451520 19676527011956855056,pword 143552246678814720 32119036740106042813]
def book : List Chart := [
  ⟨packed 8 8 6431,[0,8,32,16,24],[328,324,327],SM617aabb9d.m⟩,
  ⟨packed 8 8 37555,[0,8,32,40,56],[328,325,331],SM617aabb9d.m⟩,
  ⟨packed 8 8 36783,[0,16,24,40,56,8],[325,324,326,327,331],SMf5f5610d9.m⟩,
  ⟨packed 8 8 37235,[0,8,32,40,48],[328,324,331],SM617aabb9d.m⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem validity : EmitCredit.Valid true bank (entries book) := by
  have v : valid M2 M60 1 bank.toFinset (entries book) := prepare (by decide +kernel)
  intro e he
  obtain ⟨h1,h2,h3,h4⟩ := v e he
  exact ⟨⟨h1,h2,h3⟩,h4⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem finish (excluded : ¬ live bopP uopP M60 10 true bank.toFinset) :
    RootGlue.obligation 3834 :=
  original (m := 50163878830) (cap := 10) (ys := [2,32,1,7,33,5,11,29]) (ns := [8,26,25,31,3,9,27,35]) (xs := bank)
    (by decide +kernel) (noBuild (by decide +kernel) (by decide +kernel) excluded)
end Sparse3834

namespace FastIndexP3834
open SparseIndex LayerCredit
def d := SparseCode.table 60 [578717018892533784,398142527351324928,899977170346479729,579847252546013161,644728194607908864,1047315512172265960,912536004796696737,1080211344191990494,674123742912246264,661993753987227567,792348756392451838,4093]
def v10 (_ : Nat) : State := ⟨true,Sparse3834.bank,CreditStart.entries Sparse3834.book⟩
def v9 (i : Nat) : State := nextState 8 8 4 6 6 d v10
  ((SparseCode.table 60 [243170361969209513,1147775455379129853,274070762209014884,285477176923205366] >>> (17*(i % 32))) % (1 <<< 17))
def v8 (i : Nat) : State := nextState 8 8 4 6 7 d v9
  (((if i < 32 then SparseCode.table 60 [1084400476218315013,293894723716136129,221700904834601336,421888209689271951,1064756042658211836,23358689767021335,917509272445438921,858776578919939711,644928595843591154,1103375712106673373,305962547954794474,4648476933311] else (if i < 64 then SparseCode.table 60 [1129722078087412027,226691495590020816,817232828068263290,858157108480008083,1064780086762759117,249767521760820077,420995956357946857,571673305564020455,800391022175424311,821037414052343343,666241807966639076,11520367197247] else SparseCode.table 60 [553268197733300525,71661433678395241,846372607600802431,807133968305])) >>> (22*(i % 32))) % (1 <<< 22))
def v7 (i : Nat) : State := nextState 8 8 4 6 8 d v8
  (((if i < 96 then (if i < 32 then SparseCode.table 60 [265716384883866815,1049110031610151161,42709086724975625,810955459837535452,1094306091739670468,737551036525441187,651397517439636400,774348924478721709,647211071018812047,302287868743400642,575389187374348951,426835026609376382,64081136349949196,250585508539357] else (if i < 64 then SparseCode.table 60 [716322964915157695,1055479518983371004,296883330893964353,487549483006552060,468308492381390316,179768796609769767,797821626281210289,818268024422571938,142636432958145695,890510938920618565,791607667504619183,1003577467570165470,128326185690734360,536165673066757] else SparseCode.table 60 [1148962616161049181,837654051225893561,585410716954373243,1137191503941465212,1058284475608335847,179109104666276357,946449263831716562,720332254668692925,719097244857387167,903390223184891848,575496454821686911,560043553258939630,208820883555089710,816840313502943])) else (if i < 128 then SparseCode.table 60 [338587918320400989,839308935356006897,873605775592355009,561854581924425588,792435724463048160,612092961127789447,1097319851449291699,872355133593130907,124514454037515927,358311448727736015,895364187645947574,426545610280091182,299465929018514240,1169242116945983] else (if i < 160 then SparseCode.table 60 [266879977441049371,557237470495580649,258870893033057569,816606949688452045,1064773209992554404,1026424161376646538,1107391790426601941,781759635267227579,124723515405850651,975832896438726616,537487992422575814,570116337900022390,514503812329495922,2044994820045195] else SparseCode.table 60 [132649409783577565,1136023397910565116,979466910740839888,1143384056600717997,1040294232632821488,899623570899384227,828203798036721047,781794957078797233,755262794978746541,32]))) >>> (26*(i % 32))) % (1 <<< 26))
set_option maxHeartbeats 0 in
theorem b7_0 : range 7 v7 0 17 := base (a := 8) (b := 8) (len := 17) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem b7_17 : range 7 v7 17 27 := base (a := 8) (b := 8) (len := 10) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem b7_27 : range 7 v7 27 31 := base (a := 8) (b := 8) (len := 4) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem b7_31 : range 7 v7 31 37 := base (a := 8) (b := 8) (len := 6) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem b7_37 : range 7 v7 37 51 := base (a := 8) (b := 8) (len := 14) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem b7_51 : range 7 v7 51 72 := base (a := 8) (b := 8) (len := 21) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem b7_72 : range 7 v7 72 81 := base (a := 8) (b := 8) (len := 9) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem b7_81 : range 7 v7 81 105 := base (a := 8) (b := 8) (len := 24) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem b7_105 : range 7 v7 105 160 := base (a := 8) (b := 8) (len := 55) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem b7_160 : range 7 v7 160 181 := base (a := 8) (b := 8) (len := 21) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem h7 : range 7 v7 0 181 := (join (join (join b7_0 b7_17) (join b7_27 (join b7_31 b7_37))) (join (join b7_51 b7_72) (join b7_81 (join b7_105 b7_160))))
set_option maxHeartbeats 0 in
theorem b8_0 : range 8 v8 0 7 := SparseFast.move 8 8 (len := 7) h7 (sequence [13,2,3,12,8,2,3,6,10,16,12,20,21,26,11] 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem b8_7 : range 8 v8 7 14 := SparseFast.move 8 8 (len := 7) h7 (sequence [13,42,26,15,30,46,58,72,11,90,3,32,48,74,3,98,34,50,62,78,94,1,86,88,102,7,36,52,64,80,90,104,110,112,114,3,38,54,82,92,98,116,1] 28) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem b8_14 : range 8 v8 14 21 := SparseFast.move 8 8 (len := 7) h7 (sequence [40,84,100,118,17,124,13,126,19,128,130,90,144,158,5,132,134,146,162,174,176,136,148,164,178,1] 61) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem b8_21 : range 8 v8 21 28 := SparseFast.move 8 8 (len := 7) h7 (sequence [150,166,152,168,180,1,124,9,150,1,126,7,166,9,128,190,200,130,192,202,194,204] 91) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem b8_28 : range 8 v8 28 35 := SparseFast.move 8 8 (len := 7) h7 (sequence [138,182,1,142,1,188,1,214,184,142,9,22,140,188,3,226,1,26,9,28,220,230,1,228,1,234,218,30,144,190,192,150,1,222,232,1,226,236,5,32,238,246,228,254,258] 107) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem b8_35 : range 8 v8 35 42 := SparseFast.move 8 8 (len := 7) h7 (sequence [38,242,248,234,256,258,7,264,0,2,260,1,4,6,262,266,264,268] 130) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem b8_42 : range 8 v8 42 49 := SparseFast.move 8 8 (len := 7) h7 (sequence [1,260,5,8,270,260,3,10,262,272,278,12,264,280,42,9,44,7] 135) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem b8_49 : range 8 v8 49 56 := SparseFast.move 8 8 (len := 7) h7 (sequence [46,282,236,5,48,238,292,300,304,284,294,54,242,296,302,304,288,298,1,270,280,14] 150) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem b8_56 : range 8 v8 56 63 := SparseFast.move 8 8 (len := 7) h7 (sequence [16,266,272,268,154,196,5,172,1,212,56,156,198,308,15,274,1,276,58,158,200,202,166,1,310,318,5,60,160,206,312,172,320,322,336,1,340,66,170,208,3,212,326,332,328,276,338,340] 154) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem b8_63 : range 8 v8 63 70 := SparseFast.move 8 8 (len := 7) h7 (sequence [70,7,18,72,282,236,5,74,238,348,356,360,76,286,350,20,82,278,242,268,352,280,358,360,290,354] 174) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem b8_70 : range 8 v8 70 74 := SparseFast.move 8 8 (len := 4) h7 (sequence [90,250,334,254,300,356,92,256,302,358,98,258,304,360] 181) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem h8 : range 8 v8 0 74 := (join (join (join b8_0 b8_7) (join b8_14 (join b8_21 b8_28))) (join (join b8_35 (join b8_42 b8_49)) (join b8_56 (join b8_63 b8_70))))
set_option maxHeartbeats 0 in
theorem b9_0 : range 9 v9 0 7 := SparseFast.move 8 8 (len := 7) h8 (sequence [45,30,7,42,3,10,32,46,13,0,11,2,72,9] 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem b9_7 : range 9 v9 7 14 := SparseFast.move 8 8 (len := 7) h8 (sequence [12,1,62,11,4,74,84,1,78,3,92,14,34,48,1,86,9,6,16,88,94,108,62,78,13,18,36,50,52,42,1,66,98,120,130,5,20,68,100,132,142,146,8,26,70,82,90,104,112,92,136,144,146] 47) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem h9 : range 9 v9 0 14 := (join b9_0 b9_7)
set_option maxHeartbeats 0 in
theorem b10_0 : range 10 v10 0 1 := SparseFast.move 8 8 (len := 1) h9 (sequence [27] 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem h10 : range 10 v10 0 1 := b10_0
theorem closed : RootGlue.obligation 3834 := Sparse3834.finish (fun run => h10 0 (by decide) (by decide) (by decide +kernel) Sparse3834.validity run)
end FastIndexP3834

namespace Sparse3962
open CreditWords CreditStart CounterCore
open OneNotParam.Table124760 OneNotParam.Projection124760 PaidStep
def bank := [pword 36892927387899002880 289360691352306692,pword 2199023124480 578721382704613384,pword 144112989052600320 3472328296227680304,pword 130560 10995706271387654296,pword 36749372959343247360 32408397431458349504,pword 8556380160 15914838024376868061]
def book : List Chart := [
  ⟨packed 8 8 42911,[0,56,16,24,32,8],[329,324,331,325,326],SM3fe46e011.m⟩,
  ⟨packed 8 8 8047,[0,40,48,16,24,8],[324,325,328,327,326],SMf5f5610d9.m⟩,
  ⟨packed 8 8 10979,[0,56,40,48,8],[325,329,327],SM0b169f18b.m⟩,
  ⟨packed 8 8 9879,[0,56,16,32,8],[325,329,326],SM0b169f18b.m⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem validity : EmitCredit.Valid true bank (entries book) := by
  have v : valid M2 M60 1 bank.toFinset (entries book) := prepare (by decide +kernel)
  intro e he
  obtain ⟨h1,h2,h3,h4⟩ := v e he
  exact ⟨⟨h1,h2,h3⟩,h4⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem finish (excluded : ¬ live bopP uopP M60 10 true bank.toFinset) :
    RootGlue.obligation 3962 :=
  original (m := 16357786575) (cap := 10) (ys := [1,7,0,24,30,2,32,33]) (ns := [25,31,6,8,26,3,9,27]) (xs := bank)
    (by decide +kernel) (noBuild (by decide +kernel) (by decide +kernel) excluded)
end Sparse3962

namespace FastIndexP3962
open SparseIndex LayerCredit
def d := SparseCode.table 60 [202662807874306128,360499078263488896,1017527765102940172,355191652807419073,566490211502546046,940686820162246281,933328079691743456,1134783542295646041,1007959602343378314,1047983]
def v10 (_ : Nat) : State := ⟨true,Sparse3962.bank,CreditStart.entries Sparse3962.book⟩
def v9 (i : Nat) : State := nextState 8 8 4 6 6 d v10
  ((SparseCode.table 60 [90044502399514807,1145567637107517309,869182701008579890,12419486] >>> (17*(i % 32))) % (1 <<< 17))
def v8 (i : Nat) : State := nextState 8 8 4 6 7 d v9
  (((if i < 32 then SparseCode.table 60 [1126586536985590207,539374875533003073,509971755426656502,430699697470721954,475488175022105748,13931541490738967,909483520068469883,1109174956877577865,758627192748611442,56570986415955131,251741767872097260,3773930797655] else SparseCode.table 60 [840049658109491903,868415912883954130,529143807875347614,430339328690708119,1063083136861595645,15585173015529315,1014348097778605371,282986322887024320,855581603727784154,571354129468554895,197499270895]) >>> (22*(i % 32))) % (1 <<< 22))
def v7 (i : Nat) : State := nextState 8 8 4 6 7 d v8
  (((if i < 64 then (if i < 32 then SparseCode.table 60 [793481984352580135,26765894152769551,658939220106537439,61799085566193850,793496629621324547,116730139965124943,832349936654342207,130202318376137115,605484536433539543,152438842474525135,793519098240809639,191315240894747219,50135139477975] else SparseCode.table 60 [793528369364711679,240285566295356103,793536486920518311,292650360947880851,891502562954509143,314610769923011595,682095134271454303,373418701435073693,682104556860136071,382718237001905530,767686554156595971,443516833886123499,116391691057923]) else (if i < 96 then SparseCode.table 60 [682129851467545567,512192060444243742,774480496905021591,674898762190043229,205929120286489567,699058470428637615,793653025965669123,722740028866689487,791407969721243935,769464325951732311,793663755399150079,796508192182106831,194320958291007] else (if i < 128 then SparseCode.table 60 [855602408803335135,833073552084171611,855614504808020799,905139946978819087,817348200251317133,945114756509392151,855632784189897695,960877355306712347,855637595862195085,977206341871730011,855640618210753591,977208540865101195,242976497925151] else SparseCode.table 60 [855656284875979767,1051517939145899627,15326175]))) >>> (24*(i % 32))) % (1 <<< 24))
set_option maxHeartbeats 0 in
theorem b7_0 : range 7 v7 0 13 := base (a := 8) (b := 8) (len := 13) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem b7_13 : range 7 v7 13 43 := base (a := 8) (b := 8) (len := 30) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem b7_43 : range 7 v7 43 92 := base (a := 8) (b := 8) (len := 49) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem b7_92 : range 7 v7 92 98 := base (a := 8) (b := 8) (len := 6) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem b7_98 : range 7 v7 98 121 := base (a := 8) (b := 8) (len := 23) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem b7_121 : range 7 v7 121 134 := base (a := 8) (b := 8) (len := 13) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem h7 : range 7 v7 0 134 := (join (join b7_0 (join b7_13 b7_43)) (join b7_92 (join b7_98 b7_121)))
set_option maxHeartbeats 0 in
theorem b8_0 : range 8 v8 0 5 := SparseFast.move 8 8 (len := 5) h7 (sequence [13,0,1,2,6,14,5,8,1] 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem b8_5 : range 8 v8 5 10 := SparseFast.move 8 8 (len := 5) h7 (sequence [10,16,1,4,1,20,22,1,24,17,0,5,46,1] 12) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem b8_10 : range 8 v8 10 15 := SparseFast.move 8 8 (len := 5) h7 (sequence [1,50,1,2,38,48,9,40,60,1,52,56,5,50,72,1] 28) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem b8_15 : range 8 v8 15 20 := SparseFast.move 8 8 (len := 5) h7 (sequence [46,74,1,4,1,68,70,7,54,58,76,1,78,80,5,10,46,1] 40) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem b8_20 : range 8 v8 20 25 := SparseFast.move 8 8 (len := 5) h7 (sequence [5,96,1,16,3,98,108,1,102,5,104,116,1] 51) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem b8_25 : range 8 v8 25 30 := SparseFast.move 8 8 (len := 5) h7 (sequence [118,1,112,114,24,5,106,120,122,124,6,14,38,48,96,5,8,98,10,132] 62) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem b8_30 : range 8 v8 30 35 := SparseFast.move 8 8 (len := 5) h7 (sequence [42,12,136,1,46,1,52,56,102,72,118,1,50,50] 69) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem b8_35 : range 8 v8 35 40 := SparseFast.move 8 8 (len := 5) h7 (sequence [104,142,1,54,58,106,1,78,124,144,15] 72) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem b8_40 : range 8 v8 40 45 := SparseFast.move 8 8 (len := 5) h7 (sequence [108,16,132,3,18,1,156,134,5,164,5,178,1,20,158,162,68,112,1,166,174,180,182,7] 82) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem b8_45 : range 8 v8 45 50 := SparseFast.move 8 8 (len := 5) h7 (sequence [22,114,24,166,5,72,1,116,118,76,120,5,200,1] 97) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem b8_50 : range 8 v8 50 55 := SparseFast.move 8 8 (len := 5) h7 (sequence [78,208,3,122,124,1,26,82,184,1,32,9,88,130,1,28,84,216,32,3,186,3,198,34,86,126,218,220,3,194,230,232,186,11] 105) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem b8_55 : range 8 v8 55 60 := SparseFast.move 8 8 (len := 5) h7 (sequence [36,222,226,88,1,190,236,1,244,248,128,224,130,192,196,198,246,250,202,1,210,1,94,92,146,258,212,214,5,148,260,94,204,262,266] 127) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem b8_60 : range 8 v8 60 61 := SparseFast.move 8 8 (len := 1) h7 (sequence [206,264] 134) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem h8 : range 8 v8 0 61 := (join (join (join b8_0 (join b8_5 b8_10)) (join b8_15 (join b8_20 b8_25))) (join (join b8_30 (join b8_35 b8_40)) (join (join b8_45 b8_50) (join b8_55 b8_60))))
set_option maxHeartbeats 0 in
theorem b9_0 : range 9 v9 0 5 := SparseFast.move 8 8 (len := 5) h8 (sequence [13,0,31,10,9,2,4,14,16,36,38,9,18,20,40,5,28,50,3] 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem b9_5 : range 9 v9 5 10 := SparseFast.move 8 8 (len := 5) h8 (sequence [6,3,22,42,56,9,8,44,10,58,80,1,26,46,66,5,68,28,1,92,1,48,70,50,94,1] 38) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem b9_10 : range 9 v9 10 12 := SparseFast.move 8 8 (len := 2) h8 (sequence [12,32,52,1,88,90,7,34,54,74,1,96,1,100,102,3] 52) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem h9 : range 9 v9 0 12 := (join b9_0 (join b9_5 b9_10))
set_option maxHeartbeats 0 in
theorem b10_0 : range 10 v10 0 1 := SparseFast.move 8 8 (len := 1) h9 (sequence [23] 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem h10 : range 10 v10 0 1 := b10_0
theorem closed : RootGlue.obligation 3962 := Sparse3962.finish (fun run => h10 0 (by decide) (by decide) (by decide +kernel) Sparse3962.validity run)
end FastIndexP3962

namespace SparseGuide

open LayerCredit SparseIndex
open OneNotParam.Table124760 ChainWide EmitCredit

abbrev Raw := Bool × List Nat



def four (z : Nat) : Four :=
  let x := z % 512
  let y := z/512
  ⟨x,324+x,y,324+y⟩

def one (p : State) (r : Raw) (e : Credit) :=
  FastCredit.advance p.flag r.1 p.bank r.2 [e] (FastCredit.frames p.bank [e])

def marked (k tag : Nat) (library : Nat) (p : State) (r : Raw) : Bool :=
  if tag = 0 then false else
  if tag ≤ p.credits.length then
    match p.credits[tag-1]? with
    | some e => !(FastCredit.accepts k r.2 (one p r e))
    | none => false
  else
    verify r.2 (four ((library >>> ((tag-1-p.credits.length)*18)) % 262144))

theorem cannot {k tag library p r} (ok : Valid p.flag p.bank p.credits)
    (nd : r.2.Nodup) (live : live bopP uopP M60 k r.1 r.2.toFinset) :
    marked k tag library p r = false := by
  unfold marked
  split
  · rfl
  split
  · split
    · rename_i e he
      have mem := List.mem_of_getElem? he
      have small : Valid p.flag p.bank [e] := by
        intro x hx
        exact List.mem_singleton.mp hx ▸ ok e mem
      have valid : Valid r.1 r.2 (one p r e) := by
        unfold one
        rw [FastCredit.advance_eq]
        exact advanced small
      simp [FastCredit.accepted nd live valid]
    · rfl
  · cases gate : verify r.2 (four ((library >>> ((tag-1-p.credits.length)*18)) % 262144))
    · rfl
    · exact (verified r.2 _ gate live).elim

def raw (k : Nat) (ps : List State) : List (State × Raw) :=
  ps.flatMap fun p => (kidsL p.flag k p.bank).map fun r => (p,r)






end SparseGuide

namespace OrbitLive

open OneNotParam.Table124760 OneNotParam.Projection124760
open LayerCredit SparseIndex EmitCredit

structure Map where
  f : Nat → Nat
  zero : f 0 = 0
  mask : f M2 = M2
  goal : f M60 = M60
  xor : ∀ a b, f (a ^^^ b) = f a ^^^ f b
  gate : ∀ d a b, f (op d a b) = op d (f a) (f b)

def fixed (p q : Map) (x : Nat) : Prop := q.f (p.f x) = x

theorem inject {p q : Map} {x y : Nat} (hx : fixed p q x) (hy : fixed p q y)
    (eq : p.f x = p.f y) : x=y := hx.symm.trans ((congrArg q.f eq).trans hy)

theorem proper {p q : Map} {z : Nat} (hz : fixed p q z) (ok : z ≠ 0 ∧ z ≠ M2) :
    p.f z ≠ 0 ∧ p.f z ≠ M2 := by
  constructor
  · exact fun eq => ok.1 (inject hz (by simp [fixed,p.zero,q.zero]) (eq.trans p.zero.symm))
  · exact fun eq => ok.2 (inject hz (by simp [fixed,p.mask,q.mask]) (eq.trans p.mask.symm))

theorem bin {p q : Map} {a b z : Nat} (ha : fixed p q a) (hb : fixed p q b)
    (gate : z ∈ bopP a b) : fixed p q z ∧ p.f z ∈ bopP (p.f a) (p.f b) := by
  obtain ⟨alt,ok⟩ := Finset.mem_filter.mp gate
  have someOp : ∃ d, z=op d a b := by
    rcases Finset.mem_insert.mp alt with eq | eq
    · exact ⟨false,eq⟩
    · exact ⟨true,Finset.mem_singleton.mp eq⟩
  obtain ⟨d,rfl⟩ := someOp
  have hz : fixed p q (op d a b) := by
    unfold fixed at ha hb ⊢
    rw [p.gate,q.gate,ha,hb]
  refine ⟨hz,Finset.mem_filter.mpr ⟨?_,proper hz ok⟩⟩
  rw [p.gate]
  cases d <;> simp [op]

theorem un {p q : Map} {a z : Nat} (ha : fixed p q a) (gate : z ∈ uopP a) :
    fixed p q z ∧ p.f z ∈ uopP (p.f a) := by
  obtain ⟨opf,ok⟩ := Finset.mem_filter.mp gate
  obtain rfl := Finset.mem_singleton.mp opf
  have hz : fixed p q (M2 ^^^ a) := by
    unfold fixed at ha ⊢
    rw [p.xor,p.mask,q.xor,q.mask,ha]
  exact ⟨hz,Finset.mem_filter.mpr ⟨Finset.mem_singleton.mpr (by rw [p.xor,p.mask]),proper hz ok⟩⟩

theorem mapped (p q : Map) {k : Nat} {u : Bool} {s : Finset Nat}
    (fs : ∀ x ∈ s, fixed p q x) (h : live bopP uopP M60 k u s) :
    live bopP uopP M60 k u (s.image p.f) := by
  induction k generalizing s u with
  | zero =>
    change s={M60} at h
    change s.image p.f = {M60}
    simp [h,p.goal]
  | succ k ih =>
    rcases h with skip | ⟨a,ha,b,hb,ne,z,g,hz,t,st,tail⟩ | ⟨hu,a,ha,z,g,hz,t,st,tail⟩
    · exact Or.inl (ih fs skip)
    · have ⟨fz,gg⟩ := bin (fs a ha) (fs b hb) g
      have nt : p.f z ∉ s.image p.f := by
        intro hit
        obtain ⟨v,hv,e⟩ := Finset.mem_image.mp hit
        exact hz ((inject (fs v hv) fz e) ▸ hv)
      have ft : ∀ x ∈ insert z t, fixed p q x := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | old
        · exact fz
        · exact fs x (by rw [st]; simp [old])
      refine Or.inr (Or.inl ⟨p.f a,Finset.mem_image_of_mem _ ha,p.f b,Finset.mem_image_of_mem _ hb,
        fun eq => ne (inject (fs a ha) (fs b hb) eq),p.f z,gg,nt,t.image p.f,?_,?_⟩)
      · simp [st]
      · simpa only [Finset.image_insert] using ih ft tail
    · have ⟨fz,gg⟩ := un (fs a ha) g
      have nt : p.f z ∉ s.image p.f := by
        intro hit
        obtain ⟨v,hv,e⟩ := Finset.mem_image.mp hit
        exact hz ((inject (fs v hv) fz e) ▸ hv)
      have ft : ∀ x ∈ insert z t, fixed p q x := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | old
        · exact fz
        · exact fs x (by rw [st]; simp [old])
      refine Or.inr (Or.inr ⟨hu,p.f a,Finset.mem_image_of_mem _ ha,p.f z,gg,nt,t.image p.f,?_,?_⟩)
      · simp [st]
      · simpa only [Finset.image_insert] using ih ft tail

def fromChart (ys ns : List Nat) (m : FastRectangle.value ys ns M2 = M2)
    (t : FastRectangle.value ys ns M60 = M60) : Map where
  f := FastRectangle.value ys ns
  zero := (FastRectangle.packed _ _ _).symm.trans (pack_zero _)
  mask := m
  goal := t
  xor a b := by simp only [← FastRectangle.packed,pack_xor]
  gate d a b := by simp only [← FastRectangle.packed,pack_op]

end OrbitLive

namespace SoloOrbit

open LayerCredit SparseIndex OrbitLive
open OneNotParam.Table124760 EmitCredit

structure Engine where
  ref : Map
  reflect : Nat → Nat
  words : List Nat
  certified : ∀ x ∈ words, reflect x = ref.f x ∧ ref.f (ref.f x) = x

def switch (shift mask x : Nat) :=
  let dif := (x ^^^ (x >>> shift)) &&& mask
  x ^^^ dif ^^^ (dif <<< shift)

def fast (x : Nat) : Nat :=
  let unit := ((1 <<< 99)-1) / 511
  switch 1 ((unit * 32) <<< 324) (switch 6 ((unit * 6) <<< 324)
    (switch 36 (((1 <<< 27)-1) <<< 36) (switch 9 (511 <<< 9) x)))

abbrev Raw := Bool × List Nat

def Stable (f : Engine) (s : State) := ∀ x ∈ s.bank, x ∈ f.words

structure Good (f : Engine) (s : State) : Prop where
  nd : s.bank.Nodup
  valid : Valid s.flag s.bank s.credits
  same : Stable f s

def good (f : Engine) (s : Nat → State) (n : Nat) := ∀ i, i<n → Good f (s i)
def stop (k : Nat) (s : Nat → State) (n : Nat) := ∀ i, i<n → ¬ live bopP uopP M60 k (s i).flag (s i).bank.toFinset

def edge (f : Engine) (p s : State) : Bool :=
  decide s.bank.Nodup && s.bank.all (fun x => f.words.contains x) &&
  (s.credits == EmitCredit.advance p.flag s.flag p.bank s.bank p.credits)

theorem linked {f : Engine} {p s : State} (gs : Good f p) (h : edge f p s = true) : Good f s := by
  simp only [edge,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  refine ⟨h.1.1,?_,?_⟩
  · rw [h.2]
    exact advanced gs.valid
  · intro x hx
    exact List.contains_iff_mem.mp (List.all_eq_true.mp h.1.2 _ hx)

def edges (f : Engine) (old next : Nat → State) (n : Nat) (father : Nat → Nat) (lo len : Nat) :=
  (List.range' lo len).all (fun i => Nat.blt (father i) n && edge f (old (father i)) (next i))

theorem linkedRows {f : Engine} {old next : Nat → State} {n : Nat} (g : good f old n)
    (father : Nat → Nat) {i len lo : Nat} (h : edges f old next n father lo len = true)
    (min : lo ≤ i) (max : i < lo+len) : Good f (next i) := by
  have t := List.all_eq_true.mp h i (List.mem_range'_1.mpr ⟨min,max⟩)
  simp only [Bool.and_eq_true] at t
  exact linked (g _ (Nat.blt_eq.mp t.1)) t.2

def reflected (f : Engine) (s : State) : List Nat := sortL (s.bank.map f.reflect)

theorem mirrored {f : Engine} {s : State} {k : Nat} (g : Good f s)
    (no : ¬ live bopP uopP M60 k s.flag s.bank.toFinset) :
    ¬ live bopP uopP M60 k s.flag (reflected f s).toFinset := by
  intro h
  have eq : (reflected f s).toFinset = s.bank.toFinset.image f.ref.f := by
    ext w
    have values : s.bank.map f.reflect = s.bank.map f.ref.f := by
      apply List.map_congr_left
      exact fun y hy => (f.certified y (g.same y hy)).1
    simp [reflected,sortL_toFinset,values]
  rw [eq] at h
  have stable : ∀ w ∈ s.bank.toFinset.image f.ref.f, fixed f.ref f.ref w := by
    intro w hw
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hw
    exact congrArg f.ref.f ((f.certified x (g.same x (List.mem_toFinset.mp hx))).2)
  have other := mapped f.ref f.ref stable h
  have back : (s.bank.toFinset.image f.ref.f).image f.ref.f = s.bank.toFinset := by
    ext w
    simp only [Finset.mem_image,List.mem_toFinset]
    constructor
    · rintro ⟨y,⟨x,hx,rfl⟩,rfl⟩
      simpa only [(f.certified x (g.same x hx)).2] using hx
    · intro mem
      exact ⟨f.ref.f w,⟨w,mem,rfl⟩,(f.certified w (g.same w mem)).2⟩
  exact no (back ▸ other)

def signed (f : Engine) (s : Nat → State) (j : Nat) : Raw :=
  let v := s (j/2)
  (v.flag,if j.testBit 0 then reflected f v else v.bank)

def bill (p : State) (r : Raw) (e : Credit) : Nat :=
  if r.1 && !p.flag then 0 else
  match r.2.find? (fun w => !p.bank.contains w) with
  | none => e.2
  | some z => if free p.bank e.1 z then e.2 else e.2-1

theorem account {p : State} {r : Raw} {k : Nat} (e : Credit)
    (mem : r ∈ kidsL p.flag k p.bank) (nd : r.2.Nodup) :
    EmitCredit.advance p.flag r.1 p.bank r.2 [e] = [(e.1,bill p r e)] := by
  rw [← GateCredit.advance_eq mem nd]
  unfold GateCredit.advance bill
  cases r.1 && !p.flag
  · cases h : r.2.find? (fun w => !p.bank.contains w) with
    | none => simp
    | some z => simp [FastCredit.frames,FastCredit.single,FastCredit.shared_eq]
  · rfl

theorem budget {p : State} {r : Raw} {k : Nat} {e : Credit}
    (ok : Valid p.flag p.bank p.credits) (he : e ∈ p.credits)
    (mem : r ∈ kidsL p.flag k p.bank) (nd : r.2.Nodup)
    (h : live bopP uopP M60 k r.1 r.2.toFinset) :
    bill p r e + r.2.countP (FastCredit.flat e.1) ≤ k := by
  have small : Valid p.flag p.bank [e] := by
    intro x hx
    exact (List.mem_singleton.mp hx) ▸ ok e he
  have next := @EmitCredit.advanced p.flag r.1 p.bank r.2 [e] small
  rw [account e mem nd] at next
  have inner := EmitCredit.accepted next h
  simp only [EmitCredit.accepts,List.all_cons,List.all_nil,Bool.and_true,decide_eq_true_eq] at inner
  rwa [FastCredit.count_eq _ nd]

def fails (k : Nat) (p : State) (r : Raw) (e : Credit) : Bool :=
  if r.1 && !p.flag then false else
  let flat := r.2.countP (FastCredit.flat e.1)
  if e.2 + flat ≤ k then false else
  if k < e.2 - 1 + flat then true else
  match r.2.find? (fun w => !p.bank.contains w) with
  | none => true
  | some z => free p.bank e.1 z

theorem kept {p : State} {r : Raw} {k : Nat} {e : Credit}
    (ok : Valid p.flag p.bank p.credits) (he : e ∈ p.credits)
    (mem : r ∈ kidsL p.flag k p.bank) (nd : r.2.Nodup)
    (h : live bopP uopP M60 k r.1 r.2.toFinset) : fails k p r e = false := by
  have b := budget ok he mem nd h
  unfold fails bill at *
  split <;> rename_i flag
  · rfl
  · rw [ite_eq_right flag] at b
    dsimp only
    split
    · rfl
    · rename_i high
      cases find : r.2.find? (fun w => !p.bank.contains w) with
      | none => simp only [find] at b; omega
      | some z =>
        cases freeValue : free p.bank e.1 z <;>
          simp only [find,freeValue,Bool.false_eq_true,↓reduceIte] at b ⊢ <;>
          first | omega | simp_all

def marked (k tag lib : Nat) (p : State) (r : Raw) : Bool :=
  if tag = 0 then false else
  if tag ≤ p.credits.length then
    match p.credits[tag-1]? with
    | some e => fails k p r e
    | none => false
  else ChainWide.verify r.2 (SparseGuide.four ((lib >>> ((tag-1-p.credits.length)*18)) % 262144))

theorem cannot {k tag lib p r} (ok : Valid p.flag p.bank p.credits)
    (mem : r ∈ kidsL p.flag k p.bank) (nd : r.2.Nodup)
    (h : live bopP uopP M60 k r.1 r.2.toFinset) : marked k tag lib p r = false := by
  unfold marked
  split
  · rfl
  split
  · split
    · rename_i e he
      exact kept ok (List.mem_of_getElem? he) mem nd h
    · rfl
  · cases gate : ChainWide.verify r.2 (SparseGuide.four ((lib >>> ((tag-1-p.credits.length)*18)) % 262144))
    · rfl
    · exact (ChainWide.verified r.2 _ gate h).elim

def filtered (k w lib : Nat) : List (State × Raw) → Nat → List Raw
  | [],_ => []
  | (p,r)::xs,data =>
    if marked k (data % (1 <<< w)) lib p r then filtered k w lib xs (data >>> w)
    else r :: filtered k w lib xs (data >>> w)

theorem included {k w lib : Nat} {p : State} {r : Raw} (ok : Valid p.flag p.bank p.credits)
    (child : r ∈ kidsL p.flag k p.bank) (nd : r.2.Nodup) (live : live bopP uopP M60 k r.1 r.2.toFinset) :
    ∀ xs data, (p,r) ∈ xs → r ∈ filtered k w lib xs data := by
  intro xs
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rcases x with ⟨x,y⟩
    intro data mem
    rcases List.mem_cons.mp mem with eq | later
    · cases eq
      rw [filtered,cannot ok child nd live]
      simp
    · have h := ih (data >>> w) later
      rw [filtered]
      split
      · exact h
      · exact List.mem_cons_of_mem _ h

def gen (k w lib data : Nat) (ps : List State) :=
  filtered k w lib (SparseGuide.raw k ps) data

theorem move (f : Engine) (w lib data : Nat) {k n get next lo len}
    (g : good f next n) (no : stop (k+1) next n) (ids : List Nat)
    (small : ids.all (fun i => Nat.blt (i/2) n) = true) (goal : noGoal (rows get lo len) = true)
    (eq : gen (k+1) w lib data (rows get lo len) = ids.map (signed f next)) :
    range (k+2) get lo (lo+len) := by
  apply used
  intro p hp nd ok run
  have ne : p.bank ≠ [M60] := by
    intro eq
    have test := List.all_eq_true.mp goal p hp
    simp [eq] at test
  obtain ⟨r,hr,nd',tail⟩ := step_kidsL nd run ne
  have raw : (p,r) ∈ SparseGuide.raw (k+1) (rows get lo len) :=
    List.mem_flatMap.mpr ⟨p,hp,List.mem_map.mpr ⟨r,hr,rfl⟩⟩
  have haveR := included (w := w) (lib := lib) ok hr nd' tail _ data raw
  change r ∈ gen (k+1) w lib data (rows get lo len) at haveR
  rw [eq] at haveR
  obtain ⟨i,hi,ei⟩ := List.mem_map.mp haveR
  have bound := Nat.blt_eq.mp (List.all_eq_true.mp small i hi)
  have bad := no _ bound
  have goodState := g _ bound
  rw [← ei] at tail
  dsimp only [signed] at tail
  split at tail
  · exact mirrored goodState bad tail
  · exact bad tail

theorem stopped {k n f get} (g : good f get n) (h : range k get 0 n) : stop k get n := by
  intro i hi
  exact h i (Nat.zero_le _) hi (g i hi).nd (g i hi).valid

def grange (f : Engine) (s : Nat → State) (lo hi : Nat) := ∀ i, lo ≤ i → i < hi → Good f (s i)

theorem link {f : Engine} {old next : Nat → State} {n lo len : Nat} (g : good f old n)
    (father : Nat → Nat) (h : edges f old next n father lo len = true) :
    grange f next lo (lo+len) := fun _ hl hh => linkedRows g father h hl hh

theorem combine {p s a b c} (left : grange p s a b) (right : grange p s b c) : grange p s a c := by
  intro i lo hi
  by_cases h : i < b
  · exact left i lo h
  · exact right i (by omega) hi

theorem allGood {f s n} (h : grange f s 0 n) : good f s n := fun i hi => h i (Nat.zero_le _) hi

def sequence : List Nat → Nat → List Nat
  | [],_ => []
  | x::xs,i =>
    if x % 2 = 0 then (x/2)::sequence xs i else
    let n := x/2+1
    ((List.range' i n).map (fun j => 2*j)) ++ sequence xs (i+n)

def emptyRow (f : Engine) (s : State) :=
  decide s.bank.Nodup && s.bank.all (fun v => f.words.contains v) && (s.credits == [])

theorem emptyGood {f : Engine} {s : State} (h : emptyRow f s = true) : Good f s := by
  simp only [emptyRow,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  refine ⟨h.1.1,?_,?_⟩
  · intro e he
    rw [h.2] at he
    exact (List.not_mem_nil he).elim
  · intro x hx
    exact List.contains_iff_mem.mp (List.all_eq_true.mp h.1.2 _ hx)

theorem emptyRange {f : Engine} {get : Nat → State} {lo len : Nat}
    (h : (List.range' lo len).all (fun i => emptyRow f (get i)) = true) :
    grange f get lo (lo+len) :=
  fun i low high => emptyGood (List.all_eq_true.mp h i (List.mem_range'_1.mpr ⟨low,high⟩))


end SoloOrbit

namespace SM0b13bea82
open CreditWords CounterCore ChainWide
def bank := [pword 24 20,pword 25 20,pword 24 21]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : goodBank 2 2 3 bank = true := FastStream.checked (by decide +kernel)
def m : Machine := ⟨2,2,3,bank,checked⟩
end SM0b13bea82

namespace SM3ad918413
open CreditWords CounterCore ChainWide
def bank := [pword 120 340,pword 384 340,pword 96 341]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : goodBank 4 2 4 bank = true := FastStream.checked (by decide +kernel)
def m : Machine := ⟨4,2,4,bank,checked⟩
end SM3ad918413

namespace SM7b74d0c51
open CreditWords CounterCore ChainWide
def bank := [pword 1966080 838860,pword 8160 1118480,pword 2088960 1118480,pword 7680 1398101]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : goodBank 5 4 6 bank = true := FastStream.checked (by decide +kernel)
def m : Machine := ⟨5,4,6,bank,checked⟩
end SM7b74d0c51

namespace SM82444b221
open CreditWords CounterCore ChainWide
def bank := [pword 66571995072 13300543884,pword 65011712 26601087768,pword 68652367872 35468117024,pword 2095104 53202175536,pword 2031616 62069204793]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : goodBank 7 5 7 bank = true := FastStream.checked (by decide +kernel)
def m : Machine := ⟨7,5,7,bank,checked⟩
end SM82444b221

namespace SM84f46e3cb
open CreditWords CounterCore ChainWide
def bank := [pword 2080374784 435832222003596,pword 2196875771904 581109629338128,pword 2181431069573056 726387036672660,pword 2249600790429696 1162219258676256,pword 2130370822144 1452774073345320,pword 65075200 2179161110017981]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : goodBank 10 5 9 bank = true := FastStream.checked (by decide +kernel)
def m : Machine := ⟨10,5,9,bank,checked⟩
end SM84f46e3cb

namespace SM9aa6e4777
open CreditWords CounterCore ChainWide
def bank := [pword 4128768 76695844,pword 234882032 76695844,pword 3734528 153391688,pword 264241152 153391688,pword 58240 230087533]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : goodBank 9 3 7 bank = true := FastStream.checked (by decide +kernel)
def m : Machine := ⟨9,3,7,bank,checked⟩
end SM9aa6e4777

namespace SMc708d279e
open CreditWords CounterCore ChainWide
def bank := [pword 8727373545472 53192121583116,pword 1117103813852928 212768486332464,pword 8795556151296 425536972664928,pword 1117103813820416 567382630219904,pword 536838144 851073945329856,pword 532676608 1010650310079205]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : goodBank 7 7 9 bank = true := FastStream.checked (by decide +kernel)
def m : Machine := ⟨7,7,9,bank,checked⟩
end SMc708d279e

namespace SMd482a670f
open CreditWords CounterCore ChainWide
def bank := [pword 8055152640 2290649224,pword 31457280 3435973836,pword 8556380160 4581298448,pword 8160 5726623060,pword 1973760 8017272285]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : goodBank 8 4 7 bank = true := FastStream.checked (by decide +kernel)
def m : Machine := ⟨8,4,7,bank,checked⟩
end SMd482a670f

namespace Boost4026
open CreditWords CreditStart CounterCore
open OneNotParam.Table124760 OneNotParam.Projection124760 PaidStep
def bank := pool 11 9 [12400,136196,245888,327746,532616,788224,35360]
def case0 : Chart := ⟨packed 11 9 59577,[0,27,63,36,45],[327,324,328,326],SM7b74d0c51.m⟩
def case1 : Chart := ⟨packed 11 9 576393,[0,27,63,72,81],[327,324,328,332],SM7b74d0c51.m⟩
def case2 : Chart := ⟨packed 11 9 270199,[0,36,45,72,81,18,90,9,54],[324,325,331],SM9aa6e4777.m⟩
def case3 : Chart := ⟨packed 11 9 797563,[0,72,81,36,45,27,9,54],[324,332,326,331],SMd482a670f.m⟩
def case4 : Chart := ⟨packed 11 9 877019,[0,9,27,63,72,36,54],[327,329,331,332,326],SM82444b221.m⟩
def case5 : Chart := ⟨packed 11 9 264706,[9,81],[324,331],SM0b13bea82.m⟩
def case6 : Chart := ⟨packed 11 9 802687,[0,36,45,72,81,27,18,90,9,54],[324,326,332,325,331],SM84f46e3cb.m⟩
def case7 : Chart := ⟨packed 11 9 720061,[0,18,27,63,36,45,90],[327,324,328,330,325,326,332],SMc708d279e.m⟩
def case8 : Chart := ⟨packed 11 9 6180,[18,45],[324,325],SM0b13bea82.m⟩
def case9 : Chart := ⟨packed 11 9 912331,[0,9,27,63,72,81,54],[327,324,328,329,331,332,326],SMc708d279e.m⟩
def case10 : Chart := ⟨packed 11 9 6197,[0,36,45,18],[324,325],SM3ad918413.m⟩
def case11 : Chart := ⟨packed 11 9 264963,[0,72,81,9],[324,331],SM3ad918413.m⟩
def book : List Chart := [case0,case1,case2,case3,case4,case5,case6,case7,case8,case9,case10,case11]
theorem shape0 : CreditStart.Fits bank.toFinset case0 := by decide +kernel
theorem shape1 : CreditStart.Fits bank.toFinset case1 := by decide +kernel
theorem shape2 : CreditStart.Fits bank.toFinset case2 := by decide +kernel
theorem shape3 : CreditStart.Fits bank.toFinset case3 := by decide +kernel
theorem shape4 : CreditStart.Fits bank.toFinset case4 := by decide +kernel
theorem shape5 : CreditStart.Fits bank.toFinset case5 := by decide +kernel
theorem shape6 : CreditStart.Fits bank.toFinset case6 := by decide +kernel
theorem shape7 : CreditStart.Fits bank.toFinset case7 := by decide +kernel
theorem shape8 : CreditStart.Fits bank.toFinset case8 := by decide +kernel
theorem shape9 : CreditStart.Fits bank.toFinset case9 := by decide +kernel
theorem shape10 : CreditStart.Fits bank.toFinset case10 := by decide +kernel
theorem shape11 : CreditStart.Fits bank.toFinset case11 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem validity : EmitCredit.Valid true bank (entries book) := by
  have v : valid M2 M60 1 bank.toFinset (entries book) := prepare (by
    intro x h
    simp only [book,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact shape0
    · exact shape1
    · exact shape2
    · exact shape3
    · exact shape4
    · exact shape5
    · exact shape6
    · exact shape7
    · exact shape8
    · exact shape9
    · exact shape10
    · exact shape11)
  intro e he
  obtain ⟨h1,h2,h3,h4⟩ := v e he
  exact ⟨⟨h1,h2,h3⟩,h4⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem finish (excluded : ¬ live bopP uopP M60 11 true bank.toFinset) :
    RootGlue.obligation 4026 :=
  original (m := 46903593707) (cap := 11) (ys := [0,18,24,30,1,7,19,33,5,11,29]) (ns := [6,25,31,3,9,21,27,23,35]) (xs := bank)
    (by decide +kernel) (noBuild (by decide +kernel) (by decide +kernel) excluded)
end Boost4026

namespace Abs2Literal
open LayerCredit SparseIndex SoloOrbit
def tb := SparseCode.table
def jj := SoloOrbit.sequence
def sigma := OrbitLive.fromChart [0,18,9,27,72,81,90,63,36,45,54] [324,331,332,327,328,330,329,325,326] (by decide +kernel) (by decide +kernel)
def catalog := CreditWords.pool 11 9 [672,12320,12400,12912,35360,47728,136196,171556,245888,248480,253604,260848,262752,327746,340082,363106,375410,508640,510690,515814,522994,532608,532616,536824,537600,567976,572152,668812,704172,780968,785144,786092,786944,788224,796552,800624,800760,823072,831400,835440,860362,864506,866162,866298,895722,899834,900978,923396,931724,958244,996606,997238,997374,1032054,1036192,1040292,1043178,1048560]
def p : Engine := ⟨sigma,fast,catalog,by decide +kernel⟩
def lib := (tb 60 [1302034233986563,288542645110715080,83317349023809996,28167])
def v11 (_ : Nat) : State := ⟨true,Boost4026.bank,CreditStart.entries Boost4026.book⟩
theorem G11 : good p v11 1 := fun _ _ => ⟨by change Boost4026.bank.Nodup; decide +kernel,Boost4026.validity,by change ∀ x ∈ Boost4026.bank, x ∈ catalog; decide +kernel⟩
def unpack (word : Nat → Nat) : Nat → Nat → List Nat
  | 0,_ => []
  | k+1,n => if n=0 then [] else word ((n%64)-1) :: unpack word k (n>>>6)
def fill : Nat := OneNotParam.Table124760.M60 ^^^ ((1 <<< 99)-1)
def word (i : Nat) : Nat := (if i < 29 then (if i < 14 then (if i < 7 then (if i < 3 then (if i < 1 then ((tb 60 [17979214137393152,1071648760]) ||| (0 <<< 324)) else (if i < 2 then (17979214137393152 ||| ((tb 60 [108297910413167622,6455058480]) <<< 324)) else (9223371968135299072 ||| ((tb 60 [108297910413167622,6455058480]) <<< 324)))) else (if i < 5 then (if i < 4 then ((tb 60 [1152921435887370240,1071644679]) ||| ((tb 60 [108297910413167622,6455058480]) <<< 324)) else ((tb 60 [133955584,548682072064]) ||| ((tb 60 [38355509937996866,71005643281]) <<< 324))) else (if i < 6 then ((tb 60 [0,4088]) ||| ((tb 60 [1013036703656505464,129101169601]) <<< 324)) else ((tb 60 [1152886320234758144,1071644679]) ||| ((tb 60 [4512412933881984,137707914242]) <<< 324))))) else (if i < 10 then (if i < 8 then (9205357638345555456 ||| ((tb 60 [582101268470775968,172134892802]) <<< 324)) else (if i < 9 then (9223371968135560704 ||| ((tb 60 [690399178883943590,178589951282]) <<< 324)) else ((tb 60 [1152886320234758144,1071648767]) ||| ((tb 60 [1017549116590387448,266809083843]) <<< 324)))) else (if i < 12 then (if i < 11 then ((tb 60 [0,4088]) ||| ((tb 60 [81223432809875716,279719200804]) <<< 324)) else ((tb 60 [68585259008,4088]) ||| ((tb 60 [81223432809875716,279719200804]) <<< 324))) else (if i < 13 then ((tb 60 [1152921504472629248,4095]) ||| ((tb 60 [117322736280931590,281870886964]) <<< 324)) else ((tb 60 [0,548682072064]) ||| ((tb 60 [117322736280931590,281870886964]) <<< 324)))))) else (if i < 21 then (if i < 17 then (if i < 15 then ((tb 60 [68719214592,548682076152]) ||| ((tb 60 [119578942747872582,350724844085]) <<< 324)) else (if i < 16 then ((tb 60 [0,1071644672]) ||| ((tb 60 [13537238801645952,413123742726]) <<< 324)) else ((tb 60 [0,549755809792]) ||| ((tb 60 [13537238801645952,413123742726]) <<< 324)))) else (if i < 19 then (if i < 18 then ((tb 60 [68585259008,549755813880]) ||| ((tb 60 [85735845743757700,417427115046]) <<< 324)) else ((tb 60 [1152921435887370240,549755809799]) ||| ((tb 60 [121835149214813574,419578801206]) <<< 324))) else (if i < 20 then ((tb 60 [1152921504472629248,549755813887]) ||| ((tb 60 [121835149214813574,419578801206]) <<< 324)) else ((tb 60 [1134907174682885632,4095]) ||| ((tb 60 [663324701280651684,451854093606]) <<< 324))))) else (if i < 25 then (if i < 23 then (if i < 22 then ((tb 60 [1152921504472890880,4095]) ||| ((tb 60 [699424004751707558,454005779766]) <<< 324)) else ((tb 60 [1152921435887631872,549755809799]) ||| ((tb 60 [699424004751707558,454005779766]) <<< 324))) else (if i < 24 then ((tb 60 [1152921504472890880,549755813887]) ||| ((tb 60 [699424004751707558,454005779766]) <<< 324)) else ((tb 60 [133955584,549755809792]) ||| ((tb 60 [51892748739642818,484129386007]) <<< 324)))) else (if i < 27 then (if i < 26 then ((tb 60 [68719214592,549755813880]) ||| ((tb 60 [124091355681754566,488432758327]) <<< 324)) else ((tb 60 [1152921504606846464,548682076159]) ||| ((tb 60 [701680211218648550,522859736887]) <<< 324))) else (if i < 28 then ((tb 60 [1152921436021587456,549755809799]) ||| ((tb 60 [701680211218648550,522859736887]) <<< 324)) else ((tb 60 [1152921504606846464,549755813887]) ||| ((tb 60 [701680211218648550,522859736887]) <<< 324))))))) else (if i < 43 then (if i < 36 then (if i < 32 then (if i < 30 then ((tb 60 [17979214137393152,1071644672]) ||| ((fill ||| (tb 60 [306844079503974929,18289332360])) <<< 324)) else (if i < 31 then ((tb 60 [1152921435887370240,1071644679]) ||| ((fill ||| (tb 60 [415141989917142551,24744390840])) <<< 324)) else ((tb 60 [17979214271348736,549753716736]) ||| ((fill ||| (tb 60 [345199589441971795,89294975641])) <<< 324)))) else (if i < 34 then (if i < 33 then ((tb 60 [17979214137393152,1071648760]) ||| ((fill ||| (tb 60 [1031086355392033401,130177012681])) <<< 324)) else ((tb 60 [17979214271348736,549753720824]) ||| ((fill ||| (tb 60 [1067185658863089275,132328698841])) <<< 324))) else (if i < 35 then ((tb 60 [1152921435887370240,1071648767]) ||| ((fill ||| (tb 60 [1139384265805201023,136632071161])) <<< 324)) else ((tb 60 [1152886320235019776,1071644679]) ||| ((fill ||| (tb 60 [888945347974750897,190424225162])) <<< 324))))) else (if i < 39 then (if i < 37 then ((tb 60 [1152921435887631872,1071644679]) ||| ((fill ||| (tb 60 [997243258387918519,196879283642])) <<< 324)) else (if i < 38 then ((tb 60 [1152886320235019776,1071648767]) ||| ((fill ||| (tb 60 [1035598768325915385,267884926923])) <<< 324)) else ((tb 60 [1152886320368975360,549753720831]) ||| ((fill ||| (tb 60 [1071698071796971259,270036613083])) <<< 324)))) else (if i < 41 then (if i < 40 then ((tb 60 [1152921435887631872,1071648767]) ||| ((fill ||| (tb 60 [1143896678739083007,274339985403])) <<< 324)) else ((tb 60 [17979282722652160,1071648760]) ||| ((fill ||| (tb 60 [388067512313850645,298008533164])) <<< 324))) else (if i < 42 then ((tb 60 [1152921504472629248,1071648767]) ||| ((fill ||| (tb 60 [424166815784906519,300160219324])) <<< 324)) else ((tb 60 [17979282856607744,549753720824]) ||| ((fill ||| (tb 60 [426423022251847511,369014176445])) <<< 324)))))) else (if i < 50 then (if i < 46 then (if i < 44 then ((tb 60 [17979282722652160,1071648760]) ||| ((fill ||| (tb 60 [1112309788201909117,409896213485])) <<< 324)) else (if i < 45 then ((tb 60 [1152921504472629248,1071648767]) ||| ((fill ||| (tb 60 [1148409091672964991,412047899645])) <<< 324)) else ((tb 60 [17979282856607744,549753720824]) ||| ((fill ||| (tb 60 [1148409091672964991,412047899645])) <<< 324)))) else (if i < 48 then (if i < 47 then ((tb 60 [17979214137393152,549755809792]) ||| ((fill ||| (tb 60 [320381318305620881,431413075086])) <<< 324)) else ((tb 60 [17979282722652160,549755813880]) ||| ((fill ||| (tb 60 [392579925247732629,435716447406])) <<< 324))) else (if i < 49 then ((tb 60 [1152921435887370240,549755809799]) ||| ((fill ||| (tb 60 [428679228718788503,437868133566])) <<< 324)) else ((tb 60 [1152886388820278784,1071648767]) ||| ((fill ||| (tb 60 [970168780784626613,470143425966])) <<< 324))))) else (if i < 54 then (if i < 52 then (if i < 51 then ((tb 60 [1152921504472890880,1071648767]) ||| ((fill ||| (tb 60 [1006268084255682487,472295112126])) <<< 324)) else ((tb 60 [1152921435887631872,549755809799]) ||| ((fill ||| (tb 60 [1006268084255682487,472295112126])) <<< 324))) else (if i < 53 then ((tb 60 [17979214271348736,549755809792]) ||| ((fill ||| (tb 60 [358736828243617747,502418718367])) <<< 324)) else ((tb 60 [1152921436021587456,549755809799]) ||| ((fill ||| (tb 60 [1008524290722623479,541149069247])) <<< 324)))) else (if i < 56 then (if i < 55 then ((tb 60 [17979214137393152,549755813880]) ||| ((fill ||| (tb 60 [1044623594193679353,543300755407])) <<< 324)) else ((tb 60 [17979214271348736,549755813880]) ||| ((fill ||| (tb 60 [1080722897664735227,545452441567])) <<< 324))) else (if i < 57 then ((tb 60 [1152886388820278784,1071648767]) ||| ((fill ||| (tb 60 [1116822201135791101,547604127727])) <<< 324)) else ((tb 60 [1152921435887370240,549755813887]) ||| ((fill ||| (tb 60 [1152921504606846975,549755813887])) <<< 324))))))))
def s0 (i : Nat) := (((if i < 16 then (tb 11 [193,386,514,323,387,515,579,771,963,1091,324,389,517,581,773,518]) else (tb 11 [582,774,966,776,840,777,841,969]))) >>> (11*(i%16)))%(1 <<< 11)
def s1 (i : Nat) := (((if i < 32 then (if i < 16 then (tb 12 [517,454,518,582,774,1094,775,712,776,840,968,1096,777,841,969,1097]) else (tb 12 [778,844,908,972,1100,1164,1228,1292,1420,1484,1548,1612,1676,973,1101,1165])) else (if i < 48 then (tb 12 [1229,1039,1103,1231,1169,1233,1361,1425,1489,1617,1681,1937,2001,2065,2129,2193]) else (if i < 64 then (tb 12 [2449,1234,1426,1618,1427,1619,1939,2003,2067,2131,2195,2259,2133,1494,1622,1623]) else (tb 12 [1817,1945,2137]))))) >>> (12*(i%16)))%(1 <<< 12)
def s2 (i : Nat) := (((if i < 64 then (if i < 32 then (if i < 16 then (tb 12 [844,1100,1164,1228,1101,1229,1103,1231,1936,1169,1233,1297,1361,1425,1489,1553]) else (tb 12 [1617,1745,1937,2001,2065,2129,2257,1234,1426,1490,1938,2130,1299,1363,1427,1939])) else (if i < 48 then (tb 12 [2003,2067,2131,1620,1940,2004,2132,1941,2005,2133,1494,1558,1622,1942,2134,1943]) else (tb 12 [1624,1944,1881,1945,2137,1946,1884,1948,1949,30,2014,2078,2142,2206,2270,2398]))) else (if i < 96 then (if i < 80 then (tb 12 [2654,2718,2782,3038,3102,3166,3294,3358,3422,3486,2143,2335,3039,2144,2336,2656]) else (tb 12 [3040,33,2209,2273,2337,2401,2465,2593,2657,2721,2785,2849,2913,2977,3041,3105])) else (if i < 112 then (tb 12 [3169,3553,3617,2274,2338,2402,2466,2530,2594,2658,2850,3042,3554,2339,2467,3555]) else (if i < 128 then (tb 12 [2660,2788,2980,38,2662,2790,2854,2982,3558,41,2793,3241,43,3243,3692,46]) else (tb 12 [3694,47,3439,53])))))) >>> (12*(i%16)))%(1 <<< 12)
def s3 (i : Nat) := (((if i < 32 then (if i < 16 then (tb 12 [0,1937,1938,1299,1939,1940,2132,1944,30,2014,2078,2142,2398,2654,2718,2782]) else (tb 12 [3038,3166,31,2399,3039,32,33,2273,2849,3041,3553,34,35,36,37,38])) else (if i < 48 then (tb 12 [39,40,41,2793,42,43,44,45,46,47,48,49,50,51,52,53]) else (tb 12 [55,58])))) >>> (12*(i%16)))%(1 <<< 12)
def s4 (i : Nat) := (((tb 6 [0,30,41,47])) >>> (6*(i%16)))%(1 <<< 6)
def vals (n : Nat) := unpack word 10 ((s0 ((n>>>0)%32) <<< 0) ||| (s1 ((n>>>5)%128) <<< 12) ||| (s2 ((n>>>12)%256) <<< 24) ||| (s3 ((n>>>20)%64) <<< 36) ||| (s4 ((n>>>26)%4) <<< 48))
def c10 (i : Nat) := (((tb 38 [607216825,68753843385,8590484915,68820690361,34393843129,77343518619,68922933633,180994738569,706766087,189584663815,111703254423])) >>> (38*(i%14)))%(1 <<< 38)
def p10 (i : Nat) := c10 i >>> 41
def v10 (i : Nat) : State := let c := c10 i; ⟨c.testBit 0,vals (c>>>13),reprice (v11 (c>>>41)).credits ((c>>>1)%4096)⟩
def c9 (i : Nat) := (((if i < 42 then (if i < 14 then (tb 45 [609091969,1919811977,1716650377,1985087881,2018616583,69158921651,69192480249,258305261467,69024703925,292664993175,352794539485,2267880187315,2268081513913,2354249297819]) else (if i < 28 then (tb 45 [2267947237761,2268282782089,2380019042697,2199731070215,2388608967943,2268180014515,2457326354331,2216237491637,2310726772119,2336496580061,4466935948729,4432542655929,4475492331419,4466969706881]) else (tb 45 [4484082207113,4587161412871,4492672132359,4415361148341,4509850428823,4441030288829,4518339702687,6055904441821,6752730967963,6666026254721,6778500712841,6598212740359,6787090638087,6847219135641]))) else (if i < 56 then (tb 45 [6640120653239,6708840129943,6743199875039,8873740169115,8830656217473,8882330044809,8985409250567,8890919970055,9371652744631,9929998493079,8942156021727,11072629145985,11184734496007,11072829416625]) else (if i < 70 then (tb 45 [11244862993561,11158930093241,11166949078493,13194849199367,13383727097095,13195457103025,13443856635033,13486803944855,13512573226399,13323192012191,15395751765255,15395785315481,15685893784983,17833410981819]) else (tb 45 [17594942794121,17919310325175,19989383901115,20025156086153,20083973842327,19997973833143,22291486378377]))))) >>> (45*(i%14)))%(1 <<< 45)
def p9 (i : Nat) := c9 i >>> 41
def v9 (i : Nat) : State := let c := c9 i; ⟨c.testBit 0,vals (c>>>13),reprice (v10 (c>>>41)).credits ((c>>>1)%4096)⟩
def c8 (i : Nat) := (((if i < 112 then (if i < 56 then (if i < 28 then (if i < 14 then (tb 48 [2022352135,1518994867,69295017915,69194356217,258307137435,2156529047,2219969951,318436674975,352796415453,2201758377223,2200740955571,2200875966457,2201144401819,2201177949591]) else (tb 48 [4400070698247,4468247758259,4399764477433,4657461206939,4399763424693,4399830271413,4691820938647,4400301872605,4400467811805,6599799645447,6778973717939,6779040830969,6599725942167,6599759500765])) else (if i < 42 then (tb 48 [8798855932297,8986586883507,8986653996537,9081579487163,8985949349301,8799051163031,9124529153463,8799252493789,9210428503549,11065250379257,11254329606043,11064645084597,11288688027031,11064342312445]) else (tb 48 [11055685268989,11132994680285,11382270558111,13453419970459,13263701108149,13254742074807,13306281682327,13547907151325,13589883748255,15496547231157,17885120259479,17945249019357,17953570518495,20111189739913]))) else (if i < 84 then (if i < 70 then (tb 48 [22396213004681,24189867524481,24258516746633,24370253007241,24189965018375,24378842916103,24258280777141,24481921066391,24258347623869,24499100675999,24326832223709,26457339199873,26389996241289,26569713256841]) else (tb 48 [26389425267975,26578303165703,26458010510771,26647022632859,26457773532597,26431567521207,26500286997911,26741509813725,26758253477855,28742530236801,28743637795209,28589790700807,28743436428723,28940130416093])) else (if i < 98 then (tb 48 [30787035251975,30975913149703,30787844474291,31078991037847,31104760319391,32987098957063,33176043963655,33055549982131,33244763430811,33097558033815,35186961073415,35366275941811,35477104133527,35537233679837]) else (tb 48 [37386152102281,37384944117171,37386319855547,37572679067061,37710520673719,37796420023805,39824955387835,39816365394313,39772912379315,39585276002203,39867904982971,39677213042101,39875184190871,39935313737181])))) else (if i < 168 then (if i < 140 then (if i < 126 then (tb 48 [41850967975349,42075010917783,46291460318615,46316995245533,52777606046081,52957991528841,52777703539975,52966581437703,53069658547607,53086838157215,55044644135297,55164900050183,55070410769671,55045075068341]) else (tb 48 [55087588533655,55121746690015,57329835172225,57364225295623,57252285343165,57346539746781,59374340187399,59563218085127,59683472183199,59692061855135,61762305303815,61865382413719,64012901781435,64004311787913])) else (if i < 154 then (tb 48 [63960957347253,64098798953911,63961024193981,64107388628927,63995149055485,66263462471063,66065558169021,66280642080671,66185582376413,70480782976445,79320501313921,79167326094599,79167359644825,81365006329095]) else (tb 48 [81553884226823,81656961074583,81682730356127,83565473211655,83565506761881,83856050914711,85764697853883,85764664240521,85764798444729,85951827174839,86089467454903,86183956742143,88203467526075,88194877532553]))) else (if i < 196 then (if i < 182 then (tb 48 [87963754591385,88229237257401,88254130972055,88331440390111,90228773912511,99146104145159,99206233683097,99309309752797,101344388883719,101224771257521,103544184153351,103604313691289,105794780630971,105786190637449]) else (tb 48 [105604993541559,105759612364215,105974729834495,108122213482463,116737853662471,116704168936625,118981672348041,118937581806769,119007442138297,119016032072889,129983599914939,129745100014769,129745266734265,129745497927103])) else (if i < 210 then (tb 48 [130086679129535,130155398608381,131943418627249,131944222880921,132209705546937,131944357078423,131944420519327,132259932581279,132287011270079,134142643178911,134459563740575,136343208887703,136343238774175,138918578656441]) else (if i < 224 then (tb 48 [140738094443963,145378642014139,145138432406713,145464541357495,145550440707581,149914194580665,151975879551369,151736300893369,152001682896057,152018862765241,152145661818365,153935499031737,153935062561977,153935096116409]) else (tb 48 [153935189943735,154260802151863,156477307267465,158572244674953,158598048019641,160532131542201,160797748425913,160806338360505,160823512180119,160857167275447,163048506567049,167418431286715,167505944417465]))))))) >>> (48*(i%14)))%(1 <<< 48)
def p8 (i : Nat) := c8 i >>> 41
def v8 (i : Nat) : State := let c := c8 i; ⟨c.testBit 0,vals (c>>>13),reprice (v9 (c>>>41)).credits ((c>>>1)%4096)⟩
def c7 (i : Nat) := (((if i < 126 then (if i < 56 then (if i < 28 then (if i < 14 then (tb 27 [494063,994223,1018795,739499,764651,772267,387557,518629,543201,17131681,575649,148641,495531,495659]) else (tb 27 [716907,995499,749675,454563,520099,438177,528289,460513,17188385,575201,98985505,520227,17221345,71755489])) else (if i < 42 then (tb 27 [599777,46557675,495595,494827,494251,723563,1061035,798827,1076139,805611,421731,63334883,421025,436705]) else (tb 27 [71723489,419489,17172001,520163,17172065,435809,71722593,583393,591457,63333729,527585,558817,527009,550689]))) else (if i < 84 then (if i < 70 then (tb 27 [633323,633387,715627,748395,797547,649697,656993,854763,863147,871147,879531,887531,723419,46540059]) else (tb 27 [771675,723227,771419,779547,1002411,1067947,388247,63317271,71705559,86385431,66327,665773,493741,534689])) else (if i < 98 then (tb 27 [542625,427947,46557099,419809,436129,71722913,419297,632747,649121,673707,223131,747419,312603,100836443]) else (if i < 112 then (tb 27 [722843,46433563,730395,86156379,71599063,86278935,280747,371045,666987,494955,421155,519523,17065377,71722401]) else (tb 27 [567009,633195,656801,674155,379229,715101,279899,46368027,79971611,796059,698717,771483,787739,371799]))))) else (if i < 182 then (if i < 154 then (if i < 140 then (tb 27 [608427,477669,608875,624353,674603,608733,666065,763149,494033,723085,738573,543177,428495,715343]) else (tb 27 [80119053,698959,436681,682859,633295,715599,649673,674255,854927,869645,886029,379143,79913927,100885255])) else (if i < 168 then (tb 27 [813803,830351,854735,723399,86205191,665833,493801,534751,542751,632871,649247,673831,747545,755097]) else (tb 27 [722969,730521,280745,280537,79972249,102933593,90350681,608425,46441753,86286871,682153,763787,731275,739211]))) else (if i < 210 then (if i < 196 then (tb 27 [59032857,870283,80003783,46145537,608487,675303,708061,682215,763275,723147,738699,683559,708111,814695]) else (tb 27 [945885,904797,279061,945807,839247,869771,278919,278983,814503,896605,904605,822863,839055,254983])) else (if i < 224 then (tb 27 [338257,903517,910745,837967,172487,608657,838415,682385,764305,1043471,977807,664837,1019667,739729]) else (if i < 238 then (tb 27 [936847,953233,961423,977615,1010577,492805,526409,904015,969551,985935,904143,969679,1035215,746757]) else (tb 27 [1051535,953295,722181,1026959]))))))) >>> (27*(i%14)))%(1 <<< 27)
def v7 (i : Nat) : State := let c := c7 i; ⟨c.testBit 0,vals (c>>>1),[]⟩
theorem e10_0 : grange p v10 0 10 := link (len := 10) G11 p10 (by decide +kernel)
theorem e10_10 : grange p v10 10 11 := link (len := 1) G11 p10 (by decide +kernel)
theorem G10 : good p v10 11 := allGood (combine e10_0 e10_10)
theorem e9_0 : grange p v9 0 10 := link (len := 10) G10 p9 (by decide +kernel)
theorem e9_10 : grange p v9 10 20 := link (len := 10) G10 p9 (by decide +kernel)
theorem e9_20 : grange p v9 20 30 := link (len := 10) G10 p9 (by decide +kernel)
theorem e9_30 : grange p v9 30 40 := link (len := 10) G10 p9 (by decide +kernel)
theorem e9_40 : grange p v9 40 50 := link (len := 10) G10 p9 (by decide +kernel)
theorem e9_50 : grange p v9 50 60 := link (len := 10) G10 p9 (by decide +kernel)
theorem e9_60 : grange p v9 60 70 := link (len := 10) G10 p9 (by decide +kernel)
theorem e9_70 : grange p v9 70 77 := link (len := 7) G10 p9 (by decide +kernel)
theorem G9 : good p v9 77 := allGood (combine (combine (combine e9_0 e9_10) (combine e9_20 e9_30)) (combine (combine e9_40 e9_50) (combine e9_60 e9_70)))
theorem e8_0 : grange p v8 0 10 := link (len := 10) G9 p8 (by decide +kernel)
theorem e8_10 : grange p v8 10 20 := link (len := 10) G9 p8 (by decide +kernel)
theorem e8_20 : grange p v8 20 30 := link (len := 10) G9 p8 (by decide +kernel)
theorem e8_30 : grange p v8 30 40 := link (len := 10) G9 p8 (by decide +kernel)
theorem e8_40 : grange p v8 40 50 := link (len := 10) G9 p8 (by decide +kernel)
theorem e8_50 : grange p v8 50 60 := link (len := 10) G9 p8 (by decide +kernel)
theorem e8_60 : grange p v8 60 70 := link (len := 10) G9 p8 (by decide +kernel)
theorem e8_70 : grange p v8 70 80 := link (len := 10) G9 p8 (by decide +kernel)
theorem e8_80 : grange p v8 80 90 := link (len := 10) G9 p8 (by decide +kernel)
theorem e8_90 : grange p v8 90 100 := link (len := 10) G9 p8 (by decide +kernel)
theorem e8_100 : grange p v8 100 110 := link (len := 10) G9 p8 (by decide +kernel)
theorem e8_110 : grange p v8 110 120 := link (len := 10) G9 p8 (by decide +kernel)
theorem e8_120 : grange p v8 120 130 := link (len := 10) G9 p8 (by decide +kernel)
theorem e8_130 : grange p v8 130 140 := link (len := 10) G9 p8 (by decide +kernel)
theorem e8_140 : grange p v8 140 150 := link (len := 10) G9 p8 (by decide +kernel)
theorem e8_150 : grange p v8 150 160 := link (len := 10) G9 p8 (by decide +kernel)
theorem e8_160 : grange p v8 160 170 := link (len := 10) G9 p8 (by decide +kernel)
theorem e8_170 : grange p v8 170 180 := link (len := 10) G9 p8 (by decide +kernel)
theorem e8_180 : grange p v8 180 190 := link (len := 10) G9 p8 (by decide +kernel)
theorem e8_190 : grange p v8 190 200 := link (len := 10) G9 p8 (by decide +kernel)
theorem e8_200 : grange p v8 200 210 := link (len := 10) G9 p8 (by decide +kernel)
theorem e8_210 : grange p v8 210 220 := link (len := 10) G9 p8 (by decide +kernel)
theorem e8_220 : grange p v8 220 230 := link (len := 10) G9 p8 (by decide +kernel)
theorem e8_230 : grange p v8 230 237 := link (len := 7) G9 p8 (by decide +kernel)
theorem G8 : good p v8 237 := allGood (combine (combine (combine (combine e8_0 (combine e8_10 e8_20)) (combine e8_30 (combine e8_40 e8_50))) (combine (combine e8_60 (combine e8_70 e8_80)) (combine e8_90 (combine e8_100 e8_110)))) (combine (combine (combine e8_120 (combine e8_130 e8_140)) (combine e8_150 (combine e8_160 e8_170))) (combine (combine e8_180 (combine e8_190 e8_200)) (combine e8_210 (combine e8_220 e8_230)))))
theorem e7_0 : grange p v7 0 10 := emptyRange (len := 10) (by decide +kernel)
theorem e7_10 : grange p v7 10 20 := emptyRange (len := 10) (by decide +kernel)
theorem e7_20 : grange p v7 20 30 := emptyRange (len := 10) (by decide +kernel)
theorem e7_30 : grange p v7 30 40 := emptyRange (len := 10) (by decide +kernel)
theorem e7_40 : grange p v7 40 50 := emptyRange (len := 10) (by decide +kernel)
theorem e7_50 : grange p v7 50 60 := emptyRange (len := 10) (by decide +kernel)
theorem e7_60 : grange p v7 60 70 := emptyRange (len := 10) (by decide +kernel)
theorem e7_70 : grange p v7 70 80 := emptyRange (len := 10) (by decide +kernel)
theorem e7_80 : grange p v7 80 90 := emptyRange (len := 10) (by decide +kernel)
theorem e7_90 : grange p v7 90 100 := emptyRange (len := 10) (by decide +kernel)
theorem e7_100 : grange p v7 100 110 := emptyRange (len := 10) (by decide +kernel)
theorem e7_110 : grange p v7 110 120 := emptyRange (len := 10) (by decide +kernel)
theorem e7_120 : grange p v7 120 130 := emptyRange (len := 10) (by decide +kernel)
theorem e7_130 : grange p v7 130 140 := emptyRange (len := 10) (by decide +kernel)
theorem e7_140 : grange p v7 140 150 := emptyRange (len := 10) (by decide +kernel)
theorem e7_150 : grange p v7 150 160 := emptyRange (len := 10) (by decide +kernel)
theorem e7_160 : grange p v7 160 170 := emptyRange (len := 10) (by decide +kernel)
theorem e7_170 : grange p v7 170 180 := emptyRange (len := 10) (by decide +kernel)
theorem e7_180 : grange p v7 180 190 := emptyRange (len := 10) (by decide +kernel)
theorem e7_190 : grange p v7 190 200 := emptyRange (len := 10) (by decide +kernel)
theorem e7_200 : grange p v7 200 210 := emptyRange (len := 10) (by decide +kernel)
theorem e7_210 : grange p v7 210 220 := emptyRange (len := 10) (by decide +kernel)
theorem e7_220 : grange p v7 220 230 := emptyRange (len := 10) (by decide +kernel)
theorem e7_230 : grange p v7 230 240 := emptyRange (len := 10) (by decide +kernel)
theorem e7_240 : grange p v7 240 242 := emptyRange (len := 2) (by decide +kernel)
theorem G7 : good p v7 242 := allGood (combine (combine (combine (combine e7_0 (combine e7_10 e7_20)) (combine e7_30 (combine e7_40 e7_50))) (combine (combine e7_60 (combine e7_70 e7_80)) (combine e7_90 (combine e7_100 e7_110)))) (combine (combine (combine e7_120 (combine e7_130 e7_140)) (combine e7_150 (combine e7_160 e7_170))) (combine (combine e7_180 (combine e7_190 e7_200)) (combine (combine e7_210 e7_220) (combine e7_230 e7_240)))))
theorem b7_0 : range 7 v7 0 25 := base (a := 11) (b := 9) (len := 25) (by decide +kernel)
theorem b7_25 : range 7 v7 25 50 := base (a := 11) (b := 9) (len := 25) (by decide +kernel)
theorem b7_50 : range 7 v7 50 75 := base (a := 11) (b := 9) (len := 25) (by decide +kernel)
theorem b7_75 : range 7 v7 75 100 := base (a := 11) (b := 9) (len := 25) (by decide +kernel)
theorem b7_100 : range 7 v7 100 125 := base (a := 11) (b := 9) (len := 25) (by decide +kernel)
theorem b7_125 : range 7 v7 125 150 := base (a := 11) (b := 9) (len := 25) (by decide +kernel)
theorem b7_150 : range 7 v7 150 175 := base (a := 11) (b := 9) (len := 25) (by decide +kernel)
theorem b7_175 : range 7 v7 175 200 := base (a := 11) (b := 9) (len := 25) (by decide +kernel)
theorem b7_200 : range 7 v7 200 225 := base (a := 11) (b := 9) (len := 25) (by decide +kernel)
theorem b7_225 : range 7 v7 225 242 := base (a := 11) (b := 9) (len := 17) (by decide +kernel)
theorem h7 : range 7 v7 0 242 := (join (join (join b7_0 b7_25) (join b7_50 (join b7_75 b7_100))) (join (join b7_125 b7_150) (join b7_175 (join b7_200 b7_225))))
theorem H7 : stop 7 v7 242 := stopped G7 h7
theorem b8_0 : range 8 v8 0 6 := by apply SoloOrbit.move p 5 lib (tb 60 [5629777804265536,504475729693609376,522418671388270594,292103969682429966,3838501460574656,183708877141914787,513]) (len := 6) G7 H7 (jj [11,0,9,24,1,28,40,4,40] 0) <;> decide +kernel
theorem b8_6 : range 8 v8 6 12 := by apply SoloOrbit.move p 5 lib (tb 60 [183592162108410979,2578647261446409,113891813527554049,111573392327607309,85830695652451,36536840111554659,254029176347664,108886013019170,496236528174]) (len := 6) G7 H7 (jj [8,32,12,20,5,50,3,58,48,15,52,68,1,70,84,3,102,1] 12) <;> decide +kernel
theorem b8_12 : range 8 v8 12 18 := by apply SoloOrbit.move p 5 lib (tb 60 [74309637766225319,471857671025268160,86814248142998627,1689950448191488,50841417704046624,122728621764809760,108089073264067683,37207507877265504,8135324554475969,3401682289728,16260712931280321,36087120527373313]) (len := 6) G7 H7 (jj [72,100,98,92,112,60,80,108,92,82,94,17,116,13,120,152,1,172,9,156,180,1,196] 29) <;> decide +kernel
theorem b8_18 : range 8 v8 18 24 := by apply SoloOrbit.move p 5 lib (tb 60 [109232933418083,36135464747761731,109321255391705121,1688954485080067,36030377580573993,188028837699026992,1319414042539235,258077411456877601,1128134671115328,471933490082944066,5669794250784]) (len := 6) G7 H7 (jj [124,160,172,204,3,128,164,188,3,132,168,192,208,216,212,136,196,220,212,144,200,5,8,1,144,1] 52) <;> decide +kernel
theorem b8_24 : range 8 v8 24 30 := by apply SoloOrbit.move p 5 lib (tb 60 [113716475144962061,2712945388785059,262584380484068386,46348025044645089,171865867297,70815422873600]) (len := 6) G7 H7 (jj [224,1,32,228,1,200,244,248,5,16,3,148,0,48,116,224,3] 61) <;> decide +kernel
theorem b8_30 : range 8 v8 30 36 := by apply SoloOrbit.move p 5 lib (tb 60 [72057779808895008,468388656038838274,175922028319749,106314173442,72058693584158753,1108378016]) (len := 6) G7 H7 (jj [120,228,276,1,56,232,252,124,128,276,5,4,60,132,256,8,1,272,284,292,64,236,260,16,20,136,264,144,1,280,288,292] 70) <;> decide +kernel
theorem b8_36 : range 8 v8 36 42 := by apply SoloOrbit.move p 5 lib (tb 60 [15798243703128064,51805689434092544,110352484523835440,111922622594288673,520166859696245795]) (len := 6) G7 H7 (jj [140,240,268,148,24,152,1,28,72,156,1,160,164,304,80,168,244,32,272,1,172,276,308,312,1] 76) <;> decide +kernel
theorem b8_42 : range 8 v8 42 48 := by apply SoloOrbit.move p 5 lib (tb 60 [72058055795573760,15094145032290317,15510637918275]) (len := 6) G7 H7 (jj [36,176,316,40,92,1,180,308,188,304,184] 80) <;> decide +kernel
theorem b8_48 : range 8 v8 48 54 := by apply SoloOrbit.move p 5 lib (tb 60 [468831763989738912,478507474367810048,72072206591492512,33]) (len := 6) G7 H7 (jj [192,312,248,200,280,316,196,204,308,208,216,284,312,220,288,316] 81) <;> decide +kernel
theorem b8_54 : range 8 v8 54 60 := by apply SoloOrbit.move p 5 lib (tb 60 [122737397892293920,78885630066986092,123286460719116354,3379933204221315,578024293317739523,67109281]) (len := 6) G7 H7 (jj [212,292,296,300,23,336] 81) <;> decide +kernel
theorem b8_60 : range 8 v8 60 66 := by apply SoloOrbit.move p 5 lib (tb 60 [72092849347297346,49975002609489986,72515197033578509,90108345586810912,109250843026391040,469609229877019680,520166859728781408,428032]) (len := 6) G7 H7 (jj [324,340,9,328,126,344,364,7,348,352,376,210,356,368,336,392,1,360,384,396,408,1,332,214,400] 93) <;> decide +kernel
theorem b8_66 : range 8 v8 66 72 := by apply SoloOrbit.move p 5 lib (tb 60 [292103989989834765,7889450236485068,108157894780814400,37190999533944835,599247796844997,1162218183885861,3412885200995392,36064433437422688,181416960]) (len := 6) G7 H7 (jj [404,412,11,360,1,434,3,438,3,438,416,424,7,384,5,428,452,1,396,3] 104) <;> decide +kernel
theorem b8_72 : range 8 v8 72 78 := by apply SoloOrbit.move p 5 lib (tb 60 [1140208623956992,483469571486908845,193528441801760,83899405]) (len := 6) G7 H7 (jj [420,432,464,1,436,488,434,472,500,440,476,444,408,456,438,492,412] 125) <;> decide +kernel
theorem b8_78 : range 8 v8 78 84 := by apply SoloOrbit.move p 5 lib (tb 60 [1128113962516512,74311592944141313,2281715009536,1094688]) (len := 6) G7 H7 (jj [448,496,3,332,3,448,504,138,512,3,400,496,508,222,524,516] 126) <;> decide +kernel
theorem b8_84 : range 8 v8 84 90 := by apply SoloOrbit.move p 5 lib (tb 60 [110340458693069888,74323696196715906,87822463764797440,234200452075369568,70581345519686,38282865683791936,14743352490624034,33]) (len := 6) G7 H7 (jj [324,416,3,328,504,5,420,508,528,536,1,332,540,336,544,548,340,424,3,342,554,1,558] 132) <;> decide +kernel
theorem b8_90 : range 8 v8 90 96 := by apply SoloOrbit.move p 5 lib (tb 60 [1583297851360256,36030447360161792,74311595036409857,474004034760476834,2464]) (len := 6) G7 H7 (jj [344,428,512,1,346,514,566,432,552,354,1,436,564,356,444,358,364,452,5,544,566,576,1,548] 141) <;> decide +kernel
theorem b8_96 : range 8 v8 96 102 := by apply SoloOrbit.move p 5 lib (tb 60 [2266162198382594,9964357748802,72131330103642176,2465180668755970,223000751472052290,84512898267743265,72445722749928482,12553116716066]) (len := 6) G7 H7 (jj [368,584,456,372,460,5,532,1,558,464,528,552,588,1,468,556,592,376,472,384,342,554,604,3] 147) <;> decide +kernel
theorem b8_102 : range 8 v8 102 108 := by apply SoloOrbit.move p 5 lib (tb 60 [6803228264448,74309397074935874,78812993478985728,70577119299778,68360258]) (len := 6) G7 H7 (jj [380,480,560,596,532,608,388,484,600,558,612,142,572,1,520,616,3,524,536,130,576,1,488,146,564,620] 154) <;> decide +kernel
theorem b8_108 : range 8 v8 108 114 := by apply SoloOrbit.move p 5 lib (tb 60 [72233962642079746,2251837595975680,577586667243702272,1]) (len := 6) G7 H7 (jj [150,580,624,396,346,1,392,400,540,134,544,628,404,492,496,514,566,632,500,354,568,604,218,584,548,628] 158) <;> decide +kernel
theorem b8_114 : range 8 v8 114 120 := by apply SoloOrbit.move p 5 lib (tb 60 [471870911740392448,448185200009412704,72064205517238656,85676147276351490,216187089089203302,426400]) (len := 6) G7 H7 (jj [408,358,412,632,11,648,636,5,640,652,3] 159) <;> decide +kernel
theorem b8_120 : range 8 v8 120 126 := by apply SoloOrbit.move p 5 lib (tb 60 [439558807397348352,590266702447902733,109248575955895310,3486654485531008,483011507149779361,14746624]) (len := 6) G7 H7 (jj [656,648,672,644,676,1,420,680,474,464,7,502,684,500] 170) <;> decide +kernel
theorem b8_126 : range 8 v8 126 132 := by apply SoloOrbit.move p 5 lib (tb 60 [75363254701,36486207814828102]) (len := 6) G7 H7 (jj [696,1,508,700,290,634,524,1,696,414,704,1,708] 175) <;> decide +kernel
theorem b8_132 : range 8 v8 132 138 := by apply SoloOrbit.move p 5 lib (tb 60 [70437532928064,302165657592924546,2405181751712,78813062200760320,15094098209800256]) (len := 6) G7 H7 (jj [324,636,680,1,528,1,328,640,700,536,3,332,644,720,336,648,724,548,364,652,576,724,368,656,584] 178) <;> decide +kernel
theorem b8_138 : range 8 v8 138 144 := by apply SoloOrbit.move p 5 lib (tb 60 [70371968751616,37154699073683462,1196474809516032,37191015270975522,468375464014021729,6490125]) (len := 6) G7 H7 (jj [712,614,1,692,372,660,588,1,716,376,684,378,606,604,380,664,688,610,732,716,1,384,728,386,736,730,1,668] 182) <;> decide +kernel
theorem b8_144 : range 8 v8 144 150 := by apply SoloOrbit.move p 5 lib (tb 60 [2251801961562112,3591004976329728,13631488]) (len := 6) G7 H7 (jj [388,692,730,392,672,286,724,628,396,704,398,706,400,676,720,294,404,696,706,408,410] 186) <;> decide +kernel
theorem b8_150 : range 8 v8 150 156 := by apply SoloOrbit.move p 5 lib (tb 60 [74311663756724704,86884508945156098,223141557751060546,2346570622671341,85642148248488034,231412851552358,207618511]) (len := 6) G7 H7 (jj [1,644,744,3,676,636,3,640,744,3,644,764] 186) <;> decide +kernel
theorem b8_156 : range 8 v8 156 162 := by apply SoloOrbit.move p 5 lib (tb 60 [92394229898739727,223015117503070370,468908935632598214,2289251997784653,15887945169979458,72147824858431941,167795776]) (len := 6) G7 H7 (jj [648,768,652,3,768,656,756,5,668,1,660,780,5,760] 193) <;> decide +kernel
theorem b8_162 : range 8 v8 162 168 := by apply SoloOrbit.move p 5 lib (tb 60 [72130370178449602,74395226632034368,74808778289512867]) (len := 6) G7 H7 (jj [784,788,796,800,1,664,668,804,760,1,772,5,748,816,3] 202) <;> decide +kernel
theorem b8_168 : range 8 v8 168 174 := by apply SoloOrbit.move p 5 lib (tb 60 [72130370178464962,504403158332807366,809770606507130880,71914934534144]) (len := 6) G7 H7 (jj [820,828,808,752,824,776,832,672,676,764,768,1,808,494,488,704] 209) <;> decide +kernel
theorem b8_174 : range 8 v8 174 180 := by apply SoloOrbit.move p 5 lib (tb 60 [1562731658656,441461719356684355,16334359152115117,14756615291970]) (len := 6) G7 H7 (jj [458,708,416,680,1,840,452,490] 210) <;> decide +kernel
theorem b8_180 : range 8 v8 180 186 := by apply SoloOrbit.move p 5 lib (tb 60 [72092815990982688,73198888349073442,36204718879847521,7882433219267585]) (len := 6) G7 H7 (jj [486,1,468,728,1,460,1,846,470,476,478,480,688,482,690,736,692,694,1,496,696,498,698] 211) <;> decide +kernel
theorem b8_186 : range 8 v8 186 192 := by apply SoloOrbit.move p 5 lib (tb 60 [540803661087899648,371703651762374,72127964997290178,2]) (len := 6) G7 H7 (jj [504,700,744,1,720,860,520,748,620,1,860,22,302,752,266,864] 215) <;> decide +kernel
theorem b8_192 : range 8 v8 192 198 := by apply SoloOrbit.move p 5 lib (tb 60 [72746303190401024,3662756733978954,237778391859103073,288272363953589350,9016107321009152,21610489138416936,304225]) (len := 6) G7 H7 (jj [712,756,1,840,868,1,870,874,3,532,716,760,1,876,880,872,870] 217) <;> decide +kernel
theorem b8_198 : range 8 v8 198 204 := by apply SoloOrbit.move p 5 lib (tb 60 [1301830860614258,3596062373871629,104360583363,288239868044738816,10133374043065600,298479199183962402,222310403]) (len := 6) G7 H7 (jj [860,3,862,890,894,890,7,4,540,764,720,900,890,1,8,544,724,768,884,888,904,12,892] 222) <;> decide +kernel
theorem b8_204 : range 8 v8 204 210 := by apply SoloOrbit.move p 5 lib (tb 60 [327964856037670912,115053314726728800,225641126745558210,111685305322538150,185763728489]) (len := 6) G7 H7 (jj [16,1,896,908,888,892,912,1] 229) <;> decide +kernel
theorem b8_210 : range 8 v8 210 216 := by apply SoloOrbit.move p 5 lib (tb 60 [10242063624898658,322265424169123,5629501681762306,6776559796224,118691216173826147]) (len := 6) G7 H7 (jj [884,572,772,1,580,776,830,924,580,904,1,898,622,1,236,928,898,240,822,932] 231) <;> decide +kernel
theorem b8_216 : range 8 v8 216 222 := by apply SoloOrbit.move p 5 lib (tb 60 [2258467817523264,223141557679884354,37157516638947393,42864529528522785,295030896375136361,6]) (len := 6) G7 H7 (jj [780,1,592,784,844,602,788,936,848,796,798,852,876,878] 234) <;> decide +kernel
theorem b8_222 : range 8 v8 222 228 := by apply SoloOrbit.move p 5 lib (tb 60 [1125903130167296,46488770361630752,10423481977012480,108089802639909896,70370891661315]) (len := 6) G7 H7 (jj [800,802,936,592,1,880,882,938,594,596,732,804,878,1,940,882,1,946,1,616,816,934,624] 235) <;> decide +kernel
theorem b8_228 : range 8 v8 228 234 := by apply SoloOrbit.move p 5 lib (tb 60 [175921927553024,3401614098433]) (len := 6) G7 H7 (jj [824,270,924,832,834,864,624,1,908,910,866,626,256,902,956,906,260,930,910] 239) <;> decide +kernel
theorem b8_234 : range 8 v8 234 237 := by apply SoloOrbit.move p 5 lib (tb 60 [223139734903324672,9229]) (len := 3) G7 H7 (jj [296,1,914,1,960,922,964] 240) <;> decide +kernel
theorem h8 : range 8 v8 0 237 := (join (join (join (join (join b8_0 b8_6) (join b8_12 (join b8_18 b8_24))) (join (join b8_30 b8_36) (join b8_42 (join b8_48 b8_54)))) (join (join (join b8_60 b8_66) (join b8_72 (join b8_78 b8_84))) (join (join b8_90 b8_96) (join b8_102 (join b8_108 b8_114))))) (join (join (join (join b8_120 b8_126) (join b8_132 (join b8_138 b8_144))) (join (join b8_150 b8_156) (join b8_162 (join b8_168 b8_174)))) (join (join (join b8_180 b8_186) (join b8_192 (join b8_198 b8_204))) (join (join b8_210 b8_216) (join b8_222 (join b8_228 b8_234))))))
theorem H8 : stop 8 v8 237 := stopped G8 h8
theorem b9_0 : range 9 v9 0 6 := by apply SoloOrbit.move p 5 lib (tb 60 [122832047901346913,1128170872995939,297276062007591362,122836581152227342,72092854653132001,253345106170479630,255622195281245287,73219812222830816,19633980244526094,253362698878763041,186019886272722023,182471719963923683,180184838996772129,180184672462083073,36104664568201248,113891813527554112,2325481090188301,2324404121960546,72166552428973475,37158098542462978,496136356864]) (len := 6) G8 H8 (jj [25,42,1,50,25,24,1,88,0,36,56,92,17,4,40,60,96,116,15] 0) <;> decide +kernel
theorem b9_6 : range 9 v9 6 12 := by apply SoloOrbit.move p 5 lib (tb 60 [37191015202849831,253370810330480673,111499277331660807,252709725337597952,73259429033674818,249768568927458,108144699605712962,48448915833455649,400155199986371689,15845064249016323,12878581306852385,5805426766676131,108206344239156229,2746580127036517,36029938408096769,44375190860366849,758856991844244483,74416080878567426,73185695183735872,3838810734572640,3483461211981827,17626963193857]) (len := 6) G8 H8 (jj [12,64,100,120,148,3,164,7,16,48,68,152,180,1,176,200,72,76,128,156,184,164,204,5,20,52,80,104,24,1,132,160,192,176,208,216,32,84,108,88,1,140,172,196,200,212,216,1,74,17] 45) <;> decide +kernel
theorem b9_12 : range 9 v9 12 18 := by apply SoloOrbit.move p 5 lib (tb 60 [37191015202849831,476298991885320225,73219813297619168,1145072644097024,2251870755109317,3843247401109666,195979222440971431,110340495121581058,111466772986988610,49613331902772323,255016749810257090,506691277432031234,7889037919624194,36100300776440896,36081608521973792,74385328940588096,181277760911815909,73253868062917794,74382032488169538,1161154139326529,1196339552649282,13664675]) (len := 6) G8 H8 (jj [15,256,9,86,5,260,1,312,228,268,316,9,232,272,320,7,234,366,1,322,370,236,276,5,352,1,370,240,280,336,356,11] 67) <;> decide +kernel
theorem b9_18 : range 9 v9 18 24 := by apply SoloOrbit.move p 5 lib (tb 60 [2324369730765893,2251870747822242,178123064742976,74417217294349472,72128068011952576,108089693252452418,2469574056558624,74487516889159746,37371513491436742,72129131113973793,1161188468668491,3390242202695009,193021516822120512,81854466,72059243513000973,576545428657406016]) (len := 6) G8 H8 (jj [244,284,324,1,340,58,360,376,13,288,328,344,78,364,380,396,424,3,292,90,368,428,248,296,256,234,366,404,436,448,3,252,304,260,348,82,372,384,352,440,452,456,264,308,332,312,322,388,370,444,460] 104) <;> decide +kernel
theorem b9_24 : range 9 v9 24 30 := by apply SoloOrbit.move p 5 lib (tb 60 [108159029794048067,72163597458246765,14006681954486659,109247510806036590,108547124459113581,111465225802222624,508026329006179,1196344014287872,2254069773110336,106003127435342,517986600146569602,15094164882857996,74381963835736256,110340458682517506,1233653122271266,432380854906423682,437268908]) (len := 6) G8 H8 (jj [13,298,3,288,7,214,462,1,328,3,508,228,464,488,512,3,344,3,236,468,1,380,1,540,240,472,492,1,528,406,1,396,9] 116) <;> decide +kernel
theorem b9_30 : range 9 v9 30 36 := by apply SoloOrbit.move p 5 lib (tb 60 [216172784261267520,506654959589196192,17627619963904,6769707050860610,39409177940035618,111584041732441091,37191084965639585,72057609540124675,14293657662477]) (len := 6) G8 H8 (jj [244,476,496,516,532,130,438,544,424,7,248,500,250,450,560,448,252,480,504,210,458,548,540,580,452,1,256,520,258,568,584,596,522,260,484,536,218,588,264,524,508,592,522] 145) <;> decide +kernel
theorem b9_36 : range 9 v9 36 42 := by apply SoloOrbit.move p 5 lib (tb 60 [476331597830883399,92410910579101095,89137579645539392,111569727715868739,74733911170711971,80026236255997382,80122526035052704,180320496511942738,506725397758542917,73256063895406594,1197439635750946,2322620616900706,72130230607841282,5699956392495106,6969222676788384,77757533386901666,222032291307100358,6]) (len := 6) G8 H8 (jj [5,484,464,600,7,468,5,624,472,1,612,9,476,604,1,616,628,9,608,632,672,1] 150) <;> decide +kernel
theorem b9_42 : range 9 v9 42 48 := by apply SoloOrbit.move p 5 lib (tb 60 [110352933427677666,468831758098382286,469502906935515346,541559435739347981,75435754509110272,72601315694808161,175940115169709]) (len := 6) G8 H8 (jj [652,480,484,620,636,624,680,684,310,3,292,520,1,268,488,3,276,3,698,294] 173) <;> decide +kernel
theorem b9_48 : range 9 v9 48 54 := by apply SoloOrbit.move p 5 lib (tb 60 [74311629383173153,37155830831808590,37192114714477601,108886044476449,36500659353190819,37384484816896,504932470216459680,16328883705394208,498628537254336,481083536416,2162366479]) (len := 6) G8 H8 (jj [280,492,1,704,282,1,706,726,494,568,3,722,1,284,496,692,286,712,714,498,584,694,1,300,302,728,304,504,306,506,596,312,508,314,740,510,316,512,600,3,536] 180) <;> decide +kernel
theorem b9_54 : range 9 v9 54 60 := by apply SoloOrbit.move p 5 lib (tb 60 [74379831317430338,72130198314680386,50667694833271872,2252162807695776,2258605258774991,218497151848749122,73401410358064326,469500261656756802,2330965759231407,288245838671906883,45037131496300643,469500373092109411]) (len := 6) G8 H8 (jj [324,516,604,692,744,142,446,3,428,3,594,588,740,748,34,756,608,696,110,390,226,760,332,524,700,334,526,336,528,612,704,11] 188) <;> decide +kernel
theorem b9_60 : range 9 v9 60 66 := by apply SoloOrbit.move p 5 lib (tb 60 [288758230855720960,113821449344798979,75557786259456008,111479563734765132,289461932357946787,504967586761875560,111682453430704128,219556082577670563,288234191364200456,3838501407771650,9012971980469411,288234207301440840,108406455545111552,118506737903075429,11477389578084645]) (len := 6) G8 H8 (jj [0,340,532,616,744,13,758,708,748,772,792,3,750,822,826,796,1,822,1,20,348,620,536,804,828,822,1,24,352,540,624,1,808,820,832,28,812,824] 198) <;> decide +kernel
theorem b9_66 : range 9 v9 66 72 := by apply SoloOrbit.move p 5 lib (tb 60 [74309393921081345,186056102335742021,36489669567881217,79075956241106080,256040182701096966,180461957736008941,125156516479321093,122832019880222720,297351938688787555,111790821053833221,74381963766597698,74380930895054850,108088591155987520,74590903221649518,288521817602129920,288513225786426408,36030205868903713,87890561486301472,36380675438616896,1134697345450304,48355180552]) (len := 6) G8 H8 (jj [92,376,544,628,674,712,1,798,1,808,1,430,1,632,634,716,832,834,104,384,548,636,830,834,1,552,640,720,768,414,1,790,3,400,1,578,572,1,736,392,556,644,650,724,864,778,9,780,870,874,402,408,564,656,658,732,572,410,896,900,780,1,898,902,782,906,566,574] 211) <;> decide +kernel
theorem b9_72 : range 9 v9 72 77 := by apply SoloOrbit.move p 5 lib (tb 60 [2147485696,288512128153878536,1126071713931269,2744381291369472,5629504906232069,471857622673526016,103910401,13972275200]) (len := 5) G8 H8 (jj [416,664,146,844,1,858,1,432,112,420,668,678,752,908,802,850,9,816,766,914,434,132,440,580,680,682,588,804,134,442,928,808,1,806,930,810,938,582,590,136,138,852,932,816,854,934,818,220,1,936,838,862,1] 227) <;> decide +kernel
theorem h9 : range 9 v9 0 77 := (join (join (join b9_0 (join b9_6 b9_12)) (join b9_18 (join b9_24 b9_30))) (join (join b9_36 (join b9_42 b9_48)) (join (join b9_54 b9_60) (join b9_66 b9_72))))
theorem H9 : stop 9 v9 77 := stopped G9 h9
theorem b10_0 : range 10 v10 0 6 := by apply SoloOrbit.move p 5 lib (tb 60 [360334160483913953,256040222298482720,506656059973405933,38632991401377824,2322239499339841,38358698668001346,2287052940904514,3638528155130914,2324403081780231,74380313443631138,506657159319193603,74346882475822082,471861362518163520,1233655271165315,1129301724400002,542721155707320396,87892762717882594,74311629451527232,122831083644454977,74945152325623207,510051830636480577,38281939514328096,1162424390584322,252237898484580385,7895847517195683,37191016277672961,36642324611104800,7953936319414320,74387530046242882,476328265038956544,2787780768828839,78179676930082818,32800]) (len := 6) G9 H9 (jj [29,10,17,44,7,34,86,5,76,9,96,17,48,100,3,50,5,186,190,102,132,3,182,1,52,104,144,180,1,42,94,5,80,1,142,136,1,208] 0) <;> decide +kernel
theorem b10_6 : range 10 v10 6 11 := by apply SoloOrbit.move p 5 lib (tb 60 [75437570091158639,111570758505431426,3381115397180515,289400553148096515,513693035203233024,288231724201542656,41731038266785858,188028837692869863,288266943511829605,5806015212855461,38326948158506149,360782750422206720,360324264854825000,108130372630618120,288231545624757261,542859747825549378,36204758613139616,45317751498249376,180145359523323905,180602653276910693,506654958154678383,176030316923906,471861362616860837,291890001186294787,1689950454027520]) (len := 5) G9 H9 (jj [0,56,108,148,184,212,13,222,12,64,112,152,166,188,1,250,3,256,226,82,68,116,156,158,192,1,236,70,1,238,282,118,1,278,16,72,120,160,162,196,216,1,240,18,74,264,1,242,266,294,122,3,218,290,36,88,128,172,174,204,136,252,38,90,272,256,1,296,254,274,258,306,130,138] 59) <;> decide +kernel
theorem h10 : range 10 v10 0 11 := (join b10_0 b10_6)
theorem H10 : stop 10 v10 11 := stopped G10 h10
theorem b11_0 : range 11 v11 0 1 := by apply SoloOrbit.move p 5 lib (tb 60 [74590870144780330,299637844121485312,180496939066130753,252315283137600737,45044828077039840,537937344]) (len := 1) G10 H10 (jj [7,14,5,2,6,5,26,30,10,1,22] 0) <;> decide +kernel
theorem h11 : range 11 v11 0 1 := b11_0
theorem H11 : stop 11 v11 1 := stopped G11 h11
theorem closed : RootGlue.obligation 4026 := Boost4026.finish (H11 0 (by decide))
end Abs2Literal

namespace Oracle4090

open OneNotParam.Table124760 OneNotParam.Projection124760
open SemanticStart EmitCredit

def Geometry (s : Finset Nat) (v : View) : Prop :=
  let n := v.mask
  n &&& M2 = n ∧ M60 &&& n ≠ 0 ∧ M60 &&& n ≠ n ∧
  FastRectangle.value v.yes v.no n = M2 ∧ FastRectangle.value v.yes v.no (M60 &&& n) = M60 ∧
  ∀ x ∈ s, Available v.model.bank.toFinset (FastRectangle.value v.yes v.no (x &&& n))

instance (s : Finset Nat) (v : View) : Decidable (Geometry s v) := by unfold Geometry; infer_instance

def prove (a b k : Nat) (ws : List Nat) (book : List View)
    (nd : ws.Nodup) (sub : ∀ l ∈ ws.sublists.filter (rootAt k), l = ws)
    (geo : ∀ v ∈ book, Geometry ws.toFinset v)
    (check : scan a b k true ws (credits book) = false) : Model := by
  refine ⟨k,ws,CreditStart.noBuild nd sub ?_⟩
  intro run
  have ok : Valid true ws (credits book) := ready (by
    intro v hv
    obtain ⟨hn,h0,h1,mask,target,stock⟩ := geo v hv
    exact ⟨⟨hn,h0,h1⟩,FastRectangle.rowLen _ _,(FastRectangle.packed _ _ _).trans mask,
      (FastRectangle.packed _ _ _).trans target,fun x hx => (FastRectangle.packed _ _ _) ▸ stock x hx⟩)
  rw [complete a b k nd run ok] at check
  cases check

def fits (m t cap : Nat) (s : Finset Nat) (n : Nat) (ys ns : List Nat) (v : Model) : Prop :=
  n &&& m = n ∧ t &&& n ≠ 0 ∧ t &&& n ≠ n ∧ cap ≤ v.cap + (s.filter (Cst n)).card ∧
  FastRectangle.value ys ns n = M2 ∧ FastRectangle.value ys ns (t &&& n) = M60 ∧
  ∀ w ∈ s, Available v.bank.toFinset (FastRectangle.value ys ns (w &&& n))

instance (m t cap : Nat) (s : Finset Nat) (n : Nat) (ys ns : List Nat) (v : Model) :
    Decidable (fits m t cap s n ys ns v) := by unfold fits; infer_instance

theorem excludes {m t cap n k u : Nat} {s : Finset Nat} {ys ns : List Nat} {v : Model}
    (fit : fits m t cap s n ys ns v) (hk : k ≤ cap) (hu : u ≤ 1) (run : Min Z0 m t k u s) : False := by
  obtain ⟨hn,h0,h1,save,mask,tg,stock⟩ := fit
  obtain ⟨q,y,hq,hy,sol⟩ := run.const hn h0 h1
  apply v.excludes
  apply build_mono (k := q) _ (by omega)
  have hm := (FastRectangle.packed _ _ _).trans mask
  apply projectedBuild (FastRectangle.rowLen ys ns) hm ((FastRectangle.packed _ _ _).trans tg) sol (hy.trans hu) v.bank.toFinset
  rintro x (⟨w,hw,rfl⟩ | fixed)
  · rw [FastRectangle.packed]
    exact stock w hw
  · rcases fixed with rfl | hx
    · exact Or.inl (pack_zero _)
    · have eq : x = n := hx
      exact Or.inr (Or.inl (eq ▸ hm))

end Oracle4090

namespace ZeroBase

def supply : List Nat := [4032,16515072,1056964608,67645734912,1090785345,2181570690,4363141380,8726282760,17452565520,34905131040]
def wideSupply : List Nat := [137438957504,274894422016,550812778496,1167157362688,1090785345,2181570690,4363141380,8726282760,17452565520,34905131040]

def extend (v : Nat) : Nat :=
  if v = 4032 then 137438957504 else if v = 16515072 then 274894422016 else if v = 1056964608 then 550812778496 else if v = 67645734912 then 1167157362688 else v

end ZeroBase


namespace ZeroDuplicate

open OneNotParam.Projection124760
open ZeroBase

def pairs : List (Nat × Nat) := [(29,0),(7,1),(21,2),(16,3),(0,4),(11,5)]

def lose (j : Nat) :=
  2199023255551 ^^^ (1090785345 <<< j)

def emptyPoint (r : Nat) : Nat :=
  if r = 0 ∨ r = 2 then 36 else if r = 1 then 37 else 35+r

def rows (j : Nat) := (List.range 41).map fun i =>
  if i < 36 ∧ i % 6 = j then emptyPoint (i/6) else i

def goal (b : Nat) := 14514288807 + (b <<< 36)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem facts : ∀ p ∈ pairs,
    lose p.2 &&& 2199023255551 = lose p.2 ∧ goal p.1 &&& lose p.2 ≠ 0 ∧
    goal p.1 &&& lose p.2 ≠ lose p.2 ∧
    0 < (wideSupply.toFinset.filter (Cst (lose p.2))).card ∧
    pack (rows p.2) (lose p.2) = 2199023255551 ∧
    pack (rows p.2) (goal p.1 &&& lose p.2) = goal p.1 ∧
    ∀ a ∈ wideSupply.toFinset,
      pack (rows p.2) (a &&& lose p.2) = 0 ∨
      pack (rows p.2) (a &&& lose p.2) = 2199023255551 ∨
      pack (rows p.2) (a &&& lose p.2) ∈ wideSupply.toFinset := by
  decide +kernel

theorem close {b j k t : Nat} (pair : (b,j) ∈ pairs)
    (h : Min Z0 2199023255551 (goal b) k t wideSupply.toFinset) : False := by
  obtain ⟨hn,hz,ho,paid,mask,target,roots⟩ := facts (b,j) pair
  exact TwinRow.eliminate (rows j) hn hz ho paid mask target roots h

end ZeroDuplicate


namespace ZeroFirst

open OneNotParam.Projection124760

def residualOne (s : Finset Nat) (a : Nat) : Finset (Finset Nat) := {s, s.erase a}

def residualTwo (s : Finset Nat) (a b : Nat) : Finset (Finset Nat) :=
  (residualOne s a).biUnion (fun v => residualOne v b)

def unary (m : Nat) (s : Finset Nat) (a : Nat) : Finset (Bool × Finset Nat) :=
  let z := a ^^^ m
  if z = 0 ∨ z = m ∨ z ∈ s then ∅
  else (residualOne s a).image (fun v => (true, insert z v))

def binary (m : Nat) (s : Finset Nat) (a b : Nat) (d : Bool) : Finset (Bool × Finset Nat) :=
  let z := op d a b
  if a = b ∨ z = 0 ∨ z = m ∨ z ∈ s then ∅
  else (residualTwo s a b).image (fun v => (false, insert z v))

def children (m : Nat) (s : Finset Nat) : Finset (Bool × Finset Nat) :=
  s.biUnion (unary m s) ∪
    s.biUnion (fun a => s.biUnion (fun b => Finset.univ.biUnion (binary m s a b)))

private theorem oneMem (a : Nat) (u : Finset Nat) : u ∈ residualOne (insert a u) a := by
  by_cases h : a ∈ u <;> simp [residualOne, h]

private theorem twoMem (a b : Nat) (u : Finset Nat) : u ∈ residualTwo (insert a (insert b u)) a b :=
  Finset.mem_biUnion.mpr ⟨insert b u, oneMem a _, oneMem b _⟩

private theorem isFresh {z m : Nat} {s : Finset Nat} (h : z ∉ C m (s : Set Nat)) :
    ¬ (z = 0 ∨ z = m ∨ z ∈ s) := by
  rintro (hz | hz | hz)
  · exact h (Or.inr (Or.inl hz))
  · exact h (Or.inr (Or.inr hz))
  · exact h (Or.inl hz)

private theorem unaryMem {m a : Nat} {u : Finset Nat}
    (fresh : a ^^^ m ∉ C m (insert a u : Finset Nat)) :
    (true, insert (a ^^^ m) u) ∈ children m (insert a u) := by
  apply Finset.mem_union_left
  apply Finset.mem_biUnion.mpr
  refine ⟨a, by simp, ?_⟩
  simp only [unary, ite_eq_right (isFresh fresh)]
  exact Finset.mem_image.mpr ⟨u, oneMem a u, rfl⟩

private theorem binaryMem {m a b : Nat} {d : Bool} {u : Finset Nat} (ne : a ≠ b)
    (fresh : op d a b ∉ C m (insert a (insert b u) : Finset Nat)) :
    (false, insert (op d a b) u) ∈ children m (insert a (insert b u)) := by
  apply Finset.mem_union_right
  refine Finset.mem_biUnion.mpr ⟨a, by simp, Finset.mem_biUnion.mpr ⟨b, by simp, ?_⟩⟩
  apply Finset.mem_biUnion.mpr
  refine ⟨d, Finset.mem_univ _, ?_⟩
  have h := not_or.mpr ⟨ne, isFresh fresh⟩
  simp only [binary, ite_eq_right h]
  exact Finset.mem_image.mpr ⟨u, twoMem a b u, rfl⟩

theorem excludeChildren {m goal cap k t : Nat} {s : Finset Nat}
    (hg : goal ∉ s) (hk : k ≤ cap + 1) (ht : t ≤ 1)
    (reject : ∀ p ∈ children m s, ∀ l ≤ cap, ∀ v ≤ (if p.1 then 0 else 1),
      ¬ Min Z0 m goal l v p.2) (h : Min Z0 m goal k t s) : False := by
  rcases h with ⟨live, minimal⟩
  cases live with
  | stop => exact hg (by simp)
  | @un l v a u tail =>
    have step : Un m a (insert a u) (insert (a ^^^ m) u) := ⟨u,rfl,rfl⟩
    exact reject _ (unaryMem (step.fresh tail minimal)) l (by omega) v
      (by change v ≤ 0; omega) (step.min tail minimal)
  | @bi l v d a b u ne ok tail =>
    have step : Bi Z0 d a b (insert a (insert b u)) (insert (op d a b) u) := ⟨ne,u,rfl,rfl,ok⟩
    exact reject _ (binaryMem ne (step.fresh tail minimal)) l (by omega) _ ht (step.min tail minimal)

end ZeroFirst


namespace ZeroGate

open OneNotParam.Projection124760 OneNotParam.Table124760
open CounterCore ChainWide

theorem monotoneSol {q u m T : Nat} {S : Set Nat} (h : Sol Z0 m T q u S)
    (i j : Nat) (hn : u = 0) (ok : ∀ x ∈ S, ord i j x) : ord i j T := by
  induction h with
  | done ht => exact ok _ ht
  | un ha rest ih => omega
  | @bi q u s d a b ha hb hd rest ih =>
    apply ih hn
    rintro x (rfl | hx)
    · have pa := ok a ha
      have pb := ok b hb
      unfold ord at *
      cases d
      · simp only [op_bit, Bool.cond_false, Bool.and_eq_true]
        intro v
        exact ⟨pa v.1,pb v.2⟩
      · simp only [op_bit, Bool.cond_true, Bool.or_eq_true]
        intro v
        exact v.imp pa pb
    · exact ok _ hx

def area : Nat := 2043040759854
def tg : Nat := 2006288171046
def stock : List Nat := [2181562370, 4363124740, 8726249480, 34904997920, 274889965568, 550527565824, 1148903751680]
def vp : List (Nat × Nat) := [(39,25),(39,26),(36,3),(38,23),(5,23),(1,25),(1,31)]

def basis (x bits : Nat) : Finset Nat :=
  insert x (((stock.zipIdx.filter fun e => bits.testBit e.2).map Prod.fst).toFinset)

def Demand (p : Bool × Finset Nat) := ∀ k ≤ 9, ∀ t ≤ (if p.1 then 0 else 1),
  ¬ Min Z0 area tg k t p.2

abbrev Entry := {p : Bool × Finset Nat // Demand p}

def same (flag : Bool) (s : Finset Nat) (i j : Nat)
    (facts : area.testBit i = area.testBit j ∧ tg.testBit i ≠ tg.testBit j ∧
     ∀ x ∈ s, x.testBit i = x.testBit j) : Entry :=
  ⟨(flag,s), fun _ _ _ _ h => facts.2.1 (h.1.sol.agrees i j facts.1 facts.2.2)⟩

def ordered (s : Finset Nat) (i j : Nat) (facts : tg.testBit i = true ∧ tg.testBit j = false ∧
    ∀ x ∈ s, !x.testBit i || x.testBit j = true) : Entry := by
  refine ⟨(true,s), ?_⟩
  intro k hk t ht h
  have nz : t = 0 := Nat.eq_zero_of_le_zero ht
  have base : ∀ x ∈ s, ord i j x := by
    intro x hx hi
    simpa [hi] using facts.2.2 x hx
  have eq := monotoneSol h.1.sol i j nz base facts.1
  rw [facts.2.1] at eq
  contradiction

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem project (reject : ∀ k ≤ 10, ∀ t ≤ 1, ¬ Min Z0 area tg k t stock.toFinset)
    {k t : Nat} (hk : k ≤ 13) (ht : t ≤ 1)
    (h : Min Z0 2199023255551 2144818067623 k t ZeroBase.wideSupply.toFinset) : False := by
  have fr := h.const (n := area) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  obtain ⟨q,u,hq,hu,hs⟩ := fr
  have pay : (ZeroBase.wideSupply.toFinset.filter (Cst area)).card = 3 := by decide +kernel
  have run : Sol Z0 area tg q u (C area stock.toFinset) := by
    apply hs.mono le_rfl le_rfl
    rintro x (⟨a,ha,rfl⟩ | hv)
    · have members : ∀ a ∈ ZeroBase.wideSupply.toFinset,
          a &&& area = 0 ∨ a &&& area = area ∨ a &&& area ∈ stock.toFinset := by decide +kernel
      rcases members a ha with he | he | he
      · simp [C,he]
      · simp [C,he]
      · exact sub_C _ _ he
    · exact Or.inr hv
  apply rootCases (cap := 10) area tg stock vp (by omega) (by omega) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) run
  intro l hl q hq u hu hlive
  have one : ∀ l ∈ stock.sublists.filter (fun l => vp.all (fun p =>
      l.any (fun w => w.testBit p.1 != w.testBit p.2))), l = stock := by decide +kernel
  exact reject q hq u hu (one l hl ▸ hlive)

end ZeroGate


namespace ZeroDirect
open CounterCore OneNotParam.Table124760

abbrev packed := CreditWords.packed
abbrev pool := CreditWords.pool
def atom (a b k : Nat) (ws : List Nat) (verified : FastStream.verify a b k (pool a b ws) = true) : Machine :=
  ⟨a,b,k,pool a b ws,FastStream.checked verified⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b4 : Machine := atom 3 6 7 [52,98,321,388] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b5 : Machine := atom 7 5 8 [832,1548,2160,3074,168] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b6 : Machine := atom 6 6 8 [416,780,2562,3120,1096] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b8 : Machine := atom 6 6 8 [162,408,1041,2308,3616] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def n0 : Machine := atom 4 2 4 [40,20,26] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def n1 : Machine := atom 7 5 7 [800,2316,3136,138,720] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def n2 : Machine := atom 11 5 7 [4138,13568,16524,50688,10432,34864] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def n3 : Machine := atom 7 5 7 [560,836,3136,3696,392,2210] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def n4 : Machine := atom 7 5 7 [268,2848,3136,202,656] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def n5 : Machine := atom 7 5 7 [536,864,888,3136,388,2194] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def n6 : Machine := atom 7 5 7 [268,864,3136,3936,656,2186] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def n8 : Machine := atom 7 4 7 [800,1088,1354,140,720] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def n10 : Machine := atom 9 6 8 [2060,5152,6592,24832,656,24522] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def n11 : Machine := atom 6 5 7 [784,1056,1700,200,1106] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def n13 : Machine := atom 9 7 8 [5408,6336,18444,57600,7882,33424] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def n18 : Machine := atom 9 6 8 [6272,21600,24832,25868,592,2826] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def n20 : Machine := atom 6 5 7 [304,392,1568,370,1220] (by decide +kernel)

open SemanticStart
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z0 : Model := ordinary (⟨8,4,7,pool 8 4 [642,1560,2272,3076,336],FastStream.checked (by decide +kernel)⟩ : Machine) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z1 : Model := ordinary (⟨7,5,7,pool 7 5 [338,560,2092,3136,392],FastStream.checked (by decide +kernel)⟩ : Machine) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z2 : Model := ordinary (⟨2,4,4,pool 2 4 [24,34,22],FastStream.checked (by decide +kernel)⟩ : Machine) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z3 : Model := ordinary (⟨9,5,6,pool 9 5 [3392,5162,12672,2572,8752],FastStream.checked (by decide +kernel)⟩ : Machine) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z4 : Model := ordinary (⟨7,5,6,pool 7 5 [332,800,3136,938,2704],FastStream.checked (by decide +kernel)⟩ : Machine) (by decide +kernel)
def b1views : List View := [⟨packed 8 8 54911,[0,8,16,24,32,40,48],[325,326,328,330,331],z1⟩,⟨packed 8 8 19329,[0,56],[324,325,327,330],z2⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b1 : Model := Oracle4090.prove 8 8 9 (pool 8 8 [1106,3592,12336,32812,49344,10624]) b1views
  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b7views : List View := [⟨packed 9 7 11835,[0,7,21,35,28],[324,325,326,328],ordinary K3_3_206_2_3_6.machine (by decide +kernel)⟩,⟨packed 9 7 38605,[0,14,21,49,42],[324,325,327,330],ordinary K3_3_206_2_3_6.machine (by decide +kernel)⟩,⟨packed 9 7 58359,[0,7,14,28,35,42,49,56],[324,328,329,330],z0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b7 : Model := Oracle4090.prove 9 7 9 (pool 9 7 [7176,10498,24624,33216,53252,680]) b7views
  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b10views : List View := [⟨packed 8 8 45541,[0,16,40,48,56],[324,328,329,331],ordinary K3_3_285_2_2_6.machine (by decide +kernel)⟩,⟨packed 8 8 31935,[0,24,8,32,16,40,56],[326,327,328,329,330],ordinary n1 (by decide +kernel)⟩,⟨packed 8 8 8063,[0,8,24,32,40,16,48],[327,326,328,324,325],ordinary n1 (by decide +kernel)⟩,⟨packed 8 8 9357,[0,16,24,56],[326,329],ordinary n0 (by decide +kernel)⟩,⟨packed 8 8 2403,[0,40,8,48],[327,324],ordinary n0 (by decide +kernel)⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b10 : Model := Oracle4090.prove 8 8 9 (pool 8 8 [1560,5252,6240,18450,57472,33600]) b10views
  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def n12views : List View := [⟨packed 12 8 297506,[8,72,40,88],[327,330],ordinary n0 (by decide +kernel)⟩,⟨packed 12 8 716437,[0,72,16,80,32,56,88],[327,325,326,329,331],ordinary n4 (by decide +kernel)⟩,⟨packed 12 8 199233,[0,72,48,88],[328,329],ordinary n0 (by decide +kernel)⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def n12 : Model := Oracle4090.prove 12 8 9 (pool 12 8 [9228,49200,101888,549248,919552,69952,368170]) n12views
  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def n17views : List View := [⟨packed 12 8 149649,[0,32,56,88],[326,329],ordinary n0 (by decide +kernel)⟩,⟨packed 12 8 454293,[0,72,16,80,32,56,88],[327,325,326,329,330],ordinary n1 (by decide +kernel)⟩,⟨packed 12 8 760435,[0,8,32,40,48,72,88],[324,327,328,329,331],z4⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def n17 : Model := Oracle4090.prove 12 8 9 (pool 12 8 [24960,51248,99840,271372,919552,103978,594240]) n17views
  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def n21views : List View := [⟨packed 10 8 186325,[0,48,56,64,16,32,72],[326,328,324,329,331],ordinary n1 (by decide +kernel)⟩,⟨packed 10 8 190111,[0,16,8,24,32,56,72],[324,327,328,329,331],ordinary n4 (by decide +kernel)⟩,⟨packed 10 8 106103,[0,32,8,40,16,48,72],[324,325,326,329,330],ordinary n1 (by decide +kernel)⟩,⟨packed 10 8 37445,[0,16,48,72],[326,329],ordinary n0 (by decide +kernel)⟩,⟨packed 10 8 34325,[0,16,32,72],[324,329],ordinary n0 (by decide +kernel)⟩,⟨packed 10 8 32255,[0,8,16,24,32,40,48,56,64],[324,325,326,327,328],z3⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def n21 : Model := Oracle4090.prove 10 8 9 (pool 10 8 [6464,75818,156032,229888,5644,17456]) n21views
  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end ZeroDirect


namespace ZeroDirectCover
open CounterCore ChainWide ZeroGate OneNotParam.Projection124760
open ZeroDirect
open SemanticStart (ordinary)
inductive Rule where
  | eq (used : Bool) (i j : Nat)
  | le (i j : Nat)
  | geo (n : Nat) (ys ns : List Nat) (model : SemanticStart.Model)
def Rule.used : Rule → Bool
  | .eq v _ _ => v
  | .le _ _ => true
  | .geo .. => false
def Rule.test (s : Finset Nat) : Rule → Prop
  | .eq _ i j => area.testBit i = area.testBit j ∧ tg.testBit i ≠ tg.testBit j ∧
      ∀ x ∈ s, x.testBit i = x.testBit j
  | .le i j => tg.testBit i = true ∧ tg.testBit j = false ∧ ∀ x ∈ s, !x.testBit i || x.testBit j = true
  | .geo n y z m => Oracle4090.fits area tg 9 s n y z m
instance (s : Finset Nat) (r : Rule) : Decidable (r.test s) := by
  cases r <;> unfold Rule.test <;> infer_instance
theorem Rule.sound {s : Finset Nat} {r : Rule} (h : r.test s) : Demand (r.used,s) := by
  cases r with
  | eq v i j => exact (same v s i j h).property
  | le i j => exact (ordered s i j h).property
  | geo n ys ns m => exact fun _ hk _ ht live => Oracle4090.excludes h hk ht live
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rules : List Rule := [
  .geo 1178968522762 [36,40,1,33] [31,3] (ordinary n0 (by decide +kernel)),
  .eq false 5 23,
  .eq false 39 25,
  .eq false 39 26,
  .eq false 36 3,
  .geo 1969949769760 [38,39,40,19,5,29,33] [25,31,35,21,27] (ordinary n3 (by decide +kernel)),
  .eq false 40 35,
  .eq false 2 26,
  .eq false 40 31,
  .eq false 1 25,
  .geo 1488217178154 [36,38,40,5,1,19,33] [23,35,31,3,21] (ordinary n3 (by decide +kernel)),
  .eq false 38 23,
  .eq false 5 35,
  .geo 1211180777512 [36,40,5,33] [35,3] (ordinary n0 (by decide +kernel)),
  .eq false 1 31,
  .geo 2034314510374 [36,2,38,20,40,32,1,19,39,5,29] [31,26,25,23,35] (ordinary n2 (by decide +kernel)),
  .geo 1763788718122 [36,39,40,1,5,29,33] [25,31,35,3,27] (ordinary n3 (by decide +kernel)),
  .geo 1733254184974 [36,40,2,32,1,39,33] [31,26,25,3,27] (ordinary n4 (by decide +kernel)),
  .geo 1488217178154 [36,38,5,1,19,40,33] [23,35,31,3,21] (ordinary n5 (by decide +kernel)),
  .geo 1488217178154 [36,38,1,19,5,40,33] [23,31,35,3,21] (ordinary n6 (by decide +kernel)),
  .geo 1763788718122 [36,39,1,5,29,40,33] [25,31,35,3,27] (ordinary n5 (by decide +kernel)),
  .eq false 33 3,
  .geo 1763788718122 [36,39,5,29,40,1,33] [35,25,31,27] (ordinary n8 (by decide +kernel)),
  .geo 1763788718090 [36,40,39,1,33,29] [31,25,3,27,35] (ordinary n11 (by decide +kernel)),
  .geo 1768150794286 [36,39,5,29,2,1,40,32,33] [26,25,35,31,3,27] (ordinary n10 (by decide +kernel)),
  .eq false 29 35,
  .geo 1488217178154 [36,40,38,5,33,19] [35,23,3,21,31] (ordinary n11 (by decide +kernel)),
  .geo 1488217178154 [36,38,1,19,40,5,33] [31,23,35,21] (ordinary n8 (by decide +kernel)),
  .geo 2043040759854 [36,38,2,20,1,19,5,39,29,40,32,33] [23,26,25,31,35,3,21,27] n12,
  .eq false 19 31,
  .eq false 19 25,
  .geo 2038677635114 [36,5,39,29,38,40,1,19,33] [23,35,25,31,3,27,21] (ordinary n13 (by decide +kernel)),
  .geo 1763251847178 [36,40,39,1,33,39] [31,25,3,27,35] (ordinary n11 (by decide +kernel)),
  .eq false 38 21,
  .eq false 39 27,
  .geo 1755198783530 [36,39,5,29,1,40,40] [25,35,31,3,27] (ordinary n6 (by decide +kernel)),
  .eq false 39 3,
  .eq false 38 3,
  .eq false 5 3,
  .geo 2043040759854 [36,2,38,20,40,32,39,5,29,1,19,33] [26,23,35,31,25,3,21,27] n17,
  .geo 1768150794286 [36,40,2,32,5,39,29,1,33] [35,26,31,25,3,27] (ordinary n18 (by decide +kernel)),
  .geo 1733254184974 [36,2,39,1,40,33] [26,25,31,3,27] (ordinary n20 (by decide +kernel)),
  .geo 1728959217674 [36,40,39,1,33,39] [31,25,3,27,26] (ordinary n11 (by decide +kernel)),
  .geo 2043040759854 [36,38,40,32,1,19,5,39,29,33] [31,23,35,26,25,3,21,27] n21,
  .eq false 20 23,
  .eq false 2 3,
  .geo 1488216653864 [36,40,38,5,33,38] [35,23,3,21,31] (ordinary n11 (by decide +kernel)),
  .eq false 19 23,
  .eq false 1 3,
  .eq false 32 31,
  .le 1 25,
  .le 1 31,
  .le 1 3]
def wires : List Nat := [524288,1048576,2097152,8388608,33554432,67108864,134217728,536870912,2147483648,4294967296,6544687110,8589934592,10907811850,13089374220,34359738368,37086560290,39268122660,43631247400,277071003650,279252041732,283614117896,309786574880,552675573762,554823581700,559119597576,584895692832,825417531392,1148937830402,1148971909124,1149040066568,1149449011232,1423793717248,1699431317504,894137008174,1492513194030,1768150794286,2008135761934,2034314510374,2038677635114,2040859197484]
def rule (code : Nat) := (rules[code >>> 13]?).getD (.eq false 0 0)
def state (code : Nat) := basis ((wires[(code >>> 7) % 64]?).getD 0) (code % 128)
def accept (c : Nat) := decide ((rule c).test (state c))
def key (c : Nat) := ((rule c).used,state c)
def t0 : List Nat := [127,8303,16510,8302,255,8431,24829,8429,383,8559,33147,8555,511,41455,49655,49639]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem t0ok : t0.all accept = true := by decide +kernel
def t16 : List Nat := [639,57951,66174,57950,767,74463,82685,74461,895,74591,33659,74587,1023,74719,91127,74711]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem t16ok : t16.all accept = true := by decide +kernel
def t32 : List Nat := [99391,107647,99390,17534,115903,1279,115901,25853,107903,116159,124415,116155,34299,83583,132863,116543]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem t32ok : t32.all accept = true := by decide +kernel
def t48 : List Nat := [1919,116535,92023,141311,2175,133375,108927,2559,133759,2815,109439,3071,85119,3327,3455,151039]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem t48ok : t48.all accept = true := by decide +kernel
def t64 : List Nat := [134783,159487,167807,135167,86143,118207,134719,175807,102207,135103,86079,76639,60383,183391,191711,134495]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem t64ok : t64.all accept = true := by decide +kernel
def t80 : List Nat := [200799,208927,215407,133615,223855,10991,85359,233455,241583,249167,255991,133239,133367,92919,85239,53111]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem t80ok : t80.all accept = true := by decide +kernel
def t96 : List Nat := [102199,265431,10983,83579,132859,133371,273019,281723,290555,175803,298075,305771,313587,320893,329469,141437]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem t96ok : t96.all accept = true := by decide +kernel
def t112 : List Nat := [133629,27645,339581,347709,60381,354797,362613,370425,132478,83582,141310,133502,19326,69118,118206,76638]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem t112ok : t112.all accept = true := by decide +kernel
def t128 : List Nat := [379246,387062,394874,402812,413887,413951,422271,414207,414335,414463,414591,414719,422239,414191,414327,414459]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem t128ok : t128.all accept = true := by decide +kernel
def t144 : List Nat := [414589,431102]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem t144ok : t144.all accept = true := by decide +kernel
def numbers := t0 ++ t16 ++ t32 ++ t48 ++ t64 ++ t80 ++ t96 ++ t112 ++ t128 ++ t144
theorem certified : numbers.all accept = true := by
  simp only [numbers,List.all_append,t0ok,t16ok,t32ok,t48ok,t64ok,t80ok,t96ok,t112ok,t128ok,t144ok,Bool.and_self]
def pairs := numbers.map key
theorem proven {p : Bool × Finset Nat} (mem : p ∈ pairs) : Demand p := by
  obtain ⟨c,h,rfl⟩ := List.mem_map.mp mem
  exact Rule.sound (of_decide_eq_true (List.all_eq_true.mp certified c h))
def uCodes : List Nat := [35986,35729,35472,35215,34958,34701,34437]
def bCodes : List Nat := [0,0,0,695824004,0,779773059,0,880499586,16974340,930894721,286462484,998067328,572793123,1082017407,0,695105924,0,0,0,795829624,0,896556151,84346376,946951286,353834520,1014123893,640165159,1098073972,0,778336899,0,795176824,0,0,0,912678253,151718412,963073388,421206556,1030245995,724380204,1114196074,0,878410626,0,895250551,0,912090733,0,0,219090448,979261027,488578592,1046433634,825438258,1130383713,16909060,928218241,84281096,945058166,151653132,961898348,219025168,978738787,0,0,0,1062686810,0,1146636889,286397204,994868608,353769240,1011708533,421141276,1028548715,488513312,1045389154,0,1062229850,0,0,0,1162955602,572597283,1078361727,639969319,1095201652,724184364,1112041834,825242418,1128882273,0,1145722969,0,1162563922,0,0]
def selected (code : Nat) : List (Bool × Finset Nat) :=
  (List.range 4).filterMap fun q =>
    let v := (code >>> (8*q)) % 256
    if v=0 then none else pairs[v-1]?

theorem selection {p : Bool × Finset Nat} {code : Nat} (h : p ∈ selected code) : p ∈ pairs := by
  obtain ⟨q,_,h⟩ := List.mem_filterMap.mp h
  dsimp only at h
  split at h
  · cases h
  · obtain ⟨i,eq⟩ := List.getElem?_eq_some_iff.mp h
    exact eq ▸ List.getElem_mem i

def uc (a : Nat) := (uCodes[stock.idxOf a]?).getD 0
def bc (a b : Nat) (d : Bool) := (bCodes[(stock.idxOf a * 7 + stock.idxOf b)*2 + d.toNat]?).getD 0

def Checks (a : Nat) : Prop :=
  (∀ p ∈ ZeroFirst.unary area stock.toFinset a, p ∈ selected (uc a)) ∧
  ∀ b ∈ stock.toFinset, ∀ d : Bool, ∀ p ∈ ZeroFirst.binary area stock.toFinset a b d, p ∈ selected (bc a b d)
instance (a : Nat) : Decidable (Checks a) := by unfold Checks; infer_instance

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fromStock : ∀ a ∈ stock.toFinset, Checks a := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cover : ZeroFirst.children area stock.toFinset ⊆
    pairs.toFinset := by
  intro p hp
  apply List.mem_toFinset.mpr
  rcases Finset.mem_union.mp hp with source | source
  · obtain ⟨a,ha,mem⟩ := Finset.mem_biUnion.mp source
    exact selection ((fromStock a ha).1 p mem)
  · obtain ⟨a,ha,rest⟩ := Finset.mem_biUnion.mp source
    obtain ⟨b,hb,rest⟩ := Finset.mem_biUnion.mp rest
    obtain ⟨d,_,mem⟩ := Finset.mem_biUnion.mp rest
    exact selection ((fromStock a ha).2 b hb d p mem)

theorem close {k t : Nat} (hk : k ≤ 13) (ht : t ≤ 1)
    (run : Min Z0 2199023255551 2144818067623 k t ZeroBase.wideSupply.toFinset) : False := by
  apply project (fun _ hq _ hu r => ZeroFirst.excludeChildren (cap := 9) (by decide +kernel) hq hu (fun p hp => proven (List.mem_toFinset.mp (cover hp))) r) hk ht run


end ZeroDirectCover


namespace ZeroTiny
open CounterCore ZeroBase ZeroDirect
open OneNotParam.Projection124760
open SemanticStart (ordinary)
abbrev Entry := {b : Nat // Case 2199023255551 (14514288807 + 68719476736*b) wideSupply.toFinset}
theorem goal_eq (b : Nat) :
    ZeroDuplicate.goal b = 14514288807 + 68719476736 * b := by
  unfold ZeroDuplicate.goal
  rw [Nat.shiftLeft_eq]
  exact congrArg (14514288807 + ·) (Nat.mul_comm b (2^36))

def byModel (b n : Nat) (ys ns : List Nat) (m : SemanticStart.Model)
    (fit : Oracle4090.fits 2199023255551 (14514288807 + 68719476736*b) 13 wideSupply.toFinset n ys ns m) : Entry :=
  ⟨b,fun _ hk _ ht run => Oracle4090.excludes fit hk ht run⟩

def duplicate (b j : Nat) (pair : (b,j) ∈ ZeroDuplicate.pairs) : Entry :=
  ⟨b, fun _ _ _ _ run => ZeroDuplicate.close (b := b) (j := j) pair (by
    rw [goal_eq]
    exact run)⟩


def last : Entry := ⟨31, fun _ hk _ ht r => ZeroDirectCover.close hk ht r⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def entries : List Entry := [
  duplicate 0 4 (by decide),
  byModel 1 1592362009291 [36,0,1,7,18,19,30,33] [3,37,6,9,38,21,40,31] b1 (by decide +kernel),
  byModel 2 756031713728 [13,12,14,37,7,24] [36,6,8,39,25,26] (ordinary b8 (by decide +kernel)) (by decide +kernel),
  byModel 3 1030877348165 [36,37,2,20,0,18,24] [38,39,26,8,6] (ordinary b5 (by decide +kernel)) (by decide +kernel),
  byModel 4 1486069170216 [5,38,33] [36,3,21,23,40,35] (ordinary b4 (by decide +kernel)) (by decide +kernel),
  byModel 5 1900137155177 [36,0,5,11,24,29,30,33] [3,37,6,9,39,27,40,35] b1 (by decide +kernel),
  byModel 6 1486069170216 [5,38,33] [36,3,21,23,40,35] (ordinary b4 (by decide +kernel)) (by decide +kernel),
  duplicate 7 1 (by decide),
  byModel 8 1728892108810 [1,39,33] [36,3,27,25,40,31] (ordinary b4 (by decide +kernel)) (by decide +kernel),
  byModel 9 1861968986502 [36,39,1,7,2,32] [37,40,31,25,8,26] (ordinary b6 (by decide +kernel)) (by decide +kernel),
  byModel 10 1728892108810 [1,39,33] [36,3,27,25,40,31] (ordinary b4 (by decide +kernel)) (by decide +kernel),
  duplicate 11 5 (by decide),
  byModel 12 1486069170216 [5,38,33] [36,3,21,23,40,35] (ordinary b4 (by decide +kernel)) (by decide +kernel),
  byModel 13 1861968986502 [36,39,1,7,2,32] [37,40,31,25,8,26] (ordinary b6 (by decide +kernel)) (by decide +kernel),
  byModel 14 1486069170216 [5,38,33] [36,3,21,23,40,35] (ordinary b4 (by decide +kernel)) (by decide +kernel),
  byModel 15 1869602620237 [36,39,37,33,2,32,0,30,24] [40,3,27,9,26,8,6] b7 (by decide +kernel),
  duplicate 16 3 (by decide),
  byModel 17 2029951385634 [36,40,1,19,5,29] [38,39,25,31,23,35] (ordinary b6 (by decide +kernel)) (by decide +kernel),
  byModel 18 756031685063 [1,0,2,37,7,24] [36,6,8,39,25,26] (ordinary b8 (by decide +kernel)) (by decide +kernel),
  byModel 19 2029951385634 [36,40,1,19,5,29] [38,39,25,31,23,35] (ordinary b6 (by decide +kernel)) (by decide +kernel),
  byModel 20 1759426797568 [14,17,13,40,32,29] [36,35,31,39,26,25] (ordinary b8 (by decide +kernel)) (by decide +kernel),
  duplicate 21 2 (by decide),
  byModel 22 1759426797568 [14,17,13,40,32,29] [36,35,31,39,26,25] (ordinary b8 (by decide +kernel)) (by decide +kernel),
  byModel 23 2038677635114 [36,1,5,38,19,40,33,29] [3,21,23,31,35,39,25,27] b10 (by decide +kernel),
  byModel 24 756031713728 [12,13,14,39,24,7] [36,25,26,37,6,8] (ordinary b8 (by decide +kernel)) (by decide +kernel),
  byModel 25 1030894387590 [36,39,2,20,1,19,7] [38,37,8,26,25] (ordinary b5 (by decide +kernel)) (by decide +kernel),
  byModel 26 1866331103872 [37,40,39,13,7,33] [36,31,25,15,9,27] (ordinary b8 (by decide +kernel)) (by decide +kernel),
  byModel 27 2038677635114 [36,5,1,39,29,40,33,19] [3,27,25,35,31,38,23,21] b10 (by decide +kernel),
  byModel 28 756031713728 [12,13,14,39,24,7] [36,25,26,37,6,8] (ordinary b8 (by decide +kernel)) (by decide +kernel),
  duplicate 29 0 (by decide),
  byModel 30 1623508290048 [37,40,38,17,11,33] [36,35,23,15,9,21] (ordinary b8 (by decide +kernel)) (by decide +kernel),
  last]

theorem numbers : ∀ b : Fin 32, b.val ∈ entries.map Subtype.val := by decide +kernel

theorem cases (b : Fin 32) : Case 2199023255551 (14514288807 + 68719476736*b.val) wideSupply.toFinset := by
  obtain ⟨v,_,e⟩ := List.mem_map.mp (numbers b)
  exact e ▸ v.property

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem done : RootGlue.obligation 4090 :=
  extendCases 4090 32 2199023255551 wideSupply.toFinset extend (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) cases

end ZeroTiny

namespace ZeroFast

open OneNotParam.Projection124760

theorem close (k : Nat) (hk : k ≤ 13) (t : Nat) (ht : t ≤ 1)
    (h : Min Z0 68719476735 14514288807 k t ZeroBase.supply.toFinset) : False :=
  ZeroTiny.done k hk t ht h

end ZeroFast

namespace Witness

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private def circuit : Circuit :=
  ⟨[⟨.or, [6,8]⟩, ⟨.or, [9,10]⟩, ⟨.or, [13,5]⟩, ⟨.and, [1,12]⟩,
    ⟨.and, [3,11]⟩, ⟨.or, [7,8]⟩, ⟨.and, [4,17]⟩, ⟨.or, [14,15]⟩,
    ⟨.or, [19,16]⟩, ⟨.or, [20,18]⟩, ⟨.not, [21]⟩, ⟨.or, [12,9]⟩,
    ⟨.and, [5,23]⟩, ⟨.or, [22,24]⟩], 25⟩

private theorem fanIn : FanInTwo circuit := by
  intro g hg
  simp only [circuit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

private theorem readsBack : NestedCover.ReadsBack 12 circuit := by
  have h : ∀ j : Fin circuit.gates.length, ∀ i ∈ (NestedCover.gateAt circuit j.val).inputs,
      i < 12 + j.val := by decide +kernel
  intro j hj
  exact h ⟨j, hj⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tableFourteen : ∃ C : Circuit, FanInTwo C ∧ NestedCover.ReadsBack 12 C ∧
    PEqualNP.NotBracket.notCount C = 1 ∧ C.size = 14 ∧
    PEqualNP.Represents.Represents (fun (i j : Fin 6) =>
      Nat.testBit 14514288807 (6 * i.val + j.val)) C := by
  exact ⟨circuit, fanIn, readsBack, by decide, by decide, by decide +kernel⟩

end Witness

namespace Resolution

open RootGlue

theorem all : ∀ s ∈ supports, obligation s := by
  apply LeadCases.allClosed
  intro s hs
  simp only [LeadCases.todo,List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact FastIndexP2042.closed
  · exact GateFirstIndex3066.closed
  · exact Closed3071.close
  · exact Dense3578.closed
  · exact FastIndexP3834.closed
  · exact FastIndexP3962.closed
  · exact Abs2Literal.closed
  · exact ZeroFast.close

end Resolution

end PEqualNP.Outside.V_meta_124919__k14_aux

theorem PEqualNP.Outside.V_meta_124919__k14 : ((∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  PEqualNP.NotBracket.notCount C ≤ 1 ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 14514288807 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.NotBracket.notCount C ≤ 1 →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 14514288807 (6 * i.val + j.val)) C →
  14 ≤ C.size)) := by
  constructor
  · obtain ⟨C,hf,hr,hn,hs,rep⟩ := PEqualNP.Outside.V_meta_124919__k14_aux.Witness.tableFourteen
    exact ⟨C,hf,hr,hn.le,hs.le,rep⟩
  · intro C hf _ hn rep
    exact PEqualNP.Outside.V_meta_124919__k14_aux.RootGlue.lower PEqualNP.Outside.V_meta_124919__k14_aux.Resolution.all C hf hn rep
