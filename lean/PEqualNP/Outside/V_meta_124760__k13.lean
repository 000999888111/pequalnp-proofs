import PEqualNP.Defs.MetaComplexityLgpMono
import PEqualNP.Defs.NestedCoverCircuit
import PEqualNP.Defs.Represents
import PEqualNP.Defs.NotBracket

namespace PEqualNP.Outside.V_meta_124760__k13_aux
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

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem build_mono {k n : ℕ} {u : Bool} {av : Finset α} (h : build bop uop goal k u av) (hle : k ≤ n) :
    build bop uop goal n u av := by
  induction hle with
  | refl => exact h
  | step _ ih => exact Or.inl ih

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem build_mono_u {k : ℕ} {av : Finset α} (h : build bop uop goal k false av) :
    build bop uop goal k true av := by
  induction k generalizing av with
  | zero => exact h
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩ | ⟨hf, _⟩
    · exact Or.inl (ih skip)
    · exact Or.inr (Or.inl ⟨a, ha, b, hb, hab, z, hz, ih tail⟩)
    · cases hf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem live_mono_u {k : ℕ} {s : Finset α} (h : live bop uop goal k false s) :
    live bop uop goal k true s := by
  induction k generalizing s with
  | zero => exact h
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, hout, rest, hs, tail⟩ | ⟨hf, _⟩
    · exact Or.inl (ih skip)
    · exact Or.inr (Or.inl ⟨a, ha, b, hb, hab, z, hz, hout, rest, hs, ih tail⟩)
    · cases hf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ins_perm (w : ℕ) (l : List ℕ) : (ins w l).Perm (w :: l) := by
  induction l with
  | nil => exact .refl _
  | cons x xs ih =>
    unfold ins
    by_cases h : Nat.ble w x = true
    · simp [h]
    · simp only [h]
      exact (ih.cons x).trans (.swap _ _ _)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ins_toFinset (w : ℕ) (l : List ℕ) : (ins w l).toFinset = insert w l.toFinset := by
  ext x; simp [(ins_perm w l).mem_iff]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ins_nodup {w : ℕ} {l : List ℕ} (hw : w ∉ l) (hn : l.Nodup) : (ins w l).Nodup :=
  (ins_perm w l).nodup_iff.mpr (List.nodup_cons.mpr ⟨hw, hn⟩)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mem_ins {w x : ℕ} {l : List ℕ} : x ∈ ins w l ↔ x = w ∨ x ∈ l := by
  simpa using (ins_perm w l).mem_iff (a := x)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ins_length (w : ℕ) (l : List ℕ) : (ins w l).length = l.length + 1 := by
  simpa using (ins_perm w l).length_eq

def sortL : List ℕ → List ℕ
  | [] => []
  | x :: xs => ins x (sortL xs)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sortL_perm (l : List ℕ) : (sortL l).Perm l := by
  induction l with
  | nil => exact .refl _
  | cons x xs ih => exact (ins_perm x (sortL xs)).trans (ih.cons x)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sortL_toFinset (l : List ℕ) : (sortL l).toFinset = l.toFinset := by
  ext x; simp [(sortL_perm l).mem_iff]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sortL_nodup {l : List ℕ} (hn : l.Nodup) : (sortL l).Nodup :=
  (sortL_perm l).nodup_iff.mpr hn

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem singleton_list {goal : ℕ} {ws : List ℕ} (hn : ws.Nodup) (hs : ws.toFinset = {goal}) :
    ws = [goal] := by
  have hc := List.toFinset_card_of_nodup hn; rw [hs] at hc
  cases ws with
  | nil => simp at hc
  | cons w ws =>
    cases ws with
    | nil => simpa using hs
    | cons => simp at hc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem all_first {β : Type} (L : List β) (f : β → Bool) (c : ℕ)
    (h1 : (L.take c).all f = true) (h2 : (L.drop c).all f = true) : L.all f = true := by
  rw [← List.take_append_drop c L, List.all_append, h1, h2]; rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem all_next {β : Type} (L : List β) (f : β → Bool) (s c : ℕ)
    (h1 : ((L.drop s).take c).all f = true) (h2 : (L.drop (s + c)).all f = true) :
    (L.drop s).all f = true := by
  have h2' : ((L.drop s).drop c).all f = true := by rwa [List.drop_drop]
  rw [← List.take_append_drop c (L.drop s), List.all_append, h1, h2']; rfl

end Lists

section FastP

def P : ℕ := 99
def M60 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x7 48) 0xffffffffffff) 48) 0xffffffffffff)
def P60 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x8 48) 0x0) 48) 0x0)
def M2 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x3f 48) 0xffffffffffff) 48) 0xffffffffffff) 48) 0xffffffffffff) 48) 0xffffffffffff)
def NGOAL : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x3f 48) 0xffffffffffff) 48) 0xfffffffffff8) 48) 0x0) 48) 0x0)
def NT : Bool := true

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hM60_def : M60 = 2 ^ P - 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hP60_def : P60 = 2 ^ P := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hM2_def : M2 = 2 ^ (2 * P) - 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hNGOAL_def : M2 ^^^ M60 = NGOAL := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hM60_proper : M60 ≠ 0 ∧ M60 ≠ M2 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma land_eq (a b : ℕ) : Nat.land a b = a &&& b := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lor_eq (a b : ℕ) : Nat.lor a b = a ||| b := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma xor_eq (a b : ℕ) : Nat.xor a b = a ^^^ b := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma shr_eq (a b : ℕ) : Nat.shiftRight a b = a >>> b := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mod_eq (a b : ℕ) : Nat.mod a b = a % b := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma testBit_M60 (r : ℕ) : M60.testBit r = decide (r < P) := by
  rw [hM60_def, Nat.testBit_two_pow_sub_one]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma testBit_M2 (r : ℕ) : M2.testBit r = decide (r < 2 * P) := by
  rw [hM2_def, Nat.testBit_two_pow_sub_one]

def bopP (a b : ℕ) : Finset ℕ := ({a &&& b, a ||| b} : Finset ℕ).filter (fun z => z ≠ 0 ∧ z ≠ M2)
def uopP (a : ℕ) : Finset ℕ := ({M2 ^^^ a} : Finset ℕ).filter (fun z => z ≠ 0 ∧ z ≠ M2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bopP_comm (a b : ℕ) : bopP a b = bopP b a := by
  simp [bopP, Nat.and_comm, Nat.or_comm, Finset.pair_comm]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ncuts_nil (d : Bool) : ncuts d [] = 0 := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ncuts_cons (d : Bool) (w : ℕ) (ws : List ℕ) : ncuts d (w :: ws) = (nsep d w) ||| ncuts d ws := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ncuts_append (d : Bool) (l1 l2 : List ℕ) :
    ncuts d (l1 ++ l2) = ncuts d l1 ||| ncuts d l2 := by
  induction l1 with
  | nil => simp [ncuts_nil]
  | cons x xs ih => simp [ncuts_cons, ih, Nat.or_assoc]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem testBit_nsep0 (x r : ℕ) :
    (nsep0 x).testBit r = (decide (r < P) && (x.testBit r && !(x.testBit (P + r)))) := by
  unfold nsep0
  rw [land_eq, mod_eq, xor_eq, mod_eq, shr_eq, hP60_def, Nat.testBit_land,
      Nat.testBit_mod_two_pow, Nat.testBit_xor, testBit_M60, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  by_cases h : r < P <;> simp [h]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem testBit_nsepA (x r : ℕ) :
    (nsepA x).testBit r = (decide (r < P) && (!(x.testBit r) && x.testBit (P + r))) := by
  unfold nsepA
  rw [land_eq, xor_eq, mod_eq, mod_eq, shr_eq, hP60_def, Nat.testBit_land,
      Nat.testBit_xor, testBit_M60, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  by_cases h : r < P <;> simp [h]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem testBit_nsep1 (x r : ℕ) :
    (nsep1 x).testBit r = (decide (r < P) && (x.testBit r != x.testBit (P + r))) := by
  unfold nsep1
  rw [xor_eq, mod_eq, mod_eq, shr_eq, hP60_def, Nat.testBit_xor,
      Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  by_cases h : r < P <;> simp [h]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem testBit_ncuts (d : Bool) (ws : List ℕ) (r : ℕ) :
    (ncuts d ws).testBit r = ws.any (fun w => (nsep d w).testBit r) := by
  induction ws with
  | nil => simp [ncuts_nil]
  | cons w ws ih => simp [ncuts_cons, ih]

def len (ws : List ℕ) : ℕ := List.rec (motive := fun _ => ℕ) 0 (fun _ _ ih => Nat.succ ih) ws
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem len_eq (ws : List ℕ) : len ws = ws.length := by
  induction ws with
  | nil => rfl
  | cons _ _ ih => change len _ + 1 = _ + 1; rw [ih]

def memN (w : ℕ) (ws : List ℕ) : Bool :=
  List.rec (motive := fun _ => Bool) false (fun x _ ih => Bool.rec ih true (Nat.beq w x)) ws

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem orB_eq (x y : Bool) : orB x y = (x || y) := by cases x <;> rfl

def frc (w : ℕ) (k : ℕ → Bool) : Bool :=
  Nat.rec (motive := fun _ => Bool) (k Nat.zero) (fun m _ => k (Nat.succ m)) w
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem frc_eq (w : ℕ) (k : ℕ → Bool) : frc w k = k w := by cases w <;> rfl

def frcT {α : Type} (w : ℕ) (k : ℕ → α) : α :=
  Nat.rec (motive := fun _ => α) (k Nat.zero) (fun m _ => k (Nat.succ m)) w
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem revK_eq (xs : List ℕ) : ∀ acc k, revK xs acc k = k (xs.reverse ++ acc) := by
  induction xs with
  | nil => intro _ _; rfl
  | cons x xs ih => intro acc k; change revK xs (x :: acc) k = _; rw [ih]; simp

def insK (w : ℕ) (l : List ℕ) (k : List ℕ → Bool) : Bool :=
  List.rec (motive := fun _ => (List ℕ → Bool) → Bool) (fun k => k [w])
    (fun x xs ih k => Bool.rec (ih (fun l2 => k (x :: l2))) (k (w :: x :: xs)) (Nat.ble w x)) l k
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem insK_eq (w : ℕ) (l : List ℕ) : ∀ k, insK w l k = k (ins w l) := by
  induction l with
  | nil => intro _; rfl
  | cons x xs ih =>
    intro k
    change Bool.rec (motive := fun _ => Bool) (insK w xs (fun l2 => k (x :: l2))) (k (w :: x :: xs)) (Nat.ble w x) = _
    rw [brec, ih]; by_cases h : Nat.ble w x = true <;> simp [ins, h]

def call (next : List ℕ → Bool) (c : List ℕ) : Bool := Bool.rec false true (next c)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bPair_eq (d : Bool) (maxNext sz : ℕ) (next1 next0 : List ℕ → Bool) (ws : List ℕ)
    (a b sa sb base : ℕ) (pre mid post : List ℕ) :
    bPair d maxNext sz next1 next0 ws a b sa sb base pre mid post =
      ((kidsBOne d maxNext sz ws a b sa sb base (rOf pre mid post) (Nat.land a b) ++
        kidsBOne d maxNext sz ws a b sa sb base (rOf pre mid post) (Nat.lor a b)).any
          (fun p => bif p.1 then next1 p.2 else next0 p.2)) := by
  unfold bPair
  rw [orB_eq, List.any_append, bOne_eq, bOne_eq]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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

def expand (u : Bool) (k1 : ℕ) (L : List (List ℕ)) : List (Bool × List ℕ) :=
  L.flatMap (kidsL u k1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem expand_refute (k : ℕ) (u : Bool) (L : List (List ℕ))
    (h1 : L.all (fun ws => !(ws == [M60])) = true)
    (h2 : (expand u (k + 1) L).all (fun c => !nopt (k + 1) c.1 c.2) = true) :
    L.all (fun ws => !nopt (k + 2) u ws) = true := by
  rw [List.all_eq_true]; intro ws hws
  have hst : nopt (k + 2) u ws = stepF u (k + 1) (nopt (k + 1) true) (nopt (k + 1) false) ws := by
    cases u <;> rfl
  rw [hst, stepF_eq]
  have hng : (ws == [M60]) = false := by simpa using List.all_eq_true.mp h1 ws hws
  rw [hng, Bool.false_or, Bool.not_eq_true']
  cases h : (kidsL u (k + 1) ws).any (fun p => bif p.1 then nopt (k + 1) true p.2 else nopt (k + 1) false p.2)
  · rfl
  · exfalso
    obtain ⟨c, hc, hnc⟩ := List.any_eq_true.mp h
    have hm : c ∈ expand u (k + 1) L := List.mem_flatMap.mpr ⟨ws, hws, hc⟩
    have hinv := List.all_eq_true.mp h2 c hm
    cases hfst : c.1 <;> (simp [hfst] at hnc hinv; rw [hnc] at hinv; cases hinv)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bopP_sep (r : ℕ) (_hr : r < P) (a b z : ℕ) (hz : z ∈ bopP a b)
    (hd : z.testBit r ≠ z.testBit (P + r)) :
    a.testBit r ≠ a.testBit (P + r) ∨ b.testBit r ≠ b.testBit (P + r) := by
  simp only [bopP, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz.1 with rfl | rfl <;> revert hd <;>
    simp only [Nat.testBit_land, Nat.testBit_lor] <;>
    cases a.testBit r <;> cases a.testBit (P + r) <;> cases b.testBit r <;> cases b.testBit (P + r) <;> simp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma uopP_sep (r : ℕ) (hr : r < P) (a z : ℕ) (hz : z ∈ uopP a)
    (hd : z.testBit r ≠ z.testBit (P + r)) : a.testBit r ≠ a.testBit (P + r) := by
  simp only [uopP, Finset.mem_filter, Finset.mem_singleton] at hz
  rcases hz with ⟨rfl, _⟩
  have hr1 : r < 2 * P := by omega
  have hr2 : P + r < 2 * P := by omega
  revert hd; simp only [Nat.testBit_xor, testBit_M2, hr1, hr2, decide_true]
  cases a.testBit r <;> cases a.testBit (P + r) <;> simp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bopP_mon (r : ℕ) (a b z : ℕ) (hz : z ∈ bopP a b)
    (hd : z.testBit r = true ∧ z.testBit (P + r) = false) :
    (a.testBit r = true ∧ a.testBit (P + r) = false) ∨ (b.testBit r = true ∧ b.testBit (P + r) = false) := by
  simp only [bopP, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz.1 with rfl | rfl <;> revert hd <;>
    simp only [Nat.testBit_land, Nat.testBit_lor] <;>
    cases a.testBit r <;> cases a.testBit (P + r) <;> cases b.testBit r <;> cases b.testBit (P + r) <;> simp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bopP_anti (r : ℕ) (a b z : ℕ) (hz : z ∈ bopP a b)
    (hd : z.testBit r = false ∧ z.testBit (P + r) = true) :
    (a.testBit r = false ∧ a.testBit (P + r) = true) ∨ (b.testBit r = false ∧ b.testBit (P + r) = true) := by
  simp only [bopP, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz.1 with rfl | rfl <;> revert hd <;>
    simp only [Nat.testBit_land, Nat.testBit_lor] <;>
    cases a.testBit r <;> cases a.testBit (P + r) <;> cases b.testBit r <;> cases b.testBit (P + r) <;> simp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma disjPair_of_live {k : ℕ} {u : Bool} {ws : List ℕ} (hn : ws.Nodup)
    (h : live bopP uopP M60 k u ws.toFinset) (hc : ws.length = k) : disjPair ws = true := by
  unfold disjPair; rw [brec]
  by_cases h0 : Nat.beq (ncuts false ws) M60 = true
  · simp only [h0, ↓reduceIte]
  · simp only [h0, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨R, S, hR, hS, hdisj, hcov⟩ := live_slack1_split k u ws.toFinset h (by rw [List.toFinset_card_of_nodup hn, hc])
    exact disjPairGo_of_split ws hn R S 0 0 hR hS hdisj (fun r hr => Or.inr (Or.inr (hcov r hr))) (fun _ _ => ⟨by simp, by simp⟩)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hNGOAL_inv (x : ℕ) (hx : M2 ^^^ x = M60) : x = NGOAL := by
  rw [← hNGOAL_def, ← hx, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma op_comm (d : Bool) (a b : ℕ) : op d a b = op d b a := by
  cases d <;> simp [op, Nat.and_comm, Nat.or_comm]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma op_bit (d : Bool) (a b i : ℕ) : (op d a b).testBit i =
    bif d then a.testBit i || b.testBit i else a.testBit i && b.testBit i := by
  cases d <;> simp [op]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma op_self (d : Bool) (a : ℕ) : op d a a = a := by cases d <;> simp [op]
def Al (R : ℕ → ℕ) (d : Bool) (a b : ℕ) : Prop := (R a &&& R b) ≤ (bif d then 1 else 0)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Al.symm {d : Bool} {a b : ℕ} (h : Al R d a b) : Al R d b a := by unfold Al at *; rwa [Nat.and_comm]
def Z0 : ℕ → ℕ := fun _ => 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma al0 (d : Bool) (a b : ℕ) : Al Z0 d a b := by simp [Al, Z0]
inductive Sol (R : ℕ → ℕ) (m T : ℕ) : ℕ → ℕ → Set ℕ → Prop
  | done {q u : ℕ} {S : Set ℕ} : T ∈ S → Sol R m T q u S
  | un {q u : ℕ} {S : Set ℕ} {a : ℕ} : a ∈ S → Sol R m T q u (insert (a ^^^ m) S) → Sol R m T (q + 1) (u + 1) S
  | bi {q u : ℕ} {S : Set ℕ} {d : Bool} {a b : ℕ} : a ∈ S → b ∈ S → Al R d a b →
      Sol R m T q u (insert (op d a b) S) → Sol R m T (q + 1) u S
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Sol.rel {R' : ℕ → ℕ} {m T q u : ℕ} {S : Set ℕ} (h : Sol R m T q u S) (hR : ∀ d a b, Al R d a b → Al R' d a b) : Sol R' m T q u S := by
  induction h with
  | done h => exact .done h
  | un h _ ih => exact .un h ih
  | bi h1 h2 ha _ ih => exact .bi h1 h2 (hR _ _ _ ha) ih
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Sol.to0 {m T q u : ℕ} {S : Set ℕ} (h : Sol R m T q u S) : Sol Z0 m T q u S := h.rel fun d a b _ => al0 d a b
inductive Live (R : ℕ → ℕ) (m T : ℕ) : ℕ → ℕ → Finset ℕ → Prop
  | stop : Live R m T 0 0 {T}
  | un {k t : ℕ} {a : ℕ} {U : Finset ℕ} : Live R m T k t (insert (a ^^^ m) U) →
      Live R m T (k + 1) (t + 1) (insert a U)
  | bi {k t : ℕ} {d : Bool} {a b : ℕ} {U : Finset ℕ} : a ≠ b → Al R d a b → Live R m T k t (insert (op d a b) U) →
      Live R m T (k + 1) t (insert a (insert b U))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Live.sol {m T k t : ℕ} {S : Finset ℕ} (h : Live R m T k t S) : Sol Z0 m T k t (S : Set ℕ) := by
  induction h with
  | stop => exact .done (by simp)
  | @un k t a U _ ih =>
    refine .un (a := a) (by simp) (ih.mono le_rfl le_rfl ?_)
    intro x hx; simp at hx ⊢; tauto
  | @bi k t d a b U _ _ _ ih =>
    refine .bi (d := d) (a := a) (b := b) (by simp) (by simp) (al0 _ _ _) (ih.mono le_rfl le_rfl ?_)
    intro x hx; simp at hx ⊢; tauto
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma C_mono {m : ℕ} {S S' : Set ℕ} (h : S ⊆ S') : C m S ⊆ C m S' := Set.union_subset_union_left _ h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_C (m : ℕ) (S : Set ℕ) : S ⊆ C m S := Set.subset_union_left
def Un (m a : ℕ) (S S' : Finset ℕ) : Prop := ∃ U, S = insert a U ∧ S' = insert (a ^^^ m) U
def Bi (R : ℕ → ℕ) (d : Bool) (a b : ℕ) (S S' : Finset ℕ) : Prop :=
  a ≠ b ∧ ∃ U, S = insert a (insert b U) ∧ S' = insert (op d a b) U ∧ Al R d a b
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Un.live {m T a k t : ℕ} {S S' : Finset ℕ} (h : Un m a S S') (hl : Live R m T k t S') :
    Live R m T (k + 1) (t + 1) S := by obtain ⟨U, rfl, rfl⟩ := h; exact .un hl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Bi.live {m T a b k t : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') (hl : Live R m T k t S') :
    Live R m T (k + 1) t S := by obtain ⟨hab, U, rfl, rfl, hal⟩ := h; exact .bi hab hal hl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Bi.symm {a b : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') : Bi R d b a S S' := by
  obtain ⟨hab, U, rfl, rfl, hal⟩ := h
  exact ⟨hab.symm, U, Finset.insert_comm _ _ _, by rw [op_comm], hal.symm⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Un.sub {m a : ℕ} {S S' : Finset ℕ} (h : Un m a S S') : a ∈ S ∧ S' ⊆ insert (a ^^^ m) S := by
  obtain ⟨U, rfl, rfl⟩ := h
  exact ⟨by simp, Finset.insert_subset_insert _ (Finset.subset_insert _ _)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Bi.sub {a b : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') :
    a ∈ S ∧ b ∈ S ∧ S' ⊆ insert (op d a b) S := by
  obtain ⟨_, U, rfl, rfl, _⟩ := h
  refine ⟨by simp, by simp, Finset.insert_subset_insert _ ?_⟩
  intro x hx; simp [hx]
def Min (R : ℕ → ℕ) (m T k t : ℕ) (S : Finset ℕ) : Prop :=
  Live R m T k t S ∧ ∀ q < k, ∀ u ≤ t, ¬ Sol Z0 m T q u (C m S)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Un.min {m T a k t : ℕ} {S S' : Finset ℕ} (h : Un m a S S') (hl : Live R m T k t S')
    (hm : ∀ q < k + 1, ∀ u ≤ t + 1, ¬ Sol Z0 m T q u (C m S)) : Min R m T k t S' :=
  ⟨hl, fun q hq u hu hs => hm (q + 1) (by omega) (u + 1) (by omega) (h.sol hs)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Bi.min {m T a b k t : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') (hl : Live R m T k t S')
    (hm : ∀ q < k + 1, ∀ u ≤ t, ¬ Sol Z0 m T q u (C m S)) : Min R m T k t S' :=
  ⟨hl, fun q hq u hu hs => hm (q + 1) (by omega) u hu (h.sol hs)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Un.fresh {m T a k t : ℕ} {S S' : Finset ℕ} (h : Un m a S S') (hl : Live R m T k t S')
    (hm : ∀ q < k + 1, ∀ u ≤ t + 1, ¬ Sol Z0 m T q u (C m S)) : a ^^^ m ∉ C m S := by
  intro hg
  apply hm k (by omega) t (by omega)
  refine hl.sol.mono le_rfl le_rfl fun x hx => ?_
  have := h.sub.2 hx; simp at this
  rcases this with rfl | h'
  · exact hg
  · exact Or.inl h'
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Bi.fresh {m T a b k t : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') (hl : Live R m T k t S')
    (hm : ∀ q < k + 1, ∀ u ≤ t, ¬ Sol Z0 m T q u (C m S)) : op d a b ∉ C m S := by
  intro hg
  apply hm k (by omega) t le_rfl
  refine hl.sol.mono le_rfl le_rfl fun x hx => ?_
  have := h.sub.2.2 hx; simp at this
  rcases this with rfl | h'
  · exact hg
  · exact Or.inl h'
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Min.size {m T : ℕ} : ∀ {k t : ℕ} {S : Finset ℕ}, Min R m T k t S → S.card + t ≤ k + 1 ∧ t ≤ k := by
  intro k t S ⟨hl, hm⟩
  induction hl with
  | stop => simp
  | @un k t a U hl ih =>
    have hu : Un m a (insert a U) (insert (a ^^^ m) U) := ⟨U, rfl, rfl⟩
    have ih := ih (hu.min hl hm).2
    have hf : a ^^^ m ∉ U := fun h => hu.fresh hl hm (sub_C _ _ (by simp [h]))
    have h1 := Finset.card_insert_le a U
    rw [Finset.card_insert_of_notMem hf] at ih; omega
  | @bi k t d a b U hab hal hl ih =>
    have hu : Bi R d a b (insert a (insert b U)) (insert (op d a b) U) := ⟨hab, U, rfl, rfl, hal⟩
    have ih := ih (hu.min hl hm).2
    have hf : op d a b ∉ U := fun h => hu.fresh hl hm (sub_C _ _ (by simp [h]))
    have h1 := Finset.card_insert_le a (insert b U)
    have h2 := Finset.card_insert_le b U
    rw [Finset.card_insert_of_notMem hf] at ih; omega
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma and_op (d : Bool) (a b n : ℕ) : op d a b &&& n = op d (a &&& n) (b &&& n) := by
  apply Nat.eq_of_testBit_eq; intro i
  cases d <;> simp [op_bit] <;> grind
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma and_neg {m n : ℕ} (hn : n &&& m = n) (a : ℕ) : (a ^^^ m) &&& n = (a &&& n) ^^^ n := by
  apply Nat.eq_of_testBit_eq; intro i
  have := congrArg (fun x => x.testBit i) hn
  simp at this ⊢
  grind
abbrev Cst (n x : ℕ) : Prop := x &&& n = 0 ∨ x &&& n = n
def Im (n : ℕ) (S : Finset ℕ) : Set ℕ := (fun x => x &&& n) '' (S : Set ℕ)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Im_mem {n x : ℕ} {S : Finset ℕ} (h : x ∈ S) : x &&& n ∈ C n (Im n S) := Or.inl ⟨x, by simpa using h, rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Cst_mem {n x : ℕ} {S : Set ℕ} (h : Cst n x) : x &&& n ∈ C n S := by
  rcases h with h | h <;> simp [C, h]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Cst_neg {m n a : ℕ} (hn : n &&& m = n) : Cst n (a ^^^ m) ↔ Cst n a := by
  unfold Cst; rw [and_neg hn]
  constructor
  · rintro (h | h)
    · right; have := congrArg (· ^^^ n) h; simpa using this
    · left; have := congrArg (· ^^^ n) h; simpa using this
  · rintro (h | h) <;> simp [h]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma op_cst {n a b : ℕ} (d : Bool) (ha : Cst n a) :
    op d a b &&& n = 0 ∨ op d a b &&& n = n ∨ op d a b &&& n = b &&& n := by
  rw [and_op]
  rcases ha with h | h <;> rw [h] <;> cases d
  · left; simp [op]
  · right; right; simp [op]
  · right; right; apply Nat.eq_of_testBit_eq; intro i; simp [op]
  · right; left; apply Nat.eq_of_testBit_eq; intro i; simp [op]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma op_cst2 {n a b : ℕ} (d : Bool) (ha : Cst n a) (hb : Cst n b) : Cst n (op d a b) := by
  rcases op_cst (b := b) d ha with h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · unfold Cst at hb ⊢; rw [h]; exact hb
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Un.im {a q u : ℕ} {S S' : Finset ℕ} (h : Un m a S S') (hs : Sol Z0 n (T &&& n) q u (C n (Im n S'))) :
    Sol Z0 n (T &&& n) (q + 1) (u + 1) (C n (Im n S)) := by
  obtain ⟨ha, hsub⟩ := h.sub
  refine .un (Im_mem ha) (hs.mono le_rfl le_rfl (C_Im_sub hsub ?_ (Set.subset_insert _ _)))
  rw [and_neg hn]; exact Or.inl rfl
omit hn in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Bi.im {a b q u : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') (hs : Sol Z0 n (T &&& n) q u (C n (Im n S'))) :
    Sol Z0 n (T &&& n) (q + 1) u (C n (Im n S)) := by
  obtain ⟨ha, hb, hsub⟩ := h.sub
  refine .bi (d := d) (Im_mem ha) (Im_mem hb) (al0 _ _ _) (hs.mono le_rfl le_rfl (C_Im_sub hsub ?_ (Set.subset_insert _ _)))
  rw [and_op]; exact Or.inl rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Un.kill {a q u : ℕ} {S S' : Finset ℕ} (h : Un m a S S') (hc : Cst n a) (hs : Sol Z0 n (T &&& n) q u (C n (Im n S'))) :
    Sol Z0 n (T &&& n) q u (C n (Im n S)) :=
  hs.mono le_rfl le_rfl (C_Im_sub h.sub.2 (Cst_mem ((Cst_neg hn).2 hc)) subset_rfl)
omit hn in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Bi.kill {a b q u : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') (hc : Cst n a ∨ Cst n b)
    (hs : Sol Z0 n (T &&& n) q u (C n (Im n S'))) : Sol Z0 n (T &&& n) q u (C n (Im n S)) :=
  hs.mono le_rfl le_rfl (C_Im_sub h.sub.2.2 (op_cst_mem d hc h.sub.1 h.sub.2.1) subset_rfl)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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
def sepb (N : ℕ) (d : Bool) (w i : ℕ) : Bool :=
  bif d then xor (w.testBit i) (w.testBit (N + i)) else w.testBit i && !w.testBit (N + i)
def pos' (t : ℕ) : Bool := decide (0 < t)
section cov
variable {N m T i : ℕ} (m1 : m.testBit i = true) (m2 : m.testBit (N + i) = true)
  (t1 : T.testBit i = true) (t2 : T.testBit (N + i) = false)
include t1 t2 m1 m2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Live.cov {k t : ℕ} {S : Finset ℕ} (h : Live R m T k t S) : ∃ w ∈ S, sepb N (pos' t) w i = true := by
  induction h with
  | stop => exact ⟨T, by simp, by simp [sepb, pos', t1, t2]⟩
  | @un k t a U _ ih =>
    obtain ⟨w, hw, hs⟩ := ih
    have weak : sepb N true w i = true := by
      revert hs; cases pos' t <;> simp [sepb] <;> cases w.testBit i <;> cases w.testBit (N + i) <;> simp
    simp at hw
    rcases hw with rfl | hw
    · refine ⟨a, by simp, ?_⟩
      revert weak; simp [sepb, pos', m1, m2]
    · exact ⟨w, by simp [hw], by simpa [pos'] using weak⟩
  | @bi k t d a b U _ _ _ ih =>
    obtain ⟨w, hw, hs⟩ := ih
    simp at hw
    rcases hw with rfl | hw
    · by_cases ha : sepb N (pos' t) a i = true
      · exact ⟨a, by simp, ha⟩
      · refine ⟨b, by simp, ?_⟩
        revert hs ha
        unfold sepb; simp only [op_bit]
        cases pos' t <;> cases d <;> cases a.testBit i <;> cases a.testBit (N + i) <;> cases b.testBit i <;>
          cases b.testBit (N + i) <;> simp
    · exact ⟨w, by simp [hw], hs⟩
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
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma getD_mem {S : Set ℕ} {w : List ℕ} (hw : ∀ x ∈ w, x ∈ S) (h0 : 0 ∈ S) (i : ℕ) : w.getD i 0 ∈ S := by
  rw [List.getD_eq_getElem?_getD]
  by_cases h : i < w.length
  · rw [List.getElem?_eq_getElem h]; exact hw _ (List.getElem_mem h)
  · rw [List.getElem?_eq_none (by omega)]; exact h0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma getD_map (w : List ℕ) (b i : ℕ) : (w.map (fun x => x.testBit b)).getD i false = (w.getD i 0).testBit b := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases w[i]? <;> simp
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pack_bit (rows : List Nat) (x i : Nat) : (pack rows x).testBit i =
    ((rows[i]?).map (fun k => x.testBit k)).getD false := by
  simp [pack, testBit_enc, List.getD_eq_getElem?_getD, List.getElem?_map]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pack_zero (rows : List Nat) : pack rows 0 = 0 := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [pack_bit]; cases rows[i]? <;> simp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pack_xor (rows : List Nat) (a b : Nat) : pack rows (a ^^^ b) = pack rows a ^^^ pack rows b := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_xor, pack_bit, pack_bit, pack_bit]
  cases rows[i]? <;> simp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pack_op (rows : List Nat) (d : Bool) (a b : Nat) : pack rows (op d a b) = op d (pack rows a) (pack rows b) := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [op_bit, pack_bit, pack_bit, pack_bit]
  cases d <;> cases rows[i]? <;> simp [op]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pack_bound (rows : List Nat) (len : rows.length = 198) (x : Nat) :
    pack rows x &&& M2 = pack rows x := by
  apply Nat.eq_of_testBit_eq; intro i
  have mask : M2 = 2^198-1 := by decide +kernel
  rw [Nat.testBit_and, mask, Nat.testBit_two_pow_sub_one, pack_bit]
  by_cases h : i < 198
  · simp [h]
  · rw [List.getElem?_eq_none (by omega)]; simp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma projectedBuild {rows : List Nat} (hlen : rows.length = 198)
    {m T : Nat} (hm : pack rows m = M2) (ht : pack rows T = M60)
    {S : Set Nat} {q t : Nat} (hs : Sol Z0 m T q t S) (ht1 : t ≤ 1)
    (A : Finset Nat) (hav : ∀ a ∈ S, Available A (pack rows a)) : build bopP uopP M60 q true A :=
  packBuild ht (fun a => by rw [pack_xor, hm]) (pack_op rows) (pack_bound rows hlen) hs (u := true) (by simpa using ht1) A hav

def rootAt (fuel : Nat) (l : List ℕ) : Bool :=
  !l.isEmpty && Nat.ble l.length (fuel + 1) &&
    Nat.beq (ncuts (!Nat.beq l.length (fuel + 1)) l) M60 &&
    (if Nat.beq l.length fuel then disjPair l else true)

def checkedBank (fuel : Nat) (xs : List Nat) := (xs.sublists.filter (rootAt fuel)).all (fun l => !nopt fuel true l)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma noBuild {k : Nat} {xs : List Nat} (hnd : xs.Nodup) (hc : checkedBank k xs = true)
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
  rw [nopt_complete k true l hl_nd hlive'] at no
  contradiction

end Projection124760

namespace Projection124760
open Table124760
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma localExcludes {k t m T n cap budget : Nat} {S : Finset Nat} {rows xs : List Nat}
    (hk : k ≤ budget) (ht1 : t ≤ 1) (hn : n &&& m = n) (h0 : T &&& n ≠ 0) (h1 : T &&& n ≠ n)
    (save : budget ≤ cap + (S.filter (Cst n)).card) (length : rows.length = 198)
    (hm : pack rows n = M2) (ht : pack rows (T &&& n) = M60) (nd : xs.Nodup)
    (inputs : ∀ a ∈ S, Available xs.toFinset (pack rows (a &&& n)))
    (checked : checkedBank cap xs = true) (h : Min Z0 m T k t S) : False := by
  obtain ⟨q,u,hq,hu,hs⟩ := h.const hn h0 h1
  apply noBuild nd checked
  apply build_mono (k := q) _ (by omega)
  apply projectedBuild length hm ht hs (by omega) xs.toFinset
  rintro x (⟨a,ha,rfl⟩ | hx)
  · exact inputs a ha
  · rcases hx with rfl | hx
    · exact Or.inl (pack_zero rows)
    · have eq : x = n := hx
      exact Or.inr (Or.inl (eq ▸ hm))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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

lemma ruleOutParts {k : Nat} (w : List Nat) (parts : List (List (Bool × List Nat)))
    (target : (w == [M60]) = false) (split : kidsL true (k+1) w = parts.flatten)
    (rejected : parts.all (fun block => block.all (fun child => !nopt (k+1) child.1 child.2)) = true) :
    nopt (k+2) true w = false := by
  change stepF true (k+1) (nopt (k+1) true) (nopt (k+1) false) w = false
  rw [stepF_eq, target, Bool.false_or, split]
  cases h : parts.flatten.any (fun p => bif p.1 then nopt (k+1) true p.2 else nopt (k+1) false p.2) with
  | false => rfl
  | true =>
    obtain ⟨c, hc, hgood⟩ := List.any_eq_true.mp h
    obtain ⟨l, hl, hmem⟩ := List.mem_flatten.mp hc
    have denied := List.all_eq_true.mp (List.all_eq_true.mp rejected l hl) c hmem
    cases hfst : c.1 <;> (simp [hfst] at hgood denied; rw [hgood] at denied; cases denied)

def rectRows (os zs : List Nat) : List Nat :=
  let core := (os.flatMap fun o => zs.map fun z => o).take 99
  let core2 := (os.flatMap fun o => zs).take 99
  core ++ List.replicate (99 - core.length) (os.headD 0) ++
  core2 ++ List.replicate (99 - core2.length) (zs.headD 0)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma packLive {m T : Nat} (rows : List Nat) (cover : ∀ i, m.testBit i = true → i ∈ rows)
    (pm : pack rows m = M2) (pt : pack rows T = M60)
    {k t : Nat} {S : Finset Nat} (h : Min Z0 m T k t S)
    (hb : ∀ x ∈ S, x &&& m = x) :
    ∀ {u : Bool}, t ≤ (bif u then 1 else 0) → live bopP uopP M60 k u (S.image (pack rows)) := by
  obtain ⟨hl, hm⟩ := h
  induction hl with
  | stop => intro u _; simp [live, pt]
  | @un k t a U tail ih =>
    intro u htu
    have hu_true : u = true := by cases u <;> simp at htu <;> rfl
    subst hu_true
    have ht0 : t ≤ (bif false then 1 else 0) := by simpa using htu
    let z := a ^^^ m
    have hu : Un m a (insert a U) (insert z U) := ⟨U, rfl, rfl⟩
    have ha := hb a (Finset.mem_insert_self _ _)
    have hz : z &&& m = z := by
      apply Nat.eq_of_testBit_eq; intro i
      have hh := congrArg (fun q : Nat => q.testBit i) ha
      simp only [z, Nat.testBit_and, Nat.testBit_xor] at hh ⊢
      cases h₁ : a.testBit i <;> cases h₂ : m.testBit i <;> simp_all
    have fresh := hu.fresh tail hm
    have freshP : pack rows z ∉ (insert a U).image (pack rows) := by
      intro hx
      obtain ⟨b, hb', e⟩ := Finset.mem_image.mp hx
      apply fresh; apply Or.inl; change z ∈ _; rw [← pack_inj_mask rows m cover (hb b hb') hz e]; exact hb'
    have sep0 : pack rows z ≠ 0 := by
      intro eq
      have e := pack_inj_mask rows m cover hz (x := z) (y := 0) (by simp) (eq.trans (pack_zero rows).symm)
      exact fresh (Or.inr (Or.inl e))
    have sep1 : pack rows z ≠ M2 := by
      intro eq
      have e := pack_inj_mask rows m cover hz (x := z) (y := m) (by simp) (eq.trans pm.symm)
      exact fresh (Or.inr (Or.inr e))
    have hop : pack rows z ∈ uopP (pack rows a) := by
      simp only [uopP, Finset.mem_filter, Finset.mem_singleton]
      exact ⟨by simp [z, pack_xor, pm, Nat.xor_comm], sep0, sep1⟩
    have next := ih (by
      intro v hv; rcases Finset.mem_insert.mp hv with rfl | hv
      · exact hz
      · exact hb _ (Finset.mem_insert_of_mem hv)) (hu.min tail hm).2 ht0
    exact Or.inr (Or.inr ⟨rfl, pack rows a, by simp, pack rows z, hop, freshP, U.image (pack rows),
      by simp, by simpa using next⟩)
  | @bi k t d a b U hab hal tail ih =>
    intro u htu
    let z := op d a b
    have hu : Bi Z0 d a b (insert a (insert b U)) (insert z U) := ⟨hab, U, rfl, rfl, hal⟩
    have ha := hb a (Finset.mem_insert_self _ _)
    have hb' := hb b (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    have hz : z &&& m = z := by
      apply Nat.eq_of_testBit_eq; intro i
      have h1 := congrArg (fun q : Nat => q.testBit i) ha
      have h2 := congrArg (fun q : Nat => q.testBit i) hb'
      simp only [z, Nat.testBit_and, op_bit] at h1 h2 ⊢
      cases d <;> cases h₁ : a.testBit i <;> cases h₂ : b.testBit i <;> cases h₃ : m.testBit i <;> simp_all
    have fresh := hu.fresh tail hm
    have freshP : pack rows z ∉ (insert a (insert b U)).image (pack rows) := by
      intro hx
      obtain ⟨v, hv, e⟩ := Finset.mem_image.mp hx
      apply fresh; apply Or.inl; change z ∈ _; rw [← pack_inj_mask rows m cover (hb v hv) hz e]; exact hv
    have sep0 : pack rows z ≠ 0 := by
      intro eq
      have e := pack_inj_mask rows m cover hz (x := z) (y := 0) (by simp) (eq.trans (pack_zero rows).symm)
      exact fresh (Or.inr (Or.inl e))
    have sep1 : pack rows z ≠ M2 := by
      intro eq
      have e := pack_inj_mask rows m cover hz (x := z) (y := m) (by simp) (eq.trans pm.symm)
      exact fresh (Or.inr (Or.inr e))
    have hop : pack rows z ∈ bopP (pack rows a) (pack rows b) := by
      simp only [bopP, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      refine ⟨?_, sep0, sep1⟩
      dsimp only [z]; rw [pack_op]; cases d <;> simp [op]
    have next := ih (by
      intro v hv; rcases Finset.mem_insert.mp hv with rfl | hv
      · exact hz
      · exact hb _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hv))) (hu.min tail hm).2 htu
    exact Or.inr (Or.inl ⟨pack rows a, by simp, pack rows b, by simp,
      fun e => hab (pack_inj_mask rows m cover ha hb' e), pack rows z, hop, freshP, U.image (pack rows),
      by simp, by simpa using next⟩)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma maskCover36 {m : Nat} (rows : List Nat) (mb : m < 2^36)
    (checked : ∀ i : Fin 36, m.testBit i.val = true → i.val ∈ rows) :
    ∀ i : Nat, m.testBit i = true → i ∈ rows := by
  intro i hi
  by_cases sm : i < 36
  · exact checked ⟨i, sm⟩ hi
  · have le : 2^36 ≤ 2^i := Nat.pow_le_pow_right (by decide) (by omega)
    simp [Nat.testBit_lt_two_pow (mb.trans_le le)] at hi

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma packedDirect {m T k t cap : Nat} {S : Finset Nat} (rows xs : List Nat)
    (mcover : ∀ i, m.testBit i = true → i ∈ rows)
    (pm : pack rows m = M2) (pt : pack rows T = M60)
    (bounded : ∀ x ∈ S, x &&& m = x) (hx : S.image (pack rows) = xs.toFinset)
    (nd : xs.Nodup) (no : nopt cap true xs = false) (hk : k ≤ cap) (ht1 : t ≤ 1)
    (h : Min Z0 m T k t S) : False := by
  have hh := packLive rows mcover pm pt h bounded (u := true) (by simpa using ht1)
  rw [hx] at hh
  have bigger : live bopP uopP M60 cap true xs.toFinset := by
    clear no
    induction hk with
    | refl => exact hh
    | step _ ih => exact Or.inl ih
  have yes := nopt_complete cap true xs nd bigger
  simp [no] at yes

end Projection124760

namespace Projection124760
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents Table124760
def full36 : Nat := 68719476735
def target36 : Nat := 4839969726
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
end Projection124760

namespace Projection124760
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents Table124760

def w0 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x61860 48) 0x0) 48) 0xfc0)
def w1 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xa28a7 48) 0xffffffffffff) 48) 0xfffffffc003f)
def w2 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x3f 48) 0xffffffffffff) 48) 0xffffffe1861f) 48) 0xffffffffffff) 48) 0xfffffffc003f)
def w3 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x3f 48) 0xffffffffffff) 48) 0xffffffe49248) 48) 0x0) 48) 0x3f000)
def w4 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x84217 48) 0xffffffffffff) 48) 0xffffffff801f)
def w5 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x318c60 48) 0x0) 48) 0x3e0)
def w6 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x6318c0 48) 0x0) 48) 0xf8000)
def w7 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x3f 48) 0xffffffffffff) 48) 0xffffff84210f) 48) 0xffffffffffff) 48) 0xfffffff003ff)
def w8 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x210847 48) 0xffffffffffff) 48) 0xfffffff003ff)
def w9 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x3f 48) 0xffffffffffff) 48) 0xffffff8c631f) 48) 0xffffffffffff) 48) 0xfffffff0001f)
def w10 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x3f 48) 0xffffffffffff) 48) 0xffffffc63188) 48) 0x0) 48) 0x7c00)
def w11 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x186180 48) 0x0) 48) 0x3f000)
def w12 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x124927 48) 0xffffffffffff) 48) 0xfffffffc003f)
def w13 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x3f 48) 0xffffffffffff) 48) 0xffffffe8a288) 48) 0x0) 48) 0xfc0)
def w14 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x111110 48) 0x0) 48) 0xff00)
def w15 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x444447 48) 0xffffffffffff) 48) 0xfffffff0f00f)
def w16 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x666660 48) 0x0) 48) 0xf0000)
def w17 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x3f 48) 0xffffffffffff) 48) 0xffffffaaaaa8) 48) 0x0) 48) 0xf00)
def w18 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x18c630 48) 0x0) 48) 0x7c00)
def w19 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x3060c1830 48) 0x0) 48) 0x1fc000)
def w20 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x408102040 48) 0x0) 48) 0x7ffe00000)
def w21 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x264c993260 48) 0x0) 48) 0x3f80)
def w22 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x3f 48) 0xffffffffffff) 48) 0xffc08102040f) 48) 0xffffffffffff) 48) 0xfff800003fff)
def w23 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x3f 48) 0xffffffffffff) 48) 0xffc891224488) 48) 0x0) 48) 0xfffc000)
def w24 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x333330 48) 0x0) 48) 0xf00)
def w25 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x666660 48) 0x0) 48) 0xf0)
def w26 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x3f 48) 0xffffffffffff) 48) 0xffffff888888) 48) 0x0) 48) 0xff00)
def w27 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x3f 48) 0xffffffffffff) 48) 0xffffff88888f) 48) 0xffffffffffff) 48) 0xfffffff000ff)
def w28 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x210847 48) 0xffffffffffff) 48) 0xfffffff07c1f)
def w29 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x3f 48) 0xffffffffffff) 48) 0xffffff8c6318) 48) 0x0) 48) 0xf8000)
def w30 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x810204080 48) 0x0) 48) 0xfffc000)
def w31 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xc183060c0 48) 0x0) 48) 0x7f0003f80)
def w32 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x3060c18300 48) 0x0) 48) 0x7f0000000)
def w33 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x3f 48) 0xffffffffffff) 48) 0xffd1a3468d18) 48) 0x0) 48) 0x1fc000)
def w34 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x111110 48) 0x0) 48) 0xf00f0)
def w35 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xc30c30c30 48) 0x0) 48) 0x3f000)
def w36 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1041041040 48) 0x0) 48) 0x3ffc0000)
def w37 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1861861860 48) 0x0) 48) 0xfc0000fc0)
def w38 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x6186186180 48) 0x0) 48) 0xfc0000000)
def w39 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x3f 48) 0xffffffffffff) 48) 0xff820820820f) 48) 0xffffffffffff) 48) 0xfff000000fff)
def w40 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x3f 48) 0xffffffffffff) 48) 0xffa28a28a288) 48) 0x0) 48) 0xfff000)
def w41 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1c0e 48) 0x70381c0e070) 48) 0x0) 48) 0xff8000000)
def w42 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x2010 48) 0x80402010080) 48) 0x7fff) 48) 0xfff000000000)
def w43 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x10884 48) 0x422110884420) 48) 0x7fc0) 48) 0x3fe00)
def w44 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x23118 48) 0x8c46231188c0) 48) 0x0) 48) 0x7fc0000)
def w45 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x3f 48) 0xfffffffc0201) 48) 0x804020100f) 48) 0xffffffff8000) 48) 0x7ffffff)
def w46 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x3f 48) 0xfffffffc4623) 48) 0x1188c4623118) 48) 0x0) 48) 0x1ff000000000)
def w47 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x51450 48) 0x0) 48) 0x3f000)
def w48 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x8080 48) 0x808080808080) 48) 0xff) 48) 0xffff00000000)
def w49 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xc0c0 48) 0xc0c0c0c0c0c0) 48) 0xff00) 48) 0xff0000)
def w50 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x42424 48) 0x242424242420) 48) 0xff) 48) 0xff00)
def w51 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x70707 48) 0x70707070700) 48) 0xff00) 48) 0x0)
def w52 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x3f 48) 0xfffffff80808) 48) 0x8080808080f) 48) 0xffffffff0000) 48) 0xffffff)
def w53 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x3f 48) 0xfffffff91919) 48) 0x191919191918) 48) 0x0) 48) 0xff00000000)
def w54 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x102040810 48) 0x0) 48) 0xfffc000)
def w55 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x60c183060 48) 0x0) 48) 0x7f0000000)
def w56 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x2142850a10 48) 0x0) 48) 0x7f0003f80)
def w57 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x3f 48) 0xffffffffffff) 48) 0xffca952a54a8) 48) 0x0) 48) 0x1fc000)
def w58 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x912244890 48) 0x0) 48) 0x7f0000000)
def w59 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1c3870e1c0 48) 0x0) 48) 0x3f80)
def w60 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x2040810200 48) 0x0) 48) 0x7ffffc000)
def w61 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x3264c99320 48) 0x0) 48) 0x0)
def w62 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x3f 48) 0xffffffffffff) 48) 0xffc081020408) 48) 0x0) 48) 0x1fff80)
def w63 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x70e1c3870 48) 0x0) 48) 0xfe00000)
def w64 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1224489127 48) 0xffffffffffff) 48) 0xfff80000007f)
def w65 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x2040810200 48) 0x0) 48) 0xfffc000)
def w66 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x3f 48) 0xffffffffffff) 48) 0xffc08102040f) 48) 0xffffffffffff) 48) 0xfff8001fffff)
def w67 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x3f 48) 0xffffffffffff) 48) 0xffc993264c98) 48) 0x0) 48) 0x0)
def w68 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x114510 48) 0x0) 48) 0xfc0)
def w69 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x408102040 48) 0x0) 48) 0x7f01fc000)
def w70 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x2244891220 48) 0x0) 48) 0x3f80)
def w71 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x3870e1c380 48) 0x0) 48) 0x7f0000000)
def w72 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x444440 48) 0x0) 48) 0xff000)
def w73 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x111117 48) 0xffffffffffff) 48) 0xffffffff000f)
def w74 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x5294a0 48) 0x0) 48) 0x3e0)
def w75 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x80100200400 48) 0x801002004008) 48) 0x0) 48) 0x1ffffffff)
def w76 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x700e01c03807 48) 0xe01c038070) 48) 0x0) 48) 0xffe00000000)
def w77 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x801002004008 48) 0x10020040080) 48) 0x1fffffff) 48) 0xf00000000000)
def w78 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x2 48) 0x104208410821) 48) 0x42084108217) 48) 0xff000003ff80) 48) 0x7ff)
def w79 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x7 48) 0xe01c038070) 48) 0xe01c0380700) 48) 0xffe0000000) 48) 0x0)
def w80 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x9 48) 0x92124248490) 48) 0x921242484908) 48) 0x7f) 48) 0xfffe00000000)
def w81 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x14 48) 0x2284508a1142) 48) 0x284508a11420) 48) 0x1ffc0000) 48) 0x3ff800)
def w82 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x20 48) 0xc4188310620c) 48) 0x4188310620c0) 48) 0xffe0000000) 48) 0x1ffc00000)
def w83 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x108420 48) 0x0) 48) 0x7fe0)
def w84 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x18c630 48) 0x0) 48) 0xf8000)
def w85 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x3f 48) 0xffffffffffff) 48) 0xffffffa52948) 48) 0x0) 48) 0x7c00)
def w86 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x3 48) 0x80700e01c038) 48) 0x700e01c0380) 48) 0x7f) 48) 0xf00000000000)
def w87 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x4 48) 0x8010020040) 48) 0x80100200400) 48) 0xffffffff80) 48) 0x0)
def w88 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x6 48) 0x40c819032064) 48) 0xc8190320647) 48) 0xff0000000000) 48) 0x1ffc00000)
def w89 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x8 48) 0x190320640c81) 48) 0x90320640c818) 48) 0x3ffff) 48) 0xf00000000000)
def w90 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x10 48) 0x821042084108) 48) 0x210420841080) 48) 0x1ffc0000) 48) 0xffe000007ff)
def w91 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x21 48) 0x242484909212) 48) 0x424849092120) 48) 0xffe0000000) 48) 0x3ff800)
def w92 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x38 48) 0x700e01c0380) 48) 0x700e01c03807) 48) 0xff0000000000) 48) 0x0)
def w93 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x4514514517 48) 0xffffffffffff) 48) 0xfff03f00003f)
def w94 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x6 48) 0x30180c06030) 48) 0x0) 48) 0x7fc0000)
def w95 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x8 48) 0x40201008040) 48) 0x0) 48) 0x1ffff8000000)
def w96 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x30 48) 0x180c06030180) 48) 0x3f) 48) 0xe00000000000)
def w97 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x10c 48) 0x86432190c860) 48) 0x3f) 48) 0xe0000003fe00)
def w98 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x3f 48) 0xfffffffffe01) 48) 0x804020100f) 48) 0xffffffffffc0) 48) 0x3ffff)
def w99 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x3f 48) 0xfffffffffe51) 48) 0x28944a251288) 48) 0x0) 48) 0xffffc0000)
def w100 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x4 48) 0x208410821042) 48) 0x84108210427) 48) 0xff001ffc0000) 48) 0x3ff800)
def xs0 : List Nat := [w0, w1, w2, w3]
def root0_0 : List Nat := [w0, w1, w2, w3]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma no_root0_0 : nopt 6 true root0_0 = false := by decide +kernel
def viable0 : List (List Nat) := [root0_0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check0 : checkedBank 6 xs0 = true := by
  have hc : ((xs0.sublists.filter (rootAt 6)).all (fun l => viable0.contains l)) = true := by decide +kernel
  apply List.all_eq_true.mpr
  intro l hl
  have hm := List.contains_iff_mem.mp (List.all_eq_true.mp hc l hl)
  have no : viable0.all (fun l => !nopt 6 true l) = true := by
    simp only [viable0, List.all_cons, List.all_nil, no_root0_0]
    rfl
  exact List.all_eq_true.mp no l hm
def xs1 : List Nat := [w4, w5, w6, w7]
def root1_0 : List Nat := [w4, w5, w6, w7]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma no_root1_0 : nopt 6 true root1_0 = false := by decide +kernel
def viable1 : List (List Nat) := [root1_0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check1 : checkedBank 6 xs1 = true := by
  have hc : ((xs1.sublists.filter (rootAt 6)).all (fun l => viable1.contains l)) = true := by decide +kernel
  apply List.all_eq_true.mpr
  intro l hl
  have hm := List.contains_iff_mem.mp (List.all_eq_true.mp hc l hl)
  have no : viable1.all (fun l => !nopt 6 true l) = true := by
    simp only [viable1, List.all_cons, List.all_nil, no_root1_0]
    rfl
  exact List.all_eq_true.mp no l hm
def xs2 : List Nat := [w8, w6, w9, w10]
def root2_0 : List Nat := [w8, w6, w9, w10]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma no_root2_0 : nopt 6 true root2_0 = false := by decide +kernel
def viable2 : List (List Nat) := [root2_0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check2 : checkedBank 6 xs2 = true := by
  have hc : ((xs2.sublists.filter (rootAt 6)).all (fun l => viable2.contains l)) = true := by decide +kernel
  apply List.all_eq_true.mpr
  intro l hl
  have hm := List.contains_iff_mem.mp (List.all_eq_true.mp hc l hl)
  have no : viable2.all (fun l => !nopt 6 true l) = true := by
    simp only [viable2, List.all_cons, List.all_nil, no_root2_0]
    rfl
  exact List.all_eq_true.mp no l hm
def xs3 : List Nat := [w0, w1, w11, w3]
def root3_0 : List Nat := [w0, w1, w11, w3]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma no_root3_0 : nopt 6 true root3_0 = false := by decide +kernel
def viable3 : List (List Nat) := [root3_0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check3 : checkedBank 6 xs3 = true := by
  have hc : ((xs3.sublists.filter (rootAt 6)).all (fun l => viable3.contains l)) = true := by decide +kernel
  apply List.all_eq_true.mpr
  intro l hl
  have hm := List.contains_iff_mem.mp (List.all_eq_true.mp hc l hl)
  have no : viable3.all (fun l => !nopt 6 true l) = true := by
    simp only [viable3, List.all_cons, List.all_nil, no_root3_0]
    rfl
  exact List.all_eq_true.mp no l hm
def xs4 : List Nat := [w0, w12, w11, w13]
def root4_0 : List Nat := [w0, w12, w11, w13]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma no_root4_0 : nopt 6 true root4_0 = false := by decide +kernel
def viable4 : List (List Nat) := [root4_0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check4 : checkedBank 6 xs4 = true := by
  have hc : ((xs4.sublists.filter (rootAt 6)).all (fun l => viable4.contains l)) = true := by decide +kernel
  apply List.all_eq_true.mpr
  intro l hl
  have hm := List.contains_iff_mem.mp (List.all_eq_true.mp hc l hl)
  have no : viable4.all (fun l => !nopt 6 true l) = true := by
    simp only [viable4, List.all_cons, List.all_nil, no_root4_0]
    rfl
  exact List.all_eq_true.mp no l hm
def xs5 : List Nat := [w14, w15, w16, w17]
def root5_0 : List Nat := [w14, w15, w16, w17]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma no_root5_0 : nopt 6 true root5_0 = false := by decide +kernel
def viable5 : List (List Nat) := [root5_0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check5 : checkedBank 6 xs5 = true := by
  have hc : ((xs5.sublists.filter (rootAt 6)).all (fun l => viable5.contains l)) = true := by decide +kernel
  apply List.all_eq_true.mpr
  intro l hl
  have hm := List.contains_iff_mem.mp (List.all_eq_true.mp hc l hl)
  have no : viable5.all (fun l => !nopt 6 true l) = true := by
    simp only [viable5, List.all_cons, List.all_nil, no_root5_0]
    rfl
  exact List.all_eq_true.mp no l hm
def xs6 : List Nat := [w4, w18, w5, w6, w7]
def root6_0 : List Nat := [w4, w18, w5, w6, w7]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma no_root6_0 : nopt 6 true root6_0 = false := by decide +kernel
def root6_1 : List Nat := [w4, w18, w5, w6]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma no_root6_1 : nopt 6 true root6_1 = false := by decide +kernel
def root6_2 : List Nat := [w4, w18, w5, w7]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma no_root6_2 : nopt 6 true root6_2 = false := by decide +kernel
def root6_3 : List Nat := [w4, w5, w6, w7]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma no_root6_3 : nopt 6 true root6_3 = false := by decide +kernel
def viable6 : List (List Nat) := [root6_0, root6_1, root6_2, root6_3]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check6 : checkedBank 6 xs6 = true := by
  have hc : ((xs6.sublists.filter (rootAt 6)).all (fun l => viable6.contains l)) = true := by decide +kernel
  apply List.all_eq_true.mpr
  intro l hl
  have hm := List.contains_iff_mem.mp (List.all_eq_true.mp hc l hl)
  have no : viable6.all (fun l => !nopt 6 true l) = true := by
    simp only [viable6, List.all_cons, List.all_nil, no_root6_0, no_root6_1, no_root6_2, no_root6_3]
    rfl
  exact List.all_eq_true.mp no l hm
def xs7 : List Nat := [w19, w20, w21, w22, w23]
def root7_0 : List Nat := [w19, w20, w21, w22, w23]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma no_root7_0 : nopt 7 true root7_0 = false := by decide +kernel
def viable7 : List (List Nat) := [root7_0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check7 : checkedBank 7 xs7 = true := by
  have hc : ((xs7.sublists.filter (rootAt 7)).all (fun l => viable7.contains l)) = true := by decide +kernel
  apply List.all_eq_true.mpr
  intro l hl
  have hm := List.contains_iff_mem.mp (List.all_eq_true.mp hc l hl)
  have no : viable7.all (fun l => !nopt 7 true l) = true := by
    simp only [viable7, List.all_cons, List.all_nil, no_root7_0]
    rfl
  exact List.all_eq_true.mp no l hm
def xs8 : List Nat := [w4, w6, w7, w10]
def root8_0 : List Nat := [w4, w6, w7, w10]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma no_root8_0 : nopt 6 true root8_0 = false := by decide +kernel
def viable8 : List (List Nat) := [root8_0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check8 : checkedBank 6 xs8 = true := by
  have hc : ((xs8.sublists.filter (rootAt 6)).all (fun l => viable8.contains l)) = true := by decide +kernel
  apply List.all_eq_true.mpr
  intro l hl
  have hm := List.contains_iff_mem.mp (List.all_eq_true.mp hc l hl)
  have no : viable8.all (fun l => !nopt 6 true l) = true := by
    simp only [viable8, List.all_cons, List.all_nil, no_root8_0]
    rfl
  exact List.all_eq_true.mp no l hm
def xs9 : List Nat := [w24, w25, w26, w27]
def root9_0 : List Nat := [w24, w25, w26, w27]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma no_root9_0 : nopt 6 true root9_0 = false := by decide +kernel
def viable9 : List (List Nat) := [root9_0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check9 : checkedBank 6 xs9 = true := by
  have hc : ((xs9.sublists.filter (rootAt 6)).all (fun l => viable9.contains l)) = true := by decide +kernel
  apply List.all_eq_true.mpr
  intro l hl
  have hm := List.contains_iff_mem.mp (List.all_eq_true.mp hc l hl)
  have no : viable9.all (fun l => !nopt 6 true l) = true := by
    simp only [viable9, List.all_cons, List.all_nil, no_root9_0]
    rfl
  exact List.all_eq_true.mp no l hm
def xs10 : List Nat := [w18, w28, w7, w29]
def root10_0 : List Nat := [w18, w28, w7, w29]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma no_root10_0 : nopt 6 true root10_0 = false := by decide +kernel
def viable10 : List (List Nat) := [root10_0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check10 : checkedBank 6 xs10 = true := by
  have hc : ((xs10.sublists.filter (rootAt 6)).all (fun l => viable10.contains l)) = true := by decide +kernel
  apply List.all_eq_true.mpr
  intro l hl
  have hm := List.contains_iff_mem.mp (List.all_eq_true.mp hc l hl)
  have no : viable10.all (fun l => !nopt 6 true l) = true := by
    simp only [viable10, List.all_cons, List.all_nil, no_root10_0]
    rfl
  exact List.all_eq_true.mp no l hm
def xs11 : List Nat := [w30, w31, w32, w22, w33]
def root11_0 : List Nat := [w30, w31, w32, w22, w33]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma no_root11_0 : nopt 7 true root11_0 = false := by decide +kernel
def viable11 : List (List Nat) := [root11_0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check11 : checkedBank 7 xs11 = true := by
  have hc : ((xs11.sublists.filter (rootAt 7)).all (fun l => viable11.contains l)) = true := by decide +kernel
  apply List.all_eq_true.mpr
  intro l hl
  have hm := List.contains_iff_mem.mp (List.all_eq_true.mp hc l hl)
  have no : viable11.all (fun l => !nopt 7 true l) = true := by
    simp only [viable11, List.all_cons, List.all_nil, no_root11_0]
    rfl
  exact List.all_eq_true.mp no l hm
def xs12 : List Nat := [w14, w34, w16, w17]
def root12_0 : List Nat := [w14, w34, w16, w17]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma no_root12_0 : nopt 6 true root12_0 = false := by decide +kernel
def viable12 : List (List Nat) := [root12_0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check12 : checkedBank 6 xs12 = true := by
  have hc : ((xs12.sublists.filter (rootAt 6)).all (fun l => viable12.contains l)) = true := by decide +kernel
  apply List.all_eq_true.mpr
  intro l hl
  have hm := List.contains_iff_mem.mp (List.all_eq_true.mp hc l hl)
  have no : viable12.all (fun l => !nopt 6 true l) = true := by
    simp only [viable12, List.all_cons, List.all_nil, no_root12_0]
    rfl
  exact List.all_eq_true.mp no l hm
def xs13 : List Nat := [w35, w36, w37, w38, w39, w40]
def root13_0 : List Nat := [w35, w36, w37, w38, w39, w40]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma no_root13_0 : nopt 7 true root13_0 = false := by decide +kernel
def root13_1 : List Nat := [w35, w36, w37, w38, w40]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma no_root13_1 : nopt 7 true root13_1 = false := by decide +kernel
def root13_2 : List Nat := [w35, w36, w37, w39, w40]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma no_root13_2 : nopt 7 true root13_2 = false := by decide +kernel
def root13_3 : List Nat := [w35, w37, w38, w39, w40]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma no_root13_3 : nopt 7 true root13_3 = false := by decide +kernel
def root13_4 : List Nat := [w36, w37, w38, w39, w40]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma no_root13_4 : nopt 7 true root13_4 = false := by decide +kernel
def viable13 : List (List Nat) := [root13_0, root13_1, root13_2, root13_3, root13_4]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check13 : checkedBank 7 xs13 = true := by
  have hc : ((xs13.sublists.filter (rootAt 7)).all (fun l => viable13.contains l)) = true := by decide +kernel
  apply List.all_eq_true.mpr
  intro l hl
  have hm := List.contains_iff_mem.mp (List.all_eq_true.mp hc l hl)
  have no : viable13.all (fun l => !nopt 7 true l) = true := by
    simp only [viable13, List.all_cons, List.all_nil, no_root13_0, no_root13_1, no_root13_2, no_root13_3, no_root13_4]
    rfl
  exact List.all_eq_true.mp no l hm
def xs14 : List Nat := [w41, w42, w43, w44, w45, w46]
def root14_0 : List Nat := [w41, w42, w43, w44, w45, w46]
def children14_0 := kidsL true 8 root14_0
def block14_0_0 := ((children14_0).drop 0).take 4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma denied14_0_0 : block14_0_0.all (fun child => !nopt 8 child.1 child.2) = true := by decide +kernel
def block14_0_1 := ((children14_0).drop 4).take 4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma denied14_0_1 : block14_0_1.all (fun child => !nopt 8 child.1 child.2) = true := by decide +kernel
def block14_0_2 := ((children14_0).drop 8).take 4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma denied14_0_2 : block14_0_2.all (fun child => !nopt 8 child.1 child.2) = true := by decide +kernel
def block14_0_3 := ((children14_0).drop 12).take 4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma denied14_0_3 : block14_0_3.all (fun child => !nopt 8 child.1 child.2) = true := by decide +kernel
def block14_0_4 := ((children14_0).drop 16).take 4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma denied14_0_4 : block14_0_4.all (fun child => !nopt 8 child.1 child.2) = true := by decide +kernel
def block14_0_5 := ((children14_0).drop 20).take 4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma denied14_0_5 : block14_0_5.all (fun child => !nopt 8 child.1 child.2) = true := by decide +kernel
def block14_0_6 := ((children14_0).drop 24).take 4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma denied14_0_6 : block14_0_6.all (fun child => !nopt 8 child.1 child.2) = true := by decide +kernel
def block14_0_7 := ((children14_0).drop 28).take 4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma denied14_0_7 : block14_0_7.all (fun child => !nopt 8 child.1 child.2) = true := by decide +kernel
def block14_0_8 := ((children14_0).drop 32).take 4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma denied14_0_8 : block14_0_8.all (fun child => !nopt 8 child.1 child.2) = true := by decide +kernel
def block14_0_9 := ((children14_0).drop 36).take 4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma denied14_0_9 : block14_0_9.all (fun child => !nopt 8 child.1 child.2) = true := by decide +kernel
def block14_0_10 := ((children14_0).drop 40).take 4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma denied14_0_10 : block14_0_10.all (fun child => !nopt 8 child.1 child.2) = true := by decide +kernel
def block14_0_11 := ((children14_0).drop 44).take 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma denied14_0_11 : block14_0_11.all (fun child => !nopt 8 child.1 child.2) = true := by decide +kernel
def parts14_0 : List (List (Bool × List Nat)) := [block14_0_0, block14_0_1, block14_0_2, block14_0_3, block14_0_4, block14_0_5, block14_0_6, block14_0_7, block14_0_8, block14_0_9, block14_0_10, block14_0_11]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma no_root14_0 : nopt 9 true root14_0 = false := by
  apply ruleOutParts (k := 7) root14_0 parts14_0 (by decide +kernel) (by decide +kernel)
  simp only [parts14_0, List.all_cons, List.all_nil, denied14_0_0, denied14_0_1, denied14_0_2, denied14_0_3, denied14_0_4, denied14_0_5, denied14_0_6, denied14_0_7, denied14_0_8, denied14_0_9, denied14_0_10, denied14_0_11]
  rfl
def viable14 : List (List Nat) := [root14_0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check14 : checkedBank 9 xs14 = true := by
  have hc : ((xs14.sublists.filter (rootAt 9)).all (fun l => viable14.contains l)) = true := by decide +kernel
  apply List.all_eq_true.mpr
  intro l hl
  have hm := List.contains_iff_mem.mp (List.all_eq_true.mp hc l hl)
  have no : viable14.all (fun l => !nopt 9 true l) = true := by
    simp only [viable14, List.all_cons, List.all_nil, no_root14_0]
    rfl
  exact List.all_eq_true.mp no l hm
def xs15 : List Nat := [w47, w0, w2, w13]
def root15_0 : List Nat := [w47, w0, w2, w13]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma no_root15_0 : nopt 7 true root15_0 = false := by decide +kernel
def viable15 : List (List Nat) := [root15_0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check15 : checkedBank 7 xs15 = true := by
  have hc : ((xs15.sublists.filter (rootAt 7)).all (fun l => viable15.contains l)) = true := by decide +kernel
  apply List.all_eq_true.mpr
  intro l hl
  have hm := List.contains_iff_mem.mp (List.all_eq_true.mp hc l hl)
  have no : viable15.all (fun l => !nopt 7 true l) = true := by
    simp only [viable15, List.all_cons, List.all_nil, no_root15_0]
    rfl
  exact List.all_eq_true.mp no l hm
def xs16 : List Nat := [w35, w37, w38, w39, w40]
def root16_0 : List Nat := [w35, w37, w38, w39, w40]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma no_root16_0 : nopt 8 true root16_0 = false := by decide +kernel
def viable16 : List (List Nat) := [root16_0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check16 : checkedBank 8 xs16 = true := by
  have hc : ((xs16.sublists.filter (rootAt 8)).all (fun l => viable16.contains l)) = true := by decide +kernel
  apply List.all_eq_true.mpr
  intro l hl
  have hm := List.contains_iff_mem.mp (List.all_eq_true.mp hc l hl)
  have no : viable16.all (fun l => !nopt 8 true l) = true := by
    simp only [viable16, List.all_cons, List.all_nil, no_root16_0]
    rfl
  exact List.all_eq_true.mp no l hm
def xs17 : List Nat := [w47, w11, w2, w13]
def root17_0 : List Nat := [w47, w11, w2, w13]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma no_root17_0 : nopt 7 true root17_0 = false := by decide +kernel
def viable17 : List (List Nat) := [root17_0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check17 : checkedBank 7 xs17 = true := by
  have hc : ((xs17.sublists.filter (rootAt 7)).all (fun l => viable17.contains l)) = true := by decide +kernel
  apply List.all_eq_true.mpr
  intro l hl
  have hm := List.contains_iff_mem.mp (List.all_eq_true.mp hc l hl)
  have no : viable17.all (fun l => !nopt 7 true l) = true := by
    simp only [viable17, List.all_cons, List.all_nil, no_root17_0]
    rfl
  exact List.all_eq_true.mp no l hm
def xs18 : List Nat := [w48, w49, w50, w51, w52, w53]
def root18_0 : List Nat := [w48, w49, w50, w51, w52, w53]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma no_root18_0 : nopt 9 true root18_0 = false := by decide +kernel
def viable18 : List (List Nat) := [root18_0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check18 : checkedBank 9 xs18 = true := by
  have hc : ((xs18.sublists.filter (rootAt 9)).all (fun l => viable18.contains l)) = true := by decide +kernel
  apply List.all_eq_true.mpr
  intro l hl
  have hm := List.contains_iff_mem.mp (List.all_eq_true.mp hc l hl)
  have no : viable18.all (fun l => !nopt 9 true l) = true := by
    simp only [viable18, List.all_cons, List.all_nil, no_root18_0]
    rfl
  exact List.all_eq_true.mp no l hm
def xs19 : List Nat := [w35, w36, w37, w38, w40]
def root19_0 : List Nat := [w35, w36, w37, w38, w40]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma no_root19_0 : nopt 8 true root19_0 = false := by decide +kernel
def viable19 : List (List Nat) := [root19_0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check19 : checkedBank 8 xs19 = true := by
  have hc : ((xs19.sublists.filter (rootAt 8)).all (fun l => viable19.contains l)) = true := by decide +kernel
  apply List.all_eq_true.mpr
  intro l hl
  have hm := List.contains_iff_mem.mp (List.all_eq_true.mp hc l hl)
  have no : viable19.all (fun l => !nopt 8 true l) = true := by
    simp only [viable19, List.all_cons, List.all_nil, no_root19_0]
    rfl
  exact List.all_eq_true.mp no l hm
def xs20 : List Nat := [w54, w55, w56, w22, w57]
def root20_0 : List Nat := [w54, w55, w56, w22, w57]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma no_root20_0 : nopt 7 true root20_0 = false := by decide +kernel
def viable20 : List (List Nat) := [root20_0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check20 : checkedBank 7 xs20 = true := by
  have hc : ((xs20.sublists.filter (rootAt 7)).all (fun l => viable20.contains l)) = true := by decide +kernel
  apply List.all_eq_true.mpr
  intro l hl
  have hm := List.contains_iff_mem.mp (List.all_eq_true.mp hc l hl)
  have no : viable20.all (fun l => !nopt 7 true l) = true := by
    simp only [viable20, List.all_cons, List.all_nil, no_root20_0]
    rfl
  exact List.all_eq_true.mp no l hm
def xs21 : List Nat := [w47, w0, w2, w13]
def root21_0 : List Nat := [w47, w0, w2, w13]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma no_root21_0 : nopt 6 true root21_0 = false := by decide +kernel
def viable21 : List (List Nat) := [root21_0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check21 : checkedBank 6 xs21 = true := by
  have hc : ((xs21.sublists.filter (rootAt 6)).all (fun l => viable21.contains l)) = true := by decide +kernel
  apply List.all_eq_true.mpr
  intro l hl
  have hm := List.contains_iff_mem.mp (List.all_eq_true.mp hc l hl)
  have no : viable21.all (fun l => !nopt 6 true l) = true := by
    simp only [viable21, List.all_cons, List.all_nil, no_root21_0]
    rfl
  exact List.all_eq_true.mp no l hm
def xs22 : List Nat := [w47, w11, w2, w13]
def root22_0 : List Nat := [w47, w11, w2, w13]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma no_root22_0 : nopt 6 true root22_0 = false := by decide +kernel
def viable22 : List (List Nat) := [root22_0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check22 : checkedBank 6 xs22 = true := by
  have hc : ((xs22.sublists.filter (rootAt 6)).all (fun l => viable22.contains l)) = true := by decide +kernel
  apply List.all_eq_true.mpr
  intro l hl
  have hm := List.contains_iff_mem.mp (List.all_eq_true.mp hc l hl)
  have no : viable22.all (fun l => !nopt 6 true l) = true := by
    simp only [viable22, List.all_cons, List.all_nil, no_root22_0]
    rfl
  exact List.all_eq_true.mp no l hm
def xs23 : List Nat := [w58, w59, w60, w61, w62]
def root23_0 : List Nat := [w58, w59, w60, w61, w62]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma no_root23_0 : nopt 7 true root23_0 = false := by decide +kernel
def viable23 : List (List Nat) := [root23_0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check23 : checkedBank 7 xs23 = true := by
  have hc : ((xs23.sublists.filter (rootAt 7)).all (fun l => viable23.contains l)) = true := by decide +kernel
  apply List.all_eq_true.mpr
  intro l hl
  have hm := List.contains_iff_mem.mp (List.all_eq_true.mp hc l hl)
  have no : viable23.all (fun l => !nopt 7 true l) = true := by
    simp only [viable23, List.all_cons, List.all_nil, no_root23_0]
    rfl
  exact List.all_eq_true.mp no l hm
def xs24 : List Nat := [w63, w64, w65, w66, w67]
def root24_0 : List Nat := [w63, w64, w65, w66, w67]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma no_root24_0 : nopt 7 true root24_0 = false := by decide +kernel
def viable24 : List (List Nat) := [root24_0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check24 : checkedBank 7 xs24 = true := by
  have hc : ((xs24.sublists.filter (rootAt 7)).all (fun l => viable24.contains l)) = true := by decide +kernel
  apply List.all_eq_true.mpr
  intro l hl
  have hm := List.contains_iff_mem.mp (List.all_eq_true.mp hc l hl)
  have no : viable24.all (fun l => !nopt 7 true l) = true := by
    simp only [viable24, List.all_cons, List.all_nil, no_root24_0]
    rfl
  exact List.all_eq_true.mp no l hm
def xs25 : List Nat := [w1, w68, w11, w2]
def root25_0 : List Nat := [w1, w68, w11, w2]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma no_root25_0 : nopt 6 true root25_0 = false := by decide +kernel
def viable25 : List (List Nat) := [root25_0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check25 : checkedBank 6 xs25 = true := by
  have hc : ((xs25.sublists.filter (rootAt 6)).all (fun l => viable25.contains l)) = true := by decide +kernel
  apply List.all_eq_true.mpr
  intro l hl
  have hm := List.contains_iff_mem.mp (List.all_eq_true.mp hc l hl)
  have no : viable25.all (fun l => !nopt 6 true l) = true := by
    simp only [viable25, List.all_cons, List.all_nil, no_root25_0]
    rfl
  exact List.all_eq_true.mp no l hm
def xs26 : List Nat := [w0, w1, w68, w11]
def root26_0 : List Nat := [w0, w1, w68, w11]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma no_root26_0 : nopt 6 true root26_0 = false := by decide +kernel
def viable26 : List (List Nat) := [root26_0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check26 : checkedBank 6 xs26 = true := by
  have hc : ((xs26.sublists.filter (rootAt 6)).all (fun l => viable26.contains l)) = true := by decide +kernel
  apply List.all_eq_true.mpr
  intro l hl
  have hm := List.contains_iff_mem.mp (List.all_eq_true.mp hc l hl)
  have no : viable26.all (fun l => !nopt 6 true l) = true := by
    simp only [viable26, List.all_cons, List.all_nil, no_root26_0]
    rfl
  exact List.all_eq_true.mp no l hm
def xs27 : List Nat := [w69, w70, w71, w66, w67]
def root27_0 : List Nat := [w69, w70, w71, w66, w67]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma no_root27_0 : nopt 7 true root27_0 = false := by decide +kernel
def viable27 : List (List Nat) := [root27_0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check27 : checkedBank 7 xs27 = true := by
  have hc : ((xs27.sublists.filter (rootAt 7)).all (fun l => viable27.contains l)) = true := by decide +kernel
  apply List.all_eq_true.mpr
  intro l hl
  have hm := List.contains_iff_mem.mp (List.all_eq_true.mp hc l hl)
  have no : viable27.all (fun l => !nopt 7 true l) = true := by
    simp only [viable27, List.all_cons, List.all_nil, no_root27_0]
    rfl
  exact List.all_eq_true.mp no l hm
def xs28 : List Nat := [w24, w72, w25, w26]
def root28_0 : List Nat := [w24, w72, w25, w26]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma no_root28_0 : nopt 6 true root28_0 = false := by decide +kernel
def viable28 : List (List Nat) := [root28_0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check28 : checkedBank 6 xs28 = true := by
  have hc : ((xs28.sublists.filter (rootAt 6)).all (fun l => viable28.contains l)) = true := by decide +kernel
  apply List.all_eq_true.mpr
  intro l hl
  have hm := List.contains_iff_mem.mp (List.all_eq_true.mp hc l hl)
  have no : viable28.all (fun l => !nopt 6 true l) = true := by
    simp only [viable28, List.all_cons, List.all_nil, no_root28_0]
    rfl
  exact List.all_eq_true.mp no l hm
def xs29 : List Nat := [w0, w68, w2, w3]
def root29_0 : List Nat := [w0, w68, w2, w3]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma no_root29_0 : nopt 6 true root29_0 = false := by decide +kernel
def viable29 : List (List Nat) := [root29_0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check29 : checkedBank 6 xs29 = true := by
  have hc : ((xs29.sublists.filter (rootAt 6)).all (fun l => viable29.contains l)) = true := by decide +kernel
  apply List.all_eq_true.mpr
  intro l hl
  have hm := List.contains_iff_mem.mp (List.all_eq_true.mp hc l hl)
  have no : viable29.all (fun l => !nopt 6 true l) = true := by
    simp only [viable29, List.all_cons, List.all_nil, no_root29_0]
    rfl
  exact List.all_eq_true.mp no l hm
def xs30 : List Nat := [w68, w11, w2, w3]
def root30_0 : List Nat := [w68, w11, w2, w3]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma no_root30_0 : nopt 6 true root30_0 = false := by decide +kernel
def viable30 : List (List Nat) := [root30_0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check30 : checkedBank 6 xs30 = true := by
  have hc : ((xs30.sublists.filter (rootAt 6)).all (fun l => viable30.contains l)) = true := by decide +kernel
  apply List.all_eq_true.mpr
  intro l hl
  have hm := List.contains_iff_mem.mp (List.all_eq_true.mp hc l hl)
  have no : viable30.all (fun l => !nopt 6 true l) = true := by
    simp only [viable30, List.all_cons, List.all_nil, no_root30_0]
    rfl
  exact List.all_eq_true.mp no l hm
def xs31 : List Nat := [w73, w24, w25, w27]
def root31_0 : List Nat := [w73, w24, w25, w27]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma no_root31_0 : nopt 6 true root31_0 = false := by decide +kernel
def viable31 : List (List Nat) := [root31_0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check31 : checkedBank 6 xs31 = true := by
  have hc : ((xs31.sublists.filter (rootAt 6)).all (fun l => viable31.contains l)) = true := by decide +kernel
  apply List.all_eq_true.mpr
  intro l hl
  have hm := List.contains_iff_mem.mp (List.all_eq_true.mp hc l hl)
  have no : viable31.all (fun l => !nopt 6 true l) = true := by
    simp only [viable31, List.all_cons, List.all_nil, no_root31_0]
    rfl
  exact List.all_eq_true.mp no l hm
def xs32 : List Nat := [w4, w74, w6, w7]
def root32_0 : List Nat := [w4, w74, w6, w7]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma no_root32_0 : nopt 6 true root32_0 = false := by decide +kernel
def viable32 : List (List Nat) := [root32_0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check32 : checkedBank 6 xs32 = true := by
  have hc : ((xs32.sublists.filter (rootAt 6)).all (fun l => viable32.contains l)) = true := by decide +kernel
  apply List.all_eq_true.mpr
  intro l hl
  have hm := List.contains_iff_mem.mp (List.all_eq_true.mp hc l hl)
  have no : viable32.all (fun l => !nopt 6 true l) = true := by
    simp only [viable32, List.all_cons, List.all_nil, no_root32_0]
    rfl
  exact List.all_eq_true.mp no l hm
def xs33 : List Nat := [w47, w0, w12, w11]
def root33_0 : List Nat := [w47, w0, w12, w11]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma no_root33_0 : nopt 6 true root33_0 = false := by decide +kernel
def viable33 : List (List Nat) := [root33_0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check33 : checkedBank 6 xs33 = true := by
  have hc : ((xs33.sublists.filter (rootAt 6)).all (fun l => viable33.contains l)) = true := by decide +kernel
  apply List.all_eq_true.mpr
  intro l hl
  have hm := List.contains_iff_mem.mp (List.all_eq_true.mp hc l hl)
  have no : viable33.all (fun l => !nopt 6 true l) = true := by
    simp only [viable33, List.all_cons, List.all_nil, no_root33_0]
    rfl
  exact List.all_eq_true.mp no l hm
def xs34 : List Nat := [w4, w18, w74, w6]
def root34_0 : List Nat := [w4, w18, w74, w6]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma no_root34_0 : nopt 6 true root34_0 = false := by decide +kernel
def viable34 : List (List Nat) := [root34_0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check34 : checkedBank 6 xs34 = true := by
  have hc : ((xs34.sublists.filter (rootAt 6)).all (fun l => viable34.contains l)) = true := by decide +kernel
  apply List.all_eq_true.mpr
  intro l hl
  have hm := List.contains_iff_mem.mp (List.all_eq_true.mp hc l hl)
  have no : viable34.all (fun l => !nopt 6 true l) = true := by
    simp only [viable34, List.all_cons, List.all_nil, no_root34_0]
    rfl
  exact List.all_eq_true.mp no l hm
def xs35 : List Nat := [w73, w24, w72, w25, w27]
def root35_0 : List Nat := [w73, w24, w72, w25, w27]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma no_root35_0 : nopt 6 true root35_0 = false := by decide +kernel
def root35_1 : List Nat := [w73, w24, w72, w25]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma no_root35_1 : nopt 6 true root35_1 = false := by decide +kernel
def root35_2 : List Nat := [w73, w24, w25, w27]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma no_root35_2 : nopt 6 true root35_2 = false := by decide +kernel
def root35_3 : List Nat := [w73, w72, w25, w27]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma no_root35_3 : nopt 6 true root35_3 = false := by decide +kernel
def viable35 : List (List Nat) := [root35_0, root35_1, root35_2, root35_3]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check35 : checkedBank 6 xs35 = true := by
  have hc : ((xs35.sublists.filter (rootAt 6)).all (fun l => viable35.contains l)) = true := by decide +kernel
  apply List.all_eq_true.mpr
  intro l hl
  have hm := List.contains_iff_mem.mp (List.all_eq_true.mp hc l hl)
  have no : viable35.all (fun l => !nopt 6 true l) = true := by
    simp only [viable35, List.all_cons, List.all_nil, no_root35_0, no_root35_1, no_root35_2, no_root35_3]
    rfl
  exact List.all_eq_true.mp no l hm
def xs36 : List Nat := [w75, w76, w77, w78, w79, w80, w81, w82]
def root36_0 : List Nat := [w75, w76, w77, w78, w79, w80, w81, w82]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma no_root36_0 : nopt 9 true root36_0 = false := by decide +kernel
def root36_1 : List Nat := [w75, w76, w77, w78, w79, w80, w81]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma no_root36_1 : nopt 9 true root36_1 = false := by decide +kernel
def root36_2 : List Nat := [w75, w76, w77, w78, w79, w80, w82]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma no_root36_2 : nopt 9 true root36_2 = false := by decide +kernel
def root36_3 : List Nat := [w75, w76, w77, w78, w79, w81, w82]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma no_root36_3 : nopt 9 true root36_3 = false := by decide +kernel
def root36_4 : List Nat := [w75, w76, w77, w79, w80, w81, w82]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma no_root36_4 : nopt 9 true root36_4 = false := by decide +kernel
def viable36 : List (List Nat) := [root36_0, root36_1, root36_2, root36_3, root36_4]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check36 : checkedBank 9 xs36 = true := by
  have hc : ((xs36.sublists.filter (rootAt 9)).all (fun l => viable36.contains l)) = true := by decide +kernel
  apply List.all_eq_true.mpr
  intro l hl
  have hm := List.contains_iff_mem.mp (List.all_eq_true.mp hc l hl)
  have no : viable36.all (fun l => !nopt 9 true l) = true := by
    simp only [viable36, List.all_cons, List.all_nil, no_root36_0, no_root36_1, no_root36_2, no_root36_3, no_root36_4]
    rfl
  exact List.all_eq_true.mp no l hm
def xs37 : List Nat := [w83, w84, w8, w9, w10]
def root37_0 : List Nat := [w83, w84, w8, w9, w10]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma no_root37_0 : nopt 6 true root37_0 = false := by decide +kernel
def root37_1 : List Nat := [w83, w84, w8, w9]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma no_root37_1 : nopt 6 true root37_1 = false := by decide +kernel
def root37_2 : List Nat := [w83, w84, w9, w10]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma no_root37_2 : nopt 6 true root37_2 = false := by decide +kernel
def root37_3 : List Nat := [w83, w8, w9, w10]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma no_root37_3 : nopt 6 true root37_3 = false := by decide +kernel
def viable37 : List (List Nat) := [root37_0, root37_1, root37_2, root37_3]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check37 : checkedBank 6 xs37 = true := by
  have hc : ((xs37.sublists.filter (rootAt 6)).all (fun l => viable37.contains l)) = true := by decide +kernel
  apply List.all_eq_true.mpr
  intro l hl
  have hm := List.contains_iff_mem.mp (List.all_eq_true.mp hc l hl)
  have no : viable37.all (fun l => !nopt 6 true l) = true := by
    simp only [viable37, List.all_cons, List.all_nil, no_root37_0, no_root37_1, no_root37_2, no_root37_3]
    rfl
  exact List.all_eq_true.mp no l hm
def xs38 : List Nat := [w34, w15, w16, w27, w17]
def root38_0 : List Nat := [w34, w15, w16, w27, w17]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma no_root38_0 : nopt 6 true root38_0 = false := by decide +kernel
def root38_1 : List Nat := [w34, w15, w16, w27]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma no_root38_1 : nopt 6 true root38_1 = false := by decide +kernel
def root38_2 : List Nat := [w34, w16, w27, w17]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma no_root38_2 : nopt 6 true root38_2 = false := by decide +kernel
def root38_3 : List Nat := [w15, w16, w27, w17]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma no_root38_3 : nopt 6 true root38_3 = false := by decide +kernel
def viable38 : List (List Nat) := [root38_0, root38_1, root38_2, root38_3]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check38 : checkedBank 6 xs38 = true := by
  have hc : ((xs38.sublists.filter (rootAt 6)).all (fun l => viable38.contains l)) = true := by decide +kernel
  apply List.all_eq_true.mpr
  intro l hl
  have hm := List.contains_iff_mem.mp (List.all_eq_true.mp hc l hl)
  have no : viable38.all (fun l => !nopt 6 true l) = true := by
    simp only [viable38, List.all_cons, List.all_nil, no_root38_0, no_root38_1, no_root38_2, no_root38_3]
    rfl
  exact List.all_eq_true.mp no l hm
def xs39 : List Nat := [w4, w74, w6, w7, w85]
def root39_0 : List Nat := [w4, w74, w6, w7, w85]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma no_root39_0 : nopt 6 true root39_0 = false := by decide +kernel
def root39_1 : List Nat := [w4, w74, w6, w7]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma no_root39_1 : nopt 6 true root39_1 = false := by decide +kernel
def root39_2 : List Nat := [w4, w6, w7, w85]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma no_root39_2 : nopt 6 true root39_2 = false := by decide +kernel
def root39_3 : List Nat := [w74, w6, w7, w85]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma no_root39_3 : nopt 6 true root39_3 = false := by decide +kernel
def viable39 : List (List Nat) := [root39_0, root39_1, root39_2, root39_3]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check39 : checkedBank 6 xs39 = true := by
  have hc : ((xs39.sublists.filter (rootAt 6)).all (fun l => viable39.contains l)) = true := by decide +kernel
  apply List.all_eq_true.mpr
  intro l hl
  have hm := List.contains_iff_mem.mp (List.all_eq_true.mp hc l hl)
  have no : viable39.all (fun l => !nopt 6 true l) = true := by
    simp only [viable39, List.all_cons, List.all_nil, no_root39_0, no_root39_1, no_root39_2, no_root39_3]
    rfl
  exact List.all_eq_true.mp no l hm
def xs40 : List Nat := [w75, w86, w87, w88, w89, w90, w91, w92]
def root40_0 : List Nat := [w75, w86, w87, w88, w89, w90, w91, w92]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma no_root40_0 : nopt 9 true root40_0 = false := by decide +kernel
def root40_1 : List Nat := [w75, w86, w87, w88, w89, w90, w92]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma no_root40_1 : nopt 9 true root40_1 = false := by decide +kernel
def root40_2 : List Nat := [w75, w86, w87, w88, w89, w91, w92]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma no_root40_2 : nopt 9 true root40_2 = false := by decide +kernel
def root40_3 : List Nat := [w75, w86, w87, w88, w90, w91, w92]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma no_root40_3 : nopt 9 true root40_3 = false := by decide +kernel
def root40_4 : List Nat := [w75, w86, w87, w89, w90, w91, w92]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma no_root40_4 : nopt 9 true root40_4 = false := by decide +kernel
def viable40 : List (List Nat) := [root40_0, root40_1, root40_2, root40_3, root40_4]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check40 : checkedBank 9 xs40 = true := by
  have hc : ((xs40.sublists.filter (rootAt 9)).all (fun l => viable40.contains l)) = true := by decide +kernel
  apply List.all_eq_true.mpr
  intro l hl
  have hm := List.contains_iff_mem.mp (List.all_eq_true.mp hc l hl)
  have no : viable40.all (fun l => !nopt 9 true l) = true := by
    simp only [viable40, List.all_cons, List.all_nil, no_root40_0, no_root40_1, no_root40_2, no_root40_3, no_root40_4]
    rfl
  exact List.all_eq_true.mp no l hm
def xs41 : List Nat := [w73, w24, w72, w25, w26]
def root41_0 : List Nat := [w73, w24, w72, w25, w26]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma no_root41_0 : nopt 6 true root41_0 = false := by decide +kernel
def root41_1 : List Nat := [w73, w24, w72, w25]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma no_root41_1 : nopt 6 true root41_1 = false := by decide +kernel
def root41_2 : List Nat := [w73, w24, w72, w26]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma no_root41_2 : nopt 6 true root41_2 = false := by decide +kernel
def root41_3 : List Nat := [w24, w72, w25, w26]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma no_root41_3 : nopt 6 true root41_3 = false := by decide +kernel
def viable41 : List (List Nat) := [root41_0, root41_1, root41_2, root41_3]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check41 : checkedBank 6 xs41 = true := by
  have hc : ((xs41.sublists.filter (rootAt 6)).all (fun l => viable41.contains l)) = true := by decide +kernel
  apply List.all_eq_true.mpr
  intro l hl
  have hm := List.contains_iff_mem.mp (List.all_eq_true.mp hc l hl)
  have no : viable41.all (fun l => !nopt 6 true l) = true := by
    simp only [viable41, List.all_cons, List.all_nil, no_root41_0, no_root41_1, no_root41_2, no_root41_3]
    rfl
  exact List.all_eq_true.mp no l hm
def xs42 : List Nat := [w35, w36, w37, w93, w38, w39, w40]
def root42_0 : List Nat := [w35, w36, w37, w93, w38, w39, w40]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma no_root42_0 : nopt 7 true root42_0 = false := by decide +kernel
def root42_1 : List Nat := [w35, w36, w37, w93, w38, w39]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma no_root42_1 : nopt 7 true root42_1 = false := by decide +kernel
def root42_2 : List Nat := [w35, w36, w37, w93, w38, w40]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma no_root42_2 : nopt 7 true root42_2 = false := by decide +kernel
def root42_3 : List Nat := [w35, w36, w37, w93, w38]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma no_root42_3 : nopt 7 true root42_3 = false := by decide +kernel
def root42_4 : List Nat := [w35, w36, w37, w93, w39, w40]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma no_root42_4 : nopt 7 true root42_4 = false := by decide +kernel
def root42_5 : List Nat := [w35, w36, w37, w93, w39]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma no_root42_5 : nopt 7 true root42_5 = false := by decide +kernel
def root42_6 : List Nat := [w35, w36, w37, w38, w39, w40]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma no_root42_6 : nopt 7 true root42_6 = false := by decide +kernel
def root42_7 : List Nat := [w35, w36, w37, w38, w40]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma no_root42_7 : nopt 7 true root42_7 = false := by decide +kernel
def root42_8 : List Nat := [w35, w36, w37, w39, w40]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma no_root42_8 : nopt 7 true root42_8 = false := by decide +kernel
def root42_9 : List Nat := [w35, w36, w93, w38, w39, w40]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma no_root42_9 : nopt 7 true root42_9 = false := by decide +kernel
def root42_10 : List Nat := [w35, w36, w93, w38, w40]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma no_root42_10 : nopt 7 true root42_10 = false := by decide +kernel
def root42_11 : List Nat := [w35, w36, w93, w39, w40]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma no_root42_11 : nopt 7 true root42_11 = false := by decide +kernel
def root42_12 : List Nat := [w35, w37, w93, w38, w39, w40]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma no_root42_12 : nopt 7 true root42_12 = false := by decide +kernel
def root42_13 : List Nat := [w35, w37, w93, w38, w39]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma no_root42_13 : nopt 7 true root42_13 = false := by decide +kernel
def root42_14 : List Nat := [w35, w37, w38, w39, w40]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma no_root42_14 : nopt 7 true root42_14 = false := by decide +kernel
def root42_15 : List Nat := [w35, w93, w38, w39, w40]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma no_root42_15 : nopt 7 true root42_15 = false := by decide +kernel
def root42_16 : List Nat := [w36, w37, w93, w38, w39, w40]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma no_root42_16 : nopt 7 true root42_16 = false := by decide +kernel
def root42_17 : List Nat := [w36, w37, w93, w38, w39]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma no_root42_17 : nopt 7 true root42_17 = false := by decide +kernel
def root42_18 : List Nat := [w36, w37, w38, w39, w40]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma no_root42_18 : nopt 7 true root42_18 = false := by decide +kernel
def root42_19 : List Nat := [w36, w93, w38, w39, w40]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma no_root42_19 : nopt 7 true root42_19 = false := by decide +kernel
def viable42 : List (List Nat) := [root42_0, root42_1, root42_2, root42_3, root42_4, root42_5, root42_6, root42_7, root42_8, root42_9, root42_10, root42_11, root42_12, root42_13, root42_14, root42_15, root42_16, root42_17, root42_18, root42_19]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check42 : checkedBank 7 xs42 = true := by
  have hc : ((xs42.sublists.filter (rootAt 7)).all (fun l => viable42.contains l)) = true := by decide +kernel
  apply List.all_eq_true.mpr
  intro l hl
  have hm := List.contains_iff_mem.mp (List.all_eq_true.mp hc l hl)
  have no : viable42.all (fun l => !nopt 7 true l) = true := by
    simp only [viable42, List.all_cons, List.all_nil, no_root42_0, no_root42_1, no_root42_2, no_root42_3, no_root42_4, no_root42_5, no_root42_6, no_root42_7, no_root42_8, no_root42_9, no_root42_10, no_root42_11, no_root42_12, no_root42_13, no_root42_14, no_root42_15, no_root42_16, no_root42_17, no_root42_18, no_root42_19]
    rfl
  exact List.all_eq_true.mp no l hm
def xs43 : List Nat := [w94, w95, w96, w97, w98, w99]
def root43_0 : List Nat := [w94, w95, w96, w97, w98, w99]
def children43_0 := kidsL true 8 root43_0
def block43_0_0 := ((children43_0).drop 0).take 4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma denied43_0_0 : block43_0_0.all (fun child => !nopt 8 child.1 child.2) = true := by decide +kernel
def block43_0_1 := ((children43_0).drop 4).take 4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma denied43_0_1 : block43_0_1.all (fun child => !nopt 8 child.1 child.2) = true := by decide +kernel
def block43_0_2 := ((children43_0).drop 8).take 4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma denied43_0_2 : block43_0_2.all (fun child => !nopt 8 child.1 child.2) = true := by decide +kernel
def block43_0_3 := ((children43_0).drop 12).take 4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma denied43_0_3 : block43_0_3.all (fun child => !nopt 8 child.1 child.2) = true := by decide +kernel
def block43_0_4 := ((children43_0).drop 16).take 4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma denied43_0_4 : block43_0_4.all (fun child => !nopt 8 child.1 child.2) = true := by decide +kernel
def block43_0_5 := ((children43_0).drop 20).take 4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma denied43_0_5 : block43_0_5.all (fun child => !nopt 8 child.1 child.2) = true := by decide +kernel
def block43_0_6 := ((children43_0).drop 24).take 4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma denied43_0_6 : block43_0_6.all (fun child => !nopt 8 child.1 child.2) = true := by decide +kernel
def block43_0_7 := ((children43_0).drop 28).take 4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma denied43_0_7 : block43_0_7.all (fun child => !nopt 8 child.1 child.2) = true := by decide +kernel
def block43_0_8 := ((children43_0).drop 32).take 4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma denied43_0_8 : block43_0_8.all (fun child => !nopt 8 child.1 child.2) = true := by decide +kernel
def block43_0_9 := ((children43_0).drop 36).take 4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma denied43_0_9 : block43_0_9.all (fun child => !nopt 8 child.1 child.2) = true := by decide +kernel
def block43_0_10 := ((children43_0).drop 40).take 4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma denied43_0_10 : block43_0_10.all (fun child => !nopt 8 child.1 child.2) = true := by decide +kernel
def block43_0_11 := ((children43_0).drop 44).take 4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma denied43_0_11 : block43_0_11.all (fun child => !nopt 8 child.1 child.2) = true := by decide +kernel
def block43_0_12 := ((children43_0).drop 48).take 1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma denied43_0_12 : block43_0_12.all (fun child => !nopt 8 child.1 child.2) = true := by decide +kernel
def parts43_0 : List (List (Bool × List Nat)) := [block43_0_0, block43_0_1, block43_0_2, block43_0_3, block43_0_4, block43_0_5, block43_0_6, block43_0_7, block43_0_8, block43_0_9, block43_0_10, block43_0_11, block43_0_12]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma no_root43_0 : nopt 9 true root43_0 = false := by
  apply ruleOutParts (k := 7) root43_0 parts43_0 (by decide +kernel) (by decide +kernel)
  simp only [parts43_0, List.all_cons, List.all_nil, denied43_0_0, denied43_0_1, denied43_0_2, denied43_0_3, denied43_0_4, denied43_0_5, denied43_0_6, denied43_0_7, denied43_0_8, denied43_0_9, denied43_0_10, denied43_0_11, denied43_0_12]
  rfl
def viable43 : List (List Nat) := [root43_0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check43 : checkedBank 9 xs43 = true := by
  have hc : ((xs43.sublists.filter (rootAt 9)).all (fun l => viable43.contains l)) = true := by decide +kernel
  apply List.all_eq_true.mpr
  intro l hl
  have hm := List.contains_iff_mem.mp (List.all_eq_true.mp hc l hl)
  have no : viable43.all (fun l => !nopt 9 true l) = true := by
    simp only [viable43, List.all_cons, List.all_nil, no_root43_0]
    rfl
  exact List.all_eq_true.mp no l hm
def xs44 : List Nat := [w35, w36, w37, w39, w40]
def root44_0 : List Nat := [w35, w36, w37, w39, w40]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma no_root44_0 : nopt 8 true root44_0 = false := by decide +kernel
def viable44 : List (List Nat) := [root44_0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check44 : checkedBank 8 xs44 = true := by
  have hc : ((xs44.sublists.filter (rootAt 8)).all (fun l => viable44.contains l)) = true := by decide +kernel
  apply List.all_eq_true.mpr
  intro l hl
  have hm := List.contains_iff_mem.mp (List.all_eq_true.mp hc l hl)
  have no : viable44.all (fun l => !nopt 8 true l) = true := by
    simp only [viable44, List.all_cons, List.all_nil, no_root44_0]
    rfl
  exact List.all_eq_true.mp no l hm
def xs45 : List Nat := [w36, w37, w38, w39, w40]
def root45_0 : List Nat := [w36, w37, w38, w39, w40]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma no_root45_0 : nopt 8 true root45_0 = false := by decide +kernel
def viable45 : List (List Nat) := [root45_0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check45 : checkedBank 8 xs45 = true := by
  have hc : ((xs45.sublists.filter (rootAt 8)).all (fun l => viable45.contains l)) = true := by decide +kernel
  apply List.all_eq_true.mpr
  intro l hl
  have hm := List.contains_iff_mem.mp (List.all_eq_true.mp hc l hl)
  have no : viable45.all (fun l => !nopt 8 true l) = true := by
    simp only [viable45, List.all_cons, List.all_nil, no_root45_0]
    rfl
  exact List.all_eq_true.mp no l hm
def root46_0 : List Nat := [w75, w76, w77, w100, w79, w80, w82, w92]
def children46_0 := kidsL true 9 root46_0
def block46_0_0 := ((children46_0).drop 0).take 4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma denied46_0_0 : block46_0_0.all (fun child => !nopt 9 child.1 child.2) = true := by decide +kernel
def block46_0_1 := ((children46_0).drop 4).take 4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma denied46_0_1 : block46_0_1.all (fun child => !nopt 9 child.1 child.2) = true := by decide +kernel
def block46_0_2 := ((children46_0).drop 8).take 4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma denied46_0_2 : block46_0_2.all (fun child => !nopt 9 child.1 child.2) = true := by decide +kernel
def block46_0_3 := ((children46_0).drop 12).take 4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma denied46_0_3 : block46_0_3.all (fun child => !nopt 9 child.1 child.2) = true := by decide +kernel
def block46_0_4 := ((children46_0).drop 16).take 4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma denied46_0_4 : block46_0_4.all (fun child => !nopt 9 child.1 child.2) = true := by decide +kernel
def block46_0_5 := ((children46_0).drop 20).take 4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma denied46_0_5 : block46_0_5.all (fun child => !nopt 9 child.1 child.2) = true := by decide +kernel
def block46_0_6 := ((children46_0).drop 24).take 4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma denied46_0_6 : block46_0_6.all (fun child => !nopt 9 child.1 child.2) = true := by decide +kernel
def block46_0_7 := ((children46_0).drop 28).take 4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma denied46_0_7 : block46_0_7.all (fun child => !nopt 9 child.1 child.2) = true := by decide +kernel
def block46_0_8 := ((children46_0).drop 32).take 4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma denied46_0_8 : block46_0_8.all (fun child => !nopt 9 child.1 child.2) = true := by decide +kernel
def block46_0_9 := ((children46_0).drop 36).take 4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma denied46_0_9 : block46_0_9.all (fun child => !nopt 9 child.1 child.2) = true := by decide +kernel
def block46_0_10 := ((children46_0).drop 40).take 4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma denied46_0_10 : block46_0_10.all (fun child => !nopt 9 child.1 child.2) = true := by decide +kernel
def block46_0_11 := ((children46_0).drop 44).take 4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma denied46_0_11 : block46_0_11.all (fun child => !nopt 9 child.1 child.2) = true := by decide +kernel
def block46_0_12 := ((children46_0).drop 48).take 4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma denied46_0_12 : block46_0_12.all (fun child => !nopt 9 child.1 child.2) = true := by decide +kernel
def block46_0_13 := ((children46_0).drop 52).take 4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma denied46_0_13 : block46_0_13.all (fun child => !nopt 9 child.1 child.2) = true := by decide +kernel
def block46_0_14 := ((children46_0).drop 56).take 4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma denied46_0_14 : block46_0_14.all (fun child => !nopt 9 child.1 child.2) = true := by decide +kernel
def block46_0_15 := ((children46_0).drop 60).take 4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma denied46_0_15 : block46_0_15.all (fun child => !nopt 9 child.1 child.2) = true := by decide +kernel
def block46_0_16 := ((children46_0).drop 64).take 4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma denied46_0_16 : block46_0_16.all (fun child => !nopt 9 child.1 child.2) = true := by decide +kernel
def block46_0_17 := ((children46_0).drop 68).take 4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma denied46_0_17 : block46_0_17.all (fun child => !nopt 9 child.1 child.2) = true := by decide +kernel
def block46_0_18 := ((children46_0).drop 72).take 4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma denied46_0_18 : block46_0_18.all (fun child => !nopt 9 child.1 child.2) = true := by decide +kernel
def block46_0_19 := ((children46_0).drop 76).take 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma denied46_0_19 : block46_0_19.all (fun child => !nopt 9 child.1 child.2) = true := by decide +kernel
def parts46_0 : List (List (Bool × List Nat)) := [block46_0_0, block46_0_1, block46_0_2, block46_0_3, block46_0_4, block46_0_5, block46_0_6, block46_0_7, block46_0_8, block46_0_9, block46_0_10, block46_0_11, block46_0_12, block46_0_13, block46_0_14, block46_0_15, block46_0_16, block46_0_17, block46_0_18, block46_0_19]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma no_root46_0 : nopt 10 true root46_0 = false := by
  apply ruleOutParts (k := 8) root46_0 parts46_0 (by decide +kernel) (by decide +kernel)
  simp only [parts46_0, List.all_cons, List.all_nil, denied46_0_0, denied46_0_1, denied46_0_2, denied46_0_3, denied46_0_4, denied46_0_5, denied46_0_6, denied46_0_7, denied46_0_8, denied46_0_9, denied46_0_10, denied46_0_11, denied46_0_12, denied46_0_13, denied46_0_14, denied46_0_15, denied46_0_16, denied46_0_17, denied46_0_18, denied46_0_19]
  rfl

def submask : Nat := 42540625959
def subtarget : Nat := 4833677350
def subroots : List Nat := [39, 159744, 10223616, 654311424, 41875931136, 1090785281, 4363141124, 34905128992]
def subpairs : List (Nat × Nat) := [(0, 12), (0, 18), (13, 19), (1, 25), (12, 24), (18, 24), (1, 31), (12, 30), (18, 30), (26, 32), (0, 1), (31, 32), (19, 23)]
def substock239 : List Nat := [39, 159744, 10223616, 654311424, 1090785281, 4363141124, 34905128992]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma subclose239 (k : Nat) (hk : k ≤ 10) (t : Nat) (ht1 : t ≤ 1)
    (h : Min Z0 submask subtarget k t substock239.toFinset) : False := by
  let rows : List Nat := rectRows [1, 5, 12, 18, 19, 29] [0, 13, 17, 23, 24, 25, 30, 31, 35]
  apply localExcludes (n := 38177484835) (cap := 9) (rows := rows) (xs := xs43) hk ht1
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) check43 h
def substock247 : List Nat := [39, 159744, 10223616, 41875931136, 1090785281, 4363141124, 34905128992]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma subclose247 (k : Nat) (hk : k ≤ 10) (t : Nat) (ht1 : t ≤ 1)
    (h : Min Z0 submask subtarget k t substock247.toFinset) : False := by
  let rows : List Nat := rectRows [1, 5, 12, 18, 19, 29] [0, 13, 17, 23, 24, 25]
  apply localExcludes (n := 596520995) (cap := 8) (rows := rows) (xs := xs44) hk ht1
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) check44 h
def substock251 : List Nat := [39, 159744, 654311424, 41875931136, 1090785281, 4363141124, 34905128992]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma subclose251 (k : Nat) (hk : k ≤ 10) (t : Nat) (ht1 : t ≤ 1)
    (h : Min Z0 submask subtarget k t substock251.toFinset) : False := by
  let rows : List Nat := rectRows [1, 5, 12, 18, 19, 29] [0, 13, 17, 23, 24, 25]
  apply localExcludes (n := 596520995) (cap := 8) (rows := rows) (xs := xs16) hk ht1
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) check16 h
def substock253 : List Nat := [39, 10223616, 654311424, 41875931136, 1090785281, 4363141124, 34905128992]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma subclose253 (k : Nat) (hk : k ≤ 10) (t : Nat) (ht1 : t ≤ 1)
    (h : Min Z0 submask subtarget k t substock253.toFinset) : False := by
  let rows : List Nat := rectRows [1, 5, 12, 18, 19, 29] [0, 13, 17, 23, 24, 25]
  apply localExcludes (n := 596520995) (cap := 8) (rows := rows) (xs := xs45) hk ht1
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) check45 h
def substock254 : List Nat := [159744, 10223616, 654311424, 41875931136, 1090785281, 4363141124, 34905128992]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma subclose254 (k : Nat) (hk : k ≤ 10) (t : Nat) (ht1 : t ≤ 1)
    (h : Min Z0 submask subtarget k t substock254.toFinset) : False := by
  let rows : List Nat := rectRows [1, 5, 12, 18, 19, 29] [0, 13, 17, 23, 24, 25]
  apply localExcludes (n := 596520995) (cap := 8) (rows := rows) (xs := xs19) hk ht1
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) check19 h
def substock255 : List Nat := [39, 159744, 10223616, 654311424, 41875931136, 1090785281, 4363141124, 34905128992]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma subclose255 (k : Nat) (hk : k ≤ 10) (t : Nat) (ht1 : t ≤ 1)
    (h : Min Z0 submask subtarget k t substock255.toFinset) : False := by
  let rows : List Nat := rectRows [1, 2, 5, 12, 18, 19, 20, 29, 32] [0, 13, 14, 17, 23, 24, 25, 26, 30, 31, 35]
  exact packedDirect rows root46_0 (maskCover36 rows (by decide +kernel) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) no_root46_0 hk ht1 h
def subtested : List (List Nat) := [substock239, substock247, substock251, substock253, substock254, substock255]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma subexclude (q u : Nat) (hq : q ≤ 10) (hu : u ≤ 1)
    (hs : Sol Z0 submask subtarget q u (C submask (subroots.toFinset : Set Nat))) : False := by
  apply rootCases submask subtarget subroots subpairs hq hu
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hs
  intro l hl k hk t ht1 hm
  have hc : (subroots.sublists.filter (fun l => subpairs.all (fun p => l.any (fun w => w.testBit p.1 != w.testBit p.2)))).all (fun l => subtested.contains l) = true := by decide +kernel
  have mem := List.contains_iff_mem.mp (List.all_eq_true.mp hc l hl)
  simp only [subtested, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl
  · exact subclose239 k hk t ht1 hm
  · exact subclose247 k hk t ht1 hm
  · exact subclose251 k hk t ht1 hm
  · exact subclose253 k hk t ht1 hm
  · exact subclose254 k hk t ht1 hm
  · exact subclose255 k hk t ht1 hm

def support2015 : List Nat := [63, 4032, 258048, 16515072, 1056964608, 1090785345, 2181570690, 4363141380, 8726282760, 17452565520]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma close2015 (k : Nat) (hk : k ≤ 12) (t : Nat) (ht1 : t ≤ 1)
    (h : Min Z0 full36 target36 k t support2015.toFinset) : False := by
  let rows : List Nat := rectRows [12, 29, 32] [14, 17, 24, 26, 30, 35]
  apply localExcludes (n := 40349356032) (cap := 6) (rows := rows) (xs := xs0) hk ht1
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) check0 h
def support2031 : List Nat := [63, 4032, 258048, 16515072, 67645734912, 1090785345, 2181570690, 4363141380, 8726282760, 17452565520]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma close2031 (k : Nat) (hk : k ≤ 12) (t : Nat) (ht1 : t ≤ 1)
    (h : Min Z0 full36 target36 k t support2031.toFinset) : False := by
  let rows : List Nat := rectRows [20, 22, 29, 32] [23, 26, 28, 34, 35]
  apply localExcludes (n := 56720621568) (cap := 6) (rows := rows) (xs := xs1) hk ht1
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) check1 h
def support2039 : List Nat := [63, 4032, 258048, 1056964608, 67645734912, 1090785345, 2181570690, 4363141380, 8726282760, 17452565520]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma close2039 (k : Nat) (hk : k ≤ 12) (t : Nat) (ht1 : t ≤ 1)
    (h : Min Z0 full36 target36 k t support2039.toFinset) : False := by
  let rows : List Nat := rectRows [12, 18, 22, 29] [16, 17, 23, 24, 28]
  apply localExcludes (n := 835129344) (cap := 6) (rows := rows) (xs := xs2) hk ht1
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) check2 h
def support2043 : List Nat := [63, 4032, 16515072, 1056964608, 67645734912, 1090785345, 2181570690, 4363141380, 8726282760, 17452565520]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma close2043 (k : Nat) (hk : k ≤ 12) (t : Nat) (ht1 : t ≤ 1)
    (h : Min Z0 full36 target36 k t support2043.toFinset) : False := by
  let rows : List Nat := rectRows [12, 29, 32] [14, 17, 24, 26, 30, 35]
  apply localExcludes (n := 40349356032) (cap := 6) (rows := rows) (xs := xs3) hk ht1
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) check3 h
def support2045 : List Nat := [63, 258048, 16515072, 1056964608, 67645734912, 1090785345, 2181570690, 4363141380, 8726282760, 17452565520]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma close2045 (k : Nat) (hk : k ≤ 12) (t : Nat) (ht1 : t ≤ 1)
    (h : Min Z0 full36 target36 k t support2045.toFinset) : False := by
  let rows : List Nat := rectRows [7, 12, 29] [6, 11, 13, 17, 24, 25]
  apply localExcludes (n := 587348160) (cap := 6) (rows := rows) (xs := xs4) hk ht1
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) check4 h
def support2046 : List Nat := [4032, 258048, 16515072, 1056964608, 67645734912, 1090785345, 2181570690, 4363141380, 8726282760, 17452565520]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma close2046 (k : Nat) (hk : k ≤ 12) (t : Nat) (ht1 : t ≤ 1)
    (h : Min Z0 full36 target36 k t support2046.toFinset) : False := by
  let rows : List Nat := rectRows [2, 5, 18, 20, 29] [0, 23, 24, 26]
  apply localExcludes (n := 630456357) (cap := 6) (rows := rows) (xs := xs5) hk ht1
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) check5 h
def support2047 : List Nat := [63, 4032, 258048, 16515072, 1056964608, 67645734912, 1090785345, 2181570690, 4363141380, 8726282760, 17452565520]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma close2047 (k : Nat) (hk : k ≤ 12) (t : Nat) (ht1 : t ≤ 1)
    (h : Min Z0 full36 target36 k t support2047.toFinset) : False := by
  let rows : List Nat := rectRows [8, 9, 29, 32] [11, 26, 27, 33, 35]
  apply localExcludes (n := 47982840576) (cap := 6) (rows := rows) (xs := xs6) hk ht1
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) check6 h
def support3039 : List Nat := [63, 4032, 258048, 16515072, 1056964608, 1090785345, 2181570690, 4363141380, 8726282760, 34905131040]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma close3039 (k : Nat) (hk : k ≤ 12) (t : Nat) (ht1 : t ≤ 1)
    (h : Min Z0 full36 target36 k t support3039.toFinset) : False := by
  let rows : List Nat := rectRows [4, 5, 12, 18, 22] [0, 16, 17, 23, 30, 34, 35]
  apply localExcludes (n := 52626395185) (cap := 7) (rows := rows) (xs := xs7) hk ht1
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) check7 h
def support3055 : List Nat := [63, 4032, 258048, 16515072, 67645734912, 1090785345, 2181570690, 4363141380, 8726282760, 34905131040]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma close3055 (k : Nat) (hk : k ≤ 12) (t : Nat) (ht1 : t ≤ 1)
    (h : Min Z0 full36 target36 k t support3055.toFinset) : False := by
  let rows : List Nat := rectRows [20, 22, 29, 32] [23, 26, 28, 34, 35]
  apply localExcludes (n := 56720621568) (cap := 6) (rows := rows) (xs := xs8) hk ht1
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) check8 h
def support3063 : List Nat := [63, 4032, 258048, 1056964608, 67645734912, 1090785345, 2181570690, 4363141380, 8726282760, 34905131040]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma close3063 (k : Nat) (hk : k ≤ 12) (t : Nat) (ht1 : t ≤ 1)
    (h : Min Z0 full36 target36 k t support3063.toFinset) : False := by
  let rows : List Nat := rectRows [4, 5, 12, 18, 22] [0, 16, 17, 23]
  apply localExcludes (n := 13045809) (cap := 6) (rows := rows) (xs := xs9) hk ht1
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) check9 h
def support3067 : List Nat := [63, 4032, 16515072, 1056964608, 67645734912, 1090785345, 2181570690, 4363141380, 8726282760, 34905131040]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma close3067 (k : Nat) (hk : k ≤ 12) (t : Nat) (ht1 : t ≤ 1)
    (h : Min Z0 full36 target36 k t support3067.toFinset) : False := by
  let rows : List Nat := rectRows [2, 4, 8, 12] [0, 6, 10, 14, 16]
  apply localExcludes (n := 87381) (cap := 6) (rows := rows) (xs := xs10) hk ht1
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) check10 h
def support3069 : List Nat := [63, 258048, 16515072, 1056964608, 67645734912, 1090785345, 2181570690, 4363141380, 8726282760, 34905131040]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma close3069 (k : Nat) (hk : k ≤ 12) (t : Nat) (ht1 : t ≤ 1)
    (h : Min Z0 full36 target36 k t support3069.toFinset) : False := by
  let rows : List Nat := rectRows [4, 5, 18, 22, 29] [0, 6, 10, 11, 23, 24, 28]
  apply localExcludes (n := 834931825) (cap := 7) (rows := rows) (xs := xs11) hk ht1
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) check11 h
def support3070 : List Nat := [4032, 258048, 16515072, 1056964608, 67645734912, 1090785345, 2181570690, 4363141380, 8726282760, 34905131040]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma close3070 (k : Nat) (hk : k ≤ 12) (t : Nat) (ht1 : t ≤ 1)
    (h : Min Z0 full36 target36 k t support3070.toFinset) : False := by
  let rows : List Nat := rectRows [4, 5, 18, 22, 29] [0, 23, 24, 28]
  apply localExcludes (n := 834928689) (cap := 6) (rows := rows) (xs := xs12) hk ht1
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) check12 h
def support3071 : List Nat := [63, 4032, 258048, 16515072, 1056964608, 67645734912, 1090785345, 2181570690, 4363141380, 8726282760, 34905131040]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma close3071 (k : Nat) (hk : k ≤ 12) (t : Nat) (ht1 : t ≤ 1)
    (h : Min Z0 full36 target36 k t support3071.toFinset) : False := by
  let rows : List Nat := rectRows [4, 5, 12, 18, 22, 29] [0, 16, 17, 23, 24, 28]
  apply localExcludes (n := 835129393) (cap := 7) (rows := rows) (xs := xs13) hk ht1
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) check13 h
def support3423 : List Nat := [63, 4032, 258048, 16515072, 1056964608, 1090785345, 4363141380, 17452565520, 34905131040]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma close3423 (k : Nat) (hk : k ≤ 12) (t : Nat) (ht1 : t ≤ 1)
    (h : Min Z0 full36 target36 k t support3423.toFinset) : False := by
  let rows : List Nat := rectRows [3, 4, 5, 9, 18, 21, 22] [0, 6, 10, 11, 23, 30, 33, 34, 35]
  apply localExcludes (n := 61218229881) (cap := 9) (rows := rows) (xs := xs14) hk ht1
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) check14 h
def support3439 : List Nat := [63, 4032, 258048, 16515072, 67645734912, 1090785345, 4363141380, 17452565520, 34905131040]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma close3439 (k : Nat) (hk : k ≤ 12) (t : Nat) (ht1 : t ≤ 1)
    (h : Min Z0 full36 target36 k t support3439.toFinset) : False := by
  let rows : List Nat := rectRows [9, 12, 29] [6, 11, 15, 17, 24, 27]
  apply localExcludes (n := 688036416) (cap := 7) (rows := rows) (xs := xs15) hk ht1
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) check15 h
def support3447 : List Nat := [63, 4032, 258048, 1056964608, 67645734912, 1090785345, 4363141380, 17452565520, 34905131040]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma close3447 (k : Nat) (hk : k ≤ 12) (t : Nat) (ht1 : t ≤ 1)
    (h : Min Z0 full36 target36 k t support3447.toFinset) : False := by
  let rows : List Nat := rectRows [1, 5, 12, 18, 19, 29] [0, 13, 17, 23, 24, 25]
  apply localExcludes (n := 596520995) (cap := 8) (rows := rows) (xs := xs16) hk ht1
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) check16 h
def support3451 : List Nat := [63, 4032, 16515072, 1056964608, 67645734912, 1090785345, 4363141380, 17452565520, 34905131040]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma close3451 (k : Nat) (hk : k ≤ 12) (t : Nat) (ht1 : t ≤ 1)
    (h : Min Z0 full36 target36 k t support3451.toFinset) : False := by
  let rows : List Nat := rectRows [7, 12, 29] [6, 11, 13, 17, 24, 25]
  apply localExcludes (n := 587348160) (cap := 7) (rows := rows) (xs := xs17) hk ht1
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) check17 h
def support3453 : List Nat := [63, 258048, 16515072, 1056964608, 67645734912, 1090785345, 4363141380, 17452565520, 34905131040]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma close3453 (k : Nat) (hk : k ≤ 12) (t : Nat) (ht1 : t ≤ 1)
    (h : Min Z0 full36 target36 k t support3453.toFinset) : False := by
  let rows : List Nat := rectRows [1, 4, 5, 7, 18, 19, 22, 29] [0, 6, 10, 11, 23, 24, 25, 28]
  apply localExcludes (n := 869010675) (cap := 9) (rows := rows) (xs := xs18) hk ht1
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) check18 h
def support3454 : List Nat := [4032, 258048, 16515072, 1056964608, 67645734912, 1090785345, 4363141380, 17452565520, 34905131040]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma close3454 (k : Nat) (hk : k ≤ 12) (t : Nat) (ht1 : t ≤ 1)
    (h : Min Z0 full36 target36 k t support3454.toFinset) : False := by
  let rows : List Nat := rectRows [3, 5, 12, 18, 21, 29] [0, 15, 17, 23, 24, 27]
  apply localExcludes (n := 698781737) (cap := 8) (rows := rows) (xs := xs19) hk ht1
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) check19 h
def support3551 : List Nat := [63, 4032, 258048, 16515072, 1056964608, 1090785345, 2181570690, 4363141380, 17452565520, 34905131040]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma close3551 (k : Nat) (hk : k ≤ 12) (t : Nat) (ht1 : t ≤ 1)
    (h : Min Z0 full36 target36 k t support3551.toFinset) : False := by
  let rows : List Nat := rectRows [3, 5, 18, 21, 29] [0, 23, 24, 27, 30, 33, 35]
  apply localExcludes (n := 44722028585) (cap := 7) (rows := rows) (xs := xs20) hk ht1
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) check20 h
def support3567 : List Nat := [63, 4032, 258048, 16515072, 67645734912, 1090785345, 2181570690, 4363141380, 17452565520, 34905131040]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma close3567 (k : Nat) (hk : k ≤ 12) (t : Nat) (ht1 : t ≤ 1)
    (h : Min Z0 full36 target36 k t support3567.toFinset) : False := by
  let rows : List Nat := rectRows [9, 12, 29] [6, 11, 15, 17, 24, 27]
  apply localExcludes (n := 688036416) (cap := 6) (rows := rows) (xs := xs21) hk ht1
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) check21 h
def support3575 : List Nat := [63, 4032, 258048, 1056964608, 67645734912, 1090785345, 2181570690, 4363141380, 17452565520, 34905131040]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma close3575 (k : Nat) (hk : k ≤ 12) (t : Nat) (ht1 : t ≤ 1)
    (h : Min Z0 full36 target36 k t support3575.toFinset) : False := by
  let rows : List Nat := rectRows [3, 5, 12, 18, 21] [0, 15, 17, 23]
  apply localExcludes (n := 10915881) (cap := 6) (rows := rows) (xs := xs9) hk ht1
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) check9 h
def support3579 : List Nat := [63, 4032, 16515072, 1056964608, 67645734912, 1090785345, 2181570690, 4363141380, 17452565520, 34905131040]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma close3579 (k : Nat) (hk : k ≤ 12) (t : Nat) (ht1 : t ≤ 1)
    (h : Min Z0 full36 target36 k t support3579.toFinset) : False := by
  let rows : List Nat := rectRows [9, 12, 29] [6, 11, 15, 17, 24, 27]
  apply localExcludes (n := 688036416) (cap := 6) (rows := rows) (xs := xs22) hk ht1
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) check22 h
def support3581 : List Nat := [63, 258048, 16515072, 1056964608, 67645734912, 1090785345, 2181570690, 4363141380, 17452565520, 34905131040]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma close3581 (k : Nat) (hk : k ≤ 12) (t : Nat) (ht1 : t ≤ 1)
    (h : Min Z0 full36 target36 k t support3581.toFinset) : False := by
  let rows : List Nat := rectRows [9, 12, 18, 21, 22] [6, 10, 11, 15, 16, 17, 23]
  apply localExcludes (n := 15179328) (cap := 7) (rows := rows) (xs := xs23) hk ht1
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) check23 h
def support3582 : List Nat := [4032, 258048, 16515072, 1056964608, 67645734912, 1090785345, 2181570690, 4363141380, 17452565520, 34905131040]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma close3582 (k : Nat) (hk : k ≤ 12) (t : Nat) (ht1 : t ≤ 1)
    (h : Min Z0 full36 target36 k t support3582.toFinset) : False := by
  let rows : List Nat := rectRows [3, 5, 18, 21, 29] [0, 23, 24, 27]
  apply localExcludes (n := 698613801) (cap := 6) (rows := rows) (xs := xs12) hk ht1
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) check12 h
def support3583 : List Nat := [63, 4032, 258048, 16515072, 1056964608, 67645734912, 1090785345, 2181570690, 4363141380, 17452565520, 34905131040]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma close3583 (k : Nat) (hk : k ≤ 12) (t : Nat) (ht1 : t ≤ 1)
    (h : Min Z0 full36 target36 k t support3583.toFinset) : False := by
  let rows : List Nat := rectRows [3, 5, 12, 18, 21, 29] [0, 15, 17, 23, 24, 27]
  apply localExcludes (n := 698781737) (cap := 7) (rows := rows) (xs := xs13) hk ht1
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) check13 h
def support3807 : List Nat := [63, 4032, 258048, 16515072, 1056964608, 1090785345, 2181570690, 8726282760, 17452565520, 34905131040]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma close3807 (k : Nat) (hk : k ≤ 12) (t : Nat) (ht1 : t ≤ 1)
    (h : Min Z0 full36 target36 k t support3807.toFinset) : False := by
  let rows : List Nat := rectRows [1, 2, 5, 29, 32] [0, 24, 25, 26, 30, 31, 35]
  apply localExcludes (n := 42530242599) (cap := 7) (rows := rows) (xs := xs24) hk ht1
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) check24 h
def support3823 : List Nat := [63, 4032, 258048, 16515072, 67645734912, 1090785345, 2181570690, 8726282760, 17452565520, 34905131040]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma close3823 (k : Nat) (hk : k ≤ 12) (t : Nat) (ht1 : t ≤ 1)
    (h : Min Z0 full36 target36 k t support3823.toFinset) : False := by
  let rows : List Nat := rectRows [12, 29, 32] [14, 17, 24, 26, 30, 35]
  apply localExcludes (n := 40349356032) (cap := 6) (rows := rows) (xs := xs25) hk ht1
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) check25 h
def support3831 : List Nat := [63, 4032, 258048, 1056964608, 67645734912, 1090785345, 2181570690, 8726282760, 17452565520, 34905131040]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma close3831 (k : Nat) (hk : k ≤ 12) (t : Nat) (ht1 : t ≤ 1)
    (h : Min Z0 full36 target36 k t support3831.toFinset) : False := by
  let rows : List Nat := rectRows [2, 5, 12, 18, 20] [0, 14, 17, 23]
  apply localExcludes (n := 9850917) (cap := 6) (rows := rows) (xs := xs9) hk ht1
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) check9 h
def support3835 : List Nat := [63, 4032, 16515072, 1056964608, 67645734912, 1090785345, 2181570690, 8726282760, 17452565520, 34905131040]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma close3835 (k : Nat) (hk : k ≤ 12) (t : Nat) (ht1 : t ≤ 1)
    (h : Min Z0 full36 target36 k t support3835.toFinset) : False := by
  let rows : List Nat := rectRows [12, 29, 32] [14, 17, 24, 26, 30, 35]
  apply localExcludes (n := 40349356032) (cap := 6) (rows := rows) (xs := xs26) hk ht1
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) check26 h
def support3837 : List Nat := [63, 258048, 16515072, 1056964608, 67645734912, 1090785345, 2181570690, 8726282760, 17452565520, 34905131040]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma close3837 (k : Nat) (hk : k ≤ 12) (t : Nat) (ht1 : t ≤ 1)
    (h : Min Z0 full36 target36 k t support3837.toFinset) : False := by
  let rows : List Nat := rectRows [2, 4, 5, 8, 29] [0, 6, 10, 11, 24, 26, 28]
  apply localExcludes (n := 889195893) (cap := 7) (rows := rows) (xs := xs27) hk ht1
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) check27 h
def support3838 : List Nat := [4032, 258048, 16515072, 1056964608, 67645734912, 1090785345, 2181570690, 8726282760, 17452565520, 34905131040]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma close3838 (k : Nat) (hk : k ≤ 12) (t : Nat) (ht1 : t ≤ 1)
    (h : Min Z0 full36 target36 k t support3838.toFinset) : False := by
  let rows : List Nat := rectRows [2, 5, 12, 18, 20] [0, 14, 17, 23]
  apply localExcludes (n := 9850917) (cap := 6) (rows := rows) (xs := xs28) hk ht1
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) check28 h
def support3839 : List Nat := [63, 4032, 258048, 16515072, 1056964608, 67645734912, 1090785345, 2181570690, 8726282760, 17452565520, 34905131040]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma close3839 (k : Nat) (hk : k ≤ 12) (t : Nat) (ht1 : t ≤ 1)
    (h : Min Z0 full36 target36 k t support3839.toFinset) : False := by
  let rows : List Nat := rectRows [2, 5, 12, 18, 20, 29] [0, 14, 17, 23, 24, 26]
  apply localExcludes (n := 630607909) (cap := 7) (rows := rows) (xs := xs13) hk ht1
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) check13 h
def support3935 : List Nat := [63, 4032, 258048, 16515072, 1056964608, 1090785345, 4363141380, 8726282760, 17452565520, 34905131040]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma close3935 (k : Nat) (hk : k ≤ 12) (t : Nat) (ht1 : t ≤ 1)
    (h : Min Z0 full36 target36 k t support3935.toFinset) : False := by
  let rows : List Nat := rectRows [1, 5, 18, 19, 29] [0, 23, 24, 25, 30, 31, 35]
  apply localExcludes (n := 38177341475) (cap := 7) (rows := rows) (xs := xs20) hk ht1
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) check20 h
def support3951 : List Nat := [63, 4032, 258048, 16515072, 67645734912, 1090785345, 4363141380, 8726282760, 17452565520, 34905131040]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma close3951 (k : Nat) (hk : k ≤ 12) (t : Nat) (ht1 : t ≤ 1)
    (h : Min Z0 full36 target36 k t support3951.toFinset) : False := by
  let rows : List Nat := rectRows [7, 12, 29] [6, 11, 13, 17, 24, 25]
  apply localExcludes (n := 587348160) (cap := 6) (rows := rows) (xs := xs21) hk ht1
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) check21 h
def support3959 : List Nat := [63, 4032, 258048, 1056964608, 67645734912, 1090785345, 4363141380, 8726282760, 17452565520, 34905131040]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma close3959 (k : Nat) (hk : k ≤ 12) (t : Nat) (ht1 : t ≤ 1)
    (h : Min Z0 full36 target36 k t support3959.toFinset) : False := by
  let rows : List Nat := rectRows [1, 5, 12, 18, 19] [0, 13, 17, 23]
  apply localExcludes (n := 9318435) (cap := 6) (rows := rows) (xs := xs9) hk ht1
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) check9 h
def support3963 : List Nat := [63, 4032, 16515072, 1056964608, 67645734912, 1090785345, 4363141380, 8726282760, 17452565520, 34905131040]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma close3963 (k : Nat) (hk : k ≤ 12) (t : Nat) (ht1 : t ≤ 1)
    (h : Min Z0 full36 target36 k t support3963.toFinset) : False := by
  let rows : List Nat := rectRows [7, 12, 29] [6, 11, 13, 17, 24, 25]
  apply localExcludes (n := 587348160) (cap := 6) (rows := rows) (xs := xs22) hk ht1
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) check22 h
def support3965 : List Nat := [63, 258048, 16515072, 1056964608, 67645734912, 1090785345, 4363141380, 8726282760, 17452565520, 34905131040]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma close3965 (k : Nat) (hk : k ≤ 12) (t : Nat) (ht1 : t ≤ 1)
    (h : Min Z0 full36 target36 k t support3965.toFinset) : False := by
  let rows : List Nat := rectRows [7, 12, 18, 19, 22] [6, 10, 11, 13, 16, 17, 23]
  apply localExcludes (n := 13581504) (cap := 7) (rows := rows) (xs := xs23) hk ht1
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) check23 h
def support3966 : List Nat := [4032, 258048, 16515072, 1056964608, 67645734912, 1090785345, 4363141380, 8726282760, 17452565520, 34905131040]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma close3966 (k : Nat) (hk : k ≤ 12) (t : Nat) (ht1 : t ≤ 1)
    (h : Min Z0 full36 target36 k t support3966.toFinset) : False := by
  let rows : List Nat := rectRows [1, 5, 12, 18, 19] [0, 13, 17, 23]
  apply localExcludes (n := 9318435) (cap := 6) (rows := rows) (xs := xs28) hk ht1
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) check28 h
def support3967 : List Nat := [63, 4032, 258048, 16515072, 1056964608, 67645734912, 1090785345, 4363141380, 8726282760, 17452565520, 34905131040]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma close3967 (k : Nat) (hk : k ≤ 12) (t : Nat) (ht1 : t ≤ 1)
    (h : Min Z0 full36 target36 k t support3967.toFinset) : False := by
  let rows : List Nat := rectRows [1, 5, 12, 18, 19, 29] [0, 13, 17, 23, 24, 25]
  apply localExcludes (n := 596520995) (cap := 7) (rows := rows) (xs := xs13) hk ht1
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) check13 h
def support3999 : List Nat := [63, 4032, 258048, 16515072, 1056964608, 2181570690, 4363141380, 8726282760, 17452565520, 34905131040]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma close3999 (k : Nat) (hk : k ≤ 12) (t : Nat) (ht1 : t ≤ 1)
    (h : Min Z0 full36 target36 k t support3999.toFinset) : False := by
  let rows : List Nat := rectRows [12, 29, 32] [14, 17, 24, 26, 30, 35]
  apply localExcludes (n := 40349356032) (cap := 6) (rows := rows) (xs := xs29) hk ht1
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) check29 h
def support4015 : List Nat := [63, 4032, 258048, 16515072, 67645734912, 2181570690, 4363141380, 8726282760, 17452565520, 34905131040]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma close4015 (k : Nat) (hk : k ≤ 12) (t : Nat) (ht1 : t ≤ 1)
    (h : Min Z0 full36 target36 k t support4015.toFinset) : False := by
  let rows : List Nat := rectRows [12, 29, 32] [14, 17, 24, 26, 30, 35]
  apply localExcludes (n := 40349356032) (cap := 6) (rows := rows) (xs := xs30) hk ht1
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) check30 h
def support4023 : List Nat := [63, 4032, 258048, 1056964608, 67645734912, 2181570690, 4363141380, 8726282760, 17452565520, 34905131040]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma close4023 (k : Nat) (hk : k ≤ 12) (t : Nat) (ht1 : t ≤ 1)
    (h : Min Z0 full36 target36 k t support4023.toFinset) : False := by
  let rows : List Nat := rectRows [3, 5, 12, 18, 21] [0, 15, 17, 23]
  apply localExcludes (n := 10915881) (cap := 6) (rows := rows) (xs := xs31) hk ht1
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) check31 h
def support4027 : List Nat := [63, 4032, 16515072, 1056964608, 67645734912, 2181570690, 4363141380, 8726282760, 17452565520, 34905131040]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma close4027 (k : Nat) (hk : k ≤ 12) (t : Nat) (ht1 : t ≤ 1)
    (h : Min Z0 full36 target36 k t support4027.toFinset) : False := by
  let rows : List Nat := rectRows [2, 4, 12, 32] [0, 14, 16, 30, 34]
  apply localExcludes (n := 22548664341) (cap := 6) (rows := rows) (xs := xs32) hk ht1
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) check32 h
def support4029 : List Nat := [63, 258048, 16515072, 1056964608, 67645734912, 2181570690, 4363141380, 8726282760, 17452565520, 34905131040]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma close4029 (k : Nat) (hk : k ≤ 12) (t : Nat) (ht1 : t ≤ 1)
    (h : Min Z0 full36 target36 k t support4029.toFinset) : False := by
  let rows : List Nat := rectRows [7, 12, 29] [6, 11, 13, 17, 24, 25]
  apply localExcludes (n := 587348160) (cap := 6) (rows := rows) (xs := xs33) hk ht1
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) check33 h
def support4030 : List Nat := [4032, 258048, 16515072, 1056964608, 67645734912, 2181570690, 4363141380, 8726282760, 17452565520, 34905131040]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma close4030 (k : Nat) (hk : k ≤ 12) (t : Nat) (ht1 : t ≤ 1)
    (h : Min Z0 full36 target36 k t support4030.toFinset) : False := by
  let rows : List Nat := rectRows [2, 5, 12, 32] [0, 14, 17, 30, 35]
  apply localExcludes (n := 39728599077) (cap := 6) (rows := rows) (xs := xs34) hk ht1
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) check34 h
def support4031 : List Nat := [63, 4032, 258048, 16515072, 1056964608, 67645734912, 2181570690, 4363141380, 8726282760, 17452565520, 34905131040]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma close4031 (k : Nat) (hk : k ≤ 12) (t : Nat) (ht1 : t ≤ 1)
    (h : Min Z0 full36 target36 k t support4031.toFinset) : False := by
  let rows : List Nat := rectRows [2, 5, 12, 18, 20] [0, 14, 17, 23]
  apply localExcludes (n := 9850917) (cap := 6) (rows := rows) (xs := xs35) hk ht1
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) check35 h
def support4063 : List Nat := [63, 4032, 258048, 16515072, 1056964608, 1090785345, 2181570690, 4363141380, 8726282760, 17452565520, 34905131040]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma close4063 (k : Nat) (hk : k ≤ 12) (t : Nat) (ht1 : t ≤ 1)
    (h : Min Z0 full36 target36 k t support4063.toFinset) : False := by
  let rows : List Nat := rectRows [2, 3, 5, 12, 18, 20, 21, 29, 32] [0, 14, 15, 17, 23, 24, 26, 27, 30, 33, 35]
  apply localExcludes (n := 49085337645) (cap := 9) (rows := rows) (xs := xs36) hk ht1
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) check36 h
def support4079 : List Nat := [63, 4032, 258048, 16515072, 67645734912, 1090785345, 2181570690, 4363141380, 8726282760, 17452565520, 34905131040]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma close4079 (k : Nat) (hk : k ≤ 12) (t : Nat) (ht1 : t ≤ 1)
    (h : Min Z0 full36 target36 k t support4079.toFinset) : False := by
  let rows : List Nat := rectRows [12, 18, 20, 29] [14, 17, 23, 24, 26]
  apply localExcludes (n := 630607872) (cap := 6) (rows := rows) (xs := xs37) hk ht1
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) check37 h
def support4087 : List Nat := [63, 4032, 258048, 1056964608, 67645734912, 1090785345, 2181570690, 4363141380, 8726282760, 17452565520, 34905131040]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma close4087 (k : Nat) (hk : k ≤ 12) (t : Nat) (ht1 : t ≤ 1)
    (h : Min Z0 full36 target36 k t support4087.toFinset) : False := by
  let rows : List Nat := rectRows [1, 5, 18, 19, 29] [0, 23, 24, 25]
  apply localExcludes (n := 596377635) (cap := 6) (rows := rows) (xs := xs38) hk ht1
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) check38 h
def support4091 : List Nat := [63, 4032, 16515072, 1056964608, 67645734912, 1090785345, 2181570690, 4363141380, 8726282760, 17452565520, 34905131040]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma close4091 (k : Nat) (hk : k ≤ 12) (t : Nat) (ht1 : t ≤ 1)
    (h : Min Z0 full36 target36 k t support4091.toFinset) : False := by
  let rows : List Nat := rectRows [2, 4, 12, 32] [0, 14, 16, 30, 34]
  apply localExcludes (n := 22548664341) (cap := 6) (rows := rows) (xs := xs39) hk ht1
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) check39 h
def support4093 : List Nat := [63, 258048, 16515072, 1056964608, 67645734912, 1090785345, 2181570690, 4363141380, 8726282760, 17452565520, 34905131040]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma close4093 (k : Nat) (hk : k ≤ 12) (t : Nat) (ht1 : t ≤ 1)
    (h : Min Z0 full36 target36 k t support4093.toFinset) : False := by
  let rows : List Nat := rectRows [3, 4, 5, 9, 12, 18, 21, 22, 29] [0, 6, 10, 11, 15, 16, 17, 23, 24, 27, 28]
  apply localExcludes (n := 971480697) (cap := 9) (rows := rows) (xs := xs40) hk ht1
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) check40 h
def support4094 : List Nat := [4032, 258048, 16515072, 1056964608, 67645734912, 1090785345, 2181570690, 4363141380, 8726282760, 17452565520, 34905131040]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma close4094 (k : Nat) (hk : k ≤ 12) (t : Nat) (ht1 : t ≤ 1)
    (h : Min Z0 full36 target36 k t support4094.toFinset) : False := by
  let rows : List Nat := rectRows [1, 5, 12, 18, 19] [0, 13, 17, 23]
  apply localExcludes (n := 9318435) (cap := 6) (rows := rows) (xs := xs41) hk ht1
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) check41 h
def support4095 : List Nat := [63, 4032, 258048, 16515072, 1056964608, 67645734912, 1090785345, 2181570690, 4363141380, 8726282760, 17452565520, 34905131040]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma close4095 (k : Nat) (hk : k ≤ 12) (t : Nat) (ht1 : t ≤ 1)
    (h : Min Z0 full36 target36 k t support4095.toFinset) : False := by
  let rows : List Nat := rectRows [3, 5, 12, 18, 21, 29] [0, 15, 17, 23, 24, 27]
  apply localExcludes (n := 698781737) (cap := 7) (rows := rows) (xs := xs42) hk ht1
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) check42 h
def support3455 : List Nat := [63, 4032, 258048, 16515072, 1056964608, 67645734912, 1090785345, 4363141380, 17452565520, 34905131040]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma close3455 (k : Nat) (hk : k ≤ 12) (t : Nat) (ht1 : t ≤ 1)
    (h : Min Z0 full36 target36 k t support3455.toFinset) : False := by
  obtain ⟨q, u, hq, hu, hs⟩ := h.const (n := submask) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hc : (support3455.toFinset.filter (Cst submask)).card = 2 := by decide +kernel
  apply subexclude q u (by omega) (by omega)
  apply hs.mono le_rfl le_rfl
  rintro x (⟨a,ha,rfl⟩ | hcon)
  · have maps : ∀ a ∈ support3455.toFinset, a &&& submask = 0 ∨ a &&& submask ∈ subroots := by decide +kernel
    rcases maps a ha with eq | hm
    · exact Or.inr (Or.inl eq)
    · exact Or.inl (List.mem_toFinset.mpr hm)
  · exact Or.inr hcon
def vp36 : List (Nat × Nat) := [(4, 10), (0, 12), (6, 12), (0, 18), (6, 18), (13, 19), (1, 25), (7, 25), (12, 24), (18, 24), (1, 31), (7, 31), (12, 30), (18, 30), (26, 32), (0, 1), (0, 2), (31, 32), (0, 3), (32, 33), (0, 4), (7, 10), (8, 10), (9, 10), (0, 5), (7, 11), (8, 11), (9, 11), (22, 23)]
def tested : List (List Nat) := [support2015, support2031, support2039, support2043, support2045, support2046, support2047, support3039, support3055, support3063, support3067, support3069, support3070, support3071, support3423, support3439, support3447, support3451, support3453, support3454, support3551, support3567, support3575, support3579, support3581, support3582, support3583, support3807, support3823, support3831, support3835, support3837, support3838, support3839, support3935, support3951, support3959, support3963, support3965, support3966, support3967, support3999, support4015, support4023, support4027, support4029, support4030, support4031, support4063, support4079, support4087, support4091, support4093, support4094, support4095, support3455]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma excludes (q u : Nat) (hq : q ≤ 12) (hu : u ≤ 1)
    (hs : Sol Z0 full36 target36 q u (C full36 (roots36.toFinset : Set Nat))) : False := by
  apply rootCases full36 target36 roots36 vp36 hq hu
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hs
  intro l hl k hk t ht1 hm
  have hc : (roots36.sublists.filter (fun l => vp36.all (fun p => l.any (fun w => w.testBit p.1 != w.testBit p.2)))).all (fun l => tested.contains l) = true := by decide +kernel
  have mem := List.contains_iff_mem.mp (List.all_eq_true.mp hc l hl)
  simp only [tested, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact close2015 k hk t ht1 hm
  · exact close2031 k hk t ht1 hm
  · exact close2039 k hk t ht1 hm
  · exact close2043 k hk t ht1 hm
  · exact close2045 k hk t ht1 hm
  · exact close2046 k hk t ht1 hm
  · exact close2047 k hk t ht1 hm
  · exact close3039 k hk t ht1 hm
  · exact close3055 k hk t ht1 hm
  · exact close3063 k hk t ht1 hm
  · exact close3067 k hk t ht1 hm
  · exact close3069 k hk t ht1 hm
  · exact close3070 k hk t ht1 hm
  · exact close3071 k hk t ht1 hm
  · exact close3423 k hk t ht1 hm
  · exact close3439 k hk t ht1 hm
  · exact close3447 k hk t ht1 hm
  · exact close3451 k hk t ht1 hm
  · exact close3453 k hk t ht1 hm
  · exact close3454 k hk t ht1 hm
  · exact close3551 k hk t ht1 hm
  · exact close3567 k hk t ht1 hm
  · exact close3575 k hk t ht1 hm
  · exact close3579 k hk t ht1 hm
  · exact close3581 k hk t ht1 hm
  · exact close3582 k hk t ht1 hm
  · exact close3583 k hk t ht1 hm
  · exact close3807 k hk t ht1 hm
  · exact close3823 k hk t ht1 hm
  · exact close3831 k hk t ht1 hm
  · exact close3835 k hk t ht1 hm
  · exact close3837 k hk t ht1 hm
  · exact close3838 k hk t ht1 hm
  · exact close3839 k hk t ht1 hm
  · exact close3935 k hk t ht1 hm
  · exact close3951 k hk t ht1 hm
  · exact close3959 k hk t ht1 hm
  · exact close3963 k hk t ht1 hm
  · exact close3965 k hk t ht1 hm
  · exact close3966 k hk t ht1 hm
  · exact close3967 k hk t ht1 hm
  · exact close3999 k hk t ht1 hm
  · exact close4015 k hk t ht1 hm
  · exact close4023 k hk t ht1 hm
  · exact close4027 k hk t ht1 hm
  · exact close4029 k hk t ht1 hm
  · exact close4030 k hk t ht1 hm
  · exact close4031 k hk t ht1 hm
  · exact close4063 k hk t ht1 hm
  · exact close4079 k hk t ht1 hm
  · exact close4087 k hk t ht1 hm
  · exact close4091 k hk t ht1 hm
  · exact close4093 k hk t ht1 hm
  · exact close4094 k hk t ht1 hm
  · exact close4095 k hk t ht1 hm
  · exact close3455 k hk t ht1 hm
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lower (D : Circuit) (fan : FanInTwo D) (hn : PEqualNP.NotBracket.notCount D ≤ 1)
    (rep : Represents (fun i j : Fin 6 => target36.testBit (6*i.val+j.val)) D) : 13 ≤ D.size := by
  by_contra! h
  exact excludes D.size (PEqualNP.NotBracket.notCount D) (by omega) hn (circuitSol D fan rep)
end Projection124760

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
namespace Value124760
def witness : Circuit := ⟨[⟨.and, [5, 8]⟩, ⟨.and, [10, 1]⟩, ⟨.or, [11, 2]⟩, ⟨.or, [5, 14]⟩, ⟨.or, [3, 14]⟩, ⟨.or, [4, 6]⟩, ⟨.or, [17, 0]⟩, ⟨.or, [17, 15]⟩, ⟨.or, [13, 19]⟩, ⟨.and, [16, 18]⟩, ⟨.not, [20]⟩, ⟨.or, [12, 21]⟩, ⟨.or, [22, 23]⟩], 24⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem upper : FanInTwo witness ∧ NestedCover.ReadsBack 12 witness ∧
    PEqualNP.NotBracket.notCount witness ≤ 1 ∧ witness.size = 13 ∧
    PEqualNP.Represents.Represents (fun i j : Fin 6 => (4839969726 : Nat).testBit (6*i.val+j.val)) witness := by
  refine ⟨?_, ?_, by decide, by decide, ?_⟩
  · simp [witness, FanInTwo]
  · unfold NestedCover.ReadsBack
    decide +kernel
  · unfold PEqualNP.Represents.Represents
    decide +kernel
end Value124760

end PEqualNP.Outside.V_meta_124760__k13_aux

open PEqualNP.Outside.V_meta_124760__k13_aux

theorem PEqualNP.Outside.V_meta_124760__k13 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  PEqualNP.NotBracket.notCount C ≤ 1 ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 4839969726 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.NotBracket.notCount C ≤ 1 →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 4839969726 (6 * i.val + j.val)) C →
  13 ≤ C.size) := by
  obtain ⟨hf, hb, hn, hs, hr⟩ := Value124760.upper
  exact ⟨⟨Value124760.witness, hf, hb, hn, hs.le, hr⟩,
    fun D hD _ hnD hrep => Projection124760.lower D hD hnD hrep⟩
