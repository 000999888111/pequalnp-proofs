import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_61135.Budget

theorem card_bound (v m : Nat) (_hv : 0 < v) (U : Finset (Fin v))
    (L : Fin m → Fin v → Bool → Bool) :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
    let D := v*(m+1)
    let q := 2*D
    let N := q+v
    let s := fun (i : Fin v) (j : Nat) => i.val*(m+1)+j
    let F := Finset.univ.filter (fun t : Fin 3 → Fin N =>
      let a := (t 0).val
      let b := (t 1).val
      let c := (t 2).val
      (∃ i : Fin v, ∃ j : Fin (m+1), a = D+s i j.val ∧
        ((b = a ∧ c = 2*s i j.val) ∨
         (b = D+s i ((j.val+1)%(m+1)) ∧ c = 2*s i j.val+1))) ∨
      (∃ i : Fin v, ∃ z : Bool, ∃ y : Bool, a = (if z then q+i.val else i.val) ∧
        b = i.val ∧ c = 2*s i 0+y.toNat ∧ (i ∈ U → y = z)) ∨
      (∃ h : Fin m, ∃ i : Fin v, ∃ y : Bool, c = 2*s i (h.val+1)+y.toNat ∧ b = a ∧
        ((a = v+h.val*v ∧ L h i y = true) ∨
         (i.val+1 < v ∧ a = v+h.val*v+i.val+1 ∧ L h i y = false) ∨
         (0 < i.val ∧ a = v+h.val*v+i.val))))
    F.card ≤ 6*D := by
  classical
  intro D q N s F
  let encode (t : Fin 3 → Fin N) : Nat × Nat × Nat := ((t 0).val, (t 1).val, (t 2).val)
  have encode_injective : Function.Injective encode := by
    intro t u h
    funext j
    apply Fin.ext
    fin_cases j
    · exact congrArg (fun w : Nat × Nat × Nat => w.1) h
    · exact congrArg (fun w : Nat × Nat × Nat => w.2.1) h
    · exact congrArg (fun w : Nat × Nat × Nat => w.2.2) h
  let cycle (u : Fin v × Fin (m+1) × Bool) : Nat × Nat × Nat :=
    let i := u.1
    let j := u.2.1.val
    let a := D + s i j
    (a, if u.2.2 then D + s i ((j+1)%(m+1)) else a, 2*s i j + u.2.2.toNat)
  let pin (u : Fin v × Bool × Bool) : Nat × Nat × Nat :=
    let i := u.1
    (if u.2.1 then q+i.val else i.val, i.val, 2*s i 0+u.2.2.toNat)
  let clause (u : Fin m × Fin v × Bool × Bool) : Nat × Nat × Nat :=
    let h := u.1
    let i := u.2.1
    let y := u.2.2.1
    let r := v+h.val*v
    let a := if u.2.2.2 then (if L h i y then r else r+i.val+1) else r+i.val
    (a, a, 2*s i (h.val+1)+y.toNat)
  let Cycles := Finset.univ.image cycle
  let Pins := Finset.univ.image pin
  let Clauses := Finset.univ.image clause
  have cover : F.image encode ⊆ Cycles ∪ Pins ∪ Clauses := by
    intro w hw
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hw
    have valid := ((@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) _ _).mp ht).2
    simp only [Finset.mem_union]
    rcases valid with hcyc | hpin | hcl
    · obtain ⟨i, j, ha, h⟩ := hcyc
      apply Or.inl ∘ Or.inl
      rcases h with ⟨hb, hc⟩ | ⟨hb, hc⟩
      · exact Finset.mem_image.mpr ⟨(i, j, false), Finset.mem_univ _, by simp [cycle, encode, ha, hb, hc]⟩
      · exact Finset.mem_image.mpr ⟨(i, j, true), Finset.mem_univ _, by simp [cycle, encode, ha, hb, hc]⟩
    · obtain ⟨i, z, y, ha, hb, hc, -⟩ := hpin
      apply Or.inl ∘ Or.inr
      exact Finset.mem_image.mpr ⟨(i, z, y), Finset.mem_univ _, by simp [pin, encode, ha, hb, hc]⟩
    · obtain ⟨h, i, y, hc, hb, hcl⟩ := hcl
      apply Or.inr
      rcases hcl with ⟨ha, hy⟩ | ⟨-, ha, hy⟩ | ⟨-, ha⟩
      · exact Finset.mem_image.mpr ⟨(h, i, y, true), Finset.mem_univ _, by simp [clause, encode, ha, hb, hc, hy]⟩
      · exact Finset.mem_image.mpr ⟨(h, i, y, true), Finset.mem_univ _, by simp [clause, encode, ha, hb, hc, hy]⟩
      · exact Finset.mem_image.mpr ⟨(h, i, y, false), Finset.mem_univ _, by simp [clause, encode, ha, hb, hc]⟩
  have cycBound : Cycles.card ≤ v*((m+1)*2) := by
    simpa [Cycles, Fintype.card_prod] using
      (Finset.card_image_le (s := Finset.univ) (f := cycle))
  have pinBound : Pins.card ≤ v*4 := by
    simpa [Pins, Fintype.card_prod] using
      (Finset.card_image_le (s := Finset.univ) (f := pin))
  have clauseBound : Clauses.card ≤ m*(v*4) := by
    simpa [Clauses, Fintype.card_prod] using
      (Finset.card_image_le (s := Finset.univ) (f := clause))
  calc
    F.card = (F.image encode).card := (Finset.card_image_of_injective _ encode_injective).symm
    _ ≤ ((Cycles ∪ Pins) ∪ Clauses).card := Finset.card_le_card cover
    _ ≤ Cycles.card + Pins.card + Clauses.card :=
      (Finset.card_union_le (Cycles ∪ Pins) Clauses).trans
        (Nat.add_le_add_right (Finset.card_union_le Cycles Pins) Clauses.card)
    _ ≤ v*((m+1)*2) + v*4 + m*(v*4) := Nat.add_le_add (Nat.add_le_add cycBound pinBound) clauseBound
    _ = 6*D := by
      dsimp [D]
      ring

end PEqualNP.Outside.L_meta_61135.Budget

namespace PEqualNP.Outside.L_meta_61135.Cycle

theorem constant_of_injective (m : Nat) (p : Fin (m+1) → Bool)
    (h : Function.Injective (fun j : Fin (m+1) =>
      if p j then j.val else (j.val+1)%(m+1))) : ∀ j, p j = p 0 := by
  let idx (a : Nat) : Fin (m+1) := ⟨a % (m+1), Nat.mod_lt _ (Nat.succ_pos _)⟩
  have atVal (j : Fin (m+1)) : idx j.val = j := Fin.ext (Nat.mod_eq_of_lt j.isLt)
  have atZero : idx 0 = 0 := by
    apply Fin.ext
    simp [idx]
  have atPeriod : idx (m+1) = 0 := by
    apply Fin.ext
    simp [idx]
  have step (a : Nat) (ha : p (idx a) = false) : p (idx (a+1)) = false := by
    cases hb : p (idx (a+1)) with
    | false => rfl
    | true =>
        have same : idx a = idx (a+1) := h (by simp [ha, hb, idx, Nat.mod_add_mod])
        have impossible : (false : Bool) = true :=
          ha.symm.trans ((congrArg p same).trans hb)
        cases impossible
  have forward (a b : Nat) (ha : p (idx a) = false) : p (idx (a+b)) = false := by
    induction b with
    | zero => simpa using ha
    | succ b ih => exact step (a+b) ih
  intro j
  by_cases h0 : p 0 = false
  · have hj := forward 0 j.val (atZero.symm ▸ h0)
    simpa [atVal, h0] using hj
  · cases hj : p j with
    | false =>
        have endFalse := forward j.val (m+1-j.val) (atVal j |>.symm ▸ hj)
        have endIndex : j.val + (m+1-j.val) = m+1 := by have := j.isLt; omega
        rw [endIndex, atPeriod] at endFalse
        exact (h0 endFalse).elim
    | true => cases hz : p 0 <;> simp_all

theorem injective_choice (m : Nat) (b : Bool) : Function.Injective
    (fun j : Fin (m+1) => if b then j.val else (j.val+1)%(m+1)) := by
  cases b with
  | true =>
      intro j k same
      exact Fin.ext (by simpa using same)
  | false =>
      intro j k same
      change (j.val+1)%(m+1) = (k.val+1)%(m+1) at same
      have undo (i : Fin (m+1)) : (((i.val+1)%(m+1))+m)%(m+1) = i.val := by
        rw [Nat.mod_add_mod, show i.val+1+m = i.val+(m+1) by omega]
        simp [Nat.mod_eq_of_lt i.isLt]
      exact Fin.ext ((undo j).symm.trans
        ((congrArg (fun v : Nat => (v+m)%(m+1)) same).trans (undo k)))

end PEqualNP.Outside.L_meta_61135.Cycle

namespace PEqualNP.Outside.L_meta_61135.Clause

def Allowed {v : Nat} (l : Fin v → Bool) (i : Fin v) (a : Nat) : Prop :=
  (a = 0 ∧ l i = true) ∨
    (i.val + 1 < v ∧ a = i.val + 1 ∧ l i = false) ∨
    (0 < i.val ∧ a = i.val)

private def place {v : Nat} (p i : Fin v) : Fin v :=
  if hi : i.val < p.val then ⟨i.val + 1, by omega⟩
  else if i.val = p.val then ⟨0, Nat.zero_lt_of_lt p.isLt⟩
  else i

private theorem place_val {v : Nat} (p i : Fin v) :
    (place p i).val = if i.val < p.val then i.val + 1 else if i.val = p.val then 0 else i.val := by
  unfold place
  split_ifs <;> rfl

private theorem place_injective {v : Nat} (p : Fin v) : Function.Injective (place p) := by
  intro i j same
  apply Fin.ext
  have eq : (place p i).val = (place p j).val := congrArg Fin.val same
  rw [place_val p i, place_val p j] at eq
  split_ifs at eq <;> omega

end PEqualNP.Outside.L_meta_61135.Clause

namespace PEqualNP.Outside.L_meta_61135.Clause

private abbrev TrueAt {v : Nat} (l : Fin v → Bool) (k : Nat) : Prop :=
  ∃ j : Fin v, j.val = k ∧ l j = true

private theorem some_true_index {v : Nat} {l : Fin v → Bool} (hl : ∃ j, l j = true) :
    ∃ k, TrueAt l k := by
  obtain ⟨i, hi⟩ := hl
  exact ⟨i.val, i, rfl, hi⟩

private def firstTrue {v : Nat} {l : Fin v → Bool} (hl : ∃ j, l j = true) : Fin v :=
  ⟨Nat.find (some_true_index hl), by
    obtain ⟨j, hj, _⟩ := Nat.find_spec (some_true_index hl)
    rw [← hj]
    exact j.isLt⟩

private theorem firstTrue_true {v : Nat} {l : Fin v → Bool} (hl : ∃ j, l j = true) :
    l (firstTrue hl) = true := by
  obtain ⟨j, hj, ht⟩ := Nat.find_spec (some_true_index hl)
  have same : j = firstTrue hl := Fin.ext hj
  exact same ▸ ht

private theorem firstTrue_le {v : Nat} {l : Fin v → Bool} (hl : ∃ j, l j = true)
    {i : Fin v} (hi : l i = true) : (firstTrue hl).val ≤ i.val :=
  Nat.find_min' (some_true_index hl) ⟨i, rfl, hi⟩

private theorem false_before_first {v : Nat} {l : Fin v → Bool} (hl : ∃ j, l j = true)
    {i : Fin v} (hi : i.val < (firstTrue hl).val) : l i = false := by
  cases bit : l i with
  | false => rfl
  | true => exact ((Nat.not_lt_of_ge (firstTrue_le hl bit)) hi).elim

private theorem no_earlier_iff {v : Nat} {l : Fin v → Bool} (hl : ∃ j, l j = true)
    (i : Fin v) : (∀ j : Fin v, j.val < i.val → l j = false) ↔
      i.val ≤ (firstTrue hl).val := by
  constructor
  · intro before
    by_contra! late
    have bit := before (firstTrue hl) late
    rw [firstTrue_true hl] at bit
    contradiction
  · intro bound j hj
    exact false_before_first hl (hj.trans_le bound)

private theorem earlier_true_iff {v : Nat} {l : Fin v → Bool} (hl : ∃ j, l j = true)
    (i : Fin v) : (∃ j : Fin v, j.val < i.val ∧ l j = true) ↔
      (firstTrue hl).val < i.val := by
  constructor
  · rintro ⟨j, hj, bit⟩
    exact (firstTrue_le hl bit).trans_lt hj
  · intro hi
    exact ⟨firstTrue hl, hi, firstTrue_true hl⟩

def loc {v : Nat} {l : Fin v → Bool} (hl : ∃ j, l j = true) (i : Fin v) : Fin v :=
  place (firstTrue hl) i

theorem loc_injective {v : Nat} {l : Fin v → Bool} (hl : ∃ j, l j = true) :
    Function.Injective (loc hl) :=
  place_injective (firstTrue hl)

theorem loc_zero_iff {v : Nat} {l : Fin v → Bool} (hl : ∃ j, l j = true) (i : Fin v) :
    (loc hl i).val = 0 ↔ (∀ j : Fin v, j.val < i.val → l j = false) ∧ l i = true := by
  have isPivot : (loc hl i).val = 0 ↔ i.val = (firstTrue hl).val := by
    rw [loc, place_val]
    split_ifs <;> first | omega | (simp only [false_iff]; omega)
  rw [isPivot, no_earlier_iff hl i]
  constructor
  · intro sameVal
    have same : i = firstTrue hl := Fin.ext sameVal
    exact ⟨sameVal.le, same ▸ firstTrue_true hl⟩
  · rintro ⟨bound, bit⟩
    exact Nat.le_antisymm bound (firstTrue_le hl bit)

theorem loc_succ_iff {v : Nat} {l : Fin v → Bool} (hl : ∃ j, l j = true) (i : Fin v) :
    (loc hl i).val = i.val + 1 ↔ (∀ j : Fin v, j.val < i.val → l j = false) ∧
      l i = false := by
  have isBefore : (loc hl i).val = i.val + 1 ↔ i.val < (firstTrue hl).val := by
    rw [loc, place_val]
    split_ifs <;> first | omega | (simp only [false_iff]; omega)
  rw [isBefore, no_earlier_iff hl i]
  constructor
  · intro before
    exact ⟨before.le, false_before_first hl before⟩
  · rintro ⟨bound, bit⟩
    rcases lt_or_eq_of_le bound with before | sameVal
    · exact before
    · have same : i = firstTrue hl := Fin.ext sameVal
      have atPivot : l i = true := same ▸ firstTrue_true hl
      rw [bit] at atPivot
      contradiction

theorem loc_self_iff {v : Nat} {l : Fin v → Bool} (hl : ∃ j, l j = true) (i : Fin v)
    (hi : 0 < i.val) :
    (loc hl i).val = i.val ↔ ∃ j : Fin v, j.val < i.val ∧ l j = true := by
  rw [loc, place_val, earlier_true_iff hl i]
  split_ifs <;> omega

theorem loc_allowed {v : Nat} {l : Fin v → Bool} (hl : ∃ j, l j = true) (i : Fin v) :
    Allowed l i (loc hl i).val := by
  by_cases before : i.val < (firstTrue hl).val
  · have bound := (firstTrue hl).isLt
    exact Or.inr (Or.inl ⟨by omega, by simp [loc, place_val, before],
      false_before_first hl before⟩)
  · by_cases sameVal : i.val = (firstTrue hl).val
    · have same : i = firstTrue hl := Fin.ext sameVal
      exact Or.inl ⟨by simp [loc, place_val, sameVal], same ▸ firstTrue_true hl⟩
    · exact Or.inr (Or.inr ⟨by omega, by simp [loc, place_val, before, sameVal]⟩)

end PEqualNP.Outside.L_meta_61135.Clause

namespace PEqualNP.Outside.L_meta_61135.Core

open Finset

abbrev D (v m : Nat) := v * (m + 1)
abbrev Q (v m : Nat) := 2 * D v m
abbrev N (v m : Nat) := Q v m + v

abbrev Slot (v m : Nat) := Fin v × Fin (m+1)
abbrev Trip (v m : Nat) := Fin 3 → Fin (N v m)

def slot {v m : Nat} (i : Fin v) (j : Nat) : Nat := i.val * (m+1) + j
def slotEquiv (v m : Nat) : Slot v m ≃ Fin (D v m) := finProdFinEquiv

theorem slot_val {v m : Nat} (i : Fin v) (j : Fin (m+1)) :
    (slotEquiv v m (i,j)).val = slot (m := m) i j.val := by
  simp [slotEquiv, finProdFinEquiv, slot, Nat.mul_comm, Nat.add_comm]

theorem slot_lt {v m : Nat} (i : Fin v) (j : Nat) (hj : j < m+1) :
    slot (m := m) i j < D v m := by
  rw [← slot_val i (⟨j,hj⟩ : Fin (m+1))]
  exact (slotEquiv v m (i,⟨j,hj⟩)).isLt

theorem slot_inj {v m : Nat} {i i' : Fin v} {j j' : Nat} (hj : j < m+1) (hj' : j' < m+1)
    (he : slot (m := m) i j = slot (m := m) i' j') : i = i' ∧ j = j' := by
  have hpair : (i, (⟨j,hj⟩ : Fin (m+1))) = (i',⟨j',hj'⟩) := by
    apply (slotEquiv v m).injective
    exact Fin.ext ((slot_val i ⟨j,hj⟩).trans (he.trans (slot_val i' ⟨j',hj'⟩).symm))
  exact ⟨congrArg Prod.fst hpair, congrArg (fun p : Slot v m => p.2.val) hpair⟩

theorem slot_surj {v m : Nat} (a : Nat) (ha : a < D v m) :
    ∃ (i : Fin v) (j : Fin (m+1)), slot (m := m) i j.val = a := by
  obtain ⟨⟨i,j⟩, eq⟩ := (slotEquiv v m).surjective ⟨a, ha⟩
  exact ⟨i,j,(slot_val i j).symm.trans (congrArg Fin.val eq)⟩

def next {m : Nat} (j : Fin (m+1)) : Fin (m+1) :=
  ⟨(j.val+1)%(m+1), Nat.mod_lt _ (Nat.succ_pos m)⟩

def low {v m : Nat} (j : Fin (m+1)) (i : Fin v) : Nat := j.val*v+i.val

def lowEquiv (v m : Nat) : Fin (m+1) × Fin v ≃ Fin (D v m) :=
  finProdFinEquiv.trans (finCongr (Nat.mul_comm (m+1) v))

theorem low_val {v m : Nat} (j : Fin (m+1)) (i : Fin v) :
    (lowEquiv v m (j,i)).val = low j i := by
  simp [lowEquiv, finProdFinEquiv, low, Nat.mul_comm, Nat.add_comm]

theorem low_inj {v m : Nat} {i i' : Fin v} {j j' : Fin (m+1)}
    (he : low j i = low j' i') : j = j' ∧ i = i' := by
  have hpair : (j,i) = (j',i') :=
    (lowEquiv v m).injective (Fin.ext ((low_val j i).trans (he.trans (low_val j' i').symm)))
  exact ⟨congrArg Prod.fst hpair, congrArg Prod.snd hpair⟩

theorem low_lt {v m : Nat} (j : Fin (m+1)) (i : Fin v) : low j i < D v m := by
  rw [← low_val j i]
  exact (lowEquiv v m (j,i)).isLt

theorem low_surj {v m : Nat} (a : Nat) (ha : a < D v m) :
    ∃ (j : Fin (m+1)) (i : Fin v), low j i = a := by
  obtain ⟨⟨j,i⟩, eq⟩ := (lowEquiv v m).surjective ⟨a, ha⟩
  exact ⟨j,i,(low_val j i).symm.trans (congrArg Fin.val eq)⟩

def clauseSlot {m : Nat} (h : Fin m) : Fin (m+1) := h.succ

theorem clause_low {v m : Nat} (h : Fin m) (i : Fin v) :
    low (clauseSlot h) i = v+h.val*v+i.val := by
  simp [low, clauseSlot, Nat.add_mul, Nat.add_comm, Nat.add_left_comm]

def pinVal {v m : Nat} (i : Fin v) (z : Bool) : Nat := if z then Q v m+i.val else i.val

theorem pinVal_lt {v m : Nat} (i : Fin v) (z : Bool) : pinVal (m := m) i z < N v m := by
  unfold N Q
  cases z <;> simp [pinVal] <;> omega

theorem front_lt {v m : Nat} (i : Fin v) : i.val < D v m := by
  have h := Nat.mul_le_mul_left v (show 1 ≤ m+1 by omega)
  rw [Nat.mul_one] at h
  exact i.isLt.trans_le h

def triple {v m : Nat} (a b c : Nat) (ha : a < N v m) (hb : b < N v m)
    (hc : c < N v m) : Trip v m := ![⟨a,ha⟩,⟨b,hb⟩,⟨c,hc⟩]

theorem ext3 {v m : Nat} {t u : Trip v m}
    (a : (t 0).val = (u 0).val) (b : (t 1).val = (u 1).val)
    (c : (t 2).val = (u 2).val) : t = u := by
  funext i
  fin_cases i
  · exact Fin.ext a
  · exact Fin.ext b
  · exact Fin.ext c

def cyc {v m : Nat} (i : Fin v) (j : Fin (m+1)) (straight : Bool) : Trip v m :=
  let j' := if straight then j else next j
  triple (D v m + slot (m := m) i j.val) (D v m + slot (m := m) i j'.val)
    (2 * slot (m := m) i j.val + (!straight).toNat)
    (by unfold N Q; have := slot_lt i j.val j.isLt; omega)
    (by unfold N Q; have := slot_lt i j'.val j'.isLt; omega)
    (by unfold N Q; have := slot_lt i j.val j.isLt; cases straight <;> simp <;> omega)

def pinTrip {v m : Nat} (i : Fin v) (z y : Bool) : Trip v m :=
  triple (pinVal (m := m) i z) i.val (2 * slot (m := m) i 0 + y.toNat)
    (pinVal_lt i z) (by unfold N Q; have := i.isLt; omega)
    (by unfold N Q; have := slot_lt i 0 (Nat.succ_pos m); cases y <;> simp <;> omega)

def clauseTrip {v m : Nat} (h : Fin m) (i a : Fin v) (y : Bool) : Trip v m :=
  triple (low (clauseSlot h) a) (low (clauseSlot h) a)
    (2 * slot (m := m) i (h.val+1) + y.toNat)
    (by unfold N Q; have := low_lt (clauseSlot h) a; omega)
    (by unfold N Q; have := low_lt (clauseSlot h) a; omega)
    (by unfold N Q; have := slot_lt i (h.val+1) (Nat.succ_lt_succ h.isLt); cases y <;> simp <;> omega)

theorem cyc_coords {v m : Nat} (i : Fin v) (j : Fin (m+1)) (p : Bool) :
    ((cyc i j p 0).val = D v m + slot (m := m) i j.val) ∧
    ((cyc i j p 1).val = D v m + slot (m := m) i (if p then j else next j).val) ∧
    ((cyc i j p 2).val = 2 * slot (m := m) i j.val + (!p).toNat) := ⟨rfl,rfl,rfl⟩

theorem pin_coords {v m : Nat} (i : Fin v) (z y : Bool) :
    ((pinTrip (m := m) i z y 0).val = pinVal (m := m) i z) ∧
    ((pinTrip (m := m) i z y 1).val = i.val) ∧
    ((pinTrip (m := m) i z y 2).val = 2 * slot (m := m) i 0 + y.toNat) := ⟨rfl,rfl,rfl⟩

theorem clause_coords {v m : Nat} (h : Fin m) (i a : Fin v) (y : Bool) :
    ((clauseTrip h i a y 0).val = low (clauseSlot h) a) ∧
    ((clauseTrip h i a y 1).val = low (clauseSlot h) a) ∧
    ((clauseTrip h i a y 2).val = 2 * slot (m := m) i (h.val+1) + y.toNat) := ⟨rfl,rfl,rfl⟩

theorem bank2_eq {v m : Nat} {i i' : Fin v} {j j' : Nat} {p p' : Bool}
    (hj : j < m+1) (hj' : j' < m+1)
    (h : 2*slot (m := m) i j + p.toNat = 2*slot (m := m) i' j' + p'.toNat) :
    i = i' ∧ j = j' ∧ p = p' := by
  have hp : p.toNat ≤ 1 := by cases p <;> decide
  have hp' : p'.toNat ≤ 1 := by cases p' <;> decide
  have he : slot (m := m) i j = slot (m := m) i' j' := by omega
  have hs := slot_inj hj hj' he
  refine ⟨hs.1,hs.2,?_⟩
  cases p <;> cases p' <;> simp_all

def Requested {v m : Nat} (X : Fin v → Bool) (bank : Fin 3) (j : Fin (N v m)) : Prop :=
  if bank.val = 0 then (v ≤ j.val ∧ j.val < Q v m) ∨
    ∃ h : Fin v, (X h = false ∧ j.val = h.val) ∨ (X h = true ∧ j.val = Q v m+h.val)
  else j.val < Q v m

def Covers {v m : Nat} (X : Fin v → Bool) (W : Finset (Trip v m)) : Prop :=
  W.card ≤ Q v m ∧ ∀ bank j, Requested X bank j ↔ ∃ t ∈ W, t bank = j

def Reads {v m : Nat} (W : Finset (Trip v m)) (i : Fin v) : Prop :=
  ∃ t ∈ W, (t 0).val = D v m + slot (m := m) i 0 ∧ (t 2).val = 2*slot (m := m) i 0

end PEqualNP.Outside.L_meta_61135.Core

namespace PEqualNP.Outside.L_meta_61135.Core

def Listed {v m : Nat} (U : Finset (Fin v)) (L : Fin m → Fin v → Bool → Bool)
    (t : Trip v m) : Prop :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  let a := (t 0).val
  let b := (t 1).val
  let c := (t 2).val
  (∃ i : Fin v, ∃ j : Fin (m+1), a = D v m + slot (m := m) i j.val ∧
    ((b = a ∧ c = 2*slot (m := m) i j.val) ∨
     (b = D v m + slot (m := m) i ((j.val+1)%(m+1)) ∧ c = 2*slot (m := m) i j.val+1))) ∨
  (∃ i : Fin v, ∃ z : Bool, ∃ y : Bool,
    a = (if z then Q v m+i.val else i.val) ∧ b = i.val ∧
      c = 2*slot (m := m) i 0+y.toNat ∧ (i ∈ U → y = z)) ∨
  (∃ h : Fin m, ∃ i : Fin v, ∃ y : Bool,
    c = 2*slot (m := m) i (h.val+1)+y.toNat ∧ b = a ∧
      ((a = v+h.val*v ∧ L h i y = true) ∨
       (i.val+1 < v ∧ a = v+h.val*v+i.val+1 ∧ L h i y = false) ∨
       (0 < i.val ∧ a = v+h.val*v+i.val)))

theorem listed_iff {v m : Nat} (U : Finset (Fin v)) (L : Fin m → Fin v → Bool → Bool)
    (t : Trip v m) :
    Listed U L t ↔
      (∃ i j p, t = cyc i j p) ∨
      (∃ i z y, (i ∈ U → y = z) ∧ t = pinTrip (m := m) i z y) ∨
      (∃ h i a y, Clause.Allowed (fun i' => L h i' y) i a.val ∧ t = clauseTrip h i a y) := by
  unfold Listed
  constructor
  · rintro (⟨i, j, ha, hy⟩ | ⟨i, z, y, ha, hb, hc, hp⟩ | ⟨h, i, y, hc, hb, hr⟩)
    · rcases hy with ⟨hb, hc⟩ | ⟨hb, hc⟩
      · have coords := cyc_coords i j true
        refine Or.inl ⟨i, j, true, ext3 (ha.trans coords.1.symm) ?_ ?_⟩
        · rw [hb, ha, coords.2.1]
          rfl
        · simpa only [coords.2.2, Bool.not_true, Bool.toNat_false, Nat.add_zero] using hc
      · have coords := cyc_coords i j false
        refine Or.inl ⟨i, j, false, ext3 (ha.trans coords.1.symm) ?_ ?_⟩
        · simpa [coords.2.1, next] using hb
        · simpa only [coords.2.2, Bool.not_false, Bool.toNat_true] using hc
    · have coords := pin_coords (m := m) i z y
      refine Or.inr (Or.inl ⟨i, z, y, hp, ext3 ?_ (hb.trans coords.2.1.symm)
        (hc.trans coords.2.2.symm)⟩)
      cases z <;> simpa [coords.1, pinVal] using ha
    · have pack (a : Fin v) (ha : (t 0).val = v+h.val*v+a.val)
          (allow : Clause.Allowed (fun i' => L h i' y) i a.val) :
          ∃ h i a y, Clause.Allowed (fun i' => L h i' y) i a.val ∧ t = clauseTrip h i a y := by
        have coords := clause_coords h i a y
        refine ⟨h, i, a, y, allow, ext3 ?_ ?_ (hc.trans coords.2.2.symm)⟩
        · simpa only [coords.1, clause_low] using ha
        · simpa only [hb, coords.2.1, clause_low] using ha
      apply Or.inr ∘ Or.inr
      rcases hr with ⟨ha, hl⟩ | ⟨hbnd, ha, hl⟩ | ⟨hbnd, ha⟩
      · let zero : Fin v := ⟨0, Nat.zero_lt_of_lt i.isLt⟩
        exact pack zero (by simpa [zero] using ha) (Or.inl ⟨rfl, hl⟩)
      · let a : Fin v := ⟨i.val+1, hbnd⟩
        exact pack a (by simpa only [a, Nat.add_assoc] using ha)
          (Or.inr (Or.inl ⟨hbnd, rfl, hl⟩))
      · exact pack i ha (Or.inr (Or.inr ⟨hbnd, rfl⟩))
  · rintro (⟨i, j, p, rfl⟩ | ⟨i, z, y, hp, rfl⟩ | ⟨h, i, a, y, hr, rfl⟩)
    · have coords := cyc_coords i j p
      refine Or.inl ⟨i, j, coords.1, ?_⟩
      cases p with
      | true =>
        refine Or.inl ⟨?_, ?_⟩
        · rw [coords.2.1, coords.1]
          rfl
        · simpa only [Bool.not_true, Bool.toNat_false, Nat.add_zero] using coords.2.2
      | false =>
        exact Or.inr ⟨by simpa [next] using coords.2.1,
          by simpa only [Bool.not_false, Bool.toNat_true] using coords.2.2⟩
    · have coords := pin_coords (m := m) i z y
      exact Or.inr (Or.inl ⟨i, z, y, by cases z <;> simpa [pinVal] using coords.1,
        coords.2.1, coords.2.2, hp⟩)
    · have coords := clause_coords h i a y
      refine Or.inr (Or.inr ⟨h, i, y, coords.2.2, coords.2.1.trans coords.1.symm, ?_⟩)
      rw [coords.1, clause_low]
      rcases hr with ⟨ha, hl⟩ | ⟨hbnd, ha, hl⟩ | ⟨hbnd, ha⟩
      · exact Or.inl ⟨by simp only [ha, Nat.add_zero], hl⟩
      · exact Or.inr (Or.inl ⟨hbnd, by simp only [ha, Nat.add_assoc], hl⟩)
      · exact Or.inr (Or.inr ⟨hbnd, by rw [ha]⟩)

end PEqualNP.Outside.L_meta_61135.Core

namespace PEqualNP.Outside.L_meta_61135.Core

private theorem recovery_le_D (v m : Nat) : v ≤ D v m := by
  have bound := Nat.mul_le_mul_left v (show 1 ≤ m + 1 by omega)
  simpa using bound

private def requestedNumber {v m : Nat} (X : Fin v → Bool) (bank : Fin 3)
    (j : Fin (Q v m)) : Nat :=
  if hj : j.val < v then
    if bank.val = 0 ∧ X ⟨j.val, hj⟩ = true then Q v m + j.val else j.val
  else j.val

private def requestedIndex {v m : Nat} (X : Fin v → Bool) (bank : Fin 3)
    (j : Fin (Q v m)) : Fin (N v m) :=
  ⟨requestedNumber X bank j, by
    simp only [requestedNumber, N]
    have bound := j.isLt
    split_ifs <;> omega⟩

private theorem requestedIndex_injective {v m : Nat} (X : Fin v → Bool) (bank : Fin 3) :
    Function.Injective (requestedIndex (m := m) X bank) := by
  intro j k same
  apply Fin.ext
  have numbers : requestedNumber X bank j = requestedNumber X bank k := congrArg Fin.val same
  have hj := j.isLt
  have hk := k.isLt
  simp only [requestedNumber] at numbers
  split_ifs at numbers <;> omega

private theorem requestedIndex_mem {v m : Nat} (X : Fin v → Bool) (bank : Fin 3)
    (j : Fin (Q v m)) : Requested X bank (requestedIndex X bank j) := by
  by_cases hb : bank.val = 0
  · simp only [Requested, hb, ite_true]
    by_cases hj : j.val < v
    · let i : Fin v := ⟨j.val, hj⟩
      refine Or.inr ⟨i, ?_⟩
      cases hi : X i with
      | false => exact Or.inl ⟨rfl, by simp [requestedIndex, requestedNumber, hj, hb, i, hi]⟩
      | true => exact Or.inr ⟨rfl, by simp [requestedIndex, requestedNumber, hj, hb, i, hi]⟩
    · exact Or.inl ⟨by simpa [requestedIndex, requestedNumber, hj] using Nat.le_of_not_gt hj,
        by simp [requestedIndex, requestedNumber, hj]⟩
  · have value : requestedNumber X bank j = j.val := by
      by_cases hj : j.val < v <;> simp [requestedNumber, hj, hb]
    simp [Requested, hb, requestedIndex, value]

private theorem cover_image_card_lower {v m : Nat} {X : Fin v → Bool}
    {W : Finset (Trip v m)} (h : Covers X W) (bank : Fin 3) :
    Q v m ≤ (W.image fun t => t bank).card := by
  have sub : (Finset.univ : Finset (Fin (Q v m))).image (requestedIndex X bank) ⊆
      W.image (fun t => t bank) := by
    intro j hj
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hj
    obtain ⟨t, ht, hbank⟩ := (h.2 bank _).mp (requestedIndex_mem X bank k)
    exact Finset.mem_image.mpr ⟨t, ht, hbank⟩
  have card := Finset.card_le_card sub
  rwa [Finset.card_image_of_injective _ (requestedIndex_injective X bank),
    Finset.card_univ, Fintype.card_fin] at card

theorem cover_inj {v m : Nat} {X : Fin v → Bool} {W : Finset (Trip v m)}
    (h : Covers X W) (bank : Fin 3) : Set.InjOn (fun t : Trip v m => t bank) W := by
  apply Finset.injOn_of_card_image_eq
  exact le_antisymm Finset.card_image_le (h.1.trans (cover_image_card_lower h bank))

theorem cycles {v m : Nat} {X Y : Fin v → Bool} {W : Finset (Trip v m)}
    (h : Covers X W) (hr : ∀ i, Y i = true ↔ Reads W i)
    (hshape : ∀ t ∈ W, (∃ i j p, t = cyc i j p) ∨
      (∃ i z y, t = pinTrip (m := m) i z y) ∨ (∃ h i a y, t = clauseTrip h i a y)) :
    ∀ i j, cyc i j (Y i) ∈ W := by
  classical
  intro i
  have some_cycle (j : Fin (m + 1)) : ∃ p, cyc i j p ∈ W := by
    have requested : Requested X 0 (cyc i j false 0) := by
      change (_ ∧ _) ∨ _
      refine Or.inl ?_
      rw [(cyc_coords i j false).1]
      simp only [Q]
      have front := recovery_le_D v m
      have slotBound := slot_lt i j.val j.isLt
      constructor <;> omega
    obtain ⟨t, ht, first⟩ := (h.2 0 _).mp requested
    have value : (t 0).val = D v m + slot i j.val :=
      (congrArg Fin.val first).trans (cyc_coords i j false).1
    rcases hshape t ht with ⟨i', j', p, rfl⟩ | ⟨i', z, y, rfl⟩ | ⟨c, i', a, y, rfl⟩
    · rw [(cyc_coords i' j' p).1] at value
      have sides := slot_inj (i := i') (i' := i) j'.isLt j.isLt (by omega)
      have stage : j' = j := Fin.ext sides.2
      rw [sides.1, stage] at ht
      exact ⟨p, ht⟩
    · rw [(pin_coords (m := m) i' z y).1] at value
      have rawBound := front_lt (m := m) i'
      have slotBound := slot_lt i j.val j.isLt
      cases z <;> simp [pinVal, Q] at value <;> omega
    · rw [(clause_coords c i' a y).1] at value
      have bound := low_lt (clauseSlot c) a
      omega
  let p (j : Fin (m+1)) : Bool := Classical.choose (some_cycle j)
  have present (j : Fin (m+1)) : cyc i j (p j) ∈ W :=
    Classical.choose_spec (some_cycle j)
  have stage_value (j : Fin (m+1)) : (if p j then j else next j).val =
      if p j then j.val else (j.val + 1) % (m+1) := by
    cases p j <;> simp [next]
  have stage_inj : Function.Injective (fun j : Fin (m+1) =>
      if p j then j.val else (j.val + 1) % (m+1)) := by
    intro j k same
    change (if p j then j.val else (j.val + 1) % (m+1)) =
      (if p k then k.val else (k.val + 1) % (m+1)) at same
    have sameSecond : cyc i j (p j) 1 = cyc i k (p k) 1 := by
      apply Fin.ext
      rw [(cyc_coords i j (p j)).2.1, (cyc_coords i k (p k)).2.1,
        stage_value j, stage_value k, same]
    have eq := cover_inj h 1 (present j) (present k) sameSecond
    have first := congrArg (fun t : Trip v m => (t 0).val) eq
    change (cyc i j (p j) 0).val = (cyc i k (p k) 0).val at first
    rw [(cyc_coords i j (p j)).1, (cyc_coords i k (p k)).1] at first
    exact Fin.ext (slot_inj (i := i) (i' := i) j.isLt k.isLt (by omega)).2
  have uniform := Cycle.constant_of_injective m p stage_inj
  have read_mode : Reads W i ↔ p 0 = true := by
    constructor
    · rintro ⟨t, ht, first, last⟩
      have sameFirst : t 0 = cyc i 0 (p 0) 0 :=
        Fin.ext (first.trans (cyc_coords i 0 (p 0)).1.symm)
      have same := cover_inj h 0 ht (present 0) sameFirst
      rw [same, (cyc_coords i 0 (p 0)).2.2] at last
      cases bit : p 0 with
      | false => simp [bit] at last
      | true => rfl
    · intro bit
      exact ⟨cyc i 0 (p 0), present 0, (cyc_coords i 0 (p 0)).1, by
        rw [(cyc_coords i 0 (p 0)).2.2, bit]
        simp⟩
  have mode : p 0 = Y i := by
    have same := (hr i).trans read_mode
    cases bit : p 0 <;> cases val : Y i <;> simp [bit, val] at same ⊢
  intro j
  simpa only [uniform j, mode] using present j

end PEqualNP.Outside.L_meta_61135.Core

namespace PEqualNP.Outside.L_meta_61135.Construction

open PEqualNP.Outside.L_meta_61135.Core

variable {v m : Nat} (X Y : Fin v → Bool) (f : Fin m → Fin v → Fin v)

def fill (i : Fin v) (j : Fin (m+1)) : Trip v m :=
  Fin.cases (pinTrip (m := m) i (X i) (Y i))
    (fun h => clauseTrip h i (f h i) (Y i)) j

def layout : Slot v m × Bool → Trip v m
  | ((i,j), true) => cyc i j (Y i)
  | ((i,j), false) => fill X Y f i j

def witness : Finset (Trip v m) := Finset.univ.image (layout X Y f)

theorem cyc_mem (i : Fin v) (j : Fin (m+1)) : cyc i j (Y i) ∈ witness X Y f :=
  Finset.mem_image.mpr ⟨((i,j), true), Finset.mem_univ _, rfl⟩

theorem fill_mem (i : Fin v) (j : Fin (m+1)) : fill X Y f i j ∈ witness X Y f :=
  Finset.mem_image.mpr ⟨((i,j), false), Finset.mem_univ _, rfl⟩

theorem pin_mem (i : Fin v) : pinTrip (m := m) i (X i) (Y i) ∈ witness X Y f := by
  simpa [fill] using fill_mem X Y f i 0

theorem clause_mem (h : Fin m) (i : Fin v) :
    clauseTrip h i (f h i) (Y i) ∈ witness X Y f := by
  simpa [fill, clauseSlot] using fill_mem X Y f i (clauseSlot h)

theorem mem_witness_iff {t : Trip v m} : t ∈ witness X Y f ↔
    (∃ i j, t = cyc i j (Y i)) ∨
    (∃ i, t = pinTrip (m := m) i (X i) (Y i)) ∨
    (∃ h i, t = clauseTrip h i (f h i) (Y i)) := by
  constructor
  · intro ht
    obtain ⟨⟨⟨i,j⟩, b⟩, _, rfl⟩ := Finset.mem_image.mp ht
    cases b
    · refine Fin.cases ?_ (fun h => ?_) j
      · exact Or.inr (Or.inl ⟨i, rfl⟩)
      · exact Or.inr (Or.inr ⟨h, i, rfl⟩)
    · exact Or.inl ⟨i, j, rfl⟩
  · rintro (⟨i,j,rfl⟩ | ⟨i,rfl⟩ | ⟨h,i,rfl⟩)
    · exact cyc_mem X Y f i j
    · exact pin_mem X Y f i
    · exact clause_mem X Y f h i

theorem card_witness : (witness X Y f).card ≤ Q v m := by
  calc
    _ ≤ (Finset.univ : Finset (Slot v m × Bool)).card := Finset.card_image_le
    _ = _ := by
      simp [Slot, Q, D, Fintype.card_prod]
      ring

private theorem fill_third (i : Fin v) (j : Fin (m+1)) :
    (fill X Y f i j 2).val = 2 * slot (m := m) i j.val + (Y i).toNat := by
  refine Fin.cases ?_ (fun h => ?_) j
  · simpa [fill] using (pin_coords (m := m) i (X i) (Y i)).2.2
  · simpa [fill, clauseSlot] using (clause_coords h i (f h i) (Y i)).2.2

private theorem low_cover (inj : ∀ h, Function.Injective (f h))
    (j : Fin (m+1)) (i : Fin v) : ∃ t ∈ witness X Y f,
    (t 1).val = low j i ∧ (j ≠ 0 → (t 0).val = low j i) := by
  refine Fin.cases ?_ (fun h => ?_) j
  · refine ⟨pinTrip (m := m) i (X i) (Y i), pin_mem X Y f i, ?_, fun h => (h rfl).elim⟩
    simpa [low] using (pin_coords (m := m) i (X i) (Y i)).2.1
  · obtain ⟨a, ha⟩ := Finite.surjective_of_injective (inj h) i
    obtain ⟨h0, h1, _⟩ := clause_coords h a (f h a) (Y a)
    exact ⟨clauseTrip h a (f h a) (Y a), clause_mem X Y f h a,
      by simpa [clauseSlot, ha] using h1,
      fun _ => by simpa [clauseSlot, ha] using h0⟩

private theorem stage_surj (p : Bool) :
    Function.Surjective (fun j : Fin (m+1) => if p then j else next j) := by
  apply Finite.surjective_of_injective
  intro j k eq
  apply Cycle.injective_choice m p
  cases p <;> simpa [next] using congrArg Fin.val eq

private theorem le_D : v ≤ D v m := by
  have h := Nat.mul_le_mul_left v (show 1 ≤ m+1 by omega)
  simpa using h

private theorem sound {t : Trip v m} (ht : t ∈ witness X Y f) (bank : Fin 3) :
    Requested X bank (t bank) := by
  rcases (mem_witness_iff X Y f).mp ht with ⟨i,j,rfl⟩ | ⟨i,rfl⟩ | ⟨h,i,rfl⟩
  · obtain ⟨h0,h1,h2⟩ := cyc_coords i j (Y i)
    have hD := le_D (v := v) (m := m)
    have first := slot_lt i j.val j.isLt
    have second := slot_lt i (if Y i then j else next j).val (if Y i then j else next j).isLt
    fin_cases bank
    · apply Or.inl
      change v ≤ (cyc i j (Y i) 0).val ∧ (cyc i j (Y i) 0).val < 2 * D v m
      rw [h0]
      omega
    · change (cyc i j (Y i) 1).val < 2 * D v m
      rw [h1]
      omega
    · change (cyc i j (Y i) 2).val < 2 * D v m
      rw [h2]
      have bit : (!(Y i)).toNat ≤ 1 := by cases Y i <;> decide
      omega
  · obtain ⟨h0,h1,h2⟩ := pin_coords (m := m) i (X i) (Y i)
    fin_cases bank
    · apply Or.inr
      refine ⟨i, ?_⟩
      cases xi : X i with
      | false => exact Or.inl ⟨rfl, by simpa [xi, pinVal] using h0⟩
      | true => exact Or.inr ⟨rfl, by simpa [xi, pinVal] using h0⟩
    · change (pinTrip (m := m) i (X i) (Y i) 1).val < 2 * D v m
      rw [h1]
      have := front_lt (m := m) i
      omega
    · change (pinTrip (m := m) i (X i) (Y i) 2).val < 2 * D v m
      rw [h2]
      have hslot := slot_lt i 0 (Nat.succ_pos m)
      have bit : (Y i).toNat ≤ 1 := by cases Y i <;> decide
      omega
  · obtain ⟨h0,h1,h2⟩ := clause_coords h i (f h i) (Y i)
    have hlow := low_lt (clauseSlot h) (f h i)
    fin_cases bank
    · apply Or.inl
      change v ≤ (clauseTrip h i (f h i) (Y i) 0).val ∧
        (clauseTrip h i (f h i) (Y i) 0).val < 2 * D v m
      rw [h0]
      refine ⟨?_, by omega⟩
      rw [clause_low]
      omega
    · change (clauseTrip h i (f h i) (Y i) 1).val < 2 * D v m
      rw [h1]
      omega
    · change (clauseTrip h i (f h i) (Y i) 2).val < 2 * D v m
      rw [h2]
      have hslot := slot_lt i (h.val+1) (Nat.succ_lt_succ h.isLt)
      have bit : (Y i).toNat ≤ 1 := by cases Y i <;> decide
      omega

private theorem complete (inj : ∀ h, Function.Injective (f h))
    (bank : Fin 3) (k : Fin (N v m)) (hk : Requested X bank k) :
    ∃ t ∈ witness X Y f, t bank = k := by
  fin_cases bank
  · change (_ ∧ _) ∨ ∃ h, (_ ∧ _) ∨ (_ ∧ _) at hk
    rcases hk with ⟨hle, hq⟩ | ⟨i, hi⟩
    · change k.val < 2 * D v m at hq
      by_cases hD : k.val < D v m
      · obtain ⟨j,i,hji⟩ := low_surj k.val hD
        have nz : j ≠ 0 := by
          rintro rfl
          simp [low] at hji
          have := i.isLt
          omega
        obtain ⟨t,ht,_,h0⟩ := low_cover X Y f inj j i
        exact ⟨t,ht,Fin.ext ((h0 nz).trans hji)⟩
      · obtain ⟨i,j,hij⟩ := slot_surj (k.val-D v m) (by omega : k.val-D v m < D v m)
        refine ⟨cyc i j (Y i), cyc_mem X Y f i j, Fin.ext ?_⟩
        change (cyc i j (Y i) 0).val = k.val
        have := (cyc_coords i j (Y i)).1
        omega
    · refine ⟨pinTrip (m := m) i (X i) (Y i), pin_mem X Y f i, Fin.ext ?_⟩
      rcases hi with ⟨bit,h⟩ | ⟨bit,h⟩ <;>
        simpa [pinVal, bit, ← h] using (pin_coords (m := m) i (X i) (Y i)).1
  · change k.val < 2 * D v m at hk
    by_cases hD : k.val < D v m
    · obtain ⟨j,i,hji⟩ := low_surj k.val hD
      obtain ⟨t,ht,h1,_⟩ := low_cover X Y f inj j i
      exact ⟨t,ht,Fin.ext (h1.trans hji)⟩
    · obtain ⟨i,j,hij⟩ := slot_surj (k.val-D v m) (by omega : k.val-D v m < D v m)
      obtain ⟨a,ha⟩ := stage_surj (m := m) (Y i) j
      refine ⟨cyc i a (Y i), cyc_mem X Y f i a, Fin.ext ?_⟩
      change (cyc i a (Y i) 1).val = k.val
      have h1 := (cyc_coords i a (Y i)).2.1
      change (if Y i then a else next a) = j at ha
      rw [ha] at h1
      omega
  · change k.val < 2 * D v m at hk
    obtain ⟨i,j,hij⟩ := slot_surj (k.val/2) (by omega : k.val/2 < D v m)
    by_cases he : k.val = 2 * slot (m := m) i j.val + (Y i).toNat
    · exact ⟨fill X Y f i j, fill_mem X Y f i j,
        Fin.ext ((fill_third X Y f i j).trans he.symm)⟩
    · refine ⟨cyc i j (Y i), cyc_mem X Y f i j, Fin.ext ?_⟩
      change (cyc i j (Y i) 2).val = k.val
      have h2 := (cyc_coords i j (Y i)).2.2
      rw [h2]
      cases yi : Y i <;> simp [yi] at he ⊢ <;> omega

theorem cover (inj : ∀ h, Function.Injective (f h)) : ∀ bank k,
    Requested X bank k ↔ ∃ t ∈ witness X Y f, t bank = k := by
  intro bank k
  constructor
  · exact complete X Y f inj bank k
  · rintro ⟨t,ht,rfl⟩
    exact sound X Y f ht bank

end PEqualNP.Outside.L_meta_61135.Construction

namespace PEqualNP.Outside.L_meta_61135.Core

open Finset

theorem base_le {v m : Nat} : v ≤ D v m := by
  simpa using (Nat.mul_le_mul_left v (show 1 ≤ m+1 by omega))

theorem sign_eq {v m : Nat} {X : Fin v → Bool} {W : Finset (Trip v m)}
    (cover : Covers X W) {i : Fin v} {z y : Bool}
    (ht : pinTrip (m := m) i z y ∈ W) : z = X i := by
  have qv : v ≤ 2 * D v m := (base_le (v:=v) (m:=m)).trans (by omega)
  have hi := i.isLt
  have req := (cover.2 0 (pinTrip (m := m) i z y 0)).2 ⟨_, ht, rfl⟩
  have hval := (pin_coords (m:=m) i z y).1
  simp only [Requested, Fin.val_zero, ite_true, hval] at req
  rcases req with left | ⟨j, hj⟩
  · unfold Q at left
    cases z <;> simp [pinVal] at left <;> omega
  · have hjlt := j.isLt
    rcases hj with ⟨hj, eq⟩ | ⟨hj, eq⟩
    · cases z with
      | true =>
          simp only [pinVal, ite_true, Q] at eq
          omega
      | false =>
          simp only [pinVal, Bool.false_eq_true, ite_false] at eq
          have he : i = j := Fin.ext eq
          exact (he ▸ hj).symm
    · cases z with
      | false =>
          simp only [pinVal, Bool.false_eq_true, ite_false, Q] at eq
          omega
      | true =>
          simp only [pinVal, ite_true, Q] at eq
          have he : i = j := Fin.ext (by omega)
          exact (he ▸ hj).symm

def Shaped {v m : Nat} (U : Finset (Fin v)) (L : Fin m → Fin v → Bool → Bool)
    (t : Trip v m) : Prop :=
  (∃ i j p, t = cyc i j p) ∨
  (∃ i z y, (i ∈ U → y = z) ∧ t = pinTrip (m := m) i z y) ∨
  (∃ (h : Fin m) (i a : Fin v) (y : Bool),
    Clause.Allowed (fun j => L h j y) i a.val ∧ t = clauseTrip h i a y)

end PEqualNP.Outside.L_meta_61135.Core

namespace PEqualNP.Outside.L_meta_61135.Core

open Finset

noncomputable def Board {v m : Nat} (U : Finset (Fin v)) (L : Fin m → Fin v → Bool → Bool) :
    Finset (Trip v m) :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  Finset.univ.filter (Listed U L)

theorem mem_board {v m : Nat} {U : Finset (Fin v)} {L : Fin m → Fin v → Bool → Bool}
    {t : Trip v m} : t ∈ Board U L ↔ Shaped U L t := by
  unfold Board
  simp only [@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _), Finset.mem_univ, true_and]
  exact listed_iff U L t

def Sat {v m : Nat} (U : Finset (Fin v)) (L : Fin m → Fin v → Bool → Bool)
    (X Y : Fin v → Bool) : Prop :=
  (∀ i ∈ U, Y i = X i) ∧ ∀ h, ∃ i, L h i (Y i) = true

def Solves {v m : Nat} (U : Finset (Fin v)) (L : Fin m → Fin v → Bool → Bool)
    (X Y : Fin v → Bool) (W : Finset (Trip v m)) : Prop :=
  (W ⊆ Board U L ∧ Covers X W) ∧ ∀ i, Y i = true ↔ Reads W i

theorem witness_solves {v m : Nat} {U : Finset (Fin v)} {L : Fin m → Fin v → Bool → Bool}
    {X Y : Fin v → Bool} (pin : ∀ i ∈ U, Y i = X i) {f : Fin m → Fin v → Fin v}
    (inj : ∀ h, Function.Injective (f h))
    (ok : ∀ h i, Clause.Allowed (fun j => L h j (Y j)) i (f h i).val) :
    Solves U L X Y (Construction.witness X Y f) := by
  have covers : Covers X (Construction.witness X Y f) :=
    ⟨Construction.card_witness X Y f, Construction.cover X Y f inj⟩
  refine ⟨⟨?_,covers⟩,?_⟩
  · intro t ht
    apply mem_board.mpr
    rcases (Construction.mem_witness_iff X Y f).mp ht with
      ⟨i,j,rfl⟩ | ⟨i,rfl⟩ | ⟨h,i,rfl⟩
    · exact Or.inl ⟨i,j,Y i,rfl⟩
    · exact Or.inr (Or.inl ⟨i,X i,Y i,pin i,rfl⟩)
    · have allowed :
          Clause.Allowed (fun _ => L h i (Y i)) i (f h i).val := ok h i
      exact Or.inr (Or.inr ⟨h,i,f h i,Y i,allowed,rfl⟩)
  · intro i
    constructor
    · intro hi
      exact ⟨cyc i (0 : Fin (m+1)) (Y i), Construction.cyc_mem X Y f i 0,
        (cyc_coords i (0 : Fin (m+1)) (Y i)).1,
        by rw [(cyc_coords i (0 : Fin (m+1)) (Y i)).2.2,hi]; rfl⟩
    · rintro ⟨t,ht,ha,hc⟩
      have he : t = cyc i (0 : Fin (m+1)) (Y i) :=
        cover_inj covers 0 ht (Construction.cyc_mem X Y f i 0)
          (Fin.ext (ha.trans (cyc_coords i (0 : Fin (m+1)) (Y i)).1.symm))
      rw [he,(cyc_coords i (0 : Fin (m+1)) (Y i)).2.2] at hc
      cases hb : Y i
      · simp only [hb, Bool.not_false, Bool.toNat_true] at hc
        omega
      · rfl

noncomputable def Menu {v m : Nat} (X : Fin v → Bool) (bank : Fin 3) :
    Finset (Fin (N v m)) :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  Finset.univ.filter (fun j =>
    if bank.val = 0 then (v ≤ j.val ∧ j.val < Q v m) ∨
      ∃ h : Fin v, (X h = false ∧ j.val = h.val) ∨ (X h = true ∧ j.val = Q v m+h.val)
    else j.val < Q v m)

theorem mem_menu {v m : Nat} {X : Fin v → Bool} {bank : Fin 3} {j : Fin (N v m)} :
    j ∈ Menu X bank ↔ Requested X bank j := by
  unfold Menu
  simp only [@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _), Finset.mem_univ, true_and]
  by_cases hb : bank.val = 0 <;> simp only [Requested, hb, ite_true, ite_false]

def RawSolves {v m : Nat} (U : Finset (Fin v)) (L : Fin m → Fin v → Bool → Bool)
    (X Y : Fin v → Bool) (W : Finset (Trip v m)) : Prop :=
  (W ⊆ Board U L ∧ W.card ≤ Q v m ∧
    ∀ bank j, j ∈ Menu X bank ↔ ∃ t ∈ W, t bank = j) ∧
    ∀ i, Y i = true ↔ Reads W i

theorem raw_iff {v m : Nat} (U : Finset (Fin v)) (L : Fin m → Fin v → Bool → Bool)
    (X Y : Fin v → Bool) (W : Finset (Trip v m)) :
    RawSolves U L X Y W ↔ Solves U L X Y W := by
  simp only [RawSolves, Solves, Covers, mem_menu]

end PEqualNP.Outside.L_meta_61135.Core

-- The scheduling and gate composition proofs adapt ovolee37’s L-clb-068 from pull request 38901.
-- The schedule here includes the promised constant wires.

namespace PEqualNP.Outside.L_meta_61135.Compiler

open PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity (FanInTwo)
open PEqualNP.MetaComplexity.NestedCover (ReadsBack)

abbrev Sig (v : Nat) := (Fin v → Bool) → Bool

def input {v : Nat} (X : Fin v → Bool) : List Bool := List.ofFn X ++ [false, true]

def Scheduled (v k : Nat) (S : Set (Sig v)) : Prop :=
  ∃ gs : List Gate, gs.length = k ∧ ReadsBack (v+2) ⟨gs,0⟩ ∧ FanInTwo ⟨gs,0⟩ ∧
    ∀ f ∈ S, ∃ i : Nat, i < v+2+k ∧
      ∀ X, ((Circuit.mk gs 0).wires (input X)).getD i false = f X

private theorem wireLength (C : Circuit) (w : List Bool) :
    (C.wires w).length = w.length + C.gates.length := by
  rcases C with ⟨gs, out⟩
  change (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
    w).length = w.length + gs.length
  induction gs generalizing w with
  | nil => simp
  | cons g gs ih =>
    rw [List.foldl_cons, ih]
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega

private theorem restrict {v k : Nat} {S T : Set (Sig v)} (h : Scheduled v k S)
    (sub : T ⊆ S) : Scheduled v k T := by
  obtain ⟨gs, hg, hr, hf, hw⟩ := h
  exact ⟨gs, hg, hr, hf, fun a ha => hw a (sub ha)⟩

private theorem realizeDeps {v k : Nat} {S : Set (Sig v)} {gs : List Gate}
    (hw : ∀ a ∈ S, ∃ i : Nat, i < v+2+k ∧
      ∀ X, ((Circuit.mk gs 0).wires (input X)).getD i false = a X)
    (deps : List (Sig v)) (hdeps : ∀ a ∈ deps, a ∈ S) :
    ∃ is : List Nat, is.length = deps.length ∧ (∀ i ∈ is, i < v+2+k) ∧
      ∀ X : Fin v → Bool,
        is.map (fun i => ((Circuit.mk gs 0).wires (input X)).getD i false) =
          deps.map (fun a => a X) := by
  induction deps with
  | nil => exact ⟨[], rfl, by simp, by simp⟩
  | cons a deps ih =>
    obtain ⟨i, hi, hval⟩ := hw a (hdeps a List.mem_cons_self)
    obtain ⟨is, hlen, hbound, hvals⟩ := ih (fun b hb => hdeps b (List.mem_cons_of_mem a hb))
    refine ⟨i :: is, by simp [hlen], ?_, fun X => ?_⟩
    · intro j hj
      rcases List.mem_cons.mp hj with rfl | hj
      · exact hi
      · exact hbound j hj
    · simp only [List.map_cons, hval X, hvals X]

private theorem push {v k : Nat} {S : Set (Sig v)}
    (h : Scheduled v k S) (op : GateOp) (deps : List (Sig v)) (out : Sig v)
    (hop : op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp))
    (hlen : deps.length ≤ 2) (hdeps : ∀ a ∈ deps, a ∈ S)
    (hval : ∀ X, out X = op.eval (deps.map fun a => a X)) :
    Scheduled v (k + 1) (insert out S) := by
  obtain ⟨gs, hgs, hr, hf, hw⟩ := h
  obtain ⟨is, his, hbound, hvalues⟩ := realizeDeps hw deps hdeps
  let g : Gate := ⟨op, is⟩
  have hlength (X : Fin v → Bool) :
      ((Circuit.mk gs 0).wires (input X)).length = v+2+k := by
    rw [wireLength]
    simp [input, hgs]
  have hsnoc (X : Fin v → Bool) :
      (Circuit.mk (gs ++ [g]) 0).wires (input X) =
        (Circuit.mk gs 0).wires (input X) ++ [out X] := by
    simp only [Circuit.wires, List.foldl_append, List.foldl_cons, List.foldl_nil]
    change (Circuit.mk gs 0).wires (input X) ++
      [op.eval (is.map fun i => ((Circuit.mk gs 0).wires (input X)).getD i false)] =
        (Circuit.mk gs 0).wires (input X) ++ [out X]
    rw [hvalues X, hval X]
  refine ⟨gs ++ [g], by simp [hgs], ?_, ?_, ?_⟩
  · intro j hj i hi
    change j < (gs ++ [g]).length at hj
    change i ∈ ((gs ++ [g]).getD j ⟨GateOp.or, []⟩).inputs at hi
    by_cases earlier : j < gs.length
    · rw [List.getD_append _ _ _ _ earlier] at hi
      exact hr j earlier i hi
    · have heq : j = gs.length := by
        simp only [List.length_append, List.length_singleton] at hj
        omega
      subst j
      rw [List.getD_append_right _ _ _ _ le_rfl] at hi
      have hi' : i ∈ is := by simpa [g] using hi
      simpa [hgs] using hbound i hi'
  · intro g' hg'
    change g' ∈ gs ++ [g] at hg'
    rcases List.mem_append.mp hg' with hg' | hg'
    · exact hf g' hg'
    · have heq : g' = g := List.mem_singleton.mp hg'
      subst g'
      refine ⟨hop, ?_⟩
      change is.length ≤ 2
      simpa only [his] using hlen
  · intro a ha
    rcases Set.mem_insert_iff.mp ha with rfl | ha
    · refine ⟨v+2+k, by omega, fun X => ?_⟩
      rw [hsnoc X, List.getD_append_right _ _ _ _ (by simp [hlength X])]
      simp [hlength X]
    · obtain ⟨i, hi, hval'⟩ := hw a ha
      refine ⟨i, by omega, fun X => ?_⟩
      rw [hsnoc X, List.getD_append _ _ _ _ (by simpa [hlength X] using hi), hval' X]

def Build {v : Nat} (A B : Set (Sig v)) (cost : Nat) : Prop :=
  True ∧ (∀ {k S}, Scheduled v k S → A ⊆ S → ∃ c ≤ cost, Scheduled v (k+c) (S ∪ B))

theorem Build.run {v : Nat} {A B : Set (Sig v)} {b k S} (H : Build A B b)
    (HS : Scheduled v k S) (hA : A ⊆ S) : ∃ c ≤ b, Scheduled v (k+c) (S ∪ B) :=
  H.2 HS hA

theorem idle {v : Nat} {A B : Set (Sig v)} (h : B ⊆ A) : Build A B 0 := by
  refine ⟨trivial, ?_⟩
  intro k S HS hA
  refine ⟨0, Nat.le_refl _, ?_⟩
  simpa [Set.union_eq_left.mpr (h.trans hA)] using HS

theorem relax {v : Nat} {A B C D : Set (Sig v)} {b d : Nat}
    (H : Build A B b) (hA : A ⊆ C) (hB : D ⊆ B) (h : b ≤ d) : Build C D d := by
  refine ⟨trivial, ?_⟩
  intro k S HS hC
  obtain ⟨c, hc, HS'⟩ := H.run HS (hA.trans hC)
  exact ⟨c, hc.trans h, restrict HS' (Set.union_subset_union le_rfl hB)⟩

theorem seq {v : Nat} {A B C : Set (Sig v)} {b c : Nat}
    (H : Build A B b) (J : Build (A ∪ B) C c) : Build A (B ∪ C) (b+c) := by
  refine ⟨trivial, ?_⟩
  intro k S HS hA
  obtain ⟨d, hd, K⟩ := H.run HS hA
  obtain ⟨e, he, K'⟩ := J.run K (Set.union_subset_union hA le_rfl)
  exact ⟨d+e, Nat.add_le_add hd he, by simpa [Nat.add_assoc, Set.union_assoc] using K'⟩

private theorem one {v : Nat} {A : Set (Sig v)} (op : GateOp) (deps : List (Sig v))
    (hop : op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) (hlen : deps.length ≤ 2)
    (hd : ∀ g ∈ deps, g ∈ A) (f : Sig v)
    (hv : ∀ X, f X = op.eval (deps.map fun g => g X)) : Build A {f} 1 := by
  refine ⟨trivial, ?_⟩
  intro k S HS hA
  refine ⟨1, le_rfl, ?_⟩
  have h := push HS op deps f hop hlen (fun g hg => hA (hd g hg)) hv
  rw [Set.insert_eq] at h
  exact restrict h (fun g hg => hg.elim Or.inr Or.inl)

def ban {v : Nat} (f g : Sig v) : Sig v := fun X => f X && g X

def bor {v : Nat} (f g : Sig v) : Sig v := fun X => f X || g X

def bnt {v : Nat} (f : Sig v) : Sig v := fun X => !f X

theorem andG {v : Nat} {A : Set (Sig v)} {f g : Sig v} (hf : f ∈ A) (hg : g ∈ A) :
    Build A {ban f g} 1 :=
  one .and [f, g] (by simp) (by simp) (by simpa using And.intro hf hg) (ban f g)
    (by simp [GateOp.eval, ban])

theorem orG {v : Nat} {A : Set (Sig v)} {f g : Sig v} (hf : f ∈ A) (hg : g ∈ A) :
    Build A {bor f g} 1 :=
  one .or [f, g] (by simp) (by simp) (by simpa using And.intro hf hg) (bor f g)
    (by simp [GateOp.eval, bor])

theorem notG {v : Nat} {A : Set (Sig v)} {f : Sig v} (hf : f ∈ A) :
    Build A {bnt f} 1 :=
  one .not [f] (by simp) (by simp) (by simpa using hf) (bnt f) (by simp [GateOp.eval, bnt])

private theorem listSets {v : Nat} {ι : Type*} {A : Set (Sig v)} (xs : List ι)
    (F : ι → Set (Sig v)) (c : Nat) (H : ∀ a ∈ xs, Build A (F a) c) :
    Build A {f | ∃ a ∈ xs, f ∈ F a} (xs.length * c) := by
  induction xs with
  | nil =>
    exact relax (idle (A := A) (B := ∅) (by simp)) le_rfl (by simp) (by simp)
  | cons a xs ih =>
    have h1 := H a List.mem_cons_self
    have h2 := ih (fun b hb => H b (List.mem_cons_of_mem a hb))
    have h2' := relax h2 (C := A ∪ F a) Set.subset_union_left le_rfl le_rfl
    refine relax (seq h1 h2') le_rfl ?_ ?_
    · rintro f ⟨b, hb, hf⟩
      rcases List.mem_cons.mp hb with rfl | hb
      · exact Or.inl hf
      · exact Or.inr ⟨b, hb, hf⟩
    · simp only [List.length_cons]
      rw [Nat.succ_mul xs.length, Nat.add_comm]

theorem finSets {v k : Nat} {A : Set (Sig v)} (F : Fin k → Set (Sig v)) (c : Nat)
    (H : ∀ i, Build A (F i) c) : Build A (⋃ i, F i) (k * c) := by
  have h := listSets (List.finRange k) F c (fun i _ => H i)
  rw [List.length_finRange] at h
  refine relax h le_rfl ?_ le_rfl
  intro f hf
  obtain ⟨i, hfi⟩ := Set.mem_iUnion.mp hf
  exact ⟨i, List.mem_finRange i, hfi⟩

theorem finG {v k : Nat} {A : Set (Sig v)} (F : Fin k → Sig v) (c : Nat)
    (H : ∀ i, Build A {F i} c) : Build A (Set.range F) (k * c) := by
  refine relax (finSets (fun i => {F i}) c H) le_rfl ?_ le_rfl
  rintro _ ⟨i, rfl⟩
  exact Set.mem_iUnion.mpr ⟨i, rfl⟩

end PEqualNP.Outside.L_meta_61135.Compiler

namespace PEqualNP.Outside.L_meta_61135.Scan

open PEqualNP.Outside.L_meta_61135.Compiler

def prefixSignal {v k : Nat} (L : Fin k → Sig v) : Nat → Sig v
  | 0 => fun _ => false
  | n + 1 => if h : n < k then bor (prefixSignal L n) (L ⟨n,h⟩) else prefixSignal L n

theorem prefix_true {v k : Nat} (L : Fin k → Sig v) (n : Nat) (x : Fin v → Bool) :
    prefixSignal L n x = true ↔ ∃ i : Fin k, i.val < n ∧ L i x = true := by
  induction n with
  | zero => simp [prefixSignal]
  | succ n ih =>
      by_cases hn : n < k
      · rw [prefixSignal, dite_eq_left hn]
        change (prefixSignal L n x || L ⟨n,hn⟩ x) = true ↔ _
        rw [Bool.or_eq_true, ih]
        constructor
        · rintro (⟨i,hi,hit⟩ | hit)
          · exact ⟨i, by omega, hit⟩
          · exact ⟨⟨n,hn⟩, Nat.lt_succ_self _, hit⟩
        · rintro ⟨i,hi,hit⟩
          by_cases before : i.val < n
          · exact Or.inl ⟨i,before,hit⟩
          · have same : i = (⟨n,hn⟩ : Fin k) := by
              apply Fin.ext
              change i.val = n
              omega
            exact Or.inr (same ▸ hit)
      · rw [prefixSignal, dite_eq_right hn, ih]
        constructor
        · rintro ⟨i,hi,hit⟩
          exact ⟨i, by omega, hit⟩
        · rintro ⟨i,_,hit⟩
          exact ⟨i, by have := i.isLt; omega, hit⟩

private def through {v k : Nat} (L : Fin k → Sig v) (n : Nat) : Set (Sig v) :=
  {f | ∃ j : Nat, j ≤ n ∧ f = prefixSignal L j}

private theorem build_through {v k : Nat} (L : Fin k → Sig v) {A : Set (Sig v)}
    (hf : ∀ i, L i ∈ A) (hfalse : (fun _ => false) ∈ A) :
    ∀ n ≤ k, Build A (through L n) n := by
  intro n
  induction n with
  | zero =>
      intro _
      apply idle
      rintro _ ⟨j,hj,rfl⟩
      have jzero : j = 0 := by omega
      simpa [jzero, prefixSignal] using hfalse
  | succ n ih =>
      intro hn
      have hit : n < k := by omega
      have prior : Build A (through L n) n := ih (by omega)
      have inStock : prefixSignal L n ∈ A ∪ through L n := Or.inr ⟨n,le_rfl,rfl⟩
      have nextGate := orG (A := A ∪ through L n) inStock (Or.inl (hf ⟨n,hit⟩))
      have nextEq : prefixSignal L (n+1) = bor (prefixSignal L n) (L ⟨n,hit⟩) := by
        rw [prefixSignal, dite_eq_left hit]
      rw [← nextEq] at nextGate
      refine relax (seq prior nextGate) le_rfl ?_ le_rfl
      rintro _ ⟨j,hj,rfl⟩
      by_cases earlier : j ≤ n
      · exact Or.inl ⟨j,earlier,rfl⟩
      · have last : j = n+1 := by omega
        exact Or.inr (congrArg (prefixSignal L) last)

theorem plan {v k : Nat} (L : Fin k → Sig v) {A : Set (Sig v)}
    (hf : ∀ i, L i ∈ A) (hfalse : (fun _ => false) ∈ A) :
    Build A ({f | ∃ i : Fin k, f = prefixSignal L i.val} ∪
      {f | ∃ i : Fin k, f = bnt (prefixSignal L i.val)}) (2*k) := by
  have positives := build_through L hf hfalse (k-1) (by omega)
  let neg (i : Fin k) : Sig v := bnt (prefixSignal L i.val)
  have negatives : Build (A ∪ through L (k-1)) (Set.range neg) (k*1) := by
    apply finG neg 1
    intro i
    exact notG (Or.inr ⟨i.val, by have := i.isLt; omega, rfl⟩)
  refine relax (seq positives negatives) le_rfl ?_ (by omega)
  rintro _ (⟨i,rfl⟩ | ⟨i,rfl⟩)
  · exact Or.inl ⟨i.val, by have := i.isLt; omega, rfl⟩
  · exact Or.inr ⟨i,rfl⟩

end PEqualNP.Outside.L_meta_61135.Scan

namespace PEqualNP.Outside.L_meta_61135

open PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity (FanInTwo)
open PEqualNP.MetaComplexity.NestedCover (ReadsBack)
open Core

def Admissible (v g : Nat) (C : Circuit) : Prop :=
  FanInTwo C ∧ ReadsBack (v+2) C ∧ C.output < v+2+C.size ∧ C.size ≤ g

def BitCircuit {v : Nat} (f : (Fin v → Bool) → Fin v → Bool) (g : Nat) : Prop :=
  ∃ C, Admissible v g C ∧ ∃ tap : Fin v → Fin (v+2+C.size),
    ∀ X i, (C.wires (Compiler.input X)).getD (tap i).val false = f X i

noncomputable def WireList {v m : Nat} (C : Circuit) (tap : Trip v m → Fin (v+2+C.size))
    (X : Fin v → Bool) : Finset (Trip v m) :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  Finset.univ.filter (fun t => (C.wires (Compiler.input X)).getD (tap t).val false = true)

theorem mem_wireList {v m : Nat} {C : Circuit} {tap : Trip v m → Fin (v+2+C.size)}
    {X : Fin v → Bool} {t : Trip v m} :
    t ∈ WireList C tap X ↔ (C.wires (Compiler.input X)).getD (tap t).val false = true := by
  unfold WireList
  simp only [@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _), Finset.mem_univ, true_and]

def ListCircuit {v m : Nat} (U : Finset (Fin v)) (L : Fin m → Fin v → Bool → Bool)
    (f : (Fin v → Bool) → Fin v → Bool) (g : Nat) : Prop :=
  ∃ C, Admissible v g C ∧ ∃ tap : Trip v m → Fin (v+2+C.size),
    ∀ X, RawSolves U L X (f X) (WireList C tap X)

-- The straight-slot decoder also appears in antunishdPursuit’s hand-back.
theorem lists_to_bits {v m : Nat} {U : Finset (Fin v)} {L : Fin m → Fin v → Bool → Bool}
    {f : (Fin v → Bool) → Fin v → Bool} {g : Nat}
    (h : ListCircuit U L f g) : BitCircuit f g := by
  obtain ⟨C, legal, tap, hw⟩ := h
  refine ⟨C,legal,fun i => tap (cyc i (0 : Fin (m+1)) true), ?_⟩
  intro X i
  have sol := (raw_iff U L X (f X) _).1 (hw X)
  have cs := cycles sol.1.2 sol.2 (by
    intro t ht
    rcases mem_board.mp (sol.1.1 ht) with hc | ⟨j,z,y,_,he⟩ | ⟨h,j,a,y,_,he⟩
    · exact Or.inl hc
    · exact Or.inr (Or.inl ⟨j,z,y,he⟩)
    · exact Or.inr (Or.inr ⟨h,j,a,y,he⟩))
  have selected : f X i = true ↔ cyc i (0 : Fin (m+1)) true ∈ WireList C tap X := by
    constructor
    · intro hi
      simpa only [hi] using cs i 0
    · intro ht
      apply (sol.2 i).2
      exact ⟨_,ht,(cyc_coords i (0 : Fin (m+1)) true).1,by
        rw [(cyc_coords i (0 : Fin (m+1)) true).2.2]; rfl⟩
  exact Bool.eq_iff_iff.mpr (mem_wireList.symm.trans selected.symm)

end PEqualNP.Outside.L_meta_61135

namespace PEqualNP.Outside.L_meta_61135.Inputs

open PEqualNP.CircuitLowerBounds
open Compiler

def raw {v : Nat} (i : Fin v) : Sig v := fun X => X i

def assigned {v : Nat} (f : (Fin v → Bool) → Fin v → Bool) (i : Fin v) : Sig v :=
  fun X => f X i

def constSignal {v : Nat} (b : Bool) : Sig v := fun _ => b

def basis {v : Nat} (f : (Fin v → Bool) → Fin v → Bool) : Set (Sig v) :=
  Set.range raw ∪ (Set.range (assigned f) ∪ Set.range constSignal)

private theorem wire_prefix (C : Circuit) (w : List Bool) {i : Nat} (hi : i < w.length) :
    (C.wires w).getD i false = w.getD i false := by
  rcases C with ⟨gs, out⟩
  unfold Circuit.wires
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.foldl_cons]
    rw [ih]
    · exact List.getD_append _ _ _ _ hi
    · simp only [List.length_append, List.length_singleton]
      omega

theorem seed {v g : Nat} {f : (Fin v → Bool) → Fin v → Bool} {C : Circuit}
    (ok : Admissible v g C) (tap : Fin v → Fin (v+2+C.size))
    (he : ∀ X i, (C.wires (Compiler.input X)).getD (tap i).val false = f X i) :
    Compiler.Scheduled v C.size (basis f) := by
  refine ⟨C.gates, rfl, ok.2.1, ok.1, ?_⟩
  intro s hs
  rcases hs with ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨b, rfl⟩
  · refine ⟨i.val, by have := i.isLt; omega, fun X => ?_⟩
    have before : i.val < (Compiler.input X).length := by
      simp only [Compiler.input, List.length_append, List.length_ofFn]
      have := i.isLt
      omega
    rw [wire_prefix _ _ before]
    change (List.ofFn X ++ [false, true]).getD i.val false = X i
    rw [List.getD_append _ _ _ _ (by simp), List.getD_eq_getElem _ _ (by simp),
      List.getElem_ofFn]
  · exact ⟨(tap i).val, (tap i).isLt, fun X => he X i⟩
  · have bit_lt : b.toNat < 2 := by cases b <;> decide
    refine ⟨v+b.toNat, by omega, fun X => ?_⟩
    have before : v+b.toNat < (Compiler.input X).length := by
      simpa [Compiler.input] using Nat.add_lt_add_left bit_lt v
    rw [wire_prefix _ _ before]
    change (List.ofFn X ++ [false, true]).getD (v+b.toNat) false = b
    rw [List.getD_append_right _ _ _ _ (by simp), List.length_ofFn, Nat.add_sub_cancel_left]
    cases b <;> rfl

end PEqualNP.Outside.L_meta_61135.Inputs

namespace PEqualNP.Outside.L_meta_61135.Model

open Core

variable {v m : Nat} {U : Finset (Fin v)} {L : Fin m → Fin v → Bool → Bool}
variable {f : (Fin v → Bool) → Fin v → Bool}

def lit (L : Fin m → Fin v → Bool → Bool) (f : (Fin v → Bool) → Fin v → Bool)
    (h : Fin m) (i : Fin v) (X : Fin v → Bool) : Bool :=
  L h i (f X i)

noncomputable def loc (hs : ∀ X, Sat U L X (f X)) (X : Fin v → Bool) (h : Fin m) :
    Fin v → Fin v :=
  Clause.loc ((hs X).2 h)

noncomputable def selected (hs : ∀ X, Sat U L X (f X)) (X : Fin v → Bool) :
    Finset (Trip v m) :=
  Construction.witness X (f X) (loc hs X)

theorem selected_solves (hs : ∀ X, Sat U L X (f X)) (X : Fin v → Bool) :
    Solves U L X (f X) (selected hs X) :=
  witness_solves (hs X).1 (fun h => Clause.loc_injective ((hs X).2 h))
    (fun h i => Clause.loc_allowed ((hs X).2 h) i)

theorem mem_cycle (hs : ∀ X, Sat U L X (f X)) (X : Fin v → Bool)
    (i : Fin v) (j : Fin (m+1)) (p : Bool) :
    cyc i j p ∈ selected hs X ↔ p = f X i := by
  constructor
  · intro ht
    have eq := cover_inj (selected_solves hs X).1.2 0 ht
      (Construction.cyc_mem X (f X) (loc hs X) i j)
      (Fin.ext ((cyc_coords i j p).1.trans (cyc_coords i j (f X i)).1.symm))
    have hc := congrArg (fun t : Trip v m => (t 2).val) eq
    rw [(cyc_coords i j p).2.2,(cyc_coords i j (f X i)).2.2] at hc
    have hn := (bank2_eq j.isLt j.isLt hc).2.2
    cases p <;> cases hb : f X i <;> simp only [hb, Bool.not_true, Bool.not_false, Bool.false_eq_true, Bool.true_eq_false] at hn ⊢
  · intro h
    simpa only [h,selected] using Construction.cyc_mem X (f X) (loc hs X) i j

theorem mem_pin (hs : ∀ X, Sat U L X (f X)) (X : Fin v → Bool)
    (i : Fin v) (z y : Bool) :
    pinTrip (m:=m) i z y ∈ selected hs X ↔ z = X i ∧ y = f X i := by
  constructor
  · intro ht
    have cov := (selected_solves hs X).1.2
    have hz := sign_eq cov ht
    have eq := cover_inj cov 1 ht (Construction.pin_mem X (f X) (loc hs X) i)
      (Fin.ext ((pin_coords (m:=m) i z y).2.1.trans (pin_coords (m:=m) i (X i) (f X i)).2.1.symm))
    have hc := congrArg (fun t : Trip v m => (t 2).val) eq
    rw [(pin_coords (m:=m) i z y).2.2,(pin_coords (m:=m) i (X i) (f X i)).2.2] at hc
    exact ⟨hz, (bank2_eq (Nat.succ_pos m) (Nat.succ_pos m) hc).2.2⟩
  · rintro ⟨hz,hy⟩
    simpa only [hz,hy,selected] using Construction.pin_mem X (f X) (loc hs X) i

theorem mem_clause (hs : ∀ X, Sat U L X (f X)) (X : Fin v → Bool)
    (h : Fin m) (i a : Fin v) (y : Bool) :
    clauseTrip h i a y ∈ selected hs X ↔ y = f X i ∧ a = loc hs X h i := by
  constructor
  · intro ht
    have cov := (selected_solves hs X).1.2
    by_cases hy : y = f X i
    · have other := Construction.clause_mem X (f X) (loc hs X) h i
      have eq := cover_inj cov 2 ht other (Fin.ext (by
        rw [(clause_coords h i a y).2.2,(clause_coords h i (loc hs X h i) (f X i)).2.2,hy]))
      have hc := congrArg (fun t : Trip v m => (t 0).val) eq
      rw [(clause_coords h i a y).1,(clause_coords h i (loc hs X h i) (f X i)).1] at hc
      exact ⟨hy,(low_inj hc).2⟩
    · have opp : y = !(f X i) := by cases y <;> cases hf : f X i <;> simp_all
      have other := Construction.cyc_mem X (f X) (loc hs X) i (clauseSlot h)
      have eq := cover_inj cov 2 ht other (Fin.ext (by
        rw [(clause_coords h i a y).2.2,(cyc_coords i (clauseSlot h) (f X i)).2.2,opp]
        rfl))
      have hc := congrArg (fun t : Trip v m => (t 0).val) eq
      rw [(clause_coords h i a y).1,(cyc_coords i (clauseSlot h) (f X i)).1] at hc
      have hlow := low_lt (clauseSlot h) a
      omega
  · rintro ⟨hy,ha⟩
    simpa only [ha,hy,selected] using Construction.clause_mem X (f X) (loc hs X) h i

noncomputable def flag (hs : ∀ X, Sat U L X (f X)) (t : Trip v m) (X : Fin v → Bool) : Bool :=
  @decide (t ∈ selected hs X) (Classical.propDecidable _)

theorem flag_true (hs : ∀ X, Sat U L X (f X)) (t : Trip v m) (X : Fin v → Bool) :
    flag hs t X = true ↔ t ∈ selected hs X := by
  unfold flag
  exact @decide_eq_true_iff _ (Classical.propDecidable _)

end PEqualNP.Outside.L_meta_61135.Model

namespace PEqualNP.Outside.L_meta_61135.Tap

open PEqualNP.Outside.L_meta_61135.Compiler
open PEqualNP.Outside.L_meta_61135.Core

def sel {v : Nat} (u : Sig v) (b : Bool) : Sig v := if b then u else bnt u

private theorem sel_true {v : Nat} (u : Sig v) (b : Bool) (X : Fin v → Bool) :
    sel u b X = true ↔ b = u X := by
  cases b <;> cases hu : u X <;> simp [sel,bnt,hu]

private theorem eq_bool {a b : Bool} (h : a = true ↔ b = true) : a = b := by
  cases a <;> cases b <;> simp_all

private theorem pref_neg_true {v k : Nat} (L : Fin k → Sig v) (n : Nat) (X : Fin v → Bool) :
    bnt (Scan.prefixSignal L n) X = true ↔ ∀ i : Fin k, i.val < n → L i X = false := by
  change (!Scan.prefixSignal L n X) = true ↔ _
  rw [Bool.not_eq_true']
  constructor
  · intro hf i hi
    cases hit : L i X with
    | false => rfl
    | true =>
        have ht := (Scan.prefix_true L n X).mpr ⟨i,hi,hit⟩
        rw [hf] at ht
        contradiction
  · intro hf
    cases hp : Scan.prefixSignal L n X with
    | false => rfl
    | true =>
        obtain ⟨i,hi,hit⟩ := (Scan.prefix_true L n X).mp hp
        rw [hf i hi] at hit
        contradiction

private theorem position_iff {v : Nat} {a b : Fin v} {r : Nat} (ha : a.val = r) :
    a = b ↔ b.val = r := by
  constructor
  · rintro rfl
    exact ha
  · intro hb
    exact Fin.ext (ha.trans hb.symm)

private theorem idle_two {v : Nat} {A : Set (Sig v)} {u : Sig v} (hu : u ∈ A) :
    Build A {u} 2 :=
  relax (idle (Set.singleton_subset_iff.mpr hu)) le_rfl le_rfl (by decide)

private theorem and_two {v : Nat} {A : Set (Sig v)} {u w : Sig v}
    (hu : u ∈ A) (hw : w ∈ A) : Build A {ban u w} 2 :=
  relax (andG hu hw) le_rfl le_rfl (by decide)

private theorem and_three {v : Nat} {A : Set (Sig v)} {u w z : Sig v}
    (hu : u ∈ A) (hw : w ∈ A) (hz : z ∈ A) : Build A {ban u (ban w z)} 2 := by
  have inner := andG hw hz
  have outer := andG (A := A ∪ {ban w z}) (Or.inl hu) (Or.inr rfl)
  exact relax (seq inner outer) le_rfl (Set.singleton_subset_iff.mpr (Or.inr rfl)) le_rfl

variable {v m : Nat} {U : Finset (Fin v)} {L : Fin m → Fin v → Bool → Bool}
variable {f : (Fin v → Bool) → Fin v → Bool}

private theorem clause_flag (hs : ∀ X, Sat U L X (f X))
    (h : Fin m) (i a : Fin v) (y : Bool) (guard : Sig v)
    (ok : ∀ X, a = Model.loc hs X h i ↔ guard X = true) :
    Model.flag hs (clauseTrip h i a y) = ban (sel (fun X => f X i) y) guard := by
  funext X
  apply eq_bool
  simp only [Model.flag_true, Model.mem_clause, ban, Bool.and_eq_true, sel_true, ok]

theorem one (hs : ∀ X, Sat U L X (f X)) {A : Set (Sig v)}
    (hx : ∀ (i : Fin v) b, sel (fun X => X i) b ∈ A)
    (hy : ∀ (i : Fin v) b, sel (fun X => f X i) b ∈ A)
    (hp : ∀ (h : Fin m) (i : Fin v), Scan.prefixSignal (Model.lit L f h) i.val ∈ A)
    (hnp : ∀ (h : Fin m) (i : Fin v), bnt (Scan.prefixSignal (Model.lit L f h) i.val) ∈ A)
    (hl : ∀ (h : Fin m) (i : Fin v) b, sel (Model.lit L f h i) b ∈ A)
    (t : Trip v m) (ht : t ∈ Board U L) : Build A {Model.flag hs t} 2 := by
  rcases mem_board.mp ht with ⟨i,j,p,rfl⟩ | ⟨i,z,y,_,rfl⟩ | ⟨h,i,a,y,allowed,rfl⟩
  · have he : Model.flag hs (cyc i j p) = sel (fun X => f X i) p := by
      funext X
      apply eq_bool
      rw [Model.flag_true, Model.mem_cycle, sel_true]
    rw [he]
    exact idle_two (hy i p)
  · have he : Model.flag hs (pinTrip (m := m) i z y) =
        ban (sel (fun X => X i) z) (sel (fun X => f X i) y) := by
      funext X
      apply eq_bool
      simp only [Model.flag_true, Model.mem_pin, ban, Bool.and_eq_true, sel_true]
    rw [he]
    exact and_two (hx i z) (hy i y)
  · let p := Scan.prefixSignal (Model.lit L f h) i.val
    let u := Model.lit L f h i
    rcases allowed with ⟨atRoot,_⟩ | ⟨_,atNext,_⟩ | ⟨positive,atSelf⟩
    · have hguard : ∀ X, a = Model.loc hs X h i ↔ ban (bnt p) u X = true := by
        intro X
        rw [position_iff atRoot, Model.loc, Clause.loc_zero_iff]
        simp only [ban, Bool.and_eq_true, p, pref_neg_true, u, Model.lit]
      rw [clause_flag hs h i a y _ hguard]
      exact and_three (hy i y) (hnp h i) (hl h i true)
    · have hguard : ∀ X, a = Model.loc hs X h i ↔ ban (bnt p) (bnt u) X = true := by
        intro X
        rw [position_iff atNext, Model.loc, Clause.loc_succ_iff]
        simp only [ban, Bool.and_eq_true, p, pref_neg_true]
        simp only [u, bnt, Bool.not_eq_true', Model.lit]
      rw [clause_flag hs h i a y _ hguard]
      exact and_three (hy i y) (hnp h i) (hl h i false)
    · have hguard : ∀ X, a = Model.loc hs X h i ↔ p X = true := by
        intro X
        rw [position_iff atSelf, Model.loc, Clause.loc_self_iff _ _ positive]
        exact (Scan.prefix_true (Model.lit L f h) i.val X).symm
      rw [clause_flag hs h i a y _ hguard]
      exact and_two (hy i y) (hp h i)

end PEqualNP.Outside.L_meta_61135.Tap

namespace PEqualNP.Outside.L_meta_61135.Plan

open Compiler Inputs Core

variable {v m : Nat}
variable (f : (Fin v → Bool) → Fin v → Bool)

def signs : Set (Sig v) :=
  Set.range (fun i => bnt (raw i)) ∪ Set.range (fun i => bnt (assigned f i))

def withSigns : Set (Sig v) := basis f ∪ signs f

theorem signsPlan : Build (basis f) (signs f) (2*v) := by
  have a := finG (fun i : Fin v => bnt (raw i)) 1
    (fun i => notG (A := basis f) (Or.inl ⟨i,rfl⟩))
  have b := finG (fun i : Fin v => bnt (assigned f i)) 1
    (fun i => notG (A := basis f ∪ Set.range (fun i => bnt (raw i)))
      (Or.inl (Or.inr (Or.inl ⟨i,rfl⟩))))
  exact relax (seq a b) le_rfl le_rfl (by omega)

theorem raw_sign (i : Fin v) (b : Bool) : Tap.sel (raw i) b ∈ withSigns f := by
  cases b
  · exact Or.inr (Or.inl ⟨i,rfl⟩)
  · exact Or.inl (Or.inl ⟨i,rfl⟩)

theorem assigned_sign (i : Fin v) (b : Bool) : Tap.sel (assigned f i) b ∈ withSigns f := by
  cases b
  · exact Or.inr (Or.inr ⟨i,rfl⟩)
  · exact Or.inl (Or.inr (Or.inl ⟨i,rfl⟩))

theorem constant_mem (b : Bool) : constSignal (v:=v) b ∈ withSigns f :=
  Or.inl (Or.inr (Or.inr ⟨b,rfl⟩))

theorem constant_sign (a b : Bool) : Tap.sel (constSignal a) b ∈ withSigns f := by
  cases b
  · exact constant_mem f (!a)
  · exact constant_mem f a

theorem lit_sign (L : Fin m → Fin v → Bool → Bool) (h : Fin m) (i : Fin v) (b : Bool) :
    Tap.sel (Model.lit L f h i) b ∈ withSigns f := by
  cases lo : L h i false <;> cases hi : L h i true
  · have eq : Model.lit L f h i = constSignal false := by
      funext X
      cases eqX : f X i <;> simp [Model.lit,constSignal,eqX,lo,hi]
    rw [eq]
    exact constant_sign f false b
  · have eq : Model.lit L f h i = assigned f i := by
      funext X
      cases eqX : f X i <;> simp [Model.lit,assigned,eqX,lo,hi]
    rw [eq]
    exact assigned_sign f i b
  · have eq : Model.lit L f h i = bnt (assigned f i) := by
      funext X
      cases eqX : f X i <;> simp [Model.lit,bnt,assigned,eqX,lo,hi]
    rw [eq]
    cases b
    · have double : Tap.sel (bnt (assigned f i)) false = assigned f i := by
        funext X
        simp [Tap.sel,bnt]
      rw [double]
      exact assigned_sign f i true
    · exact assigned_sign f i false
  · have eq : Model.lit L f h i = constSignal true := by
      funext X
      cases eqX : f X i <;> simp [Model.lit,constSignal,eqX,lo,hi]
    rw [eq]
    exact constant_sign f true b

def perClause (L : Fin m → Fin v → Bool → Bool) (h : Fin m) : Set (Sig v) :=
  {s | ∃ i : Fin v, s = Scan.prefixSignal (Model.lit L f h) i.val} ∪
  {s | ∃ i : Fin v, s = bnt (Scan.prefixSignal (Model.lit L f h) i.val)}

def scans (L : Fin m → Fin v → Bool → Bool) : Set (Sig v) := ⋃ h, perClause f L h

theorem scanPlan (L : Fin m → Fin v → Bool → Bool) :
    Build (withSigns f) (scans f L) (m*(2*v)) :=
  finSets (perClause f L) (2*v) (fun h =>
    Scan.plan (Model.lit L f h) (fun i => lit_sign f L h i true) (constant_mem f false))

variable {U : Finset (Fin v)} {L : Fin m → Fin v → Bool → Bool}

def flags (hs : ∀ X, Sat U L X (f X)) : Set (Sig v) :=
  {s | ∃ t ∈ Board U L, s = Model.flag hs t}

theorem flagsPlan (hs : ∀ X, Sat U L X (f X)) :
    Build (withSigns f ∪ scans f L) (flags f hs) ((Board U L).card*2) := by
  classical
  let A := withSigns f ∪ scans f L
  let S := {t : Trip v m // t ∈ Board U L}
  let enum : Fin (Fintype.card S) ≃ S := (Fintype.equivFin S).symm
  let output (i : Fin (Fintype.card S)) := Model.flag hs (enum i).val
  have hOne (i : Fin (Fintype.card S)) : Build A {output i} 2 := by
    apply Tap.one hs (A := A) ?_ ?_ ?_ ?_ ?_ (enum i).val (enum i).property
    · intro j b
      exact Or.inl (raw_sign f j b)
    · intro j b
      exact Or.inl (assigned_sign f j b)
    · intro h j
      exact Or.inr (Set.mem_iUnion.mpr ⟨h, Or.inl ⟨j,rfl⟩⟩)
    · intro h j
      exact Or.inr (Set.mem_iUnion.mpr ⟨h, Or.inr ⟨j,rfl⟩⟩)
    · intro h j b
      exact Or.inl (lit_sign f L h j b)
  refine relax (finG output 2 hOne) le_rfl ?_ ?_
  · rintro _ ⟨t,ht,rfl⟩
    obtain ⟨i,hi⟩ := enum.surjective ⟨t,ht⟩
    exact ⟨i,by simp only [output,hi]⟩
  · change Fintype.card {t : Trip v m // t ∈ Board U L}*2 ≤ _
    rw [Fintype.card_coe]

theorem full (hv : 0 < v) (hs : ∀ X, Sat U L X (f X)) :
    Build (basis f) (flags f hs) (32*(D v m+1)) := by
  have prebuilt :=  seq (signsPlan f) (scanPlan f L)
  have last := relax (flagsPlan f hs)
    (show withSigns f ∪ scans f L ⊆ basis f ∪ (signs f ∪ scans f L) by
      rw [withSigns,Set.union_assoc]) le_rfl le_rfl
  refine relax (seq prebuilt last) le_rfl Set.subset_union_right ?_
  have bd := Budget.card_bound v m hv U L
  change (Board U L).card ≤ 6*D v m at bd
  have costs : 2*v + m*(2*v) = 2*D v m := by unfold D; ring
  rw [costs]
  omega

end PEqualNP.Outside.L_meta_61135.Plan

namespace PEqualNP.Outside.L_meta_61135

open PEqualNP.CircuitLowerBounds
open Core

theorem bits_to_lists {v m : Nat} {U : Finset (Fin v)} {L : Fin m → Fin v → Bool → Bool}
    {f : (Fin v → Bool) → Fin v → Bool} {g : Nat} (hv : 0 < v)
    (hs : ∀ X, Sat U L X (f X)) (h : BitCircuit f g) :
    ListCircuit U L f (g+32*(D v m+1)) := by
  classical
  obtain ⟨C,ok,tap,he⟩ := h
  have seeded := Inputs.seed ok tap he
  obtain ⟨cost,hcost,gs,hgs,back,fan,signals⟩ := (Plan.full f hv hs).run seeded le_rfl
  let C' : Circuit := ⟨gs,0⟩
  have hsize : C'.size = C.size + cost := hgs
  have ad : Admissible v (g+32*(D v m+1)) C' := by
    have hg := ok.2.2.2
    refine ⟨fan,back,?_,?_⟩
    · change 0 < v+2+C'.size
      omega
    · omega
  have representative (t : Trip v m) : ∃ w : Fin (v+2+C'.size),
      ∀ X, (C'.wires (Compiler.input X)).getD w.val false = Model.flag hs t X := by
    by_cases ht : t ∈ Board U L
    · obtain ⟨i,hi,correct⟩ := signals (Model.flag hs t) (Or.inr ⟨t,ht,rfl⟩)
      exact ⟨⟨i,by omega⟩,correct⟩
    · have const : Inputs.constSignal (v := v) false ∈ Inputs.basis f := Or.inr (Or.inr ⟨false,rfl⟩)
      obtain ⟨i,hi,correct⟩ := signals _ (Or.inl const)
      refine ⟨⟨i,by omega⟩,fun X => (correct X).trans ?_⟩
      change false = Model.flag hs t X
      cases hval : Model.flag hs t X
      · rfl
      · exfalso
        exact ht ((Model.selected_solves hs X).1.1 ((Model.flag_true hs t X).mp hval))
  choose wires hw using representative
  refine ⟨C',ad,wires,fun X => (raw_iff U L X (f X) _).2 ?_⟩
  have eq : WireList C' wires X = Model.selected hs X := by
    ext t
    rw [mem_wireList,hw t X,Model.flag_true]
  rw [eq]
  exact Model.selected_solves hs X

end PEqualNP.Outside.L_meta_61135

theorem PEqualNP.Outside.L_meta_61135 :
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  ∀ (v m : Nat), 0 < v → ∀ (U : Finset (Fin v)) (L : Fin m → Fin v → Bool → Bool),
    let D := v*(m+1)
    let q := 2*D
    let N := q+v
    let s := fun (i : Fin v) (j : Nat) => i.val*(m+1)+j
    let F := Finset.univ.filter (fun t : Fin 3 → Fin N =>
      let a := (t 0).val
      let b := (t 1).val
      let c := (t 2).val
      (∃ i : Fin v, ∃ j : Fin (m+1), a = D+s i j.val ∧
        ((b = a ∧ c = 2*s i j.val) ∨
         (b = D+s i ((j.val+1)%(m+1)) ∧ c = 2*s i j.val+1))) ∨
      (∃ i : Fin v, ∃ z : Bool, ∃ y : Bool, a = (if z then q+i.val else i.val) ∧
        b = i.val ∧ c = 2*s i 0+y.toNat ∧ (i ∈ U → y = z)) ∨
      (∃ h : Fin m, ∃ i : Fin v, ∃ y : Bool, c = 2*s i (h.val+1)+y.toNat ∧ b = a ∧
        ((a = v+h.val*v ∧ L h i y = true) ∨
         (i.val+1 < v ∧ a = v+h.val*v+i.val+1 ∧ L h i y = false) ∨
         (0 < i.val ∧ a = v+h.val*v+i.val))))
    let pin := fun (X : Fin v → Bool) (i : Fin 3) =>
      Finset.univ.filter (fun j : Fin N =>
        if i.val = 0 then (v ≤ j.val ∧ j.val < q) ∨
          ∃ h : Fin v, (X h = false ∧ j.val = h.val) ∨ (X h = true ∧ j.val = q+h.val)
        else j.val < q)
    let explains := fun (X : Fin v → Bool) (W : Finset (Fin 3 → Fin N)) =>
      W ⊆ F ∧ W.card ≤ q ∧ ∀ i j, j ∈ pin X i ↔ ∃ t ∈ W, t i = j
    let reads := fun (W : Finset (Fin 3 → Fin N)) (i : Fin v) =>
      ∃ t ∈ W, (t 0).val = D+s i 0 ∧ (t 2).val = 2*s i 0
    let sat := fun (X Y : Fin v → Bool) =>
      (∀ i ∈ U, Y i = X i) ∧ ∀ h, ∃ i, L h i (Y i) = true
    let b := v+2
    let z := fun (X : Fin v → Bool) => List.ofFn X ++ [false,true]
    let admissible := fun (g : Nat) (C : PEqualNP.CircuitLowerBounds.Circuit) =>
      PEqualNP.MetaComplexity.FanInTwo C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack b C ∧
        C.output < b+C.size ∧ C.size ≤ g
    ∀ f : (Fin v → Bool) → Fin v → Bool, (∀ X, sat X (f X)) →
      let bits := fun g => ∃ C, admissible g C ∧ ∃ tap : Fin v → Fin (b+C.size),
        ∀ X i, (C.wires (z X)).getD (tap i).val false = f X i
      let lists := fun g => ∃ C, admissible g C ∧
        ∃ tap : (Fin 3 → Fin N) → Fin (b+C.size), ∀ X,
          let W := Finset.univ.filter (fun t => (C.wires (z X)).getD (tap t).val false = true)
          explains X W ∧ ∀ i, f X i = true ↔ reads W i
      ∀ g, (lists g → bits g) ∧ (bits g → lists (g+32*(D+1))) := by
  intro v m hv U L
  dsimp only
  intro f hs
  intro g
  exact ⟨PEqualNP.Outside.L_meta_61135.lists_to_bits,
    PEqualNP.Outside.L_meta_61135.bits_to_lists hv hs⟩
