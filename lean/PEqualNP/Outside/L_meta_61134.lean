import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_61134.Budget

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

end PEqualNP.Outside.L_meta_61134.Budget

namespace PEqualNP.Outside.L_meta_61134.Cycle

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

end PEqualNP.Outside.L_meta_61134.Cycle

namespace PEqualNP.Outside.L_meta_61134.Clause

def Allowed {v : Nat} (l : Fin v → Bool) (i : Fin v) (a : Nat) : Prop :=
  (a = 0 ∧ l i = true) ∨
    (i.val + 1 < v ∧ a = i.val + 1 ∧ l i = false) ∨
    (0 < i.val ∧ a = i.val)

private theorem true_of_zero {v : Nat} {l : Fin v → Bool} {i : Fin v}
    (allow : Allowed l i 0) : l i = true := by
  rcases allow with root | next | stay
  · exact root.2
  · have := next.2.1
    omega
  · have := stay.1
    have := stay.2
    omega

theorem satisfies {v : Nat} (hv : 0 < v) (l : Fin v → Bool) (f : Fin v → Fin v)
    (inj : Function.Injective f) (ok : ∀ i, Allowed l i (f i).val) :
    ∃ i, l i = true := by
  obtain ⟨i, hi⟩ := Finite.surjective_of_injective inj ⟨0, hv⟩
  exact ⟨i, true_of_zero (by simpa only [hi] using ok i)⟩

/-- Before the preimage of zero, staying would collide with the preceding shift. -/
private theorem before_pivot {v : Nat} {l : Fin v → Bool} {f : Fin v → Fin v}
    (inj : Function.Injective f) (ok : ∀ i, Allowed l i (f i).val)
    {p : Fin v} (hp : (f p).val = 0) (i : Fin v) (hi : i.val < p.val) :
    (f i).val = i.val + 1 ∧ l i = false := by
  suffices ∀ k (hk : k < v), k < p.val →
      (f ⟨k, hk⟩).val = k + 1 ∧ l ⟨k, hk⟩ = false from this i.val i.isLt hi
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
      intro hk hkp
      rcases ok ⟨k, hk⟩ with root | next | stay
      · have same : (⟨k, hk⟩ : Fin v) = p := inj (Fin.ext (root.1.trans hp.symm))
        have eq : k = p.val := congrArg Fin.val same
        omega
      · exact next.2
      · have positive : 0 < k := stay.1
        have hpred : k - 1 < v := by omega
        obtain ⟨shift, _⟩ := ih (k - 1) (by omega) hpred (by omega)
        have hval : (f ⟨k - 1, hpred⟩).val = (f ⟨k, hk⟩).val := by
          have current : (f ⟨k, hk⟩).val = k := stay.2
          omega
        have eq : k - 1 = k := congrArg Fin.val (inj (Fin.ext hval))
        omega

/-- After the preimage of zero, surjectivity forces every index to stay. -/
private theorem after_pivot {v : Nat} {l : Fin v → Bool} {f : Fin v → Fin v}
    (inj : Function.Injective f) (ok : ∀ i, Allowed l i (f i).val)
    {p : Fin v} (hp : (f p).val = 0) (i : Fin v) (hi : p.val < i.val) :
    (f i).val = i.val := by
  suffices ∀ k (hk : k < v), p.val < k → (f ⟨k, hk⟩).val = k from
    this i.val i.isLt hi
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
      intro hk hpk
      obtain ⟨j, hj⟩ := Finite.surjective_of_injective inj ⟨k, hk⟩
      have value : (f j).val = k := congrArg Fin.val hj
      rcases ok j with root | next | stay
      · have := root.1
        omega
      · have step : j.val + 1 = k := next.2.1.symm.trans value
        by_cases atPivot : j.val = p.val
        · have same : j = p := Fin.ext atPivot
          rw [same, hp] at value
          omega
        · have fixed := ih j.val (by omega) j.isLt (by omega)
          change (f j).val = j.val at fixed
          omega
      · have same : j = ⟨k, hk⟩ := Fin.ext (stay.2.symm.trans value)
        simpa only [same] using value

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

theorem exists_unique {v : Nat} (hv : 0 < v) (l : Fin v → Bool)
    (hl : ∃ i, l i = true) :
    ∃! f : Fin v → Fin v, Function.Injective f ∧ ∀ i, Allowed l i (f i).val := by
  classical
  have hasTrue : ∃ k : Nat, ∃ j : Fin v, j.val = k ∧ l j = true := by
    obtain ⟨i, hi⟩ := hl
    exact ⟨i.val, i, rfl, hi⟩
  obtain ⟨p, hpval, hptrue⟩ := Nat.find_spec hasTrue
  have earlier : ∀ i : Fin v, i.val < p.val → l i = false := by
    intro i hi
    cases hbit : l i with
    | false => rfl
    | true =>
        exact (Nat.find_min hasTrue (hpval ▸ hi) ⟨i, rfl, hbit⟩).elim
  refine ⟨place p, ⟨place_injective p, ?_⟩, ?_⟩
  · intro i
    by_cases before : i.val < p.val
    · exact Or.inr (Or.inl ⟨by omega, by simp [place, before], earlier i before⟩)
    · by_cases atPivot : i.val = p.val
      · have same : i = p := Fin.ext atPivot
        exact Or.inl ⟨by simp [place, atPivot], same ▸ hptrue⟩
      · exact Or.inr (Or.inr ⟨by omega, by simp [place, before, atPivot]⟩)
  · rintro f ⟨inj, ok⟩
    obtain ⟨q, hq⟩ := Finite.surjective_of_injective inj ⟨0, hv⟩
    have zero : (f q).val = 0 := congrArg Fin.val hq
    have qtrue : l q = true := true_of_zero (by simpa only [zero] using ok q)
    have p_le_q : p.val ≤ q.val := by
      by_contra! h
      simpa only [qtrue, Bool.true_eq_false] using earlier q h
    have q_le_p : q.val ≤ p.val := by
      by_contra! h
      simpa only [hptrue, Bool.true_eq_false] using (before_pivot inj ok zero p h).2
    have same : q = p := Fin.ext (by omega)
    subst q
    funext i
    apply Fin.ext
    by_cases before : i.val < p.val
    · simpa [place, before] using (before_pivot inj ok zero i before).1
    · by_cases atPivot : i.val = p.val
      · have same : i = p := Fin.ext atPivot
        subst i
        simpa [place] using zero
      · simpa [place, before, atPivot] using
          after_pivot inj ok zero i (by omega)

end PEqualNP.Outside.L_meta_61134.Clause

namespace PEqualNP.Outside.L_meta_61134.Core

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

end PEqualNP.Outside.L_meta_61134.Core

namespace PEqualNP.Outside.L_meta_61134.Core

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

end PEqualNP.Outside.L_meta_61134.Core

namespace PEqualNP.Outside.L_meta_61134.Core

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

theorem cover_card {v m : Nat} {X : Fin v → Bool} {W : Finset (Trip v m)}
    (h : Covers X W) : W.card = Q v m := by
  exact le_antisymm h.1 ((cover_image_card_lower h 0).trans Finset.card_image_le)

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

end PEqualNP.Outside.L_meta_61134.Core

namespace PEqualNP.Outside.L_meta_61134.Construction

open PEqualNP.Outside.L_meta_61134.Core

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

end PEqualNP.Outside.L_meta_61134.Construction

namespace PEqualNP.Outside.L_meta_61134.Core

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

theorem leftover {v m : Nat} {X Y : Fin v → Bool} {W : Finset (Trip v m)}
    {U : Finset (Fin v)} {L : Fin m → Fin v → Bool → Bool}
    (cover : Covers X W) (separate : Set.InjOn (fun t : Trip v m => t 0) W)
    (cycs : ∀ (i : Fin v) (j : Fin (m+1)), cyc i j (Y i) ∈ W)
    (shape : ∀ t ∈ W, Shaped U L t)
    (i : Fin v) (j : Fin (m+1)) :
    (j.val = 0 ∧ (i ∈ U → Y i = X i) ∧ pinTrip (m := m) i (X i) (Y i) ∈ W) ∨
    ∃ (h : Fin m) (a : Fin v), j.val = h.val+1 ∧
      Clause.Allowed (fun l => L h l (Y i)) i a.val ∧ clauseTrip h i a (Y i) ∈ W := by
  let key := 2*slot (m := m) i j.val+(Y i).toNat
  have hbit : (Y i).toNat ≤ 1 := by cases Y i <;> decide
  have hkey : key < Q v m := by
    unfold key Q
    have := slot_lt i j.val j.isLt
    omega
  let wire : Fin (N v m) := ⟨key,by unfold N; omega⟩
  have req : Requested X 2 wire := by simp [Requested, wire, hkey]
  obtain ⟨t, ht, he⟩ := (cover.2 2 wire).1 req
  have htval : (t 2).val = key := congrArg Fin.val he
  rcases shape t ht with ⟨i',j',p,rfl⟩ | ⟨i',z,y,hpin,rfl⟩ | ⟨h,i',a,y,hcl,rfl⟩
  · rw [(cyc_coords i' j' p).2.2] at htval
    obtain ⟨hi,hj,hp⟩ := bank2_eq j'.isLt j.isLt htval
    have hje : j' = j := Fin.ext hj
    subst i'
    subst j'
    have hsame : cyc i j p = cyc i j (Y i) :=
      separate ht (cycs i j) (Fin.ext
        ((cyc_coords i j p).1.trans (cyc_coords i j (Y i)).1.symm))
    have hout := congrArg (fun t : Trip v m => (t 2).val) hsame
    rw [(cyc_coords i j p).2.2,(cyc_coords i j (Y i)).2.2] at hout
    have hb := (bank2_eq j.isLt j.isLt hout).2.2
    rw [hp] at hb
    cases eqBit : Y i <;> simp only [eqBit, Bool.not_false, Bool.not_true, Bool.false_eq_true, Bool.true_eq_false] at hb
  · rw [(pin_coords (m:=m) i' z y).2.2] at htval
    obtain ⟨hi,hj,hy⟩ := bank2_eq (Nat.succ_pos m) j.isLt htval
    subst i'
    subst y
    obtain rfl := sign_eq cover ht
    exact Or.inl ⟨hj.symm, hpin, ht⟩
  · rw [(clause_coords h i' a y).2.2] at htval
    obtain ⟨hi,hj,hy⟩ := bank2_eq (Nat.succ_lt_succ h.isLt) j.isLt htval
    subst i'
    subst y
    exact Or.inr ⟨h,a,hj.symm,hcl,ht⟩

theorem chooseFills {v m : Nat} {X Y : Fin v → Bool} {W : Finset (Trip v m)}
    {U : Finset (Fin v)} {L : Fin m → Fin v → Bool → Bool}
    (cover : Covers X W) (separate0 : Set.InjOn (fun t : Trip v m => t 0) W)
    (separate1 : Set.InjOn (fun t : Trip v m => t 1) W)
    (cycs : ∀ (i : Fin v) (j : Fin (m+1)), cyc i j (Y i) ∈ W)
    (shape : ∀ t ∈ W, Shaped U L t) :
    (∀ i, i ∈ U → Y i = X i) ∧
    (∀ i, pinTrip (m := m) i (X i) (Y i) ∈ W) ∧
    ∃ f : Fin m → Fin v → Fin v, (∀ h, Function.Injective (f h)) ∧
      (∀ h i, Clause.Allowed (fun l => L h l (Y l)) i (f h i).val) ∧
      ∀ h i, clauseTrip h i (f h i) (Y i) ∈ W := by
  have hp (i : Fin v) : (i ∈ U → Y i = X i) ∧ pinTrip (m:=m) i (X i) (Y i) ∈ W := by
    rcases leftover cover separate0 cycs shape i (0 : Fin (m+1)) with ⟨_,h₁,h₂⟩ | ⟨h,_,he,_,_⟩
    · exact ⟨h₁,h₂⟩
    · simp at he
  have hcl (h : Fin m) (i : Fin v) : ∃ a : Fin v,
      Clause.Allowed (fun l => L h l (Y l)) i a.val ∧ clauseTrip h i a (Y i) ∈ W := by
    rcases leftover cover separate0 cycs shape i (clauseSlot h) with ⟨he,_,_⟩ | ⟨h',a,he,ok,hm⟩
    · have : h.val+1 = 0 := he
      omega
    · have eqv : h.val+1 = h'.val+1 := he
      have eq : h = h' := Fin.ext (by omega)
      subst h'
      exact ⟨a,ok,hm⟩
  choose f hf using hcl
  refine ⟨fun i => (hp i).1, fun i => (hp i).2, f, ?_, fun h i => (hf h i).1, fun h i => (hf h i).2⟩
  intro h i j he
  have eq : clauseTrip h i (f h i) (Y i) = clauseTrip h j (f h j) (Y j) :=
    separate1 (hf h i).2 (hf h j).2 (by rw [he]; rfl)
  have eq2 := congrArg (fun t : Trip v m => (t 2).val) eq
  rw [(clause_coords h i (f h i) (Y i)).2.2,
    (clause_coords h j (f h j) (Y j)).2.2] at eq2
  exact (bank2_eq (Nat.succ_lt_succ h.isLt) (Nat.succ_lt_succ h.isLt) eq2).1

end PEqualNP.Outside.L_meta_61134.Core

namespace PEqualNP.Outside.L_meta_61134.Core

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

theorem decode {v m : Nat} {U : Finset (Fin v)} {L : Fin m → Fin v → Bool → Bool}
    {X Y : Fin v → Bool} {W : Finset (Trip v m)} (hv : 0 < v) (sol : Solves U L X Y W) :
    Sat U L X Y ∧ ∃ f : Fin m → Fin v → Fin v, (∀ h, Function.Injective (f h)) ∧
      (∀ h i, Clause.Allowed (fun l => L h l (Y l)) i (f h i).val) ∧
      W = Construction.witness X Y f := by
  have shape (t : Trip v m) (ht : t ∈ W) : Shaped U L t := mem_board.mp (sol.1.1 ht)
  have cs := cycles sol.1.2 sol.2 (by
    intro t ht
    rcases shape t ht with hc | ⟨i,z,y,_,he⟩ | ⟨h,i,a,y,_,he⟩
    · exact Or.inl hc
    · exact Or.inr (Or.inl ⟨i,z,y,he⟩)
    · exact Or.inr (Or.inr ⟨h,i,a,y,he⟩))
  obtain ⟨pin,hp,f,inj,ok,hcl⟩ :=
    chooseFills sol.1.2 (cover_inj sol.1.2 0) (cover_inj sol.1.2 1) cs shape
  refine ⟨⟨pin,fun h => Clause.satisfies hv _ (f h) (inj h) (ok h)⟩,f,inj,ok,?_⟩
  have covers : Covers X (Construction.witness X Y f) :=
    ⟨Construction.card_witness X Y f, Construction.cover X Y f inj⟩
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro t ht
    rcases (Construction.mem_witness_iff X Y f).mp ht with
      ⟨i,j,rfl⟩ | ⟨i,rfl⟩ | ⟨h,i,rfl⟩
    · exact cs i j
    · exact hp i
    · exact hcl h i
  · rw [cover_card sol.1.2, cover_card covers]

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

theorem count_solutions {v m : Nat} (hv : 0 < v) (U : Finset (Fin v))
    (L : Fin m → Fin v → Bool → Bool) (X Y : Fin v → Bool) :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
    ((Board U L).powerset.filter (RawSolves U L X Y)).card = if Sat U L X Y then 1 else 0 := by
  classical
  have memf (W : Finset (Trip v m)) :
      W ∈ ((Board U L).powerset.filter (RawSolves U L X Y)) ↔ Solves U L X Y W := by
    rw [@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _),Finset.mem_powerset, raw_iff]
    exact ⟨And.right, fun sol => ⟨sol.1.1,sol⟩⟩
  by_cases hs : Sat U L X Y
  · rw [ite_eq_left hs, Finset.card_eq_one]
    have choices (h : Fin m) : ∃ f : Fin v → Fin v,
        (Function.Injective f ∧ ∀ i, Clause.Allowed (fun l => L h l (Y l)) i (f i).val) ∧
        ∀ g : Fin v → Fin v,
          (Function.Injective g ∧ ∀ i, Clause.Allowed (fun l => L h l (Y l)) i (g i).val) → g = f :=
      Clause.exists_unique hv _ (hs.2 h)
    choose f hf using choices
    refine ⟨Construction.witness X Y f,?_⟩
    ext W
    rw [memf,Finset.mem_singleton]
    constructor
    · intro sol
      obtain ⟨_,g,inj,ok,eq⟩ := decode hv sol
      have same : g = f := funext fun h => (hf h).2 (g h) ⟨inj h, ok h⟩
      simpa only [same] using eq
    · rintro rfl
      exact witness_solves hs.1 (fun h => (hf h).1.1) (fun h => (hf h).1.2)
  · rw [ite_eq_right hs, Finset.card_eq_zero]
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro W hw
    exact hs (decode hv ((memf W).mp hw)).1

end PEqualNP.Outside.L_meta_61134.Core

theorem PEqualNP.Outside.L_meta_61134 :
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
    F.card ≤ 6*D ∧ ∀ X Y : Fin v → Bool,
      (F.powerset.filter (fun W => explains X W ∧ ∀ i, Y i = true ↔ reads W i)).card =
        if sat X Y then 1 else 0 := by
  intro v m hv U L
  dsimp only
  refine ⟨PEqualNP.Outside.L_meta_61134.Budget.card_bound v m hv U L, ?_⟩
  intro X Y
  exact PEqualNP.Outside.L_meta_61134.Core.count_solutions hv U L X Y
