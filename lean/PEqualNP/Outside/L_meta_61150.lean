import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_61150

open scoped BigOperators

section Cycles

variable {A V : Type} [Fintype A] [DecidableEq V]

noncomputable def fiberRotate (f : A → V) (u : V) : Equiv.Perm {s // f s = u} :=
  let e := Fintype.equivFin {s // f s = u}
  e.trans ((finRotate _).trans e.symm)

noncomputable def rotateOwners (f : A → V) : Equiv.Perm A :=
  (Equiv.sigmaFiberEquiv f).symm.trans
    ((Equiv.sigmaCongrRight (fiberRotate f)).trans (Equiv.sigmaFiberEquiv f))

theorem rotateOn (f : A → V) (u : V) (s : {s // f s = u}) :
    rotateOwners f s.val = (fiberRotate f u s).val := by
  obtain ⟨s, hs⟩ := s
  cases hs
  rfl

theorem owner_rotate (f : A → V) (s : A) :
    f (rotateOwners f s) = f s := by
  rw [rotateOn f (f s) (⟨s,rfl⟩ : {a // f a = f s})]
  exact (fiberRotate f (f s) ⟨s,rfl⟩).property

theorem constant_rotation {K : Type} {n : ℕ} (c : Fin n → K)
    (h : ∀ i, c (finRotate n i) = c i) (i j : Fin n) : c i = c j := by
  cases n with
  | zero => exact i.elim0
  | succ n =>
    have all (k : ℕ) (a : Fin (n+1)) : c ((finRotate (n+1))^[k] a) = c a := by
      induction k with
      | zero => rfl
      | succ k ih => rw [Function.iterate_succ_apply', h, ih]
    have at0 (a : Fin (n+1)) : c a = c 0 := by
      have eq : (finRotate (n+1))^[a.val] 0 = a := by
        rw [← finCycle_eq_finRotate_iterate]
        simp
      simpa only [eq] using all a.val 0
    exact (at0 i).trans (at0 j).symm

theorem constant_on_fiber {K : Type} (f : A → V) (c : A → K)
    (h : ∀ s, c (rotateOwners f s) = c s) {s t : A} (eq : f s = f t) : c s = c t := by
  let e := Fintype.equivFin {a // f a = f s}
  let d := fun i => c (e.symm i).val
  have hd (i : Fin (Fintype.card {a // f a = f s})) : d (finRotate _ i) = d i := by
    have hh := h (e.symm i).val
    rw [rotateOn f (f s) (e.symm i)] at hh
    simpa [d,e,fiberRotate] using hh
  simpa [d] using constant_rotation d hd (e ⟨s,rfl⟩) (e ⟨t,eq.symm⟩)

end Cycles

abbrev Occ (m : ℕ) := Fin m × Fin 3
abbrev Slot (v m : ℕ) := Occ m ⊕ Fin v
abbrev Vis (v m : ℕ) : ℕ := 3*m+2*v
abbrev Aux (v m : ℕ) : ℕ := 3*m+v
abbrev Pad (v m : ℕ) : ℕ := 2*m+v
abbrev Row (v m : ℕ) := (Slot v m × Bool) ⊕ Fin (Pad v m)
abbrev Triple := Fin 3 → Nat
abbrev Input (v m : ℕ) := Fin m → Fin 3 → Fin v × Bool

def occKey (m : ℕ) : Occ m ≃ Fin (3*m) :=
  finProdFinEquiv.trans (finCongr (Nat.mul_comm m 3))

theorem occKey_val {m : ℕ} (a : Occ m) : (occKey m a).val = 3*a.1.val+a.2.val := by
  simp [occKey, finProdFinEquiv, Nat.add_comm]

def slotKey (v m : ℕ) : Slot v m ≃ Fin (Aux v m) :=
  (Equiv.sumCongr (occKey m) (Equiv.refl (Fin v))).trans finSumFinEquiv

def slotOwner {v m : ℕ} (F : Input v m) : Slot v m → Fin v
  | .inl a => (F a.1 a.2).1
  | .inr u => u

noncomputable def slotCycle {v m : ℕ} (F : Input v m) : Equiv.Perm (Slot v m) :=
  rotateOwners (slotOwner F)

def reportKey {v m : ℕ} (u : Fin v) (b : Bool) : Nat :=
  3*m+u.val+(if b then v else 0)

theorem report_low {v m : ℕ} (u : Fin v) (b : Bool) : 3*m ≤ reportKey (m:=m) u b := by
  unfold reportKey
  omega

theorem report_high {v m : ℕ} (u : Fin v) (b : Bool) : reportKey (m:=m) u b < Vis v m := by
  have h := u.isLt
  cases b <;> simp [reportKey,Vis] <;> omega

theorem report_inj {v m : ℕ} {u w : Fin v} {b c : Bool}
    (h : reportKey (m:=m) u b = reportKey (m:=m) w c) : u = w ∧ b = c := by
  have hu := u.isLt
  have hw := w.isLt
  cases b <;> cases c <;> simp [reportKey] at h ⊢
  all_goals first | exact Fin.ext (by omega) | omega

def zeroLabel {v m : ℕ} (F : Input v m) : Slot v m → Bool → Nat
  | .inl a, b => if b = (F a.1 a.2).2 then Vis v m + a.1.val else (occKey m a).val
  | .inr u, b => reportKey (m:=m) u b

theorem zeroLabel_bit_inj {v m : ℕ} (F : Input v m) (s : Slot v m) :
    Function.Injective (zeroLabel F s) := by
  intro b c h
  cases s with
  | inl a =>
    have hl := (occKey m a).isLt
    cases hsig : (F a.1 a.2).2 <;> cases b <;> cases c <;>
      simp [zeroLabel,hsig,Vis] at h ⊢ <;> omega
  | inr u =>
    exact (report_inj (by simpa only [zeroLabel] using h)).2

noncomputable def equip {v m : ℕ} (F : Input v m) : Row v m → Triple
  | .inl (s,b) => ![zeroLabel F s b, Vis v m+(slotKey v m s).val,
      Vis v m+(slotKey v m (if b then slotCycle F s else s)).val]
  | .inr d => ![Vis v m+m+d.val, d.val, d.val]

theorem equip_injective {v m : ℕ} (F : Input v m) : Function.Injective (equip F) := by
  intro a b h
  have h1 := congrFun h (1 : Fin 3)
  have h0 := congrFun h (0 : Fin 3)
  rcases a with ⟨s,c⟩ | d <;> rcases b with ⟨t,e⟩ | j
  · have st : s = t := (slotKey v m).injective (Fin.ext (by simpa [equip] using h1))
    subst t
    have ce := zeroLabel_bit_inj F s (by simpa [equip] using h0)
    subst e
    rfl
  · simp only [equip, Matrix.cons_val_one, Matrix.cons_val_zero] at h1
    have := j.isLt
    simp only [Vis,Pad] at *
    omega
  · simp only [equip, Matrix.cons_val_one, Matrix.cons_val_zero] at h1
    have := d.isLt
    simp only [Vis,Pad] at *
    omega
  · have same : d = j := Fin.ext (by simpa [equip] using h1)
    subst j
    rfl

theorem equip_range {v m : ℕ} (F : Input v m) (a : Row v m) (i : Fin 3) :
    equip F a i < Vis v m + Aux v m := by
  rcases a with ⟨s,b⟩ | d
  · fin_cases i
    · change zeroLabel F s b < Vis v m + Aux v m
      cases s with
      | inl a =>
        have ha := a.1.isLt
        have hb := (occKey m a).isLt
        change (if b = (F a.1 a.2).2 then Vis v m+a.1.val else (occKey m a).val) < _
        split <;> simp only [Vis,Aux] at * <;> omega
      | inr u => have := report_high (m:=m) u b; simpa [zeroLabel] using
          this.trans_le (Nat.le_add_right (Vis v m) (Aux v m))
    · change Vis v m + (slotKey v m s).val < _
      have := (slotKey v m s).isLt
      omega
    · change Vis v m + (slotKey v m (if b then slotCycle F s else s)).val < _
      have := (slotKey v m (if b then slotCycle F s else s)).isLt
      omega
  · have hd : d.val < 2*m+v := d.isLt
    fin_cases i <;> simp [equip,Vis,Aux,Pad] <;> omega

noncomputable def lifted {v m : ℕ} (F : Input v m) (A : Finset (Row v m)) : Finset Triple :=
  A.image (equip F)

def degree (W : Finset Triple) (i : Fin 3) (j : ℕ) : ℕ :=
  (W.filter (fun t => t i = j)).card

theorem degree_lift {v m : ℕ} (F : Input v m) (A : Finset (Row v m))
    (i : Fin 3) (j : ℕ) :
    degree (lifted F A) i j = (A.filter fun a => equip F a i = j).card := by
  unfold degree lifted
  rw [Finset.filter_image, Finset.card_image_of_injective _ (equip_injective F)]

theorem filter_of_fiber {U V : Type} [DecidableEq U] [DecidableEq V]
    (A D : Finset U) (f : U → V) (z : V)
    (h : ∀ x, f x = z ↔ x ∈ D) :
    A.filter (fun a => f a = z) = A ∩ D := by
  ext x
  simp [h]

noncomputable def marker (p : Prop) : ℕ :=
  @ite ℕ p (Classical.propDecidable p) 1 0

def place {v m : ℕ} (s : Slot v m) (b : Bool) : Row v m := .inl (s,b)
def padding {v m : ℕ} (j : Fin (Pad v m)) : Row v m := .inr j

noncomputable def entry {v m : ℕ} (F : Input v m) (A : Finset (Row v m)) (i : Fin 3) (j : ℕ) : ℕ :=
  (A.filter fun a => equip F a i = j).card

theorem unique_entry {v m : ℕ} (F : Input v m) (A : Finset (Row v m))
    (i : Fin 3) (j : ℕ) (w : Row v m) (h : ∀ a, equip F a i = j ↔ a = w) :
    entry F A i j = marker (w ∈ A) := by
  classical
  unfold entry
  have eq := filter_of_fiber A {w} (fun a => equip F a i) j (by simpa using h)
  rw [eq]
  by_cases hw : w ∈ A
  · have eq : A ∩ {w} = {w} := by ext a; simp [Finset.mem_singleton]; rintro rfl; exact hw
    simp [marker,hw]
  · have eq : A ∩ {w} = ∅ := by ext a; simp only [Finset.mem_inter,Finset.mem_singleton,Finset.notMem_empty,iff_false]; rintro ⟨ha,rfl⟩; exact hw ha
    simp [eq,marker,hw]

theorem two_entries {v m : ℕ} (F : Input v m) (A : Finset (Row v m))
    (i : Fin 3) (j : ℕ) {w z : Row v m} (ne : w ≠ z)
    (h : ∀ a, equip F a i = j ↔ a = w ∨ a = z) :
    entry F A i j = marker (w ∈ A) + marker (z ∈ A) := by
  classical
  unfold entry
  have eq := filter_of_fiber A {w,z} (fun a => equip F a i) j (by simpa using h)
  rw [eq]
  by_cases hw : w ∈ A <;> by_cases hz : z ∈ A
  · have hh : A ∩ {w,z} = {w,z} := by
      ext a
      simp only [Finset.mem_inter,Finset.mem_insert,Finset.mem_singleton]
      exact ⟨And.right,fun e => ⟨e.elim (fun h => h ▸ hw) (fun h => h ▸ hz),e⟩⟩
    simp [hh,marker,hw,hz,ne]
  · have hh : A ∩ {w,z} = {w} := by
      ext a
      simp only [Finset.mem_inter,Finset.mem_insert,Finset.mem_singleton]
      aesop
    simp [hh,marker,hw,hz]
  · have hh : A ∩ {w,z} = {z} := by
      ext a
      simp only [Finset.mem_inter,Finset.mem_insert,Finset.mem_singleton]
      aesop
    simp [hh,marker,hw,hz]
  · have hh : A ∩ {w,z} = ∅ := by
      ext a
      simp only [Finset.mem_inter,Finset.mem_insert,Finset.mem_singleton,Finset.notMem_empty,iff_false]
      rintro ⟨ha, h | h⟩ <;> subst a <;> contradiction
    simp [hh,marker,hw,hz]

theorem same_aux {v m : ℕ} {a b : Slot v m}
    (h : Vis v m + (slotKey v m a).val = Vis v m + (slotKey v m b).val) : a = b :=
  (slotKey v m).injective (Fin.ext (by omega))

theorem side_one_eq {v m : ℕ} (F : Input v m) (s : Slot v m) (a : Row v m) :
    equip F a 1 = Vis v m + (slotKey v m s).val ↔
      a = place s false ∨ a = place s true := by
  rcases a with ⟨t,b⟩|d
  · change Vis v m + (slotKey v m t).val = _ ↔ _
    constructor
    · intro h
      have e := same_aux h
      subst t
      cases b <;> simp [place]
    · intro h
      rcases (by simpa [place] using h : (t = s ∧ b = false) ∨ (t = s ∧ b = true)) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rfl
  · have h := d.isLt
    change d.val = _ ↔ _
    simp [place,Vis,Pad] at *
    omega

theorem side_two_eq {v m : ℕ} (F : Input v m) (s : Slot v m) (a : Row v m) :
    equip F a 2 = Vis v m + (slotKey v m s).val ↔
      a = place s false ∨ a = place ((slotCycle F).symm s) true := by
  rcases a with ⟨t,b⟩|d
  · change Vis v m + (slotKey v m (if b then slotCycle F t else t)).val = _ ↔ _
    constructor
    · intro h
      have e := same_aux h
      cases b
      · left
        change t = s at e
        subst t
        rfl
      · right
        change slotCycle F t = s at e
        have z := (slotCycle F).eq_symm_apply.mpr e
        subst t
        rfl
    · intro h
      rcases (by simpa [place] using h : (t = s ∧ b = false) ∨ (t = (slotCycle F).symm s ∧ b = true)) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · rfl
      · simp
  · have h := d.isLt
    change d.val = _ ↔ _
    simp [place,Vis,Pad] at *
    omega

theorem count_one {v m : ℕ} (F : Input v m) (A : Finset (Row v m)) (s : Slot v m) :
    entry F A 1 (Vis v m + (slotKey v m s).val) =
      marker (place s false ∈ A) + marker (place s true ∈ A) :=
  two_entries F A _ _ (by simp [place]) (side_one_eq F s)

theorem count_two {v m : ℕ} (F : Input v m) (A : Finset (Row v m)) (s : Slot v m) :
    entry F A 2 (Vis v m + (slotKey v m s).val) =
      marker (place s false ∈ A) + marker (place ((slotCycle F).symm s) true ∈ A) :=
  two_entries F A _ _ (by simp [place]) (side_two_eq F s)

theorem zero_at_clause {v m : ℕ} (F : Input v m) (r : Fin m) (a : Row v m) :
    equip F a 0 = Vis v m + r.val ↔
      ∃ c : Fin 3, a = place (.inl (r,c)) (F r c).2 := by
  rcases a with ⟨t,b⟩|d
  · cases t with
    | inl x =>
      change (if b = (F x.1 x.2).2 then Vis v m+x.1.val else (occKey m x).val) = _ ↔ _
      constructor
      · intro h
        split at h
        · rename_i hb
          have rr : x.1=r := Fin.ext (by omega)
          rcases x with ⟨r',c⟩
          dsimp at rr
          subst r'
          exact ⟨c,by simp [place,hb]⟩
        · have := (occKey m x).isLt
          simp only [Vis] at *
          omega
      · rintro ⟨c, hc⟩
        have e : x = (r,c) ∧ b = (F r c).2 := by simpa [place] using hc
        rcases e with ⟨rfl,rfl⟩
        simp
    | inr u =>
      change reportKey (m:=m) u b = _ ↔ _
      have := report_high (m:=m) u b
      simp [place]
      omega
  · change Vis v m+m+d.val = _ ↔ _
    have := r.isLt
    simp [place,Vis,Pad] at *
    omega

theorem count_clause {v m : ℕ} (F : Input v m) (A : Finset (Row v m)) (r : Fin m) :
    entry F A 0 (Vis v m + r.val) =
      (Finset.univ.filter (fun c : Fin 3 => place (.inl (r,c)) (F r c).2 ∈ A)).card := by
  classical
  unfold entry
  let u : Fin 3 → Row v m := fun c : Fin 3 => place (.inl (r,c)) (F r c).2
  have eq : (A.filter fun a => equip F a 0 = Vis v m + r.val) =
      (Finset.univ.filter (fun c => u c ∈ A)).image u := by
    ext a
    simp only [Finset.mem_filter, zero_at_clause F r a, Finset.mem_image,Finset.mem_univ,true_and]
    change (_ ∧ ∃ c, a = u c) ↔ (∃ c, u c ∈ A ∧ u c = a)
    constructor
    · rintro ⟨ha,c,hc⟩
      exact ⟨c,hc ▸ ha,hc.symm⟩
    · rintro ⟨c,hc,ec⟩
      exact ⟨ec ▸ hc,c,ec.symm⟩
  rw [eq,Finset.card_image_of_injective]
  intro a b h
  simpa [u,place] using congrArg (fun w : Row v m => match w with
    | .inl (.inl (_,c),_) => c
    | _ => 0) h

theorem zero_at_pad {v m : ℕ} (F : Input v m) (j : Fin (Pad v m)) (a : Row v m) :
    equip F a 0 = Vis v m + m + j.val ↔ a = padding j := by
  rcases a with ⟨t,b⟩|d
  · cases t with
    | inl x =>
      change (if b = (F x.1 x.2).2 then Vis v m+x.1.val else (occKey m x).val) = _ ↔ _
      simp only [padding, Sum.inl_ne_inr,iff_false]
      have := x.1.isLt
      have := (occKey m x).isLt
      split <;> simp only [Vis] at * <;> omega
    | inr u =>
      change reportKey (m:=m) u b = _ ↔ _
      have := report_high (m:=m) u b
      simp [padding]
      omega
  · change Vis v m + m + d.val = Vis v m + m + j.val ↔ _
    simp only [padding,Sum.inr.injEq]
    exact ⟨fun h => Fin.ext (by omega),fun h => by rw [h]⟩

theorem count_pad_zero {v m : ℕ} (F : Input v m) (A : Finset (Row v m)) (j : Fin (Pad v m)) :
    entry F A 0 (Vis v m + m + j.val) = marker (padding j ∈ A) :=
  unique_entry F A _ _ _ (zero_at_pad F j)

theorem side_at_pad {v m : ℕ} (F : Input v m) (i : Fin 3) (hi : i ≠ 0)
    (j : Fin (Pad v m)) (a : Row v m) : equip F a i = j.val ↔ a = padding j := by
  rcases a with ⟨t,b⟩|d
  · have hj := j.isLt
    fin_cases i <;> simp_all [equip,padding,Vis,Pad] <;> omega
  · fin_cases i <;> simp_all [equip,padding,Fin.ext_iff]

theorem count_side_pad {v m : ℕ} (F : Input v m) (A : Finset (Row v m)) (i : Fin 3) (hi : i ≠ 0)
    (j : Fin (Pad v m)) : entry F A i j.val = marker (padding j ∈ A) :=
  unique_entry F A _ _ _ (side_at_pad F i hi j)

theorem count_side_gap {v m : ℕ} (F : Input v m) (A : Finset (Row v m)) (i : Fin 3) (hi : i ≠ 0)
    {j : ℕ} (low : Pad v m ≤ j) (high : j < Vis v m) : entry F A i j = 0 := by
  have impossible (a : Row v m) : equip F a i ≠ j := by
    rcases a with ⟨t,b⟩|d
    · fin_cases i <;> simp_all [equip] <;> omega
    · have := d.isLt
      fin_cases i <;> simp_all [equip] <;> omega
  simp [entry,impossible]

theorem count_above {v m : ℕ} (F : Input v m) (A : Finset (Row v m)) (i : Fin 3)
    {j : ℕ} (h : Vis v m + Aux v m ≤ j) : entry F A i j = 0 := by
  have bad a : equip F a i ≠ j := ne_of_lt ((equip_range F a i).trans_le h)
  simp [entry,bad]

theorem zero_at_occ {v m : ℕ} (F : Input v m) (a : Occ m) (w : Row v m) :
    equip F w 0 = (occKey m a).val ↔ w = place (.inl a) (!(F a.1 a.2).2) := by
  have ha := (occKey m a).isLt
  rcases w with ⟨s,b⟩|d
  · cases s with
    | inl x =>
      change (if b = (F x.1 x.2).2 then Vis v m+x.1.val else (occKey m x).val) = _ ↔ _
      constructor
      · intro h
        split at h
        · simp only [Vis] at h
          omega
        · rename_i hb
          have xa := (occKey m).injective (Fin.ext h)
          subst x
          have e : b = !(F a.1 a.2).2 := by
            cases b <;> cases hs : (F a.1 a.2).2 <;> simp_all
          simp [place,e]
      · intro h
        have e : x = a ∧ b = !(F a.1 a.2).2 := by simpa [place] using h
        rw [e.1,e.2]
        cases (F a.1 a.2).2 <;> simp
    | inr u =>
      change reportKey (m:=m) u b = _ ↔ _
      have := report_low (m:=m) u b
      simp only [place,Sum.inl.injEq,Prod.mk.injEq,Sum.inr_ne_inl,false_and,iff_false]
      omega
  · change Vis v m+m+d.val = _ ↔ _
    simp only [place,Sum.inr_ne_inl,iff_false,Vis]
    omega

theorem zero_at_report {v m : ℕ} (F : Input v m) (u : Fin v) (b : Bool) (w : Row v m) :
    equip F w 0 = reportKey (m:=m) u b ↔ w = place (.inr u) b := by
  have hlow := report_low (m:=m) u b
  have hhigh := report_high (m:=m) u b
  rcases w with ⟨s,c⟩|d
  · cases s with
    | inl a =>
      change (if c = (F a.1 a.2).2 then Vis v m+a.1.val else (occKey m a).val) = _ ↔ _
      have := (occKey m a).isLt
      simp only [place,Sum.inl.injEq,Prod.mk.injEq,Sum.inl_ne_inr,false_and,iff_false]
      split <;> omega
    | inr w =>
      change reportKey (m:=m) w c = reportKey (m:=m) u b ↔ _
      constructor
      · intro h
        rcases report_inj h with ⟨rfl,rfl⟩
        rfl
      · intro h
        have e : w = u ∧ c = b := by simpa [place] using h
        rcases e with ⟨rfl,rfl⟩
        rfl
  · change Vis v m+m+d.val = _ ↔ _
    simp only [place,Sum.inr_ne_inl,iff_false]
    omega

theorem count_occ {v m : ℕ} (F : Input v m) (A : Finset (Row v m)) (a : Occ m) :
    entry F A 0 (occKey m a).val = marker (place (.inl a) (!(F a.1 a.2).2) ∈ A) :=
  unique_entry F A _ _ _ (zero_at_occ F a)

theorem count_report {v m : ℕ} (F : Input v m) (A : Finset (Row v m)) (u : Fin v) (b : Bool) :
    entry F A 0 (reportKey (m:=m) u b) = marker (place (.inr u) b ∈ A) :=
  unique_entry F A _ _ _ (zero_at_report F u b)

abbrev Assignment (v : ℕ) := Fin v → Bool
abbrev Menu (v m : ℕ) := Fin 3 → Finset (Fin (Vis v m))

def hit {v m : ℕ} (F : Input v m) (y : Assignment v) (r : Fin m) (a : Fin 3) : Prop :=
  y (F r a).1 = (F r a).2

noncomputable def sat {v m : ℕ} (F : Input v m) (y : Assignment v) : Prop :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  ∀ r, (Finset.univ.filter (hit F y r)).card = 1

noncomputable def menu {v m : ℕ} (F : Input v m) (y : Assignment v) : Menu v m :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  fun i => Finset.univ.filter fun j =>
    if i = 0 then (∃ r a, ¬hit F y r a ∧ j.val = 3*r.val+a.val) ∨
      (∃ u : Fin v, j.val = reportKey (m:=m) u (y u))
    else j.val < Pad v m

def visible {v m : ℕ} (x : Menu v m) (i : Fin 3) (j : ℕ) : Prop :=
  ∃ u ∈ x i, (u : ℕ) = j

def aux {v m : ℕ} (j : ℕ) : Prop := Vis v m ≤ j ∧ j < Vis v m+Aux v m

theorem visible_lt {v m : ℕ} {x : Menu v m} {i : Fin 3} {j : ℕ}
    (h : visible x i j) : j < Vis v m := by
  obtain ⟨a,_,rfl⟩ := h
  exact a.isLt

theorem menu_occ {v m : ℕ} (F : Input v m) (y : Assignment v) (a : Occ m) :
    visible (menu F y) 0 (occKey m a).val ↔ ¬hit F y a.1 a.2 := by
  have hl := (occKey m a).isLt
  constructor
  · rintro ⟨j,hj,e⟩
    simp only [menu,Finset.mem_filter,Finset.mem_univ,true_and] at hj
    rcases hj with ⟨r,c,hs,er⟩|⟨u,er⟩
    · have eq : a = (r,c) := (occKey m).injective (Fin.ext (by rw [← e,er,occKey_val]))
      simpa [eq] using hs
    · have := report_low (m:=m) u (y u)
      omega
  · intro h
    refine ⟨⟨(occKey m a).val,by simp only [Vis]; omega⟩,?_,rfl⟩
    simp only [menu,Finset.mem_filter,Finset.mem_univ,true_and]
    exact Or.inl ⟨a.1,a.2,h,occKey_val a⟩

theorem menu_report {v m : ℕ} (F : Input v m) (y : Assignment v) (u : Fin v) (b : Bool) :
    visible (menu F y) 0 (reportKey (m:=m) u b) ↔ y u = b := by
  have hl := report_low (m:=m) u b
  constructor
  · rintro ⟨j,hj,e⟩
    simp only [menu,Finset.mem_filter,Finset.mem_univ,true_and] at hj
    rcases hj with ⟨r,c,_,er⟩|⟨w,er⟩
    · have hc := c.isLt
      have hr := r.isLt
      omega
    · rw [e] at er
      rcases report_inj er with ⟨rfl,h⟩
      exact h.symm
  · intro h
    refine ⟨⟨_,report_high (m:=m) u b⟩,?_,rfl⟩
    simp only [menu,Finset.mem_filter,Finset.mem_univ,true_and]
    exact Or.inr ⟨u,by rw [h]⟩

theorem menu_side {v m : ℕ} (F : Input v m) (y : Assignment v) (i : Fin 3) (hi : i ≠ 0) (j : ℕ) :
    visible (menu F y) i j ↔ j < Pad v m := by
  constructor
  · rintro ⟨a,ha,rfl⟩
    simpa [menu,hi] using ha
  · intro h
    refine ⟨⟨j,by simp only [Pad,Vis] at *; omega⟩,?_,rfl⟩
    simpa [menu,hi] using h

theorem menu_injective {v m : ℕ} (F : Input v m) : Function.Injective (menu F) := by
  intro y z eq
  funext u
  have h := (menu_report F y u (y u)).2 rfl
  rw [eq] at h
  exact ((menu_report F z u (y u)).1 h).symm

noncomputable def Fits {v m : ℕ} (F : Input v m) (A : Finset (Row v m)) (x : Menu v m) : Prop :=
  ∀ i j, entry F A i j = marker (visible x i j ∨ aux (v:=v) (m:=m) j)

noncomputable def chosen {v m : ℕ} (F : Input v m) (y : Assignment v) : Finset (Row v m) :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  Finset.univ.filter (fun a => match a with
    | .inl (s,b) => b = y (slotOwner F s)
    | .inr _ => True)

@[simp] theorem place_chosen {v m : ℕ} (F : Input v m) (y : Assignment v) (s : Slot v m) (b : Bool) :
    place s b ∈ chosen F y ↔ b = y (slotOwner F s) := by
  simp [chosen,place]

@[simp] theorem pad_chosen {v m : ℕ} (F : Input v m) (y : Assignment v) (d : Fin (Pad v m)) :
    padding d ∈ chosen F y := by
  simp [chosen,padding]

theorem marker_eq {p q : Prop} (h : p ↔ q) :
    marker p = marker q := by
  by_cases hp : p
  · simp [marker,hp,h.mp hp]
  · have hq : ¬q := fun e => hp (h.mpr e)
    simp [marker,hp,hq]

theorem iff_of_marker_eq {p q : Prop} (h : marker p = marker q) :
    p ↔ q := by
  by_cases hp : p <;> by_cases hq : q <;> simp_all [marker]

theorem bits_eq_of_one {p q t : Prop}
    (a : marker p + marker q = 1) (b : marker p + marker t = 1) : q ↔ t := by
  apply iff_of_marker_eq
  omega

theorem aux_slot {v m : ℕ} (s : Slot v m) :
    aux (v:=v) (m:=m) (Vis v m + (slotKey v m s).val) := by
  have := (slotKey v m s).isLt
  exact ⟨by omega, by omega⟩

theorem aux_clause {v m : ℕ} (r : Fin m) :
    aux (v:=v) (m:=m) (Vis v m + r.val) := by
  have := r.isLt
  unfold aux
  simp only [Aux]
  omega

theorem aux_pad {v m : ℕ} (d : Fin (Pad v m)) :
    aux (v:=v) (m:=m) (Vis v m + m + d.val) := by
  have := d.isLt
  unfold aux
  simp only [Aux,Pad] at *
  omega

theorem fits_aux {v m : ℕ} {F : Input v m} {A : Finset (Row v m)} {x : Menu v m}
    (h : Fits F A x) (i : Fin 3) {j : ℕ} (hj : aux (v:=v) (m:=m) j) :
    entry F A i j = 1 := by
  simpa [marker,hj] using h i j

theorem chosen_clause {v m : ℕ} (F : Input v m) (y : Assignment v) (r : Fin m) :
    (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
     entry F (chosen F y) 0 (Vis v m + r.val) =
      (Finset.univ.filter (hit F y r)).card) := by
  rw [count_clause]
  apply congrArg Finset.card
  ext a
  simp only [Finset.mem_filter,Finset.mem_univ,true_and,place_chosen,slotOwner,hit]
  exact eq_comm

theorem recover {v m : ℕ} (F : Input v m) (A : Finset (Row v m)) (x : Menu v m)
    (h : Fits F A x) : ∃ y, A = chosen F y ∧ sat F y := by
  let c : Slot v m → Bool := fun s => decide (place s true ∈ A)
  have one (s : Slot v m) : marker (place s false ∈ A) + marker (place s true ∈ A) = 1 := by
    rw [← count_one F A]
    exact fits_aux h 1 (aux_slot s)
  have keep (s : Slot v m) (b : Bool) : place s b ∈ A ↔ b = c s := by
    have a := one s
    cases b <;> by_cases hb : place s true ∈ A <;> by_cases hf : place s false ∈ A <;>
      simp_all [marker,c]
  have invariance (s : Slot v m) : c (slotCycle F s) = c s := by
    let t := slotCycle F s
    have a := one t
    have b : marker (place t false ∈ A) + marker (place s true ∈ A) = 1 := by
      simpa [t,count_two] using fits_aux h 2 (aux_slot t)
    have eq := bits_eq_of_one a b
    change decide (place t true ∈ A) = decide (place s true ∈ A)
    by_cases hb : place s true ∈ A
    · have ht := eq.mpr hb
      simp [hb,ht]
    · have ht : place t true ∉ A := fun ht => hb (eq.mp ht)
      simp [hb,ht]
  let y : Assignment v := fun u => c (.inr u)
  have ownerEq (s : Slot v m) : c s = y (slotOwner F s) :=
    constant_on_fiber (slotOwner F) c invariance (by rfl)
  have eq : A = chosen F y := by
    ext w
    rcases w with ⟨s,b⟩|d
    · change place s b ∈ A ↔ place s b ∈ chosen F y
      rw [keep,ownerEq,place_chosen]
    · change padding d ∈ A ↔ padding d ∈ chosen F y
      have z := fits_aux h 0 (aux_pad d)
      rw [count_pad_zero] at z
      by_cases hd : padding d ∈ A <;> simp_all [marker]
  refine ⟨y,eq,?_⟩
  intro r
  have e := fits_aux h 0 (aux_clause r)
  rw [eq,chosen_clause] at e
  exact e

theorem visible_ext {v m : ℕ} {x z : Menu v m}
    (h : ∀ i j, j < Vis v m → (visible x i j ↔ visible z i j)) : x = z := by
  funext i
  ext j
  have hx : visible x i j.val ↔ j ∈ x i := by
    constructor
    · rintro ⟨a,ha,e⟩
      have aj : a = j := Fin.ext e
      simpa [aj] using ha
    · exact fun hj => ⟨j,hj,rfl⟩
  have hz : visible z i j.val ↔ j ∈ z i := by
    constructor
    · rintro ⟨a,ha,e⟩
      have aj : a = j := Fin.ext e
      simpa [aj] using ha
    · exact fun hj => ⟨j,hj,rfl⟩
  exact hx.symm.trans ((h i j.val j.isLt).trans hz)

theorem fits_determine_menu {v m : ℕ} {F : Input v m} {A : Finset (Row v m)}
    {x z : Menu v m} (hx : Fits F A x) (hz : Fits F A z) : x = z := by
  classical
  apply visible_ext
  intro i j hj
  have bad : ¬aux (v:=v) (m:=m) j := fun h => (not_le_of_gt hj) h.1
  simpa [bad] using iff_of_marker_eq ((hx i j).symm.trans (hz i j))

theorem visible_zero_labels {v m j : ℕ} (hj : j < Vis v m) :
    (∃ a : Occ m, j = (occKey m a).val) ∨
      (∃ (u : Fin v) (b : Bool), j = reportKey (m:=m) u b) := by
  by_cases h : j < 3*m
  · exact Or.inl ⟨(occKey m).symm ⟨j,h⟩,by simp⟩
  · by_cases k : j < 3*m+v
    · let u : Fin v := ⟨j-3*m,by omega⟩
      exact Or.inr ⟨u,false,by simp [reportKey,u]; omega⟩
    · have hj' : j < 3*m+2*v := hj
      let u : Fin v := ⟨j-(3*m+v),by omega⟩
      exact Or.inr ⟨u,true,by simp [reportKey,u]; omega⟩

theorem zero_aux_labels {v m j : ℕ} (h : aux (v:=v) (m:=m) j) :
    (∃ r : Fin m, j = Vis v m+r.val) ∨
      (∃ d : Fin (Pad v m), j = Vis v m+m+d.val) := by
  obtain ⟨lo,hi⟩ := h
  by_cases hj : j < Vis v m+m
  · let r : Fin m := ⟨j-Vis v m, by omega⟩
    exact Or.inl ⟨r,by dsimp [r]; omega⟩
  · have hi' : j < Vis v m+(3*m+v) := hi
    let d : Fin (Pad v m) := ⟨j-(Vis v m+m),by change _ < 2*m+v; omega⟩
    exact Or.inr ⟨d,by dsimp [d]; omega⟩

theorem side_aux_label {v m j : ℕ} (h : aux (v:=v) (m:=m) j) :
    ∃ s : Slot v m, j = Vis v m+(slotKey v m s).val := by
  obtain ⟨lo,hi⟩ := h
  let r : Fin (Aux v m) := ⟨j-Vis v m,by omega⟩
  refine ⟨(slotKey v m).symm r,?_⟩
  rw [Equiv.apply_symm_apply]
  change j = Vis v m+(j-Vis v m)
  omega

theorem side_or {i : Fin 3} (hi : i ≠ 0) : i = 1 ∨ i = 2 := by
  fin_cases i <;> simp_all

theorem board_visible {v m : ℕ} (F : Input v m) (i : Fin 3) (j : ℕ) (hj : j < Vis v m) :
    entry F Finset.univ i j ≤ 1 := by
  by_cases hi : i = 0
  · subst i
    rcases visible_zero_labels hj with ⟨a,rfl⟩|⟨u,b,rfl⟩
    · simp [count_occ,marker]
    · simp [count_report,marker]
  · by_cases h : j < Pad v m
    · have e := count_side_pad F .univ i hi ⟨j,h⟩
      simp [marker] at e
      omega
    · simp [count_side_gap F .univ i hi (Nat.le_of_not_gt h) hj]

theorem board_aux {v m : ℕ} (F : Input v m) (i : Fin 3) (j : ℕ) (h : aux (v:=v) (m:=m) j) :
    entry F Finset.univ i j = if i = 0 then (if j < Vis v m + m then 3 else 1) else 2 := by
  by_cases hi : i = 0
  · subst i
    rcases zero_aux_labels h with ⟨r,rfl⟩|⟨d,rfl⟩
    · have hlt : Vis v m+r.val < Vis v m+m := Nat.add_lt_add_left r.isLt _
      simp [count_clause,hlt]
    · have hlt : ¬Vis v m+m+d.val < Vis v m+m := by omega
      simp [count_pad_zero,hlt,marker]
  · rcases side_aux_label h with ⟨s,rfl⟩
    rcases side_or hi with rfl|rfl
    · simp [count_one,marker]
    · simp [count_two,marker]

theorem chosen_side_aux {v m : ℕ} (F : Input v m) (y : Assignment v) (i : Fin 3) (hi : i ≠ 0)
    (s : Slot v m) : entry F (chosen F y) i (Vis v m+(slotKey v m s).val) = 1 := by
  have e : slotOwner F ((slotCycle F).symm s) = slotOwner F s := by
    have e := owner_rotate (slotOwner F) ((slotCycle F).symm s)
    change slotOwner F (slotCycle F ((slotCycle F).symm s)) = _ at e
    simpa only [Equiv.apply_symm_apply] using e.symm
  rcases side_or hi with rfl|rfl
  · rw [count_one]
    cases he : y (slotOwner F s) <;> simp [marker,he]
  · rw [count_two]
    cases he : y (slotOwner F s) <;> simp [marker,e,he]

theorem chosen_fits {v m : ℕ} (F : Input v m) (y : Assignment v) (h : sat F y) :
    Fits F (chosen F y) (menu F y) := by
  classical
  intro i j
  by_cases hv : j < Vis v m
  · have bad : ¬aux (v:=v) (m:=m) j := fun a => (not_le_of_gt hv) a.1
    by_cases hi : i = 0
    · subst i
      rcases visible_zero_labels hv with ⟨a,rfl⟩|⟨u,b,rfl⟩
      · rw [count_occ]
        apply marker_eq
        simp only [bad,or_false,menu_occ,place_chosen,slotOwner,hit]
        cases h1 : (F a.1 a.2).2 <;> cases h2 : y (F a.1 a.2).1 <;> simp
      · rw [count_report]
        apply marker_eq
        simp only [bad,or_false,menu_report,place_chosen,slotOwner]
        exact eq_comm
    · by_cases hj : j < Pad v m
      · have e := count_side_pad F (chosen F y) i hi ⟨j,hj⟩
        change entry F (chosen F y) i j = _ at e
        rw [e]
        apply marker_eq
        simp [menu_side F y i hi j,hj]
      · rw [count_side_gap F _ i hi (Nat.le_of_not_gt hj) hv]
        simp [marker,bad,menu_side F y i hi j,hj]
  · have noVis : ¬visible (menu F y) i j := fun e => hv (visible_lt e)
    by_cases ha : j < Vis v m+Aux v m
    · have auxj : aux (v:=v) (m:=m) j := ⟨Nat.le_of_not_gt hv,ha⟩
      suffices hh : entry F (chosen F y) i j = 1 by simpa [marker,auxj] using hh
      by_cases hi : i = 0
      · subst i
        rcases zero_aux_labels auxj with ⟨r,rfl⟩|⟨d,rfl⟩
        · rw [chosen_clause]
          exact h r
        · simp [count_pad_zero,marker]
      · obtain ⟨s,rfl⟩ := side_aux_label auxj
        exact chosen_side_aux F y i hi s
    · rw [count_above F _ i (Nat.le_of_not_gt ha)]
      simp [marker,noVis,aux,ha]

noncomputable def board {v m : ℕ} (F : Input v m) : Finset Triple :=
  lifted F .univ

theorem board_card {v m : ℕ} (F : Input v m) : (board F).card = 8*m+3*v := by
  rw [board,lifted,Finset.card_image_of_injective _ (equip_injective F)]
  simp [Row,Slot,Occ,Pad]
  omega

theorem board_range {v m : ℕ} (F : Input v m) :
    ∀ t ∈ board F, ∀ i, t i < Vis v m+Aux v m := by
  intro t ht i
  obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp ht
  exact equip_range F a i

theorem lifted_subset {v m : ℕ} (F : Input v m) (A : Finset (Row v m)) : lifted F A ⊆ board F :=
  Finset.image_subset_image (Finset.subset_univ A)

theorem recover_rows {v m : ℕ} (F : Input v m) (W : Finset Triple) (h : W ⊆ board F) :
    ∃ A, lifted F A = W := by
  classical
  refine ⟨Finset.univ.filter (fun a => equip F a ∈ W),?_⟩
  ext t
  constructor
  · intro ht
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp ht
    exact (Finset.mem_filter.mp ha).2
  · intro ht
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp (h ht)
    exact Finset.mem_image.mpr ⟨a,Finset.mem_filter.mpr ⟨ha,ht⟩,rfl⟩

noncomputable def coverFilter {v m : ℕ} (F : Input v m) (x : Menu v m) : Finset (Finset Triple) :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  (board F).powerset.filter (fun W => ∀ i j,
    degree W i j = marker (visible x i j ∨ aux (v:=v) (m:=m) j))

theorem cover_characterization {v m : ℕ} (F : Input v m) (x : Menu v m) (W : Finset Triple) :
    W ∈ coverFilter F x ↔ ∃ y, sat F y ∧ x = menu F y ∧ W = lifted F (chosen F y) := by
  constructor
  · intro h
    simp only [coverFilter,Finset.mem_filter,Finset.mem_powerset] at h
    obtain ⟨A,e⟩ := recover_rows F W h.1
    have fit : Fits F A x := by
      intro i j
      unfold entry
      rw [← degree_lift F A i j,e]
      exact h.2 i j
    obtain ⟨y,ey,hy⟩ := recover F A x fit
    subst A
    exact ⟨y,hy,fits_determine_menu fit (chosen_fits F y hy),e.symm⟩
  · rintro ⟨y,hy,rfl,rfl⟩
    simp only [coverFilter,Finset.mem_filter,Finset.mem_powerset]
    refine ⟨lifted_subset F _,?_⟩
    intro i j
    rw [degree_lift]
    exact chosen_fits F y hy i j

theorem cover_card {v m : ℕ} (F : Input v m) (x : Menu v m) :
    (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
     (coverFilter F x).card = if ∃ y, sat F y ∧ x = menu F y then 1 else 0) := by
  classical
  by_cases h : ∃ y, sat F y ∧ x = menu F y
  · rw [ite_eq_left h]
    obtain ⟨y,hy,hx⟩ := h
    have eq : coverFilter F x = {lifted F (chosen F y)} := by
      ext W
      rw [cover_characterization,Finset.mem_singleton]
      constructor
      · rintro ⟨z,_,hz,hw⟩
        have eq := menu_injective F (hz.symm.trans hx)
        simpa [eq] using hw
      · intro hw
        exact ⟨y,hy,hx,hw⟩
    simp [eq]
  · rw [ite_eq_right h]
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro W hW
    obtain ⟨y,hy,hx,_⟩ := (cover_characterization F x W).1 hW
    exact h ⟨y,hy,hx⟩

end PEqualNP.Outside.L_meta_61150
open PEqualNP.Outside.L_meta_61150 in
theorem PEqualNP.Outside.L_meta_61150 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (v m : Nat) (F : Fin m → Fin 3 → Fin v × Bool),
  let n := 3*m+2*v
  let q := 3*m+v
  let T := Fin 3 → Nat
  let M := Fin 3 → Finset (Fin n)
  let hit := fun (y : Fin v → Bool) (r : Fin m) (a : Fin 3) => y (F r a).1 = (F r a).2
  let sat := fun y => ∀ r, (Finset.univ.filter (hit y r)).card = 1
  let menu := fun (y : Fin v → Bool) (i : Fin 3) => Finset.univ.filter (fun j : Fin n =>
    if i = 0 then (∃ r a, ¬hit y r a ∧ j.val = 3*r.val+a.val) ∨
      (∃ u : Fin v, j.val = 3*m+u.val+(if y u then v else 0))
    else j.val < 2*m+v)
  let deg := fun (W : Finset T) (i : Fin 3) (j : Nat) => (W.filter (fun t => t i = j)).card
  ∃ B : Finset T, B.card = 8*m+3*v ∧ (∀ t ∈ B, ∀ i, t i < n+q) ∧
    (∀ i j, j < n → deg B i j ≤ 1) ∧
    (∀ i j, n ≤ j → j < n+q → deg B i j =
      if i = 0 then (if j < n+m then 3 else 1) else 2) ∧
    Function.Injective menu ∧ ∀ x : M,
      (B.powerset.filter (fun W => ∀ i j, deg W i j =
        if (∃ u ∈ x i, u.val = j) ∨ (n ≤ j ∧ j < n+q) then 1 else 0)).card =
      if ∃ y, sat y ∧ x = menu y then 1 else 0) := by
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  intro v m F n q T M rawHit rawSat rawMenu rawDeg
  have hm : rawMenu = menu F := by
    funext y i
    ext j
    simp only [rawMenu,rawHit,menu,Finset.mem_filter,Finset.mem_univ,true_and]
    by_cases hi : i = 0 <;> simp [hi,Pad,hit,reportKey]
    apply or_congr Iff.rfl
    apply exists_congr
    intro u
    cases e : y u <;> simp
  have hd : rawDeg = degree := by
    funext W i j
    unfold rawDeg degree
    apply congrArg Finset.card
    ext a
    simp only [Finset.mem_filter]
  have hs : rawSat = sat F := by
    funext y
    rfl
  refine ⟨board F, board_card F, board_range F, ?_, ?_, ?_, ?_⟩
  · intro i j hj
    rw [hd,board,degree_lift]
    exact board_visible F i j hj
  · intro i j lo hi
    rw [hd,board,degree_lift]
    have h := board_aux F i j ⟨lo,hi⟩
    unfold entry at h
    by_cases h0 : i = 0
    · by_cases hlt : j < n+m
      · have hlt' : j < Vis v m+m := hlt
        simpa [h0,hlt,hlt'] using h
      · have hlt' : ¬j < Vis v m+m := hlt
        simpa [h0,hlt,hlt'] using h
    · simpa [h0] using h
  · rw [hm]
    exact menu_injective F
  · intro x
    have hf : ((board F).powerset.filter (fun W => ∀ i j, rawDeg W i j =
        if (∃ u ∈ x i, u.val = j) ∨ (n ≤ j ∧ j < n+q) then 1 else 0)) =
        coverFilter F x := by
      unfold coverFilter
      apply Finset.filter_congr
      intro W _
      simp only [hd,marker,visible,aux]
      constructor <;> intro h i j <;> specialize h i j
      all_goals
        by_cases e : (∃ u ∈ x i, (u : ℕ) = j) ∨ (n ≤ j ∧ j < n+q)
        · simpa [e,n,q,Vis,Aux] using h
        · simpa [e,n,q,Vis,Aux] using h
    rw [hf]
    have h := cover_card F x
    have eq : (∃ y, rawSat y ∧ x = rawMenu y) ↔ (∃ y, sat F y ∧ x = menu F y) := by
      rw [hs,hm]
    by_cases hp : ∃ y, sat F y ∧ x = menu F y
    · simpa [hp,eq.mpr hp] using h
    · have hn : ¬∃ y, rawSat y ∧ x = rawMenu y := fun h => hp (eq.mp h)
      simpa [hp,hn] using h
