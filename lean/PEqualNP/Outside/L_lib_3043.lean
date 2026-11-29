import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_3043_aux

abbrev Len (m : ℕ) := 2*m+1
abbrev V (m : ℕ) := Fin (Len m+1)
abbrev E (m : ℕ) := V m × V m
abbrev Pos (m : ℕ) := Fin 2 × Fin (Len m+1)
abbrev Slot (m : ℕ) := Fin 2 × Fin (Len m)
abbrev Frame (m : ℕ) := Pos m ≃ (V m ⊕ V m)
abbrev Cuts (m : ℕ) := Fin (m/2) × (Fin (m/2) × Fin (m/2))

def edgeAt {m : ℕ} (f : Frame m) (s : Slot m) : E m :=
  match f (s.1, s.2.castSucc), f (s.1, s.2.succ) with
  | .inl u, .inr v => (u,v)
  | .inr v, .inl u => (u,v)
  | _, _ => (0,0)

def graph {m : ℕ} (f : Frame m) : Finset (E m) := Finset.univ.image (edgeAt f)

def shore {m : ℕ} (x : V m ⊕ V m) : ℕ := x.elim (fun _ => 0) (fun _ => 1)

def alternating {m : ℕ} (f : Frame m) : Prop := ∀ (j : Fin 2) (i : Fin (Len m+1)),
  shore (f (j,i)) = i.val % 2

def starts {m : ℕ} (s l : V m) (f : Frame m) : Prop :=
  f (0,0) = Sum.inl s ∧ f (1,0) = Sum.inl l

def ends {m : ℕ} (t r : V m) (f : Frame m) : Prop :=
  (f (0,Fin.last (Len m)) = Sum.inr t ∧ f (1,Fin.last (Len m)) = Sum.inr r) ∨
  (f (0,Fin.last (Len m)) = Sum.inr r ∧ f (1,Fin.last (Len m)) = Sum.inr t)

def frameGood {m : ℕ} (t : V m) (f : Frame m) : Prop :=
  f (0,Fin.last (Len m)) ≠ Sum.inr t

def pairFits {m : ℕ} (s t : V m) (D : Finset (E m)) : Prop :=
  ∃ (c p : Fin 3) (left right : V m → Fin 3), c ≠ p ∧ left s ≠ p ∧ right t ≠ p ∧
    (∀ i, left i ≠ c ∧ right i ≠ c) ∧ ∀ e ∈ D, left e.1 ≠ right e.2

def early {m : ℕ} (c : Cuts m) (j : Fin 2) : ℕ := 2*(if j=0 then c.1.val else c.2.1.val)
def late {m : ℕ} (c : Cuts m) : ℕ := 2*(m/2)+1+2*c.2.2.val

def flip (j : Fin 2) : Fin 2 := if j=0 then 1 else 0

end PEqualNP.Outside.L_lib_3043_aux

namespace PEqualNP.Outside.L_lib_3043_aux

private def canonicalMap {m : ℕ} (s : Pos m) : V m ⊕ V m :=
  let i : V m := ⟨2*(s.2.val/2)+s.1.val, by
    have h := s.2.isLt
    have hj := s.1.isLt
    dsimp [Len] at h ⊢
    omega⟩
  if s.2.val % 2 = 0 then .inl i else .inr i

private theorem canonicalMap_bijective {m : ℕ} : Function.Bijective (@canonicalMap m) := by
  apply (Fintype.bijective_iff_injective_and_card (@canonicalMap m)).mpr
  constructor
  · rintro ⟨j,a⟩ ⟨k,b⟩ hab
    have hja := j.isLt
    have hkb := k.isLt
    have equalCoordinates (hparity : a.val % 2 = b.val % 2)
        (hcoords : 2*(a.val/2)+j.val = 2*(b.val/2)+k.val) : (j,a) = (k,b) := by
      apply Prod.ext
      · apply Fin.ext
        change j.val = k.val
        omega
      · apply Fin.ext
        change a.val = b.val
        omega
    by_cases ha : a.val % 2 = 0 <;> by_cases hb : b.val % 2 = 0
    · exact equalCoordinates (ha.trans hb.symm) (by simpa [canonicalMap,ha,hb] using hab)
    · simp [canonicalMap,ha,hb] at hab
    · simp [canonicalMap,ha,hb] at hab
    · exact equalCoordinates (by omega) (by simpa [canonicalMap,ha,hb] using hab)
  · simp [two_mul]

noncomputable def canonicalFrame (m : ℕ) : Frame m :=
  Equiv.ofBijective canonicalMap (canonicalMap_bijective (m := m))

private theorem canonical_alt (m : ℕ) : alternating (canonicalFrame m) := by
  intro j i
  change shore (canonicalMap (j,i)) = i.val % 2
  unfold canonicalMap
  split_ifs with h
  · simpa [shore] using h.symm
  · change i.val % 2 ≠ 0 at h
    have hodd : i.val % 2 = 1 := by omega
    simp [shore, hodd]

private theorem send_two {α : Type*} [DecidableEq α] {a b u v : α}
    (hab : a ≠ b) (huv : u ≠ v) : ∃ f : Equiv.Perm α, f a = u ∧ f b = v := by
  let e := Equiv.swap a u
  have hea : e a = u := Equiv.swap_apply_left a u
  have heb : e b ≠ u := by
    intro h
    exact hab (e.injective (hea.trans h.symm))
  refine ⟨e.trans (Equiv.swap (e b) v), ?_, ?_⟩
  · change Equiv.swap (e b) v (e a) = u
    rw [hea, Equiv.swap_apply_of_ne_of_ne (Ne.symm heb) huv]
  · exact Equiv.swap_apply_left (e b) v

theorem exists_frames {m : ℕ} (s l t r : V m) (hsl : s ≠ l) (htr : t ≠ r) :
    ∃ f : Frame m, alternating f ∧ starts s l f ∧
      f (0,Fin.last (Len m)) = Sum.inr r ∧ f (1,Fin.last (Len m)) = Sum.inr t := by
  let f := canonicalFrame m
  have hf := canonical_alt m
  obtain ⟨a,ha⟩ : ∃ a, f (0,0) = Sum.inl a := by
    have h := hf 0 0
    generalize hz : f (0,0) = q at h ⊢
    cases q with
    | inl a => exact ⟨a,rfl⟩
    | inr a => simp [shore] at h
  obtain ⟨b,hb⟩ : ∃ b, f (1,0) = Sum.inl b := by
    have h := hf 1 0
    generalize hz : f (1,0) = q at h ⊢
    cases q with
    | inl b => exact ⟨b,rfl⟩
    | inr b => simp [shore] at h
  have hr0 (j : Fin 2) : ∃ v, f (j, Fin.last (Len m)) = Sum.inr v := by
    have h := hf j (Fin.last (Len m))
    generalize hz : f (j,Fin.last (Len m)) = q at h ⊢
    cases q with
    | inl v => simp [shore, Len] at h
    | inr v => exact ⟨v,rfl⟩
  obtain ⟨c,hc⟩ := hr0 0
  obtain ⟨d,hd⟩ := hr0 1
  have distinguish {i : Fin (Len m+1)} : ((0 : Fin 2),i) ≠ ((1 : Fin 2),i) := by
    intro h
    exact (by decide : (0 : Fin 2) ≠ 1) (congrArg Prod.fst h)
  have hab : a ≠ b := by
    intro h
    subst b
    exact distinguish (f.injective (ha.trans hb.symm))
  have hcd : c ≠ d := by
    intro h
    subst d
    exact distinguish (f.injective (hc.trans hd.symm))
  obtain ⟨left,has,hbl⟩ := send_two hab hsl
  obtain ⟨right,hcr,hdt⟩ := send_two hcd htr.symm
  refine ⟨f.trans (Equiv.sumCongr left right), ?_, ?_, ?_, ?_⟩
  · intro j i
    change shore ((Equiv.sumCongr left right) (f (j,i))) = i.val % 2
    have h := hf j i
    change shore (f (j,i)) = i.val % 2 at h
    cases hx : f (j,i) <;> simpa [shore, hx] using h
  · exact ⟨by change (Equiv.sumCongr left right) (f (0,0)) = _; rw [ha]; simp [has],
      by change (Equiv.sumCongr left right) (f (1,0)) = _; rw [hb]; simp [hbl]⟩
  · change (Equiv.sumCongr left right) (f (0,Fin.last (Len m))) = _
    rw [hc]
    simp [hcr]
  · change (Equiv.sumCongr left right) (f (1,Fin.last (Len m))) = _
    rw [hd]
    simp [hdt]

end PEqualNP.Outside.L_lib_3043_aux

namespace PEqualNP.Outside.L_lib_3043_aux

variable {m : ℕ}

theorem early_lt_late (c : Cuts m) (j : Fin 2) : early c j < late c := by
  have ha := c.1.isLt
  have hb := c.2.1.isLt
  unfold early late
  split <;> omega

theorem late_lt_len (c : Cuts m) : late c < Len m := by
  have hk := c.2.2.isLt
  change 2 * (m / 2) + 1 + 2 * c.2.2.val < 2 * m + 1
  omega

theorem early_lt_len (c : Cuts m) (j : Fin 2) : early c j < Len m :=
  (early_lt_late c j).trans (late_lt_len c)

def earlySlot (c : Cuts m) (j : Fin 2) : Fin (Len m) :=
  ⟨early c j, early_lt_len c j⟩

def lateSlot (c : Cuts m) : Fin (Len m) :=
  ⟨late c, late_lt_len c⟩

private theorem switch_flip_zero : flip 0 = 1 := by decide
private theorem switch_flip_one : flip 1 = 0 := by decide

private theorem switch_flip_twice (j : Fin 2) : flip (flip j) = j := by
  fin_cases j <;> decide

def reverseIndex (c : Cuts m) (j : Fin 2) (i : Fin (Len m + 1))
    (he : early c j < i.val) : Fin (Len m + 1) :=
  ⟨early c j + 1 + late c - i.val, by
    have hk := late_lt_len c
    omega⟩

@[simp] theorem reverseIndex_val (c : Cuts m) (j : Fin 2) (i : Fin (Len m + 1))
    (he : early c j < i.val) :
    (reverseIndex c j i he).val = early c j + 1 + late c - i.val := rfl

private def switchPoint (c : Cuts m) (p : Pos m) : Pos m :=
  if he : p.2.val ≤ early c p.1 then p
  else if p.2.val ≤ late c then
    (p.1, reverseIndex c p.1 p.2 (Nat.lt_of_not_ge he))
  else (flip p.1, p.2)

private theorem switchPoint_prefix {c : Cuts m} {j : Fin 2} {i : Fin (Len m + 1)}
    (he : i.val ≤ early c j) : switchPoint c (j, i) = (j, i) := by
  simp only [switchPoint, dif_pos he]

private theorem switchPoint_middle {c : Cuts m} {j : Fin 2} {i : Fin (Len m + 1)}
    (he : early c j < i.val) (hk : i.val ≤ late c) :
    switchPoint c (j, i) = (j, reverseIndex c j i he) := by
  simp only [switchPoint, dif_neg (Nat.not_le_of_gt he), if_pos hk]

private theorem switchPoint_tail {c : Cuts m} {j : Fin 2} {i : Fin (Len m + 1)}
    (hk : late c < i.val) : switchPoint c (j, i) = (flip j, i) := by
  have he := (early_lt_late c j).trans hk
  simp only [switchPoint, dif_neg (Nat.not_le_of_gt he), if_neg (Nat.not_le_of_gt hk)]

private theorem switchPoint_twice (c : Cuts m) (p : Pos m) :
    switchPoint c (switchPoint c p) = p := by
  rcases p with ⟨j, i⟩
  by_cases he : i.val ≤ early c j
  · rw [switchPoint_prefix he, switchPoint_prefix he]
  by_cases hk : i.val ≤ late c
  · have he' : early c j < i.val := by omega
    have hre : early c j < (reverseIndex c j i he').val := by
      rw [reverseIndex_val]
      omega
    have hrk : (reverseIndex c j i he').val ≤ late c := by
      rw [reverseIndex_val]
      omega
    rw [switchPoint_middle he' hk, switchPoint_middle hre hrk]
    apply congrArg (Prod.mk j)
    apply Fin.ext
    simp only [reverseIndex_val]
    omega
  · have hk' : late c < i.val := by omega
    rw [switchPoint_tail hk', switchPoint_tail (j := flip j) hk', switch_flip_twice]

def switchPos (c : Cuts m) : Equiv.Perm (Pos m) where
  toFun := switchPoint c
  invFun := switchPoint c
  left_inv := switchPoint_twice c
  right_inv := switchPoint_twice c

@[simp] theorem switchPos_twice (c : Cuts m) (p : Pos m) :
    switchPos c (switchPos c p) = p :=
  switchPoint_twice c p

theorem switchPos_symm (c : Cuts m) : (switchPos c).symm = switchPos c := rfl

theorem switchPos_prefix {c : Cuts m} {j : Fin 2} {i : Fin (Len m + 1)}
    (he : i.val ≤ early c j) : switchPos c (j, i) = (j, i) :=
  switchPoint_prefix he

theorem switchPos_middle {c : Cuts m} {j : Fin 2} {i : Fin (Len m + 1)}
    (he : early c j < i.val) (hk : i.val ≤ late c) :
    switchPos c (j, i) = (j, reverseIndex c j i he) :=
  switchPoint_middle he hk

theorem switchPos_tail {c : Cuts m} {j : Fin 2} {i : Fin (Len m + 1)}
    (hk : late c < i.val) : switchPos c (j, i) = (flip j, i) :=
  switchPoint_tail hk

theorem switchPos_early_gate (c : Cuts m) (j : Fin 2) :
    switchPos c (j, (earlySlot c j).castSucc) = (j, (earlySlot c j).castSucc) ∧
    switchPos c (j, (earlySlot c j).succ) = (j, (lateSlot c).castSucc) := by
  constructor
  · exact switchPos_prefix (show early c j ≤ early c j from le_rfl)
  · have he : early c j < (earlySlot c j).succ.val := by
      change early c j < early c j + 1
      omega
    have hk : (earlySlot c j).succ.val ≤ late c := early_lt_late c j
    rw [switchPos_middle he hk]
    apply congrArg (Prod.mk j)
    apply Fin.ext
    change early c j + 1 + late c - (early c j + 1) = late c
    omega

theorem switchPos_late_gate (c : Cuts m) (j : Fin 2) :
    switchPos c (j, (lateSlot c).castSucc) = (j, (earlySlot c j).succ) ∧
    switchPos c (j, (lateSlot c).succ) = (flip j, (lateSlot c).succ) := by
  constructor
  · have he : early c j < (lateSlot c).castSucc.val := early_lt_late c j
    have hk : (lateSlot c).castSucc.val ≤ late c := le_rfl
    rw [switchPos_middle he hk]
    apply congrArg (Prod.mk j)
    apply Fin.ext
    change early c j + 1 + late c - late c = early c j + 1
    omega
  · apply switchPos_tail
    change late c < late c + 1
    omega

theorem switchPos_parity (c : Cuts m) (j : Fin 2) (i : Fin (Len m + 1)) :
    (switchPos c (j, i)).2.val % 2 = i.val % 2 := by
  by_cases he : i.val ≤ early c j
  · rw [switchPos_prefix he]
  by_cases hk : i.val ≤ late c
  · have he' : early c j < i.val := by omega
    have heven : early c j % 2 = 0 := by
      unfold early
      omega
    have hodd : late c % 2 = 1 := by
      unfold late
      omega
    rw [switchPos_middle he' hk]
    change (early c j + 1 + late c - i.val) % 2 = i.val % 2
    omega
  · have hk' : late c < i.val := by omega
    rw [switchPos_tail hk']

def switched (f : Frame m) (c : Cuts m) : Frame m :=
  (switchPos c).trans f

theorem switched_apply (f : Frame m) (c : Cuts m) (p : Pos m) :
    switched f c p = f (switchPos c p) := rfl

@[simp] theorem switched_twice (f : Frame m) (c : Cuts m) :
    switched (switched f c) c = f := by
  apply Equiv.ext
  intro p
  rw [switched_apply, switched_apply, switchPos_twice]

theorem switched_alternating {f : Frame m} (c : Cuts m) (hf : alternating f) :
    alternating (switched f c) := by
  unfold alternating at hf ⊢
  intro j i
  rw [switched_apply]
  exact (hf (switchPos c (j, i)).1 (switchPos c (j, i)).2).trans
    (switchPos_parity c j i)

theorem switched_zero (f : Frame m) (c : Cuts m) (j : Fin 2) :
    switched f c (j, 0) = f (j, 0) := by
  have he : (0 : Fin (Len m + 1)).val ≤ early c j := by simp
  rw [switched_apply, switchPos_prefix he]

theorem switched_last (f : Frame m) (c : Cuts m) (j : Fin 2) :
    switched f c (j, Fin.last (Len m)) = f (flip j, Fin.last (Len m)) := by
  have hk : late c < (Fin.last (Len m)).val := late_lt_len c
  rw [switched_apply, switchPos_tail hk]

theorem switched_starts {s l : V m} {f : Frame m} (c : Cuts m) (h : starts s l f) :
    starts s l (switched f c) := by
  simpa only [starts, switched_zero] using h

theorem switched_ends {t r : V m} {f : Frame m} (c : Cuts m) (h : ends t r f) :
    ends t r (switched f c) := by
  simp only [ends, switched_last, switch_flip_zero, switch_flip_one]
  unfold ends at h
  rcases h with h | h
  · exact Or.inr ⟨h.2, h.1⟩
  · exact Or.inl ⟨h.2, h.1⟩

theorem switched_frameGood {t r : V m} {f : Frame m} (c : Cuts m)
    (h : ends t r f) (htr : t ≠ r) :
    frameGood t (switched f c) ↔ ¬ frameGood t f := by
  simp only [frameGood, switched_last, switch_flip_zero]
  unfold ends at h
  rcases h with h | h
  · constructor
    · intro _ hgood
      exact hgood h.1
    · intro _ ht
      exact htr (Sum.inr.inj (ht.symm.trans h.2))
  · have hgood : frameGood t f := by
      unfold frameGood
      intro ht
      exact htr (Sum.inr.inj (ht.symm.trans h.1))
    exact ⟨fun ht => (ht h.2).elim, fun hn => (hn hgood).elim⟩

end PEqualNP.Outside.L_lib_3043_aux

namespace PEqualNP.Outside.L_lib_3043_aux

def edgeEndpoints {m : ℕ} (x y : V m ⊕ V m) (e : E m) : Prop :=
  (x = Sum.inl e.1 ∧ y = Sum.inr e.2) ∨
  (x = Sum.inr e.2 ∧ y = Sum.inl e.1)

theorem edgeAt_eq_iff {m : ℕ} {f : Frame m} (ha : alternating f)
    (s : Slot m) (e : E m) :
    edgeAt f s = e ↔ edgeEndpoints (f (s.1, s.2.castSucc)) (f (s.1, s.2.succ)) e := by
  have hleft := ha s.1 s.2.castSucc
  have hright := ha s.1 s.2.succ
  change shore (f (s.1, s.2.castSucc)) = s.2.val % 2 at hleft
  change shore (f (s.1, s.2.succ)) = (s.2.val + 1) % 2 at hright
  have hne : shore (f (s.1, s.2.castSucc)) ≠ shore (f (s.1, s.2.succ)) := by
    intro h
    omega
  rcases e with ⟨u, v⟩
  cases hl : f (s.1, s.2.castSucc) with
  | inl a =>
    cases hr : f (s.1, s.2.succ) with
    | inl b => exact False.elim (hne (by simp [hl, hr, shore]))
    | inr b => simp [edgeAt, edgeEndpoints, hl, hr]
  | inr a =>
    cases hr : f (s.1, s.2.succ) with
    | inl b => simp [edgeAt, edgeEndpoints, hl, hr, and_comm]
    | inr b => exact False.elim (hne (by simp [hl, hr, shore]))

theorem mem_graph_iff {m : ℕ} {f : Frame m} (ha : alternating f) (e : E m) :
    e ∈ graph f ↔ ∃ s : Slot m,
      edgeEndpoints (f (s.1, s.2.castSucc)) (f (s.1, s.2.succ)) e := by
  unfold graph
  constructor
  · intro he
    obtain ⟨s, _, hs⟩ := Finset.mem_image.mp he
    exact ⟨s, (edgeAt_eq_iff ha s e).mp hs⟩
  · rintro ⟨s, hs⟩
    exact Finset.mem_image.mpr ⟨s, Finset.mem_univ s, (edgeAt_eq_iff ha s e).mpr hs⟩

private theorem positions_match {m : ℕ} {f : Frame m} {p q p' q' : Pos m} {e : E m}
    (hp : edgeEndpoints (f p) (f q) e) (hp' : edgeEndpoints (f p') (f q') e) :
    (p = p' ∧ q = q') ∨ (p = q' ∧ q = p') := by
  unfold edgeEndpoints at hp hp'
  rcases hp with hp | hp <;> rcases hp' with hp' | hp'
  · exact Or.inl ⟨f.injective (hp.1.trans hp'.1.symm), f.injective (hp.2.trans hp'.2.symm)⟩
  · exact Or.inr ⟨f.injective (hp.1.trans hp'.2.symm), f.injective (hp.2.trans hp'.1.symm)⟩
  · exact Or.inr ⟨f.injective (hp.1.trans hp'.2.symm), f.injective (hp.2.trans hp'.1.symm)⟩
  · exact Or.inl ⟨f.injective (hp.1.trans hp'.1.symm), f.injective (hp.2.trans hp'.2.symm)⟩

theorem edgeAt_injective {m : ℕ} {f : Frame m} (ha : alternating f) :
    Function.Injective (edgeAt f) := by
  intro a b hab
  have h₁ := (edgeAt_eq_iff ha a (edgeAt f b)).mp hab
  have h₂ := (edgeAt_eq_iff ha b (edgeAt f b)).mp rfl
  rcases positions_match (f := f) h₁ h₂ with h | h
  · have hrow := congrArg Prod.fst h.1
    have hcol := congrArg (fun p : Pos m => p.2.val) h.1
    exact Prod.ext hrow (Fin.ext hcol)
  · have hleft := congrArg (fun p : Pos m => p.2.val) h.1
    have hright := congrArg (fun p : Pos m => p.2.val) h.2
    change a.2.val = b.2.val + 1 at hleft
    change a.2.val + 1 = b.2.val at hright
    omega

theorem card_graph {m : ℕ} {f : Frame m} (ha : alternating f) :
    (graph f).card = 2 * Len m := by
  rw [graph, Finset.card_image_of_injective _ (edgeAt_injective ha), Finset.card_univ]
  simp only [Fintype.card_prod, Fintype.card_fin]

private theorem starts_at_zero {m : ℕ} {s l : V m} {f : Frame m}
    (hs : starts s l f) (j : Fin 2) : f (j, 0) = Sum.inl (if j = 0 then s else l) := by
  fin_cases j
  · simpa using hs.1
  · simpa using hs.2

def FrameCertificate {m : ℕ} (s l t r : V m) (D : Finset (E m)) : Prop :=
  D.card = 2 * Len m ∧ ∃ f : Frame m,
    f (0, 0) = Sum.inl s ∧ f (1, 0) = Sum.inl l ∧
    ((f (0, Fin.last (Len m)) = Sum.inr t ∧ f (1, Fin.last (Len m)) = Sum.inr r) ∨
     (f (0, Fin.last (Len m)) = Sum.inr r ∧ f (1, Fin.last (Len m)) = Sum.inr t)) ∧
    ∀ (j : Fin 2) (i : Fin (Len m)), ∃ e ∈ D,
      (f (j, i.castSucc) = Sum.inl e.1 ∧ f (j, i.succ) = Sum.inr e.2) ∨
      (f (j, i.castSucc) = Sum.inr e.2 ∧ f (j, i.succ) = Sum.inl e.1)

theorem frame_certificate_iff {m : ℕ} (s l t r : V m) (D : Finset (E m)) :
    FrameCertificate s l t r D ↔
      ∃ f : Frame m, alternating f ∧ starts s l f ∧ ends t r f ∧ graph f = D := by
  unfold FrameCertificate
  constructor
  · rintro ⟨hc, f, hs, hl, ht, he⟩
    have hstart : starts s l f := ⟨hs, hl⟩
    have ha : alternating f := by
      intro j i
      induction i using Fin.induction with
      | zero => simp [starts_at_zero hstart j, shore]
      | succ i ih =>
        obtain ⟨e, _, h | h⟩ := he j i
        · have hmod : 0 = i.val % 2 := by simpa [h.1, shore] using ih
          have hsucc : 1 = (i.val + 1) % 2 := by omega
          change shore (f (j, i.succ)) = (i.val + 1) % 2
          simpa [h.2, shore] using hsucc
        · have hmod : 1 = i.val % 2 := by simpa [h.1, shore] using ih
          have hsucc : 0 = (i.val + 1) % 2 := by omega
          change shore (f (j, i.succ)) = (i.val + 1) % 2
          simpa [h.2, shore] using hsucc
    refine ⟨f, ha, hstart, ht, Finset.eq_of_subset_of_card_le ?_ ?_⟩
    · intro e hmem
      obtain ⟨⟨j, i⟩, hslot⟩ := (mem_graph_iff ha e).mp hmem
      obtain ⟨e', he', hslot'⟩ := he j i
      have heq := ((edgeAt_eq_iff ha (j, i) e).mpr hslot).symm.trans
        ((edgeAt_eq_iff ha (j, i) e').mpr hslot')
      rwa [heq]
    · exact (hc.trans (card_graph ha).symm).le
  · rintro ⟨f, ha, hstart, ht, rfl⟩
    refine ⟨card_graph ha, f, hstart.1, hstart.2, ht, ?_⟩
    intro j i
    let e := edgeAt f (j, i)
    have hslot := (edgeAt_eq_iff ha (j, i) e).mp rfl
    exact ⟨e, (mem_graph_iff ha e).mpr ⟨(j, i), hslot⟩, hslot⟩

theorem mem_frame_family_iff {m : ℕ} (s l t r : V m) (D : Finset (E m)) :
    letI : ∀ Z : Prop, Decidable Z := Classical.propDecidable
    D ∈ Finset.univ.filter (FrameCertificate s l t r) ↔
      ∃ f : Frame m, alternating f ∧ starts s l f ∧ ends t r f ∧ graph f = D := by
  simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using
    (frame_certificate_iff s l t r D)

def graphAdj {m : ℕ} (D : Finset (E m)) (x y : V m ⊕ V m) : Prop :=
  ∃ e ∈ D, edgeEndpoints x y e

private theorem graph_adj_symm {m : ℕ} {D : Finset (E m)} {x y : V m ⊕ V m}
    (h : graphAdj D x y) : graphAdj D y x := by
  obtain ⟨e, he, hxy⟩ := h
  unfold edgeEndpoints at hxy
  rcases hxy with hxy | hxy
  · exact ⟨e, he, Or.inr ⟨hxy.2, hxy.1⟩⟩
  · exact ⟨e, he, Or.inl ⟨hxy.2, hxy.1⟩⟩

theorem graph_adj_slot {m : ℕ} {f : Frame m} (ha : alternating f) (s : Slot m) :
    graphAdj (graph f) (f (s.1, s.2.castSucc)) (f (s.1, s.2.succ)) := by
  have hs := (edgeAt_eq_iff ha s (edgeAt f s)).mp rfl
  exact ⟨edgeAt f s, (mem_graph_iff ha (edgeAt f s)).mpr ⟨s, hs⟩, hs⟩

theorem graph_adj_apply_iff {m : ℕ} {f : Frame m} (ha : alternating f) (p q : Pos m) :
    graphAdj (graph f) (f p) (f q) ↔
      p.1 = q.1 ∧ (p.2.val + 1 = q.2.val ∨ q.2.val + 1 = p.2.val) := by
  have forward {a b : Pos m} (hrow : a.1 = b.1) (hcol : a.2.val + 1 = b.2.val) :
      graphAdj (graph f) (f a) (f b) := by
    have hb := b.2.isLt
    let i : Fin (Len m) := ⟨a.2.val, by omega⟩
    have hleft : (a.1, i.castSucc) = a := Prod.ext rfl (Fin.ext rfl)
    have hright : (a.1, i.succ) = b := Prod.ext hrow (Fin.ext hcol)
    rw [← hleft, ← hright]
    exact graph_adj_slot ha (a.1, i)
  constructor
  · rintro ⟨e, he, hpq⟩
    obtain ⟨s, hs⟩ := (mem_graph_iff ha e).mp he
    rcases positions_match (f := f) hpq hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨rfl, Or.inl rfl⟩
    · exact ⟨rfl, Or.inr rfl⟩
  · rintro ⟨hrow, hcol | hcol⟩
    · exact forward hrow hcol
    · exact graph_adj_symm (forward hrow.symm hcol)

theorem graph_adj_iff {m : ℕ} {f : Frame m} (ha : alternating f) (x y : V m ⊕ V m) :
    graphAdj (graph f) x y ↔
      (f.symm x).1 = (f.symm y).1 ∧
        ((f.symm x).2.val + 1 = (f.symm y).2.val ∨
          (f.symm y).2.val + 1 = (f.symm x).2.val) := by
  simpa only [Equiv.apply_symm_apply] using (graph_adj_apply_iff ha (f.symm x) (f.symm y))

theorem frame_eq_of_graph_eq_of_starts {m : ℕ} {s l : V m} {f g : Frame m}
    (haf : alternating f) (hag : alternating g) (hf : starts s l f) (hg : starts s l g)
    (hgraph : graph f = graph g) : f = g := by
  have hrow (j : Fin 2) (i : ℕ) : ∀ hi : i < Len m + 1,
      g (j, ⟨i, hi⟩) = f (j, ⟨i, hi⟩) := by
    induction i using Nat.strong_induction_on with
    | _ i ih =>
      intro hi
      cases i with
      | zero => exact (starts_at_zero hg j).trans (starts_at_zero hf j).symm
      | succ k =>
        have hk : k < Len m + 1 := by omega
        have hprior := ih k (Nat.lt_succ_self k) hk
        let i : Fin (Len m) := ⟨k, by omega⟩
        let w := f.symm (g (j, ⟨k + 1, hi⟩))
        have hw : f w = g (j, ⟨k + 1, hi⟩) := f.apply_symm_apply _
        have hadj : graphAdj (graph f) (f (j, ⟨k, hk⟩)) (f w) := by
          rw [hgraph, ← hprior, hw]
          exact graph_adj_slot hag (j, i)
        obtain ⟨hsame, hnext | hback⟩ := (graph_adj_apply_iff haf (j, ⟨k, hk⟩) w).mp hadj
        · have hwpos : w = (j, ⟨k + 1, hi⟩) := Prod.ext hsame.symm (Fin.ext hnext.symm)
          exact hw.symm.trans (congrArg (fun p : Pos m => f p) hwpos)
        · change w.2.val + 1 = k at hback
          have hprev := ih w.2.val (by omega) w.2.isLt
          have hwpos : w = (j, w.2) := Prod.ext hsame.symm rfl
          have hcoll : g (j, ⟨k + 1, hi⟩) = g (j, w.2) :=
            hw.symm.trans ((congrArg (fun p : Pos m => f p) hwpos).trans hprev.symm)
          have hindex := congrArg (fun p : Pos m => p.2.val) (g.injective hcoll)
          change k + 1 = w.2.val at hindex
          omega
  apply Equiv.ext
  rintro ⟨j, ⟨i, hi⟩⟩
  exact (hrow j i hi).symm

end PEqualNP.Outside.L_lib_3043_aux

namespace PEqualNP.Outside.L_lib_3043_aux

set_option maxHeartbeats 1000000 in
private theorem counts_bands {m : ℕ} (c : Cuts m) (j : Fin 2) :
    early c j + 2 < 2*(m/2)+1 ∧ 2*(m/2)+1 ≤ late c ∧ late c + 1 < Len m := by
  have h₀ := c.1.isLt
  have h₁ := c.2.1.isLt
  have h₂ := c.2.2.isLt
  unfold early late Len
  split <;> omega

private theorem counts_early_even {m : ℕ} (c : Cuts m) (j : Fin 2) :
    early c j % 2 = 0 := by
  unfold early
  omega

private theorem counts_late_odd {m : ℕ} (c : Cuts m) : late c % 2 = 1 := by
  unfold late
  omega

private theorem counts_early_zero {m : ℕ} (c : Cuts m) : early c 0 = 2*c.1.val := by
  simp [early]

private theorem counts_early_one {m : ℕ} (c : Cuts m) : early c 1 = 2*c.2.1.val := by
  simp [early]

private theorem counts_fixed_late {m : ℕ} {c d : Cuts m} (h : late c = late d) :
    c.2.2 = d.2.2 := by
  apply Fin.ext
  unfold late at h
  omega

private theorem counts_fixed_early {m : ℕ} {c d : Cuts m} (j : Fin 2)
    (h : early c j = early d j) :
    (j = 0 → c.1 = d.1) ∧ (j ≠ 0 → c.2.1 = d.2.1) := by
  by_cases hj : j = 0
  · subst j
    simp only [counts_early_zero] at h
    exact ⟨fun _ => Fin.ext (by omega), fun hn => (hn rfl).elim⟩
  · have hj' : j = 1 := by fin_cases j <;> simp_all
    subst j
    simp only [counts_early_one] at h
    exact ⟨fun hz => (hj hz).elim, fun _ => Fin.ext (by omega)⟩

private def countsPair {m : ℕ} (x y : V m ⊕ V m) : E m :=
  match x, y with
  | .inl u, .inr v => (u,v)
  | .inr v, .inl u => (u,v)
  | _, _ => (0,0)

private theorem countsPair_swap {m : ℕ} (x y : V m ⊕ V m) :
    countsPair x y = countsPair y x := by
  cases x <;> cases y <;> rfl

private theorem countsPair_eq {m : ℕ} {x y z w : V m ⊕ V m}
    (hxy : shore x ≠ shore y) (hzw : shore z ≠ shore w) :
    countsPair x y = countsPair z w ↔
      (x = z ∧ y = w) ∨ (x = w ∧ y = z) := by
  cases x <;> cases y <;> cases z <;> cases w <;>
    simp_all [countsPair, shore, Prod.mk.injEq, and_comm]

private def countsEdge {m : ℕ} (f : Frame m) (p q : Pos m) : E m :=
  countsPair (f p) (f q)

private theorem countsEdge_eq {m : ℕ} {f : Frame m} (hf : alternating f)
    {p q u v : Pos m}
    (hpq : p.2.val % 2 ≠ q.2.val % 2) (huv : u.2.val % 2 ≠ v.2.val % 2) :
    countsEdge f p q = countsEdge f u v ↔
      (p = u ∧ q = v) ∨ (p = v ∧ q = u) := by
  have h (a : Pos m) : shore (f a) = a.2.val % 2 := hf a.1 a.2
  have hpq' : shore (f p) ≠ shore (f q) := by simpa only [h] using hpq
  have huv' : shore (f u) ≠ shore (f v) := by simpa only [h] using huv
  change countsPair (f p) (f q) = countsPair (f u) (f v) ↔ _
  rw [countsPair_eq hpq' huv']
  exact ⟨fun h' => h'.elim
    (fun ⟨h₁,h₂⟩ => Or.inl ⟨f.injective h₁, f.injective h₂⟩)
    (fun ⟨h₁,h₂⟩ => Or.inr ⟨f.injective h₁, f.injective h₂⟩),
    fun h' => h'.elim
      (fun ⟨h₁,h₂⟩ => Or.inl ⟨congrArg f h₁, congrArg f h₂⟩)
      (fun ⟨h₁,h₂⟩ => Or.inr ⟨congrArg f h₁, congrArg f h₂⟩)⟩

private def countsLeft {m : ℕ} (s : Slot m) : Pos m := (s.1, s.2.castSucc)
private def countsRight {m : ℕ} (s : Slot m) : Pos m := (s.1, s.2.succ)

private theorem counts_slot_parity {m : ℕ} (s : Slot m) :
    (countsLeft s).2.val % 2 ≠ (countsRight s).2.val % 2 := by
  change s.2.val % 2 ≠ (s.2.val+1) % 2
  omega

private theorem counts_mem_graph {m : ℕ} {f : Frame m} {e : E m} :
    e ∈ graph f ↔ ∃ s : Slot m, edgeAt f s = e := by
  unfold graph
  constructor
  · intro h
    obtain ⟨s, _, hs⟩ := Finset.mem_image.mp h
    exact ⟨s, hs⟩
  · rintro ⟨s, hs⟩
    exact Finset.mem_image.mpr ⟨s, Finset.mem_univ _, hs⟩

abbrev CountsBoundary := Fin 2 × Fin 2

def countsCut {m : ℕ} (c : Cuts m) (s : Slot m) : Prop :=
  s.2.val = early c s.1 ∨ s.2.val = late c

def countsBoundary {m : ℕ} (c : Cuts m) (a : CountsBoundary) : Slot m :=
  (a.1, ⟨if a.2 = 0 then early c a.1 else late c, by
    obtain ⟨h₁,h₂,h₃⟩ := counts_bands c a.1
    split <;> omega⟩)

private theorem counts_cut_iff {m : ℕ} (c : Cuts m) (s : Slot m) :
    countsCut c s ↔ ∃ a, countsBoundary c a = s := by
  constructor
  · rintro (h | h)
    · exact ⟨(s.1,0), Prod.ext rfl (Fin.ext (by simpa [countsBoundary] using h.symm))⟩
    · exact ⟨(s.1,1), Prod.ext rfl (Fin.ext (by simpa [countsBoundary] using h.symm))⟩
  · rintro ⟨a, rfl⟩
    by_cases h : a.2 = 0 <;> simp [countsCut, countsBoundary, h]

private theorem counts_boundary_injective {m : ℕ} (c : Cuts m) :
    Function.Injective (countsBoundary c) := by
  rintro ⟨j,b⟩ ⟨k,d⟩ h
  have hr : j = k := congrArg Prod.fst h
  subst k
  have ht := congrArg (fun s : Slot m => s.2.val) h
  have he := counts_early_even c j
  have hl := counts_late_odd c
  fin_cases b <;> fin_cases d <;>
    simp [countsBoundary] at ht ⊢ <;> omega

def countsEarlyPos {m : ℕ} (c : Cuts m) (a : CountsBoundary) : Pos m :=
  (a.1, ⟨early c a.1+a.2.val, by
    obtain ⟨h₁,h₂,h₃⟩ := counts_bands c a.1
    have hb := a.2.isLt
    omega⟩)

def countsLatePos {m : ℕ} (c : Cuts m) (a : CountsBoundary) : Pos m :=
  (if a.2 = 0 then a.1 else flip a.1, ⟨late c+a.2.val, by
    have h := (counts_bands c a.1).2.2
    have hb := a.2.isLt
    omega⟩)

private theorem counts_insert_parity {m : ℕ} (c : Cuts m) (a : CountsBoundary) :
    (countsEarlyPos c a).2.val % 2 ≠ (countsLatePos c a).2.val % 2 := by
  change (early c a.1+a.2.val) % 2 ≠ (late c+a.2.val) % 2
  have he := counts_early_even c a.1
  have hl := counts_late_odd c
  omega

def countsInserted {m : ℕ} (f : Frame m) (c : Cuts m)
    (a : CountsBoundary) : E m :=
  countsEdge f (countsEarlyPos c a) (countsLatePos c a)

private theorem counts_insert_decode {m : ℕ} {f : Frame m} (hf : alternating f)
    {c d : Cuts m} {a b : CountsBoundary}
    (h : countsInserted f c a = countsInserted f d b) :
    a = b ∧ early c a.1 = early d a.1 ∧ late c = late d := by
  obtain ⟨hcearly, _, _⟩ := counts_bands c a.1
  obtain ⟨_, hdlate, _⟩ := counts_bands d b.1
  have ha := a.2.isLt
  have hb := b.2.isLt
  rcases (countsEdge_eq hf (counts_insert_parity c a) (counts_insert_parity d b)).mp h with h | h
  · have hj : a.1 = b.1 := congrArg (fun p : Pos m => p.1) h.1
    have he : early c a.1+a.2.val = early d b.1+b.2.val :=
      congrArg (fun p : Pos m => p.2.val) h.1
    have hl : late c+a.2.val = late d+b.2.val :=
      congrArg (fun p : Pos m => p.2.val) h.2
    have hce := counts_early_even c a.1
    have hde := counts_early_even d b.1
    have hi : a.2.val = b.2.val := by omega
    refine ⟨Prod.ext hj (Fin.ext hi), ?_, by omega⟩
    rw [hj]
    rw [hj] at he
    omega
  · have htime : early c a.1+a.2.val = late d+b.2.val :=
      congrArg (fun p : Pos m => p.2.val) h.1
    omega

private theorem counts_insert_fresh {m : ℕ} {f : Frame m} (hf : alternating f)
    (c : Cuts m) (a : CountsBoundary) : countsInserted f c a ∉ graph f := by
  intro he
  obtain ⟨s,hs⟩ := counts_mem_graph.mp he
  obtain ⟨hearly,hlate,_⟩ := counts_bands c a.1
  rcases (countsEdge_eq hf (counts_slot_parity s) (counts_insert_parity c a)).mp hs with h | h
  · have h₁ : s.2.val = early c a.1+a.2.val := congrArg (fun p : Pos m => p.2.val) h.1
    have h₂ : s.2.val+1 = late c+a.2.val := congrArg (fun p : Pos m => p.2.val) h.2
    omega
  · have h₁ : s.2.val = late c+a.2.val := congrArg (fun p : Pos m => p.2.val) h.1
    have h₂ : s.2.val+1 = early c a.1+a.2.val := congrArg (fun p : Pos m => p.2.val) h.2
    omega

private theorem counts_keep_positions {m : ℕ} (c : Cuts m) (s : Slot m)
    (hs : ¬ countsCut c s) :
    ∃ t : Slot m, ¬ countsCut c t ∧
      ((switchPos c (countsLeft s) = countsLeft t ∧
        switchPos c (countsRight s) = countsRight t) ∨
       (switchPos c (countsLeft s) = countsRight t ∧
        switchPos c (countsRight s) = countsLeft t)) := by
  rcases s with ⟨j,i⟩
  change ¬ (i.val = early c j ∨ i.val = late c) at hs
  have hil := i.isLt
  have hel := early_lt_late c j
  by_cases he : i.val < early c j
  · refine ⟨(j,i), hs, Or.inl ⟨?_,?_⟩⟩
    · exact switchPos_prefix (show i.castSucc.val ≤ early c j by exact he.le)
    · exact switchPos_prefix (show i.succ.val ≤ early c j by exact he)
  by_cases hl : i.val < late c
  · have he₀ : early c j < i.castSucc.val := by
      change early c j < i.val
      omega
    have he₁ : early c j < i.succ.val := by
      change early c j < i.val+1
      omega
    have hl₀ : i.castSucc.val ≤ late c := hl.le
    have hl₁ : i.succ.val ≤ late c := hl
    have hlen := late_lt_len c
    let k : Fin (Len m) := ⟨early c j + late c - i.val, by
      change early c j < i.val at he₀
      omega⟩
    have hk : ¬ countsCut c (j,k) := by
      change ¬ (early c j + late c - i.val = early c j ∨
        early c j + late c - i.val = late c)
      omega
    refine ⟨(j,k), hk, Or.inr ⟨?_,?_⟩⟩
    · change switchPos c (j,i.castSucc) = (j,k.succ)
      rw [switchPos_middle he₀ hl₀]
      apply congrArg (Prod.mk j)
      apply Fin.ext
      change early c j + 1 + late c - i.val = (early c j + late c - i.val)+1
      omega
    · change switchPos c (j,i.succ) = (j,k.castSucc)
      rw [switchPos_middle he₁ hl₁]
      apply congrArg (Prod.mk j)
      apply Fin.ext
      change early c j + 1 + late c - (i.val+1) = early c j + late c - i.val
      omega
  · have hl₀ : late c < i.castSucc.val := by
      change late c < i.val
      omega
    have hl₁ : late c < i.succ.val := by
      change late c < i.val+1
      omega
    refine ⟨(flip j,i), ?_, Or.inl ⟨switchPos_tail hl₀, switchPos_tail hl₁⟩⟩
    change ¬ (i.val = early c (flip j) ∨ i.val = late c)
    have hel' := early_lt_late c (flip j)
    change late c < i.val at hl₀
    omega

private theorem counts_keep {m : ℕ} (f : Frame m) (c : Cuts m) (s : Slot m)
    (hs : ¬ countsCut c s) :
    ∃ t : Slot m, ¬ countsCut c t ∧ edgeAt (switched f c) s = edgeAt f t := by
  obtain ⟨t, ht, h | h⟩ := counts_keep_positions c s hs
  all_goals
    refine ⟨t, ht, ?_⟩
    change countsPair (switched f c (countsLeft s)) (switched f c (countsRight s)) =
      countsPair (f (countsLeft t)) (f (countsRight t))
    simp only [switched_apply, h.1, h.2]
  exact countsPair_swap _ _

private theorem counts_insert_at {m : ℕ} (f : Frame m) (c : Cuts m)
    (a : CountsBoundary) : edgeAt (switched f c) (countsBoundary c a) = countsInserted f c a := by
  rcases a with ⟨j,b⟩
  fin_cases b
  · change countsPair (switched f c (j,(earlySlot c j).castSucc))
        (switched f c (j,(earlySlot c j).succ)) =
      countsPair (f (j,(earlySlot c j).castSucc)) (f (j,(lateSlot c).castSucc))
    obtain ⟨h₀,h₁⟩ := switchPos_early_gate c j
    simp only [switched_apply, h₀, h₁]
  · change countsPair (switched f c (j,(lateSlot c).castSucc))
        (switched f c (j,(lateSlot c).succ)) =
      countsPair (f (j,(earlySlot c j).succ)) (f (flip j,(lateSlot c).succ))
    obtain ⟨h₀,h₁⟩ := switchPos_late_gate c j
    simp only [switched_apply, h₀, h₁]

theorem counts_mem_switched_old {m : ℕ} {f : Frame m} (hf : alternating f)
    (c : Cuts m) (s : Slot m) :
    edgeAt f s ∈ graph (switched f c) ↔ ¬ countsCut c s := by
  classical
  constructor
  · intro he
    obtain ⟨t,ht⟩ := counts_mem_graph.mp he
    by_cases hcut : countsCut c t
    · obtain ⟨a,rfl⟩ := (counts_cut_iff c t).mp hcut
      rw [counts_insert_at] at ht
      exact (counts_insert_fresh hf c a (counts_mem_graph.mpr ⟨s,ht.symm⟩)).elim
    · obtain ⟨u,hu,heu⟩ := counts_keep f c t hcut
      have hus : u = s := edgeAt_injective hf (heu.symm.trans ht)
      exact hus ▸ hu
  · intro hs
    obtain ⟨t,_,ht⟩ := counts_keep (switched f c) c s hs
    rw [switched_twice] at ht
    exact counts_mem_graph.mpr ⟨t,ht.symm⟩

theorem counts_removed_eq {m : ℕ} {f : Frame m} (hf : alternating f)
    (c : Cuts m) :
    graph f \ graph (switched f c) =
      Finset.univ.image (fun a => edgeAt f (countsBoundary c a)) := by
  classical
  ext e
  constructor
  · intro he
    obtain ⟨he,hne⟩ := Finset.mem_sdiff.mp he
    obtain ⟨s,rfl⟩ := counts_mem_graph.mp he
    have hs : countsCut c s := by
      by_contra h
      exact hne ((counts_mem_switched_old hf c s).mpr h)
    obtain ⟨a,ha⟩ := (counts_cut_iff c s).mp hs
    exact Finset.mem_image.mpr ⟨a, Finset.mem_univ _, congrArg (edgeAt f) ha⟩
  · intro he
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp he
    refine Finset.mem_sdiff.mpr ⟨counts_mem_graph.mpr ⟨_, rfl⟩, ?_⟩
    intro hm
    exact (counts_mem_switched_old hf c _).mp hm
      ((counts_cut_iff c _).mpr ⟨a,rfl⟩)

theorem counts_inserted_eq {m : ℕ} {f : Frame m} (hf : alternating f)
    (c : Cuts m) :
    graph (switched f c) \ graph f = Finset.univ.image (countsInserted f c) := by
  classical
  ext e
  constructor
  · intro he
    obtain ⟨he,hne⟩ := Finset.mem_sdiff.mp he
    obtain ⟨s,rfl⟩ := counts_mem_graph.mp he
    by_cases hs : countsCut c s
    · obtain ⟨a,rfl⟩ := (counts_cut_iff c s).mp hs
      exact Finset.mem_image.mpr ⟨a, Finset.mem_univ _, (counts_insert_at f c a).symm⟩
    · obtain ⟨t,_,ht⟩ := counts_keep f c s hs
      exact (hne (counts_mem_graph.mpr ⟨t,ht.symm⟩)).elim
  · intro he
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp he
    exact Finset.mem_sdiff.mpr
      ⟨counts_mem_graph.mpr ⟨countsBoundary c a, counts_insert_at f c a⟩,
        counts_insert_fresh hf c a⟩

theorem switched_diff_cards {m : ℕ} {f : Frame m} (hf : alternating f)
    (c : Cuts m) :
    (graph f \ graph (switched f c)).card = 4 ∧
    (graph (switched f c) \ graph f).card = 4 := by
  rw [counts_removed_eq hf, counts_inserted_eq hf]
  have h₁ : Function.Injective (fun a => edgeAt f (countsBoundary c a)) :=
    (edgeAt_injective hf).comp (counts_boundary_injective c)
  have h₂ : Function.Injective (countsInserted f c) :=
    fun _ _ h => (counts_insert_decode hf h).1
  simp [Finset.card_image_of_injective _ h₁, Finset.card_image_of_injective _ h₂,
    Fintype.card_prod]

theorem switched_graph_injective {m : ℕ} {f : Frame m} (hf : alternating f) :
    Function.Injective (fun c : Cuts m => graph (switched f c)) := by
  classical
  intro c d h
  change graph (switched f c) = graph (switched f d) at h
  have hcut (s : Slot m) : countsCut c s ↔ countsCut d s := by
    have hc := (counts_mem_switched_old hf c s).symm
    rw [h] at hc
    simpa only [not_not] using not_congr (hc.trans (counts_mem_switched_old hf d s))
  have he (j : Fin 2) : early c j = early d j := by
    have hh := (hcut (j,earlySlot c j)).mp (Or.inl rfl)
    change early c j = early d j ∨ early c j = late d at hh
    have h₁ := counts_early_even c j
    have h₂ := counts_late_odd d
    omega
  have hl : late c = late d := by
    have hh := (hcut (0,lateSlot c)).mp (Or.inr rfl)
    change late c = early d 0 ∨ late c = late d at hh
    have h₁ := counts_late_odd c
    have h₂ := counts_early_even d 0
    omega
  exact Prod.ext ((counts_fixed_early 0 (he 0)).1 rfl)
    (Prod.ext ((counts_fixed_early 1 (he 1)).2 (by decide)) (counts_fixed_late hl))

def countsNeighbors {m : ℕ} (f : Frame m) : Finset (Finset (E m)) :=
  Finset.univ.image (fun c : Cuts m => graph (switched f c))

theorem mem_countsNeighbors {m : ℕ} {f : Frame m} {H : Finset (E m)} :
    H ∈ countsNeighbors f ↔ ∃ c : Cuts m, graph (switched f c) = H := by
  unfold countsNeighbors
  constructor
  · intro h
    obtain ⟨c,_,hc⟩ := Finset.mem_image.mp h
    exact ⟨c,hc⟩
  · rintro ⟨c,hc⟩
    exact Finset.mem_image.mpr ⟨c,Finset.mem_univ _,hc⟩

theorem countsNeighbors_card {m : ℕ} {f : Frame m} (hf : alternating f) :
    (countsNeighbors f).card = (m/2)^3 := by
  rw [countsNeighbors, Finset.card_image_of_injective _ (switched_graph_injective hf)]
  simp [Cuts, Fintype.card_prod, pow_succ, Nat.mul_assoc]

private theorem counts_filter_card {α β γ : Type*} [Fintype α] [Fintype γ]
    [DecidableEq β] (F : α → β) (p : β → Prop) [DecidablePred p] (encode : α → γ)
    (hinj : ∀ x y, p (F x) → p (F y) → encode x = encode y → x = y) :
    ((Finset.univ.image F).filter p).card ≤ Fintype.card γ := by
  let S : Finset α := Finset.univ.filter (fun x => p (F x))
  have himage : (Finset.univ.image F).filter p = S.image F := by
    ext y
    constructor
    · intro hy
      obtain ⟨hy,hp⟩ := Finset.mem_filter.mp hy
      obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hy
      exact Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _,hp⟩, rfl⟩
    · intro hy
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_image.mpr ⟨x,Finset.mem_univ _,rfl⟩,(Finset.mem_filter.mp hx).2⟩
  have hcard : S.card ≤ (Finset.univ : Finset γ).card := by
    refine Finset.card_le_card_of_injOn encode (fun _ _ => Finset.mem_univ _) ?_
    intro x hx y hy hxy
    exact hinj x y (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2 hxy
  rw [himage]
  exact Finset.card_image_le.trans (by simpa only [Finset.card_univ] using hcard)

theorem countsNeighbors_old_bound {m : ℕ} {f : Frame m} (hf : alternating f)
    (e : E m) [dec : DecidablePred (fun H : Finset (E m) => e ∉ H)]
    (he : e ∈ graph f) :
    ((countsNeighbors f).filter (fun H => e ∉ H)).card ≤ (m/2)^2 := by
  obtain ⟨s,rfl⟩ := counts_mem_graph.mp he
  have hcut (c : Cuts m) (hc : edgeAt f s ∉ graph (switched f c)) : countsCut c s := by
    by_contra hn
    exact hc ((counts_mem_switched_old hf c s).mpr hn)
  let F := fun c : Cuts m => graph (switched f c)
  let p := fun H : Finset (E m) => edgeAt f s ∉ H
  letI : DecidablePred p := dec
  have hprod : Fintype.card (Fin (m/2) × Fin (m/2)) = (m/2)^2 := by
    simp [Fintype.card_prod, pow_two]
  change ((Finset.univ.image F).filter p).card ≤ (m/2)^2
  rw [← hprod]
  by_cases hp : s.2.val % 2 = 0
  · have htime (c : Cuts m) (hc : p (F c)) : s.2.val = early c s.1 := by
      have hh := hcut c hc
      change s.2.val = early c s.1 ∨ s.2.val = late c at hh
      have hl := counts_late_odd c
      omega
    by_cases hj : s.1 = 0
    · refine counts_filter_card F p (fun c => c.2) ?_
      intro c d hc hd hfrees
      have heq := (htime c hc).symm.trans (htime d hd)
      exact Prod.ext ((counts_fixed_early s.1 heq).1 hj) hfrees
    · refine counts_filter_card F p (fun c => (c.1,c.2.2)) ?_
      intro c d hc hd hfrees
      have heq := (htime c hc).symm.trans (htime d hd)
      have hfreeL := congrArg (Prod.fst : Fin (m/2) × Fin (m/2) → Fin (m/2)) hfrees
      have hfreeR := congrArg (Prod.snd : Fin (m/2) × Fin (m/2) → Fin (m/2)) hfrees
      exact Prod.ext hfreeL (Prod.ext ((counts_fixed_early s.1 heq).2 hj) hfreeR)
  · have htime (c : Cuts m) (hc : p (F c)) : s.2.val = late c := by
      have hh := hcut c hc
      change s.2.val = early c s.1 ∨ s.2.val = late c at hh
      have h₀ := counts_early_even c s.1
      omega
    refine counts_filter_card F p (fun c => (c.1,c.2.1)) ?_
    intro c d hc hd hfrees
    exact Prod.ext (congrArg (fun z : Fin (m/2) × Fin (m/2) => z.1) hfrees)
      (Prod.ext (congrArg (fun z : Fin (m/2) × Fin (m/2) => z.2) hfrees)
        (counts_fixed_late ((htime c hc).symm.trans (htime d hd))))

theorem countsNeighbors_new_bound {m : ℕ} {f : Frame m} (hf : alternating f)
    (e : E m) [dec : DecidablePred (fun H : Finset (E m) => e ∈ H)]
    (he : e ∉ graph f) :
    ((countsNeighbors f).filter (fun H => e ∈ H)).card ≤ m/2 := by
  let F := fun c : Cuts m => graph (switched f c)
  let p := fun H : Finset (E m) => e ∈ H
  letI : DecidablePred p := dec
  have hins (c : Cuts m) (hc : p (F c)) : ∃ a, countsInserted f c a = e := by
    have hh : e ∈ graph (switched f c) \ graph f := Finset.mem_sdiff.mpr ⟨hc,he⟩
    rw [counts_inserted_eq hf] at hh
    obtain ⟨a,_,ha⟩ := Finset.mem_image.mp hh
    exact ⟨a,ha⟩
  change ((Finset.univ.image F).filter p).card ≤ m/2
  suffices hc : ((Finset.univ.image F).filter p).card ≤ Fintype.card (Fin (m/2)) from
    hc.trans_eq (Fintype.card_fin _)
  by_cases hn : ((Finset.univ.image F).filter p).Nonempty
  · obtain ⟨H,hH⟩ := hn
    obtain ⟨hH,hp⟩ := Finset.mem_filter.mp hH
    obtain ⟨d,_,rfl⟩ := Finset.mem_image.mp hH
    obtain ⟨a,ha⟩ := hins d hp
    have hfixed (c : Cuts m) (hc : p (F c)) :
        early c a.1 = early d a.1 ∧ late c = late d := by
      obtain ⟨b,hb⟩ := hins c hc
      obtain ⟨hab,hb₁,hb₂⟩ := counts_insert_decode hf (hb.trans ha.symm)
      rw [hab] at hb₁
      exact ⟨hb₁,hb₂⟩
    have htime (c c' : Cuts m) (hc : p (F c)) (hc' : p (F c')) :
        early c a.1 = early c' a.1 ∧ c.2.2 = c'.2.2 := by
      obtain ⟨h₁,h₂⟩ := hfixed c hc
      obtain ⟨h₁',h₂'⟩ := hfixed c' hc'
      exact ⟨h₁.trans h₁'.symm, counts_fixed_late (h₂.trans h₂'.symm)⟩
    by_cases hj : a.1 = 0
    · refine counts_filter_card F p (fun c => c.2.1) ?_
      intro c c' hc hc' hfree
      obtain ⟨h₁,h₂⟩ := htime c c' hc hc'
      exact Prod.ext ((counts_fixed_early a.1 h₁).1 hj) (Prod.ext hfree h₂)
    · refine counts_filter_card F p (fun c => c.1) ?_
      intro c c' hc hc' hfree
      obtain ⟨h₁,h₂⟩ := htime c c' hc hc'
      exact Prod.ext hfree (Prod.ext ((counts_fixed_early a.1 h₁).2 hj) h₂)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hn]
    simp

end PEqualNP.Outside.L_lib_3043_aux

namespace PEqualNP.Outside.L_lib_3043_aux

private theorem palette_toggle :
    ∀ c a x y : Fin 3, a ≠ c → x ≠ c → y ≠ c → x ≠ y →
      (y = a ↔ x ≠ a) := by
  intro c a x y
  fin_cases c <;> fin_cases a <;> fin_cases x <;> fin_cases y <;> decide

private theorem integration_last_odd (m : ℕ) :
    (Fin.last (Len m)).val % 2 = 1 := by
  change (2*m+1) % 2 = 1
  omega

private def integrationPaint {m : ℕ} (x : Pos m) : Fin 3 :=
  if x.1 = 0 then
    if x.2.val % 2 = 0 then 1 else 0
  else
    if x.2.val % 2 = 0 then 0 else 1

private theorem integrationPaint_ne_two {m : ℕ} (x : Pos m) :
    integrationPaint x ≠ 2 := by
  unfold integrationPaint
  split_ifs <;> decide

private theorem integrationPaint_step {m : ℕ} (j : Fin 2) (i : Fin (Len m)) :
    integrationPaint (j,i.castSucc) ≠ integrationPaint (j,i.succ) := by
  change (if j = 0 then (if i.val % 2 = 0 then 1 else 0)
                else (if i.val % 2 = 0 then 0 else 1) : Fin 3) ≠
         (if j = 0 then (if (i.val+1) % 2 = 0 then 1 else 0)
                else (if (i.val+1) % 2 = 0 then 0 else 1) : Fin 3)
  by_cases hj : j = 0 <;> by_cases hi : i.val % 2 = 0
  all_goals
    have hs : ((i.val+1) % 2 = 0) ↔ ¬ i.val % 2 = 0 := by omega
    simp [hj, hi, hs]

theorem pairFits_graph_iff_frameGood {m : ℕ} {s l t r : V m} {f : Frame m}
    (hf : alternating f) (hstart : starts s l f) (hend : ends t r f) :
    pairFits s t (graph f) ↔ frameGood t f := by
  constructor
  · rintro ⟨c, p, left, right, hcp, hsp, htp, hav, hproper⟩
    let color : V m ⊕ V m → Fin 3 := Sum.elim left right
    have hav' (x : V m ⊕ V m) : color x ≠ c := by
      cases x with
      | inl i => exact (hav i).1
      | inr i => exact (hav i).2
    have hstep (j : Fin 2) (i : Fin (Len m)) :
        color (f (j,i.castSucc)) ≠ color (f (j,i.succ)) := by
      have hm : edgeAt f (j,i) ∈ graph f :=
        Finset.mem_image.mpr ⟨(j,i), Finset.mem_univ _, rfl⟩
      have hne := hproper _ hm
      rcases (edgeAt_eq_iff hf (j,i) (edgeAt f (j,i))).mp rfl with ⟨h₀,h₁⟩ | ⟨h₀,h₁⟩
      · change f (j,i.castSucc) = _ at h₀
        change f (j,i.succ) = _ at h₁
        rw [h₀,h₁]
        exact hne
      · change f (j,i.castSucc) = _ at h₀
        change f (j,i.succ) = _ at h₁
        rw [h₀,h₁]
        exact hne.symm
    have along (j : Fin 2) (i : Fin (Len m+1)) :
        color (f (j,i)) = color (f (j,0)) ↔ i.val % 2 = 0 := by
      induction i using Fin.induction with
      | zero => simp
      | succ i ih =>
        change color (f (j,i.succ)) = color (f (j,0)) ↔ (i.val+1) % 2 = 0
        rw [palette_toggle c (color (f (j,0))) _ _
          (hav' _) (hav' _) (hav' _) (hstep j i)]
        change (¬ color (f (j,i.castSucc)) = color (f (j,0))) ↔ (i.val+1) % 2 = 0
        rw [ih]
        change (¬ i.val % 2 = 0) ↔ (i.val+1) % 2 = 0
        omega
    intro ht
    have hlast := along 0 (Fin.last (Len m))
    rw [ht, hstart.1] at hlast
    have hdiff : left s ≠ right t := by
      intro he
      have h := hlast.mp he.symm
      have ho := integration_last_odd m
      change Len m % 2 = 1 at ho
      change Len m % 2 = 0 at h
      omega
    exact htp ((palette_toggle c p (left s) (right t)
      hcp.symm (hav s).1 (hav t).2 hdiff).mpr hsp)
  · intro hgood
    have hright : f (1,Fin.last (Len m)) = Sum.inr t :=
      hend.elim (fun h => (hgood h.1).elim) And.right
    refine ⟨2, 0, fun i => integrationPaint (f.symm (.inl i)),
      fun i => integrationPaint (f.symm (.inr i)), by decide, ?_, ?_, ?_, ?_⟩
    · dsimp only
      rw [← hstart.1, f.symm_apply_apply]
      simp [integrationPaint]
    · dsimp only
      rw [← hright, f.symm_apply_apply]
      have hi : (Fin.last (Len m)).val % 2 ≠ 0 := by
        rw [integration_last_odd]
        decide
      have hj : (1 : Fin 2) ≠ 0 := by decide
      simp only [integrationPaint, Prod.fst, Prod.snd, if_neg hj, if_neg hi]
      decide
    · intro i
      exact ⟨integrationPaint_ne_two _, integrationPaint_ne_two _⟩
    · intro e he
      obtain ⟨⟨j,i⟩, he⟩ := (mem_graph_iff hf e).mp he
      dsimp only
      rcases he with ⟨h₀,h₁⟩ | ⟨h₀,h₁⟩
      · rw [← h₀, ← h₁, f.symm_apply_apply, f.symm_apply_apply]
        exact integrationPaint_step j i
      · rw [← h₀, ← h₁, f.symm_apply_apply, f.symm_apply_apply]
        exact (integrationPaint_step j i).symm

def FrameOK {m : ℕ} (s l t r : V m) (f : Frame m) : Prop :=
  alternating f ∧ starts s l f ∧ ends t r f

private def integrationSwapRight {m : ℕ} (t r : V m) (f : Frame m) : Frame m :=
  f.trans (Equiv.sumCongr (Equiv.refl (V m)) (Equiv.swap t r))

private theorem integrationSwapRight_valid {m : ℕ} {s l t r : V m} {f : Frame m}
    (hf : FrameOK s l t r f) : FrameOK s l t r (integrationSwapRight t r f) := by
  rcases hf with ⟨halt, ⟨hs,hl⟩, hend⟩
  refine ⟨?_, ⟨?_, ?_⟩, ?_⟩
  · intro j i
    let e := Equiv.sumCongr (Equiv.refl (V m)) (Equiv.swap t r)
    have htag (x : V m ⊕ V m) : shore (e x) = shore x := by
      cases x <;> rfl
    change shore (e (f (j,i))) = i.val % 2
    rw [htag]
    exact halt j i
  · change (Equiv.sumCongr (Equiv.refl (V m)) (Equiv.swap t r)) (f (0,0)) = Sum.inl s
    rw [hs]
    rfl
  · change (Equiv.sumCongr (Equiv.refl (V m)) (Equiv.swap t r)) (f (1,0)) = Sum.inl l
    rw [hl]
    rfl
  · rcases hend with ⟨h₀,h₁⟩ | ⟨h₀,h₁⟩
    · right
      simp [integrationSwapRight, Equiv.trans_apply, Equiv.sumCongr_apply, h₀, h₁]
    · left
      simp [integrationSwapRight, Equiv.trans_apply, Equiv.sumCongr_apply, h₀, h₁]

private theorem integrationSwapRight_involutive {m : ℕ} (t r : V m) (f : Frame m) :
    integrationSwapRight t r (integrationSwapRight t r f) = f := by
  apply Equiv.ext
  intro x
  cases hz : f x <;> simp [integrationSwapRight, Equiv.trans_apply, Equiv.sumCongr_apply, hz]

private theorem integrationSwapRight_good {m : ℕ} {t r : V m} {f : Frame m}
    (htr : t ≠ r) (hf : ends t r f) :
    frameGood t (integrationSwapRight t r f) ↔ ¬ frameGood t f := by
  rcases hf with ⟨h₀,_⟩ | ⟨h₀,_⟩
  · simp [integrationSwapRight, Equiv.trans_apply, Equiv.sumCongr_apply, frameGood, h₀, htr.symm]
  · simp [integrationSwapRight, Equiv.trans_apply, Equiv.sumCongr_apply, frameGood, h₀, htr.symm]

theorem both_pairing_frames {m : ℕ} (s l t r : V m) (hsl : s ≠ l) (htr : t ≠ r) :
    (∃ f, FrameOK s l t r f ∧ frameGood t f) ∧
    (∃ f, FrameOK s l t r f ∧ ¬ frameGood t f) := by
  obtain ⟨f, halt, hstart, h₀, h₁⟩ := exists_frames s l t r hsl htr
  have hf : FrameOK s l t r f := ⟨halt, hstart, Or.inr ⟨h₀,h₁⟩⟩
  have hg : frameGood t f := by simp [frameGood, h₀, htr.symm]
  refine ⟨⟨f,hf,hg⟩, ⟨integrationSwapRight t r f, integrationSwapRight_valid hf, ?_⟩⟩
  exact fun h => (integrationSwapRight_good htr hf.2.2).mp h hg

def switchNeighbors {m : ℕ} (switch : Frame m → Cuts m → Frame m) (f : Frame m) :
    Finset (Finset (E m)) :=
  Finset.univ.image (fun c => graph (switch f c))

private theorem mem_switchNeighbors {m : ℕ} {switch : Frame m → Cuts m → Frame m}
    {f : Frame m} {H : Finset (E m)} : H ∈ switchNeighbors switch f ↔
      ∃ c : Cuts m, graph (switch f c) = H := by
  unfold switchNeighbors
  simp only [Finset.mem_image, Finset.mem_univ, true_and]

structure RowInterfaces {m : ℕ} (s l t r : V m) where
  certificate : ∀ D, FrameCertificate s l t r D ↔
    ∃ f, FrameOK s l t r f ∧ graph f = D
  unique : ∀ {f g}, FrameOK s l t r f → FrameOK s l t r g →
    graph f = graph g → f = g
  switch : Frame m → Cuts m → Frame m
  switch_valid : ∀ {f}, FrameOK s l t r f → ∀ c, FrameOK s l t r (switch f c)
  switch_good : ∀ {f}, FrameOK s l t r f → ∀ c,
    frameGood t (switch f c) ↔ ¬ frameGood t f
  switch_involutive : ∀ {f}, FrameOK s l t r f → ∀ c, switch (switch f c) c = f
  switch_card : ∀ {f}, FrameOK s l t r f → (switchNeighbors switch f).card = (m/2)^3
  switch_diffs : ∀ {f}, FrameOK s l t r f → ∀ c,
    (graph f \ graph (switch f c)).card = 4 ∧ (graph (switch f c) \ graph f).card = 4
  removed_degree : ∀ {f}, FrameOK s l t r f →
    letI : ∀ Z : Prop, Decidable Z := Classical.propDecidable
    ∀ e ∈ graph f, ((switchNeighbors switch f).filter (fun H => e ∉ H)).card ≤ (m/2)^2
  inserted_degree : ∀ {f}, FrameOK s l t r f →
    letI : ∀ Z : Prop, Decidable Z := Classical.propDecidable
    ∀ e : E m, e ∉ graph f → ((switchNeighbors switch f).filter (fun H => e ∈ H)).card ≤ m/2

private theorem sdiff_card_eq_of_dec {α : Type*} {k : ℕ} (A B : Finset α)
    (d₁ d₂ : DecidableEq α)
    (h : (@sdiff (Finset α) (@Finset.instSDiff α d₁) A B).card = k) :
    (@sdiff (Finset α) (@Finset.instSDiff α d₂) A B).card = k := by
  have hdec : d₁ = d₂ := Subsingleton.elim _ _
  subst d₂
  exact h

set_option maxHeartbeats 1400000 in
theorem assembleRow {m : ℕ} {s l t r : V m} (hsl : s ≠ l) (htr : t ≠ r)
    (A : RowInterfaces s l t r) :
    letI : ∀ Z : Prop, Decidable Z := Classical.propDecidable
    let F := Finset.univ.filter (FrameCertificate s l t r)
    let yes := F.filter (pairFits s t)
    let no := F.filter (fun D => ¬ pairFits s t D)
    0 < yes.card ∧ yes.card = no.card ∧
      ∃ N : Finset (E m) → Finset (Finset (E m)), ∀ D ∈ F,
        (N D).card = (m/2)^3 ∧
        (∀ H ∈ N D, H ∈ F ∧ D ∈ N H ∧
          (pairFits s t H ↔ ¬ pairFits s t D) ∧
          (D \ H).card = 4 ∧ (H \ D).card = 4) ∧
        (∀ e ∈ D, ((N D).filter (fun H => e ∉ H)).card ≤ (m/2)^2) ∧
        (∀ e : E m, e ∉ D → ((N D).filter (fun H => e ∈ H)).card ≤ m/2) := by
  letI : ∀ Z : Prop, Decidable Z := Classical.propDecidable
  let F := Finset.univ.filter (FrameCertificate s l t r)
  let yes := F.filter (pairFits s t)
  let no := F.filter (fun D => ¬ pairFits s t D)
  change 0 < yes.card ∧ yes.card = no.card ∧ _
  have family_iff (D : Finset (E m)) :
      D ∈ F ↔ ∃ f, FrameOK s l t r f ∧ graph f = D := by
    simpa only [F, Finset.mem_filter, Finset.mem_univ, true_and] using A.certificate D
  have graph_mem {f : Frame m} (hf : FrameOK s l t r f) : graph f ∈ F :=
    (family_iff _).mpr ⟨f,hf,rfl⟩
  have good_graph {f : Frame m} (hf : FrameOK s l t r f) :
      pairFits s t (graph f) ↔ frameGood t f :=
    pairFits_graph_iff_frameGood hf.1 hf.2.1 hf.2.2
  obtain ⟨⟨f₀,hf₀,hg₀⟩, _⟩ := both_pairing_frames s l t r hsl htr
  let canon (D : Finset (E m)) : Frame m :=
    if hD : D ∈ F then Classical.choose ((family_iff D).mp hD) else f₀
  have canon_spec (D : Finset (E m)) (hD : D ∈ F) :
      FrameOK s l t r (canon D) ∧ graph (canon D) = D := by
    simpa only [canon, dif_pos hD] using Classical.choose_spec ((family_iff D).mp hD)
  have canon_graph {f : Frame m} (hf : FrameOK s l t r f) : canon (graph f) = f := by
    have hc := canon_spec (graph f) (graph_mem hf)
    exact A.unique hc.1 hf hc.2
  let R (D : Finset (E m)) : Finset (E m) := graph (integrationSwapRight t r (canon D))
  have R_mem (D : Finset (E m)) (hD : D ∈ F) : R D ∈ F :=
    graph_mem (integrationSwapRight_valid (canon_spec D hD).1)
  have R_involutive (D : Finset (E m)) (hD : D ∈ F) : R (R D) = D := by
    have hcanon := canon_graph (integrationSwapRight_valid (canon_spec D hD).1)
    change graph (integrationSwapRight t r (canon (graph
      (integrationSwapRight t r (canon D))))) = D
    rw [hcanon, integrationSwapRight_involutive]
    exact (canon_spec D hD).2
  have R_good (D : Finset (E m)) (hD : D ∈ F) :
      pairFits s t (R D) ↔ ¬ pairFits s t D := by
    have hc := canon_spec D hD
    change pairFits s t (graph (integrationSwapRight t r (canon D))) ↔ _
    rw [good_graph (integrationSwapRight_valid hc.1),
      integrationSwapRight_good htr hc.1.2.2, ← good_graph hc.1, hc.2]
  have himage : yes.image R = no := by
    ext H
    constructor
    · intro hH
      obtain ⟨D,hD,rfl⟩ := Finset.mem_image.mp hH
      obtain ⟨hDF,hgood⟩ := Finset.mem_filter.mp hD
      exact Finset.mem_filter.mpr ⟨R_mem D hDF, fun h => (R_good D hDF).mp h hgood⟩
    · intro hH
      obtain ⟨hHF,hbad⟩ := Finset.mem_filter.mp hH
      exact Finset.mem_image.mpr
        ⟨R H, Finset.mem_filter.mpr ⟨R_mem H hHF, (R_good H hHF).mpr hbad⟩,
          R_involutive H hHF⟩
  have hRinj : Set.InjOn R (↑yes : Set (Finset (E m))) := by
    intro D hD H hH he
    have hDF := (Finset.mem_filter.mp (show D ∈ yes from hD)).1
    have hHF := (Finset.mem_filter.mp (show H ∈ yes from hH)).1
    calc
      D = R (R D) := (R_involutive D hDF).symm
      _ = R (R H) := congrArg R he
      _ = H := R_involutive H hHF
  let N (D : Finset (E m)) := switchNeighbors A.switch (canon D)
  refine ⟨Finset.card_pos.mpr ⟨graph f₀, Finset.mem_filter.mpr
    ⟨graph_mem hf₀, (good_graph hf₀).mpr hg₀⟩⟩, ?_, N, ?_⟩
  · calc
      yes.card = (yes.image R).card := (Finset.card_image_of_injOn hRinj).symm
      _ = no.card := congrArg Finset.card himage
  · intro D hD
    let f := canon D
    have hf : FrameOK s l t r f := (canon_spec D hD).1
    have hfD : graph f = D := (canon_spec D hD).2
    refine ⟨A.switch_card hf, ?_, ?_, ?_⟩
    · intro H hH
      change H ∈ switchNeighbors A.switch f at hH
      obtain ⟨c,hc⟩ := mem_switchNeighbors.mp hH
      subst H
      let g := A.switch f c
      have hg : FrameOK s l t r g := A.switch_valid hf c
      have hNg : N (graph g) = switchNeighbors A.switch g :=
        congrArg (switchNeighbors A.switch) (canon_graph hg)
      refine ⟨graph_mem hg, ?_, ?_, ?_, ?_⟩
      · rw [hNg]
        exact mem_switchNeighbors.mpr ⟨c,
          (congrArg graph (A.switch_involutive hf c)).trans hfD⟩
      · rw [good_graph hg, ← hfD, good_graph hf]
        exact A.switch_good hf c
      · have h := (A.switch_diffs hf c).1
        rw [hfD] at h
        exact sdiff_card_eq_of_dec D (graph g) _ _ h
      · have h := (A.switch_diffs hf c).2
        rw [hfD] at h
        exact sdiff_card_eq_of_dec (graph g) D _ _ h
    · simpa only [hfD, N] using A.removed_degree hf
    · simpa only [hfD, N] using A.inserted_degree hf

private theorem filterCardLe_transfer {α : Type*} {p : α → Prop} {S : Finset α} {k : ℕ}
    (d₁ d₂ : DecidablePred p) (h : (@Finset.filter α p d₁ S).card ≤ k) :
    (@Finset.filter α p d₂ S).card ≤ k := by
  letI : DecidablePred p := d₂
  rwa [← Finset.filter_congr_decidable S p d₁]

def rowInterfaces {m : ℕ} {s l t r : V m} (htr : t ≠ r) : RowInterfaces s l t r where
  certificate D := by
    constructor
    · intro h
      obtain ⟨f, halt, hs, he, hg⟩ := (frame_certificate_iff s l t r D).mp h
      exact ⟨f, ⟨halt, hs, he⟩, hg⟩
    · rintro ⟨f, hf, hg⟩
      exact (frame_certificate_iff s l t r D).mpr ⟨f, hf.1, hf.2.1, hf.2.2, hg⟩
  unique hf hg h := frame_eq_of_graph_eq_of_starts hf.1 hg.1 hf.2.1 hg.2.1 h
  switch := switched
  switch_valid hf c := ⟨switched_alternating c hf.1, switched_starts c hf.2.1,
    switched_ends c hf.2.2⟩
  switch_good hf c := switched_frameGood c hf.2.2 htr
  switch_involutive _ c := switched_twice _ c
  switch_card hf := countsNeighbors_card hf.1
  switch_diffs hf c := switched_diff_cards hf.1 c
  removed_degree hf e he :=
    filterCardLe_transfer _ _ (countsNeighbors_old_bound hf.1 e he)
  inserted_degree hf e he :=
    filterCardLe_transfer _ _ (countsNeighbors_new_bound hf.1 e he)

end PEqualNP.Outside.L_lib_3043_aux

open PEqualNP.Outside.L_lib_3043_aux in
theorem PEqualNP.Outside.L_lib_3043 : (letI : ∀ Z : Prop, Decidable Z := Classical.propDecidable
    ∀ m : ℕ,
      let len := 2*m+1
      let n := len+1
      let V := Fin n
      let E := V × V
      ∀ s l t r : V, s ≠ l → t ≠ r →
      let F := Finset.univ.filter (fun D : Finset E =>
        D.card = 2*len ∧ ∃ f : (Fin 2 × Fin (len+1)) ≃ (V ⊕ V),
          f (0,0) = Sum.inl s ∧ f (1,0) = Sum.inl l ∧
          ((f (0,Fin.last len) = Sum.inr t ∧ f (1,Fin.last len) = Sum.inr r) ∨
           (f (0,Fin.last len) = Sum.inr r ∧ f (1,Fin.last len) = Sum.inr t)) ∧
          ∀ (j : Fin 2) (i : Fin len), ∃ e ∈ D,
            (f (j,i.castSucc) = Sum.inl e.1 ∧ f (j,i.succ) = Sum.inr e.2) ∨
            (f (j,i.castSucc) = Sum.inr e.2 ∧ f (j,i.succ) = Sum.inl e.1))
      let good := fun D : Finset E =>
        ∃ (c p : Fin 3) (left right : V → Fin 3), c ≠ p ∧ left s ≠ p ∧ right t ≠ p ∧
          (∀ i, left i ≠ c ∧ right i ≠ c) ∧ ∀ e ∈ D, left e.1 ≠ right e.2
      let q := m/2
      let yes := F.filter good
      let no := F.filter (fun D => ¬ good D)
      0 < yes.card ∧ yes.card = no.card ∧
        ∃ N : Finset E → Finset (Finset E), ∀ D ∈ F,
          (N D).card = q^3 ∧
          (∀ H ∈ N D, H ∈ F ∧ D ∈ N H ∧ (good H ↔ ¬ good D) ∧
            (D \ H).card = 4 ∧ (H \ D).card = 4) ∧
          (∀ e ∈ D, ((N D).filter (fun H => e ∉ H)).card ≤ q^2) ∧
          (∀ e : E, e ∉ D → ((N D).filter (fun H => e ∈ H)).card ≤ q)) := by
  letI : ∀ Z : Prop, Decidable Z := Classical.propDecidable
  intro m
  dsimp only
  intro s l t r hsl htr
  exact assembleRow hsl htr (rowInterfaces htr)
