import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1693_aux

namespace CrownMask

variable {k n : ℕ}

abbrev Separates (code : Fin n → Fin k → Bool) (keep : Bool → Fin n → Finset (Fin k)) : Prop :=
  ∀ i l : Fin n, i ≠ l → ∃ j : Fin k,
    j ∈ keep false i ∧ j ∈ keep true l ∧ code i j ≠ code l j


def H (code : Fin n → Fin k → Bool) : Finset (Fin k → Bool) :=
  Finset.univ \ Finset.univ.image code

theorem mem_H_iff {code : Fin n → Fin k → Bool} {v : Fin k → Bool} :
    v ∈ H code ↔ ∀ l, code l ≠ v := by
  simp [H, Finset.mem_image]

variable {code : Fin n → Fin k → Bool} {keep : Bool → Fin n → Finset (Fin k)}

theorem code_injective (hsep : Separates code keep) : Function.Injective code := by
  intro i l heq
  by_contra hne
  obtain ⟨j, _, _, hj⟩ := hsep i l hne
  exact hj (congrFun heq j)

theorem card_H_le_two (hsep : Separates code keep) (hn : n = 2 ^ k - 2) :
    (H code).card ≤ 2 := by
  have hused : (Finset.univ.image code).card = n := by
    rw [Finset.card_image_of_injective _ (code_injective hsep), Finset.card_univ, Fintype.card_fin]
  have hall : (Finset.univ : Finset (Fin k → Bool)).card = 2 ^ k := by
    rw [Finset.card_univ, Fintype.card_pi_const, Fintype.card_bool]
  rw [H, Finset.card_sdiff_of_subset (Finset.subset_univ _), hall, hused, hn]
  omega


theorem eq_index_of_agrees (hsep : Separates code keep) (side : Bool) (i l : Fin n)
    (hag : ∀ j ∈ keep side i, code l j = code i j) : l = i := by
  by_contra hli
  cases side with
  | false =>
    obtain ⟨j, hj, _, hne⟩ := hsep i l (fun heq => hli heq.symm)
    exact hne (hag j hj).symm
  | true =>
    obtain ⟨j, _, hj, hne⟩ := hsep l i hli
    exact hne (hag j hj)


theorem eq_or_mem_H_of_agrees (hsep : Separates code keep) (side : Bool) (i : Fin n)
    {v : Fin k → Bool} (hag : ∀ j ∈ keep side i, v j = code i j) :
    v = code i ∨ v ∈ H code := by
  by_cases hv : v = code i
  · exact Or.inl hv
  · refine Or.inr (mem_H_iff.mpr fun l hl => hv ?_)
    have hli : l = i := eq_index_of_agrees hsep side i l fun j hj =>
      (congrFun hl j).trans (hag j hj)
    simpa only [hli] using hl.symm

def toggle (v : Fin k → Bool) (a j : Fin k) : Bool :=
  if j = a then !(v j) else v j

@[simp] theorem toggle_same (v : Fin k → Bool) (a : Fin k) : toggle v a a = !(v a) := by
  simp [toggle]

theorem toggle_of_ne (v : Fin k → Bool) {a j : Fin k} (hne : j ≠ a) : toggle v a j = v j := by
  simp [toggle, hne]

theorem toggle_ne_self (v : Fin k → Bool) (a : Fin k) : toggle v a ≠ v := by
  intro heq
  exact Bool.not_ne_self (v a) ((toggle_same v a).symm.trans (congrFun heq a))

private theorem toggle_agrees (v : Fin k → Bool) {mask : Finset (Fin k)} {a : Fin k}
    (ha : a ∉ mask) : ∀ j ∈ mask, toggle v a j = v j :=
  fun j hj => toggle_of_ne v (j := j) fun hja => ha (hja ▸ hj)

theorem toggle_mem_H (hsep : Separates code keep) (side : Bool) (i : Fin n) {a : Fin k}
    (ha : a ∉ keep side i) : toggle (code i) a ∈ H code :=
  (eq_or_mem_H_of_agrees hsep side i (toggle_agrees (code i) ha)).resolve_left
    (toggle_ne_self (code i) a)

theorem keep_card_add_one_ge (hsep : Separates code keep) (hn : n = 2 ^ k - 2)
    (side : Bool) (i : Fin n) : k ≤ (keep side i).card + 1 := by
  by_contra hsmall
  have hcompl : (Finset.univ \ keep side i).card = k - (keep side i).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
  have htwo : 1 < (Finset.univ \ keep side i).card := by omega
  obtain ⟨a, b, ha, hb, hab⟩ := Finset.one_lt_card_iff.mp htwo
  have ha' := (Finset.mem_sdiff.mp ha).2
  have hb' := (Finset.mem_sdiff.mp hb).2
  let v := code i
  let x := toggle v a
  let y := toggle v b
  let z := toggle x b
  have hx : x ∈ H code := toggle_mem_H hsep side i ha'
  have hy : y ∈ H code := toggle_mem_H hsep side i hb'
  have hxa : x a = !(v a) := toggle_same v a
  have hya : y a = v a := toggle_of_ne v hab
  have hza : z a = !(v a) := (toggle_of_ne x hab).trans hxa
  have hz_ne : z ≠ v := fun h => Bool.not_ne_self (v a) (hza.symm.trans (congrFun h a))
  have hz : z ∈ H code := by
    apply (eq_or_mem_H_of_agrees hsep side i (v := z) ?_).resolve_left hz_ne
    intro j hj
    exact (toggle_agrees x hb' j hj).trans (toggle_agrees v ha' j hj)
  have hxy : x ≠ y := fun h =>
    Bool.not_ne_self (v a) (hxa.symm.trans ((congrFun h a).trans hya))
  have hxz : x ≠ z := (toggle_ne_self x b).symm
  have hyz : y ≠ z := fun h =>
    Bool.not_ne_self (v a) (hza.symm.trans ((congrFun h.symm a).trans hya))
  have hcard : ({x, y, z} : Finset (Fin k → Bool)).card = 3 := by
    simp [Finset.card_insert_of_notMem, hxy, hxz, hyz]
  have hsub : ({x, y, z} : Finset (Fin k → Bool)) ⊆ H code := by
    intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl
    · exact hx
    · exact hy
    · exact hz
  have hthree := Finset.card_le_card hsub
  rw [hcard] at hthree
  have hmax := card_H_le_two hsep hn
  omega

end CrownMask

namespace CrownCube

abbrev flip {k : ℕ} (v : Fin k → Bool) (a j : Fin k) := CrownMask.toggle v a j

theorem flip_flip {k : ℕ} (v : Fin k → Bool) (a : Fin k) : flip (flip v a) a = v := by
  funext j
  by_cases h : j=a <;> simp [flip, CrownMask.toggle, h]

private theorem diff_index {k : ℕ} {v b : Fin k → Bool} {i j : Fin k}
    (h : flip v i = b) (hne : v j ≠ b j) : j=i := by
  by_contra hn
  exact hne (by rw [← h]; simp [flip, CrownMask.toggle, hn])

theorem common {k : ℕ} {a b v w : Fin k → Bool} {i j s t : Fin k}
    (ha : flip v i = a) (hb : flip v j = b) (hab : a ≠ b)
    (hwa : flip w s = a) (hwb : flip w t = b) :
    w = flip a i ∨ w = flip a j := by
  have hij : i ≠ j := by rintro rfl; exact hab (ha.symm.trans hb)
  have hd₁ : a i ≠ b i := by rw [← ha, ← hb]; simp [flip, CrownMask.toggle, hij]
  have hd₂ : a j ≠ b j := by rw [← ha, ← hb]; simp [flip, CrownMask.toggle, hij.symm]
  have hback : w = flip a s := by rw [← hwa, flip_flip]
  by_cases hs : i=s
  · exact Or.inl (hs ▸ hback)
  by_cases hs' : j=s
  · exact Or.inr (hs' ▸ hback)
  have hwi : w i = a i := by rw [← hwa]; simp [flip, CrownMask.toggle, hs]
  have hwj : w j = a j := by rw [← hwa]; simp [flip, CrownMask.toggle, hs']
  have ei := diff_index hwb (fun h => hd₁ (hwi.symm.trans h))
  have ej := diff_index hwb (fun h => hd₂ (hwj.symm.trans h))
  exact (hij (ei.trans ej.symm)).elim

theorem common_three {k : ℕ} {a b v w z : Fin k → Bool} {i j s t d e : Fin k}
    (ha : flip v i = a) (hb : flip v j = b) (hab : a ≠ b)
    (hwa : flip w s = a) (hwb : flip w t = b)
    (hza : flip z d = a) (hzb : flip z e = b) : v=w ∨ v=z ∨ w=z := by
  have hvi : v = flip a i := by rw [← ha, flip_flip]
  rcases common ha hb hab hwa hwb with hw | hw
  · exact Or.inl (hvi.trans hw.symm)
  rcases common ha hb hab hza hzb with hz | hz
  · exact Or.inr (Or.inl (hvi.trans hz.symm))
  · exact Or.inr (Or.inr (hw.trans hz.symm))

end CrownCube

namespace CrownPicks

open CrownCube
variable {k n : ℕ}

noncomputable def mark (hk : 0 < k) (s : Finset (Fin k)) : Fin k :=
  if h : ∃ j, j ∉ s then Classical.choose h else ⟨0, hk⟩

theorem mark_notMem (hk : 0 < k) {s : Finset (Fin k)} (h : s.card < k) : mark hk s ∉ s := by
  have hh : s.card < (Finset.univ : Finset (Fin k)).card := by simpa using h
  obtain ⟨e, _, he⟩ := Finset.exists_mem_notMem_of_card_lt_card hh
  have ex : ∃ j : Fin k, j ∉ s := ⟨e, he⟩
  simpa [mark, ex] using Classical.choose_spec ex

theorem across (code : Fin n → Fin k → Bool) (keep : Bool → Fin n → Finset (Fin k))
    (sep : ∀ i l : Fin n, i ≠ l → ∃ j : Fin k,
      j ∈ keep false i ∧ j ∈ keep true l ∧ code i j ≠ code l j)
    {i l : Fin n} {p q : Fin k} (hi : p ∉ keep false i) (hl : q ∉ keep true l) (hn : i ≠ l) :
    CrownCube.flip (code i) p ≠ CrownCube.flip (code l) q := by
  obtain ⟨j, h1, h2, hj⟩ := sep i l hn
  have hp : j ≠ p := fun e => hi (e ▸ h1)
  have hq : j ≠ q := fun e => hl (e ▸ h2)
  intro h
  apply hj
  simpa [CrownCube.flip, CrownMask.toggle, hp, hq] using congrFun h j

end CrownPicks

namespace CrownCount


theorem card_le_two {ι α : Type*} (H : Finset α) (A : Finset ι)
    (left right : ι → α) (hH : H.card ≤ 2)
    (hmem : ∀ i ∈ A, left i ∈ H ∧ right i ∈ H)
    (hcross : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → left i ≠ right j)
    (hpair : ∀ a ∈ H, ∀ b ∈ H, a ≠ b →
      ∀ i ∈ A, ∀ j ∈ A, ∀ m ∈ A,
        left i = a → left j = a → left m = a →
        right i = b → right j = b → right m = b →
        i = j ∨ i = m ∨ j = m) :
    A.card ≤ 2 := by
  classical
  by_contra hA
  have hlarge : 2 < A.card := Nat.lt_of_not_ge hA
  obtain ⟨i, hi, j, hj, hij, hleft⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to (f := left)
      (lt_of_le_of_lt hH hlarge) (fun _ hx => (hmem _ hx).1)
  have hab : left i ≠ right i := by
    rw [hleft]
    exact hcross j hj i hi hij.symm
  have hholes : ({left i, right i} : Finset α) = H := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact (hmem i hi).1
      · exact (hmem i hi).2
    · rw [Finset.card_pair hab]
      exact hH
  have hclassify (x : α) (hx : x ∈ H) : x = left i ∨ x = right i := by
    rw [← hholes] at hx
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hx
  have hsmall : ({i, j} : Finset ι).card < A.card := by
    rw [Finset.card_pair hij]
    exact hlarge
  obtain ⟨m, hm, hmout⟩ := Finset.exists_mem_notMem_of_card_lt_card hsmall
  have hmi : m ≠ i := fun h => hmout (by simp [h])
  have hmj : m ≠ j := fun h => hmout (by simp [h])
  have hrj : right j = right i :=
    (hclassify (right j) (hmem j hj).2).resolve_left (hcross i hi j hj hij).symm
  have hrm : right m = right i :=
    (hclassify (right m) (hmem m hm).2).resolve_left (hcross i hi m hm hmi.symm).symm
  have hlm : left m = left i :=
    (hclassify (left m) (hmem m hm).1).resolve_right (hcross m hm i hi hmi)
  rcases hpair (left i) (hmem i hi).1 (right i) (hmem i hi).2 hab
      i hi j hj m hm rfl hleft.symm hlm rfl hrj hrm with h | h | h
  · exact hij h
  · exact hmi h.symm
  · exact hmj h.symm

end CrownCount

namespace CrownJoin

open CrownCube CrownPicks

theorem second {k n : ℕ} (hk : 0 < k) (code : Fin n → Fin k → Bool)
    (keep : Bool → Fin n → Finset (Fin k))
    (sep : ∀ i l : Fin n, i ≠ l → ∃ j : Fin k,
      j ∈ keep false i ∧ j ∈ keep true l ∧ code i j ≠ code l j)
    (hi : Function.Injective code) (H : Finset (Fin k → Bool)) (hH : H.card ≤ 2)
    (missing : ∀ side i j, j ∉ keep side i → CrownCube.flip (code i) j ∈ H) :
    (Finset.univ.filter (fun i : Fin n =>
      (keep false i).card < k ∧ (keep true i).card < k)).card ≤ 2 := by
  classical
  let A := Finset.univ.filter (fun i : Fin n =>
    (keep false i).card < k ∧ (keep true i).card < k)
  let p (s : Bool) (i : Fin n) := mark hk (keep s i)
  let v (s : Bool) (i : Fin n) := CrownCube.flip (code i) (p s i)
  have om (s : Bool) {i : Fin n} (h : i ∈ A) : p s i ∉ keep s i := by
    obtain ⟨hl, hr⟩ := (Finset.mem_filter.mp h).2
    cases s
    · exact mark_notMem hk hl
    · exact mark_notMem hk hr
  apply CrownCount.card_le_two H A (v false) (v true) hH
  · intro i h
    exact ⟨missing false i _ (om false h), missing true i _ (om true h)⟩
  · intro i iA j jA ne
    exact across code keep sep (om false iA) (om true jA) ne
  · intro a _ b _ hab i _ j _ m _ hia hja hma hib hjb hmb
    have eqv : code i = code j ∨ code i = code m ∨ code j = code m :=
      common_three (i := p false i) (j := p true i) (s := p false j) (t := p true j)
        (d := p false m) (e := p true m) hia hib hab hja hjb hma hmb
    rcases eqv with h | h | h
    · exact Or.inl (hi h)
    · exact Or.inr (Or.inl (hi h))
    · exact Or.inr (Or.inr (hi h))

end CrownJoin

end PEqualNP.Outside.L_lib_1693_aux

open PEqualNP.Outside.L_lib_1693_aux in
theorem PEqualNP.Outside.L_lib_1693 : (∀ (k : Nat), 3 ≤ k →
  let n := 2^k-2
  ∀ (code : Fin n → Fin k → Bool) (keep : Bool → Fin n → Finset (Fin k)),
    (∀ i l : Fin n, i ≠ l → ∃ j : Fin k,
      j ∈ keep false i ∧ j ∈ keep true l ∧ code i j ≠ code l j) →
    (∀ side i, k ≤ (keep side i).card + 1) ∧
    (Finset.univ.filter (fun i : Fin n =>
      (keep false i).card < k ∧ (keep true i).card < k)).card ≤ 2) := by
  intro k hk n code keep sep
  refine ⟨CrownMask.keep_card_add_one_ge sep rfl, ?_⟩
  apply CrownJoin.second (by omega) code keep sep (CrownMask.code_injective sep)
    (CrownMask.H code) (CrownMask.card_H_le_two sep rfl)
  intro side i j hj
  exact CrownMask.toggle_mem_H sep side i hj
