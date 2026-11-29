import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2832_aux

abbrev Coarse (m : Nat) := Fin (m+1) × Fin (m+1)
abbrev Fine (m : Nat) := Fin (2*m+1) × Fin (2*m+1)

def coarseAdj {m : Nat} (i j : Coarse m) : Prop :=
  (i.1.val+1 = j.1.val ∧ i.2 = j.2) ∨ (i.2.val+1 = j.2.val ∧ i.1 = j.1)

def fineAdj {m : Nat} (i j : Fine m) : Prop :=
  (i.1.val+1 = j.1.val ∧ i.2 = j.2) ∨ (i.2.val+1 = j.2.val ∧ i.1 = j.1)

abbrev Edge (m : Nat) := {ij : Coarse m × Coarse m // coarseAdj ij.1 ij.2}

def emb {m : Nat} (i : Coarse m) : Fine m :=
  (⟨2*i.1.val, by have := i.1.isLt; omega⟩, ⟨2*i.2.val, by have := i.2.isLt; omega⟩)

def group {m : Nat} (w : Fine m) : Coarse m :=
  (⟨w.1.val/2, by have := w.1.isLt; omega⟩, ⟨w.2.val/2, by have := w.2.isLt; omega⟩)

def mid {m : Nat} (e : Edge m) : Fine m :=
  (⟨e.val.1.1.val+e.val.2.1.val, by have := e.val.1.1.isLt; have := e.val.2.1.isLt; omega⟩,
   ⟨e.val.1.2.val+e.val.2.2.val, by have := e.val.1.2.isLt; have := e.val.2.2.isLt; omega⟩)

def first {m : Nat} (e : Edge m) (i j : Fine m) : Prop := i = emb e.val.1 ∧ j = mid e

def second {m : Nat} (e : Edge m) (i j : Fine m) : Prop := i = mid e ∧ j = emb e.val.2

def face {m : Nat} (i j : Fine m) : Prop :=
  i.1.val % 2 = 0 ∧ i.2.val % 2 = 1 ∧ i.1.val + 1 = j.1.val ∧ i.2 = j.2

def anchor {m : Nat} (w : Fine m) : Fine m :=
  if w.1.val % 2 = 1 ∧ w.2.val % 2 = 1 then
    (⟨w.1.val - 1, by have := w.1.isLt; omega⟩, w.2)
  else w

lemma group_emb {m : Nat} (i : Coarse m) : group (emb i) = i := by
  apply Prod.ext <;> apply Fin.ext <;> simp [emb, group]

lemma emb_group_even {m : Nat} (w : Fine m) (hx : w.1.val % 2 = 0) (hy : w.2.val % 2 = 0) :
    emb (group w) = w := by
  apply Prod.ext <;> apply Fin.ext <;> simp [emb, group] <;> omega

lemma edgeCoords {m : Nat} (e : Edge m) :
    (e.val.1.1.val+1 = e.val.2.1.val ∧ e.val.1.2.val = e.val.2.2.val) ∨
    (e.val.2.1.val = e.val.1.1.val ∧ e.val.1.2.val+1 = e.val.2.2.val) := by
  rcases e.property with ⟨a,b⟩ | ⟨a,b⟩
  · exact Or.inl ⟨a, congrArg Fin.val b⟩
  · exact Or.inr ⟨(congrArg Fin.val b).symm, a⟩

lemma group_mid {m : Nat} (e : Edge m) : group (mid e) = e.val.1 := by
  rcases edgeCoords e with ⟨a,b⟩ | ⟨a,b⟩ <;>
    apply Prod.ext <;> apply Fin.ext <;> simp [group, mid] <;> omega

lemma mid_parities {m : Nat} (e : Edge m) :
    ((mid e).1.val % 2 = 1 ∧ (mid e).2.val % 2 = 0) ∨
    ((mid e).1.val % 2 = 0 ∧ (mid e).2.val % 2 = 1) := by
  rcases edgeCoords e with ⟨a,b⟩ | ⟨a,b⟩
  · left; simp [mid]; omega
  · right; simp [mid]; omega

lemma mid_injective {m : Nat} : Function.Injective (mid : Edge m → Fine m) := by
  intro e f h
  have tail : e.val.1 = f.val.1 := by simpa only [group_mid] using congrArg group h
  have hx := congrArg (fun w : Fine m => w.1.val) h
  have hy := congrArg (fun w : Fine m => w.2.val) h
  change e.val.1.1.val + e.val.2.1.val = f.val.1.1.val + f.val.2.1.val at hx
  change e.val.1.2.val + e.val.2.2.val = f.val.1.2.val + f.val.2.2.val at hy
  have htx := congrArg (fun w : Coarse m => w.1.val) tail
  have hty := congrArg (fun w : Coarse m => w.2.val) tail
  apply Subtype.ext
  exact Prod.ext tail (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))

lemma mid_ne_emb {m : Nat} (e : Edge m) (i : Coarse m) : mid e ≠ emb i := by
  intro h
  rcases mid_parities e with ⟨p,_⟩ | ⟨_,p⟩
  · rw [h] at p; simp [emb] at p
  · rw [h] at p; simp [emb] at p

lemma halves {m : Nat} (e : Edge m) :
    fineAdj (emb e.val.1) (mid e) ∧ fineAdj (mid e) (emb e.val.2) := by
  rcases edgeCoords e with ⟨a,b⟩ | ⟨a,b⟩
  · constructor <;> left <;> constructor
    · simp [emb, mid]; omega
    · apply Fin.ext; simp [emb, mid]; omega
    · simp [emb, mid]; omega
    · apply Fin.ext; simp [emb, mid]; omega
  · constructor <;> right <;> constructor
    · simp [emb, mid]; omega
    · apply Fin.ext; simp [emb, mid]; omega
    · simp [emb, mid]; omega
    · apply Fin.ext; simp [emb, mid]; omega

lemma first_group {m : Nat} {e : Edge m} {i j : Fine m} (h : first e i j) : group i = group j := by
  obtain ⟨rfl,rfl⟩ := h
  simp only [group_emb, group_mid]

lemma face_group {m : Nat} {i j : Fine m} (h : face i j) : group i = group j := by
  obtain ⟨a, _, b, c⟩ := h
  apply Prod.ext <;> apply Fin.ext
  · simp [group]; omega
  · simp [group, c]

lemma anchor_mid {m : Nat} (e : Edge m) : anchor (mid e) = mid e := by
  rcases mid_parities e with ⟨a,b⟩ | ⟨a,b⟩ <;> simp [anchor, a, b]

lemma anchor_emb {m : Nat} (i : Coarse m) : anchor (emb i) = emb i := by
  simp [anchor, emb]

lemma face_anchor {m : Nat} {i j : Fine m} (h : face i j) : anchor i = anchor j := by
  obtain ⟨a,b,c,d⟩ := h
  have p : j.1.val % 2 = 1 := by omega
  have q : j.2.val % 2 = 1 := by simpa [d] using b
  simp [anchor,a,p,q]
  exact Prod.ext (Fin.ext (by simp; omega)) d

lemma mid_exists {m : Nat} (w : Fine m)
    (hw : (w.1.val % 2 = 1 ∧ w.2.val % 2 = 0) ∨
          (w.1.val % 2 = 0 ∧ w.2.val % 2 = 1)) :
    ∃ e : Edge m, mid e = w ∧ e.val.1 = group w := by
  rcases hw with ⟨hx,hy⟩ | ⟨hx,hy⟩
  · let a := group w
    have hx' : a.1.val+1 < m+1 := by
      have := w.1.isLt
      simp [a,group]; omega
    let b : Coarse m := (⟨a.1.val+1,hx'⟩,a.2)
    let e : Edge m := ⟨(a,b), Or.inl ⟨rfl,rfl⟩⟩
    refine ⟨e, ?_, rfl⟩
    apply Prod.ext <;> apply Fin.ext <;> simp [e,b,a,mid,group] <;> omega
  · let a := group w
    have hy' : a.2.val+1 < m+1 := by
      have := w.2.isLt
      simp [a,group]; omega
    let b : Coarse m := (a.1,⟨a.2.val+1,hy'⟩)
    let e : Edge m := ⟨(a,b), Or.inr ⟨rfl,rfl⟩⟩
    refine ⟨e, ?_, rfl⟩
    apply Prod.ext <;> apply Fin.ext <;> simp [e,b,a,mid,group] <;> omega



noncomputable def tag {m : Nat} (i j : Fine m) : Option (Edge m) := by
  classical
  exact if h : ∃ e, second e i j then some h.choose else none

noncomputable def mode {m : Nat} (sign : Edge m → Bool) (i j : Fine m) : Fin 3 := by
  classical
  exact if h : ∃ e, first e i j then
    (if sign h.choose then 0 else 1)
  else if face i j then 0 else 2

lemma tag_iff {m : Nat} {i j : Fine m} {e : Edge m} :
    tag i j = some e ↔ second e i j := by
  classical
  by_cases h : ∃ f, second f i j
  · simp only [tag, dif_pos h, Option.some.injEq]
    constructor
    · intro he
      exact he ▸ h.choose_spec
    · intro he
      exact mid_injective (h.choose_spec.1.symm.trans he.1)
  · have hn : ¬second e i j := fun he => h ⟨e, he⟩
    simp [tag, h, hn]

lemma tag_none {m : Nat} {i j : Fine m} :
    tag i j = none ↔ ¬ ∃ f, second f i j := by
  classical
  by_cases h : ∃ f, second f i j <;> simp [tag, h]

lemma tag_unique {m : Nat} (e : Edge m) : ∃! ij : Fine m × Fine m, tag ij.1 ij.2 = some e := by
  refine ⟨(mid e, emb e.val.2), tag_iff.2 ⟨rfl,rfl⟩, ?_⟩
  intro ij h
  exact Prod.ext (tag_iff.1 h).1 (tag_iff.1 h).2

lemma first_untagged {m : Nat} {i j : Fine m} {e : Edge m} (h : first e i j) : tag i j = none := by
  apply tag_none.2
  rintro ⟨f,hf⟩
  exact mid_ne_emb f e.val.1 (hf.1.symm.trans h.1)

lemma face_untagged {m : Nat} {i j : Fine m} (h : face i j) : tag i j = none := by
  apply tag_none.2
  rintro ⟨f,hf⟩
  obtain ⟨a,_,b,_⟩ := h
  have r : j.1.val % 2 = 1 := by omega
  rw [hf.2] at r
  simp [emb] at r

lemma mode_first {m : Nat} (sign : Edge m → Bool) {e : Edge m} {i j : Fine m}
    (h : first e i j) : mode sign i j = (if sign e then 0 else 1) := by
  classical
  have ex : ∃ f, first f i j := ⟨e,h⟩
  have he := mid_injective (ex.choose_spec.2.symm.trans h.2)
  simp [mode,ex,he]

lemma face_no_first {m : Nat} {i j : Fine m} (h : face i j) : ¬ ∃ e, first e i j := by
  rintro ⟨e,he⟩
  have q := h.2.1
  rw [he.1] at q
  simp [emb] at q

lemma mode_face {m : Nat} (sign : Edge m → Bool) {i j : Fine m} (h : face i j) : mode sign i j = 0 := by
  classical
  simp [mode, face_no_first h, h]

lemma pure_iff {m : Nat} (sign : Edge m → Bool) (i j : Fine m) :
    (fineAdj i j ∧ tag i j = none ∧ mode sign i j ≠ 2) ↔
       (∃ e, first e i j) ∨ face i j := by
  classical
  by_cases h : ∃ e, first e i j
  · obtain ⟨e,he⟩ := h
    constructor
    · intro _; exact Or.inl ⟨e,he⟩
    · intro _
      refine ⟨?_, first_untagged he, ?_⟩
      · rw [he.1,he.2]; exact (halves e).1
      · rw [mode_first sign he]
        cases sign e <;> decide
  · by_cases f : face i j
    · constructor
      · intro _; exact Or.inr f
      · intro _
        have adj : fineAdj i j := Or.inl ⟨f.2.2.1,f.2.2.2⟩
        exact ⟨adj, face_untagged f, by rw [mode_face sign f]; decide⟩
    · simp [mode,h,f]

noncomputable def liftBit {m : Nat} (sign : Edge m → Bool) (b : Coarse m → Bool) (w : Fine m) : Bool := by
  classical
  exact if h : ∃ e, anchor w = mid e then Bool.xor (b h.choose.val.1) (!(sign h.choose))
  else b (group w)

lemma liftBit_emb {m : Nat} (sign : Edge m → Bool) (b : Coarse m → Bool) (i : Coarse m) :
    liftBit sign b (emb i) = b i := by
  classical
  have hn : ¬ ∃ e, anchor (emb i) = mid e := by
    rintro ⟨e,he⟩
    exact mid_ne_emb e i ((anchor_emb i).symm.trans he).symm
  simp [liftBit,hn,group_emb]

lemma liftBit_mid {m : Nat} (sign : Edge m → Bool) (b : Coarse m → Bool) (e : Edge m) :
    liftBit sign b (mid e) = Bool.xor (b e.val.1) (!(sign e)) := by
  classical
  have ex : ∃ f, anchor (mid e) = mid f := ⟨e, anchor_mid e⟩
  have eq := mid_injective (ex.choose_spec.symm.trans (anchor_mid e))
  simp [liftBit,ex,eq]

lemma liftBit_face {m : Nat} (sign : Edge m → Bool) (b : Coarse m → Bool) {i j : Fine m}
    (h : face i j) : liftBit sign b i = liftBit sign b j := by
  classical
  simp [liftBit, face_anchor h, face_group h]

def bitHeight (a : Bool) : ℤ :=
  if a then 1 else 0

theorem parityFromHalves (hT hM hH : ℤ) (a b s : Bool)
    (hTail : hT % 2 = bitHeight a)
    (hHead : hH % 2 = bitHeight b)
    (_hBound : |hM - hT| ≤ 1)
    (hSecond : |hH - hM| = 1)
    (hFirst : if s then hM - hT = 0 else |hM - hT| = 1) :
    Bool.xor a b = s := by
  have unitDiff (d : ℤ) (h : |d| = 1) : d = 1 ∨ d = -1 := by
    by_cases hd : 0 ≤ d
    · rw [abs_of_nonneg hd] at h
      exact Or.inl h
    · rw [abs_of_neg (lt_of_not_ge hd)] at h
      exact Or.inr (by omega)
  have hSecondStep := unitDiff (hH - hM) hSecond
  have hTailDiv : bitHeight a + 2*(hT/2) = hT := by omega
  have hHeadDiv : bitHeight b + 2*(hH/2) = hH := by omega
  cases s
  · change |hM - hT| = 1 at hFirst
    have hFirstStep := unitDiff (hM - hT) hFirst
    cases a <;> cases b <;>
      simp [bitHeight, Bool.xor] at hTailDiv hHeadDiv ⊢ <;>
      rcases hFirstStep with hFirstPos | hFirstNeg <;>
      rcases hSecondStep with hSecondPos | hSecondNeg <;> omega
  · change hM - hT = 0 at hFirst
    cases a <;> cases b <;>
      simp [bitHeight, Bool.xor] at hTailDiv hHeadDiv ⊢ <;>
      rcases hSecondStep with hSecondPos | hSecondNeg <;> omega

theorem bitHeightLift (a b s : Bool) :
    let hM := bitHeight (Bool.xor a (!s))
    |bitHeight b - bitHeight a| ≤ 1 ∧
      (if s then hM - bitHeight a = 0 else |hM - bitHeight a| = 1) ∧
      (Bool.xor a b = s → |bitHeight b - hM| = 1) := by
  cases a <;> cases b <;> cases s <;> decide

private def gridConnect2832Step {m : ℕ} (First Face : Fine m → Fine m → Prop)
    (u v : Fine m) : Prop :=
  (First u v ∨ Face u v) ∨ (First v u ∨ Face v u)

private theorem gridConnect2832_iff {m : ℕ}
    (First Face : Fine m → Fine m → Prop)
    (emb_group_even : ∀ w : Fine m, w.1.val % 2 = 0 → w.2.val % 2 = 0 →
      emb (group w) = w)
    (mid_exists : ∀ w : Fine m,
      ((w.1.val % 2 = 1 ∧ w.2.val % 2 = 0) ∨
       (w.1.val % 2 = 0 ∧ w.2.val % 2 = 1)) →
      ∃ e : Edge m, mid e = w ∧ e.val.1 = group w)
    (first_mid : ∀ e : Edge m, First (emb e.val.1) (mid e))
    (first_group : ∀ {u v}, First u v → group u = group v)
    (face_group : ∀ {u v}, Face u v → group u = group v)
    (face_anchor : ∀ w : Fine m, w.1.val % 2 = 1 → w.2.val % 2 = 1 →
      ∃ a : Fine m, a.1.val % 2 = 0 ∧ a.2.val % 2 = 1 ∧ Face a w)
    (i j : Fine m) :
    Relation.ReflTransGen (gridConnect2832Step First Face) i j ↔ group i = group j := by
  constructor
  · intro h
    induction h with
    | refl => rfl
    | tail _ hstep ih =>
        unfold gridConnect2832Step at hstep
        rcases hstep with (h | h) | (h | h)
        · exact ih.trans (first_group h)
        · exact ih.trans (face_group h)
        · exact ih.trans (first_group h).symm
        · exact ih.trans (face_group h).symm
  · intro hij
    let R := gridConnect2832Step First Face
    have midpointPaths (w : Fine m)
        (hw : (w.1.val % 2 = 1 ∧ w.2.val % 2 = 0) ∨
              (w.1.val % 2 = 0 ∧ w.2.val % 2 = 1)) :
        Relation.ReflTransGen R (emb (group w)) w ∧
        Relation.ReflTransGen R w (emb (group w)) := by
      obtain ⟨e, hm, he⟩ := mid_exists w hw
      have hforward : R (emb e.val.1) (mid e) := Or.inl (Or.inl (first_mid e))
      have hback : R (mid e) (emb e.val.1) := Or.inr (Or.inl (first_mid e))
      rw [← he, ← hm]
      exact ⟨.single hforward, .single hback⟩
    have paths (w : Fine m) :
        Relation.ReflTransGen R (emb (group w)) w ∧
        Relation.ReflTransGen R w (emb (group w)) := by
      by_cases h₁ : w.1.val % 2 = 0
      · by_cases h₂ : w.2.val % 2 = 0
        · rw [emb_group_even w h₁ h₂]
          exact ⟨.refl, .refl⟩
        · exact midpointPaths w (Or.inr ⟨h₁, by omega⟩)
      · have h₁' : w.1.val % 2 = 1 := by omega
        by_cases h₂ : w.2.val % 2 = 0
        · exact midpointPaths w (Or.inl ⟨h₁', h₂⟩)
        · obtain ⟨a, ha₁, ha₂, hf⟩ := face_anchor w h₁' (by omega)
          obtain ⟨hfrom, hto⟩ := midpointPaths a (Or.inr ⟨ha₁, ha₂⟩)
          have hforward : R a w := Or.inl (Or.inr hf)
          have hback : R w a := Or.inr (Or.inr hf)
          rw [← face_group hf]
          exact ⟨hfrom.tail hforward, Relation.ReflTransGen.head hback hto⟩
    have hi := (paths i).2
    rw [hij] at hi
    exact hi.trans (paths j).1

lemma face_source {m : Nat} (w : Fine m) (hx : w.1.val % 2 = 1) (hy : w.2.val % 2 = 1) :
    ∃ a : Fine m, a.1.val % 2 = 0 ∧ a.2.val % 2 = 1 ∧ face a w := by
  let a : Fine m := (⟨w.1.val-1,by have := w.1.isLt; omega⟩, w.2)
  have he : a.1.val % 2 = 0 := by dsimp [a]; omega
  exact ⟨a,he,hy,he,hy,by dsimp [a]; omega,rfl⟩

lemma connected_groups {m : Nat} (sign : Edge m → Bool) (i j : Fine m) :
    Relation.ReflTransGen (fun a b =>
      (fineAdj a b ∧ tag a b = none ∧ mode sign a b ≠ 2) ∨
      (fineAdj b a ∧ tag b a = none ∧ mode sign b a ≠ 2)) i j ↔ group i = group j := by
  let First : Fine m → Fine m → Prop := fun a b => ∃ e, first e a b
  have hx := gridConnect2832_iff First (@face m) emb_group_even mid_exists
    (fun e => ⟨e,rfl,rfl⟩) (fun {_ _} ⟨e,he⟩ => first_group he)
    (fun {_ _} h => face_group h) face_source i j
  have relations (a b : Fine m) : gridConnect2832Step First (@face m) a b ↔
      (fineAdj a b ∧ tag a b = none ∧ mode sign a b ≠ 2) ∨
      (fineAdj b a ∧ tag b a = none ∧ mode sign b a ≠ 2) := by
    unfold gridConnect2832Step First
    rw [pure_iff sign a b, pure_iff sign b a]
  constructor
  · intro h
    exact hx.1 (Relation.ReflTransGen.mono (fun a b hr => (relations a b).2 hr) i j h)
  · intro h
    exact Relation.ReflTransGen.mono (fun a b hr => (relations a b).1 hr) i j (hx.2 h)

lemma heights_iff {m : Nat} (sign : Edge m → Bool) (D : Finset (Edge m)) (b : Coarse m → Bool) :
    (∀ e ∈ D, Bool.xor (b e.val.1) (b e.val.2) = sign e) ↔
    ∃ h : Fine m → ℤ, (∀ i, h (emb i) % 2 = bitHeight (b i)) ∧
      ∀ i j, fineAdj i j →
        |h j - h i| ≤ 1 ∧
          (tag i j).elim ((mode sign i j = 0 → h j - h i = 0) ∧
            (mode sign i j = 1 → |h j - h i| = 1))
            (fun e => e ∈ D → |h j - h i| = 1) := by
  classical
  constructor
  · intro ok
    let h : Fine m → ℤ := fun w => bitHeight (liftBit sign b w)
    refine ⟨h, ?_, ?_⟩
    · intro i
      change bitHeight (liftBit sign b (emb i)) % 2 = _
      rw [liftBit_emb]
      cases b i <;> decide
    · intro i j _
      refine ⟨(bitHeightLift (liftBit sign b i) (liftBit sign b j) false).1, ?_⟩
      cases ht : tag i j with
      | some e =>
        change e ∈ D → |h j - h i| = 1
        intro he
        obtain ⟨rfl,rfl⟩ := tag_iff.1 ht
        simp only [h, liftBit_emb, liftBit_mid]
        exact (bitHeightLift _ _ _).2.2 (ok e he)
      | none =>
        change (mode sign i j = 0 → h j - h i = 0) ∧
          (mode sign i j = 1 → |h j - h i| = 1)
        by_cases ex : ∃ e, first e i j
        · obtain ⟨e,hh⟩ := ex
          rw [mode_first sign hh]
          obtain ⟨rfl,rfl⟩ := hh
          simp only [h,liftBit_emb,liftBit_mid]
          have hp := (bitHeightLift (b e.val.1) (b e.val.2) (sign e)).2.1
          cases hs : sign e <;> simpa [hs] using hp
        · by_cases hf : face i j
          · have he : h i = h j := congrArg bitHeight (liftBit_face sign b hf)
            simp [mode_face sign hf, he]
          · simp [mode,ex,hf]
  · rintro ⟨h,hb,hw⟩ e he
    have hfirst := hw (emb e.val.1) (mid e) (halves e).1
    have hsecond := hw (mid e) (emb e.val.2) (halves e).2
    have hf : first e (emb e.val.1) (mid e) := ⟨rfl,rfl⟩
    have ht : tag (mid e) (emb e.val.2) = some e := tag_iff.2 ⟨rfl,rfl⟩
    rw [ht] at hsecond
    have hend : |h (emb e.val.2) - h (mid e)| = 1 := hsecond.2 he
    have mode₁ := hfirst.2
    rw [first_untagged hf,mode_first sign hf] at mode₁
    have hbegin : if sign e then h (mid e) - h (emb e.val.1) = 0
        else |h (mid e) - h (emb e.val.1)| = 1 := by
      cases hs : sign e
      · exact mode₁.2 (by simp [hs])
      · exact mode₁.1 (by simp [hs])
    exact parityFromHalves _ _ _ _ _ _ (hb _) (hb _) hfirst.1 hend hbegin

end PEqualNP.Outside.L_lib_2832_aux

open PEqualNP.Outside.L_lib_2832_aux in

theorem PEqualNP.Outside.L_lib_2832 : (letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
∀ m : ℕ,
  let V := Fin (m+1) × Fin (m+1)
  let edge := fun (i j : V) =>
    (i.1.val+1 = j.1.val ∧ i.2 = j.2) ∨ (i.2.val+1 = j.2.val ∧ i.1 = j.1)
  let E := {ij : V × V // edge ij.1 ij.2}
  let W := Fin (2*m+1) × Fin (2*m+1)
  let adj := fun (i j : W) =>
    (i.1.val+1 = j.1.val ∧ i.2 = j.2) ∨ (i.2.val+1 = j.2.val ∧ i.1 = j.1)
  ∀ sign : E → Bool,
    ∃ (emb : V → W) (group : W → V) (tag : W → W → Option E) (mode : W → W → Fin 3),
      (∀ i, (emb i).1.val = 2*i.1.val ∧ (emb i).2.val = 2*i.2.val ∧ group (emb i) = i) ∧
      (∀ i j e, tag i j = some e → adj i j) ∧ (∀ e, ∃! ij : W × W, tag ij.1 ij.2 = some e) ∧
      let pure := fun (i j : W) => adj i j ∧ tag i j = none ∧ mode i j ≠ 2
      (∀ i j, Relation.ReflTransGen (fun a b => pure a b ∨ pure b a) i j ↔ group i = group j) ∧
      ∀ (D : Finset E) (b : V → Bool),
        (∀ e ∈ D, Bool.xor (b e.val.1) (b e.val.2) = sign e) ↔
        ∃ h : W → ℤ, (∀ i, h (emb i) % 2 = (if b i then 1 else 0)) ∧
          ∀ i j, adj i j →
            let d := h j - h i
            |d| ≤ 1 ∧
              (tag i j).elim ((mode i j = 0 → d = 0) ∧ (mode i j = 1 → |d| = 1))
                (fun e => e ∈ D → |d| = 1)) := by

  classical
  intro m
  dsimp only
  intro sign
  refine ⟨emb, group, tag, mode sign, ?_, ?_, tag_unique, connected_groups sign, ?_⟩
  · intro i
    exact ⟨rfl,rfl,group_emb i⟩
  · intro i j e h
    obtain ⟨rfl,rfl⟩ := tag_iff.1 h
    exact (halves e).2
  · intro D b
    constructor
    · intro hx
      obtain ⟨h, hb, hw⟩ := (heights_iff sign D b).1 hx
      refine ⟨h, ?_, hw⟩
      intro i
      cases hc : b i <;> simpa [hc, bitHeight] using hb i
    · rintro ⟨h, hb, hw⟩
      apply (heights_iff sign D b).2
      refine ⟨h, ?_, hw⟩
      intro i
      cases hc : b i <;> simpa [hc, bitHeight] using hb i

