import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2028

-- Each forbidden color pair is represented by a path with restricted interior lists.
def third (a b : Fin 3) : Fin 3 :=
  if a ≠ 0 ∧ b ≠ 0 then 0 else if a ≠ 1 ∧ b ≠ 1 then 1 else 2

def pathMask (a b : Fin 3) (i : Fin 3) (c : Fin 3) : Bool :=
  let p := if a = 0 then 1 else 0
  let q := third a p
  let t := third a b
  if a = b then
    if i = 0 then decide (c = a ∨ c = p)
    else if i = 1 then decide (c = p ∨ c = q)
    else decide (c = q ∨ c = b)
  else
    if i = 0 then decide (c = a ∨ c = t)
    else if i = 1 then decide (c = t ∨ c = b)
    else decide (c = 0)

def pathSrc (a b : Fin 3) (e : Fin 4) : Sum Bool (Fin 3) :=
  if e = 0 then .inl false
  else if e = 1 then .inr 0
  else if e = 2 ∨ a ≠ b then .inr 1
  else .inr 2

def pathDst (a b : Fin 3) (e : Fin 4) : Sum Bool (Fin 3) :=
  if e = 0 then .inr 0
  else if e = 1 then .inr 1
  else if e = 2 ∧ a = b then .inr 2
  else .inl true

lemma path_correct :
    ∀ a b x y : Fin 3, (¬ (x = a ∧ y = b)) ↔
      ∃ g : Fin 3 → Fin 3,
        (∀ i, pathMask a b i (g i) = true) ∧
        (∀ e,
          Sum.elim (fun z => if z then y else x) g (pathSrc a b e) ≠
          Sum.elim (fun z => if z then y else x) g (pathDst a b e)) := by
  decide +kernel

lemma path_proper :
    ∀ a b i : Fin 3, ¬ ∀ c, pathMask a b i c = true := by
  decide +kernel

abbrev Clause (V : Type) := (V × Fin 3) × (V × Fin 3)

def Holds {V : Type} (col : V → Fin 3) (q : Clause V) : Prop :=
  ¬ (col q.1.1 = q.1.2 ∧ col q.2.1 = q.2.2)

def mapClause {U V : Type} (i : U → V) (q : Clause U) : Clause V :=
  ((i q.1.1, q.1.2), (i q.2.1, q.2.2))

lemma holds_map {U V : Type} (i : U → V) (col : V → Fin 3) (q : Clause U) :
    Holds col (mapClause i q) ↔ Holds (col ∘ i) q := Iff.rfl

lemma compile {k : Nat} {A E : Type} [Fintype A] [Fintype E]
    (mask : A → Fin 3 → Bool) (qs : E → Clause (Sum (Fin k) A)) :
    ∃ (src dst : Fin (Fintype.card E * 4) → Sum (Fin k) (Fin (Fintype.card A + Fintype.card E * 3)))
      (allow : Fin (Fintype.card A + Fintype.card E * 3) → Fin 3 → Bool),
      ((Finset.univ : Finset (Fin (Fintype.card A + Fintype.card E * 3))).filter
        (fun v => ∀ c, allow v c = true)).card ≤
          ((Finset.univ : Finset A).filter (fun v => ∀ c, mask v c = true)).card ∧
      ∀ x : Fin k → Fin 3,
        (∃ f : A → Fin 3, (∀ v, mask v (f v) = true) ∧
          ∀ e, Holds (Sum.elim x f) (qs e)) ↔
        ∃ f : Fin (Fintype.card A + Fintype.card E * 3) → Fin 3,
          (∀ v, allow v (f v) = true) ∧
          ∀ e, Sum.elim x f (src e) ≠ Sum.elim x f (dst e) := by
  classical
  let P := Sum A (E × Fin 3)
  let pe : P ≃ Fin (Fintype.card A + Fintype.card E * 3) :=
    (Fintype.equivFin P).trans (finCongr (by simp [P]))
  let ee : (E × Fin 4) ≃ Fin (Fintype.card E * 4) :=
    (Fintype.equivFin (E × Fin 4)).trans (finCongr (by simp))
  let old : Sum (Fin k) A → Sum (Fin k) (Fin (Fintype.card A + Fintype.card E * 3)) :=
    Sum.elim Sum.inl (fun v => .inr (pe (.inl v)))
  let node (e : E) : Sum Bool (Fin 3) → Sum (Fin k) (Fin (Fintype.card A + Fintype.card E * 3)) :=
    Sum.elim (fun b => old (if b then (qs e).2.1 else (qs e).1.1))
      (fun i => .inr (pe (.inr (e,i))))
  let allow v := Sum.elim mask
    (fun p => pathMask (qs p.1).1.2 (qs p.1).2.2 p.2) (pe.symm v)
  let src := fun j => let (e,i) := ee.symm j; node e (pathSrc (qs e).1.2 (qs e).2.2 i)
  let dst := fun j => let (e,i) := ee.symm j; node e (pathDst (qs e).1.2 (qs e).2.2 i)
  have maskOld (v : A) : allow (pe (.inl v)) = mask v := by simp [allow]
  have maskNew (e : E) (i : Fin 3) :
      allow (pe (.inr (e,i))) = pathMask (qs e).1.2 (qs e).2.2 i := by simp [allow]
  refine ⟨src,dst,allow,?_,?_⟩
  · apply Eq.ge
    apply Finset.card_bij (fun v _ => pe (.inl v))
    · intro v hv
      simpa only [Finset.mem_filter, Finset.mem_univ, true_and, maskOld] using hv
    · intro a _ b _ h
      exact Sum.inl.inj (pe.injective h)
    · intro v hv
      obtain ⟨p,rfl⟩ := pe.surjective v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
      cases p with
      | inl u =>
        refine ⟨u,?_,rfl⟩
        simpa only [Finset.mem_filter, Finset.mem_univ, true_and, maskOld] using hv
      | inr p =>
        exact False.elim (path_proper _ _ _ (by simpa only [maskNew] using hv))
  · intro x
    have node_color (f : _ → Fin 3) (e : E) (p : Sum Bool (Fin 3)) :
        Sum.elim x f (node e p) =
          Sum.elim (fun z => if z
            then Sum.elim x (fun v => f (pe (.inl v))) (qs e).2.1
            else Sum.elim x (fun v => f (pe (.inl v))) (qs e).1.1)
            (fun i => f (pe (.inr (e,i)))) p := by
      cases p with
      | inl b =>
        cases b <;> simp only [node, Sum.elim_inl, Bool.false_eq_true, if_false, if_true] <;>
          (first | cases (qs e).1.1 <;> rfl | cases (qs e).2.1 <;> rfl)
      | inr i => rfl
    have srcAt (e : E) (i : Fin 4) :
        src (ee (e,i)) = node e (pathSrc (qs e).1.2 (qs e).2.2 i) := by simp [src]
    have dstAt (e : E) (i : Fin 4) :
        dst (ee (e,i)) = node e (pathDst (qs e).1.2 (qs e).2.2 i) := by simp [dst]
    constructor
    · rintro ⟨f,hf,hq⟩
      choose g hg he using fun e => (path_correct _ _ _ _).mp (hq e)
      let F := fun v => Sum.elim f (fun p => g p.1 p.2) (pe.symm v)
      have fo (v : A) : F (pe (.inl v)) = f v := by simp [F]
      have fn (e : E) (i : Fin 3) : F (pe (.inr (e,i))) = g e i := by simp [F]
      refine ⟨F,?_,?_⟩
      · intro v
        obtain ⟨p,rfl⟩ := pe.surjective v
        cases p with
        | inl u => simpa only [maskOld, fo] using hf u
        | inr p => simpa only [maskNew, fn] using hg p.1 p.2
      · intro j
        obtain ⟨⟨e,i⟩,rfl⟩ := ee.surjective j
        simpa only [srcAt,dstAt,node_color,fo,fn] using he e i
    · rintro ⟨f,hf,he⟩
      refine ⟨fun v => f (pe (.inl v)),fun v => ?_,fun e => ?_⟩
      · simpa only [maskOld] using hf (pe (.inl v))
      · apply (path_correct _ _ _ _).mpr
        refine ⟨fun i => f (pe (.inr (e,i))),fun i => ?_,fun i => ?_⟩
        · simpa only [maskNew] using hf (pe (.inr (e,i)))
        · simpa only [srcAt,dstAt,node_color] using he (ee (e,i))


-- A carry can be active only when an earlier flag or the next flag is active.
-- The center chooses which of those two conditions or an inactive carry to certify.
abbrev HalfAux (h : Nat) := Sum (Fin h) (Sum (Fin (h-2)) (Fin (h-2)))

abbrev HalfChecks (t h : Nat) :=
  Sum (Fin h × Fin t × Fin 3) (Sum (Fin (h-2) × Fin 3) Unit)

def bitMask (c : Fin 3) : Bool := decide (c = 0 ∨ c = 1)

def halfMask {h : Nat} : HalfAux h → Fin 3 → Bool :=
  Sum.elim (fun _ => bitMask) (Sum.elim (fun _ => bitMask) (fun _ _ => true))

def flag {h : Nat} (w : Fin h) : HalfAux h := .inl w

def carry {h : Nat} (i : Fin (h-2)) : HalfAux h := .inr (.inl i)

def center {h : Nat} (i : Fin (h-2)) : HalfAux h := .inr (.inr i)

def before {h : Nat} (hh : 0 < h) (i : Nat) (hi : i ≤ h-2) : HalfAux h :=
  if hz : i = 0 then flag ⟨0,hh⟩ else carry ⟨i-1,by omega⟩

def bit (p : Prop) [Decidable p] : Fin 3 := if p then 1 else 0

lemma bit_on (p : Prop) [Decidable p] : bit p = 1 ↔ p := by
  by_cases hp : p <;> simp [bit, hp]

lemma bit_off (p : Prop) [Decidable p] : bit p = 0 ↔ ¬ p := by
  by_cases hp : p <;> simp [bit, hp]

lemma bit_allowed (p : Prop) [Decidable p] : bitMask (bit p) = true := by
  by_cases hp : p <;> simp [bitMask, bit, hp]

lemma bit_one_of_not_zero {c : Fin 3} (hc : bitMask c = true) (hn : c ≠ 0) : c = 1 :=
  (of_decide_eq_true hc).resolve_left hn

def letters {t h : Nat} (word : Fin h → Fin t → Fin 3)
    (w : Fin h) (i : Fin t) (c : Fin 3) : Clause (Sum (Fin t) (HalfAux h)) :=
  ((.inr (flag w), if word w i = c then 2 else 1), (.inl i, c))

def step {t h : Nat} (hh : 0 < h)
    (i : Fin (h-2)) (c : Fin 3) : Clause (Sum (Fin t) (HalfAux h)) :=
  ((.inr (center i), c),
    if c = 0 then (.inr (before hh i.val (Nat.le_of_lt i.isLt)), 0)
    else if c = 1 then (.inr (flag ⟨i.val+1, by have := i.isLt; omega⟩), 0)
    else (.inr (carry i), 1))

def finish {t h : Nat} (hh : 0 < h) : Clause (Sum (Fin t) (HalfAux h)) :=
  ((.inr (before hh (h-2) le_rfl),0),(.inr (flag ⟨h-1,by omega⟩),0))

def halfChecks {t h : Nat} (hh : 0 < h) (word : Fin h → Fin t → Fin 3) :
    HalfChecks t h → Clause (Sum (Fin t) (HalfAux h)) :=
  Sum.elim (fun p => letters word p.1 p.2.1 p.2.2)
    (Sum.elim (fun p => step hh p.1 p.2) (fun _ => finish hh))

lemma half_sound {t h : Nat} (hh : 0 < h) (word : Fin h → Fin t → Fin 3)
    (x : Fin t → Fin 3) (f : HalfAux h → Fin 3)
    (hm : ∀ v, halfMask v (f v) = true)
    (hc : ∀ e, Holds (Sum.elim x f) (halfChecks hh word e)) :
    (∃ w, f (flag w) = 1) ∧ ∀ w, f (flag w) = 1 → word w = x := by
  have hf (w : Fin h) : bitMask (f (flag w)) = true := hm (flag w)
  have hb (i : Nat) (hi : i ≤ h-2) : bitMask (f (before hh i hi)) = true := by
    unfold before
    split
    · exact hf _
    · exact hm (carry _)
  have active (i : Nat) : ∀ hi : i ≤ h-2,
      f (before hh i hi) = 1 → ∃ w, f (flag w) = 1 := by
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      intro hi ha
      by_cases hz : i = 0
      · exact ⟨⟨0,hh⟩,by simpa [before, hz] using ha⟩
      · let j : Fin (h-2) := ⟨i-1,by omega⟩
        have hj : f (carry j) = 1 := by simpa [before, hz, j] using ha
        let c := f (center j)
        have hs := hc (.inr (.inl (j,c)))
        have hn : ¬ ((f (center j) = c) ∧
          Sum.elim x f (if c = 0 then Sum.inr (before hh j.val (Nat.le_of_lt j.isLt))
            else if c = 1 then Sum.inr (flag ⟨j.val+1,by have := j.isLt; omega⟩)
            else Sum.inr (carry j)) = (if c = 0 then 0 else if c = 1 then 0 else 1)) := by
          simpa only [halfChecks, Sum.elim_inr, Sum.elim_inl, Holds, step,
            apply_ite Prod.fst, apply_ite Prod.snd] using hs
        have hs' := hn ∘ (fun he => And.intro rfl he)
        by_cases h0 : c = 0
        · have hv : f (before hh j.val (Nat.le_of_lt j.isLt)) ≠ 0 := by simpa [h0] using hs'
          exact ih j.val (by dsimp [j]; omega) _ (bit_one_of_not_zero (hb _ _) hv)
        · by_cases h1 : c = 1
          · let w : Fin h := ⟨j.val+1,by have := j.isLt; omega⟩
            have hv : f (flag w) ≠ 0 := by simpa [h0,h1,w] using hs'
            exact ⟨w,bit_one_of_not_zero (hf w) hv⟩
          · exact False.elim (hs' (by simp [h0,h1,hj]))
  constructor
  · have he : ¬ (f (before hh (h-2) le_rfl) = 0 ∧ f (flag ⟨h-1,by omega⟩) = 0) :=
      hc (.inr (.inr ()))
    by_cases hz : f (before hh (h-2) le_rfl) = 0
    · exact ⟨_,bit_one_of_not_zero (hf _) (fun h => he ⟨hz,h⟩)⟩
    · exact active _ le_rfl (bit_one_of_not_zero (hb _ _) hz)
  · intro w hw
    funext i
    by_contra hn
    have he := hc (.inl (w,i,x i))
    exact he ⟨by simp [halfChecks, letters, hn, hw],rfl⟩

noncomputable def halfColor {h : Nat} (w : Fin h) : HalfAux h → Fin 3 :=
  Sum.elim (fun u => bit (u = w))
    (Sum.elim (fun i => bit (w.val ≤ i.val+1)) (fun i =>
      if w.val = i.val+1 then 1 else if w.val ≤ i.val then 0 else 2))

lemma halfColor_before {h : Nat} (hh : 0 < h) (w : Fin h) (i : Nat) (hi : i ≤ h-2) :
    halfColor w (before hh i hi) = bit (w.val ≤ i) := by
  unfold before
  split
  · next hz =>
    subst i
    have he : (⟨0,hh⟩ : Fin h) = w ↔ w.val ≤ 0 := by
      rw [Fin.ext_iff]
      change 0 = w.val ↔ w.val ≤ 0
      omega
    simp only [halfColor, flag, Sum.elim_inl]
    by_cases hw : w.val ≤ 0 <;> simp [bit, hw, he]
  · next hz =>
    have he : i-1+1 = i := by omega
    simp [halfColor, carry, he]

lemma half_complete {t h : Nat} (hh : 0 < h) (word : Fin h → Fin t → Fin 3) (w : Fin h) :
    (∀ v, halfMask v (halfColor w v) = true) ∧
    ∀ e, Holds (Sum.elim (word w) (halfColor w)) (halfChecks hh word e) := by
  refine ⟨?_,?_⟩
  · rintro (u | i | i)
    · exact bit_allowed _
    · exact bit_allowed _
    · rfl
  · rintro (⟨u,i,c⟩ | ⟨j,c⟩ | u)
    · change ¬ (bit (u = w) = (if word u i = c then 2 else 1) ∧ word w i = c)
      rintro ⟨ha,hb⟩
      by_cases hu : u = w
      · subst u
        simp [hb,bit] at ha
      · split at ha <;> simp [bit,hu] at ha
    · change Holds (Sum.elim (word w) (halfColor w)) (step hh j c)
      by_cases h0 : c = 0
      · subst c
        change ¬ (halfColor w (center j) = 0 ∧ halfColor w (before hh j.val _) = 0)
        rw [halfColor_before,bit_off]
        rintro ⟨ha,hb⟩
        simp [halfColor,center,hb] at ha
        split at ha <;> contradiction
      · by_cases h1 : c = 1
        · subst c
          change ¬ (halfColor w (center j) = 1 ∧ bit (_ = w) = 0)
          rw [bit_off]
          rintro ⟨ha,hb⟩
          apply hb
          apply Fin.ext
          by_contra hn
          simp only [halfColor,center,Sum.elim_inr,Ne.symm hn,if_false] at ha
          split at ha <;> contradiction
        · have hc : c = 2 := by
            have h0' : c.val ≠ 0 := fun he => h0 (Fin.ext he)
            have h1' : c.val ≠ 1 := fun he => h1 (Fin.ext he)
            apply Fin.ext
            have := c.isLt
            change c.val = 2
            omega
          subst c
          change ¬ (halfColor w (center j) = 2 ∧ bit (w.val ≤ j.val+1) = 1)
          rw [bit_on]
          rintro ⟨ha,hb⟩
          have hl : w.val = j.val+1 ∨ w.val ≤ j.val := by omega
          rcases hl with hl | hl
          · simp [halfColor,center,hl] at ha
          · have hn : w.val ≠ j.val+1 := by omega
            simp [halfColor,center,hl,hn] at ha
    · change ¬ (halfColor w (before hh (h-2) le_rfl) = 0 ∧ bit (_ = w) = 0)
      rw [halfColor_before,bit_off,bit_off]
      rintro ⟨ha,hb⟩
      apply hb
      apply Fin.ext
      have := w.isLt
      change h-1 = w.val
      omega


-- One switch per block and subset can serve every right flag with that forbidden neighborhood.
def blocks (h B : Nat) : Nat := (h-1)/B+1

abbrev Switch (h B : Nat) := Fin (blocks h B) × (Fin B → Bool)

abbrev CrossSites (h j B : Nat) := Sum (Fin h) (Sum (Fin j) (Switch h B))

abbrev CrossChecks (h j B : Nat) :=
  Sum (Fin h × (Fin B → Bool)) (Fin (blocks h B) × Fin j)

def blockOf {h B : Nat} (u : Fin h) : Fin (blocks h B) :=
  ⟨u.val/B, Nat.lt_succ_of_le (Nat.div_le_div_right (by have := u.isLt; omega))⟩

def offset {h B : Nat} (hB : 0 < B) (u : Fin h) : Fin B :=
  ⟨u.val % B,Nat.mod_lt _ hB⟩

noncomputable def neighbors {h j B : Nat} (good : Fin h → Fin j → Prop)
    (g : Fin (blocks h B)) (v : Fin j) (p : Fin B) : Bool :=
  if hi : g.val*B+p.val < h then
    @decide (¬ good ⟨g.val*B+p.val,hi⟩ v) (Classical.propDecidable _)
  else false

lemma neighbors_at {h j B : Nat} (hB : 0 < B) (good : Fin h → Fin j → Prop)
    (u : Fin h) (v : Fin j) :
    neighbors good (blockOf (B := B) u) v (offset hB u) = true ↔ ¬ good u v := by
  have he : (blockOf (B := B) u).val*B+(offset hB u).val = u.val := by
    simpa only [blockOf,offset,Nat.mul_comm B] using Nat.div_add_mod u.val B
  unfold neighbors
  split
  · next hi =>
    have ee : (⟨_,hi⟩ : Fin h) = u := Fin.ext he
    rw [ee]
    exact ⟨@of_decide_eq_true (¬ good u v) (Classical.propDecidable _), @decide_eq_true (¬ good u v) (Classical.propDecidable _)⟩
  · next hi => exact False.elim (hi (he ▸ u.isLt))

noncomputable def crossChecks {h j B : Nat} (hB : 0 < B) (good : Fin h → Fin j → Prop) :
    CrossChecks h j B → Clause (CrossSites h j B) :=
  Sum.elim (fun p => ((.inl p.1, if p.2 (offset hB p.1) then 1 else 2),
      (.inr (.inr (blockOf p.1,p.2)),0)))
    (fun p => ((.inr (.inl p.2),1),(.inr (.inr (p.1,neighbors good p.1 p.2)),1)))

lemma cross_sound {h j B : Nat} (hB : 0 < B) (good : Fin h → Fin j → Prop)
    (f : CrossSites h j B → Fin 3) (hm : ∀ s, bitMask (f (.inr (.inr s))) = true)
    (hc : ∀ e, Holds f (crossChecks hB good e))
    (u : Fin h) (v : Fin j) (hu : f (.inl u) = 1) (hv : f (.inr (.inl v)) = 1) :
    good u v := by
  by_contra hn
  let s := neighbors good (blockOf (B := B) u) v
  have hs : s (offset hB u) = true := (neighbors_at hB good u v).mpr hn
  have hleft : f (.inr (.inr (blockOf u,s))) ≠ 0 := by
    intro hz
    exact hc (.inl (u,s)) ⟨by simp [crossChecks,hs,hu],hz⟩
  exact hc (.inr (blockOf u,v)) ⟨hv,bit_one_of_not_zero (hm _) hleft⟩

noncomputable def switchColor {h B : Nat} (hB : 0 < B) (u : Fin h)
    (s : Switch h B) : Fin 3 :=
  bit (s.1 = blockOf u ∧ s.2 (offset hB u) = true)

lemma cross_complete {h j B : Nat} (hB : 0 < B) (good : Fin h → Fin j → Prop)
    (u : Fin h) (v : Fin j) (hg : good u v) :
    ∀ e, Holds
      (Sum.elim (fun u' => bit (u' = u))
        (Sum.elim (fun v' => bit (v' = v)) (switchColor hB u))) (crossChecks hB good e) := by
  rintro (⟨u',s⟩ | ⟨g,v'⟩)
  · change ¬ (bit (u' = u) = (if s (offset hB u') then 1 else 2) ∧
      switchColor hB u (blockOf u',s) = 0)
    rintro ⟨hl,hr⟩
    cases hs : s (offset hB u') with
    | false =>
      simp only [hs, Bool.false_eq_true, if_false] at hl
      by_cases he : u' = u <;> simp [bit,he] at hl
    | true =>
      have he : u' = u := (bit_on _).mp (by simpa [hs] using hl)
      subst u'
      exact (bit_off _).mp hr ⟨rfl,hs⟩
  · change ¬ (bit (v' = v) = 1 ∧ switchColor hB u (g,neighbors good g v') = 1)
    rintro ⟨hl,hr⟩
    have he : v' = v := (bit_on _).mp hl
    subst v'
    have hh := (bit_on _).mp hr
    change g = blockOf u ∧ neighbors good g v (offset hB u) = true at hh
    rcases hh with ⟨rfl,hs⟩
    exact (neighbors_at hB good u v).mp hs hg


abbrev Aux (h j B : Nat) := Sum (HalfAux h) (Sum (HalfAux j) (Switch h B))

abbrev Checks (t u h j B : Nat) :=
  Sum (HalfChecks t h) (Sum (HalfChecks u j) (CrossChecks h j B))

def masks {h j B : Nat} : Aux h j B → Fin 3 → Bool :=
  Sum.elim halfMask (Sum.elim halfMask (fun _ => bitMask))

lemma masks_count (h j B : Nat) :
    ((Finset.univ : Finset (Aux h j B)).filter (fun v => ∀ c, masks v c = true)).card =
      (h-2)+(j-2) := by
  classical
  let embed : Sum (Fin (h-2)) (Fin (j-2)) → Aux h j B :=
    Sum.elim (fun i => .inl (center i)) (fun i => .inr (.inl (center i)))
  have hi : Function.Injective embed := by
    rintro (a | a) (b | b) he <;> simpa [embed,center] using he
  have hp : bitMask 2 = false := by decide
  calc
    _ = (Finset.univ : Finset (Sum (Fin (h-2)) (Fin (j-2)))).card := by
      symm
      apply Finset.card_bij (fun v _ => embed v)
      · rintro (i | i) _ <;> simp only [Finset.mem_filter, Finset.mem_univ, true_and] <;> intro c <;> rfl
      · intro a _ b _ he
        exact hi he
      · rintro (v | v | v) hv
        all_goals simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
        · rcases v with (i | i | i)
          · exact False.elim (by simpa only [masks,halfMask,Sum.elim_inl,hp,Bool.false_eq_true] using hv 2)
          · exact False.elim (by simpa only [masks,halfMask,Sum.elim_inl,Sum.elim_inr,hp,Bool.false_eq_true] using hv 2)
          · exact ⟨.inl i,Finset.mem_univ _,rfl⟩
        · rcases v with (i | i | i)
          · exact False.elim (by simpa only [masks,halfMask,Sum.elim_inl,Sum.elim_inr,hp,Bool.false_eq_true] using hv 2)
          · exact False.elim (by simpa only [masks,halfMask,Sum.elim_inl,Sum.elim_inr,hp,Bool.false_eq_true] using hv 2)
          · exact ⟨.inr i,Finset.mem_univ _,rfl⟩
        · exact False.elim (by simpa only [masks,Sum.elim_inr,hp,Bool.false_eq_true] using hv 2)
    _ = _ := by simp

lemma system {k t u h j B : Nat} (hh : 0 < h) (hj : 0 < j) (hB : 0 < B)
    (e : Sum (Fin t) (Fin u) ≃ Fin k)
    (lword : Fin h ≃ (Fin t → Fin 3)) (rword : Fin j ≃ (Fin u → Fin 3))
    (R : Finset (Fin k → Fin 3)) :
    ∃ qs : Checks t u h j B → Clause (Sum (Fin k) (Aux h j B)),
      ∀ x : Fin k → Fin 3, x ∈ R ↔
        ∃ f : Aux h j B → Fin 3, (∀ v, masks v (f v) = true) ∧
          ∀ c, Holds (Sum.elim x f) (qs c) := by
  classical
  let left : Sum (Fin t) (HalfAux h) → Sum (Fin k) (Aux h j B) :=
    Sum.elim (fun i => .inl (e (.inl i))) (fun v => .inr (.inl v))
  let right : Sum (Fin u) (HalfAux j) → Sum (Fin k) (Aux h j B) :=
    Sum.elim (fun i => .inl (e (.inr i))) (fun v => .inr (.inr (.inl v)))
  let cross : CrossSites h j B → Sum (Fin k) (Aux h j B) :=
    Sum.elim (fun i => .inr (.inl (flag i)))
      (Sum.elim (fun i => .inr (.inr (.inl (flag i)))) (fun s => .inr (.inr (.inr s))))
  let join (xl : Fin t → Fin 3) (xr : Fin u → Fin 3) : Fin k → Fin 3 :=
    Sum.elim xl xr ∘ e.symm
  let good (l : Fin h) (r : Fin j) : Prop := join (lword l) (rword r) ∈ R
  let qs : Checks t u h j B → Clause (Sum (Fin k) (Aux h j B)) :=
    Sum.elim (fun c => mapClause left (halfChecks hh lword c))
      (Sum.elim (fun c => mapClause right (halfChecks hj rword c))
        (fun c => mapClause cross (crossChecks hB good c)))
  refine ⟨qs,?_⟩
  intro x
  let xl := fun i => x (e (.inl i))
  let xr := fun i => x (e (.inr i))
  have hjoin : join xl xr = x := by
    funext i
    obtain ⟨p,rfl⟩ := e.surjective i
    cases p <;> simp [join,xl,xr]
  have left_eval (f : Aux h j B → Fin 3) :
      Sum.elim x f ∘ left = Sum.elim xl (fun v => f (.inl v)) := by
    funext v
    cases v <;> rfl
  have right_eval (f : Aux h j B → Fin 3) :
      Sum.elim x f ∘ right = Sum.elim xr (fun v => f (.inr (.inl v))) := by
    funext v
    cases v <;> rfl
  constructor
  · intro hx
    let l := lword.symm xl
    let r := rword.symm xr
    have hl : lword l = xl := lword.apply_symm_apply _
    have hr : rword r = xr := rword.apply_symm_apply _
    have hg : good l r := by simpa only [good,hl,hr,hjoin] using hx
    obtain ⟨hml,hcl⟩ := half_complete hh lword l
    obtain ⟨hmr,hcr⟩ := half_complete hj rword r
    refine ⟨Sum.elim (halfColor l) (Sum.elim (halfColor r) (switchColor hB l)),?_,?_⟩
    · rintro (v | v | s)
      · exact hml v
      · exact hmr v
      · exact bit_allowed _
    · rintro (c | c | c)
      · change Holds _ (mapClause left (halfChecks hh lword c))
        rw [holds_map,left_eval,← hl]
        exact hcl c
      · change Holds _ (mapClause right (halfChecks hj rword c))
        rw [holds_map,right_eval,← hr]
        exact hcr c
      · change Holds _ (mapClause cross (crossChecks hB good c))
        rw [holds_map]
        have hc : (Sum.elim x (Sum.elim (halfColor l) (Sum.elim (halfColor r)
              (switchColor hB l)))) ∘ cross =
            Sum.elim (fun l' => bit (l' = l))
              (Sum.elim (fun r' => bit (r' = r)) (switchColor hB l)) := by
          funext v
          rcases v with (v | v | v) <;> rfl
        rw [hc]
        exact cross_complete hB good l r hg c
  · rintro ⟨f,hm,hc⟩
    obtain ⟨⟨l,hl⟩,hal⟩ := half_sound hh lword xl (fun v => f (.inl v))
      (fun v => hm (.inl v)) (fun c => by
        rw [← left_eval,← holds_map]
        exact hc (.inl c))
    obtain ⟨⟨r,hr⟩,har⟩ := half_sound hj rword xr (fun v => f (.inr (.inl v)))
      (fun v => hm (.inr (.inl v))) (fun c => by
        rw [← right_eval,← holds_map]
        exact hc (.inr (.inl c)))
    have hg : good l r := cross_sound hB good (Sum.elim x f ∘ cross)
      (fun s => hm (.inr (.inr s))) (fun c => (holds_map _ _ _).mp (hc (.inr (.inr c))))
      l r hl hr
    simpa only [good,hal l hl,har r hr,hjoin] using hg


lemma square_bound (a : Nat) : (a+1)*(a+1) ≤ 4*3^a := by
  induction a with
  | zero => decide
  | succ a ih =>
    by_cases ha : a = 0
    · subst a
      decide
    · have hstep : (a+1+1)*(a+1+1) ≤ 3*((a+1)*(a+1)) := by
        have hpos : 1 ≤ a := by omega
        nlinarith
      calc
        _ ≤ 3*((a+1)*(a+1)) := hstep
        _ ≤ 3*(4*3^a) := Nat.mul_le_mul_left _ ih
        _ = _ := by rw [pow_succ]; ring

lemma subsets_bound (a : Nat) : (a+1)*2^(a+1) ≤ 8*3^a := by
  induction a with
  | zero => decide
  | succ a ih =>
    by_cases ha : a = 0
    · subst a
      decide
    · have hstep : (a+1+1)*2 ≤ 3*(a+1) := by omega
      calc
        _ = ((a+1+1)*2)*2^(a+1) := by rw [pow_succ]; ring
        _ ≤ (3*(a+1))*2^(a+1) := Nat.mul_le_mul_right _ hstep
        _ = 3*((a+1)*2^(a+1)) := by ring
        _ ≤ 3*(8*3^a) := Nat.mul_le_mul_left _ ih
        _ = _ := by rw [pow_succ]; ring

lemma base_bound (a : Nat) : a+1 ≤ 3^a := by
  induction a with
  | zero => decide
  | succ a ih => rw [pow_succ]; omega

lemma aux_card (h j B : Nat) :
    Fintype.card (Aux h j B) = (h+((h-2)+(h-2)))+(j+((j-2)+(j-2)))+blocks h B*2^B := by
  simp [Aux,HalfAux,Switch,Fintype.card_fun]
  omega

lemma checks_card (a b h j B : Nat) :
    Fintype.card (Checks a b h j B) =
      (h*a*3+((h-2)*3+1))+(j*b*3+((j-2)*3+1))+(h*2^B+blocks h B*j) := by
  simp [Checks,HalfChecks,CrossChecks,Fintype.card_fun, Nat.mul_assoc]
  omega

lemma size_bound (a b : Nat) (hab : a ≤ b) (hba : b ≤ a+1) :
    (Fintype.card (Aux (3^a) (3^b) (a+1)) +
      Fintype.card (Checks a b (3^a) (3^b) (a+1))*3 +
      Fintype.card (Checks a b (3^a) (3^b) (a+1))*4+1)*(a+b+1) ≤
      1048576*3^(a+b) := by
  let h := 3^a
  let j := 3^b
  let B := a+1
  let q := 2^B
  let g := blocks h B
  let A := Fintype.card (Aux h j B)
  let C := Fintype.card (Checks a b h j B)
  have hhj : h ≤ j := Nat.pow_le_pow_right (by decide) hab
  have hBh : B ≤ h := base_bound a
  have hB : 1 ≤ B := Nat.succ_le_succ (Nat.zero_le a)
  have hJ : 1 ≤ j := hB.trans (hBh.trans hhj)
  have hg : g ≤ h := by
    have hd := Nat.div_le_self (h-1) B
    unfold g blocks
    omega
  have hgB : g*B ≤ 2*h := by
    have hd := Nat.div_mul_le_self (h-1) B
    change ((h-1)/B+1)*B ≤ 2*h
    rw [Nat.add_mul, Nat.one_mul]
    omega
  have hAj : A ≤ 6*j+h*q := by
    change Fintype.card (Aux h j B) ≤ _
    rw [aux_card]
    change (h+((h-2)+(h-2)))+(j+((j-2)+(j-2)))+g*q ≤ _
    have hd := Nat.mul_le_mul_right q hg
    omega
  have hCj : C ≤ 16*(B*j)+h*q+g*j := by
    change Fintype.card (Checks a b h j B) ≤ _
    rw [checks_card]
    change (h*a*3+((h-2)*3+1))+(j*b*3+((j-2)*3+1))+(h*q+g*j) ≤ _
    have hl : h*a ≤ B*j := (Nat.mul_le_mul hhj (show a ≤ B by omega)).trans_eq (Nat.mul_comm _ _)
    have hr : j*b ≤ B*j := (Nat.mul_le_mul_left j hba).trans_eq (Nat.mul_comm _ _)
    have hd : j ≤ B*j := by
      simpa only [Nat.one_mul] using Nat.mul_le_mul_right j hB
    omega
  have hd : j ≤ B*j := by
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right j hB
  have hs : A+C*3+C*4+1 ≤ 128*(B*j+h*q+g*j) := by omega
  have hsize₁ : (B*j)*B ≤ 4*(h*j) := by
    calc
      _ = (B*B)*j := by ring
      _ ≤ (4*h)*j := Nat.mul_le_mul_right _ (square_bound a)
      _ = _ := by ring
  have hsize₂ : (h*q)*B ≤ 8*(h*j) := by
    calc
      _ = (B*q)*h := by ring
      _ ≤ (8*h)*h := Nat.mul_le_mul_right _ (subsets_bound a)
      _ ≤ (8*h)*j := Nat.mul_le_mul_left _ hhj
      _ = _ := by ring
  have hsize₃ : (g*j)*B ≤ 2*(h*j) := by
    calc
      _ = (g*B)*j := by ring
      _ ≤ (2*h)*j := Nat.mul_le_mul_right _ hgB
      _ = _ := by ring
  have hc : (B*j+h*q+g*j)*B ≤ 14*(h*j) := by
    simp only [Nat.add_mul]
    omega
  have hk : a+b+1 ≤ 2*B := by dsimp [B]; omega
  change (A+C*3+C*4+1)*(a+b+1) ≤ _
  calc
    _ ≤ (128*(B*j+h*q+g*j))*(2*B) := Nat.mul_le_mul hs hk
    _ = 256*((B*j+h*q+g*j)*B) := by ring
    _ ≤ 256*(14*(h*j)) := Nat.mul_le_mul_left _ hc
    _ ≤ _ := by rw [pow_add]; change 256*(14*(h*j)) ≤ 1048576*(h*j); omega

lemma card_filter_irrel {A : Type} {s : Finset A} {p : A → Prop}
    {d₁ d₂ : DecidablePred p} {b : Nat}
    (h : (@Finset.filter A p d₁ s).card ≤ b) :
    (@Finset.filter A p d₂ s).card ≤ b := by
  rw [@Finset.filter_congr_decidable _ s p d₂ d₁]
  exact h

noncomputable def words (t : Nat) : Fin (3^t) ≃ (Fin t → Fin 3) :=
  (finCongr (by simp [Fintype.card_fun])).trans (Fintype.equivFin _).symm

end PEqualNP.Outside.L_lib_2028

theorem PEqualNP.Outside.L_lib_2028 : letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
∀ (k : Nat) (R : Finset (Fin k → Fin 3)), ∃ n m : Nat,
  let V := Sum (Fin k) (Fin n)
  ∃ (src dst : Fin m → V) (allow : Fin n → Fin 3 → Bool),
    let r := ((Finset.univ : Finset (Fin n)).filter (fun v => ∀ c, allow v c = true)).card
    r ≤ (3^(k/2)-2) + (3^((k+1)/2)-2) ∧
    (n+m+1)*(k+1) ≤ 1048576*3^k ∧
    ∀ x : Fin k → Fin 3, x ∈ R ↔ ∃ f : Fin n → Fin 3,
      (∀ v, allow v (f v) = true) ∧
        let col : V → Fin 3 := Sum.elim x f
        ∀ e, col (src e) ≠ col (dst e) := by
  classical
  intro k R
  let a := k/2
  let b := (k+1)/2
  have hk : a+b = k := by dsimp [a,b]; omega
  have hle : a ≤ b := by dsimp [a,b]; omega
  have hge : b ≤ a+1 := by dsimp [a,b]; omega
  let e : Sum (Fin a) (Fin b) ≃ Fin k := finSumFinEquiv.trans (finCongr hk)
  obtain ⟨qs,hqs⟩ := L_lib_2028.system (B := a+1)
    (pow_pos (by decide) _) (pow_pos (by decide) _) (Nat.succ_pos a)
    e (L_lib_2028.words a) (L_lib_2028.words b) R
  obtain ⟨src,dst,allow,hm,hc⟩ := L_lib_2028.compile L_lib_2028.masks qs
  refine ⟨_,_,src,dst,allow,?_,?_,?_⟩
  · exact L_lib_2028.card_filter_irrel (hm.trans_eq (L_lib_2028.masks_count _ _ _))
  · simpa only [hk] using L_lib_2028.size_bound a b hle hge
  · intro x
    exact (hqs x).trans (hc x)

