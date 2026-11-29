import Mathlib
import PEqualNP.Defs
namespace PEqualNP.Outside.L_lib_2953

abbrev C := Fin 3

def pal (c : C) : Finset C := {c, c + 1}

def enc (p : Fin 5) (b : Bool) : C :=
  (Fin.ofNat 3 p.val) + (if (b ^^ (p.val % 2 = 1)) then 1 else 0)

def phase (p : Fin 5) : C := Fin.ofNat 3 p.val

abbrev legal (s : C → C) := ∃ c : C, ∀ i, s i ≠ c

abbrev tight (s : C → C) := ∃ c : C, (∀ i, s i ≠ c) ∧ ∀ b, (∀ i, s i ≠ b) → b = c

lemma enc_mem : ∀ p b, enc p b ∈ pal (phase p) := by decide
lemma enc_first : ∀ b, enc 0 b = (if b then 1 else 0) := by decide
lemma enc_inv : ∀ c ∈ pal (phase 0), ∃ b, enc 0 b = c := by decide
lemma pal_size : ∀ c, (pal c).card = 2 := by decide

def lcol (p : Fin 4) (k : Bool) : C := (Fin.ofNat 3 p.val) + (if k then 2 else 0)

lemma link_ok : ∀ p : Fin 4, ∀ b k, tight ![enc p.castSucc b, enc p.succ b, lcol p k] := by decide
lemma link_force : ∀ p : Fin 4, ∀ b d, d ∈ pal (phase p.succ) →
    (∀ k, legal ![enc p.castSucc b, d, lcol p k]) → d = enc p.succ b := by decide

def gateVals (a b z : C → C) (j : C) : C → C :=
  ![![a 0, z 1, 2], ![b 0, z 1, 2], ![a 0, b 1, z 2]] j

def sigVals (b : Bool) : C → C := ![enc 0 b, enc 4 b, enc 2 b]

lemma gate_ok : ∀ a b j, tight (gateVals (sigVals a) (sigVals b) (sigVals (!(a && b))) j) := by decide
lemma gate_force : ∀ a b z, (∀ j, legal (gateVals (sigVals a) (sigVals b) (sigVals z) j)) →
    z = !(a && b) := by decide

def step (a : List Bool) (e : Nat × Nat) := a ++ [!(a.getD e.1 false && a.getD e.2 false)]

def spec (x : List Bool) (gs : List (Nat × Nat)) (s : Nat → Bool) :=
  (∀ i < x.length, s i = x.getD i false) ∧
  ∀ j < gs.length, s (x.length+j) = !(s (gs.getD j (0,0)).1 && s (gs.getD j (0,0)).2)

lemma eval_spec (xs : List Bool) (gs : List (Nat × Nat))
    (valid : ∀ j < gs.length, (gs.getD j (0,0)).1 < xs.length+j ∧ (gs.getD j (0,0)).2 < xs.length+j) :
    let out := gs.foldl step xs
    out.length = xs.length + gs.length ∧ spec xs gs (fun i => out.getD i false) := by
  induction gs using List.reverseRecOn with
  | nil => simp [spec]
  | append_singleton gs e ih =>
    have old (j : Nat) (h : j < gs.length) : (gs ++ [e]).getD j (0,0) = gs.getD j (0,0) := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]
    have last : (gs ++ [e]).getD gs.length (0,0) = e := by simp [List.getD_eq_getElem?_getD]
    have hv := valid gs.length (by simp)
    rw [last] at hv
    obtain ⟨hl,hi,hg⟩ := ih (fun j h => by simpa only [old j h] using valid j (by simp; omega))
    let a := gs.foldl step xs
    change a.length = _ at hl
    have keep (i : Nat) (h : i < a.length) : (step a e).getD i false = a.getD i false := by
      simp [step, List.getD_eq_getElem?_getD, List.getElem?_append_left h]
    simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, List.length_append, List.length_cons,
      List.length_nil, Nat.zero_add]
    refine ⟨by simp [step, hl, a] at *; omega, ?_, ?_⟩
    · intro i h
      change (step a e).getD i false = _
      rw [keep i (by omega)]
      exact hi i h
    · intro j hj
      change (step a e).getD _ false = !((step a e).getD _ false && (step a e).getD _ false)
      by_cases he : j = gs.length
      · subst j
        rw [last, keep e.1 (by omega), keep e.2 (by omega), ← hl]
        simp [step, List.getD_eq_getElem?_getD]
      · have h : j < gs.length := by simp at hj; omega
        have hvj := valid j (by simp; omega)
        rw [old j h] at hvj ⊢
        rw [keep (xs.length+j) (by omega),keep (gs.getD j (0,0)).1 (by omega),keep (gs.getD j (0,0)).2 (by omega)]
        exact hg j h

lemma spec_unique {xs : List Bool} {gs : List (Nat × Nat)} {s t : Nat → Bool}
    (valid : ∀ j < gs.length, (gs.getD j (0,0)).1 < xs.length+j ∧ (gs.getD j (0,0)).2 < xs.length+j)
    (hs : spec xs gs s) (ht : spec xs gs t) : ∀ i < xs.length + gs.length, s i = t i := by
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    intro hi
    by_cases h : i < xs.length
    · rw [hs.1 _ h, ht.1 _ h]
    · let j := i - xs.length
      have he : i = xs.length + j := by dsimp [j]; omega
      have hj : j < gs.length := by omega
      obtain ⟨h₁,h₂⟩ := valid j hj
      rw [he, hs.2 j hj, ht.2 j hj, ih _ (by omega : (gs.getD j (0,0)).1 < i) (by omega),
        ih _ (by omega : (gs.getD j (0,0)).2 < i) (by omega)]

abbrev E {A : Type} (d : A → Nat) := Σ v, Fin (d v)
abbrev X {A : Type} (d : A → Nat) (q : Nat) := (Σ v, Fin (d v+1)) ⊕ (Fin (q+1) × C)
abbrev Y (J : Type) {A : Type} (d : A → Nat) (q : Nat) := J ⊕ (E d ⊕ (Fin (q+1) × C))

variable {A J : Type} {d : A → Nat} {q : Nat}

def root (v : A) : X d q := .inl ⟨v,0⟩
def pre (e : E d) : X d q := .inl ⟨e.1,e.2.castSucc⟩
def post (e : E d) : X d q := .inl ⟨e.1,e.2.succ⟩
def tower (r : Fin (q+1)) (c : C) : X d q := .inr (r,c)

def dest (pin : C → A) (r : Fin (q+1)) (c : C) : X d q :=
  if h : r.val < q then tower (⟨r.val+1,by omega⟩) c else root (pin c)

def lists (p : A → C) : X d q → Finset C
  | .inl s => pal (p s.1)
  | .inr (r,c) => if r=0 then {c} else pal c

def leaves (p : A → C) (pin : C → A) (f : J × C ≃ E d) (u : E d ≃ Fin q) : Y J d q → C → X d q
  | .inl j => fun i => post (f (j,i))
  | .inr (.inl e) => ![pre e, post e, tower (u e).succ (p e.1 + 2)]
  | .inr (.inr (r,c)) => ![tower r c, tower r (c+2), dest pin r c]

def label (s : A → C) : X d q → C
  | .inl a => s a.1
  | .inr t => t.2

lemma pre_inj : Function.Injective (@pre A d q) := by
  rintro ⟨v,i⟩ ⟨w,j⟩ h
  obtain rfl : v = w := congrArg Sigma.fst (Sum.inl.inj h)
  congr 1
  exact Fin.castSucc_injective _ (Sigma.mk.inj_iff.mp (Sum.inl.inj h)).2.eq

lemma post_inj : Function.Injective (@post A d q) := by
  rintro ⟨v,i⟩ ⟨w,j⟩ h
  obtain rfl : v = w := congrArg Sigma.fst (Sum.inl.inj h)
  congr 1
  exact Fin.succ_injective _ (Sigma.mk.inj_iff.mp (Sum.inl.inj h)).2.eq

lemma root_inj : Function.Injective (@root A d q) := fun _ _ h => congrArg Sigma.fst (Sum.inl.inj h)

lemma pre_ne_post (e : E d) : pre (q:=q) e ≠ post e := by
  intro h
  have h' := (Sigma.mk.inj_iff.mp (Sum.inl.inj h)).2.eq
  exact (show e.2.val ≠ e.2.val + 1 by omega) (congrArg Fin.val h')

lemma dest_inj {pin : C → A} (hp : Function.Injective pin) :
    Function.Injective (fun t : Fin (q+1) × C => dest (d:=d) pin t.1 t.2) := by
  rintro ⟨r,c⟩ ⟨s,k⟩ h
  change dest pin r c = dest pin s k at h
  by_cases hr : r.val < q <;> by_cases hs : s.val < q <;> simp [dest,hr,hs,tower,root] at h
  · obtain ⟨h₁,h₂⟩ := h
    exact Prod.ext (Fin.ext h₁) h₂
  · obtain ⟨h₁,_⟩ := h
    have hrq : q ≤ r.val := Nat.le_of_not_gt hr
    have hsq : q ≤ s.val := Nat.le_of_not_gt hs
    have hrb := r.isLt
    have hsb := s.isLt
    have hrs : r.val = s.val := by omega
    exact Prod.ext (Fin.ext hrs) (hp h₁)

lemma leaf_distinct (p : A → C) (pin : C → A) (f : J × C ≃ E d) (u : E d ≃ Fin q)
    (j : Y J d q) : Function.Injective (leaves p pin f u j) := by
  rcases j with j | e | ⟨r,c⟩
  · intro i k h
    exact congrArg Prod.snd (f.injective (post_inj h))
  · intro i k h
    fin_cases i <;> fin_cases k <;> first | rfl | exact False.elim (pre_ne_post e h) | exact False.elim (pre_ne_post e h.symm) | contradiction
  · have hn : c ≠ c + 2 := (by decide : ∀ a : C, a ≠ a+2) c
    have hd (b : C) : tower (d:=d) r b ≠ dest pin r c := by
      by_cases h : r.val < q
      · simp only [dest,h, ↓reduceDIte,tower]
        intro he; have ht := congrArg (fun t : Fin (q+1) × C => t.1.val) (Sum.inr.inj he); simp at ht
      · simp [dest,h,tower,root]
    have ht : @tower A d q r c ≠ tower r (c+2) := by simp [tower,hn]
    intro i k h
    fin_cases i <;> fin_cases k <;> first | rfl | exact False.elim (hd _ h) | exact False.elim (hd _ h.symm) | exact False.elim (ht h) | exact False.elim (ht h.symm)

lemma eq_force : ∀ p a b : C, a ∈ pal p → b ∈ pal p → legal ![a,b,p+2] → a=b := by decide
lemma eq_ok : ∀ p a : C, a ∈ pal p → tight ![a,a,p+2] := by decide
lemma fixed_force : ∀ c a : C, a ∈ pal c → legal ![c,c+2,a] → a=c := by decide
lemma fixed_ok : ∀ c : C, tight ![c,c+2,c] := by decide
lemma pal_self : ∀ c : C, c ∈ pal c := by decide

lemma comp3 {α : Type} (z : α → C) (a b c : α) : z ∘ ![a,b,c] = ![z a,z b,z c] := by
  funext i; fin_cases i <;> rfl

lemma realize (p : A → C) (pin : C → A) (f : J × C ≃ E d) (u : E d ≃ Fin q)
    (s : A → C) (hs : ∀ v, s v ∈ pal (p v)) (hc : ∀ c, s (pin c) = c)
    (ht : ∀ j, tight (fun i => s (f (j,i)).1)) :
    (∀ i, label s i ∈ lists (q:=q) (d:=d) p i) ∧
    ∀ j, tight (label s ∘ leaves p pin f u j) := by
  constructor
  · rintro (⟨v,r⟩ | ⟨r,c⟩)
    · exact hs v
    · by_cases h : r = 0 <;> simp [label,lists,h,pal_self]
  · rintro (j | e | ⟨r,c⟩)
    · exact ht j
    · exact (comp3 (label s) _ _ _).symm ▸ eq_ok (p e.1) (s e.1) (hs e.1)
    · change tight (label s ∘ ![tower r c, tower r (c+2), dest pin r c])
      rw [comp3]
      have hd : label (d:=d) s (dest pin r c) = c := by
        dsimp [dest]; split <;> simp [root,tower,label,hc]
      rw [hd]; exact fixed_ok c

lemma recover (p : A → C) (pin : C → A) (pp : ∀ c, p (pin c) = c)
    (f : J × C ≃ E d) (u : E d ≃ Fin q) (z : X d q → C)
    (hz : ∀ i, z i ∈ lists p i) (hl : ∀ j, legal (z ∘ leaves p pin f u j)) :
    let s := fun v => z (root v)
    z = label s ∧ (∀ v, s v ∈ pal (p v)) ∧ (∀ c, s (pin c) = c) ∧
      (∀ j, legal (fun i => s (f (j,i)).1)) := by
  have go (r : Fin (q+1)) (c : C) (old : ∀ b, z (tower r b) = b) : z (dest pin r c) = c := by
    have mem : z (dest pin r c) ∈ pal c := by
      have hm := hz (dest pin r c)
      by_cases h : r.val < q
      · have hn : (⟨r.val+1,by omega⟩ : Fin (q+1)) ≠ 0 := fun hh => by simpa using congrArg Fin.val hh
        simpa [dest,h,lists,tower,hn] using hm
      · simpa [dest,h,lists,root,pp] using hm
    apply fixed_force c _ mem
    have h := hl (.inr (.inr (r,c)))
    change legal (z ∘ ![tower r c,tower r (c+2),dest pin r c]) at h
    simpa only [comp3,old] using h
  have tw (r : Fin (q+1)) : ∀ c, z (tower r c) = c := by
    induction r using Fin.induction with
    | zero => intro c; simpa [tower,lists] using hz (tower 0 c)
    | succ i ih =>
      intro c
      have h := go i.castSucc c ih
      have hh : (i.castSucc : Fin (q+1)).val < q := i.isLt
      simp only [dest,hh,↓reduceDIte] at h
      exact h
  have cp (c : C) : z (root (pin c)) = c := by simpa [dest] using go (Fin.last q) c (tw _)
  have chain (v : A) (i : Fin (d v+1)) : z (.inl ⟨v,i⟩) = z (root v) := by
    induction i using Fin.induction with
    | zero => rfl
    | succ i ih =>
      let e : E d := ⟨v,i⟩
      have h := hl (.inr (.inl e))
      change legal (z ∘ ![pre e,post e,tower (u e).succ (p v + 2)]) at h
      rw [comp3,tw] at h
      exact (eq_force (p v) _ _ (hz (pre e)) (hz (post e)) h).symm.trans ih
  have heq : z = label (fun v => z (root v)) := by
    funext i; rcases i with ⟨v,r⟩ | ⟨r,c⟩; exact chain v r; exact tw r c
  refine ⟨heq,fun v => hz (root v),cp,?_⟩
  intro j
  have h := hl (.inl j)
  rw [heq] at h
  exact h

noncomputable def countP {T : Type} [Fintype T] (P : T → Prop) : Nat := by
  classical exact (Finset.univ.filter P).card

lemma count_split {T U : Type} [Fintype T] [Fintype U] (P : T ⊕ U → Prop) :
    countP P = countP (fun t => P (.inl t)) + countP (fun t => P (.inr t)) := by
  classical simp only [countP,Finset.card_filter,Fintype.sum_sum_type]

lemma count_mono {T : Type} [Fintype T] {P Q : T → Prop} (h : ∀ t, P t → Q t) : countP P ≤ countP Q := by
  classical exact Finset.card_le_card (fun _ ht => Finset.mem_filter.mpr ⟨Finset.mem_univ _,h _ (Finset.mem_filter.mp ht).2⟩)

lemma count_or {T : Type} [Fintype T] (P Q : T → Prop) :
    countP (fun t => P t ∨ Q t) ≤ countP P + countP Q := by
  classical
  simp only [countP,Finset.card_filter,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  by_cases h : P i <;> by_cases k : Q i <;> simp [h,k]

lemma count_one {T : Type} [Fintype T] {P : T → Prop} (h : ∀ a b, P a → P b → a=b) : countP P ≤ 1 := by
  classical exact Finset.card_le_one_iff.mpr fun ha hb => h _ _ (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2

lemma count_none {T : Type} [Fintype T] {P : T → Prop} (h : ∀ a, ¬P a) : countP P = 0 := by
  classical simp [countP,h]

lemma count_two {T : Type} [Fintype T] {P Q R : T → Prop} (h : ∀ a, P a → Q a ∨ R a)
    (hq : countP Q ≤ 1) (hr : countP R ≤ 1) : countP P ≤ 2 := by
  have he := count_mono h; have ho := count_or Q R; omega

lemma count_three {T : Type} [Fintype T] {P Q R S : T → Prop} (h : ∀ a, P a → Q a ∨ R a ∨ S a)
    (hq : countP Q ≤ 1) (hr : countP R ≤ 1) (hs : countP S ≤ 1) : countP P ≤ 3 := by
  have he := count_mono h; have ho := count_or Q (fun a => R a ∨ S a); have ho' := count_or R S; omega

lemma count_fiber {T U : Type} [Fintype T] {f : T → U} (hf : Function.Injective f) (a : U) :
    countP (fun t => f t = a) ≤ 1 := count_one (fun _ _ h k => hf (h.trans k.symm))

abbrev adjacent {T U : Type} (l : T → C → U) (x : U) (t : T) := ∃ c, l t c = x

lemma hit3 {U : Type} {a b c x : U} (h : ∃ i : C, ![a,b,c] i = x) : a=x ∨ b=x ∨ c=x := by
  obtain ⟨i,h⟩ := h; fin_cases i <;> tauto

lemma dest_not_zero (pin : C → A) (r : Fin (q+1)) (c k : C) : dest (d:=d) pin r c ≠ tower 0 k := by
  by_cases h : r.val < q <;> simp [dest,h,tower,root]

lemma degree_bounds [Fintype A] [Fintype J] (p : A → C) (pin : C → A) (hp : Function.Injective pin)
    (f : J × C ≃ E d) (u : E d ≃ Fin q) (x : X d q) :
    let deg := countP (adjacent (leaves p pin f u) x)
    deg ≤ 4 ∧ (∀ c, x = tower 0 c → deg ≤ 2) ∧
      (∀ v, (∀ c, pin c ≠ v) → x = root v → deg ≤ 1) := by
  let orig := adjacent (fun j c => post (q:=q) (f (j,c))) x
  let copy := adjacent (fun e : E d => ![pre e,post e,tower (u e).succ (p e.1+2)]) x
  let grow := adjacent (fun t : Fin (q+1) × C => ![tower t.1 t.2,tower t.1 (t.2+2),dest pin t.1 t.2]) x
  have hs : countP (adjacent (leaves p pin f u) x) = countP orig + (countP copy + countP grow) :=
    (count_split _).trans (congrArg (_ + ·) (count_split _))
  have ho : countP orig ≤ 1 := by
    apply count_one
    rintro j k ⟨c,h⟩ ⟨b,h'⟩
    exact congrArg Prod.fst (f.injective (post_inj (h.trans h'.symm)))
  have hpre := count_fiber (@pre_inj A d q) x
  have hpost := count_fiber (@post_inj A d q) x
  have hd := count_fiber (dest_inj (q:=q) (d:=d) hp) x
  have h₁ : countP (fun t : Fin (q+1) × C => tower t.1 t.2 = x) ≤ 1 :=
    count_fiber (fun _ _ h => Sum.inr.inj h) x
  have h₂ : countP (fun t : Fin (q+1) × C => tower t.1 (t.2+2) = x) ≤ 1 := by
    apply count_fiber
    rintro ⟨r,c⟩ ⟨s,k⟩ h
    have h' := Prod.mk.inj (Sum.inr.inj h)
    exact Prod.ext h'.1 (add_right_cancel h'.2)
  have hsup : countP (fun e : E d => tower (u e).succ (p e.1+2) = x) ≤ 1 := by
    apply count_fiber
    intro e e' h
    exact u.injective (Fin.succ_injective _ (congrArg Prod.fst (Sum.inr.inj h)))
  rcases x with ⟨v,i⟩ | ⟨r,k⟩
  · have hc : countP copy ≤ 2 := by
      apply count_two _ hpre hpost
      intro e he; rcases hit3 he with h|h|h; exact Or.inl h; exact Or.inr h; contradiction
    have hg : countP grow ≤ 1 := by
      apply le_trans (count_mono _) hd
      intro t ht; rcases hit3 ht with h|h|h; contradiction; contradiction; exact h
    refine ⟨by omega,by intros; contradiction,?_⟩
    rintro w hw h
    have he := Sum.inl.inj h
    obtain rfl : v=w := congrArg Sigma.fst he
    obtain rfl : i=0 := (Sigma.mk.inj_iff.mp he).2.eq
    have hn (e : E d) : post (q:=q) e ≠ root v := by
      rintro h; have hv := congrArg (fun s : Σ v, Fin (d v+1) => s.2.val) (Sum.inl.inj h); simp at hv
    have ho0 : countP orig = 0 := count_none fun _ ⟨_,h⟩ => hn _ h
    have hc1 : countP copy ≤ 1 := by
      apply le_trans (count_mono _) hpre
      intro e he; rcases hit3 he with h|h|h; exact h; exact (hn _ h).elim; contradiction
    have hg0 : countP grow = 0 := by
      apply count_none; rintro ⟨r,c⟩ ht
      rcases hit3 ht with h|h|h; contradiction; contradiction
      by_cases hr : r.val < q <;> simp [dest,hr,tower,root,hw] at h
    omega
  · have ho0 : countP orig = 0 := count_none fun _ ⟨_,h⟩ => by contradiction
    have hc : countP copy ≤ 1 := by
      apply le_trans (count_mono _) hsup
      intro e he; rcases hit3 he with h|h|h; contradiction; contradiction; exact h
    have hg : countP grow ≤ 3 := count_three (fun _ => hit3) h₁ h₂ hd
    refine ⟨by omega,?_,by intros; contradiction⟩
    rintro c heq
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Sum.inr.inj heq)
    have hc0 : countP copy = 0 := by
      apply count_none; intro e he; rcases hit3 he with h|h|h; contradiction; contradiction
      exact Fin.succ_ne_zero _ (congrArg Prod.fst (Sum.inr.inj h))
    have hg2 : countP grow ≤ 2 := by
      apply count_two _ h₁ h₂
      intro t he; rcases hit3 he with h|h|h; exact Or.inl h; exact Or.inr h; exact (dest_not_zero _ _ _ _ h).elim
    omega

abbrev Var (W : Type) := (W × Fin 5) ⊕ C
abbrev Clauses (W G : Type) := (W × Fin 4 × Bool) ⊕ (G × C)

def varPal {W : Type} : Var W → C := Sum.elim (fun t => phase t.2) id

def signals {W : Type} (b : W → Bool) : Var W → C := Sum.elim (fun t => enc t.2 (b t.1)) id

def args {W G : Type} (a b z : G → W) : Clauses W G × C → Var W
  | (.inl (w,p,k),i) => ![.inl (w,p.castSucc), .inl (w,p.succ), .inr (lcol p k)] i
  | (.inr (g,j),i) =>
    ![![.inl (a g,0),.inl (z g,4),.inr 2],
      ![.inl (b g,0),.inl (z g,4),.inr 2],
      ![.inl (a g,0),.inl (b g,4),.inl (z g,2)]] j i

lemma sig_mem {W : Type} (b : W → Bool) (v : Var W) : signals b v ∈ pal (varPal v) := by
  rcases v with ⟨w,p⟩ | c; exact enc_mem _ _; exact pal_self _

lemma sig_link {W G : Type} (a b z : G → W) (s : W → Bool) (w : W) (p : Fin 4) (k : Bool) :
    (fun i => signals s (args a b z (.inl (w,p,k),i))) = ![enc p.castSucc (s w),enc p.succ (s w), lcol p k] := by
  funext i; fin_cases i <;> rfl

lemma sig_gate {W G : Type} (a b z : G → W) (s : W → Bool) (g : G) (j : C) :
    (fun i => signals s (args a b z (.inr (g,j),i))) = gateVals (sigVals (s (a g))) (sigVals (s (b g))) (sigVals (s (z g))) j := by
  funext i; fin_cases j <;> fin_cases i <;> rfl

lemma coarse_ok {W G : Type} (a b z : G → W) (s : W → Bool) (h : ∀ g, s (z g) = !(s (a g) && s (b g))) :
    ∀ j, tight (fun i => signals s (args a b z (j,i))) := by
  rintro (⟨w,p,k⟩ | ⟨g,j⟩)
  · rw [sig_link]; exact link_ok _ _ _
  · rw [sig_gate,h]; exact gate_ok _ _ _

lemma coarse_sound {W G : Type} (a b z : G → W) (v : Var W → C) (hp : ∀ t, v t ∈ pal (varPal t))
    (hc : ∀ c, v (.inr c) = c) (hl : ∀ j, legal (fun i => v (args a b z (j,i)))) :
    ∃ s : W → Bool, v = signals s ∧ ∀ g, s (z g) = !(s (a g) && s (b g)) := by
  choose s hs using fun w => enc_inv (v (.inl (w,0))) (hp (.inl (w,0)))
  have hval (w : W) (p : Fin 5) : v (.inl (w,p)) = enc p (s w) := by
    induction p using Fin.induction with
    | zero => exact (hs w).symm
    | succ p ih =>
      apply link_force p (s w) _ (hp (.inl (w,p.succ)))
      intro k; have h := hl (.inl (w,p,k))
      change legal (v ∘ ![.inl (w,p.castSucc), .inl (w,p.succ), .inr (lcol p k)]) at h
      simpa only [comp3,ih,hc] using h
  have he : v = signals s := by funext t; rcases t with ⟨w,p⟩|c; exact hval w p; exact hc c
  refine ⟨s,he,fun g => gate_force _ _ _ (fun j => ?_)⟩
  simpa only [he,sig_gate] using hl (.inr (g,j))

noncomputable def multiplicity {A O : Type} [Fintype O] (v : O → A) (a : A) : Nat := by
  classical exact Fintype.card {o // v o = a}

noncomputable def bundle {A O : Type} [Fintype O] (v : O → A) : O ≃ E (multiplicity v) := by
  classical exact (Equiv.sigmaFiberEquiv v).symm.trans (Equiv.sigmaCongrRight fun _ => Fintype.equivFin _)

lemma bundle_fst {A O : Type} [Fintype O] (v : O → A) (o : O) : (bundle v o).1 = v o := rfl

noncomputable def neighbors {T U : Type} (l : T → C → U) (j : T) : Finset U := by
  classical exact Finset.univ.image (l j)

lemma neighbor_count {T U : Type} (l : T → C → U) (j : T) (h : Function.Injective (l j)) : (neighbors l j).card = 3 := by
  classical
  unfold neighbors
  exact (Finset.card_image_of_injective _ h).trans (Finset.card_fin 3)

lemma in_neighbors {T U : Type} (l : T → C → U) (j : T) (i : U) : i ∈ neighbors l j ↔ adjacent l i j := by
  classical simp [neighbors,adjacent]

lemma deg_eq [Fintype J] [Fintype A] (p : A → C) (pin : C → A) (f : J × C ≃ E d) (u : E d ≃ Fin q)
    (x : X d q) [DecidablePred (fun j => x ∈ neighbors (leaves p pin f u) j)] :
    (Finset.univ.filter (fun j => x ∈ neighbors (leaves p pin f u) j)).card = countP (adjacent (leaves p pin f u) x) := by
  classical unfold countP; congr 1; ext j; simp only [Finset.mem_filter,Finset.mem_univ,true_and,in_neighbors]

lemma only_pins (p : A → C) (c : C) : ∃! x : X d q, lists p x = {c} := by
  refine ⟨tower 0 c,by simp [tower,lists],?_⟩
  intro x hx
  have card : (lists p x).card = 1 := by simp [hx]
  rcases x with ⟨v,i⟩|⟨r,b⟩
  · simp [lists,pal_size] at card
  · by_cases h : r=0
    · subst r; simpa [lists,tower] using hx
    · simp [lists,h,pal_size] at card

lemma size_lists (p : A → C) (x : X d q) : (lists p x).card = 1 ∨ (lists p x).card = 2 := by
  rcases x with ⟨v,i⟩|⟨r,b⟩; simp [lists,pal_size]; by_cases h : r=0 <;> simp [lists,h,pal_size]

lemma small_singleton (p : A → C) (x : X d q) (hc : (lists p x).card = 1) : ∃ c, x = tower 0 c := by
  rcases x with ⟨v,i⟩|⟨r,b⟩; simp [lists,pal_size] at hc
  by_cases h : r=0; exact ⟨b,by simp [tower,h]⟩; simp [lists,h,pal_size] at hc

lemma count_vertices {W G : Type} [Fintype W] [Fintype G] {d : Var W → Nat} {q : Nat}
    (f : Clauses W G × C ≃ E d) (u : E d ≃ Fin q) :
    Fintype.card (X d q) + Fintype.card (Y (Clauses W G) d q) ≤ 300 * (Fintype.card W+1)
      + 75 * (Fintype.card G - Fintype.card W) := by
  have he : Fintype.card (E d) = q := (Fintype.card_congr u).trans (Fintype.card_fin _)
  have hj := Fintype.card_congr f
  have hex : (∑ v, d v) = q := by simpa [E,Fintype.card_sigma] using he
  have hJ : Fintype.card (Clauses W G) = Fintype.card W * 8 + Fintype.card G * 3 := by
    simp [Clauses,Fintype.card_sum,Fintype.card_prod,C]
  have hA : Fintype.card (Var W) = Fintype.card W * 5 + 3 := by simp [Var,Fintype.card_sum,Fintype.card_prod,C]
  rw [Fintype.card_prod,hJ,Fintype.card_fin,he] at hj
  simp only [X,Y,Fintype.card_sum,Fintype.card_prod,Fintype.card_sigma,Fintype.card_fin,
    Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,smul_eq_mul,mul_one,hex,he,hJ,hA]
  omega

abbrev Wires (n : Nat) (gs : List (Nat × Nat)) := Fin (n+gs.length)
abbrev Gates (gs : List (Nat × Nat)) := Fin gs.length
abbrev valid (n : Nat) (gs : List (Nat × Nat)) := ∀ j < gs.length,
  (gs.getD j (0,0)).1 < n+j ∧ (gs.getD j (0,0)).2 < n+j

def leftWire {n gs} (h : valid n gs) (j : Gates gs) : Wires n gs :=
  ⟨(gs.getD j.val (0,0)).1,by have := (h _ j.isLt).1; have := j.isLt; omega⟩
def rightWire {n gs} (h : valid n gs) (j : Gates gs) : Wires n gs :=
  ⟨(gs.getD j.val (0,0)).2,by have := (h _ j.isLt).2; have := j.isLt; omega⟩
def outWire (n : Nat) {gs} (j : Gates gs) : Wires n gs := ⟨n+j.val,by have := j.isLt; omega⟩

def ev {n : Nat} (gs : List (Nat × Nat)) (x : Fin n → Bool) (w : Wires n gs) : Bool :=
  (gs.foldl step (List.ofFn x)).getD w.val false

lemma eval_wires {n gs} (h : valid n gs) (x : Fin n → Bool) :
    (∀ i : Fin n, ev gs x (Fin.castAdd gs.length i) = x i) ∧
    (∀ j, ev gs x (outWire n j) = !(ev gs x (leftWire h j) && ev gs x (rightWire h j))) ∧
    ∀ (s : Wires n gs → Bool), (∀ i : Fin n, s (Fin.castAdd gs.length i) = x i) →
      (∀ j, s (outWire n j) = !(s (leftWire h j) && s (rightWire h j))) → s = ev gs x := by
  have hl : (List.ofFn x).length = n := List.length_ofFn
  have hv : valid (List.ofFn x).length gs := by simpa only [hl] using h
  have he := (eval_spec (List.ofFn x) gs hv).2
  have getx (i : Fin n) : (List.ofFn x).getD i.val false = x i := by
    simp [List.getD_eq_getElem?_getD,i.isLt]
  constructor
  · intro i
    exact (he.1 i.val (by simpa only [hl] using i.isLt)).trans (getx i)
  constructor
  · intro j
    have hj := he.2 j.val j.isLt
    rw [hl] at hj
    exact hj
  · intro s hi hg
    let val := fun i : Nat => if h : i < n+gs.length then s ⟨i,h⟩ else false
    have vs : spec (List.ofFn x) gs val := by
      constructor
      · rw [hl]; intro i ib
        simpa [val,show i < n+gs.length by omega,ib] using hi ⟨i,ib⟩
      · rw [hl]; intro j jb
        have h₁ := (leftWire h ⟨j,jb⟩).isLt
        have h₂ := (rightWire h ⟨j,jb⟩).isLt
        have h₃ := (outWire n (gs:=gs) ⟨j,jb⟩).isLt
        dsimp [leftWire,rightWire,outWire] at h₁ h₂ h₃
        simpa only [val,h₁,h₂,h₃,↓reduceDIte,leftWire,rightWire,outWire] using hg ⟨j,jb⟩
    funext w
    have hx := spec_unique hv vs he w.val (by simpa only [hl] using w.isLt)
    simpa [val,w.isLt,ev] using hx

abbrev coloring {U V : Type} (L : U → Finset C) (N : V → Finset U) (z : (U → C) × (V → C)) :=
  (∀ i, z.1 i ∈ L i) ∧ ∀ j, ∀ i ∈ N j, z.1 i ≠ z.2 j

lemma bit_inj : ∀ a b : Bool, (if a then (1:C) else 0) = (if b then 1 else 0) → a=b := by decide

lemma solution {n gs} (hv : valid n gs) {d : Var (Wires n gs) → Nat} {q : Nat}
    (f : Clauses (Wires n gs) (Gates gs) × C ≃ E d) (u : E d ≃ Fin q)
    (hf : ∀ o, (f o).1 = args (leftWire hv) (rightWire hv) (outWire n) o) (x : Fin n → Bool) :
    let port := fun w : Wires n gs => root (d:=d) (q:=q) (Sum.inl (w,0))
    let N := neighbors (leaves varPal Sum.inr f u)
    let input := fun z : (X d q → C) × (Y (Clauses (Wires n gs) (Gates gs)) d q → C) =>
      ∀ i : Fin n, z.1 (port (Fin.castAdd gs.length i)) = if x i then 1 else 0
    ∃ z, coloring (lists varPal) N z ∧ input z ∧
      (∀ y, coloring (lists varPal) N y → input y → y=z) ∧
      ∀ w, z.1 (port w) = if ev gs x w then 1 else 0 := by
  dsimp only
  let a := leftWire hv
  let b := rightWire hv
  let o := outWire n (gs:=gs)
  let l := leaves varPal Sum.inr f u
  let s := ev gs x
  obtain ⟨si,sg,su⟩ := eval_wires hv x
  obtain ⟨hm,ht⟩ := realize varPal Sum.inr f u (signals s) (sig_mem s) (fun _ => rfl)
    (by intro j; simpa only [hf] using coarse_ok a b o s sg j)
  choose center hcenter uniqueCenter using ht
  refine ⟨(label (signals s),center),⟨hm,?_⟩,?_,?_,fun w => enc_first (s w)⟩
  · intro j i hi
    obtain ⟨k,rfl⟩ := (in_neighbors _ _ _).mp hi
    exact hcenter j k
  · intro i
    change enc 0 (ev gs x (Fin.castAdd gs.length i)) = _
    rw [si,enc_first]
  · rintro ⟨y,m⟩ hy hi
    have hleg (j) : legal (y ∘ l j) := ⟨m j,fun k => hy.2 j (l j k) ((in_neighbors _ _ _).2 ⟨k,rfl⟩)⟩
    obtain ⟨he,hm',hc,ht'⟩ := recover varPal Sum.inr (fun _ => rfl) f u y hy.1 hleg
    obtain ⟨t,hvals,hgate⟩ := coarse_sound a b o (fun v => y (root v)) hm' hc (by simpa only [hf] using ht')
    have hi' (i : Fin n) : t (Fin.castAdd gs.length i) = x i := by
      have h := congrFun hvals (Sum.inl (Fin.castAdd gs.length i,0))
      change y (root _) = enc 0 (t (Fin.castAdd gs.length i)) at h
      have hi₀ := hi i
      change y (root _) = _ at hi₀
      rw [h,enc_first] at hi₀
      exact bit_inj _ _ hi₀
    have hts := su t hi' hgate
    have hy' : y = label (signals s) := he.trans (congrArg label (hvals.trans (congrArg signals hts)))
    apply Prod.ext hy'
    funext j
    apply uniqueCenter j
    intro k; rw [← hy']; exact hy.2 j (l j k) ((in_neighbors _ _ _).2 ⟨k,rfl⟩)
noncomputable def ixDegree {X Y : Type} [Fintype Y] (N : Y → Finset X) (i : X) : Nat := by
  classical
  exact (Finset.univ.filter fun j => i ∈ N j).card

def ixGood {X Y : Type} (L : X → Finset (Fin 3)) (N : Y → Finset X)
    (z : (X → Fin 3) × (Y → Fin 3)) :=
  (∀ i, z.1 i ∈ L i) ∧ ∀ j, ∀ i ∈ N j, z.1 i ≠ z.2 j

def ixInput {I W X Y : Type} (inputWire : I → W) (port : W → X) (x : I → Bool)
    (z : (X → Fin 3) × (Y → Fin 3)) :=
  ∀ i, z.1 (port (inputWire i)) = if x i then 1 else 0

def ixOK {I W X Y : Type} [Fintype Y] (inputWire : I → W) (eval : (I → Bool) → W → Bool)
    (L : X → Finset (Fin 3)) (N : Y → Finset X) (port : W → X) : Prop :=
  Function.Injective port ∧
  (∀ c : Fin 3, ∃! i : X, L i = {c}) ∧
  (∀ i, ((L i).card = 1 ∨ (L i).card = 2) ∧ ixDegree N i ≤ 4 ∧ ((L i).card = 1 → ixDegree N i ≤ 2)) ∧
  (∀ w, L (port w) = {0,1} ∧ ixDegree N (port w) ≤ 1) ∧ (∀ j, (N j).card = 3) ∧
  ∀ x, ∃ z, ixGood L N z ∧ ixInput inputWire port x z ∧
    (∀ y, ixGood L N y → ixInput inputWire port x y → y = z) ∧
    ∀ w, z.1 (port w) = if eval x w then 1 else 0

theorem ixFinite {I W X Y : Type} [Fintype X] [Fintype Y] {inputWire : I → W}
    {eval : (I → Bool) → W → Bool} {L : X → Finset (Fin 3)} {N : Y → Finset X} {port : W → X}
    (H : ixOK inputWire eval L N port) :
    ∃ (L' : Fin (Fintype.card X) → Finset (Fin 3)) (N' : Fin (Fintype.card Y) → Finset (Fin (Fintype.card X)))
      (port' : W → Fin (Fintype.card X)), ixOK inputWire eval L' N' port' := by
  classical
  let e := Fintype.equivFin X
  let f := Fintype.equivFin Y
  let L' (i : Fin (Fintype.card X)) := L (e.symm i)
  let N' (j : Fin (Fintype.card Y)) := (N (f.symm j)).map e.toEmbedding
  have mem (j i) : i ∈ N' j ↔ e.symm i ∈ N (f.symm j) := Finset.mem_map_equiv
  have deg (i) : ixDegree N' i = ixDegree N (e.symm i) := by
    let _ : DecidableEq (Fin (Fintype.card X)) := fun _ _ => Classical.propDecidable _
    unfold ixDegree
    refine Finset.card_bij (fun j _ => f.symm j) ?_ (fun _ _ _ _ h => f.symm.injective h) ?_
    · intro j hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (mem _ _).mp (Finset.mem_filter.mp hj).2⟩
    · intro j hj
      refine ⟨f j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (mem _ _).mpr ?_⟩, f.symm_apply_apply j⟩
      simpa using (Finset.mem_filter.mp hj).2
  rcases H with ⟨hp, hs, hd, hw, hc, hr⟩
  refine ⟨L', N', e ∘ port, e.injective.comp hp, ?_, ?_, ?_, ?_, ?_⟩
  · intro c
    obtain ⟨i, hi, hu⟩ := hs c
    refine ⟨e i, by simpa [L'] using hi, ?_⟩
    intro j hj
    simpa using congrArg e (hu (e.symm j) hj)
  · intro i
    simpa only [L', deg] using hd (e.symm i)
  · intro w
    simpa only [Function.comp_apply, L', deg, Equiv.symm_apply_apply] using hw w
  · intro j
    simpa [N'] using hc (f.symm j)
  · intro x
    obtain ⟨z, hz, hx, hu, ho⟩ := hr x
    refine ⟨⟨z.1 ∘ e.symm, z.2 ∘ f.symm⟩, ?_, ?_, ?_, ?_⟩
    · exact ⟨fun i => hz.1 _, fun j i hi => hz.2 _ _ ((mem j i).mp hi)⟩
    · intro i
      simpa using hx i
    · intro y hy hyx
      let p : (X → Fin 3) × (Y → Fin 3) := (y.1 ∘ e, y.2 ∘ f)
      have hg : ixGood L N p := by
        constructor
        · intro i
          simpa [L', p] using hy.1 (e i)
        · intro j i hi
          apply hy.2 (f j) (e i)
          exact (mem _ _).mpr (by simpa using hi)
      have he := hu p hg (fun i => hyx i)
      apply Prod.ext
      · funext i
        simpa [p] using congrArg (fun q : (X → Fin 3) × (Y → Fin 3) => q.1 (e.symm i)) he
      · funext j
        simpa [p] using congrArg (fun q : (X → Fin 3) × (Y → Fin 3) => q.2 (f.symm j)) he
    · intro w
      simpa using ho w


theorem ixFiniteBound {I W X Y : Type} [Fintype X] [Fintype Y] (inputWire : I → W) (eval : (I → Bool) → W → Bool)
    (L : X → Finset (Fin 3)) (N : Y → Finset X) (port : W → X) (bound : Nat)
    (hbound : Fintype.card X + Fintype.card Y ≤ bound) (hg : ixOK inputWire eval L N port) :
    (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
     let C := Fin 3
     ∃ (k m : Nat) (L : Fin k → Finset C) (N : Fin m → Finset (Fin k)) (port : W → Fin k),
    let deg := fun i : Fin k => (Finset.univ.filter (fun j : Fin m => i ∈ N j)).card
    let good := fun (z : (Fin k → C) × (Fin m → C)) =>
      (∀ i, z.1 i ∈ L i) ∧ ∀ j, ∀ i ∈ N j, z.1 i ≠ z.2 j
    let input := fun (x : I → Bool) (z : (Fin k → C) × (Fin m → C)) =>
      ∀ i : I, z.1 (port (inputWire i)) = if x i then 1 else 0
    k+m ≤ bound ∧ Function.Injective port ∧
    (∀ c : C, ∃! i : Fin k, L i = {c}) ∧
    (∀ i, ((L i).card = 1 ∨ (L i).card = 2) ∧ deg i ≤ 4 ∧ ((L i).card = 1 → deg i ≤ 2)) ∧
    (∀ w, L (port w) = {0,1} ∧ deg (port w) ≤ 1) ∧ (∀ j, (N j).card = 3) ∧
    ∀ x, ∃ z, good z ∧ input x z ∧ (∀ y, good y → input x y → y = z) ∧
      ∀ w : W, z.1 (port w) = if eval x w then 1 else 0) := by
  obtain ⟨L', N', p', h⟩ := ixFinite hg
  refine ⟨_, _, L', N', p', hbound, ?_⟩
  unfold ixOK ixInput ixGood ixDegree at h
  convert! h using 1
  congr!


lemma diagram {n gs} (hv : valid n gs) {d : Var (Wires n gs) → Nat} {q : Nat}
    (f : Clauses (Wires n gs) (Gates gs) × C ≃ E d) (u : E d ≃ Fin q)
    (hf : ∀ o, (f o).1 = args (leftWire hv) (rightWire hv) (outWire n) o) :
    ixOK (fun i : Fin n => Fin.castAdd gs.length i) (ev gs) (lists varPal)
      (neighbors (leaves varPal Sum.inr f u)) (fun w => root (Sum.inl (w,0))) := by
  classical
  have bounds := degree_bounds varPal Sum.inr Sum.inr_injective f u
  refine ⟨?_, only_pins _, ?_, ?_, ?_, solution hv f u hf⟩
  · intro v w h
    exact congrArg Prod.fst (Sum.inl.inj (root_inj h))
  · intro x
    have h := bounds x
    unfold ixDegree
    rw [deg_eq]
    refine ⟨size_lists _ _,h.1,?_⟩
    intro hc; obtain ⟨c,rfl⟩ := small_singleton _ _ hc; exact h.2.1 _ rfl
  · intro w
    refine ⟨by rfl,?_⟩
    unfold ixDegree
    rw [deg_eq]
    exact (bounds _).2.2 (Sum.inl (w,0)) (by simp) rfl
  · intro j
    exact neighbor_count _ _ (leaf_distinct varPal Sum.inr f u j)
end PEqualNP.Outside.L_lib_2953

open PEqualNP.Outside.L_lib_2953

theorem PEqualNP.Outside.L_lib_2953 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∃ K : Nat, ∀ (n : Nat) (net : List (Nat × Nat)),
  (∀ j < net.length, let e := net.getD j (0,0)
    e.1 < n+j ∧ e.2 < n+j) →
  let C := Fin 3
  let W := Fin (n+net.length)
  let run := fun (x : Fin n → Bool) => net.foldl
    (fun (a : List Bool) e => a ++ [!(a.getD e.1 false && a.getD e.2 false)]) (List.ofFn x)
  ∃ (k m : Nat) (L : Fin k → Finset C) (N : Fin m → Finset (Fin k)) (port : W → Fin k),
    let deg := fun i : Fin k => (Finset.univ.filter (fun j : Fin m => i ∈ N j)).card
    let good := fun (z : (Fin k → C) × (Fin m → C)) =>
      (∀ i, z.1 i ∈ L i) ∧ ∀ j, ∀ i ∈ N j, z.1 i ≠ z.2 j
    let input := fun (x : Fin n → Bool) (z : (Fin k → C) × (Fin m → C)) =>
      ∀ i : Fin n, z.1 (port (Fin.castAdd net.length i)) = if x i then 1 else 0
    k+m ≤ K*(n+net.length+1) ∧ Function.Injective port ∧
    (∀ c : C, ∃! i : Fin k, L i = {c}) ∧
    (∀ i, ((L i).card = 1 ∨ (L i).card = 2) ∧ deg i ≤ 4 ∧ ((L i).card = 1 → deg i ≤ 2)) ∧
    (∀ w, L (port w) = {0,1} ∧ deg (port w) ≤ 1) ∧ (∀ j, (N j).card = 3) ∧
    ∀ x, ∃ z, good z ∧ input x z ∧ (∀ y, good y → input x y → y = z) ∧
      ∀ w : W, z.1 (port w) = if (run x).getD w.val false then 1 else 0) := by
  classical
  refine ⟨300,?_⟩
  intro n gs hv
  let a := args (leftWire hv) (rightWire hv) (outWire n)
  let d := multiplicity a
  let f := bundle a
  let u := Fintype.equivFin (E d)
  have h := count_vertices f u
  have bound : Fintype.card (X d (Fintype.card (E d))) + Fintype.card (Y (Clauses (Wires n gs) (Gates gs)) d (Fintype.card (E d))) ≤ 300 * (n+gs.length+1) := by
    simpa [Wires,Gates] using h
  exact ixFiniteBound (fun i : Fin n => Fin.castAdd gs.length i) (ev gs) (lists varPal)
    (neighbors (leaves varPal Sum.inr f u)) (fun w => root (Sum.inl (w,0))) _ bound
    (diagram hv f u (bundle_fst a))
