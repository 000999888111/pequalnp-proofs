import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.List.Induction
import Mathlib.Data.List.OfFn
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.CongrExclamation
import Mathlib.Tactic.Convert
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto

-- NAND gadgets adapted from public L-lib-2953, PR #66844, commit 26ec47a.

namespace PEqualNP.Outside.L_lib_2968.NAND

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
  exact Fin.castSucc_injective _ (eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inl.inj h)).2)

lemma post_inj : Function.Injective (@post A d q) := by
  rintro ⟨v,i⟩ ⟨w,j⟩ h
  obtain rfl : v = w := congrArg Sigma.fst (Sum.inl.inj h)
  congr 1
  exact Fin.succ_injective _ (eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inl.inj h)).2)

lemma root_inj : Function.Injective (@root A d q) := fun _ _ h => congrArg Sigma.fst (Sum.inl.inj h)

lemma pre_ne_post (e : E d) : pre (q:=q) e ≠ post e := by
  intro h
  have h' := (eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inl.inj h)).2)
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
    obtain rfl : i=0 := (eq_of_heq (Sigma.mk.inj_iff.mp he).2)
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
end PEqualNP.Outside.L_lib_2968.NAND


namespace PEqualNP.Outside.L_lib_2968

private def clauseGate (n j : Nat) (v : Fin 3 → Nat) (s : Fin 3 → Bool) (t : Nat) : Nat × Nat :=
  let a := n+6*j
  let z := fun i : Fin 3 => if s i then a+i.val else v i
  match t with
  | 0 => (v 0,v 0)
  | 1 => (v 1,v 1)
  | 2 => (v 2,v 2)
  | 3 => (z 0,z 1)
  | 4 => (a+3,a+3)
  | _ => (a+4,z 2)

theorem formula {n b : Nat} (var : Fin b → Fin 3 → Fin n) (sign : Fin b → Fin 3 → Bool) :
    ∃ gs : List (Nat×Nat), ∃ out : Fin b → NAND.Wires n gs, NAND.valid n gs ∧
      gs.length ≤ 12*(n+b+1) ∧ Function.Injective out ∧
      ∀ (x : Fin n→Bool) (q : Fin b), NAND.ev gs x (out q)=true ↔ ∃ h, x (var q h)=sign q h := by
  let gate (i : Fin (6*b)) :=
    let q : Fin b := ⟨i.val / 6, by have := i.isLt; omega⟩
    clauseGate n q.val (fun t => (var q t).val) (sign q) (i.val % 6)
  let gs := List.ofFn gate
  have len : gs.length = 6*b := List.length_ofFn
  have atGate (q : Fin b) (t : Nat) (ht : t < 6) :
      gs.getD (6*q.val+t) (0,0) = clauseGate n q.val (fun i => (var q i).val) (sign q) t := by
    have hi : 6*q.val+t < 6*b := by have := q.isLt; omega
    have hd : (6*q.val+t)/6 = q.val := by omega
    have hm : (6*q.val+t) % 6 = t := by omega
    simp [gs, List.getD_eq_getElem?_getD, hi, gate, hd, hm]
  have valid : NAND.valid n gs := by
    intro j hj
    rw [len] at hj
    let q : Fin b := ⟨j/6,by omega⟩
    have eqj : j = 6*q.val + j % 6 := by dsimp [q]; omega
    have g := atGate q (j % 6) (by omega)
    rw [←eqj] at g
    rw [g]
    have v0 := (var q 0).isLt
    have v1 := (var q 1).isLt
    have v2 := (var q 2).isLt
    have cases : j % 6=0 ∨ j % 6=1 ∨ j % 6=2 ∨ j % 6=3 ∨ j % 6=4 ∨ j % 6=5 := by omega
    rcases cases with h|h|h|h|h|h <;> simp [h,clauseGate] <;> (try split_ifs) <;> omega
  let out (q : Fin b) : NAND.Wires n gs := ⟨n+6*q.val+5,by rw [len]; have := q.isLt; omega⟩
  refine ⟨gs,out,valid,by rw [len]; omega,?_,?_⟩
  · intro a b e
    have he := congrArg Fin.val e
    apply Fin.ext
    change n+6*a.val+5 = n+6*b.val+5 at he
    omega
  · intro x q
    let xs := List.ofFn x
    let f (i : Nat) := (gs.foldl NAND.step xs).getD i false
    have lx : xs.length = n := List.length_ofFn
    have vs := (NAND.eval_spec xs gs (by rw [lx]; exact valid)).2
    have inp (t : Fin 3) : f (var q t).val = x (var q t) := by
      have e := vs.1 _ (show (var q t).val < xs.length by rw [lx]; exact (var q t).isLt)
      simpa [xs,List.getD_eq_getElem?_getD,(var q t).isLt,f] using e
    have ge (t : Nat) (ht : t<6) :
        f (n+6*q.val+t) =
          !(f (clauseGate n q.val (fun i => (var q i).val) (sign q) t).1 &&
            f (clauseGate n q.val (fun i => (var q i).val) (sign q) t).2) := by
      have e := vs.2 (6*q.val+t) (by rw [len]; have := q.isLt; omega)
      rw [atGate q t ht,lx] at e
      exact (Nat.add_assoc n (6*q.val) t ▸ e : _)
    have h0 := ge 0 (by decide)
    have h1 := ge 1 (by decide)
    have h2 := ge 2 (by decide)
    have h3 := ge 3 (by decide)
    have h4 := ge 4 (by decide)
    have h5 := ge 5 (by decide)
    change f (n+6*q.val+5) = true ↔ _
    have hex : (∃ h, x (var q h)=sign q h) ↔
        (x (var q 0)=sign q 0 ∨ x (var q 1)=sign q 1 ∨ x (var q 2)=sign q 2) := by
      constructor
      · rintro ⟨h,e⟩
        have cases : h = 0 ∨ h = 1 ∨ h = 2 := by have := h.isLt; omega
        rcases cases with rfl | rfl | rfl <;> aesop
      · rintro (e|e|e)
        · exact ⟨0,e⟩
        · exact ⟨1,e⟩
        · exact ⟨2,e⟩
    rw [hex]
    cases s0 : sign q 0 <;> cases s1 : sign q 1 <;> cases s2 : sign q 2 <;>
      simp [clauseGate,s0,s1,s2,inp] at h0 h1 h2 h3 h4 h5 ⊢ <;>
      simp_all [or_assoc]

end PEqualNP.Outside.L_lib_2968


namespace PEqualNP.Outside.L_lib_2968

abbrev Col := Fin 3
abbrev Left (k b : Nat) := Fin k ⊕ (Fin b × Col)
abbrev Right (m b : Nat) := Fin m ⊕ ((Fin b × Col) ⊕ Fin b)
def old {k b : Nat} (v : Fin k) : Left k b := .inl v
def here {k b : Nat} (j : Fin b) (c : Col) : Left k b := .inr (j,c)
def prev {k b : Nat} (pin : Col → Fin k) (i : Fin b) (c : Col) : Left k b :=
  if h : i.val=0 then old (pin c) else here ⟨i.val-1,by have := i.isLt; omega⟩ c

private theorem prev_inj {k b : Nat} (pin : Col → Fin k) (hp : Function.Injective pin) :
    Function.Injective (fun t : Fin b × Col => prev pin t.1 t.2) := by
  rintro ⟨i,c⟩ ⟨j,d⟩ h
  by_cases hi : i.val=0 <;> by_cases hj : j.val=0 <;> simp [prev,hi,hj,old,here] at h
  · have e : i=j := Fin.ext (hi.trans hj.symm)
    exact Prod.ext e (hp h)
  · have a := h.1
    have e : i=j := Fin.ext (by omega)
    exact Prod.ext e h.2

private theorem prev_ne_here {k b : Nat} (pin : Col → Fin k) (i : Fin b) (c d : Col) :
    prev pin i c ≠ here i d := by
  by_cases h : i.val=0
  · simp [prev,h,here,old]
  · intro he
    rw [prev,dite_eq_right h] at he
    have hh := congrArg (fun z : Fin b × Col => z.1.val) (Sum.inr.inj he)
    change i.val-1=i.val at hh
    omega

def clone {k b : Nat} (pin : Col → Fin k) (t : Fin b × Col) : Col → Left k b :=
  ![prev pin t.1 t.2,prev pin t.1 (t.2+2),here t.1 t.2]
def gate {k b : Nat} (tip : Fin b → Fin k) (i : Fin b) : Col → Left k b :=
  ![here i 1,here i 2,old (tip i)]

noncomputable def extN {k m b : Nat} (N : Fin m → Finset (Fin k)) (pin : Col → Fin k)
    (tip : Fin b → Fin k) : Right m b → Finset (Left k b)
  | .inl j => (N j).map ⟨old,Sum.inl_injective⟩
  | .inr (.inl t) => NAND.neighbors (clone pin) t
  | .inr (.inr j) => NAND.neighbors (gate tip) j

def extL {k b : Nat} (L : Fin k → Finset Col) : Left k b → Finset Col
  | .inl v => L v
  | .inr (_,c) => NAND.pal c

private theorem from_old {k m b : Nat} (N : Fin m → Finset (Fin k)) (pin : Col → Fin k)
    (tip : Fin b → Fin k) (v : Fin k) (j : Fin m) :
    (Sum.inl v : Left k b)∈extN N pin tip (.inl j) ↔ v∈N j := by
  constructor
  · intro h
    obtain ⟨a,ha,rfl'⟩ := Finset.mem_map.mp h
    have av : a=v := Sum.inl.inj rfl'
    simpa [av] using ha
  · intro h; exact Finset.mem_map.mpr ⟨v,h,rfl⟩

private theorem fixed_step : ∀ c v d : Col, v∈NAND.pal c → c≠d → c+2≠d → v≠d →
    v=c ∧ d=c+1 := by decide
private theorem pin_colors : ∀ c : Col, c≠c+1 ∧ c+2≠c+1 ∧ c≠c+2 := by decide
private theorem center_zero : ∀ a : Col, 1≠a → 2≠a → a=0 := by decide

private theorem sizes {k m b : Nat} (N : Fin m → Finset (Fin k)) (pin : Col → Fin k)
    (hp : Function.Injective pin) (tip : Fin b → Fin k) (hN : ∀ j, (N j).card=3) :
    ∀ j, (extN N pin tip j).card=3 := by
  rintro (j|⟨i,c⟩|i)
  · simpa [extN] using hN j
  · apply NAND.neighbor_count
    have pd : prev pin i c≠prev pin i (c+2) := by
      intro h
      have e : (i,c)=(i,c+2) := prev_inj pin hp h
      exact (pin_colors c).2.2 (congrArg Prod.snd e)
    intro a b h
    fin_cases a <;> fin_cases b <;> simp_all [clone,prev_ne_here,Ne.symm (prev_ne_here pin i c c),
      Ne.symm (prev_ne_here pin i (c+2) c)]
  · apply NAND.neighbor_count
    intro a b h
    fin_cases a <;> fin_cases b <;> simp_all [gate,here,old]

private theorem count_degree {U V : Type} [Fintype V] (N : V → Finset U) (v : U) :
    NAND.ixDegree N v = NAND.countP (fun j => v∈N j) := by
  classical
  unfold NAND.ixDegree NAND.countP
  congr 1
  ext j
  simp

private theorem degrees {k m b : Nat} (L : Fin k → Finset Col) (N : Fin m → Finset (Fin k))
    (pin : Col → Fin k) (hp : Function.Injective pin) (hpin : ∀ c, L (pin c)={c})
    (tip : Fin b → Fin k) (ht : Function.Injective tip) (htp : ∀ q, L (tip q)={0,1})
    (dall : ∀ i, NAND.ixDegree N i≤4) (ds : ∀ i, (L i).card=1 → NAND.ixDegree N i≤2)
    (dt : ∀ q, NAND.ixDegree N (tip q)≤1) :
    ∀ x : Left k b, NAND.ixDegree (extN N pin tip) x≤4 := by
  classical
  intro x
  let orig (j : Fin m) := x∈extN N pin tip (.inl j)
  let cp (t : Fin b × Col) := NAND.adjacent (clone pin) x t
  let ask (j : Fin b) := NAND.adjacent (gate tip) x j
  have all : NAND.ixDegree (extN N pin tip) x =
      NAND.countP orig+(NAND.countP cp+NAND.countP ask) := by
    rw [count_degree]
    rw [NAND.count_split,NAND.count_split (fun t => x∈extN N pin tip (.inr t))]
    congr 2
    · unfold NAND.countP; congr 1; ext t; simp [cp,extN,NAND.in_neighbors]
    · unfold NAND.countP; congr 1; ext j; simp [ask,extN,NAND.in_neighbors]
  have pc := prev_inj (b:=b) pin hp
  have sc : Function.Injective (fun t : Fin b × Col => prev pin t.1 (t.2+2)) := by
    intro t r he
    have eq : (t.1,t.2+2)=(r.1,r.2+2) := pc he
    exact Prod.ext (Prod.mk.inj eq).1 (add_right_cancel (Prod.mk.inj eq).2)
  have hc : Function.Injective (fun t : Fin b × Col => (here t.1 t.2 : Left k b)) :=
    fun _ _ h => Sum.inr.inj h
  have hit (t) (h : cp t) := NAND.hit3 h
  have hit' (i) (h : ask i) := NAND.hit3 h
  have cmax : NAND.countP cp≤3 := NAND.count_three hit (NAND.count_fiber pc x)
    (NAND.count_fiber sc x) (NAND.count_fiber hc x)
  have amax : NAND.countP ask≤1 := by
    apply NAND.count_one
    intro i j a z
    rcases hit' i a with e|e|e <;> rcases hit' j z with e'|e'|e' <;>
      have g := e.trans e'.symm <;> simp [here,old] at g <;> first | exact g | exact ht g
  rcases x with i|⟨j,c⟩
  · have oo : NAND.countP orig=NAND.ixDegree N i := by
      unfold NAND.countP NAND.ixDegree
      congr 1; ext t; simp [orig,from_old]
    have two : NAND.countP cp≤2 := NAND.count_two
      (fun t h => by rcases hit t h with h|h|h; exact Or.inl h; exact Or.inr h; cases h)
      (NAND.count_fiber pc _) (NAND.count_fiber sc _)
    by_cases ispin : ∃ c, pin c=i
    · obtain ⟨d,rfl⟩ := ispin
      have bound := ds (pin d) (by rw [hpin]; simp)
      have absent : NAND.countP ask=0 := NAND.count_none (by
        intro t hh
        rcases hit' t hh with g|g|g <;> simp [here,old] at g
        have li := congrArg L g
        rw [hpin,htp] at li
        have := congrArg Finset.card li
        simp at this)
      omega
    · have absent : NAND.countP cp=0 := NAND.count_none (by
        have never (t : Fin b) (d : Col) : prev pin t d≠Sum.inl i := by
          intro e
          unfold prev at e
          split at e
          · exact ispin ⟨_,Sum.inl.inj e⟩
          · cases e
        rintro ⟨t,d⟩ hh
        rcases hit (t,d) hh with g|g|g
        · exact never _ _ g
        · exact never _ _ g
        · cases g)
      by_cases istip : ∃ t, tip t=i
      · obtain ⟨t,rfl⟩ := istip
        have := dt t
        omega
      · have az : NAND.countP ask=0 := NAND.count_none (by
          intro t hh
          rcases hit' t hh with g|g|g
          · cases g
          · cases g
          · exact istip ⟨_,Sum.inl.inj g⟩)
        have := dall i
        omega
  · have no : NAND.countP orig=0 := NAND.count_none (by
      intro t ht
      obtain ⟨v,hv,he⟩ := Finset.mem_map.mp ht
      cases he)
    omega


def mark {m b : Nat} (q : Fin b) : Right m b := .inr (.inr q)
def headPin {k b : Nat} (tip : Fin b → Fin k) (q : Fin b) : Left k b := old (tip q)
def copyNode {m b : Nat} (t : Fin b × Col) : Right m b := .inr (.inl t)

def Rules {U V : Type} {b : Nat} (N : V → Finset U) (tag : Fin b → V) (tip : Fin b → U)
    (S : Finset (Fin b)) (z : (U → Col) × (V → Col)) :=
  ∀ j, ∀ i∈N j, (∀ q, tag q=j → tip q=i → q∈S) → z.1 i≠z.2 j
def Fits {U V : Type} {n b : Nat} (L : U → Finset Col) (N : V → Finset U)
    (port : Fin n → U) (tag : Fin b → V) (tip : Fin b → U) (S : Finset (Fin b))
    (x : Fin n → Bool) (z : (U → Col) × (V → Col)) :=
  (∀ i, z.1 i∈L i) ∧ (∀ i, z.1 (port i)=if x i then 1 else 0) ∧ Rules N tag tip S z

private theorem rules_iff {k m b : Nat} (N : Fin m → Finset (Fin k)) (pin : Col → Fin k)
    (tip : Fin b → Fin k) (S : Finset (Fin b)) (z : (Left k b → Col) × (Right m b → Col)) :
    Rules (extN N pin tip) mark (headPin tip) S z ↔
      (∀ j, ∀ i∈N j, z.1 (old i)≠z.2 (.inl j)) ∧
      (∀ t d, z.1 (clone pin t d)≠z.2 (copyNode t)) ∧
      ∀ i, z.1 (here i 1)≠z.2 (mark i) ∧ z.1 (here i 2)≠z.2 (mark i) ∧
        (i∈S → z.1 (old (tip i))≠z.2 (mark i)) := by
  classical
  constructor
  · intro h
    refine ⟨?_,?_,?_⟩
    · intro j i hi
      exact h (.inl j) (old i) (Finset.mem_map.mpr ⟨i,hi,rfl⟩) (by simp [mark])
    · intro t d
      exact h (copyNode t) (clone pin t d) ((NAND.in_neighbors _ _ _).mpr ⟨d,rfl⟩)
        (by simp [mark,copyNode])
    · intro i
      have call (d : Col) := h (mark i) (gate tip i d) ((NAND.in_neighbors _ _ _).mpr ⟨d,rfl⟩)
      refine ⟨call 0 (by simp [mark,headPin,gate,here,old]),call 1 (by simp [mark,headPin,gate,here,old]),?_⟩
      intro hi
      exact call 2 (by simp [mark,hi])
  · rintro ⟨base,copy,last⟩ (j|t|j) v hv on
    · obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hv
      exact base j i hi
    · obtain ⟨c,rfl⟩ := (NAND.in_neighbors _ _ _).mp hv
      exact copy t c
    · obtain ⟨c,rfl⟩ := (NAND.in_neighbors _ _ _).mp hv
      fin_cases c
      · exact (last j).1
      · exact (last j).2.1
      · exact (last j).2.2 (on j rfl rfl)

private def extendColor {k m b : Nat} (z : (Fin k → Col) × (Fin m → Col)) :
    (Left k b → Col) × (Right m b → Col) :=
  (Sum.elim z.1 Prod.snd,Sum.elim z.2 (Sum.elim (fun p => p.2+1) (fun _ => 0)))

private theorem prevVal {k b : Nat} (pin : Col → Fin k) (y : Fin k → Col)
    (p : ∀ c, y (pin c)=c) (q : Fin b) (c : Col) :
    Sum.elim y Prod.snd (prev pin q c)=c := by
  by_cases h : q.val=0 <;> simp [prev,h,old,here,p]

private theorem unique_extension {k m n b : Nat} (L : Fin k → Finset Col)
    (N : Fin m → Finset (Fin k)) (pin : Col → Fin k) (hpin : ∀ c, L (pin c)={c})
    (port : Fin n → Fin k) (tip : Fin b → Fin k) (S : Finset (Fin b)) (x : Fin n → Bool)
    (z : (Fin k → Col) × (Fin m → Col)) (good : NAND.ixGood L N z)
    (inputs : ∀ i, z.1 (port i)=if x i then 1 else 0)
    (only : ∀ y, NAND.ixGood L N y → (∀ i, y.1 (port i)=if x i then 1 else 0) → y=z)
    (y : (Left k b → Col) × (Right m b → Col)) :
    Fits (extL L) (extN N pin tip) (fun i => old (port i)) mark (headPin tip) S x y ↔
    y=extendColor z ∧ ∀ i∈S, z.1 (tip i)≠0 := by
  have fixed (c : Col) : z.1 (pin c)=c := by have h := good.1 (pin c); simpa [hpin] using h
  constructor
  · rintro ⟨lists,inp,rules⟩
    obtain ⟨orig,chain,last⟩ := (rules_iff N pin tip S y).mp rules
    have base := only ((fun i => y.1 (old i)),(fun j => y.2 (.inl j)))
      ⟨fun i => lists (old i),orig⟩ inp
    have fst (i : Fin k) : y.1 (old i)=z.1 i := congrArg (fun s => s.1 i) base
    have snd (j : Fin m) : y.2 (.inl j)=z.2 j := congrArg (fun s => s.2 j) base
    have forced (i : Nat) (hi : i<b) (c : Col) :
        y.1 (here ⟨i,hi⟩ c)=c ∧ y.2 (copyNode (⟨i,hi⟩,c))=c+1 := by
      induction i generalizing c with
      | zero =>
        let q : Fin b := ⟨0,hi⟩
        have vv (d : Col) : y.1 (prev pin q d)=d := by simpa [prev,q,fst] using fixed d
        apply fixed_step c _ _ (lists (here q c))
        · have hh : y.1 (prev pin q c)≠y.2 (copyNode (q,c)) := chain (q,c) 0
          rwa [vv] at hh
        · exact vv (c+2) ▸ chain (q,c) 1
        · exact chain (q,c) 2
      | succ i ih =>
        let q : Fin b := ⟨i+1,hi⟩
        have vv (d : Col) : y.1 (prev pin q d)=d := by
          simpa [prev,q] using (ih (by omega) d).1
        apply fixed_step c _ _ (lists (here q c))
        · have hh : y.1 (prev pin q c)≠y.2 (copyNode (q,c)) := chain (q,c) 0
          rwa [vv] at hh
        · exact vv (c+2) ▸ chain (q,c) 1
        · exact chain (q,c) 2
    have final (i : Fin b) : y.2 (mark i)=0 := by
      apply center_zero _ ((forced _ i.isLt 1).1 ▸ (last i).1) ((forced _ i.isLt 2).1 ▸ (last i).2.1)
    refine ⟨Prod.ext ?_ ?_,?_⟩
    · funext v
      rcases v with i|⟨i,c⟩
      · exact fst i
      · exact (forced i.val i.isLt c).1
    · funext v
      rcases v with j|⟨i,c⟩|i
      · exact snd j
      · exact (forced i.val i.isLt c).2
      · exact final i
    · intro i hi
      simpa only [fst,final] using (last i).2.2 hi
  · rintro ⟨rfl,on⟩
    refine ⟨?_,inputs,(rules_iff N pin tip S _).mpr ⟨good.2,?_,?_⟩⟩
    · rintro (v|⟨i,c⟩)
      · exact good.1 v
      · simp [extendColor,extL,NAND.pal]
    · rintro ⟨i,c⟩ d
      have pc := pin_colors c
      fin_cases d <;> simp [extendColor,clone,copyNode,here,prevVal pin z.1 fixed,pc.1,pc.2.1]
    · intro i
      exact ⟨show (1 : Col)≠0 by decide,show (2 : Col)≠0 by decide,on i⟩


private theorem widen {U : Type} [DecidableEq U] (L : U → Finset Col) (one : ∀ c : Col, ∃! i, L i={c})
    (sz : ∀ i, (L i).card=1 ∨ (L i).card=2) (u : U) (single : (L u).card=1)
    (A : Finset Col) (sub : L u⊆A) (many : 2≤A.card) :
    ∃ (z : U → Col) (h : Col), ∀ i, z i ∈ (if i=u then A else L i) ∧ z i≠h := by
  classical
  obtain ⟨h,eq⟩ := Finset.card_eq_one.mp single
  have find (i : U) : ∃ c, c ∈ (if i=u then A else L i) ∧ c≠h := by
    by_contra! no
    have small : (if i=u then A else L i)⊆{h} := by
      intro c hc; exact Finset.mem_singleton.mpr (no c hc)
    have count := Finset.card_le_card small
    by_cases hi : i=u
    · simp [hi] at count; omega
    · simp only [if_neg hi,Finset.card_singleton] at small count
      have card : (L i).card=1 := by rcases sz i with z|z <;> omega
      have he : L i={h} := Finset.eq_of_subset_of_card_le small (by simp [card])
      obtain ⟨o,ho,uniq⟩ := one h
      exact hi ((uniq i he).trans (uniq u eq).symm)
  choose z hz using find
  exact ⟨z,h,hz⟩

private theorem fiber_count {U V : Type} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V] (P : Prop)
    (Q : ((U → Col) × (V → Col)) → Prop) (g : (U → Col) × (V → Col))
    (spec : ∀ a, Q a ↔ a=g ∧ P) [DecidablePred Q] [Decidable P] :
    (Finset.univ.filter Q).card=if P then 1 else 0 := by
  classical
  by_cases active : P
  · rw [if_pos active,Finset.card_eq_one]
    refine ⟨g,?_⟩
    ext y
    simp [spec,active]
  · rw [if_neg active,Finset.card_eq_zero]
    exact Finset.filter_eq_empty_iff.mpr (fun a _ qa => active ((spec a).mp qa).2)

def FinalSpec {n b : Nat} (var : Fin b → Fin 3 → Fin n) (sgn : Fin b → Fin 3 → Bool)
    (K : Nat) :=
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  ∃ (k m : Nat) (L : Fin k → Finset Col) (N : Fin m → Finset (Fin k))
    (port : Fin n → Fin k) (tag : Fin b → Fin m) (tip : Fin b → Fin k),
    k+m≤K*(n+b+1) ∧ Function.Injective port ∧ Function.Injective tag ∧
    (∀ c : Col, ∃! i : Fin k, L i={c}) ∧
    (∀ i, ((L i).card=1 ∨ (L i).card=2) ∧ (Finset.univ.filter (fun j : Fin m => i∈N j)).card≤4) ∧
    (∀ i, L (port i)={0,1}) ∧ (∀ j, (N j).card=3) ∧ (∀ q, tip q∈N (tag q)) ∧
    (∀ u : Fin k, (L u).card=1 → ∀ A : Finset Col, L u⊆A → 2≤A.card →
      ∃ (z : Fin k → Col) (h : Col), ∀ i,z i∈(if i=u then A else L i) ∧ z i≠h) ∧
    ∀ (S : Finset (Fin b)) (x : Fin n → Bool),
      (Finset.univ.filter (fun z => Fits L N port tag tip S x z)).card =
        if ∀ q∈S, ∃ h, x (var q h)=sgn q h then 1 else 0

set_option maxHeartbeats 1600000 in
private theorem transport {U V : Type} [Fintype U] [Fintype V] {n b K : Nat}
    (var : Fin b → Fin 3 → Fin n) (sgn : Fin b → Fin 3 → Bool)
    (L : U → Finset Col) (N : V → Finset U) (port : Fin n → U) (tag : Fin b → V) (tip : Fin b → U)
    (size : Fintype.card U+Fintype.card V≤K*(n+b+1)) (pi : Function.Injective port)
    (ti : Function.Injective tag) (one : ∀ c : Col, ∃! i, L i={c})
    (bounds : ∀ i, ((L i).card=1 ∨ (L i).card=2) ∧ NAND.ixDegree N i≤4)
    (ports : ∀ i, L (port i)={0,1}) (stars : ∀ j, (N j).card=3) (tips : ∀ i, tip i∈N (tag i))
    (fib : ∀ (S : Finset (Fin b)) (x : Fin n → Bool), ∃ g, ∀ y,
      Fits L N port tag tip S x y ↔ y=g ∧ ∀ q∈S, ∃ h, x (var q h)=sgn q h) :
    FinalSpec var sgn K := by
  classical
  let e := Fintype.equivFin U
  let f := Fintype.equivFin V
  let L' (i : Fin (Fintype.card U)) := L (e.symm i)
  let N' (j : Fin (Fintype.card V)) := (N (f.symm j)).map e.toEmbedding
  have mem (j i) : i∈N' j ↔ e.symm i∈N (f.symm j) := Finset.mem_map_equiv
  have one' (c : Col) : ∃! i, L' i={c} := by
    obtain ⟨i,hi,hu⟩ := one c
    refine ⟨e i,by simpa [L'] using hi,?_⟩
    intro j hj
    simpa using congrArg e (hu (e.symm j) hj)
  have deg (i) : NAND.ixDegree N' i=NAND.ixDegree N (e.symm i) := by
    let _ : DecidableEq (Fin (Fintype.card U)) := fun _ _ => Classical.propDecidable _
    unfold NAND.ixDegree
    refine Finset.card_bij (fun j _ => f.symm j) ?_ (fun _ _ _ _ h => f.symm.injective h) ?_
    · intro j hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(mem _ _).mp (Finset.mem_filter.mp hj).2⟩
    · intro j hj
      exact ⟨f j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,(mem _ _).mpr (by simpa using (Finset.mem_filter.mp hj).2)⟩,f.symm_apply_apply j⟩
  refine ⟨_,_,L',N',e ∘ port,f ∘ tag,e ∘ tip,size,e.injective.comp pi,f.injective.comp ti,one',?_,?_,?_,?_,?_,?_⟩
  · intro i
    have h := bounds (e.symm i)
    rw [← deg] at h
    refine ⟨h.1,?_⟩
    convert! h.2 using 1
    unfold NAND.ixDegree
    congr!
  · intro i
    simp only [L',Function.comp_apply,Equiv.symm_apply_apply]
    rw [ports]
    ext c; simp
  · intro j; simpa [N'] using stars (f.symm j)
  · intro i
    apply (mem _ _).mpr
    simpa using tips i
  · intro u hu A ha hc
    have hz := widen L' one' (fun i => (bounds (e.symm i)).1) u hu A ha hc
    convert hz using 1 <;> congr!
  · intro S x
    obtain ⟨g,spec⟩ := fib S x
    let out := (g.1 ∘ e.symm,g.2 ∘ f.symm)
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
    refine fiber_count (∀ q ∈ S, ∃ h, x (var q h) = sgn q h) (Fits L' N' (e ∘ port) (f ∘ tag) (e ∘ tip) S x) out ?_
    intro y
    let src := (y.1 ∘ e,y.2 ∘ f)
    have same : src=g ↔ y=out := by
      constructor
      · intro h
        apply Prod.ext
        · funext i
          simpa [src,out] using congrArg (fun a : (U → Col) × (V → Col) => a.1 (e.symm i)) h
        · funext j
          simpa [src,out] using congrArg (fun a : (U → Col) × (V → Col) => a.2 (f.symm j)) h
      · rintro rfl
        ext <;> simp [out,src]
    rw [← same,← spec]
    constructor
    · rintro ⟨hL,hp,hr⟩
      refine ⟨fun i => by simpa [L',src] using hL (e i),hp,?_⟩
      intro j i hi on
      exact hr (f j) (e i) ((mem _ _).mpr (by simpa using hi))
        (fun q qj qi => on q (f.injective qj) (e.injective qi))
    · rintro ⟨hL,hp,hr⟩
      refine ⟨fun i => by simpa [L',src] using hL (e.symm i),hp,?_⟩
      intro j i hi on
      have h := hr (f.symm j) (e.symm i) ((mem _ _).mp hi) (fun q qj qi => on q
        (by simpa [Function.comp_apply,qj]) (by simpa [Function.comp_apply,qi]))
      simpa [src] using h



open NAND in
private theorem modelNAND {n : Nat} (gs : List (Nat × Nat)) (hv : valid n gs) :
    ∃ (k m : Nat) (L : Fin k → Finset Col) (N : Fin m → Finset (Fin k)) (p : Wires n gs → Fin k),
      k+m≤300*(n+gs.length+1) ∧ ixOK (fun i : Fin n => Fin.castAdd gs.length i) (ev gs) L N p := by
  classical
  let a := args (leftWire hv) (rightWire hv) (outWire n)
  let d := multiplicity a
  let f := bundle a
  let u := Fintype.equivFin (E d)
  have h := count_vertices f u
  have bound : Fintype.card (X d (Fintype.card (E d))) + Fintype.card (Y (Clauses (Wires n gs) (Gates gs)) d (Fintype.card (E d))) ≤ 300 * (n+gs.length+1) := by
    simpa [Wires,Gates] using h
  obtain ⟨L,N,p,ok⟩ := ixFinite (diagram hv f u (bundle_fst a))
  exact ⟨_,_,L,N,p,bound,ok⟩

theorem full {n b : Nat} (var : Fin b → Fin 3 → Fin n) (sgn : Fin b → Fin 3 → Bool) :
    FinalSpec var sgn 4000 := by
  classical
  obtain ⟨gs,out,hv,len,oi,oe⟩ := formula var sgn
  obtain ⟨k,m,L,N,p,bound,inj,single,dg,ports,stars,sol⟩ := modelNAND gs hv
  let pin (c : Col) := Classical.choose (single c).exists
  have hpin (c : Col) : L (pin c)={c} := Classical.choose_spec (single c).exists
  have ip : Function.Injective pin := by
    intro c d he
    have h := congrArg L he
    simpa only [hpin,Finset.singleton_inj] using h
  let tip (i : Fin b) := p (out i)
  let port (i : Fin n) := p (Fin.castAdd gs.length i)
  have tipPal (i : Fin b) : L (tip i)={0,1} := (ports _).1
  have d4 := degrees L N pin ip hpin tip (inj.comp oi) tipPal (fun i => (dg i).2.1)
    (fun i => (dg i).2.2) (fun i => (ports (out i)).2)
  apply transport var sgn (extL L) (extN N pin tip) (fun i => old (port i)) mark (headPin tip)
  · simp only [Left,Right,Col,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
    omega
  · intro i j h
    exact Fin.ext (congrArg (fun t : Fin (n+gs.length) => t.val) (inj (Sum.inl.inj h)))
  · intro i j h
    exact Sum.inr.inj (Sum.inr.inj h)
  · intro c
    obtain ⟨v,hv,huniq⟩ := single c
    refine ⟨old v,hv,?_⟩
    rintro (i|⟨i,d⟩) hh
    · exact congrArg old (huniq i hh)
    · have sc := congrArg Finset.card hh
      change (NAND.pal d).card=({c} : Finset Col).card at sc
      simp [NAND.pal_size] at sc
  · intro v
    refine ⟨?_,d4 v⟩
    rcases v with i|⟨i,c⟩
    · exact (dg i).1
    · exact Or.inr (NAND.pal_size c)
  · intro i; exact (ports _).1
  · exact sizes N pin ip tip stars
  · intro i
    exact (NAND.in_neighbors (gate tip) i _).mpr ⟨2,rfl⟩
  · intro S x
    obtain ⟨z,hg,hi,hu,ho⟩ := sol x
    refine ⟨extendColor z,?_⟩
    intro y
    rw [unique_extension L N pin hpin port tip S x z hg hi hu y]
    have active (i : Fin b) : z.1 (tip i)≠0 ↔ ∃ h,x (var i h)=sgn i h := by
      change z.1 (p (out i))≠0 ↔ _
      rw [←oe x i,ho]
      cases NAND.ev gs x (out i) <;> decide
    simp only [active]


end PEqualNP.Outside.L_lib_2968

open PEqualNP.Outside.L_lib_2968 in
theorem PEqualNP.Outside.L_lib_2968 : letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∃ K : Nat, ∀ (n b : Nat) (var : Fin b → Fin 3 → Fin n) (sign : Fin b → Fin 3 → Bool),
  let C := Fin 3
  ∃ (k m : Nat) (L : Fin k → Finset C) (N : Fin m → Finset (Fin k))
    (port : Fin n → Fin k) (tag : Fin b → Fin m) (tip : Fin b → Fin k),
    k+m ≤ K*(n+b+1) ∧ Function.Injective port ∧ Function.Injective tag ∧
    (∀ c : C, ∃! i : Fin k, L i = {c}) ∧
    (∀ i, ((L i).card = 1 ∨ (L i).card = 2) ∧
      (Finset.univ.filter (fun j : Fin m => i ∈ N j)).card ≤ 4) ∧
    (∀ i, L (port i) = {0,1}) ∧ (∀ j, (N j).card = 3) ∧
    (∀ q, tip q ∈ N (tag q)) ∧
    (∀ u : Fin k, (L u).card = 1 → ∀ A : Finset C, L u ⊆ A → 2 ≤ A.card →
      ∃ (z : Fin k → C) (h : C), ∀ i,
        z i ∈ (if i = u then A else L i) ∧ z i ≠ h) ∧
    ∀ (S : Finset (Fin b)) (x : Fin n → Bool),
      let Z := (Fin k → C) × (Fin m → C)
      let fiber := (Finset.univ : Finset Z).filter (fun z =>
        (∀ i, z.1 i ∈ L i) ∧ (∀ i, z.1 (port i) = if x i then 1 else 0) ∧
        ∀ j, ∀ i ∈ N j, (∀ q, tag q = j → tip q = i → q ∈ S) → z.1 i ≠ z.2 j)
      fiber.card = if ∀ q ∈ S, ∃ h, x (var q h) = sign q h then 1 else 0 := by
  refine ⟨4000,?_⟩
  intro n b var sign
  have h := full var sign
  unfold FinalSpec Fits Rules at h
  dsimp only at h ⊢
  convert! h using 1 <;> congr!
