import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.FinCases
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_83901

namespace XorSliceExtrema

variable {α : Type}

theorem xor_slice (h : Bool → α → Bool) (m : α)
    (maximal : ∀ b x, h b x = true → h b m = true)
    (ordered : ∀ x, h false x = true → (!h true x) = true) :
    (∀ x, h false x = false) ∨ (∀ x, (!h true x) = true) := by
  classical
  by_cases hs : ∃ x, h false x = true
  · obtain ⟨x, hx⟩ := hs
    right
    intro y
    cases hv : h true y
    · rfl
    · have hf := ordered m (maximal false x hx)
      rw [maximal true y hv] at hf
      contradiction
  · left
    intro x
    cases hx : h false x
    · rfl
    · exact False.elim (hs ⟨x, hx⟩)

theorem xnor_slice (h : Bool → α → Bool) (m : α)
    (minimal : ∀ b x, h b x = false → h b m = false)
    (ordered : ∀ x, (!h false x) = true → h true x = true) :
    (∀ x, (!h false x) = false) ∨ (∀ x, h true x = true) := by
  have q := xor_slice (fun b x => !h b x) m
    (by
      intro b x hx
      cases hv : h b x with
      | false => simp [minimal b x hv]
      | true => simp [hv] at hx)
    (by intro x hx; simpa using ordered x hx)
  simpa using q

end XorSliceExtrema

namespace XorSliceExtrema

inductive Signed where
  | const : Bool → Signed
  | lit : Nat → Bool → Signed
  | and : Signed → Signed → Signed
  | or : Signed → Signed → Signed

def eval (x : Nat → Bool) : Signed → Bool
  | .const b => b
  | .lit i p => if p then x i else !x i
  | .and a b => eval x a && eval x b
  | .or a b => eval x a || eval x b

def compatible (k : Nat) (phase : Nat → Bool) : Signed → Prop
  | .const _ => True
  | .lit i p => i = k ∨ phase i = p
  | .and a b | .or a b => compatible k phase a ∧ compatible k phase b

def pin (k : Nat) (b : Bool) (x : Nat → Bool) : Nat → Bool :=
  fun i => if i = k then b else x i

theorem max_of_signs (k : Nat) (phase : Nat → Bool) (A : Signed)
    (ha : compatible k phase A) (b : Bool) (x : Nat → Bool)
    (hx : eval (pin k b x) A = true) : eval (pin k b phase) A = true := by
  induction A with
  | const c => exact hx
  | lit i p =>
    rcases ha with hi | hi
    · subst i
      simpa [eval,pin] using hx
    · by_cases e : i = k
      · subst i; simpa [eval,pin] using hx
      · cases p <;> simp [eval,pin,e,hi]
  | and a c ia ic =>
    simp only [eval,Bool.and_eq_true] at hx ⊢
    exact ⟨ia ha.1 hx.1,ic ha.2 hx.2⟩
  | or a c ia ic =>
    simp only [eval,Bool.or_eq_true] at hx ⊢
    exact hx.elim (fun h => Or.inl (ia ha.1 h)) (fun h => Or.inr (ic ha.2 h))

theorem min_of_signs (k : Nat) (phase : Nat → Bool) (A : Signed)
    (ha : compatible k phase A) (b : Bool) (x : Nat → Bool)
    (hx : eval (pin k b x) A = false) :
    eval (pin k b (fun i => !phase i)) A = false := by
  induction A with
  | const c => exact hx
  | lit i p =>
    rcases ha with hi | hi
    · subst i
      simpa [eval,pin] using hx
    · by_cases e : i = k
      · subst i; simpa [eval,pin] using hx
      · cases p <;> simp [eval,pin,e,hi]
  | and a c ia ic =>
    simp only [eval,Bool.and_eq_false_iff] at hx ⊢
    exact hx.elim (fun h => Or.inl (ia ha.1 h)) (fun h => Or.inr (ic ha.2 h))
  | or a c ia ic =>
    simp only [eval,Bool.or_eq_false_iff] at hx ⊢
    exact ⟨ia ha.1 hx.1,ic ha.2 hx.2⟩

theorem xor_of_signed (k : Nat) (phase : Nat → Bool) (A : Signed)
    (hc : compatible k phase A)
    (ho : ∀ x, eval (pin k false x) A = true → (!eval (pin k true x) A) = true) :
    (∀ x, eval (pin k false x) A = false) ∨ (∀ x, (!eval (pin k true x) A) = true) :=
  xor_slice (fun b x => eval (pin k b x) A) phase (fun b x => max_of_signs k phase A hc b x) ho

theorem xnor_of_signed (k : Nat) (phase : Nat → Bool) (A : Signed)
    (hc : compatible k phase A)
    (ho : ∀ x, (!eval (pin k false x) A) = true → eval (pin k true x) A = true) :
    (∀ x, (!eval (pin k false x) A) = false) ∨ (∀ x, eval (pin k true x) A = true) :=
  xnor_slice (fun b x => eval (pin k b x) A) (fun i => !phase i)
    (fun b x => min_of_signs k phase A hc b x) ho

end XorSliceExtrema

namespace XorSliceExtrema

def leaves : Signed → List Nat
  | .const _ => []
  | .lit i _ => [i]
  | .and a b | .or a b => leaves a ++ leaves b

def freeze (k : Nat) (b : Bool) : Signed → Signed
  | .const c => .const c
  | .lit i p => if i = k then .const (if p then b else !b) else .lit i p
  | .and a c => .and (freeze k b a) (freeze k b c)
  | .or a c => .or (freeze k b a) (freeze k b c)

def neg : Signed → Signed
  | .const b => .const (!b)
  | .lit i p => .lit i (!p)
  | .and a b => .or (neg a) (neg b)
  | .or a b => .and (neg a) (neg b)

theorem eval_freeze (k : Nat) (b : Bool) (x : Nat → Bool) (A : Signed) :
    eval x (freeze k b A) = eval (pin k b x) A := by
  induction A with
  | const c => rfl
  | lit i p => by_cases h : i = k <;> simp [freeze,eval,pin,h]
  | and a c ha hc => simp [freeze,eval,ha,hc]
  | or a c ha hc => simp [freeze,eval,ha,hc]

theorem eval_neg (x : Nat → Bool) (A : Signed) : eval x (neg A) = !eval x A := by
  induction A with
  | const c => rfl
  | lit i p => cases p <;> cases h : x i <;> simp [neg,eval,h]
  | and a b ha hb => simp [neg,eval,ha,hb,Bool.not_and]
  | or a b ha hb => simp [neg,eval,ha,hb,Bool.not_or]

theorem leaves_neg (A : Signed) : leaves (neg A) = leaves A := by
  induction A <;> simp_all [leaves,neg]

theorem leaves_freeze (k : Nat) (b : Bool) (A : Signed) :
    leaves (freeze k b A) = (leaves A).filter (fun i => i != k) := by
  induction A with
  | const c => rfl
  | lit i p => by_cases h : i = k <;> simp [leaves,freeze,h]
  | and a c ha hc | or a c ha hc => simp [leaves,freeze,ha,hc,List.filter_append]

theorem frozen_read_once (k : Nat) (b : Bool) (A : Signed) (h : ((leaves A).filter (· != k)).Nodup) :
    (leaves (freeze k b A)).Nodup ∧ k ∉ leaves (freeze k b A) := by
  rw [leaves_freeze]
  exact ⟨h, by simp⟩

def target (k : Nat) (phase : Bool) (A : Signed) (x : Nat → Bool) : Bool :=
  if x k = phase then eval x A else !eval x A

theorem pin_self (k : Nat) (x : Nat → Bool) : pin k (x k) x = x := by
  funext i
  by_cases h : i = k
  · subst i; simp [pin]
  · simp [pin,h]

theorem xor_read_once (k : Nat) (orient : Nat → Bool) (A : Signed)
    (hc : compatible k orient A) (hn : ((leaves A).filter (· != k)).Nodup)
    (ho : ∀ x, eval (pin k false x) A = true → (!eval (pin k true x) A) = true) :
    ∃ B : Signed, (leaves B).Nodup ∧ ∀ x, eval x B = target k false A x := by
  rcases xor_of_signed k orient A hc ho with h | h
  · obtain ⟨hnd,hnt⟩ := frozen_read_once k true A hn
    refine ⟨.and (.lit k true) (neg (freeze k true A)),?_,?_⟩
    · simpa [leaves,leaves_neg,List.nodup_cons] using And.intro hnt hnd
    · intro x
      cases hx : x k
      · simp [target,eval,hx]
        have hpin : pin k false x = x := by rw [← hx,pin_self]
        simpa [hpin] using h x
      · have hpin : pin k true x = x := by rw [← hx,pin_self]
        simp [target,eval,hx,eval_freeze,eval_neg,hpin]
  · obtain ⟨hnd,hnt⟩ := frozen_read_once k false A hn
    refine ⟨.or (.lit k true) (freeze k false A),?_,?_⟩
    · simpa [leaves,List.nodup_cons] using And.intro hnt hnd
    · intro x
      cases hx : x k
      · simp [target,eval,hx,eval_freeze]
        congr
        exact hx ▸ pin_self k x
      · simp [target,eval,hx]
        have hpin : pin k true x = x := by rw [← hx,pin_self]
        have hc : (!eval x A) = true := by simpa [hpin] using h x
        simpa using hc

theorem compatible_neg (k : Nat) (orient : Nat → Bool) (A : Signed)
    (hc : compatible k orient A) : compatible k (fun i => !orient i) (neg A) := by
  induction A with
  | const b => trivial
  | lit i p =>
    change i = k ∨ (!orient i) = !p
    exact hc.imp_right (congrArg Bool.not)
  | and a c ha hc' | or a c ha hc' => exact ⟨ha hc.1,hc' hc.2⟩

theorem xnor_read_once (k : Nat) (orient : Nat → Bool) (A : Signed)
    (hc : compatible k orient A) (hn : ((leaves A).filter (· != k)).Nodup)
    (ho : ∀ x, (!eval (pin k false x) A) = true → eval (pin k true x) A = true) :
    ∃ B : Signed, (leaves B).Nodup ∧ ∀ x, eval x B = target k true A x := by
  obtain ⟨B,hB,h⟩ := xor_read_once k (fun i => !orient i) (neg A)
    (compatible_neg k orient A hc) (by rwa [leaves_neg])
    (by intro x hx; simpa [eval_neg] using ho x (by simpa [eval_neg] using hx))
  exact ⟨B,hB,fun x => by rw [h]; cases hx : x k <;> simp [target,hx,eval_neg]⟩

end XorSliceExtrema

namespace XorSliceExtrema

theorem compatible_agrees (k : Nat) (s t : Nat → Bool) (A : Signed)
    (hc : compatible k s A)
    (he : ∀ i ∈ leaves A, i ≠ k → s i = t i) : compatible k t A := by
  induction A with
  | const b => trivial
  | lit i b =>
    change i = k ∨ t i = b
    rcases hc with h | h
    · exact Or.inl h
    · by_cases e : i = k
      · exact Or.inl e
      · exact Or.inr ((he i (by simp [leaves]) e).symm.trans h)
  | and a b ia ib | or a b ia ib =>
    refine ⟨ia hc.1 ?_, ib hc.2 ?_⟩
    · intro i hi hneq
      exact he i (List.mem_append_left _ hi) hneq
    · intro i hi hneq
      exact he i (List.mem_append_right _ hi) hneq

theorem orient_of_unique (k : Nat) (A : Signed)
    (hn : ((leaves A).filter (· != k)).Nodup) :
    ∃ s : Nat → Bool, compatible k s A := by
  induction A with
  | const b => exact ⟨fun _ => false, trivial⟩
  | lit i p => exact ⟨fun _ => p, Or.inr rfl⟩
  | and a b ia ib | or a b ia ib =>
    simp only [leaves,List.filter_append] at hn
    obtain ⟨ha,hb,hd⟩ := List.nodup_append.mp hn
    obtain ⟨s,hs⟩ := ia ha
    obtain ⟨t,ht⟩ := ib hb
    let g (i : Nat) := if i ∈ leaves a then s i else t i
    refine ⟨g,compatible_agrees k s g a hs ?_,compatible_agrees k t g b ht ?_⟩
    · intro i hi hneq
      simp [g,hi]
    · intro i hi hneq
      have hnot : i ∉ leaves a := by
        intro hf
        apply hd i (List.mem_filter.mpr ⟨hf,by simp [hneq]⟩) i
          (List.mem_filter.mpr ⟨hi,by simp [hneq]⟩)
        rfl
      simp [g,hnot]

theorem xor_unique_read_once (k : Nat) (A : Signed)
    (hn : ((leaves A).filter (· != k)).Nodup)
    (ho : ∀ x, eval (pin k false x) A = true → (!eval (pin k true x) A) = true) :
    ∃ B : Signed, (leaves B).Nodup ∧ ∀ x, eval x B = target k false A x := by
  obtain ⟨s,hs⟩ := orient_of_unique k A hn
  exact xor_read_once k s A hs hn ho

theorem xnor_unique_read_once (k : Nat) (A : Signed)
    (hn : ((leaves A).filter (· != k)).Nodup)
    (ho : ∀ x, (!eval (pin k false x) A) = true → eval (pin k true x) A = true) :
    ∃ B : Signed, (leaves B).Nodup ∧ ∀ x, eval x B = target k true A x := by
  obtain ⟨s,hs⟩ := orient_of_unique k A hn
  exact xnor_read_once k s A hs hn ho

end XorSliceExtrema

namespace XorSliceExtrema

def Flip (F : Signed) (x y : Nat → Bool) (i : Nat) : Prop :=
  eval (pin i (y i) x) F = false ∧ eval (pin i (x i) y) F = true

theorem eval_pin_absent (F : Signed) (i : Nat) (b : Bool) (x : Nat → Bool)
    (h : i ∉ leaves F) : eval (pin i b x) F = eval x F := by
  induction F with
  | const b => rfl
  | lit j p => have hj : j ≠ i := fun he => h (by simp [leaves,he])
               simp [pin,eval,hj]
  | and a c ha hc | or a c ha hc =>
    have hp : i ∉ leaves a ∧ i ∉ leaves c := by simpa [leaves] using h
    simp [eval,ha hp.1,hc hp.2]

theorem flip_mem (F : Signed) (x y : Nat → Bool) (i : Nat)
    (hx : eval x F = true) (h : Flip F x y i) : i ∈ leaves F := by
  by_cases hm : i ∈ leaves F
  · exact hm
  · have hp := eval_pin_absent F i (y i) x hm
    rw [hx,h.1] at hp
    contradiction

theorem flip_and_swap (a b : Signed) (x y : Nat → Bool) (i : Nat)
    (h : Flip (.and a b) x y i) : Flip (.and b a) x y i := by
  simpa [Flip,eval,Bool.and_comm] using h

theorem flip_or_swap (a b : Signed) (x y : Nat → Bool) (i : Nat)
    (h : Flip (.or a b) x y i) : Flip (.or b a) x y i := by
  simpa [Flip,eval,Bool.or_comm] using h

theorem flip_and_left (a b : Signed) (x y : Nat → Bool) (i : Nat)
    (hx : eval x b = true) (hy : eval y a = false)
    (hd : ∀ j ∈ leaves a, j ∉ leaves b) (h : Flip (.and a b) x y i) :
    Flip a x y i := by
  have hh : eval (pin i (x i) y) a = true := (Bool.and_eq_true_iff.mp h.2).1
  have hi : i ∈ leaves a := by
    by_cases hn : i ∈ leaves a
    · exact hn
    · rw [eval_pin_absent a i _ _ hn,hy] at hh
      contradiction
  have hright := eval_pin_absent b i (y i) x (hd i hi)
  refine ⟨?_,hh⟩
  have hp := h.1
  change (eval (pin i (y i) x) a && eval (pin i (y i) x) b) = false at hp
  simpa [hright,hx] using hp

theorem flip_or_left (a b : Signed) (x y : Nat → Bool) (i : Nat)
    (hx : eval x a = true) (hy : eval y b = false)
    (hd : ∀ j ∈ leaves a, j ∉ leaves b) (h : Flip (.or a b) x y i) :
    Flip a x y i := by
  have hh : eval (pin i (y i) x) a = false := (Bool.or_eq_false_iff.mp h.1).1
  have hi : i ∈ leaves a := by
    by_cases hn : i ∈ leaves a
    · exact hn
    · rw [eval_pin_absent a i _ _ hn,hx] at hh
      contradiction
  have hright := eval_pin_absent b i (x i) y (hd i hi)
  refine ⟨hh,?_⟩
  have hp := h.2
  change (eval (pin i (x i) y) a || eval (pin i (x i) y) b) = true at hp
  simpa [hright,hy] using hp

theorem no_two_flips (F : Signed) (hn : (leaves F).Nodup)
    (x y : Nat → Bool) (i j : Nat) (hij : i ≠ j)
    (hx : eval x F = true) (hy : eval y F = false)
    (hi : Flip F x y i) (hj : Flip F x y j) : False := by
  induction F with
  | const b => rw [show eval x (.const b) = eval y (.const b) from rfl,hy] at hx; contradiction
  | lit k p =>
    have a : i = k := by simpa [leaves] using flip_mem (.lit k p) x y i hx hi
    have b : j = k := by simpa [leaves] using flip_mem (.lit k p) x y j hx hj
    exact hij (a.trans b.symm)
  | and a b ia ib =>
    obtain ⟨ha,hb,hd⟩ := List.nodup_append.mp hn
    have d1 : ∀ k ∈ leaves a, k ∉ leaves b := fun k h h' => hd k h k h' rfl
    have d2 : ∀ k ∈ leaves b, k ∉ leaves a := fun k h h' => d1 k h' h
    have ⟨hxa,hxb⟩ := Bool.and_eq_true_iff.mp hx
    rcases Bool.and_eq_false_iff.mp hy with hya | hyb
    · exact ia ha hxa hya (flip_and_left a b x y i hxb hya d1 hi)
        (flip_and_left a b x y j hxb hya d1 hj)
    · exact ib hb hxb hyb (flip_and_left b a x y i hxa hyb d2 (flip_and_swap a b x y i hi))
        (flip_and_left b a x y j hxa hyb d2 (flip_and_swap a b x y j hj))
  | or a b ia ib =>
    obtain ⟨ha,hb,hd⟩ := List.nodup_append.mp hn
    have d1 : ∀ k ∈ leaves a, k ∉ leaves b := fun k h h' => hd k h k h' rfl
    have d2 : ∀ k ∈ leaves b, k ∉ leaves a := fun k h h' => d1 k h' h
    have ⟨hya,hyb⟩ := Bool.or_eq_false_iff.mp hy
    rcases Bool.or_eq_true_iff.mp hx with hxa | hxb
    · exact ia ha hxa hya (flip_or_left a b x y i hxa hyb d1 hi)
        (flip_or_left a b x y j hxa hyb d1 hj)
    · exact ib hb hxb hyb (flip_or_left b a x y i hxb hya d2 (flip_or_swap a b x y i hi))
        (flip_or_left b a x y j hxb hya d2 (flip_or_swap a b x y j hj))

end XorSliceExtrema

namespace XorSliceExtrema

theorem pin_at (k : Nat) (b : Bool) (x : Nat → Bool) : pin k b x k = b := by simp [pin]

theorem two_pin_exception (k : Nat) (p : Bool) (A : Signed)
    (hn : ((leaves A).filter (· != k)).Nodup)
    (ho : ∀ x, target k p A (pin k false x) = true → target k p A (pin k true x) = true) :
    ∃ B : Signed, (leaves B).Nodup ∧ ∀ x, eval x B = target k p A x := by
  cases p
  · apply xor_unique_read_once k A hn
    intro x hx
    simpa [target,pin_at] using ho x (by simpa [target,pin_at] using hx)
  · apply xnor_unique_read_once k A hn
    intro x hx
    simpa [target,pin_at] using ho x (by simpa [target,pin_at] using hx)

theorem no_two_flips_in_exception (k : Nat) (p : Bool) (A : Signed)
    (hn : ((leaves A).filter (· != k)).Nodup)
    (ho : ∀ x, target k p A (pin k false x) = true → target k p A (pin k true x) = true)
    (x y : Nat → Bool) (i j : Nat) (hij : i ≠ j)
    (hx : target k p A x = true) (hy : target k p A y = false)
    (hi : target k p A (pin i (y i) x) = false ∧ target k p A (pin i (x i) y) = true)
    (hj : target k p A (pin j (y j) x) = false ∧ target k p A (pin j (x j) y) = true) : False := by
  obtain ⟨B,hB,he⟩ := two_pin_exception k p A hn ho
  exact no_two_flips B hB x y i j hij (by rwa [he]) (by rwa [he])
    (by simpa only [Flip,he] using hi) (by simpa only [Flip,he] using hj)

end XorSliceExtrema

namespace Frontier37

def replace (L : List ℕ) (v : ℕ) (R : List ℕ) : List ℕ :=
  L.flatMap fun i => if i = v then R else [i]

theorem absent {L : List ℕ} {v : ℕ} (R : List ℕ) (h : v ∉ L) :
    replace L v R = L := by
  induction L with
  | nil => rfl
  | cons i L ih =>
    have hi : i ≠ v := fun e => h (List.mem_cons.mpr (Or.inl e.symm))
    have hL : v ∉ L := fun e => h (List.mem_cons.mpr (Or.inr e))
    change ((if i = v then R else [i]) ++ replace L v R) = i :: L
    simp [hi,ih hL]

theorem set_of_replace (L : List ℕ) (v : ℕ) (R : List ℕ) (hv : v ∈ L) :
    (replace L v R).toFinset = L.toFinset.erase v ∪ R.toFinset := by
  ext i
  simp only [List.mem_toFinset,replace,List.mem_flatMap,Finset.mem_union,Finset.mem_erase]
  constructor
  · rintro ⟨j,hj,h⟩
    by_cases e : j = v
    · exact Or.inr (by simpa [e] using h)
    · have he : i = j := by simpa [e] using h
      subst i
      exact Or.inl ⟨e,hj⟩
  · rintro (⟨hne,hm⟩ | hm)
    · exact ⟨i,hm,by simp [hne]⟩
    · exact ⟨v,hv,by simpa using hm⟩

theorem grow_le (L : List ℕ) (v : ℕ) (R : List ℕ) (w : ℕ) (h : R.length ≤ w+1) :
    (replace L v R).toFinset.card ≤ L.toFinset.card+w := by
  by_cases hv : v ∈ L
  · rw [set_of_replace L v R hv]
    have ha := Finset.card_union_le (L.toFinset.erase v) R.toFinset
    rw [Finset.card_erase_of_mem (List.mem_toFinset.mpr hv)] at ha
    have hc := List.toFinset_card_le R
    have hp : 0 < L.toFinset.card := Finset.card_pos.mpr ⟨v,List.mem_toFinset.mpr hv⟩
    omega
  · rw [absent R hv]
    omega

theorem length_grow_le (L : List ℕ) (v : ℕ) (R : List ℕ) (w : ℕ)
    (hn : L.Nodup) (h : R.length ≤ w+1) :
    (replace L v R).length ≤ L.length+w := by
  induction L with
  | nil => simp [replace]
  | cons i L ih =>
    obtain ⟨hi,hl⟩ := List.nodup_cons.mp hn
    change ((if i = v then R else [i]) ++ replace L v R).length ≤ (i::L).length+w
    by_cases e : i = v
    · subst i
      rw [absent R hi]
      simp [List.length_append]
      omega
    · have hh := ih hl
      simp [e,List.length_append]
      omega

theorem tight_nodup (L : List ℕ) (v : ℕ) (R : List ℕ) (w : ℕ)
    (hn : L.Nodup) (h : R.length ≤ w+1)
    (ht : (replace L v R).toFinset.card = L.toFinset.card+w) :
    (replace L v R).Nodup := by
  have hl := length_grow_le L v R w hn h
  have hc := List.toFinset_card_le (replace L v R)
  rw [ht,List.toFinset_card_of_nodup hn] at hc
  have he : (replace L v R).toFinset.card = (replace L v R).length := by
    rw [ht,List.toFinset_card_of_nodup hn]
    omega
  exact Multiset.toFinset_card_eq_card_iff_nodup.mp he

end Frontier37

namespace ActualSignedTrace

open XorSliceExtrema PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def sub (F : Signed) (k : ℕ) (R : Signed) : Signed :=
  match F with
  | .const b => .const b
  | .lit i p => if i = k then (if p then R else neg R) else .lit i p
  | .and a b => .and (sub a k R) (sub b k R)
  | .or a b => .or (sub a k R) (sub b k R)

theorem sub_eval (F : Signed) (k : ℕ) (R : Signed) (x : ℕ → Bool) :
    eval x (sub F k R) = eval (pin k (eval x R) x) F := by
  induction F with
  | const b => rfl
  | lit i p => by_cases h : i = k <;> cases p <;> simp [sub,eval,eval_neg,pin,h]
  | and a b ha hb | or a b ha hb => simp [sub,eval,ha,hb]

theorem sub_leaves (F : Signed) (k : ℕ) (R : Signed) :
    leaves (sub F k R) = Frontier37.replace (leaves F) k (leaves R) := by
  induction F with
  | const b => rfl
  | lit i p => by_cases h : i = k <;> cases p <;> simp [sub,leaves,leaves_neg,Frontier37.replace,h]
  | and a b ha hb | or a b ha hb =>
    simp only [sub,leaves,ha,hb,Frontier37.replace,List.flatMap_append]

def wire (m i : ℕ) : Signed := if i < m then .lit i true else .const false

def foldAnd (m : ℕ) (L : List ℕ) : Signed :=
  L.foldr (fun i F => .and (wire m i) F) (.const true)

def foldOr (m : ℕ) (L : List ℕ) : Signed :=
  L.foldr (fun i F => .or (wire m i) F) (.const false)

def gate (m : ℕ) (g : Gate) : Signed :=
  match g.op with
  | .and => foldAnd m g.inputs
  | .or => foldOr m g.inputs
  | .not => match g.inputs with
    | [] => .const true
    | i :: _ => neg (wire m i)
  | _ => .const false

def weight (g : Gate) : ℕ :=
  match g.op with
  | .not => 0
  | _ => 1

def weightSum (G : List Gate) : ℕ := (G.map weight).sum

def GateOk (g : Gate) : Prop :=
  (g.op = .and ∨ g.op = .or ∨ g.op = .not) ∧ g.inputs.length ≤ 2

theorem wire_eval (w : List Bool) (i : ℕ) :
    eval (fun j => w.getD j false) (wire w.length i) = w.getD i false := by
  by_cases h : i < w.length
  · simp [wire,h,eval]
  · rw [wire,if_neg h,List.getD_eq_default _ _ (by omega)]
    rfl

theorem foldAnd_eval (w : List Bool) (L : List ℕ) :
    eval (fun j => w.getD j false) (foldAnd w.length L) =
      (L.map fun i => w.getD i false).all id := by
  induction L with
  | nil => rfl
  | cons i L ih =>
    change (eval (fun j => w.getD j false) (wire w.length i) &&
      eval (fun j => w.getD j false) (foldAnd w.length L)) =
        (w.getD i false && (L.map fun i => w.getD i false).all id)
    rw [wire_eval,ih]

theorem foldOr_eval (w : List Bool) (L : List ℕ) :
    eval (fun j => w.getD j false) (foldOr w.length L) =
      (L.map fun i => w.getD i false).any id := by
  induction L with
  | nil => rfl
  | cons i L ih =>
    change (eval (fun j => w.getD j false) (wire w.length i) ||
      eval (fun j => w.getD j false) (foldOr w.length L)) =
        (w.getD i false || (L.map fun i => w.getD i false).any id)
    rw [wire_eval,ih]

theorem gate_eval (g : Gate) (w : List Bool) (h : GateOk g) :
    eval (fun j => w.getD j false) (gate w.length g) =
      g.op.eval (g.inputs.map fun i => w.getD i false) := by
  rcases h.1 with e | e | e
  · simpa [gate,e,GateOp.eval] using foldAnd_eval w g.inputs
  · simpa [gate,e,GateOp.eval] using foldOr_eval w g.inputs
  · cases hL : g.inputs with
    | nil => simp [gate,e,hL,GateOp.eval,eval]
    | cons i L => simp only [gate,e,hL,GateOp.eval,eval_neg,wire_eval,List.map_cons,List.headD_cons]

theorem wire_leaves (m i : ℕ) :
    (leaves (wire m i)).length ≤ 1 ∧ ∀ j ∈ leaves (wire m i), j < m := by
  by_cases h : i < m <;> simp [wire,leaves,h]

theorem fold_leaves (m : ℕ) (L : List ℕ) :
    ((leaves (foldAnd m L)).length ≤ L.length ∧
      ∀ j ∈ leaves (foldAnd m L), j < m) ∧
    ((leaves (foldOr m L)).length ≤ L.length ∧
      ∀ j ∈ leaves (foldOr m L), j < m) := by
  induction L with
  | nil => simp [foldAnd,foldOr,leaves]
  | cons i L ih =>
    have hw := wire_leaves m i
    have hh (R : Signed) (h : (leaves R).length ≤ L.length)
        (hr : ∀ j ∈ leaves R, j < m) :
        (leaves (wire m i) ++ leaves R).length ≤ (i::L).length ∧
          ∀ j ∈ leaves (wire m i) ++ leaves R, j < m := by
      refine ⟨?_,fun j hj => (List.mem_append.mp hj).elim (hw.2 j) (hr j)⟩
      rw [List.length_append,List.length_cons]
      omega
    exact ⟨hh (foldAnd m L) ih.1.1 ih.1.2,hh (foldOr m L) ih.2.1 ih.2.2⟩

theorem gate_leaves (m : ℕ) (g : Gate) (h : GateOk g) :
    (leaves (gate m g)).length ≤ weight g+1 ∧ ∀ j ∈ leaves (gate m g), j < m := by
  rcases h.1 with e | e | e
  · have he := (fold_leaves m g.inputs).1
    simp only [gate,weight,e]
    exact ⟨he.1.trans h.2,he.2⟩
  · have he := (fold_leaves m g.inputs).2
    simp only [gate,weight,e]
    exact ⟨he.1.trans h.2,he.2⟩
  · cases hi : g.inputs with
    | nil => simp [gate,weight,e,hi,leaves]
    | cons i L => simpa [gate,weight,e,hi,leaves_neg] using wire_leaves m i

end ActualSignedTrace

namespace ActualSignedTrace
open XorSliceExtrema PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def wires (G : List Gate) (w : List Bool) : List Bool :=
  (Circuit.mk G 0).wires w

theorem wires_snoc (G : List Gate) (g : Gate) (w : List Bool) :
    wires (G ++ [g]) w = wires G w ++ [g.op.eval (g.inputs.map fun i => (wires G w).getD i false)] := by
  simp [wires,Circuit.wires,List.foldl_append]

theorem length_wires (G : List Gate) (w : List Bool) : (wires G w).length = w.length+G.length := by
  induction G using List.reverseRecOn with
  | nil => simp [wires,Circuit.wires]
  | append_singleton G g ih => simp [wires_snoc,ih,Nat.add_assoc]

def v (w : List Bool) (i : ℕ) : Bool := w.getD i false

theorem agrees (F : Signed) (x y : ℕ → Bool)
    (h : ∀ i ∈ leaves F, x i = y i) : eval x F = eval y F := by
  induction F with
  | const b => rfl
  | lit i p => simp [eval,h i (by simp [leaves])]
  | and a b ha hb | or a b ha hb =>
    simp [eval,ha (fun i hi => h i (List.mem_append_left _ hi)),
      hb (fun i hi => h i (List.mem_append_right _ hi))]

theorem bound_sub (F : Signed) (m : ℕ) (R : Signed)
    (hf : ∀ j ∈ leaves F, j < m+1) (hr : ∀ j ∈ leaves R, j < m) :
    ∀ j ∈ leaves (sub F m R), j < m := by
  intro j hj
  rw [sub_leaves] at hj
  obtain ⟨i,hi,hmem⟩ := List.mem_flatMap.mp hj
  by_cases he : i = m
  · apply hr j
    simpa [he] using hmem
  · have hji : j = i := by simpa [he] using hmem
    have h := hf i hi
    omega

theorem eval_snoc (g : Gate) (w : List Bool) (F : Signed)
    (hg : GateOk g) (hf : ∀ i ∈ leaves F, i ≤ w.length) :
    eval (v w) (sub F w.length (gate w.length g)) =
      eval (v (w ++ [g.op.eval (g.inputs.map (v w))])) F := by
  rw [sub_eval]
  apply agrees
  intro i hi
  by_cases e : i = w.length
  · subst i
    rw [pin_at]
    change eval (fun j => w.getD j false) (gate w.length g) =
      (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]).getD w.length false
    rw [gate_eval g w hg]
    simp
  · have hn := hf i hi
    rw [show pin w.length (eval (v w) (gate w.length g)) (v w) i = v w i from by simp [pin,e]]
    exact (List.getD_append _ _ _ _ (by omega)).symm

theorem trace (G : List Gate) (hg : ∀ g ∈ G, GateOk g)
    (n : ℕ) (F : Signed) (hf : ∀ i ∈ leaves F, i < n+G.length) :
    ∃ T : Signed,
      (∀ i ∈ leaves T, i < n) ∧
      (∀ w : List Bool, w.length = n → eval (v w) T = eval (v (wires G w)) F) ∧
      (leaves T).toFinset.card ≤ (leaves F).toFinset.card + weightSum G ∧
      ((leaves F).Nodup → (leaves T).toFinset.card = (leaves F).toFinset.card + weightSum G →
        (leaves T).Nodup) := by
  induction G using List.reverseRecOn generalizing F with
  | nil =>
    exact ⟨F,by simpa using hf,fun _ _ => rfl,by simp [weightSum],fun h _ => h⟩
  | append_singleton G g ih =>
    let m := n+G.length
    let R := gate m g
    let W := sub F m R
    have hG : ∀ q ∈ G, GateOk q := fun q hq => hg q (List.mem_append_left _ hq)
    have hgood := hg g (List.mem_append_right _ (by simp))
    obtain ⟨hslots,hvars⟩ := gate_leaves m g hgood
    have hw : ∀ i ∈ leaves W, i < n+G.length := by
      apply bound_sub F m R _ hvars
      intro i hi
      have hh := hf i hi
      simpa [m,Nat.add_assoc] using hh
    obtain ⟨T,hT,hv,hc,hn⟩ := ih hG W hw
    have hfront : (leaves W).toFinset.card ≤ (leaves F).toFinset.card + weight g := by
      dsimp [W]
      rw [sub_leaves]
      exact Frontier37.grow_le _ _ _ _ hslots
    have hsum : weightSum (G++[g]) = weightSum G + weight g := by simp [weightSum]
    refine ⟨T,hT,?_,?_,?_⟩
    · intro w hl
      rw [hv w hl,wires_snoc]
      have hlen : (wires G w).length = m := by rw [length_wires,hl]
      have H := eval_snoc g (wires G w) F hgood (fun i hi => by
        rw [hlen]
        have hh := hf i hi
        simp [m,Nat.add_assoc] at hh ⊢
        omega)
      rw [hlen] at H
      exact H
    · rw [hsum]
      omega
    · intro hinit ht
      rw [hsum] at ht
      have hft : (leaves W).toFinset.card = (leaves F).toFinset.card + weight g := by omega
      apply hn _ (by omega)
      dsimp [W] at hft ⊢
      rw [sub_leaves] at hft ⊢
      exact Frontier37.tight_nodup _ _ _ _ hinit hslots hft

end ActualSignedTrace

namespace ActualSignedTrace
open XorSliceExtrema PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

theorem v_fin {n : ℕ} (x : Fin n → Bool) (i : Fin n) :
    v (List.ofFn x) i.val = x i := by
  unfold v
  rw [List.getD_eq_getElem _ _ (by simp [i.isLt])]
  simp

theorem v_update {n : ℕ} (x : Fin n → Bool) (i : Fin n) (b : Bool) :
    v (List.ofFn (Function.update x i b)) = pin i.val b (v (List.ofFn x)) := by
  funext j
  by_cases e : j = i.val
  · subst j
    rw [v_fin,pin_at,Function.update_self]
  · rw [show pin i.val b (v (List.ofFn x)) j = v (List.ofFn x) j from by simp [pin,e]]
    by_cases hj : j < n
    · let k : Fin n := ⟨j,hj⟩
      have hk : k ≠ i := fun h => e (congrArg Fin.val h)
      change v (List.ofFn (Function.update x i b)) k.val = v (List.ofFn x) k.val
      rw [v_fin,v_fin,Function.update_of_ne hk]
    · unfold v
      rw [List.getD_eq_default _ _ (by simpa using hj),List.getD_eq_default _ _ (by simpa using hj)]

theorem binary_lower_of_pair {n : ℕ} (C : Circuit) (hC : FanInTwo C)
    (f : (Fin n → Bool) → Bool) (he : ∀ x, C.eval (List.ofFn x) = f x)
    (dep : ∀ i : Fin n, ∃ x, f (Function.update x i (!x i)) ≠ f x)
    (i j : Fin n) (hij : i ≠ j) (x y : Fin n → Bool)
    (hx : f x = true) (hy : f y = false)
    (hxi : f (Function.update x i (y i)) = false) (hyi : f (Function.update y i (x i)) = true)
    (hxj : f (Function.update x j (y j)) = false) (hyj : f (Function.update y j (x j)) = true) :
    n ≤ weightSum C.gates := by
  by_contra hc
  let m := n+C.gates.length
  let F := wire m C.output
  have hF : (leaves F).Nodup := by
    by_cases h : C.output < m <;> simp [F,wire,h,leaves]
  have hflen : (leaves F).toFinset.card ≤ 1 :=
    (List.toFinset_card_le _).trans (wire_leaves m C.output).1
  obtain ⟨T,ht,hv,hcap,hnd⟩ := trace C.gates (fun g hg => by simpa [GateOk] using hC g hg)
    n F (wire_leaves m C.output).2
  have H (z : Fin n → Bool) : eval (v (List.ofFn z)) T = f z := by
    rw [hv _ (by simp),← he]
    have hlen : (wires C.gates (List.ofFn z)).length = m := by simp [length_wires,m]
    dsimp [F]
    have hh := wire_eval (wires C.gates (List.ofFn z)) C.output
    rw [hlen] at hh
    exact hh
  have hraw (k : ℕ) (hk : k < n) : k ∈ leaves T := by
    by_contra hn
    let a : Fin n := ⟨k,hk⟩
    obtain ⟨z,hz⟩ := dep a
    apply hz
    rw [← H,← H,v_update]
    exact eval_pin_absent T k _ _ hn
  have hset : Finset.range n ⊆ (leaves T).toFinset := by
    intro k hk
    exact List.mem_toFinset.mpr (hraw k (Finset.mem_range.mp hk))
  have hl := Finset.card_le_card hset
  rw [Finset.card_range] at hl
  have hN : (leaves T).Nodup := hnd hF (by omega)
  have hne : i.val ≠ j.val := fun e => hij (Fin.val_injective e)
  have H1 (a b : Fin n → Bool) (k : Fin n) :
    eval (pin k.val ((v (List.ofFn b)) k.val) (v (List.ofFn a))) T =
      f (Function.update a k (b k)) := by
    rw [v_fin,← v_update,H]
  exact no_two_flips T hN (v (List.ofFn x)) (v (List.ofFn y)) i.val j.val hne
    ((H x).trans hx) ((H y).trans hy)
    ⟨(H1 x y i).trans hxi,(H1 y x i).trans hyi⟩
    ⟨(H1 x y j).trans hxj,(H1 y x j).trans hyj⟩

end ActualSignedTrace

namespace OneSlack37

open Frontier37

theorem one_duplicate (L : List ℕ)
    (hL : L.length ≤ L.toFinset.card + 1) (hn : ¬L.Nodup) :
    ∃ i, L.count i = 2 ∧ (L.erase i).Nodup := by
  classical
  obtain ⟨i,hi⟩ : ∃ i, 1 < L.count i := by
    by_contra hn'
    apply hn
    apply List.nodup_iff_count_le_one.mpr
    intro i
    exact Nat.le_of_not_gt (fun h => hn' ⟨i,h⟩)
  have him : i ∈ L := List.count_pos_iff.mp (by omega)
  have hE : (L.erase i).toFinset = L.toFinset := by
    ext j
    simp only [List.mem_toFinset]
    by_cases he : j = i
    · subst j
      have h : i ∈ L.erase i := List.count_pos_iff.mp (by rw [List.count_erase]; simp; omega)
      simp [h,him]
    · exact List.mem_erase_of_ne he
  have hcard : (L.erase i).toFinset.card = (L.erase i).length := by
    have h1 := List.toFinset_card_le (L.erase i)
    rw [hE,List.length_erase_of_mem him] at h1 ⊢
    omega
  have hNd : (L.erase i).Nodup := Multiset.toFinset_card_eq_card_iff_nodup.mp hcard
  have hh := List.nodup_iff_count_le_one.mp hNd i
  rw [List.count_erase] at hh
  simp at hh
  exact ⟨i,by omega,hNd⟩

inductive Trace : List ℕ → List ℕ → ℕ → Prop
  | nil (L) : Trace L L 0
  | step (L : List ℕ) (v : ℕ) (R : List ℕ) (w : ℕ) {T c} :
      R.length ≤ w+1 → Trace (replace L v R) T c → Trace L T (w+c)

theorem trace_card {L T : List ℕ} {c : ℕ} (h : Trace L T c) :
    T.toFinset.card ≤ L.toFinset.card + c := by
  induction h with
  | nil => simp
  | step L v R w h _ ih =>
    have hf := grow_le L v R w h
    omega

theorem first_collision {L T : List ℕ} {c : ℕ} (h : Trace L T c)
    (hN : L.Nodup) (hbad : ¬T.Nodup) (hbudget : L.toFinset.card+c ≤ T.toFinset.card+1) :
    ∃ (A : List ℕ) (v : ℕ) (R : List ℕ) (w j t : ℕ),
      A.Nodup ∧ (replace A v R).count j = 2 ∧ ((replace A v R).erase j).Nodup ∧
      (replace A v R).toFinset.card+1 = A.toFinset.card+w ∧
      Trace (replace A v R) T t ∧ T.toFinset.card = (replace A v R).toFinset.card+t := by
  induction h with
  | nil => exact (hbad hN).elim
  | step L v R w slots tail ih =>
    have hb := grow_le L v R w slots
    by_cases hnd : (replace L v R).Nodup
    · exact ih hnd hbad (by omega)
    · have hstrict : (replace L v R).toFinset.card < L.toFinset.card+w := by
        by_contra he
        exact hnd (tight_nodup L v R w hN slots (by omega))
      have ht := trace_card tail
      have hcount : (replace L v R).toFinset.card+1 = L.toFinset.card+w := by omega
      have hlen := length_grow_le L v R w hN slots
      rw [← List.toFinset_card_of_nodup hN] at hlen
      obtain ⟨j,hj,hj'⟩ := one_duplicate (replace L v R) (by omega) hnd
      exact ⟨L,v,R,w,j,_,hN,hj,hj',hcount,tail,by omega⟩

end OneSlack37

namespace ActualOneSlack

open XorSliceExtrema ActualSignedTrace OneSlack37
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

theorem detailed (G : List Gate) (hg : ∀ g ∈ G, GateOk g)
    (n : ℕ) (F : Signed) (hf : ∀ i ∈ leaves F, i < n+G.length) :
    ∃ T : Signed,
      (∀ i ∈ leaves T, i < n) ∧
      (∀ w : List Bool, w.length = n → eval (v w) T = eval (v (wires G w)) F) ∧
      OneSlack37.Trace (leaves F) (leaves T) (weightSum G) := by
  induction G using List.reverseRecOn generalizing F with
  | nil =>
    exact ⟨F,by simpa using hf,fun _ _ => rfl,.nil _⟩
  | append_singleton G g ih =>
    let m := n+G.length
    let R := gate m g
    let W := sub F m R
    have hG : ∀ q ∈ G, GateOk q := fun q hq => hg q (List.mem_append_left _ hq)
    have hgood := hg g (List.mem_append_right _ (by simp))
    obtain ⟨hslots,hvars⟩ := gate_leaves m g hgood
    have hw : ∀ i ∈ leaves W, i < n+G.length := by
      apply bound_sub F m R _ hvars
      intro i hi
      have hh := hf i hi
      simpa [m,Nat.add_assoc] using hh
    obtain ⟨T,hT,hv,ht⟩ := ih hG W hw
    refine ⟨T,hT,?_,?_⟩
    · intro w hl
      rw [hv w hl,wires_snoc]
      have hlen : (wires G w).length = m := by rw [length_wires,hl]
      have H := eval_snoc g (wires G w) F hgood (fun i hi => by
        rw [hlen]
        have hh := hf i hi
        simp [m] at hh ⊢
        omega)
      rw [hlen] at H
      exact H
    · dsimp [W] at ht
      rw [sub_leaves] at ht
      have hh : weightSum (G++[g]) = weight g + weightSum G := by simp [weightSum,Nat.add_comm]
      rw [hh]
      exact .step (leaves F) m (leaves R) (weight g) hslots ht

theorem trace_circuit (n : ℕ) (C : Circuit) (hc : FanInTwo C) :
    ∃ T : Signed,
      (∀ i ∈ leaves T, i < n) ∧
      (∀ x : Fin n → Bool, eval (v (List.ofFn x)) T = C.eval (List.ofFn x)) ∧
      OneSlack37.Trace (leaves (wire (n+C.gates.length) C.output)) (leaves T) (weightSum C.gates) := by
  let m := n+C.gates.length
  let F := wire m C.output
  obtain ⟨T,hT,hv,htr⟩ := detailed C.gates (fun g hg => by simpa [GateOk] using hc g hg)
    n F (wire_leaves m C.output).2
  refine ⟨T,hT,?_,htr⟩
  intro x
  rw [hv _ (by simp)]
  have hlen : (wires C.gates (List.ofFn x)).length = m := by simp [length_wires,m]
  have h := wire_eval (wires C.gates (List.ofFn x)) C.output
  rw [hlen] at h
  exact h

theorem actual_first_collision {n : ℕ} (C : Circuit) (hc : FanInTwo C)
    (budget : weightSum C.gates ≤ n) (f : (Fin n → Bool) → Bool)
    (he : ∀ x, C.eval (List.ofFn x) = f x)
    (dep : ∀ i : Fin n, ∃ x, f (Function.update x i (!x i)) ≠ f x)
    (i j : Fin n) (hij : i ≠ j) (x y : Fin n → Bool)
    (hx : f x = true) (hy : f y = false)
    (hxi : f (Function.update x i (y i)) = false) (hyi : f (Function.update y i (x i)) = true)
    (hxj : f (Function.update x j (y j)) = false) (hyj : f (Function.update y j (x j)) = true) :
    ∃ (T : Signed) (A : List ℕ) (k : ℕ) (R : List ℕ) (w j t : ℕ),
      (∀ z : Fin n → Bool, eval (v (List.ofFn z)) T = f z) ∧
      A.Nodup ∧ (Frontier37.replace A k R).count j = 2 ∧ ((Frontier37.replace A k R).erase j).Nodup ∧
      (Frontier37.replace A k R).toFinset.card+1 = A.toFinset.card+w ∧
      OneSlack37.Trace (Frontier37.replace A k R) (leaves T) t ∧
      (leaves T).toFinset.card = (Frontier37.replace A k R).toFinset.card+t := by
  obtain ⟨T,_,hT,htrace⟩ := trace_circuit n C hc
  have H (z : Fin n → Bool) : eval (v (List.ofFn z)) T = f z := (hT z).trans (he z)
  have hnot : ¬(leaves T).Nodup := by
    intro hn
    have hne : i.val ≠ j.val := fun e => hij (Fin.val_injective e)
    have H1 (a b : Fin n → Bool) (k : Fin n) :
      eval (pin k.val ((v (List.ofFn b)) k.val) (v (List.ofFn a))) T =
        f (Function.update a k (b k)) := by rw [v_fin,← v_update,H]
    exact no_two_flips T hn (v (List.ofFn x)) (v (List.ofFn y)) i.val j.val hne
      ((H x).trans hx) ((H y).trans hy)
      ⟨(H1 x y i).trans hxi,(H1 y x i).trans hyi⟩
      ⟨(H1 x y j).trans hxj,(H1 y x j).trans hyj⟩
  have hraw (k : ℕ) (hk : k < n) : k ∈ leaves T := by
    by_contra hn
    let a : Fin n := ⟨k,hk⟩
    obtain ⟨z,hz⟩ := dep a
    apply hz
    rw [← H,← H,v_update]
    exact eval_pin_absent T k _ _ hn
  have hl : n ≤ (leaves T).toFinset.card := by
    rw [← Finset.card_range n]
    exact Finset.card_le_card (fun k hk => List.mem_toFinset.mpr (hraw k (Finset.mem_range.mp hk)))
  let I := wire (n+C.gates.length) C.output
  have hI : (leaves I).Nodup := by
    by_cases h : C.output < n+C.gates.length <;> simp [I,wire,leaves,h]
  have hlen : (leaves I).toFinset.card ≤ 1 :=
    (List.toFinset_card_le _).trans (wire_leaves _ _).1
  change OneSlack37.Trace (leaves I) (leaves T) (weightSum C.gates) at htrace
  obtain ⟨A,k,R,w,j,t,ha,hj,he',hne,htr,hh⟩ :=
    first_collision htrace hI hnot (by omega)
  exact ⟨T,A,k,R,w,j,t,H,ha,hj,he',hne,htr,hh⟩

end ActualOneSlack

namespace GhostFactor

open XorSliceExtrema ActualSignedTrace Frontier37

def front (F : Signed) (mark : ℕ) (A : Signed) : List ℕ :=
  (leaves F).filter (· != mark) ++ leaves A

theorem append_replace (L K : List ℕ) (k : ℕ) (R : List ℕ) :
    replace (L ++ K) k R = replace L k R ++ replace K k R :=
  List.flatMap_append

theorem filter_replace (L : List ℕ) (mark k : ℕ) (hk : k ≠ mark)
    (R : List ℕ) (hR : mark ∉ R) :
    (replace L k R).filter (· != mark) = replace (L.filter (· != mark)) k R := by
  have hR' : R.filter (· != mark) = R := by
    apply List.filter_eq_self.mpr
    intro i hi
    have h : i ≠ mark := fun e => hR (e ▸ hi)
    simpa using h
  induction L with
  | nil => rfl
  | cons i L ih =>
    have hc : replace (i::L) k R = (if i = k then R else [i]) ++ replace L k R := rfl
    rw [hc,List.filter_append,ih]
    by_cases he : i = mark
    · subst i
      have hn : mark ≠ k := Ne.symm hk
      simp [hn,replace]
    · by_cases h : i = k
      · subst i; simp [hk,hR',replace]
      · simp [h,he,replace]

theorem front_step (F A R : Signed) (mark k : ℕ) (hk : k ≠ mark)
    (hR : mark ∉ leaves R) :
    front (sub F k R) mark (sub A k R) =
      replace (front F mark A) k (leaves R) := by
  simp only [front,sub_leaves,filter_replace _ _ _ hk _ hR,append_replace]

theorem front_support (F A : Signed) (mark : ℕ) (hm : mark ∈ leaves F) :
    (leaves (sub F mark A)).toFinset = (front F mark A).toFinset := by
  rw [sub_leaves,Frontier37.set_of_replace _ _ _ hm]
  ext i
  simp [front,Finset.mem_erase,and_comm]

theorem marker_stays (F R : Signed) (mark k : ℕ) (hk : k ≠ mark)
    (hm : mark ∈ leaves F) : mark ∈ leaves (sub F k R) := by
  rw [sub_leaves]
  apply List.mem_flatMap.mpr
  exact ⟨mark,hm,by simp [Ne.symm hk]⟩

theorem pin_commute (mark k : ℕ) (hk : k ≠ mark) (a b : Bool) (x : ℕ → Bool) :
    pin mark a (pin k b x) = pin k b (pin mark a x) := by
  funext i
  by_cases e1 : i = mark
  · subst i; simp [pin,Ne.symm hk]
  · by_cases e2 : i = k
    · subst i; simp [pin,hk]
    · simp [pin,e1,e2]

theorem commute (F A R : Signed) (mark k : ℕ) (hk : k ≠ mark)
    (hR : mark ∉ leaves R) (x : ℕ → Bool) :
    eval x (sub (sub F mark A) k R) = eval x (sub (sub F k R) mark (sub A k R)) := by
  simp only [sub_eval]
  rw [eval_pin_absent R mark _ _ hR,pin_commute mark k hk]

end GhostFactor

namespace GhostFactor
open XorSliceExtrema ActualSignedTrace Frontier37

theorem neg_neg (F : Signed) : neg (neg F) = F := by
  induction F <;> simp_all [neg]

theorem sub_neg (F R : Signed) (k : ℕ) :
    sub (neg F) k R = neg (sub F k R) := by
  induction F with
  | const b => rfl
  | lit i p => by_cases he : i = k <;> cases p <;> simp [sub,neg,he,neg_neg]
  | and a b ha hb | or a b ha hb => simp [sub,neg,ha,hb]

theorem sub_absent (F R : Signed) (k : ℕ) (h : k ∉ leaves F) :
    sub F k R = F := by
  induction F with
  | const b => rfl
  | lit i p =>
    have hi : i ≠ k := fun e => h (by simp [leaves,e])
    simp [sub,hi]
  | and a b ia ib | or a b ia ib =>
    have hp : k ∉ leaves a ∧ k ∉ leaves b := by simpa [leaves] using h
    simp [sub,ia hp.1,ib hp.2]

theorem sub_commute (F A R : Signed) (m k : ℕ) (hk : k ≠ m) (hR : m ∉ leaves R) :
    sub (sub F m A) k R = sub (sub F k R) m (sub A k R) := by
  induction F with
  | const b => rfl
  | lit i p =>
    by_cases hm : i = m
    · subst i
      cases p <;> simp [sub,Ne.symm hk,sub_neg]
    · by_cases hi : i = k
      · subst i
        cases p <;> simp [sub,hk,sub_neg,sub_absent R _ m hR]
      · simp [sub,hm,hi]
  | and a b ha hb | or a b ha hb => simp [sub,ha,hb]

theorem recover_renamed (U : Signed) (m j : ℕ) (h : m ∉ leaves U) :
    sub (sub U j (.lit m true)) m (.lit j true) = U := by
  induction U with
  | const b => rfl
  | lit i p =>
    by_cases e : i = j
    · subst i; cases p <;> simp [sub,neg]
    · have hm : i ≠ m := fun e => h (by simp [leaves,e])
      simp [sub,e,hm]
  | and a b ia ib | or a b ia ib =>
    have hp : m ∉ leaves a ∧ m ∉ leaves b := by simpa [leaves] using h
    simp [sub,ia hp.1,ib hp.2]

theorem filter_rename (L : List ℕ) (j m : ℕ) (hm : m ∉ L) :
    (replace L j [m]).filter (· != m) = L.filter (· != j) := by
  induction L with
  | nil => rfl
  | cons i L ih =>
    have hi : i ≠ m := fun e => hm (List.mem_cons.mpr (Or.inl e.symm))
    have hn : m ∉ L := fun h => hm (List.mem_cons.mpr (Or.inr h))
    change (((if i=j then [m] else [i]) ++ replace L j [m]).filter (· != m)) =
      (i::L).filter (· != j)
    rw [List.filter_append,ih hn]
    by_cases he : i = j <;> simp [he,hi]

theorem erase_dup_init (L : List ℕ) (j : ℕ) (h : (L.erase j).Nodup) :
    ((L.filter (· != j)) ++ [j]).Nodup := by
  have H : (L.filter (· != j)).Nodup := by
    apply List.nodup_iff_count_le_one.mpr
    intro i
    by_cases e : i = j
    · subst i; simp [List.count_eq_zero_of_not_mem]
    · rw [List.count_filter (by simpa using e)]
      have K := List.nodup_iff_count_le_one.mp h i
      rw [List.count_erase] at K
      simpa [Ne.symm e] using K
  refine List.nodup_append.mpr ⟨H,by simp,?_⟩
  intro i hi l hl
  have he : l = j := by simpa using hl
  subst l
  simpa using (List.mem_filter.mp hi).2

theorem ghost_init (U : Signed) (j m : ℕ) (hm : m ∉ leaves U) (hj : j ∈ leaves U)
    (hn : ((leaves U).erase j).Nodup) :
    ∃ F A : Signed, U = sub F m A ∧ m ∈ leaves F ∧ (front F m A).Nodup := by
  let F := sub U j (.lit m true)
  let A := Signed.lit j true
  refine ⟨F,A,(recover_renamed U m j hm).symm,?_,?_⟩
  · dsimp [F]
    rw [sub_leaves]
    exact List.mem_flatMap.mpr ⟨j,hj,by simp [leaves]⟩
  · simp only [front,F,A,sub_leaves,leaves,filter_rename _ _ _ hm]
    exact erase_dup_init _ _ hn

end GhostFactor

namespace GhostFactor
open XorSliceExtrema ActualSignedTrace Frontier37 OneSlack37

structure Action where
  k : ℕ
  R : Signed
  w : ℕ

def run : List Action → Signed → Signed
  | [], F => F
  | a::Q, F => run Q (sub F a.k a.R)

def sumWeight : List Action → ℕ
  | [] => 0
  | a::Q => a.w + sumWeight Q

def Allowed (m : ℕ) (a : Action) : Prop :=
  a.k ≠ m ∧ m ∉ leaves a.R ∧ (leaves a.R).length ≤ a.w+1

theorem run_factors (F A : Signed) (m : ℕ) (Q : List Action)
    (allow : ∀ a ∈ Q, Allowed m a) :
    run Q (sub F m A) = sub (run Q F) m (run Q A) := by
  induction Q generalizing F A with
  | nil => rfl
  | cons a Q ih =>
    have h := allow a List.mem_cons_self
    simp only [run,sub_commute _ _ _ _ _ h.1 h.2.1]
    exact ih _ _ (fun q hq => allow q (List.mem_cons_of_mem _ hq))

theorem run_keeps_marker (F : Signed) (m : ℕ) (Q : List Action)
    (allow : ∀ a ∈ Q, Allowed m a) (hm : m ∈ leaves F) :
    m ∈ leaves (run Q F) := by
  induction Q generalizing F with
  | nil => exact hm
  | cons a Q ih =>
    exact ih (sub F a.k a.R) (fun q hq => allow q (List.mem_cons_of_mem _ hq))
      (marker_stays F a.R m a.k (allow a List.mem_cons_self).1 hm)

theorem run_front_trace (F A : Signed) (m : ℕ) (Q : List Action)
    (allow : ∀ a ∈ Q, Allowed m a) :
    OneSlack37.Trace (front F m A) (front (run Q F) m (run Q A)) (sumWeight Q) := by
  induction Q generalizing F A with
  | nil => exact .nil _
  | cons a Q ih =>
    have ha := allow a List.mem_cons_self
    have H := ih (sub F a.k a.R) (sub A a.k a.R) (fun q hq => allow q (List.mem_cons_of_mem _ hq))
    rw [front_step F A a.R m a.k ha.1 ha.2.1] at H
    exact .step (front F m A) a.k (leaves a.R) a.w ha.2.2 H

theorem tight_trace_nodup {L T : List ℕ} {c : ℕ} (ht : OneSlack37.Trace L T c)
    (hn : L.Nodup) (he : T.toFinset.card = L.toFinset.card+c) :
    T.Nodup := by
  induction ht with
  | nil => exact hn
  | step L v R w h tail ih =>
    have hf := grow_le L v R w h
    have hb := trace_card tail
    have he' : (replace L v R).toFinset.card = L.toFinset.card + w := by omega
    exact ih (tight_nodup L v R w hn h he') (by omega)

theorem tight_factor_suffix (U : Signed) (m j : ℕ) (Q : List Action)
    (allow : ∀ a ∈ Q, Allowed m a)
    (hm : m ∉ leaves U) (hj : j ∈ leaves U) (hn : ((leaves U).erase j).Nodup)
    (ht : (leaves (run Q U)).toFinset.card = (leaves U).toFinset.card+sumWeight Q) :
    ∃ F A : Signed, run Q U = sub F m A ∧ m ∈ leaves F ∧ (front F m A).Nodup := by
  obtain ⟨F,A,he,hF,hNA⟩ := ghost_init U j m hm hj hn
  have hmark := run_keeps_marker F m Q allow hF
  refine ⟨run Q F,run Q A,he ▸ run_factors F A m Q allow,hmark,?_⟩
  have htr := run_front_trace F A m Q allow
  apply tight_trace_nodup htr hNA
  rw [← front_support _ _ _ hmark,← front_support _ _ _ hF]
  rw [← run_factors F A m Q allow]
  simpa only [he] using ht

end GhostFactor

namespace GhostFactor
open XorSliceExtrema ActualSignedTrace Frontier37 OneSlack37

theorem script_trace (Q : List Action) (m : ℕ)
    (allow : ∀ a ∈ Q, Allowed m a) (U : Signed) :
    OneSlack37.Trace (leaves U) (leaves (run Q U)) (sumWeight Q) := by
  induction Q generalizing U with
  | nil => exact .nil _
  | cons q Q ih =>
    have hs := ih (fun a ha => allow a (List.mem_cons_of_mem _ ha)) (sub U q.k q.R)
    rw [sub_leaves] at hs
    exact .step (leaves U) q.k (leaves q.R) q.w (allow q List.mem_cons_self).2.2 hs

theorem absent_marker (U R : Signed) (m k : ℕ)
    (hm : m ∉ leaves U) (hR : m ∉ leaves R) :
    m ∉ leaves (sub U k R) := by
  rw [sub_leaves]
  intro h
  obtain ⟨j,hj,he⟩ := List.mem_flatMap.mp h
  by_cases e : j = k
  · exact hR (by simpa [e] using he)
  · have H : m = j := by simpa [e] using he
    exact hm (H.symm ▸ hj)

theorem near_tight_factor (Q : List Action) (m : ℕ) (U : Signed)
    (allow : ∀ a ∈ Q, Allowed m a)
    (hm : m ∉ leaves U) (hn : (leaves U).Nodup)
    (hb : (leaves U).toFinset.card + sumWeight Q ≤ (leaves (run Q U)).toFinset.card + 1) :
    (leaves (run Q U)).Nodup ∨
    ∃ F A : Signed, run Q U = sub F m A ∧ m ∈ leaves F ∧ (front F m A).Nodup := by
  induction Q generalizing U with
  | nil => exact Or.inl hn
  | cons q Q ih =>
    let V := sub U q.k q.R
    have hw := allow q List.mem_cons_self
    have aQ : ∀ a ∈ Q, Allowed m a := fun a ha => allow a (List.mem_cons_of_mem _ ha)
    have hshort : (leaves V).toFinset.card ≤ (leaves U).toFinset.card + q.w := by
      dsimp [V]
      rw [sub_leaves]
      exact grow_le _ _ _ _ hw.2.2
    change (leaves U).toFinset.card + (q.w + sumWeight Q) ≤
      (leaves (run Q V)).toFinset.card + 1 at hb
    change (leaves (run Q V)).Nodup ∨ _
    by_cases d : (leaves V).Nodup
    · exact ih V aQ (absent_marker U q.R m q.k hm hw.2.1) d (by omega)
    · have hstrict : (leaves V).toFinset.card < (leaves U).toFinset.card + q.w := by
        by_contra he
        apply d
        dsimp [V]
        rw [sub_leaves]
        apply tight_nodup _ _ _ _ hn hw.2.2
        have hv : (leaves V).toFinset.card = (leaves U).toFinset.card + q.w := by omega
        simpa only [V,sub_leaves] using hv
      have ht := trace_card (script_trace Q m aQ V)
      have hlen : (leaves V).length ≤ (leaves U).length + q.w := by
        dsimp [V]; rw [sub_leaves]; exact length_grow_le _ _ _ _ hn hw.2.2
      rw [← List.toFinset_card_of_nodup hn] at hlen
      obtain ⟨j,hj,hj'⟩ := one_duplicate (leaves V) (by omega) d
      have hmem : j ∈ leaves V := List.count_pos_iff.mp (by omega)
      exact Or.inr (tight_factor_suffix V m j Q aQ
        (absent_marker U q.R m q.k hm hw.2.1) hmem hj' (by omega))

end GhostFactor

namespace ActualGhostShape

open GhostFactor ActualSignedTrace XorSliceExtrema
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def actions (n : ℕ) : List Gate → List Action
  | [] => []
  | g::G => actions (n+1) G ++ [⟨n,gate n g,weight g⟩]

theorem actions_snoc (n : ℕ) (G : List Gate) (g : Gate) :
    actions n (G++[g]) = ⟨n+G.length,gate (n+G.length) g,weight g⟩ :: actions n G := by
  induction G generalizing n with
  | nil => simp [actions]
  | cons q G ih =>
    simp only [List.cons_append,actions,ih,List.cons_append,List.length_cons]
    rw [show n+1+G.length = n+(G.length+1) by omega]

theorem cost_eq (n : ℕ) (G : List Gate) :
    sumWeight (actions n G) = weightSum G := by
  induction G using List.reverseRecOn with
  | nil => rfl
  | append_singleton G g ih => simp [actions_snoc,sumWeight,weightSum,ih,Nat.add_comm]

theorem allowed (n : ℕ) (G : List Gate) (m : ℕ) (hm : n+G.length ≤ m)
    (hg : ∀ g ∈ G, GateOk g) :
    ∀ a ∈ actions n G, Allowed m a := by
  induction G using List.reverseRecOn with
  | nil => simp [actions]
  | append_singleton G g ih =>
    rw [actions_snoc]
    intro a ha
    have hn : n+G.length < m := by simp at hm; omega
    obtain ha | ha := List.mem_cons.mp ha
    · subst a
      obtain ⟨he,he'⟩ := gate_leaves (n+G.length) g (hg g (List.mem_append_right _ (by simp)))
      exact ⟨Nat.ne_of_lt hn,fun h => (Nat.not_lt_of_ge (Nat.le_of_lt hn)) (he' _ h),he⟩
    · exact ih (Nat.le_of_lt hn) (fun q hq => hg q (List.mem_append_left _ hq)) a ha

theorem result_eval (n : ℕ) (G : List Gate) (hg : ∀ g ∈ G, GateOk g) (F : Signed)
    (hf : ∀ i ∈ leaves F, i < n+G.length) :
    (∀ i ∈ leaves (run (actions n G) F), i < n) ∧
    ∀ w : List Bool, w.length = n →
      eval (v w) (run (actions n G) F) = eval (v (wires G w)) F := by
  induction G using List.reverseRecOn generalizing F with
  | nil => exact ⟨by simpa [actions,run] using hf,fun _ _ => rfl⟩
  | append_singleton G g ih =>
    let m := n+G.length
    let R := gate m g
    let W := sub F m R
    have hG : ∀ q ∈ G, GateOk q := fun q hq => hg q (List.mem_append_left _ hq)
    have hgood := hg g (List.mem_append_right _ (by simp))
    have hw : ∀ i ∈ leaves W, i < n+G.length := by
      apply bound_sub F m R _ (gate_leaves m g hgood).2
      intro i hi
      have hh := hf i hi
      simpa [m,Nat.add_assoc] using hh
    have h := ih hG W hw
    rw [actions_snoc]
    refine ⟨h.1,?_⟩
    intro w hl
    change eval (v w) (run (actions n G) W) = _
    rw [h.2 w hl,wires_snoc]
    have hlen : (wires G w).length = m := by rw [length_wires,hl]
    have H := eval_snoc g (wires G w) F hgood (fun i hi => by
      rw [hlen]
      have hh := hf i hi
      simp [m] at hh ⊢
      omega)
    rw [hlen] at H
    exact H

theorem shape {n : ℕ} (C : Circuit) (hC : FanInTwo C) (hb : weightSum C.gates ≤ n)
    (f : (Fin n → Bool) → Bool) (he : ∀ x, C.eval (List.ofFn x) = f x)
    (dep : ∀ i : Fin n, ∃ z, f (Function.update z i (!z i)) ≠ f z) :
    (∃ T : Signed, (leaves T).Nodup ∧ (∀ i ∈ leaves T, i < n) ∧
      ∀ x, eval (v (List.ofFn x)) T = f x) ∨
    (∃ m : ℕ, ∃ F A : Signed, n ≤ m ∧ m ∈ leaves F ∧ (front F m A).Nodup ∧
      (∀ i ∈ front F m A, i < n) ∧
      ∀ x, eval (v (List.ofFn x)) (sub F m A) = f x) := by
  let m := n+C.gates.length
  let U := wire m C.output
  let Q := actions n C.gates
  let T := run Q U
  have hg : ∀ g ∈ C.gates, GateOk g := fun g hm => by simpa [GateOk] using hC g hm
  have hs := result_eval n C.gates hg U (wire_leaves m C.output).2
  have H (x : Fin n → Bool) : eval (v (List.ofFn x)) T = f x := by
    rw [hs.2 _ (by simp),← he]
    have hlen : (wires C.gates (List.ofFn x)).length = m := by simp [length_wires,m]
    have h := wire_eval (wires C.gates (List.ofFn x)) C.output
    rw [hlen] at h
    exact h
  have hraw (k : ℕ) (hk : k < n) : k ∈ leaves T := by
    by_contra hn
    let a : Fin n := ⟨k,hk⟩
    obtain ⟨z,hz⟩ := dep a
    apply hz
    rw [← H,← H,v_update]
    exact eval_pin_absent T k _ _ hn
  have hl : n ≤ (leaves T).toFinset.card := by
    rw [← Finset.card_range n]
    exact Finset.card_le_card (fun k hk => List.mem_toFinset.mpr (hraw k (Finset.mem_range.mp hk)))
  have hU : (leaves U).Nodup := by
    by_cases h : C.output < m <;> simp [U,wire,h,leaves]
  have hlen : (leaves U).toFinset.card ≤ 1 :=
    (List.toFinset_card_le _).trans (wire_leaves _ _).1
  have hM : m ∉ leaves U := fun h => (Nat.lt_irrefl _) (wire_leaves _ _ |>.2 m h)
  have hW : sumWeight Q = weightSum C.gates := cost_eq _ _
  rcases near_tight_factor Q m U (allowed n C.gates m (le_refl _) hg) hM hU (by
    change _ ≤ (leaves T).toFinset.card+1
    omega) with hn | ⟨F,A,hFA,hm,hN⟩
  · exact Or.inl ⟨T,hn,hs.1,H⟩
  · have hT : T = sub F m A := hFA
    refine Or.inr ⟨m,F,A,by dsimp [m]; omega,hm,hN,?_,?_⟩
    · intro i hi
      have hh : i ∈ (front F m A).toFinset := List.mem_toFinset.mpr hi
      rw [← front_support F A m hm,← hT] at hh
      exact hs.1 i (List.mem_toFinset.mp hh)
    · intro x
      rw [← hT,H]

end ActualGhostShape

namespace GhostProfile

open XorSliceExtrema GhostFactor ActualSignedTrace

abbrev BF := (ℕ → Bool) → Bool

def splice (S : Finset ℕ) (a z : ℕ → Bool) : ℕ → Bool :=
  fun i => if i ∈ S then a i else z i

def differ (f : BF) (S : Finset ℕ) (a b : ℕ → Bool) : Prop :=
  ∃ z, f (splice S a z) ≠ f (splice S b z)

theorem apart (F A : Signed) (m : ℕ) (hN : (front F m A).Nodup)
    (i : ℕ) (hF : i ∈ leaves F) (hneq : i ≠ m) :
    i ∉ leaves A := by
  intro hi
  obtain ⟨_,_,hd⟩ := List.nodup_append.mp hN
  exact hd i (List.mem_filter.mpr ⟨hF,by simpa using hneq⟩) i hi rfl

theorem at_most_two (F A : Signed) (m : ℕ) (hN : (front F m A).Nodup) :
    ¬ ∃ a b c : ℕ → Bool,
      differ (fun x => eval x (sub F m A)) (leaves A).toFinset a b ∧
      differ (fun x => eval x (sub F m A)) (leaves A).toFinset a c ∧
      differ (fun x => eval x (sub F m A)) (leaves A).toFinset b c := by
  let S := (leaves A).toFinset
  have hinner (a z : ℕ → Bool) : eval (splice S a z) A = eval a A := by
    apply agrees
    intro i hi
    simp [splice,S,List.mem_toFinset.mpr hi]
  have hEq (a b : ℕ → Bool) (he : eval a A = eval b A) :
      ¬ differ (fun x => eval x (sub F m A)) S a b := by
    rintro ⟨z,hz⟩
    apply hz
    simp only [sub_eval,hinner,he]
    apply agrees
    intro i hi
    by_cases e : i = m
    · subst i; simp [pin]
    · have hnot : i ∉ S := fun h => apart F A m hN i hi e (List.mem_toFinset.mp h)
      simp [pin,splice,e,hnot]
  rintro ⟨a,b,c,h1,h2,h3⟩
  have hab : eval a A ≠ eval b A := fun h => hEq a b h h1
  have hac : eval a A ≠ eval c A := fun h => hEq a c h h2
  have hbc : eval b A ≠ eval c A := fun h => hEq b c h h3
  cases hA : eval a A <;> cases hB : eval b A <;> cases hC : eval c A <;> simp_all

end GhostProfile

namespace GhostCritical
open XorSliceExtrema ActualSignedTrace GhostFactor Frontier37

theorem flip_and_at (a b : Signed) (x y : Nat → Bool) (i : Nat)
    (hx : eval x b = true) (hy : eval y a = false)
    (hd : i ∈ leaves a → i ∉ leaves b) (h : Flip (.and a b) x y i) :
    Flip a x y i := by
  have hh : eval (pin i (x i) y) a = true := (Bool.and_eq_true_iff.mp h.2).1
  have hi : i ∈ leaves a := by
    by_cases hn : i ∈ leaves a
    · exact hn
    · rw [eval_pin_absent a i _ _ hn,hy] at hh
      contradiction
  have hright := eval_pin_absent b i (y i) x (hd hi)
  refine ⟨?_,hh⟩
  have hp := h.1
  change (eval (pin i (y i) x) a && eval (pin i (y i) x) b) = false at hp
  simpa [hright,hx] using hp

theorem flip_or_at (a b : Signed) (x y : Nat → Bool) (i : Nat)
    (hx : eval x a = true) (hy : eval y b = false)
    (hd : i ∈ leaves a → i ∉ leaves b) (h : Flip (.or a b) x y i) :
    Flip a x y i := by
  have hh : eval (pin i (y i) x) a = false := (Bool.or_eq_false_iff.mp h.1).1
  have hi : i ∈ leaves a := by
    by_cases hn : i ∈ leaves a
    · exact hn
    · rw [eval_pin_absent a i _ _ hn,hx] at hh
      contradiction
  have hright := eval_pin_absent b i (x i) y (hd hi)
  refine ⟨hh,?_⟩
  have hp := h.2
  change (eval (pin i (x i) y) a || eval (pin i (x i) y) b) = true at hp
  simpa [hright,hy] using hp

theorem no_two_flips_local (F : Signed)
    (x y : Nat → Bool) (i j : Nat) (hij : i ≠ j)
    (ci : (leaves F).count i ≤ 1) (cj : (leaves F).count j ≤ 1)
    (hx : eval x F = true) (hy : eval y F = false)
    (hi : Flip F x y i) (hj : Flip F x y j) : False := by
  induction F with
  | const b => rw [show eval x (.const b) = eval y (.const b) from rfl,hy] at hx; contradiction
  | lit k p =>
    have a : i = k := by simpa [leaves] using flip_mem (.lit k p) x y i hx hi
    have b : j = k := by simpa [leaves] using flip_mem (.lit k p) x y j hx hj
    exact hij (a.trans b.symm)
  | and a b ia ib =>
    simp only [leaves,List.count_append] at ci cj
    have d (k : ℕ) (hc : (leaves a).count k + (leaves b).count k ≤ 1)
        (ha : k ∈ leaves a) (hb : k ∈ leaves b) : False := by
      have e1 := List.count_pos_iff.mpr ha
      have e2 := List.count_pos_iff.mpr hb
      omega
    have di1 : i ∈ leaves a → i ∉ leaves b := d i ci
    have dj1 : j ∈ leaves a → j ∉ leaves b := d j cj
    have di2 : i ∈ leaves b → i ∉ leaves a := fun h h' => d i ci h' h
    have dj2 : j ∈ leaves b → j ∉ leaves a := fun h h' => d j cj h' h
    have ⟨hxa,hxb⟩ := Bool.and_eq_true_iff.mp hx
    rcases Bool.and_eq_false_iff.mp hy with hya | hyb
    · exact ia (by omega) (by omega) hxa hya (flip_and_at a b x y i hxb hya di1 hi)
        (flip_and_at a b x y j hxb hya dj1 hj)
    · exact ib (by omega) (by omega) hxb hyb (flip_and_at b a x y i hxa hyb di2 (flip_and_swap a b x y i hi))
        (flip_and_at b a x y j hxa hyb dj2 (flip_and_swap a b x y j hj))
  | or a b ia ib =>
    simp only [leaves,List.count_append] at ci cj
    have d (k : ℕ) (hc : (leaves a).count k + (leaves b).count k ≤ 1)
        (ha : k ∈ leaves a) (hb : k ∈ leaves b) : False := by
      have e1 := List.count_pos_iff.mpr ha
      have e2 := List.count_pos_iff.mpr hb
      omega
    have di1 : i ∈ leaves a → i ∉ leaves b := d i ci
    have dj1 : j ∈ leaves a → j ∉ leaves b := d j cj
    have di2 : i ∈ leaves b → i ∉ leaves a := fun h h' => d i ci h' h
    have dj2 : j ∈ leaves b → j ∉ leaves a := fun h h' => d j cj h' h
    have ⟨hya,hyb⟩ := Bool.or_eq_false_iff.mp hy
    rcases Bool.or_eq_true_iff.mp hx with hxa | hxb
    · exact ia (by omega) (by omega) hxa hya (flip_or_at a b x y i hxa hyb di1 hi)
        (flip_or_at a b x y j hxa hyb dj1 hj)
    · exact ib (by omega) (by omega) hxb hyb (flip_or_at b a x y i hxb hya di2 (flip_or_swap a b x y i hi))
        (flip_or_at b a x y j hxb hya dj2 (flip_or_swap a b x y j hj))

end GhostCritical

namespace GhostCritical
open XorSliceExtrema ActualSignedTrace GhostFactor Frontier37

theorem count_replace_away (L R : List ℕ) (m i : ℕ) (hi : i ≠ m) (hR : i ∉ R) :
    (replace L m R).count i = L.count i := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    change (((if a = m then R else [a]) ++ replace L m R).count i) = (a::L).count i
    rw [List.count_append,ih]
    by_cases e : a = m
    · subst a
      simp [List.count_eq_zero_of_not_mem hR,hi,Ne.symm hi]
    · by_cases ha : a = i
      · subst a; simp [e,Nat.add_comm]
      · simp [e,ha,Ne.symm ha]

theorem count_in_outer (F A : Signed) (m i : ℕ) (hn : (front F m A).Nodup)
    (hM : i ≠ m) (hA : i ∉ leaves A) : (leaves (sub F m A)).count i ≤ 1 := by
  have hf := (List.nodup_append.mp hn).1
  have H := List.nodup_iff_count_le_one.mp hf i
  rw [List.count_filter (by simpa using hM)] at H
  rw [sub_leaves,count_replace_away (leaves F) (leaves A) m i hM hA]
  exact H

theorem no_flip_away (F A : Signed) (m i j : ℕ) (hn : (front F m A).Nodup)
    (hij : i ≠ j) (hi : i ≠ m) (hj : j ≠ m) (hia : i ∉ leaves A) (hja : j ∉ leaves A)
    (x y : ℕ → Bool) (hx : eval x (sub F m A) = true) (hy : eval y (sub F m A) = false)
    (fi : Flip (sub F m A) x y i) (fj : Flip (sub F m A) x y j) : False :=
  no_two_flips_local (sub F m A) x y i j hij (count_in_outer F A m i hn hi hia)
    (count_in_outer F A m j hn hj hja) hx hy fi fj

end GhostCritical

namespace GhostReject

open XorSliceExtrema ActualSignedTrace GhostFactor GhostProfile GhostCritical

def PairCritical (f : BF) (i j : ℕ) : Prop :=
  i ≠ j ∧ ∃ x y : ℕ → Bool, f x = true ∧ f y = false ∧
    (f (pin i (y i) x) = false ∧ f (pin i (x i) y) = true) ∧
    (f (pin j (y j) x) = false ∧ f (pin j (x j) y) = true)

def Avoid (f : BF) (I : Finset ℕ) : Prop :=
  ∀ k, ∃ i ∈ I, ∃ j ∈ I, i ≠ k ∧ j ≠ k ∧ PairCritical f i j

def NoBlock (f : BF) (I : Finset ℕ) : Prop :=
  ∀ S ⊆ I, 2 ≤ S.card → S ≠ I → ∃ a b c : ℕ → Bool,
    differ f S a b ∧ differ f S a c ∧ differ f S b c

theorem reject_read_once (T : Signed) (hn : (leaves T).Nodup) (f : BF) (I : Finset ℕ)
    (he : ∀ x, eval x T = f x) (ha : Avoid f I) : False := by
  obtain ⟨i,_,j,_,_,_,hne,x,y,hx,hy,hi,hj⟩ := ha 0
  exact no_two_flips T hn x y i j hne (by rwa [he]) (by rwa [he])
    (by simpa only [Flip,he] using hi) (by simpa only [Flip,he] using hj)

theorem one_bit_outer (F A : Signed) (m : ℕ) (ha : (leaves A).Nodup)
    (hf : ∀ i ∈ leaves F, i = m) :
    ∃ T : Signed, (leaves T).Nodup ∧ ∀ x, eval x T = eval x (sub F m A) := by
  let g (b : Bool) := eval (fun _ => b) F
  have h (x : ℕ → Bool) : eval x (sub F m A) = g (eval x A) := by
    rw [sub_eval]
    apply agrees
    intro i hi
    have he := hf i hi
    subst i
    simp [pin,g]
  cases h0 : g false <;> cases h1 : g true
  · exact ⟨.const false,by simp [leaves],fun x => by rw [h]; cases eval x A <;> simp [eval,h0,h1]⟩
  · exact ⟨A,ha,fun x => by rw [h]; cases eval x A <;> simp [h0,h1]⟩
  · exact ⟨neg A,by rwa [leaves_neg],fun x => by rw [eval_neg,h]; cases eval x A <;> simp [h0,h1]⟩
  · exact ⟨.const true,by simp [leaves],fun x => by rw [h]; cases eval x A <;> simp [eval,h0,h1]⟩

theorem reject_factor (F A : Signed) (m : ℕ) (I : Finset ℕ) (hm : m ∉ I)
    (hn : (front F m A).Nodup) (hraw : ∀ i ∈ front F m A, i ∈ I)
    (f : BF) (he : ∀ x, eval x (sub F m A) = f x)
    (ha : Avoid f I) (hb : NoBlock f I) : False := by
  let S := (leaves A).toFinset
  have hS : S ⊆ I := fun i hi => hraw i (List.mem_append_right _ (List.mem_toFinset.mp hi))
  by_cases hsmall : S.card ≤ 1
  · obtain ⟨k,hk⟩ := Finset.card_le_one_iff_subset_singleton.mp hsmall
    obtain ⟨i,hi,j,hj,hi',hj',hne,x,y,hx,hy,fi,fj⟩ := ha k
    have hia : i ∉ leaves A := fun h => hi' (Finset.mem_singleton.mp (hk (List.mem_toFinset.mpr h)))
    have hja : j ∉ leaves A := fun h => hj' (Finset.mem_singleton.mp (hk (List.mem_toFinset.mpr h)))
    exact no_flip_away F A m i j hn hne (fun h => hm (h ▸ hi)) (fun h => hm (h ▸ hj))
      hia hja x y (by rwa [he]) (by rwa [he])
      (by simpa only [Flip,he] using fi) (by simpa only [Flip,he] using fj)
  by_cases hall : S = I
  · have hAll : ∀ i ∈ leaves F, i = m := by
      intro i hi
      by_contra h
      have hf : i ∈ I := hraw i (List.mem_append_left _ (List.mem_filter.mpr ⟨hi,by simpa using h⟩))
      have hs : i ∈ S := by rwa [hall]
      exact apart F A m hn i hi h (List.mem_toFinset.mp hs)
    obtain ⟨T,hT,ev⟩ := one_bit_outer F A m (List.nodup_append.mp hn).2.1 hAll
    exact reject_read_once T hT f I (fun x => (ev x).trans (he x)) ha
  · have h := hb S hS (by omega) hall
    have eq : (fun x => eval x (sub F m A)) = f := funext he
    rw [← eq] at h
    exact at_most_two F A m hn h

end GhostReject

namespace GhostActualLower
open XorSliceExtrema ActualSignedTrace GhostFactor GhostReject GhostProfile
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def lift {n : ℕ} (f : (Fin n → Bool) → Bool) : BF := fun x => f (fun i => x i.val)

theorem eval_lift {n : ℕ} (f : (Fin n → Bool) → Bool) (T : Signed)
    (hb : ∀ i ∈ leaves T, i < n) (he : ∀ z, eval (v (List.ofFn z)) T = f z) :
    ∀ x, eval x T = lift f x := by
  intro x
  change eval x T = f (fun i : Fin n => x i.val)
  rw [← he]
  apply agrees
  intro i hi
  let k : Fin n := ⟨i,hb i hi⟩
  exact (v_fin (fun i : Fin n => x i.val) k).symm

theorem lower {n : ℕ} (f : (Fin n → Bool) → Bool) (C : Circuit)
    (hC : FanInTwo C) (he : ∀ x, C.eval (List.ofFn x) = f x)
    (dep : ∀ i : Fin n, ∃ x, f (Function.update x i (!x i)) ≠ f x)
    (ha : Avoid (lift f) (Finset.range n)) (hb : NoBlock (lift f) (Finset.range n)) :
    n+1 ≤ weightSum C.gates := by
  by_contra hcnt
  rcases ActualGhostShape.shape C hC (by omega) f he dep with ⟨T,hn,hr,hp⟩ | ⟨m,F,A,hm,hpin,hn,hr,hp⟩
  · exact reject_read_once T hn _ _ (eval_lift f T hr hp) ha
  · have hfree : ∀ i ∈ leaves (sub F m A), i < n := by
      intro i hi
      have hs := List.mem_toFinset.mpr hi
      rw [front_support F A m hpin] at hs
      exact hr i (List.mem_toFinset.mp hs)
    exact reject_factor F A m (Finset.range n)
      (fun h => (Nat.not_lt_of_ge hm) (Finset.mem_range.mp h)) hn
      (fun i hi => Finset.mem_range.mpr (hr i hi)) _
      (eval_lift f _ hfree hp) ha hb

end GhostActualLower

namespace GhostFinite

open Finset XorSliceExtrema ActualSignedTrace GhostReject GhostProfile GhostActualLower
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

abbrev FF (n : ℕ) := (Fin n → Bool) → Bool
variable {n : ℕ}

def FinPair (f : FF n) (i j : Fin n) : Prop :=
  i ≠ j ∧ ∃ x y : Fin n → Bool, f x = true ∧ f y = false ∧
    (f (Function.update x i (y i)) = false ∧ f (Function.update y i (x i)) = true) ∧
    (f (Function.update x j (y j)) = false ∧ f (Function.update y j (x j)) = true)

def base (x : Fin n → Bool) : ℕ → Bool := v (List.ofFn x)

theorem lift_base (f : FF n) (x : Fin n → Bool) : lift f (base x) = f x := by
  unfold lift base
  congr 1
  funext i
  exact v_fin x i

theorem lift_pin (f : FF n) (i : Fin n) (x y : Fin n → Bool) :
    lift f (pin i.val (base y i.val) (base x)) = f (Function.update x i (y i)) := by
  unfold base
  rw [v_fin,← v_update]
  exact lift_base f _

theorem lift_pair (f : FF n) (i j : Fin n) (h : FinPair f i j) :
    PairCritical (lift f) i.val j.val := by
  obtain ⟨hne,x,y,hx,hy,hi,hj⟩ := h
  exact ⟨fun e => hne (Fin.val_injective e),base x,base y,by rwa [lift_base],
    by rwa [lift_base],by rwa [lift_pin,lift_pin],by rwa [lift_pin,lift_pin]⟩

theorem lift_avoid (f : FF n) (hn : 0 < n)
    (h : ∀ k : Fin n, ∃ i j : Fin n, i ≠ k ∧ j ≠ k ∧ FinPair f i j) :
    Avoid (lift f) (range n) := by
  intro k
  by_cases hk : k < n
  · obtain ⟨i,j,hi,hj,hp⟩ := h ⟨k,hk⟩
    exact ⟨i.val,mem_range.mpr i.isLt,j.val,mem_range.mpr j.isLt,
      fun e => hi (Fin.val_injective e),fun e => hj (Fin.val_injective e),lift_pair f i j hp⟩
  · obtain ⟨i,j,_,_,hp⟩ := h ⟨0,hn⟩
    exact ⟨i.val,mem_range.mpr i.isLt,j.val,mem_range.mpr j.isLt,
      fun e => hk (e ▸ i.isLt),fun e => hk (e ▸ j.isLt),lift_pair f i j hp⟩

def blend (S : Finset (Fin n)) (a z : Fin n → Bool) : Fin n → Bool :=
  fun i => if i ∈ S then a i else z i

def FinDifferent (f : FF n) (S : Finset (Fin n)) (a b : Fin n → Bool) : Prop :=
  ∃ z, f (blend S a z) ≠ f (blend S b z)

def FinNoBlock (f : FF n) : Prop :=
  ∀ S : Finset (Fin n), 2 ≤ S.card → S ≠ univ → ∃ a b c : Fin n → Bool,
    FinDifferent f S a b ∧ FinDifferent f S a c ∧ FinDifferent f S b c

theorem lift_blocks (f : FF n) (h : FinNoBlock f) :
    NoBlock (lift f) (range n) := by
  intro S hs hc hn
  let T : Finset (Fin n) := univ.filter (fun i => i.val ∈ S)
  have eMap : T.map Fin.valEmbedding = S := by
    ext i
    constructor
    · intro hh
      obtain ⟨j,hj,rfl⟩ := mem_map.mp hh
      exact (mem_filter.mp hj).2
    · intro hi
      exact mem_map.mpr ⟨⟨i,mem_range.mp (hs hi)⟩,mem_filter.mpr ⟨mem_univ _,hi⟩,rfl⟩
  have hT : 2 ≤ T.card := by rwa [← eMap,card_map] at hc
  have hU : T ≠ univ := by
    intro he
    apply hn
    rw [← eMap,he]
    ext i
    constructor
    · intro hi
      obtain ⟨j,_,rfl⟩ := mem_map.mp hi
      exact mem_range.mpr j.isLt
    · intro hi
      exact mem_map.mpr ⟨⟨i,mem_range.mp hi⟩,mem_univ _,rfl⟩
  have H (a z : Fin n → Bool) : lift f (splice S (base a) (base z)) = f (blend T a z) := by
    unfold lift
    congr 1
    funext i
    have hi : i ∈ T ↔ i.val ∈ S := by simp [T]
    change (if i.val ∈ S then v (List.ofFn a) i.val else v (List.ofFn z) i.val) = _
    simp [v_fin,blend,hi]
  have D (a b : Fin n → Bool) (hd : FinDifferent f T a b) : differ (lift f) S (base a) (base b) := by
    obtain ⟨z,hz⟩ := hd
    exact ⟨base z,by simpa only [H] using hz⟩
  obtain ⟨a,b,c,hab,hac,hbc⟩ := h T hT hU
  exact ⟨base a,base b,base c,D a b hab,D a c hac,D b c hbc⟩

theorem finite_lower {n : ℕ} (hn : 0 < n) (f : FF n) (C : Circuit)
    (hC : FanInTwo C) (he : ∀ x, C.eval (List.ofFn x) = f x)
    (dep : ∀ i : Fin n, ∃ x, f (Function.update x i (!x i)) ≠ f x)
    (ha : ∀ k : Fin n, ∃ i j : Fin n, i ≠ k ∧ j ≠ k ∧ FinPair f i j)
    (hb : FinNoBlock f) : n+1 ≤ weightSum C.gates :=
  lower f C hC he dep (lift_avoid f hn ha) (lift_blocks f hb)

end GhostFinite

namespace GhostProgram
open XorSliceExtrema ActualSignedTrace GhostFactor Frontier37

structure Program where
  root : Signed
  defs : List (ℕ × Signed)

namespace Program

def allLeaves (P : Program) : List ℕ :=
  leaves P.root ++ P.defs.flatMap (fun d => leaves d.2)

def raw (P : Program) (M : ℕ) : List ℕ :=
  P.allLeaves.filter (· < M)

def glue (F : Signed) (D : List (ℕ × Signed)) : Signed :=
  D.foldl (fun T d => sub T d.1 d.2) F

def expand (P : Program) : Signed := glue P.root P.defs

def msub (P : Program) (k : ℕ) (R : Signed) : Program :=
  ⟨sub P.root k R, P.defs.map (fun d => (d.1, sub d.2 k R))⟩

def Well (P : Program) (M : ℕ) : Prop :=
  (∀ m ∈ P.defs.map Prod.fst, M ≤ m ∧ m < M + P.defs.length) ∧
  (∀ j ∈ P.allLeaves, j < M + P.defs.length) ∧
  (∀ d ∈ P.defs, ∀ j ∈ leaves d.2, j < M ∨ d.1 < j) ∧
  P.defs.map Prod.fst = List.range' M P.defs.length

def below (P : Program) (M lim : ℕ) : Prop :=
  ∀ j ∈ P.raw M, j < lim

def newGhost (P : Program) (M j : ℕ) : Program :=
  let m := M+P.defs.length
  let V := P.msub j (.lit m true)
  ⟨V.root, V.defs ++ [(m, .lit j true)]⟩

theorem all_msub (P : Program) (k : ℕ) (R : Signed) :
    (P.msub k R).allLeaves = replace P.allLeaves k (leaves R) := by
  unfold msub allLeaves
  simp only [sub_leaves,append_replace]
  congr 1
  induction P.defs with
  | nil => rfl
  | cons d D ih => simp [List.flatMap_cons,List.map_cons,append_replace,sub_leaves,ih]

theorem mem_replace {L R : List ℕ} {i k : ℕ} :
    i ∈ replace L k R ↔ (i ∈ L ∧ i ≠ k) ∨ (k ∈ L ∧ i ∈ R) := by
  simp only [replace,List.mem_flatMap]
  constructor
  · rintro ⟨j,hj,h⟩
    by_cases e : j = k
    · exact Or.inr ⟨e ▸ hj,by simpa [e] using h⟩
    · have hf : i = j := by simpa [e] using h
      exact Or.inl ⟨hf ▸ hj, hf ▸ e⟩
  · rintro (⟨h,e⟩ | ⟨h,e⟩)
    · exact ⟨i,h,by simp [e]⟩
    · exact ⟨k,h,by simpa using e⟩

theorem raw_sub_list (L : List ℕ) (M k : ℕ) (hk : k < M) (R : List ℕ)
    (hR : ∀ i ∈ R, i < M) :
    (replace L k R).filter (· < M) = replace (L.filter (· < M)) k R := by
  have hRR : R.filter (· < M) = R := List.filter_eq_self.mpr (by simpa using hR)
  induction L with
  | nil => rfl
  | cons a L ih =>
    change (((if a=k then R else [a]) ++ replace L k R).filter (· < M)) = _
    rw [List.filter_append,ih]
    by_cases he : a=k
    · subst a; simp [hk,hRR,replace]
    · by_cases ha : a<M <;> simp [ha,he,replace]

theorem raw_msub (P : Program) (M j : ℕ) (hj : j < M) (R : Signed)
    (hR : ∀ i ∈ leaves R, i < M) :
    (P.msub j R).raw M = replace (P.raw M) j (leaves R) := by
  simp only [raw, all_msub,raw_sub_list _ _ _ hj _ hR]

theorem renamed_raw (L : List ℕ) (M j m : ℕ) (hj : j < M) (hm : M ≤ m) :
    (replace L j [m]).filter (· < M) = (L.filter (· < M)).filter (· != j) := by
  have hnm : ¬m<M := by omega
  induction L with
  | nil => rfl
  | cons a L ih =>
    change (((if a=j then [m] else [a]) ++ replace L j [m]).filter (· < M)) = _
    rw [List.filter_append,ih]
    by_cases he : a=j
    · subst a; simp [hj,hnm]
    · by_cases h : a<M <;> simp [h,he]

theorem raw_newGhost (P : Program) (M j : ℕ) (hj : j < M) :
    (P.newGhost M j).raw M = (P.raw M).filter (· != j) ++ [j] := by
  have eq : (P.newGhost M j).allLeaves =
      (P.msub j (.lit (M+P.defs.length) true)).allLeaves ++ [j] := by
    simp [newGhost,allLeaves,List.flatMap_append,leaves,List.append_assoc]
  unfold raw
  rw [eq,List.filter_append,all_msub]
  simp [leaves,renamed_raw _ _ _ _ hj (by omega : M ≤ M+P.defs.length),hj]

theorem glue_msub (F : Signed) (D : List (ℕ × Signed)) (k : ℕ) (R : Signed)
    (h : ∀ d ∈ D, k ≠ d.1 ∧ d.1 ∉ leaves R) :
    glue (sub F k R) (D.map (fun d => (d.1,sub d.2 k R))) = sub (glue F D) k R := by
  induction D generalizing F with
  | nil => rfl
  | cons a D ih =>
    have ha := h a List.mem_cons_self
    simp only [glue,List.map_cons,List.foldl_cons]
    rw [← sub_commute F a.2 R a.1 k ha.1 ha.2]
    exact ih _ (fun d hd => h d (List.mem_cons_of_mem _ hd))

theorem glue_append (F : Signed) (D E : List (ℕ × Signed)) :
    glue F (D ++ E) = glue (glue F D) E := by
  exact List.foldl_append

theorem glue_bound (F : Signed) (D : List (ℕ × Signed)) (B : ℕ)
    (hF : ∀ i ∈ leaves F, i < B) (hD : ∀ d ∈ D, ∀ i ∈ leaves d.2, i < B) :
    ∀ i ∈ leaves (glue F D), i < B := by
  induction D generalizing F with
  | nil => exact hF
  | cons d D ih =>
    have hstep : ∀ i ∈ leaves (sub F d.1 d.2), i < B := by
      simp only [sub_leaves]
      intro i hi
      rcases mem_replace.mp hi with h | h
      · exact hF _ h.1
      · exact hD d List.mem_cons_self _ h.2
    exact ih _ hstep (fun a ha => hD a (List.mem_cons_of_mem _ ha))

theorem expand_msub (P : Program) (M k : ℕ) (R : Signed)
    (h : P.Well M) (hk : k < M) (hR : ∀ i ∈ leaves R, i < M) :
    (P.msub k R).expand = sub P.expand k R := by
  unfold msub expand
  apply glue_msub
  intro d hd
  have hm := (h.1 d.1 (List.mem_map.mpr ⟨d,hd,rfl⟩)).1
  exact ⟨by omega,fun hi => by have := hR _ hi; omega⟩

theorem expand_newGhost (P : Program) (M j : ℕ) (hj : j < M) (hW : P.Well M) :
    (P.newGhost M j).expand = P.expand := by
  let m := M+P.defs.length
  have hu : m ∉ leaves P.expand := by
    apply fun h => lt_irrefl m (glue_bound P.root P.defs m (fun i hi => hW.2.1 i (by simp [allLeaves,hi]))
      (fun d hd i hi => hW.2.1 i (by simp only [allLeaves,List.mem_append,List.mem_flatMap]; exact Or.inr ⟨d,hd,hi⟩)) m h)
  have hm : ∀ d ∈ P.defs, j ≠ d.1 ∧ d.1 ∉ leaves (.lit m true) := by
    intro d hd
    obtain ⟨hl,hh⟩ := hW.1 d.1 (List.mem_map.mpr ⟨d,hd,rfl⟩)
    exact ⟨by omega,by simpa [leaves] using (show d.1 ≠ m by omega)⟩
  change glue (sub P.root j (.lit m true))
     ((P.defs.map (fun d => (d.1,sub d.2 j (.lit m true)))) ++ [(m,.lit j true)]) = P.expand
  rw [glue_append,glue_msub _ _ _ _ hm]
  exact recover_renamed _ m j hu

theorem msub_len (P : Program) (k : ℕ) (R : Signed) :
    (P.msub k R).defs.length = P.defs.length := by simp [msub]

theorem msub_markers (P : Program) (k : ℕ) (R : Signed) :
    (P.msub k R).defs.map Prod.fst = P.defs.map Prod.fst := by
  simp [msub,List.map_map,Function.comp_def]

theorem new_len (P : Program) (M j : ℕ) :
    (P.newGhost M j).defs.length = P.defs.length+1 := by simp [newGhost,msub_len]

theorem new_markers (P : Program) (M j : ℕ) :
    (P.newGhost M j).defs.map Prod.fst = P.defs.map Prod.fst ++ [M+P.defs.length] := by
  simp [newGhost,msub_markers]

theorem msub_well (P : Program) (M j : ℕ) (R : Signed) (hw : P.Well M)
    (hR : ∀ i ∈ leaves R, i < M) : (P.msub j R).Well M := by
  unfold Well
  rw [msub_len,msub_markers,all_msub]
  refine ⟨hw.1,?_,?_,hw.2.2.2⟩
  · intro i hi
    rcases mem_replace.mp hi with h | h
    · exact hw.2.1 i h.1
    · have := hR i h.2
      omega
  · intro d hd i hi
    change d ∈ P.defs.map (fun d => (d.1,sub d.2 j R)) at hd
    obtain ⟨d',h',rfl⟩ := List.mem_map.mp hd
    change i ∈ leaves (sub d'.2 j R) at hi
    rw [sub_leaves] at hi
    rcases mem_replace.mp hi with h | h
    · exact hw.2.2.1 d' h' i h.1
    · exact Or.inl (hR i h.2)

theorem new_all (P : Program) (M j : ℕ) :
    (P.newGhost M j).allLeaves = replace P.allLeaves j [M+P.defs.length] ++ [j] := by
  have eq : (P.newGhost M j).allLeaves =
      (P.msub j (.lit (M+P.defs.length) true)).allLeaves ++ [j] := by
    simp [newGhost,allLeaves,List.flatMap_append,leaves,List.append_assoc]
  rw [eq,all_msub]
  rfl

theorem new_well (P : Program) (M j : ℕ) (hj : j < M) (hw : P.Well M) :
    (P.newGhost M j).Well M := by
  unfold Well
  rw [new_len,new_markers,new_all]
  refine ⟨?_,?_,?_,?_⟩
  · intro m hm
    rcases List.mem_append.mp hm with h | h
    · obtain ⟨ha,hb⟩ := hw.1 m h
      exact ⟨ha,by omega⟩
    · have : m = M+P.defs.length := by simpa using h
      omega
  · intro i hi
    rcases List.mem_append.mp hi with h | h
    · rcases mem_replace.mp h with hh | hh
      · have := hw.2.1 i hh.1
        omega
      · have : i = M+P.defs.length := by simpa using hh.2
        omega
    · have : i = j := by simpa using h
      omega
  · let m := M+P.defs.length
    intro d hd i hi
    change d ∈ (P.defs.map (fun d => (d.1,sub d.2 j (.lit m true)))) ++ [(m,.lit j true)] at hd
    rcases List.mem_append.mp hd with h | h
    · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp h
      change i ∈ leaves (sub a.2 j (.lit m true)) at hi
      rw [sub_leaves] at hi
      rcases mem_replace.mp hi with hf | hf
      · exact hw.2.2.1 a ha i hf.1
      · have e : i = m := by simpa [leaves] using hf.2
        have aa := (hw.1 a.1 (List.mem_map.mpr ⟨a,ha,rfl⟩)).2
        exact Or.inr (by simpa [e,m] using aa)
    · have he : d = (m,.lit j true) := by simpa using h
      subst d
      exact Or.inl (by simpa [leaves] using (show i = j → i < M from fun h => h ▸ hj) (by simpa [leaves] using hi))

  · rw [hw.2.2.2, List.range'_1_concat]

theorem keep_card (L : List ℕ) (j : ℕ) (hj : j ∈ L) :
    ((L.filter (· != j)) ++ [j]).toFinset = L.toFinset := by
  ext i
  by_cases e : i = j
  · subst i; simp [hj]
  · simp [e]

theorem filter_balance (L : List ℕ) (j : ℕ) :
    (L.filter (· != j)).length + L.count j = L.length := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    by_cases e : a = j
    · subst a; simp [Nat.add_assoc, ← ih]
    · simp [e]; omega

theorem duplicate_exists {L : List ℕ} (h : ¬ L.Nodup) :
    ∃ j, 2 ≤ L.count j := by
  by_contra h'
  apply h
  apply List.nodup_iff_count_le_one.mpr
  intro j
  exact Nat.le_of_lt_succ (by by_contra hh; exact h' ⟨j,by omega⟩)

theorem repair (P : Program) (M : ℕ) (hw : P.Well M) :
    ∃ W : Program, W.Well M ∧ W.expand = P.expand ∧ (W.raw M).Nodup ∧
      (W.raw M).toFinset = (P.raw M).toFinset ∧
      W.defs.length + (W.raw M).length ≤ P.defs.length + (P.raw M).length := by
  by_cases hn : (P.raw M).Nodup
  · exact ⟨P,hw,rfl,hn,rfl,le_rfl⟩
  · obtain ⟨j,hj⟩ := duplicate_exists hn
    have hm : j ∈ P.raw M := List.count_pos_iff.mp (by omega)
    have hl : j < M := by have := (List.mem_filter.mp hm).2; simpa using this
    let V := P.newGhost M j
    have he : V.raw M = ((P.raw M).filter (· != j)) ++ [j] := raw_newGhost P M j hl
    have hf := filter_balance (P.raw M) j
    have hlen : (V.raw M).length + 1 ≤ (P.raw M).length := by
      rw [he,List.length_append]
      simp only [List.length_cons,List.length_nil] at *
      omega
    have hn' := new_len P M j
    obtain ⟨W,hW,hv,hd,hc,hb⟩ := repair V M (new_well P M j hl hw)
    refine ⟨W,hW,hv.trans (expand_newGhost P M j hl hw),hd,?_,?_⟩
    · rw [hc,he,keep_card _ _ hm]
    · change V.defs.length = P.defs.length+1 at hn'
      omega
termination_by (P.raw M).length

theorem replace_set_congr (L K R : List ℕ) (i : ℕ) (h : L.toFinset = K.toFinset) :
    (replace L i R).toFinset = (replace K i R).toFinset := by
  have E (j : ℕ) : j ∈ L ↔ j ∈ K := by
    rw [← List.mem_toFinset, h, List.mem_toFinset]
  ext j
  simp only [List.mem_toFinset,mem_replace,E]

def StepBelow (M : ℕ) (a : Action) : Prop :=
  a.k < M ∧ (∀ i ∈ leaves a.R, i < M) ∧ (leaves a.R).length ≤ a.w+1

theorem pack (P : Program) (M : ℕ) (Q : List Action) (F : Signed)
    (hw : P.Well M) (hn : (P.raw M).Nodup)
    (hF : (P.raw M).toFinset = (leaves F).toFinset)
    (hq : ∀ a ∈ Q, StepBelow M a) :
    ∃ V : Program, V.Well M ∧ V.expand = run Q P.expand ∧ (V.raw M).Nodup ∧
      (V.raw M).toFinset = (leaves (run Q F)).toFinset ∧
      V.defs.length + (V.raw M).length ≤ P.defs.length + (P.raw M).length + sumWeight Q := by
  induction Q generalizing P F with
  | nil => exact ⟨P,hw,rfl,hn,hF,by simp [sumWeight]⟩
  | cons a Q ih =>
    have hA := hq a List.mem_cons_self
    let W := P.msub a.k a.R
    have hlen : (W.raw M).length ≤ (P.raw M).length+a.w := by
      rw [raw_msub _ _ _ hA.1 _ hA.2.1]
      exact length_grow_le _ _ _ _ hn hA.2.2
    obtain ⟨D,hD,hex,hnd,hSet,hCost⟩ := repair W M (msub_well _ _ _ _ hw hA.2.1)
    have hSet' : (D.raw M).toFinset = (leaves (sub F a.k a.R)).toFinset := by
      rw [hSet,raw_msub _ _ _ hA.1 _ hA.2.1,sub_leaves]
      exact replace_set_congr _ _ _ _ hF
    obtain ⟨V,hV,heV,hnV,hsV,hbV⟩ :=
      ih D (sub F a.k a.R) hD hnd hSet' (fun q h => hq q (List.mem_cons_of_mem _ h))
    have heW : W.expand = sub P.expand a.k a.R := expand_msub _ _ _ _ hw hA.1 hA.2.1
    have hLenW : W.defs.length = P.defs.length := msub_len _ _ _
    exact ⟨V,hV,by rw [heV,hex,heW,run],hnV,hsV,by simp only [sumWeight]; omega⟩

end Program
end GhostProgram

namespace GhostProgramCircuit
open XorSliceExtrema ActualSignedTrace ActualGhostShape GhostFactor GhostProgram GhostProgram.Program
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

theorem actions_ready (n : ℕ) (G : List Gate) (m : ℕ) (hm : n+G.length ≤ m)
    (hg : ∀ g ∈ G, GateOk g) : ∀ a ∈ actions n G, StepBelow m a := by
  induction G using List.reverseRecOn with
  | nil => simp [actions]
  | append_singleton G g ih =>
    rw [actions_snoc]
    intro a ha
    have hn : n+G.length < m := by simp at hm; omega
    obtain ha | ha := List.mem_cons.mp ha
    · subst a
      obtain ⟨he,he'⟩ := gate_leaves (n+G.length) g (hg g (List.mem_append_right _ (by simp)))
      exact ⟨hn,fun i hi => (he' i hi).trans hn,he⟩
    · exact ih (Nat.le_of_lt hn) (fun q hq => hg q (List.mem_append_left _ hq)) a ha

theorem init_raw (F : Signed) (M : ℕ) (h : ∀ i ∈ leaves F, i < M) :
    (⟨F,[]⟩ : Program).raw M = leaves F := by
  simp only [raw,allLeaves,List.flatMap_nil,List.append_nil]
  exact List.filter_eq_self.mpr (by simpa using h)

theorem init_well (F : Signed) (M : ℕ) (h : ∀ i ∈ leaves F, i < M) :
    (⟨F,[]⟩ : Program).Well M := by
  simpa [Well,allLeaves] using h

theorem mem_eval_requires {n : ℕ} (f : (Fin n → Bool) → Bool) (T : Signed)
    (he : ∀ x, eval (v (List.ofFn x)) T = f x)
    (dep : ∀ i : Fin n, ∃ z, f (Function.update z i (!z i)) ≠ f z) :
    ∀ k : ℕ, k < n → k ∈ leaves T := by
  intro k hk
  by_contra hn
  let a : Fin n := ⟨k,hk⟩
  obtain ⟨z,hz⟩ := dep a
  apply hz
  rw [← he,← he,v_update]
  exact eval_pin_absent T k _ _ hn

theorem circuit_program {n : ℕ} (C : Circuit) (hC : FanInTwo C) (budget : ℕ)
    (hb : weightSum C.gates + 1 ≤ n+budget)
    (f : (Fin n → Bool) → Bool) (he : ∀ x, C.eval (List.ofFn x) = f x)
    (dep : ∀ i : Fin n, ∃ z, f (Function.update z i (!z i)) ≠ f z) :
    ∃ m : ℕ, n ≤ m ∧ ∃ P : Program,
      P.Well m ∧ P.defs.length ≤ budget ∧ (P.raw m).Nodup ∧
      (P.raw m).toFinset = Finset.range n ∧
      (∀ i ∈ leaves P.expand, i < n) ∧ ∀ x, eval (v (List.ofFn x)) P.expand = f x := by
  let m := n+C.gates.length
  let U := wire m C.output
  let Q := actions n C.gates
  let T := run Q U
  have hg : ∀ g ∈ C.gates, GateOk g := fun g hm => by simpa [GateOk] using hC g hm
  have hwire := wire_leaves m C.output
  have hs := result_eval n C.gates hg U hwire.2
  have H (x : Fin n → Bool) : eval (v (List.ofFn x)) T = f x := by
    rw [hs.2 _ (by simp),← he]
    have hlen : (wires C.gates (List.ofFn x)).length = m := by simp [length_wires,m]
    have h := wire_eval (wires C.gates (List.ofFn x)) C.output
    rw [hlen] at h
    exact h
  have hr : (leaves T).toFinset = Finset.range n := by
    ext k
    rw [List.mem_toFinset,Finset.mem_range]
    exact ⟨hs.1 k,mem_eval_requires f T H dep k⟩
  let I : Program := ⟨U,[]⟩
  have hIR : I.raw m = leaves U := init_raw U m hwire.2
  have hI : (I.raw m).Nodup := by
    rw [hIR]
    by_cases h : C.output < m <;> simp [U,wire,h,leaves]
  obtain ⟨P,hw,hx,hd,hP,hbP⟩ :=
    pack I m Q U (init_well U m hwire.2) hI (congrArg List.toFinset hIR)
      (actions_ready n C.gates m (le_refl _) hg)
  have hp : (P.raw m).toFinset = Finset.range n := hP.trans hr
  have hL : (P.raw m).length = n := by
    rw [← List.toFinset_card_of_nodup hd,hp,Finset.card_range]
  have hi : I.defs.length = 0 := rfl
  have hQ : sumWeight Q = weightSum C.gates := cost_eq _ _
  have hU : (I.raw m).length ≤ 1 := hIR ▸ hwire.1
  have hx' : P.expand = T := hx
  exact ⟨m,by dsimp [m]; omega,P,hw,by omega,hd,hp,
    hx'.symm ▸ hs.1,fun x => hx'.symm ▸ H x⟩

end GhostProgramCircuit

namespace TwoGhostShape

open XorSliceExtrema ActualSignedTrace GhostFactor GhostProgram GhostProgram.Program GhostActualLower
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def pad (P : Program) (M : ℕ) : Program :=
  ⟨P.root, P.defs ++ [(M+P.defs.length,.const false)]⟩

theorem pad_len (P : Program) (M : ℕ) : (pad P M).defs.length = P.defs.length+1 := by
  simp [pad]

theorem pad_all (P : Program) (M : ℕ) : (pad P M).allLeaves = P.allLeaves := by
  simp [pad,allLeaves,leaves,List.flatMap_append]

theorem pad_raw (P : Program) (M : ℕ) : (pad P M).raw M = P.raw M := by
  simp only [raw,pad_all]

theorem pad_well (P : Program) (M : ℕ) (h : P.Well M) : (pad P M).Well M := by
  unfold Well
  rw [pad_len,pad_all]
  have hm : (pad P M).defs.map Prod.fst = P.defs.map Prod.fst ++ [M+P.defs.length] := by
    simp [pad]
  rw [hm]
  refine ⟨?_,?_,?_,by rw [h.2.2.2,List.range'_1_concat]⟩
  · intro a ha
    rcases List.mem_append.mp ha with hp | hp
    · obtain ⟨hl,hr⟩ := h.1 a hp
      exact ⟨hl,by omega⟩
    · have : a = M+P.defs.length := by simpa using hp
      omega
  · intro j hj
    have := h.2.1 j hj
    omega
  · intro d hd j hj
    rcases List.mem_append.mp hd with hp | hp
    · exact h.2.2.1 d hp j hj
    · have he : d = (M+P.defs.length,.const false) := by simpa using hp
      subst d
      simp [leaves] at hj

theorem pad_expand (P : Program) (M : ℕ) (hW : P.Well M) : (pad P M).expand = P.expand := by
  let m := M+P.defs.length
  have hm : m ∉ leaves P.expand := by
    apply fun h => lt_irrefl m (glue_bound P.root P.defs m (fun i hi => hW.2.1 i (by simp [allLeaves,hi]))
      (fun d hd i hi => hW.2.1 i (by simp only [allLeaves,List.mem_append,List.mem_flatMap]; exact Or.inr ⟨d,hd,hi⟩)) m h)
  change glue P.root (P.defs ++ [(m,.const false)]) = P.expand
  rw [glue_append]
  exact sub_absent P.expand (.const false) m hm

theorem pad_to (P : Program) (M k : ℕ) (hk : P.defs.length ≤ k) (hw : P.Well M) :
    ∃ W : Program, W.defs.length = k ∧ W.Well M ∧ W.raw M = P.raw M ∧ W.expand = P.expand := by
  by_cases e : P.defs.length = k
  · exact ⟨P,e,hw,rfl,rfl⟩
  · have h := pad_len P M
    obtain ⟨W,hL,hW,hR,hE⟩ := pad_to (pad P M) M k (by omega) (pad_well P M hw)
    exact ⟨W,hL,hW,hR.trans (pad_raw P M),hE.trans (pad_expand P M hw)⟩
termination_by k-P.defs.length

def rawLeaves (m : ℕ) (F : Signed) : List ℕ := (leaves F).filter (· < m)

structure Split (m : ℕ) (F A B : Signed) : Prop where
  rootBound : ∀ i ∈ leaves F, i<m+2
  middleBound : ∀ i ∈ leaves A, i<m ∨ i=m+1
  innerBound : ∀ i ∈ leaves B, i<m
  unique : (rawLeaves m F ++ rawLeaves m A ++ leaves B).Nodup

theorem unpack (P : Program) (m : ℕ) (hl : P.defs.length = 2) (hW : P.Well m)
    (hN : (P.raw m).Nodup) :
    ∃ A B, P.expand = sub (sub P.root m A) (m+1) B ∧
      Split m P.root A B ∧ P.raw m = rawLeaves m P.root ++ rawLeaves m A ++ leaves B := by
  obtain ⟨F,D⟩ := P
  change D.length = 2 at hl
  cases D with
  | nil => simp at hl
  | cons a as =>
    cases as with
    | nil => simp at hl
    | cons b bs =>
      have e : bs = [] := by
        apply List.length_eq_zero_iff.mp
        simp only [List.length_cons] at hl
        omega
      subst bs
      obtain ⟨x,A⟩ := a
      obtain ⟨y,B⟩ := b
      have he : ((x,A) :: [(y,B)] : List (ℕ × Signed)).map Prod.fst = List.range' m 2 := hW.2.2.2
      have he' : [x,y] = [m,m+1] := by
        change [x,y] = List.range' m 2 at he
        simpa [List.range'] using he
      have e : x = m ∧ y = m+1 := by simpa only [List.cons.injEq, and_true] using he'
      obtain ⟨ex,ey⟩ := e
      subst x
      subst y
      have HB : ∀ i ∈ leaves B, i<m := by
        intro i hi
        have h := hW.2.2.1 (m+1,B) (by simp) i hi
        have hh := hW.2.1 i (by simp [allLeaves,hi])
        change i<m+2 at hh
        simp only [Prod.snd,Prod.fst] at h
        omega
      have HA : ∀ i ∈ leaves A, i<m ∨ i=m+1 := by
        intro i hi
        have h := hW.2.2.1 (m,A) (by simp) i hi
        have hh := hW.2.1 i (by simp [allLeaves,hi])
        change i<m+2 at hh
        simp only [Prod.snd,Prod.fst] at h
        omega
      have HF : ∀ i ∈ leaves F, i<m+2 := by
        intro i hi
        exact hW.2.1 i (by simp [allLeaves,hi])
      have H : (⟨F,[(m,A),(m+1,B)]⟩ : Program).raw m = rawLeaves m F ++ rawLeaves m A ++ leaves B := by
        have eh : (leaves B).filter (· < m) = leaves B := List.filter_eq_self.mpr (by simpa using HB)
        simp [raw,allLeaves,rawLeaves,eh,List.filter_append,List.append_assoc]
      exact ⟨A,B,rfl,⟨HF,HA,HB,H ▸ hN⟩,H⟩

theorem circuit_split {n : ℕ} (C : Circuit) (hC : FanInTwo C) (hb : weightSum C.gates ≤ n+1)
    (f : (Fin n → Bool) → Bool) (he : ∀ x, C.eval (List.ofFn x) = f x)
    (dep : ∀ i : Fin n, ∃ z, f (Function.update z i (!z i)) ≠ f z) :
    ∃ m F A B, n ≤ m ∧ Split m F A B ∧
      (rawLeaves m F ++ rawLeaves m A ++ leaves B).toFinset = Finset.range n ∧
      (∀ i ∈ leaves (sub (sub F m A) (m+1) B), i<n) ∧
      ∀ x, eval x (sub (sub F m A) (m+1) B) = lift f x := by
  obtain ⟨m,hm,P,hp,hl,hn,hr,_,_⟩ :=
    GhostProgramCircuit.circuit_program C hC 2 (by omega) f he dep
  obtain ⟨W,hW,hWell,hRaw,hEx⟩ := pad_to P m 2 hl hp
  obtain ⟨A,B,hWB,hs,hEnd⟩ := unpack W m hW hWell (hRaw.symm ▸ hn)
  have e : sub (sub W.root m A) (m+1) B = P.expand := hWB.symm.trans hEx
  have high : ∀ i ∈ leaves (sub (sub W.root m A) (m+1) B), i<n := by rwa [e]
  have truth : ∀ x, eval (v (List.ofFn x)) (sub (sub W.root m A) (m+1) B) = f x := by rwa [e]
  exact ⟨m,W.root,A,B,hm,hs,by rw [← hEnd,hRaw,hr],high,eval_lift f _ high truth⟩

end TwoGhostShape

namespace TwoGhostCore
open XorSliceExtrema ActualSignedTrace GhostFactor GhostProfile GhostCritical GhostReject TwoGhostShape

def interpret (m : ℕ) (F A B : Signed) (x : ℕ → Bool) : Bool :=
  let y := pin (m+1) (eval x B) x
  eval (pin m (eval y A) y) F

theorem interp (m : ℕ) (F A B : Signed) (x : ℕ → Bool) :
    eval x (sub (sub F m A) (m+1) B) = interpret m F A B x := by
  simp only [sub_eval,interpret]

abbrev K (B : Signed) := (leaves B).toFinset
abbrev J (m : ℕ) (A : Signed) := (rawLeaves m A).toFinset
abbrev R (m : ℕ) (F : Signed) := (rawLeaves m F).toFinset

theorem mem_raw {m i : ℕ} {X : Signed} : i ∈ rawLeaves m X ↔ i ∈ leaves X ∧ i<m := by
  simp [rawLeaves,List.mem_filter]

theorem separate_RJ {m : ℕ} {F A B : Signed} (hs : Split m F A B) :
    Disjoint (R m F) (J m A) := by
  apply Finset.disjoint_left.mpr
  intro i hF hA
  exact (List.nodup_append.mp (List.nodup_append.mp hs.unique).1).2.2
    i (List.mem_toFinset.mp hF) i (List.mem_toFinset.mp hA) rfl

theorem separate_RK {m : ℕ} {F A B : Signed} (hs : Split m F A B) :
    Disjoint (R m F) (K B) := by
  apply Finset.disjoint_left.mpr
  intro i hF hB
  exact (List.nodup_append.mp hs.unique).2.2 i (List.mem_append_left _ (List.mem_toFinset.mp hF))
    i (List.mem_toFinset.mp hB) rfl

theorem separate_JK {m : ℕ} {F A B : Signed} (hs : Split m F A B) :
    Disjoint (J m A) (K B) := by
  apply Finset.disjoint_left.mpr
  intro i hA hB
  exact (List.nodup_append.mp hs.unique).2.2 i (List.mem_append_right _ (List.mem_toFinset.mp hA))
    i (List.mem_toFinset.mp hB) rfl

theorem cover {m : ℕ} {F A B : Signed} :
    (rawLeaves m F ++ rawLeaves m A ++ leaves B).toFinset = R m F ∪ J m A ∪ K B := by
  ext i
  simp

theorem mid_same {m : ℕ} {F A B : Signed} (hs : Split m F A B)
    (x y : ℕ → Bool) (d : Bool) (h : ∀ i ∈ J m A, x i = y i) :
    eval (pin (m+1) d x) A = eval (pin (m+1) d y) A := by
  apply agrees
  intro i hi
  rcases hs.middleBound i hi with hM | rfl
  · simp [pin,(show i ≠ m+1 by omega), h _ (List.mem_toFinset.mpr (mem_raw.mpr ⟨hi,hM⟩))]
  · simp [pin]

theorem top_same {m : ℕ} {F A B : Signed} (hs : Split m F A B)
    (x y : ℕ → Bool) (c d : Bool) (h : ∀ i ∈ R m F, x i = y i) :
    eval (pin m c (pin (m+1) d x)) F = eval (pin m c (pin (m+1) d y)) F := by
  apply agrees
  intro i hi
  have hM := hs.rootBound i hi
  by_cases eq : i = m
  · simp [pin,eq]
  · by_cases eq' : i = m+1
    · simp [pin,eq,eq']
    · have hlt : i < m := by omega
      simp [pin,eq,eq',h _ (List.mem_toFinset.mpr (mem_raw.mpr ⟨hi,hlt⟩))]

def Three (f : BF) (S : Finset ℕ) : Prop :=
  ∃ a b c : ℕ → Bool, differ f S a b ∧ differ f S a c ∧ differ f S b c

theorem two_values (f : BF) (S : Finset ℕ) (s : (ℕ → Bool) → Bool)
    (h : ∀ a b z : ℕ → Bool, s a = s b → f (splice S a z) = f (splice S b z)) :
    ¬ Three f S := by
  rintro ⟨a,b,c,⟨x,hx⟩,⟨y,hy⟩,⟨z,hz⟩⟩
  have h1 : s a ≠ s b := fun he => hx (h a b x he)
  have h2 : s a ≠ s c := fun he => hy (h a c y he)
  have h3 : s b ≠ s c := fun he => hz (h b c z he)
  cases ea : s a <;> cases eb : s b <;> cases ec : s c <;> simp_all

theorem inner_no_three {m : ℕ} {F A B : Signed} (hs : Split m F A B) :
    ¬ Three (interpret m F A B) (K B) := by
  apply two_values _ _ (fun a => eval a B)
  intro a b z he
  have hB (w : ℕ → Bool) : eval (splice (K B) w z) B = eval w B := by
    apply agrees
    intro i hi
    simp [splice,List.mem_toFinset.mpr hi]
  have hA : eval (pin (m+1) (eval b B) (splice (K B) a z)) A =
      eval (pin (m+1) (eval b B) (splice (K B) b z)) A := by
    apply mid_same hs
    intro i hi
    have h := Finset.disjoint_left.mp (separate_JK hs) hi
    simp [splice,h]
  simp only [interpret,hB,he,hA]
  apply top_same hs
  intro i hi
  have h := Finset.disjoint_left.mp (separate_RK hs) hi
  simp [splice,h]

theorem mid_no_three_pinned {m k : ℕ} {F A B : Signed} (hs : Split m F A B)
    (hk : k ∉ J m A) (hB : K B ⊆ {k}) (d : Bool) :
    ¬ Three (fun x => interpret m F A B (pin k d x)) (J m A) := by
  let q := eval (fun _ => d) B
  have hQ (x : ℕ → Bool) : eval (pin k d x) B = q := by
    apply agrees
    intro i hi
    have e := Finset.mem_singleton.mp (hB (List.mem_toFinset.mpr hi))
    subst i
    simp [pin]
  apply two_values _ _ (fun a => eval (pin (m+1) q a) A)
  intro a b z he
  have HA (w : ℕ → Bool) : eval (pin (m+1) q (pin k d (splice (J m A) w z))) A =
      eval (pin (m+1) q w) A := by
    apply mid_same hs
    intro i hi
    have hne : i ≠ k := fun e => hk (e ▸ hi)
    simp [pin,splice,hne,hi]
  simp only [interpret,hQ,HA,he]
  apply top_same hs
  intro i hi
  have hi' := Finset.disjoint_left.mp (separate_RJ hs) hi
  simp [pin,splice,hi']

theorem local_count {m i : ℕ} {F A B : Signed} (hs : Split m F A B) (hi : i<m)
    (hA : i ∉ J m A) (hB : i ∉ K B) :
    (leaves (sub (sub F m A) (m+1) B)).count i ≤ 1 := by
  have HA : i ∉ leaves A := fun h => hA (List.mem_toFinset.mpr (mem_raw.mpr ⟨h,hi⟩))
  have HB : i ∉ leaves B := fun h => hB (List.mem_toFinset.mpr h)
  simp only [sub_leaves]
  rw [count_replace_away _ _ (m+1) i (by omega) HB, count_replace_away _ _ m i (by omega) HA]
  have hN := (List.nodup_append.mp (List.nodup_append.mp hs.unique).1).1
  have hw := List.nodup_iff_count_le_one.mp hN i
  rw [rawLeaves,List.count_filter (by simpa using hi)] at hw
  exact hw

end TwoGhostCore

namespace TwoGhostModes
open XorSliceExtrema ActualSignedTrace GhostFactor GhostProfile GhostCritical GhostReject TwoGhostCore

def PinMonotone (f : BF) : Prop :=
  ∀ k x, f (pin k false x) = true → f (pin k true x) = true

def Unary (op : Bool → Bool) (A : Signed) : Signed :=
  match op false, op true with
  | false,false => .const false
  | false,true => A
  | true,false => neg A
  | true,true => .const true

theorem unary_eval (op : Bool → Bool) (A : Signed) (x : ℕ → Bool) :
    eval x (Unary op A) = op (eval x A) := by
  unfold Unary
  cases a : op false <;> cases b : op true <;> simp only [eval,eval_neg] <;>
    cases c : eval x A <;> simp_all

theorem unary_leaves (op : Bool → Bool) (A : Signed) :
    leaves (Unary op A) = [] ∨ leaves (Unary op A) = leaves A := by
  unfold Unary
  cases a : op false <;> cases b : op true <;> simp [leaves,leaves_neg]

theorem local_block (f : BF) (I : Finset ℕ) (k : ℕ) (M : Signed)
    (hn : ((leaves M).filter (· != k)).Nodup)
    (he : ∀ x, eval x M = f x) (ha : Avoid f I) : False := by
  obtain ⟨i,_,j,_,hi,hj,hij,x,y,hx,hy,fi,fj⟩ := ha k
  have hi' := List.nodup_iff_count_le_one.mp hn i
  have hj' := List.nodup_iff_count_le_one.mp hn j
  rw [List.count_filter (by simpa using hi)] at hi'
  rw [List.count_filter (by simpa using hj)] at hj'
  exact no_two_flips_local M x y i j hij hi' hj' (by rwa [he]) (by rwa [he])
    (by simpa only [Flip,he] using fi) (by simpa only [Flip,he] using fj)

theorem sliced (k : ℕ) (M : Signed) (op : Bool → Bool → Bool)
    (hn : ((leaves M).filter (· != k)).Nodup) (f : BF)
    (he : ∀ x, f x = op (x k) (eval x M)) (b : Bool) :
    ∃ T : Signed, (leaves T).Nodup ∧ k ∉ leaves T ∧
      ∀ x, eval x T = f (pin k b x) := by
  let T := freeze k b M
  obtain ⟨hT,hk⟩ := frozen_read_once k b M hn
  have hL := unary_leaves (op b) T
  refine ⟨Unary (op b) T,?_,?_,?_⟩
  · rcases hL with h | h
    · simp [h]
    · rwa [h]
  · rcases hL with h | h
    · simp [h]
    · rwa [h]
  · intro x
    rw [unary_eval,he,pin_at]
    simp [T,eval_freeze]

theorem lower_constant (k : ℕ) (f : BF) (h0 : ∀ x, f (pin k false x) = false)
    (T : Signed) (hn : (leaves T).Nodup) (hk : k ∉ leaves T)
    (he : ∀ x, eval x T = f (pin k true x)) : ∃ W : Signed, (leaves W).Nodup ∧ ∀ x, eval x W = f x := by
  refine ⟨.and (.lit k true) T,by simpa [leaves] using And.intro hk hn,?_⟩
  intro x
  cases e : x k
  · have eh : pin k false x = x := by rw [← e,pin_self]
    have efx : f x = false := eh ▸ h0 x
    simp [eval,e,efx]
  · have eh : pin k true x = x := by rw [← e,pin_self]
    simp [eval,e,he,eh]

theorem upper_constant (k : ℕ) (f : BF) (h1 : ∀ x, f (pin k true x) = true)
    (T : Signed) (hn : (leaves T).Nodup) (hk : k ∉ leaves T)
    (he : ∀ x, eval x T = f (pin k false x)) : ∃ W : Signed, (leaves W).Nodup ∧ ∀ x, eval x W = f x := by
  refine ⟨.or (.lit k true) T,by simpa [leaves] using And.intro hk hn,?_⟩
  intro x
  cases e : x k
  · have eh : pin k false x = x := by rw [← e,pin_self]
    simp [eval,e,he,eh]
  · have eh : pin k true x = x := by rw [← e,pin_self]
    have efx : f x = true := eh ▸ h1 x
    simp [eval,e,efx]

theorem mono_two_modes (k : ℕ) (M : Signed) (op : Bool → Bool → Bool)
    (hn : ((leaves M).filter (· != k)).Nodup) (f : BF) (I : Finset ℕ)
    (he : ∀ x, f x = op (x k) (eval x M)) (ha : Avoid f I) (hmono : PinMonotone f) : False := by
  have lo (h : ∀ x, f (pin k false x) = false) : False := by
    obtain ⟨T,hT,hk,hE⟩ := sliced k M op hn f he true
    obtain ⟨W,hW,ev⟩ := lower_constant k f h T hT hk hE
    exact reject_read_once W hW f I ev ha
  have up (h : ∀ x, f (pin k true x) = true) : False := by
    obtain ⟨T,hT,hk,hE⟩ := sliced k M op hn f he false
    obtain ⟨W,hW,ev⟩ := upper_constant k f h T hT hk hE
    exact reject_read_once W hW f I ev ha
  by_cases h0 : op false false = op false true
  · have hC (x : ℕ → Bool) : f (pin k false x) = op false false := by
      rw [he,pin_at]
      cases eval (pin k false x) M <;> simp [h0]
    cases e : op false false
    · exact lo (fun x => (hC x).trans e)
    · exact up (fun x => hmono k x ((hC x).trans e))
  by_cases h1 : op true false = op true true
  · have hC (x : ℕ → Bool) : f (pin k true x) = op true false := by
      rw [he,pin_at]
      cases eval (pin k true x) M <;> simp [h1]
    cases e : op true false
    · apply lo
      intro x
      by_contra hh
      have hx : f (pin k false x) = true := by cases p : f (pin k false x) <;> simp_all
      have hh' := hmono k x hx
      rw [hC,e] at hh'
      contradiction
    · exact up (fun x => (hC x).trans e)
  have hm (p u : Bool) : op p u = if op p true = true then u else !u := by
    cases p <;> cases u <;> cases e0 : op false true <;> cases e1 : op true true <;> simp_all
  by_cases h : op false true = op true true
  · have h' (p : Bool) : op p true = op false true := by cases p <;> simp [h]
    cases e : op false true
    · apply local_block f I k (neg M) (by rwa [leaves_neg]) _ ha
      intro x
      rw [eval_neg,he,hm,h',e]
      rfl
    · apply local_block f I k M hn _ ha
      intro x
      rw [he,hm,h',e]
      rfl
  · let p := op true true
    have h' (b : Bool) : op b true = true ↔ b = p := by
      cases b
      · change op false true = true ↔ false = op true true
        cases e0 : op false true <;> cases e1 : op true true
        · exact (h (e0.trans e1.symm)).elim
        · decide
        · decide
        · exact (h (e0.trans e1.symm)).elim
      · exact eq_comm
    have H (x : ℕ → Bool) : target k p M x = f x := by
      rw [he x,hm (x k) (eval x M)]
      simp only [target,h']
    obtain ⟨T,hT,ev⟩ := two_pin_exception k p M hn (fun x => by simpa only [H] using hmono k x)
    exact reject_read_once T hT f I (fun x => (ev x).trans (H x)) ha

end TwoGhostModes

namespace TwoGhostLower
open XorSliceExtrema ActualSignedTrace GhostFactor Frontier37 GhostProfile GhostCritical GhostReject
open TwoGhostShape TwoGhostCore TwoGhostModes GhostActualLower
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def AvoidTwo (f : BF) (I : Finset ℕ) : Prop :=
  ∀ k l, ∃ i ∈ I, ∃ j ∈ I, i ≠ k ∧ j ≠ k ∧ i ≠ l ∧ j ≠ l ∧ PairCritical f i j

def NoPinnedBlock (f : BF) (I : Finset ℕ) : Prop :=
  ∀ k S, S ⊆ I.erase k → 2 ≤ S.card → S ≠ I.erase k →
    ∃ p : Bool, Three (fun x => f (pin k p x)) S

theorem avoid_one {f : BF} {I : Finset ℕ} (ha : AvoidTwo f I) : Avoid f I := by
  intro k
  obtain ⟨i,hi,j,hj,hi',hj',_,_,h⟩ := ha k k
  exact ⟨i,hi,j,hj,hi',hj',h⟩

theorem root_empty {m : ℕ} {F A B : Signed} (hs : Split m F A B)
    (hF : R m F = ∅) (hA : J m A = ∅) :
    ∀ i ∈ leaves (sub F m A), i = m+1 := by
  intro i hi
  rw [sub_leaves] at hi
  rcases GhostProgram.Program.mem_replace.mp hi with h | h
  · have hm := hs.rootBound i h.1
    have hg : ¬i<m := by
      intro hL
      have h' : i ∈ R m F := List.mem_toFinset.mpr (mem_raw.mpr ⟨h.1,hL⟩)
      simp [hF] at h'
    omega
  · rcases hs.middleBound i h.2 with hL | hE
    · have h' : i ∈ J m A := List.mem_toFinset.mpr (mem_raw.mpr ⟨h.2,hL⟩)
      simp [hA] at h'
    · exact hE

theorem mid_raw_filter (m k : ℕ) (L V : List ℕ)
    (hL : ∀ i ∈ L, (i<m ∧ i≠k) ∨ i=m+1)
    (hV : ∀ i ∈ V, i=k) :
    ((replace L (m+1) V).filter (· != k)) = L.filter (· < m) := by
  have eV : V.filter (· != k) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro i hi
    simp [hV i hi]
  induction L with
  | nil => rfl
  | cons a L ih =>
    have hT := ih (fun i h => hL i (List.mem_cons_of_mem _ h))
    change (((if a=m+1 then V else [a]) ++ replace L (m+1) V).filter (· != k)) = _
    rw [List.filter_append,hT]
    rcases hL a List.mem_cons_self with ⟨hle,hne⟩ | rfl
    · simp [show a ≠ m+1 by omega, hle,hne]
    · simp [eV]

theorem outer_with_selector {m k : ℕ} {F A B : Signed} (hs : Split m F A B)
    (hk : k ∉ J m A) (hB : K B ⊆ {k}) (hR : R m F = ∅) :
    ∃ M : Signed, ∃ op : Bool → Bool → Bool,
      ((leaves M).filter (· != k)).Nodup ∧
      ∀ x, interpret m F A B x = op (x k) (eval x M) := by
  let M := sub A (m+1) B
  let op (p u : Bool) := eval (pin m u (pin (m+1) (eval (fun _ => p) B) (fun _ => false))) F
  have hJ : ((leaves M).filter (· != k)) = rawLeaves m A := by
    dsimp [M]
    rw [sub_leaves]
    apply mid_raw_filter
    · intro i hi
      rcases hs.middleBound i hi with h | h
      · left
        exact ⟨h,fun e => hk (List.mem_toFinset.mpr (mem_raw.mpr ⟨e ▸ hi, e ▸ h⟩))⟩
      · exact Or.inr h
    · exact fun i hi => Finset.mem_singleton.mp (hB (List.mem_toFinset.mpr hi))
  refine ⟨M,op, hJ.symm ▸ (List.nodup_append.mp (List.nodup_append.mp hs.unique).1).2.1,?_⟩
  intro x
  have hB' : eval x B = eval (fun _ => x k) B := by
    apply agrees
    intro i hi
    rw [Finset.mem_singleton.mp (hB (List.mem_toFinset.mpr hi))]
  simp only [interpret,op,M,sub_eval,← hB']
  apply top_same hs
  intro i hi
  simp [hR] at hi

theorem reject {m : ℕ} {F A B : Signed} (hs : Split m F A B) (f : BF) (I : Finset ℕ)
    (hI : ∀ i ∈ I, i<m) (hc : R m F ∪ J m A ∪ K B = I)
    (he : ∀ x, eval x (sub (sub F m A) (m+1) B) = f x)
    (ha : AvoidTwo f I) (hb : NoBlock f I) (hp : NoPinnedBlock f I)
    (hm : PinMonotone f) : False := by
  have hEq : interpret m F A B = f := funext (fun x => (interp m F A B x).symm.trans (he x))
  have hK : K B ⊆ I := by rw [← hc]; exact Finset.subset_union_right
  have hJ : J m A ⊆ I := by
    rw [← hc]; exact Finset.subset_union_right.trans Finset.subset_union_left
  have hR : R m F ⊆ I := by
    rw [← hc]; exact Finset.subset_union_left.trans Finset.subset_union_left
  by_cases hall : K B = I
  · have hF0 : R m F = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro i hi
      exact Finset.disjoint_left.mp (separate_RK hs) hi (hall ▸ hR hi)
    have hA0 : J m A = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro i hi
      exact Finset.disjoint_left.mp (separate_JK hs) hi (hall ▸ hJ hi)
    obtain ⟨T,hT,hE⟩ := one_bit_outer (sub F m A) B (m+1)
      (List.nodup_append.mp hs.unique).2.1 (root_empty hs hF0 hA0)
    exact reject_read_once T hT f I (fun x => (hE x).trans (he x)) (avoid_one ha)
  by_cases hl : 2 ≤ (K B).card
  · have h := hb (K B) hK hl hall
    exact inner_no_three hs (hEq.symm ▸ h)
  have hk : ∃ k : ℕ, K B ⊆ {k} ∧ (k ∉ I ∨ k ∈ K B) := by
    by_cases h : K B = ∅
    · exact ⟨m,by simp [h],Or.inl (fun e => lt_irrefl _ (hI _ e))⟩
    · obtain ⟨k,hk⟩ := Finset.card_le_one_iff_subset_singleton.mp (by omega : (K B).card≤1)
      obtain ⟨i,hi⟩ := Finset.nonempty_iff_ne_empty.mpr h
      have e : i=k := Finset.mem_singleton.mp (hk hi)
      exact ⟨k,hk,Or.inr (e ▸ hi)⟩
  obtain ⟨k,hk,hsel⟩ := hk
  have hnJ : k ∉ J m A := by
    rcases hsel with H | H
    · exact fun h => H (hJ h)
    · exact fun h => Finset.disjoint_left.mp (separate_JK hs) h H
  have hnR : k ∉ R m F := by
    rcases hsel with H | H
    · exact fun h => H (hR h)
    · exact fun h => Finset.disjoint_left.mp (separate_RK hs) h H
  by_cases hsmall : (J m A).card ≤ 1
  · obtain ⟨l,hl⟩ := Finset.card_le_one_iff_subset_singleton.mp hsmall
    obtain ⟨i,hi,j,hj,hik,hjk,hil,hjl,hneq,x,y,hx,hy,fi,fj⟩ := ha k l
    have qi := local_count hs (hI _ hi) (fun z => hil (Finset.mem_singleton.mp (hl z)))
      (fun z => hik (Finset.mem_singleton.mp (hk z)))
    have qj := local_count hs (hI _ hj) (fun z => hjl (Finset.mem_singleton.mp (hl z)))
      (fun z => hjk (Finset.mem_singleton.mp (hk z)))
    exact no_two_flips_local _ x y i j hneq qi qj (by rwa [he]) (by rwa [he])
      (by simpa only [Flip,he] using fi) (by simpa only [Flip,he] using fj)
  have hJE : J m A ⊆ I.erase k := fun i h => Finset.mem_erase.mpr ⟨fun e => hnJ (e ▸ h),hJ h⟩
  by_cases hE : J m A = I.erase k
  · have hR0 : R m F = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro i hi
      have hin : i ∈ I.erase k := Finset.mem_erase.mpr ⟨fun e => hnR (e ▸ hi),hR hi⟩
      exact Finset.disjoint_left.mp (separate_RJ hs) hi (hE ▸ hin)
    obtain ⟨M,op,hN,hSem⟩ := outer_with_selector hs hnJ hk hR0
    exact mono_two_modes k M op hN f I (fun x => hEq ▸ hSem x) (avoid_one ha) hm
  · obtain ⟨p,h⟩ := hp k (J m A) hJE (by omega) hE
    exact mid_no_three_pinned hs hnJ hk p (hEq.symm ▸ h)

theorem lower {n : ℕ} (f : (Fin n → Bool) → Bool) (C : Circuit) (hC : FanInTwo C)
    (he : ∀ x, C.eval (List.ofFn x) = f x)
    (dep : ∀ i : Fin n, ∃ z, f (Function.update z i (!z i)) ≠ f z)
    (ha : AvoidTwo (lift f) (Finset.range n))
    (hb : NoBlock (lift f) (Finset.range n))
    (hp : NoPinnedBlock (lift f) (Finset.range n))
    (hm : PinMonotone (lift f)) : n+2 ≤ weightSum C.gates := by
  by_contra e
  obtain ⟨m,F,A,B,hm',hs,hc,_,he'⟩ := circuit_split C hC (by omega) f he dep
  rw [cover] at hc
  exact reject hs (lift f) (Finset.range n) (fun i hi => lt_of_lt_of_le (Finset.mem_range.mp hi) hm')
    hc he' ha hb hp hm

end TwoGhostLower

namespace TwoGhostFinite
open XorSliceExtrema ActualSignedTrace GhostProfile GhostReject GhostActualLower GhostFinite TwoGhostCore TwoGhostModes TwoGhostLower
open Finset PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

variable {n : ℕ}

def FinAvoidTwo (f : FF n) : Prop :=
  ∀ k l : Fin n, ∃ i j : Fin n, i ≠ k ∧ j ≠ k ∧ i ≠ l ∧ j ≠ l ∧ FinPair f i j

def FinPinned (f : FF n) : Prop :=
  ∀ k : Fin n, ∀ S : Finset (Fin n), S ⊆ univ.erase k → 2 ≤ S.card →
    S ≠ univ.erase k → ∃ p : Bool, ∃ a b c : Fin n → Bool,
      FinDifferent (fun x => f (Function.update x k p)) S a b ∧
      FinDifferent (fun x => f (Function.update x k p)) S a c ∧
      FinDifferent (fun x => f (Function.update x k p)) S b c

def FinPinMonotone (f : FF n) : Prop :=
  ∀ k : Fin n, ∀ x, f (Function.update x k false) = true → f (Function.update x k true) = true

theorem as_fin (n : ℕ) (hn : 0<n) (k : ℕ) : ∃ p : Fin n, k<n → p.val=k := by
  by_cases h : k<n
  · exact ⟨⟨k,h⟩,fun _ => rfl⟩
  · exact ⟨⟨0,hn⟩,fun h' => (h h').elim⟩

theorem lift_two (hn : 0<n) (f : FF n) (h : FinAvoidTwo f) :
    AvoidTwo (lift f) (range n) := by
  intro k l
  obtain ⟨p,hp⟩ := as_fin n hn k
  obtain ⟨q,hq⟩ := as_fin n hn l
  obtain ⟨i,j,hik,hjk,hil,hjl,hp'⟩ := h p q
  have H (a b : Fin n) (c : ℕ) (e : c<n → b.val=c) (hne : a ≠ b) : a.val ≠ c := by
    intro hh
    apply hne
    exact Fin.val_injective (hh.trans (e (hh ▸ a.isLt)).symm)
  exact ⟨i.val,mem_range.mpr i.isLt,j.val,mem_range.mpr j.isLt,
    H i p k hp hik,H j p k hp hjk,H i q l hq hil,H j q l hq hjl,lift_pair f i j hp'⟩

theorem lift_pin_in (f : FF n) (k : Fin n) (p : Bool) (x : ℕ → Bool) :
    lift f (pin k.val p x) = lift (fun z => f (Function.update z k p)) x := by
  unfold lift
  congr 1
  funext i
  by_cases h : i = k
  · subst i; simp [pin]
  · have e : i.val ≠ k.val := fun e => h (Fin.val_injective e)
    simp [pin,e,Function.update_of_ne h]

theorem lift_pin_out (f : FF n) (k : ℕ) (hk : ¬k<n) (p : Bool) (x : ℕ → Bool) :
    lift f (pin k p x) = lift f x := by
  unfold lift
  congr 1
  funext i
  have e : i.val ≠ k := fun e => hk (e ▸ i.isLt)
  simp [pin,e]

theorem lift_mono (f : FF n) (h : FinPinMonotone f) : PinMonotone (lift f) := by
  intro k x hx
  by_cases hk : k<n
  · let i : Fin n := ⟨k,hk⟩
    change lift f (pin i.val true x) = true
    change lift f (pin i.val false x) = true at hx
    rw [lift_pin_in] at hx ⊢
    exact h i (fun a => x a.val) hx
  · rwa [lift_pin_out f k hk] at hx ⊢

theorem lift_pinned (f : FF n) (h : FinPinned f) (hN : FinNoBlock f) :
    NoPinnedBlock (lift f) (range n) := by
  intro k S hS hC hNe
  by_cases hk : k<n
  · let i : Fin n := ⟨k,hk⟩
    let T : Finset (Fin n) := univ.filter (fun j => j.val ∈ S)
    have eMap : T.map Fin.valEmbedding = S := by
      ext j
      constructor
      · intro hh
        obtain ⟨p,hp,rfl⟩ := mem_map.mp hh
        exact (mem_filter.mp hp).2
      · intro hj
        exact mem_map.mpr ⟨⟨j,mem_range.mp (mem_erase.mp (hS hj)).2⟩,mem_filter.mpr ⟨mem_univ _,hj⟩,rfl⟩
    have ha : T ⊆ univ.erase i := by
      intro j hj
      refine mem_erase.mpr ⟨?_,mem_univ _⟩
      intro e
      subst j
      exact (mem_erase.mp (hS (mem_filter.mp hj).2)).1 rfl
    have ep : ((univ : Finset (Fin n)).erase i).map Fin.valEmbedding = (range n).erase k := by
      ext j
      constructor
      · intro hh
        obtain ⟨u,hu,rfl⟩ := mem_map.mp hh
        exact mem_erase.mpr ⟨fun e => (mem_erase.mp hu).1 (Fin.val_injective e),mem_range.mpr u.isLt⟩
      · intro hj
        obtain ⟨hne,hlt⟩ := mem_erase.mp hj
        refine mem_map.mpr ⟨⟨j,mem_range.mp hlt⟩,mem_erase.mpr ⟨?_,mem_univ _⟩,rfl⟩
        exact fun e => hne (congrArg Fin.val e)
    have ht : 2 ≤ T.card := by rwa [← eMap,card_map] at hC
    have hnu : T ≠ univ.erase i := fun e => hNe (by rw [← eMap,e,ep])
    obtain ⟨p,a,b,c,hab,hac,hbc⟩ := h i T ha ht hnu
    have H (w z : Fin n → Bool) : lift f (pin k p (splice S (base w) (base z))) =
        f (Function.update (blend T w z) i p) := by
      change lift f (pin i.val p _) = _
      rw [lift_pin_in]
      unfold lift
      congr 2
      funext j
      have hj : j ∈ T ↔ j.val ∈ S := by simp [T]
      change (if j.val ∈ S then v (List.ofFn w) j.val else v (List.ofFn z) j.val) = _
      simp [v_fin,blend,hj]
    have transfer (w v : Fin n → Bool) (hd : FinDifferent (fun x => f (Function.update x i p)) T w v) :
        differ (fun x => lift f (pin k p x)) S (base w) (base v) := by
      obtain ⟨z,hz⟩ := hd
      exact ⟨base z,by simpa only [H] using hz⟩
    exact ⟨p,base a,base b,base c,transfer a b hab,transfer a c hac,transfer b c hbc⟩
  · have e : (range n).erase k = range n := erase_eq_of_notMem (by simpa [mem_range] using hk)
    rw [e] at hS hNe
    exact ⟨false,by simpa only [Three,differ,lift_pin_out f k hk] using lift_blocks f hN S hS hC hNe⟩

theorem finite_lower (hn : 0<n) (f : FF n) (C : Circuit) (hC : FanInTwo C)
    (he : ∀ x, C.eval (List.ofFn x) = f x)
    (dep : ∀ i : Fin n, ∃ z, f (Function.update z i (!z i)) ≠ f z)
    (ha : FinAvoidTwo f) (hb : FinNoBlock f) (hp : FinPinned f) (hm : FinPinMonotone f) :
    n+2 ≤ weightSum C.gates :=
  lower f C hC he dep (lift_two hn f ha) (lift_blocks f hb) (lift_pinned f hp hb) (lift_mono f hm)

end TwoGhostFinite

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

theorem cost_le (G : List Gate) : ActualSignedTrace.weightSum G ≤ G.length := by
  induction G with
  | nil => decide
  | cons g gs ih =>
    have hw : ActualSignedTrace.weight g ≤ 1 := by cases e : g.op <;> simp [ActualSignedTrace.weight,e]
    simp only [ActualSignedTrace.weightSum,List.map_cons,List.sum_cons,List.length_cons] at ih ⊢
    omega

theorem cost_lt (G : List Gate) (hn : ∃ g ∈ G, g.op = .not) : ActualSignedTrace.weightSum G + 1 ≤ G.length := by
  induction G with
  | nil => simp at hn
  | cons g gs ih =>
    obtain ⟨a,ha,h⟩ := hn
    rcases List.mem_cons.mp ha with rfl | hm
    · have eq : ActualSignedTrace.weight a = 0 := by simp [ActualSignedTrace.weight,h]
      have hh := cost_le gs
      simp only [ActualSignedTrace.weightSum,List.map_cons,List.sum_cons,List.length_cons] at hh ⊢
      omega
    · have hr := ih ⟨a,hm,h⟩
      have hw : ActualSignedTrace.weight g ≤ 1 := by cases e : g.op <;> simp [ActualSignedTrace.weight,e]
      simp only [ActualSignedTrace.weightSum,List.map_cons,List.sum_cons,List.length_cons] at hr ⊢
      omega

open scoped BigOperators
def target (x : Fin 6 → Bool) : Bool := Nat.testBit (3901284352 * 2^32 + 3766484992) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)

def atRow (v : ℕ) (i : Fin 6) : Bool := v.testBit i.val

theorem dependent : ∀ i : Fin 6, ∃ x : Fin 6 → Bool,
    target (Function.update x i (!x i)) ≠ target x := by
  intro i
  fin_cases i
  · exact ⟨atRow 22,by decide⟩
  · exact ⟨atRow 21,by decide⟩
  · exact ⟨atRow 19,by decide⟩
  · exact ⟨atRow 21,by decide⟩
  · exact ⟨atRow 7,by decide⟩
  · exact ⟨atRow 13,by decide⟩

def witnessGates : List Gate := [⟨.and,[4, 2]⟩,⟨.or,[5, 6]⟩,⟨.or,[1, 0]⟩,⟨.and,[3, 2]⟩,⟨.and,[1, 0]⟩,⟨.and,[4, 10]⟩,⟨.or,[9, 11]⟩,⟨.and,[8, 12]⟩,⟨.and,[7, 13]⟩]

theorem witnessOrder : ∀ g ∈ witnessGates,
    (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2 := by
  simp [witnessGates]

set_option maxHeartbeats 1500000 in
theorem witnessTruth : ∀ x : Fin 6 → Bool,
    Circuit.eval ⟨witnessGates,14⟩ (List.ofFn x) = target x := by decide

open Finset GhostFinite

theorem avoids : ∀ k : Fin 6, ∃ i j : Fin 6, i ≠ k ∧ j ≠ k ∧ FinPair target i j := by
  intro k
  fin_cases k
  · exact ⟨4, 5, by decide, by decide, by decide, atRow 51, atRow 13,
      by decide, by decide, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩⟩
  · exact ⟨4, 5, by decide, by decide, by decide, atRow 51, atRow 13,
      by decide, by decide, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩⟩
  · exact ⟨4, 5, by decide, by decide, by decide, atRow 51, atRow 13,
      by decide, by decide, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩⟩
  · exact ⟨4, 5, by decide, by decide, by decide, atRow 51, atRow 13,
      by decide, by decide, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩⟩
  · exact ⟨2, 5, by decide, by decide, by decide, atRow 45, atRow 19,
      by decide, by decide, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩⟩
  · exact ⟨1, 3, by decide, by decide, by decide, atRow 30, atRow 21,
      by decide, by decide, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩⟩

abbrev CutCertificate := Finset (Fin 6) × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ

def cutCertificates : List CutCertificate := [
  ({0, 1}, 0, 1, 3, 28, 20, 20),
  ({0, 2}, 0, 1, 4, 50, 26, 26),
  ({1, 2}, 0, 2, 4, 49, 25, 25),
  ({0, 1, 2}, 0, 3, 5, 48, 24, 24),
  ({0, 3}, 0, 1, 8, 22, 22, 38),
  ({1, 3}, 0, 2, 8, 21, 21, 37),
  ({0, 1, 3}, 0, 3, 9, 20, 20, 36),
  ({2, 3}, 0, 4, 12, 19, 17, 17),
  ({0, 2, 3}, 0, 1, 5, 50, 18, 18),
  ({1, 2, 3}, 0, 2, 6, 49, 17, 17),
  ({0, 1, 2, 3}, 0, 3, 7, 48, 16, 16),
  ({0, 4}, 0, 1, 16, 44, 14, 14),
  ({1, 4}, 0, 2, 16, 44, 13, 13),
  ({0, 1, 4}, 0, 1, 17, 44, 12, 12),
  ({2, 4}, 0, 4, 16, 41, 35, 35),
  ({0, 2, 4}, 0, 4, 5, 42, 40, 40),
  ({1, 2, 4}, 0, 4, 6, 41, 40, 40),
  ({0, 1, 2, 4}, 0, 5, 19, 40, 32, 32),
  ({3, 4}, 0, 8, 16, 37, 7, 7),
  ({0, 3, 4}, 0, 8, 9, 38, 36, 36),
  ({1, 3, 4}, 0, 8, 10, 37, 36, 36),
  ({0, 1, 3, 4}, 0, 9, 19, 36, 4, 4),
  ({2, 3, 4}, 0, 12, 16, 33, 35, 33),
  ({0, 2, 3, 4}, 0, 12, 13, 34, 32, 32),
  ({1, 2, 3, 4}, 0, 12, 14, 33, 32, 32),
  ({0, 1, 2, 3, 4}, 0, 13, 23, 32, 0, 0),
  ({0, 5}, 0, 1, 32, 22, 14, 14),
  ({1, 5}, 0, 2, 32, 21, 13, 13),
  ({0, 1, 5}, 0, 1, 3, 28, 20, 20),
  ({2, 5}, 0, 4, 32, 19, 19, 25),
  ({0, 2, 5}, 0, 4, 5, 26, 18, 18),
  ({1, 2, 5}, 0, 4, 6, 25, 17, 17),
  ({0, 1, 2, 5}, 0, 5, 7, 24, 16, 16),
  ({3, 5}, 0, 8, 32, 21, 19, 19),
  ({0, 3, 5}, 0, 1, 9, 22, 20, 20),
  ({1, 3, 5}, 0, 2, 10, 21, 20, 20),
  ({0, 1, 3, 5}, 0, 3, 35, 20, 16, 16),
  ({2, 3, 5}, 0, 4, 12, 19, 17, 17),
  ({0, 2, 3, 5}, 0, 5, 13, 18, 16, 16),
  ({1, 2, 3, 5}, 0, 6, 14, 17, 16, 16),
  ({0, 1, 2, 3, 5}, 0, 7, 45, 16, 0, 0),
  ({4, 5}, 0, 16, 32, 7, 13, 7),
  ({0, 4, 5}, 0, 16, 17, 14, 6, 6),
  ({1, 4, 5}, 0, 16, 18, 13, 5, 5),
  ({0, 1, 4, 5}, 0, 17, 19, 12, 4, 4),
  ({2, 4, 5}, 0, 20, 36, 3, 9, 3),
  ({0, 2, 4, 5}, 0, 20, 21, 10, 2, 2),
  ({1, 2, 4, 5}, 0, 20, 22, 9, 1, 1),
  ({0, 1, 2, 4, 5}, 0, 21, 23, 8, 0, 0),
  ({3, 4, 5}, 0, 16, 24, 7, 5, 5),
  ({0, 3, 4, 5}, 0, 17, 25, 6, 4, 4),
  ({1, 3, 4, 5}, 0, 18, 26, 5, 4, 4),
  ({0, 1, 3, 4, 5}, 0, 19, 51, 4, 0, 0),
  ({2, 3, 4, 5}, 0, 20, 28, 3, 1, 1),
  ({0, 2, 3, 4, 5}, 0, 21, 29, 2, 0, 0),
  ({1, 2, 3, 4, 5}, 0, 22, 30, 1, 0, 0)]

def validCut (v : CutCertificate) : Bool :=
  let (S,a,b,c,d,e,f) := v
  (target (blend S (atRow a) (atRow d)) != target (blend S (atRow b) (atRow d))) &&
  (target (blend S (atRow a) (atRow e)) != target (blend S (atRow c) (atRow e))) &&
  (target (blend S (atRow b) (atRow f)) != target (blend S (atRow c) (atRow f)))

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 16000 in
theorem cut_coverage : (((Finset.univ : Finset (Fin 6)).powerset).filter
    (fun S => 2 ≤ S.card ∧ S ≠ Finset.univ)) ⊆
    (cutCertificates.map (fun v => v.1)).toFinset := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 16000 in
theorem cut_validation : cutCertificates.all validCut = true := by decide +kernel

theorem noBlocks : FinNoBlock target := by
  intro S hs hu
  have hm : S ∈ ((Finset.univ : Finset (Fin 6)).powerset).filter
      (fun S => 2 ≤ S.card ∧ S ≠ Finset.univ) :=
    mem_filter.mpr ⟨mem_powerset.mpr (subset_univ S), hs, hu⟩
  obtain ⟨⟨T,a,b,c,d,e,f⟩,hV,he⟩ :=
    List.mem_map.mp (List.mem_toFinset.mp (cut_coverage hm))
  simp only at he
  subst T
  have hv := List.all_eq_true.mp cut_validation _ hV
  simp only [validCut, Bool.and_eq_true, bne_iff_ne] at hv
  exact ⟨atRow a,atRow b,atRow c,⟨atRow d,hv.1.1⟩,⟨atRow e,hv.1.2⟩,⟨atRow f,hv.2⟩⟩
open TwoGhostFinite

theorem avoidsTwo : FinAvoidTwo target := by
  intro k l
  fin_cases k <;> fin_cases l
  · exact ⟨4, 5, by decide, by decide, by decide, by decide, by decide, atRow 51, atRow 13,
      by decide, by decide, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩⟩
  · exact ⟨4, 5, by decide, by decide, by decide, by decide, by decide, atRow 51, atRow 13,
      by decide, by decide, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩⟩
  · exact ⟨4, 5, by decide, by decide, by decide, by decide, by decide, atRow 51, atRow 13,
      by decide, by decide, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩⟩
  · exact ⟨4, 5, by decide, by decide, by decide, by decide, by decide, atRow 51, atRow 13,
      by decide, by decide, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩⟩
  · exact ⟨2, 5, by decide, by decide, by decide, by decide, by decide, atRow 45, atRow 19,
      by decide, by decide, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩⟩
  · exact ⟨1, 3, by decide, by decide, by decide, by decide, by decide, atRow 30, atRow 21,
      by decide, by decide, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩⟩
  · exact ⟨4, 5, by decide, by decide, by decide, by decide, by decide, atRow 51, atRow 13,
      by decide, by decide, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩⟩
  · exact ⟨4, 5, by decide, by decide, by decide, by decide, by decide, atRow 51, atRow 13,
      by decide, by decide, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩⟩
  · exact ⟨4, 5, by decide, by decide, by decide, by decide, by decide, atRow 51, atRow 13,
      by decide, by decide, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩⟩
  · exact ⟨4, 5, by decide, by decide, by decide, by decide, by decide, atRow 51, atRow 13,
      by decide, by decide, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩⟩
  · exact ⟨2, 5, by decide, by decide, by decide, by decide, by decide, atRow 45, atRow 19,
      by decide, by decide, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩⟩
  · exact ⟨0, 3, by decide, by decide, by decide, by decide, by decide, atRow 29, atRow 22,
      by decide, by decide, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩⟩
  · exact ⟨4, 5, by decide, by decide, by decide, by decide, by decide, atRow 51, atRow 13,
      by decide, by decide, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩⟩
  · exact ⟨4, 5, by decide, by decide, by decide, by decide, by decide, atRow 51, atRow 13,
      by decide, by decide, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩⟩
  · exact ⟨4, 5, by decide, by decide, by decide, by decide, by decide, atRow 51, atRow 13,
      by decide, by decide, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩⟩
  · exact ⟨4, 5, by decide, by decide, by decide, by decide, by decide, atRow 51, atRow 13,
      by decide, by decide, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩⟩
  · exact ⟨1, 3, by decide, by decide, by decide, by decide, by decide, atRow 30, atRow 21,
      by decide, by decide, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩⟩
  · exact ⟨1, 3, by decide, by decide, by decide, by decide, by decide, atRow 30, atRow 21,
      by decide, by decide, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩⟩
  · exact ⟨4, 5, by decide, by decide, by decide, by decide, by decide, atRow 51, atRow 13,
      by decide, by decide, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩⟩
  · exact ⟨4, 5, by decide, by decide, by decide, by decide, by decide, atRow 51, atRow 13,
      by decide, by decide, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩⟩
  · exact ⟨4, 5, by decide, by decide, by decide, by decide, by decide, atRow 51, atRow 13,
      by decide, by decide, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩⟩
  · exact ⟨4, 5, by decide, by decide, by decide, by decide, by decide, atRow 51, atRow 13,
      by decide, by decide, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩⟩
  · exact ⟨2, 5, by decide, by decide, by decide, by decide, by decide, atRow 45, atRow 19,
      by decide, by decide, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩⟩
  · exact ⟨0, 1, by decide, by decide, by decide, by decide, by decide, atRow 23, atRow 28,
      by decide, by decide, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩⟩
  · exact ⟨2, 5, by decide, by decide, by decide, by decide, by decide, atRow 45, atRow 19,
      by decide, by decide, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩⟩
  · exact ⟨2, 5, by decide, by decide, by decide, by decide, by decide, atRow 45, atRow 19,
      by decide, by decide, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩⟩
  · exact ⟨1, 3, by decide, by decide, by decide, by decide, by decide, atRow 30, atRow 21,
      by decide, by decide, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩⟩
  · exact ⟨2, 5, by decide, by decide, by decide, by decide, by decide, atRow 45, atRow 19,
      by decide, by decide, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩⟩
  · exact ⟨2, 5, by decide, by decide, by decide, by decide, by decide, atRow 45, atRow 19,
      by decide, by decide, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩⟩
  · exact ⟨1, 3, by decide, by decide, by decide, by decide, by decide, atRow 30, atRow 21,
      by decide, by decide, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩⟩
  · exact ⟨1, 3, by decide, by decide, by decide, by decide, by decide, atRow 30, atRow 21,
      by decide, by decide, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩⟩
  · exact ⟨0, 3, by decide, by decide, by decide, by decide, by decide, atRow 29, atRow 22,
      by decide, by decide, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩⟩
  · exact ⟨1, 3, by decide, by decide, by decide, by decide, by decide, atRow 30, atRow 21,
      by decide, by decide, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩⟩
  · exact ⟨0, 1, by decide, by decide, by decide, by decide, by decide, atRow 23, atRow 28,
      by decide, by decide, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩⟩
  · exact ⟨1, 3, by decide, by decide, by decide, by decide, by decide, atRow 30, atRow 21,
      by decide, by decide, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩⟩
  · exact ⟨1, 3, by decide, by decide, by decide, by decide, by decide, atRow 30, atRow 21,
      by decide, by decide, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩⟩

def pinCertificates : Fin 6 → List (CutCertificate × Bool)
  | 0 => [
    (({1, 2}, 0, 2, 4, 48, 24, 24), true),
    (({1, 3}, 0, 2, 8, 20, 20, 36), true),
    (({1, 4}, 0, 2, 18, 44, 12, 12), false),
    (({1, 5}, 0, 2, 34, 28, 12, 12), false),
    (({2, 3}, 0, 4, 12, 18, 16, 16), true),
    (({2, 4}, 0, 4, 20, 42, 10, 10), false),
    (({2, 5}, 0, 4, 36, 26, 10, 10), false),
    (({3, 4}, 0, 8, 24, 38, 6, 6), false),
    (({3, 5}, 0, 8, 40, 22, 6, 6), false),
    (({4, 5}, 0, 16, 32, 6, 12, 6), true),
    (({1, 2, 3}, 0, 2, 6, 48, 16, 16), true),
    (({1, 2, 4}, 0, 6, 22, 40, 8, 8), false),
    (({1, 2, 5}, 0, 6, 38, 24, 8, 8), false),
    (({1, 3, 4}, 0, 10, 26, 36, 4, 4), false),
    (({1, 3, 5}, 0, 10, 42, 20, 4, 4), false),
    (({1, 4, 5}, 0, 16, 18, 12, 4, 4), true),
    (({2, 3, 4}, 0, 12, 28, 34, 2, 2), false),
    (({2, 3, 5}, 0, 12, 44, 18, 2, 2), false),
    (({2, 4, 5}, 0, 20, 36, 2, 8, 2), true),
    (({3, 4, 5}, 0, 16, 24, 6, 4, 4), true),
    (({1, 2, 3, 4}, 0, 14, 30, 32, 0, 0), false),
    (({1, 2, 3, 5}, 0, 14, 46, 16, 0, 0), false),
    (({1, 2, 4, 5}, 0, 20, 22, 8, 0, 0), true),
    (({1, 3, 4, 5}, 0, 18, 50, 4, 0, 0), true),
    (({2, 3, 4, 5}, 0, 20, 28, 2, 0, 0), true)]
  | 1 => [
    (({0, 2}, 0, 1, 4, 48, 24, 24), true),
    (({0, 3}, 0, 1, 8, 20, 20, 36), true),
    (({0, 4}, 0, 1, 17, 44, 12, 12), false),
    (({0, 5}, 0, 1, 33, 28, 12, 12), false),
    (({2, 3}, 0, 4, 12, 17, 16, 16), true),
    (({2, 4}, 0, 4, 20, 41, 9, 9), false),
    (({2, 5}, 0, 4, 36, 25, 9, 9), false),
    (({3, 4}, 0, 8, 24, 37, 5, 5), false),
    (({3, 5}, 0, 8, 40, 21, 5, 5), false),
    (({4, 5}, 0, 16, 32, 5, 12, 5), true),
    (({0, 2, 3}, 0, 1, 5, 48, 16, 16), true),
    (({0, 2, 4}, 0, 5, 21, 40, 8, 8), false),
    (({0, 2, 5}, 0, 5, 37, 24, 8, 8), false),
    (({0, 3, 4}, 0, 9, 25, 36, 4, 4), false),
    (({0, 3, 5}, 0, 9, 41, 20, 4, 4), false),
    (({0, 4, 5}, 0, 16, 17, 12, 4, 4), true),
    (({2, 3, 4}, 0, 12, 28, 33, 1, 1), false),
    (({2, 3, 5}, 0, 12, 44, 17, 1, 1), false),
    (({2, 4, 5}, 0, 20, 36, 1, 8, 1), true),
    (({3, 4, 5}, 0, 16, 24, 5, 4, 4), true),
    (({0, 2, 3, 4}, 0, 13, 29, 32, 0, 0), false),
    (({0, 2, 3, 5}, 0, 13, 45, 16, 0, 0), false),
    (({0, 2, 4, 5}, 0, 20, 21, 8, 0, 0), true),
    (({0, 3, 4, 5}, 0, 17, 49, 4, 0, 0), true),
    (({2, 3, 4, 5}, 0, 20, 28, 1, 0, 0), true)]
  | 2 => [
    (({0, 1}, 0, 1, 3, 24, 16, 16), true),
    (({0, 3}, 0, 1, 8, 18, 18, 34), true),
    (({0, 4}, 0, 1, 16, 40, 10, 10), true),
    (({0, 5}, 0, 1, 32, 18, 10, 10), true),
    (({1, 3}, 0, 2, 8, 17, 17, 33), true),
    (({1, 4}, 0, 2, 16, 40, 9, 9), true),
    (({1, 5}, 0, 2, 32, 17, 9, 9), true),
    (({3, 4}, 0, 8, 16, 33, 3, 3), true),
    (({3, 5}, 0, 8, 40, 17, 1, 1), true),
    (({4, 5}, 0, 16, 32, 3, 9, 3), true),
    (({0, 1, 3}, 0, 3, 9, 16, 16, 32), true),
    (({0, 1, 4}, 0, 1, 17, 40, 8, 8), true),
    (({0, 1, 5}, 0, 1, 3, 24, 16, 16), true),
    (({0, 3, 4}, 0, 8, 9, 34, 32, 32), true),
    (({0, 3, 5}, 0, 1, 9, 18, 16, 16), true),
    (({0, 4, 5}, 0, 16, 17, 10, 2, 2), true),
    (({1, 3, 4}, 0, 8, 10, 33, 32, 32), true),
    (({1, 3, 5}, 0, 2, 10, 17, 16, 16), true),
    (({1, 4, 5}, 0, 16, 18, 9, 1, 1), true),
    (({3, 4, 5}, 0, 16, 24, 3, 1, 1), true),
    (({0, 1, 3, 4}, 0, 9, 19, 32, 0, 0), true),
    (({0, 1, 3, 5}, 0, 3, 41, 16, 0, 0), true),
    (({0, 1, 4, 5}, 0, 17, 19, 8, 0, 0), true),
    (({0, 3, 4, 5}, 0, 17, 25, 2, 0, 0), true),
    (({1, 3, 4, 5}, 0, 18, 26, 1, 0, 0), true)]
  | 3 => [
    (({0, 1}, 0, 1, 3, 20, 20, 48), true),
    (({0, 2}, 0, 1, 5, 50, 18, 18), false),
    (({0, 4}, 0, 1, 16, 36, 6, 6), true),
    (({0, 5}, 0, 1, 33, 22, 18, 18), false),
    (({1, 2}, 0, 2, 6, 49, 17, 17), false),
    (({1, 4}, 0, 2, 16, 36, 5, 5), true),
    (({1, 5}, 0, 2, 34, 21, 17, 17), false),
    (({2, 4}, 0, 16, 20, 35, 3, 3), false),
    (({2, 5}, 0, 4, 32, 17, 19, 17), true),
    (({4, 5}, 0, 16, 48, 7, 3, 3), false),
    (({0, 1, 2}, 0, 3, 7, 48, 16, 16), false),
    (({0, 1, 4}, 0, 1, 17, 36, 4, 4), true),
    (({0, 1, 5}, 0, 3, 35, 20, 16, 16), false),
    (({0, 2, 4}, 0, 17, 21, 34, 2, 2), false),
    (({0, 2, 5}, 0, 4, 5, 18, 16, 16), true),
    (({0, 4, 5}, 0, 17, 49, 6, 2, 2), false),
    (({1, 2, 4}, 0, 18, 22, 33, 1, 1), false),
    (({1, 2, 5}, 0, 4, 6, 17, 16, 16), true),
    (({1, 4, 5}, 0, 18, 50, 5, 1, 1), false),
    (({2, 4, 5}, 0, 20, 48, 1, 3, 1), true),
    (({0, 1, 2, 4}, 0, 19, 23, 32, 0, 0), false),
    (({0, 1, 2, 5}, 0, 5, 37, 16, 0, 0), true),
    (({0, 1, 4, 5}, 0, 19, 51, 4, 0, 0), false),
    (({0, 2, 4, 5}, 0, 20, 21, 2, 0, 0), true),
    (({1, 2, 4, 5}, 0, 20, 22, 1, 0, 0), true)]
  | 4 => [
    (({0, 1}, 0, 1, 3, 12, 4, 4), true),
    (({0, 2}, 0, 4, 5, 42, 40, 40), false),
    (({0, 3}, 0, 8, 9, 38, 36, 36), false),
    (({0, 5}, 0, 32, 33, 14, 12, 12), false),
    (({1, 2}, 0, 4, 6, 41, 40, 40), false),
    (({1, 3}, 0, 8, 10, 37, 36, 36), false),
    (({1, 5}, 0, 32, 34, 13, 12, 12), false),
    (({2, 3}, 0, 4, 12, 3, 1, 1), true),
    (({2, 5}, 0, 4, 32, 3, 3, 9), true),
    (({3, 5}, 0, 8, 32, 5, 3, 3), true),
    (({0, 1, 2}, 0, 3, 5, 32, 8, 8), true),
    (({0, 1, 3}, 0, 3, 9, 4, 4, 32), true),
    (({0, 1, 5}, 0, 1, 3, 12, 4, 4), true),
    (({0, 2, 3}, 0, 12, 13, 34, 32, 32), false),
    (({0, 2, 5}, 0, 36, 37, 10, 8, 8), false),
    (({0, 3, 5}, 0, 40, 41, 6, 4, 4), false),
    (({1, 2, 3}, 0, 12, 14, 33, 32, 32), false),
    (({1, 2, 5}, 0, 36, 38, 9, 8, 8), false),
    (({1, 3, 5}, 0, 40, 42, 5, 4, 4), false),
    (({2, 3, 5}, 0, 4, 12, 3, 1, 1), true),
    (({0, 1, 2, 3}, 0, 3, 7, 32, 0, 0), true),
    (({0, 1, 2, 5}, 0, 5, 7, 8, 0, 0), true),
    (({0, 1, 3, 5}, 0, 3, 35, 4, 0, 0), true),
    (({0, 2, 3, 5}, 0, 44, 45, 2, 0, 0), false),
    (({1, 2, 3, 5}, 0, 44, 46, 1, 0, 0), false)]
  | 5 => [
    (({0, 1}, 0, 1, 3, 28, 20, 20), false),
    (({0, 2}, 0, 4, 5, 26, 18, 18), false),
    (({0, 3}, 0, 1, 9, 22, 20, 20), false),
    (({0, 4}, 0, 16, 17, 14, 6, 6), false),
    (({1, 2}, 0, 4, 6, 25, 17, 17), false),
    (({1, 3}, 0, 2, 10, 21, 20, 20), false),
    (({1, 4}, 0, 16, 18, 13, 5, 5), false),
    (({2, 3}, 0, 4, 12, 19, 17, 17), false),
    (({2, 4}, 0, 4, 16, 9, 3, 3), true),
    (({3, 4}, 0, 16, 24, 7, 5, 5), false),
    (({0, 1, 2}, 0, 5, 7, 24, 16, 16), false),
    (({0, 1, 3}, 0, 3, 9, 16, 4, 4), true),
    (({0, 1, 4}, 0, 17, 19, 12, 4, 4), false),
    (({0, 2, 3}, 0, 5, 13, 18, 16, 16), false),
    (({0, 2, 4}, 0, 20, 21, 10, 2, 2), false),
    (({0, 3, 4}, 0, 17, 25, 6, 4, 4), false),
    (({1, 2, 3}, 0, 6, 14, 17, 16, 16), false),
    (({1, 2, 4}, 0, 20, 22, 9, 1, 1), false),
    (({1, 3, 4}, 0, 18, 26, 5, 4, 4), false),
    (({2, 3, 4}, 0, 20, 28, 3, 1, 1), false),
    (({0, 1, 2, 3}, 0, 3, 13, 16, 0, 0), true),
    (({0, 1, 2, 4}, 0, 21, 23, 8, 0, 0), false),
    (({0, 1, 3, 4}, 0, 9, 19, 4, 0, 0), true),
    (({0, 2, 3, 4}, 0, 21, 29, 2, 0, 0), false),
    (({1, 2, 3, 4}, 0, 22, 30, 1, 0, 0), false)]

def validPin (i : Fin 6) (w : CutCertificate × Bool) : Bool :=
  let ((S,a,b,c,d,e,f),p) := w
  let ff (x : Fin 6 → Bool) := target (Function.update x i p)
  (ff (blend S (atRow a) (atRow d)) != ff (blend S (atRow b) (atRow d))) &&
  (ff (blend S (atRow a) (atRow e)) != ff (blend S (atRow c) (atRow e))) &&
  (ff (blend S (atRow b) (atRow f)) != ff (blend S (atRow c) (atRow f)))

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 16000 in
theorem pinCoverage (i : Fin 6) :
    (((Finset.univ : Finset (Fin 6)).erase i).powerset.filter
      (fun S => 2 ≤ S.card ∧ S ≠ Finset.univ.erase i)) ⊆
    ((pinCertificates i).map (fun v => v.1.1)).toFinset := by
  fin_cases i <;> decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 16000 in
theorem pinValidation (i : Fin 6) : (pinCertificates i).all (validPin i) = true := by
  fin_cases i <;> decide +kernel

theorem pinBlocks : FinPinned target := by
  intro i S hS hs hu
  have hm : S ∈ (((Finset.univ : Finset (Fin 6)).erase i).powerset.filter
      (fun S => 2 ≤ S.card ∧ S ≠ Finset.univ.erase i)) :=
    mem_filter.mpr ⟨mem_powerset.mpr hS, hs, hu⟩
  obtain ⟨⟨⟨T,a,b,c,d,e,f⟩,p⟩,hv,eq⟩ :=
    List.mem_map.mp (List.mem_toFinset.mp (pinCoverage i hm))
  simp only at eq
  subst T
  have h := List.all_eq_true.mp (pinValidation i) _ hv
  simp only [validPin, Bool.and_eq_true, bne_iff_ne] at h
  exact ⟨p,atRow a,atRow b,atRow c,⟨atRow d,h.1.1⟩,⟨atRow e,h.1.2⟩,⟨atRow f,h.2⟩⟩

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 16000 in
theorem pinnedMono : FinPinMonotone target := by
  intro k
  fin_cases k <;> decide +kernel

theorem replace (gates : List Gate) (o : ℕ)
    (hg : ∀ g ∈ gates, (g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not) ∧ g.inputs.length ≤ 2)
    (hf : ∀ x, Circuit.eval ⟨gates,o⟩ (List.ofFn x) = target x) :
    ∃ (gates' : List Gate) (o' : ℕ),
      (∀ g ∈ gates', (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2) ∧
      gates'.length ≤ gates.length ∧ ∀ x, Circuit.eval ⟨gates',o'⟩ (List.ofFn x) = target x := by
  classical
  by_cases h : ∃ g ∈ gates, g.op = .not
  · have ok : FanInTwo ⟨gates,o⟩ := by
      intro g hm; simpa using hg g hm
    have hb := TwoGhostFinite.finite_lower (by decide) target ⟨gates,o⟩ ok hf dependent avoidsTwo noBlocks pinBlocks pinnedMono
    have ht := cost_lt gates h
    change 8 ≤ ActualSignedTrace.weightSum gates at hb
    refine ⟨witnessGates,14,witnessOrder,?_,witnessTruth⟩
    change 9 ≤ gates.length
    omega
  · refine ⟨gates,o,?_,le_rfl,hf⟩
    intro g hm
    obtain ⟨ho,ha⟩ := hg g hm
    exact ⟨ho.imp_right (fun e => e.resolve_right (fun h' => h ⟨g,hm,h'⟩)),ha⟩

end PEqualNP.Outside.L_meta_83901

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity in
theorem PEqualNP.Outside.L_meta_83901 : (∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (3901284352 * 2 ^ 32 + 3766484992) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (3901284352 * 2 ^ 32 + 3766484992) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) := by
  intro s h
  obtain ⟨⟨gates,o⟩,hfit,hs,hF⟩ := h
  have hg : ∀ g ∈ gates, (g.op = .and ∨ g.op = .or ∨ g.op = .not) ∧ g.inputs.length ≤ 2 := by
    intro g hm
    simpa using hfit g hm
  obtain ⟨gs,out,hG,hle,hT⟩ := PEqualNP.Outside.L_meta_83901.replace gates o hg hF
  have hmon : Monotone2 ⟨gs,out⟩ := by
    intro g hm; simpa using hG g hm
  exact ⟨⟨gs,out⟩,hmon,hle.trans hs,hT⟩
