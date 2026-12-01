import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_97308__k12_aux

open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds

def mask256 : Nat := 2 ^ 256 - 1

def negD (d w : Nat) : Nat := (w ^^^ mask256) &&& d
def andD (d a b : Nat) : Nat := (a &&& b) &&& d
def orD (d a b : Nat) : Nat := (a ||| b) &&& d
def binD (d : Nat) (isOr : Bool) (a b : Nat) : Nat := if isOr then orD d a b else andD d a b

def kept {α : Type} (b : Bool) (x : α) (xs : List α) : List α :=
  if b then x :: xs else xs

def RunD (d y : Nat) (t : ℕ) (ws : List Nat) : Prop :=
  ∀ P : ℕ → List Nat → Prop, P 0 [y] →
    (∀ {s xs zs}, List.Perm xs zs → P s xs → P s zs) →
    (∀ {s a r} (save : Bool),
      negD d a ≠ 0 → negD d a ≠ d → negD d a ∉ (a :: r) →
      P s (negD d a :: kept save a r) → P (s + 1) (a :: r)) →
    (∀ {s a b r} (c ka kb : Bool),
      (if c then andD d a b else orD d a b) ≠ 0 →
      (if c then andD d a b else orD d a b) ≠ d →
      (if c then andD d a b else orD d a b) ∉ (a :: b :: r) →
      P s ((if c then andD d a b else orD d a b) :: kept ka a (kept kb b r)) →
      P (s + 1) (a :: b :: r)) → P t ws

section
variable {d y : Nat}

theorem Run.done : RunD d y 0 [y] := fun _ dn _ _ _ => dn
theorem Run.perm {s xs zs} (p : List.Perm xs zs) (h : RunD d y s xs) :
    RunD d y s zs := fun P dn q u b => q p (h P dn q u b)
theorem Run.one {s a r} (save : Bool)
    (h0 : negD d a ≠ 0) (hd : negD d a ≠ d) (hm : negD d a ∉ (a :: r))
    (h : RunD d y s (negD d a :: kept save a r)) :
    RunD d y (s + 1) (a :: r) := fun P dn q u b => u save h0 hd hm (h P dn q u b)
theorem Run.two {s a b r} (c ka kb : Bool)
    (h0 : (if c then andD d a b else orD d a b) ≠ 0)
    (hd : (if c then andD d a b else orD d a b) ≠ d)
    (hm : (if c then andD d a b else orD d a b) ∉ (a :: b :: r))
    (h : RunD d y s ((if c then andD d a b else orD d a b) :: kept ka a (kept kb b r))) :
    RunD d y (s + 1) (a :: b :: r) := fun P dn q u v => v c ka kb h0 hd hm (h P dn q u v)

theorem Run.fold {P : ∀ t ws, RunD d y t ws → Prop}
    (done : P 0 [y] Run.done)
    (perm : ∀ {s xs zs} (hp : List.Perm xs zs) (h : RunD d y s xs),
      P s xs h → P s zs (Run.perm hp h))
    (one : ∀ {s a r} (save : Bool)
      (h0 : negD d a ≠ 0) (hd : negD d a ≠ d) (hm : negD d a ∉ (a :: r))
      (h : RunD d y s (negD d a :: kept save a r)),
      P _ _ h → P _ _ (Run.one save h0 hd hm h))
    (two : ∀ {s a b r} (c ka kb : Bool)
      (h0 : (if c then andD d a b else orD d a b) ≠ 0)
      (hd : (if c then andD d a b else orD d a b) ≠ d)
      (hm : (if c then andD d a b else orD d a b) ∉ (a :: b :: r))
      (h : RunD d y s ((if c then andD d a b else orD d a b) :: kept ka a (kept kb b r))),
      P _ _ h → P _ _ (Run.two c ka kb h0 hd hm h))
    {t ws} (h : RunD d y t ws) : P t ws h := by
  have hex := h (fun s xs => ∃ h' : RunD d y s xs, P s xs h')
    ⟨Run.done, done⟩
    (fun hp ⟨h', ih⟩ => ⟨Run.perm hp h', perm hp h' ih⟩)
    (fun k h0 hd hm ⟨h', ih⟩ => ⟨Run.one k h0 hd hm h', one k h0 hd hm h' ih⟩)
    (fun c a b h0 hd hm ⟨h', ih⟩ => ⟨Run.two c a b h0 hd hm h', two c a b h0 hd hm h' ih⟩)
  exact hex.elim fun _ hp => hp
end

theorem kept_map {α β : Type} (e : α → β) (b : Bool) (x : α) (xs : List α) :
    (kept b x xs).map e = kept b (e x) (xs.map e) := by cases b <;> simp [kept]

theorem mem_kept {α : Type} (b : Bool) (x a : α) (xs : List α) :
    a ∈ kept b x xs ↔ (b = true ∧ a = x) ∨ a ∈ xs := by cases b <;> simp [kept]

theorem nodup_kept {α : Type} (b : Bool) (x : α) (xs : List α) (h : xs.Nodup) (hx : x ∉ xs) :
    (kept b x xs).Nodup := by
  cases b
  · simpa [kept] using h
  · simpa [kept] using And.intro hx h

theorem keep_perm {α : Type} {xs ys : List α} (p : xs.Perm ys) (b : Bool) (a : α) :
    (kept b a xs).Perm (kept b a ys) := by cases b <;> simpa [kept] using p

theorem run_len {d y s xs} (h : RunD d y s xs) :
    xs.length ≤ s + 1 := by
  induction h using Run.fold with
  | done => simp
  | perm hp _ ih => rwa [← hp.length_eq]
  | one save _ _ _ _ ih => cases save <;> simp_all [kept] <;> omega
  | two conj ka kb _ _ _ _ ih => cases ka <;> cases kb <;> simp_all [kept] <;> omega

theorem zero_done {d y t ws} (h : RunD d y t ws) :
    t = 0 → ws = [y] := by
  induction h using Run.fold with
  | done => simp
  | perm p _ ih => intro ht; rw [ih ht] at p; exact List.perm_singleton.1 p.symm
  | one => simp
  | two => simp

def IsConst (d w : Nat) : Prop := (w &&& d) = 0 ∨ (w &&& d) = d
def isConstB (d w : Nat) : Bool := (w &&& d == 0) || (w &&& d == d)

theorem isConstB_iff (d w : Nat) : isConstB d w = true ↔ IsConst d w := by
  simp [isConstB, IsConst]

def Avail (d : Nat) (bank : List Nat) (w : Nat) : Prop :=
  IsConst d w ∨ ∃ v ∈ bank, (v &&& d) = (w &&& d)

def availB (d : Nat) (bank : List Nat) (w : Nat) : Bool :=
  let m := w &&& d
  m == 0 || m == d || bank.any (fun v => (v &&& d) == m)

theorem availB_iff (d : Nat) (bank : List Nat) (w : Nat) :
    availB d bank w = true ↔ Avail d bank w := by
  simp [availB, Avail, IsConst, or_assoc]

def NatReach (d : Nat) (roots : List Nat) : Nat → List Nat → Prop
  | 0, bank => bank = roots
  | p + 1, bank =>
    (∃ b a, bank = negD d a :: b ∧ NatReach d roots p b ∧ Avail d b a) ∨
    (∃ b a c op, bank = binD d op a c :: b ∧ NatReach d roots p b ∧ Avail d b a ∧ Avail d b c)

def Lower (d : Nat) (roots : List Nat) (T : Nat) (L : Nat) : Prop :=
  ∀ p bank, NatReach d roots p bank → Avail d bank T → L ≤ p

theorem mask256_bit (i : Nat) : mask256.testBit i = decide (i < 256) := by
  rw [mask256, Nat.testBit_two_pow_sub_one]

theorem negD_and_sub {d d1 : Nat} (hd : d &&& mask256 = d) (hsub : d &&& d1 = d) (a : Nat) :
    negD d1 a &&& d = negD d a := by
  apply Nat.eq_of_testBit_eq; intro i
  have h1 := congrArg (fun v => v.testBit i) hd
  have h2 := congrArg (fun v => v.testBit i) hsub
  simp only [negD, Nat.testBit_and, Nat.testBit_xor] at *
  cases hi : d.testBit i <;> simp_all

theorem andD_and_sub {d d1 : Nat} (hsub : d &&& d1 = d) (a b : Nat) :
    andD d1 a b &&& d = andD d a b := by
  apply Nat.eq_of_testBit_eq; intro i
  have h2 := congrArg (fun v => v.testBit i) hsub
  simp only [andD, Nat.testBit_and] at *
  cases hi : d.testBit i <;> simp_all

theorem orD_and_sub {d d1 : Nat} (hsub : d &&& d1 = d) (a b : Nat) :
    orD d1 a b &&& d = orD d a b := by
  apply Nat.eq_of_testBit_eq; intro i
  have h2 := congrArg (fun v => v.testBit i) hsub
  simp only [orD, Nat.testBit_and, Nat.testBit_or] at *
  cases hi : d.testBit i <;> simp_all

theorem negD_const {d : Nat} (hd : d &&& mask256 = d) {a : Nat} (hc : IsConst d a) :
    IsConst d (negD d a) := by
  rcases hc with h0 | h1
  · right; apply Nat.eq_of_testBit_eq; intro i
    have h0i := congrArg (fun v => v.testBit i) h0
    have hdi := congrArg (fun v => v.testBit i) hd
    simp only [negD, Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit] at *
    cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all
  · left; apply Nat.eq_of_testBit_eq; intro i
    have h1i := congrArg (fun v => v.testBit i) h1
    have hdi := congrArg (fun v => v.testBit i) hd
    simp only [negD, Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit] at *
    cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all

theorem binD_const_left {d : Nat} {a b : Nat} (op : Bool) (hc : IsConst d a) :
    (binD d op a b &&& d = 0) ∨ (binD d op a b &&& d = d) ∨ (binD d op a b &&& d = b &&& d) := by
  rcases hc with h0 | h1
  · cases op
    · left; apply Nat.eq_of_testBit_eq; intro i
      have h0i := congrArg (fun v => v.testBit i) h0
      simp only [binD, andD, Nat.testBit_and, Nat.zero_testBit, ite_false] at *
      cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all
    · right; right; apply Nat.eq_of_testBit_eq; intro i
      have h0i := congrArg (fun v => v.testBit i) h0
      simp only [binD, orD, Nat.testBit_and, Nat.testBit_or, Nat.zero_testBit, ite_true] at *
      cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all
  · cases op
    · right; right; apply Nat.eq_of_testBit_eq; intro i
      have h1i := congrArg (fun v => v.testBit i) h1
      simp only [binD, andD, Nat.testBit_and, ite_false] at *
      cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all
    · right; left; apply Nat.eq_of_testBit_eq; intro i
      have h1i := congrArg (fun v => v.testBit i) h1
      simp only [binD, orD, Nat.testBit_and, Nat.testBit_or, ite_true] at *
      cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all

theorem binD_comm (d : Nat) (op : Bool) (a b : Nat) : binD d op a b = binD d op b a := by
  cases op <;> simp [binD, andD, orD, Nat.and_comm, Nat.or_comm]

theorem avail_cons {d : Nat} {bank : List Nat} (z w : Nat) (h : Avail d bank w) :
    Avail d (z :: bank) w := by
  rcases h with hc | ⟨v, hv, he⟩
  · exact Or.inl hc
  · exact Or.inr ⟨v, List.mem_cons_of_mem _ hv, he⟩

theorem avail_of_eq {d : Nat} {bank : List Nat} {v w : Nat}
    (he : v &&& d = w &&& d) (h : Avail d bank v) : Avail d bank w := by
  rcases h with (h0 | h1) | ⟨u, hu, hue⟩
  · exact Or.inl (Or.inl (he.symm.trans h0))
  · exact Or.inl (Or.inr (he.symm.trans h1))
  · exact Or.inr ⟨u, hu, hue.trans he⟩

theorem countP_kept_ge {α : Type} (p : α → Bool) (b : Bool) (a : α) (xs : List α) :
    xs.countP p ≤ (kept b a xs).countP p := by
  cases b <;> simp [kept, List.countP_cons] <;> split <;> omega

theorem contraction {d d1 T : Nat} (hd : d &&& mask256 = d) (hsub : d &&& d1 = d)
    (hnc : ¬ IsConst d T) {s ws} (h : RunD d1 T s ws) {roots p bank}
    (hp : NatReach d roots p bank) (hs : ∀ w ∈ ws, Avail d bank w) :
    ∃ q next, NatReach d roots q next ∧ Avail d next T ∧
      q + ws.countP (isConstB d) ≤ p + s := by
  induction h using Run.fold generalizing p bank with
  | done =>
    have hfalse : isConstB d T = false := by
      cases hc : isConstB d T with
      | false => rfl
      | true => exact absurd ((isConstB_iff d T).1 hc) hnc
    exact ⟨p, bank, hp, hs T (by simp), by simp [hfalse]⟩
  | perm eq _ ih =>
    obtain ⟨q, next, hq, ht, hle⟩ := ih hp (fun w hw => hs w (eq.mem_iff.1 hw))
    rw [eq.countP_eq] at hle
    exact ⟨q, next, hq, ht, hle⟩
  | @one s a r save _ _ _ _ ih =>
    have ha := hs a List.mem_cons_self
    by_cases hca : IsConst d a
    · have hc_neg : IsConst d (negD d1 a) := by
        have e := negD_and_sub hd hsub a
        rcases negD_const hd hca with h0 | h1
        · exact Or.inl (e.trans (by simpa [negD, Nat.and_assoc, Nat.and_self] using h0))
        · exact Or.inr (e.trans (by simpa [negD, Nat.and_assoc, Nat.and_self] using h1))
      have hs' : ∀ w ∈ negD d1 a :: kept save a r, Avail d bank w := by
        intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact Or.inl hc_neg
        · exact hs w (by rw [mem_kept] at hw; rcases hw with ⟨_, rfl⟩ | hw <;> simp [hw])
      obtain ⟨q, next, hq, ht, hle⟩ := ih hp hs'
      have h1 : isConstB d (negD d1 a) = true := (isConstB_iff _ _).2 hc_neg
      have h2 : isConstB d a = true := (isConstB_iff _ _).2 hca
      have hk := countP_kept_ge (isConstB d) save a r
      simp only [List.countP_cons, h1, h2, ite_true] at hle ⊢
      exact ⟨q, next, hq, ht, by omega⟩
    · have hreach' : NatReach d roots (p + 1) (negD d a :: bank) := Or.inl ⟨bank, a, rfl, hp, ha⟩
      have hneg_av : Avail d (negD d a :: bank) (negD d1 a) :=
        Or.inr ⟨negD d a, List.mem_cons_self, by rw [negD_and_sub hd hsub a]; simp [negD, Nat.and_assoc, Nat.and_self]⟩
      have hs' : ∀ w ∈ negD d1 a :: kept save a r, Avail d (negD d a :: bank) w := by
        intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact hneg_av
        · exact avail_cons _ _ (hs w (by rw [mem_kept] at hw; rcases hw with ⟨_, rfl⟩ | hw <;> simp [hw]))
      obtain ⟨q, next, hq, ht, hle⟩ := ih hreach' hs'
      have h2 : isConstB d a = false := by
        cases h : isConstB d a with | false => rfl | true => exact absurd ((isConstB_iff _ _).1 h) hca
      have hk := countP_kept_ge (isConstB d) save a r
      simp only [List.countP_cons, h2, Bool.false_eq_true, ite_false] at hle ⊢
      exact ⟨q, next, hq, ht, by omega⟩
  | @two s a b r conj ka kb _ _ _ _ ih =>
    have ha := hs a List.mem_cons_self
    have hb := hs b (List.mem_cons_of_mem _ List.mem_cons_self)
    set z1 := if conj then andD d1 a b else orD d1 a b
    set z0 := binD d (!conj) a b
    have hz_eq : z1 &&& d = z0 &&& d := by
      cases conj
      · simp only [z1, z0, Bool.false_eq_true, ite_false, Bool.not_false, binD, ite_true]
        rw [orD_and_sub hsub]; simp [orD, Nat.and_assoc, Nat.and_self]
      · simp only [z1, z0, ite_true, Bool.not_true, Bool.false_eq_true, binD, ite_false]
        rw [andD_and_sub hsub]; simp [andD, Nat.and_assoc, Nat.and_self]
    by_cases hcab : IsConst d a ∨ IsConst d b
    · have hz_av : Avail d bank z1 := by
        apply avail_of_eq hz_eq.symm
        rcases hcab with hca | hcb
        · rcases binD_const_left (!conj) hca with h0 | h1 | he
          · exact Or.inl (Or.inl h0)
          · exact Or.inl (Or.inr h1)
          · exact avail_of_eq he.symm hb
        · dsimp only [z0]; rw [binD_comm]
          rcases binD_const_left (!conj) hcb with h0 | h1 | he
          · exact Or.inl (Or.inl h0)
          · exact Or.inl (Or.inr h1)
          · exact avail_of_eq he.symm ha
      have hs' : ∀ w ∈ z1 :: kept ka a (kept kb b r), Avail d bank w := by
        intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact hz_av
        · rw [mem_kept, mem_kept] at hw
          rcases hw with ⟨_, rfl⟩ | ⟨_, rfl⟩ | hw
          · exact ha
          · exact hb
          · exact hs w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw))
      obtain ⟨q, next, hq, ht, hle⟩ := ih hp hs'
      have hkr : r.countP (isConstB d) ≤ (kept ka a (kept kb b r)).countP (isConstB d) :=
        le_trans (countP_kept_ge _ kb b r) (countP_kept_ge _ ka a _)
      have hcost : (if isConstB d a = true then 1 else 0) + (if isConstB d b = true then 1 else 0)
          ≤ 1 + (if isConstB d z1 = true then 1 else 0) := by
        rcases hcab with hca | hcb
        · have ha1 : isConstB d a = true := (isConstB_iff _ _).2 hca
          rcases binD_const_left (!conj) hca with h0 | h1 | he
          · have hz1 : isConstB d z1 = true := (isConstB_iff _ _).2 (Or.inl (hz_eq.trans h0))
            simp [ha1, hz1]; split <;> omega
          · have hz1 : isConstB d z1 = true := (isConstB_iff _ _).2 (Or.inr (hz_eq.trans h1))
            simp [ha1, hz1]; split <;> omega
          · have hzb : isConstB d z1 = isConstB d b := by
              simp only [isConstB, hz_eq.trans he]
            simp [ha1, hzb]
        · have hb1 : isConstB d b = true := (isConstB_iff _ _).2 hcb
          have hz_eq' : z1 &&& d = binD d (!conj) b a &&& d := by rw [hz_eq, binD_comm]
          rcases binD_const_left (!conj) hcb with h0 | h1 | he
          · have hz1 : isConstB d z1 = true := (isConstB_iff _ _).2 (Or.inl (hz_eq'.trans h0))
            simp [hb1, hz1]; split <;> omega
          · have hz1 : isConstB d z1 = true := (isConstB_iff _ _).2 (Or.inr (hz_eq'.trans h1))
            simp [hb1, hz1]; split <;> omega
          · have hza : isConstB d z1 = isConstB d a := by
              simp only [isConstB, hz_eq'.trans he]
            simp [hb1, hza]
      simp only [List.countP_cons] at hle ⊢
      exact ⟨q, next, hq, ht, by omega⟩
    · have hna : isConstB d a = false := by
        cases h : isConstB d a with | false => rfl | true => exact absurd (Or.inl ((isConstB_iff _ _).1 h)) hcab
      have hnb : isConstB d b = false := by
        cases h : isConstB d b with | false => rfl | true => exact absurd (Or.inr ((isConstB_iff _ _).1 h)) hcab
      have hreach' : NatReach d roots (p + 1) (z0 :: bank) := Or.inr ⟨bank, a, b, !conj, rfl, hp, ha, hb⟩
      have hz_av : Avail d (z0 :: bank) z1 := Or.inr ⟨z0, List.mem_cons_self, hz_eq.symm⟩
      have hs' : ∀ w ∈ z1 :: kept ka a (kept kb b r), Avail d (z0 :: bank) w := by
        intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact hz_av
        · rw [mem_kept, mem_kept] at hw
          rcases hw with ⟨_, rfl⟩ | ⟨_, rfl⟩ | hw
          · exact avail_cons _ _ ha
          · exact avail_cons _ _ hb
          · exact avail_cons _ _ (hs w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw)))
      obtain ⟨q, next, hq, ht, hle⟩ := ih hreach' hs'
      have hkr : r.countP (isConstB d) ≤ (kept ka a (kept kb b r)).countP (isConstB d) :=
        le_trans (countP_kept_ge _ kb b r) (countP_kept_ge _ ka a _)
      simp only [List.countP_cons, hna, hnb, Bool.false_eq_true, ite_false] at hle ⊢
      exact ⟨q, next, hq, ht, by omega⟩

-- Backward extraction: NatReach d roots p bank + Avail d bank T -> RunD d (T &&& d) s ws!
theorem mask_idemp (d w : Nat) : (w &&& d) &&& d = w &&& d := by
  simp [Nat.and_assoc, Nat.and_self]

theorem negD_mask (d a : Nat) : negD d (a &&& d) = negD d a := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [negD, Nat.testBit_and, Nat.testBit_xor]
  cases d.testBit i <;> simp

theorem andD_mask (d a b : Nat) : andD d (a &&& d) (b &&& d) = andD d a b := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [andD, Nat.testBit_and]
  cases d.testBit i <;> simp

theorem orD_mask (d a b : Nat) : orD d (a &&& d) (b &&& d) = orD d a b := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [orD, Nat.testBit_and, Nat.testBit_or]
  cases d.testBit i <;> simp

theorem pull_one {d Y k ws} (hd : d &&& mask256 = d) (hnd : ws.Nodup)
    (hprop : ∀ w ∈ ws, w ≠ 0 ∧ w ≠ d) (h : RunD d Y k ws)
    {b : List Nat} {a : Nat} (ha : Avail d b a) (hsub : ∀ w ∈ ws, w ∈ negD d a :: b.map (· &&& d)) :
    ∃ k' ws', k' ≤ k + 1 ∧ ws'.Nodup ∧ (∀ w ∈ ws', w ≠ 0 ∧ w ≠ d) ∧
      (∀ w ∈ ws', w ∈ b.map (· &&& d)) ∧ RunD d Y k' ws' := by
  set z := negD d a
  by_cases hzm : z ∈ ws
  · by_cases hzb : z ∈ b.map (· &&& d)
    · exact ⟨k, ws, by omega, hnd, hprop, fun w hw => by
        rcases List.mem_cons.1 (hsub w hw) with rfl | hm
        · exact hzb
        · exact hm, h⟩
    · have hzp := hprop z hzm
      have ha_nc : ¬ IsConst d a := by
        intro hc
        rcases negD_const hd hc with h0 | h1
        · exact hzp.1 (by simpa [z, negD, Nat.and_assoc, Nat.and_self] using h0)
        · exact hzp.2 (by simpa [z, negD, Nat.and_assoc, Nat.and_self] using h1)
      obtain ⟨v, hv, hve⟩ := ha.resolve_left ha_nc
      set a' := a &&& d
      have ha'_mem : a' ∈ b.map (· &&& d) := List.mem_map.2 ⟨v, hv, hve⟩
      have ha'_prop : a' ≠ 0 ∧ a' ≠ d := ⟨fun e => ha_nc (Or.inl e), fun e => ha_nc (Or.inr e)⟩
      set rest := ws.erase z
      have hrest_nd : rest.Nodup := hnd.erase z
      have hrest_sub : ∀ w ∈ rest, w ∈ b.map (· &&& d) := by
        intro w hw
        have ⟨hne, hm⟩ := hnd.mem_erase_iff.1 hw
        rcases List.mem_cons.1 (hsub w hm) with rfl | hmb
        · exact absurd rfl hne
        · exact hmb
      have hrest_prop : ∀ w ∈ rest, w ≠ 0 ∧ w ≠ d := fun w hw => hprop w (List.mem_of_mem_erase hw)
      have hp1 : ws.Perm (z :: rest) := List.perm_cons_erase hzm
      have ez : negD d a' = z := negD_mask d a
      have h1 : RunD d Y k (negD d a' :: rest) := by
        rw [ez]; exact Run.perm hp1 h
      have hne0 : negD d a' ≠ 0 := ez.symm ▸ hzp.1
      have hned : negD d a' ≠ d := ez.symm ▸ hzp.2
      by_cases ham : a' ∈ rest
      · have hp2 : rest.Perm (a' :: rest.erase a') := List.perm_cons_erase ham
        have h2 : RunD d Y k (negD d a' :: kept true a' (rest.erase a')) :=
          Run.perm (hp2.cons _) h1
        have hnm : negD d a' ∉ (a' :: rest.erase a') := by
          rw [ez, List.mem_cons]; rintro (e | hm)
          · exact hzb (e ▸ ha'_mem)
          · exact hnd.not_mem_erase (List.mem_of_mem_erase hm)
        refine ⟨k + 1, rest, le_rfl, hrest_nd, hrest_prop, hrest_sub, ?_⟩
        exact Run.perm hp2.symm (Run.one true hne0 hned hnm h2)
      · have h2 : RunD d Y k (negD d a' :: kept false a' rest) := h1
        have hnm : negD d a' ∉ (a' :: rest) := by
          rw [ez, List.mem_cons]; rintro (e | hm)
          · exact hzb (e ▸ ha'_mem)
          · exact hnd.not_mem_erase hm
        refine ⟨k + 1, a' :: rest, le_rfl, List.nodup_cons.2 ⟨ham, hrest_nd⟩, ?_, ?_, Run.one false hne0 hned hnm h2⟩
        · intro w hw; rcases List.mem_cons.1 hw with rfl | hw
          · exact ha'_prop
          · exact hrest_prop w hw
        · intro w hw; rcases List.mem_cons.1 hw with rfl | hw
          · exact ha'_mem
          · exact hrest_sub w hw
  · exact ⟨k, ws, by omega, hnd, hprop, fun w hw => by
      rcases List.mem_cons.1 (hsub w hw) with rfl | hm
      · exact absurd hw hzm
      · exact hm, h⟩

theorem pull_two {d Y k ws} (hnd : ws.Nodup)
    (hprop : ∀ w ∈ ws, w ≠ 0 ∧ w ≠ d) (h : RunD d Y k ws)
    {b : List Nat} {a c : Nat} (op : Bool) (ha : Avail d b a) (hc : Avail d b c)
    (hsub : ∀ w ∈ ws, w ∈ binD d op a c :: b.map (· &&& d)) :
    ∃ k' ws', k' ≤ k + 1 ∧ ws'.Nodup ∧ (∀ w ∈ ws', w ≠ 0 ∧ w ≠ d) ∧
      (∀ w ∈ ws', w ∈ b.map (· &&& d)) ∧ RunD d Y k' ws' := by
  set z := binD d op a c
  have hz_mask : z &&& d = z := by cases op <;> simp [z, binD, andD, orD, Nat.and_assoc, Nat.and_self]
  by_cases hzm : z ∈ ws
  · by_cases hzb : z ∈ b.map (· &&& d)
    · exact ⟨k, ws, by omega, hnd, hprop, fun w hw => by
        rcases List.mem_cons.1 (hsub w hw) with rfl | hm
        · exact hzb
        · exact hm, h⟩
    · have hzp := hprop z hzm
      have ha_nc : ¬ IsConst d a := by
        intro hca
        rcases binD_const_left op hca with h0 | h1 | he
        · exact hzp.1 (hz_mask.symm.trans h0)
        · exact hzp.2 (hz_mask.symm.trans h1)
        · rcases hc with hcc | ⟨v, hv, hve⟩
          · rcases hcc with h0 | h1
            · exact hzp.1 (hz_mask.symm.trans (he.trans h0))
            · exact hzp.2 (hz_mask.symm.trans (he.trans h1))
          · exact hzb (List.mem_map.2 ⟨v, hv, hve.trans (he.symm.trans hz_mask)⟩)
      have hc_nc : ¬ IsConst d c := by
        intro hcc
        have hz' : z = binD d op c a := binD_comm d op a c
        rcases binD_const_left op hcc with h0 | h1 | he
        · exact hzp.1 (hz_mask.symm.trans (by rw [hz']; exact h0))
        · exact hzp.2 (hz_mask.symm.trans (by rw [hz']; exact h1))
        · rcases ha with hca | ⟨v, hv, hve⟩
          · exact absurd hca ha_nc
          · have he' : z &&& d = a &&& d := hz'.symm ▸ he
            exact hzb (List.mem_map.2 ⟨v, hv, hve.trans (he'.symm.trans hz_mask)⟩)
      obtain ⟨va, hva, hvae⟩ := ha.resolve_left ha_nc
      obtain ⟨vc, hvc, hvce⟩ := hc.resolve_left hc_nc
      set a' := a &&& d
      set c' := c &&& d
      have ha'_mem : a' ∈ b.map (· &&& d) := List.mem_map.2 ⟨va, hva, hvae⟩
      have hc'_mem : c' ∈ b.map (· &&& d) := List.mem_map.2 ⟨vc, hvc, hvce⟩
      have ha'_prop : a' ≠ 0 ∧ a' ≠ d := ⟨fun e => ha_nc (Or.inl e), fun e => ha_nc (Or.inr e)⟩
      have hc'_prop : c' ≠ 0 ∧ c' ≠ d := ⟨fun e => hc_nc (Or.inl e), fun e => hc_nc (Or.inr e)⟩
      have hne_ac : a' ≠ c' := by
        intro heq
        dsimp only [a', c'] at heq
        have hz_eq : z = a' := by
          cases op
          · simp only [z, binD, Bool.false_eq_true, ite_false]; rw [← andD_mask, ← heq]; simp [andD, a', Nat.and_assoc, Nat.and_self]
          · simp only [z, binD, ite_true]; rw [← orD_mask, ← heq]; simp [orD, a', Nat.and_assoc, Nat.and_self]
        exact hzb (hz_eq ▸ ha'_mem)
      set rest := ws.erase z
      have hrest_nd : rest.Nodup := hnd.erase z
      have hrest_sub : ∀ w ∈ rest, w ∈ b.map (· &&& d) := by
        intro w hw
        have ⟨hne, hm⟩ := hnd.mem_erase_iff.1 hw
        rcases List.mem_cons.1 (hsub w hm) with rfl | hmb
        · exact absurd rfl hne
        · exact hmb
      have hrest_prop : ∀ w ∈ rest, w ≠ 0 ∧ w ≠ d := fun w hw => hprop w (List.mem_of_mem_erase hw)
      have hp1 : ws.Perm (z :: rest) := List.perm_cons_erase hzm
      have ez : (if !op then andD d a' c' else orD d a' c') = z := by
        cases op
        · simp [z, binD, a', c', andD_mask]
        · simp [z, binD, a', c', orD_mask]
      have h1 : RunD d Y k ((if !op then andD d a' c' else orD d a' c') :: rest) := by
        rw [ez]; exact Run.perm hp1 h
      set ka := decide (a' ∈ rest)
      set kb := decide (c' ∈ rest)
      set tail := (rest.erase a').erase c'
      have htail_nd : tail.Nodup := (hrest_nd.erase a').erase c'
      have hna_tail : a' ∉ tail := by
        intro hm; exact hrest_nd.not_mem_erase (List.mem_of_mem_erase hm)
      have hnc_tail : c' ∉ tail := (hrest_nd.erase a').not_mem_erase
      have hna_mid : a' ∉ kept kb c' tail := by
        rw [mem_kept]; rintro (⟨_, h⟩ | h)
        · exact hne_ac h
        · exact hna_tail h
      have hrest_perm : rest.Perm (kept ka a' (kept kb c' tail)) := by
        refine (List.perm_ext_iff_of_nodup hrest_nd (nodup_kept ka a' _ (nodup_kept kb c' _ htail_nd hnc_tail) hna_mid)).2 ?_
        intro x
        rw [mem_kept, mem_kept, (hrest_nd.erase a').mem_erase_iff, hrest_nd.mem_erase_iff]
        by_cases hxa : x = a' <;> by_cases hxc : x = c' <;> by_cases hxr : x ∈ rest <;>
          simp_all [ka, kb]
      have h2 := Run.perm (hrest_perm.cons _) h1
      have hne0 : (if !op then andD d a' c' else orD d a' c') ≠ 0 := ez.symm ▸ hzp.1
      have hned : (if !op then andD d a' c' else orD d a' c') ≠ d := ez.symm ▸ hzp.2
      have hnm : (if !op then andD d a' c' else orD d a' c') ∉ (a' :: c' :: tail) := by
        rw [ez, List.mem_cons, List.mem_cons]; rintro (e | e | hm)
        · exact hzb (e ▸ ha'_mem)
        · exact hzb (e ▸ hc'_mem)
        · exact hnd.not_mem_erase (List.mem_of_mem_erase (List.mem_of_mem_erase hm))
      have h3 : RunD d Y (k + 1) (a' :: c' :: tail) := Run.two (!op) ka kb hne0 hned hnm h2
      have hnd3 : (a' :: c' :: tail).Nodup :=
        List.nodup_cons.2 ⟨by simp [hne_ac, hna_tail], List.nodup_cons.2 ⟨hnc_tail, htail_nd⟩⟩
      refine ⟨k + 1, a' :: c' :: tail, le_rfl, hnd3, ?_, ?_, h3⟩
      · intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact ha'_prop
        · rcases List.mem_cons.1 hw with rfl | hw
          · exact hc'_prop
          · exact hrest_prop w (List.mem_of_mem_erase (List.mem_of_mem_erase hw))
      · intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact ha'_mem
        · rcases List.mem_cons.1 hw with rfl | hw
          · exact hc'_mem
          · exact hrest_sub w (List.mem_of_mem_erase (List.mem_of_mem_erase hw))
  · exact ⟨k, ws, by omega, hnd, hprop, fun w hw => by
      rcases List.mem_cons.1 (hsub w hw) with rfl | hm
      · exact absurd hw hzm
      · exact hm, h⟩

theorem reach_to_run_aux {d : Nat} {roots : List Nat} {p bank} (hd : d &&& mask256 = d)
    (hr : NatReach d roots p bank) :
    ∀ {Y k ws}, ws.Nodup → (∀ w ∈ ws, w ≠ 0 ∧ w ≠ d) →
      (∀ w ∈ ws, w ∈ bank.map (· &&& d)) → RunD d Y k ws →
      ∃ k' ws', k' ≤ p + k ∧ ws'.Nodup ∧ (∀ w ∈ ws', w ≠ 0 ∧ w ≠ d) ∧
        (∀ w ∈ ws', w ∈ roots.map (· &&& d)) ∧ RunD d Y k' ws' := by
  induction p generalizing bank with
  | zero =>
    intro Y k ws hnd hprop hsub hrun
    subst hr
    exact ⟨k, ws, by omega, hnd, hprop, hsub, hrun⟩
  | succ p ih =>
    intro Y k ws hnd hprop hsub hrun
    rcases hr with ⟨b, a, rfl, hrb, ha⟩ | ⟨b, a, c, op, rfl, hrb, ha, hc⟩
    · have hsub' : ∀ w ∈ ws, w ∈ negD d a :: b.map (· &&& d) := by
        intro w hw; have := hsub w hw; simp only [List.map_cons, negD, Nat.and_assoc, Nat.and_self] at this; exact this
      obtain ⟨k1, ws1, hk1, hnd1, hprop1, hsub1, hrun1⟩ := pull_one hd hnd hprop hrun ha hsub'
      obtain ⟨k2, ws2, hk2, hnd2, hprop2, hsub2, hrun2⟩ := ih hrb hnd1 hprop1 hsub1 hrun1
      exact ⟨k2, ws2, by omega, hnd2, hprop2, hsub2, hrun2⟩
    · have hsub' : ∀ w ∈ ws, w ∈ binD d op a c :: b.map (· &&& d) := by
        intro w hw; have := hsub w hw
        have ez : binD d op a c &&& d = binD d op a c := by cases op <;> simp [binD, andD, orD, Nat.and_assoc, Nat.and_self]
        simpa [List.map_cons, ez] using this
      obtain ⟨k1, ws1, hk1, hnd1, hprop1, hsub1, hrun1⟩ := pull_two hnd hprop hrun op ha hc hsub'
      obtain ⟨k2, ws2, hk2, hnd2, hprop2, hsub2, hrun2⟩ := ih hrb hnd1 hprop1 hsub1 hrun1
      exact ⟨k2, ws2, by omega, hnd2, hprop2, hsub2, hrun2⟩

theorem reach_to_run {d : Nat} {roots : List Nat} {T : Nat} {p bank} (hd : d &&& mask256 = d)
    (hnc : ¬ IsConst d T) (hr : NatReach d roots p bank) (ha : Avail d bank T) :
    ∃ s ws, s ≤ p ∧ ws.Nodup ∧ (∀ w ∈ ws, w ∈ roots.map (· &&& d)) ∧ RunD d (T &&& d) s ws := by
  obtain ⟨v, hv, hve⟩ := ha.resolve_left hnc
  have hprop : ∀ w ∈ [T &&& d], w ≠ 0 ∧ w ≠ d := by
    intro w hw; rw [List.mem_singleton.1 hw]
    exact ⟨fun e => hnc (Or.inl e), fun e => hnc (Or.inr e)⟩
  have hsub : ∀ w ∈ [T &&& d], w ∈ bank.map (· &&& d) := by
    intro w hw; rw [List.mem_singleton.1 hw]; exact List.mem_map.2 ⟨v, hv, hve⟩
  obtain ⟨s, ws, hs, hnd, _, hsub', hrun⟩ := reach_to_run_aux hd hr (List.nodup_singleton _) hprop hsub Run.done
  exact ⟨s, ws, by omega, hnd, hsub', hrun⟩

-- Essential variable lemma + lower_slice + lower_base + lower_iso!
theorem runD_bits {d y s ws} (hd : d &&& mask256 = d) (h : RunD d y s ws) (i j : Nat)
    (hi : d.testBit i = true) (hj : d.testBit j = true)
    (hw : ∀ w ∈ ws, w.testBit i = w.testBit j) : y.testBit i = y.testBit j := by
  have hmi : mask256.testBit i = true := by
    have := congrArg (fun v => v.testBit i) hd; simp [Nat.testBit_and, hi] at this; exact this
  have hmj : mask256.testBit j = true := by
    have := congrArg (fun v => v.testBit j) hd; simp [Nat.testBit_and, hj] at this; exact this
  induction h using Run.fold with
  | done => exact hw _ (by simp)
  | perm hp _ ih => exact ih (fun w h => hw w (hp.mem_iff.1 h))
  | one save _ _ _ _ ih =>
    apply ih; have ha := hw _ List.mem_cons_self
    intro w hm; cases save <;> simp only [kept, Bool.false_eq_true, ite_false, ite_true, List.mem_cons] at hm
    · rcases hm with rfl | hr
      · simp [negD, ha, hi, hj, hmi, hmj]
      · exact hw _ (by simp [hr])
    · rcases hm with rfl | rfl | hr
      · simp [negD, ha, hi, hj, hmi, hmj]
      · exact ha
      · exact hw _ (by simp [hr])
  | two conj ka kb _ _ _ _ ih =>
    apply ih; have ha := hw _ List.mem_cons_self; have hb := hw _ (List.mem_cons_of_mem _ List.mem_cons_self)
    intro w hm; cases conj <;> cases ka <;> cases kb <;>
      simp only [kept, Bool.false_eq_true, ite_false, ite_true, List.mem_cons] at hm <;>
      rcases hm with rfl | hr <;>
      first | simp [andD, orD, ha, hb, hi, hj] | exact hw _ (by simp only [List.mem_cons]; tauto)

theorem runD_bits_le {d y s ws} (h : RunD d y s ws) (hl : ws.length = s + 1) (i j : Nat)
    (hi : d.testBit i = true) (hj : d.testBit j = true)
    (hw : ∀ w ∈ ws, w.testBit i ≤ w.testBit j) : y.testBit i ≤ y.testBit j := by
  induction h using Run.fold with
  | done => exact hw _ (by simp)
  | perm hp _ ih => exact ih (hp.length_eq.trans hl) (fun w h => hw w (hp.mem_iff.1 h))
  | one save _ _ _ h _ => have hh := run_len h; cases save <;> simp [kept] at hh hl <;> omega
  | two conj ka kb _ _ _ h ih =>
    have hh := run_len h
    cases ka <;> cases kb <;> simp [kept] at hh hl <;> try omega
    apply ih (by simp [kept]; omega)
    have ha := hw _ List.mem_cons_self; have hb := hw _ (List.mem_cons_of_mem _ List.mem_cons_self)
    intro w hm; simp only [kept, Bool.false_eq_true, ite_false, List.mem_cons] at hm
    rcases hm with rfl | hr
    · cases conj <;> simp only [andD, orD, ite_true, Bool.false_eq_true, ite_false, Nat.testBit_and, Nat.testBit_or, hi, hj, Bool.and_true] <;> grind
    · exact hw _ (by simp [hr])

theorem lower_base {d : Nat} {roots : List Nat} {T : Nat} (h : availB d roots T = false) :
    Lower d roots T 1 := by
  intro p bank hr ha
  cases p with
  | zero =>
    dsimp only [NatReach] at hr; rw [hr] at ha
    have ht := (availB_iff d roots T).2 ha
    rw [h] at ht; contradiction
  | succ p => omega

-- moveBits & lower_iso!
def moveBits (tag d w : Nat) : Nat :=
  ((w &&& tag) <<< d) ||| ((w >>> d) &&& tag) |||
    (w ^^^ ((w &&& tag) ||| (w &&& (tag <<< d))))

theorem moved (tag d i w : Nat) (h : (tag &&& (tag <<< d)) = 0) :
    (moveBits tag d w).testBit i =
      (if tag.testBit i then w.testBit (d + i)
       else if (tag <<< d).testBit i then w.testBit (i - d) else w.testBit i) := by
  have ht := congrArg (fun v : Nat => v.testBit i) h
  simp only [Nat.testBit_and, Nat.zero_testBit] at ht
  simp only [moveBits, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_and,
    Nat.testBit_shiftRight, Nat.testBit_xor] at *
  by_cases hi : d ≤ i <;> simp [hi] at * <;> grind

theorem move_hom (tag d : Nat) (h : (tag &&& (tag <<< d)) = 0) (a b : Nat) :
    moveBits tag d (a &&& b) = (moveBits tag d a &&& moveBits tag d b) ∧
    moveBits tag d (a ||| b) = (moveBits tag d a ||| moveBits tag d b) ∧
    moveBits tag d (a ^^^ b) = (moveBits tag d a ^^^ moveBits tag d b) := by
  refine ⟨?_, ?_, ?_⟩ <;> apply Nat.eq_of_testBit_eq <;> intro i <;>
    simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor, moved tag d i _ h] <;>
    split_ifs <;> simp

theorem move_zero (tag d : Nat) (h : (tag &&& (tag <<< d)) = 0) : moveBits tag d 0 = 0 := by
  apply Nat.eq_of_testBit_eq; intro i; rw [moved tag d i 0 h]; split_ifs <;> simp

def applyMoves (ms : List (Nat × Nat)) (w : Nat) : Nat :=
  ms.foldl (fun acc p => moveBits p.1 p.2 acc) w

def moveOK256 (p : Nat × Nat) : Bool :=
  (p.1 &&& (p.1 <<< p.2) == 0) && (moveBits p.1 p.2 mask256 == mask256)

theorem applyMoves_hom (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true) :
    (∀ a b, applyMoves ms (a &&& b) = applyMoves ms a &&& applyMoves ms b) ∧
    (∀ a b, applyMoves ms (a ||| b) = applyMoves ms a ||| applyMoves ms b) ∧
    (∀ a b, applyMoves ms (a ^^^ b) = applyMoves ms a ^^^ applyMoves ms b) ∧
    applyMoves ms 0 = 0 ∧ applyMoves ms mask256 = mask256 := by
  induction ms with
  | nil => exact ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, rfl, rfl⟩
  | cons p ps ih =>
    simp only [List.all_cons, Bool.and_eq_true, moveOK256, beq_iff_eq] at hok
    obtain ⟨⟨hz, hm⟩, hps⟩ := hok
    obtain ⟨hand, hor, hxor, h0, h256⟩ := ih hps
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro a b; simp only [applyMoves, List.foldl_cons, (move_hom p.1 p.2 hz a b).1]; exact hand _ _
    · intro a b; simp only [applyMoves, List.foldl_cons, (move_hom p.1 p.2 hz a b).2.1]; exact hor _ _
    · intro a b; simp only [applyMoves, List.foldl_cons, (move_hom p.1 p.2 hz a b).2.2]; exact hxor _ _
    · simp only [applyMoves, List.foldl_cons, move_zero p.1 p.2 hz]; exact h0
    · simp only [applyMoves, List.foldl_cons, hm]; exact h256

theorem move_invol (tag d w : Nat) (h : (tag &&& (tag <<< d)) = 0) :
    moveBits tag d (moveBits tag d w) = w := by
  apply Nat.eq_of_testBit_eq; intro i
  have ht := congrArg (fun v : Nat => v.testBit i) h
  simp only [Nat.testBit_and, Nat.zero_testBit] at ht
  rw [moved tag d i _ h]
  by_cases h1 : tag.testBit i = true
  · simp only [h1, ite_true, moved tag d (d + i) w h]
    have h2 : tag.testBit (d + i) = false := by
      have htd := congrArg (fun v : Nat => v.testBit (d + i)) h
      simp only [Nat.testBit_and, Nat.testBit_shiftLeft, Nat.zero_testBit] at htd
      have hge : d ≤ d + i := Nat.le_add_right d i
      have hsub : d + i - d = i := Nat.add_sub_cancel_left d i
      simp [hge, hsub, h1] at htd; exact htd
    have h3 : (tag <<< d).testBit (d + i) = true := by
      simp [Nat.testBit_shiftLeft, Nat.le_add_right, Nat.add_sub_cancel_left, h1]
    simp [h2, h3, Nat.add_sub_cancel_left]
  · simp only [h1, ite_false]
    by_cases h2 : (tag <<< d).testBit i = true
    · simp only [h2, ite_true, moved tag d (i - d) w h]
      rw [Nat.testBit_shiftLeft] at h2
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
      simp [h2.2, Nat.add_sub_of_le h2.1]
    · simp [h1, h2, moved tag d i w h]

theorem applyMoves_inj (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true) :
    Function.Injective (applyMoves ms) := by
  induction ms with
  | nil => intro a b h; exact h
  | cons p ps ih =>
    simp only [List.all_cons, Bool.and_eq_true, moveOK256, beq_iff_eq] at hok
    intro a b h
    simp only [applyMoves, List.foldl_cons] at h
    have h1 := ih hok.2 h
    have := congrArg (moveBits p.1 p.2) h1
    rwa [move_invol p.1 p.2 a hok.1.1, move_invol p.1 p.2 b hok.1.1] at this

theorem applyMoves_runD {d Y s} (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true)
    (hd : applyMoves ms d = d) (hY : applyMoves ms Y = Y) {ws} (h : RunD d Y s ws) :
    RunD d Y s (ws.map (applyMoves ms)) := by
  obtain ⟨hand, hor, hxor, h0, h256⟩ := applyMoves_hom ms hok
  have hinj := applyMoves_inj ms hok
  have hneg : ∀ a, applyMoves ms (negD d a) = negD d (applyMoves ms a) := fun a => by
    simp only [negD, hand, hxor, h256, hd]
  have hand' : ∀ a b, applyMoves ms (andD d a b) = andD d (applyMoves ms a) (applyMoves ms b) := fun a b => by
    simp only [andD, hand, hd]
  have hor' : ∀ a b, applyMoves ms (orD d a b) = orD d (applyMoves ms a) (applyMoves ms b) := fun a b => by
    simp only [orD, hand, hor, hd]
  rw [← hY]
  induction h using Run.fold with
  | done => exact Run.done
  | perm hp _ ih => exact Run.perm (hp.map _) ih
  | @one s a r save hne0 hned hnm _ ih =>
    have e1 : (negD d a :: kept save a r).map (applyMoves ms) =
        negD d (applyMoves ms a) :: kept save (applyMoves ms a) (r.map (applyMoves ms)) := by
      simp [kept_map, hneg]
    rw [e1] at ih
    refine Run.one save ?_ ?_ ?_ ih
    · intro e; rw [← hneg] at e; exact hne0 (hinj (e.trans h0.symm))
    · intro e; rw [← hneg] at e; exact hned (hinj (e.trans hd.symm))
    · rw [← hneg, ← List.map_cons, List.mem_map]; rintro ⟨x, hx, he⟩; exact hnm (hinj he ▸ hx)
  | @two s a b r conj ka kb hne0 hned hnm _ ih =>
    have eop : applyMoves ms (if conj then andD d a b else orD d a b) =
        (if conj then andD d (applyMoves ms a) (applyMoves ms b) else orD d (applyMoves ms a) (applyMoves ms b)) := by
      cases conj <;> simp [hand', hor']
    have e1 : ((if conj then andD d a b else orD d a b) :: kept ka a (kept kb b r)).map (applyMoves ms) =
        (if conj then andD d (applyMoves ms a) (applyMoves ms b) else orD d (applyMoves ms a) (applyMoves ms b)) ::
          kept ka (applyMoves ms a) (kept kb (applyMoves ms b) (r.map (applyMoves ms))) := by
      simp [kept_map, eop]
    rw [e1] at ih
    refine Run.two conj ka kb ?_ ?_ ?_ ih
    · intro e; rw [← eop] at e; exact hne0 (hinj (e.trans h0.symm))
    · intro e; rw [← eop] at e; exact hned (hinj (e.trans hd.symm))
    · rw [← eop, ← List.map_cons, ← List.map_cons, List.mem_map]; rintro ⟨x, hx, he⟩; exact hnm (hinj he ▸ hx)

theorem reach_map_moves (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true)
    {d1 d2 : Nat} (hd : applyMoves ms d2 = d1)
    {roots1 roots2 : List Nat} (hroots : ∀ r ∈ roots2, Avail d1 roots1 (applyMoves ms r)) :
    ∀ {p bank}, NatReach d2 roots2 p bank →
      ∃ bank', NatReach d1 roots1 p bank' ∧ ∀ v ∈ bank, Avail d1 bank' (applyMoves ms v) := by
  obtain ⟨hand, hor, hxor, h0, h256⟩ := applyMoves_hom ms hok
  have hav : ∀ {b b' w}, (∀ v ∈ b, Avail d1 b' (applyMoves ms v)) →
      Avail d2 b w → Avail d1 b' (applyMoves ms w) := by
    intro b b' w hbb hw
    rcases hw with (hz | h1) | ⟨v, hv, he⟩
    · exact Or.inl (Or.inl (by rw [← hd, ← hand, hz, h0]))
    · exact Or.inl (Or.inr (by rw [← hd, ← hand, h1]))
    · have hve : applyMoves ms v &&& d1 = applyMoves ms w &&& d1 := by rw [← hd, ← hand, ← hand, he]
      exact avail_of_eq hve (hbb v hv)
  intro p
  induction p with
  | zero =>
    intro bank hr; subst hr
    exact ⟨roots1, rfl, hroots⟩
  | succ p ih =>
    intro bank hr
    rcases hr with ⟨b, a, rfl, hrb, ha⟩ | ⟨b, a, c, op, rfl, hrb, ha, hc⟩
    · obtain ⟨b', hrb', hbb⟩ := ih hrb
      have ha' := hav hbb ha
      refine ⟨negD d1 (applyMoves ms a) :: b', Or.inl ⟨b', applyMoves ms a, rfl, hrb', ha'⟩, ?_⟩
      intro v hv; rcases List.mem_cons.1 hv with rfl | hv
      · exact Or.inr ⟨negD d1 (applyMoves ms a), List.mem_cons_self, by simp only [negD, hand, hxor, h256, hd]⟩
      · exact avail_cons _ _ (hbb v hv)
    · obtain ⟨b', hrb', hbb⟩ := ih hrb
      have ha' := hav hbb ha; have hc' := hav hbb hc
      refine ⟨binD d1 op (applyMoves ms a) (applyMoves ms c) :: b',
        Or.inr ⟨b', applyMoves ms a, applyMoves ms c, op, rfl, hrb', ha', hc'⟩, ?_⟩
      intro v hv; rcases List.mem_cons.1 hv with rfl | hv
      · exact Or.inr ⟨binD d1 op (applyMoves ms a) (applyMoves ms c), List.mem_cons_self, by
          cases op <;> simp only [binD, andD, orD, hand, hor, hd, ite_true, ite_false, Bool.false_eq_true]⟩
      · exact avail_cons _ _ (hbb v hv)

theorem lower_iso {d1 d2 T1 T2 L : Nat} {roots1 roots2 : List Nat}
    (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true)
    (hd : applyMoves ms d2 = d1) (hT : applyMoves ms T2 = T1)
    (hroots : roots2.all (fun r => availB d1 roots1 (applyMoves ms r)) = true)
    (h1 : Lower d1 roots1 T1 L) : Lower d2 roots2 T2 L := by
  obtain ⟨hand, _, _, h0, _⟩ := applyMoves_hom ms hok
  have hr : ∀ r ∈ roots2, Avail d1 roots1 (applyMoves ms r) := fun r hr =>
    (availB_iff _ _ _).1 (List.all_eq_true.1 hroots r hr)
  intro p bank hreach ha
  obtain ⟨bank', hrb', hbb⟩ := reach_map_moves ms hok hd hr hreach
  apply h1 p bank' hrb'
  rcases ha with (hz | ho) | ⟨v, hv, he⟩
  · exact Or.inl (Or.inl (by rw [← hT, ← hd, ← hand, hz, h0]))
  · exact Or.inl (Or.inr (by rw [← hT, ← hd, ← hand, ho]))
  · have hve : applyMoves ms v &&& d1 = T1 &&& d1 := by rw [← hT, ← hd, ← hand, ← hand, he]
    exact avail_of_eq hve (hbb v hv)

-- lower_slice!
def pairOK (d T : Nat) (p : Nat × Nat) : Bool :=
  d.testBit p.1 && d.testBit p.2 && (T.testBit p.1 != T.testBit p.2)

def essOK (d T : Nat) (roots : List Nat) (a : Nat) (p : Nat × Nat) : Bool :=
  pairOK d T p && roots.all (fun v => (v == a) || (v.testBit p.1 == v.testBit p.2))

theorem countP_ge_sublist (p : Nat → Bool) {xs ys : List Nat}
    (hnd : xs.Nodup) (hsub : ∀ a ∈ xs, a ∈ ys) (hall : ∀ a ∈ xs, p a = true) :
    xs.length ≤ ys.countP p := by
  induction xs generalizing ys with
  | nil => simp
  | cons a xs ih =>
    have ⟨hna, hnd'⟩ := List.nodup_cons.1 hnd
    have ham : a ∈ ys := hsub a List.mem_cons_self
    have hperm : ys.Perm (a :: ys.erase a) := List.perm_cons_erase ham
    rw [hperm.countP_eq, List.countP_cons, hall a List.mem_cons_self]
    have ih' := ih hnd' (fun x hx => by
      have hne : x ≠ a := fun e => hna (e ▸ hx)
      exact (List.mem_erase_of_ne hne).2 (hsub x (List.mem_cons_of_mem _ hx)))
      (fun x hx => hall x (List.mem_cons_of_mem _ hx))
    simp only [ite_true, List.length_cons]
    omega

theorem lower_slice {d dSub T TSub L : Nat} {roots rootsSub : List Nat}
    (hd : d &&& mask256 = d) (hdSub : dSub &&& mask256 = dSub) (hsub : dSub &&& d = dSub)
    (hT : T &&& dSub = TSub &&& dSub)
    (hnc : isConstB d T = false) (hncSub : isConstB dSub TSub = false)
    (hcov : roots.all (availB dSub rootsSub) = true)
    (singles : List (Nat × Nat × Nat))
    (hs_nd : (singles.map Prod.fst).Nodup)
    (hs_ok : singles.all (fun e => isConstB dSub e.1 && essOK d (T &&& d) (roots.map (· &&& d)) e.1 e.2) = true)
    (hprior : Lower dSub rootsSub TSub L) :
    Lower d roots T (L + singles.length) := by
  have hnc' : ¬ IsConst d T := fun h => by rw [(isConstB_iff _ _).2 h] at hnc; contradiction
  have hncSub' : ¬ IsConst dSub (T &&& d) := by
    intro h
    have e : (T &&& d) &&& dSub = TSub &&& dSub := by
      rw [Nat.and_assoc, Nat.and_comm d dSub, hsub, hT]
    rcases h with h0 | h1
    · exact absurd ((isConstB_iff _ _).2 (Or.inl (e.symm.trans h0))) (by simp [hncSub])
    · exact absurd ((isConstB_iff _ _).2 (Or.inr (e.symm.trans h1))) (by simp [hncSub])
  intro p bank hr ha
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run hd hnc' hr ha
  have hws_av : ∀ w ∈ ws, Avail dSub rootsSub w := by
    intro w hw
    obtain ⟨r, hr_m, rfl⟩ := List.mem_map.1 (hws_sub w hw)
    have hav := (availB_iff _ _ _).1 (List.all_eq_true.1 hcov r hr_m)
    exact avail_of_eq (by rw [Nat.and_assoc, Nat.and_comm d dSub, hsub]) hav
  obtain ⟨q, next, hq, ht, hle⟩ := contraction hdSub hsub hncSub' hrun (p := 0) (bank := rootsSub) rfl hws_av
  have hTSub_av : Avail dSub next TSub := avail_of_eq (by
    rw [Nat.and_assoc, Nat.and_comm d dSub, hsub, hT]) ht
  have hL : L ≤ q := hprior q next hq hTSub_av
  have hsin_mem : ∀ a ∈ singles.map Prod.fst, a ∈ ws := by
    intro a ha
    obtain ⟨⟨a', r1, r2⟩, hm, rfl⟩ := List.mem_map.1 ha
    have hok := List.all_eq_true.1 hs_ok (a', r1, r2) hm
    simp only [Bool.and_eq_true, essOK, pairOK, bne_iff_ne, List.all_eq_true, Bool.or_eq_true, beq_iff_eq] at hok
    obtain ⟨_, ⟨⟨hr1, hr2⟩, hdiff⟩, hiso⟩ := hok
    by_contra hnot
    apply hdiff
    apply runD_bits hd hrun r1 r2 hr1 hr2
    intro w hw
    rcases hiso w (hws_sub w hw) with rfl | heq
    · exact absurd hw hnot
    · exact heq
  have hsin_const : ∀ a ∈ singles.map Prod.fst, isConstB dSub a = true := by
    intro a ha
    obtain ⟨⟨a', r1, r2⟩, hm, rfl⟩ := List.mem_map.1 ha
    have hok := List.all_eq_true.1 hs_ok _ hm
    simp only [Bool.and_eq_true] at hok
    exact hok.1
  have hcnt := countP_ge_sublist (isConstB dSub) hs_nd hsin_mem hsin_const
  simp only [List.length_map] at hcnt
  omega

-- poolCut (compact 52-bit hint!) + covers + eval6 + bar!
def runChoices (d : Nat) (pool : List Nat) : Nat → Nat → Option (List Nat)
  | 0, _ => some pool
  | p + 1, bits =>
    let code := bits &&& 1023
    let op := code &&& 3
    let ia := (code >>> 2) &&& 15
    let ib := (code >>> 6) &&& 15
    if ia < pool.length && (op == 2 || ib < pool.length) then
      let a := pool.getD ia 0
      let b := pool.getD ib 0
      let w := if op == 2 then negD d a else binD d (op == 1) a b
      runChoices d (pool ++ [w]) p (bits >>> 10)
    else none

theorem getD_mem {xs : List Nat} {i : Nat} (hi : i < xs.length) : xs.getD i 0 ∈ xs := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  exact List.getElem_mem hi

theorem runChoices_sound {d : Nat} {roots : List Nat} :
    ∀ (p bits q : Nat) (bank pool result : List Nat),
      NatReach d roots q bank →
      (∀ v ∈ pool, Avail d bank v) →
      runChoices d pool p bits = some result →
      ∃ bank', NatReach d roots (q + p) bank' ∧ ∀ v ∈ result, Avail d bank' v
  | 0, _, q, bank, pool, result, hr, hsup, hok => by
    simp only [runChoices, Option.some.injEq] at hok; subst hok; exact ⟨bank, hr, hsup⟩
  | p + 1, bits, q, bank, pool, result, hr, hsup, hok => by
    simp only [runChoices] at hok
    split at hok
    · rename_i hcond
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq] at hcond
      obtain ⟨hia, hopb⟩ := hcond
      set code := bits &&& 1023
      set op := code &&& 3
      set ia := (code >>> 2) &&& 15
      set ib := (code >>> 6) &&& 15
      set a := pool.getD ia 0
      set b := pool.getD ib 0
      set w := if op == 2 then negD d a else binD d (op == 1) a b
      have ha : Avail d bank a := hsup a (getD_mem hia)
      have hr1 : NatReach d roots (q + 1) (w :: bank) := by
        by_cases h2 : op = 2
        · simp only [w, h2, beq_self_eq_true, ite_true]
          exact Or.inl ⟨bank, a, rfl, hr, ha⟩
        · have hib : ib < pool.length := hopb.resolve_left h2
          have hb : Avail d bank b := hsup b (getD_mem hib)
          simp only [w, h2, beq_iff_eq, ite_false]
          exact Or.inr ⟨bank, a, b, (op == 1), rfl, hr, ha, hb⟩
      have hsup1 : ∀ v ∈ pool ++ [w], Avail d (w :: bank) v := by
        intro v hv; rcases List.mem_append.1 hv with hv | hv
        · exact avail_cons _ _ (hsup v hv)
        · rw [List.mem_singleton.1 hv]; exact Or.inr ⟨w, List.mem_cons_self, rfl⟩
      obtain ⟨bank', hrb', hsb'⟩ := runChoices_sound p (bits >>> 10) (q + 1) (w :: bank) (pool ++ [w]) result hr1 hsup1 hok
      exact ⟨bank', by simpa [Nat.add_assoc, Nat.add_comm 1] using hrb', hsb'⟩
    · contradiction

def checkCutEntry (dSub : Nat) (rootsSub : List Nat) (LSub s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  let p := (hint >>> 8) &&& 15
  decide (s + p < LSub + ws.countP (isConstB dSub)) &&
  match runChoices dSub rootsSub p (hint >>> 12) with
  | none => false
  | some pool => ws.all (availB dSub pool)

theorem checkCutEntry_sound {d dSub T TSub LSub s : Nat} {rootsSub ws : List Nat}
    (hdSub : dSub &&& mask256 = dSub) (hsub : dSub &&& d = dSub)
    (hT : T &&& dSub = TSub &&& dSub) (hncSub : isConstB dSub TSub = false)
    (hprior : Lower dSub rootsSub TSub LSub) (hint : Nat)
    (hchk : checkCutEntry dSub rootsSub LSub s ws hint = true) :
    ¬ RunD d (T &&& d) s ws := by
  intro hrun
  simp only [checkCutEntry, Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨hineq, hmatch⟩ := hchk
  cases hrc : runChoices dSub rootsSub ((hint >>> 8) &&& 15) (hint >>> 12) with
  | none => rw [hrc] at hmatch; contradiction
  | some pool =>
    rw [hrc] at hmatch
    have hsup0 : ∀ v ∈ rootsSub, Avail dSub rootsSub v := fun v hv => Or.inr ⟨v, hv, rfl⟩
    obtain ⟨bank, hrb, hsb⟩ := runChoices_sound _ _ 0 rootsSub rootsSub pool rfl hsup0 hrc
    simp only [Nat.zero_add] at hrb
    have hws_av : ∀ w ∈ ws, Avail dSub bank w := by
      intro w hw
      have hav := (availB_iff _ _ _).1 (List.all_eq_true.1 hmatch w hw)
      rcases hav with hc | ⟨v, hv, he⟩
      · exact Or.inl hc
      · exact avail_of_eq he (hsb v hv)
    have hnc' : ¬ IsConst dSub (T &&& d) := by
      intro h; have e : (T &&& d) &&& dSub = TSub &&& dSub := by rw [Nat.and_assoc, Nat.and_comm d dSub, hsub, hT]
      rcases h with h0 | h1
      · exact absurd ((isConstB_iff _ _).2 (Or.inl (e.symm.trans h0))) (by simp [hncSub])
      · exact absurd ((isConstB_iff _ _).2 (Or.inr (e.symm.trans h1))) (by simp [hncSub])
    obtain ⟨q, next, hq, ht, hle⟩ := contraction hdSub hsub hnc' hrun hrb hws_av
    have hL := hprior q next hq (avail_of_eq (by rw [Nat.and_assoc, Nat.and_comm d dSub, hsub, hT]) ht)
    omega

-- covers, eval6, hw256, hk, bsr, bar, bar_all!
def coversP (pairs : List (Nat × Nat)) (s : Nat) (ws : List Nat) : Bool :=
  if ws.length == s + 1 then
    pairs.all (fun p => ws.any (fun w => !w.testBit p.1 && w.testBit p.2))
  else
    pairs.all (fun p => ws.any (fun w => w.testBit p.1 != w.testBit p.2))

theorem coversP_ok {d T s : Nat} (hd : d &&& mask256 = d)
    (pairs : List (Nat × Nat))
    (hpairs : pairs.all (fun p => d.testBit p.1 && d.testBit p.2 && !(T &&& d).testBit p.1 && (T &&& d).testBit p.2) = true)
    {ws : List Nat} (h : RunD d (T &&& d) s ws) : coversP pairs s ws = true := by
  unfold coversP
  by_cases hl : ws.length = s + 1
  · simp only [hl, beq_self_eq_true, ite_true, List.all_eq_true, List.any_eq_true]
    intro ⟨u, v⟩ hm
    have hp := List.all_eq_true.1 hpairs (u, v) hm
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp
    by_contra! hall
    have hle := runD_bits_le h hl v u hp.1.1.2 hp.1.1.1 (fun w hw => by
      have hbad := hall w hw
      cases hu : w.testBit u <;> cases hv : w.testBit v <;> simp_all)
    rw [hp.1.2, hp.2] at hle; contradiction
  · simp only [hl, beq_iff_eq, ite_false, List.all_eq_true, List.any_eq_true, bne_iff_ne]
    intro ⟨u, v⟩ hm
    have hp := List.all_eq_true.1 hpairs (u, v) hm
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp
    by_contra! hall
    have heq := runD_bits hd h u v hp.1.1.1 hp.1.1.2 hall
    rw [hp.1.2, hp.2] at heq; contradiction

def unorientedCov (pairs : List (Nat × Nat)) (ws : List Nat) : Bool :=
  pairs.all (fun p => ws.any (fun w => w.testBit p.1 != w.testBit p.2))

theorem unorientedCov_ok {d T s : Nat} (hd : d &&& mask256 = d)
    (pairs : List (Nat × Nat))
    (hpairs : pairs.all (fun p => d.testBit p.1 && d.testBit p.2 && !(T &&& d).testBit p.1 && (T &&& d).testBit p.2) = true)
    {ws : List Nat} (h : RunD d (T &&& d) s ws) : unorientedCov pairs ws = true := by
  simp only [unorientedCov, List.all_eq_true, List.any_eq_true, bne_iff_ne]
  intro ⟨u, v⟩ hm
  have hp := List.all_eq_true.1 hpairs (u, v) hm
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp
  by_contra! hall
  have heq := runD_bits hd h u v hp.1.1.1 hp.1.1.2 hall
  rw [hp.1.2, hp.2] at heq; contradiction

-- Fast bitmask-decorated covers (150x faster than per-pair testBit!)
def maskP (m : Nat) : Nat := 2 ^ m - 1

def projBit (rs : List Nat) (w : Nat) : Nat :=
  rs.foldr (fun r acc => (acc <<< 1) ||| (if w.testBit r then 1 else 0)) 0

theorem projBit_testBit (rs : List Nat) (w : Nat) (i : Nat) :
    (projBit rs w).testBit i = if h : i < rs.length then w.testBit rs[i] else false := by
  induction rs generalizing i with
  | nil => simp [projBit]
  | cons r rs ih =>
    cases i with
    | zero =>
      simp only [projBit, List.foldr_cons, Nat.testBit_or, Nat.testBit_shiftLeft,
        Nat.not_le.2 Nat.zero_lt_one, decide_false, Bool.false_and, Bool.false_or,
        List.length_cons, Nat.zero_lt_succ, dite_true, List.getElem_cons_zero]
      cases w.testBit r <;> simp
    | succ i =>
      simp only [projBit, List.foldr_cons, Nat.testBit_or, Nat.testBit_shiftLeft,
        Nat.succ_le_succ (Nat.zero_le i), decide_true, Bool.true_and, Nat.add_sub_cancel,
        List.length_cons, Nat.succ_lt_succ_iff, List.getElem_cons_succ]
      have h1 : (if w.testBit r = true then 1 else 0).testBit (i + 1) = false := by
        cases w.testBit r <;> simp [Nat.testBit_succ]
      rw [h1, Bool.or_false]; exact ih i

theorem projBit_negD {dm : Nat} (hd : dm &&& mask256 = dm) {rs : List Nat}
    (hrs : ∀ r ∈ rs, dm.testBit r = true) (w : Nat) :
    projBit rs (negD dm w) = projBit rs w ^^^ maskP rs.length := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [projBit_testBit, Nat.testBit_xor, projBit_testBit, maskP, Nat.testBit_two_pow_sub_one]
  by_cases hi : i < rs.length
  · have hdr := hrs rs[i] (List.getElem_mem hi)
    have hmr : mask256.testBit rs[i] = true := by
      have := congrArg (fun v => v.testBit rs[i]) hd; simp [Nat.testBit_and, hdr] at this; exact this
    simp [hi, negD, hdr, hmr]
  · simp [hi]

theorem projBit_andD {dm : Nat} {rs : List Nat} (hrs : ∀ r ∈ rs, dm.testBit r = true) (a b : Nat) :
    projBit rs (andD dm a b) = projBit rs a &&& projBit rs b := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [projBit_testBit, Nat.testBit_and, projBit_testBit, projBit_testBit]
  by_cases hi : i < rs.length
  · simp [hi, andD, hrs rs[i] (List.getElem_mem hi)]
  · simp [hi]

theorem projBit_orD {dm : Nat} {rs : List Nat} (hrs : ∀ r ∈ rs, dm.testBit r = true) (a b : Nat) :
    projBit rs (orD dm a b) = projBit rs a ||| projBit rs b := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [projBit_testBit, Nat.testBit_or, projBit_testBit, projBit_testBit]
  by_cases hi : i < rs.length
  · simp [hi, orD, hrs rs[i] (List.getElem_mem hi)]
  · simp [hi]

theorem foldl_or_testBit {α : Type} (g : α → Nat) (xs : List α) (acc i : Nat) :
    (xs.foldl (fun a x => a ||| g x) acc).testBit i = (acc.testBit i || xs.any (fun x => (g x).testBit i)) := by
  induction xs generalizing acc with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, ih, Nat.testBit_or, List.any_cons, Bool.or_assoc]

def coversD (mp s : Nat) (dws : List (Nat × Nat × Nat)) : Bool :=
  if dws.length == s + 1 then
    dws.foldl (fun acc d => acc ||| ((d.2.1 ^^^ mp) &&& d.2.2)) 0 == mp
  else
    dws.foldl (fun acc d => acc ||| (d.2.1 ^^^ d.2.2)) 0 == mp

theorem coversD_eq (pairs : List (Nat × Nat)) (s : Nat) (ws : List Nat) :
    coversD (maskP pairs.length) s (ws.map (fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w))) =
      coversP pairs s ws := by
  set r1s := pairs.map Prod.fst
  set r2s := pairs.map Prod.snd
  set mp := maskP pairs.length
  have hr1 : r1s.length = pairs.length := List.length_map _
  have hr2 : r2s.length = pairs.length := List.length_map _
  unfold coversD coversP
  simp only [List.length_map]
  split
  · apply Bool.eq_iff_iff.2
    rw [beq_iff_eq, List.all_eq_true]
    constructor
    · intro heq pr hpr
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hpr
      have hb := congrArg (fun v => v.testBit i) heq
      rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, List.any_map] at hb
      simp only [mp, maskP, Nat.testBit_two_pow_sub_one, hi, decide_true] at hb
      obtain ⟨w, hw, hwt⟩ := List.any_eq_true.1 hb
      simp only [Function.comp_def, Nat.testBit_and, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_true,
        Nat.testBit_two_pow_sub_one, decide_true, Bool.xor_true] at hwt
      exact List.any_eq_true.2 ⟨w, hw, by simpa [r1s, r2s] using hwt⟩
    · intro hall
      apply Nat.eq_of_testBit_eq; intro i
      rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, List.any_map]
      simp only [mp, maskP, Nat.testBit_two_pow_sub_one]
      by_cases hi : i < pairs.length
      · simp only [hi, decide_true]
        obtain ⟨w, hw, hwt⟩ := List.any_eq_true.1 (hall pairs[i] (List.getElem_mem hi))
        exact List.any_eq_true.2 ⟨w, hw, by
          simp only [Function.comp_def, Nat.testBit_and, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_true,
            Nat.testBit_two_pow_sub_one, decide_true, Bool.xor_true, r1s, r2s, List.getElem_map]
          exact hwt⟩
      · simp only [hi, decide_false, List.any_eq_false]
        intro w _
        simp only [Function.comp_def, Nat.testBit_and, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_false,
          Nat.testBit_two_pow_sub_one, decide_false, Bool.xor_false, Bool.and_false, not_false_eq_true, Bool.false_eq_true]
  · apply Bool.eq_iff_iff.2
    rw [beq_iff_eq, List.all_eq_true]
    constructor
    · intro heq pr hpr
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hpr
      have hb := congrArg (fun v => v.testBit i) heq
      rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, List.any_map] at hb
      simp only [mp, maskP, Nat.testBit_two_pow_sub_one, hi, decide_true] at hb
      obtain ⟨w, hw, hwt⟩ := List.any_eq_true.1 hb
      simp only [Function.comp_def, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_true] at hwt
      exact List.any_eq_true.2 ⟨w, hw, by simpa [r1s, r2s, bne] using hwt⟩
    · intro hall
      apply Nat.eq_of_testBit_eq; intro i
      rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, List.any_map]
      simp only [mp, maskP, Nat.testBit_two_pow_sub_one]
      by_cases hi : i < pairs.length
      · simp only [hi, decide_true]
        obtain ⟨w, hw, hwt⟩ := List.any_eq_true.1 (hall pairs[i] (List.getElem_mem hi))
        exact List.any_eq_true.2 ⟨w, hw, by
          simp only [Function.comp_def, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_true, r1s, r2s, List.getElem_map]
          simpa [bne] using hwt⟩
      · simp only [hi, decide_false, List.any_eq_false]
        intro w _
        simp only [Function.comp_def, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_false,
          Bool.xor_false, Bool.false_eq_true, not_false_eq_true]

theorem erase_map_inj {α β : Type} [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β]
    (f : α → β) (hinj : Function.Injective f) (xs : List α) (a : α) :
    (xs.map f).erase (f a) = (xs.erase a).map f := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.erase_cons]
    by_cases h : x = a
    · subst h; simp
    · have hf : (f x == f a) = false := beq_false_of_ne (fun e => h (hinj e))
      have hx : (x == a) = false := beq_false_of_ne h
      simp [hf, hx, ih]

def value6 (a b c d e f : Bool) : Nat :=
  let x := b.toNat + c.toNat
  let y := (!e).toNat + (!f).toNat
  if a then (if d then y else max x (max y (x + y - 1))) else (if d then 0 else x)

theorem value6_and : ∀ a b c d e f g h i j l m : Bool,
    value6 (a && g) (b && h) (c && i) (d && j) (e && l) (f && m)
      ≤ value6 a b c d e f + value6 g h i j l m := by decide +kernel

theorem value6_or : ∀ a b c d e f g h i j l m : Bool,
    value6 (a || g) (b || h) (c || i) (d || j) (e || l) (f || m)
      ≤ value6 a b c d e f + value6 g h i j l m := by decide +kernel

theorem score_bound {d y s ws} (h : RunD d y s ws) (hl : ws.length = s + 1)
    (v : Nat → Nat) (hand : ∀ a b, v (andD d a b) ≤ v a + v b)
    (hor : ∀ a b, v (orD d a b) ≤ v a + v b) : v y ≤ (ws.map v).sum := by
  induction h using Run.fold with
  | done => simp
  | perm p _ ih => rw [← (p.map v).sum_eq]; exact ih (p.length_eq.trans hl)
  | one save _ _ _ h _ => have hh := run_len h; cases save <;> simp [kept] at hh hl <;> omega
  | two conj ka kb _ _ _ h ih =>
    have hh := run_len h; cases ka <;> cases kb <;> simp [kept] at hh hl <;> try omega
    have ih' := ih (by simp [kept]; omega)
    cases conj <;> simp [kept] at ih' ⊢ <;>
      first | grw [← Nat.add_assoc, ← hand]; exact ih' | grw [← Nat.add_assoc, ← hor]; exact ih'

def eval6 (a b c d e f v : Nat) := value6 (v.testBit a) (v.testBit b) (v.testBit c)
    (v.testBit d) (v.testBit e) (v.testBit f)

theorem eval6_bound {dm y s ws} (h : RunD dm y s ws) (hl : ws.length = s + 1)
    (a b c d e f : Nat)
    (ha : dm.testBit a = true) (hb : dm.testBit b = true) (hc : dm.testBit c = true)
    (hd : dm.testBit d = true) (he : dm.testBit e = true) (hf : dm.testBit f = true) :
    eval6 a b c d e f y ≤ (ws.map (eval6 a b c d e f)).sum := by
  apply score_bound h hl
  · intro v w
    simpa only [eval6, andD, Nat.testBit_and, ha, hb, hc, hd, he, hf, Bool.and_true] using value6_and
      (v.testBit a) (v.testBit b) (v.testBit c) (v.testBit d) (v.testBit e) (v.testBit f)
      (w.testBit a) (w.testBit b) (w.testBit c) (w.testBit d) (w.testBit e) (w.testBit f)
  · intro v w
    simpa only [eval6, orD, Nat.testBit_and, Nat.testBit_or, ha, hb, hc, hd, he, hf, Bool.and_true] using value6_or
      (v.testBit a) (v.testBit b) (v.testBit c) (v.testBit d) (v.testBit e) (v.testBit f)
      (w.testBit a) (w.testBit b) (w.testBit c) (w.testBit d) (w.testBit e) (w.testBit f)

def sumBelow (v : Nat → Nat) : List Nat → Nat → Bool
  | [], n => n != 0
  | w :: ws, n => decide (v w < n) && sumBelow v ws (n - v w)

theorem sumBelow_iff (v : Nat → Nat) (ws : List Nat) (n : Nat) :
    sumBelow v ws n = true ↔ (ws.map v).sum < n := by
  induction ws generalizing n with
  | nil => simp [sumBelow]
  | cons w ws ih => rw [sumBelow, Bool.and_eq_true, decide_eq_true_eq, ih, List.map_cons, List.sum_cons]; omega

def scoreCheck (dm y s : Nat) (ws : List Nat) (code : Nat) : Bool :=
  let a := code &&& 255
  let b := (code >>> 8) &&& 255
  let c := (code >>> 16) &&& 255
  let d := (code >>> 24) &&& 255
  let e := (code >>> 32) &&& 255
  let f := (code >>> 40) &&& 255
  dm.testBit a && dm.testBit b && dm.testBit c && dm.testBit d && dm.testBit e && dm.testBit f &&
    ws.length == s + 1 && sumBelow (eval6 a b c d e f) ws (eval6 a b c d e f y)

theorem scoreCheck_no {dm y s ws} (h : RunD dm y s ws) (code : Nat) :
    scoreCheck dm y s ws code = false := by
  unfold scoreCheck
  by_cases hok : dm.testBit (code &&& 255) = true ∧ dm.testBit ((code >>> 8) &&& 255) = true ∧
      dm.testBit ((code >>> 16) &&& 255) = true ∧ dm.testBit ((code >>> 24) &&& 255) = true ∧
      dm.testBit ((code >>> 32) &&& 255) = true ∧ dm.testBit ((code >>> 40) &&& 255) = true ∧
      ws.length = s + 1
  · obtain ⟨ha, hb, hc, hd, he, hf, hl⟩ := hok
    simp only [ha, hb, hc, hd, he, hf, hl, beq_self_eq_true, Bool.true_and]
    by_contra hbad
    have hsum := (sumBelow_iff _ _ _).1 (Bool.eq_true_of_not_eq_false hbad)
    exact (Nat.not_lt_of_ge (eval6_bound h hl _ _ _ _ _ _ ha hb hc hd he hf)) hsum
  · by_contra hbad
    have ht := Bool.eq_true_of_not_eq_false hbad
    simp only [Bool.and_eq_true, beq_iff_eq] at ht
    exact hok ⟨ht.1.1.1.1.1.1.1, ht.1.1.1.1.1.1.2, ht.1.1.1.1.1.2, ht.1.1.1.1.2, ht.1.1.1.2, ht.1.1.2, ht.1.2⟩

def scr (dm y s : Nat) (pool : List Nat) (zs : List Nat) : Bool :=
  zs.length == s + 1 && pool.any (scoreCheck dm y s zs)

theorem scr_no {dm y s : Nat} (pool : List Nat) {zs : List Nat}
    (h : RunD dm y s zs) : scr dm y s pool zs = false := by
  unfold scr; rw [Bool.and_eq_false_iff]; right; rw [List.any_eq_false]
  intro x _; rw [scoreCheck_no h x]; simp

def nextD (dm : Nat) (slack : Nat) (ws : List Nat) (f : List Nat → Bool) : Bool :=
  ws.any fun a =>
    let ra := ws.erase a
    (slack ≥ 1 &&
      (let w := negD dm a
       w != 0 && w != dm && !(ws.contains w) &&
         (f (w :: ra) || (slack ≥ 2 && f (w :: a :: ra))))) ||
    ra.any fun b =>
      a ≤ b && (let r := ra.erase b
        [false, true].any fun conj =>
          let w := if conj then andD dm a b else orD dm a b
          w != 0 && w != dm && !(ws.contains w) &&
            (f (w :: r) || (slack ≥ 1 && (f (w :: a :: r) || f (w :: b :: r))) ||
              (slack ≥ 2 && f (w :: a :: b :: r))))

theorem nextD_one {dm y a rest} {save : Bool} {s ws} (p : (a :: rest).Perm ws)
    (h0 : negD dm a ≠ 0) (hd : negD dm a ≠ dm) (hnm : negD dm a ∉ (a :: rest))
    (h : RunD dm y s (negD dm a :: kept save a rest))
    (f : List Nat → Bool) (hf : ∀ ys, RunD dm y s ys → f ys = true) :
    nextD dm (s + 2 - ws.length) ws f = true := by
  have ha := p.mem_iff.1 List.mem_cons_self
  have pr : rest.Perm (ws.erase a) := (p.trans (List.perm_cons_erase ha)).cons_inv
  have hh := run_len h; have hl := p.length_eq; simp only [List.length_cons] at hl hh
  have hsl : 1 ≤ s + 2 - ws.length := by cases save <;> simp [kept] at hh <;> omega
  have hnc : ws.contains (negD dm a) = false := by
    cases h : ws.contains (negD dm a) with
    | false => rfl
    | true => exact absurd (p.mem_iff.2 (by simpa using h)) hnm
  have h0b : (negD dm a != 0) = true := bne_iff_ne.2 h0
  have hdb : (negD dm a != dm) = true := bne_iff_ne.2 hd
  apply List.any_eq_true.2 ⟨a, ha, ?_⟩
  rw [Bool.or_eq_true]; left; rw [Bool.and_eq_true]; refine ⟨decide_eq_true hsl, ?_⟩
  simp only [h0b, hdb, hnc, Bool.not_false, Bool.true_and]
  have ht := hf _ (Run.perm ((keep_perm pr save a).cons _) h)
  cases save with
  | false => simp [kept] at ht; simp [ht]
  | true => simp [kept] at ht hh; simp [ht, show 2 ≤ s + 2 - ws.length by omega]

theorem nextD_two_sorted {dm y a b rest} {conj ka kb : Bool} {s ws} (hab : a ≤ b)
    (p : (a :: b :: rest).Perm ws)
    (h0 : (if conj then andD dm a b else orD dm a b) ≠ 0)
    (hd : (if conj then andD dm a b else orD dm a b) ≠ dm)
    (hnm : (if conj then andD dm a b else orD dm a b) ∉ (a :: b :: rest))
    (h : RunD dm y s ((if conj then andD dm a b else orD dm a b) :: kept ka a (kept kb b rest)))
    (f : List Nat → Bool) (hf : ∀ ys, RunD dm y s ys → f ys = true) :
    nextD dm (s + 2 - ws.length) ws f = true := by
  have ha := p.mem_iff.1 List.mem_cons_self
  have pp := (p.trans (List.perm_cons_erase ha)).cons_inv
  have hb := pp.mem_iff.1 List.mem_cons_self
  have pr := (pp.trans (List.perm_cons_erase hb)).cons_inv
  have hh := run_len h; have hl := p.length_eq; simp only [List.length_cons] at hl hh
  have hnc : ws.contains (if conj then andD dm a b else orD dm a b) = false := by
    cases h : ws.contains (if conj then andD dm a b else orD dm a b) with
    | false => rfl
    | true => exact absurd (p.mem_iff.2 (by simpa using h)) hnm
  have h0b : ((if conj then andD dm a b else orD dm a b) != 0) = true := bne_iff_ne.2 h0
  have hdb : ((if conj then andD dm a b else orD dm a b) != dm) = true := bne_iff_ne.2 hd
  apply List.any_eq_true.2 ⟨a, ha, ?_⟩
  rw [Bool.or_eq_true]; right; apply List.any_eq_true.2 ⟨b, hb, ?_⟩
  rw [Bool.and_eq_true]; refine ⟨decide_eq_true hab, ?_⟩
  apply List.any_eq_true.2 ⟨conj, by cases conj <;> simp, ?_⟩
  simp only [h0b, hdb, hnc, Bool.not_false, Bool.true_and]
  have ht := hf _ (Run.perm ((keep_perm (keep_perm pr kb b) ka a).cons _) h)
  cases ka <;> cases kb <;> simp [kept] at ht hh <;>
    simp only [ht, Bool.true_or, Bool.or_true, Bool.and_true] <;>
    first | (simp [show 2 ≤ s + 2 - ws.length by omega]) | (simp [show 1 ≤ s + 2 - ws.length by omega])

theorem nextD_two {dm y a b rest} {conj ka kb : Bool} {s ws} (p : (a :: b :: rest).Perm ws)
    (h0 : (if conj then andD dm a b else orD dm a b) ≠ 0)
    (hd : (if conj then andD dm a b else orD dm a b) ≠ dm)
    (hnm : (if conj then andD dm a b else orD dm a b) ∉ (a :: b :: rest))
    (h : RunD dm y s ((if conj then andD dm a b else orD dm a b) :: kept ka a (kept kb b rest)))
    (f : List Nat → Bool) (hf : ∀ ys, RunD dm y s ys → f ys = true) :
    nextD dm (s + 2 - ws.length) ws f = true := by
  rcases le_total a b with hab | hba
  · exact nextD_two_sorted hab p h0 hd hnm h f hf
  · have he : (if conj then andD dm a b else orD dm a b) = (if conj then andD dm b a else orD dm b a) := by
      cases conj <;> simp [andD, orD, Nat.and_comm, Nat.or_comm]
    have hnm' : (if conj then andD dm b a else orD dm b a) ∉ (b :: a :: rest) := by
      rw [← he]; intro hm; exact hnm ((List.Perm.swap _ _ _).mem_iff.1 hm)
    apply nextD_two_sorted (conj := conj) (ka := kb) (kb := ka) hba ((List.Perm.swap _ _ _).trans p)
      (he ▸ h0) (he ▸ hd) hnm' _ f hf
    rw [he] at h; apply Run.perm (List.Perm.cons _ ?_) h
    cases ka <;> cases kb <;> simp [kept]; exact List.Perm.swap _ _ _

theorem nextD_complete {dm y t ws} (h : RunD dm y t ws) :
    ∀ s, t = s + 1 → ∀ zs, ws.Perm zs → ∀ f : List Nat → Bool,
      (∀ ys, RunD dm y s ys → f ys = true) →
      nextD dm (s + 2 - zs.length) zs f = true := by
  induction h using Run.fold with
  | done => simp
  | perm p _ ih => intro s he zs q; exact ih s he zs (p.trans q)
  | one save h0 hd hnm h _ => intro s he zs p f hf; cases he; exact nextD_one p h0 hd hnm h f hf
  | two conj ka kb h0 hd hnm h _ => intro s he zs p f hf; cases he; exact nextD_two p h0 hd hnm h f hf

def span (f : Nat → Bool) : Nat → Nat → Bool
  | 0, _ => true
  | n + 1, i => f i && span f n (i + 1)

theorem span_ok {f n o} (h : span f n o = true) : ∀ i, o ≤ i → i < o + n → f i = true := by
  induction n generalizing o with
  | zero => omega
  | succ n ih =>
    simp only [span, Bool.and_eq_true] at h; intro i hi hj
    rcases Nat.eq_or_lt_of_le hi with rfl | hi
    · exact h.1
    · exact ih h.2 i (by omega) (by omega)

theorem range_split {P : Nat → Prop} {lo mid hi : Nat}
    (h1 : ∀ i, lo ≤ i → i < mid → P i) (h2 : ∀ i, mid ≤ i → i < hi → P i) :
    ∀ i, lo ≤ i → i < hi → P i := fun i hlo hhi =>
  if h : i < mid then h1 i hlo h else h2 i (Nat.le_of_not_lt h) hhi

def fld (T w i : Nat) : Nat :=
  (T >>> (w * i)) &&& (if w == 32 then 4294967295 else if w == 52 then 4503599627370495 else if w == 256 then mask256 else 2 ^ w - 1)

def bsr (read : Nat → Nat) (h : Nat) : Nat → Nat → Nat → Nat
  | 0, lo, _ => lo
  | f + 1, lo, hi =>
    if lo + 1 < hi then
      (if read ((lo + hi) / 2) ≤ h then bsr read h f ((lo + hi) / 2) hi
       else bsr read h f lo ((lo + hi) / 2))
    else lo

def hw256 (seed w : Nat) : Nat :=
  let x := (((w &&& 4294967295) ^^^ seed) * 2654435761 +
            (((w >>> 32) &&& 4294967295) ^^^ seed) * 2246822519 +
            (((w >>> 64) &&& 4294967295) ^^^ seed) * 3266489917 +
            (((w >>> 96) &&& 4294967295) ^^^ seed) * 668265263 +
            (((w >>> 128) &&& 4294967295) ^^^ seed) * 374761393 +
            (((w >>> 160) &&& 4294967295) ^^^ seed) * 1274126177 +
            (((w >>> 192) &&& 4294967295) ^^^ seed) * 2869860233 +
            (((w >>> 224) &&& 4294967295) ^^^ seed) * 1640531527) &&& 4294967295
  let y := ((x ^^^ (x >>> 16)) * 2246822519) &&& 4294967295
  ((y ^^^ (y >>> 13)) * 3266489917) &&& 4294967295

def hz (seed : Nat) : List Nat → Nat
  | [] => 0
  | w :: t => hw256 seed w + hz seed t

def hk (seed : Nat) (zs : List Nat) : Nat := hz seed zs &&& 4294967295

def found (S : Nat → Nat → List Nat) (N : Nat → Nat) (idx : Nat → List Nat → Nat)
    (s : Nat) (zs : List Nat) : Bool :=
  decide (idx s zs < N s) && zs.isPerm (S s (idx s zs))

def foundH (S : Nat → Nat → List Nat) (N : Nat → Nat) (htAt : Nat → Nat → Nat)
    (idxH : Nat → Nat → Nat) (s h : Nat) (zs : List Nat) : Bool :=
  let i := idxH s h
  decide (i < N s) && (htAt s i == h) && zs.isPerm (S s i)

def nextD_decor (dm mp : Nat) (slack : Nat) (dws : List (Nat × Nat × Nat))
    (f : List (Nat × Nat × Nat) → Bool) : Bool :=
  dws.any fun da =>
    let a := da.1
    let ra := dws.erase da
    (slack ≥ 1 &&
      (let w := negD dm a
       w != 0 && w != dm && !(dws.any (fun x => x.1 == w)) &&
         let dw := (w, da.2.1 ^^^ mp, da.2.2 ^^^ mp)
         (f (dw :: ra) || (slack ≥ 2 && f (dw :: da :: ra))))) ||
    ra.any fun db =>
      let b := db.1
      a ≤ b && (let r := ra.erase db
        [false, true].any fun conj =>
          let w := if conj then andD dm a b else orD dm a b
          w != 0 && w != dm && !(dws.any (fun x => x.1 == w)) &&
            let dw := if conj then (w, da.2.1 &&& db.2.1, da.2.2 &&& db.2.2)
                      else (w, da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)
            (f (dw :: r) || (slack ≥ 1 && (f (dw :: da :: r) || f (dw :: db :: r))) ||
              (slack ≥ 2 && f (dw :: da :: db :: r))))

theorem nextD_decor_gen (dm mp : Nat) (dec : Nat → Nat × Nat × Nat)
    (hfst : ∀ w, (dec w).1 = w)
    (hneg : ∀ a, (negD dm a, (dec a).2.1 ^^^ mp, (dec a).2.2 ^^^ mp) = dec (negD dm a))
    (hbin : ∀ (c : Bool) a b,
      (if c then (if c then andD dm a b else orD dm a b, (dec a).2.1 &&& (dec b).2.1, (dec a).2.2 &&& (dec b).2.2)
       else (if c then andD dm a b else orD dm a b, (dec a).2.1 ||| (dec b).2.1, (dec a).2.2 ||| (dec b).2.2)) =
      dec (if c then andD dm a b else orD dm a b))
    (slack : Nat) (ws : List Nat) (g : List (Nat × Nat × Nat) → Bool) :
    nextD_decor dm mp slack (ws.map dec) g = nextD dm slack ws (fun zs => g (zs.map dec)) := by
  have hinj : Function.Injective dec := fun x y h => by rw [← hfst x, ← hfst y, h]
  have herase : ∀ (l : List Nat) x, (l.map dec).erase (dec x) = (l.erase x).map dec :=
    fun l x => erase_map_inj dec hinj l x
  have hcont : ∀ (l : List Nat) w, (l.map dec).any (fun x => x.1 == w) = l.contains w := by
    intro l w; apply Bool.eq_iff_iff.2; simp [hfst]
  unfold nextD_decor nextD
  simp only [List.any_map, Function.comp_def, hfst, herase, hcont, hneg, hbin, List.map_cons]

theorem nextD_decor_eq {dm : Nat} (hd : dm &&& mask256 = dm)
    (pairs : List (Nat × Nat))
    (hr1 : ∀ r ∈ pairs.map Prod.fst, dm.testBit r = true)
    (hr2 : ∀ r ∈ pairs.map Prod.snd, dm.testBit r = true)
    (slack : Nat) (ws : List Nat) (g : List (Nat × Nat × Nat) → Bool) :
    let dec := fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w)
    nextD_decor dm (maskP pairs.length) slack (ws.map dec) g =
      nextD dm slack ws (fun zs => g (zs.map dec)) := by
  intro dec
  apply nextD_decor_gen
  · intro w; rfl
  · intro a
    simp only [dec, projBit_negD hd hr1, projBit_negD hd hr2, List.length_map]
  · intro c a b
    cases c <;> simp only [dec, ↓reduceIte, Bool.false_eq_true, projBit_andD hr1, projBit_andD hr2,
      projBit_orD hr1, projBit_orD hr2]

def colB (mp : Nat) (d : Bool) (p : Nat × Nat) : Nat :=
  if d then (p.1 ^^^ mp) &&& p.2 else p.1 ^^^ p.2

def addC (x : Nat) (c : Nat × Nat × Nat) : Nat × Nat × Nat :=
  (c.1 ||| x, c.2.1 ||| (c.1 &&& x), c.2.2 ||| (c.2.1 &&& x))

def cov3 (mp : Nat) (d : Bool) (dws : List (Nat × Nat × Nat)) : Nat × Nat × Nat :=
  dws.foldl (fun c dw => addC (colB mp d dw.2) c) (0, 0, 0)

def takeOne (c : Nat × Nat × Nat) (x : Nat) : Nat := (c.1 ^^^ x) ||| c.2.1
def takeTwo (c : Nat × Nat × Nat) (x y : Nat) : Nat :=
  (c.1 ^^^ (x ||| y)) ||| (c.2.1 &&& (x ^^^ y)) ||| c.2.2

theorem cov3_bit (mp : Nat) (d : Bool) (dws : List (Nat × Nat × Nat)) (i : Nat) :
    let k := dws.countP (fun dw => (colB mp d dw.2).testBit i)
    (cov3 mp d dws).1.testBit i = decide (1 ≤ k) ∧
    (cov3 mp d dws).2.1.testBit i = decide (2 ≤ k) ∧
    (cov3 mp d dws).2.2.testBit i = decide (3 ≤ k) := by
  have hgen : ∀ (xs : List (Nat × Nat × Nat)) (c : Nat × Nat × Nat) (k0 : Nat),
      (c.1.testBit i = decide (1 ≤ k0) ∧ c.2.1.testBit i = decide (2 ≤ k0) ∧ c.2.2.testBit i = decide (3 ≤ k0)) →
      let k := k0 + xs.countP (fun dw => (colB mp d dw.2).testBit i)
      (xs.foldl (fun acc dw => addC (colB mp d dw.2) acc) c).1.testBit i = decide (1 ≤ k) ∧
      (xs.foldl (fun acc dw => addC (colB mp d dw.2) acc) c).2.1.testBit i = decide (2 ≤ k) ∧
      (xs.foldl (fun acc dw => addC (colB mp d dw.2) acc) c).2.2.testBit i = decide (3 ≤ k) := by
    intro xs
    induction xs with
    | nil => intro c k0 ⟨h1, h2, h3⟩; simp [h1, h2, h3]
    | cons dw xs ih =>
      intro c k0 ⟨h1, h2, h3⟩
      simp only [List.foldl_cons, List.countP_cons]
      have hc : (addC (colB mp d dw.2) c).1.testBit i =
            decide (1 ≤ k0 + (if (colB mp d dw.2).testBit i then 1 else 0)) ∧
          (addC (colB mp d dw.2) c).2.1.testBit i =
            decide (2 ≤ k0 + (if (colB mp d dw.2).testBit i then 1 else 0)) ∧
          (addC (colB mp d dw.2) c).2.2.testBit i =
            decide (3 ≤ k0 + (if (colB mp d dw.2).testBit i then 1 else 0)) := by
        simp only [addC, Nat.testBit_or, Nat.testBit_and, h1, h2, h3]
        cases hb : (colB mp d dw.2).testBit i <;>
          rcases k0 with _ | _ | _ | k0 <;>
          simp [hb, Nat.le_add_left]
      have ih' := ih (addC (colB mp d dw.2) c) (k0 + (if (colB mp d dw.2).testBit i then 1 else 0)) hc
      cases hb : (colB mp d dw.2).testBit i <;> simp only [hb, ↓reduceIte, Bool.false_eq_true, Nat.add_zero] at ih' ⊢
      · exact ih'
      · simpa only [Nat.add_assoc, Nat.add_comm 1] using ih'
  simpa only [cov3, Nat.zero_testBit, Nat.zero_add] using hgen dws (0, 0, 0) 0 (by simp)

theorem cov3_perm (mp : Nat) (d : Bool) {xs ys : List (Nat × Nat × Nat)} (p : xs.Perm ys) :
    cov3 mp d xs = cov3 mp d ys := by
  have heq : ∀ i, (cov3 mp d xs).1.testBit i = (cov3 mp d ys).1.testBit i ∧
      (cov3 mp d xs).2.1.testBit i = (cov3 mp d ys).2.1.testBit i ∧
      (cov3 mp d xs).2.2.testBit i = (cov3 mp d ys).2.2.testBit i := by
    intro i
    obtain ⟨a1, a2, a3⟩ := cov3_bit mp d xs i
    obtain ⟨b1, b2, b3⟩ := cov3_bit mp d ys i
    rw [p.countP_eq] at a1 a2 a3
    exact ⟨a1.trans b1.symm, a2.trans b2.symm, a3.trans b3.symm⟩
  apply Prod.ext
  · exact Nat.eq_of_testBit_eq (fun i => (heq i).1)
  · apply Prod.ext
    · exact Nat.eq_of_testBit_eq (fun i => (heq i).2.1)
    · exact Nat.eq_of_testBit_eq (fun i => (heq i).2.2)

theorem takeOne_eq (mp : Nat) (d : Bool) (a : Nat × Nat × Nat) (rest : List (Nat × Nat × Nat)) :
    takeOne (cov3 mp d (a :: rest)) (colB mp d a.2) = (cov3 mp d rest).1 := by
  apply Nat.eq_of_testBit_eq; intro i
  obtain ⟨h1, h2, _⟩ := cov3_bit mp d (a :: rest) i
  obtain ⟨r1, _, _⟩ := cov3_bit mp d rest i
  simp only [takeOne, Nat.testBit_or, Nat.testBit_xor, h1, h2, r1, List.countP_cons]
  set k := rest.countP (fun dw => (colB mp d dw.2).testBit i)
  cases ha : (colB mp d a.2).testBit i <;> simp only [ha, Bool.false_eq_true, ↓reduceIte] <;>
    rcases k with _ | _ | _ | k
  · decide
  · decide
  · decide
  · simp only [show 1 ≤ k + 3 by omega, show 2 ≤ k + 3 by omega, decide_true, Bool.xor_false, Bool.or_true]
  · decide
  · decide
  · decide
  · simp only [show 1 ≤ k + 3 + 1 by omega, show 2 ≤ k + 3 + 1 by omega, show 1 ≤ k + 3 by omega,
      decide_true, Bool.xor_true, Bool.or_true, Bool.or_false]

theorem takeTwo_eq (mp : Nat) (d : Bool) (a b : Nat × Nat × Nat) (rest : List (Nat × Nat × Nat)) :
    takeTwo (cov3 mp d (a :: b :: rest)) (colB mp d a.2) (colB mp d b.2) = (cov3 mp d rest).1 := by
  apply Nat.eq_of_testBit_eq; intro i
  obtain ⟨h1, h2, h3⟩ := cov3_bit mp d (a :: b :: rest) i
  obtain ⟨r1, _, _⟩ := cov3_bit mp d rest i
  simp only [takeTwo, Nat.testBit_or, Nat.testBit_and, Nat.testBit_xor, h1, h2, h3, r1, List.countP_cons]
  set k := rest.countP (fun dw => (colB mp d dw.2).testBit i)
  cases ha : (colB mp d a.2).testBit i <;> cases hb : (colB mp d b.2).testBit i <;>
    simp only [ha, hb, Bool.false_eq_true, ↓reduceIte] <;>
    rcases k with _ | _ | _ | k <;>
    (first | decide | simp only [
      show 1 ≤ k + 3 by omega, show 2 ≤ k + 3 by omega, show 3 ≤ k + 3 by omega,
      show 1 ≤ k + 3 + 1 by omega, show 2 ≤ k + 3 + 1 by omega, show 3 ≤ k + 3 + 1 by omega,
      show 1 ≤ k + 3 + 1 + 1 by omega, show 2 ≤ k + 3 + 1 + 1 by omega, show 3 ≤ k + 3 + 1 + 1 by omega,
      decide_true, Bool.xor_true, Bool.xor_false, Bool.or_true, Bool.or_false, Bool.and_true, Bool.and_false])

theorem cov3_coversD (mp s : Nat) (dw : Nat × Nat × Nat) (rest : List (Nat × Nat × Nat)) :
    let d := (dw :: rest).length == s + 1
    ((cov3 mp d rest).1 ||| colB mp d dw.2 == mp) = coversD mp s (dw :: rest) := by
  intro d
  have e : ∀ b : Bool, ((cov3 mp b rest).1 ||| colB mp b dw.2) =
      (dw :: rest).foldl (fun acc x => acc ||| colB mp b x.2) 0 := by
    intro b; apply Nat.eq_of_testBit_eq; intro i
    obtain ⟨h1, _, _⟩ := cov3_bit mp b rest i
    rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, Nat.testBit_or, h1, List.any_cons]
    have hp : decide (1 ≤ rest.countP (fun dw => (colB mp b dw.2).testBit i)) =
        rest.any (fun x => (colB mp b x.2).testBit i) := by
      rw [Bool.eq_iff_iff, decide_eq_true_eq, Nat.succ_le_iff, List.countP_pos_iff, List.any_eq_true]
    rw [hp, Bool.or_comm]
  have hf : ∀ b : Bool, (cov3 mp b rest).1 ||| colB mp b dw.2 =
      (dw :: rest).foldl (fun acc x => acc ||| (if b then (x.2.1 ^^^ mp) &&& x.2.2 else x.2.1 ^^^ x.2.2)) 0 := by
    intro b; simpa only [colB] using e b
  unfold coversD
  dsimp only [d]
  cases (dw :: rest).length == s + 1
  · simpa only [Bool.false_eq_true, ↓reduceIte] using congrArg (· == mp) (hf false)
  · simpa only [↓reduceIte] using congrArg (· == mp) (hf true)

def nextD_cov (dm mp s slack : Nat) (dws : List (Nat × Nat × Nat))
    (f : List (Nat × Nat × Nat) → Bool) : Bool :=
  let len := dws.length
  let covF := cov3 mp false dws
  let covT := cov3 mp true dws
  let du0 := len == s + 1
  let du1 := len + 1 == s + 1
  let db0 := len - 1 == s + 1
  let db1 := len == s + 1
  let db2 := len + 1 == s + 1
  dws.any fun da =>
    let a := da.1
    (slack ≥ 1 &&
      (let pneg := (da.2.1 ^^^ mp, da.2.2 ^^^ mp)
       let uok0 := (takeOne (if du0 then covT else covF) (colB mp du0 da.2) ||| colB mp du0 pneg) == mp
       let uok1 := slack ≥ 2 && (((if du1 then covT.1 else covF.1) ||| colB mp du1 pneg) == mp)
       (uok0 || uok1) &&
       (let w := negD dm a
        w != 0 && w != dm && !(dws.any (fun x => x.1 == w)) &&
          let dw := (w, pneg)
          let ra := dws.erase da
          ((uok0 && f (dw :: ra)) || (uok1 && f (dw :: da :: ra)))))) ||
    (dws.erase da).any fun db =>
      let b := db.1
      a ≤ b &&
        [false, true].any fun conj =>
          let pz := if conj then (da.2.1 &&& db.2.1, da.2.2 &&& db.2.2)
                    else (da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)
          let ok0 := (takeTwo (if db0 then covT else covF) (colB mp db0 da.2) (colB mp db0 db.2) ||| colB mp db0 pz) == mp
          let ok1a := slack ≥ 1 && ((takeOne (if db1 then covT else covF) (colB mp db1 db.2) ||| colB mp db1 pz) == mp)
          let ok1b := slack ≥ 1 && ((takeOne (if db1 then covT else covF) (colB mp db1 da.2) ||| colB mp db1 pz) == mp)
          let ok2 := slack ≥ 2 && (((if db2 then covT.1 else covF.1) ||| colB mp db2 pz) == mp)
          (ok0 || ok1a || ok1b || ok2) &&
          (let w := if conj then andD dm a b else orD dm a b
           w != 0 && w != dm && !(dws.any (fun x => x.1 == w)) &&
             let dw := (w, pz)
             let r := (dws.erase da).erase db
             ((ok0 && f (dw :: r)) || (ok1a && f (dw :: da :: r)) || (ok1b && f (dw :: db :: r)) || (ok2 && f (dw :: da :: db :: r))))

theorem nextD_cov_eq (dm mp s slack : Nat) (dws : List (Nat × Nat × Nat))
    (g : List (Nat × Nat × Nat) → Bool) :
    nextD_cov dm mp s slack dws g =
      nextD_decor dm mp slack dws (fun dzs => coversD mp s dzs && g dzs) := by
  unfold nextD_cov nextD_decor
  dsimp only
  apply Bool.eq_iff_iff.2; simp only [List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true]
  constructor
  · rintro ⟨da, hda, hrest⟩
    refine ⟨da, hda, ?_⟩
    rcases hrest with ⟨hsl, _, ⟨⟨hw0, hwdm⟩, hnw⟩, hfx⟩ | ⟨db, hdb, hab, conj, hcj, _, ⟨⟨hw0, hwdm⟩, hnw⟩, hfx⟩
    · left
      refine ⟨hsl, ⟨⟨hw0, hwdm⟩, hnw⟩, ?_⟩
      set dw := (negD dm da.1, da.2.1 ^^^ mp, da.2.2 ^^^ mp)
      set ra := dws.erase da
      have hp : dws.Perm (da :: ra) := List.perm_cons_erase hda
      have hcov0 : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) da.2) ||| colB mp (dws.length == s + 1) (da.2.1 ^^^ mp, da.2.2 ^^^ mp)) == mp) =
          coversD mp s (dw :: ra) := by
        have hl : (dw :: ra).length = dws.length := by simp [hp.length_eq]
        have hc : ∀ d, cov3 mp d dws = cov3 mp d (da :: ra) := fun d => cov3_perm mp d hp
        have hc0 := cov3_coversD mp s dw ra
        rw [hl] at hc0
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hc0 ⊢
        · rw [hc false, takeOne_eq, hc0]
        · rw [hc true, takeOne_eq, hc0]
      have hcov1 :
          (((if dws.length + 1 == s + 1 then (cov3 mp true dws).1 else (cov3 mp false dws).1) |||
            colB mp (dws.length + 1 == s + 1) (da.2.1 ^^^ mp, da.2.2 ^^^ mp)) == mp) =
          coversD mp s (dw :: da :: ra) := by
        have hl : (dw :: da :: ra).length = dws.length + 1 := by simp [hp.length_eq]
        have hc : ∀ d, cov3 mp d dws = cov3 mp d (da :: ra) := fun d => cov3_perm mp d hp
        have hc1 := cov3_coversD mp s dw (da :: ra)
        rw [hl] at hc1
        cases hd : (dws.length + 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hc1 ⊢
        · rw [hc false, hc1]
        · rw [hc true, hc1]
      rcases hfx with ⟨hu0, hf0⟩ | ⟨⟨hsl2, hu1⟩, hf1⟩
      · left; exact ⟨hcov0 ▸ hu0, hf0⟩
      · right; exact ⟨hsl2, hcov1 ▸ hu1, hf1⟩
    · right
      refine ⟨db, hdb, hab, conj, hcj, ⟨⟨hw0, hwdm⟩, hnw⟩, ?_⟩
      set pz := if conj then (da.2.1 &&& db.2.1, da.2.2 &&& db.2.2) else (da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)
      set w := if conj then andD dm da.1 db.1 else orD dm da.1 db.1
      set dw := (w, pz)
      have hdw : (if conj = true then (w, da.2.1 &&& db.2.1, da.2.2 &&& db.2.2)
                  else (w, da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)) = dw := by cases conj <;> rfl
      simp only [hdw]
      set ra := dws.erase da
      set r := ra.erase db
      have hp : dws.Perm (da :: db :: r) := (List.perm_cons_erase hda).trans (List.Perm.cons _ (List.perm_cons_erase hdb))
      have hlen_r : (dw :: r).length = dws.length - 1 := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_a : (dw :: da :: r).length = dws.length := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_b : (dw :: db :: r).length = dws.length := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_ab : (dw :: da :: db :: r).length = dws.length + 1 := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hc2 : ∀ d, cov3 mp d dws = cov3 mp d (da :: db :: r) := fun d => cov3_perm mp d hp
      have hcov0 := cov3_coversD mp s dw r
      rw [hlen_r] at hcov0
      have hcov0' : ((takeTwo (if dws.length - 1 == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length - 1 == s + 1) da.2) (colB mp (dws.length - 1 == s + 1) db.2) |||
          colB mp (dws.length - 1 == s + 1) pz) == mp) = coversD mp s (dw :: r) := by
        cases hd : (dws.length - 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov0 ⊢
        · rw [hc2 false, takeTwo_eq, hcov0]
        · rw [hc2 true, takeTwo_eq, hcov0]
      have hc_a : ∀ d, cov3 mp d dws = cov3 mp d (db :: da :: r) :=
        fun d => cov3_perm mp d (hp.trans (List.Perm.swap _ _ _))
      have hcov1a := cov3_coversD mp s dw (da :: r)
      rw [hlen_a] at hcov1a
      have hcov1a' : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) db.2) ||| colB mp (dws.length == s + 1) pz) == mp) = coversD mp s (dw :: da :: r) := by
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov1a ⊢
        · rw [hc_a false, takeOne_eq, hcov1a]
        · rw [hc_a true, takeOne_eq, hcov1a]
      have hcov1b := cov3_coversD mp s dw (db :: r)
      rw [hlen_b] at hcov1b
      have hcov1b' : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) da.2) ||| colB mp (dws.length == s + 1) pz) == mp) = coversD mp s (dw :: db :: r) := by
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov1b ⊢
        · rw [hc2 false, takeOne_eq, hcov1b]
        · rw [hc2 true, takeOne_eq, hcov1b]
      have hcov2 := cov3_coversD mp s dw (da :: db :: r)
      rw [hlen_ab] at hcov2
      have hcov2' : (((if dws.length + 1 == s + 1 then (cov3 mp true dws).1 else (cov3 mp false dws).1) |||
          colB mp (dws.length + 1 == s + 1) pz) == mp) = coversD mp s (dw :: da :: db :: r) := by
        cases hd : (dws.length + 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov2 ⊢
        · rw [hc2 false, hcov2]
        · rw [hc2 true, hcov2]
      rcases hfx with ((⟨hu0, hf0⟩ | ⟨⟨hsl1, hu1a⟩, hf1a⟩) | ⟨⟨hsl1, hu1b⟩, hf1b⟩) | ⟨⟨hsl2, hu2⟩, hf2⟩
      · left; left; exact ⟨hcov0' ▸ hu0, hf0⟩
      · left; right; exact ⟨hsl1, Or.inl ⟨hcov1a' ▸ hu1a, hf1a⟩⟩
      · left; right; exact ⟨hsl1, Or.inr ⟨hcov1b' ▸ hu1b, hf1b⟩⟩
      · right; exact ⟨hsl2, hcov2' ▸ hu2, hf2⟩
  · rintro ⟨da, hda, hrest⟩
    refine ⟨da, hda, ?_⟩
    rcases hrest with ⟨hsl, ⟨⟨hw0, hwdm⟩, hnw⟩, hfx⟩ | ⟨db, hdb, hab, conj, hcj, ⟨⟨hw0, hwdm⟩, hnw⟩, hfx⟩
    · left
      set dw := (negD dm da.1, da.2.1 ^^^ mp, da.2.2 ^^^ mp)
      set ra := dws.erase da
      have hp : dws.Perm (da :: ra) := List.perm_cons_erase hda
      have hcov0 : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) da.2) ||| colB mp (dws.length == s + 1) (da.2.1 ^^^ mp, da.2.2 ^^^ mp)) == mp) =
          coversD mp s (dw :: ra) := by
        have hl : (dw :: ra).length = dws.length := by simp [hp.length_eq]
        have hc : ∀ d, cov3 mp d dws = cov3 mp d (da :: ra) := fun d => cov3_perm mp d hp
        have hc0 := cov3_coversD mp s dw ra; rw [hl] at hc0
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hc0 ⊢
        · rw [hc false, takeOne_eq, hc0]
        · rw [hc true, takeOne_eq, hc0]
      have hcov1 : (((if dws.length + 1 == s + 1 then (cov3 mp true dws).1 else (cov3 mp false dws).1) |||
            colB mp (dws.length + 1 == s + 1) (da.2.1 ^^^ mp, da.2.2 ^^^ mp)) == mp) =
          coversD mp s (dw :: da :: ra) := by
        have hl : (dw :: da :: ra).length = dws.length + 1 := by simp [hp.length_eq]
        have hc : ∀ d, cov3 mp d dws = cov3 mp d (da :: ra) := fun d => cov3_perm mp d hp
        have hc1 := cov3_coversD mp s dw (da :: ra); rw [hl] at hc1
        cases hd : (dws.length + 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hc1 ⊢
        · rw [hc false, hc1]
        · rw [hc true, hc1]
      rcases hfx with ⟨hc0, hg0⟩ | ⟨hsl2, hc1, hg1⟩
      · have hu0 : ((takeOne _ _ ||| _) == mp) = true := hcov0.symm ▸ hc0
        exact ⟨hsl, Or.inl hu0, ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inl ⟨hu0, hg0⟩⟩
      · have hu1 : ((_ ||| _) == mp) = true := hcov1.symm ▸ hc1
        exact ⟨hsl, Or.inr ⟨hsl2, hu1⟩, ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inr ⟨⟨hsl2, hu1⟩, hg1⟩⟩
    · right
      refine ⟨db, hdb, hab, conj, hcj, ?_⟩
      set pz := if conj then (da.2.1 &&& db.2.1, da.2.2 &&& db.2.2) else (da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)
      set w := if conj then andD dm da.1 db.1 else orD dm da.1 db.1
      set dw := (w, pz)
      have hdw : (if conj = true then (w, da.2.1 &&& db.2.1, da.2.2 &&& db.2.2)
                  else (w, da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)) = dw := by cases conj <;> rfl
      simp only [hdw] at hfx
      set ra := dws.erase da
      set r := ra.erase db
      have hp : dws.Perm (da :: db :: r) := (List.perm_cons_erase hda).trans (List.Perm.cons _ (List.perm_cons_erase hdb))
      have hlen_r : (dw :: r).length = dws.length - 1 := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_a : (dw :: da :: r).length = dws.length := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_b : (dw :: db :: r).length = dws.length := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_ab : (dw :: da :: db :: r).length = dws.length + 1 := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hc2 : ∀ d, cov3 mp d dws = cov3 mp d (da :: db :: r) := fun d => cov3_perm mp d hp
      have hcov0 := cov3_coversD mp s dw r; rw [hlen_r] at hcov0
      have hcov0' : ((takeTwo (if dws.length - 1 == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length - 1 == s + 1) da.2) (colB mp (dws.length - 1 == s + 1) db.2) |||
          colB mp (dws.length - 1 == s + 1) pz) == mp) = coversD mp s (dw :: r) := by
        cases hd : (dws.length - 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov0 ⊢
        · rw [hc2 false, takeTwo_eq, hcov0]
        · rw [hc2 true, takeTwo_eq, hcov0]
      have hc_a : ∀ d, cov3 mp d dws = cov3 mp d (db :: da :: r) :=
        fun d => cov3_perm mp d (hp.trans (List.Perm.swap _ _ _))
      have hcov1a := cov3_coversD mp s dw (da :: r); rw [hlen_a] at hcov1a
      have hcov1a' : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) db.2) ||| colB mp (dws.length == s + 1) pz) == mp) = coversD mp s (dw :: da :: r) := by
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov1a ⊢
        · rw [hc_a false, takeOne_eq, hcov1a]
        · rw [hc_a true, takeOne_eq, hcov1a]
      have hcov1b := cov3_coversD mp s dw (db :: r); rw [hlen_b] at hcov1b
      have hcov1b' : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) da.2) ||| colB mp (dws.length == s + 1) pz) == mp) = coversD mp s (dw :: db :: r) := by
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov1b ⊢
        · rw [hc2 false, takeOne_eq, hcov1b]
        · rw [hc2 true, takeOne_eq, hcov1b]
      have hcov2 := cov3_coversD mp s dw (da :: db :: r); rw [hlen_ab] at hcov2
      have hcov2' : (((if dws.length + 1 == s + 1 then (cov3 mp true dws).1 else (cov3 mp false dws).1) |||
          colB mp (dws.length + 1 == s + 1) pz) == mp) = coversD mp s (dw :: da :: db :: r) := by
        cases hd : (dws.length + 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov2 ⊢
        · rw [hc2 false, hcov2]
        · rw [hc2 true, hcov2]
      rcases hfx with (⟨hc0, hg0⟩ | ⟨hsl1, ⟨hc1a, hg1a⟩ | ⟨hc1b, hg1b⟩⟩) | ⟨hsl2, hc2', hg2⟩
      · have u0 : ((takeTwo _ _ _ ||| _) == mp) = true := hcov0'.symm ▸ hc0
        exact ⟨Or.inl (Or.inl (Or.inl u0)), ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inl (Or.inl (Or.inl ⟨u0, hg0⟩))⟩
      · have u1a : ((takeOne _ _ ||| _) == mp) = true := hcov1a'.symm ▸ hc1a
        exact ⟨Or.inl (Or.inl (Or.inr ⟨hsl1, u1a⟩)), ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inl (Or.inl (Or.inr ⟨⟨hsl1, u1a⟩, hg1a⟩))⟩
      · have u1b : ((takeOne _ _ ||| _) == mp) = true := hcov1b'.symm ▸ hc1b
        exact ⟨Or.inl (Or.inr ⟨hsl1, u1b⟩), ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inl (Or.inr ⟨⟨hsl1, u1b⟩, hg1b⟩)⟩
      · have u2 : ((_ ||| _) == mp) = true := hcov2'.symm ▸ hc2'
        exact ⟨Or.inr ⟨hsl2, u2⟩, ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inr ⟨⟨hsl2, u2⟩, hg2⟩⟩

def bar (dm Y : Nat) (pairs : List (Nat × Nat)) (r1s r2s : List Nat) (mp : Nat)
    (SD : Nat → Nat → List (Nat × Nat × Nat)) (S : Nat → Nat → List Nat)
    (N : Nat → Nat) (htAt idxH : Nat → Nat → Nat)
    (ori : List Nat → List Nat) (seed : Nat) (pool : List Nat) (cutHitH : Nat → Nat → List Nat → Bool) : Nat → Nat → Bool
  | 0, i => !(S 0 i == [Y])
  | s + 1, i =>
    let dws := SD (s + 1) i
    !(nextD_cov dm mp s (s + 2 - dws.length) dws fun dzs =>
        let zs := dzs.map Prod.fst
        !(scr dm Y s pool zs) &&
        (let cz := ori zs
         let h := hk seed cz
         !(cutHitH s h cz) && !(foundH S N htAt idxH s h cz)))

theorem bar_all {dm T : Nat} {pairs r1s r2s mp SD S N htAt idxH ori seed pool cutHitH cap}
    (hd : dm &&& mask256 = dm)
    (hr1_eq : r1s = pairs.map Prod.fst) (hr2_eq : r2s = pairs.map Prod.snd) (hmp_eq : mp = maskP pairs.length)
    (hSD : ∀ s j, SD s j = (S s j).map (fun w => (w, projBit r1s w, projBit r2s w)))
    (hpairs : pairs.all (fun p => dm.testBit p.1 && dm.testBit p.2 && !(T &&& dm).testBit p.1 && (T &&& dm).testBit p.2) = true)
    (hr : ∀ {u ys}, RunD dm (T &&& dm) u ys → RunD dm (T &&& dm) u (ori ys))
    (hcut : ∀ {u ys}, cutHitH u (hk seed ys) ys = true → ¬ RunD dm (T &&& dm) u ys)
    (hc : ∀ s ≤ cap, ∀ i < N s, bar dm (T &&& dm) pairs r1s r2s mp SD S N htAt idxH ori seed pool cutHitH s i = true) :
    ∀ s ≤ cap, ∀ i < N s, ¬ RunD dm (T &&& dm) s (S s i) := by
  subst hr1_eq hr2_eq hmp_eq
  have hr1 : ∀ r ∈ pairs.map Prod.fst, dm.testBit r = true := by
    intro r hr'; obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hr'
    have h := List.all_eq_true.1 hpairs p hp; simp only [Bool.and_eq_true] at h; exact h.1.1.1
  have hr2 : ∀ r ∈ pairs.map Prod.snd, dm.testBit r = true := by
    intro r hr'; obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hr'
    have h := List.all_eq_true.1 hpairs p hp; simp only [Bool.and_eq_true] at h; exact h.1.1.2
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro hs i hi hh
    have hb := hc s hs i hi
    cases s with
    | zero => simp [bar, zero_done hh rfl] at hb
    | succ s =>
      by_contra! hn
      let F (zs : List Nat) :=
        coversP pairs s zs && !(scr dm (T &&& dm) s pool zs) &&
        (let cz := ori zs
         let h := hk seed cz
         !(cutHitH s h cz) && !(foundH S N htAt idxH s h cz))
      have hF (zs) (hz : RunD dm (T &&& dm) s zs) : F zs = true := by
        have hcz := hr hz
        have hcutf : cutHitH s (hk seed (ori zs)) (ori zs) = false := by
          cases h : cutHitH s (hk seed (ori zs)) (ori zs) with
          | false => rfl
          | true => exact absurd hcz (hcut h)
        simp only [F, coversP_ok hd pairs hpairs hz, scr_no pool hz, hcutf, Bool.not_false, Bool.true_and, foundH]
        simp only [Bool.not_eq_true', Bool.and_eq_false_imp, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
        rintro ⟨hj, _⟩
        by_contra! hp
        have p := List.isPerm_iff.1 (Bool.eq_true_of_not_eq_false hp)
        exact ih s (by omega) (by omega) _ hj (Run.perm p hcz)
      have hN := nextD_complete hh s rfl _ (List.Perm.refl _) F hF
      dsimp only [bar] at hb
      rw [hSD, List.length_map, nextD_cov_eq, nextD_decor_eq hd pairs hr1 hr2] at hb
      have hFeq : (fun zs => coversD (maskP pairs.length) s (zs.map (fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w))) &&
          (let zs' := (zs.map (fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w))).map Prod.fst
           !(scr dm (T &&& dm) s pool zs') &&
           (let cz := ori zs'
            let h := hk seed cz
            !(cutHitH s h cz) && !(foundH S N htAt idxH s h cz)))) = F := by
        funext zs
        have hfst : (zs.map (fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w))).map Prod.fst = zs := by
          simp [List.map_map, Function.comp_def]
        rw [coversD_eq, hfst]
        simp only [F, Bool.and_assoc]
      rw [hFeq, hN] at hb
      contradiction

def pickMin (seed : Nat) (orig : List Nat) : List (List (Nat × Nat)) → List Nat → Nat → List Nat
  | [], best, _ => best
  | ms :: rest, best, bestH =>
    let img := orig.map (applyMoves ms)
    let h := hk seed img
    if h < bestH then pickMin seed orig rest img h else pickMin seed orig rest best bestH

theorem pickMin_runD {dm Y u} (seed : Nat) (orig : List Nat) (h0 : RunD dm Y u orig) :
    ∀ (syms : List (List (Nat × Nat))) (best : List Nat) (bestH : Nat),
      syms.all (fun ms => ms.all moveOK256 && (applyMoves ms dm == dm) && (applyMoves ms Y == Y)) = true →
      RunD dm Y u best →
      RunD dm Y u (pickMin seed orig syms best bestH)
  | [], _, _, _, hb => hb
  | ms :: rest, best, bestH, hok, hb => by
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at hok
    unfold pickMin; dsimp only; split
    · exact pickMin_runD seed orig h0 rest _ _ hok.2 (applyMoves_runD ms hok.1.1.1 hok.1.1.2 hok.1.2 h0)
    · exact pickMin_runD seed orig h0 rest best bestH hok.2 hb

-- Bridge: HasCircuitSize 8 fG s -> Lower mask256 xs256 (enc256 fG) lb -> lb <= s!
def gvN (w : List Nat) (g : Gate) : Nat :=
  match g.op with
  | .and => g.inputs.foldr (fun i acc => andD mask256 (w.getD i 0) acc) mask256
  | .or  => g.inputs.foldr (fun i acc => orD mask256 (w.getD i 0) acc) 0
  | .not => match g.inputs with | [] => mask256 | i :: _ => negD mask256 (w.getD i 0)
  | _ => 0

def execN (gs : List Gate) (w : List Nat) : List Nat :=
  gs.foldl (fun l g => l ++ [gvN l g]) w

theorem gvN_bit (w : List Nat) (g : Gate) (r : Nat) (hr : r < 256)
    (hop : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    (gvN w g).testBit r = g.op.eval (g.inputs.map fun i => (w.map (·.testBit r)).getD i false) := by
  have hm : mask256.testBit r = true := by simp [mask256_bit, hr]
  have hgd : ∀ i, (w.map (·.testBit r)).getD i false = (w.getD i 0).testBit r := by
    intro i; simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
    cases w[i]? with | none => simp | some v => rfl
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  rcases hop with h | h | h
  · simp only [gvN, GateOp.eval, h]
    induction g.inputs with
    | nil => simp [hm]
    | cons i l ih =>
      rw [List.foldr_cons, List.map_cons, List.all_cons, id_eq, andD, Nat.testBit_and, Nat.testBit_and, hm, Bool.and_true, hgd, ih]
  · simp only [gvN, GateOp.eval, h]
    induction g.inputs with
    | nil => simp
    | cons i l ih =>
      rw [List.foldr_cons, List.map_cons, List.any_cons, id_eq, orD, Nat.testBit_and, Nat.testBit_or, hm, Bool.and_true, hgd, ih]
  · simp only [gvN, GateOp.eval, h]
    cases g.inputs with
    | nil => simp [hm]
    | cons i l => simp only [List.map_cons, List.headD_cons, negD, Nat.testBit_and, Nat.testBit_xor, hm, Bool.and_true, Bool.xor_true, hgd]

theorem execN_bit (gs : List Gate) (w : List Nat) (r : Nat) (hr : r < 256)
    (hfan : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    (execN gs w).map (·.testBit r) =
      gs.foldl (fun l g => l ++ [g.op.eval (g.inputs.map fun i => l.getD i false)]) (w.map (·.testBit r)) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    simp only [execN, List.foldl_cons] at ih ⊢
    rw [ih _ (fun g' hg' => hfan g' (List.mem_cons_of_mem _ hg'))]
    simp [gvN_bit w g r hr (hfan g List.mem_cons_self)]

theorem execN_reach (gs : List Gate) (roots : List Nat)
    (hfan : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) :
    ∀ (p : Nat) (w bank : List Nat), NatReach mask256 roots p bank →
      (∀ v ∈ w, Avail mask256 bank v) →
      ∃ p' bank', p' ≤ p + gs.length ∧ NatReach mask256 roots p' bank' ∧
        ∀ v ∈ execN gs w, Avail mask256 bank' v := by
  induction gs with
  | nil => intro p w bank hr hsup; exact ⟨p, bank, by omega, hr, hsup⟩
  | cons g gs ih =>
    intro p w bank hr hsup
    have hav_gd : ∀ i, Avail mask256 bank (w.getD i 0) := by
      intro i; by_cases hi : i < w.length
      · exact hsup _ (getD_mem hi)
      · rw [List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
    -- Use gvN_step directly on roots=roots:
    have hstep : ∃ p1 bank1, p1 ≤ p + 1 ∧ NatReach mask256 roots p1 bank1 ∧
        (∀ v ∈ w ++ [gvN w g], Avail mask256 bank1 v) := by
      have hg := hfan g List.mem_cons_self
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
      obtain ⟨hop, hlen⟩ := hg
      have hand_m : ∀ a, andD mask256 a mask256 &&& mask256 = a &&& mask256 := fun a => by
        simp [andD, Nat.and_assoc, Nat.and_self]
      have hor_0 : ∀ a, orD mask256 a 0 &&& mask256 = a &&& mask256 := fun a => by
        simp [orD, Nat.and_assoc, Nat.and_self]
      have lift_w : ∀ z, (∀ v ∈ w, Avail mask256 (z :: bank) v) := fun z v hv => avail_cons z v (hsup v hv)
      rcases hop with h | h | h
      · rcases hgi : g.inputs with _ | ⟨i, _ | ⟨j, _ | ⟨k, l⟩⟩⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; exact Or.inl (Or.inr (by simp [gvN, h, hgi]))⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi, List.foldr_cons, List.foldr_nil]
              exact avail_of_eq (hand_m _).symm (hav_gd i)⟩
        · refine ⟨p + 1, binD mask256 false (w.getD i 0) (w.getD j 0) :: bank, le_rfl,
            Or.inr ⟨bank, _, _, false, rfl, hr, hav_gd i, hav_gd j⟩, fun v hv => ?_⟩
          rcases List.mem_append.1 hv with hv | hv; · exact lift_w _ v hv
          · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi, List.foldr_cons, List.foldr_nil]
            exact Or.inr ⟨_, List.mem_cons_self, by simp [binD, andD, Nat.and_assoc, Nat.and_self]⟩
        · rw [hgi] at hlen; simp at hlen
      · rcases hgi : g.inputs with _ | ⟨i, _ | ⟨j, _ | ⟨k, l⟩⟩⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; exact Or.inl (Or.inl (by simp [gvN, h, hgi]))⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi, List.foldr_cons, List.foldr_nil]
              exact avail_of_eq (hor_0 _).symm (hav_gd i)⟩
        · refine ⟨p + 1, binD mask256 true (w.getD i 0) (w.getD j 0) :: bank, le_rfl,
            Or.inr ⟨bank, _, _, true, rfl, hr, hav_gd i, hav_gd j⟩, fun v hv => ?_⟩
          rcases List.mem_append.1 hv with hv | hv; · exact lift_w _ v hv
          · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi, List.foldr_cons, List.foldr_nil]
            exact Or.inr ⟨_, List.mem_cons_self, by apply Nat.eq_of_testBit_eq; intro r; simp [binD, orD]; cases mask256.testBit r <;> simp⟩
        · rw [hgi] at hlen; simp at hlen
      · rcases hgi : g.inputs with _ | ⟨i, l⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; exact Or.inl (Or.inr (by simp [gvN, h, hgi]))⟩
        · refine ⟨p + 1, negD mask256 (w.getD i 0) :: bank, le_rfl,
            Or.inl ⟨bank, _, rfl, hr, hav_gd i⟩, fun v hv => ?_⟩
          rcases List.mem_append.1 hv with hv | hv; · exact lift_w _ v hv
          · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi]; exact Or.inr ⟨_, List.mem_cons_self, rfl⟩
    obtain ⟨p1, bank1, hp1, hr1, hsup1⟩ := hstep
    obtain ⟨p2, bank2, hp2, hr2, hsup2⟩ := ih (fun g' hg' => hfan g' (List.mem_cons_of_mem _ hg')) p1 _ bank1 hr1 hsup1
    exact ⟨p2, bank2, by simp; omega, hr2, hsup2⟩

def xs256 : List Nat :=
  [0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,
   0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,
   0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,
   0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,
   0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,
   0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,
   0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,
   0xffffffffffffffffffffffffffffffff00000000000000000000000000000000]

def pt8 (r : Nat) : Fin 8 → Bool := fun i => r.testBit i.val

theorem xs256_bits : ∀ r : Fin 256, xs256.map (·.testBit r.val) = List.ofFn (pt8 r.val) := by
  decide +kernel

theorem lower_to_circuit (f : (Fin 8 → Bool) → Bool) (T lb : Nat)
    (hT : ∀ r : Fin 256, T.testBit r.val = f (pt8 r.val))
    (hlow : Lower mask256 xs256 T lb) :
    ∀ t : ℕ, HasCircuitSize 8 f t → lb ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ xs256, Avail mask256 xs256 v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates xs256 hfan 0 xs256 xs256 rfl hsup0
  have hout : (execN C.gates xs256).getD C.output 0 &&& mask256 = T &&& mask256 := by
    apply Nat.eq_of_testBit_eq; intro r
    rw [Nat.testBit_and, Nat.testBit_and, mask256_bit]
    by_cases hlt : r < 256
    · simp only [hlt, decide_true, Bool.and_true]
      have h1 := execN_bit C.gates xs256 r hlt (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [xs256_bits ⟨r, hlt⟩] at h2
      have hgd : ((execN C.gates xs256).map (·.testBit r)).getD C.output false =
          ((execN C.gates xs256).getD C.output 0).testBit r := by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates xs256)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      have h3 : (C.wires (List.ofFn (pt8 r))).getD C.output false = f (pt8 r) := hev (pt8 r)
      exact h2.trans (h3.trans (hT ⟨r, hlt⟩).symm)
    · simp [hlt]
  have hav_out : Avail mask256 bank ((execN C.gates xs256).getD C.output 0) := by
    by_cases hi : C.output < (execN C.gates xs256).length
    · exact hsup _ (getD_mem hi)
    · rw [List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hL := hlow p bank hr (avail_of_eq hout hav_out)
  show lb ≤ t
  have : C.gates.length ≤ t := hsz
  omega

def dom_27 : Nat := 0xf0f0f0f
def goal_27 : Nat := 0x1177ffff1177ffff1177ffff1177ffff1177ffff1177ffff1177ffff1177ffff
def roots_27 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_31 : Nat := 0xffffffff
def goal_31 : Nat := 0x11571f5f11571f5f11571f5f11571f5f11571f5f11571f5f11571f5f11571f5f
def roots_31 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_47 : Nat := 0xffff0000ffff
def goal_47 : Nat := 0x135713571f5f1f5f135713571f5f1f5f135713571f5f1f5f135713571f5f1f5f
def roots_47 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_59 : Nat := 0xf0f0f0f0f0f0f0f
def goal_59 : Nat := 0x117733771177ffff117733771177ffff117733771177ffff117733771177ffff
def roots_59 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_87 : Nat := 0xff00ff0000000000ff00ff
def goal_87 : Nat := 0x15151f1f15151f1f57575f5f57575f5f15151f1f15151f1f57575f5f57575f5f
def roots_87 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_91 : Nat := 0xf0f0f0f000000000f0f0f0f
def goal_91 : Nat := 0x1155ffff1155ffff1177ffff1177ffff1155ffff1155ffff1177ffff1177ffff
def roots_91 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_94 : Nat := 0x555555550000000055555555
def goal_94 : Nat := 0x333f3f3f333f3f3f33ff3fff33ff3fff333f3f3f333f3f3f33ff3fff33ff3fff
def roots_94 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_103 : Nat := 0xff000000ff000000ff000000ff
def goal_103 : Nat := 0x151515151f1f1f1f575757575f5f5f5f151515151f1f1f1f575757575f5f5f5f
def roots_103 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_107 : Nat := 0xf0f00000f0f00000f0f00000f0f
def goal_107 : Nat := 0x11551155ffffffff33773377ffffffff11551155ffffffff33773377ffffffff
def roots_107 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_110 : Nat := 0x5555000055550000555500005555
def goal_110 : Nat := 0x333f333f3f3f3f3f33ff33ff3fff3fff333f333f3f3f3f3f33ff33ff3fff3fff
def roots_110 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_121 : Nat := 0x3030303030303030303030303030303
def goal_121 : Nat := 0x555555555555ffff55ffffff55ffffff555555555555ffff55ffffff55ffffff
def roots_121 : List Nat := [xs256.getD 0 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0x1157135711571f5f1157135711571f5f1157135711571f5f1157135711571f5f
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_95 : Nat := 0xffffffff00000000ffffffff
def goal_95 : Nat := 0x11151f1f11151f1f11571f5f11571f5f11151f1f11151f1f11571f5f11571f5f
def roots_95 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_111 : Nat := 0xffff0000ffff0000ffff0000ffff
def goal_111 : Nat := 0x111511151f1f1f1f135713571f5f1f5f111511151f1f1f1f135713571f5f1f5f
def roots_111 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_119 : Nat := 0xff00ff00ff00ff00ff00ff00ff00ff
def goal_119 : Nat := 0x1515151515151f1f5757575757575f5f1515151515151f1f5757575757575f5f
def roots_119 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_123 : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
def goal_123 : Nat := 0x115511551155ffff117733771177ffff115511551155ffff117733771177ffff
def roots_123 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_125 : Nat := 0x33333333333333333333333333333333
def goal_125 : Nat := 0x5555555555555f5f555f5f5f555f5f5f5555555555555f5f555f5f5f555f5f5f
def roots_125 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_126 : Nat := 0x55555555555555555555555555555555
def goal_126 : Nat := 0x333f333f333f3f3f33ff33ff33ff3fff333f333f333f3f3f33ff33ff33ff3fff
def roots_126 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0x1115111511151f1f1157135711571f5f1115111511151f1f1157135711571f5f
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_27
def pairsG : List (Nat × Nat) := [(19, 3), (25, 9), (26, 10), (27, 11), (19, 17), (25, 17), (19, 18), (26, 18), (25, 24), (26, 24)]
def r1sG : List Nat := [19, 25, 26, 27, 19, 25, 19, 26, 25, 26]
def r2sG : List Nat := [3, 9, 10, 11, 17, 17, 18, 18, 24, 24]
def mpG : Nat := 0x3ff
def pool6G : List Nat := [29803231249155]
def xsM : List Nat := roots_27.map (· &&& dom_27)
def goalM : Nat := goal_27 &&& dom_27
def NN : Nat → Nat
  | 3 => 1
  | 4 => 4
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x32e4859b
  | 4, 0 => 0x9d277db139a0613537c7aded2543baa6
  | 5, 0 => 0x9d277db1
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xa0a0a0a0000f0ff0f0000c0c0c0c5050505f000f00c0c0000a0a0000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x883
  | 4, 0, 0 => 0xaa7453e4aa04aa34
  | 5, 0, 0 => 0xaa74
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 13
  | 4 => 16
  | 5 => 16
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 28 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x5ec00ffedda13aeb757b
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xec0ffc0cdf130e30030
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 10 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 10 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 8 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 8 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 8 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 8 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 3 0) :: stateWiresD n (ids >>> 3)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 3 0) :: stateWiresS n (ids >>> 3)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 4 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | _ => 0
def CH : Nat → Nat → Nat
  | _, _ => 0
def CV : Nat → Nat → Nat
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 1 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_27 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_27 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)], [(0x2222222222222222222222222222222222222222222222222222222222222222, 1)], [(0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7)], [(0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6), (0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7)], [(0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_27 == dom_27) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_27 goalM u ys) : RunD dom_27 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_27 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 4 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 4 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 1 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 5) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_27 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_27 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_27 roots_27 goal_27 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_27 goal_27 := by
    have h0 : isConstB dom_27 goal_27 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_27

theorem low_27 : Lower dom_27 roots_27 goal_27 6 := S_27.noCircuit

theorem low_31 : Lower dom_31 roots_31 goal_31 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf0f0f0f0, 1, 5)] (by decide +kernel) (by decide +kernel) low_27

namespace S_47
def pairsG : List (Nat × Nat) := [(5, 1), (7, 3), (35, 3), (5, 4), (7, 6), (14, 6), (13, 9), (14, 10), (42, 10), (15, 11), (43, 11), (13, 12), (14, 12), (35, 33), (37, 33), (35, 34), (42, 34), (37, 36), (39, 38), (46, 38), (42, 40), (43, 41), (45, 41), (45, 44), (46, 44)]
def r1sG : List Nat := [5, 7, 35, 5, 7, 14, 13, 14, 42, 15, 43, 13, 14, 35, 37, 35, 42, 37, 39, 46, 42, 43, 45, 45, 46]
def r2sG : List Nat := [1, 3, 3, 4, 6, 6, 9, 10, 10, 11, 11, 12, 12, 33, 33, 34, 34, 36, 38, 38, 40, 41, 41, 44, 44]
def mpG : Nat := 0x1ffffff
def pool6G : List Nat := [16557350650113]
def xsM : List Nat := roots_47.map (· &&& dom_47)
def goalM : Nat := goal_47 &&& dom_47
def NN : Nat → Nat
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x3b576e79
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffff00000000ff000000ff00f0f00000f0f0cccc0000ccccaaaa0000aaaa
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x46885
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 48 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x1ffe504fc8ff07396bee7b6f6ce6ee5f
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x1ffe000f80fe063860e01b0f6c606647
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 25 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 25 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 5 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 5 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 5 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 5 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 3 0) :: stateWiresD n (ids >>> 3)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 3 0) :: stateWiresS n (ids >>> 3)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 2 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | _ => 0
def CH : Nat → Nat → Nat
  | _, _ => 0
def CV : Nat → Nat → Nat
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 1 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_47 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_47 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24), (0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_47 == dom_47) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_47 goalM u ys) : RunD dom_47 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_47 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 1 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 5) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_47 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_47 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_47 roots_47 goal_47 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_47 goal_47 := by
    have h0 : isConstB dom_47 goal_47 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_47

theorem low_47 : Lower dom_47 roots_47 goal_47 6 := S_47.noCircuit

namespace S_59
def pairsG : List (Nat × Nat) := [(19, 3), (35, 3), (25, 9), (26, 10), (42, 10), (27, 11), (43, 11), (19, 17), (25, 17), (19, 18), (26, 18), (25, 24), (26, 24), (35, 33), (35, 34), (42, 34), (42, 40), (43, 41), (57, 41), (51, 49), (57, 49), (51, 50), (58, 50), (57, 56), (58, 56)]
def r1sG : List Nat := [19, 35, 25, 26, 42, 27, 43, 19, 25, 19, 26, 25, 26, 35, 35, 42, 42, 43, 57, 51, 57, 51, 58, 57, 58]
def r2sG : List Nat := [3, 3, 9, 10, 10, 11, 11, 17, 17, 18, 18, 24, 24, 33, 34, 34, 40, 41, 41, 49, 49, 50, 50, 56, 56]
def mpG : Nat := 0x1ffffff
def pool6G : List Nat := [29803231249155]
def xsM : List Nat := roots_59.map (· &&& dom_59)
def goalM : Nat := goal_59 &&& dom_59
def NN : Nat → Nat
  | 3 => 1
  | 4 => 10
  | 5 => 28
  | 6 => 15
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xe5fc563c
  | 4, 0 => 0x9646d34373621b336f58aef45e885d1a5c1fce9c4df14bb82a705c442854e6740aa1804209fc615b
  | 5, 0 => 0xd89f637bd88f1b14d0fd7416c9e93b37baebfd4989d5217f888ffbb98587c4927d3bef657a2f5a5a795292f66a367190670f24d1670c46a4641c84cb6085567054abd7a9518fca974006344431a80ded308138b123ac983a1c2b91e019da406211ac5fa50f63a6900ed2da210c6a4ba3
  | 6, 0 => 0xff13f26ae4fac21bdf9b2bafbc5f363ebb341e12a967b5099113e5437a230fa4771306257407ca1a5bafac8c43cbfcf33d56226338da78c00d6ebd47
  | 7, 0 => 0xf0260ba
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf000f000f000ff0f0f0f00000000f0f00000f0f0000c080c080c080c08a000a000a000a00f000c000f000c00c0c0c0c0c0c0000a0a0a0a0a0a0a0a
  | 0, 1 => 0xa0a0a0a0a0a00000000f0f00000f0fa0a00000a0a0000303030303030f0fc000c000c000c00a080a080a080a08f0f0c0c0f0f0c0cf000f000f000f00
  | 0, 2 => 0xf0c00000f0c0000505050505050505303030303030303f0f0f0f0c0c0000e0a0e0a0e0a0e0af0f0f0f0f0f0000f000f000f000000c0c0c0c0c0c0c0c
  | 0, 3 => 0xf0a0f0a0f0a0f0af0c0f0c0f0c0f0cf0f0f0f03030303000000000000f0fc0c00000c0c0000f0f0a0a0f0f0a0af0a00000f0a0000f0f0f0f0a0a0000
  | 0, 4 => 0xf0000000f000000f0f0f000f0f0f00e0e0e0e0e0e0e0e
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x20403
  | 4, 0, 0 => 0x4824004151040415140f420100e420100d414800c41852ca4248040414100741851034
  | 5, 0, 0 => 0x18509001464001ce519a2103546648400560521001461505875197210014620054e51852040152151400518521655541484005185213414614840a5488400395221000d5
  | 5, 0, 1 => 0x489210014615f403518578b015d14801554854001d52148040500520101121480155745210014521001c518921b01452100405
  | 6, 0, 0 => 0x1857c8400600621000e518521000e618521001661852106c06189148400600615000751852102c0618522240061a1148400600614801551852100036185210015601214840051852204006
  | 7, 0, 0 => 0x61484005
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 22
  | 4 => 28
  | 5 => 34
  | 6 => 40
  | 7 => 34
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 60 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 6 0) :: stateWires n (ids >>> 6)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x143141fff814bf83f5b6bf6fb4b04b275e75f2d7edf6be6be7
  | 0, 1 => 0x5f35f380f814978174a940904a1ca3c2f9af9fffffffd79d7c
  | 0, 2 => 0xfe0fd6d065061281209fff6fbfffffffffffffaf3af96bf6fb
  | 0, 3 => 0xfffffffffffffffd2ac000000b40b54ff9ffbff83f5bffebf7
  | 0, 4 => 0x75074b3ff3ffbffffff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3c73c1fff8003f03f0000007b03003260061e0c18c001e21e7
  | 0, 1 => 0xf10c001f81fc3003019f39ff00003c018019ff1bff787187c
  | 0, 2 => 0xf00f0078778633e7309ffe6000f10ffffffe030e300060c67b
  | 0, 3 => 0xcf9cfff9f79fffff30800007f3003007f8ff9f303301ffe180
  | 0, 4 => 0x6006003fe3ff87ee7ff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 25 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 25 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 35 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 35 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 35 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 35 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 6 0) :: stateWiresD n (ids >>> 6)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 6 0) :: stateWiresS n (ids >>> 6)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 6 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 3
  | 5 => 13
  | 6 => 10
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xd66476fa888ffbb98569ce3b
  | 5, 0 => 0xf68ade7ee5ece2a2d8cbbff0cc833fdfbb78fa156216d57f56a9bb9f4d507cb844c40fa42f4793972eb3dbda0f0260ba0e2ff8a7
  | 6, 0 => 0x9d544d899374a8b28c1e741e78f12a1a6ecbae436cb2dc48638b81de4638bc03104786800f0260ba
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x61000e100021000a100c410000000
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 20 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x48
  | 5, 0 => 0x165844602
  | 6, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 5 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_27 roots_27 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 3 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_59 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_27 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_59 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_59 == dom_59) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_59 goalM u ys) : RunD dom_59 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_59 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 10 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 10 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 28 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 12 16 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 28 → Z 5 i = true := (range_split z5_0 z5_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 15 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 15 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7 : ∀ i, 0 ≤ i → i < 1 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 7) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
  · exact fun i hi => z6 i (Nat.zero_le i) hi
  · exact fun i hi => z7 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_59 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_59 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_59 roots_59 goal_59 8 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_59 goal_59 := by
    have h0 : isConstB dom_59 goal_59 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_59

theorem low_59 : Lower dom_59 roots_59 goal_59 8 := S_59.noCircuit

namespace S_87
def pairsG : List (Nat × Nat) := [(5, 1), (7, 3), (19, 3), (5, 4), (7, 6), (70, 6), (19, 17), (21, 17), (81, 17), (19, 18), (21, 20), (23, 22), (86, 22), (69, 65), (81, 65), (70, 66), (71, 67), (83, 67), (69, 68), (70, 68), (81, 80), (83, 82), (86, 82), (85, 84), (86, 84)]
def r1sG : List Nat := [5, 7, 19, 5, 7, 70, 19, 21, 81, 19, 21, 23, 86, 69, 81, 70, 71, 83, 69, 70, 81, 83, 86, 85, 86]
def r2sG : List Nat := [1, 3, 3, 4, 6, 6, 17, 17, 17, 18, 20, 22, 22, 65, 65, 66, 67, 67, 68, 68, 80, 82, 82, 84, 84]
def mpG : Nat := 0x1ffffff
def pool6G : List Nat := [25387937628417]
def xsM : List Nat := roots_87.map (· &&& dom_87)
def goalM : Nat := goal_87 &&& dom_87
def NN : Nat → Nat
  | 4 => 9
  | 5 => 54
  | 6 => 25
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xd6cf9d6aa575ffdf952487549377fe42833ba4d665d7fef547af6d13402372880157636e
  | 5, 0 => 0xfbf3274df42122faf408721ef3a4b6d0eb27cde9c42f2432c25e6f23c102d0f8bf098d11b7df326fb3f2cac6af33fb1ea4de6df6a1e57a86a0a83da6a038f1749377fe42906be43a8ffc98088d02b79986864a3178669303757aa16b704c27a36678cd535f53ddcc5b8d0fea5ae691d659a3691857fda21d5758494154dfac775470604550339eac4f7f50214e96a013443406d9426744fd41947d5b3d33f55b375fab4a36f05f1826bc484826b405ac229ed9cf1f9f85281d2209fc19b0c455138b4c9d102c2cfa0fd389640e2700520a49318504ae2bac
  | 6, 0 => 0xfd49f425ea29ef51dfeb210ec42f2432bc643a82a0a83da6a038f174979983d08ffc98088e44897d8ce690a670deff6f5f3c5e635d1ca9f8547060455399b0cd5011dc7d36f05f1836deac4f35c40b4430bb64182e4fde1029e2fd2e10ccfb580e270052
  | 7, 0 => 0xa038f174
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf000f00000000000f000fcc00000000000000cc0000aa00aa0000000000aa00aaff00cc0000000000000000f000f00000000000f000f0cc00cc0000000000cc00cc55005f000000000055005fff00ff0000000000000000
  | 0, 1 => 0xfa00f00000000000fa00f0a000a00000000000a000a0cc00c00000000000cc00c0ff00f000000000000000003300330000000000330033ff00000000000000cc0000cc00cc0000000000000000aa00a00000000000aa00a0
  | 0, 2 => 0xf000ff0000000000f000fffc00fc0000000000fc00fcc000c00000000000c000c0ee00ee00000000000000000f000000000000000f0000ff00f00000000000ff00f0fa00fa0000000000000000ff00000000000000ff0000
  | 0, 3 => 0xaa00aa0000000000000000ff00550000000000ff0055fa00fa0000000000fa00fa00000f000000000000000f0000000000000000ff00ff0000ff00000000000000ffff00cc0000000000ff00cc5500550000000000550055
  | 0, 4 => 0x5500ff00000000005500ffff00ff0000000000cc00ccff00ff0000000000a000a00000aa00000000000000aaee00ee0000000000cc00ccff00f00000000000ff0000aa00000000000000aa0000ff00ff0000000000aa00aa
  | 0, 5 => 0xff00ff0000000000ff0000ff00ff0000000000f000f0f000000000000000f00000ff00aa0000000000ff00aae000e00000000000e000e0ff00a00000000000ff00a0ee00000000000000ee0000fa00000000000000fa0000
  | 0, 6 => 0x8800880000000000880088ff00000000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x3c238040cd14c40c220c40c220040c82c040ca14940881c040c614440c20404
  | 5, 0, 0 => 0xc215c015b48308550c261a01500c2600564318501500d82c055c30850150595140548308801500c215450851d3014308a140548308531520c2140540308545500c21445
  | 5, 0, 1 => 0xa0308501430859c0540398525430854c0540308595430a160050c216401500e314058830850142147680540214701430a138054030a07d5e0c260054052c701507423805
  | 5, 0, 2 => 0x4821470150ac214056d00c52d5e0c214050c584b01500c2200548309801500c214c50c215a01500c21405003088010314b680540314b016a0c214050e908501421611c05
  | 5, 0, 3 => 0x4ad08501430852005b030a1014f0c2140540260701430858405
  | 6, 0, 0 => 0x403085c4064030853806403085009641d0c2140640308503060100851c05bd00c214066d00c214060100c26005403b42140642e0c21406b100c214064030a014064900c2140640398214060120c21405
  | 6, 0, 1 => 0x4030851c06403095140640308584060030858405403085680600308568050100c2140540308560060100c52c05
  | 7, 0, 0 => 0x100c21405
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 28
  | 5 => 34
  | 6 => 40
  | 7 => 34
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 88 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 6 0) :: stateWires n (ids >>> 6)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x1921a258869116edfbffbd120e6de5ddae69da912041fff120
  | 0, 1 => 0xffffffa14b26ed734edfff1204a32c4fc96d12d72040b76fdf
  | 0, 2 => 0xe6de5dfbefbfe933065fff1201921a27ffffffffe241f25fc4
  | 0, 3 => 0x5bb0807eb7f93fffffe00000000076f83680eff7bfed489020
  | 0, 4 => 0xa6d81dfffeddbfffb7605201bfffdbb7ffff91649f89ffffff
  | 0, 5 => 0xfffff27fff6ef803901f77fdfe6de5dfddff7fe4bf89f25fc4
  | 0, 6 => 0x4614adf25100
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x39f1e3980680006c38ff38000c60e1c18e68dbfffc7fffe000
  | 0, 1 => 0xc60efc0000000c03461fc0000ce32e4fc06800c700000001c0
  | 0, 2 => 0xc7fe1ffbe78f800306063e0003801e07f07fe31ec001f01fc0
  | 0, 3 => 0x1b0007f27fe31efbfe03e007000fff83f80ffe73fedfc9e38
  | 0, 4 => 0xffff1ffffe8dbffc00003600731fd1b7f07f00000381ffe1c7
  | 0, 5 => 0xffffe07fff0e3003801f37fc7000c187c07f00c03781801dc0
  | 0, 6 => 0x6000df00000
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 25 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 25 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 50 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 50 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 50 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 50 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 6 0) :: stateWiresD n (ids >>> 6)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 6 0) :: stateWiresS n (ids >>> 6)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 7 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | _ => 0
def CH : Nat → Nat → Nat
  | _, _ => 0
def CV : Nat → Nat → Nat
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 1 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_87 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_87 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xcccccccccccccccc0000000000000000cccccccccccccccc, 62)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_87 == dom_87) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_87 goalM u ys) : RunD dom_87 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_87 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 9 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 9 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 32 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_32 : ∀ i, 32 ≤ i → i < 48 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_48 : ∀ i, 48 ≤ i → i < 54 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 6 48 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 54 → Z 5 i = true := (range_split (range_split z5_0 z5_16) (range_split z5_32 z5_48))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 16 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_16 : ∀ i, 16 ≤ i → i < 25 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 9 16 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 25 → Z 6 i = true := (range_split z6_0 z6_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7 : ∀ i, 0 ≤ i → i < 1 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 7) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
  · exact fun i hi => z6 i (Nat.zero_le i) hi
  · exact fun i hi => z7 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_87 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_87 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_87 roots_87 goal_87 8 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_87 goal_87 := by
    have h0 : isConstB dom_87 goal_87 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_87

theorem low_87 : Lower dom_87 roots_87 goal_87 8 := S_87.noCircuit

theorem low_91 : Lower dom_91 roots_91 goal_91 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf0f0f0f0000000000000000, 17, 81)] (by decide +kernel) (by decide +kernel) low_27

namespace S_94
def pairsG : List (Nat × Nat) := [(14, 6), (70, 6), (14, 10), (26, 10), (14, 12), (26, 18), (30, 22), (86, 22), (26, 24), (30, 28), (70, 66), (70, 68), (78, 74), (90, 74), (78, 76), (86, 82), (90, 82), (86, 84), (90, 88), (94, 92)]
def r1sG : List Nat := [14, 70, 14, 26, 14, 26, 30, 86, 26, 30, 70, 70, 78, 90, 78, 86, 90, 86, 90, 94]
def r2sG : List Nat := [6, 6, 10, 10, 12, 18, 22, 22, 24, 28, 66, 68, 74, 74, 76, 82, 82, 84, 88, 92]
def mpG : Nat := 0xfffff
def pool6G : List Nat := [103759397389830]
def xsM : List Nat := roots_94.map (· &&& dom_94)
def goalM : Nat := goal_94 &&& dom_94
def NN : Nat → Nat
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x7b1311cf
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x555500000000000055550000aa00aa0000000000aa00aa0141414140000000014141414222222220000000022222222555555550000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x46885
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 95 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfa3e8d737daded7fffffffc82
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf83e0c731ca4ad31b4efffc00
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 20 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 20 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 5 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 5 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 5 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 5 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 3 0) :: stateWiresD n (ids >>> 3)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 3 0) :: stateWiresS n (ids >>> 3)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 2 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | _ => 0
def CH : Nat → Nat → Nat
  | _, _ => 0
def CV : Nat → Nat → Nat
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 1 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_94 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_94 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffff0000ffff00000000000000000000ffff0000ffff0000, 48), (0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_94 == dom_94) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_94 goalM u ys) : RunD dom_94 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_94 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 1 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 5) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_94 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_94 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_94 roots_94 goal_94 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_94 goal_94 := by
    have h0 : isConstB dom_94 goal_94 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_94

theorem low_94 : Lower dom_94 roots_94 goal_94 6 := S_94.noCircuit

def isoMv_103 : List (Nat × Nat) := [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16)]
theorem low_103 : Lower dom_103 roots_103 goal_103 8 :=
  lower_iso isoMv_103 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_87

def isoMv_107 : List (Nat × Nat) := [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6), (0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)]
theorem low_107 : Lower dom_107 roots_107 goal_107 6 :=
  lower_iso isoMv_107 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_94

def isoMv_110 : List (Nat × Nat) := [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16)]
theorem low_110 : Lower dom_110 roots_110 goal_110 6 :=
  lower_iso isoMv_110 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_94

def isoMv_121 : List (Nat × Nat) := [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xff00ff00ff00ff000000000000000000ff00ff00ff00ff00, 56), (0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0, 28), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)]
theorem low_121 : Lower dom_121 roots_121 goal_121 6 :=
  lower_iso isoMv_121 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_94

theorem low_63 : Lower dom_63 roots_63 goal_63 9 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf0f0f0f0f0f0f0f0, 1, 5)] (by decide +kernel) (by decide +kernel) low_59

namespace S_95
def pairsG : List (Nat × Nat) := [(5, 1), (7, 3), (19, 3), (5, 4), (7, 6), (14, 6), (70, 6), (13, 9), (25, 9), (14, 10), (26, 10), (15, 11), (27, 11), (13, 12), (14, 12), (19, 17), (21, 17), (25, 17), (81, 17), (19, 18), (26, 18), (21, 20), (23, 22), (30, 22), (86, 22), (25, 24), (26, 24), (29, 28), (30, 28), (69, 65), (81, 65), (70, 66), (71, 67), (83, 67), (69, 68), (70, 68), (77, 73), (89, 73), (78, 74), (90, 74), (79, 75), (91, 75), (77, 76), (78, 76), (81, 80), (83, 82), (86, 82), (90, 82), (85, 84), (86, 84), (89, 88), (90, 88), (93, 92), (94, 92)]
def r1sG : List Nat := [5, 7, 19, 5, 7, 14, 70, 13, 25, 14, 26, 15, 27, 13, 14, 19, 21, 25, 81, 19, 26, 21, 23, 30, 86, 25, 26, 29, 30, 69, 81, 70, 71, 83, 69, 70, 77, 89, 78, 90, 79, 91, 77, 78, 81, 83, 86, 90, 85, 86, 89, 90, 93, 94]
def r2sG : List Nat := [1, 3, 3, 4, 6, 6, 6, 9, 9, 10, 10, 11, 11, 12, 12, 17, 17, 17, 17, 18, 18, 20, 22, 22, 22, 24, 24, 28, 28, 65, 65, 66, 67, 67, 68, 68, 73, 73, 74, 74, 75, 75, 76, 76, 80, 82, 82, 82, 84, 84, 88, 88, 92, 92]
def mpG : Nat := 0x3fffffffffffff
def pool6G : List Nat := [87202046476545]
def xsM : List Nat := roots_95.map (· &&& dom_95)
def goalM : Nat := goal_95 &&& dom_95
def NN : Nat → Nat
  | 4 => 2
  | 5 => 20
  | 6 => 130
  | 7 => 171
  | 8 => 21
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xc53bc2773e0c695e
  | 5, 0 => 0xed59b99be2cfcee7c29cb85dc2347aaba3b124b1a101f1969f6f512b9aa7c73d9974bb2193a82ec089ca8d8569fe25165f62ae27429f7ce83e13d7c32eac65652e5c830429962dee205bc9ff0c78d5a7
  | 6, 0 => 0x7d74c2877d149fc278a3eb067869ca66748462af737cbd296f6e5ddf6ddbbd746cab9b576c4c94c56bcc1b1b6b158a3d69143386664a6c3564a9967263aa40a7634202f5627f501659614cc758ffa948587a04165836f9ce54c1e933549afd364adb1e634a5f579d48fc75294792e60e4586127942a280734182524b3bc5c0fb38169ff036f86797355b158e3246b6a43231b9b02dbe9fd22a6af57828530dc323d4f7c623823642218a939921697cec1ec132e71daaf7f61c6b53ad1bcfa8b11b26eb561ac5c5e2172ae0011589300e11a7c293113d05b910c079e20fcd5db80e998a820c80440c0bedfaab0b568046091c6f41088ef949084bc3620060ac74
  | 6, 1 => 0xfef02400fcc8ef4dfa977f8af71e8aaef2ecee9df2ccd943f205a5ecefcd9147ef7f07c7eed05fedeec83648eca395f0ea35caa1e76735efe6b20002e56ff2bfe462fae6ddf32635dc08ba15d71489a9d2365486d0ad74aec7ae4a0fc4d7f435c23f04d9c11d5d39c0b95019bd65b97fbc3dece3bc1b50f5bbc625e4b7fab966b73699ccb5165802b446cb13b36d4485b34942aab30442d8b1fa03f8af65007aae215e0caddc0520a9e39df7a5f08c00a25921f0a1521e199a5d53039a59e38c9960fc1d9581607a94cfe621925413f090aa2c849044caa6900cb4948db07069884376d48519bfaf82e0549682d4fe1581f2d4e5813a240c80f2d7c5803da1d8
  | 6, 2 => 0xffd60e0bffb4439a
  | 7, 0 => 0x649315345f5b611c5ee34fbc5eaae2525c43cfa75a8628155a855e085a6d6e2f5890b4b7574253cc54eff27d53eb07ff53b27a28518f7ded4fda7b884f999d244c4c7ffa4bd03ee84ba55e744b1424ae49fb344e48ca1dbc4812457b4598d9b843bb2a7b42f0cef842d540703ff00e5c3fad44e53e3054693d56bdcb3d2e166a3c494b563bcb541f3b5260b639a2473c386a8eda2f003c33282ba50e258025e124675ead20f270ef1fe26bd31fd2dd661f7580731ec8a14c174e6b5615db4d20148a457313f27ec2129a63661096be08102d7ff90feebe940f114c8d0c317dcb0a612d8f08e43d13076b4d0c06bfde4603ad0bbb0211eb80011093880091e9c0
  | 7, 1 => 0xbb6450a7baaba8f4b8d85f8cb8a236eab838684bb60dfb4eb5315adcb50bed72b4aa0870b45de1d4b030e20eafc39c3dafa712ccae166edfaddfa7d0ac640890ac5f927ea9594baca789cb4da6646c86a41c08bfa2e17a9ba23fb249a21f0369a16e34be9a6431699a1d8b9699aeab2998a705a39278728f914c46aa90abafd68f24d3da8aaa592c8766cf19867d7b0985e9de9d81f5d0b581b6bb1f80241ab47e1635127b83743f7b5c90c67add976c7a544587798913717893907a76d255317646de6b75a041517504c402744e3c4c73aac67373558dd272f21ec0719a8c956fc089746e5f80a26e54711a6db588ec6ca457a06a7f570e693ce3df673c37d1
  | 7, 2 => 0xfe541c63fb1bb63cf8623250f852e3b6f7c46a27f65a0fe6f5cf717df5993204f5748c36ee4f40f7ee2e736eedc8ba67ed3e1bfeeab8c6a0e8a06e58e784f898e6f054dee5d76e0ce255bf92e1f7d269de494dd9dd46188ddd2501e0dc60e246d9d450ead9667cead92f6d67d7c334a0d6b9b840d6131b26d5c3a1fcd55b2a88d20849b8d0a5b099ce0e8324cd6949b4ccb413c7c9465139c4d7f435c422be48c2dac1d6c2727bd2bd3ccc36
  | 8, 0 => 0xfe90c564de02a806d309f04abf6890afb6d73b30a3407d8c98d50eed981c673a937eb99491cea01a83d52acc7fb0708f681b177264d78d5f635a9ce339b48ded315bc6453123386e263adc022045feb61a9ed4b0
  | 9, 0 => 0xdc0183aa
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff00ff0000000000ff00ff00888888880000000088888888f0f0f0f000000000f0f0f0f0eeeee0e000000000eeeee0e0ff88ff8800000000ff88ff88eeee000000000000eeee0000e0e0e0e000000000e0e0e0e0ffffffff0000000000000000
  | 0, 1 => 0x999999990000000099999999eeeeeeee0000000000000000ffff000000000000ffff0000ffffffff00000000ff88ff88cccc333300000000cccc3333aaaaaaaa00000000aaaaaaaaeeeeeeee00000000eeeeeeee0000ffff000000000000ffff
  | 0, 2 => 0x111111110000000011111111fffff0f000000000fffff0f0ccccc8c800000000ccccc8c8aaaaa0a000000000aaaaa0a00f0f0f0f000000000f0f0f0fcccccccc00000000ccccccccaaaa555500000000aaaa55553333cccc000000003333cccc
  | 0, 3 => 0xffffffff0000000000000f0f00000f0f0000000000000f0f0000000000000000ffffffff007700770000000000770077aaaaa8a800000000aaaaa8a8ccccc0c000000000ccccc0c055555f5f0000000055555f5f33333f3f0000000033333f3f
  | 0, 4 => 0xffffaaaa00000000ffffaaaaaaaa000000000000aaaa0000ffffcccc0000000000000000ff00ff0f00000000ff00ff0f5555555500000000555555553333333300000000333333330000eeee000000000000eeeefffffcfc00000000fffffcfc
  | 0, 5 => 0x777777770e0e0e0e000000000e0e0e0eaaaaafaf00000000aaaaafafffffcccc00000000ffffccccffffffff0000000088888888ffffffff000000000000aaaacccc000000000000cccc0000000033330000000000003333
  | 0, 6 => 0xffffcccc3333ffff000000003333ffffcccccfcf00000000cccccfcfff00ffaa00000000ff00ffaaeeeeaaaa00000000eeeeaaaaffffffff00000000000033331111ffff000000001111ffffffff000000000000eeee0000
  | 0, 7 => 0xeeeeeeeeaaaaffff00000000aaaaffff0000aaaa000000000000aaaaffffffff0000000011111111333330300000000033333030f0f0ffff00000000f0f0fffff1f1f1f100000000f1f1f1f1ff11ff1100000000ff11ff11
  | 0, 8 => 0xcccc000000000000ccccff00ff3300000000ff00ff33eeeecccc00000000eeeecccccccceeee00000000cccceeeefefe000000000000fefe0000ffffffff0000000005050505555550500000000055555050fffffafa00000000fffffafa
  | 0, 9 => 0xcccccccc0000000088888888f8f8f8f800000000f8f8f8f8fefef0f000000000fefef0f0000055550000000000005555bbbbbbbb00000000bbbbbbbb222222220000000022222222ffff111100000000ffff1111ccccffff00000000ccccffff
  | 0, 10 => 0xffffffff00000000cccc0000fcfcfcfc00000000fcfcfcfc444444440000000044444444050505050000000005050505fafafafa00000000fafafafaffff333300000000ffff3333333300000000000033330000ffffffff00000000cccccccc
  | 0, 11 => 0xffffeeee00000000ffffeeeeffffffff00000000ffffcccc000000000000000033333333ffffffff00000000ffff0000cccccccc00000000cccc000000000000000000000000fffff3f3f3f300000000f3f3f3f3ffffffff00000000aaaa0000
  | 0, 12 => 0xfafa000000000000fafa0000ffffffff00000000eeeeeeee000000000000000055555555fefefefe00000000fefefefeffff888800000000ffff8888fafaf0f000000000fafaf0f0ffffffff00000000aaaaaaaaffffffff0000000033333333
  | 0, 13 => 0xcccc888800000000cccc8888ffff000000000000aaaa0000ffffffff00000000ffffaaaaffffffff000000000000ffffc8c8c8c800000000c8c8c8c8fcfcf0f000000000fcfcf0f0555500000000000055550000030303030000000003030303
  | 0, 14 => 0xfcfc000000000000fcfc0000ffff000000000000cccc0000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x614200406080804
  | 5, 0, 0 => 0xe14a1800a341852e01468312040296061448050e14a9400a1c2840c014683124c02870a4888050e1451000a343851e0146830a24728d180c2895061448200a1c28b140141851220028704043005
  | 5, 0, 1 => 0x3a3418512a3428938014385346c02870a68c805
  | 6, 0, 0 => 0xe1490a3e798e870a4918861a1c29a28018ea70e1492660e1490a10958b240a4850060e0490a10018b070a8d1006001c29a280146870a2430e60e1490a420190070a6850060e0890a26018b070a4851f60e14d0a280183853428f006
  | 6, 0, 1 => 0x581c2a9149586852428e0060e1491410018b070a4852b61a1c29214bd86870a28c0061a1c90a5c0186870a496806481490a3c0186870a545006581d48a26018687242959360e080921401838a444c40060e1490a10a9838552294006
  | 6, 0, 2 => 0x2c1c29232018e8d0e151a261a1c28a449586870ad450061a1c08a44018687121898061a1c29a46019a05242840060e159924c0186870a4853260e14929280196070a685006003418512014385242988063a341852429838560485006
  | 6, 0, 3 => 0x2c1c2925a0186870a5110062c1c2951401868772485006061490a10018385342840061a1c2862e018687120430063a1c28224298b070a68a0061ae029214019b8d0e1490a62c1c2890c0183851488f006581c28a6c018b070a48d806
  | 6, 0, 4 => 0x581c2a946018385468840061a1c2bf2429838524f9e8061a1c292463993870a9910060e1492d3c0186870a4853c61a1c0a914018eac0e1548a62c1c28a3001868c061490a61a1c28a76018e870a2910860e14112460183ba0a491806
  | 6, 0, 5 => 0xe4919310018b07744850061b18292140186870a4851f60e1491a280183858aa450064e1c92626018385242840e62c1c2b514018385882840062c1c29a46018385084850060f0c292140186870a4854261a1c2928201a0070a48a006
  | 6, 0, 6 => 0xe1492698018683242898061a1c2cb94018b070a29d8062c1c2944401a4870a4850060ee890a3c018385044850060e149143c018385902a38060e15a8a3c018385044850e61a0c28a440186a40a4850063a343851219838524295886
  | 6, 0, 7 => 0x1a1d1a22601838512083006a41c28aa20186870a2910e61a1c292469586870b4054f61a1c09246018b079c4850062c1c29282018b030a4850060e14486100183cd0a4850061a0c28924018385042910060ee828a4401838534293006
  | 6, 0, 8 => 0xe149233c0186870a295a26
  | 7, 0, 0 => 0x2c1c292142003801a1c2890c0186870a4852b00e34385242ac0071a1c292ae28039d1a1c2921419c385120890a00e1c292149840071a1eb051228038d0e144d01401c6879c1490a00e34385242aa8071a1c90a2620038d0e1490aa801c385124850800e343d30a291007
  | 7, 0, 1 => 0x1a1c292157403dc1a1c2924601ceac1a1c29214e746870a4852371a1ec851488038d0e1494b1401cb070a4948a00e34385256c500780343852428038d0f582924601c6870a4855a00e1c292522930071a1c2d0248c038d0e144921439c68724a451300e343d90a485007
  | 7, 0, 2 => 0x1a1c2921478038d0e1490ac001ef8d0e1490a00e746870a4852271a1c28a4528038d0e1448a4401ef0d0e1490a00e34385242a7807001c292147803070a485061001c00d0e2911300c00e8d0e1492360f58292142003870b4090a1001c6870a48d0a00e9c6870a291007
  | 7, 0, 3 => 0xc6343852428038d0e149234401d38d0e4851300e00e870a4850862c34385148803dc0e1490a1001c00d0e1491400c343852429b0071a1f105242803a01a1c2921401c6870a4b0a300e343851499100700583851488030d0e1658a4401c385904850800eb06870a491807
  | 7, 0, 4 => 0x4e343852498038d0e485262601c6870b2090a00e34385242b28070e149611420038d0f902921401c0070a4918800c1c2921421e8072c9c3852428038d0e145604401d6070a4850800e013870a4930060e1490a4620038d0e2490a2601c6870b1490a00e746870a485087
  | 7, 0, 5 => 0x1a1c292528c038d0e145064401c687ac1452200e58385242930071a1c2d0148803ac0e149291401c6870a4851700e34389024850070e1490a4420038d0e149231001cb070a2490a00e746870a4948a71a1f385242803c02c1c2921401c6870a2548a00e34385cc485007
  | 7, 0, 6 => 0x1a1c90a0c4c03960e1490a2801c3ba0a4850800e00e8d0e1452260e1490ad820038d0e1496b1401ee0d0e1452200e343ea0a4850072c1c2921478038d0e14923d201c687a61492300e006830a4850060034385342803160e1491a1401c6870a4854c00e34385242b4007
  | 7, 0, 7 => 0x1a1c2e1148803801a1c2a3440183d30a4850800e34385124830072c34385245003ac1a1c28a4401c6870a4b78a00e34385242b70070e1493e1420038d0e145234401c385242844700fb46870a4850070058385245003521a1c2921401c38524a450800e80b070a485007
  | 7, 0, 8 => 0x5834392144c03a71a1c2924601c687242919300e34385242a88071a1c292151c038d0e1490a5001e90d0e1452200e746870a2490a71a1c2822428038d0ee82921401c6870a4856c00e0038504485006001dd052428030d0e14923aa01cea71a1c29214e5838524283007
  | 7, 0, 9 => 0x58385342803002c1c292460186870b4096114e596070a4850071a1c90a444c03960e1490a4601d60d0e1548a00e34385124918071a1c28a4420038d0e1490ad201c02c0e1548a00c006870a4852b60034392464c030d0e1493e1401c0070a2910800c746870a485267
  | 7, 0, 10 => 0xd0fc42921401c007242898800c58385242910071a1c28a4544038d0e159921401cb0d0e14d0a00e586870a4918071a1c2a9148803a70e1490a1001d60d0e1490a4ae3438525c05007
  | 8, 0, 0 => 0x1a1c2921488038d0e149611401c00d0e1492300cb06870a4850071a1c292148c03803a343852429ae0d0e1490a00e34385242830071a1eb052428038d0e168121401cb0d0e1490a00e343852429300700583852428030d0e144921401c00d0e4851300c9c6870a485007
  | 8, 0, 1 => 0x6870a2910061a1e9852428038d0e149291401c6870a4850800e0038524284006
  | 9, 0, 0 => 0x6870a485006
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 32
  | 5 => 39
  | 6 => 46
  | 7 => 53
  | 8 => 53
  | 9 => 46
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 96 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 7 0) :: stateWires n (ids >>> 7)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf23fc07a49fe800230300489816cd3576e785abefffffffffffffff2bfcc7b6bfedbff2a25fff9504cd3576e785abeffffffe1040040
  | 0, 1 => 0x8c0c0122605bfffffe1040040ffca897ffe5413fffffffdefff6ab9a58d762d235537376a6fb99ffffffffffffffc00d5da0006afb
  | 0, 2 => 0x3fffffffffffffabaf2e576379d9537376a6fb99f32ca89187a5412aebcb95d8de7654e9ab29bf4d9151969ca274b72
  | 0, 3 => 0xffffff8410010000000000000000000007beffefc3500ce125004954dcdda9bee67eaebcb95d8de76ab232256411981514346a272189
  | 0, 4 => 0xffdeddfffef67d532224a6f9104ffefaf04100103c8ff01e927fa0ab232256411981514346a2721890035768001abeffffffffffffff
  | 0, 5 => 0x7acd9ea4cb2a2461e950454dcdda9bee67fffbebdfffdf76ffffff8532615bfffffe10428dbab8a08576250100041420002089
  | 0, 6 => 0x7bef7cd951d7dea276bfbabaf2e576379dbc8ff53e927fbbffdeddfffef67ffffffe10420c90035768001abefff2a25fff9504
  | 0, 7 => 0x7beffefd53f7fea6ffbff0014548000a26ffffffe10400405450d1a89c862734d5db9e16afbcd3576e785abefc8ff01e927fa0
  | 0, 8 => 0x2526000129cbc8ff43e927fa9ffefaf7fff7ddaaefdfb5d8feffffca897ffe5413fffffe5140440ab232256411983fffffffffffff
  | 0, 9 => 0xabaf2e0522615b36f5fb9e9fafffffffffffffffc008488000426054dcdda9bee67d514346a272189ffca897ffe5412aefdfb5d8feff
  | 0, 10 => 0xffffffd7725113befdfbdf9feffab2322564119808808004100400ddfdffefbfefffff6b67fffb58d544081289c0403ffffff5dcde76
  | 0, 11 => 0xfffffffffffffffffffffffdf76000000288c8627fffffffff9544abaf2e576251100000000006abbdd75f7ef9dafeffffffeb6f9144
  | 0, 12 => 0xddc8896fbe4413fffffffffffff00000052411883fffffffffffffffce8d7ffe745b77f7ffbeffbffffffffadbee77ffffffeb2721c9
  | 0, 13 => 0xab8e0c5762705bff2a24b6f9104fffffffffef77ffffffe1046afb89ad2e472369dbbefdfbdf9feffab0200564010004102042060100
  | 0, 14 => 0xef8a0877e65013ff2a255dc9404
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf03fc07801fe000030300001806cc3030678181e00e00001df8070f03fcc7801fe180e00001df8000000000070001c3fffffe0000000
  | 0, 1 => 0xfc7c3c7881e0380e3f3e0000000ffc0007ffe0003ffffffe007f8603b0f1876186240033360079987038fcf877e7fdc00fffe0007fff
  | 0, 2 => 0xfc703078818023ffc0c1fffe078038c0c076061d8000000007800033cfcf987e7e1c0e3c381d81e76003332001f99e3f13c39e279e76
  | 0, 3 => 0xffffff80007e1c003f3e0001f870000007ffffffc3f00ce1ff8079000c0c001e60180e00001d80070ffffffffe1fffff1ffffe27ff8f
  | 0, 4 => 0xffcccdfffe661c0000000078000ffcf0e00000003c0ff3fe007f87fff3327fe199e3f1c3c7e27e189000fcf80007fdffffcf9ffffe7e
  | 0, 5 => 0x7fff9fe40e3f3e01f9f87000fcf801e7e1fff3c39fff9e76ffffff8000601bfffffe00019870380000760000000c3c60006189
  | 0, 6 => 0x7ffe79dbf1ffffe27ffff038fcf87607fdfc0ff37e007f87038ccd877e661ffffffe0006189fc7ffff881ffffff00001df8000
  | 0, 7 => 0x77e7fdc00fffe007ffff000ccd8000661fffffffe206008fc7030789f802330ffff9e07ffffc70307f8181e3f1ffc1e207f88
  | 0, 8 => 0xf0e000079dbc0ffc7e007f89038f0e077e79d80e3f3e1d81ff7cf800067fe0003fffffe6180600fff0307fe181e3fff3f7ffff9ff
  | 0, 9 => 0x38f0e0000601b30f0f19e0787ecfb03067ff81e000ccc80006678fc7cfdf89fe63c0003060078181fff0307fff80200efffe1d87fff
  | 0, 10 => 0xffffff876000033efcf99f87e7e038302076019c0cf0c086180600cc3cfde79fe7ffffc3c7fffe189fc4000789e0003fffffe1d81e76
  | 0, 11 => 0xffcfcffffe7fdffffffffff9e76000000789f8627fffffffff8000038f0e076000000000000007ffffc70f1ff9f87e7fffffe0078000
  | 0, 12 => 0xcc0000679e0003fffffe1df9ff70000007fe199e33effff9ffffffffcc0c7ffe601b30c0c19e7e078ffffff801e661fffffffe27e189
  | 0, 13 => 0x38c0c0760601bff00000078000fffffffffe661ffffffe0007fff000c0c070061db3ec0c19f86078ffc0007fe00000c103066078181
  | 0, 14 => 0xcf800067e00003ff00001d80000
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 54 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 54 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 114 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 114 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 114 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 114 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 7 0) :: stateWiresD n (ids >>> 7)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 7 0) :: stateWiresS n (ids >>> 7)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 9 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 5 => 13
  | 6 => 212
  | 7 => 338
  | 8 => 24
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xde7deee6d90be6b3caf5a0e7b66d31a4a7f5de489aa076d19195e50171ac2f3052de058e40a5fa3732857e3b1f5fa42f008a3692
  | 6, 0 => 0x577ab9ee55c98eb9548144285407fcba51b40dff50db5f155050c0ac4903669246af49ed43e1bafd43aea6ea42de277f407aacc5401ac5c73fc0c04c3f384b593d647af13badff1b3827e51d3775cb483619463f35b9e7a335357766320d3573320359693182970a3158db013143446c3123386e2e7887a62a69c26c29b0fdb82583307724f7ba3924adf1f22423538924163a0b2396de8c2045feb61f4eb01d1e24d6591a1113e918d3c4001515fcf8139f8edf1367fd0812b9b77a129e070b11b4ae200e888be30e7176650e2d86ac0e204e310dce4c490d479ca10c4e72860af54d93099d32ee0867395407e28b480711dcb2031d60720259052a021df671
  | 6, 1 => 0x9ec9d9149d52a8be9cc0fc039c8da469996b0ffc993fe57098a705a3981c673a97f6f534959c61899511c32094780a02909c97c99091598f8f4a50668e951a798bf3bfd18b0c77208a97b1b387ffa58787250e2d86bb9f94869a6fc48647dee9851e05258434896883d52acc8375f55a82aea21082982cd580a42d637f8b77307b1686197a196efd79cfa6b67945084d7912653576e3cb6176a26c53768155a675bd360c7538c6ce7442aa7372c2d0b07200a27b70d45fec6bf6656a6b9523a36af1adca69e4ddc3688b6a076800cb9e6634e5eb647893d563dd58df631961d45ed599bd5e3447fb5d8b8fbf5d7f120e5d04400c5cee90aa5a855e085828f76b
  | 6, 2 => 0xe9ea5384e8a3503fe68c4a57e509eb59e2541684e0528ee7e02364a0dfb96677de64daf3ddfaf4d8ddbe697edd2501e0dd177e41dceb80afdc319436dc0183aadbb8eccbdb75c3fdd94c6222d85f7d8dd7ad2db8d4e26cefd39697c6d19fa641cfc216cace7529c8c58e126dc527d696c422be48c2bac0a3c06d2c79be9d5595bdad1ecbbd228062bc92f95cb9a5c9a2b887e1c1b83b1698b7b0782fb758e416b738aa05b6d73b30b6c51ed6b6b19d08b4d83759b4d15d15b31e69b7b3036be4b2ab37feb2532b35b19e67f7afa712ccadfbabaead4ed288acf59726a85ca048a7b874bea6d33e77a6cdcf29a548d238a502b2dfa3d8d91ba2ef5d5ea230c950
  | 6, 3 => 0xfe90c564fe8ed414fe0435abfb86214afb2d1950f9bb783cf8073618f6de9b3ef5e6e234f3eb8dd8f3e1b1cef1e563fdf12fc89fedc8ba67ed0ecdeeecbc3d13ec7c6d3deb8ed19deaa8e792ea376652
  | 7, 0 => 0x2e42afd62dccf9142dbdc0932d40ea3e2cdb0d5a2c88163d2bed97702b2af3e02ac6843e2a82883328af9a5f281d78b0278417b1276bf29426902afb26569c1025f2d2ef25c83ef124ff47212435fb022293095822472312202dbc6d1d317e921ce086db1cb732851b40aeae1b105db81a3de146190cc45517fbcf3216a42e16160eed0415a1f1701481e5d8146653b112f5508c1256497e0e9a74930e6c41160da4b7a20d8c9dfd0cab34810c3db0a10b817cc60b7766c70b314bd10b2e44050a67b3180a04aa7a0998f25108cd4ee107d5570506bfb2000668893a0426ea1e01a3e0d901776b38015ab502011e2fd601079cd20106568700f54da500c88a75
  | 7, 1 => 0x5a44be38591a7b9858c4e475588447d75791ba2b577a95a05683237b543796e853e30ad053b5c66e53a74003538b49c552ead60551b368b950338ef650038fd14f5c83374f49a58f4f27b5054ef623904c7bbd904c722d774a7aa79a4a22ccc0492052cf48a1600e46b480734587c39644e8bc8841e9521b4190ca34412ce79d40a8b60f404e273c3eb16dc33d2617ac3c9cd1523c809ff13b981ee43b5fc1eb386d1a4536d20b0d367cfe5835eac25c34d9166134aa89de345cc566340b82d033ee395433cb7f323398c99133245cca32b06b5f328d73a3323162b33224ecb53178bb00310af625304fade52f49e9902ee77eef2ee6efa42e88f3c52e63b11b
  | 7, 2 => 0x8ffeee818f0f263d8d056f3f8cdb68298c1c8bfc8bf8850189daece089ce2f2488c15f1d884e22da8728ca3f86a9506785d64f288590226a857d490f8497020183ffe23783aaa8898364649a82b448c382968a33828fb82e826b2747814997618085d470806fb2f18040fabf7df908f97d4367107c164f9a79fe62af775efc72775efbcc7567b37a75656fe273e7d5d773695c96724e37d1707f123a6e49b52f6dee302d6db2d9bd6d8cab316d61b8066c6644106c476c93693e95a868341ff068086ff967ee7c7167db26c56767c1cc65e7777465d53e8a63476b1e628ec36b606291bc5fd35d485df115c55d58f7485d06666d5c8a06e65c40fc4b5bb31a57
  | 7, 3 => 0xbb4418e2ba018b47b9f94223b9f4a67bb9a2527cb97543bdb94ccc53b94a8c52b87c51a7b7d8ef77b6bef8e7b642d45bb51099dab3fb2876b371c355b2854fa6b1fd89f4b1a19a32b00ae9a6af9a8edaaf94b0f9aea8c2a4ac80f262ac697835abe5e80eabe1eb54abc8c376a91c086ba8750437a8261669a7c2754fa79f17efa72643bba6aaa7a9a4a41a72a3407d8ca2aa32e5a258f0b7a1fb97eda0dc2839a0c8261d9d7c4c7b9cc7329b9c0e13db9b53526c9a91f85d991e1b819839b5f498393037980424f197ed192a97d73f9a979aaee69707c62896c4d50f95756ef6952d4d4c94b6ef5f9435dd1c942043d892e6c63c91cea01a910650fa901bf644
  | 7, 4 => 0xefe662c2edf6c3b1ed76a9d5ec7677dbeafd5c43eab85ae7e82d7fd7e587600ae53d6a9ee51130e1e30cfa0ae2272403e188350fe15b4994e117a08bdf1d8cc7de99ae29dd45bceddd1989f9dcc1b1aadc0183aadbd9ce0cdb75ec66d95a8b66d8f6df90d82f3b6dd6e48293d640fc17d4fda851d4eb6d6ad4d22553d48f48f4d3d61630d310e1b3d17bb78fce62da9bce5562d0cda249bfcb3bc658cab81a0bca9cbf4aca7f8c34ca2cfb59c9032195c819a5d8c75b11cac6e0ea5fc6cc8c14c5bb7a3cc59157cac4a31d34c4522614c3f4eb9bc113c4adbffa5c0dbfaef835bf972fc8bf6890afbe8ae8f7be892f6dbd2a24bdbc8e4b0dbc320ea2bc0a6c6f
  | 7, 5 => 0xff9279abfe78831bfe33e125fd8f075efcb6f0a9fbce96c6fbce2276fb95949ffb2b4d89fae1db0df95b2466f5e2a664f58b4f82f4e981c5f487fdd5f38e1a97f14413a5f0ad3833
  | 8, 0 => 0xfa27f0cbf37fab4af0660ed2efc707c4ec0b32d9e63e0d27de7714cddd0337f1dc0183aadbe94161d89c0bcfd6cbe2acb94a8c52b146d476abd398e1a673dfdb8d056f3f755dd77059870de04bba7375305b944b0ab1a8840837428402700567
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x1920110100094104808000000c202000280e2020019220901000c9018808000001c202000000610000280649010000000840400a0992404001040a2020002c64901000000000100000004206000180a2020000407101000000000000000180200000000e1000000000001800c1300808000000000200000c01010008220101000c430080434a019260544500c9302622a06298150540324c0800621804018032406302
  | 1 => 0x2a062901000c9314808002080c404003140a202002a020901000c50188080064980404001040e2020008201101000120388080009004404003140e2020018a62101001511008080001014404000180e20200024209010000004840c006a082404002540e2020018a0110100002018808000000c20600000000020002462901000c9038808000018820200048062020028a6490100000310400000000420000510c9202
  | 2 => 0xc11020000040881000003104080000180204000001110200000428810000014440000000a220400000c5102000000908100000028408000001420600000d110200000208810000042440c000000c20400000021020000020081000000484000000192204000000e102
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 41 (i % 32)
def CV : Nat → Nat → Nat
  | 5, 0 => 0x6081c30408142010608080
  | 6, 0 => 0x245d01f3c74e1b34384923260b962a48a13244480f1c3460b1424407
  | 6, 1 => 0x104862a5280f97509c9264a452121e5c52342386a24084c922624409
  | 6, 2 => 0x125d01f3ad19b262a14b05e5cc915c3129616610a05cb45ac12a46ab
  | 6, 3 => 0x1acd418164910f3094b1c1c496ac1238d0c4064fb75459b352430b88
  | 6, 4 => 0x4a5942e1880f921670d0e16e50ad522cc17161c90e66c49a270c0cb6
  | 6, 5 => 0x4838ba250f071a0e5c4922688828242da872e74c122674e3218ec6ba
  | 6, 6 => 0x608909d16a1b3f2434bae7c80d3d5064e8e
  | 7, 0 => 0x30847478b154c6246048e244860b162c4c5882e0c1510e11212760c0
  | 7, 1 => 0x83360c5990e3448b28592164a00b50494921c3a54b95163c9132060e
  | 7, 2 => 0x171e20e8aa1441242e30e852864a90a070e170e80e89064cf513848b
  | 7, 3 => 0x172e0098d44592503a5cc302e04125046ca9438748423a4c18238746
  | 7, 4 => 0xa6388a8162c5c5a714944a42c94b511061216268449b0664150a224f
  | 7, 5 => 0x943a50e802e00b1ca05c0123872816260a288385c0852e50e1c60712
  | 7, 6 => 0x8a3a5c51d125c11d4a0a884590cb1712292970092117120ae231088b
  | 7, 7 => 0x242c74c942cccb1232044a35204b24ba5a1303a24a171070ea644709
  | 7, 8 => 0x8b0474518a20518105445132d744822ea4413007528f0088e831600b
  | 7, 9 => 0x88249211d294405d5200e122c5c552b84d050a448e130890e802c48b
  | 7, 10 => 0xc459f2668ea3062a8524a512252e3c7
  | 8, 0 => 0x503942816a048e50a140b16a14281ca07281ca140b
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 10 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_91 roots_91 7 s ws hint
  | 1 => checkCutEntry dom_27 roots_27 6 s ws hint
  | 2 => checkCutEntry dom_87 roots_87 8 s ws hint
  | 3 => checkCutEntry dom_31 roots_31 7 s ws hint
  | 4 => checkCutEntry dom_94 roots_94 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 7 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_95 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_91 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_27 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_87 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_31 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_94 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_95 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_95 goalM u ys) : RunD dom_95 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_95 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 2 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 20 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 4 16 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 20 → Z 5 i = true := (range_split z5_0 z5_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 16 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_16 : ∀ i, 16 ≤ i → i < 32 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_32 : ∀ i, 32 ≤ i → i < 48 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_48 : ∀ i, 48 ≤ i → i < 64 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_64 : ∀ i, 64 ≤ i → i < 80 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_80 : ∀ i, 80 ≤ i → i < 96 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 80 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_96 : ∀ i, 96 ≤ i → i < 112 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_112 : ∀ i, 112 ≤ i → i < 128 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_128 : ∀ i, 128 ≤ i → i < 130 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 2 128 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 130 → Z 6 i = true := (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48)) (range_split (range_split z6_64 z6_80) (range_split z6_96 (range_split z6_112 z6_128))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 32 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_32 : ∀ i, 32 ≤ i → i < 48 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_48 : ∀ i, 48 ≤ i → i < 64 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_64 : ∀ i, 64 ≤ i → i < 80 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_80 : ∀ i, 80 ≤ i → i < 96 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 80 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_96 : ∀ i, 96 ≤ i → i < 112 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_112 : ∀ i, 112 ≤ i → i < 128 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_128 : ∀ i, 128 ≤ i → i < 144 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_144 : ∀ i, 144 ≤ i → i < 160 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_160 : ∀ i, 160 ≤ i → i < 171 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 11 160 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 171 → Z 7 i = true := (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 (range_split z7_48 z7_64))) (range_split (range_split z7_80 (range_split z7_96 z7_112)) (range_split z7_128 (range_split z7_144 z7_160))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_0 : ∀ i, 0 ≤ i → i < 16 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_16 : ∀ i, 16 ≤ i → i < 21 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 5 16 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 21 → Z 8 i = true := (range_split z8_0 z8_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9 : ∀ i, 0 ≤ i → i < 1 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 9) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
  · exact fun i hi => z6 i (Nat.zero_le i) hi
  · exact fun i hi => z7 i (Nat.zero_le i) hi
  · exact fun i hi => z8 i (Nat.zero_le i) hi
  · exact fun i hi => z9 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_95 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 9) (h : RunD dom_95 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_95 roots_95 goal_95 10 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_95 goal_95 := by
    have h0 : isConstB dom_95 goal_95 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_95

theorem low_95 : Lower dom_95 roots_95 goal_95 10 := S_95.noCircuit

theorem low_111 : Lower dom_111 roots_111 goal_111 9 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xff000000ff000000ff000000ff00, 6, 14)] (by decide +kernel) (by decide +kernel) low_103

theorem low_119 : Lower dom_119 roots_119 goal_119 9 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xff000000ff000000ff000000ff0000, 3, 19)] (by decide +kernel) (by decide +kernel) low_103

theorem low_123 : Lower dom_123 roots_123 goal_123 9 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf0f0f0f0f0f0f0f0000000000000000, 17, 81)] (by decide +kernel) (by decide +kernel) low_59

theorem low_125 : Lower dom_125 roots_125 goal_125 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x30303030303030303030303030303030, 1, 5)] (by decide +kernel) (by decide +kernel) low_121

theorem low_126 : Lower dom_126 roots_126 goal_126 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x55550000555500005555000055550000, 10, 26)] (by decide +kernel) (by decide +kernel) low_110

namespace S_127
def pairsG : List (Nat × Nat) := [(5, 1), (7, 3), (19, 3), (35, 3), (5, 4), (7, 6), (14, 6), (70, 6), (13, 9), (25, 9), (14, 10), (26, 10), (42, 10), (15, 11), (27, 11), (43, 11), (13, 12), (14, 12), (19, 17), (21, 17), (25, 17), (81, 17), (19, 18), (26, 18), (21, 20), (23, 22), (30, 22), (86, 22), (25, 24), (26, 24), (29, 28), (30, 28), (35, 33), (37, 33), (97, 33), (35, 34), (42, 34), (37, 36), (39, 38), (46, 38), (102, 38), (42, 40), (43, 41), (45, 41), (57, 41), (105, 41), (45, 44), (46, 44), (51, 49), (53, 49), (57, 49), (113, 49), (51, 50), (58, 50), (53, 52), (55, 54), (62, 54), (118, 54), (57, 56), (58, 56), (61, 60), (62, 60), (69, 65), (81, 65), (97, 65), (70, 66), (71, 67), (83, 67), (99, 67), (69, 68), (70, 68), (77, 73), (89, 73), (105, 73), (78, 74), (90, 74), (106, 74), (79, 75), (91, 75), (107, 75), (77, 76), (78, 76), (81, 80), (83, 82), (86, 82), (90, 82), (85, 84), (86, 84), (89, 88), (90, 88), (93, 92), (94, 92), (97, 96), (99, 98), (102, 98), (106, 98), (101, 100), (102, 100), (105, 104), (106, 104), (109, 108), (110, 108), (113, 112), (115, 114), (118, 114), (122, 114), (117, 116), (118, 116), (121, 120), (122, 120), (125, 124), (126, 124)]
def r1sG : List Nat := [5, 7, 19, 35, 5, 7, 14, 70, 13, 25, 14, 26, 42, 15, 27, 43, 13, 14, 19, 21, 25, 81, 19, 26, 21, 23, 30, 86, 25, 26, 29, 30, 35, 37, 97, 35, 42, 37, 39, 46, 102, 42, 43, 45, 57, 105, 45, 46, 51, 53, 57, 113, 51, 58, 53, 55, 62, 118, 57, 58, 61, 62, 69, 81, 97, 70, 71, 83, 99, 69, 70, 77, 89, 105, 78, 90, 106, 79, 91, 107, 77, 78, 81, 83, 86, 90, 85, 86, 89, 90, 93, 94, 97, 99, 102, 106, 101, 102, 105, 106, 109, 110, 113, 115, 118, 122, 117, 118, 121, 122, 125, 126]
def r2sG : List Nat := [1, 3, 3, 3, 4, 6, 6, 6, 9, 9, 10, 10, 10, 11, 11, 11, 12, 12, 17, 17, 17, 17, 18, 18, 20, 22, 22, 22, 24, 24, 28, 28, 33, 33, 33, 34, 34, 36, 38, 38, 38, 40, 41, 41, 41, 41, 44, 44, 49, 49, 49, 49, 50, 50, 52, 54, 54, 54, 56, 56, 60, 60, 65, 65, 65, 66, 67, 67, 67, 68, 68, 73, 73, 73, 74, 74, 74, 75, 75, 75, 76, 76, 80, 82, 82, 82, 84, 84, 88, 88, 92, 92, 96, 98, 98, 98, 100, 100, 104, 104, 108, 108, 112, 114, 114, 114, 116, 116, 120, 120, 124, 124]
def mpG : Nat := 0xffffffffffffffffffffffffffff
def pool6G : List Nat := [137977921601793]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 5 => 1
  | 6 => 95
  | 7 => 957
  | 8 => 1303
  | 9 => 349
  | 10 => 25
  | 11 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x4b654acd
  | 6, 0 => 0xa7c1d0d69ce84a789b21929e9102b4998ec6662c8bd229cc8ae822458ab3b0c98782210d86dc791486ab5d2a7a5174a77715478a762141a175b6ec4a73e4372a6f53bf716e2d37f86b861083687219a365ce913b64c2c4e25e76912259681f4955bf1ffa5507fc7a5456683b52e1f22751ae2a734f77f4f24f6bc7494c5715dd447b463b4280f9003d20bd563c3a731c3a4399b0381359d037b59ab63628dc86356cf0ec322c98f0295d88a3280554f3280135cf27d0ca7325847bd121a54c701dd9f1d21dc8ff0018b35fab170c6fa2150246851484fc791397ed89120b2f5910deaa3910871494104ede0b0f1e48f60e25df7706ca4450054e15ad053d8620
  | 6, 1 => 0xff1b4c8cfda8503efc458769fa7d2e8df6d39db3f4efe96bf4ea5b55f439b194e5a6a842dfb5b57bded92612dda273c0dd78afefd8e8334bd686a83cd39762e2c6ce858dc5b84c3dc5047764c2ba5bb4c11cc415c001035dbbfdd41abbf84604bbafdbf3ba8cbfbab930f101b48b0a5eb1cce2e3b118e9b7b033583a
  | 7, 0 => 0xd8bf7a60d7cae4d0d07c5050d055a430ce6c87a0cd7ec6f0c94271f0c157c6d0c0aec890bd0f58f0b8ef9dd0b7acf2a0b78a7900b46183b0b1fea110b1497f00b0a90b80af6a9b10ae4dc2c0adfa6f60adf1f010ab74e500a30b02b0a2d852a09af45810906630c08f7dac408ef69b2089f07fb085206a00844d45607cb368e07bca0be0799e08d077c2e1507727b8b070d34ae0697f3e60654809d0646fe43061cefd0056a87a40562b8ee055041af0524f7980524bfa104e22f6804d88a1104b3c9b6049995c70471c7d70464e5f00464532804292781041c0026041224c602e1c351029c617a0275131a026de69901bd7cdf014c0f5b014a451900108de8
  | 7, 1 => 0x1ff9a2db1f93ab7d1f1f99141e7d722d1d820ca31d6ba3e11d2c08191c3d297c1c1860611c01a3d31b67b0e01ad4e6701abb27d61a9164051a670aeb1a4ef79b1a33a4eb19a67cc41945e9e71941ce5d1937ac5418c6294d18a6e6bb18a3f34a185bbfbe185216e4172c31201710834516ef105616a1bd5b1676c0c31654558816083f83160792da15de49d915b8a55f150b0a1714c755a2146bb44c13bd7d73129791621276a385124c01e91239325f12369cc611e21a2011ac7a47115564f0104d212e10493ed710056da010017c710fc890750f8d848d0f3a56da0f1340b40efc1ad80ee64f7e0ec40b8d0e43f38a0e31eae00e0d91bd0db85d320d8e74e2
  | 7, 2 => 0x316fbcee314ffcd031255072310475a730f2533d308cb66d2feb59622fe203842f8ea8772f83e2432f7ddd292f26fcb62ed520122ec1c28f2e93880f2e8664b52e5516082df7d7e62de0259c2d76130e2d4e40432d384be72ccd41e82c5957022c3557992c00ad942bad40952b9c1eff2b4d2cc72b1111272aa8fada2a60f83c2a4260a52a3d525d2a36ac4829a6b07c2991665e290f8a7728b73bac2888ef3728654d5328484cfb279ca6cc2785ccd526ac8f80265dfec72635de1825c320ea25332b6424ecb1e9244f8ed324479bf6241b54bb23f39bea229e2977225dbf48225298a72221aa7721a47d192149c7b420f30829209e22a6203007052006e583
  | 7, 3 => 0x3ef868623e28ba283dc99b0f3dc0a8b83d053dbf3c76fa543c2767783bf207ad3b71bd133b6b0bc53aef60273adb42633ac914fe3ab0eb753aaee5b53a946df03a3f19e939a9404a3988a4743973bfa2393501ae393392fa39191d6538b879c338896179386d7735386287b4385d865237a9b17937928db2375b37f8375a389d37558d2d374930c336adae223656df8c3643ff4d35ce9a0235acf65d35a9446435a1955035610a3f3521c24734f12bd134c55a1634c0bbd7347f1a4d344ad0ef33f9795033d0cb2e33af20c63396fc16332526203302d9c932fb4bed32e1b8ba32a63d7232a447c23288279b3286f0c43247b7ba323cb723321aaef731ca4fe7
  | 7, 4 => 0x508e0de84f8d05a14f8264b94f51c0d84e89bcd64e1a71804df8c08d4de843c74d58848a4d4b6a604d1f17d64cc9f09b4c8906b54bec82354ba1a81c4ba020df4b8788ac4b493c244b3f7d3d4b2db91b4aa0535e4a39765e4a33f9854a3091344a0e7cbd49ff2ba249b281fe496b0a0f493fe8754934b19c48c41fb648bf837148bd317e487475cb479b3cff4795a3ee477ff63c476697a045cb95c545b9d259457f0ac545786549453180d04527f56a44852eff4451536143f6c06843d2d12e439b496e42e1b67442de740742bf89dd426eb21a42388df541ad4203415dfb494148c609410f2db540de718040c821be4055b7874049de794006468d3f3af965
  | 7, 5 => 0x63b3473863887f2f636ac45762ef3990618acfc2615c16ff6125812360e4c6a360921b01600fb4da5ffea4275fd26dda5f8f6a405f602f235f5753545e32fbb25e0258825d7244a05d31abe95cd4f2d65cbafcff5cad52225c8034e15c2ca8025b9e187f5ad7422f5a7c41e05a17447359bf83a059bdf6d859b868c259a1546b5980f652591dcbba590e47e058f2fe0158bd28595898ff885801086957e1283b57b8844a57828c00574d660c569bcb3b560770a655f7dce755845944557ddcfb551c23da55072c7b54f50f6f54ea7e0554e32a34545f781253e3412352f9ff5e51eb54bb518538375158f0fc51017bb550fbc22750f3f37150b4001250a51c23
  | 7, 6 => 0x75c6f0ed75a0f103755cc90275438f9d74c118d973d3a47373ca6636735567617302a0e9729818bf72166dba72108e7471cf7c91715ba8517147bb557128ebda711484e2710c0b3270fd178e707ee322702429b36fd6f4c36fc650d66fb1d0da6f786f0b6f66ef856f0ae9546ed2a7036ea98d186e9b978a6e7e8c146dbd6dbe6ce1f5946cd11cef6c8aa40e6c44fa526c3f6c3c6bc43f606b91c8116b25aa4a6b0be3126a30ff3469bc3ef4698f94c36973e1426945a2976933956468e44eaa68c7354f687de41867dc0ae8677c12e96767ae90675f9d3167407b3766e67b8c662db15365f3387c65df87c565c12080659fdb2764932740648737e763d18201
  | 7, 7 => 0x89ad98f9891d3986891bb79088f07f2888d25f6d88c063c787e8f6a987db44c6879162b1863d279e85d69bc9858e9bd6858781c38524ba3384efd47584b0ad8d847d97e68383e44e837b5e618371446d8361096f825df83d822a723b8222ae93818ec212810bcf8d81058f8e808b460780447138803d39e87fdf420d7eeef4587ed57ec27ed2a0cb7eb8d29d7e4b42da7e1e29b97df8d90f7df8aa317d9de8fb7d816d187d611ae37d0616517cb4c15e7ca9a0b17c62ce8b7c16983d7c0e99917abf4f997ab9786879cee0fb79955b567922befe7887c787784823fa783d08be7802e8ae77de20d7775c4dc67755f76076d066cb7657174775f1c7d175e10a3c
  | 7, 8 => 0x9c544df69c45c4729c2d85a19ba478249b5983369b5962e79b4b52089b41be0f99f29c6499e93bb399d8ccf999d6dbf499668e16985d9d1897f00d5597545d2c9737b10796bef39e96b1ada3964574e89607078295a8ba4e94a9b20d947dcfd8945f0bea9405b04e93a6ce009392d30793915d329360800a93251a34930959c492f7d22392ef76fe9297304a926ae90f9245e4949207d2fa91e5135291a5c89a914efa08914dd52c913c2fc190f57d8c907fdc89900870928e6651d88e33fe358da6c1828d7f29328d4653138ce8868b8ccf433c8cc3db028caa03e38c5503f38c0479268bf0c9ee8bde819b8ba9c2788b0113358ac3e7958ac0e6788a8177d8
  | 7, 9 => 0xadc20edcadbcbc31ad6778eaacbf9365acab0d94ac5fd073ac06a27cabab8a75ab7013b0ab4ff609ab142d74ab0378e1aa9eb724aa5ad4cbaa4bcd3eaa31946baa24a704aa17c522a9e73730a92db086a9214d89a915ec20a89ec499a88f3012a88e0afca83a6e39a8096a14a7d00aa5a77152eaa72bed4ca728cd4da6c8dad4a6481f68a62d637da61505fba5f21135a5ac6f3fa50cc239a4e76e44a412b00ca40e63f2a407cd2ba4023f15a3357617a2c7d838a29e39f8a29b611da277b36aa276c3eca1af06c5a1849707a165e51ea153c82aa0d26e8b9fc30f4e9fbd3fd99f5646b69f3892489f2752769ef6249b9dd4b6a09d45bd779d2e19179c7f4ef8
  | 7, 10 => 0xc001035dbffa6a00bfa96384bf9fd707bf8eaf8ebf6b7f4bbf656f2ebe8eaf2dbe74452dbde28a2dbc00771bbbe717f4bb86755abb7bfa2bbb7a9942bb72f514bb6d6f2fbb16338cbadca0cbba850074ba7799c0ba2dca6cb9c6677bb9c1f586b925adbcb8d8adcab8d275bdb8b9b1c4b89c0975b897ecfeb87cb917b793c5b3b779811bb6f73ff0b6018a60b5549eaab5445e36b4feb6e4b4fe2d62b4da227fb4cac0aeb45c91bbb3788fc4b2721ac4b24a12c8b24856f3b23d95e0b1a1e4d8b17d2815b16fc5d8b13115aab1282ed0b0c5e562b03f98d7b029bdc0b0219403affb32b6afad8f9daf476e04af0c44f0aece62a4ae7b8085adf74d5fadf0ce59
  | 7, 11 => 0xd18eed78d10482dcd0ff4933d074bdffd0483235cfea8510cf56cb7bcf01359bce877a95cdfceb18cdb093dacd7f961fcd44f58cccfe9d3accf1d592ccf08266ccb4c40ccc7336a1cc665480cc3a066ecc186528cb24acd9cae70ff8ca373f16ca193ddcca0ab7ddc9ed781dc9353077c9115305c900da16c85d429bc83ceebec831ca86c7fec7ccc7cb436bc7c4090ec79c2445c6e893dcc6245362c61085aac5b7935cc570c8d2c55054f0c50a1e66c5000cf0c436d9a3c41d8c6ac3c53e8dc3af937dc3946cd0c3563f75c3449e8fc2dfd697c2759a6fc23af15fc1d5c5a6c17c7dd2c175cd0cc14b9710c1488b65c1373f93c0ed2149c0e99fbec0026a70
  | 7, 12 => 0xe1777d1fe0d2720de0ccc474e07a761ee06c68e7e064daa5df70831adf167743de83d2f6de083099dd4950eddd1135c2dcf8d2dadcbfbcaadc5a2ec7dc240c81dc0ba644dc07605cdb1753b8db140a3cdac50555daa4a395da91ebc4da231b54d9fde596d9ceaa54d9bf3022d9b3df06d970eb3ad938e226d92051c7d8fdccb3d8b66173d88a1a38d7722e18d71f78a5d719198fd7049e55d6cd2523d6bab261d6a48fe4d668ee2cd6689d4bd5f77ecad5cc9089d5cba209d556c428d5361264d535edd4d4016f11d3be430dd3af59fbd389b1b5d370a338d3487cfbd2e5e758d2caebe1d2a586edd240d3f0d2367457d20f6934d1ed91a5d1d86ef7d1ce8a0e
  | 7, 13 => 0xf0dabf57f03e04bdeff0a265efdd464befdb6172efc830ffef3be2ebeef45659edbcd5ffed3fe3d4ece29372ecd14d31ecc2bdc2ec782555ec362e9fec05231cebb0af37eb5256dceb2185aaeaf48965eaca872aeac49dd6ea7cc7e2ea574d61ea3aed85ea1809e1e9f3cd40e9efe490e9dbc4e5e9a05764e924b435e899ea5ee8945faee7dad2e7e7c1e733e7bcf14ee7b78f71e739eb17e7325cd5e713b342e6ca1df6e63f0ce7e610b52fe5a28699e58640c5e5655593e4966caee484d4ace4631df3e437211be4270735e38d3946e389ab7de36d6b55e3608e3ae2ec916ce2ccfd75e2851b84e236d370e21ea13be2182595e1fe8214e1a9daa3e1a71164
  | 7, 14 => 0xffefa00bffdf6d68feb3b9a5fddb78c3fdb588ebfd88b470fd665e88fd58eadefcfc5866fcf489b0fcbd3ab5fc6c90c5fc6702affc62c85ffbc782aefad85f8efa9d53f6fa61e93cfa61d661fa5fc500f9937308f96c3eb3f950973ff94df6b4f8aa8552f87a97a7f85dd8b2f80d443ff80be52af7cbb805f7a681b0f794c184f732f74ff6be2495f694b364f68e121bf680959ff610aef7f5ccc0c6f5ac2ad7f59753d2f55400eff5223009f4a231b3f49f290ff4487bc0f415a788f412be62f3b015a2f3aee2c8f353c7eef2c4abdbf2bcdd25f25b2beef1f78694f1922006f1910b3ef17c5f81f123f254f10ad670f0f353dd
  | 8, 0 => 0xd5784560d0342340cbb5c920c72f7740c5ee0b10c1f48ff0b8ecc200b5e804c0b43be7a0b25606c0b0fdbe20a9e41060a6c708b0a6a85ae0a5670110a35e04f0a2567f90993a06b099062db097a0f92096ea756093a243909295a3208a429e80800c97f07ef15db07e0926907da0a6007b096540773eec606f871cf06c521900642040b060a6a3f05d7113d05adbcb6053350d3049226620438f99c03f6a3ba03e71a2803e28af403dd2bb00347b7010304e10f03006cbe02bd309902a8d56e023009f60211b5b201e6f68c0187087c018213ca0177f7380174007e016c9a210154839b010a1db400fc454700fb7c62008e73b1008cde57008b95ba006676f3
  | 8, 1 => 0x197a611d19613641190f0849190d521b18ff114418c6294d1877e88d186be77417d5f78f17c4581e178a1b3b1761f7911761af3d172ec0c1172d7aa4172c750b16e756db16b15c2b16880dc5167d2013161664b415e8205c15d49d3915bea53d1560919c15604bcf155fc2ef153cb91e152fd8e814b0c71214a86bed1498b92c14977fb2144aeeb6143fd8ea13f818db13db871513d1be3e13d0c46413a9910b13827fdc133becf31334b566131b59e91313e1d112d22cca12d2285312a7087f128be494125c4e5011c50d7011af7fd211811c6e113351f81113b36d1106b6cc10b0efe110442ec50fc0dd220f584f640f1687e70e6256b80dfd01ca0dcb36fc
  | 8, 2 => 0x2754bc1a2746448f2708fecc26f88abd2693856126865a62267f1c55263a0d062605387b25f25c9025a4d5a8258bd4d2250e7d6b25097dcf24feb3fd24cd4fdd24b3a6572496b877249329822451832623ba557223b4422f23a5c82c239507bb231eda0d230abeff225eb2ef2247e09c21d8bafc21cbb10520fe44ca203b7c9c20311fa51fc0b4401f8f8d0d1f8eb4541f7a521c1f49472f1ee80eb81eb7c4051e2250531de930731d5dd9a51d1278251d009b621cede4651cd649bd1cc06ea51c8d3f871c87b1711bfae7261bf012ed1bcbf8491ba297a01b67f9ef1b5428471b1cc1b31b18caf91b0628461aee34ca1a904df31a572e131a435e8b1a048429
  | 8, 3 => 0x36a52afb363b45a935c53512351adbb134c8f9ad34c76065349f658334764c193452b47f3406afa6337b1f113375fca532ea0a9932a63d72327bbaf432756709321329fa31cb0a6e31bcd553314dd4c3308cb66d3078c95a2fbe3e742f3ba28f2f34fc5c2f2da1442f0117d22e93880f2e7ed7252e3c2a6a2df7d7e62ddb2bc12d999d292d8051902d650c332d17516d2d0441d72cee7b3b2cde318d2cb8ac4c2cab13c02ca41a322c5df2d32bcc362d2b82e71a2b4d2cc72b3a25122ae32cbc2aa91abd2aa7af532a9824382a5cfb09294d209f29385fa5291dd73228cab89828ad3f162890692f2871cba0286f23d627c9a66227c17d2c276ce9a72765642e
  | 8, 4 => 0x428ac6ad424833334211d022420d74754209dd8941fa490c41e2f67d41df0bb341a6f39b418fc28440fcf71240cdead140c821be4096a4ca407989344059f1114050b5c7404376153ff6d58c3fdcb6b23fdb8a163fa551503f746f3e3eea2bed3ed234873e610bb83e2b9fae3e062aa93da00ce33d8e98483cdcbdd63c993ef13c9595ba3c8e44713c67770a3c390f233bf207ad3b9ca4763b9bd5ef3b7f5c6a3b6ce7b33b5fb5253b51bc123b39dee93b15744d3b1154f33ae2a44e3a8c5c7c3a7f129e39493d24394237d03938c45d392f0d98390d5ddc38c068f7385612843812d84c3809d38f38095fd83803c22637ef9bfd37bba0f436e651af36d8f68d
  | 8, 5 => 0x4f8fe7454f794c924f2625294edb1dae4ec585c64e8cd4214e70066a4e67bd7d4e1cfbd54dffff484d74e6164cd590e14c8064334c3d09364c21da5e4c1b734c4bc3accc4bb6c31a4ba1a81c4b38ba6d4b27bec24afbee4d4aa63f9b4a4791e749b045bb49aed34b498dc1364954105e494aa10248e033e148d75fb94892f2084801128d47d3beb747c8557947ac38fa479d1394477ff63c4767bfc3474cbbd74703fc1f46defc3546b1f9d6464c7f7945fbf6824564a7d244f1f74244bd14a444b38c5c44968492448018be446036eb443c61c24425b8e54422a576442012b643db183c43d8bd6b43c65fd243bab97743280972431fc20042ae8abc428dbf0f
  | 8, 6 => 0x5a3152b35a2d5bf95a25d20559c793d059b950c859977ff8598e73f0598ddfb0598aff99598054915973518c58d6503158cf642858ab15bd5873a750582d08495821e31b5813a24458100dd757fe25a457fa520a57b9ade25768511f57537149571d880c570d3d6c57031ab256b02c9a5650cbc35641bcf1563e87505628df8455d58a4a55ba640055b6daba559c9ec5550600f254f034c7549477ef54816c375475229c5474dccf545d2c5c5446ad79538879a15300a3ec52d2077052c5a42d529a2f69528ae36c520def9951bc8bd951bb997f51a625c8518e0237517947b550ec2bb2509b9c465095ad6e5091d746506757285047e2f84fe010244f9e8beb
  | 8, 7 => 0x66fb236f65affb2965aee228658c5804656aa9cc65590aea6546fc196511e6e664a4d6f064a0b8c864975975642310d9641d9b2f63716d64635a9c0b62fed16062d314b462cee67262ba827a62b90a6862b392bb629db3d4629257fd6247ba626235c30e62336b0d61c150cf61add5da61622128615a4c7c613baa3360a158bb608702c26068aaac5f7b6caa5f71afc75f3d92945ea8ddd85e5a77eb5e4e3e255e24253d5e0501665ddd01705dd01ec85d7484415d62aeae5d3527515d1256f15d0553ec5c18c6095c14c4b05bf3cfaa5bed004a5be153d75b8adf5a5b83da065b4bbe165b16db785ae64b995a99bdc55a8e90f65a7927765a5a86da5a333c74
  | 8, 8 => 0x72ae20567268bb96724fe03871f6f9ac71c80aa5719075c7717879ad7152d51f7146a69a7135667e70f4164470c6960e70abe6b3708c04e07069e7a8705d5e416ff5963e6fe6876c6fd984676fadb4636f0101fa6ef54db96ee69c346ecef0f56e8635776e81267f6dd6cf626dd2c1906d2d441c6d2b012f6d2041176d0e17426d06488c6ce18a546c94e2906c6a33ad6c2fe48a6c22a3816c07580b6bcd3d4c6bb367336b6bd46e6b6a69046b5e78c16b438a326abb4c9b6ab5e9a06a8552ef6a4d549d6a09447f69921a9569610c7d68e9f49d68e44eaa68e03233688ed2ff680bba6067dc0ae867cc18b66795e353678289ba67743b4b67509cc5673a845a
  | 8, 9 => 0x80849a5e806cae947f4e559a7f2b005d7ecfbfca7e762fa47e05144c7dda6e267db57df47d92f8b67d742d667d6d98b07d46e26f7d38b1c17d1d171d7c91547d7bf9df4d7b9a07d27b6735ad7b5d074c7b212ad67b06eba37b035d687adea5667ac1b8397a92bdda7a7fb75d7a770b2f7a637a417a24d77c7a1d7ea379fb501879fb3ec57978f9c77959983a79421f9478eb645b788dc554786a963a784da85377f2f7a5774d46e17727bc427714236176d9f1cc76c8535e765b26a275e19f8575780b0674d8a8fa74cc85a274b2b52c74ab54a374435ed373f361e773dcd98673d5e24c73cdc437739925087395b9e2735e515173285c3572f8cadb72ae6623
  | 8, 10 => 0x8b4ae7258b2285248b0445048aece8ca8ace26178abf57fb8a7a1fd48a79fb1f8a0680d389fbecbd89f22bf4899449b1894a3434893ba21988fea6a888d1c31788d174d988c6299d882a797487b1826e879c37218753891c8742a96d8733c6d1872724828714693286ecd5198694873c86917f00867edc2c8613e73e85e21c70859a0f14857fce5584d6e3b284bc65528482a252845ab41b840c1d2d8406884283dbebf483cdaa1483b8e86d83a1c471839ba84f8364b45c8323c83582d1b31f82ce9d6a82adef108278ac338234b7dd81e443ad81989344818f3a69818b8147815e36f8815cce5f81535cc7810829f980fac81b80ee9b8480e9889680e66dce
  | 8, 11 => 0x9ae02cae9ad630c09a604f169a5ec6109a29e3229a1919b899ae27fc9961baac99518fc3993a63059903c54d98d17bc69894e59198270b8097eb38e297a9dec7978b798297719a4e9762411b96e1b795969233939687521c966d3f82964c07e7956a9cce94d71d8a949dd2bd949d26b394749b47945ed1339437d38993ba1be39378e98c936d7148936305f5934b97889323cc4f92003aad91ef569991c3c19f9144d84190cc33c7907fa1d290702cdc8ff1716e8f884d1f8f3ea6ea8ef4a1248ef411dd8e9fe9448e210b4c8db689788d980e798d65a8e08d57eb2e8d4416ea8d382e1e8cd8df008caf9ea08c9813f08c9478a18c53eb798c4fa5918c3592f7
  | 8, 12 => 0xa5d449aaa5b70c88a59c4624a4e76e44a4cdcac3a4765a13a46b3baba428356ca41ec59aa41e5290a403803da3d0dc9fa3b549c8a39c0d23a2c7f962a2c621d7a23bc7c4a22832f4a1f81b53a1ce44a1a17446a4a1531ba5a13c1daaa11e81bca038e79a9fb7e55f9fb0670f9f8284749f48d6cb9f361d509f2498d09f1385239ef5815a9ef310b49edb6ec09eca71419eb5ce159e5c98639e448eec9e24b0d29e06cafb9dbec6589dbbe5829d73ec449d30bf249d1992669cf723bf9cd4b9bf9cce6ed09cc06a8a9c93b0129c26e7f19bfa77329bd5d3a59bd137ae9bc409369bb49ad39baaf1f59ba49fba9b85aa229b328cf29b23cbb59afac34c9af762f1
  | 8, 13 => 0xb16f5654b1647138b0d70760b09015fdb0180569afcd9266afb0ccd5afa095e0af5d6f9aaf476e04af0f6749af0a273eaf05774eaefb186caef21958aef140d6aed0bb40aeab5436aea44ee2ae18285dae0dba9aade08a20add6d2adadc6fd91ad7e0b60ad630cd0acedb329ace75290acb7fd5cacb0bdf7acab0d94ac6999f3ac41d51cab5fa56bab493bbaab373481ab0ca72daac5478daa9e0664aa62c1cdaa3f5031a9fc5a29a970681da961594ba93cd87aa90550d9a8bcccf3a8a3f1e2a8558974a829962da80fd121a7eed307a7e4c314a7ddd206a7b20cd5a76736f3a70669caa6c8dad4a6aed980a6a815fba658f42ca6226de6a60090e5a5ffed06
  | 8, 14 => 0xbb90ee8bbb52d5edbb2d2161ba9eb546ba9b00b4ba800f42ba75ca5fba696912ba64d580ba602b78ba1b7ca3b9f78ab6b94fde4eb8f8e114b8b29a66b89a4bd5b891ab0db88dbe9db889c7e3b8656937b849c503b79d071eb773a68cb7623953b6ee483fb6e3d421b6dab736b6ce2918b69d1d95b67e4f05b6700e2eb6472423b63c4d42b5f32417b5ee82ccb5b2ccd9b5aafe23b59dfa77b57b9608b56815b5b52a749db4f591ffb4b440dcb44b8d90b40f1e9bb3f90aafb3c8fd71b3bfdeb7b3bb7e99b3a58536b39dce77b3748505b32a0886b308f1bfb2f65a3eb2d3ef95b2d18e86b2d148b9b2bd584fb2aa4ae2b20b2b9ab205c214b1e45c48b189fe90
  | 8, 15 => 0xc8ec387fc8b755e1c839d053c832019dc7d8df4ec7ce222fc7a8ce5ac7a32ddfc79452dfc78c8429c6573a6dc64e42c4c55af30fc5118711c4a1952ec4473fe7c4198dc8c3eb74b2c3ce143cc3c9d814c3949451c36f451bc353e604c335bfa2c316f038c304f230c2dfd697c2bee8bac25b4cf5c25843c1c1ee8d4fc1e5e734c1e1ccdcc140b9adc13257b0c12b525cc0e5c2e1c0d4ca20c09aa2b4c063a17ec021a273bfc1e3a4bfb3001abfb28bf9bf799da7bf26f465bf26ec2dbed3be05beb0f102bea24833be2b6c7dbdefe67abde641f0bdae6c20bd6b8154bd500a3abd2f0dafbd08a054bca3db66bca06846bc6e8374bbf80ed8bbf76b97bbe2b443
  | 8, 16 => 0xd59c3612d55e23c9d55645d5d520b993d4b162cfd47590c9d4351fc0d427c653d403e467d37df5d2d353631ad34bd6d2d2b4b716d2ace860d2a62d92d248e71ed205cebad2009e85d18f8884d179ec81d0e38e69d0ca9118d076e9f4d03455aad02173b6d01e953ed0115d1dcfd87c68cfd70db4cf9db4bfcf8fa3cecf319040ceab3c29ce41d324cdeeaea3cde3e09fcdd9d967cdb05923cd7f0678cd70aa5ccd4a4fb1cd436ac5cd345bf3cd1bc4f4ccb073a2cbf90eb7cbcf7944cb9827abcb7b1377cb5a3593cb304421cb214f4fcb04db74caf14e7aca7bd1dbca6eced6ca3065f7ca29a936ca116735c9a73648c9a1d6a1c9707808c9136fe6c9107dbd
  | 8, 17 => 0xe3eadce8e384c064e381f7cfe36d6b55e333569ae31ac0c0e2f37b9ee2a598b8e28ffcefe27cdba0e224b839e1d04117e1a9b830e1a888a2e1a1e97ae19b9e2ee14cbadce13774bee1068b0ae1022189e0c98fece0c8b47fe0c10e8fe027e7a7e019f9addff6d928dfa2c86edf6ca4ebdf364082df35609cde3929d0de2370f6ddec0a62ddd570f5dd89366ddd524530dcc24fdbdc8b9ed2dc798e1cdc0e04eadbea6040dbb20a2bdb1ff602dac52455dab02045da73fdf8da617675da51f477d9575674d8d5463ed8ce20b5d8ad9288d86fb895d854c02ad7240ad2d6be6fc7d6a424bdd69db726d691e361d6824714d650db8ed6314c81d628281ed5f64895
  | 8, 18 => 0xef289fb1ef20583feeecfd04eed172d4eeb4512beeaea81fee23f849ee096dc1eddd88beedd9ea3bedc68421edbe85c6eda6f97ced784389ed6f41ebed67782fed510d0eed430986ed16ee8bece18426ecd3434fecba7650ec24f906ebda22b0eba3ae8feb114171eade4b21eab332efeaac1b3cea86bbddea7f681dea6f3065ea6ca943ea5dab3be9d02a67e9b62798e9ab0e4ce97bd82fe97752cde946f591e937bf2ae92d4776e8d9f03ae892f6a6e8680d49e85b1d81e8269716e7dd494fe7dad2e7e7719331e749c144e730d29be6da90bfe6b46655e69094b7e5f53b92e553224fe53cf226e4f0f326e4e8abb4e4cb9d88e491372ce454e17ee45310ef
  | 8, 19 => 0xfbbb8154fb9f64b2fb93dd83fb8fb1a6fb87c272fb75fe50fb60f3b4fb443382fb19fa20fab67293faa9750dfa8353dbfa61d661fa56c1f2fa45b17efa1a7c98f9bc58edf9882daaf97cf6d1f96d1a8bf9619439f95ac3e0f91f8960f9023e04f8db0afdf8bcbb00f89f69a8f87487bef84ee267f7e359a1f7aedcd5f7a3e2cef796ceeff78e877df727416af6f30c18f6f1517bf6b320bff6adf36df67a0dc8f5d5be86f5cd8d70f5b2cf65f5ad5f46f5aced07f5397d59f5128177f4f7b34ef4999896f46dfe1af43f059df42f8c1cf3d60d5bf329fba9f27130bff237d811f20aeb3ef1910b3ef18628ddf08b9bf2f06f4ed5f02bd93ef027118fef2d3b82
  | 8, 20 => 0xff9df205ff6e6a5eff6887a0ff5a46c9ff1abd2aff1a0fd2fef92981fe4105c2fe1c2f21fdf6ddf6fdf4cdcffd9e5207fd253277fce4aeb5fce3434afcd11233fc726d57fc673c47fc3fe631fc3d2b12fbe86614fbbd4aebfbbbc721
  | 9, 0 => 0x273b1ed92629e4ba25f5452f25050bbd245f8e49238643e12370a16a2337f35b224ab55921a537e520d44a15209f67771f17362a1e1b06c51de624271d8ec8941d29cf891d15af381cf51ab41c4f9d401c429a3b1b7a5e6c1afe2ed51a0a50b215a1501f155a2c1b13b9b29913172ba7127e084311f56dd811aa665d10cf47f70fc3b1df0ef1230d0e4252850dcb36fc0d7d6c860d25b9880c5d09e50ba6a8680b5fc9d00a7b81a90a6e173a0a39349c09e36e6309d344ce08f35af20833f0810765cd41074f616d072f7f9a069910f8068a0226067efe5e0642e700053879fc04dcbd2404d9263804763c4a03d0bed602c61e3b02aad2c500ddf2a30085bda4
  | 9, 1 => 0x4dbc31794d3647de4c7f976f4c197ce34c13b3364bcdef5749f66d314999d4f84982a83a47aa86504729fcca4713500346f51a2c46710d2045b2e20344bce07c4487ef4e43b5b67d42178d9641877b1241063c8740c7e7073e74f39a3e6950813dadee153d48c3e73d4653de3cecc7523c5a87423bba9d363b975d6c3ac240543aaac2cc3a74c38c3800191237b4ecbb379bce51376d5ad8375cae673665029135c8138a35bf7ce5353ad8eb351f28e734ea46493415ef49327cfd1231506f2e2f7ff2802e65e9f02e4d59812dbc729b2d85324f2d35ae4d2d32151f2cdfb4db2cc59c1c2baf7ae22b3df0042adb030f2a4383fa298a64c92812935527700177
  | 9, 2 => 0x7e0c7f7e7df89e587cb2bb1c7c6873027be06ce07b6994847b34b1e67b1a9f4c7a75bc687a42ef3b799d71c7793b63df78821588787a46d275a3384475799391748f851c7433b9e773f5bfea73a171a772c83cac717a9ce5717397916ffad12e6fbcfbd86e225cee6ccba2d86c3fb0cc6c2af9786c259e326bf75ff26aad1ab567bbebc1668492776531cb0c650cbb0564ac708d63edca6b63c57553631487cc61c4ca0961aab76f611f4c95610539fb5fe8db155f3a5e8d5f32171b5df314645d2f97c55cf92bd15c09abb45b642e405a3189ca598c0c5657071c385648323b55ca6f1f54be9f485457cbee51b2884750db4ec84f3dc68f4f23b3f54ea4dd98
  | 9, 3 => 0xac857047ac508da9ac0707d9ac040c56ac03c689aba938e9ab623f55ab618a65aa2ddf2fa9a9d96ea94a8339a8e6df08a8c924b6a8249728a7df1424a7d6ccb2a7be2d6aa64c1e71a477d151a390573e9def3eb19d5b8c8f9d4346a79c9dc93399f35381998d22fa9980045f98f5a3e598258e849821e4cf9767c51296dc0b2594f4e1e293b2d71892eddded92e0a5cc92bccc0d926cfd6e923b285890bdf7528feb0da38f7e85b78cb5fac08caef56c8c564a1f8abc432d892ce3b5891d8b7386ca8c49869920c3863e8dca84bdd5fe847d64f58476258882a5a79e82912c53826bd284818bfdde80bf2f298059a252801f52e97fd7e9037eb1fcf27e221e9c
  | 9, 4 => 0xe499b796e455582fe1c4157ce01c5c3cde2370f6dd5f96a2dd2676c2daa5403ed980a4dad958354cd8b7690bd79c86cad6c7618ad63be9efd5a17579d4029aa7d3d5ff7bd3cdb809d3803890d29025d1d259793ed173f76bd051e180cbf8a2e1cb3bf18ac9d952acc71efc48c6ac745fc5781e1dc576efb6c4e0fe61c4d8b6efc431160cc423cc4ac3cac511c35c2706c31a71ffc23db30dc1c961a3c1947f05beaa9bedbe4546ffbb8c03afba7e2584ba6f2be6ba66179eba5dd02cb9c254c7b9c09a2ab9b852b8b982696eb87c35b6b6b32e84b681ee9cb30007c2b29f7debb1db0aecb1c03c6db1bc45b3afe6373aafb0ccd5afa28bfead2cf3eaad2b887f
  | 9, 5 => 0xffd6578fff05d0b9fb443382fad91c3efa8ae9a3fa747cacf55ceb7ef4a87c20f4062968f3b5d1abf3481209f3478ea9f1ef38d0f11ca230f0ff5471f0c94cbff08bbb4af023cf4bf01addcfedcb83aceba51a43eb9a0147eafee953e955a311e85b1d81e70fae93e6838adee5a8a3eae49af9b4
  | 10, 0 => 0xddcd7784d54d50f2d292fa8ecd3d5fe9cd087d4bcbc2a3a1be137c31b777c4cfb4be817fb398956eb2f317faa11191f485e9baae6aae5cd36aa615615c4f4d0e586cdc5d4d8b8bdc4328eb012efa42272a8b3470120d0f3e11f2fca40c51f0e90a79ceff
  | 11, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff00ff00ff00ff00ff00ff00ff00ff0066666666666666666666666666666666eeeeeeeeeeeeeeee0000000000000000ff00fc00ff00fc00ff00fc00ff00fc00f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0ccccccccccccc0c0ccccccccccccc0c0aaaaaaaaaaaaa0a0aaaaaaaaaaaaa0a0ffffffffffffffff0000000000000000
  | 0, 1 => 0xf0f0f0f0f0f0fffff0f0f0f0f0f0ffffcccccccccccccccccccccccccccccccc55555555555555555555555555555555ffffffffffffffff9999999999999999ff99ff99ff99ff99ff99ff99ff99ff9999999999999999999999999999999999ffffffff00000000ffffffff00000000ffff0000ffff0000ffff0000ffff0000
  | 0, 2 => 0xffffffffffff0000ffffffffffff0000ffaaf0a0ffaaf0a0ffaaf0a0ffaaf0a0aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa000f000f000f000f000f000f000f000feeeeeeeee0e0e0e0eeeeeeeee0e0e0e0eeee0000eeee0000eeee0000eeee000088888888888888888888888888888888fffff0f0fffff0f0fffff0f0fffff0f0
  | 0, 3 => 0xffffffffffffffff33333333333333333333333333333333ffffccccffffc0c0ffffccccffffc0c0fff0fff0fff0fff0fff0fff0fff0fff05555555555555f5f5555555555555f5fcccccccccccc3333cccccccccccc3333ff00ff00ff00fa00ff00ff00ff00fa0000ff00ff00ff00ff00ff00ff00ff00ff
  | 0, 4 => 0xfffffffffffff0f0fffffffffffff0f0ff00f500ff00f500ff00f500ff00f500ff88ff88ff88ff88ff88ff88ff88ff88eeeeeeeeeeeeeeee8888888888888888ee00ee00ee00ee00ee00ee00ee00ee00aaaaaaaaaaaaa8a8aaaaaaaaaaaaa8a8ff00ff00ff00f000ff00ff00ff00f000fffffcfcfffffcfcfffffcfcfffffcfc
  | 0, 5 => 0x660066006600660066006600660066000000000000000f0f0000000000000f0fff00ff00ff00ff0fff00ff00ff00ff0fffffccccffffccccffffccccffffcccceeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeecccccccccccccfcfcccccccccccccfcfe0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0ffffffffffffffff8888888888888888
  | 0, 6 => 0xccccc3c3ccccc3c3ccccc3c3ccccc3c3ffffffffffffffffff00ff00ff00ff00ffaaffaaffaaffaacc88cc88cc88cc88ccccccccccccc8c8ccccccccccccc8c80000ffff0000ffff0000ffff0000ffff000000000000000077777777777777770f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0fee00ec00ee00ec00ee00ec00ee00ec00
  | 0, 7 => 0xeeeeeeeeeeeeeeeeee00ee00ee00ee00ffffffffffffffffccccccccccccccccffffffff11111111ffffffff11111111ffaaffaaffaaffaaffaaffaaffaaffaaeee0eee0eee0eee0eee0eee0eee0eee0eeeeeeeeeeee0000eeeecccceeee0000fffffffff0f0f0f0fffffffff0f0f0f0ee88ee88ee88ee88ee88ee88ee88ee88
  | 0, 8 => 0xeeeeeeeeeeeeeeeecc88cc88cc88cc88eeeeeeeeeeee0000eeeeeeeeeeee0000ffaaffaaffaaf0a0ffaaffaaffaaf0a0ffff1111ffff1111ffff1111ffff1111f1f1f1f1f1f1f1f1f1f1f1f1f1f1f1f1aaaaaaaaaaaaafafaaaaaaaaaaaaafafffffffffffffffff1111111111111111aaaaaaaaaaaa5555aaaaaaaaaaaa5555
  | 0, 9 => 0x111111111111111111111111111111113333333333333f3f3333333333333f3f66666666666666660000000000000000cccccccccccc0000cccccccccccc0000ff11ff11ff11ff11ff11ff11ff11ff11333333333333cccc333333333333cccc00000f0f00000f0f00000f0f00000f0f00770077007700770077007700770077
  | 0, 10 => 0x33333030333330303333303033333030ff00ff33ff00ff33ff00ff33ff00ff330e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0effffffffffffffff0000000000000f0faaaaa5a5aaaaa5a5aaaaa5a5aaaaa5a5eeeeeeeeeeeeeeeeeeaaeeaaeeaaeeaaaaaaaaaaaaaaaaaa8888888888888888eeeeeeeeeeeee0e0eeeeeeeeeeeee0e0
  | 0, 11 => 0xffff000000000000ffffccccccccccccffffccccccccccccffff000000000000cccc000000000000ccccffff0055ffff0055ffff0055ffff0055aaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa000550055005500550055005500550055fefefefefefef0f0fefefefefefef0f0aaaaaaaaaaaaaaaaaaaa0000aaaa0000
  | 0, 12 => 0xffffffffffffaaaaffffffffffffaaaaaaaaaaaaaaaa0000aaaaaaaaaaaa0000fffff0f5fffff0f5fffff0f5fffff0f5ffaaffaaffaaffaaff88ff88ff88ff88f0f0f3f3f0f0f3f3f0f0f3f3f0f0f3f3ffffffffffffffffffff0000ffff00000f0f0e0e0f0f0e0e0f0f0e0e0f0f0e0efe00fe00fe00fe00fe00fe00fe00fe00
  | 0, 13 => 0xffff5555ffff5555ffff5555ffff555555555050555550505555505055555050ffffffffccccc0c0ffffffffccccc0c0eeeee0e0eeeee0e0eeeee0e0eeeee0e0ffffffffffff0000eeeeeeeeeeee0000ffffffffffffffffffff8888ffff8888ffffffffffffcccc00000000000000000000000000000000ffffffffffffcccc
  | 0, 14 => 0xfefe0000fefe0000fefe0000fefe00000000eeee0000eeee0000eeee0000eeeeffff0000ffff0000ffff0033ffff0033ffff0000ffff0000ffff1111ffff1111dddddddddddddddddddddddddddddddd4444444444444444444444444444444400000f0a00000f0a00000f0a00000f0acccccccccccccccc8888888888888888
  | 0, 15 => 0xaaaaaaaaaaaaaaaaaa00aa00aa00aa00ffffffffffff0000ffffffffffff333300550055005500550077007700770077ffffffffffffffffa8a8a8a8a8a8a8a800ff00ff00ff00f000ff00ff00ff00f0ffff0101ffff0101ffff0101ffff010100000000000000003377337733773377ffff0000ffffccccffff0000ffffcccc
  | 1, 0 => 0x3333000033330000333300003333cccccccccccceeeecccccccccccceeeeff00ff03ff00ff03ff00ff03ff00ff03cccccccccccccccccc00cc00cc00cc0000000000000000003333333333333333cc88cc88cc88cc88cc88cc88cc88cc88aa88aa88aa88aa88aa88aa88aa88aa88a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8
  | 1, 1 => 0xee00ee00ee00ee00ee00ee00ee00eefffff8f8fffff8f8fffff8f8fffff8f8ccccc0c0ccccc0c0ccccc0c0ccccc0c0bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbffffffffffffccccffffffffffffccccaaaaaaaaaaaaaaa0aaaaaaaaaaaaaaa0ccc8ccc8ccc8ccc8ccc8ccc8ccc8ccc8ffffffff00001111ffffffff00001111
  | 1, 2 => 0xf0f0f0f000000000f0f0f0fffffffffffffffff000000000000ffffffffffffffffffff0000050500000505ffffffffffffffff0000333300003333ff00ff00ff00ff00ff11ff11ff11ff11aaaaa0a0aaaaa0a0aaaaa0a0aaaaa0a000000505000005050000050500000505ffaaffaaf0a0f0a0ffaaffaaf0a0f0a0
  | 1, 3 => 0x333233323332333233323332333233320000000000005555000000000000555533333333333330303333333333333030ffffffff00000000ffffffff33333333ffffc8c8ffffc8c8ffffc8c8ffffc8c8ffffffffffffffff0005000500050005ffffffffffffffff00000c0c00000c0cffffffffffffffff0505050505050505
  | 1, 4 => 0xfffcfffcfffcfffcfffcfffcfffcfffcccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0eeeeeeeeeeeeaaaaeeeeeeeeeeeeaaaaffffffffffffffffffffccccffffccccf0f0f0f0f3f3f3f3f0f0f0f0f3f3f3f30000000000000000eeeeeeeeeeeeeeeeffffffffffffffff0000000005050505ffffffffffffffff0000111100001111
  | 1, 5 => 0x5555555555555555ffffeeeeffffeeee0000000000000000fffffffffafafafafffffffffafafafa55555555555550505555555555555050ffffffff00550055ffffffff00550055f0f0fcfcf0f0fcfcf0f0fcfcf0f0fcfcff00ff00ff00ff00ee00ee00ee00ee00aaaaa8a8aaaaa8a8aaaaa8a8aaaaa8a8
  | 1, 6 => 0x333333333333ffff333333333333fffff8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8eeeeececeeeeececeeeeececeeeeececccccccccccccccc0ccccccccccccccc0fffff5f5fffff5f5fffff5f5fffff5f5ffffffff00110011ffffffff00110011fffffffff0f5f0f5fffffffff0f5f0f500000303000003030000030300000303
  | 1, 7 => 0xaaaa8888aaaa8888aaaa8888aaaa8888eeeeeeeeeeeecccceeeeeeeeeeeeccccffffffffffffffffaaaaaaaaaaaaaaaaff33ff33ff33ff33ff33ff33ff33ff3333333333333333333300330033003300f0f0f0f0f0f0f0f0f1f1f1f1f1f1f1f100000a0a00000a0a00000a0a00000a0affffffffffffffff0101010101010101
  | 1, 8 => 0xffff0000ffff0000ffff5555ffff5555ffffffffffffffff5555555555555555555555555555555555005500550055007777777777777777000000000000000033333333333333333333000033330000ffffffff00000000ffffffff00330033fefef0f0fefef0f0fefef0f0fefef0f000000000000000000000ffff0000ffff
  | 1, 9 => 0xc8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8f0f0f0f0f0f0f0f0f0f5f0f5f0f5f0f5ffffffff00000000ffffffff00550055000000000e0e0e0e000000000e0e0e0efffffafafffffafafffffafafffffafaffffffff00000000ffffffff11111111f0f1f0f1f0f1f0f1f0f1f0f1f0f1f0f1fefefefefefe0000fefefefefefe0000
  | 1, 10 => 0xfefe0000fefe0000fefe0000fefeffeeffeeffeeffee0000000000000000ffffffff33333030ffffffff33333030fffafffafffafffafffafffafffafffaf0f0f1f1f0f0f1f1f0f0f1f1f0f0f1f1000000000000ffff333333333333ffffff00ff00ff00ff00ff00ff33ff00ff33ffffffff00050005ffffffff00050005
  | 1, 11 => 0xffffffffffff0000cccccccccccc0000fff8fff8fff8fff8fff8fff8fff8fff8ffff0505ffff0505ffff0505ffff0505fafafafafafafafafafafafafafafafaffff8888ffff8888ffff8888ffff88882222222222222222222222222222222200ff00ff00ff00ff00ee00ee00ee00eeeeeeeeeeeeeeeeeeeecceecceecceecc
  | 1, 12 => 0xfffff1f1fffff1f1fffff1f1fffff1f1cccdcccdcccdcccdcccdcccdcccdcccdff00ff00ff00ffaaff00ff00ff00ffaaf0f0e0e0f0f0e0e0f0f0e0e0f0f0e0e0ffffffffffffffff0000000000003333ccccccccccccccccccddccddccddccdd0e0e00000e0e00000e0e00000e0e000077777777777777777777777777777777
  | 1, 13 => 0xffff4444ffff4444ffff4444ffff4444cccccccccccccccccc88cc88cc88cc88fafaf8f8fafaf8f8fafaf8f8fafaf8f8ffffffff00000000ffffffff00003333ff01ff01ff01ff01ff01ff01ff01ff010000000000000000ffeeffeeffeeffeefffffffffffffcfcfffffffffffffcfc77007700770077007700770077007700
  | 1, 14 => 0xffffeeeeffffeeeeffffeeeeffffeeeef0e0f0e0f0e0f0e0f0e0f0e0f0e0f0e0ffffffffffffffff000000000000aaaa0000000033333f3f0000000033333f3fffffffff01010101ffffffff0101010100000000000000005757575757575757f0f0fafaf0f0fafaf0f0fafaf0f0fafa000000000f0a0f0a000000000f0a0f0a
  | 1, 15 => 0xffffccccffffccccaaaa8888aaaa8888ffff0005ffff0005ffff0005ffff0005f0f0fefef0f0fefef0f0fefef0f0fefe00000000000033330000000000003333fffffffff1f1f1f1fffffffff1f1f1f133333333333333333322332233223322eeeceeeceeeceeeceeeceeeceeeceeecffffffffffffffffcc88cc88cc88cc88
  | 2, 0 => 0xff00ff0aff00ff0aff00ff0aff00ff0aaaaaaaaaaaaaffffaaaaaaaaaaaaffff000000000000aaaa000000000000aaaaffffccccffffccccffff8888ffff8888ffffffffaaaaa0a0ffffffffaaaaa0a0ff00ff00ff00fc00ff00ff00ff00fc00ff00ff00ff00ff33ff00ff00ff00ff3300330033003300330033003300330033
  | 2, 1 => 0xcccccccccccccccccccccccccccc0000ffffffffffff0055ffffffffffff00550000000055555f5f0000000055555f5fffff0000ffff3333ffff0000ffff3333faf8faf8faf8faf8faf8faf8faf8faf8ffffffffffff1111ffffffffffff1111ffccffccffccffccffccffccffccffcc00ff00fc00ff00fc00ff00fc00ff00fc
  | 2, 2 => 0xffff0011ffff0011ffff0011ffff0011eeeeeeeeeeeeeeeeeeeecccceeeecccc00570057005700570057005700570057ffffffffffffffff00110011001100110000ffff0000ffff0000eeee0000eeeeffff0000ffff0000ffff0055ffff005500000000000000000000333300003333000000000000eeee000000000000eeee
  | 2, 3 => 0x33333333333300003333333333330000fffffffffffffafafffffffffffffafaffff0000ffff0000eeee0000eeee0000ffffffff55555050ffffffff55555050ffff0000ffffaaaaffff0000ffffaaaaffffaaaaffffaaaaffffaaaaffffaaaaffffccccffff8888ffffccccffff888800000e0e00000e0e00000e0e00000e0e
  | 2, 4 => 0xfafac8c8fafac8c8fafac8c8fafac8c8ffffffffffffffffaaaa8888aaaa8888000000000000ffff000000000000cccc55555555555500005555555555550000ffaaffa0ffaaffa0ffaaffa0ffaaffa00f0e0f0e0f0e0f0e0f0e0f0e0f0e0f0ecccccccccccc8888cccccccccccc8888ffffffffffff3333ffffffffffff3333
  | 2, 5 => 0xff55ff55ff55ff55ff55ff55ff55ff55fffffffffffffff0fffffffffffffff0ffeeffeeffeeffeeffeeffeeffeeffee555055505550555055505550555055500000000000000000ffffeeeeffffeeeeff00ff11ff00ff11ff00ff11ff00ff11111111111111ffff111111111111ffff00fe00fe00fe00fe00fe00fe00fe00fe
  | 2, 6 => 0x33303330333033303330333033303330ffffffffffffffffff88ff88ff88ff88fffffffafffffffafffffffafffffffaffffffffffffffff0033003300330033ff00ff00ff00ff00ff33ff33ff33ff33fcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcffffffffffffffff3333333333333333ffffffffffffffffeeeeeeeeeeeeeeee
  | 2, 7 => 0xfefefefefefefefefefefefefefefefeffffffffffffffffaaaaaaaaaaaa0000ffff3333ffff3333ffff3333ffff333303030303030303030303030303030303cccfcccfcccfcccfcccfcccfcccfcccfffffffffffffffffffffffffffffaaaa32323232323232323232323232323232ffffffffffffffffcccc8888cccc8888
  | 2, 8 => 0x55555555555555554444444444444444aaaaaaaaaaa0aaa0aaaaaaaaaaa0aaa000110011001100110011001100110011cc44cc44cc44cc44cc44cc44cc44cc4455554444555544445555444455554444fffffffffffffffff8f8f8f8f8f8f8f8ffffffffffffffffffccffccffccffccffffffffffffffff4444444444444444
  | 2, 9 => 0xffff2222ffff2222ffff2222ffff2222aaaa2222aaaa2222aaaa2222aaaa2222f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3000000000000000000ff00ff00ff00ffffffffffffffeeeeffffffffffffeeeefafafafafafa0000fafafafafafa000000000c0c00000c0c00000c0c00000c0c33333333333333332222222222222222
  | 2, 10 => 0xfac8fac8fac8fac8fac8fac8fac8fac8aaafaaafaaafaaafaaafaaafaaafaaafffffffffffffffffffffaaaaffffaaaaf5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f505050505050505050505050505050505fffffffff5f5f5f5fffffffff5f5f5f5ffffffffffffffffffffffffffffcccc00005555000055550000555500005555
  | 2, 11 => 0x50505050000000005050505ffffffffffffffff2222222222222222fffffffffcfcfcfcfffffffffcfcfcfcffffffffffffffffffffeeeeffffeeeecccccccccccccccc4444444444444444fffffffffff0fff0fffffffffff0fff0aa22aa22aa22aa22aa22aa22aa22aa22fffffefefffffefefffffefefffffefe
  | 2, 12 => 0xffffffffffff0000aaaaaaaaaaaa0000ffffffffffffffffffaaffaaffaaffaaffffff88ffffff88ffffff88ffffff88fffefffefffefffefffefffefffefffeffffffffffffffffffeeffeeffeeffeeffffffffffffffffffffffffffff0000ffccffc0ffccffc0ffccffc0ffccffc0ff44ff44ff44ff44ff44ff44ff44ff44
  | 2, 13 => 0xcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdffff0000ffff0000ffff3333ffff3333fffffff0fffffff0fffffff0fffffff0aaaaaaaaa8a8a8a8aaaaaaaaa8a8a8a8fcfcfcfcfcfcf0f0fcfcfcfcfcfcf0f0fffffffffefefefefffffffffefefefe55445544554455445544554455445544ffffffffffffffffcccccccccccc0000
  | 2, 14 => 0xff05ff05ff05ff05ff05ff05ff05ff05ccccccccccccccccccffccffccffccffff22ff22ff22ff22ff22ff22ff22ff22ffffffffffffffff0055005500550055ffa8ffa8ffa8ffa8ffa8ffa8ffa8ffa8eeeaeeeaeeeaeeeaeeeaeeeaeeeaeeeaaaaaaaaaaaaaaaaabbbbbbbbbbbbbbbbcccccccccccccccccccc0000cccc0000
  | 2, 15 => 0xc4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c40000000000000000111111111111111133223322332233223322332233223322f0f5f0f5f0f5f0f5f0f5f0f5f0f5f0f5a2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a2ffccffccffccffccaa88aa88aa88aa88aabbaabbaabbaabbaabbaabbaabbaabb00000000000f000f00000000000f000f
  | 3, 0 => 0xeeeeeeeeeeeeeeeeeeeeaaaaeeeeaaaa00000000000000000055005500550055aaaabbbbaaaabbbbaaaabbbbaaaabbbbeeeeeaeaeeeeeaeaeeeeeaeaeeeeeaeafffffffcfffffffcfffffffcfffffffcf2f2f2f2f2f2f2f2f2f2f2f2f2f2f2f2ffffffffffff8888ffffffffffff8888fffffffff8f8f8f8fffffffff8f8f8f8
  | 3, 1 => 0xffffffffffffffffaa88aa88aa88aa8800030003000300030003000300030003ff00ff00ff00ff00ff55ff55ff55ff555454545454545454545454545454545401010101010101010101010101010101ccccccccccccccccddddddddddddddddf4f4f4f4f4f4f4f4f4f4f4f4f4f4f4f4fffffffffffafffafffffffffffafffa
  | 3, 2 => 0x33332222333322223333222233332222fffffffffffcfffcfffffffffffcfffc0005000500050005000500050005000500000000030303030000000003030303cccc8888cccc8888cccc8888cccc8888ffccffccffccffccff88ff88ff88ff88aaaaaaaaaaaaaaaa2222222222222222fcfcfcfcfcfc0000fcfcfcfcfcfc0000
  | 3, 3 => 0xaaaaaaa0aaaaaaa0aaaaaaa0aaaaaaa055555555555555555555000055550000cccc4444cccc4444cccc4444cccc4444ccddccddccddccddccddccddccddccdd0000000f0000000f0000000f0000000fffc8ffc8ffc8ffc8ffc8ffc8ffc8ffc8f0f3f0f3f0f3f0f3f0f3f0f3f0f3f0f300000000000000000033003300330033
  | 3, 4 => 0xaaaaaaaaaaaaaaaaaaffaaffaaffaaff000000000000000000005555000055550000000000000000000000000000fffffafafafafafaf0f0fafafafafafaf0f000001111000011110000111100001111
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x40180802005
  | 6, 0, 0 => 0x801c06020d80183a070183802006080700e02008018100701808360060401c061a0a80182019018380200604820060a0c0018120801818300060b8200e03050018121607054280060380c26120880182007078381a006048200e0306029812080380c1405604820160305001812080380c0c056
  | 6, 0, 1 => 0x48200e03050a18121c0b0381a00613898060e0a801820070180844006048204a0305001812080188c2a24604820062305001812080188c0c0060401c0602110018402101838020060f8241007018298202101838360061001c06020080183e090401c060660803c1c150c00182007078543c006
  | 6, 0, 2 => 0x401c063400801812070182866006048204a03158c98120803828620061380c600e0a80182021018043c0060800c04010c001820070783802006048200606178018121c0b0543c0060200c1c151700184e04018082a006080b41e0e0a80182e2c1280c560060801c1e2a0a80181208118a42a286
  | 6, 0, 3 => 0x49100e0305001812080390c140061601c060200801820070783884006048200e03051058100701838800060482078031f8f987a080380c1400604840783b0700180e031d0382a0061c8200e030500184e26018381a00604820062b1c0a182007018d0020060481c06370a801812081b00c56356
  | 6, 0, 4 => 0x1601c064c00801812100380c14006048200e2905001812082580c140061381006150f001810070185494006048200e030500180e0f0705492006080841e0e0a80181207018481400604820062b14121812080380c8e1560401c8c290880182007078082a006080708a0e0a80184e04018381a006
  | 6, 0, 5 => 0x420307004920060e81c06020080182007078382a54613810060e008018120701838a60060380c040124801820210180802006048200e03291458200701940220060801c060127001810070194022006048204a031413d812081280c562460401c060127001812080380c0c4d6
  | 7, 0, 0 => 0x4840780e0a85000e080380c1c151417dc1007019782a5d003824b807070546200704820060e2d96800e270401c062b08801c10072c80c1c1500380010070180802006138200e030087800e390400c1c1514061c2e0701854b01e0038b00e0f018382a0071c8200e030087800e170380c2a1e2b801c12082b00c1c0d003824100707034aa007
  | 7, 0, 1 => 0x49940e030705400e080380c1c012f801c12083200c560e0038e41007218382a0071e8200e031584400e271080c1c1524801c1208018ac46510038242007318382a0070f8240e03090381ae09080700e0d0f001c2e620380c1a1e003800121c0b0382a006138740e030105400e090401c1c1530801c3e171601c06150f38241060018ac22007
  | 7, 0, 2 => 0x1c820060d0f06000e270801c062b08801c1207019b02a1e00380020070180802006048200e430893c00e09080701c152d001c1007019ac1c1500385c1007148543c007138400e030087800e080380c564608801c2e6a0380c1c151438200e0307054be6973405c1007018382ae1f0481c060d0f0cdcce2c0380c1c66003824201c1e038b6007
  | 7, 0, 3 => 0x401c06020a99800e093a81c060e0a801c1007018343c5f003824e807018382a0070482052150f06000e090801c067339001c2e2c039302a31003824383c0b0382a00704820062b1c03800e090401c060a27801c1207018382a710038f41007218382a0070b8200e031f054e0e093781c060e37001c12080380c561120b9b41007018381a007
  | 7, 0, 4 => 0x48200e0e0a8c862e090400c1c153e801c1208018382a7c0c389c200307054f6007049e80e030705400e090401c860e0a905c12080380c1c153cb824100701828220073c01c060e0a97c00e09039dc06150f001c1203360382a1800387c1207018382a76704820063e0a9c030e080184c460e0a801c2e073180c1c1500389c20030700430007
  | 7, 0, 5 => 0x481c060e0a8c866e1f04820060e0a921c2e200380c1c0d0038248807018449e0070004042030700400c39040f0060e40801c1208018ac50110c385c100707054aa007048200e150f15400e271601c06150f001c72440380c1c15003824100315a003000704820060e3f96800e6d0801c060e06801cfc080380c1c15003824104b0705462007
  | 7, 0, 6 => 0x48200e031582800e670401c1c6618801d10080380c1c150038241007218ac220070b81c1c1518a1c00e090400c460e06801c12080380c560600387c1207018482a1e70401c06860a97c00e0904214060e0a801c12080380d081541b824960307054660070482046290a84400e090401c062b41015c120807054aa180038f48807018382a007
  | 7, 0, 7 => 0xf8241025018ac22e090800c460e06801c12104280c1c150038241023148381a0070401c060e0100400e1f04820062b11845c12200e01d1a150038241007019cd180070b8200e030100400e2708064060e0a801c3e8b0401c064c0ab89c20070183914007048200e030a8a09ee090401c062b0a891c12440380c1c1520b824201c03a242a007
  | 7, 0, 8 => 0x48200e03070552ae0904094060e0a815c200701838040100385c5807018ac22007049100e031584400e170380c1c154a001c725c0380c1c150038241093018382a0070481c060e4924400e0908094060e06801c201c038382a2e0038212007018381a0070482078031d83800e090400c1c0d47801c4e100e01c041500389d1c07018382a007
  | 7, 0, 9 => 0x1e81c06120705400e090400c461538001c1208018382a8f02b8240e03090449e0070ba6c0e030705400e102281c060e0a801c12080380c1c154d38248807218382a0070b8800e030a87800e6d0800c1c150c001c1207018382a494cb8240e0307055303370f8200e0307034bee090401c063e42035c1007018ac229700385cc407018382a967
  | 7, 0, 10 => 0x481c06120705482e090401c061127801c72080380c1c1550b87c12082b00c1c157048200e030705540e090380c561124801c12080380c2a9f003824200701838500d7138200e030aa7400e090801c060e0aa55c2e2c0380c04150038200e03071993c0070482006230a87800e390401c06154e801d38080380c1c0d00389c38070705492007
  | 7, 0, 11 => 0xb8b00e0e068c400e090380c561119815c1208018382a282438241023148543c0071001c060e0a8b800e080380c8c0e0a801c12100380c56151438e41007518382a0071c82096030705400e2c0380c98152f801c4e200380c04150038244a031583866007048200e2b1485450e090401c06a207035c7a080380c1c150038e41007018382a327
  | 7, 0, 12 => 0x1381c060e0aaa000e084801c06150f001c1208038a4224f0038f4104b018382a0070482006150f23c00e270801c06154e801c12082580c224f003824066c118382a007048200e030705482e0904094062b1f001c12105381d4c150038200e0352838cc0070b9bc0e030a87800e170401c062a0a801c12100188c2a1e00385d4807018381a007
  | 7, 0, 13 => 0x568200e030700400e390401c060e56001c12100e0f01c0d00382410031588d000070401c8c290705400e1708094060e0a801d56080380c2a1e00385c100715844620070481d540e0a92400e3d0801c060e0a801c1208018ad521100399cc40701838cc007048400e030893c00e09128382a3119801c2e081680c1c150038f41007148382a007
  | 7, 0, 14 => 0x48200e03158455ce2710084060e0a801c12200200d1a150038242007018382a4170f8241007018ad04e1f0401c06150f17dc0e0307034669700385c1007018381a05704820062b118a022e270401c060e56001c12081584462180038241007148382a4170482096030705482e090401c060d0f015c1007018382a541738400e03230382a007
  | 7, 0, 15 => 0x481c1c15140c466e100380c1c152a0b9c12b30380c1c6e0038240e2b090a422007048206c07018aca2e090390c240e0a801c0e03070550e5f0038241003070545018704820060e068600ae080383c1c1517001d64080380c1c15003a2c1007019302a697588200e030705400e170380c1c1558001c12080380c1c5157b824102307054aa007
  | 7, 1, 0 => 0xb9e00e030705400e09040f0065b0f001c12080380d120d003824200307054501870b8200e03510382ae100383c1c1517001c1208018ac7011003824104b018ac22007048200e03510543ce9c0400c1c150c001c4e0701ad41c150038241007218382a007048200e031584464e270801c06b40a801c2e100380c1c1514389c20070183958007
  | 7, 1, 1 => 0x48200eba0705400e170801c060d0f001c72080380c040d0038242007218382a0070f8241025018382ae09038343c3119801c12082590c1c1500389c0e030705572007048200e030705570e171601c06155b801c1207090381a310038241003510382a1870380c260e0a8cc00e175201c06150f001c2e2c038543c3100389c10075b0382a007
  | 7, 1, 2 => 0x138400e0e0a85000e090401c062b1a801c2e080380c2a1e02b82420030687830007138400eb60705400e271601c060e00801c1007018381a2e00381c060e0ab00be0070b81c06155f87800e080380d7c4c0a801c2e2c0380c1c1557381c0612070552e007048200e035e9443ce090807078150f001c12085e00c2abb00389c1007018081a007
  | 7, 1, 3 => 0x48200e03073198ae270801c060206801c1208018ac1c4800387d56080380c1c15704820060e0a86188e170380c2a1e61801c1208018543c1802bb081007018382a0070481c1c15189d800e0903b04060e06801c1208018397a510c387c1208018382a8f7048800e034683400e1f0b9bc0e0307055c12440380c1c1500381c06150f0cd2e007
  | 7, 1, 4 => 0x48201c151892000e0803b20060e0a801c1207148381a33003824203c01839020071c8200e0307054a8e2c0380c1c0d2f801c3e090380c561119b8e44a0307054660070bb1c0e030705400e171601c520e0a801c1244038a41c150038400e03070345c0070484038071584400e173101c062b08801c12081e00cfe1e003824884b018382a007
  | 7, 1, 5 => 0x139bc0e030705400e090400c46cf0a801c120803b381c150038e41007078382a007668200e030705400e080380c56112f801c12080188c2a1102b8200e0307055980070481c24150f0c400e09658700e0e49001c100701838981534b8e410031584430007138200e0307054a8e080380c1c4c00801d94080380c1c150038241007648382a007
  | 7, 1, 6 => 0x48200ed30705400e27100700e0e0a801c7207018382a2819b89c2007018382a5470401c06150f0b800e2708010060e0a801c12081588c22310038200e0307055a400704821a2030705400e09018382a4819801d1608039302a3100389c1007078382a007680200e030705400e270380c1c0d24801c4e101080c1c0d0038241003399c830007
  | 7, 1, 7 => 0xf85c0e03070557ee100380c2a1e17001c7207018481c0d003824400346854300070482078036c03800e090380c1c156b801c12080380d04156b389c2007078382a0070401c06500705400e090400c460e0a8a1c1007018082a5f0038240ec1018543c007048200623070340aed50401c06150f001c120801839025a00382420d403838b6007
  | 7, 1, 8 => 0x481c063e0a9c066e090400c460d0f001c12080380c1c151938240e290a878660070800c1c150c0b800e100380ca00e0a801c120801a31b4180038b00e030a878be0076a8400e030a87800e270800c04150c001c10075b0382a970038200e0e068c4be0071c81c060d0f0cc00e092580c240e0a801c2e080380d18da003824100307055b2007
  | 7, 1, 9 => 0x481d6c0e0a92400e09083780e0e0a801c12082b0382a3100389c0e030a878920071384042030a87800e3d0401c060e06801c7207018382a7600385dba07018382a007048204a030687800e090401db803158a1c2edb0380c2a1e0038241060018381a0070b8200e030a93800e090400d442307055c1208018e01c15003824104b018382a007
  | 7, 1, 10 => 0x48200e037105400e09038382a5519801c0e0307054925f0038241007018ac22d671380c1c150c12400e090401c060e06905c120707054aae1003824204b018382a0070b9bc0e030687800e1f048200e03399c9c12080380dc04f0038200e031584c22007048400e030705464e090412c520e0a801c100701839be0d0038200e03230381a007
  | 7, 1, 11 => 0x459880e032605400e170401c060e0ab8dc7a080380c1c1502b8241007018a01a1e7048200e030893c0ae170401c060e21001c12080380d041502b8e4100307054900070009c08030705400c0904094060e27801c12080188c2a1e02b8200e0315b7c2a007048204a07018ac50e090380d1a1558001c4e07018382abf003a900e030737c2a007
  | 7, 1, 12 => 0xb8200e0307034d2e390400c562308801c4e200200c1c15003a2c1007018082a00704820060e1403430e09040f00e03158a1c10070a878625f00389c0e030a878ae007338400e030719800e090401c06e60a801c12080380c2a0a0038200e03230382a057138200e031a05400e087280c1c152f801c7207018482a1e00385c5807720382a007
  | 7, 1, 13 => 0xb8200e030893c00e090380c561208815c2e081280c2a1e0038f41007018543c0070380c1c152c17c00e090401c860e06801c3e090400c1c1574389c2007018d02a0071384038070703400e090380c56113b001c3e090401c068c6d38241003158545018704894062b0903800e170380c2a920f001c12083000c2a1e003825ce07218382a007
  | 7, 1, 14 => 0xb9a80e030705400e170401c060e0a905c4e07018082a920038e410075b0ac2a0070f85db607018382ae090401c06150f105c7a08018382a1800387c12080188c1c0d70482006112786000e620380c1c0d2f801c100701b7c2a1e00387c5807018382a5f70401c06460a87800e090401c065127801c720803ad81c0d00382408030705492007
  | 7, 1, 15 => 0x760200e030705400e1f0b9bc0e0307035c2e07019302a8700385c100701854501e7049100e030703400e09043ac060e0a801c12087501c060e0ab8241007018343cc47048200e43070540ae090400c1c1520861c1007148382a5f0038b00e032f054be007748200e030105400e090400c561124001c0e0307055242e00387c12081280c1c0d7
  | 7, 2, 0 => 0x13884060e0aa4800e080380c1c1578001c2e080380c2a1e34b85dde07018382a007138800e030703400e081680c1c1517001c12080380ddc0d003ba42007018082a00713acc0e030705400e170401c06010f001c120807054628f00382410030a8a03c1870b9bc0e0e0a8c400e3904158060e0a801c2e077680c1c150038200e03150545c007
  | 7, 2, 1 => 0x481c5611188cc00e170401c562908801c2e2c0380c1c1502b8248807018382a057798200e030705400e070184c240e0a801c72080380c040100385c1007218382a0070801c062a0a8b800e090401c060e0abc9c1207788382a4900389db607018382a007048200e430a87800e27080700e150f001d5608038382a3100385c3a07018082a007
  | 7, 2, 2 => 0xf8241025018543ce090800c56110c001c4e6f0380c1c0d0038e410b607054300070481c060e068cc0ae09040ac52110c001c3e090400c46150f38200e03070045c00704820860e0a86000e170801c062b08801c1207018acd8110039880e030a878be007080b4060e0a8b800e8b0401c06155b801c1007018382af400389c10070180802007
  | 7, 2, 3 => 0x4840383c1583800e09040f0063f07001c12101300c1c0d003a700e030705466007048200e2b0895400e092201c06150f001c200701838022e0038200e0307054bef570801c060e0abd000e1f0401c064607055c120801aa41c0d00389c2007018080200704b2c0e034907800e1f0b8204a0307055c3e3d0401c060e0ab87c12080380c224f7
  | 7, 2, 4 => 0xbbdc0e03072fc00e090401dec0e06801c120801ba01a1e00387c1207018ac241170b8b00e032603400e090400c56230a8a1c121c038381a490038240e03510382a337138800e030a87800e092200c1c150c001c12e70380c1c150038241007018381aae70482078034087800e096580c1c920c001c2e07018ac1cbf00385c8807018382a007
  | 7, 2, 5 => 0x1e82006230705400e090401c062b7c055c12082580c1c0d00389c1025018382a0070482006230893c00e090401c060e19035c1207018382a760038b00e03070545c0071001c060e0a97c00e270380c1c0124801c4e101080c1c0100389c400307054300070b81c1c155f8c400e271601c06020a801c12080380c1cf806b8240e12148381a007
  | 7, 2, 6 => 0xf8241007218382ae390400c1c1547801c12083000d9e1500389c1007018a82a0077d8200e430705400e174701c060e0a801c12080380c56151938200e0f018381a0070481c06150f0cc0ae0904094061127801c72080380c5415003824100701855f40070481c068d0aa1c00e090801de20e0a801c12081e00df20e0038241007148381a007
  | 7, 2, 7 => 0x4bf80e030705400e1f04820060d0f061c12077e80c1c1500389c2025018382a00704820060e0a92000e090400d52150f001c2e2c2b00c1c15003824b807018543c007138205a030705400e090400d521538001c1007019302afc00387c2e080380c1a1e70481c520e0a9d800e090400c460e0a905c72081680c1c1500389c2003118382a007
  | 7, 2, 8 => 0x48200e030a8795ce270e01c1c1549001c7207018ac223300389c2102018382a0070b82202030705400e090401c068027801c4e080380c1c1514382410034105600007138400e031505400e090412c060e0a815c1207018482a1e0038241025018ac500070b81c060e0abfc00e090401ce67218801c2e07018381a870039bc0e0307054be007
  | 7, 2, 9 => 0xf824103c0183902e270801c060e0a8a1c2f040380c1c150038400e0f07054be0070b8200e030aa7400e090384852150f001c3e092201c060e0abc0c201c038382a007080200e0f0705400e090419006150f001c1210018382a480038241007018a0224f7048700e150f12400e090401c062b12045c4e101680c1c1500389c0e030705560007
  | 7, 2, 10 => 0x401c06020a80400e080383c06150f001c1210018ac46110038260e030705492007048580e030703400e171601c065e0a801c12081588c521100385c104b018382a00704820c803158f800e8b0801c064c0a801c10070183a0d0500385c1007018382a3270482096030a87800e270401c060d0f001c12082188c1c15003824100701854641e7
  | 7, 2, 11 => 0x2410070182800ca40380c1c152f801c122c0380d1a0d0038b00e0e0a8c4be007048200e030687882e090401c06840a945c4e100380c1a1e0038240e1207054aa0070002410070181800c090801c760e0a801c2e07018381ac00038241003158451e00704840060e0ac2000e3d0401c060d0f001c12081b00c568200382410030705464187
  | 7, 2, 12 => 0x482212034103400e090801d6c2b0a801c12440188c1c1500389c20030703430007048200e0e0a95400e176d81c1c1518801c2007018082a010038240e0346368660070b8200e03072b000e090401c068227801c4e100e0f01c150038241007018fc7c15704820460e068c400e670401c06660f001c1210038381a1400382420075b0381a007
  | 7, 2, 13 => 0xb9bc0e0e068c400e081280c1c154b801c4e100e01c1c010038241025018ac1c0571601c06460705400e080380c1c152f815c4e080380c1c1b00385c5825018382a0070380c1c155f97c00e080188c1c154b801c3e092e01c060e0abc288807018382a0071c8200e030706c00e090401c062b70015c2007018381a5f00382410250703462007
  | 7, 2, 14 => 0x1c8200e03399c800e090188c1c1524801c2021018382a01003bec1007018382a0070401c060e210b800e090401dc80e06801c12102b00c1c1500385c1007018382a9870bbbc0e030703400e090401c062b51045c2e0701ad41c1500389d6607018381a007048200e030a87930e090e01cd80e0a801c580701839be150038242007858382a007
  | 7, 2, 15 => 0x48200e2b0a8a062e090400c56e00c001c2e56018382a870038242107018382a0070b8b00e030705450f0e2e01c060e0a801c2007018382b0d0038244a0307054920070b81c06150f30000e090401c1c28068c5c12080390c1a1e00387c2e2c0380c981570bc300e030705400e090b01c06150f001c4e100380c1c1b00382410030705530187
  | 7, 3, 0 => 0x48200e0307035ace170401c062b08815c1208118543c3100385c20075b0382a0070401c06130703400e090801c2a1e0a001c2e2c0380c1c010038400e03071085c0070b8200e292605400e171601c070f0a801c3e090412c060e0ab8200e0307054509770484008030703400e000801c1e0e0a80182e081280c560e00385c1007018081a007
  | 7, 3, 1 => 0xb8b00e030687800e092201c060d0f001c2e08128382a310038241007018382b147138800e030700400e3d0401c1c1518801c1207018382b13003824100315844300570801c06150f17c00e090401c224f18801c12105b0382a180038262407018382a0070b81c060e0ac4400e270800c2a1e0c001c12080380ca43e0ab8200e030705620007
  | 7, 3, 2 => 0x4c680e034907800e091280c2a1e19801c1208038382a4118b89c5807019302a0070bc640e030705400e080380c1a1e4b801c3e670401c060e33387c2e07018382a8770481c060e0ac6000e090401c060e0a891c13170380c1c1500385c0e038b0382a007048200e030702800e090380c1c1514125c1208018382b150038200e460705462007
  | 7, 3, 3 => 0x48b01025018ac00e090380c1c15208cdc4e0701839240d0038240e2b09044620078e0200e030703400e270401c061527001c72080188c1c0d00385c1007018382a5470400c1c0d0c25c00eab2e01c060e0a801e14080380c1c150038b00e0326054cc0070401c060e6faf42ae3d0380c1c1519801e3607018382a5f0038240e030893c66007
  | 7, 3, 4 => 0x48201c15140c430f030801c060e06801e3c080380c1c01003824383c07054920070481c0612070340ae090400c1c1547801c72080380c1c220038240e038e8543c0070b81c060e0692400e6d080700e0e0a801c1208018aca2180038241025018382a3270481c060e069d800e3904094060e06801c2e08038382a2818b8240e030687892007
  | 7, 3, 5 => 0x481d82031584400e090401c060e06815c12081e0d8062b1f38241007018543cd671381c060e0aa1c00f1c0801c060e06801c4e100380c2a4e00382420de128382a0070f8241007018adc0e090380c2a280f0cdc10070184c2a1e003c801007018563e0070480c1c0d0c12400edb0380c1c152f801c12100200c2a1e00389c10070183844007
  | 7, 3, 6 => 0x481c060e0a9d80ae270801c060e11001cde07018381a5f003c78200701838020070b8b00e039085400e270401c060e21001c12081b00c1c350ab87c12081280c560e704840060e0aa3c00e170401c1a1e18801c2e100383c1c150038200613070543000704820060e0692000e390401c060e21001c1208148382a8f003824100701854e0837
  | 7, 3, 7 => 0x1c81d6c0e0a8cc00e09038ac521119801e06080380c2a1e003824100707056440070f824110901a082ae390401c062b0a8a1d16080380c980d0038240e430705466007080200e030100400e090380d441207055c1007018082a2e003824100d0f0c430007558400e030705400e090380c240d0f001c72080380c1c2806b80012081280c56286
  | 7, 3, 8 => 0x3101c06460705400e080380c1c1592801c1244038382a310038400e03010545c0070b9bc0e030749000e270380c2a920f001c12100e0941c1500385cc425018382a0070f85c5807018381ae390400c46150f001c4e100380c1c42003824100701a881c1570b8b00e030ac7c00e620380c1c154b17dc10030a8783097003824201c918382a007
  | 7, 3, 9 => 0x48200e031f1c01ae170401c520e06801c2e07018382b2600389c060e0aa4830007818400e030a87800e1f0b8200e0315845c12081e03902310038241007148343c0070481c06120a8780ae090412c060d0f001c3e091280c1c1519b824103c0380c56f870b81c06150f12400e090400c562370001c72080380c224f0038240e030a878ec007
  | 7, 3, 10 => 0x482006150f12000e09044a8060e0a801c1208018ac461102bc0c2003070543000704094060e0a97c00e090401c06150f015c1208148381a180038200e03070565200704820060e0aca000e390401c060e0a905c3e090400c56110c38f41007018449e0070b81e4e030705400e090380cd80e06801c12030a878304900381c060e0aa48be007
  | 7, 3, 11 => 0x9c5807018381a0070b8200e031a05400e390380c561208801c2021018382a2e00382656080380c1c1570b820060e0a92000e0904094062b08815c7a080380c1c1520b824201c038382a2870b9880e030705450e090401c06112093dc4e07018082a4900389c2021018082a007
  | 8, 0, 0 => 0x48225e0307054b4008048400e03158381a0080481c071d072f42a0089709c2007018382a0080f85c1007018382a5f8049bc1007018343c0084585c1007018543c0081c8225a07018382a00804822123c018381a00804b2c0e03070552400800024103c01838fe007048200e2b148381a0080b8200e03070549e00804bdc1007018381a0080481c062b090382a058048200e030703658008
  | 8, 0, 1 => 0x4821bc07018382a008000241007019cce4007048226c07018382a28800024100701a242a0070481c068c0a8786600804cd42007018382a008048200e0307056680080481c062b0704466008048226607018382a008048225a0701a082a008048200f32018ac1a00804820060e0a93c30008000e41007018ac22007048200e031585662008048200e03980ac22008048400e03072481a008
  | 8, 0, 2 => 0x4bdc1007018382a058048400e03070550e0080481c1c15088c4660080481c062b090543c0080b9880e0307054cc008138e41007018543c008048200e03071c01a008048200e03072f42a838000240e1207054620070401c065e07054be008048b01007720382a008048200e03074e02a0081c8200e0307055b4008048200e03158f822008048200e03070566e008048204a07018ac1c008
  | 8, 0, 3 => 0x4840060e0a84430008000200e03070545c007048200e0315854e000804820780701a242a008048204a0707054620080481c060e0acf0660080009c1007018082a007048206c07018382a8380005c2007018543c0070481c060e0aa0c66008048200e039d8382a0080b8400e0307054220089d05c1007018382a008000e41007018082a007048200e030a87a72008000240e150f0c466007
  | 8, 0, 4 => 0x4c681007018382a0580009c2007018082a007138421207018382a0080b8200e03070567c0080f8241007018541a1e80f824103c0380c1c0d80401c060e0a998be008048400e03070343c00804cf41007018381a0081c8200e03398382a008048423407018381a00800024400701a342a007138200e0307054be008048200e030aa483c0080002420030a87830007048200e03158543c008
  | 8, 0, 5 => 0x48227e60018382a008048407807018ac1c008048200e0398038a20080b8200f32018381a00804822123c018543c008048200e03070543c058000400e03070545c00700024100701a31b4007048200e2b148543c008048225a07018ac22008048207807158a41c0080b8200e03070566200804bdc1007018543c008048200f32018343c008048225e07018ac1c0080f85c1007018382a0d8
  | 8, 0, 6 => 0xb8b00e031f0382a00804822640307034300080f824112f0380c1c0d8049a81007018382a0080482078079900c56008000e40e03070346600704820060e0acc4300080b8400e03158382a0080f825b6080380c1c1580f8241003070541a1880481c062b360382a008048200e0e0a8c600008048400e030aa483c0080481c560e0a8c4660080b8200e2b148382a008048400e03158543c008
  | 8, 0, 7 => 0x48403807072342a0080481cee03158382a00804840060e0aa48300080f8241007018382a4f80f99c2e080380c1c158000241003118381a00704840062b0705430008048225e070705462008048200e031f0397a0d8000240e2907054660070b8200f32018ac2a008048200f42018382a2880482056290705430008000b00e0307054be00704822820701a102a008048200e030705680008
  | 8, 0, 8 => 0x9c0e0307054920070009c2021018382a007048200e03070568a008048200e03075101a008048200e031f0382aaf8048221207018ac22008048200e03158f97a158000241025018381a0070f824de080380c1c0d80fa2c2e080380c1c158048200e03070368600804822823c018382a008048206c07018f81c0d80481c063e070346600804822640315854300080005db607018382a007
  | 8, 0, 9 => 0xb8200f4a018382a0080005cde07018381a00704820060e0a9c0300080481c060e0a92692008048200e0339838e4008048200e03070569000804bbc1007018382a008048200e0315838b4008048206c07018ac7c1580481c062b1f05466008048200e03070568e008048200e2b07054aa008049bc100707054620081c8200e03070568c0080b8200e0307054e0008048200eed018382a008
  | 8, 0, 10 => 0xb8400e03070543c008048b01007018382a058048200f3f018ac22008048200e0e0a8c4b40080f824103c0380c2a1e80b8200e03071301a0080481c1c150f0c4660081385c1007018082a0080f8240e03158481c158048200730548382a008000241003118382a057048423407018543c0080f82410bc0380c1c158048405807018381a008048414e1c038382a008138200e03070541a008
  | 8, 0, 11 => 0x48200e0315839020080b8200e03159302a008138400e03070541a008a585c1007018382a0081399c1007018382a00804821a807018381a0080b8200f32018543c008000e40e03090382a007048401007018ac220080481c0730090382a008048204a03070545000800024100701838500d70b8200e03070552c0080b8200e03070545c008138200e03070082a00804820c0dc018382a008
  | 8, 0, 12 => 0x481c06121f0382a00804820062307054220081c8204a07018382a008048200e031f2f42a1e8048200e031f2f42a7080482264030a87830008000241007018ac2a287048221207070346200813a2c1007018382a008000200e0e0a8c4be007048200e03073e02a008000e40e030a878660071c81c060e0a844660080482006a91f0382a00804840060e0a87830008048200623070549e008
  | 8, 0, 13 => 0x48200e03070558caf80f82411091e00c1c15804822123c0183902008048206c07018f82a1e8044240e03070552e008048200e0e0aa04620080481c063e0a878660080f825ee080380c1c1580005c0e0307055240070482078030705698008048206c07018398c0d8138400e03070082a0080b8200e031f0397a158000241003118543c007048200e03070358a008048200e030705464008
  | 8, 0, 14 => 0x48206c03072082a0080484038070705428008048200e030ad383c008000200e030737c2a007000200e03230382a007048200f4d018343c00804820c8031f0382a008048200e7307034620080b8b00e0307054be008048200e03158397e0080005c1025018382a007000f41007018382a007049101007018382a00804820063e072f42a188000241007018449e007000241025018543c007
  | 8, 0, 15 => 0x1c8225e07018382a0080b8200e03260543c00804820383c018ac1c008048400e0307034e4008048200edc018ac22008048200e0e0aafc620087489c1007018382a00804bdc1007018397e008048405807018543c00804c240e030705492008748e41007018382a0081c8200e0307056000081c81c062b0705466008000241007018382a417138801007018382a008048200e030705490008
  | 8, 1, 0 => 0x48200e031585422058138802007018382a008138407807018382a0080005c1007018382a287048200e150f3686200804821a807018543c008a90e41007018381a008048204a03158382a00800024100701854501e7048200e030733c1a008000240e031584822007a885c1007018382a008048200e0e0a8c6a0008048200e03072101a008048200f3201834e400804d3c1007018543c008
  | 8, 1, 1 => 0x4840062b118382a0080b8200e032f0382a008048204a07018ac220080005c1007018380200700024100307054501870482178030705600008048200e0315b3c2a008048205623148382a0087489c2007018382a008048225a077b0382a0080482212070a878620081c9bc1007018382a00804a381007018382a008048200f5407056a60080401c060e0a97e0a0084585c1007018382a698
  | 8, 1, 2 => 0x9c201c038382a007048200f54018543c008048200e03070350e008048200f57018382a008048200e03088343c008048200e03075582a0080bd54c407018382a0080481c06150f3686600813ab41007018382a0080482264031588c2a00804840380707054b6008048b01056018382a00804820062b070551e0080005c1007018382a6970f8267a080380c1c158048200e03068789e008
  | 8, 1, 3 => 0x1c8200e0307054b40080401c060e0a8352e008000241007158a422007048200e03158381a058048200e03072341a0080b8200e0307054e400804a382007018382a0081c81c060e0a878660080005c1007018343c007048425a07018382a008138e410070183802008048200e0307055fe008000241007218382a0070b8200e0e0a8c4be008048225a07148382a0080b8b00e03070541a008
  | 8, 1, 4 => 0x4820060e0a9c830008ad0e41007018381a008048200e03072301a00800024100306878300070b8b00edc018382a0080b8200f4d018543c00804822a8030705430008048200e030ad643c008001880e0307054be00704d601007018382a0080482212077b0382a00804820060e0883430008000242007018ac22007048207807018ac22008000e410075b0382a007048200e03158382a288
  | 8, 1, 5 => 0x4c101007018382a008048400e0307055b40080481e7e03090382a0080481db803070346600804820060e0ab80300080007c12081280c1c157048200e03070449e00804820062b0a844300081c8221207018381a008048229a030a878300083385c5807018382a00804d701007018382a008048200e0307036b6008048217807018343c0080007c12080188c1c157048200623070543c008
  | 8, 1, 6 => 0x48200e0315a881c1580b8200e030733c2a008000248807018382a0070401c063e07054be0081c8200e030705502008048200e03158343c00804d602007018382a008048200623072f42a0080b8200e035f0382a0080002596070183924007048214e07018381a0080b8200e030737c2a0080481c060e0a83492008048221207148382a008048400e03072341a0080b8200e03230382a008
  | 8, 1, 7 => 0x48204a36018382a00800024100701bb82a007048200e0306cc43c00804820062b07034300080401c1e0307054be008048200e0307056bc00804820060e678543000804820c132018382a00800024103c0183902007048200e0307035800081c8200e03398381a008048204a03072f42a0080b8400e0307054cc00804840380707054920080b8200e03158381a008ae8e40e030705466008
  | 8, 1, 8 => 0xb8805807018382a008138401007018381a00804822c007018382a0080481e9a0307054660080b8200e0e0a834620080481c060e0a92572008048403807072982a0080481c062b090382200813b2c1007018382a0081c8200e0307056be008048200e150687862008138e45807018382a008048400e03398382a00804820780707034620080f85c100701838981580009c4007018382a007
  | 8, 1, 9 => 0x48400e0307055500080b8200e03158382a05804822c607018382a008048225e0707034620080b8200e030743c2a008048200e030a9443c008048200e03158543c058040f00e03070552e00804b6c10070705462008048201c15068c430008048200e030703680008048207807018ac1c0580b8200e030a8443c0081c8200e03070557e008b105c1007018381a00804842c207018382a008
  | 8, 1, 10 => 0x48200e0e0a93c620083385c10070705462008048b01025018382a0080481db803090382a0089005c1007018382a00813b2c2007018382a0081c8200e030a879b4008048200e031d8382a008ad0e41007018543c008048200e03072f42a28804822c807018382a008048200e030a87a6e0080481c06150687866008048200615088783000804820780701bb82a0081c8200e0307056a0008
  | 8, 1, 11 => 0x49bc100707034620084585c100707054620080007c12080380c1a1e7048206c07018382a288048200e03158f8a20080481c07308e8382a0080481c060e0a8a06600804d941025018382a0081c8221207018543c0080f824100701838220d8048200eb6018381a008000240e03070546605704820060e0a9443000804c681007018343c00804820062b07054300580b8200e03072302a008
  | 8, 1, 12 => 0x48200eb6018ac2a00804bbc1007018381a008048214e07018543c00800024b807018382a007048200e035a8382a0080b9880e0307054be008048800e030705492008048f00e0307054920080007c2e080380c1c0d70b8200e03070343c00804820060e4605430008048206c07018f908158048200e03070368e0080f8241007018382a728048200e0307034280080481db8030a87866008
  | 8, 1, 13 => 0x48200e030a8798000804cf41007018343c008048200e035e8343c0080401c060e26054cc00804840060e46854300080b8200e03158543c008048207836018f81c1580481c071d1f0382a008048200e29070541a0080007c1208018381a1870481c060e0a93c6600804820060e0687830008138200e03071302a0080f8241007018382ae08048207807018ac3c0080f8241007018ac2a118
  | 8, 1, 14 => 0xb8200e030acc43c0080482078070a87862008048400e035a8382a008049707807018382a0080b8200e0307056ce008000241025018382a2870002438070705492007048b01007018382a288048206c07018343c0080481c56120705462008048200e030705522008048200f0b018382a00804820062b0a87830008048200e031f0549e00804822cc0701bb82a0080b8200e03072f41a008
  | 8, 1, 15 => 0x4822123c018ac1c0080b8200e03075a02a0080484010075b0382a008048200615988783000800024100701839f0157b105c1007018543c008000240e12148382a007138401007018543c008000241064018382a0070f8241007018ac1c0d80b8200e03070555e0080005c5807019302a007048200e030705531538048200e030aabc3c00804820060e5e8343000804820ac03070550e008
  | 8, 2, 0 => 0x481d8203158382a0080b8200e03070553c008b50e41007018382a0081c8200e030705402008048424607018382a00800024104b018382a0070009c1007018381a007048400e03070552200804d541007018381a008000241007018382a327048200e030705622008048400e030705572008048206c0307054b4008048200e03980381a00804820060e0aabc30008048200e0307056d2008
  | 8, 2, 1 => 0xb9880e03070541a008048200e030a8782800804822123c07054620080b8200f6b018382a00804820780701839f01580f8241007018382a8780f824100701854221e804bdc10070705462008048200e038b0382a0080481c062b090f82a00804820062b1185422008000200e0f018382a0070482078077b0382a008048404a07018382a008048b01007018343c008138200e030705402008
  | 8, 2, 2 => 0xf8240e03070541a3380f82410030705422188048216c0307054300080009c2007018381a007048200e030a87a900081c8200e0307056d8008048225a07018382ad681c8200e030a8343c0080ba905807018382a0081c8207807018381a0080b8b00f32018382a0080007c2e080380c2a1e70f85c1007018382a1180b8200e03074842a0080b8200eb6018382a008048403807070541a008
  | 8, 2, 3 => 0x1c820060e0a8343000804820783601838fe0080f82634080380c1c0d80481c56290705466008048200edc018382a9880f82410bc0380c2a1e813db42007018382a008138400e0307054020080481e640307034660080019c100701838cc0070b8200e03528382a0080005c0e03070550e0070f824100701839181580007c1208018543c1870481c060e0acc466008048207807148382a008
  | 8, 2, 4 => 0x4585cc407018382a0080481e64031585466008048200e0307034920088f05c1007018382a0080401c060e0a834be0080b8b00e03070557e008049700e0307054b40080b8200e03070563e0081c8225e07018381a00804db81007018382a008048400e0307056000080f8241007018381a1e83385cc407018382a0080b8200e035e8543c00804820062b118381a0081cb6c1007018382a008
  | 8, 2, 5 => 0x48200e03980543c0080401c060e0a97cba008000241007018382a987048200e030a96c3c008048200e0398054e00080401db80307054be0081c9bc1007018381a0080f85c1007018ac1c158048225a07018381a008048221207018382ad680f8241007018ac2a1e8048200e03b78382a0080f824103c0380c560e8048425e07018382a0081c8200e03070549e0080482006bd0a87830008
  | 8, 2, 6 => 0x48200e03398549e008048400e0307034920080009c1007018543c00704840de07018382a0080b8200e03980382a0080f8241003158382a188338200e0307054be008568e41007018381a008138200e03070542200804d541007018543c008048200e03075c42a008048200e03075c01a0081e8200e03070549e0080481c060e0a9c066008048200e03072981a00804b2c0e030705492008
  | 8, 2, 7 => 0x4821bc25018382a0081c81c062b090382a00804880201c038382a0080b8200e0307034e40080005c0e030705580007048200e0307054824f8048200e03069c83c008048200730070543000804822cc07018f81c1580b8b00e03071302a008048200f54018343c008000241007018adc0007000242c07018382a0070b8200e030705648008458200e0307054be00804820062b118382a058
  | 8, 2, 8 => 0x48200e0307056e8008048400e0307054b400800024580701a342a0070009c2007018543c00704820060e069c8300080481e6403090382a008138400e030705422008048225a07018382a05804822e607018382a008048226c07018382a00804822a80307034300081c8207807018543c008000241025018ac1c007048200e03700343c008048200e03b90382a0081385c1007018381a008
  | 8, 2, 9 => 0x4822ee07018382a00804820062b118543c0080f82634080380c2a1e8049881025018382a008048200e03bb0382a0080f82458080380c1c0d8048f02c07018382a0080002410230705462007048200e03158a0220080481e64030a878660080002420070705428007048200e03072081a00804822ea07018382a0080b8200e0f018382a008000241007018ac220570002420075b0382a007
  | 8, 2, 10 => 0x481c063e072f42a3381e8200e03158382a008048200e03158449e008048200e03075e42a0081c8200e0307056f0008048200e030a878920080f85c1007018382a1e8048200e0315a082a008048421207018381a008048200e030a9fc3c008000400e0307054be007000241025070546200704820c003158382a00800024110901a082a0070009c20030705430007138200e03158382a008
  | 8, 2, 11 => 0x48400e03070550200804821a80701a242a00804820060e0a8a022188000200e03070352e0071c822123c018382a0080401c062b230382a008048200f27018382a008048225a07018543c0081cbdc1007018382a0080f8241003070543c188048221207018382a058048200e03070564c008048200f3f018381a0083385c100701838cc0080005c5807018381a00704820060e0aa0030008
  | 8, 2, 12 => 0x49881007018382a288000241007018aca2007048400e030a87892008048200e0307056f4008048400e03398381a008568e41007018543c008048214e3c018382a00804822123c01a082a0080005c1007018ac22007048200e03158382a418138400e03158382a008048200e43070549e0080f8267a080380c2a1e80002634070183924007000244a030705466007048203825018382a008
  | 8, 2, 13 => 0x48207836018381a0081385c1007018543c008048200e030705576008048200e030a878ae008048400e03070557e00804840060e0a86092008000240e03070349200704822cc0701838fe008568e4100307054300080002410070705450317048200e030ab183c00804820780701839b4008000241003158443000704cf40e03070550e00804822c007018381a0080b8200e0e2605462008
  | 8, 2, 14 => 0x48400e030a879b4008049100e03070549e008049881007018343c0080f82458080380c2a1e80f8241025018382a118000240e030705450337048203807018382a288048400e0307056a00080b8200e030a9983c008138200e03070543c0080005c1007018082a00704820060e0ab6830008048200e030a9603c00804820060e0ab1830008048200e03460343c00804db40e030705492008
  | 8, 2, 15 => 0xb8b00e0307054220081c8200e03070545c0080005c10070703462007138423407018382a008048200e030703506008048400e030a878ae008048421207018543c008138e41007018082a008048200e03398543c0080002410070687862007048207807019cc1c0080401c060e83054be008048200e0e0883462008048200e030adec3c008048200e036c0382a0080f8241007018381a728
  | 8, 3, 0 => 0x401c060e0a8452e008000240e03090381a007048200e031583822058048200e2b0a84462008138200e03070545c00804bdc1007018ac22008048200f3f018543c008048200e03072309e008048200f7c018382a008048802004018382a008138400e03070543c0080005c5807018543c0070ba90c407018382a008048200e030703678008048200e43158382a008049a81007018382a288
  | 8, 3, 1 => 0x240e0306878660070b8400e0307054be008048203807018343c008048207807018382ad68048200e031585678008048200e030a87aa6008048200e030a87abc0080482078030705428008048200e0307056fa00804b2c201c038382a008048200e031585506008000200e030a8792e007048200673070543000800024100e068c4300070b8200f3f018382a0081384010070183802008
  | 8, 3, 2 => 0x4820060e0ad4c300080401e640307054be008048200730118382a008048200e0307056fc0080481e9a030a8786600800020060e0a8612e00704820383c01838b6008048204a07018381a0080040c1007018382a007048200e63018382a008048227e0307054300080b8200e0307056a60080481c060e0a9c866008048200e03070541a0580f82410031588c1c15813d741007018382a008
  | 8, 3, 3 => 0x49100e03158382a0080007c12080380c561170005c0e030705492007000240e0307054ec007000e41025018382a007000240e030a87892007048200e0307036d200804820380307054b40080f824112d0380c1c158048217836018382a008048225a0701839020080481c060e0a84492008048200e2b07034620080009c0e030705524007138400e03070545c008048200e031f054e4008
  | 8, 3, 4 => 0x24060e0a86092007c00e41007018382a008048200e0315838a20080401c062b070552e0080b8200e03460543c008048801007018381a0089005c1007018543c0080481e7e77018382a0080040c2007018382a007000241007148381a0070482006231f0382a0080b8200e031583822008000240e03090382a057048200e03075fc1a0080b8b00e03158382a008048207836018543c008
  | 8, 3, 5 => 0xb8200e0e0a844620080481c0612070549e0080bbdc5807018382a008048200e0e0a8c50e008048200e0315af4220080b8200e0307055f800804820068c0a878300080f8241007018382ada80b9880e03071302a008048200e0307036000080481c062b070346600804820062b0704430008048204a031f0382a0080481c060e6785466008048200f82018382a008c085c1007018382a008
  | 8, 3, 6 => 0xb8200e030705678008048802007018381a008048407807018381a0080b8200e0307054ba0080b8200e03070082a00804acc2007018382a0080b8200e030705506008048206c07018ac22008048200e03c20382a00804e0c2007018382a008048200e03158f81a0080005c10070a87862007048204a030705490008b105c5807018382a0080002410030705490007138405807018382a008
  | 8, 3, 7 => 0x48207807018382a05804c68100707034620080481c0615088786600804820060e0aa0c300080b8400e03070541a0080f82410070183904158048200e03070549e0080002410150f0c430007048200e030705450328000240e03090543c0070f85c1007018382a6680481c1c15068c466008000e41007018382a287048201c15088c430008048400e030a8343c0080481c062b0705492008
  | 8, 3, 8 => 0x48200e031f0382b4c8048204a07018543c008048206c07018382a518048200e031f0382a2880009c100701838020070481c062b07054660580f8241007019cc1c15804822cc07018381a00804841b607018382a00804840060e0a834300080005c0e0307054b0007048200e0e06878620080022c1007019302a007000e4100701838020070401c060e26054be00804820060e0acf030008
  | 8, 3, 9 => 0x48200e2b0a87862008048200e030705528008048207807158386200800024201c038381a0070005cc407018381a0078d0200e03070552e0080481c060e4605466008048200e29070549e0080007c2e2c0380c1c1570b8b00e03070543c008048209603070549e008048400e03c20382a0080002410031588c22007048425e07018381a008048200e03076142a00804820380701a242a008
  | 8, 3, 10 => 0x4e0200e031f0382a00804840de07018381a0084585c2007018382a0080481c060e0687866008048200f32018549e0080481ceedc018382a008000e41007018343c0070b8200e2b0705462008048200e0307054223280401c060e0a8792e00804820062b548382a0081c8200e03070441a008000241025018ac22007048400e03070549e0083385c2007018382a008048b01007018ac22008
  | 8, 3, 11 => 0x4a6c1007018382a008000e410030703430007000240e03360382a007048200e030705672008000241007018f82a7070b8b00e03072f42a0080005c1007148382a0070b8200e030703648008048801007018543c0081c8200e03158542200804820560e0a8c4300080009c20070183802007000241007148543c007048200e031f2302a008048200e03070570c0080007c1207018381a337
  | 8, 3, 12 => 0x48200ef6158382a008000241007018ad00007048200e03772f42a0080481c060e5e834660080481c060e0a878920087485c1007018382a008048221225018382a008000200e0307034be00700024102907054300070b8200e031f0381a008138200e0307054cc00804c680e030705492008000241007018382a7c7048200e03158382aae80481c062b0a87866008048200e031f0343c008
  | 8, 3, 13 => 0x48200e03070d42a00804bdc1007018382aae8048802007018543c008048407807018543c008048206c0701bb82a008000241007018ac501170b8200e03158f82a0080f824100701a302a1e80481c0615988786600804820063e07034300080ba900e031f0382a008048225e07018543c0080481c5612148382a0080f8241007018ac1c118048207807018ac7c008048200e03c38382a008
  | 8, 3, 14 => 0x241056018382a00704c6810070a87862008048227e03118382a00804a901007018381a0080b8200e030a87a3e008048b01007070346200804820062b1f05430008048200e030705658008048209603158382a008c40e41007018382a00800024100707054aa0070009c5807018382a0070481e6403158482a0080b8802007018382a0081c8200e03158381a0080481c060e0aabc66008
  | 8, 3, 15 => 0x7c1207018481c1570481c0612070543c00800024201c038543c0070005cc407018543c0070b8200e03070556e008048401025018382a008160200e03070552e008048221207018382a28804840380707054220080b9880e0307054220080b8200e0e0a8786200804b2c1007018381a00804822cc07018543c0080488020030705430008048200e031f0397a518049bc1007018543c008
  | 8, 4, 0 => 0x458200e03071302a0080482006a9072f42a0081385c100701838020080007c1207018543c337048200e0346055b400804842123c018382a0080f8240e0307054223380481d6c030705466008048200f89018381a00804841ee07018382a0084585c1007019302a00804c681007018382aae8048200f3f01b3c2a0081c8200e03070550e00804bdc1007148382a008048201c150f0c430008
  | 8, 4, 1 => 0x48b00e0307054920080481c0612072f42a008048200e0306879b4008001b41007018382a007000e410030a87830007048200e03630343c00804820062b11838220080b8200e03074182a0080f82410250380c1c1581c81c060e0a834660081c820060e0a8443000804b2c2007018381a008048200e030705560008048214e0701a982a008048200e03c50382a008048200e030a878b4008
  | 8, 4, 2 => 0x48401007018382a288048200e0307034dc00804820060e630343000804c681007148382a0081c8200e03070343c008048200e0307037180080481c06bd0a87866008048200e030705716008048200623070541a00804820383c018381a008048221207018343c008000241007018ad04007000200e030a878be0071cc681007018381a0080b8200e031f0543c0080401c060e0a844be008
  | 8, 4, 3 => 0xf8240e03158382a33804822120307054b40080b8200e0307034be008048231a07018382a008001b42007018382a0071c8200e03158543c008048200e030aa043c0081c8207807018ac1c00804821b803118382a008048400e03070556000804822ea07018543c0080484038070705524008048403807158382a0080b9880e03158382a008048200e031f8382a00804820063e0a87830008
  | 8, 4, 4 => 0xf824112f0380c1c15804b2c1007018543c008048400e0307034dc0080005c4007018382a0070481c073007054660081c820062b0705430008048228207018381a008048200e0e069c862008048200e03070571e008048207807018ad04008048204adc018382a008048200e03398343c00804a901007018543c008048200e03070571c0080f8241007018382b008048b010070a87862008
  | 8, 4, 5 => 0xf824de080380c1c158048200e030705686008048200e037c8382a0080f82410070183b261580b8b00e0307054cc008048232407018382a0080481c060e069c866008048200e030aafc3c008048200e030a87b22008048b01007018382aae8ae8e41007018381a0081385c5807018382a0080b8200f90018382a008048401007018343c00804820067307034300080401c062b07054be008
  | 8, 4, 6 => 0x241023148382a0070481cef32018382a008048200e43018382a008b10200e0307054be008048200edc018382a2880bb2c2007018382a008048200f4d018381a00804820780701879b4008048200e030a87986008048200e031f034e400804b2c2007018543c008048200e03070572a008048200e030a87aa00081c8200e0307057280080482056230705462008000241025018382a007
  | 8, 4, 7 => 0x4b1c1007018382a008048b01007148382a00804b2c20030705430008000241003070551e007048225a070705462008048200e030a87976008049881007018ac2200804820383c018543c0080005cde07018382a007048200e030a87b2e0081cc681007018543c008cb0e41007018382a008048403807070543c0081c8b01007018381a0080b9880e03070543c0080b8200e030a879b4008
  | 8, 4, 8 => 0x241007018381a05704820062b118f82a0081c820060e0a87830008048200e03070573000804db42007018381a008048200e03290382a0084e0200e030705506008002ac1007018382a007048200e030a8449e0080f8241007018382a5a8000242025018382a007048207825018382a00800024100715844620070f8240e03070543c3380482006150f36830008048200f4d018ac2a008
  | 8, 4, 9 => 0x48203807018ac220080b8200edc018381a008048200f99018382a0080f82411090380c1c0d8048228207018543c0080007c1007018382a5f7048200e0e0ab68620080401c060e0a878be008048200edc018343c008000241007018f908157048200e030703698008048200e03070a01a008048204a07018382a288000241007018382a287048200ee4158382a0080b8200e030a878be008
  | 8, 4, 10 => 0xb8400e03071302a008048400e03070573600804821b8030703430008048200e03070349e0083385c1007018381a008558207807018382a008048200e031585450008568e40e0307054660088f09c1007018382a00804acc2007018381a008040f12007018382a0080b8b00e03070550e008048233407018382a008000240e0315844660078f0e41007018382a00804820c807018382a008
  | 8, 4, 11 => 0x242007018382a287048207807018382a2884585c1007018381a0080401c060e5e854be008048200e03076741a008048209607018382a0080b8200e0e0a99862008048200e03070558a008048200e03ce0382a0080f8241007018382a8180482078030705600008048200e030a87afa008ae8e41007018543c008002701007018382a00704bdc1007720382a0080481c062b8e8382a008
  | 8, 4, 12 => 0x5d4807018382a0070b8200f4d018382a0080005c580707054620071c8b01007018543c008048217836018543c00800024103c01838b60078f09c2007018382a008048200e03158382ad68048200e73070546200800024100701a881c157ae8e4100307054300080401c062b098382a0080401c060e0aa58be008048200e03070373c0080f8241007019cc1c0d8048206c07018382ac68
  | 8, 4, 13 => 0x242007018343c007048207807018343c008048229a0307054300080481c062b090381a008048400e03070441a008138e41007018381a008080200e03070545c008048200e03070549e05804c681007720382a008048200e0307057400080f8241007018382abf8048200e030705482008048217807018381a008138401007018082a008048400e03070573e0081c8200e0307034e4008
  | 8, 4, 14 => 0x48200e030705422058000241007018397a51700024201c1e0382a007048200e2b148542200804db42007018543c008048200e030705746008048207836018ac1c0080b8200e030a8343c0080f8241007018382b5080005c2007018381a0070b8200e030705744008048200f82018543c008048200e0307056628380b8200fa1018382a008000240e0e068c46600704821a80701838b6008
  | 8, 4, 15 => 0x482006150687830008048226c25018382a008000241173018382a007a90e41007018382a0080005c1007018382a0570002420030703430007048200e030a87a98008048200e03158381a008048200e030a8a03c0080b8800f32018382a008048200e03076902a008048400e031585422008000241007018543c0570005c0e03070557e0070481e7e0307054660080f8241007018543cda8
  | 8, 5, 0 => 0x2410030705430057048200edc01a242a00804841a81c038382a008558200e0307054b4008048226403118382a00804b741007018382a0080b8200edc018543c008048225e07018343c0080481c060e0ad4c660081c820062b118382a0080401c063e0737c2a0080b8200e0307054500080f82411090380c2a1e80001c060e0a8cd2e00704820060e0a8449000804b6c1007018543c008
  | 8, 5, 1 => 0x4821b8030a87830008048200e030703662008048200e030a8789e0083385c1007018543c008048207807018389e0080481c062b07054ec00804820060e0a8a030008
  | 9, 0, 0 => 0x56872080380c1c1500400012080380c1c8c0a802000000482006150f06000e000481c060e0a83466008000241003070542218004024101c0380c1c15068024122c0401c060e0aafc01200048200e0307054a2008000241007018ac1c1502c00012080380c1c8d0a802000000b8200e030a87800e000b8200e030705422008000241007018382a8700400012080380c2a110f002000090401c1c15068c401009520b01007018382a009
  | 9, 0, 1 => 0x241007018397a0d0040002e080380c560e0a802012088481c063e0705401200048200e03158543c00800024103c0380c560e0040241007018ac1c1508802400090429c0e030705401000048400e03072342a0080482282360380c1c1500480012076e00c1c1519802000000f8241007018381ae00048200e03070343c008048200e03158382a4f00480072088481c060e0a802000098d0200e030703401000048217807018543c008
  | 9, 0, 2 => 0x241007018382a1400402410360380c1c15a6002400000f8241007018543ce000f8241007018382a1180002410075b00c1c15004000131a0401c06150f00200009160200e030703401009044b61207018382a009005882e080380c1c150040004e100401c060e0a802000090401c060e0aabc0100004820780707054620080002410360380c1c0d00400012080380c2b310f002000090400c560e0a86001000048200e030705580008
  | 9, 0, 3 => 0x48200e03158382a1e0048001208018397a150c0020131a0401c062b0705401200048206c07018543c008048206c07018382a110048241007018f81c1506802400170401c060e5e8540100004cf41007018543c00800024100701af42a1e0040241007018397a1508802400000f82410030705430e0004820060e0a87830008000e41007018382a0d004000001f0b8200e0307055c00170401c060e0a878010097b8200e03158382a009
  | 9, 0, 4 => 0x48206c07018ac1c1500482410a703cc8060e0a802400090401c060e069c801000048200f54018381a0080002458080380c2a1e00400012081280c1c1508802012a4310200e030705401209160200e030705422009048200e03158397a1500480000270401c060e0a801c12f78d0200e03070540120004d541007018382a00800024100701cc01c1500400012080380c1c152d802012080380c7c0e0aa0c012000f8241007018ac1c158
  | 9, 0, 5 => 0x48200e03072f42a7000482634080380c1cbd0a8024122c0401c062b0705401209044240e03070541a009000241007018382a4900400012080380c1c1514046000090401c060e0a9fc010000f8241007018382a1e80002410031588c1c15004024103c0380c7c0e0a802400090401c060e0aa00010000f82634080380c1c15804c681007018382a1e00480012079900c1c151980200000138400e030705400e001c8207807018382a008
  | 9, 0, 6 => 0x48200f3f6e00c1c150048004e170401c060e0a802012100401c060e0a83401209044b47807018382a009000241007018382ada00400012080380c1c1563002012081b01c060e0a87801200048400e030705492008002b472080380c1c15004025ee2c0401c060e0a802400090401c060eb805401000048200e03072982a0080000012080380c56110038241007018397a150f002412088481db8030705401200048225a07018382a008
  | 9, 0, 7 => 0x1007018382a97003824103c0380c1c820a8024122c0401c060e5e85401200048200f3f018382a008048221207018382b0000480000171601c060e0a801c0009084240e030705401000048200e03398382a008000001208038381a3100380012620401c060e068020001f048b01007018382b0090401db80307056a6009048b01007018382a1e00480012080380c1c820a802000170401c060e0a99801000048200e0307054b0008
  | 9, 0, 8 => 0x2e08038382a3100380012080380c1c154180200000048200e150f0c400e00048200e0e0a8446200800024c4080380c2a1e004024c4080380c1c1508802400090401c068c0a87801000048207836018382a008000241007018ac1c1100400000090380c1c1524801c1220080200e030705401209520200e031f0382a009048200edc018382a0d00480000090380c1c0d19801c0009040700e030703401000048200e0307056a6008
  | 9, 0, 9 => 0x72080380c1c0d0038001208038ac1c1518802012088481e64030705401209045040e031f0382a009049881007018ac1c1500480012081281c060e0a802012088481c060e0aa0401209040f00edc018382a009000001207018543c3300380012080e01c06150f002000090380c1c15088cc01009040700e03070542200900000120807054621800380012100380c1c1506802012081e01c060e0a83401200048200e030705678008
  | 9, 0, 10 => 0x24de080380c1c15004000131a0401c1c1518802000090401c060ec985401009310200e03070543c00904b2c20080380c1c1500480012200801c060e0a80200009080f00e030705401000048225e07018382a008000241007018ac7c1500402410079fcc8060e0a802400090401c060e0ac00010000481c062b0705466008000241007018f81c0d004024101c0380c560e0a802412081b01c060e4205401200048801007018382a008
  | 9, 0, 11 => 0x48200e031f0382a1100480012080380c1cc6068020122c0401c060e0aa1c01209045987807018382a009000241007018382a5a004000001f0481c060e0a8cdc00090380c1c150f0cc01009040700e03070543c009048200f32018382a0d00480000390401c06150f001c00390401c060e0a84401009045061207018382a0090000012100e01c1c1500380000173101c060e0a801c0009045980e030705401000048200e0e0a87862008
  | 9, 0, 12 => 0x241007019cc1c0d00400012a40401c060e0a80200009160200e0e0a8c4010001c8200e03158382a008000241007018382a81004024100701cc0560e0a802412081e01c060e0a9680120004820063e0705430008048200e03072f42aaf004825960803b70060e0a802400090380c1cbd0a8cc01000048221207018381a008000001007018382a5f0038002e080380c7c0e0a802000090401c063e0a87801000000e410030705430007
  | 9, 0, 13 => 0x48225a07018ac1c1500480072080380c1c150f002000090407078030705401000048221207018543c00804d5634080380c1c15004800731a0401c060e0a802012088481c060e0a84401200048200e030a879b40080002596100380c1c1500400012080380c1c15a8002012200401e64030705401209040f00f32018382a009000241007018382abf00400012100401c060e06802012080380c563e070540120004b2c1007018382a008
  | 9, 0, 14 => 0x48401007018ac1c1500482410079f80c560e0a80240039160200e030705401000048200f4d018382a0080057472080380c1c1500402411090380c560e0a80240009080200e030a87801009080200e0307054220090002411410380c1c15004026aa080380c1cbd0a802400090401db80307034010090401c0730072f42a0090005c1007018382a5f0040241007018f81c150f002412086a0700e0307054012098d0200e031f0382a009
  | 9, 0, 15 => 0x7c12088481c060e0ac02411090380c1c150f002400090401db8030a8780100004b6c1007018382a008000241003070541a1800400012080380c1c15a6002000090401c060e0a8a0010090401db8030705422009048200e03070543cda004800136d0801c060e0a802000170401c060e0a83401009160200e031f0382a009048206c07018382a7f00480012080380c2a0d0f00200000048400e030703400e00048207807018381a008
  | 9, 1, 0 => 0x242007018382a11004024103c0380c1c1508802400271c8200e030705401000048217807018382a008048401007018382a1e00482410076e00c560e0a802412081281c060e0a844012090401c062b070541a009048221207018397a15004800126f0401c060e068020008b0b8200e03070540100004821b8030705430008000241007018382a4f004000ce170401c060e0a802000170401db8030705401000048225e07018381a008
  | 9, 1, 1 => 0x4c6810076e00c1c150048001208848f0060e0a802000090401c5629070540100004bdc1007018382a0080002410079900c1c0d00400012080380c1c15988020001f048200e03070541b0090401c060e0a8343c009000241007018382a9200400000090800c1c150c001c00000b8400e030705400e00000240e0e0a8c466007048214e1c0380c1c1500480000090801c06150f001c0009040f00e030a878010000481c062b090382a008
  | 9, 1, 2 => 0x242007018382a1e004024103c0380c1c150f002400099e8200e030705401000048423407018382a008048b01007018382a0d004826aa620401c060e0a802412080380c7c0e0a94401200048200e0307054e0008048203807018382a1400482410360380c1c1506802412080380c1cbd0a83401200048200f32018ac2a008000242007018382a9200402410076e00c1c150f002400090801c062b0705401009040f00e03158382a009
  | 9, 1, 3 => 0x488058080380c1c1500482411660380c1cbd0a802412086a01db80307054012090401e6403158382a0090000012081280c1c1500380012081b01c063e07056000090380c7c0e0a8cc01000048200e031f0397a158000241132018382a18004024103c0380c1cbd0a802400001c81c060e0a8cc00e09040700e0307054b60090005c10079900c1c15004024580803b70060e0a802400090401e64030a878010000f824103c0380c1c158
  | 9, 1, 4 => 0x241007018382a72004025971a0401c060e0a80240000048200e030687800e00048200f54018382a00800024100701838220d00402410d41e01c060e0a8024131a0401e640307054012090429e1207018382a009000241109038382a31004024101c0380c1ca60a80240009043500e030705401000000241007018382a28704822cc360380c1c150048002e080380c1c4c0a802012080380c1c15069c801200048405807018382a008
  | 9, 1, 5 => 0x9160200f32018382a009049881007018382a0d00480012080380c560e06802000090401c060e6785401000048200e03072102a008048200e03070545011004824100701cc07c0e0a8024000004820060e0686000e00048200e0307055c0008000241007018ac2a11004000120803d3406150f0020120803b70060e67854012000005c1007018381a007
  | 10, 0, 0 => 0x241007018543c007048200e030705422008000241007018381a007048200f32018382a008000242007018382a007048207807018382a008048200edc018382a008048200e03070541a008048401007018382a008048221207018382a008048200e031f0382a008000e41007018382a007000240e030705466007048203807018382a0080002410070705462007049881007018382a008
  | 10, 0, 1 => 0x48b01007018382a008048206c07018382a008048200e03072f42a0080007c12080380c1c157048200e03070543c00804c681007018382a008048200e03158382a00800024100307054300070005c1007018382a007
  | 11, 0, 0 => 0x241007018382a007
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 49
  | 6 => 58
  | 7 => 67
  | 8 => 76
  | 9 => 85
  | 10 => 76
  | 11 => 67
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 128 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 9 0) :: stateWires n (ids >>> 9)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf23c8f23ff803d24fe90f493ff40ff7fdff71fe3ff6efbb6fdbb1fd1ffffffffffffc208210408200080f2388f23fd803d24de90f493ff40cd334cd324e673c2c9e2cf0b25f3abaaeabafc5e2bb187d9aec6fcee54d5354de3bdd4df7c6f537de33fffffffffffffc208210408200080
  | 0, 1 => 0xcd334cd324e673c2c9e2cf0b25f3abaaeabafc5e2bb187d9aec6fceeab2acab21c422b208390ac821cc0ffffffffffffc299254d0a64e0aef2bcaf2bff9c3db5fed9f6d7ff6e00802008e01c009104490244e02efffff00092113fffffff00009008ffc00ffc4908bfff1000fffc4a04
  | 0, 2 => 0xfffffffcdb19bffffffffffcda0cf6f10f6f6dacfdffd8e2f7ff6f7754d5354de3bdd4df7c6f537de33f00c0300c00198019000d0064000cfffffcd3b6f77fffffffcf0bb5fbffc00ffc4908bfff1000fffc4a0400802008e01c009104490244e02efff34fff6deeffffd9e2ffff6ff7
  | 0, 3 => 0x3df7defbf7dfff7f5455154503a1d44e782651390311ffeaeffefd5ebfff97d9fffefeeeff3fcff3ffe67fe6fff2ff9bfff3ab2acab21c422b208390ac821cc0abaaeab9d8b86bb187d9aec5d91df23c8f23ff803d24fe90f493ff400dc370dc007fc2db016f0b6c00bf
  | 0, 4 => 0xfffffffffffffffffffffffffffff2388f237d803d24da90f4937f40f2bcaf2bff9c3db5fed9f6d7ff6effffffffffffc299254d0a64e0aef23c8f23ff803d24fe90f493ff4054d5354de3bdd4df7c6f537de33ff23c8f23ff803d24fe90f493ff40fffbeffffdfeffffdffbffffffff
  | 0, 5 => 0xf23c8f231f803d24fa90f4931f400000000000000000000000000000f23c8f23ff803d24fe90f493ff40ffeaeffefd5ebfff97d9fffefeeeffffffffffffffffffffffffffffabaaeabafc5e2bb187d9aec6fceecd334cd324e673c2c9e2cf0b25f3ffffffffffffc299254d0a64e0ae
  | 0, 6 => 0xaba65aba6e4f2bb1a1c4aec66ce6ffffffffffffff2cff94fcb3ffc0f6fdbf6fffbde9b9a6dda6e6fc6eabaaeabafc5e2bb187d9aec6fcee003ff003b6f74000efff0003b5fb0000000000003d66dab2f59b1f5132ccb32cdb198c3d361d30f4da0cf2388f23fd803d24de90f493ff40
  | 0, 7 => 0xffffffffffffff2cff94fcb3ffc0ffffffffffffebb9a7ddaee6fceefffff00092113fffffff00009008f6fdbf6fffbdfdfffefff7ffff7fff3fcff3ffe67fe6fff2ff9bfff3fffffffcdb19bfffb7ddfffcda0cfffffcd3b6f77fffffffcf0bb5fbf2bcaf2bff9c3db5fed9f6d7ff6e
  | 0, 8 => 0xffffffffffffebb9a7ddaee6fceefffffffcdb19bffffffffffcda0cf6fdbf6fffbdfdfffefff7ffff7fffc00ffc4908bfff1000fffc4a04cd334cd324e673c2c9e2cf0b25f354d5354de3bdd4df7c6f537de33fffffffffffffc20821040820008054d5354ec75b94df7c6f537ec6cc
  | 0, 9 => 0x5455154503a1d44e782651390311ff7fdff71fe3c208210408200080abaaeab8d8182bb187d9aec4d80cf23c8f23ff803d24fe90f493ff40545515462747944e7826513a26e2000cb00092110000261d000090080d4350d40063c24a012609280091
  | 0, 10 => 0x5451054501a0d44e582251390311f23d9f23ffa17d24feb6f493ff5132ccb32cdb198c3d361d30f4da0cffffffffffffc20821040820008054d9854d71acd4df5a72537d7337ffffffffffffffffffffffffffff54d5354de3bdc099244d0264e02effffffffffffffffffffffffffff
  | 0, 11 => 0x324e640000000000325f3abaaeabbfcfe6bb187d9aec7fdff00000002244600000000000224e2ffc24ffc494abfff1100fffc4a8454150541e3a454c67c625319e3330902409000420200010008000080ffffffffffffffffffffffffffff54d5354de3bdd4df3004537c4204
  | 0, 12 => 0xfffffffdfbbdfffffffffffdfb3f54d5354cc31994df7c6f537cc20cfff34fff6deeffffd9e2ffff6ff7f6fdbf6fffbdfdbdfeddf6f7ff6ecd375cd326e773c2e9e6cf0b25f3ffffffffffffffff3104fffc4a8432ccb32cdb198c3d361d30f4da0cf23c8f23ff803d24fe90f493ff40
  | 0, 13 => 0xffeacffe5d4abfff9390fffe5ec4ab224ab20c422b208180ac820cc0fffffabafe5f3fffffffaec6fceefff34fff6deeffffd9e2ffff6ff7fffffffcdb19bffffffffffcda0cffffffffffffffff354dfffceaaefffffffeff5f82082104082000800000000000003df7defbf7defe6e
  | 0, 14 => 0xffc00ffc4908bfff1000fffc4a04003ff003b6f74000efff0003b5fbffc00ffc4908bfff1022fffc4a15ffc00ffc4908bfff1000fffc4a04abaaeabafc5e2bb187d9aec6fceeab2acab21c422b208390ac821cc0000cb00092110000261d00009008abaaeabafc5e029105490a44e0ae
  | 0, 15 => 0x54d5354de3bdd40c7c045031e300fffffffcdb19bffffffffffddb1d0902409000420242012209080091ffffffffffffd2db6d6f4b6de1bf0dc370dc007fc2db016f0b6c00bfffc00ffc4908bfff1000fffc4a040000000000001446582251190311ffc00ffe6d4ebfff1000fffe6ee6
  | 1, 0 => 0x15100102a14000682600010111abaaeabbfcfe6bb187d9aec7fdfff23c9f23ff813d24fe94f493ff40abaaeabafc5e2b208790ac82fcc00000000000001446582251190311a2a8aa2afc1c29b186d9a6c6fc6e50942509e39c14957c495255e32e44912449e0bc50d34c6b434de13f
  | 1, 1 => 0xdc370dc007fc2db016f0b6c00bffff36fffedfeffffddebffffefffaba24aba6c4e2bb181c0aec66ce654d5354de3bdd4df7c6f537de33ffffffffeff5fbffffffffffefeee54d5354de3bdd4df7c6f537de33fabaaeabafc5e2bb187d9aec6fceefffff00092113fffffff00009008
  | 1, 2 => 0x32c49088000000030f44a04ffffffffffffc2082104082325f3ffffffffffffc208231408201080ffffffffffffc208692608210191f23c8f23ff803d24fe90f493ff4054d1054d61acd4df5862537d63370008800010000000021000001000f6fdbc43b6b57dfffeffc70bb57b
  | 1, 3 => 0x5455154503a1d44e78265139031100000002044200000000000204c05455154503a1d44e782651390311fffff00092113fffffff51199319ffe26ffeed5ebfff95c9fffeeeeeffffffffffffc208210408200080ffffffffffffc208271d08209088ffffffffffffca28231428a01880
  | 1, 4 => 0xffbfeffbfffe7ff7fffbffdfffffab2acab2fc462ba087d0ae82fce2fffffffdfbbdfffffffffffdfb3fffffffffffffffffb7ddfffefeeecd334dd725e6f3c2c9e2df3b27f30000000000003df7defbf7dfff7fffffffffffffc208210428a00880ffffffffffffc208210408200080
  | 1, 5 => 0x29208290a4821c40ffffffffffffc208210408200080fffffddff7ffffffffffdf7ff7ffab2acab21c422b208390ac821cc0fffff09092533fffffff08009088cd3becd3b4f673c2cffbcf0bb5fbf23c8f23ff803d24fe90f493ff4054d1254de1bcd4df5c6b537de33f
  | 1, 6 => 0x5455154727e7d44e7826513b27f3cdb36cdbe4fe73d3cdebcf4fe5fffffbeffffdfeffffdffbffffffffabaaeabafc5e2bb187d9aec6fceefffbcfff7deeffffdbf2ffff7ff7fffff00092113fffffff00009008fffffcd3b6f77fffffffcf0bb5fb0004100002010000200400000000
  | 1, 7 => 0x54c0254ce11c94df1449537ce22efffffffeff5fbffffffffffefeeeffffffffffffd6df7d6f5b7de3bff67d9f67ffa1fd6efeb6f5bbff515455154503a1d40c780450310300cd334cd324e673c2c9e2cf0b25f30004300082110000240d00008008ffffffffffffc208210408200080
  | 1, 8 => 0xffc00ffc4908bfff9290fffe5e44ffffffffffffeb28a394aca21cc0ab2acab21c422b208390ac821cc0ff7fdff71fe3c2082104082000805455154503a1d44e300451380200fffff00092113fffffff01089019fff34fff6deeffffd9e2ffff6ff70000000000000000cefb0003b57b
  | 1, 9 => 0x89a2689ae45e239185c98e46e4eecd334cd324e673c2c9e2cf0b25f3fffff00092113fffffff000090080000032c49088000000030f44a04fff77fffeffffffffdefffffeffffffff00092113fffffff00009008cd334cd324e673c2c9e2cf0b25f3fffffffcdb19bffffffffffcda0c
  | 1, 10 => 0x3ff003b6f74000efff0003b5fbffffffffffffc208210408200080fffff54593b1ffffffff51399319ffffffffffffffffffffffffffffcd334cd324e673c2c9e2cf0b25f30000000324e654465822511b27f3f23c8f23ff803d24feb2f493ff51fffff00092113fffffff00009008
  | 1, 11 => 0xfffffffcdb19abb9a7ddaee4d80cffbfeffbfffe7ff7fffbffdfffffffc88ffc5908bfff1210fffc5a04ddf77ddfe7fff7dffdefdf7fe7ffffc02ffce91cbfff1449fffcea2e5455154503a1d44e7826513903110dc370dc007fc2db016f0b6c00bfffffffffffffffbdffddfef7ffee
  | 1, 12 => 0xfff34fff6deeffffd9e2ffff6ff7abaaeabafc5e2bb187d9aec6fceef23c8f23ffa47d24fe90f493ff73cd334cd324e673c2c9e2cf0b25f3ffffffffffffc208210408210191abaaeabafc5e2bb187d9aec6fcee32c0032c49088c3d100030f44a04ff7fdff71fe3ff6efbb6fdbb1fd1
  | 1, 13 => 0xffeacffe5d4abfff9390fffe5ec4abaaeabafc5e2bb187d9aec6fceeddf36ddfe5fef7dfddebdf7fe7fffffff00092113fffffff00019119f23c8f23ff803d24fe90f493ff400000000000003df7defbf7dfff7ffffffffffffffffffffffffffffff23c8f231f803d24fa90f4931f40
  | 1, 14 => 0xffffffffffffffffffffffffffffcd334cd324e673c2c9e2cf0b25f3ffffffffffffc2082104082121b30000054501a0c000000051390311fffff00092113fffffff000090080000000000002d249290b4921e40cd377cd3a6f773c2edefcf0ba5fb0000032c49088000000030f44a04
  | 1, 15 => 0xffeaeffefd5e96df15495b7ce2aeffc00ffc4908bfff1000fffc4a04cd3ffcd3b6f773c2efffcf0bb5fb0000000100a04000000000010111fffffcd3b6f77fffffffcf0bb5fb5455154503a1d44e782651390311ffbfeffbfffe7ff7fffbffdfffffffffffffffffebb9a7ddaee6fcee
  | 2, 0 => 0xf23cbf23ff913d24fe9df493ff4854d5354fe7ffd4df7c6f537fe7ff0000000120a44000000000012133ffeaeffefd5ebfff1549fffceaaefffff54df3bdffffffff537df33ff23c8f23ff803d24fe90f493ff40f23c8f23ffa07d24fe90f493ff51044110440021c04a002601280011
  | 2, 1 => 0xabaaeabafc5e2bb187d9aec4d88cfffffffcdb5bbffffffffffcda8c00000ab20c4200000000ac820cc0ffc00ffd49a8ffff1000fffd4b15ddb76ddbe7fe77d7fdebdf5fe7fffffffffcdb19bffffffffffcda0cfbbeefbbffde3fb5ffd9fed7ffee0dc360dc007ec2db016b0b6c00bf
  | 2, 2 => 0xffc00ffc4908bfff1000fffc4a04ffffffffffffffffb7ddfffefeee0942509400438208010408200080ffffffffffffc208210408200080003ff003b6f74000efff0003b5fbffc00ffc4908bfff1000fffc4a0400000000000000004822000101110000000324e640000000000325f3
  | 2, 3 => 0x545515440301944e782651380200ffffffffffffffffffffffffffffffc00ffc4908bfff1000fffc4a04fffffab29e533fffffffac829cc8ffc00ffd69acffff1000fffd6b37ffd53ffdebbdffff7c6ffffdeb3fffeaeffcf91cbfff97d9fffcfa2e000cb00092110000261d00009008
  | 2, 4 => 0xdde26ddee55eb7df95c9df7ee6eeffffffffffffd6df354d5b7ce2ae0000000324e640000000000224e2ab2acab018002b208390ac801800f6fd8f6fffacfdfffef2f7ffff7732ccb32cdb198c3d361d30f4da0cabaaeab8f81c2bb187d9aec4f82efffffffddbb9fffffffffffddb1d
  | 2, 5 => 0xfb3ecfb3ffc23f24ff90fc93ffc0ffffffffffffffffffffffffffffffffffffffffffffffffffffffffab2acab21c422b208390ac821cc00000000000003df7defbf7dfff7ff23c8f23ff803d24fe90f493ff400000000324e640000000000325f30dc370dc007fc2db016f0b6c00bf
  | 2, 6 => 0x5415054103a05446782251190311ffffffffffffffbdffddfef7ffeeffffffffffffffffffffffffffffffffffffffffc24a212609280091f23c8f23ff803d66feb2f59bff51efbbeefbfcfe7bf3cffbefcffdffffffffffffffd64e792659390391ffffffffffffffffffffffffffff
  | 2, 7 => 0xffffffffffffffffffffffffffffffffffffffffd6df7d6f5b7cc28cffd51ffd4ba9ffff7826fffd4b15104411040301840c300410300200abeafabefc5fabb987ddaee6fceefffffffffffffffffffffffdfbbf5455154503a1d44e782651390311ffffffffffffebb9254daee4e8ae
  | 2, 8 => 0xab2acab21c422b208390ac821cc054d53541e3b554df7c6f5319e33b0000000000000000000000000000ab2acab2fc422b208790ac82fcc0ab2acab21c422b208390ac821cc0fffffffffffff3dbedefcf6fe5ffffffffffffffffbdffddfef7ffeeffffffffffffeb28a394aca21cc0
  | 2, 9 => 0xffd51ffd4ba9ffff7826fffd4b1554d5154d43a9d4df7826537d4315dd775dd727e7f7cef9e6df3b27f300000000000000d3006b034c003fffffffffffffffffffffffffffffddf77ddcc319b7dffdefdf7cc20c0008a000901000000619000090085455154503a1d44e782651390311
  | 2, 10 => 0xd9b66d9be7de3795fdc9de57e7ee54d5354de3bdd4df7c6f537de33fffffffffffffffff7d6ffffdebbfef3bcef33ce67be2cbf2ef8b3df32208822018000820021020801800fffffef3bef77fffffffef8bbdfbfffffffffffffffffffffffefeee002ac002144200008390000214c0
  | 2, 11 => 0x22008000000000020800800ffffffffffffd64e792659390391fffffefbfeff7fffffffefcffdffffffffffffffffffffffffffffffabaaeabafc5e2b208390ac821cc0fffffff3fff77fffffffff9bfffb54551545e3a1d44e7c265139e311ffffffffffffffffffffffffffff
  | 2, 12 => 0xfffffffcdb1996df7d6f5b7cc20cfffffffffffffffffffffffffffffffcafffff9cbffffed9ffffff6efffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffcda8cfbbecfbbffce3fb5ffd0fed7ffe6fb3ecfb3ffc23f24ff90fc93ffc0
  | 2, 13 => 0xabaaeabafc5e2bb187d9aec6fceeffc00ffc4908bfff5822fffd4b15ffffcfffffeefffffff2fffffff754d53449e2bd54df7c6f434de13fefbbeefbfcfe7bf3cffbefcffdffffffffffffffffffffffffffffffab2acab21c422b208390ac821cc0ffffffffffffebb9a7ddaee4d88c
  | 2, 14 => 0xf23c8f23ff803d24fe90f493ff40abaaeabafc5e2bf387fbafcefcfff67d9f67ffa1fd6efeb6f5bbff51ffffffffffffc208210408200080f6bdaf6bffbc7df7fefbf7dfff7fffffffffffffffffffffffffffff54d5354de3bdd4df7c6f537de33fabaaeabafc5e2bb10100aec44884
  | 2, 15 => 0xab2acab23c462ba083d0ae823ce200000000000000000000000000005455154503a1d44e782651390311cd334cd324e673c2c9e2cf0b25f35455154523a5d4ce786653392333fbbeefbbffde16957d495a55e3ae54d5354de3bdd4df7c6f537de33f0000000c00088000000000640004
  | 3, 0 => 0xffffffffffffffff7d6ffffdebbf000000000000000000000000000054d5354de3bdd4df7c6f537de33ffff77fffeffffffffdefffffefffffffeffffffefffffffbffffffffdd775dd727e7f7cef9e6df3b27f3fffffffcfb1dbffffffffffcfa2efffffcdbf6ff7fffffffcf4ff5ff
  | 3, 1 => 0xffffffffffffd69d7d4d5a75e3ae0040100400018008000400200000f23c8f23ff803d24fe90f493ff40ab2acab21c422b208390ac821cc00000000000000000000000000000abaaeabafc5e2bb187d9aec6fceeef3bcef33ce67be2cbf2ef8b3df3ffffffffffffffffffffffffffff
  | 3, 2 => 0x5455154503a1d44e782651390311fffffffbffff7fffffffffdfffff00000000000000000000000000000000010401008000000010300200ab802ab8e81c2bb10449aec4e82efbbeefbbffde3fb5ffd9fed7ffee54d5354de3bdd44e782651390311efbbeef8d8183bf3cffbefccd80c
  | 3, 3 => 0x54d5054de3acd4df7c62537de337ab2acab21c422b200100ac800880abaacaba5c4a2bb18390aec65cc4abaaeabafc5e2bb187d9aec6fcee0000300000110000000d00000008fbbeefbbffde3fb5ffd9fed7ffeecd735cd724e7f3cac9e6cf2b25f30000000000000042002201080011
  | 3, 4 => 0x54d5354de3bdd4df7c6f537de33f00000000000000008290000214400000000000000000000000032573ddf77ddfe7fff7dffdefdf7fe7ff0000000000000000000000000000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf03c0f03ff803c00fe00f003ff000380e0381f83c3bf3ddf0efc1fe10380e038ff9fc000000000000000f0300f03fc003c00c000f003fc00cc330cc3006033c0c1e0cf0300f00380e038000003b001d80ec000e0000000000000000f3c07003c0000ffffffffffffc000000000000000
  | 0, 1 => 0xcc330cc3fffff3c0c1e0cf03ffff0380e038fc1e03b001d80ec0fceeffffffff1c623ff0c3f8ffc31cf0fffffffffffffc40c220f103e01efc7f1fc7fffc3c40fe20f103ff1efc7f1fc7e07c3c40c220f103e01efffff00000003fffffff00000000ffc00ffc00003fff0000fffc0000
  | 0, 2 => 0xfffffffc00003ffffffffffc0000f0300f0300003c0fc000f03f000000000000e39dc00f3c07003ce30f03c0f03c001fc03f001f00fc000f0380e000000003bf3ddf0e0000e003800038000003bf00000efc000000000000e01c000000000000e00efff30fff00603fffc1e0ffff00f0
  | 0, 3 => 0x3ffffffffffffffffc7f1fc703e1fc4ffe27f13f0311ffc0effc00003fff01d8fffc00e0fc3f0fc3ffe03fc0ffe0ff03fff0fffffffffffffff0c3f8ffc3ffff0380e03b03e1c3b001d80ec30311f03c0f03e3803c00fe00f003e3000fc3f0fc007fc3ff01ff0ffc00ff
  | 0, 4 => 0xffffffff00603fffffffffff00f0f03c0f031c003c00c200f0031c00f03c0f03ff9c3c00fe00f003ff0e0380e038ff9fc00000000000e00e00000000ff8000003c000000ff0000000000e01c000f3c07003ce00ef03c0f0300003c00fe00f0030000fff3effffc7e3fffc1f8fffffcfe
  | 0, 5 => 0x1f8000003c0000001f0000000000ff9fc00000000000ff0ff03c0f03ff9ffc00fe00f003ff0fffc0effcfc1e3fff01d8fffcfcee0380e038ff9fc3bf3ddf0efcffef0380e038ff9fc3b001d80ec0ffef000000000000038001c00e0000e0ffffffffffffc00000000000e00e
  | 0, 6 => 0x38c10380381c3b03fc70ec003e1fffffffffffffc00fe00f003ff00f03c0f03ff9dc00000000000fc0e0380e038e01c03b001d80ec0e0ee003ff003ffffc000ffff0003ffff0000000000003fffffffffff1ff133ccf33cff9fcc3f3e1f30fcff0f00000000fc00000000000000fc00
  | 0, 7 => 0x380e038ff9fc0003c000000ff00ffffffffffffc3b001d80ec0fceeffffffc700603ffffffff1030010f03c0f03ff9dfc0ffe07f03fff0f00000000ff8003803dc00e00ffe00380e038000003bf01d80efc0000fffffcc300603fffffffcf0300f000000000ff9c00003c000000ff0e
  | 0, 8 => 0x380e038ff9fc00000000000fc0e0380e038000003bf3ddf0efc0000f03c0f0300003c0ffe07f03f0000ffff1fff00603fffc220ffff0010fc7f1fc700603fc0c3e0ff0300f000000000ff9fc00f3c07003cff0ffffffffffffffc40c220f1030010000000031c62000f3c07003f1cf0
  | 0, 9 => 0xfc7f1fc700603c40c220f1030010fc7f1fc7fffffc4ffe27f13fff1f0380e0381f83c0000000000000000380e038000003b001d80ec00000fc7f1fc7ffe03c40fe20f103ff10fc7f1fc4fc1e3c4ffe27f13cfcee000cf000ff9fc0003e1f0000ff0f0fc3f0fc0063c3ff01ff0ffc00f1
  | 0, 10 => 0xfc730fc700603c4fc020f13f0010f03f1f03ffe1fc00fe27f003ff110380e038ff9fc03f3c1f00fcff0fffffffffffffc00000000000ff0f000cf0001c02000f0218003c1c000380e038ff9fc00f3c07003cff0f00000000e39dc00000000000e00e0380e038000003bf3ddf0efc00e0
  | 0, 11 => 0x3ffffc00000000003ffff0380e03bffffc3b001d80ec3ffff00000000fc1e000000000000fceeffc3fffc00623fff01f8fffc00f000000000e38000003c000000e3000fc3f0fc006203f001f80fc000f0cfb3ecfb006033fffdffcfff00f000000000e39dc00f0000003c0000
  | 0, 12 => 0xfffffffce39dfffffffffffce30f000000000000000f3c07003c0000fff3ffff00623fffc1f8ffff00f0f03c0f03ff9dfc00fe00f003ff0ecc3f1cc303e1f3c0ffe7cf0303f1ffffffffffffffff0000fffc000033c0e33cff9fcc3f3c1f30fcff0fc0300c03ff803000fc00c003ff00
  | 0, 13 => 0xffffffff1c623fffc3f8ffff1cf0fff30fff00603ff0c1e0ffc300f0fffff03800003fffffff0ec000e003800038000003bf01c00efc00e0fffffffc000003bf3ddf0efc0000ffffffffffffffff0000fffce00efffffffcfc1e00000000000000000000000000003ffffffffffcfcee
  | 0, 14 => 0xcf800cf8000033ff0000cffc00000000e000ff9fc0003ddf0000ffefffc00ffc00003fff0027fffc0011ffc00ffc00003fffc220ffff0010fffffffffc7e3ff0c3f8ffc3fcfe0380e0381c0203b001d80ec01ce0000c0000ff9dc0003e070000ff0f0380e038fc1e000000000000e00e
  | 0, 15 => 0xe39dc0003c000000e300fffffffc00003fffffffffff03110fc3f0fc006203ff01ff0ffc00f1ffffffffffffc00000000000e00e0fc3f0fc006003ff01ff0ffc00f0ffcc1ffc00003fff0200fffc00000000000000003fffffffffff03f1ffc00ffcfc1e3fff0000fffcfcee
  | 1, 0 => 0x3f100303e1c000fe27000303110380e038ff9fc3b001d80ec0ffeff03c1f03ff81fc00fe07f003ff010380e038fc1e000000000000fc000000000000003c4ffe27f13f031100000000fc1c000000000000fc0e00000000e39c00003c000000e30e00000000e01c000000000000e00e
  | 1, 1 => 0x380e038001fc3bf01df0efc00effff30fffe07c3fffc1e0ffffe0fe03800038000003b001c00ec000e0fc7f1fc7e3fdfc4ffe27f13fe31ffffffffcfc1e3ffffffffffcfcee00000000e380000f3c07003ce30000000000fc1c038001c00e00fceefffff00300603fffffff00030010
  | 1, 2 => 0x33cff9fc000000030fcff0fffffffffffffc00000000003ffffffffffffffffc000021800001c00ffffffffffffc000fe2700030311f03c0f03ff803c40fe20f103ff10000000000000000f0000003c0000000cf0001c020000021800001c00f03c0c0300003c0ffe07c0030000
  | 1, 3 => 0xfc3f0fc303e1fc4ffe27f13f0311000000031c620000000000031cf0fc7f1fc700603c4ffe27f13f0010fffff00000003ffffffff13f0311ffc00ffce01c3fff01c0fffce0eeffffffffffffc030001800c00000ffffffffffffc00000180000fc0effffffffffffcc30021830c01c00
  | 1, 4 => 0xffbfeffbfffe3ff0fff8ffc3fffe00000000fc00038001c00e00fce00380e038e39dc3bf3ddf0efce30fffffffffffffffff01d8fffcfceecc330fc703e1f3c0c1e0ff3f03f100000000000003bf3ddf0efcffefffffffffffffc000000030c01c00ffffffffffffc000c22000030010
  | 1, 5 => 0x3ff0c3f8ffc31cf0ffc0effcff9fc000000000000000fffffcc3e3fdffffffffcf3fe3ffffffffff00603ff0c3f8ffc300f0fffff0fc00623fffffff0fc000f0cc33ecc3fc7e33c0c1f8cf03fcfef03c0f03ff8000003c000000ff0000000000e01c000f0000003ce00e
  | 1, 6 => 0xfc7f1fc7fffffc4ffe27f13fffffcc330cc3e07c33c0c1e0cf03e0fe0380e038fc1e03bf01d80efcfcee0380e038fc0003b001d80ec0fce0ffffffff1c623fffc3f8ffff1cf0fffff0c400603fffffff01000010fffffcff00623fffffffcfc300f0000c10000381c0003e0700000301
  | 1, 7 => 0xe01c000f0000003ce00e0380e038fc1e03bf3ddf0efcfceeffffffffffffc00f3c07003ce30ffc7f1fc7ffe1fc4ffe27f13fff11fc7f1fc703e1fc00fe00f0030300cc330cc300603fc0c3e0ff0300f000000000e39dc0003c070000e30fffffffffffffcc00020030000000
  | 1, 8 => 0xffc00ffc00003fffc3f8ffff1cf0fffffffffffffff0c3f8ffc31cf0ffffffff1c623c00c200f0031c00ffffffff1fe3c000000000000000fc7f1fc703e1fc4f0000f13c0000fffff00000003fffffff013c0011cfb30cfb006033ffc1e0cfff00f00000000000000000ffff0003ffff
  | 1, 9 => 0xe01c038001c00e00e0eecc330cc3006033f0c1f8cfc300f0fffff00000003fffffff0fc000f000000038ff9fc000000000fcff0ffff30fffe3fdfffffde7ffffe3fffffff00000003ffffffff1030010cc731cc7006033c0c1e0cf0300f0cfb3ecf8000033fffdffcffc0000
  | 1, 10 => 0x33e003ffffc000fdff0003fffff3bcef3bff9fc000000000000000ffffffc700603ffffffff13f0010fc3f0fc3fffdffcfffe7ff3fffffcc3f1cc3006033c0c3e0cf0300f000000003fffffc4ffe27f13ffffff03c0f03ff803c00fe27f003ff11fffff03c00023fffffff00c00000
  | 1, 11 => 0xfffffffc000003b001d80ec00000fc3f0fc3fffc3fc0ffe0ff03fffeffccfffc1c023fff0218fffc1c00cc330cc3e3fdf3cffde7cf3fe3ffffc00ffce01c3fff0000fffce00e000000000381c00f3c07003c03010fc3f0fc007fc3bf01df0efc00ef0380e038ff9fc3b03dd80ec0ffee
  | 1, 12 => 0xffff1fff00603fffc3e0ffff00f003c0f03cfc1e03b001d80ec0fceef03c0f03ff9dfc00fe00f003ff0fcc000cc0000033c001c0cf0000e0ffffffffffffc0000000000303110380e038fc1e03f001f80fc0fcfe038000380000003f000000fc0000ffffffff1fe3ffffffffffff1ff1
  | 1, 13 => 0xffc0effc1c023fff01d8fffc1ce00380e038fc1e000000000000fc0ecc330cc3e07c33cfc1e0cf3fe0fefffff00000003fffffff00030311f07c1f07ff803c00fe00f003ff000000000000003fbfffdffeffffeffffffffffc7e3ffffffffffffcfef03c0f031f803c00fe00f0031f00
  | 1, 14 => 0xffc0effcff9fffff3ddffffcffefc0300c0300003380c1c0ce0300e0ffffffffffffc00000000000e30f00000fc7ffffc0000000f13fff1ffffff30400003fffffff300000000000000000003fffffffffff1ff1cc330cc3e3fdf3c0fde7cf03e3ff00000300ff9dc0000000303cff0f
  | 1, 15 => 0xffc0effcfc1e000f0000003ce00effc0fffc00023fff0018fffc0000cc33ecc3fffff3c0fdffcf03ffff0000000303e1c000000000030311ffffffc700603fffffffff0300f0fc7f1fc703e1fc0ffe07f03f03010380e038ff9e03b03dd80ec0ffeeffffffffffffc00000000000fc0e
  | 2, 0 => 0xf03c0f03ff9dfc00fe07f003ff0f00000003ffffc00f3c07003fffff00000000e39dc00000000000e30fffc0effcfc1e3fff0000fffce00efffff00000003fffffff003c0000f03c0f03fc003c00fe00f003fc00f03c0f03ffe1fc00fe00f003ff110c4310c40061c04f0027013c0011
  | 2, 1 => 0x380e038fc1e03b001d80ec00000fffffffc00623ffffffffffc00f000000fffffffc0000000ffc3ffffffc00fff03e1ffff0000ffff0311cc330cc3e3fc33c0fde0cf03e3feffffffff00603fffffffffff0010f3bcef3bff9e3fb0ffd8fec3ffee0fc3e0fc007e03ff01f80ffc00fe
  | 2, 2 => 0xffc31ffc00603fff0020fffc00100380e038ff9fc3bf01d80efcfcee0fc3f0fc0063c3ff01ff0ffc00f1ffffffffffffc040002001000010003ff003ffffc0003ddf0000ffefffc00ffc00003fff01f8fffc00f00000000000000000fe270003031100000000ff9fc00000000000ffef
  | 2, 3 => 0xfc7f1fc400003c4ffe27f13c0000ffffffffe3fdffffffffffffe3ffffc00ffc000003bf00000efc0000ffffffff00603fffffffffc300f0ffc00ffce39dffff0000fffce30fffc00ffce39dffff3c07fffce30fffc0effce01c3fff01d8fffce00e0000e000ff9fc0003c1f0000ff0f
  | 2, 4 => 0xcc000cc0e01c33cf01c0cf3ce0eeffffffffffffc00f0000003ce00e00000003ffffc00000000000fceefffffffc00003ff0c3f8ffc00000f03c0f03ff803c0ffe00f03fff00338ce338ff9fcc3f3e1f30fcff0f0380e038e01c03b001d80ec0e00effffffff03e1ffffffffffff0311
  | 2, 5 => 0xffffffffffe23ff0fff8ffc3fff0ffffffffffe03ffffffffffffff0f3bcef3bff9fffbfffdffeffffeffc3f0fc31c603fc0c3e0ff031cf00000000000003fff3ddffffcffeff03f1f03ffe03c00fe20f003ff10fc7f1fc7fffffc40c220f103ffff0f83e0f8007fc3ff01ff0ffc00ff
  | 2, 6 => 0xfc3f0fc303e03c40fe20f1030310fffffffffffffc00fe00f003ff0effff0ffffffdffffffe7ffffffffffffffffffffc04f0027013c0011f03c0f03ff803c4ffe27f13fff11cfb3ecfbfc7e33f0c1f8cfc3fcfefffffffffffffc4ffe27f13f0311ffffffffffffc3bf3ddf0efcffef
  | 2, 7 => 0xcfb3ecfbfffff3fffdffcfffffffffffffffffffc00f3c07003c0000ffff1fff03e1fffffe27ffff0311304c13040381cc0f3e07303c030103c0f03cfc1fc3bf01df0efcfceffffffffffffffffffffffffce30fcc330cc303e1f04ffc27c13f0311ffffffffffffc3b000000ec0e00e
  | 2, 8 => 0xffffffff1c6203b001d80ec01ce000000000e380000f3c070000e3000c4310c4006000400020010000100380e038fc0203b001d80ec0fce0ffc0effc1c023ff001d8ffc01ce0fffffffffffff3c0c1e0cf03e0feffffffffffffffb0ffd8fec3ffeeffffffffffffc3b001d80ec01ce0
  | 2, 9 => 0xffc00ffc0381ffff3c07fffc0301000000000381c00f3c07003c0301fc7f1fc703e1ffcfffe7ff3f03f100000000000003ff01ff0ffc00fffffffffcff9ffffffffffffcffefcc330cc0000033cffde7cf3c00000000e000fc1e000000180000fc0efc7f1fc703e1c00f3c07003c0301
  | 2, 10 => 0xc0300c03e39c3380fdc0ce03e3ee03c0f03ce39fc03f3c1f00fce30fffffffffffffffff3c07fffce30fffffffff1c623ff0c3f8ffc31cf033ccf33c1c020c30021830c01c00ffffffff1c623fffffffffc31cf0fffffffffffffffffffffffcfcee003ff0031c620000c3f800031cf0
  | 2, 11 => 0x33c1c020000000030c01c00ffffffffffffc00f3c07003c0301fffffcfbfc7e3fffffffcfc3fcfeffffffffffffffff3ddffffcffef0380e038fc1e03b001d80ec01ce0ffffffc3ffe03fffffffff03fff000000000e381c00f3c07003ce301fff3effffffffffffdffffffffff
  | 2, 12 => 0xfffffffc0000000f3c07003c0000fffffffffffffc0ffe07f03fff0ffffc0fffff9c3ffffe00ffffff0effbfeffbffffffffffffffffffffffffffffffffffbfffdffeffffeffffffffffffffffffffffffc0000f3bc0f3bff803fb0ffc0fec3ffe0f3bcef3bff823fb0ffd8fec3ffe0
  | 2, 13 => 0x33ccf33cfc1e0fb003d83ec0fceeffc00ffc00003ffffe27ffff0311ffff0fffffe03fffffe0fffffff000000000e01c000f3c070000e00ecfb3ecfb006033f0c1f8cfc300f0fffffcfbffffffffffffcffffffff3bcef3b1c023fb0c3d8fec31ce0ffffffffffffc3b001d80ec00000
  | 2, 14 => 0xf3fcff3fff823c30fe18f0c3ff000380e038fc1e03ff01ff0ffcfcfff03c0f03ff81fc0ffe07f03fff01ffffffffffffc3f001f80fc000f0f03c0f03ff9c3c00fe00f003ff0e00000000ff9dc38f3dc70e3cffef00000000e39dfc4ffe27f13fe31f0380e038fc1e03b000000ec00000
  | 2, 15 => 0x380e0381c0203b001d80ec01ce00000000000003c40c220f1030010f03c0f030381fc0ffe07f03f0301cff3fcff006233f0c1f8cfc300f0000000000381c00f3c07003c0301f3bcef3bff9e00003c000000e30e0c4310c4e3fdc04f3c27013ce31f0000003c001fc000000000fc000f
  | 3, 0 => 0x380e038ff9fc3bf3c070efce30f00000000000003f001f80fc000f0003f1003e3fdc00ffe27003fe31f03800038e39dc3bf3dc70efce3efffffeffffffe3ffffff8fffffffecc330cc303e1f3cffde7cf3f03f1fffffffce01c3ffffffffffce00efffffcc3e07c3fffffffcf03e0fe
  | 3, 1 => 0xffffffffffffc0003c000000e30e004010040001c00f0007003c0001f03c0f03ff803ff0fff8ffc3fff0cfb3ecfb1c6233f0c1f8cfc31cf0304c130400000c000200300000000380e038fc1e3ff0c3f8ffc3fcfecfb3ecfb1c6233f0c1f8cfc31cf0ffffffc3fffdffffffffff3fffff
  | 3, 2 => 0xfc400fc40381fc4f3c07f13c0301fffffffbfffe3fffffffffc3fffe03c0f03c00020030001800c00000000003040381c0000000303c030103800038e01c03b000000ec0e00ef3bcef3bff9e3c00fe00f003ff0e00000000e39dc00f3c07003c0301cfb3ecf8000033f0c1f8cfc00000
  | 3, 3 => 0xe380000f3c00003ce300ffffffff1c623ff00000ffc000000380e0381c0203b001d80ec01ce00fc3f0fcfc7e03f001f80fc0fcfe0000f000001fc000001f0000000ff03c0f03ff9c3f80ffc0fe03ffeecc731cc70061f3cfc1e7cf3f00f1000000000000004f0027013c0011
  | 3, 4 => 0xe39dc3ff3dff0ffce3ff0000000000000000c3f800031cf0000000000000000000000003ffffcc330cc3006033cffde7cf3f00f0003f100300600000c22000030010
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 112 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 112 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 421 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 421 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 421 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 421 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 9 0) :: stateWiresD n (ids >>> 9)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 9 0) :: stateWiresS n (ids >>> 9)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 12 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 5 => 9
  | 6 => 182
  | 7 => 2544
  | 8 => 5039
  | 9 => 1265
  | 10 => 35
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xfba9727bebdd7c96e7d479cdc1dc93ffa00eee967a94d93a6343e86f30ba1c0e07f5288f
  | 6, 0 => 0x6ac08fc968e1066b683e105d67882cc166e55b7365e0bba562c04d5562760d4e606ed55a5eaf5dd85df5cc0b5df542b25d34adb55b2e21a85b08c8e559e8332d57a90ef25730c43c553860774f2a2abb4f26d2564bc9625147e2ee184511502c3ce2c9f83c35b16a3bbec8b53b83dca13b4a16eb39ab397c39425ed73836c368377cdc0f2cd7deab2caa383a29acbcfa2939bafe282fb9ba241f77d82419e9c222ed7ef122dec2cc2230f2772137d2c31dd811941b73b72f181c574518058f561763ff7d1623cf77125bcc2f0f51ec090ee543e80db77a490bdc1fd40b7993ac0b16b5070adfa6f60817c1b80567adeb055041af04dcfc0303d35ab702c6f14f
  | 6, 1 => 0xb350bd3cb2af7ce9b23e5961b1d927efb1741bb0b06b1962ac833b0cabaf184dab816fb6ab55e12eab2e4574a98c5323a9000c04a80f2cf5a78b95f0a65d06e0a54cf5bfa4e1961d9eed18369ea92e309dde9f179ddd5dc69d1c70009a7ab8d89a3157b79981283398421101980670099588297b947639628ec4ae398da61f8f8cde8bef8b51cdbf8a1b96c288c60d9d8897adb687f3b55e862a1a28855e76b8851e9efa8242077d80d6599e7f72e4b57e678f5d7ddd04c37d61c4927bfeb707786027c47821623f773fecb476916d0f75e865d17547819474ad9360743c2c3c70726a846ff189776fd615806eacc6f56e4eeae36d6eaa0c6ca079c86c3505dd
  | 6, 2 => 0xff6aab43fc7f04fcf8c386f5f2d2a54cf1bc6bfcef7980e9ef512127eedd97d8ee1cd925e9f80182e7b3fbb2e71dc1a7e2ce3b54e16678c7dfd1ffcedf4b0b6ede3f1c8edc5f262fda98f956d98f49d8d6b1df84d4ecec07d3e236c5d2e31797d22dca41cfd9ba0ace5bf45fcd1ee1eecbb81914cbb52628cb9f300fcaad4defca51210bc9593b59c811f5dcc7cdea19c77278f0c725e038c708465ec541c75dc42b8e0dc2492c3cc23631fdc189c307c145ca05be74452dbd7c205dbabc40d7ba241df1ba231dc3b9e02566b8e2abaeb53d62bbb3c22460
  | 7, 0 => 0x64429db0619bf20060c38c305f7d5a605e2a36005de965005adbcb605a8e0e105a88ce105a215c6059cac4005750af9056b8926055b2734050e87f2050059a104f060de04ecc57704e6e86a047a19b404763c4a043efc01041ebee70400b12603f84ea203c6309f03c42bee03bcd45c0373ca11036f58d2034b072e033c0e0103190ff00307f4d002fb001902de583002dde79802a975a202a3fdd30296e84b02780b6802615fb302608f56025544a2022d096201f6625401e7db8e01a1aced01a196cd019e4cb0014a5d9b01476677013f0b52012f58910106ddc2009834f9008c2c80007e3cbc0055afda004e73100044f97b00402e4f002514e000191f41
  | 7, 1 => 0xb8ecc200b801f970b6a1ce60b510e1a0b2d6e380b0eca1a0b0708450ae96dfa0ad44a430aafa0eb0a95aa680a953f860a7fcfd80a6e173a0a3683900a33f7da0a1bbe9009f5579a09edfe0909eb7dc409dbe84309d2633f09a9178a09956ce00977f2b1097358b10970b7e909562d8c0949b705094403240941e84f08cf903f08c15ec908bc29ef089f6f3e0890f53c0873fea4086a9fa208555541084d833108474687081bd2f60817d8360800a46707c9c77707c60205077ac471077ab48a074a6ce3072f7f9a0712631e0705c4e706fe11c406f83f5106d0718a06c27be406c0f2b206ad1b8d069073b5067617ac06751cbe0654c8790654427b0648a7fc
  | 7, 2 => 0x11751002116036de11514879114e6845113dbf7d113807de11249bc1111b321310e6f46610c9e86f10a052231062ef1010592d181025601a101ab30f100c3b8f10076633100592040fdefc0c0fd8d30b0fd1969a0fbc60eb0fb9cddc0fa1e8820f86b91a0f7fef0f0f625dbb0f584f640f4eb3680efb7cbf0ef8cb6a0eef58b40eab7b320e67dc2e0e3d87e70e2a50090e0cb48b0e002ca10ddbc0120dd2df590dade3970da5aa500d82b3b90d6e88df0d58eb0b0d4c2a500d3fa15b0d26c23e0d2413290d1f8fbb0d1b3d1c0d15ed360cf892690ca002b90c8120e20c7b3ee60c3136010c263e3f0c13b2960c0ac83d0bf9a3aa0bbd67c20bb6c3080b9c510f
  | 7, 3 => 0x187f30ae1869a6da18685bce1838f2e2181ecaa917b8f4d617b75ac717a8eeb2172ff104170edcb4170c66ce16dc0ffe16d2abae16d27af316b18aab16a4e66f169e65af168c5bdd1655d2e61643d7d61623a65f15f0e2f715d1fbef15c83af215aff47815add09915651ac3153421a3152b014d15137fc31503cb2214f734a4147f90b7147501e3146bea35145d7ece1451bb38140fdb31140cf9e513ea37c913d1489313d0c46413cf8f07139985e11396de67135a1df8132b82261320f996131a2c221308768712d10b8b12cf98fc12cbfcf512c57edf125c4e50124a87d212442f0711cf7fd411bd0d8011b270fc11b20eba11a6ff301192744a117d738a
  | 7, 4 => 0x1f8236b01f80a9fe1f704c911f619b191f16de071f153ce81f0f521f1f0783691ef936121eedf9401eca295e1eb8397b1e9730181e7171a81e6607d21e446b3c1e3dc6821e1b06c51e1a87911e0d8b851ddc5f961dd34a011d9b9b6a1cf51ab41cec646c1c9c059d1c8d3f871c868dcc1c8322ab1c785ec31c5721111c56d5241c19dd951bffb8931bfef62b1be65d421bd0ba7f1bce60011bc8ebc91bb85ecc1bb6e19c1b902d0a1b62475a1b5428471b28375b1b12a5391b0d8da81afa84671ae4bada1ad86c5d1ab2acd81a77133b1a6b94ce1a0486e819f33d8b19c9df5b19acbace198aad5c19816a1b196f0281191fcbb01917772f18fd1b2618af8062
  | 7, 5 => 0x26256a5225deaef625c8909625b7f8b525b3d8c325ab9df7259bb01b258bd4d2254d36b02545a65a253d62cf2531788825302d0b24ccafc824af5b3324958ba62489a6a724691d9a245f6554244f18fe24215fe824115f1d2403ebd6240369c123d84bf323d24fa523a126b0239a2215238cf51923781076236f6694236df7e023540ffc234f59c52325ff3a2325f2e323047a7e22ac639422589a142250a109224364652242be0a222fa7a321e9613521d0344521caae8021b27962217acacb2174c4cd2156eff320f6acc420d44a1520d3b1c920d2091820d02bd220b9faf520b62344205d504c1fec9fd61fc12f9d1fc0b4401fa0184f1f956d8e1f8a4e44
  | 7, 6 => 0x2af7ab1d2ae9c2792ae289f82ad468722acd3dd42aa5ce232a91f0f72a7ed3342a6db3ff2a5b6a262a49d2ef2a4091332a3ff8502a2fc9032a29e5f02a244c612a183a752a0661de29f5800b29d849dd29ae51b229ad99d129936a4829872c71297f42092971b85a296bde612956335129480da12947f479293fb3fa292c351f291dd73228d1583c28cdbef828854df3286fc717282ad30d2815fbcf280db60827fecd7927ea79bd27b3753e27813f84275e53782740d610273a693d2713535a2703bc6f27035a9726fc055d26d2803926cde92126ca38c326b90cfd26b3e71226b2557d268b92f5268a1ac9266f9a44266ebc602657d0742643c382263e6af4
  | 7, 7 => 0x2f7b3c662f6fe08f2f68d79e2f5deb5f2f54faaa2f529b142f2409da2f1f5fc52f1a3e142f0117d22eeff2722ea67ebc2e86dc112e84fd842e82d9742e80f76e2e53202f2e51cb5c2e2919752e28e2f82e1f27b12de5f1622ddc60852ddb2bc12dcc5a492dca6b7d2db830ce2db65b332d9e9a142d9b82b72d6e66542d6722ce2d3514452d3248a42cd5c8692c9bf7862c94a3fa2c8b8a622c890df02c7a41052c4c072f2c44cc882c44a3772c447cb42c3c5bdd2c3b8f032c33be482c1b6e002c1503992bf2d2a12bf155e62bd5f3732bb9982c2baf7ae22b99cd4b2b94de7b2b922e922b8261b12b5d56b02b4f30bd2b28a9412b169ac72b15ec7e2b065b3b
  | 7, 8 => 0x35c1d73c358b7df8353aa5823520561f3501e15434c501bf34b9937a34ab10c734a9607c34a8adf134a7c777349a5f593491ae18347ef8a3346b320e345d6f84344b123134397cdc3438a12d33f49fab33e74c5133d6815233adad043369b33d3366ca1b335dff1033590c923344a45a3341b33333409b0832df4bf032b86e233291a3a6327cfd12324833173248325e32461bb63232bcdd322f839d322ad86c322a61b8322484ab321b92e732162652321151be31cce48131965599318e86e331825f823180398c3166c3c2314dd4c3311e339230ed0b4c30dfa40130db958c30bde2be30b6ab3130b662583078b61e30554ed230541e1e300bb88b2fe711e3
  | 7, 9 => 0x3ca42e783c7e18573c5a87423c39b9d03c390f233c068de83c0645833b9ed3af3b991a553b6462b93b50407b3b32b45e3b1d5f263b1760733ac5f4473ab1d6873aa004d43a85a2313a7dc4e63a6e20e43a606cdf3a53ab263a4ae75b3a0f35633a0aee52399a56d4398c25be395983b339529d453943b417394010773938c45d3921784f39000c2738f3608c38e4a24038e2e9bb38ded3ee38c494d43876a22f38547d5d383445f2381b56f33812d84c37e7665537d2a37137aadd5937877943377e7b043750895d374065e537383bf337365ead37260e053718ed793710ff8a36e32c0c36dfc9f336c96efa365499923626e71b360d9ffe35fa66fc35d8a3b6
  | 7, 10 => 0x45d072e045c1ac8d458dd2d5451582ae44bd4ebc44998fee446642cc445c1a784417f27d4407a28543f13c3c43ef26ec43a0e39c4395d0cf433d423f43267a47431bd7394306915342e7523542ca075842a667a64293e9d64289057642762801425afe9d42494767423d2f5d420a17ce4202236341ed537f41d99e8e40e1c52a40e0819a40a0cfd840764cc94073ba82406d981d406cf4dc40673c4b40535dc3403eb2e34003f2073f9146a73f22fb003ee05a7c3e9105e83e7bcf3c3e60556a3e1f330c3e1da6093e0de8153e09652b3ddc91f93d698d723d520aad3d45f12b3d2ffe543d12c25b3d0ee9033cfcfbc23cf7fc133ccc1ddf3cc431a23cbe034f
  | 7, 11 => 0x4b6ba5ba4b4b984e4b47eece4b45c7014b33287b4b14329f4ad30e114ad216c74aca393b4ac3a25f4ac2fe0d4aa940224a9ed4084a8e1b6f4a8b84204a7ac77d4a65d4864a4b21424a474c724a3a75674a246b014a1b12bb4a0ea6274a01580a49ce220249c431eb49aed34b4999c9e04994bd524989511849865a3d4982a83a49629042494b0e084929d04949230600491a997248eba98648e619c448e235b648df525248b0345d48a9fde0488c83b1487063bd483082c2480a5f0f47d5efc947a521e8478d13c1478c797d47531726473ab027473063f6472ecaf146d4914846caff3b46bfa4a7465efde3463720cc45fe114045e5028a45d888c345d70ce4
  | 7, 12 => 0x51ca385951c6a02051aa42e251554c1e5105f3f151031bbb50e410d450c69fba509670ff5093febc5091620e507e7b8b506fb610506c0064501898b2500fcd8f500150c74fde394e4faf3bb14fa507b64f9e8beb4f80ed004f7f50404f794c924f7780104f67f70d4f5634c54f545b524f3dc68f4f361e6c4f3359ff4f1eac9e4f13cae94f0792e54eca0a724ea9689c4e9993f24e7814974e651c354e4d786c4e3474d74e2822ce4e1cfbd54e0d5c6a4dedac1e4dd850ad4dbc31794da4d99e4d769e274d3ee1094d2e061b4d2935f94ce770594ccdca8c4cb19b104cafc42b4c7dc9124c71845f4c53a52c4c0d23694bf81fd54bdfad934bcdef574bbf7972
  | 7, 13 => 0x5907ce8b5902030c58ffc36258f3a6c258e9ea4e58de705b58a84df358a744e55899b066588daad758855393587700df585998105857722a5856ee3e580273d357e4730657be7bf157bc6f75579c4c1f578b924257768d9457353b7a572a405b571e7eca56e8111b56e3f40256d4c8cf56bd7fb2568b6392568272e556554b1356532fcc565309155646cec25621dd8255dfcff255a40304554a431154e2021754bedbc554be9f48549e4f55545177b754228bb8540c822f53f979dd53eab03e53a5433c537f1d4053737a5953720fce535c64be52fe454652effc0552eae69252e2a40352d5336b52a29b665244694652443714523cd4de52184a2151d9ec23
  | 7, 14 => 0x5f0e33db5efcce505edaa8a65ed5f9f95ece874f5eccdf2b5eb21aa35eaf90505e94aea15e8d99115e8b2cb05e5424e35e26869c5e1c14695e129e3d5e058c885e01b89b5e016fda5df61ddc5dee1e565dccca7b5db7a1415da9bc595d9b8ae35d7445e05d5bae5f5d4157ca5d2f97c55d2e581c5d16dbc25cde7d095cd1d0635ccefa005c9a87dd5c8680ef5c15c3835c09abb45c086c0b5bc1c96e5b9b1ecc5b97b3ab5b7d71d65b686c8c5b5d98195b4b5fbe5b2e6e955b13872b5ac6fc0d5aa765bd5a9f60a25a76d85a5a75e8285a4629345a298fdd5a11bf575a0c06c659f8283e59ecfd5d59ea3a8959c0e08859a0c9475944a6e25931740b592d2e23
  | 7, 15 => 0x64c9523064c9424964a4d6f064a0c8516498416a6480abba6469ca0b64536fbe644da39a6443c5996410529e63faf01463ef6cdf63e0daa363c3ec33639e37a7639378cb637fea446364daae6324959e630c16fa62f6b98a62d97c1762aeb315627d6dbf626d869d6268a0fc625f5e88623b53366219404661cbf30861c642f761c4ca0961bc60e5619879eb618d89c061898af061821d7a617fd04f61563d21613f0b1c613538596122acca610b621b60f3543560d2ecde60a18332609a2c606082409b6080111660656801603760356035f6406031f6af602d280a5fe8db155fe79b6c5fe4bcd25fb9e3b75fb76c7e5fad5fc15fa2f2ee5f8fb3395f25b64c
  | 7, 16 => 0x6b5e78c16b5b424a6b564d646b4bd1a46b2fff006b20b3e06b1859f16b0d17d66ac5aaed6ab7aa926a9ab80f6a6e92236a5c417f6a58ca8d6a36f0896a2a07486a142dd169f71af869dbcb1169d4249769a3d029699df31c69982383697f0a886974af64696b360469648484695ff2c86945e0666909765f68ecdadd68afde2568a7995668a1fefa6892ef7a682b067e67eb7cb467bbebc1677cb62a67135e7966ed612666d87b3166d5e8eb66c7364266ab0f85668742a9666da22766651498664e8e836638837d6627e45a6617eb97659544a46571ea0c656aa9cc6569a77d6544eb5a6528f46b64fb716664f34e7764f062c964df99ba64d2839664cf3acb
  | 7, 17 => 0x70fefb7770f909f670ee125070ecdc0270be839370a317e370a1a6c7708b6c947065a5b3705dadc570506d64703ea4bb6fe2b1d96fb55b966fadb4636f9915916f8655a66f794b2a6f78d0316f5b05476f58d3dd6f4c4a386f0a41fc6f00febb6effe3416eff67256ea89c736e999c416e805e676e361faa6e35d8926e2e02846e0f53386df23e996ddff4476dc92ae26dbe3bc26d9b6e556d972a146d93db496d7334a16d51ad2d6d4814176d034df96ce248e46cce7cce6c9c205b6c998eef6c66bc516c6166556c382bfc6c31cf236c007cde6bd53cd86bd309ec6bbd149c6bae83406b97954c6b8ed2056b8a91f96b807f136b7c3ed56b74f8fa6b725920
  | 7, 18 => 0x7707af3476e5cdd976ad615676975618767b52ac76697bae765fc77a7654f6e5764aefad762add8c762a5d4a75fe446775dfa33d75ac205975ab9918753312067515e5d67504f17b7504713974eb516674e8a49774a043c0749e9871748befc4745dd7c3740c3c327406d3c973f88f4373e83eb673c70af473c1d33a73bc3bd373a8372a73a6636673926595736600f473579e6c734796277344afe4733c59cb73367cbe73281e657307149072c3e26f72a0b5537294951a7278bbd5726e9ee6726e7a76725ad94b7259bc6e7245c2637239c284722bfaf171dd017471c8a34471c4f6d671a5946e715d4ec57153e2a5714a939b7145d9297112302a710563a4
  | 7, 19 => 0x7c7e1e727c7b29427c700fd47c65904f7c6028d67c5a822b7c2ad3a37c27535b7c24f6967c10153a7c060e027bce2b7f7bb8d3967b9f3d2f7b6f4f397b6994847b68955d7b32e0797ad15bb17ab71d1c7aa8facd7a77b7597a42ef3b7a0278a679fb7e0e79e53c2a79d0f73279c29c8079ad3ad6798896267977683779773855796aec99796904cb795b556079463e0579451c28791d49d4791c71467917473478e420dc78e3a09a78dc887c78c732ee78b4d4aa78b19f9478aee7d4789ba5e178821588787a46d278674f6a785bfb63784992ae782640e4781afbd377cca1bd77c1151e77a3fb94779b6b34775987107752bcda7750b9007741121277316cba
  | 7, 20 => 0x82fbc1a082f939c382efaa7282b354de82ae40da8290556b826057c08234b7dd820787ce81e750bc81e73e6881dc00fb81d77b2e81d34db2819b405c81790916814a1e7081455a8181420c148120dd64811ea8ce80fac81b80eca72d80dd200580bd232480bcdc0c80b505fe8079421380563975804bbc5f804983678041fdec80271a6a801f52e980196f4c7ffa381b7ff053097fb9bcc77fb560d87f9e09997f7988d47f44a5a27f2a60727ef19dca7ea8871c7e5ff2097e389f027e318fb27e260d337e223f887e221e9c7e04b1037e03424f7dd2c0de7dcd57587d6d98b07d4777627d46e26f7d3c844e7d2d49aa7d2279157d0a32a27cd39cc37cc428ee
  | 7, 21 => 0x89877c54898530ae894c0c0689179f7e88fd9e5888e706b488db111588b47220880c2b76880aa9f38808ab5587efd09987cf4a6887c84a4b87ac978287ac0c0487aaa235877f23ed8778894687261e64871e182486ef8c0f86b210fb8694873c86873ef7867edc2c863d5fa3862d66e0862982758606e04285e9c4cd85e436b785b27d138577d467857105a785611838854ca20085276b5485011eff84f2c8b484ed19c384e4beef84e0a75884ce3a82847d67e48474a705845f375b845596c0843e4db2843b1ae08437a6ad8423a099841c76e08410891e83fbb68c83d9677c8393bfc9838f9917837b9216837aa627832beec58324e1908323c8358318dd41
  | 7, 22 => 0x904801409042b4f78fd7b8418fcff94f8fbd5f298fab4f038f96924c8f78ef778f63e5918f5aa03d8f4cd56c8f35dde68f321e1f8f16ba4d8eef539b8eec93c98ee72c508ed557bf8e9fe9448e8761c38e4560368e2a47d78e07c86b8def98d78db272588db252b28dab9e448daa85578d86bf6a8d62096c8d4ed6968d4c5e5c8d43e08a8d41e6c18cf20bb38ce967018ccfae898ca06f9b8c4fa5918c0a06b68bfc11a68bdb01c48bd8882f8ba04a048b99de308b7fd0c58b5dc8668b22a95b8b1a9b248aeefb368ae2e2698ae13e8b8aa6b5658a5284e78a4ec1da8a0d09bf8a0c964189fbf9bd89f14a6589e07b7c89d78f0d89c8158c89a2ce1e8993c049
  | 7, 23 => 0x970ad1f196cd91fa96c5512c9687521c9682d635965b50b09641559396276ac89607990695ee9fa195e959cf95d2c35d95d0d3d895cf9e1e95c9c11195b4e745959574f1956d6b7495454868953dddc7951758e5951419b494c177b894c08dce949dd2bd948c400e9485726c946e1a91945be797945732249421702d9412bd799407e15c93e79ff393b40f19932ac52d931aa84492f63a8392dd3cef92b7496e92a072c692674431926645879240c041923fe07d91fdd28491fadcf591ecee7591d5b7e491d2fcbe91cba91c91ba6afa919e8230919e5dbc91999ff0912e05f791258274911b678f9116ac3f90f7165a90cc33c790ad10ad909c49aa904be92d
  | 7, 24 => 0x9d0aaedc9d014dc79cf0490c9ced71d29cc06a8a9cb604fa9c8293b29c6957aa9c45c9039c430ff29c1076739c1043449bd738829bc565f29ba23e0d9b9ea2f89b9b11ef9b87e03b9b6b54ed9b55be099b4a89459b326fec9ad724b19ad5638c9aaa5a099a93c5b29a8c7a279a61a6879a46e4ac9a0746e49a02218499eb48dc99e68d9599d54c3499c950629984528e9979a5459957b48299265057992486fb992097c6990e4271990cb93e98f280bf98ec1f8198ce678898a3645198a2ab549895bfb798896a129883ccf997fed7e197fbaf0c97f8092197da68ea97b5cba797a8415297a80cca979dfcbe9799ddc09799b5f79772026897597c119732693b
  | 7, 25 => 0xa461898da4597c5aa4416e74a43378cea41e1877a404f3c9a3f8d8b8a3e71496a3b50971a39c0d23a3882aeba371569ba3693acea364123ba3606d85a31d3f7ea31036bea2feed11a2d2eca7a2b26a98a20611a6a1f9b3c7a1f943f0a1dc0100a1d58e41a1bce160a19438aea188016aa179f386a1563044a154e9b3a12dd146a1173526a107cfcda0eb77cfa08ecbe5a072a000a056f36ea04a2fb9a00a6fe8a007e5359fce6b259fbeb85b9f7cf4f39f2773159f26b96d9efaa2b19ed2b8b39eb00a779e6b34a89e4328409e03a42f9deea45f9dede79d9dec7b049ddc71289dd6bf869dbf75c89dbc7f639d791bd99d4a73069d34bce59d2968ec9d22c5c7
  | 7, 26 => 0xab9b4cf3ab8ae82cab75f755ab6ff206ab6e5568ab479067ab42d14aab3c899cab2f6a8cab139672ab0ad073ab00f988aad1a59caab89065aaac3d7faaaa1b96aa83cb6aaa82b286aa82647eaa5aaca0aa5a9825aa2f1948aa14cd15a9d02a40a9c0121ea9b3f70da9ad3b0da96d5b8da93eb30ba936662ea917cf10a89954e1a86f8ba6a85a5322a8414dc6a8209dd5a8057617a7f72253a7f714a9a7f61aa4a7df1424a7b46245a799a68ea7946352a70669caa6d86ebea6b864a8a6b21c08a66193ffa629e8e0a615abb6a5e67764a5d6a63aa5a5f075a5959469a58eaafba577771da558eccea5341e77a4cdcac3a4bb69cda4a26fd6a481e06fa4725f56
  | 7, 27 => 0xb1ce7bb8b1a9261ab198a2c7b1945490b1935d20b156f5ebb13fa7e3b07dc9feb06d5a15b04af3e7b0496aa1b012c30cafef6406afea8569afd7a143afd799c1afbdf731afb06c66afae11f1af8ab9d6af774c86af61d302af58b39aaf4860baaf2879e2af102dbbaf05774eaee2a842aeaa0be1ae852cb4ae80a73bae54acf7ae4c696cae2a436eae24272dae1ed2fcae1d5b48ae114c70adc331ddadb97366ad965d04ad89b4a3ad85e6d8ad85bc84ad4235b6ad3a3c79ad379d82ad314219ad29502bad24849face87750acc99d19acc74a31ac9f704aac9bf8d2ac848eb8ac83c32cac7fe04bac6d3a5dac316052ac103d0cac0b1002abd70eb2ababab5f
  | 7, 28 => 0xb78d4abfb771e904b764446fb7643a75b75a48aab759db4db745fcc5b7183b1fb70d0ea3b6e88d07b6e623c4b69d1d95b69d0daeb68a4f8bb66e1810b64850a8b6294229b624a2f5b60c4971b60ad008b5f03e48b5d2f97eb5a3a719b5827dccb57cabdcb574587ab565ec2db5436d73b538a613b5226497b5102c6fb5029a52b4fa8884b4b85b79b4a40b48b490b40db48f29f4b47f91abb46ab7aeb4369edab4360a3fb42c522ab40f1e9bb407de58b3ffe266b3ebe5fdb3dbed2db3d9f151b3b4d4c0b38ed347b37b5ab0b3727b49b36ffed9b3615525b32a0886b30b5891b301ea24b2db9bf4b28b7629b257596db2556e9fb24bf62bb1f60f1bb1e9f222
  | 7, 29 => 0xbdc9d4c4bd6e8ca4bd6a9fc5bd1bb98cbd087fedbccb9bc9bc83a2b6bc7888f3bc771c5fbc598b90bc546675bc41daaabc31b05cbc29130abc1aa751bc062843bbddae9fbbd13df1bba15870bb8c03afbb61abdbbb2f76cfbb2d2161bb20585bbb1470b9baff34aabacd6496ba9b00b4ba7e2584ba7ce5dbba66179eba5120c9ba341bfbba2f41e7ba2dfe9cb9f78ab6b9d5380ab9d45576b9cf6da9b9bb00bbb991ae9cb98c4859b978ea09b958f859b94fde4eb9386b28b9348943b90193f8b8fcad7bb8fb1131b8e89779b8dde645b8d5d1d8b8d34444b8c38ce1b8a9ed3bb89cf2e6b896ba49b8496947b83b650bb7f7f6d4b7c965aab7b9fb05b7a86eaa
  | 7, 30 => 0xc38286b0c37d2781c373c85bc33c05a4c3173669c314422ac30ec28dc2d074ffc2d06e1bc2a6921bc2a1c83fc275f5dcc26850dac25c3652c25c1683c23e3750c238e831c220581dc2159628c1d2ab33c1cdba15c1c2d1dac16b335ac169abbcc1690e24c16882e4c1434c8fc114a1bfc10c302ec10b1effc0e46a41c0d4ca20c0aa6a79c09dc6bbc092afe8c07e50d9c05f30ccc0430bdec0328777c01d607ec007843bbff4e5afbfd71327bfcbe531bf8b88bfbf58c531bf4b567bbf4387c5bf2b770ebf1163a5bef562edbed8ce3dbec1a544beaa30bebea9c067bea24833be8a8141be7b9db7be6e93d0be5936a2be4546ffbe4128bcbe26aaeabe200ac5
  | 7, 31 => 0xc9eb3defc9c5d396c9bbe2e5c9805ce2c97c643cc95080d7c94a2938c92ee6b0c9154f97c90d7da7c9066a61c8ca9581c8abf870c89c0d54c889494bc8716615c857b750c85498acc85386e2c8122f58c80e9da8c7f133e7c7bb2955c7ac44b2c7a69f14c7a24c50c7791183c74f57b6c74b33a7c73f5ef3c71d7316c7034854c6f25de8c6d4cfb4c68c1300c682fdbac6680b03c665b63cc65a7f63c5f8f93ec5f615cec5c805ddc598d250c56fca63c54cf501c53ce2c7c51279a3c4fe55cdc4f8c7b7c4eb5f8fc4e5dd93c4cd85ccc4cc50aac4af9aeec48c6567c4745781c470df7cc45d803ac4599113c4277d01c40636dfc3fc8fdfc3c6198fc3ad5e45
  | 7, 32 => 0xd0c5e68ed0bf0787d0bd059ad0b282e6d08d5782d08ae78ad0658df2d052eea6d0393611d017d0d4cfe85d84cfd87c68cfc2c12ccfbf2b34cf8e9f70cf717792cf4a9173cf3fc8a5cf1ff9efcf134c31cefe1fd9cee2fb45cedc1fd8cec8d8f6ceab234ccea3815fce9f54d5ce9cd972ce8bb2b9ce819e3cce4b3f8cce4b150fce445a0bce2056c9ce0f8229ce015c36cddad4bacdd9fa53cdd9cdd9cdb1943ccd921712cd82f24ccd43031bcd03e955cd008604ccc02f44ccb50216cc581683cbfcab16cbeedd43cbdffbd3cbbb1f07cb8754fecb7597abcb4a905bcb41e704cb1e8e54cb0d9bf0cae5b7d3cacfc935caced285ca7ae075ca74cddeca2f7224
  | 7, 33 => 0xd74a0bcdd726efa3d71368e1d6c50cdcd6bc9dcad6b70195d6a5fe98d64c4207d6464b1dd637161bd60f965fd602a931d5f27a81d58fc548d585a804d5692a37d547ee90d536bf1dd525c502d51c2a06d4e42f1ed4de5211d4c48839d4bd367bd4bafe07d4b162cfd4a75b97d4a422edd49e0620d46eb035d46ab5cfd463e165d428aab4d4083296d3f38f70d3ce0834d3b8096dd3989821d38d07cdd381d5c3d3796b4bd3707897d350a6f3d3375b98d331cd82d2e7f2d1d2cdd1e2d29857b5d28b4548d2896dead27eb1e9d266a9f6d2440f0bd23cb779d230b5a3d19f1adbd1624b91d14fc3e9d14aa3c4d12bb9e2d11bf3d4d0e9c828d0e03a1cd0ddcc9b
  | 7, 34 => 0xddc8ea7eddabb053dd8f3b66dd699eebdd2d4c6ddd223b57dd08807adcfbd158dcfb9372dcf10228dce93095dcc22899dc9590d4dc7c037ddc5c48a9dc526bc1dc4a8346dc35d7f6dc32e6cddbf9ed2fdbf00501dbbfa27adba8fdc6db9571fcdb1e9eeedb1cada7dada8a5cdada3bf5dab6ee15da96adefda8b120dda83bf45da606ff4da53ead8da158f01d9fe1794d9d4eb32d9d2498cd9beeb09d9a30559d9a0b4c5d97a04a3d9796162d9763787d9553805d90a39a9d90a0134d8ef0e7dd8e01119d8d7c306d8cad778d8b7690bd8ad9288d8abd5d3d87d1948d8519ebed7e7e17cd7d79009d7c3e641d79dfb12d7881f08d75c8308d7566164d74fd299
  | 7, 35 => 0xe6f19e3ce6eae4dfe6dd29c4e6cbc0cde6a8f452e6a367b5e68a0f61e62a60b6e5ffae8ee5d7aa6de5bc58bfe5a3b1dfe5593254e52c72e1e4f0f326e4ef5ad6e4c3baf3e4b28cfee4af3525e4aa2569e4a1e0b0e45cbd96e43883d3e42f3791e4127d7de409f617e3dab9d6e3440914e2aeb1dde28ffcefe27942d6e2415673e2279065e1f47ebbe1eed041e1c94a95e19a4fabe129b2e8e0fef92ae0f392e4e0e7591ee0cf184ae087199de083ee92e080e70ce06477f2e047c782e0129ed2dfead5a5dfb3293edf9ec335df7ecd81df7d9020df7a095edf409433df1c43ebdecf0142deb8eb08deb22ecbde6eb1ebde50b3ebde2370f6de21cb9fddfc9b25
  | 7, 36 => 0xef289fb1ef218a7def1c944eeefaf2e8eec2dde2eeb02b2feea85517ee80f0a9ee126661edf73942ed9e1166ed921bc7ed78671ded630d88ed25c1f3ed1db169ed156db3ed085112ecbb46c9ecb2d012ec9c927bec7bb22fec4c2e82ec2e3865ec22fd89ebd53179ebc35066ebc2b462ebbacce3ebb18137eba79827eb991fb8eb913d23eb8431b3eb7d20bdeb6f85e2eb5e7235eaf972cbea6ab109ea6543beea4ae2aeea409972ea1e3c48e9ee06d6e9e5b30ae9a1c8e8e9819e2ce916420de9090cbce8c27687e85b1d81e834bce9e832b8d9e831b0d9e82c4510e81a3d0ce7abc79be7922d8de772d8c0e764f8f8e74e116de74c5cdee72b2667e6f86109
  | 7, 37 => 0xf5099a16f4d2ac9ef4c0e694f4bf2891f4a87c20f4999896f485858ef475957bf4753a0df457fe73f4496e10f445c5b9f40f1984f3ded3bef3cfd1c6f3cdc4fff3ad23abf392bba6f35d636af31e2bddf2e32b34f2b0c5d3f28c6b86f283b601f27e30c8f2695d64f261ee3bf2406cb7f22a797cf21fe991f219694ef1ef38d0f1d2f1a8f1a9bc1ef1750a7cf154afb7f14fd990f1393245f128c6cff0fa8351f0d474f8f0c94cbff0c0dcf4f0af8180f09ba2f8f0920c76f07bc1dcf05754b6f0495a5ff0458388f036ace1f02ede2beffba163effac9a6eff10c82efee0fa0efd32836efb2062fefa605e8ef9a6d05ef970c23ef706c84ef53cffeef3c3b81
  | 7, 38 => 0xfb4bdbdffb3f1a26fb2fd9e4fb2a45affad56078fab8b453fa763cdbfa56c1f2fa4c29f7fa1fc0befa0b32acf9f77dd9f9efde58f9e20f15f99f3ac5f9882daaf97bb831f972a030f9333050f91c87c5f8f91c1df8db31cdf8d40898f8ccfa5ef8c572a4f8b2e740f87e5870f85e8d6ef85ab196f82c304ef82ab559f82044f4f80fa231f7fc6e8af7ea62d8f7e83920f7e043d2f7d3ea42f7b02f03f77d03b0f76e5420f7692528f7507acef748541ef7369b08f7368967f717de21f70df693f6fad1d8f6bcffaaf6876d6ef66c82f1f651efc4f648d507f5fb5fc4f5d73e99f5c0b92df5b070bff5a16e46f59e322ff599807ff594cf7cf55fe643f520da71
  | 7, 39 => 0xfff4d476ffda8ceeff83c604ff7c74e8ff557115ff4e2f65ff39d38cff3093a7ff1ffbb6febd3219fe9d9847fe62b6b5fe4a53e0fe49442dfe11fa76fdfa5803fdf86068fde106d9fdc6630dfda5812dfd76d1cefd6cde60fd3b3beafd322879fd313d25fd165737fd156a07fcf68fb7fcf1b483fcc8c59dfcc7afeefc750a50fc747945fc65f2abfc5f4c04fc544bb1fc493070fc313471fc18e625fc153d10fc11a786fc02db71fbdf0a56fb9d4587fb93dd83fb75a8f5fb6e6147fb58b726
  | 8, 0 => 0x30c78830308261703050f310304ebd102ed9a7d02dc89a502d9832902d0c14902c4efd302a59c1c02a2a010029de349029d2f5302975f78027dfe6f027925ad02720fb902369055022f5b96021c73e40218617d0210806701fcb17901f4609401d02b1401aae09201a69e6e017e0a0c0171736701635d50015d2f05015aa3b101586bd3014b17eb013b14de01327f0d012102db01112eb40108f4f500fa056f00f377db00e34df100e30b6b00ddf2a300dcbcf700c3de1600c272ab00b3358d00aa0da100a5eb0a00a59a77009cd4740095ba1c0071fbf90066c6ba0061591c00470d890046f3ef002cf9b0002c5101002744610022d0dc001c5a73000f54d3
  | 8, 1 => 0x5fc764905caaed705af4b0505ab8df505a75f2e05a733cd058565650578463e056f4351056a4217056072cb0557269905532fdf0547bf9c053e2f97053879fc05362371052b4e83052a474c05251eed051b10250513aa4e0510be8305069cbd0505070104f91e3204e8245604d39f6404bfb08a04bf23ab04bcb8c004adb1d80499336104988495047a8c3d047956e3047466d60453027204512b5a044ae36a043b8341043a36f904394ab1041afb8f0405924503fc77b603f0adab03ec781103e92da003c88c21039daa680397211f03820e3f0372146c03636395034fd8c7034cc0f903428b230339762a0326d9510323f0930323e1d1031597300311b857
  | 8, 2 => 0x92c451c09173c0f09169def08ebaecd08e5cc1e08de029708d84d9308cf885a08cce1a808cbec6308cb3f310896de45088a13b3087d84110864c7d60860bcea085dbe650840cc910833f08108084ff207fdcc9407f5809107d9609507d15f1e07c5b7fe07ab74d307ab2145079fc8e607931375078c230207794a86077240d407717bd0074f616d074bc3f7073833f20735fb68072b9f380728bedf071cab2e06f975d806f6691606f64b6606f4c69106ef223006e53df406d17a0606b357c6069fcbed069910f8068b461f0681cf71067eb11706702c4b06642aaa0657e5fb064e1bc70637f0c0062ca3f8062c88ce0628a795061f0a4306182c4a060a760b
  | 8, 3 => 0xc05fc2c0bff3c920bf8d0b30bf2cb5a0be4c4570be2b01f0bde40b30bd45c120bc5feae0bc2ea140baa3f540ba6a8680ba121940b9e0ede0b96d7c30b8f56290b8663100b7b57a80b673a490b5bcc600b4c52df0b47de350b46d9130b3b77080b0f066a0af78b400ad774c60ab6fc2a0aae70010a9ffba30a954f820a9406040a8718100a7efb4e0a79ceff0a6bf1140a63fd8c0a5de0780a5b38270a4d41670a4450ea0a39349c0a2aa3810a28189e0a23dc700a21f2240a1bcdb50a19d1db09f055fa09de22d109d71f7b09d0e1b709cc29ea09ca4fe409a383c1098abd560989a47e097aa460097854f5096cbf330959dc92094fb51d093c831009380fd4
  | 8, 4 => 0xebbf1ec0eaf769a0ea51d1e0e94c3770e8a2c390e7ab16f0e78a3750e54e01d0e334f710e2e28580e295dc30e1ce39d0e18f6470e150fb00e0121850dfe64320df4ba580df195df0de3c5190dd456970dbca4600db099bc0da56f990da26cfa0da1d53a0da0a32f0d93f6b30d858f770d82bce40d7648900d75b5520d721e660d70b5750d593ef30d3268a60d2bd1710d1dbed60d1b66ed0d19539a0d0af0220cecdc840ce15bee0cdc48880cca3e1c0cc3faef0cbffb800cb70d590caeb7bb0ca80e5d0ca7f0250ca328a80ca057610c8832d90c873a630c657dc30c5d09e50c5cb3720c54aecd0c51f0e90c50b1400c4a50ac0c4935a10c196e4e0c131fe2
  | 8, 5 => 0x1219ff0612133409121290d71211372f120d0f3e1202089611f9ec9f11f56dd811f2fca411d21eb811cce27f11c5c3ad119a690e11924d13118dadd3117a77471177082411592d33113b996a1134d98b1128b68d111b32131110dcbf10ed4f7510eb130e10e1377e10a40eff10a0c6fe107f1c65107896501049e86e103e3b6d1034997b103117df102d0207101a47cf101235fd0ffde2c00feddd780febe2800fe8599b0fe4afc30fd6ec0a0fc52a140fa587880fa15c680f9e8f860f8f32d10f8c000c0f8842c90f7d4bc10f7d3e3f0f6fb1d50f68e3150f5d9a230f3fa5900f3bcac20f2b82400f2450430f22eddb0f05a4300f0172b10ef6dbf60ed7f6af
  | 8, 6 => 0x15dc4b2115d5932115d10ff215ce0dc215bbcae315ba2f4115b1ecb2158ed35a15638d1f155a2c1b154f37651519ca3a1510244b1505be2f1501732614bec49b14a6f4fa14a2b1a6149c24eb149c0fbe1495e8cf14880ee2147b640e14759c3514703e5d146e22ba1456dbd1143fa0961439cde21435405114273746140f39cf1407855c13e6c69513db892813d619ef13d3d28b13b982871397c04c138108e913753dcd13571c9c134e95b21341c59c133efebf13393620132a8c15131e30fb13065eb412f6652a12c3d6b012b72610129a4a601272f96d126f84fd1260951c1257d2d6124b448c1241861912409499123fb684123b413312373fbc12209f87
  | 8, 7 => 0x191da0511910402618f7057518ee21b718edc86918dd960718d9abf618d94f5018d598fd18d0ce2418c2f00818bfd75618958e7118932415188a691618734bb3186c133618539cf4182e121e17f646cb17eef48517ec302c17bd26eb17b37a9617aa458417a70062179cca27179a2e9017903a5c17707bac176efa59176c71e217637dfc175d1aeb1752937f17504eeb1746b4041746272517344040172da9d21720c06617018fb716f3113216d3f5c316c720aa16a50caa169d2a4e169c26f41691340f1689793016775d8a1660b00e166030cc1655c4f9164f7e60162253b0161a7094160ec3fa160d6be215f204bd15f1c03815e3158115e137f715df1a02
  | 8, 8 => 0x1bf3c2ad1bdd72051bd7173a1bb53f7d1bb05dac1ba9ba2b1ba5fb211b9f82841b82662a1b7c610c1b70f9b51b7090891b68f9151b5837d81b53b91e1b433bd01b3048661b25e74a1b25e3651b2556861b2491ea1b0732201b02b2151afe9a501af7d7731af16a911aea655f1ae68ee11abaffc81ab019921aa90b581a8f536c1a887ddd1a8734c91a83ce1a1a7846ee1a68e0fe1a60640f1a4b92a21a49e2881a26cf981a20fa691a0bfe2c1a07b38819ebb32b19e4add719e424d019df2e5119d040e319c3e75a19b7b8ff19b0a43f19874f1c19843580197d6c901975261e196a6b27195c3b811951bb94194b8a73194af0fa1942bc80193520121931cffb
  | 8, 9 => 0x1f5abd111f3886711f35bb351f1da4931f17362a1f0b598c1f0388d61ee42f771ee3b6ec1ed7b4ba1ecb5e7b1ec8eb421ebbcabd1e9de8ad1e78df491e62fd7b1e52dfea1e3237461e3004351e2705c91e18b7901e144e8a1e098ee31df4b2581de624271ddc3ea41dbba91b1db7ffc01db176051da9d8221d99665d1d923ce61d70ff761d60b0171d5d50931d2cf3d91d2a2f471d2790371cf81ba61cf28c081cda91fe1ccba3cc1cca14431cc75f081cbc460c1cb620801caf01861ca7f2821c977b241c97209b1c7727701c74c8ec1c6ed24f1c66d6301c63ebba1c5eb65b1c431f2e1c429a3b1c2a756e1c243bfa1c1b4f211c1691e51c0bd0931c013c87
  | 8, 10 => 0x22deeeb422d2b22f22c7e03722bbb9b722bb9cf522b6e41b22b4058122a868f022a7f7b122a71c5222a61837229e3b6e2283ed732280147b227950df227452d52271ac23225fee82225bdaea224ee17e22224e8c2221f485221f0a0f220e880d220429ba21f38c7a21f010fd21d115d421c729e421bbdc48219c27da2166e89d215a755f2158094e212a090721276e82210c233a20f1e79120eb5d1820dbe39720ccfd4b209f67772086e9f02067feb82059d25b20439628203d07cc2031459d202af70e20258fdf20237b921ffda0cb1fe014281fdf7d941fd806cc1fd768871fd2f20e1fd131421fd0f8631fbb4a991fadc5b81fa119121f9a4ca61f8cd6e5
  | 8, 11 => 0x25be38c925a19b0c2572b3382569af1d2568b426255acdfd254daaeb254d36b0252fc8e3252f32f82529d72725214dda251b255f24e888f524e0418324dc59f324d7111324cc8f1e24c64e4d24c24f8824bb12f8249d6e3124938f53246aa15a2466bcd5245ddf6c245a2dcc244cc72724345c57242be8f0241ded4d2413b64e2404810823f751b923e4a4ca23e1890623e0f56c23daaaca23da6d8b23d50e5023cf6cdf23cd086323c8f7f123c29ce423b8411223ac3df523a3859e239796732386adf623779f5823731e15235aea972358a571234f59c52342d5472337f35b232de4d02325bacd231d1f70231aefbc23101c6b22edca3d22ea88ed22e3ebdb
  | 8, 12 => 0x2890b0e7288ee42c28888c362874ea402860bc672858136c285801d82857c2bb2855113c284b57d22848ff492841b6d2282bf688281678b2280ea9fc280a253e2807213327f1c34427b98fbe27b6e81827b4f14527a1cc45279fe2c8279984d32794fd1e2783a7e02778e1a727553f2c274ff4692744e97d272313382721465a271ea9af271d751a271722bc270f125c270d96a526fc9faf26f0692126e8267a26e19d0326df9b4d26db30f226d2f08826ccf99e26c85f7126bef7aa26bdb87f26b84745269334e22690fc07268c68d32669b49e26546915264fe52d2646a2a926437921263d18db26270ffd25f3de4d25eeeecb25e8f89625e4b85a25d10b06
  | 8, 13 => 0x2b0242992affad3b2aff62512afdb1882afb0e742afa62812aeb6f7d2adbcf102adb030f2adaa06e2ad8f93f2ad09cf62ac1a7b62aa290802a96ca4a2a8b34702a8355262a7d6ddd2a76ce062a712aca2a702b682a6eff502a5e4bb62a4383fa2a3e239a2a1d60cb2a1a81902a0ca17b2a05758b29f5fdd329f3755c29ee9af729d7526529d6b46329bd37e229a39c6f299e9753298fe0be298988ad297bb6852975bcfe296eb5a229697d8929644aa429529b7d294d96ab2946d30f2932bdad29324e152931f1682930456f292df8222918378929007d3b28fbd8c728f72d0928e7b38828e7344628e68c4628d33cda28cdf5e728c8374128bd936c289f0a30
  | 8, 14 => 0x2df7fd2f2de173152ddabc982dd52d342dc4ee1f2dc3e55d2dc06adc2dbc729b2db681c62da1c63a2d99dce62d8ef62b2d8c1ddc2d89d7ef2d61183c2d5e4d022d550f802d35ae4d2d33fffc2d2eec442d274a572d1d675d2d1978e82cf879fe2cf766ea2ccc113b2cc663a72ca8f15b2c9301a62c8eb1fa2c8c02542c76f7452c7318d82c6fd17b2c6d18702c6631cb2c5edd722c4e53372c37fe822c37a7b92c33b6af2c24d2f32c17e71f2c06cf112bf840092bea9bd32be9dd432be00bae2bdfe4db2bd28ded2bb87f482bb7946e2ba727992b9a38532b7ffa012b5545fe2b46dad02b2807ac2b1be9e42b19616d2b15ffb52b12191f2b0f694c2b0cf2e3
  | 8, 15 => 0x305a1aa73057e6f9304a7ab63049c22330458e9430427d5030427835302d3f1d3022e3d3301f00e13008f9a53008c6f230032c5c2ffe46962ffaccda2fe7b3912fdce9242fb3b6132fae93b12f8cf3342f8555272f5117bd2f3605002f2ce4cc2f260a312f224df42f0a37092efdfad82efa42272ef080002eeaef342ed4a3632ec417362eb396662eb0efaf2ea7f15a2ea2529b2ea224bb2e91da572e90878c2e8915132e8840012e8767582e85d6ed2e835d862e7a726a2e6fbf642e6ddd022e5c05872e4d59812e4b87842e4918882e4244322e3d83a72e3d3d7e2e325ed42e3174ea2e2669c82e1fe2e92e1c0d732e041d9e2e02e5752dfcd5272dfab8e9
  | 8, 16 => 0x33ff503033e25bbd33dd0a9933b44023339326b4338c34f3337f03b233621b0933598484335400c53330471e332d59733324121e3310c8a933033c3632e628cb32d5534532baa7d432b8491732a99990328a235e3288294f3283b8b4327cfd123274b5a032557c9432438845323109f432215020321af59832140b6731d72c9031cd2cc231b9ebf931ac5d6c31a9088331a8853f3197c5623193fabf318ea1b93176ec203161573631577482314d36f33141e7283136e0b93129186d3111062a310e5b59310a9d13310568593105214131036eec30fd4b3330f680ce30e688fc30d9e36430cb52fd30c1874830bd60ee3088088d307e4f34307bb90d307703ce
  | 8, 17 => 0x3749c00e374953023746408c371507303701c2ed3700099536d6492236ccb0d936c4d66236abf7b236a9fed33690db66367118ea366e796f366755a536650291366111ba3657d75e3635f695362c2de9360b6a1d35fea2d235f0d1e835d682b235bbb09b35b501ad35b202b035a5b569357e71df35718c67356aef553568cbd335552827354ee3b1353ad8eb353aaeb83500545934fe753e34fb564f34f6c0e434f1c5a634ea2a1a34e557d934e2559e34c8e31934c5555e34badf1334b18b0734a9520634a60d893489f4cb34881a82347febe23479ecd6347299f2346ac265345e4f8a345b97373446ab2f3442dfc2343d60ba34341de7341521d83403307d
  | 8, 18 => 0x3a827eba3a6b17233a537be73a3349ed3a2e2c183a1a750a3a1308193a105ac13a0aab5a39ddd23339da04c339d9781039bce0e439b8683d39b3e36439b0ebc339a92b6a39a7cb8f3978cc513968a07d3963c84d395f41cd395529f0394a527a394a2f0e3944bbf93929a071391d395e3908820a3900ffc838e877c838db6c8f38da85b038c41c5538b0240738888167386f3f133869762c385df510385c23e938479c97383b808d383464c83831e3e0383132a9382ed966382c70bf3825f5a63824f6b2381df15e381871d837ef2acd37c285f137be323837b1d4e837b0daa137a754ad378aa34737742e31376e6399376da17e376d5ad8376c2a163766e2b2
  | 8, 19 => 0x3de9dabb3daaba523d971bcb3d865c5f3d57fbb23d429f9a3d3ac5e83d3284c13d19fce33d0a58a03d0471573cf3c29a3cf1b6e73cec8d3d3cdef4923cdd576d3cdcc8b43cd859c03cba9bf03ca404e23c9a846a3c87d0b13c8353973c77a8233c60ba0e3c4d92113c4be6dd3c4be6cd3c2d39ee3c23ed5e3c1ebe6e3c1464d73c085b1b3bf226a43bf1967f3bf143473bee47303becab173be531753bdd71503bcdd6893bbb90543bb9c1273b9c84bb3b6aee903b5ef4333b4b59773b30976b3b2882633b260daa3b10be5f3b073aa93afc68823af777e13af589933adf38f63ade13b43ac5d0cf3ac240543abaeba33aa9bce33aa019b73a9eb8623a9634bc
  | 8, 20 => 0x416d0dae41696226414bb2e0411d2f62411a128841156fb9411142794110188d410cda6741063c874101762740f555e240f4e07c40eb757040d75da540d45cfb40d3487c40c7e70740a7b7bd40993209408baf9740571a604053505e404bf1994035c6824023e6d04017cbab4004691f3ff282063fb11c053faeb5c03fade04f3fad05ea3fa2e5723f64974a3f418ab03f34d8fe3f30eb733f2f71853f2a697f3f2081f13f172a5d3f0c86593efdfabf3ef803273ed7c3973ed0feb33eb7d03d3e9051693e7f68783e70b6583e6950813e5825773e5120233e40b5f03e3add083e37de0c3e2fc07c3e2a30973e1f6f063e1405423e0ea22a3e0d74483e0a3bea
  | 8, 21 => 0x44a1f91244937887447f6ae9447b70454477653e4460ebc44434f2e1442b20fa4428baa84413d60e440fa07443fbd44543eaded143c6c9b843bde43343ba498243b01be743af686843af35e243a00064439b7d0c4393dcbd4393ae564393949f437cc8f843773afa43750b2543531b7f4350d5c7434fc19443487e6f433f30104328eb0143258224431f28da431d89ff430f921042fb930f42e8b7fb42e03b7242dd2a2042d5739142cb4933429d4fbb428fca6c4280c0d64269314d426469c742571c23422f5b404229d583421dfd194213ee5142124b39420c639641fcdde741f11aa541eeec3341a7a874418c3616418685b3417a2bbe4171ddaa416eea7d
  | 8, 22 => 0x47fadc4947e3347c47d4be8647c503ce47b99dda47acdf5f47a2c11047956937478e97c94776055047727273476988f6474b139e471973c9470d96614707442047003fe246f28bb746e2518646d1442a46c3acde46b5d263468eb2214682fc08467d24f346710d20466bdf3046695f374664107a466054f7465f83814651c31f4637cc214635f11e462aea09462aa3e4460904e446076685460539f445fb33ad45f9cef445f8548945ddf97f45b45ced4598fe6e4598dbbe458a3fb0458825a6458622fc4585bf80456f8706456b0a56455f9e1a455c56bf45454c154541ab4e452cbd4a451a2ef4451126d8450c4f1944e3d04444e140b044b5989544a2f825
  | 8, 23 => 0x4b322ecd4b2c95774b16c4f34b05e6c74aed8a864ae7db9f4ad626ea4aacf9204aa16cc64a9f75524a90d7094a8338ad4a6f63944a615eed4a573f254a42a46e4a3e12424a23df5a49eabce249e8c89049e3e73d49c5ad0549bffd7f49a7f6d74999d4f8496ad1eb49625c1f495d4c9c495687a6494e40344941236c493b8620493a647249396d494915b286490c96d048eba98648e8153448dfcd6948de9b9f48de2bff48d6cce948d1af4748cbb38b48bdf57248bbc46948a5ecdd489ccca9489b101b486f50b5486efc18486be4e8485d33564857b3354853c51748471d1648404e564839062a4836c082482cb8e348242b22481f881c481e684848123a78
  | 8, 24 => 0x4e95e4e64e90170b4e8442d54e7811204e7808804e6c34ef4e6526ab4e6151544e5b5c594e4be9644e4ad8044e2749ec4e21d3cf4e091c914df77efa4ddf85244dd454444dd2d11f4dd25cf14db9ae1e4db85aed4d9cb7bb4d8b8bdc4d663c704d4cd4494d437a904d3e8f504d3c7bfd4d372ae44d2d11b34d25bbdc4d0d0d144d0841cb4d01e84b4ce8e7974cd61f6c4cb84c534cb52f924cafc42b4c8a18b64c5d13924c43ad614c3f6f5e4c3c51fa4c38a90e4c197ce34c18358b4c016d844bf821fd4be6e82d4be612774bccc1914bc61a9b4bb4ed494bb40c424ba38a8d4b9f7e474b8f85844b8f38e14b8a62ac4b6f7b424b68907f4b6359084b372781
  | 8, 25 => 0x5268e6d05256f7ce524b64505235b93a521aefb4521761095205269551e3592951dfc00d51db8a7351d0c5c351ba63d3519389d351878a6d5182c029517fcbab517a26445176378751669cfa51629b5d515aed875155a51c51430ff25110ebd250ee684f50ea69ea50e9642050e7646950e72bcd50d7111a50aa4f9e50a4d410509fcdc250945ef3507bd900507b25e4507adb28507a64565072e5bf5053d89350502a6a503ce67f50382cb0502c8cf050273b6750256dbf501e1f45500d5fd94fe334b64fe0a1b14fdeff2c4fc7e5404f78a1d14f6fb84a4f6eb4e54f6a6fb34f51db7f4f3403454f1656e24f08081a4ef1a10b4ee32f994ed6d3494ea9580d
  | 8, 26 => 0x55b34ba6559e0a305596958a55844cb45582968955820edd557cafae55725fc8555e8ba2555cae5955271b4954f6868d54efa2e354cad82554ca25a454a61a48549a7d3f5494c25d5490e1035489b3a95485dd1d54781e1f54757e095467d907546571705460c2dd545bbe7f541bb4f3541a4f2f540ebe9453fd4ea653fcee9b53ec8f3a53dec60153d3559b53c7a57953c1bcd653bfd11253b9ee2053b3714153af9a6d53a814db53a432dc53a3c5175376a9555374cc73536e0dcd535ba54b5342d4bc531d96cc531c165c531b31dc530d6af852fab04552eafc7952e9867452e6ff1352d7a9b552bd72c352b2285752a405ec52932a15527dd90652770ca6
  | 8, 27 => 0x599394eb598f6dac598e479a5980968a596955005961c5ea595e47de59564cab593efe9d593ccc4d5933d2b15911975d590c3d0959006c8158cf784358ca615358bcf49858bc3d9758a2985758970cdb588fdd5c5881e54d58701064586cdc5d58574d80583456f6581321fc5810bd53580d267657e05e9957d0495d57ca25e657c64b0657c2573057bb3e6f5799cbbf579352935781780057803faf577cac465776b7d45773774e5767a90257071c3856ff797256ef368756d72ed256d465f956af231b56a0cb6d569cf8bf569567705683d8715680bd08565d08675636272f561be575561620d85614e89b5603014d55fb140555f5e25955f1362555b6cd14
  | 8, 28 => 0x5d1034e55d0ea4075cf63f015cc896355ca815a85ca4974f5c97f14f5c9330e45c8a451e5c8529465c844f445c80522b5c6904035c5c0e495c590f1d5c539b3d5c4f4d0e5c4a31de5c402b015c2efa515be034cc5bce9ffe5bcadaad5bc826e65bc1c96e5b81b7ff5b60bb865b5efa375b5e63335b5bdba75b59ceea5b5928855b57bd1a5b5315a85b47ba4d5b1e66805b0c58575afcb76d5ae1912e5ad9f5405acf71865acaf7bb5aca1dae5abdc3fc5abc8ed05ab4e3085ab433ab5ab1a4e25aa9b1995a9d78765a9906085a707b9c5a33e2d95a3040f15a2ffb245a2ada0659f187af59f0bc1459e8409059d56d8459d3cca259d101ce59a75de3599837ba
  | 8, 29 => 0x60c9f08660c8612360bf09df60b76547609dad4e609c619f6098f24960545adb6052e3b8604285a8602d6f6a602d2cf6602a5e2c601fdef6600e29b2600b85a55ff8b19b5ff3f4115fec71085fe87a4e5fe5ed375fd8f21f5fcb667f5fbf91bb5fbe2e5e5f8f45455f6763475f5d42535f3a5e8d5f380c925f34a0c25ef7605b5eea19395ee675c95ee0a42c5ec672d85eb2d6525e94aea15e63674d5e5cd7e95e5b13625e46c38d5e26b8435e1826665e13123a5e126bd55e01b89b5dd771065dd49e685dcec0995db279ad5d9b7fe45d8cea415d840b305d7ace375d7a750f5d6d76fb5d6a2efa5d54e6625d5432e35d4884615d3ab0c15d20b1e85d15b46b
  | 8, 30 => 0x642ae2ac64243262642007c563fd19f563f4d28363efaefb63edca6b63eda07463ed23c863e76ee963e67dd563e0daa363d7187c63d558a263c6ae0163bac07e639a9b8163720e81636e74a6636b17f9635baf1f6343e9946334a95e632bd78a631a843762fe35ed62d72de462ae3ee16298e33a628cdfaf62880d396279aef962615928625b44d56233fa9c6231b0706230799a622dadb1621c726d620695ee61f7930961f37fb461e7e5b161c57fc861c56d4a61c2495961bb444561bb06bf61b1a76a61aceed361ab4a42619978a3619032796188e3d561863d23616c19a26136df8c6135d6cc611456b260ff0bfa60ed4bfc60e2837260deeb1e60d2ecde
  | 8, 31 => 0x67d2091867cccfd567bbfc2b67ae9e0967ac21076776a65d67727dae6769e3cf67617c59676080546730d23c67283677671bb23367171451670b06eb6707252266f1fde166f193a866d0dc1366ced04c66ca865766bb1c1a66b65d4566ae15d366a86a51669617766687a20f66808c6466779178666a624e665d8cf16654edf76646d48c663a74bb6638837d661fac0866183b8a661830c26614f26f65f9f29b65ef0a3065e6547d65c7e1fc65a49a4665926752658606406581b3bf6555db3c6544763d64f32ae764e9f26f64e7d4c564e3449d64d2c9c964c0969464b2fce36497dfe26491e581648e8b5d648232eb647e4f74646632236451c39b6435a184
  | 8, 32 => 0x6b20c0596b2066d96af49cae6af397156ae95a7f6ad74b336ad045df6ac4a1e26aaec9536aae5cd36aad1ab56aabc6fb6aaaf77d6aa615616aa2202a6a9d8ccb6a9c940f6a943f436a8fa6686a7ffb3c6a66659e6a660ada6a4eb5116a4241e96a3ab10b6a3a77e96a2a09c26a20cf396a19a41c6a1288ae69fa7ac869ca042269af3f15699e25b0698e072269867cec69856c2c6983c9a7696016006945c2eb69383a4b69327c376930dcae6923a59e6916c18069109c2c690adbeb68f1b69568f1164768e9346f68d7318068be2e5c68bd2aa968a9e19968a6bd66689ca85b68966bf4689287d6688a04c76878399f68482d78683daa34682d4da167f202ae
  | 8, 33 => 0x6f1148986efde4136ef820296edc2c346ecb19bd6eb8d5ac6eb4e67d6e9519016e94ff426e9105656e896df16e494c496e48bfbb6e43f4c36e35ab7e6e2efe896e25bb126e1219f96e0776656df867fe6de934636dd9aa296da7bb1f6da569fa6d80bc2d6d6fba8b6d6dc8156d5214a76d4c707f6d390e4a6d2505ed6d247bf06d20613e6cd804e36cd6d0886cd0c5446cc4dae36cb9a2316cb792cc6c81cf0e6c72de026c72d69a6c6fb5386c5ad01c6c5805486c27fcf26c235d6c6c20fa646c0d05a66bfbc2496bfa55066bf65f826bf2f1a56bdbd5b16bd4735f6bb97e8b6bb218d26ba28d866b8b88456b689d906b6562126b62e7bd6b4dd3a16b38544e
  | 8, 34 => 0x71fe00b371f582b971ebfeef71e637b871b6dcaf71b1f0f1719cc80c71885ba17184995b717d0e53717a9ce571547563715361f4713e067c713ae514711aac79711072f0710cc4ed70f78bf270ec942370e8b93d70ce896f70c2528770c0b9b570b1b6f870afbb0370a9a25c70a7cc2c70870aa770768266706ddfd07065a5b37060fe6f705e7480705486ee7054333b7032e843702c857f70214596700166666ffad12e6fdcb9b96fd3740e6fc511846fc276ee6fbaeb326fb8e0a06fb0e3a36fa6ba796f97385f6f9148336f8b9cc86f81d2e46f68d3f06f52af216f4e71fc6f4b77f86f49bb5f6f3633c76f311a826f2ce5b16f2cd49a6f1d8aa56f15793f
  | 8, 35 => 0x757444b8756bb9b6755abed87546e97a7531b14b752fbb71751288c87512187d75032dae75021fba74d754b774be503374bc9cb674bbfe4274b4554474ab520d749e1229748f851c748d65b8747ebf9a747e59417469b92774628e77745efa74743da3e1741c916b74159a37740fe74f73f5bfea73f0d1c373ec172273d806ef73d7633773cab93173bde30673af5d56739e47747368864a7363f8c07351e4327348aee7733bdd8273331215732fca14732ad8e07318b350730e1f7b72f87ba872f0848b72b161a672ad4bc1729b6c29728f1ccc72700fb6726b903c725ff599725392b6725000e5724009b57232599f72311bb172298e4772160f2a720c9922
  | 8, 36 => 0x792ce5ef792037257903cd3c78fe94f278f847ea78f4892e78f4551e78e4906b78e194e878e14f1b78d7f7ee78b3b9e8789bf5e97886c17b788694917880f61578806c46786b3d53783fc7e7783b9a3b7831967178301489781059d077f6067777ef16b077e9bad477d70f0077bbe0ec779d1267778e24de77714a89776cac107747e19e773e7652773ab2ac77078b9676ec24c676cedd8776c95acb76c77f5376909107768a7e0876895844768762007679daf5764e00ed762e0c0d761dc5b2761205aa75fe9cb275fd929c75fb33ec75f3129275e64f5475e2b29975c8ddcc75c3831a75bbacd875bb2dd475baa0f575b98f2b75a9ae6475a3384475799391
  | 8, 37 => 0x7c4715c17c3f77617c28ba787c2841087c146baa7c0c6fa67bfe3e467bf14ed67bebbd347be41a0c7bdfa6b77bda8d897bb8a9eb7baffad47ba16da97b9466df7b92d5907b813f257b6a21427b6819947b6077cd7b5fd13a7b560a617b51f31e7b47cd617b34b1e67b2dc0e07b2c7ca47b203d147b198b507b18b1f67b013c177add67d17adb71a37ac3421a7ac057a47a8befc97a77b7597a72d5957a680ba57a53015b7a42d4bb7a3383247a3241067a2bcd3d7a1fd8937a1e2ca27a10591d7a0ffc247a09111179e783ce79e5ed0e79e22ef479b3824679a6e226799de356799adc397979015b796481257962f8d97955d3c67942065a793a874c79340fc0
  | 8, 38 => 0x7f3f81907f3d0ff27f3877d07f268f837f088dae7efdd5657ef8bab17ebe636a7eb6b1617eaf4f5a7ea086a07e9dc4ff7e9c3b4b7e9a19777e8856ce7e82c5c37e81ba8c7e71ed3b7e6fd7f17e62d92b7e57bca27e36f3d87e2d644d7e2c61a27e2c23267e14962f7e1355297e128bbf7e0265bc7df89e587dec2ac57dd524187dbc0ab47da222887d9472957d8eb61b7d87d1b17d83daf77d83b9e07d7fd35c7d7e53877d7ca8ea7d5160377d4c2e8a7d3e2ec17d35f7fb7d214ef57d1637df7cfd474b7cefc4f97ced69187cd5b88b7cd51d1b7cd392e27cd133b37cc5b8797cc3bfcc7c8e55677c73b0ed7c70ba747c61fba67c613ad27c6025767c53095c
  | 8, 39 => 0x823b06f3822ecf42822e6658822b7eb582184bad8209e37d82047dff81f1bb2081eedb0981ed97cd81e9bf0281d40b4281d2b06381c8f63881b18e5c81ac6d2b819c7cb9819b4dd4819563ee818b24288166318e8162440d8160c7108159c9f0814bb58a814057c58133d0e881287f5181224662811c1c7b811b9622811808df811086968110716b810e2bc380e4ac9080e08d5680c5724280b846d480b4e7ec80acbe8c806af3f7804d9e9b804a2b32802abf1d801fe71d7ffd495f7ffa33007ff4cb8f7feb9f077fcd51fe7fc206b97fbf80aa7fb9bcc77f9d99937f94a3ef7f85803e7f7f57fc7f75a5487f745b8f7f5f085d7f4750467f46650e7f416120
  | 8, 40 => 0x85978d08857f7f228576d99f8571197f8559be488554f5ba8549feb285344f3b853203df850f7b64850a06d4850575d78504ac3284f3962584f293b684efa0cc84e7d49f84e7595a84cf6a1084c6208884a4eb09849c82bb84833e2e847db8f5847d64f5847ca0d884637ef284626a91845ea6838449d78e84429bbd840d727e83d54d0283d3faf083c88ce983c2820983c1e88e8395c7aa8393fbe98372a18783402a788338ba72832b476783284efc831ebb7283165684830c0d508300ac1582fd649982f89c7482f0f98b82e5411b82e3995482dfebf482c328bf82c140f782af60f1829de396829b9cac82914418827b6aac8261f52482497a6882494798
  | 8, 41 => 0x8866b801884fe146884bcc35884b01b4883a55438817c5c9880c2b76880a733887f5815287f4a7d887e6404787e42b8a87de08c687dbd9ee87d7860087cf8a4d87acd97587a117ef878c21d3878bfb77875bae168759c00d8743a030873b58be873269d7872a61d1872515a38717e9d386eafa0c86e8cd0d86e48da786e1cc5086ca8c4986c98b0c86c69ebc86bf8d5c86a5ba6686a56b33869fdd59869e22bc869c1188869920c3868f88e9868e9052868654cf86793c2c867094fa865a3b4c861b17a386187fc785fccfc385fc626c85f3be4985edb16085ec7bba85e9baae85de5beb85d54d9185d12f3d85d0ace885c2e0fc85b1dfc485ae90ee859f1f81
  | 8, 42 => 0x8ba1038e8b9fe7308b8bcb3d8b8b582e8b88247f8b5bf5698b50c05e8b44b64e8b3b14698b32b87d8b22fca68b22cf918b18216f8af398938adaab9b8ac29db58aac21898a751ede8a72baaa8a7231318a70be4e8a5c8ea98a4fc45b8a43f45b8a3647cf8a15285889e77d7989dfc20289c8232089c4cbcc89c1a69789beda6c89bd2cc989bb54a089b2bcda89a793fd89a2105d89933edf8975cd57895eae83895b141589524669894ef71c893753b28936233589361194891d8b7389105bbe8901cf9588e80cda88e56cfc88dcbfbf88d54ffe88c55e7d88bc87d788b6131388ae99718898ee5b8879752d8876ed7a8873bb70886d52ce886a77a38867ef2c
  | 8, 43 => 0x8ec22a088ea6ea358e9b872f8e6191038e592a808e58f7a88e44e05a8e3919328e2871238e23faba8e1a1b718e112fb38df457b98df42eb98df3f5888dcd51048dca6e2e8dc881bc8dc5918d8db7d4208d66a2f38d5f69048d56ce2c8d475b1e8d46be5c8d44168d8d2a47b48d12f3438d0c0ffa8cffaea68cfe0ea98cfa5a658cf9d90f8cf611168ccd26b08cc835438cc315638ca4821d8c9249828c86487a8c83f63b8c781dbc8c7705a38c6c76ff8c564a1f8c4f36688c4e34758c4c822f8c3a85c08c384a368c32a5758c2991058c2277ea8c21acef8c2051478c1f48eb8c1b75c28c16898a8c04c0148be889c68bd594e98bc0ce5c8ba8fe128ba73a9f
  | 8, 44 => 0x922b5c0792249d0d9222e7709221fbf8921783b4920179b091fe177491f3842691e4aaa991e3e36391d9512d91c87a9591c8649a91c6b95791c0c81391be86f391aaef6e91a58de3919b42cd9181f26e917d77d0917bd97b9129987591142daa9113a2ba910f5a489106b401910154dc90f85cca90f4531390dec01c90dd3e0a90db6d7e90bdf75290b3651c90a84da39083b17e9078182f90732e3f906a361c9065f43090623ee2905a3ba89039af9890364cda9025859190182974900a93049006d6d68ff7fa918feb0da38fd4b0ed8fc45e2f8fb965108fa19c7f8f866a008f6c668d8f5a965c8f46f75d8f3b0b718f1b3b9f8f1981998eeb1b248ee2244a
  | 8, 45 => 0x94dd6fc594d9344394d28b5b94d04b1294cfe73494b2822f94b0f70094afbf799492947d948899d3947d6ee994731ca2945b0ebc9457558d9454cccf9437885594358c069427921d9426e78d941f92db941c6768941bcdd89409514b93f87ee593f3f95593f2ee4f93e2dbc593df692593c75b3f93b2d71893aeff8c93a009409399d9c793952f3d939143e0938c4e499389fcf1938075b4936e5d7d93576bab934a891e933e587593397c209334d6a1931dcbd693153cc492fd84f492fd2cc192fa9e4192efb1c992e7b4b392e6ea0f92e2bdd692cce9d792c520d592b7599292a558f892a2fcae925f47ca9259a6cc9255a6af924f72549240c041922ec67f
  | 8, 46 => 0x9853caa8984105c6983a3e1d9838e33e98367a3f98258e8498106e7d9807a3a69805368397f6c71997ef80ab97ed462197e22b8d97b012a3979656a29781d7ac97736b9c974eb3fc974ca0a997332a149718f7e196ffe1ce96fad67996f0327496ed1a0396ea826c96dd808d96d0db0896cbaafd96c005f19685308e966bb10b96693d5f9658fa6496540fd19639e8bd963123d29628c7eb961fefa2961e47149603cc6e9600ba9c95fdf88e95f6372395e0a3e695d86e4095c72df295c3b41b95beaa3695bdccd295b189bf95a5beec95a4a8c2959a8758957f9fee9575775e956ee0ff95201e98950c755e950c002895026e2694ed475094e7ba1894deb1e3
  | 8, 47 => 0x9b41707c9b4147349b359ceb9b27f7709af55c1e9af469bd9ae330fe9ad96f249ad4140d9ac9b1cd9ac0e6f69ab4c2819ab00a699aacf4749a8326dd9a8059489a777bd49a7386d19a6a27cf9a667e609a619acd9a6042449a5189079a4fd5ff9a3764269a3275c89a2a925d9a07f74c99fdd0a299f3e1eb99f3538199e9915a99c9740899c635e299bb601d99b6bd4e99b5e09799a889eb99a65d53999f733b9999bb549992412d9991c941998db8769984ee4d996bdb559949cc2f993f335e993a7f9e992cc9fa99054d1498fcd19098f2a0a698f069a098e1e8ee98d62b7398af7a739891b190988ffbe2988a940b98882d2c987f252a986dbf0f986a7f9a
  | 8, 48 => 0x9e58811a9e537a639e5003e69e3da5289e19d03c9e133ac39e1016009e0f56289e0a506a9df864d29dede79d9deb00d09de832519de2f8e39dc308e29dbdc28a9d9df69a9d8d575d9d839b099d72748f9d7168e99d6e1eda9d65f69e9d5de4479d5b548d9d5096479d3cc4809d3c3cf69d25e3019d1bf1319ce4d7b09cd6c7d59ccd976f9cc887c49cbbee4a9c9d21da9c8c2c669c773fae9c6977629c68c3e39c4f269a9c4bcf469c45dde69c38a9ed9c1f48ce9c056bc79bf59c739bf2543b9bee44e39be894109bdb70709bd9f78e9bd982589bb9284f9ba7ab5e9b9d69649b8488b69b777ade9b71dc349b6ca8149b6bc70d9b617c9f9b59b1d59b438b51
  | 8, 49 => 0xa1e20646a1cd3f70a1c22844a1a170afa1a08513a19eebf3a18b95e6a1839bfaa181777aa14f9a0ba141c9c7a13bc272a12f1cfda11191f4a10f323ca109a9c9a0f85397a0e02339a0c0d5b1a0bcdd19a0b933ada0b3880da0a6231aa093fd1da0760c1ba05dc122a05dafe9a057786ba04d868fa02afea7a01b6d6ba0155f75a0126711a0015ad19feec4099fe430419fdaf16b9fd996b79fd627479fa3e6519f9108dd9f86dabf9f6e110c9f6dae639f64d9839f5164809f4ab26e9f22bab29f1f17e89f06742e9eff21369ef636339eebfb969eca2ff49ec935de9ebf4db09eb7efe59eb0947f9eafadbd9ea809f79e9a73f79e975e319e9082c29e74348b
  | 8, 50 => 0xa58229eaa560b8c7a5549f32a54897d8a52e4edea4e5bca2a4ddedeca4d7d29aa4d56237a4c3c76aa4c173b0a4bcc0e1a4bad7b8a48b44baa47d3e6ca4771da4a472b18da4563adea43cdf4aa43c7255a43c5040a43a9643a431f2e8a409f06fa3f36531a3e97361a3e3f14ea3d0d08fa3bc95ada390573ea38d1dcda3892934a385a0a8a366549ba358f3a0a351b39ca3514540a34a3284a32c873ea31aba40a3188e01a2fbffe9a2e7c0c8a2da9ca5a2d4b0bba2be053da2ba9e21a2ac890ba29fda50a291967ea28ef6cea2869f81a27efe0ba272efe4a2520ae6a240688aa23fcbc9a23db8d6a2325e03a22dfd97a223e238a20f9297a20bc3bca20451d9
  | 8, 51 => 0xa94a8339a93a3473a9381164a9165735a913ef22a8f1a893a8db95a2a8dae501a8d12b1fa8b71e3ea899fd2ca894094ea88a3463a884fc08a882ce95a867a760a85bca36a850758ba8479827a83f20ada8386962a8290c64a8249728a80acbe9a7c5d5c7a7af7ca5a782c8d0a75820e3a7510edca725d917a71307f0a70a735ba6f5cb5ea6f39ad5a6d0d83aa6c1a9a1a6bc539fa6b7fd4ca6b7bdbea6ae9597a6a8739ba6a69655a6a2d924a6a132b3a69ea38aa69846f5a6958aa0a68bb86ca67872a1a65e2d6ca6514365a6494c98a643b6bfa636a92fa61f97eba61f83cea61f5edaa5ec9a18a5d0a4cca5acf080a59c310ea59c17c3a5979a20a584886e
  | 8, 52 => 0xac6b1cfbac642b69ac3ce411ac37c823ac34694aac2e3af7ac161a08ac0d3a9eac040c56ac03c689abfc9e5cabf7e5ccabf21edbabe58abcabd49918abd3363aabd02682abc96788abb4e529abb0a81eab7fe486ab6d2f15ab623f55ab455381ab44733aab29a962ab1be90bab16ff5cab105349ab0f30a6ab0e13dfab00f988aae1f4bbaace3e88aac80940aab999d3aaabae4eaaa0d902aa8e9185aa85c5b6aa854612aa838a97aa74499baa6ace74aa692f07aa61763caa5dd96eaa5da8a4aa4ce54eaa463dbcaa3d1f34aa26b892aa246c4daa1d5a1caa179779aa14efd8aa129277aa03ff54a9d13230a9b891aea9aba151a9a876dfa982b900a977dca8
  | 8, 53 => 0xb0616476b05b3f7fb0527dafb01a0fbeb005eaf1affffcdeafd6e387afc077b3afb6bb57afa49171af886092af8218c1af79a737af61ca13af5e5511af549ae9af4a848caf246a69af1df7bbaf0d0ec2aed5b3f8aecaf463aea738a1aea1f090ae929915ae858257ae7ff70dae7c9fedae75158dae680a4dae615fb6ae4c696cae4521abae44f316ae1965c2ae18da31adff40c0adfe7e58adf2a897adcfe131adce1c15adc873f6adb72d82adaacf2fada9dfd0ada99042ad90f078ad65c925ad5b1ee5ad4dd36aad4a3c7ead3efc7bad39f9b8ad2bff27ad2b887fad1dd051ad1739cdad123bc3ad05171aace44307acbd4f85acb0e69cac84d41cac82fa03
  | 8, 54 => 0xb2d48a09b2a750e4b2a270e5b29c62efb28f945db28f4b54b2885e4bb2785aa4b277a0cbb276d7adb276bb19b275a908b2754e97b26dc8d9b267b658b262ae4cb25c9d48b24b2022b2445b14b23d724db22fc185b22936e7b22719ccb222b07bb218acacb20dde39b1ffc66bb1fcf371b1ddadb9b1c5ba78b1c03c6db1aff12bb1a2e8e6b19fa07cb18399dab17be717b1788246b1779dc6b1633ac0b15f34e4b158cc34b13b2561b136b137b130b85ab126773bb117863cb1070b96b104b476b0fb3805b0f8be3fb0f252d6b0e37813b0d8281cb0cb719eb0c9bbc6b0c681f1b0b3a976b0a506c7b096b845b09659a2b087b624b0714a48b06d5a15b06b6b53
  | 8, 55 => 0xb660251cb6568fb2b64c4a57b64645bcb644e729b6332ba3b5f3f115b5f12616b5eca930b5eaa861b5cce227b5aef606b59201dcb5760229b561a01fb55bb435b541a19bb538a613b52e5d5ab4fd9949b4f73e41b4e8b1fdb4e17896b4da6766b4d5cf94b4ce202bb4cb7147b4c4bc50b4be817fb4b8799bb4b636c1b4a0d848b49840dfb490996eb447606ab4379a80b4344b99b417beaeb40a9f74b3fcf7a2b3fa761ab3f71059b3f57bc5b3e4bbfdb3d5f43ab3cfdfacb398956eb3771f77b364ae97b359f140b352f277b340f974b329551eb3269d65b322d2c4b3211968b31b0097b306552db30562c3b3055ad3b2fb21edb2f317fab2ec97efb2df2d80
  | 8, 56 => 0xb9265de0b91c7485b912db87b9112431b90eb8b9b8d20866b8bdaca9b8b7a398b8aa60dab8a3ebb1b8a12a11b885e437b880393bb87c35b6b87789d9b86c6e94b864182bb85897deb8578fb0b848a0c0b83dc5c6b834c825b833f3fab82f358db8233488b8186814b8101875b80e1f22b802c16ab80162deb7ff7969b7f6d398b7ddced0b7c6fbfdb7c21622b7b55258b7a1f54db79dc971b784b497b77fce53b77d9223b77b3e00b777c4cfb75dcf7ab7589c2fb7435355b73e909bb7361517b71f8f8db71b7bf5b718b6bfb6cfc1ceb6cf7ab6b6c3e2c4b6b3b96ab6acee94b69d0daeb68be0bdb6878c30b6863ccbb67b9250b6799e62b66af4c8b6620455
  | 8, 57 => 0xbc8f4f7ebc835da3bc75a257bc6e5164bc62cfb8bc41e8dfbc3882b2bc3660f9bc365ad3bc2ac8dfbc17c2a2bc0ee597bc0263e9bc016411bbe006abbbc864ccbbc22d55bbaaac70bba9a121bba08f42bb9d88cdbb9d5aafbb97845cbb949814bb8ac191bb745431bb679a5cbb454f8ebb3c6101bb2100a6baef1e89baecc205badd825abab08335baabaa4fba8cfdd0ba893e80ba74623aba66841eba64ecd7ba621710ba53823cba476133ba46ef30ba3d9ccfba3a7f62ba33da07ba21799bba0f0bb0ba012470b9f26bd6b9e3fce4b9de4c80b9dd7bf5b98ec9afb98c4859b97cced8b9631844b95ee487b957dbb4b9492099b9405e3db93f00c6b926617a
  | 8, 58 => 0xbf435793bf349c72bf2e94b3bf2952e9bf28a7c8bf279c3dbf25af37bf24f2dfbf0aff9cbf065691bf003007befb7c92bee009f3beda229bbed74e01beb31667be917e61be8ee446be83a1d6be59d6b3be5729fcbe4404e1be3dacafbe3b0f3abe33af47be291e94be1b248ebe137c31be126665be0672c2be03bf15be00d2dcbdfbaf8ebdfa2ac2bdf9f47ebdd6bd63bdcb4261bdb9b2d0bdb6ce14bda949b4bda6d551bd9756c3bd94787cbd8d96f2bd7e55ecbd6f7e55bd6943dcbd68f835bd65b4a8bd5bfe39bd500127bd3a65a6bd27dc7cbd1e3027bd1d57a8bd0157ddbcfdbe1bbce89c96bcda8f36bcceaef6bcbd706dbcb8de86bc99a467bc9995f1
  | 8, 59 => 0xc250149fc24bbee7c23db30dc20b40b8c2055c7ec2054b3fc1f80666c1ef4465c1e5588bc1da9248c1c961a3c1bc6122c1ae1c46c1a79a1bc1a0523bc18604b2c183760bc17f56b1c1768624c16ce0f6c15cb772c15482d7c1482796c1454ab7c1436042c13de003c1354805c1354370c129c664c125d2d6c1203bbac0e3b1fac0d8780ac0bfe308c0b3a373c0aa3cdec0a358d8c0935a3dc07bc497c079ac11c070f234c06b9e3ac0631224c0628d04c05a4efac04feb9ec02da0acc0259a9bc017f3f2bffa6377bfe54fbfbfdab436bfd90278bfd8a922bfd69af8bfcc53fdbfb302a1bfa4b781bf96f89dbf934b76bf5b269abf593286bf49b7e6bf43c1f4
  | 8, 60 => 0xc59ae5cfc58b9ffcc5781e1dc5734682c56d2bf8c56630fac550a51fc5402335c53be6d3c53b2a89c51b1a08c51160c3c50a81bdc4fea445c4d366c6c4d0c6dfc4c0b386c4c03351c4b3b081c4aeee8bc4a5adcac4760afec46b744dc458db72c442ea54c436140cc42f0bcac4191416c3f72353c3d15e19c3d15441c3cd84bac3b811fac3ad7ab5c3abfba9c3aa903fc39cb30ec39ac4cfc391bb5ac38e0f10c38d41f9c38660b6c3827e3cc37fc1b9c37f1c7ec370bf33c35d6d1dc35c2706c3527518c345b897c32b360ac31dbbbfc314422ac30eb99ec30ab975c2fb9d64c2f26ecdc2de5932c2af99d9c282a383c2783e4bc262d137c25280c6c2513e6d
  | 8, 61 => 0xc9510898c945605bc93ddd1cc93a2270c9360d9ec92a6370c925db3cc90b353dc906948ec8ddd3a6c8d9bebac8ced27bc8cbf27dc8b1ec0fc8b0f236c8a4fd8cc896e3d3c88628d5c8751c4bc873acaac853e5a1c842f7f8c8266f48c821bc14c8216a68c812cce7c7f369bbc7f1fb18c7caa413c7bc5149c7b6a4d0c7b12db0c78e5db5c78d45fac78caa16c7884c70c7717c37c7687235c76277c6c75ef11ac74f99aac71fde4cc7179ce8c6f6fddec6d19e2ec6cca775c6bb4f13c6b8764fc69c610cc68c1d0bc680df20c67e80d0c65c335bc6560fbfc655b117c639282cc6358535c62b1597c6299e97c6249056c5f615cec5d1b951c5c7fceec5b07a68
  | 8, 62 => 0xcc331502cc2d28c6cc1bc91acc19e3cacc18ffb4cc1258c2cc1130fecc08f40dcc04482ccbf8a2e1cbecd41fcbe2d3c9cbe1b7b0cbd7fec6cbcc2675cbc36696cbc2a3a1cbad615acba909a1cb99df01cb8716f1cb838005cb6f05adcb590be0cb560424cb52ae6dcb507c71cb4f7755cb46df85cb282d8bcb0b4eaecb073cb5cafe0855caf6ab5acaf648decaebcef4cabe43ddcabc50b7cabbcb9fcaada87dcaa10771ca9a7e74ca984741ca4ff8bdca4c9eaeca49199cca3b241dca2d75ceca2a9060ca10a22ec9fce699c9efe7c1c9e7f42fc9d14633c9c3ab75c9a69307c9a27f6fc9a12d75c992d325c9870170c979d1b2c95fbc64c958855bc9552c92
  | 8, 63 => 0xcf98541acf8ef6decf885b57cf77570ccf57d314cf55d5c7cf48469bcf4473e7cf383b41cf243b77cf2143bccf1a7f1dcf13a3b0cf0f9197cf007eb0cee9d332cede4a4eced64534cecb9c12cebf862ccebf19e7ceb9b6ddce9d733ece9c0e14ce9c08bcce9afb00ce8cb071ce860bb7ce7dd154ce5899dace2848fdce279ad2ce1b8f36ce0f3a6ece06a882cdfb57abcdf9bb3acdbb7b35cd98a282cd79f68fcd762203cd75390ecd63eae6cd3d5fe9cd2ee01ecd1324e0cd0e207dcd087d4bcceddbcbccbfcb12ccbe13bcccb9e917ccb2fba1ccaf3d08cca7c677cc94a15fcc8cd2a9cc7fd607cc7ef7f1cc647f6fcc63bd3fcc52dc0bcc473b60cc4396dd
  | 8, 64 => 0xd28ba99ad288b1c2d26c5339d2627724d26005f2d25dfc7ed2510235d250d5e9d2486f3ed2325cd6d231a66ad22e4c6cd220309dd21a4ef0d216028ed20f6f19d20f2f41d201cf7dd1fb7b0fd1e3f076d1da870cd1d8d0ded1ba45b6d1b6aecad1a51ad1d19cd605d18057cbd16427f6d1612615d15a1cd3d159563ed13ea64ad137492ed125db76d120087bd1187107d111dd2ad0fc2988d0fb722ad0cad57cd0bba687d0b1378ad0b0220ed0a7c6c1d09ec863d0906a7bd080e69cd060a493d052707ed043aed0d03f562fd03dd18ed02833bad019f26fd0149a6cd00fbf43d00d0572d00c20aad0038fcecff60aedcfe8236ecfe117bdcfa76b5bcfa3a6cd
  | 8, 65 => 0xd54ba43dd5438ecbd5424202d53c4ed7d5117913d50a89e2d4f7bfebd4d2c261d4b8318ed47f8943d47c5b53d47274eed46f8d0cd45cf682d4561955d4538b24d44ba340d4462e04d442bb3ed4357acdd43026a8d42ce9ffd42a28ded4209128d412acfbd40d082cd40ae891d40a4befd4099ffbd4012bbbd3f10175d3f08c7ed3e96be5d3e7554ad3e71c5bd3d5ff7bd3d15293d3cc5ae6d3b63d15d3803890d376998ad37548a7d36ed32fd3678ab8d34c1955d3314058d3261dd9d30763b2d30056fbd2fca62fd2f4a8c9d2ef6187d2e14d57d2e009c7d2cc32a8d2c62511d2bfc62bd2b49a40d2af72b0d2a0df49d29eb58dd29e067dd297a6bfd292fa8e
  | 8, 66 => 0xd95d1572d93a9277d9286210d9228f6bd919811ed915f16ed90737aad906b1e7d8e9b943d8d0d16bd8c02ba6d8bd2f75d8ada5c1d89fc7a5d88430fad87d1948d84a436ed8377de2d8255d65d81aae32d81863d8d8144f21d8123010d7e912e9d7e39c6cd7d79bd4d7b69964d7a83325d779a1c4d776c79fd7590a3bd74b9fccd749fd8fd74736cbd7444a92d743b642d71c34a6d71bfea9d716bd2ed6f277c7d6d9413cd6d59dfbd68dd981d66e0bacd665caf9d6415e75d63e606cd62d88e1d6265e33d62120f1d61ae3e1d5f97e51d5f7c8b6d5f04245d5e9e041d5e534add5d0e384d5c5771ed5c034cdd5b911dad5a6c493d5877ebed55b0bd1d54d50f2
  | 8, 67 => 0xdc87058fdc7c037ddc7452c1dc6ef7a9dc5a25dadc5849addc52ce23dc349997dbef145fdbe8a736dbb166eadbb095d4db99ea09db8f2005db8d9808db61e2e8db4a325bdb43de0cdb26662cdb0f6751db0e21f3db0499d2db02d5e3daee1358dae5a1f1dadab771dad7222bdad1a728dad01cd7daca9d51dabbb1eddab96fffdab8b851daaea6a3daa8bf8eda8c0bdeda764498da640c66da5f830bda5af518da55d834da543f2fda4dbac0da44b1fdda38312ada300aefda208f12da0fc097d9fbaf26d9fb324fd9ec5e55d9ebac74d9e97b40d9e8940bd9dbaf7dd9d577f6d9c19ce3d9c18574d9bce3b7d9a0e1bbd97c501ad97a934ad9661a07d95d69f3
  | 8, 68 => 0xdff4b439dfed344bdfde711edfcdc4addfb6235adfb5e398dfae74d8df9a285adf995cf2df7ca3c9df7629b7df6ff3fcdf6ddad1df6d3292df6cc769df6488d6df5b90d5df4b495ddf49e429df29f075deffbd8adee5d911ded618d7ded2f66adec5951ddebf5b9cde87eeefde80aaecde69455fde5ad25cde532d59de495525ddf7a802ddd77febddcd7784ddc8aaa1ddbc968addacd089ddabef31dda7b50cdda6c36cdda43360dd94e3badd903f2ddd88c58bdd72d26edd6a7a0edd5fdf0fdd5b5bb1dd4f5abadd33f0fbdd280aebdd10b51bdcf73f93dce71f3bdcd3cf97dcc2863adcb4759fdcb38419dcb36677dca88119dca13a71dc8da39cdc89a6c2
  | 8, 69 => 0xe2f9f70de2f8000be2ecf408e2ccf78fe2b4e78ce2a4b7d4e2a0f5e9e2918dd4e290784ce279d7b5e2794f29e2726f1de26f26e8e262f42ce262266ee25aacbae25996f3e250396ee236625ee22b46d4e21820dfe211603ce2103b53e2051a88e1f067d3e1ded68ee1de9acee1dcd941e1d6cc18e1c87ec1e1b32421e17f3c60e172c26ee16f9564e168e563e16678c7e15e37fae156a08ee150c7e6e143e6ebe1355081e134e0ebe12d18e8e12476b8e123dac1e1222899e121c15fe11d6f1de1073a4ce0c3fe42e0ab283ee0a292b0e0973b2be08f1f13e0791beee0740b0ee063de86e060e5b6e05c2c93e04e270ae00d0e8fe00ce497dffd153cdffc3c88
  | 8, 70 => 0xe5d3c32de5cdcd5ae5c802ece5be05efe5b76a24e5b3348ae5998f73e58bd315e588e302e5875a75e5853fbee57a3c07e5766501e573ae72e565d4c3e55ddd98e5522bd5e5289a8be4e50ecae4df67b3e4ccf806e4b7ce5ce4a694bfe488aed8e4858023e481c62de481c211e471b590e4630e58e443bf41e4375acce42d18d2e4191063e3f44825e3db6be9e3d54d4ae3d42956e3cf5adbe3cb84c9e3c6e1fae3be4ca8e3b5d446e3a70bf5e3a151c7e39f7481e39d90f3e384e7f7e37f8d43e37957bbe3749e8ee3746e10e3670d86e34b5d82e34749eae343e3e0e33b1269e3383b04e32a19c9e325cbdde324b0ede3156fe3e304c29fe300b4c8e2fd4fb1
  | 8, 71 => 0xe938fd4de934c3a7e9346e49e92d25d2e9271923e922d62ce921f9d2e92022cde9055069e8f50f26e8ee74efe8e93e62e8c4bc99e8bd07dfe8a8246be889a228e86450a7e857e6fee8513719e84e357ae81cf39ae80e8238e8011be7e7efaac9e7dbb767e7d2a7b7e7c35251e7bc7366e7aba2a2e7a5d5fee784d58ee77ea3e2e755239ee74bffade74585f6e738e5e1e7343573e72c66bde7261b4ae7213bc2e718f3c1e7182af9e7132618e70d682be70d01d9e704fb3ee6f69086e6f28397e6e948ffe6e1cc9ee6da66c7e6c9beb8e69eed37e69c5112e6882f35e680254ae6778ff8e666df22e64edc15e6472b78e642ac31e61f045be603e79ae5ea386b
  | 8, 72 => 0xec8e40e4ec8753ccec7361cfec72e51eec58d15cec4e8ab8ec27e535ec26ccc3ec259759ec15366eebf064b8ebef1f77ebeeea6cebedb199ebdb364bebbc78b0ebb1d718ebaf658aeba05174eb75aa67eb728879eb4f7fdeeb44adb7eb1d7973eb1b29feeb18fbedeb05f090eaff4b8feafa1bbceae4b782eaddf888ead5bfe7ead0fa5deaac60dfeaa8ee19ea8630c7ea81c015ea7d5658ea706860ea65e783ea54ec89ea47f836ea1bb46fea07581be9ee8bd7e9e6bd21e9e29c09e9e24d28e9d2a346e9ce107ce9c11186e9b964e7e9adb96be9a1c8e8e99bd44ce9981b97e98855ace98519f3e96689d6e96044b6e95df0e0e955a311e952949be9486445
  | 8, 73 => 0xf04872c8f034be96f0232541f01b9c96f0157bedf00fc905f00faab4eff5a609efe6e289efd9e3baefd65e34efafd7ecef9b1310ef97b895ef6b4035ef64aa41ef602a22ef3c611fef3836aeef327122ef283debef27deecef091cb2eef41ba2eeefd385eeea6fedeee22366eec9ae02eec6a206eec41471eebdd1dfeeb41164eeb383e9eeb2bea7eeaf545dee9646f9ee81f17bee778cdcee617741ee5fc4c2ee51aa60ee4f3fc0ee38fb69ee37994eee20ed83ee1a5b44ee15d0faee0cf9d5edeaf87fedb1d2a7ed8a3daded89a68ded7cf009ed51a0cbed3f7417ed343bd8ed2df6c2ed130f58ecfbdf11ecef8c37ecd5c2e3ecd43e87ecc4d9d2ecc3c39e
  | 8, 74 => 0xf3df169ef3d3a87ff3c8a91cf394598cf386e267f3481209f326fbfff3248a7bf32234f7f3076d4cf2e91517f2dfad57f2d084f8f2bd344ff2adc3ccf2941209f27f9943f27a10b9f2721ab8f26eb269f2678377f2616c23f252e424f23d26d4f2357e6df2301383f221e3c3f2205fe2f1ed0125f1e2944ff1e1eb18f1c62260f1b0f3eff18bc938f1855cdcf169ec69f15fe12af13787a2f12b4e36f11fa2daf11ca230f1157a66f1121bbaf10fae51f10cce9af0fd7c3cf0f5b277f0f23eb9f0edddc7f0dd42dcf0da30d3f0c6c2d1f0b53a11f0af8180f09fd5d7f09ba2f8f09b2777f09436cef08e93b6f08bbb4af08ab4ddf0692595f05a835ef0529130
  | 8, 75 => 0xf72cb833f7210c8cf7179ce9f715f3def707e9dcf6ea11d2f6c8e266f6ac4df6f67db27ff67b2913f667ed5bf6565e55f64d84f0f645de2ef63b658bf6396098f62d47bff629ac91f6263eb4f620ae90f619bf32f60fdacbf5fd93b4f5e120f3f5d7a848f5d6baebf5cae75af5bc1ccef5b6eaddf5902350f57f7271f55efc3cf5563165f5493087f54554d8f5435f11f52bbb4ef5241dcbf50052a3f4f39d74f4f26634f4bfaa73f4bc46daf4af01aff49d41bbf48a9329f4823f18f46857ebf466cc68f45caabff45525d5f44d8a09f43ba7c2f4322481f42b2681f425891bf4202005f418c873f40df5a9f4062968f3f8611cf3eef866f3e928d1f3e0081a
  | 8, 76 => 0xfa55450efa1c252efa159439fa1336dffa127a8dfa0df23afa0befcaf9f060a8f9e9d473f9e01158f9de735df9ccaaa3f9b59a5ef9afe6dbf99ff73bf999448af9953fdaf9946ba5f9941f11f9926ad4f9554eacf94a61b4f94792e9f93f9ce8f9322f49f92eee53f9170b64f90aeaaff903009df8ef3f3df8ce2ef2f8cca0e3f8c54f65f8b564b8f8b4738ef8a424c8f89a9018f88f1bbbf886cad6f864bde7f82d635af8276c87f825dff2f80ebb7df80c4338f7ea2460f7c60993f7bdb521f7b972c9f7b88ba1f7a11524f79aeeaaf798982cf794ca3bf77c4a66f778a92bf7777e68f7771026f774bc3ef76c1244f761b8fef7593d7af7518f42f73ed1d6
  | 8, 77 => 0xfd40c39afd2fb58efd0f5c5efceb4e63fce1b332fce16d65fce14301fcdd057ffcd25debfc86dfc5fc7f3ec9fc6e1a50fc60f5c6fc5a9863fc50f335fc4a6333fc481500fc45c064fc34ee72fc2eea9dfc13b5fefc124f1bfc0c00f9fc080552fbf63678fbf19ffbfbeb7299fbe532b8fbdb533efbce537afbcdd4d3fbc982b4fbb3eaeffbb07c3ffb90ef64fb7760b8fb6db6defb625281fb5793a4fb4af1f9fb372a13fb2ae213fb1e0137fb127e70fb081efcfb02a8e4faf53e55faf30496faf2d2aafad91c3efad3ab98facda5fdfac94133fac52fcdfac04916fab9864cfa99fb2dfa966bf9fa87804afa69248bfa62bae1fa5fd28efa5a5874fa59e08e
  | 8, 78 => 0xfffddc99ffbdc3efffb0e9f7ff9cfde7ff9af682ff8c308fff8ba707ff8b8d5dff7b051cff78327eff6a6e90ff64e07aff5962a6ff42f187ff402315ff2c24f0ff1b2f7cff0b4999fef668f8fef19d42fed229b9febffb48feb94881feb08cdcfeafd0c4fe82af2efe46281efe3de3e9fe3b8565fe17b4a5fe092f5bfe070834fe02d276fdf29107fdf192d6fdcbb131fdc4a432fdc2a7d5fda802c1fd966496fd6e0111fd6bbafcfd6427b3fd631723fd5094a3fd4fe890fd4b34af
  | 9, 0 => 0xf0eb80d0e703a800e65393f0e44058c0df7229e0dd52f760cb7f9e60c773f860c425ce80c2409300c106c1b0c0f84510c0824a90be3b0380b0609310afc833e0af4115b0a944c7d0a7c280e0a6194db0a616f0f0a39e9750a311e9e09dadc4209d68ccf09b19a35090539cd08ef3945085b85c808556bab08013f8707db97c807c4f17b072dabad0711a0aa06c2fbc306b05b5605dedabf05cadbbe05a526050576d51104c0635404b65988044a39070449746d03ec7811038f5dbf0383e8be034b3afc02e8416a029f3d03027dfe6f0275b6fd01dbcf0801db85a701c1685501b0f80c00d5075b00d286c10066647a0055a50e004d5d9c0028e6e600274461
  | 9, 1 => 0x1b9102e91b840dc81b7555841b427a201ae7ca621ad4e0f81a8a871e1a69146e1a42bffd1a3a788b19efd7ff19e9d5f819cec22119532120194ad9ae1935d7e519056fde18d249fc18c9b76418c07ed418b8376218a4f3601859c37917beeb9217a4d8f8173b990e170559b116f31e52168f19c11682b9f0160a2e8115ecdf7b15c9f8f415b7fcdd158cbb72158474001526407d1487308f1480c30914722333143d7d1d1435e5a913bca93a13ab5aa21385711813741cbf133f3a21131f731912f6841612afea601277236c126580f81247a9f0120a6cec12034bf411f9607711ccda2b1147512f113f09bd111b32131112b4a9102bab53100673930fd78a7a
  | 9, 2 => 0x29a733f6299e18fb2946da27293e92b5292cd5a028e43b1e28cb332a28c9627428c93b4a281f543527b71d74278082fa2768b492274bc9f6271d84ab26eccf7d26a5cc46267cf7162656a605262af7ce2603f20d254a64ef247054db24582c842406283b2404345a240101dd233b13fa23013e4f22f9a6db22a83ace22800a9a222e065121a3d85e2158ba2d214fc1dc21467f8a20e76f1520a6b9b5209e7243206ccf5c1fdf7d941fa127401f598dcd1f1ecd9e1e68924f1e0d69d71dfcd0841dedaf2f1de811f31db95c4a1d6cc1251d2ad1231d1de21f1d0757211cca14431ca348d61ca315511ca04a7d1c9acddf1c8a2ea21c1abaa21bfa5e071bf02e49
  | 9, 3 => 0x36dd761936dafc0136b8da2f3644442c360b263135c7c45735b090af357e1dd8357c947035744cfe3553e8c13517af4534ac1e7b348e7efb3464a5e43420a59d340a2dc333fbdcaf33ac83ab3380ffa732f7a6263291bf9d3261d37b326090e2323b40d3321af59831e4c1ee31ce1ffe31aa4f80316461b031604e143158b6a0315806a231086d2130f503c130c8194d30c34cd8303d10c42fa74d922f30908e2ee480802ecb0af82eab1e602e96285a2e8161812e5ad0f42ddbe40d2dc2dfc42d504eb02d1dfdc02cd39c3a2cabd3252c82af0a2c54b4db2c1fd23d2b7606152b6555b52b61d0852b4e1fdd2ad9f8932a3916b62a2fc90329f9383f29c14690
  | 9, 4 => 0x44fac76444a353f144a1f912449b0c7f448238024464ac9d445c2575440fa0744407590243ff70dd43fc7b9e43dd747243d55963431866bf428905764273a13c426ce2424210a9cf416b83fa41579f7d4127055140fbaa5140c6068640bb7374404f1c0b404bf199403509713fcc2e533fa2db913f5b22933ea9d6383e7de5923e70b6583e56a3be3e25d6b23d8fa0533d8758e13d5b38783d421e443d2f19f03ce4cc763ca7db383c82caf53c151f933bef7fd43be9bda23be217903b0ae2ea3b029b783ab903833a5d6d8d3958a0f338fc484438e1339038bbdbcc38b5980338a9fcac3898267b38929860388fdf0937de732c378ef45c378be56537839df3
  | 9, 5 => 0x53a138d5533d683053294e9153064a7252f4ce4052d9dbb352c743405288adbf5219998251e8ca48512cdc41511cac565103223250ee793f50b7f24b50b08bd550a5f51e50361d054fb656414f47666b4f39edd34f1cdfd54f0792e54ef8d9b44e2b3e184e22f6a64d7bc6a14d1f0d0a4cd521b84c9babef4c976bcf4c94147b4c9200844c8e231b4beff0934be66abd4b8bd0864b7de2204b68370a4ad21b554ac2b99649ee25bf49b3ae9c495d0464493fdda948dac755489a60354881287347f1495e479eb2bf4732c7a14719203d47007dc246f9354b46ae797946ab6fb4460f732745f9fe4745ee042145e5bcaf45c7e52345af4082454ab35b45189047
  | 9, 6 => 0x617ef66c6169ebdc615fcb7161437d3a612961fc610e9a9c60de9ed76065e91a5fdeb1cc5fc8c0f25faa0f485f9ce01e5f8fb3395f758b795f4afe4f5ec4e5225e8c5ad65e76f40d5e46c38d5e1eb8b15e11e0ef5e10b92b5dd176995d3c4ef45ce76ccd5ccd19515ccc07455c8529465b5f44915b5de9415b5775db5b3db6ed5b2f269c5b104e755add22535adb6bd75abc8ed05ab1743c5aa27c365a659f5159f2f1e859bbd9765995922d58cd413d58cafe2e58b6439758afec955895d9fb586cdc5d5829b97a581c4e6f5743b8f65709eed656f6dacc56eedb8a564640c555e31dcd55cccda354faa4b6547a381d545527425450c69a53d3845653bac46c
  | 9, 7 => 0x6c077a0e6be59fe46bdfc9916ba066106b6945db6b5c9d9f6b54d7926af4992d6a629c2a6a0a2c0869c5140d69a020e969982383699123f16990f250698745fb69669bf369536e43691b86d66905f1de68f1dad068eb74dc687c392f686b79bd683a42c967fd978d67c38335673efb34673a5976670c27f966b339fd669917df6656b49665a9e55465a3f96a6591c777658d4dec6589e6d0653fc32e653f8376650d018564e7d07864d81ee76486d2e86452e4a9640b0b2164092e5d63e43bc363e0daa3639c5e326392453d636345cc632cf89863203f7e631ccf3e62eab61a62e4a82462d0a38062afc58662877b246256236e623d59bb620129626197dc47
  | 9, 8 => 0x775fe21d7703944876af603a76a10240764b401b7610422375ae762f759d1f7e759d19207546e97a7530fefd745588a9744b2fc6740fc380740bd9137403846073f509d673f2d57473d6544573c806ee739aba4d7380a7b37374bfbf736600f47356fed3733ab402731cf74a725b97fd723112c2722d9dc071d394d571a4fca7718b954e716e180b716af7ce710a519670c409cc70c1f146709f29e070770415707317f8706039277057f1b5702113af700834af6ffb47d66f946be76f8c921b6f7206b36efb5b9c6ed6db286ecbe70b6e9f6f316e6a8c936e3421c46def1a866ddf9bf86db13d6a6da7df5b6d7021b16d24b2e96d1cf28e6ce1db266cb8407e
  | 9, 9 => 0x8262ca9e82629425825a4cb382275db881bb008381a96b4a81825f168137bedb80f8674380dce1a280afff6280a51c8f808616c380761e00805cdfa1802baf917ffbf46f7fd0a08c7f8cb91c7f3218677f2f86cc7f07cb617efd35c97e66cd0b7e582d197e439ce07dc14f977dbe67387db75c1f7d7af2fe7d71592d7cacc4a47cabf9857c9ce0757c5139427bf5a68f7be6454e7be224367bcd98a97bad41987ba151157b7072c07b5706cb7b4f81ea7b0689127b0410d47a915ed17a72d5957a71b01c7a6767ee7a4a86af79ef32f679eed83c79eac4a479ded0d179d4c5a279a5093b79480e17792beeea78bbf1df78bacb45789c2ad677e6dbea77a9c1b9
  | 9, 10 => 0x8dbb17a38d8d8c8c8d7050208d61daae8cf9d90f8ce80f188cdbc8b78cc56b798cb73cde8ca08ee28c8708778c723bd18c545b9b8bfd45d98bf9ac1f8befe8d58bdf99858bd86a938bd5dd3d8ba0fa9f8b9b97028b45add48af104c38a958e2e8a9159db8a80765f8a5b20f58a4aabf08a31c0758a0f11bd89cbc858895fa7d7890870db88e1b3ce88c55e7d88b2f42888abd623888b5770887fc317878f7c0087420970873abcfc86aee92a8679d8ee85d45b7a85629b128552cf17851b079684e1b41c84d0837784c56d72848e73398487b30c84666be084554d6183f51b8583f2153f8379858d835f72f3834f9e118300da2d82b4986e82ac50fc82a84b27
  | 9, 11 => 0x9af4a6149af246f39a1ae87b99e605dd99ac6d4999a889eb9953237f9944ebcf993d545b98f069a098e8222e98a02c33989d9a299856c76d984cbd8b981aecec980b97869808734f97d6b4e897a6bbfa9774bfd2973ed5bb971576b3971203ed9709bc7b96d0746a96bfd52d9690db3e966ff93f963b0b6e95cf9faa95beaa36942e6933942acd9e940691dd93ef512a93e7b9b693e5ce4693c5d46693c248b293ba6e8c93808039936e11129357cf1392e93b1e92b76c1d927494e292271bc392251e76916cbbed912b77e290f4bfb190ead7e59087ed36904481bd8ffe28cd8fe26d8f8fc230028ed83cbc8e7002488e348ba58e32bf488e1fc5208e119719
  | 9, 12 => 0xa669c0eca6132c8fa5f919f5a5b79abfa5a9d709a5743e0ea5740083a54897d8a523e742a4fecca0a4b69610a47f68c5a3371a9aa2fc6048a2f22a65a2ef80a5a2dc573ea28609e4a2856c09a249709ba2403ff3a22ad984a1f93924a19e17b3a1905d76a1227608a11c5befa07cc436a066b876a0580e3aa04c7ceba02f27bea021173aa01ea369a01b888f9fe9c0cb9fdffdca9fc5eb309f7083209f0fb9b49ea3e7219ea399339e7fec509e7fde839e6932b89deff6499dac62129d9df2009d99e6009d88b8ae9d6503629d61322b9d5b548d9cbba7049c9f83d09c94d7af9c702a6a9c6b79419c65f4d89c1f29b89bff42339bf7aabf9b892cab9b8332a3
  | 9, 13 => 0xb42bc77bb3ace74fb36f1e86b35ddc65b359fd8cb35594f3b3550becb2eae545b2c415ccb24d61c8b1b9b89cb1935d20b1835a13b1513a2ab148f2b8b0e519a9b0dcd237b0ba412eb0aebb04b08cf840b0855e90af79302baf424810af3f84e6af1936ebaeae9493ae29fd9bae13f666add2a1dcadb40031aca2e0ceac905a35ac87f1acac77cf1bac46759babf43e2fabdbde47abb7412cab52f806ab0ab3ffaaab0016aaaa1b96a9e83c70a9e30e3aa9dff4fea9dcb0daa9cd6521a9c29e40a9167427a89baf21a8554d26a854886da8482499a82e9472a80ac0dea7b45779a79a44dfa787170ba77f19b4a7325707a7024aefa6fd7469a6c36e48a69ea38a
  | 9, 14 => 0xc14a58c9c0c0db85c097c0f1c0722be1c0655003c04ea55bc01f313fc003a5cbbf203be4bf043721bef8022bbec0e8aabe46a967be3cff8dbe11b714bddcf81dbd29a123bd248dbdbd1587e2bceb6dddbcd15b43bccd30b3bc6e877dbc61b383bc3dabc7bbe65413bb949814bb926cffbb83bc3dbb66a200baf6b536ba705dd3ba6a3759ba6412eaba0e3229b9fa876cb94a71c2b91e934cb917cd8fb91526ddb90d1ed2b8df237ab8ca3237b8c5c946b8a6039ab8a4f44eb88bf100b7f3667ab7c26ea2b784314fb7683c53b72ebb25b6e81122b6c6f64cb6b87180b60fdbd3b5f3d32ab56d54dab5582d9eb54ee1f2b5416367b4c19312b4a5a064b4956150
  | 9, 15 => 0xd1747ff5d12bc040d12428ccd0fbd98dd0e7badcd08b79f8d05c516fcfdf608bcf7e006acf539ec1cf2bfc21cf1ff9efcef34ac7ce993a40ce1a08b8cdbbc35dcd75390ecd087d4bcc8c9805cc3c07e2cc33c070cc207784cb9ed109cb4cccc0cb016cf9caf95395cad798a1cacc134fcaa8a944caa74f4cc9c5b1c5c9bd6a53c9124c53c8f8f610c87457efc83e8c00c816dc4bc8056c20c7eb5986c7e3def8c78ef939c78e6c5ac77828bdc749d4ecc6c9e3c3c6a6ae20c5c971dfc5abd254c5239a4bc4fea445c4c3a943c4a18a62c401c7bcc3e7b522c3c94e1ec3c55885c3005f78c2838668c25b793ec25ad60cc24a4dcbc1da9248c1a17268c1875fce
  | 9, 16 => 0xdf333469deea97d0ded08536de94ef80de8ea551de6e8c22de404264de2301cddd9f0674dd5b127fdd0c6428dcdb46dbdcc13441dcae7700dc82c0dadc7feceedc1ad322dc128bb0dbd788e8db9571fcdb8f2005db5e7a68db22e5a3daff2d46daf88c9ddad65516dacb3bb8da3e4308da3bba91da1f979ad9d8a0c6d9607cbed92ff8bdd92f797bd8d0333cd8a4ede5d8a058a1d89d5671d86398a7d844d6e2d76b586dd7575791d744e4e4d7381921d72f0852d6d9413cd619b7ccd5c7b383d5958f92d5933683d569930fd548069cd4fbf805d4950c5cd4324ea5d4255eacd40ae219d355a870d3360f72d303e22ad2fc4ab6d2ef6187d2ba599fd287de5f
  | 9, 17 => 0xea4731e0ea223b9ae9c1df5de9c11186e9b0e5b2e98d012ee98b3448e9764001e923b1c4e90c618ae7f91fd6e7b46f4be7919837e77765bde7484ecae646e807e63fcae9e5b9d19ce5b9764de5b3348ae59728e6e58ee174e55b2d78e548998ee5439b84e517bd04e50eb8e6e5010fa0e4f29f09e4f1973be4ee52bee4e1dd01e4d44024e4bcb49de492b242e48b24f7e48afa49e46ec61de3df483ae3db6be9e3db12a0e3c8df3ce39c45fae37f53d8e376daf3e332d417e3008e4ce2699555e24f82bbe1fb7875e1daa23be191a92de13524c7e1222899e0eefaa5e04b7191e02ff8c6dffc3c88dff6d8e6dfdcc64cdf995cf2df7e4a35df752a01df56bf14
  | 9, 18 => 0xf6b1a46cf69dec67f6419bebf5fca222f5d3b31ff5d284e5f5ac3368f5a49bf4f589f083f581aed6f56fdde9f5596c0df51da37ff5120952f50052a3f4ea3e47f49bda99f4248038f41eeeaaf3f8611cf3f7ad9df2d80fa1f2d2750bf2bd4e2bf2721ab8f22cf797f1f69549f1cdaf4ef1585dc2f1551f9cf14b5c52f13d25b1f13b0d02f0ca0198f09436cef0556a5ff03c7df9ef463ff4ef115d56eeed9b24eecd9575ee83d771ee142498ee0749a0edf6b044ed92bf7bed58b0b2ed538c8ded529dd5ed4cb68ced407379ed32a3f2ed018844ec72f9aeec5588feec161bbeec02065cebe7f3c2eb6e52dfeb55d4d8eb544045ea993629ea77234bea52f08f
  | 9, 19 => 0xff80445aff56c83efef6a1a8feb47a24feac32b2fe1aa226fdcbb131fdb15c56fdae81a5fd95197efd6e0111fd4d5bcefd1fef06fcfd74c7fce40bcffc481500fc305029fbd7cab9fbb7c077fbaf7905fba2978cfb9dadddfb7f6cb6fb4a8a18fb1649adfaf53e55fae7ba87fa497c82fa3b72c5fa15893bfa04b06ef9cf5244f9ceeba5f9c879c4f9a591d1f995f551f96c2465f94dc4eff9305a69f929d4d0f92147e3f8814b5ff87903edf874fe18f869ea7bf8264abbf81d9880f7604eb5f75630fd
  | 10, 0 => 0xfbb07c3ff98822def7e6f7f4f4ea3e47f1b3c92fdec9a6b6c56e85b2c2f82f95ac905a35aa83b7faaa179779a31aba409222e770904481bd7be7163e7b9511f56992b6f763e0daa3475dbbe83f2081f13dd5d1c13d421e4436c21e23343d60ba31caa44b30be63352eaf12402a92cbe4227957f719d9378515d5932113753dcd12859ef00ebf39420542e9eb
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x1500220200148434c5301001846010d3050000054041202001844340e301001485110d30100098104403010018c601093030001a500c9302000000080620200188434c530578041424404030011d32406300000000480e202000000000000400141500c930200000464c92000000052041202000003505120200184601093030001a5110d301001455110d30100000600c92000011d3240230000119614c9300000c55110d301001c0464c93000000010440202615c0464c9400720c55110d401711c0464c940000144500c9302
  | 1 => 0x690d205000000080a202001844340230100105611513090000035081201001445010d3010001e464c9300001c4464c930000000500c920200000510d120200000000000080000054440202000003244120000000000401020018460109306000000000000700180324063020000035041202000001440e202000000280e20200000000000020000021406202000005110d20100000324022020011d600c93003744160055403000000590d20100000058c9202000002140220200000510c92020000004802202000d95110d301
  | 2 => 0x180e20200000250412020010d068c53000000041406202000000180a20200000104402010011d3240a3000000014402202325d8424c1403000002140e2024709c10440403000000000000b001886010d305000c4540c5302654413644040336441154404030011c1540630300184434c0301000000000e10a000003240620200094100413010011c1540230300000304c02020000004806202000000080e202000002540e202001844340a3018744006841403870410684040300104651053030010460109303001485010d301
  | 3 => 0x28412010000000000001000000000a10200000434022010000046041209000dd1040a3030000010406209000003644020600000434c020100000104062020000000085102000413044030300000304022050000000806201000003150d201000002644020500000000000000005d0540630300000350412010000036406209000005600220000000000000030000061551209000001040e20100000434412010000010406201000d86504130300000360412090000000040101000003240220000000104062060000001841201
  | 4 => 0x1951044030300000544402090000005806200000060280e3030000000000006000000180a206000004340a205000001040e209000000181220100016464413030000000002102000000080a20100000564402000000010006209000000010010200000434c520100000424062060005d0540e3030010d324023000000016412203000000181220900000314c4202000000000000c000001040a2010019543440300001d5100063030011c10440303000000008110100000018122030000054441209000000005110200000000c410a
  | 5 => 0x80a200000000000a10600000254402010004006841303000006108120500000000021060000061091203001c5454063030000026412203000dc264413030000002812201000004541220300000104122090001600812303000001000e209000000000000a000dc10406303000000004110100000454c020100000058022060000025041201001d46150d300001d51000e3030000000012102000001044020500000260412050000054505209000006151520300055160153030000026041200001c06250d3000000020480201
  | 6 => 0x69092060000000084101000004340e2050000043402205001d506841303000020180e30300000304c0205000001040220100000360412050004142440303001c436481303000000380a206000c10080a303000004240220300000650412000010d3140a300000006010920600000314c4205000dd054063030000043406205000004340e2010009c1044030300000164802000000041504206000000000210a000000180e20100000160152000009d0684130300000654402050010d00806300000000080a2060000065440206
  | 7 => 0x42402206000005054020000000260412060000041504203001816010930300000000c9102000004340620100000510812010000000806205001c4654c1303000000080620600000300062050000010402202000c1600c53030001636440303000d94345530000000504c9202000003640620600000069092030000065005200000005440420200000000c410200000104022090000010440209000994604130300000324062000000061109203000001050d2010000010404205000d805841303000000280e201000000180a205
  | 8 => 0x21010000054402209000006010d205000003040620500000058122030001601812303000000004110200000048412020004110012303001c436415303000005450020900000604c420900000610812000000000000005000005010d201000c10690930300000434c52050000005802200000003040220100000058412060000000812206000003040e20900000008122090000000006102000000180a20100000324412020011d068413030010d32406300000001040220500000324c020200000058062060000000006106
  | 9 => 0xe1020000036002205000dd60055303000003600620900000610022000000036081205001d4104123030000065041206000000000210500000600062050000006855203000001040a2020000006951209000001040620000016360413030000010404200000004601520300000464022000000000816206000c10180a30300000424062030011d068c13030000065402205000000080a2050000035484202000160180e3030000010404202000001040e2050000051002200000004640220300000264062060000040500206
  | 10 => 0x2109000004605520300000304062010000046041203000000010d101000d915440303001d5610c130300000100412010000042402200000160080e3030000026006205001c8614c1303000006050d2050000035005201000004648420600000104062050019536041303000000181220600000631092030000202812303000dc10455303000000280e2050000042504203000410080a303000000000000d0000060109203000004244120600000610c12090001643402300000160080630300000204022060000010551209
  | 11 => 0x1e65440303000000000410200000434c1201000000080620900000404022010004106909303000000080a203000dd10440303000c50690d3000000015406200000000000000f0011826041303000000000610100000544062090000043441205000000180e2050000010440200000006110d205001c462551309000001040220000098304413030019536440303000c90690930300000060062060000036440209000003150d2050000046480206000001040a2050004100812303000001000220000000000c91000000061151209
  | 12 => 0x10006200000410280e3030005500806303000005050d20100000058042000000056406209001816010d3000000015544200000004340a201000000000001000006028123030000010440206000dc65441303000410180a3030000051011202000000080e205000001040a20600000145042020001643406300000002040620600000510812020000020402201000126504130300000454c4201000003040a2010009d0690d30000055610d530300055068d53030019515440303000dd0684130300000018162060000000000009
  | 13 => 0x610a000000180e209000004040a2010004106840303000000380a20300000060062000009c1041230300119600c930000000455042030010d068c930000000464c0205000156005530300000404062010000002806200001d5068813030000061141200000000180a20300000058122060011d1040a303000005150d2010000000080102001d8424c1303000005250d201001c8364413030000061109206001d810412303000550080e30300000000d11020000065406206001d44644130300041018123030000001802200
  | 14 => 0x10932441303000004100220300000324852020000030402209000550180e3030000e06909303001c121402303000d9434023000000010412205000dd1000a303000002040a205000000010d10b0000062041206000dc1040a30300109068c930300000604c920000000000111020004065041303000994244030300000520052020010561109303000000000a10a000000000e1010000000040100000d910440303000000480a203000c5610c1303000003240a20600000434c020500000414122030000020406201001d81040a303
  | 15 => 0x1d510012303000d9424413030000010402206000000080e20100000400062030005d05412303000d9260413030000005402206001c46250d30000000601092000011c1040a3030000206909303000004600620300000038412010010d35402300001d4614c130300000069092000000041551209001d51000a30300000028122030000000812203000411000e3030000000006109000416005530300000610c9200000161041230300000058402000010160109303000dd10012303000006150920600041434403000000056041200
  | 16 => 0x1d9424c1303000000000a10100000650052060000031402202000c1424023030000000816200001c8464413030000036402205001c06350930000002018123030000005841200000000004010900000460022030009d1040e30300000304c0209000003240e202000020280e3030011c10402303000004100620300000360062050000030006209001c5204063030010d0080a300000020180a303000000381220100000068c9200000001001220900000154162000000042406200000000000210000000454062010000065440200
  | 17 => 0x45402203000001040a2000011c104063030000010412206000006150d20500000059002030001e3644030300000314c420100000014042000010d0180a300001d43644130300000464c42050011d1044030300000018022050000062041200001d8434553050009c10402303000003140e20500118650413030000005406206000000381220500016104403030011c2644130300000000c01020011c6544130300006069093030010d3540630000000000161060000016081200001943044130300000214842050000054412209
  | 18 => 0x1d560085303000020690d3000000042500203001d842441303000414240230300098434413000009c10406303000005210d20100000028122060000036402200000004645520300000204022050000001802206000004240a206000006540220000041364403030000054005202001d41044030300109604c9303000000590420300109324023030000006406206000d9434853000000061009200000dc104403030000031406202001093040630300000018162000001d16002303001856110d30000000614c9200000000000000e
  | 19 => 0x1c13140230300000008062000000025005201000002040620500041610c1303001d5364403030011805841303000000080e209001093240630300000104122010000035402202000c90690d30000000304062090005d0600630300000411002030000000084102000000081220500000540c52020010d36402300000dd0690530300000014062010000045406203000993604130300000360052050000046055206000003050d205000004604120600000100412090004160085303001d51044030300041154403030009c1040e303
  | 20 => 0x16480206000004040e201000d9304403030010d314023000000001812205001194244130300119260413030000001406202000d965041303000dd154023030000001404205000dd65440303000006101520000000000061000000042412203000d5154023030005500812303001091040e303000005154420000000260412030010d068d5300000060690d30000000204802050000062005206000004244120000000048c520200000605512090000065105206000410281230300000028022000004142406303000001000a200
  | 21 => 0xa105000160690d300001d5600553030000020412206001d410402303001c5354063030000020006205000006009120300000304c0201000d942440303000411000a30300000068c1203001d81040e303000d9434403000005535406303000550181230300000605052030019530440303000d82604130300195460413030011c104553030000006006209001c132402303000dc16415303000dd600c5303001c5304063030000016002209000dc6045530300000514c9202000000281220500000324c52020001646041303
  | 22 => 0x1c4624c13030000015402200001d41040e30300000404022020000016540200000dd60085303001090080e30300000264122060019443441300000c1600d5303001d410406303000026504130300000314022050009d10412303000006210d205001090080630300016364413030000000084105000004100a203001093604130300119068c9300000c9424c1303001d805841303000dd204063030019542440303000004000a203000c1600c93030000065404200000003040e2050000042440200000c100806303000c543406300
  | 23 => 0x62005200001cd424c53000000045041201000000440620200000028022060000e65041303000004001220300000000c110200185611093030000065505203001090180e303001c1414023030000000081102000003140a20200006650413030000031406205000000180a20000000000c010a00000651052030000020402202000410080e30300059160023030010d600c93000004160055305000163040230300016434c53000010d600d53000004100806303001d942441303000003240a200000003040e2010000040500203
  | 24 => 0x551060000a0690d300000000081220100000354802020000010002209001d5100023030000051009202001c1154023030009d104403030009d4604130300000054122060000000841201001c540406303000d50690d3000000031002205000004608120300016104023030000000049102000dd10002303000000684120300000204062020000060509206000410180e303000dc10402303000004101220300119650413030001630406303001c4645493090011c16415303000d5304553030011c604553030001906006303
  | 25 => 0x8510000000525052090000015406203000000080e20000000614c1203000002141220300000154402030000005806203000000280e20300000000c410100000000161000000065440203000161040e3030000065412203001d843455300001c135402303000003140e202001d84344130000016104063030000026005205000dd1000630300000000401060010d600c53000011d15402303000001000a2050000043501201000001040e20200000324402000000000004100001c45650930900000050062010000002806206
  | 26 => 0x58412030000000040105000003540220300000000c51020000061501203000001540e20300000524122090000000004101000004240e20300000000411050000006909209000000580e203000000010d10500000600d5203000000000e103000003640220300000000c5109000006110920900000000c51050000000006105000003540620000000000121030000005802205000000000e1050000000084100000003604120300000001511090000000145106000006008520300000000c110100000059012030000000004105
  | 27 => 0x61509203000000180a20900000324c120600000000c0101000005250120900000000411060000006915203000000080e203000000000e109000006550d205000000010110100000611152030000065406203000002644020300000610c92030000000081106000004140a20300000104402030000065441203000000540e206000000080e20600000364062030000000109106000003644120300000424c92030000000105101000004040a203000003040a2030000046406203000005650920900000000c01050000000806203
  | 28 => 0x100103000004244120300000434d52050000000109101000003644020300000254552050000061481203000001040e2000000000080106000006250d200000000280e209000004240e206000001541220300000000c110900000001091050000000105106000000600620300000000c5101000000000a1000000065402203000000004110900000000c41050000006840203000005440a20900000610c12030000000085105000000001210500000001011060000060509203000004340a20000000104552030000042440206
  | 29 => 0x364852030000063509203000000008110500000434c5200000000010910000000404552030000026441203000000640620300000000851060000000012101000003540620300000264022090000005806205000005240220900000424c52030000016402203000001040a20900000000551000000000109103000004244020900000214022030000005905203000001540e200000000180e200000000580e20500000000c9101000000280e20000000068c9203000002140220900000601152030000016402209000006010d200
  | 30 => 0x3140a2030000021406209000000000a103000004648120300000434022000000063549209000003048120300000424022090000000004106000003144120300000434d520000000424c120900000164152030000021402200000004240e2000000005802203000001540e20500000000021030000060055203000000180e203000003040220300000000061030000020412203000000004910000000424c520900000304d520300000604c920300000324022030000043440200000000688120300000054022030000000005105
  | 31 => 0x41100000000014010000000054062030000026402203000005240e2090000036402209000000580e20000000000c110500000100122030000041455203000002140e20300000000151060000006885203000000590d205000003040a20000000524062090000000080105000000694920900000058812050000015415203000002140e20900000424c9209000001000a20300000354552030000021406203000003140220600000000121090000000012106000000000510200000654062050000054485209000000080a209
  | 32 => 0x264062000000020441203000006010520300000604c520300000068c5203000003140620600000434c920000000604852030000010412203000001540220300000069052030000046485203000001040220300000314022000000005412203000004240620900000434852000000052441209000001040a20300000214062000000060509200000000540e20300000604d520300000424c12030000036455203000000690d200000003240620300000000491060000062551209000001640220000000160022030000036415203
  | 33 => 0x60109209000003044120300000314062000000000105103000000010110900000424c1200000006005520500000154022060000000144106000000010510500000434062000000065406200000002540220500000001011050000006406205000000180e20600000654c5203000003540220500000001041060000000085101000000580a20500000600c52030000042505209000001000e205000003040620300000611012030000020412209000004240e20900000000801010000054509209000000008110000000654c1203
  | 34 => 0x360412000000006901203000006154920900000058c120300000154062060000016402206000001040620300000324c1203000004644020300000254062050000000084106000003540620500000058c5206000003140220900000000c91050000065041205000000010510900000650412030000041402203000002040e200000000001510000000001441000000016015203000003140220300000154152050000046406209000003048520300000434552000000000104102000004250120900000001041030000016002206
  | 35 => 0x154022050000006006205000000540220000000624c120300000424412090000000080100000002604120900000635092000000005841205000000011510600000264062030000030402206000000014110000000314c1206000000281220900000425052030000036481203000002040220300000214022060000042501203000003140620900000000091000000021441203000006108120300000000c4109000004140620300000058c52000000026402205000000580e2060000031406203000001540e206000001040e203
  | 36 => 0x58c52050000036402206000004345520500000314c1203000004140620900000434152000000015406205000000540620000000324c1200000004244020300000214122090000010002206000000540220500000304062060000040402209000006350920900000364062000000035402206000006150d200000002040e203000002140e206000006050d200000002140220500000058c52030000030440203000001000e2000000043481200000002040620300000068d5203000002140620600000604552030000041402209
  | 37 => 0x3140a20000000000c010900000615092000000006855205000000280e206000001600220000000264022000000040402203000000590d20000000058c120600000610d52030000030415203000001000e206000000540a205000001040e2060000000009106000004341520500000001401060000010006206000000540620500000464022090000040406209000003140a206000002140e200000003540620600000645492090000031455203000000014510000000464412030000065402206000001540a2050000021406205
  | 38 => 0x3040a20900000304d520600000600c9203000000009110300000424c52000000030402200000003140a20900000414412030000010002203000003604120600000605492090000046415203000003045520300000000051010000000005100000001000a20900000354412030000010455205000006110d2000000043441200000006550d200000001041520300000424c5206000004040620300000058402060000000100109000004044120300000064062000000005885205000006050920900000001041090000000141106
  | 39 => 0x2040e2090000043440205000004140a209000005448120900000264062090000010006205000002040620900000524c120900000000161030000006815203000002040220000000524c520900000324022090000006406209000003040a2060000032406206000000011510300000614d520300000524402090000000009102000001000e2030000036406205000003040620000000058c1205000000000510600000100022050000020402209000002040e2060000026402206000001000620300000615092090000032402206
  | 40 => 0x81103000000004010300000000d510500000000c5103000000008110900000001491090000000055105000000004110300000000951050000000055103000000001510500000000c110300000324c5200000000584020500000424c12060000000100106000000540e2050000016402205000006350920600000324412030000035402200000002040620000000601512090000032406209000001000a206000004040a2090000026406205000001600220500000058c120000000454412030000005840203000000540e200
  | 41 => 0xc510600000000c110000000000c5100000000000e10000000000d510000000000c9109000000000a10900000000c110600000000c91060000000085109000000010d100000000000e10600000000c910300000000d510300000001091090000000015103000000001610500000000d510600000000851030000000101103
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 52 (i % 32)
def CV : Nat → Nat → Nat
  | 5, 0 => 0x50080000180100400400000
  | 6, 0 => 0x420800f81e03a0700d81a0320140c01702c0540a001026048028110160400780e01a0300580a01202003806
  | 6, 1 => 0x700dc1b0350600d0198320620c00682f05c01c0b02d0000181602b00a0a81482802209c1300904a09011822
  | 6, 2 => 0x8810c2104104a0840c0070600a0038400800101f80c0440301e83e00a0e81083a07a0f00e83b02c0e808839
  | 6, 3 => 0x3a0c01881909e0140e80a06a0f02704d0721301c04b06e0282504400a1242184802211c060460500c018845
  | 6, 4 => 0xb41642b80100e0d42c0400ae144030070100e82b03c07c0c0180050aa0e8110540a60e8290110081442803e
  | 6, 5 => 0x1385f00a0c01802b0440ac000470221780285d06e0702e01e02616c23842
  | 7, 0 => 0xf21e03b8760ea1d0398720e21c0378670dc1b42a06c0d61a8348680ce198328350c816c318160c403c30860
  | 7, 1 => 0x2223c4706d11a2304488b01c2281b8890b41504408710c01042884106208408800fe1f83e87c0f61d43807a
  | 7, 2 => 0x15029c5303e056294520a306a120510a114027c0889e13a2704d89a1322604b89606e0844a89412624848890
  | 7, 3 => 0x1722e05b8950e00c05b02b0562d45a0a71662c83f0b11602bc4583006429c570ad1582ac4d8aa0c42684a8a9
  | 7, 4 => 0x1923201b8bd0bc31c180c618a310618c21820446007217e2f8448bd0ee2f02a0bb0420c05d0351341cc2c0ab
  | 7, 5 => 0x1bc3746e0db1b42e43309b08e044528ad1b23606b89b0e03586a8d41a6348688d019e044608ce19a330658ca
  | 7, 6 => 0xa83cc790f11e03bc348111dc3b41f8ec1d623c750e90a83a0088e71cc0ac728e41c63884d8111c23806f835
  | 7, 7 => 0x20a4103d86a1b840c811010a84007f8fe07e3f4428351f83ec7d0f91f03dc6b8f614a3d4618ef1e8044440ee
  | 7, 8 => 0x22a254809141cc44c841121d01a888854060224880f221e438688300224341090c2162dc8505a21242083906
  | 7, 9 => 0x701a06212002226c8f91e1b84747c04812a3dc3e11c0b846c3a81c0123dc4491a052464769112302988b916
  | 7, 10 => 0x2224bc2a12e25a198961282564a85309a1ac4a4941271da3a01c9261f2434390ca24a490181232444848907c
  | 7, 11 => 0x2760c06a13a2721a89c05426e2c04782b26c0444a0620da0c08889b1604d49a13319819c9913120e0d49805f
  | 7, 12 => 0xa84a8a48350fc5205582b0b451ca300428a32ca21431205083b1412800a03113f27c2203213d2781f01b8d1
  | 7, 13 => 0x156338ab1552a8330a98042a403c829512a01a8a78300223f4a71010ee534478b12981ec1808906052ca50ab
  | 7, 14 => 0x15057caf07c06a5745304806a0c01f87515c570a709006056c6b95a2b23b4089581fe478ab8bd22451832054
  | 7, 15 => 0x2d45a48903f2d02b08903504a0c8180d72ce264b3146112228b28542c858c350892c435cb09600602007e86f
  | 7, 16 => 0x2ee3b4bb1592ea4d04d83f0bc5d0890a61f20ccb997227a330b89602103e4b39702de288b70322da5b04d96b
  | 7, 17 => 0x3046042a02b300364bf97e07c0c0041472665f45817c232380bd86a0224485382b2f45e4ae9780520acb7830
  | 7, 18 => 0x15662c0798a0483e42a0de0a85c4148892de0ac638113123e0c418720e6183d85a0566141298412a60c7302b
  | 7, 19 => 0xda6588b96c23a510ca86a232650c98c316e150949923220443503532063c2a02931c6349718c0560c873011
  | 7, 20 => 0x3464603f07e344684d019f32c4a4b60f9060678ce960338010c417219e498ca19b334048b7199060044cc197
  | 7, 21 => 0x6a0f81a8350681a83b9ac0606ac9d1741ee6a8d49a8288518079a734c4dc3508934a690830711f43a080919
  | 7, 22 => 0x17a6dc688ce1f857cdb06a14e1a8da8c1252204b907d0604c0c103036816c098ab0de6ccd91b13606bcd71ad
  | 7, 23 => 0x3820c01483e1607000883037e6f8540ab37a420b70630226f01a950354224181332b06ec6c9ba3726e0b014c
  | 7, 24 => 0xde26c369ca0a8490b28bd392168e40dd06471ce306401e1c0890302e0714149003880444a9c321e010e10ab
  | 7, 25 => 0x3a60a0a98a22cc224e914a3a2374759d02f2418e781139c2dce69cc2cc0ac1214436a640e586a2980fc0881c
  | 7, 26 => 0x21e1a47c0ed3ba7702d1db0bc768891d906a010d61d81120a4eb9d638a364920280501f8071d53a829899091
  | 7, 27 => 0x7c788f09b719e63cac9243201345d96f0523e81587b2707802f01111230c089df0d40443699a13462cef054
  | 7, 28 => 0x3d403c501bc32a1c8f491d2687a0d40890601dc4d1ac01237c8e9240ee79cf310e3ca2fc7487810244cf21e3
  | 7, 29 => 0x600ac840892e27d00887e3e67c8f89f03de1f0c01671be088f709b0b6160f68902707ac121ec0f81ec391eb
  | 7, 30 => 0x32a1a8ff0b325c29cfe8cf3285e4489fc0e47ecfd0243f27e0fb8c806a33c0709c1283dc6b9b53ec71cfa822
  | 7, 31 => 0x228142a204406371012010981f44a8284001a8940d70a80acff87c0c66bc421d220626c8e8ab0081f0e7062
  | 7, 32 => 0x4183f43f20b34e5e43f0a7056828dd9a710426c181120a83b504a081121304484c40e8184488917a30c4a0b0
  | 7, 33 => 0x7e1783511221e5c09c21327e848088ba32884415a1022a83c089111e6838dc8283860c0538df0608344d111
  | 7, 34 => 0x6a8686b87d3860c841011206600f406d35c0450ca181ea1681801104e85d0b2150228502d8900c47acc00bd
  | 7, 35 => 0x446888350f84423e4888f92243e84c05c1063e4690684400d50fa1e10640c7c0112942250e9ea2701890e21b
  | 7, 36 => 0x1d48bc6306f12a8b88381c45a2ad1612e4568a8339074528a0448ee1360fd138d134c5f836a260383dd12a24
  | 7, 37 => 0x1984451a9081fa04412a341c0370b882b4660c07c9da4008c8a80294623e50300f1965a430a3006a0a4351af
  | 7, 38 => 0x112240180671ee17808994250590c883f4708dd1b1572d22d09991206055ce90111f01a8dd9072dc59814035
  | 7, 39 => 0x1389003523f2508f83b02c47a5442623c0528ec7a91a41c26c181323ac8e8d78a20220448306a29c8e40e06d
  | 7, 40 => 0x2527b07f95011290c9a0e50c87f040005044650128671b0318dd9251069090b8540600241582546890404029
  | 7, 41 => 0x6a5c4b024d49892c1592b2ce449252491ae540c006f0bc18d240682cc2252386f1cc91922a443b84201f9ab
  | 7, 42 => 0x2c82c9179ee14e0a5168cc4ae034f6a560d4955151804a80c12982e166949289640de69844a5049e0c1270c3
  | 7, 43 => 0x2364492fa5e236650ac1244ba970448ee0560c0158e00560c05188f136960180304b67212d2590380d465a58
  | 7, 44 => 0xd499866265068640190770569903f00402298c3c2030129880780f2721e408a614c05a4ac0f50fa130e9830
  | 7, 45 => 0x400524a80373803803685e0a804c148f314e3a11aa6a1c09a47402b4d00ac6e23d06027c862671361c104030
  | 7, 46 => 0xa03c0e0b03d22ad39a4711e344182724e29c0f58252f819c6326f0fc3788ca0f4dc9b41aa6c0c69ac1a8d8
  | 7, 47 => 0x608193e011060998d3a7b0ee15100a7a0384613ca78180169280164ee2b08913f2dc2213b06442a1693aa74
  | 7, 48 => 0xb49708f0e94a015141a56504a054017c0da070be07e19e2744a91a4fe9653f0df02246d3e8fd1864fcc7100
  | 7, 49 => 0x12029947a8e0229ed3c28951a1b41ba8c4c03d545a8a5121a07293234431d440052c0a1c1aa8650a17457284
  | 7, 50 => 0x1eaa592a0cc1ae6454aa941ee1507289f2e0a4c1907e2740c0158f520ca49488ac4522243f00e4c60dd48011
  | 7, 51 => 0x5387194da9a12a1c0339281385182a0643e84182a299526204332411421e03180f0a8a614b9c00606ac8f8dc
  | 7, 52 => 0x1a25c8172a22ce224532a13e80442d2a028c3a0c008823c35ce198053e0388893a0c822d4f0301cc5f441a9d
  | 7, 53 => 0xe06005397d0b41f954aa822c6f8842a747c56c531390d4a9952aa3548448a28a60224e0ad8a009aa8d4287c
  | 7, 54 => 0x3e6ab5560bb1d003c729bf20670c3f02b5561c09994007e818770fa27e5c81805a0562040e0c00da18d5509b
  | 7, 55 => 0x56cad4120350d403c40ab42b8accc80715642606f016008ac408a5656040cdf2af1221ec3182155c3613d8b0
  | 7, 56 => 0x42aaed490e54806b13f01106009d238112dc1f8b998b198ae808ab90fa6015c2b714e5b8fa13d112044c0180
  | 7, 57 => 0x27030c8b89533455d612c1120b00181c73004a4700eb40c3f48098544c30c8e8111360fd5fabe57a224ce2bc
  | 7, 58 => 0x156070c51464dca24ed1a7300b19629f406035cb72c42ea240b905e288ae0798ab58669c310ae328338750ac
  | 7, 59 => 0x59069c1806d02271c088780500c01803f226750182c7338478f7a9123037c1a8f91a2494b721432a7f113011
  | 7, 60 => 0x28803c5d9000fc26c3195058aab565aca0de35c3f08213626c230c506a1a80f8a74f0295649903b43dc8d9e3
  | 7, 61 => 0x560455a8c3300b38b8a3b2e00455b89b4809000e0700524a1599122a6b34e304813618cb88290ccb306b89f
  | 7, 62 => 0x1e61f8182d45a66d16509b3205901b8a75a43fd130dd5a22206b93f0922a0a62d00de42053acf13a5906b825
  | 7, 63 => 0x21003c448110427bc191172deb6c149d40a87b0baada3fe26d6c9ec0d44056c00f1400c10cad75acb540289f
  | 7, 64 => 0x1580ac871670fc3196b2e15c01a4808c60de63ce08bb5be7251329124ab794c0235baa4c598ab0da0956e101
  | 7, 65 => 0x42c095738895cc07008a0659229c4d96f5ca7689c2e40520dcc01fd09826d718111ae1b43503523a5bc08ae2
  | 7, 66 => 0x1821904482b022818660343208f9758cb4b0ba888ae91aa0c0580a81f41f0e307b1124cd7406f4ea740b8009
  | 7, 67 => 0x220d4ca8d73d8600180301c035d380ce12a0c0478e8060bb8b79c32687d45d87e04a394700dc5da044a3aec
  | 7, 68 => 0xfc0c03e07b5e6044148dd1440703b2f22dc1f178af056a43c1c9c621e4e0b811d5dc9d447aef4ac5f81c2bf
  | 7, 69 => 0x540c11a0540f0bf4d62fc0bcbed7d0ed12abe4a51e85f0bdd1882802c2997b1d24fc4497a96f066bd01593f
  | 7, 70 => 0x5640d823030c21bd623026020118003006a33c922ff3560345b03502299c1811912a9945612435678d7f176
  | 7, 71 => 0x618c2c8a82b3ea0ed850fa358c2415b08334288181181f2c1ce191d3728d037b061360441830528e4882a170
  | 7, 72 => 0x1f232c7a84d04a514590cf01e5c01a06214cc408930f156958ff82261cc35120a620631c158c04fc3e066078
  | 7, 73 => 0xc61a08403562cc546c04c0600f8feb141362ac37b1343c059893111f2224128631228e0a623b5081a8df8a7
  | 7, 74 => 0x60a1c3f0251f04044d9a763285836a020de3a4cb8f304a0241982b0603785e8111ea2958c3170f265c74065
  | 7, 75 => 0x2c04a015ae241ec7c18032044c798ea0147c43d8e31b0a83fca21182220fc0b1c3022c687f93f1de3646e1eb
  | 7, 76 => 0x21e3a07c037068c942a062610c903f0ae27043c848242b6305919b92bcc884fa03196adcb8b2104408461b20
  | 7, 77 => 0x3f8430b00ff178cac9a32a0a8ca4582890381bc2a2141803043e889650024078074004c08c8ae64ec9857830
  | 7, 78 => 0x3943b4539910a832cf61c70a8c899887e234651980e61b8cbc08b2e0641bc531f50564c01832d0a8cb076971
  | 7, 79 => 0x2220f06db336641bd780892500c06c24032a3f0b2029
  | 8, 0 => 0x1bccf53533c3d8cec959376741bcb0979244bcd0111f20026d9c9000d2ce007b3420057d9a83066ecd99ab34
  | 8, 1 => 0x8d29a4a240d447c07b4868ed18b98ba112d1489084108d10be1c8686d09a0a3f06a381a033f3d2cf837889
  | 8, 2 => 0x6982045d0ed056d55aa3346a6d484d89b2246019b3516a02f8b3ace668d010334f69cce17c08369a379a634b
  | 8, 3 => 0xa8d790a34c0fc2e86b8546ba5ccae0956b8d6d9ba143d61a9ad15f6b2d2007a2c6b03d5ab86a2f247c89356
  | 8, 4 => 0x2b6225b309b6cad9053b6369034847abf6c4ce1a9a062e67adb087d6c0d31a634567e0d4c009b13626dafa18
  | 8, 5 => 0x23251408b6d6d8d09b5b60524878449081f4d8008b2a200511b5162056d308fb694484dcb9b681121bdb391f
  | 8, 6 => 0x2ce2a1bc82b060de1bbb762ded81ba8cc6e85cda6373136449b923e022dc4352bf6e0cd4180d2210dbc8db6e
  | 8, 7 => 0xc6e11c195f0a80c007b82702e00570e56fedf837b562b8df5be0be11e56c769086f63e9a68ed5dede8878ae
  | 8, 8 => 0x1364644d8707120c07d34f2e6380b9835710e1cb7b78404db4631006cee18383866f0e14f611f300c8d49292
  | 8, 9 => 0x4f81bc4e8ba724900b991f722449b38307201f50f2ef5241c1c7b8e6c4e35c6381056601c589b2242105738a
  | 8, 10 => 0x7c1f89ba92736d15cd0890606008421e2e65f8adb99730e5dcb395236a31951806dce51c102b1600c1c99e9
  | 8, 11 => 0x64401a63a53d86bc44b7374856c893a37447a5d0ba06ca22c8f980694e7c8db886ac1a88938673c331ceb9c
  | 8, 12 => 0x75492837ba96bcea01ab4c300d21c3b480d4e9dc334d74c56dab37726e46c893a043c420d581170cd81a4054
  | 8, 13 => 0x2e41bc941372de3e87d28c2e6eb49b8ba476cd415a146a6eb03791f1f48fd353ab68c0902a38a6f4449a286f
  | 8, 14 => 0x1862e957bb235e5cc893550d44008cbb16fee786190f23e56dd81572f20d5b73af6f04fcf4bae57e0fd9bb69
  | 8, 15 => 0x1366bddc830112ee02a3b776c0acb98c737cda5c29802b6808573b507e1a841b4822456ce48e8768ecc9b8bf
  | 8, 16 => 0x12247cf4b9d1365cdb4b3477c204c808969aef5b38bf0a856dde157724eec95bba6d06003511f57e8785f2bf
  | 8, 17 => 0x2562cc3ebc3112d14f78ae7841bc6387d690449e0811780efd9ba1e776225b71e9210cd5b519467a5852099f
  | 8, 18 => 0x4288083c17c0d4cf1e48842c246cafbc871a4485d2f378ef187d0302b60c0bc89b174d79de3c53d6600f63c4
  | 8, 19 => 0x300e49e608979c3dca33cd7985cc419e97962b044b7723c18c378953de211be38b7946009bb7e060ca82a194
  | 8, 20 => 0x7aaf5037bd34f0600ad9737a4f3037ba47a22e9b08dc694dc1e815b6981bce4b6e6aef3dc68302e61a99e348
  | 8, 21 => 0x2b63785d0ba0b6879a62066dc9f852bd920003dec3d066a2f9b215f7a0f5cf5b5e72e1a9a63d61124dc76b48
  | 8, 22 => 0x7baafddc0be136724183dc39ef6c37973524600b9bd82245e445bda68a26c2a3631f4f1831a566bcd30940bf
  | 8, 23 => 0x66af89f08544802249b937792ef04ab4c40c56c5415f6f8601cdbe01f4d31cb06a7be4003c3de1122c1a9b53
  | 8, 24 => 0xde7bc8426a14af9cc03937cc0acf487057ef942a3787c8afc7b82b23e4dcc00110de8081595b480f8c9b946
  | 8, 25 => 0x22378df8897da381123ec698878adbe97d6fa9a2a876f8eb8890dc25687876b351804ddf49806a6224b9be8
  | 8, 26 => 0x7e04d4890542245cc2a0a8224d345f3ef15c03dec1eb554400e48ae2e6afdf73824066bc8c89b6de0c1f2b3c
  | 8, 27 => 0x43c1a8378257e6f4da9bf57e8a49c9bf3772e0c5806a12a424b0b60250f543ab8b2b6fc9f8895060d317787e
  | 8, 28 => 0x56725012ef0de3e9a2a0373c0446906f0d41f5ddbd00d45cc750ba6907a5fb11237e449a9b82056fa03f112
  | 8, 29 => 0x37eff9feabf1ea5e47d3fc7f61bdfd089704cfc76bf97f0e6dfbb5615cd544482b43cd799b87e2e026c1a91f
  | 8, 30 => 0x80c3b4449121064486032a797014e4095808d9e01828805005a54001602b84091227e151033ff63ed71fb95f
  | 8, 31 => 0x160fbde8889112448378897161f8570d21ead54572922004cdd41000de5f080292394151c733472701cd7b7c
  | 8, 32 => 0x225029b409b6845f9a63f8232d4da682b0de1505d0ae52430cb082b813021d70542e4e6d9a8813000441811e
  | 8, 33 => 0x300dac99b5337cafcf5c0d06b0313c13776f02c4a86a23e7ac6603226e1bc37bad1f4e3415a7e7507ae031ca
  | 8, 34 => 0x428401af06a8202059c01123e255fe09b0a8c7dab07e67020c9bb9217503db70be5250389bb4c0de795a6030
  | 8, 35 => 0x6e0df9014136843d4693360a8fe4afb82232fe057338824ffc1838d1126bdbd38a822bd86915706038177b53
  | 8, 36 => 0x6a8a49a4b547107adf2bf82e63b45802b694d4c4d8ba69aef4abc15810fd1a99080d5051b1b69136cd1b0385
  | 8, 37 => 0x6544644daf382c3aa0e0fa698cdc1596f77aef85837a836ffc7bc1a0fd0642a0896bcf320c41782c57c5d34c
  | 8, 38 => 0x6bd081c6bf07f0d086931f82015041b3a776ef5bc35372aea08cc1f1ef079ddb6b7f047dff9e283a0c06e38d
  | 8, 39 => 0x57e2e8bc8d2250421cd9730de42045c2211308435054654d415fb8a7021503507d23e211e490e77ad308eb4c
  | 8, 40 => 0x84803dd738d0d4e355f86f3002a05d1733000ac4a83f1362048d8ed6ff021f48302b82fe11884404d64913bb
  | 8, 41 => 0x2440445d1570570a1b2c27210e3c089800984dde608984c57ddb36977695a1290069256d00180056e6c9b9c8
  | 8, 42 => 0x8366021786a85cec9b4c2d43ce48c01802570002a42c35ead07a95f392e3853c2b26e1bda2c2a8524dc4d82b
  | 8, 43 => 0x1060459ac32862dddb4c30224cd9abbf767815044ace200d802a1120fc0d5a28951360ac893861da2e9ce881
  | 8, 44 => 0x74ed74743856d61500885435ede61ab4c70d0d08411212ab383e91b6ce5cc1588381a721a64330222f9a111f
  | 8, 45 => 0x1130e4c80ba57f0e1b491f6f0bcd9a1c91124008910385a1be09be4200601203e586e720b0c307ab0d8c034a
  | 8, 46 => 0x136f1876b8e2bf0f5c7161762f559ac3c568150802923001502a06a66b0ee1d11b5184acf5a031fa20435083
  | 8, 47 => 0x884ffe20b1b07f05dc610088080c44bad63e0d58f8892243e9c93342105cddb8ac0a90fe1092b73d0f86921e
  | 8, 48 => 0x8261bda689b76ecf4804467e4d585d08988ad59abb4c4e10184d9127f220ddc084888cf50337c20110db3bb3
  | 8, 49 => 0x22426cf607823e4adc0b4f8982e88dc4b895019c716e892ef5e62ef6a704476c302e6e3818357890d2066447
  | 8, 50 => 0x8a0d6a0344f89ce284483026e0443532a89a7b0d792b1dad80703f87d2d21ad030400256158544041bd5f8cc
  | 8, 51 => 0x66ad81abb4c8a226c4d961480f55ab0112007b04490f06a3789b8e08542a0c009b0d457c4d86f224d4cc00ac
  | 8, 52 => 0x6aec7c319807d4de1a291f136ec1019004aaea1c2b53224d25b787e8a7149e6b546ac26c9b8846d20ac80367
  | 8, 53 => 0x690d4e2a34c7e00ac2a137236d9da9c2c320fe43505422421044b856a6d304da40776db92001143cdb99b86f
  | 8, 54 => 0x8ae0acee0d28acdb8c01e9174f6019089174cfd0a3631511399c3f80c4f94843786980455f8957b8d209bc55
  | 8, 55 => 0x225168a84068b2fedd72404051620e9080f057ddd82b76a1f9a29370debe1381eb57efe1b1180210afc87961
  | 8, 56 => 0x12a0acb0979300eee2e89b2c21a82a0833d9170b88a852480a06b488b6ca84abbb6a64048f8a80c42e8b0bbd
  | 8, 57 => 0x40517c353830de5cc183ff12ab381ab482af178351807920d4b81013d82b14912b3d20c128933060ddc4db70
  | 8, 58 => 0x1f446db110013c26c1809d23246d383608c2bcc580d2060e1060b8f124d41dd8842c8eed123d08c01d600084
  | 8, 59 => 0x39e151a9c648580d5b51e92240c19506f26e1be3186f7d0cfc5d3907cab4e2c3938c51649f9731a45e5c31e9
  | 8, 60 => 0x14826c2a35e724afcd5912716d4c4d89b3001bc2a1081128908906a6765e5c68b12f3155ff97306026c58100
  | 8, 61 => 0x8d01f9a43530fa150e434c80d19c8006a0d4d3cb99126aecd63008912a301e81016d21f9a64660d51948c980
  | 8, 62 => 0x7985cc769006b00c10146d2c0ce84dbb38d8ef635c556987ae350ba2dce35a62020df1a4350b02242a112358
  | 8, 63 => 0xa8afdc6b698e05c09b83528cf2dde3b36c228a318953d60d6038ba7e41515fb8d2101f42a46f26ed4e3702b
  | 8, 64 => 0x112d4cd79007a10ac3db92348dc1a2abf022ff0730891f4225010e87981bc4ab3539257c8434c6ca4a419895
  | 8, 65 => 0xdf088bc95f6d2d35de9462e63b5a6c721f4ad1b53ef14e80844bbd0a81f863a7369847c3512b43d1c6083e4
  | 8, 66 => 0xfc2e9cbc141db0844d97c74a3b4890e62011cc1a8632c2f401839b4062e9798a81ead209b95b01229dbd224
  | 8, 67 => 0x2104dc9b8892240c02a0954282549bb6e0a8e3d9b1467961a83e8546c30908f1af832df89bb567ca1a84da92
  | 8, 68 => 0x4f04ac37c5170c56c4dabf404852363857b62f901334876a49b5c75022a48b0912647089cdb978581e1ab474
  | 8, 69 => 0x8ecd20583696d22a04db7a66e421a687e772300af9120eae2c729e92b6255ce2bf1587acf4b456907b23a912
  | 8, 70 => 0x122e6cd7abf6ff1e4f4c78500d263bc2c116d21af91f136d309bb23112d202a2f043c0ac35387224e6dfe063
  | 8, 71 => 0x15c1f8351803d204444bdb66cd823e1121a42c1e59120a82e82a47b79818c8db536af1e8801af654890449c9
  | 8, 72 => 0x4286022f1cf7164219534857e2ba3ebbe404d799a35e1360d42a2920e0f8084062300ce0f61c98580c2259af
  | 8, 73 => 0x69857e4334c7cb2163d4848aede1e9b6952520cc04820a88919a06214a151b4c8166f2008002b66f1fe3f12b
  | 8, 74 => 0xa82e8180d2912891bc1ab6de40015b0e448fb9ba09b21ed4213ba20604dc4d86a6a820c6048820121e2535f
  | 8, 75 => 0x698890af8ed820ce1c28301ff10c3515f7e8e3c849940de2264542317e2a1671e902220c843533007a4b0bf8
  | 8, 76 => 0xd48509bc814ad234e49901da3d45d1c92b6a4a3d15f3001bc449bf4288fc44835918c30420847decd245baa
  | 8, 77 => 0x5723da9830056d15bbb1f2b6601a29226c0046473386f473c35100174150b093773a0ac08b4c668e31e23bb
  | 8, 78 => 0x1cad30f5c900d4f0a041ca84ed782a1c918626c449ba698d51fa15b77704cfe900736d5831c832005847d448
  | 8, 79 => 0x2c02a015c93860d78c02bf7fc151bd0d21ea15227900924692488a668cd2037b77698189a43486aa4219e108
  | 8, 80 => 0x6a6afc7d0843d2d21c692923e4051209b7b01f9ddb486dc2e8350c5022449d8c95698dcdd81946f0d521ac94
  | 8, 81 => 0x3925cc9bb3a6d4d863c34c7fe1a8539901daedc182bf68aeedb011f894d9db0811390e74afc3e4484dce79e9
  | 8, 82 => 0xa8d21ff06a23256cae4960d4c7cadabf43c0d5b035374c045123750d40c02a33a69b2581f87e766dac89063
  | 8, 83 => 0x60399ac81112259db4be0716d09c68ee1cad5a1d8ae0eaddda306f3d860095c276f51c044c63210fc89fa55
  | 8, 84 => 0x6681342a06f856e220ca1e301138c0112270d35fc49817a5cc5834069ed20608a86f03dc5f49723edf9a43a5
  | 8, 85 => 0x22446440b5628c349b086f93a1f4c03570a8ff9d28e67a2d5a4e009936151bc338935266381803204dc158dc
  | 8, 86 => 0x79837da29c80de224ad87e6a44a03e84d655045ab3956982542a35d6c20fc6906f060f964fc1926f279f81e9
  | 8, 87 => 0x684f401a9e97fec3037b481170de5106f942da4890544e01508496771c7b1ab12b06a26dab4a069a0c044908
  | 8, 88 => 0x94ae3da628c68f2920287d6e290221ca36ce5e4e42022e0eadfc34d59c30579b773929a81a8a86e62e808a92
  | 8, 89 => 0x6c0184894a9690fd19b89b0d4045a9ca88c4ef41839e404045b72c271a8908001144929e5349c2bed7080443
  | 8, 90 => 0x6020db4c5c8d287837c271370f03189b2362244a980448fdc31c2315cedc08b4802218c8911228c8522cb9b
  | 8, 91 => 0xea224544ad06b2b255c2d57e584879ec25626c3f43b1bc4dc76bb2954e6c158be11237e183a51ccf288938b
  | 8, 92 => 0x7e82c19f9c92be226300819632c09b89b3d72bcb987d0df1c4d7c108772b88006f0eae307295b799064e402b
  | 8, 93 => 0x122f41abc306eed29a2a24300d4d0a1900c4ef5012f36a65f87d09b23e800891802b67a444b4c844448183dd
  | 8, 94 => 0x6c81f5de9124044490f0812aea165a830848fd1143697f04484d1372c244a5a4499672c84a912174d20c015c
  | 8, 95 => 0x12b2d9e60ae17c3b460bf8056ddc5435057e210adb4c0220ae2786f2b71e22e20075c448183236f0151d7407
  | 8, 96 => 0xf92b8384960c40c05f1792e0d306611269856e5c11296e224190e52b6d303903501e2b1b70837703b41809a
  | 8, 97 => 0xa8cd008bfe0642ea0bc4d06a0ad490846dc4ae1b87d2c25849b9c95ded20354ba3d8255a64b91123e8adbcc
  | 8, 98 => 0x6d22544486a3010860a4bc1362513f46c056e495fcbb17c73c703e50a8ec015908022ed43111290618cb63d0
  | 8, 99 => 0x22eedabcbf2001504d91e4481f9b39372b67ac891803931721603097c4ae3abdb224d8cbe4bd26eafc5d3d0
  | 8, 100 => 0x6902f8800892ded01d409b0fc379dcade12a9f9011af89ea4a07b8d7cea300789a32cd2408b353d6e7c4dca3
  | 8, 101 => 0x112d8a3486f0e6fa9a28350644482a4364040d64517e2244ad3c4a6022ef54907e06056ded9c9136d307d39e
  | 8, 102 => 0x1fe30d9e36073a4de61b4c984fc260bd16a8da43ab37980fd4378de7652e25dbbb82c2f9ff91e26eda437908
  | 8, 103 => 0x79c464581377a21c01822439310cbcc1566ad303508322444a62063428345b020239313df62280d40ac2a375
  | 8, 104 => 0x1d2d219c3ee26ade1d73fb0a8890b84c51cc2c1a63ae17cd79f40892bea484d973404e4c5812274e405cb1c8
  | 8, 105 => 0xa8afd491198ced88731c8654de237170802d7c580547a043015c597412210a34d26ee4c181082f240037b9b
  | 8, 106 => 0x7f044a630c312a4047fb60056420f7b4c75c18c9bb690222b9c506f236f11a82b46c456c41b4d2c27a5e6133
  | 8, 107 => 0xfd324b98751beef5c88307771f01a9126a63dcab8f9056890890348fe7a5aa0113d84cce44c898f0b01f900
  | 8, 108 => 0x11248444a028e01f84dbbd68b3287306a0224c8afb9b6704dc800546907ac3787d3000c04ac661b8eb84d937
  | 8, 109 => 0x6986ac803388221a8840352f8ffd0f3480d42c267112833335c34cc0c61bc44c0d7a241e65b2a8c644c91054
  | 8, 110 => 0x7fe809b40b08dce28b90fa6a6d6667b621da18c419ec0224fe161281860ac44bea86a2c05f455480fdda411f
  | 8, 111 => 0x21134476cd04011bdd3be582cfc8af9121f42b8bb108524cd035368524d4c893540dee18193b30d404419135
  | 8, 112 => 0x82e0c0af91c57e57ce40be2c20599ba929a465047937174f2ddb16191a6f95f912300cd62238b6a8c8e1ab69
  | 8, 113 => 0x8903fc87202112506642000610ac5d21423ea49efbbd15134c2a40d22447cb9108698e6c3505424847c7d06a
  | 8, 114 => 0xde0c09ba020ea1f4b9b536e61bc4495f68c600f4cd69aa045a611f68b05a6a0be11e59dc5ba86a6725a609b
  | 8, 115 => 0x428a4a6c3b621c2fa6bb3575a47c2a09b57e8155286a4aa80c8cb8c0ded307bb4a76e47db7a246686bc8fc01
  | 8, 116 => 0x71f004c03356a673ded9086c06bc6944d0a8e05fe0790a8e500882b798afdbd4d744826da9bff1b8da48ea92
  | 8, 117 => 0x8ea2a04d8a876c1bc893676f42b99ba241373688927e40420a421806701d5ab4d92242e8e4c172b61be0bb70
  | 8, 118 => 0x12aeec44895252db88008f2241be252929bb37089475698448694db7b626c8cbb080ae48350d20f0f9018353
  | 8, 119 => 0x668f6cf489b646891d12bf406ff9e82000a81bdcdb786810759b9129325a04c1800fad4ddd8de73a9f858389
  | 8, 120 => 0x2c22248fb600a8851011e9524da48fb4c6a6724e437a1064dcaf9082c23304dcdf6986008949d0652326f02b
  | 8, 121 => 0x57e4dca31121745ce2582b942f80378be2c27a5eb8bb0c6f05af1c96a6d3060b947baf304dba757e2c149476
  | 8, 122 => 0x6a6150bf1371372d4afabf2e60ad4911257e44a4206a20056ce787e840f90f4937300725aa1721744487010e
  | 8, 123 => 0x1a4879ddc4b1122e8351736926f88903f023065120df23eda4e833d3d2c284ac13683385ea8ba0fa402344e0
  | 8, 124 => 0xa8de884a026c0854b9980757231ab0896a67a5d536e4fd01837b4026e3483510084eef06005468a0acd7830
  | 8, 125 => 0x6ee2a0379ec2c24001597c2b6851fc0632b6cd2082068bd1881809d15ce29a298c0fa1bded88930040035173
  | 8, 126 => 0x26ede5db9730605e48cb562e6f40ca11b23cec8800830a92dc4a86a0fc2e81a87e2b61504db3d6acd691206a
  | 8, 127 => 0x786206712029ca808c00cc9c938cada141067205409d060044844e28764ddbc07d66a8788909b7fed4dbbb8b
  | 8, 128 => 0x12ad201091f57e0acc03ef6d28088041b1a42f88936e7aed6a73c3517d39a334b7112448181804f02b85f415
  | 8, 129 => 0xd444895b4186adb9c538c6d27b04d86f3ce4ade688917cdb9f783043c51a270e5648fd15f9009d33a200369
  | 8, 130 => 0xde7203e92b2250f89f9003d60d440ceb68442037b869aefe43f20223268c4d8630602b82a3649d602675411
  | 8, 131 => 0x1ff3b83f3496d4d80424350d53b6763d77a0600e7b4c4aad81ec09b236ee053b530def30448ba71c8090f202
  | 8, 132 => 0x6a6ff415a9217c751b009a26e449a991f6f8edd9a9376aa4de51b573006008908497046666b6906057c19483
  | 8, 133 => 0x9deefc8fc0771656dfa06c6f02c1a60541f45cc729000fc275bc35e17c720180ba842ca8d5811392c7de4bd0
  | 8, 134 => 0x9981be2c8c184c47cc043e9e203c180899e020512367670dc2099003d2151b487d6a6ef4310ba136601b24b7
  | 8, 135 => 0x690f927a34c0564ada631f7ca044804f3174f75d981109ad8a053452321f9c13530df3c9c74bb10843889360
  | 8, 136 => 0x69b0d60ab776dcde5af33526e03da9b422f2a482a4f56a6f41953e73d646c2a180150bcdf90b026ef04840b0
  | 8, 137 => 0x6c80c8184231745c9efbf03003e9fa37057f00e158b06ba0c83f179724448b9b731be226302556901a84a86a
  | 8, 138 => 0xfc4fe6582b9eca482a03f0fd3e22bbcc6913dc07bbc7ea0c01834c9ecd4da42920560c85d2bf12ad21af338
  | 8, 139 => 0xc6de9af0899f63fe7d0ed0de5853f06f37c0ac6f06f2b629df2b6e39ed89b80542c33e43f29268ad4d03372
  | 8, 140 => 0x160465aa07057e43815cfe2103b42407e2e643e270307f60add9011449170f5b565253f49593312b3f0c044b
  | 8, 141 => 0x4493bda44ff66ccdc08b85123388afb704fce18322ce9101bcf586f4484dd4942375c4895f80f7a0151d387e
  | 8, 142 => 0x2be4484d85a0fcd152a81117519d9a19069ed5d9c0892451c5a4410224f6d49327524f60741eb2c30c87d06f
  | 8, 143 => 0x23e045a2d012b70068137218e5cc8cbf21da269a63cfa03321b73f426e7a5f242289a23dd986a30101e8021e
  | 8, 144 => 0x102f32120dc7be809120ed448d4df2ba42c2d165b830670d4cbcbaa86a26c2a0be2c244a758f70deef489089
  | 8, 145 => 0x690afe2c8540a87b08035387cdea82cbe1d0ddc5d13f7285cc40d0486e1bc7bb562a69c28196f81a5e4c7b54
  | 8, 146 => 0x97c449e80de1a52ddb4b4c68a5bc5f5082002b85d0c37a0d51d7507798274940326f8269fc44ba0c8784209b
  | 8, 147 => 0x6d2fbdde91f6c66bcc044fa145859c32a71c20cad8113001be4d0117fad228481198257c183690570594923f
  | 8, 148 => 0x35e4fda103011312c37bcc802d4c4ac4a90a4482a4bb15c7a48418082e808f586fa1826c9b937a16601abc60
  | 8, 149 => 0xa205199a8118df1d68793712302a5750e63e1bc449083f0d085d02b70cda5b710006ad31120fa200ed5b4d0d
  | 8, 150 => 0x44934da44ae11e47d4939b2f24481809b2fcd59f205426ed09db35f3926019a38b05647c9585473ecdc9b830
  | 8, 151 => 0x3d2f4d9a9370fcce0ad8906a63de6e89d7aa8099ad107bae6e1a8ed404254c006f7362e841b0c06acdc15be5
  | 8, 152 => 0x1fed984a91970b4444db530602fe040fa3d20c008a0212b3506e11f9464de5b87d7e803d010831364ddffb4c
  | 8, 153 => 0x23e7f1a639b6985cdf202b7d40ac449730601a88000f1f45c02a20266ce6da10ba68a3e9f039406ad0c41bf8
  | 8, 154 => 0x2244488f8bf404294e4b8d4050055f8b07c8152208a7300d78180ae6a8349a40fa7f81501589b8cc56c940be
  | 8, 155 => 0x2c2d20b9b8d65425651b353002a0c00ba3df1bcaf88435f4492a06a98c2f80793739e47dbbb5e0a8e1473342
  | 8, 156 => 0xa02438afb561984242a084057018f4b480fa0c01809584626e030dc698bcdde0352b6f74d7830150fb84ab53
  | 8, 157 => 0x144db09ef6900c85d0a526e5e4180351f4ee437b35
  | 9, 0 => 0x3004490135679444a8d33fa3244a8c37a224eee8bbad23e1f9e711277a26e8b386301455dbbdd75b451e72bf
  | 9, 1 => 0x136a49e742170c60044a24200449d6b4da2946da509b84226c4da022246022786f2241a83551675c0acaf912
  | 9, 2 => 0x300d308908479548a8f3f813644a90bca0de89080112878f2a8b520a3f4781589b7e81f81589b0df4768e518
  | 9, 3 => 0xa43488b0d15224044c03ada4ae4a909c813658437d246a20adfa1120de1f889348224d309bbb76a21fa8e523
  | 9, 4 => 0x9de2268e39206a1a9d6d1475a1be8c02b12ad3e93d177ba5848906fa314704d95f70c5844d86f0de2245d526
  | 9, 5 => 0xa4e26c893bda3e1be92a0213626c4dbad0fd48489161a38d350102b9eef3a1e3dd7ba26dfa1375e6448894ef
  | 9, 6 => 0xdeeb68a11275c4484dd1f79d3dc4dbca20044995180a402c015c210fd3dde502b112601e75208421aa93b4a
  | 9, 7 => 0x301499e751fa461fa10d2a224ef42a3cea32cfe93524300448afa242254a5e75280562e84da02a480ac15912
  | 9, 8 => 0x7cb4b82a3ada28449a882b8782248907e300f3a909610de6008906f6f44de8ed2da585869586f67f46dd6d14
  | 9, 9 => 0x224eb480514224600b09610de6019534aa2c150353ce137471e509b13644a8f5276904008951f9df0f0c007e
  | 9, 10 => 0xa5cd4c8fd1817cd45a63b76bc1bc4d87e794e1a8f528200f28c0112a2d47a8b09b0fc44a92b9213626da889b
  | 9, 11 => 0x13644a8ea027ba1be908bea3026e95cef0fc0ac8909b2bf489012bf056de84dd2675b451fa351a481d5a4112
  | 9, 12 => 0xa393de8e3ca6901bc8906fa5e40290112a4226da552779d4ae7783079c44a8d33f6ac0ade506fa3c0ad9fd18
  | 9, 13 => 0x2c348037cf7a54f2a1e524a434809b95b1374619fd200fc5cd121372000ac31d19428d444d86f0566004dd1c
  | 9, 14 => 0xa441bc15bad5241bdd686fa46721a605468a449ab5180d4fd1fc5293d34988909b9ee0ade521443ca48891c8
  | 9, 15 => 0x9de4489bc3c7bb3bc18526a2b461b4d302253bde5112a434982a06a15d479a2912a484484a82ba3edde94d24
  | 9, 16 => 0x6bc809c3527136da5e508979c449debce7fe1a88934fa3e8084d86a9eef298fbce7ba601c5b51a4145c37bff
  | 9, 17 => 0xdf47e9334275aafc3f51669a6018fd1f0dedc28c51fa48f38c011269549e1e06f6a644a9889b698eee1e519
  | 9, 18 => 0x6ac7a4af86a300cd48929213626e1d87e79c1f8c0202a4d4c884525137451e702b06545cc006a0fc600b9d19
  | 9, 19 => 0xa66eb68a180a401bd4944b1367228a07ea52f2835180061479a9b358794794934c2241f9af07ea64448c0516
  | 9, 20 => 0x224d584dd1b71d4919ad240de2f89bbcaa3c26de752930057c8cbce89626da8a920de0ac379c8794eb68a529
  | 9, 21 => 0xdef283544f52547a9589b2241a815d31390ffc4d82b056e1a91b4c22549a8c51b22426dfc202300f2a8e533
  | 9, 22 => 0x75aca8158a80fd45e1e09b2101bdd682b224ddc4d9800ded468ad1822545a7bb45a354c4f4bff26e85294d16
  | 9, 23 => 0x6a2a4a7bbcaa64449c59cf0fc449ded2084260277b69a47461a60ba7ff3dde55257241bc37bf8a3c4483506f
  | 9, 24 => 0x9df3de8bbca69549e923cea402ea77980137484c052166af294951517d461bd34d1360ada6d320de1f9b809b
  | 9, 25 => 0x524d2a93d200df491b486fa6444a8e09b0df4ae8fc4b056dc04dd1da39499ee87ea300ac9bc4b300f743f06f
  | 9, 26 => 0xa494761dc4b9df4c5e702b8786004db1fa58d205d112694d341a9803d349a25b4aa4e4482a4f7876f289bb35
  | 9, 27 => 0x225455a51120deef69387ea454a8c006a0d4eb68a09ba593de1e1807954869352075a1be98912300f75d6bdd
  | 9, 28 => 0xfc448c03ce6994bde706f89e0ae933ce136d781587e878f39205310fc1a88952422426cc009b1361fa2786f
  | 9, 29 => 0x878d4c37cefa4c04415b1f3004481587e71a1be99d1f57e1f8159c922545a9786f0fd4b5b4bff05747dc6b53
  | 9, 30 => 0xa3b4cc4dd26a2cd2a93b8b7ba1f84d89ba33481de87e76e7a677d16a601bc89356a2cf384d9127ba601f2d2e
  | 9, 31 => 0x7f026c3f51ca4044a8b3f86a24dda8980a4a44a8f07e2bef2a90bada28edde53ca0fd478379800fd479d6d14
  | 9, 32 => 0x776f768e06f57e44a97d150fd3be90b70a384de8c51863e6008951d0606029995f0fc2e88907d224809a602b
  | 9, 33 => 0x7bad2a9389b3007a45806a75d3bc3f348224e35d6bbb0fc1bc0886f160eb437d1770d4be1e11271b468c007e
  | 9, 34 => 0xa4ef2815912a393bd20377a5f48037b4da40eb5a9d300ded79a63ad6bcd15d70ba0de7a69806f30026c37a14
  | 9, 35 => 0xa4947c15937136d46990ba2241bc15bcea5b4845d3dd79cafcc038d1374b0891809ee151e5521a2d3dda551e
  | 9, 36 => 0xde6004dd1f26e1f8183ada4e0d5e742c9df465b8526056f95e552ea4cf39ab52569549e982400df491c5912
  | 9, 37 => 0xa514aa921128780ac4087e6950f2939120ded3d4934a0fc26c8909b79ceb48034f174caa8f86f0d40ac158fa
  | 9, 38 => 0xa2c26e9635e22548da6011136eee1e3ca0defe0803cea32eb68f1e9a421bd9551c75b451dd9128774500887e
  | 9, 39 => 0x16175c601d6d146a2d328fd280fcd4dbd525a2ceb9a6161
  | 10, 0 => 0x1361a84d86a0d44483509b136448c006a0d44483506a3001a83786a0de1bc351120564483506f3001bc3f06a
  | 10, 1 => 0x4483506a
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 14 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_119 roots_119 9 s ws hint
  | 1 => checkCutEntry dom_59 roots_59 8 s ws hint
  | 2 => checkCutEntry dom_103 roots_103 8 s ws hint
  | 3 => checkCutEntry dom_95 roots_95 10 s ws hint
  | 4 => checkCutEntry dom_110 roots_110 6 s ws hint
  | 5 => checkCutEntry dom_123 roots_123 9 s ws hint
  | 6 => checkCutEntry dom_111 roots_111 9 s ws hint
  | 7 => checkCutEntry dom_121 roots_121 6 s ws hint
  | 8 => checkCutEntry dom_107 roots_107 6 s ws hint
  | 9 => checkCutEntry dom_63 roots_63 9 s ws hint
  | 10 => checkCutEntry dom_91 roots_91 7 s ws hint
  | 11 => checkCutEntry dom_126 roots_126 7 s ws hint
  | 12 => checkCutEntry dom_125 roots_125 7 s ws hint
  | 13 => checkCutEntry dom_31 roots_31 7 s ws hint
  | 14 => checkCutEntry dom_47 roots_47 6 s ws hint
  | 15 => checkCutEntry dom_94 roots_94 6 s ws hint
  | 16 => checkCutEntry dom_87 roots_87 8 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 11 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_127 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_119 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_59 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_103 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_95 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_110 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_123 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_111 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_121 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_107 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_63 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_91 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_126 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_125 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_31 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_47 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_94 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_87 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_127 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_127 goalM u ys) : RunD dom_127 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_127 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 1 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 16 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_16 : ∀ i, 16 ≤ i → i < 32 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_32 : ∀ i, 32 ≤ i → i < 48 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_48 : ∀ i, 48 ≤ i → i < 64 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_64 : ∀ i, 64 ≤ i → i < 80 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_80 : ∀ i, 80 ≤ i → i < 95 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 15 80 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 95 → Z 6 i = true := (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split z6_48 (range_split z6_64 z6_80)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 32 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_32 : ∀ i, 32 ≤ i → i < 48 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_48 : ∀ i, 48 ≤ i → i < 64 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_64 : ∀ i, 64 ≤ i → i < 80 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_80 : ∀ i, 80 ≤ i → i < 96 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 80 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_96 : ∀ i, 96 ≤ i → i < 112 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_112 : ∀ i, 112 ≤ i → i < 128 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_128 : ∀ i, 128 ≤ i → i < 144 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_144 : ∀ i, 144 ≤ i → i < 160 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_160 : ∀ i, 160 ≤ i → i < 176 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_176 : ∀ i, 176 ≤ i → i < 192 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 176 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_192 : ∀ i, 192 ≤ i → i < 208 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_208 : ∀ i, 208 ≤ i → i < 224 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 208 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_224 : ∀ i, 224 ≤ i → i < 240 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 224 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_240 : ∀ i, 240 ≤ i → i < 256 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_256 : ∀ i, 256 ≤ i → i < 272 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 256 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_272 : ∀ i, 272 ≤ i → i < 288 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 272 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_288 : ∀ i, 288 ≤ i → i < 304 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 288 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_304 : ∀ i, 304 ≤ i → i < 320 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 304 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_320 : ∀ i, 320 ≤ i → i < 336 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 320 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_336 : ∀ i, 336 ≤ i → i < 352 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 336 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_352 : ∀ i, 352 ≤ i → i < 368 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 352 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_368 : ∀ i, 368 ≤ i → i < 384 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 368 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_384 : ∀ i, 384 ≤ i → i < 400 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 384 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_400 : ∀ i, 400 ≤ i → i < 416 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 400 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_416 : ∀ i, 416 ≤ i → i < 432 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 416 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_432 : ∀ i, 432 ≤ i → i < 448 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 432 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_448 : ∀ i, 448 ≤ i → i < 464 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 448 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_464 : ∀ i, 464 ≤ i → i < 480 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 464 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_480 : ∀ i, 480 ≤ i → i < 496 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 480 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_496 : ∀ i, 496 ≤ i → i < 512 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 496 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_512 : ∀ i, 512 ≤ i → i < 528 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 512 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_528 : ∀ i, 528 ≤ i → i < 544 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 528 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_544 : ∀ i, 544 ≤ i → i < 560 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 544 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_560 : ∀ i, 560 ≤ i → i < 576 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 560 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_576 : ∀ i, 576 ≤ i → i < 592 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 576 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_592 : ∀ i, 592 ≤ i → i < 608 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 592 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_608 : ∀ i, 608 ≤ i → i < 624 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 608 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_624 : ∀ i, 624 ≤ i → i < 640 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 624 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_640 : ∀ i, 640 ≤ i → i < 656 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 640 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_656 : ∀ i, 656 ≤ i → i < 672 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 656 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_672 : ∀ i, 672 ≤ i → i < 688 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 672 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_688 : ∀ i, 688 ≤ i → i < 704 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 688 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_704 : ∀ i, 704 ≤ i → i < 720 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 704 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_720 : ∀ i, 720 ≤ i → i < 736 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 720 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_736 : ∀ i, 736 ≤ i → i < 752 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 736 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_752 : ∀ i, 752 ≤ i → i < 768 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 752 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_768 : ∀ i, 768 ≤ i → i < 784 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 768 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_784 : ∀ i, 784 ≤ i → i < 800 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 784 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_800 : ∀ i, 800 ≤ i → i < 816 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 800 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_816 : ∀ i, 816 ≤ i → i < 832 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 816 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_832 : ∀ i, 832 ≤ i → i < 848 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 832 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_848 : ∀ i, 848 ≤ i → i < 864 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 848 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_864 : ∀ i, 864 ≤ i → i < 880 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 864 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_880 : ∀ i, 880 ≤ i → i < 896 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 880 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_896 : ∀ i, 896 ≤ i → i < 912 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 896 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_912 : ∀ i, 912 ≤ i → i < 928 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 912 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_928 : ∀ i, 928 ≤ i → i < 944 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 928 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_944 : ∀ i, 944 ≤ i → i < 957 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 13 944 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 957 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split z7_0 (range_split z7_16 z7_32)) (range_split (range_split z7_48 z7_64) (range_split z7_80 z7_96))) (range_split (range_split (range_split z7_112 z7_128) (range_split z7_144 z7_160)) (range_split (range_split z7_176 z7_192) (range_split z7_208 z7_224)))) (range_split (range_split (range_split z7_240 (range_split z7_256 z7_272)) (range_split (range_split z7_288 z7_304) (range_split z7_320 z7_336))) (range_split (range_split (range_split z7_352 z7_368) (range_split z7_384 z7_400)) (range_split (range_split z7_416 z7_432) (range_split z7_448 z7_464))))) (range_split (range_split (range_split (range_split z7_480 (range_split z7_496 z7_512)) (range_split (range_split z7_528 z7_544) (range_split z7_560 z7_576))) (range_split (range_split (range_split z7_592 z7_608) (range_split z7_624 z7_640)) (range_split (range_split z7_656 z7_672) (range_split z7_688 z7_704)))) (range_split (range_split (range_split z7_720 (range_split z7_736 z7_752)) (range_split (range_split z7_768 z7_784) (range_split z7_800 z7_816))) (range_split (range_split (range_split z7_832 z7_848) (range_split z7_864 z7_880)) (range_split (range_split z7_896 z7_912) (range_split z7_928 z7_944))))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_0 : ∀ i, 0 ≤ i → i < 16 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_16 : ∀ i, 16 ≤ i → i < 32 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_32 : ∀ i, 32 ≤ i → i < 48 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_48 : ∀ i, 48 ≤ i → i < 64 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_64 : ∀ i, 64 ≤ i → i < 80 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_80 : ∀ i, 80 ≤ i → i < 96 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 80 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_96 : ∀ i, 96 ≤ i → i < 112 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_112 : ∀ i, 112 ≤ i → i < 128 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_128 : ∀ i, 128 ≤ i → i < 144 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_144 : ∀ i, 144 ≤ i → i < 160 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_160 : ∀ i, 160 ≤ i → i < 176 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_176 : ∀ i, 176 ≤ i → i < 192 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 176 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_192 : ∀ i, 192 ≤ i → i < 208 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_208 : ∀ i, 208 ≤ i → i < 224 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 208 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_224 : ∀ i, 224 ≤ i → i < 240 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 224 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_240 : ∀ i, 240 ≤ i → i < 256 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_256 : ∀ i, 256 ≤ i → i < 272 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 256 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_272 : ∀ i, 272 ≤ i → i < 288 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 272 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_288 : ∀ i, 288 ≤ i → i < 304 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 288 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_304 : ∀ i, 304 ≤ i → i < 320 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 304 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_320 : ∀ i, 320 ≤ i → i < 336 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 320 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_336 : ∀ i, 336 ≤ i → i < 352 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 336 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_352 : ∀ i, 352 ≤ i → i < 368 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 352 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_368 : ∀ i, 368 ≤ i → i < 384 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 368 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_384 : ∀ i, 384 ≤ i → i < 400 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 384 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_400 : ∀ i, 400 ≤ i → i < 416 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 400 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_416 : ∀ i, 416 ≤ i → i < 432 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 416 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_432 : ∀ i, 432 ≤ i → i < 448 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 432 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_448 : ∀ i, 448 ≤ i → i < 464 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 448 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_464 : ∀ i, 464 ≤ i → i < 480 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 464 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_480 : ∀ i, 480 ≤ i → i < 496 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 480 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_496 : ∀ i, 496 ≤ i → i < 512 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 496 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_512 : ∀ i, 512 ≤ i → i < 528 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 512 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_528 : ∀ i, 528 ≤ i → i < 544 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 528 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_544 : ∀ i, 544 ≤ i → i < 560 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 544 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_560 : ∀ i, 560 ≤ i → i < 576 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 560 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_576 : ∀ i, 576 ≤ i → i < 592 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 576 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_592 : ∀ i, 592 ≤ i → i < 608 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 592 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_608 : ∀ i, 608 ≤ i → i < 624 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 608 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_624 : ∀ i, 624 ≤ i → i < 640 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 624 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_640 : ∀ i, 640 ≤ i → i < 656 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 640 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_656 : ∀ i, 656 ≤ i → i < 672 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 656 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_672 : ∀ i, 672 ≤ i → i < 688 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 672 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_688 : ∀ i, 688 ≤ i → i < 704 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 688 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_704 : ∀ i, 704 ≤ i → i < 720 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 704 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_720 : ∀ i, 720 ≤ i → i < 736 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 720 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_736 : ∀ i, 736 ≤ i → i < 752 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 736 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_752 : ∀ i, 752 ≤ i → i < 768 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 752 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_768 : ∀ i, 768 ≤ i → i < 784 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 768 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_784 : ∀ i, 784 ≤ i → i < 800 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 784 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_800 : ∀ i, 800 ≤ i → i < 816 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 800 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_816 : ∀ i, 816 ≤ i → i < 832 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 816 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_832 : ∀ i, 832 ≤ i → i < 848 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 832 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_848 : ∀ i, 848 ≤ i → i < 864 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 848 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_864 : ∀ i, 864 ≤ i → i < 880 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 864 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_880 : ∀ i, 880 ≤ i → i < 896 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 880 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_896 : ∀ i, 896 ≤ i → i < 912 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 896 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_912 : ∀ i, 912 ≤ i → i < 928 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 912 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_928 : ∀ i, 928 ≤ i → i < 944 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 928 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_944 : ∀ i, 944 ≤ i → i < 960 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 944 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_960 : ∀ i, 960 ≤ i → i < 976 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 960 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_976 : ∀ i, 976 ≤ i → i < 992 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 976 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_992 : ∀ i, 992 ≤ i → i < 1008 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 992 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1008 : ∀ i, 1008 ≤ i → i < 1024 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1008 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1024 : ∀ i, 1024 ≤ i → i < 1040 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1024 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1040 : ∀ i, 1040 ≤ i → i < 1056 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1040 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1056 : ∀ i, 1056 ≤ i → i < 1072 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1056 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1072 : ∀ i, 1072 ≤ i → i < 1088 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1072 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1088 : ∀ i, 1088 ≤ i → i < 1104 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1088 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1104 : ∀ i, 1104 ≤ i → i < 1120 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1104 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1120 : ∀ i, 1120 ≤ i → i < 1136 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1120 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1136 : ∀ i, 1136 ≤ i → i < 1152 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1136 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1152 : ∀ i, 1152 ≤ i → i < 1168 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1152 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1168 : ∀ i, 1168 ≤ i → i < 1184 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1168 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1184 : ∀ i, 1184 ≤ i → i < 1200 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1184 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1200 : ∀ i, 1200 ≤ i → i < 1216 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1200 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1216 : ∀ i, 1216 ≤ i → i < 1232 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1216 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1232 : ∀ i, 1232 ≤ i → i < 1248 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1232 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1248 : ∀ i, 1248 ≤ i → i < 1264 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1248 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1264 : ∀ i, 1264 ≤ i → i < 1280 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1264 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1280 : ∀ i, 1280 ≤ i → i < 1296 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1280 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1296 : ∀ i, 1296 ≤ i → i < 1303 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 7 1296 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 1303 → Z 8 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z8_0 z8_16) (range_split z8_32 (range_split z8_48 z8_64))) (range_split (range_split z8_80 z8_96) (range_split z8_112 (range_split z8_128 z8_144)))) (range_split (range_split (range_split z8_160 z8_176) (range_split z8_192 (range_split z8_208 z8_224))) (range_split (range_split z8_240 z8_256) (range_split z8_272 (range_split z8_288 z8_304))))) (range_split (range_split (range_split (range_split z8_320 z8_336) (range_split z8_352 (range_split z8_368 z8_384))) (range_split (range_split z8_400 z8_416) (range_split z8_432 (range_split z8_448 z8_464)))) (range_split (range_split (range_split z8_480 z8_496) (range_split z8_512 (range_split z8_528 z8_544))) (range_split (range_split z8_560 (range_split z8_576 z8_592)) (range_split z8_608 (range_split z8_624 z8_640)))))) (range_split (range_split (range_split (range_split (range_split z8_656 z8_672) (range_split z8_688 (range_split z8_704 z8_720))) (range_split (range_split z8_736 z8_752) (range_split z8_768 (range_split z8_784 z8_800)))) (range_split (range_split (range_split z8_816 z8_832) (range_split z8_848 (range_split z8_864 z8_880))) (range_split (range_split z8_896 z8_912) (range_split z8_928 (range_split z8_944 z8_960))))) (range_split (range_split (range_split (range_split z8_976 z8_992) (range_split z8_1008 (range_split z8_1024 z8_1040))) (range_split (range_split z8_1056 z8_1072) (range_split z8_1088 (range_split z8_1104 z8_1120)))) (range_split (range_split (range_split z8_1136 z8_1152) (range_split z8_1168 (range_split z8_1184 z8_1200))) (range_split (range_split z8_1216 (range_split z8_1232 z8_1248)) (range_split z8_1264 (range_split z8_1280 z8_1296)))))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 32 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_32 : ∀ i, 32 ≤ i → i < 48 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_48 : ∀ i, 48 ≤ i → i < 64 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_64 : ∀ i, 64 ≤ i → i < 80 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_80 : ∀ i, 80 ≤ i → i < 96 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 80 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_96 : ∀ i, 96 ≤ i → i < 112 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_112 : ∀ i, 112 ≤ i → i < 128 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_128 : ∀ i, 128 ≤ i → i < 144 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_144 : ∀ i, 144 ≤ i → i < 160 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_160 : ∀ i, 160 ≤ i → i < 176 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_176 : ∀ i, 176 ≤ i → i < 192 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 176 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_192 : ∀ i, 192 ≤ i → i < 208 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_208 : ∀ i, 208 ≤ i → i < 224 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 208 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_224 : ∀ i, 224 ≤ i → i < 240 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 224 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_240 : ∀ i, 240 ≤ i → i < 256 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_256 : ∀ i, 256 ≤ i → i < 272 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 256 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_272 : ∀ i, 272 ≤ i → i < 288 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 272 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_288 : ∀ i, 288 ≤ i → i < 304 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 288 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_304 : ∀ i, 304 ≤ i → i < 320 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 304 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_320 : ∀ i, 320 ≤ i → i < 336 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 320 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_336 : ∀ i, 336 ≤ i → i < 349 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 13 336 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 349 → Z 9 i = true := (range_split (range_split (range_split (range_split z9_0 z9_16) (range_split z9_32 (range_split z9_48 z9_64))) (range_split (range_split z9_80 (range_split z9_96 z9_112)) (range_split z9_128 (range_split z9_144 z9_160)))) (range_split (range_split (range_split z9_176 z9_192) (range_split z9_208 (range_split z9_224 z9_240))) (range_split (range_split z9_256 (range_split z9_272 z9_288)) (range_split z9_304 (range_split z9_320 z9_336)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z10_0 : ∀ i, 0 ≤ i → i < 16 → Z 10 i = true := span_ok (by decide +kernel : span (Z 10) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z10_16 : ∀ i, 16 ≤ i → i < 25 → Z 10 i = true := span_ok (by decide +kernel : span (Z 10) 9 16 = true)
private theorem z10 : ∀ i, 0 ≤ i → i < 25 → Z 10 i = true := (range_split z10_0 z10_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z11 : ∀ i, 0 ≤ i → i < 1 → Z 11 i = true := span_ok (by decide +kernel : span (Z 11) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 11) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
  · exact fun i hi => z6 i (Nat.zero_le i) hi
  · exact fun i hi => z7 i (Nat.zero_le i) hi
  · exact fun i hi => z8 i (Nat.zero_le i) hi
  · exact fun i hi => z9 i (Nat.zero_le i) hi
  · exact fun i hi => z10 i (Nat.zero_le i) hi
  · exact fun i hi => z11 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_127 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 6 6 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 11) (h : RunD dom_127 goalM s xsM) : False := by
  have hmin : 6 ≤ s := by
    have hl := run_len h; change 7 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_127 roots_127 goal_127 12 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_127 goal_127 := by
    have h0 : isConstB dom_127 goal_127 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_127

theorem low_127 : Lower dom_127 roots_127 goal_127 12 := S_127.noCircuit

def target (x : Fin 7 → Bool) : Bool := (22706260632414255673146454326654738271 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [4, 5]⟩, ⟨.and, [4, 3]⟩, ⟨.or, [6, 8]⟩, ⟨.or, [1, 9]⟩, ⟨.and, [7, 10]⟩, ⟨.or, [2, 11]⟩, ⟨.and, [6, 2]⟩, ⟨.or, [3, 13]⟩, ⟨.and, [14, 1]⟩, ⟨.or, [0, 15]⟩, ⟨.and, [12, 16]⟩, ⟨.not, [17]⟩], 18⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 7 target 12 :=
  ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

def ptN (r : Nat) : Fin 7 → Bool := fun i => r.testBit i.val

theorem row_data : ∀ r : Fin 128, dom_127.testBit r.val = true →
    roots_127.map (·.testBit r.val) = List.ofFn (ptN r.val) ∧
    goal_127.testBit r.val = target (ptN r.val) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 target t → 12 ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ roots_127, Avail mask256 roots_127 v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates roots_127 hfan 0 roots_127 roots_127 rfl hsup0
  set out := (execN C.gates roots_127).getD C.output 0
  have hout : out &&& dom_127 = goal_127 &&& dom_127 := by
    apply Nat.eq_of_testBit_eq
    intro r
    rw [Nat.testBit_and, Nat.testBit_and]
    cases hd : dom_127.testBit r with
    | false => simp
    | true =>
      simp only [Bool.and_true]
      have hlt : r < 128 := by
        by_contra! bad
        have z := Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : dom_127 < 2 ^ 128)
          (Nat.pow_le_pow_right (by decide : 0 < 2) bad))
        rw [hd] at z
        contradiction
      obtain ⟨raw, truth⟩ := row_data ⟨r, hlt⟩ hd
      have h1 := execN_bit C.gates roots_127 r (by omega) (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [raw] at h2
      have hgd : ((execN C.gates roots_127).map (·.testBit r)).getD C.output false =
          out.testBit r := by
        simp only [out, List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates roots_127)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      exact h2.trans ((hev (ptN r)).trans truth.symm)
  have hav_out : Avail mask256 bank out := by
    by_cases hi : C.output < (execN C.gates roots_127).length
    · exact hsup _ (getD_mem hi)
    · rw [show out = 0 from List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hd63 : dom_127 &&& mask256 = dom_127 := by decide
  have hm256 : mask256 &&& mask256 = mask256 := by decide
  have houtm : (out &&& mask256) &&& dom_127 = goal_127 &&& dom_127 := by
    rw [Nat.and_assoc, Nat.and_comm mask256 dom_127, hd63, hout]
  have hncT : ¬ IsConst dom_127 goal_127 := by unfold IsConst; decide +kernel
  have hnc_m : ¬ IsConst dom_127 (out &&& mask256) := fun hc => hncT (by rcases hc with h0 | h1; exact Or.inl (houtm.symm.trans h0); exact Or.inr (houtm.symm.trans h1))
  have hnc_256 : ¬ IsConst mask256 out := fun hc => hnc_m (by
    rcases hc with h0 | h1
    · exact Or.inl (by rw [h0]; simp)
    · exact Or.inr (by rw [h1, Nat.and_comm, hd63]))
  obtain ⟨s, ws, hs, _, hws, hrun⟩ := reach_to_run hm256 hnc_256 hr hav_out
  have hwsD : ∀ w ∈ ws, Avail dom_127 roots_127 w := fun w hw => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 (hws w hw)
    exact Or.inr ⟨u, hu, by rw [Nat.and_assoc, Nat.and_comm mask256 dom_127, hd63]⟩
  obtain ⟨q, next, hq, hav_q, hqp⟩ := contraction hd63 hd63 hnc_m hrun (show NatReach dom_127 roots_127 0 roots_127 from rfl) hwsD
  have hL := low_127 q next hq (avail_of_eq houtm hav_q)
  show 12 ≤ t
  have : C.gates.length ≤ t := hsz
  omega

end PEqualNP.Outside.V_meta_97308__k12_aux

theorem PEqualNP.Outside.V_meta_97308__k12 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (22706260632414255673146454326654738271 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (22706260632414255673146454326654738271 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_97308__k12_aux.upper, PEqualNP.Outside.V_meta_97308__k12_aux.lower⟩
