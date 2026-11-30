import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_78399__k11_aux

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
  (T >>> (w * i)) &&& (if w == 32 then 4294967295 else if w == 52 then 4503599627370495 else if w == 64 then 18446744073709551615 else if w == 256 then mask256 else 2 ^ w - 1)

def bsr (read : Nat → Nat) (h : Nat) : Nat → Nat → Nat → Nat
  | 0, lo, _ => lo
  | f + 1, lo, hi =>
    if lo + 1 < hi then
      (if read ((lo + hi) / 2) ≤ h then bsr read h f ((lo + hi) / 2) hi
       else bsr read h f lo ((lo + hi) / 2))
    else lo

def hw256 (seed w : Nat) : Nat :=
  let a0 := (((w &&& 4294967295) ^^^ seed) * 2654435761) &&& 4294967295
  let a1 := (((a0 ^^^ (a0 >>> 16)) * 2246822519) +
            ((((w >>> 32) &&& 4294967295) ^^^ seed) * 3266489917) +
            ((((w >>> 64) &&& 4294967295) ^^^ seed) * 668265263) +
            ((((w >>> 96) &&& 4294967295) ^^^ seed) * 374761393) +
            ((((w >>> 128) &&& 4294967295) ^^^ seed) * 1274126177) +
            ((((w >>> 160) &&& 4294967295) ^^^ seed) * 2869860233) +
            ((((w >>> 192) &&& 4294967295) ^^^ seed) * 1640531527) +
            ((((w >>> 224) &&& 4294967295) ^^^ seed) * 2654435761)) &&& 4294967295
  let y := ((a1 ^^^ (a1 >>> 16)) * 2246822519) &&& 4294967295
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
def RunK (d y : Nat) (t : ℕ) (nn : Bool) (ws : List Nat) : Prop :=
  ∀ P : ℕ → Bool → List Nat → Prop, P 0 false [y] →
    (∀ {s nn xs zs}, List.Perm xs zs → P s nn xs → P s nn zs) →
    (∀ {s a r} (next_nn save : Bool),
      negD d a ≠ 0 → negD d a ≠ d → negD d a ∉ (a :: r) →
      P s next_nn (negD d a :: kept save a r) → P (s + 1) true (a :: r)) →
    (∀ {s nn a b r} (c ka kb : Bool),
      (if c then andD d a b else orD d a b) ≠ 0 →
      (if c then andD d a b else orD d a b) ≠ d →
      (if c then andD d a b else orD d a b) ∉ (a :: b :: r) →
      P s nn ((if c then andD d a b else orD d a b) :: kept ka a (kept kb b r)) →
      P (s + 1) nn (a :: b :: r)) → P t nn ws

section
variable {d y : Nat}

theorem RunK.done : RunK d y 0 false [y] := fun _ dn _ _ _ => dn
theorem RunK.perm {s nn xs zs} (p : List.Perm xs zs) (h : RunK d y s nn xs) :
    RunK d y s nn zs := fun P dn q u b => q p (h P dn q u b)
theorem RunK.one {s a r} (next_nn save : Bool)
    (h0 : negD d a ≠ 0) (hd : negD d a ≠ d) (hm : negD d a ∉ (a :: r))
    (h : RunK d y s next_nn (negD d a :: kept save a r)) :
    RunK d y (s + 1) true (a :: r) := fun P dn q u b => u next_nn save h0 hd hm (h P dn q u b)
theorem RunK.two {s nn a b r} (c ka kb : Bool)
    (h0 : (if c then andD d a b else orD d a b) ≠ 0)
    (hd : (if c then andD d a b else orD d a b) ≠ d)
    (hm : (if c then andD d a b else orD d a b) ∉ (a :: b :: r))
    (h : RunK d y s nn ((if c then andD d a b else orD d a b) :: kept ka a (kept kb b r))) :
    RunK d y (s + 1) nn (a :: b :: r) := fun P dn q u v => v c ka kb h0 hd hm (h P dn q u v)

theorem RunK.fold {P : ∀ t nn ws, RunK d y t nn ws → Prop}
    (done : P 0 false [y] RunK.done)
    (perm : ∀ {s nn xs zs} (hp : List.Perm xs zs) (h : RunK d y s nn xs),
      P s nn xs h → P s nn zs (RunK.perm hp h))
    (one : ∀ {s a r} (next_nn save : Bool)
      (h0 : negD d a ≠ 0) (hd : negD d a ≠ d) (hm : negD d a ∉ (a :: r))
      (h : RunK d y s next_nn (negD d a :: kept save a r)),
      P _ _ _ h → P _ _ _ (RunK.one next_nn save h0 hd hm h))
    (two : ∀ {s nn a b r} (c ka kb : Bool)
      (h0 : (if c then andD d a b else orD d a b) ≠ 0)
      (hd : (if c then andD d a b else orD d a b) ≠ d)
      (hm : (if c then andD d a b else orD d a b) ∉ (a :: b :: r))
      (h : RunK d y s nn ((if c then andD d a b else orD d a b) :: kept ka a (kept kb b r))),
      P _ _ _ h → P _ _ _ (RunK.two c ka kb h0 hd hm h))
    {t nn ws} (h : RunK d y t nn ws) : P t nn ws h := by
  have hex := h (fun s nn xs => ∃ h' : RunK d y s nn xs, P s nn xs h')
    ⟨RunK.done, done⟩
    (fun hp ⟨h', ih⟩ => ⟨RunK.perm hp h', perm hp h' ih⟩)
    (fun next_nn k h0 hd hm ⟨h', ih⟩ => ⟨RunK.one next_nn k h0 hd hm h', one next_nn k h0 hd hm h' ih⟩)
    (fun c a b h0 hd hm ⟨h', ih⟩ => ⟨RunK.two c a b h0 hd hm h', two c a b h0 hd hm h' ih⟩)
  exact hex.elim fun _ hp => hp
end

theorem runD_to_runK {d y s ws} (h : RunD d y s ws) :
    RunK d y s false ws ∨ RunK d y s true ws := by
  induction h using Run.fold with
  | done => exact Or.inl RunK.done
  | perm hp _ ih => exact ih.elim (fun h => Or.inl (RunK.perm hp h)) (fun h => Or.inr (RunK.perm hp h))
  | one save h0 hd hm _ ih =>
    exact ih.elim (fun h => Or.inr (RunK.one false save h0 hd hm h))
      (fun h => Or.inr (RunK.one true save h0 hd hm h))
  | two c ka kb h0 hd hm _ ih =>
    exact ih.elim (fun h => Or.inl (RunK.two c ka kb h0 hd hm h))
      (fun h => Or.inr (RunK.two c ka kb h0 hd hm h))

theorem runK_to_runD {d y s nn ws} (h : RunK d y s nn ws) : RunD d y s ws := by
  induction h using RunK.fold with
  | done => exact Run.done
  | perm hp _ ih => exact Run.perm hp ih
  | one _ save h0 hd hm _ ih => exact Run.one save h0 hd hm ih
  | two c ka kb h0 hd hm _ ih => exact Run.two c ka kb h0 hd hm ih

theorem runK_zero {d y t nn ws} (h : RunK d y t nn ws) :
    t = 0 → nn = false ∧ ws = [y] := by
  induction h using RunK.fold with
  | done => simp
  | perm p _ ih =>
    intro ht
    obtain ⟨hnn, hws⟩ := ih ht
    rw [hws] at p
    exact ⟨hnn, List.perm_singleton.1 p.symm⟩
  | one => simp
  | two => simp

theorem runK_len {d y s nn ws} (h : RunK d y s nn ws) :
    ws.length ≤ (if nn then s else s + 1) := by
  induction h using RunK.fold with
  | done => simp
  | perm hp _ ih => rwa [← hp.length_eq]
  | one next_nn save _ _ _ _ ih => cases next_nn <;> cases save <;> simp_all [kept] <;> omega
  | @two _ nn _ _ _ conj ka kb _ _ _ _ ih => cases nn <;> cases conj <;> cases ka <;> cases kb <;> simp_all [kept] <;> omega

theorem runK_bits_le {d y s nn ws} (h : RunK d y s nn ws) (hnn : nn = false) (i j : Nat)
    (hi : d.testBit i = true) (hj : d.testBit j = true)
    (hw : ∀ w ∈ ws, w.testBit i ≤ w.testBit j) : y.testBit i ≤ y.testBit j := by
  induction h using RunK.fold with
  | done => exact hw _ (by simp)
  | perm hp _ ih => exact ih hnn (fun w h => hw w (hp.mem_iff.1 h))
  | one => simp at hnn
  | two conj ka kb _ _ _ _ ih =>
    apply ih hnn
    have ha := hw _ List.mem_cons_self
    have hb := hw _ (List.mem_cons_of_mem _ List.mem_cons_self)
    intro w hm
    rcases List.mem_cons.1 hm with rfl | hm
    · cases conj <;> simp only [andD, orD, ite_true, Bool.false_eq_true, ite_false,
        Nat.testBit_and, Nat.testBit_or, hi, hj, Bool.and_true] <;> grind
    · rw [mem_kept, mem_kept] at hm
      rcases hm with ⟨_, rfl⟩ | ⟨_, rfl⟩ | hr
      · exact ha
      · exact hb
      · exact hw _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr))

theorem applyMoves_runK {d Y s nn} (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true)
    (hd : applyMoves ms d = d) (hY : applyMoves ms Y = Y) {ws} (h : RunK d Y s nn ws) :
    RunK d Y s nn (ws.map (applyMoves ms)) := by
  obtain ⟨hand, hor, hxor, h0, h256⟩ := applyMoves_hom ms hok
  have hinj := applyMoves_inj ms hok
  have hneg : ∀ a, applyMoves ms (negD d a) = negD d (applyMoves ms a) := fun a => by
    simp only [negD, hand, hxor, h256, hd]
  have hand' : ∀ a b, applyMoves ms (andD d a b) = andD d (applyMoves ms a) (applyMoves ms b) := fun a b => by
    simp only [andD, hand, hd]
  have hor' : ∀ a b, applyMoves ms (orD d a b) = orD d (applyMoves ms a) (applyMoves ms b) := fun a b => by
    simp only [orD, hand, hor, hd]
  rw [← hY]
  induction h using RunK.fold with
  | done => exact RunK.done
  | perm hp _ ih => exact RunK.perm (hp.map _) ih
  | @one s a r next_nn save hne0 hned hnm _ ih =>
    have e1 : (negD d a :: kept save a r).map (applyMoves ms) =
        negD d (applyMoves ms a) :: kept save (applyMoves ms a) (r.map (applyMoves ms)) := by
      simp [kept_map, hneg]
    rw [e1] at ih
    refine RunK.one next_nn save ?_ ?_ ?_ ih
    · intro e; rw [← hneg] at e; exact hne0 (hinj (e.trans h0.symm))
    · intro e; rw [← hneg] at e; exact hned (hinj (e.trans hd.symm))
    · rw [← hneg, ← List.map_cons, List.mem_map]; rintro ⟨x, hx, he⟩; exact hnm (hinj he ▸ hx)
  | @two s nn a b r conj ka kb hne0 hned hnm _ ih =>
    have eop : applyMoves ms (if conj then andD d a b else orD d a b) =
        (if conj then andD d (applyMoves ms a) (applyMoves ms b) else orD d (applyMoves ms a) (applyMoves ms b)) := by
      cases conj <;> simp [hand', hor']
    have e1 : ((if conj then andD d a b else orD d a b) :: kept ka a (kept kb b r)).map (applyMoves ms) =
        (if conj then andD d (applyMoves ms a) (applyMoves ms b) else orD d (applyMoves ms a) (applyMoves ms b)) ::
          kept ka (applyMoves ms a) (kept kb (applyMoves ms b) (r.map (applyMoves ms))) := by
      simp [kept_map, eop]
    rw [e1] at ih
    refine RunK.two conj ka kb ?_ ?_ ?_ ih
    · intro e; rw [← eop] at e; exact hne0 (hinj (e.trans h0.symm))
    · intro e; rw [← eop] at e; exact hned (hinj (e.trans hd.symm))
    · rw [← eop, ← List.map_cons, ← List.map_cons, List.mem_map]; rintro ⟨x, hx, he⟩; exact hnm (hinj he ▸ hx)

theorem pickMin_runK {dm Y u nn} (seed : Nat) (orig : List Nat) (h0 : RunK dm Y u nn orig) :
    ∀ (syms : List (List (Nat × Nat))) (best : List Nat) (bestH : Nat),
      syms.all (fun ms => ms.all moveOK256 && (applyMoves ms dm == dm) && (applyMoves ms Y == Y)) = true →
      RunK dm Y u nn best →
      RunK dm Y u nn (pickMin seed orig syms best bestH)
  | [], _, _, _, hb => hb
  | ms :: rest, best, bestH, hok, hb => by
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at hok
    unfold pickMin; dsimp only; split
    · exact pickMin_runK seed orig h0 rest _ _ hok.2 (applyMoves_runK ms hok.1.1.1 hok.1.1.2 hok.1.2 h0)
    · exact pickMin_runK seed orig h0 rest best bestH hok.2 hb

def coversK (pairs : List (Nat × Nat)) (nn : Bool) (ws : List Nat) : Bool :=
  if !nn then
    pairs.all (fun p => ws.any (fun w => !w.testBit p.1 && w.testBit p.2))
  else
    pairs.all (fun p => ws.any (fun w => w.testBit p.1 != w.testBit p.2))

theorem coversK_ok {d T s nn} (hd : d &&& mask256 = d)
    (pairs : List (Nat × Nat))
    (hpairs : pairs.all (fun p => d.testBit p.1 && d.testBit p.2 && !(T &&& d).testBit p.1 && (T &&& d).testBit p.2) = true)
    {ws : List Nat} (h : RunK d (T &&& d) s nn ws) : coversK pairs nn ws = true := by
  cases nn with
  | false =>
    simp only [coversK, Bool.not_false, ↓reduceIte, List.all_eq_true, List.any_eq_true]
    intro ⟨u, v⟩ hm
    have hp := List.all_eq_true.1 hpairs (u, v) hm
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp
    by_contra! hall
    have hle := runK_bits_le h rfl v u hp.1.1.2 hp.1.1.1 (fun w hw => by
      have hbad := hall w hw
      cases hu : w.testBit u <;> cases hv : w.testBit v <;> simp_all)
    rw [hp.1.2, hp.2] at hle; contradiction
  | true =>
    simp only [coversK, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.all_eq_true, List.any_eq_true, bne_iff_ne]
    intro ⟨u, v⟩ hm
    have hp := List.all_eq_true.1 hpairs (u, v) hm
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp
    by_contra! hall
    have heq := runD_bits hd (runK_to_runD h) u v hp.1.1.1 hp.1.1.2 hall
    rw [hp.1.2, hp.2] at heq; contradiction

def coversDK (mp : Nat) (nn : Bool) (dws : List (Nat × Nat × Nat)) : Bool :=
  if !nn then
    dws.foldl (fun acc d => acc ||| ((d.2.1 ^^^ mp) &&& d.2.2)) 0 == mp
  else
    dws.foldl (fun acc d => acc ||| (d.2.1 ^^^ d.2.2)) 0 == mp

theorem coversDK_eq (pairs : List (Nat × Nat)) (nn : Bool) (ws : List Nat) :
    coversDK (maskP pairs.length) nn (ws.map (fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w))) =
      coversK pairs nn ws := by
  set r1s := pairs.map Prod.fst
  set r2s := pairs.map Prod.snd
  set mp := maskP pairs.length
  have hr1 : r1s.length = pairs.length := List.length_map _
  have hr2 : r2s.length = pairs.length := List.length_map _
  cases nn with
  | false =>
    simp only [coversDK, coversK, Bool.not_false, ↓reduceIte]
    apply Bool.eq_iff_iff.2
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
  | true =>
    simp only [coversDK, coversK, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    apply Bool.eq_iff_iff.2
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

theorem cov3_coversDK (mp : Nat) (nn : Bool) (dw : Nat × Nat × Nat) (rest : List (Nat × Nat × Nat)) :
    ((cov3 mp (!nn) rest).1 ||| colB mp (!nn) dw.2 == mp) = coversDK mp nn (dw :: rest) := by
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
  cases nn <;> simp only [coversDK, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  · exact congrArg (· == mp) (hf true)
  · exact congrArg (· == mp) (hf false)

def nextK (dm s : Nat) (nn : Bool) (ws : List Nat) (f : Bool → List Nat → Bool) : Bool :=
  let len := ws.length
  let maxBin := if nn then s else s + 1
  ws.any fun a =>
    let ra := ws.erase a
    (nn &&
      (let w := negD dm a
       w != 0 && w != dm && !(ws.contains w) &&
         ((len ≤ s + 1 && f false (w :: ra)) ||
          (len + 1 ≤ s + 1 && f false (w :: a :: ra)) ||
          (len ≤ s && f true (w :: ra)) ||
          (len + 1 ≤ s && f true (w :: a :: ra))))) ||
    ra.any fun b =>
      a ≤ b && (let r := ra.erase b
        [false, true].any fun conj =>
          let w := if conj then andD dm a b else orD dm a b
          w != 0 && w != dm && !(ws.contains w) &&
            ((len - 1 ≤ maxBin && f nn (w :: r)) ||
             (len ≤ maxBin && (f nn (w :: a :: r) || f nn (w :: b :: r))) ||
             (len + 1 ≤ maxBin && f nn (w :: a :: b :: r))))

theorem nextK_one {dm y a rest} {next_nn save : Bool} {s ws} (p : (a :: rest).Perm ws)
    (h0 : negD dm a ≠ 0) (hd : negD dm a ≠ dm) (hnm : negD dm a ∉ (a :: rest))
    (h : RunK dm y s next_nn (negD dm a :: kept save a rest))
    (f : Bool → List Nat → Bool) (hf : ∀ b ys, RunK dm y s b ys → f b ys = true) :
    nextK dm s true ws f = true := by
  have ha := p.mem_iff.1 List.mem_cons_self
  have pr : rest.Perm (ws.erase a) := (p.trans (List.perm_cons_erase ha)).cons_inv
  have hh := runK_len h; have hl := p.length_eq; simp only [List.length_cons] at hl hh
  have hnc : ws.contains (negD dm a) = false := by
    cases h' : ws.contains (negD dm a) with
    | false => rfl
    | true => exact absurd (p.mem_iff.2 (by simpa using h')) hnm
  have h0b : (negD dm a != 0) = true := bne_iff_ne.2 h0
  have hdb : (negD dm a != dm) = true := bne_iff_ne.2 hd
  unfold nextK; dsimp only
  apply List.any_eq_true.2 ⟨a, ha, ?_⟩
  rw [Bool.or_eq_true]; left
  simp only [Bool.true_and, h0b, hdb, hnc, Bool.not_false]
  have ht := hf next_nn _ (RunK.perm ((keep_perm pr save a).cons _) h)
  cases next_nn <;> cases save <;> simp [kept] at ht hh <;>
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  · exact Or.inl (Or.inl (Or.inl ⟨by omega, ht⟩))
  · exact Or.inl (Or.inl (Or.inr ⟨by omega, ht⟩))
  · exact Or.inl (Or.inr ⟨by omega, ht⟩)
  · exact Or.inr ⟨by omega, ht⟩

theorem nextK_two_sorted {dm y a b rest} {nn conj ka kb : Bool} {s ws} (hab : a ≤ b)
    (p : (a :: b :: rest).Perm ws)
    (h0 : (if conj then andD dm a b else orD dm a b) ≠ 0)
    (hd : (if conj then andD dm a b else orD dm a b) ≠ dm)
    (hnm : (if conj then andD dm a b else orD dm a b) ∉ (a :: b :: rest))
    (h : RunK dm y s nn ((if conj then andD dm a b else orD dm a b) :: kept ka a (kept kb b rest)))
    (f : Bool → List Nat → Bool) (hf : ∀ b ys, RunK dm y s b ys → f b ys = true) :
    nextK dm s nn ws f = true := by
  have ha := p.mem_iff.1 List.mem_cons_self
  have pp := (p.trans (List.perm_cons_erase ha)).cons_inv
  have hb := pp.mem_iff.1 List.mem_cons_self
  have pr := (pp.trans (List.perm_cons_erase hb)).cons_inv
  have hh := runK_len h; have hl := p.length_eq; simp only [List.length_cons] at hl hh
  have hnc : ws.contains (if conj then andD dm a b else orD dm a b) = false := by
    cases h' : ws.contains (if conj then andD dm a b else orD dm a b) with
    | false => rfl
    | true => exact absurd (p.mem_iff.2 (by simpa using h')) hnm
  have h0b : ((if conj then andD dm a b else orD dm a b) != 0) = true := bne_iff_ne.2 h0
  have hdb : ((if conj then andD dm a b else orD dm a b) != dm) = true := bne_iff_ne.2 hd
  unfold nextK; dsimp only
  apply List.any_eq_true.2 ⟨a, ha, ?_⟩
  rw [Bool.or_eq_true]; right; apply List.any_eq_true.2 ⟨b, hb, ?_⟩
  rw [Bool.and_eq_true]; refine ⟨decide_eq_true hab, ?_⟩
  apply List.any_eq_true.2 ⟨conj, by cases conj <;> simp, ?_⟩
  simp only [h0b, hdb, hnc, Bool.not_false, Bool.true_and]
  have ht := hf nn _ (RunK.perm ((keep_perm (keep_perm pr kb b) ka a).cons _) h)
  cases ka <;> cases kb <;> simp only [kept, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at ht hh ⊢
  · exact Or.inl (Or.inl ⟨by cases nn <;> simp at hh ⊢ <;> omega, ht⟩)
  · exact Or.inl (Or.inr ⟨by cases nn <;> simp at hh ⊢ <;> omega, Or.inr ht⟩)
  · exact Or.inl (Or.inr ⟨by cases nn <;> simp at hh ⊢ <;> omega, Or.inl ht⟩)
  · exact Or.inr ⟨by cases nn <;> simp at hh ⊢ <;> omega, ht⟩

theorem nextK_two {dm y a b rest} {nn conj ka kb : Bool} {s ws} (p : (a :: b :: rest).Perm ws)
    (h0 : (if conj then andD dm a b else orD dm a b) ≠ 0)
    (hd : (if conj then andD dm a b else orD dm a b) ≠ dm)
    (hnm : (if conj then andD dm a b else orD dm a b) ∉ (a :: b :: rest))
    (h : RunK dm y s nn ((if conj then andD dm a b else orD dm a b) :: kept ka a (kept kb b rest)))
    (f : Bool → List Nat → Bool) (hf : ∀ b ys, RunK dm y s b ys → f b ys = true) :
    nextK dm s nn ws f = true := by
  rcases le_total a b with hab | hba
  · exact nextK_two_sorted hab p h0 hd hnm h f hf
  · have he : (if conj then andD dm a b else orD dm a b) = (if conj then andD dm b a else orD dm b a) := by
      cases conj <;> simp [andD, orD, Nat.and_comm, Nat.or_comm]
    have hnm' : (if conj then andD dm b a else orD dm b a) ∉ (b :: a :: rest) := by
      rw [← he]; intro hm; exact hnm ((List.Perm.swap _ _ _).mem_iff.1 hm)
    apply nextK_two_sorted (conj := conj) (ka := kb) (kb := ka) hba ((List.Perm.swap _ _ _).trans p)
      (he ▸ h0) (he ▸ hd) hnm' _ f hf
    rw [he] at h; apply RunK.perm (List.Perm.cons _ ?_) h
    cases ka <;> cases kb <;> simp [kept]; exact List.Perm.swap _ _ _

theorem nextK_complete {dm y t nn ws} (h : RunK dm y t nn ws) :
    ∀ s, t = s + 1 → ∀ zs, ws.Perm zs → ∀ f : Bool → List Nat → Bool,
      (∀ b ys, RunK dm y s b ys → f b ys = true) →
      nextK dm s nn zs f = true := by
  induction h using RunK.fold with
  | done => simp
  | perm p _ ih => intro s he zs q; exact ih s he zs (p.trans q)
  | one next_nn save h0 hd hnm h _ => intro s he zs p f hf; cases he; exact nextK_one p h0 hd hnm h f hf
  | two conj ka kb h0 hd hnm h _ => intro s he zs p f hf; cases he; exact nextK_two p h0 hd hnm h f hf

def nextK_decor (dm mp s : Nat) (nn : Bool) (dws : List (Nat × Nat × Nat))
    (f : Bool → List (Nat × Nat × Nat) → Bool) : Bool :=
  let len := dws.length
  let maxBin := if nn then s else s + 1
  dws.any fun da =>
    let a := da.1
    let ra := dws.erase da
    (nn &&
      (let w := negD dm a
       w != 0 && w != dm && !(dws.any (fun x => x.1 == w)) &&
         let dw := (w, da.2.1 ^^^ mp, da.2.2 ^^^ mp)
         ((len ≤ s + 1 && f false (dw :: ra)) ||
          (len + 1 ≤ s + 1 && f false (dw :: da :: ra)) ||
          (len ≤ s && f true (dw :: ra)) ||
          (len + 1 ≤ s && f true (dw :: da :: ra))))) ||
    ra.any fun db =>
      let b := db.1
      a ≤ b && (let r := ra.erase db
        [false, true].any fun conj =>
          let w := if conj then andD dm a b else orD dm a b
          w != 0 && w != dm && !(dws.any (fun x => x.1 == w)) &&
            let dw := if conj then (w, da.2.1 &&& db.2.1, da.2.2 &&& db.2.2)
                      else (w, da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)
            ((len - 1 ≤ maxBin && f nn (dw :: r)) ||
             (len ≤ maxBin && (f nn (dw :: da :: r) || f nn (dw :: db :: r))) ||
             (len + 1 ≤ maxBin && f nn (dw :: da :: db :: r))))

theorem nextK_decor_gen (dm mp s : Nat) (nn : Bool) (dec : Nat → Nat × Nat × Nat)
    (hfst : ∀ w, (dec w).1 = w)
    (hneg : ∀ a, (negD dm a, (dec a).2.1 ^^^ mp, (dec a).2.2 ^^^ mp) = dec (negD dm a))
    (hbin : ∀ (c : Bool) a b,
      (if c then (if c then andD dm a b else orD dm a b, (dec a).2.1 &&& (dec b).2.1, (dec a).2.2 &&& (dec b).2.2)
       else (if c then andD dm a b else orD dm a b, (dec a).2.1 ||| (dec b).2.1, (dec a).2.2 ||| (dec b).2.2)) =
      dec (if c then andD dm a b else orD dm a b))
    (ws : List Nat) (g : Bool → List (Nat × Nat × Nat) → Bool) :
    nextK_decor dm mp s nn (ws.map dec) g = nextK dm s nn ws (fun b zs => g b (zs.map dec)) := by
  have hinj : Function.Injective dec := fun x y h => by rw [← hfst x, ← hfst y, h]
  have herase : ∀ (l : List Nat) x, (l.map dec).erase (dec x) = (l.erase x).map dec :=
    fun l x => erase_map_inj dec hinj l x
  have hcont : ∀ (l : List Nat) w, (l.map dec).any (fun x => x.1 == w) = l.contains w := by
    intro l w; apply Bool.eq_iff_iff.2; simp [hfst]
  unfold nextK_decor nextK
  simp only [List.length_map, List.any_map, Function.comp_def, hfst, herase, hcont, hneg, hbin, List.map_cons]

theorem nextK_decor_eq {dm : Nat} (hd : dm &&& mask256 = dm)
    (pairs : List (Nat × Nat))
    (hr1 : ∀ r ∈ pairs.map Prod.fst, dm.testBit r = true)
    (hr2 : ∀ r ∈ pairs.map Prod.snd, dm.testBit r = true)
    (s : Nat) (nn : Bool) (ws : List Nat) (g : Bool → List (Nat × Nat × Nat) → Bool) :
    let dec := fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w)
    nextK_decor dm (maskP pairs.length) s nn (ws.map dec) g =
      nextK dm s nn ws (fun b zs => g b (zs.map dec)) := by
  intro dec
  apply nextK_decor_gen
  · intro w; rfl
  · intro a
    simp only [dec, projBit_negD hd hr1, projBit_negD hd hr2, List.length_map]
  · intro c a b
    cases c <;> simp only [dec, ↓reduceIte, Bool.false_eq_true, projBit_andD hr1, projBit_andD hr2,
      projBit_orD hr1, projBit_orD hr2]

def nextK_cov (dm mp s : Nat) (nn : Bool) (dws : List (Nat × Nat × Nat))
    (f : Bool → List (Nat × Nat × Nat) → Bool) : Bool :=
  let len := dws.length
  let maxBin := if nn then s else s + 1
  let covB := cov3 mp (!nn) dws
  let covT := cov3 mp true dws
  dws.any fun da =>
    let a := da.1
    (nn &&
      (let pneg := (da.2.1 ^^^ mp, da.2.2 ^^^ mp)
       let u0f := len ≤ s + 1 && ((takeOne covT (colB mp true da.2) ||| colB mp true pneg) == mp)
       let u1f := len + 1 ≤ s + 1 && ((covT.1 ||| colB mp true pneg) == mp)
       let u0t := len ≤ s && ((takeOne covB (colB mp false da.2) ||| colB mp false pneg) == mp)
       let u1t := len + 1 ≤ s && ((covB.1 ||| colB mp false pneg) == mp)
       (u0f || u1f || u0t || u1t) &&
       (let w := negD dm a
        w != 0 && w != dm && !(dws.any (fun x => x.1 == w)) &&
          let dw := (w, pneg)
          let ra := dws.erase da
          ((u0f && f false (dw :: ra)) || (u1f && f false (dw :: da :: ra)) ||
           (u0t && f true (dw :: ra)) || (u1t && f true (dw :: da :: ra)))))) ||
    (dws.erase da).any fun db =>
      let b := db.1
      a ≤ b &&
        [false, true].any fun conj =>
          let pz := if conj then (da.2.1 &&& db.2.1, da.2.2 &&& db.2.2)
                    else (da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)
          let ok0 := len - 1 ≤ maxBin && ((takeTwo covB (colB mp (!nn) da.2) (colB mp (!nn) db.2) ||| colB mp (!nn) pz) == mp)
          let ok1a := len ≤ maxBin && ((takeOne covB (colB mp (!nn) db.2) ||| colB mp (!nn) pz) == mp)
          let ok1b := len ≤ maxBin && ((takeOne covB (colB mp (!nn) da.2) ||| colB mp (!nn) pz) == mp)
          let ok2 := len + 1 ≤ maxBin && ((covB.1 ||| colB mp (!nn) pz) == mp)
          (ok0 || ok1a || ok1b || ok2) &&
          (let w := if conj then andD dm a b else orD dm a b
           w != 0 && w != dm && !(dws.any (fun x => x.1 == w)) &&
             let dw := (w, pz)
             let r := (dws.erase da).erase db
             ((ok0 && f nn (dw :: r)) || (ok1a && f nn (dw :: da :: r)) ||
              (ok1b && f nn (dw :: db :: r)) || (ok2 && f nn (dw :: da :: db :: r))))

theorem nextK_cov_eq (dm mp s : Nat) (nn : Bool) (dws : List (Nat × Nat × Nat))
    (g : Bool → List (Nat × Nat × Nat) → Bool) :
    nextK_cov dm mp s nn dws g =
      nextK_decor dm mp s nn dws (fun b dzs => coversDK mp b dzs && g b dzs) := by
  unfold nextK_cov nextK_decor
  dsimp only
  apply Bool.eq_iff_iff.2; simp only [List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true]
  constructor
  · rintro ⟨da, hda, hrest⟩
    refine ⟨da, hda, ?_⟩
    rcases hrest with ⟨hnn, _, ⟨⟨hw0, hwdm⟩, hnw⟩, hfx⟩ | ⟨db, hdb, hab, conj, hcj, _, ⟨⟨hw0, hwdm⟩, hnw⟩, hfx⟩
    · left
      subst hnn
      refine ⟨rfl, ⟨⟨hw0, hwdm⟩, hnw⟩, ?_⟩
      set dw := (negD dm da.1, da.2.1 ^^^ mp, da.2.2 ^^^ mp)
      set ra := dws.erase da
      have hp : dws.Perm (da :: ra) := List.perm_cons_erase hda
      have hct : cov3 mp true dws = cov3 mp true (da :: ra) := cov3_perm mp true hp
      have hcf : cov3 mp false dws = cov3 mp false (da :: ra) := cov3_perm mp false hp
      have hc0f : ((takeOne (cov3 mp true dws) (colB mp true da.2) ||| colB mp true (da.2.1 ^^^ mp, da.2.2 ^^^ mp)) == mp) = coversDK mp false (dw :: ra) := by
        rw [hct, takeOne_eq]; exact cov3_coversDK mp false dw ra
      have hc1f : (((cov3 mp true dws).1 ||| colB mp true (da.2.1 ^^^ mp, da.2.2 ^^^ mp)) == mp) = coversDK mp false (dw :: da :: ra) := by
        rw [hct]; exact cov3_coversDK mp false dw (da :: ra)
      have hc0t : ((takeOne (cov3 mp false dws) (colB mp false da.2) ||| colB mp false (da.2.1 ^^^ mp, da.2.2 ^^^ mp)) == mp) = coversDK mp true (dw :: ra) := by
        rw [hcf, takeOne_eq]; exact cov3_coversDK mp true dw ra
      have hc1t : (((cov3 mp false dws).1 ||| colB mp false (da.2.1 ^^^ mp, da.2.2 ^^^ mp)) == mp) = coversDK mp true (dw :: da :: ra) := by
        rw [hcf]; exact cov3_coversDK mp true dw (da :: ra)
      rcases hfx with ((⟨⟨hl, hu⟩, hf⟩ | ⟨⟨hl, hu⟩, hf⟩) | ⟨⟨hl, hu⟩, hf⟩) | ⟨⟨hl, hu⟩, hf⟩
      · left; left; left; exact ⟨hl, hc0f ▸ hu, hf⟩
      · left; left; right; exact ⟨hl, hc1f ▸ hu, hf⟩
      · left; right; exact ⟨hl, hc0t ▸ hu, hf⟩
      · right; exact ⟨hl, hc1t ▸ hu, hf⟩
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
      have hc2 : cov3 mp (!nn) dws = cov3 mp (!nn) (da :: db :: r) := cov3_perm mp (!nn) hp
      have hca : cov3 mp (!nn) dws = cov3 mp (!nn) (db :: da :: r) := cov3_perm mp (!nn) (hp.trans (List.Perm.swap _ _ _))
      have hc0 : ((takeTwo (cov3 mp (!nn) dws) (colB mp (!nn) da.2) (colB mp (!nn) db.2) ||| colB mp (!nn) pz) == mp) = coversDK mp nn (dw :: r) := by
        rw [hc2, takeTwo_eq]; exact cov3_coversDK mp nn dw r
      have hc1a : ((takeOne (cov3 mp (!nn) dws) (colB mp (!nn) db.2) ||| colB mp (!nn) pz) == mp) = coversDK mp nn (dw :: da :: r) := by
        rw [hca, takeOne_eq]; exact cov3_coversDK mp nn dw (da :: r)
      have hc1b : ((takeOne (cov3 mp (!nn) dws) (colB mp (!nn) da.2) ||| colB mp (!nn) pz) == mp) = coversDK mp nn (dw :: db :: r) := by
        rw [hc2, takeOne_eq]; exact cov3_coversDK mp nn dw (db :: r)
      have hc2' : (((cov3 mp (!nn) dws).1 ||| colB mp (!nn) pz) == mp) = coversDK mp nn (dw :: da :: db :: r) := by
        rw [hc2]; exact cov3_coversDK mp nn dw (da :: db :: r)
      rcases hfx with ((⟨⟨hl, hu⟩, hf⟩ | ⟨⟨hl, hu⟩, hf⟩) | ⟨⟨hl, hu⟩, hf⟩) | ⟨⟨hl, hu⟩, hf⟩
      · left; left; exact ⟨hl, hc0 ▸ hu, hf⟩
      · left; right; exact ⟨hl, Or.inl ⟨hc1a ▸ hu, hf⟩⟩
      · left; right; exact ⟨hl, Or.inr ⟨hc1b ▸ hu, hf⟩⟩
      · right; exact ⟨hl, hc2' ▸ hu, hf⟩
  · rintro ⟨da, hda, hrest⟩
    refine ⟨da, hda, ?_⟩
    rcases hrest with ⟨hnn, ⟨⟨hw0, hwdm⟩, hnw⟩, hfx⟩ | ⟨db, hdb, hab, conj, hcj, ⟨⟨hw0, hwdm⟩, hnw⟩, hfx⟩
    · left
      subst hnn
      set dw := (negD dm da.1, da.2.1 ^^^ mp, da.2.2 ^^^ mp)
      set ra := dws.erase da
      have hp : dws.Perm (da :: ra) := List.perm_cons_erase hda
      have hct : cov3 mp true dws = cov3 mp true (da :: ra) := cov3_perm mp true hp
      have hcf : cov3 mp false dws = cov3 mp false (da :: ra) := cov3_perm mp false hp
      have hc0f : ((takeOne (cov3 mp true dws) (colB mp true da.2) ||| colB mp true (da.2.1 ^^^ mp, da.2.2 ^^^ mp)) == mp) = coversDK mp false (dw :: ra) := by
        rw [hct, takeOne_eq]; exact cov3_coversDK mp false dw ra
      have hc1f : (((cov3 mp true dws).1 ||| colB mp true (da.2.1 ^^^ mp, da.2.2 ^^^ mp)) == mp) = coversDK mp false (dw :: da :: ra) := by
        rw [hct]; exact cov3_coversDK mp false dw (da :: ra)
      have hc0t : ((takeOne (cov3 mp false dws) (colB mp false da.2) ||| colB mp false (da.2.1 ^^^ mp, da.2.2 ^^^ mp)) == mp) = coversDK mp true (dw :: ra) := by
        rw [hcf, takeOne_eq]; exact cov3_coversDK mp true dw ra
      have hc1t : (((cov3 mp false dws).1 ||| colB mp false (da.2.1 ^^^ mp, da.2.2 ^^^ mp)) == mp) = coversDK mp true (dw :: da :: ra) := by
        rw [hcf]; exact cov3_coversDK mp true dw (da :: ra)
      rcases hfx with ((⟨hl, hc, hf⟩ | ⟨hl, hc, hf⟩) | ⟨hl, hc, hf⟩) | ⟨hl, hc, hf⟩
      · have hu : ((takeOne _ _ ||| _) == mp) = true := hc0f.symm ▸ hc
        exact ⟨rfl, Or.inl (Or.inl (Or.inl ⟨hl, hu⟩)), ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inl (Or.inl (Or.inl ⟨⟨hl, hu⟩, hf⟩))⟩
      · have hu : ((_ ||| _) == mp) = true := hc1f.symm ▸ hc
        exact ⟨rfl, Or.inl (Or.inl (Or.inr ⟨hl, hu⟩)), ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inl (Or.inl (Or.inr ⟨⟨hl, hu⟩, hf⟩))⟩
      · have hu : ((takeOne _ _ ||| _) == mp) = true := hc0t.symm ▸ hc
        exact ⟨rfl, Or.inl (Or.inr ⟨hl, hu⟩), ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inl (Or.inr ⟨⟨hl, hu⟩, hf⟩)⟩
      · have hu : ((_ ||| _) == mp) = true := hc1t.symm ▸ hc
        exact ⟨rfl, Or.inr ⟨hl, hu⟩, ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inr ⟨⟨hl, hu⟩, hf⟩⟩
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
      have hc2 : cov3 mp (!nn) dws = cov3 mp (!nn) (da :: db :: r) := cov3_perm mp (!nn) hp
      have hca : cov3 mp (!nn) dws = cov3 mp (!nn) (db :: da :: r) := cov3_perm mp (!nn) (hp.trans (List.Perm.swap _ _ _))
      have hc0 : ((takeTwo (cov3 mp (!nn) dws) (colB mp (!nn) da.2) (colB mp (!nn) db.2) ||| colB mp (!nn) pz) == mp) = coversDK mp nn (dw :: r) := by
        rw [hc2, takeTwo_eq]; exact cov3_coversDK mp nn dw r
      have hc1a : ((takeOne (cov3 mp (!nn) dws) (colB mp (!nn) db.2) ||| colB mp (!nn) pz) == mp) = coversDK mp nn (dw :: da :: r) := by
        rw [hca, takeOne_eq]; exact cov3_coversDK mp nn dw (da :: r)
      have hc1b : ((takeOne (cov3 mp (!nn) dws) (colB mp (!nn) da.2) ||| colB mp (!nn) pz) == mp) = coversDK mp nn (dw :: db :: r) := by
        rw [hc2, takeOne_eq]; exact cov3_coversDK mp nn dw (db :: r)
      have hc2' : (((cov3 mp (!nn) dws).1 ||| colB mp (!nn) pz) == mp) = coversDK mp nn (dw :: da :: db :: r) := by
        rw [hc2]; exact cov3_coversDK mp nn dw (da :: db :: r)
      rcases hfx with (⟨hl, hc, hf⟩ | ⟨hl, ⟨hc, hf⟩ | ⟨hc, hf⟩⟩) | ⟨hl, hc, hf⟩
      · have hu : ((takeTwo _ _ _ ||| _) == mp) = true := hc0.symm ▸ hc
        exact ⟨Or.inl (Or.inl (Or.inl ⟨hl, hu⟩)), ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inl (Or.inl (Or.inl ⟨⟨hl, hu⟩, hf⟩))⟩
      · have hu : ((takeOne _ _ ||| _) == mp) = true := hc1a.symm ▸ hc
        exact ⟨Or.inl (Or.inl (Or.inr ⟨hl, hu⟩)), ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inl (Or.inl (Or.inr ⟨⟨hl, hu⟩, hf⟩))⟩
      · have hu : ((takeOne _ _ ||| _) == mp) = true := hc1b.symm ▸ hc
        exact ⟨Or.inl (Or.inr ⟨hl, hu⟩), ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inl (Or.inr ⟨⟨hl, hu⟩, hf⟩)⟩
      · have hu : ((_ ||| _) == mp) = true := hc2'.symm ▸ hc
        exact ⟨Or.inr ⟨hl, hu⟩, ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inr ⟨⟨hl, hu⟩, hf⟩⟩

def kIdx (s : Nat) (nn : Bool) : Nat := 2 * s + (if nn then 1 else 0)

def barK (dm Y : Nat) (pairs : List (Nat × Nat)) (r1s r2s : List Nat) (mp : Nat)
    (SD : Nat → Nat → List (Nat × Nat × Nat)) (S : Nat → Nat → List Nat)
    (N : Nat → Nat) (htAt idxH : Nat → Nat → Nat)
    (ori : List Nat → List Nat) (seed : Nat) (pool : List Nat) (cutHitH : Nat → Nat → List Nat → Bool) : Nat → Bool → Nat → Bool
  | 0, false, i => !(S 0 i == [Y])
  | 0, true, _ => true
  | s + 1, nn, i =>
    let dws := SD (kIdx (s + 1) nn) i
    !(nextK_cov dm mp s nn dws fun next_nn dzs =>
        let zs := dzs.map Prod.fst
        (next_nn || !(scr dm Y s pool zs)) &&
        (let cz := ori zs
         let h := hk seed cz
         !(cutHitH s h cz) && !(foundH S N htAt idxH (kIdx s next_nn) h cz)))

theorem barK_all {dm T : Nat} {pairs r1s r2s mp SD S N htAt idxH ori seed pool cutHitH cap}
    (hd : dm &&& mask256 = dm)
    (hr1_eq : r1s = pairs.map Prod.fst) (hr2_eq : r2s = pairs.map Prod.snd) (hmp_eq : mp = maskP pairs.length)
    (hSD : ∀ k j, SD k j = (S k j).map (fun w => (w, projBit r1s w, projBit r2s w)))
    (hpairs : pairs.all (fun p => dm.testBit p.1 && dm.testBit p.2 && !(T &&& dm).testBit p.1 && (T &&& dm).testBit p.2) = true)
    (hr : ∀ {u nn ys}, RunK dm (T &&& dm) u nn ys → RunK dm (T &&& dm) u nn (ori ys))
    (hcut : ∀ {u ys}, cutHitH u (hk seed ys) ys = true → ¬ RunD dm (T &&& dm) u ys)
    (hc : ∀ s ≤ cap, ∀ nn : Bool, ∀ i < N (kIdx s nn), barK dm (T &&& dm) pairs r1s r2s mp SD S N htAt idxH ori seed pool cutHitH s nn i = true) :
    ∀ s ≤ cap, ∀ nn : Bool, ∀ i < N (kIdx s nn), ¬ RunK dm (T &&& dm) s nn (S (kIdx s nn) i) := by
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
    intro hs nn i hi hh
    have hb := hc s hs nn i hi
    cases s with
    | zero =>
      obtain ⟨hnn, hws⟩ := runK_zero hh rfl
      subst hnn
      change S 0 i = [T &&& dm] at hws
      simp [barK, hws] at hb
    | succ s =>
      by_contra! hn
      let F (b : Bool) (zs : List Nat) :=
        coversK pairs b zs && (b || !(scr dm (T &&& dm) s pool zs)) &&
        (let cz := ori zs
         let h := hk seed cz
         !(cutHitH s h cz) && !(foundH S N htAt idxH (kIdx s b) h cz))
      have hF (b : Bool) (zs : List Nat) (hz : RunK dm (T &&& dm) s b zs) : F b zs = true := by
        have hcz := hr hz
        have hcutf : cutHitH s (hk seed (ori zs)) (ori zs) = false := by
          cases h : cutHitH s (hk seed (ori zs)) (ori zs) with
          | false => rfl
          | true => exact absurd (runK_to_runD hcz) (hcut h)
        have hscr : (b || !(scr dm (T &&& dm) s pool zs)) = true := by
          cases b
          · simp [scr_no pool (runK_to_runD hz)]
          · simp
        simp only [F, coversK_ok hd pairs hpairs hz, hscr, hcutf, Bool.not_false, Bool.true_and, foundH]
        simp only [Bool.not_eq_true', Bool.and_eq_false_imp, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
        rintro ⟨hj, _⟩
        by_contra! hp
        have p := List.isPerm_iff.1 (Bool.eq_true_of_not_eq_false hp)
        exact ih s (by omega) (by omega) b _ hj (RunK.perm p hcz)
      have hN := nextK_complete hh s rfl _ (List.Perm.refl _) F hF
      dsimp only [barK] at hb
      rw [hSD, nextK_cov_eq, nextK_decor_eq hd pairs hr1 hr2] at hb
      have hFeq : (fun b zs => coversDK (maskP pairs.length) b (zs.map (fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w))) &&
          (let zs' := (zs.map (fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w))).map Prod.fst
           (b || !(scr dm (T &&& dm) s pool zs')) &&
           (let cz := ori zs'
            let h := hk seed cz
            !(cutHitH s h cz) && !(foundH S N htAt idxH (kIdx s b) h cz)))) = F := by
        funext b zs
        have hfst : (zs.map (fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w))).map Prod.fst = zs := by
          simp [List.map_map, Function.comp_def]
        rw [coversDK_eq, hfst]
        simp only [F, Bool.and_assoc]
      rw [hFeq, hN] at hb
      contradiction

def dom_n1 : Nat := 0x404040404040404
def goal_n1 : Nat := 0xeeeeeee8eeeaeac0eeeeeee8eeeaeac0eeeeeee8eeeaeac0eeeeeee8eeeaeac0
def roots_n1 : List Nat := [xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_n2 : Nat := 0xc000c000c000c
def goal_n2 : Nat := 0xeeeeeee8eeeaeac0eeeeeee8eeeaeac0eeeeeee8eeeaeac0eeeeeee8eeeaeac0
def roots_n2 : List Nat := [xs256.getD 0 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_n3 : Nat := 0xc0c00000c0c
def goal_n3 : Nat := 0xeeeeeee8eeeaeac0eeeeeee8eeeaeac0eeeeeee8eeeaeac0eeeeeee8eeeaeac0
def roots_n3 : List Nat := [xs256.getD 0 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_n4 : Nat := 0xc0c0c0c
def goal_n4 : Nat := 0xeeeeeee8eeeaeac0eeeeeee8eeeaeac0eeeeeee8eeeaeac0eeeeeee8eeeaeac0
def roots_n4 : List Nat := [xs256.getD 0 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_n5 : Nat := 0xc0c0c0c0c0c0c0c
def goal_n5 : Nat := 0xeeeeeee8eeeaeac0eeeeeee8eeeaeac0eeeeeee8eeeaeac0eeeeeee8eeeaeac0
def roots_n5 : List Nat := [xs256.getD 0 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_n6 : Nat := 0xcccccccccccccccc
def goal_n6 : Nat := 0xeeeeeee8eeeaeac0eeeeeee8eeeaeac0eeeeeee8eeeaeac0eeeeeee8eeeaeac0
def roots_n6 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_n7 : Nat := 0xf0f0f0f0f0f0f0f
def goal_n7 : Nat := 0xeeeeeee8eeeaeac0eeeeeee8eeeaeac0eeeeeee8eeeaeac0eeeeeee8eeeaeac0
def roots_n7 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_n8 : Nat := 0xaa000000aa
def goal_n8 : Nat := 0xeeeeeee8eeeaeac0eeeeeee8eeeaeac0eeeeeee8eeeaeac0eeeeeee8eeeaeac0
def roots_n8 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 5 0]

def dom_n9 : Nat := 0xaa00aa00aa00aa
def goal_n9 : Nat := 0xeeeeeee8eeeaeac0eeeeeee8eeeaeac0eeeeeee8eeeaeac0eeeeeee8eeeaeac0
def roots_n9 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_n10 : Nat := 0xcc00cc00cc00cc
def goal_n10 : Nat := 0xeeeeeee8eeeaeac0eeeeeee8eeeaeac0eeeeeee8eeeaeac0eeeeeee8eeeaeac0
def roots_n10 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_n11 : Nat := 0xf000f000f000f
def goal_n11 : Nat := 0xeeeeeee8eeeaeac0eeeeeee8eeeaeac0eeeeeee8eeeaeac0eeeeeee8eeeaeac0
def roots_n11 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_n12 : Nat := 0xff000000ff
def goal_n12 : Nat := 0xeeeeeee8eeeaeac0eeeeeee8eeeaeac0eeeeeee8eeeaeac0eeeeeee8eeeaeac0
def roots_n12 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 5 0]

def dom_n13 : Nat := 0xf000f00000000
def goal_n13 : Nat := 0xeeeeeee8eeeaeac0eeeeeee8eeeaeac0eeeeeee8eeeaeac0eeeeeee8eeeaeac0
def roots_n13 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 4 0]

def dom_n14 : Nat := 0xff00ff00000000
def goal_n14 : Nat := 0xeeeeeee8eeeaeac0eeeeeee8eeeaeac0eeeeeee8eeeaeac0eeeeeee8eeeaeac0
def roots_n14 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0]

def dom_n15 : Nat := 0xff00ff00ff00ff
def goal_n15 : Nat := 0xeeeeeee8eeeaeac0eeeeeee8eeeaeac0eeeeeee8eeeaeac0eeeeeee8eeeaeac0
def roots_n15 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_n16 : Nat := 0xaaaa0000aaaa
def goal_n16 : Nat := 0xeeeeeee8eeeaeac0eeeeeee8eeeaeac0eeeeeee8eeeaeac0eeeeeee8eeeaeac0
def roots_n16 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_n17 : Nat := 0xcccc0000cccc
def goal_n17 : Nat := 0xeeeeeee8eeeaeac0eeeeeee8eeeaeac0eeeeeee8eeeaeac0eeeeeee8eeeaeac0
def roots_n17 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_n18 : Nat := 0xf0f00000f0f
def goal_n18 : Nat := 0xeeeeeee8eeeaeac0eeeeeee8eeeaeac0eeeeeee8eeeaeac0eeeeeee8eeeaeac0
def roots_n18 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_n19 : Nat := 0xf0f00000000
def goal_n19 : Nat := 0xeeeeeee8eeeaeac0eeeeeee8eeeaeac0eeeeeee8eeeaeac0eeeeeee8eeeaeac0
def roots_n19 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0]

def dom_n20 : Nat := 0xffff00000000
def goal_n20 : Nat := 0xeeeeeee8eeeaeac0eeeeeee8eeeaeac0eeeeeee8eeeaeac0eeeeeee8eeeaeac0
def roots_n20 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0]

def dom_n21 : Nat := 0xffff0000ffff
def goal_n21 : Nat := 0xeeeeeee8eeeaeac0eeeeeee8eeeaeac0eeeeeee8eeeaeac0eeeeeee8eeeaeac0
def roots_n21 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_n22 : Nat := 0xffffffffffffffff
def goal_n22 : Nat := 0xeeeeeee8eeeaeac0eeeeeee8eeeaeac0eeeeeee8eeeaeac0eeeeeee8eeeaeac0
def roots_n22 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_n1
def pairsG : List (Nat × Nat) := [(10, 26), (10, 42), (18, 26), (18, 50), (34, 42), (34, 50)]
def r1sG : List Nat := [10, 10, 18, 18, 34, 34]
def r2sG : List Nat := [26, 42, 26, 50, 42, 50]
def mpG : Nat := 0x3f
def pool6G : List Nat := [19834732685850]
def xsM : List Nat := roots_n1.map (· &&& dom_n1)
def goalM : Nat := goal_n1 &&& dom_n1
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x300da863
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x40404040000000000000000000000000000000000000000000000000000000004040000040400000000000000000000000000000000000000000000000000000400040004000400
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x243
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 10
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 256 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x30000000000000000000000000000000000000000000000000000000000000000c0000000000000000000000000000000000000000000000000000000000000003
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3a000000000000000000000000000000000000000000000000000000000000002d0000000000000000000000000000000000000000000000000000000000000017
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 256 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 256 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 3 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 3 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 3 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 3 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 2 0) :: stateWiresD n (ids >>> 2)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 2 0) :: stateWiresS n (ids >>> 2)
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
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 52 (i % 32))
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_n1 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_n1 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16)], [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)], [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24)], [(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24), (0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)], [(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_n1 == dom_n1) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_n1 goalM u ys) : RunD dom_n1 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_n1 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 3) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_n1 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_n1 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
theorem noCircuit : Lower dom_n1 roots_n1 goal_n1 4 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_n1 goal_n1 := by
    have h0 : isConstB dom_n1 goal_n1 = false := by decide +kernel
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
end S_n1
theorem low_n1 : Lower dom_n1 roots_n1 goal_n1 4 := S_n1.noCircuit

namespace S_n2
def pairsG : List (Nat × Nat) := [(3, 19), (3, 35), (18, 19), (18, 50), (34, 35), (34, 50)]
def r1sG : List Nat := [3, 3, 18, 18, 34, 34]
def r2sG : List Nat := [19, 35, 19, 50, 35, 50]
def mpG : Nat := 0x3f
def pool6G : List Nat := [19804667912979]
def xsM : List Nat := roots_n2.map (· &&& dom_n2)
def goalM : Nat := goal_n2 &&& dom_n2
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x7d101934
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xc000c00000000000000000000000000000000000000000000000000000000000c0000000c00000000000000000000000000000000000000000000000000000008000800080008
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x243
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 10
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 256 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x30000000000000000000000000000000000000000000000000000000000000000c0000000000000000000000000000000000000000000000000000000000000003
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3a000000000000000000000000000000000000000000000000000000000000002d0000000000000000000000000000000000000000000000000000000000000017
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 256 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 256 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 3 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 3 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 3 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 3 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 2 0) :: stateWiresD n (ids >>> 2)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 2 0) :: stateWiresS n (ids >>> 2)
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
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 52 (i % 32))
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_n2 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_n2 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16)], [(0xaaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa, 15)], [(0xaaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa, 15), (0xaaaaaaaa00000000aaaaaaaa00000000aaaaaaaa00000000aaaaaaaa, 31)], [(0xaaaaaaaa00000000aaaaaaaa00000000aaaaaaaa00000000aaaaaaaa, 31), (0xaaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa, 15)], [(0xaaaaaaaa00000000aaaaaaaa00000000aaaaaaaa00000000aaaaaaaa, 31)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_n2 == dom_n2) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_n2 goalM u ys) : RunD dom_n2 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_n2 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 3) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_n2 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_n2 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
theorem noCircuit : Lower dom_n2 roots_n2 goal_n2 4 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_n2 goal_n2 := by
    have h0 : isConstB dom_n2 goal_n2 = false := by decide +kernel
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
end S_n2
theorem low_n2 : Lower dom_n2 roots_n2 goal_n2 4 := S_n2.noCircuit

namespace S_n3
def pairsG : List (Nat × Nat) := [(3, 11), (3, 35), (10, 11), (10, 42), (34, 35), (34, 42)]
def r1sG : List Nat := [3, 3, 10, 10, 34, 34]
def r2sG : List Nat := [11, 35, 11, 42, 35, 42]
def mpG : Nat := 0x3f
def pool6G : List Nat := [11008574366475]
def xsM : List Nat := roots_n3.map (· &&& dom_n3)
def goalM : Nat := goal_n3 &&& dom_n3
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xd98a82c7
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xc0c0000000000000000000000000000000000000000000000000000000000000c0000000c000000000000000000000000000000000000000000000000000000080800000808
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x243
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 10
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 256 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x30000000000000000000000000000000000000000000000000000000000000000c0000000000000000000000000000000000000000000000000000000000000003
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3a000000000000000000000000000000000000000000000000000000000000002d0000000000000000000000000000000000000000000000000000000000000017
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 256 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 256 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 3 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 3 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 3 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 3 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 2 0) :: stateWiresD n (ids >>> 2)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 2 0) :: stateWiresS n (ids >>> 2)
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
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 52 (i % 32))
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_n3 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_n3 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24)], [(0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7)], [(0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7), (0xaaaaaaaa00000000aaaaaaaa00000000aaaaaaaa00000000aaaaaaaa, 31)], [(0xaaaaaaaa00000000aaaaaaaa00000000aaaaaaaa00000000aaaaaaaa, 31), (0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7)], [(0xaaaaaaaa00000000aaaaaaaa00000000aaaaaaaa00000000aaaaaaaa, 31)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_n3 == dom_n3) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_n3 goalM u ys) : RunD dom_n3 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_n3 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 3) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_n3 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_n3 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
theorem noCircuit : Lower dom_n3 roots_n3 goal_n3 4 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_n3 goal_n3 := by
    have h0 : isConstB dom_n3 goal_n3 = false := by decide +kernel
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
end S_n3
theorem low_n3 : Lower dom_n3 roots_n3 goal_n3 4 := S_n3.noCircuit

namespace S_n4
def pairsG : List (Nat × Nat) := [(3, 11), (3, 19), (10, 11), (10, 26), (18, 19), (18, 26)]
def r1sG : List Nat := [3, 3, 10, 10, 18, 18]
def r2sG : List Nat := [11, 19, 11, 26, 19, 26]
def mpG : Nat := 0x3f
def pool6G : List Nat := [11008304878347]
def xsM : List Nat := roots_n4.map (· &&& dom_n4)
def goalM : Nat := goal_n4 &&& dom_n4
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xb1388c7d
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xc0c0000000000000000000000000000000000000000000000000000000000000c000c000000000000000000000000000000000000000000000000000000000008080808
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x243
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 10
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 256 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x30000000000000000000000000000000000000000000000000000000000000000c0000000000000000000000000000000000000000000000000000000000000003
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3a000000000000000000000000000000000000000000000000000000000000002d0000000000000000000000000000000000000000000000000000000000000017
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 256 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 256 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 3 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 3 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 3 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 3 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 2 0) :: stateWiresD n (ids >>> 2)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 2 0) :: stateWiresS n (ids >>> 2)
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
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 52 (i % 32))
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_n4 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_n4 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)], [(0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7)], [(0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7), (0xaaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa, 15)], [(0xaaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa, 15), (0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7)], [(0xaaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa, 15)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_n4 == dom_n4) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_n4 goalM u ys) : RunD dom_n4 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_n4 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 3) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_n4 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_n4 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
theorem noCircuit : Lower dom_n4 roots_n4 goal_n4 4 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_n4 goal_n4 := by
    have h0 : isConstB dom_n4 goal_n4 = false := by decide +kernel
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
end S_n4
theorem low_n4 : Lower dom_n4 roots_n4 goal_n4 4 := S_n4.noCircuit

namespace S_n5
def pairsG : List (Nat × Nat) := [(3, 11), (3, 19), (3, 35), (10, 11), (10, 26), (10, 42), (18, 19), (18, 26), (18, 50), (34, 35), (34, 42), (34, 50)]
def r1sG : List Nat := [3, 3, 3, 10, 10, 10, 18, 18, 18, 34, 34, 34]
def r2sG : List Nat := [11, 19, 35, 11, 26, 42, 19, 26, 50, 35, 42, 50]
def mpG : Nat := 0xfff
def pool6G : List Nat := [11008304878347, 37460757386034, 37426397645610, 19834210552602, 37396450773795, 19804263680787, 19834732685850]
def xsM : List Nat := roots_n5.map (· &&& dom_n5)
def goalM : Nat := goal_n5 &&& dom_n5
def NN : Nat → Nat
  | 3 => 1
  | 4 => 2
  | 5 => 3
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x23d0e7a8
  | 4, 0 => 0x425392cb0d267d4e
  | 5, 0 => 0x684caa85343d20242d45460f
  | 6, 0 => 0x684caa85
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xc000c000c000c00000000000000000000000000000000000000000000000008080808080808080000000000000000000000000000000000000000000000000c0c0c0c0c0c00000000000000000000000000000000000000000000000000000c000c000c000c000000000000000000000000000000000000000000000000000c0c00000c0c00000000000000000000000000000000000000000000000000000c0c0c0c0c000c000000000000000000000000000000000000000000000000000c0c0c0c080808080000000000000000000000000000000000000000000000000c080c080c080c08
  | 0, 1 => 0xc0c0c0c0000000000000000000000000000000000000000000000000000000000000c0c00000c0c
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x32104
  | 4, 0, 0 => 0x96874635425
  | 5, 0, 0 => 0x93464094684369425
  | 6, 0, 0 => 0x93464
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 20
  | 4 => 24
  | 5 => 24
  | 6 => 20
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 256 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfc700000000000000000000000000000000000000000000000000000000000000070000000000000000000000000000000000000000000000000000000000000fc0000000000000000000000000000000000000000000000000000000000000003800000000000000000000000000000000000000000000000000000000000001c00000000000000000000000000000000000000000000000000000000000000e380000000000000000000000000000000000000000000000000000000000000e07000000000000000000000000000000000000000000000000000000000000003f
  | 0, 1 => 0xe000000000000000000000000000000000000000000000000000000000000000e3f
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xb46000000000000000000000000000000000000000000000000000000000000024f0000000000000000000000000000000000000000000000000000000000000ff600000000000000000000000000000000000000000000000000000000000004b900000000000000000000000000000000000000000000000000000000000009d20000000000000000000000000000000000000000000000000000000000000fbd0000000000000000000000000000000000000000000000000000000000000f6f00000000000000000000000000000000000000000000000000000000000006ff
  | 0, 1 => 0xf24000000000000000000000000000000000000000000000000000000000000062d
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 256 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 256 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 10 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 10 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 10 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 10 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 4 0) :: stateWiresD n (ids >>> 4)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 4 0) :: stateWiresS n (ids >>> 4)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 3 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 3
  | 5 => 2
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0x684caa85343d20240050b92a
  | 5, 0 => 0x4cd165bc27df5971
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x20000000000000
  | 5, 0 => 0x10000000000003
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 3 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_n1 roots_n1 4 s ws hint
  | 1 => checkCutEntry dom_n2 roots_n2 4 s ws hint
  | 2 => checkCutEntry dom_n3 roots_n3 4 s ws hint
  | 3 => checkCutEntry dom_n4 roots_n4 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 52 (i % 32))
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_n5 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_n1 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_n2 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_n3 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_n4 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_n5 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16)], [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)], [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24)], [(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24), (0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)], [(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24)], [(0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7)], [(0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7), (0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16)], [(0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7), (0xaaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa, 15)], [(0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7), (0xaaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa, 15), (0xaaaaaaaa00000000aaaaaaaa00000000aaaaaaaa00000000aaaaaaaa, 31)], [(0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7), (0xaaaaaaaa00000000aaaaaaaa00000000aaaaaaaa00000000aaaaaaaa, 31), (0xaaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa, 15)], [(0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7), (0xaaaaaaaa00000000aaaaaaaa00000000aaaaaaaa00000000aaaaaaaa, 31)], [(0xaaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa, 15), (0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7)], [(0xaaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa, 15), (0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7), (0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24)], [(0xaaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa, 15)], [(0xaaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa, 15), (0xaaaaaaaa00000000aaaaaaaa00000000aaaaaaaa00000000aaaaaaaa, 31)], [(0xaaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa, 15), (0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24)], [(0xaaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa, 15), (0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24), (0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7)], [(0xaaaaaaaa00000000aaaaaaaa00000000aaaaaaaa00000000aaaaaaaa, 31), (0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7), (0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)], [(0xaaaaaaaa00000000aaaaaaaa00000000aaaaaaaa00000000aaaaaaaa, 31), (0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7)], [(0xaaaaaaaa00000000aaaaaaaa00000000aaaaaaaa00000000aaaaaaaa, 31), (0xaaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa, 15)], [(0xaaaaaaaa00000000aaaaaaaa00000000aaaaaaaa00000000aaaaaaaa, 31)], [(0xaaaaaaaa00000000aaaaaaaa00000000aaaaaaaa00000000aaaaaaaa, 31), (0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7)], [(0xaaaaaaaa00000000aaaaaaaa00000000aaaaaaaa00000000aaaaaaaa, 31), (0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_n5 == dom_n5) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_n5 goalM u ys) : RunD dom_n5 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_n5 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 2 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 3 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 3 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 1 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 6) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
  · exact fun i hi => z6 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_n5 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 3 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_n5 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
theorem noCircuit : Lower dom_n5 roots_n5 goal_n5 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_n5 goal_n5 := by
    have h0 : isConstB dom_n5 goal_n5 = false := by decide +kernel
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
end S_n5
theorem low_n5 : Lower dom_n5 roots_n5 goal_n5 7 := S_n5.noCircuit

theorem low_n6 : Lower dom_n6 roots_n6 goal_n6 8 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xc0c0c0c0c0c0c0c0, 2, 6)] (by decide +kernel) (by decide +kernel) low_n5

theorem low_n7 : Lower dom_n7 roots_n7 goal_n7 8 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xc0c0c0c0c0c0c0c, 24, 26)] (by decide +kernel) (by decide +kernel) low_n5

namespace S_n8
def pairsG : List (Nat × Nat) := [(3, 7), (3, 35), (5, 7), (5, 37), (33, 35), (33, 37)]
def r1sG : List Nat := [3, 3, 5, 5, 33, 33]
def r2sG : List Nat := [7, 35, 7, 37, 35, 37]
def mpG : Nat := 0x3f
def pool6G : List Nat := [5510999122695]
def xsM : List Nat := roots_n8.map (· &&& dom_n8)
def goalM : Nat := goal_n8 &&& dom_n8
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x88783ac0
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaa00000000000000000000000000000000000000000000000000000000000000a0000000a00000000000000000000000000000000000000000000000000000008800000088
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x243
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 10
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 256 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x30000000000000000000000000000000000000000000000000000000000000000c0000000000000000000000000000000000000000000000000000000000000003
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3a000000000000000000000000000000000000000000000000000000000000002d0000000000000000000000000000000000000000000000000000000000000017
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 256 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 256 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 3 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 3 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 3 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 3 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 2 0) :: stateWiresD n (ids >>> 2)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 2 0) :: stateWiresS n (ids >>> 2)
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
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 52 (i % 32))
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_n8 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_n8 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0, 28)], [(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)], [(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2), (0xcccccccc00000000cccccccc00000000cccccccc00000000cccccccc, 30)], [(0xcccccccc00000000cccccccc00000000cccccccc00000000cccccccc, 30), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)], [(0xcccccccc00000000cccccccc00000000cccccccc00000000cccccccc, 30)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_n8 == dom_n8) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_n8 goalM u ys) : RunD dom_n8 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_n8 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 3) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_n8 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_n8 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
theorem noCircuit : Lower dom_n8 roots_n8 goal_n8 4 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_n8 goal_n8 := by
    have h0 : isConstB dom_n8 goal_n8 = false := by decide +kernel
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
end S_n8
theorem low_n8 : Lower dom_n8 roots_n8 goal_n8 4 := S_n8.noCircuit

theorem low_n9 : Lower dom_n9 roots_n9 goal_n9 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaa000000aa0000, 1, 17)] (by decide +kernel) (by decide +kernel) low_n8

theorem low_n10 : Lower dom_n10 roots_n10 goal_n10 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xc000c000c000c0, 2, 6)] (by decide +kernel) (by decide +kernel) low_n2

theorem low_n11 : Lower dom_n11 roots_n11 goal_n11 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xc000c000c000c, 33, 35)] (by decide +kernel) (by decide +kernel) low_n2

theorem low_n12 : Lower dom_n12 roots_n12 goal_n12 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaa000000aa, 34, 35)] (by decide +kernel) (by decide +kernel) low_n8

namespace S_n13
def pairsG : List (Nat × Nat) := [(33, 35), (33, 49), (34, 35), (34, 50), (48, 49), (48, 50)]
def r1sG : List Nat := [33, 33, 34, 34, 48, 48]
def r2sG : List Nat := [35, 49, 35, 50, 49, 50]
def mpG : Nat := 0x3f
def pool6G : List Nat := [37525937860899]
def xsM : List Nat := roots_n13.map (· &&& dom_n13)
def goalM : Nat := goal_n13 &&& dom_n13
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xc7f19d92
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf000000000000000000000000000000000000000000000000000000000000000c000c00000000000000000000000000000000000000000000000000000000000a000a00000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x243
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 10
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 256 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x30000000000000000000000000000000000000000000000000000000000000000c0000000000000000000000000000000000000000000000000000000000000003
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3a000000000000000000000000000000000000000000000000000000000000002d0000000000000000000000000000000000000000000000000000000000000017
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 256 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 256 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 3 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 3 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 3 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 3 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 2 0) :: stateWiresD n (ids >>> 2)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 2 0) :: stateWiresS n (ids >>> 2)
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
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 52 (i % 32))
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_n13 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_n13 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14)], [(0x2222222222222222222222222222222222222222222222222222222222222222, 1)], [(0x2222222222222222222222222222222222222222222222222222222222222222, 1), (0xaaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa, 15)], [(0xaaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa, 15), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)], [(0xaaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa, 15)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_n13 == dom_n13) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_n13 goalM u ys) : RunD dom_n13 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_n13 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 3) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_n13 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_n13 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
theorem noCircuit : Lower dom_n13 roots_n13 goal_n13 4 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_n13 goal_n13 := by
    have h0 : isConstB dom_n13 goal_n13 = false := by decide +kernel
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
end S_n13
theorem low_n13 : Lower dom_n13 roots_n13 goal_n13 4 := S_n13.noCircuit

theorem low_n14 : Lower dom_n14 roots_n14 goal_n14 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf000f000000000, 33, 37)] (by decide +kernel) (by decide +kernel) low_n13

namespace S_n15
def pairsG : List (Nat × Nat) := [(1, 17), (2, 6), (3, 7), (3, 19), (3, 35), (4, 6), (5, 7), (5, 21), (5, 37), (16, 17), (18, 19), (18, 22), (18, 50), (20, 21), (20, 22), (33, 35), (33, 37), (33, 49), (34, 35), (34, 38), (34, 50), (36, 37), (36, 38), (48, 49), (48, 50), (52, 53), (52, 54)]
def r1sG : List Nat := [1, 2, 3, 3, 3, 4, 5, 5, 5, 16, 18, 18, 18, 20, 20, 33, 33, 33, 34, 34, 34, 36, 36, 48, 48, 52, 52]
def r2sG : List Nat := [17, 6, 7, 19, 35, 6, 7, 21, 37, 17, 19, 22, 50, 21, 22, 35, 37, 49, 35, 38, 50, 37, 38, 49, 50, 53, 54]
def mpG : Nat := 0x7ffffff
def pool6G : List Nat := [5510999122694, 57316641670693, 19804667912977, 37526002796067, 57196384751909, 36296854930979]
def xsM : List Nat := roots_n15.map (· &&& dom_n15)
def goalM : Nat := goal_n15 &&& dom_n15
def NN : Nat → Nat
  | 10 => 1
  | 11 => 6
  | 12 => 4
  | 13 => 7
  | 14 => 1
  | 15 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 10, 0 => 0xf6190bad
  | 11, 0 => 0xf80b90d9c4e4d6df6f9af0b839f1e28f2db49f021c7d34ed
  | 12, 0 => 0xe190b15ea39a66e9744074e417a0626e
  | 13, 0 => 0xe190b15ebf18a510a39a66e9744074e417a0626e123660db00fef6c6
  | 14, 0 => 0xa39a66e9
  | 15, 0 => 0xa39a66e9
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff00f000ff00f000880088008800880033003300330033000000ff000000ff0000000000ff00ff00ff00ff000000000055005500550055000f000f000f000f00f000f000f000f000ff000000ff000000cc00cc00cc00cc00cc00cc0000000000aa00aa00aa00aa00aa00aa00000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 10, 0, 0 => 0x5432106
  | 11, 0, 0 => 0x8316a58457b54537958537a5431695843765
  | 12, 0, 0 => 0x83145d60845315541832684531c6
  | 13, 0, 0 => 0x83145d608431650845315541832684531c604531950845375
  | 14, 0, 0 => 0x845315
  | 15, 0, 0 => 0x845315
  | _, _, _ => 0
def stateW : Nat → Nat
  | 10 => 28
  | 11 => 24
  | 12 => 28
  | 13 => 28
  | 14 => 24
  | 15 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 512) (i / 32 % 16)) 64 (i % 32)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (k j : Nat) : List Nat :=
  let packed := fld (stateB k (j / 256) (j / 16 % 16)) (stateW k) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x7e07fe0000000000000001c0000000007e3e3e100000000007f81ff0000000000007fff0000000007ff80000000000007fc7e2200000000019f9e1f00000000066061e00000000007807e0000000000001c1c1e00000000001c000000000000000381dd0000000000038000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x7fb7fef000000000004845c0000000002a3238100000000006d81760000000000006eef0000000007ff91100000000005585822000000000196961900000000066969e60000000007927e8900000000055cdc7e00000000055c90100000000002a7a7dd0000000002a78110
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 512) (i / 32 % 16)) 64 (i % 32)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 512) (i / 32 % 16)) 64 (i % 32)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 14 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 14 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 14 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 14 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 4 0) :: stateWiresD n (ids >>> 4)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 4 0) :: stateWiresS n (ids >>> 4)
def SD (k j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB k (j / 256) (j / 16 % 16)) (stateW k) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (k j : Nat) : List Nat :=
  let packed := fld (stateB k (j / 256) (j / 16 % 16)) (stateW k) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (k j : Nat) :
    SD k j = (SS k j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (k i : Nat) : Nat := fld (HT k (i / 64)) 32 (i % 64)
def idxH (k h : Nat) : Nat := bsr (htAt k) h 4 0 (NN k)
def idx (k : Nat) (zs : List Nat) : Nat := idxH k (hk 0 zs)
def CN : Nat → Nat
  | 4 => 1
  | 5 => 7
  | 6 => 12
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xa39a66e9
  | 5, 0 => 0xf5b0ffbcf0a046b5bf18a510a39a66e994958764123660db00fef6c6
  | 6, 0 => 0xca0d6810ab0e98b1930256db8d160950713ec848607e1f6d4b56939e3e34560d399899c9293426b319b16615072b4917
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x0
  | 5, 0 => 0x2000000000000000000000000020000000000000000000000000000000000000040000000000000
  | 6, 0 => 0x10000000000004000000000000200000000000010000000000003000000000000000000000000020000000000000000000000000200000000000030000000000004
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 5 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_n9 roots_n9 5 s ws hint
  | 1 => checkCutEntry dom_n10 roots_n10 5 s ws hint
  | 2 => checkCutEntry dom_n11 roots_n11 5 s ws hint
  | 3 => checkCutEntry dom_n12 roots_n12 5 s ws hint
  | 4 => checkCutEntry dom_n14 roots_n14 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 52 (i % 32))
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_n15 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_n9 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_n10 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_n11 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_n12 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_n14 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_n15 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0x2222222222222222222222222222222222222222222222222222222222222222, 1), (0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_n15 == dom_n15) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u nn ys} (h : RunK dom_n15 goalM u nn ys) : RunK dom_n15 goalM u nn (ori ys) :=
  pickMin_runK 0 ys h symsG ys (hk 0 ys) symsG_ok h

def ZK (s : Nat) (nn : Bool) := barK dom_n15 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s nn
private theorem zk0 : ∀ i, 0 ≤ i → i < 0 → ZK 0 false i = true := by omega
private theorem zk1 : ∀ i, 0 ≤ i → i < 0 → ZK 0 true i = true := by omega
private theorem zk2 : ∀ i, 0 ≤ i → i < 0 → ZK 1 false i = true := by omega
private theorem zk3 : ∀ i, 0 ≤ i → i < 0 → ZK 1 true i = true := by omega
private theorem zk4 : ∀ i, 0 ≤ i → i < 0 → ZK 2 false i = true := by omega
private theorem zk5 : ∀ i, 0 ≤ i → i < 0 → ZK 2 true i = true := by omega
private theorem zk6 : ∀ i, 0 ≤ i → i < 0 → ZK 3 false i = true := by omega
private theorem zk7 : ∀ i, 0 ≤ i → i < 0 → ZK 3 true i = true := by omega
private theorem zk8 : ∀ i, 0 ≤ i → i < 0 → ZK 4 false i = true := by omega
private theorem zk9 : ∀ i, 0 ≤ i → i < 0 → ZK 4 true i = true := by omega
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem zk10 : ∀ i, 0 ≤ i → i < 1 → ZK 5 false i = true :=
  span_ok (by decide +kernel : span (ZK 5 false) 1 0 = true)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem zk11 : ∀ i, 0 ≤ i → i < 6 → ZK 5 true i = true :=
  span_ok (by decide +kernel : span (ZK 5 true) 6 0 = true)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem zk12 : ∀ i, 0 ≤ i → i < 4 → ZK 6 false i = true :=
  span_ok (by decide +kernel : span (ZK 6 false) 4 0 = true)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem zk13 : ∀ i, 0 ≤ i → i < 7 → ZK 6 true i = true :=
  span_ok (by decide +kernel : span (ZK 6 true) 7 0 = true)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem zk14 : ∀ i, 0 ≤ i → i < 1 → ZK 7 false i = true :=
  span_ok (by decide +kernel : span (ZK 7 false) 1 0 = true)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem zk15 : ∀ i, 0 ≤ i → i < 1 → ZK 7 true i = true :=
  span_ok (by decide +kernel : span (ZK 7 true) 1 0 = true)
theorem checked : ∀ s ≤ 7, ∀ nn : Bool, ∀ i < NN (kIdx s nn), ZK s nn i = true := by
  intro s hs nn i hi
  interval_cases s <;> cases nn
  · exact zk0 i (Nat.zero_le i) hi
  · exact zk1 i (Nat.zero_le i) hi
  · exact zk2 i (Nat.zero_le i) hi
  · exact zk3 i (Nat.zero_le i) hi
  · exact zk4 i (Nat.zero_le i) hi
  · exact zk5 i (Nat.zero_le i) hi
  · exact zk6 i (Nat.zero_le i) hi
  · exact zk7 i (Nat.zero_le i) hi
  · exact zk8 i (Nat.zero_le i) hi
  · exact zk9 i (Nat.zero_le i) hi
  · exact zk10 i (Nat.zero_le i) hi
  · exact zk11 i (Nat.zero_le i) hi
  · exact zk12 i (Nat.zero_le i) hi
  · exact zk13 i (Nat.zero_le i) hi
  · exact zk14 i (Nat.zero_le i) hi
  · exact zk15 i (Nat.zero_le i) hi
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
def RootK (k : Nat) : Bool :=
  let s := k / 2
  let nn := k % 2 == 1
  decide (xsM.length > (if nn then s else s + 1)) || ((!nn && scr dom_n15 goalM s pool6G xsM) || (cutHit s (ori xsM) || found SS NN idx (kIdx s nn) (ori xsM)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootCheckedK : span RootK 16 0 = true := by decide +kernel
theorem noRunKFull (s : Nat) (hs : s ≤ 7) (nn : Bool) (h : RunK dom_n15 goalM s nn xsM) : False := by
  have hlen := runK_len h
  have hr := span_ok rootCheckedK (kIdx s nn) (Nat.zero_le _) (by unfold kIdx; cases nn <;> simp <;> omega)
  have hdiv : kIdx s nn / 2 = s := by unfold kIdx; cases nn <;> simp <;> omega
  have hmod : (kIdx s nn % 2 == 1) = nn := by
    unfold kIdx; cases nn
    · simp only [Bool.false_eq_true, ite_false, Nat.add_zero, Nat.mul_mod_right]; rfl
    · simp only [ite_true, show (2 * s + 1) % 2 = 1 by omega]; rfl
  unfold RootK at hr
  dsimp only at hr
  rw [hdiv, hmod] at hr
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hr
  rcases hr with hbad | ⟨_, hscr⟩ | hcut | hf
  · omega
  · have hsc := scr_no pool6G (runK_to_runD h)
    rw [hsc] at hscr; exact Bool.false_ne_true hscr
  · exact cutHit_sound hcut (runK_to_runD (ori_ok h))
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact barK_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs nn _ hf.1 (RunK.perm hf.2 (ori_ok h))
theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_n15 goalM s xsM) : False :=
  (runD_to_runK h).elim (noRunKFull s hs false) (noRunKFull s hs true)
theorem noCircuit : Lower dom_n15 roots_n15 goal_n15 8 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_n15 goal_n15 := by
    have h0 : isConstB dom_n15 goal_n15 = false := by decide +kernel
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
end S_n15
theorem low_n15 : Lower dom_n15 roots_n15 goal_n15 8 := S_n15.noCircuit

theorem low_n16 : Lower dom_n16 roots_n16 goal_n16 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaa000000aa00, 1, 9)] (by decide +kernel) (by decide +kernel) low_n8

theorem low_n17 : Lower dom_n17 roots_n17 goal_n17 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xc0c00000c0c0, 2, 6)] (by decide +kernel) (by decide +kernel) low_n3

theorem low_n18 : Lower dom_n18 roots_n18 goal_n18 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xc0c00000c0c, 33, 35)] (by decide +kernel) (by decide +kernel) low_n3

namespace S_n19
def pairsG : List (Nat × Nat) := [(33, 35), (33, 41), (34, 35), (34, 42), (40, 41), (40, 42)]
def r1sG : List Nat := [33, 33, 34, 34, 40, 40]
def r2sG : List Nat := [35, 41, 35, 42, 41, 42]
def mpG : Nat := 0x3f
def pool6G : List Nat := [37525803116835]
def xsM : List Nat := roots_n19.map (· &&& dom_n19)
def goalM : Nat := goal_n19 &&& dom_n19
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x73943b51
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf000000000000000000000000000000000000000000000000000000000000000c0c0000000000000000000000000000000000000000000000000000000000000a0a00000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x243
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 10
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 256 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x30000000000000000000000000000000000000000000000000000000000000000c0000000000000000000000000000000000000000000000000000000000000003
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3a000000000000000000000000000000000000000000000000000000000000002d0000000000000000000000000000000000000000000000000000000000000017
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 256 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 256 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 3 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 3 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 3 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 3 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 2 0) :: stateWiresD n (ids >>> 2)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 2 0) :: stateWiresS n (ids >>> 2)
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
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 52 (i % 32))
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_n19 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_n19 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)], [(0x2222222222222222222222222222222222222222222222222222222222222222, 1)], [(0x2222222222222222222222222222222222222222222222222222222222222222, 1), (0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7)], [(0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)], [(0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_n19 == dom_n19) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_n19 goalM u ys) : RunD dom_n19 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_n19 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 3) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_n19 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_n19 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
theorem noCircuit : Lower dom_n19 roots_n19 goal_n19 4 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_n19 goal_n19 := by
    have h0 : isConstB dom_n19 goal_n19 = false := by decide +kernel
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
end S_n19
theorem low_n19 : Lower dom_n19 roots_n19 goal_n19 4 := S_n19.noCircuit

theorem low_n20 : Lower dom_n20 roots_n20 goal_n20 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf0f000000000, 33, 37)] (by decide +kernel) (by decide +kernel) low_n19

namespace S_n21
def pairsG : List (Nat × Nat) := [(1, 9), (2, 6), (3, 7), (3, 11), (3, 35), (4, 6), (5, 7), (5, 13), (5, 37), (8, 9), (10, 11), (10, 14), (10, 42), (12, 13), (12, 14), (33, 35), (33, 37), (33, 41), (34, 35), (34, 38), (34, 42), (36, 37), (36, 38), (40, 41), (40, 42), (44, 45), (44, 46)]
def r1sG : List Nat := [1, 2, 3, 3, 3, 4, 5, 5, 5, 8, 10, 10, 10, 12, 12, 33, 33, 33, 34, 34, 34, 36, 36, 40, 40, 44, 44]
def r2sG : List Nat := [9, 6, 7, 11, 35, 6, 7, 13, 37, 9, 11, 14, 42, 13, 14, 35, 37, 41, 35, 38, 42, 37, 38, 41, 42, 45, 46]
def mpG : Nat := 0x7ffffff
def pool6G : List Nat := [5510999122694, 48520413906469, 11008574366473, 37525868054051, 48400156985637, 36296854930979]
def xsM : List Nat := roots_n21.map (· &&& dom_n21)
def goalM : Nat := goal_n21 &&& dom_n21
def NN : Nat → Nat
  | 10 => 1
  | 11 => 6
  | 12 => 4
  | 13 => 7
  | 14 => 1
  | 15 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 10, 0 => 0x75c6702b
  | 11, 0 => 0xead4ba5981746a0d627904b1538b95924b8754812c8bef25
  | 12, 0 => 0xb981a0a2b4bb7a2224abe77e0402cf39
  | 13, 0 => 0xef04a75bb981a0a2b4bb7a2224f1bce724abe77e16044dc80402cf39
  | 14, 0 => 0xb981a0a2
  | 15, 0 => 0xb981a0a2
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x8888000088880000fff00000fff0000033330000333300000f0f00000f0f0000ffff000000000000555500005555000000ff000000ff000000000000ffff0000f0f00000f0f00000ff000000ff000000cccc0000cccc0000cccc000000000000aaaa0000aaaa0000aaaa00000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 10, 0, 0 => 0x5432106
  | 11, 0, 0 => 0x9458b59438a5931a75953875453865513765
  | 12, 0, 0 => 0x94531594531d6541932693145c6
  | 13, 0, 0 => 0x453165094531594531d609431a55419326094538593145c6
  | 14, 0, 0 => 0x945315
  | 15, 0, 0 => 0x945315
  | _, _, _ => 0
def stateW : Nat → Nat
  | 10 => 28
  | 11 => 24
  | 12 => 28
  | 13 => 28
  | 14 => 24
  | 15 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 512) (i / 32 % 16)) 64 (i % 32)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (k j : Nat) : List Nat :=
  let packed := fld (stateB k (j / 256) (j / 16 % 16)) (stateW k) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x1c0000000007e07fe00000000007e3e3e100000000019f9e1f0000000007ff80000000000007fc7e2200000000007f81ff0000000000007fff00000000066061e00000000007807e0000000000001c1c1e00000000001c000000000000000381dd0000000000038000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x4845c0000000007fb7fef0000000002a3238100000000019696190000000007ff9110000000000558582200000000006d81760000000000006eef00000000066969e60000000007927e8900000000055cdc7e00000000055c90100000000002a7a7dd0000000002a78110
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 512) (i / 32 % 16)) 64 (i % 32)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 512) (i / 32 % 16)) 64 (i % 32)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 14 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 14 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 14 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 14 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 4 0) :: stateWiresD n (ids >>> 4)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 4 0) :: stateWiresS n (ids >>> 4)
def SD (k j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB k (j / 256) (j / 16 % 16)) (stateW k) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (k j : Nat) : List Nat :=
  let packed := fld (stateB k (j / 256) (j / 16 % 16)) (stateW k) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (k j : Nat) :
    SD k j = (SS k j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (k i : Nat) : Nat := fld (HT k (i / 64)) 32 (i % 64)
def idxH (k h : Nat) : Nat := bsr (htAt k) h 4 0 (NN k)
def idx (k : Nat) (zs : List Nat) : Nat := idxH k (hk 0 zs)
def CN : Nat → Nat
  | 4 => 1
  | 5 => 7
  | 6 => 12
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xb981a0a2
  | 5, 0 => 0xef04a75bd74aaee8b981a0a2b2d7741224f1bce71b73b10216044dc8
  | 6, 0 => 0xdbc00b72d7d77facc588d1128996102a6d60895c622202bb614c071061080ace387b749a2f989fce1d6ad6c9155ce55b
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x0
  | 5, 0 => 0x4000000000000200000000000000000000000000000000000000200000000000000000000000000
  | 6, 0 => 0x100000000000040000000000002000000000000100000000000020000000000000000000000000200000000000000000000000002000000000000300000000000040000000000000
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 5 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_n16 roots_n16 5 s ws hint
  | 1 => checkCutEntry dom_n17 roots_n17 5 s ws hint
  | 2 => checkCutEntry dom_n18 roots_n18 5 s ws hint
  | 3 => checkCutEntry dom_n12 roots_n12 5 s ws hint
  | 4 => checkCutEntry dom_n20 roots_n20 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 52 (i % 32))
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_n21 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_n16 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_n17 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_n18 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_n12 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_n20 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_n21 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0x2222222222222222222222222222222222222222222222222222222222222222, 1), (0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_n21 == dom_n21) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u nn ys} (h : RunK dom_n21 goalM u nn ys) : RunK dom_n21 goalM u nn (ori ys) :=
  pickMin_runK 0 ys h symsG ys (hk 0 ys) symsG_ok h

def ZK (s : Nat) (nn : Bool) := barK dom_n21 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s nn
private theorem zk0 : ∀ i, 0 ≤ i → i < 0 → ZK 0 false i = true := by omega
private theorem zk1 : ∀ i, 0 ≤ i → i < 0 → ZK 0 true i = true := by omega
private theorem zk2 : ∀ i, 0 ≤ i → i < 0 → ZK 1 false i = true := by omega
private theorem zk3 : ∀ i, 0 ≤ i → i < 0 → ZK 1 true i = true := by omega
private theorem zk4 : ∀ i, 0 ≤ i → i < 0 → ZK 2 false i = true := by omega
private theorem zk5 : ∀ i, 0 ≤ i → i < 0 → ZK 2 true i = true := by omega
private theorem zk6 : ∀ i, 0 ≤ i → i < 0 → ZK 3 false i = true := by omega
private theorem zk7 : ∀ i, 0 ≤ i → i < 0 → ZK 3 true i = true := by omega
private theorem zk8 : ∀ i, 0 ≤ i → i < 0 → ZK 4 false i = true := by omega
private theorem zk9 : ∀ i, 0 ≤ i → i < 0 → ZK 4 true i = true := by omega
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem zk10 : ∀ i, 0 ≤ i → i < 1 → ZK 5 false i = true :=
  span_ok (by decide +kernel : span (ZK 5 false) 1 0 = true)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem zk11 : ∀ i, 0 ≤ i → i < 6 → ZK 5 true i = true :=
  span_ok (by decide +kernel : span (ZK 5 true) 6 0 = true)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem zk12 : ∀ i, 0 ≤ i → i < 4 → ZK 6 false i = true :=
  span_ok (by decide +kernel : span (ZK 6 false) 4 0 = true)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem zk13 : ∀ i, 0 ≤ i → i < 7 → ZK 6 true i = true :=
  span_ok (by decide +kernel : span (ZK 6 true) 7 0 = true)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem zk14 : ∀ i, 0 ≤ i → i < 1 → ZK 7 false i = true :=
  span_ok (by decide +kernel : span (ZK 7 false) 1 0 = true)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem zk15 : ∀ i, 0 ≤ i → i < 1 → ZK 7 true i = true :=
  span_ok (by decide +kernel : span (ZK 7 true) 1 0 = true)
theorem checked : ∀ s ≤ 7, ∀ nn : Bool, ∀ i < NN (kIdx s nn), ZK s nn i = true := by
  intro s hs nn i hi
  interval_cases s <;> cases nn
  · exact zk0 i (Nat.zero_le i) hi
  · exact zk1 i (Nat.zero_le i) hi
  · exact zk2 i (Nat.zero_le i) hi
  · exact zk3 i (Nat.zero_le i) hi
  · exact zk4 i (Nat.zero_le i) hi
  · exact zk5 i (Nat.zero_le i) hi
  · exact zk6 i (Nat.zero_le i) hi
  · exact zk7 i (Nat.zero_le i) hi
  · exact zk8 i (Nat.zero_le i) hi
  · exact zk9 i (Nat.zero_le i) hi
  · exact zk10 i (Nat.zero_le i) hi
  · exact zk11 i (Nat.zero_le i) hi
  · exact zk12 i (Nat.zero_le i) hi
  · exact zk13 i (Nat.zero_le i) hi
  · exact zk14 i (Nat.zero_le i) hi
  · exact zk15 i (Nat.zero_le i) hi
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
def RootK (k : Nat) : Bool :=
  let s := k / 2
  let nn := k % 2 == 1
  decide (xsM.length > (if nn then s else s + 1)) || ((!nn && scr dom_n21 goalM s pool6G xsM) || (cutHit s (ori xsM) || found SS NN idx (kIdx s nn) (ori xsM)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootCheckedK : span RootK 16 0 = true := by decide +kernel
theorem noRunKFull (s : Nat) (hs : s ≤ 7) (nn : Bool) (h : RunK dom_n21 goalM s nn xsM) : False := by
  have hlen := runK_len h
  have hr := span_ok rootCheckedK (kIdx s nn) (Nat.zero_le _) (by unfold kIdx; cases nn <;> simp <;> omega)
  have hdiv : kIdx s nn / 2 = s := by unfold kIdx; cases nn <;> simp <;> omega
  have hmod : (kIdx s nn % 2 == 1) = nn := by
    unfold kIdx; cases nn
    · simp only [Bool.false_eq_true, ite_false, Nat.add_zero, Nat.mul_mod_right]; rfl
    · simp only [ite_true, show (2 * s + 1) % 2 = 1 by omega]; rfl
  unfold RootK at hr
  dsimp only at hr
  rw [hdiv, hmod] at hr
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hr
  rcases hr with hbad | ⟨_, hscr⟩ | hcut | hf
  · omega
  · have hsc := scr_no pool6G (runK_to_runD h)
    rw [hsc] at hscr; exact Bool.false_ne_true hscr
  · exact cutHit_sound hcut (runK_to_runD (ori_ok h))
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact barK_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs nn _ hf.1 (RunK.perm hf.2 (ori_ok h))
theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_n21 goalM s xsM) : False :=
  (runD_to_runK h).elim (noRunKFull s hs false) (noRunKFull s hs true)
theorem noCircuit : Lower dom_n21 roots_n21 goal_n21 8 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_n21 goal_n21 := by
    have h0 : isConstB dom_n21 goal_n21 = false := by decide +kernel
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
end S_n21
theorem low_n21 : Lower dom_n21 roots_n21 goal_n21 8 := S_n21.noCircuit

namespace S_n22
def pairsG : List (Nat × Nat) := [(1, 9), (1, 17), (2, 6), (3, 7), (3, 11), (3, 19), (3, 35), (4, 6), (5, 7), (5, 13), (5, 21), (5, 37), (8, 9), (10, 11), (10, 14), (10, 26), (10, 42), (16, 17), (18, 19), (18, 22), (18, 26), (18, 50), (24, 26), (33, 35), (33, 37), (33, 41), (33, 49), (34, 35), (34, 38), (34, 42), (34, 50), (36, 37), (40, 42), (48, 50), (60, 61), (60, 62)]
def r1sG : List Nat := [1, 1, 2, 3, 3, 3, 3, 4, 5, 5, 5, 5, 8, 10, 10, 10, 10, 16, 18, 18, 18, 18, 24, 33, 33, 33, 33, 34, 34, 34, 34, 36, 40, 48, 60, 60]
def r2sG : List Nat := [9, 17, 6, 7, 11, 19, 35, 6, 7, 13, 21, 37, 9, 11, 14, 26, 42, 17, 19, 22, 26, 50, 26, 35, 37, 41, 49, 35, 38, 42, 50, 37, 42, 50, 61, 62]
def mpG : Nat := 0xfffffffff
def pool6G : List Nat := [5510999122694, 66048091555354, 65984138650374, 65984155755273, 65984156279569, 11008304877833, 19804263680273, 19834210421018, 66014203421446, 65983752046865, 66013732341274, 65992343030053, 66112734692901, 19834732685850, 36305411180069, 37460757385522, 5511450790150, 36296854930979, 37460791071026, 65992477774117, 37405426262790, 66112599950885, 66117282498858, 37396450773283, 36361766839057, 36327406576393, 37526136489507, 66014203285786, 65983886266633, 66113004308005, 66117282500914, 11017147060486, 19813240080646, 5510999118086]
def xsM : List Nat := roots_n22.map (· &&& dom_n22)
def goalM : Nat := goal_n22 &&& dom_n22
def NN : Nat → Nat
  | 6 => 1
  | 7 => 1
  | 8 => 1
  | 9 => 1
  | 10 => 26
  | 11 => 48
  | 12 => 155
  | 13 => 298
  | 14 => 418
  | 15 => 948
  | 16 => 197
  | 17 => 272
  | 18 => 13
  | 19 => 18
  | 20 => 1
  | 21 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 6, 0 => 0x988423a7
  | 7, 0 => 0x988423a7
  | 8, 0 => 0x83add8e7
  | 9, 0 => 0x83add8e7
  | 10, 0 => 0xdf8fb4c0da7b5284ba77f067a16c2d309e2ef7488dc8128776b684576e311cf368b2c4c8675ada896685989160697f745f24bc3f5840bd3a529bef0f4fc45627452a10c13cc32ec027666259256d78d2243599b317de4f7d0f4506e90de54dc008ad4bbf039fa9bd
  | 11, 0 => 0xeab3cf44df8fb4c0da7b5284ca88ef6dc4ce592eba77f067b422e9f6a16c2d309e2ef7489859f74e91b8e66c8ec6800e8dc812877a29ba7676b68457742c3b7c6e311cf368b2c4c8675ada896685989165fcb2d161c912006166302860697f745f24bc3f5840bd3a53ae41a7529bef0f51e610c04fc45627452a10c1429bd4003cc32ec03c6ca8183bdfaf9127666259256d78d2243599b3200cc2071c560ed817de4f7d155a951f1490a7660f4506e90de54dc00d810b4008ad4bbf039fa9bd
  | 12, 0 => 0x4ab4f17f4a4bf0d644cc19d44475e8e143bf0f41436afe964302f606428ee8784213742340fed29b3f9872eb3dca122c3d8fca9d3bd23bd13b2f751e36af8173367def9735a7e29d3349fea431a191532f4a2a252e1f90df2d0e4a142b183f4b2a1b6a3c294dee78291b22a225a7502e23ae66a7239cca7723566c14227687882112bccb20bba8642088f2cf1eb89ff11e7387481e19225e1dd9faad1b500d7118c74cd4186a3bdb161f3d521597673713f5c37c124231b91122510110c8b474107d0784100490710ff5b6700df59d100d85f4be0d6f70e30b1793400aae5bd60a85bb2508e6341b07a5dbe9073499cb045128c602ab785a0252dcf600ba5065
  | 12, 1 => 0xa48bb80da1ea8fc59eb901c69d3831aa985ea7d5958e1a3c94a8e697936950d192a541b08efba3d98eed40858ee0903b8e145c678d8d478e8cd0f8758cb0a55089b3ee58892239e98904fa7e87f0fd47857fed588213adf280e6b2c380738ccd7ebe36ab7d9d23f87d8efadb7c8c567076939f087453f5707443647173149ac5720ca28071a0e236719c16ec703ff2c36c58beaa6b05a13e69237a14688991d66738a3f26655e0f1658137c76515a0716201810d60b545665f822f135a70ef0759a53c3b58801d04577ee5b8563109ea52f9bac15200666651a4065d517903e45057f1314f42c1464e0d1c4d4dd057c44cc4a37b4bf4628a4afe2b474af54200
  | 12, 2 => 0xf5b99f3df094c7e6eda0353ae9c2ff72e7dfab6ae5eb4b54e5caa7ade3277cc2e2ab4071dfd1fa14dbb23e7cd2e23667cfcb9bd8ca412d07c07b2a4cc04ef6f7bf7c8614be89af6cbe710043be56d4afb9b9bafbb6c705fab6a9924fad9f8668ad3ae9d8ac7515d9ab8dca1c
  | 13, 0 => 0x20bba8642088f2cf202930ca1eb89ff11e7387481e2478961e2219831e19225e1dfda5291dd9faad1d97800f1cde8b831b8d18e71b500d711aca3012193fa86118c74cd4186a3bdb16959dae16473fea161f3d5215c3e250159767371507609e148ae3f0147a68171441195b13f5c37c139b82f412c8d17f1277c9e5124231b91122510110c8b474107d0784100490710ff5b6700f98faa60df59d100d85f4be0d6f70e30d467a2e0b1793400ae528080aae5bd60a85bb250a62ca3209d5d1ab09b4924208e6341b08b3190f080d76a5073499cb063998e4061138f805180b60045128c6041ce00502b1f2f702ab785a0252dcf60224fa7001839bff00ba5065
  | 13, 1 => 0x517903e45057f1314f42c1464e0d54064e0d1c4d4dd057c44cc4a37b4bf4628a4afe2b474ab4f17f4a4bf0d644cc19d44475e8e143bf8bf943bf0f4143ab869c436afe96431a08324302f60642d2fc43428ee87842137423410f392140fed29b40dcc1d53f9872eb3f43fe5d3f3c98013dca122c3d8fca9d3c7f001d3bf207963bd23bd13b37de4c3b2f751e3a8c9ef93a63ca86399d8343382f0ce53806418f36af8173367def9735a7e29d32210f1c31a191532fc50dfd2f4a2a252e4212f32e1f90df2db51a6c2d0e4a142b183f4b2a86aa772a1b6a3c294dee78291b22a227802c1425a7502e23eba26223ae66a7239cca7723566c14227687882112bccb
  | 13, 2 => 0x80e6b2c380738ccd7ebe36ab7e0bfe3f7d9d23f87d8efadb7c8c56707929443f771c5b2376939f0875cd4512758e93987453f5707443647173149ac5726d2951720ca28071a0e236719c16ec7098c173703ff2c36d80a9356d437a746d3792bf6c58beaa6c157d766bf8a67c6b05a13e69237a1468a50924688991d66738a3f2668b5f736655e0f1658137c7654b436a6515a071643da0a6626079d56201810d60b54566604c0fff5f822f135f39edb25f205cf25cfdb1b55ba6418e5afa4d335a7c87b05a70ef0759a53c3b58af945758801d04577ee5b8571af360563109ea56257579554eb25d54b755a2548e8a7752f9bac152660efc5200666651a4065d
  | 13, 3 => 0xc1aec92cc07b2a4cc04ef6f7bf7c8614bec8790bbe89af6cbe710043be56d4afbe28b01cbd5f7934bbc0cbf3b9b9bafbb94726d6b83e530db829f425b6c705fab6a9924fb0ee2db1b08bf849afc27aa4ae04c929ada95aeaad9f8668ad3ae9d8ac7515d9ab8dca1caa23e9c2a825f0fca7bd1112a798f875a6763fd9a48bb80da430b3afa219a595a1ea8fc5a136546c9eb901c69e7c8f2b9d3831aa9ca1a4109c78c50b985ea7d59859f74e958e1a3c94a8e697936950d192dd131d92a541b091908c078efba3d98eed40858ee0903b8e145c678d8d478e8cb0a5508c74c1e28c7262cf8be7c95b89b3ee58892239e98904fa7e87f0fd47857fed588213adf2
  | 13, 4 => 0xfe8f387afa54bfd8f8a13b41f83b1627f5b99f3df1fbc6b3f151aea6f094c7e6eda0353aeab3cf44ea0222a3e9c2ff72e7dfab6ae6292deae5eb4b54e5caa7ade356af27e3277cc2e2ab4071dfd1fa14dc9a08dfdc89e70ddbb23e7cd9b52e60d51ee48cd4d909dcd2e23667cffce988cfcb9bd8cf8053aacdcf58d4cd197afacbd46ae7cb9aaac8ca412d07c9b5f843c97527ecc8c9dd42c521c49ec51bdf20c475bec5c30f4703
  | 14, 0 => 0x1d7571eb1d5132c01d282e5b1c55a5721bdd270b1badcc291b9f4b151b299b8b1a11b16819f6d334194a5de319209de61913b255183623d517efe5011780963616cf2340163df69e15da948715ab633c159e1d89153fac8a1534760c1522683013b12077131fbd9812b990f3127362f7110e48c310807c0f0ef15ca60eba838c0e9b03960e9136fe0e38c6b40cdb7ce70bc95e1e0bafc9da0b7545320b6be17e0b0430340abd8bcf0a244af109f2e7e309c849380965629807f0c5d1079cbce70771bc770723257a06155bba048fba5c04729627045c763c043dcfce03aa604803782e76029fcd4201f0eccd0166d572015d9a910151fc9300e495eb0099b900
  | 14, 1 => 0x3bd0b8723ba9f2f93b43695c3a48529c399f471f391fc1ce3901cfb738d79bec387a1c6b37bb33ea37a3cd5f3774b04d37685889373ac1cd36bf802c3589387530f389773067c12c2fd276c42efee5382e7e45622dd15ff72d3e531c2d231df02d1a76412d0259c02c8ae7e52c607eb42c0161b12bf512ae2b852da12a78b0da2a4cb21727f4ebf927cbf00827c9528e27ba156a27a6109d265943552606156d2534a12c24d3c15b24a3d496249c5c8e23e2d0be23674f0022ab11e622985e87227d7b99223c2bd1222be2db21bf36c5215aeafa20db1fd91f8222db1f6e3a301f5dc7361f46a54e1f3fb5821f1f93e51efc96391e7a52d51e58173b1dd71b13
  | 14, 2 => 0x5c97106b5b9cd8c75b70c37c5aed9fdd5a64f3b859f7365058c256c05898da7f5817a99a575f23705758617a56c10ad9560352a955485108553dd4b2552ed4345504aa6c53e2a044529d8fe150455750504055ed4f49bb7f4f17af4a4eb013154e92df6d4e332bc94e31bbe94d0507b34c4e41db4b8604124b0591504afb2aeb49f6bc8c4959b6cd4923276d48f0e198488cdeab4827da6b48023e5a47c2afa447871cf9472d64954665d0ad461ec66845e9157945535ab7453589c3452f71a84498a000442415cf4415166e43fbe60143ef002d42a26a0d429091c84242015e4195b018418af5b441252b603fcdf92f3e1b414d3dcda1443d56c0403cfd89cf
  | 14, 3 => 0x7d92510c7d4d89467d4bc2337cff24807c941dc37bac5d087b657f117aedde3a7794729f76722706762e5952761b488e74d6bdc07284524671fd75e571e85fcf71b3296371b3015871b1318671052bad70f4afd470def53d702e68916fe1d00b6e76296c6e3e50ef6e3d7b7a6e0fd0196d543ed56c287cba6c04b5f26bcf8aaf6bbfab5c69c6d3c66933c96468fc58c668dee51b6772ff546654d7bc6651d57f65ffd1546571f757653ad4d26496cec663a9050f630a44b362ce429b61e449c06147b2966131164060eb3f92606b2c6a600e1b715fffb81d5f7c345d5f189f765e9f422d5de3700d5dd7d4085dc31ce85db8365e5d7789865d76b3775d3a0b92
  | 14, 4 => 0xae6f9c45acc6554eac80cb1bac47e390ab1f2145aa7a3870aa18f498aa16bfdda73aa7f8a726930ca66a115aa421d255a37890dda2516e259f756c2c9f6501a89f0757689ea92aea9e9109bc9bc5aa389b649e359a7554e69a3cd5649a1c2af79972cacc983bb5b59833de239773ad6a966991fc959944b09574375a94dd8e239499884d94688311944731cc9401275693324b40932273d693049d3192b920b992abd84992992196917a8389915eacca8b6b75168b13d04e8a03ebfd899ee2fe88c32d8d888f6152884c7668873bae57872b558986dac2668617b97f852d68a884222d0c8395b93581878e5a80eb096d803170b17fe23ef07ecf18537e8fe868
  | 14, 5 => 0xdf9f0983dc611d1cdba0815cdb952129d99c20a5d95d8cf7d8bce2e8d8b85381d5b7f0dbd4c72d7bd47cb8eed473f496d4135182d309aa59d2421309d046ab8dd00f4d79cefd34a1cecea423ceb3c17bce98ebb8cd6ee785cb9f681fcb7ea398c9c793a3c9a1006fc96df86bc9261fe9c8821adcc7928b74c26601bfc226c0e4c200cc08c180a7a1c13aaad4c11cccbcc047328ebffcbe01bff00e10bd431fe0bcb1ee18bc97c284ba723963b9755092b96d0a31b6f1a98cb6dd1f45b69be03fb6867b92b5f5b304b4bafd65b49ce38db3d8d0efb3328560b2fb0806b2e9cdebb1fd809ab1e26edcb17d6b93b1788e68b15e240eb123ac65b0e471acae9a40f3
  | 14, 6 => 0xff2e092cfee359f1fea75362fa2e971ef7ff0ec0f7d37555f5fd1d97f4c8af85f4662867f4186c01f2e46e54f2da84faf2b87d59f23d41f3f1b28579f19b6a67f1971e90f092fa7df08bb803eff29b3aefef9468eeea89d0eed94fefeec5284fed7cde50ea124513e9c74fa5e992dff3e8e005e9e6383745e32a9a70e18f7f1ce06d92d4dfba5f54
  | 15, 0 => 0xdbc98860da9e5520d580a5f0d2f9fff0cebf6f60ce5e3aa0cdb7ce70bf051cd0bc95e1e0bafc9da0b83e6010b7545320b6be17e0b691ee20b0430340abd8bcf0a244af10a0fdc8b09f2e7e309c849380966461c096562980941847d09128f6e0906ce1e07f0c5d1079cbce70771bc770723257a06155bba061138f80543449b04df579e04c8e106048fba5c047296270465de3104525f17043dcfce043045030413403203ab328203aa604803a8eb040378610703782e7603606cf202dd24160223bd7901f0eccd01e4a63c01bdfbb10196c4f20185f30e0166d572015d9a910151fc93014cbc5c00ee182c00e495eb00db5fad00bfc3d50099b900008965fc
  | 15, 1 => 0x19691c6d195f0834194a5de319209de61913b255190d0f4018fe65e418e2a57218a5a0fc188a8f6a1860d4eb183623d517f1f36717efe50117dce026179859ea1780963616cf2340163df69e15da948715ab633c159e1d89159753fc15657ee31547a172153fac8a1534760c1522683014b611ff1404d02513f19e2513b7c5a613b120771364a59e1360a128131fbd98131acc5b131953d81303f9d312b990f3127362f7124367bc122280e311fc8a9111d6688e119b94af1195885c117890ca110e48c310807c0f100a6f030f6cfbe30f50c5200f3182d50ef15ca60eba838c0e9b03960e9136fe0e7883010e745e530e49fddf0e38c6b40deb8a7a0dbd0558
  | 15, 2 => 0x22ab11e6229ff51922985e87227d7b992262c76822580e44223c2bd1222be2db2220e00121bf36c5215aeafa20db1fd92063b32820436ecb1fe9bf101fbf0dd21f8222db1f6e3a301f5dc7361f5cc6891f5a1a1e1f4ff6291f46a54e1f4594651f3fb5821f32154b1f2acd461f1f93e51f0ffb371efc96391e7a52d51e58173b1e4ad0421e44b6bd1df7e5b81dd71b131d7571eb1d5132c01d282e5b1d272c761ce8038e1cdb7db61ccea4961c94fa191c55a5721c1c158e1bfd5e881bdd270b1bda408a1badcc291ba9eb111b9f4b151b7066011b4d48031b3615ae1b299b8b1b1f79581a51596c1a11b1681a07248c19f6d33419c460e519bd55681982bbbd
  | 15, 3 => 0x30f38977307899473067c12c2fd276c42f95c8332efee5382efbf1dd2e7f0fa42e7e45622e4371392df2171d2dd7b4162dd15ff72d786c622d3e531c2d2acad12d231df02d1a76412d0259c02c8ae7e52c674f602c607eb42c0161b12bf512ae2bbb9e1d2b852da12b5a084e2a9fae832a78b0da2a73a4832a4cb2172a43b7602a3bc18629fb2cf9296e34722935603a29345a4a28ec199d28baf15e2837c093280ee2c427f4ebf927cbf00827c9528e27ba156a27a6109d2780276126db023c26aad4f526a92644265943552606156d2542ed85254280662534a12c2504a60024d3c15b24b587df24b1af1124a3d496249c5c8e23e2d0be23674f00232ceda0
  | 15, 4 => 0x40f3af803fe85cff3fcdf92f3f43fe5d3f3816d73ebb721c3e9320cd3e1b414d3e0c73443dcda1443dbd3ed33d56c0403cfd89cf3bf96ef73bd0b8723bd091283ba9f2f93b869a7e3b43695c3ad9c69c3ac975443ac32a463a9f746e3a48529c3a3c7cbd399fa649399f471f3988a1b8394e080d391fc1ce39049be939042eca3901cfb738d79bec389e7604387a1c6b3877364337bb33ea37a3cd5f377eeacb3774b04d37685889373ac1cd37018b1736bf802c36749290362f761d362475cc358938753473ba6d34255a8933e6c1e633986202337e94683365beba335205b53311a48d32d5596532d1a99b32848f5a321b596431c20da4315e879731461704
  | 15, 5 => 0x4e92df6d4e86887f4e332bc94e31bbe94df845334d2fa8de4d0507b34cfb2ec84c4e41db4c4bb4c74c11f2234b8604124b0591504afb2aeb4aad20f749f6bc8c4959b6cd4923276d48f0e198488cdeab4827da6b48023e5a47c2afa447871cf9472d64954665d0ad4650dd9d461ec66845e915794561782345535ab7453589c3452f71a8451b77ba4507c5684507b1a844e5896444ac6011449c7e294498a0004438e942442e192c442415cf4415166e43fc4b1b43fbe60143ef002d43ce9fd04331567b42d165fd42a26a0d429091c84275f136425a555e4242015e4240be0841b3c5814195b018418af5b44159c870414e1afc41464d7f41252b6041015a84
  | 15, 6 => 0x5ea6cd655e9f422d5e8295175dd7d4085dc31ce85db8365e5d76b3775d3a0b925d0af78a5ce7d98c5c97106b5c7964df5c2603b35c0b3c945c0576f85b9cd8c75b70c37c5aed9fdd5a7c87b05a7681a15a6ca1365a64f3b85a1970a859f7365059d024555981c471596e6ded58c256c05898da7f5817a99a575f23705758617a56c10ad9560352a9557f2aa2555be13555499b5355485108553dd4b2552ed434551269275504aa6c54d262b554bd4f7454b55de4548e8a775428655d53e2a04453db798c533019e5529d8fe1522810c051982a1250a7e59d504a8d0350455750504055ed503828354fa021484f5796e14f3a14504f17af4a4eced3824eb01315
  | 15, 7 => 0x6bcf8aaf6bbfab5c6bbf103c6ba4d7a36b7633b76a818e226a5582e769d27a9369c6d3c669ae89b669a9744d69a083966947beae694276d869374e2f6933c96468fc58c668dee51b67b7b641679d27f06772ff54672c621b66a2b7676654d7bc6651d57f6650196865ffd15465e80bb865cc88eb6571f757656fa0636551ba7d653ad4d26496cec6643a86a263ef8ab563bb718a63a9050f630a44b362f8039362ce429b626e0fa8621ba08e61e449c061b9f39761ac0a8961a959cc6180962e6147b2966131164060eb3f9260cca6d460ac8cb5606b2c6a605d8f2b601f942e600e1b715fffb81d5fdf48465f7c345d5f39f1365f387d925f189f765f08f050
  | 15, 8 => 0x7c675f0e7c5dbbcf7c5cacb57bfa2e9e7bd0c3487bac5d087b7964a57b657f117ada2b387ac768a07a7aa95c7a2ecc9d7a19b95c7a11c7cc794e858f78d9de45789d9e2a7794729f7757176a7672270676691106762e5952761b488e75e50b3774d6bdc074b95fe3730fe56b7304e51a72845246725798b071fd75e571e85fcf71b3296371b3015871b13186717d5daf71052bad70f4afd470def53d70c1c5d8708bbee2703b1343702e68916fe1d00b6fdeed5b6fb218e96f8f06c36f8ca8a66f2435c96ed9af486ebf2cca6e76296c6e3e50ef6e3d7b7a6e3830056e0fd0196df6e9a06ddb1f0c6d543ed56c4c08c36c287cba6c04b5f26be9574f6bd83360
  | 15, 9 => 0x8f67a4078f30a2868f272d758efced7e8e93b8178e08c7ca8daa636a8d72113d8d2e8cc98d1f8b258b6b75168b18c5ce8b13d04e8a6c5eda8a2abf6a8a03ebfd899ee2fe899dc6e388c32d8d889c972d888f6152884c766887afe4b1873bae57872b558986dac2668617b97f852d68a884222d0c83b153888395b935834e570a8326ad0c82bd77168299b4858241e77182307e8f8200a54981eed96781878e5a81826d9b8167a67c8154431f814e754280eb096d803170b18026b1da7fe23ef07ecf18537e8fe8687e79d1c87e3a37be7da10e6c7d92510c7d70381a7d6b22b17d6850657d4d89467d4bc2337d0930277cff24807cc8cc4d7cc4a79f7c941dc3
  | 15, 10 => 0xa220a62da1ba25b7a1a3bee1a04616949f756c2c9f6501a89f0757689ea92aea9e9109bc9e61057c9e36482d9dd1c6909dba1c909d18d5969ce0feb69cbd7d009bc5aa389bc57aee9b649e359b45af599a9df7ad9a7554e69a3cd5649a1c2af799eb66d89972cacc986c4f5398614f02983bb5b59833de2397be7dbe97ab5db89773ad6a976c7919967897ba966991fc960395d595cae876959944b095769d4e9574375a952b4b88950e82d194fb88cc94dd8e239499884d94688311944731cc940127569335a9c293324b40932273d693049d3192b920b992abd84991f038ae917a83899162bcd0915eacca908a7ab18ffd822a8ff1e9368fbbdd028f6a020f
  | 15, 11 => 0xb4bafd65b49ce38db43d39ecb4127e1cb3d8d0efb3743f08b3328560b30d28beb2fb0806b2e9cdebb1fd809ab1e26edcb17d6b93b1788e68b15e240eb123ac65b0e471acb0c63a82b0bfb1ebb0aa9eaaaf872952aee15694aebbf290ae9a40f3ae6f9c45ae2631daad8641cfad1b8291acc6554eac80cb1bac47e390ab6d0c1cab1f2145ab18d321ab189f53aabb8e5aaaae1c98aa7a3870aa5ddf81aa5557b0aa44e731aa18f498aa16bfdda948109ea9117a3ca88546f1a79e5159a754e535a73aa7f8a726930ca6da21eda6a0f16da6a0acfda66a115aa5fdfee7a5d263b8a47d973ea421d255a3d63bb0a39357fca3843423a37890dda2516e25a23df7e0
  | 15, 12 => 0xcd771c8acd6ee785cc4a715dcc079cc3cb9f681fcb7ea398cb5a68cfc9c793a3c9af3bbac9a1006fc96df86bc9261fe9c8bcea82c8821adcc84750d8c7f9351cc7beb739c7928b74c56e08fdc4a0ecd4c3bd6f64c362b273c34f8073c30e3e4bc305a730c2f5cdb8c278aea9c26601bfc226c0e4c200cc08c180a7a1c1806331c13aaad4c11cccbcc047328ec02ec658bffcbe01bff00e10bf876acabf47d0c0bdd6654fbd431fe0bcd6d1cbbcb1ee18bc988856bc97c284bb5fffbdba723963ba50a768b9e77747b9755092b96d0a31b93d1c03b859d3f3b74ca296b745e287b6f2371ab6f1a98cb6dd1f45b69be03fb6867b92b5f5b304b566f559b504940b
  | 15, 13 => 0xea210c94ea124513e9ed37b0e9c74fa5e992dff3e8e005e9e70b97e9e6ab0ad9e6383745e58b3040e54070b3e4eb16a1e4355483e32a9a70e18f7f1ce06d92d4dfba5f54dfad1150dfa7fbe7df9f0983df80a308df6e9e7edf35d5c9dedf5f92de2f36a7ddff6e1bdc611d1cdba0815cdb952129db92f41adb8b5ec5d9b27ed8d99c20a5d95d8cf7d8bce2e8d8a5cc33d89dfbc0d7d8c725d6edfe2ad5b7f0dbd5b34449d59c9959d4c72d7bd4a27a7cd47cb8eed473f496d4135182d309aa59d2fdd1b0d28acfeed256603cd2421309d20bbad6d046ab8dd03bd705d00f4d79cf47a15ecf1cf020cefd34a1cecea423ceb3c17bce98ebb8ce004fb5cde1b0d9
  | 15, 14 => 0xff2e092cff171d00fee359f1fea75362fb7ed615fb5e406afae704e3fa4ab505fa2e971efa01f1fef9676cf5f8406f0bf7ff0ec0f7d37555f792656df73c8ddff5fd1d97f5d8b60ef4c8af85f4662867f4186c01f3b568b7f39f9606f2e46e54f2da84faf2b87d59f23d41f3f1b28579f1a6db45f19b6a67f1971e90f16406abf092fa7df08c2b4af08bb803eff29b3aefef9468efe9841eef9ebe8eeeea89d0eed94fefeec5284fedf1031bede5e7feedad687ced8cbe0fed7cde50ec6798a0ec263855ebc9275cebac48cdea275792
  | 16, 0 => 0x3cac785b3be591243a39d052393bee8f37cab4963726edff36fbcbc2362eb44a31c62ac431add2db315e21ea308322142de3b0072cb61ec22c9b37352b4e17942aae262d2a307b5429fe386029541487292a213227fb552227f4ebf9279e442923e684522297114921e0160a1e1c54bd1b691c30199942f61805a09f17008785163df69e14472329142027d213c6dc121320925e12cd6cd2121c441310b86c420f87707b0f4f36980de3a7b90dc06c8b0d98de410bd68bfe0b82cb440b363a4d0aa079970a51cf7d09a2560209272f6f0908d1c70747bbf30722fe410705ee8906b8cb7d06a8dd9006702f9e061f24d70472962703c4415901eb4e1d00f6f8b1
  | 16, 1 => 0x8c49b59f8c100ff08abea38f8a7f784b86f0c164858902918535391b82210495820887ee81b20c9c812f77eb800fe76d7fff981d7f1a3cd67ee5cd247d9342b37d3e43ab7cb8274b7bac5d087b8cb0087abefe7a79b02c2679624b4b7875f2ea763ea8a2754c576a744e24217373dc536ff21f5b6e2222916e0fd0196e0537ff6d90a7fa6c7e694f69663eb36963165b68f6a10d6444c2d864309db562fc16e662be53af5d6a4d7f5d55a76a5d3a0b9257f1325b57871926547f5c7d53b811c45391831a520dfe02519177145013a10b4e3b34044d307cd34c89b5a14bae42bb48c218e048582296484e9c8f462ac0e2445fb43d42625d9940bb7a093e7c7fe4
  | 16, 2 => 0xeddd87e4e7ec5f6fe7cb0979e77c6fa3e6351371e3641632ddedf47fddd583ecdd80e1d9da6720fed9b19879d552d5f6d4c72d7bd38dfc8cd2f1bb47d2a8fe3bcff5d189cf66eadecf0ac68fcefd34a1cc8aba50cb9f681fc5f88955c58dd2ccc5350de4c427c6d2c1b9d821bf5dba91be848e83bb25ccc8b97a8638b81352e9b7f88bcab5722b78b1584deeb14c6fccae155ff6ad3420e4ac22acf0abb40a28a8e87dfea80e42fda7ff4159a750ec8ba6a5bb42a588be93a5544ee1a3cb0aff9fdb33bd9f930ba99c78f1069c2e2b769a807003991a5b1198228c0a9743500896b6c47a9642085a95c972de92c0feec92a970e6906109a38fd4c0708f0acc5f
  | 16, 3 => 0xfecaea85fcdc2544fb41705ff9bf15c6f51e2246
  | 17, 0 => 0x2a307b5429fe38602958393529541487292a213228cb40ae28899b862837c09327fb552227f4ebf9279e4429263b7bee23e6845222f87dee22971149226b856721e0160a1ef2f6661e1c54bd1c1c158e1b691c30199942f61805a09f17008785163df69e1638e13515c6bb17152a6b3914472329142027d213c6dc121320925e12df865012cd6cd2121c441310b86c420f87707b0f4f36980de3a7b90dc06c8b0d98de410cecfc130bd68bfe0b82cb440b363a4d0aa079970a8a4cd40a51cf7d09a2560209272f6f0908d1c70747bbf30722fe410705ee8906b8cb7d06a8dd9006702f9e061f24d70472962703c4415902a0391701eb4e1d00f6f8b1006ae674
  | 17, 1 => 0x68f6a10d658cd72b6444c2d864309db562fc16e662be53af60cca6d45e110caf5d6a4d7f5d55a76a5d3a0b925bd365b457f1325b5787192656d45419547f5c7d542dbe4153e4521d53b811c45391831a520dfe02519177145013a10b4e3b34044d307cd34c89b5a14bae42bb49706b9e48c218e0485822964854e7d6484e9c8f469b5451462ac0e244dae32d445fb43d444deaa6443acaa042625d9941bab87040bb7a094022a3b93e7c7fe43cac785b3be591243b2324ff3a39d052393bee8f37cab4963726edff36fbcbc2362eb44a31c62ac431add2db315e21ea308322142ed154592e445bd22df90a0c2de3b0072cb61ec22c9b37352b4e17942aae262d
  | 17, 2 => 0x984ad8e598228c0a97435008973d720396b6c47a96b0797c9642085a95c972de94f17e0092c0feec92a970e690c4c16b906109a38fd4c0708f0acc5f8c49b59f8c100ff08abea38f8a7f784b8a6c5eda86f0c164858902918535391b84892a8182210495820887ee81b20c9c812fcf9c812f77eb800fe76d7fff981d7f1a3cd67ee5cd247e9b27be7d9342b37d3e43ab7cb8274b7bd70e467bac5d087b8cb0087b3d455f7abefe7a79b02c2679624b4b7875f2ea77eaadbe763ea8a2754c576a744e24217373dc53713059bc6ff21f5b6fdeed5b6f9514186f081b916e2222916e0fd0196e0537ff6d90a7fa6c7e694f6a65d2376a374d1569663eb36963165b
  | 17, 3 => 0xddd583ecdd80e1d9db0e7c8cda6720feda2786f4d9b19879d8b61b83d552d5f6d4c72d7bd38dfc8cd2f1bb47d2a8fe3bd256603cd1d25a6dd1d1ed4ecff5d189cf66eadecf0ac68fcefd34a1cc8aba50cb9f681fc5f88955c58dd2ccc5350de4c5249d65c427c6d2c1b9d821bfa8c0c0bf5dba91be848e83bb25ccc8b97a8638b81352e9b7f88bcab7c0b4eab5722b78b4cb1d0cb28b13ecb1584deeb14c6fccb0bfb1ebb0aa9eaab0a2ad1aae155ff6ad3420e4ac22acf0abb40a28a8e87dfea80e42fda7ff4159a750ec8ba6a5bb42a588be93a5544ee1a3cb0aff9fdb33bd9f930ba99e2e0d3e9d339cb59ce0feb69c78f1069c2e2b769a807003991a5b11
  | 17, 4 => 0xfecaea85fcdc2544fb41705ffa87b21bf9bf15c6f5d8b60ef51e2246eddd87e4ed831c68e7ec5f6fe7cb0979e77c6fa3e6351371e3641632de2f36a7ddedf47f
  | 18, 0 => 0xecb210a1da8876f48abea38f8545886b7ee5cd2471b40a4d645021d25f1a80d4411b322236fbcbc23118976927ccb24710b86c42
  | 19, 0 => 0xecb210a1da8876f4b7c0b4ea8abea38f8545886b7ee5cd2471b40a4d645021d25f1a80d449706b9e411b322236fbcbc2311897692dbf3c8427ccb24710b86c420862d29c07d5da15
  | 20, 0 => 0x645021d2
  | 21, 0 => 0x645021d2
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xfffffffffafafa00ffffccccffff0000fffffff0ff00ff00ccccccccc0c0c0c0ccccccccccc0ccc0ffffaaaaffff0000ffffffffaaaaaa00fffff8f8ffff0000fff8fff8f0f0f0f0fffffff0fafafaf0fffff0f0fffff0f0fff0fff0fff00000f0f0f0f0f0f0f0f0ffffff00ffffff00ffffffffff00ff00ccccccccccccc0c0aaaaaaaaaaaaaaaafcfcfcfcf0f0f0f0ff00ff00ff00ff00fffffff0ffff0000ffffffff00000000ffaaffaaffaaffaaeeeeeecceeeeeeccfafafaf0fafafaf0fff0fff0fff0fff0fffffffff0f0f0f0ffff0000ffff0000fffffff0f0f0f0f0ff000000ff000000ccccccccccccccccaaaaaaaaaaaaaa00fffffff0fff0f0f0
  | 0, 1 => 0xcccccccccccc0000ccccccccccccccc0ffffff00aaaaaa00fffff0f000000000cccccccc00000000f8f8f8f800000000eeeeeeeeaaaaaaaaff88ff88ff00ff00fafafafafafafafaaaaaaaaaaaaa0000fcfcfcf0f0f0f0f00000000f0f0f0f0f000000000f0f0f0f55555555fafafafa0f0f0f0f0f0f0f0faaaaaaaa050505050000ffff0000ffff55555555aaaaaaaa0000000f0000ffff00ff00ff00ff00ffaaaaaaaa5555555533333333333333335555555555555555000000000000ffff0000000f00ff00fffffffffffafafafaaaaaaaaaaa00aa00aaaaaaaa00000000ffffff00f0f0f000ffffff88ffff0000ffffaaaaffffaaaaffffffffffff0000
  | 0, 2 => 0xffffffffaaaaaaaafffafffafffafffafafafa00fafafa00f8f8f8f0f8f8f8f0ffff8880ffff8880aaaaaaaaaaaaaaa0ffff888800000000444444cc444444ccccccccccccccc8c8555555ff00000000ffccffccff00ff00fff0fff000000000ffffff0000000000fafaf8f8fafaf0f0ff88ff88ff80ff80ffaaffaaff00ff00aa88aa88aa00aa00ffffaaaa00000000ffaaffa0ff00ff00ffaaf0a0ffaaf0a0fffffffffffff0f0ffaaff88ffaaff00ffffffffffffff00eeeeeeeeeaeaeaeaf8f8f8f8f0f0f0f0fffffffffff0fff0ffffffffccccc0c0ffffffaa00000000aaaaaa00aaaaaa00ccccccc8ccccccc8ffffffff88888888ffff8888ffff0000
  | 0, 3 => 0xffffffff88888800ccccc0c0ccccc0c0aaaaaaa0aaaaaaa0ccc0ccc0ccc0ccc0eeeeeeaaaaaaaaaafafafafafafa0000ffffffaaaaaaaaaafafafaf0f0f0f0f0ffffcc88ffff0000fffffffa00000000ffffff88ff00ff00fff0fff0aaa0aaa0ffaaffaaffaa0000fff8fff8ff00ff00fefefefefafafafaff00ff00ff00ff55ccccccccc4c4c4c4ffaaffaa00000000a8a8a8a8a0a0a0a0f8f8f8f8f8f0f8f0ffffffff88888080ffc8ffc8ff00ff00eeeeeeaa00000000ffc8ffc8ffc0ffc0ffffffffffffaaaafafafafa00000000ffffccc0ffff0000fffffff000000000fcfcf8f8f0f0f0f0ff88ff88ff88ff00aaaaaaaaaaaaaafffffffff0fffffff0
  | 0, 4 => 0x70707070f0f0f0f5555555555ff55ff555f555f555f555f00000000555555ff0055005500550055ffff5555ffff55555555505055555050555555ff555555ff00000055ffffffff000000ffffffffff33333333333f333fbbbbbb33bbbbbb330505050505050505000f000f000f000f000000ff000000ffaaaaaaaaeeeeeeee55555555ffffffffaaaaaaaaffffffff00000000aaaaaaaa00000f0f00000f0f000f000fffffffff0000000000ff00ff000077770000ffff1111111155555555ffffffff55555555555555550000000000000000ffffffaa00000000ffffffffaaaaa0a0aaaaa0a00000000055555555ffffffff00000055eeeaeeeaaaaaaaaa
  | 0, 5 => 0x8888888800000000ffaaffaafffffffffffafffaaaaaaaaaffff0000ffff00ffcccc8888cccc0000fffff5f5fffff5f588888888ffffffffccc8ccc8ccc8ccc8ff00ff00ff00aa00ffff555500000000ffff0000ffff0f0fffffffffcc88cc88ffffccccffff8888fcfcf8f8fcfcf8f8aaaaaaaaaaaaa0a07777777700000000cccccccccc00cc0000000f0f00000000fffffcfcfffff0f0fffffffffffafffaaaaaafafaaaaafaf55555f5f55555f5f0505050f0505050f00000000050505055555555555555500aa00aa00aaaaaaaa00000000fafafafaf0f0f0f0f5f5f5f5aaaaaa00ffffffff0000ffff0000ffaa555555555050505055555555555555ff
  | 0, 6 => 0x5555f0f0f0f0fafafafaffff0000ffff5555aaaaaaaaa0a0a0a03333333377777777cc88cc88cc88cc88fffffffff8f8f8f8ffffffff05050505ffffccccffffcc00c8c8c8c8000000003737373737373737000000000c0c0c0caaaaaaaaaaaaffff000500050005000500440044004400440000000f0000000faaa0aaa0aaa0aaa0333f333f333f333ff8f8f8f8f8f8f8f8ffccff88ffccff88ff55ff55ff00ff00ffffeeeeffffaaaaffff0000ffffffff4444444400000000ffffffffffffffaaffffffaaffffffaacccccccc88888888f7f7f7f7f7f7f7f7f0f0f0f0ffffffffccccc0c000000000333333333333ffffffffaaaaf0f0a0a0
  | 0, 7 => 0xfcfcfcfcfcf0fcf0f3f3f3f3ffffffffc8c8c8c8c8c8c8c8ff05ff05ff05ff05ffffffffffaaffaacccc4444cccc4444bbbbbbbbfffffffffffff0f0ffffffffff55ff55ff55ff553377337733773377ffff5555ffffffff333333333f3f3f3fffffff55ffffff55000033330000ffffcccccccccccc88888888888888888888ffffffffaaa0aaa0ffc8ffc8ffc8ffc805050505ffffffff00000000ffffff00ffff3333ffffffff88888888ccccccccaaa0aaa000000000c0c0c0c0cccccccc000c000c000c000cffffff00ffffffff44444444cccccccccc88cc8800000000000000aa000000aa00550055ffffffffaaaa8888aaaa000000000000cccccccc
  | 0, 8 => 0xffffffff00550055f0f0f5f5f0f0f5f58880888088808880fffffafa00000000fafafafaf0f0f0f0fffffafafffffafaaaaaaaffaaaaaaff8888888888880000fffffafafffff0f0050505050f0f0f0fc8c8c8c8c0c0c0c0ffffaaa0ffffaaa0ffccffccffc0ffc0ffff8888ffff8888ffff0000ffffcccccc00cc00ccccccccccccccc0ccccccc05555550055555500000000000a0a0a0a77777777fffffffff0f0f0fff0f0f0ffffffffaaff00ff00fffff8f8fffff8f8ffffffffff88ff88fcfcfcf0fcfcfcf0fffffafaf0f0f0f0fffffffffffffff0ff00ff55ff00ff555555555555005500fff0aaa0fff0aaa000000000ffaaffaaffffffffccc0ccc0
  | 0, 9 => 0xffffffaaffffff000000000000aa00aaffffffff000f000ff0f0f0f0f0f0ffff00000000000000ffffffffffff55ff55ff44ff44ff44ff44ffffffffc8c8c8c8cccccc88cccccc88dddddddd55555555f5f5f5f5f5f5f5f500000a0a00000a0a0000777700007777ccccccccc8c8c8c8fffffffafffffffa0404040404040404f5f5f5f5f0f0f0f0ffff000fffff000fa0a0a0a0aaaaaaaa0000000088888888fcfcfcfcf8f8f8f8fffff0f0aaaaa0a0ffaaffaaffaaff00aaaaaaaaafafafaf444444444444444400000000fffff0f0ffff0000ffffaaaa555555555f5f5f5f0707070707070707aaaaaa0000000000fffffffff5f5f5f50000000077777777
  | 0, 10 => 0xcccccc0000000000cccccccc44444444f4f4f4f4f4f4f4f4f5f5f5f5ffffffff0055005500ff00fffafafafafaf0faf00000000044444444888888008888880000000055000000550000000000000f0fcccccccccccccc00ffffff88ffffff88333333ff333333fff0f0f0f0fcfcfcfcfffafffaff00ff00030303030f0f0f0fffff7777ffff7777ffffffff000000fffafafafaffffffffffffaaaaffffa0a0ffffffff4444444422222222aaaaaaaac4c4c4c4c4c4c4c4000000ff00000000eeeeeeaaeeeeeeaaf5f5f5f500000000eeeeeeeeeeaaeeaaeeeaeeeaeeeaeeeaffffffccffffff000055005500000000ffccffc0ffccffc00000000000cc00cc
  | 0, 11 => 0x555500005555ffffaaaaffffffffcccccc00cccccc00ffff4444ffff4444ff88ff88ff88ff88ffff5555ffff0000cc44cc44cc44cc44cccc8888cccc88887777777777777777ff55ff550000000033333333ffffffffff00ff00ffffffff000000cc000000ccffffffff7777777788888888808080800505050500000000ffffffffcccccc00
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 6, 0, 0 => 0x802003
  | 7, 0, 0 => 0x802003
  | 8, 0, 0 => 0x100408034
  | 9, 0, 0 => 0x100408034
  | 10, 0, 0 => 0x783418020e283c1a130606d4040f0d03408a0202834020450782c0e120828080e15078654040f0601822a0d0103c30065028081e110ba83c0a07088414040f088142ca0207854281150784c241108283c040e068314160a0282410a02038180a015
  | 10, 0, 1 => 0xa021301c4aa020781824145010900a0d0b28081e0711881426020784444a1310834121950103c22200228082a07058054040f038143ea0f01078261d5
  | 11, 0, 0 => 0x68081e180328141a13150ad40a13010b056a050103c22175078140e110828081e11028594040f0987450a0f150140c1d50103c2a1408a8085213060454040f068a008a0f0984822105078081c0d0628081e05138194160a0282410a02038180a015
  | 11, 0, 1 => 0x10540e0b00a8081e070287d41e020f04c3aa0f06830041c5078a826110628141a02188ad40429068300ca0f0684c181b50103c340d0228080a0d0081140a0d0104c60a0f0581c241050684c042f1728080e15078654040f0601822a020784c5a115
  | 11, 0, 2 => 0x283426021728140426038954040f0304828a020781422345078a80a1102280848050685940a0d010c45ca020781c46205098081e111128141a13010ad4040f0683066a050684c542e5098841a090ca8141a02098c94040f0888008a021481422045
  | 12, 0, 0 => 0x4c1e12088087ec000683c0a3c0107180002078900a0d023000000207834180650003c260b0684820c00068081e3c030818000f0684c0a0b1f300004130a8341e1960004c0424028347ac000683c0a131e04181e0b010ec0e15093800040f028543a066000141a02078e80cc000284c16021c8e18000d010dc2a0b1b30001e0b010141a356
  | 12, 0, 1 => 0x2c04210690c10c00000081e0508811400020782c9607093000260b010141e4a6000081e070301492c000283448130112180002078141a1d0330000a020782c8e38600034040f1305440c000103c1a460a88180002078342a0b0a30001a0f1d814264560004c04050691086c000584c1e0d02909800050684c04241730001a130103c82406
  | 12, 0, 2 => 0x14040f0584ca2c000103c2a07088818040b078900e150938002602059400a43600014260a058089ec000103c0a1208811800020783426460630001a1307938041e600008160f0284c9ac00058081e120993180002098541a0b00b0000a0207834161760003c0a0b0681c20c000104c1e050687d80013010141a010cb000040b078141a166
  | 12, 0, 3 => 0x2c040f0684cb6c000103c2607060458000509808720d12b000040d09814165a60002c0a0d0782410c000103c1a0c058198000d098081e591030001613028341e5860004c040f0d034a6c00068082626028d98000d0983c0a0b2bb0002602028341e566000081e130881446c000283c04550995180013010141a5300b0001a0b010141e526
  | 12, 0, 4 => 0x4c040f2984440c000103c0a13320458000d0283c160231b000040f0282c220460002c04212184c0ec00098081e0b0298980013010141a0b30b000040f0998022206000081e131e07440c000684cbe02121018000b0103cbc120ab0001602078541a5d6000081e150304822c00058081e0506971800000103c261d10283c1602070541a127
  | 12, 0, 5 => 0x14040f05834d8c000283c040e038458000d0103c0a1335b00026022f8141a01600014260f05808d4c000283426022f8ad80005078081c0d2a30002605068081e69600014160f09808d0c00098081e670904580002028341e080cb0000a0d0580872476000141a0f330081cc00058080e150790d800020784c22050a30001e0b0103426656
  | 12, 0, 6 => 0x140426120340ec00028081e13059c980002078540e0b24b0000a0d09890047160003c043b0684c18c0009808480506865800020781c160511b000040f0987416206000081e05300440cc000103c0a3c0e81980013010141e0b3830000a0d0784c166f600014260d3700872c00028346e0b011b5800130103c22051eb000040f0283492046
  | 12, 0, 7 => 0x81e0d029900cc00098341e0b011dd8000b098841a4304b0000a0d0103c824760004c043b0681402c000104c1e0d029d9800130103c0a0b3ab0001e0d0986c0a20600014040f099d022c000103c264609081800130103c240b39b00026020782c704060002c26020508486c000284c1a50010e58040b079402615093800040f0984816146
  | 12, 0, 8 => 0x141a133300872c00058086e0d029f5800050781c22020e300026021083486196000141e0b2a84cf8c000982c0405069ed80002098181a0500b000040f0284426046000081e050894c08c00068081e15059e9800050101c0c0f12b0001a02078682a0660004c042402834f2c0002808be1303895800020583c0a0d3c3000040f068180a146
  | 12, 0, 9 => 0x28346e2401039800020784c1a1d1030000a0f058381a7c60004c040d0781502c000282c040d09a01800130103c0a0d3fb000260f01078241160004c0a0d0782432c000102c4805068218000b0781c24023f30000a0d2f80848476
  | 13, 0, 0 => 0x283426240122181a0f0284c7810602834043143a1982602148141a1960103c0a150e81981a021784c4c24602834260241091826020683c0a85602834040f1d0198040f420141a04605834543702a0d80a130580872386068086e15058d981602160dc0a8360284c04820689581e0b010141a356
  | 13, 0, 1 => 0x28342602120b981a130103c824060983c2411010fd81a0f028f0041c60103c4805068118040f42014261d6000081e0d0601941e130583424106068081e3c0308180a0f15034a8066078342605058f981a0214814780660104c2a0d0786582602120141a3d602834522a18a1180a02148c458846
  | 13, 0, 2 => 0x68081e260a8818040f069182a2060284c542c2f8918260207814a68a60103c1a150585180a0f1501c0c1160683c76050991581a131517c0a366028b0040f0591d826021617c0a3660584c54210690d826020283488436010a41a130583180a0d18890043960684c040f05a2581613078340a426
  | 13, 0, 3 => 0x81e05088114040f0592c0e126028342602058b98260b010141e4a60103c0e060292581a0f150c45e8460683d08130284180a0d1204c04486028340431472358040f028343a0660103c622f16211826021484840116068081e8c0308180a020782c8e386068081e151988180a020784d16116
  | 13, 0, 4 => 0x103c0a12088118040f1604c782060103c1a132303181a1307938041e60283404131323d8040b07814264d6058081e1209931804130a8341601602834268d0124180a0207834161760283404312fa3d81e05058340e1060104c1e050687d8260202834021960102c1e0506859816021083486086
  | 13, 0, 5 => 0x283c04550995181a020781478336098080a0d298058040f160540c20606808625f028d981602188841a436058081e920a84981a1314808164060682c04050794980a020782c265160103c2a07088818260207a44222060980816500290d80a020784ca88a60284c140b0113d81a0f1504c78206
  | 13, 0, 6 => 0x103c1a0c0581980a0d1504c4c2460684c040f2c88180a0f0684c169560584c0a0d0796182602078681a5360584c0a0d07a5181a02098980a3660103c1a13058b581a13078141657602834260243a198160d0124c0a836098080a0d079598040f098440a2360283454312f89180a02188b0be246
  | 13, 0, 7 => 0x103c2660088818040f098f03a2060684cbe021210182602078152c116058081e5e0905581602078541a5d60103c2a060904581602078141a5c6000081e130e8814160207834265b60103c26070604580a13010e41a2560103426050596981a02420dc0a836058141a0f0482180a0d098081e2e6
  | 13, 0, 8 => 0x283426022fa3d81e0b0103426656098081e53088818262a028341e1960103c0a133204581a050782c04636098085205298458040f0282c2204602835080f0111d82602420841a4360584c042106a6180a0d098091c8d60580842430981d826020683c0a976098081e0b02989826020283416616
  | 13, 0, 9 => 0x584c522a178b1826020799c24116010141a0f0406580a0207835160660283416021c91d81e2a0684c160c605814043706a7580a0d07998040e6058080e150790d816021481c2a1260103c26110285182602028341e9c609808520d02911816130126c0a43605834049a09a658040f1601478066
  | 13, 0, 10 => 0x28081e0b069b180a0f010380e116068081e05099ad80a021484ca811609808be05068058260f15048222060684c042f4109180a0d0103c169f60284c1e0b011a981a02078540c2860284c045f06a7980a0d09808be2b60283c040e0695181602148141a086098141a02079a580a0b0784c04686
  | 13, 0, 11 => 0x103c0e0b0288d8040f09874162060103c0a600881980431028341e1960103c0a3c0e819826020283c16706028341e13059bd826020283416a06098a80a0d0580580a13069b804396098bc040f058e1816020781c2a916028346e0b011b582602078440a3d60103c0a0d24811804290283416046
  | 13, 0, 12 => 0x2834260247a098040f0991824206098081e12059cd826020782c704060584c040a1090d80a1306940043960103c2612058518160d148a8622f6068a40a130584181602148c4582f6028084c240681d80a020784c167260103c2a070592580a0d098900471607808760d0983182602120141a196
  | 13, 0, 13 => 0x2834048709a8580a0d09809042b6098341e0b011dd81e2f0684c161b60584c420d2182582602078485011602834040f2091d80a0d098091e2e6010c40a0d05805826021d8340a016000141a13010ad40413078340a766098081e05059d581e0d0986c0a2060103c62120888180a020784ce8116
  | 13, 0, 14 => 0x68081e1a0a8198160f1501c2a1260684c5e24010e58262a0283c1a446068c4040f0590180a0d098090e8e6098084805069e580a022f84c0e2560102c1e05069e18040f068180a14602834262a4109181a13148a85e8460983c54052984582602148bc588460684c042f43a198040f06814c8066
  | 13, 0, 15 => 0x684c042f2fa3d8260210834861960283c1655099f18260b010141a7b6028342602120ad80413030340a0160103c0a11098118040f02844a6046098080a0d07a8d80a0d09808be2e60684c042f4723581a0207854167a6058a80a0d07821826020683c16a2609809080d0280580a02038181e256
  | 13, 1, 0 => 0x28342666010e580a0d098a4166f6058086e0d029f580a0d010c504246028342602058ad8040f18814a6116098080a0d05a9d80a13012381aa660283c0e110107181a134203c0440602834048e09a958040f02834163460280852070304580a0d0104d482460283452020591d81e2a0283416046
  | 13, 1, 1 => 0x58080a0d07aa5826020683c0a8160282c040d09a0180a0d098091a866098081e05069fd8260f010782411602834262a43a19826050683c121960102c4805068218160f03848047e6028340413540918160f150c45e2c602834be021211d82602160bcbe246010c40a0f0691180a0d09a3c04396
  | 13, 1, 2 => 0x2834262a2fa3d80484028341e08602834262a472358260f150bc58846028346e24010398040f4201c2a126028342602078ad8040f098343a2060283c160e069f1800050684c042e5
  | 14, 0, 0 => 0x34260b078080ab370002c1a050780826b270003404050982c1eb1700014260207a181a117000141a130117c162470102c1e240681c0a158000141a130103c16b0700000260207814a61160004c1e050902c04af70684c1605078d8043f800034040f0284c16ae7000341e0b0104c0aad70003404130782c0a7a70001404130783416ac70002c1a020284c1eab70002c1a020284c1eaa7
  | 14, 0, 1 => 0xa130103c16386000341e021d84c2a2070002c1a13012681e2170000016020781c2a1260002c1a020784c0aba70000026020683c0a44600034260202884be247000141a13058081eb9700034260b0780848407000342602078e40a2070002c0a130783404b870004c04050782cceb770003426020781416b6700014260b010ec1e38700034040f0584c0ab5700014260d0780816b47
  | 14, 0, 2 => 0x141e0b06844261b7000141a130102c1e8f70004c04050683c861970003404050782c26c070004c04050682c1e797000141a02098dc4c247000001602028341e086000081e050a81c161170001426020782d7e38700034260f1082c041e70001426020583c1abe700014040d0982c1ebd70004c040f02848a61170004c040f058340abc700034260b0781404bb7000141a020782c26477
  | 14, 0, 3 => 0x3426020782c0a407000141a130780816c87000000a020784ca81160004c040d0781416c7700014260d0502c043970004c040d078158c4470002c04130a8341e437000141a130789004c570002c0a0d0103c26c47000141a0207b0c16067000341e0b0101426c2700034040f09854782070004c0405068481e447000340413030141e36700034260f0581404c1700014040f0684c168b7
  | 14, 0, 4 => 0x34260207814165970002c0a020983c1ad270002c0a130683c04d1700034040f1b854162070002c040f0684c0ad070002c0a021b8341ecf70002c0a0f0684c04ce7000141a0207b3416067000342602079040a2070002c2605078081acc70001426020782c1acb70002c040f069780a15700000040f02834160460003426050782c04ca700034260207b2416207000081e050a8181a117
  | 14, 0, 5 => 0x141a020583c26de7000141a130117c1e2470003426020583c0add7000141a022f82c26dc7000142602058341e9e7000141a130583c04db70002c260f0284804da7000141a020784c16d97000141a020983c16d870004c1e0b068080ad77000141a130782c04d670002c0a0d0983c04d57000141a0f0584c04d470001426022f8341e257000342602058141ed370002c0405068481e087
  | 14, 0, 6 => 0x81e05099801611700014260d0782c04e47000081e050982c781d7000341e021d814263c70002c2602028341ee370001426020683c16e2700034260b010141ee17000141a1307b80163b7000141a020583c26a470002c040f1b81c0a127000141e02098381a117000081e050682c240470004c04050682c1e0170002c1e1302848047c70003426020283c16df700000040f0284c161d6
  | 14, 0, 7 => 0x81e0b098141a237000141a020983c16ed70004c040f058141aec700034260f058080aeb70001426022f834485070004c040f0294c16117000001a0f0284c16106000141a130583c04ea700014040b0783426e97000141a0f0584c04e870002c0a0f0684c04e770004c040f058340ae670004c04050799c1a117000341e13010700a2070004c040b079400a127000141a130583c04e57
  | 14, 0, 8 => 0x141a020983c16a87000141a13120087639700034040f0584c0af870002c0a0207bdc26077000081e130a834164970002c0a130683c04f67000141e0b01154260770003426020583c0af57000141a0f0584c04f470002c2602078141af370004c040d078141644700034260f058080af270003426050782c04f17000141a020782de047700014040d0983c16ef70002c0a13078081aee7
  | 14, 0, 9 => 0x3404131b82c0a367000000a0d0989004396000141a130123416247000141a0f0580826fe7000081e0d0982c0e0c70004c040507834424470002c0a0f0681c04fd70002c0a020983c1afc70001426020683df66e70002c1a02078142699700034040f02854780670004c040f2f8440a1270002c1a130781404fa7000141a1301238165f7000141a02098dcbe247000141a13058081ef97
  | 14, 0, 10 => 0x3404050782c27067000081e0d098141705700014040f09950161170002c0a021b8340ecf70002c040d098141e7d70782c043b0981c0a1280002c26020283c1b0470001426020782c1b0370002c04050783427027000141a13012181e247000142602058341f017000141e0d09808170070004c040f02834169670001426021d8341e257000081e15058181a127000141e0b0680826ff7
  | 14, 0, 11 => 0x4c04050682c920170002c1e0d09814050f70002c2602078141b0e7000141a020584c1f0d7000141a130103c170c7000341e0b098180a1070002c040f02834270b70004c04050782c1b0a70002c040f108482607700014045f12034260770002c1a020784c0b097000081e0d09814166470004c040f028349253700014260207834170870002c1e050680827077000142602069b81e5f7
  | 14, 0, 12 => 0x2c1a0207c482615700034260207c481620700014040f120181a077000340413078980a207000081e0d099180a2070004c040d0782c0a73700034260f058080b11700014260f058340510700000160d010dc0a8360102c1e0d28014261580003426022f8900a207000081e0d0982c0a147000141a0f1b82c040e70983c48021d8141a128000141a130580872bf7000141a130103c16867
  | 14, 0, 13 => 0x34041307814171c700014040b07c6c1a077000000a0207834a80660001404130382c1e25700034040b07868261570002c041307c681a1270002c2602028341f1970003426020782c0b18700034040b0784c0b177000141a020583c27167000141e0b1d834267c70004c040f0599c1a127000141a0b0784c051570002c040d0983c0b147000141e0b098081b1370004c040b028801a017
  | 14, 0, 14 => 0x141a13058081e887000141a021217c26267000000a020781c0c116000000a0d0103c16476000001a130117c0a3660001426020683c171f7000001613010841a436000141e0b010381a077000081e13059180a1270002c1a020283c271e70004c1e021d8440a127000141a130102c1e827000141a131b890043b70001426022f83c1a5070002c0a0207834271d7000141a0b010ec1e477
  | 14, 0, 15 => 0x2c2602108342443700014260d079b8043b7000081e13038440a207000081e0d02980160670002c2602028358c437000141a130102c1e8d7000141a13010a4be2470102c1e240981c0a1280004c040b078141b2270002c04050683c86087000141a0f12008260e7000141a020782d7e477000141a020784c172170004c040b078141a3d7000141a130121c1e5f7000141a130103c17207
  | 14, 1, 0 => 0x141a0b07808272b700034040b07814272a700014040f0684c8c5470004c040b0283c1b297000141a020584c1f2870002c0a0207b341a077000141a0b098081e4870002c0a0d09c9c1ef0700034040f058142726700034260f013140a207000141a020983c4c667000141a130117c488f70003426020583c0b257000141a020584c1f247000141a131202c043970002c0a0d0103c27237
  | 14, 1, 1 => 0x2c0413078340b317000081e13030440a12700014260f06940043b70001426021217c1afb70002c26020503c421270002c0a0d0983c053070004c040b120141a437000341e050982c04107000140437058901a0770782c0413070141a128000141a020782c272f70002c040f0684c0b2e7000141a020584c1f2d70004c040f2f8141a497000141a130102d1c8d7000141a130583c052c7
  | 14, 1, 2 => 0xa0d0104c4c24600014040f0695016067000141a13058081e907000141a13013c0be2470002c260d0781405377000141a130782c053670002c0a0d014d41e377000141a1307a1c043b70002c1a020284c1f347000141a130103d0e8670002c1a130103c0b337000141a0b0780848477000141a130782c05327000141a130103c82bf70002c0413078141a5d7000141a131217c04c57
  | 14, 1, 3 => 0x4c040b078141b3f7000142602058341f3e70004c040f108481611700014040f0684c173d700034040f05814273c7000081e1303848162070004c040f02834173b70002c2602028341e9870001426022f8342225700014040f03818161170003426022f82c0a36700014260207834173a700014040d079b826067000141a13120081e3970002c0a13078081b397000141a130780817387
  | 14, 1, 4 => 0x141a020784c163a7000141a020784c174670002c1a020284e34837000002602028341e19600014260b068081f4570004c1e021d8340a4970002c0a0d098081f4470002c04050683c260870004c1e0b010141b4370001426020683c17427000141a02099981e5f7000141a0207904260670003426020782de04070002c1e05098081b4170002c1e0d03814047e700014260f0583405407
  | 14, 1, 5 => 0x4c0405068481e197000141a020583c274d700034040b0983c0b4c700014040f2f84c0e117000141a0207a1c26067000141a021204c0c267000141a1307808174b7000141a13058081f4a7000081e050682c26047000081e050682ca604700014040f06940260670002c0a0d0784c054970004c040f0283417487000141a13011041e2470004c1e02028781a1170002c2605068081f477
  | 14, 1, 6 => 0x81e050982c1a1d7000000a0d09808be246000141a0f1204c041c70001404130782c1b517000141a131b82c04397000141a0f0580827507000141a130102c1e8e70002c1a130103c0b4f7000141a132f890043b70004c040f02834174e700000260207848222060002c2602108341e437000141e0d0382c041c70004c1e0b011540a127000141e0d0982c0e1b7000141a020782c26a17
  | 14, 1, 7 => 0x34040f0284c175670004c045f120141a127000341e050982c961070004c1e050682c05557000141a1307998043b7000081e13030340a497000141a130117d042470782c043b0681c0a1580002c2602078141b547000141a130103c16877000141a0209898162470002c260f0283405537000141a132f80848bf700000260202834160160002c040f1b8340a607000141a0f0580827527
  | 14, 1, 8 => 0x2c0a0d07808275d7000141a022f89026067000141a130782c04717000141a020583c275c70001426020583c1b5b700014040b0683c275a7000141a130583c055970004c04050683c16197000141a022f84c491b7000141a1301210be247000141a0205a38263770002c2602078141b5870002c26020683c0b5770004c1e05010fc1a1170004c04050682c240170002c260207c481a127
  | 14, 1, 9 => 0x141a130103c17637000141a020782c27627000141a02098981e247000141a020584c4cdc7000141a020983c17617000141a0b0104c1e6d70004c1e0506808176070002c26050683c860970004c040f120141a5370004c1e0b010141b5f7000142602058341ea6700014260205835f625700014040f058981a077000081e050592c1a077000141a130782c055e7000141a020584c1ea57
  | 14, 1, 10 => 0x2c260f02834056470004c040f0904416207
  | 15, 0, 0 => 0x5834262a028a534e0d0103c0a1305ab9c0a130103c168ab2b8141a0207a3c260670584c042c028a534e0506808520b09b71c1a0f05808260556b83404130782c0a7a702808260f0682d58e050684c1e2a05a19c1a13010a40a8464b82c1a020284c1eab705814581307809fae05098081e2c05a19c160d01014260f553814040f4203426547
  | 15, 0, 1 => 0x2834262a07a111ae050684c520b010e5c0a130103d0c0d08b8141a130117c16247098081e2f06a12cae0509808580f42235c0a0d098081e0b5838141a13010a5088e7000342602148bd08c0d0983c5e0b01599c00130103c0a5308b0341e3105814043f70684c040f4232440e1307814240b012bdc160d178081e1366b84c1e2f0583404af7
  | 15, 0, 2 => 0x5814260f0680970e0d09808528602881c26020283c16675bb83426020781416b670283404131482e8ce050982c043b078e1c16020783524050ab82c0a131600853277028081e840981c22e0d0103c161302ad5c0a130683c040b5a3834260b078080ab37058340a0f0104d64e0d01014260b07ac5c00050684c048212302c0a13078a81af77
  | 15, 0, 3 => 0x683c54050982c78e050683c6284010edc0a0d09809082943b8081e2c0284c163c70284c58020782d7ee0b02834262901525c000b0103c0e150930342629010ec0a20705834040f0981574e00098081a0f0291180a13010a4160db2b834260202884be24702834260b0103d72e0509808520d059b9c1a130583c04242038342602078e40a207
  | 15, 0, 4 => 0x98081e050914c22e130103c160d02af1c1a02148c416051038141a0207a1026de7028342684078098ae0d010bc263705891c1a130583c0a025db8141a020782c264770001426020782c70c0d0780876130a881c0a0d078a9081303381426024203c1afb70583454310283c42e0b0684c049a07885c0a02078b1081303382c0431160141e217
  | 15, 0, 5 => 0x284c040f05afc70e0509808588407891c0a0d09808520ba5b834260f1082c041e70002c260f150bc58c05068085284098ddc0a024204c1e0d2f381426020583c1abe7028081a130583d7ae050684c1e84700edc0a0d098a8160f41382c0a131483404da70684c04840283c6ce130103c0a9105845c0a13010b0160f41384c040f06d940a207
  | 15, 0, 6 => 0x28081e0d0982d16e050782c1a110986dc0a0d09808160f47b84c04050683c86197068080a0f0584d80e13010141a0b079e5c0a0d0102c262950b814260207a081a117068085e0b0983db8e0506808263713091c000b010141a0f0430081e050a81c161170284c1e2c01211c0e05078a81a0705819c0a0d098a9080f1238141a0214a1c26067
  | 15, 0, 7 => 0x283426290102c82e0b098a81e2106849c1a0f058080a13613834040f0985478207098080a0d0903c88e050983c043b06a29c1613010a40a0d21b8141a130103d1a5f70581404291b8340ee0d098bc1602078e5c1613150141e0d6338340413030141e3670684c042f07a111ce0d0983c160501305c1a13010bc162943382c0a290684c047c7
  | 15, 0, 8 => 0x58341e2a0284d18e13010341e0563111c1a13010a4160514382c04130a8341e4370584c040f148bc58e0b0103c580509a31c16021484c2a0d0938141a130789004c5709808520d0902c40e05068a81e2409819c1605068081e136238081e2c028541606702834040f6182c0ce05010b01e2409819c1a13148bc16021db8141a3107890043b7
  | 15, 0, 9 => 0x68081e130a82c50e0b098b00a0f015a5c0a0d0983d08027538081e050a8181a1170684c040f0581480e050684c1e0205b21c00050103c265408b014040f1882c1a8a705814262c0103ed0e050683c2684013a1c0a1301034520bb3b84c040f06a100ae67098081a0f0282d8ee050684c04840797dc160d0983c522a17b814260d0502c04397
  | 15, 0, 10 => 0x58141e0d098099ce05068081ecd05819c1a130103c8205103814040f1604d08c370684c1e84028087ee0b0284c522a06829c16130283c040d66384c040f1782c1b6570284c040f0583596e0509808580b07a35c2602178341e0b37382c040f069780a157028342602058a51ce000103c0a0d0581181a130283c1602653834260207b2416207
  | 15, 0, 11 => 0x684c040b0283da6e05010b0160f09c6dc160202834240f043834260207814165970284c042905834a0e0b068085e1307a4dc16050104c1e0d69382c0a130683c04d1705814542c0983c6ee0d0103c6e1505881c160207834260568382c0a021b8341ecf7098081e0506a11d8e02078c5080506849c0a0d078a8268461b8141a131502c1e8d7
  | 15, 0, 12 => 0x684c040b14816d6e05068081e3105a19c16130781424026d38141a020784c16d970280852840684c0ee00058141a29150c580a0d0104c1e0b6c3834260207a380a2070983c160d01015aee00058140429188b181605098345202b538141a130782c04d67058141a1307809aae050683c161301351c0a130117c1a0f12b8141a2a0583c271b7
  | 15, 0, 13 => 0x2834043107a111ae0d098a9080507885c2602162100a0f10b834040f09a100af870283c620b01034aae0b068081e2f09cd5c0a0f1602c04130738141a130102c5287705814262916009e0e050684c045f07891c1a130102c1e056eb8141a022f82c26dc70284c040b0683d3ce050684c160f0136dc160d010c40a294d3834042f4204c1e377
  | 15, 0, 14 => 0x2834260f7002c76e0506808160f09a91c1602078dc0e050938141e02098381a117058085e0f1b8340ee02078141a0b09011c260202834160f00b82c1e1302848047c70684c04294201440e0d098080a0f05b7dc160f1783426023e382c0a02078c41af77000081e050982c3ac050684c04844717dc0a0d0102c1e136f3814262a058341e257
  | 15, 0, 15 => 0x103c0a133002c22e0b0103c261506a45c0a130683c16027238081e050982c781d70284c1e2c05809c0e0d078087605098f1c1605068c4042993b8141a13148a8165f70584c04050683dc6e050684c048446891c0a13010a4580b2fb82c2602148141a9170284c040d0782dc4e05012101a1307b3dc1a13058080a0f70b834262f0103c16417
  | 15, 1, 0 => 0x2834260b07809cae0d098a81e5f02881c1a13150141e0b33b84c042c0797c0a2070980858050782ccee0506808263705a3dc0a1307809c00d08b81426020683d090170584c542f0683c14e05068c4040f05afdc1a13010bc160f47382c1a0214814268370680852130301440e0509808525f06845c1602148340e050ab8141a290584c041c7
  | 15, 1, 1 => 0x341e050982c20c050684c160f013a9c0a13148a8160d08b814040b0783426e970002c040f188bc58c050683c1613013a1c160507834260273b8141a021882c1e827098081e0b06815cce13010141e6706845c1a0f09808380510382c1a2a0983c0b1a709808160f2801424e0b010b0260f02c69c000d098085e5f12304c042f0583c1a507
  | 15, 1, 2 => 0x283404130782ddae050684c048205891c26020782c0a0d76382c1e2a1601426157028341e2a0584d86e13078a8580b02881c0a0d078c40484703834260f058080aeb7028081e2c0584d86e0207a10260702849c0a130117c1a242838342602148bc168470283404314203c48e130103c0a5305845c040f17a101a1303b800160d078a8622f6
  | 15, 1, 3 => 0x141a13148a908c0d010a45e0b09819c1a130782c04057938000a0d098090e866028081e130303514e0b010c41e2106849c260f15014400d08b83426050782c04f17028081e136183422e05068081e0b7811dc1602188141e0d633814040d0983c16ef705814260f01035dce0d098081e2f05a1dc040f0584c0a0d11b82c262c178081ef07
  | 15, 1, 4 => 0x684c0484028a534e0b02834620207da1c1605098341e027b38141e0b011542607702835081307809fae050684c040f42219c1a130102c1e057ab834262a1782c1e5f709808582f0583cbee050683c1613013d1c16130103c0a0d79b82c1a02078a4622f70980852050682c92e050983c540d42595c26020683c0a0b2238141a1307a34043b7
  | 15, 1, 5 => 0x2834260b0103df2e0506808620b07a35c1a0f1782c26020e38141a13058a4055e70284c1e8401034aae0b02808523106829c1a1307809080588b8141a020983c16a870284c1e0d4200a20e0b068c40a0f015a5c0a0d09890043b1cb834040f0584c0af87058141a021484ebae0b028081ef70981dc040f098541a0b24b814260f015981a117
  | 15, 1, 6 => 0x141a131200872c050684c048d05891c0a0d0782c04137f38081e0d0982c0e0c7098080a0f0688488e0b0283c1a07013f5c16050104c1e0d7e381426020683df66e705834040f0284d32e0d0103c0a151e019c0a130103d080d7bb84c040f2f8440a12705834260f02809f4e0d09808522f05891c0a0d098091c0b2fb8141a02098dcbe247
  | 15, 1, 7 => 0x58080a0f0684e04e050684d080f012fdc0a0d098090c0f1238142602058341f017058141a2918809e0e0b010a41a1302981c0a0f0684c040b80384c1e2a0284816117098081e050682d2ce0b0103c268c06849c0a0d1504c6e0b12381426021d8341e2570103c2a0b0303424e050782c1a0209bfdc0a0d09a10042993b83404131b82c0a367
  | 15, 1, 8 => 0x283404291882cbee050684c040f42209c0a020784ca80b08b8141a2a0584c1edc705814260207a6deee0b0684c042902db5c160d0103c6e0546382c0a021b8340ecf7058081a130283cfae0b028c4040f06db1c0a021882c1a0f12b8340431420141e217028081e134902c22e0b098080a0f06c11c0a0d09808528447b81426020782c1b037
  | 15, 1, 9 => 0x103c1a130282cc8e130103c0a0d2494dc0a0d078c4160270384c042902834165370284c040db283cbee05098081e0d05c21c160f02834041383b8142602069b81e5f7028081e84030340ee0d010141e0b09c19c0a0d098a81e844738141a131502c5286700034260f150bd08c0002834260247235800130103c582f4230081e0d0981417057
  | 15, 1, 10 => 0x584c040f028361ce0506808161307c35c00050684c045f47b0141a021484c1626709809080f1083424e050684c040f05c31c0a0214834260b2338341e0b098180a10706808620f2f81440e0d010c40a0f0599dc2602420341e0563382c040f02834270b7098080a0f0583614e0b0103c42120981dc0a022f8901a1303b82c1a020784c0b097
  | 15, 1, 11 => 0x583426290101624e0005834043702a0d80a0d09a10040fb4383426022f8900a2070103c1a130581428e050683c6e0b01039c0a0d0982c04395fb8141a130103c168670684c040f148bd08e0d0103d080509a31c260202834164900b8141a021482c263370284c1e2a05836cae05098a81a0f059b9c260f16008760510382c1e0d09814050f7
  | 15, 1, 12 => 0x5834040f8904c2ae0d098081f1205881c0a02078900c0d03b8141a130103d088d70683c54310581440e0d0104c1e2602881c0a13010a5080d0538081e311602c0a2070103c1a132301440e13010341e0b029cdc1a13420141e02b4b834260f058080b1170583404131481574e0b02834541307a4dc0a130782c1a028838141a13012081e247
  | 15, 1, 13 => 0x283c163b0684cf8e130103c166706849c0a0d012101e138db8081e31068440a2070283454840983c6ee050682c1e1301455c16020684c1e058a38342629058080a1e70283c16130103626e0d0103c263302881c16130103d360509384c040b028801a01705834622f0103de0e0506808273505a19c160d09808529a10b82c2602178341e9b7
  | 15, 1, 14 => 0x280826070583c4ae0d0102c1e1a09855c0a0d010a4260b33383404311782c1e5f705808260f8d03424e05068081e8d09819c0a02078c41a84b2b82c2602028341f1970684c040f0581630e0002834042918a1181a020583c26058bb8141a0f1882c05667058141a0f1504e6ae0506808160f09c59c1a130103cbe05143834260207a100b257
  | 15, 1, 15 => 0x283416021d83c8ee0d0104c1e0505c71c2602078b0160514383426021797c162470581404290684d24e050684c1e0bb3381c0a0d07a10041307384c1e2c1782c043b702808160f8d8340ee050684c040b14a3dc0a0d098a5080278382c262a028341e43705814540f1b8340ee0d0103c0a1342499c1613148a80a0d0938000a0207834a8066
  | 15, 2, 0 => 0x28342602472111ae05010a41a1305951c0a0d0983d08029638081e13059180a1270583404050784e3ce1307808761102849c1a021784c1e0b1338141a130102c1e82702834260f46809c0e02078bc1a1305919c0a0d098dc48021db834260f1502c0a2870284c045f07834a0e0b028081e0d09c75c0a13420081e0db6382c1e2a098541a127
  | 15, 2, 1 => 0x2834260b0103d10e0506808485f09899c00050103c0e0608b02c1e3102834056e7000141a020782c8ec000684c045f028d980a13010341e0b8fb8141a13010a416c870283404134203e5ae0d0103c5e0b098cdc000b09808420d21b0141e0b010381a0770283426024203c48e050684c540b07a39c260207814500d08b8141a13010a5085f7
  | 15, 2, 2 => 0x2834040f4684d86e130102c1e0506c89c0a021484c0e0b08b82c04050683c860870283426291502d08e050683c480209839c0a0d0103c16bf23b8141e2a420342607702834040f0982e42e050684c048705a19c00050684c545f123014262a0583c1a50709808160f028347ae02078c40a1205845c0a0d098090e0f2fb8141a130103c17207
  | 15, 2, 3 => 0x2834260205a091ce0d0983c548402881c160d010bc26299ab8141a291882c043b7098081e2c4201440e050684c040b07a35c1a021784c1e0b3338141a13010a4be247058141a0207a4e6ae05068c41602078e5c0a0d0102d0c131bb8141a021883d088e7028340431058a50ce00068081e3117a118160d0983c5e0293b8141a13078a816877
  | 15, 2, 4 => 0x283426240580872e0b02834040f09c8dc1613078a80a0d48b82c0a0d078a454317028342629058098ae0b09808420d0910dc1a13010bc160f47b834262f420081ef070284c1e0db280876e05098341e6e010edc040f0981c22051038141a13013801e2470103c1a053002c0ce05068a4540b09819c0a13010a41a0b7db82c2602028358c437
  | 15, 2, 5 => 0x583454050983d06e0d078a8260602881c160216014260f41b8141a13148a8162470103c58130301440e0b078a81a0702855c1a0f1880876051038141a020983c4c667028081e3105836cae05010c41a0f059b9c1605010a4260d2f38141a840103c26cd70283426022f8911ee0d09808160f02c95c1a13010a416051b38141a020584c1f247
  | 15, 2, 6 => 0x2834260b0780a58e130103c582f05a11c0a0d0583c041395b8141a0209a4c1624706808160f0284e54e050103c1a1323151c0a0d0104d860f12384c040b0283c1b29702834040b0983e50e0b028081ecd0681dc0a0d0584c040f24382c0a0d09c9c1ef07068081e0b0284e4ce050684c048407a41c1a13078098a05103834260217a101e5f7
  | 15, 2, 7 => 0x283462020782c82e0506808273505891c1a13010bcbe0f12382c0431028341e4370580852310283424e130103d081102849c1a131482c0a021fb8141a1307890056670983d08050680adce05068090824098ddc0a0d0102c260f96b8081e2f0981c16117098081e5f0283492e050684c04290597dc1a13078a85e0b4238141a130102d1c8d7
  | 15, 2, 8 => 0x284c04242f835f6e0506809081307b71c1613010281e2109382c0a0d0983c053070980816240283486e0d07814260b01041c0a021b82c480d03b84c1e2a028341649702834040f0584e5ee0d098bc160f01315c16020783426059738341e2a1782c260670103c582f0584c0ce050684c045f05a3dc1a0f188bc16021db83426021782c52877
  | 15, 2, 9 => 0x2834160f010908ee0b0280852f70981dc0a0d09a10040f1cb8141a130782c053270684c542f0583c48e050684c048414a19c0a0d098081e415fb84c042c1782c1e24705808260f02834bae0b06808522f098ddc0a0d010c4160f47382c2602028a41af370283426242f8098ae0b0104c1e0d02cc5c040f098182205093814260f06940043b7
  | 15, 2, 10 => 0x283426027817c48e0506808523105a11c16130683c0a029bb814040f06a4816067058340405098a532e050684c1e0b014d9c16050680a6a0f1bb8141a1307a1c043b702834260f148a908e0b068080a1307cd1c000506808625f12301404310583c1a50702834260207a1d0ce0b0684c040f02ccdc1613010a4580510b8141a1314a10043b7
  | 15, 2, 11 => 0x284c040b068a606e0d0103c628402881c0a0d0980852861238141a024204c1e93705814260f0103672e050684c1e0205ce1c0005068082626123014040f069501606702834260b0103d20e0b0284c540d07a6dc0a0d0103c620b43b82c1e2a0684c0a60702834040f058cd86e0509809080d079b9c00050684c042942304c040f0684816287
  | 15, 2, 12 => 0x284c045f068444ae050103c0e0605845c0a0d0103d08139ab8141a0207a10274d702834260214a1104e0d09808be0b028d9c260f150141a0b29b82c0a0207a4c1a0770283454310583cbee05098081e0d05ce9c1602078c40a0d48b814040f06d94260670283426291200876e05010341e6e09819c0a0d09890040f1cb8141a130102d0e247
  | 15, 2, 13 => 0x68081e0b0284e78e050684d080207905c0a0d1504c1e0b1338141e2a0684c164670980908050683c86e020784c0e1205881c0a1307809c00db2b8140484078dc1a0770980852840283424e130103c0a0d05cedc1613010141a0f4c38141e840684c047c702834260207a090ee050684c545f05891c0a0d010a4620b12382c04291783426077
  | 15, 2, 14 => 0x583c1a0702808fce0b028345213013f5c0a0d098081e844738141a130102c52867068081e311782d08e0b098080a0d14c39c1613160081e05893814260f058340540709808160f028367ee0b098081e2c02a69c0a0d098091c0f46b8141a0f1502c263370284c040b0683e7ce130103c421205845c0a0207834260b9eb834260f17a10043b7
  | 15, 2, 15 => 0x5834040509c6906e00098080a0d0786580a0d09808528446b81426024203c1a5070284c160d0103e8ae050684c045f07a3dc260f010ec1a0524b84c1e2c058080a1e7058141a130103e88e0b010141a0f09821c260f058080a0da1b81426020683c174270283404133303cbee05068081e4109819c1a130103c16f020382c1e05098081b417
  | 15, 3, 0 => 0x2834262a0583d1ee050684c040f4221dc16050683c2602a4b84c040f0283417487058141a2a098a66ae05068a8260f05999c040f188141a0b24b834262f07890043b7000141a0f150c508c050684c044107891c260f010143c0d08b82c2605068081f47702834040f0982c74e05068081e1305d19c0a0d078090813a93814040f09b0c1b657
  | 15, 3, 1 => 0x680816130781698e050103cbe1303845c0a0d0103d0e130338141a13152101e5f7028340424098184ce050684c1e0205d2dc260207a100a0d48b8141a02078a4628470283404294204c0ce050684c160207d29c0a0d098a4040b5fb8081e050682c2604702834260207a3848e02078141a0b29811c1a02188bc160f123814040f0694026067
  | 15, 3, 2 => 0x584c0429068158ce130782c045502849c0a0d0980852872fb8141a131480908e070581404310683d36e05010a41a0705819c0a0d0980852841238081e840681c0a1570002c1a13148a85ec050683d081301071c000b09808522f1630141e0d0982c0e1b702834040f0584d42e13010141a1207865c0a0d0102c1e13a6b8141a130102c52827
  | 15, 3, 3 => 0x58141a1307da24ee050683c160209d41c0a0d098a8162943b8141a131517c1e2470283426020583d1ce0b0684c040f02d3dc040f188141a0b29b8141a132f890043b70283404291204c0ce130103c0a0d05d39c00130103c241110302c2602108341e4370584c04291083424e05078340e0b01071c0a0d0104c520b90b8141e2a0981c16117
  | 15, 3, 4 => 0x98081e840681492e0506808520b09c6dc0a0d09808520b42382c040f1b8340a607058141a291504c6ee050683c160209d49c26021602c0a0f1b38081e050982c1a1d702834042909a1186e050684c040b14a35c00050684c045f1230141a0f1204c041c702808260f05836a2e050684c6e0b010e5c0a0d012111c131bb8141a021897c16247
  | 15, 3, 5 => 0x2834260f3300876e020784c0c0d02925c0a0d09808be821238141a2905808260e7058141a1314c9de0e05098081a8407a99c0a0d0980816862fb82c2602078141b54702834041307a114ae0d098081e8402dbdc0a0d098081e0b43b8141a130102d1e8d70283404131302c48e0b0983c0a0d0154dc0a0d0997c04245fb80026020283416016
  | 15, 3, 6 => 0x584c040f8903424e0506808620b07a3dc0a0d18a10040f783834040f0284c1756702834262905809c0e0509809080d07a6dc160f150c40a0d0938081e840684c0a6070283426021482c48e0b098081e2106a45c26022f8900a0d0938341e050982c961070983c0a0d0580aaae050684c1e8f010edc16050683c620293b8141a130103d1e867
  | 15, 3, 7 => 0x9808522c0581440e13010141a0f05865c0a130103d1c0db2b8141a022f84c491b70283426024217c48e0506808168e098ddc260207a100a0d29b84c040f06d940ac970584c040f02836b0e050680862840797dc1602160bc260f1bb8141a02058a4272f705814522a0684c0ee0b098081a0f02d5dc260f028087e0d08b84c04050682c24017
  | 15, 3, 8 => 0x2834260f05808e2e050684c520b01599c1605068a4041366b8141a020583c275c70284c040b07836b6e050102c1a0f09d69c260214814400d08b8141a130580853367058141a0214cd46ee050684c5287010edc0a0d0982c1e02acb8141a0f150c4168470283404840784c4ce050103d081306919c0a0d098090e294338141a021482c26c37
  | 15, 3, 9 => 0x584c0a0d0790c12e050103c1a07058cdc0a0d1882c1e0262b84c040f120141a5370983c160202836bee0509808160d07a99c0a130102c1afb12b814040f058981a077028340431058a50ee0207814164b0681dc0a0d0983c1602af38141a021897c1e24702834040b0983d4ae050684c040f422e5c16050683c0413aeb8141a022f89026067
  | 15, 3, 10 => 0x584c52050680adce050684c040f4223dc260f152100a0d0938141a024204c5335702834040f0584ec4e05068081e24098cdc0a0d01210260f3338141a2a1882c1e2470283404131303c48e0506808161313371c0a1301034520b9d38141a1307a10052770283404130782ec2e050684c040f14a11c0a0d05808260f36b84c1e050680817607
  | 15, 3, 11 => 0x584c1e050680ac8e05068081e8461819c260207848220b1038141a130103c17637
  | 16, 0, 0 => 0x2c1a130103c0a9a70684c1e0b01014761e80283426020782c52868058340413078146f1a8000141a020782c26337028081e0b4203426078058081e050684826608000141a020983c1626705834040f0284c2a8c800014040f0684c1646700014260f010ec1a1170284c040b068441efb8000141a130117c162470283426027802c1e5f80004c040f02834165370283404131b82c1e248
  | 16, 0, 1 => 0x141a130102c1e8f7000141a020983c16667068081e130302c0a2080284c040f2f82c1a11802808160f12034260780003426020583c0a1a70002c0a0d0983c052770002c0a0d098081e29700034260f058080a1e7098081e050682c245380284c040f7802c1a1180684c040f4202c0a2080581426020783452f780002c1a13010141f70702834260f1482c043b80002c1a130103c0b127
  | 16, 0, 2 => 0x684c04050782c424e8000141a130583c04c5702834040f0584c0c3380001426020683c16fb7058080a0f108342607802834040b098181e268000141a130117c1e247028081e0b098181a46800014040f0981c161170284c1a0f0502c043b8058340405098541f1a80584c040f148141a12800014040f0684c165470684c040f1202c0a2080002c0a0207834269270583404131b8141e218
  | 16, 0, 3 => 0x283426020583c488f80284c1e021d82c1a11800034260f05814043f70684c040b07814481a80584c040d0781414c680283426021482c1e248000141a130102c1e5f70283426020782de0bf802834260f2f82c043b802834040f1482c26068058141a020983c6e9380284c040f05834228a80002c0a020983c1a5e7000342602058141e36700014040f098181a117028342602078a416848
  | 16, 0, 4 => 0x5814260207835e16c802834040f7802c260680283426024202c1e5f8000141a1307890043b70284c040d0502c1e248058342602148141e218058141e0d0981c047c802834260b420081ef08028081a0f0502c260680002c0a020684c1ecf70583426020283c43708058141a130103de168809808160f2f8141a1280284c040b420341e0a80283426020583cbe8280584c040f780141a128
  | 16, 0, 5 => 0x58342602780141e2180983c16021d8141a128000141a130103c16bf706808260f1b82c0a208058141a020784de0cd80584c040d050141e21802834260b010ec1ebf80284c040b068441e2580684c040b0797c0a6780283426022f82c1e2480002c0a0d0983c04fd7000141a130103c1686702834040f2f82c260680283426027802c1e2480002c040f0981c0a1270001426020782c1a8a7
  | 16, 0, 6 => 0x283404130782c6e268098081e0b028801a498000141a130102c1e8d70103c1a130382c0a2080002c1a130283c0569702834260f4202c043b80002c0a0d098081f6870284c1e0b0684404af8000141a0207890260670002c2602078841a1270002c26020683c0ac670684c04051082c1e5f800014040f0681c16067058141a020784c53358000141a130102c1e827058340405098541e838
  | 16, 0, 7 => 0x98081e0b420141a128000141a130782c04e07000141a130102c1e2470283404130782c6e668058141a021484c1e37802834260f1202c043b8000141a0f05808260e7058081e0d098140e60805814260d0782804da80584c0405068481ec680283426020782c52878028341e021d82c26068028341e0b0104c760e8000141a020583c271b7000141a130103c16847098080a0f1082c1a118
  | 16, 0, 8 => 0x2834040f4202c260680684c040f1482c0a208000141a130782c056670002c0a0d0103c26cd70004c040f068440a20705814040f148342607809808160f120141a12802834260f0580877668000141a020782c26c370283426020583d088d8068081e0b02880264b80283426020782de04180103c1613030141a1280003426020797c0a20702834260b0780848bf8028081e0d0982c0e468
  | 16, 0, 9 => 0x1426020683c166e70584c1e0506848056e8000141a13058081e39702834040f0584d08c38000141a020584c1edc70283404131b82c1e5f802834260b010ec1e39802834040f1202c260680004c040f02848161170002c260f02834056e7000141a02098dc16247058141a027804c1e37802834260f0580908e0802834040b0784c491b80283426024202c1e248028081e0d0982c0e548
  | 16, 0, 10 => 0x98081e0d0882c0a20805834040507884271a802834040b098181edc8000000a0d09808be2460684c04050782c42678000141a130102c1e8e7000141a130103c164170002c2602028341e4370002c0a02078dc1a0770002c0a0f0684c047c70002c0a0d0103c2735702808160f2f83426078058141a1307808532780002c0a0d0104c1e93705814040f78034260780001426020782c1b657
  | 16, 0, 11 => 0x4c040f028341649705808260f1b8141a1280584c040f02834249180283c16021d834260780283426020583d088e80283426021482c1e5f80002c040f0681c0a157000141a0f0584c041c7058141a13148081ef080002c2602078141a91702834040b0797c2626802834260f1b82c043b8000141a130103c16877058141a13078dc04fd80584c0405068481e4380284c040f0583509658
  | 16, 0, 12 => 0x28341e0b09818041c802834260b0797c04c58098081e050682c244980002c040f0684c0a60702834040b4204c1e378
  | 17, 0, 0 => 0x283426020782c52868058340413078146f1a8000141a020782c26337028081e0b4203426078058081e050684826608000141a020983c1626705834040f0284c2a8c800014040f0684c1646700014260f010ec1a1170284c040b068441efb8000141a130117c162470283426027802c1e5f800014260f1602c043b70004c040f02834165370283404131b82c1e248000141a021882c1e5f7
  | 17, 0, 1 => 0xa0d0103c628460003426020583c0a1a70002c0a0d0983c052770002c0a0d098081e29700034260f058080a1e7098081e050682c245380284c040f7802c1a1180684c040f4202c0a2080581426020783452f78000142602420341e0a70002c1a13010141f70702834260f1482c043b80002c1a130103c0b1270002c1a130103c0a9a700014040f1882c1a1170684c1e0b01014761e8
  | 17, 0, 2 => 0x58340405098541f1a800000160d09808522f60584c040f148141a128000141a13012101e5f700014040f0684c165470684c040f1202c0a2080002c0a0207834269270583404131b8141e218000141a130102c1e8f7000141a13420081ef070002c260f150141a1270002c0a0d0104c53357000141a020983c16667068081e130302c0a2080284c040f2f82c1a11802808160f1203426078
  | 17, 0, 3 => 0x141a130583c04c5702834040f0584c0c338000141a0f1502c260670001426020683c16fb7058080a0f108342607800014040f1602c26067000141a0f1882c043b7000141a130102c5287702834040b098181e268000141a130117c1e247028081e0b098181a46800014260207a101a11700014040f0981c16117000141a13078a8168470284c1a0f0502c043b8000142602078b016847
  | 17, 0, 4 => 0x584c040d0781414c680283426021482c1e248000141a130102c1e5f70283426020782de0bf802834260f2f82c043b802834040f1482c26068058141a020983c6e9380284c040f05834228a8000141a131502c1e2470001426021602c1e2470002c0a0d010a4263770002c0a020983c1a5e7000342602058141e36700014040f098181a117028342602078a4168480684c04050782c424e8
  | 17, 0, 5 => 0x3426021482c0a207058141a130103de16880002c1a13150141e21709808160f2f8141a1280002c2602160141e217000141a1307a10043b70284c040b420341e0a80002c1a021784c1e3770283426020583cbe8280002c0a0214834260770584c040f780141a1280283426020583c488f80284c1e021d82c1a1180002c040f188141a12700034260f05814043f70684c040b07814481a8
  | 17, 0, 6 => 0x141a021882c1e2470002c040f17834260770001426020782c1a8a705814260207835e16c802834040f7802c260680283426024202c1e5f8000141a1307890043b70284c040d0502c1e248058342602148141e218058141e0d0981c047c802834260b420081ef08000000a0d098081e846028081a0f0502c260680002c0a020684c1ecf7000141a02078c4168470583426020283c43708
  | 17, 0, 7 => 0x58141a020784de0cd80002c0a0d09808532770584c040d050141e21802834260b010ec1ebf80284c040b068441e2580684c040b0797c0a678000141a130103d088d70002c1a1301014529a70283426022f82c1e2480002c0a0d0983c04fd7000141a130103c168670000016050684c522a602834040f2f82c260680283426027802c1e2480004c040f420141a1270002c040f0981c0a127
  | 17, 0, 8 => 0x2c26020683c0ac670684c04051082c1e5f8000141a130780908e0700014040f0681c16067000141a13012101e24700000160d0983c542f60000016130103c582f6058141a020784c53358000141a130102c1e827058340405098541e838058342602780141e2180983c16021d8141a128000141a0207a10260670002c1a02188141e217000141a130103c16bf706808260f1b82c0a208
  | 17, 0, 9 => 0x141a130103c168470002c0a0d1504c1e377098080a0f1082c1a1180283404130782c6e268098081e0b028801a498000141a020784d08c37000141a130102c1e8d70103c1a130382c0a2080002c0a13010a41a0a70002c1a130283c0569702834260f4202c043b80002c0a0d098081f6870284c1e0b0684404af80002c1a130103c522f7000141a0207890260670002c2602078841a127
  | 17, 0, 10 => 0x141a130782c04e07000141a130102c1e2470283404130782c6e668000141a13010a4165f7058141a021484c1e37802834260f1202c043b8000141a0f05808260e70002c0a0d098a404f07058081e0d098140e60805814260d0782804da80584c0405068481ec6800000160506808523160283426020782c52878028341e021d82c26068028341e0b0104c760e8000141a020583c271b7
  | 17, 0, 11 => 0x2c1a13178081ef0709808160f120141a12802834260f058087766800034260f1502c0a207000141a020782c26c370004c040f1602c0a2070283426020583d088d8068081e0b02880264b800000160d0103c622f60283426020782de04180103c1613030141a1280002c0a0f15034260770003426020797c0a20702834260b0780848bf8028081e0d0982c0e468098081e0b420141a128
  | 17, 0, 12 => 0x2c260f02834056e7000141a02098dc16247058141a027804c1e37802834260f0580908e0802834040b0784c491b80283426024202c1e248028081e0d0982c0e54802834040f4202c260680684c040f1482c0a2080003426021782c1e5f70001426020783509657000000a0d0980852846000141a130782c056670002c0a0d0103c26cd70004c040f068440a20705814040f1483426078
  | 17, 0, 13 => 0x1426020782c1b6570001426020683c166e70000016050684c042960584c1e0506848056e80002c0a0d0983c522a7000141a131482c043b7000141a13058081e39702834040f0584d08c38000141a130103d088e7000141a130102c52867000001a130103c5e846000141a020584c1edc70283404131b82c1e5f802834260b010ec1e39802834040f1202c260680004c040f0284816117
  | 17, 0, 14 => 0x5834040507884271a802834040b098181edc8000000a0d09808be2460684c04050782c42678000141a130102c1e8e7000141a130103c164170002c2602028341e4370002c0a02078dc1a0770002c2602148141a1270002c0a0f0684c047c70002c0a0d0103c27357000141a024204c1e37702808160f2f83426078058141a1307808532780002c0a0d0104c1e93705814040f7803426078
  | 17, 0, 15 => 0x141a0f0584c041c7058141a13148081ef08000141a131502c1e5f70002c2602078141a9170002c0a0d0103c5231702834040b0797c26268000141a021482c2606702834260f1b82c043b8000141a130103c16877058141a13078dc04fd80584c0405068481e4380284c040f0583509658000141a13010a41684700014040f42034260770000016050683c54316098081e0d0882c0a208
  | 17, 1, 0 => 0x28341e0b09818041c802834260b0797c04c58098081e050682c244980002c0a0d188081ef070002c040f0684c0a607000141a130103c5284702834040b4204c1e3780004c040f0283416497000000a0d0983c5484605808260f1b8141a1280584c040f02834249180283c16021d834260780283426020583d088e80283426021482c1e5f8000141a13010a4162470002c040f0681c0a157
  | 18, 0, 0 => 0x2c0a020783426077058141a020983c6ee050684c040b07891c0a0d0103c16130338141a130103c168470584c040f0283424e00058141a130103d80a0d0983c16021db81426020782c1a1170283426020583cbee0b02834260207bc1c1605098081a0f05382c0a0d098081e297
  | 19, 0, 0 => 0x2c0a0d0980852c050684c040b07891c0a0d0103c16130338141a130103c168470584c040f0283424e00058141a130103d80a0d0983c16021db8000a0d098081e8460284c040f0583422e050684c040b0797dc16050684c040f7838001605068081e3160581426020683c14e0b028342602078a5c000b02834260f1530001605098081e2c6
  | 19, 0, 1 => 0x16050103c1a1303b82c0a0d0104c1e377
  | 20, 0, 0 => 0x16050684c040f6
  | 21, 0, 0 => 0x16050684c040f6
  | _, _, _ => 0
def stateW : Nat → Nat
  | 6 => 31
  | 7 => 31
  | 8 => 40
  | 9 => 40
  | 10 => 49
  | 11 => 49
  | 12 => 67
  | 13 => 58
  | 14 => 76
  | 15 => 67
  | 16 => 76
  | 17 => 76
  | 18 => 67
  | 19 => 67
  | 20 => 58
  | 21 => 58
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 512) (i / 32 % 16)) 64 (i % 32)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 9 0) :: stateWires n (ids >>> 9)
def S (k j : Nat) : List Nat :=
  let packed := fld (stateB k (j / 256) (j / 16 % 16)) (stateW k) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfff8000000000000e787e00000000000f8041f0000000000078000000000000007801e0000000000e07fe00000000000fff8000000000000e807e00000000000d80000f800000000f80000f800000000e807e0f800000000d804000000000000c80000f800000000f007ff0000000000fffc1f00000000000783c00000000000007800f7b0000000cf8000f800000000d0041f0000000000f807e00000000000fff8000000000000d07c1ff7b00000000783de07c0000000c80000f800000000d8041ff800000000fff800f800000000e007e00000000000f80000f800000000c0040000000000000783de07c00000000078000000000000f80400f80
  | 0, 1 => 0x783c000000000000783de0000000000f000000000000000e8000000000000000780000000000000c80000000000000007f800f7b0000000d0041f0000000000c87800ffb00000000078000000000000c80000f80000000007ffff07f00000000007ff07f0000000ff8000ffb000000037ffff07f0000000007fff00400000001ff81ffff0000000ff8000f7b000000007f81ffff00000002ffbe0fff0000000007fff0840000000f87c21f830000000ff87ff084000000000001ffff000000007fbe0fff0000000fff800ffb000000000780000000000000078000000000000f000000000000000f007e00000000000e07fe0f7b0000000ffffe0000
  | 0, 2 => 0xfff800f7b0000000d87c1fffb0000000c000000000000000c80000f800000000e007e00000000000007800f000000000e0000000000000000783de07c00000000783c00780000000fff8000000000000d7841f0000000000d800000000000000f000000000000000c80000f800000000d0041f0000000000d07c1f00000000000000000000000000e078000000000000d0041f0000000000c00400f000000000ffffe0f800000000d0041f0000000000ffffff000000000007f800f7b0000000c80000f800000000fffc1ff800000000fffbc00000000000f07800000000000000000000000000000003de0780000000fff8000780000000e007e0000
  | 0, 3 => 0xfff80000000000000003c00000000000000000f00000000000001e0000000000007800f7b0000000c878000000000000f07800f7b0000000c80000f800000000e007e00000000000f878000000000000f0041f0000000000d80000f000000000d07c000000000000d8041f0000000000cff800ffb0000000d0041f08400000000783de0040000000d078000000000000000000f000000000c80000f800000000fff8000000000000d0041f00000000000078000000000000d0041f0000000000ffffe0f7b0000000c878000000000000e007e00000000000f800000000000000c80000f800000000d0041f0000000000007800fff0000000f807fff80
  | 0, 4 => 0x37ffff07f0000000ff87fffff0000000ffffff0ff00000000007fffff00000002f83e00840000000ff87ff0840000000e807e00800000000fffffffff00000000f87fffff00000000ffffffff0000000f87fe1fff0000000f87c21f8300000003787ff004000000027fbe007f00000000ff800fff0000000007bdef7f0000000ff87fffff0000000007ffffff0000000000000f7b000000017f81f07f000000027fffffff00000000003e0fff00000001ff81ffff0000000f807ff0840000000ffffff0840000000ff800000000000000007fff7b00000000007fffff0000000000000f0000000000007ff0840000000fff8000840000000007800f7b
  | 0, 5 => 0xd07ffffff0000000d87800f7b0000000e007e0fff00000000003c00000000000ff87fff8400000000007fffff000000000001e0780000000d004000000000000ff80000000000000e007ff07f0000000fff81e0780000000e787e00780000000c803c0ff80000000007800f000000000fff800000000000007801e000000000017f8000000000000ef87e0f800000000fffc1fffb000000017f81ff7f0000000ffffff0ff000000037ffff07f00000000007ff0040000000ff87ff0000000000000000f7b0000000000000ffb0000000c807fff8400000000007fffff00000001ff81ff7b0000000ff80000800000000ff87fffff
  | 0, 6 => 0x1f0840000000c80000ffb0000000e007ff0840000000007800f000000000f87ffff87000000000001e0780000000fff800ff80000000ffffff0040000000e787fe00000000000000000000000000fffffff8700000000003de07c000000000781ffff00000002783e000400000000783c0004000000007f80007f0000000000000f000000000ffffe1fff0000000c80000ff80000000d007df0780000000ff841f0000000000e7ffe0f7b0000000e007fffff00000000780000000000000fffffff7b0000000f07ffff7b00000000780000780000000fffffff870000000c807fffff00000000000000000000000f87c3ffff0000000e07800f00
  | 0, 7 => 0xcf801ef800000000f87ffffff00000000000000780000000f787ff0040000000fffc1ff7b00000000783de0040000000f87ffffff0000000e807fffff0000000ff87ff0840000000ffffe1f870000000ff87fffff0000000f87ffffff0000000ff87ff084000000018781ffff00000000783c007800000000000000780000000fff800f000000000d0041f07800000003787fffff00000000007ff0000000000f87ffffff00000000003de07c000000000000000000000000003de07c00000000783c007c0000000f007fffff00000000783de07c00000000000000000000000007800f7b00000002f87fffff000000000000000000000000003de07c
  | 0, 8 => 0xfffbe00840000000df801ff8400000000000000000000000e878000000000000c87800f800000000e87fe0ffb00000000ff800fff00000000000000000000000e87fe0f8000000003787ff07f00000000000000000000000e007e0f000000000d7841f0000000000e007e00780000000e007fe07c00000000003de07c00000000003de0000000000f007ff000000000000000007b0000000fffffffff0000000cff800fff0000000f07c1f0000000000e807e0ff80000000fffc1f0780000000c803def800000000e87800f800000000fffffff800000000df841f0840000000ff841f0000000000c00400f00000000000041ff7b0000000fff81e000
  | 0, 9 => 0xf07fff0000000000000000f7b0000000fffbe007f0000000c8001ffff0000000000000fff0000000ffffff0840000000d787df0040000000fff80007800000000003de0780000000ff87ff0840000000ff87fff84000000000780007b00000001ff81ff8700000000780000780000000f87fffffb00000000783de0040000000ff8000f800000000e7ffe007f0000000000000f7b00000000000000780000000cf8000ff80000000e80000f000000000d07c1f0000000000007ffff7f00000000783de00400000000007e0f800000000e007e0f7b0000000ff87ff0ff000000037ffff00700000000000000000000000fffffff8400000000007fff87
  | 0, 10 => 0x783de0040000000cf83def840000000ff87fffff00000002f83e0fff0000000c87800f8000000000003de004000000000000000000000000f8000084000000000001f07f00000000783de0000000000f007ff0780000000fffc21fff0000000c803deffc0000000d87c1f0000000000307fff07f0000000fffffff870000000fff800fff0000000c87ffffff0000000e07fe0f000000000fffbde0040000000007800f7b00000000783de00400000000ff8000000000000007bdef7b0000000ff8000000000000007f81ef7b000000000781ef7b0000000f787ff00000000002f80000000000000d007df00000000000003c007c
  | 0, 11 => 0x1f801f0840000000e07ffffff00000000003de0000000000e787fe0040000000d0041f0780000000ff87e000000000000783de00400000000003c00780000000fffffff870000000ff80000000000000f87ffffff0000000d007fffff000000007800007c0000000fffffff87000000000000000000000003780000000000000fffbde000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfffaf7e730000000f7cff84620000000ff771fa110000000b78a941cc0000000b78f9e1dc0000000ecffe8c620000000fffa73e730000000eddfe8c620000000dbb894fcc0000000ff72f7fbf0000000ed57ecfae0000000db3598c000000000c91084f8c0000000f667ff6330000000ffff1fa510000000b78fdc1ec000000048f863f7b0000000ff9a94fcc0000000d2251f2110000000ff77f8c220000000fffa108400000000dafd7ff7b0000000f7efff7ff0000000c970e7fbf0000000db359ff9d0000000fffa94fcc0000000e447e84220000000ff7294f8c0000000c005080000000000b78fde1fc000000048f863e730000000ff779cf8c
  | 0, 1 => 0xb78fd80600000000b78fde1fc0000000f662736330000000ed52008000000000b78a100400000000c998008400000000fffa73f7b0000000d2ad1f2510000000c9f8e7fff000000048f860c620000000ff1294f8c0000000008d6b073000000000056b0330000000b702f77bf000000036ef7b073000000048fd0884000000001bb817bdd0000000b7027373b00000000088073dd00000002ddae0dee000000048fd8c8c40000000487021e030000000b7079c084000000000000739d00000000088e05ee0000000fffaf7fff000000048f803a51000000048f8008400000000f662946000000000f6eff84620000000ecffebf7b0000000fffff8c62
  | 0, 2 => 0xfffa73f7b0000000dbfdfffff0000000c060e76330000000c910c6fbc0000000e447ea53a000000048f863f7b0000000e4ca000400000000b78f9c1cc0000000b78fde1fc0000000bf9a108400000000f7af1f2510000000db30108000000000f662100000000000c9d8e4fee0000000d2ad1f3590000000dafd1fa51000000040a8032510000000ecfa008400000000da751fa110000000c8556cf2a0000000fffffcfee0000000d2ed7f6730000000ffffffe730000000fffaf7fff0000000c99884fcc0000000ffff9ffdd0000000ffffdc9ec0000000fefa1084000000004060636330000000b78fde1fc0000000fffa529780000000e4cfe8462
  | 0, 3 => 0xfffa528700000000a507cc1ac0000000487063f3b000000093059e19c0000000fefa73f7b0000000c9f8e0c620000000fefa73f7b0000000c97084f8c0000000f6cff84620000000fffa108400000000f6ef1f2510000000db3013f190000000dafd78c620000000dbbd1fa510000000fffaf7fff0000000d2251f2950000000b78f9c1cc0000000daf8108400000000489800f480000000c99886fdc0000000fffa509680000000d3ad1f2510000000fefa108400000000d3ad9f3dd0000000fffffbf7b0000000c9f8008400000000f747f84220000000ff72108000000000ed9a84fcc0000000d2ad5f271000000048f863fff0000000ff77fffbf
  | 0, 4 => 0x36677b0330000000b707fc5ae0000000b7cffc0e6000000000058c18c00000002502800840000000f747fc4a60000000a5078c0840000000bf9f9c9cc00000000105ef7bf0000000099deffff0000000487061e230000000487063e330000000360718000000000024ca6006200000000998009cc000000048fdeffff0000000b707ff7bf000000048fdeffff000000000006373b000000012a813051000000024cfef7ff00000000000e05ae00000001b3017b9d000000000058c0840000000ffff9c8c40000000b7021000000000000005ef73b00000000005ef7bf0000000485060f2a000000000058c0840000000fffa108c40000000dbf873f7b
  | 0, 5 => 0x88000400000000dafdfffff0000000dbf873f7b0000000e447e85ae0000000a48fc80600000000ff57fcfae0000000008def7ff0000000938dde1fc0000000d2251b2110000000f742100000000000e447eb4330000000ffff5e9780000000f7cffa57a0000000ed9fceffc000000048f860f6a0000000ff72108000000000b78f1e050000000012a8100400000000ffdffcfee0000000fffffffff00000005af873f7b0000000b7af9f0d50000000368f1804000000000005080000000000b7079c000000000040206373b00000000000e77bf0000000c9158cf8c00000004065ef7bf00000001bb817b590000000b702940840000000b7079c18c
  | 0, 6 => 0x40840000000c910e7fbf0000000e447ec4a6000000048f800f4800000004875ade870000000928d5e1780000000fffad6ffc0000000ffff188400000000f7cffe472000000081880004000000007e7739e03000000000054a030000000048f867fff0000000240200000000000025028008400000000088000400000000483003f1900000006cfa61e630000000c998c6ffc0000000f6afdf3790000000f7271f2110000000fffffbf7b0000000e447ef7bf0000000b702100000000000fffffff7b0000000fefffff7b0000000b78a521780000000ff77bdf8f0000000c915effbf0000000a502000000000000487027f9f0000000ecfa80f48
  | 0, 7 => 0xff9f9efdc0000000c975effbf00000008188c61fc0000000f6271f2110000000ffff7ff7b0000000b707dc0a4000000048fdeffff0000000ed57effbf0000000f7279f29500000006d72a1e870000000f747ff7bf000000048756be330000000f767ff6b70000000083007b9d0000000b78fda17800000000088421780000000fffa13f590000000d3addf3fd00000003607ff7bf00000000005ef6330000000ec77effbf0000000008dce1fc000000048300080000000008105ce1bc0000000248a400600000000f667ff7bf0000000b707de1bc0000000928810040000000008980094800000002507ef7bf000000040c86046200000000005ce1bc
  | 0, 8 => 0xfffa908c40000000db1094f8c00000000000021180000000edfa008400000000c9f884fcc0000000edffeffff000000049f863fff00000000088400600000000edffecfee000000036077b03300000008188841cc0000000ec77ebf3b0000000f7af9f3dd0000000e4cfea57a0000000e447ee5be00000009205de1bc0000000b707de1bc0000000b6079c00000000000000630330000000ff77fffbf0000000c99884fcc0000000feff1fa510000000eddfeeffe0000000ffff5fb790000000ff17defbc0000000edfa84fcc0000000fffffffff0000000d3251f2950000000b7071c0000000000c8358bf19000000000056f73b0000000ffff9e9dc
  | 0, 9 => 0xfeffffe73000000000006052a0000000fffa708620000000c91087f9d000000000000018c0000000ffff9fad50000000f7279f2950000000fffad69fc0000000b68fde1780000000b78f9c0c40000000ff179cf8c000000000a80305100000001b3015a850000000b78ad61fc0000000fffffffff00000003607180000000000ff1294f8c0000000e4cfe84620000000481063f3b00000000000421380000000ff9ad6ffc0000000ed5260f2a0000000dafd7fe73000000048fd6bf7b0000000b7079c08400000000005ec7ae0000000e447eb73b0000000b707ff0b7000000036673900300000004060000000000000ffff9cfcc00000000005ad687
  | 0, 10 => 0xb602100000000000b78f9c0c40000000ff179cf8c0000000ff17fffbf00000002502e05ae0000000c9f887fdd000000000058c0840000000000042030000000001000008400000000000030110000000b78fde0700000000f6efff77b000000049f821fcf0000000c915cefbc0000000dbfd1fa51000000000656b0330000000ff77fdea70000000fffa109cc0000000c9fdeffff0000000ecffe8f6a0000000ffff9c8c40000000487063f3b0000000b7079c18c00000000998008400000000fefffff7b0000000ff12108000000000ffff7ff7b0000000dbfdfffff0000000f7efff67300000002502000000000000f727df3bd00000000000c01ac
  | 0, 11 => 0x1300140840000000ecffeffff0000000b607de0300000000f747fc4a60000000d2ad5f3790000000f747f84220000000b7079e0940000000a48fca1780000000ff77bde870000000f7221000000000004875effbf0000000d225ff7bf00000000188001cc0000000ffffbdec7000000000880014800000003602100000000000ffffde870
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 512) (i / 32 % 16)) 64 (i % 32)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 512) (i / 32 % 16)) 64 (i % 32)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 369 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 369 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 369 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 369 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 9 0) :: stateWiresD n (ids >>> 9)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 9 0) :: stateWiresS n (ids >>> 9)
def SD (k j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB k (j / 256) (j / 16 % 16)) (stateW k) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (k j : Nat) : List Nat :=
  let packed := fld (stateB k (j / 256) (j / 16 % 16)) (stateW k) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (k j : Nat) :
    SD k j = (SS k j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (k i : Nat) : Nat := fld (HT k (i / 64)) 32 (i % 64)
def idxH (k h : Nat) : Nat := bsr (htAt k) h 11 0 (NN k)
def idx (k : Nat) (zs : List Nat) : Nat := idxH k (hk 0 zs)
def CN : Nat → Nat
  | 5 => 71
  | 6 => 529
  | 7 => 1497
  | 8 => 428
  | 9 => 15
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xbb602fa5b6176884b4d64c06b17b5553aff9a1d8a7ad93c59f93c86d9e81b6729a13082398a1ba9e8e6fb4748d8ce47387ede9e07d472b4a7be33a347638eabf7110a0bc6ed224de669c90cb6652b15a65754ad2645021d2637ab16c5f59e420556013064afe2b474a35fc4d49e6fb1d454fad934204db0a3fab97ee3f62df293dba59e73ce572a13cc4bab83c37c231392676fd38997e76370c6c3f35f2d6d2341d10fb340ae20833aabbeb31437f212f524bec2ef0b26f2e022da12920596d24a1975c20bba864206e830a201f6b281fbbb7471e095f2d1c75534a1a3cc3041979121d146d45f9113d74560eef69250eae78200df59d100914cdd907e0ed44
  | 5, 1 => 0xf035e61fe0bb4e41db73d26cd5679066d34ede07ccb12c21be0c5a6e
  | 6, 0 => 0xfd60af60fc39ff30fc338450f0d08c80f0619d30f01723a0ee5fde60eccd17f0e9b03960e4127740e0092f80dea21970dc3012a0d739a710cdac7e90cc81d060cb981a70bdaae810bafc9da0b7426330b59adbf0b049a7a0accb5380aa2f1760a9450c10966bc7a08f510f0089adf00083f363a07ce38c907a0ee53079fe362076905c9071ba2a906bf2b6c0692ebd7067cc71505b820520544cf2e051d59a004d100cc04bd338304b7d6a704913fc0041340320398d3f50347651802dd749902dc73d102c887ae027e0ee4027351780270ea69026116ea0255f6b90238fab401e2995e01d41e6301bde3cc01b44252018cf72f0082f20e00639f5f004d878e
  | 6, 1 => 0x286e3d8b285f2dd727bcd4a227a345ab278ca95526ad46e426728a9e26542090264d01ce25aa703725183cb9244c38fa23ee659a23ab1cad22c3e287223c56382238799621b9ae24217c6e87216dcd4b2165d90d2120f9c020fb0e0d1f68a0351f2f1c351efc96391ef2f6661eea410f1e11e1ab1dfca51c1cb916da1c7967b71c78a9ce1bf999341bdb2f491bcf25091aa416611a7b99b21a3e757919edb4bf19a2cf11199092fd19113aad19039a7617d3373a172c401715f8b5ed1534760c1517dc7714b7767c143711d2140f35f213b420d412df8650128ecf741204b7ba110febc2109d20a2107b130d107403a310511351103c5a36100a1a690fe96e49
  | 6, 2 => 0x3f17a81e3f0eda183df9eb173d8bc02d3d63615c3d4233773d2d9da13bdcfcd53b0fb5d43aff215c3ad6fb393ab5cbe23ab114ba3aa88b323a3bebd539447a8d3901cfb738d9eb1d38983bec380b854637e03b5f3713096036dfcca936db1a3936846db1362f761d35d818aa35b76e9b34ef7c42335cfce0333c5736331f6b123316896a32a0f23a32952bef325a6d7831e7483231d2e93031a0f30e3175d2dc315c8b103117cf4e30b617a73054894b302838e13007a6862f1188bd2e21f15e2dc2fee92da9658a2da7abaa2ccb83972c7e24012badb8932aee920e2acfe6ca2a78b0da2a644e262a63014d2a4165f02a2c0b9229d5248529b86d14289549fb
  | 6, 3 => 0x5951644f5944cfc358e153ec580d53d557cd9a6155dc4a7b5544aad45435413f539e7cdb536aa560534eb9f35285cd6951b9cba051980642510a227b50ba319250962547508d9b27508b264f501ccf284ffe2dc84fd7532d4f9dcfd84ed09a2c4e5400914e057a344dceb5f34d9ea58e4d48cbfa4d35e4234d022ffe4ca8eb9c4c6746c14c3af9ad4c2335554bdf43d34bb08a784ba1e9c34b0353d84b019f284ae47b2e4a6422bd49706b9e4959b6cd4929208b48dd72c5486309d7477a19404766d7a646e5f66f46a112ed465268304602936f45ffae984480ce02429c8ad642988fa0422b2319420117e341cf743840f3af8040f348134064fc213fbce31f
  | 6, 4 => 0x72a535e2729e58a7720bab8a71052bad70f4afd470a640057099f4ed704bbd7a6f9514186f6caafa6f30adfc6f081b916e716fae6df54feb6dbf57e16d77d4fe6d6ea55f6d2002666cbb51956bac7b616b8061906b6920c46b4efef26adca1c46ab347d16a9bc7566a8fd2716a881af86a02d9ea69fc714a69ede22e69ba6ed668fc04a26876721a6851904f67f0b95267cf015c67809ea66746fcf56650196865e10437645021d263b0a81f62b40fc461bb9f416068c8da604b5b015f1d11e65ec34d8c5e49fd265d912a325cdde71c5cc33e6c5cb2f4325c9eb4dc5c65a4085c49d5b95c36fb455c162b3b5bef2baf5bd365b45ad9bf545a9e2bff59ee2a63
  | 6, 5 => 0x90092c988f1ed2068f0b7c288e8048ec8e14f7818df5cc108d2b6b448cc2b1948a505fc18a4df0638a260c5a89c70243899a0a8e88e4a53388a85f4188825911881079ac87f8577d87ce313287099b7d862ed7b58606a71e856b9df084ad33bc83b8a71c8357a33b8332d77e8332254c824310c082365bed81b9ed00817c69bc8171aff881706e56812fcf9c812cf4797ef863277eafe3867e70fa5e7e4fcc797e4b833c7dbe8ab57cb150517c66b7887be5e2687b90afc07a7742377a1e84e679a70008799086017861d41a77fd873d77fb04d3778354cd7756e8ad77219e9375a60d3774444d3a740d0965730fe56b72e34f1672e20b5672dec04a72de73ea
  | 6, 6 => 0xb3c142abb31c834db10ae68cb0a2ad1ab04e7a34af9fe405af4ac66eae9365ebae7c954cae677e03ae4be64badb4bf0fad5511e4ad472296ab95b3faaac807d8aa9fc72fa9e6ed75a9151104a8013970a79f7aa8a6f44b62a52c2c93a406b85fa3c1a8c6a3984b62a332f170a21cf89fa1d4e2f9a1c04644a1a98deba19924fda0fef44ea0341133a01128dc9fe1eb969fd3ac1f9f8ce9f09f49d16a9f0757689e57efd29e120e259e0bcfd89df16df39de4281d9ce0feb699eeecee98b209ee986c4f539853f5f8984c0163983addd297898b6696f3d3b09513c63394f17e0094a469dc92a33595928b0132920cfbe591e918f69198bf51916a7e2f90312970
  | 6, 7 => 0xed6c6797eca015c5ebc4deeaeaf48677e9a50f11e64b4e1fe268a2d7dfc0efb8dfa5f652dcfcee1fdcec462ddaf27d73da9d32bcd99f483ed9027661d67b76e1d6675074d5b202ded4852424d3b0ce97d35cbc99d3203d58d309aa59d2b17bccd227993dd1d1ed4ecfa27ef1cf66080fcf43575dcefd34a1cecbc320cb82411ac9f05d19c8ee754bc826d8cac77eb426c72d63f5c6756a2ec3eed581c38f5983c1485db7bfbd7c88bf3f9551bef0f4a8beb8ddc0bea15efabe617593be530471be2ff324bdd47d0cbd5e7546bbd2fad2bb84db39ba00d3c4b951974fb7fcf1a2b7c866c3b7c0b4eab750392db6587832b596915db4b94e5bb49ce38db3d18e7a
  | 6, 8 => 0xfc3db1ccfb45e267f9ffdce8f9d4a415f930ace6f80f2436f65798f5f60b4b0df5ce9804f5715d1df4a8d611f4449699f2920057f27700abee62aae6ed831c68ed6de7b5
  | 7, 0 => 0x6944578068d1665068bef72067f4ae0067d974b06702f9e065b49df060b4d3505fa59df05e0d13705d43cab05b5b84c05a8182b059fdbe10586e308057efa5b057b6e62057a1b330549dcae05409268053d068c051734b204f7fa8904b64c14044124a60436f7d60426b45e0405714704015f2103e4718903d7f06203cb73e003a7919303748829035d9528034d0f86034af7db033e7b59031a990c02e560c802c471f002b510fe029b4845024dbbdf0228639502284736021aeab10208b27801cf9dbe01b4fc8901b2b17f01b1e702017c669d0174dd0f01685834016700e30165db5d0132e14a00dd09cc00cd9b4e00a8bab7006ae67400622c7500277213
  | 7, 1 => 0xe64f6910e5e06c80e54ab0f0de81bfb0dd9b8e70db034910da9f7420d78ef7d0d64ae260d00a9380cff5d530cfa71770cf835c20cf3607c0cef746d0cecfc130cdac7e90c98f0fd0c600d6e0c46092a0c410f8e0c36a5a90c31b03d0c26dd4b0c183c960c074e590bbd21970baf8a9b0bac7ece0ba211850b8b86d90b363a4d0b29d3220b17a0900aedab970aed01ae0ad96a0e0aa079970a7e88500a7a66de0a58dce409de97ca09ae0813099f87f50991be6b095698e90942611a0862d29c080392a607fc689b07eae7bf07d5da1507ab869407a526eb0763c563073f5c37071d0b270705ee8906f88bdb06ea904206e9214306b9324606ab585f06a8dd90
  | 7, 2 => 0x14bfa65914afc690149eb830149d48c21495883a148be3411484b075145e6e4414472329144590b9141e8cb213d49a7a139e9abd138cbb9c1377d79e13597b1c13382526131c9dbc131895e6130cfd7012df865012cd6cd212ab543412a899be12a7800212a47938129e92e51289e080126cdca112355d7e122d074f121c441311eb400a11dfe41a11c73d4811acb2e911a4ab88119a531e11970874113ac92c1123fdbf10df893310b86c4210a9881c109254e1106c633810511351103677fb102eb083102531d9101abf7a0fc144ba0f8905b40f87707b0f7862070f6d2e280f6689650f46ecff0f4084790ee3e4870ed9c0460ed6d02c0e965fe00e69082a
  | 7, 3 => 0x1d2e09f31d27886e1d1c0fcd1d19ae7a1ce410641cc302101cbcf8321cba9a501cb407ea1b34eeb91aee42301aa870871a813b011a7ae0aa1a68faa41a5b97aa1a53323f1a4ec4c91a38b09a1a30517519e509cd19bc0843192f30b618d20fad18b884bb188932f818794f3e18408e481824d8c51819898318118c2e17e90b5117d3dc6417c71fab17c30d85179c65c117991652179478d2176d60fb176456e017495d8f1747ce25173d7345171d3aaf16ce4eac16a649951691f8661686ffaa167aae0b1638e13516302c3316070f80160391e515f4d7fc15f4c95515e6017315b2ef1f157843ce15430a8615368b73152a6b39151b57d814d9bcd414d642af
  | 7, 4 => 0x266b3d0d264b8ee4263b7bee25d8187f25bde03825abeb9c258fc6e42537993025290c2d24f4db5e24d5c96c24a1379724a0cdb5240c212423dabfce23cc1d67234d2975234a2568232fd08422f87dee22c802cc22b01c3222a72517229566162280a487227b15d8227aad4e226b8567221c9a1321f80e8621b988ac21ac31b92141d48c212fa1fa20fa99b120a6c27a2087ce5f206e5ea5205b2496203c04312024fc3e1ff4aaad1fb200311f6d21861ef2f6661ef079511ee5277b1ee115551ed1af441ec2fda21eb4ff461e9f75641e7a68701e7147751e6cb1801e44d1df1e05dd491dee772f1dd992af1dc5400c1d74fc151d536ccf1d413a3d1d35aced
  | 7, 5 => 0x2de3b0072dbfdf322dbf3c842d95576e2d6a1c382d4c8acc2d3157b32d066d962cc014482cb61ec22cb480df2ca1e5672c8461bc2c7a331f2c56dee12c45c4152c2fb80f2bc551c52baab9b52b893e502b5efaa32b5627362b2f60312b00a1fb2ae994982adbbe4d2ad75bd52aa2ee792a594b452a4ec5c62a307b542a1a374429eb18e829c5b41a29b6bed929b2691a29970f2429717c86295414872947e9e5292f7fe328dd2c6c28d6728c28b4c4d0289e9563289bdb4b2895c691287f39bb285e4a312820be6a281ea0fa27fb2b4727d80c6527ccb2472777e117275da807271d01b72711667126e0affa26d637d026c4c21c26ae8c0c26897a6d267a50bc
  | 7, 6 => 0x353bce5c35176b913513164834d4cbef349669a6344a79ae33ed035633d4ece933983aef3398212e3394ea1433380e3f3319026e331585fa32f69c4e32f1426232ea0ba732e78cec32a6d5df32a5147f32a18aa33294086b329019ee3284ac06327db09132467ba3323c8ba4322c3704322a71fd321253a83206804331c7935331aec4903153d15b311e09013118976930cd056930c5b7a730b9068c305c5fa43025732e3022c0ba3012abe92ff659e02fcfbbcc2fcbbe3c2fc192342f8f7cc42f7917d92f6b99752f2726c92f2546ed2ef69d1d2ed154592ed0f8892ecf55a82ead4d642e8d0a392e445bd22e425d212e3b0f9a2e0cb1902df90a0c2df768a7
  | 7, 7 => 0x3ef61f753ec61f4c3eb6a2623eb4001f3e4930533df9eb173dcdc92d3dacc74c3d8fd2663d3fa24f3d3091f13d1433113cf303a63ce1a5713cbef2f93c5d89af3c1ac5783c0277eb3c00aff43bdc4e793bc7e5913bae3eee3b85d9d93b69b1423b468e613b3aed0a3b24c95f3ad4786b3ad2ea0d3abc52453a7509f13a50a47e3a39d05239bad82c39929398398a9154395b000d391289ea38e9790738d85b9038d1ed6138c13dba3899edaa386503b138402e103817de0c38117d7d3810ba9737bb584a37350a4f36fbcbc236dfcca936acaa2a369f714a3683201f3677ed79363221b03621a732361d950c35b3db33358bd7453574659635741bf3354fb02f
  | 7, 8 => 0x46c7a7af469b545146463dbe460d248d45f5f3fb45dd07c845d7f93645bb405b45af9cfe457072f445486455454628f8452035fb451d0b6e44daca0044d90ce244cacf1c4483ace2445c39fe44590a974443662f443acaa0432f97cd432a1e6742f93f4642f7676a42f5a7dc42e25d2c42d8fa2f42c2958b4284339e426d97484250296f41fcbdfe41f722b441b8dc7b4199627a418bb76c4163adf74154753e4140cef44136aa724133d6c44121e054411b322241176724410f6d9e40b59bb8409eb585408ba1d04086f13f404177fb4040dc404022a3b93feda8d53fe8edc73fe34e6d3fbd93643faf9c273fadc3543f93e8d73f7d4c813f725b023f309add
  | 7, 9 => 0x4e6cefca4e644fe14e3b32cb4df6cd914df53c2e4ddba1174dbee7ca4dae3a444da565714d5925d44cf25a914c9967844c61446f4c5b9c0e4c53efde4c3bb0844c275c4d4c20f3c74c0cb23a4c0c6efd4bfa8fcf4bf534604bd32be14bd0fefb4bbc36a84b89b9cf4b2f3e214b0529624ae75cba4ade3dcd4ad4baa64aaf72004a81542f4a7e9d9f4a721fe54a6739f84a655a064a2dcd6449d3cfca49ab459b4989706a49706b9e4948242f49256903491ac5ce48eb444748d4c4ac48b79cb0488e58f0488957884885456248750da2486479e34854e7d6480a427047cc15e247a1a997479b537d47770f664757029c473a6d6a470c78454706354146d88b38
  | 7, 10 => 0x587d6ada58616534585bdbe358455b465826df2c581de862580d53d55805149357d5334257a8461e579c62b15782adc8573c06f8572f3417571fce2456d45419569dc4b6569c7791563013f1562678dc55e9bde655d2500455c16e2a55753f0b556afeb855685718550fc96054ee913554a78ef95490731b546a4788542dbe41540a35c553f613ff53acf51b5394f76d537a75a35353e75e532b12ef52bff193528427905210eac7517f277e516e2e8851485d1250d587de50c18bdc5098f086509625475093c8bf5085fb09507cff43504122a45031e02c5013a10b4fc4264f4f9dfcdd4f6244114f1757f74f0708a74ec706884ea453cd4e9b3ac14e997a55
  | 7, 11 => 0x6288b4ec6246c93a6243173b621b7fea6211afbc61d579d561d33b3661c3b80561b9d0b361b5899b6134729361321e6460f9936f60f1574260de546060a77a0c605745856025df2c5fb8c3165fb3ad6c5f94e0c95f84cdbd5f27037b5f1a80d45f12a49d5f0c2ac45e364be75e29907f5e110caf5dfb5bc05da24bbf5d60c0b85d55a76a5d45485e5cdde71c5cd519fb5cd1f5125c926f7f5c73a8775c5df4ff5c5a05555c45cc7e5c2628475bfbdb325bef23d25bd365b45bc02c995b6ca53a5b60cb415b6067fb5b508bfe5b0c662b5acd5f095a6f80305a33dc1d5a1a519a59f93c6c59f71ccb59e6e4e85966864858caac6658a9fec3588f9669588c7d80
  | 7, 12 => 0x6b8061906b69b9cf6b66bc436b58d8cb6b4b3ad96b2bd0996b161c7c6b09a96a6ac8f9ee6abeb6d36abbacfd6ab10f0e6a9a01ef6a65d2376a5f731a6a0e06006a0b3a1f69f6b36c69ede22e69e99b9169e1235f69b9511e69b0506069663eb36956948b69545f3b6948caa9692a0e2f691d8f9968c62b76688b2903683a779c680f4b48680543c767eb498d67cbe42967797c0b675b0f186754d5ce6746fcf5669040ac668f6ce766819ff7664ac092660fef3165e1043765b6e174659d46286598c060658cd72b655bd3226551d619653f30d46536f3ba6531bbe564c8d9ed64788342645cf670645021d264398e7864327986642ac20d639d78ca63576741
  | 7, 13 => 0x74dc38be74dc384574d8f2a074532884744e2421743ffa5c7421d52873f8617773ecec9673eb913a73cbb7ae73b2ad8173979cb3736f4c9d7308cd7a72ddb49e72d2bddc7277ec937270f87c7225925e71f7dadf71f5d16c71d1bfac71b40a4d71aa5bbe7183c635716e5c0b716c07767156f9b77144c725713059bc7123a0747113a96270e623b770e58f2d7096c85f70246108701fe70a7009cfd86fdceeaa6fcccfea6f87452d6f82b1996f651b546f3039b26efde1cb6ed5ca336e8cab4f6e8095b96e312e946e2114f36ddeeabb6dc219e16d988f5e6d6437416d6248b96d2a84cd6d0aff5d6cd21d5d6cc609c56c552e2f6bd70c6b6b956bdd6b924530
  | 7, 14 => 0x81928476814b9d78812fcf9c80f8e30a802c83217ffcfc357fe4f8e47fdb2f6a7f1a3cd67ef9d1687ee695f47ee5cd247e7ef9cf7e3c1fd87e1766ad7dbd77747d8849837d81c0887d57b9a47d3950fc7d2719787cf960e07cf8fc937cd57e937cb7b9e07c9986e77bdbd59a7bd70e467bc9c9ca7bb5c5157bb0918d7ba2bfad7b8f34127b3d455f7b2a1d7a7abefe7a7aa0030b7a964dee7a8d369a7a7496fd7a50599c7a4690f37a1d11fc7a139a3879dabf9979d19d9579c6e1e5787aa270787542a578528a9b77ee2a5177eaadbe77d69b0c77847aa876f5e16f76db9166769913c2764e0bb1763ea8a27620af4a760b516775972087757de2337531fa02
  | 7, 15 => 0x8d0828d18cda7ae08ca4959d8c9752d18c45dcaa8c29dbfb8c100ff08b6c59198b69f7c68b4d86d18b34e12e8b3459b08b28f2d38b134b5c8ae168cc8abea38f8a86f94d89e25dae899019d58978e3368917db7288dbb3e788da7c4f88b39b2f8833e5188806fcbe8798dab8879292ae8708c42986d66ad0868968738661d57a862eb526861768f7861356d1860b86cd85fbf51585c82d3d85b989438545886b8535391b852c90bc84fa739484caf75784c0d99384a7e4d5849a92298494e77a84892a81845158bc84364abf840b6a5d83e1956e83d9b16783b8309e834c68d9832aab258276c9a382416fc68225002681eee40981e834b681d732cf81993ad2
  | 7, 16 => 0x992f82ad9906979598b0e0e7988d9e86988ca5bb987c41c49868e8fa98499ffa98258ec297eb84fc97b13c1997aa1093972e299496ba3f3796b6c47a96ae39cf969b4e3a967348cc95b800f6956cecce9567415e955432da9525ca9494f8674c94d9c3b994c1853c94be526f94ba916e94a69819947a9722940464e393bf31f893929da1937f466c933b58dd932e17c392dabb0792bb7fcc92b83d7792b65140928cd973928cc080925348a2922b091a921e86c491d91511917f25d89158ae4b91412413911381e09100657e90e6b49490c90c5390856c1f90698cf5906109a3902107ad8fea47ad8f48cbcd8ecca2ca8e5a6b888d96e1848d93006c8d19591d
  | 7, 17 => 0xa4efba96a4ac5377a46fd009a45a4680a4426e44a4399734a409839ea3e51432a39b7738a3620f45a34a09d2a340381aa31d42dca2c37ca6a28f3fe7a27248e2a257f0a3a255667ba2253635a1abc5e3a1a81a39a13e4186a11ecd5ca0f5c316a0c9ad03a0500a51a04b5424a03ea3829feb8a5f9fdc06479fc482f69f8ce9f09f6343b49f2e077d9f2ba62a9f2044f69ef0ae029ecc0cae9ec5ff4f9e9e3f5a9e9a62e59e85ded69e364bf89e2e0d3e9e128db29de2b2fd9dd5ed1e9d9e55319d6e4aff9d339cb59ce9c4d59cb5a99f9c2e2b769ba58ebc9b72ca769b5665bd9b41751f9b27998f9b1a9f809b0b65c19aca7c6b9aab00829a2383de9950b092
  | 7, 18 => 0xb1d23b6fb1c4a4d7b1a46161b1584deeb1050b2db0dc09e6b0a2ad1ab094de2fb090cc09b072b456b04d074ab0060587aff48893afb593fdafa3eacdaf167c8aaebef7aaae835a0bae6caee6ae155ff6adf3faa7ade6e24fade43223add692ffad97f3abad6557c1ad1f2849ace4a56dacdcf476acc23724ac1433eaab494329ab119de2aa90d4c6aa288201aa233438a9f6de3fa9e61338a998c205a975bbc1a961d6ada9442f86a9361b30a8e1cf00a8c4097ba8a0edcaa83ce535a8318eb7a824cb7aa819e0fea7ff4159a7ad4c2aa7a48eb0a7a1be94a7449e9ea71d8833a6dd8d65a6c47a76a66dd3f8a6682758a5ecb77ea5979bbca566af81a5075f37
  | 7, 19 => 0xc1a430aac14f7dd3c14d8a2cc1271cc0c0881a6bc0806bc8bfa8c0c0bf7b456fbf758606beeed473bed64455bea15efabe168c93be069595bdb28d5dbc78db31bc6effe9bc2bea63bb8b58e2bb5bdca5badf3697ba98d11eba722178ba4b91ffba29d5bcb9ce7649b8c26931b81352e9b8041ca8b7f88bcab7c0b4eab7b6d14cb7aa2190b7983645b707e5fcb6e849ccb6af3980b683e02db63fff95b62ef4ddb6154f44b5fa55b4b5e6e499b5e1d607b58ab6b6b4ff1422b4ced17cb4cea322b4cb1d0cb4c8d7f7b4721b9bb3bba107b39f5fb0b329562eb30c33fdb30573e1b2dcfbb3b28b13ecb27cbddcb261be5cb251a042b2390516b1fb1397b1dad613
  | 7, 20 => 0xd0767ab1d075093bd017f842cffee8e8cfd5f182cf49dcbbcf211781cee44d4acecbc320ce432c1ecde52a15cdd25b0fcdb22e9fcd92fb51cd8c052dcd3c3ea3ccd9cccaccd2de63ccc7366dccab86d8cc9c4c50cbeb3588cb70823dcb55fdc0cad43ec7ca49a45ec996170dc9617798c9219bcec90832d4c90118f1c6fa480fc6c8527fc6c2ccfcc6796092c6756a2ec5f88955c5eea029c5a7be0cc57e5670c547f1a3c537b292c5249d65c4c58e22c49a7f29c46b2c76c423e5bac41a4e99c3bc5092c3a3bfafc38fa7b7c35e7b44c32e3078c31144ebc2f7d845c2becafac2a807b8c2946b33c28444e4c2175799c1fd3e67c1fa84bcc1b9d821c1b06dd3
  | 7, 21 => 0xde9985ebde3e3178de2d37f6ddf78c65ddd583ecddb63ddbdd5c7251dd00aceddcda4117dc45debadc0e76cbdc06d2f4dbe513bcdbb5690edb49d578db0e7c8cdaca7c82da9d32bcda8a3bceda8876f4da2786f4da143097d98b050ad94ca183d939be1ed932baa5d8e0b061d8b61b83d8218150d8057a92d7e143ecd77bfd75d703f32cd6d7b50cd6880d17d67a85d0d664916dd66297bad6336396d62c8e22d6287bfcd60bf0b2d5f31ce3d5e75cbbd5d3ffbbd5c4c4b6d56d1509d4edca59d4dfb633d4952488d4908502d43fc784d3ebc074d39b2bd9d277ec79d2221673d1faa87dd1f12eafd1d25a6dd19b00bcd1930521d190d63bd169684ad1134c3d
  | 7, 22 => 0xf7669828f70a450af703025cf65b12f8f6340fbef6138ea2f5aa32b6f4e48bf6f4e3e9bff4ca3beaf42651d5f3882654f34c995ff3056280f2c753e7f15a3c04f11319caf102faf3f0a7c503f091b912ef9be6c4ef8adeffee9084cbee84d0afee4b7d26ee291b93eddd87e4ed831c68ed4508a0ed06e05fecb210a1ec920c09ec19a7c0eb3e9355eadfa196ea1ecce7e9d54602e9616e72e91aac15e8819583e8810a7ce84d7b6ae82b08e5e70ac18fe6f89fb3e61e6ea4e5b9ec79e521a9cce51f1abde3a4c89ce26f49e3e266993ee25255fce202f6cde1648384e158ed26e0df4725e076bd3ce027a7d7dfa5f652dfa3dfb2df666651df63f2aedf2026b4
  | 7, 23 => 0xffc7283cfed12ea4fe5ed6f4fe5540effe3be044fcff277cfce1c171fcaab4d4fb541df3fb1521c8fa3b805afa1c31adf9443af2f9430b7cf8d74299f8c972d0f884a148f8463fdef80b1a4cf7e06321f7bfa5e5f7910c10f7895a22f76a0a60f76824be
  | 8, 0 => 0x1a5ae2b617df8944169f994f168620541648be0616070f8015f4d7fc15e6017315e25a191539c290151a546815149e0a149eb83014081f74138ed4f912ead080129f5c1912464e5c11c60f3d11ba208910ec6358103fde08103b7c560fc39ff30e826e0e0da9f7420da7773a0d90c7f70c210d860befe7560a5847fd096486e3094f366408d78e5c0862d29c08576e4207fa73df07eca4f407e892ce07e8919107d5da1506feed1806962994059fdbe10549dcae04c1da450497c297048c3c2f046226c204121ab003716197035fc8fa034b0cbe03347068032d319e030e1b3102d685cc027e0ee4011d0e70010c62db00dd09cc00a5460a0099a2ad008ea9b4
  | 8, 1 => 0x34c5cd8e33c28eda33983aef32f1426232a6d5df32a2c3b932224347321a4bb032093bc431b02e07315a643f3118976930c5b7a72fb96e202ee299352e9acdc22e7e50f12e631de52e21f15e2dbf3c842d884ff22c8c691d2c47bb942c311f3e2be2f66b2b9016a92b893e502b0e66b72ad0a87f2aa6d3952a4ce45c29b686602948aff328ce668e28b7996927ccb24726dce16d25b86ea62596b413255e3e8425578d5b23bff42123a4cbd622b01c32216ba5a620f32ad320995ea72087ce5f2066993c205b24961f6bb4471ef7d2141ee5277b1ee115551e8747c71dfa4f401caf53f21c9fb8681c18b4731b7a0faf1af4f5bf1aa720371a9be8021a740eff
  | 8, 2 => 0x55305ab253d6833253d2710c53acf51b5353e75e52f7944051bb1e40517f277e515ee44b5124e15150d81a7950d1db2c4eb4a31d4df53c2e4d2040ed4b5b62f94afeade24af3bae14ae633b34aaf72004a721fe549beca47491ac5ce491403914759e953473d0c94473a6d6a46f6501c42c2958b42b7c299421ce66941ace98541a8d75f416930a14138553f411b3222410f6d9e40df478240da37533ee533ee3eba76023e29db9c3e29a0223df127723d8fd2663c5db2713c47161b3b5520e63afc132938bc9a0638ba342238b948e338724f32385a316837fd800937fbc60137f964ae37d6617637c3c69837a2b8443651a86c35ce658335309ac2351866ce
  | 8, 3 => 0x7ba34c5e7b97860d7a7496fd7a34ec4b7837f71177dcded377d8ccad76db916676c52fa3753ef5ff7389b4f772b5be9471b40a4d70bcfe38704bbd7a700229c76f87452d6f7e0c196f02473e6eec8f546e8cab4f6e5a2bd76e339d926be287d86b65b13d6a41fa456a1ef56e697af0f569570a5168fdfc9468bb574b688996a6670b28396551d619645021d263fe5423639752e462ea65c3621a239e60d3104c601c351b5fb8c3165f94e0c95f1f42355f1a80d45e8538ff5da24bbf5ce482a05cdc74325bef23d25a739f0b5a5d02b55a4f33ca5a4b21a459d4c124596fe998595fc41f58ad7f6158257db85734396456b982d45690cc71565ffcf955b2a041
  | 8, 4 => 0xa46fd009a3f791a6a3bb6a1ba2127d26a0e318ba9e203e539e1c2c2d9e0a61599d567fd79d2125fa9d04b65a9cfba0a49c2b53ac9b69fd9698673463983d09fa9838f7d498376fd89820ded997b534c7952feed4950a424f94fb2d0c94ba75cd94a21f4f936f8f1b928cc0809100657e8f8211e88f4cba7b8f29042b8e9263b58c8ff2478bf35f968bc057d68abca4de8a86f94d8a3787048975e4d3892256a188c948e488a52a7788a1d0158888a55b87d9426087d87f788724b87a86473cb28600d5598545886b8484d21d84364abf830f8a3782e697e58276c9a3821bfcf6816f231b801820a47fe7816b7e0c21857db5f49f7cafcef07bf093ca7bd949a3
  | 8, 5 => 0xd8d87cded8d46ab8d85278c0d74fb966d67a85d0d52b4833cfe82d5fcde52a15cc810e23cb749463cb70823dcad43ec7ca954a31ca2f8855c855dca6c7deb737c7c45ba1c63ef365c63ae13fc5f1c135c547f1a3c4787839c423e5bac3c50194c3bec3bac28444e4c272a84dc1fd3e67c1a430aabffc5ad3bfb6f364bf1e6545bf194d68be4be670be29c006bd6ef61bbd4ea3e6b927a676b8c26931b839551db7ec2b29b6212b53b58ab6b6b3c82788b3489f2eb329562eb31c834db2d351c7b289c6c7b0e9db68b094de2fb090cc09ae0449f7acf01d6eaaba6852aa288201a93a21bca836d5b6a7a48eb0a7770905a6fe0cc9a5c11f00a566af81a4c213e2
  | 8, 6 => 0xfcbbbfd0fb7ddd8dfabd5329fa34cd5ef9ffdce8f9333602f7e06321f6958c61f5aa32b6f4f3e6cbf1e31620f1df03faf15a3c04f11319caf0eba6e6f0d2d317f0acec1ff07491b8edb3c4e8ed8b9052ecd0e4e3ecb210a1ec69fafcec65e8d6ea926777ea7c126de9f81cd6e8f2c6a1e891e4d3e86bbb61e60a3fb5e6062d8fe5295a92e4c50071e46bf2b4e379ab7de1a28330e027a7d7de3e3178dd19f036db8a2b3bdaf206d9daca7c82da8876f4
  | 9, 0 => 0xf5aa32b6e027a7d7cb749463cb70823dc28444e49d567fd77a7496fd6e8cab4f6e339d926551d619621a239e5bef23d23d8fd26630c5b7a7046226c2
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x5250c20200000000021010010553504300000000000a101000c5544c4300000000000a101000000000210100100531013020010151500300000c9544c830100000544c020200000000121020010d5250c302001015350030000000214c52000010d5250c3010000000012102000005250c20200000000021030000000012101000000000000200000544c82010000000012101000000001210200101525003000010d5250c301000c5524c4300000000000a101000c9544c830000000535082010008554484300000c9544c8301
  | 5, 1 => 0x101515003000010953508300000000000e102001095350830200000524c0201001015350030000000000021020010d5250c30200000000000020010553504300000000000210100000535082010010d5250c3030000000000001001015150030000000000000010010d5150c300000000000e1020010c5010d302000000000a101000000000210200000000000000000053508202000c1524c030000000000000020010d5250c30100109535083010000000000001000005350820100105525043000010953508301000c0540c1302
  | 5, 2 => 0xc9514c830000000544c020100109535083010000010505200000000000e102000005250c2020000000002102
  | 6, 0 => 0x181220000000000021010000003802200000000010d1030000000904201000000000e101000000180e20100000544c8201000000000000100000544c0202000000280e20100000000000010000000812203000005010d20300000058412000000000000001000000000e101000000000210200000204802000000000000003000005110d201000000180a20300000000121020000000000000000000000e102000000280e203000000001210200000540c12030000031441200000000000e102000000000a1000000000905200
  | 6, 1 => 0x514c02000000000000000000000480a2010000000012102000000281220000000514122000000000012103000005250c20200000525002000000000012103000000181220300000544c0200000000180e2020000003812203000000000000000000534802000000042109202000005010d20200000540c12020000040500203000000180220300000001041010000003802203000000180a202000000180e20100000029052000000000000001000005250c2010000000002101000004050020200000000121030000000000002
  | 6, 2 => 0x515002000000000000003000005250c20100000544c02030000000012101000000280e2000000003904201000000000210100000048c520000000000061030000000000001000000000e103000000588520000000304c0201000005250c20100000524c0202000005150020000000525002000000000006101000000390520000000304c0202000000181220000000535002000000000000002000005250c2010000005905200000000001210100000000000020000000041100000005350420000000000000010000000885200
  | 6, 3 => 0x100000544c020100000000121010000000000001000000010d10100000214412000000000000002000000181220200000000061000000040500201000000080a2000000000000003000000010d1010000003885200000005050820000000008122030000040500202000000000000000000018022000000040500202000000000000100000048412000000000000002000000000000200000214c5200000005250c202000000080e200000000000000100000304c0203000000000000200000000021030000000000002
  | 6, 4 => 0x210300000540c1202000000001210000000000121020000051109203000000000000300000000021020000000000003000000000000300000000021030000002802203000000000000200000000021010000000012101000000000000300000000000000000000000000000000080e2010000003802201000000000000300000405002000000000006103000000080e2020000000012101000005250c201000005110d201000000001210200000524c0200000005250c201000000000210200000000000030000000109102
  | 6, 5 => 0xe10200000000000030000000012100000000381220200000000061020000000006102000000480220000000000000020000000000001000000000000100000515002000000000002103000005010d2020000000000002000005010d203000004350c201000005110d201000000280e20000000511092010000000105100000000081220100000524c02030000000012101000000000210100000544402000000040500203000000000000300000544c0201000000181220000000028122030000000012102000000280e202
  | 6, 6 => 0x480220300000405002020000000000002000005150820000000028122020000003812201000000000e101000000080620000000000000020000050504200000000001210000000401012000000000000000000004010120200000000c9101000000000000200000000000020000051402200000005010d20300000038122010000000002101000005110920200000540c120200000000000010000054484200000000000000100000000021030000003802201000000081220000000544c4200000000180e2000000052504200
  | 6, 7 => 0x2102000000080e20200000524c42000000000002100000005250c20200000001051000000000012101000000000e102000004310d20100000000061020000000000000000000001210200000510122010000000000001000000000a103000000000000300000000121010000021505200000005150c2000000000012102000005250c202000000000210100000524c02010000003812202000000010410100000524c0202000000000a103000005010d202000000000610200000008062010000000041100000000080a201
  | 6, 8 => 0x18022000000040500201000004310d201000000000e101000000080620200000535082020000000002103000000081220100000001051000000000000000000005350820200000018022030000053508202000000000210300000000021000000000904201000000180e20000000008852000000000012101000000000000000000038022020000000002103000000000e102000000000210100000000061000000000012100000000381220000000000000030000000002100000005048420300000000121030000000002102
  | 6, 9 => 0xa10200000000000030000003885200000005150020000000405002030000000002102000005010d2020000042508200000000000e1000000005904201000000000e102000000380a20000000315052000000040500202000000080e20100000000000030000000000002000000001210000000000121030000000000002000000001210000000204802020000000012103000004310d203000004350c201000000000000200000000061010000001802201000000000a10100000405002010000000012103000000180a203
  | 6, 10 => 0x2000004350c2020000000806200000000000e103000000000e102000000180220100000000121020000000012102000000180e201000000280e201000000000000100000524c02030000000000003000000180e2020000000006102000000004110000000000000000000054480200000005250c2030000000000002000000001210000000038412000000040101203000005150020000000000851000000040500200000000000e1000000040500200000000000000300000540c120300000039042010000001812203
  | 6, 11 => 0x5350020000000000021020000000000001000000000210100000401012010000053480201000000080a202000000000000000000008122010000000000003000005101220100000000000030000053508201000004010420200000535002000000001812201000000280220300000214c5200000005110d2010000000000000000005250c20300000000000000000001812203000000480220000000544c020000000540c12030000001812201000000000210000000000061020000053480201000000000610300000544c8201
  | 6, 12 => 0x40500201000005110920300000000000020000000000001000000000a10200000000021000000000000000000004010120100000000021010000003812201000000010c1010000053101202000000000000000000008122000000000012101000000000000100000405002010000000000002000000000000100000028122030000021505200000000000e1000000000000001000000180e200000000080620200000514c0200000000000000300000000c01030000000000001000000001210300000008122000000000000000
  | 6, 13 => 0x405002000000041504200000000000610300000038122000000000002100000000010c1020000040101201000000000a10200000001051000000053500200000000000a1030000031485200000005250c2000000000012101000000480220100000028122030000000806201000000180e20200000544c020100000304c0202000000000a102000000010410100000038122000000000812201000000480220300000540c1203000000384120000000000000020000000002101000000000000200000000000000000004885200
  | 6, 14 => 0x100000000021030000000000001000005250c20000000540c12030000000002101000005250c203000000000210300000514c820000000048022010000003802200000000081220000000001081020000000002103000000180e20100000018122000000000000000000000280e201000000081220300000000121020000000012102000000080a202000000090520000000000121000000003812201000000000210000000524402000000000000001000000000e10100000524c020000000544c02020000000000002
  | 6, 15 => 0x4010120000000000021020000000002100000000480e20200000514122000000000002100000004010120000000544c820000000544c020000000000000010000000012100000000181220100000000021010000000002103000005250420000000544c0203000000000a10300000008122020000000000002000000001210300000515002000000000000001000005010d202000005250c2010000000012101000000000610000000000000000000051109201000000280e202000004010120000000000121030000000000001
  | 6, 16 => 0x59042010000010440200000004010120000000000061000000000000002000005140220000000000000010000000000001000000484120000000018122010000040500201000000000000100000000061010000000012103000000001210000000544c0202
  | 7, 0 => 0x18122010000000002100000000380620000000000c91010000000104102000000000a10100000028122010000000000003000000000210300000000c51000000000100102000000010d103000000000610000000000000030000000002101000000010910100000000121020000000006102000000010d103000000000210200000000000000000000905200000000004110000000000000020000000104103000000000a1020000000002102000000010110000000000c01020000000101101000000280e2000000002812203
  | 7, 1 => 0x105100000000000210100000038122010000000000000000000000000200000001091000000000000001000000000000100000000021010000000000002000000000e10200000000000010000000012103000000000a100000000281220200000000000020000000012102000000000000300000000c9100000000000a1030000000109101000000000e102000000000000200000000021020000000012103000000000e10100000104c520000000008122010000000812200000000000000100000001091000000000006101
  | 7, 2 => 0xe1010000000081103000000000e100000000010910000000000851000000000002103000000181220000000001001020000000002100000000000a1020000000000000000000000210000000000021010000000041100000000000000300000000000000000040500201000000010010200000000c5100000000000a1000000000012103000000000000000000000c9101000000380a201000000000a1000000000101101000000000000000000000000030000000108101000000000210000000000811030000000109101
  | 7, 3 => 0x300000000c5100000000000610200000000000010000000000001000000004010300000000021010000000100100000000000e102000000000a100000000000210000000000000020000000000003000000000e102000000000000200000000121020000000000000000000000e100000000000a1020000000000003000000000a10000000000c11030000002812202000000000a102000000000e1010000000006100000000000210000000000000000000000104101000000000e100000000001210300000000c1100
  | 7, 4 => 0x3000000000a101000000008010100000000121020000000812203000000080e20200000000c9102000000000000000000000811030000000002101000000000210000000018122000000000002103000000000e10000000000411000000000100103000000001210100000000c1103000000010d10300000000021020000000081102000000010d100000000000610200000000121000000000109101000000000e10200000000c41030000000100102000000000000100000038122000000000002101000000000a102
  | 7, 5 => 0x10d1020000000012103000000000e10200000000401010000000012101000000001210300000000000030000000006102000000010010100000000121030000002802202000000000a1010000000012102000000000000100000001091020000000081102000000000e1020000000000003000000000e101000000180a20100000000121010000000100103000000010d10100000000121010000000040103000000010910200000000c010200000008062000000000006101000000000210200000000000010000000002100
  | 7, 6 => 0xc110200000038122010000003812200000000180e20100000000021030000000002100000000010d1030000000806200000000010110100000001091020000010485200000000000000000000000121030000000000003000000080e2000000000000003000000001210100000000121000000000085100000000000000200000000c9103000000000210000000000000030000000012100000000000e10000000001051000000000012100000000390520000000000021010000000000003000000010010000000000c9102
  | 7, 7 => 0x10910300000000c91000000002812202000000001210100000000121020000002812202000000080e200000000000000300000000021020000000002101000000180a20200000000c1102000005010d203000000000e100000000000000000000038022010000000006102000000000e101000000001210300000000021030000000012101000000000e101000000008110100000000c110200000008122010000000000003000000000000200000000000000000000000001000004050020200000000121010000000002101
  | 7, 8 => 0x80a2030000000002103000005250020000000000c510000000000000030000000100101000000008010100000000000020000000000003000000080e20100000001041030000000002101000000000210300000000000000000000002101000000000210000000000c110000000000021020000000000002000000000a10300000000000000000000000001000000010d1030000000002101000000000210000000000c9101000000001210000000000021030000000002100000000000e10100000000c91030000000000002
  | 7, 9 => 0x3000000180e2000000000012102000000010110200000001001010000000012100000000001210200000000000020000000101100000000000a1000000000002100000000000e101000000000000100000000000010000004885200000000000a103000000000a101000000001210200000000c1103000000001210000000000c91010000000012102000000010010300000000021010000000000003000000004010100000001091010000000012102000000000a103000000000e10200000000000010000000000001
  | 7, 10 => 0x8122010000000000003000000010010200000001001000000000109100000000000210200000001011020000000105100000000080e20200000000000030000000000002000000008110000000000c1101000000000210000000000000010000000012102000000010110100000000c91020000000000003000000010110300000000121020000000081100000000000e10200000001011030000000000001000000000a102000000010910300000001091020000000040101000000010d10200000018122010000000080101
  | 7, 11 => 0x81101000000010510000000000061000000000012101000000008410300000000811000000040500200000000000610000000000c010300000001001030000000006102000000010410100000000021030000003812201000000000210300000000c9101000000000a10300000000c0102000000000e1010000000006100000000000a100000000000e10000000001091010000000002102000000010910300000000811000000000081103000000000a1010000000012100000000004010200000001011000000000012102
  | 7, 12 => 0x210000000000000010000000085100000000000000000000000021000000000000000000000010510000000000000020000000012101000000001210000000000c01020000031485200000000480220200000000c110300000000000000000000012103000000180a200000000001210300000000401030000000000003000000000e101000000010010000000405002000000000006101000000010110000000000000030000000100102000000000a1010000000812200000000281220000000000021010000000002102
  | 7, 13 => 0xe100000000080e2010000000806202000000000a10200000000000000000000006102000000000000200000000121010000000002100000000010010200000000021010000000100100000000010c10100000008122000000000081103000000000000100000000061000000000000002000000000e101000000000610100000000c9101000000000e10300000000c9102000000000e102000000010910100000000000000000000081100000000000000100000000061000000000109101000000000e1010000005905200
  | 7, 14 => 0x10d100000000000a102000000010910000000000121010000000012102000000000000000000000000020000000012102000000000000200000000c11010000000002100000000000e103000000000a10000000000121010000000002102000000010d102000000000000100000000000000000000101100000000001210100000001041030000001812202000000000000200000000c110100000001001000000040500201000004050020000000001051000000000000002000000010110200000000000030000000101102
  | 7, 15 => 0xc11020000000000002000000010d100000000000e10200000000c91020000000012100000000001210300000038122010000000080100000000000000200000000000010000000040102000000081220300000000000020000000000002000000000e10000000000000020000000002101000000004110000000000021000000000006101000000000000200000000c91000000000000003000000000e102000000000a101000000000000300000001011000000000012101000000010c10200000000000010000000012103
  | 7, 16 => 0x3812200000000010d1010000000000003000000000e1020000000000002000000001210200000000000030000000000001000000000e1010000000006102000000010410100000001091000000000006101000000001210000000000021010000000104101000000001210000000000000010000000002100000000004110000000000021010000000012100000000000000200000000021030000000109100000000000a10200000001001010000000012103000000001210300000000000030000000104102
  | 7, 17 => 0x10d10000000000021030000000080103000000000000000000000c91000000000109103000000000000300000000c91030000000000001000000000e1000000000006100000000001210100000000c9103000000000000200000000851000000000012101000000000210100000000021010000000002101000000000000000000000021000000000012100000000000e10300000000000000000000012102000000010110200000000c110200000000c510000000000c1100000000001210200000000000030000000000003
  | 7, 18 => 0x10000000002100000000001210100000001011000000000000001000000010c101000000000610200000000c110300000000021020000000012100000000000a100000000000000200000000021000000040101200000000180e2020000000012100000000080e203000000010010100000515002000000000000001000000000210200000000121010000000006101000000010c10100000000411000000000100103000000000000300000000811030000000012100000000001210000000000000010000000002101
  | 7, 19 => 0x10d101000000000000100000000061030000000104102000000000210000000000121000000000002102000000000e103000000080a2030000000002103000000000000300000000061030000000000003000000000e100000000000000100000000c1100000000000610200000000c9100000000000e101000000000e103000000180e2030000000002100000000000e102000000000000100000000061030000000006102000000000e10300000000000010000000000001000000000610000000405002010000000002102
  | 7, 20 => 0x210100000018122000000000012102000000000000100000000121010000000012102000000000210000000000021010000000000002000000000a102000000000a100000000000a10100000000061000000000002101000000010410100000000000010000000012101000005110920300000000121020000000104101000000010c10100000000000010000000100100000000000e101000000000e100000000001210200000001051000000000105100000000080a200000000010410100000000121000000000002100
  | 7, 21 => 0xa103000000000000000000000c1103000000000e1010000000002102000000000e1010000000002100000000000e100000000001210100000000000000000051012201000000080e20200000018022010000000006101000004010120300000000121020000000002100000000000610100000001001000000000100102000000000e10100000001011010000000109100000000010910100000001011000000000100103000000010d10300000000000020000001812201000000010010000000000000010000000100101
  | 7, 22 => 0x411000000000100103000000000000000000008062010000000000000000000010d100000000008110000000000c1101000005110d2010000000000003000000000e1020000002812202000000000000000000000021000000040101201000000000000000000000121020000000000003000000010c103000000010c1010000000000000000000080a202000000000610100000000c91020000000012101000004010420200000000000000000000081101000000000e102000000480e2010000000012100000000000e101
  | 7, 23 => 0x380a2000000001812203000000001210100000000000020000000040102000000000000000000001011000000000000002000000381220300000000000000000000006103000000000e101000000001210000000000c91030000000109102000000000e1030000040500200000000001210100000000000010000000012102000000001210100000000021010000000084101000000000000000000038022000000000000002000000000e10100000000061000000000002103000000000000000000000000020000000000002
  | 7, 24 => 0x80e20200000059042010000000000001000000000e101000000180a200000000000000000000000c91000000000002103000000000a1020000000012100000000000e101000000001210000000008062020000000105100000000080620200000000401010000000080101000000000210000000000021030000000104100000000010d10200000000000000000040500200000000008110300000000000000000000002103000000000000000000000000030000000000001000000000210100000000000030000000105100
  | 7, 25 => 0x121000000000000000000000010d102000000000000000000000c9102000000001210100000001041020000000002103000000010410300000000411000000000000000000000008510000000000c11000000000012101000000000e1000000005885200000000010110000000000021030000000012103000000004010200000000121030000000002103000000000e1020000000100100000000081220300000000801030000000041100000000000e101000000010c103000000010d10100000000061010000000085100
  | 7, 26 => 0x1812200000000000a1020000000002100000000180e20100000000000010000000002102000000280e20100000000121010000000101102000000000610000000001001000000000006102000000000a102000000010d100000000000610000000001081000000000000003000000280e2020000000109103000000000610000000000121020000000012101000000000000000000000c51000000000006100000000010d102000000280e2000000000000000000000001210100000000061010000000002101000000010d101
  | 7, 27 => 0x80e20100000000000020000000012101000000000000100000000c11020000000000003000000010910200000000021030000000012101000000000000200000000021020000000012101000000000a10300000000121000000000002103000000000210100000000000020000000100102000000008110300000000021020000000806201000000000a103000000000610300000000c9100000000010d103000000000a10200000001001010000000101100000000280e203000000000e10300000000121000000000000002
  | 7, 28 => 0x21030000000002102000000010110000000000c11000000000084103000000000210200000018122010000000040100000000004110000000000c9100000000384120000000000061020000000012100000000180e2020000000012100000000000000200000001091010000000002101000000000e101000000000210300000000121030000000100101000000000e100000000000a101000000008110100000304c920100000001001010000000812202000000000000000000000c910100000000000030000000000003
  | 7, 29 => 0x210000000048062000000000002101000000000210100000000811030000000002102000000004010100000000000010000000100101000000080620000000000021010000000012100000000000210100000000c11000000000904201000000000210000000000c910100000000000030000000012100000000000e102000000080e2000000000000001000000000610300000000121010000000006100000000000e103000000004010200000000121010000000000001000000010010100000000000010000000006102
  | 7, 30 => 0x3000000080e201000000080e200000000001210100000000411000000000101101000000180e20100000001051000000000105100000000280e201000000000a10100000000021010000000000003000000000a10000000000c91030000000002101000000000210000000000c110100000000021000000000000000000000000e10200000000000010000000000000000000010010000000028122000000000012101000000001210200000000121010000000002102000000010510000000001011020000000012100
  | 7, 31 => 0x381220300000000121020000000006101000000001210200000000c010100000000021000000000012100000000080a20200000000021010000000101100000004050020300000000021020000000002101000000080a20200000000121020000000100100000000001210000000038122020000000012100000000000000000000000121010000000012100000000010d1010000000006102000000000a1020000000002100000000280e20200000000121030000000000003000000010510000000000411000000000002101
  | 7, 32 => 0x30000000100101000000008510000000000000030000000000000000000180e2000000000012103000000000000300000540c1203000000001210200000000000000000000885200000000010d1000000003904201000000000e100000000010d1020000000109102000000000000100000000021020000000105100000000000000000000000061030000000012100000000010110300000000411000000000000000000000001210300000000000010000000012100000000008410100000000061000000000104101
  | 7, 33 => 0x2000000000610200000215052000000000002102000000000e1010000000002102000000001210000000048022010000000085100000000010410200000000121000000000012101000000000a10300000001001020000000012101000000000000100000000000000000000109103000000004110000000000061010000000100100000000000e100000000000610100000000411000000000806201000000000a10200000000c9101000000000e101000000000000000000000000000000000006100000000000e101
  | 7, 34 => 0x12103000000280e202000000000e101000000010d102000000000210300000000c11000000000000003000000010d10000000000061000000000000001000000000210300000001011030000000006101000000081220100000000021010000040500201000000000e103000000001210200000000000020000000101101000000004110000000000121020000040500203000000010510000000000121010000000002102000000001210000000000c9102000000080e2010000000812200000000000e1010000000000002
  | 7, 35 => 0x8062020000000006101000000000000000000000411000000000002101000000181220000000000021010000000012102000000000000300000000061010000003812202000000000a100000000010d1000000000000000000000001210100000000000030000051412200000000000a103000000000210100000018022030000000109101000000010d1030000003802203000000001210000000000000000000000000002000000000610300000000c9100000000000e100000000000210100000000021010000000002100
  | 7, 36 => 0x180a20200000000c91010000000000003000000000e10200000001001010000000101100000000001210100000000c510000000001041010000000012100000000000000200000514022000000000012100000000000210300000405002020000000012101000000180e202000000010d101000000010010100000000061000000000012100000000000e10200000001041010000000812202000000010c1030000000812202000000001210100000000021010000003885200000000000000200000000000000000000100101
  | 7, 37 => 0x108103000000000210000000038122010000000101100000000000210000000001011020000000012103000000001210100000000121000000000012102000000080e20000000001001010000000012101000000001210000000001051000000000000003000000000000300000000000000000003812200000000010010100000001051000000000104101000000000210300000001041010000000000003000000000000300000000c110200000000121010000000105100000000000210000000000000020000000000000
  | 7, 38 => 0x2103000000001210100000000021000000000000000000000010410100000000851000000000006100000000000210000000001051000000000000000000000000e101000000000a103000000000210000000000061030000000012100000000000000100000000021000000000000001000000000e1030000000000001000000000000100000000021010000000104101000000081220100000000801020000000002100000000000210200000000c11000000000101103000000004110000000000411000000000006100
  | 7, 39 => 0x2102000000180220000000000000010000000012101000000010410100000000c9101000000001210100000000000010000051412200000000010810200000000021020000000002103000000010910200000000121030000000002102000000008510000000000000000000000002100000000000a10100000000021010000003812202000000000610300000000401020000000012100000000000e101000000000e10300000000021010000000012102000000000e101000000010010200000000021000000000012102
  | 7, 40 => 0x4010100000018122020000000002103000000000210100000001011000000000104101000000000a103000000180e201000000001210000000000121000000000002102000000180a2000000000006103000000010410200000000000000000000012102000000000210200000000000000000000100102000000001210000000000c9101000000000000100000008062010000000108102000000000e1020000000041100000000000000000000000000020000000002102000002150520000000000021010000000041100
  | 7, 41 => 0xc010100000001011010000000109101000004050020100000000851000000000002100000000000610100000001011030000000012103000000010110000000000021010000000105100000000001210100000000c91000000000012100000000280e200000000010110200000000021000000040500200000000010110100000000061000000000002102000000000000000000001001010000000085100000000001210000000000000010000000000001000000000000200000001051000000000040103000000080e201
  | 7, 42 => 0x610100000000c910000000000000010000000012101000000000000200000000000010000000012101000000280e201000000280e20000000000121010000000012100000000081220100000000000020000000040101000000000610100000000000010000000002100000000001210100000000411000000000006100000000010510000000000000010000000012101000000004010100000000000030000000012100000000001210100000000061010000000012103000000008510000000000811020000000000000
  | 7, 43 => 0x2101000000000000000000000021010000000812200000000010510000000001001010000000000000000000480220000000000000010000000000001000000180a20200000000000010000000000002000000180a20200000000021000000000101100000000001210000000000021010000000002100000000004110000000000021010000000012102000000010010100000000000000000040500202000000000610000000405002020000000002101000000010d100000000000210100000000c91010000000002100
  | 7, 44 => 0x10000000105100000000280e2010000000002101000000000000100000000121030000000000001000000010410100000000000010000000012100000000000210000000001091020000000002101000000000a10200000000121010000040500201000000000e102000005101220100000001011000000000100101000000010510000000000021010000000041100000000001210300000000c4102000000480a200000000000000000000000000030000000101103000000010510000000008062000000000012101
  | 7, 45 => 0x18122020000000006101000000010410300000000121000000000002100000000010110100000000000000000000006101000000001210000000001041010000000100100000000584120000000000021010000000040101000000000610100000000000010000000000001000000000000100000000000000000000002102000000080620000000000000000000000000003000000181220100000000121010000000012101000000010d10200000000121000000000000001000000000000100000000851000000000000000
  | 7, 46 => 0x100101000000010010100000000c010200000000000010000000000001000000004010100000001001010000000002100000000000000000000008122000000000000000000005140220000000000021000000000006103000000000210000000000000010000000002100000000010410100000048412000000000002100000000181220200000000061000000000100101000000000e1020000000002101
  | 8, 0 => 0x10d101000000000a10100000000000000000000002100000000000000300000000c110100000000c110000000000c91000000000000002000000000a1020000000100101000000000a10000000000000030000000040101000000000000200000000401020000000000003000000000e1020000000101103000000000210200000000000030000000000003000000000000000000000c910000000000000010000000000002000000000000100000000000020000000002102000000000000300000000000010000000000003
  | 8, 1 => 0x2000000000e10300000001051000000000000003000000000000300000000000020000000002100000000001210300000000000020000000000002000000001210000000000c1103000000000e10200000000c11020000000000001000000004110000000000061020000000006102000000000000300000000021010000000000003000000001210000000001011020000000000000000000000210000000000021010000000000001000000010d1030000000002101000000001210100000000401020000000006101
  | 8, 2 => 0x10410200000000811010000000000000000000000000200000000021010000000000001000000008110000000000061000000000109103000000000000000000000811020000000012102000000000e101000000010010000000000851000000000000003000000000a102000000000000200000000811000000000012103000000000210100000000021000000000006101000000000a101000000000000200000000c1101000000010010000000001051000000000002102000000000e10000000000021020000000000002
  | 8, 3 => 0x101100000000000000200000000021010000000000001000000000e101000000000e10000000000c11000000000040101000000000000200000000000020000000000001000000000000000000000000000000000000003000000000000000000001011000000000000002000000010d10300000000000000000000000001000000000000100000000000020000000000001000000010d1010000000000000000000000000000000000061000000000000001000000010010300000001041010000000000000000000000e100
  | 8, 4 => 0x4110000000000061010000000101102000000000000200000000121000000000101102000000000000300000001091000000000085100000000000000200000000000030000000081101000000000000200000000c9102000000010d1020000000040102000000004010200000000411000000000109100000000000000000000000c910100000001041020000000101101000000000a102000000000000100000000c11030000000000002000000000a102000000010d102000000000000200000000000020000000000003
  | 8, 5 => 0x30000000000001000000008510000000000121020000000012102000000000000100000001091030000000006102000000010d100000000010d1030000000002100000000000000100000000000010000000002100000000010110100000000121030000000000002000000000000200000000851000000000002102000000001210100000000021010000000002100000000010d101000000000e1010000000040101000000001210000000001001030000000012102000000000000200000001091010000000000001
  | 8, 6 => 0x41100000000000000100000000000000000000100102000000000000000000000000010000000000000000000008110100000001041010000000000001000000001210100000001091020000000000000000000010910200000000000020000000000000000000000e100000000000000000000000000030000000000003000000010d101000000010d1000000000002102000000010d10000000001001010000000000003000000001210200000001001030000000000000000000000210300000000000010000000000001
  | 8, 7 => 0x1000000000000200000000000010000000040102000000001210200000000021010000000002100000000000a10200000000811000000000104101000000000e10100000000c91010000000000002000000004110000000000000020000000101101000000000610100000000c9100000000010d1010000000002100000000000000200000000000010000000000002000000004110000000000000020000000000002000000004010100000000000000000000104102000000010410200000000000000000000000001
  | 8, 8 => 0x21010000000006100000000010010100000000000010000000012100000000000000200000000c51000000000012102000000001210200000000c110100000000000020000000100100000000000000000000000c91010000000081103000000000000100000000811000000000000001000000010d1000000000002103000000010510000000000851000000000012101000000000000300000000000000000000101102000000001210100000000851000000000081101000000001210000000000000020000000000000
  | 8, 9 => 0x100000000000000000000002100000000010010100000001011010000000101100000000000a100000000000000100000000000020000000000001000000010d1010000000006100000000000000100000000c1100000000004010100000000000000000000000000000000010410100000000000010000000101100000000001210100000001001020000000000000000000010010200000000c1102000000001210200000000021020000000109102000000000000000000001091020000000000001
  | 8, 10 => 0x61000000000000001000000000e1020000000000001000000000000000000000c9103000000000210100000001041010000000012101000000000000100000000021000000000081102000000000000000000000021010000000000001000000010110100000000000010000000101100000000001210100000000121000000000105100000000000000000000000c910100000000000030000000000000000000010410200000000121000000000000002000000008110300000000000020000000000000000000000e102
  | 8, 11 => 0xc910100000000c9100000000004110000000001091000000000012101000000000000000000000c9100000000000210100000000c910200000000000010000000000000000000000000100000000000000000000105100000000010110000000000c11030000000000001000000010410100000000000000000000000002000000001210100000000000010000000000000000000010010100000001011010000000000000000000000000000000000021020000000002102000000001210000000000000030000000101103
  | 8, 12 => 0x100000000000010000000000001000000000000000000000000010000000000000000000000000100000000c9101000000000000000000000000010000000000001000000010510000000001001000000000085100000000000210200000001001000000000000001000000000000000000000121010000000012100000000000000000000000811020000000081102000000010510000000000061020000000000000000000000000000000000121000000000000001000000000000000000000121000000000000001
  | 8, 13 => 0xc91030000000000001000000001210100000000c9100000000000000100000000c9102000000000210000000000000020000000000000000000000000200000001001010000000100100
  | 9, 0 => 0x10000000000001000000000000000000000000000000000000001000000000000100000000000020000000000002000000000000100000000000000000000000000000000000000200000000000030000000000003
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 12 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_n6 roots_n6 8 s ws hint
  | 1 => checkCutEntry dom_n7 roots_n7 8 s ws hint
  | 2 => checkCutEntry dom_n15 roots_n15 8 s ws hint
  | 3 => checkCutEntry dom_n21 roots_n21 8 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 52 (i % 32))
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_n22 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_n6 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_n7 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_n15 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_n21 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_n22 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_n22 == dom_n22) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u nn ys} (h : RunK dom_n22 goalM u nn ys) : RunK dom_n22 goalM u nn (ori ys) :=
  pickMin_runK 0 ys h symsG ys (hk 0 ys) symsG_ok h

def ZK (s : Nat) (nn : Bool) := barK dom_n22 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s nn
private theorem zk0 : ∀ i, 0 ≤ i → i < 0 → ZK 0 false i = true := by omega
private theorem zk1 : ∀ i, 0 ≤ i → i < 0 → ZK 0 true i = true := by omega
private theorem zk2 : ∀ i, 0 ≤ i → i < 0 → ZK 1 false i = true := by omega
private theorem zk3 : ∀ i, 0 ≤ i → i < 0 → ZK 1 true i = true := by omega
private theorem zk4 : ∀ i, 0 ≤ i → i < 0 → ZK 2 false i = true := by omega
private theorem zk5 : ∀ i, 0 ≤ i → i < 0 → ZK 2 true i = true := by omega
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem zk6 : ∀ i, 0 ≤ i → i < 1 → ZK 3 false i = true :=
  span_ok (by decide +kernel : span (ZK 3 false) 1 0 = true)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem zk7 : ∀ i, 0 ≤ i → i < 1 → ZK 3 true i = true :=
  span_ok (by decide +kernel : span (ZK 3 true) 1 0 = true)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem zk8 : ∀ i, 0 ≤ i → i < 1 → ZK 4 false i = true :=
  span_ok (by decide +kernel : span (ZK 4 false) 1 0 = true)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem zk9 : ∀ i, 0 ≤ i → i < 1 → ZK 4 true i = true :=
  span_ok (by decide +kernel : span (ZK 4 true) 1 0 = true)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem zk10 : ∀ i, 0 ≤ i → i < 26 → ZK 5 false i = true :=
  span_ok (by decide +kernel : span (ZK 5 false) 26 0 = true)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem zk11 : ∀ i, 0 ≤ i → i < 48 → ZK 5 true i = true :=
  span_ok (by decide +kernel : span (ZK 5 true) 48 0 = true)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem zk12_0 : ∀ i, 0 ≤ i → i < 128 → ZK 6 false i = true :=
  span_ok (by decide +kernel : span (ZK 6 false) 128 0 = true)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem zk12_1 : ∀ i, 128 ≤ i → i < 155 → ZK 6 false i = true :=
  span_ok (by decide +kernel : span (ZK 6 false) 27 128 = true)
private theorem zk12 : ∀ i, 0 ≤ i → i < 155 → ZK 6 false i = true := range_split (zk12_0) zk12_1
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem zk13_0 : ∀ i, 0 ≤ i → i < 128 → ZK 6 true i = true :=
  span_ok (by decide +kernel : span (ZK 6 true) 128 0 = true)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem zk13_1 : ∀ i, 128 ≤ i → i < 256 → ZK 6 true i = true :=
  span_ok (by decide +kernel : span (ZK 6 true) 128 128 = true)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem zk13_2 : ∀ i, 256 ≤ i → i < 298 → ZK 6 true i = true :=
  span_ok (by decide +kernel : span (ZK 6 true) 42 256 = true)
private theorem zk13 : ∀ i, 0 ≤ i → i < 298 → ZK 6 true i = true := range_split (range_split (zk13_0) zk13_1) zk13_2
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem zk14_0 : ∀ i, 0 ≤ i → i < 128 → ZK 7 false i = true :=
  span_ok (by decide +kernel : span (ZK 7 false) 128 0 = true)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem zk14_1 : ∀ i, 128 ≤ i → i < 256 → ZK 7 false i = true :=
  span_ok (by decide +kernel : span (ZK 7 false) 128 128 = true)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem zk14_2 : ∀ i, 256 ≤ i → i < 384 → ZK 7 false i = true :=
  span_ok (by decide +kernel : span (ZK 7 false) 128 256 = true)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem zk14_3 : ∀ i, 384 ≤ i → i < 418 → ZK 7 false i = true :=
  span_ok (by decide +kernel : span (ZK 7 false) 34 384 = true)
private theorem zk14 : ∀ i, 0 ≤ i → i < 418 → ZK 7 false i = true := range_split (range_split (range_split (zk14_0) zk14_1) zk14_2) zk14_3
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem zk15_0 : ∀ i, 0 ≤ i → i < 128 → ZK 7 true i = true :=
  span_ok (by decide +kernel : span (ZK 7 true) 128 0 = true)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem zk15_1 : ∀ i, 128 ≤ i → i < 256 → ZK 7 true i = true :=
  span_ok (by decide +kernel : span (ZK 7 true) 128 128 = true)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem zk15_2 : ∀ i, 256 ≤ i → i < 384 → ZK 7 true i = true :=
  span_ok (by decide +kernel : span (ZK 7 true) 128 256 = true)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem zk15_3 : ∀ i, 384 ≤ i → i < 512 → ZK 7 true i = true :=
  span_ok (by decide +kernel : span (ZK 7 true) 128 384 = true)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem zk15_4 : ∀ i, 512 ≤ i → i < 640 → ZK 7 true i = true :=
  span_ok (by decide +kernel : span (ZK 7 true) 128 512 = true)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem zk15_5 : ∀ i, 640 ≤ i → i < 768 → ZK 7 true i = true :=
  span_ok (by decide +kernel : span (ZK 7 true) 128 640 = true)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem zk15_6 : ∀ i, 768 ≤ i → i < 896 → ZK 7 true i = true :=
  span_ok (by decide +kernel : span (ZK 7 true) 128 768 = true)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem zk15_7 : ∀ i, 896 ≤ i → i < 948 → ZK 7 true i = true :=
  span_ok (by decide +kernel : span (ZK 7 true) 52 896 = true)
private theorem zk15 : ∀ i, 0 ≤ i → i < 948 → ZK 7 true i = true := range_split (range_split (range_split (range_split (range_split (range_split (range_split (zk15_0) zk15_1) zk15_2) zk15_3) zk15_4) zk15_5) zk15_6) zk15_7
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem zk16_0 : ∀ i, 0 ≤ i → i < 128 → ZK 8 false i = true :=
  span_ok (by decide +kernel : span (ZK 8 false) 128 0 = true)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem zk16_1 : ∀ i, 128 ≤ i → i < 197 → ZK 8 false i = true :=
  span_ok (by decide +kernel : span (ZK 8 false) 69 128 = true)
private theorem zk16 : ∀ i, 0 ≤ i → i < 197 → ZK 8 false i = true := range_split (zk16_0) zk16_1
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem zk17_0 : ∀ i, 0 ≤ i → i < 128 → ZK 8 true i = true :=
  span_ok (by decide +kernel : span (ZK 8 true) 128 0 = true)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem zk17_1 : ∀ i, 128 ≤ i → i < 256 → ZK 8 true i = true :=
  span_ok (by decide +kernel : span (ZK 8 true) 128 128 = true)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem zk17_2 : ∀ i, 256 ≤ i → i < 272 → ZK 8 true i = true :=
  span_ok (by decide +kernel : span (ZK 8 true) 16 256 = true)
private theorem zk17 : ∀ i, 0 ≤ i → i < 272 → ZK 8 true i = true := range_split (range_split (zk17_0) zk17_1) zk17_2
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem zk18 : ∀ i, 0 ≤ i → i < 13 → ZK 9 false i = true :=
  span_ok (by decide +kernel : span (ZK 9 false) 13 0 = true)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem zk19 : ∀ i, 0 ≤ i → i < 18 → ZK 9 true i = true :=
  span_ok (by decide +kernel : span (ZK 9 true) 18 0 = true)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem zk20 : ∀ i, 0 ≤ i → i < 1 → ZK 10 false i = true :=
  span_ok (by decide +kernel : span (ZK 10 false) 1 0 = true)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem zk21 : ∀ i, 0 ≤ i → i < 1 → ZK 10 true i = true :=
  span_ok (by decide +kernel : span (ZK 10 true) 1 0 = true)
theorem checked : ∀ s ≤ 10, ∀ nn : Bool, ∀ i < NN (kIdx s nn), ZK s nn i = true := by
  intro s hs nn i hi
  interval_cases s <;> cases nn
  · exact zk0 i (Nat.zero_le i) hi
  · exact zk1 i (Nat.zero_le i) hi
  · exact zk2 i (Nat.zero_le i) hi
  · exact zk3 i (Nat.zero_le i) hi
  · exact zk4 i (Nat.zero_le i) hi
  · exact zk5 i (Nat.zero_le i) hi
  · exact zk6 i (Nat.zero_le i) hi
  · exact zk7 i (Nat.zero_le i) hi
  · exact zk8 i (Nat.zero_le i) hi
  · exact zk9 i (Nat.zero_le i) hi
  · exact zk10 i (Nat.zero_le i) hi
  · exact zk11 i (Nat.zero_le i) hi
  · exact zk12 i (Nat.zero_le i) hi
  · exact zk13 i (Nat.zero_le i) hi
  · exact zk14 i (Nat.zero_le i) hi
  · exact zk15 i (Nat.zero_le i) hi
  · exact zk16 i (Nat.zero_le i) hi
  · exact zk17 i (Nat.zero_le i) hi
  · exact zk18 i (Nat.zero_le i) hi
  · exact zk19 i (Nat.zero_le i) hi
  · exact zk20 i (Nat.zero_le i) hi
  · exact zk21 i (Nat.zero_le i) hi
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
def RootK (k : Nat) : Bool :=
  let s := k / 2
  let nn := k % 2 == 1
  decide (xsM.length > (if nn then s else s + 1)) || ((!nn && scr dom_n22 goalM s pool6G xsM) || (cutHit s (ori xsM) || found SS NN idx (kIdx s nn) (ori xsM)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootCheckedK : span RootK 22 0 = true := by decide +kernel
theorem noRunKFull (s : Nat) (hs : s ≤ 10) (nn : Bool) (h : RunK dom_n22 goalM s nn xsM) : False := by
  have hlen := runK_len h
  have hr := span_ok rootCheckedK (kIdx s nn) (Nat.zero_le _) (by unfold kIdx; cases nn <;> simp <;> omega)
  have hdiv : kIdx s nn / 2 = s := by unfold kIdx; cases nn <;> simp <;> omega
  have hmod : (kIdx s nn % 2 == 1) = nn := by
    unfold kIdx; cases nn
    · simp only [Bool.false_eq_true, ite_false, Nat.add_zero, Nat.mul_mod_right]; rfl
    · simp only [ite_true, show (2 * s + 1) % 2 = 1 by omega]; rfl
  unfold RootK at hr
  dsimp only at hr
  rw [hdiv, hmod] at hr
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hr
  rcases hr with hbad | ⟨_, hscr⟩ | hcut | hf
  · omega
  · have hsc := scr_no pool6G (runK_to_runD h)
    rw [hsc] at hscr; exact Bool.false_ne_true hscr
  · exact cutHit_sound hcut (runK_to_runD (ori_ok h))
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact barK_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs nn _ hf.1 (RunK.perm hf.2 (ori_ok h))
theorem noRunFull (s : Nat) (hs : s ≤ 10) (h : RunD dom_n22 goalM s xsM) : False :=
  (runD_to_runK h).elim (noRunKFull s hs false) (noRunKFull s hs true)
theorem noCircuit : Lower dom_n22 roots_n22 goal_n22 11 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_n22 goal_n22 := by
    have h0 : isConstB dom_n22 goal_n22 = false := by decide +kernel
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
end S_n22
theorem low_n22 : Lower dom_n22 roots_n22 goal_n22 11 := S_n22.noCircuit

def target (x : Fin 6 → Bool) : Bool := (17216961109692181184 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)
def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 5]⟩, ⟨.or, [3, 4]⟩, ⟨.or, [6, 7]⟩, ⟨.and, [0, 8]⟩, ⟨.or, [0, 7]⟩, ⟨.and, [5, 10]⟩, ⟨.and, [3, 4]⟩, ⟨.or, [11, 12]⟩, ⟨.or, [2, 13]⟩, ⟨.and, [1, 14]⟩, ⟨.or, [9, 15]⟩], 16⟩
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 target 11 :=
  ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
def ptN (r : Nat) : Fin 6 → Bool := fun i => r.testBit i.val
theorem row_data : ∀ r : Fin 64, dom_n22.testBit r.val = true →
    roots_n22.map (·.testBit r.val) = List.ofFn (ptN r.val) ∧
    goal_n22.testBit r.val = target (ptN r.val) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 target t → 11 ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ roots_n22, Avail mask256 roots_n22 v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates roots_n22 hfan 0 roots_n22 roots_n22 rfl hsup0
  set out := (execN C.gates roots_n22).getD C.output 0
  have hout : out &&& dom_n22 = goal_n22 &&& dom_n22 := by
    apply Nat.eq_of_testBit_eq
    intro r
    rw [Nat.testBit_and, Nat.testBit_and]
    cases hd : dom_n22.testBit r with
    | false => simp
    | true =>
      simp only [Bool.and_true]
      have hlt : r < 64 := by
        by_contra! bad
        have z := Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : dom_n22 < 2 ^ 64)
          (Nat.pow_le_pow_right (by decide : 0 < 2) bad))
        rw [hd] at z
        contradiction
      obtain ⟨raw, truth⟩ := row_data ⟨r, hlt⟩ hd
      have h1 := execN_bit C.gates roots_n22 r (by omega) (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [raw] at h2
      have hgd : ((execN C.gates roots_n22).map (·.testBit r)).getD C.output false =
          out.testBit r := by
        simp only [out, List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates roots_n22)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      exact h2.trans ((hev (ptN r)).trans truth.symm)
  have hav_out : Avail mask256 bank out := by
    by_cases hi : C.output < (execN C.gates roots_n22).length
    · exact hsup _ (getD_mem hi)
    · rw [show out = 0 from List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hdF : dom_n22 &&& mask256 = dom_n22 := by decide
  have hm256 : mask256 &&& mask256 = mask256 := by decide
  have houtm : (out &&& mask256) &&& dom_n22 = goal_n22 &&& dom_n22 := by
    rw [Nat.and_assoc, Nat.and_comm mask256 dom_n22, hdF, hout]
  have hncT : ¬ IsConst dom_n22 goal_n22 := by unfold IsConst; decide +kernel
  have hnc_m : ¬ IsConst dom_n22 (out &&& mask256) := fun hc => hncT (by rcases hc with h0 | h1; exact Or.inl (houtm.symm.trans h0); exact Or.inr (houtm.symm.trans h1))
  have hnc_256 : ¬ IsConst mask256 out := fun hc => hnc_m (by
    rcases hc with h0 | h1
    · exact Or.inl (by rw [h0]; simp)
    · exact Or.inr (by rw [h1, Nat.and_comm, hdF]))
  obtain ⟨s, ws, hs, _, hws, hrun⟩ := reach_to_run hm256 hnc_256 hr hav_out
  have hwsD : ∀ w ∈ ws, Avail dom_n22 roots_n22 w := fun w hw => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 (hws w hw)
    exact Or.inr ⟨u, hu, by rw [Nat.and_assoc, Nat.and_comm mask256 dom_n22, hdF]⟩
  obtain ⟨q, next, hq, hav_q, hqp⟩ := contraction hdF hdF hnc_m hrun (show NatReach dom_n22 roots_n22 0 roots_n22 from rfl) hwsD
  have hL := low_n22 q next hq (avail_of_eq houtm hav_q)
  show 11 ≤ t
  have : C.gates.length ≤ t := hsz
  omega

end PEqualNP.Outside.V_meta_78399__k11_aux

theorem PEqualNP.Outside.V_meta_78399__k11 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17216961109692181184 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17216961109692181184 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_78399__k11_aux.upper, PEqualNP.Outside.V_meta_78399__k11_aux.lower⟩
