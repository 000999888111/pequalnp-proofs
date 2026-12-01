import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_104833__k11_aux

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

def dom_122 : Nat := 0x5050505050505050505050505050505
def goal_122 : Nat := 0xffff0000cccc0000cc00000000000000ffff0000cccc0000cc00000000000000
def roots_122 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_124 : Nat := 0x11111111111111111111111111111111
def goal_124 : Nat := 0xfffff000f000f000f000000000000000fffff000f000f000f000000000000000
def roots_124 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_123 : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
def goal_123 : Nat := 0xffffaaaacccc0000cc00000000000000ffffaaaacccc0000cc00000000000000
def roots_123 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_125 : Nat := 0x33333333333333333333333333333333
def goal_125 : Nat := 0xfffffaaaf000f000f000000000000000fffffaaaf000f000f000000000000000
def roots_125 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_126 : Nat := 0x55555555555555555555555555555555
def goal_126 : Nat := 0xfffff000fcccf000fc00000000000000fffff000fcccf000fc00000000000000
def roots_126 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xfffffaaafcccf000fc00000000000000fffffaaafcccf000fc00000000000000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_122
def pairsG : List (Nat × Nat) := [(18, 82), (26, 58), (26, 90), (42, 58), (48, 112), (50, 58), (50, 114), (56, 58), (56, 120), (66, 82), (74, 90), (80, 82), (80, 112), (88, 90), (88, 120), (96, 112), (98, 114), (104, 120), (106, 122)]
def r1sG : List Nat := [18, 26, 26, 42, 48, 50, 50, 56, 56, 66, 74, 80, 80, 88, 88, 96, 98, 104, 106]
def r2sG : List Nat := [82, 58, 90, 58, 112, 58, 114, 58, 120, 82, 90, 82, 112, 90, 120, 112, 114, 120, 122]
def mpG : Nat := 0x7ffff
def pool6G : List Nat := [96869635747922, 96972211638896]
def xsM : List Nat := roots_122.map (· &&& dom_122)
def goalM : Nat := goal_122 &&& dom_122
def NN : Nat → Nat
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x53eefe43
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x5050505000000000505050500000000a0a00000a0a00000a0a00000a0a000140014001400140014001400140014020202020202020202020202020202025050505050505050000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x46885
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 123 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x781f80f3ef9963a8337ffe00
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x7d1fafffff996ba9777fff55
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 19 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 19 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_122 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_122 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xcccccccc00000000cccccccc00000000cccccccc00000000cccccccc, 30)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_122 == dom_122) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_122 goalM u ys) : RunD dom_122 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_122 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_122 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_122 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_122 roots_122 goal_122 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_122 goal_122 := by
    have h0 : isConstB dom_122 goal_122 = false := by decide +kernel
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

end S_122

theorem low_122 : Lower dom_122 roots_122 goal_122 6 := S_122.noCircuit

namespace S_124
def pairsG : List (Nat × Nat) := [(12, 76), (28, 60), (28, 92), (44, 60), (44, 108), (48, 112), (52, 60), (52, 116), (56, 60), (56, 120), (68, 76), (72, 76), (80, 112), (84, 92), (84, 116), (88, 92), (88, 120), (96, 112), (100, 108), (100, 116), (104, 108), (104, 120)]
def r1sG : List Nat := [12, 28, 28, 44, 44, 48, 52, 52, 56, 56, 68, 72, 80, 84, 84, 88, 88, 96, 100, 100, 104, 104]
def r2sG : List Nat := [76, 60, 92, 60, 108, 112, 60, 116, 60, 120, 76, 76, 112, 92, 116, 92, 120, 112, 108, 116, 108, 120]
def mpG : Nat := 0x3fffff
def pool6G : List Nat := [92480112193612, 96878225813580]
def xsM : List Nat := roots_124.map (· &&& dom_124)
def goalM : Nat := goal_124 &&& dom_124
def NN : Nat → Nat
  | 3 => 1
  | 4 => 1
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x4352daf5
  | 4, 0 => 0x9bfdd844
  | 5, 0 => 0xdb77178
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x444444440000000044444444000000022220000222200002222000022220001100110011001100110011001100110080808080808080808080808080808084444000000000000444400000000000200020002000200020002000200020011111111111111110000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x883
  | 4, 0, 0 => 0x5184
  | 5, 0, 0 => 0x6b185
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 13
  | 4 => 16
  | 5 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 125 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3e03f807cf9b18b1f31937c003e000007fffc00
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3f53faafcfbb5af5f73b77eb53ea52b57fffeb5
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 22 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 22 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 7 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 7 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 7 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 7 then wireAt i else 0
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_124 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_124 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16)], [(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)], [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)], [(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24), (0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12)], [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0, 28)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_124 == dom_124) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_124 goalM u ys) : RunD dom_124 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_124 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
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
  scr dom_124 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_124 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_124 roots_124 goal_124 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_124 goal_124 := by
    have h0 : isConstB dom_124 goal_124 = false := by decide +kernel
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

end S_124

theorem low_124 : Lower dom_124 roots_124 goal_124 6 := S_124.noCircuit

namespace S_123
def pairsG : List (Nat × Nat) := [(18, 82), (19, 83), (26, 58), (26, 90), (27, 59), (27, 91), (33, 97), (35, 99), (41, 105), (42, 58), (43, 59), (43, 107), (48, 112), (49, 113), (50, 58), (50, 114), (51, 59), (51, 115), (56, 58), (56, 120), (57, 59), (57, 121), (65, 97), (66, 82), (67, 83), (67, 99), (73, 105), (74, 90), (75, 91), (75, 107), (80, 82), (80, 112), (81, 83), (81, 113), (88, 90), (88, 120), (89, 91), (89, 121), (96, 97), (96, 112), (98, 99), (98, 114), (104, 105), (104, 120), (106, 107), (106, 122)]
def r1sG : List Nat := [18, 19, 26, 26, 27, 27, 33, 35, 41, 42, 43, 43, 48, 49, 50, 50, 51, 51, 56, 56, 57, 57, 65, 66, 67, 67, 73, 74, 75, 75, 80, 80, 81, 81, 88, 88, 89, 89, 96, 96, 98, 98, 104, 104, 106, 106]
def r2sG : List Nat := [82, 83, 58, 90, 59, 91, 97, 99, 105, 58, 59, 107, 112, 113, 58, 114, 59, 115, 58, 120, 59, 121, 97, 82, 83, 99, 105, 90, 91, 107, 82, 112, 83, 113, 90, 120, 91, 121, 97, 112, 99, 114, 105, 120, 107, 122]
def mpG : Nat := 0x3fffffffffff
def pool6G : List Nat := [97973459120210, 82648512483937, 116931749302896, 62789626450490, 29043294167378, 73887050709586]
def xsM : List Nat := roots_123.map (· &&& dom_123)
def goalM : Nat := goal_123 &&& dom_123
def NN : Nat → Nat
  | 4 => 2
  | 5 => 6
  | 6 => 12
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x9e02a351445d2e3d
  | 5, 0 => 0xbd8c1d77a2fbb2ea895830fc7ac623c463e6a86350e3143c
  | 6, 0 => 0xd717d1f4cd1a0691c4577be3c2852d10a8c1c4c77d4e94aa7663a0f6599af9dd569c0c2d41e4e9c03536a42f20203355
  | 7, 0 => 0x60d528e8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xc0c0c0c0c0c0c0c0c000c000c000c00a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0af0f0a0a000000000f0f0a0a00000000f0f0f0f0f0f0f0f0000000000000000f0f0f0f000000000f0f0f0f00000000f000f000f000f000f000f000f000f00c0c00000c0c00000c0c00000c0c0000f0f0a0a0f0f0a0a0000000000000000
  | 0, 1 => 0xf000f000f000f000f000f000f000ff0f0f0f0f0f0f0f0f000f000f000f003030303030303030303030303030303f0f0a0a0f0f0a0a0f0f0a0a0f0f0a0af0f0f0f000000000f000f0000000000f0f00000f0f00000f0000000f000000c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0cf0f00000f0f00000f0f00000f0f0000
  | 0, 2 => 0xf0f0f0f0f0f0f0f0000f0f00000f0f00000f0f00000f0fc000c000c000c000c000c000c000c00f0f0f0f000000000000000000000000f000f00000000000f000f0000000000f0000000f0000000f0000000f00000000000000f0f0f0f000000000f0f0f0f
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x288244188204
  | 5, 0, 0 => 0xa81248a360824542d26228d493114681240a341cc45
  | 6, 0, 0 => 0x5868124cc018926a918034268623006c40924600d020988c34092624dc03449262300688a4c46020493408c01a12679180343926230068119a46
  | 7, 0, 0 => 0x68124c46
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 24
  | 5 => 29
  | 6 => 39
  | 7 => 34
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 124 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xcc00ee0038f003337732df2000000fff703fffffc00000ff0000ffff03c3c3c3c0f3c0000000f00fc03ff7400000
  | 0, 1 => 0xf0f0f0fc30fffffffc0f3c33ff11f0c50003ff77ffdffff0000f03c0003fc03c003ccc00ee0f3afc03fc03ff03f
  | 0, 2 => 0x3fffffff00ff003f0300038000e3cff0000000003c00003c0f0000f000f000f003fffc0003f
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xcc55ee5f3afd57337732df2ffaa99ffff53fffffeab9ebffaa99ffff53c3c3c3d4f3c8855665f18fffffffeab9eb
  | 0, 1 => 0xf0f0f0ac30ffffffffffff33aa11a0c503fffffffffffffaa99ffff52abfd9bff63fcc55ee5f3afeabfd9bff63f
  | 0, 2 => 0x15461455009900270301438154e3cffaa99aae703c28243d4f14a0f060f518f00155980002b
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 46 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 46 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 23 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 23 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 23 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 23 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 5 0) :: stateWiresD n (ids >>> 5)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 5 0) :: stateWiresS n (ids >>> 5)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 5 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 6 => 4
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0xdf0605d77dacd9be60d528e800801e3f
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 6, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_122 roots_122 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_123 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_122 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_123 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_123 goalM u ys) : RunD dom_123 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_123 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 2 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 6 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 6 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 12 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 12 0 = true)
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
  scr dom_123 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_123 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_123 roots_123 goal_123 8 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_123 goal_123 := by
    have h0 : isConstB dom_123 goal_123 = false := by decide +kernel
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

end S_123

theorem low_123 : Lower dom_123 roots_123 goal_123 8 := S_123.noCircuit

namespace S_125
def pairsG : List (Nat × Nat) := [(12, 76), (13, 77), (28, 60), (28, 92), (29, 61), (29, 93), (33, 97), (37, 101), (41, 105), (44, 60), (44, 108), (45, 61), (45, 109), (48, 112), (49, 113), (52, 60), (52, 116), (53, 61), (53, 117), (56, 60), (56, 120), (57, 61), (57, 121), (65, 97), (68, 76), (69, 77), (69, 101), (72, 76), (73, 77), (73, 105), (80, 112), (81, 113), (84, 92), (84, 116), (85, 93), (85, 117), (88, 92), (88, 120), (89, 93), (89, 121), (96, 97), (96, 112), (100, 101), (100, 108), (100, 116), (104, 105), (104, 108), (104, 120)]
def r1sG : List Nat := [12, 13, 28, 28, 29, 29, 33, 37, 41, 44, 44, 45, 45, 48, 49, 52, 52, 53, 53, 56, 56, 57, 57, 65, 68, 69, 69, 72, 73, 73, 80, 81, 84, 84, 85, 85, 88, 88, 89, 89, 96, 96, 100, 100, 100, 104, 104, 104]
def r2sG : List Nat := [76, 77, 60, 92, 61, 93, 97, 101, 105, 60, 108, 61, 109, 112, 113, 60, 116, 61, 117, 60, 120, 61, 121, 97, 76, 77, 101, 76, 77, 105, 112, 113, 92, 116, 93, 117, 92, 120, 93, 121, 97, 112, 101, 108, 116, 105, 108, 120]
def mpG : Nat := 0xffffffffffff
def pool6G : List Nat := [97982049185868, 58469074881596, 93652252380257, 110179554976112, 58400102763580, 92480129032524]
def xsM : List Nat := roots_125.map (· &&& dom_125)
def goalM : Nat := goal_125 &&& dom_125
def NN : Nat → Nat
  | 4 => 1
  | 5 => 8
  | 6 => 8
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xc5012ac3
  | 5, 0 => 0xfa800d22e0203c3fa0933f5e9899bd6176139a483bdff3832ea4dd9b11bc19d1
  | 6, 0 => 0xd61221bdcfc91526ce189fc0ab927ca78e6157f173bf584e6423bffa159f1e9e
  | 7, 0 => 0xc3e03a50
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcccc000000000000cccc0000000000033333333000000003333333300000000888888888888888888888888888888883330333033303330333033303330333cccc888800000000cccc8888000000033330000333300003333000033330000c000c000c000c000c000c000c000c0033333333333333330000000000000000
  | 0, 1 => 0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0f3003300330033003300330033003300c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c333322223333222233332222333322220000cccc0000cccc0000cccc0000cccc00000003333333300000000333333330000000000000000cccccccccccccccf2223222322232223222322232223222
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x32104
  | 5, 0, 0 => 0x32ed056c2105615b05215a05962155628105671505625405
  | 6, 0, 0 => 0x6ed5b0662e15062ed5a06962ed56062150562e5f0667ed5066c2ed06
  | 7, 0, 0 => 0x62ed506
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 20
  | 5 => 24
  | 6 => 28
  | 7 => 28
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 126 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x7fe000ff00007fffc000ccb6e659f2ffffffffe1c00000007ff9c000ffc07fe03c000000001e3fffffff800000
  | 0, 1 => 0xe3f0f8f86140e0f038781f3f1c0f07079ebf00fff6fff9feff003f801fc300ffff80003f0000007fffff00ccb6e65fff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x92aac07fea14ffaae4ffffd425ccb6e659f2b7aae4d561c0b7aae4fffbd492ffc07fea3c48551b2a9e3fffffffd575eb
  | 0, 1 => 0xa3a0e0d06140e8f53b7a9f3f5c5f1f2f9ebfb7fff6fffbfe6d003f8015c300551b00002b0000002a8a146dddbfeedfff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 48 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 48 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 16 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 16 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 16 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 16 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 5 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 1
  | 5 => 4
  | 6 => 4
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0x5c904cab
  | 5, 0 => 0xfd0be83f920f2f0a79535b7326d5aeb4
  | 6, 0 => 0xc3e03a50aed23dd25c549113328aca9e
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x100c8200
  | 5, 0 => 0x200800032040000802000040100
  | 6, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_124 roots_124 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 29 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_125 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_124 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_125 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_125 == dom_125) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_125 goalM u ys) : RunD dom_125 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_125 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 8 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 8 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 8 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 8 0 = true)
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
  scr dom_125 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_125 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_125 roots_125 goal_125 8 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_125 goal_125 := by
    have h0 : isConstB dom_125 goal_125 = false := by decide +kernel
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

end S_125

theorem low_125 : Lower dom_125 roots_125 goal_125 8 := S_125.noCircuit

namespace S_126
def pairsG : List (Nat × Nat) := [(12, 76), (14, 78), (18, 82), (22, 86), (26, 58), (26, 90), (28, 60), (28, 92), (30, 62), (30, 94), (42, 58), (44, 60), (44, 108), (46, 62), (46, 110), (48, 112), (50, 58), (50, 114), (52, 60), (52, 116), (54, 62), (54, 118), (56, 58), (56, 60), (56, 120), (66, 82), (68, 76), (70, 78), (70, 86), (72, 76), (74, 78), (74, 90), (80, 82), (80, 112), (84, 86), (84, 92), (84, 116), (88, 90), (88, 92), (88, 120), (96, 112), (98, 114), (100, 108), (100, 116), (102, 110), (102, 118), (104, 108), (104, 120), (106, 110), (106, 122)]
def r1sG : List Nat := [12, 14, 18, 22, 26, 26, 28, 28, 30, 30, 42, 44, 44, 46, 46, 48, 50, 50, 52, 52, 54, 54, 56, 56, 56, 66, 68, 70, 70, 72, 74, 74, 80, 80, 84, 84, 84, 88, 88, 88, 96, 98, 100, 100, 102, 102, 104, 104, 106, 106]
def r2sG : List Nat := [76, 78, 82, 86, 58, 90, 60, 92, 62, 94, 58, 60, 108, 62, 110, 112, 58, 114, 60, 116, 62, 118, 58, 60, 120, 82, 76, 78, 86, 76, 78, 90, 82, 112, 86, 92, 116, 90, 92, 120, 112, 114, 108, 116, 110, 118, 108, 120, 110, 122]
def mpG : Nat := 0x3ffffffffffff
def pool6G : List Nat := [92488769106002, 112348664320588, 116746744524876, 61702916821562, 112279810624594, 59572913065018, 61805994069050, 92591412104304, 112279946672716]
def xsM : List Nat := roots_126.map (· &&& dom_126)
def goalM : Nat := goal_126 &&& dom_126
def NN : Nat → Nat
  | 4 => 1
  | 5 => 13
  | 6 => 76
  | 7 => 35
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x303c9b05
  | 5, 0 => 0xf01ce17ae6db08fdbef7727dae029481a4e685047df512807bbadaf16be7f8525775fc9e3e1b747739ae9b421311f55101a3f8a3
  | 6, 0 => 0xd53f521ed2f2f7e6cbfd79a1c4421baac0e5ddb8bba866b2b9965a73b71210b9b6213bcdb150535eb05481f6affe837bae5a0ed7adb1ba19abe7c392a419e321a1ca295c9d1a1e15941b813090e8d0e18b8d75ae89e759d38870eb7677c76deb777c25257327e9f6721a0e6b718be26f6554d61060b214fe5de930955ce13a795b5ba79454a75818545b1f935204903b51dd7faf4a0b1adc4900c2cb47d0e34d449e8a5c3f07944f365b9890321fc6b12f2285752cc3c19825e0acf8252956f924ddc689233de51b20b6c2f51e7f40b41be77e7c194f89781944b69f175643130e146a960bd32a630b71a2b909fb1ed00794ed70045555b7017a20cc0114de3f
  | 6, 1 => 0xfdfd1678fd9bbef4fb022fcef8bc6304f77c9c79f403e7fcf14685faef1d8f74e630d416de441b76d9f2fa83d7e219fb
  | 7, 0 => 0xfb022fcef1c05751ef1d8f74dd5a9d66d37497c9ce5d6c26caad8994c9dcc0d1c4b9451aafb03a38a95904f9a6db65159f0900429eb586be9ea5623e9629d1cc91edaff88ed5037677c76deb743552236b3ea21163fab46e635d6ed14900c2cb45cf79b544996c48407e18383f07944f3b20f4e134e3af23313480692cdfff61183a16db17d70c3014e06d24
  | 8, 0 => 0x14e06d24
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x8888888888888888888888888888888955555401555554000000000000000002828282828282828282828282828282844444444444400004444444444440000aaaa000000000000aaaa00000000000154015401540154015401540154015402a2228002a2228002a2228002a22280055555555555555550000000000000000
  | 0, 1 => 0xaaaaaaaa00000000aa00aa000000000000000000000000015555555555555556222000022220000222200002222000055550000555500005555000055550000a000a000a000a000a000a000a000a00111111111111111111001100110011002aaaaaaa800000002aaaaaaa8000000055000000550000005500000055000000
  | 0, 2 => 0xaaaaaaaa000000000000000000000000015401540154015401540154015401542828282828282828282828282828282d5005500550055005500000055000000aaaa0000aaaa0000000000000000000000015555555555540001555555555556aaa80002aaa80002a8000002a80000055005500550055000000000000000000
  | 0, 3 => 0xaaaaaaaaaaaaaaaaaaaa0000aaaa000111115555111155551111555511115556aaaa828000000002aaaa82800000000555500005555000055550000000000000000aaaa0000aaaa0000aaaa0000aaaa44444444444444444444444444444446aaaaa80000000002aaaaa800000000055555555555555555555555500000000
  | 0, 4 => 0xaaaa000088880000aaaa00008888000154014001540140015401400154014002a802a80000000002a802a800000000055555555555555555500550055005500aa00aa00a000a000aa00aa00a000a0015401540154015401540154000000000000000002aaaaaaa800000002aaaaaaad5555555000000005555000000000000
  | 0, 5 => 0xaaaaaaaaaaaa0000aaaaaaaaaaaa00015555555554015401555555555401540282aa82aa82aa82aa82aa82aa82aa82ad55550505555505000000000000000002222000022220000222200002222000155555554000155555555555400015554280028002800280028002800280028055555500555555005555550055555500
  | 0, 6 => 0xa8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a955555555111111115555555511111112aa22aa22aa22aa22aa22aa22aa22aa255555555555555555050505050505050aaaaaaaa8888888888888888888888895001500150015001500150015001500000000002aaa8000000000002aaa800055554444000000005555444400000000
  | 0, 7 => 0x55555555555555554444444444444444aaaaaaaaa0a0a0a0aaaaaaaaa0a0a0a155551111555511115555111155551112aa82aa82aa82aa82aa82aa82aa82aa855555050555550505555505055555050
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xc20404
  | 5, 0, 0 => 0x314d58050c22cd014308d54052541474d4214d48052512c701494451d0530f2c701493020405383085354930b280524814719430851005
  | 6, 0, 0 => 0x3200851c063890851db625f0851d3624c085780630308b1c0674c0851c060c21476c0624c14d580624c08b340625c0851c0624214d6c06003085340538930215a624c0851c6664c0851c0660c0851d76
  | 6, 0, 1 => 0x30308534063022c7840624c94b1c060851db840624c20b1c0624c90b1c06389302147624c9051d0624c8c51c063030851c0630215a840624c8851c063893051d663021d584063893022c763031475806
  | 6, 0, 2 => 0x24cb47580624c0851ec630214d840624c085ac06a821476c0624c087a40624c09a540630214784060c2147013638c0c214762682051c062670851c0638930214d624c9851c063051d684062430853406
  | 6, 0, 3 => 0x2451d66c062424451c062422c76c06302147c4063023c51c0624c0ad1c0624c15a5806c0c0851c06bc30851c06a8c0851c0624c08b680624c1d55806b8c9451c0624215a6c0638c0851e162421d56c06
  | 6, 0, 4 => 0x3893021d56303085680624c147580624215e6c0624c085cc06303087540624c5051c062421476c0624c08d540624cc851c06302147480624c2c75806
  | 7, 0, 0 => 0x24ce4214701c9302147010725f30214701c9a0c0851c0700e24c0851d89e0c0851c0724c0b714701c93021476c0700c0c214701b624c0851c0760930214701c024c085340624c0851d601c93350851c0724c0b414701c024c0851c06
  | 7, 0, 1 => 0xbc930214701c024c085680624c085f0701c930214784070093021d5018e24c0851c0724c0851c05dc93029451c0724c08814701c93240851c0724c0851c04dee24c0851c07ec930214701c93030851c0727a30214701c03021478406
  | 7, 0, 2 => 0x24c14758060093022c701802421476c06
  | 8, 0, 0 => 0x24c0851c06
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 28
  | 5 => 34
  | 6 => 40
  | 7 => 46
  | 8 => 40
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 127 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 6 0) :: stateWires n (ids >>> 6)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xcc80368cd9cfbc0ffe00000000f07070f1ef2f32000033673c0000007fe0003c0e0e1c07ff30000000cdeffffffffe000000
  | 0, 1 => 0xffc000701f000000001ffffff0000000cc0cf000ff01ff83fc000000001ef0f3200da006732ffc0007fff00000e001c003f0
  | 0, 2 => 0xffc00000000003f1f1e3f800cf0f8f8f0e10d3c0e0e1c003f0003fc00000003fffffe007fff003fc07000fc3c0e0e0000000
  | 0, 3 => 0xffffffffe0ff3ff00fe337f3f0f00007ffe00000ff01ff8000ffc03f801f00ccdff25cc98c1f000007fff003fffffffffc00
  | 0, 4 => 0x7fe0cf000e001c07bf3f00000701f003ffffffc07ff3f00000701ff0fc0e0e1c07c00003fff8000fffff0001ff8000
  | 0, 5 => 0xffffc07fffff3ffe0e1fffff30fc7c78ffef3c3cff1c000000003fc07320303ff00fffffc03f0383870010c3c0ffe1ffffff
  | 0, 6 => 0xcf87378fdffffff00dbffff3efcb83efcdfffffffffe3c7bcbffc0368cd9cfb0000c0007ff3003fc00000ff3320001ffe400
  | 0, 7 => 0x3fffffe33673effc7077ffff2f32ffdbffe7feff3f3f7f1ffec3cff1dfffbff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xcc89769cd9cfbffffff2ad2af5f171f2f1ef2f32259273673caae4807feb543d4e8edd57ff3dd9b7fbddffffffffff2ad2af
  | 0, 1 => 0xffe4807fff540000000d52d508889649cc9cf2abff93ffaffc55121b251ef0f3225da73673effe4807fff54280e881d52ff0
  | 0, 2 => 0xffe4804ab40002b17122a800ca0e8e0d0e10d3d4e8edd57ff3aaffe4caa0ab1546dfe0052afaaffe4ffebff3d4e8ed0052a3
  | 0, 3 => 0xfffffffffffff7625fe73773fffe4807fff542abff93ffaffc55001b001400ccdda258c98c1ffe4807fff543ffffffffffff
  | 0, 4 => 0xaaede4ffebdf3d4e8edd57ff3f52000755f543fffffffffffff5321b755ff4fd4e8edd57ff3001b7f8000abfff9201fffd50
  | 0, 5 => 0xffffe4ffffff3fffaedfffff35fd7dfafbef3fffffff2ad2af2276806322303ff926dfffd53a0282050410c3ffffffffffff
  | 0, 6 => 0xdf9f7fbfdffffffb7dbffff7efdbb7ffddffffffffffbefbefffedf6defdcfb5468ecd57ff3001b648000ab3bb9201ffed50
  | 0, 7 => 0x3ffffff7bf7bffff79f7ffff6fbbffdbffeffeff3f3f7f5ffefffffffffffff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 50 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 50 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 61 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 61 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 61 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 61 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 8 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 5 => 5
  | 6 => 32
  | 7 => 11
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xbf2abb6bab452f4a82059b3a54a277d409fb1ed0
  | 6, 0 => 0xf696dadaf1c05751e6641d04e399ed5fe0379701df64ab5bd3864eabd37497c9cf097fc5cbfa0de6c9dcc0d1bc2eda11b8444e32a44baa919736e65d8eac80a88d5c9d228329b9df7bdbd96d78a8109f7829dace74da41bc6806fd8b59c88df7556cd20e4e0eddc4427ffe9d3134806928dd5a3c1f376cbd1c041e2e14e06d24
  | 7, 0 => 0xffa47019ce630649be7047f68a8e20287d93125060b05f565f4485972faee1db2ebb9d3527880699112cbf77
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0xc8100c8100c8100c8100c8100
  | 6, 0 => 0x100001000000000100000000010000000000000010000000001401000000100001c81000000000001000010000000000000010000000001000000000000001000000000000000000010000000000
  | 7, 0 => 0x100001000000000100001000000000000000000000000100000
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 7 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_124 roots_124 6 s ws hint
  | 1 => checkCutEntry dom_122 roots_122 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 20 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_126 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_124 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_122 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_126 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_126 goalM u ys) : RunD dom_126 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_126 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 13 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 13 0 = true)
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
private theorem z6_64 : ∀ i, 64 ≤ i → i < 76 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 12 64 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 76 → Z 6 i = true := (range_split (range_split z6_0 z6_16) (range_split z6_32 (range_split z6_48 z6_64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 32 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_32 : ∀ i, 32 ≤ i → i < 35 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 3 32 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 35 → Z 7 i = true := (range_split z7_0 (range_split z7_16 z7_32))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8 : ∀ i, 0 ≤ i → i < 1 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 8) : ∀ i < NN s, Z s i = true := by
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
def RootG (s : Nat) : Bool :=
  scr dom_126 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_126 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_126 roots_126 goal_126 9 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_126 goal_126 := by
    have h0 : isConstB dom_126 goal_126 = false := by decide +kernel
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

end S_126

theorem low_126 : Lower dom_126 roots_126 goal_126 9 := S_126.noCircuit

namespace S_127
def pairsG : List (Nat × Nat) := [(12, 76), (13, 77), (14, 78), (15, 79), (18, 82), (19, 83), (22, 86), (23, 87), (26, 58), (26, 90), (27, 59), (27, 91), (28, 60), (28, 92), (29, 61), (29, 93), (30, 62), (30, 94), (31, 63), (31, 95), (33, 97), (35, 99), (37, 101), (39, 103), (41, 105), (42, 58), (43, 59), (43, 107), (44, 60), (44, 108), (45, 61), (45, 109), (46, 62), (46, 110), (47, 63), (47, 111), (48, 112), (49, 113), (50, 58), (50, 114), (51, 59), (51, 115), (52, 60), (52, 116), (53, 61), (53, 117), (54, 62), (54, 118), (55, 63), (55, 119), (56, 58), (56, 60), (56, 120), (57, 59), (57, 61), (57, 121), (65, 97), (66, 82), (67, 83), (67, 99), (68, 76), (69, 77), (69, 101), (70, 78), (70, 86), (71, 79), (71, 87), (71, 103), (72, 76), (73, 77), (73, 105), (74, 78), (74, 90), (75, 79), (75, 91), (75, 107), (80, 82), (80, 112), (81, 83), (81, 113), (84, 86), (84, 92), (84, 116), (85, 87), (85, 93), (85, 117), (88, 90), (88, 92), (88, 120), (89, 91), (89, 93), (89, 121), (96, 97), (96, 112), (98, 99), (98, 114), (100, 101), (100, 108), (100, 116), (102, 103), (102, 110), (102, 118), (104, 105), (104, 108), (104, 120), (106, 107), (106, 110), (106, 122)]
def r1sG : List Nat := [12, 13, 14, 15, 18, 19, 22, 23, 26, 26, 27, 27, 28, 28, 29, 29, 30, 30, 31, 31, 33, 35, 37, 39, 41, 42, 43, 43, 44, 44, 45, 45, 46, 46, 47, 47, 48, 49, 50, 50, 51, 51, 52, 52, 53, 53, 54, 54, 55, 55, 56, 56, 56, 57, 57, 57, 65, 66, 67, 67, 68, 69, 69, 70, 70, 71, 71, 71, 72, 73, 73, 74, 74, 75, 75, 75, 80, 80, 81, 81, 84, 84, 84, 85, 85, 85, 88, 88, 88, 89, 89, 89, 96, 96, 98, 98, 100, 100, 100, 102, 102, 102, 104, 104, 104, 106, 106, 106]
def r2sG : List Nat := [76, 77, 78, 79, 82, 83, 86, 87, 58, 90, 59, 91, 60, 92, 61, 93, 62, 94, 63, 95, 97, 99, 101, 103, 105, 58, 59, 107, 60, 108, 61, 109, 62, 110, 63, 111, 112, 113, 58, 114, 59, 115, 60, 116, 61, 117, 62, 118, 63, 119, 58, 60, 120, 59, 61, 121, 97, 82, 83, 99, 76, 77, 101, 78, 86, 79, 87, 103, 76, 77, 105, 78, 90, 79, 91, 107, 82, 112, 83, 113, 86, 92, 116, 87, 93, 117, 90, 92, 120, 91, 93, 121, 97, 112, 99, 114, 101, 108, 116, 103, 110, 118, 105, 108, 120, 107, 110, 122]
def mpG : Nat := 0xfffffffffffffffffffffffffff
def pool6G : List Nat := [93592592478290, 78268117433420, 62875808451644, 78267712949345, 62909817441338, 112516455813744, 116678041887052, 62806806319674, 60607481072698, 62875811990588, 78199261908051, 112348681163596, 82666195804492, 93695235476592, 112387201589616, 76060502413900, 77095589601612, 97982049182028, 112279827472722, 110317432689264]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 4 => 1
  | 5 => 15
  | 6 => 184
  | 7 => 842
  | 8 => 510
  | 9 => 34
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x70110003
  | 5, 0 => 0xfe1a821afba3fd17e565cb48dd9aafc4dbfecb5ac0bdda6b99f6468589e11d6387d5f1cf42ea417b362b4f762a13c4341841c87d15ab7d200c81aeb5
  | 6, 0 => 0x5b8852da5962311e594311d45770af83572b2a76546eae5e53f90ab65344a9ed5332607452f7a01b52bdff34519ec0bc4ffe9f304f4b97374e57642b4a8395664a722e714606c09b442f1a9041f1857841d8b600411f5d9740a0566c3dec4bdf38ab40c53701c3713666f5373659d4b535fd42b334e409ad34bdfa4c340cab3d322e71ef30a996da3006ba492c9b5c252bb4558227ffc89c277a1cc42678fe5e24f8a97223be073f2340598f227cdd782244aed621b7d7221facb20a1bf8658f18fe1a4817f6bf5a14f2e7dd14820ea51368eee310ede5e30ecf0e0a0ccf11670bb6de710a5733370a3874f5033fe55002d73438020acc9701c6b55200b3fde1
  | 6, 1 => 0xb9fbcf51b96108cfb946b902b83ef91db430dc2ab3c663e5b37294efb1bb3851af8bd001ad74c293ad101839ac5a2291aa77a414a8301ef9a7758228a52699f1a39652c79d7b1259997a9b2e98c57d139728987f95f7e16b959005c694ce4e8593b109d48fd583a48f5344bb8f14a8fb8dd0b7ad8da52be28d74eebc8cdb9e198c289b3f89982666897eaa89890e09fe876aa60787418c8d85c92c2a80a56cf5807a0c73803246517e6e664d7e2ecd737c5316f07845aabd74f86a35720a766e705014b37009635a6d34a8c66c9c6a966adfd1db68e03a3d68a8cb3367bc39d9661f824864c99bd2645bafdc63dc410d637507aa601095f85dda439a5dc58704
  | 6, 2 => 0xfff6710bffadbfc1fc4fae42fada1afcfa8ebc6cf9cca946f9009b8bf7313fc6f709764df5d78a13f490ecd5f39412edf10ab238ef3cfbe8ee3e668fec45317dec41a986e866021ce7ac0757e704dad0e6a219eae68a1328e62a4ff5e51ba887e4cae9d9e4732498e3c38a0ee3107cf3e2aae3c7e13bafbbe106d764e000dcf2df4548b4db04ad02dac790c0d591f6f8d50c726bd3144097d01d6de2cf2207dbcd22c84fcc8d4454cc4cf6f9cbc1d730cb2bff1fc9439cb4c5751c4ac33e15a2c27e78b9c2289d37c18e893ec11ed75abfb9fdf5bf1a1a7ebf0a41f4ba84daac
  | 7, 0 => 0xfc21ad20fbec3860f00ef090ece68190e9ae28d0e6fa2b50e657e930e586b1a0e150fb00e0bb6c30da8d0900d903e330cf5c3750c902a490c8af2c10c451f2e0c18f2de0bfe21200bd4b01b0bb16cc90baad0170b54e87e0b4e86960b37ca880aef37990aec1de60a6f5a300a35e04f0a0e188609e8b8d7098f4acd097a6621089a90f10891d3ec084aa35d07dca6b807b3f6a50703f3cf0702ce9706eb86ba06e6a5af0679547205f64e740593684105566afd054191a105382aab04ea104704e9f384039d893d03688d65033fe5500313334202d6b59702b3099f02884e5101d9bbc601c0a2e701b41d4201adefc00162624000dc2c9a00bd33700090104f
  | 7, 1 => 0x263428a32604191425970400259602d1251ff9a024a7126b249ed59224940333247402ee246cacb824547e982413e44d23daaaca23aa1506239e6b4b22cbbd5722c9928a2116864820cf6a4720ae554020a799122086e9f02037593c200418631df8bd821d79596f1d63285b1c71e4881c5e9a9f1c5b2ca51b5a390f1b072cbb1ae869901abfa9ea1a8af6b41a82b8fc19f6988819011df9188ddd571823ad111815c0da17f3691517ac9467179f56e01748e7af17219a4d16e5b9d0163d2d17162a77ff1626f008161fbdca15e7beba15e1007b15c963171511e10714ea93a514e9bf2213cca60e1385109f1364e40d124b489e10c2f50510820ec2106f59aa
  | 7, 2 => 0x380135dd3771a3d636c2c61035fff720359c24f3357a787a352a871634dbcbf634b1ebf2347ab70e343c79b933a2557d3352c3963315346132bdc416328181fc327dfa0531c0736031bf4deb3193c2203124f00d30fc9c9530c1874830b353c12f4f3ae72f3605002edc79862ea2529b2e0e63d32d8fa4172d4537f32cc663a72cbc7aba2c9b5c252c4f33532bffecee2bf013192beec9102bba257a2bb31bf82b895bc02b57f9062ae907422adb17f52abb391d2aaf75172a9944632a6230c02a5c92ff2a23f4e029ffda8d29e3487529dbb78d2993064328e73446283efa6927daf619274327e32738bc49267858ab26668a4326653d7e263cde682634f4c4
  | 7, 3 => 0x4daf738d4da34dc14d9b1f0e4ce3b64c4c83a5fa4c6223fa4c37c6724c0fbdc54be803844bd606374b6418664b4903c74aa167104a77870c4a07da0049fd5f1949dd75b74991c11b498c6bec494dc8ea491384b74908d91e48471d164784e905472c79c246f04e6045ea10404598f8e7458405e845553f88434e2aa4428bfec1427afdc541dca50e41c1df4a417fc09440cb0ceb4080d437407c8821406732c94019330d3f3526313f02dc7e3f0028873ed82e5f3e43a00d3e18fce23df1af803de22c653d6d90453d0b30453cd70c963cabcc2d3c766e513c763adf3bb7bdcc3b3596cf3af7f12a3ad32c653a39cd813a12801f395d73d238b37c9b386169bc
  | 7, 4 => 0x60989c826078bfb15fe289355fd6dc105f7e4f5f5ec9502f5ea340ce5e84028c5e7a70745e21f32a5dbf7c615cf5910d5c6f7e7f5c6f06355c13b8715bee89055b8875b95b2f385c5a9addfb5a8edd5c5a5679105a1bbdbb59e6eac659b96e7759b0721d593190ac585f81d558349362581f7268580e903957365bbb572a366256cf2e8f56b5173b56b3e7e056b1918655999c045596417f54ff352254c5c3a15476faa35462dc165428944e53fe502253e2c52953de97fc53ba0d8353b74a9a536a91e2533f520a52bede43527fbf77515f6346510e3f3a506eadc55025c54b4f56b0d64edfaee24eddeff44e663a524e3f58294e04f6154dec75334deb8f02
  | 7, 5 => 0x787729be786ac26e78550142776d562d76f2570576e5e75976402316763e5acb7570a54974ac5b9f746f70fc7468dbe8736e5d06734e1a3373199b9272562a0c721be5d971f0a601718fe5f47137565e70ff8aad709b34bc708c04e070607915705a60a2703d20ac6f0d31046ed9ebf36ea37a076e93a4626e6c0d696dd475796d4370ae6cf2899a6c89386a6c6c735f6bbdfc826b7f01cc6b34f9f16b12ba756b04a4196a5d6d8d6a09992e69fa57be69d17f0b69944ca76963b28868b92df76884795d685f185867d1926166e948406602d47965f834e665774867656adec9646eaf9763d7187c637cb390630a18df6308b0bc6236c44d61b5560760b1a4a1
  | 7, 6 => 0x8a55d2268a4cadd089fc154189b5f810898c180c892ffc6e89260e28890a3ec588dc4f8288856b3a8815067f880cee8687ef607b87bd0df287b2204c87aacd86875cc5a7875bae16872c744a86e9adc286d2dcde8698f62586798d9d8645f25585e076a2857a9b80856d995c8550838c85264d1984f56da284a63bd9848f9194847892e484289c5e84219e8283ae5f9e83134f628266625e82649a208218446380b06233809451947f9565377f2ab0ad7ebd748f7e8f65687e8830077dadb6747d7f39fa7d475ee27d29f06f7d2177ed7cfc958b7cf3aa057c867c877c674eb07b8b765a7b205a2c7acfa67579f31e1879a807f879945916796f7775790c87ae
  | 7, 7 => 0x9df5cf459dbfc3e49d56dcac9cc42ee09ca0039b9befbcf09b680f909b1fd6049ae143e99a5d01ff9a552cae9a3e7239999572f69980fa6c9926d70398d826ea98ae4751989434b79886f9ef97ec0a0896ec295d965f42d895738f3a9560715594d7cd7594c5185d947d25239464037593e5cbe9937bc7e492f328fc92cbdb9a92a0c6cd928e11b5926ace639267466c91d10b0191a1805b91945fd9913fc5b2913362cd911b071290fc68cc9033c7bb9004c8ca8f7116658f58542e8f4736618f156fc48eaee2548e51afca8e24fbd48e112fb38dc931fe8d5a4e2c8d32f1478d1a424e8cafb00e8c54985a8c0fcc978be421fe8bdc157f8ba885288b41456d
  | 7, 8 => 0xb0b93c27b0040d53afae72acafa095e0af750a15aee51bb2ae500f21ae322b3fadfba401adf88a58adcaaea9ad5428b2ac9d4b7eac65e7a8ac5bd2c7ab8d39dcab392a54ab2b35feab1e6490ab05ec51aa8ab377aa5056b2aa1d5a1ca9b9bcbfa991ef4fa975b853a92d2baba92d13a9a853accfa84fa4dfa830697da76d6ab2a73eb1aba73e3472a6d99ac7a6c5ca76a6c37a86a6b712faa699e0a7a5fac5e0a5f962d5a5efafb7a5d35ca7a500c3e0a4d55030a401d783a3ff56f5a3728c21a2754b28a21b967fa1d567b1a1c4a359a1bba7cca0801229a07a6f989f73db939f473ef19f1a8dee9eddb0b79e7d52aa9e5494c79e4b06549e1e2fe69e0b91d7
  | 7, 9 => 0xc47e3942c42598aac3ec82f8c3e8b2adc3e35657c3246cf4c2aac395c25696b2c251f13ec24e5a2fc244f79fc17e92afc0c99b53c047c27ebf16cc31bf127549bd68541abd635636bcb499b3bc53f60abbc864ccbbc3745abbc060fabba7e2a8bb3418a8bb1884c3bace1b3bb9d0372db94cd0e8b9388b3db9375b9fb8e17e1bb86bdc5eb84bc6d0b846c6edb7f81430b7c8b347b7b5fe2fb7993085b78e6097b78a7264b75a353eb754e947b60de1c1b5c10d88b5a4d64fb59b7a3ab55bb435b5582c3eb552ebcbb54488cab530286ab50cda0bb4dc7c21b48a66c7b4098ec8b37d6ce8b363f10bb2173e28b2115aa0b1c24a7fb17c3b22b13403f7b11c225a
  | 7, 10 => 0xd600ba5dd5fe0f03d4c61c2dd45cea96d43ee6d4d42cc3efd40d082cd3e51f19d3e17c61d39c51fed2bf91f9d28a48fcd275bea4d240b5b8d2053240d202a09cd1d9f268d1d9204fd16d7dc2d15ac8aad144a0a0d140a754d130158dd0f9b3c2d045cd86cfce2b98cfcce651cf007eb0cefcf6b9cec838b8ce860bb7ce638dd7cded8847cd886acdcd7b9949cd2dcdf1ccb0237dcc669e25cc478247cc057ca9cb214f4fcb1e4658cb05e4b0c9ca8099c9ca2314c945605bc8c84686c8c44279c8a27a5ec88e6ccdc86f33eac7d6f5bac7846e85c76058dbc72e71cbc6e1bd74c67ed741c59b4121c56630fac55a2346c537b917c5321e52c53154c8c4aab6cc
  | 7, 11 => 0xe8ff6100e8b96856e7d97a98e744fa7de6a219eae668c321e61d1459e603d098e5d3c32de5abbc3ae592816be5661d35e4d7559fe485ba91e411e8c5e3e115d3e36f4b14e31ab5a9e2a5312be2690cf4e1e899f6e17f25fde13de105e1271020e0e9f8b1e0a04c60e02fe6a6df358e02de717c6ede50faa1de1622acde096a95dde397fcdd5f9754dd4a099fdd455094dcc11cffdc57c609dc3a75c6dc198727dbbbd8b2dbb49797dba99926db57c61adae8fa02da706628d9ec8cf9d9bf5e17d969bdaed8d29febd8b84927d8b3a6c1d8540ed5d7e9df34d7b888aed79fc674d739dc77d6f55ebbd6cf33c0d6cee20ad682427ad670a0d3d63f6913d61d082d
  | 7, 12 => 0xfad4f1fafa6d2ca9fa1d8ca5f9dc8960f9c01992f9b12052f96a46d3f9573119f8d54773f8aa079bf870220ef8633169f85763bff7ae3510f74cecf1f7481018f67c0887f6728ad6f665e77af5ef30d3f4f61812f4dc82a0f4d3bca8f4cad83af4b52652f48dc47df4216b0bf417d57ff3c3f0e4f3a93316f2967310f26323a3f2536c16f2366f09f234ecb7f22ac0b5f1ee5b8bf0ca90eaf0b3f493f0b3b958f09c7637f008d9a9efd50b66efa14faeef728f91ef5a62ccef2bee39ef189e53ee9f484bee893859ee587d50ee0f2c2aedb1d2a7ed853575ed235c24ec63bf3bec1a5c24eb936030eb477ce2eab89a10ea5ac554ea4dbb54e9d2a346e99f4477
  | 7, 13 => 0xff3a73d5fd9c6aa0fd90dc53fd3d5f87fc792c06fc5978d2fbb19da8fb44f4a7fb3400ebfaebec65
  | 8, 0 => 0x299e18fb28e43b1e28d33cda28c93b4a2603f20d25b8ea7e25050bbd24adcced24582c8423d4433c23c8f7f12276c64521b11340211ed87820d53b2f20d44a152073dbac1f7a0c981f233dd11e7a9e281d6cc1251d29cf891cf51ab41b5611741a69146e19cec221198c7073194af0fa191da05119056fde179e9253168f19c115c9f8f414e4c63813e03d4013d5d67113525e1412afea6012034bf41134d98b10fb98ac10cf47f7100673930f4b63b70ce1d5850c5d09e50c3965cf0b907baf0b0c56a20b0609310a7c280e0a1fa6d60959750709362f25090539cd085d45d5072f7f9a0703f3cf0455b239039fa6b502c61e3b021425eb0207384501203cb5
  | 8, 1 => 0x462e36a1454ab35b451c491b44a1f912446905d6431145a44210a9cf41dca50e41bedf38416b83fa41579f7d412e2e314129e34b40cb005240bb73744005044c3fb6052e3f4c73e93f3c68383ef727893ed3e4373eb9d19d3ea9d6383e8e344a3e70b6583d156d413c9cdd8f3b860e3b3b6409d33ab9038339a40a08394fb8b4392c4c5d3918c5e238b598033878e26b379bce513758d8c13740a3f83670394335099d5034ee810e3415ef493380ffa7326090e2322fe9df3209bee4316461b03157935130f8a7682fd2b83c2ecb0af82e8161812de250752d8fa4172c6d94d32c54b4db2c07c3d52b6edaf12b61d0852b1fd4852a23fcd82a134ad929cf964b
  | 8, 2 => 0x6151ec7461437d3a60de9ed75ffebdc45fe8db155ed814615e9179445e7a70745e76f40d5e46c38d5e10b92b5dfdfb1f5df314645dd1ec855d85382e5d220a4f5cf92bd15cd9d4965ccd19515c5a729c5c09abb45b4e31865b104e755b0a368f5b03cc9f5ab1743c5aa50f235a659f515a3189ca598a107858d9d41758afec955759a0dd56cab36256bc14ea555817c955229a3554faa4b6536d36bc52f4ce4052d9dbb352c7434052877815526dcb4f5263dbb45259d3f651e8ca4851b693ab4fd860234ef8d9b44d654bd94d625a1e4bc1e32f4bb054c54b7de22048c49ed048812873485d335648262bfc479eb2bf4747e7a84729fcca46a7880d46a00c7e
  | 8, 3 => 0x7dbe67387caee35a7c64df8a7bf5a68f7be224367b71e4607b6994847b4f81ea7a915ed17a5260d57a4a86af7a12c5ce790c87ae78bbf1df78684b4e781bbe887761408c775fe21d771805597656ba3b75f5044775ae762f73ed845973e2a59b73d65445739aba4d737eae2a712eded371246430709007b36ffb47d66e9f6f316ddf9bf86ddf391b6db8b9526d7021b16ce1db266ccba2d86c7230226bc50eb06ba28d866b6945db6aad1ab56a08f33d69a020e96990f25068cac9576810f87c67fe436467d1ec9566a00faf6633c4bb661c891c65a9e55465a3f96a6589e6d0657e3cb1641f14036388f31c6256236e623d59bb61c4ca0961aab76f619d587e
  | 8, 4 => 0xa1227608a0580e3aa01ea3699fdffdca9e7fde839d74f3089d5b548d9d4346a79c702a6a9bdba5659b2729919a6fb1559a1ae87b99f3538199563c299953801d9856c76d973ed5bb971b78fa96bfd52d95f61702943c37c093ef512a936e5d7d924c0e4492251e76913ca0a890f3b9b09016997d8fd5b8278f50254b8e53f6198e51afca8d7050208d0962348cf9d90f8cf5db518ca08ee28bf9ac1f8b313f378a80765f8a59084f8a4cadd08a31c075887fc317873abcfc873a7812869920c38679d8ee863e8dca85d3cf8785618e7784554d618379858d8335bccb82912c5381825f1680761e00805cdfa17fdacc907f4e6f717e439ce07e29b6107dc3de7e
  | 8, 5 => 0xc1c7c6d9c1905420c0b1d38bc01f313fbf45b7d7be91cc00be9151c1bd0b56b6bcfc50b1bceb6dddbcd86f7ebca76cc7bc61b383bbec2fc5bb73ec4ebb377dedbb004d94baf6b536bad4500ebac7e909ba7e2584b91526ddb8a6039ab7f3667ab74b13ccb6e81122b5c96880b3a73663b38bd90ab36f1e86b359fd8cb3491b5db3294770b2eae545b270e6dfb1c7f7b8b1b9b89cb1aaa775b1835a13adeac070adb40031ac857047aba938e9aba72f48ab8d39dcab8343f3aaab0016aa913bfaaa8f5ebaaa085ec7a9167427a8adeb37a86d7689a7451c10a69ea38aa676e48fa6132c8fa570bcdca53e5d47a3bc95ada2dc573ea2856c09a23a47c4a22ad984
  | 8, 6 => 0xdf7e4a35df632782df333469df3041e7deea97d0ded08536de2863bfdd2676c2dbfc84aadb9cc1d4db6181a4db194a79da67937eda3bba91d980a4dad92f797bd909a4cbd8bf007fd8233b4ed76b586dd7575791d74a8cf3d744e4e4d7244ef1d64c5e49d57b2f68d513ef94d513864bd4f48d21d4e71ac7d4950c5cd4289873d303e22ad2e7ae7fd220727dd2093797d170931fd134612bcfe6e6c3cf7e006acf56029bcee4c0d7ce88a557ce077de0cdfdc547cca371dacb9ed109caa8a944ca6f605dca5fb61aca247a61c93813c2c87dfbd2c8056c20c74fc98cc749d4ecc4c3a943c397ce49c30c1d85c2938dd3c2797b39c25b793ec24a4dcbc2054b3f
  | 8, 7 => 0xffdd1f43ff42f187fea82cddfe1aa226fe120a71fcfd74c7fc1715cdfbd7cab9fbb7c077faea3f8cfa551912fa3b72c5fa0434e2f9305a69f8213c27f7cd2e3af7705476f6ba45b7f65a6128f5d284e5f4eb2b32f4e5aef1f412b20ef3af6996f2d80fa1f2301733f1551f9ceffe5403efbf048eef463ff4ee43f5cfedc89cd9ed87fde6eb9a0147eb6e52dfea8212b6ea5ac554e9b0e5b2e98d012ee7a23e5ee7489cb8e6c9add1e6b6c017e60659a2e5b3348ae548998ee5439b84e4fa4eb6e4ee52bee43e99c8e3e7eb29e3db6be9e39c45fae25122e0e2079320e1b418c1e144e1cae02ff8c6dffc3c88dff6d8e6dfdc66f4df80c0bc
  | 9, 0 => 0xf7e6f7f4f4ea3e47f1b3c92fdec9a6b6ddcd7784d54d50f2cd3d5fe9c56e85b2c2f82f95b777c4cfb398956eaa83b7fa90a7af9c904481bd8e70a8f485e9baae7be7163e4d8b8bdc4328eb013d421e4436c21e2331caa44b30be63352efa42272a92cbe419d937851467593812859ef0120d0f3e11f2fca40ebf39420c51f0e90a79ceff0542e9eb
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffffaaaaffffaaaa0000000000000000ffff0000ffff0000ffff0000ffff0000f000f000f000f000f000f000f000f000cccccccccccccccccc00cc00cc00cc00ffffaaaa00000000ffffaaaa00000000ff000000ff000000ff000000ff000000fcccf000fcccf000fcccf000fcccf000ffffffffffffffff0000000000000000
  | 0, 1 => 0xffffaaaa00000000ffff000000000000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0ffff0000ffff0000ff000000ff000000aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaffffffff00000000ffffffff00000000ff00ff00ff00ff00ff00ff00ff00ff00f0f0f0f0f0f0f0f0f0f00000f0f00000cccc0000cccc0000cccc0000cccc0000
  | 0, 2 => 0xffffffffffffffffff00ff00ff00ff00ffffffff00000000ff00ff0000000000ffffaaaa00000000ffaaaaaa00000000ff00ff00ff00ff00ff000000ff000000fcccf000fcccf000fc00f000fc00f000ffffaaaa00000000ff00aa0000000000ffffaaaaffffaaaaffffaaaaffffaaaacccccccccccccccccccccccccccccccc
  | 0, 3 => 0xccccc8c8ccccc8c8ccccc8c8ccccc8c8feeefaaafeeefaaafeeefaaafeeefaaacccccccccccc0000cccccccccccc00000000000000000000ffffffffffffffff0000ffff0000ffff0000ffff0000ffffffff0000ffff0000ffff000000000000ff00ff00ff00ff00ff00ff0000000000ffffffff000000000000000000000000
  | 0, 4 => 0xff00ff00ff00ff000000000000000000ff00ff0000ff00ffff00ff0000ff00fff0f0f0f0f0f0f0f0f0f0f0f000000000cccccccccccccccccccccccc00000000ccccffffccccffffccccffffccccffffcc00cc00cccccccccc00cc00cccccccc00000000ffffffff00000000ffffffffcccc8888cccc8888cccc8888cccc8888
  | 0, 5 => 0xcccccc88cccccc88cccccc88cccccc88ffffaaaa00000000ffffffff00000000f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c000005555ffffffff00005555ffffffff0f000f000f000f000f000f000f000f00ffffffffffffffffff00ff0000000000ffff000000000000ffff000000000000ffffaaaaffffaaaaff00aa00ff00aa00
  | 0, 6 => 0xff00ff00ff00ffff00ff00ff00ff000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0fffff0000ffff00000000ffff0000ffff33333333333333333333333333333333ccccddddccccddddccccddddccccdddd00ff00ff00ff00ff00ff00ff00ff00ffff00ff0000000000ff00ff0000000000f0f0f000f0f0f000f0f0f000f0f0f000
  | 0, 7 => 0xffffffffffffffff00000000cccccc00cccccc00cc00cc00cc00cc00ffff0000cccc0000ffff0000cccc0000fc00fc00fc00fc00fc00fc00fc00fc00f0fff0fff0fff0fff0fff0fff0fff0fffffffafaf0f0f0f0f0f0f0f0f0f0f0f0ffffeeeeccccccccccccccccccccccccff00aa0000000000ff00aa0000000000
  | 0, 8 => 0xffffffffffffffffffff0000ffff0000ffff0000ffff00000000000000000000ffffffaaff00ff00ff00ff00ff00ff00fffffafafffffafa0000000000000000ffffffffffffffffffffaaaa00000000ffffaaaa00000000000000000000000033330000333300003333000033330000ff00f000ff00f000ff00f000ff00f000
  | 0, 9 => 0xf0f0f0f0f000f000f0f0f0f0f000f000ffff0000cccc0000fcfc0000cccc0000f0f0f0f0f0f0f0f0f0f0a0a0f0f0a0a0ffffffffffff0000ffff0000ffff0000ccccc0c0ccccc0c0ccccc0c0ccccc0c00000ffffffff00000000ffffffff0000cccc0000cccc0000cc000000cc000000ccccaaaaccccaaaaccccaaaaccccaaaa
  | 0, 10 => 0xffffffffccccccccccccccccccccccccffcc0000ffcc0000ffcc0000ffcc0000ffff00000000ffffffff00000000ffffffffffaaffffffaa0000000000000000cccccccccccc8888cccccccccccc8888ffffffff00000000ffff0000000000000000ffff0000ffff00ffffff00fffffffcfcf0f0fcccf000fcfcf0f0fcccf000
  | 0, 11 => 0xff00aa00ff00aa00ff00aa00ff00aa00ff00ff00f000f000ff00ff00f000f000cccccccccccccccccccc0000cccc0000ffffffff00000000cccccccc00000000cccccccccccccccccccc888800000000cccccccccccccccccccc8888cccc888800000000ffffffff00ff00ffffffffffffffffff00000000ff00000000000000
  | 0, 12 => 0xffffaaaaffffaaaaffaaaaaaffaaaaaaf0f0f0a0f0f0f0a0f0f0f0a0f0f0f0a0ff00ff00ff00ff0000ff00ff00ff00ffffffffaaff00ff00ffffffaaff00ff00ff00ff00ff00ff00ff00aa0000000000ff00fa00f000f000ff00fa00f000f000cccccccccccccccccc000000cc000000ffffffffcccc0000cccc0000cccc0000
  | 0, 13 => 0xcccccccccccccccccc00cc0000000000ff00ff00ff00ff00ff00aa00ff00aa00ffffffffffffffffff000000ff000000ffffaaaacccc8888cccc8888cccc8888fcfc0000fcfc0000fcfc0000fcfc0000ffff0000ffff0000ff0000000000000000ffff0000ffff0000ffff0000ffff00ff00fa00ff00fa00ff00fa00ff00fa00
  | 0, 14 => 0xffff0000ffffffff0000ffff0000f0f0f0a0f000f000f0f0f0a0f000f000f0f0f0f0f0f0f0f0f000f000f000f00000ff00ffff00ff0000ff00ffff00ff00ff0000ffff0000ffff0000ffff0000ffcccccc00cccccc00cccccc00cccccc00cccc5555cccc5555cccc5555cccc5555ffffffff0000000000000000ffffffff
  | 0, 15 => 0xffffffffffff0000ffffffffffff0000ffff00ffffff00ffffff00ffffff00ff00ff000000ff000000ff000000ff0000ffffffffffffffffffffffff000000003333222233332222333322223333222203330fff03330fff03330fff03330ffff0f0f0f0f0f0f0f0f0f0a0a000000000ffffff00ffffff00ffffff00ffffff00
  | 1, 0 => 0xaaaaaaaaffaaffaaaaaaaaaaffaaffaa33333333333300003333333333330000aaaaaaaaafafafafaaaaaaaaafafafafccccffccccccffccccccffccccccffccffffffff00000000ffffffff0000ffffffffff00ffffff00ff00ff00ff00ff00ffffaaaacccc8888ffffaaaacccc888800005555000055550000555500005555
  | 1, 1 => 0xffffffffccccccccffffffffccccccccfcfcfcfc00000000fcfcfcfc00000000fcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcffffffaaffffffaaffffffaaffffffaa0000ffff0000cccc0000ffff0000ccccccccccccccccccccccccccccffffffffffffaaaa00000000aaaaaaaa00000000ff00ff00ff00ff00cc00cc00cc00cc00
  | 1, 2 => 0xf000f000f000f000ff00ff00ff00ff0000ff00ff00ff00ff00ffffff00ffffff0f0f0f0f0f0f0f0f0f0f0f0f00000000ffffaaaaffffaaaaaaaaaaaaaaaaaaaaaaaaaaaaffffffffaaaaaaaaffffffffffff0000cccc0000cccc0000cccc0000fffffafafffffafafffffafafffffafaffffaaaaaaaaaaaaffffaaaaaaaaaaaa
  | 1, 3 => 0xffff0000f0f00000ffff0000f0f0000000ff0fff00ff0fff00ff0fff00ff0ffffffffffffffff0f00000000000000000cccc00cccccc00cccccc00cccccc00cc00ffffff00ffffff00ffffff00ffffffffaaaaaaffaaaaaaffaaaaaaffaaaaaaffffffffffffffffffff000000000000ff00ff0fff00ff0fff00ff0fff00ff0f
  | 1, 4 => 0xff00ff00ffffffffff00ff00ffffffffffccffccffccffccffccffccffccffccffffaaaaaaaaaaaa0000000000000000ffffaaaaffffaaaafafaaaaafafaaaaaff00ff00ff00ff00ff00cc00ff00cc00ff00ffffff00ffffff00ffffff00ffffffffffff00000000ffffff000000000000000000ffffffffffffffffffffffff
  | 1, 5 => 0xffffffffff00ff00ffffffffff00ff00aaaaaaaaffffffffffffffffffffffffffffffff00000000ffffaaaa00000000ffeeaaaaffeeaaaaffeeaaaaffeeaaaaffffffffffffffffccccccccccccccccaaaaaaaaaaaaaaaaffffffffffffffffaaaaaaaaaaaaaaaaffffffffaaaaaaaaffffffff00005555ffffffff00005555
  | 1, 6 => 0xffffaaaaffffffffffffaaaaffffffff0000000000000000ff00ff00ff00ff00f0fff0fff0fff0fff0f0f0f0f0f0f0f0ffffffffff00ff00ff00ff00ff00ff00aaaaaaaa00000000ffffffff000000000f0f0f0f0f0f0f0f0f0f00000f0f0000ffff0000ffff0000fff00000fff0000033333030333330303333303033333030
  | 1, 7 => 0xccccccccccccccccccccffffccccffffffaafaaaffaafaaaffaafaaaffaafaaafefeaaaafefeaaaafefeaaaafefeaaaa00000000ffffffff0000ffffffffffffaaffaaaaaaffaaaaaaffaaaaaaffaaaa000000000000000000ff00ff00ff00ffffff0000ffffffffffff0000ffffffffffffaaaaff00aa00ffffaaaaff00aa00
  | 1, 8 => 0xffffaaaaffffaaaaffffffffffffffff00ff00ff0fff0fff00ff00ff0fff0fff00000000ffffffff00000000ffff0000ff00ff00cc00cc00ff00ff00cc00cc00fffffafaf0f0f0f0fffffafaf0f0f0f0ffffaaaaeeeeaaaaffffaaaaeeeeaaaa00ff00f000ff00f000ff00f000ff00f000005555000055555555555555555555
  | 1, 9 => 0xffffffff0000ffffffffffff0000ffff0000ffff000000000000ffff00000000f0f3f0f3f0f3f0f3f0f3f0f3f0f3f0f3cccccfcfcccccfcfcccccfcfcccccfcff000f000f000f000f000f0000000000000000000ffff000000000000ffff0000aaaaaaaaaaaaaaaaaaffaaffaaffaaffffccffcccccccccccccccccccccccccc
  | 1, 10 => 0x555555005555550055555500555555ffff0000ffff0000ffff0000f0f00000ffffeeee00000000ffffeeee00000000ff00ff00ff00f000ff00ff00ff00f000ccccffffccccffffccccccccccccccccaaaaaaaaaaaaaaaaffaaffaaffaaffaaffff0000ffff0000fcfc0000fcfc0000ffffeeeeffffeeeeffffeeeeffffeeee
  | 1, 11 => 0xffff0000ffff0000ffff0000cccc0000ccffccffccccccccccffccffcccccccc00ff00ffffffffff00ff00ffffffffff3333330033333300333333003333330000fc00fc00fc00fc00fc00fc00fc00fcff00ff00fc00fc00ff00ff00fc00fc00ff00f000f000f000ff00f000f000f000ccccffffccccccccccccffffcccccccc
  | 1, 12 => 0xf000f000f000f000f0000000f0000000ffffccccffffccccffffccccffffccccffffffff00000000ffccffcc00000000f000f000f0f0f0f0f000f000f0f0f0f0ffffaaaaf0f0a0a0ffffaaaaf0f0a0a0ffffaaaaffffaaaaeeeeaaaaeeeeaaaaaaaaaaaaaaaaaaaaffffaaaaffffaaaaaaaaaaaabbbbbbbbaaaaaaaabbbbbbbb
  | 1, 13 => 0xaaaaaaaaaaaaaaaaaaaaffffaaaaffffccccccffccccccffccccccffccccccfffffff0f0f0f0f0f0f0f0f0f0f0f0f0f0000000000000000000000000ffffffffffff0000ffff0000ffff0000ff000000ccccccccccccccccccffccffccffccff0000ff000000ff000000ff000000ff00cccc0000cccccccccccc0000cccccccc
  | 1, 14 => 0x3333333333333333333300003333000000ff00ff00ff00ff00ff00ffffffffffffffffaa00000000ffffffaa00000000cccc0000cccc0000cccc0000000000000000ffff3333ffff0000ffff3333ffff0f0f0f000f0f0f000f0f0f000f0f0f000f0f0f0f0f0f0f0f0f000f000f000f000000ffff0000ffff0000ff000000ff00
  | 1, 15 => 0x555500005555fffffffffffffffff0fff0fff0f0f0f0f0fff0fff0f0f0f0ffffaaaaffffaaaaffffaaaaaaaaaaaaffff0000ffff3333ffff0000ffff333333333333333333333300330033003300ff00ff00ff00ff00fc00fc00fc00fc00f0f0f0f0f0fff0fff0f0f0f0f0fff0fffffffffff0f0f0f0fffffffff0f0f0f0
  | 2, 0 => 0xf0f0f0fff0f0f0fff0f0f0fff0f0f0ff00ff00ff00ff00ffffffffffffffffffff00ff00ff000000ff00ff00ff000000ff00ff00ff00ff00ff00000000000000f0fff0f0f0fff0f0f0fff0f0f0fff0f0ffff0000ffff0000ffffffffffffffff0000000000000000ffff0000ffff0000ffffaaaafafaaaaaffffaaaafafaaaaa
  | 2, 1 => 0xffffaaaa00000000ffffaaaaffff0000ffff0000f0f00000f0f00000fffaaaaafffaaaaafffaaaaafffaaaaaffffffffccccccccfcfcfcfcccccccccffff0000ff000000ffff0000ff000000ffff0000ffff0000ffff00ffffff00fff0f0f0f0f0f0f0f0f0fff0fff0fff0ffffaaaaaaffaaaaaaaaaaaaaaaaaaaaaa
  | 2, 2 => 0xffff0000ffff0000ffff0000ffffffff00005555000055550000000000000000ffff0000fcfc0000ffff0000fcfc0000ffffffffffffffffffffaaaaffffaaaafffff0f0fffff0f0fffff0f0fffff0f0bbbbaaaabbbbaaaabbbbaaaabbbbaaaaff00fc00ff00fc00ff00fc00ff00fc000f0f0f0f0f000f000f0f0f0f0f000f00
  | 2, 3 => 0xaaaaaaaaffffaaaaaaaaaaaaffffaaaaff00cc00ff00cc00ff00cc00ff00cc00ff00ff00ff00ff00ff00ff00cc00cc000f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c00000000ffffffff00000000ff00ff00fff0fff0fff0fff0fff0fff0fff0fff0fffffffffffffffff0f0f0f0f0f0f0f00000ffff0000ffff0000ffffffffffff
  | 2, 4 => 0xff00ff0000000000ff00ff00000000000000ff000000ff000000ff000000ffffffffffffffffff00000000ffffffff00000000ffffffff0000000000000000ffffffffff00ff000000000000000000ffffaaaaffaaaaaaffffaaaaffaaaaaaffffffff00000000fffff0f00000000000ff00ff00f000f000ff00ff00f000f0
  | 2, 5 => 0xffffffff00000000ffffcccc00000000ff00ff00ff00ff00ffffffffffffffffff00ff00ff00ff00ff00ffffff00ffffffffffff00000000ffffffff00ff00ffff00ff00ff00ff00ff00f000ff00f000ffffffffffffffff00ff00ff00ff00ff00ff00ff00ff00ff0000000000000000ffffaaaaffffaaaaffffaaaa00000000
  | 2, 6 => 0xffffaaaaffffaaaacccc8888cccc8888aaaaaaaaaaaaaaaabbbbbbbbbbbbbbbb0000ffffffffffff0000ffffffffffffffffffffff00ff00ffffffff00000000ff00ff00ff00ff00ff00ff00ffffffffaaaaaaaaffffffff0000000000000000ffffaaaaffffaaaaf0f0a0a0f0f0a0a0ffffff00ffffff000000000000000000
  | 2, 7 => 0xf0f0f0f0f0f0f0f0f0f0f0f0ffffffffffffffffffff00000000000000000000ffffffff00000000fff0fff000000000aaaaaaaaaaaaffffaaaaaaaaaaaaffffffffffff00000000fcfcfcfc00000000ffffaaaaaaaaaaaaaaaaaaaaaaaaaaaa00005555555555550000555555555555aaaaaaaaffffffffaaaaaaaaaaaaaaaa
  | 2, 8 => 0xffaaaaaaaaaaaaaaffaaaaaaaaaaaaaaffffffffcccccccc000000000000000000ff00ff00ff00ff00ff000000ff0000ccccccccccccffffccccccccccccffffffff0000ffcc0000ffff0000ffcc0000fffffffffcfcfcfc0000000000000000ffff0000ffff0000ffcc0000ffcc0000ffffffffffccffcc0000000000000000
  | 2, 9 => 0x33333333333333333333333300000000ff00ff00ff00ff00ff00ff00ff000000ffffff00ffffff00ffff0000ffff0000cccc0000cccc0000ccccccccccccccccffaaaaaa00000000ffaaaaaa00000000f000f0f0f000f0f0f000f0f0f000f0f0ffffffffffffff0000000000000000000000ffff0000ffffffffffffffffffff
  | 2, 10 => 0x33333333333333333333333300000000000000000000ffff0000ffffaaaaaaaaaaaaaaaaafafafafafafafafffffffffffffaaaaffffffffffffaaaa0000000000ff00ff0000000000ff00ffffffffffffff0000ffffffff00000000aaaaaaaaaaaaaaaaaaaaaaaafffffffff0f0f0f0f0f0f0f0f0f0fffff0f0ffff
  | 2, 11 => 0x3ff03ff03ff03ff03ff03ff03ff03ffffffeeeeccccccccffffeeeeccccccccffaaaaaaffaaaaaa0000000000000000ff00ff00ff00ff00ff00ff00f000f000fffffafa00000000fffffafa00000000ffffffff00ff00ffffffffff00ff00ff0000ffff0000ffff0000ffff0000000000ff00ff00ff00ff00ff00ff00000000
  | 2, 12 => 0x5555000000000000555500000000aaaaaaaaaaffaaffaaaaaaaaaaffaaff00000000ff00ff0000000000ff00ff00ff00ff00ff0fff0fff00ff00ff0fff0fff03ff03ff03ff03ff03ff03ff03ff03ffffccccccccccccccccccccccccccccffffff00ff00ff00ff00ff00ff00ff00ff00000000000000ff00000000000000
  | 2, 13 => 0x3333000033330000333300003333ccccccccffffffffccccccccffffffffffffffffffffffff0000ffff0000ffff0000ffff0000ffff0000000000000000f000f000f000f000f0f0f0f0f0f0f0f0ffffffff00000000ffffffffffffffff0000000000000000ffffffff00000000000000000000ffff000000000000ffff
  | 2, 14 => 0xf000f000f000f000f000f000f000ff0f0fffff0f0fffff0f0fffff0f0ffffffccffccffccffcc0000000000000000000000000f0f0f0f000000000f0f0f0fffffffccffffffccffffffccffffffccccccccccccccccccfffffffffffffffffffcfffcfffcfffcfffcfffcfffcfffcffff0000ffff0000cccc0000cccc0000
  | 2, 15 => 0xf0f0f0f0f0f0f0fffccccccffccccccffccccccffccccccff000000ff000000000000000000000000000000333333330000000033333333ffffccccccccccccffffccccccccccccffffccccffffccccccccccccccccccccffffffffff000000ffffffffff000000f0f0f0f0f0f0f0f0ffffffffffffffff
  | 3, 0 => 0xfff0f0f0fff0f0f0fff0f0f0fff0f0f0fffffffff0f0f0f0f0f0f0f0f0f0f0f0ffffffffffccffccffffffffffccffccfffffffffff0fff0fffffffffff0fff0ffffff00ffff0000ffffff00ffff0000ffffccccffffcccc0000000000000000fff0fff0f0f0f0f0fff0fff0f0f0f0f000000f0f00000f0f00000f0f00000f0f
  | 3, 1 => 0xfffffcfcfffffcfcfffffcfcfffffcfcffffffff00000000f0f0f0f000000000ffffffffffffccccffffffffffffcccc0303030303030303030303030303030300000000000000003333333333333333ccffccffccffccffccffccffccffccfffffffffffffffffffffffffff0f0f0f0ffffffffffffffffffffffffff00ff00
  | 3, 2 => 0xfffff0f000000000fffff0f000000000fff00000fff00000fff00000fff00000ffffffffffffffffffffccccffffccccffffcccc00000000ffffcccc00000000fffffffffffffffffcfcfcfcfcfcfcfcffccffcc00000000ffccffcc00000000fff0fff000000000fff0fff00000000000330033003300330033003300330033
  | 3, 3 => 0xfff0fff0fff0fff0f0f0f0f0f0f0f0f0ffff0000000000000000000000000000f0f0f0f0fffffffff0f0f0f0fffffffffffffff0fffffff0fffffff0fffffff0fff0fff0fff0fff00000000000000000ffffffffffffffffffccffccffccffccffffffffffffff00ffffffffffffff00ffccffccffccffcccccccccccccccccc
  | 3, 4 => 0xfcfcfcfcfcfcfcfc0000000000000000fffffffffffffffffff0fff0fff0fff0fffffffff0f0f0f00000000000000000ffffff0000000000ffffff0000000000ffffffffffffffffffffffffffff0000ff00ff00ff00ff00f000f000f000f000fffffffffffffffffffff0f0fffff0f0ffffff00ff00ff00ffffff00ff00ff00
  | 3, 5 => 0xffffffffffffffffffffff00ffffff00fffffffffffff0f0fffffffffffff0f0fffff0f0fffff0f0f0f0f0f0f0f0f0f0fffff0f0f0f0f0f0fffff0f0f0f0f0f0fffff0f0fffff0f00000000000000000ff00ff00000000000000000000000000ffccffccccccccccffccffccccccccccfffffffffcfcfcfcfffffffffcfcfcfc
  | 3, 6 => 0xffffffffffffffffffffffffcccccccc
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x180802004
  | 5, 0, 0 => 0xc280e0400140c160083000a150681420005058501c0803a82c1a130600140c120284000a0b0880802005018340a1000280c04050400141e0a0702000a03050241000501818140100282c1a01060014160a048200ea030301408005
  | 6, 0, 0 => 0x5818500e0809d80c26070401800601868140e0800180c0a1289018186030580a080600180606050384600603014440c108018380b03028020c60181814051000180606050383e00605818141e008018160d028401800601818140e0e8018380305038201b60d0641c1006061806060b81420006
  | 6, 0, 1 => 0x1818320e08001806061881420006058340a080600180c0a070405800601818143008001816110a0381000601818140e1780185c0605038200060181814250800180606050b420006030281c2016001806060504056006030a80a100606180c190709018186058a414010600180c0a0903820006
  | 6, 0, 2 => 0x58186e0e0803180c150503820006030581c040609d816060288818006018181405040018060a080d8360060a8281a0e08001806060101420006058185005080018160a0704018356058440c050200180c16028306800601818140e19801806060503848006018181c2019001816050203036006
  | 6, 0, 3 => 0x1818800e0800180c0a07020580061f818140e0803181606028f818006030280a10160018163d1e03818006058440c0a00801806061d8406400601818143a080018160d028306800603014080c108018160a00830360060e0182c05080318060605038720060181870050800183803030281c206
  | 6, 0, 4 => 0x3028020c108018140e0803094006058340a49060018380b06814200c6018181c08190018160a0712036006018180a10190018060605038080060191c140e08119806060501468006018188a0e0800180c16028101800601818140e0811181611050241000621818140e08109806060503882006
  | 6, 0, 5 => 0x1818140e0815180606050806c00601818140e298018a414070401846605814200c2880181606051401800601818144f0800183803030281c086058340a040600180c0e080c8580060e00c0c0a028418160a2703818006030281c341600181606051342007601930140e08001806060503896006
  | 6, 0, 6 => 0xe00c0c0a070d18060605038b400603014200c2c801806060513420006088182c05080018380605038202c6031600a100600182c05080303600605818280e0801d8382e030281c106018281c200d801816060b80418006018181c34190018060605038ae00601958140e080018aa0a0704018006
  | 6, 0, 7 => 0x181814660800181606070401865632018700e0800180606318382000601818280e0800181611068142000601818c40e08001816110101410006058180a61060018520a071801800601818be0508001806062f0382000601818140e2e80187a0a07170180060e00c0c0e080c98060605038b6006
  | 6, 0, 8 => 0x5818140e360018060a358382000605818040106001816060502420076059a80a10060018160e08030d2006018281c080d8018060a028403600601818d00e080018166706814200060b0341c100609d8a40a04840184660181814081b0018060a0708c3600605818620106001816470503810076
  | 6, 0, 9 => 0x8948140e04001806061e0382000601818140e390018060a01038100060181814341b00182c0d0284018006018182e0e0809d8160605038e2006030281c10061c180647050381000605038201b1600181606029bc180060302820361600181606370382007606814200c108018166d0284018466
  | 6, 0, 10 => 0x5818020c190018167705038200c60d0284a1006061806063703820006018181476080018380b03014080c6018181475080018060e080c836006018181409080018060a070d03600603038200c3a001816730704018006030580a100600180606080d86400605818be0e081518060a0683820006
  | 6, 0, 11 => 0x1818140e3d80180606050ec200060e00c0c0a080d98160605030f4006018f4140e0800180606051e4200060303c140e080018f0030103820006
  | 7, 0, 0 => 0x2c224705038100070002c0c8202840180070002d0206050382000700000160d0284018006001f00c0a07020181870002c0c17080306c2770002c0c0a0284100007001fc060605038200070002c0c0e12030640070002cfc0e08030fa0070002c0c0a02830820070002c0c4007020180070002c06060503868007001f00c0a0284018187001f0340a070401818700044060a0704036007
  | 7, 0, 1 => 0x2c0c0a070410a0070002c2e0e08030362770000c0c0a2f838200070002c140e420303600700070160605094200c70002c0c0a0715c180070002c0c0202830680070002c140d080306c0070020c0c0a0704018007000701606050b4200c7000181408060d8420070002c0c0a390306c007000281c230606c420070002c0606070406400700070160605040182b70002c0c0a0702100007
  | 7, 0, 2 => 0x2d18062f838200070002c780e0803036007000440c0a0284042007000281c080606c420070002c0c0a02810180070002c140e08031160070002c140e39030360070002c0c0a07228180070002c0c0a07041120070002c22060b838202770002c0c0508220180070002c140c1a0d8360070002c8e0a028401846700018140e0821c420070002c0c0a070310c007000280a100606c42007
  | 7, 0, 3 => 0x2c0c0a072481800700244060605038200070002c220a06838200070002c0c050403064007000701690030281c107000701606050c0200c70023c0c0a47038180070002c22061e038200070002c200c1b0c836007000440c0a07020420070002c220605038e40070002c0c0508030fa0070002c220a01038100070002c2206050d06c0070000c0c0a46838200070002c8e0a0702018467
  | 7, 0, 4 => 0x2c220e080c8360070002c220605024200070000c0c0a07041000070002c0c0e080312c0070002c0c0a080312a0070002c14750803036007000000606050142000600018a40a02840180070007016060c838200c70002c1409080303600700018140e082504200700070160618814200c70002c220a070d036007001f00c0a12840181870002c0c0a0824c6c0070002c2206080d864007
  | 7, 0, 5 => 0x2c0c0e080313c0070002c0c3127840180070002c0c0a07040189d70002c0c0e4e030640070002cf00e08031360070002cf002080306c00700019340a07040420070002c2206051d4200070002d320a07040184670002c0c9807040180070007016064b838200c700070160605038480c7000000606050381000600018a40a070201800700070060605038200070002c140e0824c36007
  | 7, 0, 6 => 0x2c0c6705038200070002cf01101038200070002c0c0a5203820007001f00c0a070901818700070160601014200c70002c0ca307040180070002c0ca20284018007002840c0a0704018007001f00c1907040181870002c220637038200070002cce0a068382000700280f80605038200c70002c7a0a080306c0070002c0c3b060d0640070002d3e0a0702018007000701603030281c107
  | 7, 0, 7 => 0x2c0cac0503820007001f00c0a07030681870002c7a0a072ac180070002c0c0a0497418007002a8380b03028203670002c0c0a0e8306c0070002c0c40070306800700070160605014100c70002c223d0503820007002a416060503820007002a00c0a0704100007000194e05080304200700070160a080306c1b70002c0ca61e038180070002c0c0a070cd000070002c0c0a0704000a57
  | 7, 0, 8 => 0x2c146d07040184670002c0c0a070316000700018140e3903042007001f00c0e08030641870002c220605038f60070002c2206050ec2000700018140c1a0d8420070002c2e0508030360070002c0c0a070d100007000182e0e08030422770002c143b0803036007002bc0c3127840180070002c146a0704018007002b816060503820007000455a0605038200070007016110302820367
  | 7, 0, 9 => 0x2c2206050383a007000000c0a07040580060002c0cb508030640070002c0cb4028401800700070161105038201b70002c0c0a27820180070002c0c0e080c9000070007016b3030281c1070002c0c0a0803164007000281a0e08030420070002d620a0704018007002a8380b05038201b70002c0c0e061046400700018780e08030420070002c22060b814200070002c140e0e83036007
  | 7, 0, 10 => 0x18140908030420070000c0c0a07040580070002c0c05060d0640070002c0c0a0295c18007001f006060503820007000440c0a070d0420070002c0c0e08031742770002d720a07020180070002c0c1404840180070002c8e0a07030684670002d70060503820007000281c0c1a06c420070002d6e0605038200070002c0c1407040180070007016065b014200c700018200c1b0c842007
  | 7, 0, 11 => 0x2c0c0a5e838200070002c520a02820180070002c340a080306c0070007016061d840183270002c220605014400070002c0c0a080d80007700018140e0803178007000440c0e080c8420070002c0c0e020306400700018147508030420070002c2206050383e007002bc0c31080306c0070002c0c0a07041760070002c8e0e08030644670002c0c0a118306c00700038200c1906c42007
  | 7, 0, 12 => 0x2a816060501420007001e0040e08030420070002c0c0a070410e0070002d840605038200070002c0c0e08031820070002c0c0a0704180007000282c0d0704018007002bc220618838200070002c140e0806c000770002c0c0a072fc180070002c22060503846007000000606050386800600018a40a0703068007002bc620e08030360070002c0cbe0503820007000182e160704018277
  | 7, 0, 13 => 0x2c0c0a073201800700018141607040180070031c160605038200070007016060503820807000f4140e080304200700070160605038184170002c0c0e080318c00700018140e080318a007002a8160605038100070002c0cc402840180070030c060605038200070002c0c0e25830640070002c221a050382000700070160620038200c7000000606070406400600018a40e0803064007
  | 7, 0, 14 => 0x33c140e080319c0070002c0c0a6684018007002a838060503820217001fc520a070741800700018140e0e83042007000440606050384000700070140e080303621700070160605014183470002c0c0a0733018007000182e05080304200700018143b08030420070001814163a840180070002c0c196584018007002e4140e08031940070002c0c0a0704192007000700c0a080306c217
  | 7, 0, 15 => 0x2d2006050406c0070002c2206050b42000700070160607020183270002d843d05038200070002c142508030360070002c220605040560070002c140e69830360070023c060605038200070002c0cd205038200070002c14d1070401800700070160602840183270002c142d0803036007000702206050382021700070160605038080c70002c1410060ac360070034006060503820007
  | 7, 1, 0 => 0x2d200a07040360070002c143008030360070002c0c4f08030640070002c0c5e07020180070002c2206050385e0070002c0c0a07360180070002c0c0508031740070002c0c0a07041ae0070002c040508030004670002c0c0a27830680070002c220605094200070002c0c0a02974180070002d202905038100070002dac0a070401800700354220605038200070002c0cd40704018007
  | 7, 1, 1 => 0x2c0c0a07041c00070002dbe0a07040180070002c0c0a120306c0070002c0c4046840180070002c2206050c0200070002c0c0a07378180070002c2e0d070401827700070160605038960c7002bc0c0e08031ba0070002c0c0a07031b80070002c0c0e08031b60070002c0c19080306c0070002c0cda0704018007000003803030281c1060002c0cd90704018007000700c5205038200c7
  | 7, 1, 2 => 0x1fc520a028401800700068140e08030420070002c0c0e2b830640070002c220618814200070002c0c1407020180070002c0606050406c00700018140e08084000770002c320e08030360070002c0c0a07210180070007016e1030281c1070002cf09a01038200070002c620508030360070002c0c140284018007000182e1602840180070002c0ca7028401800700018140e1183042007
  | 7, 1, 3 => 0x2a0220605038200070002c520e04030640070002c220605038660070002c060a07040360070001814050824c420070002c220605038480070002c220607080640070002dc60605038200070002c140d07040180070002c0c173a84018277001fc520a07020180070002c0c0a07388200070002c0c400712c180070002c140e12030360070002c22060c838200070000c0c170503820007
  | 7, 1, 4 => 0x7016060513c200c70002c0c1473840180070002c22060101420007002a8160607040640070002c0c0a07040004270011ca40a07040184670002c040508030360070000c0c0a0704000467003980606050382000700019ca0a07040180070001814e40803042007002a8160605038680070002c140511830360070002c140d3a8401800700018140e0424c420070002c0c050803136007
  | 7, 1, 5 => 0x58180405080300018800018140e08031d81870010c0606050382000700018141602840180070002c220605014100070002dd60a070401800700018142508030420070002c0c0a073a8180070002c220a080d8360070002d440e08031d200700018140e110304200700018142d08030420070002cf002071c81800700018140e74030420070002c14050403036007000181410060ac42007
  | 7, 1, 6 => 0x2400c0a070404200700018143008030420070002c340a073d0180070002c0c0a02841280070002c140e08031e60070002c8e060503820077000701606070306832700070160605038ae0c70002c0c0a08031e40070002c0c0a08031e20070002c140e08031e000700019320a070401818700018141607020180070002c0c0a07041de0070002c0c0a073b8180070002c0c0a7684018007
  | 7, 1, 7 => 0x2c0c9a050381000700018320e0803042007003e0060605038200070002c0c0e2e830640070002c0c0a07031ee00700018620508030420070002c0c9a050142000700070162905038100c70002c0c5e07030680070002c2e0d02840180070002c0c0e08031ec007000701611030281c2070002c0c0a07021280070002c0c0508031ba007003d422060503820007001fd20290503820007
  | 7, 1, 8 => 0x18142a07040181870002c0c1407030680070002c22061d8406400700068140e08030001870002dfa06050382000700044060605014200070002c7a0a46838180070002df80a07040180070000c0c0a070403600700018140e12030420070002c7610060c8360070002c0c0a07031f60070002c0cfa07040180070002c0c0a7c84018007001f00c0a0715c181870002c0c0a1d84018007
  | 7, 1, 9 => 0x1f0140e080303618700018040508030420070002c0c0a81840180070002c0c0a07080000770002c800e080303600700148140e080300046700408170105038200c70002e00060503820007001fc520a07030680070002c0c0a080d9000070002c0c0a061046c0070004406060503810007001f00c0a080306c187003fc160605038200070000c0c0a07040420070002c0c0a7f04018007
  | 7, 1, 10 => 0x2c0c0a838401800700028200c1b06c420070002c0c1707020182770002c0c0e082ec64007001f0220605038201870041816060b838200c70002c0d05028401800700130520a070401800700000160602810180060002c0d0407040180070002c220620038200070002c140e061043600700190060605038200070002c0c17028401827700018140e498d042007001fc520e0803064007
  | 7, 1, 11 => 0x2c0d0d05038200070002c0c0a0708c18007000182c0e0803000277000440c0a080d8420070002c0c0a020306c0070002c0c0a86038180070002e160a07020180070002c140d02840180070002e140a0704018007000181c10498c84200700018140504030420070002c0c0a84840180070002c8e0a080306c4670002c0c0a07042100070002c0c0a029c8180070002c22060503882007
  | 7, 1, 12 => 0x7016062f038200c70002c220605014680070002c340a07040180070002c0c0a07448820070002c0d11070401800700071520b030281c1070002c2206050382044700070160605038ba0c70002c0c0a08032200070002c0c08060d8640070002c1405060d0360070002c1c23060c8360070000c0c0a1883820007000440c0a070421e0070002c140e87020180070002c140d0702018007
  | 7, 1, 13 => 0x2c0c0a02841260070002c220602840640070002c1c08060c8360070002c0c0a04820180070002e2e0a07040180070002c2206050380800700018141607030680070002c0c0a07040011670002e2a0a07040180070000c8e0605038200070002e280605038200770002c0a10060c8360070002c2247050382046700044140e0806c420070002e260a35840180070002c140e0203036007
  | 7, 1, 14 => 0x60a07040360060000c0d1a050382000700148140e08030360070002c0c0a070400e2770007016060a038200c70002c0c0a0725068007000182c0e08030640070000c0c0a8c838200070002c0c0a07021260070002c22060702064007000440c0a07040580070002c0c0a3a820180070002c0c0a14038200070002c140e0803230007000000606050406c00600018a40a080306c007
  | 7, 1, 15 => 0x2c0d1e02840180070002c0d1d07040180070002cf00207020180070002c0c0a080323800700018140e08032360070002c220605038960070002c0c9a05038680070002cf0020284018007000440c52050382000700018320e080300018700070fe2905038200c70002c0c0e08250640070002c140e2583036007000187610060c8420070000c0c0a01038200070001862050803000187
  | 7, 2, 0 => 0x7016060502018367000440606050386800700070160a0708c181b700018800e0803042007004840c0a07040180070002c0c0e08032400070000c0c0a07040001870002c8e0a07174184670002c0c9a07040640070002c0c9a01014200070002c224c05038200070002c7a0a02840180070002c0c0a181c818007000700c0a070412621700018140e0847c420070002c0c0a0734c18007
  | 7, 2, 1 => 0x2a8380b030280a1070002e26061e040180070002c0c1702820180070002c0c0a02874180070002c140e040319c0070002e440605038200070002c1a0e0803000277000440606070406400700070160a02840181b70023c16061e038180070002c0c0a1d8201800700018140e08200420070002d0402070401800700018140e06104420070000c0c0a07040004270000016060500418006
  | 7, 2, 2 => 0x700c0a0b038200c700018620e08030012370031c380b030281c107000181405060d042007000701611030281c08700018a40a07174180070002c0c1707030682770002c0cbe20038200070000c0c0a1c03820007002a8380b030281c0870002c0c0e6f030640070002c8e140704018467000701611030280a1070002c0606050384000700070160a07020181b70002dfa1a0503820007
  | 7, 2, 3 => 0x2c0c0e390306400700070160605038209470002c22060513c200070002c0c0c1a0d8640070002c0c0a2b8306c007000180a10060c8420070002c0c9707040180070002c140d07030680070002c0c05080324e00700018140e02030420070002c0c1602840180070002c144f08030360070002c040e080324c00700018140e080324b2470011c140e08030424670002c0c190704018007
  | 7, 2, 4 => 0x2c0c0a04830680070002c520a040306c007000701606690281c1070002c140e2b830360070007016064d0281c1070002c0c0a0288c180070002e5006050382000700018a41407040180070002c2206050806c0070002c220605038a600700230060605038200070002c1a0e08030640070002cf00218040180070045006060503820007001e006060503820007000181c08060c842007
  | 7, 2, 5 => 0xc0c0a0704000277004b00c0a070401800700018140e2583042007002bc0c3107020180070002c0c0a0724c680070002c2206070d0640070002c0c0a02840000770002c0d2b07040180070002c220605038ae0070002c225605038200070002c0c0a3a830680070002c22060503820547002bc0c3102840180070002c0c0e08032552970000c0c0a072ac200070002c1c0c1a0c836007
  | 7, 2, 6 => 0x2c22290503810007002bc060605038200070002c0c0a074c4200070002c040e0803001307004bc0c0a0704018007002a81606050406c007000702203030281c1070002c0c0e0824c640070002c0c7508030640070002c340a0702018007004b816065b038200c70002c0c0a07020000770002c0d2d07040180070002c220a07080360070002c0c0908030640070002c340a0284018007
  | 7, 2, 7 => 0x2c0c0a070427200700018140e084e0420070002c0c0a070426e0070002c0cb602840180070000c0c0a07040640070002c0c0a070426c0070002c220605134200070002d660605038200070002c140e040326a007004d00c3107040180070002c8e0a0704128467002a8160a07040360070002c0d3307040180070002cf0020703068007000181416070101800700018140e0808401327
  | 7, 2, 8 => 0x2c0c0a04030560070002c0c0508032540070002c140d071241800700070160a06838200c70002c7a0e08030640070002c220605038b40070007016061e038200c7000700c0a070201821700070160605038e40c70002c280e080300046700070160605030683670001a7a0a07040180070002c0c0a070427800700018153b07040180070002c0c0a0704274007000700c0a0284018217
  | 7, 2, 9 => 0x2c0c0218040180070002c0c0a0704019407000701611030281c3470002c0c0a9f84018007000a4140e08030013e7002a8380b030281c3470002c0c0a2e8306c00700018144f080304200700070160a07030681b70002c0c0a12820180070000c0c0a07040000770002c0c1702830680070000c0ca60503820007000701606080306c3270002c340a12840180070002c0c0a1d83068007
  | 7, 2, 10 => 0x2c0c0a18020180070002e860a0704018007000701606050382093700070161103038203270002c0cfe08030640070002c0c0a070423e0070002c0c0a0704019427000701606051d4200c7002a8380b03038203270002d200605014200070002c0c0e0e8306400700070160e08030641b700070160605024200c70002c0c0a07081000070002e820a07040180070002d44050803036007
  | 7, 2, 11 => 0x2c0c14080306c0070002c341907040180070002c154a08030360070002c220605038ba0070002c0c0a07040194970044c06060503820007000181c0c1a0c8420070002cbc0e080303600700018140e2b8304200700520164705038200c70002c0d4705038200070002c0c0a072ac194670002c0c0e080328a0070002c0c0a07510180070002d200605038100070002c140e2e83036007
  | 7, 2, 12 => 0x1fc520a080306c0070002c0c0a02890180070002c0c0a5a840180070002c340a07090180070002c0c190702018007000440c0a07080420070002c0d0308030640070002c0c1707010182770002e9a0207040180070002c22062f814200070002c0c3102820180070002c0c2a07040182770007016060503a980c70002c0d4b05038200070002c22062f038200070002c0c190284018007
  | 7, 2, 13 => 0x2c0c0e1183064007000181410498d84200700070163d05038200c70002c0c0aa8040180070002c0c0a070d000077030a4140508030001880002c060605014200070002c0c0a070329e0070002c280e08030360070002c140d070101800700019683107040180070002c0d4e0704018007002bc0c3107030680070002c0c6d070401827700070167801038200c7000a4140e0403042007
  | 7, 2, 14 => 0x7016060b814200c7000281c104986c420070002c140e08030a2007000701606050ec200c70002c340e0803064007001fc222905038200070002c8e0a048401846700000060605038400060002c1423060d8360070002c0c0e080c800077002a80c0a070404200700548520a07040180070002c060605038100070002c0c0a07042a20070002c22060a038200070002c340a0703068007
  | 7, 2, 15 => 0x2c220a0708c360070002c0c0a12890180070002c0c0a07032ae0070002c1408060d836007000000c160284018006001fc140e080326a0070002c0c0d02840180070002c0c1912840180070002c140e08032ac4670002c0c0a07042aa007000701606050383a0c700550060605038200070002c0c0a3a8101800700018620e08032a60070002c0c0202820180070002c22060519820007
  | 7, 3, 0 => 0x2c0d5c07040180070056c22060503820007005680c0e080324e0070002c0c0a1283068007000700c0e08030642170002c0c1407174180070002c220a02840360070002c2206340382000700018a40a04840180070002c0c0a060d0560070002c140e08032b20070002c0c0e08032b000700018a40a0704018007000181416080306c007000700c0a07030682170002c2206050206c007
  | 7, 3, 1 => 0x2c0c0a07588180070002c0d6107040180070002c0c0a07040013270002c0d6002840180070002c0c250803064007000181458070401800700018140e2e830420070002c0c2d08030640070002c0c0e08032be007000282c0e08030360070002dc206050382000700578060605038200070002c0c10060ac640070002c220a07020360070002c0c0a07040015d70002c0c0a082506c007
  | 7, 3, 2 => 0x2c0c2a02840180070002c220a358382000700070160605038200770002c0c1907090180070002d200605038680070002c0d6407040180070002c140e08250360070002c0c0a180306800700018140e08030b2007000715e0618838200c70002c0c9a050406c0070002c0d6307040180070002c0c0a070405800700070160605038460c700018bc0e0803042007000440c0a0b03820007
  | 7, 3, 3 => 0x440606050406c00700018280e08030420070002c0c6d02840180070002d340a07040360070002c0c3102830680070023c0c0a07170180070002c0c3b04030640070002c0c0a07042cc0070002d200607040640070002c0c3008030640070002c520a07074180070002c0c0a0718018007000194e0e08032ca00700070161a05038200c70002c0c1702810180070002c0c0a0704270007
  | 7, 3, 4 => 0x2c140e6c030360070002c140e08032db6c7002e4140e0403042007000701606055ac200c7005aad20605038200c7000a4140e08032d0007000a4140e04030001870002c0c1907030680070002c0c0a07042ce007002dc0c0a0704042007
  | 8, 0, 0 => 0x1611030281c20003800160a07040181b670020000b030281c10b803001000030281c10060c8420080002c0c0a028401800234000160605038200c938020000b030282c0e080300100005b980c0a0284018008000001606070306832003800000b030281c5706001c000b48018520a070400100057818140e08030420080002c0c0a07040196f00400016060b8281c08060020000b030281d6e080300100005818140e080324a008
  | 8, 0, 1 => 0x2c0c0a070401800bac000160605038200cba0020001c3e02c0c0a07040190003f818520a070401800800001540b030281c100038001606148281c0c1a0020000bb9818140e0803001000b902c0c0a0704018008002bc0c0a18838200c004000160605038200cab00200006530281c100608401000aa02c2206050382000800000162905038100c0038001606b88281c10060020000b238181409080300100005818140e0403000468
  | 8, 0, 2 => 0x2c0c0a0715c200c004000160605014200c0d8020000b030296c0e08030010007c02c0c0a07020180080002c0c1707040180013c000160605038200cbb802000000e02c0c0a0703068e0005818140e11830360080044c0c0a070401821004000160abb038200c0d8020000b0880c0c0a070400100005818143b07040180080002c0c0a07040196d0040011e0b03038200c190020000b030281c10060027d00005818520e0803064008
  | 8, 0, 3 => 0x2d440a07040181b00400016060b838200c190020000b030281d7a080300100005818146b0704018008000701769030281c10064000000b031781c1006001c000b0305c140e060d00100005818140e0403042008001fc16060504018360040001678030281c72060020000b030281c10064a80100005818140508030420080002c0c0a07020181b004002f20b030281c10060020017805818140e08030010000007016060704018327
  | 8, 0, 4 => 0x2c0c0a0c838200c004000007f148281c1006001c000b03028620508030010000e23c160605038200c80002c0c0a070306800234002d40b030281c10060020000005818280e0803000e003f82c22060503820008000701606148281c100640001606bf0281c10060020000b030281c1006002fb00081070160605038200c80002c0c0a07040197c004002a40b030281c10060020007f058281c100606c0100005dec0c0a0704018008
  | 8, 0, 5 => 0x2c0d8105038200c004000000b03028100c1b001c001c058181410060d8010000002c140e11830360070002c0c0a070401980004000160605038200cbf8020000b23818140e0403001000058440c0a46838200080002c8e0605014200c004000000605038209310801c000b052341c100606c010000e02c0d0105038200c80002c0c0e080306400234000161103028be0e080020000b03028620e040300100005b980c0e0803064008
  | 8, 0, 6 => 0x2a8380b030281c100040001606050081c08060020000b0342c140e08030010000002c2206050142000700000160a07020181b00380016068d0281c08060020001c058182e0a070401900005818140e080300129800070160a07040181b0040001606050080a100600200000058280a100606c00e0005818151907020180080002f060605038200c004000160605038200c0060a0000b488440c0a0704001000030281c100608594008
  | 8, 0, 7 => 0x2c0d8705038200c004001f00b03038200c190020000b0302b0c0e080300100005818140e060d0360080002c0c0a0284018000c400016064c8281c10060020018505818140e080300100000018141607040180070002c0c0a07438200c004001f00b030281c0c1a0020000b030281a0e08030010000002c220605038100070002c0c0a0704018ec004000380b08818140e080020018405818140e0803001000058440c0a0704100008
  | 8, 0, 8 => 0x624160605038200c004003100b030281c10060020000b0302ac00e080300100005818620e08030002780002c0ca6052341c0c004000000b03268140e08001c000b03038200c19084010003f818140e08030420080002c0c0e08030641b0040025c0b030281c10060020001c05818140e080308d00005818140e060d0420080002c0c0a070401968004000380b73018140e080320000005818140e0825000e0005818140e0403000188
  | 8, 0, 9 => 0x2cf00605038100c00400016061e8281c10060020000b030281c10060024700005818146d07040180080002cf00605014200c0040001606050c41c0c1a0020000b3c018040e08030010003e02c0c0a080306c0080002c0c0ec504018320040000c0a46838200c108020000b0305c140e020300100005818143b0803064008000002203030281c100038015e0b030c41c10060020000b0503846100606c0100005818142a0704018008
  | 8, 0, 10 => 0x2c0c0a07040198b004000160605038200c670020000b03038200c1949c010000581814050803000278000001606050306836003800000605014200c10801c001c7c02c0c0a07040190003e02c220605038200080002c520a0704018002340001606051001c10060020000b030081c10060004f0000002c0c1707040182770002c8e060503818340040001606050155610060020000b030c41c10060c8010003e02c140e0803036008
  | 8, 0, 11 => 0x2bc160605014200c004000380b030281c10060860018d05818140e08030010005002c0c0a0704018008000001606080306c320038001606410281c10060020000b030281c08060004f0000002c140d07040180070002c0c0a8c8381834004000380b030281c100606e0000b238181c10060c8010008302c0c0a07040180080002c0c0a07040198c004000000b030f01c1006001c0000030281c080608400e000e018140e0803042008
  | 8, 0, 12 => 0x1611030382032003800160605014200c190020000b030281c100649801000030281c1006084012480002c0c020704018320040001606050382088060020000005838200c1906c00e000581a340e08030640080002cfc0605038200c004000000b08818140e1a001c00af05818140e04030010000581a320e08030640080002c0c0a010381834004000000b0503818340d801c000b03468140e060d00100005818140ec704018008
  | 8, 0, 13 => 0x23c1606050401836004002680b030281c10060020000b0329814050803001000058181c10060c8001880002c0c3b070401832004000160605038200cc80020000b030281c100632801000059e00c0a18040180080002c0c0abb038200c004000160614828200c1b0020000bc7818140e080300100005818140e04030640080002c140e0803036e90040001606050381834000620000b030281c10061f4010000002c0c0a0704126007
  | 8, 0, 14 => 0x1f00c0a070401821004000160607040192a190020008f05818140e558300100005818140e08030013080023c1611030281c10004000001c058181410060d9c0000058f4140e0803000e0005b4022060503820008000701647030281c100640011e0b05038200c0d8020000b08818520a070400100005818340a07040180080002c520a07040181b004000000b3c0081c1006001c000b03644140e08030010000e02c0c0a18838200c8
  | 8, 0, 15 => 0x2c0c1705040183600400000aa0e02c0c0a07041c000b03298142d08030010000581b240a0704018008000701606050081c100640001606510281c1006002000000e02c140e0803036e000e02c0d1a05038200c8005c8380b030281c100640001713030281c08060020000b3c018140e060d0010000002c0c170284018007000001606050ec200c003800160605038205c060020000b030281c10064d4010000e02c0c0a8c838200c8
  | 8, 1, 0 => 0x2bc160605038183400400016e603028200c1b0020000b088182e0a0704001000058181c10060c800278000000c0e080306421003800161705038200c0d8020001c05818140e0803031000058181cab08030640080002c0c0a07030680013c000000605038183410801c000bca018140e0803001000058191a3c0704018008000194e0a07040182100400016060564c1c10060020000b3c0181c10060c801000000701611030281c107
  | 8, 1, 1 => 0x161a05038200c0038001606052381c10060020000005818140e080000ee0005818140e060d0640080002c140e0803036002340001797030281c10060020000b730281c100606c01000002bc0c3107040180070002c0d9605038200c0040015e0b03038200c190020000005818140e1183000e00bc070160605038200c8000701606052d81c1006400016060504018360011a0000b032d0140e080300100005e540c0a0704018008
  | 8, 1, 2 => 0x701606050395610064002d41c05818140e080320019905818140e0803001000058194c0e080306400800568160605038200c004000fe0b030281c1d060020001c059e00c0a070401900005818140ecc040180080023c0c0a0704018210040001606070401832004a60000ba6818140e080300100023818a40a07040180080002c0c0a0704019530040000c2905038200c108020000b08818140e080008d00005b9822060503820008
  | 8, 1, 3 => 0x2e26060704018320040001606050401836108020001c5782c0c0a07040190007c02c140e08030360080002c0c0a070401800cdc000f80b030281c10060620000b03028200c1b06c0100005c4c0c0a07030680080002c140e080303600b64000000b03028200c15801c001c05818140e080304f0000581814c4070401800800000380605038200c10b8001606cd0281c10060020000b030281c1006002490003e018140e0803000188
  | 8, 1, 4 => 0x2c0c0a070401800cf4000000b030c40a1006001c00cf058281c100606c010003f82c0c0a07020180080002c22060503820210040000c0ace838200c108020001c05818140e08030650003f82c0c0a02840180080002c140e0803036210040001611030281c100d8020000005a400c0a0704000e0005818140e11840180080002f380605038200c004000164705038200c0011a000f8058440c0a07040010000305c140e0803042008
  | 8, 1, 5 => 0x2f400605038200c004000164703028200c1b0020000b0329c140e0803001000030a4140e0803000188004b8380b030281c10064000000b01818140e08001c000b03148140e080300100005818159f07040180080002c0c0a188401836004000380b03298140e080320000b030281c10062e801000030281c1006084004680000016060c838200c0038001606051781c1006002000e6030281c10060840100005828040e0803000468
  | 8, 1, 6 => 0x2c2247030281c10004000160605008200c1b0020001c058181405080300100005818140ed10401800800000160a080306c1b003800167e03038200c190020000b238281c100606c0100005e840c0a070401800800000160601014200c003800380b89818140e080320000b08818143107040010005c818140e0803042008003e016062f038200c004000160a18838200c0d8020000b03028280e08030010000305c14160704018008
  | 8, 1, 7 => 0x18140e08030362100400016060503820940011a0000b050081c100606c0100005c68140e08030360080002c2206054641c100040001713031001c1006002000f8030281c1006084010000e02c0c0a07020180080002c0c0a0715c18000c4000160a8c838200c0d80200000058440c0a080d800e0005da40c0a07040180080002c0c0e08030647d004000160605038200c4d8020000b030281c10063a4010000002c0c0a0282018007
  | 8, 1, 8 => 0x2c8e0605038ba0c0040001611030281c10000620000b03404140e080300100005818140e0803001a580581814020704018000c4800160a07040181b000620000bd2018140e0803001000058281c10065b4360080068c160605038200c0040000c0a070401821b28020000b08818140207040010000002c220a07040360070002c22068d0281c100040001647030281c100611a0000b03028200c1b000310008102c0c0a0704018008
  | 8, 1, 9 => 0x2cf006050401836004002900b030281c100600200006050c41c1006084010005782c0c0a27840180080002c0c9f05038200c004000164c030281c10060020000b0b8281a0e08030010003f82c0c0e08030640080002e260605234200c0040000c0a075b8200c108020000b030281c1006374010004782c0c0a468381800800018140e080324a21004000000b030ec200c19001c007f05818140e060d0010000581b4c0a0704018008
  | 8, 1, 10 => 0x2c0c17051d4200c004000167805038200c0d8020000005818140e0820000e000581814ab080306c0080011c0c0a070401821004000f80b030281c0806002001a805818140e08030010000002c0c0a070308200700000f80605038200c0c38011e0b1e8281c10060020000b89818140e25830010003e02c0c0a0284018008001f0161a05038200c004000000b031001c1006001c000b030281c10060034f0000591c0c140704018008
  | 8, 1, 11 => 0x164705038200c2338000c0a01038200c10802000af058181410060d8010000581b520a070401800800000140e0803036210038000d1a05038200c1080200000058181405060d000e00058281cab08030360080002d1811030281c100040000c0a8c838200c108020000b8a0440c0a0704001000059e0220605038200080002c0c0ace838200c00400016060504018360009e0000b032341c10060c801000000181410060d842007
  | 8, 1, 12 => 0x70fe0b030281c10064000f80b030284a1006002000af058281c100606c010000002c0c0e04030640070002c0c0a070401800a34000380b03038200c190020000b03028780e0803001000058440c0a07040002780000016060284018320038001606054141c10060020000008818140e0808400e00058182e0a0704018278000701606050381834004000160a07040181b0009e0000b030281c100600355000058440c0a072ac20008
  | 8, 1, 13 => 0x2c0c0a070401800b640001611030281c10190020000b030a414050803001000058194c0a080306c0080002c140e08030641b004000000001818140e080018000003148140e0803000e0005818ac0a07040180080056816060704018320040001606056b41c1006002000af058440c0a070400100005ae40c0a070401800800018140e0803042000c400017ac030281c10060020000b03028200c1b0c80100005818140e0803001ab8
  | 8, 1, 14 => 0x1fc162905038200c004000001c05818140508031c0078030281c10060840100005818140e08032ca0080002cf00a01038200c00400017af030281c10060020000b08818140e080000f0003e02c0c0a07090180080001814310704018000c4000161103298140e08002001ae05818140e08030010003e02c0c1907040180080002d4c0a07040181b0040011e0b030280a10060020000b030a4140e04030010000e02c0c0a46838200c8
  | 8, 1, 15 => 0xb0305c1405080300100005818140ec50401800800018140e08030420013c000f80b03038200c190020000b898440c0a0704001000d802c0c0a07040180080002c0c0a0704126210040000c0a072ac200c108020000b898281c100606c010006782c0c0a07040180080002c0c9a050081c10004000f80b030281c0c1a002000000e02c0c0a0702018e0005818151e0704018008
  | 9, 0, 0 => 0x58194c0a070401800805818140e08030640085782c0c0a070401800805818140e080300027800018140e080304200705818140e5584018008059e00c0a070401800805818140e08030001880002c2206050382000705818140207040180080002c140e08030360070581a340a070401800805818151907040180080002c0c0a080306c0070591c0c0a07040180080581814310704018008
  | 9, 0, 1 => 0x7c02c0c0a070401800805818140e080300046805b980c0a0704018008058182e0a070401800800070160605038200c74782c0c0a070401800805818520a07040180080002c0c0e08030640070002c0c0a07030680073e02c0c0a07040180080002c0c0a07020180070e02c0c0a07040180080002c0c0a028401800705818148d07040180083f82c0c0a070401800805c4c0c0a0704018008
  | 9, 0, 2 => 0x5818140e080304200805818140e0803036008
  | 10, 0, 0 => 0x2c0c0a0704018007
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 40
  | 5 => 49
  | 6 => 58
  | 7 => 76
  | 8 => 85
  | 9 => 76
  | 10 => 67
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 128 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 9 0) :: stateWires n (ids >>> 9)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xffffe6e6d000000000000000000ffff00000fffff0000ffff0000000000000000000ff00ff00fe38c0000f8f8e00000f0e0f0f0c0000000000000fffffccdf000000000fc0000000fc0000000fff00000000000000003c3cff00ffffffffffffffffff00000000000000
  | 0, 1 => 0xfffff00000000003f003f000ff003fc0ff0cff0cf0000ffff00000fc0000000fff000000e38ce6e6de3332ccdfcccaaffff000000000fffffffff00000fc00fc00ff000fc000fff0fff0f03f003f000ff003fc00000ff0c0000000000000003c3c0000f0ff0
  | 0, 2 => 0xffffffffffffffc000fff0fff0fffff000000000fc000fff0000000000000000000ff332ccdf00000fc00fc00ff000fc0000000fff00000000000000000000ff00fff0f0000000000000fc000ccd0000000000ffffe6e6dfffffccdfffffae38c0000f8f8e03c3cf0eaf0ffc
  | 0, 3 => 0x3800000e0f8c03c3cf0caf0ffc0000e38ce6e6de3f3effdffffffe38c00000000003c3cf0eaf0ff00000000000000ffffffffffffffffff0000fffff00000ffff0000f0000ffff00000fffff000000000fc00fc00ff000fc000fff000000ffff00000000000000000000000
  | 0, 4 => 0xfc00fc00ff00000000000000000fc0003ff00ffffc000fff0000f003f003f000ff003fc0ff0c00000e38c0000f8f8e03c3cf0ea00000ffff0000fffff03c3cfffff0fffe0000000f8f8e00000f0e0f0ffc0000fffffffff000000000fffff00000000e0e0c03c3cc0caf0ff8
  | 0, 5 => 0xe0000000f8e0c03c3cf0eaf0ffc0000000000000fffffffff000000380000000f8003c00ff08ff0cffffffffffffff000003320ffffffc00fc00ff000fc00000f000f00ffffffffffffffc000fff0000000000000000000fffff0000000000000ffffe6e6dfc000ccd0fff0a
  | 0, 6 => 0x3ff03ff00ffffc000fff0fff0ffc0ffc0fff00ffc03f00f300f300000ffff0000000000ffff0000f1c73ffff07071fc3c30f150f003ffff0000f9f9e03c3cf3eaf0ffd03ff03ff00fff03fff000f000f0fc00000000000fc000fff000000000003f00000003fc0ff00ff0cf
  | 0, 7 => 0xffffffffffffffffff00000e0000000f800000000f0e0f0f0c0000000000000fffff0000f0ff0e0000000f800000000ffe0fff0f03ff03ff00fff03fffff0fff0ff03f003f000ff003fc0ff0cff0cfe38c0000f8f8e03c3cf0eaf0ffc0000000000000fc000ccd000000
  | 0, 8 => 0xffffffffffffffffff0000ffff00000ffff0000000000000000000fc00fc00ff000fc000fff0fff0f03f0ffffe6ffd00000000000000ffffffffffffffffffccdf000000000000000000000000000000000000ffff00000fc3c300000f0000000fc0000000fc000ff00fff0f
  | 0, 9 => 0x3f000000000003fc0ff0cff00f000000000000003ffc0000f0ff003f003f000ff003fc0cc0cff0caffffffff00000fffff0000ffff00380000000f8003c3cf008f0ffcffffffff0000000000ffffffff00000000000000000000000f0f0000000000e6e6d03c3cccdff0ffa
  | 0, 10 => 0xffff0000f8f8e03c3cf0eaf0ffc0000fc0000000ffc3c0000ffff000000000ffffffffff00000000ffc00ffffffe6d00000000000000e38c0000e0e0c03c3cf0eaf0ff8ffff000000000fffff000000000ffff0000fffff03fffffff000ff03f000000000003ffcff0cfffff
  | 0, 11 => 0xfc00e6000fc000ccd0fff0afc00000000000fc000fff0ff00fe38c0000f8f8e03c3c0000f0ff0ffff00000000003c3cf0ea00000e38c0000f8f8e03c3cc0ca00000e38c0000f8f8e03c3cc0caf0ff80000fffffffff03fff000ffffffffff000000000fc000000000000
  | 0, 12 => 0xffffe6e6dff332ccdffffaa000003f000e6003fc0ff0cff0cffc00fc00ff00003fff000f000f0fc00fc00ff000ffffffffffff0ffc00fc00ff000fc000ccd0000000000000000000fc000ffd0ff00fe38c0000f8f8e000000000f0f00ffff00000000003c3c0000f0ff0
  | 0, 13 => 0xe38c0000f8f8e00000f0e000000fc00fc00ff000fc000ccd0fff0affffffffffffffc0000000fff0000000000e0e0c03c3cc0caf0ff8000003f00000003ffc0000ffff00000ffff00000fc000000000000fc0003ffff00003ffffff0000ff0000fc00e6000fc000ffd0fff0f
  | 0, 14 => 0xffff0000ffffffffff0000ffff0000000000000003fc0ff0cff00f03f003f000ff000000ff00ff00f03fffc00ff00003fff000ffff0f03fffc0000ffffc000000ffff00e0000000f800003c3cf0e0f0ffcffff00001919203c3c3320f0ff5ffff000000000000000000fffff
  | 0, 15 => 0xffffffff00000fffffffffffff003ffffff00ffffffff000fffff0000003ff0000003fff0000000f0ffffffffffffffffffffff000000000ffff06061fc3c30c150f002ffffffffffffffc3c300ff0000003f003f000ff003fc0cc0c00000fc00ffffff000ffffffff0fffff
  | 1, 0 => 0xff8cffe6de3332ccdffffaf1c73ffff00000fc3c30f150f0000000ff8fffe6fe3332ccdfccfbaff8c0000fff8e03c3cfffaf0fffffff000000000fffffffff0000ffc00ffffff000fc000fff0fff0f00000000e0e0cfffffccdff0ff8ffff00001919200000332000005
  | 1, 1 => 0xffff0000f8f8effffffffff0ffce3fc00000000003ffcffee00000e3fc03f0f8ffe03ffcffeeffffffc00ffffffe6dffffffffffffffffff0000f8f8e00000ffff0000ce38c0000f8f8e03c3cf0eafffff0000000000000e3332ccdf00000fc00fc00ff00000000f0e0f0f0c
  | 1, 2 => 0xfc000fff0fff0f03ff03ff00fff03fffffff000fffc0ffc0fff00ffc03f00f3000000000ffffe6e6de3332ccdfcccaa0000fffffffffe3332ccdffffff000000000000003c3c0000f0ff003f0ffffe6ffdfffffffdffffff0000e38ce6e6dfffffccdfcccaa
  | 1, 3 => 0x3f000000fffff0000ff0c0ffff03fffffff03fff00ff000f0ffffffff00ff000000000000000038c000000f8e03c3c000af0ff0ffff03fffffff03fffffff000ff0000ff8ce6e6dff332ccdffffaaffffffffffffffffff000000000fc0ffc00ff00ffc000fff3fff0f
  | 1, 4 => 0xfc00ffffffffffc000fff0fffffff8cfc00fff8effc3cfffafffff0000e38ce6e6d000000000000000000ffffe6e6de3ff2ccdfffceafc00fc00ff000fc000f0e0fff0cfffffc00ffffffc000fffffff0fffff000000000ffffffff0000000000fffffffffffffffffffffff
  | 1, 5 => 0xfffffc00ff000ffffffffffff0f0000fffffffffffffffffffffffffff000000000fffffccdf000000000ff8ce6e6dfff3eccdfffffafffffffffffff03c3cf0eaf0ffc0000e38ce6e6dffffffffffffff0000e38ce6e6dfffffffffcccaaffff000019192fffffffff00005
  | 1, 6 => 0xffffffffffffffccdffffff0000000000000fc000fff0fff0f03ff03ff00fff03fc0ff0cff0cffffffc00ff000fc000fff0fff0f0000000000000fffffffff00000fc0ffc0fff00ffc03f000000f300000ffff00000fffc00000fffc00070ffff00070fc3c30f040f003
  | 1, 7 => 0xe38c0000f8f8e03c3cfffff0fff0000ff8ce6e6dff332ffdffffaf0000e3fce6e6de3ffeccdfffffa0000fffffffff00000fffffffff0000e3ffe6e6de3fffccdfcccfa000000000000003fff000f000f00000ffffffffffffff0000fffff0000fc00e6000fffffccdffff0a
  | 1, 8 => 0xffffe6e6dffffffffffffff03fffffffffff03fff000f00ff00000fffffffff000000000ffff0fc000000f8000fc000fff0f0f0c03f003f000ff0fffffffdfff0cf0000e38ce6e6dfffffccdffcffa03f003ff00ff003fff000c000f0ffff0000191921cccd332033355
  | 1, 9 => 0xffff0000ffffffffffffff0000fffff00000000000000ffff0000003f303ff00ff103fc3ff0dff0cfff8f0000fff8f03c3cf0fbf0ffc000000000000000000ff00000000000ffff00000000000000ffff00000e38ce6e6de3fffccdfcccfaff8c0000f8f8e03c3cf0eaf0ffc
  | 1, 10 => 0xffff00731919200ccd3320000550000ffff00000fffff0000ff0c0e38c000000000ffffffcff00000fc00fc0000000fc000fff0fff0fffff0000fffff03c3cf0eaf0ffc0000e38ce6e6dff332fffffffaf0000ffff0000003ffc0000ffff0e38cfffffefefffffffcffffffe
  | 1, 11 => 0xffff00000fffff0000f0ff0e3ff0000f8f8e03ffff0eff0ffc03fffffffffff03fff000ffffff1c00ffff07000fc3c30f100f00303fc03f000ffe03ffc000e000f0fc000000f8000fc000fff0fff0f0000000000000fc000ff00ff00fffff0000f8f8e03c3cfffff0ffc
  | 1, 12 => 0xff000e38cfffff8f8effffff0eaffffcffff000000000ffc3cfffa00000000003f000ff000000ff00ff0cf000003f000e60fffffccdfff0ca0000ffffe6e6de3f3eccdffcffa0000e38ce6e6dfffffccdfffffa0000ffffe7e7de3332ccdfcfcab
  | 1, 13 => 0xe38ce6e6de3332ffffcccafe3ff0000f8fff03c3cf0eff0ffc03f003f000ff003fc0ff0cff0cf0000000000000000000000fffff0000ffff00000fffff0000fff00e38c0000f8f8e03ffff0eff0ffcfc000000ff00000000fff00000f00000000f8f8e03c3c0000f0ffc
  | 1, 14 => 0x1c73ffff07071fc3c300000f00003ff03ff00fff03fff000fffffffc00000000000fffffffff00000000000000000003c3c000000000fffffffffffff00000ffff0f00ffc00fc0fff000fc03f00f000f30fc0ffc0fff00ffc00000f000f00ffff0000fffff00000fff00000f
  | 1, 15 => 0xffff000019192ffffffffffffff03ff03f000ff003fffff0fff0cf0000ffffe6e6dfffffccdfcccaa0000ffff07071fffff0000ffff31c73ffff07071fc0000f100f003fc00fc00ff00000000ffe0fff0f03f003ff00fff03fc0ff0cff0ffffff03f000ff0fffffffffff0cf
  | 2, 0 => 0x3ff03f000fff03fc0ff0fff0cf03ff03ff00ffffffffffffffffffc00fc0000000fc000fff0fff00fc00fc00ff000fc00000000000003f003ff00ff003fffff0cff0ff0000ffff00000ffffffffffffff0000000000000fffff0000ffff00000e3fce6e6dfffffccdfffcea
  | 2, 1 => 0xffffe6e6d000000000ffffa0000ffff0000003fc00000ff0c00000fffce6e6dffff2ccdffffeaffff0000f8f8e03ffcffeef0ffc0000fc0000000fffff0000fff000000ffff00000fffff000fffff003f003f000ff003fffff0fff0ff0000ff8ce6e6de3332ccdfcccaa
  | 2, 2 => 0xffff00000fffff0000fffffffff00001919200000000000000000003f000000fffff0000ffff0ffffffffffffffffffccdfffffa03f0ffff00ff0fffffff0cfffff0000ffffe6e6dff3f3ccdfcfcaae000fc00f8000fc000ffe0fff0ffc0ffc00ff000fc03f00f300f00
  | 2, 3 => 0xffffe6e6de3332ccdfffffae000fc00f8000fc000f0e0fff0cfc00fc00ff000fc000fff0f0f0cfc0cfc00ff00efc03c00f200f300000fffffffff000000000fff0ffff0fff0ffff0fffc0fffcfffcffffffffffffff03fc0ff0cff0cfffff0000fffff00000fffffffff
  | 2, 4 => 0x3ff00000000003fff000f0000003ff000000fff00000000f00000fffffffffffff000000000fffff0000fffffffff00000000000000fffffc00ff000000000000000000000ff8ce6e6dfffffccdffffaaffff000000000fffffff0c0000003ff03f000ff003fff000f000c0
  | 2, 5 => 0xffff000000000ffffff0ea00000fc00fc00ff000fffffffffffffffc00fc00ff000fc000fffffff0fffff000000000fffffffff000f0fc00fc00ff000fc000ff00fff0ffffffffffffff03fff000f000f003ff03ff00fff000000000000000000ffffe6e6dfffffccdf00000
  | 2, 6 => 0xffffe6e6d03c3cc0caf0ff80000e38ce6e6dff3f3cfdfcfcabfffffffffffff00000ffffffffffffffc00ff000fffffffff00000fc00fc00ff000fc000fff0fffff0000fffffffff000000000000000000ffffe6e6d03fc0cc0cff0cafc00ffffff00000000000000000
  | 2, 7 => 0x3f003f000ff003fc0ff0cfffffffffffff0000000000000000000ffff000000000fffc0fffc000000000e38cfffffe3332ccdfcccafffff00000000003ffcffee000000000e38ce6e6de3332ccdfcccaaffff1c7319192000003320333550000fffffffffe3332ccdfcccaa
  | 2, 8 => 0xe38ce6e6dff332ccdfcccaaffff0000f8f8e0000000000000003ff03ff00fff03fff0000000f0e38c0000fffff03c3cf0eaf0fff0000fc0000000fffff0000ffff0ffff03f0f8ffe000000000000000000ffff00000ffc3c0000ffff0fffffc00fff8e00000000000000
  | 2, 9 => 0x1c73ffff07071fc3c30f1500000fc00fc00ff000fc000fff0fff00fc00ffffff000fffff0000ffff0000000000000003c3cf0eaf0ffc0000000000000ff332ccdf0000003f0000000ff000000ff0cff00fffffffffff00000000000000000ffff0000fffffffffffffffffff
  | 2, 10 => 0xffff07071fc3c30f150f003000000000000000000ffff0000f0000e38ce6e6dff33fccffccfbaffffffffe6e6dfffffffffffffa000003ff00fff000000000000f0ffffffff00000fffffffff000000000e38ce6e6de3332ccdffffff03f003f000ff003fc0ffffff0cf
  | 2, 11 => 0x1fffffff07ffffffff001f000f0e38c0000f8f8effffffcfff0ffc0000ff8ce6e6d00000000000000fc00fc00ff000fc000fff0ff00f03f0000000000fffffffdf00000ffff03ff00ffffffffffff000f0ffff0000fffff00000ffff0000003ff03ff00fff03fff000f00000
  | 2, 12 => 0xffff000000000000003320000000000e3ffe6fffe3332ccdfcccfa0000fc00ff000000000000fff0ffc00fc0fff00ffc000fff0fff3ffc03fc0fff001fc003fff1fff0fe38c0000f8f8e03c3cf0eaf0ffcfc00fc00ff000fc000fff0fff0f0000000000000fc000000000000
  | 2, 13 => 0x1c73000007071000000f1500003e38cfffffffff03c3cf0eaffffffffffffffffff00000ffff0000fffff0000fffff00000000000000000000000000003fc0ff0cff0cfffff000000000ffffffffffffff0000000000000fffffffff0000000000000fffff0000000000000f
  | 2, 14 => 0xf000f0000f0003f000300030ffff03f0fffff03fc0ffffff0cfff8cfc00fff8e000000000000000000fc0fff00f00000000000f30ff8cfffffff8effffffffafffffe38c0000f8f8efffffffffffffffffcfff0ffffeffffcfffefffff0000ffff0000003c3c0000f0ff0
  | 2, 15 => 0xfc03f00f300f30e38cfc00f8f8effc3cf0eaffffc0000fc0000000000000000000000000ffff070710000000000f003e38c0000f8f8effffff0eaf0ffce38cfffff8f8e03c3cf0eaf0ffcfffffc0000000ffffffffffff0003f003f000ff0ffffffffffffff
  | 3, 0 => 0x3f0fff000ff0fffc0ff0cfffcfffff03f000ff003fc0ff0cff0cffffffc00fff8efffffffffffffffffffff0ffff0ffffffffffffcffc00ffff00000ffffffff0ffff0e38cfffff8f8e00000000000000fff003f000ff0fffc0fffcff0cffc0f0000ff00f0000000f300000
  | 3, 1 => 0xe3fcfffff8ffefffffffeefffffffff00000000003fc0ff0c00000fffffffff8f8efffffffffffffc1c03fc0f07001fc0030011000000000000000000fc3c30f150f003e3ff03fff8fff03ffff0eff0ffcffffffffffffffffffffffff0cffffffffffffffffffffffffff0f
  | 3, 2 => 0x3f0000000000fffffff0c000000000fff000000fffc00000fffc0fffffffffffffffffff0eaffffce38c000000000ffffff0ea00000fffffffffffff03ffcffeefffffff8c000000000ffc3cfffa00000fff0000000000fffc0fffc00000007303ff00071003c3000500000
  | 3, 3 => 0xfff0fff0ffff003fc0ff0cff0cf00000000000000000000000000003f0fffffffff03fc0ff0cffffffff0ffffffff0ffffffffcffffffff0fff0ffff000000000000000fffffffffffffffc3cfffafffffffffffffff000ffffffffffffffff8cfc00fff8e03c3cf0eaf0ffc
  | 3, 4 => 0xe3fc03f0f8ffe00000000000000ffffffffffffffffc0fffcfffcfffff03f000ff000000000000000fc00000000000ffffffff000000ffffffffffffffffffffffffff0fc00fc00ff00000000ff00ff00fffffffffffffffffffff0cffffffc00fc00ff000ffffffff0fff0f
  | 3, 5 => 0xfffffffffffffffffffff0fffffffffffff00ff0ffffffffffffff03f0ffff00ff003fc0ff0cff0cf03f003f000ff0fffffff0cff0cf03f0ffff00ff000000000000000fc0000000000000000000000000ff8c0000f8f8effc3cfffaf0ffcffff03f0f8ffeffffffffffffff
  | 3, 6 => 0xfffffffffffffffffffffff0ffc
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xb6dffffff6f6f92aab889faaafa924affff50506fffff5560ffff0492049202b2b049540ff00ff00fe38c2495f8f8e27c3cf0eaf0ffcb6df924a84849fffffddff555009000fd2050000fd5545560fff00cb286db57b7b66fd7cff60ffffffffffffffffff92aabaa9faaaff
  | 0, 1 => 0xb6df924a84849fffffddff555004bf04bf02bff04bfc0ff0cff0cf924affff50506fffff5560ffff02495e38ce6e6de3332ccdfcccaaffff924a84849fffffffff55500fd20fd20ff2b0fd554fff0fff0f4bf04bf02bff04bfc0ff0cff0cf820824955050627c3c5060f0ff0
  | 0, 2 => 0xfffffffffffffffffffffffffffffff924a84849fffffffff55500b6df924a84849fffffddff55500fd20fd20ff2b0fd554fff0fff0fcb286db57b7b66fd7cff60fffffb6df924a84849fffffddff55500b6dffffff6f6ffffffddffffffae38c2495f8f8e27c3cf0eaf0ffc
  | 0, 3 => 0xe38c2495f8f8e27c3cf0eaf0ffcefbdefbdfffffeff7efffffffffe38c2495d0d0e27c3cf0eaf0ff000000000000006d5545560555006db50000afaf900000aa9f0000f924affff50506fffff5560ffff0fd20fd20ff2b0fd554fff0fff0fffff924a8484992aabaa9f00000
  | 0, 4 => 0xfd20fd20ff2b090000aa90aaa0ffd20909584506fd554fff0555f04bf04bf02bff04bfc0ff0cff0cfe38c2495f8f8e27c3cf0eaf0ffcefbd2495fffff27c3cfafff0fffe1002495f878625414f0e0f0ffc00006db57b7b6000000000aaaffa28c2495f0f0e27c3cd0eaf0ff8
  | 0, 5 => 0xe38c2495f8f8e27c3cf0eaf0ffcb6df924a84849fffffddff555004ba049b02bfb04bd40ff08ff0cf49206db57b7b6000002200aaaffb400b400d4000b401400f000f00fffffffffffffffffffffffffff924a924a00000fffff556055500b6dffffff6f6ffffffddffffffa
  | 0, 6 => 0x2df02df00d4f6ffff556f555f0b40fb40fd400fb403f00f300f30924affff5050692aab0000aaaf01c73db6a07071d83c30f150f003ebac2495f9f9e27c3cf2eaf0ffd02df02df00d4f02aab000f000f0fd20900084000fd554fff0555004b604bf02b7b04bfc0ff00ff0cf
  | 0, 7 => 0x6db57b7b66d5545560fffffe3082495f878627c3cf0e0f0ffc924ab6df50506fffff5560f5ff0e9206d20fb2b06d554ffe0fff0f4bff4bff2bfff4bfebff0fff0ffffffdbfaafff9dbfebff9fff0cff7dfb6dffcfcfb7ebff8fff0ffcb400900084000fd554ddf055500
  | 0, 8 => 0xfffffffffffffffffffffffffff924affff5050692aab0000aaaf0ffffff6affaf9ffffffffffff0ffffffffffffff92aabaa9faaafffffffffffffffffffffffffffffb6df924a8484992aab889f000001042db6a00000d83c305000f000d920fd207b2b0fd554ff60fff0f
  | 0, 9 => 0x4bf04b602baf04bfc0ff0cff00f924ab6df50506fffff5560f5ff04bf04bf02bff04bfc0ff0cff0cfffffffffd4d4ffffffffffffff0c388249578f8627c3cf068f0ffc6db56db5d4d4f00000aa9faaaf0820824955050627c3c5060f0ff0a69d2495f6f6f27c3cd8fff0ffa
  | 0, 10 => 0xffffb6dffcfcfb7ebffafff0ffc9208fdb550506ffd7c5560ffff0924a924a2b2b0fffff55605550ffffffffffffff92aabaa9faaaffe38c2495f0f0e27c3cf0eaf0ff8ffff924a84849fffffffff555006db50000afaf900000aa9f0000fcbf86ff57bff66fffcff6cfffff
  | 0, 11 => 0xb400fd20f6220fd554ddf0fff0afd20d920af2b0fd554fff0ff50fe38c2495f8f8e27c3cf0eaf0ffcffff924a84849b7ebffaff50500e38c2495f8f8e27c3cf0eaf0ffce38c2495f8f8e27c3cf0eaf0ffc00006db57b7b6000000000aaaffffff924a84849fffffffff55500
  | 0, 12 => 0xb6dffffff6f6ffffffddffffffa4bf04bf02bff04bfc0ff0cff0cffd20fd20ff2b090000aa90aaa0fffffff6affaf9ffffffffffff0ffd20fd20ff2b0fd554fff0fff0ffd20d920af2b0fd554fff0ff50fe38c2495f8f8e27c3cf0eaf0ffcffffb6dfd4d4fb7ebffafff0ff0
  | 0, 13 => 0xe38c2495f8f8e27c3cf0eaf0ffcfd20fd20ff2b0fd554fff0fff0ffffffffffffffffffffffffffffb6dfb6dff4f4fb7ebfd8fff0ff882486ff5505066fffc5560ffff0924affff50506fffff5560ffff06f6a02dfaf7b602aabaa90000fffd20fd20ff2b0fd554fff0fff0f
  | 0, 14 => 0x6db50000afaf96d554ffff5550f4bf04b602baf04bfc0ff0cff00f4bf04bf02bff04bfc0ff0cff0cf02df6f6a7baf902aab000faaa0f9095fd2050849fd554556ffff00e3082495f878627c3cf0e0f0ffccb2824955959627c3c7260f0ff5ffff924a8484992aabaa9f00000
  | 0, 15 => 0xffffffffd4d4ffffffffffffff092dfffff50d4ffffff556fffff0024a02df0050602aab0000000f0fffffffffffffffffffffffffff1453db6a06061d83c30d150f00234d7924a8484990283009f000004bf04bf02bff04bfc0ff0cff0cfff6affffff7b6ffffffff0fffff
  | 1, 0 => 0x2495efacffefde3332ccdfeeeaf1c73db6a04041d83c30f150f0002495e78df6e6fe3332ccdfccebaefac2495fffbe27c3cfafaf0fffffff924a84849fffffffff55500ff6affffff7b6ffffffff0fffffb6dfb6dff4f4ffffffddfff5ff8492000000909000000220000005
  | 1, 1 => 0xffffb6dffcfcfffffffffff5ffcebfc0240808486fffcffee55500ebfc6ff5fbffe6fffcffeeffffffffffffffffffffffffffffffff6db50000acac900000aa9f0000ce38c2495f8f8e27c3cf0eaf0ffcb6df924a84849f3bbbccdf44400fd20fd20ff2b0b5414faf0faf0f
  | 1, 2 => 0x492049202b2b06d554ff60ff50f02df02df00d4f02aab000f000f0b40fb40fd400fb403f00f300f30b6dffffff6f6ff3bbbccdfeeefa2495efbdfffffe3332ccdfeeeff924ab6df50506b7ebf5060f0ff0fffffffffffffffffffffffffffb6dff3cee6e6dfffffddffdddaa
  | 1, 3 => 0x924adbfa00500fffff5560ff5c026df02df84d4f02aab009f000f0fffffffffffff92aabaa9faaaff828c249550d0e27c3c506af0ff06fff02dfaffff02aabaa9f000ffb495ffacf6e6dff776ddfffffaaffffffffffffffffffffffffffffd25fd20ff2b9fd554fff3fff0f
  | 1, 4 => 0xfd20fdb5ff7b6fd554fff0fffffffacfdb5fffbeffd7cfffafffffb6dff3cee6e6d92aab889f888aab6dffffff6f6ffbffbdddfffefafd20fd20ff2b0fd554fff0fff0ffdb5fd20ffaf9fd554fffffff0fffff924a84849fffffffff5550000006db57b7b66d5545560fffff
  | 1, 5 => 0xffffff6affaf9ffffffffffff0f2495efbdfffffef776ddfffffffffff924a84849fffffffff55500b69dffbdf6f6ffff7eddffffffafffffffffffffb7ebffafffafff2495e38ce6e6def776ddffdddaa2495e38ce6e6def776ddffdddaaffff924a8d8d9fffffffff55505
  | 1, 6 => 0xb6dfffffffffffffffddfffffff00000000000006d5545560555004bff4bff2bfff4bfebff0fff0ffffffff6affaf9ffffffffffff0f2495820884849ef776ddff55500b40fb40fd400fb403f00f300f30924affff50506fffff5560ffff01872db6a03070d83c30f040f003
  | 1, 7 => 0xe38c2495f8f8e27c3cf0eaf0ffcfdb5ffacffefdff776fffffffafa6ddeffdf6f6fefffeddffffffa00006db57b7b6000000000aaaff26dfe3dfe6f6fe3bbbccdfcccfa000000000000000000000000000924affff7b7b6fffff5560fffffb6dfff6af6a69fffffddfffff0a
  | 1, 8 => 0xb6dffffff6f6ffffffddffffffa02df26df50d4f02aab000f00af000006db57b7b6000000000aaafffd20b400fc280fd554fff0f5f0cffffdbfaafff9fffffffffff5cfb6dff7dff6f6ffffffddfffdffa02da02df00d4602aab000c000f049200000090900c444332011105
  | 1, 9 => 0xffff924aafaf9fffffffff5550f6db500008484900000aa9f000004bf34bfa2bff14bfc3ff0dff0cfe78d2495fcf8f27c3cf0fbf0ffc492049202b2b049540ff00ff00f00006db550506000000000aaaf02495e38ce6e6de3332ccdfcccaaffacb495fcf8eb7c3cfafaf0ffc
  | 1, 10 => 0x4b6a00530919200889220000055924affff50506fffff5560ffff0f7df924a84849ffffffdff55500fd20fd20ff2b0fd554fff0fff0fefbd2495fffff27c3cfafff0fff2495e38ce6e6def776ddffdddaa924affff50506fffff5560ffff0f7dffffffefefffffffdffffffe
  | 1, 11 => 0x924affff50506fffff5560ffff0e3df26dff8fcf27ebff0eff0ffc02df6fff7bfff02aab000faaaff1c62db6a07030d83c30f100f00302dc02d500d4e02aa8000e000f0fd20fd20ff2b0fd554fff0fff0fd920d9202b2b0fd554ff60ff50fefbd2495fcfcf27c3cfafff0ffc
  | 1, 12 => 0x492049202b2b049540ff00ff00ff3cefffff8f8effffff5eaffffcffff924a84849fffffffff55500492049b02b7b049540ff00ff0cfb6dfdbfaa6f69fffffddffff5cab6dffffff6f6ff7fbfdcfffeffa2495e38ce6e6def776ddffdddaa2495ebace7e7de3332ccdfcecab
  | 1, 13 => 0x2495e38ce6e6de3332ccdfcccaae39d2495f8fcf27c3cf0eff0ffcdbfadbfa2bff0dbfebff0cff0cf000000000000000000000000000924affff50506fffff5560ffff0e38c2495f8f8e27c3cf0eaf0ffc6d200000af2b000000aa900000f820824957878627c3c5060f0ffc
  | 1, 14 => 0x1c73db6a07071d83c30f150f00302df02df00d4f02aab000f000f0ffff924a84849fffffffff55500820824955050627c3c5060f0ff06db54920afaf900000aa9f0a00fb40ab40fd4006b403f00f000f30b40fb40fd400fb403f00f300f306db50000afaf900000aa9f0000f
  | 1, 15 => 0x49200000090906d5547760555054bff4bfa2bff94bfebff0fff0cfb6dffffff6f6ffffffddffffffa924affff53536fffff5560ffff31c73db6a07071d83c30f150f003fd20fd20ff2b0fd554fff0fff0f4bf04bf52bff64bfc0ff0cff0ffffffdbfaafff9fffffffffff5cf
  | 2, 0 => 0x4bf54bf02bff94bfc0ff0fff0cf02df02df00d4f6ffff556f555f0fd20fd20d4000fd554fff0fff00fd20fd20ff2b0fd554fff0fff0f4bfa4bff2bff64bfebff0cff0ff924affff50506fffff5560ffff000000000000006d554556055500b6dffbfee6f6dfffffddffffdea
  | 2, 1 => 0x6db572726000000000aaafa924affff50506dbfeb5500ffaf0b6d5fffcf6f6dffff6ddfffffeaffffb6dffcfcfffffffffff5ffc924aff6a50000fffff5560fff00924affff50506fffff5560ffff04bf04bf02bff04bfc0ff0cff0cfb495ffacf6e6df3332ccdfeeeaa
  | 2, 2 => 0x924affff50506fffff5560ffff0492000000909000000220000005924affff50506fffff5560ffff0fffffffffffffffffffffffffffdbfaffff7bff6fffffff6cfffff34d7fbeee6e6dfb3f3cddfcfcaaf920fd20fb2b0fd554ffe0fff0fb40fb40ad4009b403f00f300f00
  | 2, 3 => 0x2495efbdf6f6fe3332ccdfeeefaf100fd20f8280fd554f5e0fff0cfd20fd20ff2b0fd554fff0fff0fb40cb405d400eb403c00f200f3000006db57b7b6000000000aaafffff0fff0ffff0fffd4fffcfffcffffffffffffffdbfebff9fffaff6db50000afaf900000aa9f0000f
  | 2, 4 => 0x2df024a0084902aab000f00000009500000084900000000f00000fffffffffffff92aabaa9faaaff00006db57b7b6000000000aaaffffffff6affaf992aabaa9faaa0fb6dfffeef6e6dfffffddfffffaaffff924a84849fffffffff5550002df02da00d4902aab000f000c0
  | 2, 5 => 0xffff924a84849fffffffff55500fd20fd20ff2b0fd554fff0fff0ffd20fd20ff2b0fd554fff0fff0fffff924a84849fffffffff55500fd20fd20ff2b0fd554fff0fff0ffffffffffffff92aabaa9faaaff02df02df00d4f02aab000f000f0b6dffffff6f6ffffffddffffffa
  | 2, 6 => 0xb6dffffff6f6fb7ebfd8fffaffa2495e38ce6e6deb372cddfcdcaa6db56db5fffff00000aa9faaaffffffff6affaf9ffffffffffff0ffd20fd20ff2b0fd554fff0fff0f2495efbdfffff82222889faaaffb6dffffff6f6fdbfebdd9fffafaff6affffff7b692aabaa90aaaff
  | 2, 7 => 0x4bf04bf02bff04bfc0ff0cff0cfffffffffd4d4f92aabaa9faaaf0ffff924a84849fffffffff555002495e38cefefde3332ccdfcccafffff924a84849fffffffff55500b6dff3cee6e6df3bbbccdfcccaa49200c3119192000002200222552495efbdfffffe3332ccdfeeeff
  | 2, 8 => 0xb495f38ce6e6dff776ddffdddaaffffb6dffcfcf92aabaa9fa0afc02df02df00d4f02aab000f000f0e38c2495fbfbe27c3cf0eaf0fff924affff50506fffff5560ffff0fffffffffffff92aabaa9faaaff924affff50506fffff5560ffff0fffffffffffff92aabaa9faaaff
  | 2, 9 => 0x1c73db6a07071d83c30f150f003fd20fd20ff2b0fd554fff0fff0fff6affffff7b6ffffffff0fffff820824955050627c3c5060f0ff0b495920884849ff776ddff5550049b049202baf049540ff0cff00ffffffffffffff92aabaa9faaaff6db50000afaf96d554ffff5550f
  | 2, 10 => 0x4920030304814005000f0030000000000000000000000000002495e38ce6e6de7336ccffccdaafffffffff6f6ffffffffffffffa0000009500506000000000000f0ffffffffd4d4ffffffffffffff02495e38ce6e6de3332ccdfcccaa4bf04bf02bff04bfc0ff0cff0cf
  | 2, 11 => 0x16df92df04d4f92aab001f000f0f7dfb6dffcfcfffffffdfff5ffcb495ffacf6e6d92222889faaaaafd20fd20ff2b0fd554fff0fff0fffff924a84849fffffffff55500ffff92df84d4ffffffffff555f06db50000afaf900000aa9f0000f02df02df00d4f02aab000f000f0
  | 2, 12 => 0x4920000000000000002200000002495e39de6f6fe3332ccdfcccfa00006d207b2b0000000000aaa0ffd20fd25ff2b6fd554fff0fff3ffd23fd2aff2b1fd557fff1fff0ff3ceb6dff8f8eb7ebff0eaf0ffcff6aff6aff2b0ffffffff0fff0f9000900000000fd554556055500
  | 2, 13 => 0xc31000007071000000a1500003e38c6db5fbfbe27c3cf0eafaffffffffffffffff92aabaa9faaaff6db50000afaf900000aa9f0000f492049202b2b049540ff00ff00fffff924a84849fffffffff5550000000000000006d554556055500000000002b2b00000000000000f
  | 2, 14 => 0xf000f0000f0002b0003000306ff54bf0afff94bfc0ff9fff0cfffacfdb5fffbe92828aa9aaaaff000024055000600000000000a30ffeefffffffbeffffffffafffffe38c2495f8f8e6fd7cf5eaf5ffcfffcfff5ffffeffffcfffefffff924affff50506b7ebf5060faff0
  | 2, 15 => 0x24014006000500f38cfdb5f8f8effd7cf5eaffffc9000fd2050000900000000aaa0000004920030300000000000a003f3ceb6dff8f8effffff5eaf5ffcf3cefffff8f8eb7ebff0eafaffcffffff6ad4849ffffffffffff004bf04bf02bff06ffd4ff6cff5cf
  | 3, 0 => 0xdbf0fff07bff0fffd4ff6cfffcfffffdbfaafff9dbfebff9fff0cfffffffffffffffffffffffffffffffffffaffff9ffffffffffffcfff6affffd4506ffffffff0ffff0f3cefffff8f8e92aaba08aaaafcfff0dbf0afff0fffd4fffcff5cf240500008400900000009300000
  | 3, 1 => 0xfbfefffffbffefffffffeefffffffff924a84849dbfebff9f55000fffffffffcfcffffffffffffffc1403900a0400190003001100000000000000000048140050005000e3df26dff8fcf27ebff0eff0ffcffffffffffffffffffffffffffffffffffffffffffffffffffffff
  | 3, 2 => 0xdbfa924a00840fffffff6c555009240fff050500fffd45560fffc0ffffffffffffffffffffffffffff3ce924a80808ffffff5ea55500fffffffffffffffffffffffffffffac900084808ffd7cfffa55500fff0924084840fffd4fffc555000053024a0004100283000500000
  | 3, 3 => 0xfff0fff0ffff0dbfc0ff9cffacf924a924a0000092aab0000000004bf06ff57bff64bfc0ff0cffafffffaffffffff6ffffffffcffffffff0fff0ffff092a80aa9caaacfffffffffffffffffffffffffffffffffffffffffffffffffffffffffacfdb5fffbeb7c3cfafafafff
  | 3, 4 => 0xebfc6ff5fbffe02aa8aa8eaaafffffffffffffffffffffffffffffffffdbfaafff992aabaa9faa0cfff6a924a84000ffffffff055500ffffffffffffffffffffffffffffd20fd20ff2b0d9540ff90ffa0ffffffffffffffffffffffffffffff6aff6aff2b0ffffffff0fff0f
  | 3, 5 => 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffdbfaffff7bff6dbfebff0cffaffdbfadbfa2bff0fffffff6cff5cfdbfaffff7bff692aabaa0caaafffd2090008400090000aa9000000ffacb495fcf8effd7cfffaf5ffcfffffffffffffffffffffffffff
  | 3, 6 => 0xfffffffffffffffffffffffffff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 108 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 108 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 433 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 433 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 433 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 433 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 11 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 5 => 2
  | 6 => 82
  | 7 => 653
  | 8 => 527
  | 9 => 28
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xe1653589b8dd0a34
  | 6, 0 => 0xd0a1fc00cfae7c1ecf9f976fc3112df3bbdb2620bab405a2b8775904b46417d7ae585587aa092a69a9ce6c48a200fffda19f41589baba4e298ae475193830d9892f900a592f328fc91a07a388fcd45a18d6b5f038b3372418956d8cc875a721685e076a282dc5e997e198f637bedb83178e49ae4732f7a3b729b12f56a1f98226398d2395fa40da95f20eae75b82496858b4b5ae53de97fc4e8343f54900267246fb06d3451be6f144dfdc1d40709ca13e18fce23d59a9933a39cd8137ccc2892f56e34b2ca9bbbb2c14dabd23d2d13b1f606eab1f586a021f5256e11f1dea851748e7af1511e1070fa9a8ee0f6eb2f50ae0a36a04b9e0c403cb790a02c2a345
  | 6, 1 => 0xffb3482efb78fe11faec67d9facd380ef9a917dbf3c7877bf30435faf185ecf7efd09638eaac4334ea8212b6e81c155ee7feb0aee639638be0a34372dedb32abdcafa99fdbcbd794
  | 7, 0 => 0x18780cfb1874ded017a400b5175808f0166030cc165ad6cc160187df15f5d88b152e337514c0bcb214a27132149189b6146ac20b1467593814550642141e639313db80c41399e5af137d159a13525e1412e3be4f12373fbc12344f221217d218120d0f3e1198a3781090d493107118590fba4e5f0d3d499b0c51f0e90be626c50ac65b250a91bd830a61ec200a614bb00a5779500a54bc5a09d4292b0975d7d2091a900408ff05a5076ca8b5072b8fbc06a0261f0693111506702c4b064302cb05f4b6be05a2884c051aee4604c274a204bc783904b784ae04999e05039d8bc802af43b602a5da070285c8da0217769f00e3454100ddacaa00d8554d002483ea
  | 7, 1 => 0x30166e862fab20bf2fa1bc442f45eb3b2eecde952e8bd2fe2e51cea52e44bd4a2e2d98992d3c4e342cfc5ec32c5170532bbb73a52b03cfe62ada22932931c02928a985ec28727a44283e1289278b7ca526cf67d32699e792265d765725d0e70c25c8bcd825b8ea7e24d1ae5b2490f636238c1e28234eb8fc231151c222ee67972277646121ade74921aab8b821811b9d216f5119212098c820e5525020dc0ae7208cfc252014f6c61fdc4e6f1fa1abf61f384a711e502afe1df2033f1d5ce7251ce97c7c1cbc460c1caf01861cadccc41c1b4f211bf5e1041bbca6341b906ad61b591b101ad7126d1abab8251a7d1fc81a7a907b198d37cb1931313f190d62d6
  | 7, 2 => 0x4cdeec904cafc42b4b0b215c4ab3b23d4a128cd6499967a8493db084490f5ab548e36a4a471f10cd45d30e8d452fd3f8449786b1446036eb4434ab2043d8741d43c02be142608009425f5adc4246cc514238d4a8412e2e314128b8583fd7371e3f61959f3f4384b93ed3e4373e9914483e8150a83e16d9033d7fd1de3c1464d73c01a6cb3b8dcaae3a6dfa2b3a15bdcf398eef70398866643927368d3878e26b377d3bda3734ec33370cfcf836a54b323695bf183652973f35d2ac5935a094a8354007b03539ee0d34fe19b334fde58b34ee810e34d5f650343e2e1c3331924832607e9c3151dea330e893b330cdbf4d30cc821c30be633530b8cf8c30b1fb2c
  | 7, 3 => 0x67ba188f679e922067886c836770f194675ce0b8673ef015667c5d7c65cee4de64e4a61b644556d463e0daa362e9a1cf62d1bbfe62ccf2c46200c30661b2090b6105ed17608021b65f57bf115f4ccf1d5ef28c9d5ea905645e1458e55e0501665dfd2e695dfc1d035ddd122b5d6d78185d448e255d2738d75cc82cfa5c35b7855c19f3645bc1c96e5a5d21cb5a3f1ea55a25d20559fde2ca5991b0c858ff5b215852ae1558261b235821f3d657b36da457105f8756b38935560b054655e5f96d55cf124055be50ef556324d55540c7ae5443b3ae5442c47553f4d42853a9b55e53874a47529eb8125246ebc551f84f4f50d1a3e05048b8cf4f85a9594d572771
  | 7, 4 => 0x80295af17f34ac6f7f16c98d7f0d5c5f7e36f1407e1f40d17e0913087dfe23147d9d1b4f7d58310d7d4e079d7caee35a7c8e66227c049b887bf5e21c7b8cc1427b4e07a07b2246947a9af9cf7a12c5ce79cd94e078af36c178975718786cfde4768628ac7664c19b76497d33762e75cc75a999bc7567283f73f21ba573ed845973b93c3b73a2ad45731dec597318b35072e56cf4724bde8f72226be5719899b97186a6077145a06f70f06965708b22fa7000a1446f6e1e206e94f3716e40c3be6e295eb96de78ef06d3ac26e6d33b51a6d25bd346d0f56f16c269d1a6c0ef7276bfb4b7e6ac05b686a40c5b768f7627768c920746889e0736810f87c6809bf0f
  | 7, 5 => 0x99d39a8b9971b2cb993a630598d1cf54987ee8d798203fea979656a296c92414969f2afe96334f2995981966941a97b69414be2693e0da419254013c919a97cf915194519117501e9113a2ba9110daea90faa97290a7af9c9085ce4d8faa386b8f9cdb348f3c76f18f212ce38e70a8f48deb1aab8de891008d4c72af8d31ab898d0962348afb01f28a98c17e8a89fb078a6c67b389a815928989542b896d434e88ef5cb888d0d8398861bad6872f0a3186e0833686b85610868ac88b864f6fe98611d76784f1a8d8847a429d845a8e8b83bdb7d783b3d1098395fa12837e504a836a57f883420aeb82a18ab28285c6918251b45282433bf58159c9f0812d36fe
  | 7, 6 => 0xb63d3effb5f8e53db5cf45d4b5504a53b3a760c3b398956eb37096aeb2df2d80b2b73e45b2ab3aa7b1aaa775b11e3baaafbf71ebaf842c8dadc0bf04ad89a750ad87244facf9655dacc838f7abe0428aab88b128ab825a3bab4a57d0aa91324faa7b3ef3a9873909a9430d46a91a900aa76b286fa6d67604a6122dafa5e05e28a5d2feb3a5b5c75aa50d1fa2a3c6529da37e4e9ca378b4b9a3120dc9a2d4b0bba2417788a23591f7a17419bfa0b459529f505e7f9f2cd1209ef5815a9ee8402f9edafe179eb04ee49e9673539dede79d9dbd96649d693aad9d2c109c9d1992669cf5ca789cb6c4159bdba5659bab27c59b02a3d69ab5ef7f9a9081629a3a2cdd
  | 7, 7 => 0xcdfef3fbcdd59e19cd679067cd3d5fe9cd203388cca371dacc493475cb8487dacb82671bca468591c92a3de0c861f688c8024131c77d6521c6ebced0c61e73d1c5fce653c5c1ba04c5850d05c57678aac4dc8a9bc439c78cc3f6374ac3a53f24c3455f8dc25b691bc22a08b0c21db6f2c1ef4465c18604b2c1816788c1609695c1275bc5c11c134cc10ff2eac041c7fec03691f8bed35d5dbe2ad96ebe1065d6bdde2517bda6d551bd816734bd67066dbd343ab3bd0f724abce877c6bcb17961bc62989dbba71e6fbade98cdbabe8c3aba286b0cba28122bb98de3f4b8c50f40b89c9b0fb89a4bd5b7f16464b7a1f54db777c4cfb7599c14b7437d1fb739b4d9
  | 7, 8 => 0xe2079320e0f8803fe0cf0ae9e0a2eb0ae02ea024e01c9ac7dfc005fcdfa25f33de6f68a2de495e59ddf25f6fddf1c139dde76f7bdda7b50cdd1950dedd191330dc9f5b07dc77b289dc53bb0bdc1e7956dc185a64dbef145fdbdf2e83dbc2816ddbb068d3db126aabda6bb2b7da40abe1d9c529f5d9657497d90c5cb6d8c02ba6d83d9c09d7b762f6d74b9fccd72631afd7244ef1d723b091d6ecf6dfd6617c80d64e0e02d633f60ad621e117d6076318d568b0f1d4fca1f7d4f9c91cd4e71ac7d4467142d417075ad40fa247d3984e2ad1a46164d168923cd0e8f49cd02833bacff30c36cfb91ec9cfb41cb4cf5d67b2cf1008b0ce85770ace2a00c4ce143b7d
  | 7, 9 => 0xfaa06856fa96f7fdfa73d564fa0eb0fff9bce6f2f94729aef93ef3d4f906bdb1f868353ef7aedcd5f785e04af766e720f6be1b59f6819ca5f64e45d9f54c801ef494a606f47bcb1df473714bf43424c9f3412ecff264f621f23d4da3f0efa983f06e3af4f033ef0af024e4b7f00646fbeefdf988eeaa9cb3ee9ecfa0ee5ea42feda63b9dec48cf8feba62559eb8a2c20eb5b6847eaf3ab7deab87239eaa59ab9ea8212b6ea5f4cd6e9a948f7e95de944e8d49d57e8bdf12de7e1bd1ee7db91d7e7391618e6d02b6de5eb0704e5c06ca2e56d3d5be4c862bae4ae3a4ae41beb4ae3d9d697e3818e94e37f4679e36622a8e33adfc3e2e25028e293de15e2269ec9
  | 7, 10 => 0xffdf9f6aff76e918ff6babe3ff68985bff3d0c90fed01455fdd7a6affd3b8b21fd1e2335fcef2995fc34924efc09642efaab7d3f
  | 8, 0 => 0x1aea0a4d1a512f1a1a19358c18f6971718d249fc1884162217d0b1b817beeb921795e897165c071915ecdf7b1526407d143b447a13f182571398ef501383d22813741cbf13172ba7127e08431212504611f56dd811aa665d113370610fd78a7a0f3fa5900f3ad1d20f0eb80d0e0815b50c96cc030c773f860c0d30c80bfe0a830adca4e30abeb7b10ab35a530a944c7d0a7b81a90a6e173a0a4627ff0a2c1565089092cb0833f08108132e7707db97c807d6e69c06f85203069910f8068a022605dedabf053879fc04d92638048b09aa0449746d030b9f2e02b2e7c0029f3d0302364b0c01dbcf08011ae94c00e34df100ddf2a30028e6e600274461000825aa
  | 8, 1 => 0x37839df3375cae6736703f8936650291360b263135a63ddb357b370535758c3a353ad8eb3539ee0d351f28e73517af4534f24128346df122340a2dc333fa8a6f321af5982efd20052efb36e42ee480802e5ad0f42dc2dfc42d964cd22d85324f2c15bd4a2b7606152b745f432adb030f2a709c152a4383fa2a03bd0c29c14690298a64c92946da27292cd5a028f77bf627b71d742770017727335ae82651bd622629e4ba25c7729b254a64ef24ebbc02247c3e7f2417f12f2406283b23d66c0123511c7e2337f35b22cbe4a522a83ace224ab559209f67771f6c42e51f598dcd1dedaf2f1c4f9d401c4397801bfa5e071b7a5e6c1b23c1681afe2ed51afe0945
  | 8, 2 => 0x55802c5955432b30547a381d53af9a6d5288adbf520cb6185169f3c25146eedb50cbe8454fb656414f47666b4f402cf04f3dc68f4f23b3f54ddd2f934d1f0d0a4c976bcf4c197ce34beff0934b8bd0864a46c8134982a83a48729a8747b97a1f47aa86504745eed14732c7a14719203d460f732745c4a49d455186bb44bce07c43007ac4429c681a4273a13c41a5e6104127055140fbaa5140656172404f1c0b404bf199403c12c63ff68f7c3f22939f3ef803273e95daab3e26646d3e050c1e3d79f0be3d5b38783d4653de3d421e443cecc7523ceb48163c82caf53bef7fd43b833cf43b6203c23ac240543a909cad3a5d6d8d39b58883394f0793378e462f
  | 8, 3 => 0x71df6540709f29e06ff842d26fefbffa6fe334a96f18262b6efb5b9c6def1a866dc9ac696d9071996d9049156caaddd26c3fb0cc6c2af9786c21c35c6be59fe46ad2bbe86a9ca6ba6a865dcd69b05042698745fb696c7d4d687be4eb686b79bd6865a01267c38335679d2e7c6718f764670c27f9668492776673a3f365a07173659bd6d4658d4dec650d018564551b28640b0b2163e0daa3632cf89862e4a824629d57ab611f4c9560e283725f0070025ecd2f0b5ec4e5225e6fdd7c5d9313835d2251fb5d16d8ca5c99a7b05c2887bf5bc117205b75e7395b642e405abc8ed05a9e160e5843cc14583fe4dd57b36da457897d185709eed657071c3856f6dacc
  | 8, 4 => 0x8d6196138c564a1f8bd5dd3d8af104c38aebb8cd8abc432d891d8b7389162207890870db88e0c85d887d9a7e87d44ae6878f7c00878bfb7786a9c1b58533b15685096e75847d64f584515c6282fcaaae8245fc6c80f8674380bf2f298059a252800163fe7fd0a08c7f3218677eb1fcf27e66cd0b7e22d36f7d8efbe07d7af2fe7cd1c3137c5b23ec7c35fc257b34b1e67b0410d47a7d51517a73dcc57a72d5957a32246e79eed83c79eac4a4796de2c7789c2ad6781b5a2d7703944876f5200b769239d87610422375a338447583527675799391744b2fc67433b9e77432ac4a742490e174202eff73f2d57473c806ee72de8bd97265fc27724be98d723112c2
  | 8, 5 => 0xb0ba412eb07988ffafe6373aafb0dd90af18598aaec60e88ae42d19aade478c5ac905a35ac36fad4ac0707d9ac03c689abd1ae2faa0ea173a9dcb0daa9873909a87d0737a85be6eea854886da8249728a7b45779a787170ba7325707a7149313a624e046a5131d6fa503ab16a381d7eaa2bcd0bba1f939249fb759849f7083209f665d639e6b37349e57715f9d9b0b2d9d99e6009d7dd3be9d1ccf2c9c2db8489af4a6149a24df7599e605dd98a02c33980b9786976cea5a971b0b0c971576b396598bf095a5e4029575775e9535e3b293ed392e92e0a5cc92b76c1d92239134916cbbed9117501e90bdf752904481bd8feaa4688f532f108dbb17a38d8d8c8c
  | 8, 6 => 0xd702bf77d6069045d5a17579d56e1b5dd4a765cad4029aa7d3261dd9d2ffd68cd2ef3c3dd2cc32a8d0a58c92d0a04b2ccfe18f39cf2bfc21cf1e1ca8cdd866edcdaa8891cd94c6eecd8669b3cd75390ecd087d4bccf611f9ccaea0ebcba16045cb4cccc0cb0bf4d2caada87dc88e04d1c7b2b977c78ef939c6961c3bc665ab70c5abd254c57678aac4fea445c401c7bcc3c94e1ec35c2706c31a71ffc25eee5fc1c961a3c1a17268bf932072bee9bc69beaa9bedbe46a967be3cff8dbda79e73bd29a123bc493651bbe65413bb4b2d4bbb314856ba6412eaba5dd02cba193071b94a71c2b917cd8fb7304f88b6b87180b5f3d32ab2b08fa7b12b8a76b1209a82
  | 8, 7 => 0xf7e6f7f4f7e43a7df7984b9cf6b1a46cf65271f2f5fca222f589f083f54c801ef50052a3f4ea3e47f4d53b27f4a87c20f3481209f2d2750bf2355aabf16dda4df110d2ecf1009c85f0cb414af0ca0198f0c94cbff09d6ea6f02010b5efa70086ef56e089eec995dded4cb68ced407379ed235708ec49cb77ec02065ceb693e5beb5d2db6e9ece1f0e955a311e90c618ae8a34a82e7b46f4be7919837e646e807e642a797e5b9d19ce4f1973be4c3df4fe48b24f7e3693597e2b31bb3e2699555e1daa23be11b01c6e052c65fdf3590d5dd82e64bdd4e61d9dcdb46dbdcae7700dc400327db22e5a3da3e4308d9ce1a0cd9572f2ed902d596d8a178c2d8a058a1
  | 8, 8 => 0xff59cf87ff4ee851ff27f417fe02d276fdf36a02fdcbb131fdae81a5fd7c02acfd22c8dffc481500fb8c9ad2fb7f6cb6fa8ae9a3fa15893bf889789a
  | 9, 0 => 0xfbb07c3ff98822ded292fa8ecd087d4bcbc2a3a1c439c78cbe137c31b2f317faac905a35aa179779a31aba40a11191f49222e7707b9511f56aa615616992b6f763e0daa35c4f4d0e5c19f364586cdc5d475dbbe83f2081f13dd5d1c1343d60ba2eaf1240227957f715d5932113753dcd
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x12a42100431d9210c0401
  | 6, 0 => 0x1b84a9086020021118304c00000032860901000c00690c3010000000108200000001643080400602180318080000460c1200002384a90860200000c5210800000000000000800dc254843010000005218402000011830480800000048610080000460c1202000006a180402000018425480800c41a86a9808011c25484301001b84a90860200001183048000086a186018080000460c1202000006021840200000844308040000230609010010c058c0301003008621a60200000d825480800ec908601808011c25484301
  | 6, 1 => 0x1808610860200000d8254808000021842100001c025484301000008c182404000000000000c00002306090000000460c1200000008c18240000000d8254808000012a42100001c025484301000008c1824040076484300c04000001c86100800003010c201002188a180602000000643080400c0218869808000036095202000008c12a404000010c434804000032860901000006109520200000c212a404000019443080400e012a4218080000460c12000000062908400000011825480800001084a9000000046095202
  | 6, 2 => 0x4a1b04a980800dc25484301000008c18240000620d4354c0400602180518080000460c120000230621826040032194324c04008e12a4218080000460c12000000086004402000011825480800003084a901001c025484301003b2421806020047095210c040000230609000009436095301
  | 7, 0 => 0x10c4348040000032071008000021108201000000921a402000010c03880400000b2051008000000000002000000010820000000d435480400003088a900800001640e201000000012a20400001090488040000000030810000000084102000000001c20200000d8048804000021860100800000000a102000000000000200001140288040000218031008000000000000000008281440200000003044000000000000000000000012102000000000c20400000000000040000228011008000003806201
  | 7, 1 => 0x200000164148040000190421008000060115201000000900c4020000000038400000000c80900800000000a100000000102c402000000042040800003108a90080000000c11000000000014204000000000000400001b001100800000010c101000008c1aa4020000000000008000022a8a1008000000016101000000b01c402000000003840000000000000080000620c52010000007004402000001a430804000000062081000000001610000000002102040000118304800000001c031008000062115201
  | 7, 2 => 0x1c20000000003044080000000000008000000000001000000518040200000002104000000000000008000000095102000008a814402000000005840800000004208000000000841000000005108402000000030440800003108290080000000000010000062182404000000001840000001a86a9008000045402201000000901c4020000000038408000001c8090080000210c02010000001108402000000e01880400000240a900800004501620100000ca18a40200001183048040000000000010000002816201
  | 7, 3 => 0x400000008408100000000c8102000000000000200000000000040000000000008000000000002000000712a402000000000000000000b2051008000002884200000000002c2000000000304400000000086080000004310d201000000001c200000009501880400000000000080000460d52010000000000002000000000000800000000b08100000460c520100000c41aa4020000000420408000000060880000000480e201000008aa2840200000004304000000000070810000000006100
  | 7, 4 => 0x2a98040200000d5038804000002480900800004609520100000001822040000012018804000032a07100800000640e201000006c0044020000016300804000001c60100800004551420100000002102040000115058804000000c6a90080000000c110200000c418a402000000000000800000000000000000058842010000000024202000000e21080400000000000080000460c120200000000000000000006300804000000009080000000640e20100000000000000000012008804000023060900000000640e201
  | 7, 5 => 0x912a402000000003840000002304a90080000460d520100000861804020000000430404000000060880000004510c2010000000014200000000000000000000000000100000000000020000005180402000000202880400000328a10080000000c81020000000000000000000a210804000002c42100000004640e2010000000000002000000030040400000000908000000350d5201000008aa284020000012038804000000007080000000010c100000000110840200000000384080000000000008000000006100
  | 7, 6 => 0x20000000058400000002c6010080000048d5201000000b004402000000e008804000022803100800000000000100000001082000000016210804000000c05100800000000e10100000c41aa40200000d8254804000013020900800000001210200000c021a4020000012300804000000042080000000000e100000000ca28402000000201880400000000000080000460c120000000091084020000095250804000000042080000000180e2010000000210204000000042040800000000308000000600d5201
  | 7, 7 => 0x8c81c40200000000000080000004051008000000000000000000ca2840200000003044080000212601008000000000001000000001c20400001092108040000000000008000062105201000002a814402000000000000400000006208100000000c11020000084a104020000118324804000000007081000004500e20100000010aa4020000000058400000000064081000000580a201000008c12a4020000000210400000001c0510080000430c0201000000720a40200000000000040000000090810000000000001
  | 7, 8 => 0x218200000000e058804000000000001000000000e10200000001822000000095210804000032807100800000000000200000002182000000059028804000031082900800000000e100000008c182404000000025440800000000508100000000c4102000008621a4020000006058804000021860100800000000000000000000000000000000000004000031880900800006540a20100000000000000000188354804000021a60100800000010810200000641924020000000000004000000009080800002110d201
  | 7, 9 => 0x8c1824000000000000000000000000000000004609520100000000000040000019038804000000009081000000491420100000c62024020000000320408000002c0110080000000161010000009014402000000e30080400000248290080000000951020000000014200000011503880400001b04a90080000000951020000007108402000001200880400000aa0b1008000021015201000004a9284020000012038804000000c60100800004600e201000000c81c4020000115018804000000009080000000010c100
  | 7, 10 => 0x1a82020000000000004000000042080000000010c100000000000000200000000000040000108609000000042402201000008618040200000000284080000000420800000003884200000008c12a404000010c21080400003188a900800000000e10100000c420a4020000000018408000001c60100800000001610200000c212a402000000002840000000000908100000000000020000084a104020000119028804000003207100800000640e201000008c182400000000e210804000000005080000000580a201
  | 7, 11 => 0x8a8244020000006300804000000403100800000640e20100000091084020000084404804000012a4a10080000000c810200000000000040000095210804000000000000000004640e201000004c00c402000000000000800000240b1008000000016101000008621a402000000004840400000000b080000004340a2010000000024204000000000000000000000000080000000000010000000000000000000004840000003086a900800000000000200000000000040000188354804000021205100800000090d201
  | 7, 12 => 0x18220000000000000080000000420800000062115201000006c12a404000000003840000002120b100800000380a20100000422104020000118254804000002a05100800000010c100000004a908400000000e300804000001c0110080000000000010000000108200000000000000800000000b081000000000a100000000000c2000000000000004000000000000000000180a201000000710840200000000000000000000000010000036095201000004c08240200000123008040000000620810000000000001
  | 7, 13 => 0x2c814402000008442080000000006208100000460c1202000000000000200000120088040000108601008000005806201000000700c40200000000000000000000860808000063101201000008601440200000c8210804000019064900800000008410000000001082000000000210400000012a60100800004300220100000ca1924020000000420408000001c0510080000254842010000000000000000000000000400000000000000000460c1202000000700440200000164348040000218601008000004884200
  | 7, 14 => 0x52024020000000000000000002c07100800000180a201000000000000200000d8254804000013020900800000000a1020000009180402000001200880400000000308100000038552010000000000002000000000000400000008608000000000c4102000000100c40200000122108040000230609000000025494201000006a980402000000000000400000000000080000000c81020000000024202000001603880400001086a900800000000a10000000070144020000000000004000012a421008000005416201
  | 7, 15 => 0x8c182404000000000000000000000b080000000580e20100000c418a402000005902880400000000908080000000c110200000c622a4020000000430400000000007081000004250820100000000000020000019038804000000000000000000001210000000070144020000118304800000002c861008000000016101000002c8144020000000000004000000000000800000010c10000000001082040000000000008000000009080000000380220100000000142040000012028804000000000000800000000a102
  | 7, 16 => 0x18220000000d435480400000240b100800000001610200000000000000000012038804000002c809008000000884201000000718040200000000184000000000000008000005806201000008621a402000018442480400000000000080000000c810200000c620240200000840388040000000000008000002895201000000010820000000120188040000190649008000000006100000000c81c4020000002254804000032860901000003600220100000000000040000115450804000000084081000000000a100
  | 7, 17 => 0x14204000000a3548040000024011008000006514201000000002420000000000584000000000090810000000006102000000000000400000003044000000000620810000000108102000008a180402000000005840000000046a900800002640e2010000000014204000000a300804000019042100000000000000100000090aa4020000000038400000020a60100800000580e201000008a1084020000000000004000012a421008000002884201000000002c20400000590288040000130031008000000006102
  | 7, 18 => 0x1c2000000118354804000021a07100800004250820100000000000020000000320408000000000000000000640e20100000002182020000000210408000000042080000002541620100000000000040000188454804000021207100800000001210200000422104020000000000004000021a0310080000000c1102000000000000200000002104000000024051008000000006100000000002c2000000000028408000000062081000000000e1020000000218202000000000000800002306a9008000042406201
  | 7, 19 => 0x24200000011830480000000240b10080000000c8102000008a980402000000005840800000040710080000644162010000042180402000000e018804000022a421008000063115201000006a82c4020000000000008000002a031008000000000000000000002420000000c8210804000000000000800003510c20100000001902040000000058408000002c6010080000000000010000000000004000011830480800000008608000000210162010000000000004000018c4548040000230609010000065412201
  | 7, 20 => 0x16101000000019020400000000000040000004051008000006514201000000120a402000000000000800003004a900800000280e20100000000000020000098018804000001c0a900800000000a100
  | 8, 0 => 0x22a20200000003204040000000090808000000000000000000001c2020000000058404000000007080800000008510100000000000000000000000000000000000001000000000000200000000000000000000154404000000007080800000000a1010000000000004000000000000400000000000000000000061010000000000000000000032040400000006a8808000000101101000000000000000000000384040000000090800000000000001000000000c20200000004304040000000050810000000000002
  | 8, 1 => 0x200000002544080000000608810000000015101000000001c2020000000304408000000005080800000000e1020000000000000000000000000800000000b08100000000000000000000024204000000000840400000008a880800000010c101000000002c200000000001840400000004a8808000000114101000000000000000000000284040000000000000000000101101000000000000000000000000040000000070808000000000002000000021220200000000584040000000000000000000012100
  | 8, 2 => 0x2000000000000800000000908080000000121010000000000000000000005840400000000a880800000010c10000000000142020000000404404000000009080800000000000100000001822000000000210400000000003080800000000000000000002182020000000000000000000064880800000000000200000000042020000000028400000000009080800000000a1010000000000004000000005840400000000000100000000d4101000000000420200000000000080000000608808000000000002
  | 8, 3 => 0x2420200000000000040000000090810000000016100000000002c204000000025440400000000508080000000000010000000000002000000000000800000000b08080000000121010000000000004000000000000800000000b08080000000d5101000000001c202000000000000000000008488080000001051010000000000004000000000000000000000b08080000000000000000000000000000000032440400000004208080000000d51010000000024202000000005440400000004a080800000000e101
  | 8, 4 => 0x40000000300404000000084080800000000000000000000000000000000000008000000042080800000000e1010000000000000000000030040400000000000100000000d410100000000000020000000000008000000060880800000008410100000000000020000000000008000000000000000000000a10100000000000000000000414404000000000001000000001610100000000000000000000204404000000040880800000000e101000000000000400000000000040000000000010000000000000
  | 8, 5 => 0x21a2020000000038404000000005080800000000e101000000000c2000000000414404000000000001000000000e1010000000000004000000032040400000000508000000000c4102000000001c2020000000214404000000000000800000000a100000000001c204000000010440400000002a880800000000610100000002102040000000018404000000009080800000000000000000001aa2020000000210404000000000000000000000610000000000aa20200000003144040000000000010000000000001
  | 8, 6 => 0x210202000000000840400000000b080000000000000000000000000000000000000004000000001080800000001610000000000000000000000038404000000000000800000001210100000001082000000000434404000000060080800000000000100000000000000000000304408000000086080800000010c10100000000000000000000310408000000003080800000000e10200000001822000000000038400000000009080800000000e101000000019020400000004504040000000010808000000000002
  | 8, 7 => 0x180202000000000000000000000908080000000000000000000000004000000015440400000004a0808000000012101000000000000400000000000040000000000010000000006101000000001c2020000000054404000000084080800000000000200000001aa20200000003004040000000000010000000084100000000000000400000000284040000000000008000000000002000000010820200000003244040000000000010000000114101000000001420200000000184040000000000008000000000002
  | 8, 8 => 0x2c2020000000000000000000000000000000000e100000000000c2020000000000000000000000001000000000a101000000022820200000000384040000000848808000000012102000000002c200000000000000800000008288080000000121000000000000000000000002840800000004a8808000000000001000000000c20000000000000000000000030808000000000002000000018820400000004344040000000848808000000000002000000019020200000000384040000000428808000000006102
  | 8, 9 => 0x2000000000000400000000b08100000000121010000000192202000000031440400000006288080000000c01010000000000004000000030040400000000b080800000000a100000000022a202000000000000000000004208080000000c01010000000000004000000000000400000000000080000000841010000000014204000000003840000000000708080000000811010000000000002000000004840400000000b0808000000000000000000000c20400000001044040000000608800000000000000
  | 8, 10 => 0x40000000000008000000000001000000000a101000000002c20000000000484080000000000010000000000000000000001420400000000000080000000090800000000012101000000002c20400000003004040000000848808000000006102000000018820400000000000000000000050808000000084101000000000000000000000000000000000050800000000094101000000001420200000000484040000000010808000000016101000000000000400000000544040000000000000000000002101
  | 8, 11 => 0x2c2040000000000008000000005080800000000a1010000000000002000000000000400000000000000000000c5101000000000c2020000000304400000000001080800000000a101000000000420200000003044000000000070800000000000001000000002c200000000030040400000000b0808000000002101000000001c200000000000000800000000b0808000000000000000000010820200000000000080000000000010000000081101000000022a20200000000184000000000000000000000012101
  | 8, 12 => 0x2c2020000000058404000000000000000000000e101000000000000400000003044040000000208808000000000000000000002c202000000003840400000000000000000000c0101000000000000200000000184040000000050808000000101101000000001420400000000000080000000030808000000000002000000021820200000000000080000000010808000000055101000000000c20400000004344040000000000010000000000002000000000c20200000000000000000000000010000000000001
  | 8, 13 => 0x1a8202000000030440400000000000000000000121000000000108200000000005840400000004a08080000000c1102000000002c204000000000000000000000708100000000000020000000180202000000002840400000008088080000000c01010000000108202000000000000000000004a88080000000161010000000004202000000000000400000000000100000000841010000000004202000000045040400000000b0808000000012100000000000000000000000000080000000000008000000012100
  | 8, 14 => 0x40000000414404000000042880800000000a1010000000108202000000045440400000000308000000000061010000000082202000000002840400000000b08080000000c110000000000000040000000210400000000009080800000000e1000000000004202000000000000000000000908080000000c1102000000010820200000000000000000000070810000000006100000000021a2020000000028400000000003080800000000000100000001882040000000210400000000000000800000000a102
  | 8, 15 => 0x242020000000304408000000042080000000000a10100000001082020000000000008000000007081000000000000000000000000000000000038404000000000000800000000a1010000000000000000000000840400000000000000000000951010000000000002000000030040400000000000100000000000000000000004202000000005840400000000908080000000c1100000000002420400000002104040000000070800000000000000000000001c20200000000484040000000070808000000000000
  | 8, 16 => 0x300404000000000000000000000000200000001a82020000000000000000000000000000000000a100000000021020200000002104040000000030810000000012102000000002c202000000000000000000000000000000000c0101
  | 9, 0 => 0x8000000000000000000000000200000000000040000000000008000000000001000000000000400000000000000000000000008000000000001000000000000200000000000040000000000008000000000002000000000000200000000000040000000000008000000000001000000000000400000000000000000000000008000000000000000000000000400000000000080000000000008000000000001
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 11 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_125 roots_125 8 s ws hint
  | 1 => checkCutEntry dom_126 roots_126 9 s ws hint
  | 2 => checkCutEntry dom_123 roots_123 8 s ws hint
  | 3 => checkCutEntry dom_124 roots_124 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 51 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_127 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_125 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_126 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_123 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_124 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_127 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_127 goalM u ys) : RunD dom_127 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_127 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 15 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 15 0 = true)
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
private theorem z6_128 : ∀ i, 128 ≤ i → i < 144 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_144 : ∀ i, 144 ≤ i → i < 160 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_160 : ∀ i, 160 ≤ i → i < 176 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_176 : ∀ i, 176 ≤ i → i < 184 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 8 176 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 184 → Z 6 i = true := (range_split (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split z6_48 (range_split z6_64 z6_80))) (range_split (range_split z6_96 (range_split z6_112 z6_128)) (range_split z6_144 (range_split z6_160 z6_176))))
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
private theorem z7_832 : ∀ i, 832 ≤ i → i < 842 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 10 832 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 842 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split z7_0 (range_split z7_16 z7_32)) (range_split z7_48 (range_split z7_64 z7_80))) (range_split (range_split z7_96 (range_split z7_112 z7_128)) (range_split (range_split z7_144 z7_160) (range_split z7_176 z7_192)))) (range_split (range_split (range_split z7_208 (range_split z7_224 z7_240)) (range_split z7_256 (range_split z7_272 z7_288))) (range_split (range_split z7_304 (range_split z7_320 z7_336)) (range_split (range_split z7_352 z7_368) (range_split z7_384 z7_400))))) (range_split (range_split (range_split (range_split z7_416 (range_split z7_432 z7_448)) (range_split z7_464 (range_split z7_480 z7_496))) (range_split (range_split z7_512 (range_split z7_528 z7_544)) (range_split (range_split z7_560 z7_576) (range_split z7_592 z7_608)))) (range_split (range_split (range_split z7_624 (range_split z7_640 z7_656)) (range_split (range_split z7_672 z7_688) (range_split z7_704 z7_720))) (range_split (range_split z7_736 (range_split z7_752 z7_768)) (range_split (range_split z7_784 z7_800) (range_split z7_816 z7_832))))))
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
private theorem z8_496 : ∀ i, 496 ≤ i → i < 510 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 14 496 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 510 → Z 8 i = true := (range_split (range_split (range_split (range_split (range_split z8_0 z8_16) (range_split z8_32 z8_48)) (range_split (range_split z8_64 z8_80) (range_split z8_96 z8_112))) (range_split (range_split (range_split z8_128 z8_144) (range_split z8_160 z8_176)) (range_split (range_split z8_192 z8_208) (range_split z8_224 z8_240)))) (range_split (range_split (range_split (range_split z8_256 z8_272) (range_split z8_288 z8_304)) (range_split (range_split z8_320 z8_336) (range_split z8_352 z8_368))) (range_split (range_split (range_split z8_384 z8_400) (range_split z8_416 z8_432)) (range_split (range_split z8_448 z8_464) (range_split z8_480 z8_496)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 32 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_32 : ∀ i, 32 ≤ i → i < 34 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 2 32 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 34 → Z 9 i = true := (range_split z9_0 (range_split z9_16 z9_32))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z10 : ∀ i, 0 ≤ i → i < 1 → Z 10 i = true := span_ok (by decide +kernel : span (Z 10) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 10) : ∀ i < NN s, Z s i = true := by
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
def RootG (s : Nat) : Bool :=
  scr dom_127 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 6 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 10) (h : RunD dom_127 goalM s xsM) : False := by
  have hmin : 6 ≤ s := by
    have hl := run_len h; change 7 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_127 roots_127 goal_127 11 := by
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

theorem low_127 : Lower dom_127 roots_127 goal_127 11 := S_127.noCircuit

def target (x : Fin 7 → Bool) : Bool := (340282258773506445706584198733426065408 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 3]⟩, ⟨.and, [4, 1]⟩, ⟨.and, [5, 0]⟩, ⟨.or, [8, 7]⟩, ⟨.and, [5, 4]⟩, ⟨.and, [11, 3]⟩, ⟨.and, [10, 12]⟩, ⟨.or, [9, 10]⟩, ⟨.or, [14, 11]⟩, ⟨.and, [6, 15]⟩, ⟨.or, [13, 16]⟩], 17⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 7 target 11 :=
  ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

def ptN (r : Nat) : Fin 7 → Bool := fun i => r.testBit i.val

theorem row_data : ∀ r : Fin 128, dom_127.testBit r.val = true →
    roots_127.map (·.testBit r.val) = List.ofFn (ptN r.val) ∧
    goal_127.testBit r.val = target (ptN r.val) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 target t → 11 ≤ t := by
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
  show 11 ≤ t
  have : C.gates.length ≤ t := hsz
  omega

end PEqualNP.Outside.V_meta_104833__k11_aux

theorem PEqualNP.Outside.V_meta_104833__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282258773506445706584198733426065408 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282258773506445706584198733426065408 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_104833__k11_aux.upper, PEqualNP.Outside.V_meta_104833__k11_aux.lower⟩
