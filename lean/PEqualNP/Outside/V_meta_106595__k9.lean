import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_106595__k9.Core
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

structure Certificate where
  positions : List Nat
  target : Nat
  roots : List Nat
  pairs : List (Nat × Nat)
  counts : List Nat
  pages : List (List Nat)
  width : Nat
  rows : Nat
  domain : Nat
  identity : Bool
  hashCaps : List Nat
  hashPages : List (List Nat)
  cacheRoots : Nat
  cachePairs : Nat
  cacheCount : Nat
  cachePages : List Nat

def dom (C : Certificate) : Nat := C.domain

def moveTo : List Nat → Nat → Nat
  | [], _ => 0
  | p :: ps, w => (if w.testBit 0 then 1 <<< p else 0) ||| moveTo ps (w >>> 1)

def ins (w : Nat) : List Nat → List Nat
  | [] => [w]
  | x :: xs => if w ≤ x then w :: x :: xs else x :: ins w xs

def code (bits : Nat) (ws : List Nat) : Nat :=
  (ws.foldr ins []).foldl (fun num w => (num <<< bits) ||| w) 1

def key (C : Certificate) (s i : Nat) : Nat :=
  fld ((C.pages.getD s []).getD (i / 40) 0) C.width (i % 40)

def count (C : Certificate) (s : Nat) := C.counts.getD s 0

def unpackWords (bits : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | k+1, x => if x ≤ 1 then [] else fld x bits 0 :: unpackWords bits k (x >>> bits)

def state (C : Certificate) (s i : Nat) : List Nat :=
  let ws := unpackWords C.rows 12 (key C s i)
  if C.identity then ws else ws.map (moveTo C.positions)

def hashWord (w : Nat) : Nat :=
  let r := w % 9223372036854775783
  let a := ((r ^^^ (r >>> 30)) * 0xbf58476d1ce4e5b9) &&& 0xffffffffffffffff
  let b := ((a ^^^ (a >>> 27)) * 0x94d049bb133111eb) &&& 0xffffffffffffffff
  b ^^^ (b >>> 31)

def lookupSlot (C : Certificate) (s needle : Nat) : Nat → Nat → Nat
  | 0, _ => count C s
  | fuel+1, i =>
    let page := (C.hashPages.getD s []).getD (i / 64) 0
    let q := fld page 10 (i % 64)
    if q == 0 then count C s
    else if key C s (q-1) == needle then q-1
    else lookupSlot C s needle fuel ((i+1) % (C.hashCaps.getD s 1))

def present (C : Certificate) (s : Nat) (ws : List Nat) : Bool :=
  let needle := code C.rows (if C.identity then ws else ws.map (projBit C.positions))
  let i := lookupSlot C s needle 40 (hashWord needle % (C.hashCaps.getD s 1))
  decide (i < count C s) && ws.isPerm (state C s i)

theorem present_run {C s ws} (h : present C s ws = true)
    (hr : RunD (dom C) (C.target &&& dom C) s ws) :
    ∃ i < count C s, RunD (dom C) (C.target &&& dom C) s (state C s i) := by
  unfold present at h
  rw [Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at h
  exact ⟨_, h.1, Run.perm h.2 hr⟩

def cacheEntry (C : Certificate) (i : Nat) : Nat :=
  fld (C.cachePages.getD (i / 32) 0) (C.cacheRoots + 2*C.cachePairs) (i % 32)

def cacheKey (C : Certificate) (i : Nat) : Nat := fld (cacheEntry C i) C.cacheRoots 0

def cacheA (C : Certificate) (i : Nat) : Nat :=
  fld (cacheEntry C i >>> C.cacheRoots) C.cachePairs 0

def cacheB (C : Certificate) (i : Nat) : Nat :=
  cacheEntry C i >>> (C.cacheRoots + C.cachePairs)

def cacheTest (C : Certificate) (i : Nat) : Bool :=
  let w := cacheKey C i
  (cacheA C i == projBit (C.pairs.map Prod.fst) w) &&
    (cacheB C i == projBit (C.pairs.map Prod.snd) w)

def cachedWire (C : Certificate) (w : Nat) : Nat × Nat × Nat :=
  let i := bsr (cacheKey C) w 14 0 C.cacheCount
  if i < C.cacheCount && cacheKey C i == w then (w, cacheA C i, cacheB C i)
  else (w, projBit (C.pairs.map Prod.fst) w, projBit (C.pairs.map Prod.snd) w)

def decorate (C : Certificate) (ws : List Nat) : List (Nat × Nat × Nat) :=
  ws.map (cachedWire C)

theorem cache_ok {C} (hc : ∀ i < C.cacheCount, cacheTest C i = true) (w : Nat) :
    cachedWire C w = (w, projBit (C.pairs.map Prod.fst) w, projBit (C.pairs.map Prod.snd) w) := by
  dsimp only [cachedWire]
  split
  · rename_i hp
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hp
    have h := hc _ hp.1
    simp only [cacheTest, Bool.and_eq_true, beq_iff_eq, hp.2] at h
    rw [h.1, h.2]
  · rfl

def testState (C : Certificate) (cut : Nat → List Nat → Bool) : Nat → Nat → Bool
  | 0, i => !(state C 0 i == [C.target &&& dom C])
  | s+1, i =>
    let ws := state C (s+1) i
    !(nextD_cov (dom C) (maskP C.pairs.length) s (s + 2 - ws.length) (decorate C ws)
      (fun zs => let ws' := zs.map Prod.fst
        !(cut s ws') && !(present C s ws')))

theorem goodState {C cut cap}
    (hd : dom C &&& mask256 = dom C)
    (hpairs : C.pairs.all (fun p => (dom C).testBit p.1 && (dom C).testBit p.2 &&
      !(C.target &&& dom C).testBit p.1 && (C.target &&& dom C).testBit p.2) = true)
    (hcut : ∀ s ws, cut s ws = true → ¬ RunD (dom C) (C.target &&& dom C) s ws)
    (hCache : ∀ i < C.cacheCount, cacheTest C i = true)
    (check : ∀ s ≤ cap, ∀ i < count C s, testState C cut s i = true) :
    ∀ s ≤ cap, ∀ i < count C s, ¬ RunD (dom C) (C.target &&& dom C) s (state C s i) := by
  have hr1 : ∀ r ∈ C.pairs.map Prod.fst, (dom C).testBit r = true := by
    intro r hr
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hr
    have h := List.all_eq_true.1 hpairs p hp
    simp only [Bool.and_eq_true] at h
    exact h.1.1.1
  have hr2 : ∀ r ∈ C.pairs.map Prod.snd, (dom C).testBit r = true := by
    intro r hr
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hr
    have h := List.all_eq_true.1 hpairs p hp
    simp only [Bool.and_eq_true] at h
    exact h.1.1.2
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro hs i hi hrun
    have hv := check s hs i hi
    cases s with
    | zero => simp [testState, zero_done hrun rfl] at hv
    | succ s =>
      let F : List Nat → Bool :=
        fun ws => coversP C.pairs s ws && (!(cut s ws) && !(present C s ws))
      have hF (ws) (hw : RunD (dom C) (C.target &&& dom C) s ws) : F ws = true := by
        have h1 : cut s ws = false := by
          cases h : cut s ws
          · rfl
          · exact (hcut s ws h hw).elim
        have h2 : present C s ws = false := by
          cases h : present C s ws
          · rfl
          · obtain ⟨j, hj, hrj⟩ := present_run h hw
            exact (ih s (by omega) (by omega) j hj hrj).elim
        simp [F, coversP_ok hd C.pairs hpairs hw, h1, h2]
      have hstep := nextD_complete hrun s rfl _ (List.Perm.refl _) F hF
      have decomp (ws : List Nat) : decorate C ws =
          ws.map (fun w => (w, projBit (C.pairs.map Prod.fst) w, projBit (C.pairs.map Prod.snd) w)) :=
        List.map_congr_left (fun w _ => cache_ok hCache w)
      dsimp only [testState] at hv
      rw [decomp] at hv
      rw [nextD_cov_eq, nextD_decor_eq hd C.pairs hr1 hr2] at hv
      have he : (fun ws =>
        coversD (maskP C.pairs.length) s
          (ws.map fun w => (w, projBit (C.pairs.map Prod.fst) w, projBit (C.pairs.map Prod.snd) w)) &&
        (let ws' := (ws.map fun w => (w, projBit (C.pairs.map Prod.fst) w,
          projBit (C.pairs.map Prod.snd) w)).map Prod.fst
         !(cut s ws') && !(present C s ws'))) = F := by
        funext ws
        have hw : ((ws.map fun w => (w, projBit (C.pairs.map Prod.fst) w,
          projBit (C.pairs.map Prod.snd) w)).map Prod.fst) = ws := by
          simp [List.map_map, Function.comp_def]
        simp only [coversD_eq, hw, F]
      rw [he, hstep] at hv
      exact (by decide : (!(true : Bool)) ≠ true) hv

theorem verifiedLower {C cut cap start}
    (hd : dom C &&& mask256 = dom C)
    (hpairs : C.pairs.all (fun p => (dom C).testBit p.1 && (dom C).testBit p.2 &&
      !(C.target &&& dom C).testBit p.1 && (C.target &&& dom C).testBit p.2) = true)
    (hcut : ∀ s ws, cut s ws = true → ¬ RunD (dom C) (C.target &&& dom C) s ws)
    (hCache : ∀ i < C.cacheCount, cacheTest C i = true)
    (check : ∀ s ≤ cap, ∀ i < count C s, testState C cut s i = true)
    (root : span (fun s => cut s C.roots || present C s C.roots) (cap+1-start) start = true)
    (hstart : C.roots.length = start + 1)
    (hnc : isConstB (dom C) C.target = false) (hnd : C.roots.Nodup)
    (proper : ∀ zs ∈ C.roots.sublists, zs ≠ C.roots → unorientedCov C.pairs zs = false)
    (maskRoots : C.roots.map (· &&& dom C) = C.roots) :
    Lower (dom C) C.roots C.target (cap+1) := by
  intro q bank hreach hav
  by_contra! hs
  have hn : ¬ IsConst (dom C) C.target := by
    intro h
    rw [(isConstB_iff _ _).2 h] at hnc
    contradiction
  obtain ⟨s, ws, hq, hwsnd, hsub, hrun⟩ := reach_to_run hd hn hreach hav
  rw [maskRoots] at hsub
  have hp : ∃ zs, zs.Sublist C.roots ∧ ws.Perm zs := by
    refine ⟨C.roots.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hwsnd (List.Nodup.filter _ hnd)).2 ?_
    intro x
    simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hsub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hz, hp⟩ := hp
  have hrun' := Run.perm hp hrun
  by_cases heq : zs = C.roots
  · subst heq
    have hle := run_len hrun'
    rw [hstart] at hle
    have hr := span_ok root s (by omega) (by omega)
    rw [Bool.or_eq_true] at hr
    rcases hr with hc | hc
    · exact hcut s _ hc hrun'
    · obtain ⟨i, hi, hh⟩ := present_run hc hrun'
      exact goodState hd hpairs hcut hCache check s (by omega) i hi hh
  · have hcov := unorientedCov_ok hd C.pairs hpairs hrun'
    have hb := proper _ (List.mem_sublists.2 hz) heq
    rw [hb] at hcov
    exact (by decide : (false : Bool) ≠ true) hcov

end PEqualNP.Outside.V_meta_106595__k9.Core

namespace PEqualNP.Outside.V_meta_106595__k9.Data
open PEqualNP.Outside.V_meta_106595__k9.Core PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds
def dataP0 : List Nat := []

def hashP0 : List Nat := [0x0]

def dataP1 : List Nat := []

def hashP1 : List Nat := [0x0]

def dataP2 : List Nat := []

def hashP2 : List Nat := [0x0]

def dataP3 : List Nat := [0x25ff81408346bdba3dfa00000000000000000010195a5ff8174c34035b0000000000000000000000012ffc11af6e8ffe80000000000000000000000097fe0817b747bf40000000000000000000000048b34a1daf9ffbe0000000000000000000000021ffbd4edfd16790000000000000000000000010ff9ea76fe8b3c80000000000000000000000086fff53b7f459e400000000000000000000000437ff29dbfa2cf20000000000000000000000021bfbd4edfd16790000000000000000000000010df9ca76fe8b3c80000000000000000000000081daf0ff97459e400000000000000000000000406df86bfaa2cf2000000000000000000000002036fc35e05167900000000000000000000000101b5e1af2a8b3c80000000000000000000000080cad62ed71af6c000000000000000000000004065686bcaa2ef600000000000000000000000200d280656d1679]

def hashP3 : List Nat := [0x300702800000000000000010000000000002400000000140002000048000040000000000000000400000000000080000000000000380000c0000006000000000b0000f000000000d000110000000000]

def dataP4 : List Nat := [0x80cad0dffea44de8b3c80000000000000000004065686ffe5226f459e40000000000000000002032b437f7a9137a2cf200000000000000000010195a1bfa9489bd1679000000000000000000080cad0df9ca44de8b3c80000000000000000004065686bfb5226f459e40000000000000000002032b435fd51679add9000000000000000000010195a1afe94edfd1679000000000000000000080cad0d7f4a44de8b3c80000000000000000004065686bfa5226f009e40000000000000000002032b435fd291375d30c00000000000000000010195a1afe90099d1679000000000000000000080cad0d7f4244da8b3c80000000000000000004065686bf25226f459e40000000000000000002032b435f5a9137a2cf200000000000000000010195a1afa9489bd1679000000000000000000080cad0d7b6a44de8b3c80000000000000000004065686bda5226f459e40000000000000000002032b435e9a9137a2cf200000000000000000010195a1af2d489bd1679000000000000000000080cad0d795459e7cbbf80000000000000000004065686bcaa2cf35bb200000000000000000002032b435e529dbfa2cf200000000000000000010195a1af29489bd1679000000000000000000080cad0d794a44dd74c300000000000000000004065686a8a2ffc1187640000000000000000002032b41515917608c3b200000000000000000010195a0a82c8bb0461d9000000000000000000080cad05414cfdae30ec80000000000000000004065682a0a62ed7187640000000000000000002032b4150511fe08c3b200000000000000000010195a0a82830e051779000000000000000000080cad022061ff2e8b3c80000000000000000004065606bfa5226f459e40000000000000000002032343fe5a9137a2cf2000000000000000000100264032b435fd516790000000000000000000801132ffc11af6e8f7e80000000000000000004008980cad0d781459e4000000000000000000200444bff046bdba3dfa000000000000000000100204032b435e551679,
0x80cad6ffd71af6fcbbf800000000000000000040656a9137a2cf3e50d40000000000000000002032b5489bd1679f280a00000000000000000010195aa44de8b3cf8034000000000000000000080cad2ffd6a44de0b2c80000000000000000004065697feacd7f7e5dfc0000000000000000002032b4bff546bdbf2efe00000000000000000010195a5ffa9489bc1659000000000000000000080cad2ffc19afef8bbc80000000000000000004065697fe08dd97459e40000000000000000002032b4bff046bdba2ef200000000000000000010195a5ff82356d51679000000000000000000080cad2ffc11ab2a8b3c80000000000000000004065697fe08c3b3e55d40000000000000000002032b4bff04035ba2cf200000000000000000010195a5bb0235edd1679000000000000000000080cad22ed48a8ae30ec800000000000000000040656916785226f1afec0000000000000000002032b48b3c291378d7b600000000000000000010195a459a50891cffdf000000000000000000080cad17c3c8a8ad49bf800000000000000000040656891364d7f7459e40000000000000000002032b4489b26beba2cf200000000000000000010195a2445d3ff5d1679000000000000000000080cad1222e9afae8b3c800000000000000000040656891164d7d7459e40000000000000000002032b43ff7a9137a2cf200000000000000000010195a1ffad489bd1679000000000000000000080cad0ffb4a44de8b3c80000000000000000004065687fcf5226f459e40000000000000000002032b43fe5d1679add9000000000000000000010195a1ff2d4edfd1679000000000000000000080cad0ff96a44de8b3c80000000000000000004065687fcb5226eba6180000000000000000002032b43fe5a1123a2cf200000000000000000010195a1ff2c8b34a9137000000000000000000080cad0ff962445e8b3c80000000000000000004065687fca5226f459e40000000000000000002032b43fe1a9137a2cf200000000000000000010195a1efa9489bd1679,
0x97fe0a3dfb7fb7b35fd80000000000000000004bff046bdba3dfbe7ffc00000000000000000025ff8235edd1efdf2efe00000000000000000012ffc11af6e8f7ed6ec8000000000000000000097fe053b7f1bffe8b3c80000000000000000004bff029dbf8dfbf459e400000000000000000025ff814edfc6bdba3dfa00000000000000000012ffc0a44de35fdd1efd000000000000000000097fe05226f1af6e8f7e80000000000000000004bff029137855f747bf400000000000000000025ff81489bc2adba3dfa00000000000000000012ffc0a44de077ec6bdb000000000000000000097fe05226ee50928f7e80000000000000000004bff0291375c2051af6c00000000000000000025ff810ed7cffdfa2cf200000000000000000012ffc0836b68b3ce6bfb000000000000000000097fe04024347bf735fd800000000000000000048f70291378d7b747bf400000000000000000022f8788b34a1daf8c3b200000000000000000011226c5ff828f7ee6bfb000000000000000000087fcb5226f459e7f9a90000000000000000000435fd29137a2cf3fcd4800000000000000000021af805f0f20dbfa2cf200000000000000000010d794a44de8b3cff352000000000000000000082eaf0c380a76fe8b3c800000000000000000041707061c053b7f459e400000000000000000020a828bff0461d9a3ffa0000000000000000001054145ff8206fec61d9000000000000000000082a0a2ffc1007668f7e80000000000000000004150511fed2ffc11876400000000000000000020a8288ff0461d9a3dfa0000000000000000001054141b7b54edfd1679000000000000000000081dad2ffc11af6e8b3c800000000000000000040ed682a0a0c381459e4000000000000000000204480bff046bdba3dfa000000000000000000101b7e5ff8235edd1679000000000000000000080dbd2ffc11af6e8b3c8000000000000000000406de82a0a0c381459e40000000000000000002036b41505061c0a2cf200000000000000000010195b1af6e8b3ce913f,
0x4bff0291375d30d1af6e8f7e8000000000000020a838bff0291378c3b347bf400000000000001054145ff814083461d9a3dfa0000000000000080cad2ffc0ba61a35edf977f000000000000004065697fe05020d1af6e8b3c800000000000002032b48b30291375d30d1af6c0000000000000000002a76fdbff7cffdfa2cf200000000000000000015226f459e70656e6bfb0000000000000000000a91378d7b747bf7400f80000000000000000005489bb7feb9e6a5459e40000000000000000002a44dd8656b7feba2cf2000000000000000000143b5edffae7fefd167900000000000000000009fffe53b7f459e737ff80000000000000000004ffff20dbfa2cf39afec00000000000000000027cd49489bd1679cd7f600000000000000000012ffdaa76fe35edd1679]

def hashP4 : List Nat := [0x2312c4a04041000000000000000000600705500000000170000000000000000001f00000000000000000000000000006f0244c12000000781d8840006111c0000c00000160000000400,
0xd0000000000108250000c1240003c000006e148000f00000000020000000000000000001fc5a00000204330847114c83160001100006c0000000000000006c11804028000002f13c000004500043,
0x1dc0017000000000007a000000005b000351d0000002d17400000000002c0000000000000000000000064218000008800000000000004d0000000000000000000000000000000001a0e8001f40000000,
0x22000000ac0000000000000800000000000000003e00000000000180000000000000005400000000001ac0000000000682140000000000000ec0000000000000000017c0000000000000000000000,
0x27000000000019c00090620000000000000000000000011000002000000000000000e40000000000000000007400000650007200000000001b4000648700000000000b800000000f43400000,
0x370c0000005000051000180000009800000000000000075000000004000000000000004e0000000000000590000015c00000000001200000000000000000000000000000000000000000c80000000,
0x5000000000000000002000001a4000a0000000000013000790003800036000700a47c0c4000000002c0000073000000fc000000000000000000000005400000000006a000000000001c000000000000,
0x631f866000000000000000000001ec000005e0000000000000000000000000000000a800000000140000000000000780e0000020800158000000000000]

def dataP5 : List Nat := [0x4065682a0a22cf0a44de30ec800000000000002032b41505116715226f18764000000000000010195a0a8283fe029137a2cf20000000000000080cad054141c781489bd1679000000000000004065682a0a0dbdaa44de8b3c800000000000002032b4150506de05226f459e4000000000000010195a0a82835f029137a2cf20000000000000080cad054141af29489bd1679000000000000004065682a0a0d780a44de8b3c800000000000002032b41505068802ffc118764000000000000010195a0a82830ec29137a2cf20000000000000080cad0541418745489bd1679000000000000004065682a0a0c392a44de8b3c800000000000002032b41505061c85226f459e4000000000000010195a0a82830e051679f2efe0000000000000080cad05414187028b3cd6ec8000000000000004065682a0a0c380afcfe8b3c800000000000002032b41505061c05767f459e4000000000000010195a0a82830e029dbfa2cf20000000000000080cad0541418701489bd1679000000000000004065682a0a0c380a44dd74c3000000000000002032b4102c1be7e45456a44dc000000000000010195a081605f0f22a2b5226e0000000000000080cad040922f8791515a913700000000000000406568165817c3c8a8ad489b800000000000002032b4089017fe08d7b7459e4000000000000010195a044801505061c0a2cf20000000000000080cac3fffca44de8b3ce6bfb0000000000000040646a91376ffd73ff7e8b3c800000000000002009a406568be1e45456a44dc0000000000000100414032b4bff0461d9f2efe00000000000000801130195a5ff8235edd1679000000000000004008882a0a2ffc1187668f7e80000000000000200444065697fe08d7b7459e40000000000000100222032b41505061c0a2cf200000000000000801000195a0a82830e051679000000000000000000097fe05226f1af6e8f7e80000000000000000004065687fcb5226f459e40000000000000000002032b435fd29137a2cf200000000000000000010195a1af29489bd1679,
0x4065682a2b0c380a44de8b3c800000000000002032b415151be7e5226f18764000000000000010195a0a8a8bff0461d9f2efe0000000000000080cad05454459e1489bc61d9000000000000004065682a2a0c3b0a44de8b3c800000000000002032b41515061c05226f459e4000000000000010195a0a868bff0461d9f2efe0000000000000080cad0543445981489bc61d9000000000000004065682a1a0d7c0a44de8b3c800000000000002032b4150d061c05226f459e4000000000000010195a0a82cbff0461d9f2efe0000000000000080cad054165ff81489bc1659000000000000004065682a0b0ff80a44de8b3c800000000000002032b41505861c05226f459e4000000000000010195a0a82a30ece801ff2efe0000000000000080cad05415187668b3ce913f000000000000004065682a0a6ffd718767cbbf800000000000002032b4150529137a2cf3e78fc000000000000010195a0a828bff5461d9f2efe0000000000000080cad054145ff8335fdf977f000000000000004065682a0a2ffc11af6fcbbf800000000000002032b4150517fe08c3b3efdfc000000000000010195a0a828bff0461d9f3ffe0000000000000080cad054145ff8230ecf977f000000000000004065682a0a2ffc11876748bf800000000000002032b4150517fe08c3b345de4000000000000010195a0a828bff0460c8a2cf20000000000000080cad054145ff8200acf977f000000000000004065682a0a2ffc1005668b3c800000000000002032b4150517fe0802b318764000000000000010195a0a828bff039f37a2cf20000000000000080cad054145ff81cf137977f000000000000004065682a0a2ffc0e5dde30ec800000000000002032b4150517fe05226f05964000000000000010195a0a828b760461d9a2cf20000000000000080cad0541445d8230ecf977f000000000000004065682a0a22ec1187668b3c800000000000002032b41505117605226f18764000000000000010195a0a8288bb022a2b8c3b20000000000000080cad0541445d80bff0461d9,
0x4065686bfa5226f187668b3c800000000000002032b435fd22a2b5226f459e4000000000000010195a1afe8ffff29137a2cf20000000000000080cad0d7f45ff81489bd1679000000000000004065686bfa17c3ca44de8b3c800000000000002032b435f00be1e40267459e4000000000000010195a1af29489bc61d9a2cf20000000000000080cad0d7948a8ad489bd1679000000000000004065686bca2ffc0a44de8b3c800000000000002032b435e50be1e5226f459e4000000000000010195a1af01489bc6bdba2cf20000000000000080cad0c3b08a8ad489bdbe7f0000000000000040656861d81226c8a8ae8b3c800000000000002032b430e4a2a2b5226f6f9fc000000000000010195a18701489bd1679fabea0000000000000080cad0c3808a8ae8b3cdfede0000000000000040656861c045456a44decb3f800000000000002032b430e02012145457459e4000000000000010195a187005f9f22a2ba2cf20000000000000080cad0c3802fc7d1515d16790000000000000040656861c017e3c8a8ae8b3c800000000000002032b430e00be1ea2cf3dbbac000000000000010195a187005f0f22b2ba2cf20000000000000080cad0c3802f8791515e917f0000000000000040656861c017c3c8a8ae8bbc800000000000002032b430e00913645457459e4000000000000010195a18700488ba2a2ba2cf20000000000000080cad0c380244591515d16790000000000000040656861c0122282f87a8b3c800000000000002032b430e006bca5226f459e4000000000000010195a183005f0f22a2ba2cf20000000000000080cad07c3445981489bc61d9000000000000004065683e1a0c380a44de8b3c800000000000002032b41f05061c95226f459e4000000000000010195a0f82830e029137a2cf20000000000000080cad05d5e5ff8230ecf977f000000000000004065682eaf0c380a44de8b3c800000000000002032b4170717fe08c3b3e5dfc000000000000010195a0b83830e029137a2cf20000000000000080cad054565ff8230ecf977f,
0x406568be1e2ffc118766caaa000000000000002032b45f0f17fe04d7d7e5dfc000000000000010195a2f878bff026aab8c3b20000000000000080cad17c3c5ff811515eb17f00000000000000406568be1e2ffc08a8af4bbf800000000000002032b45f0f17fe045457a4dfc000000000000010195a2f878bff022a2bc06f60000000000000080cad17c3c5ff811515c975f00000000000000406568be1e2ffc08a8ae10ac800000000000002032b45f0f13f604545718764000000000000010195a2f8788ff022a2b8c3b20000000000000080cad17c3c45dc51515c61d900000000000000406568be1e22ec118766eaea000000000000002032b45f0f117604545718764000000000000010195a2f8788bb022a2b73c4c0000000000000080cad17c3c45d810115c61d900000000000000406568be1e22cd28448e30ec800000000000002032b45f0f116604567718764000000000000010195a2f8788b3022a2b8c1900000000000000080cad17c3c459811515b9f3700000000000000406568be1e22cc08448e30ec800000000000002032b44b0f117604545718764000000000000010195a244d8ffff51679cd7f60000000000000080cad1226c5ff828b3ce6bfb00000000000000406568913622cf08a8ae30ec800000000000002032b4488bb7feb9ffbf459e4000000000000010195a2445cbff051679cd7f60000000000000080cad122285ff827fefd167900000000000000406568901622ec08a8ae30ec800000000000002032b43fe5a91379ffbf459e4000000000000010195a1ff2d489bc61d9a2cf20000000000000080cad0ff96a44ddbff5d1679000000000000004065687fcb45456a44de8b3c800000000000002032b43fe597fe05226f459e4000000000000010195a1ff2c5f0f29137a2cf20000000000000080cad0ff802f8791515f977f000000000000004065687fc01222e8a8ae8b3c800000000000002032b436f022a2b5226f6f9fc000000000000010195a1b7805f0f22a2bf2efe0000000000000080cad0d7f4a44de8b3ce6bfb,
0x4065697fe0422473ff7e8b3c800000000000002032b4bff020121a2cf39afec000000000000010195a5ff80cbbf22a2b8c3b20000000000000080cad2dd808a8ae30ecdbe7f000000000000004065693e7a45456a44de30ec800000000000002032b48bb022a2b8c3b3d0784000000000000010195a45d811515c61d9b7cfe0000000000000080cad22ec08a8ae30eccffdf0000000000000040656917603fffc8a8ae30ec800000000000002032b48bb01bf7e4545718764000000000000010195a459e0ffff29137cd7f60000000000000080cad22cd2a44ddbff5cffdf0000000000000040656916605226f1af6e8b3c800000000000002032b48b3022a2b8c3b37fb78000000000000010195a459810090a2a2b8c3b20000000000000080cad1fffca44de8b3ce6bfb00000000000000406568ffdf5226edffae8b3c800000000000002032b47fef29137a2cf39afec000000000000010195a3ff79489bb7feba2cf20000000000000080cad1ffbc9afad489bd167900000000000000406568fe9e2ffc08a8ae30ec800000000000002032b45f5f917604545718764000000000000010195a2f9791515a9137a2cf20000000000000080cad17cbc8a8ad489bc61d900000000000000406568be1e6ddd7187668b3c800000000000002032b45f0f22a6b5226f459e4000000000000010195a2f8791535a91378c3b20000000000000080cad17c3c8a8ae8b3cf9f3f00000000000000406568be1e4545718767744f800000000000002032b45f0f22a2b72eefbc7fc000000000000010195a2f8791515b3f6b8c3b20000000000000080cad17c3c8a8ad8bb5c61d900000000000000406568be1e45456bc7dfcbbf800000000000002032b45f0f22a2b522ef459e4000000000000010195a2f8791515a91778c3b20000000000000080cad17c3c5ff828bbce6bfb00000000000000406568be1e2ffc1459e73575800000000000002032b45f0f17fe0a2cf38adec000000000000010195a2f878bff051679c06f60000000000000080cad17c3c5ff8230ece2b7b,
0x406569be7f45456a44de30ec800000000000002032b4df3f291378c3b375750000000000000010195a6f9f91515c61d9add900000000000000080cad37cfc8a8ad489bef1ff00000000000000406569be7e45456a44de30ec800000000000002032b4df3f22a2b5226ee7898000000000000010195a6f9dd1515a91378c3b20000000000000080cad32cec8a8ad489bc61d90000000000000040656994043fffca44de8b3c800000000000002032b4bffd29137a2cf39afec000000000000010195a5ffb5489bc6bdba2cf20000000000000080cad2ffd6a44de7fefd1679000000000000004065697fea5226f459e735fd800000000000002032b4bff5291379ffbf459e4000000000000010195a5ffa9489bc6bdba2cf20000000000000080cad2ffd48a8ae30ecf977f000000000000004065697fe0a2cf37fb7b35fd800000000000002032b4bff04ffdfa2cf3dbbac000000000000010195a5ff8235edd1679f2efe0000000000000080cad2ffc11af6e8b3cd6ec8000000000000004065697fe08c3b3e5dffeafa800000000000002032b4bff0461d98d7b7e5dfc000000000000010195a5ff814edfc6bdba2cf20000000000000080cad2ffc0a44de3fedd1679000000000000004065697fe05226f1bffe8b3c800000000000002032b4bff0291378dfbf459e4000000000000010195a5ff81489bc6bfba2cf20000000000000080cad2ffc0a44de35edd1efd000000000000004065697fe05226f1af6e8b3c800000000000002032b4bff02913787cb7459e4000000000000010195a5ff81489bc2a7ba2cf20000000000000080cad2ffc0a44de152dd1679000000000000004065697fe05226f0096635ed800000000000002032b4bff02913772849459e4000000000000010195a5ff81489bae9868d7b60000000000000080cad2ffc08a8ae35edf977f000000000000004065697fe045457187678bbc800000000000002032b4bff022a2b8c3b3c0584000000000000010195a5ff811515c61d9b2efe0000000000000080cad2ffc08a8ae30eccbf5f,
0x406de861c017c3c8a8ae8b3c800000000000002036f4150517fe08c3b3459e40000000000000101b5a187005f0f22a2ba2cf20000000000000080ced17c3c8a8ad489bd167900000000000000406768be1e45456a44de30ec800000000000002032b5bff5cffdfa2cf35bb20000000000000010195aa76fdbff5cffdfa2cf20000000000000080cad5226f459e70000e6bfb0000000000000040656a9137900293ff7e8b3c800000000000002032b5489bc6bdba2cf3a007c000000000000010195aa44ddfffbc6bdba2cf20000000000000080cad5226edffbe7fefd16790000000000000040656a91376ffd73fffe8b3c800000000000002032b5489bb7feb9ffbf459e4000000000000010195aa44ddbff5c7fdba2cf20000000000000080cad5226edffae35edd16790000000000000040656a91376ffd7059667fef800000000000002032b5489bb7fe39ffbf459e4000000000000010195aa44dd801037feba2cf20000000000000080cad5226eba619bff5cffdf0000000000000040656a7feb5226f3ff7e8b3c800000000000002032b535f5a91379ffbf459e4000000000000010195a8a8ae30ecdbe7fd227e0000000000000080cad45456a44de30ece41810000000000000040656a11236ffd73ff7e8b3c800000000000002032b4ffffa9137a2cf39afec000000000000010195a7fffa8b3cd6ec8cd7f60000000000000080cad3fffca76fe8b3ce6bfb00000000000000406569fffe5226f459e737ff800000000000002032b4ffff29137a2cf39afec000000000000010195a7fff9489bc6bfba2cf20000000000000080cad3fffca44de35edd167900000000000000406569fffe5226f009e735fd800000000000002032b4ffff291375d30d9afec000000000000010195a7fff935fda9137a2cf20000000000000080cad3fffc9afad489bd167900000000000000406569fffe40267459e735fd800000000000002032b4fffb29137a2cf39afec000000000000010195a6fbfd1515a91378c3b20000000000000080cad37dfc8a8ad489bc61d9,
0x4151517fe05226f187668f7e8000000000000020a868bff029137a3dfb9afec00000000000001054345ff81489bc61d9a3dfa0000000000000082a0b2ffc0a44de30ecd1efd0000000000000041505291378c3b347bf7400f8000000000000020a829489bb7feb8c3b347bf400000000000001054145ffb54edfc61d9a2cf20000000000000082a0a2ffd4a44de30ecd1efd000000000000004150517fe08c3b3e5dfff9a90000000000000020a828bff0461d9a3dfbe7ffc00000000000001054145ff8230ecd1efdf2efe0000000000000082a0a2ffc1187668f7ed6ec8000000000000004150517fe057e7f187668f7e8000000000000020a828bff02bb3f8c3b347bf400000000000001054145ff814edfc6dfda2cf20000000000000082a0a2ffc0a76fe30ecd1efd000000000000004150517fe05226f47bf735fd8000000000000020a828bff0291378d7b747bf400000000000001054145ff81489bc61d9a7dfe0000000000000082a0a2ffc0a44de30ecd1efd000000000000004150517fe05226f033f630ec8000000000000020a828bff029137801b347bf400000000000001054145ff81489bb9e26a3dfa0000000000000082a0a2ffc0a44dd7081461d9000000000000004150511eed5226f187668b3c8000000000000020a8288f7697fe05226f18764000000000000010541447b81489bc61d9a3dfa0000000000000082a0a0c380a44de8b3cff352000000000000004150502eaf2ffc118767cbbf800000000000002076b4bff022a2b9ffbf459e40000000000000103b5a2f879bff5c61d9a2cf20000000000000081dad17c3c5ff828b3ce6bfb0000000000000040ed68be1e22cc08a8ae30ec800000000000002076b430e00be1e45457459e40000000000000103b5a0a828bff0461d9a2cf2000000000000008112017c3c5ff828f7ee6bfb000000000000004089002a0a2ffc1187668f7e800000000000002036f4ffff22a2b8c3b3459e40000000000000101b7a2f878bff051679cd7f60000000000000080dbd17c3c459811515c61d9,
0x45f5f97fe05226f47bf735fd8000000000000022f8794edfb7fef8c3b3459e40000000000000117c3ca76fdbff5c6dfda2cf2000000000000008be1e5226f47bf735fde801f0000000000000045f0f21daf6ffd7187668b3c8000000000000022f878bff6a9dbfa2cf39afec0000000000000117c3c5ff828f7ed6ec8cd7f6000000000000008be1e2ffc0afcfe8f7ee6bfb0000000000000045f0f17fe05767f47bf735fd8000000000000022f878bff029dbfa2cf39bffc0000000000000117c3c5ff81489bd1efdcd7f6000000000000008be1e2ffc0a44de8f7ee2afb0000000000000045f0f17fe05226f1af6e8f7e8000000000000022f878bff02913781dfb9afec0000000000000117c3c5ff81489bae102cd7f6000000000000008be1e2ffc08acee30ecd1efd0000000000000045f0f17fe045457187668ffe8000000000000022f878bff022a2b81bfb459e40000000000000117c3c5ff811515c0dfd8c3b2000000000000008be1e2ffc08a8ae00ecd1efd0000000000000045f0f17fe043b5f187668b3c8000000000000022f878bff020dbfa2cf39afec0000000000000117c3c5ff810099d1efdcd7f6000000000000008be1e2ffc065011489bd1efd0000000000000045f0f11fed45457187668b3c8000000000000022f8788ff697fe045457187640000000000000117c3c47f811515c61d9a3dfa000000000000008be1e22ec08a8ae30ecff3520000000000000045f0f11760454568babe30ec8000000000000022f8788bb011fed45457187640000000000000117c3c459811757abb3f8c3b2000000000000008be1e22cc0832bd489bc61d9000000000000004489b17fe045457187668f7e80000000000000224058bff029137a3dfb9afec000000000000010dbda2f8791515a9dbfa2cf200000000000000861c017c3c8babd4edfd167900000000000000430e00be1e4195ea44de8b3c8000000000000020babcbff029dbf8c3b3459e40000000000000105c1c5ff814edfc61d9a2cf20000000000000082a2b2ffc0a44de30ecd1efd,
0x2032b430e00be1e23dc08a8ad489b80000000010195a187005f0b22a2b5226f459e400000000080cad0c380278191515a9137a2cf20000000004065682a0e2ffc0a44de30ecd16790000000002032b4150517fe05d30d18767cbbf80000000010195a0a828bff0281068c3b3459e400000000080cad0541445981489bae9868c3b20000000004065682a0a1202c5ff8230ecf977f0000000002032b4150506bc017c3ca44de8b3c8000000001018180a828bff0291378c3b347bf400000000080884054145ff81489bc61d9a2cf200000000000000a91376ffd73ff7e8b3cff3520000000000000051515a91378c3b3459e706568000000000000027fff9489bd1679cd7f7fcd48000000000000013fffc8babd4edfc61d9a2cf2000000000000009fffe45456a76fe36fed1679000000000000004ffff22a2b5226f033f630ec8000000000000027cd491515a91378c3b3459e40000000000000137cfc8a8ad489bc61d9fe6a40000000000000097fed45456a76fe7fefd1679000000000000004bff522a2b5226f187668f7e8000000000000025ff81489bd1efdcd7f7d0784000000000000012ffc0a44de8f7edbeffcd7f60000000000000097fe05226f47bf6df3fe6bfb000000000000004bff0291379ffbf47bf735fd8000000000000025ff81489bc6bdba2cf3fcd48000000000000012ffc0a44de35edd1679a3dfa0000000000000097fe05226f187668f7efd5f5000000000000004bff0291378c3b31af6e8f7e8000000000000025ff811757a9dbf9ffbf459e4000000000000012ffc08a8ae30ecd1efdbfdbc0000000000000097fe045456a44de79a951679000000000000004bff022a2b5226f1af6e8f7e8000000000000025ff811515a91378c3b34fbfc000000000000012ffc08a8ad489bb0cada2cf20000000000000097fe041b5a8a8ae30ecd1679000000000000004bff020caf5226f3ff7e8b3c8000000000000025ff810090a2a2b8c3b347bf4000000000000012ffc07fff9489bd1efdcd7f6000000000000008bf1f2ffc08a8ae30ecd1efd,
0x45f0f17fe04545ea44de30ecd1efd00000000022f878bff022a2b5226f187668776800000000117c3c5ff811515a81068c3b347bf400000000082e0e2ffc08a8ad489bc61d9a3dfa0000000004150517fe05226eba61a30ecd1efd0000000002032b4bff0291375d30d1af6e8b3c80000000010195a3ff78bff026beb5226f459e400000000080cad17c3c5ff811515c61d9f26ee000000000406568be1e23fc08a8ad489bc61d90000000002032b435e50be1e2ffc0a44de8b3c80000000010195a1af005f0f22a2b5226f459e400000000080cad0c3802f8791511a9137a2cf200000000040656861c017c3c82889489bd1679]

def hashP5 : List Nat := [0x153000000000000000000000000000000428d6030380000009c00124000000000162000d80019555000000005941c00000368000015c2a4000006a658003d400000000008600000000000000000000,
0xa4841546100000000000000043968450aa1f0243400000000164000000000000000001494a000af26c000012f30c820f0655d8ec1e80e470d91dc3b040005040000069420003811622c004d00000157,
0x260000000000136000000008f5806e0794705880001940000059c892c8002e93f2e4810000000000238c15f00019c00460e402d1d00043000001e0000000020c00000000000052445,
0xca001992d070000000014e00800001800013c6040033c000004b00000414bd0000000000000000002c0016c0003528c000000000000000000015f1351f0880064400000d100000000000000000000,
0x4986f510000000000000000005bced00000178000007f13c0025000000000000000000000000019d000005f57b000000008d0009a56c00000000010254000000000000000000,
0x104370ce24cf400123000000000000062000000000000000000390002b00000000df00000000000000000000000002b0000000000000278a600000000004042a00000001000019c5fd2432c1804400,
0x62c00000000000000000000004cc001416103c00000003840000000000dd2d8040d041034000000000000000bc1f8001b163001374184e0e856001482a000000000017065c0014cf7001554480000000,
0x42cfb3bcbf424f80d826000005d000000370000000087000004440000000000bb494005640000000000e82dca200000000001ed8e00189050731904000000660f22e18d0000000013000ea3350700000,
0x4400a354e71acdb00000000000000000000000000006800000000920000029c6d000000fd5d000000000045c00000b0000c72f80000000000280000043c000016a00000000004c0b505400535034c522,
0x50cf600000000a4180005c51a064d411000000a1508cc0007545400000090cc000000000000001772212e2300000058000e20b80000000000000480000000001390008a000004e09c00000500665d4c8,
0xb1318004c8000005d00000000006296d514e6084000018400000000001d0000f400000000019a00000000000018f47800560c24f590000001f43200000001730012c001722b8e916c07,
0x4e879578000005f00000000000000031400000005e000001863fc00000003e8002940000000000d2000000000000179000005ac420000000000000001444a000003240000000000003f00048000,
0x11800000001c4000000052c9000000274000000000000000000740161c000009f0000000000018005994f00000120f9000000000038c472b4910f8ab0000000000000000005a00000000000000034c1a,
0xb53e00d350000000000000000013b46529000003f8f0621132545c06d46000004b49949c0046c25000004ad8c0200000000000000000048485000000154c000000000060800000005f8000000000000,
0x3ac00000000000064c30130000000000000000000010d3947205d0c000000016e000000000000000000000015600000000f325c0000000000005a592548de0bc000000060c1f000000000008c000012a,
0x1d97a00000001514a18500057568ee00020000000000000000000fd3100035ca00000000000000001500000000000000000066c002cc000000000000000f100031000000000000000590c02580000063]

def dataP6 : List Nat := [0x2032b4150517fe05226f001668b3c80000000010195a0a828bff029137800b31876400000000080cad054145ff81489bb9e26a2cf20000000004065682a0a2ffc0a44dd74c3461d90000000002032b4150517fe04545718767cbbf80000000010195a0a8288b30291378c3b3459e400000000080cad0541445980bff0291378c3b20000000004065682a0a17c3c5ff8230ecf977f0000000002032b415050be1e22cc0a44de30ec80000000010195a0a82830e0291378c3b3459e400000000080cad05414187011515a9137a2cf20000000004065682a0a0c3805ff81489bd16790000000002032b41505061c017c3ca44de8b3c80000000010195a04480bff022a2b9ffbf459e400000000080cad022405ff811515c61d9b7cfe000000000406568112017c3cdffae30ecd16790000000002032b408900be1e2ffc1459e735fd80000000010195a044805f0f11660454571876400000000080cad02240187005f0f22a2ba2cf20000000004065681120054145ff8230ecd16790000000002032b0ffff22a2b5226f187668b3c80000000010191a5ff811515a91379ffbf459e40000000008011117c3c5ff811515c61d9a3dfa0000000004008880cad3fffc8a8ae30ecd167900000000020044406568be1e2ffc1459e735fd800000000100222032b45f0f116604545718764000000000801110195a187005f0f22a2ba2cf20000000004008880cad054145ff8230ecd16790000000002004000656861c017c3c8a8ae8b3c800000000100080032b45f0f22a2b5226f459e4000000000800400195a2f8791515a91378c3b2000000000000008be1e2ffc0a44de8f7ee6bfb000000000000004150517fe05226f187668f7e800000000000002032b5489bb7feb9ffbf459e4000000000000010195a7fff9489bd1679cd7f60000000000000080cad37cfc8a8ad489bc61d9000000000000004065697fe05226f1af6e8b3c800000000000002032b45f0f117604545718764000000000000010195a0a828bff0461d9f2efe0000000000000080cad0541418701489bd1679,
0x2032b430e00be1e45456a44de002c80000000010195a187005f0f22a2b5226eba61800000000080cad0c3802f8790011a9137a2cf200000000040656861c017c3c5ff811515f977f0000000002032b430e00901645456a44de8b3c80000000010195a0f868bff0291378c3b3459e400000000080cad07c14a44ddbff5c61d9a2cf20000000004065683e0a2ffc0a44de30ecd16790000000002032b4175797fe05226f187668b3c80000000010195a0b838bff0291378c3b3459e400000000080cad054565ff81489bc61d9b7cfe0000000004065682a2b2ffc0a44de30ecd16790000000002032b415151fffe5226f187668b3c80000000010195a0a8a8bff0291378c3b3459e400000000080cad054345ff81489bd1679cd7f60000000004065682a1a2ffc0a44de30ecd16790000000002032b4150597fe05226f3ff7e8b3c80000000010195a0a82cbff0291378c3b3459e400000000080cad05414a44de30ecd1679d003e0000000004065682a0a5226efffde30ecd16790000000002032b41505291376ffd7187668b3c80000000010195a0a828ffff291378c3b3459e400000000080cad054145ffb5489bc61d9a2cf20000000004065682a0a2ffd4a44de30ecd16790000000002032b4150517fe08c3b3459e7cbbf80000000010195a0a828bff0461d9a2cf35bb2000000000080cad054145ff815f9fc61d9a2cf20000000004065682a0a2ffc0aecfe30ecd16790000000002032b4150517fe053b7f187668b3c80000000010195a0a828bff029137a2cf3bc7fc00000000080cad054145ff81489bd1679cd7f60000000004065682a0a2ffc0a44de7fefd16790000000002032b4150517fe05226f1b7f68b3c80000000010195a0a828bff0291378d7b7459e400000000080cad054145ff81489bc61d9f2efe0000000004065682a0a2ffc0a44de30ecf3e7b0000000002032b4150517fe05226f18766df3f80000000010195a0a828bff0291378c3b34f9ec00000000080cad054145ff81489bc61d9a3dfa0000000004065682a0a2ffc0a44de30ecd1679,
0x2032b4488b97fe0454573ff7e8b3c80000000010195a2445cbff022a2b8c3b3459e400000000080cad122282f878bff0461d9a2cf200000000040656890162ffc0a44de8b3ce6bfb0000000002032b4480b17fe04545718767cbbf80000000010195a240588b3022a2b5226f1876400000000080cad0ff808a8ad489bcffdfa2cf20000000004065687fc017c3c8a8ad489bd16790000000002032b438f00be1e45456a44de8b3c80000000010195a1b7b45f0f22a2b5226f459e400000000080cad0dbc02f8791515a9137a2cf20000000004065686be017c3ca44de8b3ce6bfb0000000002032b435f00be1e45456a44de8b3c80000000010195a1a2005f0f17fe0454571876400000000080cad0c3b07fff91515a9137a2cf200000000040656861d817c3c8a8ad489bd16790000000002032b430e88be1e45456a44de8b3c80000000010195a187245f0f291376ffd7459e400000000080cad0c3922f8791515a9137a2cf200000000040656861c045456a44de8b3cf41e10000000002032b430e022a2b5226f459e6df3f80000000010195a187011515a91379ffbf459e400000000080cad0c3808a8ad489bc61d9b7cfe00000000040656861c03fffc8a8ad489bd16790000000002032b430e017fe045456a44dedf3f80000000010195a187007fef22a2b5226f459e400000000080cad0c3802fafd1515a9137a2cf200000000040656861c017c3ca44de8b3cf3e7b0000000002032b430e00be1e5226f459e735fd80000000010195a187005f0f29137a2cf37575000000000080cad0c3802f879489bb7feba2cf200000000040656861c017c3c9afad489bd16790000000002032b430e00be1e45d5ea44de8b3c80000000010195a187005f0f22a2ba2cf3e5dfc00000000080cad0c3802f8791515d1679add9000000000040656861c017c3c8a8ad5f9fd16790000000002032b430e00be1e45456aecfe8b3c80000000010195a187005f0f22a2b53b7f459e400000000080cad0c3802f8791515a9137f2efe00000000040656861c017c3c8a8ad489bd1679,
0x2032b45f0f17fe045456e5dde30ec80000000010195a2f878bff022a2b5226f0816400000000080cad17c3c5ff811515a913782cb2000000000406568be1e2ffc08a8ad489bc02790000000002032b45f0f17fe042247187668b3c80000000010195a2f878bff02022b8c3b3e5dfc00000000080cad17c3c5ff810099d1679cd7f6000000000406568be1e2ffc065011489bd16790000000002032b45f0f16ec045457187668b3c80000000010195a2f8789f3022a2b5226f1876400000000080cad17c3c47bb51515a91378c3b2000000000406568be1e23dc08a8ad489bc61d90000000002032b45f0f117604545718767cbbf80000000010195a2f8788bb022a2b8c3b3459e400000000080cad17c3c45d811515a91378c3b2000000000406568be1e22ec05ff811515c61d90000000002032b45f0f1167845456a44de30ec80000000010195a2f8788b38a2a2b5226f1876400000000080cad17c3c459a5489bb7feb8c3b2000000000406568be1e22cd28a8ad489bc61d90000000002032b45f0f116605226f187679f3d80000000010195a2f8788b30291378c3b39afec00000000080cad17c3c45981489bc61d9baba8000000000406568be1e22cc0a44ddbff5c61d90000000002032b45f0f116605226ecf9ae30ec80000000010195a2f8788b3022eaf5226f1876400000000080cad17c3c459811515c61d9add90000000000406568be1e22cc08a8adcbbbc61d90000000002032b45f0f1166045456afcfe30ec80000000010195a2f8788b3022a2b5767f1876400000000080cad17c3c459811515a9dbf8c3b2000000000406568be1e22cc08a8ad489bef1ff0000000002032b45f0f1166045456a44de30ec80000000010195a2f8788b3022a2b5226f0016400000000080cad17c3c459811515a913773c4c000000000406568be1e22cc08008d489bc61d90000000002032b45f0f0ffde45456a44de8b3c80000000010195a25878bff022a2b8c3b3e5dfc00000000080cad1226c7fff91515c61d9a2cf200000000040656891362ffc08a8ae30ecd1679,
0x2032b45f0f1be7e45456a44de30ec80000000010195a2f878bff6a9137a2cf39afec00000000080cad17c3c5ffa9489bc61d9a2cf2000000000406568be1e2ffc1459e735fdf977f0000000002032b45f0f17fe0a2cf35bb2335fd80000000010195a2f878bff0461d9cd7f7e5dfc00000000080cad17c3c5ff8230ecdd5d4f2efe000000000406568be1e2ffc1187668b3cf6eeb0000000002032b45f0f17fe057e7f459e735fd80000000010195a2f878bff02bb3fa2cf39afec00000000080cad17c3c5ff814edfd1679cd7f6000000000406568be1e2ffc0a44de8f7ee6bfb0000000002032b45f0f17fe05226f459e737ff80000000010195a2f878bff029137a2cf39afec00000000080cad17c3c5ff81489bd1679cc3f6000000000406568be1e2ffc0a44de8b3ce2a7b0000000002032b45f0f17fe05226f1af6e8b3c80000000010195a2f878bff0291378c3b3c59ec00000000080cad17c3c5ff81489bc61d9c54f6000000000406568be1e2ffc0a44de013ce6bfb0000000002032b45f0f17fe05226eba61b35fd80000000010195a2f878bff026beb5226f459e400000000080cad17c3c5ff811757c61d9f2efe000000000406568be1e2ffc08acee30ecd16790000000002032b45f0f17fe045457bc7ffcbbf80000000010195a2f878bff022a2bcd7f7e5dfc00000000080cad17c3c5ff811515d1679d22fe000000000406568be1e2ffc08a8ae7feff977f0000000002032b45f0f17fe0454571b7f7cbbf80000000010195a2f878bff022a2b8c3b3efdfc00000000080cad17c3c5ff811515c61d9f3ffe000000000406568be1e2ffc08a8ae30ecf977f0000000002032b45f0f17fe0454571876748bf80000000010195a2f878bff022a2b8c3b345de400000000080cad17c3c5ff811515c60c8a2cf2000000000406568be1e2ffc08a8ae00acf977f0000000002032b45f0f17fe045457005668b3c80000000010195a2f878bff022a2b802b31876400000000080cad17c3c5ff811515b9f37a2cf2000000000406568be1e2ffc08a8adcf137977f,
0x2032b4bff01be7e45456a44de30ec80000000010195a4f9811515a91378c3b36f9fc00000000080cad22cf07fff91515a91378c3b2000000000406569166045456a44de30ecf41e10000000002032b48b3022a2b5226f18766df3f80000000010195a45980df3f22a2b5226f1876400000000080cad22cc05ff811515a91379ffbe000000000406568ffde45456a44de30ecd16790000000002032b47fef17fe045456a44de8b3c80000000010195a2fcf8bff022a2b8c3b3459e400000000080cad17e3e5ff811515c61d9a2cf2000000000406568bebf5226edffae30ecd16790000000002032b45f5f97fe05226f459e735fd80000000010195a2fafcbff022a2b8c3b3e5dfc00000000080cad17d7e459811515a91378c3b2000000000406568be1e6ffd7187668b3cd6ec80000000002032b45f0f29dbf6ffd7187668b3c80000000010195a2f879489bd1679cd7f7a007c00000000080cad17c3ca44de30ecc8014a2cf2000000000406568be1e5226edffbe30ecd16790000000002032b45f0f291376ffd73ff7e8b3c80000000010195a2f879489bb7feb8dbfb459e400000000080cad17c3ca44ddbff5c61d9a2cf2000000000406568be1e5226edffadcf13516790000000002032b45f0f291376ffc7187668b3c80000000010195a2f879489bb3e6b8c3b3459e400000000080cad17c3ca44dd74c337feb8c3b2000000000406568be1e4d7d6a44de30ecd16790000000002032b45f0f22a2b8c3b3a007fcbbf80000000010195a2f8791515c61d9a2cf3a44fc00000000080cad17c3c8a8adcbbbc61d9a2cf2000000000406568be1e45456dffae30ecf977f0000000002032b45f0f22a2b5226f459e7cf1f80000000010195a2f8791515a91378c3b3ba67c00000000080cad17c3c8a8ad489bb97778c3b2000000000406568be1e45456a44dd9f35c61d90000000002032b45f0f22a2b5226ebc7de8b3c80000000010195a2f8791515a6beb5226f459e400000000080cad17c3c8448dbff5c61d9a2cf2000000000406568be1e3fffca44de8b3ce6bfb,
0x2032b4bff029137a2cf36f9ff35fd80000000010195a5ff81489bcffdfa2cf3cf9ec00000000080cad2ffc0a44de7fefd1679cd7f60000000004065697fe05226f3ff7e8b3cdd5d40000000002032b4bff0291378c3b36f9feeaea00000000010195a5ff81489bc61d9a2cf3f57d400000000080cad2ffc0a44de30ecc6bdba2cf20000000004065697fe05226edffae7fefd16790000000002032b4bff022eaf5226f3ff7e8b3c80000000010195a5ff811515cffdfa2cf35bb2000000000080cad2ffc08a8ae30ecf41e1f2efe0000000004065697fe04545718766df3ff977f0000000002032b4bff022a2b8c3b35bb22df3f80000000010195a5ff811515c61d9a2cf37fb7800000000080cad2ffc08a8ae30eccffdff2efe0000000004065697fe045456afcfe7fefd16790000000002032b4bff022a2b5767f3ff7e8b3c80000000010195a5ff811515a9dbf9ffbf459e400000000080cad2ffc08a8ad489bdbe7fde3fe0000000004065697fe045456a44de7fffd16790000000002032b4bff022a2b5226f3ff7e8b3c80000000010195a5ff811515a91379e3bf459e400000000080cad2ffc08a8ad489bcbe5fa2cf20000000004065697fe045456a44de36fedbe7f0000000002032b4bff022a2b5226f1af6e8b3c80000000010195a5ff811515a91378c3b36fbfc00000000080cad2ffc08a8ad489bc61d9b7cfe0000000004065697fe045456a44de30ecd967f0000000002032b4bff022a2b5226f187669f3d80000000010195a5ff811515a91378c3b32f97c00000000080cad2ffc08a8ad489bc2059b7cfe0000000004065697fe045456a44de0b2ccffdf0000000002032b4bff022a2b5226ee789adf3f80000000010195a5ff811515a913760041459e400000000080cad2ffc08a8ad489bae9869ffbe0000000004065697fe04545690601489bc61d90000000002032b4bff02012145457187668b3c80000000010195a5ff810011a91379ffbf459e400000000080cad2ffc07fff9489bd1679cd7f60000000004065697fe03fffc8a8ae30ecf977f,
0x20babcbff022a2b5226f187668b3c8000000001054145ff81489bc61d9a2cf3fcd4800000000082a0a2ffc0a44de30ecd1679a3dfa0000000004150517fe045456a44de30ecd1efd00000000020a8285f0f17fe05226f187668f7e8000000001054140babcbff0291378c3b3459e400000000081dad17c3c5ff811515c61d9a2cf2000000000408900be1e2ffc08a8ae30ecd1efd0000000002036f45f0f17fe045457187668b3c80000000010195aa44ddbff5c61d9a2cf3d078400000000080cad5226edffae30eccffdfa2cf200000000040656a2a2b5226f3ff7e8b3ce801f0000000002032b51515a91378c3b36f9ff400f80000000010195a8a8ad489bc61d9a2cf38000400000000080cad45456a44ddfffbc61d9b7cfe00000000040656a2a2b5226edffae7fefd16790000000002032b51515a91376ffd718766df3f80000000010195a7fffd1515a91378c3b3459e400000000080cad3fffca44de30ecd1679cd7f6000000000406569fffe5226f187668b3cdd5d40000000002032b4ffff22eaf5226f187668b3c80000000010195a7fff91515c61d9a2cf35bb2000000000080cad3fffc8a8ad5f9fc61d9a2cf2000000000406569fffe45456aecfe30ecd16790000000002032b4ffff22a2b53b7f187668b3c80000000010195a7fff91515a9137a2cf39afec00000000080cad3fffc8a8ad489bc6dfda2cf2000000000406569fffe45456a44de30ecf3e7b0000000002032b4ffff22a2b5226f18766df3f80000000010195a7fff91515a91378c3b347bf400000000080cad3fffc8a8ad489bc61d9a2cf2000000000406569fffe45456a44de002cc61d90000000002032b4ffff22a2b5226ee789a8b3c80000000010195a7fff91515a91375d30d1876400000000080cad3ffec8a8ad489bc61d9a2cf2000000000406569be7e45456a44de30ecd16790000000002032b4bff6a2a2b5226f3ff7e8b3c80000000010195a5ffb51515a91378c3b36f9fc00000000080cad2ffd48a8ad489bc61d9a2cf20000000004065697fe05226f459e735fdf41e1,
0x25ff811515a2eaf5226f18766df3f80000000012ffc07fff91515a91378c3b347bf40000000008bebf2ffda8a8ad489bc61d9a2cf200000000045f5f97fe045456a44de30ecd1efd00000000022f879489bb7feb8c3b3459e7f9a9000000000117c3c8a8ad489bc61d9a3dfba007c0000000008be1e45456a44ddbff5c61d9a3dfa00000000045f0f17fed45456a76fe30ecd167900000000022f878bff029137a2cf39afeff9a9000000000117c3c5ff81489bd1679a3dfb9afec0000000008be1e2ffc0a44de30ecd1efdcd7f600000000045f0f17fe05226f187668f7edd5d400000000022f878bff022eaf5767f187668b3c800000000117c3c5ff811757a9dbf8c3b3459e40000000008be1e2ffc08a8ae30ecf977ffe6a400000000045f0f17fe045457187668f7ef9fff00000000022f878bff022a2b8c3b347bf7cbbf800000000117c3c5ff811515c61d9a3dfb5bb200000000008be1e2ffc08a8ad5f9fc61d9a3dfa00000000045f0f17fe045456aecfe30ecd1efd00000000022f878bff022a2b53b7f1b7f68b3c800000000117c3c5ff811515a9dbf8c3b347bf40000000008be1e2ffc08a8ad489bd1efdcd7f600000000045f0f17fe045456a44de30ecf3eff00000000022f878bff022a2b5226f187668f7e800000000117c3c5ff811515a9137819fb459e40000000008be1e2ffc08a8ad489bc0cfd8c3b200000000045f0f17fe045456a44de006cd1efd00000000022f878bff022a2b5226ee789a8f7e800000000117c3c5ff811515a91375c205187640000000008be1e2ffc08a8ad1757c61d9f2efe00000000045f0f17fe04195ea44de30ecd167900000000022f8788f76a2a2b5226f187668b3c800000000117c3c47bb4bff022a2b5226f187640000000008be1e23dc08a8ad489bc61d9a3dfa00000000045f0f1166045456a44de30ecff35200000000022f8788b3022a2b45d5ea44de30ec800000000117c3c459808f76a2a2b5226f18764000000000890162ffc08a8ad489bc61d9a3dfa000000000430e00be1e45456a44de8b3cff352,
0x10195a187245f0f17fe045456a44de8b3c8000080cad0c3803ff78bff022a2b5226f459e4000040656861c017c3c8a8ad489bbfff7a2cf200002032b430e00be1e45456a44ddcf1351679000010195a187005f0f17fe04d7d6a44de8b3c8000080cad0c3802f878bff022a2b5226fe5dfc000040656861c017c3c5ff811515a9137a3dfa00002032b430e00be1e2ffc08a8ad489bd1679000010195a187005f0f116602ffc08a8ad489b8000080cad07c00187005f0f22a2b5226f459e400004065682e0e2ffc08a8ad489bc61d9a2cf200002032b415158be1e2ffc0a44de30ecd1679000010195a0a8a85f0f17fe05226f187668b3c8000080cad05440187005f0f22a2b5226f459e400004065682a0b17c3c5ff81489bc61d9a2cf200002032b4150517fe05226f187668b3cdd5d4000010195a0a828bff0291375d30d187668b3c8000080cad054142f878bff0291378d7b7459e400004065682a0a17c3c5ff81489bc61d9f2efe00002032b415050be1e2ffc0a44de30ecd1efd000010195a0a8285f0f17fe05226f187668b3c8000080cad054142f8788b3017fe05226f1876400004065682a0a1202c5ff81489bc61d9a2cf200002032b41505061c017c3c5ff81489bd167900001019582f878bff022a2b5226f187668b3c8000080ca517c3c5ff811515a91378c3b3459e40000406468be1e2ffc08a8ad489bc61d9a2cf200002030305f0f17fe045456a44de30ecd1efd0000101818032b4150517fe05226f187668b3c800008088417c3c5ff811515a91378c3b3459e40000400128be1e2ffc08a8ad489bc61d9a3dfa0000000004ffff22a2b5226f187668b3cff35200000000027fff91515a91378c3b3459e68f7e80000000013fffc8a8ad1757a91378c3b3459e400000000097fe045456a44de7fefd1679fe6a40000000004bff022a2b5226f18766df3fff35200000000025ff811515a91378c3b347bf7a0f080000000012ffc08a8ad489bc61d9a3dfb6fbfc00000000097fe045456a44de30ecd1efdb7cfe0000000004bff022a2b5226f187667fefd1efd,
0x10195a2f878bff022a2b5226f18767cbbf8000080cad17c3c5ff811515a91378c3b3e59fc0000406568be1e2ffc08a8ad489bc61d9e2cf600002032b45f0f17fe045456a44de30ecd967f000010195a2f878bff022a2b5226f187668f7e8000080cad17c3c5ff811515a91378c3b347be40000406568be1e2ffc08a8ad489bc61d9a3cfa00002032b45f0f17fe045456a44de30ecd1e79000010195a2f878bff022a2b5226f187668bbc8000080cad17c3c5ff811515a91378c3b345be40000406568be1e2ffc08a8ad489bc61d9a2cfa00002032b45f0f17fe045456a44de30ecd1679000010195a2f878bff022a2b5226f1876689280000080cad17c3c5ff811515a91378c3b3419200000406568be1e2ffc08a8ad489bc41d0a2cf200002032b45f0f17fe045456a44de20e0d1679000010195a2f878bff022a2b5226f0596630ec8000080cad17c3c5ff811515a9137804f3187640000406568be1e2ffc08a8ad489bb97778c3b200002032b45f0f17fe045456a041a30ecd1679000010195a2f878bff022a235226f187668b3c8000080cad17c3c5ff810511291378c3b3459e40000406568be1e23dda5ff811515a91378c3b200002032b45f0f11ee02ffc08a8ad489bc61d9000010195a2f8788bb017fe045456a44de30ec8000080cad17c3c459e0bff022a2b5226f187640000406568be1e22ce25ff811515a91378c3b200002032b45f0f116692ffc08a8ad489bc61d9000010195a2f8788b3022a2b5226eba61a30ec8000080cad17c3c45980bff022a2b5226f187640000406568be162ffc08a8ad489bc61d9a2cf200002032b45d0f17fe045456a44de30ecd1679000010195a27818bff022a2b5226f187668b3c8000080cad1226c2f878bff022a2b8c3b3459e40000406568911717c3c5ff811515c61d9a2cf200002032b4480b0be1e2ffc08a8ae30ecf977f000010195a1ff005f0f22a2b5226f187668b3c8000080cad0d7c02f8791515a91378c3b3459e4000040656861d817c3c5ff811515a9137a2cf200002032b430e88be1e2ffc08a8ad489bd1679,
0x45f0f17fe045456a44dd74c3461d9a3dfa000022f878bff022a2b45d5ea44de30ecd1efd0000117c3c5ff810657a2a2b5226f187668b3c8000080ead17c3c5ff811515a91378c3b3459e400004065697fe045456a44de30ecd1679bffbc00002032b4bff022a2b5226f187668b3cdfede000010195a3ff78bff022a2b5226f187668b3c8000080cad17c3c8a8ad489bbffe68c3b3459e40000406568be1e2ffc0a44de30ecd1679ed7d600002032b45f0f17fe04d7d6a44de30ecd1679000010195a2f878bff022aab5226f187668b3c8000080cad17c3c5ff811517a91378c3b3459e40000406568be1e2ffc08a8ad74c3461d9f2efe00002032b45f0f17fe045456a44de8b3cee9df000010195a2f878bff022a2b5226f459e770ef8000080cad17c3c5ff811515a91378d7b7459e40000406568be1e2ffc08a8ad489bc61d9f3ffe00002032b45f0f17fe045456a44de30ecf9e7f]

def hashP6 : List Nat := [0x31000000007246c1ac0000000000003e0000000000000000000000058c000001600000000391ec000000000000184ae29070000001e40000000001a6000c55e51a000006f8001c800000000000016d97,
0x2c003bc004b4370000007c000000050400000006d860000000011f0000004000000e42480048000128aa1fd3000000000a00000058805000770008a1b800000912003c00000000000011711c2e448f5,
0x52c004f400000005b0000005e000990000000000000003fdae001a22d4000001b568734c5855643d438cd00000560334900000000369bc000005295b2d00000000348000000000127000006480004400,
0x389183d02a001c7338a240c004d8000d4850003e70c1d00000000000001c220001a14e4ac00530006fd2833c0000000000cc001c50340000000510000000000000000000000000000001a10ed7f00000,
0x2c800000000012c000384fd09000e55f40000000001c100000000002b4005f80000000158c90a18904c000000021c2900138550005d000000000011c3e4000000000000259650010f0009364c00001b3,
0x1086458a00c00000006017c2fc0038caf00000001455d4003d802000000000000000000e05000000000000000008f000000004d4851b0000000000540000009e1e0450880059c00001260000037d5e,
0x2b1b5478006f5026e1052a067000003c0000000000134000006d10c0000012000000fe36d37000f20000014c00001220000066d29598940b4000000000000000004f00000000378000000000000,
0x1d6100006001a00015c00000000004f8001499a00000000ee0009d1c4006e48e0000017000000005449a0005f631494940062da8000a516000000000000000000000761307c00000454006b40063923,
0x14400000b372800000000000000000000000bc0057c0000000001076b000001481a8006ac0000000000fd000bb00000000d1000000c0006a5bb0000037063000006e99d5c97642cd800557188550018f,
0x3a400000000016e50d3a44d1113c04028000000000000001992e535000000000000000000000000051c7454cbe2f500000980004060c8b4742c000002dc002a4005ecf10600c00000000000015653c00,
0xea0000000000000000540000000000eb3183f124dd57400000005080025c006200000000164000000071069000000000000000650000000060850000205c089404c229c360019561814,
0x104024000000035400001b16a82b000005cc00000000002145800000000019e1f8240000027c00000000017839cd300000000000e80f174003b4003f0000006f000d012d6f2187d0000e70000,
0x1641d400000003999f0c40000000440bc000a35499c00000068001088c000004e482001321180032c2309c004a8000000000146000830c8004b8006dc005c4000016000000210003a0003dd6d00000,
0x38400000d70004100000001906941e00000000000009000000000003e9060200000000000002c00000000138004500000000001b2235a41b40000187254b65e80015c0030c005a1af00000,
0x328000000000000000004bc000000000000320650d00011000634002e8005350d0000000155270000000000000190006c1a30005400000300430013b09800350000013300000000a6000003b00000000,
0x3ec9b7099861000721c62e017428000000035800364b106412168c12ac00000000000020425000000000031c000000000000000000016b000f3001a75a800000a160466001690000000196001771e919]

def dataP7 : List Nat := [0x10195a2f878bff0291376ffd7187668b3c8000080cad17c3c5ff811757a91378c3b3459e40000406568be1e2ffc08a8ae30ecd1679f2efe00002032b45f0f17fe045457187668b3cd6ec8000010195a2f878bff022a2b57e7f187668b3c8000080cad17c3c5ff811515abb3f8c3b3459e40000406568be1e2ffc08a8ad4edfc61d9a2cf200002032b45f0f17fe045456a44de8b3cef1ff000010195a2f878bff022a2b5226f459e735fd8000080cad17c3c5ff811515a91379ffbf459e40000406568be1e2ffc08a8ad489bc6dfda2cf200002032b45f0f17fe045456a44de30ecf977f000010195a2f878bff022a2b5226f187679f3d8000080cad17c3c5ff811515a91378c3b36f9fc0000406568be1e2ffc08a8ad489bc61d9a3dfa00002032b45f0f17fe045456a44de30ecd1679000010195a2f878bff022a2b5226f001668b3c8000080cad17c3c5ff811515a9137800b3187640000406568be1e2ffc08a8ad489bb9e26a2cf200002032b45f0f17fe045456a44dd74c3461d9000010195a2f878bff0200235226f187668b3c8000080cad17c3c459811515a91378c3b3459e40000406568be1e22cc05ff811515a91378c3b200002032b4480b17fe045456a44de30ecd1679000010195a187005f0f22a2b5226f187668b3c8000080cad0c3802f878bff022a2b5226f459e400004065682a0a2ffc08a8ad489bc61d9a2cf200002032b415050be1e2ffc0a44de30ecd1679000010195a044805f0f17fe045457187668b3c80000801110195a2f878bff022a2b8c3b3459e40000000008be1e2ffc08a8ad489bc61d9a3dfa000000000406569fffe45456a44de30ecd16790000000002032b4bff022a2b5226f3ff7e8b3c80000000010195a5ff811515a91378c3b36f9fc00000000080cad17c3ca44ddbff5c61d9a2cf2000000000406568be1e2ffc0a44de8b3ce6bfb0000000002032b45f0f17fe04545718767cbbf80000000010195a2f8788b3022a2b5226f1876400000000080cad0c3802f8791515a9137a2cf20000000004065682a0a2ffc0a44de30ecd1679,
0x80cad17c3c5ff811515a2eaf5226f187668b3cc06568be1e2ffc08008d1515a91378c3b3459e6032b45f0f17fe03fffc8a8ad489bc61d9a2cf30195a2f878bff017fed45456a44de30ecd167980cad17c3c45980bff022a2b5226f187668b3cc06568be1e17d7e5ff811515a91378c3b3459e6032b4480b0be1e2ffc08a8ad489bc61d9a2cf30195a187005f0f17fe045456a44de30ecd167980cad07c002f878bff022a2b5226f187668b3cc065682a2017c3c5ff811515a91378c3b3459e6032b415050be1e2ffc08a8ad489bc61d9a2cf30195a080605f0f17fe045456a44de30ecd167980cad040122f878bff022a2b5226f187668b3cc06568161817c3c5ff811515a91378c3b3459e6032b408900be1e2ffc08a8ad489bc61d9a2cf30195a040c45f0f17fe045456a44de30ecd167980ca00195a2f878bff022a2b5226f187668b3cc060600cad17c3c5ff811515a91378c3b3459e6020a406568be1e2ffc08a8ad489bc61d9a2cf300852032b45f0f17fe045456a44de30ecd1679802290195a2f878bff022a2b5226f187668b3cc008880cad17c3c5ff811515a91378c3b3459e60022406568be1e2ffc08a8ad489bc61d9a2cf30004a032b45f0f17fe045456a44de30ecd16790000117c3c5ff811515a91378c3b3459e7f9a9000008be1e2ffc08a8ad489bc61d9a2cf347bf4000045f0f17fe0454568babd489bc61d9a2cf200002032b4bff022a2b5226f187668b3cf41e1000010195a5ff811515a91378c3b3459e6df3f8000080cad2ffc08a8ad489bc61d99ffbf459e400004065697fe03fffc8a8ad489bc61d9a2cf200002032b45f5f97fe045456a44de30ecd1679000010195a2f8791515a91378c3b3459e7400f8000080cad17c3c8a8ad489bbfff78c3b3459e40000406568be1e45456a44ddbff5c61d9a2cf200002032b45f0f1fffe45456a44de30ecd1679000010195a2f878bff6a2a2b5226f187668b3c8000080cad17c3c5ff81489bc61d9a2cf3cf9ec0000406568be1e2ffc0a44de30ecd1679cd7f600002032b45f0f17fe05226f187668b3cdd5d4,
0x80cad17c3c5ff811515a91378c3b3459e7f9a9406568be1e2ffc08a8ad489bc61d9a2cf3e5dfe032b45f0f17fe045456a44de30ecd1679e83c30195a2f878bff022a2b5226f187668b3cf3e7b80cad17c3c5ff811515a91378c3b3459e778ffc06568be1e2ffc08a8ad489bc61d9a2cf3a007e032b45f0f17fe045456a44de30ecd1679cd7f70195a2f878bff022a2b5226f187668b3cdd5d480cad17c3c5ff811515a91378c3b3459e6df3fc06568be1e2ffc08a8ad489bc61d9a2cf35ffe6032b45f0f17fe045456a44de30ecd1679aeff30195a2f878bff022a2b5226f187668b3cd6ec880cad17c3c5ff811515a91378c3b3459e68f7ec06568be1e2ffc08a8ad489bc61d99ffbf459e6032b45f0f17fe045456a44de30ecc6dfda2cf30195a2f878bff022a2b5226f0016630ecd167980cad17c3c5ff811515a91377ffef187668b3cc06568be1e2ffc08a8ad489bb9e268c3b3459e6032b45f0f17fe045456a44ddbff5c61d9a2cf30195a2f878bff022a2b5226eba61a30ecd167980cad17c3c5ff811515a913757e7f187668b3cc06568be1e2ffc08a8ad489babe3f8c3b3459e6032b45f0f17fe045456a44dd5d9fc61d9a2cf30195a2f878bff022a2b5226ea76fe30ecd1679]

def hashP7 : List Nat := [0x800000000000000000000000000013400154000000011c00000000e45e1380c000140785b0e80f000000d005094010000004400000000000000000000001182f0000005427000540a0000004f00000,
0x5d1800d1683c0ac450000000026000480c8000000000052000000000017c3e0005700000000000004a0700018c000000000000028290100000c560000000000000130000002c00,
0x590a800000000b41008c1d00000080000cc000006600037068000c4210000018807000000000010c51108000000900000018671605004800000000004c0600010000000000006105c6819000,
0xec080b83f0005c0000000000000000000000000000000000014c000d40007c00000000e0240000019400000410000000000000000000000000000440f41b0d8300580e0002212c2c0640012400]

def dataP8 : List Nat := [0x2032b45f0f17fe045456a44de30ecd1679]

def hashP8 : List Nat := [0x400]

def decP : List Nat := [0x48912244891224489122400000000003fff01fff8002cb081020408102040810204000000000007ffe03fff00058608102040810204081020400000000000fe03f800000089011224489122448912244880000000001fc0000003f8110300000000000000000000000000000003f80fffc07f02063ab56ad5ab56ad5ab56ad4000000000000fffc07ffe03ab6ddbb76eddbb76eddbb76c000000000001ffffffffc06dfdab56ad5ab56ad5ab56ad0000000000003ffffffff80dbdb76eddbb76eddbb76eddb0000000000007ffe03fff01b5f6ad5ab56ad5ab56ad5ab4000000000000fffc07ffe036b674e9d3a74e9d3a74e9d38000000000001fff80fffc0676ca952a54a952a54a952a50000000000003fff01fff80cad952a54a952a54a952a54a0000000000007ffe03f80019592a54a952a54a952a54a94000000000000fffc000fe03296448912244891224489120000000000001fff80000006504a952a54a952a54a952a50000000000003f8001fff80c8d850a142850a142850a1420000000000007f0003f80018192a54a952a54a952a54a940000000000000000000000221204081020408102040810000000000000003f80fffc04148000000000000000000000000000000003fff01fff804296ad5ab56ad5ab56ad5ab5000000000000000003f800069491224489122448912244800000000000001fc07ffe009a502040810204081020408000000000000003f80fffc0114a142850a142850a142850800000000000000001fc00020a22448912244891224489100000000000000fffc000002644489122448912244891220000000000000003f80fe0044c8102040810204081020400000000000000007f01fc00889122448912244891224488000000000000000000000010220408102040810204081000000000000000000000000200204081020408102040810000000000000000007ffe002242040810204081020408100000000000000000000000020020408102040810204081000000000000007f0003f80025,
0xfbf7efdfbf7efdfbf7efd0000000fffc00001fffff0d7b7f7efdfbf7efdfbf7efdfa0000001fff800003fff001af6befdfbf7efdfbf7efdfbf40000003fff000007f01fc35e9fdfbf7efdfbf7efdfbf7e80000007ffe0000001fff86bcbfbf7efdfbf7efdfbf7efd0000000fffc0000003f800d795f3e7cf9f3e7cf9f3e7cf80000001fff800000000001af034e9d3a74e9d3a74e9d3a40000003fff0000000fe00354548912244891224489122400000007ffe0000000000068803870e1c3870e1c3870e1c0000000fffc00001fff800c3b070e1c3870e1c3870e1c380000001fff800003f80fe18744e1c3870e1c3870e1c38700000003fff0000000fffc30e49c3870e1c3870e1c3870e00000007ffe0000001fc0061c83870e1c3870e1c3870e1c0000000fffc00000000000c3803060c183060c183060c180000001fff80000000000183030e1c3870e1c3870e1c384000000007ffffc07ffe001f0d61c3870e1c3870e1c3870800000000fffff8001fc003e0ac183060c183060c183060000000001fffff000000007c01af5ebd7af5ebd7af5ebd6000000003f80fffc07ffe0babf1e3c78f1e3c78f1e3c78c000000007f01fc000fe00170761c3870e1c3870e1c3870800000000fe0007f01fff82a2bc3870e1c3870e1c3870e1000000001fc000fe03f800545583060c183060c183060c0000000003f8001fc000000a8830e1c3870e1c3870e1c384000000007f000007ffe00150d63c78f1e3c78f1e3c78f1800000000fe0000001fc002a0ec3870e1c3870e1c3870e1000000001fc0000003fff05417870e1c3870e1c3870e1c2000000003f80000007f000a828204081020408102040810000000007f000007ffe00102c040810204081020408102000000000fe0000001fff82049000000000000000000000000000001fc00001fff8004030000000000000000000000000000003f80000007ffe08026ddbb76eddbb76eddbb76c0000000000fffff80fffc0ed7dab56ad5ab56ad5ab56ad00000000001fffff01fff81dad,
0xc78f1e3c78f1e3c78f1e3000007f01fffff01fc00017c2d8f1e3c78f1e3c78f1e3c600000fe03fff0003fff002e87b1e3c78f1e3c78f1e3c78c00001fc000fffc00000004f0323468d1a3468d1a3468d1800003f8001fff80fffc00961e264c993264c993264c993000007f0003f80fffc0001226c4c993264c993264c9932600000fe0007f0003f80fe2445c993264c993264c993264c00001fc000fe0007f0000488b122448912244891224489000003f8001fc000fe00009114060c183060c183060c183000007f0003f8001fc0001202dffffffffffffffffffffe0000001ffffffffc07ffe1ffbfefdfbf7efdfbf7efdfbf40000003ffffffff80fffc3ff5fdfbf7efdfbf7efdfbf7e80000007ffffff80fffc007fdafffffffffffffffffffff0000000fffffff0003fff0ff9ff7efdfbf7efdfbf7efdfa0000001ffffffe0007ffe1ff2fefdfbf7efdfbf7efdfbf40000003ffffffc000fe003fe57dfbf7efdfbf7efdfbf7e80000007ffffff800003f87fc3f9f3e7cf9f3e7cf9f3e7c0000000fffffff00000000ff81f7efdfbf7efdfbf7efdfa0000001fffff01fc07f001efa8e1c3870e1c3870e1c38700000003ffffe03f80000038f07ffffffffffffffffffff80000007ffe03ffffffff86ffffffffffffffffffffffff0000000fffc07ffffff800dffdffffffffffffffffffffe0000001fff80fffc07ffe1bfbfefdfbf7efdfbf7efdfbf40000003fff01fff80fe0037f57ffffffffffffffffffff80000007ffe03f8001fc006fcebd7af5ebd7af5ebd7af5e0000000fffc07ffe03fff0dbdb72e5cb972e5cb972e5cb80000001fff80fffc000001b783efdfbf7efdfbf7efdfbf40000003fff0003ffffffc35fdfdfbf7efdfbf7efdfbf7e80000007ffe0007ffffc006bfafbf7efdfbf7efdfbf7efd0000000fffc000fffc0000d7e5f7efdfbf7efdfbf7efdfa0000001fff8001fc07ffe1afafefdfbf7efdfbf7efdfbf40000003fff0003f80fe0035f57cf9f3e7cf9f3e7cf9f3e00000007ffe0007f0000006be0,
0x4e9d3a74e9d3a74e9d3a70003fff0003ffffffc00032cec0810204081020408102040007ffe0007ffe000000065013efdfbf7efdfbf7efdfbf4000fe03fffffffffffe00bffd7efdfbf7efdfbf7efdfbf0001fc07ffffffff01fff97fedfbf7efdfbf7efdfbf7efd0003f80ffffffffe03fff2ffd7f7efdfbf7efdfbf7efdfa0007f01ffffffffc07f005ffabe7cf9f3e7cf9f3e7cf9f0000fe03ffffffff800000bff06cd9b366cd9b366cd9b360001fc07ffe03f800000016ec0e9d3a74e9d3a74e9d3a740003f8001ffffffe0000027ec1972e5cb972e5cb972e5ca0007f0003ffffffffff004f9eb264c993264c993264c990000fe0007ffffff8000009f307efdfbf7efdfbf7efdfbf0001fc00001fffff01fff91fedf9f3e7cf9f3e7cf9f3e7c0003f800003ffffe0000023fc1bb76eddbb76eddbb76edc0007f000007ffffc07ffe47bb766cd9b366cd9b366cd9b0000fe00000fffff8000008f703468d1a3468d1a3468d1a0001fc00001ffffffe03f917716ad5ab56ad5ab56ad5ab50003f800003ffffe03f8022ed4d1a3468d1a3468d1a34680007f000007ffffc0000045d81224489122448912244890000fe00000ffffffffe008b3c2448912244891224489120001fc00001ffffffe03f916714891224489122448912240003f800003ffffe03fff22cd29122448912244891224480007f000007ffffc0000045983ffffffffffffffffffffc00001fffffffffffffe007fff7ffffffffffffffffffff800003ffffffff80fffff8ffdffffffffffffffffffffff000007ffffffff01fff801ffbdaf5ebd7af5ebd7af5ebd600000ffffffffe03fff003fa7b9f3e7cf9f3e7cf9f3e7cc00001fc07fffffffffe005f9f73e7cf9f3e7cf9f3e7cf9800003f80fffff80fffff8bf1fe7cf9f3e7cf9f3e7cf9f3000007f01fffff01fff8017e3daf5ebd7af5ebd7af5ebd600000fe03fffffffffffe2faff3e7cf9f3e7cf9f3e7cf9c00001fc07ffffc07ffe005f2f63c78f1e3c78f1e3c78f1800003f80fffff80fffc00be1e,
0xfbf7efdfbf7efdfbf7efd01fc000fffc000fe03fff4d7d7a74e9d3a74e9d3a74e9d203f8001fff8001fc07ffe9aaacc183060c183060c18306007f0003f800000000000120c06bd7af5ebd7af5ebd7af580fe00000fe03fff01fffa2eafe3c78f1e3c78f1e3c78f101fc00001fc000fffffff45677c78f1e3c78f1e3c78f1e203f800003f8001fc07ffe8acaf4e9d3a74e9d3a74e9d3a407f000007f0003f80fffd1555e5cb972e5cb972e5cb97280fe00000fe0007f01fffa2a6bc78f1e3c78f1e3c78f1e301fc00001fc000fe03fff4545f870e1c3870e1c3870e1c203f800003f8001fc07ffe8a8af0e1c3870e1c3870e1c38407f000007f0003f8001fd1511dbb76eddbb76eddbb76ed80fe0000001fffff01fffa1daf22448912244891224489101fc0000003f80fe0007f422476eddbb76eddbb76eddbb603f800000000ffffffffe836fed5ab56ad5ab56ad5ab56807f000000001fff80fffd06d6cb972e5cb972e5cb972e580fe000000003fff01fffa0cafc3870e1c3870e1c3870e101fc0000000000fe0000041444850a142850a142850a14203f80000000001fc07ffe808ac89122448912244891224407f00000000003fff01fd009990204081020408102040800fe00000000007f0003fa012102040810204081020408101fc0000000000fe0007f40047ffffffffffffffffffffe0007ffffffffffffffffe7ffffffffffffffffffffffffc000fffffffffffffffe00ffff7ffffffffffffffffffff8001fffffffffffffe0001fff66ad5ab56ad5ab56ad5ab50003ffffffff8001fc0003e6a5dfbf7efdfbf7efdfbf7ee0007ffe03ffffffffff006fdfb7efdfbf7efdfbf7efdfbc000fffc07fffffffffffcdf7fefdfbf7efdfbf7efdfbf78001fff80ffffffffffc01befecf9f3e7cf9f3e7cf9f3e70003fff01ffffffffffff37cff9f3e7cf9f3e7cf9f3e7ce0007ffe03ffffffffff006f9fb3e7cf9f3e7cf9f3e7cf9c000fffc07ffffffff01fcdf3bb76eddbb76eddbb76eddb8001fff8001ffffffffc01977e,
0x3870e1c3870e1c3870e1cfe00000000000001fffff803b250a142850a142850a1429fc00000000000003fffff0056460c183060c183060c1833f800000000000007ffffe006c8408102040810204081027f00000000000000fffffc0059fffffffffffffffffffff01fffffffffffffffc07f7ffefffffffffffffffffffffe03fffffffffffffc00000fff9b9f3e7cf9f3e7cf9f3e7cc07ffffc000fffffff01fdcf9be3c78f1e3c78f1e3c78f180fffff8001fffff0000039e266eddbb76eddbb76eddbb701fffff0003ffffffc07f72eee08102040810204081020403ffffe0007ffffc00000e5093ffffffffffffffffffffc07ffe03ffffffff80fffdbff7fdfbf7efdfbf7efdfbf7e80fffc07ffffffff01fffb7febfbf7efdfbf7efdfbf7efd01fff80ffffffffe0007f6ffc7b76eddbb76eddbb76edda03fff01fff80fffc07ffedbbafaf5ebd7af5ebd7af5ebd407ffe0007ffffff80fffd9fb5e5cb972e5cb972e5cb97280fffc000fffffff01fffb3e6b6ad5ab56ad5ab56ad5ab501fff800003ffffe03fff62ed72a54a952a54a952a54a9403fff0000000fffc07ffec32b400000000000000000000007ffe000000003f80000180101f3e7cf9f3e7cf9f3e7cf80fe03ffffffc07ffe03faf1f7b76eddbb76eddbb76eddb01fc07ffffc00000000005d30c44891224489122448912203f80fffff80000000000b840b9f3e7cf9f3e7cf9f3e7cc07f01fc07fffffffffffd5f9fe3c78f1e3c78f1e3c78f180fe03f80ffffffffffffabe3fe7cf9f3e7cf9f3e7cf9f301fc07f01fff80fffffff5767f6eddbb76eddbb76eddbb603f80fe0007fffffffffea76fdbb76eddbb76eddbb76edc07f01fc000fe03ffffffd49bf972e5cb972e5cb972e5cb80fe03f8001fc07ffe03fa9177264c993264c993264c99301fc07f0003f80fffc07f5226e4c993264c993264c9932603f80fe00000000000000a041befdfbf7efdfbf7efdfbf407f0003ffffffff80fffd3ff5fdfbf7efdfbf7efdfbf7e80fe0007ffe0007ffffffa6bfb,
0xefdfbf7efdfbf7efdfbf7fe0007f01fffff01fffff97ebf9f3e7cf9f3e7cf9f3e7cffc000fe03ffffe03fffff2f97dbb76eddbb76eddbb76edff8001fc000fffc07ffffe4baf8204081020408102040817f0003f800000000fe00048014fbf7efdfbf7efdfbf7efdfe00000fffffff01fffff8ffb7ffffffffffffffffffffffc00001fff80fffffffff1bfffffffffffffffffffffffff800003fff01fc07ffffe37efeddbb76eddbb76eddbb76ff000007ffe03f8001fffc6ecbbd7af5ebd7af5ebd7af5efe00000fffc07ffffffff8dbfbf7efdfbf7efdfbf7efdfbfc00001fff8001fffffff1afefefdfbf7efdfbf7efdfbf7f800003fff000007ffffe35ededdbb76eddbb76eddbb76ff000007ffe00000fffc046adadbb76eddbb76eddbb76edfe00000fffc0000003f808d59470e1c3870e1c3870e1c39fc00001fff800003fffff1876460c183060c183060c1833f800003fff0000000fe0230641c3870e1c3870e1c3870e7f000007f0000000fe000441d03870e1c3870e1c3870e1cfe00000fe00000000007f88383972e5cb972e5cb972e5cbfc0000003ffffe03fffff0f96f6eddbb76eddbb76eddbb7f80000007f0003ffffffe157deddbb76eddbb76eddbb76ff0000000fe00000fffffc2adbcb972e5cb972e5cb972e5fe0000001fc000fffffff854f7972e5cb972e5cb972e5cbfc0000003f800003fffff0a96ca142850a142850a142853f80000007f000007ffffe10ac8408102040810204081027f0000000fe00000fffffc2059489122448912244891224fe000000003fff01fffff82cb3bb76eddbb76eddbb76eddfc0000000000fffffffff03bf6f5ebd7af5ebd7af5ebd7bf80000000001ffffffffe06fece9d3a74e9d3a74e9d3a77f00000000003ffffffffc0cfdfbf7efdfbf7efdfbf7efdfe00000000000001fffff817b6d5ab56ad5ab56ad5ab56bfc00000000000003fffff00d6d224489122448912244893f8000000000003ffffffe013ca448912244891224489127f00000000000000fffffc0259,
0x6ad5ab56ad5ab56ad5ab5fffc0000000000fffffffc06f6000000000000000000001fff8000000000000000ff80007ffffffffffffffffffffff80ffffffffffc07ffe02ffef6fdfbf7efdfbf7efdfbf7ff01ffffffffff80fffc05fede3c78f1e3c78f1e3c78f1efe03ffffe03fff01fc000baba9bf7efdfbf7efdfbf7efdffc07ffe03ffffffffffff6fbff3e7cf9f3e7cf9f3e7cf9ff80fffc07fffffffffffedf3fb76eddbb76eddbb76eddbff01fff8001ffffffffffd977f4e9d3a74e9d3a74e9d3a7fe03fff0003ffffffffffb2cfe58b162c58b162c58b162dfc07ffe0007ffe03f800165553e7cf9f3e7cf9f3e7cf9f3f80fe03fffffffffffffebffcbc78f1e3c78f1e3c78f1e7f01fc07fffffffffffffd77f9d9b366cd9b366cd9b366cfe03f80fffc07f0003f80add91bf7efdfbf7efdfbf7efdffc07f0003ffffffffffff4fbff2e5cb972e5cb972e5cb97f80fe0007fffffffffffe9f3dfefdfbf7efdfbf7efdfbf7f01fc00001ffffffffffd1ffdddbb76eddbb76eddbb76efe03f800003ffffffffffa3dfbb366cd9b366cd9b366cd9fc07f000007ffffffffff47be7366cd9b366cd9b366cd9bf80fe00000ffffffffffe8f3ee4c993264c993264c99327f01fc00001ffffffffffd1e796ad5ab56ad5ab56ad5ab5fe03f800003ffffffffffa2ef6d1a3468d1a3468d1a3469fc07f000007ffffffffff45de562c58b162c58b162c58b3f80fe00000ffffffffffe8b7ca64c993264c993264c9937f01fc00001ffffffffffd167d489122448912244891224fe03f800003ffffffffffa2cf2912244891224489122449fc07f000007f0003f80014494376eddbb76eddbb76eddbbf80fe0000001fff80fffe8776a448912244891224489127f01fc0000003f8001fc050648ffffffffffffffffffffffe0007fffffffffffffff9ffffffffffffffffffffffffffc000ffffffffe03fffff3ff7dab56ad5ab56ad5ab56ad7f8001ffffffe0007f000279a91f3e7cf9f3e7cf9f3e7cfff0003ffffffc000fffffcf1df,
0x40810204081020408102fffffff0003ffffffc07ff286a081020408102040810205ffffffe0007ffe00000ffe5015bb76eddbb76eddbb76edfffffffc000fe03fff01ffc9bb8204081020408102040817ffffff80000007ffe00078034dbb76eddbb76eddbb76edfffff80fffc07ffe03fffeddd7f7efdfbf7efdfbf7efdfbfffff01fff8001fc07fffdaface1c3870e1c3870e1c3873ffffe03f800003f8001ffa0f0efdfbf7efdfbf7efdfbf7fffffc000fffffffffffff3effcb972e5cb972e5cb972e5fffff8001ffffffffffffe7cf6d1a3468d1a3468d1a3469fffff000007ffffffffffc5de52a54a952a54a952a54a97ffffe00000fffffffffff8b3d942850a142850a142850a7ffffc000000007f0003ff01613e7cf9f3e7cf9f3e7cf9ffffc07ffffff80fffffffde3ff7efdfbf7efdfbf7efdfbffff80fffff800003fffffba77eddbb76eddbb76eddbb76ffff01fffff000007fffff74cfcb972e5cb972e5cb972e5fffe03ffffe00000fffffee89f3e7cf9f3e7cf9f3e7cf9ffffc07ffffc00001fffffdc3be5cb972e5cb972e5cb972ffff80fe03fff01fffffffac5fdbb76eddbb76eddbb76edffff01fc000fffffffffff4bbfb76eddbb76eddbb76eddbfffe03f8001fc07ffffffe937f2e5cb972e5cb972e5cb97fffc07f0003f80fffffffd22fe4c993264c993264c99327fff80fe0007f01fffffffa44fc183060c183060c183060ffff01fc000000007fffff400fffffffffffffffffffffffffe0007ffe03ffffffffe6ffffbf7efdfbf7efdfbf7efdfffc000fffc000fffffffcd7f7b76eddbb76eddbb76eddbfff8001fff8001fc07fff9abace9d3a74e9d3a74e9d3a77fff0003fff0003fffffff30fd983060c183060c183060c7ffe0007f00000000003fe4181ebd7af5ebd7af5ebd7af5fffc00001fc000fffffffc56f7b76eddbb76eddbb76eddbfff800003f8001fffffff8abef2e5cb972e5cb972e5cb97fff000007f0003fffffff153dca952a54a952a54a952a57ffe000000003fff01fffe0cad,
0x1ab56ad5ab56ad5ab56ad7fffffffffffe0007f0003f9a91e3c78f1e3c78f1e3c78f7ffffffff01ffffffe03ffd5f5efdfbf7efdfbf7efdfbf7fffffff01fffffffffffff7efffffffffffffffffffffffffffffe0007ffffffffffe7fff9f3e7cf9f3e7cf9f3e7cfffffffc000fffffffffffcf9fe7cf9f3e7cf9f3e7cf9f3fffffff8001fffffffffff9e7fc78f1e3c78f1e3c78f1e3fffffff0003fffffffffff3c7eddbb76eddbb76eddbb76fffffffe0007ffffffffffe5dfd3a74e9d3a74e9d3a74e9fffffffc000fffffffffffcb3f962c58b162c58b162c58b7ffffff8001ffffffe03ff9575]

def Parent : Certificate :=
  ⟨[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18], 3014, [333433, 141867, 3245, 168247, 287193, 48670, 98272], [(0, 1), (0, 2), (0, 6), (0, 7), (0, 8), (0, 9), (0, 11), (3, 1), (3, 2), (3, 6), (3, 7), (3, 8), (3, 9), (3, 11), (4, 1), (4, 2), (4, 6), (4, 7), (4, 8), (4, 9), (4, 11), (5, 1), (5, 2), (5, 6), (5, 7), (5, 8), (5, 9), (5, 11), (10, 1), (10, 2), (10, 6), (10, 7), (10, 8), (10, 9), (10, 11), (12, 1), (12, 2), (12, 6), (12, 7), (12, 8), (12, 9), (12, 11), (13, 1), (13, 2), (13, 6), (13, 7), (13, 8), (13, 9), (13, 11), (14, 1), (14, 2), (14, 6), (14, 7), (14, 8), (14, 9), (14, 11), (15, 1), (15, 2), (15, 6), (15, 7), (15, 8), (15, 9), (15, 11), (16, 1), (16, 2), (16, 6), (16, 7), (16, 8), (16, 9), (16, 11), (17, 1), (17, 2), (17, 6), (17, 7), (17, 8), (17, 9), (17, 11), (18, 1), (18, 2), (18, 6), (18, 7), (18, 8), (18, 9), (18, 11)], [0, 0, 0, 18, 136, 413, 458, 104, 1],
    [dataP0, dataP1, dataP2, dataP3, dataP4, dataP5, dataP6, dataP7, dataP8], 153, 19, 524287, true, [1, 1, 1, 64, 512, 1024, 1024, 256, 2], [hashP0, hashP1, hashP2, hashP3, hashP4, hashP5, hashP6, hashP7, hashP8],
    19, 84, 298, decP⟩

def emptyCut (_ : Nat) (_ : List Nat) : Bool := false

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem cacheCheck0 : ∀ j, 0 ≤ j → j < 24 → cacheTest Parent j = true :=
  span_ok (by decide +kernel : span (cacheTest Parent) 24 0 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem cacheCheck24 : ∀ j, 24 ≤ j → j < 48 → cacheTest Parent j = true :=
  span_ok (by decide +kernel : span (cacheTest Parent) 24 24 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem cacheCheck48 : ∀ j, 48 ≤ j → j < 72 → cacheTest Parent j = true :=
  span_ok (by decide +kernel : span (cacheTest Parent) 24 48 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem cacheCheck72 : ∀ j, 72 ≤ j → j < 96 → cacheTest Parent j = true :=
  span_ok (by decide +kernel : span (cacheTest Parent) 24 72 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem cacheCheck96 : ∀ j, 96 ≤ j → j < 120 → cacheTest Parent j = true :=
  span_ok (by decide +kernel : span (cacheTest Parent) 24 96 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem cacheCheck120 : ∀ j, 120 ≤ j → j < 144 → cacheTest Parent j = true :=
  span_ok (by decide +kernel : span (cacheTest Parent) 24 120 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem cacheCheck144 : ∀ j, 144 ≤ j → j < 168 → cacheTest Parent j = true :=
  span_ok (by decide +kernel : span (cacheTest Parent) 24 144 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem cacheCheck168 : ∀ j, 168 ≤ j → j < 192 → cacheTest Parent j = true :=
  span_ok (by decide +kernel : span (cacheTest Parent) 24 168 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem cacheCheck192 : ∀ j, 192 ≤ j → j < 216 → cacheTest Parent j = true :=
  span_ok (by decide +kernel : span (cacheTest Parent) 24 192 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem cacheCheck216 : ∀ j, 216 ≤ j → j < 240 → cacheTest Parent j = true :=
  span_ok (by decide +kernel : span (cacheTest Parent) 24 216 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem cacheCheck240 : ∀ j, 240 ≤ j → j < 264 → cacheTest Parent j = true :=
  span_ok (by decide +kernel : span (cacheTest Parent) 24 240 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem cacheCheck264 : ∀ j, 264 ≤ j → j < 288 → cacheTest Parent j = true :=
  span_ok (by decide +kernel : span (cacheTest Parent) 24 264 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem cacheCheck288 : ∀ j, 288 ≤ j → j < 298 → cacheTest Parent j = true :=
  span_ok (by decide +kernel : span (cacheTest Parent) 10 288 = true)

theorem cachedOK (i : Nat) (hi : i < Parent.cacheCount) : cacheTest Parent i = true :=
  (range_split (range_split (range_split (range_split cacheCheck0 cacheCheck24) (range_split cacheCheck48 cacheCheck72)) (range_split (range_split cacheCheck96 cacheCheck120) (range_split cacheCheck144 cacheCheck168))) (range_split (range_split (range_split cacheCheck192 cacheCheck216) (range_split cacheCheck240 cacheCheck264)) cacheCheck288)) i (Nat.zero_le i) hi

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked3_0 : ∀ j, 0 ≤ j → j < 18 → testState Parent emptyCut 3 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 3) 18 0 = true)

theorem level3 : ∀ j, 0 ≤ j → j < 18 → testState Parent emptyCut 3 j = true := checked3_0

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked4_0 : ∀ j, 0 ≤ j → j < 24 → testState Parent emptyCut 4 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 4) 24 0 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked4_24 : ∀ j, 24 ≤ j → j < 48 → testState Parent emptyCut 4 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 4) 24 24 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked4_48 : ∀ j, 48 ≤ j → j < 72 → testState Parent emptyCut 4 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 4) 24 48 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked4_72 : ∀ j, 72 ≤ j → j < 96 → testState Parent emptyCut 4 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 4) 24 72 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked4_96 : ∀ j, 96 ≤ j → j < 120 → testState Parent emptyCut 4 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 4) 24 96 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked4_120 : ∀ j, 120 ≤ j → j < 136 → testState Parent emptyCut 4 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 4) 16 120 = true)

theorem level4 : ∀ j, 0 ≤ j → j < 136 → testState Parent emptyCut 4 j = true := (range_split (range_split (range_split checked4_0 checked4_24) (range_split checked4_48 checked4_72)) (range_split checked4_96 checked4_120))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked5_0 : ∀ j, 0 ≤ j → j < 24 → testState Parent emptyCut 5 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 5) 24 0 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked5_24 : ∀ j, 24 ≤ j → j < 48 → testState Parent emptyCut 5 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 5) 24 24 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked5_48 : ∀ j, 48 ≤ j → j < 72 → testState Parent emptyCut 5 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 5) 24 48 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked5_72 : ∀ j, 72 ≤ j → j < 96 → testState Parent emptyCut 5 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 5) 24 72 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked5_96 : ∀ j, 96 ≤ j → j < 120 → testState Parent emptyCut 5 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 5) 24 96 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked5_120 : ∀ j, 120 ≤ j → j < 144 → testState Parent emptyCut 5 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 5) 24 120 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked5_144 : ∀ j, 144 ≤ j → j < 168 → testState Parent emptyCut 5 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 5) 24 144 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked5_168 : ∀ j, 168 ≤ j → j < 192 → testState Parent emptyCut 5 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 5) 24 168 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked5_192 : ∀ j, 192 ≤ j → j < 216 → testState Parent emptyCut 5 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 5) 24 192 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked5_216 : ∀ j, 216 ≤ j → j < 240 → testState Parent emptyCut 5 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 5) 24 216 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked5_240 : ∀ j, 240 ≤ j → j < 264 → testState Parent emptyCut 5 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 5) 24 240 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked5_264 : ∀ j, 264 ≤ j → j < 288 → testState Parent emptyCut 5 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 5) 24 264 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked5_288 : ∀ j, 288 ≤ j → j < 312 → testState Parent emptyCut 5 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 5) 24 288 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked5_312 : ∀ j, 312 ≤ j → j < 336 → testState Parent emptyCut 5 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 5) 24 312 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked5_336 : ∀ j, 336 ≤ j → j < 360 → testState Parent emptyCut 5 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 5) 24 336 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked5_360 : ∀ j, 360 ≤ j → j < 384 → testState Parent emptyCut 5 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 5) 24 360 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked5_384 : ∀ j, 384 ≤ j → j < 408 → testState Parent emptyCut 5 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 5) 24 384 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked5_408 : ∀ j, 408 ≤ j → j < 413 → testState Parent emptyCut 5 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 5) 5 408 = true)

theorem level5 : ∀ j, 0 ≤ j → j < 413 → testState Parent emptyCut 5 j = true := (range_split (range_split (range_split (range_split (range_split checked5_0 checked5_24) (range_split checked5_48 checked5_72)) (range_split (range_split checked5_96 checked5_120) (range_split checked5_144 checked5_168))) (range_split (range_split (range_split checked5_192 checked5_216) (range_split checked5_240 checked5_264)) (range_split (range_split checked5_288 checked5_312) (range_split checked5_336 checked5_360)))) (range_split checked5_384 checked5_408))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked6_0 : ∀ j, 0 ≤ j → j < 24 → testState Parent emptyCut 6 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 6) 24 0 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked6_24 : ∀ j, 24 ≤ j → j < 48 → testState Parent emptyCut 6 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 6) 24 24 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked6_48 : ∀ j, 48 ≤ j → j < 72 → testState Parent emptyCut 6 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 6) 24 48 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked6_72 : ∀ j, 72 ≤ j → j < 96 → testState Parent emptyCut 6 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 6) 24 72 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked6_96 : ∀ j, 96 ≤ j → j < 120 → testState Parent emptyCut 6 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 6) 24 96 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked6_120 : ∀ j, 120 ≤ j → j < 144 → testState Parent emptyCut 6 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 6) 24 120 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked6_144 : ∀ j, 144 ≤ j → j < 168 → testState Parent emptyCut 6 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 6) 24 144 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked6_168 : ∀ j, 168 ≤ j → j < 192 → testState Parent emptyCut 6 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 6) 24 168 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked6_192 : ∀ j, 192 ≤ j → j < 216 → testState Parent emptyCut 6 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 6) 24 192 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked6_216 : ∀ j, 216 ≤ j → j < 240 → testState Parent emptyCut 6 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 6) 24 216 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked6_240 : ∀ j, 240 ≤ j → j < 264 → testState Parent emptyCut 6 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 6) 24 240 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked6_264 : ∀ j, 264 ≤ j → j < 288 → testState Parent emptyCut 6 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 6) 24 264 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked6_288 : ∀ j, 288 ≤ j → j < 312 → testState Parent emptyCut 6 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 6) 24 288 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked6_312 : ∀ j, 312 ≤ j → j < 336 → testState Parent emptyCut 6 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 6) 24 312 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked6_336 : ∀ j, 336 ≤ j → j < 360 → testState Parent emptyCut 6 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 6) 24 336 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked6_360 : ∀ j, 360 ≤ j → j < 384 → testState Parent emptyCut 6 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 6) 24 360 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked6_384 : ∀ j, 384 ≤ j → j < 408 → testState Parent emptyCut 6 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 6) 24 384 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked6_408 : ∀ j, 408 ≤ j → j < 432 → testState Parent emptyCut 6 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 6) 24 408 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked6_432 : ∀ j, 432 ≤ j → j < 456 → testState Parent emptyCut 6 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 6) 24 432 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked6_456 : ∀ j, 456 ≤ j → j < 458 → testState Parent emptyCut 6 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 6) 2 456 = true)

theorem level6 : ∀ j, 0 ≤ j → j < 458 → testState Parent emptyCut 6 j = true := (range_split (range_split (range_split (range_split (range_split checked6_0 checked6_24) (range_split checked6_48 checked6_72)) (range_split (range_split checked6_96 checked6_120) (range_split checked6_144 checked6_168))) (range_split (range_split (range_split checked6_192 checked6_216) (range_split checked6_240 checked6_264)) (range_split (range_split checked6_288 checked6_312) (range_split checked6_336 checked6_360)))) (range_split (range_split checked6_384 checked6_408) (range_split checked6_432 checked6_456)))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked7_0 : ∀ j, 0 ≤ j → j < 24 → testState Parent emptyCut 7 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 7) 24 0 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked7_24 : ∀ j, 24 ≤ j → j < 48 → testState Parent emptyCut 7 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 7) 24 24 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked7_48 : ∀ j, 48 ≤ j → j < 72 → testState Parent emptyCut 7 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 7) 24 48 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked7_72 : ∀ j, 72 ≤ j → j < 96 → testState Parent emptyCut 7 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 7) 24 72 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked7_96 : ∀ j, 96 ≤ j → j < 104 → testState Parent emptyCut 7 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 7) 8 96 = true)

theorem level7 : ∀ j, 0 ≤ j → j < 104 → testState Parent emptyCut 7 j = true := (range_split (range_split (range_split checked7_0 checked7_24) (range_split checked7_48 checked7_72)) checked7_96)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked8_0 : ∀ j, 0 ≤ j → j < 1 → testState Parent emptyCut 8 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 8) 1 0 = true)

theorem level8 : ∀ j, 0 ≤ j → j < 1 → testState Parent emptyCut 8 j = true := checked8_0

theorem allP : ∀ s ≤ 8, ∀ i < count Parent s, testState Parent emptyCut s i = true := by
  intro s hs
  interval_cases s

  · intro i hi
    change i < 0 at hi
    omega

  · intro i hi
    change i < 0 at hi
    omega

  · intro i hi
    change i < 0 at hi
    omega

  · exact fun i hi => level3 i (Nat.zero_le i) hi

  · exact fun i hi => level4 i (Nat.zero_le i) hi

  · exact fun i hi => level5 i (Nat.zero_le i) hi

  · exact fun i hi => level6 i (Nat.zero_le i) hi

  · exact fun i hi => level7 i (Nat.zero_le i) hi

  · exact fun i hi => level8 i (Nat.zero_le i) hi

theorem low : Lower (dom Parent) Parent.roots Parent.target 9 :=
  verifiedLower (C := Parent) (cut := emptyCut) (cap := 8) (start := 6)
    (by decide) (by decide +kernel) (by simp [emptyCut])
    cachedOK allP (by decide +kernel) (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide)

def sampleRows : List Nat := [31, 42, 44, 55, 57, 79, 81, 84, 88, 99, 101, 102, 105, 114, 80, 40, 65, 10, 17]
def domain : Nat := dom Parent
def roots : List Nat := Parent.roots

def pt7 (r : Nat) : Fin 7 → Bool := fun i => (sampleRows.getD r 0).testBit i.val
theorem roots_bits : ∀ r : Fin 19, roots.map (·.testBit r.val) = List.ofFn (pt7 r.val) := by decide +kernel
theorem domain_lt : ∀ r : Fin 19, domain.testBit r.val = true := by decide +kernel
theorem lower_to_circuit7 (f : (Fin 7 → Bool) → Bool) (T lb : Nat)
    (hT : ∀ r : Fin 19, T.testBit r.val = f (pt7 r.val))
    (hncT : ¬ IsConst domain T)
    (hlow : Lower domain roots T lb) :
    ∀ t : ℕ, HasCircuitSize 7 f t → lb ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ roots, Avail mask256 roots v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates roots hfan 0 roots roots rfl hsup0
  set out := (execN C.gates roots).getD C.output 0
  have hout : out &&& domain = T &&& domain := by
    apply Nat.eq_of_testBit_eq; intro r
    rw [Nat.testBit_and, Nat.testBit_and]
    by_cases hlt : r < 19
    · rw [domain_lt ⟨r, hlt⟩, Bool.and_true, Bool.and_true]
      have h1 := execN_bit C.gates roots r (by omega) (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [roots_bits ⟨r, hlt⟩] at h2
      have hgd : ((execN C.gates roots).map (·.testBit r)).getD C.output false =
          out.testBit r := by
        simp only [out, List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates roots)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      exact h2.trans ((hev (pt7 r)).trans (hT ⟨r, hlt⟩).symm)
    · have hd : domain.testBit r = false := by
        apply Nat.testBit_lt_two_pow
        have h64 : domain < 2 ^ 19 := by decide
        exact lt_of_lt_of_le h64 (Nat.pow_le_pow_right (by omega) (by omega))
      rw [hd, Bool.and_false, Bool.and_false]
  have hav_out : Avail mask256 bank out := by
    by_cases hi : C.output < (execN C.gates roots).length
    · exact hsup _ (getD_mem hi)
    · rw [show out = 0 from List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hd63 : domain &&& mask256 = domain := by decide
  have hm256 : mask256 &&& mask256 = mask256 := by decide
  have houtm : (out &&& mask256) &&& domain = T &&& domain := by
    rw [Nat.and_assoc, Nat.and_comm mask256 domain, hd63, hout]
  have hnc_m : ¬ IsConst domain (out &&& mask256) := fun hc => hncT (by rcases hc with h0 | h1; exact Or.inl (houtm.symm.trans h0); exact Or.inr (houtm.symm.trans h1))
  have hnc_256 : ¬ IsConst mask256 out := fun hc => hnc_m (by
    rcases hc with h0 | h1
    · exact Or.inl (by rw [h0]; simp)
    · exact Or.inr (by rw [h1, Nat.and_comm, hd63]))
  obtain ⟨s, ws, hs, _, hws, hrun⟩ := reach_to_run hm256 hnc_256 hr hav_out
  have hws63 : ∀ w ∈ ws, Avail domain roots w := fun w hw => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 (hws w hw)
    exact Or.inr ⟨u, hu, by rw [Nat.and_assoc, Nat.and_comm mask256 domain, hd63]⟩
  obtain ⟨q, next, hq, hav_q, hqp⟩ := contraction hd63 hd63 hnc_m hrun (show NatReach domain roots 0 roots from rfl) hws63
  have hL := hlow q next hq (avail_of_eq houtm hav_q)
  show lb ≤ t
  have : C.gates.length ≤ t := hsz
  omega



def fn (x : Fin 7 → Bool) : Bool := (340256340231860786548923218462890786816 : Nat).testBit (tableIndex x)
theorem target_ok : ∀ r : Fin 19, Parent.target.testBit r.val = fn (pt7 r.val) := by decide +kernel
theorem lower : ∀ t : Nat, HasCircuitSize 7 fn t → 9 ≤ t :=
  lower_to_circuit7 fn Parent.target 9 target_ok (by
    change ¬ (Parent.target &&& domain = 0 ∨ Parent.target &&& domain = domain)
    decide +kernel) low

def wit : Circuit := ⟨[⟨.or, [0,2]⟩, ⟨.and, [2,3]⟩, ⟨.or, [1,8]⟩, ⟨.and, [4,6]⟩, ⟨.and, [5,9]⟩, ⟨.and, [6,7]⟩, ⟨.or, [3,12]⟩, ⟨.or, [10,11]⟩, ⟨.and, [13,14]⟩], 15⟩
set_option maxRecDepth 40000 in
theorem upper : HasCircuitSize 7 fn 9 :=
  ⟨wit, by simp [wit, FanInTwo], by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_106595__k9.Data

theorem PEqualNP.Outside.V_meta_106595__k9 :
  (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340256340231860786548923218462890786816 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 9 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340256340231860786548923218462890786816 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 9 ≤ t) := by
  exact ⟨PEqualNP.Outside.V_meta_106595__k9.Data.upper, PEqualNP.Outside.V_meta_106595__k9.Data.lower⟩
