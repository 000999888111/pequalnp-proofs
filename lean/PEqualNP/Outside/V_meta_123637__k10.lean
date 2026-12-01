import PEqualNP.Defs
import Mathlib.Data.List.Sublists

namespace PEqualNP.Outside.V_meta_123637__k10

open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds

def maskAll : Nat := 2 ^ 25 - 1

def negD (d w : Nat) : Nat := (w ^^^ maskAll) &&& d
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

section RunInd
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
end RunInd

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

theorem maskAll_bit (i : Nat) : maskAll.testBit i = decide (i < 25) := by
  rw [maskAll, Nat.testBit_two_pow_sub_one]

theorem negD_and_sub {d d1 : Nat} (hd : d &&& maskAll = d) (hsub : d &&& d1 = d) (a : Nat) :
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

theorem negD_const {d : Nat} (hd : d &&& maskAll = d) {a : Nat} (hc : IsConst d a) :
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
      simp only [binD, andD, Nat.testBit_and, Nat.zero_testBit] at *
      cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all
    · right; right; apply Nat.eq_of_testBit_eq; intro i
      have h0i := congrArg (fun v => v.testBit i) h0
      simp only [binD, orD, Nat.testBit_and, Nat.testBit_or, Nat.zero_testBit, ite_true] at *
      cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all
  · cases op
    · right; right; apply Nat.eq_of_testBit_eq; intro i
      have h1i := congrArg (fun v => v.testBit i) h1
      simp only [binD, andD, Nat.testBit_and] at *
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
  cases b <;> simp [kept, List.countP_cons]

theorem contraction {d d1 T : Nat} (hd : d &&& maskAll = d) (hsub : d &&& d1 = d)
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
        Or.inr ⟨negD d a, List.mem_cons_self, by rw [negD_and_sub hd hsub a]; simp [negD]⟩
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
        rw [orD_and_sub hsub]; simp [orD]
      · simp only [z1, z0, ite_true, Bool.not_true, Bool.false_eq_true, binD, ite_false]
        rw [andD_and_sub hsub]; simp [andD, Nat.and_assoc]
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

theorem pull_one {d Y k ws} (hd : d &&& maskAll = d) (hnd : ws.Nodup)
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
  have hz_mask : z &&& d = z := by cases op <;> simp [z, binD, andD, orD, Nat.and_assoc]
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
          · simp only [z, binD, Bool.false_eq_true, ite_false]; rw [← andD_mask, ← heq]; simp [andD, a', Nat.and_self]
          · simp only [z, binD, ite_true]; rw [← orD_mask, ← heq]; simp [orD, a']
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

theorem reach_to_run_aux {d : Nat} {roots : List Nat} {p bank} (hd : d &&& maskAll = d)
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
        have ez : binD d op a c &&& d = binD d op a c := by cases op <;> simp [binD, andD, orD, Nat.and_assoc]
        simpa [List.map_cons, ez] using this
      obtain ⟨k1, ws1, hk1, hnd1, hprop1, hsub1, hrun1⟩ := pull_two hnd hprop hrun op ha hc hsub'
      obtain ⟨k2, ws2, hk2, hnd2, hprop2, hsub2, hrun2⟩ := ih hrb hnd1 hprop1 hsub1 hrun1
      exact ⟨k2, ws2, by omega, hnd2, hprop2, hsub2, hrun2⟩

theorem reach_to_run {d : Nat} {roots : List Nat} {T : Nat} {p bank} (hd : d &&& maskAll = d)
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

theorem runD_bits {d y s ws} (hd : d &&& maskAll = d) (h : RunD d y s ws) (i j : Nat)
    (hi : d.testBit i = true) (hj : d.testBit j = true)
    (hw : ∀ w ∈ ws, w.testBit i = w.testBit j) : y.testBit i = y.testBit j := by
  have hmi : maskAll.testBit i = true := by
    have := congrArg (fun v => v.testBit i) hd; simp [Nat.testBit_and, hi] at this; exact this
  have hmj : maskAll.testBit j = true := by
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
theorem getD_mem {xs : List Nat} {i : Nat} (hi : i < xs.length) : xs.getD i 0 ∈ xs := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  exact List.getElem_mem hi
def coversP (pairs : List (Nat × Nat)) (s : Nat) (ws : List Nat) : Bool :=
  if ws.length == s + 1 then
    pairs.all (fun p => ws.any (fun w => !w.testBit p.1 && w.testBit p.2))
  else
    pairs.all (fun p => ws.any (fun w => w.testBit p.1 != w.testBit p.2))

theorem coversP_ok {d T s : Nat} (hd : d &&& maskAll = d)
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

theorem unorientedCov_ok {d T s : Nat} (hd : d &&& maskAll = d)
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
    (f : List Nat → Bool) (hf : ∀ ys, RunD dm y s ys → f ys = true) (cap : Nat) (hcap : s ≤ cap) :
    nextD dm (cap + 2 - ws.length) ws f = true := by
  have ha := p.mem_iff.1 List.mem_cons_self
  have pr : rest.Perm (ws.erase a) := (p.trans (List.perm_cons_erase ha)).cons_inv
  have hh := run_len h; have hl := p.length_eq; simp only [List.length_cons] at hl hh
  have hsl : 1 ≤ cap + 2 - ws.length := by cases save <;> simp [kept] at hh <;> omega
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
  | true => simp [kept] at ht hh; simp [ht, show 2 ≤ cap + 2 - ws.length by omega]

theorem nextD_two_sorted {dm y a b rest} {conj ka kb : Bool} {s ws} (hab : a ≤ b)
    (p : (a :: b :: rest).Perm ws)
    (h0 : (if conj then andD dm a b else orD dm a b) ≠ 0)
    (hd : (if conj then andD dm a b else orD dm a b) ≠ dm)
    (hnm : (if conj then andD dm a b else orD dm a b) ∉ (a :: b :: rest))
    (h : RunD dm y s ((if conj then andD dm a b else orD dm a b) :: kept ka a (kept kb b rest)))
    (f : List Nat → Bool) (hf : ∀ ys, RunD dm y s ys → f ys = true) (cap : Nat) (hcap : s ≤ cap) :
    nextD dm (cap + 2 - ws.length) ws f = true := by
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
    first | (simp [show 2 ≤ cap + 2 - ws.length by omega]) | (simp [show 1 ≤ cap + 2 - ws.length by omega])

theorem nextD_two {dm y a b rest} {conj ka kb : Bool} {s ws} (p : (a :: b :: rest).Perm ws)
    (h0 : (if conj then andD dm a b else orD dm a b) ≠ 0)
    (hd : (if conj then andD dm a b else orD dm a b) ≠ dm)
    (hnm : (if conj then andD dm a b else orD dm a b) ∉ (a :: b :: rest))
    (h : RunD dm y s ((if conj then andD dm a b else orD dm a b) :: kept ka a (kept kb b rest)))
    (f : List Nat → Bool) (hf : ∀ ys, RunD dm y s ys → f ys = true) (cap : Nat) (hcap : s ≤ cap) :
    nextD dm (cap + 2 - ws.length) ws f = true := by
  rcases le_total a b with hab | hba
  · exact nextD_two_sorted hab p h0 hd hnm h f hf cap hcap
  · have he : (if conj then andD dm a b else orD dm a b) = (if conj then andD dm b a else orD dm b a) := by
      cases conj <;> simp [andD, orD, Nat.and_comm, Nat.or_comm]
    have hnm' : (if conj then andD dm b a else orD dm b a) ∉ (b :: a :: rest) := by
      rw [← he]; intro hm; exact hnm ((List.Perm.swap _ _ _).mem_iff.1 hm)
    apply nextD_two_sorted (conj := conj) (ka := kb) (kb := ka) hba ((List.Perm.swap _ _ _).trans p)
      (he ▸ h0) (he ▸ hd) hnm' _ f hf cap hcap
    rw [he] at h; apply Run.perm (List.Perm.cons _ ?_) h
    cases ka <;> cases kb <;> simp [kept]; exact List.Perm.swap _ _ _

theorem nextD_complete {dm y t ws} (h : RunD dm y t ws) :
    ∀ s, t = s + 1 → ∀ zs, ws.Perm zs → ∀ f : List Nat → Bool,
      (∀ ys, RunD dm y s ys → f ys = true) → ∀ cap, s ≤ cap →
      nextD dm (cap + 2 - zs.length) zs f = true := by
  induction h using Run.fold with
  | done => simp
  | perm p _ ih => intro s he zs q; exact ih s he zs (p.trans q)
  | one save h0 hd hnm h _ => intro s he zs p f hf; cases he; exact nextD_one p h0 hd hnm h f hf
  | two conj ka kb h0 hd hnm h _ => intro s he zs p f hf; cases he; exact nextD_two p h0 hd hnm h f hf
def gvN (w : List Nat) (g : Gate) : Nat :=
  match g.op with
  | .and => g.inputs.foldr (fun i acc => andD maskAll (w.getD i 0) acc) maskAll
  | .or  => g.inputs.foldr (fun i acc => orD maskAll (w.getD i 0) acc) 0
  | .not => match g.inputs with | [] => maskAll | i :: _ => negD maskAll (w.getD i 0)
  | _ => 0

def execN (gs : List Gate) (w : List Nat) : List Nat :=
  gs.foldl (fun l g => l ++ [gvN l g]) w

theorem gvN_bit (w : List Nat) (g : Gate) (r : Nat) (hr : r < 25)
    (hop : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    (gvN w g).testBit r = g.op.eval (g.inputs.map fun i => (w.map (·.testBit r)).getD i false) := by
  have hm : maskAll.testBit r = true := by simp [maskAll_bit, hr]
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

theorem execN_bit (gs : List Gate) (w : List Nat) (r : Nat) (hr : r < 25)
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
    ∀ (p : Nat) (w bank : List Nat), NatReach maskAll roots p bank →
      (∀ v ∈ w, Avail maskAll bank v) →
      ∃ p' bank', p' ≤ p + gs.length ∧ NatReach maskAll roots p' bank' ∧
        ∀ v ∈ execN gs w, Avail maskAll bank' v := by
  induction gs with
  | nil => intro p w bank hr hsup; exact ⟨p, bank, by omega, hr, hsup⟩
  | cons g gs ih =>
    intro p w bank hr hsup
    have hav_gd : ∀ i, Avail maskAll bank (w.getD i 0) := by
      intro i; by_cases hi : i < w.length
      · exact hsup _ (getD_mem hi)
      · rw [List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))

    have hstep : ∃ p1 bank1, p1 ≤ p + 1 ∧ NatReach maskAll roots p1 bank1 ∧
        (∀ v ∈ w ++ [gvN w g], Avail maskAll bank1 v) := by
      have hg := hfan g List.mem_cons_self
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
      obtain ⟨hop, hlen⟩ := hg
      have hand_m : ∀ a, andD maskAll a maskAll &&& maskAll = a &&& maskAll := fun a => by
        simp [andD]
      have hor_0 : ∀ a, orD maskAll a 0 &&& maskAll = a &&& maskAll := fun a => by
        simp [orD]
      have lift_w : ∀ z, (∀ v ∈ w, Avail maskAll (z :: bank) v) := fun z v hv => avail_cons z v (hsup v hv)
      rcases hop with h | h | h
      · rcases hgi : g.inputs with _ | ⟨i, _ | ⟨j, _ | ⟨k, l⟩⟩⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; exact Or.inl (Or.inr (by simp [gvN, h, hgi]))⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi, List.foldr_cons, List.foldr_nil]
              exact avail_of_eq (hand_m _).symm (hav_gd i)⟩
        · refine ⟨p + 1, binD maskAll false (w.getD i 0) (w.getD j 0) :: bank, le_rfl,
            Or.inr ⟨bank, _, _, false, rfl, hr, hav_gd i, hav_gd j⟩, fun v hv => ?_⟩
          rcases List.mem_append.1 hv with hv | hv; · exact lift_w _ v hv
          · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi, List.foldr_cons, List.foldr_nil]
            exact Or.inr ⟨_, List.mem_cons_self, by simp [binD, andD, Nat.and_assoc]⟩
        · rw [hgi] at hlen; simp at hlen
      · rcases hgi : g.inputs with _ | ⟨i, _ | ⟨j, _ | ⟨k, l⟩⟩⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; exact Or.inl (Or.inl (by simp [gvN, h, hgi]))⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi, List.foldr_cons, List.foldr_nil]
              exact avail_of_eq (hor_0 _).symm (hav_gd i)⟩
        · refine ⟨p + 1, binD maskAll true (w.getD i 0) (w.getD j 0) :: bank, le_rfl,
            Or.inr ⟨bank, _, _, true, rfl, hr, hav_gd i, hav_gd j⟩, fun v hv => ?_⟩
          rcases List.mem_append.1 hv with hv | hv; · exact lift_w _ v hv
          · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi, List.foldr_cons, List.foldr_nil]
            exact Or.inr ⟨_, List.mem_cons_self, by apply Nat.eq_of_testBit_eq; intro r; simp [binD, orD]; cases maskAll.testBit r <;> simp⟩
        · rw [hgi] at hlen; simp at hlen
      · rcases hgi : g.inputs with _ | ⟨i, l⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; exact Or.inl (Or.inr (by simp [gvN, h, hgi]))⟩
        · refine ⟨p + 1, negD maskAll (w.getD i 0) :: bank, le_rfl,
            Or.inl ⟨bank, _, rfl, hr, hav_gd i⟩, fun v hv => ?_⟩
          rcases List.mem_append.1 hv with hv | hv; · exact lift_w _ v hv
          · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi]; exact Or.inr ⟨_, List.mem_cons_self, rfl⟩
    obtain ⟨p1, bank1, hp1, hr1, hsup1⟩ := hstep
    obtain ⟨p2, bank2, hp2, hr2, hsup2⟩ := ih (fun g' hg' => hfan g' (List.mem_cons_of_mem _ hg')) p1 _ bank1 hr1 hsup1
    exact ⟨p2, bank2, by simp; omega, hr2, hsup2⟩

def goal : Nat := 9673922

structure Entry where
  dom : Nat
  budget : Nat
  roots : List Nat

def Valid (e : Entry) : Prop := Lower e.dom e.roots goal (e.budget + 1)

def cutOK (d k : Nat) (ws : List Nat) (e : Entry) : Bool :=
  e.dom &&& d == e.dom && e.dom &&& maskAll == e.dom &&
  !isConstB e.dom goal && decide (k < e.budget + 1 + ws.countP (isConstB e.dom)) &&
  ws.all (availB e.dom e.roots)

theorem cut_no {d k s ws e} (he : Valid e) (hk : s ≤ k)
    (hc : cutOK d k ws e = true) : ¬ RunD d (goal &&& d) s ws := by
  intro hrun
  simp only [cutOK, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', decide_eq_true_eq,
    List.all_eq_true] at hc
  obtain ⟨⟨⟨⟨hsub, hd⟩, hnc⟩, hlt⟩, hav⟩ := hc
  have eqm : (goal &&& d) &&& e.dom = goal &&& e.dom := by
    rw [Nat.and_assoc, Nat.and_comm d _, hsub]
  have hnc' : ¬ IsConst e.dom (goal &&& d) := by
    intro h
    have h' : IsConst e.dom goal := by simpa only [IsConst, eqm] using h
    rw [(isConstB_iff _ _).2 h'] at hnc; contradiction
  obtain ⟨q, bank, hr, ha, hle⟩ := contraction hd hsub hnc' hrun
    (p := 0) (roots := e.roots) (bank := e.roots) rfl
    (fun w hw => (availB_iff _ _ _).1 (hav w hw))
  have hlo := he q bank hr (avail_of_eq eqm ha)
  omega

def pairsOf (d : Nat) : List (Nat × Nat) :=
  ((List.range 25).filter (fun i => d.testBit i && !goal.testBit i)).flatMap fun i =>
    ((List.range 25).filter (fun j => d.testBit j && goal.testBit j)).map (i, ·)

theorem pairs_ok (d : Nat) :
    (pairsOf d).all (fun p => d.testBit p.1 && d.testBit p.2 &&
      !(goal &&& d).testBit p.1 && (goal &&& d).testBit p.2) = true := by
  apply List.all_eq_true.2
  rintro p hp
  obtain ⟨i, hi, hm⟩ := List.mem_flatMap.1 hp
  obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hm
  simp only [List.mem_filter, Bool.and_eq_true, Bool.not_eq_true'] at hi hj
  simp [hi.2.1, hi.2.2, hj.2.1, hj.2.2]

theorem covers_more {d s k ws} (hd : d &&& maskAll = d) (hsk : s ≤ k)
    (h : RunD d (goal &&& d) s ws) : coversP (pairsOf d) k ws = true := by
  by_cases hlen : ws.length = k + 1
  · have := run_len h
    have he : s = k := by omega
    exact he ▸ coversP_ok hd _ (pairs_ok d) h
  · simpa only [coversP, beq_iff_eq, hlen, ite_false, unorientedCov] using
      unorientedCov_ok hd _ (pairs_ok d) h

def possible (d : Nat) (ps : List (Nat × Nat)) (cuts : List Entry) :
    Nat → List Nat → Bool
  | 0, ws => ws == [goal &&& d]
  | k + 1, ws =>
    ws == [goal &&& d] ||
    (decide (ws.length ≤ k + 2) && coversP ps (k+1) ws &&
      !(cuts.any (cutOK d (k+1) ws)) &&
      nextD d (k+2-ws.length) ws (possible d ps cuts k))

theorem possible_ok {d : Nat} (hd : d &&& maskAll = d) (cuts : List Entry)
    (vc : ∀ e ∈ cuts, Valid e) (k s : Nat) (ws : List Nat)
    (hs : s ≤ k) (h : RunD d (goal &&& d) s ws) :
    possible d (pairsOf d) cuts k ws = true := by
  induction k generalizing s ws with
  | zero =>
    have ht : s = 0 := by omega
    simp [possible, zero_done h ht]
  | succ k ih =>
    cases s with
    | zero => simp [possible, zero_done h rfl]
    | succ s =>
      have hlen := run_len h
      have hn : cuts.any (cutOK d (k+1) ws) = false := by
        apply List.any_eq_false.2
        intro e he; exact fun hc => cut_no (vc e he) hs hc h
      rw [possible, Bool.or_eq_true]; right
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true']
      refine ⟨⟨⟨by omega, covers_more hd hs h⟩, hn⟩, ?_⟩
      exact nextD_complete h s rfl ws (.refl _) _ (fun ys hy => ih s ys (by omega) hy) k (by omega)

def checkEntry (e : Entry) (cs : List Entry) : Bool :=
  e.dom &&& maskAll == e.dom && !isConstB e.dom goal &&
  decide e.roots.Nodup && (e.roots.map (· &&& e.dom) == e.roots) &&
  e.roots.sublists.all (fun ws => !(possible e.dom (pairsOf e.dom) cs e.budget ws))

theorem entry_ok {e : Entry} {cs : List Entry} (hcs : ∀ c ∈ cs, Valid c)
    (hc : checkEntry e cs = true) : Valid e := by
  simp only [checkEntry, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.not_eq_true',
    List.all_eq_true] at hc
  obtain ⟨⟨⟨⟨hd, hnc⟩, hnd⟩, hmask⟩, htab⟩ := hc
  intro p bank hr ha
  by_contra! hsmall
  have hnc' : ¬ IsConst e.dom goal := by
    intro hh; rw [(isConstB_iff _ _).2 hh] at hnc; contradiction
  obtain ⟨s, ws, hs, hws, hsub, hrun⟩ := reach_to_run hd hnc' hr ha
  rw [hmask] at hsub
  let zs := e.roots.filter (fun x => decide (x ∈ ws))
  have hp : ws.Perm zs := by
    refine (List.perm_ext_iff_of_nodup hws (hnd.filter _)).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun h => ⟨hsub x h, h⟩, And.right⟩
  have he := htab zs (List.mem_sublists.2 List.filter_sublist)
  have hy := possible_ok hd cs hcs e.budget s zs (by omega) (Run.perm hp hrun)
  rw [hy] at he; contradiction

structure Fact where
  e : Entry
  ok : Valid e

def certify (e : Entry) (cs : List Fact) (h : checkEntry e (cs.map Fact.e) = true) : Fact :=
  ⟨e, entry_ok (fun _ hm => by obtain ⟨v, _, rfl⟩ := List.mem_map.1 hm; exact v.ok) h⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def f0 : Fact := certify ⟨3145731, 2, [3, 1048577]⟩ [] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def f1 : Fact := certify ⟨3145731, 2, [3, 2097154]⟩ [] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def f2 : Fact := certify ⟨3145731, 2, [1048577, 3145728]⟩ [] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def f3 : Fact := certify ⟨3145731, 2, [2097154, 3145728]⟩ [] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def f4 : Fact := certify ⟨3145824, 2, [1048608, 3145728]⟩ [] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def f5 : Fact := certify ⟨5243040, 2, [160, 1048608]⟩ [] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def f6 : Fact := certify ⟨5243040, 2, [1048608, 5242880]⟩ [] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def f7 : Fact := certify ⟨5285, 3, [5, 160, 4228]⟩ [] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def f8 : Fact := certify ⟨19475, 3, [19, 1025, 17425]⟩ [] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def f9 : Fact := certify ⟨21525, 3, [21, 1025, 17425]⟩ [] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def f10 : Fact := certify ⟨21525, 3, [21, 4100, 20500]⟩ [] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def f11 : Fact := certify ⟨33815, 3, [4, 6, 23]⟩ [] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def f12 : Fact := certify ⟨34485, 3, [21, 132, 693]⟩ [] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def f13 : Fact := certify ⟨101475, 3, [96, 33825, 101472]⟩ [] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def f14 : Fact := certify ⟨164005, 3, [5, 160, 131204]⟩ [] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def f15 : Fact := certify ⟨169125, 3, [5, 160, 135300]⟩ [] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def f16 : Fact := certify ⟨169125, 3, [160, 165, 33825]⟩ [] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def f17 : Fact := certify ⟨169637, 3, [5, 135300, 135844]⟩ [] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def f18 : Fact := certify ⟨236551, 3, [7, 135172, 202758]⟩ [] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def f19 : Fact := certify ⟨642067, 3, [19, 33793, 574481]⟩ [] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def f20 : Fact := certify ⟨642656, 3, [608, 33824, 575008]⟩ [] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def f21 : Fact := certify ⟨676500, 3, [640, 660, 541200]⟩ [] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def f22 : Fact := certify ⟨688149, 3, [21, 32769, 557073]⟩ [] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def f23 : Fact := certify ⟨688149, 3, [21, 131076, 655380]⟩ [] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def f24 : Fact := certify ⟨709653, 3, [21, 33793, 574464]⟩ [] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def f25 : Fact := certify ⟨709653, 3, [21, 33793, 574481]⟩ [] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def f26 : Fact := certify ⟨709653, 3, [21, 33813, 574481]⟩ [] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def f27 : Fact := certify ⟨709653, 3, [21, 135172, 675840]⟩ [] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def f28 : Fact := certify ⟨709653, 3, [21, 135172, 675860]⟩ [] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def f29 : Fact := certify ⟨709653, 3, [21, 135189, 675860]⟩ [] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def f30 : Fact := certify ⟨709653, 3, [33793, 33813, 135189]⟩ [] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def f31 : Fact := certify ⟨709653, 3, [33813, 135172, 135189]⟩ [] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def f32 : Fact := certify ⟨709653, 3, [33813, 135189]⟩ [] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def f33 : Fact := certify ⟨710325, 3, [33845, 135300, 709632]⟩ [] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def f34 : Fact := certify ⟨3145731, 3, [3, 1048577]⟩ [] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def f35 : Fact := certify ⟨3145731, 3, [3, 1048577, 2097154]⟩ [] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def f36 : Fact := certify ⟨3145731, 3, [3, 1048577, 3145728]⟩ [] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def f37 : Fact := certify ⟨3145731, 3, [3, 2097154]⟩ [] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def f38 : Fact := certify ⟨3145731, 3, [3, 2097154, 3145728]⟩ [] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def f39 : Fact := certify ⟨3145731, 3, [1048577, 2097154, 3145728]⟩ [] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def f40 : Fact := certify ⟨3145731, 3, [1048577, 3145728]⟩ [] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def f41 : Fact := certify ⟨3145731, 3, [2097154, 3145728]⟩ [] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def f42 : Fact := certify ⟨3145824, 3, [1048608, 2097216, 3145728]⟩ [] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def f43 : Fact := certify ⟨3145824, 3, [1048608, 3145728]⟩ [] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def f44 : Fact := certify ⟨3145824, 3, [2097216, 3145728]⟩ [] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def f45 : Fact := certify ⟨3148803, 3, [3, 1049601, 3145728]⟩ [] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def f46 : Fact := certify ⟨3148803, 3, [3, 2099202, 3145728]⟩ [] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def f47 : Fact := certify ⟨3247107, 3, [3, 101379, 1082369]⟩ [] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def f48 : Fact := certify ⟨3247107, 3, [3, 1082369, 3145728]⟩ [] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def f49 : Fact := certify ⟨3247107, 3, [3, 1082369, 3179521]⟩ [] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def f50 : Fact := certify ⟨3247107, 3, [3, 2164738, 3145728]⟩ [] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def f51 : Fact := certify ⟨3247107, 3, [2164738, 3145728, 3247104]⟩ [] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def f52 : Fact := certify ⟨3247200, 3, [96, 1082400, 3145728]⟩ [] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def f53 : Fact := certify ⟨4329494, 3, [22, 4194304, 4194306]⟩ [] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def f54 : Fact := certify ⟨4329604, 3, [4, 132, 4194436]⟩ [] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def f55 : Fact := certify ⟨4329604, 3, [132, 4194304, 4194432]⟩ [] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def f56 : Fact := certify ⟨4329604, 3, [132, 4194432]⟩ [] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def f57 : Fact := certify ⟨5243040, 3, [160, 1048608]⟩ [] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def f58 : Fact := certify ⟨5243040, 3, [160, 1048608, 5242880]⟩ [] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def f59 : Fact := certify ⟨5243040, 3, [1048608, 5242880]⟩ [] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def f60 : Fact := certify ⟨5248005, 3, [5, 1049601, 5242880]⟩ [] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def f61 : Fact := certify ⟨5406725, 3, [5, 1081345, 5242880]⟩ [] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def f62 : Fact := certify ⟨5411845, 3, [5, 1082369, 5242880]⟩ [] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def f63 : Fact := certify ⟨5411845, 3, [5, 1082369, 5276673]⟩ [] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def f64 : Fact := certify ⟨5412000, 3, [160, 169120, 1082400]⟩ [] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def f65 : Fact := certify ⟨5412000, 3, [160, 1082400, 5242880]⟩ [] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def f66 : Fact := certify ⟨5412000, 3, [160, 4329600, 5242880]⟩ [] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def f67 : Fact := certify ⟨6297606, 3, [6, 2099202, 6291456]⟩ [] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def f68 : Fact := certify ⟨6494214, 3, [6, 2164738, 6291456]⟩ [] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def f69 : Fact := certify ⟨10485770, 3, [10, 2097154]⟩ [] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def f70 : Fact := certify ⟨10485770, 3, [10, 2097154, 10485760]⟩ [] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def f71 : Fact := certify ⟨10485770, 3, [2097154, 10485760]⟩ [] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def f72 : Fact := certify ⟨10486080, 3, [2097216, 10485760]⟩ [] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def f73 : Fact := certify ⟨10496000, 3, [2099200, 8396800, 10485760]⟩ [] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def f74 : Fact := certify ⟨10496000, 3, [2099200, 10485760]⟩ [] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def f75 : Fact := certify ⟨10496000, 3, [8396800, 10485760]⟩ [] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def f76 : Fact := certify ⟨10813440, 3, [2162688, 8650752, 10485760]⟩ [] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def f77 : Fact := certify ⟨10813440, 3, [2162688, 10485760]⟩ [] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def f78 : Fact := certify ⟨10813440, 3, [8650752, 10485760]⟩ [] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def f79 : Fact := certify ⟨10823680, 3, [337920, 2164736]⟩ [] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def f80 : Fact := certify ⟨10823680, 3, [337920, 2164736, 8658944]⟩ [] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def f81 : Fact := certify ⟨10823680, 3, [337920, 2164736, 10485760]⟩ [] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def f82 : Fact := certify ⟨10823680, 3, [337920, 8658944]⟩ [] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def f83 : Fact := certify ⟨10823680, 3, [337920, 8658944, 10485760]⟩ [] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def f84 : Fact := certify ⟨10823680, 3, [2164736, 8658944, 10485760]⟩ [] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def f85 : Fact := certify ⟨10823680, 3, [2164736, 10485760]⟩ [] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def f86 : Fact := certify ⟨10823680, 3, [2164736, 10485760, 10756096]⟩ [] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def f87 : Fact := certify ⟨10823680, 3, [8658944, 10485760]⟩ [] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def f88 : Fact := certify ⟨12595200, 3, [8396800, 12582912]⟩ [] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def f89 : Fact := certify ⟨12976128, 3, [8650752, 12582912]⟩ [] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def f90 : Fact := certify ⟨12988416, 3, [405504, 8658944]⟩ [] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def f91 : Fact := certify ⟨12988416, 3, [405504, 8658944, 12582912]⟩ [] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def f92 : Fact := certify ⟨12988416, 3, [4329472, 8658944, 12582912]⟩ [] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def f93 : Fact := certify ⟨12988416, 3, [4329472, 12582912]⟩ [] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def f94 : Fact := certify ⟨12988416, 3, [8658944, 12582912]⟩ [] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def f95 : Fact := certify ⟨18893843, 3, [19, 1025, 19456, 2099202]⟩ [] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def f96 : Fact := certify ⟨19922963, 3, [19, 1048577, 2097154]⟩ [] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def f97 : Fact := certify ⟨19922963, 3, [19, 1048577, 17825809]⟩ [] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def f98 : Fact := certify ⟨19922963, 3, [19, 2097154, 18874386]⟩ [] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def f99 : Fact := certify ⟨19922963, 3, [1048577, 2097154, 19922944]⟩ [] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def f100 : Fact := certify ⟨19922963, 3, [1048577, 17825809, 19922944]⟩ [] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def f101 : Fact := certify ⟨19922963, 3, [2097154, 18874386, 19922944]⟩ [] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def f102 : Fact := certify ⟨19923552, 3, [608, 1048608, 2097216]⟩ [] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def f103 : Fact := certify ⟨19923552, 3, [1048608, 2097216, 19922944]⟩ [] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def f104 : Fact := certify ⟨19923552, 3, [2097216, 18874944, 19922944]⟩ [] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def f105 : Fact := certify ⟨19942417, 3, [19456, 1049601, 2099200, 19922944]⟩ [] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def f106 : Fact := certify ⟨19956755, 3, [19, 1082369, 2097154]⟩ [] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def f107 : Fact := certify ⟨20564992, 3, [2164736, 19482624, 19922944]⟩ [] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def f108 : Fact := certify ⟨20564992, 3, [2164736, 19482624, 19956736]⟩ [] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def f109 : Fact := certify ⟨22020768, 3, [672, 1048608, 4194432]⟩ [] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def f110 : Fact := certify ⟨22020768, 3, [1048608, 4194432, 22020096]⟩ [] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def f111 : Fact := certify ⟨22155285, 3, [21, 1048577, 22020096]⟩ [] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def f112 : Fact := certify ⟨22189061, 3, [5, 1082369, 22020096]⟩ [] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def f113 : Fact := certify ⟨23271430, 3, [6, 23068672, 23136258]⟩ [] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def f114 : Fact := certify ⟨23812096, 3, [2164736, 19482624, 23068672]⟩ [] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def f115 : Fact := certify ⟨23812096, 3, [4329472, 23136256, 23203840]⟩ [] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def f116 : Fact := certify ⟨23812096, 3, [23136256, 23203840]⟩ [] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def f117 : Fact := certify ⟨24184832, 3, [4194304, 5242880, 24117248]⟩ [] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def f118 : Fact := certify ⟨22197, 4, [21, 672, 1057, 4228]⟩ [] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def f119 : Fact := certify ⟨22197, 4, [21, 1057, 4228, 4772]⟩ [] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def f120 : Fact := certify ⟨22197, 4, [672, 693, 1057, 4228]⟩ [] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def f121 : Fact := certify ⟨23575, 4, [23, 1025, 4100, 6150]⟩ [] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def f122 : Fact := certify ⟨236775, 4, [7, 224, 33825, 135300]⟩ [] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def f123 : Fact := certify ⟨688821, 4, [21, 672, 32801, 131204]⟩ [] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def f124 : Fact := certify ⟨688821, 4, [21, 32801, 131204, 131748]⟩ [] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def f125 : Fact := certify ⟨688821, 4, [672, 693, 32801, 131204]⟩ [] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def f126 : Fact := certify ⟨710325, 4, [21, 672, 33825, 135300]⟩ [] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def f127 : Fact := certify ⟨710325, 4, [21, 672, 33825, 135317]⟩ [] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def f128 : Fact := certify ⟨710325, 4, [21, 672, 33845, 135300]⟩ [] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def f129 : Fact := certify ⟨710325, 4, [21, 693, 33825, 135300]⟩ [] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def f130 : Fact := certify ⟨710325, 4, [21, 33825, 135300, 135844]⟩ [] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def f131 : Fact := certify ⟨710325, 4, [21, 33825, 135317, 135861]⟩ [] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def f132 : Fact := certify ⟨710325, 4, [21, 33845, 135300, 135844]⟩ [] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def f133 : Fact := certify ⟨710325, 4, [672, 693, 33825, 135300]⟩ [] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def f134 : Fact := certify ⟨710325, 4, [672, 693, 33825, 135317]⟩ [] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def f135 : Fact := certify ⟨710325, 4, [672, 693, 34465, 135300]⟩ [] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def f136 : Fact := certify ⟨710325, 4, [672, 693, 34485, 135300]⟩ [] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def f137 : Fact := certify ⟨710325, 4, [693, 33825, 34465, 135300]⟩ [] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def f138 : Fact := certify ⟨710325, 4, [693, 33825, 135300, 709653]⟩ [] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def f139 : Fact := certify ⟨710325, 4, [693, 34465, 135300]⟩ [] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def f140 : Fact := certify ⟨777239, 4, [4, 23, 33793, 202758]⟩ [] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def f141 : Fact := certify ⟨777239, 4, [23, 33793, 135172, 202758]⟩ [] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def f142 : Fact := certify ⟨777239, 4, [23, 33793, 202758, 642067]⟩ [] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def f143 : Fact := certify ⟨777239, 4, [23, 135172, 202758, 743446]⟩ [] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def f144 : Fact := certify ⟨777239, 4, [33793, 135172, 202758, 777216]⟩ [] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def f145 : Fact := certify ⟨1758901, 4, [21, 672, 135300, 1082401]⟩ [] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def f146 : Fact := certify ⟨3148803, 4, [3, 2099202, 3145728]⟩ [] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def f147 : Fact := certify ⟨3244035, 4, [3, 2162690, 3145728]⟩ [] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def f148 : Fact := certify ⟨3247107, 4, [3, 1082369, 3145728]⟩ [] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def f149 : Fact := certify ⟨3247107, 4, [3, 1082369, 3145728, 3213314]⟩ [] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def f150 : Fact := certify ⟨3247107, 4, [3, 2164738, 3145728]⟩ [] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def f151 : Fact := certify ⟨3247107, 4, [3, 2164738, 3145728, 3213314]⟩ [] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def f152 : Fact := certify ⟨3247200, 4, [96, 1082400, 3145728]⟩ [] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def f153 : Fact := certify ⟨3247200, 4, [96, 2164800, 3145728]⟩ [] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def f154 : Fact := certify ⟨3517451, 4, [11, 1082369, 2164738, 3145728]⟩ [] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def f155 : Fact := certify ⟨5412000, 4, [160, 1082400, 5242880]⟩ [] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def f156 : Fact := certify ⟨5412000, 4, [160, 1082400, 5242880, 5378176]⟩ [] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def f157 : Fact := certify ⟨5412000, 4, [160, 4329600, 5242880]⟩ [] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def f158 : Fact := certify ⟨5412005, 4, [160, 165, 4329604, 5242880]⟩ [] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def f159 : Fact := certify ⟨11906048, 4, [371712, 2164736, 8658944]⟩ [] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def f160 : Fact := certify ⟨11906048, 4, [2164736, 8658944, 11534336]⟩ [] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def f161 : Fact := certify ⟨19942419, 4, [19, 19456, 1049601, 2099202, 19922944]⟩ [f96, f99] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def f162 : Fact := certify ⟨19942419, 4, [19, 19456, 1049601, 2099202, 19924994]⟩ [f96] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def f163 : Fact := certify ⟨19942419, 4, [19, 19456, 1049601, 19922944, 19924994]⟩ [] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def f164 : Fact := certify ⟨19942419, 4, [19, 19456, 1049601, 19924994]⟩ [] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def f165 : Fact := certify ⟨19942419, 4, [19, 19456, 1049619, 2099202]⟩ [] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def f166 : Fact := certify ⟨19942419, 4, [19, 19456, 1049619, 2099202, 19922944]⟩ [] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def f167 : Fact := certify ⟨19942419, 4, [19, 1049601, 1068033, 2099202]⟩ [] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def f168 : Fact := certify ⟨19942419, 4, [19, 1049601, 2099202, 19923969]⟩ [] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def f169 : Fact := certify ⟨19942419, 4, [19, 1049601, 19922944, 19924994]⟩ [] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def f170 : Fact := certify ⟨19942419, 4, [19, 1049619, 2099202, 19922944]⟩ [] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def f171 : Fact := certify ⟨19942419, 4, [19456, 1049601, 1049619, 2099202, 19922944]⟩ [f99] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def f172 : Fact := certify ⟨19942419, 4, [19456, 1049601, 19922944, 19924994]⟩ [] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def f173 : Fact := certify ⟨19942419, 4, [19456, 1049619, 2099202, 19922944]⟩ [] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def f174 : Fact := certify ⟨19942419, 4, [1049601, 2099202, 2099219, 19922944]⟩ [] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def f175 : Fact := certify ⟨19942419, 4, [1049601, 2099202, 2116610, 19922944]⟩ [] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def f176 : Fact := certify ⟨20565011, 4, [19, 642048, 1082369, 2164738, 19922944]⟩ [f96, f99] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def f177 : Fact := certify ⟨20565011, 4, [19, 1082369, 2164738, 19922944]⟩ [] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def f178 : Fact := certify ⟨20565011, 4, [19, 1082369, 2164738, 19956737]⟩ [] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def f179 : Fact := certify ⟨20565011, 4, [19, 1082369, 19922944, 19990530]⟩ [] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def f180 : Fact := certify ⟨20565011, 4, [19, 1082369, 19922963, 19990530]⟩ [] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def f181 : Fact := certify ⟨20565011, 4, [19, 1082369, 19956737, 19990530]⟩ [] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def f182 : Fact := certify ⟨20565011, 4, [19, 1082387, 2164738, 19922944]⟩ [] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def f183 : Fact := certify ⟨20565011, 4, [19, 1082387, 2164738, 19956737]⟩ [] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def f184 : Fact := certify ⟨20565011, 4, [19, 1082387, 19922944, 19990530]⟩ [] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def f185 : Fact := certify ⟨20565011, 4, [1082369, 2164738, 2164755, 19922944]⟩ [] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def f186 : Fact := certify ⟨20565011, 4, [1082369, 19922944, 19922963, 19990530]⟩ [] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def f187 : Fact := certify ⟨20565011, 4, [1082369, 19922944, 19990530, 19990547]⟩ [] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def f188 : Fact := certify ⟨20565011, 4, [1082387, 2164738, 19922944, 19922963]⟩ [] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def f189 : Fact := certify ⟨20565600, 4, [32, 1082400, 2164800, 19922944]⟩ [] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def f190 : Fact := certify ⟨20565600, 4, [608, 1082400, 2164800, 19922944]⟩ [] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def f191 : Fact := certify ⟨20565600, 4, [608, 1082400, 2164800, 19956768]⟩ [] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def f192 : Fact := certify ⟨20565600, 4, [608, 1082400, 19922944, 19990592]⟩ [] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def f193 : Fact := certify ⟨20565600, 4, [1082400, 2164800, 2165344, 19922944]⟩ [] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def f194 : Fact := certify ⟨22020789, 4, [672, 1048609, 4194453]⟩ [] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def f195 : Fact := certify ⟨22020789, 4, [1048609, 1048629, 4194436, 22020096]⟩ [] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def f196 : Fact := certify ⟨22020789, 4, [1048629, 4194436, 22020096]⟩ [] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def f197 : Fact := certify ⟨22041621, 4, [21, 1049601, 4198404, 22020096]⟩ [] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def f198 : Fact := certify ⟨22041621, 4, [21, 1049601, 4198404, 22021121]⟩ [] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def f199 : Fact := certify ⟨22041621, 4, [21, 1049601, 4198421, 22020096]⟩ [] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def f200 : Fact := certify ⟨22041621, 4, [21, 1049601, 22020096, 22024196]⟩ [] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def f201 : Fact := certify ⟨22042272, 4, [672, 1049632, 4198528, 22020096]⟩ [] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def f202 : Fact := certify ⟨22708245, 4, [21, 1081345, 4325380, 22020096]⟩ [] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def f203 : Fact := certify ⟨22708245, 4, [21, 1081345, 4325380, 22052865]⟩ [] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def f204 : Fact := certify ⟨22708896, 4, [672, 1081376, 4325504, 22020096]⟩ [] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def f205 : Fact := certify ⟨22729749, 4, [21, 1082369, 4329476, 22020096]⟩ [] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def f206 : Fact := certify ⟨22729749, 4, [21, 1082369, 4329476, 22020117]⟩ [] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def f207 : Fact := certify ⟨22729749, 4, [21, 1082369, 4329476, 22053889]⟩ [] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def f208 : Fact := certify ⟨22729749, 4, [21, 1082369, 4329476, 22053909]⟩ [] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def f209 : Fact := certify ⟨22729749, 4, [21, 1082369, 4329493, 22020096]⟩ [] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def f210 : Fact := certify ⟨22729749, 4, [21, 1082369, 4329493, 22053889]⟩ [] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def f211 : Fact := certify ⟨22729749, 4, [21, 1082369, 22020096, 22155268]⟩ [] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def f212 : Fact := certify ⟨22729749, 4, [21, 1082369, 22020117, 22155268]⟩ [] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def f213 : Fact := certify ⟨22729749, 4, [21, 1082369, 22053889, 22155268]⟩ [] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def f214 : Fact := certify ⟨22729749, 4, [21, 1082389, 4329476, 22020096]⟩ [] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def f215 : Fact := certify ⟨22729749, 4, [21, 1082389, 4329476, 22053889]⟩ [] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def f216 : Fact := certify ⟨22729749, 4, [21, 1082389, 4329476, 22053909]⟩ [] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def f217 : Fact := certify ⟨22729749, 4, [1082369, 4329476, 22020117, 22155268]⟩ [] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def f218 : Fact := certify ⟨22729749, 4, [1082369, 22020117, 22155268]⟩ [] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def f219 : Fact := certify ⟨22730293, 4, [565, 1082401, 4329476, 22020096]⟩ [] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def f220 : Fact := certify ⟨22730400, 4, [672, 1082400, 4329600, 22020096]⟩ [] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def f221 : Fact := certify ⟨22730400, 4, [672, 1082400, 22020096, 22155392]⟩ [] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def f222 : Fact := certify ⟨23069398, 4, [22, 2097218, 23068672, 23068804]⟩ [] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def f223 : Fact := certify ⟨23069398, 4, [22, 4194436, 23068672, 23068738]⟩ [] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def f224 : Fact := certify ⟨23069431, 4, [23, 2097218, 4194436, 23068672]⟩ [] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def f225 : Fact := certify ⟨23812118, 4, [22, 2164738, 4329476, 23068672]⟩ [] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def f226 : Fact := certify ⟨23812118, 4, [22, 4329476, 23068672, 23136258]⟩ [] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def f227 : Fact := certify ⟨23812118, 4, [22, 23068672, 23136258, 23203844]⟩ [f116] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def f228 : Fact := certify ⟨23812118, 4, [2164738, 4329494, 23068672, 23068694]⟩ [] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def f229 : Fact := certify ⟨23812855, 4, [23, 2164802, 4329604, 23068672]⟩ [] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def f230 : Fact := certify ⟨24140800, 4, [2099200, 4198400, 5248000, 24117248]⟩ [] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def f231 : Fact := certify ⟨24894487, 4, [777239, 1082369, 2164738, 4329476, 24894464]⟩ [] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def f232 : Fact := certify ⟨777975, 5, [23, 736, 33825, 169125, 202950]⟩ [] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def f233 : Fact := certify ⟨777975, 5, [23, 33825, 135908, 202950]⟩ [] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def f234 : Fact := certify ⟨7340263, 5, [7, 224, 1048609, 2097218, 4194436, 7340032]⟩ [f34, f35, f36, f37, f38, f39, f40, f41, f42, f43, f44, f57, f58, f59] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def f235 : Fact := certify ⟨7340263, 5, [224, 1048609, 2097218, 7340032]⟩ [] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def f236 : Fact := certify ⟨7576583, 5, [7, 2164738, 4329476, 7340032, 7373825]⟩ [f150] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def f237 : Fact := certify ⟨7576583, 5, [7, 2164738, 4329476, 7373825]⟩ [] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def f238 : Fact := certify ⟨7576583, 5, [1082369, 2164743, 4329476, 7340032]⟩ [] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def f239 : Fact := certify ⟨11906059, 5, [11, 2164738, 8658952, 9741321, 11534336]⟩ [f148, f150] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def f240 : Fact := certify ⟨11906059, 5, [1082369, 2164738, 8658952, 8658955, 11534336]⟩ [f148, f150] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def f241 : Fact := certify ⟨11906059, 5, [1082369, 2164738, 8658955, 11534336]⟩ [] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def f242 : Fact := certify ⟨11906400, 5, [1082400, 2164800, 8659200, 8659296, 11534336]⟩ [f152, f153] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def f243 : Fact := certify ⟨11906400, 5, [1082400, 2164800, 8659296, 11534336]⟩ [] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def f244 : Fact := certify ⟨11906400, 5, [1082400, 2165088, 8659200, 11534336]⟩ [] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def f245 : Fact := certify ⟨14071200, 5, [1082400, 4329888, 8659200, 13631488]⟩ [] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def f246 : Fact := certify ⟨20565011, 5, [19, 1082369, 2164738, 19922963]⟩ [] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def f247 : Fact := certify ⟨20565011, 5, [1082369, 2164738, 19922944, 19922963]⟩ [] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def f248 : Fact := certify ⟨20565600, 5, [1082400, 2164800, 19922944, 19923552]⟩ [] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def f249 : Fact := certify ⟨20565619, 5, [627, 1082401, 2164802, 19922963]⟩ [] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def f250 : Fact := certify ⟨22730421, 5, [693, 1082401, 1082421, 4329604, 22020096]⟩ [] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def f251 : Fact := certify ⟨22730421, 5, [693, 1082421, 4329604, 22020096]⟩ [] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def f252 : Fact := certify ⟨24894487, 5, [23, 777239, 1082369, 2164738, 4329476]⟩ [] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def f253 : Fact := certify ⟨24894487, 5, [1082369, 2164738, 4329476, 24117248, 24894464]⟩ [] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def f254 : Fact := certify ⟨24895200, 5, [1082400, 2164800, 4330208, 5412000, 24117248]⟩ [] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def f255 : Fact := certify ⟨777975, 6, [23, 736, 33825, 135300, 202950]⟩ [f11, f18, f122, f19, f140, f141, f142, f143, f144] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def f256 : Fact := certify ⟨11906059, 6, [11, 1082369, 8658952, 11534336]⟩ [f40, f148, f82, f83, f87] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def f257 : Fact := certify ⟨11906059, 6, [11, 2164738, 8658952, 11534336]⟩ [f41, f148, f150, f151, f85, f159, f160] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def f258 : Fact := certify ⟨14071200, 6, [416, 1082400, 8659200, 13631488]⟩ [f59, f155, f90, f91, f94] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def f259 : Fact := certify ⟨15153166, 6, [14, 2164738, 4329476, 14680064]⟩ [f71, f79, f81, f85, f93] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def f260 : Fact := certify ⟨22042293, 6, [21, 672, 1049633, 4198532, 22020096]⟩ [f7, f9, f10, f118, f119, f120, f60, f197, f198, f201] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def f261 : Fact := certify ⟨22708917, 6, [21, 672, 1081377, 4325508, 22020096]⟩ [f14, f22, f23, f123, f124, f125, f61, f202, f203, f204] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def f262 : Fact := certify ⟨22730421, 6, [21, 672, 1082401, 1082421, 4329604, 22020096]⟩ [f15, f25, f26, f27, f28, f30, f31, f32, f126, f128, f130, f132, f133, f62, f65, f205, f207, f208, f214, f215, f216, f220] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def f263 : Fact := certify ⟨22730421, 6, [21, 672, 1082401, 4329604, 22020096, 22155396]⟩ [f15, f25, f28, f126, f130, f133, f62, f205, f207, f211, f213, f217, f218, f220, f221] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def f264 : Fact := certify ⟨22730421, 6, [21, 672, 1082401, 4329621, 22020096]⟩ [f24, f29, f30, f32, f127, f131, f134, f65, f66, f209, f210, f220] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def f265 : Fact := certify ⟨22730421, 6, [21, 672, 1082401, 22020096, 22155396]⟩ [f25, f28, f126, f130, f133, f112, f211, f213, f218, f221] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def f266 : Fact := certify ⟨22730421, 6, [21, 672, 1082421, 4329604, 22020096]⟩ [f26, f27, f31, f32, f128, f132, f65, f66, f214, f216, f220] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def f267 : Fact := certify ⟨22730421, 6, [672, 693, 1082401, 4329604, 22020096]⟩ [f16, f21, f28, f133, f135, f136, f137, f138, f139, f55, f56, f158, f205, f206, f207, f219] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def f268 : Fact := certify ⟨24118007, 6, [23, 736, 1048609, 2097218, 4194436]⟩ [f0, f1, f5, f96, f97, f98, f99, f102, f109, f194] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def f269 : Fact := certify ⟨24118007, 6, [23, 1048609, 2097218, 4194436, 24117248]⟩ [f4, f6, f99, f102, f103, f104, f110, f195, f196, f222, f223, f224] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def f270 : Fact := certify ⟨24140823, 6, [23, 23552, 1049601, 2099202, 4198404, 24117248]⟩ [f8, f9, f10, f121, f0, f1, f2, f3, f45, f46, f60, f67, f95, f96, f97, f98, f99, f100, f101, f105, f161, f162, f163, f164, f165, f166, f167, f168, f169, f170, f171, f172, f173, f174, f175, f199, f200, f230] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def f271 : Fact := certify ⟨24140823, 6, [23552, 1049601, 2099202, 4198404, 24117248]⟩ [f2, f3, f96, f99, f100, f101, f172, f175] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def f272 : Fact := certify ⟨24894487, 6, [23, 1082369, 2164738, 4329476, 24117248]⟩ [f19, f28, f48, f50, f62, f68, f96, f99, f177, f178, f179, f182, f185, f209, f211] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def f273 : Fact := certify ⟨24894487, 6, [23, 1082369, 2164738, 4329476, 24117248, 24117271]⟩ [f19, f28, f48, f50, f62, f68, f96, f99, f176, f177, f178, f179, f180, f182, f185, f188, f246, f247, f111, f209, f211, f212, f228] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def f274 : Fact := certify ⟨24894487, 6, [23, 1082369, 2164738, 4329476, 24117248, 24151041]⟩ [f19, f28, f48, f49, f50, f62, f63, f68, f96, f99, f108, f177, f178, f179, f181, f182, f183, f185, f207, f209, f210, f211, f213] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def f275 : Fact := certify ⟨24894487, 6, [23, 1082369, 2164738, 4329476, 24151041]⟩ [f49, f63, f106, f108, f178, f183, f207, f210] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def f276 : Fact := certify ⟨24894487, 6, [23, 1082369, 2164738, 20565011, 24117248]⟩ [f25, f177, f114] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def f277 : Fact := certify ⟨24894487, 6, [23, 1082369, 4329476, 24117248, 24184834]⟩ [f19, f25, f28, f141, f53, f180, f184, f186, f187, f113, f115, f116, f226, f227, f117] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def f278 : Fact := certify ⟨24894487, 6, [23, 2164738, 4329476, 23812118, 24117248]⟩ [f28, f107, f177] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def f279 : Fact := certify ⟨16236015, 8, [15, 480, 1082401, 2164802, 4329604, 8659208, 15728640]⟩ [f39, f42, f149, f154, f156, f236, f237, f238, f80, f84, f86, f239, f240, f241, f256, f257, f242, f243, f244, f92, f245, f258, f259] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def f280 : Fact := certify ⟨24895223, 8, [23, 736, 1082401, 2164802, 4329604, 24117248]⟩ [f12, f13, f15, f17, f20, f25, f28, f33, f126, f127, f128, f129, f130, f133, f232, f233, f255, f145, f47, f51, f148, f52, f54, f64, f65, f155, f157, f99, f103, f107, f177, f246, f247, f189, f190, f191, f192, f193, f248, f249, f220, f221, f250, f251, f262, f263, f264, f265, f266, f267, f225, f229, f231, f252, f253, f272, f273, f274, f275, f276, f277, f278, f254] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def lastFact : Fact := certify ⟨33554431, 9, [31, 992, 31744, 1015808, 1082401, 2164802, 4329604, 8659208, 17318416, 32505856]⟩ [f34, f35, f36, f37, f38, f39, f40, f41, f42, f43, f44, f146, f147, f57, f58, f59, f234, f235, f69, f70, f71, f72, f73, f74, f75, f76, f77, f78, f256, f257, f88, f89, f258, f259, f279, f260, f261, f268, f269, f270, f271, f280] (by decide +kernel)

def wires0 : List Nat :=
  [31, 992, 31744, 1015808, 32505856, 1082401, 2164802, 4329604, 8659208, 17318416]

def rowOf (r : Fin 25) : Fin 5 := ⟨r.val / 5, by have := r.isLt; omega⟩
def colOf (r : Fin 25) : Fin 5 := ⟨r.val % 5, Nat.mod_lt _ (by decide)⟩

theorem wires0_bits : ∀ r : Fin 25, wires0.map (·.testBit r.val) =
    PEqualNP.Represents.oneEach (rowOf r) (colOf r) := by decide +kernel

theorem lowerCircuit (C : Circuit) (hf : FanInTwo C)
    (hv : PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) =>
      Nat.testBit 9673922 (5*i.val+j.val)) C) : 10 ≤ C.size := by
  let roots := lastFact.e.roots
  have members : ∀ v ∈ wires0, v ∈ roots := by decide +kernel
  obtain ⟨p, bank, hsz, hr, ha⟩ := execN_reach C.gates roots hf 0 wires0 roots rfl
    (fun v hm => Or.inr ⟨v, members v hm, rfl⟩)
  let output := (execN C.gates wires0).getD C.output 0
  have hval : output &&& maskAll = goal &&& maskAll := by
    apply Nat.eq_of_testBit_eq; intro r
    simp only [Nat.testBit_and, maskAll_bit]
    by_cases hlt : r < 25
    · simp only [hlt, decide_true, Bool.and_true]
      let a : Fin 25 := ⟨r, hlt⟩
      have h1 := execN_bit C.gates wires0 r hlt (fun g hg => (hf g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [wires0_bits a] at h2
      have hgd : ((execN C.gates wires0).map (·.testBit r)).getD C.output false =
          output.testBit r := by
        simp only [output, List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates wires0)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      have h3 := hv (rowOf a) (colOf a)
      change _ = Nat.testBit 9673922 (5 * (rowOf a).val + (colOf a).val) at h3
      have he : 5 * (rowOf a).val + (colOf a).val = r := by
        change 5 * (r / 5) + r % 5 = r; omega
      rw [he] at h3
      exact h2.trans h3
    · simp [hlt]
  have hav : Avail maskAll bank output := by
    by_cases hi : C.output < (execN C.gates wires0).length
    · exact ha _ (getD_mem hi)
    · rw [show output = 0 from List.getD_eq_default _ _ (by omega)]
      exact Or.inl (Or.inl (by simp))
  have hlo : 10 ≤ p := lastFact.ok p bank hr (avail_of_eq hval hav)
  exact hlo.trans (by simpa [Circuit.size] using hsz)

def wit : Circuit := ⟨[
  ⟨.or, [3, 2]⟩, ⟨.or, [10, 1]⟩, ⟨.or, [5, 0]⟩, ⟨.or, [8, 11]⟩,
  ⟨.or, [4, 6]⟩, ⟨.or, [14, 10]⟩, ⟨.or, [14, 7]⟩,
  ⟨.and, [16, 13]⟩, ⟨.and, [15, 12]⟩, ⟨.or, [17, 18]⟩], 19⟩

theorem wit_fan : FanInTwo wit := by
  intro g hg
  simp only [wit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.V_meta_123637__k10

open PEqualNP.Outside.V_meta_123637__k10

theorem PEqualNP.Outside.V_meta_123637__k10 : ((∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9673922 (5 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C →
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9673922 (5 * i.val + j.val)) C →
  10 ≤ C.size)) := by
  exact ⟨⟨wit, wit_fan, by decide +kernel, by decide, by decide +kernel⟩,
    fun C hf _ hv => lowerCircuit C hf hv⟩
