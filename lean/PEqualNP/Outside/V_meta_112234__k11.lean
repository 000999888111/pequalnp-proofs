import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_112234__k11.Core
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
    let q := fld page 11 (i % 64)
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

end PEqualNP.Outside.V_meta_112234__k11.Core

namespace PEqualNP.Outside.V_meta_112234__k11.Data
open PEqualNP.Outside.V_meta_112234__k11.Core PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds

def emptyCut (_ : Nat) (_ : List Nat) : Bool := false

def keysC00 : List Nat := []

def hashC00 : List Nat := [0x0]

def keysC01 : List Nat := []

def hashC01 : List Nat := [0x0]

def keysC02 : List Nat := [0x557e9e3e00000000002abb4f5f0000000000155ca7af80]

def hashC02 : List Nat := [0xc0080200000000000]

def keysC03 : List Nat := [0x155fa7ac7cf800000009152afc3c7c000000048a957e1c3e20000002454abb0e1f0000000122a55c870f800000009142afc387c0000000482157e1c3e0000000222e8b94f5f0000000111744ca7af9000000088ba2653c7c000000044551329ebe000000022208994f5f0000000000111722ad70]

def hashC03 : List Nat := [0x12010000000000000000000a02c068060000000000000000c00007000000000010180200000201400000000]

def keysC04 : List Nat := [0x88b9152a64387c0000445c8a91721c3e0000222e4548998e1f0000111722a44ca70f8000088b9152264b87c0000445c8a91321e3e0000222e4548990e1f8000111722a44c870f9000088b9152264387c4000445c8a91321c3e0000222e4548990a1f0000111722a448870f8000088b9142264387c0000445c8291321c3e0000222e4108990e1f0000111522a44c870f800008899152264387c000044408a91321c3e0000202022e8994f5f0000100822a55f870f800000009952264387c00000004c5d1321c3e00000002454a990e1f0000000122a517870f800000009152264bbff800000048a91325c3e0000000222ecdd0e1f9800000111766e870faa00000088bb264387c0000000445d8aa1c3e0000000222e8994e1f0000000111744c870d8000000088b93fa26438000000445c8ab1f3fc000000222e4558f9f9800000111722ac70f8000000088b9154385c0000000445c8a94021c000000222e4548ff0e000000111722a44c970,
0x144c55f870a7af800009152afc387c07e600048a957e1c3ba3e00002454abf0e18f9f0000122a44c870917f800009152262afc387c000048a913145e1c3e0000245462e8990e1f0000115722a44c870f8000088f9152264387c0000445d1329ebe03fc000222e8994f5babf0000111744ca7ac7cf8000088ba2643853d7c0000445d1321c28abe0000222e898c550e1f0000111732a44c870f8000088b9352264387c0000445c8e91321c3e0000222e4550e1899f0000111722a64c870f80]

def hashC04 : List Nat := [0x3e0000c0000000000e8000380300200704c0000b000000000160340640000002b0000000d800000000000000400e4048000740000000000009c000000000880003000008c090000000000d02f0000a0080000000d415000,
0x52000000000000e016800000000000000780000f0110040000000006c0000000007a0dc198310420280b80b0280340400101c0180000000000000003000000000190000940780000a000000000000540983b00000017024]

def keysC05 : List Nat := [0x88b9152264384bbfc0445c8a91320021c3e0222e454898f1f0e1f0111722a44c66e870f8088b9152262afc387c0445c8a90011321c3e0222e45467e8990e1f0111720022a44c870f8088008b9152264387c041fc45c8a91321c3e0208022e4548990e1f0102011722a44c870f8080808b9152264387c0402045c8a91321c3e0200822e4548990e1f0100211722a44c870f800009152264387747c000048a91321c25dfe00002454898abf0e1f0000122a33f44c870f8000088ba264386eafc0000445d1321c29ebe0000222e898cdd0e1f0000111733f44c870f8000088b91543863e7c0000445c8aa1c2ecfe0000222e454cdd0e1f0000111722a55f870f8000088b91522663e7c0000445c8a91329ebe0000222e4548990e1fe000111722a44c870fcc00088b9152264387d5000445c8a91321c3e0000222e454898f1ff0000111722a400870f8000088b9002264387c000044008a91321c3e0000220022e4548990e000107f11722a44c870,
0x111722a44c870f80ff088b9152264387c07e6445c8a91321c3e03eaa22e4548990e1f01f2f11722a44c870ee8f8088b9152264386eafc0445c8a91321c31f3e0222e4548990e1767f0111722a44c870a7af80]

def hashC05 : List Nat := [0xe08404802000000088000000000000004c030080080000000000d0000000002c03c0740c8040000000002a00000000000000000000000000000c01404403c0a81300000003000000000070000000001480000000000027,
0x2c0902400005800000000000000000000001782d00000000000014000000000460000002e006004000000000c40f8000000000d80002e01400000060000000000000940002b0000000d0000000000001c0400a000000]

def keysC06 : List Nat := [0x111722a44c870f80]

def hashC06 : List Nat := [0x800]

def cacheC0 : List Nat := [0x54a952a540007ffffc420404a50a14285000000000042000004e9d3a74e03ffffffc404c14a4e9d3a74e0007f000040441404a952a54a0007f000040401404a952a54a00000000040401004081020400000000004000000366cd9b3603ffffffc0a0c14a3264c993203f80fe000a081083468d1a340007ffffc0a0404a2e5cb972e03ffffffc084c14a2a54a952a03f80fe000848108264c9932603f80fe00080c10822448912203f80fe00080810822448912203f800000080810022448912200000fe000800108224489122000000000080010020408102000000000008000001c3870e1c0007ffffc024404a162c58b160007ffffc020414a142850a140007ffffc020404a142850a140007f01fc0204042142850a1400000fffc020400a142850a14000000000020400010204081000000000002000000e1c3870e03ffffffc004c14a081020408000000000004000000000000003f8000000008000040810204000000000000400002040810200000000000001000000000000007f0000000004000000000000000fe000000008,
0xf5ebd7af5fc07ffffe4a8404af5ebd7af5fc00000024a84000f3e7cf9f3fc00000024a80100f1e3c78f1fc00000024a80000ebd7af5ebfff80000248c8100ddbb76eddfc07f01fe42c4042d1a3468d1fc00000024280000ddbb76edc03f800002424c000cf9f3e7ce03fff0002404c140cd9b366cc03f800002404c000cb972e5ca0007f00024040140b56ad5ab5fff80fffe0a8c00ab162c58b1fc00000020a80000af5ebd7ae03f80fe02084c108af5ebd7ae03f800002084c100ad5ab56ac03f800002084c000a3468d1a203f80fe0208081089d3a74e9c03ffffffe024c04a9d3a74e9c03f800002024c000952a54a940007ffffe020404a8f1e3c78e03f800002004c1008d1a3468c03f800002004c0008d1a3468c0000000020044000810204080000000002000000072e5cb973fc07ffffc4a8014a6ad5ab56a03ffffe0048481486ad5ab56a0007f0000484014062c58b16203f80fe0048081085ebd7af5e0007ffffc424414a5ebd7af5e0007f01fc42441425ebd7af5e0007f000042441405ab56ad5a0007f00004240140,
0xfdfbf7efdfff8000024acc000fbf7efdfbfc07f00024ac0140f9f3e7cf9fc00000024ac0000f3e7cf9f3fff80fe024a88108]

def C0 : Certificate :=
  ⟨[1, 3, 6, 8, 14, 15, 18, 19, 21, 23, 26, 29], 614744320, [2113610, 8421640, 67371328, 537182208, 614989824], [(1, 8), (1, 14), (1, 18), (1, 21), (1, 23), (1, 26), (1, 29), (3, 8), (3, 14), (3, 18), (3, 21), (3, 23), (3, 26), (3, 29), (6, 8), (6, 14), (6, 18), (6, 21), (6, 23), (6, 26), (6, 29), (15, 8), (15, 14), (15, 18), (15, 21), (15, 23), (15, 26), (15, 29), (19, 8), (19, 14), (19, 18), (19, 21), (19, 23), (19, 26), (19, 29)], [0, 0, 3, 13, 61, 49, 1],
    [keysC00, keysC01, keysC02, keysC03, keysC04, keysC05, keysC06], 73, 12, 615301450, false, [1, 1, 8, 32, 128, 128, 2],
    [hashC00, hashC01, hashC02, hashC03, hashC04, hashC05, hashC06], 30, 35, 68, cacheC0⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem decC0_0 : ∀ j, 0 ≤ j → j < 24 → cacheTest C0 j = true :=
  span_ok (by decide +kernel : span (cacheTest C0) 24 0 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem decC0_24 : ∀ j, 24 ≤ j → j < 48 → cacheTest C0 j = true :=
  span_ok (by decide +kernel : span (cacheTest C0) 24 24 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem decC0_48 : ∀ j, 48 ≤ j → j < 68 → cacheTest C0 j = true :=
  span_ok (by decide +kernel : span (cacheTest C0) 20 48 = true)

theorem goodCacheC0 (i : Nat) (hi : i < C0.cacheCount) : cacheTest C0 i = true :=
  (range_split (range_split decC0_0 decC0_24) decC0_48) i (Nat.zero_le i) hi

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem dataC02_0 : ∀ j, 0 ≤ j → j < 3 → testState C0 emptyCut 2 j = true :=
  span_ok (by decide +kernel : span (testState C0 emptyCut 2) 3 0 = true)

theorem levelC02 : ∀ j, 0 ≤ j → j < 3 → testState C0 emptyCut 2 j = true := dataC02_0

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem dataC03_0 : ∀ j, 0 ≤ j → j < 13 → testState C0 emptyCut 3 j = true :=
  span_ok (by decide +kernel : span (testState C0 emptyCut 3) 13 0 = true)

theorem levelC03 : ∀ j, 0 ≤ j → j < 13 → testState C0 emptyCut 3 j = true := dataC03_0

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem dataC04_0 : ∀ j, 0 ≤ j → j < 24 → testState C0 emptyCut 4 j = true :=
  span_ok (by decide +kernel : span (testState C0 emptyCut 4) 24 0 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem dataC04_24 : ∀ j, 24 ≤ j → j < 48 → testState C0 emptyCut 4 j = true :=
  span_ok (by decide +kernel : span (testState C0 emptyCut 4) 24 24 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem dataC04_48 : ∀ j, 48 ≤ j → j < 61 → testState C0 emptyCut 4 j = true :=
  span_ok (by decide +kernel : span (testState C0 emptyCut 4) 13 48 = true)

theorem levelC04 : ∀ j, 0 ≤ j → j < 61 → testState C0 emptyCut 4 j = true := (range_split (range_split dataC04_0 dataC04_24) dataC04_48)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem dataC05_0 : ∀ j, 0 ≤ j → j < 24 → testState C0 emptyCut 5 j = true :=
  span_ok (by decide +kernel : span (testState C0 emptyCut 5) 24 0 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem dataC05_24 : ∀ j, 24 ≤ j → j < 48 → testState C0 emptyCut 5 j = true :=
  span_ok (by decide +kernel : span (testState C0 emptyCut 5) 24 24 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem dataC05_48 : ∀ j, 48 ≤ j → j < 49 → testState C0 emptyCut 5 j = true :=
  span_ok (by decide +kernel : span (testState C0 emptyCut 5) 1 48 = true)

theorem levelC05 : ∀ j, 0 ≤ j → j < 49 → testState C0 emptyCut 5 j = true := (range_split (range_split dataC05_0 dataC05_24) dataC05_48)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem dataC06_0 : ∀ j, 0 ≤ j → j < 1 → testState C0 emptyCut 6 j = true :=
  span_ok (by decide +kernel : span (testState C0 emptyCut 6) 1 0 = true)

theorem levelC06 : ∀ j, 0 ≤ j → j < 1 → testState C0 emptyCut 6 j = true := dataC06_0

theorem levelsC0 : ∀ s ≤ 6, ∀ i < count C0 s, testState C0 emptyCut s i = true := by
  intro s hs
  interval_cases s

  · intro i hi
    change i < 0 at hi
    omega

  · intro i hi
    change i < 0 at hi
    omega

  · exact fun i hi => levelC02 i (Nat.zero_le i) hi

  · exact fun i hi => levelC03 i (Nat.zero_le i) hi

  · exact fun i hi => levelC04 i (Nat.zero_le i) hi

  · exact fun i hi => levelC05 i (Nat.zero_le i) hi

  · exact fun i hi => levelC06 i (Nat.zero_le i) hi

theorem lowC0 : Lower (dom C0) C0.roots C0.target 7 :=
  verifiedLower (C := C0) (cut := emptyCut) (cap := 6) (start := 4)
    (by decide) (by decide +kernel) (by simp [emptyCut])
    goodCacheC0 levelsC0 (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide)

def keysC10 : List Nat := []

def hashC10 : List Nat := [0x0]

def keysC11 : List Nat := []

def hashC11 : List Nat := [0x0]

def keysC12 : List Nat := []

def hashC12 : List Nat := [0x0]

def keysC13 : List Nat := [0x4b72748f1e000000096e4e90e3e00000012dc8d23c7c00000025b91a438f80000004972748f1f000000092e4e90e3e000000125c8d23c7c0]

def hashC13 : List Nat := [0x1001008000000000000000000700a01801800]

def keysC14 : List Nat := [0x10804b93a478f0000210097274871f000042012e4e90e3c000084025c8d31c7800010804b91a538f00002100972348f1f000042012e4691e3c000084025c8d21c7c00010804b91a438f0000210097234861e000042012e4690a3c000084025c8c21c7800010804b912438f0000210094234871e00004201244690e3c00008300804bb1e7800010501011a53ef000020902033e871e0000000a74871b47c00000014691e368f800000025b91a438f8000000497478b97e000000092e87162fc000000125c9d21c7f40000024b93a438f8000000497274871ee00000092e4e90e3da00000125c9d21c7800000024b93a3c7f00000004972348f1fe00000092e4691e3e000000125c8d23c7b80000024b91a478f68000004972348f1e000000092e468e1fc000000125c5011a438000002400972748700000048012e4691e00000087f25c9d21c0000010fe4b91a478,
0x96e4690e3c07c00012dc8d21c6d1f000024b93a438f01f000049727487172fc000092e4691e3c07c000125c8d21c478f800024b91a438881e000049723478f1e3c000092e4689d21c7c000125c8d120438f000024b8b7234871f00004971404690e3c000087f25c8d21c7c00010808d21c52ef000021011a32e871e000042016e4e90e3c00008402dc8d23c7800010805b91a438f80002100b7234871e000042012e8718d3c000084025ccd21c780]

def hashC14 : List Nat := [0x420800380000000000000024098000000000001382a0000ac1180000000000000000000000000000c80700c000000140100280740280007800000000044034000000000e01a0180000c4000000000000000004800001013,
0x600400000000000000000000cc0c80007a0d4000160000000000000000000036076078000000000001d02f03807c0500402e000160000340001803900002c0000f0120000002e04a0b40880802a0a4000000000dc0d806]

def keysC15 : List Nat := [0x84025c8d21c780f810804b91a438f01efe10097234871e03dc42012e4690e3c07b484025c8d21c780f5d0804b91a438da3e02100972348718f3c042012e4690e2e5f8084025c8d21c53ef010804b91a4388f1e02100972348010e3c042012e468f1e1c78084025c8d19f438f010804b91a274871e02100972004690e3c042012e2dc8d21c7808402004b91a438f010801fc97234871e020c02012e4690e3c041404025c8d21c7808240804b91a438f000024b91a438f01f0000497234871e03df80092e4690e23c78000125c8d13a438f000024b8b7234871e0000420234871b47c00008402dc8d21c7800010804ba1c5cbf0000210097274871e000042012e4691e3c000084025c8d21c7c00010804b91a438f7000210097234871ed00042012e4690e3c000084025c8d1e3f80001080400972348700021003f92e4690e00000092e4e90e3c000000125c8d23c780]

def hashC15 : List Nat := [0x12018008000000000001604802c0001300000000000000000068000400000000000009c000000000000180000e0000c0230000000001c0000000000f01400813000000084070150500000000003a0000900000000000000,
0x9400000000000000000000000000000a0000000400007c0000003600004000044000000000000000b8110200000000000000000000000050000000000000001e0000300d00000000000019]

def keysC16 : List Nat := [0x84025c8d21c780]

def hashC16 : List Nat := [0x1]

def cacheC1 : List Nat := [0xa5294a53e0f83ff20c0010eb5ad6b507ffff80820064aad6b5ad41ff800020801902b5ad6b5003fff80820044a9ce739cc1ff8000200099025294a520000000080020008c6318c41ff800020001902318c63107c0000080006008c6318c400f8000200011021084210000000008000000739ce73be007fff04c0802d8c6318cf801fffc130000b6b5ad6b41ffffe004801929ad6b5ad07c1f00012006086b5ad6b400fffe0048011296b5ad6b07c1f00010026085294a528000000004008001294a52907c1f00010006084a5294a41f0000004001801294a5290001f000100040842108420000000004000000e739ce7003fff80020244a318c6318000000000808000a5294a5003fff80020044a294a529400f800000801100a5294a50001f0000200408210842100000000008000006318c6307fffffc000264b10842108000000000008000210842107c0000000006000842108400f80000000110021084210001f0000000408,
0x3ffffffffffe00009302640ffffffffff07c0024c09823def7bdef80000009302000ef7bdef7fffffff24c0192fbdef7bdfffe00009300640ef7bdef7ff07c0024c01823bdef7bdf83fff80930044ae739ce73e00000024c000035ad6b5affc0007c9102201ce739ce41fffc002400192339ce73907fe00009000640ce739ce41f07c0024001822d6b5ad6f83e0ffc8302043]

def C1 : Certificate :=
  ⟨[0, 1, 3, 6, 9, 10, 13, 20, 21, 24, 27], 153101312, [2098250, 16778760, 134219328, 8192, 154140672], [(0, 10), (0, 13), (0, 21), (0, 24), (0, 27), (1, 10), (1, 13), (1, 21), (1, 24), (1, 27), (3, 10), (3, 13), (3, 21), (3, 24), (3, 27), (6, 10), (6, 13), (6, 21), (6, 24), (6, 27), (9, 10), (9, 13), (9, 21), (9, 24), (9, 27), (20, 10), (20, 13), (20, 21), (20, 24), (20, 27)], [0, 0, 0, 7, 61, 40, 1],
    [keysC10, keysC11, keysC12, keysC13, keysC14, keysC15, keysC16], 67, 11, 154150475, false, [1, 1, 1, 16, 128, 128, 2],
    [hashC10, hashC11, hashC12, hashC13, hashC14, hashC15, hashC16], 30, 30, 45, cacheC1⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem decC1_0 : ∀ j, 0 ≤ j → j < 24 → cacheTest C1 j = true :=
  span_ok (by decide +kernel : span (cacheTest C1) 24 0 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem decC1_24 : ∀ j, 24 ≤ j → j < 45 → cacheTest C1 j = true :=
  span_ok (by decide +kernel : span (cacheTest C1) 21 24 = true)

theorem goodCacheC1 (i : Nat) (hi : i < C1.cacheCount) : cacheTest C1 i = true :=
  (range_split decC1_0 decC1_24) i (Nat.zero_le i) hi

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem dataC13_0 : ∀ j, 0 ≤ j → j < 7 → testState C1 emptyCut 3 j = true :=
  span_ok (by decide +kernel : span (testState C1 emptyCut 3) 7 0 = true)

theorem levelC13 : ∀ j, 0 ≤ j → j < 7 → testState C1 emptyCut 3 j = true := dataC13_0

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem dataC14_0 : ∀ j, 0 ≤ j → j < 24 → testState C1 emptyCut 4 j = true :=
  span_ok (by decide +kernel : span (testState C1 emptyCut 4) 24 0 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem dataC14_24 : ∀ j, 24 ≤ j → j < 48 → testState C1 emptyCut 4 j = true :=
  span_ok (by decide +kernel : span (testState C1 emptyCut 4) 24 24 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem dataC14_48 : ∀ j, 48 ≤ j → j < 61 → testState C1 emptyCut 4 j = true :=
  span_ok (by decide +kernel : span (testState C1 emptyCut 4) 13 48 = true)

theorem levelC14 : ∀ j, 0 ≤ j → j < 61 → testState C1 emptyCut 4 j = true := (range_split (range_split dataC14_0 dataC14_24) dataC14_48)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem dataC15_0 : ∀ j, 0 ≤ j → j < 24 → testState C1 emptyCut 5 j = true :=
  span_ok (by decide +kernel : span (testState C1 emptyCut 5) 24 0 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem dataC15_24 : ∀ j, 24 ≤ j → j < 40 → testState C1 emptyCut 5 j = true :=
  span_ok (by decide +kernel : span (testState C1 emptyCut 5) 16 24 = true)

theorem levelC15 : ∀ j, 0 ≤ j → j < 40 → testState C1 emptyCut 5 j = true := (range_split dataC15_0 dataC15_24)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem dataC16_0 : ∀ j, 0 ≤ j → j < 1 → testState C1 emptyCut 6 j = true :=
  span_ok (by decide +kernel : span (testState C1 emptyCut 6) 1 0 = true)

theorem levelC16 : ∀ j, 0 ≤ j → j < 1 → testState C1 emptyCut 6 j = true := dataC16_0

theorem levelsC1 : ∀ s ≤ 6, ∀ i < count C1 s, testState C1 emptyCut s i = true := by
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

  · exact fun i hi => levelC13 i (Nat.zero_le i) hi

  · exact fun i hi => levelC14 i (Nat.zero_le i) hi

  · exact fun i hi => levelC15 i (Nat.zero_le i) hi

  · exact fun i hi => levelC16 i (Nat.zero_le i) hi

theorem lowC1 : Lower (dom C1) C1.roots C1.target 7 :=
  verifiedLower (C := C1) (cut := emptyCut) (cap := 6) (start := 4)
    (by decide) (by decide +kernel) (by simp [emptyCut])
    goodCacheC1 levelsC1 (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide)

def keysC20 : List Nat := []

def hashC20 : List Nat := [0x0]

def keysC21 : List Nat := []

def hashC21 : List Nat := [0x0]

def keysC22 : List Nat := [0xbb3879d00000000016670f3e0000000002cca1e7c00000000059143cfa0000000000014454480000000000244b1100000000000481632]

def hashC22 : List Nat := [0x1c00000008018008050060000000000000800000]

def keysC23 : List Nat := [0x17670f3bf7c0000002ece1e76ef80000005b53b3879f0000000b627670f3e0000001694ece1e7c0000002d01d9c3cf800000059943cafdf0000000b22879f03e9800001644ece1e7c00000028899943cf80000004c9b32879f00000009936450f3e000000132688a9e7c000000264d1143ce80000004a53b3c79f000000094a6650f3e000000126488a1e7c000000244d1143cf8000000489332879f00000009124450f3e000000122088a1e7c00000024091943cf8000000481222879f40000008106450f3e0000000002cca1e7c00000000051157eb2600000000a22a7df4c000000013275fb110000000025f8c9a22000000004a5193c640000000094a321f880000000122488a0000000000240911410]

def hashC23 : List Nat := [0x1a0000180000000000000012000000000000000b00000a000078000000000000000000000000000078000000000000d0000000000b8040000000e01001c01c0301800000000021000000000080000000000000000006000,
0x22000000020000540000000002c00000028000000010000000000000000000000000000000000000000000000006c000000400000000000000000000000000000000000640000a000000000000240740981f00000000000]

def keysC24 : List Nat := [0x12946451143cf80002528c8222879f00004a41934450f3e000094232688a1e7c0001280889d9c3cf80002500c9a22879f00004892228795fbe000091232688a1e7c00012245291143cf80002428c9a22879f0000481222879f03e9800902444ece1e7c000120464d9143cf80002408c9a22879f00004801934450f3e000081020488a1e7c0000002da9d9c3cf80000004c9b22879f00000009934454fbe000000132688a1e54000000264d11400afc000004ad193445f000000094a7678fbe000000129488a1e593000002528d9c3cf80000004a5193fc5ff00000094a3278fbf100000129464e1e7e0000002528c9c3cc44000004a5193839f000000094a326f8fe000000129464d197c0000002528c9a22f86000004a51934450400000094a32088be000000128064e1e7e20000024491143cf8000000481222879f4c0000083c29464d11000001060528c9fc0,
0xa227670f2bf7c0001444da9d9c3cf8000264db543cd6bf00004c9b6a7670f3e00009934455fb5afc000132688a1e77ef8000264d1143ceddf00004c9a228795fbe00009934450f2be7c000132688a1e54af8000264d1143ca81f00004c9a228794fbe0000993444daa1e7c0001326889b143cf8000264d1134a879f00004c9a226810f3e0000993444c8a1e7c00012fe64d1143cf800025a8c9a22879f00004ad1934450f3e000094a7670f3367c0001294ece1e63ef80002529b53b3879f00004a522287964fe000094a444ece1e7c0001294889c9c3cf80002529003b3879f00004a51b34450f3e000094a3270f3117c000129464d9143cf80002528c9a32879f00004a51934458f3e000094a32688a1e7e000129464d1143cfa0002528c9a22879f00004a51934450d3e000094a3268821e7c0]

def hashC24 : List Nat := [0x78000490000001f800000000000000000f8000000000000381f0000640000c000054000000000000000001e0001d82c02413000000008000000000000841c0000000000e0000000000000000000000000,
0x840000000000000000000052000000000000000004a014000000000000000000000000000047000000000000000000000000000000000000000000000000000000500000000001000000000000400242201800000000000,
0x250000f0000000000000003506605c06808096000070000000000000000004c0000000000014039000000000370000d8000000000000000008a000230000000000004d0800180d84806408c080000000500e82b,
0x2c02c0000000000000000000000000410000000000000010c1781a00000000000000000000000000a81d00205a000018260000000000000009c1883000009017000000000000220220001a03d00000000000]

def keysC25 : List Nat := [0x94a32688a1e5ddf8129464d1143cb7ff02528c9a228795fbe04a51934450021e7c094a326889e1c3cf8129464d113b3879f02528c9a226d50f3e04a519340088a1e7c094a32676d1143cf81294600c9a22879f02500a51934450f3e048114a32688a1e7c083f29464d1143cf81040528c9a22879f02040a51934450f3e040414a32688a1e7c080229464d1143cf8000264d1143cd6bf00004c9a228795fbe0000993444daa1e7c000129488a1e66cf80002529113b3879f00004a5193879f03f100094a3270f2eefc000129464dd9c3cf80002528c9b6a879f00004a5193445f03fe00094a32688b1f7c000129464d1157ef80002528c9a22879f88004a51934450f3e980094a32688a1e7ca00129464d1143cf80002528c9a228010f0004a5193444f0fe000094032688a1e7c000120464d1143cf800020fca51934450f00041014a3270f3e000081029464d117c0,
0x129464d1143cf81ff2528c9a22879f03f14a51934450f3e07d394a32688a1e7c0f9529464d1143cd6bf02528c9a228799b3e04a51934450f31f7c0]

def hashC25 : List Nat := [0x168250060000c01b00200000000000070098000000000000000009c0000000000000000032000000260120000000000000000000000000000000000000b0000000001482401c078020170000000282100003003808,
0x1000000000000054000000000400280f815000000000000000000880003a000000020000000002201a0b8158280280480d0000000000000000008c0002f0160b007806000000000000000000000000000000000]

def keysC26 : List Nat := [0x94a32688a1e7c0]

def hashC26 : List Nat := [0x1]

def cacheC2 : List Nat := [0x5ad6b5ac00003e0080881014a5294a00000f8020200405294a5280000000080800010842108000000002000000294a5297fff83ff00e0c104e739ce7f8000ffc0322041294a5297e0003ff00c08104a5294a5f800007c0302001294a5297e00000000c080008421084f8000000030000039ce739c1ffffff00a8e104e739ce707ffff8002a3840318c63181ff83e000a84100a5294a507fe0f800283040210842101ff83e000a04100842108407fe00000281000210842101f003e000a00100842108407c00000028000039ce739c00003e000888100a5294a500000ffc0202041294a529400003e000808100a5294a50000000002020002108421000f83e000804100842108400000f800200040210842100000000008000006318c63003ffffc002384118c6318c00ffc000008e0006318c630000000000220001084210800000000008000021084210000000000020000000000000f800000004000000000000000f800000040,
0xdef7bdefe007c1f4848a0075ad6b5a07fff00120a1800def7bdec00fffe04808e1037bdef7b003ff0012023800def7bdec00003e0480881035ad6b5a00000f812020040ad6b5ad7ffffc1f40e0e006f7bdef7f83ffffd0323841ad6b5ad7e0003ff40c08106f7bdef707ffff8102a3840bdef7bdc1fffc0040a8e00294a529407fe0f810281040a5294a501f0000040a00002f7bdef7003fff810223840bdef7bdc00ffc004088e002b5ad6b500000f8102020409ce739cc00ffc004008e002739ce730001f00100228008c6318c400ffc004000e002318c63100000001000200084210840000000040000001ce739ceffc00ffc23a00416318c633ff003ff08e00105ef7bdeff8000ffc23220416b5ad6b7e0003ff08c08105ce739ce07fe0f8022a1040739ce7381f003e008a801018c6318c07fe0f8022810406318c6301f0000008a00001ef7bdef00000ffc22220417bdef7bc00003e008888101ce739ce00000f802220040,
0x3ffffffffffff00123a3800f7bdef7bff003e048e80103def7bdeffc0000123a0000ef7bdef7ff003ff48e08107bdef7bdffc000012382000e739ce73fff83e048e041039ce739cffc00ffd2380041e739ce73ff0000048e00003fffffff07ffff8122a3840f7bdef781ffffe048a861039ce739c07c000012280000]

def C2 : Certificate :=
  ⟨[0, 6, 11, 12, 13, 17, 19, 20, 21, 25, 28], 304226304, [2625600, 3153985, 33685568, 268580864, 305659904], [(0, 13), (0, 17), (0, 21), (0, 25), (0, 28), (6, 13), (6, 17), (6, 21), (6, 25), (6, 28), (11, 13), (11, 17), (11, 21), (11, 25), (11, 28), (12, 13), (12, 17), (12, 21), (12, 25), (12, 28), (19, 13), (19, 17), (19, 21), (19, 25), (19, 28), (20, 13), (20, 17), (20, 21), (20, 25), (20, 28)], [0, 0, 7, 33, 77, 47, 1],
    [keysC20, keysC21, keysC22, keysC23, keysC24, keysC25, keysC26], 67, 11, 305805377, false, [1, 1, 16, 128, 256, 128, 2],
    [hashC20, hashC21, hashC22, hashC23, hashC24, hashC25, hashC26], 30, 30, 75, cacheC2⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem decC2_0 : ∀ j, 0 ≤ j → j < 24 → cacheTest C2 j = true :=
  span_ok (by decide +kernel : span (cacheTest C2) 24 0 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem decC2_24 : ∀ j, 24 ≤ j → j < 48 → cacheTest C2 j = true :=
  span_ok (by decide +kernel : span (cacheTest C2) 24 24 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem decC2_48 : ∀ j, 48 ≤ j → j < 72 → cacheTest C2 j = true :=
  span_ok (by decide +kernel : span (cacheTest C2) 24 48 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem decC2_72 : ∀ j, 72 ≤ j → j < 75 → cacheTest C2 j = true :=
  span_ok (by decide +kernel : span (cacheTest C2) 3 72 = true)

theorem goodCacheC2 (i : Nat) (hi : i < C2.cacheCount) : cacheTest C2 i = true :=
  (range_split (range_split decC2_0 decC2_24) (range_split decC2_48 decC2_72)) i (Nat.zero_le i) hi

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem dataC22_0 : ∀ j, 0 ≤ j → j < 7 → testState C2 emptyCut 2 j = true :=
  span_ok (by decide +kernel : span (testState C2 emptyCut 2) 7 0 = true)

theorem levelC22 : ∀ j, 0 ≤ j → j < 7 → testState C2 emptyCut 2 j = true := dataC22_0

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem dataC23_0 : ∀ j, 0 ≤ j → j < 24 → testState C2 emptyCut 3 j = true :=
  span_ok (by decide +kernel : span (testState C2 emptyCut 3) 24 0 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem dataC23_24 : ∀ j, 24 ≤ j → j < 33 → testState C2 emptyCut 3 j = true :=
  span_ok (by decide +kernel : span (testState C2 emptyCut 3) 9 24 = true)

theorem levelC23 : ∀ j, 0 ≤ j → j < 33 → testState C2 emptyCut 3 j = true := (range_split dataC23_0 dataC23_24)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem dataC24_0 : ∀ j, 0 ≤ j → j < 24 → testState C2 emptyCut 4 j = true :=
  span_ok (by decide +kernel : span (testState C2 emptyCut 4) 24 0 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem dataC24_24 : ∀ j, 24 ≤ j → j < 48 → testState C2 emptyCut 4 j = true :=
  span_ok (by decide +kernel : span (testState C2 emptyCut 4) 24 24 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem dataC24_48 : ∀ j, 48 ≤ j → j < 72 → testState C2 emptyCut 4 j = true :=
  span_ok (by decide +kernel : span (testState C2 emptyCut 4) 24 48 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem dataC24_72 : ∀ j, 72 ≤ j → j < 77 → testState C2 emptyCut 4 j = true :=
  span_ok (by decide +kernel : span (testState C2 emptyCut 4) 5 72 = true)

theorem levelC24 : ∀ j, 0 ≤ j → j < 77 → testState C2 emptyCut 4 j = true := (range_split (range_split dataC24_0 dataC24_24) (range_split dataC24_48 dataC24_72))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem dataC25_0 : ∀ j, 0 ≤ j → j < 24 → testState C2 emptyCut 5 j = true :=
  span_ok (by decide +kernel : span (testState C2 emptyCut 5) 24 0 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem dataC25_24 : ∀ j, 24 ≤ j → j < 47 → testState C2 emptyCut 5 j = true :=
  span_ok (by decide +kernel : span (testState C2 emptyCut 5) 23 24 = true)

theorem levelC25 : ∀ j, 0 ≤ j → j < 47 → testState C2 emptyCut 5 j = true := (range_split dataC25_0 dataC25_24)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem dataC26_0 : ∀ j, 0 ≤ j → j < 1 → testState C2 emptyCut 6 j = true :=
  span_ok (by decide +kernel : span (testState C2 emptyCut 6) 1 0 = true)

theorem levelC26 : ∀ j, 0 ≤ j → j < 1 → testState C2 emptyCut 6 j = true := dataC26_0

theorem levelsC2 : ∀ s ≤ 6, ∀ i < count C2 s, testState C2 emptyCut s i = true := by
  intro s hs
  interval_cases s

  · intro i hi
    change i < 0 at hi
    omega

  · intro i hi
    change i < 0 at hi
    omega

  · exact fun i hi => levelC22 i (Nat.zero_le i) hi

  · exact fun i hi => levelC23 i (Nat.zero_le i) hi

  · exact fun i hi => levelC24 i (Nat.zero_le i) hi

  · exact fun i hi => levelC25 i (Nat.zero_le i) hi

  · exact fun i hi => levelC26 i (Nat.zero_le i) hi

theorem lowC2 : Lower (dom C2) C2.roots C2.target 7 :=
  verifiedLower (C := C2) (cut := emptyCut) (cap := 6) (start := 4)
    (by decide) (by decide +kernel) (by simp [emptyCut])
    goodCacheC2 levelsC2 (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide)

def keysC30 : List Nat := []

def hashC30 : List Nat := [0x0]

def keysC31 : List Nat := []

def hashC31 : List Nat := [0x0]

def keysC32 : List Nat := [0x1677828f80000000000a1153efc00000000000004d8350000000000000257f93e0000000000012bf360]

def hashC32 : List Nat := [0x400000000000000000000060040000000001002800]

def keysC33 : List Nat := [0xb3bc3c6557c0000000519a9f72abe0000000257eccd0f1f000000012bf466a78f8000000095fa3343c78000000048fd19a1e3e0000000247a8cd0f1f00000001238466878f8000000091ba3343c7c000000048d519a1e3e0000000244c8cd0f1f00000001215466838f8000000090aa334147c0000000485509a1e3e0000000242a8450f1f00000001038466a7df8000000081333bc3c7c00000000004d57583e000000000025c06abf000000000012bf766b7800000000095f9baff00000000004afcd83e0000000000257e6c10f00000000012bf36046600000000095f9aa9b00000000004afcc03e7c00000000257e6006c00000000012a0355f8000000000094f9aafc00000000004a00d57f800000000020c0601a800000000010602bfcff00000000083015f9b00000000004180afcd000000000020c057e6000000000000012bf360]

def hashC33 : List Nat := [0x480000a800000000000190220040000c00000000000000000000000000700180000006c0000000a00000000000000000000000000000000004c0000002c078000000000000000f000040000020240000580400006800017,
0x4000000000000084000070000000e8080000000000000000011000000000000000000000480000008c0700d0280600501f0000000000000000003000]

def keysC34 : List Nat := [0x95fa3338043c0000004afcd57e03f8000000257e6abf01f3e0000012bf355878fe000000095f9aac307c00000004afcd5519bf8000000257e6aa8c1f000000012bf355375f8000000095f9a823343c0000004afcd1119a1e000000257e6010f17320000012bf30076687800000095f9802335bc0000004afcc0119a1e000000257e6008ccf0e0000012b8355466f800000009531aac3c7c00000004a64d561e3e0000000250e6aa8cdf00000001255466878f8000000091ea3343c7c000000048dd19a1e3e0000000240057e8cd0f00000010702bf355f8000000083215f9aafc00000004180d57503e000000020c05fe6abf000000010602bfcaaf8000000083015f9bafc00000004180afcd57f800000020c057e6abf000000010602bf300f8000000083015f98043c0000004180afcc011980000020c057e6006aa000001060280355f8000000083014015f9aa80000041801fcafcd5400000204057e6abf000000000010602bf300,
0x95f9aac3c6337c00004afcd5519b1e3e0000257e6aa8cd0f1f000012bf355466860f8000095f9aaa3341c7c00004afcd5519a0a3e0000257e6aa8c10f1f000012bf355426878f8000095f9aaa1143c7c00004afcd4119a1e3e0000257e6888cd0f1f000012bf315466878f8000095f988a3343c7c00004afcc1519a1e3e0000257e6008cd0f1f000012b8355466878f800009531aaa3343c7c00004954afd19a1e3e0000247a8cd0f16fbf0000123d355466878f8000091e95fa3343c7c000048dd199dde1e3e0000246e6aa8cd0f1f000012372bf466878f8000090aa3343c7c07df800485519a1e32abe0000242a57e8cd0f1f000012002bf466878f8000083015f9aae3f7c000040e085519a1e3e0000204c42a8cd0f1f00000001355878d66f800000009aab3bc3c7c00000004d5519b5e3e000000026aa8cd4fbf00000001300466878d4000000095fa3343c67f8000004afd19a1e2de000000257e8cd0f16000000012bf466766878,
0x1355466878ebff800009aaa3343c55ffc00004d55199afe1e3e0000257eeef0f1955f000012bf466b7dcaaf8000095fa3343c7bffc00004afd19a1e3d57e0000257e8cd0f16fbf000012bf466878b78f8000095fa3343c5aafc00004afd19a1e2c03e0000257e8cd0f14fbf000012bf466777878f8000095fa333b343c7c00004afd199d561e3e0000257e8cce010f1f000012bf466677878f8000095f9bfa3343c7c00004afcdf519a1e3e0000257e6ee8cd0f1f000012bf375466878f80]

def hashC34 : List Nat := [0x1e00000000094138000000000000382b0000000004b0000000000001c000000000000981200000000000000000000000000000002300c0000000b8120140500000000017c0f05c08a1000800104a1900e00000000000000,
0xa855000000000000a40000000000c000218350400240400b030000000000000b40006506e00000000000000000000000882b0390000000005a0780b82a034000000010610601102101f0000000002f,
0x620000000009a000000000000001f0590000003103a05203400000000058098000000ec0001a05409c00058050000000050a20000000000008c0001b000000000000000001600000000c2b8000001040000000000027800,
0x4211c2e8530980001f800000000000000bc0000000000000000063000140000000900003003203a044000000660002d800032000248000000f40000006c000020000000e0000000000000000000000000000]

def keysC35 : List Nat := [0x95f9aaa3337fc3c7c04afcd5500119a1e3e0257e6aa7fe8cd0f1f012bf300355466878f8094015f9aaa3343c7c04854afcd5519a1e3e020fe57e6aa8cd0f1f010602bf355466878f8082815f9aaa3343c7c04110afcd5519a1e3e0207057e6aa8cd0f1f010262bf355466878f800009aaa3343c6a07c00004d5519a1e2bffe000026aa8ccdff0f1f000012bf466878caaf8000095fa3343c5befc00004afd199dde1e3e0000257e6ab0f1f01fcc0012bf355878b99f8000095f9aabbbc3c7c00004afcd5519be03fe000257e6aa8cd6fbf000012bf355466878ff800095f9aaa3343c7f30004afcd5519a1e3e0000257e6aa8ccf0ff000012bf300466878f8000095f9801aaa3343c0004a00d5519a1e3e0000250057e6aa8cd0f0001215355466878f8000090a95fa3343c7c000041fcafcd5519a1e00020c057e6ab0f1f000010602bf355466f8000081c15f9aaa337c00004098afcd561e3e0000000257e6008cd0f00000010602bf355f80,
0x12bf355466878f80ff895f9aaa3343c7c07f34afcd5519a1e3e03f5657e6aa8cd0f1f01f7f2bf355466878d40f8095f9aaa3343c6557c04afcd5519a1e31fbe0257e6aa8cd0f1733f012bf355466878b7df8095f9aaa3343c57ffc04afcd5519a0021e3e0257e6aa8ccf0f0f1f012bf355466777878f80]

def hashC35 : List Nat := [0x880003300003c13000000000018170600500900601201000024000000000000000b00d8130000c4028100000d008800000000000000000001580200200000000000000000000000d4170290000580000000000000000,
0x1780e03a0a80000000002c000250000000000003007800000014000000000000701080004e00000000000054038000000000000003e0000000000000011820010000140000000000003205a0300c80d03400000000]

def keysC36 : List Nat := [0x12bf355466878f80]

def hashC36 : List Nat := [0x1]

def cacheC3 : List Nat := [0x22222222f00f0f0f00c001288888888bc03c003c030004222222222f0000f0f00c000288888888bc00000000300000333333330fffffff00a00d78cccccccc3fc000000280300333333330f0fffff00a00578cccccccc3c3fc0000280150333333330f000ff000a00430cccccccc3c0000000280100222222220f0fffff00a00178888888883c3fc03c0280052222222220f000fff00a00038888888883c00000002800002222222200ff0f0f00800928cccccccc003ffffc020015e33333333000fff0f00800568cccccccc003fc000020015033333333000f0fff00800538cccccccc003c3c3c020014a3333333300000ff00080043088888888003c3c3c020004a2222222200000000008000004444444403fffffc000035e1111111100ff000000000d004444444403c03c0000003081111111100f0000000000c000000000003fc000000002400000000000f00f000000082044444444003fc00000001501111111100000ff00000043044444444000000000000100,
0xbbbbbbbb0f0fffff08a0057aeeeeeeec03fffc3c220035abbbbbbbb00fff00008800d426666666403ffc00020003509999999900f0000008000c0266666664003fc0002000150999999990000f000080004422222222000000000200000066666666ff000fff01e00039dddddddfc3fc3ffc070034e77777777f0f00ff001c00c319999999bc3fc3c3c070024a66666666f000000001c00001dddddddc3ffffffc068035e777777770f0fffff01a00579dddddddc03fc3ffc060034e7777777700f00ff001800c315555555403c03fc0040030c5555555500f0000001000c015555555400003fc0040010c55555555000000f0010004111111111000000000040000033333333ffffffff00e00d78cccccccfc3fffffc030035e33333333f0ffff0f00c00d68cccccccfc3fc3ffc030034e33333333f0ff0f0f00c00d28cccccccfc3c00000030030022222222f0ff0f0f00c009288888888bc3fc0000030024022222222f0f00f0000c008208888888bc3c000000300200,
0x3ffffffffffffc0002780350fffffffffff00ff009e00c33ffffffffffc000002780300eeeeeeeeffff0f0f09e0092bfffffffffc3ffffc278015eeeeeeeeeff0fffff09e0017bbbbbbbbbfc0000002780000fffffffff0ffffff09c00d7bbbbbbbbbc3fc3c3c270024aeeeeeeeef000000009c00003fffffffc3c3ffffc268015eddddddddf0fff00009400d4377777777c3c03fc0250030cddddddddf0f0000009400c0333333333c3c000002500200dddddddd0fffffff09200d7b777777743c03c3c02480114cccccccc0f0fffff0920017b7777777403ffffc0240035cdddddddd00fff00009000d437777777403c03fc0240030caaaaaaaaff0ff00f08e0014aeeeeeeefc3fffc3c230035abbbbbbbbf0fff00008c00d42aaaaaaabc3fc3c3c230024aaaaaaaaaf000000008c00002eeeeeeec3ffffffc228035e]

def C3 : Certificate :=
  ⟨[1, 2, 3, 4, 6, 8, 9, 19, 20, 21, 22, 25], 39846144, [2621790, 3146314, 4195084, 33555280, 41418752], [(1, 8), (1, 21), (1, 22), (1, 25), (2, 8), (2, 21), (2, 22), (2, 25), (3, 8), (3, 21), (3, 22), (3, 25), (4, 8), (4, 21), (4, 22), (4, 25), (6, 8), (6, 21), (6, 22), (6, 25), (9, 8), (9, 21), (9, 22), (9, 25), (19, 8), (19, 21), (19, 22), (19, 25), (20, 8), (20, 21), (20, 22), (20, 25)], [0, 0, 5, 36, 101, 53, 1],
    [keysC30, keysC31, keysC32, keysC33, keysC34, keysC35, keysC36], 73, 12, 41419614, false, [1, 1, 16, 128, 256, 128, 2],
    [hashC30, hashC31, hashC32, hashC33, hashC34, hashC35, hashC36], 30, 32, 91, cacheC3⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem decC3_0 : ∀ j, 0 ≤ j → j < 24 → cacheTest C3 j = true :=
  span_ok (by decide +kernel : span (cacheTest C3) 24 0 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem decC3_24 : ∀ j, 24 ≤ j → j < 48 → cacheTest C3 j = true :=
  span_ok (by decide +kernel : span (cacheTest C3) 24 24 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem decC3_48 : ∀ j, 48 ≤ j → j < 72 → cacheTest C3 j = true :=
  span_ok (by decide +kernel : span (cacheTest C3) 24 48 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem decC3_72 : ∀ j, 72 ≤ j → j < 91 → cacheTest C3 j = true :=
  span_ok (by decide +kernel : span (cacheTest C3) 19 72 = true)

theorem goodCacheC3 (i : Nat) (hi : i < C3.cacheCount) : cacheTest C3 i = true :=
  (range_split (range_split decC3_0 decC3_24) (range_split decC3_48 decC3_72)) i (Nat.zero_le i) hi

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem dataC32_0 : ∀ j, 0 ≤ j → j < 5 → testState C3 emptyCut 2 j = true :=
  span_ok (by decide +kernel : span (testState C3 emptyCut 2) 5 0 = true)

theorem levelC32 : ∀ j, 0 ≤ j → j < 5 → testState C3 emptyCut 2 j = true := dataC32_0

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem dataC33_0 : ∀ j, 0 ≤ j → j < 24 → testState C3 emptyCut 3 j = true :=
  span_ok (by decide +kernel : span (testState C3 emptyCut 3) 24 0 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem dataC33_24 : ∀ j, 24 ≤ j → j < 36 → testState C3 emptyCut 3 j = true :=
  span_ok (by decide +kernel : span (testState C3 emptyCut 3) 12 24 = true)

theorem levelC33 : ∀ j, 0 ≤ j → j < 36 → testState C3 emptyCut 3 j = true := (range_split dataC33_0 dataC33_24)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem dataC34_0 : ∀ j, 0 ≤ j → j < 24 → testState C3 emptyCut 4 j = true :=
  span_ok (by decide +kernel : span (testState C3 emptyCut 4) 24 0 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem dataC34_24 : ∀ j, 24 ≤ j → j < 48 → testState C3 emptyCut 4 j = true :=
  span_ok (by decide +kernel : span (testState C3 emptyCut 4) 24 24 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem dataC34_48 : ∀ j, 48 ≤ j → j < 72 → testState C3 emptyCut 4 j = true :=
  span_ok (by decide +kernel : span (testState C3 emptyCut 4) 24 48 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem dataC34_72 : ∀ j, 72 ≤ j → j < 96 → testState C3 emptyCut 4 j = true :=
  span_ok (by decide +kernel : span (testState C3 emptyCut 4) 24 72 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem dataC34_96 : ∀ j, 96 ≤ j → j < 101 → testState C3 emptyCut 4 j = true :=
  span_ok (by decide +kernel : span (testState C3 emptyCut 4) 5 96 = true)

theorem levelC34 : ∀ j, 0 ≤ j → j < 101 → testState C3 emptyCut 4 j = true := (range_split (range_split (range_split dataC34_0 dataC34_24) (range_split dataC34_48 dataC34_72)) dataC34_96)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem dataC35_0 : ∀ j, 0 ≤ j → j < 24 → testState C3 emptyCut 5 j = true :=
  span_ok (by decide +kernel : span (testState C3 emptyCut 5) 24 0 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem dataC35_24 : ∀ j, 24 ≤ j → j < 48 → testState C3 emptyCut 5 j = true :=
  span_ok (by decide +kernel : span (testState C3 emptyCut 5) 24 24 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem dataC35_48 : ∀ j, 48 ≤ j → j < 53 → testState C3 emptyCut 5 j = true :=
  span_ok (by decide +kernel : span (testState C3 emptyCut 5) 5 48 = true)

theorem levelC35 : ∀ j, 0 ≤ j → j < 53 → testState C3 emptyCut 5 j = true := (range_split (range_split dataC35_0 dataC35_24) dataC35_48)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem dataC36_0 : ∀ j, 0 ≤ j → j < 1 → testState C3 emptyCut 6 j = true :=
  span_ok (by decide +kernel : span (testState C3 emptyCut 6) 1 0 = true)

theorem levelC36 : ∀ j, 0 ≤ j → j < 1 → testState C3 emptyCut 6 j = true := dataC36_0

theorem levelsC3 : ∀ s ≤ 6, ∀ i < count C3 s, testState C3 emptyCut s i = true := by
  intro s hs
  interval_cases s

  · intro i hi
    change i < 0 at hi
    omega

  · intro i hi
    change i < 0 at hi
    omega

  · exact fun i hi => levelC32 i (Nat.zero_le i) hi

  · exact fun i hi => levelC33 i (Nat.zero_le i) hi

  · exact fun i hi => levelC34 i (Nat.zero_le i) hi

  · exact fun i hi => levelC35 i (Nat.zero_le i) hi

  · exact fun i hi => levelC36 i (Nat.zero_le i) hi

theorem lowC3 : Lower (dom C3) C3.roots C3.target 7 :=
  verifiedLower (C := C3) (cut := emptyCut) (cap := 6) (start := 4)
    (by decide) (by decide +kernel) (by simp [emptyCut])
    goodCacheC3 levelsC3 (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide)

def aux0_0 : List (Nat × Nat) := [(1, 0)]

def aux0_1 : List (Nat × Nat) := [(1, 0), (4098, 262400), (4100, 524544), (4104, 540928), (4112, 786688), (4128, 803072), (4160, 819456), (4223, 1122560), (4352, 1048832), (4608, 1065216), (4927, 266496), (5120, 1081600), (5471, 528640), (5742, 545024), (6031, 844032), (6144, 1097984), (6519, 790784), (6778, 807168), (7091, 565504), (7292, 823552), (7637, 286976), (7912, 8448), (8087, 1052928), (8106, 1069312), (8140, 1085696), (8176, 1102080)]

def aux0_2 : List (Nat × Nat) := [(1, 0), (4368, 1343279616), (4371, 1342743040), (4383, 1346912768), (4439, 1347191296), (4616, 1360040448), (4618, 1359798784), (4648, 1358963200), (4666, 1363935744), (4714, 1363968512), (4887, 1347437056), (4906, 1364197888), (5192, 1375740416), (5212, 1380712960), (5399, 1347453440), (5452, 1380975104), (5471, 528640), (5674, 1364230656), (5708, 1380991488), (6264, 1397244416), (6512, 1397752320), (6698, 1364247040), (6768, 1397768704), (6778, 807168), (7244, 1381024256), (7280, 1397785088), (8072, 1414021632), (8080, 1414267392), (8128, 1414300160), (22411898, 826806784), (22412412, 843584000), (22413260, 1112019456), (27765884, 843862528), (27766768, 1129075200)]

def aux0_3 : List (Nat × Nat) := [(17894010, 1650396517120), (91799137404, 864115233536)]

def aux0_4 : List (Nat × Nat) := []

def aux0_5 : List (Nat × Nat) := []

def aux0_6 : List (Nat × Nat) := []

def cutData0 : List (List (Nat × Nat)) := [aux0_0, aux0_1, aux0_2, aux0_3, aux0_4, aux0_5, aux0_6]

def aux1_0 : List (Nat × Nat) := [(1, 0)]

def aux1_1 : List (Nat × Nat) := [(1, 0), (2084, 262400), (2088, 524544), (2096, 540928), (2175, 1122560), (2304, 1048832), (2414, 790784), (2560, 1065216), (2676, 807168), (2878, 266496), (3015, 565504), (3072, 1081600), (3192, 823552), (3390, 528640), (3531, 286976), (3644, 545024), (3793, 8448), (4014, 1052928), (4020, 1069312), (4024, 1085696), (4031, 844032), (4032, 1102080)]

def aux1_2 : List (Nat × Nat) := [(1, 0), (2340, 1343246848), (2344, 1343263232), (2368, 1397752320), (2414, 790784), (2608, 1360040448), (2624, 1397768704), (2676, 807168), (2862, 1347437056), (2868, 1364197888), (3120, 1376801280), (3136, 1397785088), (3192, 823552), (3374, 1347453440), (3384, 1380975104), (3636, 1364230656), (3640, 1380991488), (4032, 1102080), (4268862, 272892416), (4277566, 541590016), (4294204, 558383616), (4945856, 1129058816), (5481931, 826565120), (5482432, 1129075200), (6175864, 843620864), (6539200, 1129091584)]

def aux1_3 : List (Nat × Nat) := [(5482432, 1129075200), (6539200, 1129091584)]

def aux1_4 : List (Nat × Nat) := []

def aux1_5 : List (Nat × Nat) := []

def aux1_6 : List (Nat × Nat) := []

def cutData1 : List (List (Nat × Nat)) := [aux1_0, aux1_1, aux1_2, aux1_3, aux1_4, aux1_5, aux1_6]

def aux2_0 : List (Nat × Nat) := [(1, 0)]

def aux2_1 : List (Nat × Nat) := [(1, 0), (2050, 524544), (2056, 786688), (2080, 819456), (2111, 1122560), (2306, 262400), (2368, 1048832), (2432, 1065216), (2560, 1081600), (2922, 528640), (2995, 545024), (3011, 844032), (3072, 1097984), (3454, 790784), (3549, 565504), (3646, 823552), (3692, 286976), (3765, 8448), (4042, 1052928), (4066, 1085696), (4092, 1102080)]

def aux2_2 : List (Nat × Nat) := [(1, 0), (2304, 1409548800), (2306, 262400), (2322, 1359745536), (2368, 1048832), (2370, 1343246848), (2376, 1342743040), (2448, 1360056832), (2449, 1359520256), (2483, 1363968512), (2592, 1375740416), (2850, 1380188672), (2914, 1380975104), (2995, 545024), (3390, 1396965888), (3392, 1410077184), (3452, 1397752320), (3454, 790784), (3618, 1381024256), (3644, 1397785088), (4723490, 1380188672), (4850611, 558891520), (5243827, 1107841536), (6135166, 558633472), (6135358, 843600384)]

def aux2_3 : List (Nat × Nat) := [(2322, 1359745536), (2850, 1380188672), (4724688, 1723104232192), (5870974, 1689281893120), (5968819, 1688996434688), (6135356, 1706209858304)]

def aux2_4 : List (Nat × Nat) := []

def aux2_5 : List (Nat × Nat) := []

def aux2_6 : List (Nat × Nat) := []

def cutData2 : List (List (Nat × Nat)) := [aux2_0, aux2_1, aux2_2, aux2_3, aux2_4, aux2_5, aux2_6]

def aux3_0 : List (Nat × Nat) := [(1, 0)]

def aux3_1 : List (Nat × Nat) := [(1, 0), (4152, 786688), (4164, 540928), (4176, 803072), (4192, 819456), (4223, 1122560), (4629, 262400), (4736, 1048832), (4864, 1065216), (5119, 266496), (5120, 1081600), (6023, 844032), (6144, 1097984), (7037, 807168), (7065, 565504), (7294, 823552), (7338, 286976), (7488, 8448), (8166, 1085696), (8184, 1102080)]

def aux3_2 : List (Nat × Nat) := [(1, 0), (4608, 1409548800), (4629, 262400), (4669, 1342984704), (4774, 1343263232), (4792, 1343279616), (4864, 1065216), (4869, 1359798784), (4932, 1360040448), (4944, 1360056832), (5216, 1376834048), (5751, 1380188672), (5990, 1380991488), (6240, 1393594880), (6781, 1396965888), (6912, 1410093568), (7032, 1397768704), (7037, 807168), (7270, 1381024256), (7288, 1397785088), (17007125, 805569024), (17173630, 843874816)]

def aux3_3 : List (Nat × Nat) := [(4669, 1342984704), (17009277, 1705371239168)]

def aux3_4 : List (Nat × Nat) := []

def aux3_5 : List (Nat × Nat) := []

def aux3_6 : List (Nat × Nat) := []

def cutData3 : List (List (Nat × Nat)) := [aux3_0, aux3_1, aux3_2, aux3_3, aux3_4, aux3_5, aux3_6]

def cutSection (C : Certificate) (data : List (List (Nat × Nat))) (s : Nat) (ws : List Nat) : Bool :=
  let q := min (6 + ws.countP (isConstB (dom C)) - s) 6
  let need := ((ws.filter fun w => !(availB (dom C) C.roots w)).map (projBit C.positions)).eraseDups
  let k := code C.positions.length need
  let group := data.getD q []
  let i := bsr (fun j => (group.getD j (0, 0)).1) k 14 0 group.length
  let v := group.getD i (0, 0)
  (v.1 == k) && checkCutEntry (dom C) C.roots 7 s ws v.2

def keysParent0 : List Nat := []

def hashParent0 : List Nat := [0x0]

def keysParent1 : List Nat := []

def hashParent1 : List Nat := [0x0]

def keysParent2 : List Nat := [0x4e2767f0c71ff433ff80000]

def hashParent2 : List Nat := [0x800]

def keysParent3 : List Nat := [0x192b7557b1c7ff8cff181fc3ff76000000000000000000000000000000000884ecab47e3c3fe600fff01ffc00000000000000000000000000000000004427655a38181fc31c7ff80ffe000000000000000000000000000000000020e0c3c61c4ecfe1843fe867ff0000000000000000000000000000000000107061e30e0767f0c29ff433ff8000000000000000000000000000000000083830f1870303f8614ffa19ffcb00000000000000000000000000000000041c1878c109d956be07ff80ffe000000000000000000000000000000000020e0c3c6084eca11f03fff87ff0000000000000000000000000000000000107061430e2767f0c01fe003ff80000]

def hashParent3 : List Nat := [0x200c020018000020000000000000000000000000000050000000000001201c0000000800000000]

def keysParent4 : List Nat := [0x20e0c3c61e6ecff7a57feaf7c0fff01ffc00000000000000000000000000107061e30f3767fbd2bff433e07fff0ffe00000000000000000000000000083830f1879bb3fdc9580aa1f03fc007ff00000000000000000000000000041c1878c3cdd9fc2eafd55ec01fe003ff80000000000000000000000000020e0c3c61e6ecfe1756eaaf600ff001ffc00000000000000000000000000107061e30f3767f092b7557be07f800ffe00000000000000000000000000083830f18713b3f8600ff001ffc00007ffbaabc000000000000000000000041c1878c389d9fc24adf55ec01fe003ff80000000000000000000000000020e0c3c61c4ecfe1256eaaf604ff001ffc00000000000000000000000000107061e30e2767f092b7557b007f800ffe58000000000000000000000000083830f18713b3f8495baabd803fc007ff00000000000000000000000000041c1878c389d9fc24ac0550c01fe003ff80000000000000000000000000020e0c3c61c4e8fe1256eaaf600ff001ffcb0000000000000000000000000107061e30e2607f092b7557b007f800ffe58000000000000000000000000083830f1870303f81c4ecab5f03fc007ff00000000000000000000000000041c1878c24c599afe07f800fab81543ff80000000000000000000000000020e0c3c61262ccd7a5702a87c0ff001ffc00000000000000000000000000107061e30931600038181fc30a7fd0cffe00000000000000000000000000083830f182f3b2ad1c0c0fe1803fc007ff00000000000000000000000000041c1878c109d9568fc607f0c01fe003ff80000000000000000000000000020e0c3c6084ecab471303f8600ff001ffc00000000000000000000000000107061e30427655a38181fc3e07f800ffe00000000000000000000000000083830f18213b2ad1c0c0fe1a13fc007ff00000000000000000000000000041c1878c109d9568e0607f0c71fe003ff80000000000000000000000000020e0c3c6084ecab470303f8600fff01ffc00000000000000000000000000107061e30427655a38001e03007f800ffe00000000000000000000000000083830f18213b2841c0c0fe1803fc007ff00000000000000000000000000041c1878c10951540e2767f0c01fe003ff80000000000000000000000000020e0c3c608080aa0713b3f8600ff001ffc00000000000000000000000000107041420427655a38181fc3007f800ffe00000000000000000000000000083800f00213b2ad1c0c0fe1803fc007ff00000000000000000000000000040a1c50c07061e30e0607f0c01fe003ff9600000000000000000000000002050c28603830f18703b3f8600ff001ffc000000000000000000000000001028614301c1878c38181fc3007f800ffe58000000000000000000000000081030a18498b3359c0c0fe18f3fc007ff0000000000000000000000000004081850c07061e30e2767f0c01fe003ff8000000000000000000000000002010b00003830f1870303f8610ffa19ffc00000000000000000000000000100181e00931666b92b7557bfc7f800ffe0000000000000000000000000008002c0000e0c3c61c0c0fe1853fe867ff00000000000000000000000000040000780109d9568fc787fcc01fe003ff80000,
0xc95baabd8e3ffc67f8c0fe1ffbb3fdfffff000000000000000000000000064add55ec71ffe339f1666bff181fc3ffff8000000000000000000000000279bb3fdc95baabd8e3ffc67f8c0fe1ffffc00000000000000000000000013cdd9fecfc1878c92b01543007f800ffe0000000000000000000000000009e6ecfe07e3c3c6495baabd803fc007ff0000000000000000000000000004f3767f03f061e324add55ec01fe003ff8000000000000000000000000002713b3f8495baabd8e3ffc6695ff001ffc000000000000000000000000001389d9fc24add55ec01fe0031c7ff8cffe0000000000000000000000000009c0c0fe18e3ffc66bdbaabdcf8b335fffff00000000000000000000000004e0607f03cdd80024add55ec70000031c7ff8c00000000000000000000002498b335e38fff19af6eaaf7f8c0fe1ffffc000000000000000000000000124c599ae4add55eff1ffff3ffe0780ffffe00000000000000000000000009262ccd7256eaaf7f8fff19fff03f87ffff00000000000000000000000004931666b92b7557be07f800ff181e03ff8000000000000000000000000002498b335c95baabd8e303c07c0ff001ffc00000000000000000000000000124c599ae4add55ec01fe003fc60780ffe0000000000000000000000000009262ccd7256ea86600ff001fe303f87ff0000000000000000000000000004931666b92a61433007f800ff181fc3ff8000000000000000000000000002498b3359f830f19803fc00695c0aa1ffc00000000000000000000000000124c599ace2747fac71ffe33407fd50ffe0000000000000000000000000009262ccd670303f849530a19fe3fc007ff0000000000000000000000000004931666b38181e024add55eff1fe003ff8000000000000000000000000002498b000495baabd8e3ffc67f8c0fe1ffffc0000000000000000000000001109d9568e0607f03f061e33007f800ffe000000000000000000000000000884ecab42f0c3c61c0c0fe1803fc007ff00000000000000000000000000041e1e78c389d9fc24add55ec01fe003ff80000000000000000000000000020f0f3c61c0c0fe1256eaaf600ff001ffcb0000000000000000000000000107871e30e0607f092b7557b007f800ffe58000000000000000000000000083c30f18703b3f8495baabd803fc007ff00000000000000000000000000041e1878c38181fc24add55ec01fe003ff96000]

def hashParent4 : List Nat := [0x6000000000000000002b0700000000000010c0000008c000000000000d4078280000000000007e0cc00044000000000000000780002a000000028310000c007010074000000400000000000a00000000000,
0x24068000000000000000b000000000000090000001e0000000000000400000000000000000000000000000003208400000012016000000000040040000000000000000000068000000220000000003000000000,
0x580000000000000000000052098000000000000001b000000000270000000b8000000dc0e00000000000007028000000000000000000c00000000000000000000000000000000006c094000000000000000000000000000,
0x3e000100000000000980000000000000000000000000000000a80001a0000000007c0bc0000000008400008000000000190720000003b0000b40303d0440740002e00000022800000000000000000000000000008c20800]

def keysParent5 : List Nat := [0x81430a18498b3359c0c0fe07e3c3fe600ff001ffc000000000000000000040a1850c07861e30931666b38181fc3007f800ffe00000000000000000002040c28603830f18498b3359c0c0fe1813fc007ff00000000000000000001008591001c1878c38181fc24ac0550c01fe003ff800000000000000000008042c8100e0c3c61c0c0fe1803fc00695ffa19ffc00000000000000000004021640807061e30e0607f092b7557b007f800ffe00000000000000000002010b20403830f1870303f849530a19803fc007ff0000000000000000000100858000e0607f092b7557b1c7ff8cd2bfe003ff800000000000000000008042c0000f0f3c61c0c0fe1256eaaf600ff001ffc00000000000000000004021600007061e30e2767f092b7557b007f800ffe00000000000000000002010b00003830f1870303f8495baabd813fc007ff00000000000000000001008580001c1878c10101540e0607f0c01fe003ff800000000000000000008042c000040c28603830f1870303f8600ff001ffc00000000000000000004021444a24c599ace0607f0c71ffe33407fd50ffe00000000000000000002003ffff83830f18213b2ad1c0c0fe1803fc007ff0000000000000000000100181fc0931666b3f061e324add55ec01fe003ff80000000000000000000800c0fe00e0c3c61262ccd7256eaaf7c0ff001ffc0000000000000000000400607803cdd9fee4add55ec01fe003fc7fffcffe0000000000000000000200303c0126ecfd7256eaaf600ff001fe3fffe7ff0000000000000000000100181e00931666b92b7557bfc7fffcffe00003ffff800000000000000000800c0f00498b335c95baabd8e3ffc67c0ff001ffc00000000000000000004006078024c599ae4add55ec01fe003fc7ff8cffe0000000000000000000200303c01262ccd7256eaaf600ff001fe303f87ff0000000000000000000100181e00931666b92b7557b007f800ff000003ff80000000000000000000800c0f00498b3359f830f19256eaaf600ff001ffc00000000000000000004006078024c599acfc0000092b7557b007f800ffe0000000000000000000200303c003830f18498b335c95baabdf03fc007ff00000000000000000001000580001e1878c38181fc24add55ec01fe003ff800000000000000000008002c0000e0c3c61c4c0fe1256eaaf600ff001ffc000000000000000000040016000028614301c1878c38181fc3007f800ffe00000000000000000002000828403830f18213b2ad1c0c0fe1803fc007ff0000000000000000000100001e001c1878c109d9568e0607f0c01fe003ff800000000000000000000000000270303f81e6ec001256eaaf638fff19ffc00000000000000000000000000124c599ae4add55ec71ffe33fc607f0ffffe0000000000000000000000000884ecab470303f8600ff001f1f3c39fff00000000000000000000000000041c1878c3cdd9fee4add55ef81ffe03ff80000000000000000000000000020e0c3c61c4ecfe1256eaaf600ff001ffc00000000000000000000000000107061e30e0607f0c01fe003bd89aa5ffe00000000000000000000000000083830f18213b2ad600ff0018fcfc07fff0000000000000000000000000004007ffff07061e30427655a38181fc3007f800,
0x83830f18498b0001c0c0fe1254c286600ff001ffc000000000000000000041c1878c24c58000e06078092b7557b007f800ffe000000000000000000020e0c3c6084ecab470303f8600ff001ffc00007ffecab400000000000000107061e30427655a38181fc3007f800ffe00003ffe07f000000000000000083830f18213b2ad1c0c0fe1803fc007ff00001ffcc3c600000000000000041c1878c109d9568e0607f0c01fe003e3e7873ffe000000000000000000020e0c3c6084ecab470303f8600ff001dec4d52fff0000000000000000000107061e30427655a38181fc3007f800c7e7e03fff8000000000000000000083830f18213b2ad1c0c0fe07e3c3fe600ff001ffc000000000000000000041c1878c109d9568e00000038181fc3007f800ffe000000000000000000020e0c3c6084ecab42f3f3ef1c0c0fe1803fc007ff0000000000000000000107061e30425455038181fc0f3767f0c01fe003ff8000000000000000000083830f18212a2a81262c00070303f8600ff001ffc000000000000000000041c1878c10800000427655a38181fc3007f800ffe000000000000000000020e0c3c608080aa079bb3fddd5c0fe1803fc007ff0000000000000000000107061e3040405503cdd9fee4add55ef81fe003ff8000000000000000000083830f1820202a81262ccd671303f8600ff001ffc000000000000000000041c1878c10101540931666b38181fc3027f800ffe000000000000000000020e0c3c01262ccc070303f8495baabd803fc007ff0000000000000000000107001e00e0607f03cdd9fee4ac0550c01fe003ff8000000000000000000083800f00498b335c95baabdf03fff87ffc0fe1ffffc0000000000000000041c0078024c599ae4add55ef81fe003ff80000fff81fc00000000000000020e003c01262ccd670303f8600ff001a5702a87ff0000000000000000000107001e00931666038181fc24add55ec01fe003ff80000000000000000000838000000e0c3c6084ecab470303f8600ff001ffc00000000000000000004131660b38181fc24add55ec01fe0031c7ff8cffe00000000000000000002098b30583830f1870303f84153aa1d803fc007ff0000000000000000000104c5802ce0607f092b7557b1c7ff8cffe00003ffff8000000000000000008262c01670303f81f830f19256eaaf600ff001ffc00000000000000000004131600b07871e38e0607f092b7557b007f800ffe00000000000000000002098b00583830f1870303f8495baabdf03fc007ff0000000000000000000104c5802c1c1878c38181fc24ac0550c01fe003ff800000000000000000008262c0160e0c3c61c0c0fe1254c286600ff001ffc00000000000000000004131600b07061e30e0607f082a7543b007f800ffe00000000000000000002090b3041c0c0fe1256eaaf600ff0018e3ffc67ff00000000000000000001048598201c1878c38181fc24add55ec01fe003ff800000000000000000008202cc1070303f8495baabd8e3ffc6726ff001ffc000000000000000000040a1c50e04c5802c1c1878c38181fc3007f800ffe00000000000000000002050e28603830f18498b0001c0c0fe1803fc007ff0000000000000000000102861430931666b38181fc3007f800c71ffe33ff80000,
0x83830f18498b3359c4ecfe1256eaaf600ff001ffc000000000000000000041c1878c24c599ace2747fac01fe003ff80000fff015400000000000000020e0c3c61262ccd6713a3fd600ff001a03fea87ff0000000000000000000107061e30931666b389d1fea4ac0550c01fe003ff8000000000000000000083830f18498b3359c4c0fe1256eaaf604ff001ffc000000000000000000041c1878c24c599ace2607f092b01543007f800ffe000000000000000000020e0c3c61262ccd670333f9c95baabd803fc007ff0000000000000000000107061e30931666b38181fce4add55ec01fe003ff8000000000000000000083830f18498b3359c0c0fe1fe3fc007fdffabdffc000000000000000000041c1878c24c599ace0607f0d2bff57bfc7f800ffe000000000000000000020e0c3c61262ccd670303f8695ffabdf03ffc07ff0000000000000000000107061e30931666b38181fc34affd0cf81fffc3ff8000000000000000000083830f18498b3359c0c0fe1a03fea8695ff001ffc000000000000000000041c1878c24c599ace0607f0c01fe0034af855cffe000000000000000000020e0c3c61262ccd670303f8600ff001854fe877ff0000000000000000000107061e30931666b38181fc3007f800c29ff433ff8000000000000000000083830f18498b3359c0c0fe17f6eaaf7f8ff001ffc000000000000000000041c1878c24c599ace0607f092b7557be27f800ffe000000000000000000020e0c3c61262ccd670303f8495baabd8fc00007c0ff00000000000000000107061e30931666b38181fc24add55ec79fe003ff8000000000000000000083830f18498b3359c0c0fe125602a87c0ff001ffc000000000000000000041c1878c24c599ace0607f092a61433e07f800ffe000000000000000000020e0c3c61262ccd670303c0495baabdf03fc007ff0000000000000000000107061e30931666b38181e024add50cc01fe003ff8000000000000000000083830f18498b3359c0c0f01254c286600ff001ffc000000000000000000041c1878c24c599ace06000092b01543007f800ffe000000000000000000020e0c3c61262ccd67000000600ff001a5702a87ff0000000000000000000107061e30931666838181fc24add55ec01fe003ff8000000000000000000083830f18498b3301c0c0fe1256eaa8600ff001ffc000000000000000000041c1878c24c59980e0607f092b01543007f800ffe000000000000000000020e0c3c61262cc1070303f8495baa19803fc007ff0000000000000000000107061e30931660838181fc24a9850cc01fe003ff8000000000000000000083830f18498b3041c0c0f01256eaaf600ff001ffc000000000000000000041c1878c24c59100e0607f092b7557b007f800ffe000000000000000000020e0c3c61262c001256eaaf7c0fffe1fff03f87ffff00000000000000000107061e309316000389d1fc24add55ec01fe003ff8000000000000000000083830f18498b0001c0c0fe1256eaaf7c0ff001ffc000000000000000000041c1878c24c58000e0607f092b7557b027f800ffe000000000000000000020e0c3c61262c00070303f8495baa19803fc007ff0000000000000000000107061e30931600038181fc24ac0550c01fe003ff80000,
0x83830f187033ff99e6ecff7256eaaf600ff001ffc000000000000000000041c1878c38181fc0ff1666bbfb7557b007f800ffe000000000000000000020e0c3c61c0c0fe07f8b335c95baabdfe3fc007ff0000000000000000000107061e30e0607f03cdd9fefe07f800fabff57bff8000000000000000000083830f1870303f81e6ecff7a57feaf7c0ff001ffc000000000000000000041c1878c38181fc0f3767fbc01fe0034affd0cffe000000000000000000020e0c3c61c0c0fe079bb3fddd5baabdf03fc007ff0000000000000000000107061e30e0607f03cdd9fee4add55eff1fe003ff8000000000000000000083830f1870303f81e6ecff7256c2ae600ff001ffc000000000000000000041c1878c38181fc0f3767fb82a7543b007f800ffe000000000000000000020e0c3c61c0c0fe079bb3fc495baabd803fc007ff0000000000000000000107061e30e0607f03cdd9e224add55ec01fe003ff8000000000000000000083830f1870303f81e6ec001256eaaf7c0fffe1ffc000000000000000000041c1878c38181fc0f37600092b7557b1c7ff8cffe000000000000000000020e0c3c61c0c0fe0798b335fc0ff001f57feaf7ff0000000000000000000107061e30e0607f03cc599af4affd5ef81fe003ff8000000000000000000083830f1870303f81e62ccd7756eaaf7c0ff001ffc000000000000000000041c1878c38181fc0f31600b92b7557b007f800ffe000000000000000000020e0c3c61c0c0fe0713b3f8495baabd803fc007ff0000000000000000000107061e30e0600003cdd9fc24add55ec01fe003ff8000000000000000000083830f1870003c01e6ecff7803fc00695ffabdffc000000000000000000041c1878c38001e00f3767fb92a61433007f800ffe000000000000000000020e0c3c61c00000079bb3fdc9580aa1803fc007ff0000000000000000000107061e30e0000003cdd9fc24add55ec01fe003ff8000000000000000000083830f1869ab2a81c0c0fe1256eaaf600ff001ffc000000000000000000041c1878c24c599afe07f800fabff57bff80000fff81fc00000000000000020e0c3c61262ccd7a57feaf7c0ff001ffc00007ffc0fe000000000000000107061e30931666bc01fe0035edd55eff181fc3ff8000000000000000000083830f18498b335dd5baabdf03fc007ff00001fff03f800000000000000041c1878c24c599ae4add55eff1ffff3ffe07f0ffffe0000000000000000020e0c3c61262ccd7256eaaf7f8ff001ffc00007ffc0fe000000000000000107061e30931666b92b7557be07f800fff81fc3ffff80000000000000000083830f18498b335c95baabdf03fc007ff00001fff03f800000000000000041c1878c24c599ae4add55ec7e7e03fe07f800fff81fc00000000000000020e0c3c61262ccd7256eaaf638fff19fe303f87ffff00000000000000000107061e30931666b92b7557aeae07f0f81fe003ff8000000000000000000083830f18498b335c9580aa1f03fff87ffc0fe1ffffc0000000000000000041c1878c24c599ae4ac0550f81fe003ff80000fff81fc00000000000000020e0c3c61262ccd67e3c3fe600ff001a5702a87ff0000000000000000000107061e30931666b3cd81fc24add55ef81fe003ff80000,
0x9262c00070300001c0c0fe1256eaaf638fff19ffc000000000000000000045c587dc24c599ace0607f092a61433007f800ffe0000000000000000000221602a91262ccd670303f8600ff0018e3ffc67ff0000000000000000000110101540f3767fb3f061e324add55ec01fe003ff8000000000000000000088080aa0498b3359c4e8ff5803fc00638fff19ffc00000000000000000004404055024c599ace0607f0c71ffe334aff800ffe000000000000000000020f0f3c61262ccd670303f8495baabd803fc007ff0000000000000000000107871f38931666b38181fc24a9850cc01fe003ff8000000000000000000083c38f1c498b3359c0c0fe1256eaaf600ff001ffc000000000000000000041e1c78c24c58000e0607f092b7557b007f800ffe000000000000000000020f0c3c61262ccd671303f8495baabd803fc007ff0000000000000000000107861e30931666b38181fc24add55ec09fe003ff8000000000000000000083c30f18498b3359c0c0fe1254c286600ff001ffc000000000000000000041e1878c10101540931666b38181fc3007f800ffe000000000000000000020e3ffff9262ccd670303f849530a19803fc007ff00000000000000000001070ffebc931666b38181fc24add55ec01fe003ff800000000000000000008383ff1e70303f81e6ecff7256eaaf600ff001ffc000000000000000000041c1ff8f24c599ace0607f0c01fe0034affd5effe000000000000000000020e0ffc79262ccd670303f8495bfabf803fc007ff000000000000000000010707fe3c931666b38181fc24add55ec01fe003ff800000000000000000008383ff1e498b3359c0c0fe125602a8600ff001ffc000000000000000000041c1e78f24c599ace0607f092b7557b007f800ffe000000000000000000020e0c3c79262ccd670303f8495baabd803fc007ff0000000000000000000107061e30f3767fb92b7557be07fff0fff81fc3ffff80000000000000000083830f1879bb3fdc95baabdf03fc007ff00001fff03f800000000000000041c1878c3cdd9fee4add55ef81fe003e07fff0ffe000000000000000000020e0c3c61e6ecff7256eaaf695ff001f03fff87ff0000000000000000000107061e30f3767fb92b7557b007f800fabfffc3ff8000000000000000000083830f1879bb3fdc95baabd803fc007c0fff01ffc000000000000000000041c1878c3cdd9fee4ac0550c01fe003e07fff0ffe000000000000000000020e0c3c61e6ecff725602a85d5c0fe1803fc007ff0000000000000000000107061e30f3767fb92a61433007f800f81fffc3ff8000000000000000000083830f1879bb3fd9f8f0ff925602a8600ff001ffc000000000000000000041c1878c3cdd9fc24add55ef81fffc3ff80000ffffe0000000000000000020e0c3c61e6ecfe1256eaaf5d5faffd803fc007ff0000000000000000000107061e30f3767f03f1e1ff24add55ec01fe003ff8000000000000000000083830f18798b335dd5baabd803fc007ff00001fff03f800000000000000041c1878c3cc599ae4add55ef81fe003ff80000fff81fc00000000000000020e0c3c61c4ecfe1256eaaf600ff001a57fc007ff0000000000000000000107061e30e2767f092a000024add55ec01fe003ff80000,
0x9262ccd670303f8410baa19803fc0063cfff9dffc00000000000000000004931666b38181fc0fe1878c92b7557b007f800ffe00000000000000000002498b3359c0c0fe07e3c3fe600ff001a57fe867ff0000000000000000000124c599ace0607f03f1e1ff3007f800d2a61433ff800000000000000000009262ccd670303f81f8f0ff9256ea86600ff001ffc00000000000000000004931666b38181fc0fc787fc82a7543b007f800ffe00000000000000000002498b3359c0c0fe07e3c3c65d5faabd803fc007ff0000000000000000000124c599ace0607f03f1e1e324add55ef81fe003ff800000000000000000009262ccd670303f81f830f19f03fc007d5ffabdffc00000000000000000004931666b38181fc0fc1878cd2bff57be07f800ffe00000000000000000002498b3359c0c0fe07e0c3c65d5baabdf03fc007ff0000000000000000000124c599ace0607f03f061e324add55eff1fe003ff800000000000000000009262ccd670303f81f830f19256eaaf7c0ff001ffc00000000000000000004931666b38181fc0fc1878c92b01543007f800ffe00000000000000000002498b3359c0c0fe07e0c3c649530a19803fc007ff0000000000000000000124c599ace0607f03f0000024a9850cc01fe003ff800000000000000000009262ccd670303c0495baabdf03fc007f8fff19ffc00000000000000000004931666b38181e024add55ec71ffe33ff80000ffffe000000000000000002498b3359c0c0f01256eaaf600ff001fe3fffe7ff0000000000000000000124c599ace06078092b7557b007f800ff1ffe33ff800000000000000000009262ccd670303c0495baabd803fc0063800001ffc00000000000000000004931666b38181e024add50cc01fe0031c7ff8cffe00000000000000000002498b3359c0c0f007e3c3fe495baabd803fc007ff0000000000000000000124c599ace0607803f1e1e324add55ec01fe003ff800000000000000000009262ccd670303c01f830f19256eaaf600ff001ffc00000000000000000004931666b381800024add55ec71ffe33ffe07f0ffffe000000000000000002498b3359c000001256eaaf638fff19fff03f87ffff00000000000000000124c599ace00000092b7557b007f800c7181e03ff800000000000000000009262ccd64e0c3f61c0c0fe1254c286600ff001ffc00000000000000000004931666838181fc24add55ec01fe0031c7ff8cffe00000000000000000002498b3301c0c0fe1256eaaf638fff19ffc00007ffff00000000000000000124c59820e0607f092b7557b1c7ff8cffe00003ffff8000000000000000009262cc1070303f8495baa19803fc00638fff19ffc00000000000000000004931660838181e024add55ec01fe0031c7ff8cffe00000000000000000002498b1159c0c0fe1256eaaf600ff0018e3ffc67ff0000000000000000000124c58000e0607f092b7557b1c7ff8cfff81fc3ffff8000000000000000009262c00070303f8495baabd8e3fc00638fff19ffc00000000000000000004931600038181fc24add55ec70000031c7ff8cffffe000000000000000002498b0001c0c0fe07e3c3c6495baabd803fc007ff0000000000000000000124c58000e0607f03f061e324add55ec01fe003ff80000,
0x9262ccd670303f8495baabdf03fc007f830f19ffc00000000000000000004931666b38181fc24add55ec71ffe33ffe0780ffffe000000000000000002498b3359c0c0fe1256eaaf638fff19ffe02a87ffff00000000000000000124c599ace0607f092b7557b1c7ff8cffe59823ffff8000000000000000009262ccd670303f8495baabd8e3ffc67ff28895ffffc000000000000000004931666b38181fc24add55ec71ffe33ff80660ffffe000000000000000002498b3359c0c0fe1256eaaf638fff19ffc0039fffff00000000000000000124c599ace0607f092b7557b1c7ff8cffe00003ffffd500000000000000009262ccd670303f8495baabd8e3ffc67f8ff001ffc00000000000000000004931666b38181fc24add55ec71ffe33fc607f0ffffe000000000000000002498b3359c0c0fe1256eaaf638fff19fe000007ffff00000000000000000124c599ace0607f092b7557b1c7ff8cc7ffe003ff800000000000000000009262ccd670303f8495baabd8e3ffc663f00001ffffc000000000000000004931666b38181fc24add55ec71ffe03ffe07f0ffffe000000000000000002498b3359c0c0fe1256eaaf638ffa01ffc00007ff80aa000000000000000124c599ace0607f092b7557b1c60780c71ffe33ffff8000000000000000009262ccd670303f8495baabd81ffc01e38fff19ffc00000000000000000004931666b38181fc24add55ec09fe0031e7ff8cffe00000000000000000002498b3359c0c0fe1256eaaf604ff0018e3ffc67ff0000000000000000000124c599ace0607f092b7557b007fc40c71ffe33ff800000000000000000009262ccd670303f8495baabd803fc39e38fff19ffc00000000000000000004931666b38181fc24add55ec01fe0031e7ff8cffe00000000000000000002498b3359c0c0fe1256eaaf600ff0018e3ffc7fff0000000000000000000124c599ace0607f092b754331c7ff8cffe00003ffff8000000000000000009262ccd670303f8495baa19803fc007f8ffff9ffc00000000000000000004931666b38181fc24add50cc01fe0031c00000ffe00000000000000000002498b3359c0c0fe1256c2ae600ff0018e3ffc67ff0000000000000000000124c599ace0607f092b015431c7ff8cfff81fc3ffff8000000000000000009262ccd670303f849580aa18e3ffc67ff00001ffffc000000000000000004931666b38181fc24ac0550c71ffe334affd50ffe00000000000000000002498b3359c0c0fe125602a8600ff0018e3ffc07ff0000000000000000000124c599ace0607f092b01543007f800c7181e03ff800000000000000000009262ccd670303f849530a198e3ffc67ff00001ffffc000000000000000004931666b38181fc24a9850cc01fe003fc7fffcffe00000000000000000002498b3359c0c0fe1254c286600ff0018e000007ff0000000000000000000124c599ace0607f092a000031c7ff8cd01ff543ff800000000000000000009262ccd670303f8415baa1d803fc00638fff19ffc00000000000000000004931666b38181fc20a9d50ec01fe0031c7ff8cffe00000000000000000002498b3359c0c0fe1052ea86600ff0018e3ffc67ff0000000000000000000124c599ace0607f0821754331c7ff8cd2bfe003ff80000,
0x9262ccd7256eaaf600ff001fe3ffc67ff00001fff03f80000000000000004931666b92b7557b007f800ff181fc3ff80000fffffe30000000000000002498b335c95baabd803fc007f8c0fe1ffc00007ff30f1800000000000000124c599ae4add55ec01fe003fc1878cffe00003ffe07f00000000000000009262ccd7256eaaf600ff0018e303c07f8ffff9ffc00000000000000000004931666b92b7557b007f800c7181e03fc607f0ffe00000000000000000002498b335c10baa19256eaaf600ff001fe303f87ff0000000000000000000124c599acfc787fc92b7557b1c7ff8cfff81fc3ffff8000000000000000009262ccd67e3c3fe495baabd803fc007ff00001fff03c00000000000000004931666b3f1e1ff24add55ec01fe0031c60780ffe00000000000000000002498b3359f8f0ff9254c286600ff001ffc00007ffc0fe000000000000000124c599acfc7878c92b7557b007f800fff81fc3ffff8000000000000000009262ccd67e3c3c6495baabd803fc007ff00001fff03f80000000000000004931666b3f061e33007f800d2bff57bff80000fff81fc0000000000000002498b3359f830f19756eaaf600ff001ffc00007ffc0fe000000000000000124c599acfc1878c92b7557be07f800ffe00003ffe07f00000000000000009262ccd67e0c3c6495baabd803fc007ffc0fe1ffffc000000000000000004931666b3f061e324add55ec01fe003ff80000fff81fc0000000000000002498b3359f830f19256eaaf5d5c0fe1803fc007ff0000000000000000000124c599acfc1878c92b01543007f800ffe00003ffe07f00000000000000009262ccd67e003c0495baabd803fc007ff00001fff03f80000000000000004931666b3cd81fc0fc1878c92b7557b007f800ffe00000000000000000002498b3359c4c0fe1256eaaf600ff0018e3ffc67ff0000000000000000000124c599ace0607f392b7557b007f800c71ffe33ff800000000000000000009262ccd670303f87c0ff001f57feaf7f8fff19ffc00000000000000000004931666b38181fc34affd5ef81fe003fc7ff8cffe00000000000000000002498b3359c0c0fe18e3ffc67c0ff001f57feaf7ff0000000000000000000124c599ace0607f0c71ffe334affd50ffe00003ffe07f00000000000000009262ccd670303f8638fff01a57feaf7ff00001fff03f80000000000000004931666b38181fc31c7f800c71ffe335edd55effe00000000000000000002498b3359c0c0fe18e00000638fff19af6eaaf7ffff00000000000000000124c599ace0607f0c01fe003eaffd5eff1ffe33ff800000000000000000009262ccd670303f8600ff001f56eaaf7f830f19ffc00000000000000000004931666b38181fc2eadd55ef81fe003fc7ff8cffe00000000000000000002498b3359c0c0fe1756eaaf638fff19f03fc007ff0000000000000000000124c599ace0607f0bab7557b007f800ff1ffe33ff800000000000000000009262ccd670303f8495baabdfe3ffc67ff00001ffffc000000000000000004931666b38181fc24add55eff1fe003ff80000ffe61e30000000000000002498b3359c0c0fe1256eaaf7f8ff001fe3ffc67ff0000000000000000000124c599ace0607f092b7557be07f800ff1ffe33ff80000,
0x9c0c0fe1256eaaf638000018e3ffc673e2ccd7ffffc000000000000000004e0607f03cdd9fee4add55ef81fe003fc7ff8cffe0000000000000000000270303f81e6ecff7256eaaf638fff19fff03f87ffff00000000000000000138181fc0f3767fb92b7557b1c7ff8cf81fe003ff800000000000000000009c0c0fe079bb3fdc95baabd8e3ffc6695ff001ffc00000000000000000004e0607f03cdd9fee4add55ec71ffe33407fd50ffe0000000000000000000270303f81e6ecff7256eaaf638000018e3ffc67ffff00000000000000000138181fc0f3767fb92b7557b007f800ff1ffe33ff800000000000000000009c0c0fe079bb3fdc95baa19803fc00638fff19ffc00000000000000000004e0607f03cdd9fee4ac0550c01fe0031c7ff8cffe0000000000000000000270303f81e6ecff7254c286600ff0018e3ffc67ff0000000000000000000138181fc0f3767fb3f1e1ff24a9850cc01fe003ff800000000000000000009c0c0fe079bb3fd9f830f19803fc00695ffabdffc00000000000000000004e0607f03cdd9fecfc1878cbab7557b007f800ffe0000000000000000000270303f81e6ecff67e0c3c6495baabdf03fc007ff0000000000000000000138181fc0f3767f892b7557b007f800c71ffe33ff800000000000000000009c0c0fe079bb3f8495baabd8e3ffc67ff00001ffffc000000000000000004e0607f03cdd9e224add55ec01fe0031c7ff8cffe0000000000000000000270303f81e6ec001256eaaf638fff19ffc00007ffff00000000000000000138181fc0f31666bbab7557b007f800c71ffe33ff800000000000000000009c0c0fe0798b335c95baabdf03fc007f8fff19ffc00000000000000000004e0607f03cc599ae4add55ec71ffe33e07f800ffe0000000000000000000270303f81e62ccd7256eaaf600ff001fe3ffc67ff0000000000000000000138181fc0f31666b3f061e33007f800d2bff57bff800000000000000000009c0c0fe0798b3359f830f19756eaaf600ff001ffc00000000000000000004e0607f03cc599acfc1878c92b7557be07f800ffe0000000000000000000270303c01e6ecff7256eaaf600ff0018e3ffc67ff0000000000000000000138181e00f3767eb92b7557b007f800c71ffe33ff800000000000000000009c000f0079bb3fdc95baabd803fc00638fff19ffc00000000000000000004e0007803cdd9fecfc787fc92b7557b007f800ffe0000000000000000000270003c01e6ecff67e0c3c6495baabd803fc007ff0000000000000000000134d59dece0607f092b7557b1c7ff8cd01ff543ff800000000000000000009262ccd7803fc00638fff19af6eaaf7f8c0fe1ffc00000000000000000004931666b92b7557be07f800ff1ffe33ff80000fff81fc0000000000000002498b335c95baabd8e3ffc67f8ffff9fff03f87ffff00000000000000000124c599ae4add55ec71ffe33fc607f0ffe00003ffff8000000000000000009262ccd7256eaaf638fff19f03fc007ff00001fff03f80000000000000004931666b92b7557b1c7f800c71ffe33fc607f0ffe00000000000000000002498b335c95baabd8e00000638fff19fe303f87ffff00000000000000000124c599ae4add55ec01fe003fc7fffcffe00003ffe0780,
0x3256eaaf600ff0018e3ffc67f8c0fe1ffbb3fdfff0000000000000000000192b7557b007f800c71ffe339f1666bff181fc3ff800000000000000000009e6ecff7256eaaf600ff001f03fff87f830f19ffc00000000000000000004f3767fb92b7557b007f800c71ffe33fc607f0ffe0000000000000000000279bb3fdc95baabd75703f8600ff0018e3ffc67ff000000000000000000013cdd9fecfc1878c92b7557b007f800ffe00003ffe07f00000000000000009e6ecff67e0c3c6495baabd803fc007c0fffe1ffc00000000000000000004f31666b3f061e324add55ec01fe003ff80000fff81fc000000000000000270303f8600ff0018e3ffc66bdbaabdcf8b335fff0000000000000000000138181fc24add55ec71fe0031c7ff8ce7c599afff80000]

def hashParent5 : List Nat := [0x1f20008e8260c853000000000000000000000006c00000034c00000000000000ed000000000540003c0000000000000004f02200000000000250a58a2000000b505f12c4a49106e18c000000c20003b8000ff11c00000000,
0x1391d02cc00000000000000c400000054800052000ab8002900000006b1781ec000000000009d0922ac1e8308572bc00000000000000000000005c8ad0e3172000001010000000010a1ea00000000000000000c8,
0x1d00000000000000000280000000003d0000000000000009d0e000025800000000000000005b8b2120000000000fc000000000d1026000000000004c40000000000000000000000570730000000000000000000000,
0xd4110000980000000000003800000000000000000001800000000015a000000001be000000002d820c0000000053400000000270530000000000000000002c168000000000015d00000000093000550000000003e000000,
0x4ec61800000000000000000a06b8000005249f1181122c80000526e000160000005140008d0000000005e000000000000000000000000016000000000000000002704180000000000000000000000000000002f48001b,
0x13e0000000000000000000000284000001a40c037800000000000002580000008100000000000000240000002d25101a0382b25088d8481820008a91108c124000002680002800013400000000,
0x720000000000000000000000000000001c82d400000006000000001fa1c80000000049c000000000004f000000000000000000000008f000000b38e21702c0000000ca0000000000021c0012a00050c000001de51800109,
0x12200000056238334000000ea57022800234000a705a2b643c300950280588f0000ee00001000000138000001fc0bc00123000000000000000000005b000000000000000000008a000000001070001f49f8002be00000000,
0xfc00000041000000000000000000000000042c3c80024c000000000000008a0e7000000210001961987900000000053800000000000000000001110d0000004308010a040000000300005d0000000009700000000000000,
0x2644840b80000000000000000000000000d829403130000000000000000004587606a0fc000002ca000050000f80007504d2260840000000000000125000000a080000041000000000000000000400006a80000026494112,
0x2d6314b190227810c0c9190540000002e0005986d0821a81440e8ce04a0003c033012000000000000000000000000000000000000000312c000000000000000000000b208c0f000000000000000000000002b0000000014a,
0x680000000000000000000000000000000000ca000000000af1ee00000000000000000000001a44d800000000000000000000000020651c7b0bf0004d40000022c0000000016c00000000162034000cf,
0x198230338000000000003c03e00000000000000000001c2358000002d03240010c0000006e800000000ac0001d82d04400007a000a90a408e0100000029e0000016d000000000000000380000000054c0000000000000000,
0xaa500000f1000438000630000000012d000000558a80000005f0002de00400000000000000001c01280011f080000000000000000000018e000000000005c07301527a1703100006e000000000ba0005d8000e80ec00000,
0x15007c000000001ca00042000000000000b72483ec00000000000001080e25546d8000004d800000000000978000000007d03600e06800000000440000002c4000298002662a8000000000004b8e90005c400000,
0xa413000000158000000000000000000000000000000000000090dc0100003f83201e4140000000028c000000000000011704e0000006d1b200000024000000000001bc3ac95961000544340f30000000000001800000000]

def keysParent6 : List Nat := [0x800ffffe70303f8495baabd803fc00638fff19b674cca0000000000000004007ffff38181fc0f3767fb92b7557b007f800f8f9e1cc000000000000002003ffff9c0c0fe079bb3fdc95baabd803fc00638fff18000000000000001001ffffc931666b92b7557b007f800c7e7e03fe3e7873000000000000000800ffffe498b335c95baabd803fc00638fff198fcfc078000000000000004007ffff24c599ace0607f0c01fe0034affd5ef8f9e1cc000000000000002003ffff9262ccd670303f8495baabd8e3ffc67ffff000000000000000001001ffffc931666b38181fc1b522aa1c01fe003e3e7873000000000000000800ffffe498b3359c0c0fe0da91550e00ff0018e3ffc60000000000000004007ffff24c599ace0607f03fe01ffe4add55ef8f9e1cc000000000000002003ffff9262ccd670303f81f830f19256eaaf600ff000000000000000001001ffffc931666b38181fc0e38007392b7557b007f800000000000000000800ffffe0e0c3c6495baabd803fc0063f3f01fb674cca0000000000000004007ffff07061e30f3767fb92b7557b007f800f81fffc0000000000000002003ffff83830f1879bb3fdc95baabd803fc0063f3f01e000000000000001001ffffc1c1878c38181fc3007f800d2bff57b6ce9994000000000000000800ffffe0e0c3c61c0c0fe1256eaaf600ff001f674ffa0000000000000004007ffff07061e30e0607f06d48aa87007f800db3a6650000000000000002003ffff83830f1870303f81ff00fff256eaaf6d9d3328000000000000001001ffffc1c1878c38181fc0f3767fbc01fe0034affd5e000000000000000800ffffe0e0c3c61c0c0fe079bb3fdb6a45543803fc000000000000000004007ffff07061e30e0607f03cdd9fecff807ff92b75578000000000000002003ffff83830f18498b335e00ff0018fcfc07e95ffabc000000000000001001ffffc1c1878c24c599ae4add55ec01fe0031f9f80f000000000000000800ffffe0e0c3c61262ccd6da91550e00ff0018fcfc078000000000000004007ffff07061e30931666b3fe01ffe4add55ec7e7e03c000000000000002003ffff83830f18498b3359c0c0fe1803fc0076aff542000000000000001001ffffc1c1878c24c599ace0607f092b7557be07f800000000000000000800ffffe0e0c3c61262ccd670303f8495baabdc9bfc000000000000000004007ffff07061e30931666b38181fc24add55ee01ff980000000000000002003ffff83830f18498b3359c0c0fe125602a8600ff000000000000000001001ffffc1c1878c24c599ace0607f092a61433007f800000000000000000800ffffe0e0c3c61262ccd670303f81ff00ffeda915508000000000000004007ffff07061e30931600038181fc24add55ec01fe000000000000000002003ffff8262c0160e0c3c6495baabd803fc0063f3f01e000000000000001001ffffc131600b07061e30e0607f092b7557b007f800000000000000000800c0f00498b335c95baabd803fc007f8ffff9ffc00000000000000000004006078024c599acfc787fc92b7557b007f800ffe0000000000000000000200003ff9262ccd670303f8495baabd8e3ffc67ff00000000000000000000000000041c1878c109d9568e0607f0c01fe003ff80000,
0x83830f18498b3359c0c0fe0dab3d79e00ff001ffc000000000000000000041c1878c24c599ace0607f06d4feabf007f800ffe000000000000000000020e0c3c61262ccd670303f836a45543f03fc007ff0000000000000000000107061e30931666b38181fc1b522aa1e4dfe003ff8000000000000000000083830f18498b3359c0c0fe0da91550f00ffcc1ffc000000000000000000041c1878c24c599ace0607f03fe01ffe4ac0550ffe000000000000000000020e0c3c61262ccd670303f81ff00fff254c2867ff0000000000000000000107061e30931666b38181e024add55ec01fe003ff8000000000000000000083830f18498b3301c0c0fe1256eaaf600ff001ffc000000000000000000041c1878c24c59820e0607f092b7557b007f800ffe000000000000000000020e0c3c61262c45670303f8495baabd803fc007ff0000000000000000000107061e30931600b92b7557b007f800c7e7e03fff8000000000000000000083830f18498b0059c0c0fe1256eaaf600ff001ffc000000000000000000041c1878c24c580024add55ec01fe0031f9f80fffe000000000000000000020e0c3c61262c00070303f8495baabdc9bfc007ff0000000000000000000107061e30931600038181fc24add55ec71ffe33ff8000000000000000000083830f18498b0001c0c0fe0da91550e00ff001ffc000000000000000000041c1878c1fe0067c931666b38181fc24add55effe000000000000000000020e0c3c60d900ffe498b3359c0c0fe1256eaaf7ff0000000000000000000107061e30404055024c599ace2747fac01fe003ff8000000000000000000083830f180fc03ff9262ccd670303f8495baabdffc000000000000000000041c1878c07e0003cf3767fb92b7557b007f800ffe000000000000000000020e003c01262ccd670303f849580aa1803fc007ff0000000000000000000104c5982c1c1878c92b7557b007f800c7e7e03fff800000000000000000008262cc160e0c3c61c0c0fe1256eaaf600ff001ffc00000000000000000004131600b92b7557b007f800c7e7e03fe3e7873ffe00000000000000000002098b005c95baabd803fc00638fff198fcfc07fff0000000000000000000104c5802ce0607f092b7557b007f800f8f9e1cfff800000000000000000008262c01670303f8495baabd803fc00638fff19ffc00000000000000000004131600b07061e33007f800c7e7e03f4affd5effe00000000000000000002098b00583830f19256eaaf600ff0018fcfc07fff0000000000000000000104c5802c1c1878c6d48aa87007f800c7e7e03fff800000000000000000008262c0160e0c3c61ff00fff256eaaf63f3f01fffc00000000000000000004131600b07061e30e0607f0c01fe0034affd5effe00000000000000000002098b00583830f1870303f8495baabd803fc007ff0000000000000000000104c5802c1c1878c38181fc1b522aa1c01fe003ff800000000000000000008262c0160e0c3c61c0c0fe07fc03ffc95baabdffc000000000000000000040a1850c07061e30931666b38181fc3007f800ffe00000000000000000002010b00003830f1870303f8495baabd803fc007ff00000000000000000001001ffffce0607f092b7557b007f800db3a6653e3e7873,
0x83830f1870303f81e62ccd7256eaaf7c0ff001ffc000000000000000000041c1878c38001e00f3767fb92b7557b007f800ffe000000000000000000020e0c3c61262ccd7803fc0063f3f01fdabfd50fff0000000000000000000107061e30931666b92b7557be07fff0fff81fc3ffff80000000000000000083830f18498b335c95baabdf03fc007ff00001fff03f800000000000000041c1878c24c599ae4add55ec7e7e03fe07f800ffe000000000000000000020e0c3c61262ccd7256eaaf63f3f01fc9bfc007ff0000000000000000000107061e30931666b92b7557b1f9f80fe01ff983ff8000000000000000000083830f18498b335c95baabd803fc007f8c0fe1ffc000000000000000000041c1878c24c599ae4ac0550c01fe0031f9f80fffe000000000000000000020e0c3c61262ccd7254c286600ff0018fcfc07fff0000000000000000000107061e30931666b82a7543b007f800c7e7e03fff8000000000000000000083830f18498b3359ff00ffeda91550e3f3f01fffc000000000000000000041c1878c24c599acfc787fc92b01543007f800ffe000000000000000000020e0c3c61262ccd671303f8495baabd803fc007ff0000000000000000000107061e30931666b38181fc3e07f800fabff57bff8000000000000000000083830f18498b3359c0c0fe1dabfd50fff00001ffffc0000000000000000041c1878c24c599ace0607f0ed5fea87e07fff0ffe000000000000000000020e0c3c61262ccd670303f8695ffabdf03fc007ff0000000000000000000107061e30931666b38181fc34affd5ee4dfe003ff8000000000000000000083830f18498b3359c0c0fe1a57feaf700ffcc1ffc000000000000000000041c1878c24c599ace0607f0c71ffe33b57faa1ffe000000000000000000020e0c3c61262ccd670303f8600ff001a57fe867ff0000000000000000000107061e30931666b38181fc3007f800d2b81543ff8000000000000000000083830f18498b3359c0c0fe1803fc0069530a19ffc000000000000000000041c1878c24c599ace0607f0bab7557be07f800ffe000000000000000000020e0c3c61262ccd670303f8495baabdfe3fc007ff0000000000000000000107061e30931666b38181fc24add55ef81ffe03ff8000000000000000000083830f18498b3359c0c0fe1256eaaf7c0ff001fff03f800000000000000041c1878c24c599ace0607f092b7557be07f800ffe000000000000000000020e0c3c61262ccd670303f8495baabdc9bff307ff0000000000000000000107061e30931666b38181fc24add55ec09fe003ff8000000000000000000083830f18498b3359c0c0fe1256eaaf600ff881ffc000000000000000000041c1878c24c599ace0607f092b7557b007f800fff81e000000000000000020e0c3c61262ccd670303f8495baabd803fc007ff2cc1000000000000000107061e30931666b38181fc24add55ec01fe003ff8044000000000000000083830f18498b3359c0c0fe1256ea86600ff001ffc000000000000000000041c1878c24c599ace0607f092b61573007f800ffe000000000000000000020e0c3c61262ccd670303f849580aa1803fc007ff0000000000000000000107061e30931666b38181fc20a9d50ec01fe003ff80000,
0x9262ccd670303f81f830f19756eaaf600ff001ffc00000000000000000004931666b38181fc0fc1878c92b7557be07f800ffe00000000000000000002498b3359c0c0fe07e0c3c6495baabd803fc007ff0000000000000000000124c599ace0607f03f061e31b522aa1c01fe003ff800000000000000000009262ccd670303f81f830f187fc03ffc95baabdffc00000000000000000004931666b38181fc0e38007392b7557bff80000ffffe000000000000000002498b3359c0c0fe071c0039b6a45543803fc007ff0000000000000000000124c599ace06078092b7557b007f800c71ffe33ff800000000000000000009262cc1070303f8495baabd803fc00638fff19ffc00000000000000000004931600038181fc24add55ec71ffe33ff80000ffffe000000000000000002498b0001c0c0fe1256eaaf600ff001f1f3c39fff0000000000000000000107861e30931666b38181fc24add55ec01fe003ff800000000000000000008383ff1e498b3359c0c0fe1256eaaf600ff001ffc000000000000000000041c1878cc01fe0031f9f80fd2bff57b6ce9994ffe000000000000000000020e0c3c6495baabd803fc0063f3f01ff674ffa7ff0000000000000000000107061e31b522aa1c01fe0031f9f80fdb3a6653ff8000000000000000000083830f187fc03ffc95baabd8fcfc07ed9d3329ffc000000000000000000041c1878c3cdd9fef007f800c7e7e03f4affd5effe000000000000000000020e0c3c61e6ecff7256eaaf7c0fffe1ffc00007ffff00000000000000000107061e30f3767fb92b7557b1c7ff8cf81fffc3ff8000000000000000000083830f1879bb3fdc95baabd75703f8600ff001ffc000000000000000000041c1878c3cdd9fedb522aa1c01fe003e07fff0ffe000000000000000000020e0c3c61e6ecff6da91550e00ff0018fcfc07fff0000000000000000000107061e30f3767fb3fe01ffe4add55ec7e7e03fff8000000000000000000083830f1870303f8600ff001a57feaf7d9d3fe9ffc000000000000000000041c1878c38181fc24add55edb3a6653e07f800ffe000000000000000000020e0c3c61c0c0fe1256eaaf600ff001b674ffffff0000000000000000000107061e30e0607f092b7557b007f800db3a7753ff8000000000000000000083830f1870303f849580aa1803fc006d9d3329ffc000000000000000000041c1878c38181fc24a9850cc01fe0036ce9994ffe000000000000000000020e0c3c61c0c0fe0da91550e00ff001f674ffa7ff0000000000000000000107061e30e0607f03fe01ffe4add55efb3a7fd3ff8000000000000000000083830f1870303f81ff00ffeda91550ed9d3329ffc000000000000000000041c1878c38181fc0f3767fb92b7557be07f800ffe000000000000000000020e0c3c61c0c0fe079bb3fdc9580aa1803fc007ff0000000000000000000107061e30e0607f03cdd9fee4a9850cc01fe003ff8000000000000000000083830f1870303f81e6ecff67fc03ffb6a45543ffc000000000000000000041c1878c38181fc0f3767f092b7557b007f800ffe000000000000000000020e0c3c61c0c0fe079bb000495baabd803fc007ff0000000000000000000107061e30e0607f03cc599aeeadd55ec01fe003ff80000,
0x9c0c0fe0798b3359f830f19256eaaf600ff001ffc00000000000000000004e0607f038e001ce4add55ec01fe0036ce9994ffe0000000000000000000270303f81c7000e679bb3fdc95baabd803fc007ff0000000000000000000124c599af007f800c7e7e03f4affd5ef8f9e1cfff800000000000000000009262ccd7256eaaf638fff198fcfc07fff00001ffffc000000000000000004931666b92b7557b007f800c71ffe33fc607f0ffe00000000000000000002498b335b6a45543803fc0063f3f01ff1f3c39fff0000000000000000000124c599adb522aa1c01fe0031c7ff8cc7e7e03fff800000000000000000009262ccd67fc03ffc95baabd8fcfc07fc7cf0e7ffc00000000000000000004931666b3f061e324add55ec01fe003ff80000fff81fc0000000000000002498b3359f830f19256eaaf600ff0018fcfc07fff0000000000000000000124c599ace38007392b7557b007f800c7e7e03fff800000000000000000009262ccd670303f8600ff001dabfd50fc7cf0e7ffc00000000000000000004931666b38181fc24add55ef81fe003fc7ff8cffe00000000000000000002498b3359c0c0fe1256eaaf7c0ff001f1f3c39fff0000000000000000000124c599ace0607f092b7557b937f800f8f9e1cfff800000000000000000009262ccd670303f8495baabdc03ff307c7cf0e7ffc00000000000000000004931666b38181fc24add55ec71ffe33ffe07f0ffffe000000000000000002498b3359c0c0fe1256eaaf638fff19f03fc007ff0000000000000000000124c599ace0607f092b7557b1c7ff8ce4dfe003ff800000000000000000009262ccd670303f8495baabd8e3ffc6700ffcc1ffc00000000000000000004931666b38181fc24add55ec71ffe334aff800ffe00000000000000000002498b3359c0c0fe1256eaaf638fff19a03fea87ff0000000000000000000124c599ace0607f092b7557b1c00000c71ffe33ffff8000000000000000009262ccd670303f8495baabd803fc007f8fff19ffc00000000000000000004931666b38181fc24add55ec01fe003fc1878cffe00000000000000000002498b3359c0c0fe1256eaaf600ff001f1f00387ff0000000000000000000124c599ace0607f092b7557b007f800c71ffe33ffe07800000000000000009262ccd670303f8495baabd803fc00638fff19ffcb3040000000000000004931666b38181fc24add55ec01fe0031c60780ffe00000000000000000002498b3359c0c0fe1256eaaf600ff00181f3c39fff0000000000000000000124c599ace0607f092b75433007f800c71ffe33ff800000000000000000009262ccd670303f849580aa1803fc007c7cf0e7ffc00000000000000000004931666b38181fc24ac0550c01fe0031c7ff8cffe00000000000000000002498b3359c0c0fe1254c286600ff0018e3ffc67ff0000000000000000000124c599ace0607f06d48aa871c7ff8cffe00003ffff8000000000000000009262ccd670303f81ff00ffeda91550fc7cf0e7ffc00000000000000000004931666b38181fc0fc787fc92a61433007f800ffe00000000000000000002498b3359c0c0fe07e3c3c6495baabd803fc007ff0000000000000000000124c599ace0607f03f061e33007f800d2bff57bff80000,
0x2000fc0783830f18498b3359c0c0fe1256feafe00ff001ffc0000000000010007e03c1c1878c24c599ace0607f092b7557b007f800ffe0000000000008003f01e0e0c3c61262ccd670303f849580aa1803fc007ff0000000000004001f80f07001e00931666b38181fc24add55ec01fe003ff8000000000002000b3359262ccd670303f8495baabd803fc00638fff19ffc000000000001000599ac1c1878c24c599ace0607f0c01fe0034affd5effe0000000000008002ccd60e0c3c61260000070303f8495baabd803fc007ff0000000000004001666b008511281c1878c38181fc24add55ec01fe003ff8000000000002000b22003830f18498b3359c0c0fe1256eaaf600ff001ffc0000000000010005802c1c1878c24c599ace0607f092b7557b007f800ffe0000000000008000f0060e0c3c61262ccd670303f8495baabd803fc007ff0000000000004000606307061e30931666b38181fc24add55ec01fe003ff800000000000200003ff9262ccd670303f8495baabd8e3ffc67ff00001ffffc000000000100001ffc1c1878c38181fc0f3767fb92b7557b007f800ffe00000000000080000ffe0e0c3c61262cffe70303f8495baabd803fc007ff000000000000400007ff07061e30931600038181fc24add55ec01fe003ff8000000000002000033583830f18498b3359c0c0fe1256eaaf600ff001ffc00000000000100001100931666b38181fc24add55ec01fe0031c7ff8cffe000000000000800000e6498b3359c0c0fe1256eaaf600ff0018e3ffc67ff0000000000004000007307061e30931666b38181fc24add55ec01fe003ff8000000000002000000783830f18498b3359c0c0fe1256eaaf600ff001ffc000000000000000000064add55ec01fe0031f9f80fdb3a6653e3e7873ffe00000000000000000003256eaaf600ff0018e3ffc663f3f01fb674cca7ff000000000000000000013cdd9fee4add55ec01fe003e07fff0f8f9e1cfff800000000000000000009e6ecff7256eaaf600ff0018fcfc07fc7cf0e7ffc00000000000000000004f3767fb92b7557b007f800c71ffe331f9f80fffe0000000000000000000270303f8600ff001a57feaf6d9d3329f1f3c39fff0000000000000000000138181fc24add55ec71ffe336ce9994ffe00003ffff8000000000000000009c0c0fe1256eaaf600ff001f1f3c39fd9d3fe9ffc00000000000000000004e0607f092b7557b007f800c71ffe33ece9ff4ffe0000000000000000000270303f836a45543803fc006d9d3329f1f3c39fff0000000000000000000138181fc1b522aa1c01fe0031c7ff8cdb3a6653ff800000000000000000009c0c0fe07fc03ffc95baabdb674cca7c7cf0e7ffc00000000000000000004e0607f03f061e324add55ec01fe0036ce9994ffe0000000000000000000270303f81e6ecff7803fc00695ffabdf1f3c39fff0000000000000000000138181fc0f3767fb92b7557b1c7ff8cffe00003ffff8000000000000000009c0c0fe079bb3fdb6a45543803fc007c7cf0e7ffc00000000000000000004e0607f03cdd9fedb522aa1c01fe0031c7ff8cffe0000000000000000000270303f81e6ecff67fc03ffc95baabdf1f3c39fff0000000000000000000138181fc0f3767fb3f061e324add55ec01fe003ff80000,
0x2003ffc603830f18498b3359c0c0fe1256eaaf600ff001ffc000000000001001fe67c1c1878c24c599ace0607f092b7557b007f800ffe000000000000800f0ff80e0c3c61262ccd670303f8495baabd803fc007ff0000000000004006bbb507061e30931666b38181fc24add55ec01fe003ff80000000000020033c399262ccd670303f8495baabd803fc00638fff19ffc0000000000010019e1cc1c1878c38181fc0f3767fb92b7557b007f800ffe000000000000800cf0e60e0c3c61262ccd670303f8600ff001a57feaf7ff0000000000004006787307061e30931666b38181fc24affd7fc01fe003ff80000000000020033c3983830f18498b3359c0c0fe1254c286600ff001ffc00000000000100181fc0931666b38181fc24add55ec01fe0031c7ff8cffe000000000000800c0fe00e0c3c61c0c0fe079bb3fdc95baabd803fc007ff000000000000400607f007061e3093767fb38181fc24add55ec01fe003ff800000000000200303f803830f18498b335c95baabd803fc007c0fffe1ffc00000000000100181fc01c1878c24c599acfc787fc92b7557b007f800ffe000000000000800c0fe00e0c3c61262ccd6703ffffc95baabd803fc007ff000000000000400607f007061e30931666b38181fc3007f800d2bff57bff800000000000200303f803830f18498b3359c0c0fe1256eaaf600ff001ffc00000000000100181fc01c1878c24c599ace00000092b7557b007f800ffe000000000000800c0f0070303f81e6ecff7256eaaf600ff0018e3ffc67ff0000000000004006078024dd9face0607f092b7557b007f800c71ffe33ff800000000000200303c01262ccd7256eaaf600ff0018e3ffc67f8ffff9ffc00000000000100181e00931666b3f1e1ff24add55ec01fe0031c7ff8cffe000000000000800c0f00498b3359c0c0fe1256eaaf638fff19ffc00007ffff00000000004006078024c599ace0607f092b7557b007f800ff1ffff3ff800000000000200303c01262ccd670303f8495baabd803fc0063800001ffc00000000000100181e00931666b38181fc0fc787fc92b7557b007f800ffe000000000000800c0f00498b3359c000001256eaaf600ff0018e3ffc67ff0000000000004006078007061e30931666b92b7557b007f800ff1ffff3ff800000000000200303c003830f18498b3359c000001256eaaf600ff001ffc000000000001001801c01c1878c24c599ace0607f092b7557b007f800ffe000000000000800baabc498b3359c0c0fe1256eaaf600ff0018e3ffc67ff0000000000004005d55e07061e30e0607f03cdd9fee4add55ec01fe003ff8000000000002002eaaf03830f18498b3359c0c0fe12540000600ff001ffc00000000000100175578021444a07061e30931666b38181fc3007f800ffe0000000000008008a0a40e0c3c61262ccd670303f8495baabd803fc007ff0000000000004003faaf07061e30931666b38181fc24add55ec01fe003ff8000000000002000fc079262ccd670303f8495baabd803fc00638fff19ffc0000000000010007e03c1c1ff8f24c599ace0607f092b7557b007f800ffe0000000000008003f01e0e0c3c61c0c0fe079bb3fdc95baabd803fc007ff0000000000004001f80f07061e30931666b38181fc3007f800d2bff57bff80000,
0x2010a2251262ccd670303f81f830f19256eaaf600ff001ffc00000000000100851128404055024c599ace0607f0c01fe0031c7ff8cffe000000000000804288940f0c3c61262ccd670303f8495baabd803fc007ff0000000000004021444a07061e30931666b38981fc24add55ec01fe003ff8000000000002010a22503830f18498b3359c0c0fe1803fc007ff00001ffe02a800000001008511281c1878c24c599ace0607f0c01fe003407fd50ffe000000000000804288940e0c3c61262ccd670303f8495baabdf03fc007ff0000000000004021444a07061e30931666b38181fc24add55ec09fe003ff8000000000002010a22503830f18498b3359c0c0fe125602a8600ff001ffc000000000001008511281c1878c24c599ace0607f092a61433007f800ffe000000000000804288940e0c3c61262c00070303f8495baabd803fc007ff0000000000004021444a07061e30801666038181fc24add55ec01fe003ff8000000000002010a22503830f18242c2ae1262ccd670303f8600ff001ffc000000000001008511281c1878c10101540931666b389d1feb007f800ffe00000000000080428894098b00583830f1870303f8495baabd803fc007ff0000000000004021444a04059820e0607f092b7557b007f800c71ffe33ff8000000000002010a2250202cc100e0c3c61c0c0fe1256eaaf600ff001ffc000000000001008500281c1878c24c599ace0607f092b7557b007f800ffe00000000000080428014098b00583830f1870303f8495baabd803fc007ff0000000000004021400007061e30931600038181fc24add55ec01fe003ff8000000000002010820403830f18498b3359c0c0fe1256eaaf600ff001ffc000000000001008410201c1878c24c599ace0607f092a61433007f800ffe000000000000804008800e0c3c61262ccd670303f849580aa1803fc007ff0000000000004020000024c599ace0607f092b7557b007f800c71ffe33ff8000000000002010000003c30f18498b3359c0c0fe1256eaaf600ff001ffc000000000001008000001c1878c24c599ace2607f092b7557b007f800ffe000000000000804000000e0c3c61262ccd670303f8495baabd813fc007ff0000000000004020000007061e30404055024c599ace0607f0c01fe003ff8000000000002003ffff9c0c0fe079bb3fdc95baabd803fc00638fff19ffc000000000001001ffffc931666b38181fc24add55ec71ffe33ff80000ffffe0000000000800ffffe498b3359c0c0fe07e0c3c6495baabd803fc007ff0000000000004007ffff07061e30f3767fb92b7557b007f800f81fffc3ff8000000000002003ffff83830f1870303f81e6ecff7803fc00695ffabdffc000000000001001ffffc1c1878c24c599ace0607f092b7557be07f800ffe000000000000800ffffe0e0c3c61262ccd670303f849580aa1803fc007ff0000000000004007ffff07061e30931666b38181fc24a9850cc01fe003ff8000000000002003ffff83830f18498b0001c0c0fe1256eaaf600ff001ffc000000000001001ffffc131600b07061e30e0607f092b7557b007f800ffe000000000000800fffe00e0c3c61262ccd670303f8495baabd803fc007ff0000000000004007ff8c24c599ace0607f092b7557b007f800c71ffe33ff80000,
0x2098b00583830f1870303f8495baabd803fc007ff00001ffcc3c60000000104c5802c1c1878c38181fc24add55ec01fe003ff80000ffe5802c00000008262c0160e0c3c61c0c0fe1256eaaf600ff001f674ffa7ff0000000000004131600b07061e30e0607f092b7557b007f800f81fffc3ff8000000000002098b00583830f1870303f8495baabd803fc006ffff33fffc00000000000104c5802c1c1878c38181fc24add55ec01fe0031fff80fffe0000000000008262c0160e0c3c61c0c0fe1256eaaf600ff0018fcffc7fff0000000000004131600b07061e30e0607f092b7557b007f800c7e7e03fff8000000000002098b00583830f1870303f8495baabd803fc0063f00001ffc00000000000104c5802c1c1878c38181fc24add55ec01fe0031c7ff8cffe0000000000008262c0160e0c3c61c0c0fe1256eaaf600ff00189bfc05fff0000000000004131600b07061e30e0607f092a000024add55ec01fe003ff8000000000002098b00583830f1870303f84153a01d256eaaf600ff001ffc00000000000104c5802c1c1878c38181fc0fc787fc92b7557b007f800ffe0000000000008262c0160e0c3c61c00000070303f8495baabd803fc007ff0000000000004131600b07061e30931666b38181fc3007f800d2bff57bff8000000000002098b00583830f1849800001c0c0fe1256eaaf600ff001ffc00000000000104c5802c1c1878c20001980e0607f092b7557b007f800ffe0000000000008262c0160e0c3c608080aa070303f8495baabd803fc007ff0000000000004131600b07061e301f1e78f38181fc24add55ec01fe003ff8000000000002098000583830f18498b3359c0c0fe1256eaaf600ff001ffc00000000000104c00000131600b07061e30e0607f092b7557b007f800ffe00000000000082420c100e0c3c61262ccd670303f8495baabd803fc007ff0000000000004101666b07061e30931666b38181fc24add55ec01fe003ff8000000000002080b3041262ccd670303f8495baabd8e3ffc67ff00001ffffc000000000104059820930000038181fc24add55ec01fe0031c7ff8cffe0000000000008202cc100e0c3c61260000070303f8495baabd803fc007ff00000000000040a1850c07061e30931666b38181fc24add55ec01fe003ff8000000000002050c28603830f18498b33593e30f1870303f8600ff001ffc000000000001028614301c1878c24c00000931666b38181fc3007f800ffe000000000000810baabc0e0c3c61262ccd670303f8495baabd803fc007ff0000000000004038000324c599ace0607f092b7557b007f800c71ffe33ff800000000000201c000183830f18498b3359c0c0fe1256eaaf600ff001ffc00000000000100c1800c1c1878c24c599ace0607f092b7557b007f800ffe000000000000804ffffe0e0c3c61262ccd670303f8495baabd803fc007ff0000000000004021600007061e30e0607f092b7557b007f800d2bfe003ff8000000000002010b00003830f1870303f849500001256eaaf600ff001ffc000000000001008580001c1878c24c599ace0607f092b7557b007f800ffe00000000000080428894498b3359c0c0fe1256eaaf638fff19ffc00007ffff00000000004021444a24c599ace0607f082175433007f800c71ffe33ff80000,
0x20e0c3c608080aa0498b0001c0c0fe1256eaaf600ff001ffc00000000000107061e301ffffff24c599ace0607f092b7557b007f800ffe00000000000083830f180fcc3c79262ccd670303f8495baabd803fc007ff00000000000041c1878c07e01ffc931666b38181fc24add55ef81fe003ff80000000000020e0c3c603f00ffe498b3359c0c0fe1256eaaf600ff001ffc00000000000107061e301f8000f3cdd9fee4add55ec01fe003e07fff0ffe00000000000083830f180fc00079c0c0fe079bb3fdc95baabd803fc007ff00000000000041c1878c07e00000931666b38181fc24add55ec01fe003ff80000000000020e0c3c603e3cf1e498b3359c0c0fe1256eaaf600ff001ffc00000000000107061e301e1c7ce10101540931666b38181fc3007f800ffe00000000000083830f180f0c3c61262ccd670303f8495baabd803fc007ff00000000000041c1878c07800000931666b38181fc24add55ec01fe003ff80000000000020e0c3c6038ffffe70303f81e6ecff7256eaaf600ff001ffc00000000000107061e301c7ffff24c599ace0607f0c01fe0034affd5effe00000000000083830f180e3c3fe1262ccd670303f8495baabd803fc007ff00000000000041c1878c07175f78931666b38181fc24add55ec01fe003ff80000000000020e0c3c60383ff1e498b3359c0c0fe1256eaaf600ff001ffc00000000000107061e301c1e7ef24c599ace0607f092b7557b007f800ffe00000000000083830f180e0c3ff9262ccd670303f8495baabd803fc007ff00000000000041c1878024c599ace0607f092b7557b007f800ffe00003ffffff0000000020e003c01c0c0fe079bb3fdc95baabd803fc007ff00001fff03f80000000107001e00931666b92b7557b007f800f81fffc3ff80000fff81fc0000000083800f00498b3359c0c0fe1803fc00695ffabdffc00007ffc0fe0000000041c0078024c599ace0607f092b7557b007f800fff81fc3ffff800000000020e003c01262ccd670303f8495baabd803fc007ff00001ffffff80000000107001e00931666b38181fc24ac0550c01fe003ff80000fff81fc0000000083800f00498b3359c0c0fe125602a8495baabd803fc007ff00000000000041c0078024c599ace00000092b7557b007f800ffe00003ffe07f0000000020e003c012600cc0498b3359c0c0fe1256eaaf600ff001ffc00000000000107001400931666b38181fc24add55ec01fe003ff80000fff0154000000008262ccd60e0c3c61c0c0fe1256eaaf600ff0018fffffffff0000000000004131660b07061e30e0607f092b7557b007f800c7e7fe3fff8000000000002098b30583830f1870303f8495baabd803fc0063f3f01fffc00000000000104c5982c1c1878c24c599ace0607f092b7557b007f800ffe0000000000008262c01670303f8495baabd803fc00638fff198fcfc07fff0000000000004131600b24c599ace0607f092b7557b007f800c71ffe33ff8000000000002098b00583830f1870303f8600ff0018fcfc07e95ffabdffc00000000000104c5802c1c1878c38181fc24add55ec01fe003ff80000ffffe00000000008262c0160e0c3c61c0c0fe1256eaaf600ff001ffc00007ffc0fe000000004131600b07061e30e0607f092b7557b007f800ffe00003ff9f80f,
0x20e0c3c612600000498b3359c0c0fe1256eaaf7c0ff001ffc00000000000107061e30930000024c599ace0607f092b7557b027f800ffe00000000000083830f1849800001262ccd670303f849580aa1803fc007ff00000000000041c1878c24c00000931666b38181fc24a9850cc01fe003ff80000000000020e0c3c61222ccd6498b3359c0c0fe1256eaaf600ff001ffc00000000000107061e30901666824c599ace0607f092b7557b007f800ffe00000000000083830f1848083341262ccd670303f8600ff001a57feaf7ff00000000000041c1878c20c0018c931666b38181fc24add55ec01fe003ff80000000000020e0c3c61002ccd6498b3359c0c0fe1256eaaf600ff001ffc00000000000107061e30801666024c00000e0607f092b7557b007f800ffe00000000000083830f1840003301262ccd670303f8495baabdf03fc007ff00000000000041c1878c20001980931666b38181fc24ac0550c01fe003ff80000000000020e0c3c610000cc0498b3359c0c0fe1254c286600ff001ffc00000000000107061e30800066024c58000e0607f092b7557b007f800ffe00000000000083830f183fc00cf9262ccd670303f8495baabd803fc007ff00000000000041c1878c1b201ffc931666b38181fc24add55ec01fe003ff80000000000020e0c3c60b8b0fb870303f81e6ecff7256eaaf600ff001ffc00000000000107061e30485855c38181fc0f3767fb92b7557b007f800ffe00000000000083830f18242c2ae1262ccd670303f849500001803fc007ff00000000000041c1878c10a00148931666b38181fc24add55ec01fe003ff80000000000020e0c3c608480aa0498b3359c0c0fe079b03f8600ff001ffc00000000000107061e30424055024c00000931666b38181fc3007f800ffe00000000000083830f18202eaaf1262ccd670303f8495baabd803fc007ff00000000000041c1878c10101540f3767fb92b7557b007f800f81fffc3ff80000000000020e0c3c608080aa079bb3fd9f8f0ff9256eaaf600ff001ffc00000000000107061e30404055038181fc0f3767fb92a00003007f800ffe00000000000083830f1820202a81c00000079bb3fdc95baabd803fc007ff00000000000041c1878c10101540d35677b38181fc24a80000c01fe003ff80000000000020e0c3c608080aa0498b3359c0c0fe1803fc00695ff001ffc00000000000107061e30404055024c599ace0607f0c01fe003027fc4affe00000000000083830f1820202a81262ccd670303f85d5c0fe1803fc007ff00000000000041c1878c10101540931666b38181fc25e9878cc01fe003ff80000000000020e0c3c608080aa0498b3359c0c0fe1256eaaf7c0ff001ffc00000000000107061e30404055024c599ace0607f092b74003007f800ffe00000000000083830f1820202a81262ccd670303f849580aa1803fc007ff00000000000041c1878c10101540931666b38181fc24a9850cc01fe003ff80000000000020e0c3c608080aa0498b3359c0c0fe1054e807600ff001ffc00000000000107061e30404055024c599ace0607f0389d1feb007f800ffe00000000000083830f1820202a81262ccd67030000495baabd803fc007ff00000000000041c1878c10101540931622b38181fc24add55ec01fe003ff80000,
0x20e0c3c61262ccd64e0c3f61c0c0fe1803fc00695ffabdffc00000000000107061e30931666038181fc24add55ec01fe003ff80000ffffffc0000000083830f18498b3301c0c0fe1256eaaf600ff001ffc00007ffff000000000041c1878c24c59980e0607f092b7557b007f800ffe00003ffe07f0000000020e0c3c61262ccc070303f8495baabd803fc007c0fffe1ffc00000000000107061e30931666024c599ace0607f092b7557b007f800ffe00000000000083830f18498b3041c0c0fe1256eaaf600ff001ffc00007fffff18000000041c1878c24c59820e0607f092b7557b007f800ffe00003ffff800000000020e0c3c61262cc1070303f8495baabd803fc007ff00001ffcc3c60000000107061e30931660838181fc24add55ec01fe0031c7ff8cffe00000000000083830f18498b3041262ccd670303f8495baabd803fc007ff00000000000041c1878c24c588ace0607f092b7557b007f800efefeabfff80000000000020e0c3c61262c456498b3359c0c0fe1256eaaf600ff001ffc00000000000107061e30931600b38181fc24add55ec01fe003ff80000ffe7e03c000000083830f18498b0059c0c0fe1256eaaf600ff0018fcfc07fff00000000000041c1878c24c5802c931666b38181fc24add55ec01fe003ff80000000000020e0c3c61262c00070303f8495baabdf03fff87ff00001ffffc000000000107061e30931600038181fc24add55ec71ffe33ff80000ffffe000000000083830f18498b0001c0c0fe1256eaaf600ff001fff03f87ffff000000000041c1878c24c58000e0607f092b7557b007f800ffe00003ffffff0000000020e0c3c61262c00070303f8495baabd803fc007ff00001fffffc60000000107061e30931600038181fc24add55ec01fe003ff80000fff81fc0000000083830f18498b0001c0c0fe1256eaaf600ff001ffc00007ff30f18000000041c1878c24c58000e0607f092b7557b007f800db3a7fffff80000000000020e0c3c61262c00070303f8495baabd803fc0063f3f01fffc00000000000107061e30931600038181fc24add00092b7557b007f800ffe00000000000083830f18498b0001c0c0fe12540000495baabd803fc007ff00000000000041c1878c24c58000e0607f03f1e1ff24add55ec01fe003ff80000000000020e0c3c61262c00070303f81e6ecfe1256eaaf600ff001ffc00000000000107061e30931600038180000e0607f092b7557b007f800ffe00000000000083830f18498b0001c00000070303f8495baabd803fc007ff00000000000041c1878c24c580009f1e78c38181fc24add55ec01fe003ff80000000000020e0c3c612620cd0498b3359c0c0fe1256eaaf600ff001ffc00000000000107061e30931060824c599ace0607f0c01fe0034affd5effe00000000000083830f1849883041262ccd670303f849530a19803fc007ff00000000000041c1878c24c01980931666b38181fc3007f800d2bff57bff80000000000020e0c3c612600cc0498b3359c0c0fe125602a8600ff001ffc00000000000107061e30930044024c599ace0607f092b7557b007f800ffe00000000000083830f1849800001262ccd671303f8495baabd803fc007ff00000000000041c1878c24c00000931666b38181fc34affd5ee4dfe003ff80000,
0x20e0c3c61262ccd670303f81c0cffe7256eaaf600ff001ffc00000000000107061e30931666b38181fc0e0607ff92b7557b007f800ffe00000000000083830f18498b3359c0c0f01256eaaf600ff001ffc00007fffff18000000041c1878c24c599ace06078092b7557b007f800ffe00003ffff800000000020e0c3c61262ccd670303c0495baabd803fc007ff00001ffcc3c60000000107061e30931666b38181e024add55ec01fe0031c7ff8cffe00000000000083830f18498b3359c0c0f0070303f8495baabd803fc007ff00000000000041c1878c24c599ace0603b038181fc24add55ec01fe003ff80000000000020e0c3c61262ccd67030000495baabd803fc007ffc0fe1ffffc000000000107061e30931666b381800024add55ec01fe003ff80000fff81fc0000000083830f18498b3359c0c000070303f85d5faabd803fc007ff00000000000041c1878c24c599ace06000038181fc24add55ef81fe003ff80000000000020e0c3c61262ccd670003c0495baabd803fc007ff00001fff03f80000000107061e30931666b38001e00e0607f0c01fe0034affd5effe00000000000083830f18498b3359c000f0070303f849530a19803fc007ff00000000000041c1878c24c599ace00044038181fc24add55ec01fe003ff80000000000020e0c3c61262ccd670000381c0c0fe1256eaaf600ff001ffc00000000000107061e30931666b38000003007f800d2bff57bff80000fff81fc0000000083830f18498b3359c000001756eaaf600ff001ffc00007ffc0fe0000000041c1878c24c599ace00000092b7557be07f800ffe00003ffe07f0000000020e0c3c61262ccd67000000495baabd803fc007ffc0fe1ffffc000000000107061e30931666b380000024add55ec01fe003ff80000fff81fc0000000083830f18498b3359c000001256eaaf600ff0018fcfc07fffc0fe0000000041c1878c24c599ace00000092b7557aeae07f0c01fe003ff80000000000020e0c3c61262ccd6700000049580aa1803fc007ff00001fff03f80000000107061e30931666b38000000f3607f092b7557b007f800ffe00000000000083830f18498b3359c00000070303f87c0ff001f57feaf7ff00000000000041c1878c24c599ace00000038181fc34affd5ef81fe003ff80000000000020e0c3c61262ccd670000001c0c0fe1756eaaf7c0ff001ffc00000000000107061e30931666b38000000e0607f092b7557be07f800ffe00000000000083830f18498b3359c00000070303f8495baabd803fc0063f00000000000041c1878c24c599ace00000038181fc24ac0550c01fe003ff80000000000020e0c3c61262ccd670000001c0c0fe1254c286600ff001ffc00000000000107061e30931666b34d01540e0607f092b7557b007f800ffe00000000000083830f18498b33597f0055e70303f8495baabd803fc007ff00000000000041c1878c24c599acb5007ff38181fc24add55ec01fe003ff80000000000020e0c3c61262ccd64f8f3c61c0c0fe1256eaaf600ff001ffc00000000000107061e30931666b27c61fb0e0607f092b7557b007f800ffe00000000000083830f18498b33593e30f1870303f8600ff001a57feaf7ff00000000000041c1878c24c599ac9c1e7ec38181fc24add55ec01fe003ff80000,
0x20e0c3c61262ccd670303f83eafffff256eaaf600ff001ffc00000000000107061e30931666b38181fc1bfa2aaf92b7557b007f800ffe00000000000083830f18498b3359c0c0fe0debffffc95baabd803fc007ff00000000000041c1878c24c599ace0607f06d59ebce4add55ec01fe003ff80000000000020e0c3c61262ccd670303f836acf5e7254c286600ff001ffc00000000000107061e30931666b38181fc1b53faaf92b7557b007f800ffe00000000000083830f18498b3359c0c0fe0da9fd57c9580aa1803fc007ff00000000000041c1878c24c599ace0607f06d48bffe4add55ec01fe003ff80000000000020e0c3c61262ccd670303f8342cf0e7256eaaf600ff001ffc00000000000107061e30931666b38181fc1151f80f92b7557b007f800ffe00000000000083830f18498b3359c0c0fe07fbc3fe495baabd803fc007ff00000000000041c1878c24c599ace0607f03f9f1ffa4add55ec01fe003ff80000000000020e0c3c61262ccd670303f81fb0076b256eaaf600ff001ffc00000000000107061e30931666b38181fc0fc7ffff92b7557b007f800ffe00000000000083830f18498b3359c0c0fe07e3c3fe495baabdfe3fc007ff00000000000041c1878c24c599ace0607f03f1e1ff24add55ef81fe003ff80000000000020e0c3c61262ccd670303f81f8f0ff9256c2ae600ff001ffc00000000000107061e30931666b38181fc0fc787fc92b01543007f800ffe00000000000083830f18498b3359c0c0fe07e3c3c6495baabd803fc007ff00000000000041c1878c24c599ace0607f03f1e00024add55ec01fe003ff80000000000020e0c3c61262ccd670303f81f830f19803fc00695ffabdffc00000000000107061e30931666b38181fc0fc1878cbab7557b007f800ffe00000000000083830f18498b3359c0c0fe07e0c3c6495baabdf03fc007ff00000000000041c1878c24c599ace0607f03f000003007f800d2bff57bff80000000000020e0c3c61262ccd670303f81f8000017f6eaaf600ff001ffc00000000000107061e30931666b38181fc0fc0000092b7557bfc7f800ffe00000000000083830f18498b3359c0c0fe079bb3f8495baabd803fc007ff00000000000041c1878c24c599ace0607f03cdc1fe24add55ec01fe003ff80000000000020e0c3c61262ccd670303f81e6c0fe1803fc00695ffabdffc00000000000107061e30931666b38181fc0f0767f892b7557b007f800ffe00000000000083830f18498b3359c0c0fe071fffffc95baabd803fc007ff00000000000041c1878c24c599ace0607f038f81fce4add55ec01fe003ff80000000000020e0c3c61262ccd670303f81c700001256eaaf600ff001ffc00000000000107061e30931666b38181fc0e2607f092b7557b007f800ffe00000000000083830f18498b3359c0c0fe0710a225495baabd803fc007ff00000000000041c1878c24c599ace0607f0388000024add55ec01fe003ff80000000000020e0c3c61262ccd670303f81c0fffff803fc00695ffabdffc00000000000107061e30931666b38181fc0e07ffff92b7557b007f800ffe00000000000083830f18498b3359c0c0fe0703ebff495baabd803fc007ff00000000000041c1878c24c599ace0607f0381d9fee4add55ec01fe003ff80000,
0x20e0c3c61262ccd670303f849580aa1803fc007ff00001ffffff80000000107061e30931666b38181fc24ac0550c01fe003ff80000ffffe000000000083830f18498b3359c0c0fe125602a8600ff001ffc00007fff0ff8000000041c1878c24c599ace0607f092b01543007f800ffe00003ffe07f0000000020e0c3c61262ccd670303f849580aa1803fc007ff00001ffe02a80000000107061e30931666b38181fc24ac0550c01fe003ff80000ffe61e30000000083830f18498b3359c0c0fe125602a8600ff001f03fff87ff00000000000041c1878c24c599ace0607f092b01543007f800d2bff543ff80000000000020e0c3c61262ccd670303f849580aa1803fc0063f3f01fffc00000000000107061e30931666b38181fc24ac0550c01fe0031c7ff8cffe00000000000083830f18498b3359c0c0fe125602a85d5c0fe1803fc007ff00000000000041c1878c24c599ace0607f092b015425ed87dcc01fe003ff80000000000020e0c3c61262ccd670303f84953a01d256eaaf600ff001ffc00000000000107061e30931666b38181fc24a9850cc01fe003ff80000fffffe30000000083830f18498b3359c0c0fe1254c286600ff001ffc00007ffff000000000041c1878c24c599ace0607f092a61433007f800ffe00003fff87fc000000020e0c3c61262ccd670303f849530a19803fc007ff00001fff03f80000000107061e30931666b38181fc24a9850cc01fe003e07fff0ffe00000000000083830f18498b3359c0c0fe1254c286600ff001a57fe867ff00000000000041c1878c24c599ace0607f092a61433007f800c7e7e03fff80000000000020e0c3c61262ccd670303f849530a19757c3fe600ff001ffc00000000000107061e30931666b38181fc24a8044092b7557b007f800ffe00000000000083830f18498b3359c0c0fe12540000600ff001ffc00007ff80aa0000000041c1878c24c599ace0607f092a00003007f800d01ff543ff80000000000020e0c3c61262ccd670303f849500001256eaaf7c0ff001ffc00000000000107061e30931666b38181fc24a8000092b7557b027f800ffe00000000000083830f18498b3359c0c0fe1254000049580aa1803fc007ff00000000000041c1878c24c599ace0607f09237557a4add55ec01fe003ff80000000000020e0c3c61262ccd670303f8490baab9256eaaf600ff001ffc00000000000107061e30931666b38181fc2405d55092a00003007f800ffe00000000000083830f18498b3359c0c0fe10f4ebc7495baabd803fc007ff00000000000041c1878c24c599ace0607f082b7557b007f800c7ffffffff80000000000020e0c3c61262ccd670303f8415ba01d256eaaf600ff001ffc00000000000107061e30931666b38181fc20a9d50ec01fe0031f9ff8fffe00000000000083830f18498b3359c0c0fe1054ea87600ff0018fcfc07fff00000000000041c1878c24c599ace0607f082a7543a4add55ec01fe003ff80000000000020e0c3c61262ccd670303f8410baa192540000600ff001ffc00000000000107061e30931666b38181fc2028500292b7557b007f800ffe00000000000083830f18498b3359c0c0fe1002eaaf495baabd803fc007ff00000000000041c1878c24c599ace0607f07de8abce4add55ec01fe003ff80000,
0x20e0c3c61262ccd670303f8495baabd803fc0063f30f19ffc00000000000107061e30931666b38181fc24add55ec01fe0031f9800cffe00000000000083830f18498b3359c0c0fe1256eaaf600ff0018fc00007ffff000000000041c1878c24c599ace0607f092b7557b007f800c7e00003ff9f80f000000020e0c3c61262ccd670303f8495baabd803fc0063f00001ffc00000000000107061e30931666b38181fc24add55ec01fe0031e7ffceffe00000000000083830f18498b3359c0c0fe1256eaaf600ff0018ec5c02fff00000000000041c1878c24c599ace0607f092b7557b007f800c71fffffff80000000000020e0c3c61262ccd670303f8495baabd803fc00638c0f01ffc00000000000107061e30931666b38181fc24add55ec01fe0031c1f80cffe00000000000083830f18498b3359c0c0fe1256eaaf600ff001864fc07fff00000000000041c1878c24c599ace0607f092b7557b007f800c2bfe03bff80000000000020e0c3c61262ccd670303f8495baabd803fc00607ff007ffc00000000000107061e30931666b38181fc24add55ec01fe00303e7873ffe00000000000083830f18498b3359c0c0fe1256eaaf600ff00181c00007ff00000000000041c1878c24c599ace0607f092b7557b007f800c09fe003ff80000000000020e0c3c61262ccd670303f8495baabd803fc00600fffe1ffc00000000000107061e30931666b38181fc24add55ec01fe003007fd5effe00000000000083830f18498b3359c0c0fe1256eaaf600ff001803fe207ff00000000000041c1878c24c599ace0607f092b7557b007f800c01fe1cfff80000000000020e0c3c61262ccd670303f8495baabd803fc00600ff01fffc00000000000107061e30931666b38181fc24add55ebfbe1ff3007f800ffe00000000000083830f18498b3359c0c0fe1256eaaf5d5f0ff9803fc007ff00000000000041c1878c24c599ace0607f092b7557ae87d7fcc01fe003ff80000000000020e0c3c61262ccd670303f8495baabd6540330600ff001ffc00000000000107061e30931666b38181fc24add55e97b75e33007f800ffe00000000000083830f18498b3359c0c0fe1256eaaf4bdb0fb9803fc007ff00000000000041c1878c24c599ace0607f092b7557a5c5d7dcc01fe003ff80000000000020e0c3c61262ccd670303f8495baaa1803fc007ff00001ffffff80000000107061e30931666b38181fc24add50cc01fe003ff80000fffffe30000000083830f18498b3359c0c0fe1256ea86600ff001ffc00007ffff000000000041c1878c24c599ace0607f092b75433007f800ffe00003ff9878c000000020e0c3c61262ccd670303f8495baa19803fc00638fff19ffc00000000000107061e30931666b38181fc24add50c92b7557b007f800ffe00000000000083830f18498b3359c0c0fe1256e88f495baabd803fc007ff00000000000041c1878c24c599ace0607f092b61573007f800ffe00003fff87fc000000020e0c3c61262ccd670303f8495b0ab9803fc007ff00001fff03f80000000107061e30931666b38181fc24ad855cc01fe003ff80000ffe61e30000000083830f18498b3359c0c0fe1256c2ae495baabd803fc007ff00000000000041c1878c24c599ace0607f092b01543007f800fff81fc3ffff800,
0x20e0c3c61262ccd670303f8495baabd803fc007f800001ffc00000000000107061e30931666b38181fc24add55ec01fe003f37fff0ffe00000000000083830f18498b3359c0c0fe1256eaaf600ff001f7f4cfbfff00000000000041c1878c24c599ace0607f092b7557b007f800fb3fffffff80000000000020e0c3c61262ccd670303f8495baabd803fc007d5fffe1ffc00000000000107061e30931666b38181fc24add55ec01fe003e27fffaffe00000000000083830f18498b3359c0c0fe1256eaaf600ff001f0f1c18fff00000000000041c1878c24c599ace0607f092b7557b007f800f81fffffff80000000000020e0c3c61262ccd670303f8495baabd803fc007c0fff01ffc00000000000107061e30931666b38181fc24add55ec01fe003e018780ffe00000000000083830f18498b3359c0c0fe1256eaaf600ff001dfffd57fff00000000000041c1878c24c599ace0607f092b7557b007f800efeffebfff80000000000020e0c3c61262ccd670303f8495baabd803fc0076f4f547ffc00000000000107061e30931666b38181fc24add55ec01fe003b57ffffffe00000000000083830f18498b3359c0c0fe1256eaaf600ff001d1d3c11fff00000000000041c1878c24c599ace0607f092b7557b007f800e7dffe33ff80000000000020e0c3c61262ccd670303f8495baabd803fc00738fffd9ffc00000000000107061e30931666b38181fc24add55ec01fe003937fe60ffe00000000000083830f18498b3359c0c0fe1256eaaf600ff001c9bff047ff00000000000041c1878c24c599ace0607f092b7557b007f800e41ff9a3ff80000000000020e0c3c61262ccd670303f8495baabd803fc006fffff3fffc00000000000107061e30931666b38181fc24add55ec01fe0037fe999fffe00000000000083830f18498b3359c0c0fe1256eaaf600ff001be7fffffff00000000000041c1878c24c599ace0607f092b7557b007f800dbfbe65fff80000000000020e0c3c61262ccd670303f8495baabd803fc006d9ff33fffc00000000000107061e30931666b38181fc24add55ec01fe0036cef9f7ffe00000000000083830f18498b3359c0c0fe1256eaaf600ff001b674ffffff00000000000041c1878c24c599ace0607f092b7557b007f800d8f9e04fff80000000000020e0c3c61262ccd670303f8495baabd803fc006c1cf0e7ffc00000000000107061e30931666b38181fc24add55ec01fe0035efff8cffe00000000000083830f18498b3359c0c0fe1256eaaf600ff001ae3ffee7ff00000000000041c1878c24c599ace0607f092b7557b007f800d2bff433ff80000000000020e0c3c61262ccd670303f8495baabd803fc00690ffab9ffc00000000000107061e30931666b38181fc24add55ec01fe0031ffffffffe00000000000083830f18498b3359c0c0fe1256eaaf600ff0018ffffc7fff00000000000041c1878c24c599ace0607f092b7557b007f800c7ffe1ffff80000000000020e0c3c61262ccd670303f8495baabd803fc0063fff001ffc00000000000107061e30931666b38181fc24add55ec01fe0031f9ffffffe00000000000083830f18498b3359c0c0fe1256eaaf600ff0018fcfe27fff00000000000041c1878c24c599ace0607f092b7557b007f800c7e7e003ff80000,
0x20e0c3c61262ccd670303f8495baabd803fc007ff80aa1ffffc000000000107061e30931666b38181fc24add55ec01fe003ff9f80ffff81fc0000000083830f18498b3359c0c0fe1256eaaf600ff001ffcc3c67ff80aa0000000041c1878c24c599ace0607f092b7557b007f800ffe5112bffff800000000020e0c3c61262ccd670303f8495baabd803fc007ff00cc1ffffc000000000107061e30931666b38181fc24add55ec01fe003ff80000fffffff0000000083830f18498b3359c0c0fe1256eaaf600ff001ffc00007ffffcc0000000041c1878c24c599ace0607f092b7557b007f800ffe00003ffffd50000000020e0c3c61262ccd670303f8495baabd803fc007ff00001ffffe250000000107061e30931666b38181fc24add55ec01fe003ff80000ffffeefc000000083830f18498b3359c0c0fe1256eaaf600ff001ffc00007ffff33e000000041c1878c24c599ace0607f092b7557b007f800ffe00003ffff80f000000020e0c3c61262ccd670303f8495baabd803fc007ff00001fff5dda8000000107061e30931666b38181fc24add55ec01fe003ff80000fff81e00000000083830f18498b3359c0c0fe1256eaaf600ff001ffc00007ffbaa18000000041c1878c24c599ace0607f092b7557b007f800ffe00003ffd87dc000000020e0c3c61262ccd670303f8495baabd803fc007ff00001ffec2ae0000000107061e30931666b38181fc24add55ec01fe003ff80000ffefeabc000000083830f18498b3359c0c0fe1256eaaf600ff001ffc00007ff3ff1e000000041c1878c24c599ace0607f092b7557b007f800ffe00003ff9f87f000000020e0c3c61262ccd670303f8495baabd803fc007ff00001ffcfc078000000107061e30931666b38181fc24add55ec01fe003ff80000ffe74038000000083830f18498b3359c0c0fe1256eaaf600ff001ffc00007ff38f9c000000041c1878c24c599ace0607f092b7557b007f800ffe00003ff987ec000000020e0c3c61262ccd670303f8495baabd803fc007ff00001ffcb3300000000107061e30931666b38181fc24add55ec01fe003ff80000ffe59820000000083830f18498b3359c0c0fe1256eaaf600ff001ffc00007ff2c016000000041c1878c24c599ace0607f092b7557b007f800ffe00003ff90668000000020e0c3c61262ccd670303f8495baabd803fc007ff00001ffc3c018000000107061e30931666b38181fc24add55ec01fe003ff80000ffe01100000000083830f18498b3359c0c0fe1256eaaf600ff001ffc00007ff000e6000000041c1878c24c599ace0607f092b7557b007f800ffe00003ff8000f000000020e0c3c61262ccd670303f8495baabd803fc007fbfffffffc00000000000107061e30931666b38181fc24add55ec01fe003fdfbfbdffe00000000000083830f18498b3359c0c0fe1256eaaf600ff001fef5ffafff00000000000041c1878c24c599ace0607f092b7557b007f800ff600003ff80000000000020e0c3c61262ccd670303f8495baabd803fc007f8fff19ffc00000000000107061e30931666b38181fc24add55ec01fe003fc7f800ffe00000000000083830f18498b3359c0c0fe1256eaaf600ff001fe303f87ff00000000000041c1878c24c599ace0607f092b7557b007f800ff061e33ff80000,
0x20e0c3c61262ccd670303f8600ff001a57feaf7ff00001ffcfc078000000107061e30931666b38181fc3007f800d2bff57bff80000ffe01980000000083830f18498b3359c0c0fe1803fc00695ffabdbfffccffff00000000000041c1878c24c599ace0607f0c01fe0034affd5edb3fffffff80000000000020e0c3c61262ccd670303f8600ff001a57fea87ff00001fff03f80000000107061e30931666b38181fc3007f800d2bff433ff80000ffe61e30000000083830f18498b3359c0c0fe1803fc00695c0aa1ffc00007ffc0fe0000000041c1878c24c599ace0607f0c01fe0034a9850cffe00003ff9878c000000020e0c3c61262ccd670303f8600ff0018ffffffe95ffabdffc00000000000107061e30931666b38181fc3007f800c7e7fe3f4affd5effe00000000000083830f18498b3359c0c0fe1803fc0063f00001a57feaf7ff00000000000041c1878c24c599ace0607f0c01fe0031c00000d7b7557bff80000000000020e0c3c61262ccd670303f8600ff00181c3c01e95ffabdffc00000000000107061e30931666b38181fc2eadd55ec01fe003e07f800ffe00000000000083830f18498b3359c0c0fe1756eaaf600ff0018fffffffff00000000000041c1878c24c599ace0607f092b7557bfc7fffcffe00003ffff800000000020e0c3c61262ccd670303f8495baabdf03fff87ffc0fe1ffffc000000000107061e30931666b38181fc24add55ef81fe003ff80000ffffe000000000083830f18498b3359c0c0fe1256eaaf7c0ff001ffc00007ffc0fe0000000041c1878c24c599ace0607f092b7557be07f800ffe00003ff9878c000000020e0c3c61262ccd670303f8495baabdf03fc007f8fff19ffc00000000000107061e30931666b38181fc24add55ef81fe003e07fff0ffe00000000000083830f18498b3359c0c0fe1256eaaf7c000001f03fc007ff00000000000041c1878c24c599ace0607f092b7557b937f800f81fffc3ff80000000000020e0c3c61262ccd670303f8495baabdc03ff307ff00001ffffc000000000107061e30931666b38181fc24add55edfffe67f807fe60ffe00000000000083830f18498b3359c0c0fe1256eaaf6d9fffffc9bfc007ff00000000000041c1878c24c599ace0607f092b7557b4aff800f81fffc3ff80000000000020e0c3c61262ccd670303f8495baabda03fea87ff00001ffffc000000000107061e30931666b38181fc24add55ec7ffffffe07f800ffe00000000000083830f18498b3359c0c0fe1256eaaf63fff01ff03fff87ff00000000000041c1878c24c599ace0607f092b7557b1f9f80ff81fe003ff80000000000020e0c3c61262ccd670303f8495baabd8e3ffc67ffc0fe1ffffc000000000107061e30931666b38181fc24add55ec71ffe33e07f800ffe00000000000083830f18498b3359c0c0fe1256eaaf638fff19c9bfc007ff00000000000041c1878c24c599ace0607f092b7557b1c7ff8cd2bfe003ff80000000000020e0c3c61262ccd670303f8495baabd8e3ffc6680ffaa1ffc00000000000107061e30931666b38181fc24add55ec70000031c7ff8cffffe000000000083830f18498b3359c0c0fe1256eaaf604ff895ffc00007ffff000000000041c1878c24c599ace0607f092b7557b007ffffffe00003ffff800,
0x20e0c3c61c0c0fe071c00399e6ecff7256eaaf600ff001ffc00000000000107061e30e0607f0381ffffcf3767fb92b7557b007f800ffe00000000000083830f1870003c01e6ecff7256eaaf600ff001ffc00007ff30f18000000041c1878c38001e00e0607f03cdd9fee4add55ec01fe003ff80000000000020e0c3c61c000f0070303f81e62cfd7256eaaf600ff001ffc00000000000107061e30e0000003cdd9fee4add55ec01fe003ff80000fff81fc0000000083830f1870000001e6ecff7256eaaf600ff001f03fff87ff00000000000041c1878c38000000f31666b92b7557b007f800ffe00003ffe07f0000000020e0c3c61c00000070303f81e6ecff7803fc00695ffabdffc00000000000107061e30e00000038181fc0f3767fbbab7557b007f800ffe00000000000083830f1870000001c0c0fe079bb3fdc95baabdf03fc007ff00000000000041c1878c38000000e0607f03cc599af007f800d2bff57bff80000000000020e0c3c61c00000070303f81e62ccd7756eaaf600ff001ffc00000000000107061e30e00000038181fc0f31666b92b7557be07f800ffe00000000000083830f1869ab3bd9c0c0fe1256eaaf600ff001ffc00007ff80aa0000000041c1878c34d59dece0607f092b7557b007f800efefeabfff80000000000020e0c3c61a6acef670303f8495baabd803fc00680ffaa1ffc00000000000107061e30931666b92b7557be07fff0ffe00003ffe07f0ffffe000000000083830f18498b335c95baabd803fc007f8ffff9ffc00007ffc0fe0000000041c1878c24c599ae4add55ec01fe003e07f800ffe00003ffe07f0000000020e0c3c61262ccd7256eaaf600ff001f0000007ff00001fff03f80000000107061e30931666b92b7557b007f800c71ffe33fc607f0ffe00000000000083830f18498b335c95baabd803fc0063800001fe303f87ff00000000000041c1878c24c599ae4add55ebab81fc3007f800f81fffc3ff80000000000020e0c3c61262ccd725602a8600ff001f03fff87ff00001fff03f80000000107061e30931666b3f1e1ff3007f800d2bff57bff80000fff81fc0000000083830f18498b3359f8f0ff9256eaaf600ff001fff03f87ffff000000000041c1878c24c599acfc787fc92b7557aeae07f0c01fe003ff80000000000020e0c3c61262ccd67e3c3fe49580aa1803fc007ff00001fff03f80000000107061e30931666b3f061e324add55ec01fe003ff80000fff81fc0000000083830f18498b3359f800001256eaaf600ff001ffc00007ffc0fe0000000041c1878c24c599acf3607f092b7557b007f800f81fffc3ff80000000000020e0c3c61262ccd679b03f81f8f0ff9256eaaf600ff001ffc00000000000107061e30931666b389d1fea4add55ec01fe003ff80000fff81fc0000000083830f18498b3359c4e8ff5256eaaf600ff001f03fff87ff00000000000041c1878c24c599ace2607f092a000024add55ec01fe003ff80000000000020e0c3c61262ccd6703ffffc95baabd803fc007ff00001fff03f80000000107061e30931666b38181fc3007f800f81fe003eaffd5effe00000000000083830f18498b3359c0c0fe1803fc007c000001f56eaaf7ff00000000000041c1878c24c599ace0607f0c01fe0034affd5effe00003fff87fc,
0x20e0c3c61e6ecff7202eaa8495baabd803fc007c0fffe1ffc00000000000107061e30f3767fb3f1e1ff24add55ec01fe003ff80000fff81fc0000000083830f1879bb3fd9f8f0ff9256eaaf600ff001f03fff87ff00000000000041c1878c38181fc0fc000003fc599ae4add55ec01fe003ff80000000000020e0c3c61c0c0fe079bb3fde00ff001a57feaf7ff00001fff03f80000000107061e30e0607f03cdd9fef007f800d2bff57bff80000ffe61e30000000083830f1870303f81e6ecff7803fc0063f3f01fa57feaf7ff00000000000041c1878c38181fc0f3767fb92b7557be07fff0ffe00003ffff800000000020e0c3c61c0c0fe079bb3fdc95baabd8e3ffc67ff00001ffffc000000000107061e30e0607f03cdd9fee4add55ec01fe003ffe07f0ffffe000000000083830f1870303f81e6ecff7256eaaf600ff001ffc00007fffffe0000000041c1878c38181fc0f3767fb92b7557b007f800ffe00003fffff8c000000020e0c3c61c0c0fe079bb3fdc95baabd803fc007ff00001fffc3fe0000000107061e30e0607f03cdd9fee4add55ec01fe003ff80000fff01540000000083830f1870303f81e6ecff7256eaaf600ff001ffc00007ff3f01e000000041c1878c38181fc0f3767fb92b7557b007f800ff1ffff3ff80000000000020e0c3c61c0c0fe079bb3fdc95baabd803fc007c0ff001ffc00000000000107061e30e0607f03cdd9fee4add55ec01fe003bfbfaafffe00000000000083830f1870303f81e6ecff7256eaaf600ff001a57fc007ff00000000000041c1878c38181fc0f3767fb92b7557b007f800d01ff543ff80000000000020e0c3c61c0c0fe079bb3fdc95baabd803fc0063ffffffffc00000000000107061e30e0607f03cdd9fee4add55ec01fe0031f9ff8fffe00000000000083830f1870303f81e6ecff7256eaaf600ff0018fc00007ff00000000000041c1878c38181fc0f3767fb92b7557b007f800c0e1e00fff80000000000020e0c3c61c0c0fe079bb3fdc95baabd75703f8600ff001ffc00000000000107061e30e0607f03cdd9fee4add55e97a61e33007f800ffe00000000000083830f1870303f81e6ecff725602a8600ff001ffc00007ffc0fe0000000041c1878c38181fc0f3767fb92b015424add55ec01fe003ff80000000000020e0c3c61c0c0fe079bb3fdc9530a19803fc007ff00001ffcc3c60000000107061e30e0607f03cdd9fee4a9850c92b7557b007f800ffe00000000000083830f1870303f81e6ecff7054e807495baabd803fc007ff00000000000041c1878c38181fc0f3767fb6d5ffffe4add55ec01fe003ff80000000000020e0c3c61c0c0fe079bb3fd9f8f0ff9803fc00695ffabdffc00000000000107061e30e0607f03cdd9fecfc1878c92b7557b007f800ffe00000000000083830f1870303f81e6ecff67e00000495baabd803fc007ff00000000000041c1878c38181fc0f3767f092b7557b007f800ffe00003ffff800000000020e0c3c61c0c0fe079bb000495baabd803fc007ff00001ffffc000000000107061e30e0607f03cc599ae4add55ec01fe003e07f800ffe00000000000083830f1870303f81e62ccd7256eaaf600ff0018fffffffff00000000000041c1878c38181fc0f31666b3f061e324add55ec01fe003ff80000,
0x2498b33593830fd870303f8495baabd803fc007ff00001ffcc3c60000000124c599ac9c187ec38181fc24add55ec01fe0031c7ff8cffe0000000000009262cc1070303f8495baabd803fc00638fff19ffc00007fffff1800000004931660824c599ace0607f092b7557b007f800c71ffe33ff8000000000002498b0001262ccd670303f8495baabd8e3ffc67ff00001ffffc000000000124c41820931666b38181fc24add55ec01fe0031c7ff8cffe00000000000092600cc0498b3359c0c0fe1256eaaf600ff0018e3ffc67ff0000000000004930000024c599ace0607f092b7557b1c7ff8cffe00003ffff8000000000249800001262ccd670303f8495baabd8e3ffc6726ff001ffc00000000000124c00000931666b38181fc0fc1878c92b7557b007f800ffe0000000000009202ccd0498b3359c0c0fe1256eaaf600ff0018e3ffc67ff0000000000004901066824c599ace0607f092b7557b007f800c71ffe33ff800000000000241800319262ccd670303f8495baabd803fc00638fff19ffc00000000000120001980931666b38181fc24add55ec71ffe33ff80000ffffe000000000090000cc0498b3359c0c0fe07e0c3c6495baabd803fc007ff00000000000045c587dc24c599ace0607f092b7557b007f800ffe00003ff9878c000000022e2c3ee1262ccd670303f8495baabd803fc00638fff19ffc00000000000112161570931666b38181fc24add55ec01fe0031c7ff8cffe000000000000885000a4498b3359c0c0fe1256eaaf600ff0018e3ffc67ff0000000000004404055038181fc0f3767fb92b7557b007f800c71ffe33ff800000000000220202a81a6acef670303f8495baabd803fc00638fff19ffc00000000000110101540931666b38181fc24add55ec71ffe33ff80000ffffe000000000088080aa0498b3359c0c0fe1256eaaf638fff19a03fea87ff0000000000004404055024c599ace0607f092a00003007f800c71ffe33ff800000000000220202a81262ccd670303f81f830f19256eaaf600ff001ffc00000000000107871f38931666b38181fc24add55ec01fe003ff80000ffe61e30000000083c38f9c498b3359c0c0fe1256eaaf600ff0018e3ffc67ff00000000000041e1878c24c599ace0607f092a000024add55ec01fe003ff80000000000020f0c3c612600000498b3359c0c0fe1256eaaf600ff001ffc000000000001071ffffc931666b38181fc24add55ec01fe003ff80000ffe61e300000000838ffffe498b3359c0c0fe1256eaaf600ff0018e3ffc67ff00000000000041c1ff8f24c599ace0607f092b7557b007f800ffe00003ffe07f0000000020e0c3c61e6ecff7256eaaf600ff001f03fff87ff00001ffffff80000000107061e30f3767fb92b7557b007f800f81fffc3ff80000fff81fc0000000083830f1879bb3fdc95baabd803fc007c0fffe1ffc00007ff30f18000000041c1878c3cdd9fee4add55ec01fe003e07fff0ff1ffff3ff80000000000020e0c3c61e6ecff7256eaaf600ff001f0000007c0fffe1ffc00000000000107061e30f3767fb92b7557b007f800c7e7e03fe07fff0ffe00000000000083830f1879bb3fdc9500001256eaaf600ff001f03fff87ff00000000000041c1878c3cdd9fee4a8000092b7557aeae07f0c01fe003ff80000,
0x2498b3359c0c0fe07e0c3c6495baabd803fc007c0fffe1ffc00000000000124c599ace0607f03f061e324add55ec01fe003e07f800ffe0000000000009262ccd670303f81f830f19256eaaf600ff0018fffffffff0000000000004931666b38181fc0fc1878c92b7557b007f800c7e7e03fff8000000000002498b3359c0c0fe07e0c3c6495baabd803fc00638fff19ffc00000000000124c599ace0607f03f061e324add55ec01fe00303e7873ffe0000000000009262ccd670303f81f830f192540000495baabd803fc007ff0000000000004931666b38181fc0fc1878c3f1e1ff24add55ec01fe003ff8000000000002498b3359c0c0fe07e00000495baabd803fc007ff00001ffcc3c60000000124c599ace0607f03f0000024add55ec01fe0031c7ff8cffe0000000000009262ccd670303f81f8000007e0c3c6495baabd803fc007ff0000000000004931666b38181fc0f3607f092b7557b007f800c71ffe33ff8000000000002498b3359c0c0fe0783b3fc495baabd803fc00638fff19ffc00000000000124c599ace0607f038fffffe4add55ec01fe0031c7ff8cffe0000000000009262ccd670303f81c7c0fe7256eaaf600ff0018e3ffc67ff0000000000004931666b38181fc0e38007392b7557b1c7ff8cffe00003ffff80000000002498b3359c0c0fe071c0000495baabd803fc00638fff19ffc00000000000124c599ace0607f0389d1fea4add55ec01fe0031c7ff8cffe0000000000009262ccd670303f81c0fffff256eaaf600ff0018e3ffc67ff0000000000004931666b38181e024add55ec01fe0031c7ff8cffe00003fffff8c00000002498b3359c0c0f0070303f8495baabd803fc00638fff19ffc00000000000124c599ace06000038181fc24add55ec71ffe33ff80000ffffe00000000009262ccd670300001c0c0fe07e3c3c6495baabd803fc007ff0000000000004931666b38001e00e0607f092b7557b007f800c71ffe33ff8000000000002498b3359c000f0070303f81f8f0ff9256eaaf600ff001ffc00000000000124c599ace00078038181fc0fc1878c92b7557b007f800ffe0000000000009262ccd670000381c0c0fe1256eaaf600ff0018e3ffc67ff0000000000004931666b380000024add55ec01fe0031c7ff8cffe00003ffe07f000000002498b3359c0000007e0c3c6495baabd803fc007ff00001fff03f80000000124c599ace00000038181fc2eadd55ec01fe0031c7ff8cffe0000000000009262ccd670000001c0c0fe1256eaaf7c0ff001fe3ffc67ff0000000000004931666b38000000e0607f092b7557b1c7ff8cffe00003ffff80000000002498b3359c00000070303f8495baabd8e3ffc67c0ff001ffc00000000000124c599ace00000038181fc24add55ec01fe003fc7ff8cffe0000000000009262ccd670000001c0c0fe07e0c3c6600ff001a57feaf7ff0000000000004931666b38000000e0607f03f061e32eadd55ec01fe003ff8000000000002498b3359c00000070303f81f830f19256eaaf7c0ff001ffc00000000000124c599ace00000038181fc0fc1878c92b7557b007f800ffe0000000000009262ccd64f8c3c61c0c0fe1256eaaf600ff0018e3ffc67ff0000000000004931666b27c61e30e0607f03f1e1ff24add55ec01fe003ff80000,
0x2498b3359c0c0fe1256eaaf600ff0018e3ffc07ff00001fff03f80000000124c599ace0607f092b7557b007f800c7181e03ff80000fff81fc000000009262ccd670303f8495baabd803fc00638c0f018e3ffc67ff0000000000004931666b38181fc24add55ec01fe0031c1f80cc71ffe33ff8000000000002498b3359c0c0fe1256eaaf600ff0018e000007ff00001fffffc60000000124c599ace0607f092b7557b007f800c7000003ff80000ffe61e3000000009262ccd670303f8495baabd803fc006070f0078e3ffc67ff0000000000004931666b38181fc24add55ebab81fc3007f800c71ffe33ff8000000000002498b3359c0c0fe1256eaaf5d0faff9803fc00638fff19ffc00000000000124c599ace0607f092b7557a5e9878cc01fe0031c7ff8cffe0000000000009262ccd670303f8495baa19803fc00638fff19ffc00007fffff1800000004931666b38181fc24add50c92b7557b007f800c71ffe33ff8000000000002498b3359c0c0fe1256e800495baabd8e3ffc67ff00001ffffc000000000124c599ace0607f092b01543007f800c71ffe33ff80000fff81fc000000009262ccd670303f849580aa1256eaaf600ff0018e3ffc67ff0000000000004931666b38181fc24a9850cc01fe0031c7ff8cffe00003ff9878c00000002498b3359c0c0fe1254c286495baabd803fc00638fff19ffc00000000000124c599ace0607f092a000024add55ec71ffe33ff80000ffffe00000000009262ccd670303f849500001256eaaf638fff19a57fc007ff0000000000004931666b38181fc2485d55c92b7557b007f800c71ffe33ff8000000000002498b3359c0c0fe1054e807495baabd803fc00638fff19ffc00000000000124c599ace0607f0821754324add55ec71ffe33ff80000ffffe00000000009262ccd670303f8410baa19256eaaf600ff001fe3fffe7ff0000000000004931666b38181fc2085d50c92b7557b007f800c7000003ff8000000000002498b3359c0c0fe1042ea8649500001803fc00638fff19ffc00000000000124c599ace0607f07de8abce4add55ec01fe0031c7ff8cffe0000000000009262ccd670303f836afffff256eaaf600ff0018e3ffc67ff0000000000004931666b38181fc0fc787fcc01fe0034affd5effe00003ff9878c00000002498b3359c0c0fe07e3c3fe495baabd8e3ffc67ff00001ffffc000000000124c599ace0607f03f1e1ff24add55ec01fe003ff80000fffffe3000000009262ccd670303f81f8f0ff9256eaaf600ff0018fcffc7fff0000000000004931666b38181fc0fc787fc92b7557a5e9878cc01fe003ff8000000000002498b3359c0c0fe07e3c3fe49530a19803fc007ff00001ffcc3c60000000124c599ace0607f03f1e1ff24a9850c92b7557b007f800ffe0000000000009262ccd670303f81f8f0ff9042ea86495baabd803fc007ff0000000000004931666b38181fc0fc7878c92b7557b007f800ffe00003ffff80000000002498b3359c0c0fe07e0c3c6495baabd803fc007ff00001ffffc000000000124c599ace0607f03f061e324add55ec01fe003ff80000fff81fc000000009262ccd670303f81f830f19256eaaf600ff001ffc00007ff30f1800000004931666b38181fc0fc1878c92b7557b007f800ff1ffe33ff80000,
0x2498b3359c0c0fe1256eaaf638fff19ffc00007ff30f19ffffc000000000124c599ace0607f092b7557b1c7ff8cff1ffff3ff80000ffffe00000000009262ccd670303f8495baabd8e3ffc663f3f01fffc00007ffff00000000004931666b38181fc24add55ec71fe0031c7ff8cffe00003ffff80000000002498b3359c0c0fe1256eaaf638000018e3ffc67ff00001ffffc000000000124c599ace0607f092b7557b1c00000c71fe0031c7ff8cffe0000000000009262ccd670303f8495baabd803fc007f8ffff9ffc00007fffff1800000004931666b38181fc24add55ec01fe003fc7fffcffe00003ff9878c00000002498b3359c0c0fe1256eaaf600ff001f03fff87f830f19ffc00000000000124c599ace0607f092b7557b007f800f81fe003fc7ff8cffe0000000000009262ccd670303f8495baabd803fc007c000001fe0c3c67ff0000000000004931666b38181fc24add55ec01fe0031c7ff8cffe00003ffffffc00000002498b3359c0c0fe1256eaaf600ff0018e3ffc67ff00001fffc3fe0000000124c599ace0607f092b7557b007f800c71ffe33ff80000fff81e0000000009262ccd670303f8495baabd803fc00638fff19ffc00007ffbaa1800000004931666b38181fc24add55ec01fe0031c7ff8cffe00003ffc055000000002498b3359c0c0fe1256eaaf600ff0018e3ffc67ff00001ffcfc3f8000000124c599ace0607f092b7557b007f800c71ffe33ff80000ffe7e03c00000009262ccd670303f8495baabd803fc00638fff19ffc00007ff2cc1000000004931666b38181fc24add55ec01fe0031c7ff8cffe00003ff9444a00000002498b3359c0c0fe1256eaaf600ff0018e3ffc67ff00001ffc03300000000124c599ace0607f092b7557b007f800c71ffe33ff80000ffe001cc00000009262ccd670303f8495baabd803fc00638fff19fef5ddafff0000000000004931666b38181fc24add55ec01fe0031c7ff8cff1ffe33ff8000000000002498b3359c0c0fe1256eaaf600ff0018e3ffc67f8c0fe1ffc00000000000124c599ace0607f092b7557b007f800c71ffe33fc00000ffe0000000000009262ccd670303f8495baabd803fc00638fff19f7f4cfbfff0000000000004931666b38181fc24add55ec01fe0031c7ff8cefefeabfff8000000000002498b3359c0c0fe1256eaaf600ff0018e3ffc673efff19ffc00000000000124c599ace0607f092b7557b007f800c71ffe339c7ffecffe0000000000009262ccd670303f8495baabd803fc00638fff19bfffccffff0000000000004931666b38181fc24add55ec01fe0031c7ff8cdb3fffffff8000000000002498b3359c0c0fe1256eaaf600ff0018e3ffc66bdfff19ffc00000000000124c599ace0607f092b7557b007f800c71ffe335c7ffdcffe0000000000009262ccd670303f8495baabd803fc00638fff198fffffffff0000000000004931666b38181fc24add55ec01fe0031c7ff8cc7fffe3fff8000000000002498b3359c0c0fe1256eaaf600ff0018e3ffc663f3ff1fffc00000000000124c599ace0607f092b7557b007f800c71ffe331f80000ffe0000000000009262ccd670303f8495baabd803fc00638fff198f3ffe77ff0000000000004931666b38181fc24add55ec01fe0031c7ff8cc71fffffff80000,
0x270303f8495baabd803fc00638000018e3ffc673e2ccd7ffc00000000000138181fc0f3767fb92b7557b007f800c71ffe33ff80000fffffe3000000009c0c0fe079bb3fdc95baabd803fc00638fff19ffc00007ffc0fe000000004e0607f03cdd9fee4add55ec01fe0031c7ff8cffe00003ff9878c0000000270303f81e6ecff7256eaaf600ff0018e3ffc67f8ffff9ffc00000000000138181fc0f3767fb92b7557b007f800c71ffe331f9f80fffe0000000000009c0c0fe079bb3fdc95baabd803fc00638000018e3ffc67ff0000000000004e0607f03cdd9fee4a8000092b7557b007f800c71ffe33ff800000000000270303f81e6ecff7042ea86495baabd803fc00638fff19ffc00000000000138181fc0f3767fb3f1e1ff24add55ec01fe003ff80000ffe61e3000000009c0c0fe079bb3fd9f8f0ff9256eaaf600ff0018e3ffc67ff0000000000004e0607f038e001ccf3767fb92b7557b007f800c71ffe33ff800000000000270000001c0c0fe079bb3fdc95baabd803fc00638fff19ffc00000000000138000000e0607f03cdd9fecfc1878c92b7557b007f800ffe0000000000009c00000070303f81e62ccd7256eaaf600ff0018e3ffc67ff0000000000004e00000038181fc0f31666b3f061e324add55ec01fe003ff8000000000002498b335c95baabd803fc00638fff19fe3fffe7ff00001fff03f80000000124c599ae4add55ec01fe0031c00000c71ffe33fc607f0ffe0000000000009262ccd67e3c3fe495baabd803fc007ff00001ffcc3c67ffc0fe000000004931666b3f1e1ff24add55ec01fe0031c7ff8cffe00003ffe07f000000002498b3359c0c0fe1803fc00638000018e3ffc66bdbaabdffc00000000000124c599ace0607f092b7557b1c7ff8cffe00003ffff800ffffffc000000009262ccd670303f8495baabd8e3ffc67ff00001ffffc007fffff1800000004931666b38181fc24add55ec71ffe33ff80000fff81fc3ffff800]

def hashParent6 : List Nat := [0x50e4b578800000000000005c40000000000006c000001423dc00000102000808007aeb6c001c670a014e0800000000000006ea001feae75f0ab9c40cd5820000000000044de808a5408f05f1974da15933a33,
0x4a0000218000000000000011200000000216cad9f8002b0de81836c55eff0d4142274000731e7000edce70546800fd5f0000d400000145000dd1030000000000007b5fc74c0021e28600000000000000000000000006d220,
0x3d60007c2210000001b3525260000000029a3b994278498288000004103700000000001d56a0d000a700000075c9a11f2622c8034309af0000000000014c001caafc28e94d08071698c918a009362cd913a923b60000019a,
0x3826d838006d4c9c74000490d4cb5800000000000000000004112b22ef1000000000000002541c812c00189000758288000000000000000084d23800000ce48100012a000000002aafec0000047235c000000be650000dd,
0x4c00042a488000000000014c8000c89ec000004bab4400083450000003af3e82e000000000d5decabb2f6410cf000000e31b5b4165e5b54520b366cdc430000007d5598000000011ebdb0000000033c,
0x3c64a23940012c0446e888800000000001a52b6b748c8000000018013014e19cbc8000420015c000000000dab0f000000000030000018b0000002f40033e0001ac8a0000005e00000079ee70b09e4394f9400000,
0x68c6387080000000000000686c0cea96913e25000000076000003e6000000003441f65798ca0e0260000030102c5d4ba14f4960000010d00000000000000000000001e21e800000000140f70de2de0000001e34e000d12a5,
0x7d000e25980cb000f9000000000ddc0000033ac49c936834c000f49d200051000000000da58580000000000342000ed08f8000000000000073c11d0e95f264e4c3c000000c181000000000000000000001a525a,
0xea06487700000000000000000000000000000000016800000000000d6c000000506c9c79e63886a800000000540000004dc0002b8006c831c000000000012907400000000000000000000000000000013600031400000,
0x3ba350608007c0fc80000000044822b10212f694d0af480000002c654e00000000518a88003c2000a1577000000ee90b800000000000006c6f0ccf800118000000005740f008156000000001dc0000018f8000006000c800,
0x396000000007ced757915700000000000000f59010000004b8003aa0000000000000000000000000001828004c68b000000000000000002e20016f0f2000000000001e8001e880014623db83711d6998000000000000039d,
0x12e001558007326913937f692000d58f5140000000003080003e000000258690000000006c39b5a4cc47e25b3a0de434800668000000000008980030a4e64900000000000070121000e380000074aa60fb8000006f1c1004,
0xe8000000000b64000004be000002d700000000000598000979cc00024c0000064c000000006ccfe40000040efe8003455e0b40000000000000000000050591b7d0000000000000000000000,
0x74497019000000000003080b63bc8331d3c4c357fae150245936100346bd4001de0000000021c000e000f9f20000000013100000000000000ba8000000001180022b0000011b0c452a00000000000614002d400000000000,
0x5f6f208e8c01b2680000007e0001fa000510e9de9000000494000005e600000238000e5dfbb207c6000001fd0004dc5f800000001bb2091ce000001d1000189ee0523be588000005da0000000000052dc5000000000001e0,
0x4700020400000000000000000420000000000034824cb38002410000000000000000082800000000fc1b049c001e4967000000000004ae63c3b059000000001ac000000001c94ca0000034b000000000005285394dbb3,
0x42ce041f0000000006d8007960483f1030007bcaa0001daf4d6404c430aa014800000a9800000000f15c88870001747480000000000000000264f88003b03f581048000000000004f2124001a1000000bfb15,
0x5f4000000000002e4003e828c08dae1960d858d762f9520000001a9000000000007c2cc8a611e054068ca80056e001af18d000001ca0b20bc7a0000003fc7340000000043c0000000000000000000fd5dc2a927e095e6abd,
0x608dcd6d00065a00000000000000000000000000000045a00000000000000002f701ceb400311028f50000000003f800000048000001f9000001aa0007560000000056c00000000000000003b122a00000000000000002d3,
0x7c42a8000000001c80000000073c002d62e4001e009e1382680000000038c000000000000000019c00111c007d600000000018ccd383a12362b800000000fb5c580000000000039000001b03ea452f7daa82b6a2e34002dc,
0xff70883c0000000064800246000000000000b000175adf45c8011aae9568001561b902e604001522b200000000000000000d30005f40000000000000000000e58b5000000001550342cadf0000000009fd61000,
0x20e961d49737307fd5180053c0b59486348a62186187000001ef2864487a80000000070c378006f6cb85280000000000000000984f800000000000000000000003f3000f600000052c000000fa000b0c0000000000000000,
0x3da00000000000000001be06e0000000000000013800560ef02e34f5921fc000007200000031b588099733ec35cfa5d60cc6be6d926ab22e08c455a7c000000c313e63400000284000a447628e44a644298d00b40019d16e,
0x782a2c712d84fa000ed3210000013f08d2142f12520a1d400000000748000640006b4908bb98a3ae0000000063c240000000000000007900000000000000000003ff3060000000000000000038000000001511660b12ca56,
0xcc000000ed8a40000008e800000376344000000000000000047e000003ce63870800000000000000003ec9540000000000000000000020000000000009a3cc000001b08001860000004a05e03c00000,
0x304f74cd800000ba1ac00000000000000406a3ddf3b05c62b11a21213a101448cf000d399e9b76da2dc0000021c000000000009d000000776d4127a4324eb2d3b264488138380d5000670902bc000cd50880018c00000000,
0x5800014b80000000000000176571f880000000000000000000000b50000000000053e000002ef07a4a00000a0000014000053a000000000000000026a000000a013b5487b0e281d7ece1c0c2c7084868842b14ea888033ca,
0x436460058857aa044000006de2a00000078ec5d24a0538e104a50c235ade0000b64f4598000004d25680028d000000003590000018c000160e989c9762923cc36800316ed5b135664abf51da0100000094800000631dfac5,
0x46e830ae891000001b38734bc1d4001e30ca000000000008bdc1855000001bf34d220001678ca0dc00800000000180002a12c0000002603f600000000000000330000000000017e4e2000000150000017b1e509e00196190,
0x676000441f30009dc58800000b547b3ef5c05b0a982e0000000000010000000000000721f72831f2000000003a8ad478000000000be000000000000000004f1150000009bce00000000000008b0009ad0c92a33200056800,
0x266134fe282000001a39d900000000135000000003bd06a0000000059400000232000001cd00059a00000000000ff95cbb21be001dc86843e0000000000000000000460dc8000000001110a033000c248d3132180c55f800,
0x2466d0000d600000000168000b941d00027abd1b2bf8654c38f09bd1524e19138614800000000000000001fa0000000000000000000000670248003a30000000008e370001cf80000200000000174001b71bf2f464c002e4]

def keysParent7 : List Nat := [0x9262ccd670303f8600ff001a57feaf7c7cf0e7ffc00000000000000000004931666b38181fc24add55ec71ffe33ff80000ffffe000000000000000002498b3359c0c0fe0da91550e00ff001f1f3c39fff0000000000000000000124c599ace0607f06d48aa87007f800c71ffe33ff800000000000000000009262ccd670303f81ff00fff256eaaf7c7cf0e7ffc00000000000000000004931666b38181fc0fc1878c92b7557b007f800ffe00000000000000000002498b3359c0c0fe071c0039c95baabd803fc007ff0000000000000000000107061e324add55ec01fe0031f9f80fdb3a6653ff8000000000000000000083830f1879bb3fdc95baabd803fc007c0fffe1ffc000000000000000000041c1878c3cdd9fee4add55ec01fe0031f9f80fffe000000000000000000020e0c3c61c0c0fe1803fc00695ffabdb674cca7ff0000000000000000000107061e30e0607f092b7557b007f800fb3a7fd3ff8000000000000000000083830f1870303f836a45543803fc006d9d3329ffc000000000000000000041c1878c38181fc0ff807ff92b7557b6ce9994ffe000000000000000000020e0c3c61c0c0fe079bb3fde00ff001a57feaf7ff0000000000000000000107061e30e0607f03cdd9fedb522aa1c01fe003ff8000000000000000000083830f1870303f81e6ecff67fc03ffc95baabdffc000000000000000000041c1878c24c599af007f800c7e7e03f4affd5effe000000000000000000020e0c3c61262ccd7256eaaf600ff0018fcfc07fff0000000000000000000107061e30931666b6d48aa87007f800c7e7e03fff8000000000000000000083830f18498b3359ff00fff256eaaf63f3f01fffc000000000000000000041c1878c24c599ace0607f0c01fe003b57faa1ffe000000000000000000020e0c3c61262ccd670303f8495baabdf03fc007ff0000000000000000000107061e30931666b38181fc24add55ee4dfe003ff8000000000000000000083830f18498b3359c0c0fe1256eaaf700ffcc1ffc000000000000000000041c1878c24c599ace0607f092b01543007f800ffe000000000000000000020e0c3c61262ccd670303f849530a19803fc007ff0000000000000000000107061e30931666b38181fc0ff807ff6d48aa87ff8000000000000000000083830f18498b0001c0c0fe1256eaaf600ff001ffc00000000000000000004131600b07061e324add55ec01fe0031f9f80fffe00000000000000000002098b00583830f1870303f8495baabd803fc007ff00000000000000000001001ffffc931666b38181fc24add55ec01fe003e3e7873000000000000000800ffffe498b3359c0c0fe1256eaaf600ff0018e3ffc60000000000000004007ffff07061e30e0607f092b7557b007f800db3a6650000000000000002003ffff83830f1870303f81e6ecff7256eaaf600ff000000000000000001001ffffc1c1878c24c599ae4add55ec01fe0031f9f80f000000000000000800ffffe0e0c3c61262ccd670303f8600ff001a57feaf0000000000000004007ffff07061e30931666b38181fc24add55ec01fe000000000000000002003ffff83830f18498b3359c0c0fe0da91550e00ff000000000000000001001ffffc1c1878c24c599ace0607f03fe01ffe4add55e,
0x2003ffff83830f1870303f81e6ecff7256eaaf600ff001ffc000000000001001ffffc1c1878c24c599ae4add55ec01fe0031f9f80fffe000000000000800ffffe0e0c3c61262ccd670303f8600ff001a57feaf7ff0000000000004007ffff07061e30931666b38181fc24add55ec01fe003ffff80000000002003ffff83830f18498b3359c0c0fe1256eaaf600ff001fff03f800000001001ffffc1c1878c24c599ace0607f092b7557b007f800ffe61e300000000800ffffe0e0c3c61262ccd670303f8495baabd803fc007ff0000000000004007ffff07061e30931666b38181fc24add55ec01fe003e07fff000000002003ffff83830f18498b3359c0c0fe1256eaaf600ff0018fcfc0780000001001ffffc1c1878c24c599ace0607f092b7557b007f800c71ffe300000000800ffffe0e0c3c61262ccd670303f8495baabd803fc00600ffffe00000004007ffff07061e30931666b38181fc24a8000092b7557b007f80000000002003ffff83830f18498b3359c0c0fe0da91550e00ff001ffc000000000001001ffffc1c1878c24c599ace0607f03fe01ffe4add55effe000000000000800ffffe0e0c3c61262ccd670303f81f8f0ff9256eaaf600ff00000000004007ffff07061e30931666b38181fc0e07ffff92b7557b007f80000000002003ffff83830f18498b3359c00000070303f8495baabd803fc0000000001001ffffc1c1878c24c00000931666b38181fc24add55ec01fe0000000000800ffffe0e0c3c610000cc0498b3359c0c0fe1256eaaf600ff00000000004007ffff07061e30404055024c599ace0607f092b7557b007f80000000002003ffff83830f180e3ffff9262ccd670303f8495baabd803fc0000000001001ffffc021444a07061e30931666b38181fc24add55ec01fe0000000000800cf0e60e0c3c61262ccd670303f8495baabd803fc007ff000000000000400607f007061e30931666b38181fc24add55ec01fe003ff800000000000200303f8000ffffe0e0c3c61262ccd670303f8495baabd803fc000000000100181e00931666b38181fc24add55ec01fe0031c7ff8cffe000000000000800c0f000e0c3c61262ccd670303f8495baabd803fc007ff0000000000004005d55e07061e30931666b38181fc24add55ec01fe003ff8000000000002002eaaf000ffffe0e0c3c61262ccd670303f8495baabd803fc00000000010007e03c1c1878c24c599ace0607f092b7557b007f800ffe0000000000008002ccd60e0c3c61262ccd670303f8495baabd803fc007ff0000000000004001666b001ffffc1c1878c24c599ace0607f092b7557b007f8000000000200003ff83830f18498b3359c0c0fe1256eaaf600ff001ffc000000000001000011001c1878c24c599ace0607f092b7557b007f800ffe0000000000000000000270303f8495baabd803fc006d9d3329f1f3c39fff0000000000000000000138181fc24add55ec01fe0031c7ff8cdb3a6653ff800000000000000000009c0c0fe079bb3fdc95baabd803fc007c7cf0e7ffc00000000000000000004e0607f03cdd9fee4add55ec01fe0031c7ff8cffe00000000000000000002498b335c95baabd803fc0063f3f01ff1f3c39fff0000000000000000000124c599ae4add55ec01fe0031c7ff8cc7e7e03fff80000,
0x20e0c3c612600cc0498b3359c0c0fe1256eaaf600ff001ffc00000000000107061e30930000024c599ae4add55ec01fe0031f9f80fffe00000000000083830f1849800001262ccd670303f8600ff001a57feaf7ff00000000000041c1878c24c00000931666b38181fc24add55ee4dfe003ff80000000000020e0c3c612600000498b3359c0c0fe0da91550e00ff001ffc00000000000107061e30930000024c599ace0607f03fe01ffe4add55effe00000000000083830f1848083341262ccd670303f8495baabd803fc007ff00000000000041c1878c20059980931666b38181fc24add55ec01fe003ff80000000000020e0c3c610000cc0498b335c95baabd803fc0063f3f01fffc00000000000107061e30800066024c599ace0607f0c01fe0034affd5effe00000000000083830f1840003301262ccd670303f8495baabdc03ff307ff00000000000041c1878c20001980931666b38181fc1b522aa1c01fe003ff80000000000020e0c3c610000cc0498b3359c0c0fe07fc03ffc95baabdffc00000000000107061e305c587dc24c599ace0607f092b7557b007f800ffe00000000000083830f18242c2ae1262ccd670303f8495baabd803fc007ff00000000000041c1878c10101540e0607f092b7557b007f800db3a6653ff80000000000020e0c3c608080aa070303f81e6ecff7256eaaf600ff001ffc00000000000107061e30404055034d59dece0607f092b7557b007f800ffe00000000000083830f1820202a81262ccd7256eaaf600ff0018fcfc07fff00000000000041c1878c10101540931666b3f1e1ff24add55ec01fe003ff80000000000020e0c3c608080aa0498b3359c0c0fe12540000600ff001ffc00000000000107061e30404055024c599ace0607f03fe01ffe4add55effe00000000000083830f180fc00079262ccd670303f8495baabd803fc007ff00000000000041c1878c07871f38931666b38181fc24add55ec01fe003ff80000000000020e0c3c6038ffffe498b3359c0c0fe1256eaaf600ff001ffc00000000000107001e00931666b38181fc24add55ec01fe003ff80000fff81fc000000008262c0160e0c3c61c0c0fe1256eaaf600ff0018fcfc07fff0000000000004131600b07061e30931666b92b7557b007f800c7e7e03fff8000000000002098b00583830f18498b3359c0c0fe1256eaaf600ff001ffc00000000000104059820931666b38181fc24add55ec01fe0031c7ff8cffe0000000000008202cc100e0c3c61262ccd670303f8495baabd803fc007ff0000000000004021444a24c599ace0607f092b7557b007f800f8f9e1cfff8000000000002010a2251262ccd670303f8495baabd803fc00638fff19ffc000000000001008511281c1878c24c599ae4add55ec01fe0031f9f80fffe000000000000804288940e0c3c61262ccd670303f81ff00fff256eaaf7ff0000000000004021444a07061e30404055024c599ace0607f0c01fe003ff8000000000002010000003830f18498b3359c0c0fe1256eaaf600ff001ffc000000000001001ffffc931666b38181fc24add55ec01fe003e3e7873ffe000000000000800ffffe498b3359c0c0fe1256eaaf600ff0018e3ffc67ff0000000000004007ffff07061e30e0607f092b7557b007f800db3a6653ff80000,
0x20e0c3c61262ccd670303f849500001256eaaf600ff001ffcc3c60000000107061e30931666b38181fc2405d55092b7557b007f800ffe00000000000083830f18498b3359c0c0fe1054e807495baabd803fc007ff00000000000041c1878c24c599ace0607f0821754324add55ec01fe003ff80000000000020e0c3c61262ccd670303f836afffff256eaaf600ff001ffc00000000000107061e30931666b38181fc1b522aa1c01fe003ff80000ffffe000000000083830f18498b3359c0c0fe0da91550e00ff001ffc00007ffc0fe0000000041c1878c24c599ace0607f06d48aa87007f800ffe00003ff9878c000000020e0c3c61262ccd670303f836a45543803fc007c0fffe1ffc00000000000107061e30931666b38181fc1b522aa1c01fe0031f9f80fffe00000000000083830f18498b3359c0c0fe0da91550e00ff0018e3ffc67ff00000000000041c1878c24c599ace0607f03fe01ffe4add55effe00003ffe07f0000000020e0c3c61262ccd670303f81ff00fff256eaaf7ff00001ffcc3c60000000107061e30931666b38181fc0ff807ff92b7557b1f9f80fffe00000000000083830f18498b3359c0c0fe07fc03ffc9500001256eaaf7ff00000000000041c1878c24c599ace0607f03f1e1ff3007f800d2bff57bff80000000000020e0c3c61262ccd670303f81f8f0ff8da91550e00ff001ffc00000000000107061e30931666b38181fc0fc787fc3fe01ffe4add55effe00000000000083830f18498b3359c0c0fe07e0c3c6495baabd803fc007ff00000000000041c1878c24c599ace0607f03f0000024add55ec01fe003ff80000000000020e0c3c61262ccd670303f81e6c0fe1256eaaf600ff001ffc00000000000107061e30931666b38181fc0e38007392b7557b007f800ffe00000000000083830f18498b3359c0c0fe0713a3fd495baabd803fc007ff00000000000041c1878c24c599ace0607f0381ffffe4add55ec01fe003ff80000000000020e0c3c61262ccd670300001c0c0fe1256eaaf600ff001ffc00000000000107061e30931666b38001e00e0607f092b7557b007f800ffe00000000000083830f18498b3359c000001256eaaf600ff001ffc00007ffc0fe0000000041c1878c24c599ace00000092b7557b007f800c7e7e03fff80000000000020e0c3c61262ccd670000001c0c0fe1803fc00695ffabdffc00000000000107061e30931666b38000000e0607f0bab7557b007f800ffe00000000000083830f18498b3359c00000070303f8495baabdf03fc007ff00000000000041c1878c24c599ace00000038181fc24add55ec01fe003ffe07f0000000020e0c3c61262ccd670000001c0c0fe1256eaaf600ff001ffc00000000000107061e30931666b38000000e0607f06d48aa87007f800ffe00000000000083830f18498b3359c00000070303f81ff00fff256eaaf7ff00000000000041c1878c24c599ac9f1878c38181fc24add55ec01fe003ff80000000000020e0c3c61262ccd64e0c3f61c0c0fe1256eaaf600ff001ffc00000000000107061e30931600038181fc24add55ec01fe003ff80000ffffe000000000083830f18498b0001262ccd670303f8495baabd803fc007ff00000000000041c1878c24c41820931666b38181fc24add55ec01fe003ff80000,
0x20e0c3c61262ccd670303f8495baabd8e3ffc67ff00001ffffc000000000107061e30931666b38181fc24add55ec71ffe33e07fff0ffe00000000000083830f18498b3359c0c0fe1256eaaf600ff001fff03f87ffff000000000041c1878c24c599ace0607f092b7557b007f800ffe61e33ffff800000000020e0c3c61262ccd670303f8495baabd803fc007ff30f19fff03f80000000107061e30931666b38181fc24add55ec01fe003ff80000ffffffc0000000083830f18498b3359c0c0fe1256eaaf600ff001ffc00007fffff18000000041c1878c24c599ace0607f092b7557b007f800ffe00003fff87fc000000020e0c3c61262ccd670303f8495baabd803fc007ff00001fff03f80000000107061e30931666b38181fc24add55ec01fe003ff80000fff01540000000083830f18498b3359c0c0fe1256eaaf600ff001ffc00007ff3f01e000000041c1878c24c599ace0607f092b7557b007f800ffe00003ff9444a000000020e0c3c61262ccd670303f8495baabd803fc007ff00001ffc03300000000107061e30931666b38181fc24add55ec01fe003fdebbb5ffe00000000000083830f18498b3359c0c0fe1256eaaf600ff001fe3fffe7ff00000000000041c1878c24c599ace0607f092b7557b007f800f81fe003ff80000000000020e0c3c61262ccd670303f8495baabd803fc007c000001ffc00000000000107061e30931666b38181fc24add55ec01fe003bfbfaafffe00000000000083830f18498b3359c0c0fe1256eaaf600ff001c9bfc007ff00000000000041c1878c24c599ace0607f092b7557b007f800e01ff983ff80000000000020e0c3c61262ccd670303f8495baabd803fc006ffff33fffc00000000000107061e30931666b38181fc24add55ec01fe0036cfffffffe00000000000083830f18498b3359c0c0fe1256eaaf600ff001a57fc007ff00000000000041c1878c24c599ace0607f092b7557b007f800d01ff543ff80000000000020e0c3c61262ccd670303f8495baabd803fc0063ffffffffc00000000000107061e30931666b38181fc24add55ec01fe0031fff80fffe00000000000083830f18498b3359c0c0fe1256eaaf600ff0018fcffc7fff00000000000041c1878c24c599ace0607f092b7557b007f800c7e7e03fff80000000000020e0c3c61262ccd670303f8495baabd803fc0063f00001ffc00000000000107061e30931666b38181fc24add55ec01fe0031c00000ffe00000000000083830f18498b3359c0c0fe1256eaaf600ff00181c3c01fff00000000000041c1878c24c599ace0607f092b7557b007f800c09ff12bff80000000000020e0c3c61262ccd670303f8495baabd803fc00600fffffffc00000000000107061e30931666b38181fc24add55ebab81fc3007f800ffe00000000000083830f18498b3359c0c0fe1256eaaf4bd30f19803fc007ff00000000000041c1878c24c599ace0607f092b740024add55ec01fe003ff80000000000020e0c3c61262ccd670303f849580aa1803fc007ff00001fff03f80000000107061e30931666b38181fc24ac055092b7557b007f800ffe00000000000083830f18498b3359c0c0fe1254c286600ff001ffc00007ff30f18000000041c1878c24c599ace0607f092a614324add55ec01fe003ff80000,
0x220202a81262ccd670303f8495baabd803fc007c7cf0e7ffc00000000000110101540931666b38181fc24add55ec01fe0031c7ff8cffe00000000000083830f1870303f8495baabd803fc006d9d3329ffc00007ffff000000000041c1878c38181fc24add55ec01fe0036ce9994ffe00003ffe07f0000000020e0c3c61c0c0fe1256eaaf600ff001b674cca7ff00001ffcc3c60000000107061e30e0607f092b7557b007f800db3a6653e07fff0ffe00000000000083830f1870303f8495baabd803fc0063f3f01fb674cca7ff00000000000041c1878c38181fc24add55ec01fe0031c7ff8cdb3a6653ff80000000000020e0c3c61c0c0fe12540000495baabd803fc006d9d3329ffc00000000000107061e30e0607f03f1e1ff24add55ec01fe0036ce9994ffe00000000000083830f1870303f81e6ecff7256eaaf600ff001ffc00007ffff000000000041c1878c38181fc0f3767fb92b7557b007f800ffe00003ffe07f0000000020e0c3c61c0c0fe079bb3fdc95baabd803fc007ff00001ffcc3c60000000107061e30e0607f03cdd9fee4add55ec01fe003e07fff0ffe00000000000083830f1870303f81e6ecff7256eaaf600ff0018fcfc07fff00000000000041c1878c38181fc0f3767fb92b7557b007f800c71ffe33ff80000000000020e0c3c61c0c0fe079bb3fdc9500001256eaaf600ff001ffc00000000000107061e30e0607f03cdd9fecfc787fc92b7557b007f800ffe00000000000083830f1870000001c0c0fe1256eaaf600ff001b674cca7ff00000000000041c1878c38000000e0607f03cdd9fee4add55ec01fe003ff80000000000020e0c3c61c00000070303f81e62ccd7256eaaf600ff001ffc00000000000107061e30931666b92b7557b007f800f81fffc3ff80000fff81fc0000000083830f18498b335c95baabd803fc0063f3f01fffc00007ffff000000000041c1878c24c599ae4add55ec01fe0031f9f80fffe00003ffe07f0000000020e0c3c61262ccd7256eaaf600ff0018fcfc07fff00001ffcfc078000000107061e30931666b92b7557b007f800c7e7e03fff80000ffe61e30000000083830f18498b335c95baabd803fc0063f3f01ff03fff87ff00000000000041c1878c24c599ae4add55ec01fe0031f9f80fc7ffe03fff80000000000020e0c3c61262ccd7256eaaf600ff0018fcfc07e3f3ff1fffc00000000000107061e30931666b92b7557b007f800c7e000031f9f80fffe00000000000083830f18498b335c95baabd803fc00638fff198fcfc07fff00000000000041c1878c24c599ae4a8000092b7557b007f800c7e7e03fff80000000000020e0c3c61262ccd7054e807495baabd803fc0063f3f01fffc00000000000107061e30931666b3f1e1ff24add55ec01fe003ff80000fff81fc0000000083830f18498b3359f8f0ff9256eaaf600ff001f03fff87ff00000000000041c1878c24c599acfc787fc92b7557b007f800c7e7e03fff80000000000020e0c3c61262ccd670303f8600ff001a57feaf7ff00001fff03f80000000107061e30931666b38181fc3007f800d2bff57bff80000ffe61e30000000083830f18498b3359c0c0fe1803fc0063f3f01fa57feaf7ff00000000000041c1878c24c599ace0607f092b7557be07fff0ffe00003ffff800,
0x800ffffe0e0c3c61262ccd670303f81c0fffff256eaaf600ff001ffc00004007ffff07061e30931666b38000000e0607f092b7557b007f800ffe00002003ffff83830f1849800001262ccd670303f8495baabd803fc007ff00001001ffffc1c1878c20001980931666b38181fc24add55ec01fe003ff80000800ffffe0e0c3c608080aa0498b3359c0c0fe1256eaaf600ff001ffc00004007ffff07061e301c7ffff24c599ace0607f092b7557b007f800ffe00002003ffff804288940e0c3c61262ccd670303f8495baabd803fc007ff000010019e1cc1c1878c24c599ace0607f092b7557b007f800ffe00003ff9878c800c0fe0003ffff83830f18498b3359c0c0fe1256eaaf600ff001ffc00004006078007061e30931666b38181fc24add55ec01fe0031c7ff8cffe00002002eaaf000ffffe0e0c3c61262ccd670303f8495baabd803fc007ff000010007e03c1c1878c24c599ace0607f092b7557b007f800ffe00003ffe07f08002ccd6003ffff83830f18498b3359c0c0fe1256eaaf600ff001ffc0000400007ff07061e30931666b38181fc24add55ec01fe003ff80000ffffe002000022003830f1840003301262ccd670303f8495baabd803fc007ff00001000011001c1878c10101540931666b38181fc24add55ec01fe003ff8000080000880010a22503830f18498b3359c0c0fe1256eaaf600ff001ffc00000000000124c599ace0607f092b7557b007f800f8f9e1cfff80000ffffe00000000009262ccd670303f8495baabd803fc007c7cf0e7ffc00007ffc0fe000000004931666b38181fc24add55ec01fe003e07fff0f8f9e1cfff8000000000002498b3359c0c0fe1256eaaf600ff0018fcfc07fc7cf0e7ffc00000000000124c599ace0607f092b7557b007f800c71ffe33ff80000fffffe3000000009262ccd670303f8495baabd803fc00638fff19ffc00007ffc0fe000000004931666b38181fc24add55ec01fe0031c7ff8cffe00003ff9878c00000002498b3359c0c0fe1256eaaf600ff0018e3ffc67f8ffff9ffc00000000000124c599ace0607f092b7557b007f800c71ffe331f9f80fffe0000000000009262ccd670303f8495baabd803fc00638000018e3ffc67ff0000000000004931666b38181fc24a8000092b7557b007f800f8f9e1cfff8000000000002498b3359c0c0fe12540000495baabd803fc00638fff19ffc00000000000124c599ace0607f0821754324add55ec01fe0031c7ff8cffe0000000000009262ccd670303f81f8f0ff9256eaaf600ff001ffc00007ff30f1800000004931666b38181fc0fc787fc92b7557b007f800c71ffe33ff8000000000002498b3359c0c0fe071c0039c95baabd803fc00638fff19ffc00000000000124c599ace00000038181fc24add55ec01fe003e3e7873ffe0000000000009262ccd670000001c0c0fe1256eaaf600ff0018e3ffc67ff0000000000004931666b38000000e0607f03f061e324add55ec01fe003ff800000000000249800001262ccd670303f8495baabd803fc007c7cf0e7ffc00000000000124c00000931666b38181fc24add55ec01fe0031c7ff8cffe00000000000090000cc0498b3359c0c0fe1256eaaf600ff001f1f3c39fff0000000000004800066024c599ace0607f092b7557b007f800c71ffe33ff80000,
0x83830f1820202a81262ccd670303f8495baabd803fc007ff00001ffe02a841c1878c10101540931666b38181fc24add55ec01fe003ff80000ffe61e320e0c3c608080aa0498b3359c0c0fe1256eaaf600ff001f03fff87ff0000107061e30404055024c599ace0607f092b7557b007f800efefeabfff8000083830f1820202a81262ccd670303f8495baabd803fc00680ffaa1ffc000041c1878c10101540931666b38181fc24add55ec01fe0031f9f80fffe000020e0c3c608080aa0498b3359c0c0fe1256eaaf600ff0018e3ffc67ff0000107061e30404055024c599ace0607f03f1e1ff24add55ec01fe003ff8000083830f1820202a81262ccd670000001c0c0fe1256eaaf600ff001ffc000041c1878c10101540930000024c599ace0607f092b7557b007f800ffe000020e0c3c608080aa040003301262ccd670303f8495baabd803fc007ff0000107061e30404055017161f70931666b38181fc24add55ec01fe003ff8000083830f180fc00079262ccd670303f8495baabd803fc007c0fffe1ffc00004131600b07061e30931666b38181fc24add55ec01fe0031f9f80fffe00002080b30403830f18498b3359c0c0fe1256eaaf600ff0018e3ffc67ff00001008511281c1878c24c599ace0607f092b7557b007f800ffe00003ffff800804288940e0c3c61262ccd670303f8495baabd803fc007ff00001fff03f84021444a07061e30931666b38181fc24add55ec01fe003ff80000ffe61e32010a22503830f18498b3359c0c0fe1256eaaf600ff001ffc00007ff28895008511281c1878c24c599ace0607f092b7557b007f800ff7aeed7ff80000804288940e0c3c61262ccd670303f8495baabd803fc007c0fffe1ffc00004021444a07061e30931666b38181fc24add55ec01fe0031f9f80fffe00002010a22503830f18498b3359c0c0fe1256eaaf600ff0018e3ffc67ff00001008511281c1878c24c599ace0607f092b7557b007f800c09ff12bff80000804288940e0c3c61262ccd670303f81f8f0ff9256eaaf600ff001ffc00004021444a07061e30931666b38181fc0e2747fa92b7557b007f800ffe00002010a22503830f18498b3359c00000070303f8495baabd803fc007ff00001008511281c1878c07871f38931666b38181fc24add55ec01fe003ff80000804000000e0c3c61262ccd670303f849500001256eaaf600ff001ffc00004020000007061e30930000024c599ace0607f092b7557b007f800ffe000020100000004288940e0c3c61262ccd670303f8495baabd803fc007ff00001001ffffc1c1878c24c599ace0607f092b7557b007f800ffe00003ffff800800ffffe0e0c3c61262ccd670303f8495baabd803fc007ff00001fff03f84007ffff07061e30931666b38181fc24add55ec01fe003ff80000ffe61e32003ffff83830f18498b3359c0c0fe1256eaaf600ff001f03fff87ff00001001ffffc1c1878c24c599ace0607f092b7557b007f800c7e7e03fff80000800ffffe0e0c3c61262ccd670303f8495baabd803fc00638fff19ffc00004007ffff07061e30931666b38181fc24add55ec01fe003007ffffffe00002003ffff83830f18498b3359c0c0fe12540000495baabd803fc007ff00001001ffffc1c1878c24c599ace0607f03f1e1ff24add55ec01fe003ff80000,
0x83830f18498b3359c00000070303f8495baabd803fc0063ffffffffc000041c1878c24c599ace00000038181fc24add55ec01fe0031f9f80fffe000020e0c3c61262ccd670000001c0c0fe1256eaaf600ff0018e3ffc67ff0000107061e30931666b38000000e0607f092a000024add55ec01fe003ff8000083830f18498b3359c00000070303f81f8f0ff9256eaaf600ff001ffc000041c1878c24c599ace00000038181fc0fc1878c92b7557b007f800ffe000020e0c3c61262c000498b3359c0c0fe1256eaaf600ff001ffc00007ffff00107061e30931060824c599ace0607f092b7557b007f800ffe00003ff9878c83830f1849803301262ccd670303f8495baabd803fc007ff00001fff03f841c1878c24c00000931666b38181fc24add55ec01fe003ff80000ffffe0020e0c3c612600000498b3359c0c0fe1256eaaf600ff001ffc00007ffc0fe107061e30930000024c599ace0607f092b7557b007f800ffe00003ff9878c83830f1849800001262ccd670303f8495baabd803fc007c0fffe1ffc000041c1878c24c00000931666b38181fc24add55ec01fe003937f800ffe000020e0c3c612600000498b3359c0c0fe1256eaaf600ff001b67fffffff0000107061e30930000024c599ace0607f092b7557b007f800c7e7e03fff8000083830f1849800001262ccd670303f8495baabd803fc00638fff19ffc000041c1878c24c00000931666b38181fc24a8000092b7557b007f800ffe000020e0c3c612600000498b3359c0c0fe07e3c3fe495baabd803fc007ff0000107061e30930000024c599ace0607f03cd81fc24add55ec01fe003ff8000083830f1849800001262ccd670000001c0c0fe1256eaaf600ff001ffc000041c1878c24c00000931666b27c61e30e0607f092b7557b007f800ffe000020e0c3c612020cd0498b3359c0c0fe07e3c3fe495baabd803fc007ff0000107061e30801666024c599ace0607f092b7557b007f800f81fffc3ff8000083830f1840003301262ccd670303f8495baabd803fc007ff00001ffffc0041c1878c20001980931666b38181fc24add55ec01fe003ff80000fff81fc20e0c3c610000cc0498b3359c0c0fe1256eaaf600ff001ffc00007ff30f1907061e30800066024c599ace0607f092b7557b007f800ffe00003ff8066083830f1840003301262ccd670303f8495baabd803fc007c0fffe1ffc000041c1878c20001980931666b38181fc24add55ec01fe003807fe60ffe000020e0c3c610000cc0498b3359c0c0fe1256eaaf600ff001bfffccffff0000107061e30800066024c599ace0607f092b7557b007f800c7e7e03fff8000083830f1840003301262ccd670303f8495baabd803fc00638fff19ffc000041c1878c20001980931666b38181fc24a8000092b7557b007f800ffe000020e0c3c610000cc0498b3359c0c0fe07e3c3fe495baabd803fc007ff0000107061e30800066024c599ace00000038181fc24add55ec01fe003ff8000083830f1840003301262ccd64e0c3f61c0c0fe1256eaaf600ff001ffc000041c1878c12161570931666b38181fc0fc787fc92b7557b007f800ffe000020e0c3c608080aa0498b3359c0c0fe1256eaaf600ff001ffc00007ffff00107061e30404055024c599ace0607f092b7557b007f800ffe00003ffe07f0,
0x83830f18498b3359c0c0fe1256eaaf600ff0018fcfc07e3f3ff1fffc000041c1878c24c599ace0607f092b7557b007f800c7e000031f9f80fffe000020e0c3c61262ccd670303f8495baabd803fc00638fff19ffc00007fffff1907061e30931666b38181fc24add55ec01fe0031c7ff8cffe00003ffe07f083830f18498b3359c0c0fe1256eaaf600ff0018e3ffc67f8ffff9ffc000041c1878c24c599ace0607f092b7557b007f800c71ffe331f9f80fffe000020e0c3c61262ccd670303f8495baabd803fc00638000018e3ffc67ff0000107061e30931666b38181fc24add00092b7557b007f800ffe00003ffff80083830f18498b3359c0c0fe125602a8495baabd803fc007ff00001fff03f841c1878c24c599ace0607f092a614324add55ec01fe003ff80000ffe61e320e0c3c61262ccd670303f849500001256eaaf600ff001ffc00007ffff00107061e30931666b38181fc24a8000092b7557b007f800ffe00003ffe07f083830f18498b3359c0c0fe12540000495baabd803fc007ff00001ffcc3c641c1878c24c599ace0607f092a000024add55ec01fe003e07fff0ffe000020e0c3c61262ccd670303f849500001256eaaf600ff001a57fc007ff0000107061e30931666b38181fc24a8000092b7557b007f800c7e7e03fff8000083830f18498b3359c0c0fe12540000495baabd803fc00638fff19ffc000041c1878c24c599ace0607f092a000024add55ebab81fc3007f800ffe000020e0c3c61262ccd670303f849500001256eaaf4bd30f19803fc007ff0000107061e30931666b38181fc2405d55092b7557b007f800f81fffc3ff8000083830f18498b3359c0c0fe1054e807495baabd803fc0063f3f01fffc000041c1878c24c599ace0607f0821754324add55ec01fe0031c7ff8cffe000020e0c3c61262ccd670303f836afffff2540000495baabd803fc007ff0000107061e30931666b38181fc0fc787fc92b7557b007f800ffe00003ffff80083830f18498b3359c0c0fe07e3c3fe495baabd803fc007ff00001fffc3fe41c1878c24c599ace0607f03f1e1ff24add55ec01fe003ff80000fff81fc20e0c3c61262ccd670303f81f8f0ff9256eaaf600ff001fe3fffe7ff0000107061e30931666b38181fc0fc787fc92b7557b007f800f81fffc3ff8000083830f18498b3359c0c0fe07e3c3fe495baabd803fc0063f3f01fffc000041c1878c24c599ace0607f03f1e1ff24add55ec01fe0030387803ffe000020e0c3c61262ccd670303f81f8f0ff92540000495baabd803fc007ff0000107061e30931666b38181fc0fc000003f1e1ff24add55ec01fe003ff8000083830f18498b3359c0c0fe071c0039c95baabd803fc00638fff19ffc000041c1878c24c599ace06000038181fc24add55ec01fe003ff80000ffffe0020e0c3c61262ccd670003c01c0c0fe1256eaaf600ff001ffc00007ff30f1907061e30931666b38000000e0607f092b7557b007f800ffe00003ffff80083830f18498b3359c00000070303f8495baabd803fc007ff00001fff03f841c1878c24c599ace00000038181fc24add55ec01fe003ff80000ffe61e320e0c3c61262ccd670000001c0c0fe1256eaaf600ff001f03fff87ff0000107061e30931666b38000000e0607f092b7557b007f800f81fe003ff80000,
0x83830f18498b3359c0c0fe1256eaaf600ff001ffc00007ffff001ffffff841c1878c24c599ace0607f092b7557b007f800ffe00003ffff800fffffe320e0c3c61262ccd670303f8495baabd803fc007ff00001fff03f87fffffe107061e30931666b38181fc24add55ec01fe003ff80000fff81fc3ffff80083830f18498b3359c0c0fe1256eaaf600ff001ffc00007ffc0fe1fffc3fe41c1878c24c599ace0607f092b7557b007f800ffe00003ff9878cfffffe320e0c3c61262ccd670303f8495baabd803fc007ff00001ffcc3c67ffff00107061e30931666b38181fc24add55ec01fe003ff80000ffe61e33fff87fc83830f18498b3359c0c0fe1256eaaf600ff001ffc00007ff30f19fff03f841c1878c24c599ace0607f092b7557b007f800f81fffc3ff80000ffffffc20e0c3c61262ccd670303f8495baabd803fc007c0fffe1ffc00007ffc0fe107061e30931666b38181fc24add55ec01fe003e07fff0ffe00003ff9878c83830f18498b3359c0c0fe1256eaaf600ff001f03fff87f8ffff9ffc000041c1878c24c599ace0607f092b7557b007f800f8000003e07fff0ffe000020e0c3c61262ccd670303f8495baabd803fc0063f3f01fffc00007ffff00107061e30931666b38181fc24add55ec01fe0031f9f80fffe00003ffe07f083830f18498b3359c0c0fe1256eaaf600ff0018fcfc07fff00001ffcfc07c1c1878c24c599ace0607f092b7557b007f800c7e7e03fff80000ffe61e320e0c3c61262ccd670303f8495baabd803fc0063f3f01ff03fff87ff0000107061e30931666b38181fc24add55ec01fe0031f9f80fc7ffe03fff80000]

def hashParent7 : List Nat := [0xc2480580190b8638000000003c00000000000000152310000000000d23ac00000000058000301c45383e0002c20000000000000000000000000000100005f0cb9360005507990626e468990000000000000032800016879,
0x2d40000000000062c90800000000000003184740000000044c3280000000000000000000000000000000004b2222380015100049c000340000000016801a000000000002a0628ed15400021175000000000000000000006e,
0x1040007a80000000000000000000538900004a4000002763dc670001fa0001093109e00041800000000be80004c000c28d918e228000000000200011b00064c351501b421c48800000000588003420006c00000000000000,
0x2ce000bb80000000000001000078001530000006e00000008c0016626000029800000568178000000000000018c000000000000680000000000000000044000b105b0ae554000000000909e88016a0007380000043c00165,
0x5100000000000000000000252b20005d80025c230688000004780000017433c260000002b4000000000000000000000000000000000000f21405b4b00001120000000000004c0000013c000001002964641d000,
0x5c1231f03a4a611012e1d83580e000000000000005248607a0944bc0000014400075000000000280000005204c80033a0003f00008c0001b8000ac000000002f051c8a038000000000000002fc2f00000000000000,
0x291a41bc6687a0310002d8001252160006a19204e4a80000000067800115000000000000000000000026a424000000004600000019a58c8f8ac1a4000000000000ec00000172000000000000000000000000000044,
0x402bc000000110004880001d00000000074000000000e11ca05c000000c85bcb60000000009f0000000006f8000e0000000000000000017a00000000000196234c78000000000e0fe0d800000144000000ad800,
0x32000000000000000000000f0000000e031a000000000004b4b802a08e000000ab28200000000000000b20b7142670698a40de17400000000000000000000001a800000000000000000000014a000000000000000000017f,
0x7e000440980000005a0000001683f92819835800000000164000000000000010d0900000014200000000000000000000000000000000019000000000000000000c411e00000000000000000be0000540000000000000195,
0x3e8ec30c0a0c00a5000324c89261460000019b000000000003303a0829890860001f00022c3bc001a22e4000000000000002080033e4e86d8b23043fc000d00000002f8002d6000000000002581c80000024882002,
0x2780000000008a014318003400009c800000000789020000000007b0001605487100027000000000570158000000005e80000000000000000000720000000000000000000000000000000000000ea0007d8000000000015d,
0x518000fa00057cac0f9000000338000000004d0000000500002e00035c0017e29e0c8960bc0c40000000000015049800184298038000000004d976306000000002ae0000000000000000000000000000003461a00d800,
0x2e601005886000000000770240cc600000000000000a0e651400117314000160000000000000000000000000000000000f6000000000000000000000003e000001382560002696e16638c9a00c00000039000000000c2000,
0x618550000000013321c210770c1116080a18000925a48e0000000009200013e4043680000000c7e14027e02400000000000ba000000000000dd0000000000f194214000d50000f4850ae000000ab00000000000000,
0x196128138001992106044e83c0300000008100000000000000000000000000004a80606c000000af000000bd80000000000000224398000000cc0a40014d30e40c30107000000000002f200000000000000b8800]

def keysParent8 : List Nat := [0x20e0c3c61262ccd670303f8495baabd803fc007ff00001ffffc000000000107061e30931666b38181fc24add55ec01fe003ff80000fff81fc0000000083830f18498b3359c0c0fe1256eaaf600ff001ffc00007ff30f18000000041c1878c24c599ace0607f092b7557b007f800f81fffc3ff80000000000020e0c3c61262ccd670303f8495baabd803fc0063f3f01fffc00000000000107061e30931666b38181fc24add55ec01fe0031c7ff8cffe00000000000083830f18498b3359c0c0fe12540000495baabd803fc007ff00000000000041c1878c24c599ace0607f03f1e1ff24add55ec01fe003ff80000000000020e0c3c61262ccd670000001c0c0fe1256eaaf600ff001ffc00000000000107061e30930000024c599ace0607f092b7557b007f800ffe00000000000083830f1840003301262ccd670303f8495baabd803fc007ff00000000000041c1878c10101540931666b38181fc24add55ec01fe003ff8000000000002010a22503830f18498b3359c0c0fe1256eaaf600ff001ffc000000000001001ffffc1c1878c24c599ace0607f092b7557b007f800ffe00000000000000000002498b3359c0c0fe1256eaaf600ff001f1f3c39fff0000000000000000000124c599ace0607f092b7557b007f800c71ffe33ff8000000000000000000083830f1870303f8495baabd803fc006d9d3329ffc000000000000000000041c1878c38181fc0f3767fb92b7557b007f800ffe000000000000000000020e0c3c61262ccd7256eaaf600ff0018fcfc07fff0000000000000000000107061e30931666b38181fc3007f800d2bff57bff8000000000000000000083830f18498b3359c0c0fe1256eaaf600ff001ffc000000000000000000041c1878c24c599ace0607f06d48aa87007f800ffe000000000000000000020e0c3c61262ccd670303f81ff00fff256eaaf7ff00000000000000000001001ffffc1c1878c24c599ace0607f092b7557b007f800]

def hashParent8 : List Nat := [0x1c050000220080b8000000000900800a000000000160000481301a0180a818028004078000000380001600601000000000000000000000000000000000000000000000000100180000000000000000000]

def keysParent9 : List Nat := [0x107061e30931666b38181fc24add55ec01fe003ff80000]

def hashParent9 : List Nat := [0x1]

def cacheParent : List Nat := [0x9800980098009800980098009800980098009800980098009800980000000000000000000000000000000000000000ffff0000ffff00000085002802600260026002600260026002600260026002600260026002600260000000000000000000000000000000000000000000000000000000000214000009200920092009200920092009200920092009200920092009200920000000000000000000000000000000000000000ffff00000000000000841020020802080208020802080208020802080208020802080208020802080000000000000000000000000003fffc000000000000000000000000020044000800080008000800080008000800080008000800080008000800080000000000000000000000000000000000000000000000000000000000080000001fc01fc01fc01fc01fc01fc01fc01fc01fc01fc01fc01fc01fc01fc00000003fffffffffffffffffffffffffffffffffffffffffffffffc007ffff007f007f007f007f007f007f007f007f007f007f007f007f007f007f00000000ffffffffffffffffffffffffffffffff0000000000000000001fffc001fc01fc01fc01fc01fc01fc01fc01fc01fc01fc01fc01fc01fc01fc00000003fffffffffffffffffffc000000000003fffffffc00000000007ff8c007d007d007d007d007d007d007d007d007d007d007d007d007d007d00000000ffffffffffff0000ffff00000000ffffffffffffffffffff001fe67c01cc01cc01cc01cc01cc01cc01cc01cc01cc01cc01cc01cc01cc01cc00000003fffc00000003fffffffffffffffffffffffffffc0000000000787fc0065006500650065006500650065006500650065006500650065006500000000ffffffffffffffffffff0000ffffffff0000ffff0000ffff001aeed401b001b001b001b001b001b001b001b001b001b001b001b001b001b0000000000003fffffffc00000003fffffffffffc00000003fffffffc00678730063006300630063006300630063006300630063006300630063006300000000000000000000ffffffffffffffffffff000000000000000000181fc0018c018c018c018c018c018c018c018c018c018c018c018c018c018c00000000000000000003fffffffc00000000000000000000000000000060780006000600060006000600060006000600060006000600060006000600000000000000000000000000000ffffffffffff0000000000000000001801c0016c016c016c016c016c016c016c016c016c016c016c016c016c016c00000003fffffffc000000000003fffc0003fffffffffffffffc0000005d55e00480048004800480048004800480048004800480048004800480048000000000000ffff000000000000ffff0000ffff00000000ffff00000011414800f000f000f000f000f000f000f000f000f000f000f000f000f000f000000003fffffffffffffffffffc0003fffc0003fffffffffffffffc003faaf001c001c001c001c001c001c001c001c001c001c001c001c001c001c00000000ffffffffffff00000000000000000000ffffffffffffffff0007e03c0078007800780078007800780078007800780078007800780078007800000000000000000003fffc0003fffffffc0003fffc0003fffffffc001666b001e001e001e001e001e001e001e001e001e001e001e001e001e001e0000000000000000000000000000ffff00000000000000000000000000059100007000700070007000700070007000700070007000700070007000700000000000000000000000000000000000000003fffc0003fffffffc001600b001c001c001c001c001c001c001c001c001c001c001c001c001c001c0000000000000000000000000000000000000000000000000000000000058000004c004c004c004c004c004c004c004c004c004c004c004c004c004c0000000000000000000000000000000000000003fffc0000000000000010508000c000c000c000c000c000c000c000c000c000c000c000c000c000c000000000000ffffffff0000000000000000000000000000ffffffff0001e00c003000300030003000300030003000300030003000300030003000300000000000000000000000000003fffffffc000000000003fffffffc00060630003000300030003000300030003000300030003000300030003000300000000000000000000ffffffffffffffffffffffffffffffffffff00001ffc000c000c000c000c000c000c000c000c000c000c000c000c000c000c00000000000000000003fffffffc000000000000000000000000000000007800002000200020002000200020002000200020002000200020002000200000000000000000000ffff0000ffffffff0000ffff0000ffffffff000019ac000800080008000800080008000800080008000800080008000800080000000000000000000000000003fffc0000000000000000000000000000440000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff00000000ffffffff000001cc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003fffffffffffffffc000000f,
0x71f071f071f071f071f071f071f071f071f071f071f071f071f071f00000000ffff00000000ffffffffffffffff0000ffffffffffffffff07079fbc1c7c1c7c1c7c1c7c1c7c1c7c1c7c1c7c1c7c1c7c1c7c1c7c1c7c1c7c00000003fffc00000003fffffffc000000000003fffffffffffffffc1c1e78f0713071307130713071307130713071307130713071307130713071300000000ffff00000000ffffffffffffffffffffffffffffffffffff07061ffc1c4c1c4c1c4c1c4c1c4c1c4c1c4c1c4c1c4c1c4c1c4c1c4c1c4c1c4c00000003fffc00000003fffffffc000000000003fffffffffffffffc1c1878f0713071307130713071307130713071307130713071307130713071300000000ffff00000000ffffffff000000000000ffffffff0000000007061e301c4c1c4c1c4c1c4c1c4c1c4c1c4c1c4c1c4c1c4c1c4c1c4c1c4c1c4c00000003fffc00000003fffffffc00000000000000000000000000001c187800713071307130713071307130713071307130713071307130713071300000000ffff0000000000000000000000000000ffffffff00000000070614301c4c1c4c1c4c1c4c1c4c1c4c1c4c1c4c1c4c1c4c1c4c1c4c1c4c1c4c0000000000000000000000000000000000000003fffc0000000000001c105080703070307030703070307030703070307030703070307030703070300000000000000000000ffffffff000000000000000000000000000007001e001c0c1c0c1c0c1c0c1c0c1c0c1c0c1c0c1c0c1c0c1c0c1c0c1c0c1c0c000000000000000000000000000000000000000000000000000000001c005000700070007000700070007000700070007000700070007000700070000000000000000000000000000000000000000000000000000000000070000001278127812781278127812781278127812781278127812781278127bfffc0000000000000003fffc0003fffffffc0003fffc0003fffffffc131666b049e049e049e049e049e049e049e049e049e049e049e049e049e049effff0000000000000000ffff0000000000000000ffff0000ffffffff04c5982c12701270127012701270127012701270127012701270127012701273fffc000000000000000000000000000000000003fffc0003fffffffc131600b04800480048004800480048004800480048004800480048004800480ffff000000000000000000000000000000000000ffff0000ffffffff04c0002c12001200120012001200120012001200120012001200120012001203fffc00000000000000000000000000000000000000000000000000001300000049e049e049e049e049e049e049e049e049e049e049e049e049e049e00000000000000000000ffff0000000000000000ffff000000000000048598201248124812481248124812481248124812481248124812481248124800000000000000000003fffc0000000000000003fffc0000000000001210608041e041e041e041e041e041e041e041e041e041e041e041e041e041e00000000000000000000ffff0000ffffffff0000ffff0000ffffffff040599ac1078107810781078107810781078107810781078107810781078107800000000000000000003fffc0000000000000003fffc0000000000001016608029b029b029b029b029b029b029b029b029b029b029b029b029b029b00000000ffff0000000000000000000000000000ffffffffffff0000028714380a6c0a6c0a6c0a6c0a6c0a6c0a6c0a6c0a6c0a6c0a6c0a6c0a6c0a6c00000003fffc0000000000000000000000000003fffffffc000000000a1c50c0293029302930293029302930293029302930293029302930293029300000000ffff0000000000000000000000000000ffffffff0000000002861430096c096c096c096c096c096c096c096c096c096c096c096c096c096c00000003fffffffc000000000003fffc0003fffffffffffffffc0000085d55e0213021302130213021302130213021302130213021302130213021300000000ffff0000000000000000000000000000ffffffff000000000206143002000200020002000200020002000200020002000200020002000203fffffffc0000000000000000000000000000000000000003fffffffc0380003008c008c008c008c008c008c008c008c008c008c008c008c008c008cffff00000000000000000000000000000000000000000000ffffffff00c1800c03fc03fc03fc03fc03fc03fc03fc03fc03fc03fc03fc03fc03fc03fc00000003fffffffffffffffffffffffffffffffffffffffffffffffc027ffff009e009e009e009e009e009e009e009e009e009e009e009e009e009e0000000000000000000000000000ffff00000000000000000000000000859100027802780278027802780278027802780278027802780278027802780000000000000000000000000000000000000003fffc0000000000000216408009c009c009c009c009c009c009c009c009c009c009c009c009c009c0000000000000000000000000000000000000000000000000000000000858000026802680268026802680268026802680268026802680268026802680000000000000000000000000003fffc00000003fffc0003fffc0000021444a,
0x1b031b031b031b031b031b031b031b031b031b031b031b031b031b030000ffff000000000000ffffffffffffffffffffffffffffffffffff1b201ffc5ffc5ffc5ffc5ffc5ffc5ffc5ffc5ffc5ffc5ffc5ffc5ffc5ffc5ffc00000003fffc00000003fffffffffffc0003fffffffffffffffc00005e7e7de17ff17ff17ff17ff17ff17ff17ff17ff17ff17ff17ff17ff17ff17ff0000000000000000000000000000ffff0000ffffffff0000ffff0000179d95685e4c5e4c5e4c5e4c5e4c5e4c5e4c5e4c5e4c5e4c5e4c5e4c5e4c5e4c00000003fffc00000003fffffffc000000000003fffffffc000000005e1878c1753175317531753175317531753175317531753175317531753175300000000ffff00000000ffffffffffff0000ffffffffffff0000000017161f70494c494c494c494c494c494c494c494c494c494c494c494c494c494c00000003fffc0000000000000003fffc0003fffffffffffc00000000485855c10c310c310c310c310c310c310c310c310c310c310c310c310c310c30000ffff00000000000000000000ffff0000ffff00000000ffff000010b01548420042004200420042004200420042004200420042004200420042000003fffc00000000000000000003fffc0003fffc00000003fffc0000428005210ff10ff10ff10ff10ff10ff10ff10ff10ff10ff10ff10ff10ff10ff0000000000000000000000000000ffff0000ffffffff0000ffff0000109d956843fc43fc43fc43fc43fc43fc43fc43fc43fc43fc43fc43fc43fc43fc0000000000000000000000000000000000000003fffc000000000000427650810db10db10db10db10db10db10db10db10db10db10db10db10db10db0000000000000000000000000000ffff0000ffff000000000000000010951540430c430c430c430c430c430c430c430c430c430c430c430c430c430c0000000000000000000000000003fffc0003fffc00000000000000004240550108010801080108010801080108010801080108010801080108010800000000000000000000000000000000000000000000000000000000010800000416c416c416c416c416c416c416c416c416c416c416c416c416c416c00000003fffffffc000000000003fffc0003fffffffffffffffc0000405d55e104310431043104310431043104310431043104310431043104310430000000000000000000000000000ffff0000ffff0000000000000000101015401ffc1ffc1ffc1ffc1ffc1ffc1ffc1ffc1ffc1ffc1ffc1ffc1ffc1ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc1ffffff07930793079307930793079307930793079307930793079307930793ffffffffffff00000000ffffffff000000000000ffffffffffffffff07e61e3c1e0c1e0c1e0c1e0c1e0c1e0c1e0c1e0c1e0c1e0c1e0c1e0c1e0c1e0ffffffffc000000000003fffffffffffffffffffffffffffffffffffc1f807ff07800780078007800780078007800780078007800780078007800780ffffffff00000000000000000000000000000000ffffffffffffffff07e0003c1e001e001e001e001e001e001e001e001e001e001e001e001e001e03fffffffc0000000000000000000000000000000000000000000000001f80000079f079f079f079f079f079f079f079f079f079f079f079f079f079fffff0000ffff00000000ffffffff000000000000ffffffffffffffff07c79e3c1e7c1e7c1e7c1e7c1e7c1e7c1e7c1e7c1e7c1e7c1e7c1e7c1e7c1e7c00000003fffc00000003fffffffc000000000003fffffffc000000001e1e78c079b079b079b079b079b079b079b079b079b079b079b079b079b079b00000000ffff00000000ffffffffffff00000000ffffffffffff000007871f381e6c1e6c1e6c1e6c1e6c1e6c1e6c1e6c1e6c1e6c1e6c1e6c1e6c1e6c00000003fffc00000003fffffffc000000000003fffffffffffc00001e1c78e079b079b079b079b079b079b079b079b079b079b079b079b079b079b00000000ffff00000000ffffffff000000000000ffffffff0000000007871e301e4c1e4c1e4c1e4c1e4c1e4c1e4c1e4c1e4c1e4c1e4c1e4c1e4c1e4c00000003fffc00000003fffffffc000000000003fffffffc000000001e1878c0780078007800780078007800780078007800780078007800780078000000000000000000000000000000000000000000000000000000000078000001dfc1dfc1dfc1dfc1dfc1dfc1dfc1dfc1dfc1dfc1dfc1dfc1dfc1dfc00000003fffffffffffffffffffffffffffffffffffffffffffffffc1c7ffff0773077307730773077307730773077307730773077307730773077300000000ffff00000000ffffffffffffffffffffffffffff00000000071e1ff01d6c1d6c1d6c1d6c1d6c1d6c1d6c1d6c1d6c1d6c1d6c1d6c1d6c1d6c00000003fffffffc0003fffffffffffc0003fffffffffffffffc00001c5d7de073f073f073f073f073f073f073f073f073f073f073f073f073f073f00000000ffffffffffffffffffff0000ffff0000ffffffffffffffff070ffebc1c7c1c7c1c7c1c7c1c7c1c7c1c7c1c7c1c7c1c7c1c7c1c7c1c7c1c7c00000003fffffffffffffffffffc000000000003fffffffffffffffc1c1ff8f,
0x34c334c334c334c334c334c334c334c334c334c334c334c334c334c3ffff000000000000000000000000ffff0000ffff000000000000000034d01540be00be00be00be00be00be00be00be00be00be00be00be00be00be03fffffffc000000000003fffffffc0003fffc0003fffffffffffffffcbf802af2d032d032d032d032d032d032d032d032d032d032d032d032d032d03ffff0000000000000000ffffffffffffffffffffffffffffffffffff2d401ffc9e7c9e7c9e7c9e7c9e7c9e7c9e7c9e7c9e7c9e7c9e7c9e7c9e7c9e7ffffc0003fffc00000003fffffffc000000000003fffffffc000000009f1e78c27932793279327932793279327932793279327932793279327932793ffff0000ffff00000000ffffffffffffffff0000ffffffff0000000027c61fb09e4c9e4c9e4c9e4c9e4c9e4c9e4c9e4c9e4c9e4c9e4c9e4c9e4c9e4ffffc0003fffc00000003fffffffc000000000003fffffffc000000009f1878c271f271f271f271f271f271f271f271f271f271f271f271f271f271f00000000ffff00000000ffffffffffffffff0000ffffffff0000000027079fb09c4c9c4c9c4c9c4c9c4c9c4c9c4c9c4c9c4c9c4c9c4c9c4c9c4c9c4c00000003fffc00000003fffffffffffffffc0003fffffffc000000009c187ec24ff24ff24ff24ff24ff24ff24ff24ff24ff24ff24ff24ff24ff24ffffff0000000000000000ffffffffffffffffffffffff0000ffffffff24dd9fec93fc93fc93fc93fc93fc93fc93fc93fc93fc93fc93fc93fc93fc93fffffc0000000000000003fffffffffffffffc0003fffc0003fffffffc93767eb249f249f249f249f249f249f249f249f249f249f249f249f249f249fffff0000000000000000ffffffffffffffffffffffffffffffffffff24c59ffc9278927892789278927892789278927892789278927892789278927bfffc0000000000000003fffc0003fffffffc0003fffc0003fffffffc931666b249e249e249e249e249e249e249e249e249e249e249e249e249e249effff0000000000000000ffff0000ffffffff0000ffff00000000000024c599a09278927892789278927892789278927892789278927892789278927bfffc0000000000000003fffc0003fffffffc000000000000000000009316660249e249e249e249e249e249e249e249e249e249e249e249e249e249effff0000000000000000ffff0000000000000000ffff00000000000024c598209278927892789278927892789278927892789278927892789278927bfffc000000000000000000000003fffc0000000000000000000000009316440249c249c249c249c249c249c249c249c249c249c249c249c249c249cffff0000000000000000ffff00000000ffff0000ffff0000ffffffff24c588ac92709270927092709270927092709270927092709270927092709273fffc000000000000000000000000000000000003fffc0003fffffffc931600b249c249c249c249c249c249c249c249c249c249c249c249c249c249cffff000000000000000000000000000000000000000000000000000024c580009248924892489248924892489248924892489248924892489248924bfffc0000000000000003fffc0003fffffffc0003fffc000000000000931066824922492249224922492249224922492249224922492249224922492ffff0000000000000000ffff0000000000000000ffff00000000000024c418209208920892089208920892089208920892089208920892089208920bfffc0000000000000003fffc0003fffffffc00000000000000000000930066024822482248224822482248224822482248224822482248224822482ffff000000000000000000000000ffff00000000000000000000000024c0110092009200920092009200920092009200920092009200920092009203fffc00000000000000000000000000000000000000000000000000009300000241e241e241e241e241e241e241e241e241e241e241e241e241e241effff0000000000000000ffff0000ffffffff0000ffff0000ffffffff244599ac9078907890789078907890789078907890789078907890789078907800000000000000000003fffc0003fffffffc0003fffc00000000000090166682412241224122412241224122412241224122412241224122412241200000000000000000000ffff0000ffffffff0000ffff000000000000240419a082008200820082008200820082008200820082008200820082008203fffc000000000000000000000003fffffffc000000000003fffffffc8300063201e201e201e201e201e201e201e201e201e201e201e201e201e201e00000000000000000000ffff0000ffffffff0000ffff0000ffffffff200599ac8078807880788078807880788078807880788078807880788078807800000000000000000003fffc0003fffffffc0000000000000000000080166602002200220022002200220022002200220022002200220022002200200000000000000000000ffff0000ffffffff00000000000000000000200019807e047e047e047e047e047e047e047e047e047e047e047e047e047e07fffffffc0000000000000003fffc00000003fffffffffffffffffffc7f8019f,
0x3c9e3c9e3c9e3c9e3c9e3c9e3c9e3c9e3c9e3c9e3c9e3c9e3c9e3c9effff0000000000000000ffff0000ffffffff0000ffff0000ffffffff3cc599acf270f270f270f270f270f270f270f270f270f270f270f270f270f273fffc000000000000000000000000000000000003fffc0003fffffffcf31600b3c7f3c7f3c7f3c7f3c7f3c7f3c7f3c7f3c7f3c7f3c7f3c7f3c7f3c7f00000000000000000000ffffffffffffffffffffffff0000000000003c1d9fe0e3fce3fce3fce3fce3fce3fce3fce3fce3fce3fce3fce3fce3fce3fffffffffffffffffffffffffffffffffffffffffffffffffffffffffce3fffff38e338e338e338e338e338e338e338e338e338e338e338e338e338e3ffffffff000000000000ffffffffffffffffffff00000000ffffffff38f81fcce200e200e200e200e200e200e200e200e200e200e200e200e200e203fffffffc00000000000000000003fffffffffffc00000003fffffffce38007338803880388038803880388038803880388038803880388038803880ffffffff00000000000000000000000000000000000000000000000038e00000e3fce3fce3fce3fce3fce3fce3fce3fce3fce3fce3fce3fce3fce3fc00000000000000000003fffffffffffffffffffc0000000000000000e2767f038ff38ff38ff38ff38ff38ff38ff38ff38ff38ff38ff38ff38ff38ff0000000000000000000000000000ffff0000ffffffff0000ffff0000389d9568e3ece3ece3ece3ece3ece3ece3ece3ece3ece3ece3ece3ece3ece3ec00000000000000000003fffffffffffffffffffffffc0003fffc0000e2747fa38fb38fb38fb38fb38fb38fb38fb38fb38fb38fb38fb38fb38fb38fb00000000000000000000ffffffffffffffffffff0000000000000000389d1fc0e38ce38ce38ce38ce38ce38ce38ce38ce38ce38ce38ce38ce38ce38c00000000000000000003fffffffffffffffffffc0000000000000000e2607f0389a389a389a389a389a389a389a389a389a389a389a389a389a389a0000000000000000000000000000ffff00000000ffff0000ffff000038851128e200e200e200e200e200e200e200e200e200e200e200e200e200e20000000000000000000000000000000000000000000000000000000000e200000387f387f387f387f387f387f387f387f387f387f387f387f387f387f00000000ffffffffffffffffffffffffffffffffffffffffffffffff381ffffce1ece1ece1ece1ece1ece1ece1ece1ece1ece1ece1ece1ece1ece1ec00000003fffffffc0003fffffffffffffffffffffffffffffffc0000e07d7fe387f387f387f387f387f387f387f387f387f387f387f387f387f387f00000000000000000000ffffffffffffffffffffffff0000ffffffff381d9fece1fce1fce1fce1fce1fce1fce1fce1fce1fce1fce1fce1fce1fce1fc00000000000000000003fffffffffffffffffffc0000000000000000e0767f0386f386f386f386f386f386f386f386f386f386f386f386f386f386f000000000000ffffffffffffffffffffffffffff00000000ffffffff3819ffcce1bce1bce1bce1bce1bce1bce1bce1bce1bce1bce1bce1bce1bce1bc00000000000000000003fffffffffffffffffffc00000003fffffffce0667f33863386338633863386338633863386338633863386338633863386300000000000000000000ffffffffffffffffffffffffffffffffffff38181ffce18ce18ce18ce18ce18ce18ce18ce18ce18ce18ce18ce18ce18ce18c00000000000000000003fffffffffffffffffffc00000003fffffffce0607f33863386338633863386338633863386338633863386338633863386300000000000000000000ffffffffffffffffffff000000000000000038181fc0e18ce18ce18ce18ce18ce18ce18ce18ce18ce18ce18ce18ce18ce18c00000000000000000003fffffffc0000000000000000000000000000e0607803861386138613861386138613861386138613861386138613861386100000000000000000000ffffffff0000ffffffff000000000000000038180ec0e180e180e180e180e180e180e180e180e180e180e180e180e180e18000000000000000000000000000000000000000000000000000000000e0600003803380338033803380338033803380338033803380338033803380300000000000000000000ffffffff000000000000000000000000000038001e00e008e008e008e008e008e008e008e008e008e008e008e008e008e0080000000000000000000000000003fffc000000000000000000000000e000440380038003800380038003800380038003800380038003800380038000000000000000000000000000000ffffffffffff0000000000000000380001c0e000e000e000e000e000e000e000e000e000e000e000e000e000e00000000000000000000000000000000000000000000000000000000000e00000034df34df34df34df34df34df34df34df34df34df34df34df34df34dfffff0000000000000000ffff0000ffffffffffffffff0000ffffffff34d59decd37cd37cd37cd37cd37cd37cd37cd37cd37cd37cd37cd37cd37cd37ffffc000000000000000000000003fffc0003fffc0000000000000000d356550,
0x6fa46fa46fa46fa46fa46fa46fa46fa46fa46fa46fa46fa46fa46fa4ffffffff00000000ffffffffffff0000ffff0000ffffffffffffffff6fe8aabdbdfdbdfdbdfdbdfdbdfdbdfdbdfdbdfdbdfdbdfdbdfdbdfdbdfdbdfffffc0003fffffffffffffffffffffffffffffffffffffffffffffffdbd7ffff6d7f6d7f6d7f6d7f6d7f6d7f6d7f6d7f6d7f6d7f6d7f6d7f6d7f6d7fffff0000ffffffffffffffffffffffffffffffffffffffffffffffff6d5ffffdb5b1b5b1b5b1b5b1b5b1b5b1b5b1b5b1b5b1b5b1b5b1b5b1b5b1b5b3fffc00000003fffffffffffffffffffffffffffc00000003fffffffdb567af36d3c6d3c6d3c6d3c6d3c6d3c6d3c6d3c6d3c6d3c6d3c6d3c6d3c6d3cffff0000ffffffffffffffffffff0000ffff0000ffffffffffffffff6d4feabdb49db49db49db49db49db49db49db49db49db49db49db49db49db49ffffc000000000003fffffffffffffffffffffffffffffffffffffffdb522fff6d246d246d246d246d246d246d246d246d246d246d246d246d246d24ffff000000000000ffffffffffff0000ffff0000000000000000ffff6d48aa85a1b1a1b1a1b1a1b1a1b1a1b1a1b1a1b1a1b1a1b1a1b1a1b1a1b1a1b3fffc00000003fffffffc00000003fffffffffffc00000003fffffffda167873451c451c451c451c451c451c451c451c451c451c451c451c451c451cffff0000ffffffffffff00000000000000000000ffffffffffffffff4547e03cfe0cfe0cfe0cfe0cfe0cfe0cfe0cfe0cfe0cfe0cfe0cfe0cfe0cfe0ffffffffc000000000003fffffffffffffffffffffffffffffffffffcff807ff3ff33ff33ff33ff33ff33ff33ff33ff33ff33ff33ff33ff33ff33ff3ffff0000ffff00000000ffffffffffffffffffffffffffff000000003fde1ff0fe78fe78fe78fe78fe78fe78fe78fe78fe78fe78fe78fe78fe78fe7bfffc0000000000000003fffc0003fffffffc0003fffc0003fffffffcff1666b3ffb3ffb3ffb3ffb3ffb3ffb3ffb3ffb3ffb3ffb3ffb3ffb3ffb3ffb00000000ffff00000000ffffffffffffffffffffffffffffffff00003f9f1ff8fe4cfe4cfe4cfe4cfe4cfe4cfe4cfe4cfe4cfe4cfe4cfe4cfe4cfe4c00000003fffc00000003fffffffc000000000003fffffffc00000000fe1878c3f013f013f013f013f013f013f013f013f013f013f013f013f013f01ffffffff000000000000ffffffff0000ffffffff0000ffff0000ffff3f600ed4fdfcfdfcfdfcfdfcfdfcfdfcfdfcfdfcfdfcfdfcfdfcfdfcfdfcfdfc00000003fffffffffffffffffffffffffffffffffffffffffffffffcfc7ffff3f733f733f733f733f733f733f733f733f733f733f733f733f733f7300000000ffff00000000ffffffffffffffffffffffffffff000000003f1e1ff0fdccfdccfdccfdccfdccfdccfdccfdccfdccfdccfdccfdccfdccfdcc00000003fffc00000003fffffffc000000000003fffffffc00000000fc7878c3f703f703f703f703f703f703f703f703f703f703f703f703f703f7000000000ffff000000000000000000000000000000000000000000003f1e0000fd8cfd8cfd8cfd8cfd8cfd8cfd8cfd8cfd8cfd8cfd8cfd8cfd8cfd8c00000000000000000003fffffffffffffffffffc0000000000000000fc607f03f133f133f133f133f133f133f133f133f133f133f133f133f133f1300000000ffff00000000ffffffff000000000000ffffffff000000003f061e30fc0cfc0cfc0cfc0cfc0cfc0cfc0cfc0cfc0cfc0cfc0cfc0cfc0cfc0c00000000000000000003fffffffc0000000000000000000000000000fc007803f003f003f003f003f003f003f003f003f003f003f003f003f003f00000000000000000000000000000000000000000000000000000000003f000000f3fcf3fcf3fcf3fcf3fcf3fcf3fcf3fcf3fcf3fcf3fcf3fcf3fcf3fffffc0000000000000003fffffffffffffffffffffffc0003fffffffcf3767fb3cff3cff3cff3cff3cff3cff3cff3cff3cff3cff3cff3cff3cff3cffffff0000000000000000ffffffffffffffffffffffff0000000000003cdd9fe0f3fcf3fcf3fcf3fcf3fcf3fcf3fcf3fcf3fcf3fcf3fcf3fcf3fcf3fffffc0000000000000003fffffffffffffffffffc0000000000000000f3767f03cff3cff3cff3cff3cff3cff3cff3cff3cff3cff3cff3cff3cff3cffffff0000000000000000ffffffffffffffff0000ffff0000ffffffff3cdd9facf3fcf3fcf3fcf3fcf3fcf3fcf3fcf3fcf3fcf3fcf3fcf3fcf3fcf3fffffc0000000000000003fffffffc000000000003fffc000000000000f3767883cfc3cfc3cfc3cfc3cfc3cfc3cfc3cfc3cfc3cfc3cfc3cfc3cfc3cfcffff00000000000000000000000000000000000000000000000000003cdd8000f3ccf3ccf3ccf3ccf3ccf3ccf3ccf3ccf3ccf3ccf3ccf3ccf3ccf3cffffc0000000000000003fffffffffffffffffffffffc000000000000f3707f83ce33ce33ce33ce33ce33ce33ce33ce33ce33ce33ce33ce33ce33ce3ffff0000000000000000ffffffffffffffffffff00000000000000003cd81fc0f27cf27cf27cf27cf27cf27cf27cf27cf27cf27cf27cf27cf27cf27ffffc0000000000000003fffffffffffffffc0003fffc0003fffffffcf3167eb,
0x97d397d397d397d397d397d397d397d397d397d397d397d397d397d30000ffffffff00000000ffffffffffff0000ffffffffffff0000000097b61f725e4e5e4e5e4e5e4e5e4e5e4e5e4e5e4e5e4e5e4e5e4e5e4e5e4e5e4c0003fffffffc00000003fffffffc000000000003fffffffc000000025e9878c975b975b975b975b975b975b975b975b975b975b975b975b975b975b00000000ffffffff0000ffffffffffff0000ffffffffffff0000000097175f724bfe4bfe4bfe4bfe4bfe4bfe4bfe4bfe4bfe4bfe4bfe4bfe4bfe4bfc0003fffffffffffffffc00000003fffffffffffffffffffffffffffe4affd7f92df92df92df92df92df92df92df92df92df92df92df92df92df92df0000ffffffffffffffff00000000ffff0000ffffffffffffffffffff92b7f57e4b7e4b7e4b7e4b7e4b7e4b7e4b7e4b7e4b7e4b7e4b7e4b7e4b7e4b7c0003fffffffffffc000000000003fffc0003fffffffffffffffc00024adf55e92db92db92db92db92db92db92db92db92db92db92db92db92db92db0000ffffffffffff000000000000ffff0000ffffffffffffffff000092b7557a4b6e4b6e4b6e4b6e4b6e4b6e4b6e4b6e4b6e4b6e4b6e4b6e4b6e4b6c0003fffffffffffc000000000003fffc0003fffc00000000000000024add55092db92db92db92db92db92db92db92db92db92db92db92db92db92db0000ffffffffffff000000000000000000000000ffffffff0000000092b754324b664b664b664b664b664b664b664b664b664b664b664b664b664b640003fffffffffffc00000000000000000003fffffffffffffffc00024add11e92d892d892d892d892d892d892d892d892d892d892d892d892d892d80000ffffffffffff000000000000000000000000000000000000000092b740024b4e4b4e4b4e4b4e4b4e4b4e4b4e4b4e4b4e4b4e4b4e4b4e4b4e4b4c0003fffffffc0000000000000003fffc0003fffffffffffc000000024ad855c92c392c392c392c392c392c392c392c392c392c392c392c392c392c30000ffff00000000000000000000ffff0000ffff000000000000000092b015424a624a624a624a624a624a624a624a624a624a624a624a624a624a600003fffffffffffc000000000000000000000003fffffffffffc00024a9d00e929392939293929392939293929392939293929392939293929392930000ffffffff0000000000000000000000000000ffffffff0000000092a614324a0a4a0a4a0a4a0a4a0a4a0a4a0a4a0a4a0a4a0a4a0a4a0a4a0a4a080003fffc00000000000000000003fffc0000000000000000000000024a80440928092809280928092809280928092809280928092809280928092800000ffff00000000000000000000000000000000000000000000000092a00002496e496e496e496e496e496e496e496e496e496e496e496e496e496c0003fffffffffffc000000000003fffc0003fffffffffffffffc000248dd55e925b925b925b925b925b925b925b925b925b925b925b925b925b925b00000000ffffffff000000000000ffff0000ffffffffffff0000000092175572416e416e416e416e416e416e416e416e416e416e416e416e416e416c00000003fffffffc000000000003fffc0003fffc0000000000000002405d550879b879b879b879b879b879b879b879b879b879b879b879b879b879b0000ffffffffffff0000ffffffff000000000000ffffffffffff000087a75e3a0b6e0b6e0b6e0b6e0b6e0b6e0b6e0b6e0b6e0b6e0b6e0b6e0b6e0b6c0003fffffffffffc000000000003fffc0003fffffffffffffffc00020add55e82db82db82db82db82db82db82db82db82db82db82db82db82db82db0000ffffffffffff000000000000000000000000ffffffffffff000082b7543a0b620b620b620b620b620b620b620b620b620b620b620b620b620b600003fffffffffffc000000000000000000000003fffffffffffc00020add00e829b829b829b829b829b829b829b829b829b829b829b829b829b829b0000ffffffffffff000000000000000000000000ffffffffffff000082a7543a0a620a620a620a620a620a620a620a620a620a620a620a620a620a600003fffffffffffc000000000000000000000003fffffffffffc00020a9d00e82db82db82db82db82db82db82db82db82db82db82db82db82db82db00000000ffffffff000000000000000000000000ffffffff0000000082975432096e096e096e096e096e096e096e096e096e096e096e096e096e096c00000003fffffffc000000000000000000000003fffffffc00000002085d50c808880888088808880888088808880888088808880888088808880880000ffff0000ffff00000000000000000000000000000000ffff000080a1400a016e016e016e016e016e016e016e016e016e016e016e016e016e016c00000003fffffffc000000000003fffc0003fffffffffffffffc0002005d55e7da47da47da47da47da47da47da47da47da47da47da47da47da47da4ffffffff00000000ffffffffffffffffffffffff00000000ffffffff7de8abcdf5fdf5fdf5fdf5fdf5fdf5fdf5fdf5fdf5fdf5fdf5fdf5fdf5fdf5fffffc0003fffffffffffffffffffffffffffffffffffffffffffffffdf57ffff,
0xc71cc71cc71cc71cc71cc71cc71cc71cc71cc71cc71cc71cc71cc71c00000000ffffffffffff00000000000000000000ffffffff00000000c707e0331c031c031c031c031c031c031c031c031c031c031c031c031c031c00000000000000000000000000000000000000000000000000000000031c00000c4fcc4fcc4fcc4fcc4fcc4fcc4fcc4fcc4fcc4fcc4fcc4fcc4fcc4fcffff0000ffffffffffff00000000000000000000ffff0000ffffffffc4dfe02f0c730c730c730c730c730c730c730c730c730c730c730c730c730c700003fffffffffffffffc00000000000000000003ffffffffffffffff0c9f80fc2fcc2fcc2fcc2fcc2fcc2fcc2fcc2fcc2fcc2fcc2fcc2fcc2fcc2fc0000ffffffffffffffff00000000000000000000ffffffffffff0000c2bfe03b0a7f0a7f0a7f0a7f0a7f0a7f0a7f0a7f0a7f0a7f0a7f0a7f0a7f0a7c0003fffffffffffffffc00000000000000000003fffffffffffc00030a9fd0ec2ffc2ffc2ffc2ffc2ffc2ffc2ffc2ffc2ffc2ffc2ffc2ffc2ffc2ff00000000ffffffffffff00000000000000000000ffffffff00000000c29ff43309ff09ff09ff09ff09ff09ff09ff09ff09ff09ff09ff09ff09ff09fc00000003fffffffffffc00000000000000000003fffffffc00000003087fd0cc0fcc0fcc0fcc0fcc0fcc0fcc0fcc0fcc0fcc0fcc0fcc0fcc0fcc0fcffffffffffffffffffff0000000000000000000000000000ffffffffc0ffe00f03b303b303b303b303b303b303b303b303b303b303b303b303b303b3fffffffc0003fffffffc00000003fffffffffffc00000003ffffffff03e7873c08cc08cc08cc08cc08cc08cc08cc08cc08cc08cc08cc08cc08cc08cffffffff0000ffffffff0000000000000000000000000000ffffffffc0e1e00f02030203020302030203020302030203020302030203020302030203fffffffc0000000000000000000000000000000000000000000000030380000c0fec0fec0fec0fec0fec0fec0fec0fec0fec0fec0fec0fec0fec0fe00000000ffffffffffff00000000ffff00000000ffff0000ffff0000c09ff12b03f303f303f303f303f303f303f303f303f303f303f303f303f303f000000003fffffffffffc000000000000000000000000000000000003027f800c07fc07fc07fc07fc07fc07fc07fc07fc07fc07fc07fc07fc07fc07f00000000ffffffffffffffffffffffffffffffffffffffffffffffffc01fffff01ff01ff01ff01ff01ff01ff01ff01ff01ff01ff01ff01ff01ff01fc00000003fffffffffffffffffffffffffffffffc0000000000000003007fff0c07fc07fc07fc07fc07fc07fc07fc07fc07fc07fc07fc07fc07fc07f00000000ffffffffffffffffffff0000000000000000000000000000c01ffe0301ff01ff01ff01ff01ff01ff01ff01ff01ff01ff01ff01ff01ff01fc00000003fffffffffffc00000003fffc0003fffffffffffffffc0003007fd5ec07ec07ec07ec07ec07ec07ec07ec07ec07ec07ec07ec07ec07ec07e00000000ffffffffffff00000000ffff000000000000000000000000c01ff10301f301f301f301f301f301f301f301f301f301f301f301f301f301f000000003fffffffffffc00000003fffffffffffc00000003ffffffff007f873c07cc07cc07cc07cc07cc07cc07cc07cc07cc07cc07cc07cc07cc07c00000000ffffffffffff00000000000000000000ffffffffffffffffc01fe03f01f301f301f301f301f301f301f301f301f301f301f301f301f301f000000003fffffffffffc000000000000000000000000000000000003007f800bff3bff3bff3bff3bff3bff3bff3bff3bff3bff3bff3bff3bff3bff30000ffffffff00000000ffffffffffffffffffffffffffff00000000bfbe1ff2ff6eff6eff6eff6eff6eff6eff6eff6eff6eff6eff6eff6eff6eff6c0003fffffffffffc000000000003fffc0003fffffffffffffffc0002fedd55ebafbbafbbafbbafbbafbbafbbafbbafbbafbbafbbafbbafbbafbbafb0000ffffffffffff0000ffffffffffffffffffffffffffffffff0000babf5ffaebeeebeeebeeebeeebeeebeeebeeebeeebeeebeeebeeebeeebeeebec0003fffffffffffc000000000003fffc0003fffffffffffffffc0002eafd55ebaf3baf3baf3baf3baf3baf3baf3baf3baf3baf3baf3baf3baf3baf30000ffffffff00000000ffffffffffffffffffffffffffff00000000babe1ff2eb8eeb8eeb8eeb8eeb8eeb8eeb8eeb8eeb8eeb8eeb8eeb8eeb8eeb8c0003fffc000000000003fffffffffffffffffffc0000000000000002eae07f0badbbadbbadbbadbbadbbadbbadbbadbbadbbadbbadbbadbbadbbadb0000ffffffffffff000000000000ffff0000ffffffffffffffff0000bab7557ae9eee9eee9eee9eee9eee9eee9eee9eee9eee9eee9eee9eee9eee9ec00000003fffffffc0003fffffffffffffffffffffffffffc00000002e87d7fcb282b282b282b282b282b282b282b282b282b282b282b282b282b2820000ffff000000000000ffff0000ffffffff00000000000000000000b2a019825f6e5f6e5f6e5f6e5f6e5f6e5f6e5f6e5f6e5f6e5f6e5f6e5f6e5f6c0003fffffffffffc0003fffffffc000000000003fffffffc000000025edd78c,
0xd2fcd2fcd2fcd2fcd2fcd2fcd2fcd2fcd2fcd2fcd2fcd2fcd2fcd2fc0000ffffffffffffffff000000000000000000000000000000000000d2bfe0034bcf4bcf4bcf4bcf4bcf4bcf4bcf4bcf4bcf4bcf4bcf4bcf4bcf4bcc0003fffffffc0000000000000003fffc0003fffffffffffc000000034af855cd2e3d2e3d2e3d2e3d2e3d2e3d2e3d2e3d2e3d2e3d2e3d2e3d2e3d2e30000ffff00000000000000000000ffff0000ffff0000000000000000d2b815434a4f4a4f4a4f4a4f4a4f4a4f4a4f4a4f4a4f4a4f4a4f4a4f4a4f4a4c0003fffffffc0000000000000000000000000003fffffffc000000034a9850cd27fd27fd27fd27fd27fd27fd27fd27fd27fd27fd27fd27fd27fd27f00000000ffffffffffff00000000ffff0000ffffffffffff00000000d21ff57343f343f343f343f343f343f343f343f343f343f343f343f343f343f000000003fffffffffffc000000000000000000000000000000000003427f800d07fd07fd07fd07fd07fd07fd07fd07fd07fd07fd07fd07fd07fd07f00000000ffffffffffff00000000ffff0000ffff0000000000000000d01ff5431fff1fff1fff1fff1fff1fff1fff1fff1fff1fff1fff1fff1fff1fffffffffffffffffffffffffffffffffffffffffffffffffffffffffff1ffffffc7ffc7ffc7ffc7ffc7ffc7ffc7ffc7ffc7ffc7ffc7ffc7ffc7ffc7ffffffffffffffffffffffffffffff000000000000ffffffffffffffffc7fffe3f1ff31ff31ff31ff31ff31ff31ff31ff31ff31ff31ff31ff31ff31ff3fffffffffffffffffffc00000003ffffffffffffffffffffffffffff1fff87fc7fcc7fcc7fcc7fcc7fcc7fcc7fcc7fcc7fcc7fcc7fcc7fcc7fcc7fcffffffffffffffffffff00000000000000000000ffffffffffffffffc7ffe03f1ff31ff31ff31ff31ff31ff31ff31ff31ff31ff31ff31ff31ff31ff3fffffffffffffffffffc0000000000000000000000000000000000031fff800c79fc79fc79fc79fc79fc79fc79fc79fc79fc79fc79fc79fc79fc79fffffffffffffffffffffffffffffffffffffffffffffffffffffffffc7e7ffff1e7f1e7f1e7f1e7f1e7f1e7f1e7f1e7f1e7f1e7f1e7f1e7f1e7f1e7ffffffffffffffffffffffffffffc000000000003ffffffffffffffff1f9ff8fc79ec79ec79ec79ec79ec79ec79ec79ec79ec79ec79ec79ec79ec79effffffffffffffffffff00000000ffff00000000ffffffffffffffffc7e7f13f1e731e731e731e731e731e731e731e731e731e731e731e731e731e73fffffffffffffffffffc00000000000000000003ffffffffffffffff1f9f80fc79cc79cc79cc79cc79cc79cc79cc79cc79cc79cc79cc79cc79cc79cffffffffffffffffffff000000000000000000000000000000000000c7e7e0031e4f1e4f1e4f1e4f1e4f1e4f1e4f1e4f1e4f1e4f1e4f1e4f1e4f1e4ffffffffffffc00000003fffffffc000000000003fffffffc000000031f9878cc790c790c790c790c790c790c790c790c790c790c790c790c790c790ffffffffffff0000000000000000000000000000ffffffff00000000c7e600331e031e031e031e031e031e031e031e031e031e031e031e031e031e03fffffffc0000000000000000000000000000000000000000000000031f80000c7ffc7ffc7ffc7ffc7ffc7ffc7ffc7ffc7ffc7ffc7ffc7ffc7ffc7ff00000000ffffffffffffffffffffffff00000000ffffffffffff0000c79fff3b1fff1fff1fff1fff1fff1fff1fff1fff1fff1fff1fff1fff1fff1ffc00000003fffffffffffffffffffc000000000003fffffffc000000031e7ff8cc7fcc7fcc7fcc7fcc7fcc7fcc7fcc7fcc7fcc7fcc7fcc7fcc7fcc7fc00000000ffffffffffff000000000000000000000000000000000000c79fe0031c131c131c131c131c131c131c131c131c131c131c131c131c131c13fffffffffffffffffffc000000000000000000000003fffc0003ffff1d8b805c77fc77fc77fc77fc77fc77fc77fc77fc77fc77fc77fc77fc77fc77f00000000ffffffffffffffffffffffffffffffffffffffffffffffffc71fffff1dff1dff1dff1dff1dff1dff1dff1dff1dff1dff1dff1dff1dff1dfc00000003fffffffffffffffffffc000000000003ffffffffffffffff1c7ff8fc77fc77fc77fc77fc77fc77fc77fc77fc77fc77fc77fc77fc77fc77f00000000ffffffffffffffffffff000000000000ffffffff00000000c71ffe331dff1dff1dff1dff1dff1dff1dff1dff1dff1dff1dff1dff1dff1dfc00000003fffffffffffffffffffc00000000000000000000000000031c7ff80c77fc77fc77fc77fc77fc77fc77fc77fc77fc77fc77fc77fc77fc77f00000000ffffffffffff00000000000000000000ffffffff00000000c71ff4331dff1dff1dff1dff1dff1dff1dff1dff1dff1dff1dff1dff1dff1dfc00000003fffffffffffc0000000000000000000000000000000000031c7fd00c77cc77cc77cc77cc77cc77cc77cc77cc77cc77cc77cc77cc77cc77c00000000ffffffffffff000000000000000000000000000000000000c71fe0031d8f1d8f1d8f1d8f1d8f1d8f1d8f1d8f1d8f1d8f1d8f1d8f1d8f1d8c00000000000000000003fffffffc00000000000000000000000000031c60780,
0xef00ef00ef00ef00ef00ef00ef00ef00ef00ef00ef00ef00ef00ef00ffffffffffffffffffffffffffff0000ffff00000000ffff0000ffffef626a97b6b3b6b3b6b3b6b3b6b3b6b3b6b3b6b3b6b3b6b3b6b3b6b3b6b3b6b3fffffffc0003fffffffffffffffc0003fffc000000000003ffffffffb7a7aa3ed7fed7fed7fed7fed7fed7fed7fed7fed7fed7fed7fed7fed7fed7fffff0000ffffffffffffffffffffffffffffffffffffffffffffffffed5fffffb5f3b5f3b5f3b5f3b5f3b5f3b5f3b5f3b5f3b5f3b5f3b5f3b5f3b5f3fffc0003fffffffffffffffffffc0003fffc0000000000000003ffffb57faa1e8ace8ace8ace8ace8ace8ace8ace8ace8ace8ace8ace8ace8ace8acffffffff0000ffffffff000000000000ffff000000000000ffffffffe8e9e08f9fff9fff9fff9fff9fff9fff9fff9fff9fff9fff9fff9fff9fff9ffffffc0003fffffffffffffffffffc000000000003fffffffc000000039f7ff8ce79ee79ee79ee79ee79ee79ee79ee79ee79ee79ee79ee79ee79ee79effff0000000000000000ffff0000ffffffff0000ffff0000ffffffffe7c599af9dff9dff9dff9dff9dff9dff9dff9dff9dff9dff9dff9dff9dff9dfc00000003fffffffffffffffffffffffffffc0003fffffffc000000039c7ffece4fee4fee4fee4fee4fee4fee4fee4fee4fee4fee4fee4fee4fee4feffff0000ffffffffffffffff0000ffffffff00000000000000000000e4dff98393fb93fb93fb93fb93fb93fb93fb93fb93fb93fb93fb93fb93fb93fbfffc0003fffffffffffffffc0000000000000003fffc000000000003937fe08e4fce4fce4fce4fce4fce4fce4fce4fce4fce4fce4fce4fce4fce4fcffff0000ffffffffffff000000000000000000000000000000000000e4dfe00391fb91fb91fb91fb91fb91fb91fb91fb91fb91fb91fb91fb91fb91f800000003fffffffffffffffc0003fffffffc0003fffc000000000003907fe68e07ee07ee07ee07ee07ee07ee07ee07ee07ee07ee07ee07ee07ee07e00000000ffffffffffffffff0000ffffffff00000000000000000000e01ff9837fff7fff7fff7fff7fff7fff7fff7fff7fff7fff7fff7fff7fff7ffffffffffffffffffffffffffffffc00000003ffffffffffffffffffff7ffff9fdffddffddffddffddffddffddffddffddffddffddffddffddffddffdffffffffffffffffffff0000ffff00000000ffffffffffffffffffffdfffe67f7f877f877f877f877f877f877f877f877f877f877f877f877f877f87fffffffffffffffffffc0003fffc00000003ffffffffffffffffffff7fe999fdf7fdf7fdf7fdf7fdf7fdf7fdf7fdf7fdf7fdf7fdf7fdf7fdf7fdf7f0000ffffffffffffffffffffffffffffffffffffffffffffffffffffdf3fffff6fb76fb76fb76fb76fb76fb76fb76fb76fb76fb76fb76fb76fb76fb7fffffffffffffffffffc0003fffc00000003fffc0003ffffffffffff6fef997db7fdb7fdb7fdb7fdb7fdb7fdb7fdb7fdb7fdb7fdb7fdb7fdb7fdb7f0000ffffffffffffffffffffffffffffffffffffffffffffffffffffdb3fffff6df76df76df76df76df76df76df76df76df76df76df76df76df76df40003fffffffffffffffc0003fffc00000003ffffffffffffffffffff6cff99fdb6ddb6ddb6ddb6ddb6ddb6ddb6ddb6ddb6ddb6ddb6ddb6ddb6ddb6d0000ffffffffffffffff0000ffffffffffffffff0000ffffffffffffdb3be7df6d8f6d8f6d8f6d8f6d8f6d8f6d8f6d8f6d8f6d8f6d8f6d8f6d8f6d8c0003ffffffffffffffffffffffffffffffffffffffffffffffffffff6ce9fffdb63db63db63db63db63db63db63db63db63db63db63db63db63db630000ffffffffffffffff0000ffffffff0000ffff0000ffff00000000db3a77536d876d876d876d876d876d876d876d876d876d876d876d876d876d840003fffffffffffffffc0003fffc00000003fffc0003fffc000000036ce9994d8ecd8ecd8ecd8ecd8ecd8ecd8ecd8ecd8ecd8ecd8ecd8ecd8ecd8ecffffffff0000ffffffff0000000000000000ffff00000000ffffffffd8f9e04f61b361b361b361b361b361b361b361b361b361b361b361b361b361b00003fffc0003fffffffc00000003fffffffffffc00000003ffffffff60e7873d7ffd7ffd7ffd7ffd7ffd7ffd7ffd7ffd7ffd7ffd7ffd7ffd7ffd7ff0000ffffffffffffffffffffffff000000000000ffffffff00000000d7bffe335f6f5f6f5f6f5f6f5f6f5f6f5f6f5f6f5f6f5f6f5f6f5f6f5f6f5f6c0003fffffffffffc000000000003fffc0003fffffffffffffffc00035edd55ed77fd77fd77fd77fd77fd77fd77fd77fd77fd77fd77fd77fd77fd77f00000000ffffffffffffffffffffffff0000ffffffffffff00000000d71fff734bff4bff4bff4bff4bff4bff4bff4bff4bff4bff4bff4bff4bff4bfc0003fffffffffffffffc00000003fffc0003fffffffffffffffc00034affd5ed2ffd2ffd2ffd2ffd2ffd2ffd2ffd2ffd2ffd2ffd2ffd2ffd2ffd2ff0000ffffffffffffffff00000000ffff0000ffff0000000000000000d2bff5434bff4bff4bff4bff4bff4bff4bff4bff4bff4bff4bff4bff4bff4bfc0003fffffffffffffffc00000000000000000003fffffffc000000034affd0c,
0xff67ff67ff67ff67ff67ff67ff67ff67ff67ff67ff67ff67ff67ff67ffffffffffffffffffffffffffffffffffffffff0000ffff0000ffffff7affd7fd97fd97fd97fd97fd97fd97fd97fd97fd97fd97fd97fd97fd97fd97fffffffffffffffffffffffffffc0003fffffffc0003fffc0003fffffdebbb5ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ffffffff000000000000000000000000000000000000000000000000ff600003fdfffdfffdfffdfffdfffdfffdfffdfffdfffdfffdfffdfffdfffdfc00000003fffffffffffffffffffffffffffffffffffffffc00000003fc7fffcff7fff7fff7fff7fff7fff7fff7fff7fff7fff7fff7fff7fff7fff7f00000000ffffffffffffffffffff000000000000ffffffff00000000ff1ffe33fdf3fdf3fdf3fdf3fdf3fdf3fdf3fdf3fdf3fdf3fdf3fdf3fdf3fdf000000003fffffffffffc000000000000000000000000000000000003fc7f800ff63ff63ff63ff63ff63ff63ff63ff63ff63ff63ff63ff63ff63ff6300000000000000000000ffffffffffffffffffff0000000000000000ff181fc3fd8ffd8ffd8ffd8ffd8ffd8ffd8ffd8ffd8ffd8ffd8ffd8ffd8ffd8c00000000000000000003fffffffc0000000000000000000000000003fc60780ff13ff13ff13ff13ff13ff13ff13ff13ff13ff13ff13ff13ff13ff1300000000ffff00000000ffffffff000000000000ffffffff00000000ff061e33fc03fc03fc03fc03fc03fc03fc03fc03fc03fc03fc03fc03fc03fc0000000000000000000000000000000000000000000000000000000003fc00000fcfffcfffcfffcfffcfffcfffcfffcfffcfffcfffcfffcfffcfffcffffff0000ffffffffffffffffffffffffffffffff0000000000000000fcdfffc3ef87ef87ef87ef87ef87ef87ef87ef87ef87ef87ef87ef87ef87ef87fffffffffffffffffffc0003fffffffffffffffc0003ffffffffffffefe99f7fb7ffb7ffb7ffb7ffb7ffb7ffb7ffb7ffb7ffb7ffb7ffb7ffb7ffb7f0000fffffffffffffffffffffffffffffffffffffffffffffffffffffb3fffffed8fed8fed8fed8fed8fed8fed8fed8fed8fed8fed8fed8fed8fed8c0003fffffffffffffffffffffffffffffffffffc0003fffc00000003ece9ff4fafffafffafffafffafffafffafffafffafffafffafffafffafffaff0000ffffffffffffffffffffffffffffffffffff0000000000000000fabfffc3ebffebffebffebffebffebffebffebffebffebffebffebffebffebfc0003fffffffffffffffc00000003fffc0003fffffffffffffffc0003eaffd5efae3fae3fae3fae3fae3fae3fae3fae3fae3fae3fae3fae3fae3fae30000ffff00000000000000000000ffff0000ffff0000000000000000fab81543eb6feb6feb6feb6feb6feb6feb6feb6feb6feb6feb6feb6feb6feb6c0003fffffffffffc000000000003fffc0003fffffffffffffffc0003eadd55ef8ecf8ecf8ecf8ecf8ecf8ecf8ecf8ecf8ecf8ecf8ecf8ecf8ecf8ecffffffff0000ffffffff00000000ffffffffffff00000000fffffffff8f9e1cfe383e383e383e383e383e383e383e383e383e383e383e383e383e383fffffffc00000000000000000003fffffffffffc0000000000000003e3e0070f8fff8fff8fff8fff8fff8fff8fff8fff8fff8fff8fff8fff8fff8ff00000000ffffffffffffffffffffffffffffffffffff0000ffff0000f89fffebe3f3e3f3e3f3e3f3e3f3e3f3e3f3e3f3e3f3e3f3e3f3e3f3e3f3e3f000000003fffffffffffc000000000000000000000000000000000003e27f800f864f864f864f864f864f864f864f864f864f864f864f864f864f864ffffffff0000ffffffff000000000000ffffffff000000000000fffff878e0c7e1ffe1ffe1ffe1ffe1ffe1ffe1ffe1ffe1ffe1ffe1ffe1ffe1ffe1fc00000003ffffffffffffffffffffffffffffffffffffffffffffffffe07fffff87ff87ff87ff87ff87ff87ff87ff87ff87ff87ff87ff87ff87ff87f00000000ffffffffffffffffffffffffffffffff0000000000000000f81fffc3e1ffe1ffe1ffe1ffe1ffe1ffe1ffe1ffe1ffe1ffe1ffe1ffe1ffe1fc00000003fffffffffffffffffffc0000000000000000000000000003e07ff80f87cf87cf87cf87cf87cf87cf87cf87cf87cf87cf87cf87cf87cf87c00000000ffffffffffff000000000000000000000000000000000000f81fe003e04fe04fe04fe04fe04fe04fe04fe04fe04fe04fe04fe04fe04fe04c00000003fffc00000003fffffffc0000000000000000000000000003e018780f800f800f800f800f800f800f800f800f800f800f800f800f800f80000000000000000000000000000000000000000000000000000000000f8000003bff3bff3bff3bff3bff3bff3bff3bff3bff3bff3bff3bff3bff3bff3fffffffffffffffffffffffffffc0003fffc0003ffffffffffffffffbfffaafefbfefbfefbfefbfefbfefbfefbfefbfefbfefbfefbfefbfefbfefbfffffffffffffffffffffffffffff0000ffff0000ffffffffffffffffefeffebfbef3bef3bef3bef3bef3bef3bef3bef3bef3bef3bef3bef3bef3bef3fffffffffffffffffffffffffffc0003fffc0003ffffffffffffffffbfbfaaf,
0xffe3ffe3ffe3ffe3ffe3ffe3ffe3ffe3ffe3ffe3ffe3ffe3ffe3ffe3ffffffff000000000000ffffffffffffffffffff0000000000000000fff81fc3ff8fff8fff8fff8fff8fff8fff8fff8fff8fff8fff8fff8fff8fff8ffffffffc000000000003fffffffc0000000000000000000000000003ffe0780ffdbffdbffdbffdbffdbffdbffdbffdbffdbffdbffdbffdbffdbffdbffffffffffffffff000000000000ffff0000ffffffffffffffff0000fff7557bff6fff6fff6fff6fff6fff6fff6fff6fff6fff6fff6fff6fff6fff6ffffffffffffffffc000000000000000000000003fffffffc00000003ffdd50cffd3ffd3ffd3ffd3ffd3ffd3ffd3ffd3ffd3ffd3ffd3ffd3ffd3ffd3ffffffffffff00000000ffffffffffff0000ffffffffffff00000000fff61f73ff4fff4fff4fff4fff4fff4fff4fff4fff4fff4fff4fff4fff4fff4ffffffffffffc0000000000000003fffc0003fffffffffffc00000003ffd855cffc3ffc3ffc3ffc3ffc3ffc3ffc3ffc3ffc3ffc3ffc3ffc3ffc3ffc3ffffffff00000000000000000000ffff0000ffff0000000000000000fff01543fef3fef3fef3fef3fef3fef3fef3fef3fef3fef3fef3fef3fef3fef3fffffffffffffffffffffffffffc0003fffc0003ffffffffffffffffffbfaafff9fff9fff9fff9fff9fff9fff9fff9fff9fff9fff9fff9fff9fff9fffffffffffffffffffffffffffff000000000000ffffffffffffffffffe7fe3ffe73fe73fe73fe73fe73fe73fe73fe73fe73fe73fe73fe73fe73fe73fffffffffffffffffffc00000003ffffffffffffffffffffffffffffff9f87fff9cff9cff9cff9cff9cff9cff9cff9cff9cff9cff9cff9cff9cff9cffffffffffffffffffff00000000000000000000ffffffffffffffffffe7e03ffe63fe63fe63fe63fe63fe63fe63fe63fe63fe63fe63fe63fe63fe63fffffffffffffffc000000000000000000000003fffffffffffc0003ff9d00eff9bff9bff9bff9bff9bff9bff9bff9bff9bff9bff9bff9bff9bff9bffffffffffff00000000ffffffffffff00000000ffffffffffff0000ffe71f3bfe4ffe4ffe4ffe4ffe4ffe4ffe4ffe4ffe4ffe4ffe4ffe4ffe4ffe4ffffffffffffc00000003fffffffffffffffc0003fffffffc00000003ff987ecff93ff93ff93ff93ff93ff93ff93ff93ff93ff93ff93ff93ff93ff93ffffffffffff00000000ffffffff000000000000ffffffff00000000ffe61e33fe7bfe7bfe7bfe7bfe7bfe7bfe7bfe7bfe7bfe7bfe7bfe7bfe7bfe7bfffffffc000000000003fffc0003fffffffc00000000000000000003ff96660ff9eff9eff9eff9eff9eff9eff9eff9eff9eff9eff9eff9eff9eff9effffffff000000000000ffff0000000000000000ffff000000000000ffe59823fe73fe73fe73fe73fe73fe73fe73fe73fe73fe73fe73fe73fe73fe73fffffffc00000000000000000000000000000003fffc0003ffffffffff9600bff9cff9cff9cff9cff9cff9cff9cff9cff9cff9cff9cff9cff9cff9cffffffff000000000000000000000000000000000000000000000000ffe58003fe6bfe6bfe6bfe6bfe6bfe6bfe6bfe6bfe6bfe6bfe6bfe6bfe6bfe6bfffffffc00000000000000000003fffc00000003fffc0003fffc0003ff9444aff92ff92ff92ff92ff92ff92ff92ff92ff92ff92ff92ff92ff92ff92ffffffff000000000000ffff0000ffffffff0000ffff000000000000ffe419a3fe33fe33fe33fe33fe33fe33fe33fe33fe33fe33fe33fe33fe33fe33fffffffc0003fffffffc0000000000000000000000000003ffffffffff87803ff82ff82ff82ff82ff82ff82ff82ff82ff82ff82ff82ff82ff82ff82ffffffff000000000000ffff0000ffffffff00000000000000000000ffe01983fe0bfe0bfe0bfe0bfe0bfe0bfe0bfe0bfe0bfe0bfe0bfe0bfe0bfe0bfffffffc00000000000000000003fffc000000000000000000000003ff80440ff80ff80ff80ff80ff80ff80ff80ff80ff80ff80ff80ff80ff80ff80ffffffff00000000000000000000ffffffffffff00000000ffffffffffe001cffe03fe03fe03fe03fe03fe03fe03fe03fe03fe03fe03fe03fe03fe03fffffffc00000000000000000000000000000003ffffffffffffffffff8000fff80ff80ff80ff80ff80ff80ff80ff80ff80ff80ff80ff80ff80ff80ffffffff000000000000000000000000000000000000000000000000ffe00003fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc0000000000000003fffffffffffffffffffffffc0003ffffffffff767fbfffcfffcfffcfffcfffcfffcfffcfffcfffcfffcfffcfffcfffcfffcffff0000000000000000000000000000000000000000000000000000ffdd8003fffffffffffffffffffffffffffffffffffffffffffffffffffffffc0003fffffffffffffffc00000003fffc0003fffffffffffffffc0003feffd5eff7fff7fff7fff7fff7fff7fff7fff7fff7fff7fff7fff7fff7fff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffddffddffddffddffddffddffddffddffddffddffddffddffddffddffffffffffffffffffffffffffffc0003fffffffffffffffc0003fffffdfbfbd,
0x3fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc00000003ffffffcffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000ffffffc3fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc000000000003fffffffc00000003fffff8cfffefffefffefffefffefffefffefffefffefffefffefffefffefffeffffffffffffffffffffffff0000ffffffff00000000000000000000fffff983fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc00000003fffc0003fffc0000000000000003ffffd50fffefffefffefffefffefffefffefffefffefffefffefffefffefffeffffffffffffffffffff00000000ffff00000000ffff0000ffff0000fffff12bfff7fff7fff7fff7fff7fff7fff7fff7fff7fff7fff7fff7fff7fff7fffffffffffffffffffffffffffc0003ffffffffffffffffffffffffffffbbffffdfffdfffdfffdfffdfffdfffdfffdfffdfffdfffdfffdfffdfffdffffffffffffffffffff0000ffff00000000ffffffffffffffffffffffffe67ffff3fff3fff3fff3fff3fff3fff3fff3fff3fff3fff3fff3fff3fff3fffffffffffffffffffc00000000000000000003ffffffffffffffffffff80ffffcfffcfffcfffcfffcfffcfffcfffcfffcfffcfffcfffcfffcfffcffffffffffffffffffff000000000000000000000000000000000000ffffe003ffcfffcfffcfffcfffcfffcfffcfffcfffcfffcfffcfffcfffcfffcffffffffffffc00000003fffffffffffffffffffffffffffc00000003fff87fcffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000ffff0000ffffffff0000ffff0000fffd956bff97ff97ff97ff97ff97ff97ff97ff97ff97ff97ff97ff97ff97ff97fffffffffffffffffffffffffffc0003fffffffc0003fffc0003ffffffebbb5]

def Parent : Certificate :=
  ⟨[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], 1072129280, [615372126, 154232427, 29460364, 235276272, 805828608, 1073217536], [(0, 8), (0, 10), (0, 13), (0, 14), (0, 16), (0, 17), (0, 18), (0, 21), (0, 22), (0, 23), (0, 24), (0, 25), (0, 26), (0, 27), (0, 28), (0, 29), (1, 8), (1, 10), (1, 13), (1, 14), (1, 16), (1, 17), (1, 18), (1, 21), (1, 22), (1, 23), (1, 24), (1, 25), (1, 26), (1, 27), (1, 28), (1, 29), (2, 8), (2, 10), (2, 13), (2, 14), (2, 16), (2, 17), (2, 18), (2, 21), (2, 22), (2, 23), (2, 24), (2, 25), (2, 26), (2, 27), (2, 28), (2, 29), (3, 8), (3, 10), (3, 13), (3, 14), (3, 16), (3, 17), (3, 18), (3, 21), (3, 22), (3, 23), (3, 24), (3, 25), (3, 26), (3, 27), (3, 28), (3, 29), (4, 8), (4, 10), (4, 13), (4, 14), (4, 16), (4, 17), (4, 18), (4, 21), (4, 22), (4, 23), (4, 24), (4, 25), (4, 26), (4, 27), (4, 28), (4, 29), (5, 8), (5, 10), (5, 13), (5, 14), (5, 16), (5, 17), (5, 18), (5, 21), (5, 22), (5, 23), (5, 24), (5, 25), (5, 26), (5, 27), (5, 28), (5, 29), (6, 8), (6, 10), (6, 13), (6, 14), (6, 16), (6, 17), (6, 18), (6, 21), (6, 22), (6, 23), (6, 24), (6, 25), (6, 26), (6, 27), (6, 28), (6, 29), (7, 8), (7, 10), (7, 13), (7, 14), (7, 16), (7, 17), (7, 18), (7, 21), (7, 22), (7, 23), (7, 24), (7, 25), (7, 26), (7, 27), (7, 28), (7, 29), (9, 8), (9, 10), (9, 13), (9, 14), (9, 16), (9, 17), (9, 18), (9, 21), (9, 22), (9, 23), (9, 24), (9, 25), (9, 26), (9, 27), (9, 28), (9, 29), (11, 8), (11, 10), (11, 13), (11, 14), (11, 16), (11, 17), (11, 18), (11, 21), (11, 22), (11, 23), (11, 24), (11, 25), (11, 26), (11, 27), (11, 28), (11, 29), (12, 8), (12, 10), (12, 13), (12, 14), (12, 16), (12, 17), (12, 18), (12, 21), (12, 22), (12, 23), (12, 24), (12, 25), (12, 26), (12, 27), (12, 28), (12, 29), (15, 8), (15, 10), (15, 13), (15, 14), (15, 16), (15, 17), (15, 18), (15, 21), (15, 22), (15, 23), (15, 24), (15, 25), (15, 26), (15, 27), (15, 28), (15, 29), (19, 8), (19, 10), (19, 13), (19, 14), (19, 16), (19, 17), (19, 18), (19, 21), (19, 22), (19, 23), (19, 24), (19, 25), (19, 26), (19, 27), (19, 28), (19, 29), (20, 8), (20, 10), (20, 13), (20, 14), (20, 16), (20, 17), (20, 18), (20, 21), (20, 22), (20, 23), (20, 24), (20, 25), (20, 26), (20, 27), (20, 28), (20, 29)], [0, 0, 1, 9, 70, 370, 1024, 420, 24, 1],
    [keysParent0, keysParent1, keysParent2, keysParent3, keysParent4, keysParent5, keysParent6, keysParent7, keysParent8, keysParent9], 241, 30, 1073741823, true, [1, 1, 2, 32, 256, 1024, 2048, 1024, 64, 2],
    [hashParent0, hashParent1, hashParent2, hashParent3, hashParent4, hashParent5, hashParent6, hashParent7, hashParent8, hashParent9], 30, 224, 397, cacheParent⟩

def cut (s : Nat) (ws : List Nat) : Bool := cutSection C0 cutData0 s ws || cutSection C1 cutData1 s ws || cutSection C2 cutData2 s ws || cutSection C3 cutData3 s ws

theorem cutSection_sound {C : Certificate} {data s ws}
    (hd : dom C &&& mask256 = dom C) (hsub : dom C &&& dom Parent = dom C)
    (hT : Parent.target &&& dom C = C.target &&& dom C)
    (hnc : isConstB (dom C) C.target = false) (hprior : Lower (dom C) C.roots C.target 7)
    (hc : cutSection C data s ws = true) :
    ¬ RunD (dom Parent) (Parent.target &&& dom Parent) s ws := by
  unfold cutSection at hc
  rw [Bool.and_eq_true] at hc
  exact checkCutEntry_sound hd hsub hT hnc hprior _ hc.2

theorem cut_sound : ∀ s ws, cut s ws = true →
    ¬ RunD (dom Parent) (Parent.target &&& dom Parent) s ws := by
  intro s ws h
  unfold cut at h
  simp only [Bool.or_eq_true, or_assoc] at h
  rcases h with h0 | h1 | h2 | h3

  · exact cutSection_sound (by decide) (by decide) (by decide) (by decide) lowC0 h0

  · exact cutSection_sound (by decide) (by decide) (by decide) (by decide) lowC1 h1

  · exact cutSection_sound (by decide) (by decide) (by decide) (by decide) lowC2 h2

  · exact cutSection_sound (by decide) (by decide) (by decide) (by decide) lowC3 h3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem decParent_0 : ∀ j, 0 ≤ j → j < 24 → cacheTest Parent j = true :=
  span_ok (by decide +kernel : span (cacheTest Parent) 24 0 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem decParent_24 : ∀ j, 24 ≤ j → j < 48 → cacheTest Parent j = true :=
  span_ok (by decide +kernel : span (cacheTest Parent) 24 24 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem decParent_48 : ∀ j, 48 ≤ j → j < 72 → cacheTest Parent j = true :=
  span_ok (by decide +kernel : span (cacheTest Parent) 24 48 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem decParent_72 : ∀ j, 72 ≤ j → j < 96 → cacheTest Parent j = true :=
  span_ok (by decide +kernel : span (cacheTest Parent) 24 72 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem decParent_96 : ∀ j, 96 ≤ j → j < 120 → cacheTest Parent j = true :=
  span_ok (by decide +kernel : span (cacheTest Parent) 24 96 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem decParent_120 : ∀ j, 120 ≤ j → j < 144 → cacheTest Parent j = true :=
  span_ok (by decide +kernel : span (cacheTest Parent) 24 120 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem decParent_144 : ∀ j, 144 ≤ j → j < 168 → cacheTest Parent j = true :=
  span_ok (by decide +kernel : span (cacheTest Parent) 24 144 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem decParent_168 : ∀ j, 168 ≤ j → j < 192 → cacheTest Parent j = true :=
  span_ok (by decide +kernel : span (cacheTest Parent) 24 168 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem decParent_192 : ∀ j, 192 ≤ j → j < 216 → cacheTest Parent j = true :=
  span_ok (by decide +kernel : span (cacheTest Parent) 24 192 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem decParent_216 : ∀ j, 216 ≤ j → j < 240 → cacheTest Parent j = true :=
  span_ok (by decide +kernel : span (cacheTest Parent) 24 216 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem decParent_240 : ∀ j, 240 ≤ j → j < 264 → cacheTest Parent j = true :=
  span_ok (by decide +kernel : span (cacheTest Parent) 24 240 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem decParent_264 : ∀ j, 264 ≤ j → j < 288 → cacheTest Parent j = true :=
  span_ok (by decide +kernel : span (cacheTest Parent) 24 264 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem decParent_288 : ∀ j, 288 ≤ j → j < 312 → cacheTest Parent j = true :=
  span_ok (by decide +kernel : span (cacheTest Parent) 24 288 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem decParent_312 : ∀ j, 312 ≤ j → j < 336 → cacheTest Parent j = true :=
  span_ok (by decide +kernel : span (cacheTest Parent) 24 312 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem decParent_336 : ∀ j, 336 ≤ j → j < 360 → cacheTest Parent j = true :=
  span_ok (by decide +kernel : span (cacheTest Parent) 24 336 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem decParent_360 : ∀ j, 360 ≤ j → j < 384 → cacheTest Parent j = true :=
  span_ok (by decide +kernel : span (cacheTest Parent) 24 360 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem decParent_384 : ∀ j, 384 ≤ j → j < 397 → cacheTest Parent j = true :=
  span_ok (by decide +kernel : span (cacheTest Parent) 13 384 = true)

theorem goodCacheParent (i : Nat) (hi : i < Parent.cacheCount) : cacheTest Parent i = true :=
  (range_split (range_split (range_split (range_split (range_split decParent_0 decParent_24) (range_split decParent_48 decParent_72)) (range_split (range_split decParent_96 decParent_120) (range_split decParent_144 decParent_168))) (range_split (range_split (range_split decParent_192 decParent_216) (range_split decParent_240 decParent_264)) (range_split (range_split decParent_288 decParent_312) (range_split decParent_336 decParent_360)))) decParent_384) i (Nat.zero_le i) hi

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem dataParent2_0 : ∀ j, 0 ≤ j → j < 1 → testState Parent cut 2 j = true :=
  span_ok (by decide +kernel : span (testState Parent cut 2) 1 0 = true)

theorem levelParent2 : ∀ j, 0 ≤ j → j < 1 → testState Parent cut 2 j = true := dataParent2_0

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem dataParent3_0 : ∀ j, 0 ≤ j → j < 9 → testState Parent cut 3 j = true :=
  span_ok (by decide +kernel : span (testState Parent cut 3) 9 0 = true)

theorem levelParent3 : ∀ j, 0 ≤ j → j < 9 → testState Parent cut 3 j = true := dataParent3_0

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem dataParent4_0 : ∀ j, 0 ≤ j → j < 24 → testState Parent cut 4 j = true :=
  span_ok (by decide +kernel : span (testState Parent cut 4) 24 0 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem dataParent4_24 : ∀ j, 24 ≤ j → j < 48 → testState Parent cut 4 j = true :=
  span_ok (by decide +kernel : span (testState Parent cut 4) 24 24 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem dataParent4_48 : ∀ j, 48 ≤ j → j < 70 → testState Parent cut 4 j = true :=
  span_ok (by decide +kernel : span (testState Parent cut 4) 22 48 = true)

theorem levelParent4 : ∀ j, 0 ≤ j → j < 70 → testState Parent cut 4 j = true := (range_split (range_split dataParent4_0 dataParent4_24) dataParent4_48)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem dataParent5_0 : ∀ j, 0 ≤ j → j < 24 → testState Parent cut 5 j = true :=
  span_ok (by decide +kernel : span (testState Parent cut 5) 24 0 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem dataParent5_24 : ∀ j, 24 ≤ j → j < 48 → testState Parent cut 5 j = true :=
  span_ok (by decide +kernel : span (testState Parent cut 5) 24 24 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem dataParent5_48 : ∀ j, 48 ≤ j → j < 72 → testState Parent cut 5 j = true :=
  span_ok (by decide +kernel : span (testState Parent cut 5) 24 48 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem dataParent5_72 : ∀ j, 72 ≤ j → j < 96 → testState Parent cut 5 j = true :=
  span_ok (by decide +kernel : span (testState Parent cut 5) 24 72 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem dataParent5_96 : ∀ j, 96 ≤ j → j < 120 → testState Parent cut 5 j = true :=
  span_ok (by decide +kernel : span (testState Parent cut 5) 24 96 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem dataParent5_120 : ∀ j, 120 ≤ j → j < 144 → testState Parent cut 5 j = true :=
  span_ok (by decide +kernel : span (testState Parent cut 5) 24 120 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem dataParent5_144 : ∀ j, 144 ≤ j → j < 168 → testState Parent cut 5 j = true :=
  span_ok (by decide +kernel : span (testState Parent cut 5) 24 144 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem dataParent5_168 : ∀ j, 168 ≤ j → j < 192 → testState Parent cut 5 j = true :=
  span_ok (by decide +kernel : span (testState Parent cut 5) 24 168 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem dataParent5_192 : ∀ j, 192 ≤ j → j < 216 → testState Parent cut 5 j = true :=
  span_ok (by decide +kernel : span (testState Parent cut 5) 24 192 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem dataParent5_216 : ∀ j, 216 ≤ j → j < 240 → testState Parent cut 5 j = true :=
  span_ok (by decide +kernel : span (testState Parent cut 5) 24 216 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem dataParent5_240 : ∀ j, 240 ≤ j → j < 264 → testState Parent cut 5 j = true :=
  span_ok (by decide +kernel : span (testState Parent cut 5) 24 240 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem dataParent5_264 : ∀ j, 264 ≤ j → j < 288 → testState Parent cut 5 j = true :=
  span_ok (by decide +kernel : span (testState Parent cut 5) 24 264 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem dataParent5_288 : ∀ j, 288 ≤ j → j < 312 → testState Parent cut 5 j = true :=
  span_ok (by decide +kernel : span (testState Parent cut 5) 24 288 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem dataParent5_312 : ∀ j, 312 ≤ j → j < 336 → testState Parent cut 5 j = true :=
  span_ok (by decide +kernel : span (testState Parent cut 5) 24 312 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem dataParent5_336 : ∀ j, 336 ≤ j → j < 360 → testState Parent cut 5 j = true :=
  span_ok (by decide +kernel : span (testState Parent cut 5) 24 336 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem dataParent5_360 : ∀ j, 360 ≤ j → j < 370 → testState Parent cut 5 j = true :=
  span_ok (by decide +kernel : span (testState Parent cut 5) 10 360 = true)

theorem levelParent5 : ∀ j, 0 ≤ j → j < 370 → testState Parent cut 5 j = true := (range_split (range_split (range_split (range_split dataParent5_0 dataParent5_24) (range_split dataParent5_48 dataParent5_72)) (range_split (range_split dataParent5_96 dataParent5_120) (range_split dataParent5_144 dataParent5_168))) (range_split (range_split (range_split dataParent5_192 dataParent5_216) (range_split dataParent5_240 dataParent5_264)) (range_split (range_split dataParent5_288 dataParent5_312) (range_split dataParent5_336 dataParent5_360))))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem dataParent6_0 : ∀ j, 0 ≤ j → j < 24 → testState Parent cut 6 j = true :=
  span_ok (by decide +kernel : span (testState Parent cut 6) 24 0 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem dataParent6_24 : ∀ j, 24 ≤ j → j < 48 → testState Parent cut 6 j = true :=
  span_ok (by decide +kernel : span (testState Parent cut 6) 24 24 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem dataParent6_48 : ∀ j, 48 ≤ j → j < 72 → testState Parent cut 6 j = true :=
  span_ok (by decide +kernel : span (testState Parent cut 6) 24 48 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem dataParent6_72 : ∀ j, 72 ≤ j → j < 96 → testState Parent cut 6 j = true :=
  span_ok (by decide +kernel : span (testState Parent cut 6) 24 72 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem dataParent6_96 : ∀ j, 96 ≤ j → j < 120 → testState Parent cut 6 j = true :=
  span_ok (by decide +kernel : span (testState Parent cut 6) 24 96 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem dataParent6_120 : ∀ j, 120 ≤ j → j < 144 → testState Parent cut 6 j = true :=
  span_ok (by decide +kernel : span (testState Parent cut 6) 24 120 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem dataParent6_144 : ∀ j, 144 ≤ j → j < 168 → testState Parent cut 6 j = true :=
  span_ok (by decide +kernel : span (testState Parent cut 6) 24 144 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem dataParent6_168 : ∀ j, 168 ≤ j → j < 192 → testState Parent cut 6 j = true :=
  span_ok (by decide +kernel : span (testState Parent cut 6) 24 168 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem dataParent6_192 : ∀ j, 192 ≤ j → j < 216 → testState Parent cut 6 j = true :=
  span_ok (by decide +kernel : span (testState Parent cut 6) 24 192 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem dataParent6_216 : ∀ j, 216 ≤ j → j < 240 → testState Parent cut 6 j = true :=
  span_ok (by decide +kernel : span (testState Parent cut 6) 24 216 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem dataParent6_240 : ∀ j, 240 ≤ j → j < 264 → testState Parent cut 6 j = true :=
  span_ok (by decide +kernel : span (testState Parent cut 6) 24 240 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem dataParent6_264 : ∀ j, 264 ≤ j → j < 288 → testState Parent cut 6 j = true :=
  span_ok (by decide +kernel : span (testState Parent cut 6) 24 264 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem dataParent6_288 : ∀ j, 288 ≤ j → j < 312 → testState Parent cut 6 j = true :=
  span_ok (by decide +kernel : span (testState Parent cut 6) 24 288 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem dataParent6_312 : ∀ j, 312 ≤ j → j < 336 → testState Parent cut 6 j = true :=
  span_ok (by decide +kernel : span (testState Parent cut 6) 24 312 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem dataParent6_336 : ∀ j, 336 ≤ j → j < 360 → testState Parent cut 6 j = true :=
  span_ok (by decide +kernel : span (testState Parent cut 6) 24 336 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem dataParent6_360 : ∀ j, 360 ≤ j → j < 384 → testState Parent cut 6 j = true :=
  span_ok (by decide +kernel : span (testState Parent cut 6) 24 360 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem dataParent6_384 : ∀ j, 384 ≤ j → j < 408 → testState Parent cut 6 j = true :=
  span_ok (by decide +kernel : span (testState Parent cut 6) 24 384 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem dataParent6_408 : ∀ j, 408 ≤ j → j < 432 → testState Parent cut 6 j = true :=
  span_ok (by decide +kernel : span (testState Parent cut 6) 24 408 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem dataParent6_432 : ∀ j, 432 ≤ j → j < 456 → testState Parent cut 6 j = true :=
  span_ok (by decide +kernel : span (testState Parent cut 6) 24 432 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem dataParent6_456 : ∀ j, 456 ≤ j → j < 480 → testState Parent cut 6 j = true :=
  span_ok (by decide +kernel : span (testState Parent cut 6) 24 456 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem dataParent6_480 : ∀ j, 480 ≤ j → j < 504 → testState Parent cut 6 j = true :=
  span_ok (by decide +kernel : span (testState Parent cut 6) 24 480 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem dataParent6_504 : ∀ j, 504 ≤ j → j < 528 → testState Parent cut 6 j = true :=
  span_ok (by decide +kernel : span (testState Parent cut 6) 24 504 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem dataParent6_528 : ∀ j, 528 ≤ j → j < 552 → testState Parent cut 6 j = true :=
  span_ok (by decide +kernel : span (testState Parent cut 6) 24 528 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem dataParent6_552 : ∀ j, 552 ≤ j → j < 576 → testState Parent cut 6 j = true :=
  span_ok (by decide +kernel : span (testState Parent cut 6) 24 552 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem dataParent6_576 : ∀ j, 576 ≤ j → j < 600 → testState Parent cut 6 j = true :=
  span_ok (by decide +kernel : span (testState Parent cut 6) 24 576 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem dataParent6_600 : ∀ j, 600 ≤ j → j < 624 → testState Parent cut 6 j = true :=
  span_ok (by decide +kernel : span (testState Parent cut 6) 24 600 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem dataParent6_624 : ∀ j, 624 ≤ j → j < 648 → testState Parent cut 6 j = true :=
  span_ok (by decide +kernel : span (testState Parent cut 6) 24 624 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem dataParent6_648 : ∀ j, 648 ≤ j → j < 672 → testState Parent cut 6 j = true :=
  span_ok (by decide +kernel : span (testState Parent cut 6) 24 648 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem dataParent6_672 : ∀ j, 672 ≤ j → j < 696 → testState Parent cut 6 j = true :=
  span_ok (by decide +kernel : span (testState Parent cut 6) 24 672 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem dataParent6_696 : ∀ j, 696 ≤ j → j < 720 → testState Parent cut 6 j = true :=
  span_ok (by decide +kernel : span (testState Parent cut 6) 24 696 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem dataParent6_720 : ∀ j, 720 ≤ j → j < 744 → testState Parent cut 6 j = true :=
  span_ok (by decide +kernel : span (testState Parent cut 6) 24 720 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem dataParent6_744 : ∀ j, 744 ≤ j → j < 768 → testState Parent cut 6 j = true :=
  span_ok (by decide +kernel : span (testState Parent cut 6) 24 744 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem dataParent6_768 : ∀ j, 768 ≤ j → j < 792 → testState Parent cut 6 j = true :=
  span_ok (by decide +kernel : span (testState Parent cut 6) 24 768 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem dataParent6_792 : ∀ j, 792 ≤ j → j < 816 → testState Parent cut 6 j = true :=
  span_ok (by decide +kernel : span (testState Parent cut 6) 24 792 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem dataParent6_816 : ∀ j, 816 ≤ j → j < 840 → testState Parent cut 6 j = true :=
  span_ok (by decide +kernel : span (testState Parent cut 6) 24 816 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem dataParent6_840 : ∀ j, 840 ≤ j → j < 864 → testState Parent cut 6 j = true :=
  span_ok (by decide +kernel : span (testState Parent cut 6) 24 840 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem dataParent6_864 : ∀ j, 864 ≤ j → j < 888 → testState Parent cut 6 j = true :=
  span_ok (by decide +kernel : span (testState Parent cut 6) 24 864 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem dataParent6_888 : ∀ j, 888 ≤ j → j < 912 → testState Parent cut 6 j = true :=
  span_ok (by decide +kernel : span (testState Parent cut 6) 24 888 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem dataParent6_912 : ∀ j, 912 ≤ j → j < 936 → testState Parent cut 6 j = true :=
  span_ok (by decide +kernel : span (testState Parent cut 6) 24 912 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem dataParent6_936 : ∀ j, 936 ≤ j → j < 960 → testState Parent cut 6 j = true :=
  span_ok (by decide +kernel : span (testState Parent cut 6) 24 936 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem dataParent6_960 : ∀ j, 960 ≤ j → j < 984 → testState Parent cut 6 j = true :=
  span_ok (by decide +kernel : span (testState Parent cut 6) 24 960 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem dataParent6_984 : ∀ j, 984 ≤ j → j < 1008 → testState Parent cut 6 j = true :=
  span_ok (by decide +kernel : span (testState Parent cut 6) 24 984 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem dataParent6_1008 : ∀ j, 1008 ≤ j → j < 1024 → testState Parent cut 6 j = true :=
  span_ok (by decide +kernel : span (testState Parent cut 6) 16 1008 = true)

theorem levelParent6 : ∀ j, 0 ≤ j → j < 1024 → testState Parent cut 6 j = true := (range_split (range_split (range_split (range_split (range_split (range_split dataParent6_0 dataParent6_24) (range_split dataParent6_48 dataParent6_72)) (range_split (range_split dataParent6_96 dataParent6_120) (range_split dataParent6_144 dataParent6_168))) (range_split (range_split (range_split dataParent6_192 dataParent6_216) (range_split dataParent6_240 dataParent6_264)) (range_split (range_split dataParent6_288 dataParent6_312) (range_split dataParent6_336 dataParent6_360)))) (range_split (range_split (range_split (range_split dataParent6_384 dataParent6_408) (range_split dataParent6_432 dataParent6_456)) (range_split (range_split dataParent6_480 dataParent6_504) (range_split dataParent6_528 dataParent6_552))) (range_split (range_split (range_split dataParent6_576 dataParent6_600) (range_split dataParent6_624 dataParent6_648)) (range_split (range_split dataParent6_672 dataParent6_696) (range_split dataParent6_720 dataParent6_744))))) (range_split (range_split (range_split (range_split dataParent6_768 dataParent6_792) (range_split dataParent6_816 dataParent6_840)) (range_split (range_split dataParent6_864 dataParent6_888) (range_split dataParent6_912 dataParent6_936))) (range_split (range_split dataParent6_960 dataParent6_984) dataParent6_1008)))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem dataParent7_0 : ∀ j, 0 ≤ j → j < 24 → testState Parent cut 7 j = true :=
  span_ok (by decide +kernel : span (testState Parent cut 7) 24 0 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem dataParent7_24 : ∀ j, 24 ≤ j → j < 48 → testState Parent cut 7 j = true :=
  span_ok (by decide +kernel : span (testState Parent cut 7) 24 24 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem dataParent7_48 : ∀ j, 48 ≤ j → j < 72 → testState Parent cut 7 j = true :=
  span_ok (by decide +kernel : span (testState Parent cut 7) 24 48 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem dataParent7_72 : ∀ j, 72 ≤ j → j < 96 → testState Parent cut 7 j = true :=
  span_ok (by decide +kernel : span (testState Parent cut 7) 24 72 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem dataParent7_96 : ∀ j, 96 ≤ j → j < 120 → testState Parent cut 7 j = true :=
  span_ok (by decide +kernel : span (testState Parent cut 7) 24 96 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem dataParent7_120 : ∀ j, 120 ≤ j → j < 144 → testState Parent cut 7 j = true :=
  span_ok (by decide +kernel : span (testState Parent cut 7) 24 120 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem dataParent7_144 : ∀ j, 144 ≤ j → j < 168 → testState Parent cut 7 j = true :=
  span_ok (by decide +kernel : span (testState Parent cut 7) 24 144 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem dataParent7_168 : ∀ j, 168 ≤ j → j < 192 → testState Parent cut 7 j = true :=
  span_ok (by decide +kernel : span (testState Parent cut 7) 24 168 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem dataParent7_192 : ∀ j, 192 ≤ j → j < 216 → testState Parent cut 7 j = true :=
  span_ok (by decide +kernel : span (testState Parent cut 7) 24 192 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem dataParent7_216 : ∀ j, 216 ≤ j → j < 240 → testState Parent cut 7 j = true :=
  span_ok (by decide +kernel : span (testState Parent cut 7) 24 216 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem dataParent7_240 : ∀ j, 240 ≤ j → j < 264 → testState Parent cut 7 j = true :=
  span_ok (by decide +kernel : span (testState Parent cut 7) 24 240 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem dataParent7_264 : ∀ j, 264 ≤ j → j < 288 → testState Parent cut 7 j = true :=
  span_ok (by decide +kernel : span (testState Parent cut 7) 24 264 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem dataParent7_288 : ∀ j, 288 ≤ j → j < 312 → testState Parent cut 7 j = true :=
  span_ok (by decide +kernel : span (testState Parent cut 7) 24 288 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem dataParent7_312 : ∀ j, 312 ≤ j → j < 336 → testState Parent cut 7 j = true :=
  span_ok (by decide +kernel : span (testState Parent cut 7) 24 312 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem dataParent7_336 : ∀ j, 336 ≤ j → j < 360 → testState Parent cut 7 j = true :=
  span_ok (by decide +kernel : span (testState Parent cut 7) 24 336 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem dataParent7_360 : ∀ j, 360 ≤ j → j < 384 → testState Parent cut 7 j = true :=
  span_ok (by decide +kernel : span (testState Parent cut 7) 24 360 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem dataParent7_384 : ∀ j, 384 ≤ j → j < 408 → testState Parent cut 7 j = true :=
  span_ok (by decide +kernel : span (testState Parent cut 7) 24 384 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem dataParent7_408 : ∀ j, 408 ≤ j → j < 420 → testState Parent cut 7 j = true :=
  span_ok (by decide +kernel : span (testState Parent cut 7) 12 408 = true)

theorem levelParent7 : ∀ j, 0 ≤ j → j < 420 → testState Parent cut 7 j = true := (range_split (range_split (range_split (range_split (range_split dataParent7_0 dataParent7_24) (range_split dataParent7_48 dataParent7_72)) (range_split (range_split dataParent7_96 dataParent7_120) (range_split dataParent7_144 dataParent7_168))) (range_split (range_split (range_split dataParent7_192 dataParent7_216) (range_split dataParent7_240 dataParent7_264)) (range_split (range_split dataParent7_288 dataParent7_312) (range_split dataParent7_336 dataParent7_360)))) (range_split dataParent7_384 dataParent7_408))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem dataParent8_0 : ∀ j, 0 ≤ j → j < 24 → testState Parent cut 8 j = true :=
  span_ok (by decide +kernel : span (testState Parent cut 8) 24 0 = true)

theorem levelParent8 : ∀ j, 0 ≤ j → j < 24 → testState Parent cut 8 j = true := dataParent8_0

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem dataParent9_0 : ∀ j, 0 ≤ j → j < 1 → testState Parent cut 9 j = true :=
  span_ok (by decide +kernel : span (testState Parent cut 9) 1 0 = true)

theorem levelParent9 : ∀ j, 0 ≤ j → j < 1 → testState Parent cut 9 j = true := dataParent9_0

theorem levelsParent : ∀ s ≤ 9, ∀ i < count Parent s, testState Parent cut s i = true := by
  intro s hs
  interval_cases s

  · intro i hi
    change i < 0 at hi
    omega

  · intro i hi
    change i < 0 at hi
    omega

  · exact fun i hi => levelParent2 i (Nat.zero_le i) hi

  · exact fun i hi => levelParent3 i (Nat.zero_le i) hi

  · exact fun i hi => levelParent4 i (Nat.zero_le i) hi

  · exact fun i hi => levelParent5 i (Nat.zero_le i) hi

  · exact fun i hi => levelParent6 i (Nat.zero_le i) hi

  · exact fun i hi => levelParent7 i (Nat.zero_le i) hi

  · exact fun i hi => levelParent8 i (Nat.zero_le i) hi

  · exact fun i hi => levelParent9 i (Nat.zero_le i) hi

theorem lowParent : Lower (dom Parent) Parent.roots Parent.target 10 :=
  verifiedLower (C := Parent) (cut := cut) (cap := 9) (start := 5)
    (by decide) (by decide +kernel) cut_sound
    goodCacheParent levelsParent (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide)

def sampleRows : List Nat := [2, 3, 5, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 23, 24, 25, 33, 34, 35, 36, 37, 38, 40, 41, 42, 48, 49]
def domain : Nat := dom Parent
def roots : List Nat := Parent.roots

def pt6 (r : Nat) : Fin 6 → Bool := fun i => (sampleRows.getD r 0).testBit i.val
theorem roots_bits : ∀ r : Fin 30, roots.map (·.testBit r.val) = List.ofFn (pt6 r.val) := by decide +kernel
theorem domain_lt : ∀ r : Fin 30, domain.testBit r.val = true := by decide +kernel
theorem lower_to_circuit6 (f : (Fin 6 → Bool) → Bool) (T lb : Nat)
    (hT : ∀ r : Fin 30, T.testBit r.val = f (pt6 r.val))
    (hncT : ¬ IsConst domain T)
    (hlow : Lower domain roots T lb) :
    ∀ t : ℕ, HasCircuitSize 6 f t → lb ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ roots, Avail mask256 roots v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates roots hfan 0 roots roots rfl hsup0
  set out := (execN C.gates roots).getD C.output 0
  have hout : out &&& domain = T &&& domain := by
    apply Nat.eq_of_testBit_eq; intro r
    rw [Nat.testBit_and, Nat.testBit_and]
    by_cases hlt : r < 30
    · rw [domain_lt ⟨r, hlt⟩, Bool.and_true, Bool.and_true]
      have h1 := execN_bit C.gates roots r (by omega) (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [roots_bits ⟨r, hlt⟩] at h2
      have hgd : ((execN C.gates roots).map (·.testBit r)).getD C.output false =
          out.testBit r := by
        simp only [out, List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates roots)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      exact h2.trans ((hev (pt6 r)).trans (hT ⟨r, hlt⟩).symm)
    · have hd : domain.testBit r = false := by
        apply Nat.testBit_lt_two_pow
        have h64 : domain < 2 ^ 30 := by decide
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

def baseFn (x : Fin 6 → Bool) : Bool := (18446744043641413632 : Nat).testBit (tableIndex x)
theorem target_ok : ∀ r : Fin 30, Parent.target.testBit r.val = baseFn (pt6 r.val) := by decide +kernel
theorem lower : ∀ t : Nat, HasCircuitSize 6 baseFn t → 10 ≤ t :=
  lower_to_circuit6 baseFn Parent.target 10 target_ok (by
    change ¬ (Parent.target &&& domain = 0 ∨ Parent.target &&& domain = domain)
    decide +kernel) lowParent

end PEqualNP.Outside.V_meta_112234__k11.Data

namespace PEqualNP.Outside.V_meta_112234__k11
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def fn : (Fin 7 → Bool) → Bool := fun x : Fin 7 → Bool => (340282366920938462891525524589371195392 : ℕ).testBit (tableIndex x)
def wit : Circuit := ⟨[⟨.or, [0, 1]⟩, ⟨.or, [4, 2]⟩, ⟨.and, [4, 3]⟩, ⟨.or, [9, 6]⟩, ⟨.or, [4, 3]⟩, ⟨.or, [11, 5]⟩, ⟨.and, [7, 10]⟩, ⟨.or, [13, 5]⟩, ⟨.and, [8, 14]⟩, ⟨.and, [12, 6]⟩, ⟨.or, [15, 16]⟩], 17⟩

set_option maxRecDepth 40000 in
theorem upper : HasCircuitSize 7 fn 11 :=
  ⟨wit, by simp [wit, FanInTwo], by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_112234__k11

namespace PEqualNP.Outside.V_meta_112234__k11.Rename
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

lemma getD_snoc_eq {α : Type} (L : List α) (S d : α) : (L ++ [S]).getD L.length d = S := by
  simp

def wmap (n m : ℕ) (π : Fin n → Fin m) (w : ℕ) : ℕ :=
  if h : w < n then (π ⟨w, h⟩ : ℕ) else w - n + m

def relGate (n m : ℕ) (π : Fin n → Fin m) (g : Gate) : Gate :=
  ⟨g.op, g.inputs.map (wmap n m π)⟩

def relabel (n m : ℕ) (π : Fin n → Fin m) (C : Circuit) : Circuit :=
  ⟨C.gates.map (relGate n m π), wmap n m π C.output⟩

def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

def Rel (n m : ℕ) (π : Fin n → Fin m) (W W' : List Bool) : Prop :=
  n ≤ W.length ∧ W'.length + n = W.length + m ∧
    ∀ w : ℕ, W'.getD (wmap n m π w) false = W.getD w false

lemma rel_step (n m : ℕ) (π : Fin n → Fin m) (W W' : List Bool) (g : Gate)
    (h : Rel n m π W W') : Rel n m π (step W g) (step W' (relGate n m π g)) := by
  obtain ⟨h1, h2, h3⟩ := h
  have hv : (relGate n m π g).op.eval
      ((relGate n m π g).inputs.map fun i => W'.getD i false)
      = g.op.eval (g.inputs.map fun i => W.getD i false) := by
    simp only [relGate, List.map_map]
    congr 1
    apply List.map_congr_left
    intro a _
    exact h3 a
  refine ⟨by simp [step]; omega, by simp [step]; omega, ?_⟩
  intro w
  simp only [step, hv]
  rcases Nat.lt_trichotomy w W.length with hw | hw | hw
  · have hlt : wmap n m π w < W'.length := by
      unfold wmap
      split
      · have := (π ⟨w, by assumption⟩).2; omega
      · omega
    rw [List.getD_append _ _ _ _ hlt, List.getD_append _ _ _ _ hw]
    exact h3 w
  · have he : wmap n m π w = W'.length := by
      unfold wmap
      split
      · omega
      · omega
    rw [he, hw, getD_snoc_eq, getD_snoc_eq]
  · have hge : W'.length + 1 ≤ wmap n m π w := by
      unfold wmap
      split
      · omega
      · omega
    rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]

lemma rel_fold (n m : ℕ) (π : Fin n → Fin m) (gs : List Gate) :
    ∀ W W' : List Bool, Rel n m π W W' →
      Rel n m π (gs.foldl step W) ((gs.map (relGate n m π)).foldl step W') := by
  induction gs with
  | nil => intro W W' h; exact h
  | cons g gs ih =>
    intro W W' h
    exact ih _ _ (rel_step n m π W W' g h)

lemma rel_init (n m : ℕ) (π : Fin n → Fin m) (x : Fin m → Bool) :
    Rel n m π (List.ofFn (x ∘ π)) (List.ofFn x) := by
  refine ⟨by simp, by simp; omega, ?_⟩
  intro w
  unfold wmap
  split
  · rename_i hw
    rw [List.getD_eq_getElem _ _ (by simp), List.getD_eq_getElem _ _ (by simpa using hw)]
    simp
  · rename_i hw
    rw [List.getD_eq_default _ _ (by simp), List.getD_eq_default _ _ (by simp; omega)]

theorem preserves {n : ℕ} {f : (Fin n → Bool) → Bool} {s : ℕ}
    (pi : Fin n → Fin n) (h : HasCircuitSize n f s) :
    HasCircuitSize n (fun x => f (x ∘ pi)) s := by
  obtain ⟨C, hf, hs, he⟩ := h
  refine ⟨relabel n n pi C, ?_, by simpa [Circuit.size, relabel] using hs, ?_⟩
  · intro g hg
    obtain ⟨g0, h0, rfl⟩ := List.mem_map.mp hg
    simpa [relGate] using hf g0 h0
  · intro x
    exact (rel_fold n n pi C.gates _ _ (rel_init n n pi x)).2.2 C.output |>.trans (he (x ∘ pi))

end PEqualNP.Outside.V_meta_112234__k11.Rename

namespace PEqualNP.Outside.V_meta_112234__k11.Cofactor
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

abbrev BFn (n : ℕ) := (Fin n → Bool) → Bool

def wiresFrom (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w

theorem wiresFrom_append (gs gs' : List Gate) (w : List Bool) :
    wiresFrom (gs ++ gs') w = wiresFrom gs' (wiresFrom gs w) := by
  simp [wiresFrom, List.foldl_append]

theorem wiresFrom_prefix (gs : List Gate) : ∀ w : List Bool,
    ∃ t : List Bool, wiresFrom gs w = w ++ t ∧ t.length = gs.length := by
  induction gs with
  | nil => intro w; exact ⟨[], by simp [wiresFrom], rfl⟩
  | cons g gs ih =>
    intro w
    obtain ⟨t, ht, hl⟩ := ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
    refine ⟨g.op.eval (g.inputs.map fun i => w.getD i false) :: t, ?_, by simp [hl]⟩
    have : wiresFrom (g :: gs) w
        = wiresFrom gs (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) := rfl
    rw [this, ht]; simp

theorem length_wiresFrom (gs : List Gate) (w : List Bool) :
    (wiresFrom gs w).length = w.length + gs.length := by
  obtain ⟨t, ht, hl⟩ := wiresFrom_prefix gs w
  rw [ht]; simp [hl]

theorem getD_wiresFrom (gs : List Gate) (w : List Bool) (i : ℕ) (h : i < w.length) :
    (wiresFrom gs w).getD i false = w.getD i false := by
  obtain ⟨t, ht, _⟩ := wiresFrom_prefix gs w
  rw [ht, List.getD_append _ _ _ _ h]

def Ok (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2

theorem getD_snoc_ne {α : Type} (L : List α) (S d : α) (j : ℕ) (h : j ≠ L.length) :
    (L ++ [S]).getD j d = L.getD j d := by
  by_cases hj : j < L.length
  · exact List.getD_append _ _ _ _ hj
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega)]

theorem getD_snoc_eq {α : Type} (L : List α) (S d : α) : (L ++ [S]).getD L.length d = S := by
  simp

theorem getD_snoc_len {α : Type} (L : List α) (S d : α) (k : ℕ) (h : L.length = k) :
    (L ++ [S]).getD k d = S := by
  subst h; simp

def gateSupp {n : ℕ} (L : List (Finset (Fin n))) (g : Gate) : Finset (Fin n) :=
  (g.inputs.map fun a => L.getD a ∅).foldr (· ∪ ·) ∅

theorem mem_foldr_union {n : ℕ} (l : List ℕ) (F : ℕ → Finset (Fin n)) (i : Fin n) :
    i ∈ (l.map F).foldr (· ∪ ·) ∅ ↔ ∃ a ∈ l, i ∈ F a := by
  induction l with
  | nil => simp
  | cons b l ih => simp [ih]

theorem mem_gateSupp {n : ℕ} (L : List (Finset (Fin n))) (g : Gate) (i : Fin n) :
    i ∈ gateSupp L g ↔ ∃ a ∈ g.inputs, i ∈ L.getD a ∅ :=
  mem_foldr_union _ _ _

def suppsFrom {n : ℕ} (gs : List Gate) (L : List (Finset (Fin n))) : List (Finset (Fin n)) :=
  gs.foldl (fun L g => L ++ [gateSupp L g]) L

def inputSupps (n : ℕ) : List (Finset (Fin n)) := List.ofFn fun i : Fin n => {i}

def Agree {n : ℕ} (x y : Fin n → Bool) (L : List (Finset (Fin n))) (w w' : List Bool) : Prop :=
  L.length = w.length ∧ w.length = w'.length ∧
    ∀ j : ℕ, (∀ i ∈ L.getD j ∅, x i = y i) → w.getD j false = w'.getD j false

theorem agree_wiresFrom {n : ℕ} (x y : Fin n → Bool) (gs : List Gate) :
    ∀ (L : List (Finset (Fin n))) (w w' : List Bool), Agree x y L w w' →
      Agree x y (suppsFrom gs L) (wiresFrom gs w) (wiresFrom gs w') := by
  induction gs with
  | nil => intro L w w' h; exact h
  | cons g gs ih =>
    intro L w w' h
    obtain ⟨h1, h2, h3⟩ := h
    apply ih (L ++ [gateSupp L g])
      (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
      (w' ++ [g.op.eval (g.inputs.map fun i => w'.getD i false)])
    refine ⟨by simp [h1], by simp [h2], ?_⟩
    intro j hj
    by_cases hjl : j = L.length
    · subst hjl
      rw [getD_snoc_eq] at hj
      rw [h1, getD_snoc_eq, h2, getD_snoc_eq]
      congr 1
      apply List.map_congr_left
      intro a ha
      exact h3 a (fun i hi => hj i ((mem_gateSupp L g i).2 ⟨a, ha, hi⟩))
    · rw [getD_snoc_ne _ _ _ _ hjl] at hj
      rw [getD_snoc_ne _ _ _ _ (by omega), getD_snoc_ne _ _ _ _ (by omega)]
      exact h3 j hj

theorem agree_inputs {n : ℕ} (x y : Fin n → Bool) :
    Agree x y (inputSupps n) (List.ofFn x) (List.ofFn y) := by
  refine ⟨by simp [inputSupps], by simp, ?_⟩
  intro j hj
  by_cases hjn : j < n
  · have hx : x ⟨j, hjn⟩ = y ⟨j, hjn⟩ := hj _ (by simp [inputSupps, hjn])
    simp [hjn, hx]
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]

def Cnt {n : ℕ} (t : ℕ) (L : List (Finset (Fin n))) : Prop :=
  ∀ W : Finset ℕ, (W.biUnion fun j => L.getD j ∅).card ≤ t + W.card

theorem cnt_inputs {n : ℕ} : Cnt 0 (inputSupps n) := by
  intro W
  refine le_trans Finset.card_biUnion_le ?_
  rw [zero_add, Finset.card_eq_sum_ones]
  apply Finset.sum_le_sum
  intro j _
  by_cases hjn : j < n
  · simp [inputSupps, hjn]
  · rw [List.getD_eq_default _ _ (by simp [inputSupps]; omega)]; simp

theorem cnt_step {n : ℕ} (t : ℕ) (L : List (Finset (Fin n))) (g : Gate) (hg : g.inputs.length ≤ 2)
    (h : Cnt t L) : Cnt (t + 1) (L ++ [gateSupp L g]) := by
  intro W
  by_cases hW : L.length ∈ W
  · have hsub : (W.biUnion fun j => (L ++ [gateSupp L g]).getD j ∅)
        ⊆ ((W.erase L.length ∪ g.inputs.toFinset).biUnion fun j => L.getD j ∅) := by
      intro i hi
      rw [Finset.mem_biUnion] at hi ⊢
      obtain ⟨j, hjW, hij⟩ := hi
      by_cases hjl : j = L.length
      · subst hjl
        rw [getD_snoc_eq] at hij
        obtain ⟨a, ha, hia⟩ := (mem_gateSupp L g i).1 hij
        exact ⟨a, Finset.mem_union_right _ (List.mem_toFinset.2 ha), hia⟩
      · rw [getD_snoc_ne _ _ _ _ hjl] at hij
        exact ⟨j, Finset.mem_union_left _ (Finset.mem_erase.2 ⟨hjl, hjW⟩), hij⟩
    have hc1 : (W.erase L.length ∪ g.inputs.toFinset).card ≤ (W.card - 1) + 2 := by
      refine le_trans (Finset.card_union_le _ _) ?_
      rw [Finset.card_erase_of_mem hW]
      exact Nat.add_le_add_left (le_trans (List.toFinset_card_le _) hg) _
    have hWpos : 1 ≤ W.card := Finset.card_pos.2 ⟨_, hW⟩
    have := h (W.erase L.length ∪ g.inputs.toFinset)
    have := Finset.card_le_card hsub
    omega
  · have heq : (W.biUnion fun j => (L ++ [gateSupp L g]).getD j ∅)
        = (W.biUnion fun j => L.getD j ∅) := by
      apply Finset.biUnion_congr rfl
      intro j hj
      exact getD_snoc_ne _ _ _ _ (fun e => hW (e ▸ hj))
    rw [heq]
    have := h W
    omega

theorem cnt_suppsFrom {n : ℕ} (gs : List Gate) : ∀ (t : ℕ) (L : List (Finset (Fin n))),
    (∀ g ∈ gs, Ok g) → Cnt t L → Cnt (t + gs.length) (suppsFrom gs L) := by
  induction gs with
  | nil => intro t L _ h; exact h
  | cons g gs ih =>
    intro t L hok h
    have := ih (t + 1) (L ++ [gateSupp L g]) (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
      (cnt_step t L g (hok g List.mem_cons_self).2 h)
    rw [List.length_cons, show t + (gs.length + 1) = t + 1 + gs.length by omega]
    exact this

theorem dep_lower_set (n : ℕ) (f : (Fin n → Bool) → Bool) (T : Finset (Fin n))
    (hdep : ∀ i ∈ T, ∃ x : Fin n → Bool, f (Function.update x i (!x i)) ≠ f x)
    (s : ℕ) (h : HasCircuitSize n f s) : T.card ≤ s + 1 := by
  obtain ⟨C, ok, hsz, hev⟩ := h
  have hsz' : C.gates.length ≤ s := hsz
  set S := (suppsFrom C.gates (inputSupps n)).getD C.output ∅ with hS
  have hall : T ⊆ S := by
    intro i hiT
    by_contra hi
    obtain ⟨x, hx⟩ := hdep i hiT
    apply hx
    have hag := (agree_wiresFrom (Function.update x i (!x i)) x C.gates _ _ _
      (agree_inputs _ _)).2.2 C.output (by
        intro k hk
        have : k ≠ i := fun e => hi (e ▸ hk)
        simp [Function.update_of_ne this])
    rw [← hev, ← hev]
    exact hag
  have hc := cnt_suppsFrom C.gates 0 (inputSupps n) ok cnt_inputs {C.output}
  simp only [Finset.singleton_biUnion, Finset.card_singleton, zero_add] at hc
  rw [← hS] at hc
  have := Finset.card_le_card hall
  omega

def normGate (g : Gate) : Gate :=
  match g.op with
  | GateOp.not => ⟨GateOp.not, g.inputs.take 1⟩
  | _ => g

theorem normGate_eval (g : Gate) (F : ℕ → Bool) :
    (normGate g).op.eval ((normGate g).inputs.map F) = g.op.eval (g.inputs.map F) := by
  obtain ⟨op, inputs⟩ := g
  cases op <;> simp only [normGate]
  cases inputs <;> simp [GateOp.eval]

def NOk (g : Gate) : Prop := Ok g ∧ (g.op = GateOp.not → g.inputs.length ≤ 1)

theorem normGate_nok (g : Gate) (h : Ok g) : NOk (normGate g) := by
  obtain ⟨op, inputs⟩ := g
  obtain ⟨hop, hlen⟩ := h
  rcases hop with h | h | h
  · have : op = GateOp.and := h
    subst this; exact ⟨⟨Or.inl rfl, hlen⟩, by simp [normGate]⟩
  · have : op = GateOp.or := h
    subst this; exact ⟨⟨Or.inr (Or.inl rfl), hlen⟩, by simp [normGate]⟩
  · have : op = GateOp.not := h
    subst this
    refine ⟨⟨Or.inr (Or.inr rfl), ?_⟩, fun _ => ?_⟩ <;> simp [normGate] <;> omega

theorem wiresFrom_norm (gs : List Gate) : ∀ w : List Bool,
    wiresFrom (gs.map normGate) w = wiresFrom gs w := by
  induction gs with
  | nil => intro w; rfl
  | cons g gs ih =>
    intro w
    have s1 : wiresFrom ((g :: gs).map normGate) w = wiresFrom (gs.map normGate)
        (w ++ [(normGate g).op.eval ((normGate g).inputs.map fun i => w.getD i false)]) := rfl
    have s2 : wiresFrom (g :: gs) w
        = wiresFrom gs (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) := rfl
    rw [s1, s2, normGate_eval, ih]

abbrev Stat := Sum Bool ℕ

def statVal (w : List Bool) : Stat → Bool
  | Sum.inl c => c
  | Sum.inr j => w.getD j false

def statValid (m : ℕ) : Stat → Prop
  | Sum.inl _ => True
  | Sum.inr j => j < m

def simpNot (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Sum.inl true)
  | Sum.inl c :: _ => (none, Sum.inl (!c))
  | Sum.inr j :: _ => (some ⟨GateOp.not, [j]⟩, Sum.inr m)

def simpAnd (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Sum.inl true)
  | [Sum.inl c] => (none, Sum.inl c)
  | [Sum.inr j] => (none, Sum.inr j)
  | [Sum.inl c, Sum.inl d] => (none, Sum.inl (c && d))
  | [Sum.inl c, Sum.inr j] => (none, bif c then Sum.inr j else Sum.inl false)
  | [Sum.inr j, Sum.inl c] => (none, bif c then Sum.inr j else Sum.inl false)
  | [Sum.inr j, Sum.inr k] => (some ⟨GateOp.and, [j, k]⟩, Sum.inr m)
  | _ => (none, Sum.inl false)

def simpOr (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Sum.inl false)
  | [Sum.inl c] => (none, Sum.inl c)
  | [Sum.inr j] => (none, Sum.inr j)
  | [Sum.inl c, Sum.inl d] => (none, Sum.inl (c || d))
  | [Sum.inl c, Sum.inr j] => (none, bif c then Sum.inl true else Sum.inr j)
  | [Sum.inr j, Sum.inl c] => (none, bif c then Sum.inl true else Sum.inr j)
  | [Sum.inr j, Sum.inr k] => (some ⟨GateOp.or, [j, k]⟩, Sum.inr m)
  | _ => (none, Sum.inl false)

def simplify (op : GateOp) (m : ℕ) (ins : List Stat) : Option Gate × Stat :=
  match op with
  | GateOp.and => simpAnd m ins
  | GateOp.or => simpOr m ins
  | GateOp.not => simpNot m ins
  | _ => (none, Sum.inl false)

def CleanG (m : ℕ) (g : Gate) : Prop :=
  (g.op = GateOp.not ∧ ∃ j, j < m ∧ g.inputs = [j]) ∨
  ((g.op = GateOp.and ∨ g.op = GateOp.or) ∧ ∃ j k, j < m ∧ k < m ∧ g.inputs = [j, k])

theorem cleanG_lt {m : ℕ} {g : Gate} (h : CleanG m g) : ∀ a ∈ g.inputs, a < m := by
  rcases h with ⟨_, j, hj, hin⟩ | ⟨_, j, k, hj, hk, hin⟩
  · intro a ha; simp [hin] at ha; omega
  · intro a ha; simp [hin] at ha; rcases ha with rfl | rfl <;> omega

def CleanL (n : ℕ) (gs : List Gate) : Prop :=
  ∀ p g, gs[p]? = some g → CleanG (n + p) g

theorem simplify_ok (op : GateOp) (m : ℕ) (ins : List Stat) :
    ∀ g ∈ (simplify op m ins).1, Ok g := by
  intro g hg
  cases op <;> simp only [simplify] at hg
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpAnd] at hg <;> (subst hg; simp [Ok])
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpOr] at hg <;> (subst hg; simp [Ok])
  · rcases ins with _ | ⟨a, l⟩ <;> (try cases a) <;>
      simp [simpNot] at hg <;> (subst hg; simp [Ok])
  · simp at hg
  · simp at hg

theorem simplify_clean (op : GateOp) (m : ℕ) (ins : List Stat)
    (hv : ∀ s ∈ ins, statValid m s) :
    ∀ g ∈ (simplify op m ins).1, CleanG m g := by
  intro g hg
  cases op <;> simp only [simplify] at hg
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpAnd] at hg
    subst hg
    exact Or.inr ⟨Or.inl rfl, _, _, hv (Sum.inr _) (by simp), hv (Sum.inr _) (by simp), rfl⟩
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpOr] at hg
    subst hg
    exact Or.inr ⟨Or.inr rfl, _, _, hv (Sum.inr _) (by simp), hv (Sum.inr _) (by simp), rfl⟩
  · rcases ins with _ | ⟨a, l⟩ <;> (try cases a) <;> simp [simpNot] at hg
    subst hg
    exact Or.inl ⟨rfl, _, hv (Sum.inr _) (by simp), rfl⟩
  · simp at hg
  · simp at hg

theorem simplify_count (op : GateOp) (m : ℕ) (ins : List Stat)
    (hop : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not) (hlen : ins.length ≤ 2)
    (hnot : op = GateOp.not → ins.length ≤ 1) (hc : ∃ c, Sum.inl c ∈ ins) :
    (simplify op m ins).1 = none := by
  obtain ⟨c, hc⟩ := hc
  rcases hop with rfl | rfl | rfl
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp_all [simplify, simpAnd]
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp_all [simplify, simpOr]
  · have := hnot rfl
    rcases ins with _ | ⟨a, _ | ⟨b, l⟩⟩ <;> (try cases a) <;> simp_all [simplify, simpNot]

theorem simplify_sound (op : GateOp) (hop : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not)
    (w : List Bool) (ins : List Stat) (hlen : ins.length ≤ 2)
    (hv : ∀ s ∈ ins, statValid w.length s) :
    statValid (w.length + (simplify op w.length ins).1.toList.length) (simplify op w.length ins).2 ∧
    statVal (wiresFrom (simplify op w.length ins).1.toList w) (simplify op w.length ins).2
      = op.eval (ins.map (statVal w)) := by
  rcases hop with rfl | rfl | rfl
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩
    · simp [simplify, simpAnd, statValid, statVal, GateOp.eval]
    · cases a <;> simp_all [simplify, simpAnd, statValid, statVal, GateOp.eval, wiresFrom]
    · cases a <;> cases b <;> (try rename_i c e; cases c) <;> (try cases e) <;>
        simp_all [simplify, simpAnd, statValid, statVal, GateOp.eval, wiresFrom]
    · simp at hlen
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩
    · simp [simplify, simpOr, statValid, statVal, GateOp.eval]
    · cases a <;> simp_all [simplify, simpOr, statValid, statVal, GateOp.eval, wiresFrom]
    · cases a <;> cases b <;> (try rename_i c e; cases c) <;> (try cases e) <;>
        simp_all [simplify, simpOr, statValid, statVal, GateOp.eval, wiresFrom]
    · simp at hlen
  · rcases ins with _ | ⟨a, l⟩
    · simp [simplify, simpNot, statValid, statVal, GateOp.eval]
    · cases a <;> simp_all [simplify, simpNot, statValid, statVal, GateOp.eval, wiresFrom]

def elimStep (n : ℕ) (acc : List Stat × List Gate) (g : Gate) : List Stat × List Gate :=
  (acc.1 ++ [(simplify g.op (n + acc.2.length)
      (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).2],
    acc.2 ++ (simplify g.op (n + acc.2.length)
      (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1.toList)

def elim (n : ℕ) (gs : List Gate) (acc : List Stat × List Gate) : List Stat × List Gate :=
  gs.foldl (elimStep n) acc

theorem elim_cons (n : ℕ) (g : Gate) (gs : List Gate) (acc : List Stat × List Gate) :
    elim n (g :: gs) acc = elim n gs (elimStep n acc g) := rfl

theorem elim_append (n : ℕ) (pre post : List Gate) (acc : List Stat × List Gate) :
    elim n (pre ++ post) acc = elim n post (elim n pre acc) := by
  simp [elim, List.foldl_append]

theorem elim_fst_len (n : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (elim n gs acc).1.length = acc.1.length + gs.length := by
  induction gs with
  | nil => intro acc; rfl
  | cons g gs ih =>
    intro acc
    rw [elim_cons, ih]
    simp only [elimStep, List.length_append, List.length_cons, List.length_nil]
    omega

theorem elim_getD (n k : ℕ) (d : Stat) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    k < acc.1.length → (elim n gs acc).1.getD k d = acc.1.getD k d := by
  induction gs with
  | nil => intro acc _; rfl
  | cons g gs ih =>
    intro acc hk
    rw [elim_cons, ih (elimStep n acc g) (by simp [elimStep]; omega)]
    exact getD_snoc_ne _ _ _ _ (by omega)

theorem toList_length_le {α : Type} (o : Option α) : o.toList.length ≤ 1 := by
  cases o <;> simp

theorem elim_ok (n : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (∀ g ∈ acc.2, Ok g) → ∀ g ∈ (elim n gs acc).2, Ok g := by
  induction gs with
  | nil => intro acc h; exact h
  | cons g gs ih =>
    intro acc h
    apply ih (elimStep n acc g)
    intro g' hg'
    rcases List.mem_append.1 hg' with h1 | h1
    · exact h g' h1
    · exact simplify_ok _ _ _ g' (by simpa using h1)

theorem elim_len (n : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (elim n gs acc).2.length ≤ acc.2.length + gs.length := by
  induction gs with
  | nil => intro acc; simp [elim]
  | cons g gs ih =>
    intro acc
    have h1 := ih (elimStep n acc g)
    have h2 : (elimStep n acc g).2.length ≤ acc.2.length + 1 := by
      simp only [elimStep, List.length_append]
      have := toList_length_le (simplify g.op (n + acc.2.length)
        (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1
      omega
    rw [elim_cons, List.length_cons]; omega

theorem elim_len_lt (n k : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (∀ g ∈ gs, NOk g) → k < acc.1.length → (∃ c, acc.1.getD k (Sum.inl false) = Sum.inl c) →
    (∃ g ∈ gs, k ∈ g.inputs) → (elim n gs acc).2.length + 1 ≤ acc.2.length + gs.length := by
  induction gs with
  | nil => intro acc _ _ _ h; obtain ⟨g, hg, _⟩ := h; simp at hg
  | cons g gs ih =>
    intro acc hok hk hc hex
    rw [elim_cons, List.length_cons]
    by_cases hkg : k ∈ g.inputs
    · obtain ⟨c, hc⟩ := hc
      have hnok := hok g List.mem_cons_self
      have hnone : (simplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1 = none := by
        apply simplify_count
        · exact hnok.1.1
        · simpa using hnok.1.2
        · intro h; simpa using hnok.2 h
        · exact ⟨c, List.mem_map.2 ⟨k, hkg, hc⟩⟩
      have h2 : (elimStep n acc g).2.length = acc.2.length := by
        show (acc.2 ++ (simplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1.toList).length = _
        rw [hnone]; simp
      have := elim_len n gs (elimStep n acc g)
      omega
    · have hex' : ∃ g' ∈ gs, k ∈ g'.inputs := by
        obtain ⟨g', hg', hk'⟩ := hex
        rcases List.mem_cons.1 hg' with rfl | h
        · exact absurd hk' hkg
        · exact ⟨g', h, hk'⟩
      have h1 := ih (elimStep n acc g) (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
        (by simp [elimStep]; omega)
        (by
          obtain ⟨c, hc⟩ := hc
          refine ⟨c, ?_⟩
          simp only [elimStep]
          rw [getD_snoc_ne _ _ _ _ (by omega)]; exact hc)
        hex'
      have h2 : (elimStep n acc g).2.length ≤ acc.2.length + 1 := by
        simp only [elimStep, List.length_append]
        have := toList_length_le (simplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1
        omega
      omega

theorem statValid_mono {m m' : ℕ} (h : m ≤ m') : ∀ s : Stat, statValid m s → statValid m' s
  | Sum.inl _, _ => trivial
  | Sum.inr _, hj => lt_of_lt_of_le hj h

theorem statVal_append (w t : List Bool) : ∀ s : Stat, statValid w.length s →
    statVal (w ++ t) s = statVal w s
  | Sum.inl _, _ => rfl
  | Sum.inr _, hj => List.getD_append _ _ _ _ hj

def Inv (n : ℕ) (y : List Bool) (w : List Bool) (acc : List Stat × List Gate) : Prop :=
  acc.1.length = w.length ∧ ∀ i : ℕ,
    statValid (n + acc.2.length) (acc.1.getD i (Sum.inl false)) ∧
    statVal (wiresFrom acc.2 y) (acc.1.getD i (Sum.inl false)) = w.getD i false

theorem inv_elim (n : ℕ) (y : List Bool) (hy : y.length = n) (gs : List Gate) :
    ∀ (w : List Bool) (acc : List Stat × List Gate), (∀ g ∈ gs, Ok g) → Inv n y w acc →
      Inv n y (wiresFrom gs w) (elim n gs acc) := by
  induction gs with
  | nil => intro w acc _ h; exact h
  | cons g gs ih =>
    intro w acc hok h
    apply ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) (elimStep n acc g)
      (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
    obtain ⟨hl, hi⟩ := h
    set w' := wiresFrom acc.2 y with hw'
    have lw' : w'.length = n + acc.2.length := by rw [hw', length_wiresFrom, hy]
    set ins := g.inputs.map fun i => acc.1.getD i (Sum.inl false) with hins
    have hgok := hok g List.mem_cons_self
    have hs := simplify_sound g.op hgok.1 w' ins (by simpa [hins] using hgok.2)
      (by
        intro s hs
        obtain ⟨a, _, rfl⟩ := List.mem_map.1 hs
        rw [lw']; exact (hi a).1)
    rw [lw'] at hs
    set r := simplify g.op (n + acc.2.length) ins with hr
    have hvals : ins.map (statVal w') = g.inputs.map fun i => w.getD i false := by
      rw [hins, List.map_map]
      apply List.map_congr_left
      intro a _
      exact (hi a).2
    have hnew : wiresFrom (acc.2 ++ r.1.toList) y = wiresFrom r.1.toList w' := by
      rw [wiresFrom_append]
    obtain ⟨t, ht, _⟩ := wiresFrom_prefix r.1.toList w'
    refine ⟨by simp [elimStep, hl], ?_⟩
    intro i
    show statValid (n + (acc.2 ++ r.1.toList).length) ((acc.1 ++ [r.2]).getD i (Sum.inl false)) ∧
      statVal (wiresFrom (acc.2 ++ r.1.toList) y) ((acc.1 ++ [r.2]).getD i (Sum.inl false)) = _
    rw [hnew, List.length_append, ← Nat.add_assoc]
    by_cases hil : i = acc.1.length
    · subst hil
      rw [getD_snoc_eq, hl, getD_snoc_eq]
      exact ⟨hs.1, by rw [hs.2, hvals]⟩
    · rw [getD_snoc_ne _ _ _ _ hil, getD_snoc_ne _ _ _ _ (by omega)]
      refine ⟨statValid_mono (by omega) _ (hi i).1, ?_⟩
      rw [ht, statVal_append _ _ _ (by rw [lw']; exact (hi i).1)]
      exact (hi i).2

theorem elim_clean (n : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (∀ g ∈ gs, Ok g) → (∀ i, statValid (n + acc.2.length) (acc.1.getD i (Sum.inl false))) →
    CleanL n acc.2 → CleanL n (elim n gs acc).2 := by
  induction gs with
  | nil => intro acc _ _ hc; exact hc
  | cons g gs ih =>
    intro acc hok hv hc
    have hstep := ih (elimStep n acc g) (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
    apply hstep
    · intro i
      set ins := g.inputs.map fun i => acc.1.getD i (Sum.inl false) with hins
      have hgok := hok g List.mem_cons_self
      have hs := simplify_sound g.op hgok.1 (List.replicate (n + acc.2.length) false) ins
        (by simpa [hins] using hgok.2)
        (by
          intro s hs
          obtain ⟨a, _, rfl⟩ := List.mem_map.1 hs
          simpa using hv a)
      simp only [List.length_replicate] at hs
      show statValid (n + (acc.2 ++ _).length) ((acc.1 ++ [_]).getD i (Sum.inl false))
      rw [List.length_append, ← Nat.add_assoc]
      by_cases hil : i = acc.1.length
      · subst hil; rw [getD_snoc_eq]; exact hs.1
      · rw [getD_snoc_ne _ _ _ _ hil]; exact statValid_mono (by omega) _ (hv i)
    · intro p g' hp
      simp only [elimStep] at hp
      by_cases hlt : p < acc.2.length
      · rw [List.getElem?_append_left hlt] at hp
        exact hc p g' hp
      · rw [List.getElem?_append_right (by omega)] at hp
        set r := simplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Sum.inl false)) with hr
        cases ho : r.1 with
        | none => simp [ho] at hp
        | some g0 =>
          rw [ho] at hp
          have hp0 : p - acc.2.length = 0 := by
            have := (List.getElem?_eq_some_iff.1 hp).1
            simp at this; omega
          have hpeq : p = acc.2.length := by omega
          rw [hp0] at hp
          simp at hp
          subst hp
          rw [hpeq]
          exact simplify_clean g.op (n + acc.2.length) _ (by
            intro s hs
            obtain ⟨a, _, rfl⟩ := List.mem_map.1 hs
            exact hv a) g0 (by rw [← hr, ho]; rfl)

def initStats (n : ℕ) (b : Bool) : List Stat :=
  List.ofFn (fun i : Fin n => Sum.inr (i : ℕ)) ++ [Sum.inl b]

theorem initStats_last (n : ℕ) (b : Bool) :
    (initStats n b).getD n (Sum.inl false) = Sum.inl b :=
  getD_snoc_len _ _ _ _ (by simp)

theorem inv_init (n : ℕ) (b : Bool) (y : Fin n → Bool) :
    Inv n (List.ofFn y) (List.ofFn y ++ [b]) (initStats n b, []) := by
  refine ⟨by simp [initStats], ?_⟩
  intro i
  have l1 : (List.ofFn (fun i : Fin n => (Sum.inr (i : ℕ) : Stat))).length = n := by simp
  have l2 : (List.ofFn y).length = n := by simp
  by_cases hin : i = n
  · subst hin
    simp only [initStats]
    rw [getD_snoc_len _ _ _ _ l1, getD_snoc_len _ _ _ _ l2]
    exact ⟨trivial, rfl⟩
  · simp only [initStats]
    rw [getD_snoc_ne _ _ _ _ (by omega), getD_snoc_ne _ _ _ _ (by omega)]
    by_cases hlt : i < n
    · simp [hlt, statValid, statVal, wiresFrom]
    · rw [List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by omega)]
      exact ⟨trivial, rfl⟩

theorem ofFn_snoc (n : ℕ) (y : Fin n → Bool) (b : Bool) :
    List.ofFn (Fin.snoc y b : Fin (n + 1) → Bool) = List.ofFn y ++ [b] := by
  rw [List.ofFn_succ']
  simp

theorem supp_noread (n : ℕ) (gs : List Gate) : ∀ L : List (Finset (Fin (n + 1))),
    (∀ g ∈ gs, n ∉ g.inputs) → (∀ j : ℕ, j ≠ n → Fin.last n ∉ L.getD j ∅) →
    ∀ j : ℕ, j ≠ n → Fin.last n ∉ (suppsFrom gs L).getD j ∅ := by
  induction gs with
  | nil => intro L _ h; exact h
  | cons g gs ih =>
    intro L hno h
    apply ih (L ++ [gateSupp L g]) (fun g' hg' => hno g' (List.mem_cons_of_mem _ hg'))
    intro j hj
    by_cases hjl : j = L.length
    · subst hjl
      rw [getD_snoc_eq]
      intro hmem
      obtain ⟨a, ha, hia⟩ := (mem_gateSupp L g _).1 hmem
      exact h a (fun e => hno g List.mem_cons_self (e ▸ ha)) hia
    · rw [getD_snoc_ne _ _ _ _ hjl]; exact h j hj

theorem inputSupps_getD (m j : ℕ) (h : j < m) :
    (inputSupps m).getD j ∅ = {⟨j, h⟩} := by
  simp [inputSupps, h]

theorem inputSupps_noread (n : ℕ) : ∀ j : ℕ, j ≠ n →
    Fin.last n ∉ (inputSupps (n + 1)).getD j ∅ := by
  intro j hj
  by_cases hlt : j < n + 1
  · have e : (inputSupps (n + 1)).getD j ∅ = {⟨j, hlt⟩} := inputSupps_getD (n + 1) j hlt
    rw [e, Finset.mem_singleton]
    intro e'
    exact hj (by have := congrArg Fin.val e'; simpa using this.symm)
  · rw [List.getD_eq_default _ _ (by simp [inputSupps]; omega)]; simp

theorem gate_elim_one (n : ℕ) (f : (Fin (n + 1) → Bool) → Bool) (b : Bool) (s : ℕ)
    (hdep : ∃ x : Fin (n + 1) → Bool, f (Function.update x (Fin.last n) (!x (Fin.last n))) ≠ f x)
    (hnc : ∃ y y' : Fin n → Bool, f (Fin.snoc y b) ≠ f (Fin.snoc y' b))
    (h : HasCircuitSize (n + 1) f s) :
    ∃ s', s' + 1 ≤ s ∧ HasCircuitSize n (fun y : Fin n → Bool => f (Fin.snoc y b)) s' := by
  obtain ⟨C, ok, hsz, hev⟩ := h
  have hsz' : C.gates.length ≤ s := hsz
  set gs := C.gates.map normGate with hgs
  have hnok : ∀ g ∈ gs, NOk g := by
    intro g hg
    obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 hg
    exact normGate_nok g0 (ok g0 hg0)
  have hevg : ∀ x : Fin (n + 1) → Bool, (wiresFrom gs (List.ofFn x)).getD C.output false = f x := by
    intro x
    rw [hgs, wiresFrom_norm, ← hev x]; rfl
  set acc := elim n gs (initStats n b, []) with hacc
  have hinv : ∀ y : Fin n → Bool,
      Inv n (List.ofFn y) (wiresFrom gs (List.ofFn (Fin.snoc y b : Fin (n + 1) → Bool))) acc := by
    intro y
    rw [ofFn_snoc]
    exact inv_elim n _ (by simp) gs _ _ (fun g hg => (hnok g hg).1) (inv_init n b y)
  have hval : ∀ y : Fin n → Bool,
      statVal (wiresFrom acc.2 (List.ofFn y)) (acc.1.getD C.output (Sum.inl false))
        = f (Fin.snoc y b) := by
    intro y
    rw [((hinv y).2 C.output).2, hevg]
  cases hst : acc.1.getD C.output (Sum.inl false) with
  | inl c =>
    exfalso
    obtain ⟨y, y', hne⟩ := hnc
    apply hne
    rw [← hval y, ← hval y', hst]; rfl
  | inr j =>
    have hlen : acc.2.length + 1 ≤ s := by
      by_cases hread : ∃ g ∈ gs, n ∈ g.inputs
      · have := elim_len_lt n n gs (initStats n b, []) hnok (by simp [initStats])
          ⟨b, getD_snoc_len _ _ _ _ (by simp)⟩ hread
        rw [← hacc] at this
        have hl : gs.length = C.gates.length := by simp [hgs]
        simp only [List.length_nil, zero_add] at this
        omega
      · exfalso
        push Not at hread
        have hout : C.output ≠ n := by
          intro e
          rw [e, hacc, elim_getD n n _ gs _ (by simp [initStats])] at hst
          have hb : (initStats n b).getD n (Sum.inl false) = Sum.inl b :=
            getD_snoc_len _ _ _ _ (by simp)
          rw [show ((initStats n b, ([] : List Gate))).1 = initStats n b from rfl, hb] at hst
          cases hst
        obtain ⟨x, hx⟩ := hdep
        apply hx
        have hns := supp_noread n gs (inputSupps (n + 1)) hread (inputSupps_noread n) C.output hout
        have hag := (agree_wiresFrom (Function.update x (Fin.last n) (!x (Fin.last n))) x gs _ _ _
          (agree_inputs _ _)).2.2 C.output (by
            intro k hk
            have : k ≠ Fin.last n := fun e => hns (e ▸ hk)
            simp [Function.update_of_ne this])
        rw [← hevg, ← hevg]
        exact hag
    refine ⟨acc.2.length, hlen, ⟨acc.2, j⟩, elim_ok n gs _ (by simp), le_refl _, ?_⟩
    intro y
    have := hval y
    rw [hst] at this
    exact this

end PEqualNP.Outside.V_meta_112234__k11.Cofactor
namespace PEqualNP.Outside.V_meta_112234__k11

open PEqualNP.MetaComplexity

def pi : Fin 7 → Fin 7 := ![6, 0, 1, 2, 3, 4, 5]
def f7r (x : Fin 7 → Bool) : Bool := fn (x ∘ pi)
def f6r (x : Fin 6 → Bool) : Bool := f7r (Fin.snoc x false)

def pt {n : Nat} (r : Nat) (i : Fin n) : Bool := r.testBit i.val

theorem lift {n bnd : Nat} (f : (Fin (n + 1) → Bool) → Bool) (b : Bool)
    (hdep : ∃ x : Fin (n + 1) → Bool,
      f (Function.update x (Fin.last n) (!x (Fin.last n))) ≠ f x)
    (hnc : ∃ y y' : Fin n → Bool, f (Fin.snoc y b) ≠ f (Fin.snoc y' b))
    (hlo : ∀ t : Nat, HasCircuitSize n (fun x => f (Fin.snoc x b)) t → bnd ≤ t) :
    ∀ t : Nat, HasCircuitSize (n + 1) f t → bnd + 1 ≤ t := by
  intro t ht
  obtain ⟨s, ht', hs⟩ := Cofactor.gate_elim_one n f b t hdep hnc ht
  have := hlo s hs
  omega

theorem baseEq : ∀ x : Fin 6 → Bool, f6r x = Data.baseFn x := by decide +kernel
theorem lo6 : ∀ t : Nat, HasCircuitSize 6 f6r t → 10 ≤ t := by
  have h : f6r = Data.baseFn := funext baseEq
  rw [h]
  exact Data.lower
theorem lo7 : ∀ t : Nat, HasCircuitSize 7 f7r t → 11 ≤ t :=
  lift f7r false ⟨pt 12, by decide⟩ ⟨pt 0, pt 13, by decide⟩ lo6
theorem lower (t : Nat) (ht : HasCircuitSize 7 fn t) : 11 ≤ t :=
  lo7 t (Rename.preserves pi ht)
end PEqualNP.Outside.V_meta_112234__k11

theorem PEqualNP.Outside.V_meta_112234__k11 :
  (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920938462891525524589371195392 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920938462891525524589371195392 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t) := by
  exact ⟨PEqualNP.Outside.V_meta_112234__k11.upper, PEqualNP.Outside.V_meta_112234__k11.lower⟩

