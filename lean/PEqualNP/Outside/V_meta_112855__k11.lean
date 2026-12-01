import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_112855__k11_aux

namespace V_meta_77164__k10_aux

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

def dom_31 : Nat := 0xffffffff
def goal_31 : Nat := 0xe8888080e8888080e8888080e8888080e8888080e8888080e8888080e8888080
def roots_31 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_47 : Nat := 0xffff0000ffff
def goal_47 : Nat := 0xa888a88880808080a888a88880808080a888a88880808080a888a88880808080
def roots_47 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0xe888a888e8888080e888a888e8888080e888a888e8888080e888a888e8888080
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_31
def pairsG : List (Nat × Nat) := [(3, 7), (3, 19), (5, 7), (6, 7), (11, 15), (11, 27), (13, 15), (13, 29), (14, 15), (14, 30), (17, 19), (18, 19), (21, 23), (21, 29), (22, 23), (22, 30), (25, 27), (25, 29), (26, 27), (26, 30), (28, 29), (28, 30)]
def r1sG : List Nat := [3, 3, 5, 6, 11, 11, 13, 13, 14, 14, 17, 18, 21, 21, 22, 22, 25, 25, 26, 26, 28, 28]
def r2sG : List Nat := [7, 19, 7, 7, 15, 27, 15, 29, 15, 30, 19, 19, 23, 29, 23, 30, 27, 29, 27, 30, 29, 30]
def mpG : Nat := 0x3fffff
def pool6G : List Nat := [15449469099271]
def xsM : List Nat := roots_31.map (· &&& dom_31)
def goalM : Nat := goal_31 &&& dom_31
def NN : Nat → Nat
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x1f16380d
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffff000000000000000000000000000000000000000000000000000000000000ff00ff0000000000000000000000000000000000000000000000000000000000f0f0f0f000000000000000000000000000000000000000000000000000000000cccccccc00000000000000000000000000000000000000000000000000000000aaaaaaaa
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x46885
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 256 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3ffc0000000000000000000000000000000000000000000000000000000000003f03f0000000000000000000000000000000000000000000000000000000000030f3cc00000000000000000000000000000000000000000000000000000000000ccb3b00000000000000000000000000000000000000000000000000000000000334f7
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3ffea200000000000000000000000000000000000000000000000000000000003fa3f000000000000000000000000000000000000000000000000000000000003af3dd00000000000000000000000000000000000000000000000000000000002ddf7f0000000000000000000000000000000000000000000000000000000000177dff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 256 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 256 (i % 8)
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
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 52 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_31 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_31 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12)], [(0x2222222222222222222222222222222222222222222222222222222222222222, 1)], [(0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_31 == dom_31) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_31 goalM u ys) : RunD dom_31 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_31 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_31 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_31 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_31 roots_31 goal_31 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_31 goal_31 := by
    have h0 : isConstB dom_31 goal_31 = false := by decide +kernel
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

end S_31

theorem low_31 : Lower dom_31 roots_31 goal_31 6 := S_31.noCircuit

namespace S_47
def pairsG : List (Nat × Nat) := [(3, 7), (3, 35), (5, 7), (6, 7), (11, 15), (11, 43), (13, 15), (13, 45), (14, 15), (33, 35), (34, 35), (37, 39), (37, 45), (38, 39), (41, 43), (41, 45), (42, 43), (44, 45), (46, 47)]
def r1sG : List Nat := [3, 3, 5, 6, 11, 11, 13, 13, 14, 33, 34, 37, 37, 38, 41, 41, 42, 44, 46]
def r2sG : List Nat := [7, 35, 7, 7, 15, 43, 15, 45, 15, 35, 35, 39, 45, 39, 43, 45, 43, 45, 47]
def mpG : Nat := 0x7ffff
def pool6G : List Nat := [14341586625287, 40729395922723]
def xsM : List Nat := roots_47.map (· &&& dom_47)
def goalM : Nat := goal_47 &&& dom_47
def NN : Nat → Nat
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x3b576e79
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffff000000000000000000000000000000000000000000000000000000000000ff000000ff000000000000000000000000000000000000000000000000000000f0f00000f0f00000000000000000000000000000000000000000000000000000cccc0000cccc0000000000000000000000000000000000000000000000000000aaaa0000aaaa
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x46885
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 256 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x7fe00000000000000000000000000000000000000000000000000000000000007c1f000000000000000000000000000000000000000000000000000000000000639cc000000000000000000000000000000000000000000000000000000000005253b000000000000000000000000000000000000000000000000000000000000daf7
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x7fea2000000000000000000000000000000000000000000000000000000000007d1f0000000000000000000000000000000000000000000000000000000000006b9dd0000000000000000000000000000000000000000000000000000000000056f7f000000000000000000000000000000000000000000000000000000000007ffff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 256 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 256 (i % 8)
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
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 52 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_47 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_47 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0, 28)]]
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

namespace S_63
def pairsG : List (Nat × Nat) := [(3, 7), (3, 19), (3, 35), (5, 7), (6, 7), (11, 15), (11, 27), (11, 43), (13, 15), (13, 29), (13, 45), (14, 15), (14, 30), (17, 19), (18, 19), (21, 23), (21, 29), (22, 23), (22, 30), (25, 27), (25, 29), (26, 27), (26, 30), (28, 29), (28, 30), (33, 35), (34, 35), (37, 39), (37, 45), (38, 39), (41, 43), (41, 45), (42, 43), (44, 45), (46, 47), (46, 62), (49, 51), (50, 51), (53, 55), (53, 61), (54, 55), (54, 62), (57, 59), (57, 61), (58, 59), (58, 62), (60, 61), (60, 62)]
def r1sG : List Nat := [3, 3, 3, 5, 6, 11, 11, 11, 13, 13, 13, 14, 14, 17, 18, 21, 21, 22, 22, 25, 25, 26, 26, 28, 28, 33, 34, 37, 37, 38, 41, 41, 42, 44, 46, 46, 49, 50, 53, 53, 54, 54, 57, 57, 58, 58, 60, 60]
def r2sG : List Nat := [7, 19, 35, 7, 7, 15, 27, 43, 15, 29, 45, 15, 30, 19, 19, 23, 29, 23, 30, 27, 29, 27, 30, 29, 30, 35, 35, 39, 45, 39, 43, 45, 43, 45, 47, 62, 51, 51, 55, 61, 55, 62, 59, 61, 59, 62, 61, 62]
def mpG : Nat := 0xffffffffffff
def pool6G : List Nat := [64017496153363, 12322482226979, 66199238870813, 30842935979293, 14341855060743, 66203516995358, 14538651141933, 12327329866515, 14492228263175, 3527126358791, 63969428703006, 12293171450631, 66168486168350, 66168451958558, 14551534995229, 58472592705325, 14341856113415, 3389687407367, 66219992614686, 12323035875107, 66215697647389, 12327329859347, 14491406501677, 62900703987485, 66199238873885]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 3 => 2
  | 4 => 61
  | 5 => 383
  | 6 => 1235
  | 7 => 764
  | 8 => 46
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xfbe59536a0144189
  | 4, 0 => 0xfb899ecbf9ff30b5f6387392f3653607f2f253f0f20d18c4f01851d4de86fb6cddc24c6edacc35e4dab7e12ed4aeb660cd06d37ecb1a6f0cca56c630ca47f264beaa9daebd1ca4c1ba18f1bbb7bbf01fb4fa9766a289cd5e9e2ddd08994eae0d94aa71c98f15b24e8efcb0198d195d0f8ad9b63786c2145986508966835287e381a0b7d27f784f087f1d8b017c6b6ec879fd85df6ce6d3156c0433f868408534663a5af063bd58876154cebc6151b5605fbeda735d9c8bc654dbc9914f6eb9e54ed7534247e380664249137d40b4e0a53a584f1931ca4b3b2e3c211b2d081bff28a6fd4c2781343620d3f0501603d24600ead200
  | 5, 0 => 0x347b4f2e3420ed1030658aff303a89342ff537832ff0fca32f08af5d2e281b942def64c32c79a9c22c33e69f2ae7b9182aa797ff2a7508122a419e4027161fbe26ba183226961f8b26486d5624e0e81d24d3203b242f36f2224214712215dbee2187b16c2046abec202215df201d80a11f0918821c811c731c1121911a077bf218bfb0671603d246142d7e7e13bbf38b11876cf71168e2c10ef5be490e89c7bd0e2232980deb2bd90dd869d00d213aee0ce3b92d0ccfb8b40ca3b5de0c1362710b72d5760afe9ac80a716f9e090daa7f0784ed8807093d2d06f3c1a4052161660520446504561dce02ed717902ea2e910124939700f5961100993710002d40db
  | 5, 1 => 0x5bce23165b3a62ec5aa973135a723da35a36c20d59f3089e59df37c559ac20de5996a0465935f3ae58b4d596580ec08357e994e157b35c8957aaac0256d7bbe1569759555612588855fa39e255b358a0551f6d875513f8cc542f057e541f25c852eb2089529e3f3952253df04f798be34e86d1fd4de5590b4dd7bcc84d563c944bb8e6144a6830524a279e1449923ccd488ae7494749a25f4620119a4597adc0457f1957457a831345275a444277f1b84266018b41d199b2407261223f6f9b6d3efc0feb3dd3f9833d9e13f03a389465397c364b37d75f2737b9bc98377c4b013778e6a0373df373363ceb56360735fc3567d32f355d1cd4355567fc3548e943
  | 5, 2 => 0x805dbe157fe453c67fba53517f7882e97ed1988e7e1dc3597d83bbf97d77cdd27d4f84c87d06b4c27c4772047baaca577a4a93ff79ed6ce078f95c1f78cc982078a13f597830ebdd77fb248177c8c0a677560fa075af08157570fd9a74bf13df7470086d73cd00aa732b917872deb435727fb26671b1e0d76f0eebe86eca646a6e8547226e092a076d5f996e6bf413736b006ef06ab9f3ea6a6fc1646a5ed7606a1ae3c66a0153b26919958b6910f7ba68978eb9689097ad686d9fcd679cb92b6761eabb65ac33fa63ef16796339796a62e2f89262885f55621a20856121a85f60c65c7f5e9adde95e8c8e4c5e3e8fcd5def06025de8c4c35c604d025bd6c967
  | 5, 3 => 0xb434601db37d0a48afaafb42ae054cd9ad8c7a07acf65b6eac882e07abe9114eab52e798ab23472daa922574a7fb3417a794a0e1a764cdf1a73c7856a67803c1a58f79e3a4bde303a3df8fe7a39b363ea36f3c6ba36cdee1a3537e48a2ff1743a0e7232c9f36a4059e511edd9dce12459d4be3f09c5e26369c0c59cc9b8a3cf29ac9f35e99bd0b2a98a2edd4988c0b7b9806a7b596bccd06968316db967f51d59591f0ee952469c794ebd61694c35f2d9230177b9205f71b916ba1cd91405761908300498f4176b68d2ea2508b31d5108aad867d88cc35f6881d8a718768e68c871d2eb886489b788632cb26840f122383f6719783a9ec5e8144f5ff80b0b16e
  | 5, 4 => 0xd8a19c4cd88305f7d7f5092fd7c182b5d72761dcd6c1282ed4740c08d46629f8d421e744d2d930f8d2b7ea94d2b7c76bd214e2d1d1f8700fd1cf2c7dd1ccf6dcd09df85dd03c38a6cf37e9aece097c74ccf85c3accb11ea5cc9fd6f1cc4c8453cbf9bc19cbdb1614cba49ca0ca7b43c4ca178ba7c87b849ec8373744c7cf44ddc7c1bf9fc77a450ec71862b5c677c49ec54bf829c4f4d7a6c3a6e73fc37dfdffc35cd5c2c2c2e66ec25597edc1b1f752c158c543c132e081c10efda3c0d0417cc01371b5bf70d0e3bbdd9218bbb9c88bbb69e175bb54bfbdba79c601ba346190b9b7280ab99aefc4b84354a1b76db430b6c79958b5a82bdcb5177571b45ee0ac
  | 5, 5 => 0xffca25f1ff30961bfc8263c3fc16250bfb62721dfaefc117fa523d3af96f9e1df9418a63f8358854f7de277ff77eeed7f777ceb6f71c1030f6426e61f5d743a1f5cf5758f3873c98f35e6a5ef2f253f0f1b6152cf12c9191f128c2acf11afacaeebd1f85ee97c4deee96dca5ee809bf5edd7bd90ed4d6fdbed3afeafeb07f5ebeaf2c4d4ea0f81efe9dfd8ade98ccb53e933e811e727e8bae655022de64eac33e5fc05cee5b83f87e5b0c8b3e5a8844ce498c4b8e3dc9a27e394ee29e2ac04bee2377662e22d262ae22a7efbe18d7bd1e0a520e0e05d7bfde0405378dff948f9df6ed6e3df694bb5dea1929dde56981fdd1a5b1cda35cf24d970e56d
  | 6, 0 => 0xc2387bb0b8dbacc0b760dc10b486ca20ae213d90a5a9dcf0a4b7ec00a232fa50a0d2c480a07784409b429b809b2dc2909acb384097f425509571b0408eb11d108c0717608a714d308a246c90892ea8308497536082a1dbb07bb2b1d079346cc071ebcc6070b6e2706b6b959063e10ec0630c5f605fee19c05e9bafe05cd752d0573298d0567fa5105668ea60558c6c40524aa2c05205a4f050e9fe504c9649b04a8471c04547ac40445ec04043a407d03fe10b503e841790372e6c7031476fa02f5b12502d338cd027b432e025c7d0b022760e601ccc7a901befae2011fd1d60104b42a0091deba008ee2c40084b00c006610b30047761600196e570010041b
  | 6, 1 => 0x1932068f190e41f519084dea18a34ddc18a1f77718917f9418667dc9185e1bcc185ae16018055b8e17e5a7ad17b900e1178f9dc81783d36c173fcca6170d28fa170095b516e53d67167b58e81654102915e0b7d915d150fb156f69b215464706153315f214d0213d14ab8778146dd67814120d5c13e889c513e23a6c13cc3ac313b7019313b13c8e137541d91344de6f126c23b31182c6e910fafe6d10f5bbce10ee966510d6ef0210c02fbd108dfb001042be7e0feca8e60fcbd60f0fb57c4d0f886e6d0f56d4880f39231c0f156b9a0f0a2ca10ed48efb0eccb7400ec214200ea563de0dc576640da2053a0d8687440d15d59f0c76b2fc0c3d02b30c260644
  | 6, 2 => 0x25c57df725b515bc2542f86c24ad60e1243c4f622438f92d23adc68223a8da94238f0f5223582dc023132faa22de102d22cb4d0d228dce742257403b22253f4c21f40ce021d6d258218c77bb2142aef321369d99212acd6b20d3d93220a54d902090380e204765262039fdd7201ddecc2014b8841ff519c21fe205301eef54901edd1a991ed2190f1ec054711e7df9bb1df565bf1de8e6291d815c911d7550671d62fcac1d4838e21ceeaed11cb356241bdc203c1bba40231bac78411b8989a61b52aafe1b4c93481b08e2361af080381ae554351adda0ab1adaf36e1ad82dc91a9a0c751a2abd101a0c56381a00311a19f7a8a219af0e961996d3a0195dd60e
  | 6, 3 => 0x3116b5de30d6f4ba30bee86d30ae62193084bfb5305bb5123045f83e3022a2f93020be7a3001770d2fedf4002fe2e0532f4894ad2f364e4c2f16dd022eb2619a2e8ff8cf2e346ced2e2d1f6d2dc3a2552d7eac952d4df9072cfd4cb22ceb23a22cb4fe952c9221e72c33e69f2c32b8762c05dd8b2bee3d5e2bbc89022bb374cb2baf016a2b88840d2b48e6342aef28452ae7b9182ae33e892a6538b32a419e402a410c032a21e8552a142073299e07c4298caa2529814ba0296c544029676491294cfc67292d13082866bf56285367de283a0e3d27bf8f0327bd8e7e2791efa12713e13a2709954426b4e9aa2653cb89264570c02620b92626057a5825eb7b9e
  | 6, 4 => 0x3e12c7723df392da3d9603653d8957bc3d883b833d6b019a3cc117773c904c443c153f903bcc4b8e3bc2caa43babd8623b7a7d2d3b7296e23b5893fa3b3a508c3af7e42c3ae2a9193acea5463a728eb63a6071293a4139e73a0064ae39f45ca439df606639a6d15b39955ad5396b594f395f96ae394fcac6390d0b543818317e380ca03537ad143d37a5ab2f36ed2d8536874aba367fe06b3664ee0d363ceb56362870753582312935389f97352125b234d6594234bd92e3340c055d33f5467333c697f13395cf303387c5c43385f8263376f89932e29cf8329818b032008a2931e578e531cf9c5931be3162318569d33176bc3131747fcf314fc4ae3121131f
  | 6, 5 => 0x4b3060ba4af0b99a4acb11904ab453ea4a993d914a974fec4a7ca7504a5305234a4de9fd4a4282984a19e0d6499b524549973a2e496afadf4948fc3d494735504926b51048efa47c48ef7a5e48bfad1f47a969a64798997147623978471299ea46cc4fb0466a846246638c15461bffb845ec42b745eb319d45d63c9844e317154487715b4433037d4421a80f43cfd02243a5743a43a4ce5743611f16433fa33f4323f83b431260db42d567a842a5c7514285e06242280e11421efd334197cdb1419260b741814761417c5d42417ae7e74177077d4103154f40e36088409f53bf40726122405380cd3fd129013fbd97053fa021c53ebf5c103e832efd3e51fe3b
  | 6, 6 => 0x5a86b4fa5a85e4375a2f133059cc583a5965263e592a4abf5901f2e358fb905e58d7e68458bcfd23589b9a1a58814a3c5844839c57f9b4ea57d2f2fe5798a8b8578562665745e0fb56c2b53356c1f2db56b21c845697767c5630c6f7562609a655b358a0559b0952557f5c91557784d655034bc254aaa4ce54453dff541f25c853b79f1452c8262652ba5e44529bb5f95266ed0152477d7f51f33a3851eea6ae51a3e3b1518ce16f50fcb6f250ac9fee50a4b9a34fd63c634f852c6d4f6064b84f5a6fd74f3e5ad44ed591294ecd1a174eb4e2dd4e967e4e4e91b96f4e4076434d5d3cd44d4c66a74ce69ba94cdf36fe4cd391e84cad02654c3ac3c24bb96d7b
  | 6, 7 => 0x6724a55567238104670627f366e4cb6d66cfa9b5667b89e2661766a56587e82f6539ae466515d9bc64ef0a7e648f1a2b648c929864818a9364618c5f6452eb0d641557546412729763e8e7d0632c349262d8cb5d628562b16218be6a61b265a161998a686186cf60617feb5d6130f73c60f65fa660c081b7606dc522605add07602bb2d36014a9d05fae7b465f74a5595f3c4a0f5f16df6a5ecd75065ec6a52c5e71f8f65e656a0e5e655d4c5e21c73d5e0962825df3c6e45dd275755daf1b135da62f275d9e8de65d915def5d6eca4c5d03b9ec5cfc81f05cf2b5ff5c8e153c5c83831c5bbb23a85b4dc5895b3c7f5e5b3a8c005b1d545e5b0f4bc15ae82afe
  | 6, 8 => 0x764d3db5762c3e5d760b20f275f2a478758c4baf75346f6c75300ff774bf13df74975ff17492632174391d8f73fef7b273e89d1d7393733f735e59597323a9ac7313714f72d87a3472d0b0a772214a3d721d994c71a8d4f0715da114713584bc7127bcda7108a76270ed46697086eda0706fc19e703bd372701c3985701370f86ff14a9a6fcecbca6fb8d7bb6f986eb36f4c16b66f45fdfc6f2dc9df6efc35346eaf552a6eaa49506e7c52026e6a04f06e5220c56e1aba406e13b8366df384186d5d4dc16cd3af3b6c96a0da6c5e9d666be43f456b7905a66b6f08336a6f6dc96a0c85c16a0206b5689eda76683745516821124f67ed7c8967e16b2f67d9eb79
  | 6, 9 => 0x83b6318783ae4b3c8308306482e41c9182cf70fa827d37298277192481f06d12819b4b088182b75981414c058103242c80f382ad80ccd07980ab324480aaeaf9805dbe15803960067fefa5537fe8c8977fcf8a267fa1e4517f8c211f7f5d02fb7f5b88137eed42a27ec2ff147e8081947e6b005c7e2bfdb87e04d9727de64f3c7de26d157dda06877d9e80da7d953ff37d73adbe7d7347877d384bf87cce63a77cc86c177c8f25d37c21208b7bc583277baaca577afe7e117acc2fde7a98c0657a92b2b77a32935a7a2269da7a1a3cad79b3ad54797ec6d17976ef16796c4bf6796125a87921bb5678b54dc178734632784a37a477c76e4b77a039ca772d50a8
  | 6, 10 => 0x8f6a7ab58f648a5d8f5b968a8f4be6f88f308dbe8f037d7a8e9348698e26e5f78e2636518de129d48dae30668da568f38d7584e38d5a4cea8ce6acb38cdb19438cb334728c6eb7d78c61a0988c36af918c0b847c8bece6c98b75b3cb8b4e15358b34a47b8b3305c98b047cde8ae435ad8a7a9db88a58178c8a4f9bed89f2d53c89cec5d189bd2e71893c7899892cf54688fcfe5588d133a788c79fc188b703e6888a45368880453c886fe80b883d2e4d880cdd5b880a9cf587f329e787b9eaef8747520086867952862eae4f8614974685d1b7bf85c3efdd85a4a1268577d885854e5c4684fccbd184fa78c384f9390c84ececa0849e607084211c3183e177eb
  | 6, 11 => 0x9dccd3d09d254ca89d1ecbc39c8dde839c8b5c7e9c808b149c7b3be79c72a3fe9c6e691e9c029e899bd345fc9bc6cc179b60d1109b5bb1f19b5a8a139b5572649b52b2589b27740c9aa6da719a6cd13e9a3c86029952a788992c9f8b98f5ebb898e3b7e998b5e8a797680ef197228fd396fa210b96bc370a96b5f5cb96793360952250039501ace7946f1f6a941e11a0936f6a24934f2dc4934c3598934b8bf0933784ad9309a0c392f9ae4292a2d2b29291bd31928ccb8b927e36f29269c50a92378418920a199591d7069f91c187f39180cfe591674873915e54989133297f912b58d69129b39190fb286990fa7d8090b9010d90853dfe8fcae3268f8431c6
  | 6, 12 => 0xaaf860f8aab73dcaaab60831aa7c5c56aa4ba25ea940276aa90c26a0a9012b27a8fc3611a8cc5a0fa8bab558a8b2cf0da8255610a81c76a6a7b0e629a76b4f4da7454648a6e386d1a6dd5c15a6bf7766a6768364a6195fa9a60eee3fa60b524da5da4240a5c52577a570f6d1a4c1447ba4bc745ba4aa9c84a47ecfbfa406231da3f6d802a3df8fe7a3a74f86a36f3c6ba35f911da35a4b36a2dee76ea2c49d16a2c26954a296fa28a2642b0fa24d3e86a204a732a1ea4d8da1e31c9fa1de28c2a1c655bea14b3eada09d03cb9facc0799f6861d19f67cab99f2bfd249f2b4ffe9f18498f9efdaaf79eef51329ea165819e70cfc79e31fd9a9e2dbe589dee67ec
  | 6, 13 => 0xb763de43b7636b8db749d50ab6eb0984b6187b80b5ed3c51b5e529a9b5a0c1abb5937946b53b688ab533f09fb4be85ccb4a3af31b4081b57b3ae3899b369e4f5b34b2de9b3208aadb2a179deb2a00218b2454cc9b2295fe2b1a4c6bfb194ccd3b12a1186b110084db102406bb0e62160b0d17b42b0b62913b08cacd4b084d519b0499080b0167aacb0041179b001f993afedb434afecda51afa67aadaef48215aee36e06aeb1faadae7a07f8ae651889ae4f062dae129a99adce3011ad94f686ad84fd33ad81abe0ad764513ad669aecad3efc4fad2c0b55ad1cd224acf8785aacbe2cbbacbd3eedac9a31b2ac6ef4bfac637b96ac3c988dac142108ab42051e
  | 6, 14 => 0xc5c6237ec576664ec5341c54c52d6e65c4d94b06c4d78a53c49e2c96c484d41dc484c5f5c430c904c406c3f6c3ac2ab9c3a85e1ec372a021c3409628c3248b03c2d474bfc2a203cec1fd94bec19cda02c1438dfbc12cd579c0d0417cc0c5fa01c0c020cbc0aefa8cc076f128c060a091c0361794c0108af3c00bab3abf6741abbf625b31bf61e8f5bf54dca4bebd2cbbbe82db32be811ee8be3bf042bd462f5abd31a824bcf80b4bbcecec10bce537febce4ffc7bc9d720ebc8b9d4cbc741982bc69a964bb9554cdbb7266d0bb2c83cfba839583ba26d3d4ba0a9c8eb99bdcb3b987b8fdb93845deb8835ffeb853a286b8110a2fb80a3c48b7ad0865b792a617
  | 6, 15 => 0xd45296d2d43a869fd3ca8f6fd2b65212d29d8d76d2887de5d23889ebd222218ed214e2d1d1f8e2cbd1ddd35fd19460c6d1793065d1256833d0973915d03db7cad02ede41d02352eed000bef7cfa9f353cf7ef188cf6ae6fbce978d00ce6a62a9ce3ec361ce00b9e2cdd478e1cdbc84d6cdb5173bcd9720e3cd6c83e8cd4223a3cd216d2dcd054e22cd029b64cc43ba15cbcbe9edcb938cc8cb5b9707cb3f63a8cb2ccdc8cb17fcf8cad7f953ca2c216cca011952c9ccce99c955416bc92eff1fc8dbd08bc8bf4a13c89b3aa8c8897092c85246a6c82744dbc80b3e80c7e9128dc75cace6c74cba13c6fa342cc6efaa1ec6e7a070c6d3cde5c614d73bc5da87df
  | 6, 16 => 0xe2a22ed1e1dcd815e1d78511e1c1513be17ef874e142fc6ee1309fe6e12b8cdfe122408ae0b0c46fe0568aaee054a0c7e017b384e00a1c14e009a95edfa8fdf3df9bd708df333c13ddf16cd4dde79403ddcd5d69dd8b140bdd846967dd580b4fdc7edcd4dc686214dc530cc6dc240b61dc0d1a39db4326eddb2c04c2da916137da839955da383ba1d9dd05e9d9d04f57d9b101a3d96a2915d9548126d9245039d8ec8c0ad8bdf00cd854acfdd83420ded8326b5dd8093b49d8078597d757804fd7560820d749fb11d72761dcd6d828a2d6985041d675b0bcd666a11bd656ca81d59bfc3bd51c3c75d51552b6d500d448d4f23805d4f151f6d4d98ad4d499d050
  | 6, 17 => 0xf1b6152cf12c9191f0ffaaaef0e3bc15f0d41a31f0a2a9e6f07657baefdc7d24efda37b6efb3174fefa703a7ef12d323eeb6c0aeee139e3aee05fc0dedff4ae2edf3b601ed8df463ed5e15c5ed2e695fed14e65eecebc246ecdb2a90ec9aa4e8ec41d777ebf6128debf5ef64ebed4b1aebd12c0feb9e1ad9eb556a1aeb1a9bc8ea76f9e3ea012874e9c4d5cfe9bd95f2e99a86a9e9827d08e95e0499e918fde8e8d6a521e7fc7670e7d82b47e77649cde7020a6be6a15dd3e5eb024ee5cd9df8e5c38c76e5b37e5de554ff06e542f83be4dc1614e4ae5858e3e26edde3d77857e3963e6de3879866e3657846e34e74c9e2d0e57ee2cae4a0e2b8dd6be2ac04be
  | 6, 18 => 0xfca6220bfc7d7b9efc35ce8ffc02cecffba0428cfb964055fb645333fad792e2fad3ffe0facfb439fa99b34efa9321d7fa751afcfa0bebf0f9f5fb7ff9eddb67f9e348d9f997bd61f93770f2f914bcf6f912c96ff8e09f66f8d2d784f8cfc7b4f83dadedf832dae8f7de277ff7bad5e3f7ad0e01f794c018f78212ccf780de38f760f6a9f75328d7f6b5bc52f6af865bf662c2a7f65e8d6cf64e272df62b4b74f61649e1f6045e65f6045146f5ece40cf5dd3d9ff59f4fabf549d645f524d273f4fbad49f4693521f3c7c120f39eca0bf3702408f35752b0f3498f0ef30425ecf2d8fcb2f2c607f3f2ab5983f2962ebaf26422c5f253abfaf1dfc445f1b74c4b
  | 6, 19 => 0xff7df0b5ff3a2dc7ff2ee50eff141ed0ff0d80a2fef6f890febbc6acfeb49fc9fe6faf54fe6ca7a5fe2c1ca4fdf4a2a0fdaefc54fd93ab53fd82f821fd6000eefd03f230fccebbc2fcae0856
  | 7, 0 => 0x147be17a14445611141f8fdd140ddc3213ec0a3313b478a2132f5a0212cc21d111f546a611c9fc59108cbea210739a89106602d20feca8e60f88aeee0edcd7070ed48efb0ecd7e060eccb7400e62c7b30de1f81f0db6ae630db3a33c0d7862cc0d359d660d31a8270c56f7340c11c00d0b8bbf6b0b5d6d290b486ca20ae213d90a5133e10a4a180909d69a7109c8d28f093db6800801277907f908f707852a5a07540f0806d33f7406c8af810626d891058c8cb80544cdf6050e9fe50499b2c1046cf47e0460bdd00451cc9a0402104d03edab4903a5f4b3038f05d202fbbdeb02f5fddb02c7e1c601dd076b01c0cf2f0185e19d00f26ece00a44afd002f4827
  | 7, 1 => 0x2c9d909e2b5379482ad2a9b42aa95048292e66d928f2496d28f185fd28a5bcb42880e0ed280c081526c74c0626b609292572009524f1d90e24c4815c24bad1af242a74e0241a19e7237bfe7b22f2b390225227cd2232fccd21f40ce0218c77bb216845b42142aef3212bd53220bd10b42039fdd7201138cd1edd1a991ed943511eb180c41df0a8231d0c61251c7f660e1c1160c61c02e4e51bd38e271b9b06e31b96e8611b6588df1ae554351a28899f19e4b47719c2d80519b15e681983ef5b19728323196939d2196926bf194d07b418bc18ae18b98c20189246be17c2485d1780280516ed244d169ad4dc168319a41658ec56159b56a615303b8814c25be7
  | 7, 2 => 0x3eca17bc3eb5e2393e9aa6353e51fe3b3e518b853e22f7d83d7b1e3a3d32d0403d084ce73cc117773ca49d893c5cd0913c394efb3c153f903bcc4b8e3ba453603b8c25f93aefec363ac6befb3a9cdd1a3a2919be3a0064ae391c69b538b8fc733889bf72386dc675384956683818317e376a4f6936ce802a3661bf2535ef337535db2393358f846f35895b04356a86a3352ef43834d1c21a34bd92e33463105d33ac49493387c5c433513a6031c32ec331b30d7c31b188cf315f0dca31438387313507a630c2219f30b17a1b30a941483092a0e2301873802ffd69612ff00c9c2f55b7b22f1086872ee5f83b2d6782ad2cfda1512cf45da32ceb381e2cc71000
  | 7, 3 => 0x5264f30151f33a3851d26b815164663951529dc450c1bb7d509f8ca3509cfade50429db55015e3964f85907a4f2308104f1c75a54def43ed4d2f3c8a4d2885244cd3f7294cae6cf64ca3de694c8d80f44c8364a34c50a0f34c2b379c4c1021324c02950f4b36c4a04b0d465449d837ae49c137dd48bfad1f48be36e948a30f4847f7376147e5621747c09368477294e6470ecdb246f3f1d646e757da46cd9c504621c46945db640945d1eda14541e848452bb7f64514c0b444efaef644aae862448b58424488eff643cfd02243a4ce5743876b204323f83b42a809fe4299a56e419260b7417604ab409f8ab4408d44064027bccd3fe16c1f3fd89f2f3ef2c930
  | 7, 4 => 0x68f8c50e68c0f37f6874221a686021f667e36ec2679e3ab8679b211f6722ad0067108e5267103ec566ea28f0664a2e4d6640f86d6608c41365f3de3e655e0be164c1724564bb1a68644d15206438425e63ff7f4763d8096f6356820c62a89ff762615f4b62125aeb61e08fb760c081b7608a602b6014a9d06013f4555fecffb25faaa4325ed2ab605dd532095db7a25f5d3edab75d017f515cfc81f05c6ed33a5bffbf115b8b47325b1760205a910ab55a0f56b15901f2e358bcfd2357c4634856c7b29456713ef9563a3637562609a6560409b255fdc57d55bf66c7555e780a54bb116254aaa4ce5391b86c538ed0be537f76e65310cae852b2351452652dd5
  | 7, 5 => 0x824ebd7681f06d128130b34b8128f3f380b18522809d616c8077f719804dee4d80346e0e7f2d59fd7e86f8c27e1339017dda06877dd7bdf57db0481d7cc8e7197c42909f7c3a52057b7c8fb07ac3e1087a98c0657a5ac6337a3e2a5c79ff8fe979fc07f6795af53878e4f5a278ba6f2e77cbd182773a3b4c770282c076abcfae768e6365764d3db575f2a47875d4877f75a33707748bed82739f2b397278be2071e3fb2171cfa26f71cce63971a8d4f0719204c5711403f870f150466f36b6b86f321f156ee55b736e13b8366d7b8cdc6d5d4dc16cb455396c96dad26bf88c416bbf6b7e6afb3f026ad542766a75398c69da458569904ec969415288690b0d39
  | 7, 6 => 0x967edfc8966e67f095feb81b956af0e495546bd094ea215094dbd1b494acc9529492ddb29437159c941af691935864a69353153f92a935379244de839242763790dec3a290943691902d5b0c8fcae3268f8b65ae8f0950aa8ed4acb68e6a85208dfd48df8d8425078cd7daf68cac4f718c6c5e0d8c0b847c8b9a7c8c8b3625d88b3305c98b1d15ca8ae474e18ac1d3288a7a9a9d895dd9a1895198f188c8f86088ad1ada8863d05b87aae0e1878389bf87263362868acfaf861a5c8185db428985b3ccb1859d96c6857f3777852f6aa28507f4ca84fccbd184d2c17584689b4d84135e9584013fe783b31a7d83490ab08302b3d682e694cb82843189824f20f6
  | 7, 7 => 0xaabb0592aa7319c3aa6baa8baa014fa2a99d0106a9536d8da8fc3611a8aceb64a888922ba837e8f9a7de7870a77db8c7a77550a7a7376a35a6bea662a64e8b36a6251257a5ef21d7a5dd0329a54349f0a4b3dbc4a4aa9c84a42a80b8a4234630a3ac4ce7a37ea8d1a32c9765a304b735a258df4ea1f4e361a10a5eb9a0c6aa12a04f388ba039bc45a022680c9f57d0349e60f45a9deb9d439de979739de491ff9cee05e09ce2885c9ca6bdbc9c31e4e49c26fc249c0a3ca09bea8a5f9bca85189b4c7f429b0e75849b0d654a9b0132a19ae5ef729aa7bad89a7f96a99a31aaa699d4553f9972845b98fd6fd79839f57d97e4107297aac54297228fd397181da9
  | 7, 8 => 0xbf488357bebd2cbbbead66f1be769f18be620e8cbdf4d4f6bdbc8780bd15572dbc69a964bc1d1430bb5f66ffbb214498bb0f25eabab4727aba6f74b5ba47a138ba2b822dba11faf3b9eea521b9daa94fb9653685b95ca379b8db3bf4b8b93da7b836d9f6b7f96484b7ad0865b7794bf6b749d50ab68c65c3b5e0fc76b5c668b8b4659c05b4552c9db40dd47bb40748eeb34b2de9b275c1e6b19e29acb1838f47b158ad0fb14a7c74b110084db102406bb0bd8805b0b62913b0b06ff8b03b1c5fb0049811af99e6ccaf359018af0a244eaef48215aeec9bcaae08364cadf62d26adf473f8adcd7c31ad7136f2acd99b96aba7945fab7128a0ab271925ab1ee052
  | 7, 9 => 0xd6363344d5f72ec6d4b5a9d7d43a869fd35f5289d358ca24d2c7c583d271ba71d24ac501d189d4a1d175aa0ed11892ced111535ad0c9d227d0bc3a17d0657b73cff609b7cf352890cedaf033cea8ef3bce16f6e3ce00b9e2cdef810bcd52d7cdcd216d2dcbd6d1cbcbbcb7cecb78c448cad7f953caccec61ca86cefdca2c216cc9d81675c9ad816cc98e47ffc972257ac90dcec6c8e27018c8357a45c82a4e78c7abb727c77e7691c68acfd0c66c1ee5c629c73fc5e292b9c5ca4838c58557c3c5825014c4cca2acc3753fb4c3254894c2d474bfc2157f87c18ac36bc169a7a0c11b76cfc0cf08e9c0a94172c060a091c0510313c02871dec026c9e4bf75efa6
  | 7, 10 => 0xeac36ef1eab44034eaa4b7c1ea5d0618e9e3dfc4e9a376e3e9877a69e9430aa7e8dba282e8a202a5e891754ae7baf5ffe78c552be72b167be6a7cccfe6527f1ce643761be604fcffe5f93c5de5f2c308e59e6d1ae50d18f3e47a7377e45de151e4386609e3963e6de2a22ed1e2760958e2295a12e1f09bdde1edd638e183f5d5e173acfee0aae709e010dfbae00a1c14dfb8f64bdf1b03fddec06ac0de53bb01ddb2f137dd8613dddd5c7139dd44ebefdcf66048dccedae9dc851221dc686214dc5b1b28dc06615adb7c6105db2c04c2db27b5cbdae1e332dabcacbbdab6ff36da1f7dc7da067d68d982c8fbd80e38fad7fdd228d7fb8f7bd7c3a15ed747a248
  | 7, 11 => 0xffb3f673ff123350ff0a3806fee73185fee14d72febb539efeb99d2afe3ef46efdf4a2a0fda9c5a0fd76da79fd373359fd1304b1fcd4c3e5fc4e4806fbadfa39fb6d2ecffab21684faa3a2ccfa359d84f9a8b337f92dd199f912c96ff8ec2452f85d4df5f8037aa5f75ba0adf61649e1f56a71faf542c7dcf46969daf3caa704f3c7c120f3498f0ef303e5cdf303c3f4f2f404dcf1dccc71f0457ffeefe921f7efdc7d24efb5a3deef2e9b0feeca28f2ee9b0dd6ee82c328ee18b783ee12c54dedacebaced6973f8ece046c1ecdb2a90ec663512ec58a0dbec4ae460ec01c0ebebf3dd49ebed4b1aeb406b8feace13c6
  | 8, 0 => 0xfe971ab2f9554771f92dd199f61649e1f56a71faee12c54deab44034e5f2c308d43a869fc708d5a6c68acfd0c43bc065c0a94172c02871debc1d1430ba47a138b749d50ab40748eeb158ad0fb03b1c5fa4234630a0e187959437159c8ff96af68f8b65ae8302b3d677cbd18269904ec96356820c62a89ff75d017f514e31041e46d9577144efaef6448b58423ef2c9303e51fe3b3d084ce73ba45360358f846f242a74e0196926bf1957081117a485a0167ebc1d0b486ca2
  | 9, 0 => 0x69904ec9
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaaaaaaaaaaaa0000000000000000000000000000000000000000000000000000f000f050f000f0f0000000000000000000000000000000000000000000000000000055550000ffff000000000000000000000000000000000000000000000000cccccccccccccccc000000000000000000000000000000000000000000000000aaaaaaaaaaaaa0a0000000000000000000000000000000000000000000000000f000a000f0000000000000000000000000000000000000000000000000000000ccccc8c8ccccc0c0000000000000000000000000000000000000000000000000aaaaaaaaaaaaaaaa
  | 0, 1 => 0xffffffffffff0000000000000000000000000000000000000000000000000000f0f0f0f0f0f0f0f0000000000000000000000000000000000000000000000000ee00aa00ee00aa000000000000000000000000000000000000000000000000008888888888888888000000000000000000000000000000000000000000000000f000f000f000f000000000000000000000000000000000000000000000000000ffffaaaaffff0000000000000000000000000000000000000000000000000000ff00ff00ff00ff00000000000000000000000000000000000000000000000000f0f0a0a0f0f0a0a0
  | 0, 2 => 0xc8c8c8c8c8c8c8c8000000000000000000000000000000000000000000000000a0a0a0a0a0a0a0a0000000000000000000000000000000000000000000000000ff00aa00ff000000000000000000000000000000000000000000000000000000cccc8888cccc8888000000000000000000000000000000000000000000000000555555555555ffff000000000000000000000000000000000000000000000000cccc8888cccc0000000000000000000000000000000000000000000000000000aaaaaaaaaaaa8888000000000000000000000000000000000000000000000000e0e0e0e0e0e0e0e0
  | 0, 3 => 0xf0a0a0a0f0a0a0a0000000000000000000000000000000000000000000000000ffffa8a8ffff0000000000000000000000000000000000000000000000000000a8a8a8a8a8a8a8a80000000000000000000000000000000000000000000000000f0f0f0f0f0f0f0f000000000000000000000000000000000000000000000000ff0faa0aff0f0000000000000000000000000000000000000000000000000000e0e0a0a0e0e0a0a0000000000000000000000000000000000000000000000000c0c0c0c0c0c0c0c0000000000000000000000000000000000000000000000000f080f080f080f080
  | 0, 4 => 0xe080e080e080e080000000000000000000000000000000000000000000000000ff88aa88ff880000000000000000000000000000000000000000000000000000ff00ff00ff000000000000000000000000000000000000000000000000000000cc00cc00cc00cc00000000000000000000000000000000000000000000000000aa88aa88aa88aa88000000000000000000000000000000000000000000000000c8c88888c8c888880000000000000000000000000000000000000000000000003333333333333333000000000000000000000000000000000000000000000000ee00ee00ee00ee00
  | 0, 5 => 0xfcfca8a8fcfc0000000000000000000000000000000000000000000000000000ffffa0a0ffffa0a0000000000000000000000000000000000000000000000000f000a000f000a000000000000000000000000000000000000000000000000000fffffafafffff0f000000000000000000000000000000000000000000000000000ff00ff00ff00ff000000000000000000000000000000000000000000000000f0f0e0e0f0f0c0c0000000000000000000000000000000000000000000000000ffffffff00000000000000000000000000000000000000000000000000000000ffff0000ffff0000
  | 0, 6 => 0xff00aa00ff00aa00000000000000000000000000000000000000000000000000aaaaa0a0aaaaa0a0000000000000000000000000000000000000000000000000fafaaaaafafa0000000000000000000000000000000000000000000000000000cc888888cc8888880000000000000000000000000000000000000000000000003333777733337777000000000000000000000000000000000000000000000000f0f0a0a0f0f00000000000000000000000000000000000000000000000000000ffffaaaaffff8080000000000000000000000000000000000000000000000000aaaaaaaaaaaa8080
  | 0, 7 => 0xffffffff000000000000000000000000000000000000000000000000f000f000f0000000000000000000000000000000000000000000000000000000ccccccccccccc0c0000000000000000000000000000000000000000000000000ffffaa88ffff0000000000000000000000000000000000000000000000000000cc88cc88cc88cc88000000000000000000000000000000000000000000000000aa00aa00aa00aa00000000000000000000000000000000000000000000000000eeeeaaaaeeee00000000000000000000000000000000000000000000000000000f0f5f5f0f0f5f5f
  | 0, 8 => 0xf0f0f0f0f0f00000000000000000000000000000000000000000000000000000ffffaaaaffffaaaa00000000000000000000000000000000000000000000000011ff11ff11ff11ff000000000000000000000000000000000000000000000000f000f0c0f000f0c00000000000000000000000000000000000000000000000000000ffff0000ffff000000000000000000000000000000000000000000000000ffffffffc0c0c0c00000000000000000000000000000000000000000000000005555555555555555000000000000000000000000000000000000000000000000aaaaaaaa00000000
  | 0, 9 => 0xffff00f0ffff00f00000000000000000000000000000000000000000000000000fff0fff0fff0fff000000000000000000000000000000000000000000000000fffffffff0f0f0f0000000000000000000000000000000000000000000000000fafafafa00000000000000000000000000000000000000000000000000000000fafa0000fafa0000000000000000000000000000000000000000000000000000cccc0000cccc0000000000000000000000000000000000000000000000000000aaaa8888aaaa88880000000000000000000000000000000000000000000000000000555500005555
  | 0, 10 => 0x5a5a5a5a5a5a5a5a000000000000000000000000000000000000000000000000ff000000ff000000000000000000000000000000000000000000000000000000fa00aa00fa00aa00000000000000000000000000000000000000000000000000a888a888a888a888000000000000000000000000000000000000000000000000ffffffff00f000f000000000000000000000000000000000000000000000000000f000f000f000f0000000000000000000000000000000000000000000000000cccc3333cccc3333000000000000000000000000000000000000000000000000c3c3c3c3c3c3c3c3
  | 0, 11 => 0xff0fff0fff0fff0f000000000000000000000000000000000000000000000000eaeaeaeac0c0c0c0000000000000000000000000000000000000000000000000ffffffffaaaa0000000000000000000000000000000000000000000000000000eeeeeeee00000000000000000000000000000000000000000000000000000000fefeaaaafcfc0000000000000000000000000000000000000000000000000000ff0000ffff0000ff000000000000000000000000000000000000000000000000fc00fc00fc00fc00000000000000000000000000000000000000000000000000ff0fff0fff0f0000
  | 0, 12 => 0xeeee0000eeee0000000000000000000000000000000000000000000000000000ff003300ff003300000000000000000000000000000000000000000000000000ff00ff00f000f000000000000000000000000000000000000000000000000000ff00a000ff00a0000000000000000000000000000000000000000000000000007777777777777777000000000000000000000000000000000000000000000000c000c000c000c000000000000000000000000000000000000000000000000000ffffaaaa00000000000000000000000000000000000000000000000000000000aaaa0000aaaa0000
  | 0, 13 => 0xffff8888ffff8888000000000000000000000000000000000000000000000000ffffffffcccccccc000000000000000000000000000000000000000000000000ccccccccc0c0c0c00000000000000000000000000000000000000000000000003f3f3f3f3f3f3f3f000000000000000000000000000000000000000000000000ff00f000ff00f000000000000000000000000000000000000000000000000000f0c0f0c0f0c0f0c0000000000000000000000000000000000000000000000000ff88ff8800000000000000000000000000000000000000000000000000000000ff880000ff880000
  | 0, 14 => 0x5757575757575757000000000000000000000000000000000000000000000000f0f0f0f00f0f0f0f000000000000000000000000000000000000000000000000e0c0e0c0e0c0e0c0000000000000000000000000000000000000000000000000f0f0f0f0f0f0a0a0000000000000000000000000000000000000000000000000fcfc0000fcfc0000000000000000000000000000000000000000000000000000cc33cc33cc33cc33000000000000000000000000000000000000000000000000ffaa0000ffaa0000000000000000000000000000000000000000000000000000e000e000e000e000
  | 0, 15 => 0xf0f00000f0f00000000000000000000000000000000000000000000000000000ffffffff80808080000000000000000000000000000000000000000000000000cccccccccccc0000000000000000000000000000000000000000000000000000fafaaaaafafaaaaa000000000000000000000000000000000000000000000000ff0fff0f00000000000000000000000000000000000000000000000000000000ff0f0000ff0f0000000000000000000000000000000000000000000000000000f0a0f0a0f0a0f0a0000000000000000000000000000000000000000000000000ff88ff88ff88ff88
  | 1, 0 => 0xffffffffccccc0c0000000000000000000000000000000000000000000000000ffccffcc00000000000000000000000000000000000000000000000000000000fffffffffffff0f0000000000000000000000000000000000000000000000000fafafafafafafafa000000000000000000000000000000000000000000000000f888f888f888f888000000000000000000000000000000000000000000000000a5a5a5a5a5a5a5a5000000000000000000000000000000000000000000000000ffaaaaaaffaaaaaa000000000000000000000000000000000000000000000000fa00fa00f000f000
  | 1, 1 => 0x3f3f3f3f000000000000000000000000000000000000000000000000000000000000ffff000000000000000000000000000000000000000000000000c888c888c888c888000000000000000000000000000000000000000000000000fcfcfcfcfcfc00000000000000000000000000000000000000000000000000001f1f1f1f1f1f1f1f000000000000000000000000000000000000000000000000fffffffff0f0c0c0000000000000000000000000000000000000000000000000aaaa5555aaaa5555000000000000000000000000000000000000000000000000fcfcfcfc00000000
  | 1, 2 => 0x5f5f5f5f5f5f5f5f000000000000000000000000000000000000000000000000f0000000f0000000000000000000000000000000000000000000000000000000ffccffccffcc0000000000000000000000000000000000000000000000000000ffaaffaa00000000000000000000000000000000000000000000000000000000ffffafafffff00000000000000000000000000000000000000000000000000000ff00ff00ff00ff0000000000000000000000000000000000000000000000000ec00ec00ec00ec000000000000000000000000000000000000000000000000000000f0f00000f0f0
  | 1, 3 => 0xfff0fff0fff0fff0000000000000000000000000000000000000000000000000aaaaaaaa55555555000000000000000000000000000000000000000000000000ffeeaaaaffcc0000000000000000000000000000000000000000000000000000ffcc0000ffcc0000000000000000000000000000000000000000000000000000a000a000a000a000000000000000000000000000000000000000000000000000ffff00000000ffff000000000000000000000000000000000000000000000000cccccccccccc8888000000000000000000000000000000000000000000000000ea00ea00ea00ea00
  | 1, 4 => 0xffffbbbbffff0000000000000000000000000000000000000000000000000000ffff0f0fffff0f0f00000000000000000000000000000000000000000000000000ff55ff00ff55ff000000000000000000000000000000000000000000000000ffaaaaaaffaa0000000000000000000000000000000000000000000000000000ff88ff88ff880000000000000000000000000000000000000000000000000000f0f00f0ff0f00f0f00000000000000000000000000000000000000000000000033cc33cc33cc33cc000000000000000000000000000000000000000000000000eeeeaaaaeeeeaaaa
  | 1, 5 => 0x9999999999999999000000000000000000000000000000000000000000000000aaaaaaaa80808080000000000000000000000000000000000000000000000000337733773377337700000000000000000000000000000000000000000000000033ff33ff33ff33ff000000000000000000000000000000000000000000000000fcfcfcfcfcfcfcfc000000000000000000000000000000000000000000000000ffaaffaaffaaffaa000000000000000000000000000000000000000000000000f00ff00ff00ff00f000000000000000000000000000000000000000000000000ff00ff55ff00ffff
  | 1, 6 => 0xa8a8a8a80000000000000000000000000000000000000000000000000000000000ff00aa00ff0000000000000000000000000000000000000000000000000000fafafafaf0f0f0f0000000000000000000000000000000000000000000000000e0a0e0a0e0a0e0a000000000000000000000000000000000000000000000000000ff55ff00ffffff000000000000000000000000000000000000000000000000ffffffffffffc0c0000000000000000000000000000000000000000000000000ff00ff0000ff00ff00000000000000000000000000000000000000000000000055aa55aa55aa55aa
  | 1, 7 => 0xf0f0f0f0f0f0c0c0000000000000000000000000000000000000000000000000ee88ee88ee88ee8800000000000000000000000000000000000000000000000055ff55ff55ff55ff000000000000000000000000000000000000000000000000aa55aa55aa55aa55000000000000000000000000000000000000000000000000ffffffccffff00000000000000000000000000000000000000000000000000003c3c3c3c3c3c3c3c000000000000000000000000000000000000000000000000aa88aa8800000000000000000000000000000000000000000000000000000000ffccffccffccffcc
  | 1, 8 => 0xfffff0f0fffff0f0000000000000000000000000000000000000000000000000cccccccc33333333000000000000000000000000000000000000000000000000f000f000f000f0f0000000000000000000000000000000000000000000000000fa00fa00fa00fa0000000000000000000000000000000000000000000000000066666666666666660000000000000000000000000000000000000000000000003737373737373737000000000000000000000000000000000000000000000000ffffaaffffff0000000000000000000000000000000000000000000000000000ff00fa00ff00f000
  | 1, 9 => 0xeeeeeeeeeeeeeeee0000000000000000000000000000000000000000000000000f7f0f7f0f7f0f7f000000000000000000000000000000000000000000000000ffffeeeeffffcccc000000000000000000000000000000000000000000000000ff00ee00ff00cc00000000000000000000000000000000000000000000000000eeeeeeeeeeee00000000000000000000000000000000000000000000000000005577557755775577000000000000000000000000000000000000000000000000ffccaa88ffcc0000000000000000000000000000000000000000000000000000ffff8080ffff8080
  | 1, 10 => 0xcdcdcdcdcdcdcdcd000000000000000000000000000000000000000000000000fc00f000fc00f000000000000000000000000000000000000000000000000000ffffffffff00000000000000000000000000000000000000000000000000000000000000aaaaaaaa000000000000000000000000000000000000000000000000ffff00ffffff00ff000000000000000000000000000000000000000000000000f0f0f0f000000000000000000000000000000000000000000000000000000000fafafafafafa0000000000000000000000000000000000000000000000000000ffffffaaffffff00
  | 1, 11 => 0xffff0000ffffffff0000000000000000000000000000000000000000000000000f0f00000f0f0000000000000000000000000000000000000000000000000000fcccfcccfcccfccc000000000000000000000000000000000000000000000000ffffff00ffffff00000000000000000000000000000000000000000000000000aaa8aaa8aaa8aaa8000000000000000000000000000000000000000000000000ff00ff00ff00ffff0000000000000000000000000000000000000000000000000000ffff000000000000000000000000000000000000000000000000000000000000ffcc0000ffcc
  | 1, 12 => 0xffff0033ffff0033000000000000000000000000000000000000000000000000ffffffff4444444400000000000000000000000000000000000000000000000000ff00ff00f000f0000000000000000000000000000000000000000000000000ffffffffcccc0000000000000000000000000000000000000000000000000000f0f0f0f0f0c0f0c0000000000000000000000000000000000000000000000000ffff0f0fffff0000000000000000000000000000000000000000000000000000cccccc88cccccc8800000000000000000000000000000000000000000000000000ff00aa00ff00aa
  | 1, 13 => 0xc0c0c0c0c0c0c0c000000000000000000000000000000000000000000000000f0fff0fff0fff0ff000000000000000000000000000000000000000000000000f500f500f500f50000000000000000000000000000000000000000000000000005ff05ff05ff05ff000000000000000000000000000000000000000000000000f0f0f0a0f0f0f0a000000000000000000000000000000000000000000000000055555555ffffffff000000000000000000000000000000000000000000000000ffffffff55555555000000000000000000000000000000000000000000000000f8f8f8f8f8f8f8f8
  | 1, 14 => 0xfccc0000fccc0000000000000000000000000000000000000000000000000000ffff00ffffff0000000000000000000000000000000000000000000000000000ffffffff50505050000000000000000000000000000000000000000000000000ffff00000000000000000000000000000000000000000000000000000000000000000000ffccffcc000000000000000000000000000000000000000000000000fafaf0f0fafaf0f0000000000000000000000000000000000000000000000000ffffeeeeffff0000000000000000000000000000000000000000000000000000cfcfcfcfcfcfcfcf
  | 1, 15 => 0xffc0ffc0ffc0ffc000000000000000000000000000000000000000000000000000000000fafafafa000000000000000000000000000000000000000000000000ff00ee00ff00ee00000000000000000000000000000000000000000000000000f0f0f0f0c0c0c0c0000000000000000000000000000000000000000000000000cccccccc00000000000000000000000000000000000000000000000000000000ff00ff00ee00ee00000000000000000000000000000000000000000000000000fffffcfcffff0000000000000000000000000000000000000000000000000000f0f0c0c0f0f0c0c0
  | 2, 0 => 0xffffffffffff5555000000000000000000000000000000000000000000000000ff0cff0cff0cff0c000000000000000000000000000000000000000000000000fff0f0f0fff0f0f0000000000000000000000000000000000000000000000000ffffffffaaaaaaaa000000000000000000000000000000000000000000000000ffffffff11111111000000000000000000000000000000000000000000000000ffffffff0f0f0f0f0000000000000000000000000000000000000000000000005555555500000000000000000000000000000000000000000000000000000000ff00fa00ff00fa00
  | 2, 1 => 0xffffaaaaaaaaaaaa000000000000000000000000000000000000000000000000ffffccccffffcccc000000000000000000000000000000000000000000000000ff00ff0fff00ff0f000000000000000000000000000000000000000000000000fffffffff0f000000000000000000000000000000000000000000000000000008080808080808080000000000000000000000000000000000000000000000000fc00fc00f000f00000000000000000000000000000000000000000000000000000000000f0f0f0f0000000000000000000000000000000000000000000000000ff00ff0000000000
  | 2, 2 => 0xaaffaaff000000000000000000000000000000000000000000000000000000000000ffaa0000ffaa000000000000000000000000000000000000000000000000fcfcf0f0fcfcf0f0000000000000000000000000000000000000000000000000fe00fe00fe00fe00000000000000000000000000000000000000000000000000f0f0f0f0f0a0f0a0000000000000000000000000000000000000000000000000faaa0000faaa0000000000000000000000000000000000000000000000000000ffffff00ffff0000000000000000000000000000000000000000000000000000ccc8ccc8ccc8ccc8
  | 2, 3 => 0xffffffff00550055000000000000000000000000000000000000000000000000aaaaaaaaaa000000000000000000000000000000000000000000000000000000afafafaf000000000000000000000000000000000000000000000000000000003232323232323232000000000000000000000000000000000000000000000000aaa0aaa0aaa0aaa0000000000000000000000000000000000000000000000000ff0fff0fff00ff000000000000000000000000000000000000000000000000000000aaaa00000000000000000000000000000000000000000000000000000000aaaaaaaaa0a0a0a0
  | 2, 4 => 0xaa00aa00aa00aa0000000000000000000000000000000000000000000000000055005500550055000000000000000000000000000000000000000000000000ffff3333ffff33330000000000000000000000000000000000000000000000000f000f000f000f00000000000000000000000000000000000000000000000000ffffffff00ff00ff00000000000000000000000000000000000000000000000000ff00ff00000000000000000000000000000000000000000000000000000000abababababababab000000000000000000000000000000000000000000000000ff00ffccff00ffcc
  | 2, 5 => 0xffff5555ffff55550000000000000000000000000000000000000000000000005555000055550000000000000000000000000000000000000000000000000000f0fff0f0f0fff0f0000000000000000000000000000000000000000000000000ffffffffff00ff00000000000000000000000000000000000000000000000000aaaaa8a8aaaaa8a8000000000000000000000000000000000000000000000000ffffffff00ff0000000000000000000000000000000000000000000000000000fffff0f0f0f0f0f0000000000000000000000000000000000000000000000000aaffaaffaaffaaff
  | 2, 6 => 0xf0e0f0e0f0e0f0e0000000000000000000000000000000000000000000000000f0f5f0f5f0f5f0f5000000000000000000000000000000000000000000000000ff03ff03ff03ff030000000000000000000000000000000000000000000000005544554455445544000000000000000000000000000000000000000000000000aabbaabbaabbaabb0000000000000000000000000000000000000000000000000000eeee0000eeee000000000000000000000000000000000000000000000000f5f5f5f5f5f5f5f50000000000000000000000000000000000000000000000005050505050505050
  | 2, 7 => 0xbbbbbbbb00000000000000000000000000000000000000000000000000000000eecceecceecceecc000000000000000000000000000000000000000000000000fffff000fffff000000000000000000000000000000000000000000000000000ffffffaaffff0000000000000000000000000000000000000000000000000000fffffffff000f000000000000000000000000000000000000000000000000000f000f00000000000000000000000000000000000000000000000000000000000eeeeaaaacccc0000000000000000000000000000000000000000000000000000faf0faf0faf0faf0
  | 2, 8 => 0xff00f000f000f000000000000000000000000000000000000000000000000000ffaaffaaff00ff0000000000000000000000000000000000000000000000000000ff00ff00ffffff000000000000000000000000000000000000000000000000ffffffff03030303000000000000000000000000000000000000000000000000ffffffffffffcccc000000000000000000000000000000000000000000000000ffffc0c0ffffc0c0000000000000000000000000000000000000000000000000ffffffffffffff00000000000000000000000000000000000000000000000000ecececececececec
  | 2, 9 => 0xff00ff00ff0000000000000000000000000000000000000000000000000000ffff1111ffff11110000000000000000000000000000000000000000000000000000000000ff00ff000000000000000000000000000000000000000000000000000000ff000000ff000000000000000000000000000000000000000000000000ff0aff0aff0aff0a000000000000000000000000000000000000000000000000f0f0f5f5f0f0f5f50000000000000000000000000000000000000000000000000000fafa0000fafa0000000000000000000000000000000000000000000000000303030303030303
  | 2, 10 => 0xf0f00000f0f000000000000000000000000000000000000000000000000f0f0f0c0f0f0f0c000000000000000000000000000000000000000000000000000ff00ff0fff0fff000000000000000000000000000000000000000000000000ccc0ccc0ccc0ccc00000000000000000000000000000000000000000000000000f0f0a0a0f0f0a0a000000000000000000000000000000000000000000000000ccffccffccffccff00000000000000000000000000000000000000000000000000cc00cc00cc00cc000000000000000000000000000000000000000000000000faaafaaa00000000
  | 2, 11 => 0xf3f0f3f0f3f0f3f000000000000000000000000000000000000000000000000000000000000aaaa000000000000000000000000000000000000000000000000ff00ff00ff00aa00000000000000000000000000000000000000000000000000f0f0f0f0e0e0e0e0000000000000000000000000000000000000000000000000ffffffff00330033000000000000000000000000000000000000000000000000ffff0303ffff0303000000000000000000000000000000000000000000000000000000000f0f0f0f000000000000000000000000000000000000000000000000ff00ff00ff00cc00
  | 2, 12 => 0xfffffafaffff0000000000000000000000000000000000000000000000000000ffffffff55550000000000000000000000000000000000000000000000000000ff00ff00f00000000000000000000000000000000000000000000000000000007700770077007700000000000000000000000000000000000000000000000000aaaaaaaaa8a8a8a8000000000000000000000000000000000000000000000000f3f3f3f3f3f3f3f3000000000000000000000000000000000000000000000000ffffffff0f0f0000000000000000000000000000000000000000000000000000ff11ff11ff11ff11
  | 2, 13 => 0xeeeeeeeecccccccc000000000000000000000000000000000000000000000000ffffffffa0a0a0a000000000000000000000000000000000000000000000000000000000fcfcfcfc0000000000000000000000000000000000000000000000003322332233223322000000000000000000000000000000000000000000000000faaafaaafaaafaaa000000000000000000000000000000000000000000000000ff00ff00ff00f000000000000000000000000000000000000000000000000000eeaaeeaaeeaaeeaa000000000000000000000000000000000000000000000000eaeaeaeaeaeaeaea
  | 2, 14 => 0xffffffffc000c0000000000000000000000000000000000000000000000000000000fcfc0000fcfc000000000000000000000000000000000000000000000000000f000f000f000f0000000000000000000000000000000000000000000000003333222233332222000000000000000000000000000000000000000000000000aaaaaa00aaaaaa000000000000000000000000000000000000000000000000000a0a0a0a0a0a0a0a0000000000000000000000000000000000000000000000003333000033330000000000000000000000000000000000000000000000000000ff05ff05ff05ff05
  | 2, 15 => 0xfcfcfcfcf0f0f0f000000000000000000000000000000000000000000000000088ff88ff88ff88ff000000000000000000000000000000000000000000000000ff80ff80ff80ff80000000000000000000000000000000000000000000000000ffffffff0000555500000000000000000000000000000000000000000000000000fa00fa00fa00fa000000000000000000000000000000000000000000000000ff00ff00fa00fa00000000000000000000000000000000000000000000000000ffaaaaaaff000000000000000000000000000000000000000000000000000000aaaaffff0000ffff
  | 3, 0 => 0x330033003300330000000000000000000000000000000000000000000000000000ff000000ff000000000000000000000000000000000000000000000000000000ee00ee00ee00ee00000000000000000000000000000000000000000000000000000000ffffaaaa000000000000000000000000000000000000000000000000f0f0e0e0f0f0e0e00000000000000000000000000000000000000000000000000f0c0f0c0f0c0f0c0000000000000000000000000000000000000000000000000077007700770077000000000000000000000000000000000000000000000000f0fff0fff0f0f0f0
  | 3, 1 => 0xff00fc00ff00fc00000000000000000000000000000000000000000000000000ccccccccc8c8c8c80000000000000000000000000000000000000000000000000000000055555555000000000000000000000000000000000000000000000000fff0fff0f0f0f0f000000000000000000000000000000000000000000000000000ff0fff00ff0fff000000000000000000000000000000000000000000000000ffa0ffa0ffa0ffa0000000000000000000000000000000000000000000000000f300f300f300f300000000000000000000000000000000000000000000000000ff33ff33ff33ff33
  | 3, 2 => 0xfffffffff000000000000000000000000000000000000000000000000000000003ff03ff03ff03ff000000000000000000000000000000000000000000000000ffff0055ffff0055000000000000000000000000000000000000000000000000ff55ff55ff55ff550000000000000000000000000000000000000000000000005500550055005500000000000000000000000000000000000000000000000000ffffffff55005500000000000000000000000000000000000000000000000000ffaaffaaffaa0000000000000000000000000000000000000000000000000000aaaa0000aaaaaaaa
  | 3, 3 => 0xff000000ff00000000000000000000000000000000000000000000000000ffffaa00ffffaa00000000000000000000000000000000000000000000000000ffffffff05050505000000000000000000000000000000000000000000000000afafafafafafafaf00000000000000000000000000000000000000000000000054545454545454540000000000000000000000000000000000000000000000000000cccc0000cccc000000000000000000000000000000000000000000000000f0f0f0f0a0a0a0a0000000000000000000000000000000000000000000000000fafaaaaaf0f00000
  | 3, 4 => 0x4444444444444444000000000000000000000000000000000000000000000000bbbbbbbbbbbbbbbb0000000000000000000000000000000000000000000000002222222222222222000000000000000000000000000000000000000000000000fffffffffff0fff0000000000000000000000000000000000000000000000000ffff0505ffff0505000000000000000000000000000000000000000000000000fcf0fcf0fcf0fcf0000000000000000000000000000000000000000000000000aaaaaa88aaaaaa8800000000000000000000000000000000000000000000000000ff00f000ff00f0
  | 3, 5 => 0xcccccccccc88cc88000000000000000000000000000000000000000000000000ccccddddccccdddd000000000000000000000000000000000000000000000000000000000f0fffff000000000000000000000000000000000000000000000000ffffffffffffaaaa000000000000000000000000000000000000000000000000ff0fff00ff0fff00000000000000000000000000000000000000000000000000ccccc8c8ccccc8c80000000000000000000000000000000000000000000000000000000000ffffff000000000000000000000000000000000000000000000000dddddddddddddddd
  | 3, 6 => 0xaaaaaaaa88880000000000000000000000000000000000000000000000000000ff00f000ff0000000000000000000000000000000000000000000000000000003030303030303030000000000000000000000000000000000000000000000000ff00ff00ff0fff0f000000000000000000000000000000000000000000000000f800f800f800f8000000000000000000000000000000000000000000000000000033003300330033000000000000000000000000000000000000000000000000000000005555ffff00000000000000000000000000000000000000000000000000fc00fc00fc00fc
  | 3, 7 => 0xf0f3f0f3f0f3f0f3000000000000000000000000000000000000000000000000000000003333ffff0000000000000000000000000000000000000000000000000000333300003333000000000000000000000000000000000000000000000000ff00ff00fc00fc00000000000000000000000000000000000000000000000000ffff3333ffff0000000000000000000000000000000000000000000000000000aaaaaaaaaa88aa88000000000000000000000000000000000000000000000000ffffffff33330000000000000000000000000000000000000000000000000000ccddccddccddccdd
  | 3, 8 => 0xff00ff55ff00ff550000000000000000000000000000000000000000000000000f5f0f5f0f5f0f5f000000000000000000000000000000000000000000000000f1f1f1f1f1f1f1f1000000000000000000000000000000000000000000000000fcccfccc00000000000000000000000000000000000000000000000000000000fffffff0fffffff00000000000000000000000000000000000000000000000000f0a0f0a0f0a0f0a000000000000000000000000000000000000000000000000ffff0000ffffaaaa000000000000000000000000000000000000000000000000fa00f000fa00f000
  | 3, 9 => 0x5050505050505050000000000000000000000000000000000000000000000000f0f0f0f0000000000000000000000000000000000000000000000000000000000000000333333330000000000000000000000000000000000000000000000001111111111111111000000000000000000000000000000000000000000000000ffffffff33333333000000000000000000000000000000000000000000000000333333330000000000000000000000000000000000000000000000000000000000000000ffaaffaa000000000000000000000000000000000000000000000000aaaaaaaaa0a00000
  | 3, 10 => 0xaaaaaaaa88888888000000000000000000000000000000000000000000000000fcfcfcfccccccccc000000000000000000000000000000000000000000000000fafafafaaaaaaaaa000000000000000000000000000000000000000000000000fffffffffafafafa000000000000000000000000000000000000000000000000cccccc00cccccc000000000000000000000000000000000000000000000000000e0e0e0e0e0e0e0e000000000000000000000000000000000000000000000000ccccc0c0ccccc0c000000000000000000000000000000000000000000000000000000000eeeeeeee
  | 3, 11 => 0xffaaffaaaaaaaaaa0000000000000000000000000000000000000000000000000000aaaa0000aaaa000000000000000000000000000000000000000000000000ffccffcccccccccc000000000000000000000000000000000000000000000000ffffffffcc00cc00000000000000000000000000000000000000000000000000ffccff00ffccff00000000000000000000000000000000000000000000000000fffffafafffffafa000000000000000000000000000000000000000000000000ffffff00ff00ff00000000000000000000000000000000000000000000000000fefefefefefefefe
  | 3, 12 => 0xf0f0f000f0f0f000000000000000000000000000000000000000000000000000ffffffaaffffffaa000000000000000000000000000000000000000000000000ffeeffeeffeeffee000000000000000000000000000000000000000000000000eeeeeeeeaaaaaaaa00000000000000000000000000000000000000000000000000000000ff00ff00000000000000000000000000000000000000000000000000fcfcccccfcfccccc000000000000000000000000000000000000000000000000ffccffccff00ff00000000000000000000000000000000000000000000000000cccccccccc00cc00
  | 3, 13 => 0xffffccccffff0000000000000000000000000000000000000000000000000000fff0fff0ff00ff00000000000000000000000000000000000000000000000000ffffcc00ffffcc00000000000000000000000000000000000000000000000000ffffffffeeeeeeee000000000000000000000000000000000000000000000000ffffffff88888888000000000000000000000000000000000000000000000000fff0ff00fff0ff00000000000000000000000000000000000000000000000000fffafffafffafffa00000000000000000000000000000000000000000000000000000000cccccccc
  | 3, 14 => 0xfffffffffcfcfcfc000000000000000000000000000000000000000000000000ffffffffffaaffaa000000000000000000000000000000000000000000000000fffcfffcfffcfffc000000000000000000000000000000000000000000000000ffffffffaa00aa00000000000000000000000000000000000000000000000000ff00cc00ff00cc0000000000000000000000000000000000000000000000000000000000ffff0000000000000000000000000000000000000000000000000000f0f0f0f0f000f000000000000000000000000000000000000000000000000000aaaaaaaaaa00aa00
  | 3, 15 => 0xffaaff00ffaaff00000000000000000000000000000000000000000000000000eeeecccceeeecccc000000000000000000000000000000000000000000000000fffff0f0ffff0000000000000000000000000000000000000000000000000000ff00ff00cc00cc00000000000000000000000000000000000000000000000000ffffffffffccffcc000000000000000000000000000000000000000000000000ffccccccffcccccc000000000000000000000000000000000000000000000000fffffcfcfffffcfc000000000000000000000000000000000000000000000000ffffeeeeffffeeee
  | 4, 0 => 0xffffcccccccccccc000000000000000000000000000000000000000000000000cccccccc888888880000000000000000000000000000000000000000000000008800880088008800000000000000000000000000000000000000000000000000ffffffccffffffcc000000000000000000000000000000000000000000000000ff00ff00aa00aa00
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x80400cc02004003
  | 4, 0, 0 => 0x905007071000024080101340001b0380400100003c090680c40280906416031400028180100040000a024170590000540e010034000090381404d0000240e0481140000a0241003100003c0e0340c40000a02c0100100002806010004000090200401d00001804000054
  | 4, 0, 1 => 0x2e02c0401d0000202d0100740000a02c0400d0000b0020100040000e050070ad0000242a048004000290a0270310000980e010004000090680401d0000940e0500740000a0382408d00003c0908816400009020070850000280e0800c40000907c0401d000078090641d4
  | 4, 0, 2 => 0xa02c040d900002435010164000090383401d000028090641d40240e0480703140006c040001c40000802c0401d0000240e01c33400008010070ad00002432004004000090201401d0000380b050074000250200401d0000c40b0100040002802c040c10000242f064004
  | 4, 0, 3 => 0xa03e010034000090c80400d0000a03e0f40040003c0382408d0000240e050074000090382201d0000dc0801007400015038010010000280e0ec3a40000f038340e90000240e0e40c400009010070e10000dc0e050074
  | 5, 0, 0 => 0x4d0280b010005000090380410405500028024470100350002c0280b0100050002803824100235000091304b010165000090384a100495000090380401c48500028024470f4005000460dc0e0100750003c0240e010235000290a00e0304550002911004000435000420a00b01041500028038201000c5000280382408c3f5
  | 5, 0, 1 => 0x290241907443500000024080100740000f0b80b0100050000f0202d0100050000f1580e0102350000f1540e010005000290a00e0905450000a024000841c50000a038040004e5000530a00b0100050000a03804000525000290240e1440050000f038140002b50000a03820010005000290a0091400050002913c040004e5
  | 5, 0, 2 => 0xf024080500050000a17c0e0100050002802c5e0100050000f0dc0e0002150003703804000075000530a0040004e50005d024080100050000f0380b050005000280385c0800c50000916c0e010005000291680e0100050000a1640e01000500028160040001c50000f094080100050000a03802010005000290a009010575
  | 5, 0, 3 => 0x691a00e01000500029024670400c50000a038000842b50000a0dc0e0100050000f020040002b50000f1980e000215000090384a01c0c50000a1940e0100050000f1900e010005000290a009040635000420a00b0100050000a0240e010415000290a00e188545000290a018010415000460240e010075000610240e050605
  | 5, 0, 4 => 0x290a0091d40c5000280247401007500009038671000c50000f0a0090400c50002802c0401c165000290383b0e843500029024730641d5000290a00e1c8005000291c40e010235000290a00e1c00c500009038040000550006f0240e0100750006e0a00b1b4005000290a0090746c50000a1ac0e0100050000f1586a010005
  | 5, 0, 5 => 0x290240e0500750000a0240e01003500061024080106050000a02479010005000290a0780400c5000290a00e0d03a5000290a0090647750000a0380b0002150000f0240e05007500028024760100050000f0200b010005000420a0040004e50000f0240e0003350000f0dc040001c5000290a0090400c50000a0540e000215
  | 5, 0, 6 => 0x28024190743f5000310240e0100050005d0dc0e010005000290a0180100050000f0240e05041503c28024190580c6000280240e010305000290a00905c165000091f00e0100750a00e02c0401c0c6000281a4180100050000f0a0180100050007b1e8040001c50000f0a00905c1650002e0240e0100750000a010000702b5
  | 5, 0, 7 => 0x420a0090641d5000291c46a0100050000a0240e0ec0050000f0dc0e050005000290a0180ec0050000a0240e05c005000290a009010825000291a00e010235000810240e010075000280240e050075000291c40e0ec3a50000a2000e010005000091fc0401c1650000f0240e0d00050007e0a00b010005000280240e1f4115
  | 5, 0, 8 => 0xa0240e010115000282180e0902350001503804048005000850a03e0100050000a024840101650000a02c040001c50000f0240400038502809038190000c6000290a00e080635000290a0190742b5000090385c19c0c50000a1e00e01000500028024191001d5000290a0830640050000a054040001c5000290a03b0e81c5
  | 5, 0, 9 => 0xf0a00e0800c50000912c041001650000f0382d010005000280248c064005000290a0090308b50008a0a00b0100050000a02c040640050002802c041003650000f2040e0103a5000290240e010895000460240e01013500009220730640050240e010120000760000f0240801007500029038670800c5000870a00b010005
  | 5, 0, 10 => 0xa0240e1042150000f02408010415000460240e01c2150000a0240e010235000290a018010235000280383b0e83f50000f0a00e090235000290a00e0800c5000290a00b234165000290a00b0641d50000f02c040009050004202c040004350002802c040008f500009038140008e5000290a00e2343a50002902408010075
  | 5, 0, 11 => 0xf0240e05000500093024040001c50002c024320100050000f0240e0880050000903808010075000280940e0100350000f0dc08010005000290a083010165000290a004000925000280383b1003a50002802408010075000290a00e090235000290a00e2440c5000420a00b000215000280244c05c165000280940e0f4005
  | 5, 0, 12 => 0xf0a00b0100350009a0240e010005000280240e2640750000f0a00b0f4005000290a00e2600c5000091fc04100365000290a00905c975000290a00b064545000290241003043503c0b258040640060000903839010005000951580e01000500009038000840550004d0a03e010005000282500e0ec3a502809038040580c6
  | 5, 0, 13 => 0x2902417058435000280240e0109e50000f0540e0100050001e0240e0101d50009d0240e010005000290a00b010035000292700e090235000290a00e2349b50000a024041041c5000290a00e0340c5000460240401c1c500009020040008e50000a0240e0103650000903814100605000290a00b0f40050000a17c040001c5
  | 5, 0, 14 => 0x2828c0e01000500028024880641d50000a0240e00021502809038120000c60000f02408010005000290a018000215000460940e01007500029024a20100050000901000070055000290a00e000a1500009038040500750000f0240e2800c50000a27c0b0100050002906004000435000290a0590641d50000a0246a010005
  | 5, 0, 15 => 0x290a009038af50002802c04000ae5000290a00e0e8ad5000290a00e08cac5000460240e0500750000a024ab06400500029024080506050000f0dc0e0104150000a2a80e0103a5000290a0a9010005000a803804000055000a70240e0002150000f2980b0100050000f03804000a5503c2802c190000c6000a40240e010005
  | 5, 1, 0 => 0x2c0540e01000503c5602c0406400600009038a0010075000b20a00b0100050002903820030435000290a0090680c5000290a044010005000282c40e0100050000a02c04000165000290a0101c00c50000a0242a0100050000a038041042b5000460380401c2b5000290a00e010b050000902004100605000281600e010005
  | 5, 1, 1 => 0xa2e00e0900050002802419074b750000f0247c0101650000a0540e0104150a00b0101900007600028024100303f5000090bc0e0100050000a03804000b65000290a0790102350000e010000ac055000290382408c4350000a2d40b010005000290a0092d00c50000a03804000b35000290a06a0902350000a024040001c5
  | 5, 1, 2 => 0x4602408010075000290a00e0ecbd50000a0940e0100050000903814000075000290a0100302b502815038040000c60000a0380b01041500028024101000c5000460380b0100750000f0a0090641d5000290a00e010bc50000a2a00e010005000bb1580e01000500037038040008e5000290a009000ba5000280382408cb95
  | 5, 1, 3 => 0x28024170583f50000a024100100050000e02c04000055000290a009058c250000f0dc0e010005000c1038040002b5000290a00e0ec2350000a3000e0100050000f0380d0100050280e02c040000c6000290a009234165000290a009088165000290a0090641d500028024bf1f4005000290a00e2f80c50001503804000055
  | 5, 1, 4 => 0xa038040002b50000f1980e010005000280240e318005000290a00b0400c50002806004000405000290a0170582b50000a3100e010005000290dc0e0506050002802417100165000291a018010005000290a0200301c500028314040008e5000290a0c405c165000290a009038c3500028060040003f50000a0240e050005
  | 5, 1, 5 => 0xf024140001c50000f0a00e0ec3a5000290a00e090ca5000c90240e0100050000a0240e010495000293200b0100050a009064400580c6000290a02408c1c50001503804000075000290244b05c1650a0090387d01c0c6000290a009064545000c70280b010005000290a0790ec3a50007b1e80e010005000090d40e010005
  | 5, 1, 6 => 0x290a00b05c1650002913c0b010005000290a0c50100050280901019000166000000240e0500740000a0540e010005000290a00e0ec3a50000f0240800021500009020040000750000f0241f010005000cd0240e0480050000a0240e0040050000a3300e010005000280240e32c0c50000f0a0c5010005000280245c0400c5
  | 5, 1, 7 => 0x28024d10101650005d0240e0500050000a02408010005000d00540e0100050000a0240e33c0c5000290a01833c0c50000f0241a0100050000f0940e05000500028038200303f5000290a06a0ec0050000a0380b010005000290a004000ce50000a0240e0101d5000290a0200400c5028090380401c0c6
  | 6, 0, 0 => 0x290a0d6038040018000a428210040582b6000290240e33c670318000a00b010190003f60002802484010400598000a00b010001001c6000d50a025038040018000a42802c04000976000280240e000213518000a0090380401c16603c280240406400059c000a428210c40101660a0090381900040031c000a00903804074b760000f34c0e010000ad8001340934804000436
  | 6, 0, 1 => 0x2937056038041058000a4aa038040e84360000f11809038000858001180903804000076000290a0090380436d8000a4280540e0100060000f0a00e02c040018000a0da038040008e60000f0a009038040758000a40902004000606000280240e00021365800028091580e010006000290240e010003618000a4280240e35c00603c280240e01007031c000280903804000436
  | 6, 0, 2 => 0x290a009038e10018000a42803804000e06000df0a00e02c0400180003c280240e33c0c6000290a059038041058000a4092104b0101660002931c0b258040018001082802c040640060004d0a009348000858000a4092ac19000436000292980901000379800134280940e01000600028220590380400180002809038040004160000f0940e0104a0018000a4283740b064006
  | 6, 0, 3 => 0x290940e0104a0018000a42803804000e56000e40a009038000858000a4280380b010006000290a009038040758000a428024e3010006000290a009038a0031800028280240e0002160002938809010000718000240e170670100060002802c040640010180003c28024080100060a4280240e01007031c000240e0104110c3f60000f1580e010000e980027009038040003f6
  | 6, 0, 4 => 0xa0240e010401058000a4c70a0040004e6000290a0093ac040018000a4280380b05c0060002803804000ea0ad8003a4280240e010006000290a009038cf0318000a42817c0e010416000290a0093a019001800184280240e0500060002939c09038040018000a4282e00e000ac6000e60a009038040018000a4282a80e0e82160000f0240e020040018003400a0240e010006
  | 6, 0, 5 => 0xf0380b258040018000a4283b8040005260000f0a0da038040018000a4283b40e010416000290a00e010003b18000a40e010410ac4360002802488038041058000a42802418010006000292700e010000ad8000240e010401044360004602809038040018000a009038410843f60009c0240e010001018000a42802408010006000290a00e02c3b0018000a0090380408c3f6
  | 6, 0, 6 => 0x610a00e010000ad8000a4281e00e33c0c6000290a0090100022d8000a4281940e010416000290a0f202c0400180003c09158040001c6000290a00b010001498003c4280240e010006000d50a00e010000ad8000240e1fc040008e60000f024040001c10d8000a428024f0000ef6000292982802c040018000a40e19c20010006000290a00e010002958000a40b01000058436
  | 6, 0, 7 => 0xf50a009038040018000a4281e01801000600028024d10380400180003c4d0a00b01000600028130c4038040018000a428038410842b6000290a037038041058003a4280240e010406000290240e010601218000a4282100b010166000280240e100410858000a4280380408c2b600029118370380418180003cf4024040001c6000280240e010003cd8000a00903804100236
  | 6, 0, 8 => 0xf0a00e010001398003e4280240e0100060000f0a00e010001498000a04c038040002b600029024040001c10d8000240e01000100056000290a00b000160858000a4283e00b0100060000f0a009038990018000280903832010006000293dc0e02c0400180003c2803820010006000293d80e010000ad8000a4283680e01000600029028090100007180003c0e0104a0002b6
  | 6, 0, 9 => 0x4d0a42802c040018000a4710240e0002160007e0a009038040018000a4280240e01054600028024040001c3518000a00903804000fe6000290a06b038041058000a4283f40e010006000290a078038240018000a4283f00b0100060002902473038000858001b828038fb0002b6000290a0fa0380400180003c28024000841c60002802404000070718000a428024100000c6
  | 6, 0, 10 => 0x290a009000210718000a4b803824000436000290a00e010001398000a4280380400052600028024040001c36580040c280240e010006000290a00903899001800408290a00b010006000290a0b81a8240018000244c12c0e010006000290a00e080040018000a428038200100c6000e90a009038044058280240e010400580c7000290a100038040018000a4283fc0b010006
  | 6, 0, 11 => 0x290a00e24404001800430280240e000216000290a00b0100042d8000a4284280e010006000280380b010003a980003c251580e0100060002802c040003f4258000a428024ab0006c60004d0a10802c0400180041c280240e0104160000f0940e0100010d8000a4282e079010006000290a106038040018000a4284140b0100060000f11809010000718004100a0240e010006
  | 6, 0, 12 => 0x290940e0100010d8000a05f010000703f6000e40a009010000718000a0860240e0104160000a2a809038040018000a50e0244a0001c6000cd02809038040018000a4284340e0100060000a0a009010000718000a42803804090236000290380b0104110d8000a40b0100010c906000292a871038040e98000a49c0380b01000600029024ab1cc1900180003cf40940e010006
  | 6, 0, 13 => 0x290a00944c040018004380a0240e010006000294480e02c040018000a5111580e010006000000280903804105400354284200e010006000d50a00e02c04001800000460240e010075000e90240e0104110d80003c280940e000216000280940e0100001d80002809038040001c6000290a0090391000180003d0f0240e010006000280240e010412398000a4282a8040e81c6
  | 6, 0, 14 => 0xf0380b0104a0018000a428024e8010166000290a05f02c040018000a4280380b10421600028024041041c0fd80003c281640e010006001040240e0104010d8000a4280380b010236000290a11502c040018000a4280240e000ad6000001082802c04001400184280380b010006000290a114038040018290a05602c040640070000f0240e010140018000a42801000138526
  | 6, 0, 15 => 0x9038040004346580018428024080100060000f11825038040018000a428060040000c60002817c04000400718000a4280940e000216000290a00b010004618000a04c0380b010006000280380445c000ad8000a4280240e0800c60000f0a43703804001800174280240e000216000291c40e010000e98000a42802417000166000290240e0100045980021c280240e010006
  | 6, 1, 0 => 0xf0a05f038040018000a4280247c010166000290a059038040018000a40903814000436000280246a010000fd80f0a00902c0406400700029024100100010d8000a409038670104160006e0a00e02cfb001800228280240e010006000290a0091e4041058000280903804064006000290a11a010000718000a00903804100366000e90a0090384108580002809038040000c6
  | 6, 1, 1 => 0x290dc0e0100018180003c56038040002b6000290a00b0100046d8000a4280240e0902360000f038040002b10d800174460240e0100060a4280241900016031c000000903804000055000290a00e260040018000a428010410702b60002827c0b010000fd800134290a0040004e60002802404100410718000240e0100010c3f6001040a009038400858000a4282e00e0ec006
  | 6, 1, 2 => 0xf11809038140018000a4280240e0641d6000280246a010001018000a4c403804000436000280240e0100047980003c0903804000906000290a05f0380400180010809038040004360002902473010000718000a42802410000216000280240e0100023d8000a0090111d0001c60000f3d00e010000ad8000a4280240e0011c60006e0a0090387d00180003c280240e010416
  | 6, 1, 3 => 0x290a009038044858000a4284800e0100060000f0a00e000210ad8002ec280240e0100060002803804000070ad80003c280dc0e01000600029038040002b10d8000a09f02c0400040600009038040004010d8000a009038000843f6000291c4090100007180037c280240e010416000290a06a010000ad8000a40a038040002b60000f0a0650380400180047c280240e010006
  | 6, 1, 4 => 0x290a065038040018000a4283100e000216000290a00e0112849d8000a428038040e92660000f4940903804001800108280240e0002160002931c5602c040018000a4280380d010006000000a42802410031400250090380400043600028038040002b3518000a4c702c04000436000290a05f0100049180048c2803804001226000290a0ed038040018000a4280240e010416
  | 6, 1, 5 => 0xdf0240e0100023980003c46038040002b60012c4200e0100010d8000a428038000842b6000290a009038044ad8000a4280dc0e0100060012a0a00e010000ad8000a0aa038040e83f6000280240e000400858000a00e010000acd96000290a0090383b10580043028024040001c60000f0a06b038040018000a5290a00b010006000290a00903817105800438090384a0003f6
  | 6, 1, 6 => 0x290244b0380008580002828038040002b60010e0240e128001018000a4281ac0e010006000290a0094c4044c18000a52f0240e0112e600028250090380008580003c28094040001c60002931c2802c000858000a4281e00e0104160002821856038040018000a42802c041b4006000290a12d010000ad80013428348040002b6000290a0b8090000718000a0092ac190003f6
  | 6, 1, 7 => 0x12c0a108038000858000240e0002110cd96000290a06a010240018000a42802c041041c6000290a135038040018000a0aa038041003a60002902815038040018000a4280240e011346000290a009038044cd80039028038040002b6000420a0092ac190018000a50e0384a0002b60006e02809038040018000a44f038040002b60000f0240e280040018000a40903804001326
  | 6, 1, 8 => 0x28038041042b0fd8000280903804000216000282a894038040e98000a42802537010006000290a0660380400180041c280240e0100060000f3d00e02c040018003a428024041041c60000f42056038040018000a428094040001c6000290a0ab064000ad80003c560380b0100060005d0a009010000718000a4280253601000600028024ab0640010180003c0e02c04000436
  | 6, 1, 9 => 0x91cc0e010000fd80003c280380b000216000280380b0100001d8000a42802c040644160013b0a00e4e80400180003c280240e0f4006000290380b0100010d8000a009039390100060002802c04000160fd8000a40903804074436001040a009010400718000a4281a80b010006000290280e02c040018000a428038200000c6000290a13802c040018000a05f1ec0e010006
  | 6, 1, 10 => 0x290a009050000718000a009038043a84160000f0a0091e4040018000a428038240002360002803804100410ad8000a40902004000436000290240e128001258000000a0240e010005000000a428060040014001c409038040003f6000e90240e0100010d8000a409038cf030436000280380b010003518000a009038040008e60013c0a00903804001800000290a00905c165
  | 6, 1, 11 => 0xf0a0040001c0ad8000a428025400640060002917c7a038040018000a0090393f0002160000f1180e02c040018000a49c0240e010416000290a00e02c000858000a00b01000100166000290a00e4f8240018000a009010000703f6000290a0090381d0858000a4280240e0f4006000280380b01000365800028280540e010006000294f40e2580400180003c280240e010036
  | 6, 1, 12 => 0x290a009020000858000a471038040002b6001440a00903804001800354280240e010416000090385c0100010d8000a42802479010006000710240e010001018003a4280240e000216001430a0090387d0018000a473038040002b6000290a009064160318000a5420a00b010006000290a00907c04001800134283480b010006000091cc0e01000101800504280940e010006
  | 6, 1, 13 => 0x290240e010005258000a009010001001c6000282e00e090000fd800390280380b010006000610a009038041058000a42802419001486000294380e02c4a0018000a42851c0e010006000290a0c401000071800118610240e0106060000a5180903804001800028280380b0100060000f118090200400180010828024040001c6000290a0090380400d80003c2803804001456
  | 6, 1, 14 => 0x290a009374190018000a0090385c000216000290a00e010005158000a0091300e010416000284200e010005358000a456038040014c6000290a0ab02c190018000a428024ab0641d60000f0240e0104a10580014c28038040002b6000290a0091e43b001800250710240e010006000282d40b010001018000a428010000702b6000290a14b038040018000a4280254a010006
  | 6, 1, 15 => 0x280940e010000fd80003c280240e05c006000282e00e090001018000a40e08004000436000290a009068040018000a54e0240e010006000290244b010000718001342902c040004360002931c091fc000858000a428040700100060006e0a009038fb105800184280dc0e010006000280380b010410fd80043028038040002b60000a27c09038040018000a094024040001c6
  | 6, 2, 0 => 0x290a009038170018000a428024b40100060004d0a42802c000858000a42803952001516000280380b010401058000a4282000e0100060000f0a078038040018000a1500380b010006000280940e0107d00180003c28038040014f600029024000841c10d8000a40e010001384360012c0a108010000718000a40e0100014843600009010000704336580003c280240e0ec006
  | 6, 2, 1 => 0x290a009558040018000a428038040015560000f0a00b0100007180002809038040003a6000290a00b011540018000a428038000844e6000290a0090100054d8000a428038000845260005d0a00e010000ad80003ca60240e010006000280940e010001018002189c0240e01000603c280240e06400031c000a0781a40e010006000290a0090383b0018000a42803820000216
  | 6, 2, 2 => 0x290a00b0100055d80041028038041002b6000291c40e02c0400180021428024470100060a00e02c0400040031c000a4281e00e010006000280240e050000fd80003c090387f000216000090387f0100001d80003cb81580e010006000291cc0e02c040018000a4091cc0e0101d60002802410010000fd8000a428038040014f6000e90a00e010410ad80003c2802484010166
  | 6, 2, 3 => 0x290a009210040598000a4281e00e0ec0060015b0a009038040018000a42802c040001c6000290a0090101d0718000a0860240e010236000295680903804001800000290a00e0800c50002913c0e0100014980003c280240e01011600028024d20100056580002809038040480060000f0a1580380400180003cd30240e010006000290a00e0903a03180f0a0090387d0000c7
  | 6, 2, 4 => 0x280240e010002b98000a45903804000436000290a158038040018000a4280248405c1660010c0a00e02c040018003a428024040001c6000290a00933c0c0718000a42817c041041c6000290a00e050000ad80003c285740e010006000280240e050001018000a428040040002b6000283100e010000fd8000a009040040004060000f0a00b010190018000a4280255c010006
  | 6, 2, 5 => 0x290a00e010005918000a42802c04064006000290a0090380458d80031c2802c040003f6000290a009010190758000a4285880b010006001610a0090100007180003c460240e010076000290a16003804001800028090387f0100060000a02484038040018000a428024040015f6000000a4280382408d4000a009038040015e6000290a009038040458000a00e010000ac3f6
  | 6, 2, 6 => 0x3c09038140014000a4280202d0100060000912c0e010000fd80003c091580e010416000420a00e010000ad8000a0c403804000406001670a00903804001800598280240e010416000290a15d038040018000a4280240e0107760000f0240e0104110d8000a4285940e0100060002937056038000858000240e0104a0008e6000290a0560380408d8000a4281540e010006
  | 6, 2, 7 => 0x290a0091a8041058000a40a0240e01041600029118090380401d8000248803804000436000b20a0090380400180003c285a80e0100060000903800084430fd8000a00e010001002b60000f3d009038041058000a4280240e5a40c6000290a059038000858000a009170040001c6000290a0095a00405980002809038040001660002917c0e0100010d8000a42e0a00b010006
  | 6, 2, 8 => 0x912c0e0100010180f0245603804064007000282500e010000ad8000a4285ac0e0103a60000f0a009038410858000a0090380401c4160002912cc4038040018000a42827c0b010416000e90a00e02c041058000a40903804104436000420a42802c0400180003c280240e010236000c70a00b010001018000a52003804000436000290a00b010003bd800174280380b010006
  | 6, 2, 9 => 0x9038001002110d800038040002b10cd960000a0240e5bc040018005b8290a00b010006000280240e010005b58000a009038041004960000a024b5038040018000a4285a80e010006000290a009038005b18000280903800100216000290a13102c041058000a46503804000436000280240e01041351800410280380b0104060002912c0e010000ad8000a42817c0e000216
  | 6, 2, 10 => 0x530a00e0100014980003c460240e0104160a009038040640001dc000a428010001381c6000290a009038410858000a42801000070526000290a16b02c040598000a00903804104d960002911809038600858000a4280240e010236000290a170038040018000a428080040001c600029038000842b10d8000a4282ac59064006000290dc0e0100010d8000a0092200e000216
  | 6, 2, 11 => 0x291ac0e0100010d8000a009038040743f6000290a00b010005c98000a4281940e0002160000f49409038000858000a40903804000056000290a00e02c1400180013428024d20104160000f0247f0100007180f0a009038040580c7000290a00e02c8d0018000a42802c10010006000290a106010000718000a4283740e0900060002949409038005c58000a409038670000c6
  | 6, 2, 12 => 0x280244c038170018000a4280240e00174600029438090384a10580003c460dc0e010006000290247f0100055d80013428194d2010006000290a037038000858280240e0107d0000770000a0a009038041058000a428024cf0400c6000294f456038040018000a01503804000406000dc0280903804001800118280240e010076000280380b010000fd8000a45603804001736
  | 6, 2, 13 => 0x290a0092ac19105800108280380b0100060002802408010000fd8000a428010190004e6001770a00e02c040018000a009038cf0303f6000290240e010005d98000a4281e00e010236000290a009020140018000a0092ac88064006000290a00b010005d582802404064001001670004d0a00911c0400180003c0903804000486000e40a0090380410580003c090dc0e010006
  | 6, 2, 14 => 0x290a00e33c0c0ad8000a0092104c010166000280240e33c400318000a4281900e010006000860240e0100010d8000a009038cb010006000291cc59038040018000a0860246a01000600009038045e0001018000a00917010010006000290a00e0101d0ad8000a00e02c04000406000292e071038040018000a009038041001d6000290a083038040018000a4281ac0e000216
  | 6, 2, 15 => 0x290a0aa038042f58000a44b0380b010006000290a17a0380400180003c250387f010006000290a00e0103b0e98000a00903804000056000091580e010002398000a428020040002b6000290a0660380008580031c091fc040003f6000285e409038040018000a00902004000406000282500e02c040018000a4dc158040001c6000e90a00e010000ad8000240e0100010c8e6
  | 6, 3, 0 => 0x290a0561a8040018000a0860240e0002160012c02809038040018000a40e02c00084436000290a17d03804001800024040001c10c3f60004d0a0093f0040018000a42802c04001096000290b8091fc040018005f0280240e0100060000e02c04000433658000a428038040017b60000f0a05f010000718000a428164040001c6000f40240e0100023980002809038040002b6
  | 6, 3, 1 => 0x2902473038041058000000a0240e00021500029024790100010d8000000f024080100050004d0a00b010000fd80031c091fc04000406000280385c010000ad8000a4285fc0b0100060000f0a009010410718000a42808010010006000280240e000212398000a428038040017e6000290a0aa0380408d800410280240e010076000290a00b01016105800024881cc0e010006
  | 6, 3, 2 => 0x290a00e010006058000a009220040001c60000a0240e33c04001800024040004007043600028024000841c0fd8000a4281640406400600028038040004e0fd8000a49c0240e010236000291c409038041058000a00e010001483f60000a02404000400718000a0092300e0100060002803820010000fd8000a42817c040001c6000290a180010000ad8000a4c71fc040002b6
  | 6, 3, 3 => 0x290240e19c000858001342802c04000406000290a0091e40008580003c2827c0b010006000290a0092100425d8000a4280240e0400c6000290a0dd0386200180011809038040008e6000290a009010410718000a428025830100060000f0a0091a80400180003c0a0240e0100060002911809010600718290a00b010000580c7000290a009010006098000a4040001c0ac436
  | 6, 3, 4 => 0x290a16b0380426d8000a4d303804001866000290a00b064000318000a00e010001004e60000a0240e010240018000a428024190001d6000280380400040149800028090540e010006000c70280903804001800430280240e010416000290a00e02c040758000a4280240e0ec3a6000290a00e010006158000a428194040001c60002803820010001018000a00903804001846
  | 6, 3, 5 => 0x2932009038040018000a428039690103a6000290a078038040e980003c0e1fc040002b6000290a0b8038241058000a4286280b010006000290a189038040018000a4280246a010006000290a009038000cd8000a4286200e001876000290a0000841c0ad8000a42803804000456000290a037010000718000a46f0240e12800600028024001002107180037c0903804000436
  | 6, 3, 6 => 0x280240e01000351800028090380b010006000290a0090398e0018000a009038041018d6000290a18c02c040018000a4282a8790103a6000290a00802c040018000a428038040018b60000f0a0250380410580003c280240e000216000280240e0100001d8000a0090380401c0c60000a0240e010001818000a42827c0b010006000e90a00e02c040018000a4280380b33c0c6
  | 6, 3, 7 => 0x290a0250380410580f0a025038040000c7000290a00903800085800174280240e010416000290a1940380464d800648280240e0104160002864409038040018000a42831004000166000280240e010006418000a42863c0e010006000dc1580e010000fd8000a4090383b000436000df0a009038000858000a40903817000436000290a13102c040018000a4281ac040001c6
  | 6, 3, 8 => 0xa0a009038040018000a009038cf1700c60004d0a00b4e8040018000a4281e4040003a60013b0a1080380400180003c28024ab0640060002817c7b010000718000a42802c040003660004d1b82802c040018000a4c71fc0b0100060000f0a0aa038040e98000a47803804000436000280380b170040018000a059038040003f60000f11809038040018000a5950240e010006
  | 6, 3, 9 => 0x290a078038000858000a0590380400040600028024040001c2398000a4282a80e0103a60002817c0e010000fd8000a428038180100060002821809010000718000a40912c04000166000290a00e010006598000a40921004058436000290a009038170598000a4280240e4f80c60002913c09038040018000a40b01000070436000dc1580e0100010180003c090384a0000c6
  | 6, 3, 10 => 0x280240e010410fd80003c280383e010006000460240e010600fd8000a4280240e0504160000e010000ac430fd8000a025038043ec0060000002809010000714000a4460240e050606000290a0090380466d8000a428024100104160000f0240e010006698000a428024ab064006000290a00e02c041518000a4286640b01000600028025980380400180065c280380b010006
  | 6, 3, 11 => 0x290a0aa1a8040018000a428038cf0800c60000f0387f02c040018000a0b82180e0900060002917c7a010000718000a59e1580e0100060000f0a00e010410ad8000a40b01019000436000291c4091e4040018000a4280240e0d0006000290a009210160858000a42802c000841c60019d0a0090380400180003c6f0240e010006000290a0aa0383b0e98000a42802404671726
  | 6, 3, 12 => 0x290a00e0f8040018000a088038040002b60000e010001002b10d8000a4283100e01041600028038000842b0fd8000a037038040003f6000420a009038041058000a40919c040001c6000290a00e010006818000280e010001002b6000290a09f010001398000a4280dc0e0500060000f0a00b0100005980003c09038040019f6000281940e010000fd8000a05f03804000406
  | 6, 3, 13 => 0x290a00b010000598000a42802c040580c6000280385c080040018000a4280383b0003a60000f67809038040018000a42802c19000216000290a0090380468580003c2802474010006000290a16202c000858000a42852c040001c6000290a00e010410ad8000a00903804100416000291180e010600ad8000a49c0246a010006000460240e010401818000240e010003a8436
  | 6, 3, 14 => 0x290244b038041058000b00a0240e010006000290a009039a869d8000a00e000400842b6000280dc0e010001018000a4280240e699a56000290a009010000e18000a0940240e010416001a40a42802c0400180003c28024040001c60002931c2802c041058000a025038040008e60002968c09038040018000a4286880b010006000281940e010001018000a06b038040003f6
  | 6, 3, 15 => 0x12c0a025038040018000a428024040001c6000290a009039aa0018000a40903841084436000280240e010006a58001340a0240e0100060012c0a108038041058000a49c0240e000216000000a428024190754000240e0104110cd96000290240e0102310d80037c28024040001c6000290a0091d0040018001840903804000436000290a0091a80408d8000a009038003a8216
  | 6, 4, 0 => 0x1ac0a0090380401d800028b80240e0100060000003c37038040014001b809038fb000436000290a081038040e98000380b0100010c3f6000d50a009038000858000281503804000406000291c4090383b0018000a4282d40b010006000091300e0100010d80014c280240e0100060000f0a0b8038240018000a4286ac040001c6000290a059038040758000a06b03804000406
  | 6, 4, 1 => 0x9038041280001d8000a42803804001b06000290a00e0b40400180003c280380b010416000290a00b010005658000a4280240e6bc0060000f298090100007180003c290240e050006000290a009038230858000a4280243b0001c6000290a009039ae001800184280240e000216000280240e010006b58000a4091fc04000366000290a00905c000718000a0090380408cb96
  | 6, 4, 2 => 0x2902467040040018000a4460380b010606000282200e02c040018000a4286cc0e0100060000e02c040004010d8000a0092200e0101d6000280380b000210fd8000a42803824001b260000a0380b0100010180003c280940e010006000290a078010000718000a0091300e000216000280240e010006c580003c2e0240e010006000290a0b80382400180003c090384a000216
  | 6, 4, 3 => 0x290a025038040018000280903804000056000e60a009038041058000240e19c040003f60002802479010000fd8000a4090381400060600028038040002b239800648280240e010006000290a00b010001b18000a42802562001b560000f0247c038040018000a4286d00e010006000282180e010000ad8000a4280380b01041603c280380b01000031c000a42802c04000906
  | 6, 4, 4 => 0xa024ab0380400180003c28024100100060000f0247f010000598000a0040001c0ac3f6000280380b000400858000a42802408010416000290a009038046e98000a44602408010606000e90a009038041058006e4280240e000216000290a004000161398000a4280240e6e0006000280240e010006dd8000a4286d80e010006000290a00e1c0040018000000a038040002b5
  | 6, 4, 5 => 0x290a0091d4040018000a4280dc080100060002903867010000ad8000a4280256b010166000281ec09010000718000a4281e4040002b6000290a1bc038040018000240e19c040004060002802479010001018000a5bb0240e000216000290a00903940031800108280240b0100060000f204090380400180003c280240e0500060000a0240e0104a001800214280940e010006
  | 6, 4, 6 => 0xf50a0090380410580003c283100e010006000280240e178040018000a009010003a81c600028250091e404001800430285940e010006000290a009038140018000a004000400702b60002931c091fc041058000a4280240e234006000290a009038220018000a42802410010006000290a009040040318000a4090384a001bd60002917c040001c10d8000a0090385c010416
  | 6, 4, 7 => 0x281503804001400000290a00e0ec3a5000290a009038003098000a5c30a00b010006000290a00901000709800704280240e010006000290a1c00380400180003c28038040002b6000280240e0100004d80003c28024bf01000600029024041041c10d8000a49c024040001c6000290a0090396803180003c09038041052e6000290a0096fc040018000a00903804001be6
  | 6, 4, 8 => 0x290a00e080041058000a47a024040001c6000290a0c403804001800134290a00b010416000df0a00e010000ad80035428024040001c6000420a009038040018000a42802404001c660000f31c2802c040018290a00b25804064007000290a009714040018000a0090383b0003f6000290a05f000210718000a1c40380b010006000280240e05c000fd8005dc280240e010006
  | 6, 4, 9 => 0x2927c0b0100010d8000a08003804000406000290a009104210718000a4c71ac7f010006000280380b010002398000280903804000076000290a00e010411398000a078038040003f6000290a00e010000ad8000a42803804104526000292e09c038240018000a428024bf010006000290a009010230718000a4091a804000436000282180e02c0400180018428024040001c6
  | 6, 4, 10 => 0x290a00e05c000ad8000a4280240e010ca6000280240e05c001018000a009130040001c60002931c2802c0400180003c091580e000216000091580e0100001d8000a42871c0e0100060000f0240e1fc041058002140f0a00b010006000000280e02c0400140003c090380008443600009038040000710d8000a4283100e05c0060000f02404128000718000a0950240e010006
  | 6, 4, 11 => 0x2902809038000858001b8280240e1b40060000f0a409020040018000a4280240e031cc6001cb0a009038007298000a00903804001c96000291e068038040018001b828024fb0001c6000290a009038cf18d8000a009210040583f6000290a00e0ec000ad80003cf40240e0002160002802c040001c0fd8000a00903804001c860000903804000433518000a0090383b000406
  | 6, 4, 12 => 0x290a00b011d10018000a00903804001d06000290380b19c040018000a0090380001c216000290a07902c040018000a42827c0b000216000850a42802c040018000a0940240e0ec006000290240e0002110d8000a42802404059cf6001020a009010007398000a07803804000406000290a189038000858000a009038fb001cd6000290a0b80382408d8000a4280246a000216
  | 6, 4, 13 => 0xa4280240405c166000290244b038170018000a42802404001d26
  | 7, 0, 0 => 0x294f4280240e010007000290a00e02c04000217000290a09f038040002b7000290a0091ac0e0100070000f0a4091580e0100070002827c09038040004070000f0a00903804000077000290a0095ac0e010007000290a009038040017370000f0a40903804000437000290a009038040018d70012c0a4280240e000217000290a0b82a80e010007000290240e33c04000437000290a00e02d3a010007001cb0a4280240e000217
  | 7, 0, 1 => 0x1040a4280240e010417001d40a4280240e0100070000f0a4280240e000217000290a00903804000077000294a4280240e010007000290a009038cf0002170002931c091580e010007000280240e010000e83f7000290240e010240004370002931c0903804000437000290a00901019000167000290a0090380474c007000292e09c0240e010007000290a1940240e0100070000003c280380b010006000290a00903800085ca7
  | 7, 0, 2 => 0x3a4280240e0100060002937028024040001c7000000a4280240e33c0c6000290a009038240002170002931c280240e000217000290a00e010000ad517000290250803804000437000290a05f038040001c7000290240e02c04000437000290a009038041b4007000290a0b80240e010237000290a00903804000d47000290a009010fb0001c7000290a0097540e010007000000a4280380b010006000000a4280240e0101d6
  | 7, 0, 3 => 0x280240e1fc040003f7000290a0090380b000217000290a0097600e0100070002802484038040003f7000290a00903804001d7700029438280240e0104170000f0a009038040004170013b0a4280380b010007000290a00903800180217000290a009038041041c7000290a0097580e0100070000f0a4460240e010007000290a0aa0240e010417000000a42802408010006000290a00e010000e82b7000280240e010001003a7
  | 7, 0, 4 => 0x290a009038040ec007000290a009038040014d7000290a00903804000417000290a00903804030417000290a0090380405c007000280240e010000583f7000291180903804000607000290a0090386a010007000000a4c70247f010006000290a00903804001cf7000290a0094e00e010007000e40a4280240e010007000000a0090385c010006000290a00903804001a7700029028280240e010007000290a0094200e000217
  | 7, 0, 5 => 0x12c0a428024040001c70000f118280240e01000700029768280240e010007000290a00e1fc040002b7000290a084038040002b7000290a009010000702b7000280240e1fc04000407000290a009038041043f700029764280240e010007000280248403804000407000000a40901000070436000290a00903804670007000290a00903804001b57000290a0843100e010007000290a00903804064417000290a09f0380b010007
  | 7, 0, 6 => 0x29118280240e010007000290a00e010000ad2270000003c090387f010006000290a0090380410041700029508280240e0100070004d0a009038d2010007000000a428024000841c6000000a428038040004e6000290248412c0e010007000000a42803804000526000290a00903804001877000290a00e010000582b7000000a42803820010006000280240e0100010016700000134290a00b010006000290a00e010240003a7
  | 7, 0, 7 => 0x4d0a40903804000437000290a009010240001c70002931c28024040001c7000290a00903804105017000290a0092ac0e064007000290a00903804001a57000290a0090384a0000c7000dc0a009038040003f7000280240e5bc0400040700028024b5038040004070000f0a428024040001c7001dc0a4280240e010007000290a1db0240e010007000290a00933c040001c7001230a4280240e010007000290a00e02c040003a7
  | 7, 0, 8 => 0x290a00902c040001c70010c0a4280240e010007000000a4dc1580e0100060002937028038040002b7000290a00903804000637000290a0b80246a010007000dc0a00903804000407000291bc280240e0100070000f410280240e010007000290a0aa02479010007000290a009010001801c7000290a00e010fb0002b7000290a00903969010007000290a009038040019a7000290a0780240e010007000290a1dd0240e010007
  | 7, 0, 9 => 0x280240e010000ac3f7001040a4280240e010007000290a1df0240e0100070000f0a0aa0240e0100070000f0a4280940e010007000290a00903804001de7000000240e0100010c3f60014103c280240e0100070004d0a4280240e000217000000a4281640e010006000290a009038040019f70006e0a4280240e010417000290a009420040001c7000290a00e1fc0b010007000292e00903804000437000290a0840380b010007
  | 7, 0, 10 => 0x6e0a009038043ec0070005d0a4280240e010007000000280903804000406001410a4280240e010007000290a00903804001577000000a42817c0e010006000290a00902c040640070000f438280240e0100070012c0a009038040003f7000290a0b80240e00021700029678280240e0100070000003c280240e010416000290a009038041042170000f0a009038040001c7000290a00903804550007000290a00e02c04000167
  | 7, 0, 11 => 0x280240e33c040003f70000f0a00903804064007000290a0dd0380b010007000000a4280240e0104160000f0a009038040000c7000290a00903804780007000000a4460240e010606000280240e010001002b7000290a009038040001c7000000a40e010000ac436000290a00933c10010007000e90a4280240e010417000000a0092200e010006000000240e01000100436000000a009038000843f6000290a0aa0240e010007
  | 7, 0, 12 => 0x290a009038040000c7000290a0095880e010007000000a428038000842b6000000a4280dc0e0100060000f0a009038041f4007000000a00903800100216000290a00901000071247000290a00e02c043ec007000000a4281940e010006000294bc280240e0104170000f0a009038040003f70012c0a428038040002b7000290a0aa0240e0ec0070012c0a0090380400040700029024ab0380400043700029438280240e010007
  | 7, 0, 13 => 0xf0a00903804000407000290a00e548040002b7000290b8280240e010007000290a0093a00e010007000290a0090384a000217000290a009038f0010007000290a0092ac0e000217000290a00e33c040002b7000280240e33c0400040700029370280380b0100070002929828024040001c7000290240e34804000437000280240e010240003f700046184280240e010007000290a00903804064007000c70a009038040003f7
  | 7, 0, 14 => 0x290a0091f00e0100070002931c28038040002b7000290a078038040000c7000290a09f0240e010417000280240e01024000407000290a009038d2000217000290a00e02c040009b7000420a4280240e010007000c70a00903804000407000290a00903804000ef7000280240e02c040003f7000290a1e10240e010007000290a009038041f4007000000a4281ac0e010006000280240e010001803f70000f0a428038040002b7
  | 7, 0, 15 => 0x280240e02c04000407000000a40e02c04000436000290a0091fc04000167000290a00921004000167000290a0ee038040002b7000290a00e010001802b7000290a1e50240e0100070004d0a428024040001c70016e0a4280240e010007000280240e01000100607000290a0094c40e010417000290a009039e4010007000290a00903804105307000290a00903804001e37000290a00e010240002b7000290a0097880e010007
  | 7, 1, 0 => 0xf1b8280240e010007000290a00903804001727000290a00903804001e87000000000a0240e010005000290a009039e7010007000290240e0100010cd970012c0a4280380b010007000290a0b8024040001c7000290a00903810010007000000a009038040008e6000000a0860240e010006000290a108038040002b7000290a0810240e010007000290a00e02c040002b700029798280240e010007001020a428024040001c7
  | 7, 1, 1 => 0x1eb0a4280240e01000700029024ab1cc0e0100070000f0a4280380b010007000290a1880240e010007000000a409038670100060006e0a4280240e010007000000a428024790100060000f0a00903804000217000290a00e02ccf010007000290a1ea0240e010007000290a1e90240e010007000290a009038041052e7000290a00903804001757000000a4280380b000216000000a009010000703f6000290a009038040e8417
  | 7, 1, 2 => 0x1ac03c280240e010007000290a0090387f010417000290a0092100e010417000290a00903800084437000290a0090104a0001c7000290a0092ac040001c70000003c280240e010006000290a00903804000217000290a00e02c04090007000290a00903804000bd70002931c280380b010007000000a428010000702b6001ec0a4280240e010007000000a009010001001c6000290240e01000104437000290a05f024040001c7
  | 7, 1, 3 => 0x290a00903804058417000290a1080380b010007000294380903804128007000290a0090393e010007000290a00903804001277000290a00903800085b57000e90a4280240e010007000290a00903800104217000290a0f40240e000217000280240e33c5c0100070000037c280240e010006000290a00903804000237000290a00903804001097000290a00e011280002b7000290a00e02c04000607000290a0091580e000217
  | 7, 1, 4 => 0xa4280240e010000580c8000290a00903800085877000000a4280240e0ec006000290a00903804001bd7000000a4280240e05c006000294bc280240e0100070002934c28038040002b7000290a09f0240b010007000290a0092ac04064007001ac0a4280240e0100070002911809038040004370004d0a009038040003f7000290a0095fc0e010007000000a4280240e010006000290a009348040001c7000290a00e010000ac527
  | 7, 1, 5 => 0x282e00903804000407000000a42802484010166000000a42802c040001c6000290a056038040003a7000290a009038043ec417000290a009038190000c7000290240e0100010d9a70004d0a428038040002b700029118280240e000217000290a1460240e0100070004d0a00903804000407000000a4281e00e0100060000f0a09f0240e0100070013b0a4280240e010007000290a00e33c20010007000282e009038040003f7
  | 7, 1, 6 => 0xf0a4090387f010007001040a40903804000437000290240e0100010dde7000290a0094c40e010007000000a00e010000ac3f6000290a009038040013070014303c280240e010007000290a0aa0240e0103a7000290240e0100010d9f7000290a18c0240e01000700029370280240e010417000290a00903808010007000290a09f0240e010007000290a0b8038040002b7000290a18a0240e010007000290a00903800085a57
  | 7, 1, 7 => 0x290a009158040001c7000000a00e010001002b6000290a00903804001517000290a00901000070437000290a009038040003670004d1b8280240e010007001430a4280240e0100070002931c090387f010007000290a00e02c96010007000290a009039a8010417000290a00e02c040004e7000290a00e02c04188007000000a42802c04064006000280240e0104a0003f700028024ab038040003f70000f0a009038040003a7
  | 7, 1, 8 => 0x290a0ab038040002b7000294380903804000437000290a00903804105937000280240e0104a00040700028024ab03804000407000000a40903804104436000290a0090119c0001c7000000a49c0240e010006000290a009010001041c7000290a0f4024040001c7000290240e01000070437001040a4280240e000217000290a009038040003a7000290a009038040e80c7000000a00903804000ea6000292a80903804000437
  | 7, 1, 9 => 0xa4280240e010236000290a00e348040002b7000290a1ee0240e010007000290a009038000841c700000184280240e010006000290a0aa0240e0002170000f0a0092100e0100070012c0a4280240e01041700000354280240e010006000290a00902c040001670004d0a4280380b010007000297b4280240e010007000290a00903999010007000290a0b803804090007000290a009038041042b7000290a00e0104a0002b7
  | 7, 1, 10 => 0xf0a4280240e010417000280240e010000fcd47000001b8280240e3ec006000000a00e02c040003f6000290a0092100e010007000290a009038cf0104170002911828024040001c7000000a0091300e0100060000f0a00903804000167000290240e0100010c3f70000003c090380412800600029438280240e000217000290a0b80380b010007000000a4280240e104216000290240e01019000437000290240e01000030437
  | 7, 1, 11 => 0x290a00903804698007000290a0b80240e0900070002943c280240e010007000290a00903804090417001a40a4280240e0100070002931c280240e010417000290240e01000100437000290a0096880e010007000290a009038000843f7000290a00903804000167000290a009038040580c7000290a0092100e05c007000290a00903940010007000290a00903819000217000290a00903800030217000290a0095880e000217
  | 7, 1, 12 => 0x290a0090380b010417000290a00903804001f07000290a00e02c04128007000280240e0100010c3f7000290a0ab0380b0100070000f0a009038043ec007000290a0092ac0e0101d7000290a00903968010007000290a0aa038040003a7000297bc280240e010007000290a00903804180417000290a00903804050007000290a009038040014870000f0a0090940e010007000000a00e02c0400040603c290a009038040000c8
  | 7, 1, 13 => 0x290a00e3480b010007001040a428024040001c7000290a0097cc0e0100070002931c281ac0e01000700029444280240e010007000280240e010001043f70000f370280240e010007000290a0090940e010007000280240e010000fdf27000290a0093740e010007000290a0090396f010007000290a0092d40e0100070002802456038040003f7000290a009039f1010007000290a00903800100217000290a0094200e010417
  | 7, 1, 14 => 0x294f4280380b010007000290a00e010001042b7000290a0f4038040002b7000280240e01000100417000290a16b0380b010007000000a42817c040001c6000290a056038040002b700029370280240e0100070006e0a40903804000437000280245603804000407000292a8710240e010007000290a00e010000ac437000280240e01000100437001f40a4280240e0100070000a0a00903804000407000290a00903804001597
  | 7, 1, 15 => 0x6e0a4280240e000217000290a009038040009b7000290a009039a80100070000003c09038040004360002943828024040001c7000290240e01000084437000000a428024041041c6000460a009038040003f7000290a1f50240e010007000290a009038040006c7000290a00903800085717000290a00903804001cc700029118280240e0500070000f0a009038040008e7000290a00903804000907000290a0aa024040001c7
  | 7, 2, 0 => 0x460a00903804000407000290a009010190001c7000290a009010000301c7000290a0093100e010007000000a4280246a010006000000a40a0240e010006001f60a4280240e010007000290240e33c6701000700029494280240e0100070000f4b0280240e010007000290a009038040008e70000003cf40240e010006000290a00901000071ce7000290a1880240e0002170000003c091580e0100060000f0a009038040002b7
  | 7, 2, 1 => 0x28024841300e0100070002931c280240b0100070000f0a009038cf0100070012c0a4280240e010007000000a00903804000d46001cb0a4280240e010007000290a0093c0040001c7000290a009010000703f7000290a009038040002b7001230a428038040002b70000003c280240e000216000000a00903804000076000290a00903804001937000000a42827c0b0100060002911828038040002b7000000a40903804000436
  | 7, 2, 2 => 0x290a009038cf0100c7001040a009038040003f70000f31c280240e010007000290a1081580e0100070000013428024d2010006000290a0560380b010007000290a009010001001c70012c0a0094200e010007000290a00e02c040004370002970c280240e0100070000003c460240e010006001f70a4280240e010007000000a4280240e000216000000a00903804000d96000290a00901000070ef7000290a009038a0010007
  | 7, 2, 3 => 0x8503c280240e010007000000a4282a80e0103a6000e90a009038040004170002927c0903804000437000290a009038040012670004d0a4281940e01000700000390280240e010006000000a50e0240e12800600000028280240e0100060000f0a4280240e010007000290a00903952010007000290a00e02c04000417000290a0f40380b0100070004d0a4280240e0104170000f0a00903804090007000290a009038cf010007
  | 7, 2, 4 => 0x850a4280240e010007000290a0093b80e0100070010e0a009038040003f7000290a0ab1640e010007000000a009038041043f6001040a428038040002b7000280240e010000703f7001040a00903804000407000290a009010000717270000f0a0094200e010007000290a00903804090007000000a428024ab0640060000f0a0090380b0100070002931c280240e010007000282a809038040003f7000290a0b80240e010417
  | 7, 2, 5 => 0x290a00903804001cd7000290240e010000e8437000290a00e010000702b7000280240e010190003f7000280240e010000303f7000280240e010001001c7000290a00903804000977000290a0aa038040002b70006e0a428024040001c7000282a80903804000407000290a0090380b010007000297e0280240e010007000290a0090380474400700029118280380b010007000290a00903879010007000290a09f0240e000217
  | 7, 2, 6 => 0x297e4280240e010007000000a4091cc0e010006000290a00901000070de7000420a00903804064007000290a009038041284170000003c28024040001c6000290a0092ac0e010417000290a009010000841c7000000a42802c0400016600028024ab2200e010007000282a8940240e0100070002943828038040002b7000000a428038041042b60010e0a00903804000407000291182802408010007000000a00903804100416
  | 7, 2, 7 => 0x290248403804000437000290a009038040014c7000282e0860240e010007000000a428024040001c6000290a00e010000ac3f7000290a009038d2010417001fb0a4280240e010007000280240e010000fde37000290a1fa0240e0100070000f0a00903847010007000290a00e010190002b7000000a4710240e010006000290a00e010000302b7000280240e01019000407000290a009038000e8217000280240e010001000c7
  | 7, 2, 8 => 0x290a00903804188007000290a0097f00e010007000290a00903820010007000000a4282e00e09000600029298280240e010007000290240e01000058437000280240e010000fde87000290a00e010001002b70004d0a4280240b010007000290a1940240e010417000290a009038044a0007000290a00903804000497000290a0090380400124700000430280240e010006000290a00903847010007001040a4280380b010007
  | 7, 2, 9 => 0xd50a4280240e01000700029438280380b0100070002934c280240e010007000000a4280380b0104160000f134280240e010007000290a0092100e010167000290a00e02c040001c7000297f4280240e010007000290a0090387f000217000290a0b81580e010007000290a0aa0380b010007000290a0092100e000217000290a0093c80e010007000290a009038040004e7000290a009038040005270000003c280940e010006
  | 7, 2, 10 => 0x290a00e02c040000c7000290a0ff0240e010007000290a009038040001d70004d0a4280240e0100070000f0a40903804128007000290a00e010000ad8670000f0a0b80240e010007000290a009038fc010007000290a009039a6000217000003a4280240e010416000000a4280940e010006000290a09f024040001c700000174280240e010006000290a00903800058217000290a009038f80100070006e0a009038040003f7
  | 7, 2, 11 => 0x280240e010000fd097000290a0b80240e0100070004d0a0094200e010007000290a00903804105a77000290a009038cf0000c7000290a1050240e0100070006e0a428038040002b7000290a1ff0240e0100070006e0a00903804000407000290a009039fe010007000290a00e02c040003f7001020a4280240e010007000290240e010fb000437000280240e010000843f7000290a00e02c0406400700000410280240e010406
  | 7, 2, 12 => 0x290a009038fb000217000280240e01000100217000290a0f40240e010417000000a009038040003f6000290a009010000e81c7000290240e0100010c907000290a00903804001b27000000a4280240e050006000290a0091580e010417000290a009038040010b700029804280240e010007000290a0098000e01000700029370091580e010007000000a42802410010006000290a00903804104437000293700903804000437
  | 7, 2, 13 => 0xa00903804000406000290a05f0240e010007000290a00e010000ad277000290a0094540e010007000000a4283100e01000600000108280240e0100060a4280245603804064008000290a00903804000ac70000f0a0092ac0e01000700029370280240e000217000290a009038240000c7000290a00e02c040004070000003c28038040002b6000290a00903804002027000290a00e010000842b7000290a0091640e010007
  | 7, 2, 14 => 0x290a0090380480c007000290a0091940e0100070002827c09038040003f700029494280240e000217000000a40912c0e0100060012c0a40903804000437000290a0091fc040001c7000290a009210040001c7000000a0940240e010006000290a0092ac0e010007000000a4c70a00b01000600029118280240e0104170000f0a009038d2010007000290240e010000ac437000290a00903804001187000000a428038040002b6
  | 7, 2, 15 => 0x29810280240e010007000290a009038000842b7000290a00903804000487000290a0090dc0e010007000290a009010000581c7000290a009038040011b70006e0a4280380b01000700029118280dc0e010007000000a40903800084436000285180903804000407000004b0284200e010006000000240e0100010cd96
  | 8, 0, 0 => 0x1b8290a00903804001c290a009038040004070a4280240e010000fdc290a009038040640070a4280240e01000031c29438280240e010007000290a009038041058290a009038040001c70a4282a80903804001d040a4280240e0100070a4460a00903804001c290a009038040004170a4283d00903804001c290a0091580e0100070a4280240e0100010dc000a4280380b010006
  | 8, 0, 1 => 0x3c290a00903804001c290a009038cf010007000290a0090380008592c0a4280240e0100070a4280240e010000adc000a409038040004360a4dc0a00903804001c290a009038043ec0070a4280240e01000059c290a0090387f0100070a4280248403804001c290a009038040003a70a42827c0903804001c000a4280240e0100060000f0a009038040018290a00903804000217
  | 8, 0, 2 => 0xa4280240e34804001c290a009038041280070a428024ab03804001c000a428038040002b6000280240e010001018000a009038040003f60a4282e00903804001c4d0a4280240e010007000290a009010000718290a0094200e0100070a4280240e02c04001c290a009038040006070a4280240e01024001c2931c280240e010007
  | 9, 0, 0 => 0xa4280240e010006
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 34
  | 4 => 54
  | 5 => 64
  | 6 => 74
  | 7 => 84
  | 8 => 74
  | 9 => 64
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 256 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 10 0) :: stateWires n (ids >>> 10)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xcd0da19a0000000000000000000000000000000000000000000000000000000c00e21801f180000000000000000000000000000000000000000000000000000000f24001fff0000000000000000000000000000000000000000000000000000332d246658f700000000000000000000000000000000000000000000000000000cd0da19a7080000000000000000000000000000000000000000000000000000c000018000000000000000000000000000000000000000000000000000000000332c2066581000000000000000000000000000000000000000000000000000000cd0da19a7ef
  | 0, 1 => 0xffffffffe0000000000000000000000000000000000000000000000000000000c3ce39879f1800000000000000000000000000000000000000000000000000003c00c07807e000000000000000000000000000000000000000000000000000000000000000e70000000000000000000000000000000000000000000000000000c00e01801f000000000000000000000000000000000000000000000000000000fff0dbffe0000000000000000000000000000000000000000000000000000000fc0fc1f81fe00000000000000000000000000000000000000000000000000000c3c019878708
  | 0, 2 => 0x30c200618f7000000000000000000000000000000000000000000000000000000c0180187080000000000000000000000000000000000000000000000000000fc00c1f8000000000000000000000000000000000000000000000000000000003320006640e70000000000000000000000000000000000000000000000000000f32f25e65fff000000000000000000000000000000000000000000000000000033200066400000000000000000000000000000000000000000000000000000000cd0da19a0e7000000000000000000000000000000000000000000000000000003cc38079f18
  | 0, 3 => 0xc0c0198187080000000000000000000000000000000000000000000000000000fff019ffe000000000000000000000000000000000000000000000000000000000c0180187ef00000000000000000000000000000000000000000000000000003c31c67860e70000000000000000000000000000000000000000000000000000fc30c3f86000000000000000000000000000000000000000000000000000000003c0180787080000000000000000000000000000000000000000000000000000030c200618100000000000000000000000000000000000000000000000000000c00e01801f00
  | 0, 4 => 0xc00001f000000000000000000000000000000000000000000000000000000fc00c1f800000000000000000000000000000000000000000000000000000000fc0fc1f800000000000000000000000000000000000000000000000000000000300d006018e000000000000000000000000000000000000000000000000000000c00c01807e700000000000000000000000000000000000000000000000000000300000600e70000000000000000000000000000000000000000000000000000ccd2db99a70800000000000000000000000000000000000000000000000000003c0dc0781fe0
  | 0, 5 => 0xf3e019e7c0000000000000000000000000000000000000000000000000000000fff019ffe7080000000000000000000000000000000000000000000000000000c000018007000000000000000000000000000000000000000000000000000000fffefbffff18000000000000000000000000000000000000000000000000000003f03e07e01f0000000000000000000000000000000000000000000000000000c3cc398798100000000000000000000000000000000000000000000000000000fffffe0000000000000000000000000000000000000000000000000000000000fff001ffe000
  | 0, 6 => 0xfc00c1f807e000000000000000000000000000000000000000000000000000000cd01819a7080000000000000000000000000000000000000000000000000000cfd0db9fa00000000000000000000000000000000000000000000000000000003000006000e70000000000000000000000000000000000000000000000000000ccdfff99bf180000000000000000000000000000000000000000000000000000c3c0198780000000000000000000000000000000000000000000000000000000fff0dbffe00000000000000000000000000000000000000000000000000000000cd0da19a000
  | 0, 7 => 0x1ffffff0000000000000000000000000000000000000000000000000000c00e018000000000000000000000000000000000000000000000000000000000332d246658100000000000000000000000000000000000000000000000000000fff0c1ffe0000000000000000000000000000000000000000000000000000000300d006018e700000000000000000000000000000000000000000000000000000c00c01807e000000000000000000000000000000000000000000000000000003ff0da7fe00000000000000000000000000000000000000000000000000000003c3fe67878f7
  | 0, 8 => 0xc3ce398780000000000000000000000000000000000000000000000000000000fff0dbffe7ef0000000000000000000000000000000000000000000000000000c3f23f87e01f0000000000000000000000000000000000000000000000000000c00e21801f100000000000000000000000000000000000000000000000000000000ffe001fff0000000000000000000000000000000000000000000000000000fffffe0618100000000000000000000000000000000000000000000000000000f32f25e6581000000000000000000000000000000000000000000000000000000cd0da000000
  | 0, 9 => 0xfff039ffe01800000000000000000000000000000000000000000000000000003ff1fe7fe0ff0000000000000000000000000000000000000000000000000000ffffff879f180000000000000000000000000000000000000000000000000000cfdefa0000000000000000000000000000000000000000000000000000000000cfd0019fa000000000000000000000000000000000000000000000000000000033200066400000000000000000000000000000000000000000000000000000000cd00019a0e70000000000000000000000000000000000000000000000000000000f24001810
  | 0, 10 => 0xcf1ee39e38f70000000000000000000000000000000000000000000000000000fc0001f800000000000000000000000000000000000000000000000000000000cc00c19807e000000000000000000000000000000000000000000000000000000000000007e70000000000000000000000000000000000000000000000000000fffffe078018000000000000000000000000000000000000000000000000000003c03807801800000000000000000000000000000000000000000000000000003322da66470800000000000000000000000000000000000000000000000000000f1ce21e3810
  | 0, 11 => 0xfc3fc7f87fe700000000000000000000000000000000000000000000000000000fdcfa0618100000000000000000000000000000000000000000000000000000fffffe19a00000000000000000000000000000000000000000000000000000003ffdfe0000000000000000000000000000000000000000000000000000000000fff0dbe7c0000000000000000000000000000000000000000000000000000000fc003ff8001f0000000000000000000000000000000000000000000000000000f00f01e01fe00000000000000000000000000000000000000000000000000000fc3fc7f86000
  | 0, 12 => 0x3ff0007fe0000000000000000000000000000000000000000000000000000000fc02c1f807000000000000000000000000000000000000000000000000000000fc0fc1801f000000000000000000000000000000000000000000000000000000fc0001f807000000000000000000000000000000000000000000000000000000ffffffffff180000000000000000000000000000000000000000000000000000000c000018000000000000000000000000000000000000000000000000000000fff0da00000000000000000000000000000000000000000000000000000000000cd00019a000
  | 0, 13 => 0xfff001ffe0e70000000000000000000000000000000000000000000000000000fffffe6658f70000000000000000000000000000000000000000000000000000332d240618100000000000000000000000000000000000000000000000000000fcf3dff9e7ef0000000000000000000000000000000000000000000000000000fc0e01f81f000000000000000000000000000000000000000000000000000000c30e21861f100000000000000000000000000000000000000000000000000000fc0fc00000000000000000000000000000000000000000000000000000000000fc0001f80000
  | 0, 14 => 0xff3fe7fe78100000000000000000000000000000000000000000000000000000c3ce387860e70000000000000000000000000000000000000000000000000000030c20061f100000000000000000000000000000000000000000000000000000c3ce398787080000000000000000000000000000000000000000000000000000f3e001e7c000000000000000000000000000000000000000000000000000000030dd1a61b8e80000000000000000000000000000000000000000000000000000fcd001f9a0000000000000000000000000000000000000000000000000000000000c00001f00
  | 0, 15 => 0xc3c0018780000000000000000000000000000000000000000000000000000000fffffe0000000000000000000000000000000000000000000000000000000000332d246640000000000000000000000000000000000000000000000000000000cfd0db9fa7ef0000000000000000000000000000000000000000000000000000fc3fc60000000000000000000000000000000000000000000000000000000000fc3001f860000000000000000000000000000000000000000000000000000000c0ce19819f080000000000000000000000000000000000000000000000000000fc0fc1f81fe7
  | 1, 0 => 0xfffffe6658100000000000000000000000000000000000000000000000000000ff2fe40000000000000000000000000000000000000000000000000000000000ffffffffff180000000000000000000000000000000000000000000000000000cfdefb9fbfff0000000000000000000000000000000000000000000000000000c00e01801fe7000000000000000000000000000000000000000000000000000030e11c61c7080000000000000000000000000000000000000000000000000000fcd0dbf9a7ef0000000000000000000000000000000000000000000000000000cc0ec1801f00
  | 1, 1 => 0x1f9e7ef0000000000000000000000000000000000000000000000000000000000001fff0000000000000000000000000000000000000000000000000000000c000018e70000000000000000000000000000000000000000000000000000f3ef3de7c0000000000000000000000000000000000000000000000000000000fc33c7f860e70000000000000000000000000000000000000000000000000000ffffff87981000000000000000000000000000000000000000000000000000000cdf2419b8100000000000000000000000000000000000000000000000000000f3ef3c000000
  | 1, 2 => 0xff3fe7fe78f70000000000000000000000000000000000000000000000000000c000018000000000000000000000000000000000000000000000000000000000ff2fe5fe40000000000000000000000000000000000000000000000000000000fcdfda0000000000000000000000000000000000000000000000000000000000fff1dfffe00000000000000000000000000000000000000000000000000000003fc1f87f80f80000000000000000000000000000000000000000000000000000300d00601fe00000000000000000000000000000000000000000000000000000000e38001f18
  | 1, 3 => 0xffcff9ff9ff800000000000000000000000000000000000000000000000000000cd0dbe658100000000000000000000000000000000000000000000000000000fff0dbfe40000000000000000000000000000000000000000000000000000000ff2001fe400000000000000000000000000000000000000000000000000000000000000007000000000000000000000000000000000000000000000000000000fff000001fff0000000000000000000000000000000000000000000000000000332d246640e700000000000000000000000000000000000000000000000000000c0cc0181fe0
  | 1, 4 => 0xfff2dbffe0000000000000000000000000000000000000000000000000000000fff1c7ffe0e7000000000000000000000000000000000000000000000000000003ff3e07f81f0000000000000000000000000000000000000000000000000000fcd0dbf9a0000000000000000000000000000000000000000000000000000000fc0fc1f800000000000000000000000000000000000000000000000000000000c3c1c78780e70000000000000000000000000000000000000000000000000000cf22e59e471700000000000000000000000000000000000000000000000000003ff0da7fe7ef
  | 1, 5 => 0xc002018000e700000000000000000000000000000000000000000000000000000cd0da0000000000000000000000000000000000000000000000000000000000cff2ff9fe7180000000000000000000000000000000000000000000000000000cff2ff9fe71f0000000000000000000000000000000000000000000000000000f3ef3de7dfff0000000000000000000000000000000000000000000000000000fcdfdbf9bfef0000000000000000000000000000000000000000000000000000c03e07807f070000000000000000000000000000000000000000000000000000fc0fe5f81fff
  | 1, 6 => 0xc018000000000000000000000000000000000000000000000000000000000003f01a07e0000000000000000000000000000000000000000000000000000000cfdefb879f18000000000000000000000000000000000000000000000000000000cc18019f08000000000000000000000000000000000000000000000000000003ff3e07ffff0000000000000000000000000000000000000000000000000000fffffffff8100000000000000000000000000000000000000000000000000000fc0fc007e01f0000000000000000000000000000000000000000000000000000f0df1be1b80f
  | 1, 7 => 0xc3ce3987981000000000000000000000000000000000000000000000000000003c0dc0781fe70000000000000000000000000000000000000000000000000000f3ff3fe7f81f00000000000000000000000000000000000000000000000000000f20e41e47f00000000000000000000000000000000000000000000000000000ffffe5ffe0000000000000000000000000000000000000000000000000000000f0e31de1c7ef00000000000000000000000000000000000000000000000000000c00c00000000000000000000000000000000000000000000000000000000000ff2fe5fe5ff7
  | 1, 8 => 0xfffe39ffff180000000000000000000000000000000000000000000000000000332d2599a7080000000000000000000000000000000000000000000000000000c00e01801f180000000000000000000000000000000000000000000000000000cc0ec1981fe000000000000000000000000000000000000000000000000000003ffdfe7fff180000000000000000000000000000000000000000000000000000fcf3dff9e7080000000000000000000000000000000000000000000000000000fff0ffffe0000000000000000000000000000000000000000000000000000000fc0ec1f81f00
  | 1, 9 => 0x3ffdfe7fffff00000000000000000000000000000000000000000000000000003ff1fe7fe0ff0000000000000000000000000000000000000000000000000000fffdfffff8f70000000000000000000000000000000000000000000000000000fc0dc1f818e000000000000000000000000000000000000000000000000000003ffdfe7fe0000000000000000000000000000000000000000000000000000000f3ff3fe7f8180000000000000000000000000000000000000000000000000000ff20c1fe40000000000000000000000000000000000000000000000000000000fff001ffe000
  | 1, 10 => 0x332d246658f70000000000000000000000000000000000000000000000000000f00e01e01f000000000000000000000000000000000000000000000000000000fffffff80000000000000000000000000000000000000000000000000000000000000019a7ef0000000000000000000000000000000000000000000000000000fff03fffe01f0000000000000000000000000000000000000000000000000000c3ce380000000000000000000000000000000000000000000000000000000000cfdefb9fa0000000000000000000000000000000000000000000000000000000ffffdbffffe0
  | 1, 11 => 0xfff001ffffff00000000000000000000000000000000000000000000000000003c30007860000000000000000000000000000000000000000000000000000000f32f25e65ff70000000000000000000000000000000000000000000000000000ffffc1ffffe000000000000000000000000000000000000000000000000000000cc0d81987ef0000000000000000000000000000000000000000000000000000fc0fc1f81fff0000000000000000000000000000000000000000000000000000000ffe0000000000000000000000000000000000000000000000000000000000000fe4001ff7
  | 1, 12 => 0xfff01bffe0080000000000000000000000000000000000000000000000000000fffffe665810000000000000000000000000000000000000000000000000000003f03e0780180000000000000000000000000000000000000000000000000000fffffe6640000000000000000000000000000000000000000000000000000000c3ce39861f100000000000000000000000000000000000000000000000000000fff1c7ffe0000000000000000000000000000000000000000000000000000000332d006658e7000000000000000000000000000000000000000000000000000003f01a07e00f
  | 1, 13 => 0x3021046040e70000000000000000000000000000000000000000000000000000c3fe3f87ff1f0000000000000000000000000000000000000000000000000000f00f01e01f00000000000000000000000000000000000000000000000000000033f13e67e01f0000000000000000000000000000000000000000000000000000c3ce19879f080000000000000000000000000000000000000000000000000000f32f25ffffff0000000000000000000000000000000000000000000000000000ffffffe658100000000000000000000000000000000000000000000000000000c3ce39879fff
  | 1, 14 => 0xf32001e640000000000000000000000000000000000000000000000000000000fff03fffe0000000000000000000000000000000000000000000000000000000ffffff8618100000000000000000000000000000000000000000000000000000fff0000000000000000000000000000000000000000000000000000000000000000001fe5ff70000000000000000000000000000000000000000000000000000cfde399fbf180000000000000000000000000000000000000000000000000000fffdffffe00000000000000000000000000000000000000000000000000000003f3de67e78f7
  | 1, 15 => 0xff0fe1fe1ff000000000000000000000000000000000000000000000000000000000019fbfff0000000000000000000000000000000000000000000000000000fc0dc1f81fe00000000000000000000000000000000000000000000000000000c3ce380618100000000000000000000000000000000000000000000000000000332d240000000000000000000000000000000000000000000000000000000000fc0fc0781fe00000000000000000000000000000000000000000000000000000ffff3dffe0000000000000000000000000000000000000000000000000000000c3cc21879810
  | 2, 0 => 0xfffffffff8100000000000000000000000000000000000000000000000000000fc2fc5f85fe70000000000000000000000000000000000000000000000000000ffce39ff9f180000000000000000000000000000000000000000000000000000fffffe19a7ef0000000000000000000000000000000000000000000000000000ffffff8000000000000000000000000000000000000000000000000000000000fffffe7860e70000000000000000000000000000000000000000000000000000f32f240000000000000000000000000000000000000000000000000000000000fc0ec1f81fe0
  | 2, 1 => 0xfff0da19a7ef0000000000000000000000000000000000000000000000000000fffd25fff8f70000000000000000000000000000000000000000000000000000fc0fc7f81fe70000000000000000000000000000000000000000000000000000ffffff87800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f00f01801f000000000000000000000000000000000000000000000000000000000001879f180000000000000000000000000000000000000000000000000000fc0fc0000000
  | 2, 2 => 0xff0fe0000000000000000000000000000000000000000000000000000000000000fda001fef0000000000000000000000000000000000000000000000000000f3ee39e7df180000000000000000000000000000000000000000000000000000fc0fc1f81fe00000000000000000000000000000000000000000000000000000c3ce39819f080000000000000000000000000000000000000000000000000000ccd00199a0000000000000000000000000000000000000000000000000000000ffffc1ffe0000000000000000000000000000000000000000000000000000000330d206618f7
  | 2, 3 => 0xfffffe06401000000000000000000000000000000000000000000000000000000cd0da18000000000000000000000000000000000000000000000000000000003cf1de0000000000000000000000000000000000000000000000000000000000ccd2db99a70800000000000000000000000000000000000000000000000000000cc0d81987e80000000000000000000000000000000000000000000000000000fc3fc7f81fe000000000000000000000000000000000000000000000000000000000da00000000000000000000000000000000000000000000000000000000000cd0da018708
  | 2, 4 => 0xd01a01a00f00000000000000000000000000000000000000000000000000000320240640100000000000000000000000000000000000000000000000000000fff2dbffe70800000000000000000000000000000000000000000000000000003c01c07800e00000000000000000000000000000000000000000000000000000fffffe07e01f000000000000000000000000000000000000000000000000000003f03e00000000000000000000000000000000000000000000000000000000000cd0da19a7ef0000000000000000000000000000000000000000000000000000fc0fe5f81ff7
  | 2, 5 => 0xffff25fff8100000000000000000000000000000000000000000000000000000f32001e640000000000000000000000000000000000000000000000000000000c3fe3987ff180000000000000000000000000000000000000000000000000000fffffff81fe000000000000000000000000000000000000000000000000000000cd01819a7ef0000000000000000000000000000000000000000000000000000fffffe07e0000000000000000000000000000000000000000000000000000000fffe39879f1800000000000000000000000000000000000000000000000000000ff0fe1fe7ff
  | 2, 6 => 0xc3ce39879f180000000000000000000000000000000000000000000000000000c3ee3d87df180000000000000000000000000000000000000000000000000000fc1fc3f83fe00000000000000000000000000000000000000000000000000000f32f25e6581000000000000000000000000000000000000000000000000000000cd0da19a7ef0000000000000000000000000000000000000000000000000000000dfe001fff0000000000000000000000000000000000000000000000000000f3ef3de7df180000000000000000000000000000000000000000000000000000c30e21861810
  | 2, 7 => 0xccd2da00000000000000000000000000000000000000000000000000000000003f2de47e5ff70000000000000000000000000000000000000000000000000000fffe01ffff000000000000000000000000000000000000000000000000000000ffffdbffe0000000000000000000000000000000000000000000000000000000ffffff801f000000000000000000000000000000000000000000000000000000c00e0000000000000000000000000000000000000000000000000000000000003ff0da6640000000000000000000000000000000000000000000000000000000cfcef99f9ff8
  | 2, 8 => 0xfc0e01801f000000000000000000000000000000000000000000000000000000fcdfdbf81fe0000000000000000000000000000000000000000000000000000003f03e07ffff0000000000000000000000000000000000000000000000000000fffffe1820000000000000000000000000000000000000000000000000000000fffffffff8f70000000000000000000000000000000000000000000000000000fffc21fff8100000000000000000000000000000000000000000000000000000ffffffffffe0000000000000000000000000000000000000000000000000000033ed3c67dfff
  | 2, 9 => 0x3f03e07e0000000000000000000000000000000000000000000000000000000fff201ffe000000000000000000000000000000000000000000000000000000000000007e01f000000000000000000000000000000000000000000000000000000003e00001f0000000000000000000000000000000000000000000000000000fc1fc3f83fe70000000000000000000000000000000000000000000000000000c3cf3d879f180000000000000000000000000000000000000000000000000000000efa001fff00000000000000000000000000000000000000000000000000000c10c2182000
  | 2, 10 => 0x1c60000e70000000000000000000000000000000000000000000000000000c3ce21879f10000000000000000000000000000000000000000000000000000003f03e7fe0ff0000000000000000000000000000000000000000000000000000330d206618f000000000000000000000000000000000000000000000000000003c30c27860e7000000000000000000000000000000000000000000000000000033fd3e67f8ff00000000000000000000000000000000000000000000000000000320240640170000000000000000000000000000000000000000000000000000ccdeda000000
  | 2, 11 => 0x3cf1de79e0ef00000000000000000000000000000000000000000000000000000000000007ef0000000000000000000000000000000000000000000000000000fc0fc1f807e00000000000000000000000000000000000000000000000000000c3ce38079f180000000000000000000000000000000000000000000000000000fffffe01a0080000000000000000000000000000000000000000000000000000fff0c3ffe00000000000000000000000000000000000000000000000000000000000007860e70000000000000000000000000000000000000000000000000000fc0fc1f818e0
  | 2, 12 => 0xfffefbffe0000000000000000000000000000000000000000000000000000000ffffffe640000000000000000000000000000000000000000000000000000000fc0fc18000000000000000000000000000000000000000000000000000000000fc0fc1f81f0000000000000000000000000000000000000000000000000000000cd0da0187ef0000000000000000000000000000000000000000000000000000cfdefb9fbf180000000000000000000000000000000000000000000000000000fffffe7860000000000000000000000000000000000000000000000000000000fc0fc1f81fe0
  | 2, 13 => 0x3ffdfe6658f70000000000000000000000000000000000000000000000000000fffffe0187080000000000000000000000000000000000000000000000000000000001e7dfff0000000000000000000000000000000000000000000000000000ccd2db99a7080000000000000000000000000000000000000000000000000000ccdedb99bfef0000000000000000000000000000000000000000000000000000fc0fc1f81f0000000000000000000000000000000000000000000000000000003cddda79bfef00000000000000000000000000000000000000000000000000000fdcfa1fbfff
  | 2, 14 => 0xfffffe0018000000000000000000000000000000000000000000000000000000000f3c001fff00000000000000000000000000000000000000000000000000000030060060070000000000000000000000000000000000000000000000000000ccd0db99a70800000000000000000000000000000000000000000000000000000cd0c019a7e000000000000000000000000000000000000000000000000000000c10c21820e70000000000000000000000000000000000000000000000000000ccd00199a0000000000000000000000000000000000000000000000000000000fc2fc5f85fe0
  | 2, 15 => 0xf3ef3d879f18000000000000000000000000000000000000000000000000000003f03e07e0ff0000000000000000000000000000000000000000000000000000fc0fc1f81fe00000000000000000000000000000000000000000000000000000fffffe001810000000000000000000000000000000000000000000000000000003d03a07a01f0000000000000000000000000000000000000000000000000000fc0fc1981fe00000000000000000000000000000000000000000000000000000fcd0dbf8000000000000000000000000000000000000000000000000000000000cdffe001fff
  | 3, 0 => 0xcc02c1980700000000000000000000000000000000000000000000000000000003f00007e000000000000000000000000000000000000000000000000000000003f03e07e01f0000000000000000000000000000000000000000000000000000000001ffe7ef0000000000000000000000000000000000000000000000000000c3cc39879f1800000000000000000000000000000000000000000000000000003c21c47840e7000000000000000000000000000000000000000000000000000003f03e07e0180000000000000000000000000000000000000000000000000000c3fe3f879f18
  | 3, 1 => 0xfc0f01f81fe00000000000000000000000000000000000000000000000000000332d240618f70000000000000000000000000000000000000000000000000000000001e658100000000000000000000000000000000000000000000000000000ffcff9879f18000000000000000000000000000000000000000000000000000003f1fe07e0ff0000000000000000000000000000000000000000000000000000fccfd9f99fe80000000000000000000000000000000000000000000000000000cc0ec1981f000000000000000000000000000000000000000000000000000000fcdfdbf9bfe8
  | 3, 2 => 0xffffff80000000000000000000000000000000000000000000000000000000000ff0fe1fe01f0000000000000000000000000000000000000000000000000000fff025ffe0100000000000000000000000000000000000000000000000000000ff2fe5fe5ff00000000000000000000000000000000000000000000000000000f00f01e018000000000000000000000000000000000000000000000000000000ffffffe018000000000000000000000000000000000000000000000000000000fcdfdbf9a00000000000000000000000000000000000000000000000000000000cd00019a7ef
  | 3, 3 => 0xfc0001fe00000000000000000000000000000000000000000000000000000fff0c1ffe7e00000000000000000000000000000000000000000000000000000fffffe60400000000000000000000000000000000000000000000000000000003cf1de79e7ef0000000000000000000000000000000000000000000000000000f32f25e658100000000000000000000000000000000000000000000000000000000d240018f70000000000000000000000000000000000000000000000000000c3ce380187080000000000000000000000000000000000000000000000000000cfd0db878000
  | 3, 4 => 0x332d246658100000000000000000000000000000000000000000000000000000ccd2db99a7ef00000000000000000000000000000000000000000000000000000cd0da19a7080000000000000000000000000000000000000000000000000000ffffffff9ff80000000000000000000000000000000000000000000000000000fff105ffe0000000000000000000000000000000000000000000000000000000f3cf39e79ff800000000000000000000000000000000000000000000000000000cd0c019a7e7000000000000000000000000000000000000000000000000000003f03807e018
  | 3, 5 => 0x332d246018e70000000000000000000000000000000000000000000000000000332f246658f70000000000000000000000000000000000000000000000000000000000787fff0000000000000000000000000000000000000000000000000000ffffffffe7ef0000000000000000000000000000000000000000000000000000fc3fc1f87fe00000000000000000000000000000000000000000000000000000332c206658f7000000000000000000000000000000000000000000000000000000000007ffff0000000000000000000000000000000000000000000000000000f32f25e658f7
  | 3, 6 => 0xcd0da0000000000000000000000000000000000000000000000000000000000fc0e01f800000000000000000000000000000000000000000000000000000000c0c2198187080000000000000000000000000000000000000000000000000000fc0fc1f87fe70000000000000000000000000000000000000000000000000000c00e01801fe0000000000000000000000000000000000000000000000000000000d01a01a0080000000000000000000000000000000000000000000000000000000001e65fff000000000000000000000000000000000000000000000000000003e03c07c01f
  | 3, 7 => 0xc3de3b87bf18000000000000000000000000000000000000000000000000000000000199bfff00000000000000000000000000000000000000000000000000000002da0007080000000000000000000000000000000000000000000000000000fc0fc1e01fe00000000000000000000000000000000000000000000000000000fff2dbffe00000000000000000000000000000000000000000000000000000000cd0da1807e70000000000000000000000000000000000000000000000000000ffffff99a0000000000000000000000000000000000000000000000000000000332d246658f7
  | 3, 8 => 0xfc0fe5f81ff000000000000000000000000000000000000000000000000000003f31e67e60f70000000000000000000000000000000000000000000000000000c3ce39879f180000000000000000000000000000000000000000000000000000f32f240000000000000000000000000000000000000000000000000000000000fffff9fffff800000000000000000000000000000000000000000000000000003c11c27820e70000000000000000000000000000000000000000000000000000fff001ffe7ef0000000000000000000000000000000000000000000000000000cc0e01981f00
  | 3, 9 => 0x30210460400000000000000000000000000000000000000000000000000000003c31c6000000000000000000000000000000000000000000000000000000000000000199a7080000000000000000000000000000000000000000000000000000c002018000000000000000000000000000000000000000000000000000000000ffffff99a7080000000000000000000000000000000000000000000000000000ccd2da0000000000000000000000000000000000000000000000000000000000000001f9bfef00000000000000000000000000000000000000000000000000000cd0da018000
  | 3, 10 => 0xcd0da0000e70000000000000000000000000000000000000000000000000000f3ef3c6658f70000000000000000000000000000000000000000000000000000cfdefa19a7ef0000000000000000000000000000000000000000000000000000ffffff9fbfff0000000000000000000000000000000000000000000000000000332d006658e000000000000000000000000000000000000000000000000000003c31c67860e70000000000000000000000000000000000000000000000000000332c2066581000000000000000000000000000000000000000000000000000000000007fffff
  | 3, 11 => 0xfcdfda19a7ef00000000000000000000000000000000000000000000000000000000da0007ef0000000000000000000000000000000000000000000000000000ff2fe46658f70000000000000000000000000000000000000000000000000000fffffe6018e00000000000000000000000000000000000000000000000000000ff2fc1fe5fe00000000000000000000000000000000000000000000000000000fffefbffffff0000000000000000000000000000000000000000000000000000ffffc1f81fe00000000000000000000000000000000000000000000000000000ffffffffffff
  | 3, 12 => 0xc3ce01879f000000000000000000000000000000000000000000000000000000ffffdbffffef0000000000000000000000000000000000000000000000000000ffffffffffff00000000000000000000000000000000000000000000000000003ffdfe19a7ef0000000000000000000000000000000000000000000000000000000001f81fe00000000000000000000000000000000000000000000000000000f3ed25e7d8f70000000000000000000000000000000000000000000000000000ff2fe5f81fe00000000000000000000000000000000000000000000000000000332d246018e0
  | 3, 13 => 0xfffd25ffe0000000000000000000000000000000000000000000000000000000ffcff9f81fe00000000000000000000000000000000000000000000000000000fffd01fff8e00000000000000000000000000000000000000000000000000000fffffe7fffff0000000000000000000000000000000000000000000000000000fffffe0000e70000000000000000000000000000000000000000000000000000ffcfc1ff9fe00000000000000000000000000000000000000000000000000000ffdffbffbfff00000000000000000000000000000000000000000000000000000000006658f7
  | 3, 14 => 0xffffffe7dfff0000000000000000000000000000000000000000000000000000fffffff9bfef0000000000000000000000000000000000000000000000000000ffeffdffdfff0000000000000000000000000000000000000000000000000000fffffe1807e00000000000000000000000000000000000000000000000000000fc0d01f818e00000000000000000000000000000000000000000000000000000000001ffe0000000000000000000000000000000000000000000000000000000c3ce39801f0000000000000000000000000000000000000000000000000000000cd0da1807e0
  | 3, 15 => 0xfcdfc1f9bfe000000000000000000000000000000000000000000000000000003ffd247ff8f70000000000000000000000000000000000000000000000000000fffe39ffe0000000000000000000000000000000000000000000000000000000fc0fc06018e00000000000000000000000000000000000000000000000000000fffffffe5ff70000000000000000000000000000000000000000000000000000ff2d25fe58f70000000000000000000000000000000000000000000000000000ffff3dffffff0000000000000000000000000000000000000000000000000000fffdffffffff
  | 4, 0 => 0xfffd246658f70000000000000000000000000000000000000000000000000000332d240000e700000000000000000000000000000000000000000000000000000000000000e00000000000000000000000000000000000000000000000000000ffffe5fffff70000000000000000000000000000000000000000000000000000fc0fc01807e0
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x5df7febbe6c60000000000000000000000000000000000000000000000000000ea8e91d51f3900000000000000000000000000000000000000000000000000000000000009390000000000000000000000000000000000000000000000000000b77d6f6ef9ff00000000000000000000000000000000000000000000000000005df7febbefff0000000000000000000000000000000000000000000000000000ea8e91d516000000000000000000000000000000000000000000000000000000b77d6f6ef9ff00000000000000000000000000000000000000000000000000005df7febbefff
  | 0, 1 => 0xfffffffff6c60000000000000000000000000000000000000000000000000000ebceb9d79f390000000000000000000000000000000000000000000000000000fe8fd1fd1fe0000000000000000000000000000000000000000000000000000015756e2ae9ff0000000000000000000000000000000000000000000000000000ea8e91d51f200000000000000000000000000000000000000000000000000000fffffffff6c60000000000000000000000000000000000000000000000000000fe8fd1fd1fe00000000000000000000000000000000000000000000000000000ebceb9d79f39
  | 0, 2 => 0xb77d6f6ef9ff000000000000000000000000000000000000000000000000000049c6b8938f390000000000000000000000000000000000000000000000000000fe8fd1fd16c00000000000000000000000000000000000000000000000000000b77d6f6ef9ff0000000000000000000000000000000000000000000000000000a208014419390000000000000000000000000000000000000000000000000000b77d6f6ef0c600000000000000000000000000000000000000000000000000005df7febbefff0000000000000000000000000000000000000000000000000000ebceb9d79f39
  | 0, 3 => 0xebceb9d79f390000000000000000000000000000000000000000000000000000fffffffff6c600000000000000000000000000000000000000000000000000005df7febbefff00000000000000000000000000000000000000000000000000001431462860c60000000000000000000000000000000000000000000000000000febfd7fd76c60000000000000000000000000000000000000000000000000000ebceb9d79f390000000000000000000000000000000000000000000000000000a34c294699390000000000000000000000000000000000000000000000000000ebceb9d79f39
  | 0, 4 => 0xebceb9d79f390000000000000000000000000000000000000000000000000000fffffffff6c60000000000000000000000000000000000000000000000000000fe8fd1fd16c00000000000000000000000000000000000000000000000000000b60d416c19e000000000000000000000000000000000000000000000000000005df7febbefff0000000000000000000000000000000000000000000000000000b77d6f6ef9ff00000000000000000000000000000000000000000000000000004882909106000000000000000000000000000000000000000000000000000000fe8fd1fd1fe0
  | 0, 5 => 0xfffffffff6c60000000000000000000000000000000000000000000000000000fffeb9ffff7b0000000000000000000000000000000000000000000000000000ea8e91d51f200000000000000000000000000000000000000000000000000000ffffffffffff000000000000000000000000000000000000000000000000000001702e02e01f0000000000000000000000000000000000000000000000000000ebceb9d79f390000000000000000000000000000000000000000000000000000fffffe0004840000000000000000000000000000000000000000000000000000fff801fff242
  | 0, 6 => 0xfe8fd1fd1fe000000000000000000000000000000000000000000000000000005df6b8bbef7b0000000000000000000000000000000000000000000000000000fffffffff6c60000000000000000000000000000000000000000000000000000b77d6f6ef9ff00000000000000000000000000000000000000000000000000004882909106000000000000000000000000000000000000000000000000000000ebceb9d796000000000000000000000000000000000000000000000000000000ffffffffffff00000000000000000000000000000000000000000000000000005df7febbefff
  | 0, 7 => 0x1fffb7b0000000000000000000000000000000000000000000000000000ea8e91d516000000000000000000000000000000000000000000000000000000b77d6f6ef9ff0000000000000000000000000000000000000000000000000000fffffffff6c60000000000000000000000000000000000000000000000000000b77d6f6ef9ff00000000000000000000000000000000000000000000000000005c87d0b90fe00000000000000000000000000000000000000000000000000000fffffffff6c600000000000000000000000000000000000000000000000000001431462860c6
  | 0, 8 => 0xebceb9d796000000000000000000000000000000000000000000000000000000ffffffffffff000000000000000000000000000000000000000000000000000001702e02e01f0000000000000000000000000000000000000000000000000000ea8eb9d51f3900000000000000000000000000000000000000000000000000000007fe000dbd0000000000000000000000000000000000000000000000000000ffffff469dbd0000000000000000000000000000000000000000000000000000a2080144100000000000000000000000000000000000000000000000000000005df7fe000484
  | 0, 9 => 0xfff829fff25b000000000000000000000000000000000000000000000000000015716e2ae0df0000000000000000000000000000000000000000000000000000ffffffd79fbd0000000000000000000000000000000000000000000000000000fffffe0004840000000000000000000000000000000000000000000000000000fff801fff2420000000000000000000000000000000000000000000000000000b778016ef04200000000000000000000000000000000000000000000000000005df56ebbebff0000000000000000000000000000000000000000000000000000000000000000
  | 0, 10 => 0xb639476c70c60000000000000000000000000000000000000000000000000000fe8801fd12400000000000000000000000000000000000000000000000000000fe8fd1fd1fe000000000000000000000000000000000000000000000000000005df7febbefff0000000000000000000000000000000000000000000000000000fffffe02849d00000000000000000000000000000000000000000000000000000140280280190000000000000000000000000000000000000000000000000000b77a916ef4420000000000000000000000000000000000000000000000000000a34c29469939
  | 0, 11 => 0xfebfd7fd7fe60000000000000000000000000000000000000000000000000000ffffff469dbd0000000000000000000000000000000000000000000000000000fffffebbe6c60000000000000000000000000000000000000000000000000000fffffe0004840000000000000000000000000000000000000000000000000000fffffffff6c60000000000000000000000000000000000000000000000000000fe882ffd125d0000000000000000000000000000000000000000000000000000fe8fd1fd1fe00000000000000000000000000000000000000000000000000000febfd7fd76c6
  | 0, 12 => 0xfff801fff2420000000000000000000000000000000000000000000000000000fe8a91fd16400000000000000000000000000000000000000000000000000000fe8fd1d51fa00000000000000000000000000000000000000000000000000000fe8e91fd1f600000000000000000000000000000000000000000000000000000ea8a91d516000000000000000000000000000000000000000000000000000000a20c014419200000000000000000000000000000000000000000000000000000fffffe00048400000000000000000000000000000000000000000000000000005df000bbe242
  | 0, 13 => 0xfffd6ffffbff0000000000000000000000000000000000000000000000000000ffffff6efdff0000000000000000000000000000000000000000000000000000b77d6f4699bd00000000000000000000000000000000000000000000000000005cb3d6b966c60000000000000000000000000000000000000000000000000000fe8e91fd1f600000000000000000000000000000000000000000000000000000ebceb9d79f390000000000000000000000000000000000000000000000000000fffffe0004840000000000000000000000000000000000000000000000000000fff801fff242
  | 0, 14 => 0xa208014410000000000000000000000000000000000000000000000000000000ebceb82864420000000000000000000000000000000000000000000000000000ebceb9d79f390000000000000000000000000000000000000000000000000000ebceb9d79f390000000000000000000000000000000000000000000000000000fff801fff2420000000000000000000000000000000000000000000000000000b60d416c19e00000000000000000000000000000000000000000000000000000fff801fff2420000000000000000000000000000000000000000000000000000ea8e91d51f20
  | 0, 15 => 0xebc801d792000000000000000000000000000000000000000000000000000000fffffe028dbd0000000000000000000000000000000000000000000000000000b77d6f6ef0c60000000000000000000000000000000000000000000000000000ffffffffffff0000000000000000000000000000000000000000000000000000febfd60004840000000000000000000000000000000000000000000000000000feb801fd72420000000000000000000000000000000000000000000000000000ebceb9d79f390000000000000000000000000000000000000000000000000000ffffffffffff
  | 1, 0 => 0xffffff6efdff0000000000000000000000000000000000000000000000000000fffffe0004840000000000000000000000000000000000000000000000000000ffffffffffff0000000000000000000000000000000000000000000000000000ffffffffffff0000000000000000000000000000000000000000000000000000ffffffffffff000000000000000000000000000000000000000000000000000049c6b8938f390000000000000000000000000000000000000000000000000000ffffffffffff0000000000000000000000000000000000000000000000000000fe8fd1d51fa0
  | 1, 1 => 0xb9624200000000000000000000000000000000000000000000000000000000000009390000000000000000000000000000000000000000000000000000b77d6f6ef9ff0000000000000000000000000000000000000000000000000000fffffffff6c600000000000000000000000000000000000000000000000000001431462860c60000000000000000000000000000000000000000000000000000ffffffd79fbd00000000000000000000000000000000000000000000000000005df000bbe2420000000000000000000000000000000000000000000000000000fffffe000484
  | 1, 2 => 0xb639476c70c60000000000000000000000000000000000000000000000000000ea8801d512000000000000000000000000000000000000000000000000000000fffffffff6c60000000000000000000000000000000000000000000000000000fffffe0004840000000000000000000000000000000000000000000000000000fffffffff6c600000000000000000000000000000000000000000000000000001541682a80d90000000000000000000000000000000000000000000000000000fe8fd1fd1fe000000000000000000000000000000000000000000000000000000006b8000d39
  | 1, 3 => 0xffcff9ff9ff900000000000000000000000000000000000000000000000000005df7ff4414840000000000000000000000000000000000000000000000000000fffffffff6c60000000000000000000000000000000000000000000000000000fff801fff2420000000000000000000000000000000000000000000000000000488690910f200000000000000000000000000000000000000000000000000000fff8000009390000000000000000000000000000000000000000000000000000b77d6f6ef9ff0000000000000000000000000000000000000000000000000000fe8fd1fd1fe0
  | 1, 4 => 0xfffffffff6c60000000000000000000000000000000000000000000000000000fff947fff2c6000000000000000000000000000000000000000000000000000001702e02e01f0000000000000000000000000000000000000000000000000000fffffffff6c60000000000000000000000000000000000000000000000000000fffffffff6c60000000000000000000000000000000000000000000000000000ebc947d79284000000000000000000000000000000000000000000000000000049f2be93e61f0000000000000000000000000000000000000000000000000000ffffffffffff
  | 1, 5 => 0x15756e2ae9ff00000000000000000000000000000000000000000000000000005df7fe028dbd0000000000000000000000000000000000000000000000000000488290910600000000000000000000000000000000000000000000000000000049f2be93e61f0000000000000000000000000000000000000000000000000000ffffffffffff0000000000000000000000000000000000000000000000000000ffffffffffff0000000000000000000000000000000000000000000000000000eabe97d57f260000000000000000000000000000000000000000000000000000fe8fd1fd1ff9
  | 1, 6 => 0x5df7fe000484000000000000000000000000000000000000000000000000000001702e02e0060000000000000000000000000000000000000000000000000000ffffffd79fbd0000000000000000000000000000000000000000000000000000ebceb9d79f39000000000000000000000000000000000000000000000000000001702e02e93f0000000000000000000000000000000000000000000000000000ffffffffffff0000000000000000000000000000000000000000000000000000fe8fd002e49b0000000000000000000000000000000000000000000000000000a3782f46f01f
  | 1, 7 => 0xebceb9d79f390000000000000000000000000000000000000000000000000000ffffffffffff0000000000000000000000000000000000000000000000000000a3782f46f01f00000000000000000000000000000000000000000000000000005c87d0b90fe00000000000000000000000000000000000000000000000000000fffffffff6c600000000000000000000000000000000000000000000000000005cb3d6b966c600000000000000000000000000000000000000000000000000005df7fe0004840000000000000000000000000000000000000000000000000000ffffffffffff
  | 1, 8 => 0xfffeb9ffff7b0000000000000000000000000000000000000000000000000000b77d6e9102840000000000000000000000000000000000000000000000000000ea8e91d51f390000000000000000000000000000000000000000000000000000fe8fd1fd1fe00000000000000000000000000000000000000000000000000000ea8a91d5160000000000000000000000000000000000000000000000000000004882909106000000000000000000000000000000000000000000000000000000fffffffff6c60000000000000000000000000000000000000000000000000000fe8fd1fd1fe0
  | 1, 9 => 0xffffffffffff00000000000000000000000000000000000000000000000000001431462860c60000000000000000000000000000000000000000000000000000ffffffffffff0000000000000000000000000000000000000000000000000000fe8fd1fd1fe00000000000000000000000000000000000000000000000000000fffffffff6c60000000000000000000000000000000000000000000000000000a208014410000000000000000000000000000000000000000000000000000000fffffffff6c60000000000000000000000000000000000000000000000000000fffc29fffb7b
  | 1, 10 => 0xb77d6f6ef9ff0000000000000000000000000000000000000000000000000000fe8e91fd1f600000000000000000000000000000000000000000000000000000fffffffd16c40000000000000000000000000000000000000000000000000000000000bbeb7b0000000000000000000000000000000000000000000000000000fff82ffff25f0000000000000000000000000000000000000000000000000000ebceb80004000000000000000000000000000000000000000000000000000000fffffffff6c60000000000000000000000000000000000000000000000000000ffffffffffe6
  | 1, 11 => 0xfff801fffb7b00000000000000000000000000000000000000000000000000001430002860420000000000000000000000000000000000000000000000000000ffffffffffff0000000000000000000000000000000000000000000000000000ffffd1ffffe200000000000000000000000000000000000000000000000000005df7febbefff0000000000000000000000000000000000000000000000000000fe8fd1fd1ff900000000000000000000000000000000000000000000000000000007fe00048400000000000000000000000000000000000000000000000000000007fe000dbd
  | 1, 12 => 0xfff801fff2420000000000000000000000000000000000000000000000000000ffffff441484000000000000000000000000000000000000000000000000000001702e02801d0000000000000000000000000000000000000000000000000000ffffff6ef4c60000000000000000000000000000000000000000000000000000ebceb9d79f390000000000000000000000000000000000000000000000000000fff947fff2c60000000000000000000000000000000000000000000000000000b77d6f6ef9ff000000000000000000000000000000000000000000000000000001702e02e01f
  | 1, 13 => 0x1431462860c60000000000000000000000000000000000000000000000000000ebfebfd7ff3f0000000000000000000000000000000000000000000000000000ea8e91d51f20000000000000000000000000000000000000000000000000000001702e02e01f0000000000000000000000000000000000000000000000000000ebceb9d79f390000000000000000000000000000000000000000000000000000a20801fffb7b0000000000000000000000000000000000000000000000000000ffffff4414840000000000000000000000000000000000000000000000000000ffffffffffff
  | 1, 14 => 0xfff801fff2420000000000000000000000000000000000000000000000000000fff82ffff2460000000000000000000000000000000000000000000000000000ffffff4414840000000000000000000000000000000000000000000000000000fff8000000000000000000000000000000000000000000000000000000000000000001fffb7b0000000000000000000000000000000000000000000000000000fffeb9ffff7b0000000000000000000000000000000000000000000000000000fffffffff6c60000000000000000000000000000000000000000000000000000b77d6f6ef9ff
  | 1, 15 => 0xffcff9ff9ff90000000000000000000000000000000000000000000000000000000001fffb7b0000000000000000000000000000000000000000000000000000fe8fd1fd1fe00000000000000000000000000000000000000000000000000000ebceb9469d390000000000000000000000000000000000000000000000000000b77d6e0000840000000000000000000000000000000000000000000000000000fe8fd1fd1fe00000000000000000000000000000000000000000000000000000fffffffff6c60000000000000000000000000000000000000000000000000000ebcc29d79b39
  | 2, 0 => 0xfffffffff6c60000000000000000000000000000000000000000000000000000febfd7fd7fe60000000000000000000000000000000000000000000000000000ffceb9ff9f790000000000000000000000000000000000000000000000000000fffffebbefff0000000000000000000000000000000000000000000000000000fffffe0004840000000000000000000000000000000000000000000000000000fffffe2864c60000000000000000000000000000000000000000000000000000a208000000000000000000000000000000000000000000000000000000000000fe8fd1fd1fe0
  | 2, 1 => 0xfffffebbefff0000000000000000000000000000000000000000000000000000fffd6ffffbff0000000000000000000000000000000000000000000000000000fe8fd7fd1fe40000000000000000000000000000000000000000000000000000ffffffd7968400000000000000000000000000000000000000000000000000000144280289390000000000000000000000000000000000000000000000000000fe8fd1d51fa00000000000000000000000000000000000000000000000000000000001d79b390000000000000000000000000000000000000000000000000000fe8fd0000480
  | 2, 2 => 0x5df7fe00048400000000000000000000000000000000000000000000000000000007fe000dbd0000000000000000000000000000000000000000000000000000fffeb9ffff7b0000000000000000000000000000000000000000000000000000fe8fd1fd1fe00000000000000000000000000000000000000000000000000000ebceb9d79f390000000000000000000000000000000000000000000000000000fff801fff2420000000000000000000000000000000000000000000000000000ffffd1fff6c20000000000000000000000000000000000000000000000000000b77d6f6ef9ff
  | 2, 3 => 0xfffffe00048400000000000000000000000000000000000000000000000000005df7feb906c400000000000000000000000000000000000000000000000000005df7fe000484000000000000000000000000000000000000000000000000000048829091060000000000000000000000000000000000000000000000000000005dc7f8bb8ff90000000000000000000000000000000000000000000000000000febfd7fd1fe400000000000000000000000000000000000000000000000000000007fe00048400000000000000000000000000000000000000000000000000005df7fe938fbd
  | 2, 4 => 0x1702e02e01f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fffa91fff64200000000000000000000000000000000000000000000000000001401402800c00000000000000000000000000000000000000000000000000000fffffe02e49f000000000000000000000000000000000000000000000000000001702e00000400000000000000000000000000000000000000000000000000005df7febbefff0000000000000000000000000000000000000000000000000000fe8ffffd1ffd
  | 2, 5 => 0xfff801fff2420000000000000000000000000000000000000000000000000000a208014410000000000000000000000000000000000000000000000000000000ebfeb9d7ff3b0000000000000000000000000000000000000000000000000000fffffffd1fe400000000000000000000000000000000000000000000000000005df7febbefff0000000000000000000000000000000000000000000000000000fffffe02e4860000000000000000000000000000000000000000000000000000fffeb9d79f3900000000000000000000000000000000000000000000000000005df7febbefff
  | 2, 6 => 0xebceb9d79f390000000000000000000000000000000000000000000000000000ebceb9d79f390000000000000000000000000000000000000000000000000000fe8fd1fd1fe00000000000000000000000000000000000000000000000000000a2080144100000000000000000000000000000000000000000000000000000005df7febbefff00000000000000000000000000000000000000000000000000000007fe000dbd0000000000000000000000000000000000000000000000000000ebceb9d79f390000000000000000000000000000000000000000000000000000a20801441000
  | 2, 7 => 0x5df7fe0004840000000000000000000000000000000000000000000000000000ffffffffffff0000000000000000000000000000000000000000000000000000fffe91ffff620000000000000000000000000000000000000000000000000000fffffffff6c60000000000000000000000000000000000000000000000000000ffffffd51fa40000000000000000000000000000000000000000000000000000ea8e900004000000000000000000000000000000000000000000000000000000ffffff6ef4c60000000000000000000000000000000000000000000000000000ffcff9ff9ff9
  | 2, 8 => 0xfe8e91d51f200000000000000000000000000000000000000000000000000000fffffffd1fe4000000000000000000000000000000000000000000000000000001702e02e93f0000000000000000000000000000000000000000000000000000fffffe0004840000000000000000000000000000000000000000000000000000ffffffffffff0000000000000000000000000000000000000000000000000000fffc29fffb7b0000000000000000000000000000000000000000000000000000ffffffffffe60000000000000000000000000000000000000000000000000000ffffffffffff
  | 2, 9 => 0x1702e02e0060000000000000000000000000000000000000000000000000000fff801fff242000000000000000000000000000000000000000000000000000000000002e01b000000000000000000000000000000000000000000000000000000002e00001d0000000000000000000000000000000000000000000000000000febfd7fd7fe60000000000000000000000000000000000000000000000000000ebceb9d79f3900000000000000000000000000000000000000000000000000000007fe000dbd0000000000000000000000000000000000000000000000000000000000000000
  | 2, 10 => 0x1460000840000000000000000000000000000000000000000000000000000ebceb9d79f39000000000000000000000000000000000000000000000000000001702e2ae05f0000000000000000000000000000000000000000000000000000b74d696e99f900000000000000000000000000000000000000000000000000001431462860c60000000000000000000000000000000000000000000000000000b77d6f6ef9ff000000000000000000000000000000000000000000000000000001702e02e01f0000000000000000000000000000000000000000000000000000fffffe000484
  | 2, 11 => 0x1431462860c600000000000000000000000000000000000000000000000000000000000009390000000000000000000000000000000000000000000000000000fe8fd1fd1fe00000000000000000000000000000000000000000000000000000ebceb9d79f390000000000000000000000000000000000000000000000000000fffffe0004840000000000000000000000000000000000000000000000000000fff801fff24200000000000000000000000000000000000000000000000000000000002860420000000000000000000000000000000000000000000000000000fe8fd1fd1fe0
  | 2, 12 => 0xfffffffff6c60000000000000000000000000000000000000000000000000000ffffff4414840000000000000000000000000000000000000000000000000000fe8fd1d516800000000000000000000000000000000000000000000000000000ea8a91d5160000000000000000000000000000000000000000000000000000005df7febbefff0000000000000000000000000000000000000000000000000000ebceb9d79f390000000000000000000000000000000000000000000000000000fffffe2864c60000000000000000000000000000000000000000000000000000fe8fd1fd1fe0
  | 2, 13 => 0xffffff6efdff0000000000000000000000000000000000000000000000000000fffffe938fbd0000000000000000000000000000000000000000000000000000000001fffb7b00000000000000000000000000000000000000000000000000004882909106000000000000000000000000000000000000000000000000000000ffffffffffff0000000000000000000000000000000000000000000000000000fe8fd1fd1fe00000000000000000000000000000000000000000000000000000ffffffffffff0000000000000000000000000000000000000000000000000000ffffffffffff
  | 2, 14 => 0xffffff441da400000000000000000000000000000000000000000000000000000007fe000dbd0000000000000000000000000000000000000000000000000000003006006006000000000000000000000000000000000000000000000000000048829091060000000000000000000000000000000000000000000000000000005df7d0bbefe200000000000000000000000000000000000000000000000000001431462860c600000000000000000000000000000000000000000000000000004880009102000000000000000000000000000000000000000000000000000000fe8fd1fd1fe0
  | 2, 15 => 0xffffffd79fbd000000000000000000000000000000000000000000000000000015756e2ae9ff0000000000000000000000000000000000000000000000000000ffcff9ff9ff90000000000000000000000000000000000000000000000000000fffffe000484000000000000000000000000000000000000000000000000000001702e02e01f0000000000000000000000000000000000000000000000000000fe8fd1fd1fe00000000000000000000000000000000000000000000000000000fffffffd16c400000000000000000000000000000000000000000000000000005df7fe000dbd
  | 3, 0 => 0x488290910600000000000000000000000000000000000000000000000000000001700002e002000000000000000000000000000000000000000000000000000001702e02e01f0000000000000000000000000000000000000000000000000000000001fffb7b0000000000000000000000000000000000000000000000000000ebceb9d79f3900000000000000000000000000000000000000000000000000001431462860c600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ebfebfd79f3d
  | 3, 1 => 0xfe8fd1fd1fe00000000000000000000000000000000000000000000000000000b77d6f6ef9ff00000000000000000000000000000000000000000000000000000000014410000000000000000000000000000000000000000000000000000000ffcff9d79fb9000000000000000000000000000000000000000000000000000001716e02e09f0000000000000000000000000000000000000000000000000000ffcff9ff9ff90000000000000000000000000000000000000000000000000000ea8e91d51f200000000000000000000000000000000000000000000000000000fe8fd1fd1fe0
  | 3, 2 => 0xffffffd51684000000000000000000000000000000000000000000000000000001702e02e01f0000000000000000000000000000000000000000000000000000fff801fff2420000000000000000000000000000000000000000000000000000fe8fd1fd1fe00000000000000000000000000000000000000000000000000000a208014410000000000000000000000000000000000000000000000000000000ffffff4414840000000000000000000000000000000000000000000000000000fffffffff6c600000000000000000000000000000000000000000000000000005df000bbeb7b
  | 3, 3 => 0x7d0000da00000000000000000000000000000000000000000000000000000ffffd1ffffe20000000000000000000000000000000000000000000000000000fffffe00048400000000000000000000000000000000000000000000000000005df7febbefff0000000000000000000000000000000000000000000000000000a20801441000000000000000000000000000000000000000000000000000000000056e0009bd0000000000000000000000000000000000000000000000000000ebceb8938f390000000000000000000000000000000000000000000000000000ffffffd79684
  | 3, 4 => 0xa2080144100000000000000000000000000000000000000000000000000000005df7febbefff00000000000000000000000000000000000000000000000000004882909106000000000000000000000000000000000000000000000000000000ffffffff9ffd0000000000000000000000000000000000000000000000000000fff801fff2420000000000000000000000000000000000000000000000000000ffcff9ff9ff900000000000000000000000000000000000000000000000000005df7febbefff000000000000000000000000000000000000000000000000000001702802e01b
  | 3, 5 => 0xb77d6f6ef9ff0000000000000000000000000000000000000000000000000000b77d6f6ef9ff000000000000000000000000000000000000000000000000000000000028697b0000000000000000000000000000000000000000000000000000ffffffffffff0000000000000000000000000000000000000000000000000000febfd1fd7fe20000000000000000000000000000000000000000000000000000b77d6f6ef9ff000000000000000000000000000000000000000000000000000000000002e93b0000000000000000000000000000000000000000000000000000b77d6f6ef9ff
  | 3, 6 => 0x5df7fe2ae4c60000000000000000000000000000000000000000000000000000fe8e91fd164000000000000000000000000000000000000000000000000000004882909106000000000000000000000000000000000000000000000000000000fe8fd1fd7fe20000000000000000000000000000000000000000000000000000fe8fd1fd1fe000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001441939000000000000000000000000000000000000000000000000000001702e02e01f
  | 3, 7 => 0xebceb9d79f390000000000000000000000000000000000000000000000000000000000910b3900000000000000000000000000000000000000000000000000000002900004000000000000000000000000000000000000000000000000000000fe8fd1fd1fe00000000000000000000000000000000000000000000000000000fffa91fff64200000000000000000000000000000000000000000000000000005df7febbefff0000000000000000000000000000000000000000000000000000fffffe9106840000000000000000000000000000000000000000000000000000b77d6f6ef9ff
  | 3, 8 => 0xfe8fd1fd1fe000000000000000000000000000000000000000000000000000001431462860c60000000000000000000000000000000000000000000000000000ebceb9d79f390000000000000000000000000000000000000000000000000000fffffe0004840000000000000000000000000000000000000000000000000000fffff9fffffb00000000000000000000000000000000000000000000000000001431462860c60000000000000000000000000000000000000000000000000000fff801fffb7b0000000000000000000000000000000000000000000000000000fe8e91fd1f60
  | 3, 9 => 0x143146000084000000000000000000000000000000000000000000000000000000000091020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fffffe91068400000000000000000000000000000000000000000000000000004882900004000000000000000000000000000000000000000000000000000000000001fffb7b00000000000000000000000000000000000000000000000000005df7fe938684
  | 3, 10 => 0x5df7fe2aedff0000000000000000000000000000000000000000000000000000ffffff6efdff0000000000000000000000000000000000000000000000000000fffffebbefff0000000000000000000000000000000000000000000000000000ffffffffffff0000000000000000000000000000000000000000000000000000b77d416ef9e200000000000000000000000000000000000000000000000000001431462860c60000000000000000000000000000000000000000000000000000b77c296ef97b0000000000000000000000000000000000000000000000000000000001fffb7b
  | 3, 11 => 0xfffffebbefff00000000000000000000000000000000000000000000000000000007fe000dbd0000000000000000000000000000000000000000000000000000ffffff6efdff0000000000000000000000000000000000000000000000000000ffffff6c1de40000000000000000000000000000000000000000000000000000ffffd1ffffe20000000000000000000000000000000000000000000000000000ffffffffffff0000000000000000000000000000000000000000000000000000ffffd1fd1fe00000000000000000000000000000000000000000000000000000ffffffffffff
  | 3, 12 => 0xebce91d79f200000000000000000000000000000000000000000000000000000ffffffffffff0000000000000000000000000000000000000000000000000000ffffffffffff0000000000000000000000000000000000000000000000000000fffffebbefff0000000000000000000000000000000000000000000000000000000001fd1b600000000000000000000000000000000000000000000000000000fffd6ffffbff0000000000000000000000000000000000000000000000000000fffffffd1fe40000000000000000000000000000000000000000000000000000b77d6f6c19e4
  | 3, 13 => 0xfffd6ffff2c60000000000000000000000000000000000000000000000000000ffcff9fd1fe00000000000000000000000000000000000000000000000000000fffd41fffbe20000000000000000000000000000000000000000000000000000ffffffffffff0000000000000000000000000000000000000000000000000000fffffe2aedff0000000000000000000000000000000000000000000000000000ffcfd1ff9fe00000000000000000000000000000000000000000000000000000ffffffffffff00000000000000000000000000000000000000000000000000000000016ef97b
  | 3, 14 => 0xffffffffffff0000000000000000000000000000000000000000000000000000ffffffffffff0000000000000000000000000000000000000000000000000000ffffffffffff0000000000000000000000000000000000000000000000000000fffffeb90fe40000000000000000000000000000000000000000000000000000fe8d41fd1be00000000000000000000000000000000000000000000000000000000001fff2420000000000000000000000000000000000000000000000000000ebceb9d51f2000000000000000000000000000000000000000000000000000005df7feb90fe4
  | 3, 15 => 0xffffd1ffffe20000000000000000000000000000000000000000000000000000fffd6ffffbff0000000000000000000000000000000000000000000000000000fffeb9fff6420000000000000000000000000000000000000000000000000000fe8fd16c1de00000000000000000000000000000000000000000000000000000ffffffffffff0000000000000000000000000000000000000000000000000000fffd6ffffbff0000000000000000000000000000000000000000000000000000ffffffffffff0000000000000000000000000000000000000000000000000000ffffffffffff
  | 4, 0 => 0xfffd6f6ef9ff0000000000000000000000000000000000000000000000000000b77d6e2ae9ff00000000000000000000000000000000000000000000000000001405402809e00000000000000000000000000000000000000000000000000000ffffffffffff0000000000000000000000000000000000000000000000000000fe8fd0b90fe0
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 256 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 256 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 517 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 517 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 517 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 517 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 10 0) :: stateWiresD n (ids >>> 10)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 10 0) :: stateWiresS n (ids >>> 10)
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
  | 5 => 1
  | 6 => 211
  | 7 => 133
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0x562609a6
  | 6, 0 => 0x509b8e21506d52fe4fce462c4b8302974b2d11db4b225d2b49ee7a4946f8474e46c1b2c843b89a5d3f313b653d7b1e3a3d4cb9023d3209773c394efb3ac6befb3741517d371fff31344e166f33c6beda336f124e30b17a1b2bf0eb492baecc1d2a77ad5e2a4abc0b29f9f12b29c9f84528d427a825093043249e5ee6237bfe7b223769d320f0ba561fbbaa661ea65d111db48e521b30be7f1a9951631a15fd5119ba48f719b9c8681951eec819264f94178028051658ec5614498cb911465b4811418fe40d0994b80ce919930c5be1980c12d1f90baab2fc0927ab92088b9c3706a5dad805ecc2ee05eb7938058d1e99046755160330b353017ce86501766d81
  | 6, 1 => 0xa70aed3fa39ac362a2d58b6ca24ed681a1745b989ed629319c79378497f220639570bdb99347c93992b664cb902d5b0c8f2338a18e6a85208d7742728cd7daf68a7a9a9d89befd4b8990c85b88d6051288ad1ada85eb68b784689b4d828431897ef04ed37e2ece907de203ef79e2078079265e9d78b944807854385f76c3c0467603a2dd75d13e92736c3eab71fee3ba71c71b6c6ff442ca6fa458616eb774166cd0204069f194fb69904ec9684ea6b86817ae0e66ea28f066c490a26624a08366030d446602341964f83f646356820c618ea79e5ff2ebbb5ef5b1065e1792275d3edab75a2cc3f457050dfa55e273725416fb6f5391b86c53334e99527c9356
  | 6, 2 => 0xeb2cd58fea6be848e6527f1ce64c55b1e59a4bdce4db98e8e458c67ce3f4b141e2295a12de3480bcdcf7b9f8dcc9e4eed7fb8f7bd78489b0d11892cecfd6e79ecfd29977cfba4a1ccf57e870cf352890cf17ab5ecf171212cec12179cd4d4423cb7a0fdfcb4b1321cadec611c8fb5bd3c8b74ff0c89d7b8fc802f5cdc7e07e8ac5aca0acc463bb14c4374b3abdbc8780bd15572dbcd4bababc2067d6bbf07120bb3f33fab9720104b9653685b95247afb6db8a70b68c65c3b6142983b5b4c94fb574c2ceb55ccfa5b39e9083b22e73c4b2003480b187c3e5b03b1c5faf81c9c5aeec9bcaad209d4facd99b96ab94a992ab271925aa939139aa014fa2a99d6bb8
  | 6, 3 => 0xffe602bdfeff5658fd76da79fd373359fd092d12fb6d2ecff9a8b337f9963cc4f5f4fc2af56a71faf5336212f36d449cf34bcd0cf1d10e6fef8bcdfbee12c54decde4c59ec6f887bebb11d6b
  | 7, 0 => 0x64f109006430b85d637ad31761b0ce8d603fd0126001d5a75eec2d245e4f53365e4e7aea5bcd8fcd5ab5abb15a24f22f59bf3e13595bb8d458871ddb563d6c9d55e7a0d652e2f8d7526f455b50d632f74e31041e4d8180284cfebf194c6505a34b8b4c2a4b550f71479295b946d95771443331984125de8a40fd5c89400015073f1911403cd4cbae3c05e1c63bbd9fd83b9517d9375c328c36c151b13578c84e2cbbaac62563fe1925029ba323bebf212358f6eb21da3c201dbf2e791c91f0b519570811186b8f5c17a485a0167ebc1d161ad833147387c8131d3b54122bc8a9116ab8e31044ef600f52f7e70c0c577e0ae68dfb05a02dba0346c6ec0122554d
  | 7, 1 => 0xf31b7ab4f29bf981f071128bf05ab396eee8ad45edbd194feaac3b0be8f3ed30e7311744e3412cc1de7c5035dd21c15adb4ac3adda5e734ed916e5cfd71460e3d6a4388cd2b37aa2cdc8ba32ca94fea2c87c4895c708d5a6c43bc065c3827a75c3101f35c09467eac08ae272c088584abfb0bb14be01f3a8b97ac3e0b7aa7e56b6e02c80b0316723afe37ca7ac584a90a86c13e6a6ea9da8a5937c4ea5312b42a3dc3944a3bebdf8a0e18795a07a6a939dd97e9597941ecf96f519d994ffe11f938d511f91ffdd0791869cbe911bcb618ff96af68a713de389bf9e3985cf5b4385a3bc0f84613cd4831991367dc3c7c36f1f7e7a6bee9c076986998d6724e6de
  | 7, 2 => 0xff33d146fe971ab2fe64aba8fba0a51cf9554771
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x0
  | 6, 0 => 0x10000000000000000000000000000000000000010000000000000000000000000000000000000010000000000001000000000000000000000000010000000000001000000000000100000000000010000000000000000000000000100000000000010000000000001000000000000100000000000010000000000000000000000000000000000000010000000000000000000000000100000000000000000000000000000000000000000000000000010000000000001000000000000000000000000010000000000000
  | 6, 1 => 0x1000000000000100000000000000000000000001000000000000100000000000000000000000001000000000000000000000000000000000000001000000000000100000000000000000000000001000000000000000000000000000000000000001000000000000000000000000010000000000000000000000000000000000000010000000000000000000000000000000000000010000000000000000000000000100000000000010000000000001000000000000100000000000010000000000001
  | 6, 2 => 0x10000000000001000000000000000000000000010000000000001000000000000000000000000000000000000001000000000000100000000000000000000000001000000000000100000000000010000000000000000000000000100000000000010000000000001000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000100000000000010000000000000000000000000100000000000000000000000001000000000000000000000000000000000000001
  | 6, 3 => 0x10000000000001000000000000000000000000000000000000000000000000000100000000000000000000000001000000000000000000000000010000000000000000000000000000000000000010000000000000000000000000100000000000010000000000001000000000000100000000000010000000000001000000000000000000000000000000000000001000000000000100000000000000000000000001000000000000000000000000010000000000000
  | 6, 4 => 0x1000000000000000000000000010000000000001000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000010000000000001000000000000100000000000000000000000001000000000000100000000000000000000000001000000000000100000000000000000000000001000000000000000000000000000000000000000000000000000100000000000000000000000001000000000000100000000000010000000000001
  | 6, 5 => 0x1000000000000000000000000010000000000001000000000000100000000000000000000000001000000000000000000000000010000000000001000000000000100000000000000000000000000000000000000000000000000010000000000001000000000000100000000000010000000000000000000000000000000000000010000000000001000000000000100000000000010000000000000000000000000100000000000010000000000000
  | 6, 6 => 0x1000000000000100000000000010000000000000000000000000000000000000000000000000000000000000000100000000000010000000000001000000000000100000000000000000000000000000000000000100000000000000000000000000
  | 7, 0 => 0x1000000000000000000000000000000000000001000000000000100000000000010000000000001000000000000000000000000000000000000000000000000000000000000000010000000000001000000000000100000000000000000000000001000000000000100000000000010000000000001000000000000100000000000010000000000001000000000000000000000000010000000000001000000000000000000000000010000000000001000000000000000000000000000000000000000
  | 7, 1 => 0x1000000000000100000000000010000000000001000000000000100000000000000000000000001000000000000100000000000000000000000001000000000000100000000000000000000000001000000000000100000000000000000000000000000000000000000000000000000000000000001000000000000000000000000010000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000100000000000000000000000001
  | 7, 2 => 0x1000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000100000000000010000000000000000000000000100000000000000000000000000000000000000100000000000000000000000000000000000000100000000000010000000000001000000000000100000000000000000000000001000000000000100000000000010000000000001000000000000000000000000010000000000000000000000000000000000000010000000000000
  | 7, 3 => 0x10000000000001000000000000000000000000000000000000000000000000000100000000000010000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000010000000000001000000000000000000000000010000000000001000000000000000000000000000000000000001000000000000100000000000000000000000001000000000000100000000000000000000000000000000000000100000000000010000000000001
  | 7, 4 => 0x10000000000000000000000000100000000000010000000000001
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 9 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_31 roots_31 6 s ws hint
  | 1 => checkCutEntry dom_47 roots_47 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 52 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_63 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_31 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_47 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_63 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_63 goalM u ys) : RunD dom_63 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_63 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 2 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 32 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_32 : ∀ i, 32 ≤ i → i < 48 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_48 : ∀ i, 48 ≤ i → i < 61 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 13 48 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 61 → Z 4 i = true := (range_split (range_split z4_0 z4_16) (range_split z4_32 z4_48))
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
private theorem z5_48 : ∀ i, 48 ≤ i → i < 64 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_64 : ∀ i, 64 ≤ i → i < 80 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_80 : ∀ i, 80 ≤ i → i < 96 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 80 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_96 : ∀ i, 96 ≤ i → i < 112 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_112 : ∀ i, 112 ≤ i → i < 128 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_128 : ∀ i, 128 ≤ i → i < 144 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_144 : ∀ i, 144 ≤ i → i < 160 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_160 : ∀ i, 160 ≤ i → i < 176 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_176 : ∀ i, 176 ≤ i → i < 192 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 176 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_192 : ∀ i, 192 ≤ i → i < 208 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_208 : ∀ i, 208 ≤ i → i < 224 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 208 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_224 : ∀ i, 224 ≤ i → i < 240 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 224 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_240 : ∀ i, 240 ≤ i → i < 256 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_256 : ∀ i, 256 ≤ i → i < 272 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 256 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_272 : ∀ i, 272 ≤ i → i < 288 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 272 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_288 : ∀ i, 288 ≤ i → i < 304 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 288 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_304 : ∀ i, 304 ≤ i → i < 320 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 304 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_320 : ∀ i, 320 ≤ i → i < 336 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 320 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_336 : ∀ i, 336 ≤ i → i < 352 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 336 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_352 : ∀ i, 352 ≤ i → i < 368 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 352 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_368 : ∀ i, 368 ≤ i → i < 383 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 15 368 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 383 → Z 5 i = true := (range_split (range_split (range_split (range_split z5_0 (range_split z5_16 z5_32)) (range_split z5_48 (range_split z5_64 z5_80))) (range_split (range_split z5_96 (range_split z5_112 z5_128)) (range_split z5_144 (range_split z5_160 z5_176)))) (range_split (range_split (range_split z5_192 (range_split z5_208 z5_224)) (range_split z5_240 (range_split z5_256 z5_272))) (range_split (range_split z5_288 (range_split z5_304 z5_320)) (range_split z5_336 (range_split z5_352 z5_368)))))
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
private theorem z6_176 : ∀ i, 176 ≤ i → i < 192 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 176 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_192 : ∀ i, 192 ≤ i → i < 208 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_208 : ∀ i, 208 ≤ i → i < 224 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 208 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_224 : ∀ i, 224 ≤ i → i < 240 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 224 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_240 : ∀ i, 240 ≤ i → i < 256 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_256 : ∀ i, 256 ≤ i → i < 272 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 256 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_272 : ∀ i, 272 ≤ i → i < 288 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 272 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_288 : ∀ i, 288 ≤ i → i < 304 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 288 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_304 : ∀ i, 304 ≤ i → i < 320 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 304 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_320 : ∀ i, 320 ≤ i → i < 336 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 320 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_336 : ∀ i, 336 ≤ i → i < 352 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 336 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_352 : ∀ i, 352 ≤ i → i < 368 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 352 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_368 : ∀ i, 368 ≤ i → i < 384 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 368 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_384 : ∀ i, 384 ≤ i → i < 400 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 384 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_400 : ∀ i, 400 ≤ i → i < 416 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 400 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_416 : ∀ i, 416 ≤ i → i < 432 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 416 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_432 : ∀ i, 432 ≤ i → i < 448 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 432 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_448 : ∀ i, 448 ≤ i → i < 464 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 448 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_464 : ∀ i, 464 ≤ i → i < 480 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 464 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_480 : ∀ i, 480 ≤ i → i < 496 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 480 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_496 : ∀ i, 496 ≤ i → i < 512 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 496 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_512 : ∀ i, 512 ≤ i → i < 528 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 512 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_528 : ∀ i, 528 ≤ i → i < 544 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 528 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_544 : ∀ i, 544 ≤ i → i < 560 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 544 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_560 : ∀ i, 560 ≤ i → i < 576 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 560 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_576 : ∀ i, 576 ≤ i → i < 592 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 576 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_592 : ∀ i, 592 ≤ i → i < 608 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 592 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_608 : ∀ i, 608 ≤ i → i < 624 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 608 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_624 : ∀ i, 624 ≤ i → i < 640 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 624 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_640 : ∀ i, 640 ≤ i → i < 656 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 640 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_656 : ∀ i, 656 ≤ i → i < 672 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 656 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_672 : ∀ i, 672 ≤ i → i < 688 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 672 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_688 : ∀ i, 688 ≤ i → i < 704 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 688 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_704 : ∀ i, 704 ≤ i → i < 720 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 704 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_720 : ∀ i, 720 ≤ i → i < 736 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 720 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_736 : ∀ i, 736 ≤ i → i < 752 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 736 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_752 : ∀ i, 752 ≤ i → i < 768 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 752 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_768 : ∀ i, 768 ≤ i → i < 784 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 768 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_784 : ∀ i, 784 ≤ i → i < 800 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 784 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_800 : ∀ i, 800 ≤ i → i < 816 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 800 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_816 : ∀ i, 816 ≤ i → i < 832 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 816 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_832 : ∀ i, 832 ≤ i → i < 848 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 832 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_848 : ∀ i, 848 ≤ i → i < 864 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 848 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_864 : ∀ i, 864 ≤ i → i < 880 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 864 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_880 : ∀ i, 880 ≤ i → i < 896 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 880 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_896 : ∀ i, 896 ≤ i → i < 912 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 896 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_912 : ∀ i, 912 ≤ i → i < 928 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 912 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_928 : ∀ i, 928 ≤ i → i < 944 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 928 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_944 : ∀ i, 944 ≤ i → i < 960 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 944 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_960 : ∀ i, 960 ≤ i → i < 976 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 960 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_976 : ∀ i, 976 ≤ i → i < 992 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 976 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_992 : ∀ i, 992 ≤ i → i < 1008 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 992 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1008 : ∀ i, 1008 ≤ i → i < 1024 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1008 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1024 : ∀ i, 1024 ≤ i → i < 1040 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1024 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1040 : ∀ i, 1040 ≤ i → i < 1056 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1040 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1056 : ∀ i, 1056 ≤ i → i < 1072 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1056 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1072 : ∀ i, 1072 ≤ i → i < 1088 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1072 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1088 : ∀ i, 1088 ≤ i → i < 1104 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1088 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1104 : ∀ i, 1104 ≤ i → i < 1120 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1104 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1120 : ∀ i, 1120 ≤ i → i < 1136 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1120 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1136 : ∀ i, 1136 ≤ i → i < 1152 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1136 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1152 : ∀ i, 1152 ≤ i → i < 1168 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1152 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1168 : ∀ i, 1168 ≤ i → i < 1184 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1168 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1184 : ∀ i, 1184 ≤ i → i < 1200 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1184 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1200 : ∀ i, 1200 ≤ i → i < 1216 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1200 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1216 : ∀ i, 1216 ≤ i → i < 1232 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1216 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1232 : ∀ i, 1232 ≤ i → i < 1235 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 3 1232 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 1235 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48)) (range_split (range_split z6_64 z6_80) (range_split z6_96 (range_split z6_112 z6_128)))) (range_split (range_split (range_split z6_144 z6_160) (range_split z6_176 (range_split z6_192 z6_208))) (range_split (range_split z6_224 z6_240) (range_split z6_256 (range_split z6_272 z6_288))))) (range_split (range_split (range_split (range_split z6_304 z6_320) (range_split z6_336 (range_split z6_352 z6_368))) (range_split (range_split z6_384 z6_400) (range_split z6_416 (range_split z6_432 z6_448)))) (range_split (range_split (range_split z6_464 z6_480) (range_split z6_496 (range_split z6_512 z6_528))) (range_split (range_split z6_544 z6_560) (range_split z6_576 (range_split z6_592 z6_608)))))) (range_split (range_split (range_split (range_split (range_split z6_624 z6_640) (range_split z6_656 z6_672)) (range_split (range_split z6_688 z6_704) (range_split z6_720 (range_split z6_736 z6_752)))) (range_split (range_split (range_split z6_768 z6_784) (range_split z6_800 (range_split z6_816 z6_832))) (range_split (range_split z6_848 z6_864) (range_split z6_880 (range_split z6_896 z6_912))))) (range_split (range_split (range_split (range_split z6_928 z6_944) (range_split z6_960 (range_split z6_976 z6_992))) (range_split (range_split z6_1008 z6_1024) (range_split z6_1040 (range_split z6_1056 z6_1072)))) (range_split (range_split (range_split z6_1088 z6_1104) (range_split z6_1120 (range_split z6_1136 z6_1152))) (range_split (range_split z6_1168 z6_1184) (range_split z6_1200 (range_split z6_1216 z6_1232)))))))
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
private theorem z7_752 : ∀ i, 752 ≤ i → i < 764 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 12 752 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 764 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split z7_0 (range_split z7_16 z7_32)) (range_split z7_48 (range_split z7_64 z7_80))) (range_split (range_split z7_96 (range_split z7_112 z7_128)) (range_split z7_144 (range_split z7_160 z7_176)))) (range_split (range_split (range_split z7_192 (range_split z7_208 z7_224)) (range_split z7_240 (range_split z7_256 z7_272))) (range_split (range_split z7_288 (range_split z7_304 z7_320)) (range_split z7_336 (range_split z7_352 z7_368))))) (range_split (range_split (range_split (range_split z7_384 (range_split z7_400 z7_416)) (range_split z7_432 (range_split z7_448 z7_464))) (range_split (range_split z7_480 (range_split z7_496 z7_512)) (range_split z7_528 (range_split z7_544 z7_560)))) (range_split (range_split (range_split z7_576 (range_split z7_592 z7_608)) (range_split z7_624 (range_split z7_640 z7_656))) (range_split (range_split z7_672 (range_split z7_688 z7_704)) (range_split z7_720 (range_split z7_736 z7_752))))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_0 : ∀ i, 0 ≤ i → i < 16 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_16 : ∀ i, 16 ≤ i → i < 32 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_32 : ∀ i, 32 ≤ i → i < 46 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 14 32 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 46 → Z 8 i = true := (range_split z8_0 (range_split z8_16 z8_32))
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
  scr dom_63 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 9) (h : RunD dom_63 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_63 roots_63 goal_63 10 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_63 goal_63 := by
    have h0 : isConstB dom_63 goal_63 = false := by decide +kernel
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

end S_63

theorem low_63 : Lower dom_63 roots_63 goal_63 10 := S_63.noCircuit

def target (x : Fin 6 → Bool) : Bool := (16755827719602208896 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 3]⟩, ⟨.and, [2, 1]⟩, ⟨.and, [7, 6]⟩, ⟨.or, [6, 1]⟩, ⟨.or, [4, 7]⟩, ⟨.and, [8, 4]⟩, ⟨.or, [10, 5]⟩, ⟨.and, [0, 12]⟩, ⟨.and, [9, 13]⟩, ⟨.or, [11, 14]⟩], 15⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 target 10 :=
  ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

def ptN (r : Nat) : Fin 6 → Bool := fun i => r.testBit i.val

theorem row_data : ∀ r : Fin 64, dom_63.testBit r.val = true →
    roots_63.map (·.testBit r.val) = List.ofFn (ptN r.val) ∧
    goal_63.testBit r.val = target (ptN r.val) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 target t → 10 ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ roots_63, Avail mask256 roots_63 v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates roots_63 hfan 0 roots_63 roots_63 rfl hsup0
  set out := (execN C.gates roots_63).getD C.output 0
  have hout : out &&& dom_63 = goal_63 &&& dom_63 := by
    apply Nat.eq_of_testBit_eq
    intro r
    rw [Nat.testBit_and, Nat.testBit_and]
    cases hd : dom_63.testBit r with
    | false => simp
    | true =>
      simp only [Bool.and_true]
      have hlt : r < 64 := by
        by_contra! bad
        have z := Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : dom_63 < 2 ^ 64)
          (Nat.pow_le_pow_right (by decide : 0 < 2) bad))
        rw [hd] at z
        contradiction
      obtain ⟨raw, truth⟩ := row_data ⟨r, hlt⟩ hd
      have h1 := execN_bit C.gates roots_63 r (by omega) (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [raw] at h2
      have hgd : ((execN C.gates roots_63).map (·.testBit r)).getD C.output false =
          out.testBit r := by
        simp only [out, List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates roots_63)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      exact h2.trans ((hev (ptN r)).trans truth.symm)
  have hav_out : Avail mask256 bank out := by
    by_cases hi : C.output < (execN C.gates roots_63).length
    · exact hsup _ (getD_mem hi)
    · rw [show out = 0 from List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hd63 : dom_63 &&& mask256 = dom_63 := by decide
  have hm256 : mask256 &&& mask256 = mask256 := by decide
  have houtm : (out &&& mask256) &&& dom_63 = goal_63 &&& dom_63 := by
    rw [Nat.and_assoc, Nat.and_comm mask256 dom_63, hd63, hout]
  have hncT : ¬ IsConst dom_63 goal_63 := by unfold IsConst; decide +kernel
  have hnc_m : ¬ IsConst dom_63 (out &&& mask256) := fun hc => hncT (by rcases hc with h0 | h1; exact Or.inl (houtm.symm.trans h0); exact Or.inr (houtm.symm.trans h1))
  have hnc_256 : ¬ IsConst mask256 out := fun hc => hnc_m (by
    rcases hc with h0 | h1
    · exact Or.inl (by rw [h0]; simp)
    · exact Or.inr (by rw [h1, Nat.and_comm, hd63]))
  obtain ⟨s, ws, hs, _, hws, hrun⟩ := reach_to_run hm256 hnc_256 hr hav_out
  have hwsD : ∀ w ∈ ws, Avail dom_63 roots_63 w := fun w hw => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 (hws w hw)
    exact Or.inr ⟨u, hu, by rw [Nat.and_assoc, Nat.and_comm mask256 dom_63, hd63]⟩
  obtain ⟨q, next, hq, hav_q, hqp⟩ := contraction hd63 hd63 hnc_m hrun (show NatReach dom_63 roots_63 0 roots_63 from rfl) hwsD
  have hL := low_63 q next hq (avail_of_eq houtm hav_q)
  show 10 ≤ t
  have : C.gates.length ≤ t := hsz
  omega

end V_meta_77164__k10_aux

theorem V_meta_77164__k10 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16755827719602208896 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16755827719602208896 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  ⟨V_meta_77164__k10_aux.upper, V_meta_77164__k10_aux.lower⟩
end PEqualNP.Outside.V_meta_112855__k11_aux

namespace PEqualNP.Outside.V_meta_112855__k11_aux.GateElimination

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.Helpers

variable {n : ℕ}

theorem getD_snoc_ne {α : Type} (L : List α) (S d : α) (j : ℕ) (h : j ≠ L.length) :
    (L ++ [S]).getD j d = L.getD j d := by
  by_cases hj : j < L.length
  · exact List.getD_append _ _ _ _ hj
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega)]

theorem getD_snoc_eq {α : Type} (L : List α) (S d : α) : (L ++ [S]).getD L.length d = S := by
  simp

def gateSupp (L : List (Finset (Fin n))) (g : Gate) : Finset (Fin n) :=
  (g.inputs.map fun a => L.getD a ∅).foldr (· ∪ ·) ∅

theorem mem_foldr_union (l : List ℕ) (F : ℕ → Finset (Fin n)) (i : Fin n) :
    i ∈ (l.map F).foldr (· ∪ ·) ∅ ↔ ∃ a ∈ l, i ∈ F a := by
  induction l with
  | nil => simp
  | cons b l ih => simp [ih]

theorem mem_gateSupp (L : List (Finset (Fin n))) (g : Gate) (i : Fin n) :
    i ∈ gateSupp L g ↔ ∃ a ∈ g.inputs, i ∈ L.getD a ∅ :=
  mem_foldr_union _ _ _

def suppsFrom (gs : List Gate) (L : List (Finset (Fin n))) : List (Finset (Fin n)) :=
  gs.foldl (fun L g => L ++ [gateSupp L g]) L

def inputSupps (n : ℕ) : List (Finset (Fin n)) := List.ofFn fun i : Fin n => {i}

def Agree (x y : Fin n → Bool) (L : List (Finset (Fin n))) (w w' : List Bool) : Prop :=
  L.length = w.length ∧ w.length = w'.length ∧
    ∀ j : ℕ, (∀ i ∈ L.getD j ∅, x i = y i) → w.getD j false = w'.getD j false

theorem agree_wiresFrom (x y : Fin n → Bool) (gs : List Gate) :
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

theorem agree_inputs (x y : Fin n → Bool) :
    Agree x y (inputSupps n) (List.ofFn x) (List.ofFn y) := by
  refine ⟨by simp [inputSupps], by simp, ?_⟩
  intro j hj
  by_cases hjn : j < n
  · have hx : x ⟨j, hjn⟩ = y ⟨j, hjn⟩ := hj _ (by simp [inputSupps, hjn])
    simp [hjn, hx]
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]

def Cnt (t : ℕ) (L : List (Finset (Fin n))) : Prop :=
  ∀ W : Finset ℕ, (W.biUnion fun j => L.getD j ∅).card ≤ t + W.card

theorem cnt_inputs : Cnt 0 (inputSupps n) := by
  intro W
  refine le_trans Finset.card_biUnion_le ?_
  rw [zero_add, Finset.card_eq_sum_ones]
  apply Finset.sum_le_sum
  intro j _
  by_cases hjn : j < n
  · simp [inputSupps, hjn]
  · rw [List.getD_eq_default _ _ (by simp [inputSupps]; omega)]; simp

theorem cnt_step (t : ℕ) (L : List (Finset (Fin n))) (g : Gate) (hg : g.inputs.length ≤ 2)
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

theorem cnt_suppsFrom (gs : List Gate) : ∀ (t : ℕ) (L : List (Finset (Fin n))),
    (∀ g ∈ gs, Ok g) → Cnt t L → Cnt (t + gs.length) (suppsFrom gs L) := by
  induction gs with
  | nil => intro t L _ h; exact h
  | cons g gs ih =>
    intro t L hok h
    have := ih (t + 1) (L ++ [gateSupp L g]) (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
      (cnt_step t L g (hok g List.mem_cons_self).2 h)
    rw [List.length_cons, show t + (gs.length + 1) = t + 1 + gs.length by omega]
    exact this

theorem dep_lower (n : ℕ) (f : (Fin n → Bool) → Bool)
    (hdep : ∀ i : Fin n, ∃ x : Fin n → Bool, f (Function.update x i (!x i)) ≠ f x)
    (s : ℕ) (h : HasCircuitSize n f s) : n ≤ s + 1 := by
  obtain ⟨C, ok, hsz, hev⟩ := h
  have hsz' : C.gates.length ≤ s := hsz
  set S := (suppsFrom C.gates (inputSupps n)).getD C.output ∅ with hS
  have hall : ∀ i : Fin n, i ∈ S := by
    intro i
    by_contra hi
    obtain ⟨x, hx⟩ := hdep i
    apply hx
    have hag := (agree_wiresFrom (Function.update x i (!x i)) x C.gates _ _ _
      (agree_inputs _ _)).2.2 C.output (by
        intro k hk
        have : k ≠ i := fun e => hi (e ▸ hk)
        simp [Function.update_of_ne this])
    rw [← hev, ← hev]
    exact hag
  have hcard : S.card = n := by
    rw [Finset.eq_univ_of_forall hall]; simp
  have hc := cnt_suppsFrom C.gates 0 (inputSupps n) ok cnt_inputs {C.output}
  simp only [Finset.singleton_biUnion, Finset.card_singleton, zero_add] at hc
  rw [← hS, hcard] at hc
  omega

end PEqualNP.Outside.V_meta_112855__k11_aux.GateElimination

namespace PEqualNP.Outside.V_meta_112855__k11_aux.GateElimination

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.Helpers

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

inductive Stat : Type
  | const (c : Bool)
  | wire (j : ℕ)

def Stat.val (w : List Bool) : Stat → Bool
  | Stat.const c => c
  | Stat.wire j => w.getD j false

def Stat.Valid (m : ℕ) : Stat → Prop
  | Stat.const _ => True
  | Stat.wire j => j < m

def simpNot (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Stat.const true)
  | Stat.const c :: _ => (none, Stat.const (!c))
  | Stat.wire j :: _ => (some ⟨GateOp.not, [j]⟩, Stat.wire m)

def simpAnd (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Stat.const true)
  | [Stat.const c] => (none, Stat.const c)
  | [Stat.wire j] => (none, Stat.wire j)
  | [Stat.const c, Stat.const d] => (none, Stat.const (c && d))
  | [Stat.const c, Stat.wire j] => (none, bif c then Stat.wire j else Stat.const false)
  | [Stat.wire j, Stat.const c] => (none, bif c then Stat.wire j else Stat.const false)
  | [Stat.wire j, Stat.wire k] => (some ⟨GateOp.and, [j, k]⟩, Stat.wire m)
  | _ => (none, Stat.const false)

def simpOr (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Stat.const false)
  | [Stat.const c] => (none, Stat.const c)
  | [Stat.wire j] => (none, Stat.wire j)
  | [Stat.const c, Stat.const d] => (none, Stat.const (c || d))
  | [Stat.const c, Stat.wire j] => (none, bif c then Stat.const true else Stat.wire j)
  | [Stat.wire j, Stat.const c] => (none, bif c then Stat.const true else Stat.wire j)
  | [Stat.wire j, Stat.wire k] => (some ⟨GateOp.or, [j, k]⟩, Stat.wire m)
  | _ => (none, Stat.const false)

def simplify (op : GateOp) (m : ℕ) (ins : List Stat) : Option Gate × Stat :=
  match op with
  | GateOp.and => simpAnd m ins
  | GateOp.or => simpOr m ins
  | GateOp.not => simpNot m ins
  | _ => (none, Stat.const false)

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

theorem simplify_count (op : GateOp) (m : ℕ) (ins : List Stat)
    (hop : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not) (hlen : ins.length ≤ 2)
    (hnot : op = GateOp.not → ins.length ≤ 1) (hc : ∃ c, Stat.const c ∈ ins) :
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
    (hv : ∀ s ∈ ins, s.Valid w.length) :
    ((simplify op w.length ins).2).Valid (w.length + (simplify op w.length ins).1.toList.length) ∧
    ((simplify op w.length ins).2).val (wiresFrom (simplify op w.length ins).1.toList w)
      = op.eval (ins.map (Stat.val w)) := by
  rcases hop with rfl | rfl | rfl
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩
    · simp [simplify, simpAnd, Stat.Valid, Stat.val, GateOp.eval]
    · cases a <;> simp_all [simplify, simpAnd, Stat.Valid, Stat.val, GateOp.eval, wiresFrom]
    · cases a <;> cases b <;> (try rename_i c e; cases c) <;> (try cases e) <;>
        simp_all [simplify, simpAnd, Stat.Valid, Stat.val, GateOp.eval, wiresFrom]
    · simp at hlen
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩
    · simp [simplify, simpOr, Stat.Valid, Stat.val, GateOp.eval]
    · cases a <;> simp_all [simplify, simpOr, Stat.Valid, Stat.val, GateOp.eval, wiresFrom]
    · cases a <;> cases b <;> (try rename_i c e; cases c) <;> (try cases e) <;>
        simp_all [simplify, simpOr, Stat.Valid, Stat.val, GateOp.eval, wiresFrom]
    · simp at hlen
  · rcases ins with _ | ⟨a, l⟩
    · simp [simplify, simpNot, Stat.Valid, Stat.val, GateOp.eval]
    · cases a <;> simp_all [simplify, simpNot, Stat.Valid, Stat.val, GateOp.eval, wiresFrom]

def elimStep (n : ℕ) (acc : List Stat × List Gate) (g : Gate) : List Stat × List Gate :=
  (acc.1 ++ [(simplify g.op (n + acc.2.length)
      (g.inputs.map fun i => acc.1.getD i (Stat.const false))).2],
    acc.2 ++ (simplify g.op (n + acc.2.length)
      (g.inputs.map fun i => acc.1.getD i (Stat.const false))).1.toList)

def elim (n : ℕ) (gs : List Gate) (acc : List Stat × List Gate) : List Stat × List Gate :=
  gs.foldl (elimStep n) acc

theorem getD_snoc_len {α : Type} (L : List α) (S d : α) (k : ℕ) (h : L.length = k) :
    (L ++ [S]).getD k d = S := by
  subst h; simp

theorem elim_getD (n k : ℕ) (d : Stat) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    k < acc.1.length → (elim n gs acc).1.getD k d = acc.1.getD k d := by
  induction gs with
  | nil => intro acc _; rfl
  | cons g gs ih =>
    intro acc hk
    have h3 : elim n (g :: gs) acc = elim n gs (elimStep n acc g) := rfl
    rw [h3, ih (elimStep n acc g) (by simp [elimStep]; omega)]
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
        (g.inputs.map fun i => acc.1.getD i (Stat.const false))).1
      omega
    have h3 : elim n (g :: gs) acc = elim n gs (elimStep n acc g) := rfl
    rw [h3, List.length_cons]; omega

theorem elim_len_lt (n k : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (∀ g ∈ gs, NOk g) → k < acc.1.length → (∃ c, acc.1.getD k (Stat.const false) = Stat.const c) →
    (∃ g ∈ gs, k ∈ g.inputs) → (elim n gs acc).2.length + 1 ≤ acc.2.length + gs.length := by
  induction gs with
  | nil => intro acc _ _ _ h; obtain ⟨g, hg, _⟩ := h; simp at hg
  | cons g gs ih =>
    intro acc hok hk hc hex
    have h3 : elim n (g :: gs) acc = elim n gs (elimStep n acc g) := rfl
    rw [h3, List.length_cons]
    by_cases hkg : k ∈ g.inputs
    · obtain ⟨c, hc⟩ := hc
      have hnok := hok g List.mem_cons_self
      have hnone : (simplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Stat.const false))).1 = none := by
        apply simplify_count
        · exact hnok.1.1
        · simpa using hnok.1.2
        · intro h; simpa using hnok.2 h
        · exact ⟨c, List.mem_map.2 ⟨k, hkg, hc⟩⟩
      have h2 : (elimStep n acc g).2.length = acc.2.length := by
        show (acc.2 ++ (simplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Stat.const false))).1.toList).length = _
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
          (g.inputs.map fun i => acc.1.getD i (Stat.const false))).1
        omega
      omega

theorem Stat.valid_mono {m m' : ℕ} (h : m ≤ m') : ∀ s : Stat, s.Valid m → s.Valid m'
  | Stat.const _, _ => trivial
  | Stat.wire _, hj => lt_of_lt_of_le hj h

theorem Stat.val_append (w t : List Bool) : ∀ s : Stat, s.Valid w.length →
    s.val (w ++ t) = s.val w
  | Stat.const _, _ => rfl
  | Stat.wire _, hj => List.getD_append _ _ _ _ hj

def Inv (n : ℕ) (y : List Bool) (w : List Bool) (acc : List Stat × List Gate) : Prop :=
  acc.1.length = w.length ∧ ∀ i : ℕ,
    (acc.1.getD i (Stat.const false)).Valid (n + acc.2.length) ∧
    (acc.1.getD i (Stat.const false)).val (wiresFrom acc.2 y) = w.getD i false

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
    set ins := g.inputs.map fun i => acc.1.getD i (Stat.const false) with hins
    have hgok := hok g List.mem_cons_self
    have hs := simplify_sound g.op hgok.1 w' ins (by simpa [hins] using hgok.2)
      (by
        intro s hs
        obtain ⟨a, _, rfl⟩ := List.mem_map.1 hs
        rw [lw']; exact (hi a).1)
    rw [lw'] at hs
    set r := simplify g.op (n + acc.2.length) ins with hr
    have hvals : ins.map (Stat.val w') = g.inputs.map fun i => w.getD i false := by
      rw [hins, List.map_map]
      apply List.map_congr_left
      intro a _
      exact (hi a).2
    have hnew : wiresFrom (acc.2 ++ r.1.toList) y = wiresFrom r.1.toList w' := by
      rw [wiresFrom_append]
    obtain ⟨t, ht, htl⟩ := wiresFrom_prefix r.1.toList w'
    refine ⟨by simp [elimStep, hl], ?_⟩
    intro i
    show ((acc.1 ++ [r.2]).getD i (Stat.const false)).Valid (n + (acc.2 ++ r.1.toList).length) ∧
      ((acc.1 ++ [r.2]).getD i (Stat.const false)).val (wiresFrom (acc.2 ++ r.1.toList) y) = _
    rw [hnew, List.length_append, ← Nat.add_assoc]
    by_cases hil : i = acc.1.length
    · subst hil
      rw [getD_snoc_eq, hl, getD_snoc_eq]
      exact ⟨hs.1, by rw [hs.2, hvals]⟩
    · rw [getD_snoc_ne _ _ _ _ hil, getD_snoc_ne _ _ _ _ (by omega)]
      refine ⟨Stat.valid_mono (by omega) _ (hi i).1, ?_⟩
      rw [ht, Stat.val_append _ _ _ (by rw [lw']; exact (hi i).1)]
      exact (hi i).2

def initStats (n : ℕ) (b : Bool) : List Stat :=
  List.ofFn (fun i : Fin n => Stat.wire i) ++ [Stat.const b]

theorem inv_init (n : ℕ) (b : Bool) (y : Fin n → Bool) :
    Inv n (List.ofFn y) (List.ofFn y ++ [b]) (initStats n b, []) := by
  refine ⟨by simp [initStats], ?_⟩
  intro i
  have l1 : (List.ofFn (fun i : Fin n => Stat.wire i)).length = n := by simp
  have l2 : (List.ofFn y).length = n := by simp
  by_cases hin : i = n
  · subst hin
    simp only [initStats]
    rw [getD_snoc_len _ _ _ _ l1, getD_snoc_len _ _ _ _ l2]
    exact ⟨trivial, rfl⟩
  · simp only [initStats]
    rw [getD_snoc_ne _ _ _ _ (by omega), getD_snoc_ne _ _ _ _ (by omega)]
    by_cases hlt : i < n
    · simp [hlt, Stat.Valid, Stat.val, wiresFrom]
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

theorem gate_elim (n : ℕ) (f : (Fin (n + 1) → Bool) → Bool) (b : Bool) (s : ℕ)
    (hdep : ∃ x : Fin (n + 1) → Bool, f (Function.update x (Fin.last n) (!x (Fin.last n))) ≠ f x)
    (hnc : ∃ y y' : Fin n → Bool, f (Fin.snoc y b) ≠ f (Fin.snoc y' b))
    (h : HasCircuitSize (n + 1) f (s + 1)) :
    HasCircuitSize n (fun y : Fin n → Bool => f (Fin.snoc y b)) s := by
  obtain ⟨C, ok, hsz, hev⟩ := h
  have hsz' : C.gates.length ≤ s + 1 := hsz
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
      (acc.1.getD C.output (Stat.const false)).val (wiresFrom acc.2 (List.ofFn y))
        = f (Fin.snoc y b) := by
    intro y
    rw [((hinv y).2 C.output).2, hevg]
  have hvalid : (acc.1.getD C.output (Stat.const false)).Valid (n + acc.2.length) := by
    obtain ⟨y, _, _⟩ := hnc
    exact ((hinv y).2 C.output).1
  cases hst : acc.1.getD C.output (Stat.const false) with
  | const c =>
    exfalso
    obtain ⟨y, y', hne⟩ := hnc
    apply hne
    rw [← hval y, ← hval y', hst]; rfl
  | wire j =>
    have hlen : acc.2.length ≤ s := by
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
          have hb : (initStats n b).getD n (Stat.const false) = Stat.const b :=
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
    refine ⟨⟨acc.2, j⟩, elim_ok n gs _ (by simp), hlen, ?_⟩
    intro y
    have := hval y
    rw [hst] at this
    exact this

end PEqualNP.Outside.V_meta_112855__k11_aux.GateElimination

namespace PEqualNP.Outside.V_meta_112855__k11_aux.GateRelabel

open PEqualNP.Outside.V_meta_112855__k11_aux.GateElimination

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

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

theorem rel_step (n m : ℕ) (π : Fin n → Fin m) (W W' : List Bool) (g : Gate)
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

theorem rel_fold (n m : ℕ) (π : Fin n → Fin m) (gs : List Gate) :
    ∀ W W' : List Bool, Rel n m π W W' →
      Rel n m π (gs.foldl step W) ((gs.map (relGate n m π)).foldl step W') := by
  induction gs with
  | nil => intro W W' h; exact h
  | cons g gs ih =>
    intro W W' h
    exact ih _ _ (rel_step n m π W W' g h)

theorem rel_init (n m : ℕ) (π : Fin n → Fin m) (x : Fin m → Bool) :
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

theorem relabel_size {n m : ℕ} (π : Fin n → Fin m) (h : (Fin n → Bool) → Bool) (s : ℕ)
    (hc : HasCircuitSize n h s) : HasCircuitSize m (fun x => h (x ∘ π)) s := by
  obtain ⟨C, ok, hsz, hev⟩ := hc
  refine ⟨relabel n m π C, ?_, ?_, ?_⟩
  · intro g hg
    obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 hg
    exact ⟨(ok g0 hg0).1, by simpa [relGate] using (ok g0 hg0).2⟩
  · simpa [relabel, Circuit.size] using hsz
  · intro x
    show _ = h (x ∘ π)
    rw [← hev (x ∘ π)]
    have := (rel_fold n m π C.gates _ _ (rel_init n m π x)).2.2 C.output
    exact this

end PEqualNP.Outside.V_meta_112855__k11_aux.GateRelabel
namespace PEqualNP.Outside.V_meta_112855__k11_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def problem : (Fin 7 → Bool) → Bool := (fun x : Fin 7 → Bool => (340282362878650782583593840383713345536 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x))

def minorFunction : (Fin 6 → Bool) → Bool := (fun x : Fin 6 → Bool => (16755827719602208896 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x))

def wit : Circuit := ⟨[
  ⟨.and, [3, 6]⟩,
  ⟨.or, [1, 7]⟩,
  ⟨.and, [5, 8]⟩,
  ⟨.or, [4, 9]⟩,
  ⟨.or, [5, 6]⟩,
  ⟨.and, [3, 11]⟩,
  ⟨.and, [2, 12]⟩,
  ⟨.or, [0, 5]⟩,
  ⟨.and, [6, 14]⟩,
  ⟨.or, [13, 15]⟩,
  ⟨.and, [10, 16]⟩], 17⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
theorem upper : HasCircuitSize 7 problem 11 :=
  ⟨wit, by simp [wit, FanInTwo], by decide, by decide +kernel⟩

def wireOrder0 : Fin 7 → Fin 7 := ![6, 5, 3, 2, 4, 0, 1]

def reordered0 (x : Fin 7 → Bool) : Bool := problem (x ∘ wireOrder0)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
theorem cofactor_correct0 :
    ∀ y : Fin 6 → Bool, reordered0 (Fin.snoc y false) = minorFunction y := by
  decide +kernel

set_option maxRecDepth 20000 in
theorem fixed_input_matters0 :
    ∃ x : Fin 7 → Bool, reordered0 (Function.update x (Fin.last 6) (!x (Fin.last 6))) ≠ reordered0 x := by
  exact ⟨![false, true, false, false, true, false, false], by decide +kernel⟩

set_option maxRecDepth 20000 in
theorem cofactor_nonconstant0 : ∃ y y' : Fin 6 → Bool,
    reordered0 (Fin.snoc y false) ≠ reordered0 (Fin.snoc y' false) := by
  exact ⟨![true, true, true, false, false, false], ![false, false, false, false, false, false], by decide +kernel⟩

theorem restrictCircuit0 (t : Nat) (h : HasCircuitSize 7 problem t) (short : t < 11) :
    HasCircuitSize 6 minorFunction 9 := by
  obtain ⟨C, legal, size, correct⟩ := GateRelabel.relabel_size wireOrder0 problem t h
  have bounded : HasCircuitSize 7 reordered0 (9 + 1) :=
    ⟨C, legal, by omega, correct⟩
  obtain ⟨D, ok, len, computes⟩ :=
    GateElimination.gate_elim 6 reordered0 false 9 fixed_input_matters0 cofactor_nonconstant0 bounded
  exact ⟨D, ok, len, fun y => (computes y).trans (cofactor_correct0 y)⟩

theorem optimum (t : Nat) (h : HasCircuitSize 7 problem t) : 11 ≤ t := by
  by_contra! short
  have small := restrictCircuit0 t h short
  have impossible := V_meta_77164__k10.2 9 small
  omega

end PEqualNP.Outside.V_meta_112855__k11_aux

theorem PEqualNP.Outside.V_meta_112855__k11 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282362878650782583593840383713345536 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282362878650782583593840383713345536 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t) := by
  exact ⟨PEqualNP.Outside.V_meta_112855__k11_aux.upper, PEqualNP.Outside.V_meta_112855__k11_aux.optimum⟩
