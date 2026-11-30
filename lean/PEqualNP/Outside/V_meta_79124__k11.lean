import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_79124__k11_aux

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

theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl

def dom_x0_1_x1_1 : Nat := 0x8888888888888888
def roots_x0_1_x1_1 : List Nat := [0x8080808080808080, 0x8800880088008800, 0x8888000088880000, 0x8888888800000000]
def goal_x0_1_x1_1 : Nat := 0x8888888088808000
def dom_x0_1 : Nat := 0xaaaaaaaaaaaaaaaa
def roots_x0_1 : List Nat := [0x8888888888888888, 0xa0a0a0a0a0a0a0a0, 0xaa00aa00aa00aa00, 0xaaaa0000aaaa0000, 0xaaaaaaaa00000000]
def goal_x0_1 : Nat := 0xaaa8aa80aaa0a000
def dom_x1_1 : Nat := 0xcccccccccccccccc
def roots_x1_1 : List Nat := [0x8888888888888888, 0xc0c0c0c0c0c0c0c0, 0xcc00cc00cc00cc00, 0xcccc0000cccc0000, 0xcccccccc00000000]
def goal_x1_1 : Nat := 0xccc8c8c0ccc0c000
def dom_x0_1_x5_1 : Nat := 0xaaaaaaaa00000000
def roots_x0_1_x5_1 : List Nat := [0x8888888800000000, 0xa0a0a0a000000000, 0xaa00aa0000000000, 0xaaaa000000000000]
def goal_x0_1_x5_1 : Nat := 0xaaa8aa8000000000
def dom_x1_1_x5_1 : Nat := 0xcccccccc00000000
def roots_x1_1_x5_1 : List Nat := [0x8888888800000000, 0xc0c0c0c000000000, 0xcc00cc0000000000, 0xcccc000000000000]
def goal_x1_1_x5_1 : Nat := 0xccc8c8c000000000
def dom_x2_0_x5_1 : Nat := 0xf0f0f0f00000000
def roots_x2_0_x5_1 : List Nat := [0xa0a0a0a00000000, 0xc0c0c0c00000000, 0xf000f0000000000, 0xf0f000000000000]
def goal_x2_0_x5_1 : Nat := 0xe080a0000000000
def dom_x3_0_x5_1 : Nat := 0xff00ff00000000
def roots_x3_0_x5_1 : List Nat := [0xaa00aa00000000, 0xcc00cc00000000, 0xf000f000000000, 0xff000000000000]
def goal_x3_0_x5_1 : Nat := 0xe800c000000000
def dom_x4_1_x5_1 : Nat := 0xffff000000000000
def roots_x4_1_x5_1 : List Nat := [0xaaaa000000000000, 0xcccc000000000000, 0xf0f0000000000000, 0xff00000000000000]
def goal_x4_1_x5_1 : Nat := 0xeee8000000000000
def dom_x5_1 : Nat := 0xffffffff00000000
def roots_x5_1 : List Nat := [0xaaaaaaaa00000000, 0xcccccccc00000000, 0xf0f0f0f000000000, 0xff00ff0000000000, 0xffff000000000000]
def goal_x5_1 : Nat := 0xeee8eac000000000
def dom_x2_0 : Nat := 0xf0f0f0f0f0f0f0f
def roots_x2_0 : List Nat := [0xa0a0a0a0a0a0a0a, 0xc0c0c0c0c0c0c0c, 0xf000f000f000f00, 0xf0f00000f0f0000, 0xf0f0f0f00000000]
def goal_x2_0 : Nat := 0xe080a000e000000
def dom_x3_0 : Nat := 0xff00ff00ff00ff
def roots_x3_0 : List Nat := [0xaa00aa00aa00aa, 0xcc00cc00cc00cc, 0xf000f000f000f0, 0xff000000ff0000, 0xff00ff00000000]
def goal_x3_0 : Nat := 0xe800c000e00000
def dom_x0_0 : Nat := 0x5555555555555555
def roots_x0_0 : List Nat := [0x4444444444444444, 0x5050505050505050, 0x5500550055005500, 0x5555000055550000, 0x5555555500000000]
def goal_x0_0 : Nat := 0x4440404044404000
def dom_x1_0 : Nat := 0x3333333333333333
def roots_x1_0 : List Nat := [0x2222222222222222, 0x3030303030303030, 0x3300330033003300, 0x3333000033330000, 0x3333333300000000]
def goal_x1_0 : Nat := 0x2220220022202000
def dom_x4_0 : Nat := 0xffff0000ffff
def roots_x4_0 : List Nat := [0xaaaa0000aaaa, 0xcccc0000cccc, 0xf0f00000f0f0, 0xff000000ff00, 0xffff00000000]
def goal_x4_0 : Nat := 0xeac00000e000
def dom_x4_1 : Nat := 0xffff0000ffff0000
def roots_x4_1 : List Nat := [0xaaaa0000aaaa0000, 0xcccc0000cccc0000, 0xf0f00000f0f00000, 0xff000000ff000000, 0xffff000000000000]
def goal_x4_1 : Nat := 0xeee80000eee00000
def dom_x5_0 : Nat := 0xffffffff
def roots_x5_0 : List Nat := [0xaaaaaaaa, 0xcccccccc, 0xf0f0f0f0, 0xff00ff00, 0xffff0000]
def goal_x5_0 : Nat := 0xeee0e000
def dom_63 : Nat := 0xffffffffffffffff
def roots_63 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
def goal_63 : Nat := 0xeee8eac0eee0e000

namespace S_x0_1_x1_1
def pairsG : List (Nat × Nat) := [(7, 15), (7, 23), (7, 39), (11, 15), (11, 27), (11, 43), (19, 23), (19, 27), (19, 51), (35, 39), (35, 43), (35, 51), (7, 27), (7, 43), (7, 51), (11, 23), (11, 39), (11, 51), (19, 15), (19, 39), (19, 43), (35, 15), (35, 23), (35, 27)]
def r1sG : List Nat := [7, 7, 7, 11, 11, 11, 19, 19, 19, 35, 35, 35, 7, 7, 7, 11, 11, 11, 19, 19, 19, 35, 35, 35]
def r2sG : List Nat := [15, 23, 39, 15, 27, 43, 23, 27, 51, 39, 43, 51, 27, 43, 51, 23, 39, 51, 15, 39, 43, 15, 23, 27]
def mpG : Nat := 0xffffff
def pool6G : List Nat := [38513159114535, 20920972021527, 20938556123931, 38530271612715]
def xsM : List Nat := roots_x0_1_x1_1.map (· &&& dom_x0_1_x1_1)
def goalM : Nat := goal_x0_1_x1_1 &&& dom_x0_1_x1_1
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x8888888800000000888888008888880088888080888880808888808080808080888800008888000088880000808000008888000000000000888088808880888088808800888088008800880088008800808080808080808080808080800080008080000080800000008800880088008800008888000088880000000088888888
  | 0, 1 => 0x888888888888000088888888888088808888888888008800888888888800000088888888808080808888888880800000
  | _, _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 256) (i / 16 % 16)) 64 (i % 16)
def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x38038038038007007000000000000fc7fc7e3fe3f1ff1ff
  | 0, 1 => 0xe00e001f81f81c71c70070071c01c000000000000003f03f
  | 0, 2 => 0xfc0fc0e3fe3fe38e38e00e00e07e07e00e00
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf4b4fbb434b96d824f2d020d4080424bcb463d262de490db
  | 0, 1 => 0x1b6f24f6fdfbefdbdf6fcb4fc2d9d242c942024900fdb6ff
  | 0, 2 => 0xdbfff6ffffffbf7fbd9b7fb47fef6f5bef66
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 24 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 24 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat := if i < 22 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireSAt (i : Nat) : Nat := if i < 22 then wireAt i else 0
def wireDOK (i : Nat) : Bool := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 22 0 = true := by decide +kernel
theorem wireDAt_eq (i : Nat) : wireDAt i = (let w := if i < 22 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt; split
  · next hi => have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega); simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h; simp [h.1, h.2]
  · simp [projBit_zero]
def NN : Nat → Nat
  | 3 => 4
  | 4 => 12
  | 5 => 7
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x21da8d37214daf2b181c4c970754cb33
  | 4, 0 => 0x7c11be0c463159fa45ad752341fb19893769edac3586ed5f322af2b5308e67c4170f6d51168c3473166ac39708914266
  | 5, 0 => 0x66ca3ee9463159fa45ad7523425c5b95322af2b51d9bad00166ac397
  | 6, 0 => 0x45ad7523
  | _, _ => 0
def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def stateW : Nat → Nat
  | 3 => 24
  | 4 => 29
  | 5 => 29
  | 6 => 24
  | _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x7b9a84055863041a638acc44
  | 4, 0, 0 => 0xa3d662acdeb31540f598a8092cc548bd6832bd6a31562f598aa07ace54055262a55ed31540b314080794414
  | 5, 0, 0 => 0x3d6628566f598aa07acc547ad262ac5eb3155eb3146a0598a04
  | 6, 0, 0 => 0x7acc54
  | _, _, _ => 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 5 0) :: stateWiresD n (ids >>> 5)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 5 0) :: stateWiresS n (ids >>> 5)
theorem stateWiresD_eq (n ids : Nat) : stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp only [stateWiresD, stateWiresS, List.map_cons, wireDAt_eq, wireSAt, ih]
def SD (s j : Nat) : List (Nat × Nat × Nat) := let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16); stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat := let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16); stateWiresS (packed &&& 15) (packed >>> 4)
theorem SD_eq (s j : Nat) : SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := stateWiresD_eq _ _
def idxH (s h : Nat) : Nat := bsr (htAt s) h 5 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 2654435769 zs)
def CN : Nat → Nat
  | _ => 0
def CH : Nat → Nat → Nat
  | _, _ => 0
def CV : Nat → Nat → Nat
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 2 0 (CN s)
def checkCutByIdx (_s : Nat) (_ws : List Nat) (_hint : Nat) : Bool := false
def cutHitH (s h : Nat) (ws : List Nat) : Bool := let i := cidxH s h; decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 52 (i % 32))
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 2654435769 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 2654435769 ys) ys = true) : ¬ RunD dom_x0_1_x1_1 goalM u ys := by
  simp [cutHitH, checkCutByIdx] at h
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_x0_1_x1_1 goalM u ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := [[(0xffff0000, 16)], [(0xff000000ff00, 8)], [(0xff000000ff00, 8), (0xffff0000, 16)], [(0xff00ff00, 24), (0xffff0000, 16)], [(0xff00ff00, 24)], [(0xf000f000f000f0, 4)], [(0xf000f000f000f0, 4), (0xffff0000, 16)], [(0xf000f000f000f0, 4), (0xff000000ff00, 8)], [(0xf000f000f000f0, 4), (0xff000000ff00, 8), (0xffff0000, 16)], [(0xf000f000f000f0, 4), (0xff00ff00, 24), (0xffff0000, 16)], [(0xf000f000f000f0, 4), (0xff00ff00, 24)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_x0_1_x1_1 == dom_x0_1_x1_1) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 2654435769 zs symsG zs (hk 2654435769 zs)
theorem ori_ok {u ys} (h : RunD dom_x0_1_x1_1 goalM u ys) : RunD dom_x0_1_x1_1 goalM u (ori ys) := pickMin_runD 2654435769 ys h symsG ys (hk 2654435769 ys) symsG_ok h
def Z (s : Nat) := bar dom_x0_1_x1_1 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 2654435769 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 4 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 4 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 12 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 12 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 7 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 7 0 = true)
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
def RootG (s : Nat) : Bool := scr dom_x0_1_x1_1 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 3 = true := by decide +kernel
set_option maxRecDepth 40000 in
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
set_option maxRecDepth 40000 in
theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_x0_1_x1_1 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr; rw [Bool.or_eq_true, Bool.or_eq_true] at hr
  rcases hr with (hscr | hcut) | hf
  · have hno := scr_no pool6G h; rw [hscr] at hno; contradiction
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
set_option maxRecDepth 40000 in
theorem noCircuit : Lower dom_x0_1_x1_1 roots_x0_1_x1_1 goal_x0_1_x1_1 7 := by
  intro p bank hr ha; by_contra! hsmall
  have hnc : ¬ IsConst dom_x0_1_x1_1 goal_x0_1_x1_1 := by
    have h0 : isConstB dom_x0_1_x1_1 goal_x0_1_x1_1 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]; exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction
end S_x0_1_x1_1
theorem low_x0_1_x1_1 : Lower dom_x0_1_x1_1 roots_x0_1_x1_1 goal_x0_1_x1_1 7 := S_x0_1_x1_1.noCircuit

theorem low_x0_1 : Lower dom_x0_1 roots_x0_1 goal_x0_1 8 :=
  lower_slice (d := dom_x0_1) (dSub := dom_x0_1_x1_1) (T := goal_x0_1) (TSub := goal_x0_1_x1_1) (L := 7)
    (roots := roots_x0_1) (rootsSub := roots_x0_1_x1_1)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x8888888888888888, 37, 39)]
    (by decide +kernel) (by decide +kernel) low_x0_1_x1_1

theorem low_x1_1 : Lower dom_x1_1 roots_x1_1 goal_x1_1 8 :=
  lower_slice (d := dom_x1_1) (dSub := dom_x0_1_x1_1) (T := goal_x1_1) (TSub := goal_x0_1_x1_1) (L := 7)
    (roots := roots_x1_1) (rootsSub := roots_x0_1_x1_1)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x8888888888888888, 42, 43)]
    (by decide +kernel) (by decide +kernel) low_x0_1_x1_1

namespace S_x0_1_x5_1
def pairsG : List (Nat × Nat) := [(33, 41), (35, 39), (35, 43), (35, 51), (37, 39), (37, 45), (37, 53), (49, 51), (49, 53), (49, 57), (35, 41), (35, 53), (37, 41), (37, 51), (49, 39), (49, 41)]
def r1sG : List Nat := [33, 35, 35, 35, 37, 37, 37, 49, 49, 49, 35, 35, 37, 37, 49, 49]
def r2sG : List Nat := [41, 39, 43, 51, 39, 45, 53, 51, 53, 57, 41, 53, 41, 51, 39, 41]
def mpG : Nat := 0xffff
def pool6G : List Nat := []
def xsM : List Nat := roots_x0_1_x5_1.map (· &&& dom_x0_1_x5_1)
def goalM : Nat := goal_x0_1_x5_1 &&& dom_x0_1_x5_1
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaaaaaa0000000000aaaa000000000000aaa0aaa000000000aa88aa8800000000aa00aa0000000000a0a0a0a0000000008888888800000000
  | _, _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 256) (i / 16 % 16)) 64 (i % 16)
def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xc380c38030700c0e000030700c0e
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xbfed2bc8df77f6bf96254972609e
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 16 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 16 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat := if i < 7 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireSAt (i : Nat) : Nat := if i < 7 then wireAt i else 0
def wireDOK (i : Nat) : Bool := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 7 0 = true := by decide +kernel
theorem wireDAt_eq (i : Nat) : wireDAt i = (let w := if i < 7 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt; split
  · next hi => have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega); simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h; simp [h.1, h.2]
  · simp [projBit_zero]
def NN : Nat → Nat
  | 2 => 1
  | 3 => 2
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0x211f8e96
  | 3, 0 => 0xabbd0098903d8f92
  | 4, 0 => 0xabbd0098
  | _, _ => 0
def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def stateW : Nat → Nat
  | 2 => 13
  | 3 => 16
  | 4 => 16
  | _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0x1633
  | 3, 0, 0 => 0xa884c884
  | 4, 0, 0 => 0xa884
  | _, _, _ => 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 3 0) :: stateWiresD n (ids >>> 3)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 3 0) :: stateWiresS n (ids >>> 3)
theorem stateWiresD_eq (n ids : Nat) : stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp only [stateWiresD, stateWiresS, List.map_cons, wireDAt_eq, wireSAt, ih]
def SD (s j : Nat) : List (Nat × Nat × Nat) := let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16); stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat := let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16); stateWiresS (packed &&& 15) (packed >>> 4)
theorem SD_eq (s j : Nat) : SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := stateWiresD_eq _ _
def idxH (s h : Nat) : Nat := bsr (htAt s) h 2 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 2654435769 zs)
def CN : Nat → Nat
  | _ => 0
def CH : Nat → Nat → Nat
  | _, _ => 0
def CV : Nat → Nat → Nat
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 2 0 (CN s)
def checkCutByIdx (_s : Nat) (_ws : List Nat) (_hint : Nat) : Bool := false
def cutHitH (s h : Nat) (ws : List Nat) : Bool := let i := cidxH s h; decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 52 (i % 32))
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 2654435769 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 2654435769 ys) ys = true) : ¬ RunD dom_x0_1_x5_1 goalM u ys := by
  simp [cutHitH, checkCutByIdx] at h
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_x0_1_x5_1 goalM u ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := [[(0xf0f00000f0f0, 12)], [(0xc0c0c0c0c0c0c0c, 2)], [(0xc0c0c0c0c0c0c0c, 2), (0xf0f00000f0f0, 12)], [(0xcccc0000cccc, 14), (0xf0f00000f0f0, 12)], [(0xcccc0000cccc, 14)], [(0xaaaaaaaa, 31)], [(0xaaaaaaaa, 31), (0xf0f00000f0f0, 12)], [(0xaaaaaaaa, 31), (0xc0c0c0c0c0c0c0c, 2)], [(0xaaaaaaaa, 31), (0xc0c0c0c0c0c0c0c, 2), (0xf0f00000f0f0, 12)], [(0xaaaaaaaa, 31), (0xcccc0000cccc, 14), (0xf0f00000f0f0, 12)], [(0xaaaaaaaa, 31), (0xcccc0000cccc, 14)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_x0_1_x5_1 == dom_x0_1_x5_1) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 2654435769 zs symsG zs (hk 2654435769 zs)
theorem ori_ok {u ys} (h : RunD dom_x0_1_x5_1 goalM u ys) : RunD dom_x0_1_x5_1 goalM u (ori ys) := pickMin_runD 2654435769 ys h symsG ys (hk 2654435769 ys) symsG_ok h
def Z (s : Nat) := bar dom_x0_1_x5_1 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 2654435769 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 1 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 2 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 4) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool := scr dom_x0_1_x5_1 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel
set_option maxRecDepth 40000 in
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
set_option maxRecDepth 40000 in
theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_x0_1_x5_1 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr; rw [Bool.or_eq_true, Bool.or_eq_true] at hr
  rcases hr with (hscr | hcut) | hf
  · have hno := scr_no pool6G h; rw [hscr] at hno; contradiction
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
set_option maxRecDepth 40000 in
theorem noCircuit : Lower dom_x0_1_x5_1 roots_x0_1_x5_1 goal_x0_1_x5_1 5 := by
  intro p bank hr ha; by_contra! hsmall
  have hnc : ¬ IsConst dom_x0_1_x5_1 goal_x0_1_x5_1 := by
    have h0 : isConstB dom_x0_1_x5_1 goal_x0_1_x5_1 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]; exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction
end S_x0_1_x5_1
theorem low_x0_1_x5_1 : Lower dom_x0_1_x5_1 roots_x0_1_x5_1 goal_x0_1_x5_1 5 := S_x0_1_x5_1.noCircuit

namespace S_x1_1_x5_1
def pairsG : List (Nat × Nat) := [(34, 38), (35, 39), (35, 43), (35, 51), (42, 43), (42, 46), (42, 58), (50, 51), (50, 54), (50, 58), (35, 38), (35, 58), (42, 38), (42, 51), (50, 38), (50, 43)]
def r1sG : List Nat := [34, 35, 35, 35, 42, 42, 42, 50, 50, 50, 35, 35, 42, 42, 50, 50]
def r2sG : List Nat := [38, 39, 43, 51, 43, 46, 58, 51, 54, 58, 38, 58, 38, 51, 38, 43]
def mpG : Nat := 0xffff
def pool6G : List Nat := []
def xsM : List Nat := roots_x1_1_x5_1.map (· &&& dom_x1_1_x5_1)
def goalM : Nat := goal_x1_1_x5_1 &&& dom_x1_1_x5_1
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xccccc0c000000000cccc000000000000ccc0ccc000000000cc00cc0000000000c0c0c0c0000000008888888800000000
  | _, _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 256) (i / 16 % 16)) 64 (i % 16)
def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xc380c3803070307000000c0e
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x7feb2bc8df778a745523a09e
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 16 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 16 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat := if i < 6 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireSAt (i : Nat) : Nat := if i < 6 then wireAt i else 0
def wireDOK (i : Nat) : Bool := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 6 0 = true := by decide +kernel
theorem wireDAt_eq (i : Nat) : wireDAt i = (let w := if i < 6 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt; split
  · next hi => have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega); simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h; simp [h.1, h.2]
  · simp [projBit_zero]
def NN : Nat → Nat
  | 2 => 1
  | 3 => 2
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0x36d7f6ea
  | 3, 0 => 0x4c160f0f1945ec11
  | 4, 0 => 0x1945ec11
  | _, _ => 0
def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def stateW : Nat → Nat
  | 2 => 13
  | 3 => 16
  | 4 => 16
  | _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0x1583
  | 3, 0, 0 => 0x8c848884
  | 4, 0, 0 => 0x8884
  | _, _, _ => 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 3 0) :: stateWiresD n (ids >>> 3)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 3 0) :: stateWiresS n (ids >>> 3)
theorem stateWiresD_eq (n ids : Nat) : stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp only [stateWiresD, stateWiresS, List.map_cons, wireDAt_eq, wireSAt, ih]
def SD (s j : Nat) : List (Nat × Nat × Nat) := let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16); stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat := let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16); stateWiresS (packed &&& 15) (packed >>> 4)
theorem SD_eq (s j : Nat) : SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := stateWiresD_eq _ _
def idxH (s h : Nat) : Nat := bsr (htAt s) h 2 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 2654435769 zs)
def CN : Nat → Nat
  | _ => 0
def CH : Nat → Nat → Nat
  | _, _ => 0
def CV : Nat → Nat → Nat
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 2 0 (CN s)
def checkCutByIdx (_s : Nat) (_ws : List Nat) (_hint : Nat) : Bool := false
def cutHitH (s h : Nat) (ws : List Nat) : Bool := let i := cidxH s h; decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 52 (i % 32))
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 2654435769 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 2654435769 ys) ys = true) : ¬ RunD dom_x1_1_x5_1 goalM u ys := by
  simp [cutHitH, checkCutByIdx] at h
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_x1_1_x5_1 goalM u ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := [[(0xff000000ff00, 8)], [(0xcccccccc, 30)], [(0xcccccccc, 30), (0xff000000ff00, 8)], [(0xaa00aa00aa00aa, 7)], [(0xaa00aa00aa00aa, 7), (0xff000000ff00, 8)], [(0xaa00aa00aa00aa, 7), (0xcccccccc, 30)], [(0xaa00aa00aa00aa, 7), (0xcccccccc, 30), (0xff000000ff00, 8)], [(0xaaaa0000aaaa, 15), (0xff000000ff00, 8)], [(0xaaaa0000aaaa, 15)], [(0xaaaa0000aaaa, 15), (0xcccccccc, 30), (0xff000000ff00, 8)], [(0xaaaa0000aaaa, 15), (0xcccccccc, 30)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_x1_1_x5_1 == dom_x1_1_x5_1) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 2654435769 zs symsG zs (hk 2654435769 zs)
theorem ori_ok {u ys} (h : RunD dom_x1_1_x5_1 goalM u ys) : RunD dom_x1_1_x5_1 goalM u (ori ys) := pickMin_runD 2654435769 ys h symsG ys (hk 2654435769 ys) symsG_ok h
def Z (s : Nat) := bar dom_x1_1_x5_1 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 2654435769 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 1 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 2 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 4) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool := scr dom_x1_1_x5_1 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel
set_option maxRecDepth 40000 in
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
set_option maxRecDepth 40000 in
theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_x1_1_x5_1 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr; rw [Bool.or_eq_true, Bool.or_eq_true] at hr
  rcases hr with (hscr | hcut) | hf
  · have hno := scr_no pool6G h; rw [hscr] at hno; contradiction
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
set_option maxRecDepth 40000 in
theorem noCircuit : Lower dom_x1_1_x5_1 roots_x1_1_x5_1 goal_x1_1_x5_1 5 := by
  intro p bank hr ha; by_contra! hsmall
  have hnc : ¬ IsConst dom_x1_1_x5_1 goal_x1_1_x5_1 := by
    have h0 : isConstB dom_x1_1_x5_1 goal_x1_1_x5_1 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]; exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction
end S_x1_1_x5_1
theorem low_x1_1_x5_1 : Lower dom_x1_1_x5_1 roots_x1_1_x5_1 goal_x1_1_x5_1 5 := S_x1_1_x5_1.noCircuit

namespace S_x2_0_x5_1
def pairsG : List (Nat × Nat) := [(33, 41), (35, 43), (35, 51), (40, 41), (42, 43), (42, 58), (49, 51), (49, 57), (50, 51), (50, 58), (56, 57), (56, 58), (35, 41), (35, 58), (42, 41), (42, 51), (49, 41), (49, 58), (50, 41), (56, 41), (56, 51)]
def r1sG : List Nat := [33, 35, 35, 40, 42, 42, 49, 49, 50, 50, 56, 56, 35, 35, 42, 42, 49, 49, 50, 56, 56]
def r2sG : List Nat := [41, 43, 51, 41, 43, 58, 51, 57, 51, 58, 57, 58, 41, 58, 41, 51, 41, 58, 41, 41, 51]
def mpG : Nat := 0x1fffff
def pool6G : List Nat := []
def xsM : List Nat := roots_x2_0_x5_1.map (· &&& dom_x2_0_x5_1)
def goalM : Nat := goal_x2_0_x5_1 &&& dom_x2_0_x5_1
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f0000000000000f000f00000000000c0c0c0c000000000c0c0000000000000a0a0a0a00000000
  | _, _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 256) (i / 16 % 16)) 64 (i % 16)
def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x1f0fc018cc3804f3360403000330c7
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x12afe40f7ebb12ab7612ab641dd5df
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 24 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 24 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat := if i < 5 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireSAt (i : Nat) : Nat := if i < 5 then wireAt i else 0
def wireDOK (i : Nat) : Bool := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 5 0 = true := by decide +kernel
theorem wireDAt_eq (i : Nat) : wireDAt i = (let w := if i < 5 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt; split
  · next hi => have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega); simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h; simp [h.1, h.2]
  · simp [projBit_zero]
def NN : Nat → Nat
  | 2 => 1
  | 3 => 3
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xe9cde1b0
  | 3, 0 => 0xe9cde1b063c07ebf57388ff5
  | 4, 0 => 0x63c07ebf
  | _, _ => 0
def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def stateW : Nat → Nat
  | 2 => 13
  | 3 => 16
  | 4 => 16
  | _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0xc83
  | 3, 0, 0 => 0xc838d048c84
  | 4, 0, 0 => 0x8d04
  | _, _, _ => 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 3 0) :: stateWiresD n (ids >>> 3)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 3 0) :: stateWiresS n (ids >>> 3)
theorem stateWiresD_eq (n ids : Nat) : stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp only [stateWiresD, stateWiresS, List.map_cons, wireDAt_eq, wireSAt, ih]
def SD (s j : Nat) : List (Nat × Nat × Nat) := let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16); stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat := let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16); stateWiresS (packed &&& 15) (packed >>> 4)
theorem SD_eq (s j : Nat) : SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := stateWiresD_eq _ _
def idxH (s h : Nat) : Nat := bsr (htAt s) h 3 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 2654435769 zs)
def CN : Nat → Nat
  | _ => 0
def CH : Nat → Nat → Nat
  | _, _ => 0
def CV : Nat → Nat → Nat
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 2 0 (CN s)
def checkCutByIdx (_s : Nat) (_ws : List Nat) (_hint : Nat) : Bool := false
def cutHitH (s h : Nat) (ws : List Nat) : Bool := let i := cidxH s h; decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 52 (i % 32))
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 2654435769 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 2654435769 ys) ys = true) : ¬ RunD dom_x2_0_x5_1 goalM u ys := by
  simp [cutHitH, checkCutByIdx] at h
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_x2_0_x5_1 goalM u ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := [[(0xcccc0000cccc, 14)], [(0xaa00aa00aa00aa, 7)], [(0xaa00aa00aa00aa, 7), (0xcccc0000cccc, 14)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_x2_0_x5_1 == dom_x2_0_x5_1) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 2654435769 zs symsG zs (hk 2654435769 zs)
theorem ori_ok {u ys} (h : RunD dom_x2_0_x5_1 goalM u ys) : RunD dom_x2_0_x5_1 goalM u (ori ys) := pickMin_runD 2654435769 ys h symsG ys (hk 2654435769 ys) symsG_ok h
def Z (s : Nat) := bar dom_x2_0_x5_1 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 2654435769 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 1 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 3 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 3 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 4) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool := scr dom_x2_0_x5_1 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel
set_option maxRecDepth 40000 in
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
set_option maxRecDepth 40000 in
theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_x2_0_x5_1 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr; rw [Bool.or_eq_true, Bool.or_eq_true] at hr
  rcases hr with (hscr | hcut) | hf
  · have hno := scr_no pool6G h; rw [hscr] at hno; contradiction
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
set_option maxRecDepth 40000 in
theorem noCircuit : Lower dom_x2_0_x5_1 roots_x2_0_x5_1 goal_x2_0_x5_1 5 := by
  intro p bank hr ha; by_contra! hsmall
  have hnc : ¬ IsConst dom_x2_0_x5_1 goal_x2_0_x5_1 := by
    have h0 : isConstB dom_x2_0_x5_1 goal_x2_0_x5_1 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]; exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction
end S_x2_0_x5_1
theorem low_x2_0_x5_1 : Lower dom_x2_0_x5_1 roots_x2_0_x5_1 goal_x2_0_x5_1 5 := S_x2_0_x5_1.noCircuit

namespace S_x3_0_x5_1
def pairsG : List (Nat × Nat) := [(34, 38), (35, 39), (35, 51), (36, 38), (37, 39), (37, 53), (49, 51), (49, 53), (50, 51), (50, 54), (52, 53), (52, 54), (35, 38), (35, 53), (37, 38), (37, 51), (49, 38), (50, 38), (50, 53), (52, 38), (52, 51)]
def r1sG : List Nat := [34, 35, 35, 36, 37, 37, 49, 49, 50, 50, 52, 52, 35, 35, 37, 37, 49, 50, 50, 52, 52]
def r2sG : List Nat := [38, 39, 51, 38, 39, 53, 51, 53, 51, 54, 53, 54, 38, 53, 38, 51, 38, 38, 53, 38, 51]
def mpG : Nat := 0x1fffff
def pool6G : List Nat := []
def xsM : List Nat := roots_x3_0_x5_1.map (· &&& dom_x3_0_x5_1)
def goalM : Nat := goal_x3_0_x5_1 &&& dom_x3_0_x5_1
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff00000000000000f000f00000000000cc00cc0000000000aa00aa0000000000aa000000000000
  | _, _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 256) (i / 16 % 16)) 64 (i % 16)
def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x1f0fc018cc3806330701f0f60100c0
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x14afe40f7ebb1bdb5f14a5f614a5e4
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 24 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 24 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat := if i < 5 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireSAt (i : Nat) : Nat := if i < 5 then wireAt i else 0
def wireDOK (i : Nat) : Bool := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 5 0 = true := by decide +kernel
theorem wireDAt_eq (i : Nat) : wireDAt i = (let w := if i < 5 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt; split
  · next hi => have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega); simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h; simp [h.1, h.2]
  · simp [projBit_zero]
def NN : Nat → Nat
  | 2 => 1
  | 3 => 3
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0x741dd5d6
  | 3, 0 => 0x741dd5d646dc16651cf860c5
  | 4, 0 => 0x46dc1665
  | _, _ => 0
def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def stateW : Nat → Nat
  | 2 => 13
  | 3 => 16
  | 4 => 16
  | _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0xd03
  | 3, 0, 0 => 0xd038d146884
  | 4, 0, 0 => 0x8d14
  | _, _, _ => 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 3 0) :: stateWiresD n (ids >>> 3)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 3 0) :: stateWiresS n (ids >>> 3)
theorem stateWiresD_eq (n ids : Nat) : stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp only [stateWiresD, stateWiresS, List.map_cons, wireDAt_eq, wireSAt, ih]
def SD (s j : Nat) : List (Nat × Nat × Nat) := let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16); stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat := let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16); stateWiresS (packed &&& 15) (packed >>> 4)
theorem SD_eq (s j : Nat) : SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := stateWiresD_eq _ _
def idxH (s h : Nat) : Nat := bsr (htAt s) h 3 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 2654435769 zs)
def CN : Nat → Nat
  | _ => 0
def CH : Nat → Nat → Nat
  | _, _ => 0
def CV : Nat → Nat → Nat
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 2 0 (CN s)
def checkCutByIdx (_s : Nat) (_ws : List Nat) (_hint : Nat) : Bool := false
def cutHitH (s h : Nat) (ws : List Nat) : Bool := let i := cidxH s h; decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 52 (i % 32))
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 2654435769 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 2654435769 ys) ys = true) : ¬ RunD dom_x3_0_x5_1 goalM u ys := by
  simp [cutHitH, checkCutByIdx] at h
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_x3_0_x5_1 goalM u ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := [[(0xc0c0c0c0c0c0c0c, 2)], [(0xaaaa0000aaaa, 15)], [(0xaaaa0000aaaa, 15), (0xc0c0c0c0c0c0c0c, 2)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_x3_0_x5_1 == dom_x3_0_x5_1) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 2654435769 zs symsG zs (hk 2654435769 zs)
theorem ori_ok {u ys} (h : RunD dom_x3_0_x5_1 goalM u ys) : RunD dom_x3_0_x5_1 goalM u (ori ys) := pickMin_runD 2654435769 ys h symsG ys (hk 2654435769 ys) symsG_ok h
def Z (s : Nat) := bar dom_x3_0_x5_1 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 2654435769 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 1 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 3 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 3 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 4) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool := scr dom_x3_0_x5_1 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel
set_option maxRecDepth 40000 in
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
set_option maxRecDepth 40000 in
theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_x3_0_x5_1 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr; rw [Bool.or_eq_true, Bool.or_eq_true] at hr
  rcases hr with (hscr | hcut) | hf
  · have hno := scr_no pool6G h; rw [hscr] at hno; contradiction
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
set_option maxRecDepth 40000 in
theorem noCircuit : Lower dom_x3_0_x5_1 roots_x3_0_x5_1 goal_x3_0_x5_1 5 := by
  intro p bank hr ha; by_contra! hsmall
  have hnc : ¬ IsConst dom_x3_0_x5_1 goal_x3_0_x5_1 := by
    have h0 : isConstB dom_x3_0_x5_1 goal_x3_0_x5_1 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]; exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction
end S_x3_0_x5_1
theorem low_x3_0_x5_1 : Lower dom_x3_0_x5_1 roots_x3_0_x5_1 goal_x3_0_x5_1 5 := S_x3_0_x5_1.noCircuit

namespace S_x4_1_x5_1
def pairsG : List (Nat × Nat) := [(49, 51), (49, 53), (49, 57), (50, 51), (50, 54), (50, 58), (52, 53), (52, 54), (56, 57), (56, 58), (60, 61), (60, 62), (49, 54), (49, 58), (50, 53), (50, 57), (60, 51), (60, 53), (60, 54), (60, 57), (60, 58)]
def r1sG : List Nat := [49, 49, 49, 50, 50, 50, 52, 52, 56, 56, 60, 60, 49, 49, 50, 50, 60, 60, 60, 60, 60]
def r2sG : List Nat := [51, 53, 57, 51, 54, 58, 53, 54, 57, 58, 61, 62, 54, 58, 53, 57, 51, 53, 54, 57, 58]
def mpG : Nat := 0x1fffff
def pool6G : List Nat := []
def xsM : List Nat := roots_x4_1_x5_1.map (· &&& dom_x4_1_x5_1)
def goalM : Nat := goal_x4_1_x5_1 &&& dom_x4_1_x5_1
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xfff0000000000000ff00000000000000f0f0000000000000cccc000000000000aaaa000000000000
  | _, _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 256) (i / 16 % 16)) 64 (i % 16)
def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x1f0fc01f0f001f0cc000c038003007
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x1efff618af24065cd2153ab90bc54f
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 24 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 24 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat := if i < 5 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireSAt (i : Nat) : Nat := if i < 5 then wireAt i else 0
def wireDOK (i : Nat) : Bool := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 5 0 = true := by decide +kernel
theorem wireDAt_eq (i : Nat) : wireDAt i = (let w := if i < 5 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt; split
  · next hi => have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega); simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h; simp [h.1, h.2]
  · simp [projBit_zero]
def NN : Nat → Nat
  | 2 => 1
  | 3 => 3
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0x16c6655c
  | 3, 0 => 0xd975868c7edf976a16c6655c
  | 4, 0 => 0xd975868c
  | _, _ => 0
def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def stateW : Nat → Nat
  | 2 => 13
  | 3 => 16
  | 4 => 16
  | _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0x1083
  | 3, 0, 0 => 0x688488841083
  | 4, 0, 0 => 0x6884
  | _, _, _ => 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 3 0) :: stateWiresD n (ids >>> 3)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 3 0) :: stateWiresS n (ids >>> 3)
theorem stateWiresD_eq (n ids : Nat) : stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp only [stateWiresD, stateWiresS, List.map_cons, wireDAt_eq, wireSAt, ih]
def SD (s j : Nat) : List (Nat × Nat × Nat) := let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16); stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat := let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16); stateWiresS (packed &&& 15) (packed >>> 4)
theorem SD_eq (s j : Nat) : SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := stateWiresD_eq _ _
def idxH (s h : Nat) : Nat := bsr (htAt s) h 3 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 2654435769 zs)
def CN : Nat → Nat
  | _ => 0
def CH : Nat → Nat → Nat
  | _, _ => 0
def CV : Nat → Nat → Nat
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 2 0 (CN s)
def checkCutByIdx (_s : Nat) (_ws : List Nat) (_hint : Nat) : Bool := false
def cutHitH (s h : Nat) (ws : List Nat) : Bool := let i := cidxH s h; decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 52 (i % 32))
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 2654435769 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 2654435769 ys) ys = true) : ¬ RunD dom_x4_1_x5_1 goalM u ys := by
  simp [cutHitH, checkCutByIdx] at h
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_x4_1_x5_1 goalM u ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := [[(0xffff0000, 16)], [(0xf000f000f000f0, 4)], [(0xf000f000f000f0, 4), (0xffff0000, 16)], [(0x2222222222222222, 1)], [(0x2222222222222222, 1), (0xffff0000, 16)], [(0x2222222222222222, 1), (0xf000f000f000f0, 4)], [(0x2222222222222222, 1), (0xf000f000f000f0, 4), (0xffff0000, 16)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_x4_1_x5_1 == dom_x4_1_x5_1) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 2654435769 zs symsG zs (hk 2654435769 zs)
theorem ori_ok {u ys} (h : RunD dom_x4_1_x5_1 goalM u ys) : RunD dom_x4_1_x5_1 goalM u (ori ys) := pickMin_runD 2654435769 ys h symsG ys (hk 2654435769 ys) symsG_ok h
def Z (s : Nat) := bar dom_x4_1_x5_1 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 2654435769 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 1 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 3 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 3 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 4) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool := scr dom_x4_1_x5_1 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel
set_option maxRecDepth 40000 in
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
set_option maxRecDepth 40000 in
theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_x4_1_x5_1 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr; rw [Bool.or_eq_true, Bool.or_eq_true] at hr
  rcases hr with (hscr | hcut) | hf
  · have hno := scr_no pool6G h; rw [hscr] at hno; contradiction
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
set_option maxRecDepth 40000 in
theorem noCircuit : Lower dom_x4_1_x5_1 roots_x4_1_x5_1 goal_x4_1_x5_1 5 := by
  intro p bank hr ha; by_contra! hsmall
  have hnc : ¬ IsConst dom_x4_1_x5_1 goal_x4_1_x5_1 := by
    have h0 : isConstB dom_x4_1_x5_1 goal_x4_1_x5_1 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]; exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction
end S_x4_1_x5_1
theorem low_x4_1_x5_1 : Lower dom_x4_1_x5_1 roots_x4_1_x5_1 goal_x4_1_x5_1 5 := S_x4_1_x5_1.noCircuit

namespace S_x5_1
def pairsG : List (Nat × Nat) := [(33, 41), (34, 38), (35, 39), (35, 43), (35, 51), (36, 38), (37, 39), (37, 45), (37, 53), (40, 41), (42, 43), (42, 46), (42, 58), (44, 45), (44, 46), (49, 51), (49, 53), (49, 57), (50, 51), (50, 54), (50, 58), (52, 53), (52, 54), (56, 57), (56, 58), (60, 61), (60, 62), (35, 38), (35, 41), (35, 53), (35, 58), (37, 38), (37, 41), (37, 51), (37, 58), (42, 38), (42, 41), (42, 51), (42, 53), (49, 38), (49, 41), (49, 58), (50, 38), (50, 41), (50, 53), (60, 38), (60, 41), (60, 51), (60, 53), (60, 58)]
def r1sG : List Nat := [33, 34, 35, 35, 35, 36, 37, 37, 37, 40, 42, 42, 42, 44, 44, 49, 49, 49, 50, 50, 50, 52, 52, 56, 56, 60, 60, 35, 35, 35, 35, 37, 37, 37, 37, 42, 42, 42, 42, 49, 49, 49, 50, 50, 50, 60, 60, 60, 60, 60]
def r2sG : List Nat := [41, 38, 39, 43, 51, 38, 39, 45, 53, 41, 43, 46, 58, 45, 46, 51, 53, 57, 51, 54, 58, 53, 54, 57, 58, 61, 62, 38, 41, 53, 58, 38, 41, 51, 58, 38, 41, 51, 53, 38, 41, 58, 38, 41, 53, 38, 41, 51, 53, 58]
def mpG : Nat := 0x3ffffffffffff
def pool6G : List Nat := [66151710533178, 40833079653158, 55187044116019]
def xsM : List Nat := roots_x5_1.map (· &&& dom_x5_1)
def goalM : Nat := goal_x5_1 &&& dom_x5_1
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffff000000000000fff0fff000000000ffaaff0000000000ff00ff0000000000f0f0f0f000000000cccccccc00000000cccc000000000000aaaaaaaa00000000aaaa000000000000aaa0aaa0000000008888888800000000555555550000000033333333000000000f0f0f0f0000000000ff00ff000000000000ffff00000000
  | _, _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 256) (i / 16 % 16)) 64 (i % 16)
def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3800003800000007800001c0000007800001c3fc7807fc7e223e38787e3e3e101ff8799f9e1f01f87f87f81ff0007ff8007fff
  | 0, 1 => 0x3ff8007ff80003e07f87e07fe03e3f80783fe003e07807807e003e007866061e001c78781c1c1e01c00001c000000387f80381dd
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x1906222a781101595132a327cd080220004845c2268ccd5858221595132a323812cb37519696191b4eaa86d817606d9998006eef
  | 0, 1 => 0x3926667ff911037fddfffb7fef3db7777b7ff9924b1557927e89134c8ae6969e62a6aecd5cdc7e28226455c90101d97332a7a7dd
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 52 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 52 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat := if i < 16 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireSAt (i : Nat) : Nat := if i < 16 then wireAt i else 0
def wireDOK (i : Nat) : Bool := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 16 0 = true := by decide +kernel
theorem wireDAt_eq (i : Nat) : wireDAt i = (let w := if i < 16 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt; split
  · next hi => have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega); simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h; simp [h.1, h.2]
  · simp [projBit_zero]
def NN : Nat → Nat
  | 5 => 9
  | 6 => 7
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xcd99ee9fa72b4b30a1ae80f588e587f18368bdb67d6017e579349dc52b136cd018458929
  | 6, 0 => 0xbe6a84c778f343525b7d5e354c8d6c074710a1cc3c9b27680620a0eb
  | 7, 0 => 0x3c9b2768
  | _, _ => 0
def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def stateW : Nat → Nat
  | 5 => 28
  | 6 => 28
  | 7 => 24
  | _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0xfcb4350fca4250fa82150cba4050ba8105fdcba86cba9876fcba8660fc8325
  | 6, 0, 0 => 0xfcba8560cba805fcba9860fcba450fba8150fcba85fecba86
  | 7, 0, 0 => 0xfcba85
  | _, _, _ => 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 4 0) :: stateWiresD n (ids >>> 4)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 4 0) :: stateWiresS n (ids >>> 4)
theorem stateWiresD_eq (n ids : Nat) : stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp only [stateWiresD, stateWiresS, List.map_cons, wireDAt_eq, wireSAt, ih]
def SD (s j : Nat) : List (Nat × Nat × Nat) := let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16); stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat := let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16); stateWiresS (packed &&& 15) (packed >>> 4)
theorem SD_eq (s j : Nat) : SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := stateWiresD_eq _ _
def idxH (s h : Nat) : Nat := bsr (htAt s) h 5 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 2654435769 zs)
def CN : Nat → Nat
  | 4 => 1
  | 5 => 14
  | 6 => 12
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0x3235b9c3
  | 5, 0 => 0x84a43c5778f34352664160fc5b7d5e3554c220474c8d6c074710a1cc3c9b27683923f4ac2a4fb130197db5760d9c274c08a7034e008932f6
  | 6, 0 => 0xff61851da4b4597679aad85754c220474f244593498235e9488a216c2e2292ce28b67b1f2291b0381054f6340d9c274c
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x0
  | 5, 0 => 0xc01030000000000004000000000000000000000000010000000000001000000000000000000000000030000000000000000000000000000000000851010000000000002000000000000000000000c01030000000000004
  | 6, 0 => 0x400000000000020000000000000000000000000100000000000010000000000004000000000000000000000000020000000000002000000000000000000000000030000000000003
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 5 0 (CN s)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_x0_1_x5_1 roots_x0_1_x5_1 5 s ws hint
  | 1 => checkCutEntry dom_x1_1_x5_1 roots_x1_1_x5_1 5 s ws hint
  | 2 => checkCutEntry dom_x2_0_x5_1 roots_x2_0_x5_1 5 s ws hint
  | 3 => checkCutEntry dom_x3_0_x5_1 roots_x3_0_x5_1 5 s ws hint
  | 4 => checkCutEntry dom_x4_1_x5_1 roots_x4_1_x5_1 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool := let i := cidxH s h; decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 52 (i % 32))
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 2654435769 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 2654435769 ys) ys = true) : ¬ RunD dom_x5_1 goalM u ys := by
  unfold cutHitH at h; simp only [Bool.and_eq_true] at h; have hc := h.2; unfold checkCutByIdx at hc; split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_x0_1_x5_1 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_x1_1_x5_1 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_x2_0_x5_1 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_x3_0_x5_1 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_x4_1_x5_1 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_x5_1 goalM u ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := [[(0x2222222222222222, 1), (0xf000f000f000f0, 4)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_x5_1 == dom_x5_1) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 2654435769 zs symsG zs (hk 2654435769 zs)
theorem ori_ok {u ys} (h : RunD dom_x5_1 goalM u ys) : RunD dom_x5_1 goalM u (ori ys) := pickMin_runD 2654435769 ys h symsG ys (hk 2654435769 ys) symsG_ok h
def Z (s : Nat) := bar dom_x5_1 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 2654435769 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 9 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 9 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 7 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 7 0 = true)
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
def RootG (s : Nat) : Bool := scr dom_x5_1 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 4 = true := by decide +kernel
set_option maxRecDepth 40000 in
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
set_option maxRecDepth 40000 in
theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_x5_1 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr; rw [Bool.or_eq_true, Bool.or_eq_true] at hr
  rcases hr with (hscr | hcut) | hf
  · have hno := scr_no pool6G h; rw [hscr] at hno; contradiction
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
set_option maxRecDepth 40000 in
theorem noCircuit : Lower dom_x5_1 roots_x5_1 goal_x5_1 8 := by
  intro p bank hr ha; by_contra! hsmall
  have hnc : ¬ IsConst dom_x5_1 goal_x5_1 := by
    have h0 : isConstB dom_x5_1 goal_x5_1 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]; exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction
end S_x5_1
theorem low_x5_1 : Lower dom_x5_1 roots_x5_1 goal_x5_1 8 := S_x5_1.noCircuit

namespace S_x2_0
def pairsG : List (Nat × Nat) := [(9, 25), (9, 41), (10, 26), (11, 27), (11, 43), (17, 25), (18, 26), (19, 27), (19, 51), (24, 25), (24, 26), (33, 41), (35, 43), (35, 51), (40, 41), (42, 43), (42, 58), (49, 51), (49, 57), (50, 51), (50, 58), (56, 57), (56, 58), (11, 25), (11, 26), (11, 41), (11, 51), (19, 25), (19, 26), (19, 41), (35, 25), (35, 26), (35, 41), (42, 25), (42, 26), (42, 41), (42, 51), (49, 25), (49, 26), (49, 41), (50, 25), (50, 26), (50, 41), (56, 25), (56, 26), (56, 41), (56, 51)]
def r1sG : List Nat := [9, 9, 10, 11, 11, 17, 18, 19, 19, 24, 24, 33, 35, 35, 40, 42, 42, 49, 49, 50, 50, 56, 56, 11, 11, 11, 11, 19, 19, 19, 35, 35, 35, 42, 42, 42, 42, 49, 49, 49, 50, 50, 50, 56, 56, 56, 56]
def r2sG : List Nat := [25, 41, 26, 27, 43, 25, 26, 27, 51, 25, 26, 41, 43, 51, 41, 43, 58, 51, 57, 51, 58, 57, 58, 25, 26, 41, 51, 25, 26, 41, 25, 26, 41, 25, 26, 41, 51, 25, 26, 41, 25, 26, 41, 25, 26, 41, 51]
def mpG : Nat := 0x7fffffffffff
def pool6G : List Nat := [38530473728297, 61783946762777, 55186976020787, 38564698593587]
def xsM : List Nat := roots_x2_0.map (· &&& dom_x2_0)
def goalM : Nat := goal_x2_0 &&& dom_x2_0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f0f0f000000000f0f00000f0f00000f000f000f000f000c0c0c0c0c0c0c0c0c0c00000c0c00000a0a0a0a0a0a0a0a000f000f000f000f00000f0f00000f0f000000000f0f0f0f
  | _, _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 256) (i / 16 % 16)) 64 (i % 16)
def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x7fe0387e07e0781e07e1c61f071fff99b1dc0700381801c000e1ff8639bb07e1f81e39e0001fc781f81f00003f8007ff
  | 0, 1 => 0x7fffc07ff800
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x5b76ddff27ed3feffbf5deff5254955bb5dc5254955b25cc6dbb6eaefbbb4010040a210024892200d8121b66d98006ed
  | 0, 1 => 0x6499267ff912
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 48 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 48 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat := if i < 9 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireSAt (i : Nat) : Nat := if i < 9 then wireAt i else 0
def wireDOK (i : Nat) : Bool := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 9 0 = true := by decide +kernel
theorem wireDAt_eq (i : Nat) : wireDAt i = (let w := if i < 9 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt; split
  · next hi => have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega); simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h; simp [h.1, h.2]
  · simp [projBit_zero]
def NN : Nat → Nat
  | 5 => 6
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xb29d7dd0a3624d8093c2544869b3a9eb570c71e232c598fc
  | 6, 0 => 0xa3624d80
  | _, _ => 0
def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def stateW : Nat → Nat
  | 5 => 28
  | 6 => 24
  | _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x87532508765350865315076530508764358765436
  | 6, 0, 0 => 0x876535
  | _, _, _ => 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 4 0) :: stateWiresD n (ids >>> 4)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 4 0) :: stateWiresS n (ids >>> 4)
theorem stateWiresD_eq (n ids : Nat) : stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp only [stateWiresD, stateWiresS, List.map_cons, wireDAt_eq, wireSAt, ih]
def SD (s j : Nat) : List (Nat × Nat × Nat) := let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16); stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat := let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16); stateWiresS (packed &&& 15) (packed >>> 4)
theorem SD_eq (s j : Nat) : SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := stateWiresD_eq _ _
def idxH (s h : Nat) : Nat := bsr (htAt s) h 4 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 2654435769 zs)
def CN : Nat → Nat
  | _ => 0
def CH : Nat → Nat → Nat
  | _, _ => 0
def CV : Nat → Nat → Nat
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 2 0 (CN s)
def checkCutByIdx (_s : Nat) (_ws : List Nat) (_hint : Nat) : Bool := false
def cutHitH (s h : Nat) (ws : List Nat) : Bool := let i := cidxH s h; decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 52 (i % 32))
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 2654435769 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 2654435769 ys) ys = true) : ¬ RunD dom_x2_0 goalM u ys := by
  simp [cutHitH, checkCutByIdx] at h
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_x2_0 goalM u ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := [[(0xaaaa0000aaaa, 15), (0xcccccccc, 30)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_x2_0 == dom_x2_0) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 2654435769 zs symsG zs (hk 2654435769 zs)
theorem ori_ok {u ys} (h : RunD dom_x2_0 goalM u ys) : RunD dom_x2_0 goalM u (ori ys) := pickMin_runD 2654435769 ys h symsG ys (hk 2654435769 ys) symsG_ok h
def Z (s : Nat) := bar dom_x2_0 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 2654435769 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 6 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 6 0 = true)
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
def RootG (s : Nat) : Bool := scr dom_x2_0 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 4 = true := by decide +kernel
set_option maxRecDepth 40000 in
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
set_option maxRecDepth 40000 in
theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_x2_0 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr; rw [Bool.or_eq_true, Bool.or_eq_true] at hr
  rcases hr with (hscr | hcut) | hf
  · have hno := scr_no pool6G h; rw [hscr] at hno; contradiction
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
set_option maxRecDepth 40000 in
theorem noCircuit : Lower dom_x2_0 roots_x2_0 goal_x2_0 7 := by
  intro p bank hr ha; by_contra! hsmall
  have hnc : ¬ IsConst dom_x2_0 goal_x2_0 := by
    have h0 : isConstB dom_x2_0 goal_x2_0 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]; exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction
end S_x2_0
theorem low_x2_0 : Lower dom_x2_0 roots_x2_0 goal_x2_0 7 := S_x2_0.noCircuit

namespace S_x3_0
def pairsG : List (Nat × Nat) := [(5, 21), (6, 22), (6, 38), (7, 23), (7, 39), (17, 21), (18, 22), (19, 23), (19, 51), (20, 21), (20, 22), (34, 38), (35, 39), (35, 51), (36, 38), (37, 39), (37, 53), (49, 51), (49, 53), (50, 51), (50, 54), (52, 53), (52, 54), (7, 21), (7, 22), (7, 38), (7, 51), (19, 21), (19, 22), (19, 38), (35, 21), (35, 22), (35, 38), (37, 21), (37, 22), (37, 38), (37, 51), (49, 21), (49, 22), (49, 38), (50, 21), (50, 22), (50, 38), (52, 21), (52, 22), (52, 38), (52, 51)]
def r1sG : List Nat := [5, 6, 6, 7, 7, 17, 18, 19, 19, 20, 20, 34, 35, 35, 36, 37, 37, 49, 49, 50, 50, 52, 52, 7, 7, 7, 7, 19, 19, 19, 35, 35, 35, 37, 37, 37, 37, 49, 49, 49, 50, 50, 50, 52, 52, 52, 52]
def r2sG : List Nat := [21, 22, 38, 23, 39, 21, 22, 23, 51, 21, 22, 38, 39, 51, 38, 39, 53, 51, 53, 51, 54, 53, 54, 21, 22, 38, 51, 21, 22, 38, 21, 22, 38, 21, 22, 38, 51, 21, 22, 38, 21, 22, 38, 21, 22, 38, 51]
def mpG : Nat := 0x7fffffffffff
def pool6G : List Nat := [38513293858342, 57390178440470, 55186908648755, 38564631287091]
def xsM : List Nat := roots_x3_0.map (· &&& dom_x3_0)
def goalM : Nat := goal_x3_0 &&& dom_x3_0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff00ff0000000000ff000000ff000000f000f000f000f000cc00cc00cc00cc00aa00aa00aa00aa00aa000000aa00000055005500550055000f000f000f000f000000ff000000ff
  | _, _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 256) (i / 16 % 16)) 64 (i % 16)
def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x7fe0387e07e0781e07e1c61f0701ff9839de00ffff87b1b900e0380601a07f0000784e4607e1f81e39e0001fc781f81f
  | 0, 1 => 0x7fffc07ff800
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x5b76ddff27eb3feffbf5deff76ddb75afdde49324cafb3b949324caf23a936cdb3504c464010040a210024892200d814
  | 0, 1 => 0x6499267ff914
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 48 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 48 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat := if i < 9 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireSAt (i : Nat) : Nat := if i < 9 then wireAt i else 0
def wireDOK (i : Nat) : Bool := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 9 0 = true := by decide +kernel
theorem wireDAt_eq (i : Nat) : wireDAt i = (let w := if i < 9 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt; split
  · next hi => have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega); simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h; simp [h.1, h.2]
  · simp [projBit_zero]
def NN : Nat → Nat
  | 5 => 6
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x9b2a5f2d766818875646d8764791dd5f40e06e3b24ce19b2
  | 6, 0 => 0x9b2a5f2d
  | _, _ => 0
def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def stateW : Nat → Nat
  | 5 => 28
  | 6 => 24
  | _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x87654508765250875415086540508765358765436
  | 6, 0, 0 => 0x876545
  | _, _, _ => 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 4 0) :: stateWiresD n (ids >>> 4)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 4 0) :: stateWiresS n (ids >>> 4)
theorem stateWiresD_eq (n ids : Nat) : stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp only [stateWiresD, stateWiresS, List.map_cons, wireDAt_eq, wireSAt, ih]
def SD (s j : Nat) : List (Nat × Nat × Nat) := let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16); stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat := let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16); stateWiresS (packed &&& 15) (packed >>> 4)
theorem SD_eq (s j : Nat) : SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := stateWiresD_eq _ _
def idxH (s h : Nat) : Nat := bsr (htAt s) h 4 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 2654435769 zs)
def CN : Nat → Nat
  | _ => 0
def CH : Nat → Nat → Nat
  | _, _ => 0
def CV : Nat → Nat → Nat
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 2 0 (CN s)
def checkCutByIdx (_s : Nat) (_ws : List Nat) (_hint : Nat) : Bool := false
def cutHitH (s h : Nat) (ws : List Nat) : Bool := let i := cidxH s h; decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 52 (i % 32))
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 2654435769 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 2654435769 ys) ys = true) : ¬ RunD dom_x3_0 goalM u ys := by
  simp [cutHitH, checkCutByIdx] at h
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_x3_0 goalM u ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := [[(0xaaaaaaaa, 31), (0xcccc0000cccc, 14)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_x3_0 == dom_x3_0) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 2654435769 zs symsG zs (hk 2654435769 zs)
theorem ori_ok {u ys} (h : RunD dom_x3_0 goalM u ys) : RunD dom_x3_0 goalM u (ori ys) := pickMin_runD 2654435769 ys h symsG ys (hk 2654435769 ys) symsG_ok h
def Z (s : Nat) := bar dom_x3_0 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 2654435769 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 6 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 6 0 = true)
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
def RootG (s : Nat) : Bool := scr dom_x3_0 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 4 = true := by decide +kernel
set_option maxRecDepth 40000 in
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
set_option maxRecDepth 40000 in
theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_x3_0 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr; rw [Bool.or_eq_true, Bool.or_eq_true] at hr
  rcases hr with (hscr | hcut) | hf
  · have hno := scr_no pool6G h; rw [hscr] at hno; contradiction
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
set_option maxRecDepth 40000 in
theorem noCircuit : Lower dom_x3_0 roots_x3_0 goal_x3_0 7 := by
  intro p bank hr ha; by_contra! hsmall
  have hnc : ¬ IsConst dom_x3_0 goal_x3_0 := by
    have h0 : isConstB dom_x3_0 goal_x3_0 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]; exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction
end S_x3_0
theorem low_x3_0 : Lower dom_x3_0 roots_x3_0 goal_x3_0 7 := S_x3_0.noCircuit

namespace S_x0_0
def pairsG : List (Nat × Nat) := [(6, 14), (6, 22), (6, 38), (10, 14), (10, 26), (12, 14), (18, 22), (18, 26), (20, 22), (24, 26), (28, 30), (34, 38), (36, 38), (42, 46), (42, 58), (44, 46), (50, 54), (50, 58), (52, 54), (56, 58), (60, 62), (6, 26), (42, 14), (42, 22), (42, 26), (42, 38), (50, 14), (50, 22), (50, 26), (50, 38), (60, 14), (60, 22), (60, 26), (60, 38)]
def r1sG : List Nat := [6, 6, 6, 10, 10, 12, 18, 18, 20, 24, 28, 34, 36, 42, 42, 44, 50, 50, 52, 56, 60, 6, 42, 42, 42, 42, 50, 50, 50, 50, 60, 60, 60, 60]
def r2sG : List Nat := [14, 22, 38, 14, 26, 14, 22, 26, 22, 26, 30, 38, 38, 46, 58, 46, 54, 58, 54, 58, 62, 26, 14, 22, 26, 38, 14, 22, 26, 38, 14, 22, 26, 38]
def mpG : Nat := 0x3ffffffff
def pool6G : List Nat := [46206098740750]
def xsM : List Nat := roots_x0_0.map (· &&& dom_x0_0)
def goalM : Nat := goal_x0_0 &&& dom_x0_0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x555555555555000055555555000000005555000055550000550055005500550050505050505050504444444444444444
  | _, _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 256) (i / 16 % 16)) 64 (i % 16)
def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3ffdfffc03ffdff8003fc1f07c03c3d8e6383c034952703fe368df
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3bbbfffd62221ff804199bf47d21557ae6b92eed5bd6f3ffffffff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 36 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 36 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat := if i < 6 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireSAt (i : Nat) : Nat := if i < 6 then wireAt i else 0
def wireDOK (i : Nat) : Bool := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 6 0 = true := by decide +kernel
theorem wireDAt_eq (i : Nat) : wireDAt i = (let w := if i < 6 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt; split
  · next hi => have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega); simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h; simp [h.1, h.2]
  · simp [projBit_zero]
def NN : Nat → Nat
  | 4 => 1
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x1f9f0ea
  | 5, 0 => 0x35c580f
  | _, _ => 0
def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def stateW : Nat → Nat
  | 4 => 19
  | 5 => 19
  | _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x56885
  | 5, 0, 0 => 0x46885
  | _, _, _ => 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 3 0) :: stateWiresD n (ids >>> 3)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 3 0) :: stateWiresS n (ids >>> 3)
theorem stateWiresD_eq (n ids : Nat) : stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp only [stateWiresD, stateWiresS, List.map_cons, wireDAt_eq, wireSAt, ih]
def SD (s j : Nat) : List (Nat × Nat × Nat) := let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16); stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat := let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16); stateWiresS (packed &&& 15) (packed >>> 4)
theorem SD_eq (s j : Nat) : SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := stateWiresD_eq _ _
def idxH (s h : Nat) : Nat := bsr (htAt s) h 2 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 2654435769 zs)
def CN : Nat → Nat
  | _ => 0
def CH : Nat → Nat → Nat
  | _, _ => 0
def CV : Nat → Nat → Nat
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 2 0 (CN s)
def checkCutByIdx (_s : Nat) (_ws : List Nat) (_hint : Nat) : Bool := false
def cutHitH (s h : Nat) (ws : List Nat) : Bool := let i := cidxH s h; decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 52 (i % 32))
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 2654435769 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 2654435769 ys) ys = true) : ¬ RunD dom_x0_0 goalM u ys := by
  simp [cutHitH, checkCutByIdx] at h
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_x0_0 goalM u ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := [[(0xff000000ff00, 8)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_x0_0 == dom_x0_0) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 2654435769 zs symsG zs (hk 2654435769 zs)
theorem ori_ok {u ys} (h : RunD dom_x0_0 goalM u ys) : RunD dom_x0_0 goalM u (ori ys) := pickMin_runD 2654435769 ys h symsG ys (hk 2654435769 ys) symsG_ok h
def Z (s : Nat) := bar dom_x0_0 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 2654435769 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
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
def RootG (s : Nat) : Bool := scr dom_x0_0 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel
set_option maxRecDepth 40000 in
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
set_option maxRecDepth 40000 in
theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_x0_0 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr; rw [Bool.or_eq_true, Bool.or_eq_true] at hr
  rcases hr with (hscr | hcut) | hf
  · have hno := scr_no pool6G h; rw [hscr] at hno; contradiction
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
set_option maxRecDepth 40000 in
theorem noCircuit : Lower dom_x0_0 roots_x0_0 goal_x0_0 6 := by
  intro p bank hr ha; by_contra! hsmall
  have hnc : ¬ IsConst dom_x0_0 goal_x0_0 := by
    have h0 : isConstB dom_x0_0 goal_x0_0 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]; exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction
end S_x0_0
theorem low_x0_0 : Lower dom_x0_0 roots_x0_0 goal_x0_0 6 := S_x0_0.noCircuit

namespace S_x1_0
def pairsG : List (Nat × Nat) := [(5, 13), (5, 21), (9, 13), (9, 25), (9, 41), (12, 13), (17, 21), (17, 25), (20, 21), (24, 25), (28, 29), (33, 41), (37, 45), (37, 53), (40, 41), (44, 45), (49, 53), (49, 57), (52, 53), (56, 57), (60, 61), (9, 21), (37, 13), (37, 21), (37, 25), (37, 41), (49, 13), (49, 21), (49, 25), (49, 41), (60, 13), (60, 21), (60, 25), (60, 41)]
def r1sG : List Nat := [5, 5, 9, 9, 9, 12, 17, 17, 20, 24, 28, 33, 37, 37, 40, 44, 49, 49, 52, 56, 60, 9, 37, 37, 37, 37, 49, 49, 49, 49, 60, 60, 60, 60]
def r2sG : List Nat := [13, 21, 13, 25, 41, 13, 21, 25, 21, 25, 29, 41, 45, 53, 41, 45, 53, 57, 53, 57, 61, 21, 13, 21, 25, 41, 13, 21, 25, 41, 13, 21, 25, 41]
def mpG : Nat := 0x3ffffffff
def pool6G : List Nat := [53915346603289]
def xsM : List Nat := roots_x1_0.map (· &&& dom_x1_0)
def goalM : Nat := goal_x1_0 &&& dom_x1_0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x333333333030303033333333000000003333000033330000330033003300330030303030303030302222222222222222
  | _, _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 256) (i / 16 % 16)) 64 (i % 16)
def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3ffdffd233ffdff8003fc1f07c03c038c63c3c3d4b52303fe338df
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x2eefffd772221ff810199bf27ca3775adebd0ccf5b5673ffffffff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 36 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 36 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat := if i < 6 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireSAt (i : Nat) : Nat := if i < 6 then wireAt i else 0
def wireDOK (i : Nat) : Bool := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 6 0 = true := by decide +kernel
theorem wireDAt_eq (i : Nat) : wireDAt i = (let w := if i < 6 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt; split
  · next hi => have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega); simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h; simp [h.1, h.2]
  · simp [projBit_zero]
def NN : Nat → Nat
  | 4 => 1
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x68c82246
  | 5, 0 => 0xeb72542e
  | _, _ => 0
def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def stateW : Nat → Nat
  | 4 => 19
  | 5 => 19
  | _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x56885
  | 5, 0, 0 => 0x46885
  | _, _, _ => 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 3 0) :: stateWiresD n (ids >>> 3)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 3 0) :: stateWiresS n (ids >>> 3)
theorem stateWiresD_eq (n ids : Nat) : stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp only [stateWiresD, stateWiresS, List.map_cons, wireDAt_eq, wireSAt, ih]
def SD (s j : Nat) : List (Nat × Nat × Nat) := let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16); stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat := let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16); stateWiresS (packed &&& 15) (packed >>> 4)
theorem SD_eq (s j : Nat) : SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := stateWiresD_eq _ _
def idxH (s h : Nat) : Nat := bsr (htAt s) h 2 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 2654435769 zs)
def CN : Nat → Nat
  | _ => 0
def CH : Nat → Nat → Nat
  | _, _ => 0
def CV : Nat → Nat → Nat
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 2 0 (CN s)
def checkCutByIdx (_s : Nat) (_ws : List Nat) (_hint : Nat) : Bool := false
def cutHitH (s h : Nat) (ws : List Nat) : Bool := let i := cidxH s h; decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 52 (i % 32))
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 2654435769 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 2654435769 ys) ys = true) : ¬ RunD dom_x1_0 goalM u ys := by
  simp [cutHitH, checkCutByIdx] at h
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_x1_0 goalM u ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := [[(0xf0f00000f0f0, 12)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_x1_0 == dom_x1_0) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 2654435769 zs symsG zs (hk 2654435769 zs)
theorem ori_ok {u ys} (h : RunD dom_x1_0 goalM u ys) : RunD dom_x1_0 goalM u (ori ys) := pickMin_runD 2654435769 ys h symsG ys (hk 2654435769 ys) symsG_ok h
def Z (s : Nat) := bar dom_x1_0 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 2654435769 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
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
def RootG (s : Nat) : Bool := scr dom_x1_0 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel
set_option maxRecDepth 40000 in
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
set_option maxRecDepth 40000 in
theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_x1_0 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr; rw [Bool.or_eq_true, Bool.or_eq_true] at hr
  rcases hr with (hscr | hcut) | hf
  · have hno := scr_no pool6G h; rw [hscr] at hno; contradiction
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
set_option maxRecDepth 40000 in
theorem noCircuit : Lower dom_x1_0 roots_x1_0 goal_x1_0 6 := by
  intro p bank hr ha; by_contra! hsmall
  have hnc : ¬ IsConst dom_x1_0 goal_x1_0 := by
    have h0 : isConstB dom_x1_0 goal_x1_0 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]; exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction
end S_x1_0
theorem low_x1_0 : Lower dom_x1_0 roots_x1_0 goal_x1_0 6 := S_x1_0.noCircuit

namespace S_x4_0
def pairsG : List (Nat × Nat) := [(5, 13), (6, 14), (6, 38), (7, 15), (7, 39), (9, 13), (9, 41), (10, 14), (11, 15), (11, 43), (12, 13), (12, 14), (33, 41), (34, 38), (35, 39), (35, 43), (36, 38), (37, 39), (37, 45), (40, 41), (42, 43), (42, 46), (44, 45), (44, 46), (7, 13), (7, 14), (7, 38), (7, 41), (11, 13), (11, 14), (11, 38), (11, 41), (35, 13), (35, 14), (35, 38), (35, 41), (37, 13), (37, 14), (37, 38), (37, 41), (42, 13), (42, 14), (42, 38), (42, 41), (44, 13), (44, 14), (44, 38), (44, 41)]
def r1sG : List Nat := [5, 6, 6, 7, 7, 9, 9, 10, 11, 11, 12, 12, 33, 34, 35, 35, 36, 37, 37, 40, 42, 42, 44, 44, 7, 7, 7, 7, 11, 11, 11, 11, 35, 35, 35, 35, 37, 37, 37, 37, 42, 42, 42, 42, 44, 44, 44, 44]
def r2sG : List Nat := [13, 14, 38, 15, 39, 13, 41, 14, 15, 43, 13, 14, 41, 38, 39, 43, 38, 39, 45, 41, 43, 46, 45, 46, 13, 14, 38, 41, 13, 14, 38, 41, 13, 14, 38, 41, 13, 14, 38, 41, 13, 14, 38, 41, 13, 14, 38, 41]
def mpG : Nat := 0xffffffffffff
def pool6G : List Nat := []
def xsM : List Nat := roots_x4_0.map (· &&& dom_x4_0)
def goalM : Nat := goal_x4_0 &&& dom_x4_0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffff000000000000ff000000ff000000f0f00000f0f00000cccc0000cccc0000c0c00000c0c00000aaaa0000aaaa
  | _, _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 256) (i / 16 % 16)) 64 (i % 16)
def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xffff00fff000ff00f0f80fe0f0f00fc70c1f0f0fff30e39e00000f00001e00ffff06d379
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xccccccfff254bbbbbbfc9feb777777e76dbf666666b3eb9e666666a3699e9999995ed779
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 48 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 48 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat := if i < 6 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireSAt (i : Nat) : Nat := if i < 6 then wireAt i else 0
def wireDOK (i : Nat) : Bool := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 6 0 = true := by decide +kernel
theorem wireDAt_eq (i : Nat) : wireDAt i = (let w := if i < 6 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt; split
  · next hi => have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega); simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h; simp [h.1, h.2]
  · simp [projBit_zero]
def NN : Nat → Nat
  | 4 => 2
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x858d7c9f68e32a89
  | 5, 0 => 0x858d7c9f
  | _, _ => 0
def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def stateW : Nat → Nat
  | 4 => 19
  | 5 => 19
  | _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x2c682d8c85
  | 5, 0, 0 => 0x58d05
  | _, _, _ => 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 3 0) :: stateWiresD n (ids >>> 3)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 3 0) :: stateWiresS n (ids >>> 3)
theorem stateWiresD_eq (n ids : Nat) : stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp only [stateWiresD, stateWiresS, List.map_cons, wireDAt_eq, wireSAt, ih]
def SD (s j : Nat) : List (Nat × Nat × Nat) := let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16); stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat := let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16); stateWiresS (packed &&& 15) (packed >>> 4)
theorem SD_eq (s j : Nat) : SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := stateWiresD_eq _ _
def idxH (s h : Nat) : Nat := bsr (htAt s) h 2 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 2654435769 zs)
def CN : Nat → Nat
  | _ => 0
def CH : Nat → Nat → Nat
  | _, _ => 0
def CV : Nat → Nat → Nat
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 2 0 (CN s)
def checkCutByIdx (_s : Nat) (_ws : List Nat) (_hint : Nat) : Bool := false
def cutHitH (s h : Nat) (ws : List Nat) : Bool := let i := cidxH s h; decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 52 (i % 32))
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 2654435769 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 2654435769 ys) ys = true) : ¬ RunD dom_x4_0 goalM u ys := by
  simp [cutHitH, checkCutByIdx] at h
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_x4_0 goalM u ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := [[(0x2222222222222222, 1), (0xf000f000f000f0, 4)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_x4_0 == dom_x4_0) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 2654435769 zs symsG zs (hk 2654435769 zs)
theorem ori_ok {u ys} (h : RunD dom_x4_0 goalM u ys) : RunD dom_x4_0 goalM u (ori ys) := pickMin_runD 2654435769 ys h symsG ys (hk 2654435769 ys) symsG_ok h
def Z (s : Nat) := bar dom_x4_0 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 2654435769 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 2 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 2 0 = true)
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
def RootG (s : Nat) : Bool := scr dom_x4_0 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel
set_option maxRecDepth 40000 in
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
set_option maxRecDepth 40000 in
theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_x4_0 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr; rw [Bool.or_eq_true, Bool.or_eq_true] at hr
  rcases hr with (hscr | hcut) | hf
  · have hno := scr_no pool6G h; rw [hscr] at hno; contradiction
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
set_option maxRecDepth 40000 in
theorem noCircuit : Lower dom_x4_0 roots_x4_0 goal_x4_0 6 := by
  intro p bank hr ha; by_contra! hsmall
  have hnc : ¬ IsConst dom_x4_0 goal_x4_0 := by
    have h0 : isConstB dom_x4_0 goal_x4_0 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]; exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction
end S_x4_0
theorem low_x4_0 : Lower dom_x4_0 roots_x4_0 goal_x4_0 6 := S_x4_0.noCircuit

namespace S_x4_1
def pairsG : List (Nat × Nat) := [(17, 21), (17, 25), (18, 22), (18, 26), (19, 23), (19, 27), (19, 51), (20, 21), (20, 22), (24, 25), (24, 26), (28, 29), (28, 30), (49, 51), (49, 53), (49, 57), (50, 51), (50, 54), (50, 58), (52, 53), (52, 54), (56, 57), (56, 58), (60, 61), (60, 62), (19, 21), (19, 22), (19, 25), (19, 26), (49, 21), (49, 22), (49, 25), (49, 26), (50, 21), (50, 22), (50, 25), (50, 26), (60, 21), (60, 22), (60, 25), (60, 26), (60, 51)]
def r1sG : List Nat := [17, 17, 18, 18, 19, 19, 19, 20, 20, 24, 24, 28, 28, 49, 49, 49, 50, 50, 50, 52, 52, 56, 56, 60, 60, 19, 19, 19, 19, 49, 49, 49, 49, 50, 50, 50, 50, 60, 60, 60, 60, 60]
def r2sG : List Nat := [21, 25, 22, 26, 23, 27, 51, 21, 22, 25, 26, 29, 30, 51, 53, 57, 51, 54, 58, 53, 54, 57, 58, 61, 62, 21, 22, 25, 26, 21, 22, 25, 26, 21, 22, 25, 26, 21, 22, 25, 26, 51]
def mpG : Nat := 0x3ffffffffff
def pool6G : List Nat := [66186271462678]
def xsM : List Nat := roots_x4_1.map (· &&& dom_x4_1)
def goalM : Nat := goal_x4_1 &&& dom_x4_1
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffff000000000000fff00000fff00000ff000000ff000000f0f00000f0f00000cccc0000cccc0000aaaa0000aaaa0000aaaa000000000000
  | _, _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 256) (i / 16 % 16)) 64 (i % 16)
def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3ffe1ffe0003e001f81f803e001e01e003e00198198001e1e07007c001fe00e073001e000e000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x20001ffe0401fffffedfbf19999e49e2a066679a59953555557357c2aaaaa9eaf320000a9e040
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 44 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 44 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat := if i < 7 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireSAt (i : Nat) : Nat := if i < 7 then wireAt i else 0
def wireDOK (i : Nat) : Bool := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 7 0 = true := by decide +kernel
theorem wireDAt_eq (i : Nat) : wireDAt i = (let w := if i < 7 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt; split
  · next hi => have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega); simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h; simp [h.1, h.2]
  · simp [projBit_zero]
def NN : Nat → Nat
  | 3 => 1
  | 4 => 3
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x5cd5ffe4
  | 4, 0 => 0x5c6cdd913f1ec05436b810f3
  | 5, 0 => 0x3eb59e01
  | _, _ => 0
def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def stateW : Nat → Nat
  | 3 => 16
  | 4 => 19
  | 5 => 19
  | _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0xa884
  | 4, 0, 0 => 0x11a2146a8a6b115
  | 5, 0, 0 => 0x68d15
  | _, _, _ => 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 3 0) :: stateWiresD n (ids >>> 3)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 3 0) :: stateWiresS n (ids >>> 3)
theorem stateWiresD_eq (n ids : Nat) : stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp only [stateWiresD, stateWiresS, List.map_cons, wireDAt_eq, wireSAt, ih]
def SD (s j : Nat) : List (Nat × Nat × Nat) := let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16); stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat := let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16); stateWiresS (packed &&& 15) (packed >>> 4)
theorem SD_eq (s j : Nat) : SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := stateWiresD_eq _ _
def idxH (s h : Nat) : Nat := bsr (htAt s) h 3 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 2654435769 zs)
def CN : Nat → Nat
  | _ => 0
def CH : Nat → Nat → Nat
  | _, _ => 0
def CV : Nat → Nat → Nat
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 2 0 (CN s)
def checkCutByIdx (_s : Nat) (_ws : List Nat) (_hint : Nat) : Bool := false
def cutHitH (s h : Nat) (ws : List Nat) : Bool := let i := cidxH s h; decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 52 (i % 32))
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 2654435769 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 2654435769 ys) ys = true) : ¬ RunD dom_x4_1 goalM u ys := by
  simp [cutHitH, checkCutByIdx] at h
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_x4_1 goalM u ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := [[(0xf000f000f000f0, 4)], [(0x2222222222222222, 1)], [(0x2222222222222222, 1), (0xf000f000f000f0, 4)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_x4_1 == dom_x4_1) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 2654435769 zs symsG zs (hk 2654435769 zs)
theorem ori_ok {u ys} (h : RunD dom_x4_1 goalM u ys) : RunD dom_x4_1 goalM u (ori ys) := pickMin_runD 2654435769 ys h symsG ys (hk 2654435769 ys) symsG_ok h
def Z (s : Nat) := bar dom_x4_1 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 2654435769 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 3 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 3 0 = true)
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
def RootG (s : Nat) : Bool := scr dom_x4_1 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel
set_option maxRecDepth 40000 in
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
set_option maxRecDepth 40000 in
theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_x4_1 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr; rw [Bool.or_eq_true, Bool.or_eq_true] at hr
  rcases hr with (hscr | hcut) | hf
  · have hno := scr_no pool6G h; rw [hscr] at hno; contradiction
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
set_option maxRecDepth 40000 in
theorem noCircuit : Lower dom_x4_1 roots_x4_1 goal_x4_1 6 := by
  intro p bank hr ha; by_contra! hsmall
  have hnc : ¬ IsConst dom_x4_1 goal_x4_1 := by
    have h0 : isConstB dom_x4_1 goal_x4_1 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]; exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction
end S_x4_1
theorem low_x4_1 : Lower dom_x4_1 roots_x4_1 goal_x4_1 6 := S_x4_1.noCircuit

namespace S_x5_0
def pairsG : List (Nat × Nat) := [(5, 13), (5, 21), (6, 14), (6, 22), (7, 15), (7, 23), (9, 13), (9, 25), (10, 14), (10, 26), (11, 15), (11, 27), (12, 13), (12, 14), (17, 21), (17, 25), (18, 22), (18, 26), (19, 23), (19, 27), (20, 21), (20, 22), (24, 25), (24, 26), (28, 29), (28, 30), (7, 13), (7, 14), (7, 21), (7, 22), (7, 25), (7, 26), (11, 13), (11, 14), (11, 21), (11, 22), (11, 25), (11, 26), (19, 13), (19, 14), (19, 21), (19, 22), (19, 25), (19, 26), (28, 13), (28, 14), (28, 21), (28, 22), (28, 25), (28, 26)]
def r1sG : List Nat := [5, 5, 6, 6, 7, 7, 9, 9, 10, 10, 11, 11, 12, 12, 17, 17, 18, 18, 19, 19, 20, 20, 24, 24, 28, 28, 7, 7, 7, 7, 7, 7, 11, 11, 11, 11, 11, 11, 19, 19, 19, 19, 19, 19, 28, 28, 28, 28, 28, 28]
def r2sG : List Nat := [13, 21, 14, 22, 15, 23, 13, 25, 14, 26, 15, 27, 13, 14, 21, 25, 22, 26, 23, 27, 21, 22, 25, 26, 29, 30, 13, 14, 21, 22, 25, 26, 13, 14, 21, 22, 25, 26, 13, 14, 21, 22, 25, 26, 13, 14, 21, 22, 25, 26]
def mpG : Nat := 0x3ffffffffffff
def pool6G : List Nat := [12125013087501]
def xsM : List Nat := roots_x5_0.map (· &&& dom_x5_0)
def goalM : Nat := goal_x5_0 &&& dom_x5_0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffff000000000000ff00ff0000000000f0f0f0f000000000eeeeeeee00000000cccccccc00000000aaaaaaaa
  | _, _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 256) (i / 16 % 16)) 64 (i % 16)
def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3ffc003ffc0003f03f03c03fc03f000ff30303f00ffffc0fcfff00ffffc0f0f3c00ffffc0cccf3
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3cf3cf3ffcaaa33cf3cfcabfd50f3cf3f35757f3ffffffffffff2aaaaaaaf2f3c15555555cdcf3
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 52 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 52 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat := if i < 6 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireSAt (i : Nat) : Nat := if i < 6 then wireAt i else 0
def wireDOK (i : Nat) : Bool := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 6 0 = true := by decide +kernel
theorem wireDAt_eq (i : Nat) : wireDAt i = (let w := if i < 6 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt; split
  · next hi => have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega); simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h; simp [h.1, h.2]
  · simp [projBit_zero]
def NN : Nat → Nat
  | 4 => 1
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xdbcf26b3
  | 5, 0 => 0x9ae692ef
  | _, _ => 0
def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def stateW : Nat → Nat
  | 4 => 16
  | 5 => 19
  | _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xb1a4
  | 5, 0, 0 => 0x58c85
  | _, _, _ => 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 3 0) :: stateWiresD n (ids >>> 3)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 3 0) :: stateWiresS n (ids >>> 3)
theorem stateWiresD_eq (n ids : Nat) : stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp only [stateWiresD, stateWiresS, List.map_cons, wireDAt_eq, wireSAt, ih]
def SD (s j : Nat) : List (Nat × Nat × Nat) := let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16); stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat := let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16); stateWiresS (packed &&& 15) (packed >>> 4)
theorem SD_eq (s j : Nat) : SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := stateWiresD_eq _ _
def idxH (s h : Nat) : Nat := bsr (htAt s) h 2 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 2654435769 zs)
def CN : Nat → Nat
  | _ => 0
def CH : Nat → Nat → Nat
  | _, _ => 0
def CV : Nat → Nat → Nat
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 2 0 (CN s)
def checkCutByIdx (_s : Nat) (_ws : List Nat) (_hint : Nat) : Bool := false
def cutHitH (s h : Nat) (ws : List Nat) : Bool := let i := cidxH s h; decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 52 (i % 32))
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 2654435769 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 2654435769 ys) ys = true) : ¬ RunD dom_x5_0 goalM u ys := by
  simp [cutHitH, checkCutByIdx] at h
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_x5_0 goalM u ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := [[(0xff000000ff00, 8)], [(0xf000f000f000f0, 4)], [(0xf000f000f000f0, 4), (0xff000000ff00, 8)], [(0xf0f00000f0f0, 12), (0xff000000ff00, 8)], [(0xf0f00000f0f0, 12)], [(0x2222222222222222, 1)], [(0x2222222222222222, 1), (0xff000000ff00, 8)], [(0x2222222222222222, 1), (0xf000f000f000f0, 4)], [(0x2222222222222222, 1), (0xf000f000f000f0, 4), (0xff000000ff00, 8)], [(0x2222222222222222, 1), (0xf0f00000f0f0, 12), (0xff000000ff00, 8)], [(0x2222222222222222, 1), (0xf0f00000f0f0, 12)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_x5_0 == dom_x5_0) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 2654435769 zs symsG zs (hk 2654435769 zs)
theorem ori_ok {u ys} (h : RunD dom_x5_0 goalM u ys) : RunD dom_x5_0 goalM u (ori ys) := pickMin_runD 2654435769 ys h symsG ys (hk 2654435769 ys) symsG_ok h
def Z (s : Nat) := bar dom_x5_0 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 2654435769 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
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
def RootG (s : Nat) : Bool := scr dom_x5_0 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel
set_option maxRecDepth 40000 in
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
set_option maxRecDepth 40000 in
theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_x5_0 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr; rw [Bool.or_eq_true, Bool.or_eq_true] at hr
  rcases hr with (hscr | hcut) | hf
  · have hno := scr_no pool6G h; rw [hscr] at hno; contradiction
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
set_option maxRecDepth 40000 in
theorem noCircuit : Lower dom_x5_0 roots_x5_0 goal_x5_0 6 := by
  intro p bank hr ha; by_contra! hsmall
  have hnc : ¬ IsConst dom_x5_0 goal_x5_0 := by
    have h0 : isConstB dom_x5_0 goal_x5_0 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]; exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction
end S_x5_0
theorem low_x5_0 : Lower dom_x5_0 roots_x5_0 goal_x5_0 6 := S_x5_0.noCircuit

namespace S_63
def pairsG : List (Nat × Nat) := [(5, 13), (5, 21), (6, 14), (6, 22), (6, 38), (7, 15), (7, 23), (7, 39), (9, 13), (9, 25), (9, 41), (10, 14), (10, 26), (11, 15), (11, 27), (11, 43), (12, 13), (12, 14), (17, 21), (17, 25), (18, 22), (18, 26), (19, 23), (19, 27), (19, 51), (20, 21), (20, 22), (24, 25), (24, 26), (28, 29), (28, 30), (33, 41), (34, 38), (35, 39), (35, 43), (35, 51), (36, 38), (37, 39), (37, 45), (37, 53), (40, 41), (42, 43), (42, 46), (42, 58), (44, 45), (44, 46), (49, 51), (49, 53), (49, 57), (50, 51), (50, 54), (50, 58), (52, 53), (52, 54), (56, 57), (56, 58), (60, 61), (60, 62), (7, 13), (7, 14), (7, 21), (7, 22), (7, 25), (7, 26), (7, 38), (7, 41), (7, 51), (11, 13), (11, 14), (11, 21), (11, 22), (11, 25), (11, 26), (11, 38), (11, 41), (11, 51), (19, 13), (19, 14), (19, 21), (19, 22), (19, 25), (19, 26), (19, 38), (19, 41), (35, 13), (35, 14), (35, 21), (35, 22), (35, 25), (35, 26), (35, 38), (35, 41), (37, 13), (37, 14), (37, 21), (37, 22), (37, 25), (37, 26), (37, 38), (37, 41), (37, 51), (42, 13), (42, 14), (42, 21), (42, 22), (42, 25), (42, 26), (42, 38), (42, 41), (42, 51), (49, 13), (49, 14), (49, 21), (49, 22), (49, 25), (49, 26), (49, 38), (49, 41), (50, 13), (50, 14), (50, 21), (50, 22), (50, 25), (50, 26), (50, 38), (50, 41), (60, 13), (60, 14), (60, 21), (60, 22), (60, 25), (60, 26), (60, 38), (60, 41), (60, 51)]
def r1sG : List Nat := [5, 5, 6, 6, 6, 7, 7, 7, 9, 9, 9, 10, 10, 11, 11, 11, 12, 12, 17, 17, 18, 18, 19, 19, 19, 20, 20, 24, 24, 28, 28, 33, 34, 35, 35, 35, 36, 37, 37, 37, 40, 42, 42, 42, 44, 44, 49, 49, 49, 50, 50, 50, 52, 52, 56, 56, 60, 60, 7, 7, 7, 7, 7, 7, 7, 7, 7, 11, 11, 11, 11, 11, 11, 11, 11, 11, 19, 19, 19, 19, 19, 19, 19, 19, 35, 35, 35, 35, 35, 35, 35, 35, 37, 37, 37, 37, 37, 37, 37, 37, 37, 42, 42, 42, 42, 42, 42, 42, 42, 42, 49, 49, 49, 49, 49, 49, 49, 49, 50, 50, 50, 50, 50, 50, 50, 50, 60, 60, 60, 60, 60, 60, 60, 60, 60]
def r2sG : List Nat := [13, 21, 14, 22, 38, 15, 23, 39, 13, 25, 41, 14, 26, 15, 27, 43, 13, 14, 21, 25, 22, 26, 23, 27, 51, 21, 22, 25, 26, 29, 30, 41, 38, 39, 43, 51, 38, 39, 45, 53, 41, 43, 46, 58, 45, 46, 51, 53, 57, 51, 54, 58, 53, 54, 57, 58, 61, 62, 13, 14, 21, 22, 25, 26, 38, 41, 51, 13, 14, 21, 22, 25, 26, 38, 41, 51, 13, 14, 21, 22, 25, 26, 38, 41, 13, 14, 21, 22, 25, 26, 38, 41, 13, 14, 21, 22, 25, 26, 38, 41, 51, 13, 14, 21, 22, 25, 26, 38, 41, 51, 13, 14, 21, 22, 25, 26, 38, 41, 13, 14, 21, 22, 25, 26, 38, 41, 13, 14, 21, 22, 25, 26, 38, 41, 51]
def mpG : Nat := 0x7fffffffffffffffffffffffffffffffff
def pool6G : List Nat := [66001385688334, 66018649643545, 66053144253973, 66053127477530, 46209740377638, 38530473728297, 66186271462678, 66018649640461, 55005833399590, 12125517452557, 38513158982950]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f0f000f0f0f000f00ff000f00ff000f000f0f0f0f0f000f000f000f000f0000ffffffffffff0000ffff0000ffff0000ffff000000000000ff000000ff000000f0f00000f0f00000cccc0000cccc0000aaaa0000aaaa00000fff00000fff00000f0f0f0f0f0f00000f0f00000f0f000000ff000000ff00000000ffffffff
  | 0, 1 => 0x50f050f050f050f05050f0f05050f0f050505050f0f0f0f03030f0f03030f0f030303030f0f0f0f00ff00ff00ff00ff00ff00ff0000000000ff00f000ff00f000ff000000ff000000ff00000000000000f000f000f000f000cc00cc00cc00cc00cc000000cc000000aa00aa00aa00aa00aa000000aa0000005f005f005f005f
  | 0, 2 => 0x5555ffff5555ffff555555ff555555ff55555555ffffffff55555555555555553333ffff3333ffff33333f3f33333f3f33333333333333330f0f0f0f0f0f0f0f0f0f0f0f000000000f0f0f000f0f0f000f0f00000f0f00000f000f000f000f000c0c0c0c0c0c0c0c0c0c0c0c000000000a0a0a0a0a0a0a0a0a0a0a0a00000000
  | 0, 3 => 0xccc0c0c0ccc0c0c0cc00cc00cc00cc00c0c0c0c0c0c0c0c0aaaaaaaaaaaaaaaaaaaaaaaa00000000aaaaaaa0aaaaaaa0aaaaaa00aaaaaa00aaaaa0a0aaaaa0a0aaaa0000aaaa0000aaaa000000000000aaa0aaa0aaa0aaa0aaa0aa00aaa0aa00aa00aaaaaa00aaaaaa00aa00aa00aa00a0a0aaaaa0a0aaaaa0a0a0a0a0a0a0a0
  | 0, 4 => 0xf0f0f000f0f0f000f0f00000fffffffff0f00000f0f00000f000fffff000fffff000f000fffffffff000f000f000f000eaeaeac0eaeaeac0cccccccccccccccccccccccc00000000ccccccc0ccccccc0cccccc00cccccc00ccccc0c0ccccc0c0ccccc000ccccc000cccc0000cccc0000ccc0ccc0ccc0ccc0ccc0cc00ccc0cc00
  | 0, 5 => 0xfafaf0f0aaaa0000fafaaaaaf0f00000faf0faf0faf0faf0faf0faf0aa00aa00faaaf000faaaf000f0fff0fff0f0f0f0f0fff0f0f0fff0f0f0fcf0fcf0fcf0fcf0faf0faf0faf0faf0f0fffff0f0fffff0f0fffff0f0f0f0f0f0ffff00000000f0f0fff0f0f0fff0f0f0fcfcf0f0fcfcf0f0f0f0f0f0f0f0f0f0f0f000000000
  | 0, 6 => 0xff00ff00ff00ff00ff00ff0000000000ff00f000ff00f000ff000000ffffffffff000000ff000000fcfcfcfcf0f0f0f0fcfcf0f0fcfcf0f0fcfcccccf0f00000fcf0fcf0fcf0fcf0fcf0fcf0cc00cc00fcf0cc00fcf0cc00fcccfcccf000f000fafafafaf0f0f0f0fafafaf0fafafaf0fafaf0f0fafaf0f0fafaf0f0f0f0f0f0
  | 0, 7 => 0xffccffc000000000ffccff00ffccff00ffc0ffc0ffc0ffc0ffc0c0c0ffc0c0c0ffaaffaaff00ff00ffaaffa0ffaaffa0ffaaff00ffaaff00ffaaff00ff00ff00ffaaff00aaaa0000ffa0ffa0ffa0ffa0ff0fff00ff0fff00ff0cff0cff0cff0cff00ffffff00ffffff00ffffff00ff00ff00ffccff00ffccff00ff0fff00ff0f
  | 0, 8 => 0xffff00f0ffff00f0ffff00aaffff00aaffff0000ffff0000ffff000000000000fffafffafff0fff0fffafff0fffafff0fff0fff0fff0fff0fff0fff0ff00ff00fff0fff0f0f0f0f0fff0fff000000000fff0ff00fff0ff00fff0f0f0fff0f0f0fff0f0f0ff000000fff0f0f000000000fff00000fff00000ffccffccff00ff00
  | 0, 9 => 0xfffff0f0fffff0f0fffff0f0ffff0000fffff0f0f0f0f0f0fffff0f000000000fffff000fffff000fffff000f000f000fffff00000000000ffffccccffff0000ffffcc00ffffcc00ffffcc00cc00cc00ffffc0c0c0c0c0c0ffffaaaaffff0000ffffaa00ffffaa00ffffa0a0ffffa0a0ffff0a0affff0a0affff00ffffff0000
  | 0, 10 => 0xffffffff00000000fffffff0fffffff0fffffff0fff0fff0fffffff0ff00ff00fffffff000000000ffffff00ffffff00ffffff00ffff0000ffffff00ff00ff00ffffff0000000000
  | _, _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 256) (i / 16 % 16)) 64 (i % 16)
def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x1ff0000007fc0030f0000300ff0000003fe00ff00ffffc000e0f0000f8fc000000001ffff00ffffc0000ee8000e7e30000003ffffff00ffffc000fff8000ffff0000003fe00ffffff800000f0f99fcff000000003fe00ff00ff800000f0f8000ff00000000001ffff00007fc0000ff800000ff0000000000000ffffffc0000007fffffff
  | 0, 1 => 0x3fffffe00ffffff8000fcf0f81fcff00003fffc01ffffff007fc0fc0ff81fc00ff003fffc0000ffffff8000fc00f99fcff00003fffc0000ffff000000fc00f81fc00000000003ffffffffffffc003fffffffffff0000003ffffff00ffffc003fff8003ffff0000003ffffff0000000003fff800000000000003fe000000ff800003f000003ff00
  | 0, 2 => 0x3fffc000000ff000003fc00007fc0000003fffc00000000000003fc00000000000000000001ff0000007fc3000f0060000ff003fc000000ffff007fc0e000f01f000fc003fc00000000ff000000e000001f0000000003fc01ffffff007fc01c0ee81cc00e300003fc000000ff0000001c00001cc0000003fffc0000ffff000003fc01f87fc001c
  | 0, 3 => 0x3fffffe00ffff00000cfcf0f99fc1800003fc03fe00ff00ff800ce0f0f9830ff00003fc03fe0000ffff800ce0f0119fcff0000003fffe00ff00ff800c1cf0f980cff0000003fc000000ffff800c1c10099fcff00003fffc01ffffff007fc3fc0ff87fc00ff003fffc01ffff00000003fc0ff80000000003fffc01ff00ff007fc3fc0f007fc00ff
  | 0, 4 => 0x3fffffe00ff0000000cfcf0f80000000003fffffe0000ffff800cfcf0019fcff00003fffc000000ff00000cfc00019fc00000000003fe000000ff800c00f001800ff00003fc03fe00ffffff8000e0e0f01f0f800003fc03fe00ff00000000e0e0f0000000000003fc0000ffffff80001c00e81cce70000003fc0000ff000000001c00e80000000
  | 0, 5 => 0x7fffc03ffffff00ffffffe3ffffe33ffff7fffc03ffffff00007fffe3ffffe3318ff7fffc03fe0000ffffffffe3f117fffffff7fffc03fe00000000003fe3f117e33181c7fc03ffffffff00ffffff1fffffe0fffff7fc03ffffffff00ff803f1fffffe0fff037fc03fc01ff000000003f1f1f0fe0f0703003fffffe00ffffff800cfcf0f99fcff00
  | 0, 6 => 0x3fc000000ff0000001c00001cc000000003fc000000000000001c00000000000000000001ff0000ffffc0000e00000e7e3000000000000000ff8000000000000e700000000001ffff00ffffc0000ee8000e7e3000000000000000ff8000000000000e700000000001ffff00ffffc0000ee8000e7e3000000001ff0000007fc0000e0000000e3
  | 0, 7 => 0x7fc000000000000fc0000003fe000000ff800000e000000f800000000000000000007fc000000000000fc00003fc01ffffffffffc01c0ee81cce7e300003fc01ffff000000001c0ee8000000000003fc01ff00ffffffc01c0e001cce7e300003fc000000ffff80001c00001cce70000003fc01ff00ff007fc01c0e001cc00e3
  | 0, 8 => 0x3fc03fe00ff00000000e0e0f00000000003fc03fe0000ffffffc0e0e0001f0f8fc003fc03fe0000ffff8000e0e0001f0f800003fc00000000ff007fc0e000001f000fc003fc00000000ff000000e000001f00000003fc00000000ff000000e000001f000000000003fe000000ffffc000e000000f8fc0000003fe000000ff800000e000000f800
  | 0, 9 => 0x7fc00000000000000003303000660300007fc0000000000fffffff3000007fffffff7fc00000000000000003300000660000007fc0003ffffff00fffff003fffe003ffff7fc0000000000fffffff0030007fffffff7fc000000000000000030030006003000000003fc000000ffffffc01c00001cce7fc003fc03fe00ffffffffc0e0e0f01f0f8fc
  | 0, 10 => 0x7fc03fc01ffffff007ff31f0fee7cf00ff7fc0003ffffff00fffff303fffe603ffff7fc0003ffffff00007ff303fffe60300ff7fc0003ffffff0000003303fff800000007fc0003ffff0000fffff303ff06603ffff7fc0003ffffff00fffff303eff6603f8ff7fc000001ff0000007ff3030f0660300ff7fc000001ff0000000033030f000000000
  | 0, 11 => 0x7fc03fc01ff00ff0000331f0f001cc00007fc03fc01ffff000000331c0eee60000007fc000001ff0000fffff3030f06603e7ff7fc000001ff0000ff8033030f00000e7007fc03fc000000ff0000301f00061cf00007fffffc01ffff00007ff3ff0ffe60300ff7fffffc01ff00ff007ff3ff0f067ff00ff7fffc0001ffffff007ff3e30ff67f300ff
  | 0, 12 => 0x7fc0003ffff0000fffff303ef06603f8ff7fc0003ffff0000ff803303ef00000f8007fc0003fe000000ff803300e006600f8007fffc03fe00ff00000030e3e0f600300007fc03fc01ffff00007ff31f0fee60300ff7fc03fc01ff00fffffff31f0f067cfe7ff7fc03fc01ff00ff007ff31f0f067cf00ff7fc03fc01ff0000007ff31f0f0660300ff
  | 0, 13 => 0x7fc0003fe000000ff803c03f007803ff007fc0003fe00000000003c03f00000000007fc00000000000000003c03000780300007fc0000000000fffffffc000007fffffff7fc00000000000000003c00000780000007fffc03ffffff00007ff3e3eff660300ff7fffc0001ff00ff007ff3e30f067f300ff7fffc03fe00ff00000033e0e0f66000000
  | 0, 14 => 0x7fc03fffe0000ff00003c1ff0001cc00007fc0003ffff0000fffffc03fe07803ffe37fffffffe0000ffff803cfff0079ffff007fffc03fe00ffffff803ce3f0f79f3ff007fc0003ffffff00fffffc03ffff803ffff7fc0003ffffff00ff803c03ffff803ff007fc0003fe00ff00fffffc03f0f7803fffc7fc0003fe00ff00ff803c03f0ff803ff00
  | 0, 15 => 0x7fffc03fe00000000003ce3f00000000007fffc03fe0000ffff803ce3f0079f3ff007fc0003fe000000fffffc03f007803fffc7fc000000000000007ffc00000780000fc7fc03ffffffff00ff803c1ffeef803ff007fc03ffffff00fffffffc1ffe079cfffe37fc03fffe0000ffff803c1ff0079cfff007fc03fffe000000ff803c1ff007803ff00
  | 1, 0 => 0x7fc0003ffff0000007fff03ff0660300ff7fc0003ffff000000003f03ff0000000007fc0003fe000000ff803f03f007e03ff007fc000001ff0000007fff030f07e0300ff7fc000001ff000000003f030f0780000007fc000001ff000000003f030f0000000007fc00000000000000003f000007e0000007fffc03fe00ff00ff803ce3f0f7803ff00
  | 1, 1 => 0x7fffffc01ff00ff007ffffc0f07ffc00ff7fffffc01ffffff007ffffc0eefffc00e37fffffc000000ff00003ffc0007ffc00007fffffc0000000000003ffc000000000007fc03ffffffff00ffffff1fffefe03ffff7fc03ffffff00ffffffff1fff07fcfffff7fc0003ffff0000ffffff03ff07e03ffff7fc0003ffff0000ff803f03ff07803ff00
  | 1, 2 => 0x7fffffffe0000ffff803ffce007ffcf8007fffffffe000000ff803ffce000000f8007fffffc00000000007ffffc000000000fc7fffffc01ffffff00003ffc0eefffc00007fffffc000000ffff803ffc0007ffce7007fffffc01ff00ff007ffffc0e07ffc00e37fffffc0000ffffff803ffc00efffce7007fffffc01ffffff00003ffc0fffffc0000
  | 1, 3 => 0x7fffffc01ff00ff007fffff0f07fff00ff7fffffc01ff00ff00003fff0f07ffc00007fffffc01ff0000007fffff0f0660300ff7fffffc01ff000000003fff0f0000000007fffffc000000ff00003fff0007fff00007fffffc0000000000003fff000600300007fffffc0000000000003fff000000000007fffffffe00ffff00003ffce0f7ffc0000
  | 1, 4 => 0x7ffffffffff00ffffffffffff07fffffff7ffffffffff0000ffffffffff07e03ffff7ffffffffff0000ff803fffff07803ff007ffffffffff000000003fffff0000000007fffffffe0000ffff803ffff007fffff007fffffffe0000ff00003ffff007ffc00007fffffffe000000ff803ffff007803ff007fffffffe00000000003ffff0000000000
  | 1, 5 => 0x7ffffffffffff0000003ffffff80000000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x10d0d0c864343432190c003473000329b5109090884424242211080026370002a8b420606050281818140a040013668001a5a1303030180c0c0c060300000337800084902c2c2c160b0b0b0582c000030498a8d600202020100808080402000003048000840010101008040404020100000033000000900fcfcfc7e3f3f3f1f8fc0000007eff7b6f
  | 0, 1 => 0x602020301808080c060002430c81008400501010281404040a050002403b010000904c0c0c261303030984c002400819a8520040000020100000080400024008010000003fffffdfeffffff7fbfc003777feffffff30f0f0d86c3c3c361b0c0037778003adb5303030180c0c0c0603000037778000849020e0e0d0683838341a0c0037448003ad25
  | 0, 2 => 0x4303032190c0c0c8643036c0880754004a4000002010000008040036c088010000001313130984c4c4c261303480b3065400da521212291484848a452026403b055000d842020221108080884420264008055000484101012090404048241012c0aa034400c24101012090404048241012c08803440042521212291484848a452026401905100018
  | 0, 3 => 0x480808241202020904808a480811201000282828140a0a0a050280880b04902094000c0c0c060303030180c088080018a8520024242412090909048240410304880886002c2c2c160b0b0b0582c041010098a856005313132994c4c4ca653036c0bb075400da501010281404040a050036c0bb010000905313132994c4c4ca653036c0bb075400da
  | 0, 4 => 0x602020301808080c0600cb4b0c810084006c2c2c361b0b0b0d86c0cb4b0c99a8d6004c0c0c261303030984c0cb480819a852002c2c2c160b0b0b0582c0c90b0498a8d600480808241202020904808a4a0c11a0d000400000201000000804008a4a0c01008000642424321909090c864043430c8988c600602020301808080c060043430c81008400
  | 0, 5 => 0x3afafadd6ebebeb75baeac3f77d433bdbd1a9a9a8d46a6a6a351aaac2c335432189c1fdfdfcfe7f7f7f3f9feac2c117eff7b7f1a9a9a8d46a6a6a351aaac2c115432181c35f5f5daed7d7d76bb5d51b7f7aa0fafb725656552a9595954aa555193c4aa0d870325656552a9595954aa555191c0aa0d07036c2c2c361b0b0b0d86c0cb4b0c99a8d600
  | 0, 6 => 0x4505052291414148a45153c0882bcc42424000002010000008040153c0880100000025656552a9595954aa555193e6aacde7e325656552a9595954aa555193c4aacde76324646452291919148a45411366a889e7a124646452291919148a45411344a889e72121616150a85858542a151093e6a245a5e301414140a050505028151090e2224521e3
  | 0, 7 => 0x1a9a9a8d46a6a6a351aaac2c3354f278fc0888888442222221108a882e0450a2f8241292928944a4a4a2512a242433445228fc65656572b959595cae5553d3eeabcde7e3602020301808080c060153d3ee8100848065656572b959595cae5553d3eeabcde7e365656572b959595cae5553d3ccabcde76345454562b1515158ac5553d0ea2bcd63e3
  | 0, 8 => 0x501010281404040a0502ae6e3f010080905a9a9aad56a6a6ab55aaae6e3f55f2f8fc4a8a8aa552a2a2a954aaae6e0c55f2f86c5a9a9aad56a6a6ab55aaae6c3b55f278fc4a8a8aa552a2a2a954aaae6c0855f2786c4a0a0a251282828944a2ae480855f050481a9a9a8d46a6a6a351aaac2e3754f2f8fc0a8a8a8542a2a2a150aaac2e0454f2f86c
  | 0, 9 => 0x3c3c3c1e0f0f0f0783f34b4c06657296f0fcfcfc7e3f3f3f1f8ff3480807eff7b6f0303030180c0c0c060333480806654004a30f0f0d86c3c3c361b0f003777e003adb50fcfcfc7e3f3f3f1f8ff0034407eff7b6f00c0c0c060303030180f0034406003292577f7f7fbfdfdfdfeff7f77f7ffefdfefff5a9a9aad56a6a6ab55aaae6e3f55f2f8fc
  | 0, 10 => 0x53d3d3e9f4f4f4fa7d3f36f4fb675729ff33f3f3d9ecfcfcf67b3f34b7f7e657adff33f3f3d9ecfcfcf67b3f34b7f7e657adff303030180c0c0c06030334b7f78000849033f3f3d9ecfcfcf67b3f34b7f7e657adff13d3d3c9e4f4f4f2793f34b6f76657a9ff13d3d3c9e4f4f4f2793f34b4f3665729ff1010100804040402010334b4f300000090
  | 0, 11 => 0x5515152a9545454aa55377f4fb2bcc42d26323233198c8c8cc663377d3eee75484ca37f7f7dbedfdfdf6fb7f75b7f7eedfefff3474745a2d1d1d168b4775b7f7a889e7b145c5c5e2f1717178bc5f53f4c86bcf6b6753d3d3e9f4f4f4fa7d3f36f4fb675729ff53d3d3e9f4f4f4fa7d3f36f4fb675729ff53d3d3e9f4f4f4fa7d3f36f4fb675729ff
  | 0, 12 => 0x1bdbdbcde6f6f6f379bfbcbef776f7f9ff1898988c46262623118bbcbef750a2f8b40b8b8b85c2e2e2e170bbbcae8476f6f86e50d0d0e87434343a1d0fae7e7f6103a9b573f3f3f9fcfcfcfe7f3f77f7ffe757adff77f7f7fbfdfdfdfeff7f77f7ffefdfefff57d7d7ebf5f5f5fafd7f77f4fb6fdf6bff53d3d3e9f4f4f4fa7d3f77f4fb675729ff
  | 0, 13 => 0x2cececd66b3b3b359acfc93f44f8abff2520202010080808040203c93f44800084000cccccc66333333198cfc93c4078ab7b250fcfcfc7e3f3f3f1f8ffc908007eff7b6f0c0c0c060303030180c3c9080078a8520053d3d3e9f4f4f4fa7d3fbefeff6757a9ff5bdbdbedf6f6f6fb7dbfbefcfb77f779ff5313132994c4c4ca6533beeebf675480da
  | 0, 14 => 0x652525329949494ca653dbffccabccc6422dededd6eb7b7b75badfd9bfe6faefffe76cececf67b3b3b3d9ecfcb7f4cf9abff256cececf67b3b3b3d9ecfcb7f4cf9abff253cfcfcde6f3f3f379bcfc93f77f8abffb53cfcfcde6f3f3f379bcfc93f77f8abffb53cfcfcde6f3f3f379bcfc93f77f8abffb52cececd66b3b3b359acfc93f44f8abff25
  | 0, 15 => 0x703030381c0c0c0e0703ef7f7f810084906eeeeef77bbbbbbddeefef7f4cfdfbff6d3efefedf6fbfbfb7dbefed3f77fcfbfffd1e9e9e8f47a7a7a3d1ebed2c337cfa7afc6cececf67b3b3b3d9ecfdbffeef9abffa56dededf6fb7b7b7dbedfdbffeefbefffe76dededf6fb7b7b7dbedfdbffccfbefff676cececf67b3b3b3d9ecfdbffccf9abff25
  | 1, 0 => 0x33f3f3d9ecfcfcf67b3ffdbff7e657adff303030180c0c0c060303fdbff7800084902fefefd7ebfbfbf5fafffdbfc4feffff6f1fdfdfcfe7f7f7f3f9fffdbcf37eff7bff1c1c1c0e0707070381c3fdbcf378a8529010101008040404020103fdbcf3000000900f0f0f0783c3c3c1e0f3fd88807efc524a7cfcfcfe7f3f3f3f9fcfef7f7ff9abffb5
  | 1, 1 => 0x5f1f1f2f97c7c7cbe5f3ffc8bb7ffc52da4f0f0f2793c3c3c9e4f3ffc8aa7ffc52ca4f0f0f2793c3c3c9e4f3ffc8887ffc524a40000020100000080403ffc888010000007fffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffff3fffffdfeffffff7fbfffdbff7feffffff3cfcfcde6f3f3f379bcffdbff7f8abffb5
  | 1, 2 => 0x4f8f8fa7d3e3e3e9f4fbffee8c7ffefa6e488888a452222229148bffee8c51a2f824529292a954a4a4aa552bffecbb455228fc6f2f2f379bcbcbcde6f3ffdbeefffcd6ca6f6f6f77bbdbdbddeef7ffdbccfffdf76b4f4f4f67b3d3d3d9ecf7ffd8ea7ffd73eb6f2f2f379bcbcbcde6f3ffcb8cfffcd64a5f1f1f2f97c7c7cbe5f3ffc8bb7ffc52da
  | 1, 3 => 0x5fdfdfeff7f7f7fbfdfffffcfb7fff7bff5f1f1f2f97c7c7cbe5f3fffcfb7ffc52da53d3d3e9f4f4f4fa7d3ffffcfb675729ff501010281404040a0503fffcfb010000904fcfcfe7f3f3f3f9fcfffffcc87fff7b6f40c0c0e0703030381c0ffffcc86103292540000020100000080403fffcc8010000005f1f1f2f97c7c7cbe5f3ffeebf7ffcd2da
  | 1, 4 => 0x7fffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffff7cfcfcfe7f3f3f3f9fcffffffff9abffb5703030381c0c0c0e0703ffffff810084906fefeff7fbfbfbfdfeffffffccffffff6f6f2f2f379bcbcbcde6f3ffffccfffcd64a6cececf67b3b3b3d9ecfffffccf9abff25602020301808080c0603ffffcc81008400
  | 1, 5 => 0x703030381c0c0c0e0703ffffff81008490
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 136 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 136 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat := if i < 169 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireSAt (i : Nat) : Nat := if i < 169 then wireAt i else 0
def wireDOK (i : Nat) : Bool := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 169 0 = true := by decide +kernel
theorem wireDAt_eq (i : Nat) : wireDAt i = (let w := if i < 169 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt; split
  · next hi => have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega); simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h; simp [h.1, h.2]
  · simp [projBit_zero]
def NN : Nat → Nat
  | 6 => 67
  | 7 => 404
  | 8 => 171
  | 9 => 17
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 6, 0 => 0xc58e8a1fc2b075d4bb86f7e6b4d27e00adebb36ba4449d17a3d0901f9d809ed79ac4eae895d9a411841f37f98372f5938289138c762d47ac7153f3bf6f604c526b4f9189668bce4265fa23f164f798ca64cf843e6243ec525eab4c805e92e64558212841524c2d34509225664de7ef414dd6da264af83c8b48913be1461aaa214417ab9643487136428857313f29e6343cf2e81c3b9238a638d2d64636ef452933c9470e273d333625995fb522b4dd9a21364e181fa029ab1ebbaef418e085eb152f188410d49d4c1096b2b010103d4b0ecf9f9a0e7842d80e6aeafb0c15a6610acdb82e0a7f14320a07589b02b782e4025d23e8020eaee900ce769100c3db77
  | 6, 1 => 0xe47a75c6db8cb357ce5aa2a7
  | 7, 0 => 0x19a558b519846884197ac637193e4b0918fea6b818eaa6a3182b55c017a3d39a1794be6d173c3e021654c81c161d820e16184cee158b39de155d382a15204e2d151631771509abd114f177fd14d4e0c8146c13e513fa9b671373165c1326a0e41307524a12c91005112ec59e106a2c790f2d723e0f1567d00da5124d0d20722b0d041d2d0c7afee90c70fdd30bf1fbf50b521c4609fe10c809c2493809900b7809502d0508b7189b082d851c07c693300742973906fe10b006a953a8069335e8066f66ae066a779506565b2a0604717405e3a67305cd91fd055bd115052e0fef0507870103b54c2602e01ec902bda858027054240215d275012c288300d827f1
  | 7, 1 => 0x32f616833295706732641555324c06c731fef5fe31db900b317a8432314865e13146a0da313cc0de306c5cbf2fc537b12f919c072f6f724c2eac219c2dc6f2692db5653d2ba4f9872b5095922aec67482a7d65072a6331512a35a18f2a13fd3829f13dea29bd347929b9353b288ab868287efb6c279e17d92783828b276e7f2227378b4926f533b126b0520025f80f442592cc122564ba4d24f4f2d524bf9b87243f1ba12395741c23130f9421e1ad0f21c8adb2219c4be0216ff80220bdbf372083548d2045ecfb203577201ffd66d71dd317fe1d32b3791ce1ec881cc234b51c2c132f1bef042a1b9027be1b18550c1b001a4a1a9144b91a34c71d19b34a1a
  | 7, 2 => 0x492ec78d48c89c0648af6c61485ca1df47cc5b2d4749d7d34748b4b2473da9b146df71dd46845e8f463d896a460ea12f460db7444585b264456af377456849c044fc1ee5449c1a1043d7dd6e435c921842b2b64641d620ca41c1cdee4171c4d1416ce4ba4156ace03fa66a883f6363723f033ba73ee4d1bd3e300b1c3d8e8c2f3d73b6143d43cb4e3d375c563d2a952f3cb4683e3c4d561a3c01bbba3b0a0d013a1ddf853a052fb439955d89393e2db0392757ff3926413138f7108a384165e7383a82d7380be25536ef452936ebc37936b979ae361c149e35b1ca723562d832350ddb2c34f85a2e345e4bb73451dc3533f05ce333c5c55e338e79f33378668d
  | 7, 3 => 0x6751fb87674bfed066dc78d3668bce4265c908aa65b89db765addca66569ea6d63f0dc64635efbd5627f98e4603ac6535f53c0f95eea16975eb9c7805e92eee15dfc00285cc01a375c4ad97c5b7555135aa487435a32189c59f75675593ebdcd59140ce758e2fd1c58d321df58c6eb915837d9bd58069ffc575fde82571bb20257055dac56562a2655f3d42c55cd201455b880dd54c9d6d754251fc4540d715653df5f9153b82381536bd4a252f728775281dbd2526e23f4520d190651d3f16e518db4d851311d325103982e50e526404ff53aad4fea9d464eb818b44e1e3aa64e0cf7034d03a99b4ccc47494ca89b074c04372b4bad58bd4aeb3fd84940a83c
  | 7, 4 => 0x92d60a0790b4d9158f9ec3428e3a3f028cd2366e8c8e6fec8aa0a90c8a0eb36e88c9fe1088915b328718c0d28698f3ae86579de2855df7dc8529999d83e9c34683bcbf0883a4417f832ed6dc81839d4d80c0c4437e9ddd9c7dfe700f7d5f13c27d2fedc97d27f1be7c8d407f7c5cbd3e7c58dc047c3009187b91cd517b238f5a7a6eba3678818b2e78720ad777d113737765d05377656ad4765d23c074885c88743f6cb974175d5873e598bb73ca80ca71d7375c7158403570bd89626fd152246fb79f386f70bed76e8d1bc76e32c9086e2ec9ca6e156d896d7de0eb6d4be8826d463f886cdf4a4d6c5789ae6c0931736b4b2a2d69b1cc5d6952b9dc6939df8a
  | 7, 5 => 0xcc86886bcc314300cb15eb53ca8e4af7c90b44e5c8d8b8f8c7b07dc2c741352fc527758fc5142762c4a558d1c0fcf11cc0c4e13bc0692c99bf0243d6be60a722bd4ea627bc8a5669b6f0de87b5a2aac6b4769eb9b1c13ccab111b186b0a81599af9184e8af5845b9aee14807ad81a263ad368340ad066a8eac4b7f60abb185e7ab57cc7faae6806caae5dec1aa83dddba997cfa0a831ce64a6f0c3ffa6d95f57a6afc860a69c1696a697fe40a5fedf81a3613cb6a284a2aea27c766fa22e982ca1cdbb9ea15b5e049fba13729f08cd9a9e359d0f9deae9039cd456a39c71dafa9a68ff3099c0809c9919734598ffa22c960d5796956016b7950673869362a005
  | 7, 6 => 0xf34e4a15f1cb47b7f0200e28efe91000eaff01ace6c6da53e3a0a9d5e2104623e0c2677cdea5cce7dae1c1afda9d85abd73eade6d53aa6e2d180a0c2cff268c9cf482a8dcee5aee4ce73be49cd56385b
  | 8, 0 => 0x3e300b1c3cbb5ba43c642bcb3c586d6e3b6320d5392aecb6381e584937fd4730361c149e34a3069530f5bbcf30f2ddbf30ecf0842f2738cd2d5b9faa2ce332942b7fb5c72aa980a629d6501b29751684291e0d5f28ea03ee28e604b028b8ca2d27e599a227b787dd26c66de326b59b3124fe5ea924bf9b87249189c223a952a8236beb1622a79a1b223fdf09213b8197209cc7772021b0d22007eaa31d5ac5381c9214591c5f82ee19ef2be6197ac6371961969218b137f918a687ec1817761817fadee31666dc52148a079f12537059107f7d470fe8e7040f96fbee0e2907f208f390180663f4a305c0055d056647b9051075e804fa6172025b0f0101fa9012
  | 8, 1 => 0x887688528788ac5987078b598654d4f783e6c25e83e18d3e82c4660981c3dbb78004eab67db786117d2b3f847b9808f27a8c57127a4714d77938845c782e739d77ae5aa3778b898872f7503f70c6e6c0706c3da36d2005ed6c78b7f76a77f9a269b1cc5d68de9bd26866aeff6831ed156716da7f65b89db761b8ecfc616703465d3c9adf5c5177555bece9ac5b5dd7d8597c2841574b1ddf57336f715691d2bd54f9ef895298a417509088f14fc1804b4e113df34c6e0c474bd56a7c4b829ffa4ab9ef1b4a6fd5ee49a500fd4933b55f48e04c274789715447439695453a86b94497c2ec447caafb43a97a704289618d4099b42f40837c554069c9693ee0f3fb
  | 8, 2 => 0xf9982ee1f4f145d2f16fe968f16b1325f0690558ee24ffc7ebc75124e464f2f4dccd45abdb2cb70fd706d596c4b54baec4007446c11b2f89be37467bb44b6f8cb2c27054b27e43d4b05c815bb02c68a9ae53db6dacbdcdbbab57cc7fab2de56faa8f1ba0a62dcd8ba1d4771aa0e84436a05eb0b79ffa54be9f97d9159e7c848e9e359d0f9d8efd4b9d38b29c9befe179999dd41b982c71a195fc0822905aec008fb46e078dc6a7278b15a36f
  | 9, 0 => 0xf9982ee1f38f0373c7db49c9c4412da4c11b2f899380ea1b68de9bd255bea23252e77e664aaf6f6f486084d443a97a7037c904b02c10020927e599a21c8794ad08205f8d
  | 10, 0 => 0xc4412da4
  | _, _ => 0
def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def stateW : Nat → Nat
  | 6 => 60
  | 7 => 68
  | 8 => 68
  | 9 => 60
  | 10 => 52
  | _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 6, 0, 0 => 0xa88d6f514948600a885513c290a6008d7f6f51443c6006f51483c04006008d6f51392900600a88d513c2a1a600a8a38d84482c6009f8d85483c00600a88d85514839600a86f513c2a0a6008d6f443c2800600a88d6f512e29600a88d6f463c286007351483c08006008d482c281a00600a86f563c29076
  | 6, 0, 1 => 0xa8846f3c290a6008d85513c2900600a88d6f442c286a88d846f473f3c7008d6f513c2a006008d6f6c51482c600a8a38d843c29600a88d51443c1a600a851443c1a0a6006f3c29280a00600a86f514c3c296008d514e483c1a6008d6f483928006008d6f483c0f006006f514e483c0a6008d8551482c006
  | 6, 0, 2 => 0xa39f89483c00600a8483c281a0a6008d6f6c513c29600a873513c2908600a4816f51483c6006f51443c0a00600a8816f51483a600a88d51463c1a600a88d6f482c0f600a8a39f483c0c6006f514b483c0a600a8816f51443c600a48d51483c1a600a85148391a0a600a86f51482c04600a851483c0e0a6
  | 6, 0, 3 => 0xa88d6f51462c6006f514c483c006008d6f514b482c600a48d6f51482c6008551483c0a00600a89f8d483c0e600a8a39f89482c6009b6f51482c00600a86f51442c0a600483c281a0a00600a88d6f392928600513c291a0a00600a88d6f3c290f6008d6f51483a00600a88d51482e1a600a856483c1a076
  | 6, 0, 4 => 0xa88d876f443c600a88d443c281a600a8482c281a0a6
  | 7, 0, 0 => 0xa89f6f51483c177008d6f51483c2100700a89d8d6f483c28700a88d6f482c280a700a88d51483c1a01700a85148423c1a0a700a88d6f51443c32700a38d6f513c2900700a8736f51482c0a7008d6f51483c39007008d6f483c282400700a851483c1a0a01700a88d6f5551483c7008d6f5651483c00700a8a38d8551483c700a88d6f51483c0d7
  | 7, 0, 1 => 0xa88d6f483c3628700a88d6f483c2820700a8856f51483c0a700a88d5951483c1a7008d51483c3b1a19700a89b6f5148473c700a89f8d6f4d3c29700a8a38d7651483c700a88d756f51483c700a88d6f51482c0b700a88d736f51482c700a88d8551483c34700a89f51483c1a17700a88d776f51483c700a88d7a6f51483c700a88d51483c2b1a7
  | 7, 0, 2 => 0xa88d8a6f51483c700a88d7e6f483c287006f51483c370a00700a8766f51483c0a7008d6f513c291a0070000a88d85513c29600a88d51483c1a02700a89f8d51482c1a700a88d51483c2f1a700a28d6f5148473c700a8a18d6f513c29700a88d8551483c1a700a89f6f51482c0a700a89c8d6f483c2870000a88d6f513c2a6008d796f51483c007
  | 7, 0, 3 => 0xa88d6f51483c26700a88d51483c2d1a700a8a38d8951483c700a88d6f513c2909700a88d896f69483c7008d51483c371a00700a88d6f51482c27700a88d6f67483c28700a38d6f483c2800700a88d6f51483c10700a8a38951483c0a700a88d513c291a15700a86f513c290a09700a86f51483c2d0a700a88d8151483c1a700a89f8d896f3c297
  | 7, 0, 4 => 0xa86f6b51482c0a7006f51483c280a00700a88d6f483c3828700a88d866f513c29700a89b996f51483c700a89f8d51443c1a700a86f6e51482c0a700a88d5851483c1a7008d876f5148473c700a88d6f5851483c700a88d6f483c2822700a8908d51483c1a700a88d7c6f51483c700a8a78d6f51482c700a8514d483c1a0a700a8a36f5651483c7
  | 7, 0, 5 => 0xa88d6f51483c1d700a86f5351483c0a700a86f51483c140a7006f51483d3c0a00700a88951483c1a0a700a851483c1a0a06700a88d706f51483c700a8896f51483c0a7008d51483c281a00700a8a18d6f483c28700a88d51483c251a700008d6f514e483c600a8988d6f483c28700a86f51482c0a08700a851483c1a0a07700a39f6f51483c007
  | 7, 0, 6 => 0xa88d6f6b51443c700a88d6f483c2809700a88d51482c1a19700a89b6f51483c37700a88d6f51482c19700008d6f3c292800600a86f6a51483c0a700a88d6f6e51443c7008d51483d3c1a0070000a851482c1a0a6008d51483c1a0a00700a88d51483c1a06700a86f483c280a09700a88d6f5c51483c700a851483c1a140a700a88d7b6f483c287
  | 7, 0, 7 => 0xa86f51443c0a600a88d736f513c29700a88d866f483c28700a88d51483c1a18700a8a38d7d51483c700a8a38d8451483c700a8958d6f51483c700938d6f51483c00700a8a3898151483c700a88d6f51483c1f700a88d6f3c29280a700a8a38d51483c0c700a88d8851483c32700a8736f513c290a700a88d6f482c2825700a86f514837320a7
  | 7, 0, 8 => 0xa88d51423d3c1a7a88d896f51483c3980000a88d51443c1a600a88d716f51483c700a88d8b6f51483c70000a88d6f51443c600009b6f51483c00600a88d855148403c7008d6f51483c2b00700a86f483c32280a7008d6f51483c0100700a88d896f482c28700a88d6f62514839700a8716f51483c0a700a8968d6f51483c700a88d6f51483c1e7
  | 7, 0, 9 => 0xa86f6951483c0a700a87d6f51483c0a700a88d5148443c1a700a88d6f5d483c287a88d856f51483c3b800a88d6f5251483c70000a8a39f89483c600a86f51483c0c0a700a89d8d896f483c700a88d6f6051483c700a89f6f513c290a700a86f5148443c0a700a86f5251483c0a700a88d846f483c30700a8a08d6f51482c7008d5148423c1a007
  | 7, 0, 10 => 0xa88d736f483c28700a89e8d6f51482c7008d816f51483c00700a88d51483c351a700a88f8d51483c1a700a8736f483c280a700a89a8d6f51483c700a86f483c28230a700a88d6951483c1a700a8a351483c1a0a700a8a38d6b513c29700a86f51483c350a700a88d51483c1a0c7008d856f51483c00700a88d6f51483c0c700a89f8d513c291a7
  | 7, 0, 11 => 0xa8918d6f483c28700a38d8951483c007006f514d483c0a00700a88c51483c1a0a700a88d6f5e51483c700a86f6e513c290a7008d766f51483c0070000a88d846f3c2960000a88d6f51483a600a88d846f50483c700a88d897e51483c700a88d5148413c1a700a851483c301a0a700a88d6f483c280b700a88d483c28231a700a88d6f514f48397
  | 7, 0, 12 => 0x8d6f51483c2500700a88d6f6451483c700a88d8551483c32700a88d6f51484739700a89f8d483c281a7006f51483c0a0700700a88d51483c1a1170000a88d5148391a600a88d6f5f51483c70000a48d6f51483c600a88d6f483c28127008d514d483c1a00700a86f513c290a087009f8d6f51443c00700a86f6b513c290a70000a88d51483c0e6
  | 7, 0, 13 => 0x8d6f51483c0600700a851483c1a170a700a88d886f51482c700a88d483c28271a700a88d513c291a19700a88d6f63483c2870000a8513c291a0a600896f51483c0a007006f51483c0a0600700008d6f514b483c600a85150483c1a0a7008d6f6b51482c00700a88d6f51484539700a88d6f6551483c700a8a38d6b483c28700a86f483c28270a7
  | 7, 0, 14 => 0xa88d6f51483c1b700a88d51482c281a700a8a28d6f51482c700a8a3816f51483c700a88d6f51443c37700a8a08d6f5148397008d51483c1a1400700a8a39f6f51482c700a88d6f3c292825700a89f8d876f483c700a86f51483c310a700a86f51482c280a700006f51482c0a006008d8951483c1a00700a8a78d6f483c28700a88d8c6f482c287
  | 7, 0, 15 => 0xa89c6f51483c0a700a88d6f483c2819700a88d796f51483970000a8483c281a0a600a88d6f3c29282470000a86f483c280a600a88d876f51482c700008d6f51443c006006f514a483c0a00700a8a08d6f513c29700a88d6f61483c287008d6f5148373200700a88d6f482c281a700a8a38d6f513929700a88d896f3c2928700a89d6f51483c0a7
  | 7, 1, 0 => 0x8d7d6f51483c00700a8978d6f483c2870000a86f56483c0760000a89b6f51482c6009b8d6f51483c00700a88d6f48453c287008d6f51483c0c00700a88d48473c281a700a87e6f51483c0a700a88d6f51482c01700a88d846f483c0f7009f8d6f513c2900700a89c8d51483c1a70000a88d483c281a600a86f48473c280a700a88d51483c361a7
  | 7, 1, 1 => 0xa88d6f51482c027008d51483c301a00700a86f51483c380a700a88d51483c1a13700a88d856f51482c700a88d6f56483c28700a8a58d6f51483c7006f51483c300a00700a86f56483c280a700a88d6f51483c037008d6f483c282300700a38d51483c1a007008d6f51483c3500700a89f8d896d483c700a86f51483c330a700a36f51483c0a007
  | 7, 1, 2 => 0xa89f8d89483c1a700a88d7b51483c1a700a86f513c29280a700a88d8c6f3c2928700a851483c1a150a70000a88551483c0a600a8988d51483c1a7008d6f6b513c2900700a88d5a51483c1a700a88d6f51483928700a88d483c28211a700a88d6f5a51483c700a88d816f51482c700a88d806f483c28700a88d6f51483c0f7008d6f6e48473c287
  | 7, 1, 3 => 0xa86f483c3b280a7008d6f51482c0a00700a88951483c0a08700a88d483c37281a700a89b8c6f51483c700a8896f51482c0a700a8866f51483c0a700a88d6f51482c257008d51483c1a1700700a88d896f63483c700a88d6f6851483c700008d513c291a00600a88d51483c1a16700a88d855148473c700a88d514d482c1a700a88d6f5b51483c7
  | 7, 1, 4 => 0xa88d856f513c297a8948d7b6f51483c8008d7e6f51483c00700a88d483c281a0a700a88d6f483c280a70000a88d6f51442c600a86f51483c230a700a86f514a482c0a7006f5150483c3b0a700a88d896f51443c700a8a28d6f483c28700008d483c281a00600a8a39f6f483c28700a88d746f483c28700006f483c280a0060000a86f514c483c6
  | 7, 1, 5 => 0xa89f8d51483c1a700a88d6f6251483c7008d6f51483c3800700a88d896f51483a700a86f48423c280a700a89f51483c1a0a700a88d836f51483c7009f8d6f4d483c00700a89b8d6f51482c70000a8a38d84483c600a8938d6f483c28700a88d6f51482c0c700a86f5451483c0a700a8a38d89514839700a88d876f483c287006f5148473c0a097
  | 7, 1, 6 => 0xa88d6f483c2d28700a88d8c6f51443c700a89f8d6f482c287008d6f513c292800700a88d6f513c2925700a88d6f51483c1c700008d8551483c00600a48d896f51483c700a88d514d3c291a700a88c6f51482c0a700a88d8551483c3b700a88d6f5751483c700a86f51483c270a700a86f6351483c0a700a8a38d51482c1a700a8a38d89513c297
  | 7, 1, 7 => 0x736f51483c0a00700a88d51483c1a05700a88d786f51483c700a8a7816f51483c700a851483c1a0a05700a89e6f51483c37700a88d483c28251a700a8a39f8951483c700a8a38d483c2824700a8726f51483c0a700a88d6f6e482c28700a89f8d6f443c28700a88d6f6651483c700a88e8d51483c1a7008d896f51482c00700a88d5150482c1a7
  | 7, 1, 8 => 0xa8886f51483c0a700a8a18d6f51482c700a88d483c281a0c700a78d6f51483c0070000a86f51483c04600a88d7951483c1a700a88d8951483c01700a8a68d6f51483c700a88d84826f483c700a88d51483c391a70000a88d482c281a600a89b6f5148433c7008d6f51483c23007008d6f514a482c00700a88d6f483c2814700a88d89483c281a7
  | 7, 1, 9 => 0x928d6f51483c00700a851483c281a0a700a88d8c483c281a700a8a38d6f51482e7
  | 8, 0, 0 => 0xa88d766f51483c7a8a78d896f51483c800a88d816f51483c700a89f8d6f51482c7a88d6f6e514d483c8a8948d6f51483c3b800a88d856f51483c7a89f8d896f51483c800a88d5148423c1a70000a89b6f51483c600a88d6f51483c2b7a8a18d8c6f51483c800a88d6f51483c01700a86f5148423c0a7a88d796f51483c37800a8938d6f51483c7
  | 8, 0, 1 => 0x8d6f51483c28007a89f8d6f5148443c800a88d6f51483c257a88d6f51483c3b28800a86f51483c0a077a88d6f514d48473c800a88d6f6e51482c700a88d514d483c1a7a88d6f514d483e3c800a89f8d6f51443c7a88d8c6f51483c32800a8a38d8951483c700a86f514d483c0a700a88d6f51483c2d7a88d6f51483c37288008d6f51483c37007
  | 8, 0, 2 => 0xa88d896f5148473c800a88d51483c1a14700a88d6f51483c147a88d6f51483c280a8008d6f51483d3c0070000a86f51482c0a6008d6f51483c0a00700a88d8951483c1a700a88d896f51483c700a88d6f51483c067a89f8d6f6d51483c8a88d6f51483c3b0a8a88d6f5150483c32800a8896f51483c0a700a86f51483c0a06700a88d6f6b51482c7
  | 8, 0, 3 => 0xa88d6f51483c0c700a89f8d6f513c29700a88d6f5148443c7a88d6f6e51483c308a88d6f514a48473c8a89f8d6f51483c1a800a88d6f483c32287a88d6f5148423c2880000a88d6f51443c600a86f514a483c0a7a88d6f6a5148473c8a89f8d8c6f51483c800a88d6f514837327a88d6f51483d3c0a800a88d6f6a51483c70000a88d51482c1a6
  | 8, 0, 4 => 0xa88d8c6f51483e3c800a88d6f6e513c297a88d6f514d483c3b800a88d51483c301a7a8a38d6f5148453c800a88c6f51483c0a7a8a38d6f5148473c800a86f51483c300a700a88d6f483c2823700a8a38d51483c1a700a8a38d6f51483c700a88d6f51483c35700a88d6f6951483c700a8a36f51483c0a700a88d7d6f51483c700a89b8d6f51483c7
  | 8, 0, 5 => 0xa88d896f51483c0a8a88d6f514a483c37800a88d6f51482c28700008d6f51482c00600a88d51483c1a1770000a88d513c291a6008d896f51483c00700a88d5150483c1a700a88d6f483c2827700a86f5150483c0a7a8a3a08d6f51483c800a86f51483c1a0a700a88d6f6b513c297a88d896f51483c378008d6f514d483c00700a88d8c51483c1a7
  | 8, 0, 6 => 0x8d6f51483c3000700a89f8d6f4d483c700a38d6f51483c007a8a38d6f51483c3b800a88d7e6f51483c7a88d6f514a483c0a800a88d6f48473c28700a89c8d6f51483c70000a88d483c281a60000a88d6f483c28600a88d6f51483c367a8a38d6f51483c378008d6f514a483c0070000a86f483c280a600a89d8d6f51483c700a88d6f51482c0a7
  | 8, 0, 7 => 0xa88d6f51483d3c1a8a8a38d6f5148423c800a88d6f51483c09700a88d6f513c2928700a88d51483c1a15700a86f51483c0a097a88d6f51483c281a80000a88d8551483c6a88d6f51483c3b1a8a88d6f51483c300a800a8988d6f51483c700a88d6f51483c387a88d8c6f51483c288a88d6f5150483c378a8a38d6f51483d3c8a88d89816f51483c8
  | 8, 0, 8 => 0xa88d6f51483c0b700a88d736f51483c700a88d6f51483c23700a88d6f514a482c7a89f8d6f6e51483c800a88d6f483c280a7008d6f5150483c3b700a8736f51483c0a7a8a38d6f514d483c8a88d6f515048423c800008d6f483c2800600a88d6f483c3b28700a86f51483c320a700a88d896f51482c700a88d866f51483c7a88d6f5150483c0a8
  | 8, 0, 9 => 0xa86f5148473c0a700a8928d6f51483c70000a86f51483c0a6a88d8c6f514a483c8a88d7e6f5148423c800a8a78d6f51483c700a88d8c6f51482c700a88d6f51483c27700a88d6f6351483c7a88d8c896f51483c800a88d6f48423c28700a89f8d51483c1a7a88d6f514d483c1a8a89f8d6f51483e3c8a88d896f51483c358a88d896f51483c0c8
  | 8, 0, 10 => 0xa88d6f51483c0a700a88d51483c281a700a8a39f6f51483c7a88d89866f51483c800006f51483c0a00600a88d886f51483c7a88d6f514d483c328a88d6f5150483c1a800a89e8d6f51483c7a88d806f5148473c8a88d6f51483c301a8
  | 9, 0, 0 => 0x8d6f51483c006a88d6f5148473c700a88d6f51483c600a86f51483c0a6a88d6f51483c32700a88d6f483c286a88d6f5150483c7a88d6f51483c1a7a88d8c6f51483c7a88d6f51483c307a8a38d6f51483c7a88d6f514a483c700a88d6f51482c6a88d896f51483c7a88d6f514d483c7a88d6f5148423c7
  | 9, 0, 1 => 0xa88d6f51483c0a7
  | 10, 0, 0 => 0xa88d6f51483c6
  | _, _, _ => 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 8 0) :: stateWiresD n (ids >>> 8)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 8 0) :: stateWiresS n (ids >>> 8)
theorem stateWiresD_eq (n ids : Nat) : stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp only [stateWiresD, stateWiresS, List.map_cons, wireDAt_eq, wireSAt, ih]
def SD (s j : Nat) : List (Nat × Nat × Nat) := let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16); stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat := let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16); stateWiresS (packed &&& 15) (packed >>> 4)
theorem SD_eq (s j : Nat) : SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := stateWiresD_eq _ _
def idxH (s h : Nat) : Nat := bsr (htAt s) h 10 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 2654435769 zs)
def CN : Nat → Nat
  | 6 => 191
  | 7 => 1501
  | 8 => 485
  | 9 => 10
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0x318141612fcebae02fa5f30d2f8a4aaf2d5a22ca2ce332942c6b17782c017fa82b400d442ab9130529bd34792918dc6728ea03ee28d7857128b29ced28090df926e3316a26e01ec02684b7e126801cb6266149e52539489a23b31e06233b4bca22993bdb20f7ce022053b4351da8eef11d842d3e1d82ce9d1d514af51cc013a11b05ac711ad799a219b44d8d198afe9817ea29e917541335166580a715edb99e13fa9b6712d29a1c12d037360f0eb4e50e9cef2c0dc1dddf0da5124d0c374cd40b8316390a70b29d0920277e0917e8e10844b85607ef3d380785987e0737252e0663f4a3064e492205454c8e051eba3b028cf1ce01ffd8af0071613f006988b8
  | 6, 1 => 0x6b55feee69b1cc5d68de9bd26816f94866125b3265b89db76569ea6d64396c2e6401ddbd63c10bda63b9560963b760725fbe31cc5bc0626b5b5dd7d8598a448558d4b2cb57cdab61574b1ddf56f2460f5687455955af1fb4548b540c54251fc4536ba1ec52d804bc52857db052354c2351ce6be15113e11f4e6429d74e1e3aa64d03a99b4c8f820a4a6e8be449ddab804810da3c473da9b146df71dd4697bb9144e31a6f4470b27f440414cf43b973c243ae197841bbfe8041a126143e3bf4fc3d3822813c01bbba39b9a60838000e3337928e25373da150373935453684fafd361c149e35c5d92a35b1ca7234c28c4932f6168332f4b8fb32ddf8cc31acffd1
  | 6, 2 => 0xf0690558edde166aea6e996ddd894573dc35406ad6bef69ed180a0c2cee91bebc67f1b3dc663797ec4412da4c39292a5c14e6ae1c11b2f89bdede9e9bbe175acb9a87486b6b1e749b693b343b6548bcdb4b6ae93b111b186addca2b4ac5f40b5ab157189a6de6620a41d0597a3f7d9e2a376187ba2d7ccf89deae9039901784b98ffa22c982c71a19506738692a789e3923205b68e28f7258c82407c8beca0828b0b201988c32eb087410583855fd5aa843e135f81c3dbb780ef30a47fafe6a37f5a12dd7e9ddd9c7c9d376e7bda12887bc96fcc7b0e56f17966189b783edb9d77fa93c777411951741cf3686f88e45a6e32c9086d0ab8676c09115f
  | 7, 0 => 0x593c88b056cb419055dd1b0055af033054fc3fc0548d698053d251c0538e9e10511eb1905114db4051075e805061e2104fa617204e80e1304e2666304cc89aa04b0073a049c72fe041d035a0414dd8803dec30a03cdcfad03b246d703a556ff033c8fa0031d388203087ece02d30b7902cdc09d02c5cbb702bfe6cd02a9759402a2fd53029a074202924b75028e9e91026dca70025ab6fa0230a33a021c2d8c01fe0dea01fa901201ea77cd01ca8e7001c323ce01bfd500019c49f60173a292015d72af0150de930118bc73011885a2011130a2010e6bfc01012c8900dd20be00ca5cc600957aec0077d854007611f40070d886006601ae005bfb66002ec503
  | 7, 1 => 0xac7da870aa865120aa4e4d30a7eebbb0a74525c0a72e3240a65eed50a2c64d20a2678bf09eaadf909e51a5309c3281209a1aa96099067e2097e282d097e15d50967d99c0958188f0950e67f092df045091c2c4708f3901808eb148008e67d4908d36cf1089c37b80894a91108703323086ed4b30851b27c0844b856083c04a908321d82082b93bc08218fd408205f8d0817da570814258507c929230759cd550744f5810743583b0737252e07348aac06edea1206ea771106e070b906a70ec30680456c0678035b066e744f066a69c70663f4a3064f770b06420b7d063fe4a4063c7a2306379d25061f3434061c07230612be5c060ad06e05f9099405e332e7
  | 7, 2 => 0x10d0de0b10969f84107ed56d107a234e1014b77d100db49c0ffdad800fc00bb00fba48f60fb042880f96fbee0f8fc67e0f80f50f0f61ff340f3d17330f3038fa0f26bbe40f1bc08f0f0cfe810ef7c7330ef26cbb0e787e2e0e5f1d7b0e19d0da0e0fc40f0e067c9b0dffad880dfca34c0df0cfa40dea05ec0dcec8a20dcb08f30dbd21260db924eb0da0a1c30d9a50770d9693a10d8becf00d4d510a0d3e4e280d21a4d60cf41f8e0ce2fa950cdff30f0cc01a880ca413f00c90f12a0c8dd7b70c8675b70c85a6c70c3404ee0c2690000c228b5f0c1b88d70c1b1b7a0bf0a16e0bbaa72c0bb448ad0bacd5930b3f0f4e0afe988d0aebc1ba0ae910440ae47814
  | 7, 3 => 0x17f573cd17cdbfa017c548fd177e160f176fc186175d1d69175a593717557210174337b11733382817157bf817147f22168d28c21686034116544b5a16286d84161420fc160a623c15fd616b15cb9ea815b2d2b615a49d2815849076154a51831540f071153947af1535845f152f86de151b4ff9151024121507d0a414f1b47614db174614b23fc2148ca220148a079f147b2d1b146f0f05146a47d6142cc37f140cf018140ac90813f3adfb13ed297a13c2fb2a1354ac2a13415045133f828c13310b4412713a4012537059124f51071242c2711219508311959ee7118c031b116f4139116409841101a0d610f885d010f5207e10f1070e10e2e7d410dc293b
  | 7, 4 => 0x1efe0fa61efbdb5f1ebc89df1e9ab36c1e8c2b571e2a96801e0ec98c1db8facc1da5bdcc1d976d6f1d9654501d8671a81d79497f1d7679cd1d72d5961d5ac5381d55f5e31d01596e1ccf6e0b1cc523c51cbde7361cb0fcb31caaceb51c8ac6921c8794ad1c5f82ee1c4bc8d11c2417631c092c2e1bf2d9b11bf05e201bd8118b1b9d47bd1afedba91af3fd931ab3c5301aa4142a1a8057521a6638901a4524811a435f611a42b2941a40f5dd1a24321c1a159ae61a150b451a1017d819ff9ccc198d07a419619692194e6b9f193f66d4193984d31937a567192eb30519147e9f18f19cc318e7f21c18ab55ff18951d6618414e1417ffdad817fb3d0e17fadee3
  | 7, 5 => 0x25b1875625ae6221254f50832507553f2502bdd224c249fb249d574e249672dd2495f61d249189c2247c8333242d41ae241dcc1d2414744b23e4c1f123c2c59223b8931f23a48b792398b89a2393a7e32379a8a92372c599236d781e236beb16232e8ca1231610f322fd122822fa7c8e229346032291abb02265e24e223fdf09221ef9e421fdeb1a21eb2db721e8e67d21c60b5021bb56b221b5337b21990906217fa04e2156c69e215621dd214099422125e1df2123c52d20ff734420db1b2e20ac956e209cc777208a0761207e8d5e20643f0c2030c6ac2014ad432002d9471fa036841f9dce271f916ffe1f803c961f62f6031f3fe4331f3f389c1f19e0ee
  | 7, 6 => 0x2c0d33122c07851a2bcf48ab2bcedcb12bacefc02afe276d2adea6702ac3e6b12abe881e2aa980a62aa5f3662a9d944f2a8ded962a54c3842a3160e52a17a0b329d6501b29c93a5b29b6c82829aab5fc29897d6f29628d902961544c295e305a294bf48429346197292a255828f4839a28f3d74028ea03ee28e604b028e2051d28b8ca2d288fa183288ec10d2884308c28805f622832c7d22828bbed280da2f127e599a227db781627b787dd27b1000127a1222427964f6b27834c6a2778ed38276f3094276d78fb2747ab96273aa0752708478b2701db5926f3ab3426e56f2826c5660426c3061926a33c40266149e5261e803e2619695a25fdee9f25f5ec97
  | 7, 7 => 0x32a6e11b32a2250e3295016f328382a8326eccb032694d823265b8c43250bad2322eba0432218870321cd80a321ae57a3213a186320dc10931ce98c531c0210f31b4443731abdbe93174a22e315c6ca33148bbf03147b4ef30deb14f30d077aa30bcbd2730ab487e30938b4f305f423b304730073039ad813010ce0c3008d1fd3006e8bf2fc5bcfb2fa1a13f2f9382542f8a4aaf2f31a4172f3017342ef834c62ef4dacc2ef13dce2ee7d7bb2ee7c2ee2edca23b2ec81e772ebfda902eba10e02e8b484e2e759e0a2dcbf1812dbe3abc2dac5e832d80ad7c2d748eeb2d05d0312cfe940d2cedb2402ce332942c8da99c2c8420132c67a59b2c198cbf2c100209
  | 7, 8 => 0x397ae91939671b13392ade5d3911fe3f38f1d1a138f188d438ebd74538db5aee38cd62403854d5a3383107c4382133dc381e584938082a6337fa31b537c904b037bddd6537bd732d37a118d4376a42cf3766d8833754d1833706a67e36fe42e736fb9a3036f570fa36ea4a0936b7fe5236b2f041367c94153679874f3640dc463629539a3626944a35ec002435dfbfb635cbd386359817ee358afc9a357637203560b48d3525ea3a350e379b3506f81c34d4339a34ce8ae434c9a65034a3ac3034a306953497df4a3474e013346f36cd341d538133c4448733a7ea2e33a0a91933999ac3338e786b338c905d3340239a3331c4ae332ce6da32c14d1d32b9c19b
  | 7, 9 => 0x403e31ee4012fe823fd3df123fb424863f69fc513f6496933f616f4f3f4302913f33ee723f2c9b203efa54ab3ef502b33ef48d6b3eeb762b3ed6fa503eccc2133e9d7dd93e92a5953e8f5cc13e76a1133e5f850e3db7634d3db3f7823daf0e853d84eaf43d7d6f033d5d01783cffcde23ce826463cbb5ba43ca790713c986a9e3c8edf513c642bcb3c3cb1f33c364abc3c28ea9f3c08dcd13bf2fe8f3bdbad863bbaf5e03b84ec4b3b6c26bb3b46b5753b4414863b38c9563b087cfb3aedf34c3ab516593aa81dd43a79591c3a5677ff3a4b8d063a1c60043a1be10939fa91d939e8e05a39e52eca39df9bb639c5022c39b630c339b20f8c3999fe63399160cc
  | 7, 10 => 0x498178d24972adb94933b55f48e7ab7248c4d7d2486084d4484b04f5478f23e34789715447744e334764f266472fe60246fc301246f6af4e46e722e046e3bb8e4691c1db468fd594468921f5465b7ab7464caf9e46365e8046237db245ff9a5645d6f43a45cea44945a170c1453a86b9451ff0f64511efc04502a61f44e45aba44d21acb44b503844497c2ec447caafb4435474343ad3ac343a97a70436c59ba42ea8ce842c5f0b942b0f61f428d759c4289618d423d2fda422c6b794222a92c41f686b041f2c02e41ac108c4156301e4142f2b541199401410ff16640d995bb40c0435340aae90f4099b42f4093234940837c554082ff934069c9694062b858
  | 7, 11 => 0x500993d64fd234d84fceb6604fcc632d4fc436474fc1804b4f50f9f44f2a35464f1e02554f010d844ee63d9e4ed8228c4ed6a1ee4ec4ff9b4eb8e7c84e952cf94e73fcb74e512cc94e428fba4e316d8a4de4e8294dd4fcfc4dc71f994daac3044d85c0de4d7276934d5589c74ced127b4cec2d974ceb72964ce73df94cdc4e654cd792794cb4c9c74c643b854c37f6d34bd587ba4bbc81e44b9b43744b829ffa4b6d7cd94b50dbb84b4306794b2aac294b1c919f4b1920424af238d64ab6fba44aaf6f6f4a9921c34a919bb24a8bdedd4a578d6c4a43e51d4a3e244b4a3ceba94a2e856a4a19118b4a0f64c049f95b4949ce690349c9fa5f49b1945e49a7feb2
  | 7, 12 => 0x57727088574b1ddf57336f71571d0c8d56e434af56cd140d56b2b0495691d2bd5682f6ea566bd2f4561f15845607703e55f4f1c155cf218555c0368c55bea23255ab7bcb559a438a5581fc09556e5078555c4809555b2c00553e23cc55057f9a5503983554fbf0fa54f9ef8954f9221f54aecb7e54a3de58543b2bdc542907655425994a5408af3d53fab3c053c9f5c753a5d4f953869196537941e2535c6ee5535ad8c4532f91f1532e17f95316520953109b6152f9d1c752e77e6652d15132529a38715298a417522a29c352212a145204d43151fe20a751f73e245188cd635112605750d254f050cf7f0050c4d370508154a5506708bd5063ca5f5018ea66
  | 7, 13 => 0x5ebcd9235eaa5bac5ea80dd45ea35df15e95efa15e7eed355e4daf985e42b09b5e37ffbd5dfa3b235dded39e5da9b4f75d94d2255d7767df5d4e7ed05d4266165d333a525d1ceef65d198f0c5cbf9e195ca975795c8ce4b25c84c3555c63be5b5c5ccc005c4ed65f5c46557d5c2e56bf5c0f12c75c046e3b5bf91ffa5bece9ac5bb1f21a5baebf0b5b622dd35b4ec3035b3619d05b1201a25ae53a045add63555ad800135ac7cb0b5a8794955a6ed40a5a6607385a0a32ca5a009ee459f6f0db59f390f159ad4374599a0666598b3345597c2841590ded9158f51fa058b170fc58a43966586ea3395842cb1c582996505821ef15581449ce57cf67f657c9dc73
  | 7, 14 => 0x689de274688c6bf26878a271685fd40e68530a87683fa77067f84c7767f6e81567dd90bb67d71958678e4fff6778e313675736436712946f670bb33466f5fd3e66e5c5d466cf00bc66adfdc0669e36076660ff7b6656649165f9b4dd65f8fc4165f5b8a265e8eba365c7527865bcd25e654ea2996540b0e4652d9585648e31a86457523164490f1b6407cce763d2369763c27b1b63aea1eb638166436362b38c634ad062633b016062f0a34162ee486962e42fe762b9a6af62b607c9627b4a1262723c806228a47e61e4687f61b8ecfc61adeb9661a49d4f61670346614b1cfc613bf26160b7db476093f95160747ceb6072093d6064d26c5fe4aabc5f7b01fe
  | 7, 15 => 0x74b103c4747ebb1274692fe074658b6d745cac1c73f428b473e3877d73d995f773d540477368fa85735010e072f7503f71d37cc07149e817714095fd7091b5b67073d7b1706c3da3701171c770095c0c6fe0f9866fd0d5626fbeffc56f9205c76f520faf6ed6a6506e9d328e6d8ed9c26d8735b96d7617186d1e7a2c6d1bb8936d17aafd6ce38fde6cc935d76c9a52d96c8f09e16c78b7f76c475cbf6be604e56b7315db6b42ec5b6b249d676b1ff2ae6aefdc016acaa3a36a7ae9cd6a77f9a26a24dc416a0860a169f2e38369d8d23a69d25d9969bc4c096981981b6974bc48696f6e1a69623ff6695d677469536176693d3c906923df1268de9bd268b6b705
  | 7, 16 => 0x80afcee280a70be780a0a3a0809bda6c80800c5e803af383801022797fe64a7d7f3225177f12e0a87ee000417e6190b47e55fd117e4cb3637e495ba47e34550c7e0f175e7df7ee5f7d9065897d7b2c1b7d7982d87d2d8c8d7c9c3bb57c8338aa7bba02267bae7f5e7b9808f27b2c381e7adf10f97a5384bd7a49bbad7a2814187a0541697a02f62479f81afe79ebcbaf79e8221d79decae879bdabbd7922d1057909177a78c616e87869ce0978573db877fccb9e77e02a1f77b912de778b8988776c34c8771a26cf76dcf80976d74723767cb9ba766880617653d40275e2518375a5f13375a370b3757cc0dd756924dc755a242175023a6474d7c4d074b9a354
  | 7, 17 => 0x8a16106989f7db4289efa1f0898ab49088e7dc3588e0f925888d721588639262885726dc884d61c38842f56f8811deab87ffa3c987ceffea87c0ab33877867a28764117a8731b0ea8717b24287078b5986d1dd2786c7599886b7089c86781d19866a307b8654d4f7862da71f85f9b38085dfa88c85d042cf85cc416f85b122a285b087c8855fe7b585085bb484f15d4a84e13add8499d246847acccb84688a2f845620768447c5588446a67884152ebf8402ef4883ef792a83e6c25e83e18d3e83337bee831b49f682edbc1982e85afd82d28b6082a5c69282175fd981f11d0581e679e681e25d9981d60e1681c3dbb7816ab3d9814f621f811b0a0c80f25d39
  | 7, 18 => 0x99ff327899ba0cd79960578c9935903f98ca387b98c94108988aa550982c71a197e8655f97e16931970ad0cc9695c967965ec2bd95fc0822957f7273957e72db953066449526782594d2500794a7ed929470d0bf93e66fc293ac2f17939452609380ea1b9358afa192c4c15d92c26df591cdda4b916d04bc914e91f6912e6558912e1c8b9129195f9106c2cb90fce278905aec0090552b5f9029b1ed90278e228fc252ba8fb46e078f953b638f91d82f8f8b455d8f67870b8f13f1ae8ea2b56c8e1c536d8dcfa1ca8dc790518dc6a7278cda27cb8cb0b2ab8c7748838c4690698c0dda508c0c56668b880dc18b7616c18b32c1fb8ae9184a8ac461f78a433be0
  | 7, 19 => 0xa83a244ba7d9fdcea76339e5a6e24cc6a6a7c7f6a6873ad1a667fc9ea64c4e5ca5fbb395a5ee70afa5549647a518e21ca5142630a4d53f8ba48c228fa482605ba4303f51a4276d75a330c0f8a31a46bba2b2f62ea2855ff9a2618e2da25ec1e4a205d9b1a1f453ada1f06cb0a1c5e399a1bc05d1a1af4170a131c436a05eb0b79ffa54be9fe9fc4a9fc2aca09f9429a69f66967b9f3d09c19f3626b19ee2cb809ece55929ec497679e4ba7a19e3c2e0d9e2e97009dc2461b9d89a9f39d5552009d3f2de39d38b29c9cd3c2729cc3fe2f9c57dfea9bc54a2a9bb4980e9ba2725f9b9c4ed39b2a4fc89b1b76049afc98309ae7bd9a9ac8d4ec9ac431269a2f53e5
  | 7, 20 => 0xb5e648aeb5a4ce5fb5a0054eb48b6a16b4788d79b398565eb32f630db319f70cb314533bb2cf46d5b2c27054b2b9730cb2a29aefb24854bbb221e190b1f0ec54b190ca44b1300ed6b12a2944b122c85eb10289c4b0ec11d6b0d9a0b5b05c815bb058155ab03a6e79b037721cb00be793afcde22dafc0ff0aaf9c7239af98cb79af853ed0af0866cbaed84e19ae6acc29ae3b6fa4ae2e7141adfcca43adf1e2d4addf736cadcf38d7ad9d449bad40a64cad0a4509acbdcdbbacae67f0aca03aa0ac311f0dac13b215ab66dd76aaf83bc4aa5835f2aa55b7beaa3ab45eaa319e93a9f6a091a9c984d9a9a3ebaaa97a3c85a939a17ea8e2778ca83fd23da83ee037
  | 7, 21 => 0xc54986e0c54462f7c506dfa0c4f76861c4c74fafc4b54baec4412da4c43dad34c4007446c3d25bd5c3bb592dc3a23942c3a1f075c361311ec3591faac352b6f8c299b304c25526f8c21565f1c1f8dfc0c1d9072fc19ec79cc179d047c12b9a7cc11b2f89c116e159c0f01416c0da762bc09c67c5c03b643bbfaeb042bf925f5abf869f59bf6eb27abf253a2abe911f62be710d4cbdc6a621bd6a293cbd5db26abd319dd4bd147cf6bcf8f0a8bce04056bbb71a44bb473c8ebb2623abbb20c39ebaa0a806ba1655a0b987b0b3b93df4acb8789869b8601ae0b824f68cb8213e73b71adcf4b6feb37ab6d2cb05b6c9f460b6c20871b6556128b63ff527b6113899
  | 7, 22 => 0xe34c726ce2fcf33ce2c22316e237f94fe0794f6ae0267451e006aafddfaa572adf7818ffde2d29d1de164be6dd6bf4e5dd39a369dccd45abdc35406adbc9e825dbb050ffdb87b0d0db6b5677db0cec43dad8a1c7d9a74790d967147ed8ec6299d870a42ad72fd4dad72dd6acd71a8564d6975710d5f11a70d5b7bfd2d5b6168fd3d9b69cd3651887d1f2abdbd14b3711d142297cd0e4b467d0cf9b23d0b7efe3d0a3b857d0361a05cf41477dcf295055cf03046bcde4ead6cd101beacc11d3fecbdf9f5dcacdda71c9f49d15c97d29b4c8b9a142c7fc90ecc7db49c9c73ffa8dc6b890c0c6acc3e0c6872f39c5a30da0c57ccbfbc5620971c55b0de3c549ddf1
  | 7, 23 => 0xff140ad1febac818fcbf5d43f9995f28f9982ee1f88c93c3f6576d56f5d334ecf4f145d2f39dc2f6f38f0373f36fdd40f16fe968f0690558ee24ffc7ed949788ed7939f7eca73cffebfb849dea5ceb4ae73d470de608a5a3e5e82131e5cd12f6e55df76ae53f3ca1e515eb45e4e77e28e440466a
  | 8, 0 => 0x1420e54c141e83eb13dcdcdd12e936e711b9e295114677661136fa62112c7ab610dd290c10aa9e541008f8b00fe618a30faba4e20f9993500f4186f20e7d38c60e6b1e960e3315e70e2496a80db32ba50da50f610d9a50770d8becf00cfd74da0c8dd7b70c08f0d80be34c350bde90490bbaa72c0bba7bb20b72d54e0a85c42c09e7f9c9099e01760942053e08b8fc4d0879545f086ed4b3082adf3908205f8d081efde307fc671d0708c12706f9896906a2caa20665210805f980fa05b84990058b34c10580b5150548d69804ca28940496168f043eba8e03f503f602cb02fd02c5cbb70259a0440250eae1015d72af00f9bdfe00b513b200808b5400082552
  | 8, 1 => 0x28f49ba828d7857128d18d8627f0194e27bc70f827a271172761ab8c27568601273ea79e273a7266271c2ddf2702965a26eda3e026b4455126207aa925f2049f25b7a9cb24db3196247c1ff823c393cb23c2c59223af0b2523a48b79233f4161231ae0d322bfc61622273add2174a93020ac6fc3207e8d5e1feb21e01fe8a24a1f7eea411e58aa351e3b424c1e20a1861e0c73001d66f3f81d4742ec1d3b99011cbd9ecc1cbb46931c8794ad1bf59e9f1bdd823c1bc1fb571b3ddc181ae2d1dc1acc56281a80575219b7a6731911309a1893e741185b827a18414e1417b0935317a0414b179c74131719ac1616d0da43166580a715c42fba157c2ab91561a8b8
  | 8, 2 => 0x3dcd24143dc5d5f03daf69793c8080a83bdb06673af600483ab1376d3a21984b39b798d9399ab010398c1bcc3911fe3f38f1d1a1389c353b384bbc5637fa31b537dfb41537d3845c37c904b037bddd6537a1630a375c18a3374bc5753743519c36ea42a236e0750d36d529dd36cde84936bc946435dfbfb6353dcbdd34d51168340dcff933f675c53294bb11327bbac9322abd2031ee1c92319b9c2531227bb3306f06b62faa1e2e2f62554f2ef4dacc2ee108d72ed2c68e2ea866162ea3f3242e93b65f2e1980e52e04a48b2cf747582ca8d2322c5a5fb22c597b7b2c1a81b52c1002092bffc0f82bfba2c22bd43b0c2bc0ed4a2bb7fc5229ece8c029507016
  | 8, 3 => 0x566bd2f455bea23254fbf0fa54aecb7e539934fa5381731c52f2614852f1fe1252e77e66521cc6ac52169e9951fe20a751de95ea5154e16450ed1db450c1f7c9509874ae4fbb3fb44f3c30b34efb85d54ec1418f4e498b944e428fba4ddbabd34d3562db4cd792794c63ebb64c19d7af4bfaa0f94aaf6f6f4a9a4c4e4a80cf0549b68acc49aaa728498a0e6a495b54df486b0480486084d4482cfe1e481fcb7647460d9846ea392a46df670046108b0345e4bab045cea44945632df544d090de44ceb37a44a9e2d3449077294413155e43643009429600a54248c00e41f2c02e41d2bf074110075240aae90f4082ff933ea758093e655d653e35996c3dfdde9f
  | 8, 4 => 0x72b803e272780dca723ea5c8703da9186fef33f26f6d5ada6f3a68ea6f37e2146e4aba396cb5d2e26c950e776c1340b16bdcb5206bda6e406a5989386a2f1a996991a63c697c62ac691fb2f8691bb6bd68ba637f67cce37867a5ec536783bd62668db294666afdb16481e9ff63d35d6863b44c88638421a6625b3aba61e2d73e6115b34b60820dff60747ceb6066c696605a20a65fabcc0c5f79e6735f4a56755d74a38e5d2bed345d0d860a5cfb6bda5cc004815af566115a0a32ca599a06665991d10f5958be57592d6e595919c6cf58fb8cb658f51fa058812a1b58446176582c6ec1582996505821ef1557c9dc7357c28145573a9cff569f3ffd56826d00
  | 8, 5 => 0x980eac3698057c1c972c62859700806f95b909d195841b4f9530564c94dc6dad947490119454637394541aa69380ea1b921705be914e91f69142518890ed8e6c8f7e34038ee8d24c8edd167e8e1c536d8db0f9018c3fb6bd8c0de0b08c0dda508c06f7408b735fde89ed57b389dd70d1893a162288dba22788d720bd87fed6b887d7217f877c1e918778d2b58748f77786af3d5f8660c27e858e2e5185251087850c780184ac81138478c2b483c6a1bb82dc0e82826c2abc817bfb2c81487726811dec7a800670ac7fa274557e1a43b47def8ec07d7982d87bf6abbf7b8f6bfd79fd453e79ebcbaf79084f9e79007bad7779e0c2771a26cf757df1247310e518
  | 8, 6 => 0xc69952c5c6872f39c53b640cc51edddbc49fce62c4412da4c3c265e0c38689abc1ddc4a5c09e566bc0902757be46c1b9bcadaecebc5e8c96bb473c8eb90c46c9b8fd02b6b8b7e6f4b84395eab7b16831b63ff527b5cac42db5c8990ab5774448b336edf1b2c8a17db2bec994b268cb07b1e6fbb8b122c85eb068561eafe9cbabae2ab2c3ae05093badfcca43ad60b279ad06153baca03aa0abd44070ab2a9b55aac5bee4aa12cd44a964ad36a83ee037a83a244ba72456dfa5142630a4d53f8ba3e90025a1f453ada1af4170a1622c28a0ef6e25a0a6ebdda09f366a9d7102f89d5552009bb032ec9b9518959b6d70ae9a60f7ee9a2f53e5996fdc9599157393
  | 8, 7 => 0xfcbf5d43fbb291def818fc0ff62b66bef4f8b619f4e6bd86f42bd2daf3bbdc6ff38f0373e99f63a3e679c99be549ac3fe30955e8dd912588dd0439b8dc414645dc1260b4dc0d08c4db96a245da53d4c7d8ddbdedd8dc14aad78a3be1d5b6168fd2ac533dd24fcb32d13a4c89d0d8222bcf37d219ccc296f0ccb652a6cca327cfc9cb914ec90ff407c8810bfec7db49c9c733e00d
  | 9, 0 => 0xd8dc14aaa83a244b9d55520094749011914251885cc004815991d10f5821ef1523a48b79086ed4b3
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 6, 0 => 0x5350820200000535082020000000012103000000000e10000195211003000000002802202000005448420000000500c920100000524c420100000000061020000000002103000000000000600000544c8200000005350820200000000000060000000000009000000001210300000525042010000000012104000000000a100000000000000000000000000030018941100301000000000a103000005348420000000000000050000000000004000000000e100000000000e10300185320c9301000004048420a000004244020a
  | 6, 1 => 0x84104000000380a20000000000c910800000000000030000000000008000000000a1000000000100106000000280620100000000121040000000000007000000380a2000000000000003000000000e10000000544c4200000000280620200000514c820000000000000060000004806201000000480e20200000511092020000000000003000000000a10200000000c9108000000000e103000000380a200000000000e10300000000121010000000002104000000000a10000000324c5202000000000e100000000000e104
  | 6, 2 => 0x8000000000000900000000000070000000000008000000000610400000514c82010000000000005000000000210400000000c91080000000000002000000000210300000000000080000000100106000000280620200000000021040000000000002000000000610300000000c9108000000000a100000000000e1030000000012100000000000a1040000000000003000000001210400000500c5200000000480e20100000544c820200000000000060000000000008000000000a10000000000000090000000000007
  | 6, 3 => 0x280620000000028062000000000006100000005150c20200000000000000000003806200000005110920200000524c4200000000000000700000000021040000051109202000000180220a000000280220a0000000000009000000001210000000524c42010000000002101000000000e1030000002802200000000480e202000000480220200000000121030000000012104000000380a2010000000012103000000000a103000000000e1040000000002103000004244020a000000480e200000000000000600000000c0104
  | 6, 4 => 0x4344020a000000380a2020000004806200000000480a2020000000000007000000380220a00000000061040000000000001000000000210300000000000040000000084104000000380a202000000000e103000000380a20100000524c4200000000480620200000000000000018532100300000000000e10300000000061030000052504200000004148020a0000004802202000005348420000000000c410300000514c820000000515082000018940085300000000000a101000005348420000000000000030000000006104
  | 6, 5 => 0x480e200000000000a103000000380a20a0000004806201000000000000300000000061000000002806200000004348020a000000001210300000038062000000000000000000000380a2000000000006100000000000e1000000004802202000000380620200000514c8200000000480a201000000000e10300000000061030000000000003000005350820200000000c9108000000480a2020000003806201000003044120a00000000c910800000000000020000000000007000000000000300000500c5200
  | 7, 0 => 0xc9101000000000e101000000000e10400000000121010000000012102000000000e10400000028062010000021100200000000000000000000000c9100000000000000800000000121030000000000004000000000610000000000c510a000000000000000000000061010000000000000000000380620000000000c910a00000000000060000000000001000000000a104000000000000500000000061020000000000007000000000e101000000010d1020000000000007000000000a10000000000851000000000000003
  | 7, 1 => 0x200000000000010000000104100000000000000900000000000070000000012102000000008510100000000c01040000002806200000000000000600000000000080000000000009000000000e101000000000a10000000500c5200000000000610400000000c5102000000000000500000000c9102000000000a10000000000000040000000000000000000000000200000000c4102000000000000300000500c520000000514c8201000000000e1040000000000004000000000000400000000c91020000000006102
  | 7, 2 => 0x70000000012104000000000610100000000c010000000000000070000000105101000000000210a0000000000004000000008410a0000000108101000000000000400000000000010000000000002000000000e10300000000c5102000000000000a000000000a102000000000e1010000000000004000000480e200000000000000300000000000060000000000003000000000a101000000000210300000000000080000000000007000000480e2020000000000002000004350920200000000000040000000000003
  | 7, 3 => 0x1000000001210100000000000000000000000009000000000e103000005250c2020000000012102000000000210100000000000030000000000008000000000e10a00000000021030000000012101000000001210000000000000060000003802201000000000e1040000000012103000000000610300000000000010000000000005000000000a10100000000c9101000000000a10400000324c82010000000105100000000000e10400000000000010000000109100000000000210a00000000000000000000012103
  | 7, 4 => 0x610000000000000030000000000007000000000000300000500c92010000000000002000000000000700000000000080000000109101000000000000200000048022020000000000009000000000e1010000000002101000000001210100000000000040000000012101000000000a10a000000000610200000000000030000000006103000000000e1030000000109102000000000000700000000000040000000012103000000008510100000000061030000000012102000000000000800000000000010000000012101
  | 7, 5 => 0xa1000000000000000000000000610a000000000a102000000000a1030000000002102000000000a100000000000000400000000c4100000000280620200000000000030000051500201000000008110a000000010d101000000000a10200000500c5200000000000000600000000000000000000081102000000000e10200000000000000000000002102000000000e10200000000000030000000012100000000001210200000515082000000032500200000000000210a0000000000006000000008110a000000000e101
  | 7, 6 => 0x28022020000000000003000000000210a00000000000070000000084104000000000210400000514c8201000000000e100000000000e104000000000610000000000121020000000000006000000000a10a000000000610300000000000030000000012102000000000a102000000010410200000000c51000000000000004000000000000100000001011020000000000006000000000000100000000000090000000000007000000000000100000038022010000000000006000000000000100000000000080000003802202
  | 7, 7 => 0x400000000061020000000000004000000000e10400000000000040000000002102000000480e20200000000061010000000006102000000000a104000000000210a00000524c4200000000008010a000000000e1020000000000004000000000e104000000000a103000000000a10100000000021000000004802202000000000000200000524c42010000000000002000000000610300000000000030000000000005000000000e1000000000002101000000000e103000000000a10200000000c510a0000002802201
  | 7, 8 => 0x500000544c8202000000000000200000000000030000000000004000000000e10200000000000040000000000008000000000000300000524c4201000000000e101000000000000800000038022010000051109202000000001210000000000000020000000000008000000000e1030000000000004000000000000800000000000080000000000009000000000a100000000000a103000000000210200000000000040000000000004000005010d2020000000000003000000000000700000001051000000000085100
  | 7, 9 => 0x400000000000020000000000006000000000a102000000280220100000000c51010000002802201000000000210100000000000030000000002103000000000000700000000121020000000000006000000000000500000000c9102000000000a103000000008510100000000061000000000000002000000001210200000000000050000000000000000000000000500000000c010400000000c4100000000000000800000000121030000000006103000000000000100000001001020000000006100000000000e104
  | 7, 10 => 0x10000000012103000000004110a0000000000008000000000e100000000000a102000000000e1000000000000005000000000e1020000000000003000000000e104000000000000300000048022000000000000003000000000000300000000021040000000000000000000000e1030000000000004000000000e101000000000a1020000000000000000000000000500000000000030000000000008000000000210a0000000002103000000000210200000000c510a000000000e10000000000c91000000000000007
  | 7, 11 => 0x12102000000000a100000000000000400000500c5200000000000000700000000021040000000000008000000000e101000000000a103000000000e101000000000210400000000021030000000000003000000000e101000000000a1030000000000003000000000000800000000811000000000000004000000000e104000000000e10a000000000000a0000000000008000000000a102000000010510000000000021040000000000009000000000e10100000000c9101000000000a10a00000000000000000000000003
  | 7, 12 => 0x4000000000a1010000000000004000000000a1030000000000006000000000210a0000000000007000000000a1010000000085100000000480a200000000000e10100000000000030000000000005000000000210a000000000000200000000061040000000006101000000008410200000000c5101000000000000000000000121000000000085101000000000a1010000000012100000000000000300000000000090000000000008000000000000300000000000030000002802202000000001210100000000c0104
  | 7, 13 => 0x4806201000000008510200000000c5100000000000e10400000525002000000000000003000000480e200000000004110a0000000109102000000000a1010000000000007000000001210000000000000050000000002103000000000a1010000000000001000000000a10100000000000080000000000008000000000e10200000000000040000000000000000000000000300000000000010000000006102000000000e1030000000006101000000000a10a0000000002103000000000e100000000001210200000000c4102
  | 7, 14 => 0xe10000000000c010a0000000085102000000010c102000000000000300000514c8200000000010d1010000000002103000000000000300000000c51000000000000009000000000e10000000000c8100000000000e1010000000000007000005150c200000000001210100000000121020000000000007000000000000100000000021020000000000003000000000a104000000000000000000000c51020000000002104000000000a1000000000012102000000000a10a000000000000600000000061010000000000000
  | 7, 15 => 0x1000000008510a00000000000020000000012102000000000e102000000000e1030000000012102000000000000900000000c110a00000000000000000000002103000000000a10000000000121040000000000000000000004010a00000000c010400000001091010000000000007000000008510000000000000060000000000004000000000000000000000000090000000012102000000010110200000048062010000000000000000000280220000000000c410300000000000080000001802201000000010d102
  | 7, 16 => 0xc01040000000000006000000280220a0000000006100000000380620000000000061010000001802200000000000e1040000000000008000000010d1020000000000003000000000000600000000121020000000012104000000000e1020000000000005000000000e103000000000e10000000000000080000000000004000000000e1000000000012102000000000e100000000000e10200000000851020000000000008000000480620000000000061010000001900200000000000e100000000000a1010000003806200
  | 7, 17 => 0x6101000000590c201000000000000000000000061000000000006100000000000a1040000000012101000000000e102000000000e10200000000841040000053504201000000000000200000000061000000000000002000000010510100000000841000000000000000000000000e102000000000a10000000000000000000000104100000000000000400000000021020000000000009000000000e1040000000000000000000000a10200000000000040000002806200000000010810200000000000080000000000003
  | 7, 18 => 0x1210100000000c5101000005250c20200000000c910000000000c410300000000c410300000000000030000000012104000000000000800000000000080000000012102000000010c1010000003806202000000000610a000000001210400000001001020000000000000000000000000600000000061010000000006101000000000210300000000000080000000000003000000000000300000000c5101000000180220a000000000a1040000002806200000000000000600000000c010400000000000080000000000000
  | 7, 19 => 0xe1010000000002102000000000a10000000000000040000000000005000000000000800000000c510a0000002806202000000001210100000000000020000000002102000000000e101000000000610100000000061000000000006104000000380620000000000000050000000000007000000001210300000500c9201000000000000100000000c51020000000006100000000008510a00000048022020000000000006000000000e1040000000006100000000001210300000000c5101000000010d102000000000a104
  | 7, 20 => 0x200000000c810a000000000610100000000000040000000002103000000000000400000000c91000000004802201000000000a10a0000002806200000000000e10300000000000060000000085100000000380220000000001001030000000002101000000008510200000000061000000000101102000000000000400000000c01040000000000004000000000000300000534842000000000006100000000001210000000000c510100000000061030000000000008000000000000400000000851010000002802202
  | 7, 21 => 0x20000000006101000000000a10000000514c82010000000000006000000000000000000000c910000000000121030000000012102000000000e101000000000a1030000000000002000000000000300000000000060000000000005000000000610a000000000000300000000c8103000000000a100000000001210200000038062010000002802200000000004110a00000000061000000000000003000000001210000000000c9100000000000e10000000000000090000000002101000000000a10a00000000c0104
  | 7, 22 => 0xa102000000001210100000000121020000000000000000000000e1030000000012102000000000e101000000000e102000000000a101000000000000000000000061040000000000005000000000e100000000000a10000000000c810a0000051109202000000010c100000000000a10200000544c8202000000000a10400000514c8200000000000000500000000000070000000000004000000000e10200000000c8103000000000e100000000000610300000000000000000000109101000000480a2020000000000000
  | 7, 23 => 0x70000000109100000000000a103000000480e20100000000c010a000000000e104000000010c100000000000610400000000c51010000000000008000000000a1010000003806201000000000000700000524c42000000000000000000000000610300000000000050000000006104000000000000000000000000060000000000005000000000a1000000003806201000000380a20200000514c8201000000000e10000000000c0104000000000610a000000010910200000000000030000000000005000000000a102
  | 7, 24 => 0xa100000005400e20000000000000030000000012104000000000a1020000004802201000000000e101000000000e101000000000000800000000000070000054484202000000000000700000000121030000000000003000000000a1000000002806201000000480a20200000000121020000000000001000000000000800000000000030000000006101000004148020a000000000e100000000000e102000000000a10000000001001000000000000001000000280620200000514c82000000000000006000000008110a
  | 7, 25 => 0xa101000000000a10100000000c9102000000000e10000000038062010000000085100000000000e102000000000e102000000000a102000000000e1000000000012102000000000e1000000000000002000000380a201000000000a102000000010410000000000000040000000000000000000000a10000000000121010000000000002000000000e1000000000085101000000000e10a000000480e202000000000e101000000000a10200000000c51010000000000000000000380620000000000000020000000012100
  | 7, 26 => 0xc510a00000000c91010000000000008000000000000400000000000080000000000007000000000a101000000280620100000524c420000000540852000000000006101000000000a10a00000000000030000000006101000000000a100000000000000800000000000070000000002102000000000e101000000000000800000000000040000000000005000000000a1010000000000002000000000610000000001041040000001802200000000000e10200000000c11000000000006102000000000e1000000000006100
  | 7, 27 => 0x121020000000000003000000000000000000000000040000000012100000000000e10a00000000000080000000012104000000000000700000000021020000000000004000000000a104000000000a10a000000000a100000000380a2000000051508201000000000a1030000000000005000000000000700000000c910200000000851020000000000003000000000610300000000000040000000100103000000000a102000000000000300000000000040000000000002000000000000900000000000050000000006100
  | 7, 28 => 0xa10100000000000040000000000006000000000a10300000000000000000000012102000000000210200000000000010000000000008000000000e10000000000000050000000000006000000000210a00000524c0202000000000e1020000000000007000000000610a000000000000700000000c41010000000109102000000000e1000000000000003000000000e100000000000a1040000000012101000000000a104000000000e104000000000a10000000000c51000000000109102000000000a104000000000e104
  | 7, 29 => 0x300000000000010000000000004000000380220a00000000c8102000000480620000000000c510000000001091020000000000005000000000a1020000000000005000000010d1020000000000009000000010010200000000121000000000012102000000000000800000000061020000000000003000000008510a0000000000000000000000e103000000000e10000000000c4103000000000e1030000000000002000005348420100000535082020000000000006000000000000700000048062000000001802201
  | 7, 30 => 0x48022020000000000009000000000a10a000000000e10000000000c91000000000006101000000000e100000000380620200000000000080000000000004000000000a10200000524c4201000000000000300000028062020000000006102000000010910200000000000030000000000003000000000a100000000000a10400000524c4201000000000a104000000008110a0000000000002000000000e10200000000061020000053484200000000000210a0000000006100000000010910200000000061000000000012102
  | 7, 31 => 0x480220000000000c9108000000000000100000000000070000000002104000000000e10300000000000050000000000004000000000a1020000000000004000000004110a000000010d1020000000000005000000000e102000000480620000000500c5200000000001210000000000c91010000000109101000000008510a000000000000200000000121040000000002100000000000e101000000000000700000000000080000000006103000000000a10a000000004110a000000000000200000048062000000000000005
  | 7, 32 => 0x8000000000e100000000000000400000000000030000000012101000000000000500000000061020000000000009000000000e10200000000000090000000000002000000000610100000000021040000000000006000000000e100000000000000300000000021000000000000003000000000e1000000000012102000000000000100000000000070000000109102000000000e10300000000000030000000000002000000000a1010000000002103000000010c10100000000c910a00000315002000000000000001
  | 7, 33 => 0xa1020000000000005000000000e10000000000000020000000012100000000480620100000000021030000000012100000000008110a0000000109102000000000610000000000000070000004802202000000380a202000000001210300000000021020000000012101000000000e1030000000012100000000000a104000000000a1020000000105100000000000000400000000121000000003806200000000000610400000000c510000000000000080000000000000000000480a20200000511092020000000012103
  | 7, 34 => 0xe100000000000a101000000000000000000000000050000000012102000000000a1000000000000008000000000610a000000000e101000000000a1020000000000004000000000610200000000000010000000000002000000000a1030000000012102000000004010a000000000e1010000000000007000000000000700000000000060000000000004000005010d202000000000a1030000000012102000000000e10000000000061010000000000003000000000000300000544c820200000000000050000000104100
  | 7, 35 => 0x6100000000000000700000000000040000000000007000000480e201000000000e101000000010d101000000000000200000000000020000003802201000000480a20100000000c81030000000000000000000001210000000000c91000000000085100000000000a1010000000000004000000480620000000000121020000000000007000000000e10300000500c92020000000000004000000000e102000000000610100000321002000000000002104000000000e10200000000121010000000000004000000000e104
  | 7, 36 => 0xe104000000000000700000001091020000000000004000000000e100000000480620100000000000040000000000003000000480a20000000000851000000000006101000000000000100000000021010000002900200000000008510a0000000000001000000000e1000000000000006000000380220000000000c9102000000000a101000000000000700000000c910200000028022010000000012101000000000a10000000511092020000000012102000000000a101000000000000700000028022000000000012100
  | 7, 37 => 0x100000000000070000000000004000000000a1000000000012103000000000210a000000000a101000000000a102000000000e10200000000000030000000000003000005010d2020000053508202000000000610000000000c51010000000000003000000000a1010000000000000000000000a102000000000a10200000000000040000000000003000000000000400000000000000000000000000000000000e10100000000000040000000000003000000000a1010000000085100000000000e100000000000e100
  | 7, 38 => 0x61010000000000002000000000610200000000121020000000000008000000000e10a000000000000a0000053484201000000000e10300000000061040000052500200000000000e10000000000000020000000012102000000008510a0000000000000000004210020000000000000070000000000002000000001210200000000061000000000002102000005348420000000000121020000000000000000000000a1010000000104101000000000e1020000000085100000000000a102000000000a103000000000e100
  | 7, 39 => 0x10d1000000000000003000000000a104000000000000300000000000040000000000009000000001210300000000000070000000000002000000000000400000000000090000000012102000000001210200000000000010000000000008000000001210200000000061000000002806200000000000a10100000000000020000000000003000000000000300000000c91020000000000003000000001210100000000000030000000002104000000000e10a0000000000002000000000e10100000000000010000000000007
  | 7, 40 => 0xa102000000000a1020000000081102000000000e103000000000610100000001041000000000012102000000000a103000000380a20200000000c910200000000000010000000012101000000004110a000000000610100000500c9201000000000000400000000000070000000000009000000000a10000000000000020000000085100000000000a104000000000e101000000004110a000000000a104000000000e10200000000c4103000000000e1040000000012103000000000e100000000010d1020000000000002
  | 7, 41 => 0xe104000000000000300000000c01020000000012102000000280220000000000000040000000012102000000380a20100000000c5101000000000000900000000000080000000000005000000000e1030000000000009000000000610200000000000030000000000003000000590020100000000021020000000000002000000000a1000000000100103000000380a200000000000a102000000000a1040000000000005000000000000100000000c5100000000001210000000000000080000000000008000000000e101
  | 7, 42 => 0x10810000000000c41010000000002102000000000610300000324c52000000000000004000000480e200000000000a101000000000a10300000000c91020000000006100000000000a101000000000a10200000000000040000052504200000000000a10a000000000e1040000000000001000000000e1040000000000000000000000000300000000c510a0000000012104000000000e104000000000000700000000000090000000000005000000001210100000000c51000000000012102000000000a1010000000080103
  | 7, 43 => 0x600000000841000000000012101000000000a1020000000081102000000000e1010000000000000000000010910000000000c510000000000061020000000000005000000001210000000000121040000000012102000000000a10300000000c91000000000000005000000000a101000000000e104000000000e10400000018022010000000006100000000000e1000000000006104000000000e100000000000000400000000000050000000000008000000380a20a000000480220000000000000040000000105101
  | 7, 44 => 0x3000005348420000000001001010000000002103000000001210300000000000070000000000001000000000210a0000000000002000000001210200000000000030000000000004000000000a100000000000000100000000121020000000012102000000000000700000000021030000000002100000000480e2000000000000007000000000a10300000001001000000000012103000000000a1000000000000009000000010d101000000000000700000000000070000002802201000000480e200000000000a102
  | 7, 45 => 0x2000000000610100000000121020000000000008000000000210000000000121020000000000004000000000a10200000534842000000000000005000000000a1010000000000002000000000a1030000000109102000000000000300000524402000000000000009000000000a1020000000006100000000000000400000000000080000000000008000000380a2020000000012102000000000e1010000053508202000000000e1010000000000006000004244020a0000000000005000000000e1040000000012102
  | 7, 46 => 0x2000000000000300000000061010000003806201000000000e100000000001210200000000000080000000109100000000000a103000000000a10a0000000012100000000000a1000000000000008000000001210200000000c9102000000000e10a000000000000900000000c9102000000001210400000544c82020000000006100000000000a1000000000012102000000000e101000000000000500000000000070000000012102000000000000000000000c9102
  | 8, 0 => 0xc51010000000000001000000000e102000000000a10200000000c41020000000000002000000000000100000000000010000000000007000000004010a000000000000400000000000030000000000003000000000000600000000000020000000000004000000000000400000000000040000000012102000000008410000000000c4101000000000610000000000c910100000000000030000000000004000000000000300000001001000000000006101000000008510000000000000080000000108102000000010c102
  | 8, 1 => 0x70000000002101000000008510a00000000000040000000000004000000010c10200000000c41020000000000002000000008410000000000c910000000000021020000000000001000000000000a000000000e1000000000000003000000000000300000000841020000000012102000000000000200000000c410100000000000020000000000003000000000000200000001001020000000000004000000000000200000000c910200000000c91020000000000004000000000000100000000c41000000000000003
  | 8, 2 => 0x4000000000000a00000000000040000000000007000000000000300000000000010000000000002000000000210100000000c9100000000010410200000000000030000000100100000000000000400000000c810200000000c810100000000c810a0000000000003000000000e10200000000c41020000000085101000000000000000000000000000000000000003000000010c10000000000000000000000108101000000000000200000000851000000000000002000000000000400000000000030000000000000
  | 8, 3 => 0x841010000000000002000000000000000000000000040000000000001000000010d102000000008010100000000000070000000000001000000000000100000000841020000000000006000000000000a0000000084100000000000000100000000c010a000000000000a00000000000000000000000004000000010c1000000000000003000000000000100000000000010000000000000000000000610a0000000104100000000000000400000000000000000000000002000000000e1010000000000002000000000a100
  | 8, 4 => 0xe100000000000000200000000c9100000000000000300000000000080000000000001000000000000200000001081020000000040101000000000000a0000000000004000000000000400000000000000000000104100000000000000200000000000030000000006100000000000000400000000121000000000100102000000000000700000000000030000000080102000000000000a00000000000000000000080101000000000a1000000000000000000000000000400000000c910100000000000080000000000003
  | 8, 5 => 0x1041010000000012102000000000000100000000c9102000000010c101000000000a101000000000000300000000000040000000000002000000010c1000000000040101000000000210a00000000061000000000000004000000000a1020000000000002000000000000400000000000040000000000003000000000000000000000000040000000108101000000000000000000000000000000000000002000000000e1020000000000004000000000000000000000000050000000006100000000000000a00000000c9101
  | 8, 6 => 0x20000000000006000000000a1020000000000002000000000000a000000000000000000000c01010000000000003000000000000300000001041010000000000004000000000000a00000000c510000000000000050000000002100000000000000300000000c81000000000104100000000000a101000000000a101000000000000100000000c010000000000000070000000006100000000000a100000000000000700000000021020000000000004000000000000200000000c510100000001001020000000084102
  | 8, 7 => 0xe1000000000000002000000000e1010000000000000000000010810000000000061010000000012101000000000000400000000000040000000000003000000000000300000000061010000000000007000000000000400000000061010000000100101000000000000000000000c81010000000084102000000000000300000000000010000000000002000000000000000000000841010000000000000000000000a10200000000c81020000000108101000000000000a000000000000200000000000010000000000004
  | 8, 8 => 0x40000000000000000000000a100000000000000700000000000010000000080100000000004010100000000000020000000000003000000010010000000000000030000000080102000000000000100000000000000000000006101000000000e1010000000000000000000000000200000000000000000000000008000000000e101000000000a1010000000000000000000010d1020000000000001000000000e10200000000000010000000006100000000000000300000000c810000000000000010000000000001
  | 8, 9 => 0x1000000000000a00000000841000000000002102000000000000a000000000000000000000c8102000000000000700000000000030000000000006000000000000000000000c91020000000000002000000010910200000000000020000000000004000000000000700000000000030000000000000000000000000300000000c0100000000000000400000000000030000000000001000000000000400000001081020000000000004000000000a1020000000000000000000000000100000000851000000000000002
  | 8, 10 => 0x10d1020000000000001000000000000400000000851010000000000000000000000a1000000000040100000000010c100000000000000200000000801010000000000008000000000000000000000000020000000000000000000000210200000000c010100000000000030000000000007000000000000300000000000000000000000003000000000a10200000000c81020000000080101000000000000200000000000030000000000003000000000000800000000c0102000000000000300000000000000000000000004
  | 8, 11 => 0x100000000000040000000084101000000000000500000000000010000000000005000000004010000000001001000000000000000000000000000000000000000040000000000000000000000e101000000000a10a000000000000000000000021000000000006100000000000e1000000000000002000000000e1000000000000001000000000000a000000008410a00000000121010000000000001000000000210100000000000030000000100101000000000000400000000c810000000000000040000000006101
  | 8, 12 => 0x10c10100000000000030000000012102000000000000100000000c810100000000000040000000000002000000000000200000000c8100000000010c10100000001081010000000000002000000000000200000001081000000000012102000000000000100000000c81010000000000003000000000e101000000000000000000001001000000000000003000000000000100000000c0100000000000000000000000c5101000000000000600000000000030000000000004000000000e10000000000c5100000000010d102
  | 8, 13 => 0xe10000000000000020000000000004000000000000400000000000000000000000000000000000e10a00000000c5101000000000000000000000000000000000012100000000000000a00000000000040000000000008000000000000400000000000040000000000000000000010410100000000000040000000000002000000000a10100000000000000000000000003000000000000100000000801000000000000007000000000000100000000000030000000085100000000000000200000000c41010000000000001
  | 8, 14 => 0x85100000000000000a000000000000400000000000020000000104101000000001210200000000061010000000006100000000001210200000000000030000000040101000000000000200000000c4100000000000000100000000000010000000000004000000000000200000000c91010000000012102000000000e1000000000000004000000000000400000000c01010000000000002000000010010200000000000060000000012100000000000a10a000000000000a000000001210000000000000010000000000004
  | 8, 15 => 0x61010000000000002000000004110a00000000000020000000000002
  | 9, 0 => 0x200000000000020000000000000000000000000a000000000000000000000000010000000000000000000000000100000000000010000000000002
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 12 0 (CN s)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_x0_1 roots_x0_1 8 s ws hint
  | 1 => checkCutEntry dom_x1_1 roots_x1_1 8 s ws hint
  | 2 => checkCutEntry dom_x5_1 roots_x5_1 8 s ws hint
  | 3 => checkCutEntry dom_x2_0 roots_x2_0 7 s ws hint
  | 4 => checkCutEntry dom_x3_0 roots_x3_0 7 s ws hint
  | 5 => checkCutEntry dom_x0_0 roots_x0_0 6 s ws hint
  | 6 => checkCutEntry dom_x1_0 roots_x1_0 6 s ws hint
  | 7 => checkCutEntry dom_x4_0 roots_x4_0 6 s ws hint
  | 8 => checkCutEntry dom_x4_1 roots_x4_1 6 s ws hint
  | 9 => checkCutEntry dom_x5_0 roots_x5_0 6 s ws hint
  | 10 => checkCutEntry dom_x0_1_x1_1 roots_x0_1_x1_1 7 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool := let i := cidxH s h; decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 52 (i % 32))
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 2654435769 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 2654435769 ys) ys = true) : ¬ RunD dom_63 goalM u ys := by
  unfold cutHitH at h; simp only [Bool.and_eq_true] at h; have hc := h.2; unfold checkCutByIdx at hc; split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_x0_1 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_x1_1 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_x5_1 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_x2_0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_x3_0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_x0_0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_x1_0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_x4_0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_x4_1 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_x5_0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_x0_1_x1_1 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_63 goalM u ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := [[(0x2222222222222222, 1), (0xf000f000f000f0, 4)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_63 == dom_63) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 2654435769 zs symsG zs (hk 2654435769 zs)
theorem ori_ok {u ys} (h : RunD dom_63 goalM u ys) : RunD dom_63 goalM u (ori ys) := pickMin_runD 2654435769 ys h symsG ys (hk 2654435769 ys) symsG_ok h
def Z (s : Nat) := bar dom_63 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 2654435769 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
private theorem z5 : ∀ i, 0 ≤ i → i < 0 → Z 5 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 32 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 32 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_32 : ∀ i, 32 ≤ i → i < 64 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 32 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_64 : ∀ i, 64 ≤ i → i < 67 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 3 64 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 67 → Z 6 i = true := (range_split z6_0 (range_split z6_32 z6_64))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 32 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 32 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_32 : ∀ i, 32 ≤ i → i < 64 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 32 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_64 : ∀ i, 64 ≤ i → i < 96 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 32 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_96 : ∀ i, 96 ≤ i → i < 128 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 32 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_128 : ∀ i, 128 ≤ i → i < 160 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 32 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_160 : ∀ i, 160 ≤ i → i < 192 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 32 160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_192 : ∀ i, 192 ≤ i → i < 224 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 32 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_224 : ∀ i, 224 ≤ i → i < 256 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 32 224 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_256 : ∀ i, 256 ≤ i → i < 288 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 32 256 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_288 : ∀ i, 288 ≤ i → i < 320 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 32 288 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_320 : ∀ i, 320 ≤ i → i < 352 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 32 320 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_352 : ∀ i, 352 ≤ i → i < 384 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 32 352 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_384 : ∀ i, 384 ≤ i → i < 404 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 20 384 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 404 → Z 7 i = true := (range_split (range_split (range_split z7_0 (range_split z7_32 z7_64)) (range_split z7_96 (range_split z7_128 z7_160))) (range_split (range_split z7_192 (range_split z7_224 z7_256)) (range_split (range_split z7_288 z7_320) (range_split z7_352 z7_384))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_0 : ∀ i, 0 ≤ i → i < 32 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 32 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_32 : ∀ i, 32 ≤ i → i < 64 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 32 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_64 : ∀ i, 64 ≤ i → i < 96 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 32 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_96 : ∀ i, 96 ≤ i → i < 128 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 32 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_128 : ∀ i, 128 ≤ i → i < 160 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 32 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_160 : ∀ i, 160 ≤ i → i < 171 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 11 160 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 171 → Z 8 i = true := (range_split (range_split z8_0 (range_split z8_32 z8_64)) (range_split z8_96 (range_split z8_128 z8_160)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9 : ∀ i, 0 ≤ i → i < 17 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 17 0 = true)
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
def RootG (s : Nat) : Bool := scr dom_63 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 6 5 = true := by decide +kernel
set_option maxRecDepth 40000 in
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
set_option maxRecDepth 40000 in
theorem noRunFull (s : Nat) (hs : s ≤ 10) (h : RunD dom_63 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr; rw [Bool.or_eq_true, Bool.or_eq_true] at hr
  rcases hr with (hscr | hcut) | hf
  · have hno := scr_no pool6G h; rw [hscr] at hno; contradiction
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
set_option maxRecDepth 40000 in
theorem noCircuit : Lower dom_63 roots_63 goal_63 11 := by
  intro p bank hr ha; by_contra! hsmall
  have hnc : ¬ IsConst dom_63 goal_63 := by
    have h0 : isConstB dom_63 goal_63 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]; exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction
end S_63
theorem low_63 : Lower dom_63 roots_63 goal_63 11 := S_63.noCircuit

def pt6 (r : Nat) : Fin 6 → Bool := fun i => r.testBit i.val
theorem roots_63_bits : ∀ r : Fin 64, roots_63.map (·.testBit r.val) = List.ofFn (pt6 r.val) := by decide +kernel
theorem dom_63_lt : ∀ r : Fin 64, dom_63.testBit r.val = true := by decide +kernel
theorem lower_to_circuit6 (f : (Fin 6 → Bool) → Bool) (T lb : Nat)
    (hT : ∀ r : Fin 64, T.testBit r.val = f (pt6 r.val))
    (hncT : ¬ IsConst dom_63 T)
    (hlow : Lower dom_63 roots_63 T lb) :
    ∀ t : ℕ, HasCircuitSize 6 f t → lb ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ roots_63, Avail mask256 roots_63 v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates roots_63 hfan 0 roots_63 roots_63 rfl hsup0
  set out := (execN C.gates roots_63).getD C.output 0
  have hout : out &&& dom_63 = T &&& dom_63 := by
    apply Nat.eq_of_testBit_eq; intro r
    rw [Nat.testBit_and, Nat.testBit_and]
    by_cases hlt : r < 64
    · rw [dom_63_lt ⟨r, hlt⟩, Bool.and_true, Bool.and_true]
      have h1 := execN_bit C.gates roots_63 r (by omega) (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [roots_63_bits ⟨r, hlt⟩] at h2
      have hgd : ((execN C.gates roots_63).map (·.testBit r)).getD C.output false = out.testBit r := by
        simp only [out, List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates roots_63)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      exact h2.trans ((hev (pt6 r)).trans (hT ⟨r, hlt⟩).symm)
    · have hd : dom_63.testBit r = false := by
        apply Nat.testBit_lt_two_pow
        have h64 : dom_63 < 2 ^ 64 := by decide
        exact lt_of_lt_of_le h64 (Nat.pow_le_pow_right (by omega) (by omega))
      rw [hd, Bool.and_false, Bool.and_false]
  have hav_out : Avail mask256 bank out := by
    by_cases hi : C.output < (execN C.gates roots_63).length
    · exact hsup _ (getD_mem hi)
    · rw [show out = 0 from List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hd63 : dom_63 &&& mask256 = dom_63 := by decide
  have hm256 : mask256 &&& mask256 = mask256 := by decide
  have houtm : (out &&& mask256) &&& dom_63 = T &&& dom_63 := by
    rw [Nat.and_assoc, Nat.and_comm mask256 dom_63, hd63, hout]
  have hnc_m : ¬ IsConst dom_63 (out &&& mask256) := fun hc => hncT (by rcases hc with h0 | h1; exact Or.inl (houtm.symm.trans h0); exact Or.inr (houtm.symm.trans h1))
  have hnc_256 : ¬ IsConst mask256 out := fun hc => hnc_m (by
    rcases hc with h0 | h1
    · exact Or.inl (by rw [h0]; simp)
    · exact Or.inr (by rw [h1, Nat.and_comm, hd63]))
  obtain ⟨s, ws, hs, _, hws, hrun⟩ := reach_to_run hm256 hnc_256 hr hav_out
  have hws63 : ∀ w ∈ ws, Avail dom_63 roots_63 w := fun w hw => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 (hws w hw)
    exact Or.inr ⟨u, hu, by rw [Nat.and_assoc, Nat.and_comm mask256 dom_63, hd63]⟩
  obtain ⟨q, next, hq, hav_q, hqp⟩ := contraction hd63 hd63 hnc_m hrun (show NatReach dom_63 roots_63 0 roots_63 from rfl) hws63
  have hL := hlow q next hq (avail_of_eq houtm hav_q)
  show lb ≤ t
  have : C.gates.length ≤ t := hsz
  omega

def wit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 2]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [6, 5]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [4, 2]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [8, 1]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [4, 2]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [10, 3]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [11, 0]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [12, 9]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [8, 11]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [14, 7]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [15, 13]⟩], 16⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17215267689986056192 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 :=
  ⟨wit, by simp [wit, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

theorem hT6 : ∀ r : Fin 64, goal_63.testBit r.val = (17215267689986056192 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex (pt6 r.val)) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17215267689986056192 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  lower_to_circuit6 (fun x : Fin 6 → Bool => (17215267689986056192 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) goal_63 11 hT6 (by unfold IsConst; decide) low_63

end PEqualNP.Outside.V_meta_79124__k11_aux

theorem PEqualNP.Outside.V_meta_79124__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17215267689986056192 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17215267689986056192 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_79124__k11_aux.upper, PEqualNP.Outside.V_meta_79124__k11_aux.lower⟩
