import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_100614__k11_aux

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

def dom_126 : Nat := 0x55555555555555555555555555555555
def goal_126 : Nat := 0xfc00cc00f0000000c000000000000000fc00cc00f0000000c000000000000000
def roots_126 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xfeaacc00f0000000c000000000000000feaacc00f0000000c000000000000000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_126
def pairsG : List (Nat × Nat) := [(28, 92), (30, 62), (30, 94), (42, 106), (46, 62), (46, 110), (54, 62), (58, 62), (58, 122), (60, 62), (60, 124), (74, 106), (76, 92), (78, 94), (78, 110), (84, 92), (86, 94), (88, 92), (90, 94), (90, 122), (98, 106), (102, 110), (104, 106), (108, 110), (108, 124), (114, 122), (116, 124), (118, 126), (120, 122), (120, 124)]
def r1sG : List Nat := [28, 30, 30, 42, 46, 46, 54, 58, 58, 60, 60, 74, 76, 78, 78, 84, 86, 88, 90, 90, 98, 102, 104, 108, 108, 114, 116, 118, 120, 120]
def r2sG : List Nat := [92, 62, 94, 106, 62, 110, 62, 62, 122, 62, 124, 106, 92, 94, 110, 92, 94, 92, 94, 122, 106, 110, 106, 110, 124, 122, 124, 126, 122, 124]
def mpG : Nat := 0x3fffffff
def pool6G : List Nat := [85891531827804, 99085872687708]
def xsM : List Nat := roots_126.map (· &&& dom_126)
def goalM : Nat := goal_126 &&& dom_126
def NN : Nat → Nat
  | 4 => 1
  | 5 => 1
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x80f41b18
  | 5, 0 => 0x473ace3d
  | 6, 0 => 0x14e06d24
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaaaa0000aaaa0000aaaa0000aaaa000141414141414141414141414141414142aaaaaaa800000002aaaaaaa8000000044444444444444444444444444444444aa00aa00aa00aa00aa00aa00aa00aa0141400001414000014140000141400002222222200000000222222220000000055555555555555550000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x6884
  | 5, 0, 0 => 0x56a05
  | 6, 0, 0 => 0x2f7a06
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 16
  | 5 => 19
  | 6 => 22
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 127 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf83e1f1cda1f677ffc01fe0a3d69fec739fefcc01864728c007e3ffff800
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfc3edf5eda7f6f7ffe13fe9afd6bfefffffffed07b6d76be12febffffd2d
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 30 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 30 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_126 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_126 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12)], [(0xcccccccc00000000cccccccc00000000cccccccc00000000cccccccc, 30)], [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)], [(0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0, 28), (0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14)], [(0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12), (0xcccccccc00000000cccccccc00000000cccccccc00000000cccccccc, 30)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_126 == dom_126) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_126 goalM u ys) : RunD dom_126 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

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
private theorem z5 : ∀ i, 0 ≤ i → i < 1 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 1 0 = true)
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
  scr dom_126 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_126 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_126 roots_126 goal_126 7 := by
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

theorem low_126 : Lower dom_126 roots_126 goal_126 7 := S_126.noCircuit

namespace S_127
def pairsG : List (Nat × Nat) := [(28, 92), (29, 93), (30, 62), (30, 94), (31, 63), (31, 95), (42, 106), (43, 107), (46, 62), (46, 110), (47, 63), (47, 111), (49, 113), (51, 115), (53, 117), (54, 62), (55, 63), (55, 119), (57, 121), (58, 62), (58, 122), (59, 63), (59, 123), (60, 62), (60, 124), (61, 63), (61, 125), (74, 106), (75, 107), (76, 92), (77, 93), (78, 94), (78, 110), (79, 95), (79, 111), (81, 113), (83, 115), (84, 92), (85, 93), (85, 117), (86, 94), (87, 95), (87, 119), (88, 92), (89, 93), (89, 121), (90, 94), (90, 122), (91, 95), (91, 123), (97, 113), (98, 106), (99, 107), (99, 115), (101, 117), (102, 110), (103, 111), (103, 119), (104, 106), (105, 107), (105, 121), (108, 110), (108, 124), (109, 111), (109, 125), (112, 113), (114, 115), (114, 122), (116, 117), (116, 124), (118, 119), (118, 126), (120, 121), (120, 122), (120, 124)]
def r1sG : List Nat := [28, 29, 30, 30, 31, 31, 42, 43, 46, 46, 47, 47, 49, 51, 53, 54, 55, 55, 57, 58, 58, 59, 59, 60, 60, 61, 61, 74, 75, 76, 77, 78, 78, 79, 79, 81, 83, 84, 85, 85, 86, 87, 87, 88, 89, 89, 90, 90, 91, 91, 97, 98, 99, 99, 101, 102, 103, 103, 104, 105, 105, 108, 108, 109, 109, 112, 114, 114, 116, 116, 118, 118, 120, 120, 120]
def r2sG : List Nat := [92, 93, 62, 94, 63, 95, 106, 107, 62, 110, 63, 111, 113, 115, 117, 62, 63, 119, 121, 62, 122, 63, 123, 62, 124, 63, 125, 106, 107, 92, 93, 94, 110, 95, 111, 113, 115, 92, 93, 117, 94, 95, 119, 92, 93, 121, 94, 122, 95, 123, 113, 106, 107, 115, 117, 110, 111, 119, 106, 107, 121, 110, 124, 111, 125, 113, 115, 122, 117, 124, 119, 126, 121, 122, 124]
def mpG : Nat := 0x7ffffffffffffffffff
def pool6G : List Nat := [120049658387562, 65005863722046, 86270448202076, 67325632601150, 113486713481841, 99085889532252, 86270178849130, 113624692252017, 113452487962986, 95920028802161, 67273908444222, 120109556186716, 120049658392938, 95791582441820, 85891551805276, 93928375413340, 95792391088732, 100189696059996, 95998549782108, 113590467124330, 60676470037566, 51811925977662, 87064749104234, 109243960482922, 113453028170858, 113503893351025, 119005746522972, 84787742009948, 51811657538622, 86996298066524]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 3 => 2
  | 4 => 9
  | 5 => 86
  | 6 => 790
  | 7 => 1938
  | 8 => 859
  | 9 => 41
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x8466b8723cc06bb7
  | 4, 0 => 0xd1d1ed99b7a81d5891e619d9860d23146692feca20f0ad351e470856069d1654014386b8
  | 5, 0 => 0x74126031706878a26c0a2b9c69496cef68ea521d67b9120a67af3d02655b14bf64a619746461a82b63078eab5fe03d335c45b4c6593c86fc54a219125152fa03501d12734de36f274db08c664a22f4d44726bc5645afd9db44ac5b2042df25263ff0f98b3eed41cb3d76f8c53ba4cc3b3b8d5ee93add1d9239ee90bc3873a01a38445d6b366f4e6935b9558a34969a9c346ceafb346cb5302d8be3b12d2c62a024c0151e22a028801f0f30a31e8854571ce517021badc1f819b5a3af17fbd7d515d782d115cc692f1555e6d71264694c0f840aa80eb48cbe0e8257230aa48d120a221910046e16f8043bb4e30390ccde02f30203027749d400f7559900a2eb33
  | 5, 1 => 0xf8b3643feb598935e7f674bde3b83d94d3bcc334b37ddc8fab34775ea98dcb14a4bb8d7ca15f80de9d5f590f992eb9f7938c847b8f9a2d1a8a506da088b878fa830152cf82ef5ed9817e200f7d36a6fb7cda7dad7716c7af
  | 6, 0 => 0xb1fe2b00afa46410aca6ca00a84fe450a6e8bc60a380ef10a2f024c0a256a5c09fb626609d210e409a901a90934693708e56ae908d6063608d0c58a08cc4bf70863b3ff0850835907f77b5607886bbb075a15f80750ceff073533b6071aca5f07179c1a07035de806cd1f94067e2832062a8c400615dba105e860f205e582a605e47fa905730ba205381f4104ee6d67047c4d100453b61d042e2a1d0425aabe03fb1c9e03eb20ac0390d0ff037455d7035fcde102941f4d0270ab7302585157023aecf80227baa101ecd2db01e5ae7c01e21a6a01c6b55201b1e652018581f701735e1801665c9a0152e74100ff2c7900edbce50086150e003fdc58001079ea
  | 6, 1 => 0x148d95161488676d1486977c14820ea5146f783c1466fab3145b9abc144f0b7f13f363db13dccd1c13863b6413500cbc1346b5fc133958aa1339183112cfb5ff12b3e27b12b26ad512a3172312a2a6f512971e561292112912855b0411cc76e71182fb251127472c10fb507610a91f811072636a10654efe1063eb9210459ded10381af00fdaa4220fc615a70fa9bf150f60dfd50f16fb550f01ab7d0ec867210eb459e70ea0893e0ea07c670e228d240dfdc9e40db140450dad44c40d9ca19b0d9759d90d4570360d34e6c20d2123a70d1abe440cf95e9b0cd2ad980c918ea20c7e725d0c64e5d80c06fef40bc210140bafa45a0b7e65010b57b83e0b5236d0
  | 6, 2 => 0x232cd138232b6cc7225ba2a7221e229021ff6a3021fe232b21b9a971217804da212d66b821288bc021000dbe20ee3355202af72b1febdaa21fcc95c11fb82d731fb5c04e1fa33f1d1f5ca9ac1f45397f1f145c731f0570481ea0c4001ea0af631dc119841db701da1db2516b1d7b666a1d633a601ce065791c8bfb3f1c47327f1c1ed71c1b98aa761b699fb01b5e16071b5d86931adedf7d1addb07d1a7343021a2adf8919d7d27918ab15f7188d1be717fa028a17f6bf5a17f2eab217dcb23a17acd70617a6e83e17a17a77177f1360175fd78d175ee7b81743dd611734fb3f16acae38168b05831637081715d61504153271cb14e65df814dc52dc148fac9f
  | 6, 3 => 0x2f7134212f654a5b2f55647e2f0c67022ef9eb742eb0eeff2e9800da2e83dff52e69cbf72e5fa44c2db2f07e2da74bb62d5d3ef72d23ed9e2d05baa12c5aabf92c14dabd2c0753bf2bbbdd222b6147192b50a4bf2aff5d4d2afe22fe2af9ee4d2a7904972a696e732a6478692a4ebb1e2a2c95cd29a04cfe29760ea2296bc30b295071f828ef72ff28a8250f289b413a2835123128109c81280315b127a69e8a2774c7c6274de056273c54d6270d9af6266796a2266637452659195e26486343264058212554cb7b251540ed24f74fc12495a00a2492db05248fb62724679294245cd79a2429213d240983a323dca28723c6f6a123ad32a6236ab588232f8d6f
  | 6, 4 => 0x3e5d895d3e47a5333dd8cb843d63938e3d06b18d3c9f04e63c7af0b93c4a03b63c08251d3bf33cf83b96a0e83b8b1ec73b8820f93a9caae63a7f170239ce080a3964f6f43933736238acef7737f566e837ea9a4a37e1ea7f37dbcef537b4417737aecd1437a6a9f937161a5c3701c37136c17b2736b32cef3696cd45368c5a8d3651b677363c029d362377de35e19de935deed7835dc2a1435db947c35b9558a357ac8c53479efe43477bd933438cffa342d865d342c55b933c5ecb533676343334a799e32b83d0132b5acb2320ae65831fe715f31bfdd3c319ed99731107bd830d6b87e30ba5a9130b5568d307309c3300c10622fae443d2fa980ae2f9b7efb
  | 6, 5 => 0x4aa1a6954a9641134a722e714a65481c4a219f00497a1cd349316ef049048f0148a461d448886f8f487d0113480c8c2347d8738847b0c794475664004724945d471d381e470dc9af46d9b8fa464b14984624709c462302e246194a9e460cd86a4605f82945cedbce459499ec44cfdaf944c1aaaa44b9040a44b10824443228d4442f1a90441ee50343ebabbc43d4d00943d1983343bf440543a498a0436ce6d0435242794338b6f14325bb7e42f75c9f4288700f425a233b41f18578418159fb410eccb240f9514040b2543e408ff64340803fe44056fe46403d35b240343df33f9176583f8ac88b3f83c2793f65e7f43f2015493f1d63673ef2c8b83ee3005d
  | 6, 6 => 0x5d1040955cf8011e5c59d1a25bdd76575bd947e35bcd175f5bbe0abb5bb54b9a5b62d08e5b2875e95aa5c4595a7f16b65a0d639959fab61f59e3d0d559ccb7af59a5c11f59982c145960bc74595609c8594311d4593f708958c734d8583bf50857cd163a5786da99574b98ab57106d49564b784e5647c1e8553d3d9a54eaa60454b463e054659896544e05ad543927a553794545531cd735528fe9c5524bda18522f3092522e83185205cf265204961751feace251df0e0a50f764f3508c0160500f70394f74fe964f342a2e4f2ce9444f293d674e8cb96a4e5d17a64e467a824e2c07c74da6124e4d62e8924d2f0b894c7a59644b9675304ab531fb4ab494c3
  | 6, 7 => 0x6f14c2636f0b996a6f04712a6ef19bbd6edb0ff36eba991c6eabfa7b6dbf22546d100f0f6bab9f066aefc79d6aece4e86a82a47d6a6074b46a0c9de56a01ee926974a0e2696685f2694126cd693f9a5e68f3fbec68d25c7667d62e4667bd7f8a67baf87d67b9120a67b468d2665c32d2665bf37366202a5065f83b15655a944564fc688f64a1566a646f4b6d64413ea863984df36377049163436ce06301649a62a5c2906255c22261e3050460cce5f660b30b416060114a605dd7ca5fca1f315f9de9205f4d35705f34755f5efde2b65ede95d15ecb58025e954b935e77bc3c5e731c2d5e6c68e65e0cd01e5defb4a25dd2273d5d7662ae5d4e39405d3febd5
  | 6, 8 => 0x82c2fc9a8273204b8246d52881d77d688128f9e78009a67d7f54d1e87f36d9a47ed045b47ecb7fab7eb63d787de5584d7ddab3a47d04e7047c6b488c7c572b497ba544237b6049807b041bda7ad33f027ac345bf7a8cbf957a7fede97a57d5bc7a1415af79fe80ce79c80460799b9cfb7923f44978d0532d787a528778774a4c786307c6784c4c49780ab01e77f2c97b7765625176f0957e76ab129a766e88ec7669b3847654734f764bdec47636276475e2df4975aa5b2b7563843a7550939d75212808744968b772eafe12728d314971fbc20071e1099271c6f1b7719e4bcd71543d5f7106f4537050d2d27009635a6fa82ea26fa7dfea6fa16d0c6f391dc8
  | 6, 9 => 0x95679b99934267df93364d7292a1684a9283f14e91cd8b63911a602690a094249098da1c907e80cf906ec040906e65aa903522408ff4f07d8efd81768ec1e8e08e7440368dea71bf8d199a378cf978fa8cdb9e198caaba7e8c98cfbe8c9852738c4d17228bfbc27e8b72df238b58c5838b162eb78b0422f48ae22dec8adb39318a7fb9ec8a59df148a2db7718a2595e589485fe889479fb988cdb97c8866edc4883e5f5287f9707287376d1c86c0838b8666e3e1864e881085e1dc19858c3eb3858214c6853bfdba851b86e3849d57a984897a29842a9ca083f0259f83b7c4d083a2fa8e836b2d9e835527ed83510c1b833f1824833591cc82e3f6ce82c3d7f7
  | 6, 10 => 0xb586d272b559774db478153ab3bf29e7b383e033b36cc8c7b3357860b28487b4b2536edab24c7f97b1c02771b1869eceb0498395af4df4b6af1f097cadf4fb33adf114dcadaca363abf2ca9babbcf8f4abb36534aaefd9a5aadeba76a853ad5fa7929eeda6f8ae38a6c58daaa5e5bc24a54fc23ea48539f2a3d8617ca3b96852a38cea23a2bd7a72a2b3650ba2792b4da19d8950a038174b9fff68799ff3528b9f51bf269e3b188c9d8eb8249d5e45479d3a01dc9d32eb259d0b7e099c4c29e19be0c4d59ba34b8b9b1b0f589ace8f779a9d509b9a7f5d0d9a0aa27599ac3eed99a7d87c992c03d497d18a0a97a2a733965048c595ccbed695932e60957dd9c9
  | 6, 11 => 0xdff59ba7df2a248fdbb37714dba1636fdb5e2894d860f670d741f93bd71ba79ad7095e0fd5278417d2cdc3d0d21aec53d1df8b0ecfb8b818cfa2f989cf9fc8e7cf8ef8eccebdc6aace6bb19acda9f147cc13dbc4ca2017aec9c90646c9439cb4c8425451c75649d7c74c39e8c6f4f36dc6beea51c6b51fbbc69342fec66b6c2fc628a444c5c77d1ac5031f06c3c30b92c2aeae4ec25bd0fac259306fc2469262c18e893ec0f4f264c07b6d12bf92edb9bf778c79bf2e0c2ebf191d62bebdbcf1be802a37be57dd98bd059b76bc027b19bbdce0babb1f02b7ba1a5619b9e1d70db9da2dcdb96108cfb8fc52b7b7cc067ab71bc37bb6a1cfa8b64b8be7b5f8c31e
  | 6, 12 => 0xfcc3a50af91c27fff74b0d6af5474467f1628940f0b49784ecc96334eb39915feb0d498eead5c886ea946691e8935eeae84dc7e5e824142ae7f674bde7e853bce34217c4e3157cc8e24de553e20b2a62e1e52835e05d2ceb
  | 7, 0 => 0x508f76c04efe59204d30b6e04d04f7504c9cdcd04c274a204b784ae04b758f4049854cd048b09aa045ad592042d1db2041491590409a9b203e5d37903d8d98203d7999b03d1490503b6601303ab2eb5039d8bc8039ca40c037b89870357ab1f034829b80307533202e1221302dd727602d6b59702cd2a1102c3a51a02c36ffb02af43b602941f4d0285c8da027bfc240275d743025be68502451e7e0220a752021931bd0217769f01db182601d9bbc601c4277f01c0a2e70195f83c016eee09016d22d9014b17eb0149ad360145ee0801314bf400eb1ce200e3454100dc2c9a00d8554d00bd3370009d9877008cadbf006f4674002734cd00086ca600033884
  | 7, 1 => 0x9380fd4092ba000090bc32608ff05a508ec05ad08b8619108b4d95c089a90f10894db8b0891d3ec085814c60854b33408426d4b080ed28007f001d107cfc75b07c3285f07b3f6a507986884079798d607778738076ca8b507689f95073ebfe6072f7f9a071b81b706f3af7a06f32c2d06f1647006eb86ba06e6a5af06e6829306d3d5a706cb4f9006b1ff09069a9c1e06931115068465340679547206702c4b06477c68064302cb0635cb100630f1ee062a64c90625404d0605157705f4311f05f3d59705c9aa8f05b0d54a05af99e505adbcb6059368410587632c056c0a58056a15c80562d82e05521b86053fd13905382aab05356f3f0534e27e052a474c
  | 7, 2 => 0xd37c6c30d1cb5990cfefdb80ced781e0ce706bd0cd661dd0cd582ae0ccb350e0c7697f70c52c6710c51f0e90c33e2950c2204c60c19d8830c18ba750c0893570c06fef40bfe21200be626c50bd97f010bc210140baad0170b9faaee0b90e4b00b840eb90b802fe30b5dff560b5aefaf0b57b83e0b4e86960b37ca880b1def470b0bcbd80ac65b250ab9361b0aa809520a9c659f0a91bd830a91929f0a7fa2dc0a6f5a300a6e173a0a614bb00a5779500a51f6cf0a4866b60a4627ff0a3ba75e0a35e04f0a1983df0a15f3e70a0e18860a04f85209ec861709e8b8d709d4292b09c7034909a901a90998f671098f4acd098bc15f097a66210975d7d209717e68
  | 7, 3 => 0x1302902812e7b95212d65d8612a1df22127fa4761268587c124acf1412432199123acfc012373fbc12244500120d0f3e11ed677b11ec4a09119b4df51192bda4118eddee1184775f116fd0db115dfbf911523d8b113ef7131129b4bb11191dab111834c710fb507610fa400110f75cf310e7060f10c2f5051094027110856c4710820ec21067e67b1062d7fb103f7ece1019c3b41012983e0fec53740fd04d310fba4e5f0faae4700fa5401f0f6db17e0f544ec70f34b9810f2360c70efe9d130ea52b100e9bbe830e977a600e7003840e6fa2b50e64937e0e41ea2f0e3737650e150fb00dfd8ba00de589d40dcbec5d0d6cdfe80d69f8b30d4eb07c0d4d055b
  | 7, 4 => 0x17662aca175e0d31175808f0173278ed1727759e1720c066171304c617115e6916fee69616db87d516d9da4616d5794f16ac241d16a045db166030cc165ad6cc1656649f165248d9164f3e28163d2d1716338ce7163044fe162304d0161db57d161d9c8c160187df15e7beba15e1007b15ce4e6915c9631715c4d82715670eae15568145154aff0b152e33751528cfd31525feb914fb826a14ea93a514e9bf2214c0bcb214be8abf14a27132148b7a5c146ac20b1424bc5813f61b8c13f1825713ef030c13db80c413cca60e13c0d07813b7452f13a9910b13a885501399e5af13870ab2137d159a1364e40d13525e14134bd76913271eb9130fd46b1306919e
  | 7, 5 => 0x1c71e4881c5b2ca51c4774511c402d061c27c3031c1b4f211c0f84c21bf5e1041bea47711be51b771bd7173a1bbca6341bb5f8361ba8c3501b8f0c481b81a0291b56186d1b4533881b1bdf051b11a84e1b02b2151aefe2661adde1ea1ace934f1acd78dd1acadce91abfa9ea1abab8251aaaa2731a8ed1bd1a8af6b41a7d1fc81a609bfb1a48036e1a468bb51a4307a919f6988819edad7f19cc541719c58f4719a37236198d37cb196005fc195e111b19542f8a193520121931313f19233267190d62d619011df9188bb0621874ded01827dd851815c0da181305c317e67a6017e0636a17d0b1b817bf34b4179f56e0179e03941776e90c1775f57017732fe5
  | 7, 6 => 0x2180fbc1217042062133f628212098c8210621ad20fa014820d44a1520cd6dc520c57e8d20ae554020a2b740209df35c208cfc252086e9f02078117a203fc9492022f7f5201b7f3d2014f6c6200d1e75200418631ff036351febdaa21fe187871fd811c61fd4b6831faac7411f9ae7d91f8a97fe1f7542f01f5c86281f53d4e01f384a711f303c131f1952bd1f13ed181efd96b61efb0e661ed15e401ec9a6f71ec5cdd51ebb6f221eaa42ab1e8148d51e4bb9171e14bd7d1dff30a61df8bd821df2033f1de939721dd253aa1dc5bfeb1d71e87e1d48f2521d3c2d0e1d2d173c1d1043301cf51ab41cadccc41c9b82401c9097a41c8e841f1c8d0fad1c8014c2
  | 7, 7 => 0x25d19b4025c8bcd825ba81a225b8ea7e25a9658c259602d1258993a225615580254d36b025293389251ff9a024fb646024e08d7224dbb8c024d2d63e24c9371824c7a01b24b64aa324b2ba81248f15d7248b05f6247d0fd3246cacb82426f1ca2413e44d24115f1d23f4142323dab2aa23daaaca23d66c0123ba3a9923977c0c238c1e28237cdf752355f3872351a01d233bb589231f235d231a64bb2315b2e2231151c22307a13a2303c0fb22ee6797229f3d382290d02822853e74227eed50227764612271615e2268e1c42254e3ac225358f3225356d5224692d021fd997521fa927021f97daf21b9a97121af3d442192358f2185666421833ea12182218f
  | 7, 8 => 0x2a4e6ff52a2fc90329ffda8d29fb7a3429ed2e4429e3487529c0dace2992d30e29529a61293cc1c1293a71f92931c02929019fa529018c1128ef72ff28e70e2428d8faf328c82b4228b5cf0b28ab0abf28a985ec28a03c07289455042875e74f28727a44285d8861283e12892822d25f28181b2a27ed577827c49a3a27b7cc6d27b71d74279ef905279ce962279bda77278b7ca527805611277ca5ed2774c7c62774b6b72757fe68273c54d62738bc492712759926a0a84a269b28e92699e792268b58172689abb7267a268c267858ab266796a226668a4326653d7e265d7657263fbf252636069326332fcf261f05832616ccf42604191425fbf88525de164a
  | 7, 9 => 0x2f3605002f2ce4cc2efc0c8a2eb02cb22ea2529b2e9e7fe92e4f5a0a2e450da42e30869a2e2d98992e2af0ab2e17c79a2e018f942ddb9df12dcc5da52dcabd7e2dc2dfc42d964cd22d94e5da2d920e5c2d8fa4172d7716ed2d7306ce2d6bd8602d62ead42d57fae02d5577772d3c4e342d36a8552cfc5ec32cf1b2a32cee312a2cd3970b2cc663a72caedf972c9b14692c8ff57a2c76e7bc2c5edd722c5170532c4f33532be83dee2bc41b672bbf38c12bbd11232ba14e5f2b8dda0b2b895bc02b6264c42b57f9062b4fb9e82b4a4e572b2ee6b12b03ffa72aff62512ae907422adb17f52aafe87f2a9d14172a71b0ff2a6230c02a5c92ff2a5397032a529f2e
  | 7, 10 => 0x34b1ebf2347febe2347ab70e3449c6413416970033be657933af252d33a2557d339b8194336bcf10335a973e33476c913347206533215d3932efd1de32e7a91e328181fc327dfa05327c845f326d855932607e9c325632be3254bfcc32385ea93230459b322e896b32226dfb3207558931e6f3fb31d1dc0f31ac721c31a30c9731837dcb3148b434312a6a6f311bb38730ff640830fdb59830f8a76830ea050630d98dd730d7436830cc821c30c187483096061d307cf70f306723463065364c305d900f3043c96530285f0f30166e862fce003c2fcb2f6b2fca71a22fa98a592fa77c282fa1bc442f9b7efb2f9746aa2f8cd8d72f86f8c52f4f3ae72f40f00d
  | 7, 11 => 0x3b772aa23b56b80b3b4f2ebc3b41eb9b3b2e2d9b3af7f12a3ac21e373a8e60623a7bb9cc3a6dfa2b3a15bdcf3a04e49639c3ebeb39900e2339886664397f8a9a3976a0a93971f2543969f3d6395d73d2395bc27f39529d453927368d390a1faa39023eba390150a3386169bc3844886a37ed4d1737e1107f37235dc336ee023836e9061036c2c61036b910d836b585e236b3e98136b1bf2b36ae235836a54b323698b3b83696cd453692240d365aa9d43652973f364a8554362ac5c0362166ce36205800361b784d3615600935fff72035eabe003582d5673539ee0d352a87163506e00b34fde58b34fd8f9434ee810e34d99d8934d5f65034d458c734c0a980
  | 7, 12 => 0x41597799413e9ec7413538524128b8584112e01640f555e240ebd22040e4afa340d2088b407c8821406ff8b6406732c94062af3140438986403d35b2403878c840383abf3ffa846c3ff50f153fec9e6d3fd77e7f3fd7371e3fa462ac3f66c3a93f4e59103f4384b93f4290713f3526313f2e5e1d3ec2225c3eb9fe2e3e9706b43e87bd2c3e85e9dd3e8150a83e4b1ee13e16d9033e06d4c33df27d9e3df1af803deb0ca83de22c653dab0aa53da1925e3d965fef3d57ec1e3d536e2e3d45f12b3d459d153d2edc593d0f48203d0b30453c9cdd8f3c763adf3c58ab683c1464d73c0f25153bff9f2c3bf33cf83be0fc763ba5cbe53ba3065a3b8dcaae3b801cbc
  | 7, 13 => 0x47f4ffc147f4248547deb86147d8c0a347518ffe47325cd347227eea470492d146d742a246982691466de167466083eb463433174624709c4611317c45eb763a45ea104045d8022045ca2a994598f8e7458405e8455d472e45553f88454df6fc452fd3f844c5664a44c3d0ab44b8afa144a83e89448f6a414482dbe74461faaf446036eb444e344d4416cac84412fe8643f68e9f43ce907843c3903843b21e8043a7e3b54391f8bf43865724436c9d5f4361a93f434e2aa44345535f4338b6f142e5da05428bfec14289057642608009425f5adc425cbab8424d1e51421ddd7141f71efa41e127b141dca50e41c8b94d41ba6c9041af5a8141add9084173eeaf
  | 7, 14 => 0x4efdf19c4e95a0e14e6690584e663a524e0cadc64e04f6154deb8f024dd2f6ac4d9dd3c94d599d444d029df44cd089404cbfb1264cbf4ce24cafc42b4ca055284c9f76b04c83a5fa4c7a7c9d4c4da15a4c30b8a94c29d6ab4bf060da4be803844be2eb4c4bdc2bbb4bd606374ba183034b8939094b6418664b5b394b4b4903c74b26f3ae4b01ae4b4afbefe14af7ca634aa191504a9105ab4a77870c4a07da004a05114149a519424991c11b4982a83a4974c047496f69e7496638ed495d7fa1494dc8ea494534e1493c1125492d7257491384b7490b66d848f03d5148eba98648dad23848d1af4748a0f85a4889dd0b485aadf0484b38dc48471d164803ee58
  | 7, 15 => 0x5442c47554357bce5428944e5422d80d5410e65d53fe502253e2c52953d69f4a53c2497f53be1ef953b74a9a539ffbf053877f1853874a47537e628e5357a39c534895165340ee3e533f520a533d8a4952cde0da52c8439f52c7798552bede4352b0354c529eb812529265b75283bea75249aa2d52286dc1521cd35f520bfec0520939355205269551bceae6517d032a5169e9d2516870d5516161f95141d9ee51326014512a4ed8510ba27b510786b550d842ac50d1a3e050a69b45509c515d5020cc434fdc9dd44fd735c54fbc7e0b4fb0c0464f95f2914f7a2a664f794c924f52bb704f475a144f3dc68f4f2f8ef04f29e0d14f24f7484f2366ae4f18773d
  | 7, 16 => 0x5a3f1ea55a25d2055a0473665a022caa59fde2ca59d13eaa59c7dc1a59b96e7759b2f5d359a764375991bd9f5991b0c859775ad45973576b5952e094593190ac5908c12d58faeede5890a3895852ae155821f3d6581f7268581c756d580f9c8b580a6fc657fe302e57cfe6d45790f3945783654a57836091577cac4657628f555756bf3657365bbb571ac8f056c6985856b5173b56b3e7e0567f2d78566f9962560b054655eca32755e3890655de241e55cf12405596417f55801ac5556ef3b35566d9d9556324d5555fe04f555b6abc554f9bc4553a35f45506e36754f0ea98549851f054984cb35497707f5482070e54758c555462dc16545d04a7545534be
  | 7, 17 => 0x5f80e1005f696bda5f57bf115f4ccf1d5ef28c9d5ee1b02f5ece017d5ecb3bf25ec6fa7f5e6eae5b5e3ef37e5e253fc65e21f32a5e211ece5e168d085e0501665dfd2e695dfc1d035defb4a25de5ef405ddd22a35ddd122b5dd98a345dd1ec855db06e0b5d9fa41b5d448e255d2a089a5d2251fb5d2039a05cdf973d5cc574705cbea7345ca815a85c911fb65c4423e25c09abb45bf685265bf3cfaa5beec3b25be9bf4c5bd404c65bc1c96e5bc0aead5bb5aa935bac8a5f5b8875b95b72c7095b5bdba75b56835f5b4e31865b4549cd5b33abe55b2f385c5b2601d15b21f82e5b0e71645ae63bb05acaf7bb5ab49b4a5aa9b1995a9e3d925a659f515a55f5c8
  | 7, 18 => 0x66fc9b3866ea559366e9484066dbb401669d7bca669225b26689ded7665c32d2664bf569664343a166411bde6620dbfc6604f7c466028f3c65a3f96a65a1aa9e65a07173659035e7655ad61764e7d4c564cfb056648a74b76458954e640b0b216401096263f9c22763ede77363e67dd563a8c23d637b8abd6351347a630a18df62f3446462ed7c3f62ece91062e9a1cf62d1bbfe626fbeda6252273e6236c44d620cfb8261f1b53461c4ca09610e0eaf610723526105ed176101f15c60f4fd0160ed95f060e16aca60c7496560ad96c660927ba8608021b660755279607454a36036b9166026668c5ff81b615fd8f5d75fd6473d5fd157055f9e2a595f8d5de5
  | 7, 19 => 0x6da50fba6d97da976d61a6ed6cfe579d6cf2dada6cf2899a6cec92016ce583776c8448876c4a3ae16c37439b6c0ef7276bdbbe3f6bc734426b9178b06b72a6146b56c2126b42f1056b34f9f16b181bb96b12ba756b0f69a26b00f63b6af397156acac4746ac05b686a7ae5b86a7398016a714c586a5d6d8d6a5b11cf6a3c36a16a09992e69fe468069fa57be69e628546989a0f66983ba1368f996fa68f7627768da98a768c9207468afb5526884795d6880bd9d687ffb5a685f18586810f87c6809bf0f67f6d03567d199da67d0742167ced44f67cc19c667be211367ba188f679e9220679d2e7c67886c83678286006760805467607f7d674c191667429e44
  | 7, 20 => 0x751052f074ffc07c747cec9a746f14e6744b2fc6743ee0ce74048e9873a2ad457376092573631c91734e1a3373348dae732c3d9a7321822a7318b35072f1848772edbd6672bce2ca72b66a12727e68857265fc27725cb8017241108372395a8871f0a60171c9719671b70596719899b97188028c7187a637716ac3be7154a61b7145a06f713c407e711e87ac70f0696570d40c7e70abd6ca709007b3708c04e0705a60a27059f8ea70509656704013f5703d20ac6febd4686feafa706fb0790f6f8996a36f6c7b246f2750e36f0d31046e93a4626e8a97e06e7d88a06e7d7d3d6e73a3556e6c0d696e6463096e3149cd6e295eb96dee6d9f6dbf22546db19ede
  | 7, 21 => 0x7cd4847c7caee35a7c6316e47c5a822b7c35fc257c2c008d7bfd909a7bf5e21c7bd4fcb57ba893367b92d5907b87862a7b7562417b6994847b6057077b5f54757b4e07a07b3f20127b35e3317b35cfc17af6e92c7ad33f027ad042277ab94d377aac74f27aa2ea437a94adbc7a7d51517a74076c7a665f637a43d35479f6d08479e783ce79e43c8079a807f879976136799058d5798b3f53797f781b790c87ae78bfb35978af36c178975718786cfde4786ac26e78683396784446ff78273e627806fb3477f5cd5477919002776d562d775bb9297713c9a176e5e75976e2be9a768628ac7654765275eb62dc75dd795275d65ac4758df98c7567283f75517b82
  | 7, 22 => 0x8644defa8611d767860495ee85ad787d857a9b808556af4084b54a5f84a63bd98498df1c848f9194847892e48429fe238411c8bc840328a083e2b03383bdb7d78386b1e2831c7f9982c7909582bdd06b82af60f18294510b828dfe7f8269d1828268524c82649a2082483f678246d528823ec0d7823aeeab81ee2d0a8142ead8812d36fe80d89b0680c26a0880b0623380761e008031dae57fefb15a7fe4932b7fca414b7fb9bcc77fabc36e7f9f4dfe7f7740317f36d9a47f34ac6f7f1ebabe7f0d5c5f7eb5b3787eabcc7b7e675c5c7e1cc0b37e0913087dfe23147dc6b32f7dbea5f77dadb6747d6c15fc7d4e079d7d2177ed7d1437bf7d0a8db37cfd474b
  | 7, 23 => 0x8f0e14ce8efb32788e51afca8e4a8ecf8e441ff08e1d882c8e0f87228df3f5888df2c8258deb1aab8de4625f8da15e9c8d8080788d7cb7618d5a122c8d4c72af8d44168d8d31ab898d2b7cd68d2739828c5bedf68c54985a8c492e8e8befe1b18bee0bd78be79df08bd8affb8b7174458b5a150b8b4beb2f8ae40bd28ad60a1f8a88b5ec8a1cea3289fc1541898c180c8973e9a489517772890a3ec588dc4f8288d88a2d8889514788856b3a887a3a628861a8148822531b88100a5d8805ca0187df43fd87b2204c87acb57887a8c8a6873708008706894b86ef078086cc72ee86a6bff68698f62586916997868e9052868ac88b8687d5498653a9c88645f255
  | 7, 24 => 0x9a5d01ff9a5a1d339a552cae9a383f6a99ed0e1c9980fa6c993a6305991a769d98f4315a98d826ea98d1428798a8cb2598968d4c9876011e98203fea97a2a733979656a296dbb83896c5a9eb96c38503969f2afe967dec13963ad88e961fefa295fee26795ee74c195cf48e895738f3a9528967b94fe525c94b41c9b94a1765a94880f3c946084ed941ae84e93c53f1393b4f316938c4e49934059459334d6a19331cd6c932ff20c92cbdb9a92b87b0892869e869248a43491f2f5cb91eef7d391c827d091c014fc919a97cf915194519148ac6d9117501e9113a2ba9110daea90f0952e90e37b619098da1c9063f77e901edd42901abae78f43dacb8f156fc4
  | 7, 25 => 0xa6971700a5efbd1fa5ecd2b1a5c41861a5b63417a596f8baa5800250a5131d6fa4d55030a4d3afe8a49e2640a44f2b4aa3d8617ca3d65963a3120dc9a2e4e408a2d4b0bba2d128c4a2af6169a2ac0e11a296c985a241b000a23591f7a209c314a20951b7a1e27e3aa147638ea13bc272a0801229a0661f52a020cf0ba00494499f44893b9f2dd7079f0120089ebf4db09ebdddda9eaa30019e7e74ea9e7a98829e7342159e5b78069e4b06549e1e2fe69df5cf459dede79d9dbfc3e49d94ea5e9d4c36309d1299bd9cc42ee09c7455d99c6c5b109c542b6c9c1303029c1267809bd8e9f99b7673659b0e5f319b08f7629b02a3d69ad295079a9a9c9d9a71029c
  | 7, 26 => 0xb426bb7db41eef73b4098ec8b383e033b2b65ccfb2ab3aa7b28623cfb2754e97b203ce36b17be717b1714e6bb16d63a3b135f105b134eff2b06b73f1afc067caafb0dd90afa095e0af95b2a8af7d8e39af607fceaf4ca8e9aedc33f9aeb9cc74aeb1f0d4aea20834ae322b3fadc0bf04ad97e07ead977fb2acf9655dacbd1471acadb6c1ac9e83a4ac9d4b7eac91d90aac701123ac65e7a8ac124d99ac007960abd0ec60abb50135aba20c32ab96218aab825a3bab7527d1ab5b74a9ab392a54ab2b35feab1a4f76aa5056b2a9c70475a98b533fa92d2baba8aa1022a8984b13a85bb22fa82e5aaba82d0691a7ce4ed5a73b2015a71f7285a6daaecca6d67604
  | 7, 27 => 0xc48290e4c463f80ac4198dc8c39d3cfbc353f05dc33e8f23c3325963c3246cf4c31dbbbfc313fc70c24e5a2fc1bd966dc17e92afc11c134cc0b3447cc0ad0e6bc01cf1c7bff84702bfee87bcbfeb7082bfc77b96bf92edb9bf4c849dbf127549bed35d5dbe2ad96ebda6d551bd816734bc62989dbc42ac35bba7e2a8bb91ca4bbb77a7e4bb20bbcabb0557aabace1b3bbabe8c3abaae640cbaa2c51ebaa00935ba938564ba1a5619b94cd0e8b9344ae2b89c9b0fb89a4bd5b874fc83b8326cf4b7dc5233b7cc067ab7ae08a2b7a1f54db777c4cfb71e3614b710088cb6c11026b5f12616b5c72fceb5a4d64fb5a3bbd3b54488cab50f4362b4f05d68b44b4698
  | 7, 28 => 0xd654ba97d64c5e49d63069a2d61d082dd600ba5dd5aab7c9d58a40f2d46da0e1d4550fcad43ee6d4d3ceed02d3984e2ad317b4a8d2f57a52d2c617f7d275bea4d26e8c3ad144a0a0d140a754d13329efd130158dd0e5aa67d0d19668d045cd86d0100f4bcfed7128cfd9e847cf007eb0ce85770ace428ef9ce143b7dcdd53e1bcdd1fc9ccdb5eb8acd6bcaf0cd679067cd3d5fe9ccf20270ccb0237dcc9ce5a2cc88d239cc478247cbedf5bbcb64243aca679aaaca2017aec9dbe0cfc91bed65c909674cc8425451c7bf2e41c74f970ac74dacedc72e71cbc6f4f36dc6582877c5e9779bc57678aac5679cd5c56630fac55a2346c5464492c537b917c5049210
  | 7, 29 => 0xf22a66b7f0af8180f09c7637ed9e5d65ed4a3ecaecfb6a2aeceadfc1ec268c47ec18f9fbebf694d3eb8a2c20ea86bbdde96eb876e95de944e87bdcd7e824142ae7f9ecdfe7e61875e7bf7392e692b248e668c321e603d098e58bbf71e4d7559fe4ae3a4ae3d9d697e3d48edae32ee5ede323df01e2f11c14e2e37376e2a5312be19bcdc4e1923675e13c0a65df6f9a27deea97d0de6cf44bdd34b1b8dc185a64db6cb036db57c61adb2d59dedb234179daa84752da357379d9fa87a1d9ec8cf9d98c9dbad95f6dddd8b84927d8b3a6c1d823e535d7992954d786c149d78591e4d747250bd723b091d71006a7d6f70c71d6e6c563d6cee20ad66adc9dd66a4724
  | 7, 30 => 0xffdf9f6afe724f09fde618fefd3aee6dfd1521c2fcc3a50afc5978d2fafeb6b5f84907b6f7a652a3f72cb833f70633a4f6ab67caf55246cef4a87c20f4328f65f417d57ff3667e36
  | 8, 0 => 0xa7c280e0a7b81a90a79ceff0a7084620a6e173a0a4627ff0a39349c0a332f510a2c15650a1fa6d60a1983df09de22d109d68ccf09c00ece09b19a350959750709362f25090539cd08f35af2089092cb085d45d50833f08108132e7707db97c807c4f17b078c230207778738074f616d074f5184072f7f9a06f85203069910f8068a02260630f1ee0611f02b05dedabf0542e9eb04d9263804c06354048b09aa04782a160449746d03c5ab7203b7b653039fa6b50335e21d030b9f2e02c61e3b02b2e7c002aad2c5029f3d0302364b0c02211b0c0207384501dbcf08012c952501203cb5011ae94c00ddf2a300cfb35b0028e6e600274461002734cd000825aa
  | 8, 1 => 0x143b447a13f1825713e03d4013d5d67113b9b2991398ef5013741cbf13525e141344524f133beb4813172ba71306919e12dcf80212afea60127e084312125046120d0f3e120700081203cd3d12034bf411f56dd811f2fca411aa665d11a74fbc1134d98b1133706110fb98ac10cf47f7100ddd37100673930fd78a7a0fccaf800fc3b1df0f597a970f5790440f3fa5900f3ad1d20f2555520f0eb80d0ebf39420ebc67fb0e5a47ce0e0815b50dc84fe20dadfa5a0d7d6c860d3268a60cf90b1c0ce9471e0c96cc030c7be21b0c773f860c61d3620c5d09e50c51f0e90c3965cf0c0d30c80bfe0a830b0609310adca4e30abeb7b10ab35a530aa809520a944c7d
  | 8, 2 => 0x23d4433c23c8f7f1239cfdf3237cdf7523511c7e22cbe4a5227957f72276c6452272cfa3224ab5592192b39b211ed87820e76f1520d44a15207f55312073dbac1f7a0c981f6c42e51f598dcd1f521a9e1f233dd11f1de2f31ec5cdd51e6c691a1e57e5a11dedaf2f1d6cc1251d48f2521d29cf891cf51ab41cca14431cb620801c4f9d401c4397801c429a3b1bfa5e071b7a5e6c1b5837d81afe2ed51acd78dd1ac0a6871ab270b81a8a871e1a69146e1a468bb51a0a904719d9378519cec22119adf713194af0fa19056fde18f6971718d249fc182316f117e236e617d0b1b8179e92531795e897168f19c1164f3e2816410bfc15ecdf7b15c9f8f41526407d
  | 8, 3 => 0x2f2a78582ecb0af82eaf12402e8161812e5ad0f42e4d59812e1d54c32de250752dc2dfc42d9c2f0a2d964cd22d8fa4172d85324f2d616a342d5db3a82d194d4a2c54b4db2c1b908a2c07c3d52b7606152b745f432b6edaf12b61d0852b1fd4852adb030f2a92cbe42a4383fa2a2fc9032a23fcd82a134ad92a03bd0c29cf964b29c1469029bd37e2299e18fb2946da27292cd5a028e43b1e28d33cda28c93b4a28c7ba93283e128927b71d74279ef9052788a41f27700177273c54d626e82b0126bb1858264ef7d726404a90263c19f42629e4ba2617efd52603f20d25c7729b25b8ea7e258b089325050bbd24bbdf5924582c842417f12f2406283b23d66c01
  | 8, 4 => 0x3c82caf53c1a0eb13bef7fd43b7a38d33b772aa23ac240543ab903833a5d6d8d3a4adc8f39b588833969f3d63958a0f3394f079338e1339038b5980338334b8d378e462f37599ab23758d8c136b8da2f36703f89362d840b360eea82360b263135d682b235a63ddb357b37053539ee0d351f28e735099d5034fd8f9434ee810e34b61b21342fa7293415ef49340a2dc333af252d3320e7c3330fd5ca32f7a62632ebe77732d3b4783281b02f32624d2e326090e23242a89b321af59831f62cad31e4c1ee31cf51d531caa44b316461b03157935130f8a76830f503c130ef0df930dfb2f830a3dd9430672346304d10ac30290db42fd2b83c2fa0f73f2f407caf
  | 8, 5 => 0x48ecdfec4881287348729a87485d335648262bfc47fa03ff47aa8650479eb2bf475dbbe84747e7a84732c7a147311ff74729fcca4719203d467d24f346710d20465f8381462e36a145f2116545c4a49d455d472e4553225e44fac76444a1f912446905d643a7e3b5431145a443007ac4428905764273a13c426ce242423154884210a9cf41dca50e41bedf3841a5e610416b83fa40fbaa5140656172404f1c0b404bf1993fb6052e3f96d4a93f6bf1183f3c68383f2f8ff33f236fb03f22939f3f2081f13ebff62d3ea9d6383e8e344a3e70b6583e26646d3e050c1e3dd5d1c13d79f0be3d4653de3d421e443d156d413cecc7523ceb48163cd658e83c9cdd8f
  | 8, 6 => 0x59e10fc759d44cdb598a107858d9d41758afec95583fe4dd57fe302e5783654a57071c3856f6dacc56cab36256bc14ea5682191155ce8c7e55ca6f1f55802c5955432b3055229a35551c322b54faa4b65497707f548865cf547a381d53a138d552f4ce4052d9dbb3529774c25288adbf52877815526dcb4f5259d3f6520cb61851e8ca4851b693ab5184b15050a4bc875024b8534fd860234f47666b4f3dc68f4f23b3f54f18773d4ef8d9b44eca5aec4ea4dd984d8b8bdc4d654bd94d625a1e4d54562f4d4d1ae64d1f0d0a4d0926484c976bcf4c197ce34beff0934b8bd0864b68370a4a46c8134a3e12424a13c5714982a83a4974c047493fdda9490f85aa
  | 8, 7 => 0x65a07173659bd6d4658d4dec6589e6d0657e3cb1655ad617653f8376650d0185648b31c7640b0b2163edca6b63e0daa3637cf86f632cf89862ece91062e4a82462df2e226256236e623d59bb61ea5a3f61c4ca0961aab76f6182ff09615fcb716151ec746123ef47610435b360de9ed75ffebdc45fd157055f0070025ee1b02f5ed814615ecd2f0b5ec4e5225e76f40d5e48a0085e46c38d5e10b92b5dfdfb1f5df314645dd1ec855d7a95f95d2251fb5cd9d4965ccd19515c99a7b05c83f2055c6d87de5c5a729c5c4f4d0e5c19f3645c09abb45c0969285be9bf4c5b9c324c5b642e405b4e31865b4549cd5b03cc9f5abc8ed05ab1743c5a659f515a07587a
  | 8, 8 => 0x7470eef1744b2fc67433b9e77432ac4a74202eff73effae773d8428572f0848b72de8bd97265fc27724be98d723112c2712eded37124643070c409cc709f29e0709007b36ffb47d66fe72bac6fe334a96fc605806f18262b6efb5b9c6e9f6f316e6463096deb298d6ddf9bf86ddf391b6db8b9526db13d6a6d9049156c9dac1a6c6fb5386be756ea6bdfc9916bc50eb06aad1ab56aa615616a865dcd69dfb63469a020e96990f250698745fb696c7d4d6905f1de686b79bd6865a0126820446d6810f87c67fd978d67f6d03567d1ec9567c38335679d2e7c6718f764670c27f966fc9b3866a83bea66a00faf66963696668492776633c4bb65a9e55465a3f96a
  | 8, 9 => 0x848e733984833e2e847427a68429fe2383f51b858379858d82bdd06b8269d1828245fc6c823aeeab81825f168166b81280f8674380bf2f2980761e00805cdfa1800163fe7fdacc907f3218677f07cb617eb1fcf27e66cd0b7e439ce07e29b6107e22d36f7cd1c3137caee35a7c64df8a7c5139427c35fc257bf5a68f7be7163e7be06ce07b71e4607b6994847b4f81ea7a915ed17a7d51517a74076c7a72d5957a4a86af79e4cdcf799058d5796de2c779413ee2790c87ae78684b4e781bbe88781b5a2d7806fb347761408c775fe21d7703944876f5200b76ce827376c6f065769239d875a33844757c98e9757993917546e97a7506df3b75001a6b749a9120
  | 8, 10 => 0x99f3538199d191d899a889eb9980045f99563c299953801d98a02c33988a940b980b9786971b78fa971b0b0c9676bde9961097e395beaa369575775e94964da3943c37c0942285489403e07a93ef512a93b4f316936e5d7d92e0a5cc92b87b0892b76c1d925f47ca924c0e4492251e76922391349176e311913294779117501e90f3b9b090bdf75290bb5efa904481bd8f532f108f07ff298ebfc4d98e51afca8d7d2b808d6ad0bf8d6196138cf9d90f8cf5db518c39ef2c8bf9ac1f8bf8ef468bd8affb8aebb8cd8ad60a1f89e55ab8897f98c88900296988da37c688895147887fc317887d9a7e87eccaff86b12f5d8679d8ee85e9baae85618e7785096e75
  | 8, 11 => 0xbb314856ba84f501ba0d321fb94a71c2b9344ae2b917cd8fb91526ddb8d96746b893fc46b7f3667ab777c4cfb54ee1f2b5416367b38bd90ab36f1e86b3491b5db3294770b2eae545b2840b19b1b9b89cafb0dd90af18598aad3efc7bac905a35ac040c56ac03c689aba938e9aba72f48ab8343f3ab623f55aaf8f363aa913bfaaa8f5ebaa9dcb0daa997de53a9167427a87d0737a854886da7d6ccb2a7b45779a69ea38aa6132c8fa5b90342a5979a20a5131d6fa503ab16a4c972f6a3bc95ada2ac0e11a11191f4a0cdf1f59fdffdca9f796eda9ea809f79e937c8b9e7342159e3da5289d9b0b2d9d88b8ae9d74f3089b2729919af4a6149ac5a49b9a412a46
  | 8, 12 => 0xdeea97d0ded08536ddcd7784dd4e61d9db9cc1d4da357379d980a4dad8a058a1d886ad6cd85ec19bd64c5e49d6069045d5785759d54d50f2d4a765cad4950c5cd4289873d4029aa7d3261dd9d2ef6187d292fa8ed1bae1c4d0a04b2ccf7e006acf2bfc21cf1e1ca8cd8669b3cd75390ecd3d5fe9cb64243acb0bf4d2caff024acacc134fcaada87dca6f605dc9c2ec3ac7bf2e41c771ec86c749d4ecc6ff1725c665ab70c57678aac4c3a943c439c78cc401c7bcc3951c46c33e8f23c31a71ffc2f82f95c28895cfc23db30dc1c961a3c1a17268c174ce48c1666d39c0b1d38bc05ae385bf92edb9be3cff8dbceb6dddbca76cc7bc493651bbec2fc5bb73ec4e
  | 8, 13 => 0xfe724f09fde618fefbb07c3ff76ac41ff4ea3e47f4c26ffbf4a87c20f3e99500f2721ab8f16dda4defced22eef463ff4ed235708e90c618ae6c9add1e5439b84e4ee52bee48b24f7e3e7eb29e3db6be9e39c45fae2699555e1b418c1e02ff8c6dff6d8e6df995cf2df752a01
  | 9, 0 => 0xfbb07c3ff4ea3e47ddcd7784d54d50f2d292fa8ecd3d5fe9c439c78cc2f82f95b777c4cfac905a35a11191f49222e770904481bd85e9baae823aeeab7be7163e7b9511f56aa6156163e0daa35c4f4d0e5c19f364586cdc5d4d8b8bdc475dbbe83f2081f13dd5d1c13d421e4431caa44b2eaf12402a92cbe4227957f71acd78dd19d9378515d5932113753dcd120d0f3e11f2fca40ebf39420c51f0e90a79ceff0542e9eb
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffff0000ffff0000ffff0000ffff0000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0faaa0000f0000000f0000000f0000000cc00cc0000000000cc00cc0000000000ffffffffffffffff0000000000000000f0f00000f0f00000f0f00000f0f00000eeaacc0000000000cc00cc0000000000ff00ff00ff00ff000000000000000000
  | 0, 1 => 0xfaaa0000f0000000faaa0000f0000000faaafaaaf000f000f000f000f000f000f000f000f000f000f000f000f000f000ffffffff00000000ffffffff00000000eeaacc00eeaacc00cc00cc00cc00cc00f0000000f0000000f0000000f0000000eeaacc0000000000eeaacc0000000000cccccccccccccccccccccccccccccccc
  | 0, 2 => 0x33ff33ffffffffff33ff33ffffffffffaaaaaaaa000000000000000000000000cccccccc00000000cccccccc000000000f0fffff0f0fffff0f0fffff0f0fffffeeaaeeaacc00cc00eeaaeeaacc00cc00aaaa000000000000aaaa000000000000ff00ff00ff00ff00ff00ff00ff00ff00ff00ff0000000000ff00ff0000000000
  | 0, 3 => 0xcccccccc00000000cc00cc0000000000aaaaaaaa00000000aa00aa0000000000ff000000ff000000ff000000ff000000ffaa0000ff000000ffaa0000ff000000eeaaeeaa00000000eeaaeeaa00000000cc00cc00cc00cc00cc00cc00cc00cc00aaaaa0a000000000aaaaa0a000000000aaaaaaaa00000000aaaaaaaa00000000
  | 0, 4 => 0xffaaff0000000000ffaaff0000000000aaaa8800aaaa8800aaaa8800aaaa8800f0f00000f0f00000f0f0000000000000aaaa0000aaaa0000aaaa0000aaaa0000ffffffff000000000000000000000000ffffff00ffffff000000000000000000faaa0000faaa0000faaa0000faaa00000fff0fff0fff0fff0fff0fff0fff0fff
  | 0, 5 => 0x55555555ffffffff55555555fffffffff0f00000f0000000f0f00000f0000000aaaa0000aa000000aaaa0000aa0000000000000000000000ffffffffffffffffff00ff00ff00ff00ff000000ff000000ffff0000ffff00000000000000000000ffff0000ffff0000ffff000000000000aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
  | 0, 6 => 0xcc00cc00cc00cc00cc000000cc000000ffff000000000000ffff000000000000f000f000f0000000f000f000f0000000cc00cc00cc000000cc00cc00cc000000aaaaaaaa88008800aaaaaaaa88008800eeaa0000eeaa0000eeaa0000eeaa000033ff33ff33ff33ff33ff33ff33ff33fff0a0f0a0f000f000f0a0f0a0f000f000
  | 0, 7 => 0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0a000a000a000a000a000a000a000a000cccc000000000000cccc000000000000ffffccccffff00000000000000000000aaaa0000000000000000000000000000fc00fc00f000f000fc00fc00f000f000c0c0c0c000000000c0c0c0c00000000000000000ffffffff00000000ffffffff
  | 0, 8 => 0xfaaa0000faaa0000f0000000f0000000eeaacc00eeaacc00eeaacc00eeaacc00aaaa0000aaaa0000aaaa000000000000f000f000f000f000f0000000f0000000ffaaffaaff00ff00000000000000000000ff00ff00ff00ff00ff00ff00ff00fffeaafeaa00000000feaafeaa00000000fc00fc00fc00fc00fc00fc00fc00fc00
  | 0, 9 => 0xf000a000f000a000f000a000f000a000fafa0000f0f00000f0f00000f0f0000011551155ffffffff11551155ffffffffcccccccc00000000c0c0c0c000000000aaaaaaaa00000000a0a0a0a000000000f0f0f0f0f0f0f0f00000000000000000feaafeaafeaafeaa0000000000000000faaafaaaf000f000faaafaaaf000f000
  | 0, 10 => 0xf0c00000f0c00000f0c00000f0c00000ffff0000f0000000ffff0000f0000000fffffffff000f0000000000000000000ccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0cc000000cc000000cc000000cc000000ffffcc00ffffcc000000000000000000feaa0000feaa0000feaa0000feaa0000ffffffffffff00000000000000000000
  | 0, 11 => 0xffff0000ffff0000cc000000cc000000cc00cc00cc00cc000000000000000000fc00fc00f000f000f000f000f000f000f0c0f0c0f000f000f0c0f0c0f000f000eeaaeeaa00000000cc00cc0000000000ffff0000ffff0000cccc000000000000cccccccc000000000000000000000000ffffffff00000000ff00ff0000000000
  | 0, 12 => 0xff00ff00ff00ff00ff00ff0000000000ff00ff00ff000000ff00ff00ff000000aaaaaaaa80808080aaaaaaaa80808080f0f0f0f0f0f00000f0f0f0f0f0f00000ffff0000ff000000ffff0000ff0000003333333333333333333333333333333300000000ffffffffffffffffffffffff5555ffffffffffff5555ffffffffffff
  | 0, 13 => 0xffffffff00000000f0f0000000000000f0f00000f0f000000000000000000000aaaa0000aaaaaaaaaaaa0000aaaaaaaafffffffff000f000fffffffff000f000ff00ff00f000f000ff00ff00f000f000f0f0f0f000000000f0f0f0f000000000ffff0000ffff0000ff000000ff000000aaaaaaaaaaaaaaaa0000000000000000
  | 0, 14 => 0xffff0000ffff0000ffff0000ffffeeeeeeee00000000eeeeeeee00000000ccccccccc0c0c0c0ccccccccc0c0c0c0cccccccccccccccccccccccc00000000f0f0f0f0f0f0f0f0f0f00000f0f0000055555555555555555555555555555555ffff0000f0f00000ffff0000f0f00000cc33cc33cc33cc33cc33cc33cc33cc33
  | 0, 15 => 0x33333333cccccccc33333333ccccccccccc0cc00ccc0cc00ccc0cc00ccc0cc00f0f0f0f0f0f0f0f0f0f0f0f000000000ccc0ccc000000000ccc0ccc000000000aaaa000088880000aaaa000088880000ffffffffff00ff000000000000000000ffff0000ffff0000f0000000f0000000f000f0f0f000f0f0f000f0f0f000f0f0
  | 1, 0 => 0xf0f0f0f0f0f0f0f0f0f000000000000000000000ffffffff0000fffffffffffffffffffff0f0f0f00000000000000000ffffff0000000000ffffff0000000000cccccc0000000000cccccc00000000000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0ff0f0f0f0f0f0f0f0f000f000f000f000aaaaaaaaaaaaaaaaaa00aa00aa00aa00
  | 1, 1 => 0xffff0000ffff0000c0c00000c0c00000cccccccccccccccc0000000000000000eeaaeeaaeeaaeeaacc00cc00cc00cc00000000ffffffffff000000ffffffffffaaaa0000aaaa0000ffffffffffffffffaaaaaaaaa0a0a0a0aaaaaaaaa0a0a0a0f0f0c0c0f0f00000f0f0c0c0f0f00000fc00cc00fc00cc00cc00cc00cc00cc00
  | 1, 2 => 0xcccccccc88888888cccccccc88888888ffffffff00000000f0f0f0f000000000ff00ff00ff00ff00f000f000f000f00055555555777777775555555577777777ffffffff00000000cccccccc00000000eeaaeeaaeeaaeeaaeeaaeeaaeeaaeeaa00ff00ffffffffff00ff00ffffffffffcc00cc0088008800cc00cc0088008800
  | 1, 3 => 0xaaaaaaaaaaaaaaaa8888888888888888ff00cc00ff000000ff00cc00ff00000000ff00ff00ff00ffffffffffffffffffaaaaa0a0aaaaa0a0aaaaa0a0aaaaa0a0ffaa0000ffaa0000ffaa0000ffaa0000ee00ee00ee00ee00ee00ee00ee00ee00ffffffff00000000ffff000000000000cccccccc00000000cccc000000000000
  | 1, 4 => 0xffffcccc00000000ffffcccc00000000ff00cc00ff00cc00ff00cc00ff00cc00cccc0000cccc0000cccc0000cccc0000fcfcfcfcf0f0f0f0fcfcfcfcf0f0f0f0ccccccccccccccccc0c00000c0c00000f0f0f0f0f0f0f0f0c0c0c0c000000000aaaa0000ffff0000aaaa0000ffff0000ffff0000ffff0000cccc0000cccc0000
  | 1, 5 => 0x88888888888888888888888888888888ffaaffaaff00ff00ffaaffaaff00ff00aaaaaa00aaaaaa00aaaaaa00aaaaaa00ff00ff00ff00ff00aa00aa00aa00aa00aaaaa0a0a0a0a0a0aaaaa0a0a0a0a0a00ff00ff00ff00ff00ff00ff00ff00ff033333333ffffffff33333333ffffffffff00ff00f000f000ff00ff0000000000
  | 1, 6 => 0xff00ff0000ff00ffff00ff0000ff00ffffaaffaaffaaffaa0000000000000000ffffcc0000000000ffffcc0000000000cccccccccccccccccccc0000cccc0000ffff0000ff000000ff000000ff000000ffffccccffffcccc0000000000000000aaaa0000aaaa00000000000000000000f0f0f0f0f000f000f0f0f0f0f000f000
  | 1, 7 => 0xf000c000f000c000f000c000f000c00005550555055505550555055505550555ffffffffffffffffff00ff00ff00ff00ccccccccccccccccc0c0c0c0c0c0c0c0ffff0000f0f00000ffff000000000000ffffff00ffff00000000000000000000aaaaaaaa00000000aaaa000000000000ffaaff00ffaaff000000000000000000
  | 1, 8 => 0xcc00cc00ff00ff00cc00cc00ff00ff00aaaaaaaaaaaaaaaa8800880088008800ccc0ccc0c0c0c0c0ccc0ccc0c0c0c0c0f0f0a0a0f0f0a0a0f0f0a0a0f0f0a0a0aaaaaaaaaaaaaaaaaaaaaaaa00000000aaaaaaaaaaaaaaaaaaaa0000aaaa0000cccccccccccc0000cccccccccccc0000ffff0000ffff0000f0f00000f0f00000
  | 1, 9 => 0xccffccff00ff00ffccffccff00ff00ffaaaaaaaaaa00aa00aaaaaaaaaa00aa0000000000ffffffff0f0f0f0ffffffffffafa0000fafa0000fafa0000fafa0000a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a03333ffff3333ffff3333ffff3333ffffccc0ccc0ccc0ccc0cc00cc00cc00cc00f080f080f080f080f080f080f080f080
  | 1, 10 => 0x5555ffff5555ffff5555ffff5555ffffff00ff00ff00ff00cc00cc00cc00cc00a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5cc00cc00ffffffffcc00cc00ffffffffcccccc00cccccc00cccccc00cccccc00f000f000f000f000c000c000c000c000faaafaaafaaafaaafaaafaaafaaafaaaf000f000f000f000f000f00000000000
  | 1, 11 => 0xcccccccc00cc00cccccccccc00cc00cccc88cc00cc88cc00cc88cc00cc88cc00ff00ff00ff00ff00cc00cc0000000000aaaa0000aaaa00008888000088880000f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c0aaaa8888aaaa8888aaaa8888aaaa8888f000f000f000f000f0f0f0f0f0f0f0f03333cccc3333cccc3333cccc3333cccc
  | 1, 12 => 0xf0f00000f0f00000c0c00000c0c00000f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0aaaa0000aaaa0000aaaaaaaaaaaaaaaaffffffffaaaaaaaaffffffffaaaaaaaaffffffffffffffffffffffff00000000f0f0a0a0f0f00000f0f0a0a0f0f00000aa55aa55aa55aa55aa55aa55aa55aa55cc00cc00cc00cc00cc00cc0000000000
  | 1, 13 => 0xaaaaaaaaaa00aa000000000000000000ffccffccffccffccffccffccffccffccaaaaaaaaaaaaaaaaa000a000a000a000ffff0000ffff00000000ffff0000ffffaaaa0000aaaa0000a0a00000a0a00000f000f00000000000f000f00000000000fc00cc00fc00cc00fc00cc00fc00cc00c0c00000c0c00000c0c00000c0c00000
  | 1, 14 => 0xfaaafaaaaaaaaaaafaaafaaaaaaaaaaacccccccccc00cc00cccccccccc00cc00aaaaaaaaa000a000aaaaaaaaa000a000ff00ff00ff00ff00f0000000f0000000ffffffffccccccccffffffffccccccccaaaaa000aaaaa000aaaaa000aaaaa00033333333777777773333333377777777f0f0f000f0f0f000f0f0f000f0f0f000
  | 1, 15 => 0xcccccccccccccccccc00cc00cc00cc00ffffffffffffffffcccccccc00000000f0ff00fff0ff00fff0ff00fff0ff00ffcc00cc00cccccccccc00cc00ccccccccfc00fc00fc00fc00cc00cc00cc00cc00aaaaaaaa88888888aaaaaaaa88888888aaaa0000aaaa0000ffff0000ffff00000f0f00000f0f00000f0f00000f0f0000
  | 2, 0 => 0xf0f0000000000000f0f0000000000000fffffffff0f000000000000000000000aaaaffff0000ffffaaaaffff0000ffffffff0000cccc0000ffff0000cccc0000ccffccff00000000ccffccff00000000ffffff0000000000ffff000000000000cc88cc88cc88cc88cc00cc00cc00cc00aaaaaaaa00000000aaaaaaaaaaaaaaaa
  | 2, 1 => 0x33003300330033003300330033003300ffffffffff00ff00ffffffffff00ff00ffffffffff000000000000000000000055555555ffffffffffffffffffffffffeeaaeeaaeeaaeeaa000000000000000000ff00ff00ff00ffff00ff00ff00ff00f0f0f0f00f0f0f0ff0f0f0f00f0f0f0f3333333333333333ffffffffffffffff
  | 2, 2 => 0xff00aa00ff00aa00ff00aa00ff00aa00f0f00000f0f00000f0000000f000000022aa22aa22aa22aa22aa22aa22aa22aacc88cc88cc88cc88cc88cc88cc88cc88cccccccccccc0000cccc0000cccc0000faaafaaa00000000faaafaaa00000000ffff0000ffff0000ff000000000000003f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f
  | 2, 3 => 0xff00ff00ff00ff00ff00000000000000f0f0f0f0f0f0f0f0f000f00000000000cc88cc8800000000cc88cc8800000000ffaaffaa00000000ffaaffaa00000000aa00aa00aa00aa00aa00aa00aa00aa005555000055550000555500005555000000000000ffffffffffffffff00000000feaafeaafeaafeaafeaafeaafeaafeaa
  | 2, 4 => 0xaaaaffff00000000aaaaffff00000000fafafafaf0f0f0f0f0f0f0f0f0f0f0f00f3f0f3f0f3f0f3f0f3f0f3f0f3f0f3ffff0fff0fff0fff0fff0fff0fff0fff0aaaaaaaa55555555aaaaaaaa55555555ffffffff00000000cc00cc000000000011111111ffffffff11111111ffffffffff00ff00ff000000ff00ff0000000000
  | 2, 5 => 0xaaaaaaaaaaaaaaaaa0a0a0a0a0a0a0a0aaaaa0a0aaaaa0a0a0a0a0a0a0a0a0a00000ffffffffffff0000ffffffffffff0000ffff0000ffff00ffffff00ffffffaaaaaaaa88880000aaaaaaaa88880000cccccc00cccccc00cccc0000cccc0000cc88cc8888888888cc88cc8888888888ffffffffffffffffaaaaaaaaaaaaaaaa
  | 2, 6 => 0xff000000ffffffffffffffffffffffff0000000000ff00ff00000000000000ffffffff00000000ffffffff0000faaaf000faaaf000faaaf000faaaf0005555555555555555ffffffffffffffffaaaaaaaaaaaaaaaaffffffffffffffffaaaaaa0000000000aaaaaa00000000000000333300003333ffffffffffffffff
  | 2, 7 => 0xeeeecccc00000000eeeecccc00000000aaaa8888aaaa88880000000000000000ff00ff00ff00ff00f000f00000000000f0ff0000f0ff0000f0ff0000f0ff0000ccccccccffffffffccccccccfffffffffff0fff0fff0fff00000000000000000aaaaaaaa00000000ffffffff00000000ffffffff00000000ff00000000000000
  | 2, 8 => 0xf000f000f000f0000000000000000000ffff0000ffff0000f0f0000000000000fff0ff00fff0ff00fff0ff00fff0ff00555555555555555500000000000000005555ffff5555ffff0000000000000000f0f0f0f0f0f0f0f0c0c0c0c0c0c0c0c0aaaa888800000000aaaa888800000000dd55dd55dd55dd55dd55dd55dd55dd55
  | 2, 9 => 0xf0f00f0ff0f00f0ff0f00f0ff0f00f0fffff00000000ffffffff00000000ffffffffffffffff0000ffffffffffff0000aaaaaaaaaaaa00000000000000000000eeaaeeaaaaaaaaaaeeaaeeaaaaaaaaaaaaaaaaaaaaaaaaaa5555555555555555fffffffff0f00000fffffffff0f00000fffffffffffffffff000f000f000f000
  | 2, 10 => 0xaaaaaaaaaaaa0000aaaaaaaaaaaa0000f0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c00555ffff0555ffff0555ffff0555fffffaaaaaaafaaaaaaafaaaaaaafaaaaaaaaaaaaaaaffffffffaaaaaaaaffffffff3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3caaaaaaaa00000000fffffffffffffffff0fff0fff0fff0fff0fff0fff0fff0ff
  | 2, 11 => 0xffaa0000ffaa0000ff000000ff00000033ff33ff0000000033ff33ff0000000000ffffff00ffffff00ffffff00ffffffccc0ccc0cc00cc00ccc0ccc0cc00cc00eeaaeeaaeeaaeeaaaaaaaaaaaaaaaaaa00ff00ff00ff00ff00ff00ffffffffffffff0000000000000000000000000000ff00ff00f0000000ff00ff00f0000000
  | 2, 12 => 0xeaaaeaaaeaaaeaaaeaaaeaaaeaaaeaaa0f0f0f0f0f0f0f0ff0f0f0f0f0f0f0f0cccccccccccccccc3333333333333333c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3fff0fff000000000fff0fff000000000aaaaa0a0aaaaa0a0aaaa0000aaaa0000f0c0f0c0f0c0f0c0c0c0c0c0c0c0c0c0f0a00000f0a00000f0a00000f0a00000
  | 2, 13 => 0xaaaaa0a0aaaaa0a00000000000000000fffffffffffffffff0f0f0f0f0f0f0f00f0f0f0f0f0f0f0f0f0f0f0fffffffffaaaa0000aaaa0000aa000000aa000000000000000000ffffffffffffffffffff55550000ffff000055550000ffff0000ff00ff00ff00ff0000ff00ff00ff00ff33003300ff00ff0033003300ff00ff00
  | 2, 14 => 0xffffffff00000000f000f00000000000fffff000fffff000fffff000fffff000fcfcfcfcfcfcfcfc000000000000000000ff00ff00ffffff00ff00ff00ffffff03ff03ff03ff03ff03ff03ff03ff03ffffffff00ff00ff000000000000000000fcfcccccfcfccccccccccccccccccccc00ffff0000ffff0000ffff0000ffff00
  | 2, 15 => 0xcccccccccccc8888cccccccccccc8888cccccccccccccccccccccc00cccccc00ffff00ffffff00ffffff00ffffff00ff00ff000000ff000000ff000000ff0000f0f0fffff0f0fffff0f0fffff0f0ffffaaaaffffaaaaffffaaaaffffaaaaffffffffffffffffffffcc00cc00cc00cc00c000c000c000c000c000c000c000c000
  | 3, 0 => 0xfffff0f0fffff0f0fffff0f0fffff0f00f000f000f000f000f000f000f000f00ff00cc00ff00cc00cc00cc00cc00cc00333333333333333333ff33ff33ff33ffccffccffccffccffccffccffccffccffaaaaeeeeaaaaeeeeaaaaeeeeaaaaeeeeffffcc00ffffcc00ffffcc00ffffcc00cccccccccccccccccccc000000000000
  | 3, 1 => 0xffffff00ff00ff00ffffff00ff00ff0033333333000000003333333300000000fffffffff0f0f0f0fffffffff0f0f0f0ffffffff00000000ffffffff0000ffffccc8ccc8ccc8ccc8ccc8ccc8ccc8ccc8ffffffaaffffffaa00000000000000000f0f0f0f0f0fffff0f0f0f0f0f0fffffffaaffaaaaaaaaaaffaaffaaaaaaaaaa
  | 3, 2 => 0xaaaaaaaaffaaffaaaaaaaaaaffaaffaa33333333333300003333333333330000f0f0f0f0f0f0f000f0f0f0f0f0f0f000eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeffffffffffffffffffff0000ffff0000aaaaaaaaafafafafaaaaaaaaafafafafffaaffaaffaaffaaaaaaaaaaaaaaaaaaffaaff00ffaaff00ffaaff00ffaaff00
  | 3, 3 => 0xffffffffff00ff00ff00ff00ff00ff00cc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0cccccccccffffccccccccccccffffccccff00ff00ff000000ff000000ff000000ccccccccccccccccccccccccffffffffaaaaffffaaaaffff0000ffff0000ffffcccccccccccccccccc000000cc000000ffaaffaaffaaffaaffaaffaaffaaffaa
  | 3, 4 => 0xf0f0fff0f0f0fff0f0f0fff0f0f0fff00000ffff0000ffffffffffffffffffffcccccccceeeeeeeecccccccceeeeeeeeff00ff00aa00aa00ff00ff00aa00aa00ffff0f0fffff0f0fffff0f0fffff0f0f0f0f0f0f0f0f0f0ffffffffffffffffff0f0f5f5f0f0f5f5f0f0f5f5f0f0f5f5ffffff00ffffff00ffffff00ffffff00
  | 3, 5 => 0x333333333333333333333333fffffffffafa0000f0f00000fafa0000f0f00000f0f0fffff0f0fffff0f0f0f0f0f0f0f0ffffffffffffffff000000000000ffffeeaaaaaaeeaaaaaaeeaaaaaaeeaaaaaaf0c0c0c0f0c0c0c0f0c0c0c0f0c0c0c0ff00cc00ff00cc00ff000000ff000000aaaaaaaa0a0a0a0aaaaaaaaa0a0a0a0a
  | 3, 6 => 0xffccffcc00000000ffccffcc0000000000f000f000f000f000f000f000f000f0bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb22222222222222222222222222222222f0f0f000f000f000f0f0f000f000f00000000000aaaaaaaa00000000aaaaaaaafcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcf0f0f0f0f0f0f0f0f0f0a0a0f0f0a0a0
  | 3, 7 => 0xffffffffffffffffccccccccccccccccfefefefe00000000fefefefe00000000cccccccccccccccccccc8888cccc8888fcf0fcf0fcf0fcf0fcf0fcf0fcf0fcf0ccccffffccccffffccccffffccccffff0000cccc0000cccc0000cccc0000cccc00ff00ff00ff00ff00ffffff00ffffff0f0f0f0f0f0f0f0f0f0f0f0f00000000
  | 3, 8 => 0xcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcf0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0f0f0f0f0f0f0f0f3f3f3f3f3f3f3f3fffffaaaaffffaaaaffffaaaaffffaaaaf0f0f0f0f0f0f0f0f0f0f0f0f0f00000ffffffffffffffffffff000000000000ffffffcc00000000ffffffcc000000000f00ff000f00ff000f00ff000f00ff00
  | 3, 9 => 0x555555550000000055555555000000000000000000000000fffffffff0f0f0f033333333333333333333ffff3333ffffffff0000ffff00ffffff0000ffff00ffffaaffaaffaaffaaff00ff00ff00ff00ffffccccffffccccffff0000ffff0000fffffffffffff0f00000000000000000ffff0505ffff0505ffff0505ffff0505
  | 3, 10 => 0xeeeeeeeeaaaaaaaaeeeeeeeeaaaaaaaaccfcccfcccfcccfcccfcccfcccfcccfccccccccc0c0c0c0ccccccccc0c0c0c0ccccccccc88880000cccccccc888800000000ffff00ffffff0000ffff00ffffffffff0000fafa0000ffff0000fafa0000ffffaaaa00000000ffffaaaa00000000aaaaaaaaaaaaaaaaa0a00000a0a00000
  | 3, 11 => 0x8800880088008800880088008800880055555555ffffffff0000000000000000fffff0f0fffff0f00000000000000000ff00ff00ff00ff00ff00cc00ff00cc00fcfcccccfcfcccccfcfcccccfcfcccccffffffff00000000ffffff0000000000ffffccccffffccccffffccccffffccccfafafafafafafafafafafafafafafafa
  | 3, 12 => 0xffffffff00000000ccccccccf0f0f0f0f0f0c0c0f0f0f0f0f0f0c0c0fafafafa00000000fafafafa00000000fffff0f0fffff0f0f0f0f0f0f0f0f0f00000f0f00000f0f00000f0f00000f0f0ffff0000ffffffffffff0000fffffffffffff0f0f0f0f0f0fffff0f0f0f0f0f000000000ffff000000000000ffff0000
  | 3, 13 => 0xf0f0f0f0f0f0f0f0ccccccccc000c000ccccccccc000c000aaaaaaaaaaaaaaaafafafafafafafafa05050505050505050505050505050505ffffffffffffffffc0c0c0c0c0c0c0c0aaaaaaaaaaaaaaaa2222222222222222aaaaaaaaaaaaaaaaffffffffaaaaaaaaff00ff00ffffffffff00ff00ffffffff
  | 3, 14 => 0xffccffccff00ff00ffccffccff00ff000f5f0f5f0f5f0f5f0f5f0f5f0f5f0f5fffffccccffffcccccccccccccccccccc0000ffff0000ff000000ffff0000ff00fcfcfcfc00000000fcfcfcfc0000000055554444555544445555444455554444aaaaaaaafffffffffffffffffffffffff0f0f0f0f0f0f0f0ffffffffffffffff
  | 3, 15 => 0xaaaa8888aaaa0000aaaa8888aaaa0000f0f00000f0f00000f0f0f0f0f0f0f0f0ffff0000ffff0000fff00000fff00000f0f000f0f0f000f0f0f000f0f0f000f0ffffffffffffffffff000000ff0000000000ffff0000ffff000000000000000055550000000000005555000000000000fafafafaf0f0f0f0fafafafaf0f0f0f0
  | 4, 0 => 0x33333333333333333030303030303030ccccccccffccffccccccccccffccffccccccccccccccccccccc0ccc0ccc0ccc0fe00fe00fe00fe00fe00fe00fe00fe0000cc00cc00cc00cc00cc00cc00cc00ccf0fff0fff0fff0fff0f0f0f0f0f0f0f00f0f0f0f0f0f0f0f0f0f00000f0f00000000000000000000aaaaaaaaaaaaaaaa
  | 4, 1 => 0xccccccccccccccccccccccccc0c0c0c0f0f0f0f0f0f0f0f0c000c000c000c000f000fffff000fffff000fffff000ffffccccccccc0c0c0c0cccccccc00000000cccccccccccccccccc00cc0000000000000000000000000000ff00ff00ff00fffffffffffafafafa0000000000000000ccccccc0ccccccc0ccccccc0ccccccc0
  | 4, 2 => 0x5555000055550000000000000000000055555555550055005555555555005500aaaaffffffffffffaaaafffffffffffffaaafaaafaaafaaaf000f000f000f00000005555000055550000555500005555ffffffff88888888ffffffff88888888f0f0f0a0f0f0f0a0f0f0f0a0f0f0f0a000550055ffffffff00550055ffffffff
  | 4, 3 => 0xccccccccccccccccccccffffccccfffff0faf0faf0faf0faf0faf0faf0faf0fa0000ffaa0000ffaa0000ffaa0000ffaaaaaaaaaaaaaaaaaa0000aaaa0000aaaafffff0f0fffff0f0ffff0000ffff0000ffffffff33333333ffffffff333333331155115511551155115511551155115555555555555555555500550055005500
  | 4, 4 => 0xff00ff00ff00ffffff00ff00ff00ffffff00ff00cc00cc00ff00ff00cc00cc00ccc0ccc0ccc0ccc0c0c0c0c0c0c0c0c0ccccccccccccccccc8c8c8c8c8c8c8c8fffffcfc00000000fffffcfc00000000ffffffffcc00cc00ffffffffcc00cc000f0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c03030303030303030303030303030303
  | 4, 5 => 0xfffff0f000000000fffff0f000000000f0f0f0f0f0000000f0f0f0f0f0000000fefefefefefefefe0000000000000000aaaaffffaaaaffff000000000000000000ff00ff0fff0fff00ff00ff0fff0fffffff0000ffaa0000ffff0000ffaa000000000000ffffffff00000000ffff00003333333333ff33ff3333333333ff33ff
  | 4, 6 => 0xf0f08080f0f08080f0f08080f0f08080aaaa0a0aaaaa0a0aaaaa0a0aaaaa0a0af0f0f0f0f000f000f0f0f0f000000000f0f0fcfcf0f0fcfcf0f0fcfcf0f0fcfccccccccc88008800cccccccc8800880000ff00ff00ff00ff0fff0fff0fff0fffaaaaaaaaaaaaaaaaaaffaaffaaffaaffffff0000ffff0f0fffff0000ffff0f0f
  | 4, 7 => 0xffffcccc00000000ffff000000000000ffccffccffccffcc0000000000000000f0f3f0f3f0f3f0f3f0f3f0f3f0f3f0f3ccccccccccffccffccccccccccffccff00000000000000005555555555555555ffff0000ffff0000ffff0000aaaa0000ffffffffffffffffcccc0000cccc0000fafaf0f0fafaf0f0fafaf0f0fafaf0f0
  | 4, 8 => 0xff00ff00ff00f000ff00ff00ff00f000ffffccccffff0000ffffccccffff000000003333000033330000333300003333ff0fff0fff0fff0fff0fff0fff0fff0fffffffff00000000fffffffffffffffffffffff000000000fffffff000000000aaaaaaaaaaaaaaaaffaaffaaffaaffaaffff0000ffff0000fcfc0000fcfc0000
  | 4, 9 => 0xffff0000ffff3333ffff3333ffffffee0000ffee0000ffee0000ffee0000f0f0a0a0f0f0a0a0f0f00000f0f00000aaaa00aaaaaa00aaaaaa00aaaaaa00aacccccccccccccccccc88cc88cc88cc880aaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0000fafa0000fafa0000fafa0000fafaffff0000ffff0000ffff0000f0f00000
  | 4, 10 => 0x333333003333330033333300333333000000000000000000ff00ff00ff00ff0000000000ffffcccc00000000ffffcccc00fc00fc00fc00fc00fc00fc00fc00fcaaaaaaaaaaaaaaaaeeeeeeeeeeeeeeeeff00ff00fc00fc00ff00ff00fc00fc00cccccccccc00cc00cc00cc00cc00cc00fff0fff0fff0fff0f0f0f0f0f0f0f0f0
  | 4, 11 => 0xfaaafaaafaaafaaa0000000000000000cc00cc00cc00cc00ccccccccccccccccffff0000ffff0000ffff0000cccc0000ff00ff00ff00ff00ffffffffffffffffffffffffffff0000ffffffff00000000ccffccffccccccccccffccffccccccccaaaaafafaaaaafafaaaaafafaaaaafafcccccccc0000cccccccccccc0000cccc
  | 4, 12 => 0xffff0055ffff0055ffff0055ffff005500000000000000003333333333333333fff0fff0ff00ff00fff0fff0ff00ff00ffeeffee00000000ffeeffee00000000ff33ff33ff33ff33ff33ff33ff33ff330f0f5f5f0f0f5f5f0f0f5f5f0f0f5f5faaaaaaaaaaaaaaaaffffaaaaffffaaaaffffffffffffffff00ff00ff00ff00ff
  | 4, 13 => 0xf0f0f000f0f00000f0f0f000f0f000000000ff000000ff000000ff000000ff00cc88cc88cc00cc00cc88cc88cc00cc00ffffffff0000ffffffffffff0000ffffffccccccffccccccffccccccffccccccf0f0f0f0f0f00000f0f00000f0f00000ff00ff00ff00ff00ee00ee00ee00ee00ff000000ff0000000000000000000000
  | 4, 14 => 0xffffff00ffffff00ffff0000ffff000055555555555555554444444444444444fcccfcccfcccfcccfcccfcccfcccfccceeeeeeeecccccccceeeeeeeeccccccccffff3333ffff3333ffff3333ffff333333330000333300003333000033330000f0a0f0a0f0a0f0a0f000f000f000f000cc00cccccc00cccccc00cccccc00cccc
  | 4, 15 => 0xccccccccccccccccccffccffccffccffaaaaaaaa000000008888888800000000ccccccccccccccccc0c0c0c000000000ff00ffffff00ffffff00ffffff00ffff0f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0aaaaaaaaa0000aaaaaaaaaaaa0000aaaaf0f0f0f0f0f0f0f0f0f0f000f0f0f000ccccccccc0c0c0c0c0c0c0c0c0c0c0c0
  | 5, 0 => 0xccccccffccccccffccccccffccccccffaaaaaaaaeeeeeeeeaaaaaaaaeeeeeeeeff00ff00ff00ff00ff00aa00ff00aa00000000000000000000000000ffffffffaaaaaaaaaaaaaaaa00aa00aa00aa00aaf0f0f0f0f0a0f0a0f0f0f0f0f0a0f0a0fffffffffffffffff0f0f0f00000000088888888000000008888888800000000
  | 5, 1 => 0xfffffffffffffffff0f00000f0f00000aaaaaaffaaaaaaffaaaaaaffaaaaaaff0f0f0f000f0f0f000f0f0f000f0f0f00fffffffff0f0f0f0ffffffff000000000f0f0f0f0f0f0f0f0f000f000f000f0000ff00ff00ff00ff00000000000000000000ffff0000ffff0000ff000000ff00aaaaaaaaaaaaaaaaaaaaffffaaaaffff
  | 5, 2 => 0xf000ff00f000ff00f000ff00f000ff00ffffffffffffffff0000000000ff00ffffffffffff000000ffffffffff00000055555555555500005555555555550000aaaaaa00aaaaaa00000000000000000000000f0f00000f0f00000f0f00000f0f0000000000000000ffaaffaaffaaffaaf0f0f000f0f0f000f0f00000f0f00000
  | 5, 3 => 0xfffafffafffafffa0000000000000000fcfcfcfcfcfcfcfcccccccccccccccccffff0000f0f00000f0f00000f0f00000ff00ee00ff00ee00ff00ee00ff00ee00ffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0f0a0f000f0a0f000f0a0f000f0a0f000ff00ff00ff00ff00fc00fc00fc00fc00aaaa0000ffffffffaaaa0000ffffffff
  | 5, 4 => 0xffffffffffffaaaa0000000000000000faaafaaafaaafaaaaaaaaaaaaaaaaaaaffffffccffffffcc0000000000000000ffff0000ffff0000ffffffffffffffff0000000000000000ffff0000ffff0000ccccccccfcfcfcfcccccccccfcfcfcfcff00ff00ff00ff00ff33ff33ff33ff33f0fff0fff0f0f0f0f0fff0fff0f0f0f0
  | 5, 5 => 0xf0f0f0c0f0f0f0c0f0f0f0c0f0f0f0c0ffff0000ffff0000ffaa0000ffaa0000f0fffffff0fffffff0fffffff0ffffffffff0000ffff0000ffff0f0fffff0f0ff0f0f0f0f0f0f0f0f3f3f3f3f3f3f3f3ffff0000ffff0000ffff00ffffff00ffcc80cc80cc80cc80cc80cc80cc80cc80ffffffffffff0000ffff0000ffff0000
  | 5, 6 => 0xffff0000ffff0000eeee0000eeee0000ffffffff00000000aaaaaaaa00000000f0f0f0f0f0f0fffff0f0f0f0f0f0ffffffff0000ffff0000ffff3333ffff3333ffffffffcccc0000ffffffffcccc0000cc00cc00c000c000cc00cc00c000c000ffa0ffa0ffa0ffa0ffa0ffa0ffa0ffa0f0f0e0e0f0f0e0e0f0f0e0e0f0f0e0e0
  | 5, 7 => 0x55005500550055ffffffffffffffffaaaaffffaaaaffffaaaaaaaaaaaaaaaaf000f000f0f0f0f0f000f000f0f0f0f0fafaaaaafafaaaaafafaaaaafafaaaaa00003333ffffffff00003333ffffffff0f0000000f0000000f0000000f0000000fff00000fff00000fff00000fff0000ffffffffffffffff000000000f0f0f0f
  | 5, 8 => 0xf555f555f555f555f555f555f555f55500ff00ff00f000f000ff00ff00f000f0eeeeeeee00000000cccccccc0000000000000000ffffffff00000000f0f0f0f0aaaaaaaaffffaaaaaaaaaaaaffffaaaa00330033003300330033003300330033ff00ff00ff00ff00ff00ff00cc00cc000f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c
  | 5, 9 => 0xaaaaaaaafafafafaaaaaaaaafafafafa000000ff000000ff000000ff000000ffffffffffffffffff00000000ffffffff00000000ffffffff0000000000000000cccccccccfcfcfcfcccccccccfcfcfcfffffff00ffffff00ff00ff00ff00ff00ffffffffc0c0c0c0ffffffffc0c0c0c0ffffaaaaffff0000ffffaaaaffff0000
  | 5, 10 => 0xffffffffffffffffaaaaaaaa00000000ccccccccffffffffccccccccccccccccff00ff00ff00ff00ff00ffffff00fffffffffff0fffffff00000000000000000ffccffccffccffccff00ff00ff00ff00ccccccccc0c00000ccccccccc0c00000cccccc00cccccc00cc00cc00cc00cc00ffffffff00000000eeeeeeee00000000
  | 5, 11 => 0xaaaaaaaaaaaaaaaabbbbbbbbbbbbbbbb00000000ffffffff33333333ffffffffffffffffff00ff00ffffffff00000000ccccccccccccccccccccc0c0ccccc0c0f0c0f000f0c0f000f0c0f000f0c0f0000fffffff0fffffff0fffffff0fffffffffffffffffffffff0055005500550055aaaaaaaaffffffff0000000000000000
  | 5, 12 => 0xff00ff00ff00aa00ff00ff00ff00aa00333333333f3f3f3f333333333f3f3f3f555555555555555555555555000000000505ffff0505ffff0505ffff0505fffff0a0a0a0f0a0a0a0f0a0a0a0f0a0a0a0ffffffff00000000fff0fff000000000aaaaaaaaaaaaffffaaaaaaaaaaaaffffff00ff33ff00ff33ff00ff33ff00ff33
  | 5, 13 => 0x33333333222222223333333322222222ffffffffffffffffff00ff0000000000ccddccddccddccddccddccddccddccddffffffffffffff0000000000000000005555555544444444555555554444444400ff00ff00ff00ff00ff000000ff0000fffffffffcfcfcfc0000000000000000cc00cc00cc00cc00c000c000c000c000
  | 5, 14 => 0x5500550055005500550055005500550f0f0f0f0fff0fff0f0f0f0f0fff0fff0000000000000000ffffff00ffffff00ff00ff00ff00ff00ff00ff00ff000000ff00ff00ff00ff00c000c000c000c00000ff00ff00ff000000ff00ff00ff00005555000055550000ffff0000ffff000000ff00ff00ff00ff00cc00cc00cc00cc
  | 5, 15 => 0xffffaa00ffffaa00ffffaa00ffffaa00000000000000ffff000000000000ffffffffffffffffffff333333333333333333333333333333330000000000000000aaffaaffaaffaaffaaffaaffaaffaaff00aa00aa00aa00aa00aa00aa00aa00aaff03ff03ff03ff03ff03ff03ff03ff030000000000000000ffffffffffff0000
  | 6, 0 => 0xff00ff0000000000ff00ff0000000000000000cccccccc00000000cccccccceecceecceecceecceecceecceecceeccccccc0c0ccccc0c0ccccc0c0ccccc0c0f0f0f0f0a0a0a0a0f0f0f0f0a0a0a0a0ffffffffaaaaaaaa0000000000000000ffaaaaaaffaaaaaaffaaaaaaffaaaaaafafafafaaaaaaaaafafafafaaaaaaaaa
  | 6, 1 => 0xffff0000ffffffffffffeeeeeeeeffffffffeeeeeeee0000000000000000cccccccccccccccc0000aaaa0000aaaa0000aaaa0000aaaaeeeecccceeeecccceeeecccceeeeccccfffcfffcfffcfffcfffcfffcfffcfffc0000ffff000000000000ffff00000000e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0
  | 6, 2 => 0xf0f0f0f000000000f0f0f0f00000000ffffffff0f0f0f0fffffffff0f0f0f0f000f000f000f000f000f000f000f000ff8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f800000000555555550000000055555555ffffffccffffffccffffffccffffffccfcfcfcfcfcfcfcfcf0f0f0f0f0f0f0f0ccccccccccccccccffffffffffffffff
  | 6, 3 => 0x333333330000000033333333ffffffffffffffffffffaaaaffffaaaaffffffffffffffffeeeeeeeeeeeeeeeeffffccccccccccccffffcccccccccccceaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeafcfc0000fcfc0000fcfc0000fcfc00000000000000000000ffffffff00000000ffffffffcccccccccccccccccccccccc
  | 6, 4 => 0xffffffffffccffccffffffffffccffccfff0fff0fff0fff0ff00ff00ff00ff00ffeeffeeffeeffeeffeeffeeffeeffee00000000000000000f0f0f0f0f0f0f0ffcfcf0f0fcfcf0f0fcfcf0f0fcfcf0f0ffffffffccccccccffffffff0000000044444444444444444444444444444444ffffffaaffffffaaffffffaaffffffaa
  | 6, 5 => 0xfffffffffffffffffffffffff0f0f0f0ffffffffffffffffffffffffff00ff00ff00000000000000ff00000000000000fefefefefefefefefefefefefefefefeeeeeeeeeeeeeeeeeaaaaaaaaaaaaaaaafff0f0f0fff0f0f0fff0f0f0fff0f0f0f0f0f0f0f0f0f0f0a0a0a0a0a0a0a0a0eeee0000eeee0000eeee0000eeee0000
  | 6, 6 => 0xf0f0f0f0f0f0f0f0000000000000000ffffffffaaaaaaaaffffffff00000000fffff0f0ffff0000fffff0f0ffff0000ff88ff88ff88ff88ff88ff88ff88ff88ffffffffffffccccffffffffffffccccffffffffffffaaaaffffffffffffaaaaffffaaaaaaaaaaaaffffaaaaaaaaaaaaff00f000ff00f000ff00f000ff00f000
  | 6, 7 => 0xffccffccffccffccccccccccccccccccffffc0c0ffffc0c0ffffc0c0ffffc0c0ffffffffaaaa0000ffffffffaaaa0000fffffffffffffffffcfcfcfcfcfcfcfcfffffffffafafafafffffffffafafafaffffffffffffffffffaaffaaffaaffaaeeeeeeeeeeeeeeee0000000000000000fffffcfcfffffcfcfffffcfcfffffcfc
  | 6, 8 => 0xffffffffffffffffaa00aa00aa00aa00ffff8888ffff8888ffff8888ffff8888ffffffffffffffff8888888888888888ffccff00ffccff00ffccff00ffccff00ffffffffffffffffffccffccffccffcc50505050505050505050505050505050ffffffffffffff00ffffffffffffff0055005500550055005500550055005500
  | 6, 9 => 0xf0f0f0f000000000f0f0f0f0ffffffffaaaaaaaaaaaaaaaaaaaaaaaaffffffffffffffff0000ffff0000ffffffffffffffffffffffffffffffff0000f0f0f0f0000000000000000000000000fafafafafafafafaf0f0f0f0f0f0f0f0fffffffffffffffffffff0f0fffff0f0ffff0000ffff0000aaaa0000aaaa0000
  | 6, 10 => 0xffffffffcccccccc0000000000000000c0c0c0c0c0c0c0c00000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x140400cc02004003
  | 4, 0, 0 => 0x2804048034044020040340400502003403c0d01003401c0e01003401c0d0040340300202c0040280902003401c06004004
  | 5, 0, 0 => 0x1c0d054000594290341a0a023509c0a0202400d40c0281a098035044250202408d41d01815060225030210682000d4070181f078005074060101200d41c0181b068035044020541900d4070341805c03501c060100005940c01c0d02c035044150481400d40703413010035
  | 5, 0, 1 => 0x4402054030ed4070e83906003501c0d0101800d4210341a0e0035044020240800d40c034370a02a50d8350d02800d407034040cc0350300a0c81a00d4070340400c165030210343100d4070c01b06803501c0d0102f00d4100b8080b40350b00c0281a09142b018150602a5
  | 5, 0, 2 => 0x30071003f125407120060100350300d11c1a00d40c02846068035044250204508d40c03c06068035030440dc280a94070181b0684350440a0541200d41d01809020035030110140800d4070281b068035008150484200d407104400fc035030210683e00d4110183d0603c5
  | 5, 0, 3 => 0x1c100380800d40c0840d1500350300d14c2814940c1440d06803501c0d0101200d40c0840d0680350300a0903100d4360341a0a05050304f0682400d4070c0040600350444e054030594070341a13403501c111304b12942c01c0d06c1a501c0d0241a00d42c04402054125
  | 5, 0, 4 => 0x1c5d0541800d4071700406003503007038080014070181a16c0050d80a0102800d40c0440202c0350400f0340800d4110185a060595160020202400140701804060435030570682400d456034040a003501c0a0101800d40a068240e003501c0d0102815540c01847020005
  | 5, 0, 5 => 0x44020546000d41100809068035044020541200d40c0345f0a05e5030070341a12540c0840a068035
  | 6, 0, 0 => 0x6c01c0d0102800d80001c6b1a8080600360000c1a4020202800180001c67034080a02360003604406020501a18000a467018080a023600036198060202814180001c110181519403600011018151682808d800044020201504803601c06054040a023001c000b0070440205418600036044640542800d80018c1001828188036000610a411018080a180001c0605412108036
  | 6, 0, 1 => 0x11008760202400d80003007034541c803600011160020202400d8001c4111a8750a003600029044061d02808d8000302b1cc080a02a600007044060204d00d80001c58018081c800600071044060541800d80003007018700a00360000c01c0a068031a180004421034080e0036000070446f020281b98000302b018080a02a6000070440606c3100d800044020206d0e0036
  | 6, 0, 2 => 0x7044060a07f00d800030070287e0a00360000c084060341a00d800030511000602003600029044060202305980001c111f4081c82360000c01c0d1f02800d8000d802054281080360000c01c0d0682f00d8000301d0081a0900360000c044020207b00d80001c10008080a07a60000c018790202800180001c0d068040600360000c1e01a0a07700d8000b00c01c0d010286
  | 6, 0, 3 => 0x1d018080a08c00d80022c2c030110080860000c01c0d0688a00d80001c11224150600360000c01c022202800d80001c1121c080a023600011018080a0860a980001c111a808090856000840740620c2800d8000a411018281882360003604406020281418000d8660180800c68600007044150bc8200d8000300720408200006000071003f0a03800d80003011084080f8036
  | 6, 0, 4 => 0xc044510180800d80001c0d24c1a0a00360002c01c1103415061800044100080804803600011020240503800d8001c4111a8080a08560000c01c0d06803059800030070349201003600007034080609100d80001c11018900600360000c044210180800d80003007034080006860000c0440623c282398000d811028150a00360000c01c0a0682800d800030070188d068006
  | 6, 0, 5 => 0xc01c0d0d02800d80001c9e018150600360009d03069018080a1800044020209c0e00360000c26c062680800d80026411018281882a60000c01c0d0682808980026411018980a02a600007044970608200d800044060542f1dc03600007044152080305980003069034080a00060000725895020281298000a40602028108236000070e8060541800d80001c1101815250036
  | 6, 0, 6 => 0x70400d020281e980001ca8018080a0236000a7298062942800d80001c11018150603c600007044a40e41800d800030070181a0a04360000c0440228c2400d80001c671f4080a023600007044082882808d80018c100180806003600036198060202800d800030110080828403600007040060200005980001c110181b0540360000c044062809f239800184070447d020286
  | 6, 0, 7 => 0xc0440f0180800d8000301a0a0201dc0360000719c060207208d80001c111f4740a023600011018970607700d80001c061d8af10803600011018151dc0305980001c0d068240e0036000072b80606c1a00d8000d811008150600360000c07406020ad08980003007034082b06860000c04402020ab00d80003007020282a80360000c0740d0682400d80001c11008182a4036
  | 6, 0, 8 => 0x70445c0541800d8000301d008080a022600010074060201200d8002d411008080a0036000070447d02023059800030070341a0cc036000070349206c1a00d80003011008b40a02a600007160060a062001800030b3018080a0006030020341a0a0030a9c000b007044060541260000c018a50a0422c980029c070341a0a00360000c04402068032c580001c112c015060036
  | 6, 0, 9 => 0xbb044060202808d80001c11018150608560000c0341a17c2800d80003011094081140360003604406020282e98000301100808090b660000704406054b900d8000a411018080602360002c18c10018080a180001c111f4281882360000c04402020242e18000d866018340a00360000c01c0d2402800d80001cb7018080a00360000c0440202024141800030070189a020b66
  | 6, 0, 10 => 0xc01c0d068be00d800030070440e0200360000c07406068032c580003066008080900360000c0840d0682800d80001c11034182a40360000c04402090a900d80003011018a02386860000c2f4020202400180001c7d020281082360000c01c280c42000d8001840719c060202860000c01c112f04a1a18000b03604402054286000070446a1d42821580001c110181a16c036
  | 6, 0, 11 => 0xc0080d0682400d8000301d01808090b860000c044062d0c20a980001c1101815078036000b5074060202800d8000d811018c10a050600007044150608200d80029c11008a50a00360000c100020202400d8000b00c01c0d06868601c0d054040a00308dc000302b008080a02a60000c044c02f028129800030070341a0600360000c01cbf0682800d80026411018080602a6
  | 6, 0, 12 => 0xc044060a0ca2c980001c10018081c87a60000c034280c47700d80003007034c90a00360000719c0602023059800030073201a0a00360000709c0d0202800d800030070340409003601c060541a0a023001c0001c0d31c280e00360000c01c06068c60018000301d034080a02260000c01c0d3142800d800030113101a0900360000c0440d2d0280a98000a4110180830c236
  | 6, 0, 13 => 0x36198063042800d8000b00c01c0d0682860000c01c0d068c300d800030070345406003600007044080a0cd12980001c110181b01003600036044020202814180001c11018122a403600011018150607700d80001c58018080600060000c044020202400d80001c67018281882360000c04406280282398000d811224150a00360000c044cc068cb00d800030020682400c006
  | 6, 0, 14 => 0xc0ac06020c20a9800030070440835403600036278060542800d80003011008080a052600007034d40a03800d800030070348d0680360000c0740634c2400d80003007068d20a0036000070447d0201808d8000b00c01cd10341a6000070400d0202f00d80003007034460200360002c01c11018762bd80001c11340080a0236000070440633c1800d80001c102c008338036
  | 6, 0, 15 => 0xc01c0d3782400d80001c06054dd0a023600036198020202800d80003011018a03708e60000c01cd00682800d8000d811008282a40360000c01cdb0681800d8000d811018150a03c60000c29806294da00d8000b00c01cd90682860000c044060a0d800d80003002020d71080360000704496130281298000302b034080a02a600063040060542800d80001c0624cd60a08e6
  | 6, 1, 0 => 0xc1a4060a062001800390070341a0600360000c04406294da2c9800030110280835c036000e301c0d0682808d80003002068241080360002c03007034540a180001c11388150600360000c01c06020e100d8000300d1e4080a00060000c01c0d3802800d8000446a020281dc856000070440637c1800d800044020541800c2a60000c01c0d020800018000300703492068036
  | 6, 1, 1 => 0x29044060542808d8000b007018150604260000c0440a0682400d8000301d018080a052600007040060202810d800030073a4e80a00360000c0440839c2400d80000007034040600350000c044020206d00d8000301c0181a060036000070d80d0102800d8000d811034080a050600007044e60541800d800030071003f00c6860002c0301100808395800030071701a0a0036
  | 6, 1, 2 => 0x7044040608200d80001c111a81a0a085600063040060202400d8002740c01c0d02068600007040060207a3bd80004496300080a04a600007040060a0621e98002d4070341a0a00360000719c060201808d800030ee0081a0900360000c01c0d068ed00d80003011018080a0ec60000c298020202400d80003011008083ac0360000c044210340800d8001b0073a81a0a0036
  | 6, 1, 3 => 0x8407406020031a18000300736c92068036000f3044020542400d8000302b110080a02a600011018152801800d80001c1106c082080360000c04402020f200d800044cc020cb0e003601c06068040a023001c00030071003f0a00360009904406054280a98000d866034080a00360000704406060f100d8000341a0a0770e00360000c074f00202808980003011018a50a0526
  | 6, 1, 4 => 0xc01cfb0fc2800d80001c11008153e80360002c030f90440202180003007068820006860000704415060f800d800030073dc0d0680360000c044080901400d800030110081a0980360000c044023042400d80018c10018f60a00360000c01c0d068f500d8002101d018d30a003600011018040607700d8000301103c0d0200360000c0440617c28179800030023d008090036
  | 6, 1, 5 => 0x7160063fc2800180001c6b1a8080a08560000c1a4060201800180001c11018fe06059600011008241883800d800030fd020241080360000c044020206000d8000b00c04402020d760000c01c040a02000d80001c100340806003600027044020202400d80001c2b018150600360000c0440228c280a98000440606c081dc0360000c01c0d3f02800d800030110b808090036
  | 6, 1, 6 => 0x7019030604200d8000d81100815048036000360440602072141800030060687700068600084074060202800d80040811018080a02a60000c044022f02400d80001c990341a0a00360000c01c06404001a180004402054181dc03600007044060544b00d800030060205f0a00060000c044022802823980001c110181540003600063040060102800d80001c1101813054036
  | 6, 1, 7 => 0x7044150602000d800030070840d0680360000c01d0a018080a180001c062541506003600007045090202800d80003011018a5090b260010803011018a00a18000301d01828188226000070450702028419800030070281a1c80360000704006020181e980001c06060a910803600011018154147700d80000808090420e003600104044020542800d80003011018a50a03c6
  | 6, 1, 8 => 0xc01c400a11000d80003007018310006860000c044020910f00d800030110080806403600007034080101800d8004381000808090036000070400602028435800430070440605403600036198060207200d80009c1d018080900360000c01c060680042d80001c11034153e803600007044062601800d800030070341a0a05260000c034040a07700d8000301d0181a098036
  | 6, 1, 9 => 0xc01c0d0c51500d800030070180823400600007044061d91400d80003011019130a02a60000c01d120341a00d800030070341a0480360000c044020c81a00d8000302b018281882a600011444060202808d800030100840d0200360002c0301d0181a0918000440d054181dc036000070447d0202408d8000301115c080900360000c0440d28028239800030063d0080a02a6
  | 6, 1, 10 => 0xc0740602018089800030070341a46803600036044060a0621418000302b018370a02a60011901c11018080a180018c10020282080360000c01d180341a00d800030110185a0a08e60000c45c060682400d80003007028080006860000c01c0d31c2800d80003011008080907a60000c0081a0a02a001800030110081535c0360000c1a5160202800180001c1105412208036
  | 6, 1, 11 => 0xc074060c81a00d80001c0d069220a003600007044062bd2100d80001c11018130100360008401c0d0682800d800030110209c05003600007044962f0281298070341a0102800c23700007040480180800d8000d920018080a003600011018150487700d8000311f018080a02a6000070451e0202808d80001c110181b47403600007470e60211b00d80001cae01804060036
  | 6, 1, 12 => 0xc084060204200d80003007068284940360000719c060202408d8000301d0281a0900360000c490210340800d80001c110181805c0360000c01c1a080031a1800030070181a000b160000c01c0d3502800d80003007018ff00068600007044060212300d800030110080800cb160002c01c11018182a58000b01100808090386000070440606d1400d8000d80602028108506
  | 6, 1, 13 => 0x70181a0e0001a1800030110192a0a02a60009b044060541800d80001c11019290600360000c0440628072239800030070341a4a0686000110181549c7700d800030070341a2700360000c01c480341a00d80001c114981500c1660000c01c0d0682821580003069018ff0a000600036198060a06200d800030073a43f0a00360008407406020ad00d80003069018150a0006
  | 6, 1, 14 => 0x70440206c1a00d80001c0d010280e003600007044762bc8200d80003011008084b803600011008150a12d00d8000301100808000b160000c01cd10682000d80003006020284b000600063040060682800d8000000c0840d0680350000c0281a0a02400d800030070682808003600007044060552b00d8000b00c01c0d0687260000c0341a1dc031a180001c110180816c036
  | 6, 1, 15 => 0x133030070181a001800030071502808003600132030070341a00d800030020281a09003600011018151681800d807018150101800c00700007044060553100d8000300d068281dc0360000c01c0d0680342d80001c060102808c0060013003011018a50a1800030070341a4bc03600007044250202808d800030070342805c0360000c044a50a0822c98000d81101808060506
  | 6, 2, 0 => 0x58018080a07700180004406300150600360000c01c060681810d8004dc0c074060202860000c01c400180812580001c100c00806003600063044060541800d800030110087409003600036198060201800d8000a4110181a0a023600136074060202800d80004406020284d40360000c01d340341a00d80003007110370a00360000c0740a02028089800030d10341a1dc036
  | 6, 2, 1 => 0xc01cd10343100d8000447d020281dc2360000c01c110180812580003011008460680360013901c110181500d800030110201400cb160000c04402020240898000300d150281dc036000070400d0201200d80026c11018760200360009904406068280a980001c06054fa108036000074e0060202800180001c110341b0680360002c030110840602180001c1506082108036
  | 6, 2, 2 => 0x70193d0202808d80003007028920680360000c07406068ad00d80003002020241080360000c26c060691b00d8000301145808090036000070446a020851a18000b0361980602028600063018080a09100d80003006280281088e60000c0453c0202400d8000a411018081142360000c01c400fc7200d800044024ec240e00360000c01c350d02800d80003007034084e8686
  | 6, 2, 3 => 0x7044060554100d8000301d01846068036000070446a0202821580003007035400680360000c0840d0201a00d80001c113a8080a055600099044062d0280a9800030110280809003600007044061d8082d98000302b018150a02a60000c0840d02003001800044024fc0809003600007044060100305980001c11204150600360000c36c1a0a07700d80003011018a52c93e6
  | 6, 2, 4 => 0x67018080a07708d800044060205a0a023601c06020040a023001c0001c110089706003600007044020540305980003145028080900360000c01c0d06803511800030110080800d43600007018df0604200d80001c102c0080a07a600084074060207200d8000300d2801a0a00360000c01c060691b2d9800030110080800c3b60000c01c115089f23980003007254084bc4a6
  | 6, 2, 5 => 0xc01d480682851d80001c10034080a05560000c0840d0204200d8004709b0180846c0360002c030070341a061800030110080809803600007298060541800d80001c11018040cc0360000c044210181500d80003007034150006860000c01ce60211b2d980003011018a00608e600011019460202808d800030110840d188036000074700d0682800d80001c110181f078036
  | 6, 2, 6 => 0x7045500541800d80001cd10341a0e00360000704406054182c98000301153c080a00360014e044060202800d800534360341a0a003600007044960a0621298000d811018081414c60000c01c0d52c0400d8000b00704406054fa60000c01c110180852980001c0d0102800c2360002c01c110541820980001c11034150bc0360000c0440a0201200d8005241141c08090036
  | 6, 2, 7 => 0xc01c0d068ce00d800030073441a0f80360000c01c0a0682400d80001d1c0180846cb660000c044022706200d800030075500d0680360000c0741a0908200d80001c0d069530e00360002c03011008080918000300704428548036000560400d0202800d80003011008970900360015101c110181500d8000301109062050036000070400a0201800d8004cc0c01c0d068036
  | 6, 2, 8 => 0x84074060213100d800030110083202003600011008150a003565800030100280809003600036560060202800d800030690181a0a00060000c04421020cb00d80001c1101815414036000e3044020202408d800030070341a55c03600007045560541800d80001c110081506003600010018080a0771e980003007174080a00360008407406020280898000301103408554036
  | 6, 2, 9 => 0xc01c1a1c82000d80003007034285780360000c018080a15d089800030070355c0a00360000c01c0d0695b00d80001c06020285682360000c074060903100d8000b00c0442103408600011008150a01200d80001c0d1d81a0a0036000071600d0682800d800030070341a4540360000704496020181298000d8110180804850600036044643042800d800030071003f060036
  | 6, 2, 10 => 0x758c0d0201800d8000315f018080a00060000c044024ec2400d8000d8110081500c68604402020150900308dc000300d068721dc036000360400a0202800d80003011008085880360000c01c0d3782800d80003007069610a00360000c045600202400d8000315f018080006860002c030071003f0a18000d86601808048036000070440d0541800d8000a41101815060036
  | 6, 2, 11 => 0x1d0181a0903800d80003007035670680360000c044210208200d80001c111f41506003600036044020542800d80003007045660202860000c01c0d068282d980001c1136c150600360002904406020231a18000d811018080a03c60000c01c1101828595800030020204200cb160000c01c0d0682814180001c11008040600360000c044020541200d80003007045640a0036
  | 6, 2, 12 => 0xc0440617c2823980001c11020285b42360000c1a4060216c00180001c11120060540360016b0d811018080a1800030110080409003600029044060202808d80001c11018155a803600007018970604200d80003007018080a169600007044060616800d800030070341a00c68600102074060202800d80003011020e7370036000070440620d3100d80003011008f6090036
  | 6, 2, 13 => 0xc044023782400d80009c1d018080a00360000c01cd90682800d800030070341a54c0360000c01c0d068001a18002101d018150a0036000070447d020231a1800044020542808c2a6000581a4060202800180001c67018150600360000c01c0d150031a1800030070341a0a0036000070446a0207221580001c580180800068600011018080a12d14180001c110341b020036
  | 6, 2, 14 => 0x719c06020231a1800030070fc285cc036000b5044020682800d8000301d018080a17260000c044025c42400d80001c111f4080a02360000c028080682400d80003006020285c00360000c01c0d1502800d8000300a0202400c0060002c03011008082c580001c58018080a00060000c04402020035bd8000300706818080036000070456e0541812980019806020284b4036
  | 6, 2, 15 => 0xc04402294282c980001c11008762bc0360000c01c0d0688000d80001c110182f2a4036000630400d0202800d8004c82c030070341a60000c01c0d0603100d8000b00c0341a0a0776000070440d0541200d80003007460400fc0360000c028080904200d8000300703408000b1600007480060202808d8000b00c01c1a0a02060000c01c950204a1a18000b0070440625c186
  | 6, 3, 0 => 0x70341a0603800d80001c020541810803600011258080a077129800031760281a0a003600036198060215700d8000b00c0440a0202460000c01c0a0102800d80001c10018080a07a600000044020541200d400030070443f5d468600036044060215714180001c58018082000060000c044020682814980001d500541810803600036018080a17400d80001c10018081e8686
  | 6, 3, 1 => 0xc01c0d0687200d80003007101780a003600029044060207208d80001c06054d60600360000703577020280018000d811008151c8036
  | 7, 0, 0 => 0xc044060697a1dc037000070440624c281880370000c01c0d5e41a0a00370000704406021220a0037000e403011008080900370000c01c11540080900370000c01c115b8281884a7000e301c11034080a02370000c01c110186200c167000e30a411018080a02370000c044020202410803700007018150a0420e00370000c01c11068722080370008401c11018080a00370000c01c110180849c03701c11018080102800c238
  | 7, 0, 1 => 0xc01c060208a108037000000302b018080a02a60000c01c110197e0a00370000c044020202400c8e7000070440606c1a0a0037000f301c11018150900370000c01c11170080a00370002c03011330060202870000c074060201a09003700007044080a0200e00370000701895020280e00370000c01c061d0281080370000c01c11580080a00370000c5f406020285f0037000e401c11034080600370000c0457b020241dc037
  | 7, 0, 2 => 0xc01c115ec085e80370002c01c11018960202870000c01c110a0a92080370000c6041d018080a00370000c01c11019800a00370000c01c06054dd0a00370002c03007044085082870000c07011018080600370002c03011018080907770000c01c11018281882270000c01c110341500c6870000c01c110197f0a00370000c01cbd020282080070000c01c11018de0a00370000c04406020281dc5070009d03007034080a0037
  | 7, 0, 3 => 0xc01c11018286100370000c01c11310081c80370000c01c11018085a80370000c18c11020282080370000c01c110181a27c0370000c01d6e020281084a70000c01c060204200c1670000c01c110181a0980370002c03007044080a01470000c01c110208200c6870000c01c66020282080370000c01c11009830a00370000c01c11018c10900370000c01c11258080a04a70000c01d58008080a00370000c01c1101808608037
  | 7, 0, 4 => 0xc01c11034083b40370000c01c0d2941a0a00370002c03007044060217a70000c04406020281dcb670000c01c110198b0a00370000c01c1134c282080370000c01c11018080a18a70000c01c113c0080600370006c01c113a8080a00370000c01c11020286240370000762011018080600370000c61c11008150a00370002c03007044080a18670002c030073e4110180870000c01c06021850a0037000070180824c28108037
  | 7, 0, 5 => 0xc04402020283e00370016b030070440602028701c11008080542800c2380000c01c06068280800370000704406020ce0e00370000c3b811008080900370002c03007044db0202870000c01d240342818803700007019830a0420e00370000c01c4002028208037000e3030070341a0a00370000c01c11018080a08570000c04406068721dc0370000c01c0d268080a00370000704402068280e00370000c26c110181a0a0037
  | 7, 0, 6 => 0xc01d90034080900370002c030070447d0202870018f01c10018080a00370000c60411018a50a00370000c01c11018286380370000c01c111f40830c0370010e01c10018150a00370000c0441d018241880370000c01c060a0621080370018d01c11018150600370000c01c1112006020037000072b810018080a00370000c01c110093b0a00370000c04469020282080370018c01c11018080a00370000c01c0602028108227
  | 7, 0, 7 => 0x704406650af0e00370000758c1101808060037000070193b0a0420e00370000c64c11018083082a7000a701c11018281880370000c01c11019710a00370000726411008080a00370000c01c11018086480370000c01c115ec081c80370000c2f406020281dc0070000c01c11018086446870000704406090620e00370000c01c0d068282080370018d01c111a8750a00370002c0300704406020d770002c01c1104006020187
  | 7, 0, 8 => 0xc04428188821dc0370000c01c11008080900370000c19806020281dc0370000c64c11034080a02a70000c01d980340846c0370000c26c11398080a00370000704406021970e00370000c01d50020721080370000c01c11018085d4687000000d811018080a05060000c01c11018153080370000c01c11018286580370000c01c11018922bc03700011034080a0770e00370000c01c11654080a00370000c044060a0a91dc037
  | 7, 0, 9 => 0xc044060219a1dc0370000c01c11019990a00370000c0446a008080900370000c01c11034150a00370000c01c11018bc0900370014d0d8110180855c0370000c01c110194b0680370000c5f411018080900370000c01c0d020d60a00370002c03007044060207270000c01c10034080600370000704406021570e00370000704406054181dc0370000c01c11558080900370000c044060207700c6870000c04406300084bc037
  | 7, 0, 10 => 0x3011084060200360000c10006020281dc0370000c01c67018080600370000741011018150a00370000003007034080006860000c01c11034ff0a00370000704406674280e0037000070d811018150480370000c01c110181a0a05070000c01d9c018080a00370000c01c1a0a08200c0070000c01c11018080a055700000030070281a0a00360000c0440634c281dc0370000c01c110199b0a00370000c0740602024108037
  | 7, 0, 11 => 0xc044020202808c2a70000c01c11684080a00370000c04406310080900370000c1c411008080a00370000c044060208f0a0037001a02101d018080a00370000c01c11190081c8037000a701c06020281080370000c01c11018fe0a08e70000c01d9f018080a00070000c01c11020282080370000701808090420e00370000c01c113440d0540370000c01c116782820803700007044060547200c2370002c0300704406068247
  | 7, 0, 12 => 0xc01c0d068282bc0370000c01c11018740600370000c045a7020281dc0370000c01c110181a0a0b670002c03007044f0020287001a603011008080a00370000704406694280e003700007045a4018080600370000c02028208421dc0370000c0180d068281dc0370000704406020182a40370000c01c11344082080370000c68c1102024208037001a2030070456e0202870000704406054180e00370000c2101d018080a0037
  | 7, 0, 13 => 0xc01c11021532080370000c01c11054242080370000c01c11035830a0037030070181a0102800c0080018d01c111a8080a085700036044060542800c2a70000c01c11018150a07a70000c01c116a8080a00370006c01c10034080a00370000c044cc0180832c0370000c01da9018080a00370000c01c11020820006870000c01c11018720c40370000c01c113dc0d0200370000c01c11008721880370000c01c11021a8208037
  | 7, 0, 14 => 0xc045ae018080600370000c01c115b8080604a70000c15811018080a00370000c01c110180800d0b70000c01cbd0181a0a00070000c01c116b4080a00370000c01c11018080a1ac70000c0181a0a07700c00700007044060543f060037000000d866018080a00360000c01c11019ab0200370000c01c11008f60a00370000c61c1100808090037000e301c111f4080a02370000c01c11019670680370000707406068280e0037
  | 7, 0, 15 => 0xc01c020207210803701c11034080542800c2380000c01c660181a0a00370000704406054286c80370000c04402020030a86870000c01c11398080a0b670000c04406020b40a02a70000c01c110181b068037000070440d068280e00370000c045b10fc281dc0370000c01c116c0080a00370000c04406020281dc0370000c01c11018286bc0370000704406020930600370000c04406020a027c03700007044060542808c4a7
  | 7, 1, 0 => 0x704410018083380370000726411018083080370000c04473020281dc0370000c01c0d0207200c0070000c01c110182443c0370000c01c11019b56d00370000c01c11018080602270000c01c116cc080a00370000c044d1018081dc037000e301c11018081c82370002c030070400d0202870013203007044060200370000c18c110181a0a00370000c01c110353b0a00370010e01c10018080900370000c01c110181a00c687
  | 7, 1, 1 => 0x11c26c11018080a00370000c044020202800cb170002c03007044061886870000c0440602077000687000076dc11018080600370000c044cc018150a00370000726411034080a00370002c0300719c060202870000c01d63034080a00370000c01c400181a0a00370000c01c670180830c0370000c01c0d069780a00370000c01d50020286d8037000070d811018c10a00370000c01c114d0060200370000c01c1101818188037
  | 7, 1, 2 => 0xc01c11055420a00370002c01c11018150a03870000c01c11034080900370000c04406021531dc0370000c01c0d0201a1c80370000c0a411018080900370000c04406054241dc0370000c01c08359420a00370000c01c11008040a00370000c01c11020fa2080370000c01c06020286e40370000c01c11020286e00370000c044063001a0a00370000c04481020281dc0370000c01c11008080480370000c044690181a0a0037
  | 7, 1, 3 => 0xc01c11028081c803700011018085e8770e00370000c01c110187430c0370000c04406008241880370000c01c06034280c403700007045be018080a00370000c01c11018320680370000c01d24034080600370000c01c113980800c6870014901c111a8080a00370000c01c11019bd0a00370000c01c1a0a0821080370000704406258150a00370000c01c116f1780a003700007044081c8820e00370000c044066ec286e8037
  | 7, 1, 4 => 0x2c03007018081086870000c6801d020282080370000c01c11018155e80370002c03007044060208a70000c26c11019140a00370000c70811018080a02a70000c01c1105428618037001c101c11018080a00370000c01c11020287000370000c01c06020181080370000c01c11019bf27c8e70002c03007044061d028700007044060543d0600370000c01c11310281880370000c0d811020280500370000c01c1105428050037
  | 7, 1, 5 => 0x8401c11018082b40370000c72011018080a00370000c044020202800c2a70000c01c060a03100c0070000c68006020285740370010e01c10018f60a00370000c01da4034080a00370000c01c0d6501a0a00370000c01c1171c28718037000a701c11018080600370000c604070341a0a00370000c01c11020287140370000c01c1136c150a00370000c71011020242080370000c01c1170c080a00370000c1c411034080a0037
  | 7, 1, 6 => 0xc01cc4020281080370000c01c0d0682800c5e70000c01c115ec281880370000c01802020241080370000704406650762bc0370002c01c110180824c28703011018020201800c2a80000c01c06068280a80070000c01c110181a0a00370000c01c110181535c0370000c01c102c0080a003700007044060209f0e00370000704410018150600370000c01c111f4150a00370000c01c11018080a1c970002c0300704406020167
  | 7, 1, 7 => 0x6138c07044060202870000c01d500a0621080370000c01c11344060680370000c01c110080846803700007044060540308c16700011018081c8770e00370000c01c11018b400c6870018d0446a020281dc0370000c01c11008080a10670009b04406020280e00370000c01ca6020282080370000c04406020fa1dc0370000c01c110185400c6870000c01c11388080a00370000c01dcb018080006870000c72811018080a02a7
  | 7, 1, 8 => 0xc01c6b0180800c6870000c01c110181a0006870000747011018080a0b670000c01c110080873c0370000c01c110c0080600370000c01c11018151c8037001ce03007044060202870000c01c11034f60a00370000c01c06020d61c80370002c03007044060a06270000c01c11018c31880370000c01c11018287340370000c0181a0a0421dc0370000c73011018080a00370000c01c111cc1a0a00370000c01c11008750a0037
  | 7, 1, 9 => 0xc01c0d020721080370000c01c11019d409003700007044061d8150600370010e01c10018040a00370000c01c110181a54c0370000c01d7b020281080370002c01c110193b0a03870000c044060202874c0370000c01c11398080a00370000c74811018080a00370000c01c360341a0a00370008401c11008080a00370000c01c11018ff1c8037001d101c11018150a00370000c01c1100808740037000e301c67018080a0237
  | 7, 1, 10 => 0xc01c1102028208b270000c01dbc034080a00370002c030074900d0202870000c01c1176ce80a0037001da01c11018080a00370000c76411018a500c68700000030070341a0600360019301c11018150600370000c04406020a000c6870000c044080a0143e00370000c045d800808090037000070440675c150600370000c01c11019d60a00370000c04406028080900370000c01c11190281880370000c01c1175428208037
  | 7, 1, 11 => 0x704406054287800370000c01c110189277c0370000c01c116c5780a0037000f3030070341a0a00370013003007044060202870000c01c110180800dde70002c03007018080a04270000c0455f0180800c6870000c044020202800ddd7000e301c11018740a02370000c044cc018080900370000c01c1d018040a00370000c01c06020c31080370000c01ddc018080a0037000070d811054282080370000c01c11344e6020037
  | 7, 1, 12 => 0xc3b806068281dc0370000c01c11018f60a07a700007470110180800c6870000c01c0a0202800c0070000704406258080900370000c01c11034040a00370000c78811008080a00370000c01c11021420900370000c01c11034080480370002c01c11018080903870000001c11054182080360014d0d811018080a05070000c29806020281dc03703007018020682800c0080000c78411008080a003700007044580181f0a0037
  | 7, 1, 13 => 0xe301c110180808c1670000c01c11018540a00370000c01dcb018080a00070000c01c11020f800c6870000c01c64020281080370000c045e4008080a00370000c01c110202405003700007044063f8150600370000c0457b0202878c037000a701c11018085040370000c01c11019831c8037000f301c11054282080370000001c11018153e80360002c29c070440602028700007044061a8080a085700007018150a04200c237
  | 7, 1, 14 => 0xc01c0a0201a0a00370018d01c111a81a0a00370000c01c11018da1880370000c01c11018627a80370000c01c11008080a08570000c01c110181a3e8037001e90300704406020037000070456e01815060037000077a00d020280e003700007044060202879c0370000c01c11798080a003700007045e5018150a00370002c03011020282087770000c01c11018b40a00370000c01c11020246180370000c01c1106818208037
  | 7, 1, 15 => 0xc01c11008286380370000c01c2b0180800c6870000c01c060a0311080370000c01c6b018080a00370000c01c11008082700370000c01c111ccb40a00370000c01c020a0621080370000c01c117b4060200370000c01c11020cb7b00370000c04402020280a8007001320b00c01c110208270000c01c1136c080900370000c01c11019eb0a08e70000704406068720e00370000c01c11019790a05e700007470110180846c037
  | 7, 2, 0 => 0xc01c11020ad2080370000c01c0d0682877c0370000c01c11018087c80370010e01c102c0080a00370000003011018a00a08e60000c04511018080a0037001f10300704406020037001f003007045ef0202870000c01c10034150a00370000c01c111f4080900370003604406054281dc0370000c01c11008084a06870000c01c11019ee0a0037000e301c11018281882370000c01c11019bf2386870000c04406020281dcb27
  | 7, 2, 1 => 0xc76411018a50a00370000c04406020a00a00370000c01c11018150bc0370000c01c11019f50a08e70000726411018081c80370000c01c06248081080370000c6801d0181a0a00370000004406054181dc0360000c710070341a0a00370000c04406020287d00370000003011008080900360000c04550020281dc0370000c01c11009710a003700007045f3018080600370000704406054040600370000c01c111e0080a0037
  | 7, 2, 2 => 0xc01df7018040a00370002c03007044020207270000c01c11034750a00370000c01c11020287d8037000f304406054281dc0370000c044020207700c6870000c0455f018080a00370000c01c11034084680370000c01c11020802080370000c01d3c020281080370000c01c110180800d44700007044060a0a90e00370000c01c1131008060037000070441d018150600370000c01c67018150a00370000c01c11018830a0037
  | 7, 2, 3 => 0xa701c11018083680370000747011018080a0037000070440634c280e00370000c01c110340873c0370000c01c1102828188037000e301c06020281082370000c044020202800dfa70000c01c11018087e40370000c04406068181dc0370006304406020280e00370000c01c063fc2800c0070014d0d8110180800c6870008401c1d018080a00370014d0d866018080a0037000000b00c01c0d06828600007045f801815060037
  | 7, 2, 4 => 0x1320300704406022007000111a406020280e00370000c01c11018152280370000c01c11018157fc0370000c01c112f0282080370000c01c117f8080a00370000c01d980189a0200370000c7f411018080a0037001320b00c044060207770000c01c06021790a0007000e401c06020181080370000c01dfc020281080370000c04406304281dc0370000c045fb018080a02a70000704536018080a00370000c01ca60181a0a0037
  | 7, 2, 5 => 0xc01c06020285d00370000702028208420e0037000070180d068280e00370002c030070441a0a08270013703007044060202870000c61c11008082700370000c01e04018080a00370000c01c0d0202880c0370000c01e02020281080370000c01c060544200c6870000c1c411018081c803700011018c0020280e00370000c01c115ec080600370000c01cee018280c40370000c01c11034083c80370000c01c1102028804037
  | 7, 2, 6 => 0xc01c11019bf0a08e70002c03007044060201870000c01c11008084bc037000070180824cd60a00370000c01c2b018080a00370000704406054284b40370000c01c110202000c6870000c01c11018970600370000c01c115b8150a04a70000c01c110181500c1670000c01c1101808000b170000c01c1101a050a00370000c01c062540800c6870000c01d50020181080370000c01c113c0080900370000c044020202400c4a7
  | 7, 2, 7 => 0xc64c11018281882a70000c01d980191b1880370000c01c112c0080a07a7030070180d020280a80080001101828188770e00370000c01c110181a0a0b270000c044020a0241880370000c01c0d069280a00370000c01c110180855c5070000c04406020801dc0370000c01c11020284940370000c01c11018bc4bc0370000c66011008080900370000c0441d028080900370000c01c0a02028108037000070440624c150a0037
  | 7, 2, 8 => 0xc01c11018080a20970000c04406020a0370037000077dc11018150600370000c01c1101a080a00370000c01c11018f61c80370000c045db00808090037000070181a0a03800c0070000c07406020280a80070000c01c110182881c0370018d01c6b1a8080a00370000003007034920680360000c01c06358281880370000c01c1101a060a00370000c01c11018150a02270000c01c2b1cc080a003700007044060541800c237
  | 7, 2, 9 => 0xc01c111200d0200370000c0460d020281dc0370000c01c0d068280800370002c03007044c40202870000c01cbd0341a0a00370000c01c1101a0c0a00370014d0d811018080a00370000c044062f0281dc037030110080a0202800c2a80002c03011018020202470000c01c1101a0b0a00370000c01c06020288280070000c04556020281dc0370000c0457b068281dc0370000c04402020281dc0370000c01c0660c1a0a0037
  | 7, 2, 10 => 0x602028108770e00370000704473020280e00370000c01c11018180c40370000c01c11018082c93e70000c01c1101a0f0a00370002c030110181a0a07770000c01c11034084a068700007044d1018080e00370000c01c0d054040a00370000c008080a0241080370000c01c1106a0e0a00370000c01c11034286380370000c01c10034080900370000c1c4111a8080a00370013203007044020200370000c01c0660c4200c687
  | 7, 2, 11 => 0xc01c063fc281080370000c044060202484c0370000704481020280e00370000c01c110a10f2080370021201c11018150a00370000c0441d018150900370000c01c06054281080370010e01c1002028208037001320b00c01c110181a70000c01c67018080900370000c01c11844080a00370000c044080a01400c2a70000c01c112481a2080370000704406020288400370000c01d24034150a0037000000301100808048036
  | 7, 2, 12 => 0xc01c110087e0a00370000c01c11550060200370000c01c11018088540370002c03007540080a04270000c01c11034080a05570000c01c660180855c0370000c01c11020280800370000704406020282180370000c01c110181a2b40370002c030070440d0207270000c01c06254080a00370000704406021530e00370000c01c1101a140200370000c0440d0207700c6870000704406054240e00370002c030070457b020287
  | 7, 2, 13 => 0xc01c0d0201800c0070000c0a411020282080370021a01c11018080600370000c044150a0821dc0370000c01c11344080800370000c01c11018088640370000c01c1101808860037000e301c11018080602370006304410018080a003700000030110840d0200360000c0440a020280900370000c01c110180800e1770002c0300704406020c370000c01c11018088580370000c01c02020181080370000c01c1101874090037
  | 7, 2, 14 => 0x704406020fe0a02370000704406020930900370000c01c0660c281080370010e04006020281dc0370000c01c0d0201a0600370000c04406020288740370000c04406020778700370000c01c115b8080904a70000c044062481a1dc0370002c0300704464020287000072f458018080a00070002c01c11018150a02370000c04469018085b00370000704406008150600370000c86c11008080a00370000c01c110181a200037
  | 7, 2, 15 => 0xc01c11018241880370000c01c11018751c80370002c03007044020a0627000070181a0a0420e00370000c01c11018080902270000c01c1101a1f0a003700007044061d80800c6870000c01c11028080600370000c01c0d0682800c2a70000704406020fa0e003700007044580180800c6870000c044060a10f1dc0370000726411018980a00370000c01e1e020281080370000704408060820e00370000c764070341a0a0037
  | 7, 3, 0 => 0x22201c11018150a00370000c01c1102028884037030110340a0202800c2a80000c01c110180865c0370000c0440d020281dc0370001116069018080a00370000c01c112c0081c80370000c01c110fc288800370000704406020153e80370000c15811034080a003700000030071003f0a00360000c01c1d0181a00c6870000c0d811008081c80370000c01c11008151c80370000c04406020c21dc0370002c03007044060a0317
  | 7, 3, 1 => 0xc01c1101a250a00370000c01c114d00d0200370000c01c11034181880370000c1c411018281880370000c044d1034081dc0370000c01c1101a240a00370013303007044060200070000726406020281080370000c01c10034040a003700132030070440d0200370022301c11018080a0037001c404406020240e00370000c01c110341a00c6870008401c11018081c803700007044064ec240e00370002c0300704406248087
  | 7, 3, 2 => 0xe401c1101897060037001a001c11018150600370000c61c110081a0a00370002c03007034080a00070000c04406020a00a08e70000c64c11018080602a70000c01c11018288a00370000c01e27018080a00370000c01c400341a0a00370001101808060770e00370014d03011008080900370000c01e26034080a00370002c03007008080a04270000c01c110199d0a00370000c01c11094080a00370000c01d2403408090037
  | 7, 3, 3 => 0x8401c113c0080a00370000c01c118b8080a00370000c044cc02028208037000073b806068280e0037000a701c11018080900370000c01c11018080a22d70000c04406294280a88e70001101808054181dc0370000c01c110180800e2c70000c01c06020288ac0370000c8a811018080a00370000704406020288a40370002c39007044060201870000729806020280e00370000003011020240500360000c01c06020d6060037
  | 7, 3, 4 => 0x704496020282080370002c01c110202820838700007044061d8080a00370000c01c0d020181080370002c03007034080682870000c04408090821dc0370000c8c011018080a00370010e01c100181a0a0037000070d810034080a00370000c04406020281dc7a70000704458018080a00370000c01c110180806043700007044065dc080a00370022f01c11018150a00370002c03007044060546870000c01c11018ff060037
  | 7, 3, 5 => 0xc01c061c8621080370000c01c110181a3080370000704406034150600370000c01c6b008080a00370000c01c11310150a0037000360441d018150a00370000c01c06020288c80370000c04406008150900370000c01c1d0181a0a00370002c030070440a0202870000c01c110181f0a00370000c044060202478c0370000c01c11018081c88570000c01c11018088c40370000c01c0d0202800d3a70000001c1003408060036
  | 7, 3, 6 => 0x704550020280e00370000c01c11022362080370006c01c11018150a00370000704458204080a00370000c01c67340080a00370000c01c110341a0a0037001e20440602028780037000070446a0202800c8570000c01c118d4080a00370000c01c110217a2080370000c01c118d0080a00370000c01c1101a330a00370000c01c11018726380370000704406020280e0b27001510b00c01c1101808700007044066fc15060037
  | 7, 3, 7 => 0xc04406022390a02a70002c03011008080a02470000c04638008080900370000c01c11034151c803700007044020203800c68700007044060541800c0070000c01c11018121880370000c01c11020d72080370000c01c113440d0680370000c01c110080800d447000115ec080a0770e00370000c01c118dc080a00370000c01c063d828108037000002101d018080a00360000c76411008a50a00370000c01c110180856c037
  | 7, 3, 8 => 0x14d0d811018c10a00370000c045b1008080900370002c03007018083582870000c01c110181530c0370000704406304280e00370000c01c0d248080680370000c01c110193b0600370000c01c11018088ec6870000c01d50054281080370002c03007660060211b70001101896020281dc0370000747011008080a00370000c8e811018080a00370000c04408508281dc0370002c04406020281dc3870000704406068180e0037
  | 7, 3, 9 => 0xc01c113f4080a00370000c01c06020121080370000c01c11018088f86870000704406020ad0e00370000c01c110181a0a07a70000c01c1176c3f0a00370002c03007044063fc2870000c044080a1861dc0370000c0440d0280809003700007044060541a0600370000c01c118f4080a00370000c01c11020722080370002c03007044060542870000c01c111a8080a08570000c01c1101a3c0a00370000c01c1101875228037
  | 7, 3, 10 => 0x1104006020181dc0370000c0447d020281dc0370000c01e440181a0a0037002430b007044060542870024201c11018080a00370010e01c11018150600370002c03007044020201870000c01e41044060200370000c01df70181a0a00370000c01c11190150a00370000c04640018080a0037000078fc11018080a0037000070440606c080a00370002c03007034080a04270000c01c11009140a00370000c044db020281dc037
  | 7, 3, 11 => 0x704402054280600370000c01d5060c281080370000c04406020289240370000c01c11034b40a00370000c01c11034540a00370000c92011018080a00370000c01e47018080a00370000c0a411018081140370000c01c110191a1880370000c918110183d0a00370000c01c110340800cb170000c01c11018081406870000c04406020d71dc0370000704458018080a00070000c04406294289140370000c01c66018080a0507
  | 7, 3, 12 => 0xc01c11018920540370000c01c064f4080a0037001490d811018080a00370000c01c11018082d86870000c044cc0181a0a00370008401c11018080a02270000c01c06068280006870000c01c1101a4b0a00370014d0d811008080a00370000704556020280e00370000c04406020721dc0370002c030070440660c2870000c01c11018a30a00370000c01c11020209280370000c01c11019cf1880370000704402020280e0037
  | 7, 3, 13 => 0xc01c02054281080370000c93811018080a00370000c01c061d4281080370000c01c060211a1080370013303007044020200370000c01c110180822885700007044062581a0a00370000c01c119340800c6870000c01c11018153680370000c01c060224c1080370000c01c11069420a00370002c01c110181a0a03870000c04406068241dc0370000c01c10020280800370000c01c11035ee0a00370000c01c0d068281dc037
  | 7, 3, 14 => 0x704402021530e00370000c01c110181a5e80370000c044f0020281dc037000e401c11018150600370000c01c110340800d4470000c01c11068286180370000c01c0d0542800c0070000c01cb0020281080370000c01e50034080a00370000c01cbd018080006870000c044060202893c037000e301c11018150a02370000c01c113300832c0370000c01c11068280500370000c01c110180846cb670000c0d80202028108037
  | 7, 3, 15 => 0xc01c111888200c6870000704406020289540370000c01c06020289500370000c01c660180800c6870002c030070440694c0870000c01c67020282080370000c01e52018080a00370000c01c110202f2080370003604406008150a00370008401c06020281080370002c01c99044060202870002c03011008080900370000c01c1101a510a0037000070440d0203800c6870000c01c11018a900c6870000c01c02254080a0037
  | 7, 4, 0 => 0x7044150a0820e00370000c01c400203f0a003700007044100181a0600370000c01c11018d300c6870000c01c11018080a0b870000c01c0d0541a0a00370000c04406960281dc0370022201c11018040a00370000c18c110180800c6870000c04408280e70a00370000c01c11018080a05070000c01d50020241080370000c01c11550020200370000c01c110182895c0370000c01c110184c0a00370000c01c1195806020687
  | 7, 4, 1 => 0xc01c1101a5e0a00370000c01de8034080a00370000c044063000800c68700007044060542400c2370000c97411018080a00370000c01c111d0282080370025c0b00c01c0d0202870000c0d811028080a00370000c01c400180800c6870025b01c11018080a02370008401c11018084c40370000c01c060682808c0070000c01c11018c155c0370000c01c1101a5a0a00370000c01c110181a35c0370000c01c1101808964037
  | 7, 4, 2 => 0xc01c11934080a00370000c01c1101808980687000073b811018150600370000c01c11035bf0a08e70000c01c082084200c6870000c01c2b034080a00370000c01c11018040600370000c01c11008083380370000c01c060341a00c6870000c01c110181a1c80370000c01c110340800e5f70000c01c11035140a00370000c01c11018080a0b670000c01c11190080900370000c01c11019281886870000c01c0d0683f0a0037
  | 7, 4, 3 => 0x704406020c20e00370002c03007044061c8627000070440824c282080370000c01c11018240c40370000c044061887700c6870000c01c11008241880370000c01c06020281088570000c19c06020281dc0370000c01c11020289880370000c01c11019670200370000c044060202f1dc0370000c01c110208200c1670000c01c116f03f0a00370000c044060205a0a003703007018080102800c0080002c0326101c11018087
  | 7, 4, 4 => 0xc01c06021281086870000c01c110181b020037000070440d020280e00370000c01c11018282a4037000070440d054280600370002904406020280e00370000c01c060680300068700011018150a0770e00370000c01c060a18e1080370000c01c060209c1080370000799011018080a00370000c01c11009942bc0370000c01e630182843c0370000c04406518080a00370000c01cbd018080a00070000c01c11019030a0037
  | 7, 4, 5 => 0xc01c119a8080a00370000c01c069a4080a00370000c01c060682800e6870000c01c116c43f00c6870000c01c110a0622080370000c01c11398081c80370000c99c11018080a00370000c01c115082800c8e70000c01c66018080a00370000c01c110080855c0370000c01c11018289988e70000c01c11020282082270000c64c11018150a02a70000c01d980181546c0370014d0d811034080a00370000c01e65034080a0037
  | 7, 4, 6 => 0x704458018082000370000c01db11003f0a003700000030110080800cb16000070453b0a0820e00370000c04408281420a00370000c018081087700c6870000c01c111cc0800c6870000c01c40018080a00370000c01c020202410803700133030070440d0200370000c044060208a1dc0370000c01e6b0181a0a00370000c01c11018d30a00370000704467018080a02370000c01c110180866803700007044061a815060037
  | 7, 4, 7 => 0xc01c112c0080600370000c01c118500d0200370000c0456e020281dc4a70000c044060207700c1670000c01c110192f1880370000c04406300080a00370000c0d811008080600370000c01c11008150600370000c01c1101a6d0a00370000c01c0d0202400c0070000c01c0d054281080370026c04406054281dc0370000c01cbd204080a00070014903011008080900370000c5f406020241080370002c03007018081c8427
  | 7, 4, 8 => 0xc04406020245740370000c01c0d0201a0900370002c03007044060201270000c01c11018541c80370000704406020280e07a70008401c11018080600370000c04406020249b80370000001c11018150bc0360000704458008080a00370000c01c11018320200370000c0441d020242080370000c01c11760e60200370000c01c112040800c6870000c01c060341a0a003700007044060542800d5970000c01c95034080a0037
  | 7, 4, 9 => 0x18701c11018150600370000c01c06020fb0a00370000c01c060682800c0070000c01c6b018081c80370000c01c060212f1080370000c01c110187c0a00370000c01c110181a0bc0370000c04469204080a00370000c044069c0281dc0370000c01c11054a20a00370000c044060a0621dc0370000704408090820e00370000c01c11018b41c80370010e01c10018083380370000c01c119bc080a00370000c01c100341a0a0037
  | 7, 4, 10 => 0xc01c111cc080a00370000c01e750341a0a00370000c01c11344060200370000c76411018a51c80370000c04406020a01c8037000070440606c080680370000c01c0d0202800c5e70000c01c116c43f0a00370000c01c116fd420a08e70000c01c0d60c2810803700007044069d0150a00370000c9cc11018289c80370000c01c110199e0a00370000c01c66018340a00370000c01c119c40800c687001320300704406188037
  | 7, 4, 11 => 0xc01c11018080006870000c01c11035942bc0370013203007018081080370000c01c1101a780a00370000c01c060684200c6870000726411018150a00370000c01c11018080608570000003007068280800360000c01c11018080a0ba70000001c11018970600360000c9dc11018080a02a70008b03007044060200370000c01c110181a2280370000c01c11018089d80370000c018080a0421dc0370001133006020280e0037
  | 7, 4, 12 => 0xc01c110340855c0370000c01c11018150900370002c03036044020202870000c01c11018186380370002c03007044020542870000c01c11018920100370000c01c06020d60900370000c044060227a1dc0370000c01c119e4080a00370000c01c11204080a00370000c01c06060621080370002c03007044061d42870000747011018081c8037000a704406020281dc037000072b810018080600370002c03007044060211a7
  | 7, 4, 13 => 0x7044063f0280e00370000c044020a06200c2a700007044db020280e00370000c01c0d020241080370000c01c11018083387a70002c21007044060202870000c01c11018ff0900370000c01c6b1a8080a00370000c044020217a1dc0370000c6801d0180800c6870000c01c11020289ec0370002c03007044b00202870000c01c06034540a0037000070440624c1a0a00370000c01c2b110080a00370000c01c110180854c037
  | 7, 4, 14 => 0xc01c11019d7a00037000074701176006020037000070447d020280e00370000c01c119c4080a00370000c01c1101a7f0a00370000704406020939f80370000c01c11034150600370000c01c11019bf1c88e70000c1c411018150a00370000c01c2b018081c80370000c01c06068282b00370000c01c1101a7d0a00370000c01d6e0341a0a00370000c9f006020289b80370000c0441d0180835c0370000c01c110181a0a0227
  | 7, 4, 15 => 0xc01d240341a0a00370000c04402020721dc0370000c26c11008080a00370000704406022860e00370000c01e85018080a0037000070440602028a102370000c01c11018c10a05070000c01c0d068040a00370000c01cee0181a00c687000070440d5dc080a00370000c01c110080827c0370000c01c0602042a0c0370000c01c11a08080a00370000c01c11a04080a04a70000701896254080a00370000c01c11018340a0037
  | 7, 5, 0 => 0x704406068240e003700000030113300832c0360000c01c0d0682800c6870000c0440602028a240370000c01c1101808a200370000c01c11018082b06870000c01c11398281880370000c01c0636c1a0a00370000c0441d0181a0900370000c01c1101a870a00370000c01c0606828108037001490d811008080a00370014d0d811018081c80370000704410018080a07a7000000300d068281dc0360000c01c1101983090037
  | 7, 5, 1 => 0xc01c115400800c6870000c01c1101808a380370000740811018080a00370000c01c6b018082280370002c03007044060a18e70002c03007044060209c70000c6801d018080a00370002c03007018281884270000c01c1102028a340370006c01c11034150a00370028c01c111a8080a0037000070d8110181500c6870000c01c1102028a2c0370000c04402020242080370000c01c11018082c86870000c01c060682800e8a7
  | 7, 5, 2 => 0xc01e91044060202870000c044067d4a50a0037000f301c110181500c68700007044062481b0680370000c04406020181dc0370000c01ce6020281080370000c0440a0202800c2a700007264110180809003700007044f0020280e00370000c0457b0207700c68700007045d8018150600370000c01c11a40080a00370000c0468f008080a02a70000c01c0d0682846c0370000c0441a0a0821dc0370000c01c11224150a0037
  | 7, 5, 3 => 0xc0440d0217a1dc0370000c01c1101808a500370000c01c3a018150a00370000c01c11018c100c6870000c01cee0181a0a00370000c01c66018c10a00370002c030070440d0542870002c03011018081dc6870002c0300704402020247000070440624c2800c8e70000c01c0d020282440370000c01c11018900a00370000c01c110180808a9370000c01c06758281080370000c0440202028a480370000c01c11008080a0507
  | 7, 5, 4 => 0x70d811018150a00370000c01c110186200d4470000c01c11018080a29670000c01c062d0281080370000c01c11018d32b40370000c01c0615028108037000070400d020280e00370000c01c11019d50a00370000c01cbd018082000070000c01d24034540a00370000c044c4020281dc0370000c01c11008080a0b670000c01c08358d20a00370029501c10018080a00370000c01c11020c3208037000110180824ca00a0037
  | 7, 5, 5 => 0x747011018281880370000704406020150bc0370000c01e99018080a00370000c26c11034080a00370000c0457b020281dc0370000704406022980e00370025c030070181a0a00370000c01c11540080a00370000c01cbd008080a000700007044061883800c6870002c03007044060212f70000c01c110340827c0370000719c06020280e00370000c01cd10341a0a00370000c04697020281dc0370000c01c116c428440037
  | 7, 5, 6 => 0xc76406294281080370000c0440625c281dc0370000c01808280281080370000c01c110220e0a00370000c01c11018bc00c6870000003002020241080360000c01c110a0623e00370000c18c11008080a00370000c0d811008150a00370000c01c115580800c6870000c01c110a031208037000f301c11018150a00370000c01c110080800c6870000c01c11a68080900370000c01c66008080a00370021a01c1101828638037
  | 7, 5, 7 => 0xc04469008080a0037001320b00c01c110180870002c03007044060686870000c01c11248082080370000c01c11018c10a00370000c01c40008080a00370000c01c11a783f0a003700007044060208a0e00370000c01c060204200d4470000c04406a74080a00370000c01e9c018080a00370000c01c063d0080a003700007044066fc930a08e70002c03011018080a07770000c01e9b0181a0a00370000c01c112c0150a0037
  | 7, 5, 8 => 0x704458018081c80370000704406a88280e00370000c01c113101a0a00370000c044060081a0900370000c01ea1018080a0037000070456e020280e04a700007044060203800c1670000747006020281080370000c04406300bc0a00370000c01c11a80080a00370000c01c11020da2080370002c030070440606062700029044060202800c23700011018150a07700c237001d929c11018a50a00370000c01c11018080a29f7
  | 7, 5, 9 => 0x2c03007018080604270000c01c1d0181a1c80370000c01c110548200c6870014d0d8110182818803700007044060a0620e00370000c01c11018c90a00370000c01c11520080a04a70000c01d90034080a00370000709c11018080a003700007044061d8081c80370002c030070440d02024700007044060201500c167000e401c11020182080370000003011028080900360000c01c11019130a00370000c01c1139808060037
  | 7, 5, 10 => 0xc01c11018152700370000c01c11834080a00370013303007044061880370000c01c11018bc0a00370000c01c11760cb1880370000c01c10018080006870000c01c110341a1c80370000c01c11558080a00370000c01c11018150a0857002a4032a3044060202870000c01d6e254080a04a70000001c111a8080a08560000c01ce9018080a00370000c01c11008080a00370000c5d8070341a0a00370000c0a411018080a0237
  | 7, 5, 11 => 0xc680070341a0a00370000c01c6b018080600370000c01c11018750900370000c01c11018080a2a770000c01d1f018080a00370000c01c11008080006870000c01c0625428188037000070440654c620e00370000c01c1103408a980370014d0d80602028108037000e304406020281dc2370002c03007044060682870000c01c110190f00c6870000c01c11018080a2a570000c01c110181a30c0370000c01c1120408200037
  | 7, 5, 12 => 0xc01c1101aa90a00370000c01c11034d30a00370000c01c11018080a17270000c01c080a0206180370000c01ca6018080a0b270000c01c112c0080900370000c18c11034080a003700036044060202808c2a70013303007018081080370009d030072f4060202870000c01c111901a0a00370000c01dd8020cb1080370000c0a4110180800c6870000c26411018080a02a70000c0d81100808090037002a80d811018080a0037
  | 7, 5, 13 => 0x747011018080600370000704406054182a403700007160060202800c0070000c01c113fc282080370000cab011018080a00370000c01c11aac080a00370000c04469034080a00370000caa811018080a00370000c1c411018750a00370000c01c1105428208037000070180854c420e00370000c01c11019d72bc0370000c0440a020281dc0370002c03007044e60202870000c76411018a50600370008401c1101808090037
  | 7, 5, 14 => 0xcab811018080a00370000c01c11019571880370000c01d48034080a0007000070447d0202800c2370000c76411018283280370000c0440d0a0621dc0370000704402020720e00370000c01c11018e00a00370000c01c11018081e86870000c01c110181a3680370000c01c110182843c0370000c01c11020183e003700007044100180800c1670000c01c11ab4080a00370000c01c11018082000070000c01c1101892068037
  | 7, 5, 15 => 0xc01c060906210803703007034080682800c2380000c0a411018080a00370000c01eb1034080a00370000c01c1160c282080370000c01c58018080a00070000c01c11018080908570000c01c11ac0080a0037000e401c110181a0600370000c01c11abc080a00370000c01c112c0f60a00370000c660060211b1dc03701c11018020542800c2380000c01c0d0682800c0070000c01c11019140600370000c01c06020ce108037
  | 7, 6, 0 => 0xc01c11018081c85070000c01ca6008080a00370002c03007044060214470014d0d811018080600370000c01c111f4080a02370000704406020180e00370002c031d9044062942870000c01c06021571080370000cad011018080a00370000c1c411018080a0857000000b00c044020202460000c0440202024188037002b301c11018150a00370000c26c11760060200370000c01c6b01ab20a00370002c030071ac06020287
  | 7, 6, 1 => 0xc04402020e80900370002c03007045fe0202870000c01c1102028ae40370000c01c11018080a2b870000c01c11018080a07a70002c01d1c044060202870000c01c0d068530a00370000c04406adc080a0037000070440605428ad80370009d03007044060206870000726411020282080370000704406020150600370000c01c11034150900370000c01c11ad4080a00370000766011018760200370000c01ca6558080a0037
  | 7, 6, 2 => 0xc01cbd018081c80070000c01c11018df0a00370003604466018080a00370000c044064ec281dc0370000c01c11af4080a00370000c044020542800c2a70000c01c11558080a0b270000701876020281080370000c046bc018080900370000c0440202128090037000070440602028aec037000071600602028108037030070080d0202800c0080000c18c110b8080a00370000c01c11018081c8b670000c01c1102028ae8037
  | 7, 6, 3 => 0x719c060202800c2370000c01d983980846c0370002c53436044060202870000c044065e8621dc0370000c01c06068285f003700007540080a0420e00370000c01c111c8622080370000c01c66018081c80370000c01c0d06828108037000070400d0202800c2370000c76411018a53680370000c2f411008080900370000c01c1176006020b670000c01c11018722a40370000c01c11034083e80370000001c1100815060036
  | 7, 6, 4 => 0xc01c113c00800c68700007044061d02800c2370000c01c1102028b000370000c01c11008082b4037001330b00c01c110180870002c03007045d8020cb7002bf03007044060202870000c04406300081c80370000c01cf9044060200370000c04406022be1dc0370000c01c113d828208037001320b00c01c110080870000c01c40018081c80370000c01c0d0682800c8e70000704406021536c80370000c01c950202800c4a7
  | 7, 6, 5 => 0x1c11018150682800c238000070440602028b1003700007044060a0310e00370000c26c11018281880370000c01cfd020281080370000c01c110181500cb170000c01c67018080a02370000c64011008080900370000704410018080600370000c01c11008082000370002c01c110180854c3870000704406022c30e00370000c01ca6034080a00370000c01c0606828b080370000c01ec1018080a00370000c01c110189f188037
  | 7, 6, 6 => 0xc018081c8421dc0370000c01c111cc081c803700007008080a0420e00370000c01c110181a090037000070d811034150a00370000c01c11034080a0b270000704458018080600370000704406020a10e00370000c61c11020280500370000c01c11b1c0d02003700007264110181a0a00370000c01c116c43f1c80370000c01c0602028b180370000704406022c500c6870000c01c1101808a180370000c0740606828090037
  | 7, 6, 7 => 0xc01c111d4282080370000c04406010281dc0370000c01c1101acb0a0037000076611c0180846c0370000c01c110341a0600370000c04406020121dc0370000c1c4110181a0a00370000c01c113c0080a00370000cb281d018080a00370002c0300704406090627002c901c11018150a00370000c01c11018281885070000001c11034150600360000c04406054a00a00370002c0300704406020ce7002c801c1101815060037
  | 7, 6, 8 => 0x7040060202800c7a70000c01c0602028108b670000726411018b40a00370000c01c2b018150a00370010e01c10008080a00370000c01c06968281080370000c01c11034082b40370008401c11020282080370000c01c11034089280370000c01c06020281085070000704406022c50a00370000c01c11a3c080a06e70000c01c1101828188b670000c0457b008080a00370000c01c1101a580a00370002c0300704406021577
  | 7, 6, 9 => 0xc01c1101808a600370000c04402054281dc0370000c0740602028b380370000c01c06022601086870000c01c115500a020037000070440602028b36cc70000c044060211a1dc0370000c01c060340800068700007044060a0182a40370000c01c11018b40900370000c0440d1e4080a00370000c01c060281a0a00370000c01c103440d02003700011008080a0240e00370000c01c11018540900370002c01c1116006020287
  | 7, 6, 10 => 0xc01c060204200c6870000c01c28188821080370000c76411018a50900370000c04406020a00900370000c26c11018080600370000c01c10018080a07a70000c01c060a0a91080370002c030070440d0682870000704406022cf0e00370000c01c11020282088570000c04469018281880370000c6801d018081c80370000c04406021cf1dc0370000c01c6b018080900370000c01e63034281880370000701808358280e0037
  | 7, 6, 11 => 0xc044020202400c6e70000c01c0d068281c8037000072642b018080a0037000000d811008150a00360000c01c110fc2800d7570000c01c1101ad10a00370000c01c11018c70a00370000704406b40080a00370000c0457b0217a1dc0370000c01cee0181a1c80370000c01c1105428080037000a701c110180800c6870000c045ae018080a00370000c01c06254150a00370000c1c46b018080a00370000c01c110209c208037
  | 7, 6, 12 => 0xc01c1101808060b6700000030070341a00c686000f301c11018151c80370000c01db10fc281080370000c01c06020281080370000c044cc008080a00370000c01c11018080a2d470000c0457b020721dc0370000c04406021281dc6870000c01ed30181a0a00370000c01c06020289828a70000c044060a18e1dc0370002c03007904110180870018d03011008080900370000c01c11018080605070000c01c1101ad20a0037
  | 7, 6, 13 => 0xc01c110688200c6870000704406056d70600370010e01c10018080a07a70025c03007958060202870000c01cbd018080600070000c01c11008085e80370000c01c11018370a00370000704406b58280e00370000c01c0602042000687000000a411018080a02360000c01ed5018080a0037000a701c11018080a00370000704406021530600370002c03011018081c87770002c01c11008080a03870000c01d243440d020037
  | 7, 6, 14 => 0xc01c1102028b680370000c01c113100800c6870000c01c11018bc1c8037000e301c11018150600370000c01c11018080a2d9700000030070341a0a00360000c01c113c0082b403700007044060203800ed870000c04469018080600370000c01c400180806003700007044061c8620e00370018d01c111a8281880370000c01c11060622080370000c01c66018080600370000c01c060215310803700007044062481b020037
  | 7, 6, 15 => 0x14d0d811018080480370000c01c116c43f0600370000c01ee0018080a00370000c01c115ec0800c6870000c044cc034080a00370000c01c11068282080370000c0441d018080480370000c01c1101808b7c0370000c01ca601828188037000070440602028b78037002dd01c10018080a00370000c01c111003f0a00370013203011018081dc0370000c01c1101adc0a00370002c03007044069782870000c01c11b6c080a0037
  | 7, 7, 0 => 0xc01c110187243c0370000003007034540a00360000c01c11310080a00370000c01c11b8c080a0037000070401d018080600370002c03007100060202870000001c58018080a00060000c01d980341a0a00370000704406020150480370002c03007044060206870301101802020280a80080002c030070442818882700007b8811018080a00370002c03007198060202870000c01c1101808b840370000704496034080a0037
  | 7, 7, 1 => 0xc01c11018ad1880370000c01c1101828b980370000c01c1101ab20a00370002c03007045b10fc2870002c03007044060202870000c044e6020281dc03700036044060202800c5070000c01c11008740a00370000c01c1101808b940370000c01c112d0282080370000c01c11150282080370000c01c115ec080a003700007044061d8080900370000001c111f4080a02360000c01c06020d627c0370000c0440602028b90037
  | 7, 7, 2 => 0xc01c110280800c6870000c01ea0020281080370000c01c1101808b0c0370000c044020682800c2a70000c01c11018080a2e970000c01c11018081c87a70000c0d811018080a0507001320b00c01c060204270000c04408280282080370000704402020930a00370000c01c06034920680370002c0300602028108777000e301c110180808c6870000c01c1101ae80a0037000f301c06054281080370000c01ee7018080a0037
  | 7, 7, 3 => 0xc01c062f028108037000e301c11018080a0237002950d811018080a00370000c01c67034080a00370000c01c2b020282080370000c044060545a0a003703007018150102800c0080000c01c1101aed0a003700007044060a18e0e00370000c01c11018080a2ec700007044024ec280e00370000c01c06020801080370000c01d980180846cb670000c01c062481a00c0070000c01c1101808bac0370000c01c0602028ba8037
  | 7, 7, 4 => 0xc01ef1044060200370000c01c110181a00cb170000c01c11808080a00370000c0a411018740a00370000c0d866018080a00370014d030070341a0a00370000c01c11018081414c7000070440d054280e00370000c01c0d0682806003700011018081dc3800c6870000c01c0602028bc00370000704402020240e00370000c01c1101828bbc0370000c01eee018080a00070000c01c060682843c0370000c044060207700d447
  | 7, 7, 5 => 0xc01db10341a0a00370000c01c11344060540370013303011018081dc0370000c01c060a10f10803700011018080a0770e00370000c01c062481a1080370000c044020202400c23700007044060212f0e00370000cbd407044060202870000c01ef4018080a00370000c04406450281dc0370000c01c06022f30a00370000c01c0602028bc80370000c01c11028080a00370000704406054283e80370002c031a007406020287
  | 7, 7, 6 => 0xc01c11190c10a00370000c01c11399140a0037000070456e258080a04a700007040060201800c0070014d04406020284b40370000c01c671f4080a00370000c01d58018080a00370000c01c11204ff0a00370000701808060420e00370002c3cc07044060542870000c01c11204150a0037000360401d018080a00370000c01c11018242a40370024301c11018150a00370000c01c1102028bd80370000c04406020284b0037
  | 7, 7, 7 => 0xc01c06020d71080370000c01c060211bbdc0370000c01c06020285cc0370000c01c110181a8640370000c01c1101808af80370000c71011018150900370000c26c11580080a00370000c01c11068280800370000c01c1d068282080370002c030070341a0a00370010e01c10018080600370000c04406650af1dc0370000c044062802800c8e70002c03007044060208070000c044cc018281880370000001c10018080a07a6
  | 7, 7, 8 => 0xc01c11018084680370000c01c11018080a03c70000c01c114600602003700000030070341a1c8036000360440602028bf80370000c01c11541830a00370002c0300704406020e570000c18c112c0080a00370000c01c1101828bf6fc70000c01d18100060200370000c01c110081500c6870000c01c06022fbbe80370000c01c06020721080370002c03007044062481a70000c01ef9018080a0037002f80300704406020287
  | 7, 7, 9 => 0x13203007044060206870000c01c11008150a0037
  | 8, 0, 0 => 0xc64c0704406020031a200003007044060a0af188038000f303007044060207200e00003007044060203d0a00380000c01c116c4060542800e00003007044064ec080a00380000c044060217a0a07700e0000300704700018080a00380000c01c11018080a2cd00e00001c1101808068280e00380000c01c11020281c88200e000032ff01c11018080a00380000c01c36044060207200e00003007018080a0821080380000021007044060202800dc00030070440d02028080038
  | 8, 0, 1 => 0xc01c06020282bc4200e0000000c01c11018080a08570000c01c1101808b5c1800e00003007044061cc080a00380000c01c11040060202800e0000300704406023040a00380000c01c11760080a08200e0000000c01c110208200c6870000c61c07044060682800e00003007045b10183f0a00380014d03007044060202400e0000300704406c0c080a00380010e01c11018080a03800e00003007044060202800f0280000c01f01044060202800e000030070440602028914038
  | 8, 0, 2 => 0xc01c11018080a30700e0000300704458018080a00380000c71007044060207200e000030070440602028c180380000c764070440d0202800e0000300798c11018281880380000c01c115200d0202800e0000300704406204080a0038000000300704406021281a1c000300704406c14080a00380000003007044060a18e00dc000300704406021b50a00380000003007044060209c00dc000000c01c060a0621080370000c01c115b806020031a200003011018080a0721dc038
  | 8, 0, 3 => 0xc01c11018082802800e0000301176006020281dc0380000c64c07044060202800e0000300704406020a5060038000000b00c01c11018081c9c000000c044060207700c6870000c01c11018081c86200e000030070440675c080a00380000c01d2404406020031a200001c11018080a0420e00380000003007044020202400dc000300704675018080a00380000c01c1101b080202800e000030115b806300080a00380000c01c11018760202800e000030070440d0202800c2a8
  | 8, 0, 4 => 0xc01c11018080608200e0004380c01c11018083380380002c03007044060542800e0000b00c01c11018080a02480000c01c118e0060202400e00003007c2811018080a00380000003007044080a08200dc000319301c111cc080a00380000c01c11018083d82800e00001c11018080a03800c8e80000c04406020281df0900e00038c0c01c11018080600380000c01c1107406020031a20003900704406020280e003800000030070440d0542800dc00031d901c11018a50a0038
  | 8, 0, 5 => 0xc01c11018084a07200e0000300704406068281c80380000c01c11af0020202800e00003007044060230d0a00380000003007044060212f00dc0003007044020202800c6e80000c04406020281df0c00e000030070456e018080a00380000c01c11018080a0ca00e00003007044060542832c0380018d01c110186a0202800e00003007045b1018080900380000c01c11018083f82800e0000300766011019940200380000c01c1101b0b0202800e0000300751411008080a0038
  | 8, 0, 6 => 0x3011018080a07700dc00030070440605428a000380000c01c11020282080312a0000331201c11018080a00380000c01c1101828bf46200e0000300749011018080a00380000c01c06650080a04200e0000300704711018080a00380031003007044060202800e0000300704406020040a00380010e01c11040060202800e000030070440602028c3c0380018d03007044020202800e00001cee04406020280e00380030e03007044060202800e000030070440602028440038
  | 8, 0, 7 => 0x7044061a8080a03800e0000000c01c11018181880370002c38c0c01c11018080a2000534070d811018080a00380000c01c11018080a23b00e00038c0c01c110180830c0380002c0300704406020a50a20000013203007044060200370000c01c11008080a07700e00003007045d80181a0a00380000c01d98044080a08200e0000000c01c110181a00c6870000c01cae044060201800e000030070d811018281880380000c01cbd044060207200e00003007044060200308c688
  | 8, 0, 8 => 0xc01c11018080a31300e0000300704550018080a0038000f303007018080a04200e00003007044066fc0827c0380000c66011018080a07700e0000b00c01c11018080900380000c01c11008080542800e0000000c01c06020181080370000c01c11018080a0031420000300704406020750a00380000c01c36018080a04200e0000000c01c11034080900370000c01c11008080a03800e0000b00c01c11018080a08280000c01c11018080a0038fa0003cc0c01c1101828188038
  | 8, 0, 9 => 0x2c0300704406020282be0006340c01c11034080a00380000c01c11c50060202800e00003007044060207200c2a80000c71007044060a06200e0000300791011018080a00380000c76407044060207200e0000000c01c110181a0a00370000c01df7044060202800e00003007044060080800c6880000c01c11018080a0032da00061c0704406020280e00380000003011008080a0030a9c0003007044020203f0a00380000c01c11018080a00308e000030115ec06020281dc038
  | 8, 0, 10 => 0xc01c11034080a07700e0000300704406021530a00380000c71007018080a04200e0000300704406054280900380000c01c11958060202800e000030070440602028c5c0380000003007044e60202800dc000300704406650080600380000c01c11018080a0001a2000c580c01c11020282080380000c01cbd018080a0030020000000c01c11018151c80370000c01c11018080a31500e0000002c03007044060a06270000c01c11018081c80351200003007044d1018080a0038
  | 8, 0, 11 => 0xc680070440634c2800e0000300704406020289800380000c01c11040020202800e0000000c01c11018540a00370000c01c36044060201800e000031a001c110180800c6880000c01c11018020202800e000030070440d020280e0038000000300704406020032c5c0003007044064a0281880380000c01d98044060682800e000a540c01c11018080a00380000c01c11018080a18e00e0000002c03007018080a04270000c01c110181a0a00312a0000300704406c60080a0038
  | 8, 0, 12 => 0xe303007044060542800e0000300704406054a50a00380000c01c11034080fc2800e0000317601c11018080a00380000c01c06021280a04200e0000300704406021eb0a00380002c0331901c11018080a20003cc0c01c110180806003800000030071ac060202800dc000300766011398080a00380000c01cbd044060a06200e00003007044060202808c0080014d03007044080a08200e000030070440d020150a00380000c01c11020280608200e0000000c01c11018b40a0037
  | 8, 0, 13 => 0xc04406020280607700e0000300704406c6c080a00380000c9f011018080a07700e0000318704406008080a003800007045d8018080a03800e000030072f406020281080380000c01c11019f50202800e000030070471a018080a00380000c01c11018150a08200e0000000c01c110180800d44700000031d9044062942800dc000000c04406020a00a00370000c91807044060542800e0000b00c01c1101994020288000000000c044020202400d80003007044060340800c688
  | 8, 0, 14 => 0x2c030070d811018080a2000031c401c11018080600380000c01e6b044060202800e0000332001c11018080a00380000c01c11034080a03e00e00003007044060202800e688002a40b00c01c11018080a2000030070440602028c7c0380000cc7807044060202800e000031a001c11018080a00380000c01c1101b1d0202800e0000000747011018080a00370025b03007044060202800e0005340c04406020281dc0380000c01c110180800c001a20000331c01c11018080a0038
  | 8, 0, 15 => 0xc01c11018150a0af00e0000b0f303007044060202880000c01c110180d0202800e00003007044060a06200c2a80000c01c116c4080a08200e000030070440602072c840380000c01c10074060202800e00090c0c01c11018080a00380000003007044066fc28239c00030070456e018bc0a0038000000b00c01c1101808061c000000c01c2b018080a00370000c76407044060a06200e0000300704406020181880380000c01c11018085e87700e000030070456e008080a0038
  | 8, 1, 0 => 0xc01c9b044060202800e00003007044020202800c6880000c01c11018080a003002000031d901c06020281080380000c01c1119c060202800e0000014d0d811018080a0037000076611c044060202800e000c880c01c11018080a00380000c01c11074020202800e0000000704406054280600370000003011008080a07700dc000300749011008080a00380000c01c11344060340800e0000300704410034080a00380000c71007044c40202800e0004380c18c11018080a0038
  | 8, 1, 1 => 0xc01c11009070202800e00003007044020202846c0380000c045b1018080a07700e0004c82c03007044060202880000003007018150a04200dc00764a701c11018080a0038000004cc0c01c110180800dc000000c01c117600832c0370000c01c11018084a01800e0005340c01c110181a0a00380000c01c110181a0a01800e00038c0c01c11018080900380000c01c0602028108030aa00003007045bc0181a0a00380000c01c11018081c87700e0000300704406020a5090038
  | 8, 1, 2 => 0xc01c110180814c2800e0000300704406020032386880000c01c11018080a32400e0000300704406020151c80380000704406020280e00312a00001c110186a0202800c238000e40300704406020031a20000b00c01c11019ef0202880000c01c11c8c060202800e000030072f411018080600380000c01c1101808108031a20000000c01c11020280800370002c031c401c11018080a20000319301c11034080a00380000003007018950202800dc000000704406021530e0037
  | 8, 1, 3 => 0xc01d240440d0202800e0000300704406020286180380002c0300704406021280a20000300704406020280500380000003007044060906200dc0003007c9411018080a00380000c01c11018080a0032ca0000300704406021420a00380000c01c11019940542800e0000000c01c11018083380370000003007019830a04200dc000300704406020282b00380000c01c115b80d0202800e00003007044060203f1c80380002c03007044080a08200e00003007044020202800c238
  | 8, 1, 4 => 0xc01c11018080a00323a0000300704406054390a00380002c030072f411018080a200003007044060202800e8a80002c03011018080a07700e000031d901c11018080600380000c01c11034080a0031a20003900c01c11018080a00380000003007044060215700dc000300704406020b40a00380000c01c11018080a04200e000030070441d034080a00380000c01c11018081502800e0006340c01c11018082280380000c01c116c4060682800e0000000c0440d020281dc037
  | 8, 1, 5 => 0x32703007044060202800e0000000704458018080a00370000c01c11018c00202800e0003cc0c01c11018150a00380018d03007044060a06200e00003007045c7020282080380000c01c11034080a11b00e00003011018080a0cb1dc0380000c01c110182818a7200e0004c82c03007044060200380000c01c110186a020031a200003007c9811018080a00380000c01c63044060202800e000030070d811018150a00380022203007044060682800e00003007044060201800c2a8
  | 8, 1, 6 => 0xc01c1101808cac2800e00003007ca811018080a00380000c01c11019940202400e0000318701c110180800c68800000030070440d0682800dc0001c115b806258080a00380000c01c11018080a32900e00003007044060a0621dc0380000c01c11034080a00308e0000000c01c1d0181a0a00370000c01dc2044060202800e00003007044060202800d4780000001c11018760202800dc000300704410018081c80380000c01c1101b280202800e00003007044062481a0a0038
  | 8, 1, 7 => 0xc68007044020202800e00003007018080a0421dc0380000704406020280603800e0009700c01c11018080a00380002c0300704406020280aa000031c401c11018150a00380000c64c07044060207200e00003007044060a0620e00380000c01c110186a0202800e000030070440602028bf80380000c01c11019bf0202823a0000b00c01c110181a0a00380002c031d901c11018080a200003007044080a0827180380000c72807044060202800e0000300704406021140a0038
  | 8, 1, 8 => 0xc01c11009bf0202800e0003cc0c01c11018080900380000c01c06020150a04200e0000300704402034080a00380000c04406020281dde300e000030070472c018080a00380000c01c115b8060207200e00003007044080a0242080380000c01c110183f0a06200e0000300704006034080a00380000c01e9b044060202800e00001c1101808054280600380000003007044081c88200dc000002c03007044060542870000c01c11018150a06200e00003007044060682832c038
  | 8, 1, 9 => 0xc044066ec080a07700e00003007046ee018080a00380000c01cbd044060542800e00003007044a4018150a00380000c01c11008080a003002000cbc0c01c11018080a00380000c01c060203f0a04200e0000000c04406020721dc0370000c01d24044060207200e0000000704402020280e00370032e03007044060202800e0000300704406055280a00380000c01c11018080a1ec00e0000318701c11018080a00380000c01c11cb4060202800e00003007040060202800c008
  | 8, 1, 10 => 0xc01c11018080607700e000031a001c11034080a00380010e03007044020202800e00003007044100182818803800000030070440602028141c0003007045d80180800c6880000c01c060202810afa00e000031c401c1101808090038000e303007044080a08200e0000300701983020281080380000c01c11008080682800e0000300704408294282080380000c01cbd044063fc2800e0000300704550020281080380010e03007040060202800e0006340c01c1101808060038
  | 8, 1, 11 => 0xc01c11018080541800e0000300704402020280500380000c01c11035bf0202800e000030070400602028108038000e303011018080a07700e0000300704406020180e00380000003007044060687200dc000000c01c11018080a0b670000c01c11019b50a06200e0000300749006034080a00380000c01d04044060202800e00003007044060202800c7a80000c01c36044060201200e00001c1104006020280600380000c01c1101994020af00e0005340c01c110180855c038
  | 8, 1, 12 => 0xc01c115ec080a07700e000030070440d0202800c0080000c01c11760060202800e0000000c01c110180800c6870000003007044281888200dc0003007044060203f0600380000003007198060202800dc000300704402020281080380000c01c11020282bc8200e000000070440d020280e00370000003007044060a0a900dc0003036044060202800c2a80000c04406020282087700e0000300704730018080a003800000030072f40602028001c00030070440606828090038
  | 8, 1, 13 => 0xc01eca044060202800e000030070440d0201a0a00380033203007044060202800e000030070456e018281880380000c01d9804406020282da0000b00c01c11018080a07780000c64c07018080a04200e0002740c01c11018080a00380000c01c11018080a22000e0000000c01c40018080a00370000c01c11008080a00323a0000000c01c11018d30a00370000c01c11018080a30900e00003007018080a042c1c0380000ccc407044060202800e00003007044060202808c4a8
  | 8, 1, 14 => 0xc01d9804406020031a2000030075b806020281080380000c01c11074060a06200e0004200c01c11018080a00380000003011018281887700dc000300749011018281880380000c01cee044020202800e0000300704406268080a00380010e030070440d0202800e00003007044080fc2800c4a80000c01c11018a50682800e000ccc0c01c11018080a00380006103007044060202800e0000000c01c060341a0a003700007044060202832c3800e0000000c04406300080a0037
  | 8, 1, 15 => 0x3007044730202800dc000300704410018080600380000c01c110182846c6200e0000300749006020281080380000c5f407044060202800e0000000c01c11344060200370000c01d98044060211b00e0000b00c01c11018080fc2880000ccd407044060202800e0000000c01c116c43f0a00370000c01f34044060202800e0000000c01c11018080a00370000c01c110181a0a08200e00003007044060a06200c68800000030070181a0a003001c000b00c01c1101808054288
  | 8, 2, 0 => 0x3007044060215300dc000300704406310080a00380000003007044060542400dc00030070440d020281080380000c68007044060207200e0000000c01c11204080a00370000c01c110180800c2305a00003007018080a04200c688000000300704406020001a1c0003007044060202400c2a80000c01c11018080a2ce00e0004380c01c11018080a07a80000c01c11650080a08200e00001c11018080a03800ecc80000c01c11018083582800e0000000c018080a0421dc037
  | 8, 2, 1 => 0xc01c1176c060202800e00003007044062942800c8e80000c01c110180d0207200e000031a001c113c0080a00380000cce007044060202800e0000300766011018080a00380000c01c11034ea0202800e0000300704406068282bc0380000c04406020281de6e00e00003007044060a06200c2380000c01c110202820803cde00003007018080a11b1080380000c74407044060202800e000031a301c1102028208038000e4030070440d0202800e000cd80c01c110180800c688
  | 8, 2, 2 => 0x31a0074060202800dc000300758c11018080a00380033603007044060202800e0000300704406190080a00380000c01c110181a5e02800e000030070456e018080600380000c01c11018081c8030020000b00c01c110400602028800000030070181a0a04200dc006340c01c11018150a0038000f303007044080a08200e000b740c01c11018080a00380000c01cee0440d0202800e00003007044060202800f3980000c01c11034080a00351e0005340c01c11018080a0508
  | 8, 2, 3 => 0x300704406020150a0030aa4000000c01cee0181a0a00370000c71007044080a08200e000030070456e0202800c4a80014d0300704406020031a20005340c01c66018080a00380000c01c117e0060201800e0000300704406022390a00380000c01c11074060201800e0000000c04406020181dc0370000c01d24044060201800e0000300704406008281880380000c01c29044060202800e0000303604406020281dc03800000031c4044060202400dc0003007044060a062638038
  | 8, 2, 4 => 0xc61c070440d0202800e000000070d811018150a0037000e301c11018080a03800e00003007018080a2601080380033b03007044060202800e00001c1101808294280e00380000c01c06034080a0030020000300704402020281c80380000c01c110180834c2800e00003007ce811018080a00380031603007044060202800e00003007044080a0622080380000c01c11018080a003bf200003007045a4018080a00380000c01c11019940682800e0000318101c110181a0a0038
  | 8, 2, 5 => 0xc01c11018080a2f700e000030079f011018080a0038000000b00c04406020281ddc000b00c01d2404406020288003100b00c01c11018080a2000000f301c11018150a0037000000300704402020031a1c000300704406020721080380000c68007044060a06200e000030070d8110181a0a003800000030115ec080a07700dc0001c11018080a0820e00380000c01c06034080682800e0000000c01c11540080a00370000c01c11018080a12d00e0000b00c01c115b806020288
  | 8, 2, 6 => 0x3007044060208000dc00030076c440018080a00380002c03007044060202846e0008480c01c11018080a00380000c01c11019bf0a06200e0000300704406034281880380000c01c11cf0060202800e000031a001c06020281080380000c01c116c406020031a20000b00c01c11018080a0688000004c82c0300704406021c00030073b81136c080a00380000c01c11018081c80323a0000000c01c11018c10a00370000c01db7044060202800e0005340c01c11018080a0038
  | 8, 2, 7 => 0xc01c110186a0207200e0000300704638018080a00380033d03007044060202400e0000002c03007044060682870000c01c110181a0a06200e000030bd04406020281dc0380000003007044062f02800dc000000c01c11558080a00370000c01c06034080a04200e0000000c01c11008080a00370000c01c1101828188030020000300704406020150900380000c04406020281ddba00e00003011018084a0281dc0380000001c11018281883800dc00030a701c11018080a0038
  | 8, 2, 8 => 0x3007044060a10f00dc00031a001c11018080600380000003007044062481a00dc0003007044063f8150a00380000c01c110181a4a02800e0000300766011008080a00380000c01c110740a0202800e0000000c01c11054282080370002c0300704656018080a20000b00c01c110180800c6880000c01c11008080a00312a0000319301c11018150a00380010e03007044060a06200e00003007045b1018080a00380000c01c0602028108030020000300704406020286d8038
  | 8, 2, 9 => 0x19301c99044060202800e00003007044060a0626d00380006c03007044060202800e0000b00c01c11018080a00380000c01c11019bf0201800e0000300704406034080600380000c0d811074060202800e0000000c0a411018080a00370000cb2007044060202800e0000300704406054040a0038000000300704406020c200dc0003007044060a0621080380000c04406020281dc030aa000030072f4110181a0a00380000c76411018080a07700e0006340c01c11018750a0038
  | 8, 2, 10 => 0x14d03007044063042800e000030070440d0202800c4a80018d0300704406020282160000b00c6800704406020288000000300704406020281e9c000300704406cfc080a00380000c01cee044060a06200e0000000704406020150600370000c01c06020281080323a0000333e01c11018080a0038000f301c11018080a03800e00003007018080a04200e8a80000c01c11018080600300200001c3604406020150a00380000c045d8330060202800e0000000704406020180e0037
  | 8, 2, 11 => 0xc01f43044060202800e0000300749011018080900380000c01c11018080a34200e00003007045d8018081c80380000c01c11018080a003b3200038c07044060202800c238001c401c11018080a03800e000030070440671c080a00380002c0300704406034080a2000d040c01c11018080a00380010e03007044060201800e0000300772c110180800c6880000c01c11018150a00308e000030070440602028d000380000c01c1101808bec2800e00003007044060201a060038
  | 8, 2, 12 => 0x3007044060682400dc000000c01c11018081c80370000c01f44044060202800e0006340c04406020281dc0380000c01c11018080600323a000030070440602028718038000000300704406020d700dc000000704410018080600370000c01dcb044060202800e0000300704406020181080380021a03007044060202800e00038c0c01c11018080a02380002c030070440602028002000030070186a020281080380014903007044060202800e0005340c01c11008080a0038
  | 8, 2, 13 => 0xc01c11018080a00356600003011018080fc281dc0380300704406034080a0030aa4009b00c04406020281dc0380002c03007044060202823a0000b00c01c11018080a20080000c01d98044060207200e0000301101808054281dc0380002c03007044060202810a00003011018080a0770e00380000c01c11018080a2d700e0000300704406021790a00380000003007044f00202800dc00030070440d028080a00380000c01c1101808208031a200003007044066ec080a0038
  | 8, 2, 14 => 0xc63c07044060202800e0000319301c11020282080380000c01cae044060202800e0009702c0300704406020288000000300701808108031a1c000000c01c11018082280370000c01c11018080a34700e0000300704406020282080380000cd1807044060202800e00003007018080a0721080380000c01c11018080a20a00e00001c11018080a03800c2a80000c01c111ac060202800e000030070440602028d140380000c01c066fc083582800e00003011074060202800c2a8
  | 8, 2, 15 => 0xc01c3604406020031a200003011018020202800c2a8000e403007044060542800e00003007044060a06200c4a80000029c07044060202800dc005340c01c11018081c80380000c5f407018080a04200e0000300704406021780a00380000c01c11d2806020031a20000334901c11018080a00380000003007018080a04200dc00030070440602028d200380000c01c11018080a11a00e0006340c01c6b018080a00380000c04410018080a07700e00001cbd04458018080a0038
  | 8, 3, 0 => 0xc01c36044060202800e0000300704406020390a00380000c01c11018080a2fd00e0000b00c01c11018080a07280000c04406020281dc031a20000300704402020280900380000c64c07044060682800e0000301107406020281dc0380000c01c11d28060202800e00000000030070341a0a00360000c01d98018080a04200e000030115b806020281dc0380000cc6407044060202800e00003007044060202800f4b80000c01c11018080a15d00e0000300704406020289b8038
  | 8, 3, 1 => 0xc01c11018084a0031a20004c80c01c11018080a00380000c64c07044062d02800e0000318701c11018150a00380000003007044c40202800dc0c01c11018080542800c0090000c0440602028d347700e00003007044060202400c8e80000704406020150a03800e0000002c03007044060206870034c03007044060202800e0000000c01c11018080600370000c044060202846c7700e00003007044061a8150a003800000030070441a0a08200dc0003007045b1018081c8038
  | 8, 3, 2 => 0xc64c070ac060202800e0000b00c01d98044060202880000c01c11018086442800e000030070440602072d000380000c01c11018084a02800e00003007044060202808c2a80000c01c11018080a34f00e0005340c01c06020281080380000c01c06020280604200e0003cc0c01c11018083e80380000c01cbd04406020031a20000b00c01c11018081c8038000000b00c01c11018080a1c000000c01c115ec080a00370000c01c1101808d382800e000030076601101808060038
  | 8, 3, 3 => 0x4406020281dc3800dc0001d2404406020280e00380000c76407044060202800e00003007044060202800c598000070456e018080a03800e0000000c01c11028080a00370000c01db1018080a04200e00003007018080a0426d80380000c01c11760060542800e00003007044060202800f5080000038c07044060202808dc00031d901c110180800c6880000c01c11018080a02000e000030072f411018080a00380000c01c11034082942800e00003007044060202800d758
  | 8, 3, 4 => 0x2c03007045b1018080a200003007044060207700c6880000c01c06022fb0a04200e000031e201c11018080a00380002c5340c01c11018080a20004380c04406020281dc0380000c01c11020282098600e00003007044060202800f5180002c03007018080a04200e0000300704440018080a00380000c044060201a0a07700e0000300704466018080a00380000c01cbd044060202800200003011018080a07700c0080000c01c11018080a0035120000000c01d980180846c037
  | 8, 3, 5 => 0xc01c11008150a00370000003007044060211a00dc0003007044060203f0a00380000003007044060201200dc000300704406020281dc038000e403007044060682800e0000000c01c06020721080370000c01c11018080fc031a20000300704406020724680380000c01cbd044060208000e000030070446a02028208038
  | 9, 0, 0 => 0x3900c01c11018080a003803007044060202810803803007044060202800c0080300704406034080a0038031a001c11018080a00380300704406008080a00380000c01c110181a0a003703007044060202800c23803007044060202846c03803007044060202800c6880000c04406020281dc0370300749011018080a0038030070456e018080a00380000c01c11020282080370319301c11018080a00380300704410018080a0038
  | 9, 0, 1 => 0x300704406020282080380000c01c11018081c803703007044060202832c0380b00c01c11018080a003803007045b1018080a00380000c01c11008080a00375340c01c11018080a00380300704406020280600380300766011018080a00380000c01c11018080a003703007045d8018080a00380000c01c110180800c6870300704406020281c80380318701c11018080a003803007044061a8080a003803007044060202800c8e8
  | 9, 0, 2 => 0x3007044060203f0a00380300704406020281dc038031d901c11018080a0038030072f411018080a00380300704406021280a00380002c03007044060202870000c01c1101808060037030070d811018080a00380000c01c0602028108037
  | 10, 0, 0 => 0xc01c11018080a0037
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 34
  | 4 => 44
  | 5 => 54
  | 6 => 74
  | 7 => 84
  | 8 => 94
  | 9 => 84
  | 10 => 74
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 128 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 10 0) :: stateWires n (ids >>> 10)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xffc0007fff00fffe07e3c78f001f9f9e0f3cfc000000000003c0001f8000000000000780fc0ffffffffffff00000003c000001f801e0f00fc0000000000003c07e0701fc03f807f8000000
  | 0, 1 => 0xfcee07e007edd0001f9e003cfc00f0000003f3c0079fffffffc000007ffffc00000007edbf30f01ff8000000000001e0000fc0000000000033fbfe00cc03bbc717987baffc
  | 0, 2 => 0xfffffffffffff0fe07e0066dd00000000000006601dc0000003dd7e070ffffff81ff87c3fc000336ef800f3cfefff800000000000199dc00380fe01fc03fffe07fff01fc00000007fc0fc0
  | 0, 3 => 0x1980770000000f01f800066dd0000019903203800001fc0003fe001ff000003f80007ff703f00336e800000cfeff80000000f001e61e03ff000c1a000000333be000019b74000006677c80
  | 0, 4 => 0xe03f80000000ffeff80000000cdb78599df2c878000003f003c1e000000000336d806677032ffffff8000000000001ffff00fffffe00000000000019b6c03f3b81fffe1ffffff8187ff0c0
  | 0, 5 => 0xffcc917fffff33106fe3c0000000001e0f00fc00000198000333b8190000000000007ffffffe03f807f00ffff8007fff8000fffe000000003ff0001fffc03fff8000019b7736de56677cb2
  | 0, 6 => 0x7800f30f00079ff8000000001fffc00000f000000003c0079f8000003c00000780ffc00336ee000c2ccef960000000fdb6019fdc0fbfffffe1ffc33c3f801801e3400007e7834f3f
  | 0, 7 => 0x18007000e0f00071e7800600000019180030c86600000000003dd0007fe03bbfff80000000000000000000000000000078000001f9fe03ffc6001c000000001c7800000003fffff800003f
  | 0, 8 => 0x66db00f00007e000000fdb7e79fdfff80000019b6c0333b800001e0000007e780003fe03feeff00ff00000003f80ff01fe0000fc00000fdba000003ffbfe0001e003c007fff80fff
  | 0, 9 => 0x30000000c8f00187e3c000001f801e0f00ffff3245fffffcc0401f8cc03b8000000038f0000336e800000c0698003c78f001f9f8000000000fdbbfb6ffc000000001fb740007e7e77fbf
  | 0, 10 => 0x18000000e000f07007fff8000000001fffc0fffffffe0003f00000000c00383c707987b8ffc0000007800000f00079ff8000ffffe60000000000001fb6c03ffb81fffffffffff800000000
  | 0, 11 => 0xffc0007fff000f00078000000f001e6000000000f0000003f3c0079f8c1e3800007e7838f3f00336e8000000f01f81ff8000fffe001ee80006601dc0000000000007fffffc000007fc0fc0
  | 0, 12 => 0xe03f807f00ffff81f81c07f00fe0001ff03ffc00cdba03030333be580f1e3c007e00783cf3fffc0007f0000fffe07fccff110e3a19e11400c000001ffffffffffffffffffffffff9988fff
  | 0, 13 => 0xffffff800000f0780003c000001f80000000000000019b6f2b33b8197fffffc0007e7ffffffe03f800000fcff81ffe3c78f0000001e0f3c03ff0001fffc03fe001f8019b7736de50000000
  | 0, 14 => 0x3fff8000ff0001f803366ff0000019ffff006601dc0383c03dd7fe0cc03bbc717987bafc01e3c7800fcfcf07807fff992232486a6620d37ff000003f003fff81f8320047c0ef98785ffc
  | 0, 15 => 0xe67f88f8e2f3f08a078300000f1c1e61ee3ff078f1e003f3f3c1e7800c003800000007b8fc000000060c200ccee061fffffffe01fe0000003ff0001fffc03c0001f801e3c00007e7800f3f
  | 1, 0 => 0x1e3c7800fcfcf078000000000fffffe0003ffffffffe03f3f00000007fffc00000007ffffc01980000000000f75f81c3870ffe06061f0c30078f1e003f3f3c0079f8019b7736de56640cb2
  | 1, 1 => 0xffc0007fff0000700783300eef1c5e6000000000cdbbfb6fec3c07fe00003fffffff800003f00000066db00ffffffe0066dd01b19199df2c87801c003f003c1e79f8000003c00798780ffc
  | 1, 2 => 0x19807760c2c20f75fe1ffffff000001e0f3c0380fe01fc03ffc0079fffe6488f9e9e998834fffffff8000000f75f800066ddfdb7f79fdfff87f01fffffffc01f81f8000003000610780ff0
  | 1, 3 => 0x336ee6dbca0c65961c00000fe0001ff03ffc7f01fe03fc03ffffff801834336de46677c32e000007fdb00ffee07e006600fc01f79f03ffbfffffe000003fff8000cc03b80000007ba000
  | 1, 4 => 0xffc077000000fffff81c00000fe01e7ff03ffc660001e388003dd01e0fde3f807e7e7fbefff19807778e2f300700783c78f001f9f800e3c00000001fffc0333b81fffe0003fff8007ba03c
  | 1, 5 => 0x6660c2c20c65961c07fddfe01ffffdfffc00cc019b6f2b33be59701fc03f807fe640cb200306800d8c8ccef865fc07f0fff8061ff030399fe23ffffffc2281ff01fc000007e7fc0fc0
  | 1, 6 => 0xe03f8000ff00ff81f81c07fddffb7fe0000003ff0000000003ffffe00cc03bbc717987ba03cffc0007f0000ff8007fff80eeffffe600000000000019b6c000000000f1e3c00007e783cf3f
  | 1, 7 => 0xf0f001e7fff81223248020620103fffffffffffffe07ff8cc03bbc71798038f3cffc00000fc00fffe001ffff00fffe00000000000cdba00000333b800701fc03fedff8000000
  | 1, 8 => 0x7f00ff0f01ffe0066ddcdb79418032c06001c00383c03dc7fe0f1834007e64783cc3f00336ee6dbcaccef9000066ddcdb79599dc0c86601dde388003dd7fe7fe0003fff80783c03f
  | 1, 9 => 0x1fc07f80ff000f7ff800066ddcc019599df2c8000001fffffc3e187f8f0000337f807e7f03f00306800d8c8c069865ccffff0e3bffe117f0c6001c1e383cc3c07fe001e3000607e7830f3f
  | 1, 10 => 0xffffff9924ff3311f9bc07f00fe01fe1e03ff387c3a46763270da6390000003fffff8780fff19800078e2f30f75ff80078000001f80003cf000fdbb9b6ffbf3bfdf801e0000007e7800f00
  | 1, 11 => 0x19807700e2000f75f80000000f185e61ecbff380fe01fc03fc3c07e0000000336d800632030183c7000e0fcf071e7e0000cccdb78599df2c800f0000003f3c1e79ff3203b838ef9f845fc3
  | 1, 12 => 0x1e000000fc0000700780078d001b1f9e0d3cfc0000019b6c0333be597ffffff36de57fffff2fffffffffffffffff803c60d001f801e0f30fc7fcc4598932b3246590000003c00798780fc0
  | 1, 13 => 0x336ee600ca0000001f37feeffc5ffffebffc00cdbb9b6f2b0006197fe0003fff800000fc000000066db00c068064007800000001e003c00000001e003cffc07ff8c0000007000003803c
  | 1, 14 => 0x3f6ee6dbcafceff643300eef001e61eebff000cdba00032333be59701fc03f807ff80003ffffffff8e2f3ffffff8006000cdb79199df0cb99fe227cf4f7c228078f1e00007e7e783cf3f
  | 1, 15 => 0x19807778e2f30f01ff9fffffffffffe1eebf007f01fe03fc03c1f81f8000003c71798780ffc003c007800ff0f01ff80066ddc1858599df2c00000019b6c03fff81ff0e0003f818007c3000
  | 2, 0 => 0x1e0000000000f078001ffffff01f800000000000fffe0003ff33bfe07fe0003c71007fff03c1fc07f8000000f7ff81ffff00000001fffc000000199e30bcc3c07fe0019b74000006677cb2
  | 2, 1 => 0xe03f8007000cf080007fffffffe01ffffffffffffffffc00000000007fe648bffffffffffff00336efedbfb00000003f80ff01fe01ff03ffc78f1e1fc0c0fc1e780733fc4438e867ffffff
  | 2, 2 => 0xe033007f00caff8197e3c000001f801e0000fc00cdba1b6c2303b8010000333c617987b2ffc19807778e2000f74078007edd000001f9dfe03ff0001fffc03fe000073ffc7ff8f87ffc70c3
  | 2, 3 => 0xe03f807f00ffff800003c78f001f9f9e003c000001980000003d97e0701ff74000007ff7fc00033006600cacc81965ff80003248006620034000001ffffffffffe0001fb77f6dfffff7fff
  | 2, 4 => 0x3fff800000cceff803c7efd01f9f9e0f3cff9f0e3ffc7c0c3e38607f1ffc3ffe7ffffcfff00336e992435ccef91bffffff0000001e03f03993201fffffcc0001ff01fc03f80007fc0fc0
  | 2, 5 => 0x336ee6dbcac0698640060d0cdb79180d30c800fffffffffc0007ff801fffc0007f803ffc000336ee0c200ccef960330000f1c5e61ee80f0000199830b083d97f87fffffffffffe677cb2
  | 2, 6 => 0x7f800000fffffffffff00000001ff03f0000fffffffc000007ff801e00336dfe7e77f3fffcc91192435ffffffe0066ddcdb795ffffffc00cc0000000333be40001fc44000067ffffff
  | 2, 7 => 0x198077000000cffff800000cccdb784000000380fe01fc03ffc007800fe000007f80783f03f1980777fffff0f75ffffc7ff0fff9fe000000000cdba000003ffffe07fffffc000007fc0000
  | 2, 8 => 0x3c000000fc0000001ff8000fffe01e0f0003f8fe01fff3ffffe7ffffe6488c921a8000000ffffff9924ff00000003c78f001f9f800e3cf000019800000333be407fe648bc927b9f88ffd
  | 2, 9 => 0x1e038780fc03f0781ffff80000001fffffc003fffffffffc03ffffff8019b7736d80000000000336ee6dbcacfeffe40066ddcdb7946620d37fffffe03f003fffffffffffffffffff800f3f
  | 2, 10 => 0x336ee6db00ccef9643c00e001f9e1e0f3cfffffffe6493fc0c47e00019b7736de57e77cbf00336effffffccef97e0f781ef03c1ffe1830c00cdba000003ffffff8ffe3fc07ffe783ff3f
  | 2, 11 => 0xe000007fdb00ff8007fffffff000001e1fc0007ffffe03fffc01ffe00c00383c007987b8ffc00336efedbfbccef9643f80ff01fe0000fc0ffff0000000000000000701fc00000007fc0fff
  | 2, 12 => 0x336ee6dbfacceff7dc3870ffe0607e0f3cfc6601dde38bcfc22801fc21f843f0f80079f3cfe3ff8000000fff9f800060d0cdb79199dc0c860f1c00383f001c79e000000006c00783403f
  | 2, 13 => 0x306866dbc80000001ffffffffffffe0f3cff870e1ffc0c0c3e187f800000336d8066400320000000000fffffffffff8000fffe0066200ff80fe01fc03fc01f800701fc03f807ff84003f
  | 2, 14 => 0xffffff800000f001e01fff800fffff9ffffcfc7ef1fde3fbfc0000000fe03fc07fff803f000ffc3ff87ff0000fe001ffff00fe01fe00000007e01dde3fbcc3dd7fe0fffc0007fff803ffc0
  | 2, 15 => 0x19807778e2c20f75ff83300eef1c5e61eebff3ff01fffffc03fff81f8fe000007f80003f0001e3fff80fcfff079ffe007fffcdb7ff99dffcbfffffffffffc3c07fe0000000000780000f3c
  | 3, 0 => 0xfffc787ffffcffffe7fc00700fe00061f00303800001fc03cc3c07fe733fc4438e86787f0031fc07ff8fff30f7fff80066ffcdb7f799dffcbff0001ffffcfffffff8cc03bbc717987ba000
  | 3, 1 => 0xffff807f00fffffffffccff11000001e114003fffffe03f3f3ffffffffffffc000007ffffc018007678e2f30f75ff9ffffddfffffe0000003870e1ffc0ffc3e1860701ff7736de57ff7ff2
  | 3, 2 => 0x336effdbffccef97fccff110e3a01e11400c78f1e003f3f3c1e79f8cd9bfff7dfde7ffffefffffffffffffffe07e0066ddffb79799df2cb80ffbbff6fff33be59701fc03fedfffff7fff
  | 3, 3 => 0xffffffff00ffff81ffe03000ef005e61e0bff06601ddffffcc3dd7fff01fc03f80007fc003f19807778e2f30f75ffe007fffcdb7fe0003f006601dde38bcc3c001e701ff77fedfffff7fff
  | 3, 4 => 0x1e3ff800fcfff079ffe007fff0001ffffffffc6601ddfbefec3dd7ff701fc03300657fc0ff2ffc387ffff03fffe1ffc3870ffe0607ffffffc78f3e403f3f7c1e7bfffffc03ffffffffffff
  | 3, 5 => 0xe67f88871d0cf08a07e3c000001f801f9fc0fc78fffe03f3ffc1e79fffffffffffff800000000336efedbcacfef97c3000e001c1e1e0e3cff800001fc03cffe001f8019b77301816677c80
  | 3, 6 => 0xf9bff7000000fff5f803c00f001f80000f000399ffbb9f7f3bf3be59801984430c8460450021e3c000000fcf079e7e000000cdb79400000c87ef1fde3fbfffdf7ff8f1e3c007e7e783cc3f
  | 3, 7 => 0xffffffffffff0f75ff83f7eff000001fffff006601dde38bcc3dd65e0f1e3c3c7e7fffbcfff19bffff8e2ff0f75ff80000ee0001e60003f007f01fe03fc0001ffe070e1c3ff818187c30c0
  | 3, 8 => 0xf9c3f7ffe3f30ff7ff803000ef004061e08303870e1ffc0c0ffe3861fff9b77fffe57fffcbf1e3c7800fcfcf079e7ffffffffffffffffc003ffffdc000003ffffe0701fc03f807f87c0fc0
  | 3, 9 => 0xffcc910000003310680000000000001fffffff99fe221c7433c22fe1ffe0003fff807fff03fe03feeffdbffff81fffff80eeffffe7fffc0fffffffffffff00000007fe040bfff80ffff07f
  | 3, 10 => 0x19b37fe6dbcacffffe43f00fef1fde61efbff06601dde0080c3dd7e00cc03bb0610007baff0003fff80ffff0001f81ff8000cdfe01fffc0ffffcdba000003fffe400019b7736de56034032
  | 3, 11 => 0x6000c20c01961ff9922fffffe0000003fff1e1fffff0000000701fc03f807fffc0fff1f807778fef3ff7dfffffffff000001fffff03ff01ddffffcfffffff8f1fbf737fff7e7ffbf
  | 3, 12 => 0x7fffff00000783c78f001f9e1e0f3cfc78fdfa000003f3ffc07ffe3c3ffffe783cf3f003c780000fc0001e01ff8000fffffffffc0fffff1e003f3f3ffff9f8000003fff80000003f
  | 3, 13 => 0xf079e7e3300ee0001e01eebff000cdbb9b6f2bf3ffdff0e0408c80008180040ffffffffffff0071e780066ddcdb795811400800cdbb9b6f2bfffff9701fc03fffffffc0fff
  | 3, 14 => 0xf9bff77f00fffff5fffff872ffe4e061f2c303ff01ddffffcc3dd7fe001fffc0007f8000fc01fbc7f000000ff7df81ff80223248626620d3400cdbbffffffffffff8f1e3c007e7e7ffffff
  | 3, 15 => 0x6666db00ccef9643c000001f801e0f3cffff0001fffc03ffe01f8f003c007e00783c03fffffffffffffff8007e007fff0001fe0000003ff0000000000cc40000f1fbf407e7e7e7ffbf
  | 4, 0 => 0xe67f88871d0cf0080063300eeffc5fe1eebffc6601dde38bcc3dc7fe001f803f007fffc0fff19807700e20000740003ff8ff01fff9e0f3cff870e1ffc0c0c3e18000000000000006677cb2
  | 4, 1 => 0x19807778e2f30f75ff83c78f001f9f80003cf000fffe0003ffc007ff8cc03b80707807bafc019807778e2f30f01f8000000000000000fc003ffffff9bfff80000000cc0383c717987baffc
  | 4, 2 => 0xffc0001924000000001ff992232006a6620d3400ffffffffff33bfff801fb7736dff7800f3f000c910000350000681ffffffc18585fffffc078f1a003f3f3c1e79f8fe008bfffff800803f
  | 4, 3 => 0x19807778e2f30f75ff83c78fd01fff9e0ffcfc00ffba0003fc0007e00019b7736de50000c80fffc787ffffcfffe07fffffff0e3a19fffff0fff3244049010c04000ffe6488c921a998034d
  | 4, 4 => 0xe03f807f00ffff81fffc07f00f001e7ff03ff06001c1e383cc01c79e0cc03bbc7179863afbcfffc7f000000fffff81fffffff001e7ffffff387001dfc0c0c3e18607021c04380800041000
  | 4, 5 => 0xfffc78000000ffffe003c78f0000001e0f3cfc7efdfffbfffc000000001ffff36dff80000001fc07fffff03007e001ff8000ffb601fffc0fc000001fffffc00001ff33fc443ff867845003
  | 4, 6 => 0x1e006000fcc0f07987e00060dcdb60599dc2c878f1e00003f3c1e7800f1e3f807e7ff83cfff1980776000c20f75fe03f80ff01fe001ffc30000cdbb9b6f2b33fe597fe0003fff81ffff03f
  | 4, 7 => 0xffc077000000fffe001f37feeffc5fe000000079f1e203f7f3c1ef9f8cc03bbc7ff987baffc000000000000331069bff8000fffe01fffc0cbfffffffffffc3dd01e0f1e3c337ffe7e7ff3f
  | 4, 8 => 0xe03f807f00fcff81fffff80eefffe01ffffffc00fe2200003000000070ffc3ff81ffffc3fffffffff800000ffffffffffff0000001fffff0000cdbb9b6f2bffbfffffe0003fff807fbe03f
  | 4, 9 => 0x3fff8000fff08bf87f30000fff601fffc0fc78c1a003f323c1e01f800037736d80667703219807778e2f30f65ff80006ddcdb60419dc20000fdfa0003f80007c07fe0003fff807fff03f
  | 4, 10 => 0xe67f80071d0cf08a006000000000001ff03ffc000001ffffcc00001f8fc03f807f00003e00000336ee6dbcacfffffdc07f00f001ffff03ffc6601dde003cc3c07fe7f1ffc3ffe7ff83cf3f
  | 4, 11 => 0x3f6ee6dbfe0000000000000f001e61eebff3ff0001fffc03fff81e701fc03f807ffffffffffffffffff00fffff803f80fff1c5e61effff000cfbf9b6f2f33be790cc03b80007987bafc0
  | 4, 12 => 0xffc0117fff00fffe07e000000000001e11400ff8ffe1fc03ffffe7fffcdfffc000007ffffc0e67f88ff1dffff8bfffc39f2ffe066e1f0cf0000cdbb9b6f2bfffe5fffffffffffff803f000
  | 4, 13 => 0x1e3c0000fc00f079e7e007f000001fe0003f00000199e003cc3d97fe7fffffc0007ffffffc0f980777fe2f3fff5ffe3c78f001f801e0f00ff80fe01fc03ff3e07ff7000003f80000000000
  | 4, 14 => 0xffff807ffffffffe07fff992232486a0620d3066f1dde38bfffdd7ff8cd9bffc7179e7ffffcffff88ffff0cfffe07fcc80000e3a01e11400c00f1a00363f3c0079f80003bbc00798780ffc
  | 4, 15 => 0x19807778e2f30f7fff80066dd00000018cb2006601dde38bcc01c780701fffff807fffc0fffe00386ff03030f861800066dd00019599df20078f1e003f3f3c1e79f8cc03b8070780038f3c
  | 5, 0 => 0x19807ff8e2f30f75ff80066ddfdf7f799df2fb80fe01fc03fffe065f800000000000000003f00336ee6dbca006e0003c78f001b1f9e0f3cffffffffffffffc1e7800000330000000632c80
  | 5, 1 => 0xfffffffffffff07807e0066ffcdb79599df2cb870e01fc0c0c3e18607fffffc07e7e7ffffc0e1c387ff03030f801803f80ff01fe00000000000fffe0003fc0007e00019b7736de56677ff2
  | 5, 2 => 0x3f800000fff001ffffffffffffffe0000003fffffffc0003ffffffffe6488c9200198834d00330066dbca000000000070f0000060000300000000000003ffbfff8f1e00007e7e783c03f
  | 5, 3 => 0xfe3ffeffffff00000003f78fef1fdfe1eebff3ff000003f003c1e01ff019803f807dffc0ffff83ff07fe0fffff1ffe00780001b1f9e0d3cff80fe01fc03fffc07ff8000003fffffe67703f
  | 5, 4 => 0xffffffffffca0000000007eddcdb7fd99df2cbffffddfffffc0000007fe0003fff807ffffff000000000000fffe07e3300eef1fdfe1eebfff80fe01fc03fffe2fff8ffe3fc07e7e783ff3f
  | 5, 5 => 0x1e3c7000fcfcf079e7fff8000fffe01ffdc0fc7ffffe03ffffc1ffffffe0003fff807fff0ff1e3c7800fcfcf0fbe7fff8000fffe01fffc0fc000181e303cc3d87fe7fffffffff807fff03f
  | 5, 6 => 0xffc0007fff00cffe07dffffff00000199df20078f1e003f3ffc1e79fffe0003fff807fff03ffffffff8e200ffffff80000000001e01e03ff380ffa1ff63ffffa7ff8f183c007e7c783cf3f
  | 5, 7 => 0x1fc011002400ffffffe007fffcdb7ff99df2c800f00003f3f3c0079f8f19b7737fe57e7fcbf003f88ffffff000007fc00000fe00001f00003ff0001fffc003ff8007fffffffffff8000000
  | 5, 8 => 0xfffc911924fdf311efe3f80ff01f80000fc00066cdfe0000003dd7e00000003fffff800003f00336effffcaccef97e0c8011003a00001400380fe01fc03fffe07fe70c1c3bf810187c20c0
  | 5, 9 => 0x336ee6fffeccef97e0000ff0000000000003fffffffffffc00001f8000003fffff80000001980777fe3f30f75ff9ffff00ffffffff03ffffffffe0383c3fffffe7ff9b77fff807fffcbf
  | 5, 10 => 0xffffffffffffccef9003300eefffffe1eebff380fe01fc03fffe07fffffffc3fffff8000000f9bff77fe2ffff81ffe3300ee01c0001eebff0660001e38bcc3c07fe7fffffc0000067fffc0
  | 5, 11 => 0x336ee6dbcafcef966000000ffffffe1140fffffffffc03ffffffe00cc03bbc717987baf3c183c0000e0fcf071e7ffffffffffffe1ffff03fffffffffffc0040000019b77fffff8000000
  | 5, 12 => 0xe03f807f00caff81fffccff11fe3e1fe11400fff32446490d4cc41a070ffffcc807f8180fc000306800d8c8f06987fffffff000001fff3f0000cdbb9b6fff33be59701fc47f807fffc0fff
  | 5, 13 => 0xe67f88861908f08a005ffffffffffffff03f007f01dde39bcc3dd7fe7fffffffffff8000000ffcc9118203133106983f80ff01fe0000fc003ffffffe3fbfc0000000000003c00798000f3c
  | 5, 14 => 0x1fc0110024000010001c3870ffffe061f0c300000000000003fffffff01fc03f807fffc0fffe03f807f00ff0001e783f80ff01fe0000fc003ff0000649003fff81f8fe03fc07f80003a000
  | 5, 15 => 0xfff3007fffcaffff97e0000000001fe0000003ffffffffffffc22801f33fc4438e8600000001ff37fe6ffcaccff9640000dd01b60000dc00381fe03fc07fffe0fff8000000000007ffffff
  | 6, 0 => 0x1fc07f800000007e000000000f1c5e600000f066cdddfb8bef3fd7ff0cc0383c717807baf3c1e3c7800d8c8f079e65ffffffcdb794000000380cdbbff6f2bffbe5f8f1fbf736de57e7ffb2
  | 6, 1 => 0x1f81fffffffdf7f7ffffff80000000000003dd7fe0019b74000650000c801980777efbf3cfffffdff7ffefffdfffffbffc00fffe0000000007e00c183c007c7c603cf3e
  | 6, 2 => 0xe1c3878000000f86181fffffffe0607fffff0007001e000c000018000f1e3f307f7f7e3efbf000000192435000001bffffeeffffffffffffc7ef1fde3fbffc1e79f8cc03bbc7179fffffff
  | 6, 3 => 0x71d0c0000007ffffffffffffffff2ffffffffffffff3fffff7fe03bbc7179ffffffc18337ee6fbfaccfff7c3f0000f1fc01fef80fc000000000003ffffe07ffffffc717987baffc
  | 6, 4 => 0xffffffffe2ffffffffffc7ff0fff9ffff03fffe6ffffffefffffffff80000000000007c30c01fbc7878fefcff7de7ffffffff1c5e7fffff006600446080c40c41a67ffff77ffffffffffff
  | 6, 5 => 0xffffffffffffffffffffffffffffffffffffff800000000003fe00000fdfbfff7ffffffffff19b37ffefbfbccef965fc78f0fff9f9fff3cfc78f1e003f3f301a6190cc0003f7d8067ff03e
  | 6, 6 => 0xe1c387ff03030000001ffffffcdb795fffff03fff1e1fffc03ffff9ff01ff33fe17ffff2ffffffffffffff3fffffffffffffffff95fffffffffcdbb9b6f2bfffe59701e003f807e7fc0f3f
  | 6, 7 => 0xf9bff77fe2ff0f75ff9ff80e0ffffe1ffffcffffffff9b6c03fffff97fffffffffffffbefffffffffe6fffefffffffffffffffffffffdfffc66cdfffbefec0000007ffe3fbffffffffffff
  | 6, 8 => 0xffffffffffffcc81965ff80ccffff85ffff2fffffffffffffc3196587cdfc03ff17ffffaffffffffffffffffff5ffe3c18200048686020c37fffffffffffffffffff006400c801a998034d
  | 6, 9 => 0xfcfc000007fffffffcdb79599df2cbfffffffffffc0007e07ffffffffffffffffff1e3c7800000000000003c7efdcdfffde0f3cffffffffffffffffff9fffe0003fff806677032
  | 6, 10 => 0x3ffffffe38bcc0000000c00380070780000000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffea4cffff5cfffea7f3c78f057f9f9eaf3cfefba933bffd73f7fa9fa88ad9a80051af98fd4ffffffffffffaacf5d73c509057f8b9eaf14fdefdfff524e8f7fffea7a9fd9bfb67fd540aeb
  | 0, 1 => 0xbeea4cefff5cfdfea7f7dfefddffffdfbffefe50f0c0adb3f3d4c79fffffffea49d1fffffd47bf7fffefbfbdfffffd28500056d8b9ea614fdefdfff524e8f7fffea2ccafbbc7179afbaffc
  | 0, 2 => 0xaeea4cafff5ca0ce05655e6dd892705119e2016657dd420a8d7dd7ea30ebdbea01d18543ac07bf7fffcf3f3dfffff855c49989260199dd043d4fecdfdb3fffec7fffa9fd9aa0051ffd8fd4
  | 0, 3 => 0x5995f75082a35f75fa855e6dd89270599df243d4a801fdb173fec29ffff5267fffae7fff53f7bf7ffd493a3dffffa8a22b66f0c1e6be63ff0abc9b3124e0333be081579b76249c16677c90
  | 0, 4 => 0xffffffd493a3fffffa855e6ddcdb79599df2ca78a120aff173d5e29f957126736da46677432ffffffd493a3aacf581ffffffffffff559ebaefba933bffd73f7fa9fb5e1e7ea498185670c0
  | 0, 5 => 0xd50c913b6c7d33106df3c509057f8b9eaf14fcab89339b6d2333ba190000000000002a98514f53fb37f6cffffb1fffffd499fffeb9559c0afffa933fffd73fffa9f9579b7736de56677cb2
  | 0, 6 => 0x5115b37860f35f31ff9ffd499a92601fffd45250f0c0adb3f3d4c79fa88ad9bc3079af98ffc2af36ee4d3c2ccef960f7c499fdf6b1bffd4fabba9321e7c32833801cf1e3c15fe7e7abcf3f
  | 0, 7 => 0x18147028e0f05571e7800604044919188430c96601114208017dd28a7fffffffffffd567aeb2ae24cc4930088ce001aa7b66f6d9fffe63ffc6051c002028155c78a00000015b62e000002b
  | 0, 8 => 0xbeea4cefff5cfdfea7ef7effffdf7f7bfffff8ab89339b6d2333ba194a1e1815b67e7a98f3fffffffffffffaacf5d6158099012600009c003ffffff524e8fffffea6a9ed9bdb67fff98fff
  | 0, 9 => 0x9438202b6cdcf531a7f7dd499dffeb9fbfd4fe102000adb170800015accafba84151afbafd42af36ec49382ccef9213c78f057f9f940928affffffffffffeab3d75df7fbf77ffff7efffbf
  | 0, 10 => 0x9c28402bec5cf570a7fffd499fffeb9fffd4fffffffffffffeab3d75ac8af9bc7079afb8ffc5100007860505f30a79ffffffffffff559ebafffa933fffd73fffa9fffffffffffffd567aeb
  | 0, 11 => 0xffea4cffff5cfffea7ea22b66f0c1e61402ba354f6cdedb3fffcc7ffce1e3815f67e7ab8f3f7bf7ffd493a3dffffa9ffd499fffeb9fffd4fd6657dd420a8c2915607fffffea49d1fffffd4
  | 0, 12 => 0xf53fb37f6cffffb1fffea7f66fed9ffff63ffcabcdbb934f0b33be584f1e3c15fe7e7abcf3fffea4cffff5cfffea7f4cd4110e3a19411400c000000adb17154c29fea8ed99db67f9988bef
  | 0, 13 => 0xffffffd493a3fffffa93c509057f8b940900acab89339b6d2333ba197fffffffffffffffffff53fb37f6cffffb1fff3c78f0012141eaf3c53ffa933fffd73fffa9f9579b7736de544678a2
  | 0, 14 => 0x15b30000a30001580f7efffa92747bffff516657dde38bcd7dd7fe2ccafbbc7179afbaffc9e3c782bfcfcf579e7faa192232486a6620d37ffa933fffd73fffa9fa9aaddfc38f9af9dffc
  | 0, 15 => 0xa66a08ac7150a08a050b22be6f1c1e6bee3ff278f1e0aff3f3d5e79fac8af9a84051afb8fd42ae24ce4d340ccee861ffffffffffff559ebafffa933fffd73fffa9fca1e1815b67e7a98f3f
  | 1, 0 => 0x9e3c782bfcfcf579e7e00000056d8b800000affffffffffffeab3d75ffffffea49d1fffffd45995f75082a35f75fa8c3870fa80606150c30278f1e0aff3f3d5e79f9579b7736de56677cb2
  | 1, 1 => 0xffea4cffff5cfffea7eb32beef1c5e6148aba1efdffffbefef7fffff00000015b62e000002b2ae24ce6db48ddfea6c55e6ddcdb79599df2ca78f1e0aff3f3d5e79fea9ed9bdb67fff98fff
  | 1, 2 => 0x5995f770c2e35f75fe9ffffffa92747fffff53d4fecdfdb3fffec7ffea86488d961e998834fffffffd493a3fffffa8f7effffdf7f7bfffff82b0132affd70013815a88ad9b82071af98ff4
  | 1, 3 => 0x2af36ee6dbcaccef965ea7f66fed9ffff63ffc2b0132024c0155fa8a157936736de46677c32ffea4cffff5cfffea7ee26f66fcd1f7bf63ffbffffff524e8fffffea2ccafba84151afbafd4
  | 1, 4 => 0xffffffd493a3fffffa9ea7f66fed9ffff63ffd660111e389417dd29e6fdeffbdff7fffbefff5995f778e2f35f75ff93c78f057f9f9eaf3cfcab8933bffd7333ba1dfff5267fffae7fff53f
  | 1, 5 => 0x8916660c2c24c65961ffffffffffffffffffcabcdbb9b6f2b33be597a9fd9bfb67ff750efb2af26ce6dbc8ccef864d60796a92006159030299a822bdf572822815fa9fd9bfb67fffd8fff
  | 1, 6 => 0xf53fb35400a3ffb1fa9ffffffffffff559ebafffffff524e8fffffea2ccafbbc7179afbaffcffea4cffff5cfffea7fffffffffffff559ebacab89339b6d222338114f1e3c15fe7e7abcf3f
  | 1, 7 => 0x943c302b6cfcf531e7e8201022000020400103ffffffffffffffffffaccafbbc7179afbaffcffea4cffff5cfffea7fffffffffffff559ebacabcdbb124e0b33be487fffffffffffd567aeb
  | 1, 8 => 0x5115b37b6cff5f31ffe55e6ddcdb79599df2c96457cde383cd7dc7fe4f1c3415fe6e7abcd3f2af36ee6dbcaccef96455e6ddcdb79599df2c96657dde38bcd7dd7fe7ff5267fffae7fff53f
  | 1, 9 => 0x5bd5ffd093a35f7ffa855e6ddcdb79599df2c8000000adb170000015df752677ffae7eff53f0a306822d8c8c4698654cff770e3b5f4116b0d6457cde383cd7dc7fe4e1e3815f67e7ab8f3f
  | 1, 10 => 0xd51db31924b7331179bea7f66fed9ffff63ffd2cc3a4cb632719a639288ad9bdb67faf98fff5995f778e2f35f75ff928786056d9f9ea63cfefbfdfbbffffbf7ffdfca1e1815b67e7a98f3f
  | 1, 11 => 0x5995f75082a35f75fa8b32beef1c5e6beebff3d4fecdfdb3fffec7ff957126736da466774329c3c702becfcf571e7e55e6ddcdb79599df2ca50f0c0adb3f3d4c79fd33fddc38ed7d045ac3
  | 1, 12 => 0x9e28482bfc5cf578a7f3c78f057f9f9eaf3cfcab89339b6d2333ba197ffffffb6df5ffffff6fffffffffffffffffff3c70d057f9b9eaf34fc80cc8999232b328659288ad9bc3079af98ffc
  | 1, 13 => 0x2af36ee6dbca88cf145fb7feeffddffffebffcabcdbb9b6f2b33be597ff5267fffae556702b2ae24ce6db48ccee865287860000141ea63c5354f6cdedb3fffcc7ff8c00201470282ab853c
  | 1, 14 => 0xbeff7ee6dbeafdfff6cb32beef1c5e6beebff0abcdbb9b6f2b33be597a9fd9bfb67fffd8ffffffffffcf3f3ffffff855e4d9cdb79199df0ca99a8223cf472822805cf1e3c15fe7e7abcf3f
  | 1, 15 => 0x5995f778e2f35f75ff9ffffffffffffffffffe7ba132affd73d5fa9fa88ad9bc3079af98ffcd53db37b6cffff31ffe55e6ddc9a78599df2c0ab89339b6d2377fa9b30e1026a01800543000
  | 2, 0 => 0x9e2848009000f578a29ffffffffffff559ebacabdfff124e8f33bf687ff5267e79a87fff53c5bd5ffd093a35f7ffa9ffffffa92747fffff516657dde38bcd7dd7fe1579b76249c16677c90
  | 2, 1 => 0xa42a00070c0ca080007ffffffffffffffffffffffffffffffeab3d75ea86489db63ebb9877f7bf7fffefbfb8acf5d4158099012600aafd45278f1e0024283d5e78a533504438e867add517
  | 2, 2 => 0xf53b227f6cdeffb1b7f3c509057f8b9eaf14fcab89321a6c220338012ccafbbc7179afbaffc5995f778e2f35f75ff97dfefd892745fbffe53ffa933fffd73fffa9ff3f5c7eb8f87d5470c3
  | 2, 3 => 0xf53fb37f6cffffb1fff3c78f057f9f9eaf3cfd6657dd420a8d7dd7ea7fffffea49d1fffffd42033226648cacca1965aa10003248286620434000000adb17154c29ffffffffffffffffffff
  | 2, 4 => 0x2af7ffc493a3ccefda17dfefddffffdfbffefd8f0e3f504c0c2a38607f9ffdbffe7ffffcfff2af36ecdb796ccef933ffffffa92747fffff52102000adb170800015fa9fd9bfb67fffd8fff
  | 2, 5 => 0x2af36ee6dbcaccef96455e4d9cdb79199df0c80056ccadb3fc000575800ad98000518000ac02af36ee4d3c2ccef960b32beef1c5e6beebff16657ddc30b8d7dd7fa7ffffffffffff777efb
  | 2, 6 => 0x5530a29ffffffa92747fffff500056ccadb3fc000575df7f3e77fffe7efff3fd50c911924357730eba55e6ddcdb795bbff6d8abcdbb124e0b33be480000000000002a98514
  | 2, 7 => 0x7bf7ffd493a3dffffa855e6ddcdb795119e28bd4fecdfdb3fffec7ffcf742655ffae7abf53f5995f77beeff5f75ffffe7ff6fff9ff5592bacabcdbb124e0b77feca7fffffea49d1fffffd4
  | 2, 8 => 0x943c302b6cfca001457ffd499fffeb9fffd4fffcffedfff3ffffe7ffea86488c921a9100249d51db31924b722015933c78f057f9f9eaf3cfcabcdbb124e0b33be486a8ed9bcb27bbf98ffd
  | 2, 9 => 0x9e29cb2bfc5ff578bffffd499a92601fffd453ffffffffffffffffff9579b7736de544678a27bf7fff6dbebdffffec55e6ddcdb79533be69bfffffffffffffffffffffffffffffffffffff
  | 2, 10 => 0x2af36ee6dbcaccef9653c78f057f9f9eaf3cfd0456cc40028c0805605f7db777ffef7effdbf2af36eefffdeccef9778f531ea63c1f541830cabcdbb124e0b77feca4f7e3e55fffe7abff3f
  | 2, 11 => 0xffea4cffff5cfffea7f5dd499092601419c0002b57fe024e8c013d602c8af9bc7079afb8ffc7bf7fffefbfbceefdf4158099012600009c003ffa933524c02ab38007a9fd9bfb67fffd8fff
  | 2, 12 => 0x3af77eeefbfaddfff7cc3870fa80606bf6d7516657dde38bcc2915741c2b385670f82af9f3cff3ffb5490a3fff9fa855e4d9cdb79199df0ca70f1c0afb3f3d5c79fcf142415fe2e7abc53f
  | 2, 13 => 0x2af26ce6dbc888cf045ffffffffffffffffffd870e1f500c0c2a1860157126736da466774320000000000005530a29aa100076d8b866204bfd4fecdfdb3feaa0575d2150017b62e504002b
  | 2, 14 => 0xffffffd493a3fffffa9fffcf9fffff9ffffcff7ef7fdeffbfea9357585602640498000270002ac24c84930000ce001ffffffffffff559ebaf7ef7fdeffbfffdf7ff856affc049d18027ac0
  | 2, 15 => 0x5995f778e2f35f75ff8b32beef1c5e6beebff3ffa933fffd73fffa9f85602640498000270009e3dfb2bfcfff579ffe55efffcdb7d799dfbcbffffffffffffffffff880a181430782a98f3c
  | 3, 0 => 0xfffe7cfffffcffffe7ec20706a800061500303d4fecdfdb3fffec7ffd33504438e8650450035bd5fff8f3f35f7fff855efffcdb7d799dfbcbffffffffffffffffffaccafbbc7179afbaffc
  | 3, 1 => 0xfffffffffffffffffff4cd4110822014114003ffffffffffffffffffffffffea49d1fffffd45995f778e2f35f75ff9ffffffffffff559ebad870e1f500c0c2a18607ffffffb6df5ffffff6
  | 3, 2 => 0x2af36eefffdeccef9774cd4110e3a19411400e78f1e0aff3f3d5e79fbdfbffff7dfdefffffeffffffffffffffffffe55e6ddcdb79599df2cbffffffffffffbbbf7dfffffffffffffffffff
  | 3, 3 => 0xffffffffffffffffffea32b6ef0c5e6be6bff16657ddefbbfd7dd7fffa9fd9bfb67fffd8fff5995f778e2f35f75ff855efffcdb7d7119eb896657dde38bcd7dd7fe7ffffffffffffffffff
  | 3, 4 => 0x9e3dfb2bfcfff579ffe002b66000146aa63f516657ddebabed7dd7ff7a9fd9bb2475ffd8ff6ffebcfffff5ffffebfec3870fa80606bf6d75278f3e4aff3f7d5e7bffffffffffffffffffff
  | 3, 5 => 0xa66a08871d0ca08a0077dd499dffeb9fbfd4fe78f7ecaff3ffd5e7ffffffffffffffd567aeb7bf36efefbdadfffb7d3878e057d9f9eae3cffd4fecdfdb3fffec7ff9579b76249c16677c90
  | 3, 6 => 0xfdbff75482a3fff5fa81400900120000090002bbedbb9f7f3bb3be59913104430c8440450029e3c782bfcfcf579e7e000000449090000008b7ef7fdeffbfffdf7ffcf1e3c15fe7e7abcf3f
  | 3, 7 => 0xfffffffffffffffffffffffffa92747fffff516657dde38bcd7dd7fe6f9efdbdfe7fffbcfff5995f778e2f35f75ff8002b660001460002b002b0132024c0001380030e1c3ea018185430c0
  | 3, 8 => 0x79d7f7fce3f35ff7ff883030ea004061408301870e1f500c0c2a18607ffdb77fffef7fffdbf9e3c782bfcfcf579e7ffffffffffffffffffffffffff524e8fffffea308bd9aa00518540ac0
  | 3, 9 => 0xd50c911000213310688000000000000aa6145299a8221c7432822801fff5267fffae7fff53ffffffffffffffffffffffffffffffffffffffffffffffffffeab3d75fff566ffffaeffff57f
  | 3, 10 => 0x7bf7fff6dbebdffffecb72bfef1e5e6befbff16657dd420a8d7dd7ea2ccafbb86171afbaff40015b30000a30001581ffd499fffeb9fffd4ffffedbb524e0bfffeca1579b7736de56677cb2
  | 3, 11 => 0x11226040c24c21961aa192276d8fa44009affff9f3fffff2ab3d15fa9fd9bfb67fffd8fffdfbdff7bfeffff7dfffffffffa92747fffff53ffffffffffffffffffdf7fbf77ffff7efffbf
  | 3, 12 => 0x2b6c5c00000573c78f057f9f9eaf3cfefbfdfb124e8bf7ffca7fff3e7ffffe7ffff3f0014300000a00001401ffd499fffeb9fffd4fffff9f3fffff3ffff9f80000015b62e000002b
  | 3, 13 => 0x5530a28b32beef1c5e6beebff0abcdbb9b6f2b77fedb2080408800008100040ffffffffffffffffffe55e6ddcdb795119e288abcdbb9b6f2b77fedb7a9fd9bfb67fffd8fff
  | 3, 14 => 0xfdbff77feefffff5ffec3870fa80606150c303ffffffffffffffffff800ad98000518000ac0dfbdff5092a3ff7dfa9aa192232486a6620d34abcdbbbfff7b77fedfcf1e3c15fe7e7abcf3f
  | 3, 15 => 0x2af36ee6dbcaccef9653c509057f8b9eaf14ffffa933fffd73fffa9fcf142415fe2e7abc53fffffffffffffffffffe002b660001460002b03542000400000cc40825f7fbf77ffff7efffbf
  | 4, 0 => 0xa66a08871d0ca08a006b32beef7ddfebeebffd6657dde38bcd7dd7fe7a9fd9bfb67fffd8fff08804400820000440013df8f957fff9eaffcfd870e1f500c0c2a18600000000000002210410
  | 4, 1 => 0x5995f778e2f35f75ff93c78f057f9f9eaf3cfe50f6ccadb3ffd4c7ffaccafbbc7179afbaffc5995f778e2f35f75ff80000000000000000003fffffffffffeab3d75accafbbc7179afbaffc
  | 4, 2 => 0xd508001924142200013aa192232486a6620d34abdfffbfffff33bf7ddf7fbf77ffff7efffbf0004910000210000481ffffffe9a7c7fffffd278f1e0aff3f3d5e79f80000015b62e000002b
  | 4, 3 => 0x5995f778e2f35f75ff93df8f957fff9eaffcfc0056cc00028c0005601579b7736de544678a2fffe7cfffffcffffe7fffffffaf3f5ffffff5e102000041010800000ea86488c921a998834d
  | 4, 4 => 0xf53fb37f6cffffb1fffea7f66f8c1e7ff63ff16457cde383cd7dc7fe2ccafbbc7179afbaffcffffffd493a3fffffa9fffffff9e7e7ffffff1870e1f500c0c2a18601021004200800041000
  | 4, 5 => 0xfffe7cd493a0ffffe293c78f057f9f9eaf3cfffffffffffffeab3d75957bfff36df5c467ae20ac04c809300004e001ffd499fffeb9fffd4fc000000adb170000015d33504438e865045003
  | 4, 6 => 0x9e38682bfcdcf579a7e55c69dcdb69599dd2ca78f1e0aff3f3d5e79fcf1efd95fe7ffabcfff5995f770c2e35f75fe8158099012600009c000abcdbb9b6f2b33be597ff5267fffae7fff53f
  | 4, 7 => 0xffffffd493a3fffffa9fb7feeffddff558abae79f1e2aff7f3d5ef9faccafbbc7179afbaffc0000000000001110209ffd499fffeb9fffd4ffffffffffffffffffffdf7f3e77fffe7efff3f
  | 4, 8 => 0xf53fb37f6cffffb1fffffffffffffffffffffc0000000000000000007affdbffb7ffffdbfffffffffd493a3fffffa9ffffffa92747fffff50abcdbb9b6f2b77fedb7ff5267fffae7fff53f
  | 4, 9 => 0x15b30000a30001581ffd499fffeb9fffd4fe78e1a0aff373d5e69f957126736da466774325995f778e2f35f75ff855869d892604119c2000054c80002880005407ff5267fffae7fff53f
  | 4, 10 => 0xa66a08871d0ca08a006000000000000aa61450000000adb17000001585402600490000260002af36ee6dbcaddffb6dea7f66fed9ffff63ffd6657dde38bcd7dd7fe7f9ffdbffe7ffffcfff
  | 4, 11 => 0xbeff7eeffffea8cf556a22b66f0c1e6be63ff3ffa933fffd73fffa9ffa9fd9bfb67fffd8fffffffffffffffffffffeb7abfff1e7e6beffff0abcfbf9b6f2f33be792ccafba84151afbafd4
  | 4, 12 => 0xffea4cffff5cfffea7e0000000000000000003fcffedfff3ffffe7ffffffffea49d1fffffd4f77fbbff7dffffbbffec38f2fa80646150cb00abcdbb9b6f2b77fedb7fffffffffffd567aeb
  | 4, 13 => 0x9e3c782bfcfcf579e7e002b660001460002b016657dde38bcd7dd7fe7fffffea49d1fffffd4fdbff77feefffff5fff3c78f057f9f9eaf3cffd4fecdfdb3fffec7fffa95003fb62e554002b
  | 4, 14 => 0xfffffffffffffffffffaa192232486a6620d3776f7ddefbbfffdd7ffbdfbfffe79f9efffffcffea4cffff5cfffea7f4cd4110e3a19411400e78f1e0aff3f3d5e79fa88ad9bc3079af98ffc
  | 4, 15 => 0x5995f778e2f35f75ff855e6dd89270599df2416657dde38bcd7dd7fe7a9fd9bfb67fffd8fff61c387d403030a8618055e6dd89270599df24278f1e0aff3f3d5e79faccafbbc7179afbaffc
  | 5, 0 => 0x5995f778e2f35f75ff855e6ddddf7b599df2ebd4fecdfdb3fffec7ff80000000000000000002af36ee6dbca88cf1453c78f057f9f9eaf3cffffffffffffffffffff8448b32041412632c90
  | 5, 1 => 0xffffffffffffffffffe55e6ddcdb79599df2c9870e1f500c0c2a18607ffffffffffffffffff61c387d403030a86180158099012600009c0000056cc00028c0005601579b7736de56677cb2
  | 5, 2 => 0x943db32b6cfff531fffffffffffffff559ebafffffffffffffffffffea86488c921a998834d2af36ee6dbca88cf144000306000006000030000000000000154c28a4f1e3c15fe7e7abcf3f
  | 5, 3 => 0xffffffffffffaacf5d7bf7bfef7fdfffefbfffffa933fffd73fffa9ffa9fd9bfb67fffd8ffffd3ff37fecfffff1fff3c78f057f9f9eaf3cffd4fecdfdb3fffec7ff95712677ffae667743b
  | 5, 4 => 0xffffffffffffaacf5d77dfefddffffdd9dfaeffffffffffffeab3d75fff5267fffae7fff53f0000000000005530a28b32beef7ddfebeebfffd4fecdfdb3fffec7ffcf7e3e55fffe7abff3f
  | 5, 5 => 0x9e3c782bfcfcf579e7fffd499fffeb9fffd4fe7bf7feafffffd5fffffff5267fffae7fff53f9e3c782bfcfcf579e7fffd499fffeb9fffd4fd6457cde383cd7dc7fe7ffffffffffffffffff
  | 5, 6 => 0xffea4cffff5cfffea7fffffffa92747dddfb4278f1e0aff3f3d5e79ffff5267fffae7fff53ffffffffcf3f3ffffff8a22b66f0c1e6be63ff3fcffedfff3ffffe7ffcf1e3c15fe7e7abcf3f
  | 5, 7 => 0x5530a2855efffcdb7d799dfbca50f0c0adb3f3d4c79fdf7db777ffef7effdbf0000002b6c5c0000056c20400a800001500001af0933524c002b38007fffffffffffd567aeb
  | 5, 8 => 0xd53cb13b6cfdf731efe158099012600009c001efdfff524e8f7fffea00000015b62e000002b2af36eefffdeccef9760480110022000014003d4fecdfdb3fffec7ffb0c1c3aa010185420c0
  | 5, 9 => 0x2af36eefffdeccef9760000000000000000003fffffffffffeab3d7580000015b62e000002b5995f778e2f35f75ff9ffffffffffffffffffffffffff3cfcffffffe7ffdb77fffef7fffdbf
  | 5, 10 => 0xffffffffffffeeefdf6b32beef7ddfebeebfffd4fecdfdb3fffec7ffffffffffffffd567aebfdbff77feefffff5ffeb32beef1c5e6beebff16657dde38bcd7dd7fe7fffffea49d1fffffd4
  | 5, 11 => 0x2af36ee6dbcaccef96400000056d8b800000afffffffffffffffffffaccafbbc7179afbaffc9c3c702becfcf571e7ed7afffa92746159eb03fffffffffffeab3d759579b777ffef44678ab
  | 5, 12 => 0xf53fb37f6cffffb1fff4cd4110e3a19411400f5432446490d4cc41a6a08ad98800518100ac09e38682bfcdcf579a7fffffffa92747fffff50abcdbb9b6f2b33be597a9fd9bfb67fffd8fff
  | 5, 13 => 0xa66a08861908a08a005ffffffffffffffffffd6657dde38bcd7dd7fe7fffffffffffd567aebd50c911820313310698158099012600009c003fffffffffffeab3d75a88ad9bc3079af98ffc
  | 5, 14 => 0xc3870fa80606150c30000000000000154c28a7a9fd9bfb67fffd8ffff53fb37f6cffffb1ffe158099012600009c003542000649051dcc28e8560264049800027000
  | 5, 15 => 0xfffb6effffdeffffb7e0000000000000000003fffffffffffeab3d75d33504438e8650450032af36ee6dbcaccef964158099012600009c003d5fecffdb7fffecfff8000000000002a98514
  | 6, 0 => 0xac04c809300004e00000000050c0a000000a1e6dfddfbabef7fd7ff2cca3a3c71782fbaf3c9e3c7822d8e8f579e6dffffffedb7d7559eb8bffedbbffff7bfffedfdf7fbf736df57efffb6
  | 6, 1 => 0x1fffffffdf7f7ffffff800000000000154c28a00089100004100008807bf7fffefbfbdfffffdff7ffefffdfffffbffc0056cc00028c0005600d1a3c157c7c6abcf3e
  | 6, 2 => 0x61c387d403030a86181ffffffa92747fffff50030012000c000018004f5ebf35ff7f7ebefbf0000000924140000013fffffffffffffffffff7ef7fdeffbfffdf7ffaccafbbc7179afbaffc
  | 6, 3 => 0x30c0c0000007ffffffffffffffffffffffffffffffffffffffffffffe79f9ffffffc3af77eeefbfaddfff7dbf5098f7fcb9fef94fc00000000000154c28a7ffffffe79f9ffffffc
  | 6, 4 => 0xffffffffffffffffffffe7ff6fff9fffff3fffffffffffffffffffff8000000000000000000dfbc7c7bfefcff7de7ffffffff9e7e7ffffff14412446080c44c41a67ffffffffffffffffff
  | 6, 5 => 0xffffffffffffffffffffffffffffffffffffffd4a801500003fec28a7ffffffffffffffffff7bf7fffefbfbceefdf5fe7cf0fff9f9fff3cfe78f1e0aff3f391a71dbdf1267f7dac6fff53e
  | 6, 6 => 0x61c387d403030a86181ffffffedb7d7fffffdbfff9f3fffff3ffff9ffedffbbff77ffffafffffffffffffffffffffffffffffffffffffffffffedbbdb6f2bfffedb7a9f183fb67e7fd8f3f
  | 6, 7 => 0xfdbff77feefffff5ffffffcf9fffff9ffffcffffffffdb6faffffffb7fffffffffffffffffffffffffffffffffffffffffffffffffffffffdefdffffbefee2b3d757ffffffffffffffffff
  | 6, 8 => 0xffffffffffffeeefdf7fff6ddffffbdffff6ffffffffffffffbbbf7dfedffbbff77ffffaffffffffffffffffffffff2818201248686220c37ffffffffffffffffffea86488c921a998834d
  | 6, 9 => 0x2b6c5c0000057ffffffedb7d7dddfbcbfffffffffffeab3d75fffffffffffffffffff9e3c780090a0a0494017dfefddffffdfbffefffffffffffffffffffffff5267fffae777743b
  | 6, 10 => 0x3fffffff3cfceab3d740c0a381470780020a28
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 75 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 75 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 850 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 850 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 850 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 850 then wireAt i else 0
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
  | 5 => 2
  | 6 => 24
  | 7 => 138
  | 8 => 64
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0x8164496206734677
  | 6, 0 => 0xf3ff57c776b616c66f6c7b246b97dc40664343a1659a4dd063b2fb9c607454a3591bd1034e36fd8f49ae2e9e4247a0a138d0e92b32e7a91e3176536d3081ff092f8e83012730545a267411a2229f3d381f94a1201e5d26630473cc2e01e321f5
  | 7, 0 => 0x330fd5ca32f7a626327e91ab30a3dd943051c2d52ff1a14d2fab20bf2e51cea52dc2b55f2db8c1c32d2626e52bb7946e2b3d4ba92aa9d01f28dcf6552859872027531fb926cf67d326c7c58d26256a5223bd7fd62398168023622185228d49a22272cfa321811b9d20e552501e9c7e4d1dd37b561d9eec041d9e8e0a1d5ce7251bc85690194a412718780cfb1838238b17cf9f0c1677a17614cb53df13b00445130cb9c812ba189012344f22122108601002ae950fd0eae90f3ad1d20d8417cc0d16d6460b9cd77b0b9916730b20270b091783d608740a7a0827b3a107c4f17b074f5184060a6a3f05d2cba304f27c6e04bc783900fe0bba00ddacaa002bd691
  | 7, 1 => 0xbd0f724ab98de3f4af18598aa890d603a5d11986a56db6dba431885aa11191f49e937c8b9d693aad9a3a2cdd97acbdb18eec82708eac1c1c8d6196138b7973b78a6c67b389a81592882df267800163fe7de39d737d6d98b07b3c6fc4787d4dbb77925207764e922d72ba791d722188bb717cb6c070c409cc6da735336c85ab0369ff3b9a6889e07364b2fce363e0daa363d4da2760fd27c85fc444005d2738d75c19f364588dd5fc557e61a3548979ee53f4d428510572814ff74e764dcababa4c76b6584a9be07047b8accd449cab7f42281bed421dfd1941ac32313ef08c283e29e5f33d79f0be3d53b7463b54e5a03a619ab639b5888336fff846343e2e1c
  | 7, 2 => 0xfcef2995f76ac41febc13645e6d02b6de270f368df752a01debad3e1db89aee9db640746c439c78c
  | 8, 0 => 0xf4d53b27ecdca221ea6b2033ea52f08fe2a438f4def13f23cf539ec1ccf7257bc319c056bf203be4b8c5c946b1c03c6daec60e88ad2b887f96d0746a92e93b1e9222e7708a5c00317df89e587b9511f5762e800a75835276748f851c73ce2ab66ffad12e6dbc6b37687be4eb6673a3f364fe0ced61acaf4060b4fdac60800df65d931383586cdc5d55eec6f453064a7250a5f51e4999d4f84518904744bce07c40c7e7073ef803273ad1ad2e375cae6735758c3a353ad8eb31cd2cc22dbc729b298a64c9281f543524ebbc021aea0a4d166637bb15d5932113753dcd134c04e30f1efb710e0eabe20dd52f76060e4837053879fc0373a72900e490f200e34df1
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x2006210031100200
  | 6, 0 => 0x80188400004004000062080000c4100002002000031040000800800010010000188200003104000062080000c4100002002000031040000800800010010000188200c44008000080080001001000018820000400400006208000100100
  | 7, 0 => 0x188200003104000000000000000000020020000000000000000000000000000000000000000000000000000000000000000000000000000000000c41000000000000000000000000000000000000000000031040000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 7, 1 => 0x1001000020020000000000000000000000000000000000000000000000000000000000200200000000000080080000c41000000000000000000006208000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008008000000000
  | 7, 2 => 0x2002000000000000000000000000000000000000000000062080000000000000000000000000000000000000000000000000031040000000000000000000000000000000000000000000c410000000000000000000000000000000000020020000000000000000000000000
  | 7, 3 => 0x2002000000000000000000000000000200200003104000000000000c41000000000000000000000000000000000
  | 7, 4 => 0x0
  | 8, 0 => 0x0
  | 8, 1 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 9 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_126 roots_126 7 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 31 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_127 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_126 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_127 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_127 == dom_127) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_127 goalM u ys) : RunD dom_127 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_127 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 2 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 2 0 = true)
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
private theorem z5_48 : ∀ i, 48 ≤ i → i < 64 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_64 : ∀ i, 64 ≤ i → i < 80 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_80 : ∀ i, 80 ≤ i → i < 86 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 6 80 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 86 → Z 5 i = true := (range_split (range_split z5_0 (range_split z5_16 z5_32)) (range_split z5_48 (range_split z5_64 z5_80)))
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
private theorem z6_784 : ∀ i, 784 ≤ i → i < 790 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 6 784 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 790 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split z6_48 (range_split z6_64 z6_80))) (range_split (range_split z6_96 (range_split z6_112 z6_128)) (range_split z6_144 (range_split z6_160 z6_176)))) (range_split (range_split (range_split z6_192 (range_split z6_208 z6_224)) (range_split z6_240 (range_split z6_256 z6_272))) (range_split (range_split z6_288 (range_split z6_304 z6_320)) (range_split (range_split z6_336 z6_352) (range_split z6_368 z6_384))))) (range_split (range_split (range_split (range_split z6_400 (range_split z6_416 z6_432)) (range_split z6_448 (range_split z6_464 z6_480))) (range_split (range_split z6_496 (range_split z6_512 z6_528)) (range_split z6_544 (range_split z6_560 z6_576)))) (range_split (range_split (range_split z6_592 (range_split z6_608 z6_624)) (range_split z6_640 (range_split z6_656 z6_672))) (range_split (range_split z6_688 (range_split z6_704 z6_720)) (range_split (range_split z6_736 z6_752) (range_split z6_768 z6_784))))))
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
private theorem z7_944 : ∀ i, 944 ≤ i → i < 960 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 944 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_960 : ∀ i, 960 ≤ i → i < 976 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 960 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_976 : ∀ i, 976 ≤ i → i < 992 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 976 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_992 : ∀ i, 992 ≤ i → i < 1008 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 992 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1008 : ∀ i, 1008 ≤ i → i < 1024 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1008 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1024 : ∀ i, 1024 ≤ i → i < 1040 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1024 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1040 : ∀ i, 1040 ≤ i → i < 1056 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1040 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1056 : ∀ i, 1056 ≤ i → i < 1072 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1056 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1072 : ∀ i, 1072 ≤ i → i < 1088 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1072 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1088 : ∀ i, 1088 ≤ i → i < 1104 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1088 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1104 : ∀ i, 1104 ≤ i → i < 1120 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1104 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1120 : ∀ i, 1120 ≤ i → i < 1136 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1120 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1136 : ∀ i, 1136 ≤ i → i < 1152 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1136 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1152 : ∀ i, 1152 ≤ i → i < 1168 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1152 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1168 : ∀ i, 1168 ≤ i → i < 1184 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1168 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1184 : ∀ i, 1184 ≤ i → i < 1200 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1184 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1200 : ∀ i, 1200 ≤ i → i < 1216 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1200 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1216 : ∀ i, 1216 ≤ i → i < 1232 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1216 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1232 : ∀ i, 1232 ≤ i → i < 1248 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1232 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1248 : ∀ i, 1248 ≤ i → i < 1264 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1248 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1264 : ∀ i, 1264 ≤ i → i < 1280 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1264 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1280 : ∀ i, 1280 ≤ i → i < 1296 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1280 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1296 : ∀ i, 1296 ≤ i → i < 1312 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1296 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1312 : ∀ i, 1312 ≤ i → i < 1328 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1312 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1328 : ∀ i, 1328 ≤ i → i < 1344 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1328 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1344 : ∀ i, 1344 ≤ i → i < 1360 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1344 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1360 : ∀ i, 1360 ≤ i → i < 1376 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1360 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1376 : ∀ i, 1376 ≤ i → i < 1392 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1376 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1392 : ∀ i, 1392 ≤ i → i < 1408 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1392 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1408 : ∀ i, 1408 ≤ i → i < 1424 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1408 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1424 : ∀ i, 1424 ≤ i → i < 1440 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1424 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1440 : ∀ i, 1440 ≤ i → i < 1456 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1440 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1456 : ∀ i, 1456 ≤ i → i < 1472 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1456 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1472 : ∀ i, 1472 ≤ i → i < 1488 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1472 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1488 : ∀ i, 1488 ≤ i → i < 1504 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1488 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1504 : ∀ i, 1504 ≤ i → i < 1520 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1504 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1520 : ∀ i, 1520 ≤ i → i < 1536 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1520 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1536 : ∀ i, 1536 ≤ i → i < 1552 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1536 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1552 : ∀ i, 1552 ≤ i → i < 1568 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1552 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1568 : ∀ i, 1568 ≤ i → i < 1584 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1568 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1584 : ∀ i, 1584 ≤ i → i < 1600 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1584 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1600 : ∀ i, 1600 ≤ i → i < 1616 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1600 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1616 : ∀ i, 1616 ≤ i → i < 1632 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1616 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1632 : ∀ i, 1632 ≤ i → i < 1648 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1632 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1648 : ∀ i, 1648 ≤ i → i < 1664 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1648 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1664 : ∀ i, 1664 ≤ i → i < 1680 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1664 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1680 : ∀ i, 1680 ≤ i → i < 1696 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1680 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1696 : ∀ i, 1696 ≤ i → i < 1712 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1696 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1712 : ∀ i, 1712 ≤ i → i < 1728 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1712 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1728 : ∀ i, 1728 ≤ i → i < 1744 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1728 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1744 : ∀ i, 1744 ≤ i → i < 1760 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1744 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1760 : ∀ i, 1760 ≤ i → i < 1776 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1760 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1776 : ∀ i, 1776 ≤ i → i < 1792 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1776 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1792 : ∀ i, 1792 ≤ i → i < 1808 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1792 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1808 : ∀ i, 1808 ≤ i → i < 1824 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1808 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1824 : ∀ i, 1824 ≤ i → i < 1840 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1824 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1840 : ∀ i, 1840 ≤ i → i < 1856 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1840 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1856 : ∀ i, 1856 ≤ i → i < 1872 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1856 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1872 : ∀ i, 1872 ≤ i → i < 1888 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1872 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1888 : ∀ i, 1888 ≤ i → i < 1904 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1888 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1904 : ∀ i, 1904 ≤ i → i < 1920 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1904 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1920 : ∀ i, 1920 ≤ i → i < 1936 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1920 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1936 : ∀ i, 1936 ≤ i → i < 1938 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 2 1936 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 1938 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z7_0 (range_split z7_16 z7_32)) (range_split (range_split z7_48 z7_64) (range_split z7_80 z7_96))) (range_split (range_split (range_split z7_112 z7_128) (range_split z7_144 z7_160)) (range_split (range_split z7_176 z7_192) (range_split z7_208 z7_224)))) (range_split (range_split (range_split z7_240 (range_split z7_256 z7_272)) (range_split (range_split z7_288 z7_304) (range_split z7_320 z7_336))) (range_split (range_split (range_split z7_352 z7_368) (range_split z7_384 z7_400)) (range_split (range_split z7_416 z7_432) (range_split z7_448 z7_464))))) (range_split (range_split (range_split (range_split z7_480 (range_split z7_496 z7_512)) (range_split (range_split z7_528 z7_544) (range_split z7_560 z7_576))) (range_split (range_split (range_split z7_592 z7_608) (range_split z7_624 z7_640)) (range_split (range_split z7_656 z7_672) (range_split z7_688 z7_704)))) (range_split (range_split (range_split (range_split z7_720 z7_736) (range_split z7_752 z7_768)) (range_split (range_split z7_784 z7_800) (range_split z7_816 z7_832))) (range_split (range_split (range_split z7_848 z7_864) (range_split z7_880 z7_896)) (range_split (range_split z7_912 z7_928) (range_split z7_944 z7_960)))))) (range_split (range_split (range_split (range_split (range_split z7_976 (range_split z7_992 z7_1008)) (range_split (range_split z7_1024 z7_1040) (range_split z7_1056 z7_1072))) (range_split (range_split (range_split z7_1088 z7_1104) (range_split z7_1120 z7_1136)) (range_split (range_split z7_1152 z7_1168) (range_split z7_1184 z7_1200)))) (range_split (range_split (range_split z7_1216 (range_split z7_1232 z7_1248)) (range_split (range_split z7_1264 z7_1280) (range_split z7_1296 z7_1312))) (range_split (range_split (range_split z7_1328 z7_1344) (range_split z7_1360 z7_1376)) (range_split (range_split z7_1392 z7_1408) (range_split z7_1424 z7_1440))))) (range_split (range_split (range_split (range_split z7_1456 (range_split z7_1472 z7_1488)) (range_split (range_split z7_1504 z7_1520) (range_split z7_1536 z7_1552))) (range_split (range_split (range_split z7_1568 z7_1584) (range_split z7_1600 z7_1616)) (range_split (range_split z7_1632 z7_1648) (range_split z7_1664 z7_1680)))) (range_split (range_split (range_split (range_split z7_1696 z7_1712) (range_split z7_1728 z7_1744)) (range_split (range_split z7_1760 z7_1776) (range_split z7_1792 z7_1808))) (range_split (range_split (range_split z7_1824 z7_1840) (range_split z7_1856 z7_1872)) (range_split (range_split z7_1888 z7_1904) (range_split z7_1920 z7_1936)))))))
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
private theorem z8_848 : ∀ i, 848 ≤ i → i < 859 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 11 848 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 859 → Z 8 i = true := (range_split (range_split (range_split (range_split (range_split z8_0 (range_split z8_16 z8_32)) (range_split z8_48 (range_split z8_64 z8_80))) (range_split (range_split z8_96 (range_split z8_112 z8_128)) (range_split (range_split z8_144 z8_160) (range_split z8_176 z8_192)))) (range_split (range_split (range_split z8_208 (range_split z8_224 z8_240)) (range_split (range_split z8_256 z8_272) (range_split z8_288 z8_304))) (range_split (range_split z8_320 (range_split z8_336 z8_352)) (range_split (range_split z8_368 z8_384) (range_split z8_400 z8_416))))) (range_split (range_split (range_split (range_split z8_432 (range_split z8_448 z8_464)) (range_split z8_480 (range_split z8_496 z8_512))) (range_split (range_split z8_528 (range_split z8_544 z8_560)) (range_split (range_split z8_576 z8_592) (range_split z8_608 z8_624)))) (range_split (range_split (range_split z8_640 (range_split z8_656 z8_672)) (range_split (range_split z8_688 z8_704) (range_split z8_720 z8_736))) (range_split (range_split z8_752 (range_split z8_768 z8_784)) (range_split (range_split z8_800 z8_816) (range_split z8_832 z8_848))))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 32 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_32 : ∀ i, 32 ≤ i → i < 41 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 9 32 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 41 → Z 9 i = true := (range_split z9_0 (range_split z9_16 z9_32))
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

def target (x : Fin 7 → Bool) : Bool := (338510739081155099726141537475666903040 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 3]⟩, ⟨.and, [0, 5]⟩, ⟨.or, [7, 8]⟩, ⟨.and, [6, 9]⟩, ⟨.and, [4, 10]⟩, ⟨.and, [2, 4]⟩, ⟨.or, [6, 12]⟩, ⟨.and, [5, 13]⟩, ⟨.and, [3, 14]⟩, ⟨.and, [1, 15]⟩, ⟨.or, [11, 16]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_100614__k11_aux

theorem PEqualNP.Outside.V_meta_100614__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (338510739081155099726141537475666903040 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (338510739081155099726141537475666903040 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_100614__k11_aux.upper, PEqualNP.Outside.V_meta_100614__k11_aux.lower⟩
