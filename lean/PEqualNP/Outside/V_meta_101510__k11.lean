import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_101510__k11_aux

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

def dom_86 : Nat := 0x5500550000000000550055
def goal_86 : Nat := 0xfffffcfcfffffcfcc0c00000c0c00000fffffcfcfffffcfcc0c00000c0c00000
def roots_86 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_107 : Nat := 0xf0f00000f0f00000f0f00000f0f
def goal_107 : Nat := 0xffccffcceecceeccff00ff0000000000ffccffcceecceeccff00ff0000000000
def roots_107 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_118 : Nat := 0x550055005500550055005500550055
def goal_118 : Nat := 0xfffffcfcfffffcfcffff0000c0c00000fffffcfcfffffcfcffff0000c0c00000
def roots_118 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_109 : Nat := 0x3333000033330000333300003333
def goal_109 : Nat := 0xfff0fff0faf0faf0ff00ff0000000000fff0fff0faf0faf0ff00ff0000000000
def roots_109 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_95 : Nat := 0xffffffff00000000ffffffff
def goal_95 : Nat := 0xfffffefcfffffefcc0c00000c0c00000fffffefcfffffefcc0c00000c0c00000
def roots_95 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_123 : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
def goal_123 : Nat := 0xffffffccffffeeccffffff0000000000ffffffccffffeeccffffff0000000000
def roots_123 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_126 : Nat := 0x55555555555555555555555555555555
def goal_126 : Nat := 0xfffffffcfffffcfcffffff00c0c00000fffffffcfffffcfcffffff00c0c00000
def roots_126 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_125 : Nat := 0x33333333333333333333333333333333
def goal_125 : Nat := 0xfffffff0fffffaf0ffffff0000000000fffffff0fffffaf0ffffff0000000000
def roots_125 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xfffffffcfffffefcffffff00c0c00000fffffffcfffffefcffffff00c0c00000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_86
def pairsG : List (Nat × Nat) := [(2, 66), (4, 68), (6, 22), (6, 70), (16, 80), (18, 22), (18, 82), (20, 22), (20, 84), (64, 66), (64, 68), (64, 80)]
def r1sG : List Nat := [2, 4, 6, 6, 16, 18, 18, 20, 20, 64, 64, 64]
def r2sG : List Nat := [66, 68, 22, 70, 80, 22, 82, 22, 84, 66, 68, 80]
def mpG : Nat := 0xfff
def pool6G : List Nat := [70446390592578, 70394817433668, 70446155711056, 70394850985026]
def xsM : List Nat := roots_86.map (· &&& dom_86)
def goalM : Nat := goal_86 &&& dom_86
def NN : Nat → Nat
  | 4 => 3
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xa944a7b0424ad00c34ee9362
  | 5, 0 => 0x34ee9362
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x2800280000000000280028000000000000000550055aa00000000000000aa000140014000000000014001422002200000000002200225500550000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x66848d146884
  | 5, 0, 0 => 0x6884
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 16
  | 5 => 16
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 87 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xe711ff1f018e06de00
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xa510a49f45ae2edf5b
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 12 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 12 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 6 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 6 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 6 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 6 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 3 0 (NN s)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_86 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_86 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12)], [(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)], [(0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14)], [(0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12), (0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14)], [(0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_86 == dom_86) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_86 goalM u ys) : RunD dom_86 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_86 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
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
def RootG (s : Nat) : Bool :=
  scr dom_86 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_86 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_86 roots_86 goal_86 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_86 goal_86 := by
    have h0 : isConstB dom_86 goal_86 = false := by decide +kernel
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

end S_86

theorem low_86 : Lower dom_86 roots_86 goal_86 6 := S_86.noCircuit

namespace S_107
def pairsG : List (Nat × Nat) := [(2, 66), (3, 67), (8, 40), (9, 41), (9, 73), (10, 42), (10, 74), (11, 43), (11, 75), (32, 40), (33, 41), (34, 42), (34, 98), (35, 43), (35, 99), (64, 66), (65, 67), (65, 73), (72, 73), (72, 74), (72, 104), (96, 98), (96, 104), (97, 99), (97, 105)]
def r1sG : List Nat := [2, 3, 8, 9, 9, 10, 10, 11, 11, 32, 33, 34, 34, 35, 35, 64, 65, 65, 72, 72, 72, 96, 96, 97, 97]
def r2sG : List Nat := [66, 67, 40, 41, 73, 42, 74, 43, 75, 40, 41, 42, 98, 43, 99, 66, 67, 73, 73, 74, 104, 98, 104, 99, 105]
def mpG : Nat := 0x1ffffff
def pool6G : List Nat := [106700464072777]
def xsM : List Nat := roots_107.map (· &&& dom_107)
def goalM : Nat := goal_107 &&& dom_107
def NN : Nat → Nat
  | _ => 0
def HT : Nat → Nat → Nat
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | _, _, _ => 0
def stateW : Nat → Nat
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 1 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 1 0) :: stateWires n (ids >>> 1)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 1 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 1 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 0 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 0 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 0 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 0 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 1 0) :: stateWiresD n (ids >>> 1)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 1 0) :: stateWiresS n (ids >>> 1)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 1 0 (NN s)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_107 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_107 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff00ff00ff00ff000000000000000000ff00ff00ff00ff00, 56), (0xcccccccc00000000cccccccc00000000cccccccc00000000cccccccc, 30)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_107 == dom_107) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_107 goalM u ys) : RunD dom_107 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_107 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
theorem checked (s : Nat) (hs : s ≤ 4) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_107 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 1 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_107 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_107 roots_107 goal_107 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_107 goal_107 := by
    have h0 : isConstB dom_107 goal_107 = false := by decide +kernel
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

end S_107

theorem low_107 : Lower dom_107 roots_107 goal_107 5 := S_107.noCircuit

theorem low_118 : Lower dom_118 roots_118 goal_118 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x550055000000000055005500000000, 16, 48)] (by decide +kernel) (by decide +kernel) low_86

def isoMv_109 : List (Nat × Nat) := [(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]
theorem low_109 : Lower dom_109 roots_109 goal_109 5 :=
  lower_iso isoMv_109 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_107

theorem low_95 : Lower dom_95 roots_95 goal_95 8 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaaaaaaaa00000000aaaaaaaa, 72, 73), (0xff00ff0000000000ff00ff00, 65, 73)] (by decide +kernel) (by decide +kernel) low_86

namespace S_123
def pairsG : List (Nat × Nat) := [(2, 66), (3, 67), (8, 40), (9, 41), (9, 73), (10, 42), (10, 74), (11, 43), (11, 75), (16, 48), (16, 80), (17, 49), (17, 81), (18, 50), (18, 82), (19, 51), (19, 83), (24, 56), (24, 88), (25, 57), (25, 89), (26, 58), (26, 90), (27, 59), (27, 91), (32, 40), (32, 48), (33, 41), (33, 49), (34, 42), (34, 50), (34, 98), (35, 43), (35, 51), (35, 99), (64, 66), (64, 80), (65, 67), (65, 73), (65, 81), (72, 73), (72, 74), (72, 88), (72, 104), (96, 98), (96, 104), (96, 112), (97, 99), (97, 105), (97, 113)]
def r1sG : List Nat := [2, 3, 8, 9, 9, 10, 10, 11, 11, 16, 16, 17, 17, 18, 18, 19, 19, 24, 24, 25, 25, 26, 26, 27, 27, 32, 32, 33, 33, 34, 34, 34, 35, 35, 35, 64, 64, 65, 65, 65, 72, 72, 72, 72, 96, 96, 96, 97, 97, 97]
def r2sG : List Nat := [66, 67, 40, 41, 73, 42, 74, 43, 75, 48, 80, 49, 81, 50, 82, 51, 83, 56, 88, 57, 89, 58, 90, 59, 91, 40, 48, 41, 49, 42, 50, 98, 43, 51, 99, 66, 80, 67, 73, 81, 73, 74, 88, 104, 98, 104, 112, 99, 105, 113]
def mpG : Nat := 0x3ffffffffffff
def pool6G : List Nat := [106769183551568, 106769183549513, 38600084301872]
def xsM : List Nat := roots_123.map (· &&& dom_123)
def goalM : Nat := goal_123 &&& dom_123
def NN : Nat → Nat
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 6, 0 => 0x60d528e8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f0f0f000000000f0f0f0f00000000f0f00000f0f00000f0f00000f0f0000f000f000f000f000f000f000f000f00c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0ca0a0a0a0a0a0a0a0a0a0a0a0a0a0a0af0f0f0f0f0f0f0f0000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 6, 0, 0 => 0x2c6886
  | _, _, _ => 0
def stateW : Nat → Nat
  | 6 => 22
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 124 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfc01ff8000000000001fffe0003c0007f807f00007e1e1e1e3e039c6666666bfff800000000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfe01ffaaaaab2449255fffe004bd04aff807f0922fe1e1e1e3e079c6666666bfffc81555553
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 50 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 50 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 6 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 6 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 6 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 6 then wireAt i else 0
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_123 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_123 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_123 goalM u ys) : RunD dom_123 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_123 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
private theorem z5 : ∀ i, 0 ≤ i → i < 0 → Z 5 i = true := by omega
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
  scr dom_123 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_123 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_123 roots_123 goal_123 7 := by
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

theorem low_123 : Lower dom_123 roots_123 goal_123 7 := S_123.noCircuit

namespace S_126
def pairsG : List (Nat × Nat) := [(2, 66), (4, 68), (6, 22), (6, 70), (8, 40), (10, 42), (10, 74), (12, 44), (12, 76), (14, 30), (14, 46), (14, 78), (16, 48), (16, 80), (18, 22), (18, 50), (18, 82), (20, 22), (20, 52), (20, 84), (24, 56), (24, 88), (26, 30), (26, 58), (26, 90), (28, 30), (28, 60), (28, 92), (32, 40), (32, 48), (34, 42), (34, 50), (34, 98), (36, 44), (36, 52), (36, 100), (38, 46), (38, 54), (38, 102), (64, 66), (64, 68), (64, 80), (72, 74), (72, 76), (72, 88), (72, 104), (96, 98), (96, 100), (96, 104), (96, 112)]
def r1sG : List Nat := [2, 4, 6, 6, 8, 10, 10, 12, 12, 14, 14, 14, 16, 16, 18, 18, 18, 20, 20, 20, 24, 24, 26, 26, 26, 28, 28, 28, 32, 32, 34, 34, 34, 36, 36, 36, 38, 38, 38, 64, 64, 64, 72, 72, 72, 72, 96, 96, 96, 96]
def r2sG : List Nat := [66, 68, 22, 70, 40, 42, 74, 44, 76, 30, 46, 78, 48, 80, 22, 50, 82, 22, 52, 84, 56, 88, 30, 58, 90, 30, 60, 92, 40, 48, 42, 50, 98, 44, 52, 100, 46, 54, 102, 66, 68, 80, 74, 76, 88, 104, 98, 100, 104, 112]
def mpG : Nat := 0x3ffffffffffff
def pool6G : List Nat := [79276977570882, 41893347338288, 79276742689872, 41894324217904, 105716796248130, 79225404408396, 30899207160342]
def xsM : List Nat := roots_126.map (· &&& dom_126)
def goalM : Nat := goal_126 &&& dom_126
def NN : Nat → Nat
  | 6 => 22
  | 7 => 15
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 6, 0 => 0xe67bf2ebcf097fc5cbfa0de6a419e32195b1f3728870eb76659ff4e5646b093c59c88df74d2160bd3f4e9aff3bcdf8e036b6673e2e716b0e25ff5e98233de51b20b6c2f51c041e2e0f05e6d30bbcc18e0794ed700726689d
  | 7, 0 => 0xef1d8f74c9dcc0d1c4b9451abe7047f69eb586be63fab46e60b05f565f4485974900c2cb45cf79b544996c48407e1838317f9f3e2faee1db17d70c30
  | 8, 0 => 0x14e06d24
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaaaa0000aaaa0000aaaa0000aaaa000044444444444444444444444444444446aaaaaaa800000002aaaaaaa8000000055555050555550505555000055550000aa00aa00aa00aa00aa00aa00aa00aa0141414141414141414141414141414142222222222222222222222222222222255555555555555550000000000000000
  | 0, 1 => 0xaaaaaaaaa0a0a0a0aaaaaaaa0000000155555555555555555554000155540002aaa80002aaa8000000000000000000044444444444444444444000044440000aaa0aa00aaa0aa00aaa0aa00aaa0aa01555554015555540155555401555554000002aaa80002aaa80002aaa80002aaa80000000000000005555555555555555
  | 0, 2 => 0xaaaaa0a0aaaaa0a0a0a0a0a0a0a0a0a155551111555511115555111155551112222000022220000222200002222000050505050505050504040404040404040a8a8a8a8a8a8a8a8a0a0a0a0a0a0a0a155415541554155415401540154015400000002a8000002a8000002a8000002ad5555500555555005500550055005500
  | 0, 3 => 0xaaaaa0a0aaaaa0a0aaaaa0a0aaaaa0a111111111111111100000000000000002aaaaaaaaaaaaaaaa82828282828282850505050505050500000000000000000a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a901010101010101010101010101010102aaaaaaaaaaa80002aaaaaaa8000000005050505050505050505050505050505
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 6, 0, 0 => 0x415471058a71dc2062d862a818a718680629c730818a790820629c418818a780820679c620819051882962b8620b58a718980629d620818aa105206414e31198a4188206
  | 6, 0, 1 => 0x2a8e1c018a71f43c629c7bd018a30e1206c9c620818a719b006
  | 7, 0, 0 => 0x28c4148180538c380320a718820729c620d40e538c41035cae38c410394e3104c0729c620e80e0414e31058bf38c410394e3d8820729c620a40e02a8e20818a718820f394e3e88207
  | 8, 0, 0 => 0xa7188206
  | _, _, _ => 0
def stateW : Nat → Nat
  | 6 => 34
  | 7 => 39
  | 8 => 34
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 127 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3fffc003ff8e3e3e3192f01ffc000000000000ffff0000f0003fc03fc0007e0e0e0f8e001c7070739b7ff8000000000
  | 0, 1 => 0xf01ffc0000003ff800ffff0000000000000000000001c1c0000f0003ff83fc03c000ffffff0fffffc0003ffc007fffffffff
  | 0, 2 => 0x1f838383e380071cffffe6d0000007070000007000000e0c001f838383e383c000ff00ff0f0fffc000003c3c000ff00ff0
  | 0, 3 => 0x1f83ffffe38000000000000ffff838383e38000000000000001ff3f3f3fbc007000000e0cf01ffc0000003ff81f1f1f071
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x84892bfffc813bb0e3c3c3192f81ffd25252c29b6caffffb0e4f0497fc03fc0897e0e4e4f8e113c70f0f39b7ffc90929294b
  | 0, 1 => 0xfa5fff27276ebffedaffffb4f8480024a4800044e183c3ca4d4f0d97ff93fd33e36fffffff47b76d400037ec0036f6d6d6b4
  | 0, 2 => 0xa6df83dbdbe3a56f5effffe6d000820f0f081089780a4a4f0e337fc3d3d3f3dbd5a5ff80ffa307240000002f3e125ff92ff0
  | 0, 3 => 0xa6dfabffffe3844c101010849ffffc3dbdbf3c89480808090a337ff3f3f3fbc007002424e0cfc9fff6f6d2c37681f1b1b071
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 50 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 50 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 32 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 32 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 32 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 32 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 6 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 5 => 3
  | 6 => 17
  | 7 => 20
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xa9d973898498a4e603bca6e0
  | 6, 0 => 0xd53f521ecf9c5139b1a57ba2affe837babe7c392ab9b8b0da89946bc9466a0058be29df25204903b51b857b62f2285752cc3c1982c77891322826ce21e1952e614e06d24
  | 7, 0 => 0xfb022fcedd5a9d66caad8994afb03a38a95904f9a6db65159f0900429ea5623e91edaff877c76deb777b35666b3ea211635d6ed13b20f4e134e3af232ebb9d352cdfff61183a16db14e06d24112cbf77
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x5080c8404c20200000000a8400c200e100
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 17 (i % 32)
def CV : Nat → Nat → Nat
  | 5, 0 => 0x88
  | 6, 0 => 0x78e8d275f1b23
  | 7, 0 => 0x7246db91b7246db
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_86 roots_86 6 s ws hint
  | 1 => checkCutEntry dom_118 roots_118 7 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 3 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_126 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_86 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_118 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_126 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_126 == dom_126) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_126 goalM u ys) : RunD dom_126 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_126 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
private theorem z5 : ∀ i, 0 ≤ i → i < 0 → Z 5 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 16 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_16 : ∀ i, 16 ≤ i → i < 22 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 6 16 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 22 → Z 6 i = true := (range_split z6_0 z6_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7 : ∀ i, 0 ≤ i → i < 15 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 15 0 = true)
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

def isoMv_125 : List (Nat × Nat) := [(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]
theorem low_125 : Lower dom_125 roots_125 goal_125 7 :=
  lower_iso isoMv_125 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_123

namespace S_127
def pairsG : List (Nat × Nat) := [(2, 66), (3, 67), (4, 68), (5, 69), (6, 22), (6, 70), (7, 23), (7, 71), (8, 40), (9, 41), (9, 73), (10, 42), (10, 74), (11, 43), (11, 75), (12, 44), (12, 76), (13, 45), (13, 77), (14, 30), (14, 46), (14, 78), (15, 31), (15, 47), (15, 79), (16, 48), (16, 80), (17, 49), (17, 81), (18, 22), (18, 50), (18, 82), (19, 23), (19, 51), (19, 83), (20, 22), (20, 52), (20, 84), (21, 23), (21, 53), (21, 85), (24, 56), (24, 88), (25, 57), (25, 89), (26, 30), (26, 58), (26, 90), (27, 31), (27, 59), (27, 91), (28, 30), (28, 60), (28, 92), (29, 31), (29, 61), (29, 93), (32, 40), (32, 48), (33, 41), (33, 49), (34, 42), (34, 50), (34, 98), (35, 43), (35, 51), (35, 99), (36, 44), (36, 52), (36, 100), (37, 45), (37, 53), (37, 101), (38, 46), (38, 54), (38, 102), (39, 47), (39, 55), (39, 103), (64, 66), (64, 68), (64, 80), (65, 67), (65, 69), (65, 73), (65, 81), (72, 73), (72, 74), (72, 76), (72, 88), (72, 104), (96, 98), (96, 100), (96, 104), (96, 112), (97, 99), (97, 101), (97, 105), (97, 113)]
def r1sG : List Nat := [2, 3, 4, 5, 6, 6, 7, 7, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13, 14, 14, 14, 15, 15, 15, 16, 16, 17, 17, 18, 18, 18, 19, 19, 19, 20, 20, 20, 21, 21, 21, 24, 24, 25, 25, 26, 26, 26, 27, 27, 27, 28, 28, 28, 29, 29, 29, 32, 32, 33, 33, 34, 34, 34, 35, 35, 35, 36, 36, 36, 37, 37, 37, 38, 38, 38, 39, 39, 39, 64, 64, 64, 65, 65, 65, 65, 72, 72, 72, 72, 72, 96, 96, 96, 96, 97, 97, 97, 97]
def r2sG : List Nat := [66, 67, 68, 69, 22, 70, 23, 71, 40, 41, 73, 42, 74, 43, 75, 44, 76, 45, 77, 30, 46, 78, 31, 47, 79, 48, 80, 49, 81, 22, 50, 82, 23, 51, 83, 22, 52, 84, 23, 53, 85, 56, 88, 57, 89, 30, 58, 90, 31, 59, 91, 30, 60, 92, 31, 61, 93, 40, 48, 41, 49, 42, 50, 98, 43, 51, 99, 44, 52, 100, 45, 53, 101, 46, 54, 102, 47, 55, 103, 66, 68, 80, 67, 69, 73, 81, 73, 74, 76, 88, 104, 98, 100, 104, 112, 99, 101, 105, 113]
def mpG : Nat := 0x7ffffffffffffffffffffffff
def pool6G : List Nat := [42997170710576, 32003433251606, 106717711050825, 106777636393028, 106769080009794, 106769805223985, 31951474934294, 79276759532368, 29752451679254, 23258879635478, 106768848459345, 106820586062436, 40806738695728, 30848086913302, 21059438389296, 43049114677288, 29752451672086, 106768848459331, 106820586066020, 106760256493104, 16557355387176, 42997170710594, 41893364181296, 106735446009904, 42997172147760, 106820620142914, 105665444131152, 43005760645188]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 4 => 1
  | 5 => 12
  | 6 => 86
  | 7 => 528
  | 8 => 335
  | 9 => 26
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xe0b086cc
  | 5, 0 => 0xdffbe34dc85bc5f49da9a57a7118127c54c836c44c1ebd483960ce002631be431d1ba1440fcb8e2c0b58d64c03640c09
  | 6, 0 => 0xa497a364a1ae9b8a9f155b009aed567d9ad19c1e86bf8aa981816be3806e37ab789afcba75f4014970636efd6ddc12c16a515d316a4082c96587b8905dc518ff5d08d1955b3f7d8d5a45abab57d3ec0256be3125551134a45442b43253d3ebcb51fd58044f69f53e4ed766a84e01af464dcc76ac49aed6e946f0e5454629dd204569472a4116f44440a0e1303c3d35ab39a0d22d380b6bdb37a056a43701c37136fbc8d335c52ac334ebbf4432675359300a0c6e2f30a0ef2e292552283526f325a023fe2197b3da20b8093b1e9de2261c08475c1b6435cc1a16ae91164d290714bf5acb0f3285f20c3eb3e407133ec002b2512a01c3407e01127f170043b72d
  | 6, 1 => 0xf8da7e39f5d78a13f39df49bf39af2ebf01c0fefef5d1a3fe996b52fddbec642da5674d5d8dcebe1cea59d7fc7a72275c24a8f87c172fcedbed16c81b4a4ebb8b37eaaefb1c02771aec3aa8dadf4fb33ad60fbfba90ced4b
  | 7, 0 => 0x147d522614415da41426747f13cca60e1385109f1381e6ae1320e2ab12a9d8d612542bc4124b489e12468c3812378f8012373fbc1170a81411279cb410c61fff106f59aa0f6354fd0e7de2730e150fb00dd129210d1c85c60c902a490c110c300bddb3820babf4c40b85f5980b6c7e5f0b4507a70b1f9a650a35e04f09ecdd2d09c6e8030959526e08ae8b74087b508f0877c8980853a23f06a874ac06a58873067fba65065dcefb060dadcc05d2bf3e05a057010585680904c274a2049c212e037b8987037b259f036f62ef03436add02faa2e102c0323a02a5da070217f6ea01c52ed10127e61400ed565700e3454100a61875008fe1ab008fd607004b39bd
  | 7, 1 => 0x25c134f6259602d125592b36251ff9a024e8ef762457c97323daaaca237703202312661722fe1ce922c9928a22bed460222c7996221de1df21ef650521e8de3c218bec962179fbd521743e49211b53ae20cf6a4720917237208e22142065e2011ffdbfd21fe61bc21fd22f9c1fb278471f951b0b1f66ba531f4122561ebf99781e40eba91e2f3b0d1d7a3f171d524b421c2ddfdb1bd8fca61bb369261b4ae3291b04a7031ae187861a4cf7cf1a42a17d1a20e2ee1a17114719d173c119a027c1195b1c34190ad31a190ab65718d90b411885cd5417f2add51719d9ef1700d23a165ad6cc162a77ff1626f00815fec2cc157da31b157ca42815497591149189b6
  | 7, 2 => 0x3b62f6703b3596cf3b1ec6503af7f12a39a480be398eef70393d1a3838087fa7380135dd37ffac0337754f5e35d2f73e35b226313593553c357a787a3504a78033abf1fe338d823f3375498133444f003315346132c67f74327dfa0531fd01b2310a3f4f30fc9c9530ea050630e893b330bea46a308d7105307d7e7c2fce1aa02fa77c282f3605002f3496002ea2529b2c381aa62bf013192bdfc8002bba257a2b895bc02b2ee6b12b2191372adb17f52a838c252a2a827c2a23497e29ab40a129a939cc295b61562904cf2528e7344628c575b7287f4ca92879f2b5286584982814a99327de9f9a27daf6192743af6f26e3e351265d76572634f4c4263428a3
  | 7, 3 => 0x523ac7af50767cff505c8c79504aecc94fdab0ff4fabcb124f9b58fd4f381fb74e04f6154de81f684d7ce0cc4d324cba4cafc42b4ca12d4d4c2b8cc64bec6c984aa167104a50ca294a39303b4a323b80498c6bec48ce6b2848471d164842ea9147bb4e7546f854c646dc67bc468d3aa1467018b645c9e80e45c215834575c7ca4417dafc436d60a6434e2aa4434e044742ea6715428bfec1427d6d00426a403241c1df4a417fc094412de94d3fedb9963fcdf0de3f8ec7693f6084283f3f760b3f2292773e7243073e64f3fa3e60d2653e466f023d9d45353d306db33d2f48c03cf65b663cf23fa03cd70c963c766e513c338dad3c1464d73c09677a3b6da702
  | 7, 4 => 0x708c04e0706e71056f5155366f30e1746f09a3396eaa77906e93a4626df9b6296ddc12c16d7144b56c6033e76c51769d6a281638689eb540688690d16819602567cdcc3e678a283067435ca366e9484064be03cd6482279c6444e2776444381b64271bc164010962630a18df62fb681962fa3f2961e7721761d0533a61b2090b619bbb0c5f57bf115e4440955ddcb2805d557ca95beec3b25be1c1aa5bc1c96e5bb897685adb568259ea1b6859e6eac659c0a23559b0e187596bc799593190ac58f4a84f5843081a57e9e9835746a60f56522feb55e5f96d55ac8abb5595cf5454ab2a7e5455a1155439f5e05410e65d5402e19b52fb25a852f4a70a528434c4
  | 7, 5 => 0x91594fe8913fc5b29113a2ba90fc68cc90c687649004c8ca8f7116658f01ead58e727eb78e4cb0b78d391bff8d32f1478cd2baf08c7d73028b00c48f8a77fd96899439818951777288816c498876fd14884a06e7881bae098798f628878f1fd98739ef8786bf8aa986a4b7d6867f203585ab3a86859514ce85614da484acf0ae8490354684601dc6845e76be83ad5b2583337b9382649a208225cf018221f49b80a908898090baef7fee75a57ea358697e8f65687e738c597e17f8337e0913087d1c10647cfc958b7c0960437c06d0a07b4e07a07a89c99f79e874f878bfda4377ac7588776d562d758e53bf739859d47200dd8a71e38252713c407e709b34bc
  | 7, 6 => 0xbcb499b3bc8c5f21bc512c50bbd46856b9b17a84b88c586ab7a1f54db75b83f5b6c19e31b6925245b5582c3eb48a66c7b421048bb3d81c57b3498545b2ca0770b2b65ccfb2507e3cb223d84ab08b28f8b0040d53afa095e0adb33eccac5bd2c7ab1e6490aad9a13caaade878aa6b51dfa93692e9a5eb437ea5577d20a552506ba506abcfa500c3e0a4f2a2eda4b31deca3f43a8ba3e2ffe5a3d147f0a2feb719a2ac61d5a13dc0a3a0fc0317a0c698b29f73db939f6208409f06181f9ef1b5419e9fc99c9e0341399d1cd3b69cf143809c9afb419a3e7239971b8fdd966ea3a3965f42d8958a314094e862f8945c46099407cf0c9402932593e5cbe9915c34cf
  | 7, 7 => 0xeaf91bcfe986a278e8551ca6e8513285e60d6ff8e5d3c32de4b88c32e4205b86e0d5b63ae0b01c0ee0a04c60e02fe6a6df2f56a6de98d7abde7a2fb9de50faa1dbbe72bfdb69d66cdb2135bedb028047dac56bb6d90dbaecd8284862d654ba97d5a5ca46d411b917d39c51fed15ac8aad045cd86d0298d22d02833bad01ebc8fcfd71f6ecfb0dcf9cf007eb0cdf0fa00cd679067cd1e72efcc57ed5fcc2a1858c8ea9f01c795bb3bc5f8d7a5c5d810bac56630fac4ffd09cc3a56837c38d4b17c3246cf4c2aac395c244f79fc17e92afc153693cc0c99b53bff34b80bfe9d392bfdf6843bf76e934bf5b2425beab764abe6838b1be455becbd967b26bd8f8998
  | 7, 8 => 0xfe1ab7c0fd9c6aa0fba767a1fb6867f0f665e77af4d3bca8f2e64f6cf20468d8f1954b2ef0e92665efd50b66ef3b0134eea153a7ee311c15edbdd211eb8c765f
  | 8, 0 => 0x28c93b4a28c111d327b71d742617efd525eb3ab625050bbd247054db24582c8423d66c0120d44a151fdcceb81fb13e821ee09f861ebe6d631eb50f501e4a28f41d29cf891cf51ab41b0398801a69146e1a19358c19cec221191da05118c949bb1884162217beeb92179e92531783eafc166078f41634e8be15ecdf7b15c9f8f41526407d14e4c63813e03d4013741cbf13525e1412034bf411a74fbc1147512f1134d98b10cf47f71088948f0f6354fd0f4b63b70e5087eb0e24f7b50e1ba54d0df015170c6a0e1c0c5d09e50c3965cf0c00dc9d0bfe0a830a944c7d0a7c280e072f7f9a0681adb406561d7e05f4cff002c61e3b0163536b0067243900274461
  | 8, 1 => 0x479fc9944747e7a84729fcca4719203d46a7880d467d24f3451cc42c451304ac44e8ce4a44a1f91242535996416b83fa41579f7d4129e34b410ecc9940cb0052404bf1994005044c3fb6052e3f6bf1183ea9d6383e70b6583c98140b3bec44403ab9038339a40a0839a231d338b5980337e13b5d37933a553758d8c136ba1cb136703943360b263135fd664935d682b235d1d61334a6bbf33415ef493380ffa7331bd8e232c6f131326090e2316461b03158e5f730ef0df92eeb9d9e2ecb0af82ecb07db2e8161812e5ad0f42de250752dc2dfc42d9c2f0a2d85324f2d137bb42d121e5d2c6d94d32b61d0852a68cb132a23fcd82a134ad9299e18fb28d33cda
  | 8, 2 => 0x6ba28d866aad1ab5698745fb691c354e67fe436466a00faf66337e2b65a3f96a650d0185641f1403640b0b216360efc362fb68196256236e61c4ca0961ba2ea661aab76f60de9ed75ed814615e76f40d5e46c38d5e10b92b5df314645d220a4f5d16d8ca5c09abb45b0a368f5abc8ed05a9e160e5a4f1bf45a3189ca58afec95587c40115843cc14582b812f57273c3756cab362554ef10453f686ff53203740530624a652f4ce4052f4a70a52eae3c052da947052c743405288adbf528823fa4fd860234fd261444fa6d10e4f47666b4d7b386b4d6518eb4d5b0f1f4d3988b54c9babef4c976bcf4b8cf7014b6166cb4a3e124248812873485d335648262bfc
  | 8, 3 => 0xa2856c09a0cdf1f59c702a6a9ac5a49b9a1ae87b99f353819749932f973ed5bb94be327a93ef512a92e0a5cc92b76c1d925f47ca8f50254b8f0439188e53f6198e158a828d2ca4e58d0962348cf5db518bf9ac1f8a80765f8a4c211087229b29869920c3863e8dca86391e8785ed797e85d3cf87843c13038379858d82bdd06b80a4cea980761e00800819bd7eb1fcf27e439ce07dc3de7e7caee35a7b71e4607b6994847b4f81ea7a915ed17a4a86af796de2c7781bbe8876f5200b7656ba3b7610422375f50447757993917546e97a7432ac4a73d65445739aba4d737e3fee72f0848b7261ed7971d18b3771a5fb017168e670712eded3700d6a296ba5f3e6
  | 8, 4 => 0xdeea97d0dde4342cdbfc84aadb9cc1d4db6181a4db194a79d9f17f01d980a4dad90dbaecd8bf007fd8233b4ed80310c6d7575791d744e4e4d4950c5cd2e7ae7fd12c1989cf2a06eacc8c9805cb56f0a8ca247a61c93813c2c88e04d1c7621f24c749d4ecc6d1527ac6b2f67dc550af1cc4c3a943c2938dd3c2797b39c2626d80c25b793ec2054b3fc1c7c6d9c1905420c01f313fbf6fd654bf45b7d7bceb6dddbcceae0abcb47917bb004d94b9a197a3b94a71c2b8a6039ab73e5207b6c71285b655f301b2de2e72b2aee19fb1b9b89caf29480eac36fad4aba938e9aba72f48a9dcb0daa9167427a8836763a87d0737a787a77ba7699ab9a570bcdca443ceb6
  | 8, 5 => 0xfb615ed6faea3f8cf5d284e5f4eb2b32efd70c9eef8f5aa1ef463ff4ee43f5cfeb6b4fc6e5439b84e3db6be9e3d5c774e144e1cae0d5b63adf7e4a35
  | 9, 0 => 0xfbb07c3ff4ea3e47dec9a6b6d54d50f2cd3d5fe9c56e85b2b777c4cfac905a35aa83b7faa4c8726f904481bd867a875885e9baae7be7163e4d8b8bdc3f2081f130be63352a92cbe4227957f714675938120d0f3e11f2fca40ebf39420c51f0e90a79ceff06b831c8
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffffffffffffffffffffffff00000000ffff0000ffff0000ffff0000ffff0000ff00ff00aa00aa00ff00ff00aa00aa00ffffffffffffffffcccc0000cccc0000ffffff00ffffaa00ffffff0000000000ffffffffffffffffffff0000ffff0000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0cccccccccccccccccccccccccccccccc
  | 0, 1 => 0xffffffffffffffffc0c0c0c0c0c0c0c0aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaffffffff00000000ffffffff00000000ffffff00ffffaa00ffffff00ffffaa00f0f0f0f0f0f0f0f0f0f00000f0f00000ffffffffffffaaaaffffffff00000000ffffff00ffffaa00ffffff00ffff0000ffffffffffffffff0000000000000000
  | 0, 2 => 0xffffffffeeeeeeeeffffffff00000000ffffff00ffffee00ffffff00ffff0000ffffff00fafafa00ffffff0000000000f0f00000f0f00000f0f00000f0f00000fffffffcfffffffcffffff00ffffff00c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0fffffcfcfffffcfcffff0000ffff0000ff00ff00ff00ff00ff00ff00ff00ff00
  | 0, 3 => 0xffffffffeeeeaaaaffffffff0000000033333333333333333333333333333333ffffffffeaeaeaeaffffffff00000000ffffffffffffffffcccccccccccccccccccccccccccccccc0000000000000000fffffffff0f0f0f0ffffffff00000000fffffffffffffafaffffffff00000000ffffff00ffffff00ffffff00ffffff00
  | 0, 4 => 0xffff0000ffff0000ffff0000fffffffff0f0fffff0f0f0f0f0f0f0f0f0f0fcfcfcfcfcfcfcfc00000000000000000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0000000000000000fffffffffffffffffffffffffafafafaffffffff00000000ffffffffffff0000ffffffff00000000ffffccccffffcccccccccccccccccccc
  | 0, 5 => 0xffff0000ffff00000000ffff0000ffffffffaaaaffffaaaaffffaaaaffffaaaacccccccccccccccccccc0000cccc0000fffffafafffffafaffff0000ffff0000ffffffffeeeeeeee0000000000000000fffff0f0fffff0f0fffff0f0fffff0f0fffffffffffffffff0f00000f0f00000ff00ff00ff00aa00ff00ff00aa00aa00
  | 0, 6 => 0xffffffffffffaaaa0000000000000000fff0fff0faf0faf0ff00ff00aa00aa00fcfcfcfcfcfcfcfcf0f0f0f0f0f0f0f0fff0ff00faf0aa00fff0ff00faf0aa00ffffff0000000000ffffff0000000000eeeeee00eeeeee00eeeeee00eeeeee00fcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcffffccccffffccccffff0000ffff0000
  | 0, 7 => 0xff00ff00fa00fa00ff00ff00aa00aa00000000000505050500000000ffffffffccccccccccccccccc0c0c0c0c0c0c0c0ffffff00eeeeee00ffffff00eeeeee00cccc0000cccc0000cccc0000cccc0000ffffffffaaaaaaaaffffffffaaaaaaaaffffff00ffffaa00ff00ff00aa00aa00000000000000000000000000ffffffff
  | 0, 8 => 0xcccccccccccccccc3333333333333333c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3ffffffffffff0000ffffffffffff0000000000000000555500000000ffffffffffffff00ffffff00ffffff0000000000f0f0f0f0f0f0f0f0c0c0c0c0c0c0c0c0cccc3333cccc3333cccc3333cccc3333fffffffffefefefeffffffff00000000
  | 0, 9 => 0xfffffefefffffefe0000000000000000fcfcfcfcfcfcfcfcc0c0c0c0c0c0c0c0ff00ff00ee00ee00ff00ff0000000000ffffff00ffffff00ff00ff00ff00ff00ffffaaaaffffaaaa0000000000000000000000ff000055ff000000ff000055ff00ff00ff00ff00ff00ff00ff00ff00ffffff0000ffff00000000000000000000
  | 0, 10 => 0xfffffffffffffffff0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0000000000000000005050505050505050505050505050505fffffffffafafafafffffffffafafafafefefefefefefefeeeeeeeeeeeeeeeeeffffff00ffffff00ffccff00ffccff00ff00ff00ff00aa00ff00ff00000000000000ffff0000ffffffff0000ffff0000
  | 0, 11 => 0xfffffafafffffafaaaaaaaaaaaaaaaaa000000ff000000ff000000ff000000ff32323232323232323232323232323232eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeffffeeeeffffeeeeffffeeeeffffeeeecccc8888cccc8888cccc8888cccc8888000000003333333300000000ffffffffffffffffeeeeeeeeffffffffeeeeeeee
  | 0, 12 => 0xfffffafafffffafafffffafafffffafafafa0000fafa0000fafa0000fafa0000fafaaaaafafaaaaafafaaaaafafaaaaa00000000ffffffff00000000fffffffffffffffff0f0f0f0fffffffff0f0f0f0fffff0f0fffff0f0ffff0000ffff0000eeeeeeeeeeeeeeee0000000000000000ffffffffeeeeeeeeffffffffaaaaaaaa
  | 0, 13 => 0xfafafa00fafafa00fafafa00fafafa00fff0ff00fff0ff00fff0ff00fff0ff00ffffffffccccccccffffffff0000000011115555111155551111555511115555fffffff0fffffff0ffffff00ffffff00fff0fff0fff0fff0ff00ff00ff00ff00fffffff0fffffff0ff00ff00ff00ff00ffffeeeeffffeeeeeeeeeeeeeeeeeeee
  | 0, 14 => 0xffffaaaaffffaaaaaaaaaaaaaaaaaaaa000f00ff000f00ff000f00ff000f00fffefefefefefefefefefefefefefefefec8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8ccccddddccccddddccccddddccccddddffffffffffffaaaaffffffffffffaaaafefefefefefefefef0f0f0f0f0f0f0f0fafafafafafafafafafafafa00000000
  | 0, 15 => 0xfafafafafafafafafafafafafafafafaffffccccffffccccffffcccccccccccc050505050505050500000000000000000000555500005555000055550000555501010101010101010101010101010101ccccffffccccffffccccffffccccffff0000cccc0000cccc0000cccc0000ccccfafaaaaafafaaaaa0000000000000000
  | 1, 0 => 0xfffffafafffffafaffffaaaaffffaaaaffffffffffffeeeeffffffffffffeeeeffffffccffffffccffffff00ffffff00ff00ff00ff00ff000000ff000000ff000505050505050505fffffffffffffffffafafafafafafafa0000000000000000eeeeeeeeeeeeeeeeee00ee00ee00ee00bbbbaaaabbbbaaaabbbbaaaabbbbaaaa
  | 1, 1 => 0xeeeeaaaaeeeeaaaaeeeeaaaaeeeeaaaa03030303030303033333333333333333ffccffccffccffccff00ff00ff00ff00fcfcfcfcfcfcfcfcccccccccccccccccffffaaaaffffaaaafafaaaaafafaaaaaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeafefeeeeefefeeeeefefeeeeefefeeeeefffaff00fffaff00fffaff00fffaff00
  | 1, 2 => 0xf0f00000f0f0000ffff0000fffff0f0f0f0f0f0f0f0ffffffffffffffff0000000000000000f0f0f0f0f0f0f0f0ffeeaaaaffeeaaaaffeeaaaaffeeaaaaaaaaaaaaaaaaaaaaffffffffffffffff0000ff000000ff000000ff000000ff00afafaaaaafafaaaaafafaaaaafafaaaaffffaaaaffffaaaaffaaaaaaffaaaaaa
  | 1, 3 => 0xf0f0f0f0f0f0f0f0f0f00000f0f000033332222333322223333222233332222ffccaa88ffccaa88ffccaa88ffccaa88f1f1f1f1f1f1f1f1f1f1f1f1f1f1f1f1ffffccccffffcccc0000000000000000ffffffccffffffccffffffccffffffcccc00ff00cc00ff00cc00ff00cc00ff000000fafa0000fafa0000fafa0000fafa
  | 1, 4 => 0xeeeeeeeeeeeeeeeeaaaaaaaaaaaaaaaaff33ff00ff33ff00ff33ff00ff33ff00fffffffffafafafaaaaaaaaaaaaaaaaaffffffffffffaaaaffffffffaaaaaaaafafafafafafafafaaaaaaaaaaaaaaaaa33333333333333333030303030303030fafafafafafafafaffffffffffffffffffffffffffffccccffffffff00000000
  | 1, 5 => 0x3030303030303030303030303030303fffffffffafafafa0000000000000000ccccccccccccccccccccffffccccfffff3f3f0f0f3f3f0f0f3f3f0f0f3f3f0f011111111111111111111111111111111000000000000ffff00000000fffffffffefeaaaafefeaaaafefeaaaafefeaaaaffff0000f0f00000ffff0000f0f00000
  | 1, 6 => 0x1111000011110000111100001111ffffffffffffffffff00ff00ff00ff00ffccffccffccffcc0000000000000000ffffffff11111111ffffffff11111111ffccff00ffccff00ffccff00ffccff00ffffaaaaeeeeaaaaffffaaaaeeeeaaaa00005555000055555555555555555555babababababababababababababababa
  | 1, 7 => 0xffffffffccccccccffffffffccccccccffff0505ffff0505ffff0505ffff0505eeeeeeeeeeeeeeeee0e0e0e0e0e0e0e0cccccccccccccccccccccc00cccccc00aaaaaaaaaaaaaaaaaaffaaffaaffaaffffffaaaaffffaaaafffffffffffffffffafafafafafafafafafa0000fafa0000ff0fff00ff0fff00ff0fff00ff0fff00
  | 1, 8 => 0xffffffffaaaaaaaaffffffffffffffff00003333000033330000333300003333fefefefefefefefe0000000000000000ffffccccffffccccffffccccffffccccfffcfffcfffcfffcff00ff00ff00ff00fffffcfcfffffcfcfffffcfcfffffcfceeeeeeaaeeeeeeaaeeeeeeaaeeeeeeaaffcc0000ffcc0000ffcc0000ffcc0000
  | 1, 9 => 0xffffffffc0c0c0c0ffffffffc0c0c0c0fffffafafffffafafafafafafafafafaccccfcfcccccfcfcccccfcfcccccfcfcff00ff00ff00ff00ffffff00ffffff00aaaaaaaaaaaaaaaaeeeeeeeeeeeeeeeeffffff00ffffff00ffffff00ff00ff0000000000111111110000000011111111ffff0000ffff0000ffff0000f0f00000
  | 1, 10 => 0x55550000000000005555fffffff0fffffff0fffffff0fffffff0f0f0f000f0f0f000f0f0f000f0f0f00000000000000000003333333333333333000f000f000f000f00ff00ff00ff00fff0f0fffff0f0ffff0000ffff0000ffffaaaaaaaaaaaaaaaaffffaaaaffffaaaaffffffff0000ffffffffffff0000ffff
  | 1, 11 => 0x11111111111111115555555555555555ffffff00fff0ff00ffffff00fff0ff00aaaaaaaaaaaaaaaaaaaaffffaaaaffffffffeeeeffffeeee0000000000000000ffffeeeeffffeeeeccccccccccccccccffff0000ffff0000cccc0000cccc0000ffffeeeeffffeeeeffffaaaaffffaaaaf0f0f0f0f0f0f0f0e0e0e0e0e0e0e0e0
  | 1, 12 => 0xffff0000ffff00000000555500005555ffffffffffffffffffffffff000000ffffffffff000000ffffffaaaaffffaaaaffffaaaaaaaaaaaa00003333000033333333333333333333fffffffffafaaaaafffffffffafaaaaaffff0000ffff0000ffff000000000000aaaaaaffaaaaaaffaaaaaaffaaaaaaff
  | 1, 13 => 0xfffffefefffffefefffffefefffffefef0f0f0f0f0f0f0f0f3f3f3f3f3f3f3f3fac8fac8fac8fac8fac8fac8fac8fac8aaafaaafaaafaaafaaafaaafaaafaaaffffffffff0f0f0f00000000000000000fffcff00fffcff00fffcff00fffcff00fffffcfcfffffcfcccccccccccccccccffff0000ffff0000ffffffffffffffff
  | 1, 14 => 0xfffffffffcfcfcfcffffffff00000000000000000000ffff000000000000ffffaaaafafaaaaafafaaaaafafaaaaafafaffff0000ffff0000ff000000ff000000ffffaaaaffffaaaaff00aa00ff00aa0000005555000055550000000000000000ffffffffffffffffffffaaaaffffaaaaffffff00ffffff000000000000000000
  | 1, 15 => 0xffffffff00005555ffffffff00005555ffffffffffffffffffffff00ffffff00eaeaeaeaeaeaeaea0000000000000000ffffaaaaffffaaaaf0f0a0a0f0f0a0a0c0c0f0f0c0c0f0f0c0c0f0f0c0c0f0f0ffffffffffffffffeeeeeeeeeeeeeeeeffffaaaaffffaaaaffffaaaa00000000cfcfcccccfcfcccccfcfcccccfcfcccc
  | 2, 0 => 0xffff0000ffffffffffffffffffff000000ff000000ff00ff00ff00ff00ff15151515151515151515151515151515aaaaaaaaaaaaaaaabbbbbbbbbbbbbbbbf0f0f0f0f0f0f0f0f0f0a0a0f0f0a0a0ffffeaeaffffeaeaffffeaeaffffeaeaff00ff00ff00ff00ff00ff00ffffffffffffffffeaeaeaeaffffffffeaeaeaea
  | 2, 1 => 0xffff0000ffff000000000000000000000000ffffff0000000000ffffff00fefefefefefefefeaaaaaaaaaaaaaaaafffffffffefefefefffffffffefefefe00000000000000000000ffff0000ffffaaaaaaaaaaaaaaaaaaaaaaaaffffffffffffffffffffaaaaaaaaaaaaaaaaaaaaffffffffffff00000000000000000000
  | 2, 2 => 0xfcfc0000fcfc0000fcfc0000fcfc0000000f000f000f000f000f000f000f000ff0f0fffff0f0fffff0f0fffff0f0fffff0f0a0a0f0f0a0a0f0f0a0a0f0f0a0a0000000000f0f0f0f000000000f0f0f0fccccccccccccccccfffffffffffffffffffcfffcfffcfffcfffcfffcfffcfffcffffffffffffffff0000ffff0000ffff
  | 2, 3 => 0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c3333000033330000333300003333000000000000000000000f0f0f0f0f0f0f0ffcfcf0f0fcfcf0f0fcfcf0f0fcfcf0f0ffccffccffccffccffccffccffccffccffffffff00000000fffffffffffffffffffafffafffafffafffafffafffafffaff00ffffff00ffffff00ffffff00ffff
  | 2, 4 => 0xf0f0f0f0f0f0f0f0000000000000000ffffffffffffccccffffffffffffccccffff0000cccc0000ffff0000cccc0000fff0fff0fff0fff0fff0fff0fff0fff0fffffffffffffffffffffffff0f0f0f00000f0f00000f0f00000f0f00000f0f0ffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0ff00ff00ff00ff00ffffffffffffffff
  | 2, 5 => 0xfffffffff0f00000fffffffff0f00000ffffffffffffffffffccffccffccffccffffc0c0ffffc0c0ffffc0c0ffffc0c0fff00000fff00000fff00000fff00000fffffffffffffffffafafafafafafafaffffffffffffffffffffccccffffccccfffffffffffffffffcfcfcfcfcfcfcfc33333333333333330000000000000000
  | 2, 6 => 0xffffffaaffffffaaffffffaaffffffaaffffffffffffff00ffffffffffffff00fffffffffcfcfcfcfffffffffcfcfcfc0f0f00000f0f00000f0f00000f0f0000ffffffffffffffffffffffffffff0000000000000000000000ff00ff00ff00ff
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x180802004
  | 5, 0, 0 => 0xc0c01000214000a0c008020050005c2c0100021400070600802005000540c010002140e0c00850000860684c2212070218000d088401e0e5068300200020218000d0602c000850002812010002140e060280400046
  | 6, 0, 0 => 0x686054290003810e0d0c044020007021c0023038180a01003000420614004000860005c20010009c10c00068180a26000218000d030401e0e12b0002e0608000480860008c44060800400c00108082001100398001f0304002000430000e06028043c086000740c100080010c00068180a010e06d8001a03014020004300032060800400086
  | 6, 0, 1 => 0x340c051a80010c00068186801000218000d06018021e0430006606008c800086000340c050580010c00068180a31090218000d1801402000430001a10008001c2f6000840c050080010c0006814021e138218000a0800400270430001a18170045a086000340c050f09010c00050182000120218000d0c0b002000430000e0608004002b6
  | 6, 0, 2 => 0x3454050a00010c0d09844020007021c0023068300c010030000c10008007c086000340c05008f410c00068f00c01000218000d06004003b043000440608000480861d01c0c100080008e00118340a010009d8000d030e402000430000c0500800700860001c0c10008006ec00118340c050009181a060280400040438001a061b00400086
  | 6, 0, 3 => 0x843002008001cc0d08818201207021c000d0600400270430000e020301402006000e886060080010c000501820010002181a181700400040438001a30081081c0860003420012083810c0703014021400021c00070601802000430002e0608004000860002804060800400c00200182001000218000702804002704300034061f80400086
  | 6, 0, 4 => 0x340c102703810c000b8189a01000218000a030040049043000420226004000e60003430020080096c00050600c01000218000d03004004a0430002e0600800920860003422100903810c00068300401000218000d0101402002430001a06080041c4760005c30060080010c00068182046070218004521804000e0430000c100080088086
  | 6, 0, 5 => 0xa0314402000430001a5008004000e6068600c12070204ae0006808202610039800230501820010030001a0608004004f6
  | 7, 0, 0 => 0x8c1a0608000840e700034302e008004e087000e81a0600800bc087000340c1000800ba087000340c050087000087000340c5c000909208700034b60608004b4087000e81a020800400487038340c10008a4000e800018200100038b2087001601a060800048087000340c102b8383c5670008c1a060800400557001501a180300400087000340c100094c00087000340c52008001c087
  | 7, 0, 1 => 0x34d662008001c087000340c6a008383c087000340c69008001c08700034025c001244e087000340c100597000087000340c10009a000087001601a10008004e08700034ce10330040008700018206500800c80870018c1a62080001c087000340c100087810617000840c100097000087001801a060800400087000340c1000800be087000340c5700038925670003420012e0784e087
  | 7, 0, 2 => 0x345c060009092087000340c10008801c087000840c10008801c08700034000e121244e087000340c103880400087000340c103800400087000345c06080784808700034601000038480870003430063780400087000340c6e009700008700180da060800400087000840c100003848087000340c1000800d8087000340410130001c08700034200e0f0904e087000340c010012410617
  | 7, 0, 3 => 0x600c012e000c808700018202600038c8087000345c30080040008700034200b000384e087000182001001dcc8087000845c060800400087000340c0500800101b70003430670300400087000340c0100038ec087000345c10008784e087000340c103a804e8087001b40c100003848087000342031090384e087000340c10009cc00087000842001000384e0870008ce40d0304002007
  | 7, 0, 4 => 0x345c06370040008700034300600800f808700034302e0100400087000340c1000800f60870008c1a060817000247001b42001000384e087000e81a18030043c08700034dc01000384e0870003420013d038f2087000345c01001244e087000345c060802c00087001141a0100038bc087000340c100080010787068600c010003810258000346010008701c087000345c06080c424087
  | 7, 0, 5 => 0x8c1a100097000277000350a06008001c087001c88a0d0c004000870003402000709d08087000340c102b8001c2570020c1a0608004000870003430060080010827000340c1000a0400087001141a183f80400087000340c100080100087001b45c06080040008700018207f00090c8087000340c4c3f80400087000600c0007090c808700034fc06080041c087000340c1000800107d7
  | 7, 0, 6 => 0x345406028040008700034ce06080043c087000e81a064680400087000340c100094d18087000340c1045804000870003404103f80400487000342001450004e087000343002008001c48700040fe010009cc8087000340c1044804000870006002000709cc80870008c1a060800400617000342035000384e087000340c883f80400087000350e620800400087002181a060800400087
  | 7, 0, 7 => 0x340c10008c800087000340c10058b41c08700034ce0600800920870024c460d030400024700034fe010009d24087000340c1000244480870008c1a100003848277068b80c100080008088000340c101a8701c0870008c1a0635004000e7000340c900800400087000340c104780048087000605c0600800c8087000340c10008391c087000345c06080d400087000340c7f00800bc087
  | 7, 0, 8 => 0x1141a18008383c087000340c10008701c9b70008ca80d030400200700018200e0f090c8087000340c4c008383c087002686606008001c087000342001478004e0870003402004c8384e0870003420010009d30087000342001000392e087000340c1000878f8087000340c100097118087001c80e060800400087002581a0608254000e70008c1a2e0304000247000340c940800400087
  | 7, 0, 9 => 0x340c100083944087000340410008383c48700284460d030400200700040020e0f09cc8087002800c10008001c0870008c1a2e08004002770003454100a17000087000340c0100124f8087000340c10000393e087000340c101e83848087000340c10008793c0870024c460d0800400277000340c100087810827000340c1013000ee087000340c9d0800400087000340c104e00400087
  | 7, 0, 10 => 0x2901a06080040008700034020e0f09d24087000340c10008014a087000345c06080047a0870003404010003892487002904206080040008700018200b00038c8087000e81a06080044008700034302e0085000087000b80c1000878c80870003420011e8384e08700018203109038c80870008c740d0c01802007000340c0107078bc087000c0200100038c80870003430060080146087
  | 7, 0, 11 => 0xe81a6208004000870003420010009c104b70008c1a670304002007000340c1000ab41c087000340c10560383c08700034542e080500008700034300600801560870001820010003954087000340c1054804000870003454a8080001c087000340c100029c48087000340ca6008383c08700018dc0100038c80870003430063f8043c087000340c1000090104b70005c1a060800400087
  | 7, 0, 12 => 0x1500e060800400087000340c10008016e087000340cb6008001cb57002d01a06080040008700018203500038c8087000e81a0659804000870003420010029c4e087000340c103a80048087000340c102e000840870008c0c1000970006470003564060800400087000340c100080162087000340c1000ac03c087000340c10090395e087000340c100080010ae7000340410008001c9b7
  | 7, 0, 13 => 0x340c1000af40008700034300600af01c087000340c1000801760870008c8a0d0c004000e7000342075008004e0870008c0c100003848647000340c010028c920870008c1a0626004000e7002e81a0608004000870008c1a0608004007c7000340c105c80400087000340c8d3f80400087000340cb8008001c0870008c740d03040021e7000348606008001c08700018200145000c8087
  | 7, 0, 14 => 0x8c5c060800400647000e81ac40800476087000340cc3008001c0870008c1a06008001c5e70024c46060800400647000358406080481c0870008c2001000384e64700034300600b04000870003430c0008001c087002fc1a06468041c087000e80e18030040008700084040608004000e7000e81a06080045a087000357c060800400087000840c1000800ee087000342001001544e087
  | 7, 0, 15 => 0x340c100080192087000340c103f80440087000e81a0608004381b7000343006008801c087001c81a060800048087000e8340608004000870001820011e838c80870008c1a18031fc02007000359010008001c087000281a0608004000870031c460d03040020070008c1a01000384e9270003420011d8398c087000340c100080010c571d01c0c100080076088000340c01002ac92087
  | 7, 1, 0 => 0x3401a18008001c0870008c1a060800400a370033c1a06080c41c087000340c106709800087000342001668384e087000a8201400038c8087000e80e06080043c087001c81a10008004e08700034044c008001c4870008c1acc03004000e70024c1a1803004000870008c1a060800596007000340c102b97000567000340c1000878ba087000343001000384e087000359406008001c087
  | 7, 1, 1 => 0x18207500800c8087000342057000384e56700035ac066a8001c0870008c1a18030041c1e700034205c000904e087000340c1021038101b70001820010029cc8087000340c1000839a81b700034b606080043c087000340c0100039a6087000340c05188040008700018200100190104b700034200100039a4087000343062008001c087001140e18008001c0870008c1ad10304002007
  | 7, 1, 2 => 0x34d401000384e08700035b2060800400087000280c1000800104b70024c1a060080092087000343006008b41c0870003420010009c106170008c1a060280400087000340c102e3600008700018200100154c8087000340c100e1081c1b70024c1a06080043c087000840c10008001c087000340c0110038920870008c1a063f80400497000340c1000801ae087000345c060815c00567
  | 7, 1, 3 => 0x8c1a06008383c497000340c1000801be0870008c7407030400200700035bc06008001c0876781c0c10008001c088000343006008701c1b7000340c1000801ba087000683006008001c087000002e060800400086000340c100080010dc700034c4010003892087000340c1000b6c00087000345c0635004000870003430c4008ec1c087000343001003681c087001501a060800048087
  | 7, 1, 4 => 0xcc0c0100038bc08700035c8060800400087000340c1000839c608700018205c00090c80870003588011d838920870003430063280400087000340c1000801300870008c1a0608004400e70005c0c100080010617000340c011683892087000e81a18008004e087003881a0608004000870018c1a06082301c0870003404e108004000e7000340c1000801c008700034040608004004b7
  | 7, 1, 5 => 0x340c4c008801c0870008c1a0659804000e7000e81a10008784e087000340c1000ba41c0870001820010019010617003a01ae708004000e70008c1a6208004000e70006066063f80400087000680c010003892087000340c05008004808700034ce10008004e087000e81a060807848087003981a060800400087003940c10008001c087000340c05008007608700018205700038c8567
  | 7, 1, 6 => 0x345c062600400087000340c10770001c087000340c107680400087000340c103f89800087000340c1000801d808700035881000b681c087000001a06028043c08600034300600800ee087000349801000384e0870000014060800400086000e81a06080c42408700018d40100038c80870001c0c10008001ceb7000e842060800400087000340c010707924087000340cea008001c087
  | 7, 1, 7 => 0x340c100080010377000340c100080010f270008c1ac408004760e700035e20608004004b7000606606008383c087000345c020800400487000b820010009cc80870003402000709cbc087000340c101883c1c0870003430063f80048087000340c6500800920870008c1a06080045a0e7000cc0c010003810f0700035de060800400087000340410008801c487001141a181700400087
  | 7, 1, 8 => 0x19c0c1000800c80870008c740d0800400277000340c103f878480870003430060707848087000e80c100080070087000340c01001dc92087000340c10130383c0870008c340608004000e7000340c10009dc3c0871d0340c100080008088000340c103a8c424087000345c010009d2408700034307f008004e087000e81a06080d400087000340c107980400087000345c0600800bc087
  | 7, 1, 9 => 0x34302e030043c087000182001001f0c8087000343006188481c0870003460103f80400087000342001003d44e087000843006008001c087000880c103f804000870008c1a060819402007000343001070784e08700000460d0301402006000340c7f0009092087000340c10002ac48087000340410008b41c4870003430f4008001c0870008c1a06008001c927000340cb6008001cf07
  | 7, 1, 10 => 0x340c1009038102570003430061a8001c08700034300600801c0087000340c1000be01c0870008c1a060800400777000340c0e0f0909208700018020007178c808700008200100038c8487002e8460d0304002007001b40c103f80400087038340c10188481c0880008c303303004000e7003dc0c10008001c08700018980100038c8087000e81a06080047a08700034300100039ec087
  | 7, 1, 11 => 0x340c1000bf0000870003420007d8384e0870008c1a18008001c277000340c4c00800ee087000340c1000be800617000340c6e008383c087000340c310903892087000000e0602804000860008c1a06081fc00247000840c010003892087000340c10058383c08700035f2060800400087000e80e10008004e087068600c01000101c08800034300600a2800087000340c050080010487
  | 7, 1, 12 => 0x340c100080208087000345c060840c0008700034041000800ee4870024c1a10008004e0870003604060800400087000340d01008001c087004001a060800400087000345c060800440087003fc1a06080040008700035fc06008001cf07003943006008001c0870008c1a181701802007000340c100087000617000340c100080010fd70024c460d0c01802007000342001100384e087
  | 7, 1, 13 => 0x34b6c40800476087000340c0500800240870008c1a01000389227700034300600800104b70008c1a06080c4240e7000340c10008020a0870008c420608004000e7000345406080f41c087000340c05008004e087068a80c10148001c088000340c014500092087002841a0608004000870008c1a06080383c247000340c350003892087000343006008f41c087068440c10008001c088
  | 7, 1, 14 => 0x8c1a060800514007000340c10008013c087000340c1000802120870008c3006008001c6470008c1a06080d4000e7000340c4c008001c087000840c4c008001c087000340c011e838920870003430063a804000870001c0c10008001d0870041c1a0208004000e70008c1a2e03004004970024c460d0300400497000340c010003a0c0870003588101d838480870003458060800400087
  | 7, 1, 15 => 0x359806008001c087000e80e020304002007000340c750080092087001c81a180300400087000001a05008004e0860003420010003a16487000345410148001c0870031c1a060800400087000340c0100038bc087000342210008001c087000340c0100124104b70024c0c1000800c808700115c210008001c087000840410008001c4870003404060280400087000340c100080214087
  | 7, 2, 0 => 0x8c1a06081d4020070003420010003a210f7000e81a062600400087003940c0100038bc0870008c1a0608004004b7000342001001dc4e087000340c10130801c087000600c010003a1c08700060662e0300400087000001a0c030040008600035a2060800400087000606601000384e087000285c060800400087000340c0100380bc087000340c10008021a087004301a060800400087
  | 8, 0, 0 => 0x343006008001c1e0440001a0608004b8000415a0000d0344420010003811000068080c10058001c088000001a5b0304002000438000c10008001c640406e0000d6201820011d83811000068182001003681c088000001a06008383c490438017e0d03040fe0100022000bf068600c010003811000000e80e060800400087000340c10008001cc6044000740d030400200041220003a06b100c1000800110000681802000709092088
  | 8, 0, 1 => 0x2fc1a06080041c1e0440001a0608004000e8982200023038340c10008001d000118340c1000800760e800001260d0304002000438001a9a030400200070220000d030406a010003811000068a80410008001c088004481a0608004000e0440001a0608004000e858220000d03040025c00020c3000000340c10008801c087001c81a2e030400200044000002306818207f00801c0000118343006008001ce0006818207f008003c088
  | 8, 0, 2 => 0x340c10008001d16044000002306818200107079c00000681966010003810e0015018200100038c8088000345c060800400082b40001a108a804000e138220000d030400200074401100000034c410008001c087000345c060800628000440001a10008001c270415a0000d03040020007022110001d0340c10008004e088000340cb6081fc02000440001a18032d80200070220002306818200100038490000681820010003810b58
  | 8, 0, 3 => 0x340c108b804000e0440001a06080c4025c000220000006b1020011d83810e000681820010003c1c088002fc1ac403040020e0440001a065b040020e0f02200e0d6201820010003811200228340c100003848088000001a06080045a0e043800002306818020007125c000d03040fe010002091000068600c010003810488000358806081fc02000440008a0d03040025c000220000d0c3100c0100038110001d0340c100080024088
  | 8, 0, 4 => 0x340d1b5b004000e0440001a06080041c1e041220000d03040620007090110008d0340c10008001c088000001a0608004380e0db8001a060815c023d070220000d62018200107078110001d0340406080040008800000340608004000e0438008a0d17018200100022000e8118340c10008001d0000681a32103f80400088000841a0608004000e0440008a0d08004000e138220000d8c04002000709c11000068182001100001c088
  | 8, 0, 5 => 0x345c06080c40200044000460d0304002950003a0000d03040fe010009c1100006818211c008001c088000343006008001c27044000003a06840020013821c000d080c402000709c11000118340ce708004000e80008c1a0608004b800044000c60d03040fe01000220000d03004000e248209100006b100c010003892088000e81a060815c0200044000da0d03040020007022000001d0340c100009010e0011afc1a0608004000e8
  | 8, 0, 6 => 0x340c10008383d1e0440001a2e0304002003e02200093118340c10008001100006818d410008001c0880008c1a065b0400200074000460d08004000e138220000d0c0180200090381100006818207f00800e8088000340c10008001c084dc0001a6717018200100022000000681820650080010e00118340c10000384808800000000d0301402000430001a06080c4021c070220000d030400200074741100006bf83006008001c088
  | 8, 0, 7 => 0x1a1803004b8000438001a0608004000e7b0220002306b100c10008001d000068182000070923e088000001a060800400770438001a30030400200070220000d15018200009038110001d0340c100085000088002fc0e0608004000e0440001a06080041c1e1382200e0d0304002000903811200318340c10008383c088000340c107a004000e0440001a0608004000e1c022000000c0cc0c010003810e00118345c060800400088
  | 8, 0, 8 => 0x48c1a0608004000e0440001a06081fcae01000220000d0c018ae010003811000068180200090389208800150c60d030400200044000000d03040fe0012021c00070681820012e000110000003430060003848087068600c1018804000e0448001a10008001c27910220000d01018207f0080011000068600406008001c088000340d2108004000e0440001a06008001c4913822001200681820010003811000118340c10008001c488
  | 8, 0, 9 => 0xb00d0304002000438001a1000800760e138220000d1501820570003811000318340c100003810568000340d2508004000e044000000d0c0b80c0100021c000d031300200070209100000034207f008004e087000340d24081fc02000440000e0d03040000e12022000000686002000709c10e0006a683006008001c08800034300692004000e0440000c1018804000e320220000d03040003b07090110000681820012e00156088
  | 8, 0, 10 => 0x340d24080041c1e0440024c0d030400200070220000d0313020010003811000068182057008383c0880008c1a0608004000e13c0001a0203004000e248220000d030400200072bc1100011818200100038c8088000345c06080040024044000000d030401c1e12021c0007068b80c100080011000068400200070904e088000345c0608004003b044000000d03004b80024821c000d0101820010707811000038342001000384e088
  | 8, 0, 11 => 0x340c108a804000e0440001ac2030400200070220000d03040000e120224f0070681820010a0001c089000001a2e0300400490438001a0608004000e2f0220000d2d81820012e00011000000340200071244e0870008c1a06080040012074000000d1701820010f021c00000681820310903810e00068600c010a0001c08800000420608004000e0438001a062b804000e248220000006840020e0f09c10e001d0340c1000800101b8
  | 8, 0, 12 => 0x340c010a0001c490440017e0d170182001000220000d03040000e0f090110000681820010003811288000340c102b8001c082b4000460d0101820010003a000bf0684002000709c11000318340c10188001c088000340c1000800080e044000000d03040028a00021c000003040fe010019010e00000600c0100038c8087000001a06080d4000e0438001a06708400200070220000d03040fe010e00011000068600c103f80400088
  | 8, 0, 13 => 0x35880608004b8000440000006080041c1e32021c000d0c018020007020370000681820010e0383c088000340c1094804000e0440000023068b80c1000801c00004988c1a060800400e000681a3010008001c08800000460d08004000e13b800460d0349020010003a00112118340c10008001d000068600c10008383c088000182001000384864044000460d03040ae010003a0000608004003b07190110000681820010003810f08
  | 8, 0, 14 => 0x1c1a020304002000740001a06081d4fe0100022000000681820010002096e000684002000709c10488000358810008001c270440001a06960400200070220000d030400220070209100006818212b3f8040008800036540608004000e0440001ac403040000e120220000d0c01802d500038110000696d88060800400088000345c065b04002000440001a068d840fe01000220000d5b04002000709c11000000340c10008f41c087
  | 8, 0, 15 => 0x340410008001c082440001a06598400200070220000d08004000e138221f000978340c10008001c08800000460608004000e3238001a0697040020007022000000681820010015410e008d08c1a0608004000e8000001a06081d40200043800460d0c01820010003a0000d0346c2001070781100006818020007124101b8000365a0608004000e0440001a2e03040020004122000000681820010029c10e0006b105c060800400088
  | 8, 1, 0 => 0x1a0608004000830b800463a06818200100022000580681820012e000110009008c1a0608004000e8000001a060817000240438001a2e030400200090220000d030400200074c0110000304002000719010488000342001000481c27044001a00d08004000e138220003a0681820310080011000118340c10008001c1b8000343006008001c5e044000007206818200100021c000d1701820010009c110000681820310a0001c088
  | 8, 1, 1 => 0x34040608004000e244001d00d030400200070220000608004000e1399011000068182001001dc10488000364810008001c27044000e445068182001000220000d170182057008001100006840ae01000384e088001141a1803004000e0440001a06081fccc01000220000d170080c100080011000000340c6a008001c087000340c10008383c082b40001a0208004000e138220000d0c018020007021e10000681820751880400088
  | 8, 1, 2 => 0x8c1a1803004000e044000740d0304002001202200e0d03040620100038112000681820010003a64088000340ce708004000e0440001a0608004000e043ae000060800400120719011000000e81a1803004000870003420010003a20270440001a18030c40200070220000d03004000e13a48110000681820010a17000088004c41a0608004000e044000000d17040020013821c000d1701a4810008001100d0c0182001000481c089
  | 8, 1, 3 => 0x2001000384e64043800420608004000e041220000d9a8b80c10008001100003040ae0100038c808800035e22e0304002000440001a1817018200100022000002283430010003810e000681862010003892088000001a0626004000e0438001a1808004000e1382200000068182001001f010e009a0343006008001c088000080c10008001c64044002660d030400200070220000d030400200070204b000838340c10008001c088
  | 8, 1, 4 => 0x8a0703040020007022000d0068182001000381100006bf80c10008001c088000345c0608004000825c00000231d0340c1000801c00cf0681820010003811000118340c1018804000e8000340c10008001c0887c0000e0d0c01802000702200023228340c10008001d000118340c010003892088000001a01000384e92043800002e03040020032021c00000681802000717810e00000340410008001c487
  | 9, 0, 0 => 0x118340c10008001c088000e81a060800400087068182031008001c088228340c10008001c088068a80c10008001c08806818200100038101b800018200100038c8087068600c10008001c0880681820010a0001c088000345c060800400087000342001000384e0870681a4810008001c088068182057008001c088000340c100003848087068080c10008001c088000340c100097000087
  | 9, 0, 1 => 0x68182001000481c088068182001000384e0880681820010003810488068196c10008001c0880008c1a0608004000e75f8340c10008001c088000340c0100038920870681820010003848088038340c10008001c088000343006008001c087
  | 10, 0, 0 => 0x340c10008001c087
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 40
  | 5 => 58
  | 6 => 67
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
  | 0, 0 => 0xffffffffffc0000000000000000000000007fffffff80000000000000000e38c0000e333007ffff80000007e007e00000000000000000000000000000001ffffe000007fffffff800000000003ffc00fc00fc00ffc07e000007e07e007e007e1f878f3
  | 0, 1 => 0xffffffc000000000003f001e1e00f1c71c671c671c67199b2bfc003fffff0000000000000000000000001ffffffffc6660000000000003f003f000000001fe0f1fffff8000000000000000000000000ffffffff0000007ffff80000000000000000000
  | 0, 2 => 0xff078fffffc0000000000000000000000007fffffff800000000000000000000000000000000000000001f801f80000000000f80000003fffffffffffe0000001f8000000000007e003c00000000000ffffffff000000007c0000001fffe0001ffff00
  | 0, 3 => 0xff078fffffc00000000000001ffffe07e07fe07fe0781e1c33fc1e3fffff000000000000007fffffe07e007e007e1f878f30000000000000000000000001fe001fffff800000000000003fc1e3fffff00000000000000007c0000001ffffffffffff00
  | 0, 4 => 0xffffffffffc00000003fffffe00001ffe007e007e007fe03f00000000000000000000000007ffff8007fe07fe07fe007f0300000fffffffffffffffffffffe0f1fffff800000000000003fc003fffff00000000000000000007e07e007e007e1f878f3
  | 0, 5 => 0xfffffc00000003ffffffe00f1c71c67ffffffff199b28000000000003f003f00000007803c000001fffffffe000000ff0780000000000000000000000001ffe007fffffffffe03f3ffffc00000fc00fc0000000000000000001c7180001c66600
  | 0, 6 => 0xff07800000000000000000000000000000071c60000719980000003ffc00fc00fc00ffc07e00000000001ff19f801c666000000000000000000000000000000000000071fe71fe7f9f80000003ffff0fff0fff0fffc7f80000000001fffffffe000000
  | 0, 7 => 0x38e3000038ccc0001f0e000007fffffffffffffc00003f000000000000fc007800000000001c7f9c7f9fe7e00000000000000fc00fc0000001fe0f1ffffff1c671c67199b280000000000e38c0000e3330000000000001ffffffffffffff
  | 0, 8 => 0x3f03ff03ff03c0f0e19ffffff800780078007fe01fc3fc003fffffffffffff000000007c3800001ffffffffffffff00f800000000000000000000000001f8000000000007e003c3ffffc0fc0f03f003f003c3867f83c7ffffe00000000000000
  | 0, 9 => 0xf00780000000000000000000000001f8000000000007e003c0000000000000000000000000007c0000001fffe0001ffff00f007800000000000000000001ffffffffff800000000e667fffc1fffffff0000ffff00007f8000000000000000000000000
  | 0, 10 => 0xffffffff003f003f003ff01f800000000000000000000000003fe1c0007300730073000c80ff83c7fffffff19ff19ffe6fef0078ff8ff38ff38ff3fcfdf601f00000007fff81f87fffc000000000000000000000000007ffff800001fffffffe000000
  | 0, 11 => 0xf0078e38e338e338e338ccd95fe0fffffff8000000000003ffc01e00fc0cfc0cfc0c03c3067803c7fc7f9c7f9c7f9fe7efbf0078ff8ff3fffffffffcfdf600001c01c001f801f8701830803ffc00000ffffffffffffffff83c7fffffc7f9c7f9fe7efb
  | 0, 12 => 0xf0078fffe33ffffffffffcdfc00000000007fc67fc60000003c01e38e38cff8cff8ce33365007ff800001ffffffffffffffff000fffffff003f003ff01f800000000007fffffff8000003c01e000000000000000000007f83c7fffffc719c719c666ca
  | 0, 13 => 0x3fe33fe33ffcc0001f00000007ffffe007fffc03fc003fffff0000000000000007fc38e38e63806380639993500f80000003fffffffffffe0001f00000007fff80007fffc0003e0000000ffff0000ffff807803c7fc7f9c7f9c7f9fe7efb
  | 0, 14 => 0xf0078e38e338e338e338ccd95fe0fffffff800001ff80003ffc01e3ffffcfffcfffcffff7f800007e070007000701f860f20ff87fc7fcc0fc00fc3f3f3effe0f1ffffffffffffff199b2bc01e3ffc00fc00fc00ffc07e7803c7fff1800000000000000
  | 0, 15 => 0xf0078fffe33fe33fe33ffcdfc00001f81f801f801f87e1e3cc3fe1c000000000000000000007fc38e38e6000000003999350ff8700000c000c000c000201ffffffffff81f801f87fffffc00003f03f000000000fc3c79f803c00000000000000000000
  | 1, 0 => 0xf0078e38e33ffffffff8ccd95fe0f1fffffffffffffff9fbec03e0000000ffffffffffff80007c000000000000001ffff000ff87ffffffffffffffffffffe00f000000000000000000003c01e000000e3fc0000ff3f007803c71c719ff1fff1fc666ca
  | 1, 1 => 0xf0078e38e338ff38ff38ccd95ffffe07e07fe07fe0781e1c3003e0000000ffff0000ffff80000007e07e007e007e1f878f3f0078e38e33fe33fe338ccd95e00f1ff1c671c671c67f99bebc01e3fe3fcfffcfffcff3f7d807c0000001ffffff19ffff00
  | 1, 2 => 0xffffffffffc00000003fffffe00001fffffffffffffffffffc00003ffc00fc00fc00ffc07e7803c71c719ffffc7f9c666caf0078fffffffffffffffffffe01f0000000000000007fffc03c01e38e38ce3ffe3ffe333657803c71c719ffffc719c666ca
  | 1, 3 => 0xfffff0000000ffc0ffc000001e00f0070067e07fe0781818200000380380ffff03f0e3336107fc3fff807f807f807ff81fc000000000000000000000000001f01f81f87ffffffffffffcc03e000000003f00000ffff807803c7fff1800000001ffe6fe
  | 1, 4 => 0xf0078e38e338e338e338ccd9401f00000007ffffe07ffffc03fc1e38e38ce38ce38ce333657f83c7fffffc719c719c666caf0078e38e338e338e338ccd95ffffe07e007e007e0001e0033c01e3fffffffffffffffffffff8007ffffe00000000000000
  | 1, 5 => 0xfffff00003c003c003c000e01fe0f00000000000000000000000003fffff03f003f0ffffff800007ff801f81ff81fff80fc0ff8700700c700c700c03020801ffe000007ffffffffffffffc01e38e38cfffcfffce3336500000000001f801f800000000
  | 1, 6 => 0xff8700700c00000000030209ffffe000007fff80007fffc0003e0000000000000000000007ffc3fffffe3806380601810400f80000003fffc0fc3fffe01e00f1c71c671fe71fe7199b283fe1c71c731c731c731ccc9af803c71ff19ff19ff19c7e6ce
  | 1, 7 => 0xff000fffffc0fc00fc3f0f1e61ff0e00039ffffffff8006407c01e3fe000e000e000ff007c0000000000007e007e1f87800f0078ffffff8e33ffff8ccdffe00f1ffffffffffffffffffffc01e000000ff8cff8c000000007c0000001fffe07ffffff00
  | 1, 8 => 0xff078ffffffffffffffffffffffffe07e078000000001e1c33c01e00000000000000000000000007e07e1fffffffff878f300f80000003fffc0003fffe0000001ffff87ffffffffffe3ffc01e38e38ce3fce3fcff3f6500000000001fffe07e0000000
  | 1, 9 => 0xff000fffffc00000003f001e1e00f1fffc67fc67fc67ff9bf800003ffff003f003f0fffc7f807c0000001ffffffffffff00f0078ff8ff38ff38ff3fcfdf601f00000007fff80007fffc0003e1c000001c031c0300c08200000000001f801f800000000
  | 1, 10 => 0xf870000000000000073326a01f01ffe007fffffffffffff00000000000fc00fc00ffc0000000001f81ff81ff81e07870cff07ffffffc0003fffc0001ffffffffffff800000007ffffffc01e38e38cffffffffe333657fffffffffe00000001ffffff
  | 1, 11 => 0xff871c71cc71cc71cc73326a01f00000007ffffe007fffc03c01e3fffffe38ce38cfffffff803c00000000000000000000f0078fc0fc00fc00fc3f0f1e6000000000001f801f80000003c01e38e38cffffffffe33365000007fc001c001c001fe00f8
  | 1, 12 => 0x3fffffffc0000001ff0ffffffffffffffffffffffc1fffffff0000000000007ff803c71c719c719c719c666cafffff03f03ff03ff03c0f0e19fe0f1fffffffc67fc67199b280000000000000000000000007f83fffffffc719c719c666ff
  | 1, 13 => 0xf0078fffff3fffffffffffdfe00001ffe07fe07fe07ffe1ff000003f0380ff8c0380fff3797f83ff1c7ffc719c7ffc666cbff0000000000000000000000001f00000007ffffff87fffc0000003f03f003f003f0fc3c79800007fffffffffffffffffff
  | 1, 14 => 0xff000fffffc0000000000000001ffe00000000000007ffffffc01e3fff8ce38ce38cfff37f00000000001fffe0000000000f0078000003fffc00038ccc001ff0e00000000000000000003fffff8e38cffffffffe33365007c000000000000000000000
  | 1, 15 => 0xfff87fffffc0000000073326bffffe000007fffffffffffc03c01e000000000000000000007803c71c001f801f801c600c800000fff00000000003ff01f9fffffff1fe71fe71fe7f9fbefc01e38e38c00000000000000000007e07e007fe07fff878f3
  | 2, 0 => 0xffffffffffffffffffffffffffe0fffffff80007fff80003fc3fe1c01c731c731c7300cc82f803c71ff1fff1fff1fc7e7ce00000e38003f003f0038c0191e00f1ff1c67fffffffff99be803e0000000ffffffffffffffff83c7fffffc719c719fe66fa
  | 2, 1 => 0xfffff0000000000000000000001f00000007fffffffffffc03c01e38e38ce38ce38ce333657f83c7ffffffff9fff9fffeff00000fffffc00000003ffffffe00f1c71c67fffffffffffffffc1e38e38ce38ce38ce333657f80000000000000000000000
  | 2, 2 => 0x3ffc3ffc0000001fe0fe001ff800001ff800000ffffffffffffc00fc00ffffff8000071c001f801f801c600c800fff0000000ffc0ffc00fe0600001fffffffffffffffffffc03e03ffff0fffffff0ffffffffffffffffe00000001ffffff
  | 2, 3 => 0xfc00fc00fc000f00600000000007e07fe07800000000000003ff03ff03ff003f81800007ff801ffe1ffe1ff80fc00f80fc0fc3fffc0fc3ffffe7fe001ffffffffffffffffffffc3fe3fff8cffffff8cffffff7fffffffffffffe0001ffffff
  | 2, 4 => 0xfffff00000000000000000001fe001ffffffffffffffe1e3cc000000000003f003f0000000007c07ff801fffff801fffffcffffffffffff003f003ff01f800001ffe00000000007fe03f003e03f0000ffff0000fffff8007c07fffffffffffffffffff
  | 2, 5 => 0xff000fffffff003f000000001ffffff81f87fff81f87ffffcc00003f0000fffffffffc007800000000001fffff800000000ffffffffe33fe33fe33ffcdfdffffff81f87ffffffffe1e3cffffffffff0fff0fff0fffc7ffffff80000000000000000000
  | 2, 6 => 0x3c3fe38e38cffffffffffffe57ffc07fffffffffffffffff00ff000ffffffffc3ffc3fff1fe000000000001ff81ff8000003ffffffffffffffffff000000000007ffffe0001fffe0000ff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfffffffffff6dbf6dbf6fff5f10888924957fffffff92001411228092495ebad0000eb77807ffffed26c16ff56ff56d54ffccce46db6ff6dbf6dbf2dde01fffffb6db57fffffffdb553fc8884bffc00fc90fc90ffc07e08884fe07e04fe04fe1f878f3
  | 0, 1 => 0xffffffe4902db6adb6bfaa9ffe01f1c71c671c671c67199b2bfe003fffff492549254955806667236db7fffffffffdeef5022212db6003f243f242da01f9ff9f9fffffedb7edb7e5bbe2b33391b6dbfffffffffef77a87ffffc92481249524952554af
  | 0, 2 => 0xff9f9ffffff2db72db76dff5799bc8db6dfffffffffffbfd4332b81b6dbfdb2ddb2ddbf78000000249001f921f920480050ffffffffffffffffffffffffe00001f8000124812487e003c2edd7f6db6affffffffb6a87fa27d012492bfffe0001ffff00
  | 0, 3 => 0xff8f8ffffff2db72db72ddf15dddec07e07ec07ec0781e1c33fe3e3fffffcb2dcb2ddb77d57ffffff27e16ff56ff5fd7cff111099009000900090240a147ff425fffffec92ec92edeaeb3ffbfbfffffdb6fdb6fdbf7d7667f236db7fffffffffffff50
  | 0, 4 => 0x77bbbb6db54000000036fff5f54cadffe007f6d7f6d7fe03f0ccc6e492409240924092a857eeef68007fe06de06de007f03000006db6fdb6d5b6d5b556a1ff5f5fffffed96ed96edfbebbff113fffffdb6fdb6f4955804caa6fe07e16ff56ff5f878f3
  | 0, 5 => 0x88444249256492a4929255601f09f9d75d77ffffffff399b68444276036027f027f0b42879fd37f6db655ffffffff6d44feff9f99249020922092248a95754cadffe957fffffffffe03f3fffff6da40fedafedab6aa7fa265012492bf7de0001d6ef00
  | 0, 6 => 0xffcfc924902492a492a088914cd5656da4afdd6c8007dfbeb0ccc6fffe40fed0fed0ffe87fa245036d92bff7bf921deef50cc8006db6fd24952495255601803c0db0de73fe73fe7f9f940ccc6fffff0fff0fff0fffc7fccaa6ec96d5ffffffff6850f3
  | 0, 7 => 0x44aa0249257eeb40003efde0000a0a0000012691269120414444427f024026d026d0fc2879e64f036db7fdffbdffbfeff50000004804809fc09fc09000a1ff1f1ffffff5d6f5d6f5bbf2b3339092495fbef924aeb77800000000000049204920480050
  | 0, 8 => 0x1110991b93d2915291645a747999c9f8007924f924ffe01fc3ff113fffffffffffff6d55a80018180000049204920691075ccfe46db6ff6dbf6dbf6ffe0044425fc8005a485a487f403f19aac92b52527f027f027c3ae7fdfdffffffb6dbb6dbb7ffaf
  | 0, 9 => 0xfb7ff924902492a492a4aa95e66637fc9205b685b687f543fd1268092495cb6d0000db7f80667f212492bffff2495ffff00f84fc820802492a492a08891466637249200000000008442beec17f6db6a0000ffff00007fc422200000124952494000000
  | 0, 10 => 0xffffffff903fb6bfb6bffa9fe44425248004800480049402b0374140007300630063000c80ffd7d7fffffff7bff7bffeffef33fbffcff3dff3dff3fefdff99fc8d92daffffdbfd7fffd411328092495db6f0000cb77803bdddedb6d4db6adb6b6d54ff
  | 0, 11 => 0xfa6fef3ce33cf3bcf3bcecddc66037249200000000000002bf88bc80fc0cd80cd80c03c306788fcffc7f9cff9cff9fe7efbf95fdffaffbfffffffffcfdf620011d01d013f813f8721834801bd800000b49ab49a26822e7fcfcffffffdffbdffbfefffb
  | 0, 12 => 0xfa6fefffebbffffffffffcdfd00080924847fce7fce1200143c03e3aeb8cff9cff9ce7336d003ff8000016db56db56d54ffffa12fffffff6d7f6d7ff57f954cadb6c957fffffffdb403f3c47e64824082488248922a55ffcfcffffffd7dbd7dbf6ffeb
  | 0, 13 => 0xc02e06db633fe73fe73ffcca089f40db64afffffe487fffd43fe427fffff4b654b65d97dd187f838a38a630063006319925eeff6fff6fffffffffffffff8cdf656da4affffc8007fffeb3bbfdadb495ffff924affffd67cafeffc7f9effdeffdfe7efb
  | 0, 14 => 0xf84fce38e33cf3bcf3b8ccd95760bf249b5000001b780002bfccfefffffcfffcfffcffff7f880047e07004f204f21f860f217b0bfc5fc49fc09fc3f3f3efff9f9ffffffffffffff7bbf6bccfefffe40fed8fed8ffea7ff917d7fff19b619b619b7e6ae
  | 0, 15 => 0xf22fafffe33fe73fe73ffcdfd32a9bfa5fd7ffffffffe1e3cc37414000400042004200080083d818a28a2000000003199250cc0400000c000c000c000200ef777fdbfa93f813f87fffffc44426d02d000000000d83c51f807c4104012411241104448a
  | 1, 0 => 0xfa6fefbeebbffffffffdecdfdffbfbfffffffffffffffbffef77fb7f6ffffffffffffffff9a27d012492b24940001b7ff000dd056db7fdb7ddb7ddb576a3e45f5249004904490449512bbc47e6da2d4e7fc8248ff3f55fc27e71d71df71ff71fc666ca
  | 1, 1 => 0xf00f8eb8eb39ff39ff39ccdb5999c803607a407a40780a1c0157ea6d26d5ffff0240ffffd19998dff27e16fe16fe1fd78fff84fcebae33ff7bff7b9ccdb5e01f1ff1c673ce73ce7f99bebc47e7febfcfffcfffcff3f7de27f036db3bffffff39ffff50
  | 1, 2 => 0x559a9249b540000000125fe0644425ffedffedafedaffeaff000001b6c006c906c906d40287827c75c759ffffcff9ce66daf00f8efbeffbef7bef7bddfb4897404924a800000006dffc03e13f38e3aee3efe3efe333657c27e71c719ffffe79dce66ca
  | 1, 3 => 0xddded000da80dbc0dbc00a807d09e8074076c07ec078181821412a3a23a4ffff27f0e733691770b7ff807f927f927ff81fc9954d900902492a492a40a147bbfdbfb7fffffffffffffffcd12e809249527f00000ffff803915d5b6d0800000001b7e6ae
  | 1, 4 => 0xf11f9f38f338f338f33ccedd799fc84b64fffffec07ffffc03febebcf3ccf38cf38cf3b3777fe7e7ffffff7dff7dfd6efcaf22faf3ce33ce33ce33cecddddddec07e006c056c0501e1033c8bebfffbfffbdffbdfff7ff7fea6ffffffb6dfb6dfb2fba3
  | 1, 5 => 0xccce400003c003c003c000e01ff5f5249204904490449512b844427f27f527f027f0fd7df9d532b7ff815f93ff93fff80fc0ee0600700c600c600c0302080077600000124812485b553ffc03e3aebacfffcfffce7336d44000249255fb6bfb6a480050
  | 1, 6 => 0x6a0200500400000000030209fffff6db6affffc9257fffebd57ea640240924a024092aa51fff037ffffeb24eb24e93ab0444fa06c96d7fffc9fc3fffea1f01f1d75d777fef7fef399b681ec0c71c730c310c311ccc9af917d71ff19f719f719c7e6ce
  | 1, 7 => 0xff909fffffdbfd5bfd7f5f7e71ba8a924bdffffffff9206547c47e7fe240e6d8e6d8ff2a7d88884fe07e04fe04fe1f878f3f00f8ebaebb8e33bef78ccdb5f09f9df7dffffffffff7bbf6bc8beb6db08ff9cff9cb6a27f667f2124b7ffffe06dfffff00
  | 1, 8 => 0xff8f8ffffffbef7bef7bddfb4cd56405a028000000001e1c33ccfee492409248924892aa57ccaa6fe97f5fffffffff878f377fbbb6db57fffe4903ffff5f76ebfffffd7ffffffffffe3ffc07e3be3bce7fce7fcff3f6d00200240241fffe4fe0480050
  | 1, 9 => 0xff800fffffdb6d5b6d7f557e1f4dfdfffc67fef7fef7ff9bf8ccc6ffb7f027f027f0fffc7fa27d036db7ffffedb6bffff50f00f8ef8ef39ef39ef3bcddb599fc8db6dfffffedb7ffffc0001818000001002100200800244222249255fffffffe480050
  | 1, 10 => 0x3030000000000000042204bddfedffedfffffffffffffff000801b6c00fc90fc90ffc0280000000d81e900a900a0283009904d492da80001bffc0000a6ef7776db6ac80048006dffebfc03e3aebaeefbdefbde7336d7fdddfffffe924a924bb7ffaf
  | 1, 11 => 0xee060c70cc70cc70cc33122999f40db6dffffffedaffffd43c03e39e79de38ce38ceb77e57cafec90481249524952454abf95fdfe0fc2dfeadfebf8f9f710888900905bfd5bfd1200143e57f7eebeefffffffff73b7d911097fe001e921e921ff00fc
  | 1, 12 => 0x4924a9b6d5b6d49000a00f606fbeffb6dab6dabeeedd7fe06ffffff492549254955d7fc27e75d75df7dff7dfc666ca66ab203f03d201520140f0e19ff1f1fffffffdeffdef7bbf6a211112492adb6fdb6f0000007987df9e799c719c719c666ef
  | 1, 13 => 0xfb7fffffffbfffffffffffdfe44425ffe07fe4afe4affe0ff140aa3f2784ff9c2790fff3797c87ef1c7ddc719c7dfc666cbffa12924902400240024a015889f40db6dafffffff87fffd42edd7ff93f0b7fab7fafebc7fc422236db7ffffffffedaab50
  | 1, 14 => 0xffb1bffffff6d976d976ff75e00776000000000000049552bfc8bebdf78ce38ce38cfbf37744222000001ffff2494480000f84fca28a13fffe492b9ccd140f60620820000000000844097fffffefbeefffffffff7bb7fe67f200000124952495255400
  | 1, 15 => 0xffb03fffffd2495249567764bfffffffffffffffffffffffffc03e248200820882089222557c27e75d401fdb5fdb5ce44da22212fed00092409243ff01f9fffffff9fe7bff7bff7fdfbffe13f3aebaedb6fdb6fc333454caa6fe07f44ffe4ffff878f3
  | 2, 0 => 0x77bbbfffffdb6d5b6d7fffffe66037b6db5000036da80003fc3fc1c01c731863186300cc82f807c71df1fd71bd71bc6e7ca22212fbe003f243f243de01f9f09f9ff5d77fffffffff99be913e8092495ffff2490ffffa87fc7c7fffffdf7bdf7bfeeffa
  | 2, 1 => 0x77bbb924900000000024aa95e00fc8000005b6d5b6d5b55143ccfefcf3ccf3ccf3ccf3bb77ffdfdfffffffffbfffbffffff0000024925400000001255601e01f1c71c673ce73ce7399b6bff3f3cf3ccf3cef3cee333657fe2249248124952494000000
  | 2, 2 => 0x492483ffc3ffc09000a13209a001b5000001b7800000ddeeefffed5fc90fc90ffffff9000875d001f921f921ce00d8005ed0000000928092800a80622213fb7ffb7fab7fafebefcddfeefffff5fffffff0fffffffffffdb6dab24952495b7ffaf
  | 2, 3 => 0x11109000fc00d800d8000f00710888024056c07ec07800000000000001bf01250125001580111097ffa41ffe1ffe1ff80fc55fa9fc9fd7fffc9fc3ffffe7ff001fffffb6dab6dab6aad43dbfebfff9dffffff9cffffff3bfdddb6dabfffe0001ffffaf
  | 2, 4 => 0xddded0009000928092800a807ffa9bffffffffffffffebefce200012492a6ff56ff5240028337d97ff92bfffff921fffffcffffffffffffffffffffffffe444256da00000000006de02b113e83f2495ffff2490fffff8227d036db7ffffedb6bffff50
  | 2, 5 => 0xff800fffffff6d7f6d5b556a1ffffffdbfaffffdbfd7fffffe21113f492afffffffffc007800200249001fffff920480050fffffffff33ff7bff7bffedffffffffedfd7fffffffff5f3fffffffffff0fffafffafffe7ff777b0120012015201405040c
  | 2, 6 => 0x3f3ff3befbfffffffffffffed7fff27fffffffffffffffff50ffb1bffffffffd7ffd7fff7ff108880009501b781b78000003ffffffffffffffffffffffff800002492540000db6a000050
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 99 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 99 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 310 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 310 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 310 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 310 then wireAt i else 0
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
  | 6 => 64
  | 7 => 544
  | 8 => 458
  | 9 => 25
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0x76ae3d712a9d06dc
  | 6, 0 => 0xfdf2c7ccf210cc6df0e92665edf2998ccdacca1ec97f38c2c4a6284dbe787421bdc6aef7b679f313b2eaf88a9f8f811f9ef3e9c99d2bbbae989628be960a36fb95f43c4a9493d5458d2f808f88b4472787ab089587a9bc957fd678f87fac09407c31fcd179f0eaeb6e1b49356b74d6a46631ae7d6256ec9561ad16595ff069a75abfd1ca5805794354767eba50fa1d3d502302444d8010ce4d65b593493556444377a61e43073a1942c27721411b074f3d0758cc3adc59eb3a39808b37e13b5d37624d7c35d5f13032dbbe0832c248e1324ae4502d072a8c261232f7223420f821378f701f8354b01ea083ca1dbd83011c6843bb1b5b26aa11b2202f04105cde
  | 7, 0 => 0x133f340b133cb14112e3be4f120d0f3e11cfb3ee115dfe311145b3e51139a35a1102627c10a1038e107ee145105fae6e105a820b0f8507840f1ed3770eb994680e657e930e602a860e09b2580ddda9c50d69f8b30d634f9d0cd2d6e20c9dd05f0c51f0e90c18f2de0c00dc9d0b35b8ad0b20270b0aec1de60ac3c2f00a4c4fb209fcc312091053d108ff991c08ff05a508be65ca0891d3ec084dbe78079c6dbe072b8fbc06ec477606e2624606ce89bb06b831c806774d0f06702c4b066f7429065e1076060a3ead05f4b6be04bec3ef04bc78390488472a03a2ad96038237f1036ac18802d6b59702871b6b0285c8da020f2afd0184448501520e14002483ea
  | 7, 1 => 0x22a1d9442277646122508b89221f48e1214186472116864821067ec520c70b3e2095c482205b4efb2014f6c6200418631ff036351f545e271e6fda161e502afe1e066d8b1d54a8761caf01861cadccc41c9b82401c1b4f211c0f84c21bf5e1041b8667f21b5e1ca21b0398801ad303bf1abab8251aa030a61a88e08b1a6f1cbb1a4a44b51a1c587a1a05dbac19a37236197e5511196f8b13195e111b1931313f190d62d619011df918c949bb181884bd17e67a6017bf34b4178e88c9175f864b1733f615172286eb172236521679f3b2166030cc163e723d159d0695152e337514e9bf221467593814403d9513fbf5b413675ed81362b7d01361064e13525e14
  | 7, 2 => 0x35d2ac5935b4ccc035ad2d6435a992d934dbcbf634d12ccc342ef2dd33aaa62733a87e5b330d7fb432dee432328181fc32607e9c321c086431b0e48b30c1874830be63352f6b9e072f40cafe2efe3e0c2eecde952e8bd2fe2e802f4d2e2d98992e17c79a2d81fb0b2d3c4e342d121e5d2cf997152cdd6e902cc663a72c9c7e462c46766c29c92c4f29bbcf7b29bb7521297c25da28fb3b44289e16f428727a44286efd59285e5ee3285c4dd9283e128927af3d6927ab8c72272ca48627081a18268b58172630315a2604191425fbf885259527902559c8a3254b371e24e08d7224d1ae5b2490f63624198baa23d66c0123bd7fd622ee679722e2f89f22d4f880
  | 7, 3 => 0x58433f8e58344fd15830b5a35821f3d657b36da4574a2e1a56a319c955fa010c54f92f255442c475543b8d5a53fe5022531be6ee51f84f4f5022699e4fe776f84fdeef984f29e0d14e924c5f4e6491014da12f294d8e151f4d5727714c940c4e4bf18cef4b55af064b2dbfcb4a4638e349dd75b7497468f24910688248a7e7ea47d2f6ca474f6aeb4572a176446036eb436df6ca42bf322f426384a34238d4a841f503d8413a5ccf3fbaa9753ec585cf3e2400eb3e1a93f73d25dd6a3c3132a73c0b48e53b8dcaae3b4aeb913a98b8af398723eb3947e55a393070e13927368d3926d0fb38fb62d7388b9820380629db37235dc336e9b4de367e9fd23652973f
  | 7, 4 => 0x73a2ad45737a60f973199b92729ab36a728c1df772226be5720bcf6a71e03f3471d703ac7168e6706f2616a76f18b6bf6df680d76d2e0e386cf2899a6c6df3a36c0254856bd7c96d6af397156a5d6d8d6a42d5ae69df13c269a1ff316983ba1367ba188f6748e19f665459e0655ca04e64e7d4c564a517a263e67dd563e0daa363a8794e638adff962f6b46762d1bbfe618ded466107235260ebb02f60a4d64560171ebd5ef28c9d5ea479365e0501665ddd122b5d94d62e5d2738d75c5e381e5c4423e25c19f3645c13b8715ba7b3515ba40c035b4833c75b3480da5a3f1ea55a25d20559fde2ca59b96e77598fc8a5598bba1c58ff5b2158ce122c587c4011
  | 7, 5 => 0x93b70d169254013c919a97cf91607a0091507b139144f39b90faa9729045dc38903a61d190255e5b8dfc33d78de017d78d0962348cc22f808c5bedf68bdf622f8afb01f28a6c67b38a5c00be89a81592883da61f878ee18486d2dcde867a8758864f6fe9852c864884961446847892e4846045eb83b60a8a82bdd06b81750a038168d1ec80b06233800a23d07ff077797e8418b47e5bbcb07e3f83ea7d573e807caee35a7bfd909a7b643d287b4ff13f7b32b7c17b286e4b7b2246947b0f8c157af6e92c7a394ffd78af36c178975718787a557c78273e6277d14caa76e2099a76bcbadb7664c19b7637d92b762f5c2876030299759330d27481677e7447234b
  | 7, 6 => 0xb80069d2b777c4cfb6a008e4b655f301b5371cfab45a246bb43b05b8b3fce978b357b0b5b1dab064b0b35006b0adb362affadb47aed6b252aec5fbf8aeb14435ae999dc1ae536968ad9779afad7b7eb6ac9d4b7eab4a57d0a9e7c5a1a9873909a7fabf54a7699ab9a6cf0793a6b39975a640357ba4c8726fa33a4476a30fcab5a2d4b0bba20b8713a1b1e8b9a13bc272a0b572eaa02c1f6a9ef5815a9e2fbb699dede79d9dbfc3e49d94ea5e9d693aad9d4acfdf9c444d279b92527f9b78c7539b0d9c679a552cae996ee66c996e7296993a6305989b0570975a21779757991a972ba97396f8904f95bc18de94be327a94b7b97794b4569094964286943fa7b6
  | 7, 7 => 0xe3ce679fe242b596e1ea1585e1ccf542e17f25fde0f8803fdfdd4bbcdfcc4edcdfb3e33cdd191330dc71d6f2dc0ee035db89aee9db6f244fdb57c61ada17b84ad9ec8cf9d98405e5d9434aa5d90ecefbd7b762f6d74b9fccd73a597fd72631afd723b091d3a72901d22a97c2d146d3add1012d1bd09a36e9ce492ddfce08cc85ce05c836cd3d5fe9cbe758aecbaf31f0cb5843a2cb54e04ccb37e1d1ca8fad5eca6dabcfca1b98ddca0578e5c57678aac4dcdeb2c3f6374ac388a574c11c134cc10ff2eac0e8fbcac0026716bfee87bcbf9eb5febf0a6b3bbd67066dbd343ab3bcb49530bb597a25bace1b3bb9d3c315b9a197a3b98de3f4b97e3405b89a4bd5
  | 7, 8 => 0xffdf9f6aff95e93ffd1e2335fcef2995fc8b2bb6fc792c06fc5978d2fb0f1d68fb0084e5facdec7efa06cc4ff8718d19f72cb833f6be1b59f6ba9977f473714bf42ae62ff1818f50f1634c84edd9983fedb1d2a7eb345697ea6ed0d5e95de944e87e4c4ee7c87362e776c717e630116ee56d3d5be5661d35e4fa7372e3d5c774
  | 8, 0 => 0x18d249fc1795e897168f19c1144d75e413d5d6711398ef50137a925a13172ba712afea60127e08431203cd3d11f56dd811d6327b11aa665d100673930fd78a7a0fccaf800f3fa5900f3ad1d20f0eb80d0ebc67fb0e0815b50dd52f760caa3b6d0ca67d530c8c6ab90c773f860b0609310a7b81a90a6e173a0a4627ff0a39349c0a318f150a2c15650a1fa6d60958a757091c8009090539cd083761580833f08107db97c8074f616d06f8520306eb5efe069910f8068a022605dedabf053879fc05133d1404d9263804c06354048b09aa0449746d04372296040b579703dfc76102b2e7c002aad2c5029f3d0302364b0c01dbcf08011ae94c00ddf2a3002734cd
  | 8, 1 => 0x353ad8eb351f4ba5351f28e734f24128348ca959340a2dc333fa8a6f32c3fab13271372f322fe9df321af59831cd2cc231b1172131a908833157935130f8a7682d8ab2772c54b4db2b7606152b6edaf12b57d14a2adb030f2a709c152a4383fa29c1469029bd37e2298a64c92946da27292cd5a028f77bf628e43b1e27dc96a027700177276d1af32629e4ba2603f20d25cf8ed2254a64ef252c39f924ebbc022406283b2337f35b22e2f89f22cbe4a5224ab55920413c611f598dcd1f233dd11f1de2f31e7b260f1dedaf2f1d6cc1251d12c60c1c4f9d401c21cf931bfa5e071b7a5e6c1b5837d81afe2ed51ab270b81a80a4a9198c707319056fde18f69717
  | 8, 2 => 0x5398c6f2536d36bc53580fea52d9dbb35148bef55146eedb4f3dc68f4f23b3f54ef8d9b44d2c78994d1f0d0a4ceeee9e4ca88dbe4c197ce34beff0934bda97b44b8bd0864b7de2204b68370a4982a83a493fdda948c49ed04824f9f147aa8650479eb2bf4732c7a1465f8381465611ed462a81b745c4a49d455186bb4518904744cc331244bce07c43007ac440fbaa5140bb7374404f1c0b3ef803273e95daab3d421e443cecc7523cc3a4413c82caf53c72e43a3c47a3c83c1a0eb13bef7fd43ac240543a9b4ae03a909cad3a6fbaaa3a5d6d8d39b9f006394fb8b438fa1ff638e1339038ce8fc0378e462f37839df3375cae6737599ab235a992d935758c3a
  | 8, 3 => 0x74202eff737eae2a731551ac72ddcc4d72b23c17722f1a6071246430709f29e0709007b36ffb47d66ff842d26fe334a96fdfd4706fc23a426f96aa0c6e9f6f316def1a866dc9ac696d7021b16c5d9de16be756ea6a43e06669a020e96990f25067c38335670c27f9668492776633c4bb65a9e554658d4dec6589e6d063e0daa3632cf89862e4a8246252acaa623d59bb61ea5a3f619d587e61437d3a6123ef4760e283725fdbcaf95fbbd8765faa0f485f0070025ec4e5225cd9d4965ccd19515b642e405aec5f875ac0cf515ab1743c5a659f51595bcad858e90c7557b36da457071c3856f6dacc56bd2aed54faa4b6547a381d54645100545cd59953af9a6d
  | 8, 4 => 0x9b2729919a6fb155995474299953801d98a02c33988a940b980b978697a08bf0971b78fa971576b393c248b292e93b1e924c0e4492251e76916cbbed90bdf752904481bd8d8d8c8c8d7050208d6196138cf9d90f8c564a1f8b46ae338addefd2891d8b73887fc317887d9a7e8870e3ea878f7c008679d8ee84bd328384554d6184515c6283f51b858335bccb81825f16815e91d780bf2f29808328c3805cdfa1800163fe7f4e6f717f3218677ebd698d7e66cd0b7e5546467e29b6107e22d36f7e1a41d17cd1c3137c5139427be224367a71e25979eed83c77d5462577a9b5ef7761408c775fe21d76808453765d240675a33844757c98e9755088bc744b2fc6
  | 8, 5 => 0xc31a71ffc30c1d85c28895cfc23db30dc1c961a3c1a17268c0b1d38bc0847af0c007f3c7bffa6377bf5373f7bf01d99dbdab94d2bda79e73bd501a59bca76cc7bc7ca9c1bc61b383bc493651bb73ec4eb917cd8fb91526ddb8d96746b5c96880b3a73663b36f1e86b359fd8cb1835a13afb0dd90ae97cbcaac905a35ac88f15aac03c689ab8dad2dab8d39dcaaa5def9aa8f5ebaaa2928b5aa0ea173aa048108a9873909a86d7689a854886da7b45779a7451c10a7325707a729c84aa69ea38aa6132c8fa51d260fa4c972f6a2bcd0bba22ad984a01ea3699f7083209f61e0849ea809f79e80c2f39e6b37349d7dd3be9d74f3089d36e4da9d018b309c847159
  | 8, 6 => 0xf4ea3e47f4d53b27f4a87c20f3e99500f2301733f16dda4df0cb414aef83ac5cedc89cd9ed235708ec49cb77ec02065ceb6e52dfe98d012ee90c618ae7b46f4be7489cb8e591dc4ae4f1973be4ee52bee48b24f7e402520ce39c45fae2b31bb3e25122e0e1f929c0e1b418c1e052c65fe02ff8c6dff6d8e6dfb3e33cdf632782df3590d5dcdb46dbda117184d9ce1a0cd96314cbd8a058a1d85ec19bd702bf77d64c5e49d4029aa7d30a7f3cd12c9509cfe6bf07cf7e006acf2bfc21cdfdc547cd8669b3cd75390ecd1d64afccf611f9caea6e3dcaada87dca5fb61aca4e20e1c8056c20c7d6cdfec74fc98cc6d9260ec57678aac401c7bcc397ce49c32161eb
  | 8, 7 => 0xfea82cddfe1aa226fe02d276f8213c27f7e6fda7f7e6f7f4f7705476f6b1a46cf65a6128f649ea54
  | 9, 0 => 0xf7e6f7f4d292fa8ecbc2a3a1c2f82f95a31aba40a11191f49222e7707b9511f56aa6156163e0daa35e7a48b85c4f4d0e5c19f364586cdc5d475dbbe83dd5d1c13d421e4436c21e2331caa44b2eaf124019d9378515d5932113753dcd12859ef00542e9eb
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0xc0710105918324c08000002420600030122040022a07101104c9100c08000000000a000000a101000000308080115420808008c1924040045416202000180310246441100c0b0a8c19260400324d42028e192071810011500880a386480c60518650c9302002100710100000038404000b018408000000a103001928a9010000001840c008c818408000000210100000000018000034440c00000000020000000000
  | 1 => 0x10a0310100000420408000b0144040005414202001928690100099350808000b0044040000016102001326010100016038808000702440400364542020000020882000c9008808006490240400018122020000060881000d5350808000b19240400064d4202000b20710100000000018000000420600324162020000086882000000384080000018208000000000200000408820000000001c00000242080000000004
  | 2 => 0x4031010011932480800648aa4040026454202001326210100099050808006a81c404006540e202000008a88100016204808000b22a4040035406202001922010100006008808004a81c40400600552020000405101000c903880800c482c4040025406202001920310100000018410008c8a8404000000a104000000308100098038808004281c40400304c020200000808820001a32480800c01aa4040005412202
  | 3 => 0x1924a901000c9104808002a81c4040000014102000008688100000324418000a80440400000411020002c0910100000350408000019220400008122020002c2a90100185324808000001c2060020406202003280710100194008808000002c2080032412202000b20a1010011903880800ca192404001540a202000aa011010000a038808002088040400464d4202001aa09101000020388080000202204000180a202
  | 4 => 0x314408000010220400000c0102000006488200000100408000002420400000c4102000000a88100000038410000012a2040000085102000002a8810000002840800001aa20400000021020002c6a90100016254808008c8804040005806202001aa051010009903880800649aa40400654c9202
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 41 (i % 32)
def CV : Nat → Nat → Nat
  | 5, 0 => 0x100
  | 6, 0 => 0x140413011201110110030f0e0d0a0c0b0a080908070605010403030403030102
  | 6, 1 => 0x1e0a031d0209180305181c1b0a1a19030103050301030a181817091604010015
  | 7, 0 => 0x2c03242e2d08012c2b2a222a242229182827262524220003230601220321201f
  | 7, 1 => 0x137363524012a03343318202a032032202a31072a29202230032f0324031703
  | 7, 2 => 0x3203292a03242a2a3d062a20203c392327223b03303a37390a24220303341d38
  | 7, 3 => 0x3084424350346032a451d20442a414342332e0e223541213025222a403f2a3e
  | 7, 4 => 0x4e042a03464d1f4c012d3c240349011d4b004a3c223349220335272224484703
  | 7, 5 => 0x542717460153201d220122182252321d35290303242401515022222a4f2a1703
  | 7, 6 => 0x4b304b4f0a3901245c014701225b022a5a59222222152458240129572a245655
  | 7, 7 => 0x337086026035f343a5f03175e1f5d2504222203014e412c152d4e2421241d22
  | 7, 8 => 0x27032768044101031d67653d66642462652403182a1564633962180301240161
  | 7, 9 => 0x3620015f226f23276e220333204e6d2a6b083c08496c6b0a6a24030344692224
  | 7, 10 => 0x294a202225031550382a23460a031b7450037473082272710335270a36704343
  | 7, 11 => 0x2a77382401064822034e2a087601226c2424752418624324262403212447226d
  | 7, 12 => 0x667a22652464622229037924240304031d6d25275f4e272a7125037801771527
  | 7, 13 => 0x4366227c0a015c6c225c1801246c03276b18270108662a24017b272a746c014a
  | 7, 14 => 0x177250a24010180242a223822240322367f1850247e7d246d4b1d032a242236
  | 7, 15 => 0x8401460143830824038277462442032e1d353e422e77036d353a3b3a18228160
  | 7, 16 => 0x38086624276d214201031820228703243b2724250a034e8603852d0324430308
  | 8, 0 => 0x228c718b012027222a888b47268a2a24892247472a0323278988612026714720
  | 8, 1 => 0x26228e20205775474a8d2a22018a01612222242622202475268c382126382688
  | 8, 2 => 0x382a8a6d0191752447224775888c8a03202a2a0390382076882a2f902043018f
  | 8, 3 => 0x240338200138892a0103262403940320936d75039189918f2692242a91910320
  | 8, 4 => 0x75242a2a0126242a8a222a0320010338952326272a7c202392272291247c0324
  | 8, 5 => 0x30320030326268c01018e2222788b01478e22474a2096894a227c2327962a24
  | 8, 6 => 0x886d012922206d2a24030190917b208e4723270303200126882a754a8a037526
  | 8, 7 => 0x7b4391030324214a0320912a222a036d91208e752222084a758a472003880324
  | 8, 8 => 0x24226d2901267820242038752903037824387c1d2426010120037b758d2a0303
  | 8, 9 => 0x1d037520912a1d03014a002420038a883888202429240138961d382357042001
  | 8, 10 => 0x8a75032a20014303244338212038471d21574757010a917522202a2020757501
  | 8, 11 => 0x7803202238260822612a2a7503615720750320037b032243202103208a014733
  | 8, 12 => 0x308012476032276203875228d018a208d3820242a3843032138200138262047
  | 8, 13 => 0x26248a92018d2a260326912608038a5701203818067503910375039103080371
  | 8, 14 => 0x710176200191018a0392
  | 9, 0 => 0x20242420242424242424242424242024030103032024240320
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 11 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_107 roots_107 5 s ws hint
  | 1 => checkCutEntry dom_86 roots_86 6 s ws hint
  | 2 => checkCutEntry dom_126 roots_126 9 s ws hint
  | 3 => checkCutEntry dom_118 roots_118 7 s ws hint
  | 4 => checkCutEntry dom_95 roots_95 8 s ws hint
  | 5 => checkCutEntry dom_109 roots_109 5 s ws hint
  | 6 => checkCutEntry dom_123 roots_123 7 s ws hint
  | 7 => checkCutEntry dom_125 roots_125 7 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 8 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_127 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_107 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_86 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_126 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_118 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_95 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_109 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_123 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_125 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_127 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_127 == dom_127) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_127 goalM u ys) : RunD dom_127 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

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
private theorem z5 : ∀ i, 0 ≤ i → i < 12 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 12 0 = true)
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
private theorem z6_80 : ∀ i, 80 ≤ i → i < 86 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 6 80 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 86 → Z 6 i = true := (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split z6_48 (range_split z6_64 z6_80)))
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
private theorem z7 : ∀ i, 0 ≤ i → i < 528 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 z7_48)) (range_split (range_split z7_64 z7_80) (range_split z7_96 z7_112))) (range_split (range_split (range_split z7_128 z7_144) (range_split z7_160 z7_176)) (range_split (range_split z7_192 z7_208) (range_split z7_224 z7_240)))) (range_split (range_split (range_split (range_split z7_256 z7_272) (range_split z7_288 z7_304)) (range_split (range_split z7_320 z7_336) (range_split z7_352 z7_368))) (range_split (range_split (range_split z7_384 z7_400) (range_split z7_416 z7_432)) (range_split (range_split z7_448 z7_464) (range_split z7_480 (range_split z7_496 z7_512))))))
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
private theorem z8_320 : ∀ i, 320 ≤ i → i < 335 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 15 320 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 335 → Z 8 i = true := (range_split (range_split (range_split (range_split z8_0 z8_16) (range_split z8_32 (range_split z8_48 z8_64))) (range_split (range_split z8_80 z8_96) (range_split z8_112 (range_split z8_128 z8_144)))) (range_split (range_split (range_split z8_160 z8_176) (range_split z8_192 (range_split z8_208 z8_224))) (range_split (range_split z8_240 (range_split z8_256 z8_272)) (range_split z8_288 (range_split z8_304 z8_320)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 26 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 10 16 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 26 → Z 9 i = true := (range_split z9_0 z9_16)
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

def target (x : Fin 7 → Bool) : Bool := (340282366683253971142874878464084672512 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [4, 2]⟩, ⟨.and, [0, 3]⟩, ⟨.or, [7, 8]⟩, ⟨.and, [6, 9]⟩, ⟨.or, [4, 3]⟩, ⟨.and, [5, 11]⟩, ⟨.or, [10, 12]⟩, ⟨.and, [2, 4]⟩, ⟨.or, [6, 14]⟩, ⟨.and, [1, 15]⟩, ⟨.or, [13, 16]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_101510__k11_aux

theorem PEqualNP.Outside.V_meta_101510__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366683253971142874878464084672512 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366683253971142874878464084672512 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_101510__k11_aux.upper, PEqualNP.Outside.V_meta_101510__k11_aux.lower⟩
