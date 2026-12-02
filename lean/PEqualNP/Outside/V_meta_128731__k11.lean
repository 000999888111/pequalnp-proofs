import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_128731__k11_aux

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

def dom_11 : Nat := 0xf0f
def goal_11 : Nat := 0xaaccaaccaaccaaccaaccaaccaaccaaccaaccaaccaaccaaccaaccaaccaaccaacc
def roots_11 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0]

def dom_13 : Nat := 0x3333
def goal_13 : Nat := 0xaaf0aaf0aaf0aaf0aaf0aaf0aaf0aaf0aaf0aaf0aaf0aaf0aaf0aaf0aaf0aaf0
def roots_13 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0]

def dom_15 : Nat := 0xffff
def goal_15 : Nat := 0xaafcaafcaafcaafcaafcaafcaafcaafcaafcaafcaafcaafcaafcaafcaafcaafc
def roots_15 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0]

def dom_27 : Nat := 0xf0f0f0f
def goal_27 : Nat := 0xaaeeaaccaaeeaaccaaeeaaccaaeeaaccaaeeaaccaaeeaaccaaeeaaccaaeeaacc
def roots_27 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_43 : Nat := 0xf0f00000f0f
def goal_43 : Nat := 0x22002200aaccaacc22002200aaccaacc22002200aaccaacc22002200aaccaacc
def roots_43 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_46 : Nat := 0x555500005555
def goal_46 : Nat := 0xf000f000fc00fc00f000f000fc00fc00f000f000fc00fc00f000f000fc00fc
def roots_46 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_51 : Nat := 0xf000f000f000f
def goal_51 : Nat := 0x22220000eeeecccc22220000eeeecccc22220000eeeecccc22220000eeeecccc
def roots_51 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_29 : Nat := 0x33333333
def goal_29 : Nat := 0xaafaaaf0aafaaaf0aafaaaf0aafaaaf0aafaaaf0aafaaaf0aafaaaf0aafaaaf0
def roots_29 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_31 : Nat := 0xffffffff
def goal_31 : Nat := 0xaafeaafcaafeaafcaafeaafcaafeaafcaafeaafcaafeaafcaafeaafcaafeaafc
def roots_31 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_47 : Nat := 0xffff0000ffff
def goal_47 : Nat := 0x22f022f0aafcaafc22f022f0aafcaafc22f022f0aafcaafc22f022f0aafcaafc
def roots_47 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_55 : Nat := 0xff00ff00ff00ff
def goal_55 : Nat := 0x7272f0f0fefefcfc7272f0f0fefefcfc7272f0f0fefefcfc7272f0f0fefefcfc
def roots_55 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_59 : Nat := 0xf0f0f0f0f0f0f0f
def goal_59 : Nat := 0x22222200aaeeaacc22222200aaeeaacc22222200aaeeaacc22222200aaeeaacc
def roots_59 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0x227222f0aafeaafc227222f0aafeaafc227222f0aafeaafc227222f0aafeaafc
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_11
def pairsG : List (Nat × Nat) := [(0, 2), (1, 3), (1, 9), (10, 2), (8, 9), (10, 11)]
def r1sG : List Nat := [0, 1, 1, 10, 8, 10]
def r2sG : List Nat := [2, 3, 9, 2, 9, 11]
def mpG : Nat := 0x3f
def pool6G : List Nat := [11038233854466]
def xsM : List Nat := roots_11.map (· &&& dom_11)
def goalM : Nat := goal_11 &&& dom_11
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x183c7911
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf00c0ca0a
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x243
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 10
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 12 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x38a06
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x34af6
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 6 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 6 (i % 8)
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
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_11 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_11 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_11 goalM u ys) : RunD dom_11 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_11 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_11 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_11 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_11 roots_11 goal_11 4 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_11 goal_11 := by
    have h0 : isConstB dom_11 goal_11 = false := by decide +kernel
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

end S_11

theorem low_11 : Lower dom_11 roots_11 goal_11 4 := S_11.noCircuit

def isoMv_13 : List (Nat × Nat) := [(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]
theorem low_13 : Lower dom_13 roots_13 goal_13 4 :=
  lower_iso isoMv_13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_11

theorem low_15 : Lower dom_15 roots_15 goal_15 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xcccc, 0, 2)] (by decide +kernel) (by decide +kernel) low_13

theorem low_27 : Lower dom_27 roots_27 goal_27 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf0f0000, 1, 17)] (by decide +kernel) (by decide +kernel) low_11

namespace S_43
def pairsG : List (Nat × Nat) := [(0, 2), (1, 3), (1, 9), (10, 2), (34, 2), (35, 3), (8, 9), (10, 11), (43, 11), (33, 41), (40, 41), (43, 41)]
def r1sG : List Nat := [0, 1, 1, 10, 34, 35, 8, 10, 43, 33, 40, 43]
def r2sG : List Nat := [2, 3, 9, 2, 2, 3, 9, 11, 11, 41, 41, 41]
def mpG : Nat := 0xfff
def pool6G : List Nat := [47464405139970]
def xsM : List Nat := roots_43.map (· &&& dom_43)
def goalM : Nat := goal_43 &&& dom_43
def NN : Nat → Nat
  | 4 => 34
  | 5 => 19
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xe9cf9693db984efbd9b2194bd27c8c12d0ea6063bda03d2abc5bab33bbba077aba27dbcbb45561aea6707a58a4de4ea9a44eeb3f9d4f6c7c85b522c2829954cc7f92c8017da013c77751a7d86306527d5655956753cfba324d45e4874b5faed74144b90636835fef33f4929c2139d2cd1f539d1d1d320e040edadb0107e880e207cffc5701c62621
  | 5, 0 => 0xf14aad25c26cf6d0bda03d2abc0e117bbaa424b4b9e75b0cb4f5a5f5b1a546b788bebc24859934fd54429f0f4f517d914d45e4873869959f36835fef2139d2cd1f1843b41ecaff54126ce0d7
  | 6, 0 => 0x3869959f
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xc0c00000c0ca0000000a00f0f0000030330300000303f0c00000f0cf0000000f00c0c00000000a0a00000a0a
  | 0, 1 => 0xa0a00000a00e0000000e00f0f00000f0000000000f0f5050000050500f0000000ff0f00000000a0800000a08
  | 0, 2 => 0xa0f00000a0ff0a00000f0af0800000f0800000000c0cc0000000c00e0e00000e0e8080000080850000000500
  | 0, 3 => 0xf0f00000c0cf0f00000a0a50f0000050f
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x488f04488ef44b8e046a4e64488eb449d6a41008c449c0a411c2b4488e6449cca43840a4488e8411c264288044188204
  | 4, 0, 1 => 0x49eea448964411d6c44880444d8e644808a43814c44d4e04488c4411ccc410404411c14449e664288e0448e60448a514
  | 4, 0, 2 => 0x488f84488f74
  | 5, 0, 0 => 0x8e062244798174911c0a911c045488e05ab522381522380ca911c0a548a470281223ad00911c08049c0a40244732004708132911c0a9188e05
  | 5, 0, 1 => 0x26c23815223822a0488044
  | 6, 0, 0 => 0x488e04
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 24
  | 5 => 29
  | 6 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 44 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x9b8900f77647df8dc8930b26
  | 0, 1 => 0xb20988ff80cf4d9237f30920
  | 0, 2 => 0xb37feede8088988bbe9204c8
  | 0, 3 => 0xfb8f366ff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x1bbfc4e44e44ffffc4000fe6
  | 0, 1 => 0xfc4fc4fc41ff01903be00fe6
  | 0, 2 => 0xffffe6fe61bb180fff1a2000
  | 0, 3 => 0xfbbfe603b
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 12 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 12 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 27 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 27 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 27 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 27 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 7 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 11
  | 5 => 4
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xf226107bd74b50a8d5cfd886cd7273fbc01780ecbc0e117ba940a0566b3b80c85bce72c63869959f1f1843b4
  | 5, 0 => 0xde0dcf38a82f04c77b039cff4c77250b
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x0
  | 5, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 5 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_11 roots_11 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_43 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_11 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_43 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_43 goalM u ys) : RunD dom_43 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_43 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 32 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_32 : ∀ i, 32 ≤ i → i < 34 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 2 32 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 34 → Z 4 i = true := (range_split z4_0 (range_split z4_16 z4_32))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 19 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 3 16 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 19 → Z 5 i = true := (range_split z5_0 z5_16)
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
  scr dom_43 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_43 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_43 roots_43 goal_43 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_43 goal_43 := by
    have h0 : isConstB dom_43 goal_43 = false := by decide +kernel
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

end S_43

theorem low_43 : Lower dom_43 roots_43 goal_43 7 := S_43.noCircuit

namespace S_46
def pairsG : List (Nat × Nat) := [(0, 2), (0, 4), (10, 2), (34, 2), (12, 4), (14, 6), (32, 36), (34, 38), (44, 36), (46, 38)]
def r1sG : List Nat := [0, 0, 10, 34, 12, 14, 32, 34, 44, 46]
def r2sG : List Nat := [2, 4, 2, 2, 4, 6, 36, 38, 36, 38]
def mpG : Nat := 0x3ff
def pool6G : List Nat := [50775875256834]
def xsM : List Nat := roots_46.map (· &&& dom_46)
def goalM : Nat := goal_46 &&& dom_46
def NN : Nat → Nat
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xc59b7b69
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaaaa0000000154000001540282800002828444400004444
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xe44
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 12
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 47 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf2334cc2ac
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf0000fcaad
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 10 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 10 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 4 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 4 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 4 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 4 then wireAt i else 0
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
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_46 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_46 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_46 goalM u ys) : RunD dom_46 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_46 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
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
def RootG (s : Nat) : Bool :=
  scr dom_46 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_46 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_46 roots_46 goal_46 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_46 goal_46 := by
    have h0 : isConstB dom_46 goal_46 = false := by decide +kernel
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

end S_46

theorem low_46 : Lower dom_46 roots_46 goal_46 5 := S_46.noCircuit

namespace S_51
def pairsG : List (Nat × Nat) := [(0, 2), (1, 3), (1, 17), (34, 2), (35, 3), (16, 17), (16, 18), (50, 18), (51, 19), (33, 49), (48, 49), (51, 49)]
def r1sG : List Nat := [0, 1, 1, 34, 35, 16, 16, 50, 51, 33, 48, 51]
def r2sG : List Nat := [2, 3, 17, 2, 3, 17, 18, 18, 19, 49, 49, 49]
def mpG : Nat := 0xfff
def pool6G : List Nat := [56294992118274]
def xsM : List Nat := roots_51.map (· &&& dom_51)
def goalM : Nat := goal_51 &&& dom_51
def NN : Nat → Nat
  | 3 => 1
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x1a0c4eb2
  | 4, 0 => 0x29c5ac2a
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0000000f0000a000a000a000af000f00000000c000c000c000ca0000000a0000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x883
  | 4, 0, 0 => 0x50b4
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 13
  | 4 => 16
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 52 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xde0b16f98998900
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfe4f36e001dbf24
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 12 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 12 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_51 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_51 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xaaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa, 15)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_51 == dom_51) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_51 goalM u ys) : RunD dom_51 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_51 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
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
def RootG (s : Nat) : Bool :=
  scr dom_51 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_51 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_51 roots_51 goal_51 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_51 goal_51 := by
    have h0 : isConstB dom_51 goal_51 = false := by decide +kernel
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

end S_51

theorem low_51 : Lower dom_51 roots_51 goal_51 5 := S_51.noCircuit

def isoMv_29 : List (Nat × Nat) := [(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]
theorem low_29 : Lower dom_29 roots_29 goal_29 5 :=
  lower_iso isoMv_29 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_27

theorem low_31 : Lower dom_31 roots_31 goal_31 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xcccccccc, 0, 2)] (by decide +kernel) (by decide +kernel) low_29

namespace S_47
def pairsG : List (Nat × Nat) := [(0, 2), (0, 4), (1, 3), (1, 5), (1, 9), (10, 2), (34, 2), (35, 3), (12, 4), (14, 6), (8, 9), (10, 11), (43, 11), (12, 13), (14, 15), (47, 15), (32, 36), (33, 37), (33, 41), (34, 38), (35, 39), (44, 36), (46, 38), (47, 39), (40, 41), (43, 41), (44, 45), (47, 45)]
def r1sG : List Nat := [0, 0, 1, 1, 1, 10, 34, 35, 12, 14, 8, 10, 43, 12, 14, 47, 32, 33, 33, 34, 35, 44, 46, 47, 40, 43, 44, 47]
def r2sG : List Nat := [2, 4, 3, 5, 9, 2, 2, 3, 4, 6, 9, 11, 11, 13, 15, 15, 36, 37, 41, 38, 39, 36, 38, 39, 41, 41, 45, 45]
def mpG : Nat := 0xfffffff
def pool6G : List Nat := [38543827536130]
def xsM : List Nat := roots_47.map (· &&& dom_47)
def goalM : Nat := goal_47 &&& dom_47
def NN : Nat → Nat
  | 4 => 13
  | 5 => 217
  | 6 => 185
  | 7 => 23
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xc82fefd5ae56a976acebd891ac3f3537a336aa009f01a79690b8031182975c0a7d3b4e693e4638302cbeded11049e681099940d1
  | 5, 0 => 0x496a51f548f71bbd4706c8ee46f6d18e46a1f86e465417d645ba2031428915fe3fb0a4863e2c55fa3d841cc33c1576853bcb1fd33bb1a48c3877e17c38312f9e35a2d593359f87d4353e051334e4229130cfd21d30350a9d2cb63a662c9775942afcb5a4293f17c528674c2e282fbf58282e850b27a68432268742f62619c5da256c550524e59174228a92a5205ddc191eb8380d1e8a96d01a02e175188d026617e430ae17db246a171b592b166a8fff149a1db61482f4ff13ee7a041318d4f81298de2011c6c89d112f477a10e55ff6105835600f3c15a00f0f9d450e150ee20e10540d0dab838d0c62ee2e0a350da90579a2d6049af17f0075dcc00062d542
  | 5, 1 => 0x954fc74a93e150bb91c772c08d8f16378c555d828c38aa448c322c8f8a3bd7e08a2e856689f1812e8994c53f8960789f86421e9985321a0b81fb47117d71f8a17c7113de7abc05277a4f239877e2ecb5770e328a76ac819174ee4d1c74a06aec744e8909711a0e4470b0f4006fef987c6f130c416ed965846ec688d96e4570486df8b9b26ca921ab6b5de7fe6b058f276a67e36b69c646fe688b6ab8674f1afa62a9565a6166ce16611226aa606c85b35fd7e5755e21a0ff5a894f89598af705586b5fe7586253a357f11c1d57b80b31573d993a552f9ff253a004315119d11f5074e49f4f96a06b4f16b2dd4d7969e04c921bc44bf90b624bf578e049dbd4d7
  | 5, 2 => 0xe43a963ce43552a9e12349bcde711439da00bb03d8d053bcd81610c1d52a6487d2cfb92dd2664b42d24ea1f9cfe1f5d6ce4803d2cc6a28b0cc0552adcba47c9ecae4ffdfca977539c89cc7a8c6646150c5c4c33dc2fa7688c2c6cc47c040662cbfe9a7acbd5c0f4cbd21de62bce3fa0abca2d123bc6bd1a3baf40b4bb99cb93cb999cc26b9844959b8205f5bb6686d82b5bec95eb2b85cc1b2642fd2b1371403b09c40fdb076c7b5af93debeaf8f23e9af2a5369ae17d08fad97e301acf24c17abfa9a04ab8006afaa108325a9901b34a8cefa80a6b3baa5a5047a27a1f4ac9ca10a4622a0d4aa979f461f919e105a449b9fcb3b9b1d3b2a9a96a6a998ac8fca
  | 5, 3 => 0xfdd2aa07fdbe9068fcc33ed5fa20fb5ff936db0df876d9f1f7c1af1af645f892f59e8997f5994604f336fe24f3239960f31ad905f048a2e4ef8ae34beefb0bf2ec5a9d0dec10465bea227cf8e8bd0804e7d2e7b2e7b08ef1e7889100e68e57e2e507f589
  | 6, 0 => 0x45dc8d8145812a0a43aa6ef042be05b73c699caa3aad941436dbc10036b08dcd362a5f563602a4dc348c76163327536c315a125c30db267130d6ffe2302f8ce23029c4c72e699e012d6c228f2a8e380129ce8d8629115bab29035a3d28fe883828b930c126ed43f4265a0f5323f7e92423941d5b22bc7a4a2222272121de4b0821c360111f7033c91e8492181db20a241d9a71c61d26e0d21adf15d31a02205019fcdcbd180a09ea180605f117a5396a179fa9b714f61bf814abc5461318d4f8115886ef10c838450ffda3820e7023560b71dc290af1ee9b09e86dfb09c790d609bd6021097b22780954a59e06a6168f0641460f05552d3f053fdb7b0514ee4f
  | 6, 1 => 0x9d0893a99bafae679b553c2b9a1f1c5494d83cf58f21860d8eb098a68e29ddb78bed52b38a10460087659d5884db3f77836770ce835ab7bd823f9d0e819f81f9809264e580538a1c802d94657e779eeb7df55b907c8fff5c7c1ba1ea7be4a26a7b34c34d7b0c15be79d23b7c78fd1a207620d9db73b2c29c73774c1c71f6c46271dd00996eef96c16e3f6b906d13ab906b6f1a7c6b6a5fa76b058f2760e5074d5e2afcce5dcfe85a5d3beb405cee5e055b189c025ad4bfe959826a4e591e5e5e59033146577b06f9532edde4522bbfd450ec74e04f45f8dd4f36a8fa4da2ae7e4b8a6aaa4a9c291149b4a8a74970cc8e496a51f547669837472615bb4617139e
  | 6, 2 => 0xfe6451bcfa30de8bf7f0b243f71d06d6f43b1f08f1ebed43efb05c7bec10465bebe312b8e8457dafe6fff9e6e68341e4e1e8a0f2e14790c3df139509deaec489de5a4849dba82c2bdb97fcc7dacc043bda270f2ed49618efd4683e24d08351f3d05e30bdcef53eedce7419decde1c7e9cd6708c2cc33711ecb17515ecaa52767c576b900c4e3c794c35d1ae4c3322594c1d923f7c00361f4b999cc26b98a0a69b79f8e82b784616ab751b9acb5d131f2b51216cbb37fd439afeef332af174ebcae73dcb9ac515e29ab4660b2ab087c5aa892be35a835d8cba7a8cba9a3ae23709db35b61
  | 7, 0 => 0xe9475e4de2354b11ddfd62dfd975ad84d37ae575d0d157b6a7be4e76a2db35a48151f4be7f7c32bb7f3856a27bde9db26bca2ef067219c70578aea253f42ac8c3c6da0a33c08d0232db83c5716f3d7c014f99a1c14de6d04058fe465
  | 8, 0 => 0x3b576e79
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaa550000aa55ddcc00005500f0f00000f0f0999900009999ffff00000000ff000000ff00cccc0000ccccaaf00000aaf0
  | 0, 1 => 0xaaaa0000555500ff000000ffff00000000ffccff0000003355f0000055f0aaaa0000aaaa33000000ffccaa0f0000aa0f
  | 0, 2 => 0xaa000000aa00eeee0000aaaacccc00000000ffcc00000000555500005555cc330000cc33ffff00005500ddcc0000ddcc
  | 0, 3 => 0xcc000000cc00dddd00005555ffff0000ccccffcc0000ffcc000f0000000f555500005500550000005500fff00000f0f0
  | 0, 4 => 0xaaa00000aaa0f0f00000fff0050f0000050f00000000cccc333300003333eeee0000eeee888800008888fff00000fff0
  | 0, 5 => 0xaa880000aa88aaaa0000aa00ffff0000aaaaaaaa00000000f3f00000f3f0ffff00003333ffaa0000ffaa00000000ffff
  | 0, 6 => 0xffff00002222fffc00000000faf00000faf0cccc0000ffccaaff0000aaffffff0000ffccffff0000ff00ff0000000000
  | 0, 7 => 0x55ff000055ffaaee0000aaeefffa0000fffaffff00001111ffff00000033fff00000faf033330000ffffaaaa0000aaa0
  | 0, 8 => 0x55500000555000550000005500000000eeee003300000033555f0000555f030f0000030f88cc000088cceeee00000000
  | 0, 9 => 0xfff000000000ffff0000330000aa000000aa554400005544aaff00000000aaaf0000aaafaabb0000aabbeecc0000aa00
  | 0, 10 => 0x330000003300aaff0000aaaaee000000aa00dddd0000cccceecc00000000fcf00000fcf0fef00000fef0ffff0000fff0
  | 0, 11 => 0xccff0000ccff00cc000000ccfffc0000fffc00000000ffcc111100001111222200002222eecc0000eecc000000005555
  | 0, 12 => 0xffcccc000000ccccff0000ccccffff000000ff00ff00000000aaaa0000aafff5f00000f5f0ccc00000ccc0
  | 0, 13 => 0xffff0000aa00ff000000aa00444400004444ffff0000eeeeccff00000000aa880000aa00aaa80000aaa8111100005555
  | 0, 14 => 0xffaa0000aaaaee000000ee00555500000000ffaa0000ff0000000000aaaa00000000ff00eeaa0000eeaaffcc0000ff00
  | 0, 15 => 0xff880000ff88ffee0000ffeeffff0000ffaa
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x61490a422082904041408f4060400e41a1408a4041460a4060808b4041450940608088406140874041430140608284406080804
  | 5, 0, 0 => 0x400808a48a50105025d41820a409a852a2918e5068012242a0d01c3e2941053c04aa830a5808e53a14a8a1ca70295143941012a28da83041409a5041409532a0cc02025d42960254729404140935
  | 5, 0, 1 => 0x628180114a0c2815c39410502557a820a057285060829032a0d0014e395002029d42ad40080ac5060958114aa8105024d5485025d4283040539b5060930114a800951439418202292a8304140995
  | 5, 0, 2 => 0x3a0829526a0d00202e14e020a549ab70414523554145231ca0d001663941b5025c72830acd18e528082815eaa8105025d5b20040452b160140ae504d409750a0c1056829418502ccbab20414a8a5
  | 5, 0, 3 => 0x60828166a0de82029d4e820a54ba83041480a538082952ea140931ca148820a04caa004045395780828114aec105022941ba040452a00404a935041409566a7010514e541052a4d1a9104140935
  | 5, 0, 4 => 0x60958a46aa8105268d41a004061a85025c7285068010132a0c101150941820a651a836a0450e506082b382a0d00202fd5002800452a00404a97504d408a50a0c1057e8d418502f872820a54ba35
  | 5, 0, 5 => 0x220828114a140cb143954850254ba9c0414a8a506080ca36aa81052e8d41820a064a820b20095506805231ca0d002031d4185025e32820a04545538082955ea8010a46a14182148cda820a545445
  | 5, 0, 6 => 0x4d40952ea140b39639501404045283054408a55a140ac1cb42782022941820b200a820a04aae506801015ea1408a1c9141820abd1ace041408a506140b39aa0c2a2423941820a0662a00404aa75
  | 5, 0, 7 => 0x67029f26a0c105aa0555200404528340080b35540828ab4a082d92a5d410502b2c28340089a350a0598e50a0c105668d55020a2aba830a06b0e50416a812aa0c105a84d4105a604ba83a40450e5
  | 5, 0, 8 => 0xa04a971cac5805024d4105025d22820a05fa85ba8011514a0ce053e5d4182a4049aa0045809550a045391ca09a812a294105022ae28304150db5068011746a701052c5542812a4c72820a049a45
  | 5, 0, 9 => 0x6140971ca0d4852e8d4101146d42830548097506140991ca0930114a150022a291a820a04ca850416c9514b38105148d41a004580a9d4008a8a5407011514a0c2817e3942c0022872830b7c55e5
  | 5, 0, 10 => 0x60b08132a0c1352e8d4105024dca8340080ae50415a0a50a0c105038941820ab91aa002287285067029f5ea0c161024d41a05204bab1601409750a2918e50a0d0024e8d41dd058052830a7c5445
  | 5, 0, 11 => 0x60809336a0829346a14185cc287285025598e5041409772a502811439410502ce5a820b00093506140af1ca0c2e51439552004291a8340080ca504140af50b90281158d4295143af283300450e5
  | 5, 0, 12 => 0x414ba350a0cc02024d4182c20452830ace08e5541408a1ca0c1012e9541826a291a83400498e506140b31ca082812ba14185268c72a004049a85601408acea0828166a141058004ba830a2a08e5
  | 5, 0, 13 => 0x20a04abf506800971ca17581143941852e8c72a00404ba850414095d4a0c10503a141a004074a830404b9b5
  | 6, 0, 0 => 0x60828a268d819c0414a8a6060b705022996830a0450e6000c10502fd40020b0008a55a0828114a181a90a0450e6060828127b581820a049a3600082812a5d4e83041409360670105024d81a0040700a6520828114a1b603041408a6
  | 6, 0, 1 => 0x6082813e4d810544045286000c28a46394185be0450e6008010114a158820a0452c606082812e8d8003040451b5000828a46a14e8304140976de0c105025d819c0414097606801012a2981a00404513606082816629800304140995
  | 6, 0, 2 => 0xc10502bd4e020a04a8a6620d002022981820a045446620c105148d81052c04a8a6a00d00202298003300808a506082f10229b8020a04a8a60680101145d8185440450e60608281156181820a28ba36000d0011439418502287286
  | 6, 0, 3 => 0x41408a1ca181b00a0450e6041408a51cd81a904140976de0c105022981820a0455763850105022981820a5808a60050105022956830414093607c0105022981820a04f97606a4105024d819c04140af6060828115c9988304140ae6
  | 6, 0, 4 => 0x680101148580030414ba350608281156d819c0414521604151400229b203041408a606082811519802a041408a506082a2024d81f4041408a6000d002024d41820a049a86000c10502cd5683041409760680101149d800304149a35
  | 6, 0, 5 => 0x801012a29410502289a860008295148d418260140936000c1052c05401d0414a8a500701052a2941820a049f565a082812a2980020a58095506082d9025d81820a880976000d002025d41820a04ba8652082812a2981a0040452c6
  | 6, 0, 6 => 0x3a0d002022981050228ba860680e020229818260140976060828a4769819c04145236001408a1ca1400340080a75060828a475d81820b7c08a6077500202298003521409750614095143981054404a8a6061408a263981820a0498e6
  | 6, 0, 7 => 0x61408a1d7981a00404f8a60680101146d8105025450e606701053e2981f7041408a606082f60229802a04145235620c2811439800304d40975620828114a181850228b8e60680101148d81820a04b8e6000c10502b941820b6408a6
  | 6, 0, 8 => 0x61408a4239818502cc50e60608281663980020a04ba85620c105024d9683400808a606082812a5d800304d408a55a0c105148d81a0520808a66209805022981820a049996000c281263941a904145236000828126a141820a04a936
  | 6, 0, 9 => 0x41408a51c980020a04524506f500202298185022874d6000c105448540033814f8a5061408a1d8d81a0048808a6620c105025d81a0040452860414095144d81820a885236000d002148d40030a04b8e5f00c10502298185022960e6
  | 6, 0, 10 => 0x60828a463981a004c008a65a0c10544058185022918e600c580502294e830a0450e60670281143981820a04519662082812a2981fa041408a6000c15202294e020a0452860414095145d802d04140ac507e410502298005025450e5
  | 6, 0, 11 => 0x20a045395061409f143980020a04a935640c105022981a09e0808a6c80c281143981820a045676000c281663941a0040450e6
  | 7, 0, 0 => 0x609805022981820a8808a6000d002022941820a045286000c105148d5683041408a606a4105022981820a04f8a60608281148d8e83041408a60670105022980020a04a8a5000c105025d41820a0452c606082811485800304140935
  | 7, 0, 1 => 0x1883041408a60608281145d80030a0450e5000828114a141820a04a8a60608281144d81820a0450e6
  | 8, 0, 0 => 0x3041408a5
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 32
  | 5 => 39
  | 6 => 46
  | 7 => 46
  | 8 => 39
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 48 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 7 0) :: stateWires n (ids >>> 7)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xa899043ff8ffe0ce0e300fb1b583fff90c0fe0ff20ad8dae0a809000
  | 0, 1 => 0xa96ffa301f00dffe0901fadf90df5606f20a96909c5206f20a9f90df
  | 0, 2 => 0xa809000ade90dcad890c0ff890c05696f63ac7da3ffffffe0ff8ffe0
  | 0, 3 => 0xac0da20ff9ffe3fffdae0ff8ffe001f00df5696f605606f20fe0f300
  | 0, 4 => 0xa809000ce0ef2011f0cff0004a20527251fadedafca909080fe0ff20
  | 0, 5 => 0xa909080a969080fff90dca969080de0e700fffb5dfff6ffbc0006f3f
  | 0, 6 => 0xfff90dcff890c0ee0f300ad8ffe0a9f90dffffffe0fffffe0fe09000
  | 0, 7 => 0x57f6fffa9e90dcff6ffbcfffb5c3fff90dffe0f3005276f3fa969080
  | 0, 8 => 0x5606f2000900430004a3c007001f57f6fff11f04dfa9890c0ade90c0
  | 0, 9 => 0xfe09000fffb5c0016009c5686f60a9f90c0a9f90dfa97909fad890c0
  | 0, 10 => 0x5202500a9f90dcac09000ff9dae0ad890c0ee0fb20ee0fb20fffffe0
  | 0, 11 => 0xadfdaff01800c0ff8ffe00006f205212503006001cad8dae00006f23
  | 0, 12 => 0x1fad890c0adfdae0fff90df01f00c0a96909fde0ef20ac0da20
  | 0, 13 => 0xfff90c0fe090000484a60fffdafcadf90c0a909080a9090805216f23
  | 0, 14 => 0xff6909cac0da205690040ff6ffa0000001c0006f20ad6dabcff8ffe0
  | 0, 15 => 0xff0ffa0ffefffcffffffc
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf6dff730d80000cfbe30a0b1d986fff0000f04fc100d8dae5fffff1a
  | 0, 1 => 0xf9603630fb03eff0403ef0fb010a0fb030af96fc9cf04fef5f04fcf5
  | 0, 2 => 0xf04fc10fdefc9c0d80000fdc00000690363023d90afff00000d8dae5
  | 0, 3 => 0xd8000f90363fffdae5fdcfef500000e506900000000000fffe30a
  | 0, 4 => 0xf96fc18cfbff1a00000e5000dae5f27251afdefefd090d884fffff1a
  | 0, 5 => 0xf94fc94f96fc10ffffc9cf960000fffe71afff251af96fc9c000ffff
  | 0, 6 => 0xfff2418fff0000fffff1a0d8fef5fffffffffffef5ffffc10f040000
  | 0, 7 => 0xfb03effdefefdfffff9efff0102fff010afffff1af27fffff96fc18
  | 0, 8 => 0x6903020690363000fefd023010a06903e730404f50d8dae5fde0000
  | 0, 9 => 0xfff0000fff2410092008c0480261fff0000f96fcfdfb7fd9efdcfc10
  | 0, 10 => 0xf042410ffffc9cf04fc100f9dae5fdc0000cfbfb0afffff1afffff1a
  | 0, 11 => 0xfbdbef0d802e5fffffff000fef50210102f062418fdcfef50000363
  | 0, 12 => 0x3ef0d802e50fbdae5fff03ef0fb0000f96ffffcfbe30a0d8da00
  | 0, 13 => 0xffffc10f04fc100480261ffffefd0fb0000f94fc10f96fc9c0210363
  | 0, 14 => 0xf96fc9cf04fc100690000f96fc10000fc9c000fc10f96fc9cfdcfc10
  | 0, 15 => 0xf94fc94fdefefdffffc9c
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 28 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 28 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 123 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 123 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 123 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 123 then wireAt i else 0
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
  | 5 => 174
  | 6 => 234
  | 7 => 11
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0x5b189c025a1d4a6f58771c2f5834d7d351694d664da2ae7e4d043f824b791dd44a74e48348dd25c2487c8a2746d0e47842620123408a4be73eeb80f53e7d55563c16750c3ba04c273b576e793b099a9e371896cc362a5f5631a899ea3029c4c72ff8328d2e7bfdbf2db83c572c8ca88c2ab5ffe62a6b600d29c65501295f5e4728bc1549274386b0257757ed226216a021cebffc219451131ee5d9171caecf671bb371851b8af34b1b5f56161b5333741ab6ad971a79a95f1936d61018dd5d5316f3d7c015aa106a1542b00914ef6d5d12f3181e0f8615460efb49170c678d7c0b71dc290af1ee9b09edb54a098d598706160c13058fe46504048be201a9deec
  | 5, 1 => 0xbd1f9dc5bca814b6b7453f1eb58ee36db4505e97b1ef0574ad675019abf649b5aadc4c68a6834854a6721b50a65eddcaa507abdea42af0129fbc9ef99f4e9d019edc4f859e5c61f79e5717939cf9a8709cbf18fa9bcdf1409b820baa99d71d2291cec5189184aa6a8e29ddb78b5b259f8aab52088a104600867ce0f0823f9d0e7f7c32bb7f7ab9b77e8e4a697c986e8c7bde9db278ea434678ac52a57810b93176b18e8f74b2041f73df976570233bc16ef93c6a6d7b1e896b6f1a7c6a8be7206a51b0296985b7716935906967d2b18064aa363e644396d663c8a41963c59e2f638bcb0a61de8d3a5f9de47a5e81c4ba5dcfe85a5c77a6c15c4fee8f5b3f2d40
  | 5, 2 => 0xfed98dd8fed4d303fe700283f95958b3f8e75587f13a5bb6f035c5f9ed737a77ec198860ebef3afbeb440563eae57a55e8055da2e4b3ca62e497098fe37ee7afe330404de10d21daddfd62dfdcd4c551d9f27a26d9b54f97d98186fad975ad84d5f01d51d042669eceeeaa82ce7419decd2cd219cc80fe59cc6c4967cc534804caffc96fca032d45c994d2b2c71cc743c5ea423bc48c29f6c444ff07c3943823c19da270bf4b77e2be943efcbe5965ebbd7dd406bd781f3c
  | 6, 0 => 0x5551b95153f20a7f53e31fd352909054518dec9150d3c3544d81105f4c7768a74b8ab2a849ebb80346595a23460f770545e89c56443e8d7140f974af3f84ea353f42ac8c3d6e2c573b576e793b28c1d23adc66a73940efa237397a4e3654b14c3645a90035ad773a33ec86d531a37a6a30e710b82f3d66202ece6e812d532f8b2ca0dbd52ac37c4c2ac1145c27ff330126e19bf926cd203e242661d81facb8561ec7ac1f1bd883b61bb76bd819e066be17fa5bd41720d1bf14bc681a140214ae12a2c9fe12550207117b9b0a112d08c50f49110e0d8a78630bde243f0ad9cf6709dfeacd08034788075a67fa073f3ae20628cfec05427a1e039291780352024a
  | 6, 1 => 0x9812195e9774e46f96ac91619687c8b8958f6af2953d0d75953c0382934b6f31915af28d90824f63907824a98f977ff88ebfa1028e7b60388e26b2e38d9cd6c78bf6bb2a8aafbc5e8a97401f8a37eba78a2872cb8a25308789bd03a7870a39e186e300407fa40e6c7f3856a27e5789087dd631057cf4cfdc7cb1d1a97c986e8c7c3a39737ad601e67a2ae742794e7baa7855a138759fbe6d752a9aed7436c2fc73d2db88735d5bff719924807167d63b6dfce96c6cee0d7a6ce020e06b4aab856975341167243b1366e558d1662cdfd1643bcb12626ee82d6199633c5f8491825f507eba5e850c2e5ac8c95f5929e4ca57d6a2ba55d9e0475580c95555659c3d
  | 6, 2 => 0xdb51547dda8bdfaed9f27a26d8bda17ad7c2ee4fd6b34f7ad628af5ad3ae3228d2ad1fe8d0d157b6cfd813ffcfc0bdb8cf99e309cf73437fcf0cd2a7cd910a7dca851d4cc8a5e75ac7b615e3c73e9d99c7228b2ac70e3ce8c122afb3c066cd23bfbf85dbbdcaf761bdb7c2e4b9c6c625b83c4765b6cca5e6b656a56fb6522288b56b9880b317d927b2fcac0fb24fb8c1b0b497b9af0b5832ae962dd4ae223ad8ac6dc0fdaa5e4b1caa0e7879a91e7c5ba8b7734da8640d78a848e060a82e3c32a8076183a7be4e76a6f35e4da58c2fe5a568b28ba426fadaa3a686d7a37fac28a145a79aa0165d289fa9b1759dfb7ec59bc5e50598fa57c198c5d9dc9846f39b
  | 6, 3 => 0xff34a24cfe6d716efe51074cfd31b98dfcfb5a7dfb6b3818fb1f86a4faa79ad1fa8c0fccfa629f43fa53b40af93e1e1ff7e915aaf7c23afbf6ff7fe7f69f542df5a92930f365579cf0960363f07ad64bee03d179ec224d2aeba23452eb7fc965eaf55d81ea4fba2ae78ca2b5e7827e65e645f105e4de95fbe36264dde34654cee1ccd6d3e179e4b7e124b113e0fdd664df321008df16e2f0de7a7a7add60eb97dcbcbfbbdbed0874
  | 7, 0 => 0xec19ac9cdb303c9fcec1e1d5cb56f506bcaa8a54983672413b576e792c66de410bf0396e058847cc05616d1d
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x68082404c420080824621013100220200014204060388099264101304c020242988404d1028808a0071011044020242908404c531080800400812000a20201014404c402880a02621010440a20200000004060288090007101400c92020501c40481200809a203101000000030000000202038808000000031006202
  | 1 => 0x6088100081102001922040030040800640810008510200004204003144080062081000841020001c204000184080020081000411020000000880018808a205101008062026810a40500214809200110104880202
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 31 (i % 32)
def CV : Nat → Nat → Nat
  | 5, 0 => 0x1011010450c32c31011ca0c42480410c70460c41440c2040
  | 5, 1 => 0x4440502c140114124f04b04110f2c40840430c438410d301
  | 5, 2 => 0x2cc0db6810c70591043831010410585d63810d5513343484
  | 5, 3 => 0x29b1100ca6814610440cf0c481f04e78110b74b05c3110c3
  | 5, 4 => 0x449451cc2c490778010104330e7448c405c0622c304c041
  | 5, 5 => 0x3525c480d0c30db9e6303
  | 6, 0 => 0xa840c40c1b04b6aa81b0ba01ac1104a83a83a51101044128
  | 6, 1 => 0xc32c10410ea1016eaa83101a832db6f22ebc70041bc306e
  | 6, 2 => 0x2c112b0d104144411b6eaac1ac4b71bef2c16ebac344b041
  | 6, 3 => 0x43104bc11010440416c110b2cbb6b6cbd04bc3aed6c1cdb
  | 6, 4 => 0xc404312d6cb0d1ac1b72a5b6db443bc4aebaad0c112fad1
  | 6, 5 => 0x2c12ea0c3bc4aafbafbf06edaef451c43b6b044b5b0d1b6f
  | 6, 6 => 0xb72b6d06f0410c30c144bb0445b07304baa94510c3b41d44
  | 6, 7 => 0xd4bb6a0c3bcbd01
  | 7, 0 => 0xb2cb2cb2cb2cb2cb
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 9 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_13 roots_13 4 s ws hint
  | 1 => checkCutEntry dom_46 roots_46 5 s ws hint
  | 2 => checkCutEntry dom_43 roots_43 7 s ws hint
  | 3 => checkCutEntry dom_15 roots_15 5 s ws hint
  | 4 => checkCutEntry dom_11 roots_11 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 6 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_47 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_13 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_46 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_43 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_15 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_11 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_47 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_47 goalM u ys) : RunD dom_47 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_47 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 13 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 13 0 = true)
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
private theorem z5_208 : ∀ i, 208 ≤ i → i < 217 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 9 208 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 217 → Z 5 i = true := (range_split (range_split (range_split z5_0 (range_split z5_16 z5_32)) (range_split (range_split z5_48 z5_64) (range_split z5_80 z5_96))) (range_split (range_split z5_112 (range_split z5_128 z5_144)) (range_split (range_split z5_160 z5_176) (range_split z5_192 z5_208))))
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
private theorem z6_176 : ∀ i, 176 ≤ i → i < 185 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 9 176 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 185 → Z 6 i = true := (range_split (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split z6_48 (range_split z6_64 z6_80))) (range_split (range_split z6_96 (range_split z6_112 z6_128)) (range_split z6_144 (range_split z6_160 z6_176))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 23 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 7 16 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 23 → Z 7 i = true := (range_split z7_0 z7_16)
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
  scr dom_47 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_47 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_47 roots_47 goal_47 9 := by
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

theorem low_47 : Lower dom_47 roots_47 goal_47 9 := S_47.noCircuit

namespace S_55
def pairsG : List (Nat × Nat) := [(0, 2), (0, 4), (1, 3), (1, 5), (1, 17), (34, 2), (35, 3), (16, 17), (16, 18), (16, 20), (50, 18), (51, 19), (55, 23), (32, 36), (33, 37), (33, 49), (34, 38), (35, 39), (55, 39), (48, 49), (48, 52), (51, 49), (50, 54), (55, 53), (55, 54)]
def r1sG : List Nat := [0, 0, 1, 1, 1, 34, 35, 16, 16, 16, 50, 51, 55, 32, 33, 33, 34, 35, 55, 48, 48, 51, 50, 55, 55]
def r2sG : List Nat := [2, 4, 3, 5, 17, 2, 3, 17, 18, 20, 18, 19, 23, 36, 37, 49, 38, 39, 39, 49, 52, 49, 54, 53, 54]
def mpG : Nat := 0x1ffffff
def pool6G : List Nat := [60710285607426]
def xsM : List Nat := roots_55.map (· &&& dom_55)
def goalM : Nat := goal_55 &&& dom_55
def NN : Nat → Nat
  | 4 => 38
  | 5 => 64
  | 6 => 22
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xfdb464cbec2ae4dfe70eee96da93a09bcb86c86abba62409ba2e862fb871c8ffad7b7851a64ebcd9a3601367991faf7497e9dfe096a66e5b9626b4e59204d155904b13fc8d3a8bda7eefd1ea7a258c6f4ff690934d80bee84d5be36d49dddad249110cfa3c00a15b37365be035ca227735b268b7232efe1a218af86420ea57f70f8f15e50f0fa6dd0e75f8f90d5056760ac4d06a08e8c8f6
  | 5, 0 => 0xd44e7f1ad163e36dcb86c86ac68917a5c008a15bba7d977cba0a573eb1d12266a542467ea4daf05ca3601367a22b8d0e9f153cf493e7046c9367956492cde7809256e2799204d15591a822218f1cbef18e0c0c068d3a8bda820c535281b750a6816abc5180fba0677ecac7957e36a1b87c315aec7be4219c79ebcb4579d197a0765cb82772ff1ce070c17eb06cf886a76cdb5fa66b66dd1d68111a2b5f214d135eeb8f2254a203e24d75486a3ffe12903f9a6a393dccf9ec35d615cd3478c8ee31d366d82aa6ab6027b801ee2352f7d6218af8641fa0885f165cbfdc1526af631438113611de724a11927a611081c7760e75f8f90cc918f20cb0f0eb046f0bf6
  | 6, 0 => 0xd8f9f269d1cd36f1a5e2e6eba3f876e6963660d16e21827567d0cec255bbd1f444608fe23ed527902932dee327b801ee236d2b7b2352f7d6218af864165cbfdc1249c6e811927a611081c7760ed4e76f0322b61c003c1023
  | 7, 0 => 0xa5e2e6eb
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xfa00f000fa00f005000f0005000f330033003300330f000f000f000fff00ff00000000f800f000f800f0cc00cc00cc00ccaa000000aa0000
  | 0, 1 => 0x5500ff005500ff8800000088000033003300ff00ffff00ff00aa0000aa000000000000cc00cc00000000f000f000f000f000000000ff00ff
  | 0, 2 => 0xfa00f000f000f0ff00ff00cc00ccfc00fc00fc00fcee00cc000000005000f0005000f0ff00ff00330033ee00cc00ee00ccff00cc00000000
  | 0, 3 => 0xfa00fa00fa00faff000000ff0000aa008800aa0088ff00cc00ff00cccc000000cc0000aa00aa00aa00aa00000000cc00ccfc00fc00000000
  | 0, 4 => 0x5500000055000055005500550055ff00ff00ff0000ff000000aa0000ff0000000000000000ff000000ffee00ee00ee00eeaa00ff00aa00ff
  | 0, 5 => 0x88008800880088aa00aa00000000fa000000fa0000ee00ee00000000ff00ff00f000f0ff00aa00ff00aaff00ff00aa00aa
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x2413c8440904040c13c4424128f40c93c540c704e424100d430904b40c90404040108404a004424014840c704040c100640c014440c20404
  | 4, 0, 1 => 0xd704040c704f45892804549280424100840c704b4254040425128040c13d3424128041c100840c900541c128040c7005448904040c944e4
  | 4, 0, 2 => 0x24a00540c10134241019460904040c904f44890054
  | 5, 0, 0 => 0x59e24a695e54929a578905a21432416a250032410103261040578904a694324100b50de24181437c904050de25a154378904050031c101031c168050de24175437096da5
  | 5, 0, 1 => 0xc904099680c904050de2419d432416c0578904a995e24169950de26615658c905a579824169560c904050d5241015278968550e4241694325104050e3241014324100f5
  | 5, 0, 2 => 0x789040214024128040c9060894379a14450de04011400c9005478929a155e26b05a50c7241015e2412805a83241015e24198850de2401543a4904050de06611432419a25
  | 5, 0, 3 => 0x49e241694324100850032413d0c0c904050c904a014378904f578905a354324100e5781684214324100550090402103b0905a5003040111e04a6845789685214378705a5
  | 6, 0, 0 => 0x94378905a60de24168860de24129a60de2416ad60de241685601e241688500378168450032416a250000c9040401e24129a50de2416a26003789685500378904050de2416806a8378905a60e978905a6
  | 6, 0, 1 => 0x58378905a60de54905a600378905a50de26105a60de7c905a60de2416ae6
  | 7, 0, 0 => 0x378905a5
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 28
  | 5 => 34
  | 6 => 40
  | 7 => 34
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 56 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 6 0) :: stateWires n (ids >>> 6)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xd20c0016f9ffc31c73e7beffffffe306906003ce38c1a41800
  | 0, 1 => 0x2df3ffe90600031c73ffffc60d20c0079c718308200000039f
  | 0, 2 => 0xd20c007fff183ce38c1e71c600000007ffffffce38c1ff1c60
  | 0, 3 => 0xd36c2e7f07e034c3081ff1fe0f20e0069b6170000001e71c60
  | 0, 4 => 0x2c03c01649e8fffffc1fc1c00fe0e0000f81ffcfb8f9a7f87f
  | 0, 5 => 0x69861034db081a41800f3ee307fff183fdbfb9fffc7c
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfffd4d000159571c534288df5fff00075de82a8e3acaa89890
  | 0, 1 => 0xabb3b7800600171fffffff89054400051c0003aee414001fff
  | 0, 2 => 0xfff9057fff597aefedfef8000abb1057ff8a6bdf3bebff8000
  | 0, 3 => 0xfffd6f7e27e415d31a9ff9ff5a00e802bb6370003acbd76000
  | 0, 4 => 0xa803805449c8fffff21f89890fc400001d81bfdfbbfaaff8ff
  | 0, 5 => 0x1861115d8001f89a90f7e0007ffc82bfdbfb9fff8dc
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 25 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 25 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 47 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 47 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 47 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 47 then wireAt i else 0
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
  | 4 => 5
  | 5 => 10
  | 6 => 4
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xb9f877ba9f153cf496a9555d435714cd13cd899a
  | 5, 0 => 0xfdb13be7c7af0354a5e2e6eba201eca16cf22bba698ea69e3e506641236d2b7b12b0554c120a004c
  | 6, 0 => 0x9661eed382092a6e2659db280893e084
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x80100
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 20 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x0
  | 5, 0 => 0x1ac
  | 6, 0 => 0xf
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 5 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_51 roots_51 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 1 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_55 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_51 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_55 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xaaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa, 15)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_55 == dom_55) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_55 goalM u ys) : RunD dom_55 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_55 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 32 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_32 : ∀ i, 32 ≤ i → i < 38 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 6 32 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 38 → Z 4 i = true := (range_split z4_0 (range_split z4_16 z4_32))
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
private theorem z5 : ∀ i, 0 ≤ i → i < 64 → Z 5 i = true := (range_split (range_split z5_0 z5_16) (range_split z5_32 z5_48))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 16 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_16 : ∀ i, 16 ≤ i → i < 22 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 6 16 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 22 → Z 6 i = true := (range_split z6_0 z6_16)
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
  scr dom_55 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_55 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_55 roots_55 goal_55 8 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_55 goal_55 := by
    have h0 : isConstB dom_55 goal_55 = false := by decide +kernel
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

end S_55

theorem low_55 : Lower dom_55 roots_55 goal_55 8 := S_55.noCircuit

theorem low_59 : Lower dom_59 roots_59 goal_59 8 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf0f00000f0f0000, 1, 17)] (by decide +kernel) (by decide +kernel) low_43

namespace S_63
def pairsG : List (Nat × Nat) := [(0, 2), (0, 4), (1, 3), (1, 5), (1, 9), (1, 17), (10, 2), (34, 2), (35, 3), (12, 4), (14, 6), (8, 9), (10, 11), (43, 11), (12, 13), (14, 15), (47, 15), (16, 17), (16, 18), (16, 20), (26, 18), (50, 18), (51, 19), (28, 20), (30, 22), (55, 23), (24, 25), (26, 27), (59, 27), (28, 29), (30, 31), (63, 31), (32, 36), (33, 37), (33, 41), (33, 49), (34, 38), (35, 39), (44, 36), (46, 38), (47, 39), (55, 39), (40, 41), (43, 41), (44, 45), (47, 45), (48, 49), (48, 52), (51, 49), (50, 54), (60, 52), (55, 53), (55, 54), (62, 54), (56, 57), (59, 57), (60, 61), (63, 61)]
def r1sG : List Nat := [0, 0, 1, 1, 1, 1, 10, 34, 35, 12, 14, 8, 10, 43, 12, 14, 47, 16, 16, 16, 26, 50, 51, 28, 30, 55, 24, 26, 59, 28, 30, 63, 32, 33, 33, 33, 34, 35, 44, 46, 47, 55, 40, 43, 44, 47, 48, 48, 51, 50, 60, 55, 55, 62, 56, 59, 60, 63]
def r2sG : List Nat := [2, 4, 3, 5, 9, 17, 2, 2, 3, 4, 6, 9, 11, 11, 13, 15, 15, 17, 18, 20, 18, 18, 19, 20, 22, 23, 25, 27, 27, 29, 31, 31, 36, 37, 41, 49, 38, 39, 36, 38, 39, 39, 41, 41, 45, 45, 49, 52, 49, 54, 52, 53, 54, 54, 57, 57, 61, 61]
def mpG : Nat := 0x3ffffffffffffff
def pool6G : List Nat := [69540872585730]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 4 => 9
  | 5 => 295
  | 6 => 1480
  | 7 => 1838
  | 8 => 420
  | 9 => 24
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xef5b9165d6043436d5d0001c8f883bdc5c9bc4113ddd8a453d62b7153a380cfa2ee71172
  | 5, 0 => 0x3dac84713da9c0bf3c92061c3c0082e23be688323baa4a353a3bc83339c61c1f39b538d638b6d6a137fdb97437f4b817363f678c350a4d7a34d4cbbe345df396318ff3a3317a6e272f781e722bba4e842b5dd05728c1f48e289cdaae2831fc1727dd8047266c84fe2643064225963d6923d6a5ad2332d5bd231ad2fd22d5dbd322c2be0d21a1b5801ede97f31eb221961c644e681a9456e2191728f6176d4201169eac2916453e3c13ccc16f120ce7ac109367230faef1e10ec49c000df6d6c70d03a4c30c3f047e0bccacb50b77768e0b6fb35609addaa908a58bd407d08e140782eea5050790d304fea35a04b103eb04674300039f906201dbcdff00b2481c
  | 5, 1 => 0x6e63d3266e188ef76e0c62d36cae6fa26c502c4c6c125a076bcedebf6ba0023e6a1dd4a969a0563469602ad568bfb8556872c4fd67a557dc67a1823866e3c2b56577e37a634610e561a07dc760fcfdaa5c7e22415c51ac525b2a922e5aa4c0085a58954059a21c8e5981545158d739c758899a585746ed8e57186772557e8ae35546ebec550ed90054839ad353ab295c530ae37f52e279b2521470f5517c3bba50e301b750130af44fc1f3504e9934f24e3632444cd75e004b996ce24b0245b64ad884ad49208c1547c492f246b649be46b1d53145b2cd8644cddeb943ed566d43be0dae42b00e81424066d140ba5b3540b22c2e3fc9e9663f6e7c173f2ac79b
  | 5, 2 => 0xaaa8d3c7a9d9b1f0a9c782f7a8e4186fa83e6268a73ada92a50073cfa4f78a57a3381124a2f1d56da2a42461a0eb4a81a0065f2b9e0820479c4896f59bf4666a9b36358d9abf13c699bd0b2a9976ac3b9760dbb0968f5e3094394523937d81e293471284931a9c9592bf06c591c5335e90d095198e59274d8c310fca8883b7c688452bfd88075f49879ae29b8535748f851ac96f83fbd21982a50ad28288178d81a8175281418db981190fee7cf6fc787a6f832e79fd7dfb799500a779425de77935b43b76c3645c76a526c07692d9a9767b7acf765660ef74ce1e517436706c7324e07471ddcb5d71374ca870ea79b17052f5ba6f2217066ed775a76eb32142
  | 5, 3 => 0xdda86a68dceb117ddb46de73dae91e5cd9f6ed20d90e0afcd5e1187fd4a6c313d3aef259d39f2139d34ba038d26bb9d4d0ac3082d09b09cdd05e9113cfbfb281ce29cbf3cb5da2b5cab7706dc8cdabafc88bb7fbc79c2657c799855cc5d4ca04c5bd4649c59bb684c5198e13c42b8c27c4035024c3d0f6fac2d9e0e2c22f5eadc1f12564c028c2b9c0012725bebbc47dbd64fcc8bd032634bcde9b57bc2fb5aabc1d5967bb8a8d41ba22ec5aba197fb7b9a727eeb6eed59cb67c7dd3b59c44bfb4e1ad1fb4701834b434601db37e2945b2f8c1dbb1ba1692b169b2c5b11f9b36aef56d01ade7c1eead7abe81ac65433bab7601f0ab49d8e2ab15d734aaff60af
  | 5, 4 => 0xff739cd3ff502d18ff20b2cdff09e345fe816a34fcfb2006fcf2864bfcbf1735fc3a495efb64e539f910d491f3d1b7b9f1eb79b2f1d3ea6bf0a2df9eee74073dee2d01f1eddf6282ed4f42a8ed22ccb9ebaa9d62e7f68fc6e776916be7040d4de641e40ae502e4d2e24d5c21e1fdbc0ce1f2cb64e170f8c2e156551ee107e525e0607580e0320ca8dfad08b2df7a4e97dee716addeb977efde9182c3
  | 6, 0 => 0xa5cc6ef0a5966fb0a552686098e761709802f080942eb9d0904224f08de7cdf08b0608d085b5d06084bce6e07fd9df507c4314507c253a607b1406207ad34b2079ec73d0799adc00785c1fb077691d6074076e806f786ca06e6ce1c05fcea2e05dca7d305db819305b288e2055e16fc054c2c58052297e20514d5c005123b6e04fb835d04ebb28c0446b327043ac6c9040f708103c2b57903b4033203b136000396e4520331adab02ff1a6002c5ec6202c036dd028cb15001fd8ed101d1921101cf713001ce043e01ae81110196fffc0191fcde0179e568015f3a48013d85c70139d8a101286b4400c78cfd00b29abb007eb38800598859004fba5d004042f2
  | 6, 1 => 0x140cd7d114077a6b13bcc61c13518a861344276f13201bea13117ea012d3cf0912b0581f12a74ade129405d3128ffa881272b748125288081242ea83123931b2123230e5121ce1c312144d911212edd911d0c9e411bc34e7117bc6621176d3ca10e622c410c63b4a10c17ab210bfcac9109231f3108be15410814427105187041003e7950fbe0fce0f92344e0f8432c60f5f0d6e0f2d7c320f2522350f1633f30eeb13500ec49c000e98ea110e9826110e46ee300d891f440d63ed930d1505f20cae8f810ca26fb50c8cbc3e0c2a23330bf576830be946530bb7f2590b6f56da0b51386f0b07a6f50ad014170aca81b30a9084330a80a8b60a74a3340a65fbd5
  | 6, 2 => 0x212acd6b2118b596210460b420b0652c20872f65207cd8692009ce721feed9c61fd528dc1fce8f751fb69df71fa5f7b51f7c81fd1f3646461ee8953a1e82ae731e724efb1e36b3af1e2e375c1e1608841dd35cc11daadea11da213231d85bd521d4a39ee1d2fbb5a1d2288221cfc62f21ce4be851cd06c621cc77e8a1c8850801c7c2c951c48e20a1c0ab9e41b6e9d7c1b1b06051b1503341ab9dc0b1a8a014d1a27f90b1a0eeca3196a69281961c4631957954b191711dd1916217b190acc2718d9fb1c17de9cac1788ca8c177aa666177927171770ee22172a3a6e16e710ff1678d05415ec0d0a15d1696615b8806c15add1681582f96d156753ba14eff77f
  | 6, 3 => 0x2cf0c93f2ca35a8c2c66e1d22c44e2072c1e72ca2bf6142b2b5405102abe61722a4c7b3629bb939629a7d777298c2afd298abd74296eabbf294b9c15293a33912924297128f847fd28bff958289cdaae287259e928174d1f275a480d27520d292752012b272cb98526ed44a026d5ecbd26d4f9c126c83006268bb695267cea2b263f8ca326265d43260e5de8257e3abd255dbe9d254c0e9b2545c84a25288948252463a12482d3412467436b242d653423e1b89b23d6319c2393bedf238fd584237f4b6b237c48d9232606e822ffe52222e071d822cb394322a9e4b922a8163922972eac225a76ca223cdded21e2fd45219821e6218bb90121897f102185119c
  | 6, 4 => 0x36675d333641bab2360dd93d35ef20c43593dc9a358d8a0b357cd3c3354fd2bf352f2838352d5c6434987cd534797c2133fcc48d33eeb11b33b7e6fa3381b3923346208e331bed99330281d332fc7e7c32c7938b32bc5b1b32b4e264327ced93327ae4c032765fa9325e161232530d613209c3cc31e0b59830dfecad3095b3673082bd763072394f3060e870301c1c192ffc3c072fe880162fc35f112fc29a1e2faf8a7d2f6091ad2f4c27a32f3f92682f3d32b42f19f7a32f04ff262ed3ce632eb92abf2ea9bf2e2e8d91bd2e8b01f82e74a20c2e70df342e6abac62e33740b2e1d3d3c2e0215962dfe876b2dd1ad8b2dc27f972db0d2bc2d3e96c52d0dc1be
  | 6, 5 => 0x406fdb2f4056839e3fb9c1a73fb817fa3fac0d073f90a9843f3bfe143f35fd4b3f33223c3f25fd303ee6274f3ee582cd3e7b4b9c3e73cf863e55ace03e23a2943db77f463d3ac7123cfa85753cdf8b5b3cbc66093c6d33923c434cd93c151c9b3bdb6ccf3bb28d163b8fd7923b4238233b3d39543ae1eafe3ad860c43aaaf6cd3a2db64f3a151ed13a06943a39f6ee3439c11df739b9eed639ad59fc398edca53947970d393e622739077c7a38e67e4c38d42af638d4220938bcea3538a81ef5388368c4387426833861ca40385aed21383ef5c9381aa4aa3806760a37fe0e0d37cefe1a37910d68378e176d377d550c36e6240436e295d236d9b4fc368805e5
  | 6, 6 => 0x4d508d7c4d42f0c64cd672744cc706e34c7f3ba84c767b234c04235a4c00b2ef4b7efa684accd0644a85b65f4a1466604a10af5b49bdc69e49bd378f49a7556f497afbaa49579367492b1d7848dd3dd4487bf95b481b4fe547bfc48d47bb965447a9131947a5a1b947a1c50b47a0a55d479893a046fef00a46f3941546dc0b3246d1a24046a5f4a6466924ec464306ad45630b7e451d0a97450e7b6b4506308a44d3b6ff44d028d44455cb30444b352b44491cb54416d31943ddf63543a6031e43170ed842919bae42740eeb42707744426e2014425c8f3a42193add4201b72241ef8bcd416faa7e4103894f40fed40040b0edf240a8f111409fa10c406ffd00
  | 6, 7 => 0x5b2a922e5b276c995ade296d5accea6c5a7026e45a54c0195a434fb45a3b125359e7ee3b598154515925e9c158f112e4583a2ef7580dbe89580195be57a135fb5795e745578332955755384d575012125746ed8e572d8f3556c4cd6e563cb1a05609880c55e3d9c955c9aa2555c4d39e55c1b22a557e8ae355527bd5553b3f3e551deb8155161c3454fa885b54cf4b415483357b53fac6ee53f4091553995ca553277e2d52378dbf5121a0b3511c4bed5102660350e4481950e0c26850df62b050c70bf75088ef995079bd1e504bd5775036d2235002eb154ffeb4374fa593f94f9011114f2282764eb02aad4e85d9384e7dc5fb4e51bacf4e2a48484dc646bf
  | 6, 8 => 0x63e8239f6396a63b638b3f646365af866350b78e632fd21562e7957562e3a68d62de11fd6292489f627846d1625ed43b6254fed96218058a614755ab61464e05610fe1926103113e60b954aa6066f833600c0e495ff2e5bd5fd7ef945fd270015fc138405f9e465c5f932b0a5f7bbca85f7afc405f6647205f2cd89e5f2ac8065ee03d625ec004205ebb4e9d5eb484ae5e422ce55e27c1645e1fa56f5e0d1dc05df957535dbeadc75dbdd1955dbc33565db5699b5d9ac5f75d915def5d8e50585d608cc45d4c55fe5d4c03375cef4d865ce28af75ca499915c9403cf5c86ba0f5c58948f5bf1798b5bf0e2135bd634625ba382835b9ce1395b6bfd315b46dfe3
  | 6, 9 => 0x6e2fea8b6e13482c6e03c0bc6dce3ec56db25f796da63d766d19aec46cda83706c907bc16c3a40cc6c2a76ad6c2511e76c18c3026be933226be7419f6b331ff66ae3ca936adc448c6aba7bd46ab878166a962b246a7172ca6a6731f96a57515a6a5666756a23d35b6a0f10d169c883c169b7b87869a2e6b069673d92694fe0066929058e690c14cd68a3e767687917c468333a56681ddbe9680a59d267b1e45a67ae2a06679e856d67718ed8674aa1f5672826de66d48c7e66ad06a5667b89e26672fc116653a89c664a7a6265bc40d065a52d8c657e37b6655cc5426553f23b653c8ef76520151a651a585b650fd71964f952e76498b794649276a063f332ba
  | 6, 10 => 0x7ac5db0d7aa3a7997a3c31a77a39177b79fef3b079dd590079cef4a679bf63cc7984b56479466969793f90df791d242578af1aa878a9262f784a263577d54b8477cc152f77a30ff677a096e0779b32377747f7dd7738cb72772c7d8e772b22c977281794767611b1760cee1f760b20f275f4239b756e7b687555456a754055e8752d40767526f27b750b876c750360ca74d8a36c74d433ae74a130327484a2927430292f7413b30773ddd0ab73b4abc57322d3ac73115a2f72e01599722798b97181573b71326a9270c6ff7e709dd914707da89e70636afa70619c7a701999d06f5b5e4f6f15ba376ef80b1d6ef10ac26eee5ae26ee453ac6e63d3266e54d3fe
  | 6, 11 => 0x84cd5cea84c6919684a18da5848e1f3c84649424845c065b84418c26843a4cd683a23d2d83917e66834d62db833bb76a82bcaf0382a50ad28237a15f8204c15f81ea047c81d6d3ab816e628981636cd28143143381222a5780f574c480d4f6f580a666638085455380565904804243d5800726527ff330df7fea7edb7fe4013b7f08b71f7f03492d7ede2c927eb46f067e85c4cc7e6ab54e7e5dc07f7e3595587daa063f7d7c94807d6ee4e97d6910be7d47c0737cfcbfde7cf6b8f57cdaf4137ca04bd87c2a65757c1f12f67c1dfc907bfafb337bbb9bd77bb80dac7b949df17b933dfe7b91af347b4e541e7b3832d67b3298737b2ce9797b2cd5637b20e5ba
  | 6, 12 => 0x8e21f71b8e13f7218e10a4e68de619578de4435a8da157de8d9a6b3f8d5b61c68d524e0f8d4a2fc58d3c4a758d2d9c7b8d04aea08cd7d7fc8cd13f168c7234028c6bfdd58bf362ba8bdf0c778bdb5f788bd505418bcbbfcd8bb730198b937bba8b4ad3bf8b39997d8b0f5a128ae81cd18abef05a8ab65a528a76bb528a69189489ff9e1089f99f2b8989ed48898984eb8978929089571b2b89495dd38947c28c891e122788f6bf9588bffb4d8888c9e78863e0d788631257884f0b5c884c4af988263da487fb027a875d8dfa8759faf886ef59c186ed3cd286db31c786946032863407e48624b8d68602913c85f24b8285de5c0585b89588855c35348524e5b3
  | 6, 13 => 0x97ba1a75978b94b2978244ed9776bdd09750aa9596f52dcc96d4fe8c967df8e09657a52e96509b4b962f81cc961d4cbf95bd899595a582879589637c952a7fff9514a8779506d44f94ff486b94e4926594e090e89486c1d894517a42944435cb9422ab2d941d2f239414aad294144bb893dfbdca93d7325e93b7685293b1b2da93970cc993962304935cf41292fd9fb492f034e892c51a5992a9604392a7c3ea9289af1592631d45922ec4bb920f5171920ea62e91fc390191edb25891d9e4f591c60e4591310605908858399012e4229011824a8fe4ac768fd0c72e8f8232138f4b88a18f4ab0738f2f69968efb91898ec542038e8f081c8e5158858e505aa5
  | 6, 14 => 0xa4347306a421f120a41a642aa40c15d2a409ce28a3ba3ea4a3323a85a2e56df8a2e16084a2dee76ea2d109faa2c15b04a2b40e9ca29646fda271aea1a22489a7a1bb1e45a1708b40a10dfefda0e47a61a06fd2fda064d46ea041bc519fd19b9f9fc2f3209faaeeb09f9d7c899f7d7bb69f5f43d69f3f73b09f072ee69ef23eaa9ef1edd89ebc5f909eb63d339e98e8f19e0a2df69dfbc3789de626599dbc71569dab64c99d8f32989d80f9859d32b5589d13f6189d07088c9c93d6c69c455b609c1a15d69bf7bbf19bb9866b9b927b159b61a7d79a98cb2c9a542fa79a540ac599bd0b2a99778fb499663330993e2d6f991b170a98ad7a9598ac4d6c98a8bf41
  | 6, 15 => 0xae451d07ae42fa21adf56dd1adf287a6addfadfaaddb651fadb0c883ada18cc9ad8bf642ad6e61b2ad168719acd284efacb80c5aacacb317ac9ab39cac798a61ac7723f0ac4e72dcac4b500dac3fbde3ac2ee714ac05c352abeb45a2abd477afabbc8f4bab81e710ab204553aad267c0aa87749caa7c8eadaa280e3ba9a905dca9796553a8f6ca8da8cb6c5ca8861101a859eaf3a843fe72a82a4b12a7febf5da7d53455a73df762a72deee0a6d18e8ca6891937a684ab2ea6560c92a64424fca5ca04b2a5a75f7ea56e1f5ea5641dbfa553bf2ea53cb8d6a509a5e9a5066567a49448e9a48de683a47b3d13a475873da46c0ca8a45016a0a449e919a446e597
  | 6, 16 => 0xb9f0f54ab9cc3bbab9c96864b995ddb7b986c4f6b8eca637b8e86d86b89d50d4b8993ce1b89546fbb887ca64b876e661b82af90bb7ccd644b7b58b02b741fd1cb7262f7cb6f77daab6a75e40b67c9019b668badeb60769bbb5fbb771b5f9a9afb5d7622ab5b5dfaab597b49bb571e646b4dec000b491eb17b48212e8b47f642ab4351023b434601db40aeef4b3df56fdb3d8a9f5b3cfd25eb39d4d71b3395308b2f6302eb2a00218b2952da3b2848c1ab283d865b247e675b1ba1692b18b9460b1733fc3b1193c97b0ef6a38b0d9a06ab0d1ff21b0c7e3f3b0a2646fb088540fb0761d58b05b1b5db00d7fb2af436f62af1f7650af000306ae8b659fae66fb09
  | 6, 17 => 0xc58274f5c560d225c533ce90c5111d04c4edc49dc460a807c4596798c45536c0c4432140c41740f5c3f982d7c3ed7009c3ea909bc3ca3d67c3a5fa49c37d8d2ec3689dd3c34f6a60c30fcf94c2faba97c2f6460ac280205cc20289c0c1e52c55c1a6b591c1803439c16dd25ac14bcd94c1124f92c0b4c29fc0920075c035039abf7c14dcbf69f371bf66d723bf5c225fbf2d93d0bf1b2595bef78b8bbef47f5abed47392beb5ebedbeb0ee8cbdbdf04dbda32ff5bd68f4d0bd380239bcf69d07bcb07f80bc98cb95bc63a85abc3e1609bbc6a8c7bb9bf0b8bb89727dbb070326baf6da4cbaec0593bac082a1baad22ebba8279d5ba634d13ba5e0d5eba04a7ad
  | 6, 18 => 0xd0522678d011da43cfef9a35cfa54707cf994254cf95e260cf295007cf26ea8bcf235789cef9e76eced72d32cec3ac21cebcaa6dceb6b67eceaff244ce9526b9ce9325dfce6a29c5ce59a79fce57ec36cd7c02c0cd319bf1cceb12efccc9d396ccc23d60cc577bcdcbde078acb5c9b3acb5145e6cb0513fbcaeb9b70caaa1806ca7aa31dca5f1347ca59d219ca157b0fca05d7a1c9f3e859c9d7cd09c9b767e1c9b3bbc0c9442a75c943ee0dc93a1406c92d8abec8f7b4fec8f68b06c8ee0613c8e9b557c8e65ba4c8dbf737c8d841b4c8d68dc9c88efe88c863a37ac839097ec80bc8dec7baf93ec760fc13c72a654ac69889dcc686ebd9c66735e2c620f326
  | 6, 19 => 0xda7a62e6da4c7a36d979c1ced919b5add90ea9c5d90a4bbbd8ce7b18d8acb240d8961d2bd87a2412d872e572d85c974fd854d7a7d812488ad7e8a131d7e6c4fcd7b3256cd79ebb6bd77458b8d6b68496d6917975d5dd57ccd5c5c52ad5bb2eedd58e0269d589d88ad57a701ad56ab46fd5665ec9d5452bb6d54062fad51baaa0d5007d3ed4ce0b31d49d4d56d4856199d45712ead43eb6b2d4355a66d3de9ba5d3cf3014d3c105cad3bf1657d38b5e67d35cd84bd2f6bc70d27d9f10d26297dbd2355385d206caf2d1ec7174d1d30400d1c5a1a2d1c2fbbcd1852830d17ed746d17c5662d173782ed15ea7bad15349d9d1424602d140fb96d125c1b8d061f1fe
  | 6, 20 => 0xe983cbcee8add6f2e89f1d61e89d30a8e8949d25e83841dce81f06c2e80a176fe7d32e12e78a6a23e784df21e773d623e6d49d4be6624582e6352adae5e73c9be5c0ca63e5b8a409e5afe7d6e557d045e54a5616e4e96eb7e4dd52a9e4b735d6e4a8a4ade3bb376ee372d06ee35f08c8e2b435e5e22d262ae2259d05e210c6dce1e93b53e17eff5de1607162e0b558c8e0b036d4e0a0e5b4e0614a2bdfcf95f8dfbdb4b8df5822b4ded9ddfddead5b91dde4eea0ddde134add82b20add743f09dd2b2648dd201725dd1a5b1cdc8dbba2dc488e5ddc3be9e8dc1e4565dc05a919dbb46de6db6b9cf6db53f180dace871fdacafb0cdab550b0da8d7577da8ac557
  | 6, 21 => 0xf2e63828f2c58159f2bfeba8f298c316f2839d4ef28379e5f221ca1bf2106325f1f16accf1d3ea6bf1c53c67f18a7511f17e3a7cf1750596f171a5a2f15cf9f4f12f6847f0dd2eb0f0aac9f2f09ae6c5f0986daff0721f1ef04f6d92f006fa02efeef742efbb031aefb5967aefaa0018ef2bc097ef088df5eedc7c96eed14404eecf3c16ee9e00a2ee8ef1fcee89c698ee4e2022ee2d01f1eddf6282ed8ab358ed652436ed6474f1ed0ac7efec9dc482ec976693ec75bf5bec4d0df9ec3d67f3ec3ad689ec017c18eba0e0c5eb85d84eeb5adb5aeb349510eb1a9bc8eafe0066eac08ecdeaa843ffea899a7eea5c54ddea4fc553ea4d5d07ea175907e9dbc484
  | 6, 22 => 0xfeaeddbdfe67ede7fdf9659afda0e869fd51fbc0fcfb2006fccb40e1fcb87c98fc7a80c6fc5e3bb6fc2cb9cbfc02cecffbc17a01fb8db5f0fb46c9d4faf88835faf717fdfab70f77fa4d8613fa385a91fa16fc6af9edb052f9c7dc56f9b10c6bf997f82df93b6d51f9393ff2f8ee09e8f8d190e2f876a225f850e7b4f844a315f769c5abf71c263cf6b3f407f6aa72f5f68f9674f68f5d24f6419716f5f68413f5ec7cddf5c0bb60f59d63d5f586cec0f57efcfaf57a2514f569d7fbf4d1b699f4cdd1eef4b1a48cf4a3d701f49aada1f48b14cdf464102df45c5fcbf43ccbb4f409d343f3f5a624f3f5712ff3b6243df340a943f33b7c76f31da400f30184fa
  | 6, 23 => 0xfff239c3ff8f075cff889f97ff739cd3ff64cd6cff302670ff1cec33ff0d80a2
  | 7, 0 => 0x9193e1a0895d519086df8bb083884a1081030a60801277907fba0f207cb8134078f4498077cf015075c95f30754b6cd0750f5920749dc2006a471e50694c2350657c7600612866c05f81c9c05f3a13e05dba0bf05c6c8a205b8ad5a058c33650532d237051860a305046c2604ef59c904e1f88b04de96e804937c35048a1fd1046f348304623bb20451e863043d33b9040313b203afd081037c7fb60372d536036a9062036514f1034547c70331cac602c4fbd30280d144026f5e2a026929af0264040f024702150229321f01fd066101dd076b01ace790017d5a38012d7bd20129179e011b5cc6010b026f00cc52f700bd628100a904fd009978f5007eb388
  | 7, 1 => 0x12528808123727b51236eff11235f00a1227f09d1212edd911ec669b11a63a90115c587811514c7710fafe6d10cb32b110c7913810ae9f6f10ac283a109959ad108dfb001088a6a4104dd56b101ba33710044b540fe2f5fd0fdb7da20fcf05c80f83d7b30f54bbda0f4801f60f232de10eda7d8e0ea78e1e0e53c24a0e4d53920e4258b60de050250db9ad4e0d76d0770d52fdb80d4b6ee40d3101500d2f75e70d08dd900ca196390c9069710c8c3c3f0c7dfb360c6465da0c4d96010c4a18d00c1b94cd0bb9a7120bb355150baf26cc0b75dec60b66943c0b236e970a6f545e0a5133e10a3643350a0eeb5709f9653009bad191098807b8094a91aa0933f6f0
  | 7, 2 => 0x1c6686f61c54452b1c3444581c198c1f1c0015e91be1ed621bc1ec8f1ba9074c1b8f4bc21b36af831b10f3781ae777391acfc10e1a99fb731a4ae68b19d6e25419c939fa19bfab7f1995f1cf1990580c194ccee9194a9f681929eff61923b8f5191716d11914d25c19112a6618d8479f18b26e22189a812518917f9417ec8ed517e17fa4178e4e9e17460c8c173fcca6173ca74e173aa2aa16f86d1d16df315316b5a5a31658ec56161b607615f4f61115d1b92315829e4815653d681515e26114f0be4514e20fca14d1b9a314d158c514ac383414a31b91148d3aeb145e7f49141a2b17138bc72e1383c8c7136868e913196f6512ffce6912e4a74a12839db9
  | 7, 3 => 0x24946f0f246a0b8a23e4b78223d67e5123d4e82323cb2a4223725fb9236ebaf8231e048e2304dae022b7fe0e22a81639229dce6a228895d5226f3018226584472261afbb225a76ca222943e521c06e8b21883b572185dc37217a002e214e16c2214d3e852134d4a1212e8f01212acd6b2118d8ca210f796620f3c54720f3361220b07d81208b567020814bc420319d79201f91b42014b884200c227c1fcadddc1f90ee121f90ec081f8c66fe1f6cf3b41f23b0881f21de751ecad99b1ec8714f1eb1f0a11e99e7201e2a12ab1df5c4f81da213231d9ebe2f1d57bc371d269b9f1d1ff9bc1d1a31a91d0839f91d05ad701cb443d61cb356241c7c854d1c6ef042
  | 7, 4 => 0x2d166ffa2d0fe29f2d0c54cc2d0b08af2cbfb75d2c80f5442c6bcc602c4fe0ed2c456d6f2c13df762c002f4b2bf0eb492be9b75c2bc334592b4473df2b1a13992b18279c2afbe5a92ad101ba2aca669f2a8dfbe92a898de02a876afa2a71985b2a36f87f2a20277c29ebd86a298901d72972f74d292cb8d4290c466228ebeb2e28b7dffc28b6c72128ab86932892c935288ca76e28708577285367de282fb67b27c003a9278930622752012b2730f4cd2716d89926dbc0be2693144425fd3b8e25c5372925bf9df125bdd62c25ae656825a95f122571fe82256a2da72565128125613c15255842f825268f5824fedbc524d5ba0324bc32c924aa8acb249b166e
  | 7, 5 => 0x36f1a5a336c90eb036595b003601f302359b177d35823129354c0f9d3526544434d9b7d434c7ce25348f1b31348ee9a334824e4b347b3631347b000a34770d1b346c53a434310db2340c055d3403b3df33f9fbdb33eeb11b33e91eb233e9102333e033d933b8069c33b3dc6c33b2c29e337f65cc333bee8332b6afdd328aacd0327951d132681bf43260b7ac324bda94320b7a4e31fa5083317940ed30c9794130b123c5309c69a13039d3cb2fd90f922fada2282fac51542f2a334b2f244e602eee210f2edd7aa82ed106232ec8fcf32ebebfd22e8c574e2e70df342e4aff5f2e1037222e0d38922e0215962dfe876b2d81375d2d7eac952d4ca52a2d494c55
  | 7, 6 => 0x419fa1554173da3e415846d04132357640c01d5940b04b794099a79940879219403df3b0400633023faa646c3f5fe1ad3f4b285f3f36e8fe3f1506d33efbbcfe3efb16aa3ec491353e9bf4f73e4004513e299d2e3e209aba3e098a5f3dfda9d83dc1ee473d903e6d3d80133c3d71fd593d51cce33cfa499c3cda48383c54033b3bfbc27a3bec9c393bea78c83bd1ee373bc085b53bbb8b303bb2c4ae3b8fd7923b7204a93b5f966e3b4238233acc03f53aa0f6463a9e17353a8c70293a76391a3a6d9d903a009a2339e2597d39a206c83951fd303948e7e5389c6cc93899fd5938168c59380acf4537b29af437b032a8374100aa371fff313709d18b370638d3
  | 7, 7 => 0x4a4d8f334a15e6ad4a07ce4749f28eb049e7b3414988577f49760cca496d74f5494860864910e1cf48f220d548efca7f48e063b148ae4b26489ad180483a61304822786347ea9e38473a6d9246ee88df46b17d454697f60b469151e1468e95ab464a487a4646e00c46385932463466834625c7c7461fe423461dac1d461c3de24613b52445faf31745f82c9945dc9cc345ad53a84566e4914561370c45206810451cb28d451526ee44d4d4f544b0b53e44753e7a4455cb30440c880443ff470e43f8662a43f305ca43e12dec43db32d443bbce6943a4a4f9436ed62343662798435959b442e4851042d7bbc842cf8889426563ff42147a2d41f8e2d841ef8d5a
  | 7, 8 => 0x54f2807b548e179a545cd2795454445d544656545431b23f542a3bbc53b8c991537cb1a6530dd69552fe54375271f78f522f6d7b5200f47051ff9fc651d54e5151bee0f351750ba6517228ba5138b869510364c850fece0850fcb6f250e7afa050e1be2f506a9b63505a4917504b97f05028c2035002eb154fd966fc4fc4d3114f968dac4f961a4d4f5a6fd74f2308104f1338b14f09552f4ee29ddf4e3ea2d24e3e35b04e2af6824e1774d94defa2b84dc999094dc0c73b4d3699634cfc97b04ceb75384ce57f6f4cd672744cba213e4c74d9df4c2e2dab4c077a304b6d7f204b685d854b59e9114b43dff14b2d2a544afb27574ad796b84aae98814a9742bb
  | 7, 9 => 0x5db800a55d915def5d32d82e5ce708675cd85f515ca5bb045c5b53905c5656585c4de8f15c4850ef5c2c90b25bcfb5ce5bc7cc085bb749e25b9966485b791fcb5b212d615affc35a5af33ad65aeddb0b5aad6efd5a8e3dc25a8a78315a757c235a69bac659f94f0559e1eeea59d8d2e559cb464e59b8afe259af2fc2596f9721594e87b0594b8920594545ac5943b16558d5755358bd7e385896b7bc588c1fad58805ac15862b63e585ccce3580aba2258039e4a57e37e5757d412c6579862595794d92c578a7e9757833295574a3c0757418df9572807ea56d3c25556c28bb956b1bf49565e118d5593c9de558acbc4553676565522f61055073dee550243ad
  | 7, 10 => 0x6722c01367068df5670425a966d864d666d7641166cab0a76694362c6691cde0667b89e2664bb3f9664606fd65819eda6555e60364f83f6464ef0a7e64ebaa8a64e38e3a64a6aa8e647cb2b5643e73596424ceda641fc32a64127297636c11e0636314566358a8536324bf90629e053d629b960b6287a97662415fa3622150c76218058a61f0d00c61d9161e61d3b15861d10b2661c76273615f6d4f612d7152610a6b9f60ed158660d5ea6c60cfe67b608a602b605adc256051f21a60222eeb5ff8b2ac5fe1cad55fb986bf5fb4db715f993e9e5f7fb7645f3975ba5f1d34eb5f1837695ef8a6be5ec004205eba33625e88f3ec5e31bf615e1f89135df5006b
  | 7, 11 => 0x6e8d7ace6e7b8b376e6656486e28915f6e09f0ed6dea05066dcfec3c6dbeec6e6db25f796da404a86d93f7526d25116d6d219f896ca5bfe46c873f416c6b07056c6767be6c4760526c33681b6be7419f6b5844706b51f0b66b408f3a6b331ff66ae3ca936ad97ffd6ad362d56acfe7bd6ace37716ac103f16a962b246a8d10a46a8a1f796a7bb2e16a7172ca6a6356dd6a2477dd6a23d35b6a161b4269eb262169cae70769c1909169afba8869548d24694f38c868e2355b68cbe03668b193c368950cfd6889474f687ddba66842313068361fb8681ddbe967eab27b67e8804967d0bec567bd3c8767b86005679d177f6776708767539f086742a7d36739e711
  | 7, 12 => 0x76bbf7e376af784d766eb71a766a04067669dadc761c6497760c4d2f760b20f275f001ec75c406ed75c0145375885984757b5f077579e848751601bb74fb6bb774bb12fe748913ee745b7d89745316af7440dbf173df127873d9220e73b7125c73b1119373a95a60736c3eab7367eba9735d3d7c72e1105e72d87a3472d0c43272ab5f4f728607ef727f3775724243a3723af4ec71e21fda71bad21671740d8f71686d2e7162bd4571448e3c711aed517104af0870f6156570f3945670be612170ac39d17098f8c170813c8d707543f17065cf2d7039e20870065eca6ffa95166fef05cc6fe4a1f76f987e2f6f7d4c3f6f45d2e66f43ea976edf7c9c6e976e5e
  | 7, 13 => 0x7ee8c2977ec462ed7ebb02347e9f7f6b7e9f37be7e97957e7e9642097dd66db77d928d287d77b8657d4b8dba7d4a419d7d2634b27d10ffc37cf70da37cbd2ffa7c3f68397c2a65757bcd10707bb80dac7bb4d4687b6ea85d7b6734f97b5f89e47b3d04c57b31925d7b2108ee7b11ecbf7b103aa87ac217347aba2e2f7aac5ec07aa4be5f7a60d3047a5931837a42aa817a21e2b779fb66c579f15f8f79d6185279a6a93479991c2c79966c99798ccf51798c309f797cba9a7976ef1678eabf8178db4aa878d9e79778d2b4a07890a13f786a66567862d689784485a6782718a178213713781e311078130aa377b4cbb1778b3aad773f037d76e3013076d0a779
  | 7, 14 => 0x886e940c87a292758794a6e68786dcb987749ead8759260287439401873d6cca8737715887276c6e871792a9871484f0871338d3870c485c86f1b24686c5198f86b0492086853071865f7def86453eb9864345b386085f6f85d4446885d2e6f085c0c0e685b1d8b385a98f218507931584fab69684d931de8479c87f841cbaf9841371a883ff89a683f73f8a83e19bc58384e7c1833dca2282d329ba82c9e5be82b3b6b782b2a86081a29664816d22cc8159469981222a578119fa028103242c80df133980dba07880b8801e80b0a38480a0215e80458e7c803bcb2f8032d8128030d109802a692c802347c37faa46a77f7cb5047f318cae7f0a5d3b7f0835e1
  | 7, 15 => 0x8f519c358f0950aa8f03ca238ef1cae28eef9f218eebbbb78ed3aa658ecc8e8d8ead3fb68eaa626e8e8f081c8e7ad9d68e6302838e61a9a18e61529c8dc036c08db72a9c8da11cc88d9ceb668d9af2608d9a6b3f8d2a939d8d1126e38cf0a16a8cb5433f8ca552fe8c9ed3b58c98d2ec8c92dcf48c839dfd8c3afb688c0280a78bf682a68be51f988bcbafd08bc8a39f8bc03b8d8ba1dbf28b66f8ce8b37033a8b2f84298b2f2b7f8b277e8b8b1eee678af32bff8adc96ea8a4635ca8a224c288a1656d289f99f2b89f2d53c89c7447a89a6aaae89a6227a8998ffc98997b887896611f2894b6e4e893198eb88fcfe5588f6513388d12d17888a53c5887bae82
  | 7, 16 => 0x9940d3cb993f1922993636ee99292f5e990154d498d545b398d247e098ccc15998c4b6c898a206619897bb259863be119857e68e9811ba8397d1cea797956ff49791bdef977cddc1975f76de9724c77e9723cc6896d72ef996d0132196ac7d5196243b3a96221b21961e726e960e384b9603f29e95decefc95d47bb295caaf4b95b8ff4995aea5ed95a58287955beb7b9553881e954a07bc952c1b27951eb3b894e8795694d4341994872291945669b69408ca479400e2b0939c814393726da5936eab47934f2dc4930d162c92f6b09392a7c3ea9289fbce9274f29591f2424191abc493911fadd990eb9e8f90e37e1a90269eb790238ea58ff0a8ab8fcac289
  | 7, 17 => 0xa317fe4ba2e16084a2dee76ea280c122a26b8c33a26ace1ca23ed8b4a235035fa22151bea214873fa1c2ab96a1a22f76a18a3923a168d47aa14b3eada13013e7a11a685fa0a58af5a0a0262fa098813da093d74aa08a53cea072054ba0262974a025dc419ff515579faaeeb09f7f2c7f9f71efd49f24e2b19ee43e419ed42a8b9ed2f5449e99c5e79e6a3a109e68ddc59e5912e49e276e1e9e00964e9dcf7e389db847829d6189d89d5d266f9d3f16bb9d3df8079d07088c9cecb5349cdc8e519ccba03e9cc95d1e9c963f129c6d66999bfb0ed09bd7494f9bafd4dd9b751e6d9b6f9ad19b52b2589b3cd8b89ac71f4c9a78a26b9a4707359a42902e99b7a33f
  | 7, 18 => 0xab94a992ab840341ab28cf69aafbbee0aaf36980aabd1be4aab912e5aa8ba3f5aa820f7faa668231aa2e0ea5aa076f32a983079ea9775949a9744f92a9629ffba95e17d8a9208db7a917ebcda8d0e661a8cd2faea8c29ae8a8a83ea4a8a7614ca862e3a3a82101fba7c8dcf2a78974f5a77db8c7a7752a14a768b603a76199bca74ac3dca7319a93a721479da7070867a704c7d4a702d24ba6d18e8ca6768364a63beaeea6365dcfa5f66f26a5d62380a5d302cca5cf2e4da59d0498a5689a4aa5435d03a54213c6a4e66ccfa4a82a3ca468f3e0a45d9ddaa4490adba42629e7a41a642aa4134776a40ffe6ba3b71eeaa3731f65a3387a6ba333f748a31a5d96
  | 7, 19 => 0xb5d34d7eb5cffc2cb5af91d3b5a97b27b5a438bcb57ac8adb5784485b57154edb554a760b5500b3db50c6621b4c9c506b49f5dfab4826f84b43a73b1b403b48eb3d8769db383ff86b3510a55b2a00218b29f6498b28cc84eb27bbd58b2069b61b1e9f931b1d2b0c0b1d1fae4b1944398b17f7c7eb177d426b1739911b16daea2b1526c2bb12e1caeb0912b08afbef052afb7d47aaf9bfa02af9a1b56af7e5c2daf78aea8af470c66af37dfacaf2bc6ccaf0c0464ae7a07f8ae43e66cad7d9ebfad74bff1ad6ee3eaad5c62cbad4c86a9ad4c7c09ad466984ad1760b6ac7a27b3ac5d7629ac2cf0efac07cfeaac0704f6abde71ecabdd7e75abcff13eabbb8f22
  | 7, 20 => 0xbd71b8c6bd6d1549bd5d4066bd4344d9bd40c60fbd189bfabcf03cf9bcc92f26bc5ae0bebc1d3206bbf2c6b6bbecc5edbbcf9297bbc6a8c7bba3605bbb9554cdbb8e6e19bb806eedbb7a6e24bb6e97dfbb6e382ebb49c479bb091317bade97aebab386c7baa1d6c5ba5a223eba489406ba3f7614ba33a9d0ba11faf3b9cd3fe6b9c48415b9bd0b95b9a8cac8b98d4c4eb987e788b97b98a3b95bf854b959c6a4b95247afb941a5deb900d6e2b8fa157bb8dfa86cb8b38436b8a23c8fb8912410b8888053b887bdb2b87b6d95b86683b3b82ebfcdb7c51bbdb793cbc6b792a617b7869644b732dc51b72f4b60b657f013b655ea40b645a547b62b8cd2b62871f1
  | 7, 21 => 0xc78dca68c789b6fac7804efec73fbf98c6d9a3e1c69c4b72c6967e60c6936dd8c68530b0c678f19dc65854a2c6552034c6478a4cc631c44cc6033fdbc5a7e8ddc532c1fdc51c6308c4c06a34c4add3c3c483e305c47ed87dc45ac750c4596798c3f04a81c3e5b604c3e51636c3cc4233c3aa5cb7c3638169c35cbd48c33804eec2ea657fc2ad7502c24a6154c1ffad26c1a1f633c11827d8c108c354c0e82d6ac0e46e0dc0df4715c0ddf788c0a3c2d1c06ae177c050f8ddc0324461bf8928b0bf866c7abf5b7fb1bf52f044bf449ec5becb0aa5bebac425beb4e81dbeac5dc1be4929dbbe3bf042be33376dbe29d51fbe1ca4c3be14a030bdb59ca2bdb41b57
  | 7, 22 => 0xd0eea763d0e1bddbd0b8c8bad03879eed01d5aded0170cb9d000bef7cfde46cfcfd29977cfcc3711cf87a8aacf6bef06cf6ae6fbcf16e621ced1b316cea39575ce8a9911ce6005dece5aae32ce46ef54ce37cc96cdb941b7cdb8f3e5cdb5173bcd63cce8cd3abb51ccfb2baeccf29522cce6e03ecc432510cc3c99e2cc06253ecbf50b6acbaaf856cbaa415bcb9f0c58cb8fcc8bcb6aed69cb69ce5ecb5012d4cb349801cb0fec2dcad1ba8aca6eb921ca54dc08c9f8ee7ac9cf444bc994fe55c972d9b9c91fbe5dc900de10c8e7acc0c8e2cba9c8c8794ec8bf4a13c8b2c17ac883bb5bc87d6749c86e866cc861da35c8607001c85246a6c82d62a6c8122111
  | 7, 23 => 0xd8e90a6ad8e17f45d8df48fdd884ba12d86cd702d824d0b7d809fbf4d7a0e62ad799fff3d76f0307d76d37a2d76bdd72d730eb34d72ad921d7293679d719f753d6e8ee68d6e1b064d69eb6ddd6951e9fd6827ea1d62c5f14d616616dd611a401d6005d53d5e245bed5c5c52ad5b25adfd546cc03d5220327d4f0f799d4eae745d47e9fd0d44ab61bd43ec294d41890d1d40806fed40396e9d3f88ffed3a57e94d36d52f2d35e21b9d33cbd10d31b6b29d2d82b2fd2ca2b1fd2818fffd278c520d26feb21d24558f5d2355385d2296737d227a095d1d4b423d1cce4d6d1c769c5d1c2fbbcd1ba769bd1625c5ad113bc1ad10ff778d10eeb0ed1085540d0f46623
  | 7, 24 => 0xe1ca8d02e1c39079e1a70b6ce180ffd0e16485f3e1560784e151bc94e150e5e9e13a07ffe0f9e26ae0e4ad7be0e0bbd7e0d17bb7e0cee255e0a57a9ee0991546e067ae13e06117b6e04d6edde04b75d7e02e78d6dfdb1714df99d6a4df4d7c08df0fc339df0bc77bdead5b91dea08b8ade996fb2de91cd35de4dbcd2de3480bcde165839de07b9cadd4c907edd45fa46dcd80bdadcc9e4eedcc2d6ebdc79da45dc56894adc507f22dc32854adc0b8b92dbea5838dbb46de6dba90328db3ec1bcdafd2b41dad3212ddacbece6dab8d3a8daa45531da641648da5dc6deda02426ed9e8bc7bd9e0ee8ed984ba31d97735a8d95b6233d933be5fd926fbd0d91a05ba
  | 7, 25 => 0xe9eff09fe9eb6b25e9eaae4fe9df5195e9d791d3e96de7a6e94cb292e8e13f4fe8dbda89e8d4beb1e8cf8ba4e8c7fbc5e8a7455ee86ee786e86cf0ede86982c0e85d33dbe83b61dce7e58adae7964c7ee7158a82e6d96d90e6d3c175e6c8900fe6a10310e69ad74ee68bce21e65cd4f6e63e8d6de6352adae5f263e5e5a19da1e58c9a4de550134be549cb3ae542f83be5419b8be51820dde50cd6afe4fb5c23e4b2c0f1e4ae95b3e486cdb1e44ecaabe437d42de3dba162e3cf749ee3b9be23e3ade435e38f12cee381f648e32f3b3ce31c0ee9e30df211e2f6cea5e2d32023e2c8a1c0e2c0314fe2b7708de27b5cc0e26d9beee25821fce1f35799e1d5d790
  | 7, 26 => 0xf2a1cb61f27e1026f26e249ff26c7b8af2571733f2389474f1e29650f1dfb028f147d1a3f12bfc8cf100029ef0e8e1a7f0e1485ef0d31038f0c1c55befea5e8cefa2a6e3ef9f5d88ef9917deef122e32eef0a97aeea6ee61ee91d2c2ee813f2cee803053ee7e9e40ee6b6e04ee5fdd46ee4c4e8eee343295ee2ae944ee16f6edee04b134edf34286edd2a89eed9c5f5ded7dc820ed76db6bed69b08ced575de8ed2ee0bfed105b43ed0b7057ed00522aece05157ecaefd5dec55144bec4ffe10ec309f4aec1d97a3ec160347ec14f7caec1226f1eba52384eb3c7bf6eb1b73d8eb1a9bc8eacca4d1eaa843ffeaa527b1ea9c66b5ea6be45eea59e197e9f6ac67
  | 7, 27 => 0xfa5536affa2bdd19fa25ad8bf9e83ecaf9e1e603f9b38880f9b355c2f9a363a4f9963cc4f966a265f964d1c6f95b18eaf956794af9552142f94130b7f93c1476f9008fb6f8ec6e65f8db2568f8b93ba7f874971ff858e2faf84a8b11f8353d61f82530ccf8200872f8082424f8000cb0f7f3e07af7d7ae5cf7655693f747f5b3f74669a0f7420b39f72f125df6fb34a4f6e37eaff6da13f8f6ce1d19f6b5bc52f660409df65218f3f6436489f642186cf5dbf51af58ada42f577caf5f5467e2ef5373f08f4f34cebf490c481f48e01d5f488d54ef436058cf4211c37f4081177f3dfa310f3b02e20f3a8a818f39639ddf3733036f2c80788f2b654eef2aa3685
  | 7, 28 => 0xffe602bdffd7e52dff8906a9ff5111d8ff46578cff3d1588ff1cec33ff0d80a2feff5658fef8a7f1feb76febfe6db1ebfe52e151fdc2280efdb13b06fd8bbf97fd73a413fd682a30fd41a116fd3c276cfd248dc8fd201151fd1967cefd03f230fcef1659fcead73cfc2cf7f1fc02cecffbfba3a5fbeba59dfbc33c2ffbc1bc8dfba7f2a8fba57992fba0428cfb731057fb5bab6cfb555d47fb3e6e67fb31eed1fb2e4632fb292497fb208967fad792e2fad3ffe0fa9c076e
  | 8, 0 => 0x22b3913a22805bc7226d9e5f220a9a9b2205790021f40ce0204508b51eb180c41de01bef1d3ebfa81cdca4e31c91f0b51c6a4d1a1c1160c61b9b06e31b28af1a1a507ec01a3039c41a2efa0819728323196939d2194d07b418ed5c0818daafeb18bc18ae16ed244d169f5cd91658ec56159b56a6141f8fdd141a2b17140ddc3213ec0a3312d88d1712a155e4128177ed11b6e00f10af5719108a8de8106602d20eec34c30eccb7400d31a8270d2c2e290cda57470c11c00d0b8bbf6b0a5133e10a4a180909dedc1808165c680801277907e6419707a389060670b57b05c078cc0544cdf604be9b5d0499b2c1026f3bc201dd076b01c0cf2f00851c91002f4827
  | 8, 1 => 0x464f44064488eff643cfd02243cb072843a4cbbe4133469f3fe16c1f3f643da43f1911403eca17bc3eb72f933e22f7d83ce83b323c5cd0913c394efb3c05e1c63bcc4b8e3b8c25f93b6b92a33ac228413a1aa6c23889bf72386dc675382614fb376a4f6936f7f7a036aa15773661bf2534f9221f34bca48e33dbc03533ac494931c32ec33150d6fa3092a0e2307f0a653069bd2d30452eee301ce7762f1583e82ea7d59d2dadaeb82d7c3bfb2d6782ad2d2b64b72ceb381e2cbbaac62c8995d12c59ad542aa9504829ac83962900b4f728f2496d28ca10252862de5627a4a9782781934227018cbd2563fe1924f1d90e249d63ef248349f22315feea22f2b390
  | 8, 2 => 0x6f36b6b86f1f7e7a6e160c566e04382c6ce0bd3b6cd46e566bee9c076b3d020a6a866f276a75398c6a20792e69da45856952e2d9679b211f6722ad006716b47367103ec5664a2e4d64d6e24c644d152063e033f763e020e463dabd57619f6a4560c081b7608a602b5fb55da95faaa4325db7a25f5cb7917b5c6c86d75b8a9b545b1760205a0f56b159af2fc258bcfd23567057c45656782a563a363755e7a0d6555e780a5514da2a54b147db53fb90b353ebb6ee5391b86c52c780f052c6dafb526f455b50ba5f8b509f8ca34f85907a4f2308104df64e9c4cfebf194c8d80f449e5240849d837ae4864ec2d479295b9477294e64716cec646e757da46cd9c50
  | 8, 3 => 0x98d247e098a7fe4397e410729790a9e0967edfc896221b2195d47bb295cb9afe95c8700795546bd09542aab194ffe11f9492ddb2938081be9291ef969244de8392427637915051969094369190761323902d5b0c8f0950aa8f0252678e96f8e18c9dbddd8c5ba5cf8c48bc2d8c0b847c8b992cb38b607f79895dd9a188c8f86088a3b6dc8899f1fd86ac8c48867440dc8646d6de85b3ccb185203f7884135e9583490ab082fc96368129707a81127705801c3ae380067e947f2d59fd7db0481d7ac3e1087a98c0657a51c3047a076bf276abcfae76a6ae1375a337077596bf2d7530df3e742c1b0372f58c2c7278be2071cfa26f71cce63970e422b06fb38f08
  | 8, 4 => 0xc2621cf6c2157f87c19b3599c169a7a0c0edcc81c09a3c09c088584ac026c9e4bfd6d0e9bf75efa6bed6e330be620e8cbab4727aba421ab1ba2b822dba11faf3b8db3bf4b806c79fb7794bf6b6e02c80b6c414e4b6b375dab6498d71b35ff266b2c52d47b275c1e6b1f1f8aeb1838f47b141b29aaf359018af1d0a4eae08364cadb8d1c0ad1f9a1cac584a90ab7128a0aaea7c7eaabb0592aa6baa8baa46866fa906a98fa8fc3611a889de48a888922ba77db8c7a7787976a768b603a64e8b36a5ef21d7a429100fa3bd12ada38fee89a156df12a0c6aa12a039bc459ee8568d9e9b8e0a9deb9d439cb25e1d9ca6bdbc9c31e4e49bea8a5f9b0e75849a8d182a
  | 8, 5 => 0xe7311744e72b167be6527f1ce5f93c5de5856fa9e5685c65e4386609e3cc9162e3bfbaace183f5d5e042b81ddfcb65f5df0b1436de2570bcddce86eedd44ebefdbcf7b96db4ac3addb3264eddafd40e0dabcacbbdab6ff36da76303ada067d68da025fd3d963f390d7b87841d7455584d676da41d6494dafd4b5a9d7d4a0f089d428db12d35f5289d2c7c583d2b37aa2d1c37e0ed111535acf54f589cdef810bcddc3d11cd7d2942cd7353edcd52d7cdcbd6d1cbcb41d630cad7f953c9d81675c93ee6dcc9123a57c90dcec6c88323f1c87c4895c7fd48dcc7abb727c6dc9e7ac638f60bc5af49adc58557c3c5742e9cc52d073fc47d69b0c3101f35c2d474bf
  | 8, 6 => 0xff7d1322febb539efd73a413fd1304b1fc4e4806fc2e2d00fb1c975df87f3071f8350b36f7f3cd67f75ba0adf6b22f67f39ec08ff24622c7f198da04f1419069f071128bf05ab396ef2e9b0feee8ad45ee9b0dd6edb87e68ed88b1e2ece046c1ec9f0221ec4713e2eb8687baeb7d2b56eb5881baea5d0618e9f914b3e9e3dfc4e9877a69e95ac8b5e8f3ed30e76e1fb8
  | 9, 0 => 0xf92dd199f61649e1ee12c54deab44034e5f2c308d43a869fba47a138b749d50ab40748eea0e187958f8b65ae77cbd18262a89ff75d017f514e31041e481af57146d95771448b58423e51fe3b3ddfa6723ba45360358f846f196926bf0efe0b3a
  | 10, 0 => 0x69904ec9
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x22222200eeeeeeccf0f0f0f0fcfcfcfc33333333ffffffffcccccccc33333333ff00ff00ff00ff00f0f0f0f0f0f0f0f0ddddddff11111133aaaaaa00aaaaaa00
  | 0, 1 => 0x3333333333333333ffffffff000000009999993399999933ff03ff03ff03ff03cccccccc0000000033333333ccccccccccccccccccccccccaaaaaa00555555ff
  | 0, 2 => 0xaaaaaaaa555555550f0f0f0f0f0f0f0fccccccccffffffff00000000ccccccccffffffffccccccccfafafaf0fafafaf0ffffffff33333333f0f0f0f030303030
  | 0, 3 => 0xaaaaaaaaaaaaaaaaf8f8f8f0f8f8f8f000000000ffffffff3333330033333300555555ff555555fffafafaf0f0f0f0f0ffaaffaaffaaffaaffff0000ffff0000
  | 0, 4 => 0xff88ff88ff88ff88eeeeeecceeeeeecccccccc00cccccccc00000033ffffffff1111113311111133cccccc33cccccc335555555555555555ffffff00ffffff00
  | 0, 5 => 0xfff0fff0fff0fff003030303030303038888880088888800ffffffee000000009999999999999999aaffaa55aaffaa5500550055005500550505050f0505050f
  | 0, 6 => 0x22222222aaaaaaaaff00ff00ffaaffaaffffffff22222200ffffffff33333300505050f0505050f0eeeeeeeecccccccc444444cc444444cc00ff00ff00ff00ff
  | 0, 7 => 0x505050f0f0f0f0feeeeeecc00000000000000ffffffff00fffffffff0f0f0f0fafafaf000000000fefefefe00000000ff33ff33ff33ff33ccffccff00330033
  | 0, 8 => 0xccccccff00000000fff0fff0fffcfffcfffffffffcfcfcfcaaaaaa000000000000000000555555ffffffffcc00000000eeeeeeccaaaaaa008888880000000000
  | 0, 9 => 0xf2f2f2f0f2f2f2f0f3f3f3f3f3f3f3f3cfcfcfcf0303030311111133fffffffffff0fff0000f000f6666666666666666cccccc00cccccc0088888888cccccccc
  | 0, 10 => 0xffffffffeeeeeecc00000000eeeeeeee000000003333333399999999555555553333333300000000fefefefc00000000eeeeeeee00000000eeeeee00aaaaaa00
  | 0, 11 => 0xffffffff11111111bbbbbb33bbbbbb33ffeeffee00000000f8f8f8f0f0f0f0f0fcfcfcfcfcfcfcfcffffffccccccccccffaaffaaff00ff00cccccccc00330033
  | 0, 12 => 0xaaaaaa00ff22ff22ff22ff2200000000ffffffcceeeeeecccccccccc0f0f0f0f03030303fcfcfcfc000000002222220022222200f3f0f3f0fffcfffc
  | 0, 13 => 0xf0f0f0f0fffcfffc55555555aaaaaaaaffffffffaaaaaa00888888888888888803030303ffffffffffffff00000000ff88888800ccccccccaaaaaa00ffffffff
  | 0, 14 => 0xffffffff03030303aaaaaa00aaaaaa880055005500ff00ffffff1111ffff1111fefefefcfefefefcaaa5aaa5aaa5aaa5333333cc333333ccddddddddcccccccc
  | 0, 15 => 0xffffffff000000332222222222222222ffffffff11111133ffff0000ffff5555cccccccceeeeeecc11111111ffffffffccccccffccccccccffffffff22222222
  | 1, 0 => 0xfffffffffafafaf0ff0cff0cff0cff0c000f000f000f000fffffffffffaaffaaffaaffaa00000000c8c8c8c0c8c8c8c00707070f0707070ff0f0f0f0fafafaf0
  | 1, 1 => 0xaaaaaa55aaaaaa55555555aa555555aaff88ff88ff00ff0000000000fcfcfcfcdddddddd1111111133333333ffccffcc550055aa550055aaddddddffcccccccc
  | 1, 2 => 0x7700770077007700000000eeeeeeccfca8fca8fca8fca8cccccccc03030303ffeeffeeffeeffeecc88cc88cc88cc88ccc3ccc3ccc3ccc3fffffffc00000000
  | 1, 3 => 0xccc0ccc0ccc0ccc00003000300030003ffffff0000000000fafafafafafafafafe00fe00fe00fe00aaaaaaaa000000000000000055555555eeeeee00eeeeee00
  | 1, 4 => 0xffffffff33223322eeeeeeeeeeeeeeeeffffff55ffffff55aaaaaaa0aaaaaaa0000000ff000000ffffffffff00330033ffff5555ffff5555aaaaaa88aaaaaa88
  | 1, 5 => 0xaaaaaaaaaaaaaa00ffffffffaaaaaaaa5555550055555500ff0aff0aff0aff0affffffff55505550ffff0055ffff0055fffffffcfffffffcff00ffaaff00ffaa
  | 1, 6 => 0xaaaaaaaaffff5550ffff5550ffffffff88888800ffff0000ffffcccc050505ff050505ffaaaaaa00ffffff0000000000fffcfffcaaaaaaffaaaaaaff
  | 1, 7 => 0xfff0fff00000000000000000000f000fddddddddddccddccffff0000ffffffccaaaaaaffaaaaaaaacccccc88cccccc88ffccffcc00000000aaaaaaaaffffffff
  | 1, 8 => 0xffff4444ffff444433003300ffccffccffffff44ffffff44ffffff00aaaaaa003333333333003300aaaaaaaa22222222ffffffccffffffccaa88aa88aa88aa88
  | 1, 9 => 0xffffffffffffffffaaffffffaaffffff00eeeeee00ffaaffaaff88ff88ffffff00ffffffccff00ffccff00ffccffff0000ffff0055ffff0000fffffcfc
  | 1, 10 => 0xdddddddddddddddd5555555544444444aaaaaa22aaaaaa2255555555fffffffffff0fff0ff30ff30ffffffffffffff00ffffff00333333003333333330303030
  | 1, 11 => 0xfff3fff3fff3fff33330333033303330000000fa000000faffff0505ffff050500000000ffccffccffff0000fffffff0ff00ff00ffccffcc555555ff00000000
  | 1, 12 => 0xaaaaaaaaaaaaaa88ffff4444ffff0000aaaaaaeeaaaaaaee000000aa000000aaaaa2aaa2aaa2aaa2cccccccceeeeeeeefffffffafffffffaffff5555ffff0000
  | 1, 13 => 0xffffff55ffff0000fffffff0fffffff000000000ddddddddccccccffccccccffffffffff000000ffffffffff33303330ffffcc44ffffcc44ffccffcc33003300
  | 1, 14 => 0xaaaeaaaeaaaeaaaefafafa00fafafa00fffcfffcfffcfffcffff0005ffff0005ffffffaa000000003232323232323232ffffffff555555555555555550505050
  | 1, 15 => 0xfffafffafffafffaff05ff05ff05ff05dddcdddcdddcdddcffffff00f0f0f000fffffffffff0fff0aaa0aaa0aaa0aaa0fffefffe0000000022222222eeeeeeee
  | 2, 0 => 0xdddddddd00000000eeeceeec00000000ff00ffffff00ff00ffffffff00110011eeeeeeaaeeeeeeaafffcfffc000000000005000500050005ffffffff00030003
  | 2, 1 => 0xfafafafa00000000eeeeeeeeaaaaaaaaffffffccffffff00cccccc000000000044444444444444445555554455555544bbbbbbbbbbbbbbbbbbbbbb00bbbbbb00
  | 2, 2 => 0x55555555555555ffffffffeeffffffee00000000ffeeffeef0f0f0f000300030cccccccc88888800ffffff33ffffff33ffccffccffccffccffff5555ffff4444
  | 2, 3 => 0xffffff00ffff3330ffff333000030003ffffffff7777777777777777ffffff00fffffffff3f3f300f3f3f300f0f0f0f0ffffffffaaaaaaaaaaaaaaa0
  | 2, 4 => 0xcccccccc88888888fff0fff033303330ffffffffffccffcc8888888800000000fffffffffffcfffc00000000000000ffff0fff0fff00ff00ffffff00cccccc00
  | 2, 5 => 0xff555555fffcfcfcf0fcfcfcf0ffffffaaaaaaaaaafffcfffcfff0fff0003300330033003330303030fcfcfcfc11111111555555555454545454545454
  | 2, 6 => 0xccccccccc0c0c0c0ffffff00ffffff55ffffff00fafafa00dddddddddcdcdcdc3333333322222222fffffffffafafafa00000000fefefefeaaaaaa00aaaaaaaa
  | 2, 7 => 0xfefefefefefefefeffff0000ffff1111ffff0101ffff0101ffff5555ffff550005050505050505051111111111111111fffffffffffffff0ffff0000ffff0505
  | 2, 8 => 0xffffffffffffffaaffaaff88ffaaff883322332233223322ffffffaaffffff00ffff000cffff000caaaaaaafaaaaaaafc8c8c8c8c8c8c8c85555555500000000
  | 2, 9 => 0xfffffff0f0f0f0f0ffff5454ffff5454aaaaaabbaaaaaabbccc0ccc0000000000000000000330033aaaaaa88aaaaaa00ffffffff32323232000000cc000000cc
  | 2, 10 => 0xc000c000c000ca8a8a8a8a8a8a8a8ffff5555aaaa0000f0f3f0f3f0f3f0f300fe00fe00fe00fef5f5f5f5f5f5f5f55550555055505550ff01ff01ff01ff01
  | 2, 11 => 0x3030303ffffffff01010101ffffff05ffffff055555555555555500eeeceeeceeeceeeceeeeeeeeeecceecc5555555f5555555f00000000fff0fff0
  | 2, 12 => 0xffffffffcccccc00ffaaffaaffa0ffa0eeee4444eeee4444fcfcfcfcf0f0f0f0ccccccccfffcfffcf8f8f8f8f8f8f8f8ffff0011ffff0011ffaa5500ffaa5500
  | 2, 13 => 0xfefefe00fefefe00ffa8ffa8ffa8ffa8ffffff55ffffff00ffff1111ffff55550000003300000033000000ff00000000fffcfffccccccccceeeeeeee22222222
  | 2, 14 => 0x22222222ffffffffaaaaaaaaaaaaaaffffffffffeeeeeeee000000ff000000aaffffffff88888888fff0fff0fffffffff0f0f0fff0f0f0ffffaaffaaffaaff00
  | 2, 15 => 0xee000000eedddddddd555555554444444400000000ccccccc0ccccccc0fcfcfc00fcfcfc00ffff5544ffff554488888888aaaaaaaa0000aaaa0000ffff
  | 3, 0 => 0x5500000055ffffff88ffffff8800330033ffffffff7777777733333333aaaaaaaaeeeeeeee333333ff333333ff111111ff111111ffffff5555ffff5050
  | 3, 1 => 0xffffff11ffffff110000bbbb0000bbbbffeeffeeffccffcc5544554455445544fcfcfcfc303030300000000f0000000ffff5fff5fff5fff55555555555005500
  | 3, 2 => 0xffffffffffffffccaaaaaaa8aaaaaaa8cccccccccccccc00000000000f0f0f0ffffffff0000000005555555055555550fafafafaf0f0f0f05555557755555577
  | 3, 3 => 0xccccccccccffccffaaaaaaaaaa00aa00f0f0f0f0f5f5f5f5f5f5f5f500000000f2f2f2f2f2f2f2f2070707070707070701010101010101012222222233333333
  | 3, 4 => 0xf4f4f4f4f4f4f4f4bbbbbbbbaaaaaaaacccccccccc00cc00ffffffffccc0ccc0ff00ff00ffffffffffffffffff00ff00ffccffccff00ff00fcfcfcfcfc00fc00
  | 3, 5 => 0xaa00aa00aaaaaaaaff55ff55ff55ff55fffcfffcff00ff00aabbaabbaabbaabbf5f5f5f5f0f0f0f0ffffffff05050505ababababababababffffffffffeeffee
  | 3, 6 => 0x5050505aaaaaaaaaaa0aaa0cccc4444cccc4444a2a2a2a2a2a2a2a2c4c4c4c4c4c4c4c40000000000ff00fffcfcfcfcf8f8f8f8000f000f00000000
  | 3, 7 => 0xffffffffaaa0aaa0fafafafafa00fa00aaaaaaaaa0a0a0a0fefefefefcfcfcfceeeeeeeeee00ee00fffffffffffafffaffffffff44444444ff11ff11ff11ff11
  | 3, 8 => 0xf3f3f3f3f0f0f0f0ffccffccaa88aa88ff55ff5500000000fefefefefafafafa00000000ffaaffaafcfcfcfcfcf0fcf0ccccccccddddddddeeeaeeeaeeeaeeea
  | 3, 9 => 0xfffafffaaaaaaaaafffafffa00000000fffefffefffefffef0f0f0f0fafafafaaa88aa88aa00aa00fff8fff8fff8fff8f1f1f1f1f1f1f1f1eeeeeeeeeeaaeeaa
  | 3, 10 => 0xaaaaaaaaaaffaaffaaaaaaaa88888888ccc8ccc8ccc8ccc800000000fafafafaffeeffeeff00ff00ff55ff55ff00ff00000a000a000a000a0000000011111111
  | 3, 11 => 0xfafafafafaf0faf0ffffffff00550055fffafffafff0fff0ccddccddccddccdd0033003300ff00fffcfcfcfca8a8a8a8fffafffaff00ff00aaa8aaa8aaa8aaa8
  | 3, 12 => 0xffffffffaa88aa88cccccccc44444444ff33ff33ff00ff00fafafafaf8f8f8f8aa22aa22aa22aa22fac8fac8fac8fac8eeeeeeeeececececfefefefeaaaaaaaa
  | 3, 13 => 0xffc8ffc8ffc8ffc80000000000550055a0a0a0a0aaaaaaaaffeeffeeffaaffaaf0f5f0f5f0f5f0f5cdcdcdcdcdcdcdcdf0f0f0f0f0fff0ffffffffffff88ff88
  | 3, 14 => 0xeeeeeeeeeaeaeaeacc44cc44cc44cc44ffeeffeeaaaaaaaafcf8fcf8fcf8fcf8fffffffff8f8f8f8ffff555500000000ff44ff44ff44ff44ffccffccffc0ffc0
  | 3, 15 => 0xffccffccff88ff88ccccccccccc0ccc00011001100110011faf8faf8faf8faf8ff00ff00ff55ff55ffffffffa8a8a8a8fffffffffefefefe
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x1818160040700c040d4060081600401808000a401808120840180800074018180005401808080040180802004
  | 5, 0, 0 => 0x700c04220fa860060210829440030107c14a0e01848360f50187812000ea84406020007141c190106c1ea03090240005501848160007a80c34090580143202048000aa190102c000f50c00c12170b280c041500051426030902c00a1101840000f5
  | 5, 0, 1 => 0x1600c0409002864120b0005941c18018ac2ca0e01024542950880c12000b28383209000a142203090001ea0e13808000f5018484c0b00284432020003d432021302c00a0e018084a0050700c200007a80c04090009141c030486c2ca030102c00235
  | 5, 0, 2 => 0xc0e404380fa86006060f8dd406020001428a3601024001d51a80c040007a8d0060204801406020486c3aa030482c3633501808640b00280c040b0d8c5430020485c60a0e0c824361650c018161f1828605e0c0587d40602058005ca0301098162d5
  | 5, 0, 3 => 0x880c040b00283804090d8a5406020491086a4201808121b501808000507a80c04410490141c03048007ea03010f8121b501024160014a860060215875406020486c28a03010243e3d50980c040002a8f0063b048014063a0102400a0e1382400165
  | 5, 0, 4 => 0x1808120026286096030487d41c18019282ca0301124001450180800480ea80c120b000cd406022382400a030102c003150c118060b0fa914060205801406120486c3aa0e0c008563050181812000ea83832120003d432020486c3aa181780c12175
  | 5, 0, 5 => 0x700c042d11a80c040b001554300301024a8a11018080053501948040900284c060b000594400c0102c3ea0e018001e28501808a2090da80c0c0900051432022802416a0e0193c000f51380812000ea86006040f85943003271343ea030109800055
  | 5, 0, 6 => 0x1878120b0028380409150014b4030102c00a1801808a22b50700c360f0b2838b2020003d41c020480052a1801808b01f52b80c040b002838302f018ad484030102400a03048000a1650182c000f0b280c043e048014060204800aca030102400145
  | 5, 0, 7 => 0x1808a209002864043e0480144003010242ea0329048120050c80812000a28600606058854be180180856a2001818161f50880c000f0b28383002250c140602000b428a030102cbc0052e864040900280c4c0b000594065c0482c00a032d808161b5
  | 5, 0, 8 => 0x2f80c040900280cc4020486d41c0301178c2a1909024001d51a00c040007a80c041b0787541c120480052a0e01868000f52100c24090028600c1f028c141c190114012a03090f81200521064040900280c240900051430033002c3ea18010103e305
  | 5, 0, 9 => 0x182400280ea80c2451048014302f018103ea19011441200501808006c0a280c0409001ad406020482c36a0e0c0bc064a53500c04090fa80c04003487540602049a0cea0e33008000f501808120032a80c046405801430030587cc6a0e2c82400165
  | 5, 0, 10 => 0xc96c040b00280c04410491143003010242ea1901024161b50700c363307a80c042500075422030102436a1801024dc3050182436160ea964040900075430030102c56a182300c3e05507064000f0b29b406022203d4220301000c2a0e1000c042b5
  | 5, 0, 11 => 0xc808000f0ea8383003049c941c030107ce2a0e010001e29513808120b00290806020003d406021f0001ea0e01024541f501808000f0a284406022480141c0c0102400a0e01808e00050c00cde0b0fa80cb61205801406120482c36a0e0c808122a5
  | 5, 0, 12 => 0x700c003307a80c04093b07541c180180856a0e01024007550880c200900284406020480141c200180894a0e3a00c042b50700c4c2d0b280cc41204801406120003c3aa181780c126e5019cc040b0029b4060922059432620102400a030d024001d5
  | 5, 0, 13 => 0x18f812000b280c12000b0514fa030102400a7c018081217501808f6000ea80c0409001e9430033007c0aa0e018181200501808a20007a83806023c8014f003010001ea1801818420551000c0c1f02a86006020208544003010103ea770180812005
  | 5, 0, 14 => 0x182436330ea844061204801426030102c36a03010985a1d5088640409002860061f0298d43209000583aa0e048002c2950880c04003f28440602000b5406730902c00a4201824001650c0083e0a18280c04093b05141c030802400a0e0180800485
  | 5, 0, 15 => 0xc218161f42a8605e030f8294400301024dca844180812005018084c3e16a80ca2090005941c032da0800a0e01878000f50700c120040a80d0009000754fe030102400a032d8080005501808121b02a864240905801406020586c1ea032700816005
  | 5, 1, 0 => 0x700c040947283806090d8a151a020482c00a030482c0028501988040007a84406020d83d406020580028a1101808006c50180812004628600602459b1430030107d14a0204800521d5018084c0b0da838320204a2541c030122036a87018ec12005
  | 5, 1, 1 => 0x700c040034a8380602440014302f4302c3ea0e4a808120050c00c04940fa83926024900141c030106c1ea0e0c00d221f54800c040900280c04090001540602058001ea030482c361652c808120b00280c12001987541c03010251ea18018082e0f5
  | 5, 1, 2 => 0x4406020003d41c02048012ea03010240096509864040b00280c000f0b075406021302c00a0e019cd04005
  | 6, 0, 0 => 0x9a8406020588584003048842c1d60700c040924a8181c1801a7c3e9e60727406020003d8401901144121f61000c041f3605181c190107c000f60700d38120480190e0e0184812006070613602048858300301024426b60c00c161f0785983003012681e9960700d30090f85984003010243e6b6
  | 6, 0, 1 => 0x5386006020f83d81c18018094c2b6070804e02048018304e0102c3e3060700c241f0003d8000e018240028501808121f0d87594a0301024161f601808121f5185181c2001878121f63b8605e030487d8260e01808000f60888006020488581c030102548a365106006020587d83003011b042146
  | 6, 0, 2 => 0x57080b20204a6988403010243ea363c0605e030f83d942030102c420f60700c1200360598001801808126e50c16c041f028c181c18531b02c3061000c040905ab581c1817ab0121f65586006020488580602048005a1d6072a806020f83d9422f01824421d6072a406020480181c2054008121f6
  | 6, 0, 3 => 0x98605e03058859682f018243e1460708006095005981c03048002c1d60c0bc06510f83d81c020487c52a360700c04090facd806020487d641d6088600421078c195c2001809340f60c0bc06090fac58401901024162165080c04091081583003011343e2e60700c12b00b28d81c9d0180812af6
  | 6, 0, 4 => 0x72f006020487d81c030102576a3601808120b0028d81c0301025740060c2e4061f0785981c741780c121f6071d00602531b1840030102570b76571f0060204a69832020487d461d60000c120b0005941cb61780c122160c26c04090587d8220e01808120065a8380602048018302f018243e7a6
  | 6, 0, 5 => 0xc0bc060b1083d81c190102416006070605e030f92188a0e01808120061016404090f87581c9d01848121f66090806022487d830030129816c060700c04090014d8000e018243616507294060204ab58000e2c808120050c2fc06090faf9830510487c2c3060706006025e87d81c200c87c1e166
  | 6, 0, 6 => 0x6400c04090fa3195c0301024001d60731c06021083d822180187c1e1660c00c040b0fb1981cc501808122160731006090f859830030107cfc1460700c129a0005982218018083ec360700c0409000c58300301134161f6070608c030487d95c1801809840f60700c04090da8d8302f0182442056
  | 6, 0, 7 => 0xc02416210b0c18060228024161f607060062107a1581ccd01808121f63a00c04510487d822181780c3e7e63e00c04090f87584003010943e1d60708198020487d81c03010001e1c636880060204a6981c0309024160060732c06020487d81c0301298120060708194020487d81cc901808121f6
  | 6, 0, 8 => 0x570605e0304b51826180182c3e8560700c04260003d840192d808161f650808121f18075822186980c3e0f66900c040900075822d1018083e0f60c188041f078c1830020587c6014608860041f360c182218018083ed060700c04090033d830020487c608c60733806090005981c0301298d8a36
  | 6, 0, 9 => 0x1808a2090fa8d81c03010243edd601808120b0006d81cdc018083e0f60700c04150480181c7c010243e306070804e020488583003378243edb60180930090f8759b42f018243e1d60c36406020587d81c030102436d860706006026bb59830030107c0a2e60708006026a83d822a101808420f6
  | 6, 0, 10 => 0x708006025203d80602208241600607064121f000598be7401808121f60c00c121f02a1583003013883e14607060060238085830030587c1e8560c00c129a0b26581c2001808e01f60c0bc064e0587d81ce101808120064203832020480181ce001808420f607061be030fb79878030102416006
  | 6, 0, 11 => 0x2f86006020487d8060204800d81d60739806020488581c0301025caa360700c04095c0018780e01808121b60700c04095839183003010841e1460c0094c6c180758302f0196c3e0560983806090005981c181780dc60f61000c041f078518222001808921f60708018020487d81c9d0182400166
  | 6, 0, 12 => 0x2108006020f83d81c201b008121f6073a4060204885806020482c42a366080c0409058018262001808160060c3a006020487d830020487c0a30601848040905801830020587c1e306072a806090f85981c030102400556088605e031083d8302f0182c3e9e60180812b05187581c200180812e76
  | 6, 0, 13 => 0xc00d4c51360598000e0c808000f50c00c041f07bb5806020482c000560700c12000785995c2001825341660700c04ec0480181c200107c1e296758380602048018402701024161f65080c120b108598400301025401d60196cc402048019d418018083e0f657310060204a69830030107c6e146
  | 6, 0, 14 => 0x706404a6048018000e01848000f51000c0409000158000301024361d51000c040b0003d81c030f83c2ca3610064c4020487d81c186980c3e0f607080060204ab58ae0e018081200610064041f0787581cee0c808120060730406020486d81cd1018083e0f60700c24020486d8000e0186812005
  | 6, 0, 15 => 0x700c04093400181c200c848120060708006020d83d81c2001848122166927406020480181c0309298120066200c04090f8758060204a68001d65a00c040910875830f5018083e056073b806120480181cf401808121f6073cc06020480182218018083ef2678860060204bc181cef0180812216
  | 6, 1, 0 => 0x88605e030f9b1830030107cd85661000c040905abd81c1801a71f40f6071680602048018221801808122160c0bc06090fa31830f91780c121f60c00c04090fbe181c030102400a360888006020487d81c18018094c4a60706006097ba1581c197b008121f6070640409000a5826a101808161f6
  | 6, 1, 1 => 0x700c24f60487d81c1817bf8121f6508bc06090f87581c1801809fa2160c00c04380587d81cfc01808120060196c04090580181c20010243e756088600610048858302f019883e0f67d8617e030488599c0301024001d60888006100487d822180187c1e8560731c0609108598302f0182c3e146
  | 6, 1, 2 => 0x3683806020003d81c1801825f50165080c04090f8158301f07858601d60180812000e85181c030102492a465080c040b0f83d8065b0102c3ea368006006020487d878030102400446018087c090f8018ee1801808122160c00c04090ba658ee2001808121f60c3fc06097d075806020487c00146
  | 6, 1, 3 => 0x3c08006020f83d81c020487c002961000c24090587d81c187a80d3e2160700c04092f00181cc101808920060700c04500487d81c034e008000f60700c050304801822180807c1e3062100c04090f80181c031302400166071f05e030487d822180107c1e3060700cb6020486d831021780c12216
  | 6, 1, 4 => 0x70820a020487d81c2001818121f61000c04510f83d93a0301024001d68206006020487d830020a87c601460c808121f0007581ca901808921f60708006023c87d884200180812a061000c04260580180018018083e0a5072a004090fa8d81c030102400d863c06006021083d82218018243e636
  | 6, 1, 5 => 0x7080060204c2981c1801c24fc1660888006020003d81c03014203e0f6073800609108598300301024427a65a00c0409108518260301024001d61000c04090f9e98262001808162160c03006020587d81c180181812216098600602838858300301144420f60c0bc06a6360758302f01c18121f6
  | 6, 1, 6 => 0x10064050e0482d830032702c3e2e60731406020487d83003048842c14601808120b24801840030487c2c1460700c05090003d95403010243e1d68680c04098607d81cb4018243e1660c0bc06090f8158302f0182c3e0f6071d006020488581c0301299306c601848121f0007581c1801b5e16166
  | 6, 1, 7 => 0x700c041f07b9181d1001808122160c00c04096a265830f50182d3e1f60700c04410480181c1801840122160700e1e020480180602048001e1d61000c0409108158300204a686099607060060224085840030102c420f60c00c05071083d81c20018083e486070800609000a181c200c80812ad6
  | 6, 1, 8 => 0x383209000595a49d0180812216088600602109f981c032d8089200601808a2980487d80662010243ea3607080121f0b0a582220018083e7e6018083e0f5187581d1201808000f60c40806090fa158260e01808160060700c04092486d831110180842056001b406020491148420018243e166
  | 6, 1, 9 => 0x700c04640480181c030102c000f60706006090f98d942020482c423061000c120b0005981c03010262600607060201f078c18e80301024161f60706404090028d822200c808121f6073040602048018000e018084c2d508a8406020f83d81cca010243ea3610064121f0b0758be1801808420f6
  | 6, 1, 10 => 0x1808a2090f80181c20018243616607080b2020480198e0301024421d601c640409000758300253144d830607080060204c6195c200180812d4607080060204c5d81c030902400a360729406021083d81d1601808120060c00c04090fc559441801c50121f60700c040900015830030107cd8db6
  | 6, 1, 11 => 0x700c04090047d81d1e1780c3e0f6088605e030f83d830030107c1e5660c0bc06090fc758300327008162161000c9c020587d81cc10180892216070605e0304bdd9441801808122160c00c122142875822180180a382160746c060204801840030102416b060700e34020487d8000e0182436335
  | 6, 1, 12 => 0x2f86006020f9b181c1801a7c3e2e60888006021083d822180182c3e1663683806090005981c200180812af601808120b00085942030482c3e1663f88006020487d830032d808420561000cb6020f815830030f8141e1660706242090fa158060213024001d60748006020480181c2001a98d8166
  | 6, 1, 13 => 0x700c04099380181c030f8001e166088624c030487d8780e0c808120060c00c04d785875a4a18018083e0560700c0498048019c00301024421d601808120b004919b803010243e1d69186006020587d93a03010243f2260c0bc06150f85181c1801809af0960731c0409108c1822180487c2c306
  | 6, 1, 14 => 0xc008161f170c181c2001848121f607274060204a81830032d8083f2a60000c043e048015082041808121f60c00c0409924a581c1801809af2860731c06026bc2d830f51780c162166080c040b2487d8300328824421660700c0426058018000301024001451000ca2090f8598400301025481d6
  | 6, 1, 15 => 0x380409000a541cc10c80812006070642402048018300287026483060700c0409410018312c5f80c121f60731c06090f85981cdc010243e3060700c0409002658004201808120050700c040956a8d830390102c3f2b60883806020003d8302f01825349960c00d4c0b360598780e0184812006
  | 6, 2, 0 => 0x700c121f0b39184003010243e8c60c444060b108598001901024001d5074b406020480181c03010001e5360700c04002203d81c180135e163060c008640b0f8c1840020487c521d60706005093f0c1840030482c421660c44406020fb1981ce001024423060c00e0e091085981c190102442a36
  | 6, 2, 1 => 0x18243e1651875831021780c121f60c0081221180518300331008420f61000cc4020f83d830030102c421460700e5c02048018221801808d8216073040612048018300301024428c6073b806020003d806020482c3e1b61000c040b0f85182220018083e6c63b86006020487d81cb4010243e306
  | 6, 2, 2 => 0x7080061a048018302f01a98a26c60708032020003d81c2001808133060700c04a60003d81c03010243f2f60c00c041f02b1982203010243ea360000c24090007541c202c80812216070600602048ad8065b0102c3e006018084c3e04801806020482c002d6070803202870259422f0182416216
  | 6, 2, 3 => 0x86a7406020487d81c030482c001660708006120003d830f50182c3e856071f00602048858400301024361d6074d806020487d81ca101824428560c00c04090fac581d3501808121f60706006029a08582218018083f336990380602048018f018018083e0f61023404090587d83003010243f316
  | 6, 2, 4 => 0x9ca7406020487d81d3801808121f608860061f2985995c1801808121760c0e406020588581c1801a9a38166072d8060204885830034e025f41d60700c04099b80181cc401808120060700cb602000b5832020482c3ea360c00c041f07b6d81c037b0083e0f607294060910859830020f81460146
  | 6, 2, 5 => 0x74f406020487d830032d8089a1f60700c04090dab581d3c01808122160706006097d4ed830030487c2c14607064b60204801830030135c421460c00c161f0b1558400301298d81d60c36406020f815a1a030102416006000380609000cd41c200c80812af607060066c9d05981c7401808121f6
  | 6, 2, 6 => 0xc00c04091081581c032d8481200609860041f028c19202001808121f60c00c040b1083d84003010243e0560700c04980488581d05010243ea3601808120b86001840030102c3e0f63680c04090007581cc71780c122160c00c121f0b15981c03011e43ea361016404090587d8303a010243e306
  | 6, 2, 7 => 0x708126024907d830030107c0b2b65706006094d2159e2180180a800f60886006020f9f981c0301024010b63e00c04090587d81c18019bc121f60700c0409000a181c1817c84121f60700e7e020480195c03010241600601a7004090007581d3e01808121f60c44406020f81581c200180812b06
  | 6, 2, 8 => 0x50808120b0f8c19a40301024160060700c0409a0801a4a180182c3e1660c0bc060b0f8b9830e8018083e0f60c0083e05078c195c0e01808121b60198804090f8019420301024421460700c0409004ed82218018403e7e6018083e00078758be18018083e0f60000c04510480141c200c848121f6
  | 6, 2, 9 => 0xc018121f180759a40e01808121b60708006025683d81c190102492006070605e03849f983003010243e1766d00c04090f87581ce01780c122160180930090587d81c03090250400607080060204d098302f01c3813246073705e030487d83003010243f2a60729406020f83d822180102c3e306
  | 6, 2, 10 => 0x709c04090fa8d8302f01824421460c008a209108c181d4401808120066400c04090f875806020487dc81d60708032021083d88a180102c3e3060750c06090fa1581cb41780c121f60c2e406021083d9441801808121f60700c04090048981c181780daf0b6070812a020487d8302f018c8161f6
  | 6, 2, 11 => 0x1000c3e0f0b07581c03013b03f4860700c7602048018f0180180a127e600038060007859430025302cd83060c44406021c07d81c184d8083e0f60700c120022059a8e0e01808120061000c04260587d8302f1b0243e1d6070828c020487d82218018083f4560700ce6020480181c030902492006
  | 6, 2, 12 => 0x70605e660487d8221801808420f60731c04090f8c1830030102c3e9e60c00c04380fcad81c03010001ea360888006020f83d81c20010243e97607310060204885806020482d60a360988032020587d830031083c2c1d636880060204911830020f920601d6a486006020487d806020482c006c6
  | 6, 2, 13 => 0x3c06006090f8598da9d0180812006070800602130b5830f50182e981f60c00c040b0fd2d94a0301024421d60c00c04090ba69840030102416a06070803209000598400301024174a601808120b000758221801840420f60c00a0e09108c181c0353024001660888006100f83d8302f0187c0a146
  | 6, 2, 14 => 0xc00c121f0b36d81c03010255ea360753806020488581c0301024361d61006404090f815830f51780c161f610064040b0f83d81c032d808006c60700c04090052183003011b2741d60c00c04151085181c2001808134d60708006090f8a19a49d0180812af61e0617e030488584003010543e146
  | 6, 2, 15 => 0xc00c044d0487d806020482d340066927432020487d830060487c601460000cb6020580141c03010243eb2608860061f0798d81c200182436336098605e030f81583003030243e8c60700c045e0003d81c181083c2c306070811a020487d8000301024161b50c0bc063a0487d81c200c80812b06
  | 6, 3, 0 => 0x8860041f298c194203011441221609860161f0b0c181c180129a383061000c04094d2658000e01878120050738004090f8c181c180196d3e2160700c2409000a181c030102400ad60753c06020480182220018083e1c60c00c04090fb198060287024160066200c04090587d830030487d0a146
  | 6, 3, 1 => 0xc00ea8020587d830020487c601460c008161f1815581c18010243f53607060075204d4581c03090243ea360c0bc061f0283d99c03010241600607062a0020487d81c7401808420f60743406020480181c18011b2743060c00c04094d4a581c9d0180812a460706404094900181c18019c042166
  | 6, 3, 2 => 0xc00a1c094d0c184003010243e246018243e000b075830030122c121f62f86006090f85981c0301026180061e03806020003d830020487c605669c83806020480181c0301000360f6088605e030587d830ff0182416fa6788600609a0059830030587c2d2b6075540602048859422f01824161f6
  | 6, 3, 3 => 0x728406090fa158310201808122160730432022487d81c2001a7012a4607060064e0fb798305b0102c423065703806020480181d12018083e1c60c0243e050b0c181c1801840420f60733806020486d8ee18018083e6c60c02c3e0f0b0c181c20018403e0f60880c04090f80180602048003a676
  | 6, 3, 4 => 0x700c24020003d97803010243e1d60c0bc06510488588a181780c161f61000c0409000518400301298a26c60729406090f8599431101808162160706006020f8ad81c030d00812006070600602159b1830030587d0b5760c00c04a605d5981c7c01808121f60708006021287d806020482c00406
  | 6, 3, 5 => 0x980c04090580181ca1018841e16601808120022075830b901824421660c00c04d70f8518302f01a98166c678860060204ae19a40e01808120060888032020f83d93a0301024160060700c042107a8d81cc101808000f60c808120b0f80181c20018255a1660700ce6120480184003010f812006
  | 6, 3, 6 => 0xc11806090f87581cc71780c121f607080060204d6581d431780c121f601848120b0f8019dc0301024001d60c00e32090fd6180003310081200507060061f0798d81c200c824421660c0bc061f240758842001808120060700c243b0480180003010001e1d5074f006020487d81c20138083e0f6
  | 6, 3, 7 => 0xc00c3e6c0b0518260e01808121b61006404090007581c038d0083e0f60006006060587d59603010243e1d6018094c090007581c1801a98d88560727406020486d826030102c3ea360c0bc0707048859540301024161f6070800409000a581c0301260121f60700c0498049b181c03010001e616
  | 6, 3, 8 => 0xaf06006020487d806020587c1ea360757406020487d81c2001808135c601bd804090f87581c20018084c6c61000c24090007594203010243e1460006006020485d4302f01d6c161f636838060204911806020482c000f6088600609108598300301568161f60700c12000b28d82220018243e166
  | 6, 3, 9 => 0x7080060204d2981d6101808121f657060069a07859822180f83c2c3060c00ca2090fa15942032d8081621610064120b0f85981c20018095e0f607580060204885830030102c3f5f60c1880409108c181c0301024360f60c008420f1807581c030102560a360700c9c0204801806020487c0aa36
  | 6, 3, 10 => 0x70800609000cd81c181780cd93a6088605e030f94d8f018010243e30601d900409058018302f01d8c3e1d6070605e0353471830030102c422e6073805e030487d81c200180812a06018082a090007581c03b1008120061000c040b0f8b98303a4d808121f61608006020487d81c032d808000f6
  | 6, 3, 11 => 0x7082cc020487d84003010c8161f60003806020486d431110180a1d2460c00c04380487d81c200180a127e60c00c040b0fb6d98e0301024162160c0bc06090f85183002288243e3060700c05650488581c2001868121f6088624c030f83d8400301438132460c0bc060b0f95583003011c0421d6
  | 6, 3, 12 => 0x72d006020488594418018083e6c60c24c060205b0183003015a0121f60c0bc070e04a6981c20018483e0f60180812b8000758682001808121f60c00c043205885830030482c428560c0bc06090f95983046018243e1465703832020480181c2001809af0b60c00c04a636159ace0e0180812006
  | 6, 3, 13 => 0x690383202048018400301144120060c00c0451364e983002838243e306018084c09058019f6185f80c3e0f60700c12000d85984036010243e1d60747806020f83d95c0e01848120060700c050e0480181cc401808121f60c0bc065b058858400301024421466580c04090f8518260e0180892006
  | 6, 3, 14 => 0x706404980487d81c0301098121b6690380612048019b80301024161f60c00c042102851830df1780c161f60700c04490003d84003010255a1d61000c041f0285181c2033008121f6558605e03048858220301024000f62108006020488581c18430243e856070600470108c194a03010243e1d6
  | 6, 3, 15 => 0x700c04090005181c0301024016a61006404091087581c0301024014060c00c0c090fadd9420331008122162f86004090f8c19c00301024162160880c041f07a8d94203010841e1d60c00c040910bb5831691780c161f60c0bc060b0fd5d81d4e01808121f6788600409a00c1831021780c3e0f6
  | 6, 4, 0 => 0x1808126800075840031d008121f60c3d604034f87d9e2e001808134060700c0409005ad80003048002c1d5070804e090f8598309b010243e1d60c3d406020588581cc401808129a60700c043e04801840030102416a460700c12210b28d81cc101824001660c00c04d705c2d81ce001808e0216
  | 6, 4, 1 => 0x71d006020f83d8000e0c00c042b50c00cb60b0fa15830030107c90b760706404095828dad80301024161f62f8600602364e99420301144121f609860060210815830030102534996070624c030f83d8060204801461d60988006020f81581c42018081200600044060204801430031d00812216
  | 6, 4, 2 => 0xc5c806090fd618001901024160052f86006026b87d81c200c80812a060c0bc06620488581c03b8808120060c0bc062107875840020482c3e2960c00c3e0f0b05181c1901024001d607082e0020487d81ca1010841e3060700ede020487d81c20018001e16607082dc020487d81d6d0180812216
  | 6, 4, 3 => 0x888006020587d8f0181780c121f60000c240905801430020f9b0601460700c24092487d81c2001809600f601824161f0b28d83003010840a0f60c00c041f36231aea0e01808120060700c240900075830020487cd63061000c041f0283d81c03010243f746b983806020480194e1801808121f6
  | 6, 4, 4 => 0x716404090fa8d830030107ef21460700c040910de18300301024437760c0bc06510487d81c2001808137666927406020f83d81c030109892006088600409108c18000e0c808121b550c4406020587d81c20018255e166072840602380858221801808162165e00c04090fb6d8300910858601d6
  | 6, 4, 5 => 0x724c32020480184003011441221622860060205885830034e02416fa60700c04001083d8060253144120061000cb6020580188a2001808161f607284061f0785981ca5010243e2968d80c04090fc7d8000e01848121b50731032020487d8300303024421d61000c04090586d84003030243e1d6
  | 6, 4, 6 => 0xc00c044810875826030102c3e006070605e033808584003011243e1461000c041f240758780301024001d60180812000d87581c03b2008120061000c04a6059b181c2001878120060c0bc07070487d81c1941808120061000c04470487d8da9d01808121f657060049a078c1968030487c2c1d6
  | 6, 4, 7 => 0x788605e0304d0183003010543edb650ae4060204885840030141c122160700c04090007181cce01848120060886006090f85981c0301026f80060700ef602048018da0301024160060700e3202048018221801809ae2160c00cc4090fa1581d7a01808122160c00812b8182dd830030f83d0a1d6
  | 6, 4, 8 => 0x758006020487da9218018083e0f60700c1249000599820301024001d6076000602048858061201024001d60700c04090fdfd81c1817a18121f63683806020486d81c20b800812af60c00c057e04df581c0301144120062f8605e030487d831110180a0e2162f8600602531b18069c0102416006
  | 6, 4, 9 => 0x1009c04090f87594203048842c1d6070605e660f83d81c034e008121b60700c04095800181cff0c808120061e00c04094d001822186980c121f6000384e0204801406020487c00056750605e030f83d942032d808161f608b4406020487d8060204885461d601808161f0003d8260e01808002d6
  | 6, 4, 10 => 0x8d80c04090007584003010001e1d6072845e031083d8305d01808122160727406120480181cee01a70120060700c041f0d83d8300303024421463c060061f0785984003030243e1460983832020480181c200180812d5608a8406020488581c20018841e1660c00c121f3187581c9d0c80812006
  | 6, 4, 11 => 0x70800602364e983003011c20e2160888006020f94d9a403010243ecf609860060b10859968030487c2c1460c3d45e030f815826200182c3e1660708006025347181cf41780c121f61000cc4020480181c03010243f8160c00ca21f0785981c03010001e7e60983806120480181c03010005a0f6
  | 6, 4, 12 => 0xc00c040910851830030102706b76070605e0304b8d80602048003b1f60c00c040b1095584003010243e1460706404090003d81c030102540a360700c04090060995c200c808129a60c0bc06090f9ad840030102c3e556070613602531b1806020482c3ee46071d006090f859822180180842536
  | 6, 4, 13 => 0xc00cb60283885840030587c1e1660761806020480184003010255e1d60700c24090003d81c190107c1ea361000c050e04a69822181780c122160c00c040910959830030102443856070600602c208584003010f8121f61000c04090f95995c1801808126e60c0bc061f3605181ca1048842c306
  | 6, 4, 14 => 0xc0083e0f180518f80301025349961e274060204801830030107c1e8c60c444061f0285981c2001825601662108006020487d8065b01024001d60c00c12210285981c181780dfa2160700c04090061d840032d808162160706004700f8c181d6c01808121f60c00c162107859840030487c0a166
  | 6, 4, 15 => 0x70828c0204a81830030487cc6146570605e034d03d9420331008121f60734406020487d81cc10180892a060c26c04510487d942030107c1e1d607080b2020f83d9a49d018243e1665280c040905885822180187cfc1660c00c04090fbb5806021302c3e006800605e030487d9e2180180813886
  | 6, 5, 0 => 0x700cb6020580181c18c480c13516000383003011294302f0182570b76071f006020f83d9824201808120060700c12001085984003090243e1d60c3d406020587d81c0301024161b65703806020003d81c200180812bb60700c04090008da4a1801808162160c00c040b364e9822030107c000f6
  | 6, 5, 1 => 0x730406490f85981c0301024004360886006090fa1594418018243e16607284041f078c181c1901098120066903806020003d81c1801809af8c6075b406020487d8312c01826981f60700c121f000a181c2001808121b62d08006020587d83003c58083e0f657060129a0b0c181c0301024018a6
  | 6, 5, 2 => 0x728406023807d8318d01808161f60c3d4069f0f87580018018183e0551000cc402048858400301026601d61000c0421078758405d0c808121f6098380602001b181c03011243f6b60700c24260480181c03012603e0f6018081249000758001801808081f50706006025e885968020487c601d6
  | 6, 5, 3 => 0x3b86006020587d8f02001808121f60180812000eadd830039f808175661006404090f8518001301808160050706158090fa1581c180180a393a63e00c04091087581c200c80812a464383806020480182218080243e30608860062107859822200187c1e1660886004090f8c1806090587c00166
  | 6, 5, 4 => 0x50808122118075830030102442db60700dec020488581c03048005a1661000c12000b07581c20138094c6c60c00c0451048858e803010243e1d60700c04b007a8d8400301144121f60730406020fe0981c200184812a460700c04003603d81c0327008000f63b86004090f8c181c030487c36166
  | 6, 5, 5 => 0xc26cb6020587d8f0180107c1e3067700c04090580181c030102612006070605e033807d8000301024000550000c040b0003d41c0301024438e601808120b0011181c2001809400f60700cc4020480181c03010001e1d62108032020487d95c030102534a360888006020480181c0301026101f6
  | 6, 5, 6 => 0x7064121f0b28d806025302416006070600c090f8c18302f0187c1e1460c008a21f078c1942b901808121f61000c05070487d81c1817830121f60700c0409000b981c030f008120061000c04095807581c0301098122d60886006026b87d81d7a01808121f607080060204b9581c03093d812006
  | 6, 5, 7 => 0x18088e090fa8d81cc801808121f61a08006020f83d81d8f01808121f60706006020485d81cee01808121b607060060215ce98000e0c84812005070800602380858000e01808360f50c44406028387d8401901024160060c008121f3d0c1826180102c423065a008121f1805183003378243e1d6
  | 6, 5, 8 => 0xc00c040b10cad81c03010c8120060c0243e161805181c18178d8121f60731006020f83d9e22001808134061000c24090580181c03c8808120060c00c055b0587d822180187cd81660700c049a0003d81d1201808120060700c04090d8c581c2001808139060c00c05680f83d81c74010243e306
  | 6, 5, 9 => 0xc0081221028c183002058841e3061000c04090f99581c180107c9030608a8406020487da46181780c161f60764c0602048018060204800421d62f86006020488581c2001808139265080c121f0b07581c202c8243e1660708032020486d8be2001808121f601bd804090587d81c0301298121b6
  | 6, 5, 10 => 0xc00c05630f8759d603010243f6a607080060204e59822180107cfc30607061fe037d03d81c200c8094c6c60700c0409ca801830f55f80c161f6072845e030f83d81c20330083e0f6071f006090f85981c7401808d93a60700c04090065181cce01808000f60708006120486d95c0e0182400166
  | 6, 5, 11 => 0xc26cc4020487d81c194e008120060c00d4c6c0b07581ca10487c2c3066903806090005980003010981600507060060210e6181c0301098921f6073b806f60487d8da0e0c808120060c00c04700588581c1801808d93a66080c04490f875830390182c3e166cb8380602048019682f018243e1d6
  | 6, 5, 12 => 0x5706004096a0c19cc0301024162160700c0409004e98001101808000f5788600602385018da0e0184812006088605e030487d83003010243e566
  | 7, 0, 0 => 0x9283830030107cd8e0ea788006020487dc1c18010241621183880060287024161f70706006020487d32e0e0c09c060204885c300301024169a10b83942034e008122170706006098487c2ce000c00cb602058858400301024161f4d380030030487c0a1660706006020487f34e001000cb6020587d81c1801808121fccb80030030587c1e166
  | 7, 0, 1 => 0x420383003010273ce0e1000c042604801c31115c80c041f3638383003ce808121f70728406020f8841ee1801809ae0910875c300353024161f0b3862220301438161f70c2e406020487c42e0e0c00f380204885c1c1801e6c04090fb83830020f83cfc3070c00c749c010243ee188880c040b0fa69c300301438120b10b8384003010243ead7
  | 7, 0, 2 => 0x706222030107e38e1307080060204885eea0e0c0bc06090fb8024a1801808161f6070601803010243ef75070600602531b1c1c18018243f9e0b3b38400301024161f72283830030107c1ef73070605e030487dc1d0d1000c04090fb861271101808161f70708006020487e38e0e10274060204885c1c200c80812920fb8384019010243e217
  | 7, 0, 3 => 0x700c04090f80146e18018243e210b075c780e0c00c042107bab8300331008121f707080060204c303ee0e0c00c04a60f83dc780e1000c041f07bab830030107c1e1d79c8384003010243ee1801808120b0f9f9c000e018243e000b3060065b0102c3e6c70706006320487c2ce0e0c54804090f8c1c1c180180b3e090fb83830030fa681e167
  | 7, 0, 4 => 0x706006020f83c52e0e1000c04091083dc1c180135c12211838605e03010243e1470c09c06020482c3ee0e0c00c04094d265c1c1801808129f10b838303601808121f75703830030102442e182d808121f18075c1c1801938121f1738383003011c043407070605e034e02442e110c00c04090f885c1c1801e8004090fb86006020482c43407
  | 7, 0, 5 => 0xd106006020487e48e180c80c041f07875c1c1801808121fc439e03003010243e0f7ba8600602288243efa20c00c040910875c1c180196c041f3f3838311101808420f778838302f018243ee18d080cb6020587dc1c181780c3e2107b83830f5018253e1f70c0bc06a6288243ee0e5500c04090f8a5d5c1801a7004094d38380602049243ea37
  | 7, 0, 6 => 0x6006021083c3ac001000cc4020487d8261801808120b10b80040030107c1e1d600039dc030102400c3c0c0bc06090f875c262001808120b0fbab81c180107c1e3077d838302f0182442e000003806020003d41c181780ec8090fbab830030107d340f70003806020480088c204e80c04090587dc1cc11000c041f07b860320331008121f7
  | 7, 0, 7 => 0x3806025302400c180180812b80faddc781801808161f07be901c181780c121f70706006090fce82ce0008860061f07859830032d80a1c0b0fb838305b0102c3e307070605e038c8243ee130c44406020587dc001801988040910b3b84003010243e1d70706346030102442e0e0c00c04a604e79de20e1000c040910b83830090f8842c307
  | 7, 0, 8 => 0x708006090f85946e0e0c00c0409d307dc1c18018083e0f6f383830032d8083f1c7072845e03010243efa20c00c04094d085c1c181780ca2090fb800f01801808121f65706006020482c3ee18018094c0910875c302f01a70120b0fbab81c2001808129a71000c04a60487c3ae000708032020480181c180180813a510b83942030102416217
  | 7, 0, 9 => 0xd40383003010243ee0e0c00f4e020487dc311101808121f02b8003003010243edb607060069c0487d0ae3c0c0bc06090fa69c311101808161f07b8001c037b008121f60706006020487ceae000c00c04510487d81c181c80c3e0f0b386006020482c420f70003840030902400c2001808120b0f83dc260e0c00c3e0f0b383830036b8243e167
  | 7, 0, 10 => 0x70605e0353025f4e0e0c00c041f07b0dc300301024161f1bb860065b310083e0f77d8605e030482c3ee0e0c00c9c0204885c1c180180813a90fb84c1c180107cd83070c4b05e030482c3ee3c0700c04090f801c221801808121f3f3838400327008121f74203830030487c2ce180196c04090fa31c000e0c008420f18303830039f80a821f7
  | 7, 0, 11 => 0xc00c04090f8b83ae18018082a0910875c1c1801d88040910b838302f0187c1e7e7000600602838243ec20018082a090f875c1c2001d8804090fb83830032d808420f70706004a60488460e0e1000cb6020f83dc1c181780c120b10bbc4300301024162170886006020487d84e188880c040b0fb01c302f5f80c121f0ebbec3003010243e1d7
  | 7, 0, 12 => 0x706006020f83da0e0e0c684060204885c311101d90040b0fbc8c1c1801808121f7000383003011c042c0e0c00c04090fccdc3111018082a1f0eb860076401024162170883830030487c2ce18010243e300eaddc1c181780c04a6363bec1c18018243e8571000ec8020482c3ee0009860040b0f8c181c18018083e6c95bea81c1801808121f7
  | 7, 0, 13 => 0x570384019010243ef670708006020487de4a0e0c00c041f07b838302f01d48121f73683840030102400e0078860060204d018001801808161f95b04c30032d808161f7570617203010243ee1801808121fcf075c1c03010243e2151b8398203010243e0070700c24020487c00e0e77080060204a91c1c180107cd80f183838304e0107c1e307
  | 7, 0, 14 => 0x7060065b016943ee000c008161f078c181c2001a700409003860060204ae0421d70706007ab0102442e0e0c18804090f8c1cf018018083e0f3f3880060204ae03e1d707060060204886fae0001808121f000759f61801808121f4d3800be1801808121f607060041f078c03aed207080060204abdc1ca1018243e210b38384027010243e6c7
  | 7, 0, 15 => 0xc0bc0602288243ee0e0c008121f170c1c1c180180a1c0910b83830030102c3e2e70708007520102442e3c0886006020f83dc1c200180a1c090fb860069c010243e1470c0bc065b0487c3ae0e0c00813090f8c1c1c187a8bc060910b80030020487c0a306073040602049243ee130708006022487dc31115c80c041f07b83982200180812a07
  | 7, 1, 0 => 0x706072020487e56e180196c04090f815da40e1006404090fbab8221801808121f7d103942030102442e180196c040b0f83dc1c1801808121fc63838300301027581f70706126030102442e1801298120b0f8c1c000e5280c04090fb03840030107c000f70706006a6049b02ceae0c00c121f0b075c30190180a1c0905b838302f01b5c12217
  | 7, 1, 1 => 0x706322020487c60eae070605e030f83dc302f018243efa0eb83830030482c3e8570886222030107c1ee0e0c0083e9a078c1c00185c80c040910b0384003011243e0f7070635c03010841ee110c00c04091083dc000e1000c040956b038308301808122170888006020487c1ee0e3e00c04090fa65c1c18d680c04090fb860076201024161f7
  | 7, 1, 2 => 0xc0bc06020482c42e0e0c00c040910851c3019018243e160eba115c1801808129a7070605e032d82c3ee0e1000c04090f851c1c2001808121fb5386004090f884601d70708006020487e80e0e0c444060910859c3003010243faf0eb838302f01a7c3e0f70003840190102442c0e0c00864090f8c1c1c18018243e1614b8001ca101808420f6
  | 7, 1, 3 => 0x708006020487ed6e000c00c041f3605180020018243e160eb061ea03010243e1d75703830090f85860e187a8bc06090587dc1ca101a7004090fb838065b010243e007000001c03048002caae0c00c121f4d059c3003010243f3a0eb8003003010243e6b60728406025302442e110c06406020487dc1cc11000c121f0b38384003010243eaf7
  | 7, 1, 4 => 0xc00c04d70487c3ae0e0c00f62020487dc1c1801808122142b88006020487d461d70700c04090fa8e90e0e2108006020487dc00110c00c040910b03830030487d0bb070c00ea4020482c42fa278860060204885c000e01808120051b000222001808121f60c00c7402530243ee000c00c12210b07581c18010243e30ca38384003010243ee47
  | 7, 1, 5 => 0x706072030102442e0e0c00c041f07bc9c1c18018083fb407b8384003b8808121f709838302f0187cd8e0e1006404090f875c000e0c0bc062107b6895c1801808129a707060060204ecc42e0e0c68c04090fec9c1c187a80c121f42b83830ff01808122171e06006020487d6ee0e1006404090f9b1c309301808120b0fbcc8300387808121f7
  | 7, 1, 6 => 0xb983830030102442e0e0c5c85e030487dc00ae0c00c049a07b03830020487e74307b98384003010243ee0008860041f078c18311101824161f0b38383003010243f45707060060204885e0e18018243e6c0b075c1c180180812216b383830030107eac0f70708006020482c00e001006404090587d81ca10180813b510ba103003010243e1d7
  | 7, 1, 7 => 0x706004d70487c60e0e0c00c04090feddc1c181780c1221a8b8605e030487c3ab770004c302f0182c3ec000706012210b0c1aea0e0c00c040910b838300301388121f7ba8384003010243ee0e0c00d3802531b1c1c181780c121fdb3860060204b50421d70706006090f858aae0e52880060204885c1c187a80c040b0fb838302f01a9812217
  | 7, 1, 8 => 0x70605e03310243ee0e0c0bc061f07875d081801808121f4d3861fe0301024161f70708032020487d34e0e0180812490f801c1c2001a70040910b86006020482c3e85707060060210c2c1ee0e0c6e006020487dc1c181780c3e6c07b838302f019383e0f70983830020f83c60e000c00c04095c2dd95c18018094c094d384430032d8083e0f7
  | 7, 1, 9 => 0x2286006020487c3ae0e0c0bc06098487dde20e1000c04090fb86006025314412217070812619010243ee0e0c0243e6c0b0c1d5c0e01808121f51b800302f018243e0560708006020f8841ee20018094c510487dc00181780c161f07b28406020487c421d70c24d7203010243efb907060060204885c1c18960bc06090fb862051101808121f7
  | 7, 1, 10 => 0x3830030f83d0ac3c1000c04090f875c1c1801d90040910b8605e0353024161f7070800764010243ee840c20c06020487dc1c180487c2c300eb800780e01808120060728406020482c3ee0e1006506020487dc000e0180812000db4941c18018243e167070605e030487c5ce0e0c00c04d70fce9c1c034e3d804090fb860069c01144121f7
  | 7, 1, 11 => 0x70605e03c88243ee0e0c00c05bb0487dc1c181780c3e9a07b8384003010243e1c76903806020487d46e0e0c00e320204885c1c2001808137c0fb8384003bd808121f7070800719010243ee130c00c040b0f885f740e0c00c04090fb86222b9018243e16700060120b0f85860c3c0c00c040910875eea1801808120b0fb8441c18010243e307
  | 7, 1, 12 => 0xc4440602048843ae0e7727406020487dc1c1801808a20910b86222034e008161f707060073f0107cd8e0e0c00f78020487dc1c2001808a2090fb83830020487ca63070c0bc06090f8843ae1801808121f14875c30034e008120b10b83942020487c423071000d38020482c3ee0e0c0bc06320487dc1c1801a98121f42b83840030487c00167
  | 7, 1, 13 => 0x70800602130243ee1801808121f10815c000e1009c04090fb0001ca101824421660c00c040b0f8841ee18018243e160e851c1c180487d34161838384003049243e1676088006020487c3ae0e0c00c041fde83dc300301024161f60383831ae01824421670003806020488546c00073040602048018000e0184804090031141c18010243e307
  | 7, 1, 14 => 0x98384019010243efa20c00c04090f851c780e0c0081221183838409d0c808121f70706004a6049b060eae0c008121f18075c1c182c80c040910b8f03003010253421707080060204ac03ee0e0c3f806020487dc1c207f86404090fb838302f018243f9477886006020482c3ee0e0c064060287025c00000180812000ea8f04003010243e9a7
  | 7, 1, 15 => 0xc1740602530243efbf070605e030487dc302f018083e0f0eb83840030102416217000384003010001ec0e0c00c050704885c1cee1000d38090fb838400301024004470706007be010243ee0e0c00c04090faf9c1c1801808121f4f386204032d808121f7000383003011c03ed750706006029387dc1c18c48bc060910b8611a0301024161f7
  | 7, 2, 0 => 0x70605e030487e74e0e1000c04a604801c00110c0bc061f07b038300301298d93a70706006020fbe81ee130c00c121f0b075c1c181780c121fd838383003010841e7e70706222030102c42e0e0c00c04090fd2dc1c181780f80090fb80030030107c1e1460708006020f83cfcf1b1000c04090f875c1c03010243e6c51b839dc200180812007
  | 7, 2, 1 => 0x706006020f83d32e0e0c0082a090f8c1c00180102442300eb038300301438121f7070800752010243ee0e0c00c05c10487dc1c1801c243e0f0b383830ff1780c3e0f70000c04090587d46c18018094c090f851c4003010243e1d8fbab830020487d343070708032020487c1ee0e1000c04090fe09c1c181780c3e0f42b83806020487d461d7
  | 7, 2, 2 => 0x708006020487f0ee180181804090f875c1c2001bd804090fb8001c032d808120061e06004090587c60e0e0c00f36020f83dc00ae0c00c129a0b36881ca101808121f7076184003010243ef25d106006020587dc305901808120b0fb8617203010243ec0709838302f0187c1ee0007080060204abd81c181780dae090fb8600602530243e567
  | 7, 2, 3 => 0x706222030135c42e0e0c00d4c1f36059c1c1801808121fe1b83806020487d34a370c00c04510487e74e1307060121f0b0c1c000e5080c041f07b0f0409d01808121f70708006026b82442e0e0c00c051c1083dc1c18d700c041f07b860065b01024421d70706007c2010243ee0e0c26d38020487dc40032d808121f0eb86006090f83c2c1d7
  | 7, 2, 4 => 0x1e03942030102442e0e0c00c121f0b4adc000e1000c24090fb4943003010243e1d70886006020f8841ee0e5080c04a60487dc1c1801d5004090fb83831c501808122170c00f88020482c3ee0e0c008121f18155c30020487cd8300eb8016803010243e1d60c00c040b0f83cfce0e0c24c06024907dc1c1801824430b0b3838300204ae03e307
  | 7, 2, 5 => 0xc00ea4020482c3efa27886006020487dc1c180182c3e0f0b3e881c18018094c6c70733806020487d46e0e0c71806020487dc3003010243f790eb8383003270083e7e7609084003010243ee0e1000c121f10859c305b31008121f183ab81c1801808420f79903830030107c1ee11070605e030487dc1c1801808121f2b3ab81c20018083e0f7
  | 7, 2, 6 => 0xc00c04091087532e0e0c00c05c80487dc1c1801f1c041f07b800221801840121f60c00cb6020587c5ceae071f006020487dc00fb0c2fc06090fb038305b010244230757060070f010243ee1801024161f028c1c1c180196c040b10b83830090f83c2c3070706006020f83d6ee0e1000c04090fe29c00110c00c04090fb03840032d808161f7
  | 7, 2, 7 => 0xc00c04d70482c42e003b86006020487d81c18e50bc06090fb9141c181780c121f70c3d622030102c3eed20708006020f83dc1c03010243ea3b5383943110180812217070605e030487ca6e0e0c00d2a020487dc26ae0c00c040b0fb83830030487d0b5771000c04090f8003ae0e508bc06090f885c1c18018094c09ab38383003e4808121f7
  | 7, 2, 8 => 0x1e3c430030102442e1801808120b0ff2dc1ca51000c04090fb801420301024421d6070605e0353024d8eae0c0bc06090f875c30020487d34300eb83806020487d46e472f86006020487e74e200180812490f875c0018810bc06090fb4941c1801808161f70c6b80602048843ae000700c04092480181c180c80c042107b8394203010276a1f7
  | 7, 2, 9 => 0x1e030030107c1ec0e4e80c04090fa8dc1c1801cfc041f07bab830030102c3e0f7368384003010243ee1801a70041f07875c260e0c00c046c10b8001c187a80d3e1f6073b840030102442e130708006020f9b1c300303008121f0a3e88300301144121f7ba8383003010243ee000708006021083d8302f018253e1f0eb8f01c181780c12217
  | 7, 2, 10 => 0x1000c04090f8756ee0e0c00c041f07cedc00131000c040b0fb060b6020482c3e307000383003030243ec0e01dc404090fa8dc001801808a21f07b03830032d809ae21707060060204e0c3ee0e1000c04a604885c260e01808121f51b86006090587c42167070600602d307c1ee0e0c00c04090fa5dc26180c80c040b0fbab83003010243e057
  | 7, 2, 11 => 0x706006020f83f64e0e0c00c046c1083dc1c1801938042107b8001c200182400166570605e030487d34e110c00c041f079f9c1c20018083e6c07b8384003270083e0f700038e803010243ec0e0c0bc075b0487dc3003010243e1d463838300301568121f70c00c0409108756ee000c00c04090f9e9800130c00c040b10b0016803010243e146
  | 7, 2, 12 => 0x708006020480146e110c00c041f6103dc1c181780c2a090fb800302f01824421d60c06406020487c0ae000c00c121f0b051822181780c04090fb86032030102c3e0f70706004090fb5060e0e0c00c13270f859c000e50808122118306006020487c0a3775706222030102534fa20c00c040905885c30020487c601d0a386007cc010243e1d7
  | 7, 2, 13 => 0x70605ebf0182442e1801808121fab075c002001808121f02b0383003010243f5f70003830030107c90c001000c040b0f83d9f60e0c00c040910b8f0302f01824161f70706138020f83c60e0e0c00cc40204885c1c184680c04090fb8383003010841e1d7070800662010243ee0e1000c041f07875c1c03010243e0f51bab81c03010243e007
  | 7, 2, 14 => 0xc00c745b010243ee0e0c7345e030487dc1c2001808121f1738003111018083e0560706006020f83e66e187a80cb6020587dc1c1801808130910b8001c200180812b06000600602048840ac1107060061f07859ddc2001808120b0fb83942032d8081221707080060204c243ee186c80c04090f875c001801808162107b0600662010243e2e7
  | 7, 2, 15 => 0x70639e2f018243ee181780c121f36075c3003012983e6c0eb83831ce1780c121f70986004090f8c03ae0e0c0bc06095c07dc00d24e80c04090fb3481c03010243e0070004430030107cfcc3c0706006090fa15c300301298120b10b9e01c1801808121f71000c04a60482c3ee0e0c00c0409108b9c1c18018243e164cbe881c180187c1e167
  | 7, 3, 0 => 0x706006024d0841ee0e0c00c040910ca1c1c2001e4404090fb84c31a101808161f70731c06020488616e0e1000c041f4d03dc1c1801808121f6db83a242001808121f7070635c030487c2ce0e0c00c121f42f45c1c1801808121fe838384059010243e9a7070605e030487caae0e0c00c3e0f29859c300301024430b0eb862220301298161f7
  | 7, 3, 1 => 0x706006a60f83c2ce0ec988006020487dc1c18010243f5618383830930180812c071000c04090f8843ae5f0c00c04a60487dc1c181c80c041f3f38001c0301024002160706006021902442e1801808121f95875c302f0196cc4090fb8001ca1018243e1660983830030107cfce0e1000c04320487dc1c1801e44040910b83830028487c1e307
  | 7, 3, 2 => 0x733840030107c1eeae0708006090f859c1c18018094c097d38605ebf01824161f707063a4030102442efb0c00c04090587dc1c18c48bc06090fb838310f010243e3070c008121f078c03ae189600c04090587dc00ae0c00c04096a32b82218018083e0f7070605e032d82442e181780c120b0f815c00ae0c008129a1832b81cc401808121f7
  | 7, 3, 3 => 0x706006090f8596ee0e0c00c04090ff51c300301024161f1738634203010243e0570706004a60f9b060e18d080c040b0f83dc1c200180813950fb801441801808121f657060065b0102534e000c00c121f42875826180180a1c0b0fb838300301024439470c74c0602288243ee1307060040b0f8c1c1c2001808121fca3ab81c180182442167
  | 7, 3, 4 => 0x7883830030102680e0e0c37c5e030487dc1c1801808161f95b8f01c2001808120070706006020fb081ee0e0c00c0421a003dc1cc14e80c04090fb8383003e2008121f70c0bc06090fa683ae0e0180812b00fa8dc1c200180812000db800300327008161f6cb8384003010243ee000730406022487d81c1801024430b183e8830032d808161f7
  | 7, 3, 5 => 0x70604e030107c1ee000c00cb6020f81581c181780c13d50fb91430032d808161f70c36406020487c28e0e01808121f00075cbe0e0c00c04090fb8f03003010243e14707062d22f018243ee1801808120b0fe79da40e1000c121f0b386172034e008121f7070605e030487eaee110c06406020f83dc000e0c00d4c6c0b3038302f01825f4217
  | 7, 3, 6 => 0x706006020488674e000886006021083d81c2001808121f9d38002220018083e0f60c00c050e0487c0ae0e0c008121f028c1c300301438161f07b83830030135c130b70000c04090587c00c187a80cc4020487dc1c180102c3e0f183839b803010243f3b7070603203048842ce0e1000c04090fa81c305d8880c04090fb83840194e008121f7
  | 7, 3, 7 => 0x730440030102400eae0c00c120b0f859c1c2001809ae090fb8384003090081200757060060204a6932e188880c04090f851c1c18018243fd60b3838409d018083e0f707061ea2f0187cd8e181780c121f0ed61c000e1000c12210b303830f501808122170c0bc065b0482c3ee180196c04a60587dc3119010243e300eb838309b01298121f7
  | 7, 3, 8 => 0x7060065b0487d0ae000700c0409000b581c181780c121f6a3800400301024001d600039422f0182442c0e0c00c121f85859c1c184980c041f363838303901808420f70706222030135c3ee181780c121f0e851c311101808121fc2b84430034e008121f7098383003010841ee000700c04090f86d8260e1000c041f07b83840030102442a37
  | 7, 3, 9 => 0x706006090f85b64e181780c121f42875c1c1801824d8210b383830020487f7a3070708006090f9b02ce1801808121f7d075c780e5080c04090fba101c1801808122170c0bc06090587df4e0e0c0bc069c0f83dc1c18018083e0fa2b838300301027ae1f7072a44003010243ee000c3d45e030587d81c185c80c040910b8003003288243e166
  | 7, 3, 10 => 0xd10600662010243ee000706404090fa8d83003010243e1d4cb8383003048842c1d7d106006020f83c3ae1801808120b0fce9c1cce01808121f00383840030487c2c1d70c68c06020487d6ee0e0c00c04095c265c1c181780c121fec3861fe2f018243e1d70706222030f9b02ce180c80c120b0f859c30020482c3e21183838300304a483e167
  | 7, 3, 11 => 0x7080060204ae83ee1801024161f920c1c1ca18880c04090fb80030030482c4216607061fe030487df4e1801cfc74020487dc1c181780c121f80b839420301024430b70883830030102442f750986006020587de4a188880c040b0fb80040030482c3e1660c3d406020482c3ef3257060060204a69c26181780c121f0eb8441c2001808121f7
  | 7, 3, 12 => 0x788383003010841ee000c008121f180518001801988041f07b0635c03010243e1d7072a83203010243ee0e0c0bc07090f83dc1c18010264e1f1838383003ed008121f70006006020587c28c000886006020f9b181c18ec80c04090fb8003003010243e8c60c00c04d70482c3ee2001808120b0fa8dc00188880c161f0b33ec1c181780c3e0f7
  | 7, 3, 13 => 0x570383003010273ce770c00c04090f8b9c1c200196c04090039141c2001808121f7002b8302f0182534c0e0c00c04091094dc1c181780c121fab38f1e21801808121f70708006020487ca6e3c070600602531b1c1c18b300c04090fb8384003010243e4470028406020487c3ac0007080b2020487d8300301024161fedb914300331008121f7
  | 7, 3, 14 => 0xc00c04090fa6932e0e0c0bc06090ff45c1c180182534210b3e8830030107d340f7002b81c030102400c0e1000c121f4d059c30032d808121f0a3860066201298121f70883830020f83c60e0e0c44406020f94dc1c181780e1e090fb8605e030487c1e1d74206006020482c3ee18018094c1f07875c8a0e0c00c040910b838401901024161f7
  | 7, 3, 15 => 0x70605e035307cd8e0e0c00c04a604885c780e1000c040910b8606c03010243e1d70727406020487c00e0e1000c041f07871d5c180180812210ebcc83003010243e1d7070600602ee0243ee0e0c00cb6026b87dc000e3e00c04090fb038400301298126c70706004090f8c132e13070605e030587dd5c2001808121f0eb86006090587cd8167
  | 7, 4, 0 => 0x6908006020487c3ae000c00c04a636075831a101824161f0b38001ca1010243e306003481c030102400c187aae406020487dc1c183300c04090fb8384003010243ecf70733840030487c2ce0e0c0083e0f298c1c1c18018081221a8b800303901808161f6ba83830030107cd8e130700c04090f801c1c188880c04a6363838302f01824430b7
  | 7, 4, 1 => 0x5708006020487d34e0e01a7004090fa8dc000e0180930090fb0398220018081221707060060910d002ce18d180c040910875c1c1801d88041f07b838312c01808121f70c0640602048843aea101808120b0f885c1c18012983e0f183838302f018243e057070605e030587c1efde0706006020487dc1c18018243e7e0b383831dd1780c121f7
  | 7, 4, 2 => 0x706342030107c1ee188880c04510487dc1c20018082a090fb8383003ef808121f7000800602048843acae070600409108c1e640e0c008121f1838600602531443e6c79906006020487d34e000c00c04090f81583003b2008161f07b83942032d808121f72286006020482c3ee181780e32090f875c001801808161f07b03806020487c000f7
  | 7, 4, 3 => 0x73844003010243ee3c0c00c040905885c1c180180bc2090fba101c200c808121f70c00fc062010243ee0e0c44406020a87dc300301298120b0fb8f0400301024161f70708006020492400e1801cfc04090f875c1c18010243e305bb8622203010243edb70c00e1c090587c2ce0e0c024161f0b0c1c1c18018082a0910b8383027018243e167
  | 7, 4, 4 => 0x7080060204ae03ee0e0c0bc06090fef5c000e01808120036304c1c1801824421670983840030487c2ce0e0c00c04090fca1c1c187a8bc061f07b838316e01808121f70c00c04090fcec3ae000706004a6360c181c18018243f1c0b3838409d018243e1670706007e2010243ee0e0c0bc06021083dc78188880c040b0fb838300204cdc3e307
  | 7, 4, 5 => 0xc44406020f9b03ae0e0c00c040910955c1c180196c04a636384c302f01808161f70706126030107c1ee0e1000c04090f955c311101808120b10b8600602049b0421d70c3d6042f018243ee181780c120b0f885c4003010243e6c0eb8383003a9008420f707060060204ae042e000700c04095828d8300301024161f14b8383003014383e0f7
  | 7, 4, 6 => 0x706006090f8850ae0e0c4fc04090f8c1d5c1801024161f183860065b31008122170c27004090f8c03ae181780c120b0fc91c1c18010243fd6183880065b31008121f70000006020482c00a1801808121f0a2ddc000e1000c040950303831d201808121f70731c06020487c42ec11000c04090587dc000e0180812000eb03831ae010243e297
  | 7, 4, 7 => 0x706222030f83c2ce000c0bc06090f8518001801144121f183038302f018264e1f70706006025349c3ee000708032020f83d81c200196c040910b86006020482c420570706004090fc2c60e0e0c00c122107859c400301024161f02b83840030487c1e167070800602760243eeeb0708006020487dc00185c80c041f07b06222030102c3f2b7
  | 7, 4, 8 => 0xc00c04090fa6b64e0e0c00813410f8c1c1c0301098121f003efc1c1801808121f7071d006020487e74e181780c04090f815c30b9018094c090fbe88221801808121f7000001c030102436a18d080c04090fc91c302f01808161f07b83830030107fc60f70706004090fcec60e188880c040b0f815f4418018243e160eb839dc200c808121f7
  | 7, 4, 9 => 0x70605e030487d32eae07284060204885de21801808121f4cbbc41c1801824421670700c04090587d46e2001808121f4d075c000e6200c04090fb00030030f83c2c1d600038060204a6800c130c00c120b0f859c30032d808a2090fb838300301700121f70706004093608460e0e7988006020487dc220e0c0bc061f07b838401901298121f7
  | 7, 4, 10 => 0xc00c050e0487e48e0e0c79406020487dc1c18010243f2418383830ff018083e0f7070600609d287c2ce180196c040b0fd59c1c1801f9004090fb8002218018403e0f6690813a03010243ee0e0c008122118075c1c18018083e0f42bc941c1801808122170706006020487e74e1801808129a10875c00110c00c041f07b038300301024d93a7
  | 7, 4, 11 => 0x6006020a87c28cce1000c04090f875c003c0c2fc06090fb79c1c1801808121f707060060204f9842e000733806020480181c5a1000c04090fbe8830030487d341670706006028487cfce110c00c04a60487dc1ce001808121f10b838302f0187c1e5370708032020487c52e1888ae4060204885c3003530243e160eb80030020482c42306
  | 7, 4, 12 => 0xc00c04090f9f83ae0e0c0bc06a60f83dc1c1801fa404090fb860065b0107cd81d70c00c04090f88428e0e50864060204885fd00e0c00c04090fb860065b01024162170003830ff01825f4c0e103f006020487dc40032d808120b0fb8384003010240021700039422f018243ec1801824161f07859c1c2001808121f5238383003010243fdb7
  | 7, 4, 13 => 0x9286006020482c3ee0e0c00d380204b01c1c181780c129f10bab81c181780c1221799038302f018243ee1801024161f360c1c1c2001808121f6a38600602048843a1470706004094d08460e0e0c00c05ea0487dc1c2001808124910b860060204886801d71000c04090f87428e00070603e0f0b0c1aea0e0c00c041f07b86222032d808161f7
  | 7, 4, 14 => 0x393a030102400c000706404090f8019f60e0c2fc06090fb80030030102534996070605e0304cdc3ee0e0c63406020487dc1ca101808121f85b83830034e008420f70c008120b0f8c03ae0007060065b4f87d81cc11000c04490fb83840034e0083e0f7070605e030487d6ee0e0c298121f0b0c1c1c200180a06090fb8604e03010243e1d7
  | 7, 4, 15 => 0x988006020487c3ae2001808120b0f801c300301298121f3d38600719010243eb77088605e030107c1ee0e0c00fd6020487dc1c18010243e7e18383830039f808135677883830030107c1ee0e0c16c041f360c1c00130700c04090030600602531443e0f71027406020487c3ae0e0c68406090f859c000e0c0bc06a636303830030107d800f7
  | 7, 5, 0 => 0x3830030807c1ec0e1000c05090f83dc1ca10180812210ebab8301901808129a71e06006020f83c3ae0e0c72806020487dc1c1801d90041f07b8001caa01808121f607062042f018243ee0e3a00c04a60487dc1c180102443401839dc1c1801808121f70003806120487c00c130c00c040910875c300301024161f94b84c30034e008161f7
  | 7, 5, 1 => 0x708006020487c36e005080c0409058858300301388121f0eb838302f01cfc121f7570605e030482c3ee181780d38090f875c1c1801cfc04a6363838302f018243fd67000620403010243ec1801024161f4d0c1c40030102416490fb838300301424420f700060b6020587c60c18b90bc06090f875c300331008121fab38635c030102416217
  | 7, 5, 2 => 0xc00cb6020487cd6e0e1000e1e020487dc4003010243e0f0eb838400301024002d70738006020488680e0e0c24c06090f859c1c181780c121f85b9e01c18018083e0f7000380602048001ec0057080060204a698302f01824169f0fb8384003010243f567070605e030f83dbce1801438120b0f8c1d5c1801808121f0eb8383003870243e167
  | 7, 5, 3 => 0x886006090f83c2ce000700c041f07a8d831110198804090fb84c1c2001808161f75703830030487d0ae0e0c008121f8e0c1c3111018083e0f0ebc9430b901808121f7070605e030487e76e1801a7004090f815c1c1801c3c040910b8600602048841e1d70c00d38020587c1ee000c0bc06510487d81c184d96c04090fb800300301298a26c6
  | 7, 5, 4 => 0x1e06006020fa681ee000708032090f85981c1801d48121f9dbbec302f018243e1d7070600602532483ee0e0c0bc060936085c1c200196c04490fb838400301024430b70983830020488460e000c2e406090f85981c20018094c1f363838302f01826821f7073b806020487d46e0e0c00c04a6a087dc260e0c00c040b10b83a2420018083e0f7
  | 7, 5, 5 => 0x708006020587c1ee0e01a7004090f801c00181780c120b10b038302f018243f2470706006020488656e0e1006404090fa8dc1c181780c12210eb860073f01144121f70706006090f85828ef10c00c040910875c1c180180ab6090fb9b41c03010243e0070700c04a60487d46e0e1000c24020487dc780e0c0083e0f1838383059018083e0f7
  | 7, 5, 6 => 0xc00e3202048843ae0e0c2fc060204885c40038c808121f0eb8383111018083e0570c00c04090587eace0e0c00c04090ffb9c000e6380c040910b0002218018243e1660706004091083c60e1801808121ff6875c1d161000c04090fb863d80301024161f7070600602048840af23070605e030487dc1c1801808162107b8384003010243e057
  | 7, 5, 7 => 0xc4085e03010243ee0e5080c040910d01c1c18018083e6c17384c1c1801809ae217070639a03010243eefb0c0bc06090fa69da40e4e80c04090fb83830df1780c3e0f707061eabf018243ee110706006020f9f9c1c1801f8004090fb83a362001808121f707063de03010243ee1801808a2090f885c000e0c00c122142b2b8308301808121f7
  | 7, 5, 8 => 0x5706006020487c28e0e0c73c06020487dc1c1801808e00910b86006020482c430b77883830020488460e0e0c7c006020487dc001831008121f18303831d301808121f70c0bc06090587cd8e0e0c00ea4020f83dc300301298161f3638383039018243e167070605e0304a6842e000c0083e0f1807595c0e1000c040900384c30020482c3e307
  | 7, 5, 9 => 0xc00ec4020487c3ae0e1000c04090fef5c305d0c80c04090fbab81c1801025343070c00c057e0482c42e1801808120b0fcadc30032d8083e0f0eb86004a60487c601d7ba83830030487c2ce000c00c040b0f8b98302f01824161f0eb838412001808121f7b983830030487c2ce0e0c00c042107ce9c000e018084c090030384003010243f1f7
  | 7, 5, 10 => 0x706006090fa143ae0e0c0bc06090f9f9c31a101808121f0eb80030030143813246070605e032d87cd8e1801024161f078c1c311101808161f10b8001cdc01808121f608860069c0107c1eed207080060204801f441801808121f6a3838300303008121f70706006026b8841ee2001808120b0f885c1c18018243e6c42b8383003010243ec37
  | 7, 5, 11 => 0x7287e4030102442e188880c040b0fc91c000e1000c0409523038400301260121f707063e2030102442e0e0c0bc060910d01c000e0c00c04d785b06006020482e482170006006021902c3ec000c00c120b0fa158301901808121f0a388006020482c3f24700038300301424fcc00073800602048859440e0c00c04090fb84c1ca10180812217
  | 7, 5, 12 => 0x570394203010243eef10706006090f859c00180180812210a30605e030482c3e9a7070604e0301298d8e0e0c00c040993885c1c180187c420f0b3800302f0196c161f60008006020487c28c1801a98a2090f859c1c200180813270fb8f01c200c808121f70c0bc0602048843ae0e0c13804090f8c1c000e5a00c04090fb03830030487d80167
  | 7, 5, 13 => 0x883840030107c1ee0e5080c04091083dc1c181780c122142b86004150487c601d70c00ea402048843ae0e01808120b0f801c1c18b1008121f1838600602870243e1d707060b6020f83c60e0e01809d8090fa8ddd60e01808121f51b8605e0387024161f70706222030149c3ee0e0c00fe8020487dfe60e0c00c04090fb861ea2f018243e1d7
  | 7, 5, 14 => 0xc00e7e5b0102c3ee185c80c04090fcadc1c180180812214cb838313f4d808121f7d10383003010841ee0e1000c04090fa65c31f55c80c04090fb8f0221801808121f7070605e030487e38e0e0c00c121f4d215c00421000c04090fb0634203010243e9a707061fe2f0182442e184980c04090f875c220e0c00c042107b862c8020482c3e307
  | 7, 5, 15 => 0x708006020f83ca6fa20c00e1e020487dc3003010243e1de1b839421901808121f7000001c190102400a0e0c3d406020f9b1c3003010243e1dac38383003010243f29707080060204ac146e000708004090f8a580018018083e050a303982200c808121f709838302f0182442e0e1000c040910ab5c1c2001808120036383830030107cd93a7
  | 7, 6, 0 => 0xc00c050e0487d34e110c44406020487dd5c0e0c00c04a636380040030102416006d104c30030102c3ee0e1000e5c020487dc000e018243e1651b039dc20018083e0f707061ea2f0182c3ee188880c121f0b075c300204ae03e300eb838400301024001d70706006021083ca6e001006404090f87581d2d1000c04090fb8f01c181780c3e0f7
  | 7, 6, 1 => 0x2284c30030102c3ee181780c120b0fa15eeaae0c00c04094d386006020482c3efa7070605e03048841ee000c00c74020487d81c18018094c2107b8383059018243e1670c00c04090f874ace0e1000c04a60f83dc30032d808161f10b838315201024423070706006025302580e000c3d406020587d81c1801438121f183800000e0184812005
  | 7, 6, 2 => 0xc00c04090587d32e0e1000c04090faddc1c180182416210b3e8830030102c3e0f707060cc030107c1ee0e1000c120b0f859c30ff01808121f0eb84430020487c1e3070c3fc5e030482c3ef3207060060204885c000e1000c04090db2b81c200180812217990384003010243ee1801808121f42875c30030107c1e1d5bb8002618018083e056
  | 7, 6, 3 => 0x78838302f0182442e0e0c00c04090fa31c00181780cc4090fb0384003010266e1f7070818803010243ee0e0c00c3e0f3f059c1c180196c05270fb83831110182c3e167000605e030f83c3ac130c0bc06090587dc2618018094c0b0fb8383019018094c6c70003830034e025f4c0e1000c04094d001c30932e80c04090fbe883003010243e057
  | 7, 6, 4 => 0x6903840030102442f0d1000c04090587dc1c1817afc061f07b86172032d808121f700038400301298d8cfb0706006020f83dc1c188880c05370fb838300301027ec21707061fe030487d0ae0e0c008121f18051c1c1801f3004090fb838300301024438870706004090fd0060eae0c00c04510487dc1c1801808133710b8383003010243f017
  | 7, 6, 5 => 0x1b41c030102400c0e67080060204801c1c180180bee090fb80030090f858601d607063d803010243efba070605e030487deea1801808121f0eb801420301024161f60983830030487d0ae0e0c00c04090fbc9d5c0e0c0bc06094d383840192d808121f70c0bc06a60487c3ae000c00c041f0283d831ae01808120b0fb8394203010243e1d7
  | 7, 6, 6 => 0x1000d38020487c3ae0e1000c04090ff59c300301027061f0eb8001c034e008120062283830030107cd8e18018094c090f815ff00e0c00c04090fb860073f31008121f70c0bc06090587c1ee2001808120b8607dc300301298161f07b838060253260121f707061b203010243ee000886004090f8c181c1801a700409cf3800221801808161f6
  | 7, 6, 7 => 0xc3d45e030102c3ee0e0c00f22020f83dc1c2001808121f85bab8311101808161f70706006d7048842ce0e508bc060204885c22180196c04090fb83830039f808122175706006020482c42f320c00c04090587dc30034e00812210eb83830030107f3c0f70006006060487c3ac0e1000e7e020487dc301901808a2090fbab8400301024161f7
  | 7, 6, 8 => 0xb983830020487c60ef10c00c04090f875c780e01808121f51b83831f501808121f70c00cc4020487c42e18018083e2107875c1c2001808121f9db839dc03010243e0070006006022882442c1801808121f60075c002001808a2090fb0008a1801808161f60c00c04090587d6ee000700c041f0003d81c18018243e0f42b838302f01938121f7
  | 7, 6, 9 => 0x7063ba03010243eeae07060061f07859c302f01d90120b0fb838400301024d821707060060204d0442ed21000c04090587dc1c0301298121f003800300301298166c63b860065b010243ef750706004090f8c1c1c200180813410fb8605e030a8243e1d7070605e03b10243ee0e0c00ec402531b1c1c181780cb61f07b8383003d380812217
  | 7, 6, 10 => 0xfc8383003010243ee1307080060204801c000e6380c04090fb038311101808d82170c06406020482c42e000c00c041f2407595c182c80c04094d383831110180a821f70706006020f83f28e0e0c0bc06090faf9c1c204e80c0409003838302f018243e9e7073b80602049243ee0e0c00c040949085c1c18018081221d938384019010243e007
  | 7, 6, 11 => 0x6222030102c42c130706006026b87dc1cc101808121f51b8605e0304ae03e1d70706222030107e48e0e1000c04090fc89c1c181780c3efa07be882218018083e0f7070803202049243ee001000c04090588581c18fd00c04090fb8384003090243e0070708006020487e48e0e0c2700409108c1c00180180a0e0910b038400301024421d7
  | 7, 6, 12 => 0x706006020f83e74e0e0c0bc075204885c1c181780e1c090fbab8302f01808129a70c00c04090f875b6e0001808121f518759e20e0c008121f18383830190187c1e167075104003010243ee0e6e00d38020487dc1c180107c420f18386004a6288243e307d10383003048842ce0e5080c04090fd01c000e01808121f723060073f01024161f7
  | 7, 6, 13 => 0xc00c0409c187c28e0e1000c04094d085d44188880c04090fb8f030020487c601d70706007fb010243ee0e0c79406020f83dc3003015f8120b0fb8001c18018841e16607062c8020487c60e182c80c04090f875c000e1000c3e0f0b303830f5018083e0f707061260301298d8f470708006020487dc300301024161f9db838400301024000f7
  | 7, 6, 14 => 0x706006020487ff8e000700c0409058018311101808161f3638383003011c03e2170706232020487c60eae0c00cb6020587dc30f58100c04090fb844302f018243e0f70706006026b87c1ee110c00c04a60f83dc001801818121f0a303840030107c1ea370c00c04090587f64e1801808120b36085c400301024161f36384c1c180187cd8167
  | 7, 6, 15 => 0x39c003010243ec0e0c00c040910e31c30030102416210eb8001ca50180812216098394203010243ee0e0c00d4c0910859c400301024161f0eb83830cc01808121f700060ba03010243ec0e0c0bc0609fe87de4a130c00c040b0fba883003010243f2b70c0bc060905d303ee0e0c00c040984ce9c1c2001a98121f0b38635a0331008121f7
  | 7, 7, 0 => 0x733840030102442e840706006020f83dc1c181780c121f0a38383002288243e3070004430030107ca6c180196cc4020f9b1c1c18f880c04090fb838302f018243f4070c00c121f0b0756ee1801808121f0ef51c30030107c1e7e0eb86222030102c3e1d707063fc03010243ee0009860060b0f8598000e0c00c04a68e306138020482c3e307
  | 7, 7, 1 => 0x7060065b012483ee0e0c00cb60236085c001801808121f0a3061260301144121f70708006020487cfcfa20c00c120b0f859c31a101808120b10b8384003010243e2d707080065b0107cd8e000c00c040b0f95581c180187cd80f0b38384003010243f48707287e403010243ee00070600602364e9a4a0e0c00c05a50fb860060287144121f7
  | 7, 7, 2 => 0x180180a1c094d306006020482c437d70728406020487c1ee0e0196c04090fa8dc3003a9008121f0eb83830030f83c2c1d700044302f018243ec000c00c04090f9598001801808121fc2b038400301024434070706222030107cfce180c80cb6020587dc7818010243e9a183e883003010243eb77
  | 8, 0, 0 => 0x4c81c1801808121f7002b81c2001808121f700038302f018243e0f7000383003012983e0f7070604e03010243e6c857038301901808121f8000001ca101808121f60706006020487c434080003831ae01808121f7d1038300301298121f80003830030107c1e5370004c1c181780c121f7000383003010243e997006881c18018083e0f70003830ff1780c121f7000441c18018083e0f7
  | 8, 0, 1 => 0x383003010243fd67570383003010243e1d8000001c2001808122160706006020487c420f87d8f01c1801808121f80706222034e008121f8570383003010243e6c80003830190180812217003481c2001808121f7000001c18018094c6c6000383003010266e1f707060069c87808121f8098383003010243e218000383003010243eb770003830030482c3e167002b81c180180812217
  | 8, 0, 2 => 0x383111018083e6c7570383003010243e9a800060320301024161f700038300301025241f7000383003010243fb2700038300301024d8217070603203010243e1d8000384003010243e6c700038300301026821f7000383003010243f3b7070603203010243e6c800000300301144121f6000383003010243f0b70003830039f808121f7002b8300301024161f700060069c010243e1d7
  | 8, 0, 3 => 0x7061261901808121f8000384003010243e9a7070600762010243e6c80706006020487c1e7e807062220301024161f8000001c180187c1e166070603203010243e9a8006881c18018243e16700000311101808161f692e881c1801808121f80000030030102416216000383003010243f24700000400301024161f600038309c010243e30700038300301024421d7000384003010243e1d7
  | 8, 0, 4 => 0x30032d808161f6000383003010244340707061eb1101808121f809ab81c1801808121f8000383003010243e7e70003830032d8083e6c700063420301024161f7070605e03010243e21807060065b010243e2e8000399c2001808121f70006006020482c3e1d7000383003530243e16707060065b31008121f807060328301808121f80006006020482c3e6c70003830030102534217
  | 8, 0, 5 => 0x4c1c1801808122170004c1c2001808121f7000383003010243f1c707060065b01024161f8d10f01c1801808121f89903830034e008121f800038409d01808121f709838301901808121f8570383003010243e0f800060060287024161f70706222b901808121f80003830020482c3e30707061fe1901808121f800038302701808121f70006006020482c3e9a7baab81c1801808121f8
  | 8, 0, 6 => 0x30030107c1e1d60004c300301024161f707062220301298121f8003ec1c181780c121f707060073f4e008121f8006883003010243e1d7000383111018083e0f707061ea032d808121f800038300301024420f7000384003010243e0f71e038300301298121f8000383003010253e1f700038302f01a70121f7070603203010243e0f8228f01c1801808121f8000f01c18018083e0f7
  | 8, 0, 7 => 0x38302f01824161f700038300327008121f7000001c180107c1e30657038302f01808121f8d103830032d808121f80006006020482c3e0f7006883003010243e9a707060069c010243e218002b81c1801808129a7000600602530243e1d707060069c01026821f8000383003010274a1f707060069c010243f3b8003c41c18018081221700000300331008121f60003831a301808121f7
  | 8, 0, 8 => 0x38308301808121f70706006020482c3e21800038309301808121f7000383003a90081221700038300301438121f70003830f51780c121f700060060204ae03e1d700038302f018081221707060065b01298121f80003831a101808121f700060076401024161f70006006020a8243e1d7000383003b1008121f72283830032d808121f80003830032d8083e0f7000383002530243e307
  | 8, 0, 9 => 0x3830ff01808121f7000383003010243e85700000221801808121f60000030030487c2c1d607060b203010243e9a8000605e0301024161f7000383003010243e147000383003010243f407000383111018243e167070605e03010243e1d8000001c200c808121f6ba84c1c1801808121f892838311101808121f80000030b901808121f6000443003010243e0f7070605e03010243e6c8
  | 8, 0, 10 => 0x60060253144121f7000383003010243ec0707060073f01298121f80003830034e00812217d10383003010243fb28d10383003010243e2180003840034e008121f70706032034e008121f8000001c180487c2c306005d41c1801808121f700038302f01a98121f7005cc1c1801808121f700038303901808121f7000001c181780c3e0f6070605e03010243e9a85703830034e008121f8
  | 8, 0, 11 => 0x622203010243e1d700038300301144121f700060069c01024161f7070622203010243f2b857038300301024161f807060069c010243e1d80003830038c808121f709838302f01808121f807060069c010243e6c8000f03003010243e1d7070600602530243e218000383003b2008121f707061fe2f01808121f8003c41c1801808121f70003830030107c420f71e038311101808121f8
  | 8, 0, 12 => 0x383003a9008121f70000030020487c601d60706222032d808121f8422b81c1801808121f80003830030107c1e7e700038311101808161f7000383003010241621707060065b010243f56800038400301024161f707060069c010243e9a807060320301024161f8000f01c18010243e30700038305901808121f7000f03003010243e9a7070605e03010243e0f8000001c03010243ea36
  | 8, 0, 13 => 0x7060069c010243e0f8d10383003010274a1f8990f01c1801808121f807060060287024161f857038300301298121f800038305b010243e3070003830032d808161f70003830030487c42167002b81c18018083e0f70983830034e008121f807063420301024161f807061fe034e008121f842038301901808121f8d12b81c1801808121f80003830030135c1221700060065b010243e1d7
  | 8, 0, 14 => 0x383003270083e0f7d10383003010243e1d80006006020487c3ab77070603203010243e29800000261801808161f60003830030129812217d10383003010243e6c800038400301298121f70004c1c18018083e6c707060320301298121f800039dc2001808121f7000001c1801808420f6000001c20018083e0f6000f01c181780c121f7000383019018083e0f7006881c180180812217
  | 8, 0, 15 => 0x60060253024161f7d10383003010243e9a8000383003010243e2e7070600602530243e1d800038300301026121f7000003003010243e0560000030030102c3e0f61e0383003010243e21800038302f5f80c121f7003ec1c1801808121f7070600602530243e6c800038300331008121f70003830030107c1e1d700000302f018243e1d600688300301024161f70003830030107cd80f7
  | 8, 1, 0 => 0x3830020487c4230700038302f018243efa707060073f2d808121f87d838302f01808121f807061260301298121f8000383003010243f947002b81c18018243e167070600602530243e9a800038302f0196c121f70006006020487c421d7000001c03010243e006000383003010c8121f7000383003c8808121f70003830030107d340f7000383003010243f9e7070622203010243e218
  | 8, 1, 1 => 0x9838300301298121f8d10383003010243e0f80003830b901808121f7000383039018083e0f72284c1c1801808121f80004c1c18018083e0f70003830030135c121f7000384003010243ea3707060065b010243e218000001c180182442166000001c20018243e1660003830f501808121f7000383003010243f3a7d104c1c1801808121f8000002218018083e0f6000383019018243e167
  | 8, 1, 2 => 0x3830030487d341671e038301901808121f8001141c1801808121f7000383003010243e53707061ea2f01808121f857038311101808121f8000394203010243e217070600602530243e0f80000030030482c3e166000441c1801808121f71e2b81c1801808121f80003830030487c2c1d7ba838300301298121f80003830030487cd8167070605e0301024161f8002101c1801808121f7
  | 8, 1, 3 => 0x4003010243e1d6002b81c18010243e30700000000e0180812005002b83003010243e9a71e0383003010243e6c800039822001808121f7000634603010243e1d7000603203010243e1d707060060253144121f8000383111018081221700038302f018243e217000383003010243e297000f01c180180812217000f01c2001808121f700038300301298126c7002b83003010243e1d7
  | 8, 1, 4 => 0x62220301024161f7570383003010264e1f80006006020487cd81d7070605e0301298121f800038300301025701f7070622203010243e1d80004c1c18018243e16707060069c01024161f89284c1c1801808121f8070622203010243e6c800038302f018083e0f70706006020487c430b85703830032d808121f8000f0300301024161f700038300301054121f700000300301024421d6
  | 8, 1, 5 => 0x7060065b010243e6c80003830020487c601d7004941c1801808121f70006006020487d341d707061271101808121f80003830020487cd8307070622203010243e9a80003830032d80812217570383003010243e9980003840032d808121f70006006020482c3e0570003830030487c1e16700060065b31008121f70706032032d808121f8000001c180102442306000383003010243e557
  | 8, 1, 6 => 0x38302f018253e1f7000383003010243ed47000001ca10180812216002b81c181780c121f70006006020487c3a1470003830020487d3430700038400301024921f70003831ae0180812217d103830034e008121f81e04c1c1801808121f800060065b01024161f7000384003010243e00707060065b010243e1d8992b81c1801808121f80006222b901808121f70000030020482c3e306
  | 8, 1, 7 => 0x38300387808121f70006006020487c1e1d7000015c1801808129a6000383003010243f567d10383003010243f9e8570383003010243e218000383003014243e0f7070622203010243e0f8000001c181780c122160004c3003010243e1d707060069c01298121f87de881c1801808121f81e0383003010243e0f809838311101808121f807060065b010243e9a80003830034e0083e0f7
  | 8, 1, 8 => 0x3830030102c3e0f7000384003010243e21700000302f01824161f6000383003010243f2b70983830032d808121f800038302f018243e1d707060320301025241f8070603203010243e218d1038300301024161f800038300301024430b700038302f018243e6c7000383003012983e6c70004c1c18010243e3070706006020487c3ab780004c1c1801808161f7070622203010243ec08
  | 8, 1, 9 => 0x605e03010243e1d7000001c2001808120060006006020482c3f247426881c1801808121f8070600602530243f3a80006006020482c3e217000383003010243fbd70706006020487c421d800038302f018243e9a707060065b010243e0f807060060253024161f8000001c18018243e856000600719010243e1d70003830bf01808121f70003830020487c1e307000383003010243e057
  | 8, 1, 10 => 0x38302f018243e857000383003010243efa7000003003010243e146000383003010264e1f7
  | 9, 0, 0 => 0xd10383003010243ee0e0c00c04090587dc1c1801a7004090fb838302f01808121f70706006020487c1ee130706006020487dc1c1801808121f4d3800300301024161f60706006020487c3ae0e0c00c04090f9b1c000e0c00c040910b0001c2001808121f6070603203010243eeae0706006020487dc1c1801808121f10b8001c181780c121f6
  | 9, 0, 1 => 0x7060065b010243ee000706004090f8c18001801808121f0eb038311101808121f71e0383003010243ee000706006090f85981c18018094c090fb8001c18018083e0f6
  | 10, 0, 0 => 0x1c1801808121f6
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 40
  | 5 => 49
  | 6 => 58
  | 7 => 67
  | 8 => 76
  | 9 => 67
  | 10 => 58
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 64 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 9 0) :: stateWires n (ids >>> 9)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x1244251033c33c0eb91d640513513db67b79febb2bb0b6ef6bbff90f703f647f9033c33c0e381c600ffffffedbbdaefe992b0092412000
  | 0, 1 => 0x513513c923928ffffffff92612180f77fd3edb3da8ffe4fdcffd9ffe7faecaec24984860144d44f49109440aecaec36dc6d702992b00ffdffe7f
  | 0, 2 => 0xa64acbbff7ffd0cc3cc3f1c7e39ffaecaec3fffffffc00000049109440fffffff6dc6d703bd3bc0f3c1e600ffffffedbbdaeff3c33c0a2814200
  | 0, 3 => 0xa64acba490484f3bd3bc0f3c1e6000000001b67b79fd44d440248e4a0059b53fdb6fb7fffbd3bc0f3c1e600ff4ffbbff47fdf3ffc200fffe0000
  | 0, 4 => 0xff4ff83ff47fd02bb2bb0db71b5c0aecae036dc6d10000000f6d9ede7f513513c923928febb2b8fdb71b47f59b5345b6fb7b0fffffc0fffffe40
  | 0, 5 => 0xff0ff03fe47f90040c40f040e083fa64ac0249048003fffffe92612180f77fd86db3dac0e9beb11926f208300b004400b8020c42c43f0c3e19ff
  | 0, 6 => 0x38000000f3e43dc0fd91fe7cffffffe49848603ffffffb6ef6b80490430186031802bb2bbedb71b5c008802c124c257001bc23f026e01bf
  | 0, 7 => 0x10b10fc30f867febb2bb09261218000000fdb67b7f03fffffff3e1e780ef4ef0249048003bf3bfe92612180f93f73ff67ff9febbebbf926f21bf
  | 0, 8 => 0xaecaefe49848603fc3fc0ff91fe40fffffffefc7df02992b00924120000000001b67b79fffffff092612180aecaec249848602992b0092412000
  | 0, 9 => 0xcf0cf038e0718037cf7cfe78fce3fbefbefe59bca6fd44d44f6d9ede7fff0ff02483c80fc22009e493094fcaecae036dc6d102992b20db51b540
  | 0, 10 => 0xfffffff6dc6d7000000004910947c0000000923928ffddff61ffdfff43513513c00000003bf3bf092612180aecaefa49848602bb2b8092612000
  | 0, 11 => 0xffffffedbbdae0fddff4fb6cf6a3fffcfffa49848603bd3bc0f3c1e600efcefc3efc7df03fffff0db71b5c0ff4ffbbff47fd02bb2bb0926f21bf
  | 0, 12 => 0x3e43dcefd91fe7c0000001b67b7902bb2bb0db71b5c030f30fc51b8a6ffbf3bf0926121800000000000000037c37c0ef91de40
  | 0, 13 => 0xcf0cf03be47790166d4d1002000bcffffffe49848602992b2092412100103103db67b79ffffffc09261203fa64ac036d46d102992b00ffdffe7f
  | 0, 14 => 0xffffffe59bca6fe992b009241200000b004400b802ffffd641fffe4a03efcefc3efc7df029aeb11922f208351351c092392e03fffff1db71b5c0
  | 0, 15 => 0xffffffe498486fc00000e0000003cffffffedbbdaeffffc200fffede43aecaec36dc6d70144d4416d9ede7faecaeff6dc6d703ffffff926121bc
  | 1, 0 => 0xfffffffcf879e03e73df0fdf1ffc000f00fc01b806fffffffffff1fffcff4ffba49048402b92b80d341a40010b10fc30f867ff3c33c0e381c600
  | 1, 1 => 0xa64ac464904820d66d4ee6dbedf7cff4ff83ff47fd000000006990d640fffffc6dbbdae0d44d44f6d90de4059053b9b6437df3ffffffdb71b5c0
  | 1, 2 => 0xb007c00b802fc00000049109440ef4ef83ef47dd02bb2bb0966f29bfffcfffbffc7fff2b92ba0db51b540ae3ae3f6c7ed1fffffff092612180
  | 1, 3 => 0xae0ae036c46d10000c00f000e003ffffff0249848003bd3beef3c1e73ce90e703e647d902992b2e924121000000001b67b790ebb2b80db71b440
  | 1, 4 => 0xffffffedb85aef2bb2bbedb71b5fcfffff47fffffb0e992b009241200000000fc000006ffffffff926f21bffff5b47fffb7b0e992b2092412100
  | 1, 5 => 0xa64acba49048403ffffff926121bc59b5301b6fb7903e53deefdd1ff7cfffffffffc7ff03ffc211fffe0083fffffc3ffffff03e43deefd91ff7c
  | 1, 6 => 0xf3ffd6c0fffede40ffffffe49848603ffc200fffe944010b10fc30f867fe992b00ffdffe400000001b6437902992b3f924121bf
  | 1, 7 => 0xff0ff0248048000000000000e003ffffffc7ffc7ff03ffc200fffede40a64acfe490486f2bb2ba0db71b540ffcffc249848602992b2effdfff7f
  | 1, 8 => 0xfff0a43fffa53014414406d90de40fffff43fffffb03ffffc092612000513513c92012802992b2e9241213cfffffc3ffffff02992b2092412100
  | 1, 9 => 0xfdb67b7fffffffeeffffff7cfffff036dc6d103fd3feeffd1ff40fffff03fffff903e43df0fd91ffc0fff0803fff8000fffc200fffed640
  | 1, 10 => 0xfffffc7ffffff0d66d4d1493094c0a64ac3a490480f166d4d16dbedeffff0ff03fe47f903ffffffffffffc0fffff02dbbda80144d44f20804200
  | 1, 11 => 0xff3ff3ffe7ff9fd44144024804a0000000b8000004f3ffc611fffe18c30000001b6437903ffc200fffede40f90f703f647f90166d4ff00200180
  | 1, 12 => 0xa64acba49048403ffc290fffe0080a64acfa490486f000002e0000013ca60ac3a480480f2bb2bb0db71b5fcfffffbbfffffdf3ffd6d1fffe0080
  | 1, 13 => 0xfffff47fffc8203ffffc0fffffe400000001b67b790ebb2bbfdb71b5ffffffffe498486ffffffffb6e16b80fffae43fffed303ff3ff0b6e16b80
  | 1, 14 => 0xa6cacfa498486f3bd3bc0f3c1e600ffcffc3ffc7ff03ffc211fffe0083fffffba4984840104104e2080423cfffffffffffff0d66d4d161a0c680
  | 1, 15 => 0xff4ffbbff47fdf3e6fdd1fdbffec3ffcffc3ffc7ff03ffffc0f3e1e600fffffffffc7ff02982b0092012000ffcfffa4984860000000e4910947c
  | 2, 0 => 0xfffffc649848602bb2bb092612180f90f7fff647ff03ffffff926f2183aecaebb6dc6d5f3ff3ff09261218000b004400b8020fffffff926f21bf
  | 2, 1 => 0xef4efba49048402bb2bbe926121bcfffffc3ffffff02bb2b8092612000088024124c2530166d4d06dbedec0f77fdbedb3dacffddff40b6cf6a00
  | 2, 2 => 0x59b5345b6fb7bfffffffefffffffc0000001b64379f33c33c082010000aecaec249848603ffffcffffffe7fffcffc3ffc7ff03ffd6d1fffe94c0
  | 2, 3 => 0x1b67b7903ffd640fffe4a00003003db67b79fd66d4df6dbedefffffff03fffff9ff7cf7c0e78fce00cf0cf03be7f79fe992b2e92412100
  | 2, 4 => 0xaecaec249848603fc3fc0b6816a00fffffffffc7ff02992b2092412100fffffffffc7ff000000000000003ff9ff7fff7c7ff03ffffc0db71b440
  | 2, 5 => 0xfdb67b7fffbf3bc0fbf1f640fffffba498484f3ff3ff0fff1ffc0003003c003800fd0410406990d6405135105b67b790d2610d069b0d6c0
  | 2, 6 => 0xaecaec34d869603ffffc0fffffe43fffff03cf879803fffff1fbf1f7c0513513c000000f3fffffff3e1e7bc0000001a64359f2992b009241203c
  | 2, 7 => 0xefceffbefc7dff3ffc200fffe4a03fff1807fff8200fffd6d1fffedec010b104430f8630d44d441248e4a03fffffffffffff03ffc200fffe1843
  | 2, 8 => 0xffffffffffffff3fd3fe0ffd1ff405105138920128f3ffffeeffffff40fff08c3fff80602992b3f924121bfae4ae834d06940166d4d100200080
  | 2, 9 => 0xfffff03cf879803ffd2d0fffed6c0a64acbe490484feb82b80920120000000000003800fe992b2092412100ffffffecb858ef000003000000180
  | 2, 10 => 0xc00c001800602992b2092412100fff5b46498002033cf3cfe38fc63f06c08f8098006f37ef7d1efbfdec35905301b6437903e4fdc1fd9ffe43
  | 2, 11 => 0x103820ffffffff966f2983fffff47fffffb0d66d4d16dbedec0aecaec36dc6d702bb2bbedb71b5c059b53fdb6fb7ffc0000006d90de40
  | 2, 12 => 0xfffffff6dc6d703fd3feeffd1ff40aec0a436dc25303bf3bf0f3e1e780aecaec3ffc7ff03bd3be0f3c1e700fff0807fff8000ffd16c0ffd0de40
  | 2, 13 => 0xefcef03efc7d903fd3fe0ffd1ff40fffff47fffffb03ffd641fffede43000003c000000fc00003f00000180ffcffc36dc6d702bb2bbe926121bc
  | 2, 14 => 0x39b67b79fe992b2e9241213ffffffff6dc6d7f000003f000001bcffffffe49848603fc3fc0ff9ffe7fcf0cfff8e071efffd3feeffd1ff40
  | 2, 15 => 0xf8000006f3fffff1ffffffc3088024000800202bb2b80db71b440efcef03efc7d903ffd6d0fffedec0a64ac82490484f000292e0001ff7f
  | 3, 0 => 0x440000020fffffe0ffffff40003003db67b79fd66d4df24ae4abfa64acbb6d46d5f144d47f248e4bbf51351fc92392effffd6d1fffec680
  | 3, 1 => 0xfffff07fffff90c003d6f00016b3fffcfffbffc7ff016614d06db0dec0efcefc2cb858e0000003f000001bfffbff47fefffb0d66d4d16db0dec0
  | 3, 2 => 0xfffffffffffff02992b2092412100aecaec36dc6d7000000000c1e187ffffff024984800166d4c06dbede40ef4efbbcf079c0166d4df6dbedeff
  | 3, 3 => 0xaecaec36dfed7fe992b2e92412100cf0cf03be7f790f7ef7d182210080cf0cf3b8e0718f042c41f0c3e18ff10310041038200c00000e248e4a3f
  | 3, 4 => 0xcf8cf43aec75b03ddff6f9241213caecaec36dc6d703ffffffdb71b5c0f90f703f67ff9fffffffffff1ffc0ffcffc3ffc7ff03bf3bf0fbf1f7c0
  | 3, 5 => 0xa00a402400480f3e6fdd1fdbffec3ffcffc3ffc7ff0299eb2f924f213fdfbdf478e871a03ffffff9e7f39c3b67bcbe593ca4fffffffffff1fffc
  | 3, 6 => 0x3078610e992b2e92412100aec0a436dc2530218230e8201003c8e88e432cc65300000000000e003fefcefc3cf879e0003c03f00600180
  | 3, 7 => 0xffffffe49848603bd3beef3c1e700a64acba49048403bf3bfefbf1f7c0aecaefb6dc6d703fffffffff1fffcfffffff6dc6d703e4fdc1fd9ffe43
  | 3, 8 => 0xdf3df3f8e071803ff3ff092612180f9bf74640848203bf3bfef3e1e7bc0000001b64379f3bf3bf0fbf1f7c0aecaec3ffffff0eb92baedb51b57c
  | 3, 9 => 0xff4ffba490484f3fd3fee92412100ffcfffbffc7fff33c33c0e381c63ca64ac8249048403fd3fe0ffd1ff40df3df079e3f380ebb2bbedb71b5fc
  | 3, 10 => 0xa64acba493c84fe992b2e92412100ae4ae836d46d5000000006180c63cffcfffbffc7ff03e6fdd1fdb1fec000400b8010004f0000000248e4a03
  | 3, 11 => 0xef4efbbcf079c03ffffff926f2183ff4ffbbff47fd02bbebb1db7fb5c3003003c003800ffbf3bf092612180ff4ffbbff47fd02992b2092412100
  | 3, 12 => 0xffffffe49848602bb2bb0db71b5c0f93f73ff647f903bd3beef3c1e700a00a43a400480f3bd3be0f3c1e700aecaefb6dc6d703bf3bfe926121bc
  | 3, 13 => 0xff4ff83ff47fd00000000000e00038608c02080400f3ff3ffefff1fffccfbcf478ebf1a0efbefb1df7fbdc3cf0cf038e3f18fffffffffff1ffc0
  | 3, 14 => 0xaecaefb4d8696f2a22990d931b4c0ffcfffa498486f3bd3be0fbd1f740fffffffcf879e03ffd6d192600080f98f743f6c7fb03ff3ff0fff1ffc0
  | 3, 15 => 0x3ff3ff0fff1ffc0aecaec36dc6d70000c001000e0003ef4ef83cf079c03e43dc0fd9ffe43ffffffe49848603fffffffbf1f7fc
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf25f033fddff7d73eb3f3fbfdf7cff37f13ffffffffc3203b0248a4a3af00f013f007e0433eb3f3e389c60a0da0fcc0220082bc97c0cfe43f830
  | 0, 1 => 0xf37f13c922928ebffffff00000000012010f6b26c82bc17c0cfc03f8300c80ec000000003cdfc4fdb75b5c50c80ec36dd6d717c97c0c01bc07cf
  | 0, 2 => 0xf25fcb806f01b0cc14c0c1c7639f50c80ec3fffffffc000000db75b5c5fffffff6dd6d717ffffffffcbfe3affffffc922928eb3eb3f32088420a
  | 0, 3 => 0xf25fcbbf90fe4f33eb3f3fbc9f60a0000003ffffffffcdfc0c248a48300da0fcc06f01f3fffffffe389c60af25fcbbf90fe4f3ffc008fffe0020
  | 0, 4 => 0xf00fc93f907e453fb7fbcff77fdf50c800036dd6d714000043ffffffff012010c02200828320043db75b20a0da034406f01b0ffffc0cfffff830
  | 0, 5 => 0xffaffdffe27f868c14c0c0402083000000036906c003ffffbe000000000120d876b26cc1bfffcddfffffef30da034406f01b0c000000003401c5
  | 0, 6 => 0xf25f03bf90fe4f3c03c04fe43f93cffffffc900920c3ffffff248a48300da0fcc0620182bfb7fbedb75b5c50c80ec004d017143fc3fb03fe07ef
  | 0, 7 => 0x71d8e7d7fb7fbc000000000000fcfffffe0c3ffffffe389c60affffffc00000003ffffff00000000f37f13ff22fe8e83fc3fb008a022a
  | 0, 8 => 0xc80fcc00000003febff7fffdffdffffffffeff7df3fc97c0c00000000000000006f01f3fffffbc00000000fedfef3f90fe0c000000000000000
  | 0, 9 => 0xfffffff9e2f38ebffffffe78bce3a3cd3ef0100820c0048043ffffffffffaffdc01d80797fb7c9e25364cf90c800036dd6c000000320db75b5c5
  | 0, 10 => 0xffffffffddff7d4000000ff77fdfd0000000922928e804836101bc06c3f37f13c00000003ffffff00000000fedfef800000003fb7c0cfe43f830
  | 0, 11 => 0xffffffc0220080bcdfc4ffecbfa3afedfef8000000033eb3f3e389c60acfacfcfeff7df3fffffbcdb75b5c5f25fcbbf007e0403203b0008a022a
  | 0, 12 => 0x3f90fe0c3c97c0efc03f8380000003fffff7d7fb7fbcdb75b5c53053030100820c33eb3f300000000f25f030900920c3febff7fffdffdf
  | 0, 13 => 0xcfacfcffff7ff7c3680d1fe43f93cffffffff90fe0c0000320da41b1043053033fffffffffffc0c000007cf00000036dd6d717c97c0cffffffff
  | 0, 14 => 0xffffffc100820c3c97c0cfe43f9340da03440ff81fbfffc049fffe0222fffffffffffffffc83f26fe35f8d9f37fef0922937d43683f1db75b5c5
  | 0, 15 => 0xffffffc0000082bc97c0e24024838ffffffc0220082bffc008fffe06e30c80ec3fddff7d4048041ffffffff0c80fcf6dd6d717ffffff24024838
  | 1, 0 => 0xfffffffff2ff8ebc03c04fc75f9d5005002001d80797fffffffe43f93cf25fcb8000000003203b0db41b400305303010d827d73eb3f3ffcbfe3a
  | 1, 1 => 0xf25f377f90ffbcc36832201bc010cf00fc93f007e040000000fbfdf7cf0da0fc40220080bcdfc4fff75fdd50000c88000004303683f3db75b5c5
  | 1, 2 => 0xff036c06f81bac000000ff77fdf5c20cc8be907c4303203b004020830fedfefbfddff7f4000320da41b1040cd0ee36c0ed083ffffff00000000
  | 1, 3 => 0xc80ec36c06d00001400800020020ffff03000000003ffffffffcbff3ef00f013f007e043c97f2e00000000000000006f01b0ffb7c0cff77f830
  | 1, 4 => 0xffffffc900920e3fb7fbeff77fdfdffff377fffffbcfc97f2efe43f8380000fcc00001f3fffffff008a022afff0367fff81b8fc97f2cfe43f934
  | 1, 5 => 0xf25fcbbf90fe0c3fffffffe43f93c0da000006f00003c17c0cfc43f934ffffffc0620180bffc0d9fffe06e3fffffffffffffffc03f26fc01f91c
  | 1, 6 => 0x3f90fe4f3ffc0d9fffe0622fffffff6906c003ffc008ffffb5e50000fcc00d01f3fc97c0cfffff8300000003fff7ff7fc97ffffe43ffff
  | 1, 7 => 0xffaffdc00000000000000007601e50da0fc76dd6d717ffc008fffffdf5f25fffff90fe4f0320320db75b104fc8fed000000003c97f2effffffff
  | 1, 8 => 0xfff0263fff81387c03c04ff75fdd5ffff273fffff3c7fffc0cfe43f830f37f13c90012043c97f2e24024838ffffef3fffff7d7c03f24fe41f914
  | 1, 9 => 0xfcfffffffffffff2efffff93cffff033fddfe0c3c97f2efe41f914ffff033fffff7d7c03fb4fc01fdd5fff0023fff81b8fffc008fffff7ef
  | 1, 10 => 0xda0fc76ff6df1c3680d1013404c1f25f03bf90fe0e03680d1ffffffffffaffdff227e86bfffffffffff830ffff030922920c3cdfc4f2088420a
  | 1, 11 => 0xffffffffe2ff8ebccbc4724884a1a0000fcc00001c3bffc008fffe00e10000003fdd7f757ffc008fffffe3af00f013fdd7f7543683f300000000
  | 1, 12 => 0xf25fcbbf90fe4d3ffc098fffe0020f25fefbf90ff7f40003220000010cf25fcbbf80fe0e03203b0ff77fdfdffffffffffffcfbffc0d9fffe0020
  | 1, 13 => 0xffff377fff80083fffffffffffe3a00000036ff6df1c3203f3db75b7cfffffffc00001f3fffffff24884a1afff0263fffed387f23fb424004810
  | 1, 14 => 0xf25fcbbf9dfe7f7fffc0cffcbf830ffaffdffff7ff7fffc008fffe00e1ffffcb800000003cdfc4f248a4a3affffffc06f01b0c3680d101880602
  | 1, 15 => 0xfffffffff2ffcfbc03c04fc35f8d10da0fc76ff6df1ffffc0ce389c000ffffffffe27f86bc83f26fe01f818ffffffc00000003c97c0eff77fdfd
  | 2, 0 => 0xda0fc400000003fa3fb600000000f00ffdff007e043ffffff00880202fedfcbbfddfe4f3febff700000000000000000d00307ffffff00020020
  | 2, 1 => 0xffffffc00000003fb7fbefe43f93cffffef3ffffe0c0320000000000000c8024004d0130436809001bc04c1f37fdbffb2fecfbcdfc0cfecbf830
  | 2, 2 => 0xda034406f01f3fffffbefffffdfd0000003fddff7f73eb3f30088020a0c80ec36906c003fffc4ffffffa3afc8fed3fdd7f757ffc0d9fffe04e1
  | 2, 3 => 0x3ffffe0c3fffc4ffffe4a3a0050023fffffffffffcdf25be4efbffff033fffffffffffc0ce78bc830cfacfcfffffffffc97f2efe43f838
  | 2, 4 => 0xc80ec36906c413febff724884a1affffffffdd7f75400032000000000ffffffffff7ff7c000000000007cff05f033f007e043fffc0cdb75b000
  | 2, 5 => 0xfcc06f01f3f3eb3f3fbfdf60affffcbbf90fe4f3febff7ff89fe1a037012c022808ab0cb043fbfdf7cf012010406f01b0c3680d101bc06c3
  | 2, 6 => 0xc80ec30c061003fffc0cfffffef3ffff033ff2fe0c03683f1dbfdb7c7f37f13c900920e3ffffffffcbff3e0000003ffffffffc97c0cfe43f93c
  | 2, 7 => 0xfffffffffffffffffc008fffe0222fff0023fff80083ffc0d9fffe0020000000000d0030404804100880202ffffffffffff8ebffc008fffe00e1
  | 2, 8 => 0xfffffffffffe4f3c97f2cfe43f934f25f038900920e3ffff2efffff830fff0023fff80797c97f2efe43f9fd0c80ec36d06d4103680d100000000
  | 2, 9 => 0xfffffff8e27182bffc0d9fffe06e3f25fdbff90fecf83203b0000000000000000022808abc97f2cfe43f830ffffffc922928e80003b0000005c5
  | 2, 10 => 0x1d00717083322fa41f10cfff0367f90800833ff3fbe38bc62a0ff0fec0ff81fbf3eb3f3e3bdc6cb0da03440620180bc03c04fc01f810
  | 2, 11 => 0x100820c3ffffff00000000ffff033ffffe3c43680d101bc0000fe8fedbfdd7f777fb7fbeff75fdd50da034406f01f1c000000ff89fe1a
  | 2, 12 => 0xfffffff6dd6c003c97f2efe01f818fed0263fdd813873eb3f3e389c60a0c80ec3fff7ff7f3eb3f3fbc9f70efff0127fff8088bc94008fe420020
  | 2, 13 => 0xffff033ffffe0c3c83f26fe41f91cffff377ffffe0c3ffc049fffe06e3000010c000008280003f300000000ffaffdf6dd6d717fb7fbe24024838
  | 2, 14 => 0xf25f03bffffffffc97f2efe43ffffffffffffddff7f40003f30000010cfffffff6906c413febff7ffffffffcfacfcf8e271f3fc97f2efe43f830
  | 2, 15 => 0xec8000017343683f101bc06c30c80240000000003203b0db75b400cfac003eff7c003ffc098fffe04e10000c83f90fe4f0003f260001ffdf
  | 3, 0 => 0x34400001b0fffff2cfffff934037012ffffffffffffcdf248a4a3af25fcbbfddff7f7cdffff248a4fff0120fcc02201f3fffc0d9fffe0622
  | 3, 1 => 0xffff137ffffe8c8003f670001fb1efedfefbfdd7f754320090013404c1cfacfcc82210828000000000001c5ffaffdffef7fb6c3680d100000000
  | 3, 2 => 0xffffffffffff7d7c97f2efe43f93c0c80ec36dd6c0000000001c7639f5ffffffc000000003680d101bc0602fffffff8e2718283680d301bc06cb
  | 3, 3 => 0xc80ec36ffedfbfc97f2efc01f810cfacfcf8ef71b2f3eb3f300000000fffffff9e2f38e8c14c0c043608f1000000000000003c97c0e248a4a3a
  | 3, 4 => 0xcfacfcf8ef71b2fcdff6ffe43f93c0c80ec36006c003ffffffdb01b400f00f013fffffffffffffffc01f810fc8fed3f007e0433eb3f3f801f000
  | 3, 5 => 0xf00f013f90fe4f3f6bcd5fdbdfed3ffaffdff007e043cdff6ffecbfb3ecfacfcf8e27182bffffff003400c1f25fcbbf90fe4f3ffffffff77fdfd
  | 3, 6 => 0xd00307c97f2efe01f8180c802436dd01307c97f2ee603c8380c80ec30cd6130400000003fe07efcfacfcfef27dc3801400800000000
  | 3, 7 => 0xffffffff807e063fffffffc01f810f25fcbb88070023fffffffbfdf7cffedfefbf007e043ffffffffcbff3effffffc04d01307c4bc45fc89fa12
  | 3, 8 => 0xfffffff8e27182bf23fb4fe41f914fdaf35400000003ffffffffcbff3e0000003f90fe4f33eb3f3fb89f60a0c80ec36ff6df1ffb7fbeff43fd3c
  | 3, 9 => 0xffffffff90fe4f3ffffff00000000fffffffffffffff3eb3f3ffcbff3ef00fc93f007e043febff7ffc9ff1ecfacfcf8e27182bfb7fbefe43f93c
  | 3, 10 => 0xf25fcbbffffffffc97f2eda41b1040c80ec36d06d410000000ffcbff3efedfefbf007e043f6bcd5fc01f81000500200108049000000000880202
  | 3, 11 => 0xffffffffe27f86bffffff01bc06c3ffffffffe27f8683683f1dbfdb7c7037012c0ff81fbf3eb3f3fa41f10cffffffff007e043c83f26fe41f91c
  | 3, 12 => 0xffffffff907e4503203b0013404c1f37f13ff007e043fffffffbc9f70ef25f03bf00fe0e3f23fb4ff41fd14fedfefbedd7d737fffffffe43f93c
  | 3, 13 => 0xfc8fed3fd07f45000000001bc06c3c20cc8bf90fe4f3fb7fbefe43f93ccfacfcf8ef71b2c3203b0db75b5c5cfacfcf8fff1fbffffffffe41f914
  | 3, 14 => 0xfedfefbfd0ff4f0320090d935b4c1fedfefbf90fe4f33eb3f3fbc9f70efffffffef27dc3bffc0d900000000fc8f253f4d7f347f23fb4ff01fc10
  | 3, 15 => 0x3f23fb4fe41f9140c80ec36c06d00004804100880202ffaffdfff27fc7bc03c04fdbdfed3fffffffe907c433ffffffffffffff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 58 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 58 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 511 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 511 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 511 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 511 then wireAt i else 0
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
  | 4 => 1
  | 5 => 316
  | 6 => 2289
  | 7 => 4120
  | 8 => 774
  | 9 => 23
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0x4acb1781
  | 5, 0 => 0x3ca4e1da39b1f23c395343c23944eecf38bbab3f383da20f377d550c3565759d33bf54b632d42bd632396ea530a05f4230053a382feda1b02f3d76372f3d28ca2f1a1a1f2c456d6f2c10b24f2c029ddb2be526ea2b987f8e29d2509529884ff928f847fd28d7f3c02841bebe283bb2342812c74327f0022d267cea2b243190f023c528b221012db120ca30e3205d2d76205077a51df1ad011bb7463e19eee39318fafd1518dc970313d18f97137337ea130113b510f1e63910ea8f3c101523180f54bbda0f2b05ea0e8fe0e00b29a4be0a8e04cd09e4879b099d3c6408fc18bc0748e8000728ef0306f786ca0684eec806783e2a05956ef503c2b579031cf228
  | 5, 1 => 0x6a1d533c696c6b6369265ccb69025ee868ba0730688abcda67ade5ec672826de65e30a626531d4e2649634f1621c7526619cd1a06078f6d85fc138405fa326735f29a3965e3bacc65dfe880e5deec14e5d68bfb05ba05d055b1cd6945af81c675a962a035a432d2f5a25b34958b48e7b586a315058478b0e57c2f5b6577142755727d30354b10d0b525627325033ca374f8cd8b24f6c44574e5c0b1f4da254604d860ba74c028eb24b5d95824b4513974a43eb6549a8c65b49a7556f4988209b49415d4d48d4ecd447156382464f637c461dac1d447f380e444b352b442584194168eb694117bf01409fa10c3e6f4c603e4011aa3e11d8433d4ddf0b3ce07ede
  | 5, 2 => 0x9d78cfa39cedfde59c7eb72d9b4a97189b3f91e89aaf720e9a6607ed99f9048098e565699836c550981a086797560f2f9750aa959741a6dc966be74695579fd2944435cb939abe62934d1ef3930a7a6a9048b0918f8e8ee28e24dd088da5fe4d8c64f2618bf997eb8bb87c738b92ac948a86664689e2f8a989811b1e88cdca9588b7efb986ed3cd286a72e3a863ad89f846494248410c45b82a253448020c5d27e59e5837e39c1147e2822a27dbec0797b095dd57ab2fd097a655d9a76cc4bc1764b4c9d762a6f4275383ca374be3cf47485a548740afcb971a1bea0711ef86e70e19daf6fb2d1936e11db256cf970326c6966196c2e65e06ab6b6a56a5beeee
  | 5, 3 => 0xd62d5087d5922b7dd48f91b6d460b47bd3c5148ad3c3be99d334f4b0d238987ed208822bd1dc5534d0d13043d0c8e70ad0610328cf406cc7ce0a971fcd259c24cc44045fc8330e29c7bd07bbc6ff16f5c6c29d13c6369604c3f2286fc3e3f583c30a8f0cc19b3599c16b78b6bfeb3a86be9b23f0bcc75452baec0593b9c96864b830437db7dbe8b4b721c63ab6e9b615b644431bb57e4315b522d5c6b50a9bfab487b0bcb302e543b29d5aa1b24fbb32b12f6274b0c33f26b09d99c5adda4bb9aca89a8cac32ea51a93ae016a89c31fba7e2ec0ba737d800a6660f2da581559ea53638b7a4e15944a41a642aa268dc77a2278ce2a025dc419faf1a6c9db4507e
  | 5, 4 => 0xff15d40ffeef10c2feee6da1fe5aff68fcb4a9fffc6aa9cffb7a2ba6faec4754faeab5f2fae9ce3efadf2db3f6f62e09f6e21d76f5641433f510813ff44ed413f40134a4f3ef4be6f3ae21f6f2ed958df2106325f11754a2f0b5c61fefe60922ef0ecbfaee5a13feed68a0aded0d335eec473358eb4c16e9eb148793eaed42dbea383d6ee9b8f19ce8ee64eae8b4c438e7abef5ce60d5d7de6074f69e5651f56e557d045e42ea1b3e3cce8a6e35747e3e22d262ae213557ce20485fbe16093dee0953a95e067d8c0ddfb782bdd1a5b1cdb8bd585db3ec1bcd9e04c5ed9bfa223d94c32d5d86cd702d7a8203bd694f808
  | 6, 0 => 0x7c34b5d07c2ffdd07bdd11a07afc1ac0781e16d074a4fe90740f16407150b1e070bcdf006cc847a069806e10697059e067abfb70670b57b06131d1c05f3a13e05eb793805e60b3c05e5888f05c898960562d04b05167b1204f5ccde04e6bdd804bf392804a75ff3047b4428042443fa041d4e2b03d201c103c4fe9503b27b2f039f7bd2037c0f700365dd18032e490f03139dd502ffd07002eb9f1302911c0a0276915b0271765d026e0288024c628a024a0205024022630218a51f01f70d8001f06bec0192eb070140a30b011b5cc60114e53100cc52f700bf18a700a904fd00a0b27c009378fb0090f864008ae58f007821f900553534003ecdcc001e70dd
  | 6, 1 => 0xf6a17a90f30fc250efd143c0ef0fa080eda7d8e0eccb7400e8ccaab0e6cc0810e580bf10e47373f0dfa09a40debe3460de16ddb0dc001ce0da8256f0d619b900d369e9c0d261c760cf951720cbf84090cae0d710c77c3ff0c75a06b0c34ef3e0bbe54880bb787c60ba79e840b34be960b333faa0b1c62bc0b04352e0ac0be340aa1a23b0a8e186f0a8e04cd0a8775170a69a9b20a34a7db0a3092ff09fa4f0909ea6f2609d188d209a9107c0987f6570963f617096185f40943e0eb093731e7093663c8091bbb0308f52eea08c86ed508c6512708c623e008a9633a087ce0b4083e08c4080ee65a07f20b3907efbd7e07ee637707ed738707d71d6d07d03541
  | 6, 2 => 0x16261d761615b49115e6266715d1b92315a9111915a4399015a298ce15929f4915768dfc153c4ef715104edd14f1bcea14ef6c3414d9595914b197d41473f45a1462eee5145e7f4914292831142572b413dc7e0f139a8008134a6e53133da8ad132da467130cb00913025e9512fbaba112e6f40312d286a612acce7f12a155e4129ed2e5128af9ab12875f0312225305120e68741209e50111f3b8e911bab9c3119c10ab118ea7dd11701d551154fe10114476c111234486111b280210fafe6d10f7781810f400c610e6c21710b9e03310a0dc67108b30d11088a6a410847a161067e7c710229977101ec67310044b540fdf2f3b0f918fcc0f7efd4a0f6b2c8f
  | 6, 3 => 0x1cbb39bc1cacbfee1c8ec77e1c6a4d1a1c47a89d1c0075951c0015e91bf8c14f1bf38b451bd0b33f1bbcb01f1bb6c9901b78dd631b302f641aace10f1a97ec0a1a4d714c1a20665719a4c6871995aa3b197e5ef619748e70195c32831933962019326ebe1932068f192c05b619265d9f19172b3f19137adc18e0211b18c903e618b4284218aa8faa18933f1a18745a2a1872375b186b8761184636a5184383ea1831b0b4181e362d17dc2b5617b693a71798201a178402c1177c24c61752b708173fcca6173694bb171ca032170fe81716e1ca0016df315316c248a816ab8c8d16904f3f167d670d167704a7166c707b165954ef1658ec56165701d0163ee168
  | 6, 4 => 0x2374b2842315db4223153fa8230ea2762307200222fb342422da483022d8b11222b87ca422a21811228d854b225f3b7c225d280722583f37223ee6c3222b7d9f220a3b1221f40ce021e8f6e421e67e7321bc88db21a84b1b217d0c4a2177b47d2149cdac2125ca1d2118a13220c2b35620b8974120b2c56d20b0ef7c20aac1362058bd27205856de2040fb35200c227c2008394220058e8f1ff2102c1fd8981f1fb469791f8f9bdb1f625daf1f601c511f3cf6981f2dbf021f13bc761f12dfcb1f0956b41ec1db811ea9d79d1e5382d61e1805381e0b9a8c1de864821de01bef1dd9bf271db7f4151d903e931d6979321d3f40c01d0fe5cf1cdca4e31cc37e90
  | 6, 5 => 0x2a866ef82a836b2f2a7ca1412a6c3dbb2a5cb8c42a1ebc922a02e95b29ea0307298d03a429556846293c0c3329273c06291c3a2a28ebeb2e28c720e728ae58f328a847bc287e09b12873d73b285682f9285367de2851d9022809916f28087c64280302af27fefb2727e4d59527d2485227b15bb827a462b0277c494d272295a6270a56a826da533426af087626a78235269afc6a26495ce9263492802634104e261e5ff5261e04cc25fa3fed25e112cb25d3a10225b5bbe125ac1ef7255d61c4253e5595253e0ff125315e8e25268f5824df4e5224be7df3249f491f2460e3402405e1ac24035c2e23fc7f8523f5c1e923cd200823a9c780239c203f2389e042
  | 6, 6 => 0x3202b6b532008a2931c5695e31bfdf9c31b16a0b319deb2b316911f3314ff5473121cc9f30c9f7b230a05f42309ee0f73096b5ce30688ded30053a382ff7a9702fe7dae92fd7a63b2fd5cce62faa0a012f8b80652f7ad77c2f6e0ac62f675b9c2f5212f42f16dd022f1051e62ed9cfda2dd139c52daa25682d88a0c02d7859662d7167652d5462672d5003d62d27a7602d0fe29f2ce20a9e2cdff8702ccf13492cabd7592c8173da2c59ad542c4c6b372c30e9c82c2400dd2bff41ac2bf0eb492bedc5d12bae7fae2b9216c22b87d10f2b72bb042b7142512b6a39592b58ee472b48bd862b3d0ff52b074ca92aee85942aedfda82ad2ac532a9d0adb2a91145b
  | 6, 7 => 0x38ac4d61388bbe6438646d04385f4f11383942c33827a0bb3815805b37b4284537aeca81379a7acf379198f6377e5c10376c92f1374316fc372d374c371e03d43713fde13703b4ad3660cb9f3655274436513a8b35e4663f35ba2403358608af357cc8fb3551bbf73535ecd8352ca82a34ba44c634b9a36934a6d071348f34ee3474b45634702ab834439e7f3423e7b83411482a34022b7e33f6e5df33eaa4cd33d88edc33bf6f8233b2fa3d33a8c351339a36b63390e857338747d5336981e9336637133362e888335789a43355aa7d3347b365330f5bc9330827b032e69b2932c1e60632b9d0193291670632695a1e32673f913257b465324f85183215cf4f
  | 6, 8 => 0x40369948400cd12e3fefe8623fdd0eb23fc157ae3fad5d753f94fc323f82bdc33f4effe53f1e51bb3ee53e193ebad7013eb5bbdb3eb2f1ba3e5979943e58abd83e15ae2b3e04232d3da186123d80133c3d6089e83d529e1f3d48358f3d22d0e43d0af6d73ce2c1c13ccb2b353c9188d93c82c74f3c6aa0e23c68c8213c46c9e63c394efb3c08e4ba3bf830c13bcc4b8e3bc9815f3b8623143b6300903b6020723b5e83983b133ef83a9af2043a841de13a7cd14d3a2ff25539fb82ad39f7395239ec9a3e39dc546439cd1c8139ab0603399256e9394c98f739459609393d9f2139385a323921301338f1272a38e3714138e1956238c2cc7738ba984d38b74899
  | 6, 9 => 0x4690d0534688cade465ea5bc46341cd2462da7b1460fc11c45fd289445fd10c745dc9cc345d842c745c7b9c945c1aa6545b84e3845b7d27c45aa23ee45a97bc2459398b2456b3530456488d0454bf9284520fc344518ab2144997e5d446387ab4451fab2441f7bfa441e71a94418a12f440ca7bb440c880443cfd02243c241b543b89a5d43aebfc6433c81c443070dec42dbe55842ce55c142af758242ad9c65428c88344274edd64274c4fd42646155424b1022422ec18642176f784203fb8341fc2fed41fabde641eec69441db520441d31abd4192d7c0419261394190091541826078417ecd76417ae7e7413e445240c4ceba40c06ec9405e71b540410a5a
  | 6, 10 => 0x4d9f88fe4d968fc54d860ba74d5dbbb04d1ff2134d0aedbe4cce1ae64cb8dc994c9e6ed44c6bd59d4c6b89114c3f7e3f4c3f4afd4c0314bc4bf1e8a94bcefb024bcb7fa84ba9a75f4ba4493a4b69c3804b6882954b2d2a544b0b17e04ac1eb5a4a789b1f4a779d524a5cfb274a5a789b4a564bd94a2e5a264a1a721c4a135e9649f310614988209b4959a0ba49504f4649473550492f0c8848facd0148e58c7a48e063b148deb89248bd8e3f48893a7a48887538484ca3df481d910d481af571481055c2480ebcf04802432547c62a5c47c08aae4777208d47741cc44770f9be474fc3054740445a473981df4729811e4727d1dd471959e746d50fc246b8fb1e
  | 6, 11 => 0x5443f5db5443afd3542a3bbc540db02353f33c2053ed5d7f539f917d5391b86c532e86e0532b517f5327d5fe5317ee90531098e052fe7ec852f510d152adb8d252a08205528ed32c52893af35284d812527a18425260e634524084545231c4be520ac3ef51f92fcd51f1be3351e00e9e51d42d0651a8e9ea518bb232517fe6835172796751551b20510575fa51022b4350ecf8d4509b8e21508cbf0e50661d695051c214502f25e1502ad85550232617500985635005e8cb4ffc86634f7272f84f66877d4f55ace94f3ded784f24e9fd4ef5e64c4ef24a0f4ed05c6c4ec31ab64e875dd94e4cf3044e4607cb4e25968d4e1701a04ddfc48b4ddec60e4ddac321
  | 6, 12 => 0x5b9d936d5b7027a85b61bcb65b51adbc5b42fa295b141d745b094cdf5af17d9a5aeddb0b5ae27f3f5ab12b455a8a78315a7a22925a1f2c5859de2feb59cbb5ff59af2fc259816ce7596011425956dc5c595126375946330e58bdbb6f58bcfd2358afb7f358a6cb5258a3698a588ca0b8587a44755869c777581f92e0581de9ed57ee351557c11a5b57c0fe8557a5cc03576a432a575a8a8b5738c89657239f5f571d1a2057181c9a56c50c5756a0c6f6568ac96b567fd76856553f6356459d3755f2918a559543305590a3ae558acbc45585266855718200554f5f87552c75a25514371e54dfaab554b154c554b147db546f0da554592ed65451b4a55446ba03
  | 6, 13 => 0x621a315761da81d361d813c061d3c4c661be56be618a1191616e36c7615206c16136b106612d71526122b6cd611e80c9610697c260f8171b60c081b7604f137d604ea758602bb2d360214338600f93365ff2ebbb5fb4db715f90112a5f802a9b5f4b9c715f3c4d2a5f16df6a5efdfd025ef79c135edccac75ecc03995eb0fe595ea19efc5e8c49bb5e4d64dd5e48f6d45e46b5315e32992f5e257e4f5df820a75dea9a3c5da183575d7ec6a05d7c2eba5d77f8b95d4fb4c65d4107435d3edab75d3ec3d25d38838b5d2b9ecb5d2249cc5d03b9ec5d0062885cd9ab6e5cb7917b5cb4d9595caa030e5c85adc75c62b3275c59311a5c5232295c0700345bce51b9
  | 6, 14 => 0x6852f837683a68fe6834dbaf680b45e8680978ab67d59b0167cb503567c4bcd467bb5db467b86005679087c26758f86c67404c12673ecec066e58bf766e3c1f666cd97df66bf861a66b6f01266a9d518667dd08f666ecfa2666dae83666c1eae66631d846655140665fcb67365c58339657019e86532d5c364ff6e8564fbe81864f83f6464f01afc64ebaa8a64dba76264b32a6d649634f1648fa53b64539183644ce0b96440749a6424ceda641ca6dd64127b8464127297640a84c864027f2d63f0c4a263f097a363f060356365f149635e23ba635acf09635496f162facecc62dad1ba62d8cb5d62ba083162adb87e62aae37f62763da0624bc042623d605b
  | 6, 15 => 0x6f54d7166f5197c96f3d00bc6f2d74946f18f09d6f0f5a0c6efe35746ee85a2e6ed6b0c46ec8a4e26ea6c4f46e92bbc46e474c536e2d06846df72d036df6278f6ddec0f46dd9e4066dc003176d96406e6d73a2eb6d5776cf6d36bf876d293e1e6d257b046cfa36f86ce125a96ccd42b76c4f3ce16c4a54b56c1c9d8f6bf6f1036bc5949c6b85ca486b8293ac6b5825316b533cd36b3356a96b31f2bd6affa83c6acefa126ab4802b6aaf57586aac439e6a98319f6a903a936a72f2d06a6259ad6a36af796a2f83236a2bd8cb6a2477dd69b99c2a69a98e2e699c414a6996c60069904ec96971a7ac6952e3cf690544606894facf688abcda6873b16a686fcfa0
  | 6, 16 => 0x7795dfb1779262487730b82d772e3f1777274cc17720ead2771b4f4f76f1df7676d080b476bc679476766b377654fb457649e64c762e68c17626852b760b3faf75eb02bf75c71a88759c9ab2759a96567592d3497589fc35756af60a7566191c7558c2aa7552b6ee751bacca74b1b01a749cd78574297a2b741c4796741b8e62740dcbb573fbdecd73bc322073bab03573acf6ab73a1cf31739dda5f736c3eab733a9ee2731e434272ae5bbd729bb8df725b65907239e0d87212956571ef9b4771df5d1571bde0a0718454ea7166bd7e711aed5170e19daf70c472f0709b0c5170923753706a956b70458da57002a5cf6fda27d06fd531076fb38f086fa20a01
  | 6, 17 => 0x7f23df777f156da37ee191b77ed7ad337e644b9f7e62a05b7e6171097e5aa71a7e53b9357de1305b7dcde3d07dcaccc77db3402c7db1f7a47d7ce7657d71be0a7d64d0337d30b52d7d16d29a7cff77447cf246217cf225a37ced48b57cc0f2277ca423e57c93e28d7c707df47c45e5137c2cfebf7beeae977bcc9cb17bac1da57ba536437b853c6e7b7902c07b5a44e87b33819b7b32de7a7ac642f07ab6d2f37aae832a7a997eb17a98c0657a60d3047a3de39d79e2078079aa718a7998894b797cbed17936bc027932742f78fc0d5478b1fbae78a44247785bb2fa7848cf4d783e2159782f5f2278240e83780c6b7477ea519077c0243977b4cbb1779f3c15
  | 6, 18 => 0x860b8e4985f5f5f585d314d885c25d3885c1a73585a5e4408572697d854b4ff884f61eee84d9857284d33d99847bb0f28464e8e8844d273d841b180283fa920383dbe6fa837fdd698373aa1f835e6018835550748353cf198332e5ce831e706f82f225d882e30de482d62f5382c95fa182c13d1182be7ae082998c3c828ebe06827e875982708617823aa528823172d882064d6581ed05b981da787681ce0b438189692981868b4681394da98103242c80fd303d80edc0d980dba07880bc00a480accdd280a7c6db80a0215e8073565a806dc52680280d6b802690197fba106a7f79c4577f7827127f6591e87f5676647f3c50067f32b6d07f318cae7f27c679
  | 6, 19 => 0x8df8ee2a8de60a638da22c0d8da19f588d2f00158d27ff718d0408ef8cffc24c8c99972a8c9621f18c5993f18c57b53c8c5455898c302eba8c0b847c8ba2e74b8b992cb38b92ac948b8551708b1799b28b063f438afa56be8af32bff8aeb8fb88a8a19978a89ecff8a70be118a3c4d908a3672408a34f76c89f2d53c89d0a70f89ca639089bdf44c898307a0897c50e5896611f2895b52a2894b6e4e8944c89988fcfe5588db829f88c5b79a88bb197f889d87b2888a53c58889cb5a8845aef8881dc300881ae44f8819030e87f4a24f87b6ffa28755af51874bdd2a872f0dac870b0aef86fdb9b286d275a686aa4dbf86a72e3a866e39e286220869861c37dc
  | 6, 20 => 0x95b3108b95971dbc9562efe7951333b7950fa57495057dc294f2593994d893f894b7de5394a68a4394a32228948d87bb9487e91694209c3b9410c89693ff697693e2910b93e1f15993c10d6693bc3d6193aa3ff593a4b7de93840a0d9381400a938081be933a628492f6b09392e9c586929841d3928b47eb92799c5691d7f7ea91a0471591662ced914ad6cf912d5b0b90f9298090e37e1a90a75fbe9099cdd29094a642908e1f139078ad45905d5768904c0a1c9043f0bc902d5b0c90248d099016007090052df38fd9a0cf8fba84368f8b31478f7d3f358f5084198f346e288f10bdad8f0777b88f013e468ee9afce8ecbc10a8e785adc8e6adc2d8e3f9cfb
  | 6, 21 => 0x9d6407ef9d5f2b019d369ec69d2c0dc79d1dada39d0f332a9d0ea1bc9cea49f89cd7f2779cb25e1d9caac1ff9ca2f70c9ca19e4f9c94e87e9c8e737c9c8a466c9c7eb72d9c0460119bdab6f29bd087e19bbee0c09baf0b049ba8e5f99b8bfdb19b6078a69b1741f19b0a66c59ade55429abdcc269ab2f0ce9a7f2c9b9a57412b9a52978499ef1dd799a3c1fd998f883498ed966398d518d198c9960c98a7e93898561b9f9824115f98168168980f87d297ec52ef97e1941497ad41e197a78488979bac21974932629746b94c96d4415096c84add969b231f9699b8fd968d735c967355c0965d1dac96221b2196053d6d96032e1795eda7e695d47bb295b84f29
  | 6, 22 => 0xa4aec539a4862f97a46d12c9a45b87c3a44769f1a43c2b85a43a5de2a41cad35a41b8ebaa3e292d5a3c5c7bea3c19300a39632faa38993a7a3652c6ba3587f6aa3548f93a3445205a31db441a3182d24a2ee528aa2e1d9d6a2df0a0da2cdbd5fa2cbad1ca2b81134a2b342f0a2b00c8aa2916a9ea276c6ada257b43ba1e31e7ea1ca3707a198a8a1a14b3eada144aee8a13545c7a10e7a12a0d50a0ca0c54807a0a99746a09dbec3a065089fa059fd58a03c4cf6a03bbf51a0339e83a029c85e9ffc7b709faf1a6c9f90a1479f64b6dd9f55fb3b9f292c589f03f9359efa387b9ee43e419ed883209ed2a53b9e8c2bf29e8488399e5a2ad69dca71d99d6498df
  | 6, 23 => 0xab9e8267ab99d814ab95b419ab8cc1f4ab8199a3ab749516ab615dafab5b458dab4ae430ab0da61eaaf860f8aacf9c70aabd402daaa8d0e0aa7014a5aa620a34aa1d68d9aa151c64aa04b687a9fcf2fda96f4d09a9534a23a91b42f7a8fc3611a8c2d320a8aa7373a8a7e1aea8a7614ca8a5c3faa8a2458fa889de48a8552328a835cc5ca7e8ff9fa7d83ee8a79c9d6da77ccb28a768b603a7282237a712d0e4a7117f37a7115df1a707d3f6a6ec5a3ba6c6a8afa69872bda673b935a6671896a647ae63a63a829ea62929a3a616c16ea5fa2abda5e9c737a5abe4e1a59a0cb6a5915d8fa588de9ea579af68a56ad1b6a5668578a524353ba5061063a4cae444
  | 6, 24 => 0xb1a88fe8b18e9829b17a874bb140f8bab104db7cb0deee06b0cf4573b09bfe4db092519eb07f818ab07dfa26b061798eb02e7aa5b0294f6fb003c58faffd26abafde8728afc5b3fdafbcfbf5af92fbe8af7534b5af43e0bbaef03747aeecfec6aedc3d0eaedc0db4aed5a2c0aecc4595aec8a97faeb984e9aeb6bfdaaeb6a9a5ae7ddf7eae615efaae54c002adf7f64fadf58da3ade9db15add504f4adbacfb9adba198dadb731a7ad75e7d7ad695edaad52c653ad477a4aad40f3b4ad18c904ad05e47eacf05231acc5f832ac921d94ac5dbd10ac5d7629ac463922ac30b279ac251fbdac06a52eabf8294dabe4d520abde71ecabb1a6e8abad1df2aba30cfa
  | 6, 25 => 0xb7866e36b78028ddb73c469db703ac90b6b23332b69e21e9b6948d3fb68300adb655ea40b639cb35b62d37abb60f3058b5f66315b5ed3c51b5e903d1b5da9890b5c4cc29b5c2892fb5b50be0b5895fa8b57273e1b57207c5b53ea0b5b53603f6b520d360b5001c18b4d962f6b4c2784bb461afb7b45d2d0fb45c8f06b44839ffb42fd091b425a4efb413b481b40e9a47b3e6600fb3d7fc43b3cc372fb3c47262b3a5d8eeb38a9b87b3899d0bb367e07bb352f7ecb343719bb33cd739b32246f0b3120dd7b2d0d078b2c52d47b2b1c5a5b2a530cbb2a3c220b29ee532b2920f35b285a737b2751bb7b2617938b255e6e3b219bac1b1de551bb1d27a5ab1ac8a70
  | 6, 26 => 0xbdff3c05bdf8c7c7bde2bd91bdd3fb32bdce87a3bdba49dcbdad5c42bd8cc937bd5cc715bd5c2fdabd2750a1bd271bf1bd0d8c57bd0b1e0abd07c844bcf51f36bcd5b388bcc07379bcba1884bcb80fd9bcb5ee88bcad8917bca1e06fbc7fc01dbc6ed483bc4cedc4bbe2f03fbbe2b1f7bbc1cc9abbbc358dbb975e1fbb8a5aaabb5a982ebb390764bb2e3843bab386c7ba8810aeba848283ba6b11b9ba1eca39ba170c41b9fa48bfb9f63b6bb9f439cab9e8e9eab9bd0b95b998414eb9924fe4b98f61bfb98347cab95247afb94c9478b9441912b906cdecb8fc61feb8dfa86cb8cb6887b8c13976b8b92e7db8b29ae0b7f7e682b7e82a5eb7d4727fb7c04479
  | 6, 27 => 0xc67ef0fac62f3ba3c625a3fbc5fd5e6bc5d067fbc5bbf161c58ac3d0c579deedc5605555c51d0ad2c4e091ebc49c84c8c48b5772c45f87a5c45ac750c43a6b55c43408efc3d2b8d9c3ca524ec3c4a733c306a57cc2d5330bc2d474bfc2d25b13c2aec132c2621cf6c2211295c20f8903c1f2a3d0c1b47ffbc19b6e3ac19b3599c18ebd4dc13a25a1c1397415c13773c7c1273639c125c4ecc1198459c10ba09ac10a6516c0e006a9c0d558e9c0c75893c09e85b0c0454128c021bcacbfdf7711bfa92188bfa607efbf9710e8bf89c7f4bf8876c4bf80a1adbf77be0bbf3fcb31bea15291be868541be5f9947be4bdf3dbe3bf042be35607dbe355145be20e5a4
  | 6, 28 => 0xce5f892cce46ef54ce31aa4fce23be86ce0f5a88cde5946dcdc1244fcda92b94cd830333cd62da35cd545de8cd278ba9cd1f1f5dcd187533ccec3d11cce2b61bccbfbd9ccc95dbeacc6212a9cc2be02acc28b9decbd50980cbcceea3cb8111c2cb78c7becb4ae5bbcb0fec2dcad7f953cacca314cab7206bcaa07bf8ca944bc9ca83a4f0ca58b31cca4d68ceca1b1d52ca060e54c9da893fc9d2b41ac9cf444bc9ca7c80c9b8048fc96ae94ac943a257c8bf4a13c8a2587dc84f7c77c83b95c5c82e19a3c815d2aac7fe57b3c7ccf7edc7c8333bc7b27ca5c7adf1c2c7898470c7780460c75974f2c7419d88c6f1230ac6f04243c6a29112c69d2563c683e0d0
  | 6, 29 => 0xd474a404d42f64bed403029ad3e75d50d3c5148ad3be84d4d3afe977d384532ad36fd207d36c43dcd34eae01d34ad63ed3315ec6d31de940d3104a6ad2e64723d2cec7d8d2ac726bd2a3a735d29c529ad28cc3dad27943b6d26b0923d265ad03d22f524ad201b7b3d1fe53fdd1c769c5d17399fcd169122dd131b6ccd11892ced1085540d0fb3992d0f0515cd0dbc648d0c6aab8d0bd0dd6d0b8f12ad0b8c8bad0a46cc1d09da2d2d092831cd07870dcd0601488d01c3fc4d011d034d010df88d00e6417cff63be4cff5ed26cff1166dcfd29977cfa7cbebcfa2773acf879184cf7c362ccf59ae74cf35215bcf289d6ccf1f0be2cf16e621cec12afdceb194e3
  | 6, 30 => 0xdd580b4fdd47f56bdd0f173cdcfa55fcdcdda845dccce8b7dcc9e4eedc98ccdfdc88e62ddc7f4948dc715342dc39a2fcdc30a60ddc24626edbe06c38db942391db6e146fdb3ec1bcdb3264eddb247806db0d3fefdac430c8dac1edd0da9cfcb8da801d9fda720627da42f8e7da4211d3da2e87d5da096f7fda05501eda010b0ad9f9fb5ad9aaca19d9690f65d95ea688d95c6d8cd8dfdd57d8437340d83bcf6bd8278c8ad80d9f2bd7eecd68d7c3da68d78e4bb0d78489b0d76e469ad76d37a2d7533556d711ae94d6f81dd1d6c2e0b8d66dae59d60edd4ad5ea8e83d5acb028d5a1d9ddd52db7e1d513cb52d50e3732d4ceafb3d4a0f089d4919ab1d489cafd
  | 6, 31 => 0xe59b1a55e5978f0ee58c9a4de56e9872e55a38fee5553262e54ede62e546cfc1e518ae0de5144f7ce50b0adae4fb5c23e4f01c57e47fe864e4092dade3f0eb6ee3dba162e3d70c28e3bfbaace3b4cc23e39955eee37a1297e37515e6e36c97b7e36b6649e3311f07e30ec03fe30d0481e2edcfade2ccb9f8e29fc5e8e27a972be25f0387e2556001e2297adce22766ede1fd7feee1bf2fc6e1a70b6ce175b772e168c071e16093dee15ddf75e1373dd0e12b8cdfe121cba5e11d910ae105e9d6e1014f7ae0daa5cae0b33483e0a68e5bdfcd501ddf826da6df311a32df0cf98fdeeaa3cadee6e14cdeddbc76dec927b6de167681de0f2106ddbeb381ddb0e43d
  | 6, 32 => 0xec79557aec6ff602ec6c1483ec45b233ec2d5ad0ec0790f8ebe2c270ebae6c6feb9cda82eb8f244feb8c0fc8eb8b688eeb4ef913eb479d66eb45ff38eb1d8e30eb01a236eb0159a4eab7ba79eab41c07eaa527b1ea9cd666ea7e1bbfea450f7dea40328fe9e2faebe9dbd2e5e9d812b5e9d2dd78e9c387a1e9af4e95e98c9989e98c2e1ae989b504e986d3dae97a4475e94a2e6ce9202ebbe8a7455ee84922d8e81c2702e7f60c43e7ee3a87e7d792eae7ce8793e7abef5ce7a6d6ebe7a1f8e8e7964c7ee7943618e78a9293e77c6697e7772d12e7107349e7099d3fe6ef03d2e6e1595ce6e048eae661c415e6527f1ce5b9278ae5b0bb48e5a52d51e5a19da1
  | 6, 33 => 0xf2a1cb61f28fbd76f2726e46f23f7728f2091c83f1db75f1f1d39cfff19c1916f16bc40ef159ac1ff1419069f1223001f109580ff102adcdf0f18f84f0de1869f0cf07ccf0c1c55bf0b5c61ff0af3669f06aa0adf05c27eaf05b5b60f0173cb9f00d6d91f008146aeffef20befb35c0cefb15abdef9917deef7a1769ef556fb2ef522ee2ef3f64c0ef17d598eed9381ceec80053eea86195eea6ee61ee947181ee915e4fee8e904dee894bbfee828bceee138399edfe663fedfe0ea2edf3b601edd5c110edb81ea0edb36c6aeda9a2bfed88b1e2ed6b46b5ed636947ed5f52a0ed575de8ed44c8b2ed260e88ed2150faecf627eeecf26ce9ece0d73dec8745d9
  | 6, 34 => 0xfa5536affa1c3375f9e83ecaf99f9daaf9963cc4f97145d3f96b82d7f94acfaef8eb9f0cf8e255aaf8ce20e3f87d7e56f86d3cb7f8082424f7cea2a5f7b91b0ef7b59f11f754f52af748f1cef73eceeaf7343debf6f76de2f6a9ce73f6a8dcd5f6a674daf696a3a0f64991f0f605d4e3f5fe9b0ef5b63284f5832ea4f57474dff570a786f56a42d4f55cb6a8f5365169f53424d5f52b20adf524d58ef4f9ac82f4e68566f4c82c48f4b126c9f49d0d12f485a3c2f45b7a25f44dd49bf4225926f421cbc3f41049c8f3fea60af3abf221f3a7362bf393c881f384be11f382afe5f3755280f3672836f35e5feef35d75f8f338db66f30843bff2bc0c90f2b654ee
  | 6, 35 => 0xfffd1545ffe602bdff8a7602ff334de9ff0e4087feff5658fefd66e5feeb9839feb24f5cfeae66dcfe88033cfe7da65bfe597206fe2195f3fe1717b8fe07cd27fdfc10d5fdfa08a7fdf2010ffdeac2f9fdaefc54fdaa5f26fd9e631efd73a413fd5ee39dfd5cbfb7fd205d48fd0adca6fcdeedd5fcc4b221fca4f3f1fca2bf87fc9593f5fc4d9efefc2e2d00fbe1474afbc876c3fba8cb56fb9e6516fb8ba988fb8694d5fb6d2ecffb502ad1fb3356d3fb2f6e18fae54147fad3ffe0fa5b731cfa55e754
  | 7, 0 => 0x483261b047e8d15047b87d10463370a041cbc31040dd74d0405c0820400d1a603f17de203ef618d03e863b503dc30aa03bc375b03ad58cf03a7a7ad039a82b7035871b4034befb90335143e0334891e032ca92b03255ed002fbbdeb02d3625402d338cd02ac972802a4c08f02a36d9d028e4848027b432e0265ec62024fff2202428f47023de7c8022109190214279f0212a70a01d838ff01c3b20001bc27bb01b6da5601a5ef4301997a05018e690b0183aeef016df370016d7b82015f4010013a8fc7012e2fd601271ba701189fc600fb7f9100d64fc300d0a89800bec91200bcc88900868fed00851c91008025c0007991eb0058a110002f4827001528ba
  | 7, 1 => 0x88761bb0883b66b0881fcf5087d45640875ae100869cb9a0853dc11082b9e3d0821c88008165c680814753607f8a01807e5086e07d71d6d07ce1bcb07c8d1c207c3669907b90d8107a1618d0798ef0d07983db6074e4e6b074e33b207493bb1073325e0071ebcc6071e8afe06fb16ef06f03fa606e0c14b06dc1cba06d6f34b06d1977a06d133fa06c2272c06a2a037069d9d16068d4b130674bcee0672c3e80670b57b0630021d062c153d0620bd3c0602652505d92bc005b2eac505ab6a77059828200581b0c6055450540551f2ae0544cdf6050cdc2204fa6d9d04e70ca904e13ce004d4175504cdd4b004ba5af104b7811a04b1bc0e04a75ff30499b2c1
  | 7, 2 => 0xc26e5a30c1f09b30c1de1fe0c122fbe0c11c00d0bfacb4f0be15d200bb7eabe0baeb4de0ba8a9e60b70e1e80b5d6d290b54f62b0b4d58720b4b37440b2d9dd90b2837460b2284d00b0d46330afaed940ae4e73e0ad79ab60accf95f0acbc8520ac0be340ab3f5760ab116ce0a9cd3050a75aa570a69afb90a5db90d0a58eb470a51d1c70a4a18090a3a77c00a2a7b3c0a28d6d90a2632930a1c88f40a0778440a0395700a0328840a01adfb09de1ff009dbbd9309ca1cde09c9466809bde8e109baeccb09a5fecf09a2b5fc097f42550975e90a0971ca1b09646595096393df095537f9094b9571094879c80931d26309313f1d08de080308c04d1d08ae6dda
  | 7, 3 => 0xfe9b4720fe704c20fe3bfab0fd8b3870fb89c5c0fb172a50fb14d190f9f8c4e0f7d0cdf0f747f2a0f713d840f5e8c8c0f4449ac0f3fbb250f27162b0f1d478a0f117fea0efe0b3a0ee9a55c0ed4fd100ebe706e0eb8509e0e96cbe60e7b5b730e7ab3440e66fc050e66817f0e61175a0e5b61820e5684bd0e4dee2b0e499dbe0e4468b30e41de8b0e2bde830e1170b10e0b84730de4b7ee0dda55010dd6cf3b0dd10bb00dd0f89d0daeef0b0d98f2ff0d8f47a80d709ee30d6a41550d39b4950d31a8270d23ea8c0d17b2ad0d0bf7290cfdf2310cd9171b0cbd1e1e0cbb9b490cb2e1170cac17b70c8fcf4b0c7e4ac30c76b2fc0c5be1980c3025590c2ff16d
  | 7, 4 => 0x141f8fdd141e21831405c61e14036ef613fda56313f695b113f1ce0f13eef65413ec0a3313e81e5613b4922613ac2e7a138eec7e1383ce791357233a134ffb8f1345c7c5133bd6551332ca01131952a212e220cf12d14cd91289117b1288b04612848f6012819f61127d3d8e12724f811255565b1247edcd1229b727122211aa1218d9d311e861ff11c9fc59119bc9621182c6e9117527941158bc8d1157a490114ab62b114476c1113c00b6112ec5f5112034611117f300110addc8110084d010fa62a910f9c29310f945ef10f7781810c9a57610b47c75108d2ef0108cbea210873aff1082e40b107932a41068fb731055396f103db4241002d8c10feeb0ce
  | 7, 5 => 0x18973bc018786d7f18437671182f78b5181f27cb180bfcf817e67a9117bc20f017aaac9617a447ba1798af2817919cb6177dd0c81769b9701751b7921747ce401740cf13173d5ee0173b2ce517345874172babbb172a701e170706f51702826616f761a716e6092016c879a316c7550716c4ecbb16a13f01169ad4dc1674e95d165bdebe165a2db31656f99b1635ced615f03c1c15e6d93415e3d4b915a0920d159e41e5159b56a6159b4cde15907a511585b988158342ca15613a26154ef378152b3c7115214b7915142e7a14ec65cd14dd730214b7c4bd14a47329149a4ea114887efa146907d91468ad32145be6f1145317e4144955d91430c3c81425a526
  | 7, 6 => 0x1be8573c1bdb1f341bd07d241bc15bcf1bb8628c1b9b06e31b92f38f1b699e021b67bfdb1b60776d1b5aa7ce1b4bbe1f1b2cda2e1b28af1a1b1cf3f91b1a2c101b01564c1af0de741ad576b71acbd2a21aa2be9c1aa077081a9e9baf1a939d131a90886e1a7cb64b1a507ec01a35d2ba1a28899f1a2448241a0a201f19f944a419ed676819e4b47719dee4d419cbcff719ba77fe19a909b8198257a3197b0f9f1972931919728323196c97d4196926bf1968ee0f195e48381959aaec1954cdfe194efd8319324a89192783c21914119e18ff269618f4e10a18f4153718ceb74518cd0d0118bc18ae18b4aa2b18b4284218a9974318a064fc189eabce189a75c2
  | 7, 7 => 0x20b6d82820b45b6820b14afe20a37ff7209ff89c208cb324206d00e3204cfb9c202b40b220067cd62000ab531ff253b41fe31a881fdaa3d31fcef5c61fc882a41facd7a31fa9b9161f904b671f62f7711f5c9dfd1f2f304f1f25c4b81f17eaae1f13bc761f1122261ed2190f1ec8b1a91e9a33da1e95b6a01e6345d71e56cbc31e52b2131e3063461e278f571e1b2e8b1df4fadf1df400891de01bef1dd64f881dd645d51dca328c1daf8ff81da3b7e81d7fe65b1d7ca4c81d6ae7741d64beba1d5a1b4b1d31e2031cf060ab1ccab0341cad9e801ca711891c9476741c92106b1c703f311c6519fb1c1695531c166f5f1c146a841c0dc0af1c02e4e51bf4b44a
  | 7, 8 => 0x25b3bde225a5bd03259f1f6f2599745a25836aef2579079a2566d73a255eaa5025492096253426f524fa72c024eee44c24ec528724c4815c2485e17f245c944923efb98523dcc04023bd592723aa13392399309c2371f15e236bcd4e2363757d23457a6623450ca42313969e22fac33322b0f35f22804cc5227a492c227475ac225f9e29224e6b1f2245a645223e9b96222383cc22158096220099e721f5914321da66e821cfe53d21cf548b21cdfa6821cd4f7721a80e76218a645621701c6821677a512161cccc2156469b215309fc213b82992132b0a6212bd532212934402125b16721237ca42112506520e5768320dcd89d20dc7ec920da045020c17f32
  | 7, 9 => 0x296764912960f3fd293e105d293af780293859352935e746292ef6f6292d555f290a690b290449ee28f432d328f2496d28d62a6228ca102528c3a7c328992b9b28874da7287632fc28707047286f8452286eb3dd2862de56284c4ca3284a95c8283f1c4d283bdc1f282ec36b282945f9281ba949281a6ae62817f98f28141b2727e8176527e1101527d6774d27b4731127af0de92794709c27872db92773e486272db5f02726dd47270d81782709b68a26e2372a26d4f3d326d06c1026be9d0426bb68d426b6092926b4857e267008bf26385dd6262b00a1262615ab26144d362613d64725fd7cc625f87f7325f197ff25ea529125e713c925e5b38a25c57f88
  | 7, 10 => 0x2dadaeb82da71c4d2d9b9f0a2d918fad2d272de02cfda1512cfd4cb22cf191502ceb381e2cd598532cd48a3e2cc710002ca5acfa2ca409f32ca3a4102ca0cd432c93efd32c79ea952c60eef42c59ad542c1b9ea82c13baf12c05dd8b2be357312bdf030a2bd487d02bd221472bd14d9c2bc312f32ba509aa2b8818f22b55b7142b3e9fc02b3d17b42b39139e2b351a482b32ee6b2b32a9b92b3290202b28e70a2b2189222b1635bb2b1178802aff1c0f2aecf3e82ae3339f2adb479b2ada82fe2ac991032ab0e0152aa950482aa5cfd32a9e670e2a7f6c962a71ab6e2a6a88422a5f79ad2a5af2ea29fa197129e3d32f29bfe79b29adcfb3297cc0d4297400f8
  | 7, 11 => 0x313cdbbc31177c4e311656bb3107d3ae3106e92430f9ec0330efd47d30dd2abe30dac11430da716d30b5147d30af0b2730a3e24930a120d93092a0e2308ead5a306db3a43052315230341d6c3033c9c6303247ff302f8f99302a0ae33010a8082ff3f7d72ff39f242fef0ce12fe93fb52fdd446c2fd893442fcef3112fcb51632fb4080e2faa7f832f9ebac62f8af3d52f66b7c92f52df4e2f4c62252f3d7c162f29fa1f2f27a1862f2664432f11aa292ef501342ef118992ee6a1a12ee11b4d2ed45b9f2ecb96122ea3657f2ea2512b2e8cc1e52e5eae5a2e46958b2e36b4d12e2cb24b2e1f778a2e1d68462e1add622e11824d2ddbe4da2dd5e4112dba570b
  | 7, 12 => 0x353ffe89353cf1b335389f973537b5be3535d36d3532e67c350fd960350e8fef350e8d43350939373502d30834ea9d8534d143a234c8134534c730bd34c4dcdf34aeaf2434aa393b34a7d0ef3472477e3465f32b34647388345a0b9134493dfd343c575b34337f783404b55233f8bf9833f8b6f933df7b7b33d9a15133d8322e33ab9821338c9ad2338b14573380e31e3345b80a333fecef3331e99a3326806b33102a5c32f1e17832dfb21b32d4864e32c69f3432c2068732be679b32b9d019328ac9b632887c6f3278a3aa3276ea7c324b5796322dd4a83228d067321a0be2321767923206fa0832008a2931bdaf9d31b92a0631b6789e319d211d313eddd2
  | 7, 13 => 0x3918d8383909eeaf38f9f1d038f0c1d438df448338de45a838c12eb938af98d738aaebca3899b8e13893beba387cf5323865c14c3839e4303837a20038326dc1382d8f77382ce5f438276118381d8bc33816f1a838069b7a3805db1037ffac0737f723b837f131a537ec5dff37e65f7c37e20651378e7fbd3781b790376a4f69375280fc374bf4fe37373b89372daeab371be0213705812c36fb12e036f8386a36f7f7a036dee19f36cc818736817d76368109a136727dff364f09f0364c80133622fc1e3620a03035ddd68935dcb22735db239335d968a535ccf2f8359b187d35937adb35907712358f846f35895b04355a85df3551a029355110283545db6c
  | 7, 14 => 0x3c8345b73c7eb0e93c7bdb083c6f81ec3c6977bf3c5fea2a3c5cd0913c4dd98a3c4249073c394efb3c08061b3c05e1c63bfcc4b43bfa67973bf1c79d3bed92613bda66c43bd58c493bd23dc43bc9815f3bc2caa43bb88a8e3ba453603b6671ed3b62a3043b4f29b83b43414d3b356e2e3b27d3a13b1fa0fa3b0bddbf3b0b4b273b02a7df3ae628293ad8ad553aca73853ac456db3ac228413ab715e43aa265f23a99cd023a9985f63a987e5d3a95300d3a9050163a8e31643a8927f03a8916763a87e35f3a7c283e3a7a6f103a6372fa3a57ddc13a5731083a498e253a1fbb533a1a85c33a12271c3a046aa139bb472c39737e13395184ae3924d043391bb15d
  | 7, 15 => 0x403b7535402dd2d040157749400ec3273ff414543fe16c1f3fbcee743faaa6243f9fabee3f775e1d3f66d0453f6527fd3f633f803f25e83c3ef1fe203ee040cc3eadf8b13e9e9afd3e9204e53e77a65a3e6b2c483e686bb03e682fc53e51fe3b3e4fe5173e41d5433e4191e33e4085f23e40098c3e3ebb453e354ada3e2a98cc3e297faf3e2424c43e22f7d83e1439d73e066e433de6cc3b3ddfa6723dd32e263dccbcab3dc8296e3dc651123db2a2c53d6f2a1f3d6b71c53d5db2783d52ecef3d4d45463d4d12c53d4cb9023d481cb73d3209773d1bf2473d1bc8603ceaa2313cdef75a3cd921923cccbe0b3cc98e253cc208833ca51e343ca233863c83af33
  | 7, 16 => 0x43cb05f943c11da543bdd24743a70ae543a00a7f438ad9ee43860e61436bb9d543546aa6434d002343473b064345c110433fa33f4334b31c432efcf8432b8d264310887542f9159c42f8136942d4ec9142c2e90642bf2704429bb670428a25ef4266f78e4262b017425e207a425bc251424c735b423f8f0e4234b3324222f01b42201a8e41eec1fc41df900c41deef1b41d36a5541d3439141c7939f41c764f341c7521f4194b895418491fc417ae7e7416690f741588a44414df177413841894133469f412502c440ffb32940fdf0b840fd5c8940f552d240e28a1e40cbd03b40ba3bb340b7d67f40b2af9340811af0407c31f5406eef1240587af640557fc2
  | 7, 17 => 0x472fea27472f52ce471113ed4702e8f446fe581246f3f1d646da15bd46d9577146d7173946cfadf846c815c946bc259e46b0993046a5aa9346a52725465917304628e1604627e0b84626ec01462698db461efa18461df00c45f4fb8345eb319d45e8d46945e428f445d63c9845cc1261459ded53459b34fa456f150e45662134455b3336453c02594537953245256a4c4516de6e4512459e450d58f645075e8144efaef644e3171544cb9f1544a1a48b44936abb448ccb03448b58424488eff64477af8f446a564444637b7c445383ff444e18914449381c443d7724443651f8442c5ec64420d4f7441fad5c441e71a943f68b4643e8b28943db200343ce55d0
  | 7, 18 => 0x4b12ef354b0138bf4af605bc4aee95694ae809a44acc8af24ac8aedb4ac781234abe4a084aa4504e4aa208154a9c955e4a8e4a264a8332e94a7942af4a74d1b44a4f72b44a4cd7ba4a4cbebc4a4a12264a43d3284a0a94454a04c69849d837ae49c649e849c16cfa499f41ff4985e5aa497e8ab74971e1ec496f5b4949693c0a495faea7495d70bd4926b5104923bd0d491a095848e1bced48d61d9e4887d5014886e2c2488041ea486b9cc54864ec2d4861424c485a83124834237e4833548e4831b49d481af5714804f0f947f98a4a47ef23c547d9b37e47b9f59247a969a64798a9824795b3e1479295b9478cd288478a6e5d47836bb6477294e6474c113d
  | 7, 19 => 0x4ee201a54ec129fe4eba17464eabf50f4eaa1ddc4e8a2c674e8393474e83672f4e77288f4e5aaf8b4e5a8cf94e40162e4e3c11704e3913c14e31041e4e2e2ce84e2130b14e1aa7d54e1701a04e10be834df6cd324df64e9c4def43ed4dd683584dc251814daa25224da171e74d9deeb74d92e82d4d7b070d4d70021b4d4c34e14d24cf014d20604a4d2037214d1a63024d10dd8a4d0e53624cfebf194ce69ba94cc68be54cbeda754cacc4fc4caa099a4c8b8f134c8b36134c7de44c4c7ba56a4c56410d4c36b62c4c24813e4c1021324bfbeabe4bef9b8c4bed02054b9779ef4b7cf24e4b5cde484b4480574b3efbe14b36c4a04b3060ba4b2460544b21817a
  | 7, 20 => 0x533d603a533c8eaa53272c7c52f219fd52c780f052c2c98152bf5a8352bc8da352996d675277ab615270ec6c526f455b5260e634525ccee85254c43952368d01522087b8521f743d521771ed520b52db520a8f8352084b2c51fb892b51db4f1a51cea8ce51c75d8e51c60701515e990d5158431f515565325148472e513f899f512fe88d511f635951004d2d50fc017750f4e59f50f4996050ebe3bd50dee51150ceb64850bc413850b00b3f50a37433509f8ca3506ea1c950654a6a5047ce8950429db5500d7a315008758d5000697a4ffb3acc4fc4320d4fbcef414fb750c94fb442e04fa4e9104f85907a4f7f31fe4f47ef4c4f1c75a54f06e9054ee8180e
  | 7, 21 => 0x56abf8c156a201825695158656713ef956590b9556572be5563a3637562c1268562b44765618d38c560989cd55fd98a955f8209255eaa36555e7a0d655dcb79c55d9162255cf64e955ca845455c4e1f455abb408559b095255825803557cecda557784d6555672e15551391855440dc2553eb09b5539a68b552853955520f179550315c654f2320954d7e45d548c96bc5478803b5477e0bf5466d4b05457235754566bc65438ec19542a9fec541d2f8754127610540bc72854062c3953f8e5f453efc38753e8bcd953dc75bd53c3388e539e25065396465d5394105e5391b86c538b28a7538785705375f2bd5363e99753623069535d66b75356191253471fa9
  | 7, 22 => 0x5b10def85b04eb6c5aedf30a5aec2af05aeb2e685add230d5aca5d735ac4f8ad5abecab35ab8a9c85ab2002b5a9cf1fb5a96d7c95a799ce85a6e251a5a69b42a5a656b815a64b4d15a5fdbb45a1effc55a046b265a03245a59e37c0159d88ff459ce8f2059c482ae59a6b3dd599470e75992e51b598f6cca5928ae075922191e58e56cdb58c2ef5958b5a95e58b4e6fe58acce9758ac94e158a7d3995892b2f5588e5464588a36915874373a5873135658612ef158543af7581f15af580cf40057db40a857c93faa57c5e87c57bd1bb1578e7901576f9c4a5768e8df57607d9f57520b7f572f6f4b5710d06857106ce85700742756f51c3656f3747f56b1551d
  | 7, 23 => 0x5fafd7225fae7b465faaa4325f83829a5f66e6445f4fede05f4dc09b5f1e84675f16df6a5f13a1b05f112ad15f043c6c5f029dc15f00935f5ef22cfa5ee0e9d25edd0b6a5ed1d7c75e89062b5e7bfcba5e56d6675e4217635e214a9c5e0ae56f5e0044cb5df820a75db7a25f5dad314a5d995c535d97f1e35d89a8245d6df2175d6c25365d541fdd5d470a605d4631575d317bad5d1850095d1815015d03b9ec5d017f515cdb71ab5cb8336e5c8704475c7c04cf5c5f9ddf5c5b81815c46243c5c3be2e65c2749f15c1281dd5c02f2fd5bf2c8fc5bef74535be7e2d45be069235b8a7ede5b7810a35b758b0b5b7034a45b60eb4b5b4c7f215b1b4a615b176020
  | 7, 24 => 0x63629167635d681d6354dce7633cbe4b632d205c632afeaa6325ca3562e9c1c962ddcc1362d8cb5d62ce0a6862bc2e5c62b4f35b62a89ff762a26b28628c736e628be68f627dde34626edda76245d4796242053b623567bb623465e06205d8836202dc1a61cd3b2561bfce0461a87c9561a590746197ab8e6184e8be616dfee3616d20b061597ca761546abb613ba4ef6136b1066122b6cd611c2717610981d060fb4c5660d9c79e60d9641e60ce7e4960c4593d60b6159e60a817b6609ba7106098d66d608f01096088d7de605ea91860566de5602bde88601d50b960140768600403e25ffed7895ff7d54a5fef18d95fe54eea5fdec53c5fcd3a315fb39a9b
  | 7, 25 => 0x66eca4bb66e46e6666e1473f66e08ffe66e015ce66c0728d66af1a9a66ae5133668c7880667cc29c66759eef667312616658320f664a2e4d6637744d6634b8176625159d6616fde36607f87a6602245b65f89ee365f614bb65f1537665e5a9e965df9c0165dd7ad365dc67c365c6cf3365b0da0a65a87a3565a37f6d65948655658fd573657bce9e6564da55655c4e5a651e778565157657650c780064e3ac1764d9641d64a5032964a45650648ae9856465e931645a01eb6432ab60642e62b76409de1f63e93c5863d803d463d45e7463d1e19963cfcafd63cb509c63a5592a639e8896639d7a816397fc7263965c286387727963875058636b3682636a2e8a
  | 7, 26 => 0x6a4b76f66a38ec4f6a17c7b06a0b08e569f45ddb69da458569d7167669c0cc8069be6e3d69be0a3c69bc6b2669ba488d69a7bc7269a3c379699d8126699a193f69904ec9698f8f77697828dc69658b74694c79d0693e0e7b68f036e668e5b1bd68e2fc2568e057d568c5faea68c3f13e68bee2ec68badc8d68a3fc9b689eda766893050568832f496873b16a686021f668571614685576ae6821124f67f8c41b67e36ec267d44f0c67d1992867cfd96767ac52be679e3ab8679c4559679b211f6793ee4667851a7467833bf867700b0d676e5419676ae4a9673d759c672c09646722ad0067103ec56708f20a67079bf066fc2b5266f88ce066f87fdc66f41fba
  | 7, 27 => 0x6edb83966ecf3bf56ec662b46eaca34d6e9f61156e9604b16e7696f56e3433cd6e22d0096e0cd92a6df1abd96df0fec26d8dd8eb6d7663b46d71deff6d5f535e6d567dbe6d1c7db26d1b550a6d19a2926d0d50876d041d796cf10f6b6cdf4af96cd1684b6cca26066cc833996c85efd36c7692176c453e1d6c2278c76c0ecbaf6bee9c076bd9db566bcc8d236bc738476bb38dc86ba8875c6ba0ff156b9d21576b9ca6a46b8cbb396b8495886b7a5d706b58ac7e6b3af8516b36f6196b3017626b2864856b13a18c6b0e7ff16affa83c6af00c856aefe1a56aeaffb16ae8dddb6ad963c86acefa126ac987926ac5e7666aa9d6126a876f156a6c21046a5f3893
  | 7, 28 => 0x72800926727aff8b726581d4723aa9bd722f6230721819fb721801ef7216aeb771d3a02871cfa26f71c71b6c71afb55271817b4e715adeae71541dde7152b6dd7133dbdf7124adf0711d249a7115b6e971155ac47114f9d6711403f871045df270e8ab9670e7cc5070e3dc6970db175f70cf852b70cd5ae470cd1cdf70cbec12708c39527084376f70827fab706ce156704b18027045b5c470397887703930d6702a5c3b7019dcc170176ec06fec830e6fe1c87b6fd024f66fc2e2136fb2fb396fa672096f9d17036f9bd6eb6f74ddbb6f696a4a6f68f40b6f658ee36f5dcd2d6f2eb18f6f2bb2e66f21cbf56f1f7e7a6f0dabec6f0092436ee55b736edfe1eb
  | 7, 29 => 0x768fb0a376883f0f767f0fcb766a83c4765f42f576539f5e7629f688761777c4760b277675e8794b75651cdf7563c628755e1631753745407526b5217509867074f90e9874f44fdf74e4351074dd2a1a74ce106174c6a80d748985367480d24774783f0474587c4e74391d8f74381a6274252e8274220b9a7413256c741250437406ac8e7404923d73f5978c73ef01f073e5a4f873e47c1573e0be0473d1733373ab9a87739d6ef2739605b47394312f738a87c77384b35473833fc37374c7f87370e283736b23c97366785c73536d5d734c9f767334bc72732cb95173286417732194cf73205d7b731e9980731d845a73047aea72eae5b3729b2e077293407a
  | 7, 30 => 0x7a7531077a5ac6337a5716df7a552bc07a3e79807a2366487a1b9e8f7a129f107a0eacfa79fad49979e2d3f779d94eb879d725ea79d5350479c3821679a3547679881156797b37ee796d3e7d796641d97964ce21796200be795af538790df74a790cff8978ebe05e78de9bf378cd0efa78c6869578a5067d788b8d8b78823c8a7881ab04787b3073787867b8786dfc597860e639785efbe7783581f47811be4a780ce79c780bf53677f91bf477ee46d777e54d0f77e1ca6377df76e277dbdffd77cbd18277c666a777b0dc8e77ad67967788167f77496a09773d6e7877397528771e7005770282c076e6e41a76d0c1e376cc466276abcfae76a6eed276a6ae13
  | 7, 31 => 0x7f2d59fd7f2ae24b7f21f4997f18940b7f01891c7ee672bb7ec9c7b37eb814087e84a2407e66fa527e5eb0787e4f9cb67e4c27237e387f3f7e151cff7df065657def11c17dc78b817dc5ab7f7daf3cfa7da992dd7d6e9ad67d521e6b7d4daa8a7d3d4d077d30ca3e7d15484b7d0c8cbb7cf4097c7ce0aeae7cd7e9d47ccb306a7cb55eb97cb311f57ca027e27c9fbb307c9f7e7c7c9266867c91203a7c2e85b57c2b04cc7c1ebfe47be0e8de7bde17317bd8a2127bd6da417ba3efb57b8acdea7b594b057b58a2cc7b3657e27b3164647b30c5ce7b28e4477ae0b4217ada9cf67acc1eb87ac9b1e87ac3e1087ac2d0767abc8b8c7a9eb29b7a9de2df7a94e348
  | 7, 32 => 0x82e41c9182cc028f82c8163082b7dc9882b6236a82b0af5c828f7dcb828ac9e3827719248263bf7c8261573082578df58236f38f8200dc4781e1d7e681c6ac1d81b73e0d819c32b281975c2381957b35818f5ddd81741dcb816cf5d781573a698157242d815313728130b34b8106891181058fbb80fac72880f16ac480ea1d7680c5473880c5100980b8c97c80a7a2398073565a806fd193806943d180515383803070bd8024bba780245b5780184bef7ff6ec087fefa5537fe6321c7fe3ecab7fda735e7fd996ed7fcc2fbf7fc851577fc080497fa7ba997f9ad7a77f8e9d3a7f89bf0c7f8349fe7f7439d97f6c93bd7f580eae7f5150ba7f4a638f7f348d08
  | 7, 33 => 0x86aa4815869dc0c1868c39b5866c953e86691f18865fd91e864f2f8686485c5286355d73861b739b861a5c81860c2be6860b8e498604fe9385ed815585d674c385c3ded685a0aa69858d52c2857f37778577d8858574e55285721f6a8568cd8f85646c2b8521cc8f85203f788515b8cd850cdfae85079a6384fc086f84eb872d84cdc56e84c8f40284bfbd7584b77d6d84b1beab84a52c1984952cea8467a9d18455f6958453f5e784430e138432d450841b456684135e958401ad4183facee083cbd3c08394a9d483729ffd8371228883665084835dc67583597bf78339f19c83324e8f8320ada88315c73283079e278302b3d682ff6ae982f798d582f1d069
  | 7, 34 => 0x8b33bd8c8b2d69678b1b39fd8b04dcb88ae6b1a68ae474e18ae2f1388ac81dad8ac1d3288abc62618aa2abe88a89ecff8a7a9db88a65435c8a3c4d908a323b078a30541f8a3041e58a201d6f8a0a542789fc41b189fbcf4889fb74e689f3be1789dea0d689dcda8889d2343189cb9dc289bf680789bc3dae89934ba9898c341e8967b2fd89542e5b8945ac3a892619068925f415891c294588faaf9088ed4dd988ed27e288ddb23a88d4431e88c3bb4f88b6d63c88b42818885bec338856635b8844fe928833f5518827a7ae87f329e787e8539c87de143587c93d7087886c4b8778d808875e584e873f2a05873c288b87051ef086f9c17486bb989c86acb061
  | 7, 35 => 0x8fca94378fb6970b8fa4fb548f98755c8f8b65ae8f7647628f533e868f482ead8f40cfbb8f3b16a08f3a6c4f8f2f8aec8f215ec08f0fb9c38f088a868ef536da8ef342fb8ec614628ec451bd8ec351418eae40748e6e234f8e5910f58e46ca478e3d634f8e29d7d78e26e5f78e24afd38e1d627c8dff31bb8db48e2e8daac9688d94caf68d9225708d7aed198d7869e68d53e0eb8d3a19be8d389cbb8d38719f8d209db58d145d498d0b17a98cfa119c8cefa32f8cd297818cbb13f68c80d3ce8c7f1aa08c7501948c5fd6378c4be2508c120b358c096b588c095adc8c030e3a8bdc7e198bd60d088bb1328c8b793b1c8b72b9708b6a2f168b414eb68b3b8091
  | 7, 36 => 0x93af3a3093a98caf938d5b47938b73e2938673f4937447fb9353153f935241a49350940a934ff48a9347c9399340ec7093384e8a93263ad99323bdfe9309a0c393035fe892f9ae4292e53e3792ddd80692d1721092bf684292be588f92bb609592b166359291ef96927a6ffc9274a52892646ea392536f21924e033292427637923924e79223dc85920b519791f26bdb91ecb7d991d3f18391cac90e91c65d4c91b41eab91950952916f7d5c9134f8e991248d7d910e8f9a9100688e90cd0e6890ae28009099b6c29094369190830544907751c89063d3a49061903f90525c3d90312b629028d054900e35ef8ff3586c8fe691558fe353b78fdac9c18fd5231c
  | 7, 37 => 0x9703e52a96e4c09796840b2c967edfc8967c8c2e9677bd2a966c11dd9667cfd89664d730965c9589964fe9e0964c72dd96305e10962b57129619386496134b2695dd264195da1b1495cdd5a695c87007959ee858959cbdf7957c05e6957a4427956ad328956ace7895645b489556de689556175c95546bd095522fc3954d6df6954c91e4954c1bfa952e7bf09523604f95225003951333b794ffe11f94f8991b94f20c5594d7aff394aff83a94acc95294a18e2394a11c32949c57809493f2d89492ddb2949013839486a72a947cc7b29476218d94726a86946ba31e9466b5f394603ffe944227299437e5639437159c941f45fe94129d7193c5474f93b38780
  | 7, 38 => 0x9b582d4f9b3429579b2dce579b2c44b59b2a611f9b25ec229b1ee4639b1514779b0e75849ad9e68b9abae1599ab8455a9ab65d149ab180269ab0844d9a9d4eb79a9a44729a8bf7aa9a771f369a67f3379a5a55db9a56f3b59a43ff869a3c86029a31aaa69a1dcd2a9a1dc3629a1501529a05b94e99d4af6c99d10c5299b8363499b2b20c99b1d5d899a91c42997f8e4199724e86995421089944d26b99357d919933d0029929f731991a12f1990bcb5898f04ae198c6cc9598b628d5989a6e7d9890e1ed986e80b7984429e79836ef269809b5f297fd596997d96b0b97d861f897941ecf9774a03d9773f4429765e29c975793bd974a88e2974a5a399729b94e
  | 7, 39 => 0x9eb2a65f9eb1c3c19e91afe89e8c2bf29e7b41be9e672afb9e59e0c39e56811f9e4ff7719e3b61bc9e33d4ec9e2ffdbd9e1354f19e08b2919e0665df9df4f9a79debb0569deb9d439dc17d239daa7bcd9da9a9399d8e3e859d8e14769d6407ef9d6001c99d4f6b2a9d47d3639d3e8f329d27d1d99d17c8749d0145c09cfa95c69cf064099cebfdea9ce503cd9ce2885c9cd5fbe69ca6bdbc9ca61f269c926e6c9c5e759b9c44bee19c3461a49c31e4e49c26f80f9c224ca49c14133a9c0945a09c0635639be58aa59bda45ea9bd087e19bc290909bb5ae349bab3d6d9ba8ca2e9ba41fbb9b9ce8b99b9703f59b9009999b7781649b722fdb9b5baa0a9b5a16b2
  | 7, 40 => 0xa33be304a32d150fa2f4105ba2b50c6da29f09e9a27497a3a270082aa25f0729a24ca910a2428056a23eb6cca23d3a6aa22534a8a21811dba21667e8a20d211da2066a62a1f6e937a1f4e361a1e7ef97a1e53f60a1c22db6a1b636a0a19be971a19ac5dda18ed7a9a1778e08a15def42a11d13f1a11bb6aaa1146739a10bf6fba10922f3a10849b1a101dc92a0eca533a0e18795a0daeb40a0c01c6ea0ba2447a09ab186a0855b69a0840dbca06bbb55a059fd58a03a73baa028cb9ca01eb4169fd8fa7e9fc4ea369fa61d779f9780389f67cab99f55c7409f2debc79f2750fc9f22d7709f1dec7a9f15891a9f0c24059efc08319eeb47399ed37c699ed140a0
  | 7, 41 => 0xa7171d2ca71603c1a7153f15a715035ca70aed3fa706ef3da6e386d1a6dd93c4a6d679d8a6c1121aa6b4f520a6b0199ca699bdbfa673d83ea66aaf8fa6602b3fa65571c8a6375980a632cacda61e7dd3a61de4fea61a7f4aa5fc6fe3a5f87e3ba5ef34eaa5ef21d7a5eb6125a5eabc38a5da4240a5cc6a95a5ae4bb6a57de989a57dc04fa56961e6a560ab03a54714f0a53f8738a50b91c0a50155e6a4f6c58da4f18a74a4c4901aa4b7b929a4a067c7a47fefc1a4626ff5a454eee0a451de7ea429100fa427599ba40cf6bca3f6f2dea3f3bc78a3e292d5a3d38329a3a12717a39d61f6a39c9fa5a383bf56a375a935a3625f11a35de210a34fd1cea33c0575
  | 7, 42 => 0xac08012babea86aeabe61769abe11dd4abdbb680ab87daeaab7128a0ab5fb83fab49c28aab47fe5eab4606c5ab377bdcab277858ab20a736ab17e77baaf860f8aaf7e2b6aaede0d6aab28a67aaadf602aaaaab15aa98f8b4aa6baa8baa661707aa621167aa4f8b80aa46866faa29db81aa036af0a9ee9641a9e94dbea9ce7a41a9c34916a99fc019a9925c3da9050180a8f04832a8ca0453a8bc2193a8b4835da89c906ba888922ba862bd1da84a90f6a84315e6a82ed5cca822d7f9a818eea7a7ca4bdba7ba6418a7b5d4dca7aeaa32a7a821cda79c234da76cd643a76b4f4da75d1072a74ed718a7352dc1a73369e3a72e8ba0a72cff25a72b3a68a71f544b
  | 7, 43 => 0xaf957413af94802eaf6a54ceaf4c9889af46e0bfaf4456e2af3327ccaf2022c0af1c4458af0656dfaefd9f21aedd696eaed5d7dfaeb8f7e5aeb1faadaeadcaf7aeacd1bbaeaa630baea90596ae93540bae80b05fae7c8ff5ae79ccd1ae619b76ae55d511ae45eeb5ae3d2a08ae0ef082ae08364cadf5efeaadee40ccadda0e1badd89541adcd7a96adcd0e94adbb0c5badb0dd5dada685f3ada51497ad9e7681ad663d78ad6596dbad642a73ad4fc582ad4fb26fad430dd2ad41f7d0ad3a5d5bad1aed5fad0e688bad0c5bd1ad0bd023ad09eef0ad06ab7eacf4fbe3acf2e6cbacd6670daca19d8bac584a90ac4ee4a6ac3bf529ac3bcc57ac203c81ac139c47
  | 7, 44 => 0xb3842a74b37940e4b36a5ba6b3686ebfb35e9826b34fb490b34d471eb345a3a5b33eb50eb313de72b30f2403b2e6e7d8b2e2d239b2c9e06ab299699db292ea5eb28f99edb27d87b3b275c1e6b274a0a9b23ccd8fb22e5d43b21cccbcb1ecd252b1e370ccb1b90588b1b20bd0b194a214b193877db1918fb0b1838f47b1711903b1594519b1200722b10a3f49b0eb414ab0e9a2f8b0c8226bb0c810ccb0bd8805b08c3973b086c2b3b085131bb0772feeb055b903b051914db04752d7b0458977b044ba39b0443e12b03e1077b03b56b8b01ed33fb0161ee7b00c731fb00050b6aff43d18afedb434afd5efccafcbb8aeafbbda67afacb969afa33976af9eea97
  | 7, 45 => 0xb77bed4eb77a4e30b7794bf6b777f113b7630317b749d50ab73c469db737b8cab727b69fb6e2d1dcb6e02c80b6c4937ab6b24b4fb6a9b0c9b6967739b6931d06b691c51ab6837379b67d5165b66e4141b6498d71b63ff386b63f02efb6358400b62d6e66b6270e3bb624c32ab620c53db61ab201b6187b80b5e1844eb5df9bc7b5d3bf43b5d1797eb5ca4c10b5b94823b5b461f1b595f587b58c339ab58b1f69b581834bb574c2ceb528e0d8b5151766b4f02a28b4e8d96eb4c0d9ecb4ae3bd5b4abb72fb48e9bc2b4734eccb4728320b45f1edeb45aa15eb459f134b40748eeb3fa7eaeb3e3cae7b3ddc184b3d1d119b3d08424b3c24a54b3b46d2fb38787d5
  | 7, 46 => 0xbb0bfe56bb067030baf68612bae435a9bae2b179bad421dfbac6d6c8babaebcfba9df7f9ba98f8e2ba910802ba6ddb7aba5539c2ba506113ba47a138ba301858ba2fc850ba2a892dba0707adba042ecbb9fb3ed2b9f78960b9f6f76eb9ed29a1b9e99debb9d56a55b9cec865b9ca7d3ab9b6ab6ab9b21282b9a82248b9947db6b985498cb978f1bfb9713336b96455b7b9645222b93a9098b9238bb6b9223513b91f90c3b91232bfb8e53b8eb8d3c4d2b8b4c543b8ad38fab8a485f2b8a2641cb89bc33ab8997bc3b87a7005b877b3cfb8750d6ab827d0a8b80f1255b80dca2ab7fafb32b7d57de9b7bc432ab7acd4f3b7a8f6efb7a18c77b79ae05fb7969412
  | 7, 47 => 0xbf12365abef99761bee03f94bed6f643bed6e330bed1f422bec8c63dbea58f36be9d2b31be937088be7a6ab7be766b2cbe54e56bbe486c5cbe3fe853be274891be1300c5bdd94bcdbdd6d212bdbed188bdb23caebda6b8babda5aaa5bd926250bd7d1a02bd79b969bd75a0a4bd5c6ceabd569d44bd517ba9bd197d31bd16353ebd012136bcfe4169bcf98975bce41a73bce0ee17bcd904bbbcd42aa8bca2e28ebc8b374ebc885194bc878051bc7607b4bc4e049dbc3e1591bc3d97dfbc29ef1dbc1ea5fcbc138905bc08914dbbe8a43bbbdea910bbce6b82bbbca07bbbbb2494bbb4f983bbaadf54bb9f5d81bb8a5aaabb7c85dabb6bf353bb5f66ffbb475f2c
  | 7, 48 => 0xc2d5f75ac2c30cb1c2a56e5cc29fa425c27a1d96c26e9b1ec25752e9c23b429cc1fec366c1fc4355c1db25cbc1d8098bc1ce592cc1baa9abc1b1df49c1b1a64ec18d7171c18ac36bc17f1d37c1732924c16eae9ec160793dc14db770c14d8895c1438dfbc12f9e6ac124aa0ac11a504dc10c93d2c100b000c0e7a473c0db1b10c0db0e85c0c8e1f4c0c437dac0c3705dc0a94172c0a7f884c09e85b0c0966b8bc091d8acc08bbe84c08a7c9fc088584ac07b4285c0511894c03ea3a9c0210169c019e591c00f909ec00e3379bfd31a42bfccba17bfbe3b31bf9cb679bf851e63bf6dea7dbf5270e8bf3fcb31bf309476bf1f539ebf1f1ad9bf1361a9bf12c69a
  | 7, 49 => 0xc7183362c708d5a6c7049024c6fe3e7cc6d60225c6cc81b1c6a40ad0c69e7be3c69991a3c62abf24c61fa59ec61b1e54c6102577c60450b3c5f87b2fc5dbc5b7c5d82793c5c197f6c5bbbdecc5b6b144c590e812c57fd30dc57aca5cc5792538c53eb494c53b428bc52d6e65c524134fc50fba8ac4f3c18dc4f17c22c4cf2a05c4cdd8c2c4cca2acc4b98e87c4aa0b3fc489c356c4775350c46d232dc45b15b3c44c184fc4396dd1c41d1613c415554dc406c3f6c404fb87c3d46081c3c63a60c3bba153c39b87c4c397bf9bc38bd864c37df2b8c35a0575c3583e79c3559500c34dd860c34759aac319809bc3101f35c2eb2c49c2e887f9c2e7ba3dc2d9f928
  | 7, 50 => 0xcaf5ba38caf0dbbacae34783cad58b08cace8943cac74dd0cac05273cabe2c2bcaa8f2f0ca990205ca8c6793ca546425ca537f57ca30e3fcca1afc2fc9fd1b09c9fb379ac9f3d846c9e9f89fc9e8e892c9cb1237c9ca7c80c98e47ffc9791836c976101fc966dd57c93ee6dcc936e1b3c92b194cc91d7bb5c91071a9c90b667ac908c267c8f8b2c0c8e8120fc8c1c799c8bad4eec8b2c915c89d7b8fc88bdcdec885a4f9c8833829c87c4895c86aea85c8144c74c8084020c7ee1838c7eb7b10c7e9128dc7e4a5b2c7e004f7c7cc2551c7c72467c7bd07bbc7b9162ac79e44c6c76c6475c75da8f3c75924f0c7482359c72f9761c72a8082c71fc81ac71b4c80
  | 7, 51 => 0xcf85ba7fcf80cba4cf73c5f6cf6512becf38f447cf247e99cf215bcdcf1ed114cef74cf6ceea398ccee55a3ecee27a34ceb75128cea355f7ce9d354ace8e225cce87419dce84f52dce7e9b12ce6b659dce5b4dccce4ad0efce423197ce404a86ce317d5ace137925cdfbffc3cdebb28ecdd1d230cdd09ac7cda6d537cd813366cd7353edcd54cf9acd52d7cdcd43454dcd2c15e5cd2585ccccffafb3ccbf29a0ccae100fcca35e2bcca0f096cc82ff76cc6f492ecc67d89bcc676737cc5e9a47cc42fc48cc3c7c97cc379254cc32d0cfcc204a1fcc1d501fcc121583cbfe47a3cbf452c6cbd6d1cbcbcb0d0ecb914436cb7a0fdfcb3a78bdcb2f4a48cb0f48bc
  | 7, 52 => 0xd394c8cad388e184d37f5ec2d37d0310d36c2b26d3618af9d35f5289d35d4250d3488b73d338bdb8d3276528d30aab47d2f41082d2d61e7ad2d53f1ed2c7c583d2b65212d2a6e32cd28c47b6d271ba71d258f48fd257e8b9d23889ebd20f7cd6d20b4d0fd2098388d207a687d1c6eaa5d1bac628d1b228ccd1acbdcdd1967357d1401ae4d130e37ad126a029d1241b8ed0f86a60d0f3126dd0eba231d0d31777d0b92cb0d0b51288d0b2fbe9d0a665b9d09d9fafd09758bed07fa50ed07b5dd5d076dd05d06fa9abd0677319d0374d74d02ede41d008a737d00843b7cfffa44ecff42cabcfed907acfed2907cfe93710cfd6b852cfcdd1cdcfb2958bcfa62b1e
  | 7, 53 => 0xd78d8d2dd78489b0d776cafad75e8d0fd74112a8d73f0427d734ab98d72b6c0ed71e836ad6f1bbdfd6ebfbb9d6e7a459d6e2b88bd6d828a2d6be936bd698d3ddd6683848d65e32c6d64c4e03d631ba0ed61026d8d5ebc7b3d5eb2864d5e6dcbdd5e64755d5d51448d5cf0959d5b41e40d5a576d8d58aa3e7d571cd3ad55dc90dd55bb967d5512cccd5443201d52c7513d51f7162d4ff674ed4fef663d4eb7512d4dfb9a3d4d4743ad4c197ccd4b5a9d7d4aee5e5d4ada4aed4847d5bd46403b9d4574702d44455f0d43a869fd438ecc3d41e742ed4144138d3ff0dd7d3ebfa71d3d3e2c2d3cc6acbd3c82579d3c079edd3b4ff11d3a7d019d39eec29d39cc05a
  | 7, 54 => 0xdb48e004db3dab48db38506adb3264eddb0d9aa6daf1b18fdae684bfdae3d806dad3c4a1dabfe321dabcacbbdaba50fadab5fe11da7c49b4da6de42bda6a175ada610e3bda4f6143da38a0e1da2e87d5da2b4f54da1434cdda067d68d9faecd0d9f7d577d9e8b399d9c9b650d9c9159dd9c3afa4d9b59298d9a14ef6d994259fd98f9349d982c8fbd9481aa8d93d87e6d93d3743d93cbd2cd9137c0cd90bed6ad8f58235d8efac19d8ed43cdd8d69c0bd8d30440d8c624d8d8c0442cd8b63777d8ada960d8a037e7d87a4206d871e3f2d86ead8cd852b343d8278c8ad80bf947d80abb2ad808765ed7f5b952d7f0ecd4d7e5e446d7b87841d7ad4458d7961e95
  | 7, 55 => 0xdfb8d67edf7d1576df6e211fdf6ad04adf5b4f40df138139def54073deeb28edded551a2dec7ed99dec4d7f6deb9eecfdea768b3de9849e3de8ede08de83f433de62cc22de60e691de4bb1a2de498400ddf77be3ddef4c47ddebd2b7ddea7967ddea6151ddde2f58dddb82e6dd9cd9f8dd95649fdd926bb2dd864f99dd5bbf0edd580b4fdd4fc2c2dd2c5403dd29ad5edd2587bbdd22f5f6dd10cae8dd06e3d7dced4dafdccce8b7dc8e32f7dc8da6cedc7f4948dc7a461adc771e0fdc733d9ddc6bdf6adc65b411dc46d9ccdc20669cdbff3966dbd48203dbcf7b96dbaaaeb5dba270bddb9dab59db98e922db92e859db73afb5db6fd9b3db5f6a8ddb4ac3ad
  | 7, 56 => 0xe42f31a7e42d1ab6e3b25197e3966cede390b449e38f2d78e38d9811e3764d97e371f8d8e356b114e3518b52e3507f23e335bed4e3247725e3245969e31177c2e302dfb4e2dcb27ae2dc7342e2d0f16ee2ba2073e2b96760e2b21f5ce2a762d9e2a3a791e29557f5e2785dd5e244b55ee23a18e3e22ca416e221226ae2178fcee2145968e2120072e20b1b97e1fbad6ae1fa81cde1f083c0e1e99779e1e4d452e1e47322e1d29937e1d015a8e1c1c407e1c1513be1baad30e1b9431ae1739e37e16bbef4e148189fe1410c7ae0d36f7fe0cd35efe0b0c46fe0aee5c0e057fc0ce03bd2b0e017b384e00de424e0063acedffb16f0dffb111edfefc40fdfec8c63
  | 7, 57 => 0xe806926de7bd6f55e7baf5ffe79d5b38e78ddb80e77177a8e75621b1e74840b9e7464db5e7410002e731742de7311744e72c0a9ce72b167be7295842e71705cde7001d28e6f3d36be6ed781be6e489dbe6e3c11ce6d5aeade6c57e21e6b6f618e6ac88bce6aaed47e69551c9e67b2052e67a02c0e67125ffe67043e3e669c3c7e6334511e6195402e60d4725e604fcffe5f93c5de5f2c308e5e1b3ece5de7765e5b41e25e5aec729e5a96247e59d96b3e57d3b02e5728106e56e18dee54f2890e54ed277e5465ba0e541dd61e529538ce4ddfc46e4d8e469e4c28574e4b843a0e4b55a7be4a9c7bfe4a7316be4a07e89e4966ad9e47abc63e46f7636e4386609
  | 7, 58 => 0xeb706397eb676dd0eb222eefeb116ad0eb0a72d0eb09237feadc87a5ead8cca8ead47602ead3dda5eac36ef1eab44034eaa78c21ea997467ea8b3a97ea8571f7ea6043fdea5edef2ea5d0618ea51b237ea4d85d2ea3d9d77ea2c176dea18a4d3ea159ccce9f1eafae9f1a612e9e08265e9d0ea74e9c4d5cfe9c3c2e1e9b813c4e9aa103ee9a59219e9a4ea40e9a0ee09e985868ae9840b59e97494e8e974286ae973b10be964c3aee93d90ece93d8c93e928e2c0e927bc4fe911b390e90cd831e9060583e8bab8e2e8aee088e8adb9a5e8a1e7e9e8988455e893adbae881f5cbe8764198e8614119e85a7ff3e854581de847af82e843adcfe8336057e80761df
  | 7, 59 => 0xeea663e9eea09446ee9fd669ee985603ee7e51b1ee5cbc09ee459ecdee36c9a5ee340c20ee2bf35aee28865dee138399ee12c54dee00b611edf00c4cedecc577edc1daccedb8917bedb87e68eda5e1e9ed9f710eed90dda1ed8d83bded89bb0ced7b3b92ed5824aeed3b0dcaed2d3eceed27dc13ed26731fed263442ed08e3c9ed0525e3ecf958ccecf44026eced6e5becdc5d87ecd894d3ecba3e36ec99ef6dec83f7cfec7c8a23ec6e369fec6c9ec7ec65f72cec5b9f45ec4713e2ec41fc6cec41550bec3b58c1ec20b13cec15bfe8ec0e5b5dec000843ebfcdc57ebd032e7ebccdb32ebc3728bebbc4ecfebbb66bdebaed3bfeb9304d6eb905587eb84c763
  | 7, 60 => 0xf1ce1097f1be5d64f1bbfcddf1b84c83f1ad4a04f17ad68ff17526c4f17420e8f170600af165d328f1581a0df153f5cff153a027f1411580f136cbbdf1350785f12036a8f1195156f1167821f0f9089bf0e80b01f0e61da6f0e4d49bf0d81ed1f0d78073f0cd8cbdf0c49457f0be3d76f0b619e4f0a4ef4bf0857a5ff07fed4ef07b02c5f0799319f07522b8f071128bf060b86ff05e0487f054a301f0523c8ef04f03a7f04df3e5f041e202f0296f4deff42086efe6400aefe24b38efca774eefae6c75efa703a7ef95be8def84693bef7db586ef45f41fef3e65bdef37a9a1ef335fc1ef311449ef2e9b0fef2c4c96ef0cfe70eede5f57eeb5fbabeeb4623a
  | 7, 61 => 0xf66671a5f64cef05f644d949f629f526f628a10df61649e1f60f6f16f60e6587f60d4914f5ed84a4f5e05daef5b82fb1f5b468b6f57ec026f57b2cdbf542c7dcf535e655f517e2e5f4f72eedf4ecee6ff4e8dec8f4d2a7daf4cc96aaf4b893baf4b303e2f4a57edbf4a4c9faf4971a05f48a3216f4857ffdf43f2e9ef42bd9dcf425fd4ef42435d0f421cbc3f3ee0630f3e4e500f3cb50c6f3bae230f3ae7779f3a1f4fef39aa1fef396896af36d6c95f367d1f7f35d005ef34d028ff3429656f323257cf31c9c28f3031826f300d86df2db9376f2d02965f2cefcb9f2c6f385f276b0dbf24fb088f24e026ef23f1f4af22f7398f21bf636f205c88bf1db75f1
  | 7, 62 => 0xfa56b6befa2ae4fafa28cdd3fa2886acfa244db7fa11d0d1f9f779d9f9f57b6af9c5922bf9c1583ef9b62ee3f9acdf24f9ac9fd4f9745501f96ffaddf9611aa0f955981ff93f7c1cf93a5051f92dd199f9208f7cf901849ff8ff74ddf8f541e1f8dbc959f8b07366f87cc516f86f5b1ff8677c43f85feedbf8456696f84226d9f83c0510f833c14bf82e5cddf80fd76cf80e9603f7fd29cbf7f3cd67f7f28f48f7dd01ccf7ce2a05f7c9ad47f7c8bf38f7b1d95df782419cf7813a1af7712f20f75ba0adf7568747f746bf56f736251ef713a9b3f6f63604f6f4ac3ff6f2f403f6f0fbb0f6d70da0f6d37512f6a9cb55f68f2ba7f68bf541f6825476f67ab570
  | 7, 63 => 0xfed61903fec97545feb905bffeb1e9e7fe971ab2fe8d2b5cfe82066dfe81a8acfe770e46fe6faf54fe69f639fe559d87fe2804d4fe24198cfe236c5afe15900afe00d918fdfa5569fdf0164bfdeac2f9fde47742fdbfb121fdb3f8dffdaefc54fd9d02e8fd8afa16fd7dbe82fd6ada13fd676c26fd321fb9fd1304b1fd0c453afcfad091fcecae0dfcc3aa8ffcbd4b15fcb235fffca924f9fc8751e5fc7e2e46fc68f957fc510e04fc398a20fc2978a8fbd7670bfbce720afbc7748afbbcb1d0fbafb367fb9707cdfb898e25fb88fb78fb50f6a5fb2bed74fb2be108fb1c975dfb0a0cb6faf9a1abfacfb439fac5e212fa8d8b8dfa6aefcffa5d4e62fa5b25ca
  | 7, 64 => 0xfffec726fffea3a6fff39149fff2ec5cffdb729fffd1f151ffd1ab72ffc4e429ffb67bdaffaa18f5ffa8b529ffa2d0f1ff92aea0ff86098aff7d1322ff58e3f3ff57afedff47b75cff1510cdff123350ff0402b5fef2921bfee6a5c8fedd3cb7
  | 8, 0 => 0x14f312d414c25be7147be17a144456111439cce413b478a212fd05a512a036a6126f593f122bc8a911f546a611c9fc5911afac1a117fcfcb116093e11157a490111d5c611106cdc71101c9f510eee49c10dfc44d10bcd6ce109989db0ff3ab090f970d4b0f1c517e0ecd7e060eb2ba8a0e62c7b30de1f81f0dd0f89d0db6ae630cf6d6570cd4669f0cd29d6b0cc838990c5bdf350bedd9ed0b8daa5b0b203b970b15b6280af1fed60aeb16150a9f6c0309efeca509d69a71097037230907828d08cb2a350790ca2a07852a5a07695452075d3abb06940e550451cc9a0426a5410365dd180346c6ec02b51b88020fff7e01737d880132a60a00f26ece003d46f1
  | 8, 1 => 0x2990644b292e66d9292c0d9728a5bcb42870704727928aca26c74c062639e61125e008592566d73a2547379b24c639ab24ba3ed624923197241a19e723d4986c23937e85237a559e2238b79e2232fccd21d460ea21a9023c216845b4212bd53220bd10b42085ba6f1feab86f1f96edc61f601c511f505e561f28e87e1d7d6fd81d43fbd41d42c60e1d291e511d0c61251c8d2d2f1c7f660e1c3bd1d81c02e4e51b92f38f1ae554351a51558f1a44266019edd2a919e4b47719b15e681983ef5b196926bf194eea6e193f069f18b98c20186b8f5c1803566017c2485d17c02815179ba5681773f9151742223f172371541703b38d161ad833155b070715303b88
  | 8, 2 => 0x409f8ab4409e34a4408d44063ff1a89f3fd89f2f3fd242ec3f521ef63e0800243da3a9703da141243d9f9c853d41059b3d0bb5b13d084ce73cc117773c8ae61d3c82c74f3c79d3023b41294f3aa5adab3a9cdd1a3a97ffb83a4a87f939a4d20d38f32a20387f886f3860df7e380b1a5e37fc88ca375c328c36fa74a8368987d236209e1535e8537e35db239335a833393578c84e35672767352b3a5934bd92e333c0c90033833edf32db8bcc32b9d019327c9e7a3265f7993263f9b831b30d7c315f0dca30a6803d30797d6f300c253e2ff00c9c2ee5f83b2dbb214e2c9d909e2c33b3742b7a0cc62b5379482b384c952a9cb8fe2a53615b2a339e2929f7564d
  | 8, 3 => 0x53d94335533d435d532b31af5325690852b2351452652dd551bfab7251a2f1b55169512f5164663951529dc450c1bb7d50a840dd509cfade5046c4424fc5f4ae4f4e6d214f1c75a54f01e97c4ef5be6c4def43ed4dcff4e94d2e4be94cae6cf64c50a0f34c1b292b4bba97004b8b4c2a4b43cfa04b0d46544a258bc54a0c99e049dfd619499102a14937a4af490e14d748be36e948a30f48482cc71147e5621747aec13b4749554c470ecdb246d9577145d1eda1455fb1d0452bb7f644aae862449d41de44333198440fed9243cc4196438a0115436b49e54307780a42ed440f42a809fe4298d5fc41e4c45341cd32dd41a234a6417604ab414c634940f62fdf
  | 8, 4 => 0x69a97cd669904ec9690b0d3968f8c50e68866d45685bd80f684ad96a67a3692b679e3ab867360e8c67108e52664b1a336640f86d6616fde36608c41365962e4f655e0be164ede01564bb1a686438425e63ff7f4763d8096f63ce0236630363cc62a89ff7621b7fc5620d6f8d61b0ce8d618d5a7e618ad0a16131850560f5b64260965ffb6091d258604bbc7e60364b426013f4555fecffb25f938c875e4e7aea5dfdbd4f5d6720f55d3edab75bf8a09c5b7badac5a910ab55a4482815a24f22f5975055f595bb8d457c4634857520b7f571071d556cff38d56c6698056a65876563d6c9d562852a05619d07f55a8d8d05516b86d54bb116253fc1e2653e32981
  | 8, 5 => 0x816c4ed8814773118128f3f380d29a398077f7197fbb0c1d7f1e4fa97ec979357e67abc27e2a903d7dd7bdf57d57e2b57d55c27b7c40e7c27c3a52057c1b05047bdc910e7af98ef17a7938dc7a5ac63379ff8fe97937382478e4f5a278d7caf177fd2b03773a3b4c76e1ad9c7673e45e7663a7c6764d3db5764401fc76374ac775b7bbb0759045d874e1c74f749a204b745985b37414985b73e927a173be14ec72c1bc4471e3fb2171801e447082196870227bd6700149d46f321f156ee55b736ea16f056e84119e6d6ed5cb6d42739e6cb455396c96dad26c7692176c33a3606bf88c416bf5ec266bd02c766bbf6b7e6afb3f026af4746f6aeac5db6a0e5a80
  | 8, 6 => 0x9452b81d9406f9df93080b4c92e1305c92bd460992a93537928a0576923c7675913e368f911bcb6190dec3a2903af60b9021fca58fe353b78faa1b9f8f9730f68f66a91b8ed4acb68ec5c3078ea1b5b78e349d828e3118c78dbf9f568d8425078d4f66ca8cac4f718ca877188c7501948c53b6888c27a7848b3625d88b1d15ca8ac1d32889941c668969c3558911bc2488f2ca4188c3fb858856a097881c49d687abe57287a84624877f470c87263362868acfaf861b4d85861a5c8185db428985cf5b4385a804b885a3bc0f85823cea857f37778513d73f84fccbd184d2c17584013fe783f3378c836cb1a6836a9b7e8319913682adecd8824f20f6824ebd76
  | 8, 7 => 0xa404d723a3d3d878a3ac4ce7a32c9765a304b735a2c6670da2729855a203df1fa185d949a184c90da12b7e51a0bdc985a08ce91fa05927dd9f574e1a9f36c9de9f33e81a9f1f0e929ec303e29eb318869e34edaf9df24a1a9dd97e959dc6e8679d717a869d3b975e9cf9c3bc9cee05e09c26fc249c0a3ca09bca85189ba44aeb9b8406529b582d4f9b4c7f429b237b579b0132a19ada27799aa7bad89a7af97c99f9d8c399d4553f9972845b99661cd8991cda3d98fd6fd798e639c898c8770b989ed46797de4ccf97a2ad88979476b897181da9966e67f0964fc4fc95f9626495b97c5095a70165956af0e49549597394f8991b94ea215094dbd1b4948431fc
  | 8, 8 => 0xba7a062eba53eca2ba322c81b9fc0058b9c192a0b96ac126b9653685b940c30cb8e919f6b8b93da7b800f691b7f96484b7acf0edb5f481dbb5e0fc76b535655eb51da5ecb41a71fab3c7f7b0b399a266b25ec8e9b19e29acb158ad0fb14a7c74b0bd8805b0b62913b0b06ff8aff87daeafe37ca7af8e44b8af0a244eaeaf7316ae6ff2a8adf62d26adf473f8abb1a6e8aba98afbaba7945fab8e1314ab2b8525aa70fe3da99d0106a9536d8da92e1f67a8fdcabba8f48ae1a8dc75baa8aceb64a86f1acca7de7870a7420870a70cc526a61c3eeda5dd0329a5c5513da5937c4ea57263d1a54e664ba549f6c7a52b97c7a5157678a4c9dd97a4c92733a451de4e
  | 8, 9 => 0xcf7791e2cee4c42bcedaf033ce904c00ce63f497ce16f6e3cd9702facd79adfbcca5cfb7cb884e68cb78c448cb694c08cab0ad57ca965058ca93785dca65a18aca5896e9ca1e5d15c9983151c98e47ffc972257ac92fe007c8a2587dc82a4e78c77d5d96c753aa54c74aa3c2c66c1ee5c6579413c634e73dc613a061c5ca4838c5825014c5547d17c5164b1ec3827a75c3753fb4c33bcbb0c242cba7c18ac36bc1522335c11b76cfc09467eac08ae272c060a091c02126d4c016ba9bbfeb7902bfb0bb14bfa320febf942fc8bf0397ddbec4c482bebd2cbbbe769f18be2c3e52bdb79b24bd541193bd4946fdbd124211bcc844cbbbec788ebb553d6fbaf4e799
  | 8, 10 => 0xea5d6b67ea36d74ae9b88a37e8a9e5dbe892c0b4e78c552be6a45857e68136c5e62388c3e5563db7e50d18f3e4ee680be46085a1e45de151e3a3bb46e34d62e3e337d007e27df1c3e27a972be2760958e2182b15e1f09bdde1d16d94e1120fd1e0b0bd65df1c1212df1b03fddeae0fc1ddf5fcc6ddb2f137dd21c15adc06615adbe0235adb7c6105db747efcdb2c04c2da70651bda5e734eda5a94e6d992242bd916e5cfd7dfee19d7cf11d9d753c3f4d69e5019d6363344d5be2d13d544585fd5053b33d4c65289d48d31c6d45050ead4034cd6d3ba0645d358ca24d2e6725bd277431ed271ba71d175aa0ed11892ced0c3bd27d0bc3a17d0ab1f49cff609b7
  | 8, 11 => 0xfdf7bd66fdf4a2a0fddc089cfd76da79fcd4c3e5fc453af5fbcfa734fbadfa39fb8cf931fb6d2ecffb1f7172fab21684fa359d84f9d0f0ddf8efc2edf8ec2452f7fa7a3ef7e5a0b6f7e1aeb9f7af6be0f78cfa2ef779aaaaf6a010b9f63e7977f62f2c48f5b49804f50962c5f4ed8e48f4da989ff4c886ecf46969daf4643038f452118af42e45c1f3c7c4c5f36e4cfcf29f8f19f29bf981f26d989ff2084b3af1dccc71f179c596f029aa86efb5a3deeecba126eeca28f2ee9a4055ee18b783edacebaced95a377ed03ec8bece124ddecc677f9ec85e6b5ec663512ec58a0dbec4ae460ec01c0ebeb6b0ca8eb5f51f7eb406b8feac36ef1eaac3b0bea7e1bbf
  | 8, 12 => 0xff652815ff257e59ff123350fe96364ffe5a0e72fe09dc14
  | 9, 0 => 0xfe971ab2f9554771c708d5a6c68acfd0c43bc065c0a94172c02871debc1d1430b158ad0fb03b1c5fa42346309437159c8ff96af68302b3d669904ec95df820a744efaef63ef2c9303d084ce7242a74e01957081117a485a0167ebc1d
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0xeca080b20a8080020540324c0c004c98009182760410584040400180010246080046085300c08006000c09181000002048020800230629806080046055300c1000600a80918200098058c0302000aa821806040046041300c08004c8a860181000000008510600208600146080021504300c08004298009181000c001812304002080b18060400600c9048c0c006098009182001803240630300180010146080000000000018006000c0518100000000000010022a6000c6080006895300c10002aa08601820000000085100
  | 1 => 0x2088a180609d84041640101000601a8011820018035402302001322a18060800254c0048c08004a82c60181001950080e3020032a821806080021504300c10008202c6018200095410c03020018280a006080046485300c08008228064981800c00180a3040022a6000c604003000a048c08302c02c822020001a500c9303001b28018060800160c0018c10008c08260182001950080e304001b00b180608003000a048c100082180011812745805904404ec20a0b2088080026016300c10006ca80629820009930006304
  | 2 => 0x1800100c60400068c0028c08004c98009181001043000a302000344a9806049941054049010006c10a6018200099154c03020012a8218060800068c0018c08008218001182000c005904302002086000c60400650c0018c1000001800110100000000000050010a0b18060400104c1100c10002c1800918200055150c0304001820b1806080016140324c0c0060a086018200099300063020020a8218060400068c1038c100060a806498200118214c030400230a2982608000000000001c002c180051827650005901404
  | 3 => 0x1aa6008060800460c5300c08008c0aa60181000c0150123020012a6098060800460c0028c10006ca80869820008530006302001826000c6080046140324c0c000d18005182000c000812302000aa2a1806040045514300c0800000000000200104150c0304002306000c6080030002028c08000d180031820001a30012302001800b20860800410c0018c1000c0a086018200105410c0304001328a180605d91001610501000ca1800918200085254c030200034600246080030495300c1000c292a601810015830402304
  | 4 => 0x300628246080000002018808000018a6210100000310c0202000006000c40400000c900881000c29020318200000500c9203000008a80c4040032514104c10000021260102001953240630400000050244040046041100c1000c021a0318200000058c0204000000b180404000010400880c0000014091018000032504203000004200440400000853008080000228601010000045085203000000000000400460c0048c10000a98007182000c13000a3040022a8a1806080026514300c1000600040318200194410c0304
  | 5 => 0x2028a18a6080060504018c10000020280101800000080a20200192820046080046414018c10000018a6010200000254c0204000002a02440600001040288080080280649818000021504203000006a10a4080000104300808000002c82101000c94540630400000600244080000094048808000012a60101001014000a304002320b18a6080046406028c1000000040910200000404c02020000082a084040062115018c10008c10a01182000020181230400230628146080060504028c10008c82c82982000003040a204
  | 6 => 0xa81c4040010504008c1000608040518200118154023040032a820046080000104018808008aa0203182000000180a203002304281c608000180e048c10008a9820318200000450c02040008220024608004040a048c1000001800310200141500c9304000000101440800504c9410c1000000000308180000150c020200000600244040000806038c1000001aa0110100002058c93040010207024608000011530481000ca18a091820018145085304003006480c6080065504400c10000010a821010000000812203
  | 7 => 0x2080301c6080015454008c100080814071820005541100304002080b1926080046041038c1000c29820318200000324c020400000429804080000104008808002080c05182001814504130400282a02086080046416104c10000022a0110180104058c5304000000a81c4080000149304810000000c05101000004350c202000006a8044060005414018c1000070a809182000000080e204001928080c6080000114104808002ca28011820018142402304002080b10a6080031441410c10000020801102001054100e304
  | 8 => 0x1320301c60800000c1048810002c02c82182000810080630400000408244040020540314c10008200407182000c55050430400230628046080000016304810000020807102000000080620400000648044060046481410c10000000405101800c14100a304001b24080c60800000c904880c0000000000018009500806304000042a02460800000000000280000188601020011505006304000002098040800214c9410c10000020280101000190180a30400082a019260800000540488080000228429010001a4100e304
  | 9 => 0x3028201c6080005414048c10006480403182000003000e20400192408246080061501018c10008282c82182000411000e304000008201c4040000000000024008c12a209820000045041203000006480c4060000002048808000022a0310180115008063040030a64a08608000005430081000001a82090100105205043040000c05024608000080a048c100000228031018004015012304000348a10a6080021441410c10000020860102000d8254413040000082014406000010d300808000021860102001804340a304
  | 10 => 0x1322a024608000010942080800a22806498180195324413040002a010246080021504038c1000caa080318200000500c52020001407024608000004110080c0000180051020008550504304000008a092404000010530080800ca80c091820001915012304001820102460800414c9410c10000101407182001010590030400000600804040040500038c100080a0003182001190180e304001928a10a6080000054048810004082c82182000c901812304001028200c6080020540324c1000ca21a011820000021406202
  | 11 => 0xb20840600000c0008810000010a421010005805412304000008480c4040000006038810008a88003182000414104030400208a018a608000000201880c000002c80902001040280e304000002a9804040001816324c10000029880901000d91040a304000300b208608000010030080800000a8011020000020012202000322a0046080046041008c1000002080310180181450c93040030a84a086080051540324c0c008081c09182000c90590430400230428826080032504018c10002080c091820000000080108
  | 12 => 0x2020100c60800404c9400c100082a0805182000410584030400000000042040000041100808000021860101001183544130400302820246080001854048c100064a8282182000000000000800328628046080006416314c10000020a82101800020180a3040020aa01926060061541410c10004c88209182000002140e202000320301c6080031504008c10008a9020318200000204802020030086824608000009401480c000028a609020000015002202001924a80c6080010406038c10000018260101000060280e304
  | 13 => 0x2020b2086080040504018c10000000c011018000045402202001928082460800000161048100000000030810000001812203002082a024608000000a0188080042a08011820001a4100a30400230628826080041006028c1000c0a088018200181434023040020a80a0860800454c9018c1000ca082091820001a450c5304003026480460800600c9100c0c00ca20a0918200000454c020200004070246080041016414c1000c01aa0918200040058413040022a8a00c6080046441028c1000c019209182000991040e304
  | 14 => 0x348a08260800000c1300810008c0820318200000434c02040028aa2192608000009541080c0000212601010008100812304000820501c6080061501400c1000a082c6498200118514c93040012a8200c60800054c9018c10000020260102001190588530400102a021a6080026541410c1000c028a64981800000280e204000826480c60800464c1410c10006c9020918200181325043040022a8a192608000011401480800c022a6498200101305003040022a2080c6080036441048c1000c2a1a821820004102812304
  | 15 => 0x228a018a608000540e048c100080a08051820018151101304002000b2026080045514008c100040a0807182000c115012304002322081c608000000603880800000000908100000450c52020012a8a082608000000604880800001924090180000300402040018a0b2086080000016204810000102c821820010400806304002020101460800000850488080000280649010010145406304001020101c6080032402048c1000050a8091820011910412304003008a80c60800254c9104c10004c882201820010541002304
  | 16 => 0x208010146080000081028808000020a601020018035504304002020102460800000c141081000c090a8218200101205003040000040a084040000144304810000028064902001015010d30400102648046080035514104c10008c0820518200000204c02020000060014404000000000842000c0a0801182000850590430400230a290260800000c1008810002081c091820000020402202001b2208806080010440028c100000212091010000003812204000000b192406000005500880c0000200601020001a32412304
  | 17 => 0x2324080c6080040504038c1000c222a031820018121402304000820b2086080010504018c10006080c0518200119504c9304002828a10a6080032441048c10000002807101000d54100630400182820046080045514104c1000828828218200081058c9304000004a0824060032415048c10000a80403182001010080e3040019280a006080010402018c10006490282182000000500e20400082a018a6080046085018c100060a282098200194214123040022a648826080031504028c1000c098a821820011910440304
  | 18 => 0x300a2992608000004130080800001a80110200140058c930300302628046080010402028c1000001926010100104500c930400000a02084040010515018c10000028282101000190590d304000000702440400404c9008c100000282821018000025412202001922a02460800460c5018c1000c0a28629820014105904304000004a8804060026441410c10004298282182001045010d30400228a01926060020454048c10000000c011010010550504304000002a98040800000940088080000208401010000001812204
  | 19 => 0x10282004608000004141080c008c1aa42982000002140220200082a019260600000c140081000c0a0a01182000000280220200000409804080016414018c10006c9028218200000454c0204000002a0044060000095410808000001409102000814504130400082648806080036441410c10008082c64982000414100a3040010aa21926080046414048c100060a284298200000350812020019280a086080030406048c10000012a03101000003044020400082408806080032415018c10002a8a80918200109450c9304
  | 20 => 0x2324081c60800001090288080020a0807182001415010d3040000082080406000010941080800000aa0110100041404403040023240824608003040a048c10008c982031820018132406304000820101c6080036145204c1000c01aa03182000004240220200082a220260800000850288080060a82821820018940500304000004a8044040010402048c10008c882821820000045002202000328a00c608000000000000000001a801101000415010d304002022a0246080050514314c10000022860902000c520504304
  | 21 => 0x312809926080021501410c10006488282182000004050420300202a01926060000140434808008c982051820014130504304000002a8244040040441400c10000000a02101001010180a30400082648046080020406038c1000c012a0318200000105042020018a80a0860800000c00388080080a080118200099050063040030064804606000000041040c000018a6010100181510c9304000000101c4040050540324c0c000d282821820000045002204001020302460800600c5018c10008ca80649818010145041304
  | 22 => 0x1820b2086080030504018c100000100031010000045006202002020301c60800414c1410c10006ca828218200119304123040000084a0840600604c9048c10000ca2801182000c100806304002028a10a6080040406048c1000208a809182000c9204063040031a80a00608000011400880c000010264901801803140a30400282a018a60800254c9018c1000002280290180059500c9303000006080c408000000000840c00001020310100115500c9303000004a00c40400460c5204c1000002100110100041058c9304
  | 23 => 0x6480c4080000105048810000008001102000004100a204000000021220600000c94148100000028091010000000101102000000001420600000c9104810000020280102000004540620400000408244080000085410810000000082081000005110920400000000822060000109008810000000020081000000000a10200000208804080000140314810000020209102000004500620400000001022040000114314810000002809102000005050420400000028084060060505410c10000a992091820011950504304
  | 24 => 0xa21024080000041008810000020a07102000002540620300000808244060000109410810000002c82902000000008410200000002022060000085008810000022820902000002040e204000002a8244080000000300408000000009081800000004010300000a4a0240800001010388100000202821020000050105204000008a10a40800000150188100000288649020000000105103000000008220400000d50488100000192409020000000100103000008a1924080000000008410000012a209020000031402204
  | 25 => 0xb208408000000040040800000008408180000325042040000080814406000008101880c000021203102000004340a2040000082a024080000016324810000000c05102000000000a104000002080c408000011410081000001928090200000315042040000020024408000010d00881000001aa821020000005412204000000021220400000c9048810000018a201020000041040204000004281c40800001050288100000208031020000040006204000008a192406000001643481000000004288180000000c9103
  | 26 => 0x82200408000000001440c00001aa0110200000424122030000082a08408000001504880800001aa801020000025406204000004280c4080000014018810000010a201020000000081103000004aa084080000000048410000028086902000000008410300000000922040000104048810000022a629020000040012204000006a882408000010d410810000000064881000000000e10400000208144080000145324810000020203102000001000e20400000001002060000145404810000000060082000000000e102
  | 27 => 0x8a99240800001142048100000202649020000043412204000006280c4080000140214810000020809101000004000a204000008280c404000004100880c000020220902000001040620200000a020840800000004144080000192209018000045441204000008a88040800001150088100000200031010000041402204000000b21240800000140188080000000020818000005840204000004080c40800000004204080000000428810000005900204000006088240800000004304080000200071020000035440204
  | 28 => 0x80014404000004140081000002826490200000100062040000080804408000001504880c00002808490200000000c110400000a6a0240800000400188080000200051018000010504204000002aa0040800000410388100000192801020000010006203000008080c40400000000184100000102011020000025440204000004a824408000010004880c000021a801020000051101204000000b18a40800000814108100000288869020000010412204000008280c40600000003244100000000400810000032440204
  | 29 => 0x6090a408000010504880800000820910100000400122020000020014408000010100880c000019280901800001000a20200000808144040000101028810000010a09102000004240e204000008a9024080000105104810000012a0110200000424c1204000000018a204000014132480c0000102209020000020412203000006a80c4080000109048810000018a0510200000504c5204000006a902408000010d018810000020a05101000001040a202000008690240800001012048100000282429020000041012203
  | 30 => 0x218208000008100880c000000062082000000540620300000822004060000016214810000012a801020000005006203000008000440600000c940080c000020a201020000031481204000002001440600000c9214810000008009101000005010420300000a2992406000010502880c00000800910180000424022030000080824404000000001040800002126490200000435012040000080004408000010504880c00000aa0910180000000c41020000084a00408000008501880c000018a0910200000454c9203
  | 31 => 0x829824080000040008808000008001101800004040220200000648804060000141434810000002a031010000050509204000008280440600000c941480c00002088010100000000c110200000828044040000000024408000008201101000004048520400000800044040000115214810000028864901800004344120400000a290240800000000144080000102821018000010406203000008098a408000010501881000000aa0110200000404c1204000006a90a408000008504880c000021280902000000010d102
  | 32 => 0x21441000000004088200000000c5104000000021220800000004044100000000200820000000105104000000020020800000004344100000000820820000000041104000004a824406000010001880c000020220102000000501220300000829024080000085104810000010a01101800004240620300000208144060000081400810000018a2090200000254022030000084882408000004104880c0000102201020000040406203000008208040400000c12048100000282829020000040504202
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 51 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x0
  | 5, 0 => 0x3806c0d01903005c0b01502804c0901102003c0700d01802c0580a0120080200401001c0300500800c01001
  | 5, 1 => 0x58068158190100100302a01c0a40402804e0100201e040098128240460880702104007c0f0040160100201d
  | 5, 2 => 0x5e1082082c0800fc0703e07a0f01d83a0720e41103806e0d81a83404c0cc020040640c40203005e0281702d
  | 5, 3 => 0x1c0101600a05812c2502203a0c4248480840100e8170100682380402c0540204608a0101604401603021804
  | 5, 4 => 0x80101602c062160210300ac15c118560aa150298520a200c13047052010280310560b02784e0081341b84c
  | 5, 5 => 0x3c0283005e0be1782200c0ba0b01885c048158020310621502985b0b60d0200470620bc2d05906c10809804
  | 5, 6 => 0xdc00c040260da120360040d819c3586a07a1a4188310d0010338660cc010328040c80bc318130a003c31061
  | 5, 7 => 0x28050020080ee1d83a8690e80103981c03c03c360720140083882c0741c02a003062010008570de0f802057
  | 5, 8 => 0xba078188821021cc298800fe1c83f0110200103e8040840b03e07b0b81002d0040f40743c8240f00240201f
  | 5, 9 => 0x141f8188040fa1fc0a07c058048330310722184286b0d40b00a0340f6010420830621a010063
  | 6, 0 => 0x13826c4d09903c0184c0970082584a8941262484884212023c2108e0581404688c1162284388911021c28050
  | 6, 1 => 0xe22c8588b015e108570ad0842b0210ab1542a4540a700c2984c09e14a018520a31442845000613e2784e898
  | 6, 2 => 0xe2108578a91821085b8c014e2f04c0041302fc5f0bd1782385d8511742e4460b812e2dc5b00416a2d059842
  | 6, 3 => 0x1ae1086b0d51a834c690041a23406789819c334608cc196324650c9190108638c608423c628c418623c550c2
  | 6, 4 => 0xe23a0738e611c394720e31183884c0b11c22e87008e11a0c4438041be378460dd1b82206d8981623686c8d8
  | 6, 5 => 0x1f03a85e8b81ee3d87a8f21a23d05b0f30a03c8788f015a010778871dc2d8768ec1d6108030871d421c748a9
  | 6, 6 => 0x2124206590720c260828421961c41890414e27846903204108809000a22607f8fe1fa3f07d89000c3e87c850
  | 6, 7 => 0x22e2748b1152281086e1131700b08900412e228888bc2202a06000a0840107690f21c434860980840108590a
  | 6, 8 => 0x24e2dc798da24c3d84f12524848c0207110e488908982401088f91e23a21c8e0f000c46c4d8da1b44688c918
  | 6, 9 => 0x26a4d09993215a4c45a13013c4242112f1303ac9712d2584ac3892a2524440512816425c5a0bc15a21c778b2
  | 6, 10 => 0x28229ca004227e3305108e1964f88293d2782b40213b11e4e877804272010478b62704dc441361204c84c123
  | 6, 11 => 0x2a21086595029e230a714d1de3aca608c29645068935294010a49481ec51c21146008514a20a9286108a1130
  | 6, 12 => 0x192238ad8d8084230a40b1164368ad1592b03505b8062ae5587d13e13448c658712aa550758422a65485a08e
  | 6, 13 => 0x1d65acb51692ac5a0589671a859847842084594479642c62d874162130584b01022be4580315e1b4574ae0bd
  | 6, 14 => 0x1784c8bc93c2a45e04e1772ec5d4ba042268234b99232665c8b88042e04045416f2dc5b4050312aa2b4b6119
  | 6, 15 => 0xa01c4648eb130610910062bc4c8c19821b8604c00502fe4c0210421b45f8b49132fa5f0210310845ec0f17a
  | 6, 16 => 0x1ae428020d631c4084c0b70844b49910d0a02d80418d0e22c8a818c316628c493419e0b02818830e618c28ad
  | 6, 17 => 0x16265c8690a11c494cb1951186502119332457cc897d12e010b4890320108728bd0842f0a31321c2108c78e8
  | 6, 18 => 0x322698d288715a028211a410e1086f8b43466882814b3426800219f084568a919e33a670cd8b0168668cc998
  | 6, 19 => 0x3626c05a08d008454d78ef19e404d704235a554d61ab16429c5612e15e5605b9aa196254d48c93502e06b1a7
  | 6, 20 => 0x2f423c211bb374010601b91ca1404d1b821c3989b1b727e108db1b525c6d09a0040846cc4d9b220a018450da
  | 6, 21 => 0x843ac289c338414064842382108e00af2e2260df8710845b8df10a37a108210b600c2e4438970842e0de093
  | 6, 22 => 0x1ae6446b0b22042d06c1cb394428c081e1a2250e49c80082988507115a71c7b1c60084c85a050142714829c4
  | 6, 23 => 0x16e1088a006008108531ac084754ea1311522604c08720474c5e0ef3a45644c0873a2740211b139e738e69cc
  | 6, 24 => 0x20a5f8ee8a50083dc52004136770210cc10e2e8b98eb2ac76ca01463b4304c88c110e764ec11e3ae32c021d6
  | 6, 25 => 0x1924d8f18b21303a05d0b814c788f095e2a42608709b0844c8ef9e00a06645515719277ccc15f3ba010ef071
  | 6, 26 => 0x2ac5f0609022f6108bb87118a21c9a0423d4144758713d27a0080061843245b1443ce798f28ad14e2d8f219a
  | 6, 27 => 0x2107c8210eb130494f88422225f4ef0433e0338ab9ef1107b84d90514e2a4578423da328669ec21a2e8f59b8
  | 6, 28 => 0xc10821136204494709091ca1402100400c108fb88e008234388871c0010578423ec7d4cd1361b844cfa1f3
  | 6, 29 => 0x1e83044c0711ec3c8470ad2223a0f888c2942c8861cc2d27e87808a3f22604d9312f41c4280c3208368281f8
  | 6, 30 => 0x11c39902a0411823c7312314c80d0120111e140558871300110017c084140ff9fe0e244c800ff3fa240fe1fb
  | 6, 31 => 0x842a8b99de1924088b94841a83105a0a4124050415740c81cf904203c6206c13440c5540209b01066ce9804
  | 6, 32 => 0x41e2680212811c484188061181c4a11272962c8d40081922d09180419e350050b12608384c1012302f50219a
  | 6, 33 => 0x4140b0810e60e23b40309b0a083c4404e00c23d0a898164851098da2464bd08a1210e108982110084a908042
  | 6, 34 => 0x11c0c50f10e3e82305c149130520ab8501300182114043a26d0e1bc00c86d0d1214328609e8c924885cb4a16
  | 6, 35 => 0x1a20111380616e5a474a262a8894db93e2f23d8848984482b47b10544688910a202ac4c50194e29a87c60042
  | 6, 36 => 0x45c010b20c008458870a2d1303044c0500085bc022043108b04d1141648ac5922a058579148424502a8020f6
  | 6, 37 => 0x3bc5d06485046a5c859234296108388424668c8478424621084f20f10e73002230370109178ed2fe21c4c208
  | 6, 38 => 0x26283d1d23923a3982123816e408030040082d8cd00446e1c4288e61a6234c5a3601034c57850130324be8e6
  | 6, 39 => 0x18c32c0210118201108006062908f52411921c452097480228588042d26a054a3f0845451f23d478444b4a3b
  | 6, 40 => 0x48e4044c1483e4368569591960b04d84241a108d30501cc7684d9381ca325232454883449c0b110e3d886a43
  | 6, 41 => 0x49c934bb15540a930030ef17c2607b24b08440865a4a41e924211d1130360020b0400018742484062d853996
  | 6, 42 => 0x1783d929a524a2010ee2502668d44b8f62dc21c020ac26293c7d0ad0205fc7b0fa2226f0801a70084347f991
  | 6, 43 => 0x19e96c65a041922988099100c2bd2d0b83e4650d0a592fc9604d959182108ca2571129592a92b4a8260020c9
  | 6, 44 => 0xa02986d0ca38e520988d04c64d85b8a12466ad311364c22e1300061924947325f15e9782125d0842c88ca5c
  | 6, 45 => 0x87c4588081ec7404380416c9a881269196011342674cc1084800a25c600bfa65406990cd0422d23ac568b2
  | 6, 46 => 0x4e09bced84221a1093709800c9b4fd92e21a68d3607124a9ac210c11961c46092316c664cd1d41c04f057804
  | 6, 47 => 0x202780388b63e2350539002623fd3b15f3ba0104c0882266b93aa741309ccf192a1749784c0a64e49bd388f6
  | 6, 48 => 0x2662c85a00408424c808cb4fa9f043a0f15a568538e11cc2993d8da4f46213c99b4f09dcaa81e134450021df
  | 6, 49 => 0x1447b4ed1ec008778be2813e44c4591ea12c2dc608920ec0114004212c248bb1e61a225c021853ca9fc4c27e
  | 6, 50 => 0x2224c4030ba118a140f0c15081407b004084a0d2ea10322010ba04208428d411ef0a00b09b08f13c108ad8c9
  | 6, 51 => 0x8304548871762608128a1700105f289202a20210ed50e26d431f22ec3e0bd0b73104cc7b09b2624206d089
  | 6, 52 => 0x214a390e8d127825c6428d298484d728c0083849289313052880a721dc5fcf192341e2a8b4a8b13010843a5e
  | 6, 53 => 0x13c48d4900a11c6a04389024a230538d70082a94880400c40c6b042156408a40874009a04c0da520a3c74071
  | 6, 54 => 0x3bc260828d5084108e820c00848c688873bca59030040100104c042406a54718e8528a4ce980a16c534828d4
  | 6, 55 => 0x5364184513215e1094d0da22aa640f29800c018b68fc1f63a84c0972464c0d38041e68105399a370a5c438af
  | 6, 56 => 0x3b224c9888711e5b891a434baa7c47a9e24633d4e9315382c4ba12f1b426108a50008368658f613632c85a03
  | 6, 57 => 0x940190f8422143987b2a3126019510040081c4552a150a010280c0540474aa8ed00825cb49a706221c608c9
  | 6, 58 => 0x28c3a08faa9550010688981d28985693554e4bd531b71685e41624300c8902822d54a1091107121ca90160b2
  | 6, 59 => 0x1f044486a551a24515793f55c25c588d42ec288b4923008ab4659395587c8cf2ab39810889aaa10e2349a871
  | 6, 60 => 0x1a655c9804212e018a8ab513469c43ab44681c5598063225f89e10713651c86ab228826053ab10a05d086ab0
  | 6, 61 => 0x3725fcaf9691305440327c5748f55c88e0084c4bb2b82662e05480a56e454439482023ac538b81b0564022b6
  | 6, 62 => 0x2d248d5f2442705e1550421362e091abd10eaf0991781b44946c00616e5a95d967084520cd96a0a001045004
  | 6, 63 => 0x5861093a2c214e4c56090e2467f8bf8e1580260568870841c4f30b43702dc021943b27d4be00411e0215f8a9
  | 6, 64 => 0x49e3e9648ad260010212c8498938590c117c4b84ba86130a2d6380658c578c52c5588108609fb1805cc57842
  | 6, 65 => 0xc57cca89e59a81047a741b0408c48cb16223c809902ac3684e0083222c8742cc596a9ca4aca12eaa402087
  | 6, 66 => 0x14c6754d0b4290304032d011e4c56799c2b2a18cc2ce11c9dcbe9551f63a0461d90846603892b32e5fc4f098
  | 6, 67 => 0x1ec21c9e2615a66a5302d234c011002d122829d52842084010aa8cf34825c4381023268c210423485b45689b
  | 6, 68 => 0x574b58439313682c4c013f3644c85c1692d2368d88985aa1414c93716eb50d709835a6b107871008340d6804
  | 6, 69 => 0x5481c4022db00c108021fb1201082126b162108580ef5b44d8b48b222a2c46d2d91149616c2d700c108daa99
  | 6, 70 => 0xa22d9702c65be2c8748515bc0c4388420086447b0970e22bcca008540a9ca52dd0e201847adc4de010e08ec
  | 6, 71 => 0x27d00c5685312500c108210425c64040220f5c43ac212e1
  | 7, 0 => 0xc108022f45e0bcc442f25e2b997804226810977aee5da43573aec322bac282ea5d2ba173ae65cab90210bc
  | 7, 1 => 0x22abb0021315f825c032f55540185eafb5f4be4678cd5cc8117c2eb5e26e4868875eebd9788a719abad7a871
  | 7, 2 => 0x23c9c5819695e8b705e1b960421d80b005d83ad7fa7100c268022fc3364597f04212e109052033dcbf57a2e8
  | 7, 3 => 0x6029c5868065e68698610d616bfd7a87108421d80b0a5e8aa9633094e2aa98430760c33582af12fe445822f1
  | 7, 4 => 0x152c5d8b1f5134ba577b152625b4990b66281097e004626bfc280a95e86e421312622c417384261e231872c7
  | 7, 5 => 0x630109053125ca1c4212ed21ac6d8890d3dc4d84d10d634018fa991632bed822ff62abb18c13219ac4902042
  | 7, 6 => 0x64810973042008c8d0b0a0644c08e6321640bf120050554c7d8f0cd63a7d4dcaf50081c4282ff3727d57fb1c
  | 7, 7 => 0x66021c2831165e1c55508d10ec1c2132e370cb596042656ca8030cd00cca50d006650c9d6331321ac9992b08
  | 7, 8 => 0xc43467b0b1d04c57bb3412e38599a40084bbd81a150a0cc85eb110841404390d398c658a3313ea2d854b20
  | 7, 9 => 0x5decfd9f2f266acf59e087008bc438b3b336ce93887100cce590b3821acdd9b3350a0c2d78af11d0cc18709a
  | 7, 10 => 0x66ad084384266c868dcb416545b4030c600c1085499b26cd019e042008108fab160e20184c042372bd19f333
  | 7, 11 => 0x8d14022aa37285595b4466c01155042650b197f8d8084cf8758423701098b85064040978842084109a1887
  | 7, 12 => 0x2644340234e00880c031f569abb4548a9084d31a3b4b00c5e9a52aa0082a42834966cc4021312690d1d9ab46
  | 7, 13 => 0x5ee4348a1360e22a57e353178b98e6115084d4983b210847d58a9366a2d41788cf00c43576b0b21ad3d02004
  | 7, 14 => 0x134bd1789f569cbc578b1222c1c5ab8061529459e0e86acd55aa32d5e266d9a99b21ad04fa8045e2010e62ec
  | 7, 15 => 0xc141ae871266d70211323e47d470b5b1927d46010d6b466dacb5821c36086af1624a9163887008261791f5
  | 7, 16 => 0x192d99b2887610b91b2b64656d8c8a8716c4cc4280e828cd8498b6018caa843842084d7cbb2f5336d78032f2
  | 7, 17 => 0x640bc4503251d0da486ac6622645b430764021c022fc6ce5190aac6084b9c89aec6544d8210c9264435848eb
  | 7, 18 => 0x65abc5b7b0a23ccf90220a22ab18030886dc261b6b3e10e21d902f15eedb16319b67cdac8a98422ccfd7d36a
  | 7, 19 => 0x5d8c15bab2b624dd1b9b726e210973356008c41550066221084384221acb578804334dc17f1f16782dcb4b39
  | 7, 20 => 0x5f82688ab7858c4342817f6ca0199899b336c28b4ace612011522f12dabdcfa89a4089c4438a76eebb1bb204
  | 7, 21 => 0x5c8239be84226221d7ab7c5dadec6688717ade95505021ade5202aa5e266c43b0710ecd88a0500e2454cd90d
  | 7, 22 => 0x6ac109ad8da5ced8c8a8426feaa8b6af467c2208a07100c6e4030e8084bb03899b68e9c5771055e8df920050
  | 7, 23 => 0x4343ada396d3720195531000c43596b81700c2c022eb60c4352000663a335889f16b61095533f5e22c4210e6
  | 7, 24 => 0xa046dc3af54fcdfdc20506d8ca886aec2f41c5c330270a011c22401920104d2ff7066e58f071130e0802004
  | 7, 25 => 0x264e31888065d6811761316ca019c58426b0bc4fa84258c108210067145e955389640cf1838713dc14178b88
  | 7, 26 => 0x5e2518032f4716c0c0304271caa9a4004554e347b09a398c45812f14085e8fab2567e018ba88754810978b25
  | 7, 27 => 0x68abb08a3585eabc467b25192b18031b86f6bacbd0065ee3ad9005019a518032f13720119b31a084bc582114
  | 7, 28 => 0x180cfccd99b00cdfd9e10d372bb4212aa21cbe190842708e48bd311134141c891410ee41bdb8f2ac260438e1
  | 7, 29 => 0x5540199513172a5d8022c6084aa8439f5658c4d9e1337184d88a394140bb08f0ed00cd5c21392726cac02004
  | 7, 30 => 0x640bdd7884273201838b982221c5cb91672c414282ed10ebd5551130e224dadaf50e2d6da9b1062a66c21140
  | 7, 31 => 0x70c1419e3206b6cf9cdb3610e4782139a00821c86b3c08438486aaa134aa8210a908421dad87165a21c21042
  | 7, 32 => 0x624be1cf10d5541c5a037300cca99099b6583a1a099b64a7c49a2f521a2697890158c7d5ceac667cca838b9c
  | 7, 33 => 0x20ae7dc409e336b90fa8506582f5950e13ea6e40320367eca9c0af164ac4886afc5eeaa9a332a62ec10211b9
  | 7, 34 => 0x7444080204269ce85a634b21ac45d02f15e2cf1978cd00c1c5b910d696cc00233f0e2cf19f146624c9463336
  | 7, 35 => 0x73abd0460425c84357a20450201995b0b74a451890422d2cd8283a467c108282f767ee8d760c1622c9491a15
  | 7, 36 => 0x5d61c5b38065f4e9c21175168109d33536a8bb19e00600c455c22e619acd886ac60e248c030715f023988004
  | 7, 37 => 0x406bc578b843361098735b678cc8a33202f6aa8032aa548109d62aa5e8eadd52f1752ea1a1b0d19aaa8212e5
  | 7, 38 => 0x4e2109d79156c27d4032f70a0384fa84200c011760b675c811d690d336d759b04240666d740e121a6e421115
  | 7, 39 => 0x608bfd76333226bc5aa00466cd94212e85ee325a6307624ca97a08d372d94438426600197b8c900cec06d2ff
  | 7, 40 => 0x10ebfc6d39b766c1d8a9b9084cfdd931060ec95550cd21a21dc9146408010031cc680141d8ba7084b18211f5
  | 7, 41 => 0x336d2003392084bc886ae5152d194433e5e8019552fc0e2eadc69b900ced178b0410e25d78b3f26c21d882f7
  | 7, 42 => 0x620dc15510276a21c212f400cdc180af66de5182104200c019780040a0c44a32f11d04d97c2f65fe9c595b12
  | 7, 43 => 0x76e260cd10d58cccca331f10e435db00411a33d5216d20a434212f1202479852f45d6ea4868423e4db0e6050
  | 7, 44 => 0x11c33c0238d62e01838aaa0e2bc58bb3010e434a3006180aa80313165638487006682bd1050cf554ea42130d
  | 7, 45 => 0x4e6cf58210208432580b0d62abcd750e86184345b99b7361c5dc317008d9478842336d11892c60a01c44c320
  | 7, 46 => 0x845576bbb08466c2131563201086b3564e1083896d5e480d0236e008109dd386228c55dc9b939866d88b54
  | 7, 47 => 0x6567d42117663e955b905019abb0998976b6bec213a0754b95aa1b9554d4c733040841c4dc9b97787b864af4
  | 7, 48 => 0x620bad81af158cd058130a6528697e042640efd788cd548b19df050716d750b322602ef57e9bc19a444032fc
  | 7, 49 => 0x656aa821332766435e032421a7d58ab140a090185b085f8e19ce8a95e8901553045e8bc4020970844d821114
  | 7, 50 => 0x6b6f0975b38654bc48699b00c3d80333022a38578b0d1ec325cbba608466d89191782c44388cf1c2c5475b61
  | 7, 51 => 0x5e448d78bb455414003372336b18211b866abb5acbc348021dd7b3c7227d4cd99a26c26821050578bc4281f5
  | 7, 52 => 0x6ca109720875e2c617632c10ed50211f526c3340200478a1c57c3100e25d866842228c55890507884cd88842
  | 7, 53 => 0x845e9b30e1372aa9e4328610c447699b246cade397f0e281175b432d2b197b315654f189b1055d610838b35
  | 7, 54 => 0x622bd88695600cbad7b87168e6459faf608421d9299b084d59982aa792bbd7a08721a435b2b670080182139d
  | 7, 55 => 0xc1c5892f179466c6c0e110ec54438b600c018732fc656d6038b4510ebc58a9290e24082113610e66886b4e
  | 7, 56 => 0x5e2f2d9b33062a66d630eb13066dba8cd5d20105490d678d5889b551c24d866b3e782ec5b380665a810dcb11
  | 7, 57 => 0x6caf3d7631d126ed57210d372cf8388a92fe66d520422d2010213040081c486b15152e75e73cd084f04213cc
  | 7, 58 => 0x7a0e307b00670e260708e6620435b0356554269788e110e019af9343d4c543890d12e335788425e4d9454842
  | 7, 59 => 0x84c1976871480010dcaf50a01c4033d200cbe1828425e2c5d9800600c01866b35660b9188bd108430585915
  | 7, 60 => 0x21a33dc0b6c5d8bc5b90982664d82120a61c5e8faaaa6543a1a28041c2235b42f565e43402071616d58022f1
  | 7, 61 => 0x844359c8f6336bc5938425e2b9978b2b11c1088699b5e41089b1b91184359eb7e1da7d5e99f558c10998006
  | 7, 62 => 0x62ec488a2f766ad81ea2a4204db9a085010e7d58290d17abc44384200cc84988b40e2109630060a03a1762d7
  | 7, 63 => 0x821da237b008bc977b1110ec0867a150842208a33f680bb1638877382a58933c4a2cb9863095eed99b2af4
  | 7, 64 => 0x10ece0cd2f1228bc5632e6480cf9c2af4640bcd843c46f001086bc9372b917505010e018cd8ed3e21400237c
  | 7, 65 => 0x61610898b1e228c1955358480108212f86b6019550b1434c416304222a21dbfa0500801043b367aa85905087
  | 7, 66 => 0x70a108fa806084f5dad915262c457fbd608433c808064107c860b1e6d2bc843bad6aebfd38b6e10e1c486af2
  | 7, 67 => 0x6b0109c493664ab1886af70843247419b682c09900425ea5fc6699b58ce107413662e435552c710e10972b5b
  | 7, 68 => 0x616aa8210986801092033f084018fa842372c49ec3a61cc5e97e314654c95bcb686cc335788505e4d297bb9c
  | 7, 69 => 0x6b021d7699b61443578af166abe16333f2f401992aaa640c0c023b67b2109b90426264346090d084dfc21042
  | 7, 70 => 0x42ed5ccdb92084e50a308c554d9573b3c6561084d39464a4358bbda08410843aec0843b58835421ad75c0842
  | 7, 71 => 0x8828033dc5e6d44020f655445421114008d4d9f3726fec2d76006168f6d201b9626109632e6718c459008e
  | 7, 72 => 0x3ead619f2f5480268cd90d0845584389810ee4c21331134f6572b2d0a010866b24622aa82831100c4557baf1
  | 7, 73 => 0x624cb172335134c40869013729c578af513466ccdaaa7a4bdcf90b7616bc821050336bc45bb544802a4dcb58
  | 7, 74 => 0x78e109b588758c261553dd3347d59035076cd18dcaf1480e510b10d3ea2a5552f5620bd04390d0e2108cd806
  | 7, 75 => 0x554c2d9e0425de900280065f05e9730c07620117aaaa58c439723033720108690d00cc80033041c2bed743b1
  | 7, 76 => 0x69840578a1a5e8018f908755421d4084219a6e0211b942a1098f0a9700bd0212eb10ed94438506ccbfda5936
  | 7, 77 => 0x7be21d8f1ba10ee042800667c1088684214061486b7c776f799e17a4063a1772e621a108032e40846e5cc2ed
  | 7, 78 => 0x7c666ca310d2ec108032a4084f8803304766bd4213a93ea6e9ccaf47c2d05d59f2084cf0280421d6f81882f1
  | 7, 79 => 0x4a2bdd7599b2f46e04d0cd222d38603365e8bc5888423ea2a4873b3622bc4770cf110cf178842554f919e098
  | 7, 80 => 0x84cd9022f569cc157333666024df3ac75e83a0210cd756b91553754e2cd88699b7cc335af9b9660aa9f2aea
  | 7, 81 => 0x69a01043806616fa06325771621c5bb540081c486b9414001843887008e9db0b1200cbcc4b8875c8bfc03350
  | 7, 82 => 0x10e01176b3811a6e582394408c518b087372eadf488742ac218d1b9084ba4ab04277633da10715fecf981087
  | 7, 83 => 0x6e44359cb5b622019552f45da7d57885000cc086c2f66de444212e662aaa9f5bca3ea3a138af3414fa8f909e
  | 7, 84 => 0xa029d8a2f15e27b9550873eac84211140e2c459e12337221df61f5226cf8389cc6dc141b8132372bf17c134
  | 7, 85 => 0x7cc4d9873ee66c519d59344e2ba1c6aec5e8bfc0233371ac48cd8715e2c7c022f128c011a42e622afb5888cd
  | 7, 86 => 0x7de45043b15622335982aa10ebf0211f5336de172146008f3c38a817c6c25751f5610385789465e8d8067a64
  | 7, 87 => 0x82c5b3af81b4bfc6688e5dccf9f827121cbdcdc88c0083ac032eb5e49417491e336db9730985f04358a2eb
  | 7, 88 => 0x554ea9789f15f625df9887110019a9ac610e1417a30610efc9f8bc463066c0212367c66c498870a0d2d0d10d
  | 7, 89 => 0x10e4d99027121abfce63b1134435550b4710459c58425d8334211140a0dc9882f711ccd4283181823353888c
  | 7, 90 => 0x336bd58aa7a5ee260388420e21c40304260cbc5c33e510e4780332f6a2bd1f0322370011803083726e4213f4
  | 7, 91 => 0x690cb1843135fe90054ac612ef95740d82ec4c5ad8f61d6011872156044cc63093008bb5a0af122a66de0887
  | 7, 92 => 0x7163357680626c21dda09a7ee1098d08768afd97a26555424dacbc33ea614cd94600c6e4031750a0fd486af1
  | 7, 93 => 0x6540195504221a645fc8047224d8539146c85e9c21b958cd015831076aa04212ff654018740bd5e2334213f8
  | 7, 94 => 0x74e1400232c5d6109a9b6267e018213441c2fe9929365e4c984380423c518212eb5ea108fa8716ca73043842
  | 7, 95 => 0x62e011e51f51341c40300421abad3910d5dabb58cb1126cca9b9006084cc1550710a0855978a06accc028006
  | 7, 96 => 0x85fd7dbfc10efeda09f50a0ec55bb062d221d85b9b61ed6c9b00467cbb5788c0600434742e76f8b180210e
  | 7, 97 => 0x728108210ee60a2f18b30764ebb19faf1008cd45eaf75f69c573901762aa9ab0044086e4213fd600aa976097
  | 7, 98 => 0x662bdd7bb667feff98abb56a8bc46685019a21c43aaa2620188aa7c37266c9b2ec5e2c54438066786458c10d
  | 7, 99 => 0x26c21d7780660ad019b11410ec458a842182cfc548877cad50033255d8c4443b4421a33d7890d3ea6e5d3b35
  | 7, 100 => 0x22ac99552ed00c4d8389f55e8108033042ec1c59f08768e334030424081c4dc9f5744bf44c32b69ac44dcb4c
  | 7, 101 => 0x8023854db3066021dad8cf5e2bc60027158cb1ced04226cd15868cd1c221ce63085f0bad78b30336b9803042
  | 7, 102 => 0x67e3059a9b9680811889ba4063857b97a7e87d59f327008be05b0065e40105a30b660c2d792400e2018a3367
  | 7, 103 => 0x5e2e499733173651976b6158c6e4033355c892db9071516c81b80040e2011894037ccca8742e55e8bc598402
  | 7, 104 => 0x554811940870a0c545b9b8408cfd763513ea434438425e845192b0971ab1d9ab3e0a00117b8426242c5b2098
  | 7, 105 => 0x2f4450868040846e5023457aa278283815e251978b72228bbc669f55da730cd931792bc43885066ac09b3a90
  | 7, 106 => 0x640109022eb622010cd842808b9d90ae6008b99553980846e5388420840117bb4813cbb1738040a05fc6010d
  | 7, 107 => 0x1301c4708cf398b948f39d10e0197db11008d6db931180abc573042372bf8023110a07d40231e76cd8973380
  | 7, 108 => 0x1da21d79406008d28cd88710ee71ac0d816eb19552f36fec29982ed084df84d0870e23d8538425daaa821087
  | 7, 109 => 0x3ea90176b02682a65e90710087d4a32f500cd95790066f41c5928cd654769aeb0a70c3ac280cd084e760399b
  | 7, 110 => 0x3724d977b0a60ebdd96311810cfd9a88764abed823035546e4992f26fe7d584b0b222109bf2407b4fad4d006
  | 7, 111 => 0x554e50868420a02a59f2f75febc4b6842480451ed071812e0175b533eac75d98b15eeea8dc8da0e2bacfab5b
  | 7, 112 => 0x84109b32f40e2cf19510d5d840875806708019a89f5008e1e0580400c335952f4008bc60513621a4d843871
  | 7, 113 => 0x5d61098417a5e233decb2c00cb99c9b3f5542782110d64af6578afe6b6108dcafc228c90cd956084019f2b3e
  | 7, 114 => 0x5e644d9510d620dadda2ea21abc59b0cd62021d6333e5cef4838afb67ce2d81ae7336bb002004152c4988842
  | 7, 115 => 0x722bd486ae7372dadf708714e855adb0464a901890e810ebc9633b61341c5ad91400c5e97bb2008410886ae7
  | 7, 116 => 0x84434fab2a0e227838af4398eac549b96f4c2cdcaaa2ec9019f80413022099a716bac958884210e140022aa
  | 7, 117 => 0xe221d930041ccc559735b63a85588bc14807d4fab73084140b68046166e4ab32a10ef1c02240268e4a061f1
  | 7, 118 => 0x8281d38da81cc959f8e881abfd63325008385950985e2c1cdc0425e2c2c75aaa5e8e655531558c900ed004
  | 7, 119 => 0x2ec011768875e214163314266ca8dd2f440844c033217947d5810a726c4d846842180bf0588a93225199f90e
  | 7, 120 => 0x62233c2138b5cebdc472ec622ed9888bc5e21c4462aa64233da5b735d2bc5013ca7c625cbd04226d03c988cd
  | 7, 121 => 0x71a3349b134084e21d3be4554f985a0420083a054aec6b2811f29f56e4b1c21004680cfc5e17a655040e6325
  | 7, 122 => 0x84361cdb0466cc49afb7200c2c4bd0043e421c6d33042a5fd732ec5c8bb4b488d084c80438e15e2ead83146
  | 7, 123 => 0x4802d0bab8d74c810022f160e279ddb810a04444390d08421c43b9d5ea5d59b04218cd2864af458cd9c21307
  | 7, 124 => 0x11ccd938aaa5541087090d67cbb446006554b1987321608cd4210eb804d396332010ebe98587137210990071
  | 7, 125 => 0x21ac4886ac616e108ab2f410e1c5900986ba1097e0cd3722d0743b55e8ba178936336c60031696b01097baf2
  | 7, 126 => 0x6d23356299b5e2ba4a32ff6661c5a40715540197b9f5666e18868cf6e0ed00200622a01988b0a16cc4d91411
  | 7, 127 => 0x6a2f25cdbb321a108fa89713c334bd33e5e2fb886b095e84356330d826bd0022c6824ba19004215266c21004
  | 7, 128 => 0x134bed7e386084109551051b4aa8212ec5fede19b32119a48c8997a372018280c0
  | 8, 0 => 0x26d05086c188364340208783106a0cc16830e39cc31782ee08fa90d0850584388770421e0ab076a401a0a087
  | 8, 1 => 0x8286e5a90cd828c0866b6571c435c72c655421d83b20838e617db17828e388688771cd519a416372e3981087
  | 8, 2 => 0xa0e382841d604d21a92ec554cd1889b98324356310d604019903110e2c4086b0783001177c146a81c590c17
  | 8, 3 => 0x6084340235210ee099a0067044360e3987044344390d82eaa98890d084c120e8875ef06d8841e0e307486c15
  | 8, 4 => 0x19aaa8fab020e2e0843b5283c108cdb0210ee0a0c2ec83905584398832cd195c1b60e019761f5008c816341a
  | 8, 5 => 0x6a506c4384283cc0a0e8cd08410a0ec1c656cd1a441b82b075a904282cbc42110d83306d8438e0841c60d382
  | 8, 6 => 0x10ee08032fb6a4d2043887642109c7352669070fab5226cd4963416622cae0e90d21b05e0d887084c0a0e365
  | 8, 7 => 0x83ce3886b177304360c41a83043443b4882a435b2c1e5deb197c41510f055c134819a21e0f1f521ac460ec14
  | 8, 8 => 0x337058fab176044360f0715dae0838c1a82ac080207110e1c4cd88771c10843b6510e4342138210e43581006
  | 8, 9 => 0x7041c57bac66410509b33e19b051c735421a21c43b8271d0758138e6684360b10d71d059cc0715e2e08cdc16
  | 8, 10 => 0x8364360a417554c0a0c050554e398899b834c09881b982d0560e352604d2043b8221ac0a0e10d83506486c14
  | 8, 11 => 0x6a41099a050830c860cb486ca019a92f883aaaa0d1b90844360e10d10ecad8130482a21ccdb7258c4360ab98
  | 8, 12 => 0x19a1420b38e83d05c43c1a83ac217d90d10e21ccdb480e221c388063370598110d66907443c18623055cc334
  | 8, 13 => 0x8506d7c41b10e3358bb9810e1c58141a10ebc60a0425f6cd20a9f521ae6177b5219ae397c10d5db06a0caf7
  | 8, 14 => 0x10e21d634196a4c820ac1c08421e0ab5210ec0990c1c6a8d520e41883221dcc33e836bbccdc1510ec0a0bb04
  | 8, 15 => 0x21ac460c39869105486aed620d4828417836019c14195e3055c14157047d5a910d6a4e39a93526a4434cdaed
  | 8, 16 => 0x58d051c738e67c43421304372cd1c73025cf07a0bb5282ce3a0f38e83cd20032f15df0719f417554dca0b9f5
  | 8, 17 => 0x6e4bc486b0837243486b8e55421d7c38283107486b8e008dca0f418704435a408710e435a404221b06043c14
  | 8, 18 => 0x83706a0f0716a414043b1121a4343887121a6e60e0066a43344388770421dc132167ce382138210ee0a0db98
  | 8, 19 => 0x6e421d9a41e704c0a0c88721aaa9a43985dac5c28087705075c12f7622c099a087604c420ac14604e099090d
  | 8, 20 => 0x62221e0a88782c4360db1010f055842e76a50760d8875ce43486c19604c1d633207047d57b87182a6e5aa41e
  | 8, 21 => 0x21b075cc2f173105573afb83b069a42ef7044360d087609069a910d83a3357888782907086afb82ee3955087
  | 8, 22 => 0x832435a94158321c5c730871d0660d08760421e0b3025d907973ac68304358110d83821dcc41a604c4438b48
  | 8, 23 => 0x82ee395508710f05c43b8e82a1c60bc1621b05c43b025e30560a8cd009055a939882ad4a0ab52828b1843804
  | 8, 24 => 0x195c193724d978804
  | 9, 0 => 0x4343888721a1c4438710e221c3887121a1c4438710e24343890d0e21c438871
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 14 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_15 roots_15 5 s ws hint
  | 1 => checkCutEntry dom_46 roots_46 5 s ws hint
  | 2 => checkCutEntry dom_55 roots_55 8 s ws hint
  | 3 => checkCutEntry dom_59 roots_59 8 s ws hint
  | 4 => checkCutEntry dom_47 roots_47 9 s ws hint
  | 5 => checkCutEntry dom_27 roots_27 5 s ws hint
  | 6 => checkCutEntry dom_31 roots_31 6 s ws hint
  | 7 => checkCutEntry dom_29 roots_29 5 s ws hint
  | 8 => checkCutEntry dom_43 roots_43 7 s ws hint
  | 9 => checkCutEntry dom_51 roots_51 5 s ws hint
  | 10 => checkCutEntry dom_13 roots_13 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 11 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_63 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_15 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_46 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_55 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_59 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_47 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_27 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_31 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_29 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_43 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_51 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_13 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_63 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_63 goalM u ys) : RunD dom_63 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_63 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
private theorem z5_288 : ∀ i, 288 ≤ i → i < 295 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 7 288 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 295 → Z 5 i = true := (range_split (range_split (range_split (range_split z5_0 z5_16) (range_split z5_32 z5_48)) (range_split (range_split z5_64 z5_80) (range_split z5_96 (range_split z5_112 z5_128)))) (range_split (range_split (range_split z5_144 z5_160) (range_split z5_176 (range_split z5_192 z5_208))) (range_split (range_split z5_224 z5_240) (range_split z5_256 (range_split z5_272 z5_288)))))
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
private theorem z6_1232 : ∀ i, 1232 ≤ i → i < 1248 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1232 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1248 : ∀ i, 1248 ≤ i → i < 1264 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1248 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1264 : ∀ i, 1264 ≤ i → i < 1280 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1264 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1280 : ∀ i, 1280 ≤ i → i < 1296 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1280 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1296 : ∀ i, 1296 ≤ i → i < 1312 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1296 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1312 : ∀ i, 1312 ≤ i → i < 1328 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1312 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1328 : ∀ i, 1328 ≤ i → i < 1344 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1328 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1344 : ∀ i, 1344 ≤ i → i < 1360 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1344 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1360 : ∀ i, 1360 ≤ i → i < 1376 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1360 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1376 : ∀ i, 1376 ≤ i → i < 1392 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1376 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1392 : ∀ i, 1392 ≤ i → i < 1408 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1392 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1408 : ∀ i, 1408 ≤ i → i < 1424 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1408 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1424 : ∀ i, 1424 ≤ i → i < 1440 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1424 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1440 : ∀ i, 1440 ≤ i → i < 1456 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1440 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1456 : ∀ i, 1456 ≤ i → i < 1472 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1456 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1472 : ∀ i, 1472 ≤ i → i < 1480 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 8 1472 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 1480 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 (range_split z6_48 z6_64))) (range_split (range_split z6_80 (range_split z6_96 z6_112)) (range_split z6_128 (range_split z6_144 z6_160)))) (range_split (range_split (range_split z6_176 (range_split z6_192 z6_208)) (range_split z6_224 (range_split z6_240 z6_256))) (range_split (range_split z6_272 (range_split z6_288 z6_304)) (range_split z6_320 (range_split z6_336 z6_352))))) (range_split (range_split (range_split (range_split z6_368 z6_384) (range_split z6_400 (range_split z6_416 z6_432))) (range_split (range_split z6_448 (range_split z6_464 z6_480)) (range_split z6_496 (range_split z6_512 z6_528)))) (range_split (range_split (range_split z6_544 (range_split z6_560 z6_576)) (range_split z6_592 (range_split z6_608 z6_624))) (range_split (range_split z6_640 (range_split z6_656 z6_672)) (range_split z6_688 (range_split z6_704 z6_720)))))) (range_split (range_split (range_split (range_split (range_split z6_736 z6_752) (range_split z6_768 (range_split z6_784 z6_800))) (range_split (range_split z6_816 (range_split z6_832 z6_848)) (range_split z6_864 (range_split z6_880 z6_896)))) (range_split (range_split (range_split z6_912 (range_split z6_928 z6_944)) (range_split z6_960 (range_split z6_976 z6_992))) (range_split (range_split z6_1008 (range_split z6_1024 z6_1040)) (range_split z6_1056 (range_split z6_1072 z6_1088))))) (range_split (range_split (range_split (range_split z6_1104 (range_split z6_1120 z6_1136)) (range_split z6_1152 (range_split z6_1168 z6_1184))) (range_split (range_split z6_1200 (range_split z6_1216 z6_1232)) (range_split z6_1248 (range_split z6_1264 z6_1280)))) (range_split (range_split (range_split z6_1296 (range_split z6_1312 z6_1328)) (range_split z6_1344 (range_split z6_1360 z6_1376))) (range_split (range_split z6_1392 (range_split z6_1408 z6_1424)) (range_split z6_1440 (range_split z6_1456 z6_1472)))))))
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
private theorem z7_1824 : ∀ i, 1824 ≤ i → i < 1838 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 14 1824 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 1838 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z7_0 (range_split z7_16 z7_32)) (range_split (range_split z7_48 z7_64) (range_split z7_80 z7_96))) (range_split (range_split z7_112 (range_split z7_128 z7_144)) (range_split (range_split z7_160 z7_176) (range_split z7_192 z7_208)))) (range_split (range_split (range_split z7_224 (range_split z7_240 z7_256)) (range_split (range_split z7_272 z7_288) (range_split z7_304 z7_320))) (range_split (range_split z7_336 (range_split z7_352 z7_368)) (range_split (range_split z7_384 z7_400) (range_split z7_416 z7_432))))) (range_split (range_split (range_split (range_split z7_448 (range_split z7_464 z7_480)) (range_split (range_split z7_496 z7_512) (range_split z7_528 z7_544))) (range_split (range_split z7_560 (range_split z7_576 z7_592)) (range_split (range_split z7_608 z7_624) (range_split z7_640 z7_656)))) (range_split (range_split (range_split z7_672 (range_split z7_688 z7_704)) (range_split (range_split z7_720 z7_736) (range_split z7_752 z7_768))) (range_split (range_split (range_split z7_784 z7_800) (range_split z7_816 z7_832)) (range_split (range_split z7_848 z7_864) (range_split z7_880 z7_896)))))) (range_split (range_split (range_split (range_split (range_split z7_912 (range_split z7_928 z7_944)) (range_split (range_split z7_960 z7_976) (range_split z7_992 z7_1008))) (range_split (range_split z7_1024 (range_split z7_1040 z7_1056)) (range_split (range_split z7_1072 z7_1088) (range_split z7_1104 z7_1120)))) (range_split (range_split (range_split z7_1136 (range_split z7_1152 z7_1168)) (range_split (range_split z7_1184 z7_1200) (range_split z7_1216 z7_1232))) (range_split (range_split (range_split z7_1248 z7_1264) (range_split z7_1280 z7_1296)) (range_split (range_split z7_1312 z7_1328) (range_split z7_1344 z7_1360))))) (range_split (range_split (range_split (range_split z7_1376 (range_split z7_1392 z7_1408)) (range_split (range_split z7_1424 z7_1440) (range_split z7_1456 z7_1472))) (range_split (range_split z7_1488 (range_split z7_1504 z7_1520)) (range_split (range_split z7_1536 z7_1552) (range_split z7_1568 z7_1584)))) (range_split (range_split (range_split z7_1600 (range_split z7_1616 z7_1632)) (range_split (range_split z7_1648 z7_1664) (range_split z7_1680 z7_1696))) (range_split (range_split (range_split z7_1712 z7_1728) (range_split z7_1744 z7_1760)) (range_split (range_split z7_1776 z7_1792) (range_split z7_1808 z7_1824)))))))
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
private theorem z8_416 : ∀ i, 416 ≤ i → i < 420 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 4 416 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 420 → Z 8 i = true := (range_split (range_split (range_split (range_split z8_0 (range_split z8_16 z8_32)) (range_split z8_48 (range_split z8_64 z8_80))) (range_split (range_split z8_96 (range_split z8_112 z8_128)) (range_split (range_split z8_144 z8_160) (range_split z8_176 z8_192)))) (range_split (range_split (range_split z8_208 (range_split z8_224 z8_240)) (range_split (range_split z8_256 z8_272) (range_split z8_288 z8_304))) (range_split (range_split z8_320 (range_split z8_336 z8_352)) (range_split (range_split z8_368 z8_384) (range_split z8_400 z8_416)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 24 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 8 16 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 24 → Z 9 i = true := (range_split z9_0 z9_16)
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
  scr dom_63 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 6 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 10) (h : RunD dom_63 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_63 roots_63 goal_63 11 := by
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

theorem low_63 : Lower dom_63 roots_63 goal_63 11 := S_63.noCircuit

def target (x : Fin 6 → Bool) : Bool := (2482084761690876668 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [4, 0]⟩, ⟨.or, [3, 6]⟩, ⟨.or, [2, 7]⟩, ⟨.and, [1, 5]⟩, ⟨.not, [7]⟩, ⟨.not, [9]⟩, ⟨.and, [11, 0]⟩, ⟨.or, [12, 10]⟩, ⟨.and, [11, 1]⟩, ⟨.or, [8, 14]⟩, ⟨.and, [13, 15]⟩], 16⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 target 11 :=
  ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

def ptN (r : Nat) : Fin 6 → Bool := fun i => r.testBit i.val

theorem row_data : ∀ r : Fin 64, dom_63.testBit r.val = true →
    roots_63.map (·.testBit r.val) = List.ofFn (ptN r.val) ∧
    goal_63.testBit r.val = target (ptN r.val) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 target t → 11 ≤ t := by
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
  show 11 ≤ t
  have : C.gates.length ≤ t := hsz
  omega

end PEqualNP.Outside.V_meta_128731__k11_aux

theorem PEqualNP.Outside.V_meta_128731__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (2482084761690876668 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (2482084761690876668 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_128731__k11_aux.upper, PEqualNP.Outside.V_meta_128731__k11_aux.lower⟩
