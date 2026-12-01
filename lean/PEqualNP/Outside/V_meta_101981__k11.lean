import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_101981__k11_aux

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

def dom_94 : Nat := 0x555555550000000055555555
def goal_94 : Nat := 0xf0c0f000f0c0f000f0000000f0000000f0c0f000f0c0f000f0000000f0000000
def roots_94 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_119 : Nat := 0xff00ff00ff00ff00ff00ff00ff00ff
def goal_119 : Nat := 0xeeeeaaaac0c00000cccc000000000000eeeeaaaac0c00000cccc000000000000
def roots_119 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_125 : Nat := 0x33333333333333333333333333333333
def goal_125 : Nat := 0xffaaffaaf000f000f0000000f0000000ffaaffaaf000f000f0000000f0000000
def roots_125 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_126 : Nat := 0x55555555555555555555555555555555
def goal_126 : Nat := 0xffccff00f0c0f000fccc0000f0000000ffccff00f0c0f000fccc0000f0000000
def roots_126 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xffeeffaaf0c0f000fccc0000f0000000ffeeffaaf0c0f000fccc0000f0000000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_94
def pairsG : List (Nat × Nat) := [(12, 28), (12, 76), (14, 30), (14, 78), (20, 28), (22, 30), (22, 86), (24, 28), (26, 30), (68, 76), (70, 78), (70, 86), (72, 76), (74, 78), (82, 86), (84, 86), (84, 92), (88, 92), (90, 94)]
def r1sG : List Nat := [12, 12, 14, 14, 20, 22, 22, 24, 26, 68, 70, 70, 72, 74, 82, 84, 84, 88, 90]
def r2sG : List Nat := [28, 76, 30, 78, 28, 30, 86, 28, 30, 76, 78, 86, 76, 78, 86, 86, 92, 92, 94]
def mpG : Nat := 0x7ffff
def pool6G : List Nat := [24250565413916, 77026318228556]
def xsM : List Nat := roots_94.map (· &&& dom_94)
def goalM : Nat := goal_94 &&& dom_94
def NN : Nat → Nat
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x7b1311cf
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x555500000000000055550000aa00aa0000000000aa00aa0141414140000000014141414222222220000000022222222555555550000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x46885
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 95 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x7c1f0c631e639fe36b67fe00
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x7c9f5e6f7fffffe76b67fe4a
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_94 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_94 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffff0000ffff00000000000000000000ffff0000ffff0000, 48)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_94 == dom_94) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_94 goalM u ys) : RunD dom_94 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_94 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_94 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_94 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_94 roots_94 goal_94 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_94 goal_94 := by
    have h0 : isConstB dom_94 goal_94 = false := by decide +kernel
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

end S_94

theorem low_94 : Lower dom_94 roots_94 goal_94 6 := S_94.noCircuit

namespace S_119
def pairsG : List (Nat × Nat) := [(18, 50), (19, 51), (22, 54), (22, 86), (23, 55), (23, 87), (33, 97), (34, 50), (35, 51), (35, 99), (37, 101), (38, 54), (39, 55), (39, 103), (48, 50), (49, 51), (49, 113), (52, 54), (53, 55), (53, 117), (65, 97), (67, 99), (69, 101), (70, 86), (71, 87), (71, 103), (81, 113), (82, 86), (82, 114), (83, 87), (83, 115), (84, 86), (85, 87), (85, 117), (96, 97), (98, 99), (98, 114), (100, 101), (102, 103), (102, 118), (112, 113), (112, 114), (116, 117), (116, 118)]
def r1sG : List Nat := [18, 19, 22, 22, 23, 23, 33, 34, 35, 35, 37, 38, 39, 39, 48, 49, 49, 52, 53, 53, 65, 67, 69, 70, 71, 71, 81, 82, 82, 83, 83, 84, 85, 85, 96, 98, 98, 100, 102, 102, 112, 112, 116, 116]
def r2sG : List Nat := [50, 51, 54, 86, 55, 87, 97, 50, 51, 99, 101, 54, 55, 103, 50, 51, 113, 54, 55, 117, 97, 99, 101, 86, 87, 103, 113, 86, 114, 87, 115, 86, 87, 117, 97, 99, 114, 101, 103, 118, 113, 114, 117, 118]
def mpG : Nat := 0xfffffffffff
def pool6G : List Nat := [42980934574386, 78233220821601, 78164770501206]
def xsM : List Nat := roots_119.map (· &&& dom_119)
def goalM : Nat := goal_119 &&& dom_119
def NN : Nat → Nat
  | 5 => 1
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x50d24f2e
  | 6, 0 => 0x66c2c4d1
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff000000ff000000ff000000ff0000cc00cc00cc00cc00cc00cc00cc00ccff00ff0000000000ff00ff00000000f000f000f000f000f000f000f000f0cc000000cc000000cc000000cc0000aa00aa00aa00aa00aa00aa00aa00aaff00ff00ff00ff0000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x46885
  | 6, 0, 0 => 0x267486
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 19
  | 6 => 22
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 120 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf03fc0fc03f0d87ba03bbfffc000fffc0ce383ce3c3c0007800003f003677db772ffffff00000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf93fd8fd9bfad9fba6fbbfffe567fffd7ce3abce3c3ca91f986d9bf56f677db772ffffff92668
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 44 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 44 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_119 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_119 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_119 == dom_119) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_119 goalM u ys) : RunD dom_119 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_119 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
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
  scr dom_119 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_119 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_119 roots_119 goal_119 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_119 goal_119 := by
    have h0 : isConstB dom_119 goal_119 = false := by decide +kernel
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

end S_119

theorem low_119 : Lower dom_119 roots_119 goal_119 7 := S_119.noCircuit

namespace S_125
def pairsG : List (Nat × Nat) := [(12, 28), (12, 76), (13, 29), (13, 77), (20, 28), (21, 29), (24, 28), (25, 29), (33, 97), (37, 101), (40, 104), (41, 105), (44, 60), (44, 108), (45, 61), (45, 109), (49, 113), (52, 60), (53, 61), (53, 117), (56, 60), (56, 120), (57, 61), (57, 121), (65, 97), (68, 76), (69, 77), (69, 101), (72, 76), (72, 104), (73, 77), (73, 105), (81, 113), (84, 92), (85, 93), (85, 117), (88, 92), (88, 120), (89, 93), (89, 121), (96, 97), (96, 104), (100, 101), (100, 108), (112, 113), (112, 120), (116, 117), (116, 124)]
def r1sG : List Nat := [12, 12, 13, 13, 20, 21, 24, 25, 33, 37, 40, 41, 44, 44, 45, 45, 49, 52, 53, 53, 56, 56, 57, 57, 65, 68, 69, 69, 72, 72, 73, 73, 81, 84, 85, 85, 88, 88, 89, 89, 96, 96, 100, 100, 112, 112, 116, 116]
def r2sG : List Nat := [28, 76, 29, 77, 28, 29, 28, 29, 97, 101, 104, 105, 60, 108, 61, 109, 113, 60, 61, 117, 60, 120, 61, 121, 97, 76, 77, 101, 76, 104, 77, 105, 113, 92, 93, 117, 92, 120, 93, 121, 97, 104, 101, 108, 113, 120, 117, 124]
def mpG : Nat := 0xffffffffffff
def pool6G : List Nat := [98050771524684, 127927033338984]
def xsM : List Nat := roots_125.map (· &&& dom_125)
def goalM : Nat := goal_125 &&& dom_125
def NN : Nat → Nat
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 6, 0 => 0xc3e03a50
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcccccccc00000000cccccccc000000033330000333300003333000033330000cc00cc00cc00cc00cc00cc00cc00cc0303030303030303030303030303030308888888888888888888888888888888b3333333333333330000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 6, 0, 0 => 0x2c6886
  | _, _, _ => 0
def stateW : Nat → Nat
  | 6 => 22
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 126 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xff0000ffff00f0ff00ff00f000f0f0f0fccfcc0e0e0ef23f00cdcdcdcbacffffff000000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffa9a9ffff00f0ff00ff50f5aaf6f6f6fcffcc5e5e5ef2ff55cdcdcdcbacffffffa9af0a
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 48 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 48 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_125 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_125 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff00ff00ff00ff000000000000000000ff00ff00ff00ff00, 56), (0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0, 28), (0xaaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa, 15)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_125 == dom_125) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_125 goalM u ys) : RunD dom_125 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_125 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_125 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_125 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_125 roots_125 goal_125 7 := by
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

theorem low_125 : Lower dom_125 roots_125 goal_125 7 := S_125.noCircuit

namespace S_126
def pairsG : List (Nat × Nat) := [(12, 28), (12, 76), (14, 30), (14, 78), (18, 50), (20, 28), (22, 30), (22, 54), (22, 86), (24, 28), (26, 30), (26, 58), (34, 50), (38, 54), (40, 104), (42, 58), (42, 106), (44, 60), (44, 108), (46, 62), (46, 110), (48, 50), (52, 54), (52, 60), (56, 58), (56, 60), (56, 120), (68, 76), (70, 78), (70, 86), (72, 76), (72, 104), (74, 78), (74, 106), (82, 86), (82, 114), (84, 86), (84, 92), (88, 92), (88, 120), (90, 94), (90, 122), (96, 104), (98, 106), (98, 114), (100, 108), (102, 110), (102, 118), (112, 114), (112, 120), (116, 118), (116, 124)]
def r1sG : List Nat := [12, 12, 14, 14, 18, 20, 22, 22, 22, 24, 26, 26, 34, 38, 40, 42, 42, 44, 44, 46, 46, 48, 52, 52, 56, 56, 56, 68, 70, 70, 72, 72, 74, 74, 82, 82, 84, 84, 88, 88, 90, 90, 96, 98, 98, 100, 102, 102, 112, 112, 116, 116]
def r2sG : List Nat := [28, 76, 30, 78, 50, 28, 30, 54, 86, 28, 30, 58, 50, 54, 104, 58, 106, 60, 108, 62, 110, 50, 54, 60, 58, 60, 120, 76, 78, 86, 76, 104, 78, 106, 86, 114, 86, 92, 92, 120, 94, 122, 104, 106, 114, 108, 110, 118, 114, 120, 118, 124]
def mpG : Nat := 0xfffffffffffff
def pool6G : List Nat := [112348129270860, 127930838686806, 112537105472616, 99153989743208, 48878445933084, 99154561342540, 24628119215190]
def xsM : List Nat := roots_126.map (· &&& dom_126)
def goalM : Nat := goal_126 &&& dom_126
def NN : Nat → Nat
  | 4 => 1
  | 5 => 9
  | 6 => 71
  | 7 => 38
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xaba72bd0
  | 5, 0 => 0xbc3a107bb017a17b8c61d06a638c5654585027a34caf8ab3033adf8802df48c500a51136
  | 6, 0 => 0xe630d416e399ed5fe0379701d53f521ed3864eabd37497c9cf097fc5cbfa0de6c9dcc0d1bd6a906fb9965a73b8444e32affe837badb1ba19ac59e2bfabe7c392abe60cd3a4d84378a44baa91a419e321a1ad7019995690ca941b813090e8d0e18d5c9d228870eb7678a8109f7829dace7220ee19721a0e6b71ceef96712ef3976554d61063a15aab5e9aa0925de930955a72fc7d59c88df75838c4ee556cd20e5204903b4c086bf34900c2cb47d0e34d449e8a5c427ffe9d365b9890313480692f2285752eee3eef2cc3c1982c81549629bc494728dd5a3c25ff5e98233de51b20b6c2f51f376cbd1e7f40b41c041e2e175643130b71a2b90794ed70045555b7
  | 6, 1 => 0xfdfd1678fb022fcef99f1dd5f8bc6304f14685faef1d8f74e6641d04
  | 7, 0 => 0xffa47019fb022fceef1d8f74dd5a9d66d37497c9ce630649ce5d6c26c9dcc0d1c4b9451abe7047f6a6db65159f0900429eb586be9ea5623e9629d1cc8ed503767d93125077c76deb743552236b3ea21163fab46e635d6ed160b05f565f4485974900c2cb45cf79b544996c48407e18383b20f4e134e3af23313480692faee1db2cdfff6127880699183a16db17d70c3014e06d24112cbf77
  | 8, 0 => 0x14e06d24
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaaaaaaaaaaaaaaaa000000000000000154015401540154015401540154015402828282828282828282828282828282855555555505050505555555500000000aaaa0000aaaa0000aaaa0000aaaa000140014001400140014001400140014002222222222222222222222222222222255005500550055000000000000000000
  | 0, 1 => 0xa8880000a8880000a8880000a888000141414141414141414001400140014002a802a802a802a802800280028002800505050505050505050500000505000008888000088880000888800008888000155415541554155400000000000000002aaaaaaa800000002aaaaaaa8000000050505050505050500000000000000000
  | 0, 2 => 0x8888aaaa8888aaaa8888aaaa8888aaab1111111111111111111000011110000002a802a802a802a802a802a802a802a800055550000555500005555000055550000000000000000aaaaaaaaaaaaaaaa44444444444444444444444444444446aaaaa802aaaaa80000000000000000055005500550055005500000055000000
  | 0, 3 => 0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a00000001555555540000000155555556aa200002aa200002aa200002aa20000444444444040404044444444404040408888888888880000888888888888000155555555555555555554000155540002aaa80002aaa8000000000000000000055505550555055505550555055505550
  | 0, 4 => 0xaaaaaaaaa0a0a0a0000000000000000155540001414000015554000141400002aaaa2222aaaa2222aaaa2222aaaa222554455445544554455445544554455448800880088008800880088008800880155555555555555555401540154015402a802a80280028002a802a802800280044444040444440404444404044444040
  | 0, 5 => 0x2222000022220000222200002222000111111111111111111111111000000002aaaa8282aaaa8282aaaa8282aaaa82850500000505000005050000050500000aa88aa88aa88aa88888888888888888955555401555554015555540155555402a8000002a8000002a8000002a80000054445444544454445444544454445444
  | 0, 6 => 0xaaaaaaaaaaaaaaaaa0a0a0a0a0a0a0a151515151515151515151515151515152020202020202020202020202020202054540000545400005454000054540000a080a080a080a080a080a080a080a08155555401555554015554000155540002aa22aa22aa22aa2000000000000000050505000505050005050500050505000
  | 0, 7 => 0xaaaaaaaaa0a0a0a0aaaaaaaaa0a0a0a155555555111111115555555511111112aaaaaaaaaaaaaaaaaaaaaaa80000000555555555000500055555555500050002222aaaa2222aaaa2222aaaa2222aaab55555555555555551111111111111112222222222222222000000000000000044444400444444004444440044444400
  | 0, 8 => 0x2aaaaaaaaaaa80002aaaaaaaaaaa800055555555550055005555555555005500
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x406080805
  | 5, 0, 0 => 0x920145875002430f0a1d400906380805002418d022140090c30587500241820229448304040086080c302021d82030c140806
  | 6, 0, 0 => 0x4c4830a04ab001268305161d80030c04f9e0ec0049d0c14087600241860a703b00120c305361d800406182810ec009890c1409460024d060a04cb00120cc02021d800906182970ec004830c14b076002418516543b00121828b281d8013120c30524c004830c140916
  | 6, 0, 1 => 0x4c4830c145b00120c305029d80094c182810ec001850254f076120c302021c43801294305161d84830c1408010e0048348151876001828128783b0906141010e01c013120c30502c004834414080600241a10a043b00120c305401d80030c1491e0ec004830c145876
  | 6, 0, 2 => 0x259060a043b00120c30502c5800906198010ec00486027ca07600241860a04530012182ac161d80030c1459e0ec004830c157876002418618043b00120c3123e1d800906182ae0ec004ad0cb0087600241860aac3b0012a9485021d80090ca428b0ec004830ca02876
  | 6, 0, 3 => 0x24186167c3b00120c30e021d800906182ba72c004850254a07600241860ae03b00120c305241d80090619b8110c004830cd9a8760024186027c3b001219a05021d800906149150ec004830ccc087600241813e543b001218292281d800906146810ec009830c1409e6
  | 6, 0, 4 => 0x2624186027d800906140950ec01e030c14087600243052e503b00120c805021d80090c140940ec004830c15d876
  | 7, 0, 0 => 0x120c30502483b8906182816a1dc013120c30502c256830c140877120c3360a043b890618281281ddf0906182810eef44830c14087700241860a2c3b0906182810ee5c4830c140950ee241860a080877120d2060a043b890619b85021dc00906182810ec241860a051877
  | 7, 0, 1 => 0x120c30574043b80120c3013e1d898906182810ee241860a045877120c3290a043b890688305021dc4830c1408732f004830c1408777e241860a043b894a0c305021dc4830c1408710e001860a04f076120cc060a043b8906182810e01c49a06182810ee255030c140877
  | 7, 0, 2 => 0x4830c1409f0ee004830a04a876002430502503b41120c305021dc00906182920ec241860ab00877
  | 8, 0, 0 => 0x4830c140876
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 39
  | 5 => 46
  | 6 => 53
  | 7 => 53
  | 8 => 46
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 127 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 7 0) :: stateWires n (ids >>> 7)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xffffff8000000003c3c71fce0fce03038de21efffc303ffff000f03fc07e00ff000000001e000f0db0f3019bddc003c3c0000000
  | 0, 1 => 0x30c00000dd0ce030381e000f003c3c01e000fce03038c001e00030c00000dd0ce3f3f8000000ffc0007fff000ce03038000000
  | 0, 2 => 0xff0ff81ffddf0db0f30000dd0ffc3c38e031f00fc03f81ff00f0000007fffffff24f0cfe64223f03ffc0000000003c3c7000e00
  | 0, 3 => 0x31fcfc721de10003fff8000fff003cc07000fd00d8003019b1cc0db0c0019bdd0fffffffe00ff0f03fc00000000ce3f3ffdfefef
  | 0, 4 => 0xffc3038000000f003007e001e0fdbff37f9bffc0dbcff71fffdf0030300198c0cfffffff1fce0f00000071fc00f0c30c30182ddc
  | 0, 5 => 0xf00f007e002200db0f3019b000fe3fc3ffe2fffc003000c001e00dbcff019bddcf03ffc7ffcfff003c007000e000db0f301fbddf
  | 0, 6 => 0xffffff8de21efcfb3f38dfbdff0c000301821ccc033c00c00df00c000301e21cff03ffc7e00ff00dbcff0000000c003000de01ef
  | 0, 7 => 0xffc303ffff1effff0f37fffddcffffffffff000ffc0007fff00fffcf3fffff22fffffff819bddc0db0f300000000030f00198ddc
  | 0, 8 => 0xffffc07fffff0fffc3c7fffe0f
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffffffc15410aa6fe3df9fce6fce1757ade27efffffffffff99af93fc27eabff5861615a9e066f5db1f3179bddca6fe3dc15400a
  | 0, 1 => 0xd937c23eabff5ce1757a9e076fa6fe3de9f466fce1757ade27ef5931c2168bdd4eeff7fc15410affe8a87fff890ce1757814010a
  | 0, 2 => 0x5ff1ff97dfdde5db1f3179bddc5901c2060319006c03d815400a0000003eabef5a24e0ce864223ffffffc15410aa6fe3df9fce6f
  | 0, 3 => 0x31e8a8521d810001757800076ff93fc27eabff55db1f3179bddc5db1e2179bdd4ffffffffffffff93fc24000100eeff7ffdfefef
  | 0, 4 => 0xffffffc15410af93fc27eabff5fdbff37fbbffdfffffffffffff04b0311198c4cfffffff9fcf6fa6fe3df9fce6f5d31d3178bddc
  | 0, 5 => 0xa00e0068202215db1f3179b998ff3fd7ffebfffc817422ca27e5ffffffd7dfddefffffffffffffa03e0078a8e65dfb7f7bffbfff
  | 0, 6 => 0xffffffedf67efdfb7f7bffbfff4c115305825ccd937c23eabff5ce1757ade27effffffffffffffffffffc15410ace1757ade27ef
  | 0, 7 => 0xffffffffffffffff9fb7fffddcffffffffff99afffebdffffeffa6ce3de97422bffffffd7dfdde5db1f301101085db1f3179bddc
  | 0, 8 => 0xffffea7fffff5fffebdffffeff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 52 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 52 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 66 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 66 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 66 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 66 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 8 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 6 => 11
  | 7 => 6
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0xb6213bcdae5a0ed7990ca5d28329b9df77c76deb74da41bc6fb17db624ddc68914e06d24017a20cc0114de3f
  | 7, 0 => 0xcaad8994afb03a38a95904f991edaff88a8e20282ebb9d35
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 6, 0 => 0x0
  | 7, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 5 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_94 roots_94 6 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_94 _ hc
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
private theorem z5 : ∀ i, 0 ≤ i → i < 9 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 9 0 = true)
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
private theorem z6_64 : ∀ i, 64 ≤ i → i < 71 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 7 64 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 71 → Z 6 i = true := (range_split (range_split z6_0 z6_16) (range_split z6_32 (range_split z6_48 z6_64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 32 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_32 : ∀ i, 32 ≤ i → i < 38 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 6 32 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 38 → Z 7 i = true := (range_split z7_0 (range_split z7_16 z7_32))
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
def pairsG : List (Nat × Nat) := [(12, 28), (12, 76), (13, 29), (13, 77), (14, 30), (14, 78), (15, 31), (15, 79), (18, 50), (19, 51), (20, 28), (21, 29), (22, 30), (22, 54), (22, 86), (23, 31), (23, 55), (23, 87), (24, 28), (25, 29), (26, 30), (26, 58), (27, 31), (27, 59), (33, 97), (34, 50), (35, 51), (35, 99), (37, 101), (38, 54), (39, 55), (39, 103), (40, 104), (41, 105), (42, 58), (42, 106), (43, 59), (43, 107), (44, 60), (44, 108), (45, 61), (45, 109), (46, 62), (46, 110), (47, 63), (47, 111), (48, 50), (49, 51), (49, 113), (52, 54), (52, 60), (53, 55), (53, 61), (53, 117), (56, 58), (56, 60), (56, 120), (57, 59), (57, 61), (57, 121), (65, 97), (67, 99), (68, 76), (69, 77), (69, 101), (70, 78), (70, 86), (71, 79), (71, 87), (71, 103), (72, 76), (72, 104), (73, 77), (73, 105), (74, 78), (74, 106), (75, 79), (75, 107), (81, 113), (82, 86), (82, 114), (83, 87), (83, 115), (84, 86), (84, 92), (85, 87), (85, 93), (85, 117), (88, 92), (88, 120), (89, 93), (89, 121), (90, 94), (90, 122), (91, 95), (91, 123), (96, 97), (96, 104), (98, 99), (98, 106), (98, 114), (100, 101), (100, 108), (102, 103), (102, 110), (102, 118), (112, 113), (112, 114), (112, 120), (116, 117), (116, 118), (116, 124)]
def r1sG : List Nat := [12, 12, 13, 13, 14, 14, 15, 15, 18, 19, 20, 21, 22, 22, 22, 23, 23, 23, 24, 25, 26, 26, 27, 27, 33, 34, 35, 35, 37, 38, 39, 39, 40, 41, 42, 42, 43, 43, 44, 44, 45, 45, 46, 46, 47, 47, 48, 49, 49, 52, 52, 53, 53, 53, 56, 56, 56, 57, 57, 57, 65, 67, 68, 69, 69, 70, 70, 71, 71, 71, 72, 72, 73, 73, 74, 74, 75, 75, 81, 82, 82, 83, 83, 84, 84, 85, 85, 85, 88, 88, 89, 89, 90, 90, 91, 91, 96, 96, 98, 98, 98, 100, 100, 102, 102, 102, 112, 112, 112, 116, 116, 116]
def r2sG : List Nat := [28, 76, 29, 77, 30, 78, 31, 79, 50, 51, 28, 29, 30, 54, 86, 31, 55, 87, 28, 29, 30, 58, 31, 59, 97, 50, 51, 99, 101, 54, 55, 103, 104, 105, 58, 106, 59, 107, 60, 108, 61, 109, 62, 110, 63, 111, 50, 51, 113, 54, 60, 55, 61, 117, 58, 60, 120, 59, 61, 121, 97, 99, 76, 77, 101, 78, 86, 79, 87, 103, 76, 104, 77, 105, 78, 106, 79, 107, 113, 86, 114, 87, 115, 86, 92, 87, 93, 117, 92, 120, 93, 121, 94, 122, 95, 123, 97, 104, 99, 106, 114, 101, 108, 103, 110, 118, 113, 114, 120, 117, 118, 124]
def mpG : Nat := 0xffffffffffffffffffffffffffff
def pool6G : List Nat := [58374332244274, 78267580554316, 93850289970262, 112542225615976, 112537929998642, 16884476698956, 48877924732700, 100257813115496, 78164903337046, 112352945052776, 127931327668530, 58665349821025, 25491827805468, 112541417217128, 100258619282994, 78164904713302, 25354388786204, 93652153409100, 112348146113868, 127742633587228, 58468586704412]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 6 => 83
  | 7 => 777
  | 8 => 616
  | 9 => 44
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 6, 0 => 0xc5f6fadac5712c1ac405e489c3e5ed23c3564d90c11ed75abdb1e706bb823fa9ba776b41b96108cfb36cc8c7b1c02771af8a1763adf4fb33a3e46eba93c55c668dfca4768de62d7e8cf978fa8cdb9e19890e09fe870571c08086f0147f2dda6c7c679ff57938e0d779061c9e789afcba6e74abe66a7f6a726a708fe06962800865b818ed609263185fd164aa594d820a591270ca59113e084e99625d4a9f6c114a219f00481ded1d4456d29943f3ec663e69e8ad3b16514937fb2b2d370f3d933701c3713604021432be434731d68433317ac3a52766f06f1fea604d18f9aea018e69ca917f6bf5a142ee7e51088f9af0cf95e9b03eb20ac0321018f02fa7e23
  | 6, 1 => 0xfef407b8fdf334b8fa60571ff5d78a13f25565ebea8a11d8e704dad0e55358bae508611de3c224b6e2c2c947e0d5cf4ddf4548b4dc1e1a89da83c4bfd25ae25dd12d4ba0c9b9f7a9c6e33a5c
  | 7, 0 => 0x139202bd13870ab212c994d312373fbc11fd0d5211949130115dfbf9115b715010d0e7411090d49310820ec2107118591019c3b40f6caed70e6fa2b50e3a65150e150fb00dcbec5d0dc3bf030d69f8b30c451f2e0bc434c20bb16cc90ba052fb0b4e86960b4507a70b37ca880a8682730a35e04f09e8b8d709e815d909e40967098f4acd0989009f0983d0930975d7d208a54ed6089a90f10891d3ec080ed28007dca6b806e6a5af06d3b6a90679547206702c4b0630f1ee05f64e7405936841055d923e05566afd052a474c04e05b2604c274a2047e33be046c56c70313334202d6b59701db182601d9bbc6014b17eb00fd4d7500e3454100957acb0086b00b
  | 7, 1 => 0x274327e3268e3f46265d7657263428a32604191425fe02b425f79ed725b64e9e259602d125615580251ff9a025157e1924a7126b248b05f624115f1d23e7ab3f23daaaca237c2733231151c222ee679722bed460229214d422776461226f8be621833ea12140fd8120de174e20ae55402095c4822014f6c62003596b1eca816d1e22fe391e123e631d3c2d0e1cbc460c1bf5e1041b5a390f1b1e071b1b10e6f41aefe2661a8af6b41a2c8aec19a3723619542f8a194a85061931313f1923326719011df918fa9369188ddd5717bbf6e5179f56e0173e0bcc17219a4d16a8bd28165ad6cc163d2d1715c96317158ea45c14d4142d143cdd42140e205113cca60e
  | 7, 2 => 0x3ed3e4373e4b1ee13dfd546b3df1af803d6d90453d6696e63d45f12b3c1464d73af7f12a3ad32eb03a6769953a12801f39c4b5a9395d73d2394086793878e26b380bdca037235dc336b1bf2b3547af68347ab70e33a88a1d33a2557d339a8ba2338091813315346132f7c6e732ef4f8132bdc416328181fc327dfa0532385ea930e893b330c1874830c0c03f30764302300cc5472fa1bc442f4f3ae72f3605002ee83a8a2ea2529b2e5488252e2af0ab2de1a7bd2d4018832cc663a72bb31bf82b895bc02adb17f52abb391d2a6230c02a23f4e029ffda8d29e3487529aa2f7d294ccd7228f4c9af28e7344628b5cf0b28a985ec289969d02879f2b5282aaa3b
  | 7, 3 => 0x54a60a4654907275546374ef5462dc165410e65d53b74a9a533f520a530a146a527fbf7751fa356a51bceae650da0ef25025c54b4fd735c54fc880af4f85a9594ea905554e04f6154d9b1f0e4d8ff10f4cafc42b4c87408b4c37c6724bd606374b4903c74b1ddb4449dd75b74991c11b498c6bec496e2537494dc8ea492912ae491384b748e36a4a4891a86948471d16483e998a480663eb47575b0e472df71a472c79c2472b46ac46dbfe3246163cbf45ec0c4145b5c21a45901eb44537fad144b670734412fe8643b0f56d434e2aa44345535f431a0059428bfec1424d1e514234e402422a4e424128b8584080d437406732c94019330d400fab323f002887
  | 7, 4 => 0x6e6c0d696cfe579d6cf638bd6cf2899a6c91e0be6c5f0b096b828e3b6b7f01cc6ad058666a5d6d8d69fa57be69d17f0b67f86621679e9220679d2e7c6782860066e9484066c3e85265f834e665a0717364e4a61b630a18df6307464162f2ad8e61c4648d61b8fef361b5560761ab2e665fbf91bb5f57bf115f4173ee5ea905645e21f32a5dc21c285dbf7c615d378f395c6f06355bcfa0de5bc1c96e5ab8ede75a8967dd5a6aa0d55a5679105a04736659f7832759cac03a59c7dc1a593190ac57efe95c572a366256d087e556cf2e8f56b3e7e056996fef568b717456522feb563da6fe56230bbf55e8acb955e5f96d559ae2435540c7ae54f1538154c5c3a1
  | 7, 5 => 0x848f9194847892e4841b1ca483fff4048398e3328395fa12830b170782cfe15e82c4879382649a2082483f678215a080816cdf3f8159c9f080b06233806297bd7fefb15a7f9565377f00f1817ebd748f7e36f1407e0913087d6aa5977d65569f7d475ee27d2cd0197c5a822b7b7562417b67c22f7b4e07a07b3cfa317b205a2c7907e916787729be77befed677794a07776d562d776b85a177210dc9770b5dba76f2570575f169c57570a549741e300773fad5ba73f94fba73f21ba573631c9173405c56731dec597318b35072dc285772b2e13a72b157127203e08171f0a601719899b9715367b1708c04e0705a60a2703e3a6a703d20ac70303bef6e93a462
  | 7, 6 => 0x9a71029c9a552cae99a96ef6999572f69982f66d994f053598f6b6c898df513a9886f9ef97b27a7e97457b0a97047a5c96f2cc3896ec295d95a3c70c9555fc9694d7cd759464037593da54a193c53f1393646bf092cbdb9a926ace639267466c9221ab109162ab09913362cd9113a2ba90faa97290e931e490e37b618ff611ae8f5a87fa8f156fc48ebddac68e3dd48c8deb1aab8dc931fe8d93fd858d68e4fe8d32f1478cafb00e8c0fcc978ba885288b41456d8a4cadd089b4ce2489260e2888de689b88d88a2d88856b3a8882b637880cee8687ef607b87e2d2c087c5dd09875cc5a7875bae16872c744a8563dec38550838c852758b684b54a5f84a63bd9
  | 7, 7 => 0xaf489187af44ccefaeb1f0d4aea20834ad87244fad3a037dacef2883ac9d4b7eac8c4250ac5bd2c7ac523555ac2d1129ab739c09aa5056b2aa34e810aa1d5a1ca9f31830a975b853a965f98ba92d13a9a8331adda830697da825fb50a7fa5f1ba7beda6da6971700a67addbba5ecd2b1a5d9f735a5b5c75aa5131d6fa454e127a40dcb03a401d783a3cd6544a378b4b9a359989fa2754b28a20951b7a1d567b1a16f16eaa0c6f477a0bfbf66a0801229a07618059f73db939f41bdb99e9a6f8f9e5a14da9e5494c79e4b06549e1e2fe69e1a3caa9e0b91d79dede79d9dbd96649d8b78239d56dcac9d1ccf2c9d1299bd9cc42ee09b69b2ca9b680f909a908162
  | 7, 8 => 0xc403ad38c3246cf4c2394fe8c22a08b0c2217747c1ef4465c17e92afc1609695c1141562c0ad0e6bc047c27ebffe1095bff9e813bf127549bdbffa35bd816734bd4bc386bd339cbebc1730b5bbccee3cbbc3745abba7e2a8bb70eca8bb3418a8bace1b3bb94cd0e8b9375b9fb9279b05b9084571b87d3650b846c6edb7f81430b7c8b347b7a1f54db754e947b7071ed1b6c626e1b6595b28b5cf45d4b55bb435b5582c3eb54488cab51290e2b50de9bfb50cda0bb50a61c8b45d2689b4098ec8b3e83fc9b374fb76b2e6f780b28597f4b2551fadb1ea7882b1c24a7fb12eba5eb11c225ab0e1f19db0b93c27b06b73f1afbc9eafafa095e0af8a1763af52cb6a
  | 7, 9 => 0xd39c51fed30e7a80d275bea4d240b5b8d202a09cd1d9f268d1d9204fd1d670efd1a4b4c8d16d7dc2d144a0a0d140a754d130158dd107ce69d0f9b3c2d082c6b3d045cd86d02833bacfe00e55cfcce651cf1008b0cf007eb0cefcf6b9ceb75b5dce860bb7ce2a00c4ce143b7dcde4a846cd88a925cd886acdcd679067cc9c318dcc8bc1fbcc6737a0cc669e25cc478247cb9fec7acb385833cb214f4fcb03894ccad384d9c9f7080bc9e741a6c9e3a425c952a32ec945605bc92704a9c8f9ff40c813193ec80901c9c7248ca6c6e1bd74c67ed741c5d9fc4ec5d24de4c5cbca26c56630fac537b917c52c31b2c5186684c465a25dc44bc600c43be9b6c42598aa
  | 7, 10 => 0xe76f26d8e744fa7de6cb2dc4e6caf838e5e32e60e5d3c32de5abbc3ae592816be4f7ceb8e485ba91e4603d67e43165f4e3d9d697e3aa4360e37f4679e35afae6e329c42fe31ab5a9e2e25028e26e299fe25b2778e1d46842e18d4dece13de105e0e9f8b1e02fe6a6e02ea024e01c9ac7de5a3219de50faa1de02c034ddf25f6fdde397fcdda7b50cdd6ea5dadd5f9754dd455094dc9f5b07dc198727dbef145fdbbbd8b2db264698dae8fa02dadd5fa0da1b7230d9ec8cf9d9c529f5d9b69e25d969bdaed8c02ba6d8726130d72631afd7244ef1d682427ad63fe40cd633f60ad600ba5dd5bf832dd46a1c4fd43ee6d4d40d082cd3e51f19d3bf3db6d3b13f3b
  | 7, 11 => 0xfc6a6169fc5978d2faab7d3ffaa06856fa6d2ca9fa071b5ef9dc8960f9573119f905cab7f8e4b3acf8b68fc1f8aa079bf87c35dcf874c9fbf8452433f7c9170cf7481018f6819ca5f6599f34f4dc82a0f4cad83af4959a9af494a606f48dc47df47d0dc4f447d024f4216b0bf3e65ab9f3a93316f2967310f264f621f234ecb7f1eb37aef14bf770f0e6f45bf0b3f493f0b3b958f042d506efdfe170efd50b66ef2bee39ef03871eee936416ee5d2287edb1d2a7eda63b9ded853575ed784389ed73e364ecdf4bdaecd489f7ec86bf81ec1a5c24ea2a57a9e9d2a346e984d8d0e8d49d57e8a85c02e854dd24e82947f4e7ff7344e7ecde43e7911db5e7889a4f
  | 7, 12 => 0xff3a73d5ff0e5f39fe172c6afdacc1effd9c6aa0fd43a37cfcd48b35fc86c718fc792c06
  | 8, 0 => 0x1e7a9e281dedaf2f1d6cc1251d29cf891cf51ab41ca7503e1c726da01c4397801bcad3701b5837d81b5611741b23c1681ac0a6871a69146e19cec221191da05119056fde17beeb92179e9253168f19c115ecdf7b15c9f8f41526407d14e4c63814d8760713e03d4013d5d67113741cbf13525e1412afea6012621fea1203cd3d12034bf411a74fbc1134d98b10cf47f7100ddd37100673930e6e27760e0815b50dadfa5a0c5d09e50c3965cf0bfe0a830b907baf0b0609310a944c7d0a7c280e0a1fa6d609de22d107db97c807d6e69c072f7f9a06e1b52406d3b6a90630f1ee05dedabf0449746d039fa6b5030285c302c61e3b021425eb011ae94c00274461
  | 8, 1 => 0x39fd1359394fb8b4392c4c5d3918c5e238bf936638b598033878e26b379bce513758d8c13740a3f836703f8936650291360b263135d682b234fd8f9434ee810e342ef2dd3415ef493380ffa7326090e23209bee4316461b030f8a76830ef0df92ecb0af82e8161812e5ad0f42e33970b2de250752dc2dfc42d8fa4172d85324f2d3767d92c54b4db2c07c3d52b61d0852b1fd4852a23fcd82a134ad929cf964b299e18fb2946da2728e43b1e28d33cda28c93b4a27b71d7426404a90263c19f42617efd52603f20d25b8ea7e25050bbd24b7414724adcced24582c8423d66c0123d4433c22a83ace21b11340211ed87820d53b2f20d44a15209f67772073dbac
  | 8, 2 => 0x52f4ce4052c743405288adbf51e8ca4851b693ab5169f3c24fd860234f47666b4f402cf04ef8d9b44d1f0d0a4d0926484c976bcf4bc1e32f4bb054c54b7de2204b1a6c944a3e124248f2133348c49ed048812873485d335648262bfc479eb2bf4750e8494747e7a84729fcca4719203d46a00c7e467d24f3462e36a145ec0c41455186bb454ab35b451c491b44a1f91244542e9c431145a44210a9cf41bedf38416b83fa41579f7d4129e34b411db98440fbaa5140c24e1740bb7374404bf1993fb6052e3f6bf1183f4c73e93f3c68383ed3e4373eb9d19d3ea9d6383e95daab3e8e344a3e70b6583d5b38783b860e3b3b7a38d33b6409d33ab903833a5d6d8d
  | 8, 3 => 0x6990f250698745fb694327da68cac957686b79bd6810f87c67f4ec4c679d2e7c66a00faf6633c4bb65a3f96a65a071736589e6d0655ad617650d0185648b31c7640b0b216388f31c632f3cb562e4a824629d57ab6256236e623d59bb61c4ca0961aab76f6176ff93615cecf961437d3a60de9ed75fe8db155f42f66a5ed814615e9179445e76f40d5e46c38d5e2929975e10b92b5df314645d85382e5d2251fb5d220a4f5cf92bd15ccd19515c83f2055c6f44e05c09abb45bc117205bbbe13e5b75e7395b104e755abc8ed05a659f515a3189ca59e3bf5458afec955843cc145759a0dd56f6dacc56cab36256bc14ea555817c954faa4b6546374ef536d36bc
  | 8, 4 => 0x7cacc4a47c6652a27c64df8a7c35fc257be224367b71e4607b6994847b560a617b4f81ea7b34b1e67adff66a7a915ed17a7d51517a5260d57a4dbe1a7a4a86af79fe75a079fcbc39796de2c7789c2ad6781bbe887761408c76f5200b7656ba3b7610422375df2cbd75ae762f757c98e9757993917546e97a744b2fc67432ac4a742490e173d6544573c806ee739aba4d737e3fee72f0848b723112c271e3484c712eded371246430709f29e0709007b36fefbffa6fe334a96e9f6f316ddf9bf86ddf391b6dd35ccc6dc9ac696d7021b16ccba2d86c7230226c6fb5386c62fde76be59fe46bc50eb06ba28d866b6945db6aad1ab56a08f33d69f4777369a020e9
  | 8, 5 => 0x973ed5bb971b78fa971576b396c7ac3d96bfd52d96598bf095dafd75943c37c0942285489403e07a93ef512a936e5d7d92e0a5cc92b76c1d9292db56925f47ca924c0e4492251e76913ca0a890f3b9b090bb5efa9016997d8e8a72468cf9d90f8cf5db518bf9ac1f8bf8ef468bd5dd3d8b313f378a80765f8a59084f8a4cadd08a31c0758a2c30a9890870db887fc3178836d17687eccaff873abcfc873a7812869920c38679d8ee863e8dca862c0e7885d2e5c485096e7584a4eb0984554d618379858d8335bccb82912c5381825f16814eb24380f8674380761e008028538a7eb1fcf27e66cd0b7e64327c7e439ce07e29b6107e29734e7dbe67387caee35a
  | 8, 6 => 0xb2eae545b2b08fa7b1b9b89cb1935d20b12b8a76b0ba412eae5f719fae42d19aae13f666adeac070adb40031ac857047aba938e9aba72f48ab5143c1aaab0016a9dcb0daa9167427a8adeb37a87d0737a7b45779a787170ba7149313a69ea38aa6132c8fa5979a20a5131d6fa4dddfcfa4219285a3bc95ada2dc573ea2856c09a22ad984a1f93924a1227608a0cdf1f5a0580e3aa01ea3699fdffdca9fb759849f665d639eb37de09e7fde839e6b37349ddc40279d99e6009d7dd3be9d5b548d9d4346a79d1ccf2c9cf57c319c702a6a9b2729919af4a6149ac5a49b9a24df759a1ae87b99f3538199e605dd99563c299953801d988a940b9856c76d980b9786
  | 8, 7 => 0xd3e96be5d303e22ad2ef3c3dd2e7ae7fd170931fd134612bd0a58c92d0a04b2ccf7e006acd94c6eeccaea0ebcb9ed109cb56f0a8cb510693cb4a5d35caea6e3dcaa8a944ca6f605dca247a61c992ca3bc95ae30ec954b4f9c93813c2c88e04d1c8056c20c78ef939c749d4ecc5d12534c50d2899c4fea445c4c3a943c4852277c3c94e1ec397ce49c25b793ec24a4dcbc2054b3fc1c7c6d9c1162fb5c0b1d38bc01f313fbffa6377bf604b5fbe9151c1bdadf2e6bd29a123bd0b56b6bceb6dddbc61b383baf6b536ba7e2584ba6412eab94a71c2b8fca74cb8a6039ab7f3667ab7304f88b6e81122b6b87180b6ad522db4c678f3b38bd90ab36f1e86b3294770
  | 8, 8 => 0xef56e089ef463ff4ee9ef714ee936416ee4e9137ee43f5cfed4cb68ceb9a0147eb6e52dfeb693e5bea5ac554e9b0e5b2e7a23e5ee7919837e61bc707e60659a2e5b3348ae548998ee5439b84e4ee52bee48b24f7e43e99c8e3e7eb29e3db6be9e2699555e0119ff1dffc3c88dff6d8e6dfdbee33dfae7212df7e4a35df632782df333469df3041e7deea97d0ded08536dd836026dd2676c2dcdb46dbdcae7700db9cc1d4db22e5a3db1011a3da3bba91d980a4dad9572f2ed92f797bd909a4cbd8bf007fd8a058a1d76b586dd7575791d74a8cf3d744e4e4d7244ef1d7202886d64c5e49d5a17579d56e1b5dd553ab03d513ef94d4950c5cd46d5c29d4289873
  | 8, 9 => 0xff1600c5fea82cddfe2600bafe1aa226fdcbb131fdae81a5fd6c77f0fcfd74c7fc53be82fc481500fbfa4a8afbd7cab9fbb7c077fba678c4fb8c9ad2faea3f8cfa3b72c5fa0434e2f9eda84ff98187cef84ea920f7705476f5fca222f5d284e5f589f083f54c801ef50052a3f4e5aef1f4d26aa8f43ab31cf2d80fa1f2355aabf1551f9cf0cb414af0ca0198f09436cef06e3af4efced22eefbf048eef8f5aa1
  | 9, 0 => 0xfbb07c3ff98822def7e6f7f4f4ea3e47f1b3c92fdec9a6b6ddcd7784d54d50f2cd3d5fe9cd087d4bc56e85b2c2f82f95b777c4cfb398956eb34acaf8ac905a35aa83b7faaa17977990a7af9c904481bd85e9baae7be7163e6992b6f74d8b8bdc475dbbe84328eb013f2081f13d421e4436c21e23343d60ba31caa44b30be63352efa42272eaf12402a92cbe4227957f719d9378512859ef0120d0f3e11f2fca40ebf39420c51f0e90a79ceff0542e9eb
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcccc0000cccc0000cccc0000cccc000000ff00ff00ff00ff00ff00ff00ff00ffffffffff00000000ffffffff00000000ff00ff00ff00ff00ff00ff00ff00ff00fccc0000fccc0000fccc0000fccc0000aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0fffffffffffffffff0000000000000000
  | 0, 1 => 0xffff0000f0f00000ffff0000f0f00000f0f0f0f000000000f0f0f0f000000000ccccccccccccccccccccccccccccccccfffffffff0f0f0f00000000000000000ffff0000ffff0000ffff0000ffff0000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0cc33cc33cc33cc33cc33cc33cc33cc33f0f0f0f0f0f0f0f0f0f00000f0f00000
  | 0, 2 => 0xffaaffaaffaaffaaffaa0000ffaa000000000000ffffffff00000000ffffffffff00ff00ff00ff00ff000000ff000000f0f0f0f0f0f0f0f0f0f0c0c0f0f0c0c00000000000000000ffffffffffffffffff00ff0000ff00ffff00ff0000ff00ff3333ffff3333ffff3333ffff3333ffffffeeffaaffeeffaa0000000000000000
  | 0, 3 => 0xf0f0f0f0f0f0f0f0f0a0f0a0f0a0f0a0ffaaffaaffaaffaa0000000000000000ff00ff00ff00ff00f000f000f000f000ffff0000ffff00000000ffff0000ffffffffffff00000000ffff000000000000f0f0f0f0f0f0f0f0f0000000f0000000fffffffff000f000fffffffff000f000f0f00000f0f00000f0f00000f0f00000
  | 0, 4 => 0xf000f000f000f000f000f000f000f000f0f0f0f0f0f0f0f00000000000000000f0f0f0f00f0f0f0ff0f0f0f00f0f0f0ffffffffff0f0f0f0fffffffff0f0f0f0cccccc00cccccc00cccccc00cccccc00ffeeffaaffeeffaacccc0000cccc0000ffcc0000ffcc0000ffcc0000ffcc0000ffffffff00000000cccccccc00000000
  | 0, 5 => 0xf0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c0ffaaffaaffaaffaaffaaffaaffaaffaa00ff00ff00ff00ff00ffffff00fffffffcccfcccf0c0f0c0fcccfcccf0c0f0c0f00ff00ff00ff00ff00ff00ff00ff00fffffffffffffffffff00ff00ff00ff00ffccff00ffccff00cccc0000cccc0000ffaaffaaffaaffaaf0a0f0a0f0a0f0a0
  | 0, 6 => 0xfffafffafffafffa0000000000000000fcccf000fcccf000fcccf000fcccf000feeeaaaafeeeaaaafeeeaaaafeeeaaaacccc3333cccc3333cccc3333cccc3333fffffffffffffffff0f00000f0f00000ff00ff00ff00ff00ff00cc00ff00cc00ff00ff00ff00ff00cc00cc00cc00cc00fcfc0000fcfc0000fcfc0000fcfc0000
  | 0, 7 => 0xf0f0f0f0f0f0f0f0f000f000f000f000ff00ff00f000f000ff00ff00f000f000eeeeaaaaeeeeaaaaeeeeaaaaeeeeaaaaf0f00f0ff0f00f0ff0f00f0ff0f00f0fffff00000000ffffffff00000000ffffffff0000ffff00000000000000000000ffccffccffccffcc0000000000000000f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0
  | 0, 8 => 0xffaaffaaffaaffaaffaaaaaaffaaaaaafcfcfcfcf0f0f0f0fcfcfcfcf0f0f0f0f0f0f000f0f0f000f0f00000f0f00000cccccc00cccccc00cccc0000cccc0000ff00ff00ff00ff0000ff00ff00ff00ff0f0f0f0f0f0f0f0ff0f0f0f0f0f0f0f0cccccccccccccccc3333333333333333c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3
  | 0, 9 => 0xf0ff0f00f0ff0f00f0ff0f00f0ff0f0ffffffff0000000000000000ffffffff0333ffff0333ffff0333ffff0333ffffffeeffaa00000000ffeeffaa00000000f0f0f0f0f0f0f0f00f0f0f0f0f0f0f0fff00ff00f000f000f000f000f000f000ff00ff00ff00ff00f0000000f0000000cccccccc33333333cccccccc33333333
  | 0, 10 => 0x33333333333333333333333333333333fffffffffffffffff0f0f0f0f0f0f0f0fcccfcccfcccfcccfcccfcccfcccfccc0000ffff0000ffffffff0000ffff0000ccccccccc0c0c0c0ccccccccc0c0c0c0cccccccccccccccccccccccc00000000ff0000ffff0000ffff0000ffff0000ff0f0f0f0f0f0f0f0f0f0fffff0f0fffff
  | 0, 11 => 0xccccffffccccffffccccffffccccffff0000ffff0000ffff0000ffff0000ffffff000000ff000000ff000000ff000000ffaaffaaaaaaaaaaffaaffaaaaaaaaaaffffffffffffffffccccccccccccccccffffffffffffffffffffffff00000000ffffffff000000000000000000000000ff00ff00ff00ff000000000000000000
  | 0, 12 => 0x33ffff0033ffff0033ffff0033fffff0f0f0f0f0f0f000f0f0f0f0f0f0f000fffffffff0f0f0f0f0f0f0f0f0f0f0f0aaaaaaaaafafafafaaaaaaaaafafafafccccffccccccffccccccffccccccffccffffffff00000000ffffffff0000fffffff0fff0fff0fff0fff0fff0fff0fff00000ff000000ff000000ff000000ff00
  | 0, 13 => 0xffccffccffccffccffccffccffccffcc11115555111155551111555511115555ccccccccccccccccccccccccffffffffffaaffaaffaaffaacc88cc88cc88cc88aaaaaaaaffaaffaaaaaaaaaaffaaffaaffff0f0fffff0f0fffff0f0fffff0f0f3333333333330000333333333333000000550055005500550055005500550055
  | 0, 14 => 0xccccc0c0ccccc0c0ccccc0c0ccccc0c0aaaaaaaaffffffffaaaaaaaafffffffffcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcf0f0f000f0f0f000f0f0f000f0f0f000faaafaaafaaafaaafaaafaaafaaafaaaffcc0000ffcc0000cccc0000cccc00000f0f0f0f0f0f0f0fffffffffffffffffffffffffffffffffffff0000ffff0000
  | 0, 15 => 0xcccc0000cccc0000cccc0000ccccaaaaffaaaaaaffaaaaaaffaaaaaaffaa0000000000000000ffff0000ffff0000ffccff00ffccff00ffccff00ffccff00c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0ffffffaa00000000ffffffaa00000000eeaaeeaaeeaaeeaa0000000000000000fffff0f0fffff0f0fffff0f0fffff0f0
  | 1, 0 => 0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0ccccccccc00000000cccccccc00000000f0f0f0f0f0f0f0f0f0f0f0f0f0f00000ffffff00ffffff00ffffff00ffffff00ffffffff0f0f0f0f0f0f0f0f0f0f0f0fffaaaaaaffaaaaaaffaaaaaaffaaaaaaffffff00ffffff00ffff0000ffff0000cc00cc00cc00cc00cc00cc00cc00cc00
  | 1, 1 => 0xffccffccffccffccccccccccccccccccfffff0f0f0f0f0f0fffff0f0f0f0f0f0fffffffff0f0f0f0ffffffff000000000000000000000000fffffffff0f0f0f0ffffffffffff0000ffff0000ffff0000fffffffffffff0f00000000000000000cccc0000c0c00000cccc0000c0c00000cfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcf
  | 1, 2 => 0xaaaaaaaaaaaaaaaaffffffffffffffffcccccccccccc0000cccccccccccc000000000000ffffffff00000000cccccccc03330333033303330333033303330333ffffffff00000000cccc000000000000f0f0fffff0f0fffff0f0fffff0f0ffff0000f0f00000f0f00000f0f00000f0f0ffffffffccccccccffffffffcccccccc
  | 1, 3 => 0x33330000333300003333000033330000f0f0f0f0f0f0f0f0ffffffffffffffff0000000000000000f0f0f0f0f0f0f0f0ffeeaaaaffeeaaaaffeeaaaaffeeaaaaffaaffaaffaaffaaffffffffffffffffffff3333ffff3333ffff0000ffff0000cccccccccccccccccccc0000cccc0000aaaaaaaaaaaaaaaafafafafafafafafa
  | 1, 4 => 0xff00ff0000000000ff00ff0000000000000000000000000000ff00ff00ff00ff0f3f0f3f0f3f0f3f0f3f0f3f0f3f0f3ffaaafaaafaaafaaa0000000000000000aaaaaaaa00000000ffffffff000000000f0f0f0f0f0f0f0f0f0f00000f0f000033333030333330303333303033333030030303030f0f0f0f030303030f0f0f0f
  | 1, 5 => 0xeeaaeeaaeeaaeeaaeeaaeeaaeeaaeeaa03030303030303030303030303030303ccccccccccccccccccccffffccccffff00550055005500555555555555555555fffff0f0fffff0f0ffff0000ffff000011551155115511551155115511551155cccc0c0ccccc0c0ccccc0c0ccccc0c0cffffffffff00ff00ffffffffff00ff00
  | 1, 6 => 0xffaaffaa00000000ffaaffaa000000000000fcfc0000fcfc0000fcfc0000fcfcaaaaaaaaaaaaaaaaaaffaaffaaffaafffff0fff0fff0fff00000000000000000ff00cc00ff00cc00ff00cc00ff00cc00ffff0000ffff0f0fffff0000ffff0f0f000000000f0f0f0f0f0f0f0f0f0f0f0f00000000ffffffff00000000ffff0000
  | 1, 7 => 0xf0f3f0f3f0f3f0f3f0f3f0f3f0f3f0f3ffffffffffff0000ffffffffffff0000ffff000000000000ffff000000000000cccc0000cccc0000ffff0000ffff0000ffaaffaaffaaffaaaaaaaaaaaaaaaaaaffff0000fff00000ffff0000fff00000ffeeffaaffeeffaaffeeffaaffeeffaacccccfcfcccccfcfcccccfcfcccccfcf
  | 1, 8 => 0xffff0000ffff0000ffff0000f0f0000000003333000033330000333300003333ffeeffeeffeeffeeffeeffeeffeeffeecc88cc88cc88cc88cc88cc88cc88cc88ccccffffccccffffccccccccccccccccffff0000ffff0000fcfc0000fcfc0000ffffffff0000ffffffffffff0000ffff0000ffff000000000000ffff00000000
  | 1, 9 => 0xfffc0000fffc0000fffc0000fffc000033333300333333003333330033333300aaaaaaaaaaaaaaaaeeeeeeeeeeeeeeeecfcfcfcf0f0f0f0fcfcfcfcf0f0f0f0fffffffffff00ff00ff00ff00ff00ff0000555555005555550055555500555555fffffffff0f00000fffffffff0f0000000f000f000f000f000f000f000f000f0
  | 1, 10 => 0x3333333333333333cccccccccccccccc000000000000000000000000000000000000ffff0000ffffaaaaaaaaaaaaaaaaffffaaaaffffaaaaaaaaaaaabbbbbbbbaaaaaaaabbbbbbbbccccfcfcccccfcfcccccfcfcccccfcfcffffffaaffffffaa0000000000000000ffccff00ffccff000000000000000000
  | 1, 11 => 0xff00ffffff00ffffff00ffffff00ffffffaaffaaffaa0000ffaaffaaffaa0000f0f0f0f0f0f0f0f0f0f0f000f0f0f000ffffffffffffffff0000ffff0000fffffffff000fffff000fffff000fffff000ffffffaaffffffaaffffffaaffffffaaffaa0000ffaa0000ffaa0000ffaa00000303ffff0303ffff0303ffff0303ffff
  | 1, 12 => 0xf0f0f000f0f0f000f0f0f000f0f0f000f0f0f0f0f0f0f0f0f000f000f000f00aaaaaaaaaaaaaaaaaaaaffffaaaaffffccccccffccccccffccccccffccccccffaaaaaaaaeeeeeeeeaaaaaaaaeeeeeeee000000000000000000000000fffffffff0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c0ffff0000ffff0000ffff0000ff000000
  | 1, 13 => 0xffffccccffffccccffffccccffffccccffffff00ffffff00000000000000000033333333333333333333000033330000ffccccccffccccccffccccccffcccccc0f0f0fff0f0f0fff0f0f0fff0f0f0ffff0f0f000f0f0f000f000f000f000f00000000f0f00000f0f00000f0f00000f0ffcfcf0f0fcfcf0f0fcfcf0f0fcfcf0f0
  | 1, 14 => 0xeeeeaaaaeeeeaaaa000000000000000000330033003300333333333333333333f0f0f0a0f0f0f0a0f0f0f0a0f0f0f0a0ffff0000ffff0000fffffffffffffffffffffffffffffffff000f000f000f000f0f0f0f0f0f0f0f0f0f0f0f0f000f000ffff0303ffff0303ffff0303ffff03030000ffff0000f0f00000ffff0000f0f0
  | 1, 15 => 0xff0fff0fff0fff0fff0fff0fff0fff0fffff0000ffff0000f0f00000f0f00000ffff0000ffff0000ff000000ff000000ffff0000ff000000ffff0000ff000000ffffffffffaaffaaffffffffffaaffaaf0f0f0f0f0f0f0f0f0fff0fff0fff0fff0f0f0fff0f0f0fff0f0f0fff0f0f0ff0f0fffff0f0fffff0f0fffff0f0fffff
  | 2, 0 => 0xff00ffffff00ffff0000ffff0000ffff0f0f0f0f0f0f0f0f0fff0fff0fff0fffffffffffffffffff000000000f0f0f0ffff0ff00fff0ff00fff0ff00fff0ff00ffff0000fcfc0000ffff0000fcfc0000000000000f0f0f0f000000000f0f0f0ff0f0f0c0f0f0f0c0f0f0f0c0f0f0f0c0aaaaaaaaaaaaaaaaffffffffaaaaaaaa
  | 2, 1 => 0xff00ff00f000f000ff00ff00f000f0ffffffffffffffffff000000ff000000aaaaaaaaffffaaaaaaaaaaaaffffaaaa003300330033003300330033003300330f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0cfffffffffff0fff0000000000000000000550055005500550000000000000000ffffffffcccccccc0000000000000000
  | 2, 2 => 0xff000000ff000000ff000000ffffeeffee00000000ffeeffee00000000f0f0fffff0f0f0f0f0f0fffff0f0f0f00055005500550055ffffffffffffffffcccccccccfcfcfcfcccccccccfcfcfcf0f0f00000f0f00000f0f00000f0f0000ffff0033ffff0033ffff0033ffff0033ffee0000ffee0000ffee0000ffee0000
  | 2, 3 => 0xff00ff00ff00ff00ff00ffffff00ffff000000ff000000ff0000ffff0000fffffcfcccccfcfcccccfcfcccccfcfcccccaaaaaaaaaaaaaaaaffaaffaaffaaffaaf0e0f0e0f0e0f0e0f0e0f0e0f0e0f0e0ffffffffffffffffffaaffaaffaaffaaaaaaaaaafafafafaaaaaaaaafafafafaafaaafaaafaaafaaafaaafaaafaaafaa
  | 2, 4 => 0xaaaaaaaaaaaaaaaabbbbbbbbbbbbbbbbfcfc0000f0f00000fcfc0000f0f00000eeeeaaaa00000000eeeeaaaa00000000000f000f000f000f000f000f000f000ff0c0f000f0c0f000f0c0f000f0c0f000aaaaaaaaffffffff0000000000000000ff00ff00ff00ff00ffffffffffffffff0000000000000000ff00ff00ff00ff00
  | 2, 5 => 0xffffffff0f0f0f0fffffffff0f0f0f0f0f0f0f0f000000000f0f0f0f000000000000ffcc0000ffcc0000ffcc0000ffccf0f0f0f0f000f000f0f0f0f0f000f000aaaaaaaaaaaaffffaaaaaaaaaaaaffffffaaffaaffaaffaaffaaffaa00000000aaaaaaaaffffffffaaaaaaaaaaaaaaaa05550555055505550555055505550555
  | 2, 6 => 0xffff0000ffcc0000ffff0000ffcc0000f0fff0fff0f0f0f0f0fff0fff0f0f0f0fffffffffcfcfcfc0000000000000000ffffffffffffffffffffccccffffccccffff0000ffff0000ffcc0000ffcc00000f000f000f000f000f000f000f000f00ffffffffffccffcc0000000000000000ff00ff00ff00ff00ff0fff0fff0fff0f
  | 2, 7 => 0x3333333333333333333333330000000000000000000000000f0f0f0f0f0f0f0fcccc0000cccc0000ccccccccccccccccfff00000fff00000fff00000fff00000ffffffffffffff0000000000000000000000ffff0000ffffffffffffffffffff00ff00ff00ff00ff00ff000000ff0000ccccccccccccffffccccccccccccffff
  | 2, 8 => 0xffccffccff00ff00ffccffccff00ff00fff0fff0fff0fff0ff00ff00ff00ff00f0f0f0f0f0c0f0c0f0f0f0f0f0c0f0c000000000333333330000000033333333ccccccccccccccccffffffffffffffff0000000000000000ccccccccccccccccaaaaaaaaaaaaaaaaaaaaaaaafffffffff0f0f0f0f0f0f0f0f0f0fffff0f0ffff
  | 2, 9 => 0xffaaaaaaffaaaaaa0000000000000000ffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0ffffffff00000000ffffffff33333333fffafffafffafffafffafffafffafffa0000ffff0f0fffff0000ffff0f0fffffffeeffeeffeeffee0000000000000000aaaaaaaaaaaaaaaaafafafafafafafaf0000000000ff00ff0000000000ff00ff
  | 2, 10 => 0x33333333303030303333333330303030ffaaffaacc88cc88ffaaffaacc88cc88000000000fff0fff000000000fff0ffff0f0f0f0f0f0f0f0f0c0f0c0f0c0f0c0ff00ff00ff0fff0fff00ff00ff0fff0fffaaffaaf0a0f0a0ffaaffaaf0a0f0a0000000000f0f0f0fffffffffffffffffcccccc88cccccc88cccccc88cccccc88
  | 2, 11 => 0xffffffff00000000ffffffffffffffff0000000000000000ffffffff00000000ccccccccffccffccccccccccffccffcc000000000000ffff000000000000ffffaaaaaaaaaaffaaffaaaaaaaaaaffaaffffffffffffffffff0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0000000000000000bbaabbaabbaabbaabbaabbaabbaabbaa
  | 2, 12 => 0xffffffffffffffffcccccccc00000000fffcfffcfffcfffcfffcfffcfffcfffcffff0000ffff0000cccc0000cccc0000ffffffffcccc0000ffffffffcccc0000ccccffffccccccccccccffffcccccccc00ff00ff00ff00ff00f000f000f000f00000ffff0000ffff0000000000000000f0c0f0c0f0c0f0c0f000f000f000f000
  | 2, 13 => 0xffffccccffffccccccccccccccccccccffffffffffffffffc0c0c0c0c0c0c0c0ffffffffff000000ffffffffff000000ffffffffccccccccccccccccccccccccf0f0f0f0c0c0c0c0f0f0f0f0c0c0c0c0ffffffffffff00000000000000000000ffffffccffffffccffffffccffffffccfcfcfcfcfcfcfcfcf0f0f0f0f0f0f0f0
  | 2, 14 => 0xffffff00ffff0000ffffff00ffff0000ffffccccffffcccc0000000000000000f0f0f0f0f0f0f0f0c0c0c0c0c0c0c0c000000000ffff000000000000ffff0000fff0fff0f0f0f0f0fff0fff0f0f0f0f0ffffffffccccccccffffffff00000000ffffffffffff0000ffffffff00000000ffffccccccccccccffffcccccccccccc
  | 2, 15 => 0xffffffffffffffffffffffffff00ff00ffffccccffffccccffff0000ffff0000fff0f0f0fff0f0f0fff0f0f0fff0f0f0ffffffffffffffffffff000000000000ffffffffffccffccffffffffffccffccfffffffffff0fff0fffffffffff0fff0f0f0f0f0f0f0f0f0f0f0f0f00000000000ff00ff00ff00ff0000000000000000
  | 3, 0 => 0xffffffffffffccccffffffffffffccccfcfcfcfcccccccccfcfcfcfcccccccccffffff00ffffff00ff00ff00ff00ff0000ff00ff0000000000ff00ff00000000ffff0000cccc0000ffff0000cccc0000ffffffffff00ff000000000000000000ffffffffffffffffff00ff0000000000fffffffffffffffffffffffff0f0f0f0
  | 3, 1 => 0xffff0000ffff0000ffff00000000000033333333000000003333333300000000f0f0f0f0f0f00000f0f0f0f0f0f00000ffffffffff00ff00ffffffff00000000fffffcfcfffffcfcfffffcfcfffffcfc00ff000000ff000000ff000000ff000000000000ffffffff0000000000000000fffff0f0ffff0000fffff0f0ffff0000
  | 3, 2 => 0xffffffffffffff00ffffffffffffff00ffffc0c0ffffc0c0ffffc0c0ffffc0c0ffffffffcc00cc00ffffffffcc00cc00ffccffccffccffccff00ff00ff00ff00fffffffffffffffffcfcfcfcfcfcfcfcfcf0fcf0fcf0fcf0fcf0fcf0fcf0fcf033333333333333330000000000000000ffffffffffffffffcccc0000cccc0000
  | 3, 3 => 0x30303030303030303030303030303030fff0fff0fff0fff0f0f0f0f0f0f0f0f0ffffccccffff0000ffffccccffff0000ffffffffffffffffcc00cc00cc00cc00fffffff0fffffff0fffffff0fffffff0fcfcfcfcfcfcfcfccccccccccccccccc00000000f0f0f0f000000000f0f0f0f0ffffffffffffffffffccffccffccffcc
  | 3, 4 => 0xfffffffffffffffffff0fff0fff0fff0fffffffffffffffff0f0f0f000000000ffffffffffffffffffffffffffff000000000000ff00ff0000000000ff00ff00ffffcc00ffffcc00ffffcc00ffffcc00fffffffffffffffffffff0f0fffff0f0fff0fff0ff00ff00fff0fff0ff00ff00ffffff00ff00ff00ffffff00ff00ff00
  | 3, 5 => 0xffffffffc0c0c0c0ffffffffc0c0c0c0fffff0f0fffff0f0f0f0f0f0f0f0f0f0fffff0f0fffff0f00000000000000000ffccffccccccccccffccffcccccccccc00cc00cc00cc00cc00cc00cc00cc00ccfffffffffcfcfcfcfffffffffcfcfcfc00000000cccccccc00000000ccccccccfcfcfcfcfcfcfcfc0000000000000000
  | 3, 6 => 0xffffffffffffffffffffffffccccccccffffffffffffffffffffff00ffffff0033003300330033003300330033003300fffffffffffff0f0fffffffffffff0f0f0f00000f0f000000000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 6, 0, 0 => 0x14080a0680838c000d81010070100180005020680e0200300032040c01c04006000142e040501c00c000200c14020b001800050a81c04010030000a040a01c040060004c0a040401c04c0005848140d01001800050202004110030000a0b020280e1060003c080e0680818c000282c140901001800050401c04060030000a040180802006
  | 6, 0, 1 => 0x1408301780800c00028b8302703801800050501c042d0030000a0b020b00400600014162b0680800c000282c540a148098000505810500d1330000a0b138343c2660002c08250680800c0012014080301001800150501c04160030000a150508c040060282c080a1101c00e001081014200100180005058103e0d0f30000a0b0e834040c6
  | 6, 0, 2 => 0x147c180380800c0002854143d0380180005020f01a02003000760405034040060006c2a0a0680874c00058101420010e58000505810700d1bb0000a041b060040060001010070105800c000285410070100180005020d4060a0030000a04050d0040060001408180380818c000281066070109980005190280e020030000a21050c404006
  | 6, 0, 3 => 0x1408081e81c00c00028289207010018000b02028900200300026050200c14026000148e150501c00c000d810100d010e980005108108c020030000a042281c040060001408452200800c000282c140d0110d8000505810840d0130000a0b02028044160001408080380800c000282c08400100180005058107e0d0f30000a04018bc04006
  | 6, 0, 4 => 0x14a8040503404c000282c5c2729801800050581014520f30000a5105034040060001408070114000c00028101a02278018000505810140d0830000a0f1709c1a0060004c0a150501c04c0005810140d01139800050a82804110030000a04050089a0060002c98040501c00c000282c080d0112d80005059281a020630000a2e0a8280e006
  | 6, 0, 5 => 0x28b80808038018001b0a8280e020030000a0b1709c1a0c6
  | 7, 0, 0 => 0x14080a03808c000700010145f011782c0070002c140d100080c00700014085d0380802007000141656068080c26700014165c02028ae0070001416040516c043970016816040501c0459700014162a06808025870002c141d068082c00700014160a290080c0070002c080a10008ae0070002c5c0405034400070001416042b008ae26700014162e021581a2670001408550182804007
  | 7, 0, 1 => 0x14160405008d200700014160a13834d000700014080a06808ce0070001416043303404007000141665250340400700014160405034c800700014540a06808bc5870009016040714c0400700014080a31808bc007001881604050340400700014420405034040070004c0a0b020bc1a02700014166113808ae00700014160405034040c70002c0807010042c0070001416041180802007
  | 7, 0, 2 => 0x141a0200818bc0070001416043983402007000141604051c804007001c40a0b021581a02700014e0040501c043a700014de041802804007000101407011782c00700014160406804001e700014080a11808bc00700014160405034dc007000141604051b40400700014160405034d80070001408022b804bc0070002c080a069ac2c007000145c0406804bc00700014d4040501c04007
  | 7, 0, 3 => 0x14f85d0501c0400700014087305034bc00700010600a068082c0070001408753d808bc007001e8162e020281a00700014162a020281a1e7000141604050340079700014080a06978001e70001416042b034040c700014f0040c1dc04007000141604069d8020070004c0a0b020287a07700090160407034040c70001442043a828040070004c0a0b021d01a0270004c0a0b021941a027
  | 7, 0, 4 => 0x15085d068080200700014160406809060070002d0404050342c0070004c0a81020281a0270004c0a0b02028a402700014de2105200040070002c36040501c0400700014162e0c09c1a00700014080a2f808fe00700014080a069d8bc00700014083f06808bc00700014080a069f8bc00700014081803808020070001416040515cd000700014fa040501c0400700014080806808bc007
  | 7, 0, 5 => 0x4c0a0b2e010140d700014e0150501c04007002300a0b020281a02700014166f400080200700090080e06808bc007000141e040501c040070001516040501c0400700014160405034741e70004c1604050344002700014160405034048a7000141e040522404007000141604440090e00700014160417a180400700064160405008ae0070001416044283404007000141e041383404007
  | 7, 0, 6 => 0x4c0a0406808025e70002c080a03a4c04007000140892068092200700240160443008020070001416041e83402007000900a0b0e8340400700014de0a40008bc0070001416044780802007000151c040c03404007001c0080a038082c00700014e0040508c04007001681604051480459700014160419834042670004c0a0b3089c1a02700234160405034045974681416041383404008
  | 7, 0, 7 => 0x2c540a068082c58700014162e020293e007002780a0b022741a02700014169c020281a00700168160405008ae5970026c0a0b020281a00700015340405008ae00700168162e020281a59700014160404264040070001416044c0281a0070025c2605058101a01700014162e0509c0e0070001416044b008020070001416040c034040c70002c080a068092a0070001416040500928007
  | 7, 0, 8 => 0x14160406809440070025c2605020281a5e700014160a0127c0c00700014080a4b008bc00700014160405009420070002c080a118082c00700168160a068080c5970001416042a8bc0400700010ba0a038082c00700014160406809400070002c08022b8042c0070001416041394c0400700240080a43008bc0070002c5c04068042c00700014080a1e834bc00700014080a47808bc007
  | 7, 0, 9 => 0x2c08753d8082c00700014160a068094c58700014160413834040c7000141604050a4040070002c080a06858001e700090163e0703404007000141615040340400700014e00405008ae3a700014e02e020281a3a70001014022b9782c007000b8080a069782c007000141604068094a0070004c0a0b020281a6870001416040503400a470002c1a02008182c0070004c0aa305810140d7
  | 7, 0, 10 => 0x1416040501cdc0070001556040c03404007000141604050355400700014160454808020070002c083f068082c00700014162e0501c0c007002a016a706808020070001442040501c04007000900a04180340400700014e00a068080c3a70001416040501c040c70004c320b020281a0270001416042f80802007000281a02031782c0070002c0808068082c0070002c0873050342c007
  | 7, 0, 11 => 0x14080a03808bc007000141e0405008ae007000141e2e020281a0070002c360a068080c00700210ba0a068082c00700014160401828040070004c0a0b020295e0d70001416043d8095c007000141604052b40400700014162e02028ee00700014160405035580070002c360405008ae0070002c362e020281a007002a14e0a06808bc007000101418038082c00700014080a2f808bc007
  | 7, 0, 12 => 0x14162e020282200700014163e0c034040070001416041b02804007000141604050356a0070001416270680800b470001408b30501c040070004c1604068080216700015640405034040070001416040680962007000141e0a068080c0070002cde0a400082c0070004c0a0b02028049f70002c080a06809600070025c0a0b020280e007000144204178340400700014160a3b8080c007
  | 7, 0, 13 => 0x2c080a4b0082c00700014160a010440c0070001416040501d760070004c080a06808bc167000157404050340400700014162e0509cae0070001416b9020281a00700014160432834040c7000141604052e0040070002c080a1e8342c0070002c080a478082c007000140875181ec040070001408300503404007002a016b7020281a0070001556040501c0400700014080a068096c007
  | 7, 0, 14 => 0x14162e0503590007000158e0405034040070004c0a0b0501c0406700014162e02028a600700014080a038098c0070001416c5020298800700014080a61808bc0070001408c2050340400700014082f06808bc00700014162e0207c1a00700304080a06809800070001416045f834040070025c260b020281a1670004c0a0b1701014077002f97a0405258040070001578040503404007
  | 7, 0, 15 => 0x282c080a0680800d08000159e04050340400700014e0040501c04007000141604050099c0070004c0a0b020299a0d70004c161b020281a02700014087406808bc00700014086506808bc00700014163e0501c04007000141604660340400700014160a298080c00700014162e658281a0070001416040503594007003257a04050340400700014080a0401c040070001416041e81c02007
  | 7, 1, 0 => 0x4c0a0f020281a0270002c080a2f8082c007000150204068080200700014160405035a6007000141604290080200700014162e0515c0c00700014420405008ae00700014080a69008bc00700014422e020281a00700014e0040401c0400700014160405008ae0c7001e00818068082c00700014162e020281a0c700014080a1e81cbc00700014162e020281ad170004c0a0b02028ee027
  | 7, 1, 1 => 0x14162a1f8340458700014162e1383400267002f97a040501c0400700014165c020340200700014080a29008bc00700014080a06809b000700014160405009aed6700014080a03809aa007000000a04018280400600014420a068080c0070001416150501c040070002c080d1000802007000900a040c01c040070004c0a0b021541402700014160a068080c0c70004c0ad405810140d7
  | 7, 1, 2 => 0x25c0a0b050340c0070001416b7020280e007001c0360405034043a7000141604040340400700014c22706808bc0070025c0a0b02028ae00700014080a03809b800700014b80405034bc00700014160a0e81c0400700015b6040c034040070002c080a039d82c0070004c0a0b170284e0d700010140d10008bc00700014085606808bc26700015b4d9020281a0070004c0a0b0202804117
  | 7, 1, 3 => 0x14160405390040070002c080a06b8c2c00700014160406804d00070002c080a06809c459700014080a7081c040070004c0a0b1701014577000141604052ecae00700015c004050340400700014e004050f40e00700015be0a06808c00070002c082f068082c00700015085d0508c040070001416de020281a0070001416046e834040070001416041f834040070004c0a0b02028a6027
  | 7, 1, 4 => 0x14162e0202932007000141604750340400700014081806809d200700014085d050f40e0070001408300501c0400700014080a069a0bc00700064160406808020070002c0874068082c00700014160422834040070001408e80c034040070004c0a0b05008ae06700014160406809ce0070004c0a0b170281a06700014160406809cc0070004c0a21020281a02700014160405035ca007
  | 7, 1, 5 => 0x14080a06809e0007000141682020280e00700064080a06808bc007000000a150501c0400600014160a4c8080c0070002cde04050800400700015de2e020280e00700014e0040503404ee700014160405009da00700015d8040501c0400700014163e05008ae0070001416b9020280e00700014160406809d600700014080305034040070002c080a1e81c2c0070002c080a1000800d67
  | 7, 1, 6 => 0x14160479834042670001416040127c020070001416b70509c1a007001681604068080259700014160479034040070002c0856068082c2670004c0a7d020280e02700015e204050340400700014161505008ae00700014162e02028b6d6700014160457834020070002c080a2d88004d67000141604050343cd6700015de0a038080c00700204080a068082c0070002c080a290082c007
  | 7, 1, 7 => 0x2f97a0a068080c00700168080a06808bc5970001416040503400f7700014160405009ec00700014162e021181a0070002cc227068082c007000144204052180400700014080a0c0f40e00700014162e023d41a007003d00a7d020281a0270001416560e8340426700014080a57834bc0070282c080a0380800d0800014160a2d8080cd67002f97a0405008ae007002f97a2e020281a007
  | 7, 1, 8 => 0x3ec16b7020281a007000141e040514c040070002c140d3b0182c00700014162e0201c020070001416047d0340400700014e00406808023a7000145c040517cbc007000141646068080c0070001416047c83404007000101a02009782c00700014162a0501c0458700014080a03809f000700014080a0127cbc0070004c0a0b020281abb700014160a0e808ae0070002c080a3b15c2c007
  | 7, 1, 9 => 0x26c260505810140d70004c0a0b1f0281a0270004c0a0b02260140d7000145c040501cbc00700014160480834040070004e000505810140d70001416b7050340c00700014162e7f834020070004c0a0b0202932027000141607010040c00700014145f01018bc00700014080a7f01c040070001408fd0501c040070001416040517c040070001416b702028ae00700015f8040501c04007
  | 7, 1, 10 => 0x1416040501cec0070001416041f81c040070001416043b80802007000141604050340505700014170413834040070002c3604068080200700014140701018bc0070001416040401c04007000141604398280e0070002c080a069a02c00700016060405034040070004c0aef020280e0270002c080e0680a04007000142a0a0681c04007000141e0405034040c70001416040501c001e7
  | 7, 1, 11 => 0x14161d06808002670004d7cbd020281a02700014160405034050a700014080a3b808bc00700014600a068080c00700014160405034010970002c080a43008010870001416042a808020070006c080a06808bc00700014080a0680a0e0070001416040680a0c007000141e0406808020070001408181381c040070004c0a0b0a8281a02700014083005008ae007000145c04180281a007
  | 7, 1, 12 => 0x4c0a0b050741a0270001416043a08c040070004c160405034ec1670002c080a06c342c0070001408e80c01c040070001416040530c0400700014160a4000a1800700014160401044020070004c0a0b021181a02700015085d0501c0400700014160417834040070002c080a29008005970001416040680a1600700014160406808a000700014168202028ae0070009016040701c04007
  | 7, 1, 13 => 0x16220405034040070002c080a0127c2c00700014e02e020280e00700014080a01044bc0070004c0a0b5b810140d70004c0a0b0201c0401700014f00406809f00070004c0a040517c045e700016202e020281a0070002c080a578342c00700014162e138340200700014160a0680a1e0070001416040514c040c700014e00405264043a700014090e0501c0400700014085505008bc007
  | 7, 1, 14 => 0x14091506808bc0070025c260505810140770282c080a0681c001e800014e01505034043a700014160a13834001e70004c0a040501c045e7000141604053480400700014e00a038080c007004500a0b020281a0070001416042980802007000145c0a13834bc0070001416040544c04007000141604050343c2670001416043a8bc040070001416043a0340400700014d4040680a24007
  | 7, 1, 15 => 0x4c0a04180281a02700014420406808020070002c080a06c642c00700014160406808020c700014166f17a000400700014160406c60020070002c5c040501c2c00700014ba0a0680a2e00700014162e0202846007001c0080a068082c3a700014080a29808bc007000141604050a01a00700014162e0215c020070002c360405264040070002e2c2e020281a00700014162a05008ae587
  | 7, 2, 0 => 0x14162e0246c1a00700014162e021d4f60070001416040515c001e70004c0abc020281a02700014d404038080200700014171a020281a1e700015085d3a03404007000145c040515cbc0070002c1407010182c0070001416040501c00f7700014160a118080c007000141e3e050340400700014163f06808005870001416022b8040c007000000a040401c0400600014162e068040c007
  | 7, 2, 1 => 0x141604051d8ae0070001416753d8080c0070001416041f808ae00700014162e020fc1a00700014160a06818001e700014091d0501c0400700014f0040c01c040070001414022b818bc00700014160404008ae0070004c0a0b8e010140d700014160439828ae007000145c0a06818bc0070004c0a0b41010140d700014162e020201a00700014080a06808bc0c70002c36150503404007
  | 7, 2, 2 => 0x2c0855050082c00700090162e020381a0070001502042283404007000145c04050600e0070025c0a0b020340200700014160a069d80c0070003c080a068082c00700014163f068080c007004840a0b900281a02700014171f0503404007000141608068080c00700014080a0680a3c00700014e00405008220070001442040516c040070002c080a3b8082c007002a016a70501c04007
  | 7, 2, 3 => 0x1416040503650007000141604050364e00700014084693034040070002c080a010442c007000141604054940e0070001416270680a480070025c0a0405034bc00700090160e068080c00700014085d0500822007000141604918340400700015085d05008ae00700014163e0514c04007000141418038080c0070002c080a06858012270004c0a70020280e02700090160407008ae007
  | 7, 2, 4 => 0x14080a1981c0400700014163e05034040c700014080a0c1dc040070004c16040501c041670004c0a0b020284602700014080a0680a5a00700090160496034040070004c0a042e8280e0270004c0a0b02008ae01700014160405036560070002c5c0a138342c0070004c0a0b170101a01700014172a020281a007000140830051ec0400700014160406aec020070002c080a06ca42c007
  | 7, 2, 5 => 0x4c0a0b020281a1e700014162e020281a3770025c260505810145770001416044c8080200700014162e020292c007000145cd9020280e0070004c0a0405008ae5e70002c080a298082c0070004c0a2e020281a5e700014080a06aecbc00700240162e020290c0070001416041781c04007004bc16040680a5c0070004c0a0b0680802067000153821020281a0070001408080681c04007
  | 7, 2, 6 => 0x25c2605058281a06700015de0403808020070002c5c040515c2c00700014160a4b0080c0070001416040a034040070004c0a0a068080c5e70004c0a0b020201a0270004c0a0b021cc140d7000166604050340400700014163e068080200700240160a430080c00700014160a1e8340c0070001416ff0680a6400700014160405034053170004c0a0b021d4f60270001417300503404007
  | 7, 2, 7 => 0x4e80a70020281a0270002c080a068082c0c700014160a0680a72007000141604054e00400700014080a4c808bc0070001416043a01c04007000166e04050340400700014081803808002670001416043281c040070004c0a0b020281a767000141736068080c007000141604050361a007000141604050340535700014080a0c008220070004c0a0b020fc1a0270001668040501c04007
  | 7, 2, 8 => 0x2f97a04068080200700014f0040c008ae00700014f02e020601a0070004c480b020381a027000141604050093e0070004c0a0b0202a7a02700015340405034040070001416042d80802d6700014161506808020070004c0a04050600e0270001678040501c0400700014160405034053b70002c14022b8182c007000147c0a06808bc0070002c5c0a068182c00700084080a068082c007
  | 7, 2, 9 => 0x14160a2f8080c0070004c0a0b378290002700014161d06808020070002c080d3b0042c007000141604a00340400700014f018068080c0070001416040500a7e00700014080a2d808bcd67000142a0a06808bc0070001502040501c04007002a016a705008ae007001c036040501c0400700015020405110040070004c0a842e8281a0270001416040680a7c26700014162e02028be007
  | 7, 2, 10 => 0x14141d06808bc00700010140d3b1782c007000141604a2834040070001416b7020340200700014084606808bc007000141604050363200700014165c020280e00700014e00404034043a700014085f01004bc0070025c1604050342c0070002c080a4300a880070050c0a0b0202a840270002c080a1001c040070001416040503682007000900a0b02154040070001416042b01c04267
  | 7, 2, 11 => 0x14162e020281b4a700014080701004bc00700014f85d0503404007001680a0b020281a1e7000900a0b1709c1a00700014080a06809aa3a700014160405036920070004c0a0b020292c02700014162e7f8281a0070002d4e0a0680a90007000141747170281a00700014174613834040070004d200b020290c0270004c0a0b020287a0d70001416611381c040070004c0a0b020291e027
  | 7, 2, 12 => 0x1416049181c0400700014174c020e01a00700014160417808ae00700014162e020bc1a0070002c3604040340400700014080a0680a960070004c160405008ae1670004c162e020281a1670001416040d034040070002c080a06aec2c00700014080a0380922007000156e0405034bc0070001416042a9ec040070006416040c03404007000141617020281a0070001416043283404267
  | 7, 2, 13 => 0x14092605034040070001416040501cd0007005440a0b020281a0270002c080a4c8082c00700014162f068080c00700014162e0202aa000700014162e13834f600700015a80b020281a00700014160405034014f700014174e1383404007000141e04050340400700014083006808020070004c160a068080c16700014080a2f81c0400700014161505264040070053416040503404007
  | 7, 2, 14 => 0x1416040503652007000141604aa034040070006416040501c0400700014175305034040070001416043a008ae00700014160432808ae007003bc080a038082c0070004d500b538281a02700014162e021d01a00700014162e021941a0070001416820203402007000141752020281a0070004c0a0b02028be0270002c7c0a068082c0070004c0a78020601a0270001416040503401227
  | 7, 2, 15 => 0x2c080aae8082c007002f4080a0680ab800700014160a1e81c0c0070002c080a2d8082cd670002c2a0a068082c00700014166f021180400700015040405034bc00700014160405036b60070001416040680ab559700014160405560ae0070001416040500aae007000141674068080c007000901e040703404007000141665068080c007000141756020281a0070002c080a0680aaa007
  | 7, 3, 0 => 0x14080ab1808bc00700014160a0680ac400700015020405008ae00700014162e02028a400700014080a06809b96170001408150501c0400700014e0040380802007000141604b0034040070057ebc0b020281a027
  | 8, 0, 0 => 0x5810140d010182c0080282c085505034040080282c080a1f83404008b201416040501c0400800014160a0115c0c00700014162e050340c007000144204050340400700014160405034040c70282c080a04034040080282c0875051ec040085402c080a068082c00800014162e02028ae0070282c080a068098c0080282c54040501c0400805810140d400082c0080282c140d010040c008
  | 8, 0, 1 => 0x2da4160405034040080282c09680503404008a1814160405034040080282c080a06809aa0081201416040c03404008059bc080a068082c0080282c5c04050e01a0081202c080a07034040080282c080a06d9c040080282ecc040503404008029c01604040340400805810140d0105800d680282c080a03808003a802810140d011798000802bbc16040501c040080282c080a06d9404008
  | 8, 0, 2 => 0x48014160a068080c00802810140d01178002680282c080a06808016a80282d7a0a068080c00809814160405034040180282c080a068080039848014160405008ae0080282c080a0680a0400848014162e020281a008099680a0b020281a0285f02d7a040503404008098141604050340e0280025c0a0b020281a0070282d7a0405008ae0080282d7a2e020281a0080282c080d0100400268
  | 8, 0, 3 => 0x1201416040501c0400897814160406808020080282c540a06808005880282c080a0680a480080004c0a0b02028045770004c0a0b17010140d70282c5c0405034ae008120141604138340400800014160405035760070282dfe0405034040080282c080a2f808bc0080282c080ab5834040080282e8e0405034040083c02c080a068082c00802811240a06808bc0080282c080a06809b8008
  | 8, 0, 4 => 0x282c080a06db80400809816bc0b020281a02800014163e05034040070282c540405008ae0080282c5c2a020281a0080282c080a038082c0085f01416040680802008000141604052640400702a1016040508c040080282c080a70834040080282c080a03808bc008b6814160405034040084f014160405034040080004c0a0b05034040670282c140d0115c0c0080282c080ab603404008
  | 8, 0, 5 => 0x2bbc162e020281a0080981416bd020281a0280282dd80405034040087a04c0a0b020281a0280282c080a0680a88008b8814160405034040085f014080a06808bc00802dc01604050340400802b7c080a06808bc008029e0080a0c034040080282c540a068080c0080282c080ab7834040080282c0830050340400800015de040501c040070282c0827069ec0400802b6c16040503404008
  | 8, 0, 6 => 0x141604230340400702810ea0a06808bc00809814167d020281a0280282c140d01018003a80282c08a70501c0400802bbc160a068080c008002f97a040503404007b90141604050340400809a400a0b020281a0280282c080a0115c003a80282c087506808020080282c5c0405034003a8af814160405034040080001416040516c04d67000141615050340400702bbc160405008ae008
  | 8, 0, 7 => 0x1416b7020281a00705810140d0105ae80080282ee604050340400800014160403808020070282e982e020281a008098141604068080200800014080a2f808bc0070282c080a06809d20080282c080a0680a7c008029c016040501c0400805810140d01058002680981416040503404578098141604052741a0280282c08e8050340400800014160a0e834040070002c080a069d82c007
  | 8, 0, 8 => 0x4b84c0a0b020281a0080282e8c0405034040080282c085d0501c040080282df804050340400800014080a03808bc0070282cc2040501c0400809814162a020281a0280282c080abc834040080282c080a068080178809814080a06808bc0080282c080a17834040080282c08560501c040080282c080a06809f000802ddc160405034040080282c080a06808017680282c080a06dd404008
  | 8, 0, 9 => 0x282c080a3a0340400812014160a068080c0080282c086505034040080282c080a0115cbc0080282c5c0405034bc0080282ef8040503404008bd814160405034040080282c080a7f0340400812014160405008ae0080282c08fd05034040080282c080a06809c400812014162e020281a0080282c088806808020080282c5cb7020281a008bd014160405034040080282c080a0115d3e008
  | 8, 0, 10 => 0x282c5c0405034f60080282e9c0405034040080282c5c04050350c0085f02c080a068082c0080282c140d01018bc008908141604050340400809814160405034043a80282c080a0115c2c0080282c5c04050342c0080282c080a0680ab800809815de0b020281a0280282c080d010050e0080282c080a038080059802df8160405034040080282efa0405034040080001408300503404007
  | 8, 0, 11 => 0x2d0141604068080200805810ea0a068082c0080282c080d038080200802810145f06808bc0080282c098105034040080282c08560503404268c0014160405034040080282c140d3d8080c0080282c080a0c01c04008bf814160405034040080282c140d430080c0080282c0818138340400802810140d01179220080282cde043a82804008000141682020281a0070282c140d010182c008
  | 8, 0, 12 => 0x282c080a1381c04008098900a0b020281a02802810140d01004bc00800014162a0503404587029c0160405008ae008029c0162e020281a0082d014080a06808bc00802810140d03808bc00802a1016040501c040080282cc20a13834040080282f060405034040080282c080a06808018280282c090e05034040080282c08a705008ae00800014e0040501c0400702a10165d0503404008
  | 8, 0, 13 => 0x282c080a03808005880282c085605008ae00809814160405034045e80282c5c042b0281a008029c0160a068080c0080282c080a068095c0080002c080a038082c0070001416040508c040070982c080a068082c0080282c080a06809ae0080282c140d0101b080080282c080a06808b226800014085d0501c040070001416040115c020070282c080a2d81c0400800014162e0203402007
  | 8, 0, 14 => 0x1416043a9ec040075401416040501c0400800014160405034001e7098141604050350c0280282c08e80501c040080282cac0a068080c0080282c085d05008ae00800014080a0115cbc0070282cc20405008ae008000145c0405034bc0070282cc22e020281a0080981416040503404168c38141604050340400800014160d010040c0070282c098605034040080282f0a040503404008
  | 8, 0, 15 => 0x282c080a0115c005980282c080d01004015980282c5c0405034005980282c080a0680b14008029a81604068080200800014160405034ec00702810ea3005034040080001416041f834040070282c080a0680a2e00805810140d010580189800014140d01018bc00700014160404034040070282cc20a068080c008000141604398281a00709814160405034f602802e2016040503404008
  | 8, 1, 0 => 0xc601416040503404008029c0080a0681c0400800090160407034040070282c140d01018005980282c080a0680a180080282c080a0680ae80080282c091d050340400800014080a0c01c04007029e016040c0340400802a1016043a034040080282c089205034040080282d7a04068080200802e2c160405034040080282c080a038080c0080282c5c0405034001e802810140d01178c0008
  | 8, 1, 1 => 0x282c080a0701c0400809814e00b020281a0280282c080d010062400848014080a06808bc0081201416043a834040080282c080a06e40040080282c080a0c008ae0080282c5c04050601a0080282f1e04050340400802af4080a06808bc0080282c080a0115f1c00800015085d05034040070282cde040501c040080282c080ac683404008098141604538281a0284801416040680802008
  | 8, 1, 2 => 0x1416040523c0400702a10162e020281a00805810140d010042c00809814160405036840280981416042b0281a0282d02c080a068082c00805810140d038082c0080282c080a0680800ee80282c1418068080c00802810ba0a0681c040080004c0a0b020340401797814160405034040080282c080d0115c020080282c080a068080191800014166f05200040070282c08560680800268
  | 8, 1, 3 => 0x5810145b0688004008120141e0405034040080282cde04178340400800014160405258040070981416042e8281a0280282dbe0405034040080004c0a0405034045e70282c09920503404008098141661020281a02802810140d0115cbc00802b68162e020281a008a184c0a0b020281a0280024016040521804007029e016040501c04008000141604050f41a00702a10160405008ae008
  | 8, 1, 4 => 0x28a8080a06808bc00809814160405034045980282c145b068080c0080282c080a0115c005880282c5cd9020281a00802810140d01178fe0080002c080a0115c2c0070002c5c04050342c0070282c080a2d808ae0080282c080a13808ae0080282c5c040516c1a0080282c0993050340400802a10160a068080c0080282c080a19834040080282c540406808020080025c260505810140d7
  | 8, 1, 5 => 0x4f04c0a0b020281a0280282d8a2e020281a00800014f0040c03404007098141604900281a028ca814160405034040080282c081806808002680282c080d01004003a80282d9604050340400802cd01604050340400854014160405008ae00802bbc1604068080200854014162e020281a0080281014180681c040080282c080a06809900080282f280405034040080002c140d010182c007
  | 8, 1, 6 => 0x4802c080a068082c0080282c140d010180178802a04160405034040083802c360405034040080c814160405034040080282c080a0680a900080282c5c040503400d680282c080a0115c0c00802810140d01178003a802bbc080a06808bc0081201416040514c04008098141604050601a028002a016a705034040070282e7804050340400854014160a068080c0080001416040517c04007
  | 8, 1, 7 => 0xaf84c0a0b020281a028cb814160405034040080282c080a07008ae0080282c5c04050381a0080282cde0a068080c0080282c080a03808002680282c5c0405035880085f014160405258040080282c0827068080026812014160405034040c809815080b020281a0280282c080a47834040080282cde0405008ae0080282c140d0101800d680282cde2e020281a00802e5816040503404008
  | 8, 1, 8 => 0x29e0160405008ae0080001416041783404007029e0162e020281a00802810140d011780161809814160405034045880282c140e068080c008648141604050340400812014160406808020080004c160405034041670282f3004050340400805810140d0115c2c0080282c080a06808018982d02c080a06808005980282c080a44034040080981416040516c1a0280981416040509c1a028
  | 8, 1, 9 => 0x58a8080a068082c0080282c080d4300802008029e0160a068080c0080282cf80405034040080282c080d010042c00809aa00a0b020281a02812014080a06808bc0080282c080ac801c040080282c080a960340400802af4080a0c034040080282c080a0680800b480282c080a06809220080282c080acd03404008098141604050350002805810140d0105b320080282c080d01004bc008
  | 8, 1, 10 => 0x2810140d3d808bc00860814080a06808bc0085f01416040501c040080981416040503404d6802810140d43008bc0080282c080d0156802008000141604050f40e007098141604050340406802810140d011782c0080282c080a06e70040080001416043a0340400700014160432834040070282c080d3d808020080282c080a2f8340400802e6c16040503404008029c0080a06808003a8
  | 8, 1, 11 => 0x29c0160406808020080282c08750501c040089084c0a0b020281a0280002c080a06880040070001416042b03404267098141604050381a028000150204050340400700014160405148040070282c080a0680b3e0080282c099e05034040080282c08a7068080200809814166f020281a0280282c080a068094c00805810140d01058003a802e74160405034040087782c080a068082c008
  | 8, 1, 12 => 0x282c140d0101b140080282c085d068080200800014080d01004bc0070282cc20406808020080282c080a0115c002680282c5c040503400268029c0080a06808bc00802e88160405034040080282c0856068080200809814f00b020281a02800014166113834040070282f4204050340400800014165c020281a00712014163e0503404008028114e0a06808bc00802e8016040503404008
  | 8, 1, 13 => 0x282dfe04068080200805810140d0105b48008029c0160405034043a80282c080d01004005987a0141604050340400805810140d011782c0080282c080a068080159802810ba0a06808bc00802984080a06808bc008029a8160405034040080282cde0405218040081202c080a068082c00802e8c160405034040080282c140d01018002680981416040501c0400802810ac0a06808bc008
  | 8, 1, 14 => 0x282f4e040503404008029c0160405264040080282cfa04050340400800064160405034040070282c080ad3034040087d814162e020281a0080282c080a06808000c805810140d3d8082c00802810140d01178005980282c080d010065c00802810140d01370bc00838814160405034040080282e342e020281a0080282c080a0115c01918d28141604050340400800014160405034d0007
  | 8, 1, 15 => 0x141604052bc1a00702a101604068080200809814160405034042689d014160405034040080282c1e04050340400802a2c1604050340400802810141806808bc0080282c080a0680b320085f014160a068080c0080282cf8040501c040080282c080a4e834040085f014160405008ae0080282c080a0680a240085f014162e020281a0080282c5c0405034d00080282c08180680802008
  | 8, 2, 0 => 0x2a10080a06808bc0080282c140d01019900080282c085b06808020083802c080a068082c0082d01416040501c04008d501416040503404008000141604050093e0070282c0827068080200800168160405034045970282c087505008ae00805810140d0105b520080282c5c043a8281a008029e01604051dc040080282c080a0680801a880282c08460503404008029c016150503404008
  | 8, 2, 1 => 0x54014160406808020080282f5804050340400800010140d011782c00705984080a068082c0080282c080a798340400802810145b06808bc00802810142706808bc0080282c080d400080200805810ac0a068082c0080282c140d0101b56008b2014160405034040080282c080d01004005880282cea0a068080c0080282c080a03808020080002c080d010042c0070282c54041f83404008
  | 8, 2, 2 => 0x282c080d010040c0080282c080a0680801ad809af80a0b020281a02854014080a06808bc0080282c080d010066400800014160a038080c0070282c080a068080108809814160a068080c00802810140d40008bc00800014162e020280e00709814160405008ae00802810140d01178005880282cac0a0e8340400809814162e020281a00800014e00405034043a705810ba0a068082c008
  | 8, 2, 3 => 0x58101418068082c0080981416043a8281a0280282e08040503404008000141e04050340400702a10e00405034040080282c080a068080161802810140d0117800d680282cde04068080200802810140d01018bc008000141604051dc040070002c360405034040070282c420405034040080282c09ae05034040080282c080d0100400d68029bc4204050340400802a3816040503404008
  | 8, 2, 4 => 0x2810140e06808bc00800014160405008220070282c080a0115f640082d014160405148040080282cde040516c040084681416040503404008d8814160405034040084801416040501c04008029bc080a06808bc0080282c080a0680801b080282c080a2d80800d680282c080a068093e0080001416042a828040070282c080e06808020080282d7a040501c04008d781416040503404008
  | 8, 2, 5 => 0x1201416042b034040080282c080a0115c020080282c5c04050340200805810145b068082c008029e0080a06808bc00802aac16040503404008058101427068082c00860814160405034040082d014160405008ae0080004c0a0b020280e0272d014162e020281a0080282c5c04050340e00800014162e0509c1a0074202c080a068082c008029e01604068080200802ecc16040503404008
  | 8, 2, 6 => 0x282c080a0680ab400805810140d01058005880001416040514c040072d014160a068080c0080282c080a0115f3e0080282c140d038080c0085409016040503404008da01416040503404008
  | 9, 0, 0 => 0x54014160405034040080282c080a06a00040080282c080a06808005880002c080a068082c0070282c080a2d834040080282c080a138340400802a10160405034040080282c080a0c034040080282c080a06808005980282c085d050340400800014080a06808bc0070282cc20405034040080282c085605034040080001416040680802007029c0160405034040080282c08a70503404008
  | 9, 0, 1 => 0x14160a068080c00700014160405008ae00700014162e020281a0070282c080a06808020082d014160405034040080282c080a0681c040080001416040501c0400709814160405034040080282c087505034040085f014160405034040080282c080a0680800268029e0160405034040080282c080a07034040080282cde0405034040080282c080a0680800d680282c080a068080c008
  | 9, 0, 2 => 0x282c080a069ec040080282c080a06a18040080282c080a068082c0080282c080a06808bc00812014160405034040080282c080a06808003a802bbc160405034040080282c540405034040080004c0a0b020281a0270282c080a06808ae00848014160405034040080282d7a040503404008
  | 10, 0, 0 => 0x1416040503404007
  | _, _, _ => 0
def stateW : Nat → Nat
  | 6 => 67
  | 7 => 76
  | 8 => 76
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
  | 0, 0 => 0xf00780000000000000f3f300ffff00ffc03ff03fc000ff03ff00ffff000000000fffffffff0000000000ff003fc00fc03fff00fc00ff0000f00780000000000000f3f3000000cce67339be39b332ddcb8acc1c1fff07ffc03fc1c03f0ffc0300fffffffffffff000000000000000
  | 0, 1 => 0xfc0000f800000fffc0000003fc00e3e000000000003e3fc0f0000000039cf007bc3e20003c3ceef3f3f0ffff00f8003fc000000000000000fc00ffffc0000fffc00000ffff00e3e000f8003fc03e3fc0f003fcfffc63f0f87c01d03ffc3c11f00cf0e3e000f8003fc03e00000003fc00
  | 0, 2 => 0xffe67ff9bff9800000ff8a000000fffffffff000000000ffffff0000ff003fc00fc0000000fc0000e3e000f8003fc03e3c00e003fcf00000000000000fffffffffffffff000000ffc03fffc03fff0003ff00ffff0ff87fffffffffffff0c0cff0000ffe7fff9b000000000000000
  | 0, 3 => 0xe3e000f8003fc0383fc0d00388ff0000ffe67ff9b0000000000000000000ff003fc000003fc0000000fffc00ffffc00000003fffff0000ffffff000000000fffc00000000000e3e000f8003fc000000000000000ffff000000000fffffffff0000ffe00000f80000003e00000003fc00
  | 0, 4 => 0x3fc0000000ffe3e000f8003fc000000000000000e3e0ff07ffc0303e3fc0f0fc0300ffff00f8003fcfffffffff03fcff0000f007bc0000003c3c00f3f3f00000ffe7fff9b000000000f3f3000000ff0780000fc0000000fff300ffff0000000000003c3cee000000
  | 0, 5 => 0x3800000003e00003fc0e003f0ff0000ffe67ff9bff9bfffddff8affffff00ffc03ff03fffffff03ffff039c0000003e00003ffcee03f0ff1c1f0007c0003001ffc00f0003ffffffffffffffffc03fff00fc00ff0000ff07bfc00000000000f3f3000000ffe67ff9b0383fc0d00388ff
  | 0, 6 => 0xe3e0fffe7ffff0000000000000000000f007800000003fc000f3f3ff0000fce7f339be39b332ddfbfbcc0063f00783c1d00003c311f3f30ffffffffffffff03e00000003fc000000ff003fc00fc03c3c00fc00f00000ff003fc000003c3c00f000f0e000f0ff8000003e000000f3ff00
  | 0, 7 => 0xe3e000f8003fc0003fc0000000ff0000000000000fc03fff000000ff0000fce7f339be39b332ddfbfbcce01f00f83fc0303e003f0f03fc00fc0000003fffffffc000000000fffc00ffffc0000000000000000000039cff07bffe2000000000000000000000e0003980383fc0d00388ff
  | 0, 8 => 0xffe67ff9bff9b332ddff8acce3fc00f8003fc03e3ffcfe03fcffe00000f80000003e00000003fc000000f007bc000000000000f3f3000000ff003fc0003fc000ff03ff001c1fff07ffc0303e3fc0f003fcff039cf007bc3e2fffc3c3110c0c0f1f830f0043fe1fc1fc03e10ff0f0
  | 0, 9 => 0x1fe0ff07c03fcfc1ffc0f0fc03ffffff000000000000000000ffffffffff0ff87fffffffffffff0c0cff0000000000000ff9bfffdd000000e3e000f8003fcfc1c03f0ffc030000000000000000003fc0000000ff0000ff003fc00000000000000000039c0ff843c1d0003c3cee0c0c0f
  | 0, 10 => 0xfc630ff843c1dfffc3c3110c0c0ffffffffffffff03e3fc0f003fcff039cf007bc3e20003ffceef3f3ff03ff00003fffffffc00000ffff00039c0000003e00003c3cee03f0f0039cf007bc3e20003c3cee00000003ffff00003fffc00000fffc00001c1fff07ffc03fc1fffffffc03ff
  | 0, 11 => 0x3fff007bffff0003ffffff3f3ff03ff00003ffff0003fffff0000ff0000ff0000000fc0000000fc00000000cce67339bff9bfffddcb8accfffffffffffff0003c3ceef3f3f0ffffffffffffffffffffff000000ffff0000000000000000000000000000ff003fc00000000000000000
  | 0, 12 => 0xffff00f87ffff03fffffff000cffe3e000f80000003e3fc0f003fcffffff00f8003fc03e3fc0f003fcff0000ffe7fff9be39b332ddff8bcc039cf007bffe20003fffeef3f3ffffff000000000fffffffff0000ffe3e0fff83fffcffe3ffff0fffcff000000003fc000003fff000000ff
  | 0, 13 => 0x39cff07bffe2fc03fffeefff3ffffff03180cc641c64ccd22040433039cf007bc3e20003c3ceeffffff0000ffe67ff9b0003c3cccf382f00000ffe67ff9be39b332ddff8afffc1fffffffc03fffc03f0fffff00fc630ff840000fffc3c3110c0c00ffff001980064006400022007500
  | 0, 14 => 0x380f007803e00003c00e0f3f3f00000fffffffffe39b332ddffffffe3fcf0ffbc3fe03e3ffcfef3ffffe00000f80000003e3fc00003fcff0000cce67339be39bff2ddcb8aff0000ff0780000000000000f3f3001c1fff07ffc03fffffffffffffffffffffffffffffffc00000ffff00
  | 0, 15 => 0x39c00003c3e20003c3cee0000f00000cce67ff9be39bfffddcb8aff0000000000000fffc00000ffff000000ff07bfc00fc03fff00fff3ff03800000003e00003c00e003f0f0fc00000000000fffffffdd0000000000fce67f39b000000000000000ffe0ffffc03fcfffffc0f0ffffff
  | 1, 0 => 0x1cf007bc002000003c0ef00300039c0000000000003c3cee000000e3e000f8003fc03e3fc0f003fc00fc00ffffffc00fffffff00ffffffffffff07ffc03fc1c03f0ffc03000000ffe67339bff9b332ddff8accfc00ffffffc00fffc00000ffff000000f0003c0000003c3c00f000f0
  | 1, 1 => 0x39cff07bffe20003c3ceef3f3f0ffe000f8003fcfffffc0f003fcffffff00f8003fcfffffffff0000000000000000000fffffffff03fcffffffffffc0000fffc00000ffff00ffffffffc03fc000000000000000000000000000000000000003f0001f9fff07fffe3fc1fc3feffff3f0
  | 1, 2 => 0xcce67339bfffffffffffffff039cf007800000003c3ceef3f3000000fffffffff000000000f3f3f0fc630ff843c1dfffc003110c0c00ffff000000000000000000000000e3ff00f83ffff03e3fffff03fcff03e00000003fc0003fc0f00000fffffff007bc3e2ffffffffff3f3f0
  | 1, 3 => 0xfc000ff840000fffc000000c0c00e3e000f8003fcfffffffffffffff000000000000003e3fc0f003fcff0000ffe7f339bff9b332ddfffbcc0000ffe67ff9bffffffffffffffffc63ffffc3c1dfffc00000ffff00039cf007bc3e2000000000f3f3000000cce67339be3fbff2fdcbfeff
  | 1, 4 => 0xfc03fff00000000000000000000003fc000ff03ff00fc7fffffffc1ffffc03f1ffc0f000000cce67339b0000000000000000000000000000fffffffff0000001c1fff07ffc03fc1c00000fc0300fc600ff84001cfffc3c0100c0c0f1c03ff07ffc03fc1c00301fc0300
  | 1, 5 => 0xfce67f39be39bf3eddfb8afc1c030f0043c01fc1c003010c0000039cf007bc3e20003ffffff3f3ffffff0019800641c64ccd22347533ffe0ffffc03fcfffc00000ffff00ffff031980c641c640c122047503001cf007bc002000003c0ef3f300ffffff003fc00ffffffffffc00ff
  | 1, 6 => 0xff9bfffdd00000003fc00003c3fe0003ffcfe0000ff0000cce67339be3ff332ffcbffcce3e0fff83fffc0000000000000000000ff003c000fc03c3c00fc00f0fc00ffffffc03fffc00000ffff000000ff07ffc03fc1c03f0ffc03000000fffffffff000000000ffff00
  | 1, 7 => 0xffe300f8403fd03fffc0f103fcffffffffffc0000fffffffffffff00fc00000000000fffc000000000000000f00780000fffc00000ffff000000ffe67ff9be39b332ddcb8accfc00fff800000fffc00000fffc000000ffe7fff9bff9bfffddfffbff039ff007bffe30003c3feff3f3f0
  | 1, 8 => 0xfc00ffffc0000fffc0000003fc000063000003c1d00003c31100000f039cffe7ffffbff9bffffffffbff0000f0063c3820003c3cccf382f003fff007bffff0003c3ceef3f3f0fc00ffffc000003e000000f3ff00ffff00003fffffffffffff0000ff03ff0000000000003fffff000000
  | 1, 9 => 0xe000ffff80000ffe000000ffff00fc000ff843c00fffc3c3000c0c0f0000cce67339be39bf3efffbfbfc1f9fff07ffc03fc1fc3feffc0300ffffff003fc00fc03fff00fc00ffffff00198cc640064ccd22007533ffff00f800000fffffffff03fc00e3e000f8003fc03e0000f003fc00
  | 1, 10 => 0xfffc3c3110c0c0f039cf007bc3e200000000000000000000000000000003fffff0000ff0000cce67339bffff332ddffffcc0000cffe73f9fe39b332ddcf8ecf03fcf007bc3fe0003ffcfef3f3fffc00fffffff9b0000000000000000000ff07bfc00000000000000000
  | 1, 11 => 0x3ffff003fffffc03ffffffc00ff0000ffe640000ff9bfffddff8a00e3e000f8003fc03e3fc00003fcfffffffffffffff0003fffff0000fffc00ffffc0000fffffc000fffffffc00fffffff9bfffffffddffffff0000ffe640000ff9800000ff8a001fff0f007fffffc1ffffff0c00ff
  | 1, 12 => 0x1c00ff07ffc00fc1c03f00fc03001c1fff07ffc03fc0003f00fc00000000cce67339be39bfffffcb8aff03fff007bc3ff0003c3cfff3f3f00000fce7ff3fbe39b332ddfbfbfc0000000000000000000000ffffffe38000f8003e003e3c00e003fcf0fc00ffffc0000fffc00000fc0000
  | 1, 13 => 0xff9cfffffc3e2ffffc3ceefffff0fc00ffffffc00000000000000000fc630ff843c1dfffc000000c0c00039cff07bc3e2fc03c3ceefff3f01fffff07ffffffc1c03ffffc0300e00000f8000000003fc0000000ff001f00003fc03000003f0f000000e3e0f0ff803fc03e3fc0f0f3ffff
  | 1, 14 => 0xfce7f339b000000000000000fc6300f84001dfffc3c3110c0c0fe00000f80039803e3fc0d003fcfffc00ffffc0000ffffffffffffffffffffffffffff0003fc0000000ffe3e000f8003fc03e3fc0f00000fffc03ffffc3c01fffc00301ffff0003ff0000003fc0003fffff0000ff
  | 1, 15 => 0x1c1fff07ffc03fc1ffff0ffc03fffc00ffffc000003e00000003fc00fc00ffffc0000fc0000000fc0000fc00ff0000000fffc00000fc0000ffffffe67ff9bfffffffffff8affe3e000f8003fc03fffc0ff03ffffe3ff00f8003ff03e3fc0ff03fcff1fffff07ffffffc1fffffffc03ff
  | 2, 0 => 0x3ffff003ffff0003fffff0000ff1c1fff07ffc03fffc03fffffff00fffffffffffff000000000fc0300e000fff83fc00ffe3fff00fffcfffc00f0ff80000fffc00000f3ff000000ff07ffc03000000000fc0300e38000f8003e003e3fc0e003fcff0000cce67339bfffffffffcb8acc
  | 2, 1 => 0xffff00f8003fc03fc000ff03fc00ffffffffffffffc0000000fc00000000fffff339be39b332ddffffccfc6300f84001d03fc00011000c00001cff07bfc02fc0003f0efc0300fffffff83fffc000000000000000ffff001980064000000000000000fffff007bc3e2000000000000000
  | 2, 2 => 0x3ff0000003ff0000000ff000000039c000000000ff9bfffff000000e3ff00f8003fc03e3fffff03fcffffff001980064fffffffffffffff039cff07fffe30003c3ceefff3f01c00ff07c0000fc1c00000fc0300fc63ffffc001dfffc00011ffff000000ffe7c0000ff9800000fffb00
  | 2, 3 => 0xff003fc00fc03ffffffc00ff03ff0000003ff0003fffff0000ffe39cf0ffbc3e203e3c3ceef3fff00000cce67339bff9bfffddff8aff038000e0003f80383fc0f003f8fffffffffffffffff9bfffddff8aff0000ccfe733ffe39b332ddcbfeff0000ffe67ff9bff9b33fddff8acc
  | 2, 4 => 0xcce67339bffff3f3ddcf8ecfe00000f80000003e00000003fc000000000000000e39b332dd0000001c1f0007c0003001c0000f00030000000000000000003fc00003f0ff0000fffffffff0000000000000000000ff003fc00fffffffffffffff0000000000000fc03fff00fc00ff
  | 2, 5 => 0xffffff07ffc03ffffffffffc03001c1f000000000fc1c03f0f000000039c00003ffe20003fffee0000ffe3e000000000003e3fc0f00000ff0000cce67ffffe39b332ddcb8aff0000ffe67ff9bff9bfffdd0000000000fffffffffe39b332ddcb8accffff33198cc641c6400d22347500
  | 2, 6 => 0xfc00ff0780000fffc00000fff300ffff00f8003fc03fffc0ff03fcfffffff0ffbc3fe000000000000000fffffffffffffffffc3ceefffff0fc00ffffc0000fc0000000fff3000000ff003fc00fc0003f00fc0000ffffff07bffe20000000000000000000ff003fc00fc1ffff0ffc03ff
  | 2, 7 => 0xfc630ff843c1dfffc3c3110000000000000000000fc1c03f0ffc03000000f007800000003c3ceef3f3f0e000fff800000ffe000000fffc00ffffffffffc0000000000000000003ff00003fffffffffffffffffffffff00ffc03ff03fc0000003ff00039cf007bffff0003c3ceef3f3ff
  | 2, 8 => 0x39cff003fc00fc03fffeefc00ffe3e0fff83fffcfc03fff00fc00ffe3e00000003e003e3fc0f003f0ff00000ff843c1d0000000000c0c0f039cf007bc3e2fffffffffffffff00000000000000003c3ceef3f3f00000cce67339be39b332ddffffffe3e000f8003fc03e3fffff03fcff
  | 2, 9 => 0xffe67339b0000000000000000380ff003ffe0fc03fffe0fff0ffffff000000000fffffffff0c0c0fe3e0fffe7fffffffbffffdfffeff03ffff07fffff0003ffffffc03ff039cffe7ffffb0000000000000000000cce67339bff9f33fdfff8bcc000000ffc03ff00000000003ff00
  | 2, 10 => 0xfc6300f80001cfffc3c311000c0f0000f0063c382ff9bfffddf382f00000fffffffff000000000ffff00e3e000f8003fc0003fc0e003f0ff0000ff07ffc03fc03fff00fc03ff000000e000398ff9bfffdd0388ff0000ff07ffc03fffffffffffffff0000f007bc3820003c3cccf3f3f0
  | 2, 11 => 0xffff000000000fffffffffffffff0000000000000fffffffff000000039cff07bffe20003c3ceefff3ff000000003ffff0000000000000ff0000ccfff33ffe39b332ddcbffccffffffffffffffc1c03f0ffc03001c1fff07ffc030000000000000000000cfe673f9bff9b3f3ddcf8acf
  | 2, 12 => 0xfffffffffffff0003c3cee000000e3fcffffbfffeffe3ffffefffffffc00ffffc0000000000000f3f300fffff00780000ffffffffff3f30003fff007bc3e20003ffffff3f3f0ffff00ffc03ff03e0000f003fc0003ff00003ffff00000000000000003800000003e00003fc0000000ff
  | 2, 13 => 0xff9cfffffc3e20003c3ceef3f3f0fffffffffffff0003c00e003f0f0ffffff0000000ffffffffffc0000fffff007bc3e20003c3ceef3f3f0e3e00000003e003e3fc0f003f0f0ffffffffc0000000000000000000ff9cfffffffe2fffffffeeffffffe3fcf0ffbc3fe03e3fc0f003fcff
  | 2, 14 => 0xfc00ffffc0000fffffff00ffff00ff9cfffffc3e2000000000000000e3e000f8003fc0003c00e003f0f00000ffffc0000000000000ffff00e3e000f8003fcffe3ffff003fcfffffff007bc3e2fffffffff000000ffffffffc0000fffffffff000000ff9cf007bc3e2ffffc3ceef3f3f0
  | 2, 15 => 0xfffffffffffffffffffffffc00ffff9cfffffc3e2fffc00000ffff00e3e0fff8003fcffe3fc0f0fffcffffffffffffffffffc00000000000ffffff07bffe2ffffffffffff3fffffffff83fffcffffffffffffcffe3e000f8003fc03e3fc0f0000000ffff00ffc03ff000000000000000
  | 3, 0 => 0xfffffffffc3e2ffffffffffffff0e3fcf007bc3e203e3ffcfef3f3f0fc00ffffffc00fc03fff00fc00ffffff00000000003fc000ff000000fc00f00780000fffc00000f3f300ffffff003fc00000000000000000ffffffffffffffc03fff00000000ffffffffffffffffffffff03fcff
  | 3, 1 => 0xfc00ffffc0000fffc00000000000fc63000000000fffc3c311000000e3e000f80000003e3fc0f003fc00ffffff003fc00fffffffff000000fffcfffffc3feffffffcfefffffffc0000ffc000003fc0000003ff000000fffffffff000000000000000ffe0ffffc0000fffffc0f0ffff00
  | 3, 2 => 0xffffffffffc00fffffffffffffffff80ffffc03e0ffffc00e0fffff0fffff0003c000ffffffffff000f0039cff07bffe2fc03fff00fc00fffffffffffffff03e3ffcfef3ffffe3e0f0f83c3fc03e3ffcf0f3fcfffc630ff843c1d000000000000000fffffffffffff000000000f3f300
  | 3, 3 => 0xe06000f80001c03e03c010000c0fe3e0fff83fffc03e3fc0f003fcffff9cffffc0000ffffc3ceeffff00fffffffffffff0003c3c00f000f0ffe0ffffffffcffffffff0ffffffe3fcf0ffbc3fe0003c3ceef3f3f0000000f8003fc00000000003fcffffffffffffffffc03fffeefff3ff
  | 3, 4 => 0xfffffffffffffffe3ffff0fffcfffffffffffffff03e3fc0f0000000ffffffffffffffffffffffffff000000ff003fc00000000000fc00fffc00fffffc000ffffc3c00fffff0ffffffffffffffffffc0f0ffffffe3e0ff003fc00ffe3ffff0fc00fffc00ff003fc00fffffff00fc00ff
  | 3, 5 => 0xffff0000003e0fffffffff03f0f0ffe0ffffc03fc03e3fc0f003fcffffe0ffffc03fc000000000000000039cf007bc3e2fc03fffeef3f3f0039c0007803e20000000ee03f300fffff0ffbc3feffffffffff3ffff0000f007bc3e2000000000f3f3f0e3fcf0ffbc3fe000000000000000
  | 3, 6 => 0xfffffffffffffffffffffff3f3f0ffffffffffffffffffff00ffffff00000f0003c00fc003c3000c000fffffffffc03fcfffffffffffffffe00000f800000000000000000000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x4a10f02f8014024ad41466f3f3506eb500afc035302bc000ff036300ffffaa856aa13fffffffffa12300914aff503fcacfd43fff00fc9cffca10f57f801406ded55466ffff5524a5cce67339be39b332ddcb8acc1c1faa056a803b41c03f0fa00300fffffffffffff9212aab990240aa
  | 0, 1 => 0xfe10ffffc0140fffd55466ffff55e3e00080002104be3fc0f00120004b9cf02fbc3e224afc3ceef3f3f0fffffffffffff9212aab990240aafe10ffffc0140fffd55466ffff55e3e055fa957fc4be3fc0f05ffcff2529f0807c0b12613c3c11f090f0e3e055fa957fc4be3fc0f05ffcff
  | 0, 2 => 0xb5effff67ffbfffdbfffddff9eff0000557a955ec0000000005edcff914aff503fcacfd43fff00fc9cffe3e055fa957fc4be3fc0f05ffcff00000000000006ded55466fdbf55914aaa2aaa940fd43fff00a24000b5ef0fd07febfdb52beb990c0caffffffffffffff9212aab990240aa
  | 0, 3 => 0xe3e055fa957fc4bc3fc0d05fdcffb5effff67ffbf9212aab990200aa914aff503fcacd943feb005c9cfffe10ffffc0140921000000024000ffffaa856aa13fffffffffa12300e3e055fa957fc4b43fc0905edcffffffffd57febfffffffffffdbfffe20055fa801404be1540605ffc55
  | 0, 4 => 0x81405550154ac4943fc0005c9cffe3e055fa957fc0202a80900240aae3e00080002104be3fc0f0012000ffffffffffffffffffffffffffff4b18f02fbc1e024afc3c66f3f3f0fffffffffffffb6bfebffff3f3fada10ff7f80140fded55466ffff55ffffaa856aa13b6bfebfffa12300
  | 0, 5 => 0xc3c0557a957ec49e3fc0e05ffcffb5effff67ffbfffdbfffddff9eff6eb500afc035302bc000ff036300cbdcf57fbd7ee6defffceeffffff8d555555554af495ffc00f5c9ffffffffffffffffff53fff99fedcffdb5aff7fbfdecb4afebf66f3f3fab5effff67ffbfdbd3febd95f9cff
  | 0, 6 => 0xf7effffefffff9212aab990240aacb50f57f955ec6deffd466ffffffeeb5fdfff33dbefff776ffffffdd4a73f02f83d5d24ad69777f3f35afffffffffffffdbf3febf95ffcff914aff503fcacfd43fff00fc9cff914aff503fcacb403ebf00f090faea10f5ff801406fed55466ffff55
  | 0, 7 => 0xe3e055fa957fc4b43fc0905edcff914aff503fcacfd43fff00fc9cff6eb5fceff33dbe7bf736fffbfbdce20f55faaa9434be156b695ffc55fe10aa85554acfffd55466a123aafe10ffffc0140921000000024000dbdeff7fbffee9002aab880240aaa1e055f2157bc4bc3fc0d05f9cff
  | 0, 8 => 0xb5effff67ffbfffdbfffddff9effebfcf5ffbd7fe6fefffcfeffffffe34055fa955ec4be3fc0605ffcff4b18f02fbc1e024afc3c66f3f3f0914aff503fcac90aeaab660123aa1c1faa056a803d9f156b695dbc554b9cf02fbc3e24942968880e4ca557835a2ad6be190b3c03e153f0f0
  | 0, 9 => 0x1df0aa05556bcb41ea9496a003aaffffaa856aa139212aab995c9c5535ef0a807febf9212aab990000aaffffaa856aa13fffffffffa12300e3e055fa957fc260ea9496a243aa914aff503fcacd943feb005c9cff914aff503fcacd943feb005c9cff4b9ca5552960e24afc3ceead2f0f
  | 0, 10 => 0xb4630fd043c1ddb503c3110c0c0ffffffffffffffdbf3febf95ffcffcbdcf57fbd7ee6defffceeffffff01ef00003febf6defffffffdbfff4b9cf02fbc3e224afc3ceef3f3f04b9cf02fbc3e224afc3ceea363a090a5ff5000213fd4155499fc9c551c1faa056a803b41c03f0fa00300
  | 0, 11 => 0x4bfff02fbffff24afebffff3f3fa01ef00003febf0002aab990000aa9000ff5000000fd4155400fc9c55b5efeee67bb9bffdbfffddeb8accfffffffffffffb6bfebffff3f3faffffffffffffffffffffffa363aaffffaa856aa139212aab99000000914aff503fcac9002aab000000aa
  | 0, 12 => 0x25ef00807febf0212aab990000aae3e055fa957fc4be3fc0f05ffcfffffffffffffffdbf3febf95ffcff24a5cce67339be39b332ddcb8acc4bdef02fbffee24afebfeef3f3faffffaa856aa13fffffffffa12300f3eafffabfffcffe3ffff0fffcff014a00003fcac0002aab000000aa
  | 0, 13 => 0xdbdeff7fbffeefdeffffeeffffff914a03100cc2418408c9000404234b9cf02fbc3e224afc3ceefffff5b5effff67ffbfb69bebfddf392fa24a5ddf6777bfe39b332dddf9efffe1fffffea943fffd57f6fffff55b4630fd042811db503c3110c0c054a10000980040002400022006100
  | 0, 14 => 0x4b90f02f943e024afc14e6f3f3f024a5ddfef77ffe39b332dddfdeffebfcf5ffbd7fe6fefffcfeffffffe34055fa955ec4be3fc0605ffcffa5e5ddf6777bfebdbff2dddf9effda10ff7f80140b4ad41466f3f3501c1faa056a803fdfd57f6ffdbf55ffffffffffffffffffffffffffff
  | 0, 15 => 0x18c00003c2a20002828880000a025efcce67ffbfe39bbbbddcb8aee00000000000006ded55466fdbf55db5aff7fbfdecfdeffff66ffffff4380502a943e000a3c00e053f0f0ffffaa856aa13fffffffffa1230025adfce67f3bb8212a2a990200a8fff0ffffd57fcfffffd4f6ffffff
  | 1, 0 => 0x81ca00528002240c03c0ea003004b9ca0052820224afc3ceea12300e3e055fa957fc4be3fc0f05ffcffff5affffffdecfffffff66ffffffffffaa856aa13b61eabf9fa00300b4a5fff67339bffdb776ddff9eddff5affffffdecfffffff66ffffff0108f0003c0a02403c3c00f090f0
  | 1, 1 => 0xdbdeff7fbffeeb4afebfeef3f3fafff0ffffd57fcfffffd4f6ffffffffffffffffffffffffffffa363aa00000000000006ded55466fdbf55ffffffffeab53fffffffffffff55fffffffffffff9212aab990240aa4a10f02f8014024ad41466f3f3505f9ffa2ffebe3b4bfc3feff3f3f0
  | 1, 2 => 0x24a5cce67339befff776ffffbfdd4b9cf02fa834224afc3ceef3f3500000557a955ec00000000052d0fa34230a8042811921000311000000ffffaa856aa13b6bfebfffa12300e3ef55fabffff4be3febf95ffcff01e00000156bc0002a80900000aafffffaaffebf3ffffffffff3f3f0
  | 1, 3 => 0xb4000fd040000db50140000c0c05e3e055fa957fc6feffd4f6ffffff000000000000049e1540605dbc55feb5fffff33dbffff776ffffffddb5effff67ffbffffffffffffbffffe73ffffc3d5dfffd7d777ffff5f4b9cf02fbc3e224afc3ceef3f3f024a5cce67339bebfb772fddfbedd
  | 1, 4 => 0x914aaa002a800fd43fff00a00000000000000000000ac000660123003c3faa856a813b61c03f1fa00300a5e5ddf6777bf8212aa2990200aa24a5888462213efff776ffa123001c1faa056a803b41c03f0fa00300b4600fd04141cdb503c0100c0c0f14030a0042801901000301000000
  | 1, 5 => 0x25adfce67f3bbe79bf3eddfb9afc14030a00428019010003010000004b9cf02fbc3e224afc3ceef3f3f04a100009800400c6444422347511fff0ffffd57fcfffffd4f6ffffffda52031980c4418640c1220465034a1cf02fa814224ad43c6ef3f350ffffffd57febfffffffffffdbfff
  | 1, 6 => 0xb5efaa846aa13ffdbfffdda1020001ec00003d6be0002aa8980000aa24a5cce67339be3bf332ffcbabccf3eafffabfffc9202aab900240aa9108ff503c0a0fd43d7c00fc9cf5fe10ffffc0140fffd55466ffff550000000000000240c01406a003000000557a955ec0000000005edcff
  | 1, 7 => 0xe7e155fad57fd4bf3fc0f15ffcffffffffffeab53fffffffffffff55fe10aa8540000fffd55466a123004a10f02f801406ded55466ffff55b5effff67ffbff39bbbbddcb8aeefe10ffffc0140fffd55466ffff55ffffffffffffffffffffffffffff4b9ff02fbebe324afc3feff3f3f0
  | 1, 8 => 0xfe10ffffc0140fffd55466ffff550063000003c1d00002831100000affffffffffffffffffffffffffff018cf0263c3a2248bc3cccf392f04bfff02fbffff24afebffff3f3fafe10ffffc0140fffd55466ffff55ffffaa857febffffffffffa123aa01ef00002aa130002aab99000000
  | 1, 9 => 0xfa10ffff80140ffed55466ffff55b4420fd043c0cdb503c3000c0c0f24a5cce67339be7bf736fffbbbdc5f9faa056aa03b4bfc3fefa12300ffffffd57febfff53fff99fc9cff4b5a00098cc64002488922006122ffffffffeab53fffffffffffff5562a000aa8035002a0000f0036000
  | 1, 10 => 0x4940140000c0c054b9cf02fbc3e20002828880240a0000000000000000000000000000024a5cce67339befff776ffffbfdd24a5cdf67379fe39b332ddcf8ecf4bfcf02fbd7fe24afebcfef3f3fafffffffffffff9212aab990240aadb5aff7fbfdec9002aab000240aa
  | 1, 11 => 0x91efff503febffd43fff99fc9cffb5effff66ab13ffdbfffddff9e55e3e055fa957fc4be3fc0f05ffcfffffffffffffff9212aab990240aaff50ffffd55ecfffffd466ffffffffffffffffffffffffffffffffffb400fff640100ffd955444ff9e5515ef0a007febf9012aab990000aa
  | 1, 12 => 0x1c1aaa056a800b41c03f06a003001c1faa056a803b41003f09a0000024a5cce67339be39b332ddcb8acc4bbdf02fbc3f324afc3cfff3f3f024a5dceef73fbe39b332dddbdafc00000000000000000000005c9c55e38055fa943e04be3d40e05ffcf5fe10ffffc0140fffd55466ffff55
  | 1, 13 => 0xff9cfffffc3e2ffffd7ceefffff5ff5affffffdec9212aab000240aab4630fd043c1ddb503c3110c0c0fdb9cff7fbc3e2fdefd7ceefffff51cbfaa056aa13b41c03f9fa00300e34055fa955ec4b43fc0005edcff000f00002a803000002b09000000ebf0f5ff957fc6feffd4f6ffffff
  | 1, 14 => 0x6eb5fceff33db82122229902408824210080400114b50140110c0c05e3e055fa957fc4be3fc0f05ffcfffe10ffffc0140fffd55466ffff55fffffffffffffdb53feb995edcffe3e055fa957fc4be3fc0f05ffcfffe13ffffc2941fffd55767ffff5501ef00003febf0002aab990000aa
  | 1, 15 => 0x9d5fff557fcaffd5ffff0ffc9ffffe10ffffc0140dbf1540605ffc55fe10ffffc0140ff5155400fedc55fe10ffd540000fffd55466fdbf55fffffff77ffbffffffffffffbfffe3e055fa957fc4beffc0f65fffffe3e555fa957ff4be3fc0f95ffcff1dffaa057febfb41eabf9fa003aa
  | 2, 0 => 0x91efff503febf9002aab990000aa1c1faa056a803b4bc03f6fa12300fffffffffffff9212aab990240aaf34afffabfdecffe3fff60fffcfffe10ffffc0140fffd55466ffff550000000000000000000000000000e3c055fa957ec4be3fc0e05ffcff24a5cce67339befff776ffebabcc
  | 2, 1 => 0x6eb500afc035302bc000ff036300fffffffffffffff53fff99fedcff24a5ddfef33dbe39b332dddfdedd2421008040011021000011000000181eaa052a802b40c03f0ea00300fffffffffffff9212aab990240aa4a10000980040000000000004000fffffaaffebf39212aab990240a0
  | 2, 2 => 0xa5000000213000000099000000ffffaa856aa13fffffffffa12300e3ef55fabffff4be3febf95ffcff4a100009800406ded55466fdff554b9cf02fbc3e224afc3ceef3f3f01c10aa0540000b41c01406a00300fe31ffffc0151fffd55477ffff55fe10ffffc0140fffd55466ffff55
  | 2, 3 => 0x914aff503fcacfd43fff00fc9cff00a5000000213000000099000000eb9cf5ffbc3e26fefd7ceefffff524a5cce67339befdb776ddff9edde3e055fa957fc4be3fc0f05ffcfffffffffffffffffdbfffddffdeff24a5ddfef77ffe39b332dddfdeff34afeee67bb9bf79b33fddeb8acc
  | 2, 4 => 0x24a5cce67339bebdb372ddcf8ecdea10f5ff801406fed55466ffff556eb5a88562213e7bf736ffa123000c15000540003001c0000f000300c340557a955ec49e3fc0605ffcff24a5ddfef77ff8212222990240aa914aff503fcacfdeffff66fdbfff00000000000006d4155400fc9c55
  | 2, 5 => 0xffffaa856aa13fffffffffa123001c1faa056a803b41c03f0fa0030001ce00003feae0002aab880000aae3e055d0156bc4be3fc0f05dbcff24a5cce6777bfe39b332ddcb8aeeb5effff67ffbfffdbfffdda302aa24a5ddfef77ffe39b332ddcbcaee5a1a220988840142400d22206100
  | 2, 6 => 0xfe10ffffc0140fffd55466ffff55eff555ffd57ff4bfffc0ff5ffffffffffffffffff9212aab990240aafffffffffffffffffffffffffffffe10ffffc0140fffd55466ffff55100aaa002a800b40003f00a00000fffffffffffff9212aab990240aa914aff503fcacfd4ffff06fc9fff
  | 2, 7 => 0xb4630fd043c1ddb503c31100000a0000000000000240c01406a003004a10f02f8014024ad41466f3f350f200fffa80140ffe155460fffc55fffffffffffff9212aab990240aa01ef00003febf6defffffffdbfff6eb500afc035302bc000ff0363004b9cf02fbd7ee24afc3ceef3f3fa
  | 2, 8 => 0xdbdeff553feaefdeffffeefdbffff3eafffabfffcff43fff90fedcffe3e055fa957fc4be3fc0f05ffcff000005500140c0000000000c0c0f4b9cf02fbc3e26defd7ceefffff5000000000000024ad41466f1b35024a5cce67339be39b332dddf9edde3e055fa957fc4be3fc0f05ffcff
  | 2, 9 => 0xb4a5fff67339b921222299020088d3caff7abffecfde3fffe0fffcffffffaa856aa13fffffffffad2f05f7effffeffffffffbffffdfffeff01ef00003febf0002aab990000aafffffffffffff9212aab990240aa24a5cce67339be79f336dfeb8bcc0000002a80140000000000024000
  | 2, 10 => 0xb4630fd043c1ddb503c3110c0c0fb5effaa67ebb3ffdbfffddf392f00000002a80140000000000024000e3e055fa957fc4be3fc0f05ffcff914aff503fcacfd43fff00fc9cffb5effff67ffbfffdbfffddff9eff00000000000006ded55466fdbf554b9cf02fbc3e224afc3ceef3f3f0
  | 2, 11 => 0xffffaa856aa13ffffffffffdbf5500000000000006ded55466a123004b9cf57fbd7ee24afc3ceeffffff00000000154ac0000000000000aa24a5cceef33dbe39b332ddcbcaccfffffffffffffb61eabf9fa243aa1c1faa056a803901002b09000000b4e7cff673f9ffbdb3f3ddcf8ecf
  | 2, 12 => 0xfffffffffffffb6bfebfffa363aafbfeffffbfffeffefffffefffffffe10ffffc0140b6bd41466f3f350fffffaafeab53ffffffffff3f3504bfff02fbebf324afebffff3f3f06eb500afc035302b0000f903600001ef00003febf0002aab990000aac3c0557a957ec4943fc0805edcff
  | 2, 13 => 0xff9cfffffc3e2b6bfc3ceef3f3f0fffffffffffff92b3eabf953f0faffffffd56aa13ffffffffffdbf55fffffaaffebf3b6bfebffff3f3f0e3e050aa943f04be3fc0f053f0f0ffffffffeab539212aab99024000ffdefffffffeefffffffeeffffffebfcf5ffbd7fe4be3fe8f85ffcff
  | 2, 14 => 0xff5affffea940fffffff66ffff55ff9cfffffc3e29212828880240a0e3e055fa957fc02a3e80f053f0fa0000557a801400000000005edc55f3eafffabfffcffe3ffff0fffcfffffffaaffebf3fffffffffa363a0ffffffffeab53fffffffffa36300ff9cfaaffc3e2ffffd7ceef3f3f0
  | 2, 15 => 0xffffffffffffffffffffffffffffff9cfffffc3e2ffffd7ceefffff5f3e0fffa957fcffe3fd4f0fffcffffffffffffffffffffffffa363aaffffffffffffffffffffffffffffffffffffffffffffffffffffffffe3e055fa957fc4be3fc0f00360aa6eb500afc0353021000099024000
  | 3, 0 => 0xfffffffffebf3ffffffffffffff5ebfcf0afbc3f26fefffcfef3f3f0ff5affffffdecff53fff00fedcff6eb500854021302bc000ff012300fe10faafc0140fffd55466f3f350ffffffd57febf9212aab990000aafffffffffffffff53fff99a240aaffffffffffffffffffffffffffff
  | 3, 1 => 0xfe10ffffc0140fffd55466a36300b4630a8042811db503c311000000e3e055fa803504be3fc0f05ffc55ffffffd57febffffffffffa123aafffcfffffd7feffffffcfeffffff6e1000afc014002bc000660363000000557a955ec0000000000240aafff0ffffc0350fffffd4f6ffff55
  | 3, 2 => 0xffffffffffffffffffffffffffffff90ffffd43e0ffffd54e6fffff5fffffa857eab3ffffffffff1b3f0dbdeff7fbffeefd43fff88fedcffffffffffffffffffffffffffffffe3e8f5fabd7fc6fe3ffcf0fffcffb4630fd043c1d92102831100000afffffffffffffb6bfebffff3f3fa
  | 3, 3 => 0xa06005d00141c4b403c0100c0c0ff3eafffabfffcdbe3febf05ffcffff9cffffe8342ffffd7ceeffff55fffffffffffffb613ebf99f2d0fafffaffffffffcffffffff6ffffffebfcf5ffbd7fe26afebcfef3f3fa0000557a955ec0000000005edcffffffffffffffffffffffffffffff
  | 3, 4 => 0xffffffffffffffff3ffff9fffcfffffffffffffffdbf3febf90360aaffffffffffffffffffffffffffff00005550154ac0000000005c9cffff18fffffc1e0ffffd7c66fffff5fffffffffffffffffffffffffffff3eaffd03febcffe3ffff0fdbcffff5affd57fcacfffffff66fdbfff
  | 3, 5 => 0xfffffaaffebf3ffffffffff3f3f0fff0ffffd57fcdbf3fc0f05ffcfffff0ffffd57fc9212a80900240aadbdefa2fbebe2fdeffffeef3f3f04a94002f8034200ac000ee036300ffffffffffffffffffffffffffff0000502a941e000000000052d0f0ebfcf5ffbd7fe0202aa8980240aa
  | 3, 6 => 0xfffffffffffffffffffffff3f3faffffffffffffffffffffffffffff90420f5003c0cd9403c3000c0c0fffffffffffffffffffffffffffffe20055fa80140020000000024000
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 112 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 112 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 437 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 437 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 437 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 437 then wireAt i else 0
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
  | 6 => 27
  | 7 => 621
  | 8 => 508
  | 9 => 17
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0xecbaceb4e4ee959cd90ad2d3d7d236f0cfa2f989bae254c6b7fad997b4aa0158ae205209a9f35832a86d1129a7c33024a5940d64a3e9f109a0fa057797ba1f2e82c3d7f778774a4c77794a0776737ed1766e759f6fb262c85a8967dd52c2809e245a0c180fe3044c08d60636
  | 7, 0 => 0x1abab8251a7d1fc819f69888190d62d618fcba901874ded0181c0ca317bf34b4175808f01749637517115e6916658c1a166030cc160187df15e7beba152e3375146ac20b1455064213f7d32513db80c4137d159a13525e14124f981e12344f2212210860120d0f3e11ed677b1184775f1164664f0fd0eae90efe9d130eb85e880e9bbe830c7697f70c51f0e90bb963950b20270b0a91bd830a57795008ff05a5087bc6d5085d631f079798d606da9beb06c3818c06931115067b72fa062261d505d5d5b5056c0a580536ccb804bc783904b784ae039d8bc802fecccd02af43b60285c8da01f65bcb01c0a2e7010c7b6f00ddacaa00d8554d00b040de009cca1d
  | 7, 1 => 0x370cfcf83652973f35d2ac59352a871634fd8f9434ee810e343e2e1c342ef2dd341521d8327d376f32607e9c31e788883171993f3151dea330fdb59830be633530b1fb2c30166e862e51cea52e2d98992d9ef2452d8fa4172d36a8552c680b9e2bc41b672ba14e5f2a97ccdf29ebb72429d8b8d12931c02928e9e73f2899f5ac28727a44283e1289278b7ca52780561126cf67d325fbf88525c8bcd825b8ea7e24510b1c23d66c0123aa150623a126b0238c1e2821aef5ac216f511920e55250208cfc252086e9f0200418631ff036351df2033f1dd37b561d29b4671caf01861cadccc41c9b82401c71e4881c6a61181c1b4f211c0f84c21bbca6341ad7126d
  | 7, 2 => 0x54d16d1a54a85da15476faa35442c47553f4d42853e2c52952f5349d52b0354c529eb8125258715f517586c7516870d550c727dd508cb8124eec50ff4deb8f024d5727714cdeec904c9c8db04c76b6584bc22b444b4b224f4afbefe14ad4bf8d4acb698b49839efb495d7fa1471f10cd459003fa45553f88449786b1446036eb443ebf024405252044046dfa43c3903843c02be14361a93f4345d1d142eea78f42281bed407c88213fd82b493fd7371e3f61959f3f4384b93e2525023e2400eb3d7fd1de3c01a6cb3b8dcaae3b56b80b3ac8ab9f3a7ddcbe3a6dfa2b39fd135939cae2fd399a680e398866643976a0a93927368d37e6fc04377d3bda3734ec33
  | 7, 3 => 0x6b0f69a26af397156ac05b686a40c5b769fc764668c920746889e0736810f87c67ba188f67886c836770f194672ca392668d86cd6689ded7667c5d7c6602c52a64e7d4c5649c16a863e67dd563e0daa363d7187c632f3cb562e9a1cf62d1bbfe62ccf2c4629bae85610723526105ed1760f5c7d660ceb1985fd6473d5fc444005f4ccf1d5ef28c9d5e7eeda35e0501665e0098b85ddd122b5dd98a345d8b50955d81b6995d448e255d2738d75d2251fb5c8581a55c7829765c4423e25c19f3645b56835f5aa9b1995a5d21cb5a3f1ea55a25d20559fde2ca5991b0c8585f81d55821f3d657e3f66c57896fd057105f8755cf124055be50ef55a56d07555b6abc
  | 7, 4 => 0x8611d76784dc097184677fe9842f58ea842ce84783e6ada883bdb7d783b3d109836a57f8831cc3928285c69181a401858141899c812d36fe7ff077797f34ac6f7f16c98d7de4305f7d4e079d7cf9946c7caee35a7c8e66227c35fc257c049b887bf5e21c7b87862a7b2246947aa4048c7a33cbf279fe75a079f6d08479a807f8796ca7a078af36c17897571878273e62780e3b13771e8ecc768628ac764ed88176497d3375a999bc7567283f7522dad3746f14e673a2ad4572b66a1272378e61722e46e5721a85c371bb686171b92228715faa2e70f2bb8470f0696570833a4e6f61bd9c6f4ed3d16ed9ebf36e295eb96de78ef06d25bd346c8448876bfb4b7e
  | 7, 5 => 0xa3120dc9a2d4b0bba2d128c4a1bba7cca17419bfa13bc2729f473ef19f2cd1209f22ad409f17ee399ef5815a9ee8402f9d94ea5e9d693aad9d4c36309d1eedb49d1992669d16f8909b8fb2109ab5ef7f9a5746929a53094c9a3a2cdd99d39a8b999ffc319971b2cb993fbe53993a630598d1cf5498cd0570979656a2955aa24e95567c7d9555e7ed94b0783d9487dfc693f278389254013c919a97cf91942c409110daea90a7af9c9066cae3901edd428faa386b8f9cdb348f7a01798f212ce38e1bccad8de891008d6b0b468d4c72af8d31ab898cd699228c5bedf68b6ada168afb01f28a6c67b389a81592896d434e88100a5d880948ff8698f6258645f255
  | 7, 6 => 0xbae4bf4cbabe8c3aba389469ba286b0cba28122bb98de3f4b966b376b9012b50b8f1c043b89f86c5b89c9b0fb89a4bd5b8326cf4b7ae08a2b7abe818b78e6097b777c4cfb7599c14b739b4d9b72f2cf1b6223002b5a4d64fb4bc61d8b44b4698b3dc40a1b3a760c3b398956eb34acaf8b2e488ceb2df2d80b2b73e45b28eac9cb1935d20b17be717b14d27d4b0062f0caf67e2a1aef18a41ae5f719fae42d19aadc0bf04ad3bdcdaacc838f7ac65e7a8abd93535ab88b128aafa63baa9cf8fa6a9cc75e1a993b538a964a337a9430d46a84c7657a7149313a6d67604a6988a60a67bea5ba644f92aa5b7b460a4e4364da4dddfcfa4cde5cda49e2640a48eb513
  | 7, 7 => 0xd6076318d582a74bd5411c2fd4f9c91cd4a41cafd3b1d570d3984e2ad1f036bad1ebd38cd168923cd0e8f49ccfb91ec9cf5d67b2ce85770ace7418f4cdb5eb8acd955fcccd3d5fe9ccbbead0cc493475cbc5e90bca82e4d1ca0578e5c9e5c2adc992ca3bc96865f5c87f4718c861f688c7f61b65c7a849aac77d6521c639282cc61e73d1c5fce653c5f95e5cc57678aac5321e52c463f80ac45d82b5c43ee5bfc439c78cc3b5201bc313fc70c25696b2c21db6f2c1cbe2fcc18604b2c1816788c1275bc5c11c134cc041c7fec03691f8bff9f808bdde2517bdc054e3bda6d551bd7b3ee4bd67066dbd482c64bd0f724abcc831c9bc62989dbbc864ccbbacd4a2
  | 7, 8 => 0xeba62559eb9028f0eb7388ebeb693e5beb5b6847eab87239eaa59ab9ea993233ea5ac554e973ebefe9615dc4e95de944e8a753b5e804970ae7e1bd1ee772088ce6e25abfe6d02b6de6cc7cd7e668c321e5fdd998e5eb0704e52a800ee4ae3a4ae453c108e3d1af63e3a2571ce293de15e243d4c0e2269ec9e20e9720e0f8803fe0cf0ae9e05786c3dfc005fcdedfcd84de13fccdddf1c139dde76f7bdd1950dedc8ee90edc77b289dc48edbadc1e7956dc185a64dc16dd87dbdf2e83dbc2816ddb89aee9db640746db57c61adb126aabda9b2f8cda706628da576289da4d867dd7eff94dd7b78622d7b762f6d74b9fccd739dc77d723b091d6ecf6dfd670a0d3
  | 7, 9 => 0xffdf9f6affa51c9eff6babe3ff68985bff5e4a71ff0ccf6afed01455fe6a0aaffe2600bafdc961f4fd75bc15fcef2995fc09642efb48ea22fb28c0b0fa73d564f9ca571bf9bce6f2f906bdb1f85763bff84ea920f7c7322ff7b43823f7aedcd5f72cb833f6be1b59f6b5523af65f197bf64e45d9f5aa601df54c801ef53ae9b1f47b7231f3e928d1f23d4da3f1f919cef0efa983f06e3af4eec41471ee9f484bee5c41c7ee587d50ed8598dfecd6a87fec48cf8f
  | 8, 0 => 0x194af0fa18f6971718d249fc17d0b1b81795e897165c0719143b447a13f182571398ef5013172ba7127e08431212504611f56dd811aa665d1133706110fb98ac0fd78a7a0fccaf800f3fa5900f3ad1d20f0eb80d0ebc67fb0dd52f760dcb36fc0d82bce40ce9471e0c96cc030c773f860c0d30c80adca4e30abeb7b10ab35a530a7b81a90a7084620a6e173a0a4627ff0a39349c0a332f510a2c156509362f25090539cd089092cb0833f081074f616d06f85203069910f8068a0226053879fc04d9263804c06354048b09aa030b9f2e02b2e7c002aad2c5029f3d0302364b0c0207384501dbcf08012c952501203cb500e490f200e34df100ddf2a30028e6e6
  | 8, 1 => 0x375cae6737599ab236b8da2f3674907335a63ddb357b370535758c3a353ad8eb351f28e73517af4534f24128340a2dc333fa8a6f321af59831cd2cc231a908833157935130290db42efd20052efb36e42ee480802d964cd22d616a342c76797b2c15bd4a2b7606152b6edaf12adb030f2a709c152a4383fa2a03bd0c29c1469029bd37e2298a64c9292cd5a028f77bf6287751382770017727335ae826e82b01264ef7d72629e4ba25c7729b254a64ef24ebbc022406283b23c8f7f123511c7e2337f35b22e9472922cbe4a5224ab55920e76f151f6c42e51f598dcd1f233dd11f1de2f31cb620801c4f9d401bfa5e071b7a5e6c1afe2ed51aea0a4d1ab270b8
  | 8, 2 => 0x583fe4dd5709eed657071c385628883b55802c5955432b3054acda40547a381d53af9a6d52d9dbb35259d3f6520cb6185146eedb4fb656414f3dc68f4f23b3f54ddd2f934d654bd94c197ce34beff0934b8bd0864b68370a4a46c813498803884982a83a493fdda948729a8747e83f4847aa86504732c7a1465f8381460f732745c4a49d4518904744bce07c43007ac4429c681a4273a13c41a5e6104127055141063c87404f1c0b403c12c63ff68f7c3f96d4a93f22939f3ef803273e26646d3d79f0be3d4653de3d421e443cecc7523ceb48163c82caf53c1a0eb13bef7fd43b833cf43b6203c23ac240543a93fdb639b5888338e13390378e462f37839df3
  | 8, 3 => 0x74b531aa7433b9e774202eff73f2d57472de8bd97265fc27724be98d71df6540716e180b6ffb47d66ff842d26fdeeb236f18262b6efb5b9c6def1a866d9071996ce1db266caaddd26c3fb0cc6c2af9786c21c35c6be756ea6bdfc9916ad2bbe86a9ca6ba696c7d4d687be4eb67c383356718f764670c27f9668492776673a3f3661c891c65a9e554659bd6d4658d4dec657e3cb164fe0ced64551b2863e0daa3632cf89861ef8f4561ea5a3f61cbcfb8619d587e611f4c95610435b360e283725ffebdc45faa0f485f0070025ec4e5225e6fdd7c5dfdfb1f5d9313835cd9d4965c99a7b05c0969285b642e405ad63cb15ab1743c5aa50f2359e10fc758d9d417
  | 8, 4 => 0x9117501e90bdf752904481bd8fd5b8278f532f108f07ff298ed83cbc8dbb17a38d8d8c8c8d7050208d6196138cac0e998ca08ee28c564a1f8b44b64e8af104c38aebb8cd8abc432d891d8b738916220788e0c85d887d9a7e87d44ae6878f7c00878bfb7785618e778533b156848e7339847d64f584515c6283f51b8583a7510f82d244e08245fc6c813494a080bf2f29805cdfa18059a252800163fe7fd0a08c7f4e6f717f3218677e22d36f7e1902957d7af2fe7cd1c3137c5139427c493b477bf5a68f7b0410d47a73dcc57a72d5957a32246e79eed83c79eac4a478bbf1df78684b4e77e7dc9d775fe21d7703944876ce8273769239d875a3384475835276
  | 8, 5 => 0xbac7e909ba5dd02cba193071b917cd8fb91526ddb8d96746b87c35b6b873dd03b5f3d32ab3a73663b359fd8cb270e6dfb1c7f7b8b1835a13b1209a82afe6373aafb0dd90afa9f389af18598aaec60e88ade478c5ac905a35ac0707d9ac03c689abd1ae2fab8343f3aa8f5ebaa85be6eea854886da8249728a7b6a8d1a7451c10a7325707a6c36e48a641cd3da54897d8a4c972f6a445f1fca390573ea381d7eaa2bcd0bba250b03a9f796eda9f7083209ea809f79d9b0b2d9d88b8ae9d74f3089d1eedb49c2db8489a6fb15598a02c33976cea5a971b0b0c95f6170295cf9faa95a5e4029575775e94964da3946101d893ed392e92e93b1e92239134916cbbed
  | 8, 6 => 0xdfdc66f4dfb9ecf3dd4e61d9dc400327da67937eda3e4308d9ce1a0cd8a178c2d85ec19bd702bf77d6069045d5785759d4029aa7d3803890d3261dd9d2cc32a8d220727dd12c9509cfe18f39cf2bfc21cf1e1ca8cee4c0d7ce88a557cdfdc547cdd866edcd8669b3cd75390ecd087d4bccf611f9cb4cccc0cb0bf4d2cad798a1caada87dc9eba3e0c9d63b18c7b2b977c74fc98cc6961c3bc665ab70c5abd254c57678aac541960cc401c7bcc35c2706c31a71ffc28895cfc23db30dc1c961a3c1a17268c0847af0bf932072bee9bc69beaa9bedbe46a967be3cff8dbda79e73bca76cc7bc493651bbec2fc5bbe65413bb73ec4ebb57e24fbb3c7291bb314856
  | 8, 7 => 0xff59cf87ff4ee851ff42f187fe02d276fdf36a02fd7c02acfc1715cdfb7f6cb6fa8ae9a3fa551912fa15893bf9cf5244f9305a69f889789af8213c27f7e6f7f4f6ba45b7f6b1a46cf65a6128f4ea3e47f4d53b27f4a87c20f3e99500f3481209f2d2750bf1c13b9ff16dda4df110d2ecf1009c85f0fd7c3cf0c94cbff09d6ea6f02010b5ed407379ed235708ec49cb77ec02065ceb937f53eada512ae9ece1f0e9c11186e9b49d18e98d012ee955a311e90c618ae857eb01e7b46f4be7484ecae6c9add1e6b6c017e646e807e642a797e5b9d19ce4f1973be39c45fae2b31bb3e1daa23be1b418c1e052c65fe02ff8c6
  | 9, 0 => 0xd292fa8ecbc2a3a1c439c78cbe137c31b2f317faa31aba40a11191f49222e7707b9511f56aa6156163e0daa35c4f4d0e5c19f364586cdc5d3dd5d1c115d5932113753dcd
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x2306a90000115450800000002c2000003812200000aa2a10000119018800006c92840000601152000000c091000010d430800008682440000354d4200002324210000109048800000b01440000610c9200000b28a1000000a45080000828144000000000001000048a1000000000000e32420a86000000000000000000000127055150c0108ca10a601c8354c03006e3024218000000310407886a980601c425494300
  | 1 => 0x2c8a900000d5018800000002420000068c0200001800310000019038800004a81c4000060484200001302a9000005940080000c620a40000600c52000012a03100001883548000060014400004540a200001826010000188414800008a80440000600d5200002020710000006038800000a82440000059142000002c8290000000028400000a8284000021484200000140910000101018800000b0044000036002200
  | 2 => 0x20a0710000041100800006a824400000080e2000000c8a1000010501880000c021a40000300122000030064900000c8300800000100c400006500a2000012a4a10000118028800004a82440000354c02000001407100001942048000003014400000080a200001b04090000194414800006c08240000154c0200001aa0710000180414800008082440000001081000032a0710000195300800000b180400003000e200
  | 3 => 0x21a0510000119150800008481440000434022000021201100000c53108000082824400004540e2000002a6010000002048800000b0aa40000454062000002c0710000101400800000c92840000000c01000002c0310000081200800008c02a40000434c020000192641000011903880000849804000041504200001886010000000250400002a8144000042508200003084a9000000e450800002a80440000610d5200
  | 4 => 0x1082a1000010d03880000ca80c400000589520000212071000010d018800008480c400003540a2000023260100000c0450800006a80440000154122000020a601000001640480000ca10a400002540a2000012a0110000101028800002a81c4000040402200000aa0310000016054800004a98040000650c92000002c8690000016424800000a814400000540220000202601000011504880000c21024000005812200
  | 5 => 0x4088000000050400000020a200000008010000000200800000032440000001a820000000c1100000006208000000054400000012a200000011410000000848800000045440000002002000000085100000002a8800000032040000001aa200000000210000000808800000003840000002082000000006100000008608000105008800000a81c40000454c0200003220b10000000210400000b1aa4000005406200
  | 6 => 0x2a08000000434400000008220000000c5100
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 41 (i % 32)
def CV : Nat → Nat → Nat
  | 6, 0 => 0x10001040603090402020801070704030605020202040203020100
  | 7, 0 => 0x180a170a08161514070c0a071312110c02100f080e0a020d0a0c0c07080b0a0a
  | 7, 1 => 0x29280c110c2726251807242317220c210c200a1f1e1d0c08081c0a1b0c081a19
  | 7, 2 => 0x33081f0c0825320c0c0a0c0a1e073108300c072f2e080c142d0a070c1c2c2b2a
  | 7, 3 => 0x403f3e070c3d080a0a3c0a0a0c3b0a1c3a0a0839380c3736350a0a130a160234
  | 7, 4 => 0x20c4b0c0a4a0c07080c0c141e1c490a084847460a0a45443508170743422041
  | 7, 5 => 0x7560c55080c540c530c524a380a350c2c515008344f4e260a13460a4d07314c
  | 7, 6 => 0x626146110c4f600a0c5f080a1b4a5e08070a415d215c5b0c4d075a3259583c57
  | 7, 7 => 0x6d25326c236b083d6a4c0a4b084a69682f670a0807662e65080c2c640a0c6308
  | 7, 8 => 0xc76750a0c0753313b3a740c597372713707070a36702e0c0c0f07166f0a6e0a
  | 7, 9 => 0x2e0c0c2c720a630c64493a077a110a0a0a50210c1d230a40790c7877070c0a0c
  | 7, 10 => 0x37810c363c801d507f580a0a080a0a6025327e7d7c0a0a0c0808087b2f070c07
  | 7, 11 => 0x864f6007855e0c400a0c5c08840810264d0f6d5883570882563b4c553a0a5307
  | 7, 12 => 0x76e080202240c0a6b0c89070288680c6d671b0a0a70871918490c0c07630a02
  | 7, 13 => 0x7530a50080859680c083d730c728b0c23088a710a0c500a07087608116f2a0a
  | 7, 14 => 0x74f601d075e0207080c07075c1323088e0a4d080c580276578d8c0856550708
  | 7, 15 => 0x6f070a086e91900a07176b8f201e0a0a0c80673d07080a310c0c0c64630c3a7a
  | 7, 16 => 0x76370707970c969559310a08940c937308080c080c0c71810a0a14800c1c9207
  | 7, 17 => 0x9e19180a080a3a9d070a7a9c38089b0a080835070a9a0c230a08341f10990f98
  | 7, 18 => 0x808800ca4a307a2074f2a0aa10746a00a0a0a9f24414d080c6d0c1b0c3c4c1f
  | 7, 19 => 0x1d08084c084ba64a0a0c8108a5
  | 8, 0 => 0xaa701daaacb1b007070a0aacafaa26080aa8a8aeadacab0a07aaa9070808a8a7
  | 8, 1 => 0xcb6aa260a0707acb2a8b5b40a260a0cab0a0a08aa0a08aca8a8b31d0ab2ae3d
  | 8, 2 => 0xbb083d3d0a1db6a20a26ab3d08a80ca70a26baac073d260c07a21db9acb808b7
  | 8, 3 => 0x8beb108b52608081d3d071dadaa08700c0c0ab3bd1dacbc0aba0cad3db666aa
  | 8, 4 => 0xc008080c7044070a08aa700ca9b908b8080a260abd0c0c1d0abfbfa808bb0a3d
  | 8, 5 => 0x3db4ac0cc2aa0c26aa0c07bdaaaeaab0080cc1afa80a0c08a80a3d0cad0abeaf
  | 8, 6 => 0xc0c44ac0c080a08ac0c0ac307aa0a0807b73dc2700c0807a7bba8070c0cb10c
  | 8, 7 => 0xaa8c2b3aeaab070bc073d08af663d080ca8aab6440aa2ad702608bab426a808
  | 8, 8 => 0xb70c0caa07bf083d071dc10c0a1dbe0c07a80c26b4aab307070a0cbd0c0ab508
  | 8, 9 => 0x3dac1d07b6a20a0aac07080c0708bc3dbac0c070701d0cb20a0c70a908080a0c
  | 8, 10 => 0x1dc3c30ca80a0abfb270be3d0a260a07260a0c3d70b30c080a26bc0c0a086626
  | 8, 11 => 0xcacafc20c0a0a07a8070c070707082626a20808c0a8ac26ac0c07701daca907
  | 8, 12 => 0x1dc30a0a0708071d1dacaab8c10a0a1daa0a0a7008a826ab07070ca80c0a0ca7
  | 8, 13 => 0xc700ac207a808080ab9b80c1d0a660a070a7026ab070c0770b51dac08acb408
  | 8, 14 => 0x70b7ac1d3d0aaa3daa0a70bda80c0cb02607b2700707a8c1261d0c3dac0c3d0c
  | 8, 15 => 0x700a0cb90a44071d0a0c0c0a0c70073d0c260caa0826bb0aacb1b508
  | 9, 0 => 0x808080808080808080808080808080808
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 11 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_126 roots_126 9 s ws hint
  | 1 => checkCutEntry dom_119 roots_119 7 s ws hint
  | 2 => checkCutEntry dom_94 roots_94 6 s ws hint
  | 3 => checkCutEntry dom_125 roots_125 7 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_126 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_119 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_94 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_125 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_127 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_127 goalM u ys) : RunD dom_127 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_127 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
private theorem z6_80 : ∀ i, 80 ≤ i → i < 83 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 3 80 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 83 → Z 6 i = true := (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split z6_48 (range_split z6_64 z6_80)))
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
private theorem z7_768 : ∀ i, 768 ≤ i → i < 777 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 9 768 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 777 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split z7_0 (range_split z7_16 z7_32)) (range_split z7_48 (range_split z7_64 z7_80))) (range_split (range_split z7_96 (range_split z7_112 z7_128)) (range_split z7_144 (range_split z7_160 z7_176)))) (range_split (range_split (range_split z7_192 (range_split z7_208 z7_224)) (range_split z7_240 (range_split z7_256 z7_272))) (range_split (range_split z7_288 (range_split z7_304 z7_320)) (range_split z7_336 (range_split z7_352 z7_368))))) (range_split (range_split (range_split (range_split z7_384 (range_split z7_400 z7_416)) (range_split z7_432 (range_split z7_448 z7_464))) (range_split (range_split z7_480 (range_split z7_496 z7_512)) (range_split z7_528 (range_split z7_544 z7_560)))) (range_split (range_split (range_split z7_576 (range_split z7_592 z7_608)) (range_split z7_624 (range_split z7_640 z7_656))) (range_split (range_split z7_672 (range_split z7_688 z7_704)) (range_split (range_split z7_720 z7_736) (range_split z7_752 z7_768))))))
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
private theorem z8_608 : ∀ i, 608 ≤ i → i < 616 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 8 608 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 616 → Z 8 i = true := (range_split (range_split (range_split (range_split (range_split z8_0 z8_16) (range_split z8_32 z8_48)) (range_split (range_split z8_64 z8_80) (range_split z8_96 (range_split z8_112 z8_128)))) (range_split (range_split (range_split z8_144 z8_160) (range_split z8_176 (range_split z8_192 z8_208))) (range_split (range_split z8_224 z8_240) (range_split z8_256 (range_split z8_272 z8_288))))) (range_split (range_split (range_split (range_split z8_304 z8_320) (range_split z8_336 (range_split z8_352 z8_368))) (range_split (range_split z8_384 z8_400) (range_split z8_416 (range_split z8_432 z8_448)))) (range_split (range_split (range_split z8_464 z8_480) (range_split z8_496 (range_split z8_512 z8_528))) (range_split (range_split z8_544 z8_560) (range_split z8_576 (range_split z8_592 z8_608))))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 32 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_32 : ∀ i, 32 ≤ i → i < 44 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 12 32 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 44 → Z 9 i = true := (range_split z9_0 (range_split z9_16 z9_32))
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

def target (x : Fin 7 → Bool) : Bool := (340194091135231044667617204556567412736 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [3, 2]⟩, ⟨.or, [0, 3]⟩, ⟨.or, [7, 1]⟩, ⟨.and, [6, 2]⟩, ⟨.and, [6, 8]⟩, ⟨.and, [4, 9]⟩, ⟨.or, [7, 5]⟩, ⟨.or, [12, 11]⟩, ⟨.and, [12, 10]⟩, ⟨.or, [15, 13]⟩, ⟨.and, [16, 14]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_101981__k11_aux

theorem PEqualNP.Outside.V_meta_101981__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340194091135231044667617204556567412736 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340194091135231044667617204556567412736 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_101981__k11_aux.upper, PEqualNP.Outside.V_meta_101981__k11_aux.lower⟩
