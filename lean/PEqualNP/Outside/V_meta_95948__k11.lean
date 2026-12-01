import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_95948__k11_aux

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

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0x757077737777777075707773777777707570777377777770757077737777777
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_95 : Nat := 0xffffffff00000000ffffffff
def goal_95 : Nat := 0x555777705557777377777773777777705557777055577773777777737777777
def roots_95 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_125 : Nat := 0x33333333333333333333333333333333
def goal_125 : Nat := 0x5550fff0555ffff0f5f0fffffffffff05550fff0555ffff0f5f0fffffffffff
def roots_125 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0x555077705557777075707773777777705550777055577770757077737777777
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_63
def pairsG : List (Nat × Nat) := [(3, 1), (3, 2), (7, 5), (7, 6), (11, 9), (11, 10), (44, 12), (15, 13), (45, 13), (15, 14), (30, 14), (46, 14), (19, 17), (19, 18), (23, 21), (53, 21), (23, 22), (30, 22), (27, 25), (27, 26), (30, 26), (30, 28), (60, 28), (31, 29), (61, 29), (35, 33), (35, 34), (44, 36), (39, 37), (45, 37), (53, 37), (39, 38), (46, 38), (44, 40), (43, 41), (45, 41), (43, 42), (46, 42), (51, 49), (53, 49), (51, 50), (53, 52), (60, 52), (55, 54), (62, 54), (60, 56), (59, 57), (61, 57), (59, 58), (62, 58)]
def r1sG : List Nat := [3, 3, 7, 7, 11, 11, 44, 15, 45, 15, 30, 46, 19, 19, 23, 53, 23, 30, 27, 27, 30, 30, 60, 31, 61, 35, 35, 44, 39, 45, 53, 39, 46, 44, 43, 45, 43, 46, 51, 53, 51, 53, 60, 55, 62, 60, 59, 61, 59, 62]
def r2sG : List Nat := [1, 2, 5, 6, 9, 10, 12, 13, 13, 14, 14, 14, 17, 18, 21, 21, 22, 22, 25, 26, 26, 28, 28, 29, 29, 33, 34, 36, 37, 37, 37, 38, 38, 40, 41, 41, 42, 42, 49, 49, 50, 52, 52, 54, 54, 56, 57, 57, 58, 58]
def mpG : Nat := 0x3ffffffffffff
def pool6G : List Nat := [34218524606721]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 5 => 2
  | 6 => 7
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xdebae01f62a022c9
  | 6, 0 => 0xee12c54dd43a869fb03b1c5f69904ec93e51fe3b29b5cb380b486ca2
  | 7, 0 => 0x69904ec9
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f0f0f0f0f0f0f0ffff0000ffff0000f0f0f0f000000000ffffffff00000000f0f00000f0f00000f000f000f000f000ccccccccccccccccaaaaaaaaaaaaaaaa
  | 0, 1 => 0xffffffff0f0f0f0f0f0f0f0f0000ffff0000ffff5555555555555555ff00ff00ff00ff00
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x652105432105
  | 6, 0, 0 => 0x68710c646810b648710a64687106468719648731064672106
  | 7, 0, 0 => 0x4687106
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 24
  | 6 => 28
  | 7 => 28
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 64 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xafaafe7cf3f33ffc041fff400afaafe5022503ffffff408940afa0107cf1002b42b29f20fc0d65d65afdfafdcbdcf78df3bf
  | 0, 1 => 0xbf76bf505501830c0cc003fbe000bff8d08c21c83103f43f29fe0ff0
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x7807e78f3f33ffc001fff00007807e0000003fffffe00000007800078f0000000001e00fc0c64c6106cb8a8c0cc7384d195
  | 0, 1 => 0x1fffffff87f81870c0cc003ffe000fffcfcce31ecb9abe03e01fc0ff0
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 50 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 50 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 13 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 13 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 13 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 13 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 4 0 (NN s)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_63 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_63 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_63 == dom_63) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_63 goalM u ys) : RunD dom_63 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_63 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 2 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 2 0 = true)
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
def RootG (s : Nat) : Bool :=
  scr dom_63 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_63 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_63 roots_63 goal_63 8 := by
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

theorem low_63 : Lower dom_63 roots_63 goal_63 8 := S_63.noCircuit

namespace S_95
def pairsG : List (Nat × Nat) := [(3, 1), (3, 2), (7, 5), (7, 6), (11, 9), (11, 10), (15, 13), (15, 14), (30, 14), (19, 17), (81, 17), (19, 18), (23, 21), (85, 21), (23, 22), (30, 22), (27, 25), (89, 25), (27, 26), (30, 26), (30, 28), (92, 28), (31, 29), (93, 29), (67, 65), (81, 65), (67, 66), (71, 69), (85, 69), (71, 70), (75, 73), (89, 73), (75, 74), (92, 76), (79, 77), (93, 77), (79, 78), (94, 78), (81, 80), (83, 82), (85, 84), (92, 84), (87, 86), (94, 86), (89, 88), (92, 88), (91, 90), (94, 90)]
def r1sG : List Nat := [3, 3, 7, 7, 11, 11, 15, 15, 30, 19, 81, 19, 23, 85, 23, 30, 27, 89, 27, 30, 30, 92, 31, 93, 67, 81, 67, 71, 85, 71, 75, 89, 75, 92, 79, 93, 79, 94, 81, 83, 85, 92, 87, 94, 89, 92, 91, 94]
def r2sG : List Nat := [1, 2, 5, 6, 9, 10, 13, 14, 14, 17, 17, 18, 21, 21, 22, 22, 25, 25, 26, 26, 28, 28, 29, 29, 65, 65, 66, 69, 69, 70, 73, 73, 74, 76, 77, 77, 78, 78, 80, 82, 84, 84, 86, 86, 88, 88, 90, 90]
def mpG : Nat := 0xffffffffffff
def pool6G : List Nat := [34218524606721]
def xsM : List Nat := roots_95.map (· &&& dom_95)
def goalM : Nat := goal_95 &&& dom_95
def NN : Nat → Nat
  | 5 => 1
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xfa8f152e
  | 6, 0 => 0xdc0183aa
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff00ff0000000000ff00ff00f0f0f0f000000000f0f0f0f0ffff000000000000ffff0000f000f00000000000f000f000cccccccc00000000ccccccccaaaaaaaa00000000aaaaaaaaffffffff0000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x46885
  | 6, 0, 0 => 0x26a886
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 19
  | 6 => 22
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 96 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfa3fc0ff81f0af3e38f8f1ccffea92ffff00aa3e00f881c0ccb56d5ddbff55ddffc77effffffffa22400
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf03fc0ff01f00f3e38f0f1ccffc000fffe00003e00f001c0ccb1240cc9aa000cdbc33655ffffff000000
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 48 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 48 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_95 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_95 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_95 == dom_95) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_95 goalM u ys) : RunD dom_95 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_95 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_95 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_95 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_95 roots_95 goal_95 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_95 goal_95 := by
    have h0 : isConstB dom_95 goal_95 = false := by decide +kernel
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

end S_95

theorem low_95 : Lower dom_95 roots_95 goal_95 7 := S_95.noCircuit

namespace S_125
def pairsG : List (Nat × Nat) := [(44, 12), (45, 13), (81, 17), (53, 21), (85, 21), (89, 25), (60, 28), (92, 28), (61, 29), (93, 29), (44, 36), (45, 37), (53, 37), (44, 40), (45, 41), (53, 49), (113, 49), (53, 52), (60, 52), (60, 56), (61, 57), (121, 57), (81, 65), (85, 69), (89, 73), (92, 76), (108, 76), (93, 77), (109, 77), (81, 80), (85, 84), (92, 84), (89, 88), (92, 88), (113, 97), (108, 100), (109, 101), (117, 101), (108, 104), (109, 105), (121, 105), (113, 112), (117, 116), (124, 116), (121, 120), (124, 120)]
def r1sG : List Nat := [44, 45, 81, 53, 85, 89, 60, 92, 61, 93, 44, 45, 53, 44, 45, 53, 113, 53, 60, 60, 61, 121, 81, 85, 89, 92, 108, 93, 109, 81, 85, 92, 89, 92, 113, 108, 109, 117, 108, 109, 121, 113, 117, 124, 121, 124]
def r2sG : List Nat := [12, 13, 17, 21, 21, 25, 28, 28, 29, 29, 36, 37, 37, 40, 41, 49, 49, 52, 52, 56, 57, 57, 65, 69, 73, 76, 76, 77, 77, 80, 84, 84, 88, 88, 97, 100, 101, 101, 104, 105, 105, 112, 116, 116, 120, 120]
def mpG : Nat := 0x3fffffffffff
def pool6G : List Nat := [67333226499084]
def xsM : List Nat := roots_125.map (· &&& dom_125)
def goalM : Nat := goal_125 &&& dom_125
def NN : Nat → Nat
  | 5 => 1
  | 6 => 4
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x6b042678
  | 6, 0 => 0xc3e03a5073bf584e37fc57c6328aca9e
  | 7, 0 => 0xc3e03a50
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcc00cc00cc00cc00cc00cc00cc00cc030303030303030303030303030303030444444444444444444444444444444473330000333300003333000033330000c0c0c0c000000000c0c0c0c00000000300030003000300030003000300030008888888888888888888888888888888b3333333333333330000000000000000
  | 0, 1 => 0x3030303030303030303030303030303cccc0000cccc000000000000000000033333333000000003333333300000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x432105
  | 6, 0, 0 => 0x84761068471a0684761968476506
  | 7, 0, 0 => 0x8476106
  | _, _, _ => 0
def stateW : Nat → Nat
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
  | 0, 0 => 0xe76e7cf1bf8ecfade9effdba12a18309307f27ebff93fcb3e0507bf52e8da9e1c6fc35ed5e7cf6cfbfffffe102b4
  | 0, 1 => 0x130521610024fc9faf840ad3ffc143ffd4b
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xc70c7ce18f8cc38de861fdbf92f98389307e03e03f83fc30e0001870000001e0003c306d067c76cfbfffffc00000
  | 0, 1 => 0x33c72179e024f80f80000003ffc003ffc00
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 46 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 46 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 11 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 11 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 11 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 11 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 4 0 (NN s)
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

def symsG : List (List (Nat × Nat)) := [[(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24), (0xaaaaaaaaaaaaaaaa0000000000000000aaaaaaaaaaaaaaaa, 63)], [(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12), (0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7)], [(0xff00ff00ff00ff000000000000000000ff00ff00ff00ff00, 56), (0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12), (0xaaaaaaaa00000000aaaaaaaa00000000aaaaaaaa00000000aaaaaaaa, 31)]]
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
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 1 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 4 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 4 0 = true)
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

namespace S_127
def pairsG : List (Nat × Nat) := [(3, 1), (3, 2), (7, 5), (7, 6), (11, 9), (11, 10), (44, 12), (15, 13), (45, 13), (15, 14), (30, 14), (46, 14), (19, 17), (81, 17), (19, 18), (23, 21), (53, 21), (85, 21), (23, 22), (30, 22), (27, 25), (89, 25), (27, 26), (30, 26), (30, 28), (60, 28), (92, 28), (31, 29), (61, 29), (93, 29), (35, 33), (35, 34), (44, 36), (39, 37), (45, 37), (53, 37), (39, 38), (46, 38), (44, 40), (43, 41), (45, 41), (43, 42), (46, 42), (51, 49), (53, 49), (113, 49), (51, 50), (53, 52), (60, 52), (55, 54), (62, 54), (60, 56), (59, 57), (61, 57), (121, 57), (59, 58), (62, 58), (67, 65), (81, 65), (67, 66), (71, 69), (85, 69), (71, 70), (75, 73), (89, 73), (75, 74), (92, 76), (108, 76), (79, 77), (93, 77), (109, 77), (79, 78), (94, 78), (110, 78), (81, 80), (83, 82), (85, 84), (92, 84), (87, 86), (94, 86), (89, 88), (92, 88), (91, 90), (94, 90), (99, 97), (113, 97), (99, 98), (108, 100), (103, 101), (109, 101), (117, 101), (103, 102), (110, 102), (108, 104), (107, 105), (109, 105), (121, 105), (107, 106), (110, 106), (113, 112), (115, 114), (117, 116), (124, 116), (119, 118), (126, 118), (121, 120), (124, 120), (123, 122), (126, 122)]
def r1sG : List Nat := [3, 3, 7, 7, 11, 11, 44, 15, 45, 15, 30, 46, 19, 81, 19, 23, 53, 85, 23, 30, 27, 89, 27, 30, 30, 60, 92, 31, 61, 93, 35, 35, 44, 39, 45, 53, 39, 46, 44, 43, 45, 43, 46, 51, 53, 113, 51, 53, 60, 55, 62, 60, 59, 61, 121, 59, 62, 67, 81, 67, 71, 85, 71, 75, 89, 75, 92, 108, 79, 93, 109, 79, 94, 110, 81, 83, 85, 92, 87, 94, 89, 92, 91, 94, 99, 113, 99, 108, 103, 109, 117, 103, 110, 108, 107, 109, 121, 107, 110, 113, 115, 117, 124, 119, 126, 121, 124, 123, 126]
def r2sG : List Nat := [1, 2, 5, 6, 9, 10, 12, 13, 13, 14, 14, 14, 17, 17, 18, 21, 21, 21, 22, 22, 25, 25, 26, 26, 28, 28, 28, 29, 29, 29, 33, 34, 36, 37, 37, 37, 38, 38, 40, 41, 41, 42, 42, 49, 49, 49, 50, 52, 52, 54, 54, 56, 57, 57, 57, 58, 58, 65, 65, 66, 69, 69, 70, 73, 73, 74, 76, 76, 77, 77, 77, 78, 78, 78, 80, 82, 84, 84, 86, 86, 88, 88, 90, 90, 97, 97, 98, 100, 101, 101, 101, 102, 102, 104, 105, 105, 105, 106, 106, 112, 114, 116, 116, 118, 118, 120, 120, 122, 122]
def mpG : Nat := 0x1fffffffffffffffffffffffffff
def pool6G : List Nat := [131354981368065]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 3 => 2
  | 4 => 12
  | 5 => 103
  | 6 => 485
  | 7 => 1386
  | 8 => 852
  | 9 => 48
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xffbe6b9a5121da3a
  | 4, 0 => 0xe989f9c7dd763372ce7bfb5cbfc49905afde1e817d5bd5c974838de65af8f6be500573cd3c2312700890e36800e5de3e
  | 5, 0 => 0x9b890aee99ba7ee29949b2c992e5666b8d3a37768af15d6d8a4a263e891f9cf9862e4d9784b71eeb82fb43097ef60a097e8c15a67d5605b47a1bffd175de52ff73a63b6970743f8f6d746d486d31b50d6787666666a01ad964b32aad63cb6e8c5c3e0a9f5c2069625ad0549458d7eb9b55da0e565538c940538888c353249fd64c841f3a4c32d8ee4b3319e04aa6abdc45f1231444c484eb441e20b03c3277b93c126db13bd08e9f398301963613807934e414b83343883e2e9fc9222d0db9ba24bf91ac2322f17f21a8cd901d91e28d1b6e8f0e19b2b32c154385c9122fd4d710d36ff410933d6b0fd8fe930efed6890d75f48b0a0dada1072bafb20145f28f
  | 5, 1 => 0xfd555dccf976a8fcf94c19bbf8df584cf87c3ec5f7c44edae97037a8e93142d6e7358119e5ddd72ce395af46e2fbd93de16fbcd9e15e1bffe01f928fdc6da2e8da0ccd57d916d399d8c91329d89660edd38bb1c4d32cd9a3ccdcf650c9faf861c8776ba8c71fe227c5d515d0bf229e33bd2e458abba22926b7ef88cfb53dd7c5b43f39a4b2f7c605af39b2f1ac27635aaa3c55dba4c39dbca42d64ae
  | 6, 0 => 0x1ae9a5551a5d29571a0cfd9519a25c421973ffee1939bbbb193964d818d2844e18ab7661189d26ac17f6bf5a173447b517303fdf17253d6716dcb44a16c0698315b131e114da054614030b41133958aa132a881012ab21891214c5a111d67556112195f51116aafc107862e9105787f1102154470ece3a100e3443040e2932710d9b185a0d75f48b0c99289b0bb96abb0b78bf6a0b2b52fe0a743e150a6f7c3c0a186a5d097cc4f8094380ee08f4986f08a13bb1088ec79c0859b3410790d29e0761ee7e0741265b066ddcd80579d232057374c705687c4c053a95f8049e39ed044a667102e662a902e026cf0245438601c349c601b9d0cf01b1e65200de315b
  | 6, 1 => 0x40c8e6053f8c45ec3f782c973f4072f63f306fc13dd01d603d0d53723cda02393caa47fd3c9806c63c8355e63b8e0c293a7f17023a3b0e2739d12797399af94c38ed981a38cba3113829566a37b91f153782eb6b3752948a3734112436ef29a8362eb14836066c9235e031883541ce8a3520666434515ebd3343883e3319fefb32ed0bc531fe00c031ddcb2e30d6b87e2e6764c72d639e942ccc313b2c94010f2c0753bf2a8e35d9292bff0528178174275e69d926e5dc68267a4d2f24fa9c05249f1af9244106dc22eeda7c22de8b6b228af18f211a5ddd1ffb71911fe2416a1f63b4d21f39bfa31d03ee5e1cec4af61b9f996f1b99bd9b1b7b9be91b72feac
  | 6, 2 => 0x61a1a2ab617354b560a205755e3d99e35e2c31db5e0cd01e5de1c1675d4211b85c68dcdf5bdfc5d85ba95adb5b0bcb5f59dde36e59b077f759456ab1593f6252591270ca590b603957e428fc566a730c564504ef560bc16855aa6da3557bc2dd555697085486a4df53b6c9e95387fff6535edfd652a74fc5520abc9751e27b2f503d76d24ffb02534e5c5bc24e1f51f04df2675f4cf0987e4ad5ee674a637c0c4a219f0049bf329648f2b17c48a1f77e4864339b480b0bbf4809a791474c7e4b46df368b46ad7c49464d450b4531d09f44da91b544c61ccf44a6e61e446bcdfa446517d2443cf1bb432bd7c1430c8d2242774c2b411862504102335040d7dc5c
  | 6, 3 => 0x898cea7a8911bd4088a6d76287895061875b7beb8742e08e870a93b786726bf185f0266185dfc701847c0abf84412aff83a58b5d813f7a928103f17f801924927ffa1cd07f49363b7e368a8c7e0936e97df697ab7c6aefec7bb02f277bae6ba07b52689e7a12a93f79f015b979a09fe37834125e7599b737756cf26374cfb66a746959c973ac97bd739d5ed07209d8de71c992247183c9616f27a2a66e36c7b56e09a33a6d85a27b6d1b5f9c6cd0a5e76cbd70ba6c0e73cf6b55f96d6a74895a6a3d99066a3961ad6a1f982269f7932e6920d09b68b07faf68b004826870ef72677fcc0c67635f41672e730a6583939a654838c56491c01162b1f8a1622b5356
  | 6, 4 => 0xaa706a24a9ee280ba9e11368a9c6e421a8b49976a83de78ea66da504a5e13700a5ca19fda42d64aea40960b1a34ecff6a2f97e0aa2f2037da2c23ae1a2950178a2932b5ca282f5c3a1b49e71a1991fad9ff31d559f58abd49f4637bf9f33ca069f1f43709e8cf7339e2302d09d4fe2be9c7a7c559ad1525c9aa0f1cd96cf5cb0967ab1839614c1189610bd2095adbfdb95932e6094bd8cba93404e0092748ee292625f0491f214c791c9b79291601151914e0b9d91238d2090c7cc7c907ae61b9039bb51901eaad2901e9fdc8f64f2cd8ef1f3668e7e13628d8e75f58d8996b98d3cd39c8cf978fa8cdb9e198c9497438c7223188b087adf8adf723f8ac8df44
  | 6, 5 => 0xc9faf861c98cfa10c9439cb4c8dcfab5c8be36e7c845aa05c83719efc7f5c961c7f08287c7edb194c765f056c72aa093c5988cf4c55c747ac34b7132c2d5f41ec2c1f18ac1aad201c19cefbac0e088cec0c2009dbf818271bf557c39bf31ffb4bd9d4c8bbd76583cbd62734dbcf39a71bc926b5bbc752b85bc4854bfbc4769dbbc421467ba530f27ba2a09bdba06a907b95c0ca7b90de1b3b8d68961b897948fb82023e3b76efb1fb768e877b74cebddb73ca474b6f4ad39b54428e5b30ecda9b2b15729b2315b87b1e30e21b1a235d3b0ef6d3eb0c46db8afba2559aec313e7adf352a9adb45dd7ad77d9a6acd8276aac1a37f3abc251b3ab193616aaef1d35
  | 6, 6 => 0xea0d32ece8a28d53e874c29ae849ed67e7ba6d86e7a34c9de719ff2de704dad0e6ae1c81e64cde2de6326c4ee62be891e6037db4e5c877ebe5401ab6e526a018e508611de4a9d782e49af87be35b391ce2ae027ae214fd8ee1ad1f32e19b8af7e168d8bbdff1aa0fdeff8509de35ce2dde0edc16dd31342fdd23d4a6dc8d45bbdb8ffc50db391650db3865a0d9c6a0cad973ff5ad87d8454d70ebc9cd6512517d619f600d5568af5d49e894ad469b583d3d626ced3ab68d4d381f18ad3417471d326d0a0d2457c4cd118de23d08897bad084ad9dd002c983cfae7c1ecf831334cec49cddce90c8a2ccdcf650ccbbaf85cbc3e11ecbaecab3cb87d89ccb5df8ec
  | 6, 7 => 0xffd787e7ffd736c9ffb67fb9ff6d4266fed3f6a6fe061c97fe061adbfbf6dcf2fbc45c8efad0f0e1fa8867c4fa6c1cfdf98580b5f8c66a1bf8adc0c3f8aa162bf832a4d6f7a43a09f73539aff6c39612f632f5c0f4f50a06f4cd496ff4797d57f4616d0cf3882fc5f1f30ef3f19c4733f1868883f09b7b13f007f8e7ee33b6fcee1ff18fee1ae6a5ed666d36ebfb02d4ea26b556
  | 7, 0 => 0xc51f0e90c50b1400bfe21200b736d270b4b99890b30cb8d0af4b07d0adc7d3b0a96f4be0a7bd84b0a35e04f0a240c480a15f3e709ec861709c381c909a08ca80977b66d0975d7d20937795008b20ca80866278508397a7d07ebc077078fa8230752c67507515ab0073a39c7071f70ce06e93d2406e6829306702c4b0662cd5a064302cb05af99e50562d82e05016f4504f14f0b04bc7839046f8424045ad5920442b3180442ac6304086b460403415803c5e4de03a7250b0380f975037872b2033c68e90307533202f6ee5302c3a51a02b8894002a8b1740269bca202672d600220a75201eaee5601db182601c0a2e70198e1e90164527900ddacaa00992168
  | 7, 1 => 0x17ca855417b089701771e38117715d78172a6ac616f6879e16db87d5166030cc164c7bca15be6d2515b396c41595e799155681451541342b152fb4ee14f0c01c14da054614c0bcb214a8a98514a45fff146ac20b14528ecc1440e36e1423d81714217ac013f84fa113eb55f313d21fb313cb698b1399e5af130e246a12e271981268587c1267824c1246b2cf122f385d1217d218120d0f3e1189fc1d1173b37f11352a141129b4bb1126f06210ffd79210fcc8a6107eb40910688509106802620fa55c4c0ef297a50ea6c4af0ea54d3e0e6fa2b50e3d314c0e150fb00d4877b10d366f190d1d99450cfbda060cd661dd0cd582ae0cd142340ccebde90cc30c69
  | 7, 2 => 0x2371a513233efb53233bb58923305485231151c2230911bc22f4070f22eee82a22b6e41b227713f922324d6c220da17e21af3d442174f911211c5a1e20a3afea2096ff9e205cb7cc2022f7f52014f6c62006bf831fde259f1f5c86281f3d76a91ed7b4ba1ec5cdd51ebb6f221e99ebb21e8e91ae1e77c4801e3357a31e084ac21dd253aa1d85a3a91d690e701d30b6801c8b86761c450af81c1b4f211c0a08131bf5e1041be51b771bdb16951b9361861b7c409d1ae869901aaa21a81a64ce491a48036e1a2f70fa19feddde19f6988819dea58d19a6744819869dbf1939bbbb193520121931313f190ee44f19011df918d596b11871f41e1827dd8517f36915
  | 7, 3 => 0x2dcb302e2da3eb9c2d0ce1b52cfdc6012cd3970b2cc663a72c5edd722c017bf12bfc1a742bcf2e982bbfd6c32bbf38c12bb7946e2ba443872b94210e2b49c8722b1b576c2ae907422aaf75172a9d141729cee35129cea10f29a8c9582953e81529019fa529018c1128e7344628c747de28ab0abf28a63d6f28a5b40b2891e9e22871b1f2281ceb13281781742799272d2763609f26d8138526c263c026bde4b6267a268c267858ab266d128926512a47260dfeb825de164a25d0c4c525bd76ca25b8ea7e25ab56a825a4f3292593567c258e4f99254d36b0252bac0a24fa9c05249ed5922460eddc23f4142323ee75f823daaaca239b7d67239816802383cc20
  | 7, 4 => 0x3d46296d3d28969b3d0fd5443d00d7a03cabcc2d3c81b1553c6fcc513c58ab683c36f7a03bdd40a63bdaeb8f3b8d9e273b5e6bb33b1a1a5b3b09ebd63abc4b263a5d83a8395d73d239529d453949673a390aed18390150a3386bbf53386257c03857c83f383c32cb372069a136e85c4c36b91acf368252be367e3a473673a174364f266c361b784d3606e46235cd2ae7359ea909356f47ae35001e8d34ae8a7e347febe233a2557d335a973e32f7a62632a9a398328181fc32420eb33235c4fc30e38f8b30b8831f309b52192ffe65202fd9146e2fa440a72fa1bc442f89bf642f45eb3b2f2ce4cc2ee275fe2ed47f692ea2529b2e958a972e7bff952e615bc4
  | 7, 5 => 0x495571c94946914048d1af4748a0f85a48471d16481e3e98476cd3e247690df247358df847037c1046c385fb46a86dbe46113a5945870c80452b12f54521676644e2327044caa594449cab7f448f6a41446036eb444e0fde442bd23f43c3903843ba12fe43a44f944384788b43227aa24312e97642e5da0542aa1d8c428bfec142632043420d370441c1b58e4187695141736a6941597799413e9ec7413538524103030f410221c840ea1b1a40e834e3407c8821407b7d1c406ff8b64062af313fd5839f3fcdf0de3f66c3a93f3a389b3efaa1fc3e95c4403e5784fc3e43a00d3dfef4a93dbcd7213da1925e3d89fa6a3d6ff4f33d6d90453d57ec1e3d5008e7
  | 7, 6 => 0x54c00bd9548979ee5428944e53fa6de353e84be753e2c52953be1ef953ba0d835397152b536d2ffa533f520a533ca8d253216de752ef247652eae2e952bede435205269551d5205c5194edea518e3a9351746f4c5155cf115151dc1a5143c95d5138b71650a5cc4b501468924fdeef984fadfde44f95f2914f71f5624f4bf2ac4f4815b24f3dc68f4f1f13f54f0792e54ef6cfcb4edfaee24e7b94954e6690584e3b135b4e1cfbd54e04f6154deb8f024deac8fa4dacb3844d9827f34d8676594d6f88a24d37dc114ce0b8b64cd6719a4cbb6fcc4ca853ad4ca055284c2136b54bd606374b579f624b14bd594af02cde4ac5b9a749dd75b74982a83a497b5163
  | 7, 7 => 0x60801ec55fe8db155fd8c5115fad65a15f8e4f0b5f84fc8b5f84f1955f7a19165f722f0b5f2333165ed760205ec75ceb5e4e3aab5e2745f25e0501665da43b845da346425d8cee0d5d81b6995d670a8a5d2738d75d0ea0995cf4c7ae5c8038c55bf685265bf3cfaa5be9bf4c5bc0aead5b73dee65b72c7095b12130b5ab442b95aa7cd8a5a968c415a53412f5a4df3375a25d20559ff99ab59eaab6659b50b98596814c1593f69f9592f713858f12a1557d99d4457c043945795859a57500c3f573168165719d8955710ed6656fee7b256d5135856c51a7056b5173b5670e57056167e7d560b7c0555ed8a0655e5f96d55cf86e755a6a821557fb60a5554c4da
  | 7, 8 => 0x6c024a6a6bdbbe3f6b9d795c6b9213156b9178b06b7f01cc6b7def1f6b5bdf6b6b5b91176b0d303d6a9f48b86a5d6d8d6a31dc946a1c89146a09e1ad69d59c896983ba1368c4d85f68b07faf68afb552689b9a466884795d67fb20c567dfe6db67daed8f67abebe867a094bb679e922067938b906769073667608054674555e266f3f5df66cf928f66b4393566981f406635ae6965d6f4c065a3f96a65a1aa9e65397e8764e4a61b64b2fce3647e4f74647e0c1264626ec464347ba264106a7b63fc04fc63d279b563c9abfd63c952c062f9242362e9a1cf62a69fb9626b66f56237f403622b535661f8f8dc61b8fef361b0e2b9617bcd026101f15c60b45d56
  | 7, 9 => 0x76ba1dcf763ef7ec763c33367601603675fc859075dbf21975d861e675c2415d75904a58758df98c7570a549756cea1c756b016e754788b974e0eb9d74b256d07473effc7419139d73fad5ba73d7b1d073a42ebe7393b667737a9479736fb26a736539ec7318b35072edbd6672d43bb3726acb03726872ec725fcfc3725fc88b725cb801722e46e57205036b71faf4a771f9328571f0a60171a91160713e2b8270ebbd0570c409cc709007b3708c04e0705a60a2701c65847001187e6f6e1e206f33a72b6eb8d1a76e9a1bbf6e7d88a06e6513346e295eb96e2057ea6e0811ec6def1a866de910696db63f1a6daa1b976d135f766cbd70ba6c8a5b1b6c3955c3
  | 7, 10 => 0x83d55b4e83c1538f8395fa128328b1c48327345183134f6282af60f18220678c81f845f081f6410c81f4bdf981ba4da8816145a28122161680b0623380980f6f806236b0805cd3f8802d20f97f7740317f480f877f2d3d937f2077127e7d88217e738c597e36f1407e2965a07e19168f7df4a0a67dd4870d7dd0fff87dc6b32f7d6c15fc7d59a4627d58310d7d4c2e8a7d1aaf907ceae11c7c9432f17c3d279b7b35fcb57b2fabfa7b1f56757af8a7f27ad816df7a9e3ff67a9c09f27a744ac77a26390b79e783ce79a807f8799459167959983a795538f878d64f7c78a24d63785df83a784384be783e0bd27802883377fb844e77c7138f7791103576da2493
  | 7, 11 => 0x8f9568fc8f156fc48ee923ee8ee7d42a8e8686628e7e13628e57214b8e4a8ecf8e44e05a8e40b9f28e112fb38deb1aab8db6af748da15e9c8d44168d8d1a424e8d1856528d1610488ce454398cdeb5358cdca9f58cdc65038cc8c5068c78e4628c6793118c384a368badbb948b9612c68b21f0158a74a47089da4aa78998a01e898cea7a8973e9a489717e80890870db88721e308822531b881bae0987e6404787ce8c3387a8d5708786759c875cc5a7875bae1687501d5186f2950e86d07f6f86a47f5d86a01717869164e3868e905286884714862eae2a860b1f6585a3ed9585325e8684b54a5f84a5bd8b8496e31e848f919484554d6183f17b0283d8973a
  | 7, 12 => 0x9a5a1d339a552cae9a4f655f99bc5e8a999b4ea7994d5de9994adea0993a6305991a769d98cc03ba98c4220c98376a9b97ed280797d00e1e97bde10a97b68f5e97acbdb19756d44097332a1496cc420f96c8974d969218bb967ab18396671254965daa899610bd2095fee26795e4a55b958dde639575994b9560d43495513026950bb2bb94fedead94b41c9b9441a4b7941c5565940bb4d0940b710d94062e3593f5d1c193acbbf093ab894c938c4e4993646bf09347b7de934735ce934384e79334d6a192ec75dd92b856d692857c2b9248a4349202c2b591c827d091853520916e5c3591601151911ab68b911123ba90faa9729046da87902df3b98fef2ab1
  | 7, 13 => 0xa579b2b4a55cbd61a5131d6fa50c7fa5a4655b54a454e127a44f2b4aa404db03a3e58e57a3db75a1a3d1b6cea2fcd257a2d4b0bba29e7d11a287096fa20951b7a1e8076da1d88848a1cecdb8a1c4a359a12ecd69a11191f4a10d89dca0d667bca0c6a2d0a0c294faa0801229a044e192a00816c69ff31d559feee9739f89b6359f777cdf9f65b8af9f2dd7079f0bcb349ef5815a9ee738e69ebf4db09ebe1e089eb96a409e9d21889e8f3b319e36c5729df71a5b9dbfc3e49db1d74f9da024139d1992669cbca1149cbc98229c8743729c8253ef9c542b6c9c4348099c2f45089c1267809bfd82819bc8f8989bc40be19b471c519b1a5ca59b0bf0669b02a3d6
  | 7, 14 => 0xb07fffe4b07e1dd5b07dc9feb0107d74afb597fcafa095e0af8e6ed3af5c0aa0aec4d780ae9c01abae996afaae8583aaae54042aae536968ae46bcf3ae1cc239ade9de38adc0bf04ad6b499bad5428b2ad25631facb3c95eac9d4b7eac8a265fac564c50ac52b293ac31101aabf75057aba17a17ab73881bab1a4f76ab193616aafa63baaacff92eaac4f57aaaa44f9baa5c049ca9ad68a9a92cf283a8e4b8cba8aaf6fea8984b13a89574a1a890d603a87d2b2fa86871caa82e5aaba82b23a2a82a452ea80d0559a7f1bb3ea7b02b46a77c7965a75b79efa73b2015a6c8a831a6bcdd1ba6a180e1a68ed4b7a67cd53ba6750e55a5d20994a5ce3948a5c41861
  | 7, 15 => 0xbe8e421abe859677bda6d551bd816734bd65de7abd18fb95bcb5bfd7bc5c634cbc2ed787bb96f3cebb2bac97bb217bf5bb0ba955bab25457ba7e2584b99cdd83b9711bb2b9630532b90a832ab9023e6fb89a4bd5b875425cb86d6c26b864182bb8466fe0b840ab8db82ff1ebb808df0cb7b89e03b7a3eb08b7901c0db78e6097b73af671b720bf3fb71a50fcb7099e56b6b87180b678c9cab67350c7b66649dab6465683b6410378b603ffa9b5c7e7f4b55bb435b5498d28b5186e92b4e29900b47ff5d5b43dfc27b3121ee2b2f2f8aeb2df2d80b2de4f3db2d73b2ab2cd8a91b2789a5bb1e8ccb3b1e22ae9b1c24a7fb1227ec1b11cd10cb0e4f8c7b0b64e01
  | 7, 16 => 0xcb192406caf7e433cac95351cabac0d2cab28e00ca9be243c952a32ec945605bc91bed65c8a7995ec89102e4c861f688c7adb006c76dafaac76d829cc73eccd3c72e71cbc6d4cfb4c66168f1c648d00ac639282cc5af147ec579fc28c578242ac56630fac5464492c5390551c536760fc5148c35c5049210c4cb2b35c45b5bbfc45af3f8c3e357cfc3e25d53c3af2c23c39d5d89c362495dc2d5e48fc2906b34c2465687c1fe5254c1ef4465c1b44af1c18604b2c16769f5c1609695c15960acc07bc497c06d72acc05b6139c047c27ec038cd43c0219fb6c01dacb4c000232dbffec577bfe93644bfc77b96bf2e94b3bf1129d9becab730beb14a20be9436fd
  | 7, 17 => 0xd6a77814d692a19ed60f97a1d60c71dbd5f4d95dd5d42e91d5723b89d4fc7d29d4f474f5d4e71ac7d46da0e1d4279398d40d082cd3fae11fd3e51f19d3cc1155d39f6052d36e9d82d3628168d326d0a0d317b4a8d30cbe06d2be95b4d2a0df49d281e777d272264cd2467888d1a9d52cd17874a3d1203baad1154594d0d4425bd098286ad06dac55cfd8faa4cfa4cb5dcfa3e4edcf511283cf407144cf007eb0ceb9b6ddce4fd9a5ce2a00c4ce0d0bd6ce0c4f03cded8847cdd53e1bcd8eb026cd8a3fd3cd88a925cd4b4b01cd446402ccfe52ceccf20270ccdcce42cc9c318dcc6544b9cc1c9d92cc057ca9cbc3e11ecbb0b154cb939061cb48cbdbcb214f4f
  | 7, 18 => 0xe35b4f87e329c42fe2e37376e2e25028e290d9c9e27d6bb2e2646d41e243d4c0e2117342e141bf2be123dac1e087e7aee07775f8e062507ae03fadafe0277a65e00107eadf78a1e7df752a01df2f56a6df1ec6a3df186f9bdef5e825deea97d0ddf1c139ddcfe1e2ddc80034ddb1a165dd9a94bddd6ea5dadd6596cddcf96077dcdc4644dc9f5b07dc8699b5dc1e4d9ddc029a05dbde5705dbbff282db6cb036db6407e4db57c61adb2d59dedae8fa02daa84752da412c30da2f21b5da208f12da004dc7d9ec8cf9d969bdaed9616ea0d92f797bd8db6425d8c02ba6d8653048d85bfd9ed7b7110dd7a57b10d74b9fccd72631afd722c14ed6ef5483d6d2720a
  | 7, 19 => 0xee2e20c3ee27b5ccee0badebedd6913fedbe4271edb1d2a7edaf1a06ed97d746ed88f429eca73074ec5b0c38ec2b2944ebf917e3ebcdba36ebac8d46eba35667eb84bb7beb744675eaf3ab7deae5d354ead95065ea9f905bea2c7e8aea18973aea16fb97e9da227fe9d2a346e9c03c40e97b99cce8f7be60e8da51a7e8cc06c2e8c421dde87bdcd7e83f0724e7f5accbe7e61875e7b870c0e7876fb1e755db56e74256dbe6fcdd80e69c1567e6845414e6430603e619fd63e615701ce6036a68e5f53b92e58bbf71e545992ee53031e4e52a800ee514bc35e51490e7e4e2cf82e4d4099de48c223be485ba91e4476540e4137ac7e3fbb466e3d20e2be3931959
  | 7, 20 => 0xf9deadd5f9882daaf95d8df4f95044caf8aa079bf88a6de2f853768ff81f142af7dbdf85f7b7344ff7aedcd5f78cb81cf778a92bf771dbe4f75b0d17f7103f38f689bffff64ed59cf5e09ee8f5a13ad5f55246cef4dc82a0f4cd496ff4cad83af4a87c20f48dc47df481db33f4357674f417d57ff3e928d1f3d87f7ff3d57e77f3667e36f35e7998f357e252f35013a3f3412ecff3197782f2f92d24f2f78094f2ec0243f2967310f287ca2ff264f621f226255df1927c23f17aa4aaf1687c0ef14f4c3cf13b674df0d789b2f0b5656ff0af8180f09c7637f0804fb8f0140389efe61c80ef1f004ceefdf988eeca068bee9f484bee587d50ee46f5fcee42a838
  | 7, 21 => 0xfff47b90ffd52eb8ffcfb59fff8203acff3f1500ff27f417ff15231aff0e5f39feef9323feea63a9fedaab08fe8794c3fe5bdfa6fe50eba7fe0bbef5fdfcc605fdda327ffdcdb680fdc5db20fdbd80e7fd0886c5fcef2995fcbac1d0fc6db308fc699d43fc5978d2fbd8e81ffbd4c679fbc97687fbb3eaeffbaa49f4fb763187fb3a3c78fb00f776faebebc5fa8867c4fa7cb045fa6ebf01fa6e552afa6b5027fa0eb0fff9ff19d6
  | 8, 0 => 0x127e084312413e11120d0f3e12034bf411f2fca411aa665d113e8acd10fb98ac10cf47f710c681c9104e869c100673930fd78a7a0fc3b1df0f0eb80d0e0815b50d82bce40d552f9b0d4abfac0d3268a60c773f860c5d09e50c51f0e90bec28f30b0609310ab35a530a7c280e0a7b81a90a7263da0a6e173a0a1fa6d609de22d109d68ccf09c00ece0977b66d08f35af207fc0dbd07db97c8078c2302072f7f9a071d588d069910f80653c13a05dedabf056d361b053879fc050fba7704c063540442b31803b7b653039fa6b503175a59030b9f2e02c61e3b029f3d0301dbcf08012c952500e490f200e34df100ddf2a300cfb35b0028e6e600274461002734cd
  | 8, 1 => 0x2629e4ba25b8ea7e258b0893254a64ef25050bbd24fa9c0524ebbc0224582c842406283b23c8f7f122d155ac22a83ace22a80dc02287bfa022873e4e227957f7224ab559211ed87820d44a151f598dcd1ec5cdd51dedaf2f1de7d8d11d80e1ab1d29cf891cf51ab41cb620801b7a5e6c1b5837d81b23c1681afe2ed51a97e4a01a7c35811a69146e1a64ce491a512f1a1a1f54ee1a05425419cec22119adf713194af0fa191da05119056fde18d249fc1796d8b616d17ef2168f19c1166637bb164c2c8e15ecdf7b15d5932114e4c638146436991430f74d13d5d67113b9b299137f559c13172ba712f6841612d340b412afea60128e6dbe128c14af12859ef0
  | 8, 2 => 0x379bce5137839df3375cae673758d8c136e85c4c36c21e2336c157f036b7a75735758c3a353ad8eb351f28e73517af4534fd8f943415ef4933c8c07d33c660013376bc3432f7a62632a511943255c9aa3229dfa7321af59831e4c1ee31cd2cc2316461b03157935130f8a76830f503c130be63352ee480802ed9eb762ecb0af82eaf12402e615bc42e5ad0f42e47492a2e1d54c32dbc729b2c54b4db2c07c3d52b7606152b1fd4852b1385c82adb030f2aaf2f8a2a92cbe42a8b9da72a709c152a4383fa2a2fc9032a134ad929cf964b29c14690299e18fb298a64c92946da27292cd5a028e43b1e28c93b4a28a63d6f281f54352770017726ce1b85263c19f4
  | 8, 3 => 0x4b7de2204b4e8ead4b035ec64a46c8134a0491af4999d4f84982a83a48c49ed04881287347aa8650479eb2bf4775063a4747e7a84729fcca46e7186a466ebc01462e36a1460f732745e86f1a45e81771455463f44553225e455186bb454ab35b44fac76444bce07c44a1f912431145a44273a13c426fb33d426ce2424210a9cf41bedf38416b83fa41579f7d4129e34b40fbaa5140c7e70740bb7374404f1c0b3f3c68383ed463d33ecda47d3e95daab3dfef4a93dd5d1c13dcb64ed3d5b38783d421e443cead61c3c82caf53c1a0eb13b7a38d33b6409d33ac240543a93fdb63a5d6d8d39ee1c6f3958a0f3394fb8b4394f0793392c4c5d38d0a8e53816d168
  | 8, 4 => 0x5cf92bd15ccd19515c99a7b05c4f4d0e5c09abb45be9bf4c5b104e755afc647f5ad971495abc8ed05ab1743c5a3189ca5a2a1e4759966aca58f33c3358d9d41758afec95586cdc5d57897d185710ed6656f6dacc56e4d51856cab36256c51a7056167e7d55eec6f455cccda3559dd18c555817c95554c4da54faa4b6547a381d53c3176a53af9a6d53a138d5536d36bc53166aa953064a7252f4ce4052d9dbb352c7434051e8ca4851b693ab5155cf115146eedb4fd860234fb656414fadfde44f7dad274f7001984f3dc68f4f23b3f54f0792e54ef8d9b44ee79c974ee200f94ea4dd984d8b8bdc4d0926484c976bcf4c5c33294c197ce34beff0934b8bd086
  | 8, 5 => 0x6c6fb5386c3fb0cc6c2af9786c21c35c6be59fe46bdfc9916bc50eb06ba28d866b7a3fad6b6945db6b3ff81c6aad1ab56aa6156169dfd86269a020e9696c7d4d68cac957686b79bd67fd978d67c38335677d361f66a00faf668492776673a3f3661c891c65cc1b0665b7cff065a9e55465a3f96a658d4dec6589e6d0657e3cb1653f8376650b718164fe0ced648b31c764720474646192be62d211796256236e623d59bb61c4ca0961b9fea861aab76f615fcb7161437d3a60e2837260de9ed760c6630a607f220d5fe8db155faa0f485f7d37875f42f66a5f0070025ee1b02f5ec4e5225e76f40d5e48a0085e46c38d5e10b92b5df314645dd1ec855d931383
  | 8, 6 => 0x7e29734e7df89e587dbe67387d502ff17be7163e7be224367be06ce07bc5fc4b7ba151157b9742f07b71e4607b6994847b4f81ea7b0689127b0410d47ad9d9d47a73dcc57a72d5957a4a86af7a0189a879eed83c79eac4a4796de2c778a399947761408c775fe21d770394487610422375f5267075c2415d75ae762f75a33844757c98e97506df3b74c128e3748f851c7433b9e773fe204f73f2d57473effae773c806ee739aba4d72b85b11723112c271ed8a39712eded37124643070c409cc709007b36ffad12e6ff842d26fe334a96f96aa0c6f596f0e6ee24f846e9f6f316def1a866ddf9bf86dc9ac696dbc2b046ce1db266ccba2d86c9dac1a6c723022
  | 8, 7 => 0x924c0e449222e770916cbbed9132947790bb5efa9016997d8f7e85b78f76f72b8eab66738e6174548d8d8c8c8d7d2b808cf9d90f8c619a108c564a1f8bfe1f158bf9ac1f8bd5dd3d8b313f378af104c38abc432d8a80765f8a59084f891d8b73890870db88476cd9882cc929878f7c0086fa61e786ca8c49869920c38679d8ee8655e290863e8dca863dcb348552cf1785096e7584fa6da484bd3283848e733984833e2e847d64f584554d6184515c6283f95bee83a757a583a44de08379858d82d9afe982912c538245fc6c81a96b4a80df7e4d80ce378f80bf2f2980761e008059a252803527297fdacc907f3218677ed6088b7e66cd0b7e439ce07e29b610
  | 8, 8 => 0xa8d2b317a850758ba8249728a7d6ccb2a7a3524ca787170ba7325707a69ea38aa6132c8fa5b90342a5131d6fa3bc95ada31aba40a2dc573ea23e0734a22ad984a2059931a1532b36a1227608a11191f4a0580e3aa02f27bea01ea369a011c4b79fdffdca9fa8003b9f8dc5079f7083209f665d639e8f3b319e6b37349d7dd3be9d70ba859d5b548d9d4346a79af4a6149ac5a49b9a74c3bf9a6fb1559a352d209a24df759a1ae87b99f3538199f209fd99a889eb9980045f98c4220c98a02c33988a940b983b62c4980b9786971b78fa971576b396d0746a96bfd52d95f6170295beaa3695af21c3958dde639575775e948ea47793ef512a928f6a04925af4c5
  | 8, 9 => 0xbceb6dddbcb2b5c1bc61b383bbec2fc5bb73ec4ebaf6b536bac7e909ba7e2584ba6412eaba5dd02cb988c5cfb917cd8fb91526ddb8c5c946b8a6039ab7f3667ab777c4cfb7304f88b6e81122b6b87180b6ad522db5f3d32ab54ee1f2b5416367b4a29fe5b38bd90ab384ae1eb36f1e86b359fd8cb3294770b2eae545b295fdaab2840b19b1c03c6db0f6fe7bb0ba412eb07988ffafe6373aafc8a233afb0ccd5afa9f389af22ab5caedf1bd4ae7733f6ae54042aadb40031ad3efc7bad2b887faccbe886ac905a35ac857047ac0707d9ac03c689aba938e9ab8dad2dab8343f3ab2cfff0aac4f57aaaab0016a995736ea9950cc8a923d7a4a9167427a8e4b8cb
  | 8, 10 => 0xd170931fd0cad57cd0a58c92d0a04b2ccfece1f4cfa4cb5dcf7e006acf539ec1cf2bfc21cdb73d60cc6fd557cbc2a3a1cb9ed109cb56f0a8cb4cccc0cb0a7545caed98d6caea6e3dcaa8a944ca67492fc9eeb97dc9d4a6e3c95ae30ec8e4a6bbc78ef939c78e6c5ac749d4ecc73eccd3c6d9260ec6d80480c6961c3bc647bb61c5abd254c577fa23c5390551c4c3a943c4339b28c423cc4ac401c7bcc3c94e1ec397ce49c35c2706c31a71ffc2838668c267a10bc1c961a3c1c7c6d9c0eaf466c0b1d38bc098f01dc01f313fbffa6377bf8a0a7fbf77baedbf6f06c6bf043721beaa9bedbe91cc00be9151c1be46a967be3cff8dbe33af47bd65de7abd24942a
  | 8, 11 => 0xe60659a2e5b9d19ce5b3348ae5af2f94e5439b84e4f1973be4ee52bee48b24f7e39c45fae2b31bb3e2747623e1daa23be1c2d238e1b418c1e145aa89e04b7191dfdbee33df752a01df632782df333469df3041e7def13f23deea97d0ded08536de3d5df5de19c3cddd836026dd5f96a2dd2676c2dcdb46dbdb9cc1d4db1f1e4fdaa5403eda67c8b7da5b0236da3e4308d9d7a6ccd980a4dad92f797bd8bf007fd8a178c2d8a058a1d8653048d843c6d2d83ae811d76b586dd7575791d744e4e4d726c598d7202886d70629ebd6d9413cd5bf3d22d5785759d4faffb6d4e71ac7d4029aa7d3d4e951d3cc1155d3360f72d303e22ad3019eb3d2ef6187d2093797
  | 8, 12 => 0xfa21c40af9c60edff9305a69f89c7396f886cad6f77dd32df7705476f70383bcf6ba45b7f6b1a46cf65a6128f5fca222f5d284e5f5b77c00f589f083f523c883f4ea3e47f4d53b27f4a87c20f3f7ad9df2d80fa1f2d2750bf2721ab8f1b3c92ff1a19d78f19e7e90f194385df1551f9cf14b4844f110d2ecf0fd7c3cf0c94cbff08bbb4aefced22eef879622ef56e089ef463ff4eee74714eea3c862ee9ef714ec2330c4ec02065ceb9a0147eb6e52dfea52f08fe9c11186e9b0e5b2e991ac6fe98d012ee98519f3e955a311e93f53c7e90c618ae8a00d74e8509b6ce81e9868e816f027e815afe5e7b46f4be7ab06f8e71fe221e690bc7fe646e807e615701c
  | 8, 13 => 0xfff93da4ff42f187ff3f6627ff3f1500ff27f417ff1600c5fe1aa226fcfd74c7fcfc83f7fc959272fc481500fbd7cab9fbb7c077fb8c9ad2fb7f6cb6fb615ed6fb443382fb0a9540faea3f8cfa3b72c5
  | 9, 0 => 0xf7e6f7f4f4ea3e47f1b3c92fddcd7784d54d50f2d292fa8ecd3d5fe9cbc2a3a1c56e85b2c2f82f95be137c31b777c4cfb398956eac905a35aa83b7faa8e4b8cba31aba40a11191f49222e77085e9baae803527297be7163e7b9511f56bf320536aa6156163e0daa35c4f4d0e586cdc5d4d8b8bdc475dbbe84328eb013dd5d1c13d421e4436c21e2330be63352efa42272eaf12402a92cbe4227957f71bc284e215d5932112859ef0120d0f3e11f2fca40ebf39420c51f0e90a79ceff0542e9eb
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffffccccffffccccffffccccffffccccffffffffffff0000ffffffffffff0000fffff0f0ffff0000fcfcf0f0cccc0000f000f000f000f000f000f000f000f000aaaa8888aaaa8888aaaa8888aaaa8888ffffccccffffccccfcfcccccccccccccf000f000f0000000f000f000f0000000aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
  | 0, 1 => 0xf0f0f0f0f0f00000f0f0f0f0f0f00000f0f0f0f000000000f0f0f0f000000000ffffffffffffffffccccccccccccccccff00ff00ff00ff00ff00ff00ff00ff00f0f0f0f0f0f00000f0f0f0f0c0c00000ffff0000ffff0000cccc0000cccc0000ff00ff00ff000000ff00ff00ff000000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0
  | 0, 2 => 0xf0f00000f0f00000f0f00000f0f0000055555555555555555555555555555555fffff0f0ffff0000fffff0f0ffff0000ffff0000ffff0000f0f0000000000000ccccccccccccccccccccccccccccccccff00f000ff000000ff00f000ff000000ffffffff00000000ffffffff00000000f0a0f080f0a0f080f0a0f080f0a0f080
  | 0, 3 => 0xfafaf0f0fafa0000f0f0f0f00000000000003333000033333333333333333333ffff0000ffff0000eeee0000eeee0000aaaa8888aaaa8888888888888888888800ff00ff00ff00ff00ff00ff00ff00ffffff0000ffff0000ffff0000ffff0000ffffccccffffccccccccccccccccccccfffff0f0ffff0000f0f0f0f000000000
  | 0, 4 => 0xfff00000fff00000fff00000fff00000ffffff0000000000ffffff0000000000ff000000ff000000ff000000ff000000ffffaaaaffffaaaacccc8888cccc8888fffffcfc00000000fcfcfcfc00000000333333333333333333333333333333330f0f0f0fffffffff0f0f0f0ffffffffffafa0000fafa0000fafa0000fafa0000
  | 0, 5 => 0xfcfcfcfc00000000fcfcfcfc00000000ffff0000f0f00000ffff0000f0f00000fffffffffffffffff0f0f0f000000000ffff0000ffff0000fcfc0000cccc0000ff00ff0000000000ff00ff0000000000f0f0f0f0f000f000f0f0f0f0f000f00055557777555577775555777755557777fff0fff000000000fff0fff000000000
  | 0, 6 => 0xfff0fff0fff0fff0fff0fff0fff0fffffff000000000000ffff000000000000f0f0f000f0f00000f0f0f000f0f000000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0fffff8888ffff8888cccc8888cccc8888aaaa0000aaaa0000aaaa0000aaaa000000000f0f0000ffff0f0f0f0ffffffffff0a0f000f0a0f000f0a0f000f0a0f000
  | 0, 7 => 0xffaaff88ffaaff88ffaaff88ffaaff88ffffffffffff0000f0f0f0f000000000ffffffffffff0000cccccccccccc0000fffffcfcffff0000fcfcfcfc00000000ffff0000ff000000ffff0000ff000000ff00ff00f000f000ff00ff00f000f00000000000ffffffff00000000fffffffffa00fa00fa00fa00fa00fa00fa00fa00
  | 0, 8 => 0xffff0000ffff0000fcfc0000fcfc0000f0f0f000f0f0f000f0f0f000f0f0f000fcfc0000fcfc0000fcfc0000fcfc0000fafac8c8fafac8c8c8c8c8c8c8c8c8c80f0fffff0f0fffff0f0fffff0f0fffff0000ffff0000ffff0000ffff0000ffffffffffffffff0000ffffffffcccc0000aaaaa8a8aaaaa8a8a8a8a8a8a8a8a8a8
  | 0, 9 => 0xfafafafafafafafa0000000000000000ffffffffffff00000000000000000000ffff0000ffff0000f0f00000c0c00000ff00f000ff00f000ff00f000ff00f000fcfcccccfcfcccccfcfcccccfcfcccccfffff0f000000000fffff0f0000000000000ffff0000ffff3333ffff3333fffffefeccccfefecccccccccccccccccccc
  | 0, 10 => 0xf0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0ffffaa00ffffaa00ffffaa00ffffaa00aaaaaaaaaaaaaaaaaaaa8888aaaa8888ffaacc88ffaacc88cc88cc88cc88cc88ffa0ffa000000000ffa0ffa000000000ffff0000ffff00000000000000000000fa00f000fa00f000fa00f000fa00f000ffffffffffffffff0000000000000000
  | 0, 11 => 0xfaaafaaafaaafaaafaaafaaafaaafaaaaa00aa00aa00aa00aa00aa00aa00aa00ffff0000ffff0000f0f00000f0f000000000000000000000ffffffffffffffffffaa0000ffaa0000ffaa0000ffaa0000f5f5f5f500000000f5f5f5f500000000fffffffffffffffff0f0f0f0c0c0c0c0fffff000fffff0000000000000000000
  | 0, 12 => 0xc8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c80ff00ff00ff00ff00ff00ff00ff00ff0fcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcffaaffaa00000000ffaaffaa00000000fafaaaaafafaaaaafafaaaaafafaaaaaffffccccccccccccffffccccccccccccf000ff00f000ff00f000ff00f000ff00fffffffffffffffffcfcfcfc00000000
  | 0, 13 => 0xf0a0f00000000000f0a0f00000000000fafafafafafafafafafafafafafafafaa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0f0f0f0f0f0f0c0c0f0f0f0f0c0c0c0c0fafafafafafafafac8c8c8c8c8c8c8c8ffaaffaaffaaffaa0000000000000000ff00ff0000ff00ffff00ff0000ff00ffffffffffffffffff0000ffff0000ffff
  | 0, 14 => 0xffffffff0f0f0f0ffffffffffffff0f0ffff0000000000000000000055aa55aa55aa55aa55aa55aa55aa55aaff0fff0fff0fff0fff0fff0fff0fff0fffffcc88ffffcc88cc88cc88cc88cc88ff00fc00ff00fc00fc00fc00fc00fc00ffffaaaaffffaaaa0000000000000000cccc8888cccc8888cccc8888cccc8888
  | 0, 15 => 0xffffccccffffcccc00000000000000000f0f0f0f0fff0fff0f0f0f0f0fff0fffffffddddffffddddccccccccccccccccffff0000ffff0000ffff000000000000ffffaaaaffffaaaaffffaaaaffffaaaaaa55aa55aa55aa55aa55aa55aa55aa55fcfcccccccccccccfcfccccccccccccca5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5
  | 1, 0 => 0xfff0ff0000000000fff0ff0000000000faaa0000faaa0000faaa0000faaa0000ffffffff0f0f0f0fffffffff0f0f0f0fffff0000ffff0000ffff0000cccc0000ffaaff00ffaaff00ffaaff00ffaaff00ffffeeeeffffeeeeeeeeeeeeeeeeeeeeffffff00ffffff000000000000000000ffffffff00000000f0f0f0f000000000
  | 1, 1 => 0xfffffffffffffffff0f0000000000000f0f0f0f00f0f0f0ff0f0f0f00f0f0f0feeee0000eeee0000eeee0000eeee0000c888c888c888c888c888c888c888c888fc00fc00fc00fc00fc00fc00fc00fc000505ffff0505ffff0505ffff0505fffffaf0faf000000000faf0faf000000000ffffff00ffff0000ffffff00ffff0000
  | 1, 2 => 0x3333333333333333f00ff00ff00ff00ff00ff00ff00ff00fffffff00ffffff00ffffff00ffffff00fffffffff0f0f0f0fffffffff0f0f0f0aaaaaaaaaaaa8888aaaaaaaa88888888fffff000fffff000fffff000fffff000f0000000f0000000f0000000f0000000fffcfffc00000000fffcfffc00000000
  | 1, 3 => 0xffffffff00000000fff0fff000000000ffffffff00000000fcfcfcfc00000000ff00ff00fa00fa00ff00ff00fa00fa00ff00ff00f0000000ff00ff00f0000000ffaaff00ffaaff000000000000000000aaaaaaaa55555555aaaaaaaa55555555ffff0000cccc0000ffff0000cccc0000fffffffffffffffffcfcfcfccccccccc
  | 1, 4 => 0xffeeccccffeeccccccccccccccccccccfffff0f0fffff0f00000000000000000ffffffffff00ff00ffffffffff00ff00fffff0f0fffff0f0fffff0f0fffff0f0fffffcfcfffffcfcfcfcfcfcfcfcfcfcf0f0c0c0f0f0c0c0c0c0c0c0c0c0c0c0ffff0f0fffff0f0fffff0f0fffff0f0ff0f0ffff00000000f0f0ffff00000000
  | 1, 5 => 0xffff00000000ffffffff00000000ffffffffffccffffffccffccffccffccffccff00cc00ff00cc00cc00cc00cc00cc000000ffff0000ffff0f0fffff0f0fffffffaaff0000000000ffaaff0000000000ffffffffffffffffffffffff00000000ffffffffaaaa8888ffffffff88888888faaaf000faaaf000faaaf000faaaf000
  | 1, 6 => 0xf5f0fff0f5f0fff0f5f0fff0f5f0fffffff0000fafa0000ffff0000fafa00005555aaaa5555aaaa5555aaaa5555aaaaf0f0f0f0f0000000f0f0f0f0f0000000ffffffffffffccccffffffffccccccccffffcccc00000000cccccccc00000000fafafafa00000000fafafafa00000000f0f00f0ff0f00f0ff0f00f0ff0f00f0f
  | 1, 7 => 0xffffccccffff0000ffffccccffff0000fff0f0f000000000fff0f0f000000000f0f0f00000000000f0f0f000000000000000f0f00000f0f00000f0f00000f0f0ffffc8c8ffffc8c8c8c8c8c8c8c8c8c8aaaaaaaaaaaaaaaaa8a8a8a8a8a8a8a8f0a0f0a000000000f0a0f0a000000000fff0fff0fff0fff0fff0fff0fff0fff0
  | 1, 8 => 0xaaaaaaaa00000000aaaaaaaa0000000000ff00ff0fff0fff00ff00ff0fff0fffaaaaaaaaaaaaaaaa888888888888888805ff05ff05ff05ff05ff05ff05ff05ff03030303ffffffff03030303ffffffff5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5afaaaaaaafaaaaaaafaaaaaaafaaaaaaaffff8888ffff8888ffff8888ffff8888
  | 1, 9 => 0xf0f0f0f0f0f0f0f0f0f0f0f000000000ffaaff88ffaaff88ff88ff88ff88ff88ffff0000ffff0000fff00000fff0000000ffff0000ffff0000ffff0000ffff000000000000000000ffff0000ffff0000ffaaffaaffaaffaaffaaffaaffaaffaa000f000fffffffff000f000fffffffffffffffffaaaaaaaaffffffffaaaaaaaa
  | 1, 10 => 0x333300003333000033330000333300f000f000f000f000f000f000f000f0ff00ff00ff00cc00ff00ff00cc00cc00ff0000ffff0000ffff0000ffff0000ff0f0ff0f00f0ff0f00f0ff0f00f0ff0f0faaafaaafaaafaaa000000000000000000000000000000000f0f0f0ffffffffffafa0000fafa00000000000000000000
  | 1, 11 => 0xfafaf0f0fafaf0f0fafaf0f0fafaf0f0aaaa5555aaaa5555aaaa5555aaaa5555a000a000a000a000a000a000a000a000eeeecccceeeecccceeeecccceeeeccccffffffffffffffffa0a0a0a00000000000000000f0f0f0f000000000f0f0f0f0fafaf8f8fafaf8f8f8f8f8f8f8f8f8f8cc88cc88cc88cc88cc88cc88cc88cc88
  | 1, 12 => 0xfcfcfcfcccccccccfcfcfcfcccccccccfffffffffffffffff0f0f0f0f0f0f0f003030303030303030303030303030303ff00ff0055005500ff00ff0055005500ff00ff00ff00ff00f000f000f000f000ffff00ffffff00ffffff00ffffff00ff00ff000000ff000000ff000000ff0000aaaaaaaaaaaa8888aaaaaaaaaaaa8888
  | 1, 13 => 0xf0f0fffff0f0fffff0f0fffff0f0fffffffffffff000f000fffffffff000f000f0f0a0a0f0f0a0a0f0f0a0a0f0f0a0a0ffffffffffffffffffff0000ffff0000a0a00000a0a00000a0a00000a0a00000f0f0f0f0f0f0f000f0f0f0f0f0f0f0000f0f0f0f0f0fffff0f0f0f0f0f0fffffffccffccffccffccffccffccffccffcc
  | 1, 14 => 0xf500f500f500f500f500f500f500f500fffffffff0f00000fffffffff0f0000050505050505050505050505050505050a0a0a0a000000000a0a0a0a000000000f0fff0fff0fff0fff0fff0fff0fff0fff0f0f000f000f000f0f0f000f000f000ffffffff0a0a0a0affffffff0a0a0a0affffffffffffffff000000000000ffff
  | 1, 15 => 0xff0fff00ff0fff00ff0fff00ff0fffffccccccffccccccffccccccffccccccffff0505ffff0505ffff0505ffff0505ffff5555ffff0000ffff5555ffff000000ffffff00ffffff00ffffff00fffffff0f0f0f0f0f0f0f0f0f0f0f0f0f00000fffffffffffffffff000f00000000000ff00ff0fff00ff0fff00ff0fff00ff0f
  | 2, 0 => 0x5555ffff5555ffff5555ffff5555ffffffff00ffffff00ff0000000000000000fffffffffffffffffcfcfcfcfcfcfcfcfffffffffffffffff0f00000f0f00000f000f00000000000f000f00000000000ccccccccccccccccffffccccffffccccff00ff00ffaaffaaff00ff00ffaaffaaffa0ff00ffa0ff00ffa0ff00ffa0ff00
  | 2, 1 => 0xf0f0f0f050505050f0f0f0f050505050faaafaaaaaaaaaaafaaafaaaaaaaaaaa0f5f0f5f0f5f0f5f0f5f0f5f0f5f0f5f55554444555544445555444455554444ffaa0000ffaa0000000000000000000000000000fcfcfcfc00000000fcfcfcfc05050505050505050505050505050505f0f0f0f0f0f0c0c0f0f0f0f0f0f0c0c0
  | 2, 2 => 0xfa00fa00f000f000fa00fa00f000f00000005555000055550000555500005555f0f0f0a0f0f0f0a0f0f0f0a0f0f0f0a0faaafaaa00000000faaafaaa0000000000ff00ff00ffffff00ff00ff00fffffffe00fe00fe00fe00fe00fe00fe00fe00ffff5555ffff5555ffff5555ffff555555550000555500005555000055550000
  | 2, 3 => 0xff0fff00ff0fff00ff0fff00ff0fff00ff00ff00ff00ffffff00ff00ff00ffff0f0f0f0f0f0f00000f0f0f0f0f0f0000cfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcf00ff00f000ff00f000ff00f000ff00f0ff00fa00ff00fa00ff00fa00ff00fa000000ffaa0000ffaa0000ffaa0000ffaadddddddddddddddddddddddddddddddd
  | 2, 4 => 0xfaf0faf0faf0faf0faf0faf0faf0faf0ff0aff0aff0aff0aff0aff0aff0aff0affffffff0000ffffffffffff0000ffff0000ffff000000000000ffff000000000f0f00000f0f00000f0f00000f0f0000aaaaaa88aaaaaa88aaaaaa88aaaaaa8800ff00ff00ff00ff0fff0fff0fff0fffffff0000ffaa0000ffff0000ffaa0000
  | 2, 5 => 0xffee0000ffee0000ffee0000ffee0000ffffffffffffffffeeeeeeeeeeeeeeee0000fafa0000fafa0000fafa0000fafaaa88aa88aa88aa88aa88aa88aa88aa88ffff0000ffff0000ffff0000f0f00000ff00ff00ff00f000ff00ff00ff00f000ffffffff0f000f00ffffffff0f000f00ffffffffffffffffccccffffccccffff
  | 2, 6 => 0xffffffff55555555ffffffff5555555555555555000000005555555500000000ffffffff000f000fffffffff000f000f00fc00fc00fc00fc00fc00fc00fc00fcff00ff00fc00fc00ff00ff00fc00fc00ff00f000f000f000ff00f000f000f000ffffffffffffffffffccffccffccffccff00ff00ff00ff00cc00cc00cc00cc00
  | 2, 7 => 0xf0e0f0e0f0e0f0e0f0e0f0e0f0e0f0e0ffffffff03030303ffffffff03030303ececececececececececececececececcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdaaaaaaaaaaaaaaaaaaaaaaaa88888888ffff0055ffff0055ffff0055ffff00550000000000000000ffffaaaaffffaaaafff0fff0ff00ff00fff0fff0ff00ff00
  | 2, 8 => 0xaaaaaaaaaaaaaaaaa0a0a0a0a0a0a0a0ff00ffffff00ffffff00ffffff00ffff0000ff000000ff000000ff000000ff00ffffffffccccccccffffffffcccccccc0f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0af0f0f0f0f0f0f0f0f0f0f000f0f0f000ff55ff55ff55ff55ff55ff55ff55ff5555005500550055005500550055005500
  | 2, 9 => 0xffaaffaaffaaffaa0f0f0f000f0f0f000f0f0f000f0f0f0000fa00fa00fa00fa00fa00fa00fa00fafffffffffffffffffff0fff0fff0fff000000000fff0fff000000000fff0fff0f0f0f0f0f0a0f0a0f0f0f0f0f0a0f0a0ffff0000ffff0000ffff0000ff0000000055ffff0055ffff0055ffff0055ffff
  | 2, 10 => 0xff00ff00ff00ff00fc00fc00fc00fc00f0f0f0f0f0fff0fff0f0f0f0f0fff0ffffffffffffffffff0505050505050505333322223333222233332222333322220000000000000000ffffccccffffccccffffffffff000000ffffffffff0000000f0f0fff0f0f0fff0f0f0fff0f0f0fff00000f0f00000f0f00000f0f00000f0f
  | 2, 11 => 0xf0f0f0f0f0f0f0f0c0c0c0c0c0c0c0c0f0f0f0f0f0f0f0f0f0f00000f0f00000aaaaaaaa88888888aaaaaaaa88888888ffffffffffffffff000000ff000000ffeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeffffffff0f0f0000ffffffff0f0f0000ffffffff000000ffffffffff000000fff0f0f0f0f0f0f0f0f0f0f0f0f000f000
  | 2, 12 => 0xffffffffffffffffffffccccffffccccaaff00ffaaff00ffaaff00ffaaff00ffffffffffffffffffa0a0a0a0a0a0a0a033223322332233223322332233223322f0f0f0f0f0f0f0f0f000f000f000f000afafafafafafafafafafafafafafafaf0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0affffffffffffffff0000aaaa0000aaaa
  | 2, 13 => 0xf0f0f0c0f0f0f0c0f0f0f0c0f0f0f0c0ffff0000ffff0000ffaa0000ffaa00000f0f0f0f0f000f000f0f0f0f0f000f00fffff0f0fffff0f0ccccc0c0ccccc0c0ffff0000ffff0000ffff0f0fffff0f0fffffffffffffffffffffffffccccccccffffffff00000000cccccccc00000000f0f0f0fff0f0f0fff0f0f0fff0f0f0ff
  | 2, 14 => 0xffffffffffffffffaaaaaaaaaaaaaaaafff0ff00fff0ff00fff0ff00fff0ff00f0f0f0f0f0f0fffff0f0f0f0f0f0ffff00000000000000003333000033330000000000000f0f0f0f000000000f0f0f0fffa0ffa0ffa0ffa0ffa0ffa0ffa0ffa0ffffffffffffffffff00ff00ff00ff00ff00fc00ff00fc00ff00fc00ff00fc00
  | 2, 15 => 0xf0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c000000000fafafafa00000000fafafafafffffffffffffffff000f000f000f000ff00ff00ff00ff00ff00ff00cc00cc00ffffffffffffffff0000f0f00000f0f0aaaaa8a8aaaaa8a8aaaaa8a8aaaaa8a8fffa0000fffa0000fffa0000fffa0000f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5
  | 3, 0 => 0xffaaaaaaffaaaaaaffaaaaaaffaaaaaaffffffffffffffff0000ff000000ff00ffffffffffffffff0f0f0f0f0f0f0f0f32323232323232323232323232323232ffffffffffffffff555555550000000000ff00ff00f000f000ff00ff00f000f000000000ffffffff00000000f0f0f0f0f0fff0ff00000000f0fff0ff00000000
  | 3, 1 => 0xffaaffaa00000000ffaaffaaccccddddccccddddccccddddccccdddde0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0000000ff000000ff000000ff000000ff0000ffff0000ffff0000f0f00000f0f0ffff0f0fffff0f0f000000000000000055ff55ff55ff55ff55ff55ff55ff55fff0f0f0f0a0a0a0a0f0f0f0f0a0a0a0a0
  | 3, 2 => 0x5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5faaaaffffaaaaffffaaaaffffaaaaffff0000aaaa0000aaaa0000aaaa0000aaaa005500ff005500ff005500ff005500ffddddddddccccccccddddddddcccccccc00000000555555550000000055555555fffcfffcfffcfffcfffcfffcfffcfffc00000000ffffff0000000000ffffff00
  | 3, 3 => 0xf0f0000000000000f0f0000000000000f0f0f0f0fafafafaf0f0f0f0fafafafaffffffff05050505ffffffff05050505f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c0ff0fff0fff00ff00ff0fff0fff00ff00ffffff00ffffff00cccccc00cccccc000f000f000f000f000f000f000f000f00ff00ff00ff00ff00ff00f000ff00f000
  | 3, 4 => 0xfafafafaaaaaaaaafafafafaaaaaaaaa000f000f000f000f000f000f000f000ffcccfcccccccccccfcccfcccccccccccf0f0f0f0c0c0c0c0f0f0f0f0c0c0c0c0ffffffffffffffff0055005500550055fefe0000fefe0000fefe0000fefe0000f0a0f0a0f000f000f0a0f0a0f000f0005500ff005500ff005500ff005500ff00
  | 3, 5 => 0xff00ff00ff00aa00ff00ff00ff00aa00ffffffff00000f0fffffffff00000f0fff00ff00ff00ff00ff0fff0fff0fff0fffffffffffffffff00000f0f00000f0ffcccfcccfcccfcccfcccfcccfcccfcccffffffffffffffff0000ffff000000000000000000000000fafafafafafafafa0f0f0f0f000000000f0f0f0f00000000
  | 3, 6 => 0xff00ff00ff00ff00ff00ff00ff00000000ff00ff00ff000000ff00ff00ff0000a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8ccddccddccddccddccddccddccddccddffff5555ffff55550000000000000000ffffffff00000000ffffffff0f0f0f0faaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0ffffffffffffffff0000555500005555
  | 3, 7 => 0xff00ff00ff00ff00fa00fa00fa00fa000000000000ff00ff0000000000ff00fffffff000ffff0000fffff000ffff0000f0f0f0f0f0c0f0c0f0f0f0f0f0c0f0c0ff00ff00ff00cc00ff00ff00ff00cc00fff0fff0f0f0f0f0fff0fff0f0f0f0f000000000000000000f0f0f0f0f0f0f0f0000000000000000ffffff00ffffff00
  | 3, 8 => 0xff00ff00ff00ff00ff00ff00f000f000ffffffff00ff00ffffffffff00ff00ff00ff00ff0000000000ff00ff00000000ffff0000ffff0000fafa0000fafa0000fff0f0f0fff0f0f0fff0f0f0fff0f0f0fffff00000000000fffff00000000000f0f0f0f0f0f0f0f0a0a0a0a0a0a0a0a0ffffffff00550055ffffffff00550055
  | 3, 9 => 0xff00ff00ff0fff0fff00ff00ff0fff0fff03ff03ff03ff03ff03ff03ff03ff030000000000000000ffffffffffff0000fffffffffafafafafffffffffafafafaffffffffffffffff00003333000033330055005500550055005500550055005503ff03ff03ff03ff03ff03ff03ff03fff0f0f0f0f0f0f0f0f0f0f0f0c0c0c0c0
  | 3, 10 => 0xffff000000000000fffff0f0f0f0f0f0f0f0f0a0f0a0f0a0f0a0f0f5f0f5f0f5f0f5f0f5f0f5f0f5f0f500000000fffff0f000000000fffff0f0f0f0f0f0f0f0a0a0f0f0f0f0f0f0a0a00000000000000000fffff0f0fffff0f0aaffaaffaaffaaffaaffaaffaaffaaff00aa00aa00aa00aa00aa00aa00aa00aa
  | 3, 11 => 0xffff0000ffffffffffffeeeeeeeeffffffffeeeeeeeeeecceecceecceecceecceecceecceeccff05ff05ff05ff05ff05ff05ff05ff05aaaaaa00aaaaaa00aaaaaa00aaaaaa0000ff00ff00ff00ff00f000f000f000f0ffaaffaaffaaffaacc88cc88cc88cc88aaaabbbbaaaabbbbaaaabbbbaaaabbbb
  | 3, 12 => 0xffffffaaffffffaaffffffaaffffffaa00000000333333330000000033333333ffffffffffffffffffffaaaaffffaaaa00000000aaaaaaaa00000000aaaaaaaaffffffffffffffff00ff00ff00ff00ff00000000000000005555555555555555fafafafaf0f0f0f0fafafafaf0f0f0f0ffffffccffffffccffffffccffffffcc
  | 3, 13 => 0xffffffffffffffffffffffff5555555555555555fffffffffff0fff0fffffffffff0fff0ffeeffeeffeeffeeffeeffeeffeeffeeff00ff00ff00ff00aa00aa00aa00aa0000000000ffff000000000000ffff0000aaaaaaaaaaaaaaaaaa00aa00aa00aa00ff00ff00ff00ff00ff00ff0000000000
  | 3, 14 => 0xffffffffffffffffffffffffff00ff00fefefefefefefefefefefefefefefefeffffffffaa00aa00ffffffffaa00aa00fffffffffffffffffafafafafafafafaaaaaaaaaaaaaaaaaaaaa0000aaaa0000ffffffffffffffffffff000000000000ffffffffffccffccffffffffffccffccffff0000ffff0000ff000000ff000000
  | 3, 15 => 0xffffffffffffccccffffffffffffccccffffffffffffaaaaffffffffffffaaaaffffaaaaaaaaaaaaffffaaaaaaaaaaaaffffffffffffffffff000000ff000000ccffccffccffccffccffccffccffccffccccffffccccffffccccffffccccffffffffffffffffffffff00ff0000000000fffffffffffffffffffffffff0f0f0f0
  | 4, 0 => 0xffffffffffaaffaaffffffffffaaffaaffffffffffffffffffaaffaaffaaffaaff00ff00aa00aa00ff00ff00aa00aa0000330033003300330033003300330033ffaaffaaaaaaaaaaffaaffaaaaaaaaaafffffcfcfffffcfcfffffcfcfffffcfcaaaaaaaaa0a0a0a0aaaaaaaaa0a0a0a0ee00ee00ee00ee00ee00ee00ee00ee00
  | 4, 1 => 0xff00ff00cc00cc00ff00ff00cc00cc00ffffffffffffff00ffffffffffffff00ffffaaaaffff0000ffffaaaaffff0000ffff0000aaaa0000ffff0000aaaa0000fffffafafffffafafffffafafffffafaffffffffffffffffffffffffaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa00000000ff00aa00ff00aa00ff00aa00ff00aa00
  | 4, 2 => 0xffaaffaaff00ff00ffaaffaaff00ff0011111111111111111111111111111111eeeeeeeecccccccceeeeeeeeccccccccffffffffffffffffaa00aa00aa00aa00000000000000000000ff00ff00ff00ffffffa0a0ffffa0a0ffffa0a0ffffa0a0ffffffffffffffffaaaaaaaa00000000fffffff0fffffff0fffffff0fffffff0
  | 4, 3 => 0xffffffffffffffffffffffffffff000000000000ff00ff0000000000ff00ff00ffffeeeeffffeeeeffffeeeeffffeeeeaaaaa0a0aaaaa0a0aaaaa0a0aaaaa0a0fffffffffffffffffffff0f0fffff0f0ffff0000ffff0000aaaa0000aaaa0000ff00ff00ff00ff00ff000000ff000000ffffff00ff00ff00ffffff00ff00ff00
  | 4, 4 => 0xaaaaaaaaaa00aa00aaaaaaaaaa00aa00ffcc0000ffcc0000ffcc0000ffcc0000fffafffafffafffafffafffafffafffaffffffffa0a0a0a0ffffffffa0a0a0a0fffff0f0f0f0f0f0fffff0f0f0f0f0f0ffccffccccccccccffccffccccccccccaa000000aa000000aa000000aa000000fffffffffcfcfcfcfffffffffcfcfcfc
  | 4, 5 => 0xffffffffaaaa0000ffffffffaaaa0000ff00cc00ff00cc00ff00cc00ff00cc00ffffffffffffffffaaaa0000aaaa0000ffffffffffffffffffffff00ffffff00aaaaaaaaaaaa0000aaaaaaaaaaaa0000fffffffffffff0f0fffffffffffff0f0
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x140400cc02004003
  | 4, 0, 0 => 0x54020100040500104c00404802020004044100280340300203c004038040280340300b034034030050200340300b0280340240202000401c0501000401802010004
  | 5, 0, 0 => 0x68230101900140c0801804c0050300505c1300141805c130001b50300e05c0d00d40c06017000225030170640008540c0801f04c0050300e05c00079411030080741c5044080280306d41805c0404c0050680e0101900141105c040641650301805c1305941102004028035
  | 5, 0, 1 => 0x440c03c0d00d41a0b40104c0050442c0101300141a03804064165030020381700141503002020005044170100d00d40c03c1404c0050682b0a81900141103008028295044170100007941a0a004064005044270101900141a0600404c005098250201900141103008090035
  | 5, 0, 2 => 0x4417064000dd41a0600404c1650443004c0a0014360300f0640050b00e01013001411030350640050440c028030d1407030050200050440c020330c94060300202000504808050130014070300b0280050301704c000c5411068300640050682f0101900142e0300e064005
  | 5, 0, 3 => 0x683c01013001417010190003950ec2b0201900141106802010005018140101300141a0140404c0050683a0381900140c0200a00c39501c0e0100a00141a03804034035068180100008941a0e00e06400506804064000854070300b0340050680e010000794150500404c005
  | 5, 0, 4 => 0x301805c130014090201404c0050441a0400d00d41a0300e1100050680404c000c540c038190004350380406400109441030080280350441a0101910141a038190003750443f0200a00d41a0080e0100050683e01013001411030080f4035068380601300140c03817064005
  | 5, 0, 5 => 0x3817010190014110300800c495044040640010d40c0800e1200050301804c0010d418010130004250300e05c1905941a0300b0640051040c0200d00d41a06013000375044470101900141102408034035030080380a00d41109446064005044450101900141105c04064005
  | 5, 0, 6 => 0xc0800e0640050d809020190014111340404c0050444c05c1900141112c04028005038170640006d44a03017064005
  | 6, 0, 0 => 0x680c0203e04c0060441a03057064006044560300806400606828010130005260440c020130285560441a0300815000606853010130005060682d0380404c166044270101300052606851038130005060441a0e00806400604407030080281660ac2a04c0010850606838038130004f60d809020130004e60980c02013028006
  | 6, 0, 1 => 0x685f038131785060001a038040640050441a020000781b60445d0100d04c0060682b0a8130005261701a0e80e04c0060680c008080380060445b1181300050604407020040280060685a010130005060441a1640404c0060680e04c160dc5060441a020040340360680e0101302800604417010130005860683804c00084506
  | 6, 0, 2 => 0x680e010130004e6030200381300050606838038670005060441a04c001985060441a19404064006068640300806400603063038130c85060682f04c000dc5060680c0381900034604462030080280060441a030080644060380404c1610850616c0e010130005060386104c001085060441a0e808064006068600bc0404c006
  | 6, 0, 3 => 0x443004c001085060680c020130003160680e010130585260441a0306c06400601836030080640060680c020190003960bc0404c001085060680c038131ac006044070200a0001b60680e010130006a606869020130005060441a0200d00c1b60680e010130006860682d038040002260300803819000426068180380404c006
  | 6, 0, 4 => 0x441a0c01300052601c0c038170340060682f0101300052603804000221085060b80c038130005260441a030081cc0060385d010130005060441a1c8080640060441a010190006d60441a0500404c0060440c020700c8716030200380d04c0060680e01070000506068301bc130005060680e000220dc5060441a0306e0646d6
  | 6, 0, 5 => 0x1f00c03c130005060441a030190583461ec0e010130c85060441a020131e85060440c114080640060441a1e4040005060300e05c1300c5060680e010000885260441a030131e05060680404c001dc5060300e05c130007660440c020170640060441a020131d45060680e0101904c0060441a1d0190003460680e01013000506
  | 6, 0, 6 => 0x68380b40e04c0060680e010130007f60441a020190003760440c020190584260445b030080640060682b04c001f8506068090202d04c0060680c0601300034604407030080280360440c0d41300052604407030080900060981a15c130005061701a038130003760440c11c080640060001a0600404c0050441a030081f4166
  | 6, 0, 7 => 0x688701013000506044080101900042603086038130005062141a0301900034604484030080640060441a20c080640060441a030082081c6068130003708450603008060130004260d80c03c130005261700e010130004260680e0500404c00604425118130008162005d010130005060441a010190003460683004c000e4506
  | 6, 0, 8 => 0x680e0108c0005060685a010130585060441a22c080640060300e04c002285060443b0300806400606889010130005060e00e04c0010850603008038170640060441a0240806400601013000211085060441a030080342960441704c000dc5260680e010130007160440c0201900043604488030080640060445d01013058506
  | 6, 0, 9 => 0x2480e244130005060e80e04c001085060683803813000526044080640006c4260680404c000845260440705c0403400606890010130005060441a23c0404c0060680c238130005060441a030081100060680e010130005860447b030080340360441a064000d01b60440c0208d0640061041a03008064006068800100d04c006
  | 6, 0, 10 => 0x441a2581300050604495094080640060445b0c0130005060680c020190583962501a0300e0640060448302013028006068280100d04c006044170101300c506044070300f0340060440c0204d04c0060440c12c080280060441a030080649360445d010000885060440c05c0406400603020038130585060441a0b413000376
  | 6, 0, 11 => 0x689c038130005060441a030000783460680e1841300050606808010190003960441a0c0130009b60680c020132685060440c03c1300c5060440c0201309032604499030080640060441a2600404c0060682b0a80d04c0060680e010130009760800e010130005060683a038130005260442d010130004260447b03008064326
  | 6, 0, 12 => 0x680e0100d04c166030080601704c0060689f010130005060689e0101300050605c0404c000e45260680c0200e0640060ec2b020130005260800e04c0006c5060440c080081200060441a040130005060440c020000784260985b020130005060440c0201706416603020038000885060689d038130005060680e01013058506
  | 6, 0, 13 => 0x680e010130008162941a0ac080640060440c0200a0000360689e0100d04c0060440c0200d00c426044a4030170640060441a030a32880060682d03813000376044a103019000346044070300a0003460440805c04064006068080640006c3960441a0c0130005060441a0300d00c3460440c038170640062800404c00108506
  | 6, 0, 14 => 0x680c08c080640060440c0200a00c5061700c0800e04c0060441a1d0080640060445b0300829c00606880010130585060440c0201d0640060440805c190001b60540c0b41704c0060300e05c13000a6603813000371085060447b0c0130c8506068980380404c0060b40e010130004260d80c03c130004e60441a0c00d04c006
  | 6, 0, 15 => 0x441a030080641660680e0c013000506068ab0c0130005060680c038192880060440c0200d0280362a8111740404c0060680c0381706400601862030080340060302004c000845060680c020000783962180e010130005062a41a030080640060680e04c000dc5260440c08008064006044a805c1300050603020038130004f6
  | 6, 1, 0 => 0x680e010130004f60680c2c40806400604427030080640060440c0940803403606880010000885060680c0201804c0060441a0304606400601c1a038040340060680e004130005060440c2c0130005062bc0c020130005060300e04c0010c5260441a2b8082b40060380404c001085260440404c002b05060682801013058506
  | 6, 1, 1 => 0x6838038130005060680e0101300c5060680404c000845060682b2d01300050609825020130008160440c020170001e60680c038040640060680e01013000766030200386700050601c0c0200a0003962cc1a030082c80060441a0200406400606828030080640060440c0601704c0060682b0a8130585060680c0200d00c396
  | 6, 1, 2 => 0x4445010130005260680e010670005060441a010132e8506068b9010130005060441a020190001b60440c020170340360300e05c130280060441a2e0040640060441a03008028036068380380d04c006068040341300021606828010000885060441a04c002dc5062d80c038130005060440c020132d45062141a03008064006
  | 6, 1, 3 => 0x445d04c000dc5060441a0c0130585060683a0380d04c0060441a0100d04cba6068bd010130005060682f010130585060440c0b00804c0060680c0200e0641660440c118130280060000c038170640050440c02019000bc60682b0a8000885060440c064000d042604425118130005260441701013000a660441a030082ec006
  | 6, 1, 4 => 0x441a030133085060680c3040e04c5060680e01016088506044c003008064006044bf030080640060300e05c130585260441a05c040640060680c0bc080640061281a030080640060680803804064006030180381704c0060680c0601704c006068be010130005060441a1800404c0060441a0b40404c0060680c03c2d04c006
  | 6, 1, 5 => 0x11030080280350441a0fc080340360440c0201d04cc560441a28c040640060680e04c003105060680c0600404c0061280c05c1300052603817010130005260441a0300f0640060680404c0030c5060440c020700c8526030200b40e04c0060441a030080cc0061701a0a00404c0060440404c0010c52604407030080f4006
  | 6, 1, 6 => 0x302c0200e04c0060680c064000d0396068a8038130005060680c1b80e06400610407030080280063201a03008064c761280c05c13000a661f009020130005060300e05c1904c0060441a030080640360441a130080640061701a0ac2a04c0060680e04c003185060441a0c000088506068a00101300050606808038190001b6
  | 6, 1, 7 => 0xc0601704c005068120202d04c0060440804c003305060d809020130005260680c038670004f60444c05c13000526068cb0380404c00604417010130280060441a328080645e60680404c0032450603008064001083960381704c0006c526044a1030080640060380404c001a04260300e05c000885262a81a2000404c006
  | 6, 1, 8 => 0x380404c001085060300e05c1404c0060540c0201404c0060440c05c190003461740404c000e45060441a33808064006044cd010130005060300e05c130007f60444c05c13000a660441a020040641660001105c0406400503020038130005260680e04c000dc5060680c0201804c1661701a0380404c1660803803813000506
  | 6, 1, 9 => 0x302003813000d0603804034130004260680c02c130280060680c0201900021604417010130585260441a0401300c5060442e030080640060440c33c5d04c006170110683004c0060680c0200e0001e60441a038040640061701a0bc0404c0060680e034130003760683803813058506068080600404c0060680404c16084506
  | 6, 1, 10 => 0x440c04c0034c5060301704c000845260541a0b40404c0060680e01013000a660680e01013000d2606808060130001b60682d2000404c006044070240803400601c0c0200e0280060680c0200e0340360683a038130585060680c020180002261701a038040002260441a01013000d160441a020190581b60682f0e013000506
  | 6, 1, 11 => 0x440c0200a000d760981a030080640060180c0201404c0060441a0b40404c1660441a02019000d660441a0302a0640060441a35408064006044d4020130005060680c1b81804c006044170101904c00606838038000885060680c0140804c0060688004c000dc506068040002208450610407030080340062ac5b02013000506
  | 6, 1, 12 => 0x300805c190003960441a030190003460440c020dc0280060682804c000dc5060441a01013000db60680c02019000da60441a0300800c9760683a03800088506044470101300050604407030080004960441a030d90640060441a030020200060680e010d80005062000404c001085060441701000088526044090201300c506
  | 6, 1, 13 => 0x441a020040001e609825020130005260181a0b40404c0060a00404c001085060441a0b4040002260440c020190004260441a0600404c0060680e01013000d160181103008034036044470100d04c0060685f0381337450604417010130007f60680c02c13000506068c10380404c5060680c0f00804c0060441a030080581e6
  | 6, 1, 14 => 0x441a12c040340061701a0e00e04c0060680c02c0d04c0061701a010130002160440c02013378506
  | 7, 0, 0 => 0x441a3980400022141c110680c020000888170441a0307000034141c110300804c001084e70441a01013000e5141c4a0680c02013058507068080380404c16141c11068e402013058507170110302002013001c850680804c0006c5070680838c1300039141c113880804c003845070181101c0c0200d001c110680c04c160d05270441a0300804ce0141c1a030df03813000507
  | 7, 0, 1 => 0x441a22c1300034141c110300804c001086a70441a03013000e9141c110680c0200d04cba72140c04c000d042141c110680c020131545070441a05c0404c16141c110680904c000d05070440c0201300068109c1a3a00e010130005070441a39c0404c00141c1103020020130004f70680404c001b439141c000445d01013000506044830201300042141c1a0302f02013058507
  | 7, 0, 2 => 0x680c02013000da141c110680c3a8130005070441a0101300034149c11030081c000108507044860200404c00141c260680c0200d04c0071701a0300e05c13001c110680804c000dc5270440c1741300034141c110680803413000d670441a0302a03413001c110300804c161085270445b0300804c00149c110680804c0006c8170441a2e00400022141c110688001013000507
  | 7, 0, 3 => 0x441a0301300034141c110680c020130584f70448b0201300042141c110680c020192880070682f0200404c00141c113b00c020130280070441a0300805c19001c1a1d013000340e4507068120200e04c00141c4a06808010130005070440c000220d042141c060440c0201300c507044090201300042141c1116c0c15c130005070441a01013000eb141c1101c1a03008034167
  | 7, 0, 4 => 0x680c05c1300021141c110200404c001085272141a0301300034149ca40680e01013000507170110680c11813001c110680c06413000347044130003406c42141c0c1b820038130005070441a20c0804c00149c1a03008038160885070441a0203004c00141c9509825020130005070441a0300f04c16141cee0680c038130005070441a0300803413155c11068ed01013000507
  | 7, 0, 5 => 0x441a0305704c001a9c110680c020700005273c41a0301300034141c5c068280300804c0070441a1300804c16141c110300804c001085070680c0200d04c00369c1101c1a020040340070441a12c0404c00141c110680c02013000f070441a0200104c00141c5c0680c2c40804c00706808038130581b141c110300804c0010c527044880300804c00149c11068ef01013000507
  | 7, 0, 6 => 0xc0800e04c0014181106828010130005070441a03c0404c00141c110680404c003d05070441a3cc13000d6141c1a0300804c0a0003970443b0300804c00149c1106808010130004f71701a0300e01013001c1103008064130004270441a0300008834149c0c0200e05c130005270441a0240804c00149c110680c3c813000507044950680c02019001c1a030b1020130004f7
  | 7, 0, 7 => 0x441a04c000d01b149c5c2141a0300804c0070441a3dc0804c16141c1103008234130005270441a0300801019001c1106817010000885073d81a0300e04c00141c1a03013058340e45070440c0800819c00141c1a0300e04c003d45070441a22c0804c00149c1a0306e038130585071905b0300804c00141c110680c28c080640071281a0300800022141c1a0200e01000088507
  | 7, 0, 8 => 0x44fd0300804c00141c113f00c020130585070441a0200404c03141c112540804c003ec5070682f020130001b141c1103008000221085270680e0101300016141c000680c020190003960447b030130c834141c110680c3e8130005071281a020130001b141c112542504c000d05070441a020043e413001c111881a030080340070445b0300836000141c11068f802013000507
  | 7, 0, 9 => 0x68640300804c001a9c11020130001b1085270686e0380404c00141c1106900020130005070680804c000dc39141c1a03038038130005070300804c1610839141cc8068080101331c5072500c0381300042141c5b0300804c000e45070680c0101300021141c1a0200e04c003585070680c0a80e04c00141c110680804c003fc5070441a3f80c0200d001c110683802013000507
  | 7, 0, 10 => 0x30080381300068109c1a39c0e010130005070441a03013000341fdc5c0441a2e00404c00704407068080340006dcee0680840c130005070441a0300f00022141ca50441a030080640070441a030080002213dc110680c15c13000507044b60300804c00141c110680c02067058507045020680c02013001c1a0302f1b8130005070680404c000d039141c110690102013000507
  | 7, 0, 11 => 0x68cb0300803813001c110680804c0006d0670441a03c130001b141c110300805c130280070440c3bc13000bc141c1106905010130005070680c02013000680e5c1106904010130005070441a020130001b13dc11068380200d04c007068830201300039141c110301701013000527018360300804c00139c1a0300804c000e44e7044830940804c00141c110680c020d80006a7
  | 7, 0, 12 => 0x441a0e80804c00141c940680c038130005270541a0380404c00141c1116c0c020130010b70680c020130010a141c110680c04c6d4245070680c2c40819c00141c000680e010130005060441a1300800022141c1a0300804c000e46a70441a0310804c00141c0801013000420e4507170110301300034109c1105c0404c000c85070447b0300804d07141c1a0200e0002206c507
  | 7, 0, 13 => 0x44950940804c00149c1a0306e03800088507000110300805c1900181a0303a038130005070680c0207000039141c110680c15c0d04c0071701a0300803813059cc80680c020c70885070441a0300804d0c141ca50682b0a8130005070441a0200419c00141cc80441a030080640070441a3284604c00141c110300804c001087f70680c0201305839149c110680c020190001b7
  | 7, 0, 14 => 0x441a4140403413001c113340c020130005070688b0201300039141cc80680804cc706c5070441a01013000d6141c110680c04c000d07170441a4380801013141c110680e010130585070981a0940804c00141c060d809020130005070680c000220d039141c1a0240804c000e45070441a030130010d141c1a0300e04c000d05070447b0300804c32149c110680804c0306c507
  | 7, 0, 15 => 0x441a0e80803413001c1a0200404c000e45270001a038040341300181a45008010130005070441a0201300113141c1a04c000d01b0e45070441a4480804c00141c110300f04c000c85070686e038130001b141c112640c02013000527068ca0380404c00141c0c0205d04c000e4507045110300804d10141c11068e8030080640070441a0310f04c00141c112540c02013028007
  | 7, 1, 0 => 0x441a0302d01013001c1a0300e03413000347170110681701013001c110205d38c130005070441a0300803819001c5c0680c0bc0804c0072501a0e80e04c00141c110300804c001087170441a09c0404c00141c11068ca0205e0885072cc110680c02019001c5c1281a0300804c007030080002210839141c5c068080380404c0070680c0201305821141c0c0200e04c00108507
  | 7, 1, 1 => 0x68080101300021141c110680c3040804c507044a40680c02019001c11068080101608850701c0c0381704c00141c110680c020130f40070441a020670001b141c110300805c130585270440c020130c916141ca50682b04c000d05070441a0311504c00141c110680c1b8131b45070680c0201904c000e5c0804c0006c420e4507068640300803413001c110682f01013000507
  | 7, 1, 2 => 0x441a0ac5704c00141ca50ac0804c001085070440c0201300119141c5c0680c0200e000227018360300803413001c5c0441a0300f04c0070441a0300804c00345c110685f010131b45070680c0200008839149c110680c021180340072a811068e601013001c110680404c001b4507068380200e04c00141c1106917020130005071281a1300804c00141c0c0200e03413000427
  | 7, 1, 3 => 0x441a02013000c4141c5c06808038130001b70441a020e303413001c060680e010130005070441a020130011b141c1102017010130005270441a02013058d6141c110680c0a8130585070680804c0006c39149c110691a020130005070441a0380400022141c1a03804244130005070441a03008064b2001c1a0300e15c130005070441a0306e034131b5c110300e05c13000527
  | 7, 1, 4 => 0x541a030080b413001c110691f020130005070441a4780804c00141c0006880010130005060441a0100d04c001b5c1a0300803813000a67170110680c0201300dc5c0441a1300804c0070441a1d01300034141c110680c04c004745071ec0c020130c839141c1101c1a03008034037044a10301300034149c950940804c000e45070981a0300804c16141c110680447013000507
  | 7, 1, 5 => 0x441a03013000970d1c1a0e808038130005071701a0306e03813001c110300805c1904c0070440c0201305868109c260680c118130005070441a030b404c00141c110302004c000d05070680c0200008821141c1a0302d0381704c007044a40301704c00149c110680c020190001670441a02013000c6141c1120c5b02013000507045200300804c00141c5c3201a0300804cc77
  | 7, 1, 6 => 0x680804c000841b141c110680c1b8080640070441a0300804d22141c1a0300804c000e47f70441a020160881b141c11068cb0300804c1670441a0a80404c00141c110680804c00484507044740201300042141c1a0306e038130004f70441a030080b413059c410680c020130280072941a0ac0804c00149c1a0308004c000d05070445b0300804c001a9c5c0680c04c000d0397
  | 7, 1, 7 => 0x680c0200e36000141c110200404c001a042717011068ca02013179c0c0208004c001085071700c02013000420e5c110300804c0025c4270680c0381300123141c112900c05c13000a670440c0201700022149c1a1940e010130005070441a20c0804c0026dc1a0300804c163685070441a1d00d04c000d1c11068a8020130005070981a0200404c00141c1a030462f413000507
  | 7, 1, 8 => 0x441a1d00804c00149c1a0302d0380404c0070680c49c0e04c00141c110692604c000d05070300e05c1300042141c110680c020670004f70441a0240804c00139c11068cb0200404c0070440c11c0804c00141c11068080b40404c0070440805c130001b149c110685704c00178507170110680c02067001d250300804c004905070441a0301305834141c1a0306e04c00084507
  | 7, 1, 9 => 0x44200e00804c00141c110300804c161085072a81a0300f04c00141c1116c0c020130005070441a02000088d6141c110680c0a8000885070680801013000da141c110300804c004b45070680c02013000391c5c11068ca020134b05070452b0300804c00141c110692a020130005074a41a0301300034141c110680c0212804c0070001a0a00404c0014181a0b80c03813000507
  | 7, 1, 10 => 0x452f0300804c00141cee0680e010130005070441a0300d04c160d1c1a0300e04c000dc507044071ec0c0200d001c110680404c000d050706808038e304c00141c1a0a00c04c000d05070441a030084b813315c1103020020130005270680c2c41300034141c260680c020000885070441a0201300037141c260680c02013000817170110680801013059c1a0306e038131b4507
  | 7, 1, 11 => 0x680c0200e04c00345c110680c020130a45070441a0201300134141c1103008000221a04270440c11c0803413001c1106933020130005070981a020130001b141c1106932020130005070001a0ac2a04c001418110300805c130007f70440c1181300042141c1a0380404c001b45070441a3280c02019001c1a0300e04c163d45070441a4c40804d30001c110682a04c0006c507
  | 7, 1, 12 => 0x181a030080b413001c1116c0c0200d04c007044080101300042141c280300804c001085070441a32c0c02000089c850680c04c000d0507044840300804c00141c1a0300e05c130005270441a0300804c001a1c110680c0202d0002270680c1b80e19c00141ca40301704c000e4507030b10201300042141c110680c0201804c007170110680e01013001c110688302013000507
  | 7, 1, 13 => 0x1701a0300804c00085c110683f02013000507068740381300034141c11068e604c000dc507170110680c02016089c111ec0c0201300c5070441a0202d04c0006dd370680c020134d85070441a0100d04c000d1d350680c020130005070680c02000088da141c0c0380404c001085070440804c0006c68109c1106808034130003770441a0e00804c16141c110300803413058427
  | 7, 1, 14 => 0x441a0e00e04c00141c110680c020190001c70441a2e01300037141c11068830200d04c0070441a0300804d3b141c1a020130001b3685070441a0304604c00149c850300804c001085070441a0305704c16141c114e80c020130005070441a0240804c00141c110680c04c000d0817045390680c02013001c1106938010130005070441a0304b0200d001c11068cb020130001b7
  | 7, 1, 15 => 0x682a0380404c00141c11068130003406c5070680c0202d03813059c112541a15c130005071041a0300804c00141c1a030b102013000527044270300804c00149c110302002013000d070441a0300804c16299c1102004034130004272141a0300d04c000d1c112100c0200d04c0070440705c0404c00141c1a2c43802013000507170110680804c1606dc110680c0213c000507
  | 7, 2, 0 => 0x441a0240803413001d3e0680c020130005070441a15c0404c00141c1a03008038130280070441a0113d04c00141c110683a020130585070680c0380404c00149c1a1d00804c000e45070447b20c0804c32141c000680e01013058506170110680801000089c112480c05c13000507044e60101300042141c110300804c001088170441a0303504c00141c1a0a00c02013000527
  | 7, 2, 1 => 0x440c0205d03413001c1a0300804c0025c397044070300f04c00141c110680801013000d272141a0300804c00149c1a0300e04c160d05070440804c0006c42141c0c0800804c000e45070441a03008034134edc112e00404c001085070441a5040804d40141c110680c4fc130005070441a0300816413001c060441a030080640070680e0101300032141c110680c02019000c77
  | 7, 2, 2 => 0x170260680c02013001c110680c43c130585070001a03008038190018110680c04c0050c507170110680804c00359c5c0441a0302a04c0070441a034130003406dc1106865010130585070440c1b82004c6d141c1a0202d0380404c0071041a0300803413001c110680c50813000507068360300f04c00141c111ec0c020700c8507068640300804c16141c110680801013000a67
  | 7, 2, 3 => 0x68080381300037141c110680c528130005072a81a0380404c00141c0c0200e04c1610850706808200e304c00141c115240c020130005070440c0201300148141c5b03008038130005070441a0101300147141c000682f010130005060445b0ac0804c00141c115180804c005145070441a0300836016141c1106838020000885075101a0300f04c00141cf10680c02013000507
  | 7, 2, 4 => 0x68640200404c00141c1a0302f04c000d05070441a2e00404c00149c110680c15c000885070441a0306502019001c060d80c020130585070441a0b40404c00141c110681704c000dc5070680c0201305839141c4a0680c04c000d050704408034130001b109c1a0380404c000d05070680c18c0e04c00141c000441a0c0130005060680c020130014b141c112482502013000507
  | 7, 2, 5 => 0x441a15c130001b141c110680838c130585070441a0200436000141c1a030080600e04c0070441a0300800022299c1a0304604c000e4507068830200e04c00141c1a20cab020130005070680c0200e04c00139c111ec0c020130c8507044950940804c00141c5c0441a020000881b70441a030130014e141c110680404c0048c5070441a020130014d141c110694c01013000507
  | 7, 2, 6 => 0x302f0201300042141c110680404c6d0585070441a0301300151141c1a03008038130006a71280c0201300042141c000300e05c130005260441a03008064ad001c110300804c002f05270200e0101300042141c110301704c005405070441a53c0c02013001c5c0680c02013000da70680c0200e04c001a1c110680c020130004970440c04c000d042149c1a030080b40e000227
  | 7, 2, 7 => 0x680c1b8b104c6d141c1a0202d038130001b7045530680c02013001c1a0300803413058397018360200404c00141c940680c0380d04c0070441a020130001b299c1a0200404c000e45070441a49c0404c00141d520682b020130005070441a0e80800022141c110680c02118034167044170101300042141c1a0300803813058527044070680c034000d1c000680e01000088506
  | 7, 2, 8 => 0x688b0200e04c00141c1a1900c020000885070441a55c0804c00141c110680c558130005070441a0300804c00555c110680c020005505070447b03008034130c9c11254250200d04c0070680c0380008834141c11068e815c13000507068090200e04c00141c110680c020700007170441a1b80404c6d141c1a4e00e010130005070441a030130003413dc1a0300803870000507
  | 7, 2, 9 => 0x441a0301300c34141c4a0680c020130005270441a1301300034141c110300804c001084f7068080380404c00149c110680f004130005070441a17c0804cdd141c1a038130003406c507030080385d04c00141c110687404c160d05070441a3040801013141c110680c0200d0000370680c1b82d03813001c110680c020190006d7044070300803400109c110680c0201404c007
  | 7, 2, 10 => 0x68e60101300039141cc80680c020135745070680c0201300039205cc80680c04cc70d05070441a0300804c00571c1a0380456c130005070441a05c0404c00149d5a0680c04c000d05075641a0300804c00141c110680c560130005070680c0bc0804c00149c0c0200e000221085070441a0300806400079c1a02004034130003970440c03c1300042141c1a1900804c0006c507
  | 7, 2, 11 => 0x441a0301358961141c5c0441a0e00804c007068b80101300039141c110300804c001096070440c0201300c42141c111300804c001085070441a0306e1b422141c1a030080381904c0070200e04c0006c42141c110680c3981357c0070680c0395e04c00141c11069570200d04c007044880940804c00141c26068ca02013000507018360300800022141c11068083600006c507
  | 7, 2, 12 => 0x441a0300803403141c11068040006d0885070306e0381300042141c110686e04c6d06c5075101a0380404c00141c110680c398cf04c0070441a0101300165141c1106838020130004f73200c0201331c42141c110680838c000885070441a0300804c0a059c110680c0200059050701836020130001b141c1a020130001b0e45070680c0396304c00141c4a0680c02013000a67
  | 7, 2, 13 => 0x110680c020190598115ac0c020130005070440c1740404c00141c112900c05c130005072141a1d01300034141c5c0441a0305704c007044070300802800141c11068ca04c5e0d05070680c0200e00022149d6a0680c020135a40070441a0300f04c00149c110680c5a013000507030130003410839141c1159c0c020130280070441a0201359800141c110685102013000507
  | 7, 2, 14 => 0x1ec0c0200e04c32141c1a1942f01013000507254250200e04c00141c110680804c160dc5070441a0300804c03149c7b0680e010130005070441a1300804c00149c11068080101302800706808034130001b0e5c1116c0c0201305850706808038130001b149c110680c020190003270441a0300804d6c001c1a0b40e010130005070441a0306700034141c1a0300e04d62000507
  | 7, 2, 15 => 0x440c0206700042141c5c0441a0e80804c0070686e0e00e04c00141cc80680c0201331c5270441a0101305834141c000680c0201804c0060005c0680e0101300181106972010130005070441a5c40804d30001c111ec0c020130c87170441a5c00804c00141c110680c5bc130005070441a1d00008834141c113280804c5e1085070456e0300804c00141c110680c04c005b4507
  | 7, 3, 0 => 0x440c0201d04c00141c110680e04c000dc507044081841300042141c1106883020130585070441a0317504c00141c5c0680c038130003470441a0300804c16139c110685f020131785070441a0300804c005d1c000441a02004064006044a40301703413001c1a03013000340e45270680c0381300173141c1a0306e0381300052704407030080340a001c112545b02013000507
  | 7, 3, 1 => 0x441a03008064000d1c112840c020130005270441a0300804c161a9c110200404c16108507068170101300039141c5c0441a1940404c0070445b0200404c00141c1a03008038130007f72141a0301305834141c1a0380404d770005070683b0ac0804c00141c5c068640300804c0070441a5d80404c00141c110684c02013000a670441a0300804c161a1ca50682b0200d04c007
  | 7, 3, 2 => 0x441a0300804d7a141c11068ca02013178527045790300804c00141c0c02013000420e45270680c0200e05013001c1a0380404c000dc5070001a0e00e04c0014181a5c40e01013000507170110680c020d8001c000680404c000845060440c18c0804c32141c0c3bc0e04c001085070441a1d00804c00141c0c02080174130005070680c3cc0e04c00141c110697801013000507
  | 7, 3, 3 => 0x441a3285704c5e141c5c018360300804c0070440e0101300042141c1a03013000210d05070441a0200404c00139c070680c0200d0003970441a0300819c00149c110680c058220d05070441a0240804c16141c1a0305f038130005070440c0800804c00141c1101c0c094080340070441a0e00819c00141c061880c020130005071700c0200e04c00109c110680c02070058507
  | 7, 3, 4 => 0x441a04c160d01b141c110680c020131ac007018360300f04c00141c1106808010130006a70680c03c1300039141c5c0441a0306e04c6d70001105c0404c00149811068650e0130005070440c0205d04c16141c1a0300804c000e44f72141a0101300034141c110300804c001097b70440c0201d03413001c1106808010130006870441a020130280006dc110688b02013058507
  | 7, 3, 5 => 0x300804c0008442141c1106808000220dc5070680c0201300181141c1a6000804c0006c5070440c0201608842141c070680e010130005070445b0300800022141c1a0300e5fc130005070680c020130017e141c1a0397d010130005070680c0381704c00141c110680c1b8131b44f70441a0200404c16149c110697c020130005070680c0200e04c001c5c11068740200d04c007
  | 7, 3, 6 => 0x680c1680804c16141c1a0300804c030e45070001a0e80e04c0014181a1300804c000e45070441a0300800184141c110680c020130585070441a0100008834141c11030200200d04c0070441a0300804c1660dc11030250201300c5070441a0201300182141c5c0441a010130006d7044150301704c00141c000441a020190001b60440c05c1300034149c110680801070000507
  | 7, 3, 7 => 0x4a41a0300804c00141ca40300e05c130005070441a0304604c00141c1106883020000885070441a4980804c00141c112840c04c0048c5070441a0300800022139c110680e01013000527044081740404c00141c110680404c006145070440c02013028000c9c110680c0201904c1670440804c1606c42141c1116c0804c0006c5070680c0208003413001c112900c04c0010c507
  | 7, 3, 8 => 0x441a0300820819001c1161c0c020130c8507044070680c0200a001c1106813000343585070440c0201300042619c5c0441a1d0130003470441a03008000221a9c1102004000221085070449205c0404c00141c1a0300e05c0d04c0070441a0300856c19001c850680c000220d05070442e0300804c00149c110697c0200d04c0070441a03008000221a1c1a3286402013178507
  | 7, 3, 9 => 0x2501a0300e04c16141c11068080101904c0070680c0380404c00141c110695e010130005072141a04c000d01b141c110680804c0006c6870680c0201300021149c1106808010130005070441a0300805822149c260680c04c000d05070441a328083605e141c11068ca020136245070441a6200404c00141c110683804c001b45070441a020130001b139c1101c0c02017034007
  | 7, 3, 10 => 0x510110680c02019001c1125425020130585070440804c0035842141c110302a04c001085070441a0304603413001c1103013000341a042704425020130018c141c110680804c1606c5270440c020130018b141c1a3280804c5e0e45070441a0301300034629c110683004c000c85070441a0240800022141c1106836030080640070441a020130001b1a9c000441a0b40404c006
  | 7, 3, 11 => 0x441a0306e19c6d141c1106808010000885270680c020130018f141c11068ae030080640070680c2c40803413001c11068000883406c5070441a32c0c04c000d1c110680c0218e0005070441a0302d04c000d1c1106804634130005070440c0205d00022141c113985d010130005072141a0300804c00141c260300804c001085070680c0206700039141c11068081c00006c507
  | 7, 3, 12 => 0x440c0202d04c00109c111ec1a030080640070441a0300864c16141c1a0200404c160e4507170110680c04c160d1c1a0300804cc76485070680c0380403413001c940680e0101300050704408174130001b141c1a0301300034368507068740200e04c00141c1125425118130005070441a6440404c00141c1a0300804c00640507068280300803413001c110300805c1300c507
  | 7, 3, 13 => 0x441a0306e04d97141c110680804c003585270441a0309802013001c110680c0a8130005270441a2e00404c00141c110300804d966545070680c0381357c00141c850680c0200d04c0070680c0200e04c0025dc110680804c006505070680e0101300042141c111ec08010130c8507044080002206c42141c1132c0c02013000427030200200e04c00141c110680c020130587f7
  | 7, 3, 14 => 0x680c0399c04c00141c1106808064130001b7170110680804c000ddc000441a030080001e6170110300804c16109c110699b04c000d05070441a0300804d9a001c5c0445b0300804c007044090201300032141c110680c020130900070680c0381300199141c260680c020130005270680c15cb904c00141c0c02013000423685070680c0381300043141c110699802013000507
  | 7, 3, 15 => 0x441a0300804c161c5c1a0300e0341357c0070680c0201608839141c940680c038000885070680c0200e04c16141c110680c684130005070441a0200404c001fdc150300e05c130005070441a02013001a0141c11068e60100d04c0070441a0101300197141c110699f010130005070680c6781300039141c5c0441a010130003470440c04c000d042141d9d0680c02013000507
  | 7, 4, 0 => 0x447b030080c822141c5c04408010130004270441a0300f04c00139c1125425020000885070682f22c0804c00141c5c2141a030130003470441a1d00404c00141c11030df05c13000507044950940804c00205c11069a4010130005070441a0300804c0068dc11031a2020130005070441a020000881b149c11068b80100d04c007170110688302013001c113bc0404c00108507
  | 7, 4, 1 => 0x447b020130c81b141c110680404c006a0507170110680c02070001c110d80c02013028007000110680c0200d00d81103086020130005070441a0e01300034141c110300d04c000d0427069a70380404c00141c1a0380404c003745070441a01013001a6141c11069a5020040005070680804c1606c39141c1a0300e118130005072501a038130001b141c1a0300804c00368527
  | 7, 4, 2 => 0x170110688b02013001c110680c6a40804c0070441a0200404c001c5c1101c1a03008064007044a40301704c16141c0c2800804c00108507068080100008839141c1a030080380d04c167170110680c000220d1c5c0441a0240804c007068080380404c00141c11068e4020130005070001101c0c0200a00181a0308001013000507018990300804c00141c0c0201704c000e4527
  | 7, 4, 3 => 0x680c0b40e04c000d1c1a6ac0e010130005070441a0200423000141c1a0300e04c004245070441a0301300034299c113285b020131785072141a03013001a8141c5c0441a04c000d01b70440c020130008a141c110300804c00109aa7044380201300042141ca50682b020130585070441a0240f04c00141c110697f010130005070001a0b40e010130018110681701013000507
  | 7, 4, 4 => 0x1281a0300803413001c110687404c00664507068080380403413001c1a0309e0200d04c0076b81a0300804c00141c110305704c001085070441a0200404c00161c11069ad020130005070441a0300804c006b1c1a02013000d60e45070680c0a81300039141c000680e04c000dc5060441a0fc0804c03141cec0680e010130005070441a020130001b1fdc5c0440c02000088427
  | 7, 4, 5 => 0x441a04c000dcd6141c110300804c00108a67068e60380404c00141c110680c03c130005070680c0200e04c00205c11068170100d04c0076c81a0300804c00141c5c0440804c0006c4270441a0317804cf5141c110680404c006c45070441a0e81300034141c110680c02013001b07044a405c0404c00141c1106825118130005070441a6bc0804c00141c110684501013000507
  | 7, 4, 6 => 0x68250380404c00141c1a030980200e04c007068280300404c00141c000380404c001085060441a3280804c5e1a9c1a2e00e010130005070441a1d00804c16141c1a1900c04c000d05070441a5e00404c16141c110680c020130001e70441a0e00804c00149c110680c02013059b370441a1941300037141c0c02013000681083970441a03008000221c5c0c0202d03813000427
  | 7, 4, 7 => 0x441a0305704c00149c110680404c005845070441a0306e04db5141d5a0680c020130005070440c0800804c16141c111580c020130005270441a030d800034141c110680c020130016070441a020130001b1c5c110684c020130005070441a030086d000141c112480824413000507068080002206c39141c1a32c0c020130003970443a0201300042141c1a0200e04c0006c507
  | 7, 4, 8 => 0x441a01013001b5141c5c044950940804c007018360301300034141c1a0302b0a8130005070680c04c000d039141c111940404c00108507044a40301700022141c1a0306e038130005071900c0201300042141c110680c03c0d04c0070680c0208004c16141c5c0680c02013058397170940680c03813001c110680c020130589770680e010130005e141c0c0381300034108507
  | 7, 4, 9 => 0x1a0380404c001498112901704c0006c507030b10800804c00141c110680404c006e45070440c0800e04c00141c1a0200e034130001b70680c0381704c16141c116e01a0300804c0072a81a0240804c00141c11069b7020130005070440c020d800042141ca50682b020000885070441a02013001b6141c11068f702013000507250110680c02019001c5c0447b0300804c327
  | 7, 4, 10 => 0x2141a1d00804c00141c1a02080010130005070441a3280804c5e141c061f00c020130005071701a0200404c000e5cc80680c0200d04cc770441a0200404c0025dc0c02013000420e45070441a6e80404c00141c1a17c0e01013000507044200200404c00141c11068130006d0dc5070441a0e80804c00149c11068e304c000d05070441a0300806400109c110684c0200d04c007
  | 7, 4, 11 => 0x441a33c0404c00141c11020e304c001085070441a030130007e141c110680c6f0130005070441a1940404c00149caa0440c0205d04c0070441a030081c032141c110680c11813058507068640300804c00149c1a0300d04c000d03970440c1b8131b442141c1a0300e04c000d05270680c1b80e03413001c110680c020190003970441a0101300043141c11069bb02013000507
  | 7, 4, 12 => 0x7001a0300804c00141c110689c020130005070441a1d00800022141c11069bf020130005073b81a0ac0804c00141c1a1900c15c130005070440404c001b442141c110680c020d80005270680c2c40804c16141c1106808184130005070682b02013001be141c116f408010130005070680c038ed04c00141c11068830c0130005071281a0301704c00141c1a0381701013000507
  | 7, 4, 13 => 0x1c1a030080380d001c1103020020000885070441a47c1300034141c1a0300e010130585070441a0305736000141c1a030ef038130005070441a3280803413179c920680e01013000507068380201300039141c0c0200d04c001083970441a2740804c00141c110685d01013000507030080381300042149c110300804c002b05070441a0200404c16141c1a0a00c02013058507
  | 7, 4, 14 => 0x2141a0300804c16141c1a03008038130004f70441a70c0404c00141c1a4040804c000e45070441a0306e04c6d149ca41280c05c130005070680c0208000022141c1a39880010130005070441a1180404c00141dc206808010130005071701a03008000220e5c110680404c007045070441a1b83804c6d141c1a3cc0e04c0006c507018360300804c00149c110680c0201300c7f7
  | 7, 4, 15 => 0x441a0319e04c00141c11068080100d04c16706808200130001b141c1a0a008010130005070441a0302b02019001c5c0680804c0006c3970680c0200e04c001d9c110680c020130017b70441a020130009706dc1a2c4080101300050704420020130001b141c111d013000341085070680c03c0e04c00141c11031c4020130005072541a0380404c00141c1a0305704c000e4507
  | 7, 5, 0 => 0x680c0200e04c03141c1a13008038130005070680c0bc0404c00141c11068e6010130585070441a02013179ca141c110680804c007245070441a0300804c16205c1a03804034130005070441a03013028000d1c1a0300804c000e4a670441a031c804c00141c110680404c001b45270441a71c0804c00141dc60680804c007145070680c0381700022141c110681202013000507
  | 7, 5, 1 => 0x734110680c02013001c110680c17c131b45072141a0200404c00141c1a1900c020d80005070441a1301704c00141dcc0680c03813000507044070240804c00141c110680c020190280070441a0300804c0072dc1a0e80804c000e45070441a0303004c00141c5c044a40301704c0070680e05c130001b141c850680c038130005070441a0310504d5f001c110680c0200d000d77
  | 7, 5, 2 => 0x680c0389104c00141d4406809020130005070441a1d01300034149c110300804c0a0004270441a02013745d0141c11069cf02013000507000110680c064000d18110680c118000885070441a020130581b141c5c2941a0ac0804c0070441a0304604c00205c110680e0100d04c0070441a7380804c00141c11068b801013058507068360240804c00141c1a0ac080a813000507
  | 7, 5, 3 => 0x680c020d800039141c110680c020135dcc570680c0200d04c00085c110680c020130018670441a118130001b141c1a0a00c020000885070441a0200404c00205c1106813000370d05072941a0380404c00141c1a03020038130005070440c04c160d042141c1a1940404c000e45070445b0301300034141c117481a0300804c0070680c2c40800022141c110680c7200d04c007
  | 7, 5, 4 => 0x440c0212804c00109c110680c020dc034007068ca0200e04c5e141c110680c75813000507068b80a00404c00141c110680c75413000507068b1020130001b141c110680c094080640070300e05c1300032141c000440c020190004260680c0380400022141c1101c1a030080009770441a2e00c02019001c1a0300804c00750507044a41301704c00141c110680c74c13000507
  | 7, 5, 5 => 0x441a0300804dd9001c110680c04c000d06870680e010130001b141c110680c020190005e72141a0300800022141c110300805c13000a670440804c000dc42141c1103045020130005270441a20c1300034141c1a03008038670005070441a0301300034139c110680c020132e85070441a0200d04c1606dc110680c0201376050706828020130001b141c360300804c0075c507
  | 7, 5, 6 => 0x441a03013000341a9c1a0306e04c6d0e45070441a7700804c00141c1101013000341085070441a02013000d6141c110680c0a8130005070441a3280804ddb141c110680804c007685073201a0380404c00141c5c0441a1d00804c007
  | 8, 0, 0 => 0x110300804c001a04270441a03008620130005082941a0300804c000e45080441a0200456c130005080441a61c0c020130005080441a0300804c0035c508510110680c020130585080440c02013658001085080441a031a7020130005080441a0300804c003745080441a0300804c007405080441a03013000160d0508044560680c020130005080441a0d80c020130585080441a020130003406c508000260680c02013000507
  | 8, 0, 1 => 0x441a03008634130005080440c39808174130005080001a0300804c003685070447b0680c020130585080441a0d808010130005080441a0300858c130005080441a030087741300050800011068080002206c50700011068cb0300804c0070440c0201300016108508000110680c0202d04c0070441a0300857813000508044a40680c020130005280441a0300804c003145085a8110680c0200d04c0080441a0306e04c000d0508
  | 8, 0, 2 => 0x441a0300804d620005080441a0302b0200d04c0080441a0300803413000c580441a0300837013000508170110680c020130003280441a6440c02013000508000110680c04c000d0507044a40680c02013000a680440c02013000424905083201a0300804c000e45080441a0300804c0a0005080440c1b80804c001085085101106808010130005080005c0441a0300804c1670680c020130001b0e45080441a031ab02013000508
  | 8, 0, 3 => 0x441a5c40c020130585080005c0441a0200404c007000110300804c00108507045e00680c020130005080441a2e00c020130005080441a0215b04c0006c5080680c0200e04c001085082941a0302b020130005080441a0300804c0077c5080447b06808010130005080441a0300804c00058528068e80300804c000e4508778110680c020130005080441a0300804d770585080440c02013000426545082501a0300803813000508
  | 8, 0, 4 => 0x19440680c02013000508170110680c020130003480441a0300804c001785080441a0300804c005cc508000110680c034130003470441a0306e020130005280181a0d80c020130005080441a0300804c007885080441a031e1020130005080441a3280c04c000d05080181101c0c020130005080441a1b838020130005080441a0d80c020000885080441a0300803413028008044ec0680c0200d04c0080441a0302502013000508
  | 8, 0, 5 => 0x441a0200404c000dc5082901a0300804c000e45080001106838020130005070441a5c408010130005080001103008034130004270441a2e00c0200d04c0080440c3bc0804c001085080441a0300804c006485080441a030f3020130005080441a0300804c001a0508510110680804c0006c508044ca0300804c001085080441a0200404d770005080441a030e60200d04c0080441a0d80804c0006c5080441a0300804c0065c508
  | 8, 0, 6 => 0x441a030085dc00088508548110680c020130005080005c0441a020130001b70447b0680804c0006c508000110680c15c13000507214110680c04c000d05080441a03008034130005e80680c69c08038130005080441a0300804c006985080005c0441a030080002270441a0305f020130005080447b0680c020000885080441a1d00c020130005080441a0300869013000508044070680c020130585080441a030250200d04c008
  | 8, 0, 7 => 0x441a020135dc0006c508000110683a020130005070441a3280c15c130005080680c02013000160e45080441a5c40c02000088508000000680e010130005060441a0300804c00574508018110680c04c000d05080441a03013000c70d05080441a0300804c0078c5080440706808010130005080441a030085fc130005080001a030080b40e04c0070441a3280c020130005280441a0217d010130005080441a0300805c13000508
  | 8, 0, 8 => 0x441a030084b8130005080001a1900c02013000507018110300804c00108508044620680c020130005080440c02013000c7108508045460300804c001085080441a0300804c006c4508044a40300805c130005080680c1b80804c000e45080441a5c40804c0006c5080441a03045020130005080001a0300e04c000d05070447b0300804c000c8508170110680c0215b04c0083b01a0300803813000508044920680c02013000508
  | 8, 0, 9 => 0x441a03008010130005080000c0200e04c001085070441a0306504c000d0508068b803008038130005080441a0ac25020130005080441a031780201305850817011068360300804c0080441a3f80c02013000508045e70680c020130005080441a0300804c007985080680c3980803813000508045e50680c02013000508000110686501013000507044950680c020130005080441a0300805c0d04c0080680c0201300039790508
  | 8, 0, 10 => 0x441a0300804c0031c528000110680c1b8131b4507044950680c0200d04c0080441a030084b80d04c0080680c0200e04c001785080441a0300804c161085080441a16c0c020130005080441a0300804c00584508044070680804c0006c5080441a031e802013000508000060d80c02013000507068ca1900c020130005080001a0300804c000e4507250110680c020130585080680c0940803813000508171440441a0300804c008
  | 8, 0, 11 => 0x441a0300804c00540508068ca0300804c000e45080441a0300804c007a45080441a0300804c006e4508000110680404c001b4507294110680c020130005080441a030080100d04c0082501106808010130005080441a0300804c0076c5080441a0300804c006d4508170111ec1a0300804c0080441a0300804c160e4508000110680838c130005070440c1940804c00108508018110680c020130005280441a3280c020d8000508
  | 8, 0, 12 => 0x441a0300804c0006c5080441a0200404c000e45080441a2e00c010130005080441a0300804c006645080441a0300804c0010c508044880680c020130005080441a7b00c020130005080441a030130006d0d05080441a0300804d5f0005080441a0200404c001085080441a0300804c007ac5080680c02013000397a85080441a030e6010130005080441a6e80c020130005080001a03008034130003970001a0300803813000527
  | 8, 0, 13 => 0x441a0300817413000508250110680c020000885080441a031f0020130005080441a0300804c007bc5080441a0311c04c000d05080441a0300804c007b85087b4110680c020130005080440c020130006d1085080441a0ec0c02013000508294110680c0200d04c0080680c0200e05c130005080441a0300833c13000508000110687404c000d0507320110680c020130005080441a03065020130005280441a0300867013000508
  | 8, 0, 14 => 0x441a70c0c020130005080441a031f4020130005080441a0200404c00374508320110680c0200d04c0080441a03008034130001b80680c39808200130005080441a0300811813000508250110680804c0006c5080441a0300804c007045080441a0300804c007cc5080441a03008000221085080441a7c80c020130005080441a0302b020130585080441a030080341357c0080441a03008234130005087c4110680c02013000508
  | 8, 0, 15 => 0x441a020130001b0e45080680c0200e034130005080680c0200e010130005080441a0ac08010130005080441a0300804c001b45280441a0300846013000508000110680c04c160d05070181a0300804c000e45080441a020130001b108508044ec0680c020130585080441a03008000220e4508000110680c020130280070441a0300804c0075c5081701101c1a0300804c0082541a03008038130005087d4110680c02013000508
  | 8, 1, 0 => 0x44ec06808010130005080441a030080380d04c008000110300804c161085070441a2e00c020130585080001116c0c020130005077dc110680c02013000508044070680c0201300c5080441a6ac08010130005080441a0300804c00424508044a40680c020130005080441a03017010130005080440c02013000422f0508000000441a030080640060441a031f6020130005080441a030e6020130585080441a03013000320d0508
  | 8, 1, 1 => 0x441a39808010130005080441a0300804d960005080447b0680c020130c85080449506825020130005082941a03008038130005080441a0300804c5e0585082a8110680c04c000d05080441a021fb04c0006c5080680c1940804c000e45080440c021fa04c001085080441a031f902013000508000110680404c000d05070440c02013000321085087e0110680c020130005080441a0302502013058508000110680804c000dc507
  | 8, 1, 2 => 0x2a8110300804c001085080441a0300804c000585080441a0940801013000508000110200404c001085070441a2e00801013000508068b80a00c020130005080441a2640c02013000508000850680c04c000d0507000110680c020130006870441a0300804c0041c508044ca16c0c02013000508044a40680c0200d04c0080441a031fc020130005080001106883020130005070441a0302b020000885080441a020130001b740508
  | 8, 1, 3 => 0x441a0300804c0025c5080441a020130001b714508045fd0680c020130005080441a0306e02013000508000110680c000220d0507000110680902013000507170940441a0300804c0080441a0300804c000c85280441a0200404c001785080440c02013000341085080441a0304c02013000508044ec0680c020000885083201a03008038130005080680c0200e04c0006c508000110680c020130585270441a0ac0804c0006c508
  | 8, 1, 4 => 0x1106808010130005270441a030080341300016800011068130003406c5070441a0300805c13058508068e803008038130005080441a030e7020130005080680c020130006d0e45080001103008174130005077f8110680c020130005080441a030e6020000885080441a3280c020130006a8170110680c02013000428044ec0680804c0006c5080441a0300804c00394508000110688b020130005070441a0300804c00790508
  | 8, 1, 5 => 0x441a3280c020131785080441a03008034130009780441a0300804c003ac508044150680c020130005080441a0300804c000d05280441a0306e0200d04c008044071ec0c020130005080441a3980804c0006c5080441a03025020000885080001103008000221085070441a17c08010130005080441a2e00c020000885080441a0300880013000508170110680c020130003980441a0300804c006545087fc110680c02013000508
  | 8, 1, 6 => 0x441a0300804c00384508044a10680c04c000d05080441a030083b413000508044950680c020130585080441a02017010130005080441a0300804c006305080441a0315b04c000d05080441a0300804c008045080441a0940804c0006c508000110680c0201904c0070441a0300e05c130005080441a0300804d3000050800011020130001b1085070441a030080005e0885080441a2e00804c0006c508044e20680c02013000508
  | 8, 1, 7 => 0x441a0304b020130005080440c0215b04c001085080441a03008034130585080441a80c0c02013000508044a40680c05c130005080441a0300801013058508044950680c118130005080441a030ef02013000508000110680c020000885270441a0d80c04c000d0508044920680801013000508046020680c020130005080441a3280c020130005082901a03008038130005080440c02013000425145080441a020130005e06c508
  | 8, 1, 8 => 0x1125425020130005070441a5040c020130005080680c02013000320e45080441a0300803c13000508044950680801013000508000110680804c0006c5270440c0940804c000c8508170110680c0ac0804c0080001a0300804c160e4507510110680c04c000d0508000940680c038130005070441a03008034134c00080441a3cc0804c0006c5080441a0300804c00810508018110680c020130004e80441a0300804c007a8508
  | 8, 1, 9 => 0x214110680c020130005080441a03205020130005080680c0200e04c00058508045110680c020130005080447b0680c04c000d05080441a0200403413000508294110680c020130585080181106809020130005080441a030130003448c508510110300804c001085080441a3280c0200d04c0080441a0300805c000885080441a0300e010130005080441a1f00c02013000508044360300804c00108508000111ec0c020130c8507
  | 8, 1, 10 => 0x441a03008244130005080441a0300804c1606c508044950680c02000088508044950680c020130008180447b0300804c0010850881c110680c020130005080680c02013000340e45080680c1b808038130005082a81a0300804c000e45080441a02013001e306c508730110680c020130005080441a0201704c0006c5080441a0300856c130005280001a0200404c000e45070005c0441a030130003470441a8180c02013000508
  | 8, 1, 11 => 0x441a03008410130005080441a0300804dee0585080441a5c40c04c000d0508510110680c02013000528018110680c02013000508170110680c0940804c0080441a0300804c007285082941106808010130005080441a03020020130005080680c39c08038130005080441a5180c020130005080005c0440c0201300042717011068b80300804c008320110680c020130585080441a030135dc000d05080441a0d80c02013000528
  | 8, 1, 12 => 0x3201106808010130005080441a0200d04c0006c5080441a0200404c0006c5080441a03208020130005080541a03008038130005080441a03008034135a40080440c020135dc001085080001a03008000220e45070441a3a00c020130585080001a03008038130005070441a1948b02013000508170110680c020130005e80440c0201704c000c85080441a03008010000885080441a0310502013000508044950680804c0006c508
  | 8, 1, 13 => 0x441a031050200d04c008044070680c04c000d05080441a3282b020130005084dc110680c020130005080441a0300804c003585080441a0200440c130005082a81a0302b020130005080441a03008038130585080441a030df020130005080441a0300804c004b05080001a020130001b0e45070441a0300804c00824508018110680c0200d04c0080441a0300803413000c780447b0680c02013000528045710300804c00108508
  | 8, 1, 14 => 0x44070300804c00108508170110680c0201704c008000a50682b020130005070680c0215b04c000e4508044a40680c020130585080441a09c0c02013000508294110680804c0006c5080460b0680c02013000508000112900c05c130005070001a030080380d04c0070441a3a00801013000508828110680c02013000508068ca03008038130005080441a0300846013058508045670680c02013000508294110680c02000088508
  | 8, 1, 15 => 0x5101a0300804c000e45080441a0300804c001b4508320110680804c0006c5080440c1b820020130005083b8110680c020130005080441a0300804c006f85080441a0300804c00458508044070680c0200d000508045670680c0200d04c0083201a0300804c0031c508320110680c020000885080460d0680c020130005080441a030080002206c5080441a0200e010130005080441a0300804c0000c5080441a8300c02013000508
  | 8, 2, 0 => 0x441a03008470130005080181a0300803813000508170110680c0200404c008838110680c020130005080441a03008038000885080441a3280804c001785080441a3a00804c0006c508718110680c020130005080441a0300804c00500508044070680c020130005280001106874020130005070441a0300804dd10005080441a20c0804c000c8508170112541a0300804c008044a406808010130005082a8110680c3980804c008
  | 8, 2, 1 => 0x441a0200404c000585080441a0301300034108508044a40680c020000885080441a0200e04c0006c5083d8110680c020130005080001a03008200130005070441a0320f020130005080441a03008034130006d8250110680c04c000d05080005c0680c020130003970441a4c40c02013000508000110680c020130009770441a0300804c003d45080441a0306e020130585080001103020020130005071ec1a0300804c000e4508
  | 8, 2, 2 => 0x441a4c40c0200d04c0080441a1b80801013000508044a40680804c0006c508000110680c020130585070441a03013000340e45080441a0303802013000508170a50441a0300804c0080680c1b8b102013000508250110300804c001085085101a0302b020130005080441a0306e038130005080680c020135dc000e45080441a030080a8130005080001a0300e05c130005070441a0300804c002f05080680c0201300039368508
  | 8, 2, 3 => 0x1a0a00c02013000507046120680c020130005080441a03008000160885080441a3280c020130585080001a030b1020130005070441a03013001850d0508170c80441a0300804c008170110680c020130001b80440c02013000420e45080441a0300804c00844508000110680c118130005070441a030087e8130005080441a0300804c000c8508046100680c020130005080680c1940803813000508069710300804c000e4508
  | 8, 2, 4 => 0x441a0300804c001085280441a0300804c000d050817011068e80300804c0080441a0306e020000885080441a020130001606c5080441a0300804c0084c50804495068ca020130005080441a0303a020130005080441a03008034130003280001a0300e0101300050701c1a0300804c000e4508250110680c02013000528044070302502013000508000110680c0200d04c167494110300804c00108508000110680801013000507
  | 8, 2, 5 => 0x441a85c0c02013000508045110680c0201305850800011068080100d04c007170110680c0200e04c0080441a03065010130005080441a1b80804c0006c5080441a0300804c000e45280441a0300804c008585080441a32808010130005082904a0680c020130005080441a03008854130005080680c0200e04c001b4508000850680c020130005070441a0302b04c000d05080441a0300804c008505080441a5040c02013058508
  | 8, 2, 6 => 0x110680804c0006c5070441a030e604c000d0508170112901a0300804c00800011068b8010130005070441a4e00c020130005080441a03013588000d05080441a0300804c008685080441a0300804c004405080441a0300803413000348250110683a0201300050800011068e6010130005070440c0ac0804c001085080441a0321902013000508046180680c02013000508044ec0680c04c000d05082a8110680c0200d04c008
  | 8, 2, 7 => 0x440c3980804c001085080441a0300404c001b45080441a020130001b3845080441a0300804c003ec5080441a0300804c005145080441a0302504c000d05080441a0300838c130005080001103013000341085070441a2e00c04c000d05080441a3280c02000088508044070300805c13000508018110680c02013058508044e20680804c0006c5080441a0300804cc7058508044ec0300804c001085080461b0680c02013000508
  | 8, 2, 8 => 0x440c0940804c001085080441a0200404c0031c508044b80300804c00108508044a10680c020130005080001106808034130001b70441a02004244130005080680c0200e04c000c85080441a0300815c130005080441a0300804c00870508044a40684c020130005082501a0300804c000e45080441a030130005e0d05080441a3280804c0006c5080441a030084f4130005080001a03008038130585070441a0302b02013000528
  | 8, 2, 9 => 0x170110680c1b80804c0080004a0680c020130005070001a0200e0101300050787c110680c02013000508000110680c04c000d05270441a3a0ca020130005080440c020130005e1085080441a1d00c04c000d05080680c02013000398785080461d0680c020130005080441a03065020130585084dc110680c020130585080447b0680c02070000508170110680c020130001680680c02013000420e4508018110680801013000508
  | 8, 2, 10 => 0x441a19408010130005080441a0301704c000d05080441a5300c020130005080441a0302502013000528000110300804c001085270441a2e00c020130005280441a030080b4130005080680c0200e04c000d05080441a03013000346a05080441a0306e020130004f80440c0201300068108508000110681701013000507254260680c020130005082a81a03008038130005080441a0300804c0051c5080001a0302f02013000507
  | 8, 2, 11 => 0x441a0b80c020130005080441a03127020130005080440c0201704c001085080441a0300804c003685080001a0300803800088507000110680c03c13000507018110680804c0006c5080441a0300804c6d0585080441a02013000c706c5080441a0300804c001785280001101c1a030080340070447b0680c02013000508018110680c020000885080441a0300804c0048c5080441a03008000c70885080441a0d80c0200d04c008
  | 8, 2, 12 => 0x441a0200404c001b45080441a0300404c000d0508000c80680c0201331c5070441a0300804c163d45083b81106808010130005080441a0300804c000dc508000110680c0201300c507000110684c0201300050717011068ca0300804c0080447b0680c0200d04c0080001a0200e04c0006c5070441a0306e020131b4508044950680c04c000d05080693803008038130005080441a0300804c16500508294110680c0a813000508
  | 8, 2, 13 => 0x441a03008034135dc0080680c0200e56c130005080441a0300805c130005280441a03013000345845080441a0306e020670005080441a1940804c0006c5080001a03013000340e4507044950300804c001085080441a0300804c008845080441a020130001b3585080001a0306e03813000507018110300804c000c8508510c80680c020130005080441a0300d04c000d05083b01a0300804c000e4508880110680c02013000508
  | 8, 2, 14 => 0x441a3980838c1300050800011068ca020131785070680c0940804c000e4508294110680c04c000d05080441a8880c020130005080441a0300804c006245080000c02013000420e4507068b80300804c000e45080441a1d00804c000d05080441a030651b8130005080441a030085f4130005080441a5c40c0200d04c0080440c0200d04c001085080440c0200404c001085080680c3980804c000e45080441a20c0c02013000508
  | 8, 2, 15 => 0x46230680c020130005080441a020130006d06c5080441a030130003406c5080680c0202d03813000508170060441a0300804c008170110680c02013000c78294110300804c001085080441a03013000346645080441a0308b020130005080680c020130005e0e4508044950680c020130005280441a030080006d0885085101a03008038130005080441a03009020130005080441a0300804c005945080441a0300804c32058508
  | 8, 3, 0 => 0x718110680804c0006c5080441a5c80c020130005080441a8940c020130005080447b0680c020130007180441a020137440006c5080001a0300804c000e45270680c1942f020130005080441a0200404c000c85081ec1a0300803813000508890110680c020130005082a8110680c02013058508018110680c03c130005080441a0300804c001a04280441a0300801013000528320110680c04c000d0508000110680801013058507
  | 8, 3, 1 => 0x441a03178020130005080441a0300e04c000d05082a81106808010130005080680c0201704c000e4508170110680c1940804c0080680c0200e04d77000508294110680c020130005280441a5d80c02013000508000110680e01013000507320110300804c001085080441a3a00c04c000d05080440c020130001b1085080441a0306e04c001b45080441a0300804c160d05080441a8980c020130005080005c0680c0200e04c007
  | 8, 3, 2 => 0x441a0300804c001085080441a0300804c008a4508000110680804c1606c5070441a0300804c164d85088a0110680c020130005080441a03008000320885080441a0300804c16440508250110680c02013000508069710300803813000508044070680c020130007f80441a0200404c000d0508044e80300804c001085080001a0300804c000845070441a0300804c0089c5080441a0306302013000508000110680c02016088507
  | 8, 3, 3 => 0x1c1a0300803813000508250110680c0200d04c0080441a0322c020130005080001106808010000885070441a0300804c008ac508000110300805c130005272541a0300804c000e45082141a0300804c000d05080441a0300804c008785080441a020130003206c508044950302502013000508044a40680c04c000d05080462a0680c02013000508320110680c020130005280440c0200e04c001085080441a0300804c0006c528
  | 8, 3, 4 => 0x110680c0a8130005070441a0300804c006145082a8110680804c0006c5085a8110680c020130005080441a03008034130004288b4110680c020130005080441a03008000220d05080680c0200d04c000e4508044a40300804c001085080680c0200404c000e4508170110680c020130006d8018aa0680c020130005080441a0300856c130585080441a3a00c02013000528494110680c020130005082a8110680c02000088508
  | 8, 3, 5 => 0x441a03008034130003980441a030087ec130005080441a0300803813000528000110680804c00358507
  | 9, 0, 0 => 0x441a0300804c0006c508294110680c020130005080001a0300804c000e45070441a03008034130005080441a0300801013000508044950680c020130005080441a0300805c13000508000110680c020130005270441a0300804c001785080441a0302502013000508000110300804c001085070441a2e00c020130005080441a030e602013000508000110680c04c000d0507044ec0680c020130005080441a0302b02013000508
  | 9, 0, 1 => 0x441a0300804c000c8508000110680c020130585070441a0300804c001b45080441a03065020130005080001a0300803813000507018110680c020130005080441a0300804c0031c508000110680c0200d04c0070441a3280c02013000508000110680c020130005070441a0306e020130005080441a0300804c00058508044a40680c020130005080441a03008038130005080441a3a00c02013000508320110680c02013000508
  | 9, 0, 2 => 0x441a0300804c000e45080441a0300804c00108508250110680c02013000508044070680c020130005080441a5c40c020130005080441a0300804d770005080005c0441a0300804c0070447b0680c02013000508510110680c020130005080441a0d80c020130005080441a0300856c13000508000110680804c0006c507000110680c020000885070441a0300804c000d05082a8110680c02013000508000110680801013000507
  | 10, 0, 0 => 0x110680c02013000507
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 34
  | 4 => 44
  | 5 => 54
  | 6 => 64
  | 7 => 74
  | 8 => 84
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
  | 0, 0 => 0xfffaebfffdbffffff5d7fffff5ffffffffffdb497fffffffffff503ffb7f5ffeda4bfffafe7ffffa81544b28aa3fc012d05653f880fc055da6baae59ff797d4d7c3bf95ffffd75fffedffffffaebfffffafea89651546d8025a0aca7f101a80abbcf755cf3fef2fb9ef877f3bf
  | 0, 1 => 0xaf25fc579b61097cabf9fc7c6a05792fe00092004be55fc48042503fffffffffffffacdd65dbfdfd7ff47f28fa3ff81fd07e53ff80ff0af25fc579b61097cabf9fc7c6a07fe410bff4949759a000b7fbd003e8fe51f46da03fa0fca7ff01a815e4bf8af3fc712f957f3f8f8fcc
  | 0, 2 => 0xaf0020578921097c8041fc7c2005510c22a8c30043411841e203103ffb7f5ffeda4bfffafe7ffffa81ff9042ffd25256fb00836232000ccb2cae65c96dcb275964ee6f5ffd16ca3e8db407f41594ffe03503fffffe0049003ffffffa40212815e4bf8af3fc712f957f3f8f8fcc
  | 0, 3 => 0xffedfd7ffb692b7dabf9b1194a000028a00012000a6453448040503ff2085ffa4a4bedf0107bffe800abb4d755cb3fed26a92e876f2bf05c06b82e003f017c0d6003f807ffe410bff49497ffe020ffffd003ffebaffff6fffacdd65dbfdfd7fffdbfafff6d256fb57f36232940
  | 0, 4 => 0xff08207f89290ffc8041fffc2007fffda80092007ffffb448042503e82001f424a03fa00007ff00801ffbcf7ffdf7ffd66a92edfef6bfffffff8012400ffffffe90084a019a69a8cd1b491a6c534d88c850143680fffb6ffda0d501dbfded7fff9042ffd2525fff8083ffff400
  | 0, 5 => 0xefb7fe8012400dfefffe90084a07fe410abc49087ffe020fe3e1003ffffffffffffedf6afe6c465281ff9042ffd2525fff8083ffff400fa3f940012400fe83f2890004a05792fe2a8ff004be55fcfe243f02a8965154698021a0aca0f101a81fe7ff80024801ff97ff12010940
  | 0, 6 => 0x55da6baae01ff697d4d603bf81fffe41080000007ffe02048040002bc96d15e6d8425f2ada7f1f1a80a1b40750c038ed06a80c0707033ffda6bffedbffeb354976ff7b5faae41095708493cbe020e1dfc00000480a00125b520950193b9ad7f5e4b68af3fc212f956d3f8f8fc0
  | 0, 7 => 0xffffffffffffffffffffffffffffffffffffdb495bed5fcd88ca503ffffffffeda4bacdd65dbfdf801fffffffff6d25fffffff6232940ffc8217d09280fffc041ffc82007d1fca2a8ff007f41f94fe203f00000001ffb6ffc0000005bfded7ff47f28fa3ff81fd07e53ff80ff0
  | 0, 8 => 0xffc8217fe9292fffc041ffffa005792da2bcff084be55b4fe3e3f03be0081df248437fb0107fbfa801fff5d7fffb7ffd66eb2edfefebf50ffdfa876def6837fbe0383dff801bef400b6b68001fdf00002fffffffffffeda4bfffffffffffa80abbcf755cf3fef2fb9ef877f3bf
  | 0, 9 => 0xfffffffffffff201000121110007ffffffffdb49100800090888003ff2085ffa4a4adf60107f5f4801f45b28fa3fd01fd05653ff80fc0efb2eaf7ddb7ddfef5d7fefef5ffff6fe80092007fff5fc4804250000df7a005b5b4532fffa40217fffff5d7fffb7ffd66eb2edfefebf
  | 0, 10 => 0xaf25fc579fe3897cabf9fc7c7e67fef18bff7de97ffee30ffffdec15779eeab9e7fde5f535f0efe57ffff5d7fffb7ffd66eb2edfefebfff3ffc0012400ffcbff890084a07fe410bff4949100800090888003e8b651f47fa03fa0aca7ff01f81ffffffffffffe40200024222000
  | 0, 11 => 0xfffffffffffffffffffffffffffa80f081403ce03c00e10e1c00ec3ff2085ffa4a4adf60107f5f48000000000000001bfdfffdbdddfffffc8217fe9292fffc041ffffa005792fe00092004be55fc48042503ffffffffffffedf6afe7f5f5f99ffdb6affffd2440200024222000
  | 0, 12 => 0xccb2cae65c96dcb275964ee6f5faa8d3415400fc34a4a6801de00f3bedffbdf7fdf77fbfffffbfbfffffffff0024801ffffffd2010940ffde7bffefbfffffdcf7ffffbdffffd75f32e4b6ffffaeb6f777afea8de51547fd025a0fca7f101fe1ffffffffffffffffffff6232940
  | 0, 13 => 0xaf25b4001240097cab6890084a07ffffffffffffffffffffffffffc1411e00a1e0e045223c700f07195e4bf8af3fc712f957f3f8f8fccfffffffffffffeb375976ff7f5ffffffffffffff900800090888003e8fe500bc90fffa0fca240df29fffffffffffffe4027f7e4222bff
  | 0, 14 => 0x7fedbff48254076ff7b5ffff6febffdb49100800090888002bf87bf5fe18fe1ff8f78f1ff89ff5ff2ffafff8ffd6fe5fff87ff3fffaebfffdbffeb375976ff7f5ffd1fca3e8ffe07f41f94ffe03fc3ff79efffbeffc80400048444001992495cc992db964a92c9dcd6bf
  | 0, 15 => 0xfffaebfffdbff20100012111000286d01d5700ffb41aa0301dbc0ffffefbffff7fffacdd65dbfdfd7fff9042ffd2525fff80836232000ffde7bffefbfffffdcf7ffffbdfa80f081403ce03c00e10e1c00ec3becbab99725b77fbd75b7bbbd7e0a08f0050f07022911e3807838c
  | 1, 0 => 0xff3fb40012400ffcbf6890084a07fe410bff49497ffe020ffffd003fffffea1c971fffffffa4e2f2e7ff9042ffd2525fff8083ffff400ffffb57ffffd2fffff69ffffff87fff7dffffdfffdbfefbf7fffefffffed5fffff4880400048444001ffffff00248016fb57f12010940
  | 1, 1 => 0xfffffffffffffb7d8041b1190005792fe14392e3cbe55fc49c5e5cf772085bba424bedf01073ffe801996595ccb92db964eb2c9dcdebfea3794751ff40de83f29fec07f8001bef400b6b68001fdf00002ffffcfff00049003ff2ffe24021281ffff6afff6d25ffffed3ffffd40
  | 1, 2 => 0x14c8a6890080a05572cbeabff03cb5b597fe21ff0ffffed5fffff4bffffda7fffffe1ffffffaf3fc71ffffffff8f8fcc55de7baae79ff797dcf7c3bf9dffff6dabffff497fff5b4ffffff02a8000154248025a00007f100801ff7ffd0024801ffdfffd2010940
  | 1, 3 => 0xffffff8012400ffdbff890084a07fffffc0092007ffffff48042503e8fe51f47ff03fa0fca7ff01fe1f47f28aa36c01fd07e53f880d40ffffb57ffffd2201000121110002aef3dea851003cbee7b56241403ff20859920003fff01037bba801fffffffffffffffffffffffffff
  | 1, 4 => 0xfffaebfffdbffeb375976ff7f5ffff6febffff5d100800090888003fffffff47ff03fffffffff21fe1ffdbfaffffd75fffd7f3fffffccfffffffffffffffffffffffffffd790742bced1c41810c8b63a3a33ff688fffa4f5ffff511ffffe8675e6ffd00248012f97ffd2010940
  | 1, 5 => 0xffc821000496dfffc040900815ffffffffffffffffdbfdffffbffffe8ea01f476f03a80d405bf01d60006fbd002dada904ff7c0505bffffffb50012400fffff6890084a07fffffffffffffffffffd88ca503fffffeabdf7fffffffff4eff7ffffdb6affffd25fffd6d3fffffc0
  | 1, 6 => 0x50da4ba8601ef6835496038381fffe410bff49497ffe020ffffd002a8596b543adb61a072d8f100f7f5e4bf8aa36c012f957f3f890d40ffffffffffffffffffffffffffffffd75c008000759bacb00002003fffffe0049003ffffffa40212815e2445af126ab2f9288ff8f8433
  | 1, 7 => 0xfffaebfff9292ffff5d7ffffe007f96fe00092007fe55fc48042502bc96d000490025f2ada24021280004bb8002d85000057700000bccfffaebfffdbffeb375976ff7f5faaef3dd573cffbcbee7be1dfcefebc97f000490025f2afe24021281fe7ff8ff3fff1ff97ff3fff8ffc
  | 1, 8 => 0x55de7b8002000797dcf6800808002e035d5700ff80be06b01dfc0fd5779eeab9e7fda4d525d0ede57e0b80d705c007e02f81ac007f00f1048017fedbff20100016ff7b5ffd7dc3febc3e3f75bb871fe1f1cfff79efffbeffffff73dffffef7fffb4d7ffdb7fffffa9afffff6bf
  | 1, 9 => 0xaf25fc579fe3897cabf9b0184a07ffffffffffffffdbfdffffbffffff2085ffa4a4bff60107fff48000bef6a05edaa402ffed0007fbf00000000000000dfec040deeea007ffffffffffffffffffffffffffc03000fffb6ffc00d001dbfded7fffffff55efbfffffffffa77fbff
  | 1, 10 => 0x51400024000000a2800000a0028034014001c00a4068001e0033e8fe51f47ff03fa0fca7ff01fe1f41095fa1255bfd0012fff8040f50eddd2876caa6836bb80383de67ffffffffffff900800090888000000000000000120950193b9ad7fff9042ffd252440200024222000
  | 1, 11 => 0xffedfd7fffebafffebf9fffffe62af4d29578a493cbf1a4e1dfe100001040001e00040020870000701bbf5d7ddfb3fff6febaf9fffebffffffffffffff31588f1a1190800000002bc6d1c0000000b63a1a33fffffffffffffffffffffffffff996595ccb92db964eb2c9dcdebf
  | 1, 12 => 0xefb7fee65ed6ddfefffedeeeffffffffffffffffdbed5fcfebebf30412004208020880400000404001f47f28aa34c01fd07e517880d40fa3f947d1ffc0b682b29fd407e07fe435fff495ffffe06bffffd03c1700840b8004805f010000fe000abbcf755cf3fef2fb9ef877f3bf
  | 1, 13 => 0xaf37fed79ff7d97cbffffc7c7ffffffffea8ff007fffffffe243f02bc11e15e3e8e25f223c7f1f0f19ffffffffffffffff8083ffff40005002002810101148041c03c0005792fe2bcff084be55fcfe3e3f0143680ea1927bda0d50180e0e57ffd7fbdfebffdbff4ff7fffcdfff
  | 1, 14 => 0xaa2594551fe009682b29fc407e07fffffebcdb087fffffffe3e3502a8861154618021a08c20f1018800a08f0000400022911e10010100afe5ffd7ffe3f97febfffc7ffe7d792da2a8ff004be55b4fe243f03fffffea1c971fffffffa4e2f2e7ffffffffffffe402000242222bf
  | 1, 15 => 0x5d26b82e017f017d4d6003f81fff5d657faedf6ffd3acbfff37affff2085ffa4a4bfff0107fffe801ffd34afff2d25fffc693ffffc4005f7ff82f6d7f017fffe003fdffd792fe2bcff1c4be55fcfe3e3503ffffffffffffeda4aca6c445281f47f2dfa3ff8bfd07e5fff80ff3
  | 2, 0 => 0xaa37ded51ef6d8683fbe3c407ffffe435fff495f900800090888003ffffffffffffffffffffffffffffffffffffffff6fb0083fafa400aa259400124009682b2890004a0665965732e4b6eff7aeb6f777affe8fe51ffffffffa0fca7ffdfffffe7f68ff3ffa1ff97ed3fff8ff0
  | 2, 1 => 0xaf25fc551a60097cabf8bc486a07fffffd57befffffffffe9dfeffd43680ea18071da0d50180e0e067544100aa304010d042007880c00ffc8217fe9292201000121110000000003be6dbe8000000b77b5afc0000000000000000000000000015e4bf8af3fc712f957f3f8f8fcc
  | 2, 2 => 0xfa3f94551fe00fe83f29fc407e00010c20008200000118400002102bc97f15e7f8e25f2afe7f1f1f99ffffff0024801ffffffd201094005c06b82e497f017c0d6003f95ffd1fca3e8ffe07f41f94ffe03fc3ffa695ffe5a4bfff8d27ffff881540000aa104010d000007880400
  | 2, 3 => 0xfaff957d7ffc2feb7f29ffc3ff87d1fca3e8fff6ff41f94ffe03ffd43680ea180209a0d50180e0e001b9f597dcf93dfd66eb2c9fcfebf05c06902e003a017c0d0003f8067d1fca3e8ffe07f41f94ffe03fc000df7a005b5b4000fef800017ffdd679deeb9edb9f4ef3cfdcdeff
  | 2, 4 => 0xff3ffc7f9fff8ffcbff9fffc7fe7d7fcbfebffe3ff5bf97ffe1ffcffffffe005b5b7ffffffa40217fe006fbd00248000007f7c000094050c8012860082683400003838002aef3dd573cffbcbee7be1dfcefc1701ae0b800fd25f53580afe07fff9042ffd2525fff8083ffff400
  | 2, 5 => 0xffc8217fe9292fffc041ffffa007fffffffffffffdbfefbf7fffefc00df7a005b5b4000fef800017fea93cb5548f3daf24b96f874d3bfffc8217fe9292fffc041fd7d2007d1fca3e8ff407f41f94ffe03f03fffffea049703ffffffa4e212e1fffffffffffffd66ff7edfeffff
  | 2, 6 => 0xffffffd51a600ffffffebc486a05510c20008200434118408002103fffffe01c901fffffffa402f2860b00d5058007a02d81ac007d00ffa3f94751ff40fe83f29fec07f87d16ca2a8ff007f41594fe203f03ffffffffffffffedfeffffdfffff47f28fa3ff81d406a02df80eb0
  | 2, 7 => 0xaf25fc579fe3897cabf9fc7c7e67fffffc4192417ffffff4884a50336dbeb9b7e5f76dbf7df3bfbf7f996595ccb92db964eb2c9dcdebf55de7baae79ff797dcf7c3bf9dfffe410bff49497ffe020ffffd00000000000000037fb73db7bbaf7ffe7ff8fa3ff81ff97ff3ff90ff0
  | 2, 8 => 0x55de7baae79ff31588f1c13d1c67d1fef7e8fff6ff41fdfffe03ffc00de50005b500000fca000017e1ffffffccbdadbffffffdbdddfff50da03a8601c768354060383819d792fe2bcff1c4be55b4fe3e3f03e8fe51f47ff03fa0fca7ff01fe1544308aa30c010d046107880c40
  | 2, 9 => 0xdfefffedeeefffa86d0094300e1341aa0001c1c0c01701ae0b800fc05f035800fe01ffffffffffffffffb7ff3fffaffc0000007f8dbf800000016ff435e5792fe2bcff1c4be55fcfe3e3f33ff2085ffa4a4bfff0107ff64800006fbd002dada0007f7c0000bff
  | 2, 10 => 0xfa3f947d1ffc0fe83f29ffc07f85792fe2bfff1fcbe55fcfe3fff3fffffffffffffc80400048444000669862334652469b10c362321000000000000000dfef5d6deeef5ffffffffe8db407ffffffffe4350143692ea1807bda0d52580e0e07e002405000028a000280c0000033
  | 2, 11 => 0xaf25fc579fe3883021916c747465792fe2bcff1c4be4020fe3e10015779ee891a5b5e5f73db0aba77fffffffffffffe402012e422200fddfefbeeff9fffb7fdf7cffffdfffffffd4392417ffffff49c5e503fffffe00490b7ffffffa402129f5e4bf8af3fc712f957f3f8b0fc0
  | 2, 12 => 0xfffffffffffffffff5d7fffff5faae435d57085fbcbe06be1dfc03fffffffffffffcc5623c784f4718669a6a3346d2469b14d36232140af25fc579fe389682b29fc507e02aef3dd573cffbcbee7be1dfcefd43680ea18071da0d50180e0e067ffffffffffffe402396e42223bf
  | 2, 13 => 0xaf25fc579fe3897cabf9fc7c7e67fe410bff49497ffe020ffffd00143680ea000701a0d50180e00061ffdbfaffffd75d66c322dfefe8cffc8217fe9292fffd447ffffa19fffffffffffffffffffffffffffffffffe0049003acdd65800010015e4bfdaf3fc7b2f957fff8f8fcf
  | 2, 14 => 0xfffffffffffff797dcf7e3bf9dfff9fda3fcffe87fe5fb4fffe3fc2bc97f15e7fdf65f2afe7f1f1ffe00000000000002990081201000000000028601c700000000383819ff9ffe3fcfffc7fe5ffcfffe3ff3ffffffffffffffa4fca7ff45fe1f47f28fa3ff81fd07e53ff80ff0
  | 2, 15 => 0xaf20e8579da3897ca1d1fc7c7460000003ff6dff8000000b7fbdaffffffffffffffeda4aca7f545f81f47f28fa3ff81fd07e53ff80ff0fffffffffffff2012bb921115e62aef3dd573cffbcbee7be1dfceffff2085ffa4a4bfff0107fffe8015e4bf8af3fc712f957f3f8f8fcc
  | 3, 0 => 0xffde7bffefbfffffdcf7ffffbdffffffffffffff9009f949088afc3ffffffffffffda0d501c8e4e066669a6a3346d2469b14d36232140fffffffffffffa692309311142002e035c14001c00be06b001e0030000001ffb6ffc0000005b5d4d195fcbff00248012ffd7fd2010940
  | 3, 1 => 0x7fedbff00000016ff7b5fe659e7732e6b6e593bcf27737bfe3493e11a7e0e24d2a7c731f1f18000095000005a000012c000000f0037de8016d6d0002bb800005e67fed11fff49eb900800090888002bf87bf5fe18fe1ff8f78f1ff89f5e4bf8052f8712f957f3a078bcc
  | 3, 2 => 0xfafb87fd787c7eeb770e3fc3e39aaffffd57beffbcbffffe1dfeffc00596a001a5b400072d8000077e000095000005a000012c000000feeb3cee65cd6dcfa779e5ee6f7f8000002a84100000000016201003fefffbff7fff7ffbfffffffbffe000000ffdb7a40000002dfef6b0
  | 3, 3 => 0xaf0020000000097c804090080005792fe3ffffffcbe55fcfffffffffffffe0049003ffffffa40212815c4bb8ae3fc512f05773f8c8fccfaff97fd1ffc0feb7f2fffc07f87fffdabffffe9759ba80b7fbfac1406800a000701a0050000e00061f47f28fa3ff81fd05653ff80fc0
  | 3, 4 => 0xffffffaaf7dfffffffffd3bfdff806001c030003801a0030001c00fbadf7b997b5b77e9fefb7b9bfff5e4bf88c3d8512f957f1b8d8fccfffffffffffff201000121110007fe410bff49497ffe020ffffd002bc97f1547f8025f2afe7f121f81546f28aa3de810d07e507880ff0
  | 3, 5 => 0xfa3f947d1ffc0fe83f29ffc07f87fffffc0092a2fffffff480425cfe8fe51f47ff03fa9fcbfff0bfe7ffffffffffffe402280e4222033eeb7def75ff6ddfa7fbffee6ffffffffffffffff9009fdf9088a50000000000000037fbfffb7bbbffea1b4070000000d06a80c0000000
  | 3, 6 => 0xfa3f947d1ffc0fe83f29ffc06a002e035c17000900be06b001fc0011659ea8b1e5f565b73df0afa77f996595ccb92db964eb2c9dcdebfffe9a57ff9692201000121110007fffffc0092007ffffff494565cd5479e0aa1e7e1e5273c70ef0779ffffffffffffe40246124222840
  | 3, 7 => 0xfa3f947d1ffc0fe83f29ffc07f8000000017001f8000000001bc03fffb6d5ffeda4bfffada7ffffa815e4bf8ae3fc512f957f3f8d8fccfa3f947d1ffc0fe83f29ffc07f87f9ffe2bcff1c7fe5ffcfe3e3f30000000000000120950180a0a0660000000000001bfdfed1bdddff0
  | 3, 8 => 0xfa3f947d1ffc0fe83f29fd407e07fffffc17921ffffffff481fe53c1701ae000000005f03580020001ff9042ffd2525fff8083ffff400ff2dfc7f9feb8ffcabf9fffc7e67ff6da80092007fff5b448042502bc97f15e7f8e045223c780f0719ffffff0024801ffffffd2010940
  | 3, 9 => 0xfa3f947d7ffc7fe83f29ffc3ff9fd3fcabe9ffe17f49f94ffe0bfc000000000000037fbfffb7bbba81ffffffffffffffffffffffffffffffffffffffff2010a2921110a000000000000000000000000000005721ae2b802fc85f035804fe01f5e4bf8af3fc712f957f3f8f8fcc
  | 3, 10 => 0x496d0000000000015fd792fe2bcff1c4be55fcfe3e3f32bc97f15e7f8e25f2afe7f1f1f98000000ffdb5740000002dfef68caf25fc579fe3897cabf9fc7c7e600000000000006ff75fc6f777f315779eeab9e7fde5f73df0efe77e0b80d705c007e02f81ac007f00f
  | 3, 11 => 0x3fbe00005fffffffff77fefffffffffefffffff72fb6bb97e7b7ec9f6df3f9bf7ff47f28fa3ff81fd07e53ff80ff055de312ae79d2797dc61c3bf9d802e035c17001f80ac068001e8033fffffffffffffacdd65dbfdfd7eabbeff55cfbfef2fbdff877f3ff
  | 3, 12 => 0xfffffffffffffffffffffffffff8000000cd0949000000090888003ffffffffffffffff73dffffef7e00000055cb3fe0000002876f2bffffffffffffff217c0d7213f807800000000000043411840e203103ffffff5e7f8e3ffffffff1f1f99fffffffffffffffffffffffffff
  | 3, 13 => 0x4ee6b5ffffffffffffffd3491849ea8b103fffffffe7ffe3ffffffffff1ff9ffffffffffffffffffffffffffffa3f947d1ffc07801c21e3801d80000003ff49490000000b7fbd0015779eeab9e7fde0470870e44761f47f28fa3ff81fd07e536200940
  | 3, 14 => 0xffffffffffffffffffffffd97f87ffffffffffffffffffffffffffffffffea05f703fffffff4e217e1fffffffffffffffffffffffffff55de7baae79ff797c041c3bf8007fffffffffffffffe020d88c8003fffffffd7ffb7fffffffffbbfffff9042ffd2525fd20003ffa2400
  | 3, 15 => 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffff79eeab9e7fffff73df4efe77fffffffffffffffd20003ffa2400cdf2ebe6fc97fcb7f5d64efff5fe65bef732f6b6e593fdf27737fffffffffffffffffa4fca6c445281fffffffffffffffffffffafafcc
  | 4, 0 => 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffe8fe50a05f703fa0fca74e017e0028042014002400b00800032000ffffffaaf7dfffffffffd3bfdfffffffffffffffffffffffffffffd5779ee0a1e0e1e5f73df00f0719b07d20d83f381f407a439f80fb0
  | 4, 1 => 0xfa3f94641ed40fe83f28dec07f87ffffffffffe97ffffffffffffc3ff79efffaca4bfff73dffffea01ff904255c2125fff8083a77f000ffffffffffffffffffffffffffffffffffffffffffffffff9dfeffd5779eeab9e7fde5f73de0464201f43c20fa1f781fd03843ff807b0
  | 4, 2 => 0xfffffffd1ffc0fffffffffc87f8110082088030002401041800010377fbef997a5b7edff7db3bbbf7fffffffffffffef023843c7223b00000000000000016c0d6002e807ffe63cbff7d5d7ffe478ffffde33ffffffffffffde5f73de8464201fffffaffffff5ffffff3ffffffc
  | 4, 3 => 0xffffffffffffffffffffffffea00000003e86de00000000b7e01ac3fffbeffffefffffff7dffffff7eab98f255cf174f2f91e3877f38cffffffffffffffffebf9fffffe67fe410bff49493cbe020f1dfc003e8fe51f47ff03fa00007ff00801ffff6afa3ff81ffffed3ff90ff0
  | 4, 4 => 0x55de7ba8079c0797dcf7c3881d87f44003fa49407fd2000fff35003fffffffffffffffffffffffffffffffff052f871fffffffa078bccffedfd579fe38fffebf9fc7c7e67f5fef732f6b6ffd3fdf6f737ffd402000a004201e0000070e00001ffffffefbfefbffffffffdfdfff
  | 4, 5 => 0x3fffffeabcd24bfffffff4eff281f47500fa3b781fd06a03ff80eb0fffffffffffff797c041e3bf8007fffffffffffffffffb4ffffffc15779eeab8c249e5f73df0efe201ffffffffffd75ffffffffffffcc
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfff0c27ffc124ffff185fffff157ffffffff00007ffffffffffc003ff03f1ff800030f807e01988000000000003fc000000003f000fc00000000000000381c001c19d8007ff8613ffe09261f18c2033138a800000000000000000007e000000001c7300071b670398e7833b195
  | 0, 1 => 0xf00fc078000003c01f9f87c00007807e000000001e00fc00000003fffffffffffff0c8c6101989c55e07e00f03ff81f807c03ff00ff00f00fc078000003c01f800600007fe0003ff0000619000003310003c0fc01e000003f00f807fe000001e01f80f3fc7007803f3f0f8fcc
  | 0, 2 => 0xf0000078000003c0001f87c0007ff8e33ffe39263f19c61f3139abff03f1ff80003fff07e7fffe001ff8000ffc000007800000000000ccb0c2665c124c32318406627157800003c000007e00000ffc00003fffffe0000003ffffff80000000000000003fc000000003f038fc0
  | 0, 3 => 0xf00fc078000003c01f8000000000079ec001f6d9e6e73dfccec757ff0001ff80003ecf00071ffe0000000000000000000000000000000fc0ff87e003f03fc1fe007f807ffe0003ff00007ffe000ffffc003ffc309fff04930c8c6101989c55ff81f8ffc000007803f00000000
  | 0, 4 => 0xff00007f80000ffc0001fffc0007fff8000000007ffff0000000003c00001e000003f000007fe00001ff9c73ffc71b786400000cc4000fff0fe0000000c3e31fc000000019a79eccd1f6d9e6e73dfccec757c3fc0fffffffff0ff81fffffffe1e00000f0000077b8003f3fb000
  | 0, 5 => 0xcfb0fe0000000c3e31fc00000007fe00003c00007ffe000fc3e0003ffffffffffffc0f007e00000001ff8000ffc000187c00000cc4000f03f000000000fc03e00000000007807e000ff0001e00fcfc003f03fffffffffffff1f8fff8f989ffffe7ff80000001ff87ff00000000
  | 0, 6 => 0xffffffffe01ffffffffe07ff81fffe00000000007ffe000000000003c00001e000000f00007e1f0001e1fe07f0c038ff87fc0c0f07033ffc0007fe0000c320000066200000000000000001c0e000e0cec00000fc0e007fffff0ff81fffffffe000000003fc000000003f038fc0
  | 0, 7 => 0xf03f00781ffc0fc1fe01ff9dff87ffffffff000001e00fc00000003ffffffff800030c8c6101988001ffe1fcffc000187c63f80000000ffc0007800000fffc001ff80000781f80000ff007e01f00fc003f00000001ffffffc0000007ffffffe001c00003fd807001803f300fd0
  | 0, 8 => 0xffc0007fe0000c3e0001fe7e00007800003cff0001e0000fc3e3f033e00019f000030f80007f9f80001e01800f38040060030000c0e08f0fffff87fffffc3fffe0783fff801fffc00ffff8001fff00003fffffffffff80003ffffff81988000000070000703000000e38038184
  | 0, 9 => 0xf0efd879fefb000000000000007ffffffff0000000000000000003ff0001ff800000f000000180001e00000f03fc01f800003ff00fc0cfb0c267dc124c3e3185fe7e7157fe07e00000007ffe0fc0000000000fffe007fffcf37ffffe677fff9f6184cfb824986463080cc4e2a
  | 0, 10 => 0x38001fe180000071f81c7e27fe7003ff1c607ffe600ffffc6400038e6000e36ce0700070676001e06000f03820180060000c00e20f03f380000000fc03e7000000007fe0003ff0000000000000000000000000007f800e000007e601f81ffffffffffffe00000000000000
  | 0, 11 => 0xe39801fedb381cc73f99dfea8007000001c601c00600e0c00643ff0001ff800000f00007e1f00000000000000001fffffffffffffff000007800000fc1c001ff9d8007ff8ff000000063f19fe00000003ffffffffffffc0f007e00181c11ff8000ffffc0000000000000000
  | 0, 12 => 0xc00c0061c020030018000607047f9ffe3fc00fc7fe1ffc03fe00f33ec3f99f7fcf30f8c7f7f9f9fdde07e730000001f83fce400000000f0e3987838db3bdcc73f9fd8cafff861332e0927fff8c2033138a800fc00007ff00000f807e001fe1fffffffffffff87c63f80000000
  | 0, 13 => 0x7877ec3cff7d9dee6fdfcfeff740000e0000e06000001c700703081e01f80f3804007803f000c0e080f0efd879fefb03001800060704781f9cfc0ffed800000000000003c0fc001f800fff00f80001fe01fffffffffffffe0007ffc0000fff
  | 0, 14 => 0x7fffffffc3fe07fffffffffe07e3ff0000000000000000003c0c4e7e071c6f107c9c8f877ccbe1fe07f0fff8ff87fc0fff07ff3fff0007ffc100c00300006007107818003c0ff806001800ff003f83ff38e7ff8e36c00000000000001990000cc8000186400000cc4000
  | 0, 15 => 0xfff0c27ffc12400000000000000787f81fff00fffe1ff0303ffc0ffffc719fff1c930c8c6101989c55ff8000ffc0001fff80000000000ffce39ffe38dbfffcc73ffff8ca87e76303f1c721df06c6e0f1066b3ec30999704930f8c6101989c55e1e274f0c723988464eb8c3c1a6
  | 1, 0 => 0xff3f000000000ffc3e00000000000000000000001c0e000fccec003ffffffe18071fffffff81e0e067ff8000ffc0001fff80000cc4000f03f00781ffc0fc1fe01ff9dff87fff7dffffcfffd9fefbe3fffefffffc01fffff0000000000000001ffffff000000007803f00000000
  | 1, 1 => 0xfffffffffffff03c0000000000007807e3c300e381e00fc03c1c0cf3200019900003ecf00071ffe000000000003800000000000000e00c03000601ff00c003001fe007f0787ffffc3ffffe211fff03013ffc3c3bf00000000ef037e00000001fffe00ffc0001ffffc03ffff000
  | 1, 2 => 0x3cdce7bf99d8ea806001c03ff03801e003fc01ff0ffffc01fffff03ffff807fffffe1ffffff0f3fc71ffffffff0f8fcc000e398000000381cc7200000007fe0003ffff007ffe000ffffff0000000000000000000007e000001ff7ffc0000001ffc7ff80000000
  | 1, 3 => 0xffffff8000000ffc3ff800000007fffffc00000061f18fe00000003c0fc00007fb03f00f807e601fa1e07e000000001f807c03f000000f03f00781ffc00000000000000000071cfffe3921c0e6391f3139abff00019900003fff00001988001fffffffffffff87c63f80cc4e2a
  | 1, 4 => 0xfcb0c27e5c124c32318406627157fe07e3ffff1c000000000000003ffffffe07ff03ffffffffe01fe1ff81f8ffffc71fff83f3fffffccfff0fe7ffff3cc3e31fdfe7e7f707806003ce01001800c000303823fffc0fff8071fffff81ffffe0661e7fff00000000787ffc0000000
  | 1, 5 => 0xffc000001fffffffc00000007ffffffe13fffff27f91fc2fff13febc0c001e070403000c0001801c40007fff003fffff87fffc0f07ffff03f000000000fc1fe0000000007fffffffffffffffffff00000003fffffe0000003ffffff80000000000000003fc007038003f33bfc0
  | 1, 6 => 0xffffffffe01ffffffffe07e381fffe00003c00007ffe000fcfec003ff38e7ff8e36f1f831c8f98832a1e01f8000000007803f3f000000fffffffffc124ffffffe06627157ff861000000061918c2000000003c3bf60000000ef737e800000001e7e070f0038e0787c0ff0f8033
  | 1, 7 => 0xfff0c27fe0000ffff185ffff8007f807e00000007fe00fc000000003c000000000000f0000000000000001f8003fc7000003f00000fccffc0c07ffc0200300180006070400071cc001c6d8000038e00e06100000e0000000000001c00000001fe7ff8ff3fff1ff87ff3fff8ffc
  | 1, 8 => 0xe398000000381cc72000000007e07ffff00ff81fe0ff03ffc0fc0038e6000e36c00000000000001ffe3ffffc027f8ffe7fc0cff02f304f01fffffff3c1ce03fffffff878762c3ce3719dee6c51cf0f9640038e6000e36ce0731cfe67632bff8000ffc0001fff8003ffff000
  | 1, 9 => 0xf00fc079fe3803c01f80000000781f803c0ffe07e01f00ffc03fc3ff0001ff80003ff00007fff00001ffe000ffff8007ffc0000ffff00000000000000fffc001ffff800781f9cfc0ffedfe0ff39ffceffd403000fffffffc00f001ffffffffffffff00071b7fffffff833b195
  | 1, 10 => 0xf3d8003edb0000e7a00000ea87807e03c001c01e00fc003e0033c0fc01e070403f00f8001801c41e001fff00007ff8003ffff0000ff0c0fc787fe38fc3c1f80783fe600071cc00ff6d8000000000000000000000000003f0ff81fffffffe1e00000f0000000000000000000
  | 1, 11 => 0xf00fc079fe383bdc1f9f9fdfe60018e3000e3921c0f9c6e0cef9a8000000000e00000000070000301996184ccb8249f67e30b8fffe2afffffffffffff0000070000000000000003cff1c0000000fc3e3f303c03f01e7f8e00f007e7e1f1f99806000c03820180060000c00e20
  | 1, 12 => 0xcfb0fe665c124c3e31fc06627157ffffffffffff81e00fcfc3e3f30c13c06608030cf0738080606023e07e00f038e01f807c007c00e60f03f00781ffc00000001f8007e07fe07ffff001ffffe0ffffffc03c3f00001f800000ff000001fe000001c73000000070398e7833b000
  | 1, 13 => 0xf3fff879ffff03c3ffff87c7ffffffffc00ff007fffffffc003f003c00e01e0e0600f001c7e1f0309ffffffffffffffff8003ffff00000000000000000000001c01c00007807e03cff0001e00fcfc3e3f03c3fc0fe1ffffff0ff8181e0fffff97f84fcbffc9fe47f0bffc4ffa
  | 1, 14 => 0xf03100781ff00c403201fe007f07fffffc3c00007fffffffc3e00003c03101e718800f00620e181c90000070000000000000e000000000fc0ff87ffe3f03fc1fff87ffe7878000000ff0001e0000fc003f03fffffe000030fffffff80606023ffffffffffffe00000000000fff
  | 1, 15 => 0xfffff87e01ff03ffffe007f81ffe58613f2e0927f918c2fff138abffc409ff80413fffc817fffe045ffe38cffc0001fffe71bffff0000fffff87fffff03ffffe007ffff87807e03cff1c01e00fcfc3e0003ffffffffffffc00000000000001e07e07f03ff8ff807c0fff00ff3
  | 2, 0 => 0xfffffffffffffc7e3ffe3e627ffffe07ffff001f800000000000003fffffffffffff0f8c7f7f9f9fddffffffffffffe0780003f0f8000000000000000000000000000000665861332e0927fff8c2fffff8abc0fc01e07ff6ff00f807fe77febe07e00f03ff81f807c03ff38ff0
  | 2, 1 => 0xf00fc079c62003c01f8386072400071cc001c6d9c0e639e0cec657ffff1fff8079fffffe381f8e077ffe184fff82498fc63087cc4e2af0000078000000000000000000000000033eff9e0000000ff3f3fbbc3c409e180413108c81018080441e01f80f3804007803f3f0f8e08
  | 2, 2 => 0xe00001fe003800c01f8007e00018e3000e39200019c6000039a83c00e01e7f8600f001c7e1f1f88001c73000000070398e400000000fc0ff87fffff03fc1fe007ffffe01f00300ffe07c01e00ffc03fc3ffc719fff1c93fffce37ffffcd5ff8000ffc00018fc00007cc4000
  | 2, 3 => 0xf0ff00787ffc0fc3fe01ff83ff8781f803c0fffffe01f00ffc03fffc3fc0fe180003f0ff8181e0e001f9ff87fcf83cffe7ff0c0fc7e3b0fc0fc07e003803fc1f8007f8067807003c0ff607e00600ffc03f4000fce6007ff6c000f9c80001febffe38cfff8e498fc67187cc4e6a
  | 2, 4 => 0xf0efc079fef83bc0df9f9fc7ee781f80fc0ffe1fe0ff01ffc0ffc7fffffe007ffffffffff80001ffe007fff00000000007ffc0000000f0c0007860000fc3c00007838000007000001c601c0e600e0cec6403f03fe1f800ffffffff81ffe07fff8000f000001fff8003ff3b000
  | 2, 5 => 0xfc80007e40000ff3c001ffff8007fffffffffffffd9fefbe3fffefc003bf6007fbec00037e80001fba001c00000718070018038300190ffc0007fe0000fffc001f87c000781f803c0ff007e01f00ffc03f03ffffffe000703ffffff81e00061fffffffffffff8647ffc0cc4fff
  | 2, 6 => 0xfffffffffc724ffffffe3e627357ff8e3000000063f19c600000003fffffe018001fffffff8000e0061f01fc0f8007807c03f800fc00ef03f00601ff00fc03e01fe007f0780000000ff007e00000fc003f03ffffffffffffffc8fe17ff89ff5e07e00f03ff8180060000c00e20
  | 2, 7 => 0xc00f8061fe3803001f1f87c7e67fffffcc10061fffffff00c0c04732c3e9997e4f30c8c7d719f9f5df9e384fcf82498e467080cc4e2a000e3980038db381cc7200000007fe0633ff00127ffe0c6ffffc0280000000000003fff31cffffe32bfe7ff8f03ff81ff87ff3ff00ff0
  | 2, 8 => 0xe3980038db0000071c01c0c2781ffffc0fffffe01fffffc03ffc00fc00007ff00000f8000001fe1ffffffccb8249ffffffc0cc4e2af03f01f8001c3fc1fe02078181887807e03cff1c01e0000fc3e3f03ffff19fffff93ff8fe37ff89ff5e06200f038e0188064007c00e60
  | 2, 9 => 0xfc1fe73ff9dffaf87f803c300e07e1ff0003c1c0c03c03f61e000ec0f707e801f601bfffffffffffffff87ff3fff8ffc0000007f9fff80000001fffc7fe07807e000ff0c01e00fcfc0e3f13ff0001ff80003fff0007fe000001fffff0fffffe07c7ffc00c4fff
  | 2, 10 => 0xf03f00781ffc0c003001fe007f007807e03fff1f81e00fcfc3fff3ffffffffffffff108c8101808044669c7333471b679b98e7f33b1950000000000000ffff185fffff157ffffffc000007ffffffffc00003c3ffffe1807fff0ffff81e0e07e007e07000038e0007c0c0000033
  | 2, 11 => 0xf00fc079fe380300180006070407807e03cff1c01e0000fc3e00000038e60000000e0731c80000001ffffffffffffe00003fc000000fccbefbe65f9fffb3fdf7c7fffdffffffffc300007ffffff03c1c003fffffe00000ffffffff8000001e1e01f80f3fc7007803f3f000fc0
  | 2, 12 => 0xfffffffffffffffff185fffff1507e07fc3f001f9dfe0ffe0ffc03fffffffffffffc00001c70070308601e733007db67839ce7f33b1d50f00fc079fe380000001f8007e0787f9dfc31ceffe1ff3be3cfc6dc003806000030ce0730080606023ffffffffffffe00018e40000195
  | 2, 13 => 0xf00c0079fe2003c0181f87c7e47fe0003ff00007e0e000ffcec003c3fc0fe000703f0ff8181e00061ff81f8ffffc7186403000cc4e08ffc0007fe0000ffffe07ffff819ffffffffffffffffffff033138abfffffe00000030c8c61000000001e01ff0f3fc7e07803fff0f8fcf
  | 2, 14 => 0xfffffffffffff381cc73c19d8caff9f803fcffe07fe1f00fffe3fc03c03f01e7fffc0f007e7e1f1ffe000000000000079b8003f33b00000000078601c700000000783819f81f9c3c0ffec7e01f38ffce3fd3ffffffffffffff00f807fe01fe1e06000f03fe01f806003ff00fe0
  | 2, 15 => 0xf00c0079c02003c0181f87c70400000003cff7d8000000fcfeff77ffffffffffffc0000007e001f81e07e00f03ff81f807c000c00e20fffffffffffff00001f800007e600001c0001c0c1c0e038e0cec613fc0001fe00003ff70007fff6001ffe3fcffffe798fc67fbfcfcfee
  | 3, 0 => 0xf00e39f8038dbfc1cc73ff9d8cafffffffffffff8001f0000003fc3ffffffffffffff0ff8181e0e066061c7b0307db671b98f7f33b1d5fffffffffffffc7e338c000000007e07fc3c001c01fe0ff003e0030000001ffffffc0000007e1f1f981f81ff000000007f83fc0000000
  | 3, 1 => 0x781ffdb0000001ff9dffae658e3332e39261919c6033139a83003e0187e0e00c007c701f1f180001ff000007e00003fc000000f003fff801ffff00001f800007e67fff81fff00e3800000000000003ffc7fffff1cff1ffcff8f9ffcde1e01f8000703007803f38038184
  | 3, 2 => 0xffffc7fffc7e7fffff8e3fe3f3d801fffc00ffff9c0ffffe0cefffc0038e6000e36c00031c8000032a1f81ff0fc007e07c03fc00c400ffff1c6665c124c7e338c06627150000003ffe39200000001f3139abfefff9ff7fff3ff8fff7fff9ffc000000fffff800000003ffffff0
  | 3, 3 => 0xf0000000000003c0000000000007807e03cff7d81e00fcfcfeff77ffffffe180413ffffff818080441801800c3fc400600303f0c0fc8f0ff03f81ffc0fc3fe07ff807f87fff803ffffe0619180003313883c0fc01e000703f00f8001e00061e07e00f03ff81f800003ff00fc0
  | 3, 4 => 0xf0efd80038db3bdcdfbc19d8ca806001c030003801e0030001c00f32c30999704930c8c6101989c541e01f80c3804007803f000c0e08fffffffffffff03e018c006200567c00033e00007dfe000ffffc0000000e0007f80000001c7e001f81e07e00f03ff818807c007c00ff0
  | 3, 5 => 0xf03f0078038c0fc03e01ff800c87fffffc0000e3fffffff000000cfc0fc01e07ff03f0ff81ffe0ffe7ffffffffffffe0007c0c0000033ccb0c2665ff24c323185fe627f57ffffffffffff8001fff000000000000000000000ef737efe7f7fbbe1fe070000001f87fc0c0000000
  | 3, 6 => 0xf03f00781ffc0fc03e01ff8000007e07fc3f000001fe0ff003fc0000000e0000e06000001c700703099fe18ccff824987c63180cc4e2afff1c67ffc724000000000000007fffffc0000007ffffff03c1c0cc0038e0000e360e0031c70670329ffffffffffffe00067180000e6a
  | 3, 7 => 0xf03f00781ffc03800c01f9807e800000003f001f8000000003fc03fff0001ff80003fff0007fffe0001e01f80c3fc4007803f3f0c0fc8f03f00781c100fc03e01ff807107f9ffe03cff1c7fe1ffcfc3e3f300000000000003f0ff8181e0e0660000000000001ffffc03ffffff0
  | 3, 8 => 0xf03f00781ffc0fc03e01f8007e07fffffc3f001ffffffff003fc03c3f03fe00000000ff07f80000001ff8000ffc000077b8003f3fb000ff00fc7f9fe38ffc01f9fffc7e67fe00000000007ffe000000000003c03f01e7f8e000001c70070309ffffff0fc0049ffffffc00c400a
  | 3, 9 => 0xf03f00787ffc7fc03e01ff83ff9f83f80fc1ffe1fe0ff01ffc0ffc40000000000003ffffffffffe001ffffff0f3fdf7ffffffff3fbfddfffffffffffff0000e7a00000ea87e06303f001201f00c600310028ff3ffe7f803fcfff3ff807fe03e1e01f80f3fc7007803f000c0e08
  | 3, 10 => 0x1ffff000000000007ff87807e03cff1c0000038fc0e3f103f03f81fff8f00f807f7e1f9f9c000000ffffc700000003fffffcc0f00fc078381803c01f9f87c0c200000000000007ffe0fcffffff303f3bfe1f8e3fceff37ff07fe33e000073000003600380e4003b005
  | 3, 11 => 0x3ffe00007fffffffff32fcfffffffffe3fffeff32fb09997e793ec8f6171f89f75e1fe04f0fff89f847c0bff04ff2000e0000038c0381cc01c19d8c807e07fc3f001f81e00fc003e0033c0fce7e07ff6f000c0001801c40001e7b0007db67039cf7833b1d5
  | 3, 12 => 0xffff39fffffdbffffe73ffffffa8000000cd1f6d8000000fccec757ffffffffffffffff31cffffe32a00000000071b60000003833b195fffffffffffff03fc1fe007f807800000000000063f19c61f3139a83c3bf61e7f8e0ef737efe1f1f99ffff84fffffc9fffff0bffffffa
  | 3, 13 => 0x1ffffffffffffffffffffe3f19c61f3139abfffffffe7ffe3ffffffffff1ff9f97ff7fcbfffffe7ffefffffffff03f00781ffc03800c01c1800c80000003ff00000000000ffffc0000038e6000e36ce0030070600321e07e00f03ff81f807c000000000
  | 3, 14 => 0xffffffffffffffffffffff807f867df7ff3efffffdffefffffffffffffffe000e303fffffff0600321ffffffffffffe77b9bf7f3fbfdd000e3980038db381c001c19d8007fffffffffffffffe00000000003fffffff97ff93fffffffff89ff5ff8000ffc0001f800003ff00000
  | 3, 15 => 0xfffffffffc124ffffffffffff157ffffffff1c6dfffffffffffc657ff38e6000e36ffff31cf067632bffffffffffffff800003ff00000cff0ffe7fc13fc3ff1fe067ff17e65ffff32ffffe191fff03313fffffffffffffffff00f8000000001fffffffffffffffffffff0f8fcc
  | 4, 0 => 0xfffffff81ffdbfffffffff9dffaffffffffffffffe0ff39ffceffd7c0fc00000e303f00f807060032006807b034003601b80f4003b005f03f3980038dbfc1fe73c19d8cafff87f3ffff9e7fff8feffffffb80038e6000e060e0731cf0070309807c00c03f381f0078038f00fb0
  | 4, 1 => 0xf03f00601c100fc03e0006007107ffffffffffe07ffffffffffffc3ff38e7ff80003fff31cffffe001ff80000000001fff8003833b000ffcefdffffefbfffcdfbfffffeeffffffffffffffffffffe0cec6540038e6000e36ce0731c80000001e01c00f007181f801803ff00190
  | 4, 2 => 0xf03f39f81ffc0fc1fe73ff807f819a0820cd030002601041c00010332fbef9970493ecff7d81989c55ffffffffffffe70018038300190000000000000003fc1fe007f807ffe01c3ff1c0c7ffe038ffffc613ffffffffffffce0731c80000001fffff8ffffff1ffffff3ffffffc
  | 4, 3 => 0xffffffffffffffffffffffff8000000003c0ffe00000000ffc03fc3fffbeffffe7ffffff7dffffff7e000070000703070380e3833b184ffffffffffffffffc1f9fffffe67fe0003ff00001c0e000e0cec003c0fc01e07ff03f000007fe00001fffe00f03ff81ffffc03ff00ff0
  | 4, 4 => 0xe3980038c0381cc73c1800c87e40003f200007f90000fff10003fcfff7fe7ffefff7ffeffff7ffbffffff0007031fffffff8038184ffc0fc079fe38fffc1f9f87c7e67e5fe1332e0927f91fc2033138a80000000000000e0000070600001ffffffcfbfe79ffffffffcfcfee
  | 4, 5 => 0x3fffffe0000003fffffff0676001e06000f038201f806003ff00e20fffffffffffff381c001c19d8007fffffffffffffffff00ffffffc00038e60000000e0731cf0676001ffffffffffc71ffffffffffffcc
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 109 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 109 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 558 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 558 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 558 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 558 then wireAt i else 0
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
  | 6 => 79
  | 7 => 465
  | 8 => 398
  | 9 => 13
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xbc421467
  | 6, 0 => 0xc31143d3c0065630bb88cf4abac4eb08b91736e5b7c93b20b29835f8ae2c5451a896bde1a5beac92a1cecdb8a0980b979c4348099b5dd57f99e8fe3995b8688994eb79eb90614fd28e57214b8e4ababc885ec09e8552b09f8217a9d67fa8cad17cc49c8077f6bea874b256d073be5f757393b667731f75ed6d03aa516b0d303d680906c367b1be3062af372f605d487a56f9392f5397152b4d9827f34c5c332947c5c2634651df8b44e3c4744441b44f3f3a389b3dca2e2b3c58fd053bb2515c3883a3b737e1ea7f336c3b5932b5acb22d0ce1b528e360332218c1df1f1630c11da24de91cdcd09715b1766712e4eed311c60f5111881ca90f47791903a7250b
  | 6, 1 => 0xfd7448a4f7f36360f71be2daefe76838eedca126e8d0ded6dcdc4644d6c64fe5d26ab654d0fa4e0dcfcff0bdc8deb2ddc76d829cc5148c35c39d5d89
  | 7, 0 => 0x1bc284e21b503c711b40e1541b0b40491adbe9681abfa9ea1a8af6b41a1f54ee19a37236199cc2f117e67a601782dfe317759aad1720c06616d9da4616c35a6e169b1275165ad6cc15ff762c146436991451c20913e77ce4137d159a134569fd12a9864312413e1112373fbc103c93000fe08cab0f6354fd0f41c54a0e470e660cff68d80c48dd640b1c73410a6e173a09d1cbb00966df7509380fd40891d3ec079868840754c317072f7f9a071d588d06f32c2d0653c13a060a6a3f05adbcb60587632c05521b8604c274a20475b68d041a3c2603ef249a03d1490503bff9d402dd727602d6b59701c1d4af011050de00e3454100aeb946003a4353002734cd
  | 7, 1 => 0x3e06d4c33e02b9c43dab0aa53ce7aa563caed3573c1464d73b8824803b0067963a6c9e3a3a41026039cd456f38d0a8e53816d168369ad83b352f18a335136af334fd8f9433215d393315346132c1753a325efb9030f8ac8530f8a76830e893b330c1874830be6335305d900f304c1ebc2f3605002df7d7e62dd621082d0125432c34d9312c2cda052be8b1b12aaf2f8a2aac78592a96d1ad2a2fc9032a11350a29e3487529740b01295b615628a985ec274327e32604191424b2ba812482285d24193e0123283cb822ee679722a80dc022776461224177ba2194411820d44a15200418631e4bcef71e107f421ce133641cbc460c1cb8b9401caf01861becb560
  | 7, 2 => 0x63e0daa3637776d76333ab206310ce0162fb6819629bae8562981dbd621c3cdc61c56d4a61c4ca0960c6630a6075211c5fe0f0805f9847765f57bf115f4a69dd5ee1b02f5dfc1d035dd1ec855d3951df5c09abb45bc1c96e5b5bdba75acaf7bb5a85d80d58f33c3358aed3c8580dc9a95783654a577cac46558e6c9d554f9bc454e46ad35497707f5476faa3532dee8452566dfe515e431f4fc1aa684f794c924e2db7b74d1143fc4cc8cfa34cb62e664cafc42b4c5c33294c30b8a94c0a90ec4b74e1084aa6d8864a172c4a4a068c1348eba98648a6f8554775063a46fb609945d018d245553f8844495d79440b69fa421dfd194128b85840f555e23f2839c2
  | 7, 3 => 0x85c8c0fd85c5752985ad787d847892e48411f0f7840328a083b5fb2483b3d10983a2573182483f67815e656a815d8ac98159c9f080761e00805f57a7803527297fca414b7f2d085a7ebd748f7e0913087d62f7b37d175bb47cfd474b7c0430ef7b6994847b4e07a07a66ea5579fb8cd779f328a8798d9e6576b9ebd776139fe775ae762f757133d7740cd95c73d184fe72c6bdec70ec018b6fb615826f9ac5166f596f0e6e73fc846e72fe5f6e1219f96dc9ac696d009a756cf2899a6cbafb9c6bf320536b66585d6b3158db6af397156a94cd236a82043d69d70fb96963bd9568f76277677801c7664bf56965e4323565cc1b0664e7d4c564b7501c641bf164
  | 7, 4 => 0xb2a49e13b17be717b0f6fe7bb0533758b03607c1b023b70cafe962b7ad89a750ac5bd2c7ac2c6002ac013418aa6898b7aa1d5a1ca923d7a4a90ee949a8d2b317a7a3524ca610798ba5b70c88a4d64457a3004d87a291260da1c4a1e3a1bba7cca19575cda18c6aafa13bc272a0d8e4b1a000a7f39fe368189e5a14da9dede79d9c0371299b6e70809a9a9c9d9a74c3bf9a5ced4f9a1ae87b98d1428798053683979656a297938829972cc10594791ddb942287ce93be2edb933195df9292efff9113a2ba909f7c4c8ff1716e8f9538d68ea6c67d8e96175b8e223ead8b7973b78b5e6f088b313f378ad0161b888863b088476cd987ef607b87d8f01a867edc2c
  | 7, 5 => 0xd43ee6d4d411b917d33149ccd15acd80d02833bacfece1f4cfa81127cf945f77cf1ff9efcef8ea99ced50b03ce5a0111ce143b7dcdf4cdc0cd7fd6fccd679067cd3d5fe9c9eeb97dc926dd4dc90946f3c87414b8c83e3575c671ebdfc65cab4dc647bb61c5e4e4c8c577fa23c55a2346c5321e52c522a6e1c4339b28c34e289ec2931cfdc16e907bc0b3ed53bf9f4a40bf9c6e22bf96f89dbf8a0a7fbf812f79be31eb63be0cc146bde9c253bdcc4f81bcca3da1bbe8538dbaa1e440ba9b00b4b900b956b851a2f1b7df36a2b7ae08a2b7a1f54db777c4cfb710088cb655174ab5f12616b5c738d6b5a4d64fb583d5d1b5422f97b398956eb384ae1eb34f9867
  | 7, 6 => 0xf523895df494a606f43c3181f3bf6d37f2e465adf19545e5f14b4844f0c94cbff0759afdee5d5774ee5c41c7ee221b87ecdf39d3ecb0f16cec2330c4eb9bdaf6ea86bbdde9a9c4c8e991ac6fe97b7a11e92d4776e8a00d74e85b1d81e7f9e7d9e7bf7392e69953f5e668c321e5d3c32de4cb9d88e42bd4c5e3d9d697e3994bc2e38016cee290784ce2037b64e1693461e08d3bc3e02ea024dfc005fcdf98c7b3dedfcd84dec62d1ede847412de2370f6dda7b50cdd5234fadd0d4566dcd3cf97dcbe153ddbef145fdb00cd9cdaf2f8e7dae355f5dad09b0dd9c529f5d91e700dd7ff27a4d775c87bd70629ebd633f60ad5253127d4faffb6d4a27a0dd48eff2f
  | 7, 7 => 0xffd7375efe3e28e3fd9c6aa0fcd3aad1fc59ec52fbd296bbfaa06856f905cab7f8db926ff89c7396f85763bff77dd32df69ecdfdf69860a3f62f689ef557221cf52c5ff9
  | 8, 0 => 0x2b61d08527b71d742603f20d23cd84de2337f35b224177ba21eb7d3521973671209f67771f6c42e51f1de2f31d6cc1251cca14431c4f9d401bfa5e071bc284e21b87837d1aea0a4d1add12581a8a871e19d937851804c8c517beeb92179e92531795e89716b9bea0165c071915dc6f6415c9f8f41526407d143b447a13e03d4013753dcd13741cbf120c5b731203cd3d11f56dd8113370610fe08cab0ebf39420dcb36fc0c0d30c80bfe0a830a944c7d0a79ceff0a39349c09b19a3509362f25090539cd089092cb0833f08107c4f17b068a02260542e9eb04d926380449746d03c2c1ef0335e21d02364b0c0207384501f78271019a688e01203cb5011ae94c
  | 8, 1 => 0x55ca6f1f5497707f5288adbf5259d3f65169f3c250a5f51e5091ad404f47666b4e2db7b74e1ef0d14d654bd94d1f0d0a4b3b30b148729a87475dbbe84732c7a14719203d46710d20451890474464ac9d4328eb0143007ac441a5e6104127055140b45a67404bf1993ff68f7c3f2081f13ea9d6383e8e344a3e8c01063e70b6583d4653de3cecc7523c5a87423c4fa66a3bef7fd43ad1ad2e3ab9038339dce9fb38e1339038b59803378e462f36b8da2f3674907336703f8936650291362d840b360b263134f24128343d60ba340a2dc33380ffa732b0539f326090e231caa44b2fc98a532efa42272e8161812e4d59812dc2dfc42d85324f2d0125432b6edaf1
  | 8, 2 => 0x7b34b1e67a915ed17a7d515179413ee278bbf1df789c2ad678684b4e781bbe8877b1e1af76f5200b76ce8273769239d87656ba3b7583527675799391744b2fc67432ac4a73f5bfea73d6544571a4fca7716e180b709f29e06ffb47d66fdeeb236efb5b9c6ecbe70b6db13d6a6d7021b16bf320536ad4c2396992b6f76990f250698745fb6905f1de687be4eb670c27f96633c4bb650d0185649c97a1640b0b2163e0daa3632cf89862e4a82462c0d36d627108f96265623961f941b8619d587e611f4c955edd15ad5d220a4f5cd9d4965c4adc025b74ce775b642e405a85d80d5a659f5158791bf55843cc145783654a5709eed657071c3856bc14ea55ce8c7e
  | 8, 3 => 0xa6c36e48a4219285a2856c09a1f93924a19575cd9f83e89d9ea809f79e7fde839e2ebeaa9d99e6009d74f3089d31aa1e9c702a6a9c2db84899e605dd99563c299953801d9856c76d97e95e7b973ed5bb9710f95095cf9faa95a5e40293ed392e92e93b1e92e0a5cc92b76c1d92271bc392251e7691afc44b90bdf752904481bd8fd5b8278dfc005e8dbb17a38d7050208d2efb318cf5db518ca08ee28c3337a98ac958be8a74a4cd8a31c075887fc317880458ec87d44ae6878bfb77873abcfc85e9baae85e7037d85618e7784ea278a8424601981825f16815d8ac980f86743805cdfa17fd0a08c7f4e6f717eb1fcf27d7af2fe7c5139427bf5a68f7b9511f5
  | 8, 4 => 0xce88a557cdfdc547cd80cb62cd75390ecd3d5fe9cd087d4bcbf8a2e1cad798a1cacc134fc93813c2c88e04d1c8056c20c7b2b977c74fc98cc744ff3cc6a0e381c66be3ffc665ab70c625c1e1c56e85b2c4fea445c2f82f95c28895cfc25b793ec24a4dcbc1a17268c1162fb5bf203be4be137c31bd29a123bc493651bbe65413bbaadb1ebb055daaba84f501b94a71c2b8d96746b873dd03b7309290b6c6f64cb5e47cb5b3a73663b398956eb392267eb34f9867b2f317fab270e6dfb229dd29b1b9b89cb1835a13b169cd1db12b8a76aec60e88ae96951fac98ce43aba72f48aa8f5ebaaa83b7faaa179779a9dcb0daa8aceb89a854886da7b45779a7451c10
  | 8, 5 => 0xf50052a3f3b5d1abf3481209f1585dc2f11ca230f0cb414af0ca0198f023cf4bef1b75a1ee43f5cfed4cb68ced407379ec49cb77ec1f0af9e9d0a27fe95cc9d1e7919837e7484ecae6dbec66e6c9add1e6b6c017e682d354e5dfbd34e548998ee3e7eb29e3db6be9e3508530e2699555e205a717e1693461e0b4e719e052c65fe02ff8c6dffc3c88dff6d8e6dfdc66f4df995cf2df7e4a35df4c7c1bdedce255dec9a6b6de2301cdddcd7784dcae7700db22e5a3da67937eda3bba91d9ce1a0cd89d82d7d64c5e49d5a17579d56e1b5dd54d50f2d5485fe5d51ac2fbd4c82989d4950c5cd2cc32a8d292fa8ed220727dd12c9509cf476480cf1ff9efcee4c0d7
  | 8, 6 => 0xfea82cddfddd456efdcbb131fdae81a5fbb07c3ffb1df33cfb10db2cfad91c3efa8ae9a3fa15893bf98822def8213c27f7f6f622f7e6f7f4
  | 9, 0 => 0xfbb07c3ff98822dedec9a6b6cd087d4bb2f317faaa179779904481bd6992b6f73f2081f1343d60ba31caa44b19d9378513753dcd
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x300d4200
  | 6, 0 => 0x190205085208050882100000c8102842904020032040800640810000000184190402c842080610a41008008c102642904020032040990a4100c108420000190205085208040064081300d42004220840000300401806a10042148201a42104020032040800640810008c102001902040032040990a4100c20c8201
  | 6, 1 => 0x422084000032040a1064100c108420042208400000000000064081321482016429040200320408006408132148201841904030832080590a4100b00d4200001902050832080590a4100800c81026429040200320409088210032108201422084000032040908821003214820184290403042108019084100a1104200
  | 6, 2 => 0x1042108021064100b214820164290402844108010882100321482016a180400c842080590a41008008c102a419040200320408006a080000c0100
  | 7, 0 => 0x3204040000001000021010000000200520404000908000012101000000040000000800050800000000100000004000000080001080000000000000000200000008000708080002101642904020000000800a40808000000100000000000284040060080000c81020000c20200210401088210000000002
  | 7, 1 => 0x1a8200003204040000001000161010001c2020032040800000008000e1000000c2000000000800000010000000200000002000000080000000001081010000000000038400008208000006100002082000000000000010808000000000000004003204040007080000000020000000200000004000508000000002
  | 7, 2 => 0x2902020035040000000000008410064290402000000040000001000000010001c2020030040000000008000e1000002c202000184040060080000c810100290202000000080003080000000020001c2000000000400000008000e10100000004004104000000001000c81010000c200003504000001080800d4100
  | 7, 3 => 0x80000001000000020019020400018400006a08000084100000000020030040000000008001210000290203085208040000001000000000019020200000008000708080084100001a8200003204080000001000121000001c202000000080000000800000020000c20200008400000308080000000
  | 7, 4 => 0x1902020000000400000010010810100290202c85208040007080000000000002c200000084040064080800000020001c200000000040000001000c810200000004000000000082080000061000000420200000004006a0800008410000000004000000080064080801041000000420200048400000000080002100
  | 7, 5 => 0x384040000000000000000000000200320404000000000000002000000020003840000640808000000200190202000184040009080c20c820100210202002104000042080000c81020000c2000005840000070808000000200000000000084040082080000021010000000200018404000508000000001
  | 7, 6 => 0x14202000484050882100000c8101001082000000000800050808000e1000001c202000384040009080000000020000000400000008000b0808008410000000000003204050882100000021000000c202005204040007080000000020011820400000000000000080084100001a820000008400000000100006100
  | 7, 7 => 0x400000000000000080012101001902040000000400000000000a100422084000032040400420800000000100014200000484000082080001481010000000400320408000508080016101642904020035040000000008000000000024202000284000042080000d4100422084000032040800a4080800d4100
  | 7, 8 => 0x40035040000000010014810100000004000584040060080000000010000420200520404006a080000000010002c202000000080064080800d41000002c2000041040000050800000000200000004003204090882100000c010000004202000000080000000000121000020820000028404000000080000000
  | 7, 9 => 0x20000840000420800001610100014202000384000000000000841000002c202004204040000000000061000000c202000084000042080000000020000000400000008000b080000000020021020200210400000708080000002000000000042040400010800000000000000004c852080400640808000a100
  | 7, 10 => 0x40000000000600800000000200108200000000080005080000841000000000400048404008208000000002422084000000000a0842100000000000019020400028404000000000002100000142000003840400000008000000000024202000000000007080800d41000000000400000000006408080000001
  | 7, 11 => 0x2000000040000001000000010000c200004104000000000800161000000000200520404000908000104100000142000000000000a408080016100000000020004840400000000001210100000000004204040082080000c81020020820000000008000000100000002000000040000000800050808000a101
  | 7, 12 => 0x200000000006a0800000000000000004000484000000001000d41000000000400008400006a080000000000002c200004104000060080000000010002c202000384000084080d20c8201002102020032040400050808000000100208200003204080000001000061000000000000300400000b080b2148201
  | 7, 13 => 0x29020200048400006a080000000016429040200000000000000100002100000000040000000800010808001210100190202000000040064081001081010001c2000005840000a408080000000000000000005840400000000000000200290202002104000000001000121010000c20000350400000b08000148101
  | 7, 14 => 0x100000002000484040000001000121010029020200048400000508080002100001082000000000800840808000a101002102020032040508821000000a100
  | 8, 0 => 0x20005840000420800000a1010000000000000000000000080000001000000000000000000090800000000000000002000084000000001000000020000000400000000000000000000001000142000000000800000000000000000000000000000040000000000000020000000000000000000000100012100
  | 8, 1 => 0x2000000000000000800c81010000000000000004000000080000002000142000000000800000010000000100004202000584000001080800000010000000200000008000000080000001000000020041040000090808000000100000000000000040000001001041000000000200000000000000100000001
  | 8, 2 => 0x20030040000000008000000100004200000284040000000000021000000000200058404000b080001481010000000200000008000000000000001000000020000000800070808000000100290202000000000003080800021000000000000000000000000000000001
  | 8, 3 => 0x4000308000000002000000020000840400820800000a100000000020052040400000010000a10000000000000000080000001000000000000c20000000000000000000000001000000000000000400000000000000000108200000000000000001000000000000000200000004004208000012101
  | 8, 4 => 0x142020000000800000008000e1010002c202000584000000000000000000000000000018404000b080000000020000000200000004006a080000000020001c20000320404000b08080000002000000040041040000030800000000000000002003204040007080000000010000420200000000000000080000002
  | 8, 5 => 0x1c2000000000400000000008410000000004000584000000001000000010000000200048400006408080000000000000020000000400030800000000000000002000000000000000800000010000420000000000000000100000002000042020000000800000008000e1010000000000350400000000080006101
  | 8, 6 => 0x40000000000000000000000200000002000484040000001000000020000000200000004000000080000001001902020002840000000000000a10100000000005204040007080800d4100001082000001840400000008000e10000000004000484000000001000000000000000000008400000000100000002
  | 8, 7 => 0x4202000184000000000800061000000000000000004000000000000001000000040005840000000008000000200024202000000000009080000000010000000200000004000000100000001000000020000000000000000000000000000000000000000005080000000010001c20200000004000000000000001
  | 8, 8 => 0x84080800061010000000000000008006a0800000000200000002000000080000000000d410000000002000000000000001000000000000000200000008006a08000000001000000040032040400a408080016101000000020000000400000000000e1000000000200000004000708000000002
  | 8, 9 => 0x400000008000000000002101000000020000000000000000000000000000002000000040009080000121010000000000000008000000080000001002082000004840000000000000000000000000000000080000000000000010001420200048404000000080000001000000000003840400000008000a101
  | 8, 10 => 0x2000184040009080800000010000000200000004000000100104100000000020000000800000000000610000014200000000080005080800000010029020200000004000000000012100000000020032040400000000000000200000002000000000000000800000020000000000410400000000080000002
  | 8, 11 => 0x20000000000000004000000000002100001082000000000400070800000000000000004003504000000001001041000000c200000084000000000800000020002c20200000000000000000000001000000020003840400000008000e1000000000200000000000000080016101
  | 8, 12 => 0xb08080084100000000000002840000000000014810100000000000000000000000000000000000000000000008004208000000002
  | 9, 0 => 0x400000000000000000000000000000040000000800000000000000000000004000000080000001
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 10 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_125 roots_125 8 s ws hint
  | 1 => checkCutEntry dom_63 roots_63 8 s ws hint
  | 2 => checkCutEntry dom_95 roots_95 7 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_125 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_63 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_95 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_127 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_127 goalM u ys) : RunD dom_127 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_127 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 2 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 12 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 12 0 = true)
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
private theorem z5_96 : ∀ i, 96 ≤ i → i < 103 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 7 96 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 103 → Z 5 i = true := (range_split (range_split z5_0 (range_split z5_16 z5_32)) (range_split (range_split z5_48 z5_64) (range_split z5_80 z5_96)))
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
private theorem z6_480 : ∀ i, 480 ≤ i → i < 485 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 5 480 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 485 → Z 6 i = true := (range_split (range_split (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split (range_split z6_48 z6_64) (range_split z6_80 z6_96))) (range_split (range_split (range_split z6_112 z6_128) (range_split z6_144 z6_160)) (range_split (range_split z6_176 z6_192) (range_split z6_208 z6_224)))) (range_split (range_split (range_split (range_split z6_240 z6_256) (range_split z6_272 z6_288)) (range_split (range_split z6_304 z6_320) (range_split z6_336 z6_352))) (range_split (range_split (range_split z6_368 z6_384) (range_split z6_400 z6_416)) (range_split (range_split z6_432 z6_448) (range_split z6_464 z6_480)))))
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
private theorem z7_1376 : ∀ i, 1376 ≤ i → i < 1386 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 10 1376 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 1386 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 (range_split z7_48 z7_64))) (range_split (range_split z7_80 z7_96) (range_split z7_112 (range_split z7_128 z7_144)))) (range_split (range_split (range_split z7_160 z7_176) (range_split z7_192 (range_split z7_208 z7_224))) (range_split (range_split z7_240 (range_split z7_256 z7_272)) (range_split z7_288 (range_split z7_304 z7_320))))) (range_split (range_split (range_split (range_split z7_336 z7_352) (range_split z7_368 (range_split z7_384 z7_400))) (range_split (range_split z7_416 (range_split z7_432 z7_448)) (range_split z7_464 (range_split z7_480 z7_496)))) (range_split (range_split (range_split z7_512 z7_528) (range_split z7_544 (range_split z7_560 z7_576))) (range_split (range_split z7_592 (range_split z7_608 z7_624)) (range_split z7_640 (range_split z7_656 z7_672)))))) (range_split (range_split (range_split (range_split (range_split z7_688 z7_704) (range_split z7_720 (range_split z7_736 z7_752))) (range_split (range_split z7_768 (range_split z7_784 z7_800)) (range_split z7_816 (range_split z7_832 z7_848)))) (range_split (range_split (range_split z7_864 z7_880) (range_split z7_896 (range_split z7_912 z7_928))) (range_split (range_split z7_944 (range_split z7_960 z7_976)) (range_split z7_992 (range_split z7_1008 z7_1024))))) (range_split (range_split (range_split (range_split z7_1040 z7_1056) (range_split z7_1072 (range_split z7_1088 z7_1104))) (range_split (range_split z7_1120 (range_split z7_1136 z7_1152)) (range_split z7_1168 (range_split z7_1184 z7_1200)))) (range_split (range_split (range_split z7_1216 z7_1232) (range_split z7_1248 (range_split z7_1264 z7_1280))) (range_split (range_split z7_1296 (range_split z7_1312 z7_1328)) (range_split z7_1344 (range_split z7_1360 z7_1376)))))))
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
private theorem z8_848 : ∀ i, 848 ≤ i → i < 852 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 4 848 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 852 → Z 8 i = true := (range_split (range_split (range_split (range_split (range_split z8_0 (range_split z8_16 z8_32)) (range_split z8_48 (range_split z8_64 z8_80))) (range_split (range_split z8_96 (range_split z8_112 z8_128)) (range_split (range_split z8_144 z8_160) (range_split z8_176 z8_192)))) (range_split (range_split (range_split z8_208 (range_split z8_224 z8_240)) (range_split (range_split z8_256 z8_272) (range_split z8_288 z8_304))) (range_split (range_split z8_320 (range_split z8_336 z8_352)) (range_split (range_split z8_368 z8_384) (range_split z8_400 z8_416))))) (range_split (range_split (range_split (range_split z8_432 (range_split z8_448 z8_464)) (range_split z8_480 (range_split z8_496 z8_512))) (range_split (range_split z8_528 (range_split z8_544 z8_560)) (range_split (range_split z8_576 z8_592) (range_split z8_608 z8_624)))) (range_split (range_split (range_split z8_640 (range_split z8_656 z8_672)) (range_split (range_split z8_688 z8_704) (range_split z8_720 z8_736))) (range_split (range_split z8_752 (range_split z8_768 z8_784)) (range_split (range_split z8_800 z8_816) (range_split z8_832 z8_848))))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 32 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_32 : ∀ i, 32 ≤ i → i < 48 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 32 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 48 → Z 9 i = true := (range_split z9_0 (range_split z9_16 z9_32))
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

def target (x : Fin 7 → Bool) : Bool := (7087636618569352373170143524417927031 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [6, 4]⟩, ⟨.and, [4, 0]⟩, ⟨.or, [7, 1]⟩, ⟨.and, [9, 4]⟩, ⟨.or, [5, 10]⟩, ⟨.or, [8, 3]⟩, ⟨.and, [2, 12]⟩, ⟨.and, [13, 11]⟩, ⟨.and, [0, 9]⟩, ⟨.or, [14, 15]⟩, ⟨.not, [16]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_95948__k11_aux

theorem PEqualNP.Outside.V_meta_95948__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (7087636618569352373170143524417927031 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (7087636618569352373170143524417927031 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_95948__k11_aux.upper, PEqualNP.Outside.V_meta_95948__k11_aux.lower⟩
