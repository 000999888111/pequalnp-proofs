import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_102087__k11_aux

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

def dom_122 : Nat := 0x5050505050505050505050505050505
def goal_122 : Nat := 0xffccff0000000000cc00000000000000ffccff0000000000cc00000000000000
def roots_122 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_123 : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
def goal_123 : Nat := 0xffccff8800000000cc00000000000000ffccff8800000000cc00000000000000
def roots_123 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_126 : Nat := 0x55555555555555555555555555555555
def goal_126 : Nat := 0xfffcff00f0f00000cc00000000000000fffcff00f0f00000cc00000000000000
def roots_126 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xfffcff88f0f00000cc00000000000000fffcff88f0f00000cc00000000000000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_122
def pairsG : List (Nat × Nat) := [(26, 58), (40, 104), (42, 58), (42, 106), (50, 58), (50, 114), (56, 58), (56, 120), (72, 104), (74, 106), (82, 114), (88, 120), (90, 122), (96, 104), (98, 106), (98, 114), (112, 114), (112, 120)]
def r1sG : List Nat := [26, 40, 42, 42, 50, 50, 56, 56, 72, 74, 82, 88, 90, 96, 98, 98, 112, 112]
def r2sG : List Nat := [58, 104, 58, 106, 58, 114, 58, 120, 104, 106, 114, 120, 122, 104, 106, 114, 114, 120]
def mpG : Nat := 0x3ffff
def pool6G : List Nat := [107933374495336]
def xsM : List Nat := roots_122.map (· &&& dom_122)
def goalM : Nat := goal_122 &&& dom_122
def NN : Nat → Nat
  | 4 => 1
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x5820cea5
  | 5, 0 => 0x53eefe43
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x28280000282800002828000028280004040404040404040404040404040404a0a0a0a000000000a0a0a0a0000000140014001400140014001400140014020200000202000002020000020200005050505050505050000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x6884
  | 5, 0, 0 => 0x3aa05
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 16
  | 5 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 123 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xc73c4d63df83f81bcf050c7ff00
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xe73d5d67dffffe7bdf651d7ffaa
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 18 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 18 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_122 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_122 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff00ff00ff00ff000000000000000000ff00ff00ff00ff00, 56)], [(0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14)], [(0xff00ff00ff00ff000000000000000000ff00ff00ff00ff00, 56), (0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_122 == dom_122) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_122 goalM u ys) : RunD dom_122 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_122 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) : Bool :=
  scr dom_122 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_122 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_122 roots_122 goal_122 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_122 goal_122 := by
    have h0 : isConstB dom_122 goal_122 = false := by decide +kernel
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

end S_122

theorem low_122 : Lower dom_122 roots_122 goal_122 6 := S_122.noCircuit

namespace S_123
def pairsG : List (Nat × Nat) := [(26, 58), (27, 59), (35, 99), (40, 104), (41, 105), (42, 58), (42, 106), (43, 59), (43, 107), (50, 58), (50, 114), (51, 59), (51, 115), (56, 58), (56, 120), (57, 59), (57, 121), (67, 99), (72, 104), (73, 105), (74, 106), (75, 107), (82, 114), (83, 115), (88, 120), (89, 121), (90, 122), (91, 123), (96, 104), (97, 99), (97, 105), (98, 99), (98, 106), (98, 114), (112, 114), (112, 120), (113, 115), (113, 121)]
def r1sG : List Nat := [26, 27, 35, 40, 41, 42, 42, 43, 43, 50, 50, 51, 51, 56, 56, 57, 57, 67, 72, 73, 74, 75, 82, 83, 88, 89, 90, 91, 96, 97, 97, 98, 98, 98, 112, 112, 113, 113]
def r2sG : List Nat := [58, 59, 99, 104, 105, 58, 106, 59, 107, 58, 114, 59, 115, 58, 120, 59, 121, 99, 104, 105, 106, 107, 114, 115, 120, 121, 122, 123, 104, 99, 105, 99, 106, 114, 114, 120, 115, 121]
def mpG : Nat := 0x3fffffffff
def pool6G : List Nat := [106838174612072, 62893108455482, 107971910777458, 124430457661539, 56261428275258, 107933387678568]
def xsM : List Nat := roots_123.map (· &&& dom_123)
def goalM : Nat := goal_123 &&& dom_123
def NN : Nat → Nat
  | 5 => 5
  | 6 => 12
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x7eebc7427a6aaf5675ad10a265210bc328a165e4
  | 6, 0 => 0xd717d1f4cd1a0691c2852d107c12de167663a0f66119fd63569c0c2d41e4e9c037f61ac4249a57842020335520193f98
  | 7, 0 => 0x60d528e8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f0f0f0f0f0f0f0000000000000000f0f0000000000000f0f000000000000c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0cf0f00000f0f00000f0f00000f0f0000f000f000f000f000f000f000f000f00c0c0c0c000000000c0c0c0c00000000a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0af0f0f0f000000000000000000000000
  | 0, 1 => 0xc0c00000c0c00000c0c00000c0c000000000000f0f0f0f000000000f0f0f0f00f000f000f000f000f000f000f000ff0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a3030303030303030303030303030303f000f00000000000f000f0000000000f0f0f0f000000000f0f0f0f00000000c0c08080c0c08080c0c08080c0c0808
  | 0, 2 => 0xf0f0f0f0f0f0f0f0000f0f00000f0f00000f0f00000f0ff0f0a0a0f0f0a0a0f0f0a0a0f0f0a0a
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x4508275228a102a48341d4c32840a4188205
  | 6, 0, 0 => 0x924832859232862764c08329d9232bc2764914509d92619427620ca171d924285a764918329d9241882764906159d924194206
  | 7, 0, 0 => 0x124194276
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 29
  | 6 => 34
  | 7 => 34
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 124 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfffff80003c0001fe000e33c87f9fc0fc1fe03003cf787ec380001fe4c1aaae665bff0000000
  | 0, 1 => 0x3300780c00ffe0003ffc308781306fbff9fff1cc37806000001e1f8ffc007fff000ce21f87
  | 0, 2 => 0x1ffff0fc0f807f3c6febff97
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfffffd5573e0fc1fea35eb3caff9fe0fc1fea3a57cf7afed7acf2bfe7c3aaae665bfffff555c
  | 0, 1 => 0x583302fa8c0000000005a830850139ffbffbffa14c35006295f3debfbfffffffffd6ace2bfa7
  | 0, 2 => 0xaaa307c0f80573eefebffb7
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 38 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 38 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 19 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 19 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 19 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 19 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 5 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 5 => 1
  | 6 => 5
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xa0579ac8
  | 6, 0 => 0xdf0605d7bfe114ee7dacd9be60d528e800801e3f
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x80100
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 20 (i % 32)
def CV : Nat → Nat → Nat
  | 5, 0 => 0x0
  | 6, 0 => 0x1f
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_122 roots_122 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 1 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_123 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_122 _ hc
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
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 5 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 5 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 12 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 12 0 = true)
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
  scr dom_123 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_123 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_123 roots_123 goal_123 8 := by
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

theorem low_123 : Lower dom_123 roots_123 goal_123 8 := S_123.noCircuit

namespace S_126
def pairsG : List (Nat × Nat) := [(20, 84), (22, 86), (26, 58), (28, 92), (30, 62), (30, 94), (40, 104), (42, 58), (42, 106), (44, 108), (46, 62), (46, 110), (50, 58), (50, 114), (52, 116), (54, 62), (54, 118), (56, 58), (56, 120), (60, 62), (60, 124), (68, 84), (70, 86), (72, 104), (74, 106), (76, 92), (76, 108), (78, 94), (78, 110), (80, 84), (82, 86), (82, 114), (88, 92), (88, 120), (90, 94), (90, 122), (96, 104), (98, 106), (98, 114), (100, 108), (100, 116), (102, 110), (102, 118), (112, 114), (112, 116), (112, 120)]
def r1sG : List Nat := [20, 22, 26, 28, 30, 30, 40, 42, 42, 44, 46, 46, 50, 50, 52, 54, 54, 56, 56, 60, 60, 68, 70, 72, 74, 76, 76, 78, 78, 80, 82, 82, 88, 88, 90, 90, 96, 98, 98, 100, 100, 102, 102, 112, 112, 112]
def r2sG : List Nat := [84, 86, 58, 92, 62, 94, 104, 58, 106, 108, 62, 110, 58, 114, 116, 62, 118, 58, 120, 62, 124, 84, 86, 104, 106, 92, 108, 94, 110, 84, 86, 114, 92, 120, 94, 122, 104, 106, 114, 108, 116, 110, 118, 114, 116, 120]
def mpG : Nat := 0x3fffffffffff
def pool6G : List Nat := [107950621473384, 123378241000562, 66204512446522, 85891531828308, 112538048550002, 46566542824552, 59572914508858, 123378241005682, 99188481873010, 86020380584020]
def xsM : List Nat := roots_126.map (· &&& dom_126)
def goalM : Nat := goal_126 &&& dom_126
def NN : Nat → Nat
  | 3 => 2
  | 4 => 6
  | 5 => 38
  | 6 => 131
  | 7 => 42
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x8ac14bf8473dce7b
  | 4, 0 => 0xbfb53b6d7b0c9f5f6484cf3355dcd1244c54a3f1210151b6
  | 5, 0 => 0xfd2c3f9dfcbb5992e554d7e8e41f7825e199d510d804597fd3fcbdaacebed6aac675e249c629a9c4b1348241b0008ed4ae029481ace438e9a09bfaa897af37298b71a4917e1c90f97bbadaf17abcfce576e0eaaf76975a66735607446e4f4d2b6630d5ee631190e259587bb954d0229a49b0a42c4628248b3c9ff7583bfc433d3970f5e034ef6c1e2382700b18be7e1d1311f551075c6569
  | 6, 0 => 0x72d879517220ee19721a0e6b6fb17db66b08504c69a9113f672c3e1666e2adcd6554d610641f764d63a15aab638ee1825e9aa0925de9309559c88df7575783cb572f81a6567c2955556cd20e535ce4495204903b51b857b64c3355634900c2cb47d0e34d449e8a5c447971ea4463441e427ffe9d3e7049ce365b9890360f600b321fc6b131349e7b313480692f2285752ded25b22cc3c1982c7789132a39445f29bc494728dd5a3c253abf8524ddc689233de51b2208855820b6c2f51fd30ae51e7f40b41c041e2e1756431316aba0df13cdc3720bd32a630b71c0cb0b71a2b90794ed70065f8dad0466d66f045555b7041a9dea0242f662017a20cc0114de3f
  | 6, 1 => 0xfb022fcef8bc6304f7a7b8d0f6e4d8ccf4708304f161cca3f14685faf142b664f0caa90fef1d8f74e9698713e6641d04e630d416e31251d4e28b4b38e1c87bdce0379701da62362dd5a02b4fd53f521ed46acb8cd3864eabd37497c9d2f2f7e6ccbbaca8c7524398c4481111c0e5ddb8bf64e6d1bd6a906fb9965a73b6213bcdb4ef6a46b1348241b07a5041affe837bae5a0ed7adb1ba19abe7c392ab9b8b0daab263cfaa662b4aa7c69533a5de7e65a4a4584aa419e321a1a25c91a17fd5a8990ca5d2950589cf941b813093cf48ab90e8d0e18eac80a88870eb7687a198528091dd527ebd19ab7bebb8af7bbcf7f878a8109f77c76deb777b356674da41bc
  | 6, 2 => 0xfdfd1678fb8257c8fb361f43
  | 7, 0 => 0xfb022fceef1d8f74dd5a9d66d37497c9ce5d6c26caad8994c9dcc0d1c4b9451abe7047f6afb03a38a95904f9a6db6515a17fd5a89f0900429eb586be9ea5623e989b57019629d1cc91edaff88ed5037677c76deb777b3566743552236b3ea21163fab46e635d6ed160b05f564900c2cb47cb630845cf79b544996c48407e18383b20f4e134e3af23313480692faee1db2ebb9d352cdfff61183a16db17d70c3014e06d24112cbf77
  | 8, 0 => 0x14e06d24
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x8888888800000000888888880000000155540001555400015554000155540002a2a2a2a28282828222222220000000055005500000000005500550000000000aaaaaaaaaaaaaaaa000000000000000154015401540154015401540154015402a2a000028280000222200000000000055555555000000000000000000000000
  | 0, 1 => 0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a155555401555554000000000000000002a2a2a2a282828282a2a2a2a2828282844444444444444444444444444444444aaaaaaaa00000000aaaaaaaa0000000141400001414000014140000141400002222000000000000222200000000000054540000505000005454000050500000
  | 0, 2 => 0xaaaa000000000000aaaa0000000000015555555555540000000000000000000222200002222000022220000222200000055005500550055005500550055005500aa00aaaaaaaaaa00aa00aaaaaaaaab11111111010101011111111101010100888aaaa8888aaaa8888aaaa8888aaaad5000000550000005500000055000000
  | 0, 3 => 0xaaaa0000aaaa0000aa000000aa00000154015401540154000000000000000002222222222002200222222222200220050505050505050500000000000000000aaaaaaaaa0a0a0a0000000000000000155540001414000015554000141400000282828282828282828282828282828291111111555555551111111155555555
  | 0, 4 => 0xaaaaaaaa00000000aaaaaaab54015401540154015400000154000002aaa80002aaa800000000000000000005544554400000000554455440000000088008800880088008800880088008800000000000000000155555555555555540002aaa80002aaa80002aaa80002aaad5505550505050505550555050505050
  | 0, 5 => 0x2222222222222222222222222222222355555400000000015555540000000002aaaaaaaaaaaaaaaaaaaaaaa8000000050504040505040405050404050504040aa88aa8800000000888888880000000155555554000000015554000000000002aaa80002aaa80002aaa80000000000055005500440044005500550044004400
  | 0, 6 => 0x88888888aaaaaaaa88888888aaaaaaab11111111111000011111111111100002aaaaaaaaaaaaaaaaaaa80002aaa8000550055005500550044004400440044008888aaaa8888aaaa8888aaaa8888aaab111111111111111111100001111000028282828282828282aaaaaaaaaaaaaaad0505555505055555050555550505555
  | 0, 7 => 0xaa00aa00aaaaaaaaaa00aa00aaaaaaab55115511551155115511551155115510282828282828282800000000000000055555555555555555500550055005500aa00aa00a000a000aa00aa00a000a00155540001555400011110000111100002222202022222020222220202222202055005500550055005500550000000000
  | 0, 8 => 0xaaaaaaaa00000000888888880000000044440000444400004444000044440002222222222222222220022002200220044444444444444444444444400000000aaaaaaaa88888888aaaaaaaa8888888955115511551155111111111111111112aaaaa802aaaaa802aaaaa802aaaaa8055554444555544445555444455554444
  | 0, 9 => 0xaaaaaaaa00000000aa00aa000000000151500001515000015150000151500002aaaaaaaaaaa80002aaaaaaaaaaa800055005500550000005500550055000000aaaaaaaaaa00aa00aaaaaaaaaa00aa0014140000141400001414000014140002aaaaaaaa82828282aaaaaaaa828282811111111000000001111111100000000
  | 0, 10 => 0xaaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa155554141555541415555414155554142a2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a5555555555555555505050505050505000aa00aa0000000000aa00aa0000000155555555555555551111111111111112222222222222222000000000000000044444400444444004444440044444400
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x201066080803
  | 4, 0, 0 => 0x8206034160808340c10283408284834082038340c082804
  | 5, 0, 0 => 0xc1078c36a6820f180d43040e641a86083cc0352e0878c2ca2c3020a0d458a2a501a8b04284835160840706a18787260d43041e481a86082838350c1078906a2c10a220d45901e30728608343835
  | 5, 0, 1 => 0x2e1050c06a1940f0e0d410a2a9c1a8b0828a8350c1078706a2c108180d45a61e312a86483d18350c0838038a885821455420f0e841a8640103835167c78c3ca1820d180d43041e741a86083001c5
  | 5, 0, 2 => 0x58258541a86043d5835441820f0ea18207067155021e312aa9043c6005
  | 6, 0, 0 => 0x2c3021ecc1b00161810f640d800b0c3ca9406c018a2161810c6002c3021e241b0016a410f180d800b04c062106c005821e5508360088586043d7b00161812f06718006043c3a706c00586043c60e6002c3041e1c1b00161878c260d802e0c0878c06c01686043c6006
  | 6, 0, 1 => 0x2c3381e301b001618130180d800b0c0879506c0110b0c3c6146002c30c280ce3000c086194e0d800b0c1061906c003021edd3836002c3021e481b00161810f6c0d800b0c0850706c0032a043c603600885821e310b0016086210671800b6a0878c4ac005861e31a036
  | 6, 0, 2 => 0x2c30214bc1b001618107320d800b0cf87a306c00586043cc036000878c429c1b00161078c420d800b0c086037ac0110b0c0878c6002c33c1e30f3001619d8f180d800b043c63a06c0058640106036002c3021ee41b000c1078c0e0d8006043d7a706c00586083d7836
  | 6, 0, 3 => 0x2c10a18841b00161810f840d800b824078c06c00324043c6036002c3021a301b0016087950695800b0c0879d06c00586043001c60088586043cab0016181150671800b0c0878c36c0000b0428a835002cd021e301b000c3c6144e0d800b800879506c0033f1e313836
  | 6, 0, 4 => 0x1810f191c1b00161940f180d8006043caa706c00586083ca836002c3021f181b00161810f8a0d800b0c0979906c005861e1ca036002c3021e30b300161850c280d8022161810c38c005821e1d0836002c3021f101b000c0878c4e0d800b0c1078c06c02186043c3836
  | 6, 0, 5 => 0x2c30214541b00001820f0e0d400b0d3078c06c005861864a036012c3041e301b0016087af420d80220c0878c4ec0110b0c1078c6001810c4e0ce300161820c0671800b0c0864a06c02486083c6036002c3021f201b001608619420d80062e1078c06c00586043c3836
  | 6, 0, 6 => 0x2c3021f4a8b000c1078c4e0d8022161810f0ec0058f18510836002c3020e0ce300161810fa00d800b0c087af06c005823e3c6036008858604286300161810f6e0d800b2e0850c06c003029e3c6036001820f180c0300160a70f180d800b0c3d79406c02697043c6036
  | 6, 0, 7 => 0x2c30f18501b0016087b3420d800b0c0868706c2c10f18541a57002c33f1e301b00161878ca60d800b0c9878c06c181041e301807002c10a18541b00160878c420d8006043c38300c00586043c8836002c3022a641b000c0820f0e0d8031161810c06c0058640086036
  | 6, 0, 8 => 0x442c30218658006042862706c0058608286036
  | 7, 0, 0 => 0x161810f18bc1b80442c3021e31800b0c0860338c2eb06043c603716181551e301b8b0c0878c420de18b0c0878c06eb4586043c6037002c3021e541b0b0c0878c0745c586043c60706e2c3021e30a0371619f021e301b8b0c0aa0f180dc00b0c0878c06c2c3021e311837
  | 7, 0, 1 => 0x16181041e301b8b0c0880f180dc00b0c0878706c2c33c043c6037161810f180d2bcb161810f180dc00b0c0850c06d24586043c60371618b821e301b8b801810f180dc006043c62706c00586083c6036161ab821e301b8b0c0878c0679c5b50c0878c06e2e086043c6037
  | 7, 0, 2 => 0xb0c3c61406c005821e3108369a2c3021e301b80161810f5e0d8586043e90c06e2c3021e313837002c30218641b22161810f180dc586043c61506e2c3021e301807
  | 8, 0, 0 => 0x586043c6036
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 25
  | 4 => 32
  | 5 => 39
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
  | 0, 0 => 0x19800006f60380fe01ff03f1f807986f600000001e0fc0ffffff80000000f1f9e0ffc00000006c003ff000000000
  | 0, 1 => 0x1e0079e738ef80fff8000001f8079e7feec66cd941bdb6ffc0007fff000000019c03b00000006c0000000019f03b
  | 0, 2 => 0xe000007fc003fffe000000000330006c0dbff0e061f003ffffff87c0fc6601841bdb2ffccfff93f2400f001e003c
  | 0, 3 => 0xe03f807800f000f1f80000019b06406f6d07801e600000ffc079800003800001ff03be1ff8618c71399ffffe427f
  | 0, 4 => 0x3fff8000fc00f1f9e003ce03f80000000660001fbfc00030640036d0000001fffff1fc07f803f007801e7fcffb
  | 0, 5 => 0xe64c9af90927800001fffc0ffffffffff006001859cc3b19800006f603ff0001ff000e03f807fc00000c191e0ff4
  | 0, 6 => 0x19bfff86f6fc66cc001bdb6ffffffffc0fc00f1f800db41ff37f86ffd866cd941b0361e0079fffffc7f01ff9cffb
  | 0, 7 => 0x3ffff83ffc66fdfdfbffee1ff86000003ffffffe0ffc000078783fe380fe001b03618336106f0d800f1f9e0fc0
  | 0, 8 => 0xffc00006f603803201e400919b3650036d066cd941bd80fff3657fffd866fdfc1bdb6e03ffe7fffffe6ff95ffdbf
  | 0, 9 => 0xffc000783f0000cc019f03fffff807ffffc00f001e0ffcfffc7e7ffff380fe0063004ffc079ffffef990001e4240
  | 0, 10 => 0x1e3c7fff3ffff8ffe7ffe3f1fb37de7feffffffff9ce3bffc00007c003fffffe1bdb619b36500000000cd901bdb6
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x39a2442ef653d4fea7ff4bf7fb7fdeffefe2ba159e9fd4ffffffd5adae2bf1f9e9ffc7537a9efd2ffffa95956b40
  | 0, 1 => 0x5e15f9e738efffffff56b6b7fb7fdeffefce6cd94bbdb6ffea567fff515056a79c43b3122002ed251d4dea7bf4bf
  | 0, 2 => 0xf52a007fd253ffffff56b6b3133212ed2d9d40e06160037517a98580ace6cd94bbdb6ceccded12d2600f0a1e94bc
  | 0, 3 => 0xf53fa9ffd2fe2bf1f940b6839b2642ef6d17857e714a2bffffffd5adafd4fea7ff4bfa1ea0618c7131976ef4426b
  | 0, 4 => 0x15a98000ae2bf1f9e9ffcf53fa9d580aeefa959fbfd408b0642a76d0000000a94940ac056002d037bf7fffdfff
  | 0, 5 => 0xc64c9ad10927ffa959fffd4fffffffffffd7057a79cc3bbbea567eff53ffa959fffd4f53fa9ffd2fe2be1d9e9ff4
  | 0, 6 => 0x39b7edaef6fce6cd94bbdb6fffffffffffe2bf1f9e9ffc3bf3772effd8e6cd94bbdb65e15f9ef7afd7b57ff9cf7b
  | 0, 7 => 0x8afdfffa7ffeeffdfdfbffea1ea06108503fffffffffff8afc7e7a7ff3d4fea7ff4bf3933612ef2da2bf1f9e9ffc
  | 0, 8 => 0xffea567fff531032234400939b3652ef6d8e6cd94bbdb6fffb777fffdaeffdfdfbffefffffffffffff6ffb7ffdbf
  | 0, 9 => 0xffea567fff51d4dea7bf4bffffffffffffe2bf1f9e9ffcfffe7e7ffff284a80063084ffffffffffff19204944240
  | 0, 10 => 0xdefdffff7ffffcffe7ffebf7fb7fdeffeffffffffdef7b750200058003fffffffffff39b36504a488e6cd94bbdb6
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 46 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 46 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 88 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 88 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 88 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 88 then wireAt i else 0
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
  | 5 => 5
  | 6 => 21
  | 7 => 6
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xc694a9dc74da5fb6638ee18244cb320d3d5ccbfa
  | 6, 0 => 0xfba11f5be399ed5fcf097fc5cbfa0de6c9dcc0d1c44f0aa1a44baa91995690ca989b57018d5c9d228d33426f8329b9df7829dace726941796806fd8b66e4770a4d2160bd47cb63083238b51c1f376cbd14e06d24
  | 7, 0 => 0xffa47019ce6306498a8e20287d9312505f44859727880699
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x80100
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 20 (i % 32)
def CV : Nat → Nat → Nat
  | 5, 0 => 0x0
  | 6, 0 => 0x1fdfff
  | 7, 0 => 0x3f
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_122 roots_122 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 1 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_126 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_122 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_126 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_126 goalM u ys) : RunD dom_126 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_126 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 2 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 6 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 6 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 32 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_32 : ∀ i, 32 ≤ i → i < 38 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 6 32 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 38 → Z 5 i = true := (range_split z5_0 (range_split z5_16 z5_32))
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
private theorem z6_128 : ∀ i, 128 ≤ i → i < 131 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 3 128 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 131 → Z 6 i = true := (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48)) (range_split (range_split z6_64 z6_80) (range_split z6_96 (range_split z6_112 z6_128))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 32 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_32 : ∀ i, 32 ≤ i → i < 42 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 10 32 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 42 → Z 7 i = true := (range_split z7_0 (range_split z7_16 z7_32))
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
def pairsG : List (Nat × Nat) := [(20, 84), (21, 85), (22, 86), (23, 87), (26, 58), (27, 59), (28, 92), (29, 93), (30, 62), (30, 94), (31, 63), (31, 95), (35, 99), (39, 103), (40, 104), (41, 105), (42, 58), (42, 106), (43, 59), (43, 107), (44, 108), (45, 109), (46, 62), (46, 110), (47, 63), (47, 111), (50, 58), (50, 114), (51, 59), (51, 115), (52, 116), (53, 117), (54, 62), (54, 118), (55, 63), (55, 119), (56, 58), (56, 120), (57, 59), (57, 121), (60, 62), (60, 124), (61, 63), (61, 125), (67, 99), (68, 84), (69, 85), (70, 86), (71, 87), (71, 103), (72, 104), (73, 105), (74, 106), (75, 107), (76, 92), (76, 108), (77, 93), (77, 109), (78, 94), (78, 110), (79, 95), (79, 111), (80, 84), (81, 85), (82, 86), (82, 114), (83, 87), (83, 115), (88, 92), (88, 120), (89, 93), (89, 121), (90, 94), (90, 122), (91, 95), (91, 123), (96, 104), (97, 99), (97, 105), (98, 99), (98, 106), (98, 114), (100, 108), (100, 116), (101, 103), (101, 109), (101, 117), (102, 103), (102, 110), (102, 118), (112, 114), (112, 116), (112, 120), (113, 115), (113, 117), (113, 121)]
def r1sG : List Nat := [20, 21, 22, 23, 26, 27, 28, 29, 30, 30, 31, 31, 35, 39, 40, 41, 42, 42, 43, 43, 44, 45, 46, 46, 47, 47, 50, 50, 51, 51, 52, 53, 54, 54, 55, 55, 56, 56, 57, 57, 60, 60, 61, 61, 67, 68, 69, 70, 71, 71, 72, 73, 74, 75, 76, 76, 77, 77, 78, 78, 79, 79, 80, 81, 82, 82, 83, 83, 88, 88, 89, 89, 90, 90, 91, 91, 96, 97, 97, 98, 98, 98, 100, 100, 101, 101, 101, 102, 102, 102, 112, 112, 112, 113, 113, 113]
def r2sG : List Nat := [84, 85, 86, 87, 58, 59, 92, 93, 62, 94, 63, 95, 99, 103, 104, 105, 58, 106, 59, 107, 108, 109, 62, 110, 63, 111, 58, 114, 59, 115, 116, 117, 62, 118, 63, 119, 58, 120, 59, 121, 62, 124, 63, 125, 99, 84, 85, 86, 87, 103, 104, 105, 106, 107, 92, 108, 93, 109, 94, 110, 95, 111, 84, 85, 86, 114, 87, 115, 92, 120, 93, 121, 94, 122, 95, 123, 104, 99, 105, 99, 106, 114, 108, 116, 103, 109, 117, 103, 110, 118, 114, 116, 120, 115, 117, 121]
def mpG : Nat := 0xffffffffffffffffffffffff
def pool6G : List Nat := [67308133509178, 86995355200596, 112348681167720, 124684601611378, 111253565101155, 63063528985704, 51811522401850, 60676721764410, 112387204266610, 124507736193656, 111253565106275, 56261478208570, 67308335818810, 100292305245298, 112542359966834, 111253464700008, 66169967170874, 124482064377970, 85959999444328, 67273773765690, 124430427045480, 86020128986472, 60607984527418, 112352979729002, 87124203956308, 86995357875796, 86995355002964]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 4 => 6
  | 5 => 78
  | 6 => 703
  | 7 => 2041
  | 8 => 843
  | 9 => 42
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xf80bf415b48d6c8c9709f2818e1aa16482979eef6574269f
  | 5, 0 => 0xcf2deed3cdb73a35c7dfb00db86c34f1b7f50176b780173eb4b731e3b2b1169cac368076a92e6f01a8563c17a708f651a39cd301a06af2c79f60794d9d805ea09bd500e59794d5f4970f910792e3bab490f681638bf910108bafd51a8af234b088667ecf8087f43c7c83caa374e50315739c859c7338ee2471d7ccd571bd4029713c16846fb3735e6e1e53f46c94187865215d546371ce9960a07259601e4b785c987e50545fd1a650c873cd4ffe5cce4b8c35a248f2b4aa470cf8993f4d08c43f37e876381bdeeb370e82d23241d223307cf2442ff47fcf2b991369289a145e25f1ef7e22534fd421900fe61ed29a351e6d6b3f1954ec08045093de021a2cbc
  | 5, 1 => 0xfea8f38bfa8a1174f964091af12f0edeeb990b40e7204c33dcd7d2b7da989bcada8e1890d98a3a30d385bbc2d2d9ce69d230723cd041ec32
  | 6, 0 => 0x152495e5151b8bd814e6531a14820ea512f62ab612d04c5b12aed86011cc76e7114bb9bb1103f125109f91cb1052256b0fd9cf950fca9b900f6517910f16fb550eee7e5e0ec930df0ec867210ebd04090e59b17d0db140450d68b88b0d65f3000d1ef11c0d19a4b10cf2c20b0c4eb0900b37d2940abeaf040aadd73b0a4000560a2f024c09d210e409a901a90984466e0967c96e08e3b8be0863b3ff084cc21508295d3c07d7ae5007b9224e07439c5c05307edd0515501b047c4d1004496a9d03eb20ac0367eeb2035a9dd80357546302821f8802334cf702146de901dccffe01c6b55201b1e6520190ece201735e18010da4b8009a0931003fdc58001a7bc7
  | 6, 1 => 0x2814a98f280315b127f5b56a2729516226cf88672540b77c253df1f124d2b3922473dc91244b75d72435b67f23c8bb9323afe83323a95c5823980d4e22a0971522534fd421fe232b21dad2ed217b18ec20da75c3209a98762075e2011fa62f081f8dc9211f8088f31f64f9e21f2d64881f293ee01ef0f7e01ec7fd361ec74b2e1e8a56f41e4937331e3e18001e344ad11da5d55e1d4e1f151d10cbc81c56d6371c3e8f341c272b891bf062291bb2319a1b44524a1b09a1551a54e59d1a1ae31819af32e0199307ab191e13d41910f02718fe1a4818792c7c17f6bf5a17e6ffa417c0991e175bdb2f174e097f16928db315cf6dc51596114a158f8b871527dde9
  | 6, 2 => 0x42066b3e4157167f40719d0f3ff2c90c3f7eeaf13dbec7953dbb50843daf3eda3da063f93d1484743cc953333cbc73f73bc337b13b9a31613b96a0e83b6307fc3b26d0f73a5adc0139ef705239d23e4639c05bfd3952d1053948ccd738cdc8fd38b779ee3843afee3765ae043740b4063701c371365537c43651b6773646f2e5355946ea350968e13502b04534f2d1b234bf8e3333d5be2733992f003310a8c532da1fef32cd81d632887a9f321d810531a872ce309eb6542f2796872f20f1e62dde10ab2ddd17172db2f07e2d1fedf52c9fd0ad2c6866752c6262b02ae126f22aafdd142a7d9c132a276d9f2a19d8dd29a478552991e69c293d0a2a281ec8bd
  | 6, 3 => 0x55f7e7d755d1835455bb129f55732e1e54bf4ded547f52005476762e543f64a453ef0ae1531052f452da1f8e5299d53d522f309251acce62516df801513d5355507c2b11505d7c7a4f4bdbdb4ef10d504eb2b5d14e6a5ff04e2c18c34dd6712c4d9787324d5bede64d5564cc4d3707d64c6a15604c66689a4c1015f64bd5675e4b62c99d4b06844d4af43f8c4ada4d644ab86ccc4a814db24a722e714a709cfc4a36da47494cfb1b49113d8c48ec2e48483311f8482fdca2482703b847fdba404765dfd1470c69ff46cf5a8e4657780c4654f7a145f3f314457aa4ef453a3b2444e1324b44d1162d44c13d1e441b9c84432296d442e6c0cc42a2c92442a06ff3
  | 6, 4 => 0x6cee78126cd957186c8ff7f26c862ccb6bf0406b6b8d3b916ac585b36aa0d4ae6a623a5d6a38edc469f81c2769efa3fe69c3ce96696e26ff684e63f26849451067d056d0673359bd67299cc766e8ac066668016065667e07653db47865029d7f63fd13dd63408a89631763b5628b6c5f619b50b1619a481d6123558460cce5f6606c6498604810cf60426563603ae9766021796a601e9a22601dfd165fbc44295f5e58ad5f1b48555ef8313c5ecebcc05e41f5885de09f7c5dafe3a65d3febd55c68c1085c34ead85aef8d5f5adb45d35a9fcb6e5a553e3459cfefeb5960bc74594311d45912f1fe5868643e58258127580faa3357b10c7856da300c568bc85c
  | 6, 5 => 0x87a5bc79878afc0f876f32f2861ef77c85e06207854066ff853bfdba8535bf4284e549d384c42f5383b95034834b9a9a82ae67d4828affd9825128e7816e79368126580f81216ff4805a86238002831b7f54d1e87e6aad557ccfe1847c19726d7a3aa21478fa264d789afcba77e0581a777dbebf772b0b807687823f75e4deb975d8d16b75d4831a75b99ee175ae733375a5196c756cf263749457da741a191f7378a5de72a44a3f722539c57221c95471fa85f271b5d691714fbe2a70b99b7770ab914c70ab459c7065668870425a697009635a6fe5bf1f6fb0d6476f764dcf6f1c74b16f1707f06f1626326efdf2d16e31f9956e0285ca6dc6e6656d448435
  | 6, 6 => 0xa0d349dca04b4ccf9fe748919f5106079f328e169de3d38e9dc423759da5db939d45752e9d3813939c6c6a7d9c0aa5ac9b98ebb19b33724d9ac1b7529ac1b0b29a023bb999af525299520c1197f5783897f2084f97a9cee3977cf53e96c5d00496c5216b96765a549675d52a952ba3e994f379a4942e5406941b8b30941383c093e1238093b109d4933a0f4592dfd15a925f79a791eeb08e915eb73c913d1e6e900a59cb8fe59d7c8f881c218f5e5b8f8ee638be8e622a3e8e606cdb8dba5b838d7ef0f08d4c36f08d40f6f38d05e19e8cec0a2b8cdb9e198ca0c3288c48c40b8b9fcc098b740e4d8b24a6f68b2422d189ccfdcc890e09fe88ad70348807fee3
  | 6, 7 => 0xb65b22dab63afdeab55bf2e4b53515ddb50012d4b4f82930b445fd24b3a8e8dab39f8bcbb37d4853b301a8eab238ce8cb21a17efb20a6c61b1c02771b068ef45b024cba7afd9bab4afb46ae1afac2a86ae8adecfae539616ae397018adfc73a0adab0ba8ad920b9aad53efd2acde5b1dac7fdd07ac3c8ddbac1819bbac0b3de5abf94c1cabdd4931aba36734aae46116a9c7aeefa8c9bcc0a81da949a7f6a02ca6e6e17da6a272ada63e2dc7a5940d64a543b88ea4edac6ba4ea2474a4a0a765a48fed57a42e7d49a3c70e6da366136ba33609c6a26647dea24b6072a22fb7efa225edf4a1ee93e6a1c8be58a1c302efa164892da1314b63a116beb7a1118068
  | 6, 8 => 0xcba6c32dcb392cb0cae38feccab14746ca9d3bcfca889f4dca7af238ca637921c9b4237fc98b56cbc9439cb4c8596960c6d95c72c6921207c5cf0c20c5c3c72fc4f72b7ec4eb3e84c4e5caf4c4badccdc405e489c39f0062c2e5663cc2b588b1c291b920c289b0abc1b38483c18e893ec13b2862c11ed75ac0be44adc067cfb8bfe084e4bf5f408abf59f732bf446e33bf39e588bf191d62bee0de68bcc90136bcb3f6e3bcabc2f8bc9598ebbc808102bc3df563bbdce0babb0953a8bab34785ba99d89bba7a02d3ba71f58dba2f803eba1a5619b9e39933b964072fb96108cfb8fe54d8b8f756e3b8da0bd6b8ab96dcb7c7e4d7b779da97b6ca3547b660d648
  | 6, 9 => 0xe5ef5695e5b7cd81e4c1734fe4647e7de45cd070e3f8df86e3f83333e3a6d338e37b72bee2f08640e29f61bee28af75fe278e218e2336c3ce16dda43e15be786e0ed13e1e0530d16e016026ddfaa3fa6df4548b4ddd2b10fddb95492dda12460dd1c577fdc8b009fdbd7c590db38a892daf6f65ddab18f2fd9fa6539d968b742d9649b7cd887ed8fd8746a21d8379612d6d77360d65e28e8d5b20becd57b893ed539c612d469be56d45ecb3ed42af34ad3e669d4d3361101d3144097d2f0e9c9d1e9e6b8d1689515d043bda2cf5f83f5cf1b9606cedd1da1ceb9f7dbce1b2fbbce0e7ee9cde42ec0cd9b62cbcd801498cd3da889ccbadeb7cbdd043fcbb9cd70
  | 6, 10 => 0xffb5fb8eff5aad7fff1e5b36ff1398f3feeb3ebcfdcd1781fdcc0564fd87080dfd110da5fcf39d59fcbec5f3fc584d5efbbf08cefb8f3bbaf9c7d885f99b4b21f8457a77f7fd732ef792e894f7597caff70d0bb5f69d2f09f62cc758f5ffaae9f5d78a13f5389e9af490ecd5f47430eef416c4d1f3cf4be5f3cec7c3f2b8df46f17e47dbf0dd1021eff68111ef7d8045ef2f55cceef51199eec97fabed4dd1b0ecc25f31ec816324ec7154e2ec428274ebf1f479eae06d6dead6ecddeac8dcd9ea7df53ae9c9c362e9c3a3c5e97d9a48e97be493e964bf72e9588eede8cdeabbe80e3787e7c2e805e7ac0757e704dad0e6ecfa57e69a245be62a4ff5
  | 7, 0 => 0x708e14206f1647006eb86ba06e6a5af06e51c2a06e007f306da9beb06cb4f9006a7373d0619c88905f27b27058b0cfc056b3734054191a10531292b052a474c051f44d7051def140508f76c04e3e22c04dec94f04d5744f04b838b30484cc9b047e33be046c56c7045ad592043d53af04370225042f063b03fd3d6703f2f3f403ef893903ec4e1803b66013039d8bc8039ca40c037b898703688d6502ed822502d6b59702c3a51a02a5da0702884e510285c8da027125bd026b0ef8024a68570241e29601d9bbc601c0a2e701b36e5001626240014b17eb0145ee08012c324b010c7b6f00fd4d7500bd337000a76d26008cadbf00887260003959e70026efe0
  | 7, 1 => 0xe9ae28d0e977a600e6fa2b50e4917a70e393a150e34febe0e150fb00de89fb60ccacdd60c902a490c8712ea0c7697f70c7135af0c703de10c52304c0c18f2de0c0a8b450bfd43840bcbc8620baf790e0ba052fb0b9faaee0b9a2f320b802fe30b6f40850b4d23150b4507a70b37d2940b37ca880b3753da0aef37990aec1de60ac65b250ab1d04f0a8910280a8682730a35e04f0a2b19e90a15f3e709e8b8d709e815d909d2cdcf09bba5df09a901a9098f4acd097f320209717e680940c292090bc3260908571508b4d95c089e00ac089a90f10891d3ec087bc6d50863fbfc085d631f07f99ff407dca6b807b3f6a50777873807689f95075b52c5072f29c4
  | 7, 2 => 0x1656649f165248d9163d2d17162a77ff1626f008161db57d15e7beba15e1007b15c9631715c14435159bd474158ea45c158e70301588fb131525436f151fd902150d896314e9bf2214de0a0414cf928c14a557e0149703f3143cdd421404aaa313f42cec13df42de13cf6c7313cca60e13b644a21385109f1300b68012c994d3126cc6161269369b124f981e124b489e11fd0d5211ed677b11ca90d311949130115dfbf9115b7150113ef71311333a971129b4bb1100ace410fa400110f75cf310c2f50510b4a9cd10820ec2106f59aa105286ac10315fad10048b0e0fdc72e50fc78a690fc703630f03be340f00ef090f00e8f20efd1d8f0ef3b7fd0ef32bf1
  | 7, 3 => 0x1fc528921f5c86281f0ebbb21efb0e661ed15e401eced72e1e9a3b961e51f3791e455c2c1e320d4e1e2997161e22fe391e1359b71e0bcd4b1df8bd821df416091de21e2a1db2a8401d971fe11d79596f1d63285b1d3c2d0e1d172a851cd19f961cbc460c1c9b82401c8bd1f21c748d341c71e4881b1bdf051b10e6f41b072cbb1aefe2661ae84c021ae187861ad056141ace148f1a8ed1bd1a8af6b41a82b8fc1a4084d81a39ebfb1a0cca671a0c677b1a0a04dc19f6988819edad7f19c2d88119bff79919bdb68d19011df9188ddd57187148f91823ad111815c0da17e67a6017de2a04179f56e0173cff5e171e1a7d1706d02816b96edf16ac241d165ad6cc
  | 7, 4 => 0x274327e326eb0ba526a40c752671e17126668a4326653d7e263cde682634f4c4263428a3262a02d82604191425fe02b425f6fac725d19b4025b64e9e259602d1258993a2253bc92c252dcab1251ff9a0250a137524d1ae5b24a7126b246cacb824115f1d23daaaca23d66c0123ae3ad023a126b0239e6b4b237f6d08233bb589230f3d0b22ee679722d4f88022cbbd5722c9928a22bed460227eed5022776461226f8be6225d151d2246f047224692d022178907220de88921c8a7c121af3d4421aef5ac2182218f2175bda52174f9112169b057215c99cb214a7dcd2116864820cf6a4720b3af6f20ae55402086e9f0207ba2a32078c91f2015e99120041863
  | 7, 5 => 0x2f3605002eea13e72ee83a8a2edc79862ec3067e2ea2529b2e5b0b2a2e5488252e0e63d32de207d32de1a7bd2dcabd7e2d920e5c2d8fa4172d3c4e342d2583f22cff58222cd3970b2cc663a72cbc7aba2cb24ee02ca68d6a2bf013192bdcebf62bba257a2bb31bf82ba14e5f2b9362072b895bc02b57f9062b41ce8e2b03cfe62ae907422adb17f52aafe87f2a9b74072a97ccdf2a84f4352a71b0ff2a6230c02a5c92ff2a23497e2a16d76a29f8957f29e3487529dbb78d29666aaa293a71f929018c1128f4c9af28e7344628d8faf328ccdb7c28c747de28a985ec289969d02879f2b5282aaa3b2822d25f280700db27daf61927c49a3a279ef90527805611
  | 7, 6 => 0x380135dd37b0ce07378e14053786d8fd376289433730aaf536c2c61036b585e236b1bf2b369d1aea3633f71235d1a1ce357ec456357a787a354c3743352a871634fe6ccd34dbcbf634c0a98034b1ebf234a3be493489fd6b347ab70e345b762c3455f3d3343c79b93433f148342ef2dd33f2544533a2557d338ca33333809181335385683352c3963315346132ff6be832f05017328181fc327dfa0532607e9c32593d7331e86e6d31db9e1631bd82ed31ac721c31980a4b311d50783104722e30fdd95130fd7c3030fc9c9530d6ab4330cc821c30c1874830bcf9423096061d3084f21b300cc547300855542f9746aa2f97392e2f8cd8d72f4f3ae72f497c34
  | 7, 7 => 0x3f6e21d43f66c3a93f2e5e1d3f1870c53ed82e5f3ecaee313ec2225c3e7a741d3e70b0463e4b1ee13e47ef593e365d9a3e2400eb3dfd546b3df1af803dbcd7213db3300b3d96ae563d8a41553d6d90453d45f12b3d459d153d41f7523d2edc593d0b30453cd70c963c766e513c763adf3c6f7c3c3c2e3a943c018eec3bbfd1513bb7bdcc3bae26813b8770e43b4f2ebc3b3596cf3b0164463af7f12a3a7717aa3a6769953a24e7783a12801f3a0ea20039c4b5a939c3ebeb39bab40c39b6d15139ab11f43976a0a9395d73d2395d477e395cdeed392b66a4390fcfdc390150a338d1d5df38b37c9b388cd087387ce917386169bc3844886a383f0611380140bd
  | 7, 8 => 0x481ce81547f4ffc1479b849847575b0e472b46ac4729ca9d4723bd61471a17ac470c69ff46ec3db946eb99b446dbfe3246b854d246b03d2f468e74ce466de167464014534634331746189aea4611317c45f90d0d45eb763a45b5c21a4598f8e7455bb31c45553f884552fee74537fad14523356844f1bd3d44e90a1544e2eafd44c3d0ab448c9cec445e0ad84410d9a143c02be14394784743865724434ed347434e2aa44336aed8431e5fe642eea78f4290cded428bfec14286ca78427afdc5424d1e5142308009422a4e424207394041fe401641dca50e41c1df4a41af948d417fc0944128b85840f8443e40bc82d5407c8821406732c93fd297383fa462ac
  | 7, 9 => 0x4e0ac3704e08ec434e04f6154deb8f024ddf04e94ddc3f5e4dd8066a4daf738d4d8ff10f4d745a754d7353e94d599d444cafc42b4ca25f544ca055284c9c28014c958f244c905d3b4c8d97b04c87408b4c83a5fa4c6437ef4c5619084c4da15a4c1cf3cc4bfed9194be9b81f4be803844be2eb4c4bdef1464bdc2bbb4bd606374b9ba3ea4b78277d4b1ddb444b19e1294b0bb0284b04e2a14b00a1724acb698b4aa582d64aa167104a8b9c8d4a77870c4a394cfa4a1511f049dd75b749dc731d49c38200498c6bec497461a6496638ed495a9597494dc8ea493db084493c1125493bd0c7491384b748ee065148be4be248bd39c5484b38dc48471d16483e998a
  | 7, 10 => 0x56b3e7e056996fef56903c2055eca32755e8acb9559ae24355999c045566d9d95506e36754ff352254f1538154edeb3854d16d1a54984cb35497707f54907275548765b65476faa3545a9bac543448ec5410e65d53fe502253e2c52953b74a9a53a4f46553877f18536a91e253489516533f520a52e1701d529265b75283bea7520bfec05209393551f3d5ae51cf51f151bceae651acce62515f63465156c23f51413f6d513cafa55123498050e58228508cb812508636e150495e425033f4515025c54b5020cc434fce385c4fc6a8b04f7e7cf44f7385d94f52bb704f475a144ef101be4eddeff44e6507c84e5923134e4888c44e4481e94e2ccf5f4e2c18c3
  | 7, 11 => 0x5fe289355fd6dc105fbf91bb5f4173ee5f13bdfb5ef789045ec9502f5eb4d85a5eab79985ea340ce5e9287d65e84028c5e7a70745e21f32a5e12b3985de5ef405ddd22a35da550395d8b50955d7c42285d745ae15d3e28165d378f395cffb3df5cf5910d5c6f06355c3cee1c5c16ec3d5c13b8715bf9ce315bf34b495be9bf4c5bcfa0de5bc1c96e5bb5aa935b56835f5b4549cd5b2f385c5b21f82e5b0e71645ac5f2ec5aa9b1995a1bbdbb5a04736659e6eac659c7dc1a59b96e7759b0721d5973576b593190ac5922ea8658a725f35889655a585f81d558572761584611ff5835900e5829c5eb5810bbf357efe95c57e3f66c56e1778d56cf2e8f56b5173b
  | 7, 12 => 0x6a5d6d8d6a24b6106a0a68cd69dc7ee56994648369837526692ad355687dea256875f8cb67f8662167dfa94067d199da67ced44f678286006770f19467626fc167480a9867185fea66fc8cd366e9484066a365fb669225b266769177662ab7876602d47965fb578f65f834e665cb6ba36574781f65539065650c761a650c1779650b8bc765019c1564d481e5645d12ab640f48356401096263e67dd563d7187c63abe7b763a10d956358c3c3630a18df62f9466b62f2ad8e62e09b4262c2cbd062b1cd7f623f3de06236c44d622700646219dbb561f1b53461cbdcd66183c21461824b9e6150bc8e612363dc60ecd1d060eb032f607c51dc606b45c56036b916
  | 7, 13 => 0x72b1571272562a0c721be5d9721a85c371f0a60171b922287154a61b715454587114574c70d40c7e709b34bc708f8134708c04e070833a4e707fc9aa706a167b705ddad5705a60a27041b6be703e3a6a703d20ac702f2652700816366f61bd9c6f3caa386f2fc79b6f14064c6f0d31046eeaaa406ed9ebf36e9a90b96e93a4626e4e2b0c6e43f5286e22980c6dfb91876d3d738d6cfe579d6cf638bd6cf4bea56cf2899a6cec92016ceafa406ccc074e6ca2f2a26c895a616c5f0b096c55282c6c5157fa6c30ddd46bb9b00a6b8bccd76b828e3b6b7f01cc6b34f9f16b12ba756b04a4196ad8341f6acac4746ac6aa1c6abfb9166ab02d106a9942516a71bd54
  | 7, 14 => 0x7c99a72f7c8bd1457c5e952b7c5e48357c5a822b7c35fc257c107dbf7bf7c5337beaa2cf7b7562417b4e07a07b35e3317b2a396c7b205a2c7ad042277abe18eb7ab94d377aac74f27a8277b17a43d3547a33cbf27a18cae87a12264779fe75a079f6d08479f31e1879a807f8799f5dd5799058d5796ca7a07907e91678cf450c78c5d11c78bfb35978a679a9786ac26e77a161877791050e776d562d776b85a17759196a7756b3d07753971177210dc97708e95a76f2570576dcffa0760bd12475bb765a758df98c7570a549756ed07475517b827522dad3746f70fc746eb0957468dbe8743ee0ce738713bb73631c9173405c5673199b9272f1848772bce2ca
  | 7, 15 => 0x82729e0282688dbc8268524c8266625e82649a2082517189821ac346821844638215a08081a40185818950bd81632176816145a2815f16448159c9f08142ead8813e4678813bbc6e81382746812eddf980c9e8bc80b062338096d1e3809451948090e31c806297bd802b49f2801ede117ffa9d427ff077797fd1139b7fb6c9d67f6e81b97f34ac6f7f16c98d7ee2ae6c7ec6f2887ebd748f7eaf71887e8f65687e8a63617e8830077e6a34f27e5bbcb07e3a8bc17e2c17d27e1cc0b37e01dd267dd0fff87dcb54507dbeb6377d7f39fa7d65569f7d5c7fdc7d475ee27d43dbcd7d2cd0197d2177ed7d1437bf7d0eb5667cfc958b7cf9946c7cea88a37cd4847c
  | 7, 16 => 0x89fc154189d827e989b5f81089b4ce24898c180c8977fe13895177728949df098923114b88de689b88dc4f8288d88a2d88856b3a8850a225880cee8687fb68ad87ef607b87c5dd0987bd0df2878952178775b44a876543ae875cc5a7875bae1686e9adc286d2dcde86cc72ee86c9ad6386c4cffe8698f6258687d549866b0c848658576c86543c5d8647bd1d8645f255857a9b80856cfa65856331c0852758b684e0a4b384a63bd984a2a973848f9194847892e4841b1ca4840328a083fff40483fe0d7283f14c6a83e6ada883b3d10983ae5f9e83a8ae4f8398e332839770f6836bd5b083631c428334e44f833473b68319158283044c6082c487938279280b
  | 7, 17 => 0x943e2f7c93e5cbe993dd62a993c53f13939eb107937bc7e4933652cc931838199303171f92f47ab592cbdb9a92a543ce9274cfb49248a43492479861921a007291d10b0191cd47c691a1805b91945fd99162ab099148ac6d9146956391462c02913fc5b2913362cd9113a2ba910866ae90fc68cc90fb7e4b90f0952e90e37b6190dcb83e9066cae390660a74901edd429004c8ca8fb2717f8f89be728f7116658f5a87fa8f4736618f156fc48f0c51aa8eea1bbb8eb422b48e51afca8e0bc07a8dc931fe8d93fd858d32f1478d2a907c8d126c0d8cd53edd8ca26ca18c5bedf68be421fe8bc23f968b58077c8ac43c358a9fcdc48a55d2268a3541e58a344baf
  | 7, 18 => 0x9a90102d9a8db0ae9a79d5be9a61f4169a5d01ff9a552cae9a3e723999facf1d99c3a88c99a96ef699a3ea32998c3f899982f66d9964da9a995b9451994f053599229835991dcefd9916efcd98f6b6c898ede31198deb09c98d7655998a7d2229886f9ef987606ad985889a89856b9959846992d9841accc98283c37981f8bc4980233ce97ec0a0897cdb1f897aebae597a7e2809748622597014a5796ec295d96dbb83896c38503967f0342966c1a7096673857965f42d8961afb0d96150724960ed426960312b095e573ed95cb81c595a3c70c95962b7395738f3a95728213955aa24e9555fc9695280ea894f59e5e94eb329394750ca2946084ed943f0d86
  | 7, 19 => 0xa3c54633a39daa41a38c8de9a38b0130a359989fa3556107a323c780a2af6169a294f7bea24894e6a23c6f93a1f52c42a1f04adca1d49452a1c5e9b8a1bba7cca1af4b50a17cfcbda0c97d86a0c6f477a0801229a07a6f98a0761805a020cf0b9f73db939f7086619f473ef19f361b5e9f2f26c99f19e2ab9ee33ce79edce2429ed032089e9bcccd9e8267929e4b06549e1e2fe69e0e98239e0187559dede79d9de3e15b9dbfc3e49daefebd9d8b78239d6134479d3bb7589d1299bd9d0f26c79d0baa739cf785229cda5ec39cbc98229ca0039b9c8253ef9c5f67f29c2e87b69c1df2869c0dd3d39bc0095d9b875ffd9b680f909b0e5f319b08f7629ae143e9
  | 7, 20 => 0xac523555ac366f69ac2d1129ac1afb15ac0fcd90abc91156aba17a17ab8d39dcab739c09ab6ca4f9ab63763cab53afa1ab392a54ab2b35feab1e6490aaaf3a22aaad788aaaa477dfaa85986baa5056b2aa34e810aa1d5a1caa0a9491a9f31830a9ef7099a9e9659da9dc256fa9cf8fa6a9c70475a9c19100a98b533fa9430d46a92d13a9a92cf8e1a8ddedc8a8a11807a84fa4dfa84c7657a82e5aaba7beda6da7b04a97a76d6ab2a7643be9a7501816a74fe7baa6daaecca6b712faa699e0a7a638dc61a616e4bfa610798ba5f3d264a5ecd2b1a5b7b460a52e01a8a52c2a0da513dd9ba500c3e0a4d55030a46037bda44f2b4aa421071aa40160d4a3d65963
  | 7, 21 => 0xb47f156fb46dded8b45d2689b4098ec8b3e5304db3dc40a1b37d6ce8b36ab6fab363f10bb34a013ab2e6f780b272050ab253f4acb21ad128b2115aa0b1ea7882b1d378c2b1c98c10b1c24a7fb1935d20b15d032fb12eba5eb125e16cb123c7cdb112c5bab0c7f7c4b0c15dc9b082e866b06b73f1b044a1abb02f8b89b0040d53afe89d7eafd6c359afbdde2cafb46ae1afa095e0af9e39efaf702828af52cb6aaf489187aefb9329aef8cd9eaee8334faedc33f9aeac7f4fae73f8f6ae42d19aae322b3fae31beeaadf88a58adf4e34bade460c9ada54cd5ad6fd6bfad3007c6ad17eb54acf5c393acbd1471acabc3d2ac9e83a4ac9d4b7eac65e7a8ac5bd2c7
  | 7, 22 => 0xbcb499b3bcac7970bc53f60abc40f28bbbfa41b6bbe8989fbbe2090bbbdc97b0bbc864ccbbc3745abba7e2a8bb70eca8bb4387a2bb3418a8bb30c93fbaf5f67dbae4bf4cbace1b3bbaa00935ba1a5619ba0ae387b9ef2732b9ea9069b9a4f6d3b9509c4ab94cd0e8b9388b3db9375b9fb874fc83b84bc6d0b8364a28b7fe05cdb7d04792b7c8b347b7b5fe2fb78e6097b754e947b753c938b71603e4b7071ed1b6d0dfbbb6c626e1b6b77083b63473b7b60de1c1b60c7992b5d0df42b5c72fceb5b6ba14b5b29e4eb5ae0107b5a4d64fb5a3bbd3b574d8fab5678a0cb55bb435b5582c3eb54cfe78b54488cab50de9bfb50cda0bb50a61c8b4cd11d0b48a66c7
  | 7, 23 => 0xc5336dafc5321e52c53154c8c52bd675c5186684c4f5ac40c4a1cf13c490a242c47e3942c465a25dc43be9b6c42598aac3ede37cc3ec82f8c3d27677c3b5201bc398714fc3246cf4c313fc70c2dee86bc2d18c7bc2ac82fec2aac395c25a4aa1c25696b2c24e5a2fc244f79fc2394fe8c2236c9fc1a7f180c184a1acc17e92afc15d3254c12b4a28c1206a73c11c134cc0f31e4bc0d6131ac0c99b53c0c5b77bc0b8bcd5c0aad342c05b6139c047c27ec03e47a5bffe1095bff9f808bfd91259bfb78c9abf7ad17dbf6b2baebf5f408abf2df6e9bf16cc31bf127549bec24377be3fb74cbe3316a8be14056cbe05e5d7be001364bdb248eebda3342ebd166e26
  | 7, 24 => 0xcd274301ccd6c374ccb985a7ccb0237dcc9ce5a2cc8bc1fbcc6b54afcc669e25cc5fad97cc478247cc2b7762cc2a4790cbfe090ecbdc9702cbc5e90bcb9fec7acb64243acb529d26cb4fd79bcb48f4f9cb214f4fcb176c72cb03894ccad384d9ca6ad993ca0578e5c9f7080bc9e74de4c9e741a6c9da876dc9b8d592c9b4237fc992870bc96865f5c94813a0c945605bc92452bec8fa492ac8c84686c8ab8a9fc8a2afbdc88d7966c87f4718c8673e74c80901c9c7fd67a1c7e7b523c7d6f5bac7cf6e20c7b1a5d8c7adb006c76058dbc7383d11c6ebced0c6ea729bc61e73d1c5e5c489c59b4121c590bfb9c56630fac55a2346c5464492c537b917c53766f3
  | 7, 25 => 0xd3bbcba1d39c51fed387fbd7d3401f0ad32725d8d323907bd3208cfbd30e7a80d2dccc7ed2d5c605d2ccfe06d2bf91f9d275bea4d2606753d240b5b8d2218c4dd202a09cd1ebd38cd1e9c3d5d1d3c1d7d16d7dc2d15e44fed15ac9f2d15ac8aad140a754d130158dd10c8ecdd1012d1bd0f9b3c2d0d19668d0ced0ddd064c7a3d0563805d04e8caed045cd86d02cc86ad02833bad024ef3bd0100f4bd004bb7dd000c238cfed7128cfe00e55cfdc54c3cfcce651cf8e34becf40c71fcf03fb04cf007eb0cefcf6b9cec838b8ce860bb7ce7418f4ce143b7dcde4a846cde42ec0cdb5eb8acd955fcccd846b84cd7b9949cd71b66ccd425d48cd2dcdf1cd2b12f3
  | 7, 26 => 0xdbb49797dba99926db9f05f1db57c61adb205071daf48989dae8fa02dad6d1dddad2c205dab1d0d2daa84752da9b2f8cda706628d9ec8cf9d9bea2ced98e2eb4d969bdaed944bbf7d8b3a6c1d8abc992d8702551d84cc917d83d9c09d8322b54d825779ad8211faad7f90f4ad7f715ffd7f3419cd7e9df34d7dd3e8cd7a4dddfd79fc674d791f789d739dc77d71006a7d6cee20ad69cffafd670a0d3d63f6913d633f60ad615db57d6037abbd600bbaed600ba5dd5fe0f03d5f63ab4d5aab7c9d582a74bd5669d3bd517a3b0d515bb5fd4eb6a13d4cc00b5d45ecb3ed45cea96d4550fcad43ee6d4d42dbc0fd40d082cd3e51f19d3ceed02d3c7b23dd3bf3db6
  | 7, 27 => 0xe2f11c14e2ecde1be2df367fe2b390b0e2acace3e2a5312be2997e16e26e299fe25b2778e2225662e1e899f6e1df7134e1db59c8e1d9f1d3e1d7d1d1e1b70465e1a96f2de1a2321ce193e6c9e182e072e17f25fde15be786e13de105e11b01c6e0eda1dbe0dd078ce0a04c60e02fe6a6e02ea024e0277a65e01cd84ae01c9ac7dff0c459dfdf8bdfdfc13122df71e8a8df669d13df65bab4df358e02df1f8867decd7d82de547bccde50faa1de495e59de2b43a6de1622acde096a95ddbba01fddae5ff1dda7b50cdd7740f2dd5f9754dd455094dd2d0bffdcf8725bdcc11cffdcae06e2dca5f28adc2f9540dc203b73dc198727dc16dd87dbef145fdbbbd8b2
  | 7, 28 => 0xea74a873ea72a264ea5ac554ea4dbb54ea2a57a9e9f35729e9d6bf0ce9d38161e9d2a346e9cd6afbe9c8c069e988f496e984d8d0e97d9a48e96eb876e93d17c1e8eb90d0e8df48b8e8b96856e8a85c02e8a59ddce8975068e857d366e83f33b2e82947f4e7f9ecdfe7d186bee7911db5e75d9edee754169de7216365e6fbda0de668c321e6422b07e603d098e5fdd998e5ef5695e5e99108e5d3c32de5c35f4fe5abbc3ae59bc692e592816be5661d35e55f3bdfe50ddaaae4d7559fe4b57172e485ba91e453c108e44858dae435a3c2e406020be3fe676ce3e115d3e3d9d697e3d48edae3c0d0a5e3aa4360e35afae6e3375186e32c2062e3240b5ce31ab5a9
  | 7, 29 => 0xf1e5d68df1e4141cf180fe26f170cccdf12f6228f106132ff0e7b5d2f0e6f45bf0ca90eaf0b3f493f0a4b23ff0521c0af042d506f008d9a9efd50b66ef8121b8ef5ebdf8ef2bee39ef241b62ef1fb1aaef189e53ef0bdef8eeb842ceee9f484bee587d50ee5747ccee0f2c2aedceb31bedc55d3dedc280a3edc161b4edb5ee6dedb54efbedb4ffc6edb1d2a7ed8a5f49ed853575ed784389ed772186ed565736ed489653ed44dcb7ed42172ced3c94d3ed1bd33becc85af6ecc76e41ecc76811ecb0f16cec8630b2ec84cd3dec1a5c24ebc656c8ebc47e3debadf6cfeb6727f9eb600aeeeb477ce2eb3c8130ead19e9beab89a10eab87239eab46117ea7fb8f7
  | 7, 30 => 0xf8aa079bf87247fdf8652d4af85763bff8452433f8230059f7f60feef7ae3510f7a0f4e2f7481018f72cb833f6ea807df6c177d0f6b5523af6851e78f67d4f56f67d3293f6728ad6f6685a38f665e77af6122c9ef5fd26dcf5ef30d3f5d119b6f5c7b933f5aa601df54ef452f53ae9b1f4f61812f4dc82a0f4d3bca8f4cad83af4c72f4ef4b8e350f4b52652f4a67251f494a606f48dc47df48935bff47d0dc4f47d0d34f47c8197f4216b0bf3e65ab9f3c522d2f3c3f0e4f3baf121f3b7e2a4f39b116df38ac399f3667e36f342bbfbf2f00546f2cf0fadf29d48ebf2967310f27cd53cf26323a3f2467e6df2437fedf234ecb7f1f7d9c2f1ee5b8bf1eb37ae
  | 7, 31 => 0xffd04390ffa3360effa0c399ff9ef5d2ff8e5b83ff797c13ff7515ceff5f3e72feff169ffea131e0fe890284fe8323fafe7dc287fe399fe7fe204b9ffdd85e3dfdcd1781fdb433d5fdacc1effd9c6aa0fd44abd8fd1521c2fd0886c5fcdc979dfcce3241fcb2b799fc792c06fc6db308fc6a6169fc671ccbfc5fb3e8fc5978d2fc23788dfc015feffbc7885bfbc6e395fb44f4a7fb394d56fb3400ebfb160008faf72a31faebec65facbcf63faa06856fa824da3fa6d2ca9f9fb3edcf9f6ba5df9dc8960f98415fcf9573119f944ca77f928661ef8e643b8f8e4b3acf8d54773f8b68fc1
  | 8, 0 => 0x18be3e0017e236e6179e92531795e897168f19c116410bfc15c9f8f41526407d151fd8b114e4c63814d8760714a557e013e03d4013d5d671137eadc713741cbf13525e141344524f12afea6012621fea12034bf411f56dd811a74fbc1134d98b1133706110fb98ac10cf47f71081f41a100673930ff72b020f8b0a810f4b63b70f3fa5900ebc67fb0dadfa5a0d4b7f020c7be21b0c5d09e50c3965cf0c0d30c80bfe0a830b0c56a20b0609310a944c7d0a7c280e0a1fa6d609362f25090539cd089092cb0833f08107778738072f7f9a06e1b5240630f1ee04d926380455b239039fa6b5030285c302c61e3b02364b0c02211b0c0207384501203cb5011ae94c
  | 8, 1 => 0x2d8fa4172d8ab2772d85324f2d3767d92ccb26342ca68d6a2c6d94d32c54b4db2c07c3d52b6edaf12b61d0852b1fd4852b18875c2ae1f8ba2a56ef152a23fcd82a134ad929cf964b299e18fb28e43b1e28d3e30728d33cda28c93b4a286ba29d27e9a6bc27b71d74279ef9052788a41f26bb1858264ef7d7261184d22603f20d25b8ea7e25050bbd24b74147247c3e7f24582c8423d66c0123c8f7f1239cfdf32337f35b211ed87820e76f1520d7c66920d53b2f20d44a15209f67772073dbac1f233dd11d6cc1251d29cf891cf51ab41ceb37d71ca7503e1c726da01bcad3701ac0a6871a69146e19cec221198c7073194af0fa191da051190c087619056fde
  | 8, 2 => 0x41a5e610416b83fa41579f7d4129e34b41270551411db98440cb005240c24e1740bb7374404bf1994005044c3fb6052e3f3c68383f2f8ff33ea9d6383e8e344a3e70b6583d4653de3cecc7523b6409d33accaced3ac0c3fa3ab903833a4ff25939fd135939a40a08394fb8b4392c4c5d38bf936638b5980338334b8d379bce51378e462f3758d8c1367039433665029135d682b23570ed5834ee810e34875c15342ef2dd3415ef4933af252d3380ffa732c16d4032b0d2f1327bf053326090e2322fe9df316461b03157935130f8a76830ef0df930dfb2f8306723462fff0f0b2f822b562ecb0af82e8161812e33970b2e1d54c32de250752dc2dfc42da4c511
  | 8, 3 => 0x54faa4b654c4023054acda405497707f536d36bc52f4ce4052d9dbb352c74340529774c25288adbf528778155259d3f651e8ca4851b693ab5184b15050a4bc875024b8534ff417044fd860234fd5168d4f18773d4ef8d9b44df743f24d654bd94d625a1e4d54562f4d1f0d0a4c5619084bb054c54b7de2204b79a6c14a91f7fa4974c047493fdda948f2133348ecdfec48c49ed048be4be248812873485d335648262bfc47e83f48479eb2bf4750e8494747e7a84732c7a14729fcca46a7880d467d24f3462e36a1462a81b745ec0c41458bae09454ab35b451c491b44a1f91244542e9c443d19be4340ea8c431145a4422334834210a9cf41dca50e41bedf38
  | 8, 4 => 0x65386bc5641f1403632f3cb562e4a8246256236e623d59bb61ef8f4561ea5a3f61c4ca0961aab76f619d587e6182ff096176ff93615cecf961437d3a60de9ed7600ff45b5ffebdc45fe8db155efb95e65ed814615ec0a0d45e7a70745e76f40d5e46c38d5e2929975e10b92b5dfdfb1f5df314645d7a95f95d5a6afc5d220a4f5cf92bd15cd9d4965ccd19515c6d87de5c09abb45be9bf4c5bbbe13e5b9c324c5b4549cd5b104e755b0a368f5b03cc9f5b0107145ab837c45ab1743c5aa50f235a9e160e5a659f515a5db14f5a3189ca5a04d7e259e3bf545985c23758d9d41758afec955843cc1456fbbfa656cab36256bc14ea5628883b555817c9551c322b
  | 8, 5 => 0x778082467761408c775fe21d76f5200b769239d87656ba3b763302ef75f5044775ae762f757993917546e97a74b531aa744b2fc6741e5852741abbac73effae773e2a59b73d65445739aba4d737eae2a737e3fee72f0848b712eded37124643071219ea5709f29e0709007b36ffb47d66fefbffa6fed42076e9f6f316e4858996deb298d6ddf9bf86ddf391b6d7021b16d4e497e6ce1db266ccba2d86c9dac1a6c7230226be756ea6bc50eb06ba28d866b6945db6ab65cf36aad1ab569f4777369a020e96990f250694327da692341af68fd01ac68cac9576810f87c67fe436467f4ec4c66a00faf6633c4bb661c891c65a9e55465a3f96a6589e6d0657e3cb1
  | 8, 6 => 0x873abcfc873a781286b12f5d869920c38679d8ee863e8dca862c0e7885d3cf8785618e7784a4eb0984554d6183f51b8583a7510f8379858d836bd5b08335bccb82912c5381825f16817a4a49814eb243813494a080f867438096d1e380761e00805cdfa18028538a7f4e6f717f4caa8d7eb1fcf27e6dab6a7e64327c7e439ce07e29b6107dc3de7e7dbe67387d8efbe07caee35a7cacc4a47c9d6db97c6652a27c5cd0ed7c35fc257bf5a68f7be224367b71e4607b6994847b560a617b4f81ea7b34b1e67adff66a7a915ed17a7d51517a4dbe1a7a4a86af79fe75a079fcbc3979dacc40799058d578bbf1df789c2ad678684b4e7845acd6781bbe8877f911f8
  | 8, 7 => 0x9953801d98ede3119856c76d977ecc11973ed5bb973e1753971b78fa96f806e596bfd52d9631d63d961097e395f6170295dafd7595a5e402946db52f943c37c09415222e9403e07a93ef512a93ed392e936e5d7d9354b5ac92e0a5cc92b76c1d9292db56924c0e4492251e76913ca0a890f3b9b0909eb9969016997d90063eec8fd5b8278f50254b8f15c2b78ed83cbc8ebcff4e8e8a72468e53f6198e51afca8e446f9c8e2a5d028dbb17a38d7050208d6ad0bf8d0962348cf9d90f8cf5db518cac0e998ca08ee28bf9ac1f8bf8ef468b313f378af699a08a80765f8a59084f8a31c0758a2c30a989e55ab888895147887fc3178836d17687d44ae6878bfb77
  | 8, 8 => 0xac857047abdc3790aba938e9aba72f48ab8d39dcab8343f3ab5143c1ab31a285aaf8f363aaab0016aa913bfaaa8f5ebaaa0ea173a9167427a89c5e09a87d0737a86d7689a82ce72ba7b45779a7451c10a6ca2c42a69ea38aa6132c8fa5979a20a570bcdca54897d8a53e5d47a493f4f9a445f1fca3bc95ada390573ea32a8da4a2dc573ea2b5914ca2856c09a23a47c4a22ad984a1f93924a1817081a1227608a0cdf1f5a0580e3aa01ea3699fdffdca9fabd1cf9e7fde839dd2a47e9d99e6009d88b8ae9d74f3089d5b548d9d4346a79cf57c319c702a6a9c35912b9c2db8489b2729919a6fb1559a412a469a1ae87b99f3538199e605dd99b0d3c299563c29
  | 8, 9 => 0xc2054b3fc1c7c6d9c1905420c0b1d38bc0acaabbc0847af0c01f313fbf932072bf604b5fbf45b7d7be9151c1bdadf2e6bceb6dddbcd86f7ebca76cc7bc9a7581bc61b383bc4588b9bbec2fc5bb73ec4ebb57e24fbb004d94baf6b536bac7e909ba7e2584ba51b58aba094e04b9797ea2b91bb9acb91526ddb8a6039ab87c35b6b7f3667ab6e81122b5c96880b574d8fab4cd11d0b4c678f3b48598e4b3a73663b38bd90ab36f1e86b359fd8cb3491b5db3294770b2f97e81b2eae545b270e6dfb1c7f7b8b1b9b89cb1aaa775b1935d20b1835a13b074c118b066533baf262ccdae9e95c5ae42d19aae0204a9adeac070adb40031acfa78fdacf5c393acb3705e
  | 8, 10 => 0xd64c5e49d5d1d8d7d5a17579d56e1b5dd553ab03d4f48d21d4950c5cd46d5c29d4289873d3e96be5d3c19d67d3803890d303e22ad2e7ae7fd2cc32a8d220727dd1f2a976d1bae1c4d1a4df00d170931fd134612bd05e2ec6cfe6e6c3cf7e006acf304b41cee80324cee4c0d7cee280cbce88a557cdfdc547cb9ed109cb75a411cb64243acb510693cb4a5d35caa8a944ca6f605dca5fb61aca247a61c9d63b18c9c2ec3ac954b4f9c93813c2c8ddcc02c871ab81c8056c20c7b2b977c74fc98cc749d4ecc665ab70c61b6dcdc5af4d4cc57e8c6bc50d2899c4fea445c4c3a943c4852277c397ce49c30c1d85c2938dd3c2797b39c25b793ec24a4dcbc23db30d
  | 8, 11 => 0xe8d515bce8a0331ee8975068e857eb01e7ab06f8e7a23e5ee7919837e7489cb8e6c9add1e6b6c017e60659a2e5b3348ae5947c78e548998ee5439b84e4fa4eb6e4ee52bee4ec037ee4c3df4fe3e7eb29e3db6be9e3c899bae39c45fae2699555e25122e0e1b418c1e15a8946e152439de144e1cae11b01c6e1063b85e02ff8c6dffc3c88dff6d8e6dfdf8bdfdfdc66f4dfae7212df80c0bcdf7e4a35df632782df333469df3041e7deea97d0ded08536de8fe568dd4e61d9dd2676c2dcae7700dbfc84aadb9cc1d4db6181a4db22e5a3db194a79db1011a3da67937eda3bba91d980a4dad92f797bd909a4cbd8bf007fd8233b4ed76b586dd7575791d744e4e4
  | 8, 12 => 0xfcfd74c7fc566e63fc278b8cfc1715cdfbd7cab9fbb7c077fbaff0d4fb741cc7faea3f8cfac7f7bafa8ae9a3fa615c89fa551912fa3b72c5fa15893bf9eda84ff9cf5244f98415fcf98187cef9652d57f9305a69f8213c27f81e769cf7705476f6ba45b7f65a6128f60d202bf5d284e5f5b7f4c5f50052a3f4eb2b32f4e5aef1f4d26aa8f412b20ef3af6996f3a764faf3481209f2d80fa1f2b86089f29d48ebf2301733f1551f9cf0ec9208f0e506c5f0ca0198f09436ceefa70086ef463ff4ee936416ee43f5cfedc89cd9ed4cb68ced407379eb9a0147eb9773f1eb937f53eb6e52dfeb629153ea5ac554ea205b2ae9f35729e9b49d18e9b0e5b2e98d012e
  | 8, 13 => 0xff8781e4ff4ee851ff42f187fea82cddfe751494fe724f09fe2600bafe1aa226fe120a71fdae81a5fd23babe
  | 9, 0 => 0xf98822def7e6f7f4f4ea3e47f1b3c92fe0183b01dec9a6b6ddcd7784d54d50f2cd3d5fe9cd087d4bc9544dabc56e85b2c2f82f95b777c4cfb398956eb34acaf8aa83b7faaa179779904481bd85e9baae823aeeab7f7890767be7163e4d8b8bdc4328eb013f2081f13d421e4436c21e23343d60ba31caa44b30be63352efa42272a92cbe419d937851467593812859ef0120d0f3e11f2fca40ebf39420c51f0e90a79ceff0542e9eb
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcccc888800000000cccc888800000000ff00ff0000000000ff00ff0000000000ffffffffffffffff000000000000000088888888888888888888888888888888ff00ff00ff00ff00ff00ff00ff00ff00fcfc0000f0f00000cccc00000000000088888888000000008888888800000000ffffffff000000000000000000000000
  | 0, 1 => 0xccccccccccccccccccccccccccccccccaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaffff0000ffff0000ffff0000ffff0000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0cccc8888cc008800cccc8888cc008800fcfc0000f0f00000fcfc0000f0f00000cc88cc8800000000cc88cc8800000000fff00000f0f00000fff00000f0f00000
  | 0, 2 => 0xfffc0000f0f00000fcfc0000f0f00000ffccffcc00000000cccccccc00000000ffccff8800000000cccc888800000000cccccccc00000000cccccccc00000000ffffffaaffffffaa0000000000000000ffffffaa00000000ffff000000000000f0f00000f0f00000f0f00000f0f00000cccccc8800000000cccccc8800000000
  | 0, 3 => 0xfefeaaaafafaaaaafefeaaaafafaaaaafcfca8a8f0f0a0a0fcfca8a8f0f0a0a0ffccff8800000000ffccff8800000000cc00cc00cc00cc00cc00cc00cc00cc00ffffffff00000000ffffffff00000000cccc8888cccc8888cccc8888cccc8888ffff000000000000ffff000000000000ffffffaaffff00000000000000000000
  | 0, 4 => 0xffccffcc00000000ffccffcc00000000ffffffffffff00000000000000000000f0f0f0f0f0f0f0f00000000000000000fff0fff0f0f0f0f0fff0fff0f0f0f0f0fffcfffcf0f0f0f00000000000000000ff00ff0000000000ff00000000000000cccccccc00000000cccc000000000000ffff0000ffff00000000000000000000
  | 0, 5 => 0xf0f0a0a0f0f0a0a0f0f0a0a0f0f0a0a0cc008800cc008800cc008800cc008800ffffffff00000000ffff000000000000cc88cc88cc88cc88cc88cc88cc88cc88ffaaffaa00000000ffaaffaa00000000fcfcccccf0f00000fcfcccccf0f00000cccc0000cccc0000cccc0000cccc0000ffffffaaffffaaaa0000000000000000
  | 0, 6 => 0xff00ff00f0000000ff00ff00f00000000303ffff0f0fffff0303ffff0f0fffffcccccc88cc00cc00cccccc88cc00cc000000000000000000ffffffffffffffffffaaffaaaaaaaaaaffaaffaaaaaaaaaaffffaaaaffffaaaaffffaaaaffffaaaaffaaffaaffaaffaaffaaffaaffaaffaaf0f00000f0f00000ffff0000ffff0000
  | 0, 7 => 0xfffffffff0f00000000000000000000033333333ffffffff33333333fffffffffcfcf8f8f0f0f0f0fcfcf8f8f0f0f0f0ffccffcc00000000ff00ff0000000000fcfcfcfcf0f0f0f0fcfcfcfcf0f0f0f0ffffaaaa00000000ffffaaaa00000000ffffaaaaffffaaaa0000000000000000fffc0000f0f00000fffc0000f0f00000
  | 0, 8 => 0xcccc888888888888cccc8888888888880000ffff0000ffff0000ffff0000ffffff00ff00cc00cc00ff00ff00cc00cc00cccc000000000000cccc0000000000000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0fcccccc88cccccc88cccc0000cccc0000ff00ff00ff00ff00ff000000ff00000033337777ffffffff33337777ffffffff
  | 0, 9 => 0xfff0ff00f0f00000fff0ff00f0f00000ffccff8800000000ff00ff0000000000cccc8888cccc8888cccc0000cccc000000ff00ffffffffff00ff00ffffffffffcccc8888c8c88888cccc8888c8c88888ff00ff00cc008800ff00ff00cc008800ffff0000ffff0000ffff000000000000cccc8888cccc8888cccc888888888888
  | 0, 10 => 0xffffff00ffff0000ffff0000ffff0000cccccccccc000000cccccccccc000000ffffffaa00000000ffffffaa00000000ff00ff00ff00ff00ff00ff0000000000ff00ff00ff000000ff00ff00ff000000cccccccccc00cc00cccccccccc00cc00ffff0000ffff0000cccc00000000000000000000ffffffffffffffffffffffff
  | 0, 11 => 0x33333333cccccccc33333333ccccccccffffffaaffffffaaff00ff00ff00ff00ff00ff00ff00ff000000000000000000fffcfffcf0f0f0f0fffcfffcf0f0f0f0cccccc88cccccc88cccccc88cccccc88cccccccccccccccccccccccc00000000cc33cc33cc33cc33cc33cc33cc33cc33fff0fff0f0f0f0f0ff00ff0000000000
  | 0, 12 => 0xccccccccc0c0c0c0ccccccccc0c0c0c0ffaaffaa00000000aaaaaaaa00000000ffffffffffffaaaa0000000000000000f0f05555f0f05555f0f05555f0f05555f0f0fffff0f0fffff0f0fffff0f0ffff00000000ffffffff0000ffffffffffff3333333333333333333333333333333300ff00ff00ff00ff00ff00ff00ff00ff
  | 0, 13 => 0xf0f0f0f0f0f0f0f0f0f0f0f000000000ff00ff0000000000cc00cc00000000000000005500000055ffffffffffffffffffccffccffccffccff00ff00ff00ff00cccccccccccccccccccc0000cccc0000cccc8888c0c08080cccc8888c0c08080f0f0f0f0f0f00000f0f0f0f0f0f00000ff00ff00ff00aa00ff00ff00ff00aa00
  | 0, 14 => 0xffffffff00000000cccccccc00000000ffffffffffffffffffffffff00000000eeeeaaaaaaaaaaaaeeeeaaaaaaaaaaaafffffffff0f0f0f00000000000000000ff00ff00ff00ff00cc00cc00cc00cc00f0f0f0f0f0f0f0f0c0c0c0c0c0c0c0c0cccccccccccccccc0000000000000000cccccc88cccccc88cc00cc00cc00cc00
  | 0, 15 => 0xcccc8888cccccccccccc8888ccccccccffffaaaaffffaaaaff00aa00ff00aa0000000000ffffffff00000000ffffffffff00ff0000ff00ffff00ff0000ff00ffffffff00ffffff00ffffff00ffffff00ff000000ff000000ff000000ff000000ffffaaaaffffaaaaaaaaaaaaaaaaaaaafcfc0000fcfc0000fcfc0000fcfc0000
  | 1, 0 => 0xcccc8888ffffaaaacccc8888ffffaaaaffffffffffffffffffff0000ffff0000ff00ff00ff00ff00cc008800cc008800cccc8888cccc8888ccccccccccccccccffccff88ffccff88ffccff88ffccff88f0f0f0a0f0f0f0a0f0f0f0a0f0f0f0a0ffaaaaaaffaaaaaaffaaaaaaffaaaaaa30303030f0f0f0f030303030f0f0f0f0
  | 1, 1 => 0xffccff88ffccff88cccc8888cccc8888f0f0f0f0f0f0f0f0ffffffffffffffffffaaffaa000000000000000000000000eeaaeeaaaaaaaaaaeeaaeeaaaaaaaaaaff00ff0000000000ff00ff00ff00ff00cccccccccccc0000cccccccccccc0000fcfcf0f0f0f0f0f0fcfcf0f0f0f0f0f0bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb
  | 1, 2 => 0xffff0000ffff0000ff000000ff000000ffff0000f0f00000ffff0000f0f000003333cccc3333cccc3333cccc3333cccccccc8888ffffffffcccc8888ffffffffff00ff00cc00cc00ff00ff0000000000ffffffff00000000ff00ff0000000000f0f0f000f0f0f000f0f0f000f0f0f000ff00ff00cc000000ff00ff00cc000000
  | 1, 3 => 0xf0f0f0f0f0f0f0f0f0f00000f0f000003333337733333377333333773333337733337777333377773333777733337777ffaaffaaffaaffaa0000000000000000ffaaffaaaaaaaaaaaaaaaaaaaaaaaaaa0f0f0a0a0f0f0a0a0f0f0a0a0f0f0a0af0f0f000f0f00000f0f0f000f0f00000cccccccccc00cc00cccccccc00000000
  | 1, 4 => 0xffccaa88ffccaa88cccc8888cccc8888ffaa0000ffaa0000ffaa0000ffaa0000f0f0f0f0f0f0a0a0f0f0f0f0f0f0a0a0ff00ff00ffffffffff00ff00ffffffffaaaaaaaaffffffffaaaaaaaafffffffff0f0f0f0f0f0f0f0f000f000f000f000fffcfffcf0f0f0f0fcfcfcfcf0f0f0f0ffff0000ffff00000000ffff0000ffff
  | 1, 5 => 0xffffffaaffffffaaffffffaaffffffaabbbbbbbb00000000bbbbbbbb00000000fff0fff0f0f0f0f00000000000000000fffffffff0f00000fffffffff0f00000ffffffffcccccccc0000000000000000f0f0f0f0f0f0f0f0c0c08080c0c08080ffffffffffffffffff00ff0000000000ff00ff00000000000000000000000000
  | 1, 6 => 0xf0f0f5f5f0f0f5f5f0f0f5f5f0f0f5f5ffffaaaaaaaaaaaaffffaaaaaaaaaaaaeeeeaaaaeeeeaaaaeeeeaaaaeeeeaaaaffaaffaaaaaaaaaa000000000000000000ff00ff00ff00ffff00ff00ff00ff00ffffffaaffffffaaffff0000ffff0000fff0f0f0f0f0f0f0fff0f0f0f0f0f0f000005555ffffffff00005555ffffffff
  | 1, 7 => 0xff00ff33ff33ff00ff00ff33ff33ffeeaaeeaaeeaaeeaaeeaaeeaaeeaaeeaaf0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c0ffff0000ffff0000ff00000000000000f0f0f0f0f0f0f0f0f0f0a0a0f0f0a0a0cccccc88cccc8888cccccc88cccc8888ffffffffff00ff000000000000000000aaaaaaaaaaaaaaaaffffffffffffffff
  | 1, 8 => 0xff00ff00f000f000ff00ff00f000f00033337777777777773333777777777777cccccccccccccccccc00cc00cc00cc000f0f0f0f0f0f0f0f0000000000000000ffffaaaa00000000aaaaaaaa00000000ffff0000ffff0000cccc0000cccc000000000000ffffffffffffffff00000000f0f0f0a0f0f0f0a00000000000000000
  | 1, 9 => 0xffffffffffff0000ffffffffffff00000000ffffffff00000000ffffffff000000000055ffffffff00000055ffffffffffeeffee00000000ffeeffee000000000f0f00000f0f00000f0f00000f0f0000bbbbbbbbffffffffbbbbbbbbffffffffffffffffccccccccffffffffccccccccffffffffcccc8888ffffffffcccc8888
  | 1, 10 => 0xcccc3333cccc3333cccc3333cccc3333ffccffccff00ff00cccccccc00000000000f000f0f0f0f0f000f000f0f0f0f0ff0f0f0f0f0f0f0f0f000f00000000000cccccc88cccccc88cc88cc88cc88cc88ffffff00ffff0000ffffff00ffff0000ff00000000000000ff00000000000000fcfcfcfcf0f0f0f0cccccccc00000000
  | 1, 11 => 0xffff00000000ffffffff00000000ffffffaaffaaffaaffaaaaaaaaaaaaaaaaaaffffffffffffffffcccc8888cccc8888cccc8888cccc88880000000000000000ffffaaaaff00aa00ffffaaaaff00aa00fcf0fcf0f0f0f0f0fcf0fcf0f0f0f0f0cccccccc00000000ccccccccccccccccf0f0f0f0f0f000000000000000000000
  | 1, 12 => 0x550055005500550055005500550055f0f00000f0f00000f0f0000000000000ffaaffaaeeaaeeaaffaaffaaeeaaeeaa3333333333ff33ff3333333333ff33ff00ff00ff0000000000ff00ff00000000cccc8888cccc8888cc888888cc888888fcfcfcfcf0f0f0f00000000000000000f0f0f0f0f0f0f0f0c0c0c0c000000000
  | 1, 13 => 0xfff0fff0f0f0f0f0f0f0f0f0f0f0f0f0cccccc88cccc0000cccccc88cccc000033ff33ff33ff33ff33ff33ff33ff33ff00550055555555550055005555555555ffffffaaff00ff00ffffffaaff00ff00ffffffffffffffffff00ff00ff00ff00cccccccc00000000cc00cc000000000000f000f0f0f0f0f000f000f0f0f0f0f0
  | 1, 14 => 0x5555000055550000555500005555cccccccccc00cc00cc00cc00cc00cc00cccc8888cccc8888cc008800cc008800ffeeffaa00000000ffeeffaa00000000ffaaaaaaaaaaaaaaffaaaaaaaaaaaaaaff00aa00ff00aa00ff00aa00ff00aa00ffffcc88ffffcc88ffffcc88ffffcc88ffffccccffff0000ffffccccffff0000
  | 1, 15 => 0xcccccccccccccccc3333333333333333cccccc8888888888cccccc8888888888cccc8888cc888888cccc8888cc888888ffaaffaacc88cc88ffaaffaacc88cc88ff00ff00ff00ff00ff00aa00ff00aa00f0f00000f0f000000000000000000000fff0fff000000000fff0fff000000000ff00ff00cc00cc00cc00cc00cc00cc00
  | 2, 0 => 0xcccccc88cc88cc88cccccc88cc88cc88000000000000ffffffffffffffffffffffffaaaa000000000000000000000000ff00ff00ff00ff0000ff00ff00ff00fffcfcfcfcf0f0f0f0f0f0f0f0f0f0f0f0ffffffff00000000ffffaaaa000000000000ffff0000ffffffffffffffffffff33337777000000003333777700000000
  | 2, 1 => 0xf0f0c0c0f0f00000f0f0c0c0f0f00000cccccccccc88cc88cccccccccc88cc88cccccccc33333333cccccccc33333333cc00cc0000000000cc00cc00000000003333333333333333cccccccccccccccc0000ffff0000ffff0000ffffffffffff0000ffffffffffff0000ffffffffffffffaaffaaffaaffaaffaa0000ffaa0000
  | 2, 2 => 0xf0f0e0e0f0f0e0e0f0f0e0e0f0f0e0e033cc33cc33cc33cc33cc33cc33cc33ccffffffff00000000cccc000000000000ffffffffff00ff00ffffffffff00ff00ffff0000ffff0000ffaa0000ffaa000000ffff0000ffff0000ffff0000ffff00fcfcfcfc00000000fcfcfcfc00000000ffffffff00000000ff00000000000000
  | 2, 3 => 0xffffaaaaffffaaaaffffaaaa00000000cccccc88cccccc88cccc8888cccc8888ffffffaaffffaaaaffffffaaffffaaaaffffffff0000000000000000ffffffff00330033ffffffff33333333ffffffffffffaaaaffffaaaaffffaaaaaaaaaaaaffffffaa00000000ffaaffaa00000000f0f0aaaaf0f0aaaaf0f0aaaaf0f0aaaa
  | 2, 4 => 0xffccffccffccffcc000000000000000000ff00ffff00ff0000ff00ffff00ff00ff0000ffff0000ffff0000ffff0000fffff00000fff00000fff00000fff00000ffffffff00000000cccc888800000000ffffffaa00000000ffffaaaa00000000ffccff88ffccff88ff00ff00ff00ff00cccc8888cccc8888cccc888800000000
  | 2, 5 => 0xcc88cc8888888888cc88cc8888888888030303030f0f0f0f030303030f0f0f0f00550055ffffffff00550055ffffffff0000ffff0000ffffffff0000ffff000000330033ffffffff00330033ffffffffffffffaaffff0000ffffffaaffff0000eeeeaaaa00000000eeeeaaaa00000000ffffffaa00000000ff00ff0000000000
  | 2, 6 => 0xff000000ff000000ff000000ff000033773377337733773377337733773377ffffffff00000000cc00cc0000000000fffffffff0f0f0f0fffffffff0f0f0f000000055000000550000005500000055f0f0f0f0f0f0f0f0fff0fff0fff0fff0ffffffffffffffffcccccccc00000000cccccccc000000000000000000000000
  | 2, 7 => 0xccccccccffffffffccccccccffffffffffccffccffccffcccccccccccccccccccccccccccccccccccccc000000000000ff00ff00ff00ff00cc00cc0000000000ffffaaaacccc8888ffffaaaacccc8888ffffeeeeffffeeeeffffeeeeffffeeeecccccccccccccccccccccc00cccccc00ffff00ffffff00ffffff00ffffff00ff
  | 2, 8 => 0xccccffccccccffccccccffccccccffcc33333333000000003333333300000000eeeeeeaaeeeeeeaaeeeeeeaaeeeeeeaaffffffff00000000ffffffff0000ffffffffeeaaffffeeaaffffeeaaffffeeaaffaaffaafaaafaaaffaaffaafaaafaaa333333333333333333ff33ff33ff33ffffffffffffffffffcccccccccccccccc
  | 2, 9 => 0x11115555111155551111555511115555ccccccccccccccccccccccccffffffffcccccccccccccccccc000000cc000000ffaaffaaffaaffaacc88cc88cc88cc88aaaaaaaaffaaffaaaaaaaaaaffaaffaa33333333333300003333333333330000ffffffff00330033ffffffff00330033aaaaaaaaafafafafaaaaaaaaafafafaf
  | 2, 10 => 0xf0f0fff0f0f0fff0f0f0fff0f0f0fff00000cccc0000cccc0000cccc0000cccceeeeaaaaeeeeaaaaaaaaaaaaaaaaaaaaffffaaaafafaaaaaffffaaaafafaaaaa00000000ffccffcc00000000ffccffccccccccccffffccccccccccccffffccccff00ff00ff000000ff000000ff00000088888888cccccccc88888888cccccccc
  | 2, 11 => 0xffffffffffffffff000000000000ffffeeaaaaaaeeaaaaaaeeaaaaaaeeaaaaaaffccffccccccccccffccffccccccccccffffffaaffffffaaaaaaaaaaaaaaaaaabbbbbbbbaaaaaaaabbbbbbbbaaaaaaaaffffffff00000000ffaaffaa00000000ffff3333ffff3333ffff3333ffff3333ffaaffaaffaaffaaeeaaeeaaeeaaeeaa
  | 2, 12 => 0xbbbbbbbbbbbbbbbbfffffffffffffffffff0fff0fff0fff0fff0fff0fff0fff0ffffbbbbffffbbbbffffbbbbffffbbbbffccffccffccffccffccffccffccffcc0000ffaa0000ffaa0000ffaa0000ffaa333333333333333333333333ffffffffeeaaeeaaeeaaeeaa0000000000000000f0f0fffff0f0fffff0f0f0f0f0f0f0f0
  | 2, 13 => 0xffffff00ffffff00ffffff00ffffffffffffffffffffffffff000000000000ffffffcc00000000ffffffcc00000000ffffffff00000000f0f0f0f000000000ccccffffccccffffccccffffccccffff00ff00ff00ff00ff00ffffff00ffffff0f0f0f0f0f0f0f0f0f0f0f0f00000000aaaaffaaaaaaffaaaaaaffaaaaaaffaa
  | 2, 14 => 0xffffaaaaffffaaaaffaaaaaaffaaaaaa0000000000000000fffffffff0f0f0f0ffffccccffffccccffffccccffffcccc33333333333333333333ffff3333ffffbbbbaaaabbbbaaaabbbbaaaabbbbaaaafffffffffffff0f00000000000000000cccc00cccccc00cccccc00cccccc00ccfefeaaaafefeaaaafefeaaaafefeaaaa
  | 2, 15 => 0xffffaaaaffffaaaafafaaaaafafaaaaaffffaaaaffffaaaaeeeeaaaaeeeeaaaaff00ff00ff00ff00ff00cc00ff00cc00f0f0f0f0f0f0f0f0fffff0f0fffff0f0ffffffff00000000ffffff0000000000fffff0f0fffff0f0fffff0f0fffff0f0ff00ff00ffffff00ff00ff00ffffff00ffaaffaaffffffffffaaffaaffffffff
  | 3, 0 => 0xffcc0000ffcc0000ffcc0000ffcc0000aaaaaaaaaaaaaaaaffffffffaaaaaaaa00000000ffffffff00000000ccccccccccccddddccccddddccccddddccccddddbbbbbbbbbbbbbbbb0000000000000000ff00ff000000ff00ff00ff000000ff00ffffaaaaaaaaaaaa0000000000000000ffff0000ffffffffffff0000ffffffff
  | 3, 1 => 0xf0f000f0f0f000f0f0f000f0f0f000f0ffffffffffffffffff000000ff000000ffccaa88ffccaa88ffccaa88ffccaa8833332222333322223333222233332222ffccffccff00ff00ffccffccff00ff00aaaaaaaaffffffffffffffffffffffffffeeaaaaffeeaaaaffeeaaaaffeeaaaaffaaffaaffaaffaaffffffffffffffff
  | 3, 2 => 0xffffaaaaffffffffffffaaaaffffffffccccccccccccccccccc0ccc0ccc0ccc000ff00ff00ffffff00ff00ff00ffffffaaaaaaaa00000000ffffffff000000000f0f0f0f0f0f0f0f0f0f00000f0f0000ffff0000ffff0000fff00000fff00000ffffffffffffffffcc00cc00cc00cc00ff33ff33ff33ff333333333333333333
  | 3, 3 => 0xccccc8c8ccccc8c8ccccc8c8ccccc8c8aaffaaaaaaffaaaaaaffaaaaaaffaaaaccccccccccccccccccccccccc0c0c0c0f0f03030f0f03030f0f03030f0f03030cccccccccccccccccc00cc0000000000000000000000000000ff00ff00ff00ff00440044004400440044004400440044ccccccccffccffccccccccccffccffcc
  | 3, 4 => 0xffffaaaaeeeeaaaaffffaaaaeeeeaaaa00005555000055555555555555555555ccccccccccccccccccccffffccccffff00550055005500555555555555555555fca8fca8fca8fca8fca8fca8fca8fca8ff00ff55ff00ff55ff00ff55ff00ff55ffaafaaaffaafaaaffaafaaaffaafaaa11551155115511551155115511551155
  | 3, 5 => 0xffffffff00000000ffff0000ff00ff00ff00ffffff00ff00ff00ffffffaaffaaffaaffaaffaaffaaaaaaaaaa8888888888888888cccccccccccccccc00ff00aa00ff00aa00ff00aa00ff00aa0f0f0f0f0f0f00000f0f0f0f0f0f0000ffffffffcc00cc00ffffffffcc00cc000f0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c
  | 3, 6 => 0xaaaaaaaaaaaaaaaaaaffaaffaaffaaffafafaaaaafafaaaaafafaaaaafafaaaabbbbbbbbbbbbbbbbaaaaaaaaaaaaaaaaffccffccccccccccccccccccccccccccffff0000ffff0f0fffff0000ffff0f0fffffaaaaffffaaaaffffffffffffffffffffffff33333333ffffffff3333333300ff00ff0fff0fff00ff00ff0fff0fff
  | 3, 7 => 0xffffffaaaaaaaaaaffffffaaaaaaaaaaf0f0a0a0f0f0a0a0a0a0a0a0a0a0a0a0eeaaeeaaeeaaeeaaaaaaaaaaaaaaaaaa00000000ffff000000000000ffff00000000fcfc0000fcfc0000fcfc0000fcfcf0f0fcfcf0f0fcfcf0f0fcfcf0f0fcfcffffffaaffffffaaffffaaaaffffaaaaccccccccccccc0c0ccccccccccccc0c0
  | 3, 8 => 0xf0f0fffff0f0ffff0000ffff0000ffff3333ffff3333ffff3333ffff3333ffffffffffff0000ffffffffffff0000ffff0000ffff000000000000ffff00000000ccccccccccffccffccccccccccffccffffff0000fff00000ffff0000fff00000ffffffffffffffffcccc0000cccc0000ffeeffaaffeeffaaffeeffaaffeeffaa
  | 3, 9 => 0xff00ff00ff00f000ff00ff00ff00f00000003333000033330000333300003333ffeeffeeffeeffeeffeeffeeffeeffeeffffffff00000000ffffffffffffffffaaaaaaaaaaaaaaaaffaaffaaffaaffaaffff0000ffff0000fcfc0000fcfc0000f0f0f0f0f0f0f0f0f0a0f0a0f0a0f0a0ffffffff00ff00ffffffffff00ff00ff
  | 3, 10 => 0xff00ff00fc00fc00ff00ff00fc00fc000000ffff0000ffff3333ffff3333ffff3333333333333333ffffffffffffffff00555555005555550055555500555555ffccff00ffccff00ff00ff00ff00ff0000000000ffffffff0000000000000000fffffffffffffffff0f0f0f0f0f0f0f0ffff0000ffff0000ffff0000f0f00000
  | 3, 11 => 0xffff0000ffff0000ffff0000cccc0000fcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcffffffffffff0000ffffffff00000000cccccccc0000cccccccccccc0000ccccf0f00000f0f00000c0c00000c0c00000fffc0000fffc0000fffc0000fffc0000fcfca8a8fcfca8a8fcfca8a8fcfca8a8aaaaaaaaaaaaaaaaeeeeeeeeeeeeeeee
  | 3, 12 => 0x3333333333333333eeaaeeaa00000000eeaaeeaa00000000ff33ff33ff33ff33ff33ff33ff33ff3333003300330033003300330033003300aaaaaaaaaaaaaaaaffffaaaaffffaaaacc88cc88cc88cc880000000000000000ff00ff00ffccffccff00ff00ffccffccaaaaaaaabbbbbbbbaaaaaaaabbbbbbbb
  | 3, 13 => 0x33330000333300003333000033330000ffffffff00000000ffccffcc000000000000000000000000ffffffff00000000f0f00000f0f00000ffffffffffffffffffffaaaaf0f0a0a0ffffaaaaf0f0a0a0333333333333ffff333333333333ffff00000000cccccccc00000000cccccccc0303ffff0303ffff0303ffff0303ffff
  | 3, 14 => 0xffff0000ffff0000ffff0000ff000000ccccccccccccccccccffccffccffccffff00ffffff00ffffff00ffffff00ffff0000ff000000ff000000ff000000ff00ffffffffffffffffffffaaaaffffaaaaffaaffaaffaa0000ffaaffaaffaa0000f0f0f0f0f0f0f0f0fffffffff0f0f0f0cccccccccccccc00cccccccccccccc00
  | 3, 15 => 0xf0f0f000f0f0f000f0f0f000f0f0f000f0f0f0f0f0f0f0f0f000f000f000f00cc888888cc888888cc888888cc8888880000ffff0000ffff0000ff000000ff00aaaaaaaaaaaaaaaaaaaaffffaaaaffffaaaaaaaaeeeeeeeeaaaaaaaaeeeeeeeeff00ff0033003300ff00ff0033003300000000000000000000000000ffffffff
  | 4, 0 => 0xff00ff00ff00ff00fc00fc00fc00fc00ffaaffaaffaaffaaffaaaaaaffaaaaaa0000ffff0000f0f00000ffff0000f0f033333333333333333333000033330000ffffffffff000000ffffffffff00000000ff00ff00ff00ff00ff00ffffffffffffffccccffffccccccccccccccccccccffffffffffffffff00000000ffffffff
  | 4, 1 => 0xf0f0f0f0f0f0f0f0fcfcfcfcfcfcfcfc0000555500005555ffffffffffffffffff00ff00ff00ff00ff33ff33ff33ff33ffff0303ffff0303ffff0303ffff0303ffffffaaffffffaaffaaffaaffaaffaaffffff0000000000ffffff0000000000ffff0000ff000000ffff0000ff00000033333333333333333300330033003300
  | 4, 2 => 0xcc00cc00cc00cc00cc00cc00cc00cc00ff00ff00cc00cc00ff00ff00cc00ccffff0000ffff0000ffffffffffffffff0000000000000000ffff0000ffff0000ffaaffaaffaaffaafaaafaaafaaafaaaffffffaaffaaffaaffffffaaffaaffaacccccccccccc0000cccc0000cccc0000cccccccccccccccccccccccccc00cc00
  | 4, 3 => 0xffffffffffff0000ffff0000ffff0000ff00ff00ff00ff00ff00000000000000f0f0f0f0f0f0f0f03030303030303030ffffccccffffcccc0000000000000000eeeeaaaaeeeeaaaa0000000000000000ffffffccffffffcc000000000000000000330033003300333333333333333333ccffccffccffccffccffccffccffccff
  | 4, 4 => 0xf0f0f0f0f0f0f0f0f3f3f3f3f3f3f3f3ffffffffffaaffaaffffffffffaaffaaffff0000ffff0000ffff00ffffff00fff0f0f0f0f0f0f0f0f0fff0fff0fff0ffffaaaaaaffaaaaaaaaaaaaaaaaaaaaaaffff0055ffff0055ffff0055ffff0055f0f0f0fff0f0f0fff0f0f0fff0f0f0ff00ff00ff00ff00ffffffffffffffffff
  | 4, 5 => 0x5555000055550000000000000000ffff0000fcfc0000ffff0000fcfc0000ffff0000ffff0000ffff3333ffff3333ffffccccffffccccffff0000ffff0000ffffffffcccc0000ffffffffcccc0000fcfcf8f8fcfcf8f8fcfcf8f8fcfcf8f8fffaaaaafffaaaaafffaaaaafffaaaaaf0f00000f0f0f0f0f0f00000f0f0f0f0
  | 4, 6 => 0x550055005500550000000000000000ff00ff00ffffffffff00ff00ff00ff00cccccccc00cc00cccccccccc00cc00ccf0f00000f0f00000f0f0f0f0f0f0f0f0ffffffffffffffff000000000f0f0f0ff0f0f0f0f0f0fffff0f0f0f0f0f0ffffffff0000cccc0000ffff0000cccc0000ffff0000ffff0000ffff0000ffffffff
  | 4, 7 => 0xffffffffffffaaaaffffffffffffaaaa00330033003300330033003300330033ff00ff00ff00ff00ff00ff00cc00cc000f0f00000f0f0000000000000000000000000000ffffffff00000000ff00ff0033333333330033003333333333003300fffffffffff0fff00000000000000000f0f0fffff0f0ffff0000000000000000
  | 4, 8 => 0xcccccccccfcfcfcfcccccccccfcfcfcfffffff00ffffff00ff00ff00ff00ff0000cc00cc00cc00cccccccccccccccccc0f0f0f0f0f0f0f0f0c0c0c0c0c0c0c0cffffffff00000000fffff0f00000000000ff00ff00f000f000ff00ff00f000f0cccccccccccccccccc88cc88cc88cc88aaaaaaaaffffaaaaaaaaaaaaffffaaaa
  | 4, 9 => 0xf0f0fffff0f0f0f0f0f0fffff0f0f0f0cccccccccccc0000cccccccc00000000bbaabbaabbaabbaabbaabbaabbaabbaaccccccccccc0ccc0ccccccccccc0ccc00055005500550055ffffffffffffffffffffaaaaffaaaaaaffffaaaaffaaaaaaff00ff00ff000000ff00ff0000000000fffcfffc00000000fffcfffc00000000
  | 4, 10 => 0x4444000044440000444400004444ffffffffffffffffffaaffaaffaaffaaf0f0a0a0f0f0a0a00000000000000000ff00ff00ff00ff00cc000000cc000000000000ff000000ff000000ff000000ffffaaffaaffaaffaaf0a0f0a0f0a0f0a0ffbbffbbffbbffbbffbbffbbffbbffbb00000000ff00ff0000000000ff00ff00
  | 4, 11 => 0xff00ff00ff00ff00ccccccccffffffffccccccccccccccccff00ff00ff00ff00ff00ffffff00ffffffffffff00000000ffffffff00ff00ffff00ff00ff00ff00ff00f000ff00f000ffffffffffffffff00ff00ff00ff00ff00ff00ff00ff00ff0000000000000000cccccccccccc8888cccccccccccc8888
  | 4, 12 => 0xffff0000ffff0000cc000000cc000000aaaaaaaaffffffff0000000000000000f0f0f0f0f0f0f0f000000000f0f0f0f0ffffaaaaffffaaaaf0f0a0a0f0f0a0a0ffffff00ffffff000000000000000000ffffffff00000000ffffcccc0000000000550055000000000055005500000000ff00ff00ff00ff00ffffffffffffffff
  | 4, 13 => 0xaaaaaaaaffffffffaaaaaaaaaaaaaaaaffffaaaaffffaaaacccc8888cccc8888aaaaaaaaaaaaaaaabbbbbbbbbbbbbbbb00000000ffffffff33333333ffffffffffffffffff00ff00ffffffff00000000ffaaeeaaffaaeeaaffaaeeaaffaaeeaaccccccccccccccccccccc0c0ccccc0c0ff00ff00ff00ff00ff00ff00ffffffff
  | 4, 14 => 0xfffffafafffffafafffffafafffffafacccccccccccccccccccc8888cccc8888ffffffff00000000fff0fff000000000aaaaaaaaaaaaffffaaaaaaaaaaaaffffffffffff00000000fcfcfcfc00000000ffffaaaaaaaaaaaaaaaaaaaaaaaaaaaa00005555555555550000555555555555ffaaffaaffaaffaaffaaffaa00000000
  | 4, 15 => 0xfffffffffcfcfcfc0000000000000000aabbaabbaabbaabbaabbaabbaabbaabbf0f00000f0f00000f0000000f0000000ffff0000ffff0000ffcc0000ffcc0000333333333f3f3f3f333333333f3f3f3ff0f0f0f0f0f0f0f0f0f0f0f0ffffffffffffff00ffffff00ffff0000ffff0000ffccccccffcccccccccccccccccccccc
  | 5, 0 => 0xffaaaaaa00000000ffaaaaaa00000000ffffffffccccccccccccccccccccccccfffcfffcfffcfffc0000000000000000f0f0f0f0f0f0f0f000f000f000f000f0ffffcccc00000000ffffcccc00000000ffffffffffffff00000000000000000000ff00ff00ff00ff00ff000000ff0000ccccccccccccffffccccccccccccffff
  | 5, 1 => 0xccccccccccccccccaaaaaaaaaaaaaaaaaaaaaaaafffffffff0f0f0f0f0f0f0f0f0f0fffff0f0ffff33333333333333333333333300000000ffffffffff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00000000ff00ff00ff000000ff00ff00ff000000ff00ff00ff00ff00cc00cc00cc00cc
  | 5, 2 => 0xffaaffaaffaaaaaaffaaffaaffaaaaaa0000000000ff00ff0000000000ff00ffcc88cc88cc88cc888888888888888888abababababababababababababababab0000ffff0000ffff00ffffff00ffffff00000000333333330000000033333333ff00ff00ff00cc00ff00ff00ff00cc00ccccccccccccccccffffffffffffffff
  | 5, 3 => 0xff00ff00ff00ff00ff00ff00000000cccccccccccccccccccccccccccc00000000ffff0f0fffff0000ffff0f0ffffff0f0f0f0f0f0f0f00000f0f00000f0f0ffaacc88ffaacc88ffaacc88ffaacc88ffffffffccccccccffffffff0000000000000000000000000000ffff0000ffffaaaaaaaaaaaaaaaaafafafafafafafaf
  | 5, 4 => 0xff00ff00ff33ff33ff00ff00ff33ff33000000000f0f0f0fffffffffffffffffffaaaaaaffaaaaaa0000000000000000ff00ff00ff00ff00ff00ff00f000f0000000ffff0000ffff0000cccc0000ccccffffffff00000000ffffffff33333333ffffffffffffcccc00000000000000000000ffff0000ffff0000ffff00000000
  | 5, 5 => 0xcccc8888cccc88888888888888888888ffffffffffffffff333333333333333333333333333333330000000000000000ff00ff00ff0fff0fff00ff00ff0fff0f00000000ffffffff00ff00ffffffffffffaaffaaf0a0f0a0ffaaffaaf0a0f0a0f0f0fffff0f0ffffffffffffffffffff0000000000000000ffffffffffff0000
  | 5, 6 => 0xffffffffffffffff0000ffff0000ffff0000ffff0000ffff0000000000000000feaafeaafeaafeaafeaafeaafeaafeaaaaaabbbbaaaabbbbaaaabbbbaaaabbbb000000000000ffff000000000000ffff00005555000000000000555500000000aaaaaaaaaaffaaffaaaaaaaaaaffaaff33333333303030303333333330303030
  | 5, 7 => 0xf0fff0fff0fff0fff0fff0fff0fff0ff000000000f0f0f0f000000000f0f0f0fffffffccffffffccffffffccffffffccfcfcfcfcfcfcfcfcf0f0f0f0f0f0f0f0fffcfffcfffcfffcfffcfffcfffcfffcccccc0c0ccccc0c0ccccc0c0ccccc0c0f0f0f3f3f0f0f3f3f0f0f3f3f0f0f3f300ff00ff00ff00ff33ff33ff33ff33ff
  | 5, 8 => 0xf0f00000f0f00000f0f00000f0fcc000000cc000000cc000000cc00000000000000000000000f0f0f0f0f0f0f0ffcfcf0f0fcfcf0f0fcfcf0f0fcfcf0f0ffccccccffccccccffccccccffccccccff000000ff0000000000000000000000ffffccccccccccccffffcccccccccccc000f000f000f000f000f000f000f000f
  | 5, 9 => 0xffffffffffffffffffffffffff00ff00fff0f0f0fff0f0f0fff0f0f0fff0f0f0fffffffff0f0f0f0f0f0f0f0f0f0f0f0ffffffffffccffccffffffffffccffccffff0000ffff0000f0f00000f0f00000fffffffffff0fff0fffffffffff0fff0ccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0fffafffafffafffafffafffafffafffa
  | 5, 10 => 0xfffffffffffffffffcfcfcfcfcfcfcfcfcf0fcf0fcf0fcf0fcf0fcf0fcf0fcf0cccccc00cccccc00cccccc00cccccc00fffffcfcfffffcfcfffffcfcfffffcfcffffffffffffccccffffffffffffcccc03030303030303030303030303030303ff00f000ff00f000ff00f000ff00f000fffffffffffffffffffffffff0f0f0f0
  | 5, 11 => 0xfffffff0fffffff0fffffff0fffffff0ffccff00ffccff00ffccff00ffccff00fff0fff0fff0fff00000000000000000ccccccccccccccccc0c0c0c0c0c0c0c0ffffffffffffffffffccffccffccffccffffffffffffff00ffffffffffffff00fffff0f000000000fffff0f000000000ffffffffffffffffffffccccffffcccc
  | 5, 12 => 0xffffcc00ffffcc00ffffcc00ffffcc00ff00ff00ff00ff00f000f000f000f000fffffffffffffffffffff0f0fffff0f0ffffff00ff00ff00ffffff00ff00ff00fff0fff0fff0fff0f0f0f0f0f0f0f0f0ffff0000000000000000000000000000f0f0f0f0fffffffff0f0f0f0fffffffff3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3
  | 5, 13 => 0xfffff0f0f0f0f0f0fffff0f0f0f0f0f0fffff0f0fffff0f00000000000000000fc00fc00fc00fc00fc00fc00fc00fc00fffffffffcfcfcfcfffffffffcfcfcfcfcfcfcfcfcfcfcfc0000000000000000fffffffffffffffffff0fff0fff0fff0ffffffffffffffffffffffffffff0000cc00cc00cc00cc000000000000000000
  | 5, 14 => 0xcccc0000cccc00000000000000000000ffffffffffffffffffffffffccccccccff00cc00ff00cc00ff00cc00ff00cc00ffffffffffffffffffffff00ffffff00fffffffffffff0f0fffffffffffff0f0fffff0f0fffff0f0f0f0f0f0f0f0f0f0
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x180a01c0540180a0240540200601c0540180200405400c0201000400c02004004
  | 5, 0, 0 => 0x34030580e08d422030210382050181f0281401540d0181e0500550341d0301c01541b02003068055064030300f06140d0181101c05500c170580e01540602814038055034030301501540d0180c050135048030440f01540d0180c04005500c0f0080e00140d0180c02c055
  | 5, 0, 1 => 0x6c3000c1a01540d01807014255034060bc0701540d0740c0b80550b4030441a01541b00c0a0b00550ac030280f01541b00c0a0240550182a0a40e01540d0180c050285034270700e08d40d0181a00025506c080181a01541900c0c0682650340301c0009540d0900601c055
  | 5, 0, 2 => 0x34060f40701540d0f00c0b0055034060ec0901543a0200603c05506c030281a01542d00c1103c3950d0060281403943809c1c0380550dc0a0500e01540305002038005018140383601540d0180c0d40550d00d0180c01d4330180a0500550c808018140154310180a050055
  | 5, 0, 3 => 0x6c410440f0e544900c0c120005064030304709940603007118055048030300f081445028140380550182a1100e01540d0180710c05506c03044420154060500203805506c410441a01540d0180c10005506c0302807015403028140383f5034060500e08d4060280e0f8055
  | 5, 0, 4 => 0xb4030301a08140d1380c03c055124030301a00140d1380c068055028140384c01541b00c111340550ac030281401543406c3000c1a5034060ec07015438018140380550340c01c4c0154320180a05005506c030284b01540d1280c01c055
  | 6, 0, 0 => 0x1b0340c1640e0158000c80d018110500560000d1600603c0e0018000d00d01814038256000570180c0500e01580006c3200c0a03c0560000d0180c1580e0158001540d00c0c068056000491500c03c0e001800064530300f0382660000d0ac030305201580000c0c05051038006000060441403846015800034330180c0f805600050124030300f0398000344f00c14038056
  | 6, 0, 1 => 0x30300f03862081800124030300e1840060001900c0c03c0e0998001243100c0c03c0060001b0340c01c6001580006c3800c0f0380560000d00c0c0385f01580006c0d1780c03c5d60001b00c2a0a40e01580006c0d00c1116c0560000d0180c0840e0158000345c018140380560000d0180a0500e01580006c0d0180c16c0560004900c0c1680e001800034270441c038056
  | 6, 0, 2 => 0x1b034031a41a0158000b43100c0c03c2060002d00c0c0840e08181b00c1103c2901439700006044141100e0158001240c03c0e180006000190ac030440f0158000342b00c110500560001b034680301a0158000342b00c0c19c0560000d00c0c050660158000e80d00c0c03c65600055034030300f01580006c0d00c6403c0560001b0340318c1a0158000000d0180c01c055
  | 6, 0, 3 => 0xd0ac030300f1d180006c0d0441a1800560001b034731c80e1c5800034031bc5a0380060002d0300f0386008180006c0d00c0c1c00560000d0182a03c0e015800034541bc0f0380060000d030141b80e0158001b41b034030300f60001b0346c0302c0158000340c1480e1300560001b0c8030446b01580006c0d00c0c1a80560003a03406030070158000b4030300e184206
  | 6, 0, 4 => 0x1b034030bc0701580006c321041103c0560000d0c445030140158000d00d0180c0383e60001b0347e0300f17580003403068431f40560000d1f00c03c0e0158001547b1e80c03c05600024018140384601580003427030730380560000d0180c0507901580001878030140380560000d00c77038251c58001d80d00c0c0680060000d0180c1d414015800034060383e014256
  | 6, 0, 5 => 0x30280f0387d01580006c0d00c0c2100560001b034830301c01580000c0c068461f40560001b034032080f04d80006c3100c0a0500560002700c110a40e015800034810180c0500560000d0180e0f880015800034110500e1300560001b034030307f0158000344f018140380560001b0340301c05095800034030300f1f41360000d0180c068070158000c80d09006050056
  | 6, 0, 6 => 0x180a0500e015400064030308a03826600032034030500009580006c0a0500e1800560000d018890500e01580003406030142200560001b03403030350158000342700c0f0382360004900c0f0380009580000c14038460002560001b03403030870158000d01b034030300760001b0340c068730158000340c0581c0380560001b218030301a08180006c0d0301a214056
  | 6, 0, 7 => 0x1b00c1403836015800064030440f0382660000d030160386001580003403030140148d600055034060300f015800064060300f0382660000d0180c0500e0998000b40303c0e0802560003a034060440f015800034060308c0500560001b03406068050958000343100c0c0580560000d0180c03c070158000348b0301403805600055034030301001580006c0d0182f068056
  | 6, 0, 8 => 0xd0cc060504301580006c9600c0c0680560001b00c0c0389501580003403030941f40560000d24c0c0500e0158000349203c0e1742560000d0c406050430158000d01b034030441a60001b034032445b01580003490030140380560001b034030308f0158000180c050510380560000d0b4030301a0158001540d00c1103c0560008e0d01b034030698000d01b034060301a6
  | 6, 0, 9 => 0xd09c310301c01580003403030140003960001b034030309e01580006c0d0309d1800560001b034030f41a01580003406030140149c6000330180c050460158000d00d1140c0500e60000d090140384c015800034060301426c0560001b034030689a0158000c406030141180560000d018990500e01580003406030980380560000d11414038050958000189703014038056
  | 6, 0, 10 => 0x3a034240180f01580006c0d00c1a2a80560000d2a40c0500e2a1800034030580e0142560001b03403030a701580006ca600c0c03c1360001b034032941a015800034a40301a1f40560000d0180c050a301580003406288140380560000d00ca10580e0158000d01b00c0a0500e60001b00c0c03c0e2818000b4220300f0382060004900c0c0500e0018000340627c14038056
  | 6, 0, 11 => 0xd00c0c2b83e0158000340603c0e000ad60001b034030444701580006c031e0670380560000d00c5a0380009580006c1900c1106805600034034030301603980006c0d0180c11c056000ac00c0a0500e01580006c0d0305b1800560000d1500f038000958000343c0301c038056000060280f0500e0158000342b2900c03c0560002d00c0c0500e081800034030500e2ac256
  | 6, 0, 12 => 0x1b034030f40701580003406030520380560001b0340327405095800034031bc1403800600034034060500e10d80006c0d00c3b0b00560001b034030301a1d180006c0d00c2f2740560000d1140c0383e01580006c0d00c0c068136000af034060301401580006c0d1cc0e0947160000d0ac030ec0f0158000e80d00c0f0002560000d0ac0c0506001580006c0d00c3b024056
  | 6, 0, 13 => 0xd09c1c038050958002d81900c0c03c2660000d0180c2d4140158000340603014014b460003406c0d00c0c2758000c80d018140142560001b034b30300f03980006cb200c1103c0560000618c1403846015800034b1018140380560001b00c0a0383e0158000c80d0182f0500560000d0180c03cb00158001540d00c0c16c056000060500e1180509580006c031e00f038746
  | 6, 0, 14 => 0xd0b4030300f0e58000340c0587303805600034034270301c03980006c0d00c5b0142560000d0cc0c0504c0158000d032034060301460001b034030300f04d80006c0d00c0c2e80560000d0180f038b909580006c0d00c2f16c056000b80d00d0180c051800034310301413005600055034032440f01580006c0d00cb7068056000340180c0500e1198000d01b0c83000c0f6
  | 6, 0, 15 => 0xd09c0c2f81c0158000e80d0180c1840560000d0cc060ec1401580d13c0603c0e0140070001b00c140080e0158000342b00c140142560003a034680300f015800034310183b0500560001b034450301a015800034062f4140380560003406c0d00c0c16d80006c0d00c0c100056000032f00c03c0e00180006c030280f0380560001b034032ec1a0158002380d01814038056
  | 6, 1, 0 => 0xd0180c0500901580006c0d0686001425600055034030306101580006c7b1e80c03c1360001b0342f0686001580006c0d20c0c0b80560003809c0303c0e015800064030300e184266000c1034030300f0398000643100c0c03c266000340342b00c0c051800034060383e10c0560001b0340303c1330180006c031e00c0b0056000500340603c0e0958000340c0500e2fc056
  | 6, 1, 1 => 0xd0180e1840009580006c030a8440380560001b03403030940158000c80d0180c0f80560001b0340306805311800034310180f0002560003406c0d0301a18180003406030140b00560000d0180c03cc301580009c03030c2038056000490180c0500e0158001540d0300f1800560001b0340301c430158000180c0383e1180560000d0180c050050e58000640c03c0e180266
  | 6, 1, 2 => 0x2d00c0f0384308180006c0d0181a10c056000340340c0500e13180006c030301a3080560001b00c1f0280f0158000340604452038056000c8034030300701580006c0d31c0c0680560001b00c0c01c46015800034140384c0142560000d0880c0840e0158001240303c0e10c0060001b034030780f015800034330180f0002560001b03403030c601580006c97030c50385d6
  | 6, 1, 3 => 0x1b0180c0684601580006c0d1040c0680560000d330030302c01580006c0d00c1103c1360001b034a40301a0158000e80d0180f0142560000d018141c80e0158000c84900c0c03c0060001b03403068cb0158000342b00c0c0f80560003a034060bc0f01580006c0d288c50385d60001b034060300f04d80006c0d0180c2e80560000d0180c050ca0158003240302814038056
  | 6, 1, 4 => 0xd00cd00500e0018001540d00c0f0142560003406c0d00c2f06980033c1900c0c068056000030300f038ce0158000c82d00c0c03c2060001b00c11068460158000d03a034060300f60001900c0f0382609580006c9600c0c12c05600055034030bc0f015800034061bc1403805600034034060ec14039800034030300f334056000062f00c03c0e00180006c060280f038056
  | 6, 1, 5 => 0xd0180c3580e015800034060500e3540560000d018910500e01580006c0d030471800560000d018d403c0e001800064031a40f038266000341540d00c0c03d80000c0c1dcc20387160001b034030ec1a01580006c0d00c820680560000d11414038430158000c80d0180c01c0560003406c0d00c1a09580006c0d00c0c34c056000d23440c0500e01580006c0d00c0c108056
  | 6, 1, 6 => 0xd00c920301a01580003406030d90380560001900c0f03826361800034060ec0e0f80560002d00c0c1ac0e08180006c3200c0a0500560000d00c160384301580003424018520380560003203445030140158000340c0383e1300560001b00c0c35c0e0158001140c0500e1180560001b034030304801581b00c7a0440f0143970001b034030300f0618002d80d0180c050056
  | 6, 1, 7 => 0x3406c0d00c0c21180006c0d00c4701425600055034030301401580006c0d00c3b01c0560001900c0c0500e09980006c8600c11068056000030300f1440e00180006c031e00c06805600032034030301601580006c0d1280c0680560001b034030300f0a180036c0d0180c03c0560000d00c0c01c7d01580000c0c0580e1180560003a03406030140158000340636814038056
  | 6, 1, 8 => 0x32034060504301580006c031e8110680560000d0180c0501a0158000d00d22c0c0500e60000d018140380009580037c030300f0380560000d160060500e01580003403030163780560000d0180c0687d0158000d01b03403030476000060500e10c4601580006c0d00c0c16c1360001b03403274430158000b4410300f0382060001b03403030dd37180006c0d0301a130056
  | 6, 1, 9 => 0x1b034030301a09980006c0d1040c03c396000320180c050460158000183b028140380560000d0ac0c03ce301580006c0d00c5b10c0560001b00c97030e2015800034030500e000e160000d00c060300701580003422030140380560001b00c0c2744601580006c0d00c9103c1360000d0182a0500e015800034030441a1f40560000d09c1c0384301580003403050e0038006
  | 6, 1, 10 => 0xd1143b0500e01580006c0d3a80c0685d60000d018d00500e01580003406030e90380560000d0cc060305201580006c030305b1180560000d0ac0305043015800034140384c3a00560001b03403030e2015800034310180c14805600032034270301c015800034060301439c0560004900ce603c0e001800034e51140c050056000270301c03846015800034060300e390056
  | 6, 1, 11 => 0xd018ef0500e015800034061a4140380560000d0180c0500701580006c0d0180c03c2860001b0341a10c6001580006c0d00c0c1841360001b00c970301a01580006c0d00c0c3b80560000d09c0c038ed0158000ac03030141180560000d0180c050ec0158000340618c14038056000eb034060300f01580006c0d14c0c06805600003028140387d01580006c0325c0c03c9c6
  | 6, 1, 12 => 0xd0180c2f81401580003408018140380560000d0cc0604414015800034f30180c05005600055034f20300f01580006c0c308730387160000d0c4060441401580006cf100c0c0a40560002d00c0c03c7908180006c4900c0c120056000f00180c1100e01580006c0d0300f1801360001b00c0a0386101580006c320200303c0560001b0c4030280f015800034060500e200056
  | 6, 1, 13 => 0xc0500e1304601580006c0303c0e0d80560001b034030304d015800034f900c0f0387460000d030143e00e01580003406030143dc056000030180a0500e01580003406030f60380560001b034032881a01580006c0d00c0c3d40560000d0500e10c4c015800034f400c0c03c0560001b0280f0386001580006c0c068601180560001b0340327c1a0158000340303007014006
  | 6, 1, 14 => 0x860180c0500e08180006c7b1e80c0680560000d0180c0383e01580006c0d00c0c3f80560003a0340603c430158000c80d030141300560000d00c0c2747d01580006c0d00c0c3f40560001b034030300b015800034060301a0140060000d3f003030140158001540d00c0c03c1360000d018520380509580006c0d3ec0c0680560001b218030440f0e58000b40303c0e080fa6
  | 6, 1, 15 => 0xd00c0c16c7d015800018110502903805600032034060ec1401580006c030bc1a11805600102034030301a0158000d01b034030684360003a0180c03c460158001540d00c0f10c0560001b0340303c130958004042d00c0c03c0e6000060ec140384601580006c0d00c0c4000560001900c0f0384309980006c0d00c2f03c1360001b034030300e3fd8000d00d0180c1480e6
  | 6, 2, 0 => 0x8e0d00d01814039800034240cc060500560000d0180c03c054158000c81900c0c03c2660004900c0c03c0e001800034060500e014e160005500c0c03c4601580006c0d0300f0390460000d090310181401580006c0d00c8216c0560001b00c63068460158000345c09c1c0380560000d019030500e0158001400d00c140382560001b00c1a1180509580003406050e0038056
  | 6, 2, 1 => 0x8e06c0d00c1a0158000b4030300f0382060000d0ac030ec1401580000c0c03c0e428006000960180c0500e01580000c0c03c0e4242660000603c0e1180009580006c320200603c05600003028140380500180006c1900c1111c0560001b420030300f08180006c0d00c0c41c0560003403406044140398004181900c0c03c0e60003406c030280f0398000d01b00c0c068466
  | 6, 2, 2 => 0x1b034030301a19580003414038600002560001b03403030100158000342b00c0c4380560000d00c0c4340e0158000340c068601f40560000d09c0c4300e01580006c0d0301a38c056000060280c0500e01580006c410306b0382060001b034032f41a015800248970300f0385d6000320340603c000958000b40327c0f0382060000d0c4030500009580006c0d00c0c42c0e6
  | 6, 2, 3 => 0x1b034c50385d0958000342b00c0f0002560000d3a80c0580e175800034922880f0385d60000d01814038052b580006c0d00c4710c05600114034060301a01580006c0d00c0c0501360000d1140c0500e01580006d1300c0c03c9c60001b0300f03912015800034034440f0387460000d00c0c050ae0158000342700c0c0b0056000034400c03c0e0818000340643c14038056
  | 6, 2, 4 => 0xd464030300f01580006c0d0180c01c0560001b00c0c11c460158000e80d0300f13005600019018110500e01580006c034600f1180560001b0340303c0e08d8000343b0500e1300560000d018110383e01580006c03028140380560001b124030301a015800034060500e3a00560001b0340345c1a0158000340c0586e0380560001b0340c0391601580000c0c03d15038206
  | 6, 2, 5 => 0x34034030301a1f580006c0303c020380560004900c1103c0e00180006c0d090030680560000d0180c0500e1d18000c82d00c1103c056000490180c03c0e001800034030687d0142560000d0c43c0300f015800034060300f0003960000d00c0c0580e01580006c0d00c1101c0560000d00c2f0687d0158004684900c0c03c0060001b034fb0300f0e58000d00d090060500e6
  | 6, 2, 6 => 0x1b034030312001580047c0d00c0c03c0060001b034030311e0158004740d0180c0500560000d00c0c03c0e47180006c0d00c1e0500560002d00c1103c0e08180006c0d00c6f0680560001b034060441a015800034030300e46c05600102034030300f0e58000e80d00c0c03c2660002d0180c03c0e0818001540d00c8203c0560000d03c0e1300009580006c0d00c1a1c8056
  | 6, 2, 7 => 0xd09c0c0700e015800034061bc0f0380060000d090060383e01580006c0d00c0c12c0560001b034032441a0158002e00d0180c0500560001b2c8030300f081800034030301a48c0560000d0180c3283e0158000341200c0c03c0560001b00c1f028140158000e80d14c0c03c0560001b0c83000c0f0158004880d00c0c03c0560001b035210301a01580006c0d00c0c274056
  | 6, 2, 8 => 0x1b035210300f0158000d00d0180c3640e60000d0180c4a40f015800034034a00c03c0560001b034030305b01580006c06028140380560000d0c4060500509580006c0d0700e49c2560000d00c0c1fc7d01580003445044140380560000d00c5803c0e0018000340c03c0e4980560001b4940c03c0e01580006d2400c0c0680560000d00c771c80e1c580006c0d3c80c03c136
  | 6, 2, 9 => 0xd00c110580e015800034060500e014c460000d00c0c1dc1a01580003406030160380560000d018520384301580033c1900c0c11c0560000d00c0c11c7d0158000d00d0cc0603014600034034310180c0518004a81900c0c03c0560000d00c0e0f80009580003406030143780560000d00c0c21c7d01580006c03028670380560000d0cc060500509580006c0d1500c068056
  | 6, 2, 10 => 0xd018140392e0158000180c050c20380560000d00c0c0512d0158000c80d0180c1480560001b00c110a42c015800018bc030140380560001b0340303c4304d80006c7b1e80c16c0560000d074030301a01580006d2c00c0c03c0e6000060305203846015800124031bc0f0380060000d00c0f3400e0018000342700c0c0680560001b034240181a0158000340c0700e4ac056
  | 6, 2, 11 => 0x6c0d00c112740560000d074030300f015800034310180c0f80560000d0180c4c40e4c180003406350140380560000d030140384c01580003406030144bc056000960ac030300f01580006c03030c20392760001b034060309d0158000e80d0180c0680560001b00c0c03c4604d800034060500e32c0560001b034030680009580006c0306843118056
  | 7, 0, 0 => 0x1b0341900c0c0680570001b0340c1680e1800570001b4e00c03c0e4dc0570001b034030300f4d80570001b0e80d00c0c1840570000d00c0c1dc0e1840570000d00c0c03d350380570001b0181103c290380570000d00c3b03c0e1f40570000d0c4030300f1dc05700076124030300f038007001340342b00c0c03c0570000d03014038601f4057034030180c050290380580001b034030300f4cc0570001b0353200c0f038057
  | 7, 0, 1 => 0x1b034240c40603c0570000d00c0c4f8160380570001b034030383e10c0570001b034030313d0380570001b0340c0513c0380570003406c0d00c0f1c80e70001b4ec0d00c0c03c0570001b034030300f16c0570001b034ea03c0e10c5d70001b00c0c03c0e1182670001b4e80d00c0c068057000cf0e80d00c0c03c0570001b03403031390380570000d0180c0500e0145d70005006c0d00c0f0382570003406c0d0900303c0e7
  | 7, 0, 2 => 0x1b03403220610142570001b0c80d00c0c03c2670001b034030300e5040570000d0180c0501c0380570000d0c4030313f1f405700000034060ec14038056000c906c0d00c0c0680570000d09c030300e1840570001b0343300c0c1840570001b03403031400392770001b0345303c0e10c0570001b034240180e1840570000d09c3100c0c03c0570001b034060313f0380570001b0343b0500e18005706c030302903805080718
  | 7, 0, 3 => 0x6c0d00c2f0680560001b034030453f0380570001b00c9703c0e10c05700144034030300f0380570001b50c0d00c0c03c0570000d290060300f0380570000d0ac030300f1f40570010606c0d00c0c03c0e70001b0354200c0c03c057000000e80d0180c03c0560000d0b4060300f0380570008e0d01b0340603c0e70001b034240cc0603c0570001b0e80d0300f1800570001b0343100c0c4380570000d0300f1dc0e180057
  | 7, 0, 4 => 0xd0313f038601f40570003406c0d00c0c2206170000d0b4030440f0380570000006c0d00c1a0142560001b034030300f5200570001b3a80c03c0e1185d70000d0ac030300f0500570000d09c0c03c0e1800570001b034330300f1800570001b03403030140240570001b00c0c51c0e1180570003406c0d00c6f03c0e70001b034030300e5180570011403406030140380570001b034030314503c0570003406c0d0181103c0e7
  | 7, 0, 5 => 0x1b034030314d0380570001b2d80d00c0f0142570001b12403030140380570001b034030300f5300570001b00c0e184431180570001b258060300f0380570001b14c0c03c0e1180570000d00c0c03d4b1f40570001b0c40303c431180570000d09006030140380570000d0c4030180c05005700000064030300f0382660001b034030300e52805700149034030300f0380570001b00c0c0383e1180570001b0340303014014397
  | 7, 0, 6 => 0xd203406030140380570001b03403038610002570001b0c80d00c0c0f80570001b0343100c0f0002570001b0340303c430149c70000d00c0c5480e1f40570000d00c3c0300f0380570001b035510300f0380570001b034030300f5400570001b03403030140b00570001b034030300f53c057000001540d00c0c03c0560001b034030314e0380570000d0cc030180c0500570001b034030300f30c0570001b0c80d3a80c03c5d7
  | 7, 0, 7 => 0x3406cb6034030300f70001b00d5703c0e1180570003406c0d00c9103c0e70001b00c1103c0e5580570001b034030300f5540570001b03406030520380570001b03c0e10c601180570000d0180c0500e1800570001b5509600c0c03c0570001b0c80d00c6110c057000000d01b034030301a60001b03403031310387170000d00c0c03c0e54c0570001b0c80d14c0c03c0570001b034030301a1840570001b2bc0d3c80c03c057
  | 7, 0, 8 => 0x76034031bc0f038007000000340603c0e0002560001b0340303ca310c0570001b0c80d03c431800570001b0355d0301c0380570001b0340c03c1a1800570001b034030300f5700570001b0340f038600002570001b034030315b5180570000d0180c0500e0147170001b4740d00c0c03c0570001b0c80325c0c03c0570000d0c55a00c0c03c0570001b564030440f0380570001b2c80d00c0c03c0570001b0340c5600f1cc057
  | 7, 0, 9 => 0x34030181103c0e0140080000d00c140387d0142570001b034ea0300f3785d70001b0c80303061118057000550343100c0c03c0570001b034030300e5880570001b034030300f2b80570001b034ea00c0c03c9c70001b034030300f0156170001b00c0c03c460149c70001b034035800f0380570001b034030300f0141370001b034030300f0395f70001b0345403c0e0142570001b034030315e03c0570001b0340304452038057
  | 7, 0, 10 => 0x5003403030140380570003406c0d1500c03c0e70001b1ec0d00c0c03c1370001b0343000c0f0380570001b034450300f0380570001b034ea00c0c0680570001b034030306139c0570001b0356600c0f0387470001b5940d00c0c03c0570001b03403030143280570000d59006030140380570001b00c9f03c0e1180570001b034031680e0142570000d00c0c03c791f40570001b00c0c03c4658c057000031e00c03c0e1f4057
  | 7, 0, 11 => 0x1b03403050720380570003403403030140387d70001b00c0c03ca31180570001b0c80c03c601180570001b0c80d00c9f03c0570001b0340f1cc720380570001b0340c03c0e5a80570001b0340303c0e5a40570001b00ca203c0e1180570001b2bc0d00c0c03c1370000d0300f0384c1f40570001b00c0c03d681180570001b0340603c0e014ad70001b0e80d00c2f03c0570001b0342400c140380570016706c0d00c0c03c057
  | 7, 0, 12 => 0xc806c0d00c0c0680570001b03406030670380570001b1ec7a03c0e10c0570000d204030300f1f40570001b0340603c0e3a00570001b0c80d00ca203c0570001b5b8030300f0382070016d034030300f0380570000d2901103c0e1f40570003406c0d00c0c1680e70000d0300f0500e1300570001b0e80d00c0f0142570000d00c0f1dc0e0142570000d0180f038430140070000d00c0c5b0140380570001b00c0c5ac0e558057
  | 7, 0, 13 => 0x34034030300f1dc0e70000d00d3f0387d0142570001b034030300f5cc0570001b2d80d00c0c11c0570001b0343100c6303c0570001b034031bc140380570001b034030300f0397270001b0340c5c40e1800570000d09c0303c0e0142570001b0343300c0f0142570001b064060440f0380570001b00d701e00c03c0570001b03406044140380570001b1ec0c03c0e5bc0570011403406030520380570003406c0d00c3b0500e7
  | 7, 0, 14 => 0x3406c0d0900603c0e70001b0c80d00c0c01c0570001b035782900c03c0570001b0c80d3ec0c03c0570001b5dc0325c0c03c0570017606c0d00c0c03c0e70001b5d40d00c0c0680570000d00c0c03c881f40570001b035640700e10c0570001b034030300e5d00570001b2bc0d00c0f10c057000060300f03846014007000501d80d00c0c03c0e70001b0340318c0e1840570001b034030300f0809c70003406c3a034030300f7
  | 7, 0, 15 => 0xd00c060500e0142570001b034031a40e1840570001b0343100c6903c0570001b0346303c0e18005700034034030313f0387d700032034060300f0140070001b034310180c1840570000d0c403030140140070000d0183b03c140380570017a0340603014038057000340342700c0c03c0e70003406c0d0cc030300f70001b034030301a0142070000d018d10301403805700076034540300f0380070001b035790300f038057
  | 7, 1, 0 => 0xd5e0030300f1f40570000d00c92030e90380570001b2d80d00c0c0500570000d00c0c03c0e1f42670001b03403030d60380570001b0343100c111840570001b03403244140380570001b1ec321e80c03c0570001b034035fc0c03c0570001b00c0c5f80f30805700076034030305a0380070001b0357d0300f0380570001b5f00d00c0f0380570001b034030bc0f0680570001b034330180c1840570017b034030300f038057
  | 7, 1, 1 => 0x1b034060300e518057000c9034030500e10c0570001b035820300f0380570001b034030300f0158170001b0357700c0c03c0570001b034032d40f10c0570000d03014038600140070001b5900c0700e1180570001b034034f80e10c0570000d2a406030140380570001b2bc030300f1180570001b600030440f0380570000006c0d00c0c11c0560001b0340303c1a0142570001b034060300f038747000cf064030300f038267
  | 7, 1, 2 => 0x1b03411038611800570001b034310440f1800570001b61c030440f038057000b80d01b0340303c4370000d3e403030140380570001b0c80d5900c0700570001b034032280e10c0570018606c0d00c0c03c0570000d00c0c03c0e6140570003406c0303c0e10c4670001b034030306b03805700034034030180c0500e70001b03403030be1840570001b03403031843dc0570001b03403030610158370001b0346903c0e180057
  | 7, 1, 3 => 0xd3a80c03c0e1f45d70000d0300f0384c38c0570001b0c80d0180c0680570001b0c8030bc0f1180570001b00cbc0300f0380570018a06c0d00c0c03c057000324080d00c0c03c0570003406c320340303c4370001b0358900c0c03c0570000d0180c03c0e00020700076034030300e1840070018806c0d00c0c03c0570003406c0d00c0c03c1a70001b034030440e518057000760343100c0c03c0070001b0340327c6b038057
  | 7, 1, 4 => 0xcf064530300f0380570001b0340303c0e4b80570000d00c0e184431f40570001b0358b0310c0380570000d0ac030300f0140070000d14c0c03c0e1f4057000c900c0c0500e1180570000d0c40303c431f40570001b00c0c2d40f1180570001b00c0c4f80e1180570000d00c0c0383e1f40570001b0c80303c460142570001b03403030613dc0570001b03454030140380570001b00c0c03cc20380570001b0340c2f80f180057
  | 7, 1, 5 => 0x1b648030300f038057000b80d01b00c0c03c4670001b0340c03d910385d70001b4740d0180c03c0570001b034030300e6400570001b0c80d00c0c4f80570001b0358f03c0e1800570001b00c0c2280e1180570001b00d8e0300f0382070001b0358d00c0c03c0570001b0c80318c0f1180570001b0340303ce7014257000760340c03c0e1800070001b0c80d00c0c6300570001b0c80d00c110680570001b0340c3140e0145d7
  | 7, 1, 6 => 0x1b03403368140380570001b0340c03c0e6540570000d03c0e10c601f40570001b0c80d00c0c2280570001b03403030d90380570001b034a40300f0380570003406c3200c0c03c4670001b0340f0384338c0570001b0340c03c603dc0570003406d94034030300f70001b035640300e3b40570001b034030ec0e0f80570001b0340303c0e64c0570000325c0c03c0e1f4057000c90344503014038057000c90c80d00c0c050057
  | 7, 1, 7 => 0x1b218030300e184207000b806c0d0180c03c0570001b2183100c0c03c2070001b36c0d00c0c03c0570008e06c0303c0e118057000030300e184461f40570001b034e500c0c03c0570003100c0c03c461f40570001b65c0d00c0c03c0570001b0e80d00c0c0500570003406c0d00c0c03ce770000d00c0c1dc140380570000d0300f1dc730380570001b034410300f0380570001b03403031960380570001b034030300f4bc057
  | 7, 1, 8 => 0x1b0343300c0c0500570013406c0d00c0c0680570003203403030611f40570001b034a40300f28c0570001b034030319b0380570001b0340c03c0e6685d70001b03424018140380570001b00cbd03c0e1180570001b0343100c0c3140570000d00c0c03c7d0149c70008e2e01b0340303c0570001b0340c1cc0e1840570001b034030300f6640570001b03403031980380570001b0344127c0f0380570001b034310300f1cc057
  | 7, 1, 9 => 0x1b0340303c79014fa70001b034030300f6780570001b2180c03c0e1802070001b034450440f0380570001b0c80d00cbd03c0570000c03c0e180461f40570000d00c9f03c0e1f40570001b034030319d0380570001b034036700e1840570001b034030313e3780570001b15c030300f0380570000d0180c03c0e015307000b806c0d00c1103c0570001b0300f038e31180570008e06c320340303c0570000d09c0303014038057
  | 7, 1, 10 => 0x1b0c4030440f0a4057000320340c03c601f40570003406c0d00c6303c0e70001b0340c3140e1800570001b03406038610142570001b034030280f0380570000d00ca203c0e1f40570000d00c14038050002570001b034310180f0142570001b0c80d00c0c67c0570001b034030301a1180570001b034030ec0f0380570001b0c80d0300f38c057001140340603c0e10c0570001b0356631c0f0380570013406c031e00f038057
  | 7, 1, 11 => 0x1b034035c00c03c0570001b4a80d00c0c03c0570000d0300f0384c0140070001b0340303c2c10c0570001b034060300f3780570001b034030301a1f40570001b1240303c0e10c0570001b00c14038431180570001b034030300f6800570001b0345c00c0f0380570001b0c80d00c0c03c6570001b034330180f0142570000d00c060300e0f80570001b0340303c430143970001b00c110a40e1840570000d00c0c03c0e188057
  | 7, 1, 12 => 0x8e0d01b034030386170000d00c0c03d31038007001140180c03c0e1180570008e0d01b0343100c0f70001b034032f80f0142570001b0440f0a40e1800570001b0c80d00c1410c0570003406c0d00c6903c0e70001b03403030140680570001b035a100c0c03c0570003406c0d0180c0386170001b034030500e0002570000d3a8920300f0385d70003403403030140380070003406c0d0c4060300f70001b0343100c0c4fc057
  | 7, 1, 13 => 0x1140c80d0180c03c05706c0d00c7a0300f0143980001b034030300f11c0570003406c0d00c110386170001b00c0c03c460143970003406c0d0c4030440f70001b03403031a50380570001b034030a8140380570001b034030300f6900570001b034030440f3780570000d0b4030300e1840570001b0340368c0c03c0570000d0b43100c0c03c0570000d0b403030210380570003406c0d0cc060300f70001b035a200c0c03c057
  | 7, 1, 14 => 0x1b00c1103c440380570001b0340303cf70142570008e0d01b0340f0386070007b1e80c03c0e1f40570003406c0d00c0c2f80f7001a903403030140380570001b00c0c03c2c1180570001b0340303c0e6a00570001b034030300f52c0570001b69c0d00c0c03c0570001b034030300f69805700003248970300f0380570001b0340603c0e014c470001b0340c4fc0e1800570001b034030bc0f3dc057000760340303c0e000257
  | 7, 1, 15 => 0x1b034060306b0380570001b035ae0300f0380570003406c0d0440f0386070001b035ad00c0c03c0570001b0c84900c0c03c0570001b0c803030141180570001b03403031520380570001b0c80d00d1703c0570001b00c3b028140380570001b258030300e1840570003406c0d00c0c03dac70001b034030300f6ac0570001b5d403030b50a40570001b2583100c0c03c0570000d0b40c03c0e1800570001b0340303c0e6a8057
  | 7, 2, 0 => 0x1b6cc030300f0380570001b034030446b0380570001b2580c03c0e1800570001b0343100c0c1480570001b018bc0300f0380570000d00c920300f038057001b206c0d00c0c03c057001b1034060300e1840570003406c0d00c0c03cf770000d5900c0700e1f4057000af034030300f1f40570001b034030301439c0570001b0340c03c0e6c00570000d00c0c03c0e6bc0570001b2d81900c1103c0570001b034030300e390057
  | 7, 2, 1 => 0x1b034036e80f0380570001b034030180c0680570000303c0e1187d0142570001b6e40d00c0c03c0570001b03403031b80380570001b2bc0d00c8203c0570001b03403030e90380570001b5d406030290380570001b034030300f6dc0570001b0180c03cc20380570001b0340303db632c0570001b034030300f4b405706c0d00c0c0a40e015278000340340303c0e10c7d70001b03403031b51840570001b03403031b4038057
  | 7, 2, 2 => 0x1b5d4032f4290380570001b0340c1480e1800570001b0340303c796f80570001b5d403044290380570001b00c1103cc20380570001b034030300f6f4057001140342b00c0c03c0570000d00c922880f0380570000d0180c0500e0f80570018000c0c03c0e6f00570001b0340f1cc0e0142570001b00c0c03c0e6ec05700032034030bc0f1f40570001b2180303c0e0802570001b034030307503c0570001b0340334014038057
  | 7, 2, 3 => 0x1b034032206110c0570001b00c0c03dc10382070001b0340318c140380570001b035c000c0c03c0570000d00c0c2d40f1f40570001b3ac0d00c0c03c0570001b03403030dd0680570001b0900303c0e1180570000003406030520380560001b0340c0700e0152770001b6fc0d00c0c03c0570000d00c0c4f80e1f4057000320340303c7d0142570001b0340603c0e32c0570001b034033140e0142570000318c0f038461f4057
  | 7, 2, 4 => 0x1b2180d00c0c068057000b80d00d00c0c03c7d70001b0c80d0900303c0570001b03403031c30380570001b0340603140038717000cf064030308a0380570001b0c80d00c0c2740570003406c0d0300f1cc0e70000d2900c038611f40570000d00c0c2280e1f40570000d0c4a40300f1f40570001b0340c03c0e1300570001b034060300f4bc0570001b00c0f1c80e1180570003400c0c03c0e1187d70001b708030300f038057
  | 7, 2, 5 => 0x6c0d00c1a10c0560001b034030301401c0570001b0343100dc903c0570001b034310180c0500570001b0344f00c0f038057001c803403030140380570001b034a40440f038057000c9034030ec140380570001b0c80d00c0f1c8057000340c80d00c0c03c7d70001b00c0f039c71180570003406c0d00c0c3140e70001b00c1103c0e7180570000d00c0c0383e014007001c500c0c03c0e7100570001b034063500f038057
  | 7, 2, 6 => 0x1b034330180c050057000cf064060300f038057000cf03406030140380570001b035cd00c0c0b00570001b00c6f03c0e1180570001b034060319b0380570000d0180c03c0e1f4057001cc0d00d00c0c0500e70001b03403045400387170001b0181103c0e1180570001b034410440f0380570001b035cb00c0c03c0570001b0358b0301c0380570001b064031a40f0380570001b034031a4140380570001b00dca0300f038057
  | 7, 2, 7 => 0x1b034034fc0e0142570001b034037440c0680570001b740030300f0380570001b035cf0300f0380570001b0643100c1103c0570001b0343100c110500570001b00c0c220611180570001b2d80d00c0f10c0570001b0343100c0c19c0570008e0340303c0e1f40570001b15c060300f0380570001b3c003030440380570001b00c0c0a40e7380570001b034030500e2000570001b034530300f0382670000d09c0603014038057
  | 7, 2, 8 => 0x1b034030300f7500570001b03403030be0500570000d0b40303c0e0142570001b034060ec0f0380570000d00c45030140380570001b035d30300f038057000cf064030440f0380570000d00cbd03c0e1f40570003406c030440f0a40e70001b0c80d00c6f03c0570000d00c0c0500e015d270001b0c80d0181103c0570003406c0d0180f0382570001b034311b00c03c0570001b064030440e1840570000006c0d00c0c03c136
  | 7, 2, 9 => 0x1b0641103c0e1800570001b034110500e1800570003406c0d00c0c4fc0e70001b034031e80c0680570001b0340c19c0e1800570000006c030280f0380560001b0c80d00c0c16c0570000006c030301a1180560001b035640310c0380570001b0356600c0c0680570000d00c0c0383e5180570001b034030302c014717001d506c0d00c0c5000e70000d0180c03ca31f40570000d0300f038e31f40570001b034032240f038057
  | 7, 2, 10 => 0x1b034037640c03c057001140340c03c0e1300570001b03403030143dc0570000d0640303c0e0002570003406c0d00c0c7600f70001b0345403c0e10c0570001b035d70300f038057000340342d00c0c03c0e70001b034030308c03c0570001b03403030f60380570001b2d8030300f1180570000d00c1103ca31f40570001b00c9103c0e1180570000003406044140380560001b00c0c03c0e758057000760340303014038007
  | 7, 2, 11 => 0x1b034031680e10c0570001b03431030611800570000d019de03014038057001dd034030300f0380070001b034030300e1847470001b0343100c0c03c7470001b0c80d00c9103c0570000d00c14038431f40570001b00c0c7700e1180570001b3a8970300f0385d70001b0343100c0c03c1370001b0356400c0c0b00570001b0357800c0c03c0570001b00c0f309db0380570001b034030300f0382670001b768030300f038057
  | 7, 2, 12 => 0x1b00c0c03c510380570003406de3034030300f70001b034030301a014007034030180c050440380580001b034030300f015e270001b1ec811e80c03c0570001b0342b00c1103c0570001b3c40d00c0c03c0570000d7840c03c0e1f40570001b0c92400c0c03c0570001b034031480e0142570003406c9600c0c03c0e70001b034030300f1980570001b0343100c0c5180570001b034030300f7800570001b77c030300f038057
  | 7, 2, 13 => 0x1b00c0c03c0e7a00570001b034030300e79c7170001b21803030140382070001b03403031e603c0570001b034030300e0f80570004900c0c03c0e1f40570000303014038461f40570001b0340c039461800570001b0342431c0f0380570001b035e50300e7900570001b0e80d00c0f10c0570000d00c0f1dc0e10c0570000d00c0c03c7d0143970001b0340c03c0e1807470001b1500c03c0e1180570001b0340303147038057
  | 7, 2, 14 => 0x1b00c0f308720380570000d0180c03c0e38c0570001b034030300e7a80570003203403030141f40570000d248060300f0380570000d09c0303c0e10c0570001b0343300c0f10c0570000d0180c03c0e7a40570001b034030317e03c0570001b00c0c1680e1180570001b0340c03c6e0380570001b0340c050730380570001b0c80d1500c03c0570003406c0d00c0c1480e70000d00c0c03c2c1f40570001b034530300f038057
  | 7, 2, 15 => 0x1b0c80d00c0c6100570001b0e8030300f118057000030300f1dc0e1180570001b2bca600c0c03c0570001b7b40d00c0f0382570000d2900f0387d0142570001b0c80d00c0c1680570001b564030440e184057001ec0d01b0340303c0e70001b0c80d0301a1800570001b00c3b0500e1180570001b7ac0d00c0c03c0570001b00c970300f0380570001b034ea2880f0385d70001b03406031b40380570000d00d3f038431f4057
  | 7, 3, 0 => 0x1b0900603c0e1180570001b034060300f1e40570001b00c972880f0380570001b034030300f26c05700032034030300f1dc0570001b03403050e00380570001b00c11050290380570001b018780300f0380570001b03403030ae1840570000d0b4220300f0380570001b034060500e0142570001b0c80d00c3b0500570003403406030140380570000d0180c03c520380570001b0340355c0f0380570000d00c920440f038057
  | 7, 3, 1 => 0x1b0340303c1a10c0570001b034030440f1e40570001b034030300f58c0570001b034450300e1840570001b034311140c03c0570001b03403500720387170001b564030300e7bc0570000d7b8030300f0380570001b5940d00c0c184057000030313f038461f40570001b0340340c14038057000b806c0d00c0c1840570002700c0c03c0e1180570001b0cc030300f11805700034034a40300f0387d70000d00c060500e10c057
  | 7, 3, 2 => 0x1b034810180c03c0570001b0341103c0e1300570000d00c0f1c80e1f4057000b806c0d0300f1800570001b0344f0180f0380570000d0b403030140380570000d09c03031400380570008e0d01b034030500e70001b034030300f01505700032034030313f1f4057000860b4030300f0382070000d0900303c0e1f40570001b034030500e014e17000320342700c0c03c0570003406c0d0180c0500e70001b0c80d0900603c057
  | 7, 3, 3 => 0x1b7d40c03c0e7d00570001b7cc0d00c0c0680570001b0348100c1103c0570001b1ec0d00c0c0680570000003424018140380560003406c0d4c80303c0e70001b124033980f038057000030180c0500e1180570001b0343100c610142570001b035f200c0c03c057000347c41b0340303c0e70003406c1900c1103c0e70003406c0d00c110500e70003406c0d00c0c19c0e70001b03403031f00380570001b034030300f5a0057
  | 7, 3, 4 => 0xd0181103c140380570001b034030300f56c0570000d09c030301c0380570001b034060300f2200570001b03403030de1840570001b7dc030300f0380570000d00c6f03c0e1f40570001b03403031f60380570001b0c80303c4311805700032034030180c0500570001b25803030140380570001b00c0c03c1a1180570001b2bc0d00c0c0680570000d0181103c0e1f40570001b03403031731840570001b00c0f03846000257
  | 7, 3, 5 => 0x1b034030440f2200570001b03403031400680570001b00c0a03014038057000320e80d0180c03c05703403030141100e0140080000d00c0c03dfa1f40570001b0340303c4339c0570001b035f90300f0380570000d00c0c03c0e7e00070001b034030308a0382670001b03403039460142570001b0c80d00c0f0002570001b0340e184600142570000d00c0c220611f40570003406c0d0c4030306170001b0343103c60014257
  | 7, 3, 6 => 0x1b258037780f0380570001b0340303c0e7fc0570001b0343100c0f014c470003406c0d0c40c03c6070001b0340303c0e7f80570001b034060300f03826700000034030301a1f40560001b0340c03cde1800570001b034060308c03c0570000d62c060300f0380570001b034030300f7f40570001b00c0c03c0e7f00570001b0c80d00c2f0680570000d5b8030300f0380070001b0348b0300f0380570001b034030300f7ec057
  | 7, 3, 7 => 0x1b00c0c03ce7118057000cf2d81900c0c03c057000b6034030300f1f40570001b034030300f0148d70000d00c9103c0e1f40570001b03403031c10387170001b0340343c1403805700000034030500e0002560001b034030301a0145d70003406c0d00c0c0394670001b2180d00c0c03c3970001b0340303861014c470003406c0d0300e1846070001b034ea0313e0385d70001b0c80d00c1a0142570000d00c0f03a001f4257
  | 7, 3, 8 => 0xd2900c0500e1f405700203034060300f0380570001b034c70300e1840570001b034900300f038057000030300f1dcc20380570001b0343131c0c03c0570001b0340c03c0e8080570001b0340f03860014c470003406c32034030301a70001b034530308a0380570001b034030301a0700570000d00c0c1dc0e0147170001b0343100c0c1ac057000550c80d00c0c03c0570001b034030440f0382670001b00c0c80429038057
  | 7, 3, 9 => 0xb806c0d00c0f0142570001b034ea0440f0385d70001b034b100c0f0380570000d1500c03c0e1f40570001b034060386110c0570001b034930300f0380570001b0340c1ac0e1800570000d59003030770380570000d00c14038430140070001b00c0c3080e1840570001b034310180f10c0570001b5d43100c0c0a40570001b0c4030300f3080570001b034030300e8100570001b034060300e0f80570011406c0d00c0c068057
  | 7, 3, 10 => 0x1b824030440f0380570001b06403044140380570001b0343100c0f32c0570001b034530440f0380570001b034030300f014b470001b0344503c0e0142570001b018970300f0380570001b034030313e038057001b1034030300e5180570001b034030300e8200570001b036070300f0380570001b034030440e0f80570001b00c6303c0e1180570001b036061040c03c0570001b00c0c03c0e8140570001b034330180f10c057
  | 7, 3, 11 => 0x1b034062640f0380570001b034030301a1800570020a03403030140380570001b034a40300e1840570001b034032f80f10c0570001b034030308a0380570001b034312900c03c057000f003406030140380570001b0c80d00c6303c0570000d00c0c500770387170001b5d40c0a40e1800570001b0300f3080e1800570007603406030140380570000d00c0c1680e1f40570001b034030386132c0570000d0180c05029038057
  | 7, 3, 12 => 0x1b00c6903c0e1180570001b0342403c0e1300570001b034060300f26c0570000d00ca90300f0380070001b830030300f0380570001b0180c038611180570001b034410300e1840570000d00c3b0500e1f40570001b0343100c0c5007170004900c0c03c0e0140070000303014038460140070001b0c4060300f1180570001b4680d00c0c03c0570001b034311040c03c0570001b0360b00c0c03c0570001b00c970440f038057
  | 7, 3, 13 => 0x3203403030140140070001b03403032110380570001b03403032100380570001b0340383c0f0380570001b034060300f0149c7000760340303c0e10c0070001b0340f038cb1800570020e06c0d00c0c03c0570001b0cc060300f1180570003a034030300f1f40570001b034030301a0147170001b0c80d1a00c03c0570000d2900c4fc0e1f40570003406c0d0c00303c0e70001b0360d0300f0380570003406c0d1140c03c0e7
  | 7, 3, 14 => 0x1b0340303cde0142570001b0340384c0c03c0570001b0340627c0f0380570001b0341900c0c11c0570001b2bc7b1e80c03c057000cf064030300e1840570008e06c0d00c0f0380570001b0340303c433dc0570001b8480d00c0c03c057000cf0643100c0c03c0570001b0c80d00c6903c0570001b00c11038611180570001b034030300f0003970001b03403778670380570001b0c4030440f1180570001b0c80d0180c184057
  | 7, 3, 15 => 0x1b0356400c0c0680570003406c0d00c0e1842570001b03403030140387470002d00c0c03c0e0142070021506e1400c0c03c0e7001cc034060300f0380570003406c0d0c40303c2570001b5500d00c0c03c0570001b00c0c2f80f1180570000d0cc030300f1f40570001b034030440f0149c70000d0900603c0e1f40570001b3487a0300f0380570001b034032dc0f3dc0570001b0340c5000e1807170001b124030300f038007
  | 7, 4, 0 => 0x1b0440f0386011805700000034310180c0500560001b034030ec0e1840570001b0340c8600e85c0570001b034030301a0143970001b034060300f28c0570001b0343100c3b03c0570000d00c0c0500e1300570001b0340c03c0e38c0570001b0340c03c0e8580570001b034062880f0380570001b0345e00c0c03c0570001b03431030141800570000d0900603c140380570001b0343100c8203c0570001b0c80d00c11184057
  | 7, 4, 1 => 0x1b0c80d0440f1800570001b0340303c0e2ac2570003406c0d03c0e1802570021f064030300f0380570001b0361e0300f03805700000034330180c0500560001b03403038618740570003406c0d00c0c03cde70001b034a90300f038a870000d00c0c28c611f40570001b00c0c0a40e0161c7000cf0640c03c0e1800570007600c0c03c0e1180070001b034030300f0161b70001b034030300f03a1a70001b034030300e864057
  | 7, 4, 2 => 0x1b2180303c0e10c2070001b0343b03c0e1800570001b034030300f88c0570000d1702700c0f0380570001b8880d00c0c03c0570001b0340c03d3c0380570001b034038840f0380570000303c0e10c461f40570001b0340c03d9e180057000760c80d00c0c03c0070001900c0c03c0e0002070000d00c0c0500e0002070001b035ad1500c03c0570022006c0d3a80c03c0e70001b0b4030300f0382070001b034030440f28c057
  | 7, 4, 3 => 0xd2480c03c0e0145d70003406d7c0340303c0e7000320340303c431f40570001b0342b00c0c1840570001b034033140e10c0570000d00c0c03c1a1f40570001b0340389c0f0380570001b034031ac0e0142570000d00c0f0387d000257002260342b00c0c03c0570001b894030300f0380570001b25803030670380570000d0300f28c601f40570001b0340f1cc0e10c0570001b034038900f0380570001b034037780f038747
  | 7, 4, 4 => 0x346181b034030300f70001b0342b0300f1800570003406c0d00c0c1ac0e70001b5d4030a40e0142570001b00c0f3080e0142570001b5e80d00c0c0680570000d0181103c0e0140070001b5d4030300e7180570003a034030180c03c0570001b034030300f0240570001b035e10300f0380570000d00c0f0500e0002570000d00c060ec140380570001b0362900c0c03c0570000d00e2803c0e1f40570003406c0d00c0f038c47
  | 7, 4, 5 => 0x1b03445030140380570001b8b003030290380570001b0c80d0300f1cc0570022b03403030140380570001b0c88600c0c03c2070001b2bc0d0180c03c057000b806c0d00c0c0500570003200c0c03c461f4057001880d01b034030300f70001b00c0c3140e1180570003406c0d31c0c03c0e70001b03403030ca0f80570001b1ec7a0440f0380570001b034038a80c0680570001b124030300f0380570001b0300f1cc0e118057
  | 7, 4, 6 => 0x1b8c0030300f0380570001b0340c03c606ac0570001b0c80d00c0c3140570000d00c920300e1840570000d00c0c03ce71f40570001b034031bc0f0380070000d0c4032480c03c0570003406c0d0180f0384370001b034030300f0162f70001b8b8030300f0380570003406d7500c0c0a40e70001b034034fc0e10c0570001b7cc0d00c0c03c3970003406c030300f3080e70001b8b4030300f0380570001b258030300f038747
  | 7, 4, 7 => 0x1b034b10180f0380570001b034031f80c03c0570001b0c80d0182f03c0570001b034030300f03a3370000d06406030140380570001b00c0c03c0e4280570001b034035000e0947170001b0180f038460142570001b0344103c0e0142570001b034030315803c0570000d0b40303c0e10c0570001b035640441c0380570001b2bc0d00c1103c0570001b034038c80f0380570001b8c4030440f0380570001b034a403c0e014257
  | 7, 4, 8 => 0x3406c0d00c0c3640e70003406c0d2900c03c0e70001b03406030b503c0570001b034060300f014b470001b00c780300e1840570001b034060313e0380570000d2480c03c0e1800570001b0c80d0180f0142570001b034030312903c0570001b0c4031e00c03c0570001b0186303c0e1180570001b0343100c140142570000d00c0c0500e014a870003406c0d00c0f038cb70003406c0d00e3403c0e70000d5740303014038057
  | 7, 4, 9 => 0x1b03403030143780570001b034030300f0e45d70001b034060308a0380570001b034037780c0b00570001b034030300f3280570000d8d80c03c0e1f40570003406c060300f0384670003406c0d1040c03c0e70001b03403032350380570001b00c0c4fc0e1180570000d00c0603c0e000257000cf0640303c0e01425700134034f900c0f0380570001b03403030791840570001b0c8030440f0a4057000c90340603014038057
  | 7, 4, 10 => 0x1b03414038600142570001b0c80d00c0c4fc0570000d2a4060300f0380070000d00c0c0500e014ab70001b0342400c0f0380570003406c0d0c403030147000c903403044140380570001b03403044b503c0570002d00c0c03c0e1180570001b0340c038611300570001b034030453e0380570001b00c1103c0e710057000b80d01b034060300f70000d00c6303c0e1f40570001b034310300f1300570008e0d01b00c0f038467
  | 7, 4, 11 => 0x1b034030448a0380570001b034030300e8e80570008e0d01b0c80d00c0f70000d00c0f28c7d0142570000d1500c03c0e0140070003433c1900c0c03c0e70001b0340c03c7918005700000034060500e0142560003406c030440f0384670001b034030300f03a3970001b034330300f1300570001b00c0f038460163870001b1e00c03c0e1800570008e2e03406c0d00c0f70003406c32034060300f70001b034030300f016377
  | 7, 4, 12 => 0x3406c0d030140386070000d124030300f0380070001b0340303c0e0163c7000cf064031a40f0380570000d00c0c03c0e8ec0570000d00c6903c0e1f40570001b0340303c0e71c0570008e06c0d0180f0380570003406c32034030440f70000d0180c038611f40570000d0c4060300f1f40570001b03403030160380570001b0348100c0c1840570001b034031480e10c057000b80d01b034030440f7000320342d00c0c03c057
  | 7, 4, 13 => 0xd00c11038611f4057001c80340c0500e1800570000d0c4030440f1f405700034034030300f28c7d70000d00c0c03e401f40570023f06c0d00c0c0680570001b034062f40f0380570001b0340c0700e8f8057000000d00d0180c0500e60001b0363d0300f0380570000d0180c0500e1840570003406c0d00c3b03c0e70000d0c4060300f0500570000d0cc060300f1f40570000d00c0c1680e0140070001b034030500e014c47
  | 7, 4, 14 => 0x1b0340c1cc0e0147170001b0340c03c0e2fc0570001b00c0c1480e1180570000d00c0c2f80f1f40570001b0340c03c0e9080570003a034030300f0140070001b03403030670387470001b034030300f7e80570001b218030306b0382070001b0342b00c0f0142570001b034810300f1800570000d00c3b0500e0140070000d0180c0500e1300570001b0c89600c0c03c0570001b0343100c0c9040570000d0cc060300f050057
  | 7, 4, 15 => 0x1b0c80d00c0f2680570001b0300f308730380570001b0340303c0e8002570001b0340c03c881800570003406c0d0ac030300f70000d0900603c0e0140070001b0c80d00c0c1480570000d0440f038601f40570001b03403032450380570000d00c0c0580e0145d70000d0b4030300f0382070000d2900f038431f40570001b034c7030140380570001b0340303c0e9100570001b0341103c0e38c05700243034030300f038057
  | 7, 5, 0 => 0x1b87c030300f0382070001b036490300f0380570000d920030300f0380570000d3a806030140380570001b03403032470380570001b03564030730380570001b0340303c0e3540570001b034030500e4b80570000d0183b030140380570000d00c0c03cf71f40570001b9187a0300f0380570001b03403031910387170001b034030300e1842670001b034060500e10c0570001b0343100c0c03c2670001b00c0c050c2038057
  | 7, 5, 1 => 0x1b218410300f0382070001b034030300f9340570001b034a4030140380570001b034060300f0143970001b0e80d00c0c0680570001b034030324c0380570001b0340c03c0e1802670024b06c0d00c0c03c057000a40300f038461f40570001b4684900c0c03c0570001b00c110a40e0147170000d00c9203c0e0142570001b034030500e32c0570001b03403031dc0380570001b9280d00c0c03c0570001b25c0c03c0e0145d7
  | 7, 5, 2 => 0x1b034060300f0b00570001b03403031310393070001b0c80d00ca503c0570000d0b4030306b0380570000d3303100c0c03c0570001b034ea0300e1845d700032034a40300f1f40570001b00e4f03c0e1180570000d0300f1dc6e0380570001b124060300f0380570001b0180c0500e1180570001b034313a80c03c5d70001b03441030140380570001b0340c5007303871700114034060440f0380570001b034030324e038057
  | 7, 5, 3 => 0x1b00c0c19c0e1180570001b0c80d0180c0500570001b034030325203c0570001b0340303c790142570001b0365100c0c03c0570000d00c0c0500e9400570001b034530300e1840570001b034540300f0380570001b0343100c6110c0570001b59003044290380570001b034030440f0143970001b0343114c0c03c05700034034032480c03c0e70000d0180c03c0e014b97001b20d01b034030300f70001b0343100c0c0f8057
  | 7, 5, 4 => 0x1b00c970300e1840570001b0340f0384c0142570000d00c0c3140e1f40570000d0180c0500e0153070001b0c40325c0c03c0570001b03403030560380570001b034030440f0b0057000cf06403030140380570001b034270301c0380570000d00c0c0500e1f40570000d0300f1cc0e1f40570001b124030440f0380570001b00c110500e1180570001b1e80c03c0e94c0570000d00c0c03c0e801d270008600c0c03c0e1f4207
  | 7, 5, 5 => 0x1b034030394610c0570000d57406030140380570001b0360600c0c03c05700000034060300e0f80560001b0340e184431800570001b034030301a0b80570000d0180c0500e0142070001b0343103c431800570003406c031e00c03c0e70001b0c81900c1103c0570001b0c80d00c110500570003406c0d00c140382570001b0340c0383e1800570001b0c80d00c0c19c0570017503406030140380570001b034030305a038057
  | 7, 5, 6 => 0x1b0340303c050e65570000d0180f0387d0142570001b1ec7a2440f0380570000d00c0c03c770380570001b034a40313f0380570001b0c403030611180570000d00c0c050a31f40570001b0348100c0f0142570001b2bc0d00c0c16c0570001b034033680f0380570001b03403028140380570000d0180c0500e014a870001b258c70300f0380570001b0340c03e540380570001b1ec0d00c0c16c0570003406c0d00c0c03c797
  | 7, 5, 7 => 0x34060300f0a40e01400800050034060300f0380570001b00c0c03c0e1187470000d0b4410300f0380570001b00c1103c0e42405700134034034440f0380570001b0c80d00c1a10c0570000d0180f0500e0142570001b0c80d00c0c9600570001b03403030210380570001b03403030610149c7000030440f0a40e1f40570001b034030300f95c0570003406c0d0300f0384c70001b25c0c03c0e1800570001b0365600c0c03c9c7
  | 7, 5, 8 => 0x1b0340603c7203805700034034060300f0387d70000d00c0c4c4140380070001b0340c03c0e96a5970001b00c0c039461180570000d00c0c4fc0e1f40570001b0340303c880142570001b0300e184601180570001b0340327c0e1840570001b2bc0d00c9103c0570003406c0d72c030300f70001b0c40c03c601180570003406c0d204030300f70001b0343100c9f03c0570000d09c030300f0380570001b47c0d00c0c03c057
  | 7, 5, 9 => 0x1b034030301a014dc70001b03403030a31840570001b0c80d030611800570001b0365b0300f0380570001b034032880e18405700034034060300f0500e70000d00c0c4fc140380570001b0343100ca203c0570008e0d00d00c0f0387d70001b0340c03c600149c70001b0c80d00c0c03c7470001b0342b00c0c0500570001b0c80d00c0c03c1370000d0180c5b00f0380570000006c0d00c0c01c0560001b0346c0301c038057
  | 7, 5, 10 => 0x1b034030300f9840570026006c0d97c0c03c0e70000d00c0c9780e1f405700000124030300f0380060001b0340303c0e0982570001b034061bc0f0380570001b00c11050440380570000d00c0c4fca31f40570003406c0d00c0c03c8870001b0365d0300f0380570001b0c8030301a1180570001b0349f03c0e18005700034034030440f0387d70025c034030300f0380570001b0340303c0e49c2570001b0c80d00c0c518057
  | 7, 5, 11 => 0x1b034030326403c0570001b035f90300e1840570001b1e80c03c0e0166370001b348d10300f0380570001b034031600f0380570001b034030315b1840570001b00c0c1ac0e0142070001b03403030290b005700262034030300f038057000b806c0d00c0f10c0570001b0340c03ca31800570009600c0c03c0e1f40570001b03406030881840570001b034a203c0e180057000cf06c0d00c0c0680570001b0e80d00c0c01c057
  | 7, 5, 12 => 0x1b00c0c03e670380570000d00c0c1480e1f40570001b00d6003c0e118057000000b4030300f0382060000d0cc060300f0140070000d00c92030c50380570000d00c0c03c7d0166670000006c0d0180c0680560001b034030a80f0380570000d00c0f0387d9940570000d00c92030140380570001b03403044881840570000d0180c038610140070000d0c4060300f0140070001b0c80d00cb703c0570001b0344503c0e10c057
  | 7, 5, 13 => 0x1b0345303c0e0142570001b034030300f014dc70001b03403030750500570001b03403032690380570001b034033c80c0680570001b2d80d0180c03c0570001b036680300f0380570001b0340603c0e3540570001b034030383e0142570001b034062440f0380570001b034031a40f0382670001b1ec7a0300e18405700114034240180f0380570001b034c7030670380570001b1ec311e80c03c0570001b034ea03c0e174257
  | 7, 5, 14 => 0x1b2d80d00c1103c0570001b034030300f9b40570000d00c0c03c0e9b00570001b03403030141e40570001b1140c03c0e1180570000d00c0c03c0e4ac0570001b0c80d00cbb03c0570013403406030140380570001b6500d00c0c03c0570026b034060300f0380570001b218030300f1e42070001b00c3b0280f0380570001b00c78030140380570001b0366a00c0c03c0570000006c0d00c11068056000b806c030300f118057
  | 7, 5, 15 => 0x1b034037780c0680570000d00e730300f0380570001b034030300f9c80570001b0c80d1140c03c0570003406c0d0c40303c4370001b0340c0500e1300570003406c0d00c0c0383e70001b0340c4f81c0380570001b034030300f9c40570001b0367000c0c03c0570001b0340303cde10c0570000d00c0c03e6f1f40570001b00c9703c0e0142570001b034030300f9b80570001b2bc0d00c0c1840570001b035640c40c070057
  | 7, 6, 0 => 0x1b034030383e2000570001b2bc0d0300f1800570001b034531a40f0380570001b0c80d00c0c9d80570001b00c0e184460142570001b03403031710380570001b0c40303c460142570000d00c0c4fc0e7a40570001b034030301a01c0570001b1040c03c0e0142070000d0180c0500e1180570003406c0d00c0e1844370000d9d4030300f0380570003406c0d14c0c03c0e70001b034030300f9d00570000d590270301c038057
  | 7, 6, 1 => 0x1b0c80d00c610142570001b0343100c0c4f80570001b00c63038611180570003406c0d03c0e10c6070000d0180c03c0e0f80570001b0c40318c0f1180570001b124031bc0f0380570001b0340303cd00380570001b0340303c052702570000d0180c0500e1f40570001b0354231c0c03c0570001b9dc0d00c0c0680570001b034c70300f0387470001b0c80d00c2f1840570001b0348100c0c0500570003406c0325c0c03c0e7
  | 7, 6, 2 => 0x1b0340318c0f0380570001900c1103c0e1f40570000d00c110500e1f40570001b0340303c0e098d870003406c030300e1844670001b03c0e180460142570000d00c0c19c0e1f40570003406c3100c0c03c4670001b036360300f0380570001b03403030b51840570001b00c0c03cde1180570001b034540440f038057000c90343100c0c0500570001b034060305a0380570001b0340303278038057000000344503014038056
  | 7, 6, 3 => 0x1b18c0f038601180570000d00c06030520380570001b9e4030440f0380570001900c0c03c0e0142670001b034030445a0380570003406c0d00c0c03c9c70001b0340322414038057000b80d01b034030306170001b034063680f0380570001b034031ac0e10c0570001b03403030142200570001b2180303c0e080fa70001b034060ec140380570001b0c80d0bc0f1800570001b034030300f3b00570001b0343100c0c228057
  | 7, 6, 4 => 0x3406c0c03c0e1804670003406c0d00c9f03c0e70001b034030301a3dc0570001b9f0030300f0380570001b034030ec67038057000c90340c0500e1800570001b0340c2d40f1800570000006c03028140380560001b034030300e9ec0570001b0340c4f80e1800570001b0340303ca30142570003406c32034030306170001b0c80d03c600142570001b0e80d0180c03c0570001b034039e80f0380570000d0180c03c77038057
  | 7, 6, 5 => 0x1b034030300f9f80570008e06c0d00c0e184057000b80d01b0340c03c6070001b034033bc0f0380570001b5d4030a40e10c0570001b00c979f40f0380570001b00c0f3080e10c0570001b0e80d00c1103c0570008e06c0d0c40303c0570000d00c1103c770380570000d0c403030611f40570001b034030308c0500570001b0340c2280e1800570003406c0d00c0c0680570001b034030300f01c0570001b00c0f03846014c47
  | 7, 6, 6 => 0x1b00c0c1ac0e1180570000d0642b00c0c03c057000551ec0d00c0c03c0570001b0343100cbd03c0570003406c0d00c0c03ca370001b0c80d00c0f014c4706c0d00c29038050947180003406c320340c03c6070001b034030300f9000570001b034030300f03a7f70000d0180c4fc0e1f40570001b6080c03c0e1180570003406c0d00ca203c0e70001b064030300f0382670001b03403030140382670000d09c060300f038057
  | 7, 6, 7 => 0xd0180f038050002570010106c8600c0c03c0e70001b0340800c0f03805706c0d00c0c03c290143980000d09c030440f0380570001b0340c0386138c0570001b0343300c1103c0570000d00c0c03c0e1f47470000d0180c050440380570001b034310300f38c057000af1540d00c0c03c0570001b034f300c0c03c0570001b0340c03c0ea040570001b1540d00c0c03c0570001b03403032800380570001b034032f40e184057
  | 7, 6, 8 => 0xd00c0ca18140380570001b034030300f03a8570001b034a403c0e10c0570001b0340f03860a100570001b034030300f6b005700283034060300f0380570000003403030160380560001b0c80d00c0c1ac0570000d00c0c039461f40570001b034030300f03a8270008e06c0d03c0e1800570000d0300e184601f40570001b31c0c03c0e1180570000d00c114fc0e1f40570001b034030300f0158370000d0c40c03c601f4057
  | 7, 6, 9 => 0x1b034ea030c50385d70001b034580180f0380570001b9e47a0300f0380570001b0340c03c0ea200570001b034a90300f0385d70001b034ea030140385d70001b0368700c0c03c0570001b0c80d31c0c03c0570001b034035000e10c7170001b0180f038431180570001b1ec7a03c0e0142570001b034bd03c0e1800570001b0344103c0e10c0570001b124540300f0380570000d00c0c0500e5180570001b00c0c05051038057
  | 7, 6, 10 => 0xcf0640303c0e10c0570001b00c0f038cb1180570001b124030305a0380570000d00c06044140380570001b0c80d0180f10c0570000d00c0c03d501f40570001b5d43200c0c0a40570001b034060300f0680570001b0c8030300f3080570001b03453030140380570001b2bc0d00c2f03c0570003406c0d22c0c03c0e70001b0343100c1410c05700032034030301a1f40570001b0340603c0e00025700034034060300f038007
  | 7, 6, 11 => 0x1b00c97030c50380570000da2c060300f0380570001b0c80d00c0f32c0570001b0368a0300f0380570008603406030140380570001b034030440f06805700114034060300e1840570001b034220300f0380570001b2900c03c0e1180570001b00c97030140380570001b0340c03c0ea2405700114034310180c03c0570001b0358e0300f0385d70003406c7b1e80c03c0e70001b035640700e0142570001b2bc0d00c0f014257
  | 7, 6, 12 => 0x1b0c403030141180570003406c0d5900c0700e70003406caf034030300f70000d00c0f28c431f40570001b03403a340f0380570001b0c80d2900c03c05700000034060500e10c0560001b03403030610143970001b0c51300c0c03c057001a9034060300f0380570001b03403030980380570001b03414038431800570001b034030300ea3005700114034330180c03c0570001b00c0c5000e1187170001b1040c03c0e118057
  | 7, 6, 13 => 0xc9034030500e0142570001b0340c03c730380570001b034032d40f0142570001b034034f80e0142570001b03403030140149c70000d019d103014038057001dd064030300f0380570001b034e51140c03c0570001b034030302c1840570000d0180c4c4140380570001b034030300fa380570001b0c80d00c0c5007170001b0c8060300f1180570001b0c80d1040c03c0570001b124030300e1840570001b1243100c0c03c057
  | 7, 6, 14 => 0x1b034032280e0142570003406c32034030bc0f70000d09c03030290380570000d1140c03c0e1f4057000cf0c81900c0c03c0570000006c0d00c0c2740560001b2180327c0f0382070001b03403030c50380570001b0c8030440f1180570003406c0303c0e1182570001b0340c03c60014397000b8034030300f1f40570000d00c0c0500ea480570001b036910300f0380570001b034060300f39c0570029006c0d00c0ca3c0e7
  | 7, 6, 15 => 0x1cc03403030140380570003406c0318c0f0384670001b034030440f39c057000000180c0500e1180560001b0340c03c2c1800570001b00c0c03c0ea4c0570000d59806030140380570001b0342b00c0f10c0570001b00c3b03c0e118057000b80d01b0340303c2570001b1240c03c0e1800570000d019110300f0380570001b03014038601180570000d0180c0510c0380570001b0340327c140380570001b0340f0384c3a0057
  | 7, 7, 0 => 0xd0180c03c0ea580570001b03564030be0700570001b034030301428c0570001b0c80d030141800570001b034030300fa540570001b034030300fa500570001b0c80d00c8203c057000343240d00c0c0500e70001b03403288140380570001b0348300c0c0680570003406c0d00c0c2d40f70003406c0d00c0c4f80e70003406c320340303c2570000d0187a030140380570000d1140c03c14038057000030300f28c461f4057
  | 7, 7, 1 => 0xcf00c0c03c0e4240570001b0369b00c0c03c0570001b034541bc0f0380570029a034030301403805700000034270301c0380560000d00c0e1847d0142570001b00c0c03c0ea642070001b00cbd03c290380570001b034030300fa600570000d0c40303c7d0142570003406c0d00c0c2280e70023f0e80d00c0c03c0570001b0369714c0c03c057000000c80d0180c0500560001b03403288c50380570001b0c80d00c3b03c057
  | 7, 7, 2 => 0x1b00c0f03846a700570001b0340f038e30142570001b034031bc5a0380570000d00c0c03cde1f40570001b0342400c0e1840570001b034030313f0380570001b034240c40303c0570003406c0d00e0f03c0e70001b0ac030300f1180570001b034031a48a0380570000d00c0f1dc720380570001b0350800c0c03c0570001b034060300f3b00570001b00c0a03c140380570001b0340340c0f0380570001b0340618c0f038057
  | 7, 7, 3 => 0xd5e0a40300f1f40570001b0340c8d40e1800570000d0b4030300f0380570000d00c9203c0e10c0570001b00c0c03c0ea740570008e0d01b0340303c0e70001b034031c80e1840570001b034240cc0303c05700034034030300e1847d70007606c0d00c0c0680570000d03c0e1807d0142570001b0343100c0f1c8057000340343100c0c03c7d70000006c0d00c0c16c0560001b00c0c3080e0147170001b0340303c0e014e17
  | 7, 7, 4 => 0x1b034030300f03aa170000d064030300f0382670001b0342403c0e1800570000d0b40327c0f0380570003406c0d00cbd03c0e70001b034063bc0f038057001cc0d00d0180c03c0e70000d62c06030140380570001b0340303c0e0163870001b00c0c03c0ea800570001b034061a40f0380570000d5e40c03c0e1f40570001b0340c03c0ea7c0570001b034030329e0380570001b03403031d803c0570000d0180c0500e014007
  | 7, 7, 5 => 0xd00c0f0387d014c470001b00c0c03c0ea8c057000340340c03c0e1807d70001b034060440e1840570001b034410306b038057002a2034030300f0380570001b59003030c20380570001b0369700c0c03c0570001b0355d0310c0380570001900c1103c0e0140070000d00c110500e0140070001b034310181103c0570001b0348300c0c03c0570003406c0d0300f038e370001b034030313f28c0570001b1ec7a03014038057
  | 7, 7, 6 => 0xd09003018140380570001b034030300f016a570018000c1103c0e1f40570001b034080180f0380570001b0340303c7910c057000000342b00c0c0500560001b034330181103c0570001b036a40300f038057001c80340c03c0e38c0570001b034f30180c03c0570001b034031bc0e1840570000d00c0c03c160380570000d0180c03c0e015d270001b034030325e0380570001b0343100c6f03c0570001b0340f1c80e180057
  | 7, 7, 7 => 0x3406c0d00c1403843700076034060300f0380070001b00c0c500c20387170001b034030301a2740570001b0340f03843130057034030300f1100e0140080001b034030bc0f014397002a606c0d00c0c03c0e70000d00d100300f0380570000d00c0c1ac0e1f4057001140340603c0e0142570001b2bc0d00c0c0500570001b0343100c0c16c057000032480c03c0e1180570001b78c0d00c0c03c0570001b03406030be03c057
  | 7, 7, 8 => 0x2a906c0d00c0f0380570001b0340303088518057002a806c0d00c0c03c0e70001b0340c220611800570001b00dba03c0e1180570001b034030300f6d40570001b03403030520380570000d31c0c03c0e1f40570001b0340303c050e425700032034032480c03c0570001b036a70300f0380570001b03403044be03c0570001b034030300f016667001b1034060300f0380570001b0346f03c0e1800570001b00c0a0300f038057
  | 7, 7, 9 => 0xd0180f038431f40570001b0340c03cf80380570000d00c0c03c0eaac05700076034030440f0380070017500c0c0a40e1f4057000344500d0180c03c0e70001b0340303c2c0142570001b0343100c9103c0570001b0c80d00c2f050057000030300f3080e1f40570001b0348100c0f10c0570001b036aa00c0c03c0570001b1240303c0e0142570001b034030300f2c00570001b034060300f3dc0570001b00c1403846014257
  | 7, 7, 10 => 0x1b0c88600c1103c0570001b0c8031e00c03c0570000d0180f0500e10c0570003406c0d00c0c03c3970001b0c80d00c140142570001b0340c4f8730380570001b034540305a0380570000d0c42b00c0c0500570001b00c630500e118057000c9034030300e0f8057001ec06c0d00c0f0380570001b3c003030290380570001b2d80d00c0c1840570001b036ac0300f0380570001b00c0c03c791180570001b034032440e184057
  | 7, 7, 11 => 0x1b0349103c0e1800570003406c0d00c0c03c2c70001b0340303c8810c0570000d2900c03c0e9400570001b034fc00c0c03c0570001b034030300fabc0570000d00c0f038cb1f40570003406c4900c0c03c0e70003406c03030140384670001b034030300f9bc0570001b034030300eabaad70001b0300f0384c1180570000006c0d0301a1800560000d00c0c03d150380570001b03403030b50500570001b034030440f3dc057
  | 7, 7, 12 => 0x197034030300f1f40570001b034030300f2740570000d00c0c5000e1f4717000060300f038461f40570000d1040c03c0e1f40570003406c32034030301470001b0340303c0e014ad70001b204030300f1180570000d2900c03c0e1f40570001b034030300fac40570001b0c80d0300f1300570001b0340303c0e2e4257000b80d01b034030301470001b034030324d1840570001b2d80d0300f1800570001b034030300eac0057
  | 7, 7, 13 => 0x1b03406030c5038057001cc7b40d00c0c03c0e70001b034030300fad00570000d00c0c6600e1f40570001b2596600c0f0380570000d0c403030141f40570001900c0c03c0eacc057000060300f0500e1180570001b00c112d40f0a40570001b0365100c0c1840570001b0340393c0f0380570001b034540300e1840570007b03406030140380570001b034030300fac80570001b218060300f0382070001b034311500c03c057
  | 7, 7, 14 => 0x1b034032f4140380570001b0c8031e81103c057001f106c0d00c0f03805700032034060300f0500570001b0341103c730380570001b00c0c03c881180570001b218030440f038207000000340c0500e1300560000d2900c03ca31f40570001b0343100c0c1680570001b00c0c03c0eadeb67000030440f038461f40570001b03403ad40c03c0570001b0340303c0e10c26700032034060300f1f40570008e06c0d00c14038057
  | 7, 7, 15 => 0x1b0343100c3b0500570001b0340c0500e38c0570000d0180c5001403805700032034030440f1f4057000340340303c0e1f42570001b03403ae40f0380570001b03403044c50380570000d09c0c03c1c0380570001b0340c03c0eae0057
  | 8, 0, 0 => 0x1b034030300f039e901600006c0d794030300e1840580000006c0d00c0c03946015c000001b0340c038611800570000006c0d0c40c03c60015c000001b034030300f0387470001b034030300fae80e01600006cb60341900c0c03c05800114034030300f0387d0160000001b0343100c0c1840570001b034030300f039ce01600006c0d00c0c03c440380580001b034037780c0500e01600006c0d00c0c4fc0f0380580001b034030300f03a00016000034030300f0700e1f4058
  | 8, 0, 1 => 0x1b034030300fa3c0e01600006c0d00c0c03c0e7180580001b034030300f4c40e0160004d01b034060300f0380580003406c0d00c0c0500e01600006c0daec030300f0380580001b2180d00c9f03c0e01600006c0d00c0c03c520380580000d00c0c03c0e1f4051c60000001b0c80d00c0c0680570001b00c0c03c0e119c401600006d7503403030290380580001b034030300f3080e016000034030300f038601f40580001b034030300f038e301600006c0d00c920300f038058
  | 8, 0, 2 => 0x2e01b034030300f015c0006c0d00c1103c0e1180580001b0341900c0c0386101600006c0d0643100c0c03c0580001baf40d00c0c03c0e01600006c0d00c0c03aae1840580001b03403af00c03c0e016000a401b034030300f0380580001b034030300f4300e0160004500d00c060300f0380580001b034030300f03a9901600006c0d0180c03c0e1180580000d590030300f0387d0160001d81b0340303c0e0142580001b0340303c29038050960008fc1b0c80d00c0c03c058
  | 8, 0, 3 => 0x6c0d0c40303c05095c0006c0d00c1103c140380580001b034030300f0380509a00006c0d00c0c03c670380580001b034190300f0386001600006c0d00c1103c0e1f40580001b034030300f0380549e0003241b034030300e1840580001b034060300f0500e01600006c0d00c0c03c0eaf8058000c906c0d0c4030300f0160000001b034450300f038057000341d81b034030300f03a00033c0d064030300f0380580001b034060300f0387d0160000d01b034030300f0a40e8
  | 8, 0, 4 => 0x1b0340397c0c03c0e01600006c0d3a80c03c0e0145d80001b034030300f03ac00160000003406c0d00c0c0386170000006c0d03c0e18005095c000003406c0d0c4030300f70001b0343100c0c03c610160000001b034030300f3780570001b0358b00c0c03c0e0160005e80d00c0c03c0e1f40580001b00c630300f0384601600006c320e80d00c0c03c0580001b03403afc0c03c0e01600006c0d00c0c03c0eadc0580000006c0d00c0e18405095c003241b0340c03c0e180058
  | 8, 0, 5 => 0x6c0d31c0c03c0e015c0006c0d3a8030300e1840580001b034313a8030300f01600006c32034030300f068058000cf06c0d00c0f038430160000001b034030306b0380570001b034030300f03a5a01600006c0d00c060440f0380580001b5640d00c0c0386101600080c1b034030300f0380580001b034030300f039460160000001b0340303c0e014c470008e06c0d00c0c03c0e0160000003406c0d0300f0386070001b0340c03c0e1846001600006c0d00c0ca180f038058
  | 8, 0, 6 => 0xcf06c030300f0384601600006ec1034030300f0380580001b7d4030300f0384601600006c0d3a80c03c0e1800580001b2180d00c1103c0e01600006c0d00c0c8040f0380580001b034031e00c03c0e01600006c0d0640303c0e0142580000006c0d0180f03843015c000001b5d403030290380570000006c030300f3080e015c0006cf003403030140380580007606c0d00c0c0500e01600006c0d00c0c050290380580001b2180d0180c03c0e0160000d01b7b40d00c0c03c0e8
  | 8, 0, 7 => 0x6c0d1040c03c0e015c0006c0d598060300f0380580001b5d40d00c0c0386101600006d750343100c0c03c0580001b034060300f4300e0160000001b034a40300f038057000cf06c32034030300f0160000d01b0341900c0c03c0e80001b036c300c0c03c0e01600006c0d00c0c03c0e016c28002150d01b034030300f03a00006c0d00c0c03c0ea480580000006c0d00c0f038cb015c003241b0340303c0e0142580001b034067440c03c0e0160007741b034030300f038058
  | 8, 0, 8 => 0x1b0c80d00cf20300f01600006d750340c03c0e1800580001b034031500c03c0e016000000cf064030300f0380570029a06c0d00c0c03c0e01600006c0d00c7a0440f0380580000006c030440f03846015c000001b0c80d0180c03c0570000006c0d0c40303014015c000d0c906c0d00c0c03c0e80001b034030300e1840508200006c0d0c4030300f0142080001b034061e80c03c0e0160007301b034030300f0380580000006c0d00c0c5000e1c5c000001b0180c03c0e118057
  | 8, 0, 9 => 0x1b034030300fb180e01600006c0d00c0c03c0eb140580001b0c80d00dde0300f0160000d01b034030300f0386180001b03403b100c03c0e01600006c0d0180c03c0e01400800000034030300f28c7d015c000000003406030140380560000006c0d00c3b03c0e015c0006c037780c03c0e1180580000006c0d0301403860015c000d01b0361400c0c03c0e80000006c32034030440f015c000003406c0d00c0f0382570001b0340303c0e1840509600006c0d0300f03860014208
  | 8, 0, 10 => 0x3406c030300f0384601600006c0d00c0c03c6b0380580001b034030300fb240e01600006cd2034030300f0380580001b2bc7b034030300f01600006c0d3a80303c0e0142580001b034030300f0380587200006c0d090030180f0380580000006c0d0ac030300f015c0006e770c80d00c0c03c0580000d00c0c03c0e1f5bc01600006c0d090030300f0380580001b036c80c4030300f0160000d01b0340303c0e10c0580001b034030440f0380500200006c0d00c0c03c0eb1c058
  | 8, 0, 11 => 0xc906c0d00c0c0500e0160004d01b034030300e1840580001b0340325c0c03c0e01600006c0d00c0c03c0e7e00580001b5d4030300f0a40e0160004d01b0343100c0c03c0580003406c32034030300f01600006c0d0c42b00c0c03c058002ca06c0d00c0c03c0e01600006c0d00c0c038617bc0580001b0c80d00c0c03cf70160002e03406c0d00c0c03c0580001b0360900c0c03c0e01600006c0d06403030140380580003406c0d3a8030300f03a00006c0d00c0c03c0e016598
  | 8, 0, 12 => 0x1b8b00d00c0c03c0e01600006c0db38030300f0380580001b1ec0d0180c03c0e0160000001b00c780300f0380570000006c0d00c1403805095c004d01b0340c03c0e1800580001b03403b340c03c0e01600006c0d00c0c038611180580001b0343100c0c03c4601600006c0d00c0f038050802580001b5d40d00c0f0380509600006c0d5b8030300f0380580001b00c0c03c2903805082000b301b034030300f03805800000034032480c03c0e015c0006c0d00c0cb2c0f038058
  | 8, 0, 13 => 0xd01b0340303014039c0006c0d00c0c0500e1840580001b0343100c0c03c1401600006c7b034030440f038058000cf034030300f0387d0160000001b0340c03c0e1300570001b0340c03c0e180460160009801b034030300f0380580003406c0d00c0c03c0e08200006c0d00c0c4f80e0145d80001b034030300e1847d01600006c0d0c4030300f1f40580001b034030300f03ab301600006c0d00c0c5000f0387180003406d75034030300f03a0000001b034030300f1e4057
  | 8, 0, 14 => 0x1b034030440f038051760000001b034030300f220057002d006c0d00c0c03c0e01600006c0d0180c03c1c03805800000034030440f0387d015c00b3c1b034030300f03805800000034060300f0500e015c0006c0d00cd10300f0380580001b034060300f0380517600006c0d00c115000f0380580001b0340c03c14038600160000000d0180c03c0e1f40570000006c0d204030300f015c0006c0d0300f038601f405806c0d00c060300f0a40e01640006c0d0180c5000f038058
  | 8, 0, 15 => 0x1b034030180c0386101600006c0d090060300f0380580001b0343100c060300f0160000001b034030300f0382670001b1ec0d1e80c03c0e0160001d81b0340303c0e10c0580001b0340c8600f03860016000034037780c03c0e1f40580001b034030440f0700e01600006c0d00c0f0a40e10c0580001b034ea00c0c3140e0160004501b034060300f0380580001b00c0c5ac0f0384601600006c0d00ca90300f0380580001b034ea00c0c0500e01600006c0d00c3b03014038058
  | 8, 1, 0 => 0x1b0c80d00c0c03c290160000001b034ea0300f0385d70001b0340303c0e1180509600006c86034030300e1840580001b5d40d00c0c0500e01600006c860343100c0c03c0580001b0340303014038054c200006c0d0180c03c0e1800580007606c030300f0384601600006c030300f0a40e1180580001b3480d0180c03c0e01600006c0d8c4030300f0380580001b034030300f038052e600006c0d0cc030180c03c0580001b034036380c03c0e0160004501b034030440f038058
  | 8, 1, 1 => 0x1b034030300f039e701600006c0d00c0c03c0e7100580001b0340c03c0e180e301600006c0d00c6303c0e1180580000006c0d00c0e18443015c000001b034530300f0380570000006c0d0c40303c43015c0006c0d00c1103c0e1800580000006c0d00c0c0383e015c000d13406c0d00c0c03c0e80007606c32034030300f01600006c1900c0c03c0e0142080001b03403030140380508200006c0d0180c03c0e0147180001b03403b440c03c0e01600006c0d1e80c03c0e0145d8
  | 8, 1, 2 => 0x6c0d00c0c03c29038050024001401b034030300f0380580000006c0d03c0e10c60015c0006c0d00c0f0500e0142580001b0364600c0c03c0e01600006c0d590060300f0380580000006c0325c0c03c0e015c0006c0d00dd10300e1840580003406c0d00c0c03c0e11a00006c0d0c4037440c03c0580001b2180d0300f038600160008801b034030300f0380580001b034030300f03ad201600006c0d00c1103c0e0147180001b0340303c0e1f4050960000d00d00c0c03c0e1f4058
  | 8, 1, 3 => 0x1b034035000f1c80e0160000001b0c80d00c0c1840570000006c0d00c0c03c05271c000d01b034030300f0500e80001b035d10300f0386001600006c0d00c7a0300e1840580001b0343100c7a0300f0160007541b034030300f0380580000006c030300e18446015c0006c0d598030300e1840580001b034030316c03c0e01600006c0d590030440f0380580000006c3100c0c03c46015c0006c0d5983100c0c03c0580003406c0d00c0c03c0e1f6000b4c1b034030300f038058
  | 8, 1, 4 => 0x1b00c0c03c0e119f401600006c0d00c0c038610140080001b0343100c0c03c0500200006d7a034060300f0380580001b034063440c03c0e01600006c0d00c0c03c0e4dc0580000006c0d00c0c03ca3015c000001b0c80d0300f1800570001b00dde1e00c03c0e01600006c0d00c0c03c0e94c0580000d00c0c03c0e1f40574a00006c0d1e80c03c0e1800580001b034030300f1cc0e0160000001b0300f038601180570001b035660300f0386001600006d38034030300f038058
  | 8, 1, 5 => 0x13406c0d00c0c0500e0160003241b0340303c0e10c0580026b06c0d00c0c03c0e01600006c0d0300f038600140080001b034a90180c03c0e01600006c0dafc0c03c0e1800580001b034030300f03a3e01600033c1b034030300f0382680001b034030300f039bc01600006c0d00c0c0a40e0147180001b1ec0d00c9103c0e01600006c0d00c630300f0380580001b0341900c0f0384301600006c0d00c0603c0e0142580001bb500d00c0c03c0e01600006c0d0c4030300f0149c8
  | 8, 1, 6 => 0x1b4e832034030300f0160000d01b2180d00c0c03c0e8000c906c030300f0384601600006c320341900c0c03c0580013406c0d00dde03c0e01600006c0d00c0c03dc10380580001b0344900c0c03c0e01600006c1900c0c03c0e1180580001b03403030140384601600006c0d00c0c038615180580000006c7b1e80c03c0e015c0006c0d3e4030300f0380580001b0356400c0c0a40e01600006c860340303c0e0142580003406c0d00c060300f03a0000000d0180c03c0e014007
  | 8, 1, 7 => 0x6c0303c0e11805095c001d80d00c0c03c0e1f40580001b0340c03c0e96860016000034030300f0a40e1f40580001b034030300fb540e01600006c0d00c0c03c0e016638000c906c0d1140c03c0e0160003241b0c80d00c0c03c058000000d01b0340303c0e10dc0006c0d00c0f0386110c0580001b034030300f03805ab600006c0d00c0c03c0e0f80580000006c0d5900c0700e015c0006c0d00c0c0500e1f40580000006caf034030300f015c0033c1b034530300f038058
  | 8, 1, 8 => 0x1b00c0c03c0e1844601600006caf0343100c0c03c058002900d01b034030300f03a000000c903403030140380570000006c0d00c0c2d40f015c0006c7b034030300e1840580000006c0d00c0c4f80e015c0006c7b0343100c0c03c0580000006c320340303c05095c000001b00c6303c0e1180570001b034030300f1dc0e0160000d01b034030300fa3c0e80001b034030300f039090160000001b0c80d00c2f03c0570003406c0d00dd10300f03a00006c0d00c7a03c0e014258
  | 8, 1, 9 => 0x1b1ec0d0300f038600160000003406c32034030300f70001b034ea00c0f0384301600006c32034030300f184058000002e03406c0d00c0c03dc00034030314003c770380580001b034030313f0387d0160004d01b258030300f0380580001b0340c03c1c038051760000001b034030308a0380570001b0342700c0c03c0e0160000d01b034031e80c03c0e80001b035f500c0c03c0e0160000003406c030300f0384670001b03403b580c03c0e0160000d01b0356600c0c03c0e8
  | 8, 1, 10 => 0x1b0340c5000f0386001600006c0d00c0c038610145d80001b034030180c0500e01600006c0d0c4a600c0c03c0580001b0343100c0c03c0517600006c030300f03846558058000002381b0340303c0e015c000000d00c0c038611f40570001ba0c0d00c0c03c0e0160000000d0c4030300f1f40570000d290030300f0387d01600006c0d00c0f038050002580001b03403031400386101600006c0d00c0c050440380580001b0343100c0c5000f01600006c0d00ed70300f038058
  | 8, 1, 11 => 0x1b0340303c0e10c0508200006c0da2c030300f0380580001b2180d00c0c0500e01600006ed8034030300f0380580011406c0d00c0c0386101600006d750340303c0e10c0580011406c0d0c4030300f01600006c32034ea00c0c03c0580001b0340c03c0e1800517600006c0d1b0030300f038058000000340c03c0e1807d015c0006c0d00c0c0700e1840580001b0343100c0c03c1c01600006cea00c0c03c0e1180580000006c0d0300f038e3015c000d01b034030300f038008
  | 8, 1, 12 => 0x1b0343100c0c03c6001600006ed9034030300f0380580001b5d4030300f038460160004d01b0340303067038058000004500d0180c03c0e015c0006c0d00dd1030140380580001b0352400c0c03c0e0160004501b0340c03c0e1800580008e0d01b034030300f03a00006c0d7343100c0c03c0580001b03403031310500e0160000001b034030500e10c0570003406c0d00e5f0300f03a0006a41b034030300f0380580001b0340c03c1c0386001600006c0d00c0c03c0e85c058
  | 8, 1, 13 => 0xd064030300f0387d01600006c32034030300f0142080000006c0d00c0c03c2c015c0006c0d00c0c038610147180001b034031e80c0500e01600006c0d0c4030300f0147180001b5d432034030300f0160000001b124030300f0380570000006c030301403846015c0006c0d59803030140380580001b035640300f0700e01600006c0d00d110300f0380580001b03403030144300e0160000001b034030300f0143970001b034030300e1846001600006c030300f03846014208
  | 8, 1, 14 => 0xd5902700c0c03c0e0160004d01b034030300f0387480003406c7b034030300f03a0003240d00c0c03c140380580001b034030313e03c0e01601b0341900c0c03c1c0380590001b0356400c0c0386101600006c0d0300f038600147180001b035640c4030300f0160003240d00c0c03c0e1f40580001b0340c03c0e1800596600006e79034030300f038058000860342d00c0c03c0e0160000001b0c80d00c0c0500570001b034030300f03a9601600006c7b0340303c0e014258
  | 8, 1, 15 => 0x76034030300f038050020000001b0342400c0f0380570003406c0d00c0c5000f03a00033c1b034060300f038058001cc0d01b034030300f03a00006c0d00c0f03805174258002da06c0d00c0c03c0e01600006c0d62c03030140380580001b035640300f038600160000000d00c0f0387d0142570001b0340303014038050020007201b034030300f0380580001b0343100c0c03c2c01600006c0d00c0c03c8a0380580001b034035000f0380509600033c1b034030308a038058
  | 8, 2, 0 => 0x1b106c0d00c0c03c0e0160001d81b034030300f0380080001b0340303c0e10c4601600006d7a034030300e1840580001b5e80d0c4030300f01600006c030300f03846016b680011406c0d00c0f0380509600006c0d00c0c03edc0380580003406c0d00c0c03c0e17600006c0d00c450300f038058000cf06c0d00c1103c0e01600000034034030300f0387d70001b036db00c0c03c0e016000034030300f038611f40580001b0340303c1c0380509600006c0d00c0c03c0e015d28
  | 8, 2, 1 => 0x1bb7c0d00c0c03c0e01600006c0d00c0f038600142580001b218030300f038050820004d01b0c80d00c0c03c0580000d3a8030300f0387d01600006c0d00c0f0500e10c0580001b034067780c03c0e01600006d7a0340c03c0e1800580001b036de00c0c03c0e01600006c0d00c0f038431f4058000344501b034030300f03a0004d01b00c0c03c0e1180580000006c0d00c0c22061015c0006c0d00c0c03c0e016dd80000006c0d0181103c0e015c000d01b034030300f0700e8
  | 8, 2, 2 => 0x1b0c80d00c0c03c7d01601b034031e80c03c140380590001b00c0c03c140384601600003403b840c03c0e1f40580001b1ec0d00c0c0500e0160000d01b034030300f0386080001b00c0c03c0e1187d01600006c0d00c0c03d910380580001b0c80d00c0c03c4601600006c0d00c0c03c0e7900580000006cb6034030300f015c0006c0d00c0f038050947180001b03403030be03c1c01600006c0d00c0c5ac0f0380580001b03403b800c03c0e0160000000006c0d00c0c068056
  | 8, 2, 3 => 0x3406c0d590030300f03a0000d01b034060300f0380580001b034030300f0399a016000034030300f0387d0142080000006c0d1500c03c0e015c0006c0d00cc70300f0380580001b3c00d00c0c03c0e01600006c0d00c0c500140380580001b0340c5000f1cc0e0160005d40d00c0c03c0e1f40580001b00c7a0300f0380508200006c0d00c0c03c0e016e280001b0c80d00c0c03c140160007141b00c0c03c0e1180580001b0356400c0f038050960000d01b034030300f038718
  | 8, 2, 4 => 0xd064030300f038050020009803406c0d00c0c03c0e80000006c3a034030300f015c000000d00c0c03c770380570001b0342d00c0c03c0e01600006c0d00c0c0501c0380580000006c0d00c3b0500e015c1b034030300f0700e0142090003406c0d00c1103c0e0160000001b034030305a0380570001b03403030140380517600006c0d00ee30300f0380580001b034030180f038430160002383406c0d00c0f0380580000003403030140387d015c1b034030300f038050805d9
  | 8, 2, 5 => 0x1bb940d00c0c03c0e0160000d01b5e80d00c0c03c0e80001b0c80d00c060300f0160000000d00c0c4fc0e1f4057000000342700c0c03c0e015c000001b0343300c0c03c0570000006c0d0900603c0e015c006000d00c0c03c0e1f40580013406c0d31c0c03c0e01600006c030180c03c0e1180580001b034031040c03c0e016000034ea00c920300f0380580001bb900d00c0c03c0e0160004501b03403030140380580001b2180d00c0f0384301600006c0d290030300f038058
  | 8, 2, 6 => 0x1b0340c03c0e181370160000001b0340303c0e0002570001b034030300f0396f01600006c0d00c0c03c0e7d00580001b0340303014038051c600006c322180d00c0c03c0580001b034031e80f0384301600006c0d00c0cb980f0380580000006c0303c0e10c46015c000000d00c060301403805706c0d00c0c03c0e014201c640006c0d00c0c0500e1800580001b034030300f2206101600006d380340c03c0e1800580001b218030300f0384601600006c0d794030300f038058
  | 8, 2, 7 => 0x21506c0d00c0c03c0e016000034030300f038461f40580001b034030300f1e40508200006c031e80c03c0e1180580001b034a40300f0387d01600006c0d00c0c2d40f0a40580001b598030300f0384601600006c0d00c0c03c0e016e880001b0356400c0c0500e01600006c32034037440c03c05800134034030300f0387d01600006ee7034030300f0380580001b00dd10300f038460160000001b0c80d00c0f10c0570001b7b40d00c0c03c0e0160000001b034030300f068057
  | 8, 2, 8 => 0x1b00c0c03c0eadc46016000034030300f0500e1f40580007606c0d0180c03c0e01600006c0d0180c03c290380580011406c0d00c0c1480e01600006c0d9583100c0c03c0580001b034030300e18405ab6000ba41b034030300f0380580000006c0d00c0c03ce7015c00034030300f0387d9400580001b0c80d00c7a0300f0160000001b0c8030300f1180570001b0c80d598030300f01600006c86034030300f0382080001b0340303c0e10c0500200006c0d00c0c03c0eab8058
  | 8, 2, 9 => 0x6c0d00c6303c0e015c0033c1b0343100c0c03c0580001b0343100c0c03ce701600006c0dba8030300f0380580001b2180d00c0c1ac0e01600006c32034030300f0140080001b0361400c0c03c0e01600006c0d00c3b03c140380580001b5e80d00c0c0500e0160008981b0343100c0c03c0580001b034030300f038051d20001d81b034030440f0380580001b034030440f0a40e01600006c030300f038460140080001b034030300f1680e01600006e0a034030300f038058
  | 8, 2, 10 => 0x6c0d00c1103861015c0006c0d00c0c03c0e0002080000006c0d0c4030440f015c0006c0d258030300f0380580001b87c0d00c0c03c0e0160000001b034330180c03c0570001b3a80325c0c03c0e01600033c1b0340c03c0e1800580000006c0d0180c03861015c000000d00c0c0500e0140070000d00c0c4fc0f0387d0160000001b034310180c03c0570001b034030300f0384c016000034030300f03a001f4058000cf06c0d00c0c0386101600006c0d00c0f03805080fa8
  | 8, 2, 11 => 0x1d80d00c0c03c0e001c000001b0341103c0e1800570001b034037780c03861016000034030300f0387d7a40580001b0343100dde0300f0160001d81b124030300f0380580001b034030300f03805bae00006c0d00c3b0300f0380580001b2180d1040c03c0e0160000001b03403030be03c0570000d00c060300f0500e01600006d59034030300f0380580001b1ec0d00c0f038430160004041b034030300f0380580001b034030300f03956016000034030180c03c0e1f4058
  | 8, 2, 12 => 0x1b2bc32034030300f016000034037440c03c0e1f40580001b7cc32034030300f01600006c0d0300f0386085c0580001b1ec32034030300f0160008ac1b034030300f0380580001b03403b840c03c0e01600006c0d00c0f038430145d80001b035de0300f038600160000000d00c0f038431f40570001b034ea00ca203c0e01600006c7b00c0c03c0e1180580000006c0d00c0c03cf7015c0006c0d00d4003c0e10c05800086034030300f0387d016000bb01b034030300f038058
  | 8, 2, 13 => 0x3406c0d00c0c0386101600006c030300f038460145d80000006c0d0300f1cc0e015c0006c0d00c0c03c0e014a880003406c0d0c4030300f01600006c32034030314003c0580000006c8600c0c03c0e081c00034031e80c03c0e1f40580011406c0d00c0f0384301600006c0d574030300f0380580000000c0c03c0e1187d015c000356600c0c03c0e1f40580001b034190180c03c0e01600006c0d00c0c03c0e0153080001b00c0c5000f0384601600006c0d00c0f0700e10c058
  | 8, 2, 14 => 0x11406c030300f038460160000001b0340603c0e0142570001b0c80d00c0c03c1c01600006c0d00c0c03c0e014ab80003406c0d0300f038600160003241b034030440f0380580001b03403bb40c03c0e01600006c030300f0700e1180580001b0c80d00c0c03c0517600006c0d00c530300f038058000cf06c0d00c0f0380509600006c0d064030440f038058000000c80d00c0c03c7d015c000001b03403030c5038057000c906c0d0180c03c0e01600006c0d3a8030300f0385d8
  | 8, 2, 15 => 0xd01b034060300f039c0006c0d0180c03c0e1840580000006c0d00c0c4fc0e015c00034030300f0500e014008000cf06c0d00c6903c0e01600006c0d00ef00300f0380580001b0340303c0e10c051c60004501b0c80d00c0c03c0580001b6000d00c0c03c0e016000034030300f0387d0140080001bbbc0d00c0c03c0e01600006c0d00c0f038431800580000006c030440f0a40e015c0006c0d00c0c03c0e016ee80003433c1b034030300f03a0001d81b034031bc0f038058
  | 8, 3, 0 => 0x6c9600c0c03c0e015c0006c0d00c0c03c0e016b680001b0c80d00c0c03c6001600006c030300f03846014718001b106c0d00c0c0386101600006c0d5900303c0e10c058000000d01b034030440f039c0006c0d00c0c03c0e3b40580001b00c0c03c0e1804601600006c0d00c1103c0e184058000000342d00c0c03c0e015c0006c0d0180c03c0e130058000002383406c0d00c0f039c0006c0d00c0c03cde0145d80001b0358700c0c03c0e0160007201b0340c03c0e180058
  | 8, 3, 1 => 0x1b0356400c0c5000e016000034030180c03c0e0140080001b0c80d590030300f01600006c0d3a8030440f0380580001b03403b800c03861016000bc41b034030300f0380580001b00c0c5000f3080e0160000001b03403030520380570007606c0d1500c03c0e01600006d6400c0c03c0e1180580001b03403030140383e01600006c0d3a8060300f0380580001b0340303140038051c600006c0d00c0c03c0e7bc0580001b0c80d00c0c03c051c60000d01b034037780c03c0e8
  | 8, 3, 2 => 0x1b0340303029038610160000000d2900c03c0e1f40570001b0343100c0c03c2901600006d75034060300f0380580001b03403bcc0c03c0e01600033c1b064030300f038058000cf06c0d00c0c0500e0160001ec0d00c0c03c0e1f40580001b034030300f03a5001600006c7b00c7a0300f0380580001b034030301c038051c600006ef2034030300f0380580003406c0d00c0f0380509600006c0d00c0c038617900580001b0c80d00c0c03c050e60001d81b034030305a038058
  | 8, 3, 3 => 0x2f406c0d00c0c03c0e01600006d75034032f40f0380580001b5d40d00c1103c0e01600006c0d00c0c03ca31f40580000d00c0c5000f0387d01600006d7a00c0c03c0e1180580000006c0d0180c0500e015c0006c0d0180c03c0e014a88001c506c0d00c0c03c0e01600006c0d574060300f0380580001b034030300f3140e01600006c0d0180c03c0e0142080001b0348100c7a0300f0160001d81b034030300e1840580001b0356400c0c0700e0160001d81b0343100c0c03c058
  | 8, 3, 4 => 0x4d01b0356600c0f0380580001b034030300f03805bd600006c0d00c0c8600f0380580000d00c0c03c0e1f4051760000001b064030440f0380570000006c0d00c110500e015c000001b03403030670380570007606c0d0300f0386001600006d7a0c80d00c0c03c0580001b0340c03c290386001600006c0d00c1103c0e014208
  | 9, 0, 0 => 0x6c0d00c0c03c0e1800584501b034030300f03805806c0d00c0c03c1c03805806c0d00c0c03c0e0145d80000d00c0c03c0e1f405706c0d00c0c5000f03805806c7b034030300f03805806c0d00c0c03c0e0140080001b0c80d00c0c03c05706c0d00c7a0300f0380580001b00c0c03c0e11805706c0d598030300f03805806c0d00dd10300f0380580001b0340303c0e10c05706c86034030300f03805806c0d00c060300f038058
  | 9, 0, 1 => 0x1b0340303c0e0142573241b034030300f03805806c0d064030300f0380580001b0340c03c0e1800570001b034030300e1840570001b0343100c0c03c0571d81b034030300f03805806c0d00c0c03c290380580d01b034030300f03805806c0d00dde0300f0380580001b034030440f0380570001b034060300f03805733c1b034030300f03805806d7a034030300f03805806c0d590030300f03805806c0d00c0c03c0e014718
  | 9, 0, 2 => 0x6c0d00c0c03c1403805806c0d00c0c03c0e1f405806c0d00c0c03c0e1180584d01b034030300f0380580001b034030301403805706c0d00c0c03c0e01420806d75034030300f03805806c0d3a8030300f0380580003406c0d00c0c03c0e706c0d00c0c03c0e184058
  | 10, 0, 0 => 0x1b034030300f038057
  | _, _, _ => 0
def stateW : Nat → Nat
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
  | 0, 0 => 0xf3f0c30000000000000000ff003ffc000fffffffffffff0000000000000000c0c3023100c330c3c2800000ff03ffc0ff003ffcff0000000000000000f3c000000000000000000000c330c3000fffff0000000000000000000
  | 0, 1 => 0x3838f0f3c33900f3fcf3f3ce0706cccb32b5cccb32cbcaafc000fffc0000ffffc000fff03fc00003fc3ef0fc3f02fcf00000f003020000f3f0c3f300000000000000f0ffc000fcf000000000000000c33cf30000000000000000fffc0000fcf
  | 0, 2 => 0xf0ffc000fcf038380000000000f3fcf3000000000000000000f3f0c3000038380000000000f3fcf3000fc706fffffff500000000000fc70600000000ffffc0000000000000000000f0fc0000fcf000000000000000f3fcf3000
  | 0, 3 => 0xe0706cccb32b5fcfff2cbfef0070000033034f0fff2c3fcf0000000000000fff3ffff00000000f003c30000003cf0f30fffff00000000ffffffff00000000f0f3023100f3f0c3f3cfc00000000000ffffc000000fc706fffc000000000000000
  | 0, 4 => 0x383800000000fff3ffff000ffffffffc00000000000000003fc00003fc3e0000000000003fc00003fc3efffc3ffefcf03ff80003fc3e000000000000000000000000ff000000000038380000000000f3c000000fc000fffc000000000000000
  | 0, 5 => 0x70000033034f0fc3202fcf00000f0030200000030c0f30fffff00000000ffffc00000000000f0c3c33100c33cf3f38e070600000000ffcb3fff0000383800000000f0fffcf3fcf00000f0f0000000f3c000f3cfc706ffff32b500000000000
  | 0, 6 => 0xff003ffcfc0fffffffffffff0f003fff03000000f003c30000f3fcf3f300000000000000fffffffffffe0706cccb32b5ffcb3fffcaafc706ffff32b5fffff2cbfffe0706ffcbfff5ffcb3fffffa0000000000000ffffc000fff
  | 0, 7 => 0xfffff0000000000000000000fc7c7ffffffffff0c030cfff03fc00003fc3ef0ffffc3fcf0383800000000ff003ffc00003ff80003fc3ef0fffff3fcffc70600000000fffff2cb000fc706ffff32b5000000000000000000000000ffffc000fcf
  | 0, 8 => 0xc0c3023100f3f0c3c2803fff0003ffff00003fff00000000f003c300ff003ffcf30000000000000000f3c000000fc03ffffc03c10f03c0fd03000000f0f3c33100f3c000f3c00000ff03ffc0ff000000ff0fffffffffffffff0c0f3cfff
  | 0, 9 => 0xfffc3ffcfcf0000000000000ff003ffc00000000f0f3023100f3c000f3cfffffffffffff00ffc003fff00000c0c3023100f3f0c3f2c00000f0030200ff003ffcf30fc000fffc0000ffffc00000000000f0f3023100f3f0c3c28
  | 0, 10 => 0xfc000fffc0000ffffc000fff03838f000000000f3fcf3f30fc70600000000ffffffff00000000ff03ffc0ff003ffc00000000ff000000ff003ffcff003838f003c30000f3fcf3f30fc000fffc000000f3c00000000000fffffffffffffffffff
  | 0, 11 => 0xfc7c7f0f3c339ff0c030cf3cfc706fffffff5ff003ffcff000000ff03ffc00000000000003ff80003fc3efffffffffcf00000f0f3c33100f3fcf3f3c03838f0f3c33900f3fcf3000fc7c7f00fc306000c3cf0f3303fc00003fc3eff003ffc000
  | 0, 12 => 0x38380003c03800f3fcf3f0ce070600000000cccb32cb000fffffffff32b500000000000038f90000cd4af0fc0d34fcf03fff0003fffff0fc3ffffcf00000ffffffff00003fffffffc7c70f0c3cc6ff0c030c0c3fffff00fc003f00ffc00300f
  | 0, 13 => 0x3fc00003fc3ef0fc3f02000000000000000000003cf0000038f90000000afffffffffff03838fff3fff9ff003ffcff003838f0f3c33900f3c000f3c000000003003000f3f0c3f0c03fc000000000f0fc3f02fcf00000ff033280ff003ffcff0
  | 0, 14 => 0xfffff0000000000f3fcf3000fffffffffffffffffffff000e0706cccb32b5ccfbf2cbcaafffff0003fc3e0000000000000000ff03ffc000003cf0f3003fc00003fc3e00f03c02f0c03838f0f3c3390000000000000000f0f3c33100003cf0f30
  | 0, 15 => 0xf0f3c33900f3f0c3f3cfc706ffff32b5ff0032c8ff000000ffffffff00000000fff0000000fc003fff003ffc00ffc000ffffffc0fffffffcfff00000ff000000ff000000ff0fc706ffff32b5cccb32cbcaa00000f0f00000f0ffc000fff
  | 1, 0 => 0xffff32b500f3f0c3ffffffffffffffffffffc000fff00000ff03ffc0000030c0f3000000f0f3023100f3fcf3f3c00000fff3fff1fff3ffffffc007000003fc34f0fc3f02fcfe0706ffcb32b5ffcb32cbffa007c00003fc3ef00c0300fcf
  | 1, 1 => 0xfff3fff100f3f0c3f3c03fc00003fc3efffffffffffe07060000000000000000000e0706cccb32b5cccb3efbcaa0000000000000ff003ffcff003838f0f0000000f3fcf3f3c03fc00003fc3ef0ffff02fcffc7c7cfcf3ef7ffcf33cfceb
  | 1, 2 => 0xfc000fffc0000ff000000ff0fc00000000000ffffc000fcfff8380f0fc339ff0c3cf30c300000ffffffff00f3f0c3fff00000f003c300ff003ffc000fffff00000000ff003ffc000000000003fc00f0fc3f00fcf00000f0000000ff003ffcf30
  | 1, 3 => 0x3fc00003fc3ef0fc0000fcffffff0f0c3cceff0c030c0c3fffff0f0cfdceff0c0f3c0c3e0706ffcbfff500000000000e0706cccb32b5cccb32cbcaafc006fffc02810f03c0c90300000000000000f0fc3f00fcf03838f003c30000f3fcf3000
  | 1, 4 => 0xfff332b100f3f0c3f3ce0000ffc80000ffcb0000ffa03fc000033034f0fc3f02fcf00000ffffffffff003ffcfffe0706ffffffffcccb32cbfff03fc00003fc3ef0003f00fc003ff80003fc3ef0fffff3fcffc000fffc000000003fff000
  | 1, 5 => 0xfc706fffffff5ffffffffffffc7c700000000ffcf33cf00003fc00003fc3e00000000000fffff00000000fffffffffcfffffff0f3c3390000000000003fc00003fc3e00f03002f0cfffffffffffffff003ffc000000000000000000000000000
  | 1, 6 => 0x3ff90003fd7ef0fc3f36fcffc706cccb32b5fffff2cbcaae0706fcfb32b5ccfbf2cbfbee0706cccb32b500000000000fffff00fc003fff003ffcff0fc706fffffff5ffffc000fff03fc00003fc3efffc3f02fcf038f9ffffffff00000d34fff
  | 1, 7 => 0xfffff0ffc3cff00ffc0030cfe0706fccbf3b5cccb3efbfba038000003c038f0fc3c02fcffc000fffc0000ff00000000003fc00003fc3ef0fc3202fcf00000f0f3023100f3fcf3f3cfffffff03ffc000000000000e0706cccb32b5fffffffffff
  | 1, 8 => 0x3fc00ff003ffcfc0fffff3f3cfdceff0c0f3c3d703838f0f3c33900003cf0f30fc03ffffc03c100000000000fc70600000000cccb32cb000fc000fffc000000f3c000f3c00000ffffffffffffffff000007000003fc3400000000000
  | 1, 9 => 0xffffffffc0000fffffffffff03ffffffc000000003ffffff038f9ffffffff00000000fffe3f3e00000000fffbffff000fc000fffc00000f03c000030fc7c7ffffffffffcf33cffffffffff0f3c339fffffffff3cffffff0f30231fffffffff3c
  | 1, 10 => 0x7c7f0f03cc600f3c30cf3c03838ff03ffc000f3fcf3000fc03ffffc03c10003c00103003fc00003fc3ef0003f0000000000f0f3c33100c33cf3f38fc000fffc0000fffffffcfff0000000000000ff00000000003ff80003fc3e00f3fcf3000
  | 1, 11 => 0xfc0000003ffffffffc000000e0706ffcbfff5cccb32cbcaafffffffffffff00f3f0c3f3c00000f0f3023100000000000fc706ff033280fffff2cbff003fc00003fc3ef0fc3ff2fcf038380000000000f3fcf3f3c03fc00000000000000000000
  | 1, 12 => 0x1f8f90034000a0034c0000050000000000000f0fc0000000e0706fccbf3b5ffcb3ffffbafc7c70ffc3cffff0c030c0cffffff0000000000ffc00300000000f0f3023100c330c3f3803ff80003fc3e0000000000003fc00003fc3e00f03c02000
  | 1, 13 => 0x3fc00003fc3ef0fc3f02fcf00000f0f0000000f3fcf3f3cfffff0ffc3cffffffc30f0cf1f8f93334cd4a0034c000355fc706ff03ffc0ffffffffff0fffffffffffffff003ffcff0038380000000000003cf000003fc00003fc3e00fc0002fcf
  | 1, 14 => 0x38f90000cd4a00000d3400003838f003c30000003cf0f3000000f0f30231000030c0f30e070600000000fffbffff000e0706cccb32b5ffcb32cbcaa00000ff033280ff0032c8ff0fc000ffffc331fffffcf3fffff838fffc0000fffffcf3fff
  | 1, 15 => 0x3838f0f3c339ff0c030c0c300000c0c3023100f3fcf3c2800000f0c3023100f3f0c3f38e0706f0c3c331ffcb3ffff3800000ff03ffc0ff0032c8ff000000000000000000000000003fc000000000fffc3ffe00000000f003c30000003cf0f30
  | 2, 0 => 0xf0c3c33100f3fcf3f38000000003ffffffffffffffffc706000000000000000000000000ff03ffc000ffc00300f03ff80003fc3ef0fc3f02fcffffff00000000fffff2cb00003fff0003ffffffffffffffffffff00000000ff0c0f3c000
  | 2, 1 => 0x380000000000f0fc3c02fcf03838f0c3c33100f3fcf3f38038380f0c3cc600f3fcf30c3000000000000000003cf0000fc7c70f0c3cc600f3fcf3f3c03fff0003ffff00003ffffff03fffffffffff00003ffffffe0706ffcbfff5ffcb0000ffa
  | 2, 2 => 0x3f000003f03cf0fc3e02fcf038380ff03cf9fff3c30f0ccfffff0000000000f3c000000fffffff03ffc0ffffffffff0fc000fffc0000ffcb0000ffafc00000ffffc000fffffc00f03ff800000000f0fffff3000fffff00000000ff000000000
  | 2, 3 => 0xfc706ffff32b5fffff2cb00000000f0f3c33100f3f0c3f3cfc706ffff32b5ffffffffffffffff0000000000000000ffffc7c7ffffffffff0c030cffffc706ffff32b5fffff2cbcaafc70600000000ffcb3fff00000706000332b5f0fc32cbfcf
  | 2, 4 => 0x3838fff3fff900000000000fffffff03ffc000ffc003ff003fffff00003fff000003ff000000ff000000fffc0000ffffffff0000000000f3f0c3000fc70600000000fffff2cb00000000fff3fff1ff003ffcff000000f0f3023100f3f0c3000
  | 2, 5 => 0xc0c3023100c33cf3c28fc007fffc03c10f00000c0301f8f9ffffffff0034c000fff03fff0003ffffffffc000ffffc7c7ffffffff000c0000ffffc706fffc0000fffffffffffe070600000000ccfbf2cb000fc70600000000ff003ffc000
  | 2, 6 => 0xfc00000fc000000ffc00000ffffff0f3c3cceff3cc30c0c7fffff0000000000003cf0000fffff0003fc3efffffffffcf038f90000000a0000000000003fc00003fc3efffc3ffeffffffffffffffff00f3fcf3000038380000000000000000000
  | 2, 7 => 0x3838ffffffff00f3fcf3fff03838fff3fff900f3fcf3f3c03838f0f3c33900f3c00000000000ff03ffc000003cf0000fc706f0f30231fffff2cbf3cfff3efffff3bdfffffefbfff03838f0f3c33900f3fcf0f3cffffffffc003fffffc003fff
  | 2, 8 => 0x3838f0f3fff900f3fffff3cfc7c700000000ff0c030c000e0706fcfbf3b5ccfbfefbfbefffff00000000ffffffff000fc706fffff3b5fffffefbfffe0706cccbfeb5ffcb3ffffeafc7c70f0c3cc6ffffc30f0cffffffffffffff00f3fcf3f3c
  | 2, 9 => 0x1f8f90304cd4a33040d3404103838f0f3c33900f3fcf3fff03838f0f3c33900000000f30e0706ffcbfff500c33cf3f38e0706ffcbfff5cccb32cbffafc7c70f0c0000ff0c030c0c3fffff000c0006ffffffff003e0706ffff33f5cccb32cbcba
  | 2, 10 => 0x3fc00003fffef0fc3ffefcf038380003c33900003cf3000e0706fcfb32b5cccb32cbcaafc706cccb32b5fffff2cbfef00000fff3fff900000000ffc03838ffffc33900f3fcf3fff00000ff000000ff000000ff000000f0f3c33900c330c3f3c
  | 2, 11 => 0xfffffffffffff00000000000e0706fccb32b5cccb32cbfba03838f0f3c339fff3fffff3cfc706fffffff5cccb32cbcaafc7c7cccb32b5ffcf33cfcaafffff00000000ffcb3fff000fc7c7fffc3cc6ffffc30cfffe0706ffcbfff5cccb3efbfba
  | 2, 12 => 0xfc7c7cfcf3ef7fffffffffff03fc0ff03fffefffc3ffeffffc7c7ffff3ef7fffff3cffff03838fff3fff9fff3ffffffc007060003fff500003fff000fc7c70f0c3cc6ff0c030cfffe0706fccbf3b50000000000003fff0003fffff0fc3f02fcf
  | 2, 13 => 0xfffff00ffffff00ffffff00ffffffffffffffffffc000000ff83800000000ffffffff000fffff00000000f0fc3f0200003ffff0f3ffff00f3fffff3cfffff00fc003f00ffffff00ffc03ffffc03c10f03c0fd000e0706cccbfff5cccb3fffcaa
  | 2, 14 => 0xfc706ffff32b5ffcb32cbffa0000000000000fffffffffcfff838ffffc339fffffcf3ffffc7c70f0c3cc6ff0c3fff0c3fc706cfcf32b5ffcf32cbcebffffffffffc3e0000000000003838f0f0003900f3c003f3ce0706fcfb32b5fcfff2cbfff
  | 2, 15 => 0xfc706ffff32b5fcff32cbfeffc706ffff32b5ccfbf2cbfbe00000ff03ffc0ff003cf0ff003fc00003fc3effffff02ffffffff00000000fffffffc000fffc0fffffc3effffff02fff00000ffffffc0ff003ffcfffe0706ffffffffffcb3ffffff
  | 3, 0 => 0xfff00000fff3c000ffce0706cccb32b5ffffffffcaa00000ffffffff00000000f3c038f9f0f3cf7b00f3fdf7f3cfc7c7cfcf3ef700000000000000000003ffc0ff003ffc000fc706cccb32b500000000000fc000ffffffffffffc000fff
  | 3, 1 => 0x3fc00000003ef0fc0002fcffffffffffffffff000000ff000000fff332b1fff3f2cbffcfc7060f0c3084ff0c02080c303838ff03ffc0fff3ffffff0e0706fffffffffffffffffffe0706fffb32b5fffbf2cbffee0706ffcbfff5fffffffffff
  | 3, 2 => 0xfc706fffffffffffff2cbfff03838f0f3c33900f03cf2f3cfffff00ffffff00ffc00300fe070600000000ffffffff000fc03ffffc03c10f03c000030fc000fffc0000fffc0000ffffffffffffffff00003cf0f30fc7c7ff0fffc6ff0c030c0c3
  | 3, 3 => 0x3800f0f3c23900f3fcc3f3cfc706ccff32b5ccfff2cbcaf03838f0f3c33900f3fcf3f0c007c000003c06f0fc0300fcf03838f0f3c33900003cf0000000000000000000ffc00300f03838003000080030c00000403838fff3fff900f3fcf3ffc
  | 3, 4 => 0xfc706fcfb32b5fffff2cbfbe038f90000cd4a3334cd3435503838f0f3c33900f3fffff3c1f8f90034000a3334cd3435500700f0c3ff35f0cb3ff3ffa038f9ff03ffcaff003ffcff0e0706ffcbfeb5ffcb3fcbffa1f8f903340c4a3334c104045
  | 3, 5 => 0xffffffff00000000fff00000ff03ffffff003ffcff0e0706ffcbfff5ffcb3fffcaa00000c0c3023100f3fcf3f3cfc70600fc003500ffc00300ffc03ffffc00000f03c0fd030ffffff003c300fffffffff30fc038fffc03010f03c0f1030
  | 3, 6 => 0xe0706cccb32b5ccfff2cbcaffc706ffff32b5cfcbf2cbcbafc7c7cfcf3ef7cccb32cbcaa03838f0f3c33900f3fcf3f3cfc000fffc03c1ffffc000ffffc706ffff32b5ffffffffffffffff0f0c3cc6ffffffff0c3ffffffffc03ff00ffc00303f
  | 3, 7 => 0xfc706cccb32b5ffffffffcaa0070000033034c0c83202c8ae0706fccbf3b5cccb32cbcaa00000fffc000000000000fff03ff80003ff3f00003ff300003ff80003ff3ff0fc3ff3fcffc706fffffff5fffff2cbfff03838f0f3c03800f3fcf3f3c
  | 3, 8 => 0x3fff0003ffff00003fff000fffff0f0fffffff0c3fff0c3fffff0003ffffffffffff00003fff0000000000003fff00003838f0ffc33f00f3fcf3f3ffc000ff000000ffffc000ffffffffffffffff00f3c000f3ce0706fffbfff5fffbffffffe
  | 3, 9 => 0xff03fc00ff003ffcff0007c700003cc60000030c000e3f3efffbfffdfffbffffffefffff00000000fffffffffffe0706cccb32b5ffcb3fffffafc000fffc0000f0ffc000fff03fc00003fc3ef0c83f02fcafffff00fc003fffffffff00f
  | 3, 10 => 0xf003ff00ff003ffcff003fff0003ffffff0c3fff0c3fc7c70f0c3cc6fffffffffff1f8f90034cd4a0034cd3400500000fff3ffc0ff003ffcff000000ffffffff00000000000ffffffffffffff0fc3f02fcffc000fffc0000ffffc000fcf
  | 3, 11 => 0xfc000fffc0000ffffc000f3c03ff8f0f3ff3ff0fffff3fffffffffffc0000ffffffff000038380003c33900f3fcf3000000000000000000f00000f0c00000fff00000ffffc000fff00700f0f33235f0fff2c3fffe0706cccb32b5ccfbfefbfbe
  | 3, 12 => 0xff0c030c0c3e070600000000cccb3efb000fc7c7ff0fffc6ff0c3ffcff3000000f003cc0ff00030c0c0e0706cccb32b5fffff2cbfff00000f0c3c3310000000000000000fff3fff9ff003ffcffce0706cfcf3ef7cccb32cbceb
  | 3, 13 => 0xfc0000f0c0000ff0c00000c3fffff00000000fff3ffff0000000000000000ffffffff0000000000000000ffffffffffffc70600033034fffff2cbfcffc7c70f0fffffff0c030c0c300000f0f3c33900000000f3cfffff0f0fffff0f003fff000
  | 3, 14 => 0xfc000fffc0000ffffc000ff003838f0f3c33900fffcf3f3f03fffff03ffffff003fffff0000000003ffc000003ffc000ffffffffffffffffff2cbfffe0706ffc80000ffcb3fffffa03fc00003fc3efffffffffcf03838f0f3c30000f3fcf3f3c
  | 3, 15 => 0xfc000fffc03c00f03c0fc030fc03ffffc03c10f0000fc03000000f0c3023100c330c3f3803fff0003ffff00003ffc000e0706cccb32b5cccb3fffcaae0706fcfbf3bdcccb32cbfbe000000f003cc0ff003ffc0c0000000000000000000000fff
  | 4, 0 => 0xff03ffc0f0003ff0ff0e0706ffcbfff5ffcb32cbffa03fff0003fc3e00003fff000fc7c70f0c3cc6ff0c00000c3fffffff000000ffffffffff0fffff00fc003f00ffc003fffff838ffffc33900f3fcf3f3cfffffffffffff00000000fff
  | 4, 1 => 0x3fc00003fc3ef0fffff3fff038f90000cd4afffffffffff00000ff03ffc0ff0c3ffcff3fc007fffc00c0ffffc00cffffc706fffffff5ffcb3fffffafc00000000000fffffffc000fc000ff000000ffffc000ff0fc7c70f0c3cc6ff00030c0c0
  | 4, 2 => 0x383800f0003900f3c00300cfffff00f0003900ffc00300cfc000fffc0000fffffffffff0000000000000ffffc000fffe0706ffcbfff5fccb3fcbfeafc706ffcbfff5ffffffffffa03838f0f0000000f3c000f3c03838f0f3c33900f3fcf3f30
  | 4, 3 => 0xffffffffc0000ffffc000fff00000ff03ffc0ff00000000003fc00003fc3ef00c03000c3ff838ffffc33900000000000e0706fcfb32b500000000000ff838fffffff900000000000fc7c7000c0006ff0c030c0c3ffffff0ffc33f00fffcf3f3f
  | 4, 4 => 0x3fc00003fc3efffc3f0efcffffffffcbfff5ffffffffffafc000fffc0000ffffc003fff03fc00003fc3ef0ffff03fcfe0706ffcb32b5cccb32cbcaaff8f9fffc000affffc000fff03fff0003fc3ff0fc3f03fcffffff00fc003ffffffffffff
  | 4, 5 => 0x38f90000cd4a00000000000fc000f0f00000ffffc000ffffc000fffc0000ffffc30cfffff838ffffc339ffffc000fffffffff0f00000fffffffff3c03fc0f0f3fe3ff0ffffc3fffe0706ffcb32b5ffff32cbfff000000003fc3ef0fc0000fcf
  | 4, 6 => 0x1f8f90034000a0000000000000000ffffffffff003ffcff00383800f0003900f3fcf300c0000000000000f0fc3f02fcffffffffffffff0000000003003fc00003fffff0fc3f02fcffc000f0f00000ffffc000f3cfc000fffc0000ffffc000fff
  | 4, 7 => 0xfffffffff32b5ffffffffffffc7c7000c0006000c000000300000ff03ffc0ff003ffcf30fc000fffc00000000000000000000ffffffff00000000ff0fc7c70f003cc0ff0c030c0c0fffffff03fffe0000000000003fff0003ffff00000000000
  | 4, 8 => 0x3838ffffc3f900f3fcf3f3cfc000ffffffc0ff003ffcff00383800f0003900f3fcf3f3cfc03ffffc03c10003c0f1030fffff00000000ffffff02000fffff0000003e00ffc00300f03838f0f3c33900c33cf3f38e0706ffff32b5cccb32cbfff
  | 4, 9 => 0x3fff0003fc3ef0fc3ffffcf03838f0f0000000f3fcf3000e0706cfcb3ef5ffcb33cfcea03838f003c33800f3fcf3f3c1f8f90034000affffffffffffc706ffcb32b5fffff2cbffa00000ff000000ff003ffc00003ff800000000ffffffff000
  | 4, 10 => 0x38380000c10800000c30000fffffffffffffffcb3fffffa00700000330340000000000000000ff03ffc000000000f3003fff0000003f00000003000e0706ffcbfff5f0c83f02fcafc7c7ffcffff7ffcf3fffffb00000ff03ffc000000000ff0
  | 4, 11 => 0xff003ffcff003838ffffffff00f3fcf3f3c00000ff03ffc0ff003fffff0fffff00000000ffffffff00f00000ff03ffc0ff003f00ff0fffffffffffff00ffc00300ffffff00fc003f0000000000003838f0f3023100f3fcf3f3c
  | 4, 12 => 0xfc000fffc000000000000f30e0706ffffffff0000000000003fc00003fc3e00000000fcffc706ffff32b5f0fc3202fcffc000ffffffc000000000000fffff00000000fffffcf30001f8f9000000000034c00000000000ff03ffc0fffffffffff
  | 4, 13 => 0xe0706ffffffffcccb32cbcaafc706ffff32b500f3f0c3f3ce0706cccb32b5ffcf33cfceb00000ffffffffff0c030cffffffffff03ffc0ffffffff000e0706ffcbf3b5ffcb3efbffa03838f0f3c33900f3fc02f3c00000ff03ffc0ff003ffcfff
  | 4, 14 => 0xfffc6fffffebfffffffcbfff03838f0f3c33900f3f0c3f3cfffff00000000fffc3ffe000e0706cccbffffcccb32cbcaafffff00000000f0fffff3000fc706cccb32b5cccb32cbcaa038f93334cd4a00000d34355e0706ffcbfff5ffcb3fff000
  | 4, 15 => 0xffffff0f3ff3f00000000000fc7c7cccf32b7cccf32cbcab0000000000000f0000000fc0fc000fffc0000fff3c000ffcfc7c7fffc3fc7ff0c030c0f303fc00003fc3ef0fc3f02ffffc000ffffffc0ffffc000fff03838fff3c33900f3fcf3f3c
  | 5, 0 => 0xe070600000000ffcb32cb000ffffff0f3c33900f3fcf3f3c03ff8fff3ffff0000000000003fc00003fc3e00fc000200fff83800000000fffffcf3000fffffffffffc000000000000fffff00fc003f00ffc00000f03838f0f3ffff00f3fcf3f3c
  | 5, 1 => 0xf3fcf3f3ce0706cccb32b5cccb32cbfff03fc00003fc3ef0fc3ffffcffc7c70f0c3cc6ff0c030c000fffffff03ffc0ff003ffcff000000ff03ffc0ff003ffcff0fffff00fc000000ffc00300ffffff00fc003f00f3c00300c
  | 5, 2 => 0xe0706ffcb32b5ffcb3fffffa0000000fc003f0000000000f00000f0c3c33100c330c3c28fc707cfcf32f5cfcb32cfcaa03fff0003ffff00ffffff00f000000f0c3cc6000000000c300000ff03c300ff003ffcff003838f0f3c339fffffffffff
  | 5, 3 => 0xfffff00fc003f00ffc00300003838f0f3c33900f3fcf3f3c03fffffffffff00003fff03003fc00003fc3e00003f02000e0000ffcbc331ffcb3cf3ffaffffff0f3c339ffffffff000000000000000000003fff000e0706cccb32b5cfcbf2ffcba
  | 5, 4 => 0xff0fffc6ff003ffcff300000fffc03c1fffffffffffe0706ffcb32b50000000000000000ff03ffc0ff003ffcfc003fff0003ffff00003cf3000fffff00000000ffffffff0c3fffffffffc3390000000000003fff0003ffff00003fff000
  | 5, 5 => 0xf0f3023100c330c3c28fffffffffffffff0c030c0c3fc7c70f0c3cc60000000000000000ffffffc1ff003ffcff000000ffffffff00ffc003fffe07060003fc34ffcb3ffffca03fff0003fffffffffffffff0000000000000fffffffffff
  | 5, 6 => 0xfffffffffffff00003fff00003fff0003ffff00000000000e0706fccbffb5fccb3ffbffae07c7cccb3ef7cccb33cfcaa000000003ffff00000000000038f90000000000000d34000e0706ccff32bfcccb32cbcaffc7c700003c06ff0c030c0c3
  | 5, 7 => 0xfffff00fffc3ff0ffff03fcf00000fffc03c100000000030ff838fffffff9fffffffffff03ff8f0f3ff3ff0fc3f02fcf03ff8fff3fffffffffffffff03800f0f3c03800f3fc02f3c03fc70003fcfef0fc3f0efcffffff00fc003fffffc30f0cf
  | 5, 8 => 0x3f000003c1000000fd00000000f000000000000000f3000000000000000f03c0fd03003fc0f0f3fc3ef0ffff02fff03838fff3c339fff3fcf3ffc00000ff00000000000000000ff838f0f3c339fffffcf3f3cfc03f00fc00010003c001000
  | 5, 9 => 0xfffffffffffffffffffffff003fc0ff03fc3efffc3f02ffffffff0003fc3ef0fc3f02fcfffffffff3fff9ffffffffffcfc000fffc0000f0fc0000fcffffffff03fffefffffffffff03800f003c33800f03cf2f3ce3fc6ffcbffffffff3ffffff
  | 5, 10 => 0xffffffffffffff0fffff3fff03fc0f003ff3ef0fc3ff2fff00000f0f3c30000f3fcf0f3cffff8ffffff3ffffffff3ffffffffffffc339ffffffffffffc0070f0c00c00f00000c00000000ff03fc00ff003f00ff0ffffffffffffffffffffffcf
  | 5, 11 => 0xfffc0fffffffefffffffefff00000fff3ffc0fff3fffcffc03fc0ff03fffe0000000000003838f0f3c33900f03c02f0cffffffffffffffff3ffffffcfffffffffffc0ffffffffffffffc000000000ffffff02000ffffffffffffffffffcf3fff
  | 5, 12 => 0xfc000ffffc300fffffcf0fff00000ff03ffc0f0003f00fc0fffffffffffffffffff02ffffc000ff03ffc0fffffffcff003fc0ff03fffef0fc3f02fcffc000000000000000000000003fc0fffffffff0fc3f02ffffffc70f0ffcfefffc3f0efcf
  | 5, 13 => 0xfffc00003fc3effffff02fcffffc0fffffc3e0000000000000000f003ff00f0003ff0ff0ffffff0f3ff3ffffffffffff03ff8f0f3ff3f00000000000ffffffffffffffffc3ffefffffffffffffffffffffffffff00000f003c30000000000000
  | 5, 14 => 0xf0f0000000000000000ffffffffffffffffffffff3c00000ff03c300ff003cf0ff0ffffffffffffffffffffcfffffffffffffc3effffffffffffffc0fffffc3ef0fc3f02fcf
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x2692aa0a2022155f3f4d353091255aa02abc0ff517ffc530fffffffffffffaaaeabafacf2090ac0c3023144c330c3c2891255ff03ffc0ff517ffcff06e4a0f5fd541ef5ffd450fff2090a8082022144c330c3420fffffaaa2abe1aaaeabaf000
  | 0, 1 => 0x2793af0f3c33955f3fcf3f3ce0f0ecccb32b5cccb32cbcaafe4a0fffd541effffd450fff4bfc0555ffc3ef0fc3f02fcf2692af0a3422155f3f4d3f306e4a0f5fd541ef5ffd450fff2191aa082832155d37cf3530da480ff5d541efffd5450fff
  | 0, 2 => 0xfe4a0fffd541effffd450fffb7b7faaa2abe1fff3ffff530b7b7faaa2abe1fff3ffff5302793aa0a2832155f3fcf3530fffffffffffffaaaeabafacffffffaaa2abe1ffffffff5304a480555d541ef0fc1400fcf2793aa0a2832155f3fcf3530
  | 0, 3 => 0xeefaefdff76bffdfff6dbfff6efaaf5ff763ff5fff6d3fffb7b7faaa2abe1fff3ffff53001010f003c30055517cf0f30fffffaaa2abe1ffffffff5302692af0f3423955f3f4d3f3cfe4a0aaa00000ffffd450530fffffffffffffaaaeabafacf
  | 0, 4 => 0xb7b7faaa2abe1fff3ffff530fffffffffffffaaaeabafacf4bfc0555ffc3ea0ac2b02acfdbfd5ff5ffffefffd7ffeffffffffffffffffaaaeabafacf91255aa02abc0ff517ffc5302793aa0a2832155f3fcf3530fe4a0fffd541eaaae8000acf
  | 0, 5 => 0x4af80555f743ef0fc3602fcf00000f0034200555174d0f30fffffaaa2abe1ffffffff5302191af0c3c33155d37cf3f38f1f5faa82abe1ffdb7fff5306fdbaf5ffd73ff5fffcf3fff26020f0f1401855f3d450f3cfffffffffffffaaaeabafacf
  | 0, 6 => 0x91255ff03ffc0ff517ffcff091b5f0a02abe10a002baf0002793af0a3c32155f3fcf3f30000000000000055515450530f1f5feecbbbf5ffdb7fffdbafefaeffff76bffffff6dbffff1f5fffcbfff5ffdb7fffffa4a480555d541ef5fd5450fff
  | 0, 7 => 0xfffffffffffffaaaeabafacfd86c55f5d7cdeaa0c030cacf6ffeaf5fffe3ff5ffffd3fffb7b7faaa2abe1fff3ffff5306fffaf5ffff3ff5fffff3ffffefaeaaa222a1fffff6db530fefaeffff76bfaaaea28bacffe4a0fffd541effffd450fff
  | 0, 8 => 0x2692ae0e3023155f3f4d3d3801b5f0002abe100002baf00091255fa03ebc0ff517ffcf3026020a0a0000055f3d450530b403faaa003c10f03c0fd0302793af0f3c33955f3fcf3f3c91255ff03ffc0ff517ffcff0d96d55f5dfddeaa0c0b2cacf
  | 0, 9 => 0xdb6d5ff5fffdefffd7ffcfffb7b7faaa2abe1fff3ffff5302692af0f3423955f3f4d3f3c6edaa55fd543f00ae8003acf2692af0f3423955f3f4d3f3c91255fa03ebc0ff517ffcf30fe4a0fffd541effffd450fff2692af0f3423955f3f4d3f3c
  | 0, 10 => 0xff6f5ffffffdefffffffcfff2793af0a3c32155f3fcf3f30fffffaaa2abe1ffffffff53091255ff03ffc0ff517ffcff091255ff03ffc0ff517ffcff02793af0a3c32155f3fcf3f30fe4a0fffd541effffd450fff00000555d541e55515450fff
  | 0, 11 => 0xd86c55a5168d8aa0c030ca0cffffffffffffffffffffffff91255ff03ffc0aa002bacac0ffffffffffffffffffffffff2793af0f3c33955f3fcf3f3c2793af0f3c33955f3fcf3f3c49490f00fc306555d7cf0f33dbfd5ff5ffffefffd7ffefff
  | 0, 12 => 0x2793af0f3c33955f3fcf3f3cf1f5faa82abe1eecb3bef420fffffffffffffaaaeabafacf4b4d1555ddd5ef0fc1d24fcf4bfdf555ffffff0fc3faffcf00000555d541e00000000acfd86c50f0c3cc6aa0c030c0c36edaa00fc003f00ae800300f
  | 0, 13 => 0x4bfc0555ffc3ef0fc3f02fcf91255aa02abc0ff517ffc530000000000000055515450530b7b7ffff3fff9fff3ffffffc2793af0f3c33955f3fcf3f3c2692af0f3423955f3f4d3f3c4bfc0555ffc3ef0fc3f02fcf91255ff03ffc0ff517ffcff0
  | 0, 14 => 0xfffffaaa2abe1ffffffff530ffffffffffffffffffffffffe6f2eeceb32b5ddfbf6dbdbafffffffffffffaaaeabafacf91255ff03ffc0ff517ffcff04bfc0555ffc3ef0fc3f02fcf2793af0f3c33900a2a8a3a0c2793af0f3c33955f3fcf3f3c
  | 0, 15 => 0x2692af0f3423955f3f4d3f3cfefaeffff76bffffff6dbfff00000555d541e00000000acf91255aa5eabdeff517ffc53fff6f5ffffffdefffffffcfff90000ff015400ff515450ff0fefaeffff76bfeeefb2cbeef6e4a0f5fd541ef5ffd450fff
  | 1, 0 => 0x2692af5ff563f55f3f4d3fffffffffffffffffffffffffff91255ff03ffc0ff517ffcff02692af0f3423955f3f4d3f3cb7b7ffff3fff9fff3ffffffc4bfc0555ffc3ef0fc3f02fcff0f0effcb76b5ffdb76dbffa486c0555d7c1ea00c0300acf
  | 1, 1 => 0xb7b7ffff3fff9fff3ffffffc4bfc0555ffc3ef5fd7f52ffff1f5faa82abe1aa8a2baf000e1f1eeccbb3b5dddb7efbdba91255aa02abc0ff517ffc5302793af0f3c33955f3fcf3f3c6ffe0f5fffc3ef5ffff52ffff8fcfcfcf3ef7eecf33cfceb
  | 1, 2 => 0xfe4a0fffd541effffd450ffffe4a0fffd541effffd450fffd9d9a0f0e9727aa0c28a30c32692af5ff563f55f3f4d3fff91255fa03ebc0ff517ffcf30fffffaaa2abe1ffffffff5304b6c0555ffc1ef0fc3f00fcf91255fa03ebc0ff517ffcf30
  | 1, 3 => 0x4bfc0555ffc3ef0fc3f02fcfd86c50f0c3cc6aa0c030c0c3d96d50f0cbdc6aa0c0b2c0c3f1f5fffcbfff5aa8a2bafacaf1f5feecbbbf5eecb3befcaab402eaaa002810f03c0d90304b6c0555ffc1ef0fc3f00fcf2793af0a3c32155f3fcf3f30
  | 1, 4 => 0xb6b2efff376b9fff3f6dbffcf0400ffc95414ffdb5450ffa4bfc0555ffc3ef0fc3f02fcf91255ff5fffdeff517ffcfffe0f0edddf76bfcccb32cbeef4bfc0555ffc3ef0fc3f02fcffffffffffffffffffffffffffe4a0fffd541eaaae8000acf
  | 1, 5 => 0xfffffffffffffffffffffffff8fcf8a822ae1eecf33cf420dbfd5ff5ffffeaaac2baeacfffffffffffffffffffffffffffffffaf3ebf9aaaeabafa0c4bfc0555ffc3ef0fc3f02fcfffffffffffffffffffffffff91255aa02abc0aa002bac000
  | 1, 6 => 0x4bfd1555ffd7ef0fc3f26fcffefaeeeeb32b5fffff6dbdbae6f2efcfb72bdddfbf6dbfbef1f5feecbbbf5aa8a2baf88a6edaa00fc003f55ffd45353fffffffffffffffffffffffffdbfc0ff5ffc3efffd7f52fff01051555ddd5e00000924acf
  | 1, 7 => 0x6edaa05fc143f00ae80030cfe1f1efccbf3b5dddb7efbfba4bd80555fd43ef0fc3c02fcffe4a0fffd541effffd450fff4bfc0555ffc3ef0fc3f02fcf2793af0f3c33955f3fcf3f3cfffffffa3ffe1aaaeabafac0e0f0ecccb32b5dddb76dbdba
  | 1, 8 => 0x91255ff03ffc0ff517ffcff0d96d51f1cfdceaa0c0b2c2c72793af0f3c33955f3fcf3f3cb403faaa003c10a0280ad000fefaeaaa222a1eeefb2cb420fe4a0fffd541effffd450fff00000555d541e55515450fff4bfc0555ffc3ea0ac2b02acf
  | 1, 9 => 0xffffffffffffffffffffffff01b5f555fffff00002bafacf00000555d541e00000000acff7f7faaa2abe1fffbffff530b4020aaa000000f03c050030f8fcfdfdf7effeecf33cfeefffffffaf3ebf9fffffffff3cffffffaf3ebf9fffffffff3c
  | 1, 10 => 0x26265f0f168d855f3d75cf3cb7b7fffa3ffe1fff3ffffff02402a00a00001000280010004bfc0555ffc3ef0fc3f02fcf2793af0f3c33955f3fcf3f3cff6f5ffffffdefffffffcfff90000aa000000ff5154505306fffaf5ffff3ff5fffff3fff
  | 1, 11 => 0xfe4a0aaa00000ffffd450530f1f5fffcbfff5eecb3befeeaffffffffffffffffffffffff2692af0f3423900a2a083a0cfefaeffa376a1fffff6dbff04bfd0f55fff3ef5fd7ff2fff2793aa0a2832155f3fcf35304bfc0555ffc3ea0ac2b02acf
  | 1, 12 => 0xe0a00034000a002480000054a480555d541ef0fc1400fcff1f5ffecbfbf5ffdb7ffffbad86c50f5c3cdeaa0c030c0cf6edaa00a0002100ae80030002692af0f3423955f3f4d3f3c6fffaf5ffff3fa0aeaba3acf4bfc0555ffc3ef0fc3f02fcf
  | 1, 13 => 0xdbfd5ff5ffffefafc3faefcf2793af0f3c33955f3fcf3f3cfefef0ffc3cffaaae830f0cf0e0a01134440a00248000245fffffffa3ffe1ffffffffff0ffffffffffffffffffffffff2793aa0a2832155f3fcf35304ad80555d543e00ac0002acf
  | 1, 14 => 0x105100008940000009240002793af0a3c32155f3fcf3f302692af0f3423955f3f4d3f3cf7f7faaa2abe1fffbffff530f0f0eeecb32b5ffdb76dbdba90204ff037680ff5176d8ff0ffdbaffffd73ffffffcf3fffffdbaffffd73ffffffcf3fff
  | 1, 15 => 0x2793af0f3c33900a2a8a3a0c2793ae0e3833155f3fcf3d382692af0e3423155f3f4d3f38f1f5ffac3ebf1ffdb7ffff3891255ff03ffc0ff517ffcff04a480555d541ea0ac0000acfdbfd5aa02abe0fffd7ffe53091255fa03ebc0ff517ffcf30
  | 2, 0 => 0x2793af0e3c33155f3fcf3f38000000000000055515450530fefaeaaa222a1aaaea28b00091255ff03ffc0aa002bacac06fffaf5ffff3ff0febfa3fcffffffaaa2abe1ffffffff53001b5f0002abe155517fff530d96d50a00a9c0aa0c0b2c000
  | 2, 1 => 0x4bd80555fd43ef0fc3c02fcf2793af0e3c33155f3fcf3f382793aa5ae972755f3fcf35f301010a002830055517cf0530d86c50f0c3cc6ff5d575c5f301b5f0002abe100002baf00001b5f555fffff00002bafacff1f5fffcbfff5ffdb7fffffa
  | 2, 2 => 0x4bf80555ff43ef0fc3e02fcfb6b6f0ff03cf9aaa2830f0ccfffffaaa2abe1ffffffff530fffffffa3ffe1ffffffffff0fe4a0fffd541effffd450fff6f6f500feabde00aeabac00f6fffaa0a2ab21f5fffff3530fffffaaa2abe1ffffffff530
  | 2, 3 => 0xfefaeffff76bffffff6dbfff2793af0f3c33955f3fcf3f3cfffffffffffffffffffffffffffffaaa2abe1aaaeabaf00048480555d541e000c0000acffefaeffff76bffffff6dbffffffffaaa2abe1ffffffff5304af8e555f76bff0fc368bfcf
  | 2, 4 => 0xb7b7ffff3fff9aaa2abafacc6edaa55a1542100ae8003ac09090aff015421ff515453ff0da480ff5d541efffd5450ffffffffaaa2abe1ffffffff530fffffaaa2abe1ffffffff530b7b7ffff3fff9fff3ffffffc2692af0f3423955f3f4d3f3c
  | 2, 5 => 0x2191ae0c3833155d37cf3d38900050a0000c00a00000c0000e0a0557d541e00248000acf01b5f0002abe155517fff53048480555d541e000c0000acfffffffffffffffffffffffffe6f2ea8a222a1ddfbf6db530fffffaaa2abe1ffffffff530
  | 2, 6 => 0x6e4a000fc001e00ae800000fde6e50f3c3cceaa2c830c0c7fffffaaa2abe1ffffffff530ffffffffffffffffffffffff0000000000000000000000004bfc0555ffc3ef5fd7f52fffffffffffffffffffffffffff2793aa0a2832100a2a8a3000
  | 2, 7 => 0x2793af5ffd73f55f3fcf3fffb7b7ffff3fff9fff3ffffffc2793af0f3c33955f3fcf3f3c91255ff03ffc0ff517ffcff0fefaefaf362b9fffff6dbf3cfffbefffff7bffffffefbfff2793af0f3c33955f3fcf3f3cfedaafffd543fffffd453fff
  | 2, 8 => 0x27b7ff0f3ebf955f3fffff3cd86c50a0028c0aa0c030c000e7f3efcfbf3bdddfbfefbfbefffffaaa2abe1ffffffff530fffbefffff7bffffffefbffff1f5fffcbfff5ffdb7fffffad86c50f0c3cc6aa0c030c0c3ffffffffffffffffffffffff
  | 2, 9 => 0x190d103048d42220409240412793af0f3c33955f3fcf3f3c2793af0f3c33955f3fcf3f3cf1f5fffcbfff5ffdb7fffffae0f0eddcb76b5cccb32cbeead86c50f0c3cc6aa0c030c0c3fffffaaaeabe7ffffffff533e0f0ecccb32b5cccb32cbcaa
  | 2, 10 => 0x4bfd5555ffffef0fc3faefcf0191a00028321000028a3000e6f2efcfb72bdccebb2cbeaefefaeffff76bffffff6dbfff000005551541800000000acc2793af5ffd73f55f3fcf3fff91255ff03ffc0ff517ffcff02090ad0d3423944c330c3e2c
  | 2, 11 => 0xfffffffffffffaaaeabafacfe0f0efccb72b5dddb76dbfbab7b7ffaf3ebf9fff3fffff3cfffffffffffffeeefbbefeeff8fcfcecb3af5eecf33cfcaafffffaaa2abe1ffffffff530fe6e5fffd7cdeffffd75cffff1f5fffcbfff5ffdb7fffffa
  | 2, 12 => 0xf8fcfcfcf3ef7ffdf77dfdfbdbfd5ff5ffffefffd7ffeffffefefffff7efffffff7dffffb7b7ffff3fff9fff3ffffffc01b5f0002abe100002baf000d86c50f0c3cc6aa0c030c0c3e1f1efccbf3b5888a2aaba8a4bfdf555ffffff0fc3faffcf
  | 2, 13 => 0x6ffff00feabff00aeabaf00ffffffffffffffffffffffffffffffaaa2abe1ffffffff530fffffaaa2abe1fafebfaf50027b7ff0f3ebf955f3fffff3c6edaa00fc003f00ae800300fb403faaa003c10f03c0fd030e1f5fcccbbbf5cccb3befcaa
  | 2, 14 => 0xfefaeffff76bffffff6dbfff000000000000055515450530ffdbaffffd73ffffffcf3fffd86c50f0c3cc6aa0c030c0c3f8f8ecfcf36b7eecf32cbcebfffffffffffffaaaeabafacf2692af0f1403955f3d453f3ceefaefdff76bffdfff6dbfff
  | 2, 15 => 0xfefaeffff76bffeffb6cbfeffefaeffff76bffffff6dbfff91255ff03ffc0ff517ffcff04bfc0555ffc3ef5fd7f52ffffffffaaa2abe1ffffffff530fffe0fffffc3effffff52fff91255ff5fffdeff517ffcffff1f5fffdfffffffdb7ffffff
  | 3, 0 => 0xb6020fff15418fff3d450ffce0f0ecccb32b5dddb76dbdba00000555d541e00000000acf2797bf0f3cb7955f3fdf7f3cf8fcfcfcf3ef7aa8e238f8cb91255aa02abc0ff517ffc530fefaeeeeb32b5aaaea28b88afe4a0fffd541effffd450fff
  | 3, 1 => 0x4ad80555d543ef0fc1402fcfffffffffffffffffffffffffb6b2efff376b9fff3f6dbffcd86840f0c3486aa0c02080c3b7b7fffa3ffe1fff3ffffff0e0f0edddf76bfdddb76dbffff6f2efffb76bdfffbf6dbffef1f5fffcbfff5ffdb7fffffa
  | 3, 2 => 0xfefaeffff76bffffff6dbfff2793af0f3c33955f3fcf3f3c6edaa00fc003f00ae800300fe0f0e888222a1dddb76db530b403faaa003c10f03c0fd030fe4a0fffd541effffd450fffffffffffffffffffffffffffd96d5ff0fffc6aa0c2bacac3
  | 3, 3 => 0x2792af0f3c23955f3fcd3f3ceefaeccff32bfccefb2cbcaf2793af0f3c33955f3fcf3f3c4a6c0555d7c1ef0fc1700fcf2793af0f3c33955f3fcf3f3c0000000000000000000000000602000300008002080000042793af5f3d73955f3fcf3ffc
  | 3, 4 => 0xfefaefefb72bdfffff6dbfbe010510000894011104d341102793af0f3c33955f3fcf3f3c0e0a00034000a1134c41011561f5af5cbff35f5db7ff3ffa91255ff03ffc0ff517ffcff0f1f4effcbfeb5ffdb7fdbffa1e0e103340c4a22248104045
  | 3, 5 => 0x555d541e00000000acf91255ff03ffc0ff517ffcff0f1f5fffcbfff5ffdb7fffffa2090ac0c3023155d374d3d386edaa00fc003f00ae800300fb403faaa003c10f03c0fd030ffffffaa3ebe1fffffffff30b403aaaa003010f03c0f1030
  | 3, 6 => 0xe0f0ecccb32b5cccb32cbcaaf4f2eeeeb32b5cfcbf2dbcbaf8fcfcfcf3ef7eecf33cfcebb7b7ffaf3ebf9fff3fffff3cfe4a0fffd541effffd450ffffefaeffff76bffffff6dbffffffffafaebfe7ffffffff5f36edaa00fc003f00ae800300f
  | 3, 7 => 0xfffffeeebbbf5ffffffffdba4af80555f743ee0ec3202ecfe1f1efccbf3b5cccb3aebeaa00000555d541e00000000acf01b5a0002ab2100002ba30004bfda555fff3ff0fc3fa3fcfffffffffffffffffffffffff2793af0f3c33955f3fcf3f3c
  | 3, 8 => 0x4bfdf555fffffa0ac2bafacfd9fdf0f0ebfe7aa0c2baf0c3fffffaaa2abe1ffffffff53001b5f0002abe100002baf0002793af0ffc33f55f3fcf3f3ffe4a0fffd541effffd450ffffffffffffffffffffffffffff7f7ffffbfffdfffbffffffe
  | 3, 9 => 0x91255ff03ffc0ff517ffcff000245000028c00000030c000f7f7ffffbfffdfffbffffffefffffaaa2abe1ffffffff530e0f0ecccb32b5dddb76dbdbafe4a0fffd541effffd450fff4bfc0555ffc3ef0fc3f02fcffffffaafeabffffffffff53f
  | 3, 10 => 0x91255ff03ffc0ff517ffcff001b5f0002abe100002baf000d86c50f0c3cc6ff5d575c5f30f0f10034894a00248924005b7275fff3ffd8fff3fffcffc00000555d541e00000000acfffffffffffffffafebfaffcffe4a0fffd541effffd450fff
  | 3, 11 => 0xfe4a0fffd541effffd450fff6fffaf5ffff3ff5fffff3fffffffffffffffffffffffffff2793aa0a2832155f3fcf35304a480555d541ef0fc1400fcffe4a0fffd541effffd450fff6efaaf5ff763ff5fff6d3fffe0f0ecccb32b5dddb76dbdba
  | 3, 12 => 0xe1f1ea882a3a1dddb7efb530d96d5ff0fffc6ff5d7ffcff3902450f003cc0aa00030c0c0e0f0ecccb32b5dddb76dbdba2191af0c3c331008228a3a0891255ff53ffd8ff517ffcffce0f0ecdcf36b7cccb32cbceb
  | 3, 13 => 0xd84800f0c1406aa0c00000c3fffffaaa2abe1ffffffff5300000000000000555154505304a480555d541ef5fd5450ffffefaeffff76bffffff6dbfffd86c50f0c3cc6aa0c030c0c3000005051401800000000a0c91b5f0a02abe10a002baf000
  | 3, 14 => 0xfe4a0fffd541effffd450fff2793af0f3c33955f3fcf3f3c91b5fff03ffe1ff517fffff0012550002abc000002bac000fffffffffffffffffffffffff1f5fffcbfff5ffdb7fffffa4bfc0555ffc3ef5fd7f52fff2793af0f3c33955f3fcf3f3c
  | 3, 15 => 0xb4035aaa003c00f03c0fc030b403faaa003c10f03c0fd0302090af0c3423155d374d3f3801b5f0002abe100002baf000e0f0ecccb32b5cccb32cbcaae0f0edcdb72bdcccb32cbeae91255af02bfc0ff517ffc5f0000000000000000000000000
  | 4, 0 => 0x91255ff03ffc0ff517ffcff0f1f5fffcbfff5ffdb7fffffa01b5f0002abe100002baf000d86c50f0c3cc6aa0c030c0c3fffffffa3ffe1ffffffffff06edaa00fc003f00ae800300fffdbaffffd73ffffffcf3ffffffffffffffffaaaeabafacf
  | 4, 1 => 0x4bfc0555ffc3ef5fd7f52fff010510000894055515d7453091255ff03ffc0ff517ffcff0fe4a5fffd54deffffd45cfffffffffffffffffffffffffffff6f5aaa2abc0fffffffc530fe4a0ffa15400ffffd450ff0d86c50f0c3cc6aa0c030c0c3
  | 4, 2 => 0x2692a00f0003900a2800300c6edaa00f0003900ae800300cfe4a0fffd541effffd450fff000000000000055515450530f1f5fffcbfff5fedb3feffeafffffffebfff5ffffffffffa2793af0f3c33955f3fcf3f3c2793af0f3c33955f3fcf3f3c
  | 4, 3 => 0xffffffffffffffffffffffff91255ff03ffc0ff517ffcff04bfc0555ffc3ea0ac2b02acfffdbaffffd73faaaea8a3acfe6f2efcfb72bd88aaa28ba8efffffffffffffaaaeabafacf48480000c0006000c00000036fdbaf0ffc33f55fffcf3f3f
  | 4, 4 => 0x4bfc0555ffc3ef0fc3f02fcffffffffebfff5ffffffffffafe4a0fffd541effffd450fff4bfc0555ffc3ef0fc3f02fcff0f0effcb76b5eecb32cbeeafe4a0fffd541effffd450fff4bfca555ffc3ff0fc3f03fcf6edaa00fc003f55ffd45353f
  | 4, 5 => 0x10510000894000000924000fe4a0fffd541effffd450ffffe4a0fffd541effffd450fffffdbaffffd73ffffffcf3fffffffffaf3ebf9fffffffff3c6ffeaf5fffe3ff5ffffd3ffffaf8effdf76bfffff76dbfff4a480555d541ef0fc1400fcf
  | 4, 6 => 0xe0a00034000a0024800000591255ff5fffdeff517ffcfff2793aa0f2833955f3fcf353c4a480555d541ef0fc1400fcffffffffffffffaaaeabafacf4bfc0555ffc3ef0fc3f02fcffe4a0faf14018ffffd450f3cfe4a0fffd541effffd450fff
  | 4, 7 => 0xffffffffffffffffffffffff48480000c0006000c000000391255ff03ffc0ff517ffcff0b4020aaa000000a02800000000000555d541e00000000acfd86c50f003cc0aa0c030c0c0fffffffffffffaaaeabafacf4bfdf555fffffa0ac2bafacf
  | 4, 8 => 0x2793af0f3c33955f3fcf3f3cff6f5ffffffdefffffffcfff2692a00f0003955f3d45353cb403faaa003c10f03c0fd030fffffaaa2abe1ffffffff5306edaa00fc003f00ae800300f2793af0f3c33955f3fcf3f3ce0f0edddf76bfcccb32cbeef
  | 4, 9 => 0x4bfdf555ffffff0fc3faffcf2793af0f3c33955f3fcf3f3cf0f4fcfcb3ef5eecb33cfcea2793af0f3c33955f3fcf3f3c0e0a00034000a5575d450535fefaeffeb76b5fffff6dbffa91255ff03ffc0ff517ffcff0fffffaaa2abe1ffffffff530
  | 4, 10 => 0x10100000810000000820000ffffffffffffffffffffffff4af80555f743ea0ac2202acf91255ff03ffc0ff517ffcff00090a0000002100000003000f1f5fffcbfff5fada3faffcaf9fdfffcffff7ffdf7fffffb000005501540000000000ac0
  | 4, 11 => 0x555154505302793af5ffd73f55f3fcf3fff91255ff03ffc0ff517ffcff0fffffaaa2abe1ffffffff53091255ff03ffc0ff517ffcff0fffffffffffffaaaeabafacf6edaa00fc003f00ae800300f2793af0f3c33955f3fcf3f3c
  | 4, 12 => 0xfe4a0fffd541effffd450fffe0f0edddf76bf888a228bacf4bfc0555ffc3ea0ac2b02acffefaeffff76bffafeb68bfcfff6f5ffffffdeaaaeabacacffffffaaa2abe1ffffffff5300e0a0002000000024800000091255ff03ffc0ff517ffcff0
  | 4, 13 => 0xe0f0edddf76bfcccb32cbeeffefaeffff76bffffff6dbfffe0f0ecccb32b5cccb32cbcaa00000555d541e00000000acffffffffa3ffe1ffffffffff0f1f1effcbf7b5ffdb7efbffa2793af0f3c33955f3fcf3f3c91255ff03ffc0ff517ffcff0
  | 4, 14 => 0xfffeefffffebfffffffdbfff2793af0f3c33955f3fcf3f3cfffffaaa2abe1ffffffff530e0f0ecccb32b5cccb32cbcaafffffaaa2abe1ffffffff530fefaeeeeb32b5eeefb2cbcaa010511114cd4a00000924245f1f5fffcbfff5ffdb7fffffa
  | 4, 15 => 0xfffffffffffffaaaeabafacfe8f8ecccf32b7cccf32cbcab4a480555d541ef0fc1400fcffe4a0fffd541effffd450fffd86c50f0c3cc6aa0c030c0c34bfc0555ffc3ef0fc3f02fcfff6f5ffffffdefffffffcfffb793afff3d739fff3fcf3ffc
  | 5, 0 => 0xf0f0eaa8222a1ffdb76db530ffffffaf3ebf9fffffffff3cfffffffffffffaaaeabafacf4bfc0555ffc3ea0ac2b02acfffdbaaaa28321fffffcf3530fffffffffffffaaaeabafacf6edaa00fc003f00ae800300f2793af0f3c33955f3fcf3f3c
  | 5, 1 => 0x55515450530e0f0ecccb32b5cccb32cbcaa4bfc0555ffc3ef0fc3f02fcfd86c50f0c3cc6aa0c030c0c3fffffffa3ffe1ffffffffff091255ff03ffc0ff517ffcff06edaa00fc003f00ae800300f6edaa00fc003f00ae800300f
  | 5, 2 => 0xf1f5fffcbfff5ffdb7fffffa00000005c001e0000000000f2191af0c3c33144c338e3e28f0f0fcecb32f5cecb32cfcaa01b5f0002abe100002baf00000000050c1406000000000c391255ff03ffc0ff517ffcff02793af0f3c33955f3fcf3f3c
  | 5, 3 => 0x6edaa00fc003f00ae800300f2793af0f3c33955f3fcf3f3c01b5f0002abe100002baf0004bfc0555ffc3ea0ac2b02acff1d1affcbd735ffdb7cf3ffaffffffaf3ebf9fffffffff3c000000000000000000000000e0f0ecccb32b5cdcb72dbcba
  | 5, 4 => 0x91255ff0fffc6ff517ffcff3000000000000055515450530f0f0effcb76b5aa8a228baca91255ff03ffc0ff517ffcff001b5f0002abe100002baf000fffffaaa2abe1ffffffff530fffffffffffffaaaeabafacf01b5f0002abe100002baf000
  | 5, 5 => 0x2692af0f3423944e3b0c3e2cfffffffffffffaaaeabafacfd86c50f0c3cc6aa0c030c0c391255ff03ffc0ff517ffcff000000555d541e00000000acff1f5fffcbfff5ffdb7fffffa4bfdf555ffffff5fd7ffffff000000000000055515450530
  | 5, 6 => 0xfffffffffffffaaaeabafacf01b5f0002abe100002baf000e1f5efdcbffb5fddb7ffbffae0f4fcccb3af5cccb33cfcaa000000000000000000000000010510000894000000924000e0f0eccdf32bfcccb32cbcafd86c50f0c3cc6aa0c030c0c3
  | 5, 7 => 0x6ffea55fffc3ff0febf03fcf000000000000000000000000ffffffffffffffffffffffff6fffaf5ffff3ff0febfa3fcfffffffffffffffffffffffff27920f0f3c03855f3fc52f3c4bfc5555ffcfef0fc3f0efcf6edaa00fc003f00ae800300f
  | 5, 8 => 0x1f000003c1000000ad00000000f001400055515450f300000000000000050140500306ffe0f5fffc3ef5ffff52fffb793afff3d739fff3fcf3ffc90000ff015400aa000000ac0ffdbafaf3c339fffffcf3f3c2402a00a0000100028001000
  | 5, 9 => 0xffffffffffffffffffffffffdbfc0ff5ffc3efffd7f52fffffffffffffffffafebfaffcfffffffff3fff9ffffffffffcfe4a0fffd541efafe9400fcfffffffffffffffffffffffff03910f053c33855f17cf2f3cfbfdfffdfffffffff7ffffff
  | 5, 10 => 0xffffffffffffffffffffffff4bfd0f55fff3ef5fd7ff2fff27030f0f3c31855f3fcf0f3cffffaffffff3ffffffff3fffffffffffffffffffffffffff900050a0000c00a00000c00091240ff03fc00ff517f50ff0ffffffffffffffffffffffff
  | 5, 11 => 0xffff5fffffffefffffffefffb7275fff3ffd8fff3fffcffcdbfd5ff5ffffeaaac2baeacf2793af0f3c33950f2bca3f0cfffffffffffffffffffffffffffffffffffffffffffffffffffe0aaa2a820ffffff52530ffffffffffffffffffffffff
  | 5, 12 => 0xff4b0ffffd71efffffcf0fff91255ff03ffc0fa503facfc0ffffffffffffffffffffffffff6f5ffa3ffc0fffffffcff0dbfd5ff5ffffefafc3faefcffe4a0aaa00000aaae80000004bfc0555ffc3ef0fc3f02fcfdbfc55f5ffcfefafc3f0efcf
  | 5, 13 => 0xfffe0fffffc3effffff52ffffffe0fffffc3eaaaeab02acf01250f503ff00f5517ff0ff0ffffffffffffffffffffffff6fffaf5ffff3fa0aeaba3acfffffffffffffffffffffffffffffffffffffffffffffffff01010f003c300000028a0a00
  | 5, 14 => 0x26020f0f1401800a28000a0cffffffffffffffffffffffff91010ff03d700ff517cf0ff0fffffffffffffffffffffffffffffffffffffffffffffffffffe0fffffc3efafebf02fcf
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 96 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 96 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 758 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 758 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 758 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 758 then wireAt i else 0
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
  | 5 => 15
  | 6 => 224
  | 7 => 1112
  | 8 => 568
  | 9 => 24
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xf345e3e0ba0a42c29ce6ca7284a0386882ac3cbd7e3e3e7472bb3bff5f84072556cef8a05597c3af39ab805020af6a141a8c68950a4000560674dc5f
  | 6, 0 => 0x3e9267dd3e36f30b3d6d9c853d515f443d3eb9ae3b442d2a3afdced2359ad4493565d48434b7b82734875c1532a8b62931b1c20b30b9101b30390459303117542fff4e112e3d1ba92c14dabd2a47e57f2a0d106829cf1d6028a2c74d2859ef16281e78812720667f24de2f79232f8d6f23200de622a0b6dc221789072133597020ea225a20b0e9061fe448011fb82d731e83b1051ce117df1c8bfb3f1a7343021a2e84fa1a2929ac18775bf9148e49bb118f828f100d57ca0e2072300cf95e9b0c8712ea0b14e6110aa394cb0a69d3250a5c09f5090b474608edc28e089e00ac075a15f806e4dad00619c88904d5744f0489e89603318e8f01e21a6a014b5771
  | 6, 1 => 0x9012276e8fd68aff8edd85b38c985273856cfa65843d215083f14c6a81e3624e81d20be881c71bf47fbedafc7fb96f6b7f733d5c7f68eeed7da649837bcd63687a6a839e7a2dba7b7860921f74af6549710d96b6700816366cf3180a6c15be2c6be250f96a9761ca6a01ee9269946483698d6d1967225ce3659b21ae652e613864dc6ee9640a6a6061cd7d44616b166d5e26046a5e0817855df469ac5d470b4e59aef24d5878cac6578becf95716337851d149075156c23f50a7e5704f30967e4e860ff44de5611e4b9ba3ea4b1a88de49e5e7234877a95e476b5dcf46f295b046d9b8fa46b80f394648437e44479e1d441ee503430c7d9942062ba03f4582c0
  | 6, 2 => 0xdbcbd794db1498acdaeca971da858288d72b866ed5318b1cd363ba75d1ad4141cdd5e740cd92c295cd74eabbcd380ccfcc97e3ffcc404900c9ed516cc880580bc85223dcc7f4a432c61d4781c1ed3c40c184a1acc14d4ac5bec24377bebd9f05be941437bbfa3b1cbaf8ffebb92f674ab9187551b7c8fee1b798594bb77271b5b5d0df42b3f9b6f6b33d2291b33a5d06b2ee0eb7b2536edab205bb4bae850ba9ad135f6aabf512ffa89e82efa86b9cbba7ed83a2a76556e8a6c51bd4a5a18128a4480a14a35b7213a32a8da4a15ff4979ed6c2cc9e3e16829dde8afb9dc89bfe9d9c936b9c8c673d98fca8d497ed342096d444a9961cfa1c95840a6f9233e7de
  | 6, 3 => 0xffb3482efe7e3586fe3cce44fd0e8d10fc8ff7dbfacd380efa53bc06f88fa436f88cdeabf775e945f74b0d6af6c177d0f6393d5af6063042f6022481f42f9dc3f185ecf7f0753d77ef0bdef8ee79fcc8ece52232ebe7cef6eb9aa5f7ea98630be963c150e8f700dae8dffbfae427df21e34217c4dfe15344dec35cedde286f56
  | 7, 0 => 0x1019c3b40f3775340f2360c70efaac110e9bbe830e7c53330d8ed9b70d65691d0d4eb07c0ced781e0cde70a10cbe7aec0c6102920c51f0e90c18ba750c0222b40be626c50b9cd77b0b9916730b3b2a3a0b20270b0a91bd830a61ec200a5779500a3974680998f671098548980975d7d2090035de08ff05a508d7ea3a0894db8b0846faa1080ed280076ca8b5072b8fbc06931115067b72fa06702c4b0630f1ee06287a76062261d505ff4b8705f4b6be053fd13904c274a204bc783904b784ae04a619a8049854cd0409a9b2031ccbe502df34f902bc342702af43b6029260bc0286d2bd01c1d4af0113569300e3454100ddacaa00d8554d00957acb002483ea
  | 7, 1 => 0x1c9e75a21c8014c21c27c3031c1b4f211c0f84c21c0c404f1bf5e1041bbca6341b36d1f21b22c89e1ad7126d1abab8251aaaa2731a7d1fc819564e121931313f1910df2a190d62d61883f6f618780cfb1874ded0184dc4d1182d10ee181c0ca318043d5a17bf34b41775f57017732fe5175808f016940d8a16658c1a166030cc160187df15cdc5e3152e33751525feb91524509814de85cd14a27132149189b6146ac20b1467593813ecef1313db80c4137d159a13525e14132087721302902812e3be4f12b33bcf12373fbc12344f221234443f12210860120d0f3e11ec4a0911b5688e119b4df51192bda411474bc311452137110a82a010bf4024109d10ee
  | 7, 2 => 0x28c82b4228a03c072891e9e228727a44283e1289278b7ca527893e31275e425427240e7a26cf67d3265d7657260f2fa52608a2b82605cd0d25fbf88525fb628a25ddddd225c8bcd825c807b925be996725b8ea7e2592bbe824dfa62b24d9ce6d24b2ba812490f636248f15d7248b05f623f41423238c1e2823576d9f2351a01d231151c222e8322522c533c9221cbacf2203a0be21aab8b821833ea121811b9d20e5525020d7c66920b904b8208cfc25205bea2e204044352022bf7d2014f6c61ff036351fd811c61e9c7e4d1e54eed61e502afe1e4bb9171e0e51b91df2033f1dd37b561d6a60901d6997a81d5ce7251d1043301cd9d5571caf01861cadccc4
  | 7, 3 => 0x3988666439751d0539316fc63927368d38e0a82536b4cd4d36a54b32367e9fd23652973f362ac5c035d2ac5935ab76f535a094a83589976c3582d56734ee810e34e53028343e2e1c341521d832efd1de32c16d4032b0d2f132958d9432698501324b965f320b3f6d31e4291431d1dc0f31d1db6930e893b330be633530a4d5ff306723462fce003c2fab20bf2fa1bc442f89382a2f40f00d2eecde952e8bd2fe2e51cea52e44bd4a2e30869a2e2d98992e2c100c2de8c92b2d62ead42d57fae02cf5ce802cc074d62c680b9e2c0bc31d2be83dee2bc41b672bbd11232b4fb9e82b4a4e572b18875c2b03ffa72af9cdd92ae9ebb22ad287a52931c02929135dcf
  | 7, 4 => 0x47d0da8747518ffe46b8b69246305cb346163cbf45f9c48845ed696145ec0c41459003fa456398144544f06744acb68144a83e89449cab7f448f31c9446036eb4412fe8643f6585d43e7c849437e130c4361a93f43442cca42671da6426523954238d4a841add90841ac32314173eeaf414c2a24412a71bb40f764a340560b37403878c8402224163fd7371e3f61959f3f4384b93eb9fe2e3e5784fc3e2525023dc4c6ca3db5a0413d7fd1de3d7d44913cc844ce3c1464d73ba5cbe53ba3065a3b8dcaae3b56b80b3b4c96d33afa2f403abf5c353a6e72be3a6dfa2b3a5c4d443a3938693a15bdcf39fd135939cae2fd39c351b339c157c7399a680e398eef70
  | 7, 5 => 0x580f9c8b57b36da45785f1eb57105f8756b38935563cbfc755e5f96d55cf12405594c92c555b0786554d3e565442c475542f61db5422d80d5406d71e53fc7ba753f4d428537e628e52f635d452f5349d529eb812523518725208a87851fa356a51f84f4f51d60f31517586c7516870d551326014512a4ed8508cd7fe4ff417044f7b1cf74eec50ff4d5727714d2bcbe84cdeec904cd089404c999c884c8404be4c3c8bd24c3b93674bf060da4bc24e1c4b4f885c4b4b224f4b0b215c4ad4bf8d4ac1297b4abd17144ab3b23d4a4c44124a1cc89e49880388497b7dc2496f69e749680422495d7fa149597aea494a500e492e02a5492d725748f03d51481d4629
  | 7, 6 => 0x67bc2ba967ba188f679e922067886c83673ef01566e73e2f669ef6126689ded76681715a6676211c664e8db965cee4de651fb95b651a5e0d64e7d4c564e4a61b64cfb0566446204963e0daa363db8789639973c26359ddcd632f3cb5631b172862e9a1cf62d1bbfe62ccf2c462c968e261c30af861b2090b610723526105ed176101f15c608021b65feac0205f58cc9f5f57bf115f4ccf1d5ef28c9d5ece017d5ecb3bf25e7eeda35e087dba5e0501665dfd2e695ddd122b5d448e255d2738d75cbea7345c7829765c35b7855c19f3645c08ddbd5bd404c65b50d13e5a3f1ea55a25d2055a1bef2859fde2ca59dd02e55991b0c85911a69158ff5b215821f3d6
  | 7, 7 => 0x7567283f754a76b374fe44c974fcac3d74d3f915746f14e6741abbac73c13bb273a2ad457393fbae734b2377731dec597318b35072b66a1272378e6172226be572119ae071c9719671b81366719899b9715faa2e715367b171258e1070f2bb8470f0696570e66c6970dfdc7e6fe18a426fb99b076edb41df6eaed9536e3149cd6e2e84426e295eb96e0351376df8c5416de78ef06d97da976d88cbc56d0f56f16cf6ca2c6c8448876c37439b6c248dd16c15e9156c0ef7276ba464f66b0f69a26af397156ad57c626ac05b686a9dabb869fc764669d744bb69a99c646974e5666912fe9568c920746889e07368493ead681958196810f87c67e2179067d07421
  | 7, 8 => 0x8399996c8395fa12836a57f8834e66df83420aeb8340ba068327345183203149831cc39282bc655a82b9ab55823aeeab8211b84281aa4a17817ed1338130b352812d36fe80c26a08808c08aa807d561d80685adb804e43567fa2c0f47f7890767f0d5c5f7e36f1407e0913087dfe23147d6c15fc7d4e079d7d4b6f667d4424c07d36dba77caee35a7ca2f66c7c8e66227bf5e21c7bf58cb67ba4ee717b4e4f277b35cfc17b2246947af082727a9af9cf7966c62c7964f55f7929a6147905c9a778d1f4b478cfeaa478af36c17897571878860f8277c03d9277967ecd77353d2376a18abe768628ac7664c19b76436b72762e75cc761b0032760d81ac759330d2
  | 7, 9 => 0x9126fbd29117501e9110daea90faa97290da2e5190c31ddf90c0102f9085ce4d8fcb74758faa386b8f212ce38f15c2b78eef412e8eb9fda38e6aeefe8e1bccad8dfdb1fa8deb1aab8de891008dd215928d4c72af8d31ab898d0962348d03730c8cff7a538cd57b3f8ca089dc8c492e8e8bea85a18b7232308b7174458b2c5d868b27fb438afb01f28a6c67b38a543bd989a815928986d05989791292896d434e8961623c8928276c884293a588100a5d87f7e5ee86e56b8786a76ee986a57798868ac88b867d885d864f6fe9864a57048635618b8611d76785ef033385966c7e85820d048576cc73854bebae846045eb842f58ea842ce847841b593183bdb7d7
  | 7, 10 => 0xa423c22aa3c6529da3397c00a32a8da4a3120dc9a2ed63c6a2d4b0bba23591f7a1d88848a1ca1c46a17419bfa04492c99ff6c8539fabd1cf9f2e7a269f28fb8b9ef5815a9ee8402f9ee672889e5b78069de7e4dc9db3b2ca9d94ea5e9d693aad9d1eedb49d1992669c6925139bab27c59b9919d19b8fb2109b3bcf879a8f70539a3a2cdd9a0adbb499ffa31e99d39a8b99774455993fbe53993a6305991a769d98d1428798a1d40c9876011e97acbdb1979656a297047a5c967bdb71962c0782962941f7960bbd3f95dcf3a894e3145094e048fe9487dfc6940812169366e3c2932f17419309bfda9254013c91c827d091bb27d0919a97cf91519451913b08ea
  | 7, 11 => 0xb3e665cbb3a760c3b398956eb374fb76b350a29bb34acaf8b2e488ceb2df2d80b2b73e45b28eac9cb28ace4bb2547671b1aaa775b17be717b14d27d4b0f31319b0c2fb64b066533bb0645f7aaffadb47af716426af1ad6b3af12edf9aefb7690aec26d7baea20834ae5030dbae429fcbadc0bf04adadf1bbad062a91acbeb1a5acaf05f1ac928002ac5c4aceabbbaa1bab933007ab88b128ab790feaab5f7f49ab51ddd3ab4a57d0aa10cf39a9cdad30a9cc75e1a9873909a93de178a91738cba8f94be6a8dc69f8a89f6bfca7b400a6a76b286fa7474a8ea71f7285a6d67604a6971700a67bea5ba67bd72ca644f92aa6319fd8a5e49af2a52edc54a4a026ae
  | 7, 12 => 0xc0ad224fc09c8d01c082a4b8c06a3f94c041c7fec03691f8c01f28a7bfd66a53bfa099aabf6e1062bf55ebf3bf36b73bbed35d5dbebb03bdbdc78934bdb64b1ebda6d551bd816734bd6fdd6cbd67066dbd57b953bd482c64bd343ab3bd339cbebd26e0acbd0f724abc9a7581bc62989dbc42ac35bbed5815bbacd4a2bb9e36b6bb8d5eefbb881878bb7901bcbb55d3a8babe8c3aba28122bb9e95d44b9b1511cb98de3f4b966b376b89f86c5b89c9b0fb89a4bd5b88eb957b88b3d03b822591eb7ae08a2b7a1f54db7a087e6b777c4cfb7599c14b739b4d9b72f2cf1b6d3855ab6c11026b5ece8e1b4f05d68b4b13997b4ac0da2b4a22ac5b48598e4b47ea17a
  | 7, 13 => 0xcee280cbcea14582ce85770ace3195c8ce2a00c4ce0af198cdbe22e3cdb430fbcd97494dcd679067cd3d5fe9ccc6fde7ccc4385cccc34049ccb85055cc56fdb1cc493475cc3e4f03cbe5e5cbcb82671bcb7526edcb66181bcab00f5dca82e4d1ca67c5dfca2bc237ca148ff1c9dbe0cfc9544dabc8af9a56c88abe90c871f6cbc861f688c81e1634c81d73e1c8024131c7e14d11c7696402c7211be5c62dc337c5fce653c5bf63e6c5ba0898c579d2b2c57678aac55bb7ffc5469705c51eeedcc45d8058c439c78cc4083ae5c3f69b02c3f6374ac39d3cfbc3418c63c2cf7a4ac21db6f2c1ef4465c18604b2c1816788c1609695c158cb21c1275bc5c10ff2ea
  | 7, 14 => 0xdd42a0f7dd251c3fdd1950dedd191330dc9f5b07dc8ee90edc1e7956dc185a64dbc2816ddb4e918ddb126aabdb035bcfdad9b0c3dad63e3ada925f1dda576289d9e945bed9c529f5d99397fcd9541a87d8c02ba6d8726130d818a4a0d7f8017dd7d96f2fd7b762f6d786c149d74b9fccd7377236d72631afd723b091d6ecf6dfd6dac6d3d68ad725d621e117d61e9a62d6193a7dd6076318d5d8c46bd58b596ad4f9c91cd4d75b0cd4b36f30d4a41cafd4366bc4d433a639d40fa247d3eace02d3bef083d3984e2ad3628d8ed303e4a1d2b1456bd17678aed168923cd0e8f49cd0cfb8d0d06afef6d05e2ec6d02fd559cffe75a4cfb91ec9cf7aae8acf1008b0
  | 7, 15 => 0xec48cf8febda0d36eba62559eb908bbfeb8a2c20eb7c2e94eb7388ebeb5b6847eb502601eb4dbf57eaf38a52ead661aceaa5bfdcea267ae4ea010cc7e9c7d1f7e9614a7ae95de944e8e23e30e8d49d57e8bdf12de8b9d05fe88dc7cce888e5d8e804970ae7e1bd1ee7889a4fe73c13c8e6e25abfe6d02b6de6cf6a2be6cc7cd7e67c1493e604c103e5eb0704e5ba54d6e5ae36e0e574d706e56d3d5be4ae3a4ae41bbf3fe40d0bf6e3d08cb2e3c4c299e2a182a8e293de15e22c6feae2269ec9e182da1be13c4d92e12bb335e10e2e7de0f8803fe0efbecce0d06929e0cf0ae9e0753ed0e0183b01dfc005fcde6f68a2ddf1c139ddcd9539dda2ff2fdd8c6faf
  | 7, 16 => 0xfb28c0b0fa73d564fa16eee0fa0c0b14f9e8ef85f97bbcf7f976400af946cffaf93ef3d4f906bdb1f87c35dcf7b43823f7aedcd5f79fce03f7826cdbf766e720f72a3f4ff6be1b59f6ae2d55f6ab67caf68ac326f6819ca5f65f197bf64e45d9f6316362f53c2b1cf51d45bdf510cbeff4d944e9f4a8c1edf473714bf3e90995f3cf99bdf3c09ea2f3a0b23af383f695f35513bef31fd969f2fc3cbbf2d5091bf2a5904bf270447af264f621f21c923ff1fdc921f1f919cef1bd2ebdf1b65035f1558e16f0efa983f092b589ef393e75eefdf988eed2b9b3eec41471eeaa9cb3ee9d5c85ee936416ee5ea42fee5d2287ed970a8cecdf4bdaecd6a87fec4e636d
  | 7, 17 => 0xffdf9f6affb09ff9ff6babe3ff68985bff5e4a71ff5593b2feeafb53fed01455feb90c99fe955d54fe6a0aaffe2b9167fe2600bafdde9c9bfd9364acfd5aec58fd3b8b21fd1e2335fcef2995fcd99326fcce6949fc38c45cfc09642efb97cd91
  | 8, 0 => 0x18d249fc1884162218668b0217d0b1b817beeb9217483212172f8364165c071915ecdf7b143b447a13f18257139e092c1398ef5013172ba7127e0843121250461207000811aa665d100ddd370fd78a7a0f5790440f3ad1d20f2555520f0eb80d0e6e27760e5a47ce0e0815b50dd52f760dcb36fc0cf90b1c0c96cc030c773f860bb540450adca4e30abeb7b10ab35a530a7b81a90a7084620a6e173a0a4627ff0a39349c0a332f510a2c1565088e2d4807db97c8074f616d06f85203069910f8068a0226068504fc05dedabf053879fc048b09aa0449746d034fb32f030b9f2e02b2e7c002aad2c5029f3d0301dbcf0800e34df100ddf2a30028e6e600274461
  | 8, 1 => 0x342fa729340a2dc333fa8a6f321af59831cf51d531b98c5b31a90883316d48f4313616a9304d10ac2f2a78582f0cf3a02efb36e42ee480802e5ad0f42d964cd22d616a342d194d4a2c76797b2b7606152b44983c2adb030f2a709c152a4383fa2a03bd0c29c1469029ad3a94298a64c92946da27292cd5a028f77bf628c7ba93285ea28a27fb74ab2770017727335ae82629e4ba25c7729b2592bbe8254a64ef24ebbc022406283b2386ef3923511c7e22e9472922cbe4a522a83ace224ab55921bca9591f6c42e51f598dcd1f521a9e1dedaf2f1da0ad9c1d48f2521c4f9d401bfa5e071b7a5e6c1b23c1681afe2ed51aea0a4d1a19358c19f1e19918f69717
  | 8, 2 => 0x4c976bcf4c197ce34beff0934b8bd0864b68370a4b4f885c4b1a6c944a46c813498803884982a83a48729a8747fa03ff47aa86504719203d465f8381460f732745c4a49d455186bb4518904744bce07c43007ac44273a13c423aaae841ce8a6741063c8740fbaa51407127ea404f1c0b3ff68f7c3f22939f3ef803273ebff62d3e95daab3e26646d3e110dca3dd234a33d79f0be3d5b38783d421e443ceb48163c82caf53bef7fd43b6203c23ac240543a909cad3a5d6d8d3a4adc8f39b5888338066d9637839df3375cae6737599ab236b8da2f3681c02036703f89360b263135a63ddb357b370535758c3a353ad8eb351f28e73517af4534f2412834b61b21
  | 8, 3 => 0x687be4eb686b79bd67c38335679d2e7c6718f764670c27f9668492776673a3f365a07173659bd6d4658d4dec650d018564f452d764bf7039640b0b2163e0daa3632cf89862f571bb611f4c956119ebcc610b409960e283725f0070025ec4e5225d9313835d2578a05d16d8ca5c99a7b05c83f2055c2fe5c95b8e454f5b642e405abc8ed05aaf22835aabb59f59e10fc759d44cdb59ae2624596d8794583fe4dd57fc45db57b36da457273c375709eed657071c3856f6dacc5679e50d563eb45255802c5955432b30547a381d53af9a6d520cb6185169f3c25146eedb508cd7fe4fb656414f47666b4f3dc68f4f2eb7bd4f23b3f54ee79c974eca5aec4ddd2f93
  | 8, 4 => 0x8245fc6c80bf2f298059a252800163fe7fd0a08c7f3218677e66cd0b7e22d36f7e1902957ddf8e827d7af2fe7cd1c3137c5139427b4906297b0410d47a74076c7a73dcc57a72d5957a32246e79eed83c79eac4a4796de2c778e8b0d577e7dc9d77e702e177cf2def77b1a93777666fac7703944876c6f065768099a47610422375a3384475846a72758352767433b9e77432ac4a74202eff741b9d7c7404923073f2d57473c806ee72de8bd97265fc27724be98d723112c271e3484c716e180b6ff842d26fe334a96f18262b6efb5b9c6def1a866dc9ac696d9071996d0443e06caaddd26c3fb0cc6c2af9786c21c35c6be59fe46ad2bbe8698745fb696c7d4d
  | 8, 5 => 0x9f796eda9f7083209f665d639eb37de09eb0b8559e6b37349e57715f9d9b0b2d9d7dd3be9d1eedb49cf9dcd99c8387569be8037b9b3bcf879af4a6149a24df759a1f044199ef25fd98cdf0cd98a02c33980b9786972cc7c8971b0b0c971576b396c7ac3d95cf9faa9575775e94964da392239134920cf37f916cbbed913f15cc9117501e90bdf752904481bd8fac9e2b8f9deae28f532f108d8d8c8c8d6196138ca131358c564a1f8bd5dd3d8b44b64e8af104c38aebb8cd8ac9c9408abc432d896abc1d891d8b73890870db89002969887d9a7e87b9792f878f7c00866a8faf863dcb3485d2e5c4852a6cca85096e75847d64f584515c62835820f58269d182
  | 8, 6 => 0xbf6ba5fcbeb27013beaa9bedbe46a967be3cff8dbde04f65bda79e73bd29a123bca947c7bc493651bbe65413bb314856ba6412eaba5dd02cba193071ba0d321fb94a71c2b91fb8a3b917cd8fb8fca74cb8d96746b7304f88b6b87180b5f3d32ab2fefee4b1902a73b12b8a76b1209a82b0ba412eafe6373aafb0dd90af18598aaec60e88ae13f666ade478c5adba9d43ac905a35ac6a2aeaac36fad4ac0707d9ac03c689abd1ae2faae6729eaa3c91dea9dcb0daa9c4022ca9a9ef92a9873909a873edcca854886da8249728a787170ba7325707a6762c30a5131d6fa4df6420a443ceb6a408e3d7a381d7eaa34944c9a2bcd0bba250b03aa230c1ed9fe86e8d
  | 8, 7 => 0xdcdb46dbdc6d9039dc400327dadfddefda3e4308d9ce1a0cd9ab3204d8a178c2d8a058a1d886ad6cd85ec19bd85153c2d702bf77d6d774dfd6069045d4faffb6d4f91132d4a43cbbd4029aa7d3261dd9d2ffd68cd2ef3c3dd14d2c02d12c9509d0a58c92d0a04b2cd0198869cfa4cb5dcf2bfc21cf1e1ca8ce8acdcdce791111cd8669b3cd75390ecd221a8ccd087d4bccf611f9ccaea0ebcbf453a8cb4cccc0cb0bf4d2cad798a1caada87dc9819739c88e04d1c8755623c8281008c78ef939c6b13515c6961c3bc5abd254c57678aac541960cc401c7bcc3c94e1ec3951c46c35c2706c31a71ffc28895cfc249bed2c1c961a3c1a17268c18d666cc174ce48
  | 8, 8 => 0xfe02d276fdcbb131fd7c02acfc481500fbfa4a8afb8c9ad2fb7f6cb6f7e6f7f4f7e43a7df7cc7253f6b1a46cf5fca222f589f083f4ea3e47f4d53b27f4a87c20f2d2750bf1c13b9ff16dda4df110d2ecf0ed0e96f0cb414af0c94cbff09d6ea6f02010b5ef86a911ef56e089ee2ab061ed235708ec49cb77ec02065ceb5d2db6ea1cb7a9e9ece1f0e955a311e90c618ae7b46f4be75a5974e7484ecae6dd75bfe646e807e642a797e5ca1755e5b9d19ce5427ecae4f1973be48b24f7e2b31bb3e293db94e1daa23be10884fde052c65fdfd17d5fdfb9ecf3df3590d5de745541
  | 9, 0 => 0xfbb07c3ffb97cd91d292fa8ecbc2a3a1c439c78cbe137c31b2f317faac905a35a31aba40a11191f49222e7707b9511f56aa615616992b6f763e0daa35c4f4d0e5c19f364586cdc5d475dbbe83dd5d1c12eaf1240227957f715d5932113753dcd
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x154210030000108601093000000041114201001084000a3000010840006300000164210030000108400543000011c0649430000108069003000010d42100300000004311420100000058c0200000dc16500300000004210020000000421042010010942100300001004505430000108450543000000030054200001cc45514300001c8405003000000043108200001000690830000059421003000010c6510d300001c542100300420c43610040076508400544008650045054400381d940054400001086010c300420dc16500400
  | 1 => 0x434c020000108401143000010542100300000d94210030000108310c03000000030012200000d542100300000003000e2000009542100300000414210030000000300062000010831100300000c4400c0300000004211420100000304c02000010142100300001c4304c0300000c1310c030000081310c0300000c43001230000000610c1201001c142100300001c8354d4300001d940054300001084001430000000310c02000011c2048030000000460c020000000310d42000000000000002001084000e3000011c354d4300
  | 2 => 0x610100000009142000000000081101000000180e200001d542100300000003000a2000000000000000000c8650c930000108655003000010815500300000dc2549430000016310c0300000c4068c030000000420c0200000c430014300000c4460c03000010865105300001d94210030000000451042010010836100300000c43000a300000006010c2000010c420c4300001086010530000099421003000010865100300000c142100300001cc41508300000c436100300000814210030000115421003000010816500300
  | 3 => 0x181220000000401142000000020480200000006211520000000400c0200000004350c200000000640e200000004341220000000355002000000045054200000000000000100000354d4200000004000e20000000324c82000000061115200000001640e2000000042412200000000580a200000000000e1010000042114200000000000e1000000000104101000000000a101000000291420000000038142000000000016101000000011410100000400062000000060095200000004140a200000000285420000000000c1101
  | 4 => 0x614162000000000812200000000000a1000000005414200000000281220000000404062000000006412200000000580220000000460812000000061508200000006010d20000000460d520000000455142000000000016100000003100a200000000580e2000000040500200000000381220000000460152000000006494200000003601520000000008542000000016500200000003100220000000038542000000060115200000000010810100000058062000000040012200000000010c10100000621012000000042002200
  | 5 => 0x58c4200000003100e200000003040a2000000025406200000006010920000000631152000000005908200000004200e20000000620d52000000026412200000003040220000000654022000000004814200000003600620000000425082000000042054200000002040a200000004540a20000000420062000000062105200000000001210100000260152000000020402200000004540220000000600d5200000004040e200000004600a20000000054122000000005914200000004000a20000000650062000000005905200
  | 6 => 0x4005420000000000c410100000430c42000000031100200000003540e20000000601052000000030454200000004041220000000300d420000000460952000000000108100000006540e20000000058812000000005915200000003540620000000420c4200000006210d200000000001210000000000c4100000002045420000000454542000000005812200000006510d200000002540e20000000400022000000004854200000001040e20000000631052000000041500200000003650020000000058542000000042055200
  | 7 => 0x35412200000000080e2000000001914200000004350820000000424c420000000265002000000036095200000000080620000000651002000000006900200000006500a20000000254942000000030500200000003640a20000000254122000000000002100000000280e200000000600a2000000010412200000002050020000000455002000000031012200000000180a20000000460022000000042012200000000080a200000006510520000000655082000000005900200000000690820000000058c12000000036041200
  | 8 => 0x491420000000304062000000041412200000002040e200000004540e20000000605082000000005855200000004600e200000006041620000000204062000000045406200000003101420000000000c9100000006500e200000004201420000000000c010000000360022000000031015200000006540a2000000042015200000004640e200000000600e200000004200a20000000361002000000000094100000001540a20000000460c920000000039142000000015402200000004140e20000000434c42000000046402200
  | 9 => 0x814200000000590920000000434542000000030412200000000540a200000004245420000000254c4200000001640a200000000540220000000255082000000065500200000002041220000000454122000000042041200000000640a200000004340a20000000610d52000000000080100000004240a200000004340220000000000d410000000068c020000000404c420000000155002000000042402200000004050820000000160152000000061095200000004640a2000000030014200000003040e20000000600c5200
  | 10 => 0x254542000000042406200000003540a2000000035402200000002640e20000000154122000000005901200000002540a20000000404542000000040014200000001040a2000000025402200000003111420000000104022000000005500200000004040a2000000005814200000001540e200000004040220000000150142000000043500200000000581520000000425002000000005454200000000010c10000000354c420000000650c92000000002814200000006110d2000000035508200000000590d2000000041508200
  | 11 => 0x10010000000000851000000000055100000000005410000000000c810000000000d510000000001011000000000006100000000181420000000414022000000025500200000000540e200000001050020000000204c0200000006441620000000058d5200000000540620000000600c920000000610c120000000304c4200000003545420000000305082000000065412200000004340e20000000204c420000000454c4200000000589520000000205082000000045508200000004240e20000000058412000000043406200
  | 12 => 0xc5100000000008110000000000141000000000105100000000004110000000000c11000000000015100000000010d1000000000095100000000011410000000001091000000000115100
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 52 (i % 32)
def CV : Nat → Nat → Nat
  | 5, 0 => 0x140000000000803000080602000000200
  | 6, 0 => 0x1188842200f8783a0c0e06c34190c05c2c150a04c24110803c1c0d0602c1408048200e06
  | 6, 1 => 0x188c05e1b17024121a16860422b0c8b056131504c5217058a022210c09c4c0c128444811
  | 6, 2 => 0x158bc0c0b048e41c21088c83620060e06e251b0386a340984c2e28038cc4a0b19084101e
  | 6, 3 => 0x1a0ac260709078243f088f87a3c1d8204a1e10884121b070e86418088940e06078202608
  | 6, 4 => 0x2504c923424030260f1591c8c0e0b8780c45089107407218606442208205632200681219
  | 6, 5 => 0x2a868422b0c86c160f0887468540c04c0c53158ac260b13080a451079409e4e26930404b
  | 6, 6 => 0x2a8743408100a432150e96c185a0882456592c0ac24570b83c5634098204006039583c25
  | 7, 0 => 0x391a8e270379b8be6536974d86b351a4b26833998ca642c98cc4612c8c4c05f2c978ba5c
  | 7, 1 => 0x32a1d1087430490a8441a090259401fcfc7d3e164b27b2c9e8f278301dcec753a9d0e670
  | 7, 2 => 0x4d265309730a58f860349652a9449a49209148224da59479651c8d4622c3a70451c11211
  | 7, 3 => 0x3b1a8fc8e53a6cdaa613294b8a40928d4475509b8ca595027d3c9d08a71046a431d9367f
  | 7, 4 => 0x36ac44cb03c96504592c9d55eae4e1915a6618a2cb2813018d2eac2caad4a59552a4e8a8
  | 7, 5 => 0x5faf97abc2ca5106bb4f964cc595d2e538735c2dd3273429d56cab5aa3968653aa4d66b2
  | 7, 6 => 0x36aecb285401f8b2592c9d592c863b18d47e0904912c551310e0c3611d4ea8960b00f412
  | 7, 7 => 0x3fa5cc0d4092d926d369245a275303419ece09164be6a6699998cb44288b282652ad1c96
  | 7, 8 => 0x55354e893471d5c2e06f9d4b2de0917dbadc6db68242b3ab65b0d708b59aac43a964b260
  | 7, 9 => 0x71ba84c126f2184cde74a65608374165cee642949be65729f1c8892cb8cb2632ca15c4de
  | 7, 10 => 0x713114e9978b25b4974b0497e60783bdac9d773b5289f2c964fc6536b69d88d5cbad3289
  | 7, 11 => 0x7d9adf4b77ca2956956aa1562f87bb3d04762cbd976f57a17024752e2054ae579bc8eaf0
  | 7, 12 => 0x3ac15c05936c1206dd6e369426e6b3be04593ab94b2590940600ff4c185fcb67ebf0b2e9
  | 7, 13 => 0x2cc2ceae630200fce53604a145984ab4626d45b78b226354220e7056418b212159814eb1
  | 7, 14 => 0x351e9262b422f922592c9f61c853ac34ca8d4e2e16e594dad9110c529c8b2b255b3922e8
  | 7, 15 => 0x8a97d025d8a256261248215707536a3d1912889c0247544b78b310561fd44c143c3ce082
  | 7, 16 => 0x8a49609b8e9694b1c3ac6e34f935228d2dc31a7d3d194c8295474473d11c128c45d7d16
  | 7, 17 => 0x92ad62bf91c8a43207037ceaea4a27ceaa13719172243aa650ae76b1d5571f8f2604c61
  | 7, 18 => 0x9164b2bb2cb9de12742c995a314599056e35d1ccd6c4712b1c4f02c9952a5953a3e4b24
  | 7, 19 => 0x4b33a60ab3a9657c593a9665f2e330498c9c5c1d56e0d96cb2572a5b164e6ea94ca16485
  | 7, 20 => 0x2ccd6693399399f0cf18965ec597a20912dd6e341b53109225441208b0594c90a248f4b6
  | 7, 21 => 0x349f025109f4f5ded69e1aa765f2ebc1d13a7f165cd3972ce26e594eba424f99b234ea59
  | 7, 22 => 0x73965034634d14d8de41bbe88e34696686e2a10ad125f7f0acdb413521a80e09fb7d0685
  | 7, 23 => 0x6f1653c5da4164dc842e1a82459a39f4b23245224565975048b2614499424a2392652e96
  | 7, 24 => 0x539b122de7a164cd4b2ca54b2ce48284dc59479a4b29b2cd2918853852592874c1852c76
  | 7, 25 => 0x4ca94e0d774965bf4f568c516707c9d53e594f17d594e3ad34b25d4396620f867d30b2f6
  | 7, 26 => 0x58af904595f200fc5977a88c89c492e16eb85b165c65d2c9c0ccb27f1a536593499aa090
  | 7, 27 => 0x6a9b1266a42a451859a9199948235214d8116704912ba39a8a805960a22a2aa631e824bb
  | 7, 28 => 0x3a8e0b29630211ec752c965bc7d411a8b27336d618d57ab554fe721a9d5aa792cd52a675
  | 7, 29 => 0x6fac2b95b34a54b35a48164b2d00923cea8c38199ac632f9755459439d192ca431991d59
  | 7, 30 => 0x929ec0750957cb29b0939d7ea53aa513f5e2c965c6b9aea7d329e7120d567542899c07d
  | 7, 31 => 0x4a0aed01258d9d0c59b3440bebb2ea0cd48f88594c8753e592c6592cd88cb612c965d4c4
  | 7, 32 => 0x2cbe19f6db6045ed6b4caacccf44bba56c963a966d4853a9a51aba39a0ad2de44975ccc9
  | 7, 33 => 0x2cb2ae612b93f8ec967f5c504ef2e3a424ba2cdc1badc631d5b56f7c8e8ea8fb7164b212
  | 7, 34 => 0x493a0b2e62c846ef7636b79cad035164b2ef31bbcb2756e5d6e859
  | 8, 0 => 0xbe602f6ce35c41246b785fefd7c3abc2fa6b4edf0ea59bc1d4eb7bbd3c2f26b2cde28e69
  | 8, 1 => 0x35982f89d36a15aa75332ade184c05e30782bfa74eb7966964ea6b2edfcea59781d70292
  | 8, 2 => 0x8824925854ede4eace2cde2f9474ec4ceaf03ab393b7f3ae1efe9295bc0eb862c9819b85
  | 8, 3 => 0x66a4af46b66e2620d5be1d6fed5c0e20ea92781d65d133ade99d85839aef8593ab399c6a
  | 8, 4 => 0x3ae190a752c9d53b883aa4b158a359d6fe59be338b389bfb555666c1a74b25949338ea75
  | 8, 5 => 0x36e1efb782fbc0ba852cde19d7fbd1d7137dc59d4b2593ab5701102c9d6fe6b3acacb26a
  | 8, 6 => 0x36d1eff7f3a9d5aace3a9aceb82781d4b275c21ad3a6bc41d4d675bd9a4d69dbf61afe59
  | 8, 7 => 0x2c9d62675c1276f0593ab55e066493c0ea5978214d675be1659d842cde4c14732b350b78
  | 8, 8 => 0xc1e18b3783ae12fed5c09d6f66bbf17cbb2e671d6fb07671d4b383bc1af0ad53ade8ea9d
  | 8, 9 => 0x349af145967248bf872e964ea92c4df2f0cd3aa77046bc0aaef86a6adfdaa75c43365669
  | 8, 10 => 0x673c1257f67615e05935964cd2e6744ceb8bc462ceacd49357017f6ab790a752c9659a75
  | 8, 11 => 0xc4b38ea82351d4ea9d55a75aa75be1d4d2753ab34eace33357025f2e9653b2e83dfd3b7f
  | 8, 12 => 0x2c9d716d5bc628c0f04ebc0d57b369aefc593aa49e075495f4ea753ade3157cc0442f587
  | 8, 13 => 0x66b54b3784edf2f2696a9d6f1473abc2fb7f2f9d7085d3a9d4eb783ae08ea59332753a59
  | 8, 14 => 0xc1a48b2f02c9d65cf0c1165250755b390a75c29652492781acea6ac361ceb13491aef8cd
  | 8, 15 => 0x36b37098abc165aa5934dfceb7f95e270c594edfd2507301999a75369d6f8754ede5ab81
  | 8, 16 => 0x671d556d535b38d67566e22fc9dc0356217fbc61cd49dc5a48eace66bc2f8ce6ac40c059
  | 8, 17 => 0x9597daa5f2eaad24ce305fd3a75369acb29d785ff0659669d5e092
  | 9, 0 => 0x3a964b2592c964b2752c964b2592c9d4b2592c964ea593a9d4b259
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 12 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_126 roots_126 9 s ws hint
  | 1 => checkCutEntry dom_123 roots_123 8 s ws hint
  | 2 => checkCutEntry dom_122 roots_122 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 9 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_127 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_126 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_123 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_122 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_127 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_127 goalM u ys) : RunD dom_127 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_127 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 6 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 6 0 = true)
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
private theorem z5_64 : ∀ i, 64 ≤ i → i < 78 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 14 64 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 78 → Z 5 i = true := (range_split (range_split z5_0 z5_16) (range_split z5_32 (range_split z5_48 z5_64)))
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
private theorem z6_688 : ∀ i, 688 ≤ i → i < 703 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 15 688 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 703 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 (range_split z6_48 z6_64))) (range_split (range_split z6_80 (range_split z6_96 z6_112)) (range_split z6_128 (range_split z6_144 z6_160)))) (range_split (range_split (range_split z6_176 z6_192) (range_split z6_208 (range_split z6_224 z6_240))) (range_split (range_split z6_256 (range_split z6_272 z6_288)) (range_split z6_304 (range_split z6_320 z6_336))))) (range_split (range_split (range_split (range_split z6_352 z6_368) (range_split z6_384 (range_split z6_400 z6_416))) (range_split (range_split z6_432 (range_split z6_448 z6_464)) (range_split z6_480 (range_split z6_496 z6_512)))) (range_split (range_split (range_split z6_528 z6_544) (range_split z6_560 (range_split z6_576 z6_592))) (range_split (range_split z6_608 (range_split z6_624 z6_640)) (range_split z6_656 (range_split z6_672 z6_688))))))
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
private theorem z7_1936 : ∀ i, 1936 ≤ i → i < 1952 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1936 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1952 : ∀ i, 1952 ≤ i → i < 1968 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1952 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1968 : ∀ i, 1968 ≤ i → i < 1984 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1968 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1984 : ∀ i, 1984 ≤ i → i < 2000 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1984 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2000 : ∀ i, 2000 ≤ i → i < 2016 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2000 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2016 : ∀ i, 2016 ≤ i → i < 2032 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2016 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2032 : ∀ i, 2032 ≤ i → i < 2041 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 9 2032 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 2041 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 z7_48)) (range_split (range_split z7_64 z7_80) (range_split z7_96 z7_112))) (range_split (range_split (range_split z7_128 z7_144) (range_split z7_160 z7_176)) (range_split (range_split z7_192 z7_208) (range_split z7_224 z7_240)))) (range_split (range_split (range_split (range_split z7_256 z7_272) (range_split z7_288 z7_304)) (range_split (range_split z7_320 z7_336) (range_split z7_352 z7_368))) (range_split (range_split (range_split z7_384 z7_400) (range_split z7_416 z7_432)) (range_split (range_split z7_448 z7_464) (range_split z7_480 z7_496))))) (range_split (range_split (range_split (range_split (range_split z7_512 z7_528) (range_split z7_544 z7_560)) (range_split (range_split z7_576 z7_592) (range_split z7_608 z7_624))) (range_split (range_split (range_split z7_640 z7_656) (range_split z7_672 z7_688)) (range_split (range_split z7_704 z7_720) (range_split z7_736 z7_752)))) (range_split (range_split (range_split (range_split z7_768 z7_784) (range_split z7_800 z7_816)) (range_split (range_split z7_832 z7_848) (range_split z7_864 z7_880))) (range_split (range_split (range_split z7_896 z7_912) (range_split z7_928 z7_944)) (range_split (range_split z7_960 z7_976) (range_split z7_992 z7_1008)))))) (range_split (range_split (range_split (range_split (range_split (range_split z7_1024 z7_1040) (range_split z7_1056 z7_1072)) (range_split (range_split z7_1088 z7_1104) (range_split z7_1120 z7_1136))) (range_split (range_split (range_split z7_1152 z7_1168) (range_split z7_1184 z7_1200)) (range_split (range_split z7_1216 z7_1232) (range_split z7_1248 z7_1264)))) (range_split (range_split (range_split (range_split z7_1280 z7_1296) (range_split z7_1312 z7_1328)) (range_split (range_split z7_1344 z7_1360) (range_split z7_1376 z7_1392))) (range_split (range_split (range_split z7_1408 z7_1424) (range_split z7_1440 z7_1456)) (range_split (range_split z7_1472 z7_1488) (range_split z7_1504 z7_1520))))) (range_split (range_split (range_split (range_split (range_split z7_1536 z7_1552) (range_split z7_1568 z7_1584)) (range_split (range_split z7_1600 z7_1616) (range_split z7_1632 z7_1648))) (range_split (range_split (range_split z7_1664 z7_1680) (range_split z7_1696 z7_1712)) (range_split (range_split z7_1728 z7_1744) (range_split z7_1760 z7_1776)))) (range_split (range_split (range_split (range_split z7_1792 z7_1808) (range_split z7_1824 z7_1840)) (range_split (range_split z7_1856 z7_1872) (range_split z7_1888 z7_1904))) (range_split (range_split (range_split z7_1920 z7_1936) (range_split z7_1952 z7_1968)) (range_split (range_split z7_1984 z7_2000) (range_split z7_2016 z7_2032)))))))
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
private theorem z8_832 : ∀ i, 832 ≤ i → i < 843 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 11 832 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 843 → Z 8 i = true := (range_split (range_split (range_split (range_split (range_split z8_0 (range_split z8_16 z8_32)) (range_split z8_48 (range_split z8_64 z8_80))) (range_split (range_split z8_96 (range_split z8_112 z8_128)) (range_split (range_split z8_144 z8_160) (range_split z8_176 z8_192)))) (range_split (range_split (range_split z8_208 (range_split z8_224 z8_240)) (range_split z8_256 (range_split z8_272 z8_288))) (range_split (range_split z8_304 (range_split z8_320 z8_336)) (range_split (range_split z8_352 z8_368) (range_split z8_384 z8_400))))) (range_split (range_split (range_split (range_split z8_416 (range_split z8_432 z8_448)) (range_split z8_464 (range_split z8_480 z8_496))) (range_split (range_split z8_512 (range_split z8_528 z8_544)) (range_split (range_split z8_560 z8_576) (range_split z8_592 z8_608)))) (range_split (range_split (range_split z8_624 (range_split z8_640 z8_656)) (range_split (range_split z8_672 z8_688) (range_split z8_704 z8_720))) (range_split (range_split z8_736 (range_split z8_752 z8_768)) (range_split (range_split z8_784 z8_800) (range_split z8_816 z8_832))))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 32 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_32 : ∀ i, 32 ≤ i → i < 42 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 10 32 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 42 → Z 9 i = true := (range_split z9_0 (range_split z9_16 z9_32))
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

def target (x : Fin 7 → Bool) : Bool := (340266780597549901837298581397120745472 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [3, 5]⟩, ⟨.and, [2, 4]⟩, ⟨.or, [7, 8]⟩, ⟨.and, [6, 9]⟩, ⟨.or, [6, 3]⟩, ⟨.and, [4, 11]⟩, ⟨.and, [0, 6]⟩, ⟨.or, [12, 13]⟩, ⟨.and, [5, 14]⟩, ⟨.and, [1, 15]⟩, ⟨.or, [10, 16]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_102087__k11_aux

theorem PEqualNP.Outside.V_meta_102087__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340266780597549901837298581397120745472 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340266780597549901837298581397120745472 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_102087__k11_aux.upper, PEqualNP.Outside.V_meta_102087__k11_aux.lower⟩
