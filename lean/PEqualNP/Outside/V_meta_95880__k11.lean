import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_95880__k11_aux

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

def dom_31 : Nat := 0xffffffff
def goal_31 : Nat := 0x757777707577777075777770757777707577777075777770757777707577777
def roots_31 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_61 : Nat := 0x3333333333333333
def goal_61 : Nat := 0xf5f5f5f0f5fffff0f5f5f5f0f5fffff0f5f5f5f0f5fffff0f5f5f5f0f5fffff
def roots_61 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_93 : Nat := 0x333333330000000033333333
def goal_93 : Nat := 0xf5f0fff0f5f0fff0f5fffff0f5fffff0f5f0fff0f5f0fff0f5fffff0f5fffff
def roots_93 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0x357575707577777035757570757777703575757075777770357575707577777
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_95 : Nat := 0xffffffff00000000ffffffff
def goal_95 : Nat := 0x757077707570777075777770757777707570777075707770757777707577777
def roots_95 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_111 : Nat := 0xffff0000ffff0000ffff0000ffff
def goal_111 : Nat := 0x357035707770777575757577777777703570357077707775757575777777777
def roots_111 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_125 : Nat := 0x33333333333333333333333333333333
def goal_125 : Nat := 0xf5f0f5f0f5f0fff0f5f5f5f0f5fffff0f5f0f5f0f5f0fff0f5f5f5f0f5fffff
def roots_125 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0x357035707570777035757570757777703570357075707770357575707577777
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_31
def pairsG : List (Nat × Nat) := [(3, 1), (3, 2), (7, 5), (21, 5), (7, 6), (11, 9), (11, 10), (28, 12), (15, 13), (29, 13), (15, 14), (30, 14), (19, 17), (21, 17), (19, 18), (21, 20), (28, 20), (23, 22), (30, 22), (28, 24), (27, 25), (29, 25), (27, 26), (30, 26)]
def r1sG : List Nat := [3, 3, 7, 21, 7, 11, 11, 28, 15, 29, 15, 30, 19, 21, 19, 21, 28, 23, 30, 28, 27, 29, 27, 30]
def r2sG : List Nat := [1, 2, 5, 5, 6, 9, 10, 12, 13, 13, 14, 14, 17, 17, 18, 20, 20, 22, 22, 24, 25, 25, 26, 26]
def mpG : Nat := 0xffffff
def pool6G : List Nat := [16557350650113]
def xsM : List Nat := roots_31.map (· &&& dom_31)
def goalM : Nat := goal_31 &&& dom_31
def NN : Nat → Nat
  | 4 => 1
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x36dd1a13
  | 5, 0 => 0x1f16380d
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffff0000f0f0f0f0ff00ff00f0f00000ccccccccaaaaaaaa
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x6884
  | 5, 0, 0 => 0x57085
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 16
  | 5 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 32 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfffa88afaf9cfd0fe0afaa88d65d7772f77f
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfff000078f9cf80fe0078000c64c5230332d
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 24 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 24 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_31 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_31 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_31 == dom_31) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_31 goalM u ys) : RunD dom_31 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_31 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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

namespace S_61
def pairsG : List (Nat × Nat) := [(21, 5), (37, 5), (28, 12), (29, 13), (45, 13), (21, 17), (21, 20), (28, 20), (28, 24), (29, 25), (37, 33), (37, 36), (45, 41), (45, 44), (60, 44), (53, 49), (53, 52), (60, 52), (60, 56), (61, 57)]
def r1sG : List Nat := [21, 37, 28, 29, 45, 21, 21, 28, 28, 29, 37, 37, 45, 45, 60, 53, 53, 60, 60, 61]
def r2sG : List Nat := [5, 5, 12, 13, 13, 17, 20, 20, 24, 25, 33, 36, 41, 44, 44, 49, 52, 52, 56, 57]
def mpG : Nat := 0xfffff
def pool6G : List Nat := [67333226038533]
def xsM : List Nat := roots_61.map (· &&& dom_61)
def goalM : Nat := goal_61 &&& dom_61
def NN : Nat → Nat
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x653667d8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x3333333300000000cccc0000cccc0003300330033003300c0c0c0c0c0c0c0c2222222222222222
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x46885
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 62 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xffc12fc3ede739cfffff9be7b
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffc00f83e0c731c368df8963b
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 20 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 20 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_61 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_61 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24), (0xaaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa, 15)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_61 == dom_61) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_61 goalM u ys) : RunD dom_61 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_61 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_61 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_61 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_61 roots_61 goal_61 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_61 goal_61 := by
    have h0 : isConstB dom_61 goal_61 = false := by decide +kernel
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

end S_61

theorem low_61 : Lower dom_61 roots_61 goal_61 6 := S_61.noCircuit

def isoMv_93 : List (Nat × Nat) := [(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7)]
theorem low_93 : Lower dom_93 roots_93 goal_93 6 :=
  lower_iso isoMv_93 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_61

namespace S_63
def pairsG : List (Nat × Nat) := [(3, 1), (3, 2), (7, 5), (21, 5), (37, 5), (7, 6), (11, 9), (11, 10), (28, 12), (15, 13), (29, 13), (45, 13), (15, 14), (30, 14), (19, 17), (21, 17), (19, 18), (21, 20), (28, 20), (23, 22), (30, 22), (28, 24), (27, 25), (29, 25), (27, 26), (30, 26), (58, 26), (35, 33), (37, 33), (35, 34), (37, 36), (39, 38), (43, 41), (45, 41), (43, 42), (58, 42), (45, 44), (60, 44), (47, 46), (62, 46), (51, 49), (53, 49), (51, 50), (58, 50), (53, 52), (60, 52), (55, 54), (62, 54), (58, 56), (60, 56), (59, 57), (61, 57)]
def r1sG : List Nat := [3, 3, 7, 21, 37, 7, 11, 11, 28, 15, 29, 45, 15, 30, 19, 21, 19, 21, 28, 23, 30, 28, 27, 29, 27, 30, 58, 35, 37, 35, 37, 39, 43, 45, 43, 58, 45, 60, 47, 62, 51, 53, 51, 58, 53, 60, 55, 62, 58, 60, 59, 61]
def r2sG : List Nat := [1, 2, 5, 5, 5, 6, 9, 10, 12, 13, 13, 13, 14, 14, 17, 17, 18, 20, 20, 22, 22, 24, 25, 25, 26, 26, 26, 33, 33, 34, 36, 38, 41, 41, 42, 42, 44, 44, 46, 46, 49, 49, 50, 50, 52, 52, 54, 54, 56, 56, 57, 57]
def mpG : Nat := 0xfffffffffffff
def pool6G : List Nat := [51879698563329]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 4 => 1
  | 5 => 18
  | 6 => 75
  | 7 => 34
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xcf7b56bf
  | 5, 0 => 0xfb840f01f4168701ea97df12b18dbd12a63d882fa5ee940e9a58a624808067766eb78dfd6e8795176489c366638fb5e131d283302e57ee222393bfa61a59990d15d62fa0094262c7
  | 6, 0 => 0xd6443990d43a869fd11892cecf352890ce1b7673cb80fd1bcad7f953ca3cd449c70cbdc8c70c5a48c2d474bfbebd2cbbbbc01f92b0b62913b03b1c5faa1ba8b3a8fc3611a30cf008a1c9ba379d44baad983d13b88c0b847c84fccbd184e5599f8061f0327c19cf5e7a98c065764d3db573ce23596ef5db1660c081b75cfc81f05c6222725931249a58bcfd2355239fa450c9f45048bfad1f48ab481b43cfd02243a4ce57419260b73e51fe3b3d7b1e3a3cc117773bcc4b8e34bd92e33387c5c43123d1e430b17a1b2e00a7792ad82ba321f40ce01e4065cd1c879ee11ae554351780280515d62fa012865704107a54a00feca8e60ae213d904e466b6031fab5e
  | 6, 1 => 0xfdf4a2a0f61649e1f57b24d7f3181916eb0c2808e7ea3437e4e004dee2a22ed1e2295a12e0e498f6d7fb8f7b
  | 7, 0 => 0xf92dd199f61649e1ee12c54deab44034e5f2c308d43a869fc68acfd0c43bc065c02871debc1d1430ba47a138b749d50ab40748eeb158ad0fb03b1c5fa42346309437159c8ff96af68f8b65ae8302b3d68061f03277cbd18269904ec95d017f515c6222723ef2c9303e51fe3b3d084ce73ba45360358f846f242a74e0196926bf17a485a0167ebc1d
  | 8, 0 => 0x69904ec9
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffffffff00000000ffaa0000ffaa0000f0a0f0a0f0a0f0a0aaaaaaaaaaaaaaaaffffffffaaaa0000ffaaaaaaffaaaaaaf0f0f0f0f0f0f0f0cccccccccccccccc
  | 0, 1 => 0xffff0000ffff0000ffaaffaa00000000ff000000ff000000fcfcccccfcfcccccfffff0f000000000ff00ff00ff00ff00f0f00000f0f00000cc88cc88cc88cc88
  | 0, 2 => 0xffa00000ffa000005555555555555555aaaa0000aaaa000000000000ffffffff0f0f0f0f0f0f0f0f0055ffff0055fffffffffffff0f000003333333333333333
  | 0, 3 => 0xffff0000fffffffff0f0fffff0f0ff00ffffff00fffff0f0a0a0f0f0a0a0a8a8a8a8a8a8a8a8ffaaffaaffaaffaa0055005500550055f0f0f0f0f0f00000
  | 0, 4 => 0xff00ff00f000f000ffffaaaaffffaaaa00ff00ff00ff00fffc00fc00fc00fc00ffffff00ffffff00ffaaff00ffaaff00fff00000fff00000aaffaaffaaffaaff
  | 0, 5 => 0xfff0fff0fff0fff0f000f000f000f00000ff000000ff0000fafafafafafafafaa0a0a0a0a0a0a0a0ff00f000ff00f000ffffffffffff0000ff00aa00ff00aa00
  | 0, 6 => 0xff00cc00ff00cc00ff00ff00ff00000000ffffff00fffffffcfc0000fcfc0000ffffccccffffcccc5500550055005500aa00aa00aa00aa00ffa0ffa0ffa0ffa0
  | 0, 7 => 0xfcfcfcfcfcfcfcfcffccffccffccffccfffffffff0f0f0f0eeeeeeeeeeeeeeeeffffffffff00ff00ffffffffccccccccffffffffaaaaaaaaffff0000f0f00000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xc20404
  | 5, 0, 0 => 0x1c6040594708101551cf148114e1810045181004514718011350cd0401147040112544d040114718111053ce140114734c04452ca240114718120451c604011471850045
  | 5, 0, 1 => 0x1cd60011475c10045
  | 6, 0, 0 => 0x1cf34101661e334100461cf88100461e128100461cf28441361cf04080461cd04900461ca0044df61de289004600718100451cf74100463da38100461cf29c00461cf28101b63da04011461cf0401196
  | 6, 0, 1 => 0x1cf34100461dd04011f63ca0044d461cf68101661cd04011561cfa810046a4734100461cf04442561cfa0100461cf9c100461cf28101661e628101561c100495f63ca04441462810047d461cf9010046
  | 6, 0, 2 => 0x1cf28059361cd04011f61cf28c04461cf04012d61cf08100461cf28159061ca04059f61cf68120461cf68100461cf18100463c100495461cf2ac02b61cf68500461cf29800461cf0044e561cf2850046
  | 6, 0, 3 => 0x1cf04013561cf28011361c628100461cad0100461cf68111061f334100461cf0405a561cf0405b261da04011f61cf34011363ca04059461cf68103161cfc0100461cfbee00461ca04011f61cf3411106
  | 6, 0, 4 => 0x1ca04441f61cf04012561cf04013261f828100461cf68011361da18100461cfdc100461cfd8100460cf28100463cd040114644f2810046
  | 7, 0, 0 => 0x1cf2ac04011c73ca04013170073da04011873ef28100470073ca04011ba1cf28100470073cd0401187ccf28100470073ca04059873ca04011371cf68a04011f91cf28100471e63ca04011c73ca04011671cf28d04011c73ca04011f7
  | 7, 0, 1 => 0xf28100451873fe2810047f473ca04011c01cf28011361cf281b8011c73ca04011571de3ca04011e91cf28100471cf281f0011c01cf2811106ec73ca04011c73ca04012570072810047d878cf28100471cf281004adc73ca0490047
  | 7, 0, 2 => 0x1cf2bf04011c01cf0401256
  | 8, 0, 0 => 0x1cf2810046
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 28
  | 5 => 34
  | 6 => 40
  | 7 => 46
  | 8 => 40
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 64 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 6 0) :: stateWires n (ids >>> 6)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xffffffc000810fffa807ffe508af2f2d2bebf3cc5757f9cbdeffffffffdcbcc18fffffffffffffaf2f2d2bebf3c5cdcdaf5972e7
  | 0, 1 => 0xfffa807ffe508ffffffc000810fa8a807f42500fffedaffff7efffffad4000810fa8ff07f43fc0af2a002bea5085cdcdaf5972e7
  | 0, 2 => 0xffaa807fea5083a8a806342100c570001cbc4080000003fff7ef50d0d2d4140c300057f8001af7ffffffebead18a323250a68d18
  | 0, 3 => 0x57f8001af7ffffad7ffff3cfa8fffff43ff7af2f2d2bebf3cc5757f9cbdefffffffffffffff0000000000000af2f2d2bead18
  | 0, 4 => 0xfa8ff06b43f00fffffffffffff05700f80bc03ffa8ff07f43fc0fffff07ffffc8fffff07ffffc8ffaa807fea508c5757f9cbdeff
  | 0, 5 => 0xffaffd7febffcaa0f202b43f0005700000bc008ef7f7fbffffff85252d08a9e3cfa8fa07f43f00fffffffffed18fa8ff07f43fc0
  | 0, 6 => 0xfa8ed07f437c0fa8ff07f42d0005757f80bdafffffa807ffe508fffedaffff7ef3a8a806342100c005701c01ec0ffaffd7febffc
  | 0, 7 => 0xffffffffffffffedffaffd7fe7ffffffebebf3cddfdfffdbfeffffffffff43fd0fffffff597af7ffffffdcbdefffffa806bea508
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffffff8000000f030007e0c000000f000003f1cc030318c0ce5dffffff8c0c000f03031fe0ce5d0f0f0c01e3f3c0cccca71930a2
  | 0, 1 => 0xfff0007ffc000f03ff18000000f000007e000000fccca71f30a2ffff0c0000000f00ff07e03fc00f000001e0000000cc07003080
  | 0, 2 => 0xf000007e000003fcfce73f31a2c030000c0c0000000007fffffff0f0f3fe1c0c30fcfff81f3fffffffff81e0000f333358e6cf5d
  | 0, 3 => 0xfff8003fffffff0c7ffff3cf00ffffe03fff0f000001e0e1c0000000000e1cf03ff1fe0ffdd0fc00e01f00220f0f0c01e0000
  | 0, 4 => 0xf00ff00003f00fff031fffce5d0ff00f81fc03f000fc07003f80fffff07ffffc0f03ff07e0ffc0ff00007fe0000cff03f8dfce7f
  | 0, 5 => 0xff0ffc7fe3ffc000f000003f000ff00001fc000cf3f3d8deff7d0000000000e1cf00f007e03f00fffffffffc000f000307e00e40
  | 0, 6 => 0xf00cc07e03080f00ff07e000000fffff81fffff0fc00071f0000fffcca7fff0a2300fc07203180c000300c00e40f00ff07e03fdc
  | 0, 7 => 0xfcfce71f3fbefccffa7f93fe2ffffff81e3f3cccfcfbfd9fefffffffffe03fc0fffffff1930a2ffffff8c0ce5dfff00001e0000
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 52 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 52 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 64 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 64 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 64 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 64 then wireAt i else 0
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
  | 5 => 2
  | 6 => 21
  | 7 => 11
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xc68a8c935fb2627c
  | 6, 0 => 0xfd76da79f9a8b337ee12c54decdb2a90e6527f1cdb2c04c2cc3c097fc060a091bd15572db9653685b749d50aacd99b9697942172902d5b0c8a7a9a9d6e13b83669904ec951b439c43c394efb1658ec560eccb740
  | 7, 0 => 0xfe971ab2f9554771c708d5a6c0a94172a0e1879562a89ff74e31041e46d9577144efaef6448b584219570811
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x12020108100
  | 6, 0 => 0x200000000008000000000200001000000000040000000000000008000000000200001000008000000000000001
  | 7, 0 => 0x200000000008000040000200000000000000040000200000
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_31 roots_31 6 s ws hint
  | 1 => checkCutEntry dom_61 roots_61 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 21 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_63 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_31 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_61 _ hc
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
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 18 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 2 16 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 18 → Z 5 i = true := (range_split z5_0 z5_16)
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
private theorem z6_64 : ∀ i, 64 ≤ i → i < 75 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 11 64 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 75 → Z 6 i = true := (range_split (range_split z6_0 z6_16) (range_split z6_32 (range_split z6_48 z6_64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 32 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_32 : ∀ i, 32 ≤ i → i < 34 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 2 32 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 34 → Z 7 i = true := (range_split z7_0 (range_split z7_16 z7_32))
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
  scr dom_63 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_63 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_63 roots_63 goal_63 9 := by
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

theorem low_63 : Lower dom_63 roots_63 goal_63 9 := S_63.noCircuit

namespace S_95
def pairsG : List (Nat × Nat) := [(3, 1), (3, 2), (7, 5), (21, 5), (7, 6), (11, 9), (11, 10), (28, 12), (76, 12), (15, 13), (29, 13), (77, 13), (15, 14), (30, 14), (78, 14), (19, 17), (21, 17), (19, 18), (21, 20), (28, 20), (23, 22), (30, 22), (28, 24), (27, 25), (29, 25), (27, 26), (30, 26), (67, 65), (67, 66), (76, 68), (71, 69), (77, 69), (85, 69), (71, 70), (78, 70), (76, 72), (75, 73), (77, 73), (75, 74), (78, 74), (83, 81), (85, 81), (83, 82), (85, 84), (92, 84), (87, 86), (94, 86), (92, 88), (91, 89), (93, 89), (91, 90), (94, 90)]
def r1sG : List Nat := [3, 3, 7, 21, 7, 11, 11, 28, 76, 15, 29, 77, 15, 30, 78, 19, 21, 19, 21, 28, 23, 30, 28, 27, 29, 27, 30, 67, 67, 76, 71, 77, 85, 71, 78, 76, 75, 77, 75, 78, 83, 85, 83, 85, 92, 87, 94, 92, 91, 93, 91, 94]
def r2sG : List Nat := [1, 2, 5, 5, 6, 9, 10, 12, 12, 13, 13, 13, 14, 14, 14, 17, 17, 18, 20, 20, 22, 22, 24, 25, 25, 26, 26, 65, 66, 68, 69, 69, 69, 70, 70, 72, 73, 73, 74, 74, 81, 81, 82, 84, 84, 86, 86, 88, 89, 89, 90, 90]
def mpG : Nat := 0xfffffffffffff
def pool6G : List Nat := [96032633454849]
def xsM : List Nat := roots_95.map (· &&& dom_95)
def goalM : Nat := goal_95 &&& dom_95
def NN : Nat → Nat
  | 5 => 3
  | 6 => 7
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x9f5bf8257349524a6f8349e5
  | 6, 0 => 0xb6d73b30981c673a755dd770674e85b750f5b8614a3b0f092045feb6
  | 7, 0 => 0xdc0183aa
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffff000000000000ffff0000ff00ff0000000000ff000000f0f0f0f000000000f0f0f0f0f0f0000000000000f0f00000f000f00000000000f000f000cccccccc00000000ccccccccaaaaaaaa00000000aaaaaaaaffffffff0000000000000000
  | 0, 1 => 0xffff000000000000ffff55555555000000005555555500ff00ff0000000000ff00ffffffffff00000000ffff00000f0f0f0f000000000f0f0f0fff00ff0000000000ff00ff00f0f0f0f000000000f0f00000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x798215765215432105
  | 6, 0, 0 => 0x9521e067952d067521c0675321069542106b7952167921a06
  | 7, 0, 0 => 0x7952106
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 24
  | 6 => 28
  | 7 => 28
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 96 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfff0107ffa488fd0fca7e86d80afaafe57d7f9cafa01057d2488ad0aca5687f80d65d65eb2f27772f73db979e7fffffff8004900
  | 0, 1 => 0xfef8005b778d08c2468618002f035817801ffffffffffed88505501a828063fd0fca7e87fe0afaafe57d6d88
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfff0007ff8000f80f807c0000007807e03c7f9c07800003c00000000000007f80c64c61632705230331c9818e2dffffff8000000
  | 0, 1 => 0xfff8007fffcfcce367e71d207f07f83f801ffffffffff8000f87f81fc38063f80f807c07fe007807e03c0000
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 52 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 52 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 15 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 15 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 15 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 15 then wireAt i else 0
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
  | 5 => 1
  | 6 => 6
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xafc29a99
  | 6, 0 => 0xfe90c564dc0183aac36b5f4ab0c8aba1a78dd66b83d52acc
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x108100
  | 6, 0 => 0x200001000008000000000000000
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_31 roots_31 6 s ws hint
  | 1 => checkCutEntry dom_93 roots_93 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 21 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_95 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_31 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_93 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_95 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_95 goalM u ys) : RunD dom_95 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_95 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 3 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 3 0 = true)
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
  scr dom_95 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_95 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_95 roots_95 goal_95 8 := by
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

theorem low_95 : Lower dom_95 roots_95 goal_95 8 := S_95.noCircuit

namespace S_111
def pairsG : List (Nat × Nat) := [(3, 1), (3, 2), (7, 5), (37, 5), (7, 6), (11, 9), (11, 10), (76, 12), (15, 13), (45, 13), (77, 13), (15, 14), (78, 14), (35, 33), (37, 33), (35, 34), (37, 36), (39, 38), (43, 41), (45, 41), (43, 42), (106, 42), (45, 44), (108, 44), (47, 46), (110, 46), (67, 65), (67, 66), (76, 68), (71, 69), (77, 69), (101, 69), (71, 70), (78, 70), (76, 72), (75, 73), (77, 73), (75, 74), (78, 74), (106, 74), (99, 97), (101, 97), (99, 98), (106, 98), (101, 100), (108, 100), (103, 102), (110, 102), (106, 104), (108, 104), (107, 105), (109, 105)]
def r1sG : List Nat := [3, 3, 7, 37, 7, 11, 11, 76, 15, 45, 77, 15, 78, 35, 37, 35, 37, 39, 43, 45, 43, 106, 45, 108, 47, 110, 67, 67, 76, 71, 77, 101, 71, 78, 76, 75, 77, 75, 78, 106, 99, 101, 99, 106, 101, 108, 103, 110, 106, 108, 107, 109]
def r2sG : List Nat := [1, 2, 5, 5, 6, 9, 10, 12, 13, 13, 13, 14, 14, 33, 33, 34, 36, 38, 41, 41, 42, 42, 44, 44, 46, 46, 65, 66, 68, 69, 69, 69, 70, 70, 72, 73, 73, 74, 74, 74, 97, 97, 98, 98, 100, 100, 102, 102, 104, 104, 105, 105]
def mpG : Nat := 0xfffffffffffff
def pool6G : List Nat := [51879698563329]
def xsM : List Nat := roots_111.map (· &&& dom_111)
def goalM : Nat := goal_111 &&& dom_111
def NN : Nat → Nat
  | 5 => 6
  | 6 => 8
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xf7f03da5e25e50b7d79446c39120d4c227ea2938268c3fea
  | 6, 0 => 0xf7f03da5b1606fc2b00286748166842f6bd497414f834f502c92a7901a971b4c
  | 7, 0 => 0x8166842f
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f00000f0f00000f0f00000f0faaaa0000aaaa0000aaaa0000aaaa3333000033330000333300003333ffff000000000000ffff00000000f0f00000f0f00000f0f00000f0f0cccc0000cccc0000cccc0000cccc5555000055550000555500005555ff000000ff000000000000000000
  | 0, 1 => 0xff000000ff000000ff000000ffff000000ff000000ff000000ff00ffff0000ffff000000000000000000000000ffff000000000000ffff00ff000000ff0000ffff0000ffff
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x432605326905843265426705436505432105
  | 6, 0, 0 => 0x4326054b365a64b321a64b326a6b3269a64b326064326ca64b267a6
  | 7, 0, 0 => 0x4b326a6
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 24
  | 6 => 28
  | 7 => 28
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 112 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x50da80c34a063c5739ed5fef7fa3214d0c94688fff8083ffe208af257f3cb5f9c5cdeb2f36b9773a8c612a01080fa8fe52a01480
  | 0, 1 => 0x5701ac03e01ffa8fe53fc1fe0ffffffea014800007f7c001df705701ad5feb7f
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf0ffc0c3ce063c0318e40c672df331cf4cd67adfff0003ffe0000f003f3c31f9c0cce30b3298523fce71bf398d2f00fc00000000
  | 0, 1 => 0xff03fc03e01ff00fc03fc1fe0ffffffc000000000fffc001fff0ff03ffffffff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 52 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 52 (i % 8)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 5 0 (NN s)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_111 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_111 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff00ff00ff00ff000000000000000000ff00ff00ff00ff00, 56)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_111 == dom_111) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_111 goalM u ys) : RunD dom_111 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_111 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
private theorem z6 : ∀ i, 0 ≤ i → i < 8 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 8 0 = true)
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
  scr dom_111 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_111 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_111 roots_111 goal_111 8 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_111 goal_111 := by
    have h0 : isConstB dom_111 goal_111 = false := by decide +kernel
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

end S_111

theorem low_111 : Lower dom_111 roots_111 goal_111 8 := S_111.noCircuit

theorem low_125 : Lower dom_125 roots_125 goal_125 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x33333333000000003333333300000000, 5, 37)] (by decide +kernel) (by decide +kernel) low_93

namespace S_127
def pairsG : List (Nat × Nat) := [(3, 1), (3, 2), (7, 5), (21, 5), (37, 5), (7, 6), (11, 9), (11, 10), (28, 12), (76, 12), (15, 13), (29, 13), (45, 13), (77, 13), (15, 14), (30, 14), (78, 14), (19, 17), (21, 17), (19, 18), (21, 20), (28, 20), (23, 22), (30, 22), (28, 24), (27, 25), (29, 25), (27, 26), (30, 26), (58, 26), (35, 33), (37, 33), (35, 34), (37, 36), (39, 38), (43, 41), (45, 41), (43, 42), (58, 42), (106, 42), (45, 44), (60, 44), (108, 44), (47, 46), (62, 46), (110, 46), (51, 49), (53, 49), (51, 50), (58, 50), (53, 52), (60, 52), (55, 54), (62, 54), (58, 56), (60, 56), (59, 57), (61, 57), (67, 65), (67, 66), (76, 68), (71, 69), (77, 69), (85, 69), (101, 69), (71, 70), (78, 70), (76, 72), (75, 73), (77, 73), (75, 74), (78, 74), (106, 74), (83, 81), (85, 81), (83, 82), (85, 84), (92, 84), (87, 86), (94, 86), (92, 88), (91, 89), (93, 89), (91, 90), (94, 90), (122, 90), (99, 97), (101, 97), (99, 98), (106, 98), (101, 100), (108, 100), (103, 102), (110, 102), (106, 104), (108, 104), (107, 105), (109, 105), (115, 113), (117, 113), (115, 114), (122, 114), (117, 116), (124, 116), (119, 118), (126, 118), (122, 120), (124, 120), (123, 121), (125, 121)]
def r1sG : List Nat := [3, 3, 7, 21, 37, 7, 11, 11, 28, 76, 15, 29, 45, 77, 15, 30, 78, 19, 21, 19, 21, 28, 23, 30, 28, 27, 29, 27, 30, 58, 35, 37, 35, 37, 39, 43, 45, 43, 58, 106, 45, 60, 108, 47, 62, 110, 51, 53, 51, 58, 53, 60, 55, 62, 58, 60, 59, 61, 67, 67, 76, 71, 77, 85, 101, 71, 78, 76, 75, 77, 75, 78, 106, 83, 85, 83, 85, 92, 87, 94, 92, 91, 93, 91, 94, 122, 99, 101, 99, 106, 101, 108, 103, 110, 106, 108, 107, 109, 115, 117, 115, 122, 117, 124, 119, 126, 122, 124, 123, 125]
def r2sG : List Nat := [1, 2, 5, 5, 5, 6, 9, 10, 12, 12, 13, 13, 13, 13, 14, 14, 14, 17, 17, 18, 20, 20, 22, 22, 24, 25, 25, 26, 26, 26, 33, 33, 34, 36, 38, 41, 41, 42, 42, 42, 44, 44, 44, 46, 46, 46, 49, 49, 50, 50, 52, 52, 54, 54, 56, 56, 57, 57, 65, 66, 68, 69, 69, 69, 69, 70, 70, 72, 73, 73, 74, 74, 74, 81, 81, 82, 84, 84, 86, 86, 88, 89, 89, 90, 90, 90, 97, 97, 98, 98, 100, 100, 102, 102, 104, 104, 105, 105, 113, 113, 114, 114, 116, 116, 118, 118, 120, 120, 121, 121]
def mpG : Nat := 0x3fffffffffffffffffffffffffff
def pool6G : List Nat := [131354981368065]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 3 => 2
  | 4 => 7
  | 5 => 24
  | 6 => 130
  | 7 => 462
  | 8 => 385
  | 9 => 32
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xe090204e3fda78e5
  | 4, 0 => 0xc6843c1ec1ccc293b594efe751530698445f26bf040e7b96034de56a
  | 5, 0 => 0xf5e1eea2f0a171a0eb0c7cb5e0f8a67ee0381052d2c2c06fcb08e9f8c651706dc5cf989fba199dc1aecd42479bb3ecb49768fc64974ba0bb927f1acf8f28ff6689b57c1e82a83a7a7410cbb46fe41bd841bb0aea2d40506924a825410a95c6d6
  | 6, 0 => 0x774b34d97496c2267453274c7435cba37433a98472cc86627293bb4e70bc07ef6c132a4e6b12603f6ab2b2c1691bff5268caae7a67e276db665be8a264cdd19962b153545cb52d155b4b2fc0594004d1591270ca55f1f0d752e09ce6514faae650faf69c502a4fda4a06928b4930ad164822a51b4672b36543022ee23f820ba53eed895f3ec8a76c39efaf0d399f4dc636b55f1e35cdc48b33a8cce330d770a330d6b87e308876ca2f0e6d822c0753bf28788fb0275e69d9269096d22573fb15256d7575249a2bf222d9e7a01fd8d8df1fbe25781ea535d21d8181e61b3acd0d18cbeca0189fb3be133958aa0a30e8490a2a7b5109af889b03eb20ac01925029
  | 6, 1 => 0xf7d0ad87f770f45ff6ce5ac1ef6949a0ef44780de9f00abee4583ef0e3c4dc0ee1786b7de0741cc8e04402ffdfd7211bdf836cd3dce24626d65edfcfd58ab504d3ba9317d164c411d0980d56cfce84edce7578adcdf20c15ccef6301ca544679c18d8179c001035dbe86de42bae5f191b629c061b2b15729b27df134b020c2b6af7a5ab7adf4fb33abb982d1aac008a3aa090661a8f2e516a8634f6ca652af39a29857b19e14ff469b46e6619859fdb39703c8a995ce797493adad4091ca7750915a94a6901154378c35f2548bb76d2f8b8dfbcc8ab266a68a6a88468809a978871dc5a084a9176e848736228320cc3b82abd88f82a0f9cd7c5e0773789e179c
  | 6, 2 => 0xffc9c699fb51b32c
  | 7, 0 => 0x258bd4d2257be84a254d36b0250cd003235cde4d2277646120a9d5a3201b7f3d1fec59ca1ec5cdd51df092531cbdc7791cbc460c1c7d3ac11c1b4f211be51b771bb2d2541b5428471aa5aeb519dea58d19a37236189aa4441827dd851776ef971771e381168978ae166030cc15568145146ac20b12f9988912c994d312b7ef731246b2cf12373fbc1092f7cb0eee0ab80e150fb00dc19b8b0dba4b770c86825f0bfe21200bf8986a0b7620ce0a43a2c80a35e04f09ec86170975d7d2094abd060932ec6306702c4b0657949e064302cb060a6a3f0493437b0418bc7804107b1403ee26b5037ac1ba037872b2025823df0257a05d0197f01b018456da00ddacaa
  | 7, 1 => 0x479cdda9464a833146163cbf46062a3a45965fd04537fad1447d7961446036eb43edfb7e43e9c5e4437aad9d4346138a434123f7429c84fe424d1e51422a4e424163bf0d4131d7c8407c8821400a96833fdd1e233f9b7e3c3e4b1ee13d69c5c33c7aba583c1464d73bf207ad3b0067963ae5085a3a9dbba639529d4537660ad5362a2fb93556b9e0346bc05c335a973e328181fc3219052f319ce85b3182aaaf30ffbe102f2ce4cc2ea2529b2e93880f2e39d5ce2df7d7e62d9f5eaf2d8393092d147ac22cc663a72c5edd722c0bc31d2bc41b672aaf75172a994cca2a30658a29f5790028e7344628ab0abf26f0bd7326eefae12650a4c8261ad7fe258e4f99
  | 7, 2 => 0x6c8a5b1b6bf038816bdbbe3f6b5e86cf6a9aa4666a31dc9469d59c8969201d3c68afb552687826b46869f0f967e71fe9676080546754b32e668c6516660b6b3d65977d3364e4a61b64b2fce3647e4f746407f08863d279b562f6f4ae62e9a1cf6284f4e4619342566171610a60d9316a60504ce85feac0205f9603775f1483fd5dfc1d035dd1ec855d81b6995cc9d68f5bf685265bf3cfaa5a968c4159ff99ab5948325b593f69f9589dbf2d57dd024e56fee7b25428944e53e2c5295375fe3f52e09ce65180ed0e5143c95d5084ad625046531d50145d9c4e5d447b4e522df04e1cfbd54deb8f024cd6719a4cbe08404b64881c4abd171449d092a147fc8b27
  | 7, 3 => 0x8d40c8638d0aed9e8c91624e8c64859f8c4fa5918c384a368b21d3018b02c9b08af8dd748976d09487e6404787624990875bae1686f331498694873c868e9052854d7a54852b067c8496e31e846045eb83d55b4e83b3d1098395fa128387904d831cc39282f132b582af60f1813648db80980f6f7fb9bcc77f480f877ede598f7e09bf007ddf8e827dc6b32f7d65569f7bfdb00e7b3f20127aff2a2e7a31278c7911f3f07907e91677e9741d77d0a0647791900277322ee87696915a758401bd7570a5497544289b749600877480cfe87473effc73812824725cb8017205036b719c77ad7197f393714dbd017097d8286f33a72b6eb8d1a76e7d88a06dc0d035
  | 7, 4 => 0xacb8afd5acab0d94ac52b293ac4250acac34a959ab5fa395a9d98de9a999d69aa89574a1a890d603a86f5cd3a852ecffa830e477a7b93994a783613da5c41861a4655b54a3341c68a2d4b0bba29e7d11a259bfcfa1e8076da15f104fa13bc272a08012299fb18ed59ef5815a9ebf4db09e77ac619df28d6e9dede79d9d7fe0ee9d1992669cdea3709b71092a9b20331f9b02a3d69a5a1d339a4a44089982f66d993a630598ca8f1098c3f1fe97d01c7997acbdb197047a5c9687521c964f252a961fefa29602e4ce95a3c70c93fe1ecf93c53f13937441ff9313eb49920424a691549cab90cc33c790c154c48ff1716e8f681c1c8e4a8ecf8e112fb38da15e9c
  | 7, 5 => 0xd45b1f47d4279df0d40d082cd3e51f19d3b885a9d3b024ebd2a0df49d1bfd57bd17678aed0d7dc28d0b02092d032a3e9cf9b1b1bcec118a2ceb9b6ddce2a00c4cd97494dcd88a925ccf20270cc537488cc162d52cb6b50e3ca9be243c68d27ddc4bb23d1c306fc89c27e8ab3c1ef4465c1b5437ec18604b2c0af06f6c0782ed0c0584cebc04b40b8c038cd43c01e00cebfc77b96bee998a2be9b0e1abe629665bda6d551bd30644abcc14c03bab069ccba403d0eba23614bb9cc710eb99abf9ab9928ce5b934e840b8bc00e9b7a1f54db73af671b607912cb55bb435b33801d5b274dfecb17be717b0a4bdffb07dc9feb07990e8b06b73f1afa095e0ad89a750
  | 7, 6 => 0xf824f7f5f7aedcd5f778a92bf75b0221f6abdb76f6393c69f5b61788f589dea6f55246cef50fedf3f4f638d7f4dc82a0f477ebd1f4736e61f417d57ff3e928d1f35e7998f2eaf353f189779af0efa983f0b53a11f0af8180f09c7637f09ba2f8ef059ad2ee5d2287edd6913fed4b5bdbec951fcaec470c6eeba35667eafa1bbceac15222ea86bbdde9930e60e7e61875e71b1331e6f19e3ce69c1567e6036a68e5f53b92e514bc35e4d793fbe4d3fea7e4cb9d88e3fe676ce1843e2ce123dac1e0466f40ddfeff31dc3e8f5edbe5464adb2d59dedb15adefdaba549bda412c30d8aaf65bd85bfd9ed83a4ea8d6e6c563d692fa7dd60f97a1d5723b89d46da0e1
  | 7, 7 => 0xffd52eb8ff15231afdcab722fd6d0455fcc303c7fc7a2c85fc699d43fbaa49f4fb763187fb3a3182fa7ade33fa6baccef9799142f85b70cf
  | 8, 0 => 0x2866c5e2284eb30426babd89263c19f425b8ea7e258b0893254a64ef24582c8422a83ace2167a44920d8266620d3f0cc209f67771f598dcd1ec5cdd51dedaf2f1d29cf891cb620801c429a3b1b7a5e6c1b5837d81afe2ed51a69146e1a53f0ab19adf713194af0fa19056fde18d249fc17cf3342166637bb14e4c638145035bd13172ba71240e4c812034bf411aa665d1121769f100673930fd78a7a0e6cd5970dcb36fc0d82bce40c5d09e50a7b81a90a39349c0a1fa6d609de22d109d68ccf08f35af2078c2302072f7f9a069910f8068a022604c063540449746d03b7b65302c61e3b029f3d0300ebb03300e490f200e34df100ddf2a300cfb35b00274461
  | 8, 1 => 0x5abc8ed05ab1743c56f6dacc56e4d51855cccda355b56957547a381d53064a7252d9dbb352c743404f47666b4f3dc68f4f23b3f54ea4dd984e37e7e94dc826234c197ce34a3e12424999d4f84982a83a4747e7a84719203d466ebc01455186bb454ab35b4291700b4210a9cf416b83fa41063c8740fbaa5140bb7374404f1c0b3fe11f963d5b38783c82caf53c5a87423c1a0eb13bfeaee53ac240543a93fdb63a2319be38e13390379bce5137839df335758c3a353ad8eb3415ef4933c6600132f7a62631cd2cc2316461b030f503c12ee480802e5ad0f42e4d59812dbc729b2d85324f2d0125432b7606152b476f6329d9da5e29bd37e2298a64c9292cd5a0
  | 8, 2 => 0x7c6652a27c0430ef7be06ce07b560a617b34b1e67b0689127a72d5957a4a86af79eac4a4796de2c779413ee27703944875b4b9f8757c98e9757993917506df3b748f851c744b2fc67433b9e773f2d574739aba4d737e3fee716e180b6ffad12e6fe334a96def1a866ddf9bf86ce1db266ccba2d86c3fb0cc6bdfc9916aad1ab56a8882436a2af34b697b8d36696c7d4d686b79bd67fd978d67f4ec4c67c3833566a00faf668492776673a3f365a3f96a658d4dec6589e6d0657e3cb1653f8376640b0b2163edca6b62d2117961c4ca0961aab76f615fcb71611f4c9560de9ed760c1d61d5fe8db155f0070025ec4e5225df314645dd1ec855c09abb45b642e40
  | 8, 3 => 0xa707e295a54897d8a4219285a2dc573ea1a54eb9a1227608a02f27be9fe86e8d9fdffdca9f665d639d4346a79cbba7049b8539029b0997579a24df7599a889eb9980045f98a02c33988a940b972a67f6971b78fa96ebd01496d0746a96bfd52d9684ea8295f6170295beaa369575775e92e0a5cc925f47ca916cbbed90bdf75290bb5efa90222cbd9016997d8f7e85b78eb3789d8d8d8c8c8cf9d90f8c564a1f8c18df7f8b44b64e8af104c38abc432d8a59084f891d8b7387d44ae686ca8c498679d8ee863e8dca8552cf1785096e7584a3647c847d64f584554d618245fc6c81a96b4a80761e008059a2527fdacc907e66cd0b7e29b6107ddf8e827c9bb9bd
  | 8, 4 => 0xd83ae811d744e4e4d7202886d6d9413cd5a17579d5785759d5459bb7d3360f72d303e22ad2ef6187d0cad57ccf7e006acf539ec1ce077de0cd12eb77cb9ed109c926dd4dc423cc4ac401c7bcc3c94e1ec35c2706c31a71ffc2838668c01f313fbffa6377bf043721beaa9bedbe46a967be3cff8dbe33af47bdadf2e6bcb2b5c1bb8c1028ba7e2584ba6412eaba5dd02cb917cd8fb91526ddb7df36a2b7bcff6cb6b87180b5f3d32ab458c049b38bd90ab1c03c6db09a4fd3b07988ffafe6373aafb0ccd5afa9f389ae13f666ad2b887fac0707d9ac040c56ac03c689ab8dad2dab8343f3aaab0016a9dcb0daa900583aa8557bcba850758ba8249728a7d6ccb2
  | 8, 5 => 0xfdcbb131fc481500fb8c9ad2fb443382fa15893bf96765a9f9305a69f7705476f5fca222f584cf2cf50052a3f4d53b27f4a87c20f4611a7ff3b5d1abf2d80fa1f1551f9cf110d2ecf0c94cbff08bbb4af052dbb8f023cf4befe3c371ec02065ceb9a0147eb6e52dfea52f08fe9c11186e98d012ee98519f3e970ad47e955a311e90c618ae85b1d81e8509b6ce815afe5e6666fb2e646e807e5b9d19ce5b3348ae4ee52bee48b24f7e39c45fae2b31bb3e2699555e1daa23be1b418c1df752a01df424ec7df333469def13f23deea97d0ded08536de821b03de2370f6de19c3cddcdb46dbdcae7700db22e5a3da3e4308d980a4dad964576dd92f797bd8a058a1
  | 8, 6 => 0xff42f187
  | 9, 0 => 0xfbb07c3ff1b3c92fddcd7784cd087d4bcbc2a3a1c56e85b2be137c31b777c4cfb398956eb2f317faac905a35a11191f49222e77085e9baae7be7163e6aa615615c4f4d0e586cdc5d4d8b8bdc4772ad2b4328eb013dd5d1c13d421e4436c21e23343d60ba30be63352eaf12402a92cbe415d59321120d0f3e11f2fca40c51f0e9
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff00ff00ff00ff00ff000000ff000000aaaaaaaaaaaa0000aaaaaaaaaaaa0000ffaaffaaffaaff00ffaaaaaaffaa0000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0cccccccc88888888cccccccc88888888ff00ff00f000f000ff000000f0000000fcfcfcfcfcfcccccfcfcfcfcfcfcccccaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
  | 0, 1 => 0xfffffffff0f0f0f0ffff0000f0f00000ff00ff00ff00ff00ff00ff00ff00ff00fffffffff0f0f0f0fffffffff0f0f0f0ffffffffaaaaaaaaffffffffaaaaaaaaf0f0f0f0f0f00000f0f0f0f0f0f00000ccccccccccccccccccccccccccccccccfffffffff0f0c0c0fffffffff0f0c0c0fcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfc
  | 0, 2 => 0xffaaffaaffaaff00ffaa0000ffaa0000ffffffffffff0000ffffffffffff0000f0f0f0f0f0f0f000f0f0f0f0f0f0f000aaaaaaaaaaaa8888aaaaaaaaaaaa8888ffffffff00000000ffffffff00000000f0f0f0f0f0f0f000f0f0f0f0f0f00000ffffffffffffffffffff0000ffff0000ff00ff00f000f000ff00ff00f000f000
  | 0, 3 => 0xf0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c0ffffffffaaaa8888ffffffffaaaa8888ffaaff88ffaaff88ffaa0000ffaa0000ffffffffc0c0c0c0ffffffffc0c0c0c0ffff0000ffff0000ffff0000ffff0000fc00fc00fc00fc00fc00fc00fc00fc00a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8ffffffffffffffff0000000000000000
  | 0, 4 => 0xf0f0f0f0f0f0f0f0f0f0a0a0f0f0a0a00ff00ff00ff00ff00ff00ff00ff00ff0ffffccccffffccccffffccccffffccccfcccfcccfcccfcccfcccccccfccccccccc33cc33cc33cc33cc33cc33cc33cc33ffaaff88ffaaff88ffaa8888ffaa8888ffffffffaa00aa00ffffffffaa000000ffaaffaaffaaffaaffaaaaaaffaaaaaa
  | 0, 5 => 0xf0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0ffffaa00ffffaa00ffffaa00ffffaa00cc88cc88cc88cc88cc888888cc888888f0f0f0f0f0f0f0f0f0f0f0f0f0f0000000ff00ff00ff00ff00ffffff00ffffffcccccccccccccccccccc8888cccc8888ffffff00ffffff00ffffff00ffffff0000000000ffffffff00000000ffffffff
  | 0, 6 => 0xffaaffaa00000000ffaaffaa00000000aa55aa55aa55aa55aa55aa55aa55aa55ff00ff00ff00ff00ff008800ff008800a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5ffffffffccccccccffffffffcccccccc55aa55aa55aa55aa55aa55aa55aa55aa00003333000033330000333300003333ffaaffaa00000000ffaaaaaa00000000
  | 0, 7 => 0xffffffccffffffccffffccccffffcccc0000ffff0000ffff0000ffff0000ffff55555555555555555555555555555555ffaaffaaffaaffaaffaa0000ffaa0000fafafafafafafafafafafafafafafafaa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0ffffffccffffffccffffffccffffffcccc88cc88cc88cc88cc88cc88cc88cc88
  | 0, 8 => 0xf00ff00ff00ff00ff00ff00ff00ff00fc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c033333333333333333333333333333333fffff000fffff000fffff000fffff000eeeeeeee00000000eeeeeeee000000000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0feeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee88888888888888888888888888888888
  | 0, 9 => 0xffff000000000000fffff0f0f000f0f0f000f0f0f000f0f0f00003030303030303030303030303030303fff0fff000000000fff0f0f000000000aa00aa00aa00aa00aa000000aa000000aa00aa00aa00aa00aa00aa00aa00aa00ffaaff88ffaaff88ffaaff88ffaaff88aaaaaa00aaaaaa00aaaaaa00aaaaaa00
  | 0, 10 => 0xff000000ff000000ff000000ffffffffffffffccccffffffffffffccccfc00fc00fc00fc00fc000000fc000000f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8ffffffff00000000ffffaaaa00000000f0a0f0a0f0a0f0a0f0a0a0a0f0a0a0a0fcfc0000fcfc0000fcfc0000fcfc0000faaafaaafaaafaaafaaaaaaafaaaaaaa
  | 0, 11 => 0xffccffccffccffccffccccccffcccccccc00cc00cc00cc00cc000000cc000000ffff5555ffff5555ffff5555ffff5555ffff8888ffff8888ffff8888ffff8888fff0fff000000000fff0fff000000000fff00000fff00000fff00000fff00000f000f000f000f000f000f000f000f000ffff0f0fffff0f0fffff0f0fffff0f0f
  | 0, 12 => 0xffffc0c0ffffc0c0ffffc0c0ffffc0c05a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5aaaaa8888aaaa8888aaaa8888aaaa8888c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3fffffffff000f000fffffffff0000000ff88ff88ff88ff88ff880000ff880000ffffffff00000000fffff0f000000000ffffffffffffff00ffffffffffff0000
  | 0, 13 => 0xf0f0f0f0f0f0f0f0f0f00000f0f00000ffaaffaaffaaff00ffaaffaaffaaff00ff88ff88ff88ff88ff888888ff888888fcfcfcfc00000000fcfcfcfc00000000cccccccccccccccccccc0000cccc000099999999999999999999999999999999ffffffff88888888ffffffff88888888ffffffffffffff00ffffffffffffff00
  | 0, 14 => 0xff00ff00ff00ff00ff00cc00ff00cc00ffffffffffffffff00ff00ff00ff00ffffaaffaaffaaffaaffaaffaaffaaffaafcfcfcfcfcfcfcfcfcfc0000fcfc0000fff0fff0fff0fff0fff0f0f0fff0f0f0f000f000f000f000f0000000f000000000ff00ff00ff00ff00ff00ff00ff00ffffffcc00ffffcc00ffffcc00ffffcc00
  | 0, 15 => 0xf0fff0fff0fff0fff0fff0fff0fff0ff00f000f000f000f000f000f000f000f0ffffffff0a0a0a0affffffff0a0a0a0affffffffffffffff00f000f000f000f0ffaa0000ffaa0000ffaa0000ffaa0000fff0fff0fff0fff0fff0fff0fff0fff0dddddddddddddddddddddddddddddddd44444444444444444444444444444444
  | 1, 0 => 0xfcf0fcf0fcf0fcf0fcf0fcf0fcf0fcf0ffccffccffccffccffccffccffccffcccc00cc00cc00cc00cc00cc00cc00cc00ff88ff88ff88ff88ff88ff88ff88ff88cfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcf0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c00000000000000000000ffff0000fffff500f500f500f500f500f500f500f500
  | 1, 1 => 0xffff0000f0f00000ffff0000f0f00000ccccccccddddddddccccccccddddddddffffffffff00ff00ffff0000ff0000000f5f0f5f0f5f0f5f0f5f0f5f0f5f0f5f0000777700007777000077770000777700000000fcfcfcfc00000000fcfcfcfcffffffffffffffff888888888888888805050505050505050505050505050505
  | 1, 2 => 0xdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdc0000ffaa0000ffaa0000ffaa0000ffaaffffffff50505050ffffffff50505050f0f0f0a0f0f0f0a0f0f0f0a0f0f0f0a0ffffffffffffffffffffaaaaffffaaaaffffffff11111111ffffffff1111111111111111111111111111111111111111fe00fe00fe00fe00fe00fe00fe00fe00
  | 1, 3 => 0x7070707070707070707070707070707ffffffffffffffffffff00ffffff00ffffff0000ffff0f0fffff0000ffff0f0fffffffffffffffff003300330033003300ff00ff0fff0fff00ff00ff0fff0fffffffffffff00ff00ffffffffff00ff00ececececececececececececececececfcccfcccfcccfcccfcccfcccfcccfccc
  | 1, 4 => 0xffffffffffffffffffff8888ffff8888ff00ff00ff00ff00ff00aa00ff00aa00aa88aa88aa88aa88aa88aa88aa88aa88ff00ff00ff00f000ff00ff00ff00f000ff0aff0aff0aff0aff0aff0aff0aff0affffffffffffffff000f000f000f000faaaaaaaaaaaaaaaaaaaa0000aaaa00000000fcfc0000fcfc0000fcfc0000fcfc
  | 1, 5 => 0xffffffff03030303ffffffff030303030fff0fff0fff0fff0fff0fff0fff0fffffff0055ffff0055ffff0055ffff0055ffffaaaaffffaaaaffffaaaaffffaaaaffffffff000f000fffffffff000f000fffffffffffffffff00aa00aa00aa00aa00fc00fc00fc00fc00fc00fc00fc00fcff00ff00fc00fc00ff00ff00fc00fc00
  | 1, 6 => 0xafafafaf00000000afafafaf00000000f0f0f0f0f0a0f0a0f0f0f0f0f0a0f0a000000000000000000000ff000000ff000f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8cff55ff55ff55ff55ff55ff55ff55ff5555005500550055005500550055005500f0e0f0e0f0e0f0e0f0e0f0e0f0e0f0e0
  | 1, 7 => 0xffffffffffffffff000000ff000000ffffff0303ffff0303ffff0303ffff03030000fff00000fff00000fff00000fff00000ffff0000f0f00000ffff0000f0f0ffffffffffffffff0000000000ff00ffffffffffffffffff0a0a0a0a0a0a0a0affccffccffccffccffcc0000ffcc000000000000fff0fff000000000fff0fff0
  | 1, 8 => 0xfff0fff0fff0fff0fff00000fff0000033223322332233223322332233223322aaa8aaa8aaa8aaa8aaa8aaa8aaa8aaa8afafafafafafafafafafafafafafafaf0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0accffccffccffccffccffccffccffccff00cc00cc00cc00cc00cc00cc00cc00ccffffffffffffffffffffccccffffcccc
  | 1, 9 => 0xff00ff00ff00ff00ff00f000ff00f000aaaaa8a8aaaaa8a8aaaaa8a8aaaaa8a8ffffffffffffffff000000000f0f0f0fffff0a0affff0a0affff0a0affff0a0affa0ffa0ffa0ffa0ffa0ffa0ffa0ffa0ff00fc00ff00fc00ff00fc00ff00fc008f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8fffffffffff00ff00ffffffffff000000
  | 1, 10 => 0xffaaffaa00000000ffaaffaa00770077007700770077007700770077ffff000fffff000fffff000fffff000f55ff55ff55ff55ff55ff55ff55ff55fff5f5f5f500000000f5f5f5f50000000000ff00ff00f000f000ff00ff00f000f000330033003300330033003300330033ff00ff00ff00ff00ff00ffffff00ffff
  | 1, 11 => 0xffffffff00cc00ccffffffff00cc00ccffffffffffffffff00cc00cc00cc00ccffffffffffffffff0055005500550055ff00ff00ff00ff00ff00ff00ff000000fffffffffffffffffffff0f0fffff0f0aaaaaaaaaa00aa00aaaaaaaaaa00aa005f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f00ff00ff00ff00ff00ff000000ff0000
  | 1, 12 => 0xccddccddccddccddccddccddccddccddf5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f550505050505050505050505050505050ff0fff0fff0fff0fff0fff0fff0fff0f0f000f000f000f000f000f000f000f00ffffffffffffffffffffffffffff0000ffffffffffffffffaaaa8888aaaa8888000f000f000f000f000f000f000f000f
  | 1, 13 => 0xeeeeeeee00000000eeeeeeeeff00ff00fa00fa00ff00ff00fa00fa00ffffffff00550055ffffffff00550055ababababababababababababababababf0fcf0fcf0fcf0fcf0fcf0fcf0fcf0fc54545454545454545454545454545454ffff00ccffff00ccffff00ccffff00cc33333333222222223333333322222222
  | 1, 14 => 0xff03ff03ff03ff03ff03ff03ff03ff03faaafaaafaaafaaafaaafaaafaaafaaaaaaaaaaaa8a8a8a8aaaaaaaaa8a8a8a80055005500550055005500550055005503ff03ff03ff03ff03ff03ff03ff03ff88ff88ff88ff88ff88ff88ff88ff88ffffffffffffffffff0303030303030303f5f50000f5f50000f5f50000f5f50000
  | 1, 15 => 0xa000a000a000a000a000a000a000a000ffffffffffffffffaaaaaaaaaaaa0000ffffffffffffffffffffff00ffffff00f0f5f0f5f0f5f0f5f0f5f0f5f0f5f0f5aaffaaffaaffaaffaaffaaffaaffaaff00aa00aa00aa00aa00aa00aa00aa00aaff00ff00ff0fff0fff00ff00ff0fff0f57575757575757575757575757575757
  | 2, 0 => 0xfffff0f0fffff0f0fffff0f0fffff0f000000000555555550000000055555555000000000f0f0f0f000000000f0f0f0fffffffffeeeeeeeeffffffffeeeeeeeefffcfffcfffcfffcfffcfffcfffcfffce0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0eecceecceecceecceecceecceecceeccf0f0f0f0a0a0a0a0f0f0f0f0a0a0a0a0
  | 2, 1 => 0xfffffffffff0fff0fffffffffff0fff0f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c0ffeeffeeffeeffeeffeeffeeffeeffee00000f0f00000f0f00000f0f00000f0fffffffaaffffffaaffffffaaffffffaaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaaaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0ffffffff0f0f0f0fffffffff0f0f0f0f
  | 2, 2 => 0xee00ee00ee00ee00ee00ee00ee00ee00ffffffffffffaaaaffffffffffffaaaaff00f000ff00f000ff00f000ff00f000fefefefefefefefefefefefefefefefeffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0ffffffffaa00aa00ffffffffaa00aa00ffffffffffccffccffffffffffccffcc22222222222222222222222222222222
  | 2, 3 => 0xff00aa00ff00aa00ff00aa00ff00aa00ffffffffffaaffaaffffffffffaaffaafffffffffafafafafffffffffafafafaff00ff00aa00aa00ff00ff00aa00aa00fffffcfcfffffcfcfffffcfcfffffcfcf0f0a0a0f0f0a0a0f0f0a0a0f0f0a0a0aaaaaaaaa0a0a0a0aaaaaaaaa0a0a0a0ffff00ffffff00ffffff00ffffff00ff
  | 2, 4 => 0xf0f0f0f0f000f000f0f0f0f0f000f000ffffffff00ff00ffffffffff00ff00fffffffffff000f000fffffffff000f0000000000000ff00ff0000000000ff00ff00005555000055550000555500005555eeaaeeaaeeaaeeaaeeaaeeaaeeaaeeaafffffafafffffafafffffafafffffafaffffffff55555555ffffffff55555555
  | 2, 5 => 0xfaf0faf0faf0faf0faf0faf0faf0faf0ffffeeeeffffeeeeffffeeeeffffeeeeaaaaa0a0aaaaa0a0aaaaa0a0aaaaa0a030303030303030303030303030303030ffffa0a0ffffa0a0ffffa0a0ffffa0a033003300330033003300330033003300fffffff0fffffff0fffffff0fffffff0fa00fa00fa00fa00fa00fa00fa00fa00
  | 2, 6 => 0xff00cc00ff00cc00ff00cc00ff00cc00fffffffffffff0f0fffffffffffff0f0fffafffafffafffafffafffafffafffaffffffffa0a0a0a0ffffffffa0a0a0a0ff00ff00ff000000ff00ff00ff000000fffffffffcfcfcfcfffffffffcfcfcfc
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0xa0401980802003
  | 4, 0, 0 => 0x88400200407838020040681c0200406014080a40102c140040481c100040381006064
  | 5, 0, 0 => 0xd84002000c28340e0b05001426070407c00a0903810140050e06c0e080028780e040500141a110700400a13038040800509874080a002870361a0c86141807020280ca130b810140050b01c080300284c0e1505001426070202828a130384814005
  | 5, 0, 1 => 0x9814080a002858040405001426220202800a090883810005088380803032884362002029422100582800a0f0702c14005
  | 6, 0, 0 => 0x986c0e2f050018262e03810140060986c0e04168018261b038b0140060d8101400158a182c1107010060060986c0e04150018520702028002860986c0e27050018260702028000660986c140013061826250382008006098441c15050018261b03890080060986c082300061826110701014146
  | 6, 0, 1 => 0xe03810001f0618262503810143d6098a47804050018261b038ec143a6098a4080a000ad8263903810140060986c0e041c0018363703810140060986c080a1b0618261b1a810140060e06c0e04050018261b07028681861986c2008000618261b02028641860981c080a000c5836300381014006
  | 6, 0, 2 => 0x986c0e00229098261b178e094186098449204050018260702028004860986c8e0a000618261b0d118321860986c080a000ad826250381000456060441c04050198261b038287a426099100e0405001836070210c140060b04c0e0a00109826070207c140060986c0e04209018263f0381014006
  | 6, 0, 3 => 0xb04420040500183607020287a2860e044360e0400183c1107010140060986c0e52050018380e04144001860b03c1c04050018261b03940080a6098441c01020018260702028004f60986c0e08230018260702138140060e06c1c00268618364c03810140060b0340e04050018261b10010144b6
  | 6, 0, 4 => 0x2d968b20a000618261b020287a2b6099600e0a0010982611070203e006098a40e04050f58381b04068001860981c080a0015d82c1302028002b60d81c0800228a18ac1303810140060986c0e04050658261b2a810140060986c0e54050018261b01010140062986c0e0405001812110701014006
  | 6, 0, 5 => 0xd96c0e04050018261b07190001863186c0e04050018381b0702032186098940e0a001098261b31010140063086c0e04050018c01303810140060986c0800228ad8262903810004560986cbe042f0018265d0381014006068441c0b050018265c1a810140060981c080b0500181a1b0700400186
  | 6, 0, 6 => 0x986c0e04018018261137010140060986cda04050018265c03810140061281c080a000a18381b070207a1860d81cd80405001836100582800186098940e04358018261b07010d41863486c0e04050018d01303810140060999c0e04050018261b07028cc1860b0300e0405001826070202800656
  | 6, 0, 7 => 0x98941c74020018261b038107a456098a40e0a0010982c1303810004560986ce672050018262502028002b60e06c100038861826580381014006099c00e04050018c21b071bc140060486c1c08000618360705000842860d83808030306182c1303810143d61086c0e04050018265d03810143d6
  | 6, 0, 8 => 0x9844ea04051218261b05000842b6
  | 7, 0, 0 => 0x986c1c0a00108ece130d9e8b20022861c265c07010143d0c384c361a05000841870986c1c043c9e030e130d83c1c0405001c26110d9dc080a00384c360400114ec7170986ce6070202800e1308838080a000c5c360e36010143d0c384c3607020288c00709844360e1782800e00098940e04050018262e08838080a00384c360e0202828187
  | 7, 0, 1 => 0x3e86c1c0a0010830e13070208c001f061c26110d838083800384c1c0405000ec3e7098280042388f830e110d8dc1c0405001c261b0202800713e384c3607021bc1400709868080a000f830e1c0886c1c0405001cd21b0202800710c384c360e0200c7a187098380045210f830e133d8385e0a00061c261b0705414000c384c221b0801014007
  | 7, 0, 2 => 0x9894220e020287ae130da10080a1e861c360e02028008114386cd80405000e21870986c1c830020830e130d9e80e0405001c267b0701070000c384c360702028008170986d0004050f430e130886c1c3b050e9c360e050f484280c38dcf60e02028001870986cfe0a001f830e000986c0e0a0010981c510202800280c384c72110701014007
  | 7, 0, 3 => 0x986c1c04052247ae16098380e0405001c261b0702874880c385826110702800427098441c040f82800e13430110a001f061c261b0200c00710c384c36872c8280018709844360e0210480e130d8385e0a00061c2c1b0701006000c384cb80405000e21870986d0c850010830e130d81c080a00129c1c04050f47c280c39ec1c040500050187
  | 7, 0, 4 => 0x9844360e050f484e1b05000847114061c261b4801014000c384c1c04050647c18709a3c1c04050f430e1b0d010140014061c261b070111c000c384c1c54050007c1870986d1a0e0202800e1b070008a4214061c261b07028008c0c384c8811070101400709838080a0022c30e130d838141921061c221b07010860a00386c1c040500114187
  | 7, 0, 5 => 0x98441c040500090e130d81c085905001d2a1b0701014000c384c360e4a028001870202800711f0a030e1312844080a001c5c262907010140040b84d261b03810140070e06c1c080200030e130d9d4084a22861c1c04001147c280c3a48360e020280018709894220e020008ae130d838084048861c360e02028007614384c360e03810143d7
  | 7, 0, 6 => 0x9844361a0202800e130d838080a00271c261b02028009b0c384c360e03810004570994434040500030e130886c1c0022909c268f0701000450c3a68261b03810140070986c1c044c90030e130d8388c0026861c261b02028008938b84c369802214001870986c0e040521400e130d83808971e861c260e0202800960c380036070202800286
  | 7, 0, 7 => 0x9844360e0411800e16098440e0405001c260e041448c000c384c220e02138140070986c0e043902800e1307010140050061c18130d81c080a00384c36041e914e21870986c0e04051ac00e130d81c080a001c5c26110d828004238b8581a1107010140070986c1c0a0027c30e134f06c080a001c5c269d0701014000c384d1e0405000e2187
  | 7, 0, 8 => 0x4c36040500056c110d838080a1e8a1c365b0702800420c384c221b53010140070606c1c040501830e132d038140021061c00131481c080a00304c221b03810143d70986cea040529430e130da90080a00061c261b5182800420c384c360e0202800a270986c0e040500142e1b07010141914061c261b4301c080a00384c220e02028004f7
  | 7, 0, 9 => 0x986c101a2300030e130d868080a00061c261b3d02800ae0c384c360a00108ec7170986c1c2f050f430e1356838080a00061c261b2481014000c384d580e02028ca18729844360e0202800eab0d838080a00061c261b07010140055384c221b430110a0072d838080a000f830e130d810140054861c261b5401014000c384d4e1b0701014007
  | 7, 0, 10 => 0xe06c1c04050f430e133d16414001f061c261b5901014b10c384c360e58028001870886c1c040011450eaf0d838080a00061c261b038ec080a00384c3610020287a1870981014003b1c47ce56098441c0405001c26110d838080a0cb84c221b03810004573486c1c0a0010830e1307144080a0c861c26110d838a80a00384c360702028003d7
  | 7, 0, 11 => 0xd838080a002e030e1b070296e0021061c261b072d814000c384c360e00810001870986c1c04050016ae130d83808381e861cfa1b0701014000c384cb01107028004270986c1c0a002d030e13148441c04050f5c261b03810140025b844360405000e22870d8dc1c04050f430e1308838080a0015dc261b0700166420c39a41c04050007c187
  | 7, 0, 12 => 0x986c20040011430e132e8441c0405001c261b5c838080a0039681c040500050187071b0080a000f830e1e0d838080a00061c261b1782800710c384c36042c8e0001874a86c1c04050f430e132e038140021061c261b3a81c080a00384c220e0202c140070d8dc08590500030e1b071b0140021061c261b070bc00450c384c36200381014007
  | 7, 0, 13 => 0x986c1c082306430e130d838080a0c861c36370202800710c384d7c0e02028001870e06c080a001c430e130701006001f061c262908838080022b84c360e3a0101400709838080a002f430e130701014005e061c121b0701014000c384c361a02028321870986c1c040500176e130d8381400212e9c2c1b0801014000c384c360e0180084187
  | 7, 0, 14 => 0x30844360e0202800e130db1c1c0405001c261b0701000c60c384c360e020298a1870986c1c0a6230c30e130d811840060861c367a2c82800280c384d801b07010d600709838a204050f430e1609838080a00205c261b070ec74450c386c080a001d8e22870986c0838001c430e1b07010860a1e861c261b0701014005fb84c52110202800717
  | 7, 0, 15 => 0x9b0036070202800e1308838080a00195c261b03820080a003844365b070101400709a10080a000f830e133d838080a1e861c261b0702800c90c384c360e0407c001870986c1c04050f502ec80986c0e0405001c261b3a82894420c384c4a0e03810140070702800421f0a030e13128441c0a00109c261b4202800420c384c363b050e8e2187
  | 7, 1, 0 => 0xd810860a001c430e130d838a80a0c861c260e2881000450c384c365f03810140070986c1c04050019ae130d868080020061c266708838080a00384d980e050008418709a4c360e0202942e130d838140044909c001c0d83810000c304c360420900e21870b030220e0202800e130db2cb20a00061c261b6501014000c384cea04051287c187
  | 7, 1, 1 => 0x986c143d211c430e130886da00405001cd2110d838080a00384c221b67810140070986c3404050f430e130d9d45e0a25061c26110d9e8b20a00384ca20405000e21870986c1c3d2290830e130d81c080a000e9c261b0701c14002139a0261107010140070986c1c040533830e1347838140021061c260e0202800891f3834360e0582800187
  | 7, 1, 2 => 0x986d46040500030e130db40080a00205c2604050f4e23e0c384cf60405000e21870986c0e040500056e1b0734c080a1e861c261b02028007140b84c360e041187a1870986c080a0034830e000b04c0e04050018260e020f48a3e0c384cf60e020008a18709894220e021ac00e130d838080a1e9d9c261b0221400d10c384c360e020008a817
  | 7, 1, 3 => 0x9970220e0202800e130d81014006b061c36750202894280c384c52113a810140070986c080a001c554e2508838080a000a1c221b071b0080a00384daa0e02028001870986cea041c12830e130d9d4080a6a061c261b0716414190c3838d85102028001870989422070202800e000986c0e04050f58261b0802014000c386cea370202894187
  | 7, 1, 4 => 0x984436070500084e130d838a80a1e861c26a72e038080a00384c360823000e21870986c1c3b0536430e130886c080a00361c260400114e23e0c384c3607020280042709974220e020287ae130da1808851e861c26110d838080300386c1c0405001ae1870986c1c0400114ece1347840080a00061c261b0011484710c384c361a020008a187
  | 7, 1, 5 => 0x6f86c080a001c430e130d810140038b79c366c0d01014000c38cc361002028001870986c1c0405001bae130886db80405001c26db0d81c080a00384ce01107010140070d838083d228a030e1b0701c080a000a1c221b07028004214384c367502029b41870004c3607020008ac130d838080a001f1c2c1308838080a1eb84c36070202800407
  | 7, 1, 6 => 0x986c1c040c91430e130db90140071861c260e17828003e0c3858261107010004571984c36070202800ee20986c0e0405001c26753d810144a0c384c360e0202800e170986c0e042082800e130886cea0405129c26ac0701014060c384c365905001c01870984436840202800e1b020287a7114061c265808838080a0039a4360e0401000187
  | 7, 1, 7 => 0x9844360e020f48ae13148380e0405001c360400114e2280c384c2004050007c187098a4220e0500084e130d81c080a00115c36370702800420c384cb80e04010001870986c080a0c9c430e1c0d838140021061c261b3701014000c3858261102028007170986ca80a001c430e130d838080a002e9c261b0739814e50c384c36100500084187
  | 7, 1, 8 => 0xd838d8040506430e110d81c080a000a1c261b0701014ea0c384c363c0701014007098380838000f830e1374810140038861c261b03810145e00384c368002028001870986c1c040500056e370701014001f061c26110d810143d38b84c360e02001d01870e038080a000f830e130d838760a0c861c261b070e000420c384c360e0239c00187
  | 7, 1, 9 => 0x9844360400114e2e130701082401f061c26cc0701014000c384c360e178e00018709894220e0401000e1b07010140077861c261b7701014000c386cb60e020287a1877686c1c040500030e1b1b8385e0a00061c262507010140040b84cb40e020287a1870986c1c412010830e130d838080a76061c261b7582800710c384c1c3b050e87c187
  | 7, 1, 10 => 0x986c1cf6050e830e130d838a80a1d061c261b020287a7638b84c360e02029ea18707010860a000f830e130d810144a7a061c261b0202800f30c384c360405001e418709a78360e0202800e1307144140021061c365b0216414000c384c360e0202800f172d9681c040500030e13073c0080a1e861c360e1782800280c386c1c430500084187
  | 7, 1, 11 => 0x148441c040500050e13070287a421f061c267b0702800420c384cb40e020008a18709b6c360e3782800e130d838140021205c26110d8384e0a00384c220e02028000670986c080a7dbe830e690d838080a1e861c26290881c080a00384c36f902028001870986c1c04053e030e0d1986c1c0800061c261b7b81014000c384c367a2c8287a187
  | 7, 1, 12 => 0x360e1d82874280c384c367502028901870986c1c0405001fce130d838089700061c26110d838580a00384dfa1b03810140070d96c080a001c430e1b3d16cb20a00061c261b073f014000c384cb40405000e2187099e8b4590500030e130886c1c0415001c26110d810140015b834261b0381014007
  | 8, 0, 0 => 0x9ab0360e020287a1880986c1c0480828001880004c360400114e218709838080a000f47c1880986c080a00100e21880986c1c3b05000841880986c1c0802118001880986c1c0480028001880986c1c0405000621881984c360e020287a1880b04d580e02028001880986c1c0405001fe1880986c1c0405001f41880986c1c0a000f484188098b8360e02028001880986c080a00108e2188
  | 8, 0, 1 => 0x986cea0e050008418809844360e0216414008098e4360e02028001880986c084105000e21880004c221b03810140070da181c0405000501888204c360e020280018809a4c221b07010140080986c1c04208008a1880986c1c0405310001880986e060e0202800188098387604050007c1880986c1c04050f48a1880d838080a001c4501880986c1c9802028001880986c1c048102800188
  | 8, 0, 2 => 0x986c1c0405001c01880986c1cf602028001880986c1c54020280018809ab0360e020008a1880986dc80e020280018809894360e020287a1888386c1c0405000501884d04c221b07010140080986c1c04050020c1880986c1c7f02028001881984c360405000e2188099d41c04050007c18809844360e020290a0080986c1c0405001b21880986c1c04050020a18800044360e0202800287
  | 8, 0, 3 => 0x70360e020280018709844360e0202800a18098443686070101400809910360e02028001880004c361002028001870986cea0e17828001880d838080a000f4501880b04c360e05000841880986c1c040f828001880604c221b070101400809844360e02028d600809844360e02028007180986c080a00114e218809ab0360405000e21880004c360e17828001878404c360e0500084188
  | 8, 0, 4 => 0x4c360e1d828741870986c1c04050018618809894360405000e21880d9d46e0e02028001880684c360e020287a1880986c1c0805000841880986c1c04050f4f01880986c1ce6020287a18809894360e020008a1880004c360e020e00018709c2c360e02028001880004c521107010140070986c1c04050e8801880986c1c0485028001880986c1c0405002121880d83876040500050188
  | 8, 0, 5 => 0x9844360e1d810140080986c1c0487028001880986cf40e2c828001880004c360e02104801870986c1c0405001c618809844360e02028003d80986e1a0e02028001880986c1c0a000e8841880986c1c0405000ec7180986c1c04051187a1880986c1c0405002181880d9d41c0405000501880986c1c0405000901880986c1c040500032188098381004050007c1880986cea0e020e000188
  | 8, 0, 6 => 0x986c1d1402028001880986e260e02028001880986c1c043c828001880004c360e050f4841870986c1c04050009e1880986c1c0a00109041888904c360e02028001880986c1c0427028001880684c360405000e21880b034360e02028001888884c360e02028001880684c360e020008a1880986c1c0405002201880986c1c8305000841888784c360e020280018809838080a000e87c188
  | 8, 0, 7 => 0x9838080a001087c1880986c1d1502028001880986cf4042c828001880d9e8b60e0202800188099d4f60e0202800188099e8b40e02028001880986c080a001c5f41880986c1c04051287a1880986c08c205000e21880d838100405000501880986c080a23000e21880004c1c04050f47c1870986cf40e020287a1880986c1c04050011018809844367507010140080004c360e0202800817
  | 8, 0, 8 => 0x4c360e04118001870986d080e020280018809895580e02028001880004c1c04001147c1870986cf40e020008a1880986c1c048b8280018809838080a001007c1882b04c360e02028001880004c360e02028007670004c360a00108e21870d838080a000e8501888b04c360e02028001880986c1c04050009a1880004c361a02028001870004c360e00114841870986c1c0a0010084188
  | 8, 0, 9 => 0x261b038101400609b00221b070101400809844360e04010140080986c080a00128e218809960360e05000841880986c1c048d028001880983810510202800188098a4360e020287a1880986c1c0405000ae1880986c1c4105000841880986c1c0405002321880004c080a001c47c1870986c1c04001288a1880986cf40405000e218809c60360e02028001880986cea0e0202894188
  | 8, 0, 10 => 0x9974360e02028001880004c3686022140018709ab0360e05000841884d04c360e020287a1881984c1c04050007c1880684c360e04028001880986c1c04052147a1880986d640e02028001880986c1c0405828001880006c1c04050f4501871984c360e05000841880986cfe0405000e21880986c1c0405001a2188098380841050007c1880986c1c042c8287a18809c6c360e0202800188
  | 8, 0, 11 => 0x684d1e0e02028001880004c360e2a028001870986c1c0405001e81880986c1c87020280018809838080a001147c1880604c360e020287a1880986c1c04050f4e2188098a4360e020008a1888f04c360e02028001880d838080a00108501880986c085905214001888e84c360e020280018809844360e02028003a88404c360e02028001880986c1c0a00114841880986c1d1c0202800188
  | 8, 0, 12 => 0x4d04c360e020008a18809894360e05000841889004c360e02028001880986c1c0405000fc1880004c221b07010143d70986c1c04050014a1880006c080a001c4501870986c085905000e21880986c1d1f02028001880006c1c0400114501870986d0c0e020287a1880986c101a02028001880986c1c042c8008a188098a4360405000e21880004c360e02028321870005826110701014007
  | 8, 0, 13 => 0x9284c360e020280018809844360e02028004280986c1c0405002481880986c1c0405002461880b030360e02028001880604c360e020008a1880986c1c0400114e21880986c1c0405000ca188068cc360e02028001880986c1c0491028001880d8380841050005018809c1c360e020287a1884d04c360405000e218809c84360e02028001880986c080a42800e21880986c1c043c8287a188
  | 8, 0, 14 => 0x986c1c3b020287a1885606c1c0405000501880986c1c0441828001880004c221b07010004573404c360e020280018809844360e03810140080986cea0405000941880986d0c0405000e218809844360e02028004089304c360e02028001880986c1c0405001621880986c1c04053ec001880986d0c0e020008a1880999c360e02028001880604c360405000e21880986c1c040011620188
  | 8, 0, 15 => 0x604c360e0200c001880986c1c0405002541880986c1c0a230008418809ca4360e020280018809844360e021041400809c1c360405000e21880986c1d2802028001880986c1c0802028321880684c1c04050007c1880986c1c04938280018809c1c360e020008a1880d8380841218280018809b6c221b07010140080004c221b02028007170684c360e05000841880986c1c0405001ca188
  | 8, 1, 0 => 0x986c1c0405001221880986cea042c828001880986c1c0405002581880986d640e020287a1880986c1c3b020008a18809970360e02028001880986c080a000f4e2188098a4367502028001880986c1c1002028001881286c1c04050005018809838080a230007c1881984c221b07010140087104c221b070101400809cac360e02028001880986c1c04000f48a1880986cea0e020287a188
  | 8, 1, 1 => 0x986c1c0802000801880004c1c0a001087c1870986cf40e05000841880986cea0e020008a1880b04c360e020287a18809c60360405000e2188001a4360e02028001874d04c367502028001880004c367a2c828001870986c1c0a62000841880004c360405000ec7170684c3610020280018809974360e020287a18809844360e02028004580986c1c082c828001880986c760405000e2188
  | 8, 1, 2 => 0x4cb80e02028001870986d0c75020280018809838080a001287c1880986dc80e050008418809cb8360e02028001880986c1c08020287a1889004c360e020287a188099e81c04050007c18809960360e02028001880986c1c0417828001880986c1c04050025a1880986c1c0a00128841880986cea0405000e21880986c1c044c82800188099c0360e02028001880986c1c590500074188
  | 8, 1, 3 => 0x19830360e02028001889804c360e02028001880986c1c5905000841880986c1c04050f5ca1880986c1c08020008a1880986c1c04050015c1880684c221b07010140080986c1c3b0202874188098a4360e05000841880986c1c04050f5621880986c1d2f02028001880b04c360405000e21880986c1c04050e87a1881984c360e04010001880004c360e0200c001870b04c360e020008a188
  | 8, 1, 4 => 0x9844360e020288c0084d04c360e05000841880986c1c0405001a818800038080a000f8501870d9e81c0405000501880004c4a1107010140070004c368402028001870986c1c081d82800188098380859050007c1880986c1c0a42800841880986c080a001c5821880986c1c0a00109861880986c100405000e218809bf4221b07010140080006c1c0a00108501870986c080a001c4fc188
  | 8, 1, 5 => 0x986c080a7d800e21880004c360e02028008970d838106c02028001889904c360e020280018809894360e04010001880604c360e05000841880986c080a000e8e21880986c1c0a00108e21884d04c1c04050007c1880986c1c0a00109c61880986c1c1a02028001880d838080a001285018809838080a428007c1880986c1c04000e88a1880986c1d3102028001880004c36750202894187
  | 8, 1, 6 => 0x9a181c04050007c1880986c1c0405001b41880004c360e020f48a1870986c1ce602028001880004c360e03810140070986c1c04051007a1880004c221b07028004270604c1c04050007c1880986d0c0e050008418809838080a001c47c1880986c1c3b05000741880986c1c04050f4841889304c360405000e21880986d960e020280018809844360e021bc140080986e660e0202800188
  | 8, 1, 7 => 0x986c1c0400116581880986c1c0400114841880d838085905000501880986c1c04208287a1880986d0c0e022140018809844360e02028004a80986c1d3502028001881486c1c04050005018809c1c360e050008418809844367a07010140080986c1c0400116541880986c1c04050000c1880004c3604050f4e218709844360e02028008180986c1c0420800801889a04c360e0202800188
  | 8, 1, 8 => 0x986c1c046102800188
  | 9, 0, 0 => 0x986c1c3b02028001880986c1c04050007a18809c1c360e02028001880004c221b07010140070986d0c0e02028001880604c360e02028001880986c1c0405000e21884d04c360e02028001880986c1c0405214001880006c1c0405000501870986c1c042c82800188098a4360e02028001880986c1c0405000941880004c1c04050007c1870986cf40e02028001880004c360e0500084187
  | 9, 0, 1 => 0x986c1c0405118001880684c360e020280018809894360e02028001880986c1c04050008a18809ab0360e02028001881984c360e02028001880986c1c0420828001880004c360405000e21870004c360e020008a1870986c1c0405000801880986c1c0405000841880004c360e020287a1870986c1c0405000741880986c1c0802028001880b04c360e02028001880986cea0e0202800188
  | 10, 0, 0 => 0x4c360e0202800187
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 31
  | 4 => 40
  | 5 => 49
  | 6 => 58
  | 7 => 67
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
  | 0, 0 => 0xfa8fa8fe87f14fa8db00fe86ac0315f15ce5e018315c93fce5e1818fffffffffff74ffffffffffeec62bcabc95f4aff2bcbf1695f5ff3c5cd5cda92d48b5cde3b5a929139fea3ea35a1ac53ea36c035a1ab00ffffffffff5ebfffffffffff77ff15f15ce5e73ef15c93fce5e7cff
  | 0, 1 => 0xffffffd7d6bfcfffdb00d7d6ac23ea3ea3fa1fc53ea3ff83fa1ffc0ffffffd7d6bfcfffffffd7d7fcf3fffffee5f73efffffffee5e7cffaf2af257d0060af2fc5a57d26461735737acbd62d7378ed7acbc4e7ffffffd7d61e8fffffffd7d774f3fffffffffffffffffffffffffff
  | 0, 2 => 0xfffffffffff74fffdb00fffeac23fffffffff0183fffffffffe9918af2af257d2b74af2fc5a57d7fc6315f15ce5e53af15c93fce5e5cffffffff8004040fffffff80004042bcabc95f4add2bcbf1695f5bb18ffffffffffffffffdb00fffeac23ea3ea35a1ac53ea3ff835a1ff00
  | 0, 3 => 0xaf20c057d21a8af2e81057d734b3fffffee5f53afffffffee5e5cffffffedfffffbffffdb00fffeac23ffffff0c18723fffffff0c1d434fff000fff8020fff4900fffa2423ea3ea3fa1fc53ea3ff83fa1ffc0c57c573979cfbc5724ff3979f3ffffffffffffffc00248000012200
  | 0, 4 => 0xaf2af257d2bfcaf2fc5a57d7fcf156956aa5553a15680eeaa5400fcfff5cdffff5abfffebb5ffff37bffb7fb7febfe7ffb7eed7febefe759a59aea5756059ae3aaea571363ffffb7ffffefffffeed7fffefefffffffb805c50fffffffb800e043fffffffffffffffffffffffffff
  | 0, 5 => 0xaf2af257d2bfcaf2fc5a57d7fcf3fff003ffe70c3ffdb783ffefdc85cd5cdeb2f58b5cde3b5eb2f139ebcabc95f4aff2bcbf1695f5bb1805705701780eb05724ff017953fd735737acbd62d7378ed7acbc4e7ffffa8fffff34fffffe0ffffff20000001ffefefc0000001fffefef
  | 0, 6 => 0xffffff8004040fffffff80004043003000e0070430009380e007cc0fa8fa8fe87f14fa8fba0fe87bf0256a56a45523e25689d6a4547c3cffffffeb2f5cbfffffffeb2f53dcffcfff1ff8fbcfff6c7f1ff833f000a320000a54000144a0000c843fffffe0010103ffffffe0001010
  | 0, 7 => 0xffffedfffffbfffffbb5ffffbfbc003ffc001ff7c002dbfc00176f73a83a8c6863043a8db00c6860c03ffffffffffffffff6c03fffab08ef7ef77ffbfffef7fcff7ffffffe14a14845423e214891684547c3cffffedfffffbfffffff5ffffffbd735737acbd62d7378ed7acbc4e7
  | 0, 8 => 0xaa5aa556aab17aa5fc4556affc0c3003010c0862030380410c1c424a32a3214d0a74a321c4a14d0ec63ffea83ffeacd3ffff503fffff08ddfddf8004040ddfe7ff80004041435436a0b500d4340e96a0a00c3ddfddffb7fdfbddfe7fffb7ff3fd115114a4a522d11482d4a4a44e7
  | 0, 9 => 0x3f9f000000000059b9ebcaa815f4acd2bcbf1015f5ff080000000000000000000000000003febfea0010103febfd6a0001010c00c003801c10c0000003800a003003000e0070430009380e007cc0ffffedfffffbfffffff5ffffffbf15f000e5e70c315c9380e5e7cc8
  | 0, 10 => 0x5700000cb000001f000000dffffffffffd7afffffffffffddfffa8fa8fe87f14fa8db00fe86ac03bdfbddffeffffbdff3fdfffffffffffff8004040fffffff80004042bcabc95f4aff2bcbf1695f5ff3cfff000fff8020fff4900fffa2423bdfbddffeffffbdff3fdfffffff
  | 0, 11 => 0xfedfedffaff9ffedfbb5ffafbf9d621623a81d4016230c03a818000fff3a8fffe324fffdb00fffe2c23ffd117ffe52afffda6d7ffecdefffaffa8004040ffafffa80004043fe8003ff40083fe92403ff48908aa0aa05682b14aa0fc405687fc03ffd437fff508fffd2e97ffe89cb
  | 0, 12 => 0xfff0c0fffa1a8fffe910ffff34b1a95a95baadc1da976295bab83c3c5744539794abc5720b5397933bc3003010c0862030380410c1c424ffffffd686b54fffffffd686ec43fb7fb7febfe7ffb76c03febab00ffffff8004040fffff5a80004043ffffffffffdd3ffffffffffbb18
  | 0, 13 => 0xaf2af257d2bfcaf2d80057d6ac23ffffffffffdd3ffffffffffffd8fedfedffaff9ffedfbb5ffafbf9ffffffe0010103ffffffe00010105cd5cdeb2f58b5cdc300eb2e0001995994b6a5a3d994e2d4b6a47e7ffffffa92d4cbfffffffa92953dfffffffffffdd3ffffffffffffd8
  | 0, 14 => 0xfa8fa8fe87f14fa8fba0fe87bf03ffffffffffffc15e487c05f223fffffffffffffffffffffffffffffffffffffffffffff6c03fffab08ffaffaffd7ffcffaff5affd7fcf2a82a815a0ac52a8360015a1ab0005705701780eb057001f017800ffffd623fffd483fffae83fffcdc8
  | 0, 15 => 0xaf7af757fabffaf7fc5f57fffcfc14814805403a01480068054003cffffffa82d443fffffffa828434fffffffffffffc14a4868055223cfff000fff8020fff4900fffa2423febfebff5fff3febffebff5fffc7ed7edefaf78f7edfbb5efaf1f9c62062308184006230c030818000
  | 1, 0 => 0xffaffaffd7ffcffafffaffd7fff3fb7fb7febfe7ffb7ffd7febffe7588588ea07500588e3a0ea071303fb7fb7febfe7ffb7ffd7febffe75cd5cdeb2f58b5cde3b5eb2f139d435436a0b500d4340e96a0a00c3000000000000000024ff000153deea2ea35a1ac52ea3fd035a1ff00
  | 1, 1 => 0xfff000d7d0020fff4900d7d22421735737bebde3d7378ed7bebc7e7fffffffe87f54fffdb00fe86ac01435436a0b500d4340e96a0a00c3000bba0006b54000964a0004c840000001ffefefc0000001fffefeffffffffffffff445b2b5292d9b9c42042200100004200c020000000
  | 1, 2 => 0x7ed7edefaf78f7edfbb5efaf1f9c003ffc001ff7c002dbfc00176f7ffffffc686344fffffffc6864c42bcabc95f4aff2bcbf1695f5ff3cfffffffffffffffffffffffffffffffffe1210913ffffffe12013102202200480204220180004800c03ea3ea3fa1fc53ea3ff83fa1ffc0
  | 1, 3 => 0x1081088004000108030080000003ffffffffffffffff6c7ffffab3ffff000fff9423fff4900fffa272fffffffffffffc04a4828015221805705729794eb057001f297803fffffffffa1fd53ffffffffa1ffd0ddfddffb7fdfbddfe7fffb7ff3fffb7fb7febfe7ffb7ffd7febffe7
  | 1, 4 => 0xfffffffffffffffffbb5ffffbfbfea3ea3fa1fc53ea3ff83fa1ffc0c45c453929c9bc4524f53929f39fea3ea3fa1ac53ea3ff83fa1ff00fadfadfeaff17fadffe5feafff0fffffffffffffc016481400b2203c57c573979cfbc5700003978a020003ffc001ff7c002dbfc00176f7
  | 1, 5 => 0xffffff8004040fffffff8000404157d57ea5f53ad57c0efea5e00fffff000fff8020fff4900fffa2423fff15fffe73efffdb7ffffefdffffffff802c043fffffff8028404fffffffffffffc15e487c05f223f05705701780eb057001f017800ffea3ea3fa1fc53ea3ff83fa1ffc0
  | 1, 6 => 0xd5fd5f8004040d5f27ff80004042bcabc95f4aff2bcbf1695f5ff3c000000000000000024e000015301435436a0b500d4340e96a0a00c354d54da92d48b54d23b5a929139fea3ea3fa1fc53ea3ff83fa1ffc03a83a8c6863043a8db00c6860c02bcabc95f4aff2bcbf1695f5ff3c
  | 1, 7 => 0xfffffffffffff000921f000488dfffc003ffe0083ffd2403ffe8908000ffa0007fdc000b6fa0005dbd0003ffc001af70002dbfc0017634fffffffffffff0009200017c88bfffffffffffffd0164a94a0b22c3fedfedffaff9ffeddb00ffaeac00000001ff4fef00000001ff5efec
  | 1, 8 => 0xffaffaffd7ffcffadb00ffd6ac228ca8c853429d28c871285343b18c57c573979cfbc5724ff3979f3ff57f57ee5f73ef57c9ffee5e7cff405405282940340500a52828030d77d77fadfd7ad77f8effadfc4ff045045012808b04500150128009fffffffffffffffffeed7fffefef
  | 1, 9 => 0xfa8fa8fe87f14fa8ff40fe87fc0315f15ce5e73ef15c93fce5e7cfffffffffffffff0009200282c8b0fffd017ffe508fffd2697ffe89cbffaffaffd7ffcffafffaffd7fff3ea3ea3fa1fc53ea3ff83fa1ffc054d54da92d48b54d23b5a929139ffffffffa1fd53ffffffffa1bb10
  | 1, 10 => 0x7ffbfbf00000007fffbfbc048048014018004800280140018fff005fff8023fff4905fffa242cffcfff1ff8fbcfff6c7f1ff833fbfabfa8004040bfaff5a8000404015c15c05403a015c007c054003c0120120050060012000a00500063ea3ea3fa1fc53ea3fffffa1fff7
  | 1, 11 => 0xffffff812c0cbfffffff812840dfffffffffffffc116485404b2227fffffffffffff000920000048803ea3ea3fa1fc53ea3ff83fa1bb00ffffffffffffffffff5afffffcf315f15ce00714315c93fce007cd07ad7adeeaf7077addba5eeae0f0c15c15c05e03ac15c000005e0008
  | 1, 12 => 0x5cd5cdeb2f58b5cde3b5eb2f139efeafeb5f5aff2febfd6b5f5ff3c2a02a046823042a0d80046860c03eb7eb7fabfc5feb7ff97fabffc3508508a80540050803a0a8000303fffffffffffffffffffffffbb18fffffffffffffc57b2b5397dbbbc01401400a000c014001400a0003
  | 1, 13 => 0x7b7bdbb00000007b7fb3bfea3ea3fa1fc53ea3ff83fa1ffc0ffffff8004040fffffff8000404315f15ce5e73ef15c93fce5e7cffaf7af757fabffaf7fc5f57fffcfcea0ea31a18c10ea36c031a18300fff045fff80abfff4915fffa24be8ca8c841421c28c871284143818
  | 1, 14 => 0xfa8fa8fe87f14fa8ffe0fe87ff03bdfbddffeffffbdff3fdfffffffc57c573979cfbc5724ff3979f3fc00000000000000000000000000005705701780eb057001f017800fd15d15ca5e53ad15c82fca5e44fffffffffffffff000920000048802fe80035f40082fe924035f48908
  | 1, 15 => 0x800800100081080024401001f003fffffffffffff15edbfce5f3a18ffffffffffffffffffe0ffffff22bcabc95f4aff2bcbf1695f5ff3cc57c573979cfbc5724ff3979f3fc15c15c05e03ac15c007c05e003ffa8fa8feaff17fa8ffe0feafff0cea0ea31a18c10ea36c031a18300
  | 2, 0 => 0xfffaf2fffabfcffffd5afffffcf00000011a08c1000000011a18300000000282940300000002828030fffffffedff7effffffffedffcfffffffffffffffffffffffffffffe34a3494d4a7e234b91694d5fc3cdcddcdfb2fd9bdcde7f5fb2ff39ebcabc845423e2bcbf1684547c3c
  | 2, 1 => 0xffffffffd7ffcfffffffffd7fff2b82b815e0ae72b83f1415e1ff24fffffffffffffffffffffffffffc001434001500c0000a9400000c3ffffffffffffffffffffffffffff35f35dedef7ef35f93fdedffcffc52c523951cf8c5224fa3951f3f3fffffea0b510fffffffea0a10d3
  | 2, 2 => 0xd88d88fa07d10d88e7e0fa07f303fffffffff73effffffffffefdfffa8aa0fe82b14fa8fd40fe87fc03ffffffffffffffffffffffffffffe8fe8ff87f9cfe8fff0ff87ff93fffffee017143ffffffee007cd0ffffffffaffdffffffffffafffde04a04841421c204811284143818
  | 2, 3 => 0xfa8c00fe81c10fa86de0fe83f703fffffffffffffffffffffffffffffffffffffffffffffffffffffffea3ea2e017043ea3ff82e007cc0fffffffffffffffffffffffffffebca1495f423e2bc9b1695f4fd3cc57c5711508f8c5724ff1151f0f3ffc15fffe03afffd247fffe893f
  | 2, 4 => 0xaf2af25682b54af2fc5a5687fc43fffffe05f03afffffffe05e103fffffffd686b54fffffffd687fc4000000005e02ac000000005e002f0003a8000630400092000004080377f77fedff7ef77f9fffedffcfffffef7fffbfffffffdffffffffffffffff1a18d13fffffff1a19310
  | 2, 5 => 0xef2ef27fd3ffcef2fcfa7fd7fff3fff77fffff7effffbfffffffdffc5785239788f8c57245a3979f0f28ca8c853429d28c871285343b18fff852fff88f8fff6d5afffbf4f2882880520285288071005203b00fffffaffffffcffffffafffffff3a83a81fa0fc53a83f381fa1ffc0
  | 2, 6 => 0xfa8588fe87500fa8eba0fe873703fffffffffaff3ffffffffffff3cfffffffffffffffffffffffffffffffffe45523e3ffffffe4547c3cfa8fa8fe84000fa8ffe0fe826403fffffffffffffffffffffffffff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf00f00fc07e00f000000fc00000300f00c606000300c018c6060000f03f03fc1fe00f030063fc1800003c03c00f007f03c3f0600f1ff3c0cc0cc00000000cce39400000003c03c000000003c00000000000000fc0fce3e71820fcff9ce3e7028b00f00c60631e700c018c6063c5d
  | 0, 1 => 0xffffff03c01fcfff000003c00003c03c03f01f803c03ff83f01ffc0ffffff03c01fcfffffff03c7fcf3fffffc60631e7ffffffc6063c5d0f00f003c00000f0fc1803c000003303338c9c6083338e538c9c0a2ffffff03c0180fffffff03c700803f03f38f9c7f83f3fe738f9ffbe
  | 0, 2 => 0xf03f03fc1fe00f030000fc180003ffffffffe0003fffffffffe00000f00f003c00000f0fc1803c7fc0300f00c606000300c018c6060000ffffff0000000fffffff000000003c03c00f000003c3f0600f00000ffffffffffffffff0000fff80003c03c000000003c03ff80001ff00
  | 0, 3 => 0xf00c003c01800f0e01003c70083fffffc6060003ffffffc6060000f03f00fc1fe00f030000fc180003fffffc0c00603ffffffc0c1c020fff000fff8000fff0000fff80000000003801c000003fe03801ff80000000000007800000000000f073ffffffffffffc00000000000000
  | 0, 4 => 0xf00f003c01fc0f0000003c0f073fc3fc3ff1fff3fc00fe3ff000fcfff0ccffff182fffe394ffff02883303338c9c6083338e538c9c0a2033033e0df07d033e38be0df0277c0fc03f07f803c0c0003f060000ffffff1800c00fffffff18000003c0fc0ff07f9e7c0c018ff063c5d
  | 0, 5 => 0x78000fc000007fc73fff003ffe3003ffc0183ffe3c40000000e0070000000000e00000003c03c00f007f03c3f0600f000000ff0ff03f81ff0ffffff03fffffc3303338c9c60833000038c80000ffff00ffffe00fffffe0ffffff00000003ffffffc0000003fffffff
  | 0, 6 => 0xf03f030000000f03ffe3000000033f33f06f8361b3f001f06f83c62f00f00fc07e00f000000fc000000c30c33909c9e8c300e139083c9effffffe327182fffffffe3270288c0cc0f907c9e4c0ffe0f907c39d000f330000e7d0001c6b0000fd77c0fc0c0000003c0c018c0000000
  | 0, 7 => 0xffffccfffff82fffe394ffff0288003ffc001fffc003fffc001ffff3fc3fce7e73863fcff9ce7e70e8bc0fc0ff07f9e7c0c0003f060000cf3cf31bd8dfdcf3fc7b1bdffdf400000000001e000000000003c1cffffccfffff82ffffff4ffffff88000003801c0000038e03801c080
  | 0, 8 => 0xf00f003800300ffc07003ffc0c3003000c0060030380400c1c020f33f331cd8e7df331c6b1cd8fd77ffc003ffe0003ffff003fffff00ccfccf0000000ccfe3f700000003c3fc3ff0ff80fc3c0f9ff0e00c3ccfccffb3fdfbccfe3f7fb3ff3fc000000000000000000000000000
  | 0, 9 => 0x7fff00000000007fffc3c00000f000003c3f0000f1ff00f03f031c18e01f0300631c180107fc3fc00000003fc3f0600000000c00c001800c00c00000018000003003000600300300001806003c40f03f00fc1fe00f03ffe0fc1fff0300f000606300300c01806063c40
  | 0, 10 => 0xff00001ff000001f000000fffffffffffc60bffffffffffc0a2000000e0070000000000e00000003c03c00f007f03c3f0600f1ff3cffffff0000000fff00630000000000000000001e000000000003c1c0fc000e3e00000fc0000e3e0000300f00c60631e700c018c6063c5d
  | 0, 11 => 0xfccfccff27f82fcce394ff270288000003801c00000000038000000fff3fcffff386fffff9cffff0e8bffc003ffe0003ffc0003ffe0000ff0ff00000000ff0fff800000003fc0003ff00003fc00003ff000000000000000000000fc000007fc03fffc3fffff80fffc0f9fffe00c3
  | 0, 12 => 0xfff0c0fff8180fffe010ffff00833cf3cc6f636173cff1ec6f7c361c030001818000c03000018180003f0ff0c7c63e07f0f81cc7c7c061ffffff0000000fffffff00000003c03c03f01f803c000003f000000ffffff0000000ffffc1800000003ffffffffff803fffffffffe0000
  | 0, 13 => 0xf00f003c01fc0f0000003c00003c0fc0ff07f803c0fff8ff07ffc0f00f00fc07e00f000000fc0000003f03f000000003f3fe7000000000cc0cce3271820cc0000e3200000cc0cc01300810cc070201300300ffffff0000000fffffff00000003ffffffffff803ffffffffffffc0
  | 0, 14 => 0xf00f00fc07e00f00e380fc070203ffffffffffffc3fc007c0fe003ff03f03fc1fe79f03ffe3fc1fff743f03f38f9c7f83f000038f80000ff0ff0ffc7ffcff0fc18ffc7fcf00000000000000000000000000000ff0ff03f81ff0ff001f03f800ffffc003fffc003fff8e03fffc080
  | 0, 15 => 0xff0ff03f81ff0fffc1f03fffcfc3c03c00f007f03c000600f0003cffffff1818c01fffffff18180107ffffffffffffc3c000600f0003cf03000fc18000f030000fc180003fc3fc3ff1fff3fc3ffe3ff1fffc3fc3fce7e73863fcff9ce7e70e883303338c9c6083338e538c9c0a2
  | 1, 0 => 0xf00f0e3c71fc0f0ff98e3c7fef3f33f33fc9fe0bf33ffd3fc9ffe2000000e007000000e380e0070203c03c03f01f803c03ff83f01ffc0fcffcfff3ff83fcfe3f7ff3f038c030033809c0080300e1380800820000000000000000ffff0007fffcc00c03901c800c03fe03901ff80
  | 1, 1 => 0xfff00003c0000fff000003c000003303339f9ce183338e539f9c3a2fffffffc07e00fff0000fc000003ffffffffffe1fffc0fffffe00e3000fff0007fff000ffff0007fffc0000038f9c7f800000038f9ffbefffffffffffff000000000000000c30c33909c808c300e139080082
  | 1, 2 => 0xfc0fce3e71860fcff9ce3e70e88003c0c001f9e4003ff8c001ffddffffff03c0184fffffff03c70c803c00000f001e03c3f0000f1ff1cffffffffffffffff0063fff8f177fffffc1300813ffffffc130030033033004c02043301c0804c00c03003003e01f003003ff83e01ffc0
  | 1, 3 => 0xf0ff0ffc3fe03f0f03e7fc38030ffffffffffffffffc007fffe003ffff000ffffe03fff0000fff8030fffffffffffffc0cc002c036001d0ff0fffffffff0ff001ffff803fffffffff01f803ffffffff01ffc00cc0cce3271fa0cce394e327f2f83303338c9c608333fe538c9ffa2
  | 1, 4 => 0xffffffffffffffff0000fff80003c03c03f01f803c000183f003c40c00c001800c00c0000601800f103c03c03f000003c03ff83f01ff00f03f03fc1fe01f03ffe3fc1fff07ffffffffffffc03c001c00e0003c03c031818c79c030000181800000003f0001c7f8003fe70001ffbe
  | 1, 5 => 0xffffff1c18e01fffffff1c180107fffffffffffffffc0fffffe00fffff0fcfff8186fff001cfff8008bfff00fffe31e7ffc018fffe3c5dffffff0038003fffffff0038000fffffffffffffc00c000c006001d0fc0fc03e01fe0fc001c03e000fbc03c03801c003c03ff83801ff80
  | 1, 6 => 0xf0ff0f0000000f0f03e7000000003c03c000001e03c3f060001ff1c0000000000000000ffe00007ff03c0fc0ff07f807c0c0f8ff0600c100c00ce02700200c0384e020020bff3ff3ff9fe1bff3fff3ff9ffe2300300e407200300ff80e4070e003003000c007e0303f0400c1ff3c
  | 1, 7 => 0xfffffffffffff000001f000000fffffc0fffe3807ffc018fffe0041000ff00007ffc000fff80007fff0003ffc00007f0003fffc001ff3cfffffffffffff000000003f800fffffffffffffff00c018c6060041fccfccff27f82fcc0000ff200000000003ff1fff00000003ff1fffc
  | 1, 8 => 0xff0ff0ffc7ffcff00000ffc00003c0fc0c70639e7c0c718c7063f5dc00c001800c78c0000601800f173c3fc3ff0ff9efc3c0f9ff0e3cdfc03c031818c01c030063181801043fc3ff8ffc7fc3ff8e7f8ffc0bf0cc0cc03201820cc00140320008bffffffffffffffff8e53fffc0a2
  | 1, 9 => 0xf00f00fc07e00f00fc00fc07fc0300c00060601e300c00006063c1cfffffffffffff0000000fc38030ffff00fffe3007ffc018fffe0041f00f00fc07e78f00ffe0fc07ff73c00003f01c003c03fe03f01ff80f0ff0ffc3fe03f0f03e7fc38030ffffffff01f803ffffffff000000
  | 1, 10 => 0xfc1fe790000000fc1fff743fc3fc0fe07fc3fc007c0fe003ffff00ffff8003fff0007fff8000cffcfff9ffcffcffffe7f9ffc3bf3fc3fc00000003fcff9c000000003fc3fc0f007f03fc007c0f0003c03303300d807d033000b00d80077c03c03f01f803c03fffff01ffff
  | 1, 11 => 0xffffff0320182fffffff0320008bffffffffffffc33000500c80022fffffffffffff0fc001c03e0008bc03c03f01f803c03ff83f000000fffffffffffffffffc18fffffcf300f00c600300300c018c6003c40fffffffffff87fffffffffff0f8c3fc3fc0fe07fc3fc00000fe0000
  | 1, 12 => 0xfc0fce3e71860fce39ce3e70288ff0ff39f9cff8ff3fe739f9ffbe0f00f003c01840f0fc1803c70c83c3fc3ff0ff80fc3fff9ff0fffc3f00f00fc07e00f0003e0fc000303ffffffffffffffffffffffe0000fffffffffffffc0300001818000003c03c00e000c03c001c00e0003
  | 1, 13 => 0xfb3fdfb0000000fb3ff3ffc03c006003003c03ff80601ff40ffffff03e0186fffffff03e0008bc0fc0c70639e7c0c018c7063c5d0fc0fc03e01fe0fcfc1c03e7fcf83f03f38f9c6183f3fe738f9c3a2fff0ccfff8182fff0014fff8008bccfccc60631e7ccc71ac6063c5d
  | 1, 14 => 0xf03f03fc1fe01f03ffe3fc1fff0700f00c60631e700ff18c607ff5dc03c030000078c0300630000f0703f03f00f806183f000700f80022ffffff1ff8ffffff007f1ff801fc3fc3fc0fe07fc3fc007c0fe003fffffffffffffff0300631c180104ff00039f80000ff000039f80000
  | 1, 15 => 0xf003fffffffffffff00c018c6060000ffffffffffffffffffe0ffffff003f03f00f807f83f3f0700f9ff3ecffcff1bf8dffcff007f1bf8f1fc00c00c00601e400c000c006001df00f00fc3fe03f00ffe0fc3fff0fffffffffffe1fffffffffffc3e3
  | 2, 0 => 0xfff0f0fff81fcffffc18fffffcf00000039f9ce1800000039f9c3a2000000fc3fe030000000fc38030fffffffecff7effffffffecffcffffcffcffe7ffeffcfffcffe7fff83003000c007e030380400c1fc3cccccccfb27d82ccce3f4fb27f3883c03c000001e03c3f0600003c1c
  | 2, 1 => 0xffffffffc7ffcfffffffffc7fff03003000c00600303f0400c1ff20fcffcfff3fffbfcffff7ff3ffffc003c3c001f80c0000f9c00000c3ffff03ffffe79fffffe3ffffff7730f30c6c637e730f81cc6c7fc7dc00c001800c78c0000601800f173fffffff0ff80fffffffff0e00c3
  | 2, 2 => 0xc00c00f807c00c00e3e0f807f303ffffffffe31e7fffffffffe3c5df00000fc00000f00fc00fc07fc033ff3ffefff7ff3ffffffefffffffc0fc0ff07f80fc0fff0ff07ff83fffffc6003003ffffffc6003c40ffffffff27f82fffffffff27ff8b00f00c60631e700c018c6063c5d
  | 2, 3 => 0xf00c00fc00c00f000060fc00f103fffffff07f9e7ffffffff07ffddffffff1bd8dfdfffffff1bdffdf7c03c006003003c03ff806003c40fff0fcffff1fefffff9cfffffef83c00000f001e03c000000f03c1cc03c030000078c0300630000f073ffc3ffffe07ffffc007fffe003f
  | 2, 4 => 0xf00f000000000f0fc180007fc03fffffc0fe07ffffffffc0fe003fffffff0000000fffffff0007fc000000000fe07fc00000000fe003f0003fc0007386000ff9c00070e8b00f00fe07f1e700f8f8fe07fcddfffcf3fff8dfdffffc7bfffffdf7ffffff9f9ce1bfffffff9f9c3a2
  | 2, 5 => 0xcf0cf01bc0dfccf0fc781bc7fdf3fff33fffff7effff8fdfffffcffc030001818078c0300001818f0700c00c003001f00c070200303f1cfff000fff8078fff0000fff8f073c03c007003803c0071807003f40fffff0ffffffcffffff8fffffff30030006003003003f180601ff40
  | 2, 6 => 0xf00000fc07000f00e380fc070203ffffffffe07f3ffffffffffff3cff3ff3ffdfffdff3fffbffdffff7fffffc00001e3ffffffc0003c1cf00f00fc00000f00ffe0fc000003ffffff8f9c7fbfffffff8f9ffbe
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 110 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 110 (i % 8)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 10 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 5 => 4
  | 6 => 85
  | 7 => 447
  | 8 => 476
  | 9 => 27
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xf7678873ee64992076ca45f25937764a
  | 6, 0 => 0x9d5f33e29d402be49ba3fc989a6ecfa495fb8b5993c9661193c2bb6990c154c48f04d4768c9541ee88c88584837487df81e4a1d18124f8f180a926b57c90f78a79eb095e74ed5c91747154096f95699b6f56491d6e3042516cfe66d46c8f17676c5331146c3eff0e6a8882436a479d8a6a2d0a9468c64448686c71a966375ad964166a305d782f855d1a314b5609685955e56e2f55c4886655af3a85547df3b753b470da4c93b3e14643d08e3eef39f73e6e64a93b35684b3b100a963621a1322e9beb312c81572b2889071c262b798623d79c0f237af58c1a55cef0169ceda2145eaf651321592011509895103f0a7b05c21e2204bed40a0415ea28010cd181
  | 6, 1 => 0xfd98b1cdfa1dda0af53b0bb6f4fed9c2f237d090eeb4e6d4e5923f70ddadd18bdca3fa1cd5494ac5d451b35bc6e532d7c125cd24b835d85db5242150b507193fafc897acaf3d4d7aae4aeef6a0fd69d69f6bc9ac
  | 7, 0 => 0x28a985ec2890f6602866c5e22809075c26bde4b625b8ea7e24a1ae6b2460eddc23daaaca232dfb7622ee6797213bbbe82111477620a3afea206a95232014f6c61fa05fb21f3b29621ecc99401ebb6f221dd253aa1d9e8e0a1bf5e1041b02b2151ad6f8951a8dc5bd1a8af6b419352012192d469019011df918de981818b4b6de18a97400175861371720c0661699bfe715ff762c14afd45f13a9910b127e36851268587c1212276e120d0f3e11b81b060e657e930c51f0e90bea918b0b7efc6a0b5aefaf098bc15f09380fd40796f16d06e6829306c1b9a905af99e505adbcb60587632c0315a46e0307533202dd727601c0a2e700f8bb3f00ef0bbb002fca7e
  | 7, 1 => 0x4643d08e45d30e8d45569c914361a93f43496254432185c142aa1d8c428bfec1420d370441e127b1418fb1e94128b8584100951840f555e240968894406ff8b640383abf3f761e8b3f710af23dda4dfa3dab0aa53da1925e3d6d90453c26095c3ad172b43a045c33395d73d23812d84c37e3cd17366f70bd356cfdb3347febe2344a79b0342ef2dd341521d833a2557d33496db632cf99173299656d32836293313a738430e893b330be6335309b9252305d900f2fa1bc442f0fa6db2e50538c2ddb2bc12d6203c12d0125432cfff2c22cef1b112cb9b1a42bb7946e2ba14e5f2b8c9e672b30777a2a9d141729a875a92983746e297ddec92920ff972920c361
  | 7, 2 => 0x695fc0e768b4945967dc0ae8677801c76748d2f266ec538866cc67206630f78165b2b06c6524d4b464e7d4c564b7501c63e0daa36333ab20632d2c436145a55360c1d61d6075211c605eb2c75e0f23d95e0501665c9ba9595c1c1bfd5bc0aead5ba00d9b5acaf7bb5aa9b1995a25d2055a206e6359c7dc1a59b50b985807afe657e9e98356d5344655e8acb955e5f96d5554c4da5490727554891888547ddd8e5465500e5433337c52ffcd5b52052695515b7ef14ebea1d94e0563884cafc42b4caf8c4c4c4074054c30b8a94b8939094b1a6d394979424f4935cbf248e1b98148d1af4748a6f85548471d16483e998a477ff63c4772ad2b473d2f164731c872
  | 7, 3 => 0x91c34b28913362cd90faa97290e37b619058e3418ff38e718fef2ab18f37f5358f156fc48cb2c2948b58c5d48b3519de89a4f14a88c23656883672208822531b86e6d8c3867edc2c85325e86848f91948415ca21840328a083e9d2f5837e504a828ebdde823cb99581da1edc80b06233805cd3f8802d20f97ff077797f7740317f2dd79a7e48a8c87d6d98b07cfd474b7c55f4947c0430ef7b4e07a079e783ce78d1c25a782b5af078273e62781e80ad7746b30e76c4e5a276448d1173f4cb467318b35072e5b64170ace651708c04e07086a13e6eedb2f56ec382776ec311bf6e9d68526e295eb96e1219f96d7e27336ca771dd6acb82e96a92bb12697f6cd6
  | 7, 4 => 0xb777c4cfb710088cb69d1d95b60d5220b5c738d6b538a613b507193fb45d2689b458c049b3dc40a1b398956eb2df2d80b2de4f3db20a410cb0bf3f19afb30629af16551daea20834adc0bf04ac9d4b7eac013418ab1a4f76ab00f988aafa63baaaa356f2aa9ffc77aa313ca1aa24d6b7a9c261e0a8e14650a8564541a743bb96a73b2015a668c145a659c14ca6469128a610798ba5b70c88a454e127a3cf5dbfa27a91eba257c8cfa1a089eca11191f4a0d8e4b19f9ed0dc9e7f10539e0ff80c9dea985b9d65f69e9c542b6c99f0740999a96ef6988b170a982f7a069805368397e4484897332a14965daa89960465df95100f3094b41c9b9240c04191f14427
  | 7, 5 => 0xd43ee6d4d4098521d3bdb869d39d0fdcd317b4a8d26a4b41d225369ed1e904aad130158dd0e5aa67d02833bacf007eb0ce357ed4ce143b7dcd886acdcd679067cc0e2a03cbbbebbacb9f11bccb214f4fca351ed0c99fd735c952a32ec945605bc926dd4dc90f67b6c861f688c80901c9c72e71cbc6e532d7c671ebdfc653f241c639282cc56630fac560cd58c45af3f8c37f223bc2c1de76c2b9eebec2931cfdc27c6a58c25a6ca3c1d4f210c19b1954c1609695c0d4ca20c07bc497c047c27ebfba1f23bf4dab3abf2e94b3be1b4ed0bd816734bd165702bc9bec52bc2d3522bb2066aaba97fc73b9ff00ceb8deae60b89a4bd5b82b01b3b7df36a2b7ae08a2
  | 7, 6 => 0xfff47b90ff8b23f4fefe296bfe8e9f94fe3e28e3fc5978d2fbf45abefbea10dbfbabf493fb91e5e7fb33ed66f9fe96e8f9deadd5f89666f9f88a6de2f87c35dcf76647ebf494a606f3d57e77f3991c26f387188af35013a3f2967310f19545e5f148da4df0804fb8f00b8408ee8ec002ee587d50edb1d2a7ecdcc4eaebba789aeb584fcbea57d1d5e9d2a346e9cd3fa4e96737fde90618cae74bdd42e73c13c8e560b635e52a800ee48d0c5be485ba91e4751f24e412214fe36cade1e1001510dfc9c29bde6b731ade2370f6dda7b50cdc9f5b07db47a8dbdae8fa02dae51c02d969bdaed8c02ba6d7f5934bd74b9fccd70669b1d5669d3bd538babd
  | 8, 0 => 0x24ebbc022406283b23c8f7f12337f35b232dfb76224ab55920e76f1520d44a1520b83af51f1de2f31cf51ab41cefb7121cd5a4781cca14431c4f9d401bfa5e071b23c1681aea0a4d1a8a871e19cec22118391aa417beeb92179e92531795e897173498bd168f19c115ecdf7b15c9f8f41526407d13d5d67112afea60127e08431203cd3d11f56dd8118dea881133706110fb98ac0fccaf800fc3b1df0f0eb80d0e249e6c0e0815b50dd52f760c0d30c80bfe0a830b0609310ab35a530a944c7d0a6e173a09b19a3509362f250833f081074f616d06f173f9069324130630f1ee060b2a7f04d92638039fa6b50335e21d02aad2c501dbcf08011ae94c0028e6e6
  | 8, 1 => 0x44a1f9124464ac9d43007ac4428905764273a13c426ce242423f6bc241a5e61041a4c5f74127055140c7e707404bf1993ff68f7c3fa2db913f3c68383f20088e3e8e344a3e70b6583d421e443cecc7523ba10b093ab903833991ba14394fb8b438b59803378e462f376d5ad836b8da2f3674907336703f8936650291357573b8351f28e73517af4534f241283396ca93326090e2321af598320ae77e31e4c1ee311d5e6430f8a7682f2a78582ecb0af82e8161812d35ae4d2b1fd4852aef8e702adb030f2a709c152a4383fa2a2fc9032a134ad929c14690299e18fb2946da2728e43b1e28c93b4a281f543527b71d74277001772629e4ba2617efd525050bbd
  | 8, 2 => 0x650d018564fe0ced63e0daa3634f8431632cf8986256236e623d59bb5faa0f485f78e8c65f26e47d5e76f40d5e48a0085e10b92b5d220a4f5ccd19515b104e755a3189ca5a2a1e4758d9d41758afec95586e33b0586cdc5d5783654a5709eed657071c3856cab36256bc14ea562090c755ca6f1f54faa4b653a138d5536d36bc52f4ce4052c2d7205288adbf5259d3f651e8ca4850a5f51e4fd860234fb656414f0792e54ef8d9b44e0b92d54d1f0d0a4c976bcf4beff0934b8bd0864b7de2204b68370a4a65c9ba4a46c813493fdda948c49ed048b87995488128734824c61847aeab8247aa8650479eb2bf4729fcca46710d20460f732745ec0c4145189047
  | 8, 3 => 0x83f51b858379858d82912c5381825f1680f8674380bf2f29805cdfa17fd0a08c7f4e6f717f3218677f07cb617eb1fcf27e439ce07df89e587dbe67387d7af2fe7c5139427bf5a68f7ba151157b6994847b4f81ea7b0410d47a7d51517a73dcc57a0189a879eed83c775fe21d76f5200b769239d87656ba3b7610422375ae762f75a338447588bd35758352767546e97a73f5bfea73c806ee723112c270c409cc709f29e0709007b36ffb47d66ff842d26fdeeb236efb5b9c6ecbe70b6dc9ac696db13d6a6d7021b16c2af9786be59fe46b6945db69dfb63469a020e96990f250698745fb6905f1de68cac9576731f4e2670c27f9669636966633c4bb661c891c
  | 8, 4 => 0xa6c36e48a69ea38aa68a021da6132c8fa5979a20a3cf5dbfa390573ea22ad984a1f93924a1893cd7a0580e3aa01ea3699fa8003b9f7083209ea809f79e7fde839e2ebeaa9d99e6009d88b8ae9d7dd3be9d5b548d9d058f449c702a6a9af4a6149a6fb1559a1ae87b99f3538199e605dd980b9786971576b395cf9faa95a5e40295152c9b9403e07a93ef512a93ed392e93b4f31692e93b1e92b76c1d924c0e4492271bc392251e7690cc62828ed83cbc8e6174548dbb17a38da96a018d7050208ca08ee28bfe1f158bf9ac1f8b313f378a80765f898adeb0890870db8836d176878f7c00878bfb77873abcfc86c9be1286ac8cc8869920c385618e77848e7339
  | 8, 5 => 0xcaa8a944c93813c2c8f62405c88e04d1c8056c20c78ef939c74fc98cc749d4ecc647bb61c5abd254c4fea445c4c3a943c397ce49c28895cfc25a6ca3c24a4dcbc23db30dc1c961a3c1c7c6d9c1a17268c15f4a0cc1162fb5c036677ebf932072be9151c1be7b3d42bdd5bfcebd29a123bceb6dddbc61b383bbe65413baf6b536b94a71c2b8d96746b8c5c946b87c35b6b7f3667ab7730209b7304f88b6e81122b6c6f64cb5416367b3a73663b36f1e86b34f9867b2eae545b2c58594af547629adb40031ad3efc7bac905a35ac857047abf439c8aba72f48ab623f55a9950cc8a9167427a8d2b317a7b45779a7a34756a787170ba77df1eca7451c10a7325707
  | 8, 6 => 0xf09436ceefced22eefbe63c0ef8f5aa1ef56e089ef463ff4ee936416ee4e9137ed4cb68ced407379ec49cb77eb937f53e9b0e5b2e8d4bc73e8b01f58e7b46f4be7919837e7484ecae682d354e548998ee5439b84e3e7eb29e3db6be9e145aa89e052c65fe04b7191dffc3c88dff6d8e6df995cf2df632782dd836026dd2676c2dd19f566db9cc1d4db78ca7cdb78bcafda3bba91d9690896d8bf007fd8a178c2d87c10cfd85ec19bd7eb251fd76b586dd7575791d70629ebd6a54b75d56e1b5dd4950c5cd4029aa7d3803890d170931fd12c9509d0512d86cf2bfc21cee4c0d7cdfdc547cd75390ecd087d4bcb56f0a8cb4cccc0cb166e46caea6e3dcad798a1
  | 8, 7 => 0xff1600c5fea82cddfe1aa226fdae81a5fcfd74c7fc967103fbd7cab9fbb7c077fb7f6cb6fad91c3efa3b72c5f9cf5244f8213c27f7e6f7f4f6b1a46cf65a6128f6177178f5d284e5f59ee1c6f589f083f4ea3e47f4062968f3f7ad9df3481209f2d2750bf2721ab8f1585dc2f11ca230
  | 9, 0 => 0xf98822def7e6f7f4f4ea3e47dec9a6b6d54d50f2d292fa8ecd3d5fe9c2f82f95aa83b7faaa179779a31aba40904481bd7b9511f56ec382776992b6f763e0daa3475dbbe83f2081f131caa44b2efa4227227957f719d9378513753dcd12859ef00ebf39420a79ceff0542e9eb
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x298841004610d304c0400a60904000053101200
  | 6, 0 => 0x298031000000a43080400a6024400000000000000298011000000000000400a6182400006110c2010000000000000855308000086210402004340e20142ab24218080188430804008680c402000000000000034a610000090230808000121a40200631152028e182031808000000000c0000000006005300620000298031000014c0488023860804602000000000100000000018010c01880400a6004400000694c200
  | 6, 1 => 0x3486100c6184304c050aac90860358460c130100298031000000a43480400a60244000000000004c4230609808001a53080000a61004000053002200002180b1008018c454808004c22a4051c3040a301003188a9010001a53080000c622a404006311520200014a61000018c45480b10c218260200631152020021a609008000000000800860044020043105201ac310609808018143080400a600c4000053041200
  | 6, 2 => 0x6010c20142ab2421808014c42480000862a2402004300220100298051000014c04880000c622a4040062115202003188a901000000000000086200402000294c200002180b100800000000080086a18402005310120000034a61000014c324802386082c6020053081200
  | 7, 0 => 0x46490080000000004000000000400048022010000000001800c15348040000000008000000000100310609008000e018804000b024402002148420100000000010001202880400c622a4040036085201000000000080000000010000000000600000000040001c869008018c40480400608244020000000004000000000080000454408008680c402000000000400000070800001a30480400628244020063115202
  | 7, 1 => 0x90810000000001000000000080063149201000000308100000320408000000000200304162010002405100800004204040000014204005644020100000000020018430480400ac19240200324c82010018a0b1008011832480400000000020000000000002b0609008000001040800000242040000000003001b001100800190388040000000002000000a1000000086080800000284000000000008000014c100
  | 7, 2 => 0x18286900800000000080000000008000000a102002b242100800000084000000000000004644020100000a60800000000000c000b0244020063149201000000000080000230408000719240200324c82010000000002000000000040000000008000480e20100182011008000000000800000042000000000004003004290080006324804000001c20400620c1201000000b0800000000000000002982000001812201
  | 7, 3 => 0xa608000000000008000000c2000000949201000000000080000000000008c182402000580a20100000460810001253480400000000060000000003000000308000000000004006c88040200000000000000002081000c1018804000000000000204802010000000001000000484000000024200000294d2010000086080800000484000000024204000000000400308609008018450480400000000000000002100
  | 7, 4 => 0x18000045440800032924020000012100000000000000000000000004c804402000000000400014011008000053040000000000000000000000000008a8810008500880400c622a404000000610000000a60800000002840000000000040000000002000008a88100000454408000001c2000000000003001826010080000000004000b0244020000000000001b2201008000000000400200824020000000001
  | 7, 5 => 0xd8214804000000000a0000000004003188a9010000602880400c62a240200000000010000000000000850388040000004200000000000200000000008000000001000629884020021406201000000708080000000008000000420000001151020000407100800000000100000000002004340a2010000086080800000000080000000008000180220100024011008014903880400000042040036002201
  | 7, 6 => 0x18a621008018c41480400000000080000000001000000000000000000010000001c20000000000030002c011008000000000c00000000080000000004000000000100000038400000011820400560852010000005080000000184000000024200000180e2010001c091008008521080400000000020000115102001b240100800000084000000000004000014c1000000c091008000e028804006c8044020000000000
  | 7, 7 => 0x2b24210080000000000000001420400641492010000000002000c50088040000000000000381620100318a490080000000000000b00c4020000000000000246490080180214804000022a20400620c12010013220100800000000100000024204000000e1000000000001000000000040005192402000000000300000a60800018c4548080009014402000000610000000000018010d0588040000000008000000a102
  | 7, 8 => 0x1820310080000000000006281c4020005812201000000000100040104804000001420000001001010018a0310080000000010000000000800028022010000000002000000000100000298200000000a100001820910080000000008004090040200000041020000000000800000000100060814402000000000100000860808000000000000c218240200000000030000000002000c100880400000000060000000001
  | 7, 9 => 0x2c0710080000000004000000000800560c120100000000020000000000c00002182020004949201000000708080000000008000302440200028022010000001081000004344040000298200000000e10100000000000000a5248040000004200000000e1000000000002000c1038804000000000600000021020031060900800000000080000000008000001610000000a608000000038404000b1924020000000004
  | 7, 10 => 0x1080000060288040009014402000000e10000000000010015910080400000000020000000002000000908000000038404000000000600324c8201000000708100000000010000000c20000000061000010a091008000053040000000000000000000004000000308100000038400006082c4020000000000000000000180000454408004281440200610c120100024011008018c45480800000000080000002102
  | 7, 11 => 0x80119100804006298240200000000000018260100800005304000000000000000000000100000000008014d0088040000014200000480e2010000000000800000384080000000002002148420100000a608000000000010000001420000018122010000000000800005304000000014204000280e20100000000020000004840400000042040063149201001b0429008000053040000000000060000000001
  | 7, 12 => 0x1b20510080000000004006098040200058062010002c0910080000010408006c880402000394d20100300429008009910080400001902040000000002000000708100000530400000b014402000194d20100000010800018c424804004282c40200000000040018a621008000003840000000000020000006102002306090080000028400000000c20000611412010002c011008000000000800000000020036085201
  | 7, 13 => 0xc102880400070044020000000001003188a90100000000004000002420000000121010000000001800060088040000298200003140a20100000000000000000000c000000000a0000000003000004808100000038400000002420000000c81020023042900800000184000000000006000008c10200000000020000000000000868044020000012100000000000000000038408000b01c402000014c100
  | 8, 0 => 0x508080000018404000000000200000000020000000001000000000100000004202000000000000000000000000000000800000000020000000004000000b080800000000000000000004000000000000000010808000000000800000000040000000004000000000200000000010000010820200000000010000000000000000000100000000004000000000100000000020000000000000000000060000002100
  | 8, 1 => 0x180000028408000001c20200000000040000000000000000184040000000004000000e101000006008080000000008000000c202000001210100000648808000000840400000802020000002101000000000180000000008000000000200000000000000000002000000484040000000002000000000400000050808000003840000000142020000000001000000000180000000000000000c2000000002101
  | 8, 2 => 0x808808000000840800000000040000085101000000708080000008400000018a2020000000000000000000000000000000000008020400001451010000003080800000000100000000006000011510200000808808000000000800000822020000000002000000000000000048408000000000000000000000000007080800000000000000000000000000000000000208808000003840400001082020000006101
  | 8, 3 => 0x308000000000004000000000200000000020000001081000000000000000000004000000000200000a68808000000000000000042020000006100000000000100000544404000000000000000c4101000000000080000048404000001c2020000000004000000b080800000000040000190202000001210000000050808000000000000000000080000002102000000000080000058404000000c202000010d101
  | 8, 4 => 0x5080800000000040000014200000000000200000000000000000840400002922020000002100000000000000000534404000018a202000000e1020000000000000000084040000014200000000e10200000000020000000000800001902040000006102000000000100000504404000001c200000000e101000000000000000008404000000c204000010510100000000020000020440400000000000000000000
  | 8, 5 => 0x420808000000000000000000020000002101000000308080000038404000000c2000000002100000000000000000454408000000c20200000c1101000000708080000058404000001c2040000149101000000308080000000008000001c2040000012101000008488080000008404000000000200000021010000000002000000000000000000002000000000200000000020000001840800000000000000000000
  | 8, 6 => 0x608808000030440400000000020000000001000000000200000028400000000c20000000000000000003081000000000000000000004000001210000000000010000000840400000000040000000002000000000080000038404000000420200000000000000005080000000000100000000000000000610100000050808000000000800000000000000081101000000708080000534404000002c202000000e100
  | 8, 7 => 0x200000048404000001c20200000061010000000000000000484040000000004000000000300000000010000030040400000000060000006101000004288080000008404000001420200000000040000001080800000000080000000000000001210100000648808000002840400000000040000000000000008688080000000000000001c2020000012100000000000200000000004000001c200000000a101
  | 8, 8 => 0x8a88100000524404000021a2020000000002000000000080000000010000001c2020000000002000000000080000038404000010a202000000610100000000010000000001000000000000000000002000000000100000000000000000000000000000020000000000000003244040000000000000000000300000a08808000000001000000142020000151101000000000000000414404000001c2020000002102
  | 8, 9 => 0x10808000003840400000000000000012102000006208080000000000000000000800000161010000005081000004144040000014204000014d10100000000010000005840400000000080000000001000000000100000310404000000000800000000020000005080000002004040000024202000000e102000000000180000058404000018a202000000000300000640808000001840800000000040000000004
  | 8, 10 => 0x30808000000001000000042040000000004000008488080000028404000001420200001091010000000001000000000000000000004000001210200000000008000002840400001822020000000000000000508100000300404000001420200000c5101000000108080000058404000008020200000000000000000000000000000080000024204000000000000000050808000000000000000000040000141101
  | 8, 11 => 0x64880800000000040000082202000000000300000090808000002840800000000040000012101000000000100000204404000000c2020000151101000000000100000000008000001c202000000a10100000030808000000840400000242000000012101000000000000000000004000000000800000000010000000001000000184040000080202000000e1010000009080800000384000000014202000000a100
  | 8, 12 => 0x8a88100000058404000022a204000000000100000050808000004840400000000000000000000000000000000000000004000000c202000000a101000000b080800000000080000202202000000000200000000008000030440400000000080000000000000000000000000514404000001c2040000000002000000b08080000008404000000c202000000000000000030810000000001000000142000000000004
  | 8, 13 => 0x28408000018220200000000030000009080000002144040000000000000010d10100000090808000000001000000000040000000004000000000000000454408000020a20200000021010000005080800000084000000000008000000000100000a888080000000004000001c2020000080101000000b08080000008400000000c202000001210100000000008000004840000001902020000012101
  | 8, 14 => 0x508080000058404000001c202000000e10000000a288080000524404000002c2020000000000000004008080000000010000000c2020000006100000000000000000058404000001c2000000000000000000000000000434404000000000000000121020000009080800000000100000004204000000000400000030800000000840000000000040000000004
  | 9, 0 => 0x800000000040000000000000000000080000000004000000000200000000010000000000000000000040000000000000000000000000000008000000000800000000020000000001000000000080000000008000000000200000000010000000000800000000000000000002000000000100000000000000000000400000000020000000002
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 10 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_111 roots_111 8 s ws hint
  | 1 => checkCutEntry dom_63 roots_63 9 s ws hint
  | 2 => checkCutEntry dom_95 roots_95 8 s ws hint
  | 3 => checkCutEntry dom_93 roots_93 6 s ws hint
  | 4 => checkCutEntry dom_125 roots_125 7 s ws hint
  | 5 => checkCutEntry dom_61 roots_61 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 41 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_127 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_111 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_63 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_95 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_93 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_125 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_61 _ hc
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
private theorem z4 : ∀ i, 0 ≤ i → i < 7 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 7 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 24 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 8 16 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 24 → Z 5 i = true := (range_split z5_0 z5_16)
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
private theorem z6_128 : ∀ i, 128 ≤ i → i < 130 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 2 128 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 130 → Z 6 i = true := (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48)) (range_split (range_split z6_64 z6_80) (range_split z6_96 (range_split z6_112 z6_128))))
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
private theorem z7_448 : ∀ i, 448 ≤ i → i < 462 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 14 448 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 462 → Z 7 i = true := (range_split (range_split (range_split (range_split z7_0 (range_split z7_16 z7_32)) (range_split (range_split z7_48 z7_64) (range_split z7_80 z7_96))) (range_split (range_split z7_112 (range_split z7_128 z7_144)) (range_split (range_split z7_160 z7_176) (range_split z7_192 z7_208)))) (range_split (range_split (range_split z7_224 (range_split z7_240 z7_256)) (range_split (range_split z7_272 z7_288) (range_split z7_304 z7_320))) (range_split (range_split (range_split z7_336 z7_352) (range_split z7_368 z7_384)) (range_split (range_split z7_400 z7_416) (range_split z7_432 z7_448)))))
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
private theorem z8_384 : ∀ i, 384 ≤ i → i < 385 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 1 384 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 385 → Z 8 i = true := (range_split (range_split (range_split (range_split z8_0 (range_split z8_16 z8_32)) (range_split z8_48 (range_split z8_64 z8_80))) (range_split (range_split z8_96 (range_split z8_112 z8_128)) (range_split z8_144 (range_split z8_160 z8_176)))) (range_split (range_split (range_split z8_192 (range_split z8_208 z8_224)) (range_split z8_240 (range_split z8_256 z8_272))) (range_split (range_split z8_288 (range_split z8_304 z8_320)) (range_split (range_split z8_336 z8_352) (range_split z8_368 z8_384)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 32 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 16 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 32 → Z 9 i = true := (range_split z9_0 z9_16)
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

def target (x : Fin 7 → Bool) : Bool := (4439481556397834185426787056171317111 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [5, 1]⟩, ⟨.or, [4, 6]⟩, ⟨.and, [8, 3]⟩, ⟨.or, [7, 4]⟩, ⟨.or, [2, 5]⟩, ⟨.or, [1, 2]⟩, ⟨.and, [9, 11]⟩, ⟨.and, [10, 0]⟩, ⟨.or, [14, 13]⟩, ⟨.and, [15, 12]⟩, ⟨.not, [16]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_95880__k11_aux

theorem PEqualNP.Outside.V_meta_95880__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (4439481556397834185426787056171317111 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (4439481556397834185426787056171317111 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_95880__k11_aux.upper, PEqualNP.Outside.V_meta_95880__k11_aux.lower⟩
