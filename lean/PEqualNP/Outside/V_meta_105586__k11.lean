import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_105586__k11_aux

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

def dom_114 : Nat := 0x50005000500050005000500050005
def goal_114 : Nat := 0xffffffffcccc0000ffff000000000000ffffffffcccc0000ffff000000000000
def roots_114 : List Nat := [xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_91 : Nat := 0xf0f0f0f000000000f0f0f0f
def goal_91 : Nat := 0xeecccc00eecccc000000000000000000eecccc00eecccc000000000000000000
def roots_91 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_94 : Nat := 0x555555550000000055555555
def goal_94 : Nat := 0xfcccfc00fcccfc00f0000000f0000000fcccfc00fcccfc00f0000000f0000000
def roots_94 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_121 : Nat := 0x3030303030303030303030303030303
def goal_121 : Nat := 0xffffffffaa000000ffff000000000000ffffffffaa000000ffff000000000000
def roots_121 : List Nat := [xs256.getD 0 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_122 : Nat := 0x5050505050505050505050505050505
def goal_122 : Nat := 0xffffffffcccccc00ffff000000000000ffffffffcccccc00ffff000000000000
def roots_122 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_93 : Nat := 0x333333330000000033333333
def goal_93 : Nat := 0xfa00f000fa00f000f0000000f0000000fa00f000fa00f000f0000000f0000000
def roots_93 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_95 : Nat := 0xffffffff00000000ffffffff
def goal_95 : Nat := 0xfeccfc00feccfc00f0000000f0000000feccfc00feccfc00f0000000f0000000
def roots_95 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_123 : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
def goal_123 : Nat := 0xffffffffeecccc00ffff000000000000ffffffffeecccc00ffff000000000000
def roots_123 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_125 : Nat := 0x33333333333333333333333333333333
def goal_125 : Nat := 0xfffffffffa00f000ffff0000f0000000fffffffffa00f000ffff0000f0000000
def roots_125 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_126 : Nat := 0x55555555555555555555555555555555
def goal_126 : Nat := 0xfffffffffcccfc00ffff0000f0000000fffffffffcccfc00ffff0000f0000000
def roots_126 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xfffffffffeccfc00ffff0000f0000000fffffffffeccfc00ffff0000f0000000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_114
def pairsG : List (Nat × Nat) := [(16, 48), (18, 50), (18, 82), (32, 48), (32, 96), (34, 50), (34, 98), (64, 96), (66, 82), (66, 98), (80, 82), (80, 112)]
def r1sG : List Nat := [16, 18, 18, 32, 32, 34, 34, 64, 66, 66, 80, 80]
def r2sG : List Nat := [48, 50, 82, 48, 96, 50, 98, 96, 82, 98, 82, 112]
def mpG : Nat := 0xfff
def pool6G : List Nat := [37461817450544, 72714103697504]
def xsM : List Nat := roots_114.map (· &&& dom_114)
def goalM : Nat := goal_114 &&& dom_114
def NN : Nat → Nat
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xad9f2e14
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xa000a00000000000a000a0000000140000001400000014000000140002000200020002000200020002000250005000500050000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xe44
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 12
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 115 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x78c07366f80
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xafbd2f766fd4
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 12 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 12 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_114 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_114 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffff0000ffff00000000000000000000ffff0000ffff0000, 48)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_114 == dom_114) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_114 goalM u ys) : RunD dom_114 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_114 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_114 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_114 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_114 roots_114 goal_114 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_114 goal_114 := by
    have h0 : isConstB dom_114 goal_114 = false := by decide +kernel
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

end S_114

theorem low_114 : Lower dom_114 roots_114 goal_114 5 := S_114.noCircuit

namespace S_91
def pairsG : List (Nat × Nat) := [(10, 74), (11, 75), (18, 82), (19, 83), (25, 89), (26, 90), (27, 91), (66, 74), (66, 82), (67, 75), (67, 83), (72, 74), (73, 75), (73, 89), (80, 82), (81, 83), (81, 89), (88, 89), (88, 90)]
def r1sG : List Nat := [10, 11, 18, 19, 25, 26, 27, 66, 66, 67, 67, 72, 73, 73, 80, 81, 81, 88, 88]
def r2sG : List Nat := [74, 75, 82, 83, 89, 90, 91, 74, 82, 75, 83, 74, 75, 89, 82, 83, 89, 89, 90]
def mpG : Nat := 0x7ffff
def pool6G : List Nat := [80553476444746, 89349435247186]
def xsM : List Nat := roots_91.map (· &&& dom_91)
def goalM : Nat := goal_91 &&& dom_91
def NN : Nat → Nat
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x7083f37a
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f0000000000000f0f0000f000f00000000000f000f00c0c0c0c000000000c0c0c0ca0a0a0a000000000a0a0a0af0f0f0f0000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x46885
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 92 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x7c07cc70e601fbcdb2d7ff80
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x7e57ce75e737fbddb2d7ffff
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_91 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_91 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_91 == dom_91) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_91 goalM u ys) : RunD dom_91 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_91 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_91 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_91 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_91 roots_91 goal_91 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_91 goal_91 := by
    have h0 : isConstB dom_91 goal_91 = false := by decide +kernel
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

end S_91

theorem low_91 : Lower dom_91 roots_91 goal_91 6 := S_91.noCircuit

namespace S_94
def pairsG : List (Nat × Nat) := [(10, 74), (12, 28), (12, 76), (14, 30), (14, 78), (18, 82), (20, 28), (22, 30), (22, 86), (24, 28), (26, 30), (26, 90), (66, 74), (66, 82), (68, 76), (70, 78), (70, 86), (72, 74), (72, 76), (80, 82), (84, 86), (84, 92), (88, 90), (88, 92)]
def r1sG : List Nat := [10, 12, 12, 14, 14, 18, 20, 22, 22, 24, 26, 26, 66, 66, 68, 70, 70, 72, 72, 80, 84, 84, 88, 88]
def r2sG : List Nat := [74, 28, 76, 30, 78, 82, 28, 30, 86, 28, 30, 90, 74, 82, 76, 78, 86, 74, 76, 82, 86, 92, 90, 92]
def mpG : Nat := 0xffffff
def pool6G : List Nat := [24250565151260, 96817593850956]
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
  | 0, 0 => 0xf80fe0c60e1f31c1de01bdb9fff000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf92feae6dedfb5c7de5bbdb9fff935
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 24 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 24 (i % 8)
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

def symsG : List (List (Nat × Nat)) := [[(0xff00ff00ff00ff000000000000000000ff00ff00ff00ff00, 56), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]]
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

namespace S_121
def pairsG : List (Nat × Nat) := [(16, 48), (17, 49), (24, 56), (25, 57), (25, 89), (32, 48), (32, 96), (33, 49), (33, 97), (40, 56), (40, 104), (41, 57), (41, 105), (64, 96), (65, 97), (72, 104), (73, 89), (73, 105), (80, 112), (81, 89), (81, 113), (88, 89), (88, 120)]
def r1sG : List Nat := [16, 17, 24, 25, 25, 32, 32, 33, 33, 40, 40, 41, 41, 64, 65, 72, 73, 73, 80, 81, 81, 88, 88]
def r2sG : List Nat := [48, 49, 56, 57, 89, 48, 96, 49, 97, 56, 104, 57, 105, 96, 97, 104, 89, 105, 112, 89, 113, 89, 120]
def mpG : Nat := 0x7fffff
def pool6G : List Nat := [45188581515312, 80440867762272]
def xsM : List Nat := roots_121.map (· &&& dom_121)
def goalM : Nat := goal_121 &&& dom_121
def NN : Nat → Nat
  | 4 => 1
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x49460cd3
  | 5, 0 => 0xd5ba44c8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xc000c000c000c000c000c000c000c02020202020202020202020202020202c0c0c0c000000000c0c0c0c000000030300000303000003030000030300008000800080008000800080008000803030303030303030000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x6884
  | 5, 0, 0 => 0x35605
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 16
  | 5 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 122 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x31cf0e1b599a003fc1f0007c18c0c7fe000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x35cf0e3b599aadffdff42afd58c0c7ff550
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 23 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 23 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_121 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_121 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffff0000ffff00000000000000000000ffff0000ffff0000, 48)], [(0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7)], [(0xffff0000ffff00000000000000000000ffff0000ffff0000, 48), (0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_121 == dom_121) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_121 goalM u ys) : RunD dom_121 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_121 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_121 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_121 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_121 roots_121 goal_121 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_121 goal_121 := by
    have h0 : isConstB dom_121 goal_121 = false := by decide +kernel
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

end S_121

theorem low_121 : Lower dom_121 roots_121 goal_121 6 := S_121.noCircuit

theorem low_122 : Lower dom_122 roots_122 goal_122 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x5000500050005000500050005000500, 66, 74)] (by decide +kernel) (by decide +kernel) low_114

def isoMv_93 : List (Nat × Nat) := [(0xffff0000ffff00000000000000000000ffff0000ffff0000, 48), (0xff00ff00ff00ff000000000000000000ff00ff00ff00ff00, 56), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]
theorem low_93 : Lower dom_93 roots_93 goal_93 6 :=
  lower_iso isoMv_93 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_91

namespace S_95
def pairsG : List (Nat × Nat) := [(10, 74), (11, 75), (12, 28), (12, 76), (13, 29), (13, 77), (14, 30), (14, 78), (15, 31), (15, 79), (18, 82), (19, 83), (20, 28), (21, 29), (22, 30), (22, 86), (23, 31), (23, 87), (24, 28), (25, 29), (25, 89), (26, 30), (26, 90), (27, 31), (27, 91), (66, 74), (66, 82), (67, 75), (67, 83), (68, 76), (69, 77), (70, 78), (70, 86), (71, 79), (71, 87), (72, 74), (72, 76), (73, 75), (73, 77), (73, 89), (80, 82), (81, 83), (81, 89), (84, 86), (84, 92), (85, 87), (85, 93), (88, 89), (88, 90), (88, 92)]
def r1sG : List Nat := [10, 11, 12, 12, 13, 13, 14, 14, 15, 15, 18, 19, 20, 21, 22, 22, 23, 23, 24, 25, 25, 26, 26, 27, 27, 66, 66, 67, 67, 68, 69, 70, 70, 71, 71, 72, 72, 73, 73, 73, 80, 81, 81, 84, 84, 85, 85, 88, 88, 88]
def r2sG : List Nat := [74, 75, 28, 76, 29, 77, 30, 78, 31, 79, 82, 83, 28, 29, 30, 86, 31, 87, 28, 29, 89, 30, 90, 31, 91, 74, 82, 75, 83, 76, 77, 78, 86, 79, 87, 74, 76, 75, 77, 89, 82, 83, 89, 86, 92, 87, 93, 89, 90, 92]
def mpG : Nat := 0x3ffffffffffff
def pool6G : List Nat := [80570723422794, 80329232161868, 25354388786204, 93764661627474, 80329231178828, 24250581994268, 93574843735129, 78164366335058, 80570722962506, 24254876895772]
def xsM : List Nat := roots_95.map (· &&& dom_95)
def goalM : Nat := goal_95 &&& dom_95
def NN : Nat → Nat
  | 4 => 1
  | 5 => 7
  | 6 => 58
  | 7 => 22
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xd0c79a2a
  | 5, 0 => 0xa8a6e9108ed9dd4781e1bf117ac1abfa41f5707b2570e3ff00093f5c
  | 6, 0 => 0xe49714f9e383271ce022180ad9667cead5ee6c4fd105e12bbaf7cf90baaba8f4b9bf8a75b6d73b30a6646c8697ed192a8dc4343f8c24164889ad683a86bd7a1180a20ca77dacc2ec79a354f2784626b57660a590755dd77072f21ec06f4ac01563542d8d5ede7bd75ed873615a38cf1f57d946be51b368b950338ef6498363d2480c041b44274e6f42d5407041e616e23a6b16003a19465235e7c7fd353c27643504bc32350479c93178bb0026c4d408241be5fc232e4dfb1dd6fe441d317e92175ab447127f44eb1052719a0cf1e20a085fb2a0075e5aa806dfb0e004cb9eab017914a90007b398
  | 7, 0 => 0xe63e0d27dc0183aadbe94161bf6890afb6d73b3098d50eed981c673a7fb0708f755dd77064d78d5f635a9ce34bba737539b48ded37a98d65321c2a842c88a322263adc022045feb61a9ed4b00ab1a88408bdcc8708374284
  | 8, 0 => 0xdc0183aa
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xfe00fe0000000000fe00fe00f0f0f0f000000000f0f0f0f0cccccccc00000000ccccccccffffffff0000000000000000ffff000000000000ffff0000fcccfccc00000000f000f000aaaaaaaa00000000aaaaaaaaff00ff000000000000000000
  | 0, 1 => 0xfefe000000000000fefe0000ff00ff0000000000ff00ff00ee00ee0000000000ee00ee00ff00ff0000000000ff000000ffff00000000000000000000ffff000000000000ff000000f000f00000000000f000f000cccccccc0000000000000000
  | 0, 2 => 0xaaaa000000000000aaaa0000eeeeeeee0000000000000000050505050000000005050505eeeeeeee00000000eeeeeeee0000ffff000000000000fffffafafafa00000000fafafafaaa00aa0000000000aa00aa00333333330000000033333333
  | 0, 3 => 0xf0fff0ff00000000f0fff0ff555555550000000055555555ffff000000000000f0f000000f0f0f0f000000000f0f0f0fffffffff00000000ff00ff000000000000000000ffffffff00ff00ff0000000000ff00ff333333330000000000000000
  | 0, 4 => 0xfafaf0f000000000fafaf0f0aaaaaaaa0000000000000000eecceecc00000000eecceeccffffffff00000000ffff0000faf0faf000000000faf0faf0ffffff000000000000000000550055000000000055005500cccccccc00000000ffffffff
  | 0, 5 => 0xffffaaaa00000000ffffaaaaff00000000000000ff000000555500000000000055550000aaaaffff00000000aaaaffffff00ff0000000000f000f000fafa000000000000fafa0000fefefefe00000000fefefefeaaffaaff00000000aaffaaff
  | 0, 6 => 0xffffffff00000000aaaaaaaafcfcfcfc00000000fcfcfcfcffffffff00000000ccccccccffccffcc00000000ffccffccfffff0f000000000fffff0f0
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xc20404
  | 5, 0, 0 => 0xe3c614450ce081114324d14453061412d4a18504050c904021431c61445
  | 6, 0, 0 => 0x318579911800c9141644600e19d14111800ce15170460036c61410180683185059600338604461803861574c460033861445980386053108600338615511803865054c4600339219011800c91411006003386450118038a1850446
  | 6, 0, 1 => 0x338610899800ce1974046003386945118090e18504b600614165311800ce24578460033a318511800ce185062600338141c1183386157100700339218421800ce18584460200ce181118068338914160037c505911800ce1911086
  | 6, 0, 2 => 0x1a0ce18141800c605064460033865c4218068339218560031ab141118068338615160033aa18511800d218564460033a918511800c6151644600338170421800c6141644600e18579311800c6168644600338634511800ce9c61446
  | 6, 0, 3 => 0x338616d11800ce241108600338616c11803860504c4600338616811800c6157644600e185b1311800ce19e404600e18545311803861414c46
  | 7, 0, 0 => 0x338615e11a40ce185044700318505911833b318504470ce1b214111c3c4e1850447c0338614111c00ce1855c4600338604421800ce19414460ce19414111c00ce1417046bc338614111c33ae185044700338614499833861416447
  | 7, 0, 1 => 0xce18504401c00ce18504460db38614111c33861414c4700e18505311833861740447
  | 8, 0, 0 => 0xce1850446
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 28
  | 5 => 34
  | 6 => 46
  | 7 => 46
  | 8 => 40
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 96 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 6 0) :: stateWires n (ids >>> 6)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x38007e00ffc7807e003f3fc0001e7f8f3f0ffffffe000000ffc0007fff00000079e0003fc19b99666caccb80f800000000
  | 0, 1 => 0x1f80007eff00380f801fc03ff0038007e00fcf80f801fc0000ffc0000000003ff0001fc00000000000000ff000079e000000
  | 0, 2 => 0x19800066ca00066e7de000000e04601990100466e7dffbeff3003fff8000ffc7ee7f99bfbfe0038006600ccbfff8601c303c
  | 0, 3 => 0x1fc1ff80ffff39919a664d4cdffc00000fc00387f81ffc0c03ffffffff00ffc000001ffffff1fc1ff80ff003fff860000000
  | 0, 4 => 0x1f81f866feff066e6580000000039e7fef3fcffffffffffc001e39f866fcffbfff800000000e00600190033400079fffffff
  | 0, 5 => 0xfff9967fffccb800001fc0000e64000193500066ffff9b2bffe03e000000ff07e00019bf8001fb9fffeffffc7fe7ff9bff32
  | 0, 6 => 0x3ffffff9b2b321e01fff8fffffffffffe3cfc3e03fe7fff3fffff07e1fffffc
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf53ebaff5cffe7857e0aff3fc4acbe7f8f3f0fffffff528eabffe1457fff5537b7fffefffff39b99666caccbd4faeb5002ab
  | 0, 1 => 0xffe1457fff553d4faebfd73ff713ab2fe58fcfd4faebfd73ffffe14554a3003ff8515fffd549414b82b5cff12b2f9f428e83
  | 0, 2 => 0x39a10466ca441efefdf528ea34042019001005efefdffbeff3001eba8000aaefef7f9bffbfe3138926648ccad4d0601c303c
  | 0, 3 => 0x9ed5fd2bffff31919a664d4cdffe1457fff55187a81f500c03ffffffffffffc000000ad71540ac14500a3002d4d060100028
  | 0, 4 => 0xbfb5fc6ffeff0e6e659120a227bfbf7fefbfcfffffffffffffbf3dfa6ffcffbffffff528eabc4062899143352b2f9fefffd7
  | 0, 5 => 0xfff9d77fffddbd48001fd7154c640411935110e6fefb9b2bbbf53ebaff5cffefe8511bff954ffffffffffffcefe75d9baf32
  | 0, 6 => 0x3ffffffdbafbbdedffffbffffffffffff3cfebfffffffffffffffd7f5fffffc
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 50 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 50 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 53 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 53 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 53 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 53 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 7 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 6 => 35
  | 7 => 9
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0xfb3748e5eab5c8bbe6298117dc0183aacc03404bc884586cc0f01bb4a7c2754fa0e921909bc16bb2981c673a83ffe23782a349fc80d06db970c477316db588ec62d7ce065fd5ebf5525fead35048fb6e4e5a15a9482f42f841e9521b3ebae1653d43f70537a98d65321c2a842e6b3fd02d232d4e2c88a3222894ea322045feb613f27ec20974d91a08bdcc87
  | 7, 0 => 0xd6cbe2acb146d47691cea01a8d056f3f681b177259870de0315bc645305b944b02700567
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 6, 0 => 0x69a9aa5584466815
  | 6, 1 => 0x15
  | 7, 0 => 0x29119
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 7 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_91 roots_91 6 s ws hint
  | 1 => checkCutEntry dom_94 roots_94 6 s ws hint
  | 2 => checkCutEntry dom_93 roots_93 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 2 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_95 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_91 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_94 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_93 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_95 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff00ff00ff00ff000000000000000000ff00ff00ff00ff00, 56), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_95 == dom_95) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_95 goalM u ys) : RunD dom_95 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_95 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 7 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 7 0 = true)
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
private theorem z6_48 : ∀ i, 48 ≤ i → i < 58 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 10 48 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 58 → Z 6 i = true := (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 22 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 6 16 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 22 → Z 7 i = true := (range_split z7_0 z7_16)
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
  scr dom_95 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_95 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_95 roots_95 goal_95 9 := by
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

theorem low_95 : Lower dom_95 roots_95 goal_95 9 := S_95.noCircuit

namespace S_123
def pairsG : List (Nat × Nat) := [(10, 74), (11, 75), (16, 48), (17, 49), (18, 50), (18, 82), (19, 51), (19, 83), (24, 56), (25, 57), (25, 89), (26, 58), (26, 90), (27, 59), (27, 91), (32, 48), (32, 96), (33, 49), (33, 97), (34, 50), (34, 98), (35, 51), (35, 99), (40, 56), (40, 104), (41, 57), (41, 105), (42, 58), (42, 106), (43, 59), (43, 107), (64, 96), (65, 97), (66, 74), (66, 82), (66, 98), (67, 75), (67, 83), (67, 99), (72, 74), (72, 104), (73, 75), (73, 89), (73, 105), (80, 82), (80, 112), (81, 83), (81, 89), (81, 113), (88, 89), (88, 90), (88, 120)]
def r1sG : List Nat := [10, 11, 16, 17, 18, 18, 19, 19, 24, 25, 25, 26, 26, 27, 27, 32, 32, 33, 33, 34, 34, 35, 35, 40, 40, 41, 41, 42, 42, 43, 43, 64, 65, 66, 66, 66, 67, 67, 67, 72, 72, 73, 73, 73, 80, 80, 81, 81, 81, 88, 88, 88]
def r2sG : List Nat := [74, 75, 48, 49, 50, 82, 51, 83, 56, 57, 89, 58, 90, 59, 91, 48, 96, 49, 97, 50, 98, 51, 99, 56, 104, 57, 105, 58, 106, 59, 107, 96, 97, 74, 82, 98, 75, 83, 99, 74, 104, 75, 89, 105, 82, 112, 83, 89, 113, 89, 90, 120]
def mpG : Nat := 0xfffffffffffff
def pool6G : List Nat := [80553476444746, 73852421025888, 47396194705456, 89349435247186, 46292287054128, 80449490268256, 80381040668761, 89245583290464, 28773115387952, 97046150861386, 47396093649201, 46292388110640]
def xsM : List Nat := roots_123.map (· &&& dom_123)
def goalM : Nat := goal_123 &&& dom_123
def NN : Nat → Nat
  | 4 => 2
  | 5 => 19
  | 6 => 108
  | 7 => 33
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xfbc1428710325ccc
  | 5, 0 => 0xf8af1077f0e3b9b4e5ad19c7c9163ef9b16f892bb0e225b29f0d1e519dbbff2e9d5ca663950f52ee8a5434ae83f88e2580c6c0e46dc4ca346953d90229c892961e91588a0dfc3a0e080dfc86
  | 6, 0 => 0xa39b2260a06594479e511044968965f69662dc6194c5e5648c6510fe87ed1f4e8364d8f28141cad47d3b66707373bd037335fce171a78fe470197eef6eeb76a76d506ad66adc34a56766f181671db6445f2f82615d4e36415c5772a55b96ae205548aee35531b6fe54af1e855192a0934f22d4904b4ae3804a9a8e3448585125454dc4c343c44d2d435caf9d412191f13d5f90e03cf7e42b3a7435e438bbc30437abcd05348f4f133361c57d32ea681a32c2e5302ddaac8828ca7545289f2e832807da852712f18a22ac80112046bcea1ea163201a3dec7618a6fbb818a4446315e7169a115ed03e0868e51506f8bd6406af378405c48a2b012ff42d00036e50
  | 6, 1 => 0xff3c51d0fefb92acfe6b19b2fe13763bf40360d2f3ef82caf3c6fdfde9f1b767e9e206b9e5acf78be3f498aae173a1b8dfe43b56df4f4114dd4895a6dbc9888ddab825c0d9e71c99d717d1f4d4cce91cd044a2c0cf9e9a57cd1a0691ccdeb539c9fc9a2dc8566eddc6e01c3bc5a0cef4c2e0e9d6bfa3b037be58a37abce3cb19bc803c24b8f93e9fb85b84bdb82792ccb50b14dab2f3e1c2ae29c769ab0d4977a82ca8aca82368bca5102abaa500a0ad
  | 7, 0 => 0xe8ecd955df0605d7daef8eb2da6193ead717d1f4cd1a0691c8bc1351c71ce7d4b313b80cb25c8577a097e20392263c0990717f2f7dacd9be739f5dad60d528e860128e28595bf14b569c0c2d5213c5d141e4e9c0418bafcc3f074be33ec86bce3a0d165439f6e67134901c96344d27062a4cf9df23b408a9202033550d8d18330d6fd83d
  | 8, 0 => 0x60d528e8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f0f0f0a0a0a0a0000000000000000c0c0c0c0c0c0c0c0000000000000000f0f0f0f0c0c0c0c0f0f0f0f00000000f0f0f0f0f000f000000000000000000f0f0f0f0f000f000f0f0f0f00000000f0f00000f0f00000f0f00000f0f0000a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0af0f0f0f0c0c0c0c0000000000000000
  | 0, 1 => 0xf0f0f0f0f000f000f0f0f0f0f000f00e000e000e000e000e000e000e000e00c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c00000000f0f0f0f000000000f0f0f0ff0f0f0f0c0c0c0c0f0f0f0f0c0c0c0cf0f0f0f0f0f0f0f0000000000000000f0f0f0f000000000f0f0f0f00000000f000f000f000f000f000f000f000f00
  | 0, 2 => 0xa000f000a000f000a000f000a000f00c0c0c000c0c0c000c0c0c000c0c0c00a000a000a000a000a000a000a000a000000f0f00000f0f00000f0f00000f0fe0e0e0e0e000e000e0e0e0e0e000e00f0f00000e0e00000f0f00000e0e0000f0f0f0f0e0e0e0e0000000000000000a0a0a0a0a0a0a0a0000000000000000
  | 0, 3 => 0x5050505050505050505050505050505303030303030303030303030303030300f000f000f000f000f000f000f000f5050505050505050000000000000000f000f000e000e000f000f000e000e00f000f000f000f000000000000000000f0f0f0f0e000e000f0f0f0f0e000e000000000000000000f0f0f0f0f0f0f0f
  | 0, 4 => 0xf0f0f000f0f0f000f0f0f000f0f0f00f0f00000f0f00000f0f000000000000e0e00000e0e00000e0e00000e0e0000f000f000f000f000f0f0f0f0f0f0f0fa0a00000a0a00000a0a00000a0a0000e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0ea0a0a0a0a0a0a0a0f0f0f0f0f0f0f0fe0c0e0c0e0c0e0c0e0c0e0c0e0c0e0c
  | 0, 5 => 0xf0f0f0f0e0e0e0e0f0f0f0f0e0e0e0ef0f0f0f0a0a00000f0f0f0f0a0a0000f0f0f0f0a0a0a0a0f0f0f0f000000005050000050500000505000005050000e0e0e0e0e0e0e0e0c0c0c0c0c0c0c0ca0a0f0f0a0a0f0f0a0a0f0f0a0a0f0ff0f0f0f0a0a0a0a0f0f0f0f0a0a0a0ac0c0c0c0c0c0c0c0f0f0f0f0f0f0f0f
  | 0, 6 => 0xe0e0c0c0e0e0c0c0e0e0c0c0e0e0c0c000000003030303000000000303030300000000505050500000000050505053030303030303030000000000000000e0e0e0e0e0e0e0e0000000000000000f0f00000a0a00000f0f00000a0a0000a0a0a0a0a000a000a0a0a0a0a000a00f0f0f0f0a000a000f0f0f0f0a000a00
  | 0, 7 => 0xf0f0f0f0f0f0f0f0c0c0c0c0c0c0c0cf0c0f0c0f0c0f0c0f0c0f0c0f0c0f0cf0f0f0f0f0f0f0f0f000f000f000f00101010101010101010101010101010100f000f000f000f00000000000000000000000000f000f00000000000f000ff0f0f0f0f0f0f0f0f0f00000f0f0000f0f00000f0f00000000000000000000
  | 0, 8 => 0xf0f0f0f0f0f00000f0f0f0f0f0f0000f0f0c0c0f0f0c0c0f0f0c0c0f0f0c0cf0f0f0f0f0f0f0f0f0f0f0f00000000f0f0f0f0f0f0f0f0a0a0a0a0a0a0a0af0f0a0a0f0f0a0a0f0f0a0a0f0f0a0a
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xa08084406080804
  | 5, 0, 0 => 0x120808034a644821a29458904385298120870d51234b9414a241162a29448e1a50528904042065120898d14a2c4921029458904208a89042001051e1410114a0870d182945830404528904203865
  | 5, 0, 1 => 0x249081a294589046c528904206915
  | 6, 0, 0 => 0x120910e1a2984a6103408a612084251a299209043408a612206a328298589042110a612084153c298482108c5066042009e182987890404f0a6302410844359089042068a612084201a2985890420f8a6120809e3a298482103451c6
  | 6, 0, 1 => 0x120840a0c41848210ac68a6302440d02518189043408a6302410802198482107cf0a6162410846298482103550a6043409d1829810d023051a61220094141994890420f0a65060482100584a70434a8a6002410e1a294c0904206a36
  | 6, 0, 2 => 0x1e2410d62299809042068a65e2c4821029858904205106302c48210059709042068a65a241081a298482103560a630241081a4185891004a0a6522410d3a299489043451a60420695182984881a5051061e2410d2a29848210045006
  | 6, 0, 3 => 0x1e2410d4629848210345336120841e1441921812086816302410802798482642068a6122009e28298108443460a61e241221a2984821a0450464260482103581081a7c60a6120910d3a298482108cf0a6120910d146987890434f8a6
  | 6, 0, 4 => 0x103409418298482105450661e2468128298108023050665024108022984821035a8a61e2410114198c09043409d6302410d0269848210045346123409d2829848d025051a6120809d141981081a8c60a6120808a341984881aa8a0a6
  | 6, 0, 5 => 0x522440d28299789042068a612e440d02e1848210dc68a612084016c2994890420506630241081a0581081a3051061e2410d14418c0904206956122068128298c02103408c616241013a298c0f120868161624101146984881a54a0a6
  | 6, 0, 6 => 0x120840d7829848210345076122110d28298482027851a6120868114ed8c09042069f60a24108022984881a7ca0a630a4482103584821a05d0a6120841f141985890420a8a6
  | 7, 0, 0 => 0x241081a54530004206811829800f120868114c004821a04e8a652241081a0453890421f8d0229c009043408a34c241081a0453871209f081a04538904206812829cc09042068114e3c482103408a716241081a04538012084013c2984a7042068114e2413d103408a7
  | 7, 0, 1 => 0x241081a288344120840d0229c4c3042068114e00c0904206816002440d02505309720840d0229c009042008a0cd08482103408a700241081a8c530904206c10229c009042110d14c26002103408a700241081a7c530052241081a298009042068114c24108443408a7
  | 7, 0, 2 => 0x589042008a6
  | 8, 0, 0 => 0x482103408a6
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 32
  | 5 => 39
  | 6 => 46
  | 7 => 53
  | 8 => 46
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 124 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 7 0) :: stateWires n (ids >>> 7)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x1ce71000000000007e000000000007e7fff8000e0f8000000000e0f807fff8000ff00000007ffc1ce71666666ca0007e00000000
  | 0, 1 => 0xe0f807fffff0300e007e007e030007e787878f3fffff80007fff0007e7ffff8f3fffff80000000000007fff8000e0f807f807f03
  | 0, 2 => 0xf807f80660300000780078f300e006600660200fffffff800300e007e7e7e031c00000007ef81ce7f000000001ce7100000000
  | 0, 3 => 0xe318e99999935fff818787870c1f07f807f80fce318e8000000000e007f807e03e0f800000000000e007ffffe03000007fffffff
  | 0, 4 => 0xfff807f807fffff000000000001c00000007ef8e0f807fffffff1c000000066c81ce7f7e7e7efb1ce717fffffff00e7e7e787ef3
  | 0, 5 => 0x1ce7f7ffffefb1c0007fffe6c81ce717fff8000e3000000019341ce7f787878f31cfffffffe6cb1ce717fffe6ca0007e7fffffff
  | 0, 6 => 0x1c07e78787efbfff818000070ce318e80001935fff81800000001ce7f000000001c000000066c800e006666660200e007fffe602
  | 0, 7 => 0xffffff87878f3e0ffe7ff87ff3fffffff807f03e3180818181041f07f800000001f07f800000fcfffff80007ffcff00000000000
  | 0, 8 => 0xff0007ffffffcff07e78787ffffffffffff8000fffffe66666caffe7166667ffe
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xbef79d5554482452fe505050a3d7bfffffffbfffafdbd5555403fafdbffffff5fff4242aaafffc3ce71666666cad7bffd55550a3
  | 0, 1 => 0xfafdbffffff5f68e927e007e03452fe787878f36d6b6000054a3d7bfffffffbfffffffd55554a392949ffffab5ce8f927f807f03
  | 0, 2 => 0x28f9277006603452b6782878f328e106600660200bdbd555000378edb7e7e7e5bff4242aaafffcfffffd55554a33ce7144444482
  | 0, 3 => 0xc318e99999935bad018787870c1706d807f80fcc318e91111021e8f927f807f03e8f9255005403fafdbffffff5f000002aaaab5c
  | 0, 4 => 0xfffb67faaffffff4242aaafffc7d4242a2a7ef8e8f927faaff5f3c420222266c87deff7e7e7efb3ce716eeeefde6defe7e787ef3
  | 0, 5 => 0xfffffffffffffbed69ffffefdcbef79ffffefdec3004088899347deff7c7c7cf33cffbf77766cbbef79ffffefde452fe7afafbff
  | 0, 6 => 0x7d6fe7a7a7efb28400000004004108600001021bad01850504007deff545454a3be4202aaaefdc38e516666664abaf59ffffef5e
  | 0, 7 => 0xffffffd7d7cf3edffe7ff87ff3fffffffd57fa382100818181041706d805500a005024000000a0fffffffffffffff424000054a0
  | 0, 8 => 0xffd6dfffffffcff6fe7afafffffffffffffffffffffff77776ebffe756eeefffe
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 52 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 52 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 69 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 69 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 69 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 69 then wireAt i else 0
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
  | 5 => 10
  | 6 => 87
  | 7 => 19
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xe8157fb2b3a1dfe7a32a6cd18f12343168cc09473f6a54c2317721852f6a5b2b2d7d302228ca7545
  | 6, 0 => 0xc015c6afbd59e7d6bcf948bdbcde4446bad819c4ba12d2b8b71ac66cb37edee2b25c8577b1f9aa30aa5a479ba98cc057a22e638c9edcd323936c464f92263c09904fc85d8e2dc611849e699d84574ada83d3314b7dacd9be7d0f120e7c11cded7a82c5b973adf5ec739f5dad6dc92940696640f264ddfa9662b20a1860d528e85ebc9a965cb6eefa5ba01ca4595bf14b569c0c2d5213c5d1517146764d73d5954819b5bd47daa91641e4e9c03ec86bce3db772c03a6bb223374f343131c799aa2c3c2ef52adad7442a91b45b291c484a25f99cd3202033551ff75add1f4c9cc91f05e4e41ec4965410c68f3a07cc8ec406d6224f06381e050103a953006bb0cc
  | 6, 1 => 0xfd0a4722fbb70e1af9f77045f86dfaf5f6b6c764eff76e00ee0e3d00edf9ddc2e8ecd955e2a9b6aee10f016fdf0605d7deb3bc9adead62f0de5dd428da2b763ed4ccd2b4d1a44cfacd32cbf3cc6704b5cb1180a7c71ce7d4c19369e0
  | 7, 0 => 0xe388f41bce6c705ec8901368acf257f69c90aff18dcd670d8048d7967d4e94aa5f6186d85ae762a94e9cd5044b992bdd31d42deb2748436a1a1e1dce17019fdc11d9147d05e26ce301e41728
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x1000040000c000040101
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 19 (i % 32)
def CV : Nat → Nat → Nat
  | 5, 0 => 0x1209208
  | 6, 0 => 0x24a6e18c924a91451989b489
  | 6, 1 => 0x30889a50a84c25a4a24596e2
  | 6, 2 => 0x998526e44cb6914a2
  | 7, 0 => 0x1135127234512cc
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 8 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_114 roots_114 5 s ws hint
  | 1 => checkCutEntry dom_121 roots_121 6 s ws hint
  | 2 => checkCutEntry dom_91 roots_91 6 s ws hint
  | 3 => checkCutEntry dom_122 roots_122 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 3 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_123 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_114 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_121 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_91 _ hc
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
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 2 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 19 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 3 16 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 19 → Z 5 i = true := (range_split z5_0 z5_16)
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
private theorem z6_96 : ∀ i, 96 ≤ i → i < 108 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 12 96 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 108 → Z 6 i = true := (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split (range_split z6_48 z6_64) (range_split z6_80 z6_96)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 32 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_32 : ∀ i, 32 ≤ i → i < 33 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 1 32 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 33 → Z 7 i = true := (range_split z7_0 (range_split z7_16 z7_32))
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
  scr dom_123 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_123 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_123 roots_123 goal_123 9 := by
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

theorem low_123 : Lower dom_123 roots_123 goal_123 9 := S_123.noCircuit

theorem low_125 : Lower dom_125 roots_125 goal_125 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x30303030303030303030303030303030, 24, 28)] (by decide +kernel) (by decide +kernel) low_121

namespace S_126
def pairsG : List (Nat × Nat) := [(10, 74), (12, 28), (12, 76), (14, 30), (14, 78), (16, 48), (18, 50), (18, 82), (20, 28), (20, 52), (22, 30), (22, 54), (22, 86), (24, 28), (24, 56), (26, 30), (26, 58), (26, 90), (32, 48), (32, 96), (34, 50), (34, 98), (36, 52), (36, 100), (38, 54), (38, 102), (40, 56), (40, 104), (42, 58), (42, 106), (44, 60), (44, 108), (46, 62), (46, 110), (64, 96), (66, 74), (66, 82), (66, 98), (68, 76), (68, 100), (70, 78), (70, 86), (70, 102), (72, 74), (72, 76), (72, 104), (80, 82), (80, 112), (84, 86), (84, 92), (84, 116), (88, 90), (88, 92), (88, 120)]
def r1sG : List Nat := [10, 12, 12, 14, 14, 16, 18, 18, 20, 20, 22, 22, 22, 24, 24, 26, 26, 26, 32, 32, 34, 34, 36, 36, 38, 38, 40, 40, 42, 42, 44, 44, 46, 46, 64, 66, 66, 66, 68, 68, 70, 70, 70, 72, 72, 72, 80, 80, 84, 84, 84, 88, 88, 88]
def r2sG : List Nat := [74, 28, 76, 30, 78, 48, 50, 82, 28, 52, 30, 54, 86, 28, 56, 30, 58, 90, 48, 96, 50, 98, 52, 100, 54, 102, 56, 104, 58, 106, 60, 108, 62, 110, 96, 74, 82, 98, 76, 100, 78, 86, 102, 74, 76, 104, 82, 112, 86, 92, 116, 90, 92, 120]
def mpG : Nat := 0x3fffffffffffff
def pool6G : List Nat := [41877110939696, 77077857573962, 96955032809568, 24388004104732, 92549136142896, 46292337583152]
def xsM : List Nat := roots_126.map (· &&& dom_126)
def goalM : Nat := goal_126 &&& dom_126
def NN : Nat → Nat
  | 6 => 4
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 6, 0 => 0xef1d8f74d37497c9a2731a4e4900c2cb
  | 7, 0 => 0x14e06d24
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaaaaaaaaaaaaaaaa0000000000000001111111111111111000000000000000000000000000000002aaaaaaaaaaaaaaad5555555000000005555555500000000aaaa0000aaaa0000aaaa0000aaaa000154015401540154015401540154015402828282828282828282828282828282844444444444444444444444444444444
  | 0, 1 => 0x2aaa80002aaa80002aaa80002aaa91111111111111111111111111111111
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 6, 0, 0 => 0x4210976432187643217665432106
  | 7, 0, 0 => 0x4321076
  | _, _, _ => 0
def stateW : Nat → Nat
  | 6 => 28
  | 7 => 28
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 127 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfffff000000000007380000000000000ffffffffc00003fffc0000ff0000000fff8383803fc03e01f1c1f0f0f007c780073b33339cd9
  | 0, 1 => 0xfffffff0007fff8c4cccc6326
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfffffaaaa8425494f3a222210910000055557bdaa4a4a7fffd4a60ff0845555fffaba394bfc03e51f5c5f0f0f02fc7894f3b33339cd9
  | 0, 1 => 0xf7baaaa000576b0c4cccc6326
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 54 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 54 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 10 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 10 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 10 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 10 then wireAt i else 0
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
  | 6 => 8
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0xfb022fcef1c05751c9dcc0d1ade52d5477c76deb6cc792ab6062228414e06d24
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 6, 0 => 0x9401
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 5 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_94 roots_94 6 s ws hint
  | 1 => checkCutEntry dom_122 roots_122 6 s ws hint
  | 2 => checkCutEntry dom_114 roots_114 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 2 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_126 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_94 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_122 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_114 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_126 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_126 goalM u ys) : RunD dom_126 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_126 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
private theorem z5 : ∀ i, 0 ≤ i → i < 0 → Z 5 i = true := by omega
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
  scr dom_126 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_126 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_126 roots_126 goal_126 8 := by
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

theorem low_126 : Lower dom_126 roots_126 goal_126 8 := S_126.noCircuit

namespace S_127
def pairsG : List (Nat × Nat) := [(10, 74), (11, 75), (12, 28), (12, 76), (13, 29), (13, 77), (14, 30), (14, 78), (15, 31), (15, 79), (16, 48), (17, 49), (18, 50), (18, 82), (19, 51), (19, 83), (20, 28), (20, 52), (21, 29), (21, 53), (22, 30), (22, 54), (22, 86), (23, 31), (23, 55), (23, 87), (24, 28), (24, 56), (25, 29), (25, 57), (25, 89), (26, 30), (26, 58), (26, 90), (27, 31), (27, 59), (27, 91), (32, 48), (32, 96), (33, 49), (33, 97), (34, 50), (34, 98), (35, 51), (35, 99), (36, 52), (36, 100), (37, 53), (37, 101), (38, 54), (38, 102), (39, 55), (39, 103), (40, 56), (40, 104), (41, 57), (41, 105), (42, 58), (42, 106), (43, 59), (43, 107), (44, 60), (44, 108), (45, 61), (45, 109), (46, 62), (46, 110), (47, 63), (47, 111), (64, 96), (65, 97), (66, 74), (66, 82), (66, 98), (67, 75), (67, 83), (67, 99), (68, 76), (68, 100), (69, 77), (69, 101), (70, 78), (70, 86), (70, 102), (71, 79), (71, 87), (71, 103), (72, 74), (72, 76), (72, 104), (73, 75), (73, 77), (73, 89), (73, 105), (80, 82), (80, 112), (81, 83), (81, 89), (81, 113), (84, 86), (84, 92), (84, 116), (85, 87), (85, 93), (85, 117), (88, 89), (88, 90), (88, 92), (88, 120)]
def r1sG : List Nat := [10, 11, 12, 12, 13, 13, 14, 14, 15, 15, 16, 17, 18, 18, 19, 19, 20, 20, 21, 21, 22, 22, 22, 23, 23, 23, 24, 24, 25, 25, 25, 26, 26, 26, 27, 27, 27, 32, 32, 33, 33, 34, 34, 35, 35, 36, 36, 37, 37, 38, 38, 39, 39, 40, 40, 41, 41, 42, 42, 43, 43, 44, 44, 45, 45, 46, 46, 47, 47, 64, 65, 66, 66, 66, 67, 67, 67, 68, 68, 69, 69, 70, 70, 70, 71, 71, 71, 72, 72, 72, 73, 73, 73, 73, 80, 80, 81, 81, 81, 84, 84, 84, 85, 85, 85, 88, 88, 88, 88]
def r2sG : List Nat := [74, 75, 28, 76, 29, 77, 30, 78, 31, 79, 48, 49, 50, 82, 51, 83, 28, 52, 29, 53, 30, 54, 86, 31, 55, 87, 28, 56, 29, 57, 89, 30, 58, 90, 31, 59, 91, 48, 96, 49, 97, 50, 98, 51, 99, 52, 100, 53, 101, 54, 102, 55, 103, 56, 104, 57, 105, 58, 106, 59, 107, 60, 108, 61, 109, 62, 110, 63, 111, 96, 97, 74, 82, 98, 75, 83, 99, 76, 100, 77, 101, 78, 86, 102, 79, 87, 103, 74, 76, 104, 75, 77, 89, 105, 82, 112, 83, 89, 113, 86, 92, 116, 87, 93, 117, 89, 90, 92, 120]
def mpG : Nat := 0x1fffffffffffffffffffffffffff
def pool6G : List Nat := [42980934311984, 80570722962506, 80466670132301, 29889908001820, 93660777099360, 92549152985904, 93574843735129, 93764661627474, 93652219736672, 77077874416970, 25491827477020, 80630617623129, 93660743086176, 97063397366858, 80570723422794, 77163840352608, 45188548810288, 24388020953392, 73783634697290, 24392315854896]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 6 => 25
  | 7 => 453
  | 8 => 333
  | 9 => 30
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 6, 0 => 0xf5d78a13edc6dac3eb44f827e704dad0c276be65b96108cfb1c02771aefd03b2ac3da0039032e2458732e83882ff92a0789afcba70b1e1714cf267634448fc8943cb974c42e11abd3f9aa6283e5f16e03701c371185988f8108c6d93055d664b03eb20ac
  | 7, 0 => 0x1f951b0b1e6fda161e4bb9171e40eba91cd9d5571caf01861c5b2ca51c355ec21c1edb651c0f84c21be5404a1be3ded31baf46be1baa94c31b6db82a1b4ae3291a156fdb190d62d617bf34b417a6ddae178e88c91771ffda16ebb48e165ad6cc15efc27f158ea45c152e337513675ed81361064e13525e141200980a110d86001092fa65101631ce0ffd77280fd7ca140facef040f9f9f670f4dab8f0c5044100b4e86960b4507a70b0bcbd80a03363809ecdd2d08ff05a50891d3ec087b508f07c812d807afb53306e6a5af061fa530060dadcc05d95f5205b0d54a05356f3f049c212e040352d803f8ce19038237f1034829b801c8edaf017b855d01261974
  | 7, 1 => 0x446036eb43eb0c78434e2aa44316f3cd4313e07742bf322f41d1236f40d2088b40b38b233fea01423ea2494b3e7ea2cb3e5784fc3dfc73db3d45f12b3d3953f53d306db33b8dcaae3af7f12a3adc471f393dcc743927368d37d726b937af075b37410ef136ae2358367e9fd2365aa9d435fff72034f5a8ff34b1ebf23352c39633153461325fc724323e307631e4767f318250eb30c187482f3605002e2d98992e1b1a982dd213f62dd1e7c02cf997152c4f33532c46766c2b71bea22adb17f528fb3b442879f2b5285c4dd92773b8db2738bc49267a268c25fbf88525ea264325c134f6255a9f6a24b2ba812277646122508b89222105b11ff036351fb27847
  | 7, 2 => 0x6af397156a7750716a5d6d8d69d17f0b69a1ff316929db1068f996fa675cdf6967429e4466e948406620dbfc66028f3c64e7d4c56482279c630a18df6200f11861b207b2612176f46107235260b4ef9f603d677f60171ebd5e240f755e0501665ddd122b5cdf973d5c5f2fc45c5e381e5bd7019d5bc1c96e5bbb63e35bbae5095a25d20559fde2ca595a8fb5593190ac5830b5a357bbc010571f670656706fb255a24069555b6abc5462dc165410e65d54101a5e517d032a50b72e214fd0fd9e4f3155844ecd5d2c4dcfdff64d9dd3c94d5727714ce1574a4cafc42b4bec6c984b5bdbda4a80849f4a77870c4991c11b485b9b8f480d3d3747bfe5134776b23b
  | 7, 3 => 0x919a97cf9113a2ba8f4736618f0e14ce8f0d1f5a8ef1d9fd8ee76eb08e73314b8d32f1478c8f94688c4661908b9bc9e58b1197d989a68d6f880cee8687bc9a84878ee184875cc5a78746381b86e9adc286cf900d85ab29b384219e82841b1ca483273451829df33682649a208255a15a8215a08081a119188168d1ec8159c9f07fa386e27d475ee27caee35a7bd4fcb57b4e4f277b4e07a07acfa67579f31e1878bd0ef97825b27277f5cd54776d562d775bb92976f2570576b425d47603029973e0f25573a2ad4571d703ac71ca9ab871809d01713c407e708c04e0706e710570695d326ff9f4c36f7ac8ff6e93a4626e6c0d696c0254856bd440796b12ba75
  | 7, 4 => 0xb5a174f8b56f331db55bb435b54488cab4b86120b3dd09e5b2eb83eeb25f9167b2050e1db1d6f7a8b0b93c27b0ad8d9dafdf39f1af95b2a8af6debc9ae999dc1ae2171f4ad49e388ac9d4b7eac124d99abb50135aafffa6caa1d5a1caa06d6bfa96e0869a92d13a9a8b2df49a736751fa681b707a5f12649a58ed908a4d3afe8a46ae2b5a3c7c2c5a2d4b0bba16164ffa14e09a6a0331f3e9fe9ec669fe893649f73db939ef5815a9e6b8d929e522e459e176ecb9e103f359dede79d9d94ea5e9d833d0d9c952b279c5450049c115c8e9bd8e9f99bc9c8119b7673659b0d9c679a9c48d39a53094c9a383f6a99e7c5899907b8ee98d1428796ec295d96cabf27
  | 7, 5 => 0xdac56bb6da17b84ad9ec8cf9d9541a87d8b84927d7b888aed7b762f6d79fc674d6e674d7d66a4724d6024525d545c405d5221d85d39c51fed2866056d275bea4d2514c02d202a09cd066fb3cd0590796d0563805d045cd86cfb91ec9cf7d6142cf52e168cf007eb0ce763cc4cde4a846cdd1fc9ccc669e25cc3dd6abcc15e770cb214f4fc8c44279c825cba5c813aa97c7a59af4c67ed741c53386e3c4ffd09cc41bf71ac3aba13ac3246cf4c17e92afc047c27ebfcc71d9bfb5d86fbf33a383bf0d2c90be6838b1bb173b15bace1b3bba92a23bba307dcfba2541ddb9b17a84b98d5ddfb94cd0e8b9113bbdb89a4bd5b739b4d9b6783b91b655f301b5c9bb84
  | 7, 6 => 0xfd9c6aa0fd3cf676fd3b8b21fcd3c5d1fc6db308fc09642efb9fd784fb1b8d44fb0291e7f9d49f2af9bc3bd3f9477ba4f860be5ef855826cf84907b6f7c4f1aef6be1b59f6a6a6fdf635287ef59c2682f4c4b163f46e1d1ff380d692f3077764f2f00546f25e5fc3f11a2739effe0a6fefeb3a30efd50b66ef5f6388eefe3d26ed853575ed828e9eed4a3ecaec51b283ec0c0acfeb6b3dcfea0dd1fae9a35f3de95de944e9000c28e776c717e6311454e5d3c32de500e72fe3b596d1e3aa4360e2a40986e29b2344e2690cf4e1843e2ce164da7ce01c9ac7dfdd4bbcdea88205dda7b50cdd455094dd1950dedd191330dbef145fdbbbd8b2dbb46fdbdac952a4
  | 7, 7 => 0xff68985bff002d24feae58c2fe5d0d34fe354f6f
  | 8, 0 => 0x2c75d4d22c07c3d52b7606152b61d0852adb030f2a4383fa299e18fb2993b03c28e43b1e28d33cda283e128927b71d742770017727335ae82629e4ba252c39f925050bbd242898c823d66c0123d4433c22cbe4a5224ab559213adaef20d44a15209f6777204a08291f598dcd1de9b2d51d6cc1251cf51ab41bfa5e071b7a5e6c1afe2ed5191da05118f6971718d249fc182316f115c9f8f413b9b29913741cbf13525e14127e084312034bf411aa665d1134d98b10cf47f71088948f0dcb36fc0d7d6c860ca67d530a944c7d0a7c280e0a6e173a0a4627ff0a39349c084ce464082f42f2072f7f9a05133d1404f8aa720437229602c61e3b02b2e7c001dbcf08
  | 8, 1 => 0x5843cc14566fec9355d71e3d555817c9551bf51d54e7127f53af9a6d536d36bc528823fa528778155214412e51e8ca4850d3f8895030d8994f3dc68f4ee79c974a80849f48812873487a7262485d335648262bfc47aa86504729fcca467d24f34674aa7a465f838144cc331244a1f9124464ac9d426ce24241579f7d404bf1993fb6052e3f565a033ea9d6383e8e344a3e70b6583dc259163bef7fd43b772aa23b6203c23ac240543ab9038339b9f0063804dfb937599ab236650291351f28e7340a2dc333fa8a6f3380ffa73338a5e1331bd8e2326090e2321af59831f62cad31b1172131a90883316461b02e8161812dc2dfc42d8fa4172d85324f2d5db3a8
  | 8, 2 => 0x84a4eb098379858d82912c5381a0fddb81825f1680f8674380bf2f2980a4cea98059a2527fe33ba27eb1fcf27e29b6107cc8d37b7caee35a7c5139427be224367b71e4607b6994847b34b1e67a915ed17a4dbe1a7a4a86af79eed83c79478440790c87ae789c2ad67824a8177656ba3b75a33844756a51b37546e97a744b2fc673d6544572f0848b7168e670709007b37014b70e6e99fac66db13d6a6ccba2d86c3fb0cc6c2af97869a020e968cac95767c3833566a83bea66a00faf66337e2b65ac0cb865a3f96a62e15165623d59bb61c4ca09612176f45ed814615e46c38d5e10b92b5d2be6265d2251fb5cf92bd15bd7019d5a659f515a4f1bf45a3189ca
  | 8, 3 => 0xba094e04b8a6039ab6d8d75bb6b9fdb8b655f301b55cf615b54ee1f2b4e46663b288bb04b2716118b21132e4b1b9b89cafb0dd90afb0ccd5ae320383ad8f2f48ad512624acb3705eac857047ac6a2aeaabd1ae2faba938e9aa048108a87d0737a69ea38aa5979a20a4b1058ea3bc95ada2856c09a250b03aa0cdf1f5a09966279f9d36f59d99e6009d5b9bb69c702a6a9c5450049b27299199f3538199eba4729856c76d97c1956c971d106396bfd52d9462b9ff93ef512a936e5d7d92e0a5cc92b76c1d9258643392251e76913ca0a88f7e85b78f0d1f5a8f0439188d9263128cf9d90f8cf5db518bf9ac1f8b1197d98addefd2887fc317887d9a7e869920c3
  | 8, 4 => 0xf0c94cbff09436ceef83ac5cee43f5cfed4cb68ced235708ec628b55eb6e52dfe9b0e5b2e7484ecae6004226e5443967e3db6be9e2699555e11b01c6e0197569dffc3c88dff6d8e6df7e4a35de635fcdde1a2cf5dd999779dd2676c2db22e5a3d96314cbd962ace9d8bf007fd866e599d702bf77d6069045d4a1fb70d4555e61d4289873d4029aa7d3e96be5d3dcceafd2e7ae7fd1d1994ccfe6bf07cd8669b3cd75390ecd6a2309cd1adb1fcca371dacc498e70cb078035caada87dca6f605dca247a61c887f139c7d6cdfec7a1eb60c749d4ecc6ff1725c57678aac541960cc4fea445c35c2706c25b793ec2054b3fc0b1d38bbdadf2e6bc61b383ba5dd02c
  | 8, 5 => 0xff11ddb5fe02d276fde618fefdae81a5f855826cf7c4f1aef5d284e5f50052a3f4a87c20f39a63bcf16dda4df1551f9cf0ca0198
  | 9, 0 => 0xf4ea3e47ebbf6fd7dec9a6b6ddcd7784d54d50f2d292fa8ecd3d5fe9cd087d4bcbc2a3a1be137c31b777c4cfb398956eaa179779a11191f4904481bd6aa615615e7a48b85c19f3644328eb013f2081f13d421e44343d60ba31caa44b2efa42272a92cbe425b09a1412859ef0120d0f3e0a79ceff06b831c8
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xfefefcfcfefefcfcf0f0f0f0f0f0f0f0ccccccccccccccccccccccccccccccccffffffff00000000ffffffff00000000ffff0000ffff0000ffff0000ffff0000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0cc33cc33cc33cc33cc33cc33cc33cc33aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaffffffffffffffff0000000000000000
  | 0, 1 => 0xeeeeffffeeeeffff0000000000000000ffff0000ffff00000000ffff0000ffff0000000000000000ffffffffffffffffeeee0000eeee0000ffff0000ffff0000ffffffffffffffffffff0000ffff0000fafaf0f0fafaf0f0f0f0f0f0f0f0f0f0ffff0000ffff00000000000000000000ff00ff00ff00ff00ff00ff00ff00ff00
  | 0, 2 => 0xeecc0000eecc0000eecc0000eecc0000fcfcfcfcfcfcfcfcf0f0f0f0f0f0f0f0eecceecceecceecceecceecceecceecceeee0000eeee00000000000000000000ccccccccccccccccffffffffffffffffcccccccccccccccc0000000000000000aaaaffffaaaaffff00000000000000000000ffff0000ffff0000ffff0000ffff
  | 0, 3 => 0xff00ff00ff00ff0000ff00ff00ff00ffcccccccccccccccc3333333333333333eeeeeeeeeeeeeeee0000000000000000eecceecceecceeccaa00aa00aa00aa00cccc3333cccc3333cccc3333cccc3333cccc0000cccc0000cccc0000cccc0000eeeecccceeeecccc0000000000000000ffffccccffffccccffffccccffffcccc
  | 0, 4 => 0x33333333333333333333333333333333aaaaaaaaaaaaaaaa0000000000000000aaaa0000aaaa0000aaaa0000aaaa000000ff00ff00ff00ff00ff00ff00ff00ff0000ffff0000ffffffff0000ffff000033333333333333330000000000000000ff0000ffff0000ffff0000ffff0000fffefef0f0fefef0f0f0f0f0f0f0f0f0f0
  | 0, 5 => 0x33333333333333332222222222222222aaaaffffaaaaffffaaaaffffaaaaffffaaaa0000aaaa0000ffff0000ffff0000eeeecccceeeecccceeeecccceeeecccceeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeffccffccffccffccffccffccffccffccee00ee00ee00ee00ee00ee00ee00ee00aa00aa00aa00aa00aa00aa00aa00aa00
  | 0, 6 => 0xaaaaaaaaaaaaaaaaaaaa0000aaaa0000ffffffffffffffffff00ff00ff00ff00ff00ff00ff00ff000000000000000000aa00aa00aa00aa00ffffffffffffffffffffeeeeffffeeeeffffeeeeffffeeeeeeee0000eeee0000eeee0000eeee0000ffffffff00000000ffffffff0000ffffcccccccccccccccc8888888888888888
  | 0, 7 => 0x55555555555555555555555555555555aaaaaaaaaaaaaaaaffffffffffffffffffffaaaaffffaaaaffffaaaaffffaaaaaaaaaaaaaaaaaaaa8888888888888888eeeecccceeeeccccaaaa0000aaaa0000cccccc00cccccc00cccccc00cccccc0011115555111155551111555511115555aaaaffffaaaaffff0000ffff0000ffff
  | 0, 8 => 0xffffffffffffffffcccccccccccccccceeee0000eeee0000aaaa0000aaaa0000ccccffffccccffffccccffffccccffff0000cccc0000cccc0000cccc0000ccccaa00ffffaa00ffffaa00ffffaa00ffffaaaaffaaaaaaffaaaaaaffaaaaaaffaaffffff00ffffff00ffffff00ffffff00ff000000ff000000ff000000ff000000
  | 0, 9 => 0xcc00cc00cc00cc00cc00cc00cc00cc00cccccccccccccccccc00cc00cc00cc00aa88aa88aa88aa88aa88aa88aa88aa88cccccccccccccccccccc0000cccc0000f0fff0fff0fff0fff0fff0fff0fff0ffaaffaaffaaffaaffaaaaaaaaaaaaaaaaeeeeeeeeeeeeeeeeee00ee00ee00ee0022222222222222220000000000000000
  | 0, 10 => 0xaaaaaa00aaaaaa00aaaaaa00aaaaaa00aa00aa00aa00aa00aaaaaaaaaaaaaaaaeeeeaaaaeeeeaaaaeeeeaaaaeeeeaaaa55554444555544445555444455554444eeccaa00eeccaa00eeccaa00eeccaa00eeeeee00eeeeee00eeeeee00eeeeee00ee00ee00ee00ee00aa00aa00aa00aa00aaaa8888aaaa8888aaaa8888aaaa8888
  | 0, 11 => 0x11111111111111115555555555555555ccccccccccccccccffffccccffffcccc000000000000000000ff00ff00ff00ffaaaaaaaaaaaaaaaaaa00aa00aa00aa0055005500550055005500550055005500aaffaaffaaffaaffaaffaaffaaffaaff22222222222222222222222222222222f0fff0fff0fff0fff0f0f0f0f0f0f0f0
  | 0, 12 => 0xeeaaeeaaeeaaeeaaeeaaeeaaeeaaeeaaeeeeeeeeeeeeeeeeaaaaaaaaaaaaaaaaccccccccccccccccccccffffccccffffaaaaaaaaaaaaaaaa0000aaaa0000aaaaddccddccddccddccddccddccddccddcc5555555555555555550055005500550055550000555500000000000000000000aaffaaaaaaffaaaaaaffaaaaaaffaaaa
  | 0, 13 => 0x3333000033330000333300003333f0f3f0f3f0f3f0f3f0f3f0f3f0f3f0f3aaffaaffaaffaaff000000000000000011111111111111111111111111111111aaaaaaaaaaaaaaaaaaffaaffaaffaaff3333333333333333ffffffffffffffffeeeeeeeeeeeeeeeeffffffffffffffff11113333111133331111333311113333
  | 0, 14 => 0xaaaa8888aaaa8888aaaa0000aaaa000000000000000000003333333333333333aaaaaaaaaaaaaaaaffffaaaaffffaaaaeeeeeeeeeeeeeeeeeeee0000eeee000033333300333333003333330033333300aaaaaaaaaaaaaaaaeeeeeeeeeeeeeeee1111ffff1111ffff1111ffff1111ffff55550000555500005555000055550000
  | 0, 15 => 0xccccccccccccccccccffccffccffccffaaeeaaeeaaeeaaeeaaeeaaeeaaeeaaeeff00ffffff00ffffff00ffffff00ffff0000ff000000ff000000ff000000ff00aaaa0000aaaa0000ffffffffffffffff55555555555555554444444444444444ffffffffffffffffaaaaaaaaaaaaaaaaaa00aa00aa00aa00ff00ff00ff00ff00
  | 1, 0 => 0xffccffccffccffccff00ff00ff00ff005555555555555555000000000000000033333333333333333333000033330000aa88aa88aa88aa88aa00aa00aa00aa00aaaaaaffaaaaaaffaaaaaaffaaaaaaff11111111111111110000000000000000aaaaaaaaaaaaaaaaaaaaffffaaaaffffccccccffccccccffccccccffccccccff
  | 1, 1 => 0xeeeeeeeeeeeeeeeeccccccccccccccccf0f0f0fff0f0f0fff0f0f0fff0f0f0fff0fff0f0f0fff0f0f0fff0f0f0fff0f0eeeeaaaaeeeeaaaa0000000000000000ffff0000ffff0000ffffffffffffffff0000000000000000ffff0000ffff0000ff00ff00ff00ff00ff000000ff00000033333333333333333300330033003300
  | 1, 2 => 0xff000000ff000000ff000000ffeeeeffffeeeeffffeeeeffffeeeeffffaaaa0000aaaa0000000000000000000000330033003300330033003300330033aaff0000aaff0000aaff0000aaff000011111111111111113333333333333333aaaaffffaaaaffffaaaaaaaaaaaaaaaaf0f0f0f0f0f0f0f0f0fff0fff0fff0ff
  | 1, 3 => 0x11110000111100001111000011110000ffccccccffccccccffccccccffccccccaaaaaaaaaaaaaaaaffaaffaaffaaffaaffffcc00ffffcc000000000000000000ccccccccccccccccddddddddddddddddaaaaeeeeaaaaeeeeaaaaeeeeaaaaeeee55445544554455445544554455445544ccccccccccccccccffccffccffccffcc
  | 1, 4 => 0xaaaaaaaaaaaaaaaabbbbbbbbbbbbbbbb1111111111111111ffffffffffffffffff00ff00ff00ff00ffffffffffffffff0000000000000000ff00ff00ff00ff00eecceecceecceecc0000000000000000ffffffffffffffffeeeeeeeeeeeeeeeeff00ff00ff00ff00ff00ffffff00ffffcccccccccccccccc0000cccc0000cccc
  | 1, 5 => 0xaa00aaaaaa00aaaaaa00aaaaaa00aaaa11331133113311331133113311331133eeee0000eeee0000cccc0000cccc00000000ffff0000ffffffffffffffffffff00ff00ff00ff00ff00ff000000ff0000aaaaffffaaaaffffffffffffffffffffaabbaabbaabbaabbaabbaabbaabbaabbaa00ff00aa00ff00aa00ff00aa00ff00
  | 1, 6 => 0xddddccccddddccccddddccccddddcccceeeeaaaaeeeeaaaacccc0000cccc0000f0f0fcfcf0f0fcfcf0f0fcfcf0f0fcfcddddddddddddddddcccccccccccccccc00000000000000000000ffff0000fffff0fcf0fcf0fcf0fcf0fcf0fcf0fcf0fc0000000000000000ccccccccccccccccf0f0f0f0f0f0f0f0f0f0fffff0f0ffff
  | 1, 7 => 0xffffff00ffffff000000000000000000ffffffffffffffff0000ffff0000ffff0000ffff0000ffff0000000000000000aaaabbbbaaaabbbbaaaabbbbaaaabbbb55555555555555555555000055550000ffeeffeeffeeffeeffeeffeeffeeffee55555500555555005555550055555500aaaa0000aaaa0000aaaaaaaaaaaaaaaa
  | 1, 8 => 0xffffffffffffffffffffaaaaffffaaaaffffccccffffccccccccccccccccccccffccffccffccffcc000000000000000000000000000000005555555555555555ffffffccffffffccffffffccffffffccffaaffaaffaaffaaffaaffaaffaaffaaffff0000ffff0000cccc0000cccc0000ffffccccffffccccffff0000ffff0000
  | 1, 9 => 0xffffff00ffffff00ff00ff00ff00ff00ffffffffffffffffff000000ff000000ffffaaaaffffaaaa0000000000000000ffff0000ffff0000ff000000ff0000003333000033330000333300003333000000ff00ff00ff00ff0000000000000000ffffccccffffcccc0000000000000000ffffffaaffffffaaffffffaaffffffaa
  | 1, 10 => 0xffffffffffffffffffccffccffccffccffccffccffccffccccccccccccccccccffffff00ffffff00ffff0000ffff000000005555000055550000555500005555ffffffffffffffffffffccccffffccccffffffffffffffffffaaffaaffaaffaaffffffffffffffffcccc0000cccc000000ff000000ff000000ff000000ff0000
  | 1, 11 => 0xffffffffffffffffffffff00ffffff0033003300330033003300330033003300ffcc0000ffcc0000ffcc0000ffcc000000cc00cc00cc00cc00cc00cc00cc00ccffffcc00ffffcc00ffffcc00ffffcc00ffff0000ffff0000aaaa0000aaaa0000ffffffffffffffffcc00cc00cc00cc00ffccff00ffccff00ffccff00ffccff00
  | 1, 12 => 0xffffaaaaffffaaaaaaaaaaaaaaaaaaaa
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 6, 0, 0 => 0x5040803060f60013050408031d600050408161c006000508031b01006050408031a0019700051808031700600050408161500600050b0803061460013050c08030060005040803121160005080306100f60005080306010e6000d050c080306600050b080a06096000504080706006000504030201006
  | 6, 0, 1 => 0x52308030601600050803101211600050408031d2260005210306010060005040820060060005040306011f60005040803011e600050c08030600600130d050c08036
  | 7, 0, 0 => 0x340d05040803067000533080332060070031040803060100700050403013024007000504080327001d70005040803012f007000d05040803062e7000d05042d0803067000508032b2710007000508032c061000700130d050408032b70005042a032906007000d05080306251070005040328272400700050b0408031226700050403252400127
  | 7, 0, 1 => 0x133e0d05040803700053d0803320600700130504080301127000504080a060009700050408033c0012700050408033b0012700130d05080301107000508032e1000127000508033a0110007000504080306390070005080306381000700050803011000227000504030624001d700050b08030637097000536030601103570005032b062410007
  | 7, 0, 2 => 0x50408030022487000d05040306242670005040803473c12700050408032c00127000d050408032827700050408034600127000d0504080325127000508034501440070005040803064300700050803064210007000d050408032726700054140032b06007000d0504080329067003e050408030600700050408031500127000508033f1000127
  | 7, 0, 3 => 0x5081606011000700050408034c2800700050408034e3f007000d0508032b0610700050408034d2700700050b0803063f0970005044b01272400700050436030135127000504032b240012700050408034c00267000d0504080301307000504084b2b060070005042a08032c00700050403064a24007000d050403062824700050408034906007
  | 7, 0, 4 => 0xd05040803065670005080355061000700050408034728127000503012410001270005084b06011000700050408030654007000504080347122670005040803530600700050408035206007000504080351001270005040803502700700052a034f011000700051808031a280070005180803320600700051808031a00267000d05040803061d7
  | 7, 0, 5 => 0x50b030601240970005414003010012700050408035f00127000d050408032b127000d055e0408030170005040306015d35700050b0803012709700050803065c1000700050408035b270070005040816280012700050408035a2700700050403275924007000504580601240070005080306571000700050408160012267003e0d05080306107
  | 7, 0, 6 => 0x508030666100070005080306371000700050408036501007000504084b0100127000508033206100070005080306106400700050803065910007000504080363060070005042a08160100700050408030662007000d05040803064d700050408030600617000d05044b06012470013050408033f007000504034e012400700050408030660007
  | 7, 0, 7 => 0x504033f2724007000504080306001970005040803066b00700050408030600147006a0504080328007000d050408032759700050408035c0012700050408030600117006a05040803002670005040803570012700690d05040803067003e0d05040803127000d050408030650700050408030668007000d0504080367067000d0508030110127
  | 7, 0, 8 => 0x5040803370012700050b080332060070005040803063b0070005040803702700700050408034c3700700050408033200127000508031a016f00700050403066c240070013050403012400700050803062e10007000d050408034e017000504086e0601007000504030624006d70005040803276c007000d05040803065b7000d05040803065a7
  | 7, 0, 9 => 0xd050408033f2770005080327100026700130d05040803267000d05750408030670005080329061000700050408033a2800700050408037406007000504080328002270005040803064600700050408033a0026700050408030173007000d0504080372067000504080300262270005040306702400700050408031c0012700050408030671007
  | 7, 0, 10 => 0xd05040803066c700130d0504080301700050408034c3f0070005080301301000700050306282410007000d050408780306700050408032e00127000d050403063f2470005030624100026700050408030638007000504080377001270005080328271000700050408030100227000504080301761270005080325100012700130d05040803287
  | 7, 0, 11 => 0x5040803473f12700050403067e2400700057d0306017c00700054140033a01007000504081606002670069130504080300700050408034e2500700050b08030625097000d0504080306707003e0504030624007007b05040803060070005040803067a00700051808031a3f007000508030610001d7003e0504080327007000504080306791d7
  | 7, 0, 12 => 0x50403282400127000d050803061026700050408032700487000504080384001270005040324001226700050408030683007000d05040301272470005040803065f00700050408163f00127000504080306008270005044b2b06240070005040803068100700050408038001007000504081606280070005040803290012700050408037f01007
  | 7, 0, 13 => 0x13050408032500700050489030127007003e0d050408030670005040306240086700050803064d10007000518031a012400700054b0601241000700050408030188007000504870816010070005040803001d12700050408032700867000504034c012400700050408033a5700700050408030185007000508032b1000127000d0508030628107
  | 7, 0, 14 => 0x50803275910007000504088e0601007000d05040803122670005040306602400700050416012400127006a050408033f007000504088d0601007000504080306008c70005080306501000700050408032c1a007008b058a08030601700050b08032b060970005080367061000700050408035900227000504035a272400700050403470124127
  | 7, 0, 15 => 0xd0504080306867000d051808031a017000508034e011000700050403252724007000d050408030112700050408034d001270005040803061c0070005044b012400127000d050408034c01700050803065b1000700050803065a10007000504038f062400700050408033206007000d05040803281270005040890060100700050408038f27007
  | 7, 1, 0 => 0x50408030693007000d05040816011270005040803062e007006a05040301240070005042d0803060070005040803069200700050803069110007000d050403065a2470013050408032b00700050408033a3f007000508032e271000700050b040803061d700050408033f0022700051808031a50007000d050489030601700050408035000127
  | 7, 1, 1 => 0x5040366240012700050403150624007000503063f2410007000d050408038f06700050b0803010912700050408035b0012700050408035a001270005040803152700700050b08034c01097000508033f27100070034050408030600700130d050408033f7000503062e241000700050b08030609957000504034f019400700050408033c27007
  | 7, 1, 2 => 0x5040816010009128000d0504980803017000540030601970070005080306701000700050408034c250070005080396061000700050436030127357000504032b2724007000504032c062400700050b89030601097000d050403062524700133e0504080300700050803066c100070013050803011000700050408032c27007000d0504080325277
  | 7, 1, 3 => 0x504080347251270005049e08032b00700050301272410007000d05049d080306700130d05040301247000d050803062e107050408030601009c800050408039b0100700050803069a10007006a0d05040803017000504033a0124007000518040803150070005040803069900700051808031a25007000504030124002270005040816063f007
  | 7, 1, 4 => 0xa60504080306007000504080347061d70005040816250012700a50504a4030601700050408030600a37000d050408036612700050408036c001270005040803a2061d7000d0504080315067000504a1030601007000508030110a0007000d050803063f107000d05040803063c7000504033f2400127000504080306001d70005040803069f007
  | 7, 1, 5 => 0xd0508030127107000504084b012700700055e040803010070005040803064a0070005080306a810007000d050408033a017000d05040803012270005041606012400700050803064310007000d0504032b06247000504080306a7007003e050803061000700054140030127007000d050408032b27700050408037000127000d050408032c067
  | 7, 1, 6 => 0xaa0504080306007000508034c011000700050489032b06007006a0504080325007000504080306a9007003e0d0504030624700050408035c27007007b0d0504080306700050408031706007000d0503060124107000508032810001270005040355062400700050408035727007003e0d05040803277000d050408033f12700050803100012267
  | 7, 1, 7 => 0xd050408160601700050b08030628097000d054140030601700050408034e00267000504085806010070005048d06012400700050b0803060926700050436034e01357000504080306ae00700050803061000867000504080306ad00700690504080306007003e050408030012700ac050b0803060170069130d050408037000504030601ab007
  | 7, 1, 8 => 0xd050403012412700050403066624007000d0504084b06017000504b206012400700050816011000127001305040803b1017000503065a241000700050403320624007000d05042a034f01700050408b00601007000504080337270070005080306af10007000508034701101270005890306011000700050408034e2800700050408033227007
  | 7, 1, 9 => 0x50489034c0100700050306252410007000504080306910070504081606010009800050408032e270070005040803b4060070005040803001286700050803252710007000d05040803065c700130d05040803257000d0504080306577000508038f0610007000508030601b309700050408033a2500700050408032500227000d0504080355067
  | 7, 1, 10 => 0xd0504080306377006a05080301100070005040803b706007000504080306b6007000504080306006d7000d0504080332067000504035a2400127000d0504080306597000508b506011000700130504080328007000504030693240070013050408030026700050403062e24007000575040803060070005048903010012700050803061000117
  | 7, 1, 11 => 0x508030601bebd700050436032b0635700050408034e5c00700050408039606007000504080306bc00700050803063c10007000504080306bb007000504ba032906007000504080306b900700050408038f001270005040803292700700050408160625007000d05040803066670005040803066c007000d0504080306b8700130504080301007
  | 7, 1, 12 => 0x504032724002670005080366100012700050408032b002270005080315061000705040803062500bf8
  | 8, 0, 0 => 0x504c208032b0600800000508030628100070005180408031a01008000504080306c10100800000d05040803063f700000508030610002670005040803063f270080005c004080301001280005040803660100128000005040301272400700050b04080306280080005042a0803010012800050408032b2906008000504080306016f00800050b040803060026800050803062e0110008
  | 8, 0, 1 => 0x518040803063f00800050408030601be008000504080347063c0080005c20803060110008000d0504080306250080005040803060100c5800050408030601c4008000d05040803061a01800003e0504080306007000504360803063f0080005c30408030601008000504032b060124008001305040803060100800050408030601b300800050408032b06001d800050408032b0127008
  | 8, 0, 2 => 0x504360803012700800130d05040803010080000050408034c010070005410408033a0100800054104080306002680005040803790127008000504080379013000800000d05040306012470005040306012724008000005040803280012700053d04030601240080000050408030012267000504360306010035800000d05040803012770005040803063f0009800053d0408030127008
  | 8, 0, 3 => 0x504c2080301001280005049e080306010080005c80408030601008008b0d05040803060180005c704080306010080005040803a2060100800057d0803060110008000504080347062800800050436030601240080005040803c6060100800000504080306008670000051808031a01007000d050408032b06018000504080347060026800050403067901240080005410408030628008
  | 8, 0, 4 => 0x3e0d050408030601800050b0408030637008000d05048a0803060180000050408160100127000d050408032b0600800050403060124000980005040803063f100080005040803061a250080000050403065a240070005040803550601008000518040306012400800050408030127000980000050408034701127000005048903060100700051804080301270080005040803062e10008
  | 8, 0, 5 => 0x3e0d05040803060080000050403062524007000d0504360803060180005040803060100ca8000d0508030601100080005042a08030628008000d05040803067901800000504080325270070005042a08030600268000504ba080306010080005040803060100c9800050408030628001280000050408038f060070005040803060012268000d050408030601278000d053d04080306018
  | 8, 0, 6 => 0x50803062e10007000504030601241000800006a050408030100700a5050408030601008000d05040803060109800050b040803063f008000d0518040803060180005c0040803060100800050487080301001280005040803066601008000541040803065700800050408030127100080005040803060100cd8000504080332060100800050408cc03060100800050408030127cb008
  | 8, 0, 7 => 0x50803061a01100080000050408032b270070000050408032c0600700050408ce03060100800000d050408030625700050408030625270080005040803062e01008000541044003060100800050408032b066c0080005043608034e01008000d0504080301001280005080345060110008000005040803660012700000504080315060070000050803063f100070005180408030650008
  | 8, 0, 8 => 0x518040803062500800000503060124100070000050408033f00127000504084003012700800000508030127100070000130d05040803017000504cf08030601008000d05040803060110800050b040306012400800050436080306250080000050408033a0100700050408030601760080000050408030100227000005043603060135700000504032b062400700050b0408030127008
  | 8, 0, 9 => 0xd050b04080306018000504080306d1010080000050408160601007000005414003060100700000d050408032b06700053d0408032b0600800050408030601001d80005040803060194008000508032b060110008000504080347063f008000508030601107c00800050408030601d0008000541040803063f008000504080306250009800050408030601970080005330408032b06008
  | 8, 0, 10 => 0x5047d0803060100800000d0508030601107000508030601271000800130d05040803060180000050408035506007000541040803012700800053d0803060110008000005040301240012700000504084b0601007000d0504080306b10180005043608032b060080005040803060100bf8000504d20803060100800050408032b06790080005040803060100228000005042a034f01007
  | 8, 0, 11 => 0x50487080306010080005360803060110008000504034706012400800050408032b06000980005040803012700358000508030601104400800050803067901100080005180408032b060080005042a0803063f00800050408032b010012800050408034701270080005410403060124008000504080306251000800003e0d050408030670005040803063f00128000d050408400306018
  | 8, 0, 12 => 0x504030601240012800050b04080306250080005040306012400ca80005d5040803060100800050408030601d400800000d0504080301127000005040803066600700053d04080301001280005040803012724008000508030601100009800051808030601100080000050408033206007000d050408030628008000d050408a40306018000d0504080306002680005d30408030601008
  | 8, 0, 13 => 0x5180408030100128000d05040803064f01800050408030600099580005080306011000bd8000005040803062e007000d050408030601358000504d7080306010080000050803062510007000d05040803470601800050408032b061000800050436080301001280005042a030601240080005040803790100128000d0541040803060180005040803d606010080005042a08030127008
  | 8, 0, 14 => 0x50b0408032b060080504080306010009359000d05042a0803060180005042a0803064d0080000050408032700267000504080306015d0080000050408032906007000d050408030601128000d050408030601248000504080306d9010080005040803061a28008000504080345060100800050b08030601000980005040803061a00268000504d8080306010080005040803010009128
  | 8, 0, 15 => 0x50408030601000912900050b08030601100080005040803470625008000504080301100012800000504080306001d70005040840032b0600800050408030601da00800000508032b061000700000504080301300070005410408030625008000005040306282400700a50d05040803060180000050403062400267000504080306016c00800000504080328270070000050408032500127
  | 8, 1, 0 => 0x5048a080306010080000050408032b0012700000d05040803062870005040803062827008000508030601be10008000504080306250012800000d050408030626700050408030627002680005040803012700228000533040803060100800050b0408030601098008b05040803060100800050840030601100080005db040803060100800050403060124d0008000504c208030127008
  | 8, 1, 1 => 0x50b0489030601008000d0504c20803060180000050408036706007000005080301100012700ac05040803060100800050408032b470600800050436080306280080005043608030600268000d05040803063f0080005410408032b060080005040803a22b06008000005044b06012400700050b04080301001280005042a08030625008003e05040803060100800050b0408034c01008
  | 8, 1, 2 => 0xd05040803012700800050803060110003580000050b08030601097000005040803065b007000005040803065a007000504ba08032b06008000508034706011000800050403060124dc00800050408030628000980000050408032759007000541080306011000800051804080306280080005040803060009268000518040803060026800050408032b06003580005040840030100128
  | 8, 1, 3 => 0x50408033f2700700050408030601cb00800050408030628100080005040803060100bd80005080306011000128000504080306100026800054104080301001280005080306012410008000504dd080306010080005040803061a3f0080005042a08032b0600800050408032b3206008000d05040306012400800050803064f01100080000050408034e0100700050408032b0624008
  | 8, 1, 4 => 0x5040803012400128000504080306e001008000005040803067000700050403061a0124008000005040803066c00700001305040803010070005df040803060100800050408030127de0080000050403063f240070005040803010035128000504360803065c00800052a08030601100080005040803470100128
  | 9, 0, 0 => 0xd0504080306010080504c208030601008000504080306280070005040803060026705042a08030601008050408030601001280504080306012400805040803064f01008050408030601003580504080347060100805410408030601008000504080301001270504084003060100800050803060110007050b040803060100800050408032b06007
  | 9, 0, 1 => 0x50408030601100080005040803062500705040803060100098051804080306010080504360803060100805040803067901008000d050408030601705040803060127008053d0408030601008050408032b0601008000504030601240070005040803012700705040803061a010080005040803063f007
  | 10, 0, 0 => 0x50408030601007
  | _, _, _ => 0
def stateW : Nat → Nat
  | 6 => 60
  | 7 => 68
  | 8 => 76
  | 9 => 68
  | 10 => 60
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 128 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 8 0) :: stateWires n (ids >>> 8)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xff803fffcff00ff00001ff81fe000001f87e787878787e0fc3cf0c0000000003fffffffc000000001fffc00000000000001ffffffc000fc003ff00ff00ff00001ff81fe07ff000781f8780787fe003c3f0c38e78e338b333333338e7199665fffffffffe00000000000000000
  | 0, 1 => 0xe39ffffff000000000000000007fff0000007fffffff8000000ffc0000000003ffffffffffffffffe1c7000000000000001ffffffc00ffffffffff00000000ffffffe0007fc01ff807f807f80000ffc0ff3fff800000000000000000000001e003f80001fffe0001ffc0003ff
  | 0, 2 => 0xff9f8780007e001fffe7f807f80000ffc0ff000078fc3f3f3f3c3c3fe7e1e7e61c7000000000000000000000000000003f0fcfffffffffffffffff800001f87e00000000000000000038e7fffffc000000000000000000003fffffffffffffe0000003ff
  | 0, 3 => 0xf001fc00000000ffff001fffe00000001f87e0787878781f03c30f038e78ff3f8000000000000000000003c7e1f999980001c700003320001fc0f030f0f0f0ffc1f8781e0000000000000000007e0fc3c00038e00fc3f000000000000000001fffc07e1f9e1e1e1e1fffffffc3
  | 0, 4 => 0xfffffc0f030f0f0f0f03e07861e071cf1c67100000000000000000038e0000000000000038e71990001ffc07fffe0001fffe003fffc000001ffffff00000000ffffffe007ffffe0781800000000000000003c0000ffffc0003ffffff80000001ff007fe01fe01fe00003ff03fc
  | 0, 5 => 0xfffffc0f030c0c0c0c038060418071cfffffffffffffff1ce332ffc38e000000000000003ffffff8001c7007e1f9e1e1e1e1ff3fcfbc30e39e3fcfefcfcfcfcff9fe7df9f800fff87e7ffff8787fffc3cffc0007800003f3f00003fe00007e60003c0000199980001c70000332
  | 0, 6 => 0xe39e38ce200000000e39c664007fffffffffffff80007ff0000fffc007f00000000000000000000000003c00001fffffffffffffffffffffe3fcfefcfcfcfcffffffff9871c000000000000007fcff3e0000000000003fffffffc0000007fe000007e1f981818181c0380c302
  | 0, 7 => 0xf1c61c731d333333331c6399a66871cf1c6717fffffffffffffffffffff8e338b33333333ffffffe641c73c719c581818181c0380c3020e3803f0fc00000000e39c664000000000000787800007e0fc3cf0fc71871cc74cccccccc01806099a1c73fffffffffffffe0000003ff
  | 0, 8 => 0xfffffffffff0f0f0f0fc1f879e1871c0000000000000071ce3320000007fffffffffffffff07e1e7fe000007e1f9e1e1e1e00000003c30001ffffffffffffffe380001ff871cffc6717fffe66671ce332ffffffff00003fffc0003fffffffffe00000000000000001ffc000000
  | 0, 9 => 0xf0f00000fc00001e1800001f87e787800007e00000f0c00078e0383333303038e7018664000007e1f800000001f83f0f0000ffe03ffffff00ffff001fffffe07fff1ffffe666666671ce332cc838e78ff3fbf3f00003fe00007e61c73c0180400000000000000000
  | 0, 10 => 0xe39e00000cccc0000e39c665990000f000006666666671ce332cc838e78e338b33333333fe7f9f665e38c00e0386060606038c7334c10001e00000cccc0000ff9f87999071cf000007e7e00007fcff3efcc0007800003333000038e00006641c700701c181818181c738ccb02
  | 0, 11 => 0xf1c61c0301333333331c6399a66800001f87e787878787fffffff0c00000000000003fffc007fff8001c73c719c599980001c70000332f0001c0000333300001c600006687fff1ffffe6667ffff1cffffcc838e7803008303030300e01810601ffc07fffffe01fe00003ff03fc
  | 0, 12 => 0xe39e38ce2fcfcccccff9c665f9871cf1fe7f6666666671ce332cc800000fc3f3fffffffff07e1e7fe1c73c719c599999998000000332f0001ff0fcf3f3f0f0fc7f879e7f8e30e398e999980000e30000337c718000000000000000000000001fffc719c599999999c73ffff32
  | 0, 13 => 0x1fc0f030f0f0f0f00000001e07ff01ff81ff807f87800ffc3ff03fff8ffffc00000000000000001e38c3806020606060600c03040c0e39e38ce2ccccffffe39ffff997ffffe0781fffffffffffffffffc38e78ff3fbfffffffffffffffffe38ff81e061e1e1e1e00c03043c
  | 0, 14 => 0xe380380e000000000e39c6640000000000000787878781f03c30f038e78e338b33333333ffffffe641c73c7f9fc00000001ff3fcf800fffffc00000f0f000003e07861e071cf1c6717e7e7e7e7fcff3efcfc71ffffffffffffffc018060fffe38c0000000000000038c733400
  | 0, 15 => 0x3f0fcf0f0fffffc1ffffe1871cf1fe7f66667e7e71cff3eccbc007ffffffffffffffff80007fe0003f80001fffe00000000003ff0e38000000ffffffffffffffffff8e30e398e981818180e01c0c307ffffffffff333333338e71996640003c00001fffe0001ffc0003ff
  | 1, 0 => 0xf001fff0fcffff0000ffe0001fff8e30e398e800000000000000003fffff03c0c000000000f81e18000003c701c199980001c700003320e39e3ffffccccffffe39c6659978e30e018080000000000000000038e78e338bffffffff8e71997fe000007ffffe1e1fffff83f0f3c3
  | 1, 1 => 0xe39e3fcfef0f0f0f0fc1f879e187e001ffffff807fff800ffc0ff03ff80ffc03fc03fc00007fffff81c73c719c400000000000000000fffe000000fffffffffffffffff8000000000000000007ffffff003c007f0000000000003ff8000001fffff81e061e1e000007c00003c
  | 1, 2 => 0x3ffff0000ffff000000000071cffffffffffffffffcff3effc38e0000000000000000000000001ffc001e0600001e1e0000f0c000ffe00000000000000e39fffe0078e30e01808787878781f03c30f038e7ffffff333333338e71996641f8007fe01fe01fffe003fffffc
  | 1, 3 => 0xf1c600000000000000006018200780001f87e787878787fffc3cf0c38e78e338bffff3333fff1997fffffc00000000000000000000000000003f0fcf3f3f3f3fc7f9fbe7871cf1fe7f7e7e7e7e71ce332fcfc00071c070ccccc0c0718e0619a000007e1f9ffffe1e1ffff0f3ff
  | 1, 4 => 0xe39e38ce2cfcfcfcfe3fc7e79f78e30e0180ffffffffffffffffffc007f00003ffffffffffffffffe0000000001fffe0001ffc0003ff0001e3f0fc000000000000000007ffffffffffe7e7e7e7fcff3efcfc007f00003ffffffffff80007fe000007e1f9e1e1e1e00000003c3
  | 1, 5 => 0x1e38ce2cccccccce380001997fff0e07818181878780303c303038e000000000000003f07e1e0000003fffffffffffffffffffffff0ffe03ffff00000000001fffe00071cfffffffffffffffffffffffc3fff8e3f8f33333f3f8e71f9e640003f80001fffe0001c700003ff
  | 1, 6 => 0xf1c603f0fcf0f0f0f0fc7f9fbe1871cf1c671000000007e0fc3c0003f000ffff3ffc3ffc0007fe07ffe38c3fe7fbe1e1e1e1f83f0f3c30000000000ffffffff0000001ff87e001fffe7f807ff8000fffcff00000000003c3c3c3c3f07e1e7861f8007fe01fffffffe003ff03ff
  | 1, 7 => 0xfffffc0000000000000000000007fffffffffffffffff8000000ffc0007fffffc000000000000000001c73ff1fc79f9f9f9fc738ccb3ef1c61c731d000000001c6399a007f1cfffe7f7ffffe7e7ffff3efffc718700000cccc0000718e6699a1c7000000199999999c738ccb32
  | 1, 8 => 0xffffffffffccccccccfffffff997fff01f87e787878787e0fc3cf0fc007ffc3f00000000000000000000000000006666666638c7334cdfffffff0fcfffff0f0fffffffffff1cffc6717fffe6667ffe332ffffff800000000000003f07e1e001fffc07e1f800000001ffffffc00
  | 1, 9 => 0xfffffc0000ffff0000ffe0001ffffffffffff800000007ff0000003ffff8e338800000000000000001fffc00000000000001ffc000000fffe0000000000000003e07860007ff01ffff800000000000000003fff80fc3f000000000000000001ffffff19c5ffff9999fffffffff
  | 1, 10 => 0xfffffffffffffff0f0ffff879fff800fff87e787878787e0fc3cf0ffffff0000000000003ffffff800000038e63a666666660000000cdfffffffffff0f0f0f0fffffffe1ffffffffffffffe6667ffe332ffffffffffffc00000003f07e1e0001ffc00000000000000003fffc00
  | 1, 11 => 0xffffffffffffff0000ffffffffff800fe00000787800001f00000f3c00000000000000003fffe1e000000007e1f80001e1e0003f0f000fffe000000f0f00000fffffffe1ffff0000000000000071ce332003ffffffffffc3c00003f00000787e003f80001fffe0001ffff0f3ff
  | 1, 12 => 0x1ffffc719c599999999c738ccb32
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x7ffaeffffcffa0ffa0b6bffd1ff912513f87e787878787e0fc3cf0e2494492a4ffffffffd25254b801fffd024090aaaaaaabffffffd544fc04bff00ff00ff0024bff81fe1492124d13f8780787fe02683f0c78e78e338b333333338e7199665ffffffffff5555555524240a2ab
  | 0, 1 => 0x3e7bffffffaaaaaaaa921205155ffff409024000000004909028000000000000155555555b7b7ebaa87cf5024090aaaaaaabffffffd54fffffffffffffffffffffffffffaffc65ffa07f807f80535ffe0ff3fffa04812000000002484814001e923f92a49fffe0001ffc9503ff
  | 0, 2 => 0x365a81204854545050ff9fa78a837e537fffe7fd07fd05a5ffe8ffcd96f9fd3f3f3f3c3c3fe7e9e7e67cf50240900000000124240a000224a27f0fcf5f5f5f5fdfffffeb912513f87e505050504809028a0c78e7ff7fdeaaaaaaaa0840105560002fdbf6f555555540000002ab
  | 0, 3 => 0xf491fc9524aaaa5555920952f55912513f87e52d2d2d2c8f93eba5cf9ef9ff3faa2a2a2a24848145466cb7cfe9f9d9d94141e72c4a3b3224b592f4b5a5a5a5afc1f878b41125009024282828287e0fc3c500f9ea9fc3f282828282484814507fffd4fe1f9ebebebebfffffffd7
  | 0, 4 => 0xddb5d80f030f0f0f0f03e07861e0f1cf1c67144444444410802088878e2040101111111138e719922016dc06d5b60001fffe0036afc0000017edfb7ffffffff6dedfafffeedaec07818505050501000000a3d242092a4d5556aaabff92a02a8fff597fe91fe01fe016d7ffa3fc
  | 0, 5 => 0xddb5d80f030e0e0e0e03806041c0f1cffeffbf777777771ce332eec78e204010155555557bff7fbaa87cf54fe1f9e9e9e9e9ff3fcfbd33e7be7fcfefcfcfcfcff9fe7df9fb6dfffafe7ffff8787fffd7cffcd047925093f3f00003fe12807e62823c1084199980001c70840332
  | 0, 6 => 0x1e39e38ce2cccccccce39c665997fffffffffffffd5557ffb568fffd247f25492aaa800024800005562823c10841bbbaaaabdfdbf5f76ffffe7fcfefdfdfdfdffffffffb9f3d4090242a2a2a2a7fcff3e5422494492a4ffffffffd25254b80044944fe1f9c1c1c1c1e03c0e383
  | 0, 7 => 0xe1c61c731d333333331c6399a668f1cf1c6716eeeeeeef7feff7ddbffff8eb3ab77777777ffffffeec3c73c719c591919191c4380c3223e7aa7f0fce4e4e4e4f39e675c9912512d836787828287e0fc3cf0f0610714c548c8c8c8c01806091a3c73ffbfef555555550420082ab
  | 0, 8 => 0xfffffffffffafafafafe1f879f59f3d4090242222222279cf33a440892dffffffebebebebf07e1e7d600004da169414141400000002831411fedfb7eeeeaaaae384201dd8f1cffcef37777666671ce332eeffffff6d5b3fffd5557fffffffffe921000000aaaa0001ffc950154
  | 0, 9 => 0x2000249024f0f00000fc04801e1912513f87e787850507e0b428f0c58678e1383333303038e709866444944fe1f9e1e1e1e1f83f0f3c34fee4bffdbff00ffff24bfffffe0fbff1f77de666777771cf33acc8f9ef9ff3fbf3f2a2a3fe5a947e6386380180410101010040000020
  | 0, 10 => 0x1e39e18460cccc4444e39c665990a08f042106666222271c6312cc8f9ef8eb3ab73737373fe7f9f6e5c38c08e0386262626238c7334c5365be1a468dcdc5050ff9fa79b91f3df2da367e7e2a2a7fcff3efccd047925093b3b00003ce10807663c714701c189898989c738ccb12
  | 0, 11 => 0xc184180301131313130c6198a26112513f87e7afafafafeffffff5c00000000000001555400254b8003c73c719c599991111c72848332e0801c1104333300001c60880668fbff1f77de6667ffff1cfbbfcc870c7003008303030300e01810609fdc97ffb7fe01ff54497ffa3fc
  | 0, 12 => 0x3e39e79ce6fcfcccccff9ce65f99f3df3fe7f7676767679cf33aecc89289fc3f3c3c3c3c3f07e1e7863c73c719c511111111042008222e2ca3ff1fcf3f3f0f0fc7f8f9e7f0e30e398e999991110e314483378718008020000000004008040003effc759d59999bbbbc73eeff32
  | 0, 13 => 0x1580f030a0a0a0a00000001427f225ff81ff807f87925ffc3ff07dff8fbbee2222aaaa08481444583083006020606060600c03040c1e39e38ce2ccccdddde39d76f996edaec0781afafafafb7f6fd75f0f9ef9ff3fbf7f7f7f7fffffffef830ab01e061616161600c03042c
  | 0, 14 => 0x1e38a380e0c4c4c4c4e39c6658900000000000282828280f03c305078e78e338b77777777bff7fbeec7cf7cff9fdf9f9f9f9ff3fcfbf3ddb5d805000f0f050503e07861e0f1cf1c6716e6e6e6e77cef36dcb0615fb7edeaeaeaeac018060d5fc38c0040102222222238c733444
  | 0, 15 => 0x224a27f0fcf0f0f5f5fc1fd7fe18f3df1f67d66667e7e71cfb3eccbd247fb7edffffeaaabff92a07fe0002f92a49555400000000002ab1e3881004055555555effdfeeaa70e30e398e991919190e01c0c327ffffffffffbbbbbbbbce799d7762823c10841bbba0001dfc950376
  | 1, 0 => 0xf6dbfff5fcffffa0a0fff6ad1fff0e30e398e91111111080100822776d7603c0c3c3c3c3c0f81e18782c33c709c199990101c728483321e39e3cef3cccceeeee39c6659960c20c018081010101000000002078e78e338b333333338e719966444944ff5ffe1e1f5f5f83f0f3c3
  | 1, 1 => 0x3e7be7fcfef8f8f8f8fe1f879f1a7e025ffc9ff807fd5125ffc0ff13fb92ffd23fc03fd5492ffffff87cf7c759d51111111124240a222fffe81204855555555ffffffeaa00000000002aaaaaaab6f6fd7553d247f25493fffc0003ff92a07ffbb6bb01e061e1e141407c05003c
  | 1, 2 => 0x24a930000aaaa0000000001f3dffffffff7f7f7f7fcff3efec78e204010000000002084010000124800140600001e1e0000a0c001f7e81204844445555e39f77e8860c20c01808383838380f03c307078e7ff7fdfbbbbbbbb8e71997769f8097fe01fe01feaa497ff5ffc
  | 1, 3 => 0xc184000000010101010060182027b6d53f87e7afaf8787fffd7cf5c78e78e338b77773333bff3b96edfffd4b60d94140000124240a283224a27f0fcf1f1f1f1fc7f9fbe38f1cf3ee7b7676767671ce332ecf830871c470ccccc0c0718e2619a44944fe1f9ebebe1e1fbff5f3d7
  | 1, 4 => 0x1e39e38ce2cdcdcdcde3fc7e79b60c20c0180ababababb6f6fd7573d247f25493fffd5557ffb7ebffe0000000000aaaa0000dbc950154365be7f4fca8a8a0a0921205151ffffffffffff7f7f7f7fcff3efefd247f25493fffc0003ff92a07fe44944fe1f94141414120240a283
  | 1, 5 => 0x1411e28ca2cccc8888e3842019964d20c05818181878780302c3030f9ea04812141414143f87e1e2800002fdbf6ffffffffedbdbf5fff0b6e036adb0000ffff001b57e000f1cffeffbfffffffff7feff7ffc7cf78e3b8f33333f3f8e71d9e642823f92a49dddc0001c708403bb
  | 1, 6 => 0xe3ce27f0fcf1f1f1f1fc7f9fbe39f3df1d6756c6c6c6c7f0fc3cd893f01bffed3fe83fe8092ffe07ffc79c7fe7fbe5e5e5e5f83f0f3cb00000000000000000000000000027e525ffec7f807ff8125fffcff0000000000141414141b0360a2809f8097fe01fe01fe00497ff03fc
  | 1, 7 => 0xfffffdb56caaaa0000921205155ffffffffffd55555554909028aac0005fb7edeaaaaaaa80000005563c73f71fc79d9d9d9dc738ccb3ae1c61c731d333333331c6399a66ff7dfffeff7ffffe7e7ffff7efff871870c430cccc4444718e6699a3c7102008088888889c738cc910
  | 1, 8 => 0xfffffffffffffffffffffffffffffff53f87e787878787f0fc3cf0fdb6fffd7f2aaaa828248481455600000000002222222218c331444fffffff5fcfffff5f5fffffffffff5cffcef37fffe6667ffe772ffffffa04812141414143f87e1e281fffd4fe1f9ebebebebfffffffd7
  | 1, 9 => 0xfffffdb56cffff0000fff6ad1ffffffffffffffffd5557ffb568fffffff8eb3aa22222222484814445fffd024090aaaa0001ffed5a154ddb48000000505050503e07860a05b701b56d800055550009028003fffa9fc3f282828282484814507ffffff7bddffffbbbbfffffffff
  | 1, 10 => 0xfffffffffffffffafaffffaf9fffb6dfffafe7d7d78787f0fc3cfaffffff6d5b3fffd5557ffffffffe000038a62a44444444000000089ffffffffffffffffffffffffffffffffffffffffff7777fff77afffffffffffffebebebebf87e1e7d616dc0240900000aaaa0036afc00
  | 1, 11 => 0xfffffffffffffffffffffffffffea48ec02800787800001f01400f3db6a04812155554143fffebe2a8049406c1b00001e1e000360f000fffea5b06cf5f55555fffffffebffff4090242222222279cf33a443ffffffffffebeaaaabf85a147d7edb7fb6ad9fffea0a1ffff5f3ff
  | 1, 12 => 0x1ffffc759d599999999e73cceb32
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 109 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 109 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 225 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 225 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 225 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 225 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 8 0) :: stateWiresD n (ids >>> 8)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 8 0) :: stateWiresS n (ids >>> 8)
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
  | 5 => 3
  | 6 => 18
  | 7 => 977
  | 8 => 815
  | 9 => 38
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xece12c643cfa68eb2b97c27b
  | 6, 0 => 0xfcf62a7ffc8134ecdfd93eccd66a43d1ca201446b8267b2a9e81b0af95cd54b6918f024e890e09fe6c6b0fd06217012b5d761c1c58426c7724d79c6421553ed4149a84601099b555
  | 7, 0 => 0xdde8d690dd129210d943bdc0c33e2950c22cb6f0bf766050baad0170b7e38150b5267ab0b20270b0ae507220ac65b250ac52ba20a899ff40a7485a10a448bfe0a35e04f0a0e188609f9386e09d4292b09928d3a091053d108f32e1e08a9fb460877c8980864d64e0854b33408439c0e07f001d107c3f6b6079798d6077df4720755a699071d76d3070a077a06b831c806a874ac06a0652506795472065e0f1505b5f86d05a05701059368410508f76c04e2684b04bc7839044817e303f27b3a03b4ae7b036cdd0c02e3c52702d6b59702c0323a02bd11b10285c8da0217f6ea01fb506e01cb171101c0a2e700eb1ce200e6e35400a4a32e009cca1d00162e73
  | 7, 1 => 0x21f97daf21e8668921b89a86218e6eda210055f020f3b8ba20beddf120b904b8209172372086e9f0200418631f88a60e1f459c611f051b731ec773911e9c7e4d1db1811b1daf3f791d0e612b1cdfae901cbc460c1c9b82401c1b4f211c072f171b591b101b5765041b2429571a5e9e631a4bff8219f698881979665919011df91885cd5417815830175e0d31172286eb16ec60ff16d9da4615e7beba15d297c915d0503915c96317159edb441557faf4154ba2b414eff6b114edb80914c1350c14403d9513db80c413cca60e128d62b51224450012189431120d0f3e11bef239116af141115dfbf90ff491300fb83edd0e6fa2b50e68cf550e150fb00ddfc2d8
  | 7, 2 => 0x2f2ce4cc2eecde952ea2529b2e31ebd12dfeff862df7d7e62df55b692d8fa4172cf1b2a32ceadf432c9534402c8d27402ba14e5f2b7a49d82b6264c42b3117002aff62512ad8a0572a52b62929ffda8d29c92c4f29ab40a1296ceded290bafe228b48a2f2891e9e22875e74f283e12892829122c279c0d67278b7ca527848d5327805611277030e4274327e3272ca48626f027f626d21f012699e792268122ff267996f42647d3f22637f02725c8bcd825b09a14259964f9259602d125576a98251ff9a0250731e924fb6460249f76b323daaaca23d66c0123bd7fd623a126b0234d752522e550bd22bed46022b4a6cf2272cfa32254bfff222e29c8221f48e1
  | 7, 3 => 0x42ea671542b07a5d42a28491425cbab8420dede24128b858411cef8641193d554073459e406abf2a3ff426513fec9e6d3f8ec7693e80882b3e687dc93e60d2653e466f023e2400eb3df1af803de22c653de036ca3dc55dd93d6d90453d53b7463d3fa6333cf23fa03cd24bcf3cc63f523c1d7d8b3b9c97af3b4aeb913a6750383a3f04ee3a12801f38d819b0381509df3804dfb9377e35a037754f5e375409f437364ba436b1bf2b3684790b363e06d3360ef7a23504a78034fde58b34d5f650347febe234646c673382ae1f335a973e3338a5e1330fd5ca3293c93d328181fc3245056c3202a67731fa49f931bf4deb31b117212fbed9f72f4f3ae72f349600
  | 7, 4 => 0x53b74a9a539ee276533f520a53387eaa52cde0da529eb812528bda6c5275974e5263eb315246ebc5521abe4550e3310950d3f889508cb8125075d6a5505c8c795030d899502950cc500047f24f794c924f594f494ec9f5e44eb5fc344e663a524dcababa4d7ce0cc4d5c74de4cbfb1264b6418664b4903c74afd03094ad9d67a4ab6d73b4a50ca29498c6bec496b86dd48eba98648d1af47487a72624879812648471d164842a79c47fa249147ea749447e3a1344784e90547839bf6472b46ac46dcc42c4699e124467018b646250cd24603dc3045f52fd445ea104045d2f3dc459366d1456c6c7744dbdbb944c5664a449cab7f440471d3436df6ca436ba37d
  | 7, 5 => 0x63e0daa3638adff96294ae0a62369c9161e7721761dfb506619b2f3160ae44c56069481f60633bfc6039df886026668c5fe378585fd6473d5eec8e9d5ec709475e7a48b85e5c04565e248cf35e21f32a5e0842b65dd98a345da93c4e5d557ca95d2251fb5c9683485c19f3645beaa7ec5be1c1aa5b7021465b5bdba75af9d14a5aa9b1995a82492a59bd675e594ce29958e63e3958c9d0c758b753e75852ae155821f3d657ef206b57850145577cac46575d120a57105f8756a319c9568df1eb567f2d78566cd1dc562a450e56027e2f5600458e55d71e3d55d2529655bf85aa5560122954ff0d6654c4408554afdd6d5482070e5442c475543b8d5a540e4a00
  | 7, 6 => 0x7554fc94751052f074dd188574ce077f7415c864740f871773a5f5c3739dd0d77332ee94731dec59730a40b3725c1e6272395a88722a8a6e71b92228719899b97145a06f70fde92470f9077f70ed560c70e77dc5705bd5bb7047e4446ee49ddb6ed607c66ea2cc196e9fc14b6e7d88a06de78ef06d60f2346d06753f6cf2dada6c85ab036c8448876c543ca86c1996f76be535766b2975c86b1610486b141f176b009ce06ac05b686a43689a6a37df896a0c04bf69673a656931d896692745de68fe19c468f20d4768ca457668c92074685f185867e2435a679e922066e2dce066dc098066c92d0466b815de6606f8f365f834e664e99403647e4f7463e67dd5
  | 7, 7 => 0x851bc9c484deea4584bc4dc2845e76be83f258eb83bdb7d783bb23a983b3d10983337b9382cc105982c7909581d3c32f81c1eef580ffbae480e6c36080dbab62807072c88066ec8e804f8fec803e2e71803791288022a2eb8021e1647ff7c77e7fbbfeb07fabc36e7f6643967eeebb767eb23ee67e70ae527cff4c067ca1a49a7c98be587c8e66227c5a822b7c51e9927c4de4f57c23b9497b694c667b63c6da7b5428607b3c6fc47b2cdee67b0f8c157ad9c9cf7ac0a6ea7a6cb7da7a5ba0b47a4dbe1a79ceda5379cd94e0798842d37967704c790c87ae78e72dcc78af36c178a61d19787d85aa774daf8576e2099a768628ac7609b9cf75b65fd375ad6749
  | 7, 8 => 0x980a52c197b63d419799064897976eaa979656a2975b89c1973c9ebe96e4dc7b96d95f6595b92b5695915c6d956579cb9555e7ed94f202d494b456909402932593e0da419329b468929e47d19254013c923e8a8f90f27a009066cae39045dc389033c7bb8ff1716e8fc7441f8f9cdb348f212ce38f0439188ef7b3368eec82708e70a8f48deb1aab8da15e9c8d711fb68d321c798cc75b0d8c5bedf68c54985a8bcf54e98bb145458afb01f28ac96ee18aa2b39f8a650fdf89e8d54489aaf21e89a81592898d9a64898c180c88e82bac888e14ad883da61f8822531b87ef607b87b2204c878029b287741d3586d4761386a6bff68698f625868b433b8666cfee
  | 7, 9 => 0xa5f962d5a5b70c88a4dd8c6ba4cde5cda46037bda3ea7841a3d75291a386d69ea2ee0848a2d7f20ba2d128c4a28cf627a2836283a278eba3a278a8dda26cdf26a2349ef6a232df28a17419bfa144e972a11191f4a0d8e4b1a0c6f477a0c698b2a0ba5741a03607f4a01d40449fcb6fc09fac8b849fa5b8249f5dbb509e937c8b9e5494c79e3579fd9e2fbb699e0341399df4e16f9deae2949d4c36309d47c2a49d4562d09d39b84f9d1992669cea299f9c6c5b109c54b09a9be130f59bdba5659bc688c39ba634639b78c7539b23b4889aa4855f9a8f705399eba47299baf1f6998c1a009980fa6c9966336f993a630598d132359886f9ef985fd898984e9bcb
  | 7, 10 => 0xb754e947b72bcdb7b678c9cab63d3effb61c7679b5f12616b5c72fceb5a4d64fb5a1662ab56e394bb56b533eb55e57c8b5582c3eb5179399b4acccbbb4098ec8b398956eb397465bb30afdeab30314b2b2df2d80b2b73e45b2ab3aa7b288bb04b1c24a7fb1a6cc0fb1a32fb5b17be717affe681aaffadb47aff83b70afbc9eafafa095e0aedbb414ae96cd4fae3860ffadf88a58adc1bc9cadc0bf04ad87244fad222919ac93430fac5bd2c7ac2a84c5ac132a3dab40e85faaf7b587aac1d3c5aa908ed3aa66fef0aa5056b2aa393c06aa048108a9e2e84ca8fc9772a8f88e46a8edeba8a833fadca73eb1aba6b7216ca681b100a6572f44a640357ba60106a0
  | 7, 11 => 0xc887f139c8807e8fc844a082c79bbfaec7701672c76e04fac764a825c73cdfefc6f73229c6e41e55c6adc326c65ac91bc62371b9c5d810bac5ab5ab7c57678aac56630fac5330afec4dc8a9bc4cca68cc4a68e92c4a27a40c49e94e4c47b72c3c45af3f8c38757b6c35576d3c26b814cc1d8c557c1b77b09c19d24fac18604b2c17df125c17153efc1498822c12a4ae0c120a13bc0ad0e6bc07bc497bf9eb5febf4c849dbe7fd07bbe57f228be568689be1065d6bdb64b1ebda6d551bd2ba119bc7cbc86bbc864ccbbc3745abb3418a8ba5aac42ba567d41ba417da3b99cedabb9940769b986a9a2b9375b9fb8adcae5b8327a40b7a087e6b777c4cfb7599c14
  | 7, 12 => 0xda208f12d98405e5d962ace9d8c1d1d4d82881e4d81efd99d7afbafdd7835ce7d74b9fccd739dc77d723b091d721fc4ad6617c80d633f60ad60ffd06d600ba5dd5c22955d52267b9d4f9c91cd4c61c2dd4c3fe82d4944f59d40d082cd3e96be5d3984e2ad32f5b0bd3014440d2ba8ec5d1fb7cfed1f036bad1b12bfdd0f9b3c2d0cf9e62d0af28cfd09f043ed09a36e9d02833bad020475ccffe75a4cfd87c68cf7262f4cf1008b0cefcf6b9ceaf8706cdbe1c86cd3d5fe9cd12cf75ccf20270cca371dacc478247cc2af2e0cbf7e50dcbaeb235cacf588dcac3a190ca8e7499ca6dabcfca0578e5c9f1aed5c9c5cd65c994b0ecc945605bc8bb1e6fc89ee897
  | 7, 13 => 0xeb51c987eac73b67ea86bbdde9d2a346e96b3a0fe965b42be8d49d57e8551ca6e804970ae7c77049e772088ce75ca57ce7028e7de5ea07ace5d574bbe59e1bbbe55976eee4f43369e4d7559fe475ed45e4721336e453c108e4428f14e4205b86e3e840e8e353a926e315edcae2aa5bc4e293de15e2443485e243d4c0e23d0160e20967a4e1f6455ae13de105e13c4d92e13c0a65e11b01c6e0f8803fe0e5c152e0d4dae4e0a8e96ce0958d46e075f5ffe02fe6a6dfcc4edcdfb58e84df7434b4df005d97decb2c63debbf3e3de635fcdde5dd1ffde1a2cf5ddac1979dd8c6fafdd41dc4add188955dc240965dc1b2323db3f4a84da706628da4d867dda222d67
  | 7, 14 => 0xfd022995fc86c718fc29c4fafbb3eaeffb9b0fd5fb48ed8efb003052faa61953faa06856fa6d2ca9fa3b0293fa2ef616f9450ecff8e8983af8b10098f8aa079bf8a1eedff86ff6def86e9ce7f8029c7af7daad3ff7cea0c2f7aedcd5f72cb833f71b6b13f6ba9977f6819ca5f6767b64f51b9b1bf4df953bf4cad83af4c404daf494a606f3f755c9f39be306f3670c41f3667ca4f317bf8af2f19ae5f2669c4ff22a66b7f222443af0eb88a8f0b3f493f0b3b958f00646fbefb97255ef7bc3b0ef728f91ef3d1e8fef085f30ee5ce6b1ee4b3756edb1d2a7ed7f06a7ed755617ed2790bbed22a832ecd489f7ec95637bec22759aebf8487bebbf6fd7eb7a9e3e
  | 7, 15 => 0xfff9a920ffdf9f6aff9fa50ffef5b678fee102d9fe8e9fb3fe793a36fe73b633fe6c9d00fe483483fe1ab7c0fde618fefd9b6b34fd8d0b63fd5d2f32fd3d5f87fd04cf7f
  | 8, 0 => 0x102bbd8d100673930fd78a7a0fc3b1df0f5b4b4d0f3fa5900f0eb80d0ebc67fb0e5087eb0e1ba54d0dd52f760dc84fe20d1f0d050cd5cba30c8c6ab90c773f860c6a0e1c0c61d3620c5d09e50c3965cf0bfe0a830b2a663c0b0609310abeb7b10a7b81a90a2c15650a1fa6d609d68ccf09b19a35095975070958a75709362f25092d7b59090539cd08ff991c08f35af2085d45d50833f08107db97c807c4f17b074f616d06f8520306eb5efe069910f8068a022606313f63060e483705dedabf053879fc048b09aa03c5ab72030b9f2e02aad2c5029f3d0302364b0c022591170163536b011ae94c00e34df100af7f79006724390028e6e600274461001a2430
  | 8, 1 => 0x26e82b0126e769e82603f20d25eb3ab6258b089323c8f7f123ba19b02337f35b22a83ace2272cfa322643afd21d1e5fa21462e59211ed87820e76f1520d53b2f1fdcceb81fa9e4991f7a0c981f5f298b1f233dd11ee09f861ec5cdd51ebe6d631e6c691a1e1f0c7f1d6b14241d12c60c1cca14431c8ec7671c4f9d401ab270b81ab0bdc01a8a871e1a5449f41a3c9bce1a1f675619cec221196f8b13194af0fa19056fde18d98dac1827512417beeb921783eafc177f261c168f19c1166078f4164f3e2815ecdf7b15837862155b231b1526407d1472a59a13e066d313e03d4013a6229013451f5413172ba712afea601212504611f56dd811a74fbc11337061
  | 8, 2 => 0x3d156d413d0801793c9cdd8f3c5a87423a5d6d8d3958a0f3393070e138e1339038d659e238b5980337db8c59378e462f37839df3375cae6736b8da2f36a4a3bc360b263135fd664935d682b2357b370535758c3a351f4ba53517af4535099d5034fa3e9534a6bbf3346eef693415ef4933dd3309330fd5ca32624d2e31e4c1ee315b8c383148001930ef0df930bd70412efb36e42ee480802ed6cecf2ecb0af82eada9342e4d59812de250752dbc729b2d137bb42cb507312c76797b2c6412602c54b4db2be090c12b6edaf12b6276682b57d14a2ae4618f2ad6a3842a23fcd82a134ad92a03bd0c29c146902948805528f77bf628c111d3281f54352795f4ba
  | 8, 3 => 0x526dcb4f5193eedc5146eedb504068654fb656414f67b15a4f47666b4f23b3f54ef8d9b44ed5f4fa4ddd2f934d654bd94d5b0f1f4d4d1ae64d2c78994d1f0d0a4ceeee9e4ca88dbe4c976bcf4c197ce34c0ecdf84beff0934bc1e32f4b8cf7014b7de2204b68370a4ad6c4c949ae78a44982a83a493fdda9484a46c94824f9f147b97a1f479eb2bf4732c7a146710d20462e36a1460f732745f2116545c4a49d455186bb454ab35b453a48094518904744fac76444bce07c43007ac44273a13c4210a9cf4201285241f729fd416b83fa4127055141082a1641063c87404f1c0b3fa2db913f96d4a93ef803273db6d5af3d64d1663d5b38783d4653de3d421e44
  | 8, 4 => 0x64ea79b1642c250c63e0daa3632cf89862fdb38362e4a82462df2e226256236e61ea5a3f61cbcfb861ba2ea661acaf4061aab76f615fcb7161437d3a611f4c95610435b360e2837260de9ed760b4fdac60800df65fe8db155fdbcaf95faa0f485f9c88fb5f23f9495ecd2f0b5ec4e5225e76f40d5dfdfb1f5d220a4f5cd9d4965ccd19515c5a729c5c09abb45b104e755abc8ed05aa50f235aa362225a718fc25a2ad270598a107858d9d41758afec95587c4011586cdc5d583a9aa15790b90a5709eed657071c3856d70d6f55ca6f1f55229a3554faa4b6547a381d5464510053f2a6e153cf1bd353a138d55398c6f25320374052d9dbb3529792315288adbf
  | 8, 5 => 0x76ce8273769239d8768084537610422375ae762f7583527675799391755088bc74c2d76b7433b9e774202eff73f5bfea73f2d574739aba4d72ddcc4d72c7841f72b08f16723112c2716e180b7124643070c409cc709f29e0701cc08b700d6a296fdfd4706efb5b9c6e9f6f316e6019a66def1a866ddf391b6dbc6b376db8b9526d7021b16ce1db266c53776b6be756ea6bdfc9916bc50eb06ba5f3e66ba28d866aad1ab56a43e06669b050426990f250696c7d4d6905f1de6845dcd76820446d67fd978d67d1ec95679d2e7c670c27f966c3c21666849277661c891c65cf86ba65c297b665a9e55465a07173658d4dec6589e6d0657e3cb1653f8376650d0185
  | 8, 6 => 0x87d44ae6878f7c00878bfb77873e4523873abcfc86ca8c4986a9c1b58679d8ee863e8dca85618e77855fe17685096e7584c7ef06848e7339847d64f5847427a684554d61843c13038418d0d183f51b85838f11738335bccb8245fc6c81a96b4a8166b8128162dfe381544ac5808328c380761e008065600a805cdfa18033a9f3800163fe7fc58d287f3218677ee18e567e66cd0b7e5546467e439ce07e22d36f7e1a41d17df89e587dd906fd7dbe67387cd1c3137c64df8a7c5b23ec7c112c327bf5a68f7be06ce07b560a617b4f81ea7b0410d47a73dcc57a72d59579eac4a479e8677d79925e6378bbf1df781bbe8877a9b5ef775fe21d7718055976f5200b
  | 8, 7 => 0x9fdffdca9f7083209f1e214a9e937c8b9e87d3649e6b37349d88b8ae9d5b548d9d4346a79d1ccf2c9c5f7a039af4a6149abe4f199a6434249a2e810c9a1ae87b99e605dd99d191d898a02c33980b978697ac1cb9973ed5bb971b78fa971576b396d0746a969dce769676bde995f617029575775e9535e3b29510fdda9501a08594be327a948b20549430861d923e8a8f916cbbed90f3b9b090bdf752904481bd903fd50c8f1371988ed83cbc8ea617348e158a828dbb17a38d8d8c8c8d6196138d3fc2168d217f1f8c564a1f8c376bfc8c11d1b58bd5dd3d8b46ae338b44b64e8af104c38abc432d8a59084f8a31c07589aaf21e891d8b73890a17098836d176
  | 8, 8 => 0xb7f3667ab7bcff6cb77b7096b6e81122b68da774b64c94f2b4ca53c9b38388a0b36f1e86b359fd8cb2eae545b2de2e72b2c3d893b2b08fa7b2aee19fb1c03c6db1969067b1835a13b0ba412eafe6373aaf29480eae13f666adeac070ad2b887facade3f4ac88f15aac0707d9ac03c689abb93d63aba80171aba72f48ab9132c3aaab0016aa8f5ebaaa57ed2ba9dcb0daa930dd6fa9167427a854886da8249728a81a4110a7d86a90a7d6ccb2a7b45779a7325707a729c84aa6c36e48a6980beaa6132c8fa54897d8a51d260fa5131d6fa50c4a0fa4c972f6a445f1fca437b696a390573ea2dc573ea2bcd0bba22ad984a1b7ccb9a12d1aaea1227608a01ea369
  | 8, 9 => 0xcb644391cb61fcc4cb4cccc0cad798a1cacc134fcaa8a944c8056c20c74fc98cc712a95cc65c11b6c5abd254c57106b6c550af1cc520b378c4c3a943c401c7bcc3fbbc62c31a71ffc2e1d632c2838668c23db30dc1c961a3c1c7c6d9c1a17268c11ea7c2c0847af0c0277fcec01f313fc007f3c7bf932072bf203be4bf043721bea0b357be3cff8dbe28080dbda79e73bd919daabd803bb0bd29a123bceb6dddbcb08eaabca76cc7bc1bf5eebbec2fc5bb73ec4ebb57e24fbb314856baf6b536bad4500ebad1e529ba9d028bba7e2584b9b6b765b9a9397fb95728e1b94a71c2b917cd8fb91526ddb8d96746b8acea46b89cf869b893fc46b88be143b87c35b6
  | 8, 10 => 0xdd5b6bc8dd4e61d9dcdb46dbdcae7700dba8f6f6db1011a3da3bba91da117184d9ce1a0cd9997548d98aad38d980a4dad953f517d909a4cbd8a178c2d8a058a1d86244efd85ec19bd7a55292d76b586dd7575791d714b7dfd6d9413cd6901927d6324223d5a17579d56a2110d544fd3ed4faffb6d4a765cad3c2bc15d395ba5ad3803890d3770f2dd33ae6d7d3261dd9d303e22ad2ef6187d2ef3c3dd2cc32a8d20732cdd1866965d157a9bfd12c9509d0a58c92d08ef8b3cfeaf2a6cfa4eee7cf7e006acf3c511ccf2bfc21ce21b05acdf784aecd2c68a3cd27f3c5cd221a8ccd087d4bccf7257bccb1442eccaea0ebcc5e2bf6cbf8a2e1cba16045cb9ed109
  | 8, 11 => 0xf3e99500f3b5d1abf3481209f2d294c6f2d2750bf2becd6af28e22a6f284aa95f2806609f2721ab8f2355aabf1c13b9ff1714c2bf1585dc2f0cb414af07ed1b1f062e301f02010b5efd70c9eefa22a00ef463ff4eef0d408ee5c5056ee287bffed407379ecdca221ec4d3744ec02065ceb9a0147eb937f53eb2abf7bea5ac554ea35130de9ece1f0e9c11186e98d012ee955a311e92f5526e90c618ae8a34a82e7b46f4be7a23e5ee79942e3e7919837e5b9d19ce5b3348ae5439b84e4f1973be4ee52bee4491768e2a438f4e27ec387e2079320e1f7d916e1daa23be0ad28e6e02ff8c6dfdc66f4df752a01df632782deea97d0de2863bfde2301cdddcd5c28
  | 8, 12 => 0xffdd1f43ffdc5800ffa59132ffa1947eff958801ff4ee851ff42f187ff26a433fea82cddfe1aa226fdcbb131fd7c02acfd22c8dffcfd74c7fc481500fbd7cab9fbb7c077fb7f6cb6fb7dff07fb692170fb443382faea3f8cfa8ae9a3fa3b72c5fa15893bf9cf5244f9305a69f891dd94f88aecd1f80e543ff7e6fda7f7cd2e3af7984b9cf7705476f72e8184f6b1a46cf65a6128f65271f2f649ea54f60d202bf589f083f52ca743f4ea3e47f4abbd70f44cb708f42190f3f3f7ad9d
  | 9, 0 => 0xfbb07c3ff98822def7e6f7f4f1b3c92fc56e85b2c2f82f95b2f317fab0f7c4aeac905a35abfe9dd5aa83b7faa4f402a5a31aba409222e7708e70a8f4867a875885e9baae7be7163e7b9511f56992b6f763e0daa35c4f4d0e586cdc5d51755fe34d8b8bdc475dbbe83dd5d1c136c21e2330be63352eaf1240227957f719d9378515d5932113753dcd11f2fca40ebf39420c51f0e90542e9eb
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x308649018005905080800ca00c4060006006203003086a90100194104808004a928406001040a2030030a0b101001154508080020824404000640e203003020b1010001902880c000000000a00264542024e08207181f10c9200c0d380c8a860616260413034e082031818008515080f988aa286049c0640e303000000000221498104c0c004c8a840699260413030000000000a7041150c0c00000000000000040101
  | 1 => 0x2c071010000a03880c00600a840400650412030002c0a1010010003880800c212a4060015014202000042a101800c0038808000b00c404001049520300000050820000603880c006a9a840600000021040030a0b1018009800880c00209aa4060003814202002000310100006050808000002c2080016500202001322090180100150808002081c40600060062020002c429018018021480c000c81c4040006454202
  | 2 => 0x142a1018000203880800090a8404003000a203000000000100000050410000c8a84060000806202000b260101000c001880c0042908406000081220200302621010000201880c002a8a8404006311520200192641018001610480c000c82440400650022020012a0710180041150808000d0a840400415042020001c2a1018009903880800c022a404003540e203000000000180184454808000b18040400058c9203
  | 3 => 0x2c601018001600880c0007028406000000e104000b00a901000d810480c00000a820600038122020000c051018000215080800c41aa4060001812202001926010180184434808000301c40400254542030032803101000d800880c008a8044040035454203001aa6a10100041038808006c0044040001894203003086a9018018105880c0042980406000580e20300082031010001a10480c00c09884060005900202
  | 4 => 0x192071018019400880c000902840400314c4203001b0209010009810480c000b014406002140e203001002a1018005405080c000b02440400104c92030002c031018018141080800070a84040046002202000342a1018009931080c006001c40600314c420200082429018001625080c000d082404004540e2020021a86101000c0048808000b08240400604842030022a031010001615080c000b004404002000e203
  | 5 => 0x1c4a1018018025480c002080c406003000620200004071018004125080c00000142060045500202000b2601018001620080c004080c4060005814203001922a10180100048808002c8284060025480203001aa401018009505080c006a8284060005854202000b00a9018008002880c002c9004060015454203000140a10180118104808004000c4060010454203003120b101800c015080c00030284060005915202
  | 6 => 0x12a60101800d530080c004280c40600454c0202003280510180115050808006480440600204542030010a011018009903880c000b12a40600058d520300102071018008110480c00c0192406002540a203001aa051018009501880c006a80c40600454542020012a01101800d500880c006490040600324142030022a091010009415080c00429004060021414203003006a9018004145480800010144060005881203
  | 7 => 0x8088100000058408000002a2060000081103000000a08100000314408000002c206000000610300000608818000010440c00001802060000085103000006a881800001504080000024204000000e10300000070810000035040c000018a206000008010300000208810000005040c00002002040000114102000006208100000018408000020a20400000021020000086081000c902880c006480c406002140a203
  | 8 => 0x10410200000420818000025040c00000aa20600000c910300000640818000030440800001882060000002103000008a8810000035040800001aa2040000055102000000a88100000434408000012a20600000c0102
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 41 (i % 32)
def CV : Nat → Nat → Nat
  | 5, 0 => 0x200
  | 6, 0 => 0x1e0e018001a0c0580414090401c0c050200c0002
  | 7, 0 => 0x138044c250a8904622108803e110f01c3a1c0d86802190c05c22160a8500201098482210
  | 7, 1 => 0x1e8f0763a160ac72381b81c22111b0d46833190c46001178045c12168b0562a1481c2228
  | 7, 2 => 0x270789a1123044024c0092c94492411c824608914883b218f47c33210048238200fc7c30
  | 7, 3 => 0x300ecbe5e29974b80118804b65a10964020710160ae562a844a85329144a01725004024f
  | 7, 4 => 0x9b0d66a3194c8669121a0420123878ce4633040ca07320440e1131988c228038bc7207
  | 7, 5 => 0x1801ce81b0b8c00201398e82c03089a45221008580e7238988e02b37804dc0700858da29
  | 7, 6 => 0x4220c5e4d03a08b28140004fe0124868fc7d3e1ecf4433c81cb4783a01c0277009d8ea66
  | 7, 7 => 0x12980408d01a30221c449f1168a1a80440890804510662c15d0e0743214a85e089e8225a
  | 7, 8 => 0x39120266f148a422964a9dcd6943524cd292009b88491480048c8f472242e140398c7e28
  | 7, 9 => 0x500513e784f005029a4ea70023d2c844ec510394136113a2682e670384cbc7c4ca612097
  | 7, 10 => 0x8aa90c2108aa542a853a9902304e8054aa4519680e115101c2001088050c7600a84245a
  | 7, 11 => 0x2180562b04ca300642099695e0138ab8143c400450e1949ab50a2508a9cfaac1004c66ab
  | 7, 12 => 0x3804f8175880522491c00426721a8049aa54a8fd38013aa4886b348ac93a560b19c8611
  | 7, 13 => 0x2605066480084402114610d1eb45c0c02243008c148425b9316c01541d4deb55a0f55401
  | 7, 14 => 0x100b1082a2395022594681c66bc28aa44c3808885763f5d2e40e2a53278609b008ccb650
  | 7, 15 => 0xf0617e7408af82e010d2d8601c0aaf49aac132dc20034d078365a391fcf6365e1bcd6ac
  | 7, 16 => 0x2190cf837613042232148bc0e01148849a1c03a3c7252159e180310fac8742e19804241d
  | 7, 17 => 0x1d315364d009500e8c08844924a620ac821021a1c9a3b038a422791f0ccec11618454407
  | 7, 18 => 0xf87c229514081905716181821d1495122435e11832262701cf8010091854521d31d8c57
  | 7, 19 => 0x320a4c2cb08868be63140c9947e35854206a17980025a5d844a6622e8bcf603648d84c07
  | 7, 20 => 0x3b9d0c0170d9e002552d0442ccc351a4425a4901c84720089134013798ccc3e309b848a6
  | 7, 21 => 0x671f4f801251f022013d004825566a00025019004766a3f1f4225a27ab09e014801cec19
  | 7, 22 => 0x29974b0460890c600768840f0055c81cb0853216cccd02f9280e822c8419e874281c7c07
  | 7, 23 => 0x8a55188010045240112050229623198ba2949a2402132d05c608d19a548c92428b9a45e
  | 7, 24 => 0xa78f8114e2080e113e10da81b2b9902cd35c99d526910a5920110384592132d2652e30
  | 7, 25 => 0x14a1860a553288e24c408053a2050aa022753e1ec0ed603a68e21100a980e4d4884402d5
  | 7, 26 => 0x590c062073e044023c2c841b0b10981c022508af022072c048220100aad58204b805ae12
  | 7, 27 => 0x88e0f8352696886180397022bb5922466110bb7072bd26844b4132b36cb4366d005b25e
  | 7, 28 => 0x2412556115929028b619a6d1e42702d0b4df5c9193403180fdbc351ea8dba112d1691a90
  | 7, 29 => 0xa90c024314af06e26289410c362c8a8f8e25490402814e8b176114d804865d26169c271
  | 7, 30 => 0x11149ec0ebd10a1034475b9380e013f8454650
  | 8, 0 => 0x3c96dd40776844860708ba9d87c19bac0e4303ba9d20118390b6077439c0ee672b9172e3
  | 8, 1 => 0x77be9d6073c844f8117cbe00ef500bddd8297b3d5e8f3793ade201783a9de432dbb9d85b
  | 8, 2 => 0x81805fc5a733c1d8b977bfe04f078bc9df017abe600fe73401fefe7ebc9f8e67d844f25b
  | 8, 3 => 0x753a1fce57e00422112181e0ae703b8cb6f97740de10600bb486eb759e60aec03c1052ea
  | 8, 4 => 0x803d9e4fa7dc2002fe7501dfd0883bc802017f3a0027980395dee878805e2ec7dbd80e07
  | 8, 5 => 0x85bc5e00721806110874be402118501dc8e97cbc2120103b8dc8f37b3c5eaf07481dd201
  | 8, 6 => 0x3cb98221185bf40eea21ae5d2072181c86e47d3c5d8f808c000ef083ba80ef27910c22b9
  | 8, 7 => 0xc10f87900bd9730882bac0e5b75ba604ef08845e0f680421e8f377be1d2fb84399e4ec
  | 8, 8 => 0x77c39f0f978005c60778c35def175c22150772045ce078639867063cbac0f0b780060f09
  | 8, 9 => 0x2d3b0863003bf80eb908ba9e4077c005fc7c0881dcafb03ae5df0871bc61eff7c005fc5b
  | 8, 10 => 0x77ae5e4118443218f076844f2e61996dd6fb21ae486333cbd802eb7d00486305c8040ef9
  | 8, 11 => 0x8704600b97c81df10f2d3ddf611723c61cf2813e002f103b980f0d08805fc79724180ef4
  | 8, 12 => 0x3ba453067c2e61aea0381dfd0114bd1cf042d8061ef97e90c030a833d4b6f9810060910
  | 8, 13 => 0xc0c22f27701dd4e676805de43794200ee977bd1cc117abf9720174845ceec7301cb679
  | 8, 14 => 0x7b3d9ea0777c1c60f97d40022e483845cc07853a40ef200be5f40175c21def903bddd8e7
  | 8, 15 => 0x7840de4077b10dccf07c10dd6b975804f2fe733d5fef9883fa04f803bd40eef00bf00e07
  | 8, 16 => 0x7296deaf07dbc452307581c0ef17f3b2110078806004377ba822fb7c431f70574b9972fe
  | 8, 17 => 0x79c2802f97a81dec7978805e6fe85425d6077b16df2b97b10e1c077b3adf0337e3add100
  | 8, 18 => 0x748040efb801e572f07596c020100bc9f70b7cbf9ccf079005fef872004860774ba9f611
  | 8, 19 => 0x76395cc0703c05e25b7901df2077b0060e7c03c220ae4088a5e27c0884606f0800440e43
  | 8, 20 => 0x89e40e018601df21103bd9f243781e4025a77bd5de797201dea077c01e20437404610e6
  | 8, 21 => 0x7f16de10f794421cef03bac0eb974c040eb97f10cb50d83846110e733e1ea5a03c24f2eb
  | 8, 22 => 0x7b3aa10ef7e39002f6723b80e795cae5fcfe789e40ef15c845f0eb0096c0ee378be0b607
  | 8, 23 => 0x7501df011183c9e4078001e20fb7a96c86797b3edfce67cbd9fee4733d5d8f17a046125b
  | 8, 24 => 0x823c1f2ec0381de211730042201792e60f057cbe2051019805eeec08bc206f07c3ae00e4
  | 8, 25 => 0x40600f278bbc22017b419def87dbf608f8
  | 9, 0 => 0x396c865b2d90c0e432196c865b2d90c86430396c86432d96cb6432196c0e072190c865b
  | 9, 1 => 0x865b2d90cb65b
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 11 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_114 roots_114 5 s ws hint
  | 1 => checkCutEntry dom_121 roots_121 6 s ws hint
  | 2 => checkCutEntry dom_95 roots_95 9 s ws hint
  | 3 => checkCutEntry dom_123 roots_123 9 s ws hint
  | 4 => checkCutEntry dom_126 roots_126 8 s ws hint
  | 5 => checkCutEntry dom_125 roots_125 7 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_114 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_121 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_95 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_123 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_126 _ hc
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
private theorem z6_16 : ∀ i, 16 ≤ i → i < 25 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 9 16 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 25 → Z 6 i = true := (range_split z6_0 z6_16)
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
private theorem z7_448 : ∀ i, 448 ≤ i → i < 453 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 5 448 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 453 → Z 7 i = true := (range_split (range_split (range_split (range_split z7_0 (range_split z7_16 z7_32)) (range_split (range_split z7_48 z7_64) (range_split z7_80 z7_96))) (range_split (range_split z7_112 (range_split z7_128 z7_144)) (range_split (range_split z7_160 z7_176) (range_split z7_192 z7_208)))) (range_split (range_split (range_split z7_224 (range_split z7_240 z7_256)) (range_split (range_split z7_272 z7_288) (range_split z7_304 z7_320))) (range_split (range_split (range_split z7_336 z7_352) (range_split z7_368 z7_384)) (range_split (range_split z7_400 z7_416) (range_split z7_432 z7_448)))))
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
private theorem z8_320 : ∀ i, 320 ≤ i → i < 333 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 13 320 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 333 → Z 8 i = true := (range_split (range_split (range_split (range_split z8_0 z8_16) (range_split z8_32 (range_split z8_48 z8_64))) (range_split (range_split z8_80 z8_96) (range_split z8_112 (range_split z8_128 z8_144)))) (range_split (range_split (range_split z8_160 z8_176) (range_split z8_192 (range_split z8_208 z8_224))) (range_split (range_split z8_240 (range_split z8_256 z8_272)) (range_split z8_288 (range_split z8_304 z8_320)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 30 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 14 16 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 30 → Z 9 i = true := (range_split z9_0 z9_16)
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

def target (x : Fin 7 → Bool) : Bool := (340282366920567304365733447399311933440 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [4, 6]⟩, ⟨.and, [6, 4]⟩, ⟨.and, [8, 1]⟩, ⟨.or, [3, 9]⟩, ⟨.and, [4, 0]⟩, ⟨.or, [1, 11]⟩, ⟨.and, [6, 12]⟩, ⟨.or, [2, 13]⟩, ⟨.and, [10, 14]⟩, ⟨.or, [5, 15]⟩, ⟨.and, [7, 16]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_105586__k11_aux

theorem PEqualNP.Outside.V_meta_105586__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920567304365733447399311933440 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920567304365733447399311933440 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_105586__k11_aux.upper, PEqualNP.Outside.V_meta_105586__k11_aux.lower⟩
