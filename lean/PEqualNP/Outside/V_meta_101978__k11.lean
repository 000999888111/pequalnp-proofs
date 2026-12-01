import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_101978__k11_aux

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
def goal_122 : Nat := 0xffcccccccccc0000ff00000000000000ffcccccccccc0000ff00000000000000
def roots_122 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_123 : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
def goal_123 : Nat := 0xffeeeeeecccc0000ff00000000000000ffeeeeeecccc0000ff00000000000000
def roots_123 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_125 : Nat := 0x33333333333333333333333333333333
def goal_125 : Nat := 0xffaafaaaf0a0f0a0ff00000000000000ffaafaaaf0a0f0a0ff00000000000000
def roots_125 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_126 : Nat := 0x55555555555555555555555555555555
def goal_126 : Nat := 0xffccfcccfcccf000ff00000000000000ffccfcccfcccf000ff00000000000000
def roots_126 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xffeefeeefcecf0a0ff00000000000000ffeefeeefcecf0a0ff00000000000000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_122
def pairsG : List (Nat × Nat) := [(18, 82), (24, 56), (26, 58), (26, 90), (34, 98), (40, 56), (42, 58), (42, 106), (48, 56), (50, 58), (50, 114), (66, 82), (66, 98), (74, 90), (74, 106), (80, 82), (88, 90), (88, 120), (96, 98), (104, 106), (104, 120), (112, 114), (112, 120)]
def r1sG : List Nat := [18, 24, 26, 26, 34, 40, 42, 42, 48, 50, 50, 66, 66, 74, 74, 80, 88, 88, 96, 104, 104, 112, 112]
def r2sG : List Nat := [82, 56, 58, 90, 98, 56, 58, 106, 56, 58, 114, 82, 98, 90, 106, 82, 90, 120, 98, 106, 120, 114, 120]
def mpG : Nat := 0x7fffff
def pool6G : List Nat := [81544690677858, 81476240685138, 46292405473848]
def xsM : List Nat := roots_122.map (· &&& dom_122)
def goalM : Nat := goal_122 &&& dom_122
def NN : Nat → Nat
  | 4 => 1
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x558adf65
  | 5, 0 => 0x53eefe43
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x20202020202020202020202020202025050505050505050000000000000000a0a0a0a000000000a0a0a0a0000000141400001414000014140000141400028002800280028002800280028002804040404040404040000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x6884
  | 5, 0, 0 => 0x346c5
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
  | 0, 0 => 0x3f6efff800f80fe18e1c3cdb077007800
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x16ff6efffc99fcafedcebdbedb1f72dfc99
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_122 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_122 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16)], [(0xcccccccccccccccc0000000000000000cccccccccccccccc, 62)], [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xcccccccccccccccc0000000000000000cccccccccccccccc, 62)]]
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
def pairsG : List (Nat × Nat) := [(18, 82), (19, 83), (24, 56), (25, 57), (26, 58), (26, 90), (27, 59), (27, 91), (33, 97), (34, 98), (35, 99), (40, 56), (41, 57), (41, 105), (42, 58), (42, 106), (43, 59), (43, 107), (48, 56), (49, 57), (49, 113), (50, 58), (50, 114), (51, 59), (51, 115), (65, 97), (66, 82), (66, 98), (67, 83), (67, 99), (73, 105), (74, 90), (74, 106), (75, 91), (75, 107), (80, 82), (81, 83), (81, 113), (88, 90), (88, 120), (89, 91), (89, 121), (96, 97), (96, 98), (104, 105), (104, 106), (104, 120), (112, 113), (112, 114), (112, 120)]
def r1sG : List Nat := [18, 19, 24, 25, 26, 26, 27, 27, 33, 34, 35, 40, 41, 41, 42, 42, 43, 43, 48, 49, 49, 50, 50, 51, 51, 65, 66, 66, 67, 67, 73, 74, 74, 75, 75, 80, 81, 81, 88, 88, 89, 89, 96, 96, 104, 104, 104, 112, 112, 112]
def r2sG : List Nat := [82, 83, 56, 57, 58, 90, 59, 91, 97, 98, 99, 56, 57, 105, 58, 106, 59, 107, 56, 57, 113, 58, 114, 59, 115, 97, 82, 98, 83, 99, 105, 90, 106, 91, 107, 82, 83, 113, 90, 120, 91, 121, 97, 98, 105, 106, 120, 113, 114, 120]
def mpG : Nat := 0x3ffffffffffff
def pool6G : List Nat := [114672831386210, 82648514050145, 45463493562936, 82580063991890, 98180408686674, 98041676839009, 46292421271864, 47396229306936, 114672830396514]
def xsM : List Nat := roots_123.map (· &&& dom_123)
def goalM : Nat := goal_123 &&& dom_123
def NN : Nat → Nat
  | 5 => 1
  | 6 => 9
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x43303f35
  | 6, 0 => 0xd717d1f4cd1a0691c71ce7d492263c097663a0f6599af9dd569c0c2d41e4e9c020203355
  | 7, 0 => 0x60d528e8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a3030303030303030303030303030303f0f0f0f0f0f0f0f0000000000000000f0f0f0f000000000f0f0f0f00000000f0f00000f0f00000f0f00000f0f0000f000f000f000f000f000f000f000f00c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0ce0e0e0e0e0e0e0e0000000000000000
  | 0, 1 => 0xf0f0f0f0f0f0f0f0000f0f00000f0f00000f0f00000f0fc0c0c0c0c0c0c0c0000000000000000e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0ef000f00000000000f000f0000000000f0000000f0000000f0000000f00000000000000f0f0f0f000000000f0f0f0f00f000f000f000f000f000f000f000f
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x432105
  | 6, 0, 0 => 0xf4321764217e5643275d6432c15643b175643a1756321795643178564327656
  | 7, 0, 0 => 0x4321756
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 24
  | 6 => 28
  | 7 => 28
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 124 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xcd9ce6cd72bfff8421c390cffffff8000003fc0001ffff00e0fe007f003fc73c7c003f8fc0001ef78f1bcc0337fe000000
  | 0, 1 => 0x7fffffc7c07fe03ff000001ef00000000337fffbf7fb1c000000fe00003c0000000fc00ffff80003ff8c383ffc0703
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x25cd9ce6cd72ad6a0421c390cffffffd4a9e8ffea56bffff5cf0fea57f563fe73c7c0aff8fc4a57ef78f1bcdbf7fff52a7a3
  | 0, 1 => 0x2b561703c056a02a7004a57ef50a1a8dbf7ffffbf7fb9ca1502bfe17243c280ad58fc0056a5000028d8c383f500703
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 50 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 50 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 16 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 16 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 16 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 16 then wireAt i else 0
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
  | 5 => 1
  | 6 => 4
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xe8186fb1
  | 6, 0 => 0xdf0605d77dacd9be60d528e800801e3f
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x10100
  | 6, 0 => 0x0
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
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 17 (i % 32))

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
private theorem z5 : ∀ i, 0 ≤ i → i < 1 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 9 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 9 0 = true)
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

namespace S_125
def pairsG : List (Nat × Nat) := [(5, 69), (12, 76), (13, 77), (21, 85), (24, 56), (25, 57), (28, 60), (28, 92), (29, 61), (29, 93), (33, 97), (37, 101), (40, 56), (41, 57), (41, 105), (44, 60), (44, 108), (45, 61), (45, 109), (48, 56), (49, 57), (49, 113), (52, 60), (53, 61), (53, 117), (65, 69), (65, 97), (68, 69), (68, 76), (72, 76), (73, 77), (73, 105), (81, 85), (81, 113), (84, 85), (84, 92), (88, 92), (88, 120), (89, 93), (89, 121), (96, 97), (100, 101), (100, 108), (104, 105), (104, 108), (104, 120), (112, 113), (112, 120), (116, 117), (116, 124)]
def r1sG : List Nat := [5, 12, 13, 21, 24, 25, 28, 28, 29, 29, 33, 37, 40, 41, 41, 44, 44, 45, 45, 48, 49, 49, 52, 53, 53, 65, 65, 68, 68, 72, 73, 73, 81, 81, 84, 84, 88, 88, 89, 89, 96, 100, 100, 104, 104, 104, 112, 112, 116, 116]
def r2sG : List Nat := [69, 76, 77, 85, 56, 57, 60, 92, 61, 93, 97, 101, 56, 57, 105, 60, 108, 61, 109, 56, 57, 113, 60, 61, 117, 69, 97, 69, 76, 76, 77, 105, 85, 113, 85, 92, 92, 120, 93, 121, 97, 101, 108, 105, 108, 120, 113, 120, 117, 124]
def mpG : Nat := 0x3ffffffffffff
def pool6G : List Nat := [127927352118341]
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
  | 0, 0 => 0xffc0007fff003c0ff01f803f80e3c3801fcfdb060c19c78bcf0030f1ed9bcb7fffffe000000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffe8a17fff5c3e0ff01fab3f8af3e3c37fcfdb165d7bc78bcf52f1f3ed9bcb7ffffff254e8f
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_125 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_125 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24), (0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)]]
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
def pairsG : List (Nat × Nat) := [(12, 76), (14, 78), (18, 82), (22, 86), (24, 56), (26, 58), (26, 90), (28, 60), (28, 92), (30, 62), (30, 94), (34, 98), (38, 102), (40, 56), (42, 58), (42, 106), (44, 60), (44, 108), (46, 62), (46, 110), (48, 56), (50, 58), (50, 114), (52, 60), (54, 62), (54, 118), (66, 82), (66, 98), (68, 76), (70, 78), (70, 86), (70, 102), (72, 76), (74, 78), (74, 90), (74, 106), (80, 82), (84, 86), (84, 92), (88, 90), (88, 92), (88, 120), (96, 98), (100, 102), (100, 108), (104, 106), (104, 108), (104, 120), (112, 114), (112, 120), (116, 118), (116, 124)]
def r1sG : List Nat := [12, 14, 18, 22, 24, 26, 26, 28, 28, 30, 30, 34, 38, 40, 42, 42, 44, 44, 46, 46, 48, 50, 50, 52, 54, 54, 66, 66, 68, 70, 70, 70, 72, 74, 74, 74, 80, 84, 84, 88, 88, 88, 96, 100, 100, 104, 104, 104, 112, 112, 116, 116]
def r2sG : List Nat := [76, 78, 82, 86, 56, 58, 90, 60, 92, 62, 94, 98, 102, 56, 58, 106, 60, 108, 62, 110, 56, 58, 114, 60, 62, 118, 82, 98, 76, 78, 86, 102, 76, 78, 90, 106, 82, 86, 92, 90, 92, 120, 98, 102, 108, 106, 108, 120, 114, 120, 118, 124]
def mpG : Nat := 0xfffffffffffff
def pool6G : List Nat := [48499951555128, 127673109198924, 55157150075960, 77163890751586, 77095439710290]
def xsM : List Nat := roots_126.map (· &&& dom_126)
def goalM : Nat := goal_126 &&& dom_126
def NN : Nat → Nat
  | 6 => 5
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 6, 0 => 0xfb022fced37497c9a2731a4e77c76deb4900c2cb
  | 7, 0 => 0x14e06d24
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaaaaaaaa00000000aaaaaaab555555555555555400000000000000000000000000000002aaaaaaaaaaaaaaad5555555000000005555555500000000aaaa0000aaaa0000aaaa0000aaaa000154015401540154015401540154015402828282828282828282828282828282844444444444444444444444444444444
  | 0, 1 => 0x15401540154015401540154015401548888888888888888888888888888888c4444444444444440000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 6, 0, 0 => 0x4310a664321966432168632107665432106
  | 7, 0, 0 => 0x4321066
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
  | 0, 0 => 0x3fffc0007ffffffffc0000000000003ffffffffc0003fff800f03f003f007fc0e38f000fe7f3c1860f38f178b0000eef6cde6e
  | 0, 1 => 0xf1c70fff0180cffff1109321910000eec000000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x1f77400054fffffffe4a9d4f0000001b562b0ffe088bfffab0f83f447f567fcaf3cf31bfe7f3c5963f38f178b52cbeef6cde6e
  | 0, 1 => 0x50c30ce40180cad3411093219152cbeee489c4e
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 52 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 52 (i % 8)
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
  | 5 => 1
  | 6 => 4
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0x59a58de3
  | 6, 0 => 0xf1c05751c9dcc0d147cb630814e06d24
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x10100
  | 6, 0 => 0x0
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
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 17 (i % 32))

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

def symsG : List (List (Nat × Nat)) := [[(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16)]]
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
private theorem z6 : ∀ i, 0 ≤ i → i < 5 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 5 0 = true)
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
def pairsG : List (Nat × Nat) := [(5, 69), (7, 71), (12, 76), (13, 77), (14, 78), (15, 79), (18, 82), (19, 83), (21, 85), (22, 86), (23, 87), (24, 56), (25, 57), (26, 58), (26, 90), (27, 59), (27, 91), (28, 60), (28, 92), (29, 61), (29, 93), (30, 62), (30, 94), (31, 63), (31, 95), (33, 97), (34, 98), (35, 99), (37, 101), (38, 102), (39, 103), (40, 56), (41, 57), (41, 105), (42, 58), (42, 106), (43, 59), (43, 107), (44, 60), (44, 108), (45, 61), (45, 109), (46, 62), (46, 110), (47, 63), (47, 111), (48, 56), (49, 57), (49, 113), (50, 58), (50, 114), (51, 59), (51, 115), (52, 60), (53, 61), (53, 117), (54, 62), (54, 118), (55, 63), (55, 119), (65, 69), (65, 97), (66, 82), (66, 98), (67, 71), (67, 83), (67, 99), (68, 69), (68, 76), (70, 71), (70, 78), (70, 86), (70, 102), (72, 76), (73, 77), (73, 105), (74, 78), (74, 90), (74, 106), (75, 79), (75, 91), (75, 107), (80, 82), (81, 83), (81, 85), (81, 113), (84, 85), (84, 86), (84, 92), (88, 90), (88, 92), (88, 120), (89, 91), (89, 93), (89, 121), (96, 97), (96, 98), (100, 101), (100, 102), (100, 108), (104, 105), (104, 106), (104, 108), (104, 120), (112, 113), (112, 114), (112, 120), (116, 117), (116, 118), (116, 124)]
def r1sG : List Nat := [5, 7, 12, 13, 14, 15, 18, 19, 21, 22, 23, 24, 25, 26, 26, 27, 27, 28, 28, 29, 29, 30, 30, 31, 31, 33, 34, 35, 37, 38, 39, 40, 41, 41, 42, 42, 43, 43, 44, 44, 45, 45, 46, 46, 47, 47, 48, 49, 49, 50, 50, 51, 51, 52, 53, 53, 54, 54, 55, 55, 65, 65, 66, 66, 67, 67, 67, 68, 68, 70, 70, 70, 70, 72, 73, 73, 74, 74, 74, 75, 75, 75, 80, 81, 81, 81, 84, 84, 84, 88, 88, 88, 89, 89, 89, 96, 96, 100, 100, 100, 104, 104, 104, 104, 112, 112, 112, 116, 116, 116]
def r2sG : List Nat := [69, 71, 76, 77, 78, 79, 82, 83, 85, 86, 87, 56, 57, 58, 90, 59, 91, 60, 92, 61, 93, 62, 94, 63, 95, 97, 98, 99, 101, 102, 103, 56, 57, 105, 58, 106, 59, 107, 60, 108, 61, 109, 62, 110, 63, 111, 56, 57, 113, 58, 114, 59, 115, 60, 61, 117, 62, 118, 63, 119, 69, 97, 82, 98, 71, 83, 99, 69, 76, 71, 78, 86, 102, 76, 77, 105, 78, 90, 106, 79, 91, 107, 82, 83, 85, 113, 85, 86, 92, 90, 92, 120, 91, 93, 121, 97, 98, 101, 102, 108, 105, 106, 108, 120, 113, 114, 120, 117, 118, 124]
def mpG : Nat := 0x3fffffffffffffffffffffffffff
def pool6G : List Nat := [127927352118341, 49603758150200, 127677420943452, 127866970919522, 56260956671032, 98058923817065, 59503657765944, 82597309134931, 74167246998597, 46292421271864, 127866969929826, 77289687698501, 56192238242872, 51811455687224, 48500035375672, 45463493562936]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 5 => 1
  | 6 => 32
  | 7 => 876
  | 8 => 767
  | 9 => 47
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xa2699c9a
  | 6, 0 => 0xf5d78a13f490ecd5e7ac0757e704dad0e31fdc57df4548b4c9b94259c9439cb4c405e489c2823beac11ed75ab96108cfb2194038b1c027719120ba9f8d338c9b8cdb9e1982e3f6ce789afcba7009635a6f1c74b16e8238a4594311d44a722e714974a6c13925c74f3701c37124d2b3921f8dc92117f6bf5a13ecee3503eb20ac
  | 7, 0 => 0x1524509814e9bf2214a27132147ae8ee13db80c413cca60e13b644a2137d159a13525e1412dfbd1b12a578e81217d218120d0f3e115dfbf911452137110d86001100ace410c2f5051092fa65101d8e9e101631ce0ffd77280facef040f4dab8f0e18e35e0e150fb00d8014360b54e87e0b5267ab0b4507a70b37ca880a35e04f0a16031a0a03363809e8b8d709c7034909928d3a098f4acd0983d09308ff05a5089a90f10891d3ec07b3f6a50797afc70758499e072f7f9a06eb86ba06e6a5af06d3b6a9061fa53005d95f52044817e303ac647f037b898703652a7202d6b59702af43b601d9bbc601c0a2e7016e3773010c7b6f0104198300bd33700026efe0
  | 7, 1 => 0x263428a32604191425fbf88525c8bcd8259602d1251ff9a024a7126b249ed592246cacb823daaaca23aa150622ee679722bed4602277646121b89a8620d44a1520ae5540208cfc252086e9f0207ba2a3204a2fe5200418631ff036351fb56d7a1e4bb9171df8bd821df2033f1cf51ab41cbc460c1caf01861cadccc41c71e4881c5e9a9f1c355ec21c1b4f211c0f84c21be5404a1ae869901abab8251a8af6b419f69888195324bb1910df2a190d62d619011df9188ddd5718879ead1874ded018233b1f1815c0da17fc2e0c17f3691517bf34b4179f56e0175808f0173e0bcc166030cc165ad6cc15e7beba15e1007b15c9631715a563271557faf4152e3375
  | 7, 2 => 0x395041b73927368d38b37c9b386169bc37ffac03377e35a036c2c61036b1bf2b36ae23583652973f35bd43ca35a12336352a871634f5a8ff34b1ebf2347ab70e33a2557d33153461328181fc327dfa05325fc724318250eb30f8a76830ea050630c1874830be6335300855542fbed9f72fa77c282f4f3ae72f3605002ec3067e2ea2529b2e2d98992e17c79a2dfeff862dcef4e22d8fa4172cc663a72c680b9e2b895bc02b57f9062aff62512ae9ebb22ae907422adb17f52a6230c02a5c92ff29e34875296ceded2931c02928f4c9af28e7344628cc5aa928b48a2f28a985ec2879f2b5278b7ca5278056112773b8db277030e4274327e327240e7a26668a43
  | 7, 3 => 0x4cafc42b4c83a5fa4be803844bb054c54b5bdbda4b49022a4afbefe14a77870c49ddea4d49dd75b7498c6bec494dc8ea491384b7485aadf0484b38dc48471d1647fd916947a038ad472b46ac468e74ce46250cd245c7f0564598f8e745553f8844f1bd3d446036eb445e0ad844046dfa43ed5e4243c44e01434e2aa443258224428bfec14266915441dca50e41d1236f4128b85840f555e240cb0ceb40b38b23407c8821406732c93f61959f3e7ea2cb3e43a00d3e0109173df1af803d8a41553d6d90453d45f12b3d3953f53d0b30453cabcc2d3c763adf3bdd40a63bbfd1513b8dcaae3af7f12a3a5d83a83a15bdcf3a12801f39ab11f4395d73d2395cdeed
  | 7, 4 => 0x5ef28c9d5e7a70745e21f32a5e087dba5e0501665dfd2e695ddd122b5d5c93365d448e255d3864b65c6f06355beec3b25beaa7ec5bd7019d5bc1c96e5bb8ca865b2f385c5af9d14a5acaf7bb5a6aa0d55a659f515a3f1ea55a25d2055a1bef2859fde2ca59b96e77595a8fb5593190ac585f81d55821f3d6580195ae57105f8756b5173b56b3e7e056b38935568b7174563cbfc754ff3522549072755476faa35442c4755410e65d54101a5e53fe502253e2c52953ba0d8353b74a9a53b17c5752e892b352ab4345529eb8125205269551a1b0b45025c54b50216f3b4fce385c4f9b58fd4f3155844e04f6154deb8f024d745a754d5727714d00fea84cdeec90
  | 7, 5 => 0x7372886072b66a12725cb8017199e6aa71809d01715faa2e70ff8aad70f0696570e818fb709007b3708f8134708c04e0703d20ac70303bef6fe18a426fb99b076f0d31046ed9ebf36e93a4626e7d88a06e295eb96de78ef06dd475796d5cf94d6cf2dada6cf2899a6ce793366ca2f2a26c8448876c4729b16c269d1a6c0ef7276b7f01cc6b34f9f16b12ba756af397156ac05b686a5d6d8d6983752668c9207468afb5526810395f67dfa94066fc8cd366e94840668c1d8966028f3c65f834e665a3f96a6522b22b64e7d4c56401096263d7187c637cb390630a18df62e9a1cf62d1bbfe6275a1f86236c44d61c4ca09612176f46107235260b4ef9f602730d0
  | 7, 6 => 0x848f9194847892e484554d61841b1ca483b3d109836a57f8835d25dd83420aeb83134f6282f8a7a782688dbc8266625e82649a208215a0808159c9f080b062338096d1e380761e007f6643967f0d5c5f7ebd748f7e15482a7dd76e347dadb6747d7f39fa7d475ee27d2177ed7d0061bb7caee35a7c8e66227c674eb07c5a822b7c4de4f57bf5e21c7bd4fcb57b6994847b4e07a07b2246947b205a2c7af6e92c7a9af9cf79f31e187947844078cfeaa478c5d11c78c5b32378af36c178a679a978975718786ac26e783dceec77f5cd54776d562d76f25705768628ac75f169c575b65fd37570a549746f70fc746f14e6746eb09573ed845973b93c3b73a2ad45
  | 7, 7 => 0x9886f9ef981f8bc4981c1dba98053683979656a296ec295d96b6da38966c1a70957fab2195738f3a94e8dc5894b35c5a944781f6937bc7e4933652cc9303171f92cbdb9a9254013c91e1bce691d10b01919a97cf91945fd9913362cd9113a2ba9021a2cd8f58542e8f4736618f156fc48f0d1f5a8ec5d16a8e6aeefe8e51afca8e112fb38dd132278dc931fe8db185918d44168d8d32f1478d2a907c8c0003358b313f378aa6c8a88a89fb078a344baf89fc154189d827e9898c180c895177728949df0988dc4f828822531b880cee8687ef607b87c5dd0987bd0df2875bae168746381b8698f625868ac88b86543c5d8647bd1d8645f25585ab29b3857a9b80
  | 7, 8 => 0xaf7c2f46af6debc9af44ccefaf24759cae322b3fadf88a58adede56aadc0bf04ad49e388ac9d4b7eac65e7a8ac5bd2c7ac2a84c5abc3169aab8d39dcab392a54ab2b35feaa5056b2aa1d5a1ca9b9bcbfa92d13a9a7501816a736751fa699e0a7a67bea5ba66ecf14a5f12649a4d55030a40dcb03a3c6529da2d4b0bba1d49452a1c4a359a1bba7cca17419bfa14e09a6a0c6f477a0ba5741a0801229a03607f49f73db939f473ef19ef5815a9e522e459dede79d9dbfc3e49d94ea5e9d8b78239d65f69e9d1992669ca0039b9c115c8e9bab27c59b680f909aff38ec9af5a81a9a5d01ff9a552cae9a1ae87b99d39a8b9964da9a995eda82993a63059907b8ee
  | 7, 9 => 0xc3246cf4c2d78657c27ba007c24e5a2fc1a7f180c19d24fac18604b2c17e92afc14a74a5c0c99b53c0560409c047c27ebfee87bcbfd91259bf96f89dbf3fd4d6bf16cc31beb062d7be3316a8be0edd4dbdc78934bda6d551bd67066dbc53f60abc346a2ebbc864ccbbc3745abb3418a8bace1b3bba0ae387b966b376b94cd0e8b9375b9fb9113bbdb89a4bd5b84bc6d0b84b57f0b7ae08a2b78e6097b754e947b739b4d9b6d0dfbbb6a0808bb6783b91b5a4d64fb55bb435b5582c3eb54488cab50cda0bb4b86120b4b13997b4b03e0ab4098ec8b3dc40a1b30c7f63b2df2d80b2b73e45b25f9167b2115aa0b1d6f7a8b17be717b123c7cdb11e3baaafa095e0
  | 7, 10 => 0xd2bf91f9d275bea4d240b5b8d202a09cd1d9204fd168923cd144a0a0d130158dd10a9143d0f9b3c2d0af28cfd04e8caed045cd86d02833bacfcce651cfb91ec9cf4d4a37cf03fb04cf007eb0cefcf6b9ce860bb7ce85770ace143b7dcde4a846cd3d5fe9cd2dcdf1cd203388ccf20270ccb0237dcc88d239cc669e25cc5c9d4fcc478247cc3dd6abcc15e770cb82671bcb214f4fcb176c72ca468591c945605bc92704a9c8c84686c8ab8a9fc8a3761ac861f688c854c46dc825cba5c800b15fc7d6f5bac7846e85c7383d11c694e9fcc65ac91bc61e73d1c5d9fc4ec59b4121c56630fac55a2346c53386e3c4a55fa2c4a27a40c3ede37cc3a53f24c33df6e4
  | 7, 11 => 0xe1e899f6e1a96f2de13de105e0f8803fe0dd078ce0958d46e02fe6a6e02ea024e01c9ac7dff0c459dfc13122df7e4a35df7551bddf358e02deea97d0debaf748de50faa1de096a95dda7b50cdd4a099fdd455094dd1950dedc198727dc185a64dbef145fdbbbd8b2dbb49797dba99926db57c61adae8fa02da706628d9ec8cf9d9c5ebe6d9bea2ced969bdaed960f761d9541a87d8c49050d8b3a6c1d7b762f6d79fc674d74b9fccd739dc77d723b091d6cee20ad66a4724d65ad317d654ba97d64c5e49d633f60ad6037abbd600ba5dd5fe0f03d5221d85d515bb5fd42dbc0fd40d082cd3e51f19d3dcceafd3b13f3bd39c51fed3984e2ad3628d8ed2c8d0b7
  | 7, 12 => 0xf2c866d9f2967310f28e22a6f1ee5b8bf0eb88a8f0ca90eaf0b3f493f0a4b23ff024e4b7f008d9a9effe0a6fefd50b66ef5f6388ef2bee39ee9f484bee5ea42fee587d50ee0f2c2aedb5ee6dedb54efbedb1d2a7ed853575ec1a5c24ec1a55b1eba35667eb7388ebeb477ce2eac73b67eab89a10ea5ac554ea4dbb54ea0dd1fae9f35729e9d6bf0ce9d2a346e9c8c069e95de944e93d17c1e92f0392e8eb90d0e8bdf12de8b96856e83f33b2e81b4a50e788a9efe6cb2dc4e69c1567e668c321e603d098e5e99108e5d3c32de5abbc3ae592816be4d7559fe485ba91e3d9d697e3aa4360e2a785dae2a5312be2a40986e293de15e25b2778e22c6feae2225662
  | 7, 13 => 0xff8e5b83ff8e117aff68985bff0ccf6afef49eacfed01455fe8323fafd9c6aa0fd3b8b21fd1521c2fc792c06fc5978d2fc09642efb9fd784fb763187fb48fb2efb44f4a7faa06856fa6d2ca9f9dc8960f9a1a99ef870220ef85763bff8534844f827f406f7c4f1aef7aedcd5f7ae3510f766e720f6be1b59f6a6a6fdf5ef30d3f59c2682f51b9b1bf4dc82a0f4b52652f494a606f48dc47df4809262f47418e3f4216b0bf3f424f1f3c522d2f3643e79
  | 8, 0 => 0x1398ef5013741cbf136e7e0313525e1413172ba712afea6012859ef0127e084312125046120d0f3e12034bf411aa665d11a74fbc1134d98b10fb98ac10cf47f7100673930ff72b020fd78a7a0f8b0a810f5b4b4d0dcb36fc0dadfa5a0d7d6c860c5d09e50c3965cf0bfe0a830b0609310abeb7b10ab35a530a944c7d0a7c280e0a7b81a90a79ceff0a6e173a0a4627ff0a39349c0a332f510a2c15650a1fa6d609b19a3509362f25090539cd084ce464082f42f2072f7f9a06f8520306d3b6a9068504fc06313f630542e9eb04f8aa72048b09aa039fa6b50335e21d030b9f2e02c61e3b02b2e7c0029f3d030207384501dbcf0801203cb5011ae94c0028e6e6
  | 8, 1 => 0x28f77bf628e43b1e28d33cda28c93b4a286ba29d283e128927b71d742770017727335ae82651bd622629e4ba2603f20d25b8ea7e25b09a14258b089325050bbd24582c84242898c823d66c0123c8f7f12386ef3922cbe4a5224ab559213adaef211ed87820e76f1520d7c66920d53b2f20d44a15209f67772073dbac1f6c42e51f598dcd1f233dd11e1f0c7f1de9b2d51d6cc1251d29cf891cf51ab41ceb37d71bfa5e071b7a5e6c1b2c93f61afe2ed51ac0a6871a8a871e1a69146e19d9378519cec22119adf713194af0fa191da051190c087619056fde18f6971718d249fc179e9253168f19c115c9f8f41526407d14e4c63813e03d4013d5d67113b9b299
  | 8, 2 => 0x3ac0c3fa3ab903833958a0f3394fb8b4392c4c5d38b5980338066d96379bce5137839df337599ab23758d8c136c21e2336b8da2f3665029135d682b2357b3705351f28e73517af45342ef2dd3415ef49340a2dc333fa8a6f3380ffa732b0d2f1327bf053326090e2321af59831e4c1ee31caa44b31a90883316461b031579351313616a930f8a76830ef0df930be63352efb36e42efa42272ee480802ecb0af82e8161812de250752dc2dfc42d9c2f0a2d8fa4172d85324f2c76797b2c75d4d22c54b4db2c07c3d52b7606152b6edaf12b61d0852b1fd4852ae1f8ba2adb030f2a92cbe42a4383fa2a23fcd82a134ad92a03bd0c29cf964b299e18fb292cd5a0
  | 8, 3 => 0x4fb656414f3dc68f4f23b3f54ef8d9b44d654bd94d625a1e4d1f0d0a4c197ce34beff0934bc1e32f4bb054c54b7de22049e3d24e4982a83a48c49ed048812873487a7262485d335648262bfc47b97a1f47aeab8247aa8650479eb2bf4747e7a84729fcca467d24f34674aa7a465f8381462e36a1460f732745c7f05645c4a49d454ab35b451c491b44a1f9124464ac9d443d19be4340ea8c4328eb01431145a44273a13c426ce2424210a9cf41dca50e41bedf3841a5e610416b83fa41579f7d4129e34b40bb7374404bf1993fb6052e3f3c68383ea9d6383e8e344a3e70b6583db6d5af3d421e443ceb48163bef7fd43b6409d33b6203c23b20111c3ac24054
  | 8, 4 => 0x65a9e55465a3f96a6589e6d0657e3cb165386bc562e4a82462e151656256236e623d59bb61c4ca0961aab76f619d587e615fcb7161437d3a612176f460de9ed75ffebdc45fe8db155efb95e65ed814615ec4e5225e7a70745e76f40d5e46c38d5e10b92b5dfdfb1f5df314645d5a6afc5d220a4f5cf92bd15cd9d4965ccd19515c99a7b05c09abb45bd7019d5b104e755b03cc9f5ab1743c5aa50f235a659f515a5db14f5a3189ca58d9d41758afec955843cc145709eed656cab36256bc14ea5648323b555817c954faa4b653af9a6d536d36bc52f4ce4052d9dbb352d7e4e852c743405288adbf528778155259d3f65214412e51e8ca4851b693ab4fd86023
  | 8, 5 => 0x79eed83c79eac4a47947844078bbf1df789c2ad678684b4e781bbe8877f911f8778082467761408c775fe21d7703944876f5200b7656ba3b75df2cbd75ae762f75a33844757993917546e97a7506df3b744b2fc67433b9e774202eff73f2d57473ed845973d65445739aba4d737e3fee72f0848b716e180b712eded371246430709f29e0709007b36ffb47d66fed42076efb5b9c6e9f6f316e99fac66def1a866ddf9bf86ddf391b6db13d6a6d7021b16ce1db266ccba2d86c7230226c53776b6c3fb0cc6c2af9786c21c35c6ba28d866b6945db6ab65cf36aad1ab569a020e96990f2506905f1de68cac95767c3833566a00faf668492776633c4bb661c891c
  | 8, 6 => 0x8bf9ac1f8b44b64e8b313f378b240d1c8af104c38abc432d8a80765f8a59084f8a31c075891d8b73887fc317887d9a7e8836d17687d44ae6878f7c00873e4523873abcfc873a7812869920c38679d8ee863e8dca863dcb3485618e7784c7ef0684a4eb0984554d618379858d8335bccb82bdd06b82912c5381a96b4a81825f1680f8674380bf2f298096d1e380761e00805cdfa18059a2527fe33ba27f4e6f717f4caa8d7eb1fcf27e439ce07e29b6107e22d36f7dbe67387caee35a7c5139427c35fc257bf5a68f7be7163e7be224367be06ce07b71e4607b6994847b560a617b4f81ea7b34b1e67b0410d47a915ed17a7d51517a72d5957a4dbe1a7a4a86af
  | 8, 7 => 0xa22ad984a1f93924a1227608a0cdf1f5a0996627a0588d7ca0580e3aa01ea3699fdffdca9f9d36f59f7083209e7fde839d99e6009d74f3089d5b548d9d4346a79c702a6a9c35912b9b2729919a6fb1559a1ae87b99f3538199e605dd99b0d3c299563c299953801d98a02c339856c76d973ed5bb973e1753971d1063971b78fa96bfd52d9631d63d95f61702959819669575775e946db52f9462b9ff943c37c093ef512a93808039936e5d7d92e0a5cc92b76c1d924c0e4492251e76916cbbed913ca0a890f3b9b0904481bd9016997d90063eec8fd5b8278f7e85b78f0d1f5a8e51afca8d9263128d8d8c8c8d7050208cf9d90f8cf5db518ca08ee28bfe1f15
  | 8, 8 => 0xba5dd02cba193071b9b6b765b917cd8fb91526ddb8a6039ab7f3667ab777c4cfb6e81122b6b9fdb8b54ee1f2b3a73663b398956eb38bd90ab38388a0b36f1e86b359fd8cb3491b5db3294770b2eae545b288bb04b270e6dfb1c7f7b8b1b9b89cb1835a13afe6373aafb0dd90afb0ccd5ae42d19aadeac070adb40031acfa78fdac857047ac0707d9abd1ae2fabb93d63aba938e9aba72f48ab8d39dcab8343f3ab5143c1aaab0016aa913bfaaa8f5ebaaa83b7faa9167427a89c5e09a87d0737a7b45779a7451c10a7325707a69ea38aa6132c8fa5979a20a54897d8a4df4548a493f4f9a3bc95ada34944c9a2dc573ea2bcd0bba2b5914ca2856c09a250b03a
  | 8, 9 => 0xd3770f2dd3261dd9d303e22ad2e7ae7fd220727dd170931fd134612bd08ef8b3d0198869cfe6e6c3cf7e006acf56029bcee4c0d7ce88a557ce21b05acdfdc547cd8669b3cd75390ecd3d5fe9cc498e70cb9ed109cb0bf4d2caada87dcaa8a944ca6f605dca247a61c93813c2c8056c20c74fc98cc749d4ecc712a95cc6ac745fc665ab70c5abd254c57678aac56e85b2c541960cc4fea445c4c3a943c397ce49c35c2706c31a71ffc2f82f95c25b793ec24a4dcbc2054b3fc1c7c6d9c18d666cc0b1d38bc01f313fbe91cc00be9151c1be3cff8dbdadf2e6bda79e73bceb6dddbca76cc7bc61b383bbec2fc5bb73ec4ebb314856baf6b536bac7e909ba7e2584
  | 8, 10 => 0xe7484ecae6c9add1e6b6c017e646e807e61bc707e60659a2e5b3348ae548998ee5439b84e4fa4eb6e4ee52bee3e7eb29e3db6be9e39c45fae2699555e1b418c1e15a8946e11b01c6e0ad28e6e02ff8c6dffc3c88dff6d8e6dfdc66f4df7e4a35df632782df333469df3041e7deea97d0ded08536dec9a6b6de2301cdddcd7784dd2676c2dcae7700dba8f6f6db9cc1d4db22e5a3db1011a3da67937eda3bba91d980a4dad92f797bd909a4cbd8bf007fd76b586dd7575791d744e4e4d702bf77d64c5e49d6069045d5a17579d57b2f68d56e1b5dd54d50f2d4f48d21d4e71ac7d4950c5cd46d5c29d4555e61d4289873d4029aa7d3e96be5d3dcceafd3c2bc15
  | 8, 11 => 0xffa59132ff42f187ff11ddb5fea82cddfe1aa226fe02d276fdae81a5fd7c02acfcfd74c7fbd7cab9fbb7c077faea3f8cfa551912fa3b72c5fa15893bf9305a69f891dd94f8213c27f7e6f7f4f7c4f1aef7705476f6ba45b7f65a6128f5d284e5f5b7f4c5f50052a3f4ea3e47f4e5aef1f4a87c20f412b20ef39a63bcf2d80fa1f2becd6af28e22a6f2301733f1c13b9ff16dda4df1585dc2f1551f9cf0ca0198f0c94cbff09436cef02010b5ef463ff4ee43f5cfed4cb68ced235708ec628b55ec49cb77ec02065ceb9a0147eb6e52dfeada512aea5ac554e9f35729e9ece1f0e9b0e5b2e98d012ee955a311e90c618ae7b46f4be7a23e5ee7919837
  | 9, 0 => 0xf98822def7e6f7f4f4ea3e47f1b3c92fdec9a6b6ddcd7784d54d50f2d292fa8ecd3d5fe9cd087d4bcbc2a3a1c9544dabc56e85b2c2f82f95be137c31b777c4cfb398956eaa83b7faaa179779a11191f4904481bd85e9baae7be7163e6aa6156163e0daa35c4f4d0e5c19f3644d8b8bdc4328eb013f2081f13dd5d1c13d421e4436c21e23343d60ba31caa44b30be63352efa42272a92cbe425b09a1419d9378512859ef0120d0f3e11f2fca40ebf39420c51f0e90a79ceff0542e9eb
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0cc33cc33cc33cc33cc33cc33cc33cc33ffffffffffffffff0000000000000000fffff0f0f0f0f0f0ffff000000000000ff00ff00ff00ff00ff00ff00ff00ff00ccccccccccccccccccccccccccccccccaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaffffffffffff00000000000000000000
  | 0, 1 => 0xffffffff000000000000000000000000ff00ff0000ff00ffff00ff0000ff00ff00ff00ff00ff00ff00ff00ff00ff00fff0f0f0f0f0f0f0f00000000000000000cccccccccccccccc0000000000000000aaaaaaaaaaaaaaaa0000000000000000ffffffff00000000ffffffff00000000ffff0000ffff0000ffff0000ffff0000
  | 0, 2 => 0xff00ff00ff00ffff00ff00ff00ff00eeeeeeeeaaaaaaaaeeeeeeeeaaaaaaaaffff0000cccc0000ffff0000cccc0000eeeeeeee00000000eeeeeeee00000000ffff0000ffff00000000ffff0000ffffffffffff00000000ffff000000000000ffff0000ffff00000000000000000000ffff0000ffff0000ffff000000000000
  | 0, 3 => 0xffff00000000ffffffff00000000fffff0f0f0f0f0f0f0f0c0c0c0c0c0c0c0c0aaaaaaaaaaaaaaaa8888888888888888cccc3333cccc3333cccc3333cccc33330000ffffffff00000000ffffffff0000ffff000000000000ffff0000000000000000ffff0000ffff0000ffff0000ffff00000000ffffffffffffffff00000000
  | 0, 4 => 0xffffffffffff0000ffffffffffff000000ffff0000ffff0000ffff0000ffff00cccccccc33333333cccccccc33333333ffaafaaaffaafaaaff00f000ff00f000f0f0f0f0f0f0f0f0f0f00000f0f00000ff00ff00ff00ff0000ff00ff00ff00ffcccccccccccccccc333333333333333300000000ffffffff00000000ffffffff
  | 0, 5 => 0xffffffffffffffffffffffff00000000f0f0f0f0f0f0f0f0fff0fff0fff0fff00000ffff0000ffffffff0000ffff0000f0f0f0f0f0f0f0f0f0f0f0f00000000000ff00ffff00ff0000ff00ffff00ff00ff0000ffff0000ffff0000ffff0000ff3333333333333333ffffffffffffffffffffffff0000000000000000ffffffff
  | 0, 6 => 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0fff00ff00ff00ff000000000000000000aaaaaaaaa0a0a0a0aaaaaaaaa0a0a0a0cccccccccccccccccccccccc00000000ffff00ffffff00ffffff00ffffff00ff00ff000000ff000000ff000000ff0000ffff0000cccc0000ffff000000000000fcfcfcfcf0f0f0f0fcfcfcfcf0f0f0f0
  | 0, 7 => 0xffcc0000ffcc0000ffcc0000ffcc0000cccccccccccccccc88888888888888883333333333333333222222222222222233333333333333330000000000000000ffffffff00000000ff00ff00000000000000000000000000ffffffffffffffff0f0f0f0f0f0f0f0f0a0a0a0a0a0a0a0affffffffffffffffff00ff00ff00ff00
  | 0, 8 => 0xffffffffffffffffffff0000ffff0000aaaaaaaaaaaaaaaaaaaa0000aaaa0000aaaaaaaaafafafafaaaaaaaaafafafaffffff0f0f0f0f0f0fffff0f0f0f0f0f0eeeeeeeeaaaaaaaa000000000000000033333333333333333333333333333333ffff0000ffff0000ff000000ff000000ffffffff00000000ffffffff0000ffff
  | 0, 9 => 0x11115555111155551111555511115555ccccccccccccccccccccccccffffffffccccccccccccccccffffffffccccccccaaaaaaaaffaaffaaaaaaaaaaffaaffaafcfcfcfcfcfcfcfc0000000000000000ccccccccccccccccffffffffffffffff333333333333000033333333333300000033ffff0033ffff0033ffff0033ffff
  | 0, 10 => 0xaaaaaaaaaaaaaaaaffffffffffffffffeeeeeeeeeeeeeeee0000000000000000ffffaaaaffffaaaaffffaaaaffffaaaaeeee0000eeee0000eeee0000eeee0000f0f0f0f0f0f0f0f0a0a0a0a0a0a0a0a0ffaaaaaaffaaaaaaffaaaaaaffaaaaaa0000ffff0000cccc0000ffff0000cccc55555555555555555555555555555555
  | 0, 11 => 0xf0f0f0f0f0f0f0f0f0f0f0f00000000f0f0f0f0f0f0f0f0f000f000f000f000ffcc0000cccc0000ffcc0000cccc0000aaaaaaaaaaaaaaaaaaaaaaaa00000000f0f0f0f0f0f0f0f0ffffffffffffffffff00f000ff00f000ff00f000ff00f000eeaaeeaaeeaaeeaa0000000000000000ff00ff00ff00ff00ff00ff0000000000
  | 0, 12 => 0xffffffffffffffffffff000000000000ff00ff0fff00ff0fff00ff0fff00ff0fffffffffffffffffccccccccccccccccffccffccffccffccffccffccffccffcccc00cc00cc00cc00cc00cc00cc00cc00ccccffffccccffffccccffffccccffff0000cccc0000cccc0000cccc0000cccc00ff00ff00ff00ff00ffffff00ffffff
  | 0, 13 => 0xfffffffffffff0f0000000000000000000ffffff00ffffff00ffffff00ffffffffaaffaaffaaffaa00000000000000000f0f0f0f0f0f0f0f0000000000000000ffffff00ffffff00ffffff00ffffff00ff000000ff000000ff000000ff000000fcfcf0f0fcfcf0f00000000000000000fffffafaf0f0f0f0fffffafaf0f0f0f0
  | 0, 14 => 0xffffffff00000000ffffff0000000000ffffccccffffccccffffccccffffcccccccc0000cccc0000cccc0000cccc0000cccccccccccccccccc00cc00cc00cc00ff00ff00f000f000ff00ff00f000f00000000000ffffffffffffffffffffffffcccccccccccccccccccc0000cccc000000ff0fff00ff0fff00ff0fff00ff0fff
  | 0, 15 => 0xcccccccccccc0000cccccccccccc0000aaaaaaaaaaaaaaaaffffffffaaaaaaaafc00fc00fc00fc00fc00fc00fc00fc00ffffffffccccccccffffffffcccccccccccccccc00000000cccccccc00000000eeeeaaaaeeeeaaaaeeeeaaaaeeeeaaaaff00ff00ff00ff00ff00cc00ff00cc00f0f0f0f0f0f0f0f0fffff0f0fffff0f0
  | 1, 0 => 0xee00ee00ee00ee00ee00ee00ee00ee00ffff0000ffff0000fff00000fff00000ffffffffffffffffff000000ff000000030303030f0f0f0f030303030f0f0f0feeaaeeaaeeaaeeaaeeaaeeaaeeaaeeaaffff0000ffff0000ff00000000000000ffeeaaaaffeeaaaaffeeaaaaffeeaaaaff00ff00ff00ff00ff000000ff000000
  | 1, 1 => 0xff00ff00ff00ff33333333333333333030303030303030aaaaaaaaaaaaaaaaaa00aa00aa00aa00ccccccccccccccccc0c0c0c0c0c0c0c0aaaaaaaaaaaaaaaaa0a0a0a0a0a0a0a0555555555050505055555555505050500f0f0f0f0f0f0f0f0f0f00000f0f0000ffaaffaaffaaffaaffaaffaaffaaffaa
  | 1, 2 => 0xffff0000f0f00000ffff0000f0f000001155115511551155115511551155115555555555555555555500550055005500ff00f000f000f000ff00f000f000f00000000000ffffffff0000ffffffffffffffffffffff00ff00ffffffffff00ff00ff00ff0000000000ff00ff0000000000ccccccccccccccccffffccccffffcccc
  | 1, 3 => 0xffffffff00000000ffff000000ff00f000ff00f000ff00f000ff00f0ff00fa00ff00fa00ff00fa00ff00fa00ccccccccccccccccccccffffccccfffff0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0aaaaaaaaaaaaaaaa0000aaaa0000aaaaffaafaaaffaafaaaffaafaaaffaafaaafffff0f0fffff0f0fffff0f0fffff0f0
  | 1, 4 => 0xffff0000ffff0000ffff0000aaaa0000ffff0000ffffffffffff0000ffffffff00000000ffff000000000000ffff0000ccccccccccccccccffccffccffccffccfcfcf0f0fcfcf0f0fcfcf0f0fcfcf0f0aaaaaaaaaaaaaaaaaaffaaffaaffaafffefefefefefefefe000000000000000000ff00ff0fff0fff00ff00ff0fff0fff
  | 1, 5 => 0xff00ff00ff00f000ff00ff00ff00f00000003333000033330000333300003333aaaaaaaaaaaaaaaaffaaffaaffaaffaaff00aa00ff00aa00ff00aa00ff00aa00ffccffccffccffcc0000000000000000ff000000ffff0000ff000000ffff0000ffffffff0000ffffffffffff0000ffff0000ffff000000000000ffff00000000
  | 1, 6 => 0xaaaaaaaaaaaaaaaaeeeeeeeeeeeeeeeeff00ff00fc00fc00ff00ff00fc00fc00ffcc0000ffcc0000ff000000ff00000000000f0f0f0f0f0f00000f0f0f0f0f0fffee0000ffee0000ffee0000ffee0000fffffcfcf0f0f0f0fffffcfcf0f0f0f000555555005555550055555500555555ffff0000ffff0000ffff0000f0f00000
  | 1, 7 => 0xf000f000f0f0f0f0f000f000f0f0f0f0fefefefef0f0f0f0fefefefef0f0f0f000000000000000003333333333333333ffeeffee00000000ffeeffee00000000aaaaaaaaaaaaaaaaffffaaaaffffaaaaffff0000ffff0000ffff0000cccc0000fffc0000fffc0000fffc0000fffc000000ff00ffffffffff00ff00ffffffffff
  | 1, 8 => 0xff00ffffff00ffffff00ffffff00ffff0000ff000000ff000000ff000000ff000f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0affff0000eeee0000ffff0000eeee0000f0f0f0f0f0f0f0f0fffffffff0f0f0f055555555555555554444444444444444ffffffffaaaaaaaaffffffffaaaaaaaaffffffff00000000ffccffcc00000000
  | 1, 9 => 0xaaaaaaaaaaaaaaaaaaaaffffaaaafffffffff0f0f0f0f0f0f0f0f0f0f0f0f0f0ff00ff00ff00ff00ff00aa00ff00aa00000000000000000000000000ffffffffcccccccccccccccc00000000ccccccccaaaaaaaaaaaaaaaa00aa00aa00aa00aaffff0000ffff0000ffff0000ff000000ccccccccccccccccccffccffccffccff
  | 1, 10 => 0x33333333333333333333000033330000ffccccccffccccccffccccccffccccccffffffff00000000ffffaaaa0000000000ff00ff00ff00ff00ff00ffffffffffffffccccccccccccffffcccccccccccc0000ffff3333ffff0000ffff3333ffff0f0f0f0f0f0f0f0f0f000f000f000f000000ffff0000ffff0000ff000000ff00
  | 1, 11 => 0xf0fff0fff0f0f0f0f0fff0fff0f0f0f0ffffffffffffffffff00ff0000000000ffff0000ffff3333ffff0000ffff333333333333333333333300330033003300ffff00ffffff0000ffff00ffffff0000fff0f0f0f0f0f0f0fff0f0f0f0f0f0f01111111155555555111111115555555555555555555555550000000000000000
  | 1, 12 => 0xffffffffffff0000ffff0000ffff0000ff00ff00ff00ff00ff00000000000000eeeeaaaaeeeeaaaa0000000000000000ccffccffccffccffccffccffccffccff00cc00cc00cc00cc00cc00cc00cc00ccaaaaaaaa00aa00aaaaaaaaaa00aa00aaffff0000ffff0000ffffffffffffffff0000000000000000ffff0000ffff0000
  | 1, 13 => 0xffff0000ffff0000ffaa0000ffaa0000fffff0f0f0f0f0f00000000000000000f0f0f0f0f0f0f0f0f3f3f3f3f3f3f3f3ffff0000ffff0000ffff00ffffff00fff0f0f0f0f0f0f0f0f0fff0fff0fff0ffffaaaaaaffaaaaaaaaaaaaaaaaaaaaaa00ff00ff00ff00ffffffffffffffffffffffffffcccccccc0000000000000000
  | 1, 14 => 0xf0f0f0f0f0f0f0f0f5f5f5f5f5f5f5f503030f0f03030f0f03030f0f03030f0f0000ffff0000ffff0000ffffffffffffffff0000ffff0000ffff0000ffffffffffff0000fcfc0000ffff0000fcfc0000ffffffffcccc0000ffffffffcccc0000fcfc0000fcfc0000fcfc0000fcfc0000ff00fc00ff00fc00ff00fc00ff00fc00
  | 1, 15 => 0xffffffff00000000fffff0f00000000000ff00ff00f000f000ff00ff00f000f000330033003300330033003300330033ff00ff00ff00ff00ff00ff00cc00cc00ffffeeee00000000ffffeeee0000000000000000ffffffff00000000ff00ff00ffeeffeeffeeffee0000000000000000fcfcf0f0fcfcf0f0cccc0000cccc0000
  | 2, 0 => 0x55555555555555555050505050505050000000ff000000ff000000ff000000ffffffffffffffffff00000000ffffffff00000000ffffffff0000000000000000ffffffffff00ff000000000000000000ffffff00ffffff00ff00ff00ff00ff00ffff0033ffff0033ffff0033ffff00330f0f0f0f0f0f0f0f0c0c0c0c0c0c0c0c
  | 2, 1 => 0xcccccccccccccccccfcfcfcfcfcfcfcfffffffffffffffff00ff00ff00ff00ff00ff00ff00ff00ff0000000000000000eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeefcfcfcfc00000000fcfcfcfc00000000fffffffff0f0f0f0fffffffff0f0f0f0fffff0f000000000fffff0f000000000ccccccccccccccccdddddddddddddddd
  | 2, 2 => 0xffffff00ffffff000000000000000000ffffffff00000000ffffcccc00000000ff00ff00ff00ff00ffffffffffffffff0000000000000000ff00ff00ff00ff00ff00ff00ff00ff00ff00ffffff00ffffcccccccccccccccc0000cccc0000ccccffffffff00000000ffffffff00ff00ffff00ff00ff00ff00ff00f000ff00f000
  | 2, 3 => 0xffffffffff00ff00ffffffff00000000ffaaeeaaffaaeeaaffaaeeaaffaaeeaaff00ff00ff00ff00ff00ff00ffffffffffffffff00000000ffaaffaa00000000ffaaaaaaffaaaaaaff000000ff000000eeeeeeeeaaaaaaaacccccccc00000000f0f0f0f0f0f0f0f000000000f0f0f0f0cccccccccccccccc00cc00cc00cc00cc
  | 2, 4 => 0xfcfcfcfcf0f0f0f0cccccccc00000000fffffffff0f0f0f00000000000000000ccccccccffffffffccccccccffffffff00000000cccccccc00000000cccccccc0000ffcc0000ffcc0000ffcc0000ffccffffffff00000000fff0fff000000000ffccccccccccccccffccccccccccccccaaaaaaaaaaaaaaaabbbbbbbbbbbbbbbb
  | 2, 5 => 0xccccccccccccffffccccccccccccffffffff0000ffcc0000ffff0000ffcc0000fffffffffcfcfcfc0000000000000000eeaaeeaaeeaaeeaacc00cc00cc00cc00ffff0000ffff0000ffcc0000ffcc0000f0f0f0f0f0f0f0f0f0f0f0f0ffffffff55555555555555555555555500000000ffffcccc00000000ffffcccc00000000
  | 2, 6 => 0xffffffffff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff000000ff00ff00ff00ff00ff00ff00aa00aa00ffffff00ffffff00ffff0000ffff0000f0f0f0f0f0f0f0f000f000f000f000f00000ffff0000ffffffffffffffffffffffaaaaaaaaaaaaaaffaaaaaaaaaaaaaa00ff00ff00ff00ff00ff000000ff0000
  | 2, 7 => 0xff00ff0000000000ff00ff0000ffff0000ffff00ffffff00ffffff000000003333333300000000333333330000000000000000ccccccccccccccccffffffffffff0000ffffffff00000000aaaaaaaaaaaaaaaaaaaaaaaafffffffff0f0f0f0f0f0f0f0f0f0fffff0f0ffff33333333333333333333333300000000
  | 2, 8 => 0xf0f0f0f0f0f0f0f00000f0f00000f0f0f0f0f0f0f0f0f0f0fcfcfcfcfcfcfcfcfffff0f0fcfcf0f0fffff0f0fcfcf0f0ffccff00ffccff00ffccff00ffccff00ff00ff00fa00fa00ff00ff00fa00fa000000ffffffffffff0000ffffffffffff00000000000000000000ffff0000ffffaaaaaaaaaaaaaaaaafafafafafafafaf
  | 2, 9 => 0xffaaaaaaffaaaaaa0000000000000000ff00ff00ff00ff00ff00ff00f000f000aaaaaaaaaaaaaaaa00000000aaaaaaaaffffffff00ff00ffffffffff00ff00ff00ff00ff0000000000ff00ff000000000000ffff0000ffff0000ffff0000000000ff00ff00ff00ff00ff00ff00000000fcfcfcfcf0f0f0f00000000000000000
  | 2, 10 => 0xf0f5f0f5f0f5f0f5f0f5f0f5f0f5f0f5ffffffffffffffffff00000000000000ff00ff00ffffffffff00ff00ffffffff00000000ff00ff0000000000ff00ff00eeeeaaaaeeeeaaaacccc0000cccc0000ff00ff00ff0fff0fff00ff00ff0fff0f00000000ffffffff00ff00ffffffffffffffffff00000000ff00000000000000
  | 2, 11 => 0xffaa0000ffaa0000ffaa0000ffaa0000ffffffffffffffff0000ffff0000ffff0000ffff0000ffff0000000000000000feaafeaafeaafeaafeaafeaafeaafeaaffffffff00000000ffffffffffffffff0000000000000000ffffffff00000000000000000000ffff000000000000ffff55555555555555555555000055550000
  | 2, 12 => 0xffff0000ffff0000cccc0000cccc0000fafafafafafafafafafafafafafafafafff0fff0fff0fff0fff0fff0fff0fff0ffffccccffffccccffff0000ffff0000eeeeeeeeeeeeeeeeaaaaaaaaaaaaaaaafffffffffffffffff0f0f0f0f0f0f0f0ffffffffaaaaaaaa0000000000000000aaaaffffaaaaffffaaaaffffaaaaffff
  | 2, 13 => 0xf0f0f0f000000000f0f0f0f00000000000000005555555555555555ffffffffffffffffaaaaaaaaaaaaaaaaffffffccffffffccffffffccffffffccfcfcfcfcfcfcfcfcf0f0f0f0f0f0f0f0ffffffffeeeeeeeeffffffffeeeeeeeeffffffffffffffffcccccccc00000000fffcfffcfffcfffcfffcfffcfffcfffc
  | 2, 14 => 0x33333333000000003333333300000000ffffffffccccccccccccccccccccccccaaaaaaaaffffffffaaaaaaaaffffffff000f000f000f000f000f000f000f000fffccffccff00ff00ffccffccff00ff00f0f0fffff0f0fffff0f0fffff0f0ffff00000000555555550000000055555555f0fff0fff0fff0fff0fff0fff0fff0ff
  | 2, 15 => 0xfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcffffffffccccccccffffffff00000000ffffffaaffffffaaffffffaaffffffaaff000000ff0000000000000000000000ffffffffffffffffffffaaaaffffaaaaffffffffffffffffeeeeeeeeeeeeeeeeffffccccffffccccccccccccccccccccffffffffff000000ffffffffff000000
  | 3, 0 => 0xffff0000ff000000ffff0000ff000000ffffff00ffff0000ffffff00ffff0000ffeeffeeffeeffeeffeeffeeffeeffeeffffccccffffcccc0000000000000000ff00ff00ff00ff00aa00aa00aa00aa00fff0fff0f0f0f0f0fff0fff0f0f0f0f000000f0f00000f0f00000f0f00000f0f00000000000000000f0f0f0f0f0f0f0f
  | 3, 1 => 0xfff0f0f0fff0f0f0fff0f0f0fff0f0f0fffffffffffffffffafafafafafafafafffffffff0f0f0f0f0f0f0f0f0f0f0f0ffffaaaaffffaaaa0000000000000000ffffffffffccffccffffffffffccffccffff0000ffff0000f0f00000f0f00000fffffffffff0fff0fffffffffff0fff033330000333300003333000033330000
  | 3, 2 => 0xffffffffffffaaaaffffffffffffaaaa03030303030303030303030303030303ffffaaaaaaaaaaaaffffaaaaaaaaaaaafffffffffffffffffffffffff0f0f0f0ffffffffffffffffffffffffff00ff00ff00000000000000ff00000000000000fefefefefefefefefefefefefefefefeffccffccffccffccff00ff00ff00ff00
  | 3, 3 => 0xffffffffffffffffcccc0000cccc0000fff0fff000000000fff0fff000000000ffaaffaaaaaaaaaaffaaffaaaaaaaaaafffffcfcfffffcfcfffffcfcfffffcfcffffaaaa00000000ffffaaaa00000000ff00ff00ff00ff00cc00cc00cc00cc00ffffffff00000000f0f0f0f000000000ffffffffffffccccffffffffffffcccc
  | 3, 4 => 0xffccffcc00000000ffccffcc0000000000550055005500550055005500550055fcf0fcf0fcf0fcf0fcf0fcf0fcf0fcf0ffffffffffaaffaaffffffffffaaffaaffffffff00000000cccccccc00000000fffffffffafafafafffffffffafafafaffffffffffffffffffaaffaaffaaffaaff00ff00aa00aa00ff00ff00aa00aa00
  | 3, 5 => 0x5555000055550000555500005555ffff0000aaaa0000ffff0000aaaa0000fff00000fff00000fff00000fff00000fffffafafffffafafffffafafffffafaffffffffcc00cc00ffffffffcc00cc00ffffffffffffffffffffffffaaaaaaaaffffffffffffffffffffccccffffccccfffffffffffffffffcfcfcfcfcfcfcfc
  | 3, 6 => 0x33003300330033003300330033003300fffffff0fffffff0fffffff0fffffff0fff0fff0fff0fff00000000000000000ff00ff00cc00cc00ff00ff00cc00cc00ffffffffffffffffffccffccffccffccffffffffffffff00ffffffffffffff00aaffaaffaaffaaffaaffaaffaaffaaffffccffccffccffcccccccccccccccccc
  | 3, 7 => 0xffff0000ffff0000aaaa0000aaaa0000ffffff00ff00ff00ffffff00ff00ff0011111111111111111111111111111111fff0fff0fff0fff0f0f0f0f0f0f0f0f0ffffccccffff0000ffffccccffff0000ffff0000000000000000000000000000f0f0f0f0fffffffff0f0f0f0ffffffffffffffffffffffffcc00cc00cc00cc00
  | 3, 8 => 0xffffffffaaaaaaaaaaaaaaaaaaaaaaaafffffffffffffffffff0fff0fff0fff0ffffff0000000000ffffff0000000000ffffffffffffffffffffffffffff0000ffffeeeeffffeeeeffffeeeeffffeeeeffffcc00ffffcc00ffffcc00ffffcc00ff00ff00ff00ff00f000f000f000f000fffffffffffffffffffff0f0fffff0f0
  | 3, 9 => 0xfffff0f0fffff0f0f0f0f0f0f0f0f0f0fffff0f0fffff0f00000000000000000ff00ff00ff000000ff00ff00ff000000ff00ff00000000000000000000000000ffccffccccccccccffccffccccccccccffffffff00000000aaaaaaaa00000000fffffffffcfcfcfcfffffffffcfcfcfcffaaffaaffaaffaaaaaaaaaaaaaaaaaa
  | 3, 10 => 0xffffaaaaffffaaaaaaaaaaaaaaaaaaaaffffffffffffffffffffffffccccccccff00cc00ff00cc00ff00cc00ff00cc00ffffffffffffffffffffff00ffffff00fffffffffffff0f0fffffffffffff0f0ffaaffaa00000000ffaaffaa00000000fffafffafffafffafffafffafffafffa
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x40180802005
  | 6, 0, 0 => 0xf80c0e020081581208018783a0b60480c0e1c008158060701004360560d00c040100031812030c830160a60c020060701005812080b81c040160485406070b01582a0303850020560480c0e020084d8240301004220c60800c0401078318100e0380802056048201a0c05829812080381802056
  | 6, 0, 1 => 0x48b40607010058200316008020f60401c0401158158122a0380802056148241003060298100303808022861381006020081581207010044c0560400c0e2500815812081201c040560900c46020084581208038080222604820061d0602d812080181c0221604820061e058298100310030160a6
  | 7, 0, 0 => 0x48fc0607010040ae090401c023e06815c12080181c023d02b8241003008dc0a3c70400c76070081416e3a0482006020f005c120801808023902b8241038010046e367048200e021a8340ae090401c680106815c123303808023202b824620303808020570400c6002008800ae090181c2c020c815c5e100181c040107b824102e0180802057
  | 7, 0, 1 => 0x268241003038040ae090181c0219028f1c100303808982002b824100303808960a7250e81208018046ee090400c0e0124815c120303808024802b8248e03038088c117048200607011140ae091c01c04010c8d9c74090400c580200b8248808018040a0b70482006070101486e090401c024206815c120320808023702b90010030380802057
  | 7, 0, 2 => 0x4820b0020081418e2f0400c58020083dc94571d024100303b824100301004185670495406072a0080ae4a0482006070082dc12080181c3a0505b92874090181c021971d024100301004a6e09010046e0d0c815c12082900c0e0505b824060701004a20570482006501b81416e090400c0e0227815c12080181c9c0102b8240601210dc32057
  | 7, 0, 3 => 0x4820040d0283014e3a04820b00701005c12082c01c045c02b96c94090400c02057040480607011180ae090188c04010c815c1208018d002050638bc100303808a00f72b8241003038080ae2722068060200815c880801808022002b824105a03808a00570480c0e02008640ae090400c0e0202965c1208019080a0c0538240607280640a0b7
  | 7, 0, 4 => 0x49a01003010040ae093380c0e0200845c1208018047c05063824106603808020570482006073287416e3a0482006071a005c12080181c685c02b824c83f0398c020570400c04501b8800ae090181cc40130815c120803808026002b824100301004be0570480cbc02008640ae092e80c0e0200815c52080181c022002b8e812080181c840a7
  | 7, 0, 5 => 0x48540602008dc0ae09040e00e011b02dc060701140322002b8241003039c40a0a71d0241003038047ce090401c040138015c1003038083a2002b824100303808026f7049ac0e02009b80ae090400c0e013682dc1208018080a0a3638e81208038081a0a7049acd402008dc0ae082900c0e0210015c120801808020534b8e812080181c04357
  | 7, 0, 6 => 0x1782006071a0041ee090401c045c06815c12083c81c040102b824f00801808020570480c82070081416e770400c0e0200815c12760181cea0505382006070b008400570482006073a1400ae2f041600e020083dc12083981c04050538e812080181c0242704820c863008dc0ae092380c0e0228045c12080181cb84202b9c85e080181c04017
  | 7, 0, 7 => 0x48210203038080ae2f0400c0e012103dc12080181cca0b0538241080038080a0a7048200623388040ae571d0241003010ddc1208019fc023702b824105a03804840573f0241003038080ae3a0480c04011b865c1208321f40e0102b9f010033d8046e05704820067a010dc0ae093201cc6010c815c1208008dc1a0505b8e8120803808020d7
  | 7, 0, 8 => 0x178200e02008341ee090400cbc010282dc4e1a0181c0405053824100301005080570400c02421b8800ae090400c0e3605829c10030380440051e39f006073d804320570480c0e7a010640ae080900c0e0228015c120803a0c040d02b8240e01068640a0b70482006230081416e081c01c0401100d9cb63a04820060228382406820380802057
  | 7, 0, 9 => 0x181c02420c8800ae090181c048d0c815c12080181d188b02b92874080181c02207048200607012280ae09042000e0200815c1002008dc1a2002b8241003180080a0a704820060200a240ae032081c040110015c12084401d0e0202b8e8120801808180a704a180607010040ae571d024060701065c1203039fc021902b82406850380802117
  | 7, 0, 10 => 0x490212202008dc0ae092381c040106845c0e0200834322002b82006230100440057049acd4070081416e3a04a40100303805c4e1a0181c040102b82406074600432057048200e0200a3c6ce080181c040110015cb65704820060202b8200607280800a0b704820060700a380ae0904200460200815c12470181c024208b96c12030100432057
  | 7, 0, 11 => 0x480c02190283016e090181c04194d015c12084c80c0e0202b820703b038080236704a612e03010040ae3a0482006011b82dc121001808023702b8241003038092c057048200607012540ae3a04820060701171c12150181c020505b82488084a008020570400c0e0200a4c0ae4a04820060728015c1208039d0020d02b820065e0100440057
  | 7, 0, 12 => 0x359a80e02008800ae3a04820060741809c74090181c021905b82410030380898057048200e0200a780ae031d9040e0200815c12084e81c040102b8bc1003010041e0c70480c0e02230640ae090400c0e9c00815c120848a6c040102b820063b038080a0a7040480607009080ae5b1d024100300909d249103808021902b8241003418080a0c7
  | 7, 0, 13 => 0x1d0200602008dc40e5b0482006010282dc10031d81c040102b824100303a340a0b7041900e63008800ae090400c0e0200a85c2a0303808022002b8a412080181c0a0a7048200e0200a800ae080181c04014f815c5e080181c045c07b95c74090400c0e0b71d024105a0380802e0922020060202829c101203808020d02b96c740904008020d7
  | 7, 0, 14 => 0x480cd4073f8040ae09041a9360200815c1003039e8042002b82410033a0040a0c70401c020d1001416e0922020060200815c10031d978040102ba980607010054a0570491c06020084418e090401ca04206815c06020086440050638247e0303808a0057048214803038040ae0901a8c04010c815c12080181c04a202b824103803808026d7
  | 7, 0, 15 => 0x480c0e7500ab80ae09018b004010c815c12085680c0e0202b82410520181c04057250241007008340ae0904221580701015c12080181c04ab0538e812080181ce801701aa80e02008800aea90181c040154015cae3a0400c0e0210389c3403039fc020570400c0e7f008800ae095380c0e0200815c120301078021902b8e806070100432207
  | 7, 1, 0 => 0x480c0401298640ae090400c04015a015c12081c01c04360538256603038080205704ac81003010040ae090400c0e0258815c12100181c020505b8202403010040a0c70400c0e8c008800ae090400c0e460282dc12b00181c040102b82410af03808020572d8200602008800ae090400c0e7123015d24084881c020505b82006070123440057
  | 7, 1, 1 => 0x4ae80607010040ae090400c68011b815c12032081c04050538247e0303804840570482006502101418e091c1040e02008d9c12b90181c040102ba48100701005700570482006421b81414e3a0482006075b809c12080181c0a0a1e38241058010046e057048216c07010040ae09042500e0200815c74080900c0e0200b82406b5038040a0b7
  | 7, 1, 2 => 0x800c0e02008800ae090400c023e1b815c10bc0181c040102b8247e07010041a057048207007010046ce080181c044610015c74090400c0e502138241002280340a0c70480c0e420c81414e092c01c04010c815c943a0482006070538e812bb0400c0e027049aca46a038080ae09040086e0d02829c1003008800a0c05b8241080038088c057
  | 7, 1, 3 => 0x48200607459080ae09019040e0200815c12081c17804011b38241003011400a6c71d0241007011401ae08018ec0e0246815c120701034320505382410035f008020570480c0e021a8640ae4a04820060102831c1203038d0021902b82410030f0040a0b71d02006070088016e090400c0e01028f1c12080181c02bd05b82410040180802057
  | 7, 1, 4 => 0x481c0401068640aec10400c0e1401015c12760181cea5002b824100332878020b7043000607010040ae0801afc040110015cae090400c0e4202b824107303808a0057048200e02458340ae0801a8c040110015c120320978040102b82406070090832057250e812080181c02e090400c0e7128015c1203038047c1902b8241003160040a0b7
  | 7, 1, 5 => 0x4b240607010040ae08018b0040110015c12080181d900102b824100303994a00b7048210007011400ae096381c040163015c7409040b8060200b824d66a038080a0a704820060200b140ae096200c0e0200815c74c304820060200b82006020f004400572b8241007010340ae090400c02530282dc12080181c04c202b91c24030380802117
  | 7, 1, 6 => 0x480c0e0200b400ae083380c0e020083dc12080181c04cf02b82410034d80484057138680607011400ae3a0482006021b829c120801b38040102b8241058038040a0b7048219a07010040ae080181c04016603dc10030380440cb02b8241001210340a0c704820c8073181414e091f80c040102831c12150181c040505382410070103594057
  | 7, 1, 7 => 0x1d13412080181c02e7c0400c0e7b02829c12084d808020d02b82006020094c40057048200e0d0282c14e090400c600228015c12030380802d202b8241073038086a0570482006071a81416e09359a80e0200815c12080180484053638e8120803804840d704820060200b440ae3a048fc060701005c74090400c045006382406020c814180a7
  | 7, 1, 8 => 0x1d02410030380916e082c01c040110015c12080181c04d902b8241003039080ad87048200e71008340ae090400c0e016b815c12081c01c048d1b3825ac03039d4020576a8200607010040ae09041cc0e0121015c12080380802d402b8241003039fc0a0a704820040106814d8e090a80c0e0200815c12d30181cea0102b8e8120303808320a7
  | 7, 1, 9 => 0x480c02370c81416e080181c043510015c1208038081a056c38e812030380802197049d80e75008340ae090181c045c0c815c1003038d0022002b824100303a300a0a70480c8207012340ae090400c0e016e015c1208038041a0505b96c1208018080a0a72b82410030101418e096d80c0e0200815c100303908400505382410da0180802057
  | 7, 1, 10 => 0x2d8241003010040ae080181c024210015c1003038047c2002b820063b03808a0057178200602008dc1ee090400c020f0602dcb64a1d024100300b82410036f808020570400dbc07010041ee09042000e0121015c200303808020507b82406aa03808020572b8e812080181c04e08038081a2002829c12dd0181c040102b8241003418086e057
  | 7, 1, 11 => 0x138680e02008340ae2f0181c04010c83dc1007010041a2002b8241003038080ae57048200ee400b8c0ae92042440e0202829c120801814180b0538241007013881a057049680e02008640ae0922020060228015c74090400c02420638480607010040a11770825c0030380802e090181d06020c815c120803994020d05b89c34030380484057
  | 7, 1, 12 => 0x482006710081418e097600c0e0200815c74090400d360200b824100375808020570491c0602008dc22e09040c0040106815c12080181c04ea02b80c04011b864400571d02410030382c14ee904820700701005c12100181c0405053824100301005d00c71d02410020083418ee70d00c0e0200815c52090400c0e5002b82410e60380802057
  | 7, 1, 13 => 0x4821e007010040ae090400d460202829c747e04820060701382410030101418d8704bbc0607010040ae3a04820060738805c1276019d402050638241003010040aee7490212207010040ae7c0400c0e1400815cf8150181cf60102b8e8120801808026c7040ec0e02008146ce3a049e0100301005c1208019d0023702b82410037680802057
  | 7, 1, 14 => 0x40480602008dc0ae3a0400c0e0210029c12035a81c040102b825e80303808020571d024100303809b0e08018ec0e0121015c12f30181c040102b8e812760181cea017790680607010040ae094c00de20200815c1203039d0021902b8e812083981c040171d02410030380416e090400c0e5c0282dc1003010800a0c05382420030380802057
  | 7, 1, 15 => 0x900c0e02008640ae5b1d024060200865c5e080181c020f05b82410030380802f97048207007011406ce3a04821000701005c12082d01c020505b89c3403010040a0c7049101003009080ae081d81c040106815c120801809f00102b82410037b8080205704820060200bd80ae090181c04017a815c120801994020c05b8241080010040a0c7
  | 7, 2, 0 => 0x7d8200607010040ae0904008a03706815c10030380802fa02b8a41208038041a0570480c8207011400ae0904148060721015c1003008dc400505b9f012080181c2c057041600e02008141ee3a13868060701005c74080181c0401103820060701170400572d95c74090400c04e0922020040106815c120801940843702b8241003039400a3c7
  | 7, 2, 1 => 0x41680e02008800aeff0400c0e0200815c1208038083a0d02b8248e0303804220b70400c0e83010800ae030380432200282dc12080380802fe02b9281208018046e0570491c06073880422e09041480e0206815c120303940841902b92874090400c0e507048200e6300bf40ae09043f00e0200815c12080181c3a4202b8e81208018c004017
  | 7, 2, 2 => 0x42440e020081606e080900c0e7100815c12081c01c02421b382410992d01c040570491d00070100422e08018ec040102831c945704820060702b8248207010040a3670482006071a01414e090401c2c0206815c94090181c021902b826046a038080205704c040607010040ae09041600e0202829c1207011401a1902b82410030100600057
  | 7, 2, 3 => 0x482006070141c0ae090401c020d028f1c123f01808023702b8e812440400c040170480c8207009080ae080181ce80110015c52090400c0205063824d66a03808a00571d02410a40181c02e093501c040183015c100303808030582391c060701004401170404806070081416e5b1d02410030082dc12082c01c040102b8e810031d81c04017
  | 7, 2, 4 => 0x1d02410520181c04e4a1d024100700835c12030114032050638242a0303c3002057040490007010040af0a0400e160200815e15090400c040102b8e8120801808a03770480c04370c81414e090400c0f0800815c124103808020d02b8a474090400c0e01704820c807319400ae0904148060202831c12150181c045002b8241001210dc1a057
  | 7, 2, 5 => 0x48204602008340ae090181c021989015c74090181c04500cbc44100303808020570482006160101418e7c0400c0e7b28015c12088801c040102b82410032f004840571d0241003038083ae5b1d020060200881c12080181e1e0102b8241007280340a0b7048200e0200c3a1ae0903804840d0c815c12080188c024202b8e812085680c0e027
  | 7, 2, 6 => 0x400c76073a0040ae090400c0e028d015c100301004411902b824100700836300572d8241003011400ae080181ca04210015c120303809161902b824d407010040b1771d02410030385804f160400c0e0200815cae090400c043702b824105e010041a0578a82411140380802e090400c040100031c12080181cfe5002b82411130380802057
  | 7, 2, 7 => 0x48200607014800ae08440ec0e0200815e140904168040102bc7c10910380802057048223c03038080ae090400d370c01015c1007011401a2002b95c120303808320570482006010283078e09044740e0200815c00090400c180b053024d66a0380484057048200607461400ae09040e004011b031c111c0181c040102b82410038d81c04057
  | 7, 2, 8 => 0x1d02406410380802e090a81c040106815c120300908320506392874090400c020c70482006370282c14e080181e4a0192015c120303808032302b8250007010040a1171d0241003009086ee089100c0e0200815c74090400c0e011e382411210181c02057250200607008800ae0901904040102831c12150181c024202b8246203038040a0b7
  | 7, 2, 9 => 0x48200671008dc0ae3a0482006072802dc1203038640a0b053824200303808a00571d02406070090832e09010041a1902831c13280181cea0102b8e81208010046e0d704a047e03038080ae090800c580200815c12080180a4e0102b8247e03038040a0b7490212207011400ae090400ca0050602dc12900400c0e0102b8241003038064c0b7
  | 7, 2, 10 => 0x48200607014b00ae09018080219029b1c740903808020d0cb8e812080188c0401704cac0607010040ae2f0400c0e0207829cf808039ec020d02b82410073d0081a0571d02410030380802e090400e540200815c12082d01c0405053824069b01004320570d00c0e020081400e090400c0e0294815cae3a048200607213825b607010041a057
  | 7, 2, 11 => 0x48226203038080ae090401c040198015c12080181e5e0102b8240607388043205704cb80607010040ae08018086e2002829c12086f808020d02b824100303808032d70482006074581416e3a04820065e01005c1208018086e056c396c120801804840572b8e81208038081ae093b00cea011b815c1208039fc020d02b824100303a3484057
  | 7, 2, 12 => 0x178200607010041ee090400cca011b82dc126b3500802050638241080010046e05704840b007010040ae570482006070282dc1208010041b3302b96c1208010041a0570401c0242068800ae093981c04010c815c120303804320505b8fc06070100440057990248e030380802e090401c048d06815c1003011404005063824100351808a0057
  | 7, 2, 13 => 0x482006020602c14e0904190c60102831c4e1a01808023702b8242a03010040a0c70482006073a01414e09044d40e0200815c12100181c680102b8248e0303808220a70482070073a0046ce3a0400c0e0228081c13343501c040102b80c0e020c8800a0a704821bc07010046ce090181c041902b61c120801a8e180102b8241007460041a057
  | 7, 2, 14 => 0x48200607014e80ae090800c0e0121015c7409041900e6300b8e812150181c04017048200739010040ae090400c0e4621015c12080181c033802b82006070122c400570480c0e650086416e094001c04010c815c12032081ce80102b8226e910380802057048226c07010040ae92042440e0121015c12084281c04011b38e8126b3501c04017
  | 7, 2, 15 => 0x48400e02008340ae090400cfe0102831c12470188c040108b8241007011181a0571d02406020086418e090400d36010282dcae080181c042002b82006073d8067a05725024100303cf002e7c0400cf60102831c1208019e804050638248e03038080211704a208207010040af3b0d00c0e0200815c060701004322002b824100106814180b7
  | 7, 3, 0 => 0x4820b02c010040ae0801804842002831c120303808034108b82410030380a800571d0241003039fc02e090400cbc7400815c109103808033f02b8e8f8080181cf60171d0241003039e804e090400c0205059b1c120303808033e02b8e81208038041a0b70404806070101414e09018c004010c815cb63a04820060205395c74090400c040c7
  | 7, 3, 1 => 0x2d8e812080180802e090400c3c0121015c74080181c02421038200401068800a0c71d0241003038091ae090400c040102d21c120851808020d02b8240602008668e05704820b007011400ae090400c583400815c74090400e8c0200b8268a08018080205704820e6070081416e09a21a80e0200815c1208a181c040102b89c06070100684057
  | 7, 3, 2 => 0xa60200e0200d2c0ae090400c580121015c120801078020d02b8200602008800a6c71d0200e020083440e09042000e7100815c10120188c040102b8e812080181d180170400d3602008800ae090400c0e3428015c120303808034a02b820060710014160a7048200e0200d240ae080900c0e0200815c10031d808023702b82410030381416d87
  | 7, 3, 3 => 0x1386806070081416e083981c040110015c100303804400505b824102c010041a057148241003008dc0ae0801d400e0200815c1003039c4022002ba481091010040a0c70485406073d8040ae031d81c04010c815c94090400c0e0505382576080181c040570482100070081416e090400c0e0202d3dc1208a701c040102b8200607010829a057
  | 7, 3, 4 => 0x48400607011700ae3a04820060701119c52090181c021902b8241058038d0020570482006070154c0ae080181c042002b61c1208a901c040102b820060701006a20573b00c0e75008800ae3a49021220701005c74090400c020c05b82410030094c8405704820a403010dc0ae092200c04010c815c121001808020506382410030094c7c057
  | 7, 3, 5 => 0x480c0e020e8640ae090400c0e02ac015c120801d5c040102b82410030b0086e05704820b007009080ae080181cca011002dc108003808022002b824a40303808320570482007560380802e090d00c0e7f00815c115503808035402b82410020094c1a05704d142a03010040ae4a04820060700815c1203011406e1902b8e812100181c04017
  | 7, 3, 6 => 0x1d02006020088018e092ad7c060701015c1208039081a050538247e03038080a0a71d02410035180802e090400c0e3521015d86090400c040102b824060701006bd5d70482006073a2340ae090400eb80701015eb75a0400c0e0200b868060701006b2057
  | 8, 0, 0 => 0x120801808a005063800f8090400c0f0c00816000090400d2207010040b00004820c803038040a0b8000001208018086e0505380124080181c040110016000090400c0e0200816c300004820a40303808020580002410030380802ae02c00012470400c0e020282a0007c048200607011400b000048200607928080205800024060701580021902c00012080181c040182816000080181c0463008800b00004820340303808a0058
  | 8, 0, 1 => 0x24076603808021902c00012470400c0e0200816000001d024100303808a0e00000240607010640a0a700024100303808a04202c00012080181c2c02008160000904594060701014150000400c0e02008344005800024100303850040102c00012080181c0401a5816000090400c7607010040b00004d901003038040a0b800024100303d8c020505c00000090401c024206815c00090400ec4070101415000000247e030380802057
  | 8, 0, 2 => 0x20c80303808022002c0005e090400c0401028320016a048200607010040b0000482006023a8040a0c80002530080181c020505c00012080181e180121016000090400c0e02b48040b00004821100303c30040580002411680181c040102c00012470400c460200816000080181c040110014170000480c0e0200865500580002410033501c040505400182080181c040110016000093b02006073a8040b0000482006070159c02058
  | 8, 0, 3 => 0xbc12080181c045c02c00074090400c0e023a806000090400c056d0094c0b0000015c12080181c0405700024108801808023702c00012080d00c0e0121016000090400cd407010040b00004820700303808a0058000241003038080a0f05400000090181c04010c815c0009b60200607010040b000048200f0c010041a058000241003b581c040102c00094090400c0e0200816000920400d2207010040b0000482006070100682058
  | 8, 0, 4 => 0x24077203808021902c00012080181c0401b8816000090400ee007010040b00004820060701006bc058000001208018048405063800f8090401c040106816000090400c0e65010740b00004a200607010043205800024100303808020500400012080d01c040106816000090400c0e0200815570003e0241003038048405800024100303808036f02c000742f0482006070100600027040680607010040b00004820060701006dc058
  | 8, 0, 5 => 0x24aa0803808020d02c000120801c500e0200816000090400ecc07008141700000024100303814160a70002410380380802051b400012080181c0401ba016000001d02410030380484e00000241002008340a0c700024100303808a00508c00012550400c0e0121016000092a8211003038080b000049d8100303808a00580002411730181c040102c00012080181c0401029b6000980400c0e02008800b000048200607010040a0f8
  | 8, 0, 6 => 0x9c120801808023702c000943a0482006070081600000048200607388040ae00048200607010061c058000241003860080205064000126b0400c0e020282a000090400c0f6d009080b000048200607b68047c058005e012080181c040102c00012080181c0401bb8160000004820060200814d8e002d824100303808020580000074090401c040106b800120803808024206816000090400c0f76010040b000048200607015d402058
  | 8, 0, 7 => 0x100303808400505380012081c01c040106816000090400c0f79010040b0000482006f1038080205800024101a01808020506400000090400c0e0202b61c0000049d806073a8040ae001d024100303c3004018000241003039940405054000121a0181c047500816000090401c056d008340b0001d026b4080181c040180000012083981c040102b80000090400c0e010282dc000904220069b010040b0000482070030380484058
  | 8, 0, 8 => 0xe812080d00c0e0200c00012086b00c0e020081600009be8200607010040b000048200607010040b7c80038474090400c0e0200c00012080181c04019e8160007c048200602008141900004dec1003038080205800024d6080181c040102c00012080181ef402008160013b048200607010040b0001382406070100432058000241003038080a3605400012d30400c0e0200816000096380c0e02008640b0000400ecc070100440058
  | 8, 0, 9 => 0x24aa0801808020506400000270d00c0e0200815c017e048200607010040b00000020060701004400570024812080181c040505400012080181cca02008160010a048200607011400b0001d1f012080181c0401800024100303804840508c002b6090400c0e0200816000000482006073280416e0004820076203a30020580000012084001c040102b80012760400c0e0121016000090400c0e023181415000048211003038040a0b8
  | 8, 0, 10 => 0xe812550400c0e0200c00012080181c04501001600000048200630010040ae000480efe0701004320580015c74090400c0e0200c00012470400c0e02230160003a04821c0030380803000000e8120801808020c7000241003010048405064000120803808020d02846000090400c0e02280640b00004822be0303808020580002410030380802051b400012080181cf40200816000093b0200e02008340b0000482006580380802058
  | 8, 0, 11 => 0x24103801808020506400012080181c040102e12000090400c0e0200e0c0b0000400c0e02008814a0580002411820181c040102c00074090400c04011b816000090400c056d0081419000048200607010070205800021100303808022002c00012080181c04050582a000090400c0e0200e000b000490241003038080205800024100303808f65002c00074090400c0e020090a000090400d4607010040b000048200607010340a0a8
  | 8, 0, 12 => 0x2410030380802cc02c00312090400c0e0200816000090400c0e01216200b0002b8e812080181c040580002411870181c040102c0007409040e0060701006000090400c0e02008161b0001d024060701004320580009c12080181c020505c00012080181c0401068160010a048200607010d40b0001d02410030380ada018000270c080181c040102c00012083200c0e020282a0010a04a601003010040b000048230a030380802058
  | 8, 0, 13 => 0x428120803808020d02c000120801e340e0200816000090400c0e01210640b000048200607010040b8c8000241003010040a1106400012760400c04010283200009041900607010040b00004820ce0303808020580002410034881c045002c00012080181ca802008160018b048200607010040b00000020063b038080205700024100303e28040102c000f8090400c0e7b008160010a048200607009080b0000482006410380802058
  | 8, 0, 14 => 0x52090400c0e0102b8022a090400c0e02008160003a048200607010042300004820077f038040a0b80009c12033501c040102c00012470400c0e0228016000090400c0e01210800b00004820060701006b2058000e812760400c0e0200c00013640400c0e02008160000904640060700814170000482006070158c0205800024118f0181c040102c000120801e380e020081600000049101003010040ae0004a601003038080a0a8
  | 8, 0, 15 => 0x2410033501c045002c00000090181c04500c815c0009045940607011400b000c982410030380802058000241003c901c040102c00012084881c0401028da000090401c047b008340b0000482007910380802058000241003b101c045002c00012083200efe07008160000004820a403038080ae00048200e02008344005800428120801d98040102c00000090400c04501b815c00270400c0e02008800b000048200e020083432058
  | 8, 1, 0 => 0x2410881c01c040102c000120801a140e0200816000090400d2207009080b000048200607015800205800024d6083501c040102c0005e090400c04011b816000090401dc802008340b000000241003038580405700020077f03808022002c000120801808ea011b81600009040e006073a0040b0004902410910380802058000e812080181c020505c00012030398804010c816000090400dbc07010040b000ca02410030380802058
  | 8, 1, 1 => 0x272a080181c040102c00000090400c02421b815c00000482006070081478e001d42812080181c0401800024340303808020508c0001208019680e020081600009041a80e02008146d000000241038038080236700024100301004320506400012470400c0e012101600009042440e02008340b0001782406070100432058000240607011d4021902c00012080181c04500283e00009040540607010040b000048200607010040b038
  | 8, 1, 2 => 0x1c812080181c040102c000000904008023706815c00090400c047b008141900004822040303808020580065c12080181c040102c0000009019040e0200815c00090400ec407009080b0001d02410030380802198000248e0803808020d02c001d2090400c0e0200816000090400c0e0200e580b000048200602008800a0c8000e8100303808022002c00012080181c04015e816000090400c0e0200aa00b000048200e020083696058
  | 8, 1, 3 => 0x2410030380b340102c000000903808020d0c815c0009045940e02008340b000048cc10030380802058000241003328083c0102c00074090400c0e023d806000000482006072801416e0004822c407010041a0580002410033501c024202c00000090181c02420c815c0009045940607009080b000048200607cc8080205800024100303a1c040102c00074090400c0e020088200000250e812080181c02e00cc02410030380802058
  | 8, 1, 4 => 0x24060786008021902c00012080181cca022801600009046740607010040b000048200772038080205800024101a01808023702c000120801a4404010283200009ce0200607010040b0000480c0e02008658c05800024100303804840507c000139b0400c0e0200816000090400c0e02008c80b000049ac100303808a005800024100303808030602c000120801c3004011b816000080181c0401100160900004820d407010041a058
  | 8, 1, 5 => 0x24100303804857702c0000009359a80e0200815c0009046780607010040b0000491c1003010040a0c800024100303808a0051b400074090400d220701006000092a8200607860080b0000002006070114040057001f0120801808023702c0023e090400c0e0200816000090400c0e0200814ad000048200e02008340a0f800024117003808020d02c00012080181c04017e816000090400c0e0200a940b000178241003038040a0b8
  | 8, 1, 6 => 0x2411a10181c040102c00012080180802421b816000090400c0e0200814790000482007a003808020580000012083201cc60102b80012550400c04011b81600027048200607010141500049024100303808a00580000012150181c040102b8007409238200607010060007c0480c0e02008640b000850241003bf808020580002410030380b3e0102c00012080181c04632801600009040400607010040b0000486806070100432058
  | 8, 1, 7 => 0x24aa0303808021902c00348090400c0e020081600000048200e010681416e000482006070168c02058000e812080181c053c00c00012080181c0401a10160003a048200762038080300004820066a010040a0c80000012030100432050638005e080181c040110016000090401c0401870340b000d102410030380802058000200607011d4022002c00012080181c040102c5e00009019a80e023a8040b000000e812080180802377
  | 8, 1, 8 => 0x12080181cfe0102b8001208d380c0e020081600027048200607010040b0001d02410033501c040180002410030380803a602c00012086380c0e0200816000001d02406070100432e000482007a50380802058000e81208b280c0e0200c00012030380802420c816000090400c056d008dc0b000250e812080181c0401800000f8080181cf60102b80012080181c045006816000000482006073d0080ae00049ac10030380484058
  | 8, 1, 9 => 0x24060701004326102c00012030380ada010c816000002d8241003010040ae0000020060700908400570002650080181c040102c00012083200c0e0228016000090400c0f0c00814170000455406070100440058000241003010040a0f06400012080181cca0121016000090400f5007010040b000049ac1007010041a058000241003bf81c040505400012081c00c04011b816000002b8e812080181c04e00048200607011400a0b8
  | 8, 1, 10 => 0x241003010046e0508c00012089b80c0e020081600009d48200607010040b000490241003038048405800024ec0801808023702c0001208442440e0200816000090401c0401068146d000048203403038040a0b80002411900181c040102c000000803808020d10015c00091c00c0e02008640b0001d024100303808020f80000012080181d180102b800120803994040106816000090400d5807010040b000048200607009080a368
  | 8, 1, 11 => 0x24ec0303808021902c00012080181d06020081600000490212207010040ae0000024100300814180b700020060786008022002c00012980400c0e022801600009046b40607010040b000490241007010041a0580016c74090400c0e0200c00013ac0400c0e02008160003a04820071403808030001d0241003038080a0a8006ac12080181c040102c000120803808c60106816001aa048200607010040b0003e0241003038040a0b8
  | 8, 1, 12 => 0x2668080181c040102c0008e080900c0e02008160003a048200607010040b000048200607010067e05800024d608018080205064000101a0181c040110016000090400c0e0200ebc0b000000e812080181c020b70000012100181c040102b80012550400c0e010282e000c1048200607009080b00004820070b038080205800024100303804840d02c00012030380802190284600009848200607010040b000048235c030380802058
  | 8, 1, 13 => 0x24106403808020d02c000000801808022002831c014c048200607010040b00000024100351808020570002410030380b620102c000120801994040102832000090400c0f6d0081417000138241003039fc02058000e8126b0400c0e0200c0001208441a80e0200816000090400c0fb0010040b00004820c8030380484058000241007010041a0505c000f8080181c040110016000090401c0401068161b000608241007010041a058
  | 8, 1, 14 => 0x240607010043205aec00124090400c0401028320003a048200607010046d0000482007b403808020580000074080181c04011038001208d980c0e0200816000080181c0401210800b000048200602318040a0c80002410030380802058240005e080181c04010283e000550400c0e02008800b0001d024100303994040180056c74090400c0e0200c00012080180802051b03200009040e006070081417000d902410030380802058
  | 8, 1, 15 => 0x20700303808022002c000120801808f6011b816000094c0200e02008340b0000482288030380802058000241003038040a1105c4281208019a80e0200816400090400c04011b8800b0001d24812080181c0401800428120303808021902c00012760400c0e010282e000080181c056d008800b000048200607010040bb58000e812080181c046300c0005e090400c0e020083e000090400c04011b8640b00004a6010030380484058
  | 8, 2, 0 => 0x240607011ec021902c0001003dc81c0401100160003a60824100303808030001d024100303808020d800024060701004322002c00012080181c05b800816000090400c0e0200edc0b00004910101a0180802058000241003010040a0c05c00012080181cc40200816000c1048200602008141900004ed810030380802058000bc12080181c0405054000120801808020d02832000092380c0e020081423000048200607011d40a0a8
  | 8, 2, 1 => 0xe812083200c0e0200c000120801d980e0121016000000482006072101414e00048211003b301c0405800024100303808028f02c0001003038080220028460000004820b007010040ae0004820067303808020580002776080181c040102c000ec080181c04011001600009019a80e020081423000048200607010040bba8000bc12080181c040102c00152090181c04010c8160000904190060200814190001d024100303808020b8
  | 8, 2, 2 => 0x2410034001c040102c0001038018ec0e020081600009df0200607010040b0000491c1003010046e0580000012080181c023e02b8001208aa80c0e0200816000080d00c0e02008141f0008a8e812080181c040180002410120181c040102c0001208b301c04010681600000048200e020681414e00048200607010077a0580000012080181c680102b800120801ef00e0200816000090400d2202008dc0b0002d8e812080180802058
  | 8, 2, 3 => 0x2410880181c024202c000120801d880e0245816000090400c0e01100141700013824100303808a005800024660803808020d02c00012470181c04010c81600009e00200607010040b000000241007010041a057000e812980400c0e0200c00012080181c02190282e000090400c0e0200efc0b00053020060701004400580000012080181c024202b8021409041cc0e02008160010a04820060700814170000480d22070100432058
  | 8, 2, 4 => 0x24066a03808021902c00013650181c04010c816000094c020b407010040b000850200607010044005800024108803808020d02c00013c20400c0e02008160007c04820060701014150000480ec407010043205800026b4080181c040102c000120803808020d19016000090400c0e02009b80b000048200607010058c05800024101a0181c04050540001208019a804011b816000090400c0fc1010040b000000240602008dc32057
  | 8, 2, 5 => 0x200607011ec022002c00074090400ecc0701006000001d02410030380814e003e0241003038080205800024100303808840505400012080181c0242028f2001c4048200607010040b0000400c0e0200882a80580002786080181c040102c000120801dfc0e022801600009040680607010040b0000491c10030380802118000241003010046e0507c001c2090400c0e0200816000080181c04010c8800b00000024100301014180a7
  | 8, 2, 6 => 0x2410380181c040505400074090400c0e0228016000001d02410030380802e000491c1003038040a0b80009c12080181c024202c00012080181c05c70081600057048200607010040b000048238c030380802058000248e080181ce20102c00012087000c0e0200816000090400c0e02008164d0000480c0e02008640a0f8000278a080181c040102c000120303808035e0c816000090400d2207008141700004820077f03c3002058
  | 8, 2, 7 => 0x241003b581c020505c00012080181c05c80081600009358200602008dc0b000990241003038080205800020069103808022002c00012084b80c0e020081600009738200607010040b000048200762038040a0b80002410880180802050640001238019040e020081600027048200e02008340b00004a601003bf8080205800020060792808022002c00012080181c04015c016000000482006011b81416e000400c0e0200c1440058
  | 8, 2, 8 => 0x5e080181c040107b80012760400c0e020282a000090400efe07009080b0003e0242a03038080205800020060701004412402c00012081c00c0e02008160002f048400607010040b00000024105a038080205700024100303808020525c0001208018c00e0200816000090400cd40700814170000491c10800380802058000e812084400c0e0200c00000090400c0e8301015c00000480c0e010c81416e0004822ca03038040a0b8
  | 8, 2, 9 => 0x24060732808021902c000120801808c6011b816000090400c0e010283c170000400ec4070100440058000241007010041ae302c001e4090400c0e0200816000090400f7207010040b000048200602008dc0a36800024117f03808020d02c000000801808023710015c0009040e0065e010040b000049ac0607010043205800024100332808023702c0008e080181c040110016001c9048200607010040b00004820060701014220a8
  | 8, 2, 10 => 0x9c120801808020506400000090400c0e7400815c00c1048200607860080b0000482070030380802368000e812080181c024202c0001203038080219028da000090400c0e020081799000000248e03038080211700020066a03808022002c00124090400c04011b816000090472c0607010040b0000000c0e02008644005700022ca0303808022002c00012080181c040102846000090400c0e0200f280b000049d810030380802058
  | 8, 2, 11 => 0x24100303808ea5002c00012a60400c0e0200816000080181c0401100141f000608241003010046e05800024c83f0181c040102c00012440400c0e0200816000090400c04011b8340b000048200607010040bce8000e84e090400c0e0200c0005e090400c580200816000920480c0e02008640b000048200607010040ae88000e8120803808020d02c0001208019f40e0200816000090181c0463008640b0000482007cd0380802058
  | 8, 2, 12 => 0x24d6080181c020505c00010030380aea0110016000c10480c0e02008640b00004820c803010046e058000240607010041a1902c00012080181e18750081600000040480607010040ae000016c74090400c040170042812080181c040505400012081f80c0e02008160014c048200e02008340b00004823a0030380802058000241007016c4020d02c0005e090400c0e0228016000090400f9e07010040b000048200602008dc0a0b8
  | 8, 2, 13 => 0x74812080181c040102c002fc090400c0e010282e000000400c0e011001416e00178241058038080205800024100303808f60505400012081c00c0e024681600009047440607010040b000049900607010043205800024100303994020505c00000090400c0e5021015c00090400c0e0200e200b000048200607010800a0a8000e8120801dfc0e0200c00012080181c040102d76000090181c04010c81417000048200607010640a0a8
  | 8, 2, 14 => 0x241003ea01c040102c00124090400c0e010282e00027048680607010040b00004820060701004400580000094090400c0e0102b800d6080181c040110016000090400c0e0200d500b000049ac066a038080205800027a6080181c040102c00074090400c040102832000090400c0e01216dc0b0000482006070100432058000bc12080181c680102c00000090401c045006815c000801a440e02008141f000048200607008146c0b8
  | 8, 2, 15 => 0x182090400c0e010282e000090400c0ee4010040b000048200607008340a0b80002006070100440051b40005e090401c040106816000090400c0e02eb0040b000048200e023a8041a0580002410034881c0405054003aa090400c0e0200816000080181cca02008800b00004a6006070100432058002a412080181c040102c00012082900cd407010160002f048200607009080b00004820c8030398c02058
  | 9, 0, 0 => 0x48200607010041a05849024100303808020580482006070118c02058048200607010040a36800020060701004400570482006073280802058049ac10030380802058000241003038040a0b7048200607010040a0f804820066a0380802058000240607010043205704822ca0303808020580482007620380802058000241003010046e0570491c100303808020580482006910380802058
  | 9, 0, 1 => 0x241007010041a05700024100303804840571782410030380802058048200607011d40205800024100303808a00571d0241003038080205804820077f03808020581382410030380802058048211003038080205800024100303808020570482007660380802058000241003038080a0a704a601003038080205804820c8030380802058048200607010040a0b86082410030380802058
  | 9, 0, 2 => 0x48200607011ec02058048200607010044005804820060701004320588502410030380802058048200607010040a118049d8100303808020580482070030380802058048200607015b402058000e812080181c0401704820060701004840580495410030380802058000241003010040a0c73e0241003038080205804820340303808020580482006078600802058
  | 10, 0, 0 => 0x2410030380802057
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 49
  | 6 => 58
  | 7 => 67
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
  | 0, 0 => 0xe038070007e03f80ff01c7f81cfff0f81fff01830e1fc3c13e1e131ffffffffffffc000000000000003f0e01c001f80fffc0000000000003c1f80ff8000000fffe07ffe0f00000003f1e7cf1e3c3c6de1e6f20001c0ee301cf366cccd6e6656afffffffc00000000000000000000
  | 0, 1 => 0xfffe0000000000000000000000000f001fc01fff0003fff800007c3fc3e07f007ffffff0001f8001f0f80e01c001f800000000000000000000000fc79f0000000000000000000703b8c073000000000000000fffe000000003ffffffff8000003f007ffc00000fffc00001ffffc0
  | 0, 2 => 0xfc3e07f007ffc000fffe07ffe0f0000703b8c073fdfbf3f7f9995abfc00000000003fff000007879b00000000000000fdfbf3f7e000000fc01fff000000000fffff80000fffff800000000fffc00000000000fc01fff000000000000000000003f007ffc00000fffc00000000000
  | 0, 3 => 0xfc00000fffffffff0000000000ff80e01c001f80f003c0061e006320001c0ee301cf060c0c1260612880ff80000e183f1e03c393e1e6cd03fffff000000000ffffffffff03f00000000000fffc0000000000003fe000fffffc000fffff80000fc0007ffffffffffffffffe000000
  | 0, 4 => 0xfffffff000003fffffffffffff03ff001fffe000fffffff800007fc0001fff03860fc78f0f1b07864340007e3b8c0730003fc001fff83ce038070007e03f80000007f81c000f07e03fe000fffc0007e0007c30000000fc79f03870f0e487864340007ffffffff000000001ffffff
  | 0, 5 => 0xfffffffffffffffffffff800000380e01c001f80fe03ffff1ffff3f03fe000fffffffff000007ffff0380e01c001f80fe03fc070000000fc3ff80ff8003fff0001ffffe0f000ffe0001fff00000007ffff803fffffff03860fffffffffffffffffff800000000000000001ffffff
  | 0, 6 => 0x1fc7f8fff81fc07f00fe3807e3000f07e03fe0000000000000000000000000000003366cccd6e6014ac0000003f1e7cf1e3c3c6c000000fc3ffff007ffffff0001ffffff0ff0001fc00000fffc000000007c0fc00000000003fff00000000000380e01c001f80ffe3ffc7dfe073f
  | 0, 7 => 0x1f80000003c78000007fffb000000003f1e7cc183030498184a2fffffff03860c3060c0c48604427ffffffc0e183000000000000000fffe000000000000fffe00000000000000000000fffffffffffffff1fc7f8fff81fc06600cc28064203ffffffffffff0003fff81fff83c
  | 0, 8 => 0xffffffffffffffff000007ffff00000703b8c073cd98000019995800001f8fff81ff366cccd6e67f7aff0e01c001f80fffffc071fe073f0001c0ee301cc000000000000003ffffffc0e1830e1c3c3921e190dfc01fff000000000000007ffe003fff800000000ffffffffe00003f
  | 0, 9 => 0xfffe3f11cfe300813332901820500000003f1e7cf1e3c3c6dffffff0000000fc79f3fffffffff879bc80007e3bfe073cd9b3335bfffdbfe038070fc7ff00000000000000000000003f1e7cffffffffffffffffffffff0000003870f0e48786403fff81fffffff0e1fffffe00013f
  | 0, 10 => 0x1c0ee301cfffffffffffffffc000703bfde7f000000000000000fc01fffe301cffffcccd6fffffac000703800000fdf800001f9f7c0e038070007e03300cc01466014ac0007e3b8c073cd9b3335bfffdab03fe000fc79f0000fffff80000cbfff8fc473f8c3264ccca4666a54
  | 0, 11 => 0x1fc7f8fff81fc07f00fe3800000380e01c001f800003fc001fe003c0000000000003c78000007879b00000703b8c073cd9b3335a000000e038070007e03ffffffffffffffc0007e00000000003fc001fff83c0001c0eff01cc0000000000000000f07e03fe0000003fff80000000
  | 0, 12 => 0xffffffffffffffff0000000000000f1fe03fe07f0003fff8ffff83cfffffffffffffc78f0f1b7879bc80f07e03ffe7cf1e3fffedfffefe0000000fc0000000f0f0078780c00ff8003ffffff1e3fffffe1e6ff0000000fc79f0000f0f1b00000cbf0f81fc01fffffffffffe0007ff
  | 0, 13 => 0xfffffff007e00000000000000003fff81fffffffffffffffe0007ff03c1f8eff81cc0000000000000007f1fe3ffe07f000000000000000ffc1fffff8003ffffffe07fffff00007e0000000000000001fff800e038070007e00000000000000003f0e01c001f80ffffff37bfe073f
  | 0, 14 => 0xfffe000000003ffffffe00000003f007ffff1e7cffffc3c6dfffff20000000000003c78000007879b000000003f1e7c0003c3c01e1e03003c0000000000000fffe07f800f00007fffffffffffffffffffffff0000000fc79f3c78000007879b03fff81ffffffffffc03ffe0007c3
  | 0, 15 => 0x3c78f0f1b7879b00000703b8c073fffffffff9995ab0000000fc0000000fff007ff80f3fff8003f1e7cfffffffffe1e6f20000000000003c78f0f1b0000000000703b8c073fdfb3335bf9f7eb03c1f80ff8000000f0f007ffe0c380e01c001f80fffffc071ffffff
  | 1, 0 => 0x1c00ff0000000fcfc07e7c0e3f007ffc00000fe0000001ffff00ffffffffffffc000000007ffe0007f1fe3ffe07f001c0038201f8c00001c0eff01cf366fcfd6fe7d6eff007ffc000000000000000000000001f8ee301cff7ecccd6fffffac0f07e03fe000000000001fff800
  | 1, 1 => 0x3fff0001f8001f0fffffffc0e1830e003c0101e010d0001c0ee301cc000cccc066640a00000003f1e7cf003c0061e006320001c0ee301cf300cc01466014affff81c001f803264ccca46602141fc7f8fff81fc07f00000007e3000f07e3bfe073cd9bfffdbfffdbf
  | 1, 2 => 0xfc00070000003fff000007f81c03fff8fc403f8c32640c0a4060a44fffe3f11cfe3000033320199a0500000000000000003fc001fe003c0001ffffffffc000ffffffffffffffffe03fe000ffffffffffff83c03c0000000000000fffe000000000000003f1e7cffffc3c6dfffff2
  | 1, 3 => 0x1ffffffffc000000007ffff03f0e01fc01f80fffc000700007c30001f80e30000000ffcc07ffe0f00000003f1e7cf1e3fffffe1e6ff0000000000003300ff0147f814fc000703b8c07300033335a00002b0001f8ee301cf366ffcd6ffff6fff0e7ffc01f80fffffc071ffffff
  | 1, 4 => 0xfc01fff000003fff000006665603f007fffffffffffc00001ffffff0001fff000000000000007ffff000000003f1e7cf1e3fffedfffefee038070007e03ff8ff01c7ff9ffc000703b8c073ffff3337f9997ebe039c7eff7ffc000000000000003f0fffffffffffffc0007e01ffc3
  | 1, 5 => 0x3c1f80000000000fffe07ffe0f00ff80000e18300003c39200000d0001c0ee301cf366ffff6ffff6fc0007e038c000000333301fff82803c1f80fff9f00000000000000000007ffc00000000000001ffffc0fffe000ffffffffffffff80000fc0ff8000000000003ffffe000000
  | 1, 6 => 0x1c0ee301cff7efcfdffe7dfec0f00003f00000003fff81ffe03c0001f80000000000000007ffe0000f1fe3ffe07f000003f8e01f8c00001f8e000003f7e000007ffff03f0e01c001f80ffffffc7dfe073ffffe0711cfe30c99333290000953f007ffc00000fffc00001fe0700
  | 1, 7 => 0x70007e00000ff0007f81cff80e01c001f80fffbfff7ffe073f00000000000003870f0e487864340f0000000000fdfbffffe0000000001c0ee301cffffcccd6fffffaff007ffc00000fffc00001e1e6c0e001ff0000003ff8000007ffff03f0fffffffffffffc0007fffffff
  | 1, 8 => 0x3fff80fffffc000ffffffffe0fc0f00003fe0000003fff8000003c03c1f8eff81cc06600fe2807e203f00703800000fffc00001f9f7c0e038070007e03ffffffffff81cfffff8fc473f8c3060c0c24606250ffffc0ee301cfffffffffe6656affff800000000f1e3fffec000000
  | 1, 9 => 0x1c0ee301cf366fffffe6656fff0e01c001f80fe03fc071fe073f03c1f80ff8000000cccc07ffe0a0000000000000000000001ffffff0000000fc79f0000000007879bc8000703b8c073cd980005a000583fc01fff000003fff000007ffe0000000003f1e7cffffc3c7fe1e7f3
  | 1, 10 => 0xfffffff03860c3870000007864000007e03f1e7cf1e3c3c6dfffef2fffe000000003fffcccd68000003f0f81fc01ffffffc0007ffffffffc00000fc79f3ffff0f1b7879bc80fffffffffff0003ffffe1e193f1fc7f8fff81fc00000fe0007e0000ff8003fffff0003fff8000003c
  | 1, 11 => 0xfc3e070007e03fffff01fff81cffffffffffffff0003fff80000000fc01fff03860ffff000007ffff37ffffffc0e18300003c3801e180cfc3ffff000003fff0001ffffff0380e01c001f80fe03fc071fe073ffffe3f11cfe3008103020199a953fff8fc473f8c000000000000000
  | 1, 12 => 0xfffffff000003fff000007ffff000f07e03fe0000000000000000000001c0ee301cc000000000000003f0f81fff1fffffffc3c7fe1e7f300000000079f3c780001b0001b08000003800073cd9b3335a000583fc01fff000003ffffffffffffffc000000000000fffc00001ffffc0
  | 1, 13 => 0xfc01fff000003366000007fff603f0e01c001f80000000000000000e038070007e03f87ff0fcff87cfff007ffc00000fffc0007fffffc3e038070007e03fffff01fff81ffc0007e3b8c073cd9b3335b9995abfc3e07f007fffffffffffffffffffff8003f1e7c000000000000000
  | 1, 14 => 0xe038070007e03f99ff33d7f9bdfc7f1fe3ffe07f001c03f8e00180003fe000fffffc000fffffffffffff007ffc00000fffc00001fffffffc00070000003fff000007ff9f03fff800000000fffffffffe1e6c0e000070000003ff8000007ff9f000007e03f00000003ffc01fff83c
  | 1, 15 => 0xfffe000000003fffff01c0000003f0f81c001f80fffc0007e000703fc3e07f00060c3870000480004040f07e03fe0000003fff81e1e030fc00000000003ffffcfdf80000000007ffffffff000000001fff83c03c1f8efff9fc00000000000000380e01c001f80f1e000001e1e6c0
  | 2, 0 => 0xfffe3f11cfe30c8033008198085000f800001fff00000007e000003ffffffffffffc000000007fffffc0007ffffffff000000000000000fffff80ff8000000000000000003ff07ffffe0000003fff81fff83cfc3ffff00060ffff00004fffff047f1fe3ffe07f01e003c0c01e0c0
  | 2, 1 => 0xfc79f3c7ff0ffbf87fbcbfffffffffffffffc0007e0007c3fc3e07f007ffc000000000000000000703bfde7ffdfbf3f7ff9f7fbe038000000003ff8fff1f0000003fff81c001f80ffffffffffe073ffc38000000003fffff01c00000000000003f1e7cf3e7cfcede7eef6
  | 2, 2 => 0xffc1fffff8000000000000000003fff800000000ffffc3c6c00000003c1f80ff8003ffffffffffffffc0000000000000003fff81fff83c03c1f80ff8000000ffffffffe0fc0000003f1e7c0003c3c6c000032fffe000000003ffffffff8001f0c0f07e03fe0000003fc001fff83c
  | 2, 3 => 0xfffff80ff8003ffffffff80000000007e3bfc073cd9bf3f5bfffdbb03c1f80ff8000000fffe07fffffffff800000000cd9bfffda0000000001f8ee301cc000000007ffe000000703b8c073f1e3c3c6c000000e038070007e00000000007f81cfc0000003f1e7cf1e00006c0006c2
  | 2, 4 => 0xe038070007e03c78f0f1b0000003fff81c001f800000000000000000001fffffffffc78f0f1b7fffffc0000003f1e7c000000001e1e6f203c0000fff9f0000ffffb00000fbfff800000000fe03ffff00000000000000fc79f3c78f0f1b7879bc8000703b8c073cf9f3f3db9f9daf
  | 2, 5 => 0xffffffc78f0f1b7879bfff007e0000000fffc00001fffec0fffe070fc7ff0000000000000000000703bfc0730003c3c01e1e030fc01fff000003c78000007fffb0380e01c001f80fe03fc071fffffffffe3f11cfe30c99333290000003f00000000000ffffc3c6c000000
  | 2, 6 => 0xfffff80ff8000000fffe07ffe0f00f07e03fe0000003fff81fff80003c1f80ff8000000fffe066640a3ff07ffffe000fffc00001ffffc0e038070007e03f800001c0001c0c0ff8003ffffffffffffffffffff0001c0ee301cf366cccd6e6656aff0f81fc01ffffffc000000007c0
  | 2, 7 => 0x7f007ffc000000000001f0c0ff8003fffffffffffffe0007ff0001fff03860c000000000786434000000000000f1e3c3c6de1e6f2fffffff000003ffffffff8000000000703b8c073cd9b3335bffffffe038070007e03f80fffffff81cffffffffc0e1830e1c3c392000000
  | 2, 8 => 0xe038070007e00000ff01c00000ff80e01c001f80ffe3ffc7dffe7fffc38070007e03fffff01c7ff9ffc0f07e03fe000f1e3fff81fffefc03c1c00e30000000fffe07fe40f00fffffffffff0003fffffffffff0000000000000000fffff80000fc000703b8c073cdff33fdf99fdeb
  | 2, 9 => 0x1f8ee301cc0000000000000000f07e03fe0000003fff81fe003c0001c0ee301cc0000000066656affff81fc01fffffffffffe0007c3fc3e000000003fff0001f80000000ff8003fffff0003ffffe000000fc3e07f007ffffff0001f800000380e01c001f80000000000000000
  | 2, 10 => 0xfc3e071007e33f99ff01d7f81dffffffffffffff00000000000000003c1ffffffffc000fffe07fffffc0007e03fe000000000001fff83c0001c0ee301cfc78000007879b000f07e3ffe07f0003fff81fff8fc0001ffffffffffff0001fffffffffff800000000000000000000000
  | 2, 11 => 0x1f8e000003366000007fff603ffffffffffff0003ffffe00003f03fe000fffffc000000000000000000703bfc073cd9bfff5bfff5bffffe000000003ffffffffffffffc000000000000ffffffffe0000000000000fffffc0000000000000fffff8fc473f8c326400000666a40
  | 2, 12 => 0xfc01fff000003c78000007879b0380e71fb8dff3ff9bff37bff97bfe3f9ff0fffe03f80ffffc7fffcfff007ffff1e7cfffc00001ffffc00001c0eff79ff366cccd6e6656affffffffffffffe03fc071fe073fffffc0ee301cc0000000000000000fff03bfffffcd9bfffff9995bf
  | 2, 13 => 0x1f8fff81fc00000000007e3000000000000003264ccca4666a54fffffffffffff366cccd6e6656afff07fffffe7cfffffffedfffffee038070fc7ff3f80ff01c7f81cffffff03bfde7fffffffffff9f7fbfffffffffffffc78f0f1b00000038fe7fc3ffffcffe3ffffdffffff
  | 2, 14 => 0xfffe0000000003870f0e48000003fff8003f1e7cf1e3c3c6de1e6f20001fffffffff366cccd6ffffffc701803c0007f01fc0000e0000c003c1f80ff8003c78ffffb7ffe0f38ff81c3ffffffe03ffffffe073f00003f11cfe3000000000199a953f0f81fc01ffffffffc07ffe07ff
  | 2, 15 => 0xe038070fc7ff3ff8fff1f7ff9ffffff8003f1e7cffffffffe000000ffc1fffff81cffffffff6ffffffc0007e0000000000000000000000ffffffffffffffffcccd6fffffaffffffffffffffdfbf3f7ff9f7fbfc01ffffc79f3c78f0f1b7879bcbffffe0000000ffffffffffff800
  | 3, 0 => 0xfc01f80000003fff000007ffe003ff07ffc00000fffffff81ffffc003c1f8efff9fff7efffffffffffff007ffff1e7c00000000000000003c1f80ff8000000cccc066640a38fe01c001f80fe03ffff1fe073f03c6000ff81fc00000fe3800000000000000000001fc03f8e01f8c0
  | 3, 1 => 0xe039ff0007e03f80ff01c7fffcffffffffffffffff9bff37bff97bffffe070007e03f80ff01c7f81cfff007fff8c073000000000000000fffff80fff9f3ffffffffffffbfbf007ffc00000fe0000001fe0700ffffff0fffe03ffffffffffffcfff007ffc000000e1c000001e1900
  | 3, 2 => 0xfffffffe301cffffffffffffffac7f1fe3c0e003001c00382001800fc01c0ee301cffffcccd6e6656afffffffffffffffffffffffe073fffffffffffffffffffffffffe0f0000000000000000000000000000e039c7eff7fffffefffdffffdffc0f07e03ffe7c0003fff81fff83c
  | 3, 3 => 0xfffffffffffffc78000007879b038fe000000000fe03ffff000000003c1c0ee301cf366ffff6e6656aff0e7ffff1ffcffffffc7dfffffffc00000000003fffcccd680000000f07e03fe0000003c3c01e1e030fffe000000003f80ff01c0000003ffffffff1e7cffffffffffffff2
  | 3, 4 => 0x3c0000000003c78ffffb0000003f0f81c401f8c326400024000240e038070fc7e03f80fff1c7ff9cffffffe3bfe073ffffffffffffdbffffe000000003c78f0f1b0000003ffff1fb8dff3fffffffffff97bffffffffffffff366ffff6ffff6fc0f070038c0000003fff81999028
  | 3, 5 => 0x3fe0001cfe30000333290000053f00703800000fffc00001999580e001ff0000003f80000007fffc03f0e7fff8dff3ffffff37bfffffffffe000fc0003fffffffff8780c3fffffffffffffffffffff9995abfffffffffffffffff0f1b7ffffcbffffffffffffffe3ffc7dffe7ff
  | 3, 6 => 0x3c1f800380000000f0e00786033ffe7ffffff80ffffffff1ffffffe3f9ff0fffe000000000000000000f00003f00000003fff81e1e030fffffffffffffc78ffffb7fffbfbffffffffe000ffffffffffffffcfc3fc7fe37ffffffcccdfe665fac0f07e03ffe7cf1e3c3c6de1e6f2
  | 3, 7 => 0xfc01fff000003366000006665603ff07e03fe000fffffff81fff83cfffe3f10086000810302001820138fe7fc3fff80fe03fc071fe073ffc01fff000003ffff0f1b7ffff03f00000000000000000000000000e039ffffffffff80ff01c7ffffffffffffffffff0003c3c01e1e030
  | 3, 8 => 0xffffc0ee301cf366cccd6e6656affffffffffffffe03ffff1ffff3fffc0000000003ffffffe00000003fffffffffffffffffffffffffc0fc01fffff79ffffffcfdffffffeff007ffff0000ffffc3c01fffff003c1f80ff8000000ff0007f800f3fffffffffffffffffc071ffffff
  | 3, 9 => 0xfc39fff007e03f80ff01c7f81cfff0e7ffc01f8000000000000000003c1f80000000000fffe07ffe0000f000000000000000000000000003c0000fc79f3c78ffffb7879bcbfff800000000cd9b3335a000000fffe070fc7ff3fffffffffff9ffc0f07e3bfe073cd9b3335b9995ab
  | 3, 10 => 0x3f007fff8c073cd9b3335b9995abffffffffffffffffffffff879bc80007e03f00000003c3c01fff830fffffffffffffffffffe07fffff3ffffffc01f80fffffffffffffff03c0000000003366ffff680000038fe7ffbffff3ff9bffffbffffbf
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xe13897425fe47f80ff01c7f81cfc9229273f048358b3c3c13e1e131ffffffffffffea54aaa9fd551ffffce6df097f91fffffd5f1febf3f93e1fc0ff94015abfffe07ffe0f1225128ff1e7cf1e3c3c6de1e6f2244bc1ee30bcf366cccd6e6656affffffff6986ea952aaa7f5547c0
  | 0, 1 => 0xffff20892412aa54aaa9f80000024f848de48ab556affff80aabfc36c1e03f006bfea540001f8001f0f84e25d097f91a802a807154073f48944a3fc79f2850a0a1b5051bc8912f07b8c2f389122225b1105abffff20892412bffffffffaaae003f807ffd20824fffd55581ffffc0
  | 0, 2 => 0x6c1e03f006bfffff5557faaaff0db37f07bcd2fbfdfbf3f7fb9b5abfe016ab482093fff555607affb01b37c0224904afdfbf3f7ea8b000fe01fff482092a54000005551f03fffc8224904affffffffeaab800fe01fff482092a54000005551f03f807ffd20824fffd55581ffffc0
  | 0, 3 => 0xfe01208259e47fff555602aae0ff84e25d097f91f803e8071f4073f244bc1ee30bcf264c8c96e4616ad25a928d2e9a7f1e169613e1e6cd01fedf7da61b8000aaa9fd551f03f80482000000fffd55580aab80001fe000b7df6c000aaa9f80000fc00037ddb6fb556ad55581ffffff
  | 0, 4 => 0xfffffffda61bbfffffffffffff01b7800feded24a952aaa000007fc489495491c727c78f0f1b2d28436ddaff7bbe7f3dfbfff7dbfffdbfe13897425fe47f80ff01c7f81cfe4f87f03fe5000002aaa0155403c48944a3fc79f29d3a5a7b52d7bc800037ddb6fb50000000015547ff
  | 0, 5 => 0xffffffffffffffffffffffffffff84e25d097f91feaffd5f1febf3f01fe000b7df6d5abfffffaaae0ff84e25d097f91fe03fc071fe073f6c1edc86dd52aa540001fd5500f2487ff01212db56ad555fffff803b76bb5c03860d7af5f5e4afae437fffc8224904aa952aaa7e000000
  | 0, 6 => 0x1ec768bda01b807f00fe3807e3024f87f03fe5000002aaa0155403c244b81ca30b4f366cccd6e6254ad225128ff1e7cf1e3c3c6de1e6f2fe1ffff486bfffff5557ffffff0db0000fc00824a950000000007c0fe016ab482093fff555607affb03a6f25d2d7fd9ffe3ffc7dfea73f
  | 0, 7 => 0xda01fe3482093dfb555607fffb01225128ff1e7ce1c38386dc1c6f2b76bb5c03860c3060e0c48704436ddaed700e18308102821214010dffff20892412bffffffffaaae00000000000000056ad55580aab8001ec768bda01b807600ec38074303fffffffffffffffffffffffffff
  | 0, 8 => 0xfffffffffffffffffffffffffffc912f07b8c2f3cd9b3335b9995ab244bc9feb0bdf366cccd6e6757affce6df097f91fffffd5f1febf3f6cdfc1ef34beea54a8a9fc4416aeddaed700e1830e1c3c3921e190dfe01fff482093fff555607ffff03fffc8224904affffffffeaab800
  | 0, 9 => 0x93b434014d420081232290182051225128ff1e7cf1e3c3c6de1e6f248944a3fc79f3dfbf5f7b7affbc8912f77bbe7f3cd9b3335bddd5bfe9bcdf7fdfff6a50aaa1f5551ffd225128ff1e7cf7efd7dedebfef2b76bb5c0200083870f0e4878640097f8072df7db0812aaa7e00013f
  | 0, 10 => 0x244bc1ee30bcf7efdddf6eeef6adb37f2fffdeffa952a2a7f5147fbfe4bfffeb2bdffffdddf6fffffadb0072fd20824fdf951501f9f7c0e13897425fe47b00ee01c7701cfed92ff7bac2f3dfbf777dbfffdab01fe000b65968000aaa9f80000cb6ed0f8473d0c3264ccca4666a54
  | 0, 11 => 0x1ec768bda01b807f00fe3807e30384e25d097f91fe03fc071fe073fda016a3482093dfb555607affb00912f07b8c2f3cd9b3335b9995abe13897425fe47fabff57c7fafcfe4c87f01b650056affd581fff83c24cbc9eff1bce244a8a96d4516ee4f87f03fe50056affff81fff83c
  | 0, 12 => 0xfffffffffffffffffffffffffffe4f9ff03fe54a56affff8ffff83cfffffffffffffe7cfaf9ffd79fff6fd7f8ffff7cf7effffedfffefe0080480fc1001428f0f0078780c127f928fffffff1e3ebe7fe1e6ff0094000b45960000a0a1b00000c9b0780fc01affa9500007e0007c3
  | 0, 13 => 0xffffffffffffea54aaa9fd551ffdb7f80fedffffa952aaa7e0007ffb7ebfdeff9fce244aaa96d5516fc7b1da2f6806e015002a0e0140c0ffe1fffffb493ffffffe07fffff24807f012000056ad55581fff800e938df76dfed6a50aa01c5551ffffdeedf29ffd3ffffff7fbfebf3f
  | 0, 14 => 0xffff20892412bffffffffaaae003fa57ffff1e7cffffd7dedfffff248004a3482093c78505007879b01225128ff1e7cf1e3c3c6de1e6f293e1b40b794015abfffe07fae0f000037ddb6fb556ad55581ffffff48944a3fc79f3c78f0f1b7879bc9b3780fe49affa95002a7e0007c3
  | 0, 15 => 0x48944a3d861b3c78f0f1b7879b00912f07b8c2f3dfbf777dbbbbdab81a0dc0fd94015a8fff007ff80f3fffdaaff9e7efffffffffebfef24894000904123c78f0f1b2828001b12f2ffacaf7fdfb7375bf9f7eb93e1fc0ff94015abfffe07ffe0f384e25d097f91feaffd5f1febf3f
  | 1, 0 => 0xc1c80ff100152afcfc07e7c0e3f807ffd20824fffd55581ffffc0fffffffffffffffffffffffffffc590da2d28026001c003820158c024cbc9eff1bcf76efcfd6fe7d6eff807ffd20824fffd55581ffffc0fe4bfffeb2bdffffdddf6fffffae4f87f03fe50056affff81fff83c
  | 1, 1 => 0x2ddaed700e1830e103c2121e010d244bc1ee30bcf366cccd6e6656ad225128ff1e7cf143c286de146f2244bc1ee30bcf344cc896e6416af6ed0d8053d083264ccca4662a141ec768bda01b807f00fe3807e302dfaff7bfe7f3dfbffffdbfffdbf
  | 1, 2 => 0xfe01b7c002003fff555607fafc036cd0d840390c22440c0a4060a44dbb43e11cf430c9933329199a9524c86d009650056affd581feb83c0000df76dbed4000000005551ffffffff23ff54affffffffffff83c93e12009200015abfffe02aae001225128ff1e7cf7efd7dedebfef2
  | 1, 3 => 0xdf76dbed4000000005551ffdb0600fc01ab5a950000700007c39361fc0ef94015abffde07ffe0f1225128ff1e7cf1e3c3c6de1e6f2a128954259e47780ff0147f814fc912f07b8c2f389122225b1105abb76bfdeef9fcf7efffdf6ffff6fffce7ffdb7fb5fffffd5f1ffffff
  | 1, 4 => 0xfe01fff482093fff555607ffff03f807ffdb6fb5fffd55581ffffff0000df7482090000000005551f01225128ff1e7cf7efd7dedebfef2e938df76dfed7ff8ff51c7ff9ffc912f07b8c2f3cd9b3335b9995abedffdfffffffea54aaa9fd551ffdb0792fd21affa9500007e0147c3
  | 1, 5 => 0x93e1fc0ff94015abfffe07ffe0f005a80000e18300002821200000d244bc1ee30bcf7efdddf6eeef6ae4907f03ac00056af77781fff828dbf5fe3fffdf2850aaa9b5551bfa4807fdd2082456ad55581ffffc0ffff208b7df6fffffffffaaae0fc07f80024904a0002aaa7e000000
  | 1, 6 => 0x244bc1ee30bcf76edcdd6ee6d6ae4f87f03fe50056affff81fff83cda01fe3482093dfb555607fffb00031920f6806e000002a0e0140c0fe01fff482093fff555607ffff03fef6df2d7fd9ffffffdfdfebf3f49b402114f430810222090000953f807ffd20824fffd55581ffffc0
  | 1, 7 => 0x812097425be45580ff0007f81cffb7fe5f2dffdbfffbfff7ffeb73f0000000000000183050600286003fffc8224904affffffffeaab800244bc1ee30bcf7efdddf6eeef6aff807ffd20824fffd55581ffffc0fa01ff7482093ffb555607ffff01b07b7fdb7fffa9500007f5547ff
  | 1, 8 => 0x93fffc0ffdf6d5abffffffffe0fc0780002de5000002aaa0000003c16c368ada018806f00fe2807e203f807afd20824fffd55581fbffc0e13897425fe47fabff57c7fafcff6ed0f8473d0c3060c8c24646254ffffe1ef34befffffffffeeef6affffc8224904affffffffeaab800
  | 1, 9 => 0x244bc1ee30bcf366cccd6e6656affce6df097f91ff53fc071fe073f93e1fc0ff94015abfffe07ffe0f000000000000000000000000000048944a3fc79f2850a0a1b5051bc8912f07b8c2f389122225b1105abfe01fff482093fff555607ffff01225128ff1e7cf1e3c3c6de1e6f2
  | 1, 10 => 0xb76bb5c03860c3870f0e487864376a57f8ff1e7cf7efd7dedfffef2ffff20892412bffffffffaaae001b0780fc01affa9500007e0007c3fe956abfc79f3ffff5f7b7affbc807fa552df7db0002aaa7e14013f1ec768bda01b807f00fe3807e30007f8002df7db0002aaa7e00003f
  | 1, 11 => 0xed3e97c25ff6ffd4ff01fff81cffffffffffffffffffffffffffffffe01fff49a697fff555607ffff36ddaed700e1830e1c3c3921e190dfe1ffff4861bbfff5557ffffff03cce6dd097f91feaffd5f1febf3f93203e10cb4100810302011929536ed0f8473d0c204088824444254
  | 1, 12 => 0xfffffffda61bbfffffffffffff024f87f03fe50056affff81fff83c6c4bcbfeb2bdea5488896d451fadb2792fff1efff9f3c3c7fe1e7f348140230069f28500001b0001b08912c07a082f3cd9b3335a889583fe01fff482093fff555607ffff0000000000000056ad55580aab800
  | 1, 13 => 0xfe01fff482093fff555607ffff03fce6df097f91a952a807154073fe13897425fe47f83ff07c7f87cfff807ffd20824fffd55581ffffc0e13897425fe47f80ff01c7f81cfed92ff7bac2f3cd9b3335bddd5ab6c1e03f006bfffff5557faaaff0ffffdaaff9e7ea952aaa7f4146f2
  | 1, 14 => 0xe13897425fe47f89ff13c7f8bcfc5b1c8224804a001c02b8e00180001fe000b7df6c000aaa9f80000fff807ffd20824fffd55581ffffc0fe01fff482093fff555607ffff03fffdaaf6986efffffffffebfec0e800df7482093ff8555007ff9f024e87f03f650056afffd81fff83c
  | 1, 15 => 0xffff20892412bffffffffaaae001b0780f001adba9500007e000703240a01c00020c2040000480004064f87f03fe50056affff81fff83cfedf20892412bffffdfffaaae00000037ddb6fb50000000015547ffffffffffffffea54aaa9fd551fffa4e37ddb7fb5f9e3e9471f5e7ff
  | 2, 0 => 0xdbb43e11cf430c903320919909500078000012db00000007e000003ffffffffffffea54aaa9fd551ffc00037ddb6fb50000000015547fffffffc8ffd52aa54aaa9fd5500f3ff87ffffed24fffffff81fffffcfe0bfff48229ffff55564fffff047b1da2f6806e01f003e0e01e0c0
  | 2, 1 => 0x48944a3fc79f3c7bf0f7b787fbcbffffffffffffa952aaa7f5547ff6c1e03f006bfea540001f8001f0db37f2fffdefffdfbf3f7ff9f7fbe9bc000904123ff8fff1f2aa8003fffedf2dffdbffffffffffebf3fff39208004003fffff57c2aae001225128ff1e7cf3e7c7cede3eef2
  | 2, 2 => 0xffe1fffffb492a54aaa805551ff3fffc8224904affffffffeaab80093e1fc0ff94015abfffe07ffe0f000000000000056ad55580aab80093e1fc0ff94015abfffe07ffe0f1225128ff1e7ca1428286d4146f2ffff20892412bffffffffaaae0024f87f03fe50056affff81fff83c
  | 2, 3 => 0xfffffc8ffd52bfffffffffffe0f2db2ff7bfc6f3dfbff7fdbfffdbb93e1fc0ff94015abfffe07ffe0f3fffc8224904affffffffeaab800b64bfdeeb0bcf7efdddf6ffff6adb37f07bcd2fbf9f3e3e7fb1a5abe13897425fe46a00aa01c5501cfd225128ff1e7ca1428286d4146f2
  | 2, 4 => 0xe9bc974b5ff67e78faf1f7d29cfffffedf2dffdba952aaa7f54073f4894df7fdfff7c78f0f1b7d79ffc000128db0e340000000014146f201f4000b7dd60000aaa9b00000fbfffc8224904affffffffeaab800da956a3fc79f3dfbf5f7b7affbc8912f07b8c2f3cf9f373db9b9dab
  | 2, 5 => 0x48944a3fdfff7c78f0f1b7879bfff807fad20824fffd55581fffec0ffffffffffffea54aaa9fd551ffc932f27bfc6f3d9b3e3e5bf1e5bbfe01fff482093fff555607ffff0384e25d097f91fe03fc071fe073fdbb43e11cf430c9933329199a953fa5482241048ffffd7decaab800
  | 2, 6 => 0xfffffc8ffd52bfffffffffffe0f24f87f03fe50056affff81fff83c93e1fc0ff94015abfffe07ffe0f3ff87ffffed24fffffff81fffffce13897425fe46a00aa01c5501cfc07f8002df7db56afffffeaab83fb64be1ee30bcf7efdddf6eeef6adb0780fc01affa9500007e0007c3
  | 2, 7 => 0x37002ad4000000000001f0c07f8002df7db0002aaa7e00003f000095401860400000000050043400000000000050a141400a0a000fffffffda61bbfffffffffffff00912f07b8c2f3cd9b3335b9995abe13897425fe47f80ff01c7f81cfeddaed700e1830e1c3c3921e190d
  | 2, 8 => 0xe13897425fe46a00aa01c5501cff84e25d097f91fea3fd471fea73fff39fff6dfed7fffff57c7ffffff6f87f8ffed24f7effff81fffefc93e1f40f794015abfffe07fee0f007fb7dffffff0002aaa7f5547ff0000000000000000000000000000912f07b8c2f3cdbf337db99bdab
  | 2, 9 => 0xb64bfdeeb0bce24488896d5516ae4f87f03fe50056affff81fff83c244bc1ee30bce24488896c4416affffc8fe49affffffffffeaabfc36c1e00800412aa540001f800000007f8002df7db0002aaa7e00003f6c1e03f006bfea540001f8001f0fa6f25d2d7fd9a942aa87d54073f
  | 2, 10 => 0xe93c97525fe77f90ff01d7f81dfffffffffffffffffffffffffffff93e1ff7ffbed55abfffe07fffffc0003701b650000000000155403c6c4bcbfeb2bdfe7cd8d96fc79fae4f87f0ffe52456affff81fff8fc0000df76dbed4000000005551ffffffc8224904affffffffeaab800
  | 2, 11 => 0xb601fde4800837ef555607fff603ffffffffffffa952aaa7f5547ff01fe000b7df6c000aaa9f80000fe97af77bfe7f3dfbbfff5bfff5bfffff20892412bffffffffaaae00000000000000056ad55580aab8000000000259e440000000000000ff6ed0f8473d0c3264ccca4666a54
  | 2, 12 => 0xfe01fff482093e7c505007d79f0395ef5fb9fff3ff9bff37bff97bff3f9ff4fffe47fabffffc7fffcfffa57ffff1e7cffffd7dedfffff26cdfcbfff7bffb76ecedff675fefffffffffffffff53fea7fff47ffffffe1ef34beea54aaa9fc4416ac97ff07bdf7fbcd9bbbb7f9995bf
  | 2, 13 => 0x483480090000000000050300000000000000122444480222800fffffffffffffb76eeedff775fffffd7ffffff7cfffffffedfffffee9bcdf7fdfff7fd0ffa1f7fd1fffffffafffdeffffffffffffbfffbfffffffffffffe7cfaf9ffd79fffeff7fdfffffdffefffffdffffff
  | 2, 14 => 0xb76b2080200083870f0e48286003fffdaaff9e7ef9f3ebe7fe1e6f2244bdffefbfdf366cccd6f775ffc301802c0006e01500000e0000c0dbf5fc0ffd523dfbffffb7ffe0f387fa5d2dffdbfe03fea7ffe073f00001e10cb410000000001110953b4fa5fc97fffff53fc07ffe07ff
  | 2, 15 => 0xe9bcdf7fdfff7ff8fff1f7ff9ffffffdaaff9e7efffffffffebfef2ffebfffffbfdffffffff6ffffffe4807f0120000000000001554000fffffffffffffffffffffffffffffffffffffffffdfbfbf7ffdf7fffe95ffffc79f3e7cf0f1b7d79fcbfffff236904affffffffffff800
  | 3, 0 => 0xfe01fc8480003fff555607ffe003ff87fff68824fffffff81ffffc0fffffffffffffffffffffffffffffa57ffff1e7ca9528286d5547f293e1fc0ff9401122eeec077740f3cfe6dd2dff91feafffff1febf3f00c600092012800000a83800000000000000000000ac0158000b800
  | 3, 1 => 0xf339ff46dfe47fabff57c7fffcffffffffffffffffdbffb7fffd7ffffffb7cb7ff6ffd4ffa9fff81cfff92ffffacaf7a9522225b5547ebfffffebfffdfbffffffffffffbfbf807ffd20824ff5154001ff47c0ffffffcffff6fffffffffffffcfed806d70000000e1c141801e1900
  | 3, 2 => 0xffffffffb6bfffffffffffffffac590c82008002001c00382001800fe4be1ee30bcffffdddf6eeef6afffffffffffffffffffffffffffffffffffffffffffffffffffffffe48048000000056ad55580aab800edffdffffffffffefffdffffdfff6fd7f8ffff7cf7effffedfffefe
  | 3, 3 => 0xfffffffffffffe7cfaf9ffd79fffcfe480249000feafffff0aab800b7ebe1ef30bcf7efffff6eeef6affef7ffff7ffdffffffdfdfffffffe4b20882010bfffdddf6aaae0024f87f03fe50050a3ebe01f5e03cffff20892412bfd4ffa9faa80003ffffffff9e7effffffffffffff2
  | 3, 4 => 0xdbf5200924123dfbffffb2aae00120500840180c204000024000240e1b8df4fdfe47fa8fff1c7ff9cfffffff7bff7fbffffffffffffdbfffff20892412be7cfaf9fa828003ffffdfbdfffbfffffffffffbfbffffffffffffffffffffffffffffe4f87803cc00056affff81bbb828
  | 3, 5 => 0x1b400014d420000222090000053f80787900020fffd55581bbbd80f201ff4482003fab555607fffc03fdeffffbfff7ffffff7fbffffffffff688fe512bfffffffffafe0c3ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff3ffe7fffe7ff
  | 3, 6 => 0x9361b400384001830f0e00786033ffe7ffffffb5ffffffff1fffffff3f9ff4fffe46a00aaa9c5551cfe4f85a03f840056affff81ebf830fffffffffffffffffffffffffffffffffffffd6effffffffffffffc6c5fc3fe36bffb76cccdfe665faf6fd7f8ffff7cf1e3ebe6df5e6fe
  | 3, 7 => 0xfe01fff482093b76444407775f03ff87f23fe500fffffff81fff83c9320340008400081030200182013cfe7fd3fff91fe03fea71ff473ffe95fffd861b3ffff5f7b7ffff03f80482000000a95000000000000e138df76dfed7f80ff01c7fd1ffffffffffffffff9f3ebe7ff5e7ff
  | 3, 8 => 0xffffe1ef34befb76eeedfe6656affffffffffffffffffffffffffffffe1208920003ffffffe02aae003ffffffffffffffffffffffffffffedffffff7bffffffdffffffffeffa07ffff0c24ffffd7d81fffff093e1fc0ff9401580ffa807fd00f3fffffffffffffffffffffffffff
  | 3, 9 => 0xff39fff6dfed7fd4ff01c7fd1ffffce7ffdb7fb5a952a80715547ff93e1fc0da00015abfffe07ffe0024f84802480000002aaa00000000dbf56a3fe79f3dfbffffb7affbcbfffc8224904aeddbbbb7e889000fffffffffffffffffffffffffffedfaff7bfe7f3cd9bbbb5bddd5bf
  | 3, 10 => 0x3f92ffffacaf7eddb3335bddd7ebfffffffffffffffffffffffffffe4a07f03f040056afd7d81fff830fffffffffffffffffffffffffffffffffffffffffffffffffffffffb7eb20892010b7efffff6aaae003dfefffbffff3ffbfffffbffffbf
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 110 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 110 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 471 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 471 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 471 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 471 then wireAt i else 0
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
  | 6 => 11
  | 7 => 377
  | 8 => 396
  | 9 => 13
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0xe7e853bcd08418ce9bbe1476974be66f8e6499af74e875197376e2774d2e24f9289635661d633a601c947246
  | 7, 0 => 0x2dc2dfc42d3c4e342ba14e5f2b6264c42b2ee6b12aeab0122a9d141728f77bf628727a44283e128927b71d7426cf67d326bde4b6265d765726256a5225b8ea7e25b09a142592bbe8249f76b323d66c0123a126b0231151c2220049b521aab8b821811b9d20d7c6692014f6c61f88a60e1de9b2d51dd37b561dcbd4a91ceb37d71c9b82401bf5e104193520121931313f190c087618780cfb18734bb316d9da4614a7a459146ac20b12373fbc1224450011ed677b0c7697f70c51f0e90b20270b0ae507220ac65b250a6e173a0a4627ff09380fd4076ca8b5074862a906702c4b0508f76c04c274a204bc7839039d8bc802dd72760285c8da00fc454700e34541
  | 7, 1 => 0x5fe8db155fd8f5d75fd6473d5f57bf115dd98a345d8b50955d2738d75c8581a55c4423e25c19f3645c09abb45b5bdba75aa9b199596e5c37577cac465767d8d7566cd1dc55e5f96d52d7e4e851fa356a51b27c0b508cb8124f794c924f3dc68f4ddd2f934ad8304c4acb698b48eba98648d1af4748a074f0487a7262451e025844e89d0943c02be1420439e5411cef8640b9507d4062af313e2400eb3e06d4c33da1925e3c799cf33c1d7d8b3c1464d73abf5c353a5a8dcf35d2ac59347febe2342ef2dd335a973e330fd5ca32b0d2f13293c93d3269850132607e9c30e893b330cc821c2fab20bf2fa1bc442f996bda2f2ce4cc2e51cea52e44bd4a2df7d7e6
  | 7, 2 => 0x8395fa1282c7909582bdd06b82af60f1817ed1338141899c81104681800163fe7ff077797f9eb9e17f7740317f34ac6f7f16c98d7e36f1407e0913087d58310d7c35fc257b694c667b35cfc17a7d51517a4dbe1a7a08e9ba79f6d0847929a614788830f177b14e7277808246761fd77c75ae762f7567283f754a76b3744b2fc6740f87177340ec507318b35072fb49e772311bb171b922286fea429c6def1a866d3864836d33b51a6c15e9156bdbbe3f6a77f32169cebe9e69745b966889e073679e9220679d2e7c6770f1946602c52a65a07173655ad61764e4a61b647e4f7463e67dd563e0daa362e1516562ccf2c462c373396213a72060946d5560641f3f
  | 7, 3 => 0xae532b4aae42d19aac52b293abd1ae2faafa63baaac1d3c5a964a337a9430d46a728727da5b70c88a5b5c75aa4cde5cda4c3c76aa46037bda2d128c4a28f9fb3a1cdfa4aa144e972a13bc272a11191f4a00a0aa49ee8402f9e57715f9d693aad9c6c5b109c542b6c9a9a9c9d9a5a1d339a1f044198d5e95c988348d2973c9ebe96d95f65969f2afe96908a209631d63d95b92b5695981966956f33f79537d78c93a3450792581d0290faa97290efb9609066cae3901edd428ff1716e8f212ce38eef412e8da15e9c8d6196138c5bedf68b2c5d868b240d1c8afb01f28a6c67b389a8159287e6404786a6bff6868e905285325e86841b593183e6ada883bdb7d7
  | 7, 4 => 0xdd89ed06dc9f5b07db8828b0db80ec10db126aabda208f12d9c529f5d92f797bd8c02ba6d74fbb92d72631afd6377cd4d53a5323d4f9c91cd4e71ac7d4a27a0dd3e96be5d3bef083d27c23e5d008803ecfd87c68cf1008b0ce2a00c4ce21b05acd679067ccf611f9cc76e58bca0578e5c9c41893c994b0ecc9544dabc639282cc57678aac4a68e92c45af3f8c3418c63c1ef4465c16ce0f6c1609695c11c134cc07bc497c03691f8bed8990fbea24833bd816734ba7e2584ba28122bb91d7abab9012b50b7a1f54db777c4cfb7599c14b7551651b678c9cab5f12616b5c72fceb398956eb350a29bb2de4f3db2b65ccfb288bb04b03607c1afb0dd90aef18a41
  | 7, 5 => 0xffed5e5cffdf9f6affd52eb8fd5d2f32fcef2995fbb3eaeffba17b77fb7b65c8fa0eb0fff9b23920f72cb833f6819ca5f64e45d9f5feb24ef5aa601df55246cef53ae9b1f4fa931af4df953bf4c76597f4a87c20f3e928d1f2d5091bf270447af264f621f1558e16f0efa983f0c94cbff0af8180f06e3af4efc8a02fefb97255eefdf988ee5c41c7ebf8487beb5b6847eaf3ab7deab87239ea86bbdde8d49d57e8314373e804970ae7627b59e5fdd998e5ba54d6e59e1bbbe574d706e54fd431e4cb9d88e489a12de453c108e13c0a65e123dac1e11b01c6dfc005fcde6f68a2ddf1c139
  | 8, 0 => 0x24ebbc022406283b23ba19b02337f35b22a83ace227957f721bca9591ec5cdd51dedaf2f1cca14431c4f9d401c4397801b23c1681aea0a4d1ab270b81a3c9bce18668b0217beeb921795e897165c071915ecdf7b15d59321143b447a13753dcd11f56dd811f2fca41133706110ac64740fc3b1df0f3fa5900f3ad1d20f0eb80d0ebf39420ebc67fb0e0815b50dd52f760c773f860c51f0e90c0d30c80bb5404509d68ccf092d7b5908f35af2089092cb088e2d480833f08107db97c807c4f17b074f616d069910f8068a0226060e483705dedabf053879fc04d9263804c063540449746d03b7b653034fb32f02aad2c502364b0c00e34df100ddf2a300274461
  | 8, 1 => 0x4ddd2f934d8b8bdc4c976bcf4b8bd0864b68370a4a46c813493fdda948729a87475dbbe84732c7a14719203d46710d20455186bb4518904744fac76444bce07c43007ac44127055141063c8740fbaa51404f1c0b3ff68f7c3f96d4a93f2081f13ef803273e95daab3dd5d1c13dd234a33d64d1663d5b38783d4653de3cecc7523c82caf53c5a87423a5d6d8d38e13390378e462f375cae6736703f89360eea82360b263135758c3a353ad8eb34fa3e9534f24128343d60ba330fd5ca32f7a6262eaf12402eada9342e5ad0f42e4d59812dbc729b2b6276682b44983c2a709c1529c14690298a64c92946da27281f543526e82b01264ef7d72592bbe8254a64ef
  | 8, 2 => 0x74b531aa7432ac4a73f5bfea73c806ee723112c270c409cc6ff842d26fe334a96ecbe70b6e6019a66dc9ac696dbc6b376be756ea6be59fe46bdfc9916aa615616992b6f7698745fb696c7d4d687be4eb686b79bd6820446d67fd978d679d2e7c670c27f96673a3f365a07173658d4dec653f8376650d018564ea79b1640b0b2163e0daa3632cf89862df2e2261ea5a3f61cbcfb8611f4c956119ebcc60e2837260b4fdac5faa0f485f0070025d9313835c4f4d0e5c19f3645b642e405abc8ed059ae2624586cdc5d57897d1857273c3757071c3856f6dacc563eb45255ca6f1f548865cf547a381d53f2a6e153a138d55169f3c25146eedb4f47666b4ea4dd98
  | 8, 3 => 0xa31aba40a11191f4a02f27be9f665d639f1e214a9e6b37349e57715f9e2ebeaa9d88b8ae9d7dd3be9c2db8489be8037b9af4a6149a2e810c9a24df759a1f04419980045f980b9786971576b396d0746a9676bde995cf9faa95a5e4029501a08593ed392e92271bc39222e77090bdf7528ed83cbc8e6174548dbb17a38d6196138c564a1f8bd5dd3d890870db878bfb7786ca8c4985e9baae85096e75848e7339847d64f584515c6283f51b858245fc6c8162dfe3800163fe7fd0a08c7f3218677e66cd0b7df89e587d7af2fe7cd1c3137ba151157b9511f57b4906297b0689127a73dcc5796de2c778e8b0d577666fac769239d8761042237583527674c2d76b
  | 8, 4 => 0xcad798a1cacc134fc9d63b18c9544dabc88e04d1c7b2b977c78ef939c6961c3bc401c7bcc3fbbc62c3c94e1ec28895cfc2838668c23db30dc1c961a3c1c2c016c1a17268c11ea7c2c0847af0bf932072bf203be4bf043721beaa9bedbe46a967be137c31bde04f65bd803bb0bd29a123bc493651bbe65413bb57e24fba6412eab94a71c2b8d96746b893fc46b87c35b6b7304f88b6b87180b64c94f2b5f3d32ab2fefee4b2f317fab1c03c6db12b8a76b0ba412eaf18598aaec60e88ae13f666ad2b887fac905a35ac03c689aa179779a9dcb0daa873edcca854886da8249728a7d6ccb2a787170ba6c36e48a4df6420a4c972f6a4bc5e18a445f1fca390573e
  | 8, 5 => 0xf60d202bf5fca222f589f083f4d53b27f3f7ad9df3e99500f3b5d1abf3481209f2d2750bf2721ab8f1b3c92ff110d2ecf0cb414af07ed1b1ef56e089ed407379eb937f53eb5d2db6ea52f08fe9c11186e87f2d23e79942e3e682d354e5b9d19ce4f1973be48b24f7e4491768e2b31bb3e2a438f4e1daa23be10884fde052c65fdf752a01dd4e61d9dcdb46dbdbced63cda3e4308d9ce1a0cd8a178c2d8a058a1d85ec19bd7a55292d70629ebd6d9413cd544fd3ed3803890d3360f72d2ef6187d2ef3c3dd2cc32a8d292fa8ed20732cdd12c9509d0a58c92d0a04b2ccfa4eee7cf2bfc21cd087d4bccf611f9ccaea0ebcbf8a2e1cbc2a3a1cb4cccc0caff024a
  | 8, 6 => 0xff4ee851fdcbb131fc481500fbb07c3ffb8c9ad2fb7f6cb6fb443382fad91c3efa8ae9a3f9cf5244f98822def6b1a46c
  | 9, 0 => 0xfbb07c3fb2f317faac905a35a31aba409222e7707b9511f56992b6f7586cdc5d475dbbe82eaf1240227957f715d5932113753dcd
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 6, 0 => 0x5405080688a0100950142000a0a840054050800282a100500542010a0a84005405080028a210085054201
  | 7, 0 => 0x4000384040003080000000010000c20200000000000000000000002000000040002840400070808000000100000004000000080000000800000000000000400000008000b0800000e100000242000000000c00000000000610100000004000284040000000000000020000000400000008000000000006101
  | 7, 1 => 0x400000008000000100016100002882020000000400050800001210000000006000000000000001000000000000420000058404000000000108101000000040000000400000000000000200000004000384040000000000000000000000000000004000b080800141000002820000000000000a0808000a101
  | 7, 2 => 0xa82000000000800000008000000200000002000584000000001000000020002420000150400000000100006101000000020032040400000018000e1000000000400000004000000000016101000282000000000c00000010001210100000004000000000084080800541010000420000000000000000080002100
  | 7, 3 => 0x142020000000400000018000e1010000000600000008000000000140101000282020000000000030808000a10000000004000000080001080000000020002820000048404000000100000001000000040000000800000010000e10000000000001504040000001000161000002c200001504000000001000c8101
  | 7, 4 => 0x4000000000007080800541010000000200000008000000100012100000a820000000008000000080000001000000040000000c000000100000000000000020000000400000010001410100000002000000040007080800000010000000400000000000a080000000000000420200000004a80a10080002100
  | 7, 5 => 0x2420200008400002a080800021000000000200050404000000100000000000000040000000800030800000000200000004000000040009080800c81010000000400000008000000080000002000000040005840000000010000a101000a8202141508000007080800541000002c2020000000c000308080000002
  | 7, 6 => 0x4000000040000001800121010000000400000008000000000000003000000040000000c00090808001010300000004000000080005080000000030002c202000384000000000000000020021020200150404000000000000000000000000001840000050800000a1000001c2000000000c000000100000003
  | 7, 7 => 0x80009080000021000000420200050400000a0808000000200000000000584000000000800000030000000000000008000000180000002000a82000005040000010808000000000000004000000000000000800000000002c200000584000009080000841000000000200050400002a08000000000
  | 7, 8 => 0x2c20000050400000508000016101000142020000000400050808000000200004200000000000007080000000000000c2020003840400000000000610000200202000284040005080800000000000000200038400000708000000002000000040000000c0009080000541010002820000018400000508000014101
  | 7, 9 => 0x24200000284040000001800061000000000000058400000b080800121010000c2020000000c000b0808005410000000004000000000064080800121000000000400038404000a0800014410100000004000000040084080800541010002c20200000000002a080800000020000000400050400000000080002101
  | 7, 10 => 0x20000000000010800000a1000000000200150404000a0800000000100004202000504000000000000c810100000004000384000000000801441010000000000150404000000100000001000000040000000c000000100006100000000000000000800070800000e1000000000400048404000000080108101
  | 7, 11 => 0x121000002c2000004840000000010000000000000002000000080000000800c8101000000020000000800000008000000300000004000000080005080000000020001420000050400000a0800000a100000042020000000c000908080016101
  | 8, 0 => 0x2000000080000000800000000002c200000000040000001000000010000000200150404000000000000002000a820000000008000000080000000000000040003840000050800000000000000002000000000000001000000010000000200000004000000080002100000000040000000000030800000a101
  | 8, 1 => 0x1840000000010000000200000002000000040000000800000010000000200000000000b080000000010000000200000000000a08080014100000a8200000384040000001000000010002c202000000000009080800000000000000400000004000000100000000000000000000000800000000000e100
  | 8, 2 => 0x20000000000000008000210100000004000000000009080800000000002c202000000000000000000000000000000200000008000000000000000000000020000000000000008000000000000000001504040000000800121000001c200000000000000000800000000002820200000008000000080012100
  | 8, 3 => 0x40007080800061000000c202004204040000001000121000000000200000008000000080000002000000020000000000000008000000000000002000000080000000000000010001c20000000004000a0808000000200000000000000040000000000000010002820000000004000000100000002
  | 8, 4 => 0x840000000000000000200028202000384000000000800000000000000000008404000908000000000000000000000000000030800000e101000000020000000000640808000000100000004000000040000000800000000000000000028400000a080000000000000000200038400000508080000003
  | 8, 5 => 0x4000000040000001000000010000c20200000000000908000000001000000060015040400000008000000000000004000000040001080800000000000000200000004000508000000000000000020000000000000008000000100014200000000000000000800021000000000000058404000a08000000001
  | 8, 6 => 0x584040000000800000020000000000000004000000080002101000000000000000000000010000a10100000004000000000009080000161000000c202000000000000000800161000000000600000000002a080000000000000000200048404002a080000000010000000400028404000000000014100
  | 8, 7 => 0x18000000100000004000000040000000800000000000000400048404000000100054100000142020015040400000008000000100000000000584040003080800000000000000000000000000000100000000000000040000000c0000000000021000000000400000000000000100000000
  | 8, 8 => 0xc20200000004000000000000002000000020000000400000000000000100000002000000000000000000000010002c2020000000000000000000000100000000000000040005080000000020001c20200000004000b0800000210000000000000000040001080800000010002820200000004000000100000002
  | 8, 9 => 0x10000000100024202000000080000000800000000001c200000000000000000800000010000000000000008000b080000000010001c2000000000800000010000000200000000000000040000000000061000000000000150400002a0808000a1010000000200018400000000100000001
  | 8, 10 => 0x80007080800000020000c2000000000000000000000a101000000020005040000000000000000000028200000000080000000000000000002c20200000008000000000000000000000020003840400000008001410000014200000000080000000000000010000000400000000000108000000000
  | 8, 11 => 0x4000000040007080800000000000000000050404000000000000002000042000000000000000008000000000000002001504040009080800000020000000400000004000000000002101000000040000000000000010000a1000002c20000000004002a080800121000000000000008400002a08000012100
  | 8, 12 => 0x4000184040003080800000010002420200058400000000000000002000000040000000800000010000a100
  | 9, 0 => 0x1000000000000000400000000000000000000000000000040000000000000010000000200000004000000000000000
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 10 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_126 roots_126 8 s ws hint
  | 1 => checkCutEntry dom_123 roots_123 8 s ws hint
  | 2 => checkCutEntry dom_125 roots_125 7 s ws hint
  | 3 => checkCutEntry dom_122 roots_122 6 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_123 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_125 _ hc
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
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 1 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 16 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_16 : ∀ i, 16 ≤ i → i < 32 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 16 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 32 → Z 6 i = true := (range_split z6_0 z6_16)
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
private theorem z7_864 : ∀ i, 864 ≤ i → i < 876 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 12 864 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 876 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split z7_0 (range_split z7_16 z7_32)) (range_split z7_48 (range_split z7_64 z7_80))) (range_split (range_split z7_96 (range_split z7_112 z7_128)) (range_split (range_split z7_144 z7_160) (range_split z7_176 z7_192)))) (range_split (range_split (range_split z7_208 (range_split z7_224 z7_240)) (range_split (range_split z7_256 z7_272) (range_split z7_288 z7_304))) (range_split (range_split z7_320 (range_split z7_336 z7_352)) (range_split (range_split z7_368 z7_384) (range_split z7_400 z7_416))))) (range_split (range_split (range_split (range_split z7_432 (range_split z7_448 z7_464)) (range_split (range_split z7_480 z7_496) (range_split z7_512 z7_528))) (range_split (range_split z7_544 (range_split z7_560 z7_576)) (range_split (range_split z7_592 z7_608) (range_split z7_624 z7_640)))) (range_split (range_split (range_split z7_656 (range_split z7_672 z7_688)) (range_split (range_split z7_704 z7_720) (range_split z7_736 z7_752))) (range_split (range_split z7_768 (range_split z7_784 z7_800)) (range_split (range_split z7_816 z7_832) (range_split z7_848 z7_864))))))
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
private theorem z8_752 : ∀ i, 752 ≤ i → i < 767 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 15 752 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 767 → Z 8 i = true := (range_split (range_split (range_split (range_split (range_split z8_0 (range_split z8_16 z8_32)) (range_split z8_48 (range_split z8_64 z8_80))) (range_split (range_split z8_96 (range_split z8_112 z8_128)) (range_split z8_144 (range_split z8_160 z8_176)))) (range_split (range_split (range_split z8_192 (range_split z8_208 z8_224)) (range_split z8_240 (range_split z8_256 z8_272))) (range_split (range_split z8_288 (range_split z8_304 z8_320)) (range_split z8_336 (range_split z8_352 z8_368))))) (range_split (range_split (range_split (range_split z8_384 (range_split z8_400 z8_416)) (range_split z8_432 (range_split z8_448 z8_464))) (range_split (range_split z8_480 (range_split z8_496 z8_512)) (range_split z8_528 (range_split z8_544 z8_560)))) (range_split (range_split (range_split z8_576 (range_split z8_592 z8_608)) (range_split z8_624 (range_split z8_640 z8_656))) (range_split (range_split z8_672 (range_split z8_688 z8_704)) (range_split z8_720 (range_split z8_736 z8_752))))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 32 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_32 : ∀ i, 32 ≤ i → i < 47 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 15 32 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 47 → Z 9 i = true := (range_split z9_0 (range_split z9_16 z9_32))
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

def target (x : Fin 7 → Bool) : Bool := (340194076244103507791478725155055730688 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [5, 4]⟩, ⟨.and, [1, 7]⟩, ⟨.or, [5, 2]⟩, ⟨.and, [0, 9]⟩, ⟨.or, [8, 10]⟩, ⟨.and, [6, 11]⟩, ⟨.and, [4, 5]⟩, ⟨.and, [2, 6]⟩, ⟨.or, [13, 14]⟩, ⟨.and, [3, 15]⟩, ⟨.or, [12, 16]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_101978__k11_aux

theorem PEqualNP.Outside.V_meta_101978__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340194076244103507791478725155055730688 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340194076244103507791478725155055730688 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_101978__k11_aux.upper, PEqualNP.Outside.V_meta_101978__k11_aux.lower⟩
