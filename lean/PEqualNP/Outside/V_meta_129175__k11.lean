import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_129175__k11_aux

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

def dom_13 : Nat := 0x3333
def goal_13 : Nat := 0xa05fa05fa05fa05fa05fa05fa05fa05fa05fa05fa05fa05fa05fa05fa05fa05f
def roots_13 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0]

def dom_14 : Nat := 0x5555
def goal_14 : Nat := 0xcff0cff0cff0cff0cff0cff0cff0cff0cff0cff0cff0cff0cff0cff0cff0cff
def roots_14 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0]

def dom_21 : Nat := 0x330033
def goal_21 : Nat := 0xa0a05f5fa0a05f5fa0a05f5fa0a05f5fa0a05f5fa0a05f5fa0a05f5fa0a05f5f
def roots_21 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 4 0]

def dom_15 : Nat := 0xffff
def goal_15 : Nat := 0xac5fac5fac5fac5fac5fac5fac5fac5fac5fac5fac5fac5fac5fac5fac5fac5f
def roots_15 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0]

def dom_23 : Nat := 0xff00ff
def goal_23 : Nat := 0xecec5f5fecec5f5fecec5f5fecec5f5fecec5f5fecec5f5fecec5f5fecec5f5f
def roots_23 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0]

def dom_29 : Nat := 0x33333333
def goal_29 : Nat := 0xa0a0a05fa0a0a05fa0a0a05fa0a0a05fa0a0a05fa0a0a05fa0a0a05fa0a0a05f
def roots_29 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_30 : Nat := 0x55555555
def goal_30 : Nat := 0xccc0cff0ccc0cff0ccc0cff0ccc0cff0ccc0cff0ccc0cff0ccc0cff0ccc0cff
def roots_30 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_31 : Nat := 0xffffffff
def goal_31 : Nat := 0xacecac5facecac5facecac5facecac5facecac5facecac5facecac5facecac5f
def roots_31 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0xfcecfcffacecac5ffcecfcffacecac5ffcecfcffacecac5ffcecfcffacecac5f
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_13
def pairsG : List (Nat × Nat) := [(8, 0), (5, 1), (9, 1), (5, 4), (12, 4), (5, 13), (9, 13), (12, 13)]
def r1sG : List Nat := [8, 5, 9, 5, 12, 5, 9, 12]
def r2sG : List Nat := [0, 1, 1, 4, 4, 13, 13, 13]
def mpG : Nat := 0xff
def pool6G : List Nat := [5519116861440]
def xsM : List Nat := roots_13.map (· &&& dom_13)
def goalM : Nat := goal_13 &&& dom_13
def NN : Nat → Nat
  | 2 => 3
  | 3 => 5
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0x62fd7b613e2f226f0da0c81d
  | 3, 0 => 0xc4ea086db9ef265f8960cc0d3fc525303e2f226f
  | 4, 0 => 0xb9ef265f
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x303088883034c4f3008080033
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0x13244882
  | 3, 0, 0 => 0xb135a9ea0d586112
  | 4, 0, 0 => 0xb53
  | _, _, _ => 0
def stateW : Nat → Nat
  | 2 => 10
  | 3 => 13
  | 4 => 13
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 14 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xba6e45d5d52a2a
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf8e6071fe0e01f
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 8 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 8 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_13 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_13 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_13 == dom_13) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_13 goalM u ys) : RunD dom_13 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_13 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 3 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 3 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 5 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 5 0 = true)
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
  scr dom_13 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_13 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_13 roots_13 goal_13 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_13 goal_13 := by
    have h0 : isConstB dom_13 goal_13 = false := by decide +kernel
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

end S_13

theorem low_13 : Lower dom_13 roots_13 goal_13 5 := S_13.noCircuit

namespace S_14
def pairsG : List (Nat × Nat) := [(8, 0), (12, 4), (14, 6), (8, 10), (14, 10)]
def r1sG : List Nat := [8, 12, 14, 8, 14]
def r2sG : List Nat := [0, 4, 6, 10, 10]
def mpG : Nat := 0x1f
def pool6G : List Nat := [15453527212032]
def xsM : List Nat := roots_14.map (· &&& dom_14)
def goalM : Nat := goal_14 &&& dom_14
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x1d70052f
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x154028284444
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x243
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 10
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 15 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x7ed4
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x60dc
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 5 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 5 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_14 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_14 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_14 goalM u ys) : RunD dom_14 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_14 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_14 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_14 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_14 roots_14 goal_14 4 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_14 goal_14 := by
    have h0 : isConstB dom_14 goal_14 = false := by decide +kernel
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

end S_14

theorem low_14 : Lower dom_14 roots_14 goal_14 4 := S_14.noCircuit

def isoMv_21 : List (Nat × Nat) := [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)]
theorem low_21 : Lower dom_21 roots_21 goal_21 5 :=
  lower_iso isoMv_21 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_13

namespace S_15
def pairsG : List (Nat × Nat) := [(8, 0), (5, 1), (9, 1), (7, 3), (5, 4), (12, 4), (5, 13), (7, 6), (14, 6), (7, 15), (8, 10), (9, 11), (9, 13), (14, 10), (12, 13), (14, 15)]
def r1sG : List Nat := [8, 5, 9, 7, 5, 12, 5, 7, 14, 7, 8, 9, 9, 14, 12, 14]
def r2sG : List Nat := [0, 1, 1, 3, 4, 4, 13, 6, 6, 15, 10, 11, 13, 10, 13, 15]
def mpG : Nat := 0xffff
def pool6G : List Nat := [7726763606016]
def xsM : List Nat := roots_15.map (· &&& dom_15)
def goalM : Nat := goal_15 &&& dom_15
def NN : Nat → Nat
  | 4 => 21
  | 5 => 11
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xe87a2ff5e141c8aebafba034b1285e5ca4f6d2129a070b5194c51dbf8cfa73fb8c6fc2a38369a149647f471659359c2e56349132516af26a4c2904d84b491f3c2b9563fc28efc58521acf70a1be32e2f1bd263d6
  | 5, 0 => 0xdb2daeb8d5ebc126ce211762a5a5ea7d9a7ddb10365e6ce42c89b5bf2515589316bd3049129291b90c3cc1b2
  | 6, 0 => 0x57e3d3b0
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xccccafaffcfca0a0ff00fc00f0f0aaaa
  | 0, 1 => 0xa8a8fff0f0005555ccff00ff03030f0f
  | 0, 2 => 0xfafaffaaf0a05050fccc
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x3810a409d8a42840a41856041942f409c8a419d884734e041940841942c40ac0a418409419c884184e64194244188204
  | 4, 0, 1 => 0x1c8e04184f141b4e441c020419cc84
  | 5, 0, 0 => 0x6702100309d88019420400c27220c270215c309c0a30b4e051d02702802702926309c0a309c0a5
  | 6, 0, 0 => 0x184e04
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 24
  | 5 => 29
  | 6 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 16 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xa3881edfe3fa02dafd25e120e3fa1ade
  | 0, 1 => 0x2daffffe120e521a3da02da1c051c05
  | 0, 2 => 0xfbfeffffe3fae120e3a8
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xaf88fe4ffff8d240fe40fe40d3f0da4e
  | 0, 1 => 0xda48fff0d24025b1afbf01bf00072c0f
  | 0, 2 => 0xdbfefe4ed24001b0ffc8
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 16 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 16 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 21 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 21 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 21 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 21 then wireAt i else 0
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
  | 3 => 1
  | 4 => 19
  | 5 => 13
  | _ => 0
def CH : Nat → Nat → Nat
  | 3, 0 => 0xd151cc03
  | 4, 0 => 0xdbc3c50ec629bc96c14e3418bc66d40bb3874308b1703b09a204fc8080d7527a7b9564e87526359e57e3d3b04b4f8e3f42dfe18e3996b40d3454c67b30597fa61f384416040eefd20141561d
  | 5, 0 => 0xfd8d7772ef2c2d88cb5d2961c43dd8e2b64cd90572cf6ba861952de657e3d3b040208292366ccbf522bb94080fdaabe907006be5
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x284000000000000610000010800000000400802010006200
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 29 (i % 32)
def CV : Nat → Nat → Nat
  | 3, 0 => 0x0
  | 4, 0 => 0x162c958f5363489
  | 5, 0 => 0x5b55b6ab55
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_13 roots_13 5 s ws hint
  | 1 => checkCutEntry dom_14 roots_14 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 3 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_15 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_13 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_14 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_15 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_15 goalM u ys) : RunD dom_15 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_15 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 21 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 5 16 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 21 → Z 4 i = true := (range_split z4_0 z4_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 11 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 11 0 = true)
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
  scr dom_15 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_15 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_15 roots_15 goal_15 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_15 goal_15 := by
    have h0 : isConstB dom_15 goal_15 = false := by decide +kernel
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

end S_15

theorem low_15 : Lower dom_15 roots_15 goal_15 7 := S_15.noCircuit

theorem low_23 : Lower dom_23 roots_23 goal_23 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xcc00cc, 16, 18)] (by decide +kernel) (by decide +kernel) low_21

theorem low_29 : Lower dom_29 roots_29 goal_29 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x33003300, 0, 8)] (by decide +kernel) (by decide +kernel) low_21

namespace S_30
def pairsG : List (Nat × Nat) := [(8, 0), (16, 0), (12, 4), (20, 4), (14, 6), (8, 10), (14, 10), (16, 18), (20, 22), (30, 22), (24, 26), (30, 26)]
def r1sG : List Nat := [8, 16, 12, 20, 14, 8, 14, 16, 20, 30, 24, 30]
def r2sG : List Nat := [0, 0, 4, 4, 6, 10, 10, 18, 22, 22, 26, 26]
def mpG : Nat := 0xfff
def pool6G : List Nat := [33114701168640]
def xsM : List Nat := roots_30.map (· &&& dom_30)
def goalM : Nat := goal_30 &&& dom_30
def NN : Nat → Nat
  | 3 => 1
  | 4 => 7
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x22368b80
  | 4, 0 => 0xecbe9476c84f0f71c593c6b8b53bdad4ad69f7798dc7532834c5e7fb
  | 5, 0 => 0xe17a4c91
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xa0a0a0a014141416aaa8000550055008080808155555402800280044444444
  | 0, 1 => 0x15401548888888d5554444
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x2103
  | 4, 0, 0 => 0x570a4547942470484704540645410454034
  | 5, 0, 0 => 0x54704
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 16
  | 4 => 20
  | 5 => 20
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 31 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xb5c4a3f8ae75a50fffa54a50
  | 0, 1 => 0x18a5affda
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x31cce3f80c60310fe0000ff0
  | 0, 1 => 0x39f00fff0
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 12 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 12 (i % 8)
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
  | 4 => 2
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xe17a4c9158637236
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 3 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_14 roots_14 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_30 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_14 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_30 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_30 goalM u ys) : RunD dom_30 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_30 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 7 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 7 0 = true)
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
  scr dom_30 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_30 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_30 roots_30 goal_30 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_30 goal_30 := by
    have h0 : isConstB dom_30 goal_30 = false := by decide +kernel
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

end S_30

theorem low_30 : Lower dom_30 roots_30 goal_30 6 := S_30.noCircuit

namespace S_31
def pairsG : List (Nat × Nat) := [(8, 0), (16, 0), (5, 1), (9, 1), (17, 1), (7, 3), (5, 4), (12, 4), (20, 4), (5, 13), (5, 21), (7, 6), (14, 6), (7, 15), (7, 23), (8, 10), (9, 11), (9, 13), (14, 10), (12, 13), (14, 15), (16, 18), (17, 19), (17, 21), (20, 21), (20, 22), (30, 22), (24, 26), (25, 27), (25, 29), (30, 26), (28, 29), (30, 31)]
def r1sG : List Nat := [8, 16, 5, 9, 17, 7, 5, 12, 20, 5, 5, 7, 14, 7, 7, 8, 9, 9, 14, 12, 14, 16, 17, 17, 20, 20, 30, 24, 25, 25, 30, 28, 30]
def r2sG : List Nat := [0, 0, 1, 1, 1, 3, 4, 4, 4, 13, 21, 6, 6, 15, 23, 10, 11, 13, 10, 13, 15, 18, 19, 21, 21, 22, 22, 26, 27, 29, 26, 29, 31]
def mpG : Nat := 0x1ffffffff
def pool6G : List Nat := [33114701168640]
def xsM : List Nat := roots_31.map (· &&& dom_31)
def goalM : Nat := goal_31 &&& dom_31
def NN : Nat → Nat
  | 3 => 3
  | 4 => 107
  | 5 => 1141
  | 6 => 1528
  | 7 => 366
  | 8 => 28
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xed340ddb4a5436f91d973272
  | 4, 0 => 0x8d8e30798d329af28bfe30978b437f0d8adcff9e896856438152824e7f2d591d7b7aa70f792ac2607807b87f764840577547a7b57005ca766ee9a0886e43093c6ca2ac296a1eb12268580e77659d042664ea9a5a6435e20463a1855b62f86ce26160c18458b2378d58aeec2f57b5aaca527054964e7a338d4db0cd604c828c8547d83342471a4ba0450c5c0444a0aa3a4435d38441ff4fa03dfd0e1d3d7ac5ba3cf96e073b924be532c4b5653236783b3107e67830ec8c8c2e9280172e1d09d32d7d77bf260f87c22348bf1d1e2ff61e1c4ad87f1b1b2ebb16cddb3015e3eb650feedcaa0b16e53c084dec2d0848f66d06fc3799057973b404d9e1a00348021e
  | 4, 1 => 0xfe323660fd35b4d9fc8202d0fa87332ff92985b0f583515ef52270faf4b8ebafea3e6d7ee3f58c6fe2734f1de0cc84a8df787ae2ddc50be1dbbae505db1b52f1d9f06228d825d79ad63d3796d1508e60cc4ccc6dc8603087c6c5b62fc5caa0dec258662ebe1ad510b9ea361db8bfa4e9b7c573c0b3174ee6aff88a9baae00740aa5d2bd1aa198ddba41e3d2ea11b57fd9e7227629deb3dd49d0a26c191fd5bb290fba49690ce7896905167e0
  | 5, 0 => 0xd3b990e0c96324a0c39d32b0bfcb3fa0bdc46b40bab56430b8d3ff10b8195e90b8168fb0b5807160ae36d420abec2b60a39d09f0a2499fa098a41cd0901b78808d8015408905dbe086ae9ce0848f66d07b27ea0078a2cc2073bf21606dedaef06c7f38c06c7af9f06a0fe16064c67ae064b3fbe0631c8350629b08405ca6d9305b71434058dd8960577e1990557e91704f9a01104f7ff6104de748d04d9e1a004c3cfaa04a54cb2047ac3eb04624bf404244a2b03dc8edf03d14c3803af904b038ee03e038bc53803840a1902fd6ffd028066a602440df0020c1103018a8b4401751fc4011797cd00fd83a800da4ef300bd834b006938f3003ff035003ab150
  | 5, 1 => 0x1b9ecde71b3333781b28fcef1b08513e1afebeee1aeb17d41ae126f51ad72f951a8d8fdd1a5f2cda1a2c3fe719ced4c819ab081c1912a00b18b29c68188605fa1849fb6f17e2ceb917b6eafd17ac891917a5caa21773ba7e17428cee17371abf170f7df6170044ca16c27ce91674c159165a2a9b1652fa8e161cc444160525ba15e8282d1591abd11590a4d11581117f152164621502474814cddbd614bcdf9914a4bf511451d77913c5daed12e3835e12d8b0e112ca62ab126d7cf911f90b2411e7989f11dc6ce311d22d1f118234e511149a4410e507ae10e4c4fe107fda6b0ff841c00f791b2e0e4127640e2bd4040df3d2f60dbf2d490da83b400d44f9f0
  | 5, 2 => 0x29c4420229b4e73929a355752978f4c8293d2208292cfd472913cf7728544a8f284c8b5f282bc53528229e54280bc1a528045d3d27c5f1b7276cb82e27530271274c6b782686af4c26831c0c2672c245266d380a2633f2ff2631e8fd25b4d3f2255937eb25580adc2533779025210cee2437794d2434bac624236c582422e84823ef198a23b1a74c235c04c722f8089122ed08e622b50de622afba5922540e52222436d22217cabd2158632b20f8413b20ccbb662039de5c1fb5ca211fa148cf1f5863521f182d561efd09cb1edcf69b1e5ef0821e4bea3a1dd9297f1d9e8ce81d874afc1d4234781d240d481d02a7fd1c6bd4951c4dfdd21bcd4a071bac92be
  | 5, 3 => 0x3978e33e38b7948138aa5446387948d0386c4c8b3854ddcb3842f589380413ec37f3c48637e97ddc37d8858737b75e5d37159316369fa15936760102360c86a9358d98173560590e34c7dadf346c2b87345a1128345829fc343a82f4340fdbc4340aadae33ac938132aed6ec3207545932026ff0316b2a7930df255130aeae3130ad78c42fba74842f3c7e9f2f2914f22ec1dad62ea255e32e9370f22e86ab212db9676b2d9c74952d9b95802d7d77bf2d4a82aa2d0e19a72d0cb4292cb242742c891e5a2c6872a92c4148602c167c602c016dab2badbfe82ba1061c2b7877ed2b1eb9ff2b0174082a938d062a8d530c2a66215f2a2e21632a18bc0b2a0b947f
  | 5, 4 => 0x4736fb8146edb982469dd68a46336c084627fc4a4612f19645daf69645b2cfb444e2f51a44bf7b49447e4bdb44682145440ff3724408568943ba04cf437b6fdf4344a080431729b942a81d3a42a4ecff4265c06b423e160641b70aa54126afbb4113ce6240ae1eee40439e15401ef7e63fb3b1923f7e901b3f79a90e3f14726f3eeb126e3ea9fbd03e8bd4a03e28ee143dca25553d854c9a3d0de1533cf96e073cf4bd783ce38f8e3cd562403c6c4e583c362ab23c126f4d3c103ce93be891f63be543313ba8b89b3b924be53b88672d3b6a7a823b51b00c3af3e6393af08cd93ac062f53ac03c153a7d6a503a4993393a0e60ba39c6f74739aa17ab39885b1d
  | 5, 5 => 0x5535ab3454f92e1654e5b2fa54e4de7f54b6fc80549a83bf53446e805339e2b053030722523039ba522b7c47520e405951f07c1751c83e9351bccc645123faa350a275e9508ad75f5074ca24506b50bf501e941b4ff128744fb73fd04fb71e0a4f9f96d14f881bbb4f6f2c614f54f0314f264c934f0392834ec2b80f4eb24a024e6f50da4df4f8d74d6935034d010bd24cf0054b4c9139d84c4e403b4bfdfed84bf8b9e54beaeecc4be291444bbefa144b8f1c704b7a333f4b4887044b00d7f54adade164ad8c72c4a9cd0b74a09222b49b173bc499320ba4957d1ad493eb0fa48dd747b48bcb6df48bbfdf848af6b3c4869fa9247f6833447748919475955fd
  | 5, 6 => 0x636ba23b6344458e631053af62760084626e96a36269b1b06254c6aa624c1c566200afa1619b43fe6173990b612581a46108cdb16108681960cc5d9f6033ca035fffacb55fdee9905fc86b545fb929355fae663c5f3857fd5f1997215ebd2af25ea91dfd5e7674175e0ddddc5dcab9835daad2395cf50ba25ca09a2b5c0108175bd0475e5b6943965abf90015ab7f3185a9ed2655a9662035a3eb2405a3b7bc659de14f759c58a095956a49f595244505918a5d558b9776858aeec2f587876cb580ab8e457fdba7357c940d857c72faf57bbf916578e854f578838d4577e12ac573d3e285735c47457253b2c55ff116155c842b055bfeb68555f95d3555ce13a
  | 5, 7 => 0x74de87657496160a7449e35373f5836d73dfc99f739ab2d4733005eb72dd288072c57f81727fe3ed726f6aa471f8515971ecc13071e218eb7004212d6f6dff476f1ea2956e44cf8f6df501a76dd136946d868b396cde5cef6cc4c21a6cc253c26ca9f17d6c80d4f86c29f1e66c059e4f6bc705856bad358c6b26632f6aff70676aba184b69f4a52369eef2e569cf277169c3bf3a6960303f68c11d55687803d36867b380684b2b4b68284212672e3f3966fc433566d0aad466a0a97866749793660f5bc465a46ba4658725ad6500217164ef2d4764ea9a5a64d897f16425823f640ec9ea63ec75bd63e6d5be63d2979d63b90b9263b85c5b638abe0e63893d40
  | 5, 8 => 0x83632620835b8937833ef0f5830f9d928264c70c823c712181bcad2681162d9480f18c6880a15092807ec400806235a0804a97168031c04f7fd71d2d7fd4cd347fc682db7f8c96537f8c0d087f7402bf7f68a6bf7f452cee7efdd4877eedd2ea7eed1ac57e05f3bc7de0f6637d9cc4357d751f787d0d23507bdf60187bac3cad7b8d49f97b87c1507b7852357a3a6bed7a1a5d2b7a004c797983fccc7936513178fea35878ee2b6078e5d41878dfe5b278c41e9378ae500d7896beb4787988317877c1de785ad5ef77de85fa77bb43db7799bff0765fcb60765a22287627ffe175e1ee2e75c7e71075b543227547a7b57534290975286b8275187dc6750022ef
  | 5, 9 => 0x902eb4238fdf32278fcfda2d8fbb8d298f9ea9478f8157fb8f573afe8ed113b68e96a0ec8e7f07338e4a3c3e8e38892d8dfd0d188df5afd88d52b1a78d14db958d0bed658cf510218c91bee68c7f4ab98c68f8da8bf165c88b6618528b122cc28ad4fafd8ab84e7e8aaf95e18a805f098a3a30258a140cfe89f6938489c69228899d5f6189903463895d9eb2893db60189248831886c7cb9885d441988261064881515f7881111ab8788214c86f8804d86ec528c86a1ac9286936f2e8681639c867e6b8a867df0c486770aea8660445a85c93e8085aa79858586899a8544304a8526985184e8c9d084d6fce684a49e36844e84ef8437256183dd835283cedcb6
  | 5, 10 => 0x9eb332a99e9f54469e4aec629e42d3d69ddade0f9dc496719da76a4c9d7091849d0585a49cf448489cdd25029cbb7a479c5b8cba9c05ce629b48673a9b237a0c9b1300c39ad0f4cf9abfa8a09ab42eb599d7b001997114ce99531ec79853566a9838f87b982f24079814cca697ebfe0e97e95fe197d6ba0597c14c9697909093978c950b9783870a97608e199749b586972fae6897295feb96e84d0696d226719694dd979686b9bc95e4c054953da4bd95131e169511b84094be9a6c947ce4419443876c942fcd4793d7be9a937f4d7193797bf192c200ba92c029a6924ef27d92316ebe9230ad239203c45191c261e491bb7619914e8fb090ed341790c709cc
  | 5, 11 => 0xad059592ac931227ac838762ac483484ac3cc255abb83473ab7a7998ab593fbeab4b3375ab4aa14eab3db8faab3259d0aad13639aaae09fca9a4543aa9a3d974a9806991a959e3cba927c1aea9225a1fa900104aa8f87e77a8acf841a89b3e4aa807c8c2a7b6d626a79d8a24a77bac78a6ecded8a623a83da6137354a56728dfa55da1e5a534e518a4e825bca4dff189a4d37bd7a4c852ffa48f0495a454d916a3bea6eba2fd05dda2fab5e4a2ed6525a2cc2e25a2bf375ca2767925a1dc0180a1c14dada1bef0aaa1a23977a19e330ea164670aa106df13a0ff6bfda0fa4938a079515aa05d7274a05605489ff6c2579fdf289e9f5e49969f522a199f059111
  | 5, 12 => 0xba8676c9b998f1acb95c16c2b932cfa2b9295e8fb92913eeb91f711bb914ddebb908296bb887e7fbb8638d6db7d215ffb78a7be3b76e3266b7467d2eb72f1173b7243700b6b10f19b6a04fd5b69f64a1b699e87fb66511bdb631ee52b5497009b51e3888b4e24213b4b7986fb4a00ed0b41c6530b3b52233b373dd05b32d23b6b2d74e17b2a740abb277bcd2b240f580b23cbf5db233ca82b1e209a5b1819f1fb17c6cddb1717c2bb0958d0fb08582deb0816fccb05be8efb03af4c7b031d615afe6ce8bafd668f9af98d475af8ee18aaf65a8ebaf286676af1bc7afaf1698cbaee57321aed0b2efae705207addf5177ada647b9ad978286ad7c86e4ad6018d5
  | 5, 13 => 0xc970e8f9c96349b9c9395c04c910f71fc8ea9d4ec8d3e529c8848031c809d756c7c1e2fdc77ac1c6c717708bc6d67dd6c699b3f5c67ecbc4c6033fc3c55aaca2c5521a04c50b884fc4c41bbec4a0d7c1c42554adc3e1b3f6c3c26647c3a5add0c39b76c8c37bedf8c34ce748c305114ec2b00334c296c350c27a6a6ac2502a40c208672ec1720431c117fa19c04482bdc0030db2bfdc6277bf96e656bf8be325bf7ca041bf2a4fdbbf28b8cbbee66742bec03a40be639f5abe4bc72abe149d90be04fca5bdf33392bd9a4ff9bd8b7666bcf5b1ebbc9049dfbc661402bc3daab0bc284803bbff637fbb3be568bb0475a5baf2bd2dbae7e745bad048bbba8d4c80
  | 5, 14 => 0xd983f371d9384912d8f6c8c1d852ff3cd81cd14fd7ccd915d7cbfc95d7487007d6e13e5fd6c31d2ed60c76e1d5fa28c6d5661b9dd5636068d544e1c3d4b72225d3d1aa41d3c57b1ed3bb75bfd3ab6b8ed3a6225fd37aa47ad35c8512d301d359d2c4181bd2b7775fd2909ca7d1f69b9fd1ccfdf1d1938d8bd19247afd13e3051d1250926d0bc753ecfe50e5bcfd8195fcfd6fba7ced48aa9cead46cace7cce43ce700855ce6bfa9bce5d703fce55d356ce1c5171cdbe03d5cda3fcb7cd8c7d76cd8bbbdbcd609298cd19999cccfc3e5dccc1971acc627e79cc5a2ffdcc25f8facb1bf2eacb1ae7b2cafbb600caa19528ca635867ca245aecc9dd4402c9d391b7
  | 5, 15 => 0xe4b4aea0e43de2c9e4251acae4160966e4129812e3f3a8f1e3ec15fae3a80bc4e3946600e325570ee2bc82d3e2b110a4e2946425e277454de2734f1de26f451fe2126a0ae1ca1d1de1b82182e1a651ebe17988b8e13a8640e115f701e0d5c46ee0c038a9e0b6a62fe068f78ee05e2169e04e2e9ae00d6835df6e98fcdf6dd761df68f054df65a32edf4e04a4df48009adf23f8c1df1e2540df0504c0df041e22dec0b403de9b7b0cde792bf9de61ce18de5d7943dd861a65dd85e554dcd91a8adcc695b8dcc4a986dc72ee41dc58b852dc4559cbdc2571f8dc01b693dbf99dc5dbb5ad3ddbadd0abdb1b52f1dae0557cda499289d9c63885d9c1de2dd9ba7acd
  | 5, 16 => 0xf1bb96bbf191e34bf17bbc06f1629b53f0d7c286f0ad6d75f0664be3f0150e22efa66550ef9d623def9278a1ef906e74ef8018adef3f49d0ef317dcbef104580eed11847eea216d5ee4941e7ee33056fee2a4511edfd1847edd6ba0dedc670d8edbf2d90ec8c0b9eec83ba42ec3b6c0aec021e82ebd4ae9aeb79730ceadaeeb5ead25937ea94bc2fea6d8c78ea551263ea4ae8dfea15b05eea132764e9fc6686e9f2b561e9ebfb8ee9e4b051e9ae181be90c0839e8fefd24e8d20947e87802b4e8675741e7e5ca7ae763d05fe6fd58b6e6cde629e6bba696e6ad295de61dc42be6174390e5d9f73ae5d922bfe5abb718e571acaee52a8d17e51b972ae4e7b5a0
  | 5, 17 => 0xffff033affec7e68ff88af15ff6670a7ff327ebeff279f43fedb95edfed54c9dfe538c90fda25cacfd17a574fcd44e75fc8fe171fc691ee0fb805cacfb4bc04afaa528fefa9bc0d3fa9b0485f991926af97202b6f964dd89f945ebe5f8cae253f8c4788ff8a49ffaf867be11f8427e74f80f554ef80d4ac8f7fc69eef7fa189bf7bb3e45f755d2a2f73a18a5f72e27aff6c35c55f6077642f5397199f5105eadf4f2e6a1f4d4fa40f4708af3f45759f7f41ca43ef411320ff3f48590f31da59df2886802f25b28cff24165ddf22d0c84f1c34b52
  | 6, 0 => 0x93d2c400915bc03090f78e1090f69180905923208beeedb0890cd0808723bd8084c3d5607dae83d07c8b25707c8718907bf8f24074b16f9072394f50709e8c30707fc4d06eb4e7b06a0fe160695f649068043c30663b0240656abcf0646ac01063034fb05ee31b205edd5e405bfe30f0578eca70517f4bd04f8de7604d9e1a004a559e10498d380049871030496729d043c24ca03ec745c03d46ea903c6217203709bbe035f4dfa03567674033350e502ff9af502e3b84b029aafff029803a602705c5a025ddde902440df0022a06d201f87ec301eff6e701c0ae8f018a8b4401560385011fc83800f814f700e9e49100b2a15900ac0315002afb3f000b9325
  | 6, 1 => 0x12e3835e12d7a97912a8ee771286439112564ce211e7374211dd5efe11c4836511b0f68811a013d9118b1caa1149d73611265b0a10f82fb010e9d43d1085de01107710d81059f6190fe263470fcdd4410f7d076d0f60692c0f2a4ec50f0e4fc70f0d163e0f0a69570eb8ff550eb78fdb0ea5cec30e97e0e60e8b1c230e8209d50e4cd1600e4c8d730df4d7b40de448ed0dc07dda0dbecd270d85a96a0d70d18f0d7021030d02b7ca0cfcbf6d0c7e7de50c6790470c5fb18f0c5ebf740c57b3560c4d24140c14f5d50be223f90b7ada680af8c57c0af69a160ad9dba80a71277e0a1057670a06781409f7608009acb93d099ad094099333ab0988f7fa097ba03d
  | 6, 2 => 0x1fe940211fc664731fb5ca211f8726571f33bf081f2ec3fb1ef2cb391ed0f2fa1ec874611e62d9351e5ef0821d8a038e1d85073f1cebad9e1ca642361c9ff0f71c770e171c6bd4951bd7ee601b9dc5711b8ed4c31b8933b41b6f9ca41b4ac88a1b3333781b0f9a261ae9aed11ae126f51ab6e36e1aa2a85e1a7aea9f1a68e5701a6001551a5f2cda19f46a18197de8f8196c7673191c7e391890669918562441180e40ae180a22d317e28e2a1791d09917428cee17371abf171a6e4016dbe4e8166c11a615b4877f15b1772f15b0b1d81585c50215128610147e76e41434b78c141b101e13f8bda213f7c29313f0992913cb17e41359a3941346f31412ffbc4a
  | 6, 3 => 0x29fb2c4e29bbdef9294ce5f82908e9c428f1f20428ae69ed27e4231227bebc3027a80995277afdfc2729d2b427260f7a26d4a99926cd53b02696846e2682b674267c5f242635bd9c262e66162627e4cb25337790251e67732515df9724d6feba24d067c124c6014e24b9c4ff249b183d2493e57c2436027924236c5823e71d9d23d2dba6234758ad2346e1472300354422f7a82222e05a1222bf9c7622a8ee81225c0d69221a68b12217cabd21fd217121ed4c0f21c6893b21831cb0216e55c22167bc2d215b2480214bc1e1214284b22115b8de21109d8a20b7367d208a7030206d37a920462c592039de5c203756df201920c020186dc2200ae3ce1ff80251
  | 6, 4 => 0x356d6a5c34d8e96534b1055a34981d533460836034333bdf3430817d34073bd233f0837b33bf1dea33be143a339fd5cb337fdec9335d42dc334b84ef3326aaa63235091b31f5e56f31dfe41c31b30f00319d99df3139c50d3128334930fdd29c30e4b5d730adda6230a12d1f3093e073308e55eb30878287306478042fd169332facb0e42f5a04932f4acf8b2f0915632ed1494c2e9573942e4bcf092e440af22de8fde22dbe63ba2db6c6d12da2906d2d56fdb32d4a82aa2d3640172d2a35522cd9fd672c9a21ca2c4148602c1d7cb72bee12512ba71cdc2b953ab32b73f75e2b4aea242b3b99c52b25634e2b0f472d2b0174082a7c4cb82a4be9df2a31c484
  | 6, 5 => 0x41e7a3f241d8989441c6d4e84188c1e54175495341736cc14172ab26412ef57f4119dbd8410cd24f41088dd53fd9bb9f3fc7d35d3f9cf6c73f77db233f6e5bb03f1e85253f04b6753edcfdfe3eb4bd733eaa30213e8a56bd3e7226013e67f4813e1cf5293db61c2f3daaf50d3da0d34f3d8ece203d1db54b3ce38f8e3c3888bb3bfb0d3c3bf165523bacea5d3b4fecb73b49ff043b0cbf523ad271c93acca65b3a3bae773a33b4c03a16aeeb39b568b439943932398c4b01395e67b7392cb4e4391c7cb839082b0038e9325f38e5508a38e4aaa938d6d8eb38aa544638789ff43864032538386ec037831b6d3754094337400bb0367601023646b8aa362ec535
  | 6, 6 => 0x4bb056664b62f3a64b4887044b36cd4d4b004db34aa1a8f44aa0e6ac4a9023c44a44cc144a2cfb0e49f33c6049e6bdb949d5d70d498510814957d1ad492a0d3f489b10c6488542c2486fbf69486cebab4810e0bb47f930a847dfadaf473cff1747289a1f470d064d47036def46cd8bc746b90d1746995043466d415d4666704746261df4461b49e645f83ebe45a00134457eb7a6456d0ba04561fa4f45516b884535ec6644e2f51a447e4bdb44686d62445a401443f9f7b943dfabe243b16cdc43952a8643951abd439320594346304a433e5672432d966f431deb01431729b942ec4d2342c7317f42756aad426743e1424540c9422dea9c4225727342024824
  | 6, 7 => 0x577039a5573bfbde5735c4745731a6be56ded911565da00555f7cc6855dd411155bf620555b299f755a81a55555a1924554f6acd554c2562550d7fce550c351d54f92e1654ee971554d1895954c7fe4b54a7035c5474e31f5424eae5541ed8c053f9558e53e4b86353c427ea53c3664f538d0378538c6ae15382dcac5382151e537d97b95334a8775261157c5221ae8b5200147151c83e9351be297251a9d7ba515d52c150c9518450b0460f50329cd9500b3c2b4fe315494faf070a4f6731104f46e60e4f02423c4ebb23634eb24a024e78e8374d67988a4cceb44f4c7570c34c72cea84c6ce0bd4c5fb0ae4c2ed2744c25c57e4c17dab44c0581404bb2ebe0
  | 6, 8 => 0x623f718662164d6d61e9703961e28dbb61c3901461af845961534b906152fd6560c0382e609d83a960439dfb6033ca036016cbc05fecd8325fd924e85fb6fde45fa51aa95fa419185f1997215ef01b2a5ea783cd5e77b5255e03a7095dcd3ad85db7eb035d85e6e95d4c679d5d06e3665ce473a75ce1bf0e5cce308e5c865a945c36d7405c0f2bf25c0108175bf407675bf0452f5bca40c55b94dce95b0f668c5ae4feb15ad72e8b5abf90015abd08845ab7f3185a6ef1c65a1964a059f7329c59c0120a599242e7595e5af2594e2606594c5df258f770b158ef21d3588eb700586ebe66580fb53357c01030579754e85787d82f577e12ac577b86cb57715f43
  | 6, 9 => 0x6a3262896a13a23269eed86b69ea225669dfb63869c91aec69c608fb698d0c2f698c58f769858d75694de4fa692674bd6920319b692021d2691e276e68d60e9268d4455768d180ae68c5e9e468aa5f78688d45ed6889478668775438686f6762682e14c96805072c67dcaf5867d5126f67bbf1bc67b21269676c9852674d4928671fdf3f66f5d4c366d4d2f866c44bd666bb133666a32e5c664208c6662bd7b8660f5bc465fe8e9e65fb51eb65c9958b65b1934865b1089e6594f8d265868292655e10cb655976f9653ad061645d4c31643fc48863c53abd6395b1f46377ed0663766ec062f4710562e5620762d40d9262c0056862a8bc60626e96a362446dd5
  | 6, 10 => 0x76f70c6476ebca8676e9837376c323a6767716f77635e3e475fbbe2775bd6d9c757e6a6475611ce67534290974dfdeb174833b7173eaa06273c4a1f773a7b608736b022f73630e18734be359733005eb7316c80a727fe3ed72769650724fc8537234ab517220599971e4d2ad7190885570dd6c9770c581d0708c1d5d6ff152ad6fe0af8f6fd0091f6f92c96d6f1ea2956ea210096e9a9d966e9002396e48274d6de4dcac6dd999856db982d56d9be7d06d9b7ad36ca34cf36c84ff456c6f87f76c6f782e6c520ee46c51f2806c26ca016c219fc56c10cd336b8784d76b4d37b46b36c96b6af812b56ae86d616ac923626a6a6b076a6259386a5ef2f76a4e82cf
  | 6, 11 => 0x80078ba97ffc9fb27ff9f8db7fb8fb477fa848b87ec4255a7e8f2c467e7a28e87e360a857ddddbc87dcbe1ef7dc4bb157db5bc987da39ca67d8d6b707d8c64707d3c18587ccc85897cca88e77cad591f7cad49567c8b1e9e7c7c8d4f7c6365397c0e738a7bfea86d7be04e037bdf60187bc333447b9283f47b618eb37b3da10c7b191ce37b18e7787b10d2737af0c72d7ad3bdc97abf87967a911f997a7564b97a38d9cf7a3466c27a260b4f7a19de637a04c1c179ca64a4798ca74e797d2f2d796686a2792fe1c6792d36f3792c581c790fcc1b78ee2b6078e54ab578cf563878a2a6ce788001d47824af4278147fc577e6f97577ccec0c77bb43db770aa113
  | 6, 12 => 0x8adcf7268ad6adf08acfb6788a9281028a8fe9ae8a008c0589f056ad89e73abf89cc97b389c874a889c14ef589bc529d899d5f6189471ae088c5902b88a20f6c887f5fa9881963f687cf74ea87ca789b86f8e09386ee49ea86ed849386b135a986a84802869c57708671f899864e09058620209985e5703e85cea51085505a07852f202d8526985184dc39bf84a49e3684920124845b88b28453ebc9843bd4ea8426ee56841d15f483acf4d283311a81832851d28320c26b82f5710e829619e2827ee24d8243af018227ff86820dda2b81f6ad4781d741f581d69f5c81c2b0bc81549f8a80ddd3b380abcf99809399db807ec4008074c18a805d9e76801b9c88
  | 6, 13 => 0x9572b4e8956c35a19564697995535ec8955267ba94d78f7b94c1be1494be9a6c94b3aab193fd2d4a93f6d7bd93de5da8939c72a99387205f936dfb969337636093173b5d924fe664924c2a67923c5eb5922202d191e870ad91bf0df991b2ef0f919ce035916f441091412ba69108dd3190c1d08090ba4fe19095360d906ac0ad902dcbfa8ff137948fe221ed8f95ef7f8f6a5c6f8eae9daa8e878f0f8e8731c38e7130608e3f7ac88e184d028e03495e8d9be3578d406f6e8d3d197e8d14c11b8cf300d58cb4ff0c8c6da7a48c615af88c5fda0d8c33df348c32698b8c30eaba8c1402508c0218078bf165c88bd362c38b53ba8a8b2aefdc8b225d3c8afd054c
  | 6, 14 => 0xa18363e0a164670aa12ffb98a106df13a0d7fc9ba0d42055a0c99639a0b354209ff071979fd341cf9f933e479f1172df9f0864de9ebbb04d9e81a5e39e7a7c519e1510ae9db788b79d7a3fdd9d59bf379d4921479d4727709d3ca2d59d2f983c9d11484e9d0929dd9cf06f3b9cd626629cc7272c9c8c6f529c6f21de9c5b8cba9c56ae089c4c4a2b9bb4ab1b9b5c9c6e9a8981ed9a0a004399b64c9299b58af7999fe7bc9999a0d0997d9f7d995bcc94993bdbfd98f1d36a98e3564c98dae4f098bc47b198b3bfd59831c5ba982aeafe9814175798101d8c9780420497109229970c960a96e9d2bd96dc18d296ba7eb89686b9bc960b80a8959e892d957a8dac
  | 6, 15 => 0xac4d30d3abdaa3e2abb03f0aab6b2204ab6a21aeab3714a7ab303c00aaae09fcaa1abcb1aa187b12aa13e140a9e39ea7a9a4543aa9862d0aa9783f40a9462b81a9226f5aa87fa504a84ee598a80eb280a802226fa7f06669a7e91833a7d7afe1a75eb3a0a742fea4a70465daa6f93009a6e0e9aea6d707eda6c48ae4a69f33f1a67dfa17a66f8b09a654fddea636d6aea6319f7ca630f48aa61484bda5c28b0ca57d1fdca5304ea8a4edc1afa4e8e757a4e825bca4e4dd69a4be33f9a479261ca3ac037fa3a4acb0a3a3d913a367e476a34fdd95a3368cc4a32ea3bba32d7459a2c9a16ea2b3c66ea26a994aa23ea356a2390c89a22dc980a1a590e4a1997a9f
  | 6, 16 => 0xb67e85eab65d4c10b644fed4b5f5c7c2b5ecfff9b5e2b780b5e09a3eb57fec17b57c3ea9b564f4a2b5642f4bb545393bb526a223b5143711b4eee7b7b4b10ff1b4abbcf4b48a7366b4830305b3ec3847b3d41f09b3ca81ddb3b52233b3b209c1b3af6ee0b31a485ab305b379b2fa1b85b2cab41eb277bcd2b23095bbb207fa7fb194ffe4b1827073b13a7099b0e8cf73b0dec19fb0cb377ab0c3d634b0a7c1b5b07d5c4bb0717212b065cbd7b05d3702b05be8efb059e5b7b0493d5faff47793afaef8bcaf7b5dc2af286676aea942b2ae4d1aefae4a539cadf59f28adc5e35fad8eaf9ead84b5e8ad6018d5ad0cb583ad0c9293acec06b3ace23b4dac831903
  | 6, 17 => 0xc1570373c11dcf80c11a8a54c10578c8c0ae3c63c03a5f9cc022b26dc0067883bfb5baf2bf9e4633bf94dc29bf8e2810bf0c2df5beeed109beec5111bec1868fbec03a40bea0830dbe3ec6eabdb6cc26bdb4a4bcbd629839bd358ca0bce09e1ebcc463c6bcbf8980bc7024fabc671fe7bc4585cdbc3ae2e6bba7bc60bb7d8dedbb724b20bb36063cbb17bb4abb0f72afbb0475a5bab02339ba4f489bba2a1d5aba240f09ba1b872dba0b219bb9cddc46b9c3fe32b9b88c03b9aca26cb99bdf84b96ed3ebb93f4032b8638d6db81a6ae3b8064da0b7c8edd9b7b51f49b7ad09e6b7310097b70a329ab7065085b6dce9aeb6cc30d1b6bbcb3fb6b6cbebb6845a12
  | 6, 18 => 0xcd7f163bcd4d69aecd3a3115cd39c9f0cd19945ccccae7f3cc6e2252cc1044a4cbf4f5b5cbdd5997cbc6b609cbb7d977cb27f900cb269c0bcafd9891caa7c88dca6fabb1ca59868fca52abf7ca210bcaca1ba124ca10c0f8c9fc6f40c9ea7394c9d9d3a6c9b6acf0c93a6d6dc9290f44c9061393c8f6e205c8bc31c7c82a5f18c82194fcc7c19d09c79a72c0c791f98ec71bc42ac7017e15c6e74602c6cbcbf0c6a4dd9cc68bf342c66432ecc6549d4ec5cc6c5ac5876883c50f97f7c4abb28fc4993c01c4913946c4058366c3a66aaec338a4c4c30d3bdec305114ec2d4285cc2a53909c29a9204c2779b01c255268fc23be7adc1c0f827c1a38aa1c1a21ea2
  | 6, 19 => 0xd76592c4d71220f7d70a2004d6fc8340d6d46a7cd68e697bd671f4bfd6563e8fd6284c07d6002c5cd5e24e13d5ccf633d55df707d54fa054d54e1fabd4896ec6d4895efdd43449c7d40eb823d4055a74d3bb75bfd377850fd36907f1d3229a7cd319b6b3d302400dd2ccdcd4d2728c31d2229940d20049f8d1f69b9fd1cf2b62d1c6b230d1c1fb18d13b461fd0ee497bd0e8278dd0ce6c97d0aa9e98d095f729d058c2fdcfd34420cfcbf3eecfc4bc01cfa901b3cfa38227cf9ee855cf151eefcef46153cee61164cec2b9a4cea74543cea1a506ce9f394dce5cfd57ce1e91c9ce11f98bce0cd204ce0aac19ce03a998cdf71ee9cdc2b693cdac338dcd881d97
  | 6, 20 => 0xe16d7a84e11d824ae115f701e109231ee1089502e0e589d6e0de7b6ae0bc8853e05b7550e059f5b9e04683fde0120207dfff5ab8dfa68e42df737354df43e59edecda510de2a5e55de25a374ddc6a0a5dd9154b5dd861a65dd53e30ddd26d774dce55545dcbc07acdcb37b25dc9d42d7dc99b53edc9539afdc881a6bdc01b693dbcafc70dbb2cd62db72e8f3db70e263db59c1c8db2bc58adb2b0033db1c88f3db0bfa2cdb0af32cdae162e6dadb07f9da58f374da36c409da157a7bd9dcb49bd96e14f8d908a030d8b26037d8ab6ce0d898c7efd844b106d828268bd8239297d80a6b6cd8072b60d7f7b22fd7e00117d7d8b559d7d1a5a4d7d09b3dd7907dc3
  | 6, 21 => 0xebe86717ebe2276febd942f1ebbed021ebae415aeb9b53f5eb633606eb4987d9eb3170c3eb06b406eaec09c3eaeab69eeaceef04ea43f6cbea1144bfe9f82cf1e9f422f3e9df7989e99f47b0e98ff635e957d39ae939c8dfe938d6c4e9371a0ce91d4d95e8c12fa2e85c32f1e7fcf376e7d2dccce776b1aae764665ee6f376d0e6f2b535e6d2e278e6c1ee63e6a8d695e6a8545de6a6de37e655b78de61b09ffe5e98068e5307e86e51b972ae5192f25e50174b2e4e4698be4a06e56e479d81ee46cd8a6e449875ae4407304e437a710e42cfe3fe33dc774e33c70e4e330a9abe325ab6ee30acc9ce29a5e7de25303f7e21a3f52e1e46545e1a48a4fe16e694a
  | 6, 22 => 0xf6795090f672c366f65973acf655f61bf6111d78f5e713aef535d4def52bdc59f51867b5f517a149f489cb05f4621271f449afd7f43243c9f42cac1bf3c4f1d7f3be35adf38b728bf338b215f333b5c6f304abbaf2c4d105f2b40e1df25fdc52f238b681f2132860f1cfc6b3f1bb96bbf183b380f17bbc06f1779335f1698e25f13a74a9f137e23bf133bb46f132f5eff11995ebf0a1a1e6f0985d58f087d1edf072b19ef00ddb61efe06fbaefdd3853efd9d39aefcacb4eefa66550ef4cd18bef362d54ef317dcbef08b4aaeedc8d8cedc3eb8deda2a1ffed7f6f3fed7a9ed4ecf68a82ecaf6aebec570ef4ec551490ec4ef7f4ec1de212ec1085feec082218
  | 6, 23 => 0xffe3fa89ff95499cff9461efff66e384ff401c19ff2e3ab3ff279f43fef91c0dfef4b794fedac03ffedab076fed8b612fea0a08bfe96cb13fe909d36fe31e2dcfe23cf04fdbe5669fda8be9bfd5cacb9fd39645cfcc35771fc953c81fc8fe171fbf568c7fbd848e7fbc0baccfaff691bfadaa769fad749dbfaa28371fa3008b4fa1ab8fdf9ff83f0f9fc6be8f9fa532cf9c643b1f99168d0f926e1dcf8f40f06f8b035fcf8a656a9f867be11f8634b04f8292547f806ffa2f7d0dc11f7c91738f7af5776f780f03df77033caf75a3277f74a156bf72b4324f7175675f67ac6d2
  | 7, 0 => 0x2c5545952c4f21532c3561912b7ff88c2b00d0ed29bbdef929014be2289999ce281e720c27bebc3027b9bfe1274159dc266c889d25bdec56251e67732515df972493e57c23f2038022fed1a02200a8ef21c6893b205f4d0c1fe940211fc249c41e69702e1e2551cb1b578f6c1b2ce8521b0173181ad5fb6f1a79258e199f394017aab85b1701e541162c9838162a946a14e17f6b142c985d13622b70117fcf9b0fb522fd0d8b2f160d59fc0a0c7dbc4a0c5ebf740b9f98b20ae759fb0adc48aa09e2bbbd0974d4bb090f78e1090f6918090d6eb408669b7e08417fda079fc0ce078efde60752e6ef06257e5f042f0bce03254368029803a6025ddde9004cc024
  | 7, 1 => 0x5c2e03685c0108175b21c40c5ab570fb599be9b2592eb58e58debd54579c512c5767f31d57661a9f56832b8c564c935655e50f08556b85ef551e732d53b9c92352b9fb645171b7b94f6aa5084f6731104f17adbc4ea7eb694c6898454c67d2ee4c17dab44aa0e6ac47dfadaf47bdfd5c466d415d46261df44490575344686d624428d30543b058e043932059433f0970431efabb431deb01431848924244d74241fd8d2041f6dbaa4188c1e54119170640b192b84043c9fd3fdbc0b638df282536760102361a516834b1055a3414ebf1340a50943326aaa632ab719231c1c2363161aefe30b117c62f96325f2effdbd02ea0c3182e0794482d3640172d2c60c4
  | 7, 2 => 0x858d3dba8508766b84691f6482dce6948215fd6d81f029b78140b06480f7dc4880abcf997f95d5887f482aa17f26f0c77ddddbc87d809bfb7d5c793d7cb1f2f17cab4ef27c8480f57bec58c87afa3a727a260b4f7a04c1c1788001d4770f4e3f764585d575d43412752947177423910d7308fdf9712a8d656f92c96d6f8e2f9b6f367d346df9f35f6d6ab4c46be726d86be43cfb69f3747769676b8f691e276e6894e69f673bdbb866bb13366643e494650d8ca264d14571648bc13a63f4caac63bbb514636bbcda62c36fa262446dd561b03f6d6011f9b35f84236f5f247df25ef517795e2e0e305dd68d6a5cc2a3575c7e0bea5c56672d5c34cd135c2e13b0
  | 7, 3 => 0xb1391e7cb115a250b066581eb0493d5faf59c7e4af19960bae64744fae36bc5dae051815ad5db9eeac6dc52bac6d0390aaecc24aaa213212a9e72701a7d24483a690455ca468a341a45b0436a3a4acb0a385b72da25fa3a0a15a2756a096d74ea05fc2c49fd341cf9ee863539eb86ca49ea754479e13164a9d5a4f729d4bf3ff9b69164899dba3bb990f53ed98e3564c989ce8d7981c81d1974979bd966897d69648baf295d2cc11959813a09546424994c2c697943d07ff941bf36193b7475f9398e02492b47f7092b4184b925b8bc491863ebb91223d358fe463b18f9570a78dd2e6d98d14c11b8c7d293d8c461a4b8bf7695e88a81302887f5fa9859d00c8
  | 7, 4 => 0xe631ca24e5e78604e5514195e540b2cee3d93edde214b9b9e201eb39e1e622f0e109231ee05b7550df6eb873df155b97dec5635dde2a5e55dc94bc9bdc0e4c9adadb07f9d96ae784d946d8ecd8d3f1efd8534a6bd55cb1a2d503f40fd4876499d36f260fd33acc35d1cf2b62d1814d14d100744acfb7b15bce900a5ece7fd506ce6c23d6cd96d6cdcd39c9f0cb3a316ac9ea7394c9c2cb20c9b67325c7c55438c76a4542c6adaa0ac67374c4c4ba6a74c13b0927c079b776c0049087bdd900b0bd299b96bc666fa9baa62ab4ba91efa4b9fc9aa6b9e3b15eb9aca26cb9ac9224b7eab974b6ae09a1b6ad444ab6945b02b693e446b65d4c10b4ae3198b1734439
  | 7, 5 => 0xffae031bfed8b612fe96cb13fe82795bfe66fc6bfdf2ee4ffdde5180fbf04f5dfb17a60ff9818a2df96e2178f93d6d4cf8267fbaf7af5776f75a3277f75132b1f72b4324f62828bdf5ee16f0f414322bf3dbecc8f3d9f264f2c4d105f1e8a254f1bb96bbf12017d5f114d409f0c4dbcff0bec9aaef362d54eefb8f7eeee94432eea19148ee994bf8ee32119ced2257f0ec4ef7f4eba23326eb523aecea902df2ea34135aea290f74e95dcf15e88e01bae7c60b1de6bcd30d
  | 8, 0 => 0xfbf04f5dea902df2e39fa026ceef2316c3e14ac6b98e8086b762f0afb41bdfa3aacb8ff0a78f08149dcd98c6974979bd92b4184b7f5dffb97f26f0c7599be9b2569c8b90564c935634b0cb8f2c356191258c480e21a8620b202fbf561f16380d14e17f6b0d59fc0a09e2bbbd090d6eb4
  | 9, 0 => 0x1f16380d
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaf00af00ffffff00f313f313a0a0a0a033333300f0a0f0a0ccccccffaaaaaa00
  | 0, 1 => 0xf00ff00faaa0aaa0faaafaaaf000f000ececec00aaaaaaaaffff0000cccccccc
  | 0, 2 => 0xf0f0f0f0cccccc00f300f30013131313cf0fcf0fafafafaffa00fa00000000ff
  | 0, 3 => 0xaaaaaa55ffffffcce0a0e0a055555555fcecfceca8a8a8a833333333ffaaffaa
  | 0, 4 => 0x99999999f0f5f0f5aa55aa550f5f0f5faaafaaafecececec5f5f5f5fff00ff00
  | 0, 5 => 0xfcecfccccccccc80f0f0f00f0000fffff0f0f000e0e0e0e08c8c8c8cf1f1f1f1
  | 0, 6 => 0xaaaaaaffc3c3c3c3fcecfca0a5a5a5a5a4a4a4a4aca0aca0f000f0ff50505050
  | 0, 7 => 0xfcecfc00aaaaaa88555555000c4c0c4caaaaaaa00f0f0f0fababababccccccc0
  | 0, 8 => 0xf0f0ff003130313cccccc88afa0afa00555055500ff00ffffaaff00aaaaa0a0
  | 0, 9 => 0x5454545400ff00001f1f1f1ffcfcfcfceaeaeaeaffafffaf1f5f1f5fa5a0a5a0
  | 0, 10 => 0xfcf0fcf0dcdcdcdc40404040ccccccddffccffcccc00cc00ccccccfcf0e0f0e0
  | 0, 11 => 0x555f555fcfcfcfcf0c0c0c0ceca0eca0fffff000ecececa0fff0fff0f0f0f0a0
  | 0, 12 => 0xff0fff0ffefefefe88888888fcccfccccccccc0cb3b3b3b3fafafafaff00f000
  | 0, 13 => 0xf0f1f0f1afafafaafffffff0f0f0f0ff000000f0ffff4040ffff50000f0a0f0a
  | 0, 14 => 0xeeaaee00ffff0f00ffffff0f0f0f0f00ffffec000f0f0f5fc0c0c0c055555f5f
  | 0, 15 => 0xffffcccc00550055ffff0c0c0000000fffffcc00ff03ff0357575757ffffaf00
  | 1, 0 => 0x5050505aaaaa8a8aa00aa0011111111ffa0ffa0f3f3f3f30f0f0e0e0e0e0e0e
  | 1, 1 => 0x55505550ffffaaaa04040404ffff4444ffffaa000f000f0000f000f0aaaaafaf
  | 1, 2 => 0xff0cff0cff00aa00cccc0c0cf0a0f000ff0aff0a50005000eeeeeeeeffff0f0f
  | 1, 3 => 0xfffff000f00f0f0a0a0ffaaffa0ffffa0a0ec00ec00bbbbbbbbfffafffa
  | 1, 4 => 0xaeaeaeaeff00fff000ff00f0ff50ff505500550015151515000000aacccc8c8c
  | 1, 5 => 0xfffffa00ffeeffee03030303005f005f0000f0fffffff0f000000f0fffffffaa
  | 1, 6 => 0xf0f0f0c0f0f0f1f1efefefef0f0e0f0eafaaafaaaaaaaaa800000055ffffffa0
  | 1, 7 => 0xdcccdcccfffffaaaaaaaa0005c5c5c5cff05ff05000f000feeaaeeaa55555050
  | 1, 8 => 0xfff0ffa0ffecffec0a0a0a0afca8fca80f0f0fff0f0f1f1fcc00ccfffafafaaa
  | 1, 9 => 0x5f505f5055555550cccccceeffff5500a3a3a3a30f0f0f0ac8c8c8c8acacacac
  | 1, 10 => 0xfafafa00ff00ffaaff33ff00a0afa0afaaaaabab33333330f1f5f1f55555555f
  | 1, 11 => 0xaafaaafaa8a0a8a0333333220f1f0f1f0050005005000500f0f0e0e033330303
  | 1, 12 => 0x55ffff00ff0fcecececeafafa0a0f0f0f0e050555055aaabaaab55555454
  | 1, 13 => 0x54505450aaaaaaafcccccccfffa8ffa85d5d5d5da0a0a0aa0e0a0e0accccdcdc
  | 1, 14 => 0x115511555f555f5544444444ff0fff00f4f4f4f4ff11ff1100fa00fa0000aaff
  | 1, 15 => 0x55545554515151510f0f0a0a5f5f5050fffff0a0f5f0f5f0f0f0f0f5a0a0afaf
  | 2, 0 => 0xfffefffefffcfffc30303030ffffeeeeffaaf0a0faaafa00aaa8aaa8abafabaf
  | 2, 1 => 0x11001100005050fffffcfc22222222fefafefafffffefe00aa00aafaf0faf0
  | 2, 2 => 0xf2f2f2f2cccccfcf030f030fffffecec8f8f8f8fcccfcccffffffafafffffffa
  | 2, 3 => 0xffcfffcf00005555ffff0055ffffafafffff5050ffff05050000030332323232
  | 2, 4 => 0xffffe0e0fcfcfc00babababaffff0303aaaa0a0a0000050500000033aa0aaa0a
  | 2, 5 => 0xffffffee00ff00aaeee0eee0fcfcececaf0faf0f00001111f8f8f8f8f0faf0fa
  | 2, 6 => 0xffe0ffe0ccddccddffffcfcffffffffc050f050f00050005eeeeeecc07070707
  | 2, 7 => 0x30003ffff11118a8a8a8affff00f010101010fffffaf0fcfcfccceeeee0e0
  | 2, 8 => 0xcdcdcdcdffff0a0afafafaf0eeeeee00ffff00aa01010101ffff000f
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x602810c040001980802003
  | 4, 0, 0 => 0x102014104030741000401020381040306c041a403008001940c05c02004010581410404854081440304c1012408820081040483c100e40303410044030301604403008020a403008100a40480810074
  | 4, 0, 1 => 0xc05c000340488050274030883a0a404898102540483c1004403058142440483c1023404854440440306c040a403030102140306c041c403008140341005c101f406820081040f008100040100414104
  | 4, 0, 2 => 0x4880103340488010324030c4100440d80814104030081004406020421040300810304030bc040a4030085c0a4100b4100a403020142440b8204a2c4100ac02044030203824403030081440488054294
  | 4, 0, 3 => 0x102008104048806c39403008700a40488054274048806c1c403008101240402848104100ac08034030081037407820142c403074101c4048806c1a40303044044030d4040a404880681940300838194
  | 4, 0, 4 => 0x30200824403008103d4030300204404808102540e8201410403008143c403008103b4010206e1040102832104048804e3a406088081040306c04044030082c00418820081040306c1424410020682c4
  | 4, 0, 5 => 0x306c04004030088a0a40488044444060040810406020081040483c101c40308010344048300204401020001040302832244030200843404820684242085c020a40300810404030fc040a403008103e4
  | 4, 0, 6 => 0x3028483c4048204a3a40302000244030201449404880104841002014474048806c044048800a0440300814464030082c1c40304410044
  | 5, 0, 0 => 0x48802e54052824a6520e0e9412200b94414a060c05c020a5048809850052824402804029412200402892a060b808100a510008100416282440260401140c200b8209ea08020e8844e504880980a26a824404c25811412200401c08a062505c10125
  | 5, 0, 1 => 0x488014241e2824405e0217540c172e02008a5b1005c10305030342e080228182e310402940c200b96814a0003008100a40496418081da880b00805041412200b8288ca091015c101250b82024421628243008000e9412200b958aaa200b85838105
  | 5, 0, 2 => 0x4880cc2a32a8244064020e9412203082068a000303410044048a8101c212818120805091412203182874a091005c44625031841052022818c017041014b6200b82008a090406874425048802e3802282440172f8654402b0401020a200b82034105
  | 5, 0, 3 => 0x4880100a3928182e0c0410141220331c434a2028020142c5048802e700ca824406f04029412200b820dca6d03008100a5101b0100a35a9a84017040c14d2200b82038a09100200868510020144d16281840040c8e940c670b85814a200b94414105
  | 5, 0, 4 => 0x305c18220528800408050414400c1101058a2011010742c5030808a0a1d28802e210c8b140c203602008a7610020243a50486c040a2129d44008051d141208108e884a0606020243a51005c10231628802e08108414e6200b88808a09101306c0a5
  | 5, 0, 5 => 0x100ac100a3e281840160e0e94f6200401074a091005c021c5031e82e08052880040a0c8b140c200b8ec32a0910130e2795048804c0a0ca8602e160504140c090102008a200b820602c53c08010121d2880100e1d0b140c173b82014a0630808100a5
  | 5, 0, 6 => 0xc008100a082824408202051412200401052a0610020343a5048802e08222824401304049412200b84832a091005c103952d880c208022824400805205412080520084a1e03008100a53f88056080228182e08001f94fa200b82038a063385c101c5
  | 5, 0, 7 => 0x488010791d2824401704221412080221c84a090b8210c4251005c021c0828600408428b1412080e0e884a060b820a4125048604c0842a8802e080e041410041d10858a060c05c00195048802e1a422818402a040714b20c0403858a064185c14195
  | 5, 0, 8 => 0x1005c101227281840170e00d42e082901020a8c1005c1030545880100a1d2824400a0c9a1412200408514a090b8204a7e504880104402282424191d109412200901032a092c8301040504880440a1d28182e080e225440171582806a090b90032425
  | 5, 0, 9 => 0x305c10304928244091021755202004028e8a090b8211e42503080106e1d2818402b040ed4121b0b82884a092c830440a5470802e000ca82440080217540c200d80814a0910020088d50c05c101c082818ce1704029412200b80414a0610020423a5
  | 5, 0, 10 => 0x32600408052818301704039412970b82008a960b820141050320c56080528183016050e940c17040c084a091006c041a5048802e950e2820243a21139440170082820a0601250100a50324c2e080528243008429a1412200b8209ea060483044045
  | 5, 0, 11 => 0x10020088a162818302a0402940c1b0102014a064e830100a5032702e08052a6c402b0402942e22051089ca061005c703b50305c449a052824400a2697540c200402900a094c04410045048802e5a052818301b01029412200ba6428a060480814195
  | 5, 0, 12 => 0x3080100443a81840170421940c200407074a1e0c05c100050488060191d2824100a12109430170082820a09101902e4052d8802e080928602e08050414100a1d10820a0910280143a510020143a4fa85c04080504140c9e0402874a0910178245d5
  | 5, 0, 13 => 0x30ac180802281830170500d4122004048d0a062c030100a50305c100a52a81840120c8e9412a40b82146a091002008a25050647442162a0c2e080204142e310402820a0001020141040488008191d28244064090e940c200b90032a200b8206ea15
  | 5, 0, 14 => 0x4a54143a21288010041d139412221501084a0910188143a5100ac100a54a81840170423d412202282874a061006c2e0a504880d808022aa04008000e940c180407074a0910130540450494c2e5218282440085381140c082901074a065305c100a5
  | 5, 0, 15 => 0x485c10003f282440160e0e9440170404858a200402874ab50488036170d28192c08050e940c170602042a0910088144d5048802e3b0ca818c2080210940c174a02014aaa100ac1040503080020a1d281840172281140c200402874a2013020142c5
  | 5, 1, 0 => 0x4880987110a8195c02040294000606020428060b820a43b504880e20456a8243008038e940c201582080a0655030100450312810121d28241808052b140c180d85c14a091006c041c53d88010121d282440501102940c1b0b80814a203602008105
  | 5, 1, 1 => 0x1005c100058a820243a210b1440080901058a0620808100a53d8802e22052880c80a1d0b140c200402848a000306c040a4048602e000ca8183008050e940c170401158a0910244343a558080560802281840580401140c020402874aaf10020143a5
  | 5, 1, 2 => 0x48210a3a3f2824400c0408540c020402848a091002014b450b888144216282440170e00d412201501028a5b10020083a504880101c402824100a2690941220042ccd0a061005c10b251002014681628190608020e9412204108808a063005c101c5
  | 5, 1, 3 => 0x3b0802e080e28184095050e940c205b82008a09102d8100a503080442a0228244008370e9412201582076aaa15820144250305c18080e282440175a8a5412200d80814a090b820464250319c2c0a1d281840170b0c1412533094808a060c02014245
  | 5, 1, 4 => 0x488098711ca82418080e2e940c175c82038a090b821704251005c10b3162825062b0402941217040c084a0904038744253385c100a0828802e080704140c0d0b82000a092c8301021510058143a08282444041d109440171101020a090b88432425
  | 5, 1, 5 => 0x48802e085e28244091148e944008180e858a091006c2e1c503238180802282440220e829550170602000a065d85c100a50305c1012212880540805041440170706458a060c05c2c045368ac180805282440171c0ed412200402900a094b85c10125
  | 5, 1, 6 => 0x3e880101c1d2818ce080e0e940c200b82c14abe1005c10bd50b82008420828802e080227d40c170600414a060c0081004503080b00a0ca96d06170402942e08109089ca200b828282c50b8201489082824401711265412670407114a2004010742c5
  | 5, 1, 7 => 0x488018040a2818180805011412200205074a200407074105048802e790ca9641808020b142e040c90858a061030010045048802ebf0e282440174889d412200411074a0610020144d51005c140308282440120c8e941220040e474a06100ac08195
  | 5, 1, 8 => 0x10070323a1628182e0860829412530b94824a0910130e24f50488010a740282440220222940c090102000a091005c108f51005c020a35a824401b0b829412203205c42a091002038245030802e0811a81840610b01140c170402848a0604148243a5
  | 5, 1, 9 => 0x305c2c0a3f28184017042e140c670402874a061005c1030503080100e1d2824402a052b540c182802014a0910004143a510020243a27282440172281140c201101074aa60b820141050305c445205281840171086540006040284886d100ac10045
  | 5, 1, 10 => 0x4b18182202282440950e0e940c0204028fca20008287410504880241962a82440580401144008050e820a0649820143a504880104f1d2819881704029412170417c84aaa1002014c3504880100a61282526080522940c200b80408a061005c10045
  | 5, 1, 11 => 0xf0805608022818300205065440640b81058a09100a122655030602e08022824407105051412201402008a09130203842503020083a2128182e020401155e200b82008a060c05c1030504a5c10041d2818100a1d22542e080d10858a091002014245
  | 5, 1, 12 => 0x488010a71d296c4008090e943008050e820a060b82014435030802e5a0228000c0204011012200b82190a7b1005c102152d8802e0820280012200b89d012c70602014a0610028063a5048802e382028242e0838109412c60ba6814aaa100ac2c0a5
  | 5, 1, 13 => 0x488010c8022824401713a1140c200402994a061005c2c125048816e0802296c40171102942e081090858a091019992045458802e080928182e080e1f943008428e858a091005c2c30510130540a16281818080204140c201582042a091005c44125
  | 5, 1, 14 => 0x485c1012212b3040080e0e9440170b01020a0929948083a50b830101c082808100a210b1550200b80032a0910140101c50305c103b2128244c0805109412200b82196a6d100ac14195030602e1c0ca82440280e065412200102060a0910020384d5
  | 5, 1, 15 => 0x30442e080e2824401750049412201581032a09100214ec55348802e0818282440170582944008090e858a090b830020a504880b00a0ca8182e08051f940c200bb3414a060b830440453005c100a082abc406104011554201582038a061005c105f5
  | 5, 2, 0 => 0x18040a0ca05c18010504140c2b0414808a170602014105030802e0867282440c00401140c580414814a0904028d042504880500a0ca82440020e0654ec670b82014a00030304404404880100a26a8182e020506540c200b820e0a090404808425
  | 5, 2, 1 => 0x30802e0a69282440d10402940c200b821a0a09100a0ca845049282e0803aa382e0800109482170402820a09060201cba5030602e081ba82440170408d412203085808a061005c701c5048802e0867a82430580421540c830b81032acc10020143a5
  | 5, 2, 2 => 0x48802e01022824401d040714da20158e014a060b820a421503030101c1d282440b5148e9440110401058a090408c744250305c3a08052824409d0404940c201302014a0c04028081050bae4100a082818980204029412200b88432a062505c100a5
  | 5, 2, 3 => 0x33820143a0828802e0818041412200b821a6a0615808100a50496418220228000c1d040290ec200407074a20040498a2c52d8813a0805285c10c10504140c200b82024a7d1005c100450319c2e08022aa012020421540c200b01074a061016010005
  | 5, 2, 4 => 0x3020243a212819062b04011412200b821a8a0610020240450485c141421285c101c51841412970404874a200b8040810504820083a2128182e08201094122011028baa200b82008105030604c0805288010b31d0b141208180e884a0630020143a5
  | 5, 2, 5 => 0x3030100a1d2819ac170402940c200b81006a9b100ac100450b8880842272819aa170500d40c171126808a5b100ac10045048802e5a0228182e130402940c2004028d0a0910028063a5030602e0809296c40580402940c170401112a200b8c0322c5
  | 5, 2, 6 => 0x3080040800282440170b049412200b829b0a095205c1092503081ae080229d84008050e940c410402874a180b82008105048802e390ca82440400c8e94122604214fca061005c2c3b50305c440a2128244008430e94120c0401020a09100ac10215
  | 5, 2, 7 => 0x488098c902285c100a5184141217040ec84a5b1005c10215048802e9502281830170b00140cb90402874a091005d101950485c441a21282438191d1094f0200402874a064185c2c0a51005c38190828183008051a140caa0102014a091002014ca5
  | 5, 2, 8 => 0x4880100a6e28182e080536d40c670b82832aa80b820a40050306004080028244008023694da2b0414814a0929948243a5030340408052819060204029412200423c74a091005c6c0a504880360a1d2818121104011412200102024a0910364440a5
  | 5, 2, 9 => 0x302038a31d281818080531540c200b829baa2014020142c510008101c16281840170505140c170094814a0910098101c50407074422728184008020e9412201b0295aa0610020603a510184100408280012201b029012200401114a0910188083a5
  | 5, 2, 10 => 0x1005d9a0a0828241808022b1412200b8219ca060685c101c504880a022022825b2080510940c170437c14a091006c1424510184081916282440086f0e941220110109aa092c830108f541830100a162a3840170b001412200b93c32aa80303010045
  | 5, 2, 11 => 0x48802e0a6928602e0a0c841412203207074a20110a8142c53d8802e2202285c10853f0b14da201582076a09260a8144250302404160528183008020e9560060602008acc1005c103052d8802e080e282440171c071412202f070baa1704028fc105
  | 5, 2, 12 => 0x302014a31d2818ce2b0402943017040dc20a06100ac100e510008100a16282440260402940c6704028e8a0910088243a504880101c3429b4120c0403940c201588808a061005c441a50308038191d28244008640e940c8e0102014a091005c10e05
  | 5, 2, 13 => 0x305c0408002824402a040c140c830b82014a7d1005c10125100341004162818ce1704049412200d80808a0610058243a50b8201c421628244016020e9412202c02000a8b10020243a50488010e21d281840170b10142e220210858a091005c10e15
  | 5, 2, 14 => 0x302404080e2818c0170401144008050e9cea200b82024105030ac1004212819cc170402940006010200080910394145d5030ac100a44a8442e080504140c180b82076a062c020144251502014421628244008720e940c207182014a060b970100a5
  | 5, 2, 15 => 0x3020143a3f28242e083c909412200b81006a200b848322c51005c10391628802e3805041412204899500a0910020088053d880101c1d28244008053a5412200bba014a0910020425d503081b2080528244008051a141208090e884a09418ac10045
  | 5, 3, 0 => 0x40707442162824402a0e0654b6830b82008a091035c100451005c08141628182e0c04011412205004874a091006ca00a50483010235d2818404c15029412200d06474a060b83010305048802e161da9cc401711029412180b8204aa090b88814425
  | 5, 3, 1 => 0x488010eb1d282430170b00140006060200880c0402874105030802e08752b582e0805041412200102878a0910130e23053b0802e08022880440a1d0b140c170408484a061005c160450306014191d28244008388854ec670402874a091000810005
  | 5, 3, 2 => 0x30241a080228802e010528540c202c11414a090c00810005033b02e080d282440210c8e940c4a0402874a060c05c103d50483010045d28182eb90401142e082907020a09250200e3a5048802e95092818120204029412200408c74a0910130541a5
  | 5, 3, 3 => 0x48802e0a6ea8182208050e9412590602046a0601020141050305c44520228802e08278b14da060602008a0910021703a50499c100445281840171701141220040c074a0910208141450482024c52128183017040f9412200d85c08a200b80414005
  | 5, 3, 4 => 0x4860360242a8184017041e540c201c02874a094c008108550485c601921282440710d2b5412530b94842a094b85c101c504a60180807282440175f8c140c200bbb414a0610020243a50305c101c4929f44008020e940c670401074a091002166045
  | 5, 3, 5 => 0x1005c101c7828183008090e940c200401186a09100200824558024180802281830170410140c610602008a170094814105032e43a0805288010041d041412200b821dea091002832805030802e22052824402a32a11412590602060a061005c10ee5
  | 5, 3, 6 => 0x3080b01605285c10302113941220158201caa80b820004250499c100a3a29b4560805109412206c82038a090782014ba504b182e9a022824402b1101141220020650ea0910070323a5000242e0812a0182608050e9412203881028a2002064742c5
  | 5, 3, 7 => 0x2d8802e22022818fe0204029412207182014a064185c100e503080101262a819e4170402941220040d10ea060b8041442504880982a0e28244016090e9412200536074a06100ac2c04503020a41c1d28182e08053c540c170428c60a09100e4323a5
  | 5, 3, 8 => 0x4185c100a0828242e910d109412200417c74a067a020143a504880c81718282440f3040c140c200b91438a091582008425048802e8f0ca880101c1d139412201502024a092c02014425048802e380728244095020e9412200102080a200b82076105
  | 5, 3, 9 => 0x4880e21c56a824301b0ba15412200401086a2004068742c50488010124028602e0800041412610206484a064e05c103b5048802e567aa81840170b08540c670506474a061005c60195049641e08052824500805109412020407084a0d0b82014105
  | 5, 3, 10 => 0x48801419122aa0401722801412170408484a091005c160450305c180809282440711cab540c1704029eea092c830105f50488010701d288014191d04140c1704010fca0910130540a503080b0080e282440087b0e94122032a1074a2015020382c5
  | 5, 3, 11 => 0x1006c040a162aa040580400140c180105814a781005c1012510030102116288010211d0b142e0c0401020a0910130e21252d880101c1d298410042113940c180b81032a761005c1012504881226526a819d8170402941220040109aa09110a814425
  | 5, 3, 12 => 0x308010043a28182e08052b1412200b821f0a090102014105368241808022ac0402b0402940c202c02014a6d1002014c3503080103b1d28244017170114000c04010208200b821d41055508056080228244058228294f6200b82060a090c0210a245
  | 5, 3, 13 => 0x488104220529f44008090e940c670404874a091005cc4145030442e080228184028040294fe180b82000a0610008101c5030802e910d28244057040c1412203218408a091005dda0a50b8206042162818402b04011412670404914a06103e4100a5
  | 5, 3, 14 => 0x1005c104008282440fa040c14da201585814a09100a814145030602e160e28244017043b94b6200402874a090b83c100a504880700a1d28183008000e940c200b95014a061005ca20a510020148016281840610206540c0d0402874a0641820143a5
  | 5, 3, 15 => 0x10020088716282440080230d4000907820148061018c143a5049641808092818302b04011440170500006a200404874105030602e080d281840171c011412170906484a090b8207242504820803a212aa040170b0014000608820088060c160100a5
  | 5, 4, 0 => 0x30802e08372824440a1d109440171102820a09100088a0a510048323a162819381704101412170422084a060b828327e503080442a0528242e040a10942e080e10820a200b820389f50306004080e2819f6020402940c200b82042a0910088085d5
  | 5, 4, 1 => 0xb82024422728244008093f540c090602042a5906020382c50305c44042128184008051c941808052e858a09100ac2c0455401804080528244017043f140c9b0602008a0606020083a54708010001d285c3819210b141220050649aa09101602c0a5
  | 5, 4, 2 => 0x316404080528244095090e940c830b85808a6d100ac101c500018041605219c100a450b1554201582832a091005c10ff50488010fe1d2824401711865440170423c58a200d85c142c53b08010041d2818121b010294f6203082008a060b8082c0a5
  | 5, 4, 3 => 0x30802e080e282440170b085412200b8c032a0910038323a504881b22202285c020a21041518200407074a6104010842c50306004080528242e082790940c610882008a092c84410045048802e450e2ac00c020402941220042cc74a200b8ac020a5
  | 5, 4, 4 => 0x480810853f2880100a120b140c170414860a0910160101c50488014141d28184c08051f940c170602076a061005c24195030802e081ca8184008200e940c024882014a09101902e125030802e010e2819060204011412200bae032a091000814465
  | 5, 4, 5 => 0x4880540a2ea8184022050e9440640b87058a0902064744250305d72080029b4402b04029440170206420a09100a0101c5030802e084428244017040d15060c0401058a0604070744250305c04080e281840170205155e200b82038a094b820383a5
  | 5, 4, 6 => 0x4880b00805282440081d8e94da181582014a20110a8082c504880441a1d2824400859b1540d020b82014a061005c020a50488011011d296c82170402940009100206880003008101c4048802e08802a304008050e944017040c09ca082902874105
  | 5, 4, 7 => 0x9103e4100a50488010043a29ec40170404940d030b82014a200b91414105
  | 6, 0, 0 => 0x1005d2208020b1800060c05c100a5000244028040294000910008101c5030802e08052118000604028744250485c100a21295800060b808100a5048802e0864811812200b82034ad6000252e08050e944008050e9142c60488098170e06580009100ac1004504a4454080510983c200b8ac100a6
  | 6, 0, 1 => 0x2440086481140c671005c100a6101982e08050b181208050e884ba61002014851d0b1812200b82024196030241808050118401704029462c60305c180805041812200b97814ad60f01840170407180009101840819500080c817050b14000941830100a58202440d9040298da061005c100a6
  | 6, 0, 2 => 0x550244017042e1813031005c100a60016c40170401140c202f020143a63f824401711011812200badc100a6550244017040c1812203205c141c6830802e08050b180caa100ac100a6048802e221502981220050660a3a6048802e08051ad812203305d920a6000190617040114000003008100a4
  | 6, 0, 3 => 0x244022150294122011020143a603080c21704029812200b808100a636818301704029800090b8210a7e50488010a7050e991c09101902e0a60488050080521180c200b82838196048809861040118fe091005c100e604928401704049812200b92c101c604880100a2eb15812200b82008146
  | 6, 0, 4 => 0x488010710531582e080510a122c6030242e080e28d80c200b88810046048802e16050118401704028206b6104202e08050b1812530b948143a60316440170403980c8e1005c1419604c1c401704029950200b8201410603024ce08050e980c091005c1030604b18401711011960091005c100a6
  | 6, 0, 5 => 0x4880c20829011812203005c1040604880100a1d041800200b8581410500024a652050e940c170402800426101302e080d0b1800090b8880842504b1c401704029812980b82014426048802e5c04011812200685c1004604882161704029812200b804100a600024400204029614091005c100a6
  | 6, 0, 6 => 0x8682440170401180c200b8200810604860100a1d10980009100341004503060c21704029830200b820141063f8242e08021098da091005c2c0a604964100a1d1098401704028fc2c6000242e0807109412531005c1021604880100a860e98121715020144262c8802e080504195e203085c100a6
  | 6, 0, 7 => 0x802e08180b1440174882014106048802e0805439830200b828322c60488014191d3158000915020144251005c0208050418122030821920462c8802e0a0c8b181217040481442603081222a0402980c090c05c100460494c404c0b811954091005c38196048802e2b050659200910020243a6
  | 6, 0, 8 => 0x48802e0a0d065812200b82038ad610020240a1d0b18122006020243a604880c2170b02980c200b8206e0a60305c56082902980c091005c38196048802e0c0410183c060c05c100a604c184017044058fe0910020383a6048802e08200e98129104028744263d8802e0805071812206005c100a6
  | 6, 0, 9 => 0x24401702051400200b820381050488010040c8e98122030808100a6048802e0c11029812200b888143a6048802e080543d91c091005c1030655024406104011812200b82072ad60b820141c210b181217040707442600024401709065400091005c10395000244008200e9412200b82038b86
  | 6, 0, 10 => 0x30802e16050e98000910088143a504880981704049840110b820142c6540184008050e98da091005c101c6048802e081182980c09101841004600024401704221516200b820143a6048802e080e211800090407074425888244017040118a6200b820082c6880184017040298ea061005c100a6
  | 6, 0, 11 => 0x48802e08052b58000610058143a500024401700829412202f020383a6820242e0805109812200b82080a96048802f1204029800061005c44045048802e080217580c981005c100a60022c4008050e9412671005c101c6000802e1c0c8b1520090b82014426049e8401704029812200407074876
  | 6, 0, 12 => 0x8a02440170401180c090b820147e6101842e08020b180c1810020143a655024301704215812200b82014b86550244017041c180c7f1005c10046031644008050e981220040281c3a600018ce1704029412200b820151360001840170403940c200b820147c604a0c40170506580c200b8a8100a6
  | 6, 0, 13 => 0x48802e080e22580006100a8100a50488010121d31580c200b820240a64702440170e065812670b82014ba6048802e08072e9812200b820e2306048802e08290498404c0b820382c600024400802175536090b82014426048802e0805455812170402874426048802e91052b5812200b82024076
  | 6, 0, 14 => 0xf0244017040718b6200b820149f6049641808050398400c04028742c6000802e0105041412200b8201484600024100a1d10940c090c05c14196032603017040298b6200b8ac100a6030812208050e98002030820082c5000802e0805041412200bc58100a60002440170413d40c200b82832106
  | 6, 0, 15 => 0x48802e040c8e9812202f020143a60001840170500d40c206b85c100a6030802e080e0e9812200b82015186048822e1705065812671005c100a60482014041d109800060b82008425048802e080e22984017040280810604880100a1d21d80c200b82014b160485c180805041800060b82014895
  | 6, 1, 0 => 0x4881ca08050e9a34091005c100a60001840080e0e9554091005c1012604964401711011812200b82015196030802e1605001812200b82060926048802e040cc158da200b8201410688824406104011954901005c100a6000602e080504141220488a8101c61005c14040c8b1936091005c08196
  | 6, 1, 1 => 0x485c100a6290980c091005c1012604860401b010299545b1005c100a604a6040020402980c1704148141c603240401704029a22091005c14196101302e91050b1812670402874426048802e0818109800180b8210a2c504964ce17040298000910010323a504964401704039812170402884a96
  | 6, 1, 2 => 0x4984100a1d109a380910020143a6048809808020e9840610b82014106048813c08050e981218100a8100a604880360204029812204e830100a60485c100a00109812204e820143a60488098173886980d041005c100a68d8244017040c1954090b8208042604964402a04029812200b889340a6
  | 6, 1, 3 => 0x48602e0802109840610b828322c604881222a04029812590b8200842604880c20838811812200b958101c6540182e0c0402981208050e88489600024404c38869400cc1005c101c510020143a628b1812590b82014896048802e080204180c9b1005c100a600024a6172901140c200b820143a6
  | 6, 1, 4 => 0x4880100a1d2e980c2004028083a6048802e2a04071812200b820242960485d22080210981220258a8100a6000802e08090b140c0906020143a6048801052020e9812200b8206e0a6048802e080d0e9812981005c101c604880100a022298000610020143a5048802e080529583c200b82014106
  | 6, 1, 5 => 0x8e824401704029812200b820241c603060821704029812202605c441a60485c101c211f9812660b820144260002440080d0e94ec0910020143a6032384017040018121810020383a604880981704405812531005c14ad6030602e08050e98122048820148060496440080e0e980cae0c05c100a6
  | 6, 1, 6 => 0x319c4008050e9812590602014ba62d8802e08050719500910020143a6048802eb50402980c200b82014a960488010120c8e9812200b958100a64702440170404984017040dc141060488122080e0e9a20091005c100a63a8244017040298da0610020143a6000183008050e940009100a8101c5
  | 6, 1, 7 => 0x32a84017041018122004028751e6030802e0805285812981005c100a60496440170423d8400d0b820142c6418802e08050b1812200d85c040a65401840170401180c200b82014c562da38401704029812204b020143a6048802e0c04085812200b858143a6048802e08108e9812203082008426
  | 6, 1, 8 => 0x3080c208050e98122001020143a6049644008050e9812200b820245d6048802e08051f1812ae10008100a6048802e2a04029800091003010215000244016050e94000910020423a555024400c040118fe091005c10306049284008090e9812200b88814196550244008020e9812181006c2e0a6
  | 6, 1, 9 => 0x48802e08090298a6202605c142c60316440170401180c1715820144260485c100a211f98122026028323a6030244008020e9800061005c2c04504880981738871800060b830101c500024401b010294121810020143a6048802e08022b18124c0b820344260488036170402980c200b820143b6
  | 6, 1, 10 => 0x4c7c4017040298000910130e21c5048802e0838849812531005c440460f0184008050e9812200b82014806048812208050e9920091005c101c6030802e080e0f5812200b8283210604a0c4008020e980c181005c1004604b18401704011812203005c101c600024402a04029560061005c10046
  | 6, 1, 11 => 0x4ab84017040718401704010742c6000244008052014b6091005c101c60486040080509180c170414814106000242e0802109412170402880426030802e9104011812200102014246048802e08052c58da091005c100e60494cce1704029a08091005c101c6000242e08181094b6200b82014bd6
  | 6, 1, 12 => 0x48802e5e040118002006020082c5048802e16050018002004010742c5048802e120c8e9812200b82039056550244017040ed8122015020148460002440170500d40c203305c100a6048802e080221d812206b85c100a604820240a1d109812200b820383a6048809608050e98401706020082c6
  | 6, 1, 13 => 0x48802e0809109812200402a403a604c18401704069812200bae4101c6049642e0c040718000910048323a50485c1808052e980c170602014046030802e08050f5812203305c101a604880101c180e9800091005c80195030244017040ed80caa0b820144260002440080221d4000910020383a5
  | 6, 1, 14 => 0x181808050114ea0610020143a6000182eb904029412202605c104065401840170506591c091003010046470244008020e98fe091018410046000242e1c0c90940c200b82015216030241a170402980c094185c100a6048809871052b581220308a8100a604aec40170402980c200b820143e6
  | 6, 1, 15 => 0x319c2e08050e981218100081004600024401b0b829412200b82015226030802e08051f98122026020243a604880442a040118125310020383a6368182e0c040299540910028323a60499c2e080522980c202605c101a600024b20c0407141220261c414046000241808052e940c090c05c10006
  | 6, 2, 0 => 0x1005c101c210b1812170401084896048802e0a070658122004010745d6048809817041e58000933820148a503024400a0c8e98124c0b82038426048802e0811ae98126710020383a6049842e0802109812200402a463a63e8802e08050e9800091005c108f5048802e080e2a5920090402874426
  | 6, 2, 1 => 0x31842e0c040298001704070844e50001840170401141220040480e3a6030802e080510184017040287410604a9040170407180009308200842504880100a180e98007d10020143a500018ce08050e9412200402a263a6000184017040c1412200402874ad604880981711029800091005cc4045
  | 6, 2, 2 => 0x4a0c2e0c040118122004029083a600080100a1d0414401705064742c6048802e08022e981220041c4083a6030242e0c04011812200b82110a96030802e080530d80c2004048143a6030602e08051f9800060b82038a35048802e08050918122004148243a604880c2080221d8122030820383a6
  | 6, 2, 3 => 0x8014191d0b14125906020140464802440174a82980c8e0b82014426048604050040298122004070748a6920244017040298000604830100450485c14040c909812200b888a40a6368244008050e980009100201424504881e61704071812200b828328760488098613882980c170402838426
  | 6, 2, 4 => 0x4880cc1704071800061005c3819504880a091040298124c0ba44144265402440170401180009101902e1c51005c4408050b18122048820144d6030802e2b0b0298000941830100450496440170408d812200b97814196048802e08538e98da061005c10046000183017040114126710020143a6
  | 6, 2, 5 => 0x3fa40401704029813061005c101c610130100a1d0b1812200ba54143a604880c208050e99540910020243a604a4c4008050e98da092c830100a6000244008538e9412200b8885404604881881704029812a41005c100a604a60401704039812200bc9414196552404008050e98122005070323a6
  | 6, 2, 6 => 0x550242e080e10980c9010020143a60485c560805109812181005c1030604880100a1d225812200b820421960002440170b01151c0910364100a63f82440170404980c209305c100a604964ce08050e9812591005c10306049644008070e991c0910028323a603164402b040298122001020147e6
  | 6, 2, 7 => 0x4820143a629098000910254143a503080981704071a4e091005c100a6030244008090e9812200b88814146048802e9d050658b21704028842c658024401704011812200401074426000244022150114122011020083a603080c21704011812200b808100460496440170401182e0805010844e6
  | 6, 2, 8 => 0x244002040115548b1005c100a60485c10df05109813280b82014426048802e91040c180c090b820384260494c2e5205071812610b828324260f0244008050e9812202605c081961005c100a000418121810008141961005c100a082858301704028842c655024401711029812200b820383d6
  | 6, 2, 9 => 0x1005c10121d0b1812200b820387e604880cc1704029800090b82024425000802e080539d4122004071ea3a6048825208050e98121704028344268682440170410182e9104028842c6032a840170b02983c061005c10046030244017110298125930830100a6048802e080510d800061018410045
  | 6, 2, 10 => 0x48801012148e98c21704028844e60486040170e0658002004048742c536824c01704029800060b820147e50496440170e065812202b85c101c6048802e0a0cae980c200b82808196048802e0805135812200b92c10046048802e080921d8007b1005c101c504880c8170501180c200b8ac101c6
  | 6, 2, 11 => 0x24405004029400200b888142c5550802e2b04029812200ba44381960488010120e0e98da061005c141960001830170506540c202605d220a604881f417040718001704070842c500024400805135400091012c10045048802e08050f5800091005c34195048802e5e04049812200b940100a6
  | 6, 2, 12 => 0x30802e08051d1812205a820143a6048802e22020e9812200b822560a6048802e08054a9800091005c10235368242e0c040298122004029ea3a6470244008090e9812202605c101a6888244017041018ea0910020143a604a0c2e0805109950091005c141960005c180805041412200b82015216
  | 6, 2, 13 => 0x4880c8610b8298fe200b8201400682024402a04029812200b828331e6470242e080e109812202605cbc0a603060981704029812200b8201c3a6002a8402b0402940caa1005c101c6030802e2b04029812202605d221a6048802e08051f9812200402914c5604964406104011812200b83044046
  | 6, 2, 14 => 0x4ab8402a0402980009100304404503080100a000e980c203085c14196048802e0205065812591005c105f6000244022020e9412200885c101c604a604008050e9a38091005c10126868242e0805109800091005c421950305c100a2104180c200402874c56540182e0829029954091005c08196
  | 6, 2, 15 => 0x3080560805011800091000814195048802e08022b580c8e1005c2c0a6030802e0805069812209605c100a6000244017042e140c091005c081963f8244008020e9800091005c103050488010121d17580009100201c3a5540243017042158122015020143a6030802e16050718f6200b82014046
  | 6, 3, 0 => 0x4880100a1d2018122005066183a60b8201404210b1936090b8200842604a60b20c04029812170401074426048802f2d040299200910020383a61005c100a438b1812200b82014c36048801012050e980c180b8ac100a600018401704049412202605c10216049642e0c04039812831005c08196
  | 6, 3, 1 => 0x48802e080221180009040107442554018401704001800200b82008105048809802040298125333820143a60494c4017040c1840172f020142c68a0244017110298da06100ac100a600024b20c040394124a1005c100a60485c100a214b98131f10020143a6048801071090e9812180b80810856
  | 6, 3, 2 => 0x2440170e0654f6203085c100a60499c401704011800200b810322c5048802e08290858400805070742c60488018080e0e9812200b888e20a65f16c401704029812200b8ac2c0a6048802e1d0402980c1706020143a6888242e0805109800090c0081085536824401704011812200ba44ca846
  | 6, 3, 3 => 0x302440580402980caa0c05c100a69781840170402981259100ac100a6030604017040018000910088e20a5048809871050e980c091005c2c1c604880bc08020e9812200b8706019600024401d040294da061005c700a6000181808050e940c831005c100a6550244017040698ec200b820143a6
  | 6, 3, 4 => 0x4880ae61040298c21704028842c6048802e082010980c09100ac10046101302e08020b180c8e1005c101c6031842217040298302001020142c6000182e082907140c091005c101a6001d84008050e94121810098100a604880c008050e9812209305c100a6048802e08054c1812203085c10306
  | 6, 3, 5 => 0x499c100a1d2298b60910020143a6048802e224d011812200b84c100a6048809817040e5812202605d221c6048802e1c0ca1182e0805109122c604860401704049a080910020143a6048802e08022258122004048744260496440170404980d0d1005c100a647024401702065812202605c101c6
  | 6, 3, 6 => 0x48802e2b04071812200b820153260494c404c0b86980c200bcc4100a604880100a828e9812200ba4410126048802e220510981220042cc143a686824401704069812200b820088a693824402a040299360910020143a60f024401704011954091005c10216000802e080e139412ae10020143a6
  | 6, 3, 7 => 0x48802e08054cd80c1706020140060485c14191d109813061005c100e6000802e080d0b15540910008100a604881222a040118000910020088a50c0802e080e0b1812200b82860196030244017040858b2200b820382c61005c100a5d0b1812200b82832ad60326c40170401180c200b820083a6
  | 6, 3, 8 => 0x48802e0a0ca11800090506474425000802e0a0c8414401748820382c603024400204029a68061005c100a603444401704029812200b821921c600024401732a1141220330a8100a6048817208050e98125906020143a6000184008020e941253101841004604880c2170e065812181002014686
  | 6, 3, 9 => 0x488098170413d812200b82833186048802e080536d812671005c141960302430170b029812171102014426048801a02040298128310008100a64702440580402980c200b858141060485c100a213c58da091005c1419604880540805135a6a091005c100a60488098174882980c170414814046
  | 6, 3, 10 => 0x1005c0408050b1812201305c100a60b820143a21139812202f028323a604930100a1d109800200b820422c504880100a1d3f5812200b95810306048802e08183d5812202605c960a6368182e082902980c8e0c05c100a6101302e0805041812200b82014746480244095050e98005b1005c101c5
  | 6, 3, 11 => 0x418802e08020b18002001020142c5000184017040ed4000910098100a5048802e086f829812591005c1c19600020143a21139412200b858141c604880100a000e9812203085c14196550244008200e98122004071463a604880180805315812200b820149f60302430020402984008050e8842c6
  | 6, 3, 12 => 0x55024401704221800091005c10125049644008020e980c610b820a40a6048802e91151958122033130e20a6048802e2a040118122015820140461005c5608050418fe0910020243a6048802f3604029812200b88808196048801a1704071812200b978145d63fa404008050e9812981005c10046
  | 6, 3, 13 => 0x24402a040114fe091005c440a60485c10121d109812200b8202404686824401704071800060c05c10005030802e080e041813371005c100a600024405e05175412203205c143a6048802e08090c1800060685c100a5000190617040294fe090b82038426048802e08091958121810020083a6
  | 6, 3, 14 => 0x2d8802e08050118000910190143a504881222a05065800090b82080425540244017040018122048820083a6101842e08051398da061005c103b6048802e08051a18da09100ac100a603024301704071812200b820141460494c404c0b87191c0910008100a6030802e0a0c8e9800091024454655
  | 6, 3, 15 => 0x499c401704049812591005c1101604c184008050e980c091005c020a6030802e220402980c209c85c100a61005c101c180b18000910020146850494c4017040498122033020143a600018400a0c8e9412200bce0100a60002410121d10940009100202404504b184017110298122004029463a6
  | 6, 4, 0 => 0x4880101c0c8e9812202605ce2046000182e0c0401140c2026020143a6049644017040ed812202f020243a697824401704029812ae10140100a655024100a1d10980c203605c100a6000242e2205109554200b82014106048802e0838885812200b970100a63682440171c029950060b82014426
  | 6, 4, 1 => 0x4820143a21425920091005c100460485c100a0710980c200b8041410604880c0170401180c09040287442604880c21704049812202605c1484604b98401704029a22091005c101c6030242e02040298a6200b820382c6000244008388854122084020143a6030802e0805041a748b1005c100a6
  | 6, 4, 2 => 0x30805608050e98122004028747e6048802e080e17580c20040287474603025061704011a08091005c100460001812020402941220044ac143a62d880c21704029812200b820153b60488098080d0e98fe200b8ac100a600024404c388114000003030100443d8802e08050e9812981018410046
  | 6, 4, 3 => 0x48802e91328e9812200b820083a6031fc401704071812ae1005c10046048802e080922980c200b82800196002304017040714007b10020143a52d8244017040118401704028602c6048802e0c040c18122026178143a604a60401705065812200b820603a61005c100a568b1a78090b82014426
  | 6, 4, 4 => 0x18401704101412200b82024856000244008180e9412200b8204242604860400a0c8e981217040290e426030802e08090e9812200b8200905604964400a0c8e9812202b820143a6101842e080e0b1800091005c1c1950b820143a210b1812200b8a814196030602e0805041a380910020243a6
  | 6, 4, 5 => 0x4880981704039a68091005c100a604880ae1704379812980c05c10856000184008090e9412172f0201442600024401705051412202605c440461005c100a420b180008050e8842c500024402a050654000910244ca3a5048802e1205065812200b820720a6000244008020e94122004028803a6
  | 6, 4, 6 => 0x1840171102941220260a8100a6000242e040c9094124a10020143a6048802e0844029812080507074426000182e080e109440170402838106338802e08050b1812200b85814106048802e080e13d812200bae410046049642e0c04011812206ca44100a6540184017228298122048828323a6
  | 6, 4, 7 => 0x8a0244017040298122008820143a654018405804029812200b87033056048802e22290118122026244540a60494c4008020e98401705070322c6048802e1c0c8e9812202605c38f5600024b20c0401151c090402874426470802e080504180caa10020143a60005c1052050414405e04028742c6
  | 6, 4, 8 => 0x4880100a02175812a41005c103061005c1004210b18401711020082c6048802eb5040498401704029122c600024401c0c8e94124c0b820084260486004080510980c200b820140e6048802e080e2498126710020083a62c8802e08070b1812200b82008a9604880100a9e8e9812174e82014426
  | 6, 4, 9 => 0x49644008090e9812202605c108660488098080e0e9a36091005c101c604880c20c04011812205c874100a6031fc3017040298122030820083a6048802e080513d812591005c104061005c100a450b18001704010844e5048802e08054fda7c091005c100a648024401705065812980885c100a6
  | 6, 4, 10 => 0x55024401711011950061005c2c0a6049642e080e109936091005c14196048802608050e9812170402884ba60305c100a02109812200b828323a6048802e22020518409115020142c6048802e080e04180c200b8201487600024a617290714121810020243a6a002440170402983c200b82014006
  | 6, 4, 11 => 0x305c1052050e980c1715830100a6458244008050e98000910028323a504cdc402a040298fe091005c10216048812208090e980c200b978100a60488010041d229812591005c440a6000242e080d109554091005c100e6048602e080e109812200b82014a26368244017040ed812200bb64100a6
  | 6, 4, 12 => 0x302440170403995409100a8100a603080100a0e0e9812202605c540a6030244016050e9812174882038426048827217040298122004148383a6368182e0805109812200506474ad60002440640b811412200b82014f160002440d904029412200b8201541603024401711011812200b82146306
  | 6, 4, 13 => 0x8d82440170402980caa3005c100a604c1840170401180c8e10020143a63f8244002040298000604148143a504880d81704029a84090b8201442604bc8401704029812180b8210a3a60488014040c8e9812203305d22656540242e0805109812203305c100460001840170206540c093385c100a6
  | 6, 4, 14 => 0x485c04080510980c202605c10046048802e010504180c1810008100a6000242e081090966a0910020143a6048809891050e9800090c0210a3a5550242e080210980c200ba74100a60485c100a21479812200b8206055603024402a040298401704028744e600024404c150294122026020143a6
  | 6, 4, 15 => 0x48801007050e9812200402874746030802f4304029800200b888082c554018401704071930200b820142c60488098710506980c090b82008426101b02e0805041920091005c101260499c400a0c8e9812530b94814046030242e08052258002004028744e5048802e0a0caa580c610b82014426
  | 6, 5, 0 => 0xc080100a1d0b1812200b82800196030802e5804029954091005c801962c880100a1d0b1800200b8201c2c50302440170500d8401715020142c6048802e71052b5954091005c1086604a0c2e08021099540910020383a6000240408051094122015820143a6048802e0a0cb1580caa0b830100a6
  | 6, 5, 1 => 0x488010c9050e980c591005c101c6000805408050b140c200b82014ba6000244071052b54401704048142c6048802e0c0404980c0910020383a60001840170b0714007b1005c10045048802e08053dd812200b820243a604880c20a0c8e980c200b8ac10046048802e08021f9812180b82014106
  | 6, 5, 2 => 0x540244017228298000910020243a5048802e08180658b6200b820143a60486040170206580006100ac1004504880100a0d0e9800061005c101a510244100a1d0b1812591005c0819604880bc0a1d17580c17041481400603082881704029812202b85c10046030604017040718000610160100a5
  | 6, 5, 3 => 0x1005c18080e0b18401704070742c60016c4008050e9550061005c100a6048802e910206591c09100a8100a6868244017042198122004048083a6000242e080e109412533085ca40a6a28244008050e9812203318410046030802e91040718001704010842c5048801012180e98122004048ca3a6
  | 6, 5, 4 => 0x80101c1d0b1412200b82014ac654024405804029a28091005c44046030802e080547980c200badc100a636824401704101812203305c1419604880981705415812531005c104066602440170407180c200b820146b6048802e080e21d8122004028746860485c101c18109812ae101302e0a6
  | 6, 5, 5 => 0x4a0c4008050e98126710020243a6048802e2238811812200885c1004604b18401704029954090b8283242658018401704029812200402875096030802e0204029920200b82014a960001840170408551c090b82008426048802e5e04071812200bd18100a60494c4008090e980caa1005c10046
  | 6, 5, 6 => 0x486040580402991c0910020383a63f824100a1d10980c8e0b830100a60320c40170401180c200b804100a600018400204029678091005c100a63f8802e0805041812200b82024c560494c401711029954092c830100a6030802e1605011950060c05c100a60305c1808050718122006820143a6
  | 6, 5, 7 => 0x3681840170b029812200b821663a60485c100a1810980c090c020143a60001830170b0294125310130143a60485c100a569098122030820243a69d02440170402981220261c4141c6868244008050e995c200b820142c603080100a1d041812591005c101a600024402238811400091004410045
  | 6, 5, 8 => 0x48802e5e040298000910021663a504880101c1d1758122004028523a6030802e2b05065812200b828327e65402440170b029812610b82038426048604002040719f60910008100a6030602e020402980c590c05c100a6048802e080521d812202605c34196000244008093155200910020083a6
  | 6, 5, 9 => 0x2c85c1808050b18da090b820144261002014041d0b18122006020083a64d8244008020e980c180ba44100a60485c100a421098122014244100a60488010121d229800170402884105000802e080527d41220308200819603081801704029812200b820388f600018300204029412170407084896
  | 6, 5, 10 => 0x30242e0c04071812180b8210a7e60499c2e08051098001705064842c5030802e080e0c1800091005c08195048802e0a2006580c203085c2c0a604964401704085812200b8224a0a6048802e2202109800061005c101c510030100a020b1800091005c6019554024400204029936091003010046
  | 6, 5, 11 => 0x323840170401195409101902e0a6000182e08290114125910008100a6048809817040c181220110a8100a604978100a1d109a220910020143a6368802e2b040298a62004028742c6001641808050b1412200b82038ba604880240a0c8e981220041c4383a60302440170b01181220040490a3a6
  | 6, 5, 12 => 0x49642e080710991c090b82832426001b4402b040294da061005c101c60001830170407140caa1005c14196049641808050718981704028842c6049842e08051098122048888540a68e024401704029812202605c1004633880100a1d0b18121810008100a604880c21104011812170507032426
  | 6, 5, 13 => 0x48804c08051f9812200b960100a610184100a1d0b180c7f10020143a6000802e08021394122048828745d604880049104029812200bd0c100a60485c440802109812200b820148f647024b20c04029950091005c101c604a0c4002040118401704071462c6002a0401704001412202605d22046
  | 6, 5, 14 => 0x488050170402980c203085c101c6048802e0204071812591005c101c60305c100a1d109812200b82014ba60b820141c21139800091005c2c1c52c8802e08020b1812205a820243a604a5c2e08050e9812200b8ac10046030802e08050c180c200b82014ad6048802e08290c1800061005c020a5
  | 6, 5, 15 => 0x4880c217020659200910028323a604a0c2e0c040299f6091005c100a604880101c1d10997c091005c100a600024405804029430200b820082c6
  | 7, 0, 0 => 0x2430200b82014c0004880100a1d10980006101842e0805300012200b808100a600024b2200b82014c000002440170b02940000048802e0810a80154091005c100465502440170402880e00048802e0805479812200b820143a21380150091005c100a60002440174882038c003681840170402980000030602e0805280000091005c101a5
  | 7, 0, 1 => 0x48802e080507032e090c080c21704029c1259101842e0805380012200b820383060000012200b82038a00000802e08020b1412200ba44100a42380012200b92c100a636824b2200b82014e000f018401704029800091005d220805300012831005c100460000012200102014a092c8802e0805011c0009101302e0a0cb0000c091005c10046
  | 7, 0, 2 => 0x40170402820a00048802e083881180c09101302e0805380012203085c101c6000242e08050e884c00048802e08050c1800091005c100a56b2a812202605c100a70001812200b82832c003f8244008050e980009298802e080e300154091005c141960488098170402834e7f048802e08050e9c12203085d22080538011c091005c10046
  | 7, 0, 3 => 0x4a6030200b82014e00101302e08050b180009101842e0805302530591005c100a70002440170507032c0004880bc08050e980c091005c5608053c3412202605c100a70494c40170402808e000499c401704029800001005c1419162800000910020e2045048802e5e0402874e0036824401704029800091005c100a42300000090402874425
  | 7, 0, 4 => 0xc200402874a091005c105205071c000910244540805300012200b82038f560002441290b82014c00030802e08050e981253101842e08053a3812202605c100a7048802e911502014e000f024401704029812202605c100a0e380012200b820084260002440171102008c00048802e0805225800092c8802e080730011c091005c14196
  | 7, 0, 5 => 0x4ab840174882014e003f824401704011800092c880100a1d300000091005c100e588aa812200b82014e00048802e2a0402980c091005c100a0e38000c200b820140068202440174882014e0000024401711011400094c0802e0805302430200b820143a704ab830200b82014e092c8802e08050e9d54091005c100a0e3c3554091005c100a7
  | 7, 0, 6 => 0x1220261c414a004802440170402980009101302e71053000000910020383a5000000c170602014a094c080c21704029c00200b820141c16300012200b830101c60002440170407074c00000242e08021094000910244100a1d300012200b828330c60000012201502014a00048802e0809029812200ba44100a1d3800121810020143a6
  | 7, 0, 7 => 0x48802e083882838e0000018401704011413062c8802e08053800122004028ca3a60000012200402874a091005c180805011c12200b82014041d380012200b820150565502440170402884e091005c100a328e9c009b048802e0805300012200b820143a6000255c200b82014c002d824401704029a228e048802e0805380208091005c100a6
  | 7, 0, 8 => 0x4880c2170602014e09101842e08050e9c00092605c100a213000126710020143a60002440170402952c000494c4008050e98000004964180805281812200b820141070499c40170402874e00000242e0a0c909412203305d2208053824a6200b820143a700024400c0402808c00048802eb904029800092c85c1808053000122004028083a6
  | 7, 0, 9 => 0x2440080521474c000002440640b829400091005d22080230244017040290a3a7000244008050e914c000486040170401191c091005c100a21380012591005c10046048802e08050e914e091005c100a0e109c000910184100a1d3000001704028844e5002a812200b82080c090c0802e08051f9c00091005c101c51b000401704028842c6
  | 7, 0, 10 => 0x24b2200b82832c0004880ae17040298fe091005c100a0e3800007b1005c100a50001840171582014c00048802e08051f980009101302e080d3000121704028850960001812170402884c0004882101704029800091005c101c0cb0000c202605c100a6002a812170402884c0004c1840170402980009101982e0805300000061005c14195
  | 7, 0, 11 => 0x488098174882014e00470242e080510980006550802e080530001217040283842604860404c0b82014e091005c100a02065c1259101302e0805380012200ba44141960002440080902874c000005c100a210b140000048802e9132a80000091005c100450000012200b82060a0004860401705065812200b820240a1d382440663085c100a7
  | 7, 0, 12 => 0x2440170414838c004582440170402980000048802e0a0caaa812181005c100a755024b2200b82014e00048801808050e995006048802e0805380000091018410045048802e0c0402874e0004880981704071812203085c100a0cb80012203085c100460024012200402874c90048802e08050e9c0000048802e1c0ca80012531005c10046
  | 7, 0, 13 => 0x48802e08050e98ae09101302e0805011c0c091005d220805380012202605d220a60000012180b8210aa09101302e08052b5c0009101302e080530000c8e1005c100a6000000c170414814aaa048802e9104029c0c090c0802e0805380012200b8280819603024b2200b82014e00030802e080507180006048802e1605302440610885c100a7
  | 7, 0, 14 => 0xb6200b82014a0910130c21704029d1c090c0802e0805380000091005c1012547024b2200b82014e001005d2208050b1812591005c100a0e38000c091005c101c6048802e082902808e0004880c21705065800181005c100a16300012200402874c565423812200b82014e002c8802e08050b1800aa048802e080e300012200b8ac100a6
  | 7, 0, 15 => 0x1812180b82014c000494c404c0b8298010d048802e080530000c200b820141060023812200b82038c003f8242e0805109812203085c10c90539b554091005c100a755024a6200b82014e06048802e0805011c0009100342e0805300012831005c100a604880c2170414814eaa048802e0805011c00001005c101c162a3812200ba44100a7
  | 7, 1, 0 => 0x550244017040290ae1e03024401704029c0111048802e08053000a6200b820142c60000012200602008a0004880100a0c8e9800000488010041d280012200b820e21c60302440610b82014e001005c100a020b1800091005c1808023024401704028323a70026c12200b82008c00048802e08020e995409101842e080539b40c091005c100a7
  | 7, 1, 1 => 0x3f82430200b82014e7f04964401704029c00000488014191d280012200b828330560002440170506474c0004880107105011800200b820148516344412203085c100a7000000c170402884a8e04880c21704029c12200b820e20a02380012200b8203842600080c2170402858c00031fc40170402991c09298802e08053824a6200b820141c7
  | 7, 1, 2 => 0x2440170404874c003f82440170407195409101802e08053800121748820144260002440082902874c00048602e0805109812200b820a40a1d380012590b820144260002440170402820c0000024a617290294000910130100a1d30244017040280842704880c217041c414e092c8802e0805039c00091005c4408053024404c0b820143a7
  | 7, 1, 3 => 0x3f82440170402808e00031644017040298000604880100a1d300000061005c2c0a50000116200b82014a00550244008050e980c091005c100a1d380000091005c440a5002a00c200b82014c00000242e080e109400091005c10040cb2a812200b830100a75502440170402874e00000244008090e940000048802e0820282440610b82014427
  | 7, 1, 4 => 0x5402430200b82014e091005c180805071c000010020143a162824401704028383a78223812200b82014e000485c100a02109800091005c100a43b000401706020142c6000802e08050e858c00000242e0805109400061005d22080532a812200b82014a9704c18404c0b82014e092c8802e08052e9c1220331302e080538000c181005c100a6
  | 7, 1, 5 => 0x24404c0b82008c092c8802e9104029c00090c080040805300012200ba74100a6048802e08050e8bae00470244008050e9812181005c0408053824b2181005c100a70000012200b81032a0004880100a0e0e980000030802e080e281812200b820140074702440170602014e8e048802e08050e9cfe09101842e0805380012200b978100a6
  | 7, 1, 6 => 0x90c0802e080e300012591005c101c60002440170402974c00030802e08050118000910020e20a1d30000c090b830100a60002440170414808c0000018401704029412200b820e20a1d38001217040288489604880c217040290ee0004880100a1d175812181005d220805380012610b82014426
  | 8, 0, 0 => 0x24401705065412200b82014196000244017040114000910020143a5048802e0c04029812200b820143a6048802e0805215812203085c100a60494c401704029812200b82014046048802e0805195800091005c100a500024401704071412200ba44100a604860401704029812591005c100a6
  | 8, 0, 1 => 0x18401704029400090b820144253f824401704029812200b82014426048802e083882991c091005c100a6048802e0805071800200b820142c503024401704029954091005c100a6048802e0829029812202605c100a6
  | 9, 0, 0 => 0x91005c100a5
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 31
  | 4 => 40
  | 5 => 49
  | 6 => 58
  | 7 => 67
  | 8 => 58
  | 9 => 49
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 32 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 9 0) :: stateWires n (ids >>> 9)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x1c01c004ffffe466fffff233600006e645df5c0cdf1071fb928828fcc830c30018
  | 0, 1 => 0xe27e08490c00db9b3e9befdf9c41c1080a20a08000c30db9f3ffc0022544147820
  | 0, 2 => 0xe38e3ff2510504003f83f2112bbeb819bbe7bc80d8e38fb9ffe83e211000006e64
  | 0, 3 => 0x1861800c7ffffe6ee8828fcc9cf3c9183e20e3f7200001b99177d70fbffcdffefd
  | 0, 4 => 0x459474d1f1cf1ff98664602143be3811b1871b73f51051f993ffff2337fc1f9089
  | 0, 5 => 0xe20e3c5051051e0838e382300001ffeede38e08c051051f9900000d041cf3cffe7
  | 0, 6 => 0x1861b73e5f3dfe0ef8838fdc80820ee670000373200001b9938838fdc9c71c1180
  | 0, 7 => 0xe20e08400c30da0e39e792306000000001861b73e0e38e006c71c7dcff44147820
  | 0, 8 => 0x1c71f73f8ef8e046e8828f0403803ee6d0590408180f81bddbf9bf213230c06e74
  | 0, 9 => 0xe38e08c000f80044977d70337c71c7fe4ba6bbf3e7f3fffbfd77d703360800ee65
  | 0, 10 => 0xe38e3ff271c71e6828828200144147820fe0ffc54d105040028828fcc9c41c7ee4
  | 0, 11 => 0xe7fe48c9df3dfe0ec0000000144147e64fffe08c951051f993fe3fffdbc71c7fe4
  | 0, 12 => 0xfe7fc84dfdf7dfff00000d041c41c78a0a20a08002efafbfffefbefff9fc1c1080
  | 0, 13 => 0xe39e3ff30e38fb9ffffffffffc71c7fe4000037327ffd0444bfff8232438c38019
  | 0, 14 => 0xba6b880c7ff8e046fffff233638e3801bfffa08890e38e006e8828f041cf3f918b
  | 0, 15 => 0xfffa3c9900c80040bffc0022400000000fffa08897f3fe426fffff2337ffe3811b
  | 1, 0 => 0x41040018c301b9d0600600108b288183fe0fff76ffffffffc71c6003430c30018
  | 1, 1 => 0xe78e48c0fff8dbdf800000001fff41112fff1808d0e00e00240600dec830c3ee7d
  | 1, 2 => 0xfe0fc844ff00c002288000001c41c1080fe6fc84cf10704202e9aefcf9ffe3811b
  | 1, 3 => 0x1f736ff00e00278e00dec9fcdffefdfff037bb51050400177d7dfffffdffffd
  | 1, 4 => 0x1861b73e7f07ffbb407c0deedff1f9189e60e4840a2ca2060c0000dcc944006820
  | 1, 5 => 0xffff88cd7f37ffbf471c7003603e00112000e3f727fff1ffd800070013ffffffff
  | 1, 6 => 0xe38e3cd071c73ff96f9effcfe38c380191c61f73e8c30db9f000000001ffffffff
  | 1, 7 => 0xe20e3c507fffdfff861800021c71c1180fe1fc84580380004ae9aefcf9cf3c1182
  | 1, 8 => 0xff8ffff6ff07ffbb461860031c41c7ee41c71f73f8e3ae026e8828fcc9f7df7ffc
  | 1, 9 => 0xff8fc8c4f3cf2460e8828fcc9fffc91931c71f73f8e38e006e8828f04000006e64
  | 1, 10 => 0xfbef88cc7f07ffbb7ffff233600e06e761861f73eaefae1f7f9e79ffcfcf3c9183
  | 1, 11 => 0x19e1b7be00001b99177d70fbe3be3811b018000800200200078e28fec8bbe3811b
  | 1, 12 => 0xe7f72ff07e4226e9aef07038e06e76e38e3ff271cf0460861c6dcfdcf3c1182
  | 1, 13 => 0xe38e08c00c30db9f28828f041fc1ffeede79e48c180001b99061860031441c78a0
  | 1, 14 => 0x459440c1ffcfe462e88282001fcff909be38e3ff27fcfe462c0780dee800036e6c
  | 1, 15 => 0xe78e48c0f3cf2460c71c60035fffc1192fffe3ffb73c73ff978e38ffc80003ee6d
  | 2, 0 => 0xffeffffeffc7fffb506100f89fff77f7efe6e3f7a7d37c42606006dcd838e3ee7f
  | 2, 1 => 0x1900081000704203fff8ffec30c3065cfbefbffe7fffdfff80180dce9f71f7fec
  | 2, 2 => 0xfbefbffe5105fe0a471c70037fff47f761c71f41dd13d1e0cbfffefffdffffffff
  | 2, 3 => 0xfe7ffc5d800724207ffc00225ffe3ef7ffffe08c97ff82044c00070012b3cb07dc
  | 2, 4 => 0xfffa3fbb71c7046016796dff9ffe3811b1861800c00002000400000c8830c30018
  | 2, 5 => 0xffffffff80f81bddae82efcd9c7147f641c71c00d8002202078e38ffc9c7dc7ff4
  | 2, 6 => 0xfe0fff76d1cd1e48bffeff277ffffffff0470400980080000ae9aef07038e3801b
  | 2, 7 => 0x7000097ffa2064c6186d071ffe06f76418400c07fffdfffb8e38f34174d47e74
  | 2, 8 => 0x530d3e08fffc60235f7df7ffcba6b880c7ff81bdd810410007ffe00112
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfc0fd1007ffff9803403447bfa19a660050c50300686699802bcebf3ffb1db6600
  | 0, 1 => 0xd03d111fec66d980363b6cc79a01a2200fffff3006c76d98f3ffc088015e75f820
  | 0, 2 => 0xd3cd3fe0579d7800340344400000001dfac3ad01ffe7ff98ff60364400000019ff
  | 0, 3 => 0xd8edbfe1ffffff8834334cc004e2499c3ffffff106c76d988143140fbff9dfe63c
  | 0, 4 => 0x8828b0f1e9ee9ff0f6c7677865e6599ffd8fdb31fffffff880bccb33fff81fa200
  | 0, 5 => 0xffffff10579d780034f34cc7e001fbbffd3cd330069e69f802b0ebc041a79a7fc3
  | 0, 6 => 0xd8edbfffc1841e07fffffcc01e9bee603f4df73007e67f9803403477fe060019c0
  | 0, 7 => 0xfffff3006c76d98809c4900005e659820d8edb3001619600ff63b6cc7f5e75f800
  | 0, 8 => 0x2c32cce000000077ebcebc041f99fe60027124ce181f8177fff3bfcc01b1da6600
  | 0, 9 => 0x27124ce001f811000b0cb03ffffffffe0dbedbf1e7e7ff98fcbccb33ffe99ee600
  | 0, 10 => 0xffcfffe0579d7e7800c0030015e75f9e3ff3ffd10560568002bcebf3c1a79a7e00
  | 0, 11 => 0x27324cffd79d7e0fcb0cb0041f99fe600fffd33007ffff9803ff3fff81a79a6600
  | 0, 12 => 0xfc3fd11fffffffff220a2c041fe7ffa20af3af010686699f7f6fb6fff9f81a2200
  | 0, 13 => 0xd3cd3fe1fe7ff98f3ffffff81a79a7fff00000ce07ff817003ffc088005845803c
  | 0, 14 => 0xfceff3007ff971003ffffcc7e58658000fffff3001619667fe0c20f0004e2599ff
  | 0, 15 => 0xfffafe1001880670fffcb88400000003ffffaf2007e07e887c9c4933bfffffe600
  | 1, 0 => 0x24124001ec76d988360364400000001c3fccff30069e69ff7cb0cb00785865803c
  | 1, 1 => 0x27024ce07ffed98f090490001ffe4dc00fffdb3001601600000f00bb81b1dfe63f
  | 1, 2 => 0xfc3fd1107e06c8802bccb8041a19a6600fc2fd11e000000003fffffc79ffe5c43f
  | 1, 3 => 0x2ccfffe01600034f34cc01f9dfe600fffd33007e07e880363b6cfffffdffffc
  | 1, 4 => 0xfcfff31e7e07eef000fc0bb81fe1fbbc02402400012092070c000000795e75e020
  | 1, 5 => 0xfffdb3007fffff8f00000003e066019ff000d1dfffffe9ff00000b007fffffe63c
  | 1, 6 => 0xd3cd3f0069e69ff0ffffffc7e5865803cfceff31e6c76d988000003387ffffe600
  | 1, 7 => 0xaf3afc107ffed98f363b4cc005e6599e0fc1fd1018018000fff3bfcc784e2019c0
  | 1, 8 => 0xffcff3007fffff88020820079f9dfe6202c32ccff9619607feb02b73ffb7db663c
  | 1, 9 => 0x2f02cce0138926702bcebf079ffe4c400d0cd330f9619600f22ca2f041f9ffe620
  | 1, 10 => 0xdbedb3007e07e88f3f33f4c01a1fa663fd8edb31fa86281f034f74ff864e2499ff
  | 1, 11 => 0xdbedbffe6c66d980143140c38586581ff03000ce01201200034f34fc00a180041f
  | 1, 12 => 0x24cfffe07e88febcebf079f9fa6600d3cd3f0001880670f63b6cc7e4e2499c0
  | 1, 13 => 0x27024ce06c76d98febcebf07ff9dfe6202f32ccf1e866998f0b08b00795e75f9e0
  | 1, 14 => 0x3100ce197896670c9c493001f87fa200f7df7fe07e07e8f0c0f80bbf8001b3bff
  | 1, 15 => 0x27124ce001800670cb0c200785e6019c0fffd33007be7bff034f34ff87a19fe63f
  | 2, 0 => 0xfffffffe7ffffff8143140f81fffffe3cfced33006c76d980363b6cc41b1fb663f
  | 2, 1 => 0xe1800006703ffffffc0a18a061cffeffffe7fffffff003808879b79b7fc0
  | 2, 2 => 0xd3cd3fee579d7e0fc00c0007ffffffe20ac3af01fd79d7e0fffff6fff9fffffffc
  | 2, 3 => 0xff3ffd1f80012670fffc0bb87ffffe63ffff02ee07ff93100c0000003ea18a07dc
  | 2, 4 => 0xfffd3f007ffff980363b6cff9ffe0441fd8e0a21e00012000c000003bfb05b223c
  | 2, 5 => 0xffffff1e01f8110f3ff3ffc01fffffe20fc3fd11f80000070f6fb6ffc1a7da7ffc
  | 2, 6 => 0xffcfff00579d7e78fffebf87fffffffe02432401f80080000ffffffc404824801f
  | 2, 7 => 0xffff81170e20a2c079ffe05dc0000000e07ffedff03fffffc41fffa7e00
  | 2, 8 => 0x579d7e08fffc28879b7db7fc0fffff3007ff8110f000000007ffe0443f
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 33 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 33 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 327 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 327 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 327 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 327 then wireAt i else 0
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
  | 3 => 1
  | 4 => 106
  | 5 => 1428
  | 6 => 2595
  | 7 => 531
  | 8 => 5
  | _ => 0
def CH : Nat → Nat → Nat
  | 3, 0 => 0x2074b380
  | 4, 0 => 0x9e78807b9d94ff389bc820439b38949d99d7ec309660f099916385809161d1649061bfc98d1656148a760737823c7121823c3a207ebc11ee7be6d6ab7877c1de77f303de768fd57b740fcce771ebcf906e1c7f5d6b8dde306b8cd492650bd434608bae2560345d8b5b55294857e653d557c2fb0856112f5b5331aaac4eb9332f4e3afdcb49d231fd40c68d0d3e018787399c0bc9364de3722f666ba22a65fd992a175fd629ff0e432902b30327f9915427ba853d2672c95926159d1024e2af56204919981e489d4d1d227503197c4edc155df16814290a17108ef07f0fee8bf20efe9cb607f32198075d088e063fd31202fa3c1d0274d1460210741f015b7824
  | 4, 1 => 0xfe6236c8faa528fef8f21d53f5da515ff287a565f19959deee2a4511ee05296dea974939e61069b7e24d29dbe0d48726dfd4536dd8887a98d82ddc4bd507fa5bcc17f078cbc80e6dcbc3b28ecb18e150c9f27b20c5e4b402c46bb662c42a1ad2c1fc036fbd14a46abcb9e5f0bb65e202b96077dfb90555e8b598c601b277bcd2b202b22bb1a213f8b0129045af302c23a8acf841a56a54d2a5433a00a30ef2a4a09699fd9f336b9a
  | 5, 0 => 0xc720a420c6807dd0c5ebf740c245bbf0c0f47ce0bf82eda0b947e510b4ff1a10b4927490b2702210acb96920a88ffb80a7492340a36c2be09f9af1a09e6ca8409e5864709d43ae409698431093d2c4009312cdc08f047f808e055f808beeedb0873633a08669b7e085c7aaa08417fda07c971e7076c0b9e06424c3f060ef45305f368e905e7149c05c44d3e05971c6204f8de7604c3ce2f04a559e1044692d80433164b041b712c03ed8f7203ebc5eb033350e502ff9af502e3b84b02bf67a6027f6a79025ddde90251589d022a06d201eff6e701e69cb30162e051015fc5af015b782400f814f700e467cf00cbfe6700ac0315004cc0240047ea79000f134a
  | 5, 1 => 0x1808b74c180147fa17ecc48d17d88fae17c918f917b3e1251780e743177369c61768253b1757097a174654f8172dc58a171a6e4016a6c2e415e09d0b15894f5715675e56155df16814e17f6b14ab84c3147d8948146776771463701e142c985d142a37e013ff38a713e25be413e00a621394d3dc136f473213547e74133f19ba131a5ae512bf847e127ef1ed125e463c12371bf31215ddd3120e9b0c11e7374211bc50fb1154abcd10cb616d10ca9acb10387ff20ff96cf80fd319e50fcdd4410f1920820eb8ff550e9f0f360e911f9e0e78977b0e6643080e56a08f0e39a56c0e01177c0de448ed0de343b40da567fd0d70d18f0d2e5ae00cd9eb350c97bc1e
  | 5, 2 => 0x253e81862515df9724ea15f824cc7f0e2493e57c2487287624153c1023f9c92d23f6c5a223c2692223530f96234758ad2341b98d2336cf4c230d109d22ccf81122c646b4227b10bf21f7f3162198a64d218bc21c2154a44c21012cb020517ce6201920c01ff141091fc664731f16380d1f06339b1edfc5911ed0f2fa1ecede531ec6f68b1e1d8dd51ddf516f1dcaf7ee1daec1b61da52d2e1d8937161d85073f1d73f2081d6d09e91d5850451d5288ab1ce2cf3c1bcbe60d1bab6e4d1b03b1b81aadba881a7c38211a7475221a6001551a2e259a1a1bda5519c1cfca195ef8ad195ecc8b191146bf18e75ea018d03d2d18c503b818afffba1886c7951813ce53
  | 5, 3 => 0x318951a9317c0cbe312b44343117b1b430d36cde30959d68308eb1a4308790d73083f1fe30596dc4304e35d32fbda4ce2f98892a2f8df08d2f3f72da2f3f63112f3f30a22e64866d2e33588b2e29117d2e07d7a32db111d22d9a7ae42d66b33d2d51cebd2d3d74472d2c07782d1a68b52d01b0b32cec45332cbf074b2c8f6ce12c8c59262c123da02b89aa1f2aaafe822a6c86322a525c5429b646fe297e7a7c294ce5f8293da603291dcc5528bf11b6289abc74286fb81127d49c7b27b9bfe127b1fada27a3c97427998f8d277afdfc274159dc2728912e270c89ae26ce44712682b6742651247026159d1025c4776a25c45be825712881256b160e255f5a12
  | 5, 4 => 0x3da343543d6cd0cf3d145a163c6035233c5e3abf3c3f77b53c3888bb3be3f3503ba4db873b83a1ad3b381c7e3af9cef93ad271c93a82c7723a6cf6833a34a7013a30ca1e3a29207e3a1c05ee3a0afef839f27d8c39dccaf939cd76f138dc9ae4387e18833868112d385b2f4a37eb98cc37e96e1337bbec9637afc99437987d6d36f5a60136d149ec36cb3f95367a67243601a14035d1880135b0514835ae62ac3515a06134defca834a6e11234819121347a947d3476ad5e345c746634381470342d55cb33f14a1d33f0837b33bf1dea33bcb690333b10d23332bc6732e3310d32a0bc1d32998e82328a314f3229821d32204b0831eadb6d31e7971e318cb1ae
  | 5, 5 => 0x49a0739f4985f66749498f7e48ed809248bb3c5d48bac9c9488542c2484e648d48467b6e47d05bb4477a6cab476d8a02470ee97846d4d46d46c07aba46abae0b466d415d465746d74632f94d462ccd35461a2ff64607d88045a8cc9b459ed2164561908545516b88453c181344f11758446c4cd54459ec8943e9f79743e45ebd436d8657433f097042fef91d42e9731442c7317f42710249420a45bc41f6dbaa41d73dc941d238bc4194ff274176a7f5415f821440baab8640af1fc6409f520d406308914059d4963ffcf3d43ff9c4543fe9eb173fcf49f03fce88553f6496473f4a59033f3d005c3f0cb6f93ed1fd943e4991873e2475e33e21ecca3df3d68c
  | 5, 6 => 0x55b8e51d55a546d2557e861d557a81ea554f6acd553b44da55385e28550d7fce54d1895954b3d73f546d98b953f9558e53f6d0f753d54e6153d123b453c73f80538c6bfb52e1399d52b9fb6451c7739d51b9f601516bb423512c748950e066ad50c9882350c4b7b2508bff795086e83c50798fe950329cd94faf070a4f8e8e404f8e5b594f6731104f3952074f307b764f17adbc4f10c9314ed383dc4ea8d36a4e8e94394e8221ab4e16f92c4d2dcd814ce444eb4cd94b214c9b8f784c983de94c72cea84c3224834c0b31c54c06f15e4ba31d7b4b7b019a4b7695974b4f7e7f4b2e69854b0705f74affc3494ac475744aa8770e4aa360d64aa0e6ac49ed142d
  | 5, 7 => 0x60870c22603890516025869f6022de81601712535fa357435f84236f5f6b31a95f5a4d3f5f4048c95f1101d65eb92d1a5e5c0b565e407e805e2e0e305e0bbb295ddfe4e05dd00b4b5da972625d99d9925d960d2f5d90cacb5d56b2ce5d06e3665cd6b7025c98e78c5c7ea9de5c51f9025c3d6f005c0f2bf25b0f883b5b0f668c5aeeca9f5ad72e8b5ab688805a6a03bd5a15e54159f7329c59a69cd9599be9b2591c99ff58f770b158df42dd58d6b31558a0c396589a74a9587ba7f258772f415848733d583f22d45837a8d35822529d580ee8bb577a000057771f1b576fff9b576b5bad5753ec9e574b19095742cf8b570713d356e914d156be6efc55b96dde
  | 5, 8 => 0x6b56f75a6b4ee70b6b37141c6b29d92b6ac3e78d6aabb75a6a9612c06a943b576a65b27c69f753ea69d196bb69a4803f694de4fa68e92f596863a3786827ab4367d5829f67d54245679d0fc567876258673b9c08671f8e1766f47c4766daa35566c4b64066b25d5d669b6645668425db6643e49465c9ece1657ca07c655976f9652e44966521a94c651ba7836505fd066501d0de64959655646d576763c53abd63abbb9f637e4ff86344e096633f052162fcc67f62f4710562cf5e0962bf878e628fd07d62868bef625f97756246bd99623f718661f18f2361bd0b326152fd65614ed6c4613af937610ba74c60f1820260ea5a5260ca0bbc60c92c0460997372
  | 5, 9 => 0x755007af750f9e9574f6ac5b74dfdeb174a3ad827495f53573f99ae973eaa06273e6ad5a73e11f1e73927135739015f07367c44673407f1f733b8219732bd3d27312bc047303b47472edc2d272e751cf72dd168372b8d4967254ef14721929d6720a3b4171fe444b71f7effc71b47ce97198b1bc7193c930716d6dc6716d0c6471195d1970f715c170e7543470c581d0707f4d47705f695e703414517031fde17030f6a06feff2396fee37606f8e2f9b6f5060256f4268d16e7887a76e6f06636e4330976e39eabe6e17f2426e11d0366df9f35f6d7402246cb711e46c9a971a6c90b2086c6f87f76c6f782e6c5617ed6c3514796be1250d6ba5370b6b9df698
  | 5, 10 => 0x7f1340077e8f2c467e87a0997e6fa93c7e44aa037e439aba7e257bbe7ddf54b87ddddbc87dc4bb157d99efd07d6fdfa07d2e60ac7ccc85897ca9be2b7ca603137c7c8d4f7c7c26cf7c7b50cc7c7656dd7c7444577c5ccf197bd5ded47b9f5d367b9d17f17b34d16b7b03ea9a7afa3a727a3ede547a38d9cf79d00aa87992689e7977217379622d7c785e46d878519c7278433a1f77f303de77a8bac6777f4309777f1efa770124eb76f70c6476ebca8676e2ccc776d1218e76b77b9e768fd57b76819889766eb70c761ec3d87618c11075fbbe2775ed33c975e44db875ca890f75ace24f7598f41a75941cde758dd725757700277569191b756465c175611ce6
  | 5, 11 => 0x8991be8289822ce0896b56958918eb18887f5fa9887207b187f9173a87ea9e8a87d1c80587ca789b87c0f75787b497f587500f268714730c8625285e85e5703e858517808559bc54854d45ff8547d22b854140898510233584c5d81084b3581e8497e13083f5367c83bf5c2283acf4d2839765f58391425983835ee883794b41836bb47f835811678357eb3083321eb083255c41831dc95783149e5482fff20e82d1176c8257372c8256df938225d4fd81df6eb281b1045c81a4b252815a9023814de69d80f9e1fc809b275d8077cb73804177d1802715677ffc9fb27fcbd3637fc1c9b87fc036697f95d5887f77e1b27f482aa17f2b64fd7f26f0c77f16ec55
  | 5, 12 => 0x95d1542095b5aafb95b1aaab955267ba9529b4f594ccdc7b94605769942d46d993c6b06c93b700fe9379318893378a729304831292f0035092b4184b9293e7f792768cb892517634923103c291fcd0c091fae50b919d6a689122afdd9109d7839109486e90b950c390ac2cbb90a85a0c9095360d9061bfc98feb91488fe0a8cd8fd2cf1d8fc1703e8fa4cb6e8f9570a78f5ef2998f2f87548f1956e88eec21788e394ac88e136d898ddc483a8dbfe8f48d9aede48d66eb428d4fd9318d36003f8d34aab08d12696d8ce9c0e38c4ddff88c3d64728c1402508bd9f6b98b4cecc78b4432288addaa108a6cb5f78a5dc59a8a44a3228a008c0589c14ef589b476e3
  | 5, 13 => 0xa2015df2a1df92cba1a53fbca157c36ba14070aba12ffb98a0c99639a0bfd880a0bb80cfa08c7231a04c50e59fa159289fa1397c9f9a2d079f8056819f64a77e9f5b11bd9ee3a0669ed04f889e73dcc19e1a96469de5fd8e9de5ce6d9d4727709d4440829d2fc1d29d269a429cf14ed99cd919da9c70eddd9c6ef3799bc820439b85d0b29b18fb819b18de3a9adb0ec49ac9eeaf9ab36d1a9a790a079a5327d09a2096b299ab01779984a1fe98e8635498b3bfd5989ce8d79878c9e7983e66769831c5ba97e5a14c97c50f3c9787fff0976a5faa970ddbe6970c960a96ec444996e538eb96d6b1f696c320a596a7f39696a76975968b60a29648baf295fdbc8d
  | 5, 14 => 0xacc817d4ac8fece6ac2015d6ac17aa18ab926569ab572ba9ab41e553ab1374dbaae4c369aaca67b1aa93d078aa661367aa43e28baa43d83eaa13e140a9e72701a9d611caa9a4f459a99057c1a9862d0aa8a0cd59a88131e7a87fa504a83cb482a80eb280a7fbadd5a7eb820da7dd347ca7cefb1ca7c929b0a75cfe28a6d3b7ada6b864b5a69f33f1a690455ca685f011a684e911a67dfa17a643b207a6409dcba630f48aa5fd5e4fa5f5c9b2a5abec49a57d1fdca52d3dd5a5055762a4e8e757a4599ddaa433261fa3f13b20a3dce968a3a4acb0a37a9068a34cfe17a33d9a1aa32b6033a2f5107ea2c62570a28a7592a26eb1bfa24f5adfa2310a28a208de84
  | 5, 15 => 0xb7ad5e91b7976e19b77e0cc7b765346db7380f34b71d7253b70f595bb6dce9aeb6b509f7b6394eeab59c7568b58b3aa4b57fec17b57222d6b54c7753b4f3e520b4bb71b7b4b2cca9b4abcc26b48b819eb44e75eab3e6071bb391441bb38ab0f0b3699f5eb369505ab33998dfb327e771b2e83941b2cab41eb285034fb22e6c6bb1fde252b1f091eeb1e876d2b1d82c57b18b6aa4b17fc3f1b12f1888b10230eab0f11f67b0c8fb01b06b3dd4b038db0eb036b8b7b0297e19b01a8ff9affcb1ccafe89002af894d11af86ae74af5334c2aec510e8aebb672bae92da65ae8c0102ae7e9674ae642c30ae15c795adfe94f5adb5a750ad6e6fc9ad13478bacef32a6
  | 5, 16 => 0xc52ec734c52dc8ccc52775cfc499823ec47e46ebc45b569dc455e448c43ec3c4c43931fbc4129c8bc3efd066c3504cf0c3452161c31f3c9fc31cab07c30c5d61c2b58dfac2ab1ddec2a0227ac26a5805c1e36d3bc1360f0dc0e555b3c01552e0bff3f227bfa4d19cbf94dc29bf7a4815bf5f04e8bf55ea1abeec5111be3ec6eabe341b77bdaa924cbd9fc442bd9e08fcbd358ca0bce70b4fbbdecd67bbc1944ebb9b4c61bb72e585bb5a659fbaab73b0ba718c55ba1ed008ba1b872dba0e35b6ba0b219bb9fc9aa6b9d3ff9cb9cddc46b9b116a2b9aca26cb9878fffb96ed3ebb926f1ccb902485fb880d558b8359f63b833d918b7f3b464b7f10ef2b7df62ac
  | 5, 17 => 0xceb2c8c3ce910884ce7990dace750ec9ce395d8bce1803e0ce0aac19cdf71ee9cd81f5abcd4320afcd39c9f0cd29a24ecd21b5b9ccb64071ccb38181cc9550efcc85ce39cc5f7504cc44d535cc0b951bcbc6b609cbbc9a9acbaef8a6cb895779cb36f35ecaca33aeca913708c9abd8c1c993bd8ac973f602c916847ac8f62b11c8ed4b0bc8ab600cc8970e54c885efdcc86f6997c8512c85c82cadddc8157ca7c7e8134cc7c8c959c7767769c77544c4c76a4542c7141682c7130e51c705ee83c7053501c6f83debc6eb5c0fc6d7804fc6d4ae5bc6d24441c69eff2dc6773ae5c6726352c6549d4ec649b516c6396890c5daa59bc58f5289c58d5936c5606fc7
  | 5, 18 => 0xdad42c7fdaa17871da76e35bda38f608da26eb21d9f108f9d9ad3c02d9a4863bd987da2dd95e3ed2d9344328d8c9961dd8b987c1d8811ab3d8593a3ad853e11ad84a96b6d844b106d7f1f4b9d7d8b559d7b97380d7b16a4ed77dbd46d728fef8d707c51ed6fc8340d6c5ee83d6c09132d6ba86dbd6925143d68ee89fd63bfcb3d583e08bd562a80dd54fa054d4f0dda3d48d3964d4170817d3cc3f0ed39cce4cd34cec41d33acc35d33a2c53d3229a7cd2bb51d6d2b623bbd29dbf24d290b024d2893a35d21af3fbd1e7c389d17758f4d0ce6c97d0a4c3a4d0956601d02cd840d01f4fc6cfaf4003cfad0c30cf9ee855cf956711cf86d917cf6118dfcef2570e
  | 5, 19 => 0xe6a39786e6932968e6419f1be5c1bf02e599062be55797bee5553527e540b2cee538446fe4f5124ce46cd8a6e463620ee429f59fe3f1ea84e3d93edde37ebb7de311c1afe2ee4063e26f3982e2630d46e23ff047e2368db7e1e622f0e1c49056e1999c08e17f7131e178763ee16dd429e1191c42e10f616ee10a0d23e05b7550e052308be046be8ae00d586cdfcf98bfdfc7c81cdfbdcf9bdfb2ba1fdfa9d71ddfa68e42df3c1db7df18c427df0647dfdef088b3de2a5e55de13bd29de0354d9dd8aea58dd26d774dcfc772bdcc9781cdc9a6070dc94bc9bdc8cd82fdc8c6732dc878d1ddb72e8f3db59c1c8db47ca26db15e38adb0bfa2cdb0af32cdad97c46
  | 5, 20 => 0xf0479e69f0249261f022270df00ddb61f007a167efce0d66ef930a66ef207daeef126007eefcda32eec8ee78eec14e92eea19148ee8d04caee835b82ee826c52ee055f92edb44baeed95478bed91c0a2ed8d6668ed1501b1ecc1a277eca7eb91ec8393f7ec1085feec0f0018ebce847cebca1383ebae415aeb9316a5eb9264c1eb8925b6eb87e28feb592419eb405a58eb2fc006eafae81eeae098b9ea94eca2ea902df2ea73b457ea6e7e54ea46cd69ea1144bfe9f82cf1e9d8e667e9d207afe9b40285e99d2395e9836c6de938d6c4e9140821e8cd0ab4e87dbeefe85cc521e85964fae7e5f8cbe7de3725e7a42f9be76b0320e738853be71f8f97e6a87266
  | 5, 21 => 0xfd5f2f33fd3b3f9ffce9d294fcda7133fc4abcfdfc393fc7fbf04f5dfbaf5b95fb68bda5fb15035afb07e672fadaa769faa55059faa50f3efa55c18ffa184079f983507cf926e1dcf8e0a922f8dd05b8f8d8e1a2f8d2c3fef8cc44b7f8aeffa9f8808082f8292547f823baa1f795ed2df75d3c60f74ad510f65973acf658a4fbf5af22e5f5a9ce4af58a170af58a0741f5873092f4c6dbddf45cdffff3ded4c8f39a7384f35b7d42f32b602df3254784f315c1f0f2c4d105f2bb4fc1f2b12045f27b965df268740df24cbf26f23e8896f22f3d77f228da10f21c270df1bdc0d9f1bd8996f1b2938df1431696f1336897f11a903df0bf008ff07dbd2ef0724ee6
  | 5, 22 => 0xfff72655ffb1e28eff947068ff8f4606ff6a7960ff502d89ff3913cfff1949c8ff08739efef1e20dfea5ccc8fea3bdfdfe73764bfe6dc03dfe0c21c8fdfa6dc4fdddea48fdcf8d88fd7fae21fd7cfbce
  | 6, 0 => 0x736c062072cd9110728aace070c614a06d80d0806c2d02506af92550696a89d0691d5ad06525fae0642b826063becaa06289bd1060de89705b0df5e05942ac70590ff9c058920430575e249057047e9055409fa0549a7e704f007e704ef4e1e04c01d7304519789044f3628043d00af04354a1e042f0bce041b712c0407a18803acc9ec039235940377653203732ac50325436802deea2202c1d21b02bf67a602b3f8ad0292e66d02665f5e0263b1dc01eff17a01e69cb301df929b019d2ee6019d1e4d018b2e3f0179d11401718bbb0166476d0162516d0132efe500f7b9a500ec9e3600e5f3c200cc1ad000bc2d0d0061e38c004cc024002ae3a60005441f
  | 6, 1 => 0xcbdb3ec0c7dbc4a0c704be10c3b303a0c3ac9150bd9f3200bc198860ba733b00ba611140b947e510b726d460b4b2d6b0b1920710b0ef74d0b04c0d00afd82840af6a9760aedc22d0aea6c850ae759fb0ae321810ae1ab980addd8b70adc48aa0ad3a9d80ac433dc0abeaa720aae84e30a8f0a6c0a60b3610a2eeead0a09a33009e69b3009e2bbbd09d43ae409c3f8db09c39a7809c00d9a09b26f1e09ac29c609aa0cfb098a94d9097b66250974d4bb090d6eb408e4a38308e055f808d8769f08d4d93208d3edea08be2d9f086a275f086945a308634793085f648708417fda082f08e2080ea58f07c0faa8079fc0ce079d18c7077a495007562a3d07552dac
  | 6, 2 => 0x14a74cdf1463bf2a1463a74f144dd23714334030142c985d1424f735141be86d1406f3c51401b01a13f52d3d13a9399313a115d5137692ce13711278134201081337f3411325de7613195c25130995df12f2e64112d4cf7512c272d812b9fd4d12b1852b12a81bdc126a79f9120ddd8c1201859111fe0e2f11f3001b11929912118ae2df118a288b117fcf9b11389083111ab21910ef034110e5309510e467e410d02a87107afb55107734ac105d5473104817e410273c720f14f6730f0bfb1b0ef61f850ef0f93b0ef0e9720ee251b70e7bfca20e3a9bb30e38a2a60df3b2e90db94e030d94723f0d8b2f160d7846bd0d6be9a80d59fc0a0cd9eb350cc8b49f
  | 6, 3 => 0x1b2ce8521b23bbe31b13165d1ae49aed1ae38ba41ab3bdaf1a7ccf611a4462521a2e259a1a0e1e011a017b3719ce519619c0731a19b3455019aaf16a199abba7199378e01949af1519435912191b5bbf19142d2018ec160a18e7cd6b18afffba18aef6d2189da5cf189c4a84188608421867c24b1866fd731813da5217f8716b17e1c8d317aa7a131792c8a717614ff5174f57d6171bb45e16f24c1216a96aa516a6c2e4169dfe56167f9671162a946a1616dc9b160cc7a115fd83de15f3de4415e7d96d15b85b38159d9b0a15851dd9157a04071560a95e15461fa61540d8ab15397972152a45d1151f252715006b8014e32b0914e17f6b14d7b51a14b338b4
  | 6, 4 => 0x202fbf56200ba5691ff56c5d1fc54d2b1fbc84251fb544dc1fa0c2631f86e7691f8625ce1f7108561f671aa41f66a2d41f55dfec1f53d4541f4df6cd1f33e8d71f2b2f6f1f294b2e1f16380d1efdfe931eed030f1edbe74e1ec3870c1ec18af91ea518591e8bef141e69702e1e60d15c1e59afd71e3bac671e33f1491e2ba0b81e2551cb1e14c3041e012f001dedd7871dd2de681d8937161d7d509c1d6c0d851d39514a1d11a3431cf6ddeb1ceeb5ef1cec3c2a1ce2cf3c1cc706511c9469691c6b95021c64bfeb1c6200b61c47feca1c3dfa221c37d7fb1c2455471c174c781bfe96631bdab0b61bd419211bb5ea671b716d8c1b5f92601b578f6c1b4229b8
  | 6, 5 => 0x2683fb59265507ae264f9a5c2640cd66262f66e025c70b1925bdec5625b95ee125ad6cc525a6262e258c480e2554d964254f218d254814a32547a61525339f8a2511f89b24c0ccc224bb5e20249eea0a249814ac248bac8724818a1824806042246a72ad2460e841245240ba243c5d7924298d69240d8b882404385c23f2038023a94e2723a7934e2342beb62316471122f10c1322de71be22d6efac22c5194822b7764922a99ccf22888f8c2254f6762243e2692221f285220b467e2200a8ef21f952f621ed36e921c99be521a8620b21a397f12180da6d215f04ed2150dd97212704b420fd10f420e57bd420bd2fe3209a6ae92075e4d52075a4c4205f4d0c
  | 6, 6 => 0x2d5ca2672d4a72622d49553e2d2c60c42d2820632d01b0b32ccea50d2cce0db92cc35f5a2c8e2c062c4f21532c4aca1d2c44bc582c3561912c2cabb82c0c064a2bf1e0f12bee805f2be4164f2bafaf3b2b9a19e42b8bef982b64e8492b4a21aa2b09f57d2b00d0ed2afb4efe2ad3257b2ad10e492acd4cad2abbad202a6bb4e62a51d5e52a4b24882a2dc6c22a0db9202a01ccb429d597f229c72bdf29c3318f29a354c32941ea3e29219af729141a6229109ff028c0a7b628a8ac5c289e87ba2866e182285ae125285262062826145c27f801cf27da73d127d9e5d027d05d1227ba270627b9bfe127b20cee2780e5cb274159dc27187daf26cf288c26b54792
  | 6, 7 => 0x33318efb3316a7513315315032f3ca5832e0fbd832d7035d32bf2658329cdd75329928c8325ff70832559be53253068532519b9532459d3f322fdc563216e1eb31fb52f631faa9a731efdee73182cd6d315e8b56314cbf9c313b98a831255c9e3100485330e3bb0230c1036b30a9151d308f182f3084056f303a9fa73005b71f2fc33e692fa473fc2f9634912f9412b42f8df08d2f61f1a42f541d1e2f3843e62f2115aa2f1ece9a2f1339232f0450062effdbd02ed06dfa2eb518e42eb3570b2ea0c3182e9aa8242e745ef62e71161b2e637db42e4aa55a2e307bf72e2fcfe22e0b8d202e0794482e06a5902dee809a2db769dd2db4f31c2da820352d9a7ae4
  | 6, 8 => 0x398e074e3973e944396c74f239589ce03958233a39307e7d390ee46338d53c2738d448ec38c0c70e38b3fb5f3868112d38584ab2382957bc3824e1f738101ea0380ebe6b37d3d8fe37d313a7378f884b37892bca376c07f4375e32e03758a0b8372cde3936a5b92e3690c180364af261364279293618cef13609956235e85b8835e7b92135e6edc335c207c035b5e6c535a42d23359c7ee43589aed435423728353f5bd1352f2a30352342d83515855534c0b55b34b0cb8f349f46893482e1623476687c3465002634637c9f343e932934374cd03430d5d8341abc95341797b43414ebf1341136fa340a509433f9840433eec38a33c13ec03376a2e03343e39a
  | 6, 9 => 0x3ff7a8783fecef013fc898b43fae73593f9d86f23f83a28b3f7076a03f63e2d23f4a59033f4a3df73f40ca6a3f33e8323f1d5b413f0f42f83ee601e03e49a4933e28ace43e2751993df8dc6a3de06abd3dad1d9b3d96ad383d8944ba3d867f143d67fb903d60ab5e3d5b71b93d5665d53d5453633cf96d553cec11033cdc84473cdbed5e3cb1b0563cb1320b3ca4834a3c5e3abf3c27e7bf3c22e08b3c20476b3c15c8033bb685e83b8c3cd83b6583fa3b2730aa3b1e5a1b3b13cdab3b0825803aef42e33acc6e253aca560a3ab073193aa6b79b3aa316733a85ee783a680ee13a3a6fc13a3a53b33a3578003a2e78fe39ebd0ee39e4316c39ae5ff139ab2092
  | 6, 10 => 0x47f5801447e1d63d47bdfd5c47b365c54786c8a6475427c44753662946ec485246a11a0a469194cd468606aa46743057466697ff4656db68463ec61245d1336e45b1f28945a953b74591c4224580ef2f456bffb44568f6ca45595b7d4528a370452392f24489945a445f6f7a442da84d44210689441f3da143f9deaf43e9f79743e512f743e3189343b058e0435ad26e433f09704309018e42f19a6e429af6de42973adb428d03544279bd044252b7424244d7424220516e421f707e41f6dbaa41f0a53841d1188c41ae5c7341790f1f4176a7f54169a6594165d88a414e29f74130a805410a897c40fdbf6140af1fc640a33cfc409afff0407e38f5406e2116
  | 6, 11 => 0x4dc356974db1b1e64d9f0dca4d8640f64d53cf154d2fc3374d23afea4d0bece04d08c7c24d0299cc4cedcc664ce3515e4cd6a9a14c9f68ef4c8ec1674c8880ec4c7b51494c71d22d4c6898454c67d2ee4c63b9114c4e72ea4c4783a74c2268034c1094844c079e4e4c06f15e4bf12aa94bd22be64bba6df54badc7c14b9a912c4b998bdc4b5b58154b490cd04af656f14ad7f59e4ad40aaf4ac220864aa2d9b84a50a71f4a4e74df4a346a574a09f1ba49c5d08c49c04ff549b5197149b4947e498f23904975830c4951bd7a49492b114920a53548ff6b5b48fdad4348fa91e048e2c85248cc295f48be544b48b79b0248b265ce482544d747fe76da47f71c93
  | 6, 12 => 0x53b9c923534617a152e83ce452dd5a3352d9308a52d45c5352c6129b52c4403952b9fb6452ae4b6252a5356a528be3cb52655b8a5249534852309315522a38b6521213c052035e6751f95b0e51bc4ce751aefe8d517ce8065171b7b9512422d9511a87ca5116f6ad511068445107c7d850ff824c50f4855150e066ad50ce08e550a60a2b5080b859506f222b506df1fc505e32f45051f028503fa79d503b1b3b50321f9250313505501eaf25500cf80c500a7aab4fe384424fabd24a4fa4d6cc4f8e5b594f6aa5084f1921214f17adbc4f16052e4ee970cf4ee958f44eb239ba4e8867bc4e7adee24e54ed4b4e33b3714e2b5b8e4e05bf744e04a4b54dc7e76c
  | 6, 13 => 0x59d5f54b59cbaacc59c346e259c253e5599be9b259856642596861d9595f6189595e9845594796cc593e2a9e58fdc3c458f75aed58d99cf258d652b458c6770f58c2679458c15e0c58af978458927c4858654481586185385827e48a581fdb7857f12a0657d0221257a41dad57a2a2bc579c512c57771f1b57647bd956bd89a056ad6a62569c8b9056832b8c5673f086566ec2175669306556664a68564c93565638e177561a1f445606e48855ffc54855e50f08556f7f58556b85ef555f6b0d553bbe9955213ba654f8657d54ea5b39549851575493a5435487a891546922f9546922bf544d4f7b5425af3954206d4c53e9658f53cf60ba53c34f7153bd633d
  | 6, 14 => 0x5f3ff98c5f12d6095ed2d30d5ec872b65ec7ad5f5eae4d5b5e97d1415e434cd05e2e75555e2e0e305dd1f3985dc60d095dafe90c5da972625d9424225d91efa65d73f47e5d5fefa75d51b01d5d3e4bb25d2650f05d1a8f605d0de92c5d0363f15ce091215c9c331a5c680e075c6152335c56672d5c4f4d8a5c3d6f005c3817095c34cd135c2e13b05c2dad305c2241f15c1a38ff5c0c808d5c07d4df5c07afea5bf2768d5befb5145be3b72f5bb39c3c5ba44ac45b6e4b3b5b4f406c5b4c1d545b3607505b14b5e95ae5dcc15ad2230b5ab570fb5aae49ed5a6617715a5ab34b5a52c6e95a3f334d5a2e418e5a288e665a1ce3d559fe025d59f6b9fb59f696eb
  | 6, 15 => 0x656abff26564c2b46560630765594d3f6554e91f654f3c7a6525e0c6651ba783650d8ca26501c49264fde50d64f1711964ecbd9864d1159d64bbdad164a4ca46648bc13a648804366464de7f64625043645b2caa644a9de36432baff642b4f8d63fc720b63f8138763f4caac63b2ff3b6383e37f63730f5a6372352b63534e51633877d8630f1ff862c36fa262b6f13062a5a5956294660f62909f96627aa9356277181861d8d64f61c0daf561ade7a060f08b0f60e89cda60d922e560b5a01860b28d7560a495d3609daab8609487d0606420b1603fd900603b7a2e603956e3602e1d886011f9b35ff03dda5fcdc6485fcc59ea5f95e9465f84236f5f401364
  | 6, 16 => 0x6cce6ca66cbf40b06caf61d76ca687206c79498f6c4f30ed6c4305d16c3557fb6c12b7dc6bf2120f6be43cfb6bd84e7e6bc9930d6b9f7b706b6e814a6b263aa46b2242056b1cb35a6b19ad756afab7366ad94e756a694e416a4465626a14ae516a149b6f6a01128c69f3747769e3119969d585af69c1a6a369a14e6c69766cf769762fd4693f6148693dfe6f693aca896937535968f6c7c068dd3e2768d2ee29687537226874cda568548ee6684ee990684a147e684073cb682a51de680be9f66804c3ed67bf457e6764071667639fa9675d6bdd673b9c086739638866f778ed66dc5ccc66d7558c669f7d9c667e68fe6643e49465e0e92a65c6be22659e1c4b
  | 6, 17 => 0x73eb4b3a73b9f24d73aae876735aedcc732a14df731d9bc0731cf0637308fdf972f94ceb72e523c272aeb6ff720a3b417204dca971e28a2371d80282719b9b99719a64317190ce8d717c31be71724203712a8d65712140ad70fd67f270be056770bacecf70a8eaa670815e067072f774706e0d2d7017e5a0700d93e16fbe85c26fbe26996f8e96c06f8e2f9b6f7717e56f5060256f367d346f2ed5236f20099f6f0c402c6eca9dac6ec079dc6e7eedcb6e708f1a6e5dbf0a6e0425356dfc54856df9f35f6dccef076dc791a46db314ae6d9812066d8dce9b6d6ab4c46d5a53076d58f2016d43d89a6d1f6a6b6d065b786d017e506cdb4d8a6cda959d6cd96d59
  | 6, 18 => 0x7aa7b0167a776b9d7a6c2fa37a61f4577a61aa097a56e92b7a32db9279f82a8c79d9cce879cfef9c79ac54f97985184c797df48479772173796a729a7963cf29795a67cf7925adf8790be50578f1ea3878d526dc78d3a668787e4e1b78787b0577e7bb1077e0dc8977b5d47477a8bac6778f0ba9771a614f770f4e3f76fde26376d8e6f276aa737376a966e376a7fdce763ce7037627cb177604ebb175ff193a75efb07475e58c2f75d4341275c6702675a40bc075770027753540cf752fdde1752d3606752a849575294717751566f174f8dff874f479e974e1753d74cc300074a13adf7480d3d074746009747003607449aafa743e165d7423910d74064f5d
  | 6, 19 => 0x7f5dffb97f482aa17f2d989a7f2d10727f2b64fd7f26f0c77f162ddf7f1340077f0f2a6c7f0420dd7ef763117ef39ffb7eab3e337e9526c77e8602bf7e718a167e667ce37e6481407e6159c97e5187567e4c65217e3a9e997e1f621b7e14b34f7df394e07dd934a47daf52587d809bfb7d692b8c7d674b5a7d50e5887d4f66e37d1dd1ee7d1a010c7d12b4f97cff6ea97cfbddfb7cf1899a7cd46ea87ccea2b57cab4ef27ca9be2b7c8f98357c89a7b67c8480f57c7b8a2f7c6f89a97c6ca7c67c5e6b697c3871777c288b567c25f77f7c13c1bb7bb5b46c7ba6faa57b8d4d3c7b8599947b848e5b7b4ee99d7afa3a727aeca21a7ac68b0c7ac6224a7ac55cf3
  | 6, 20 => 0x8576908b856cfb9e856a2932855da7438528c31d85288b5d85268809851dafd98508766b84fcb60b84eaf3a784dbad2884d40b6f84c5da1d8499a217848c7eef8485e9b5844b8231842ae0e7840e858a84002ea083fb34b183d8762583bf5c2283b67d78839486e183695fb983409da7833d4ca783149e5483087a8d82fada9482dce69482ccbb3b82b2d6b182abb2fc82941f7e826787e28261afec822f41f282273a2f81f04f2081b3d79c81788a9181704a73815fcf54814d648681290f548118530b8117467281153ea280f7dc4880e9850580af5cd18099dd2e807005c6803ff1998033d1dc7fb829597fa9ad2a7f991e637f95d5887f77e1b27f5f3d37
  | 6, 21 => 0x8c6763e18c6754258c4efcb68c461a4b8c305f5e8c20a6848c1cbf048bf7695e8bf3ad5b8ba6bf108b967e3e8b2dd0538b16202d8b1189a78ae9c8388ae1c7038acfdfff8abd117f8aa5507c8a84cfe28a51f6aa8a4e29868a404ee78a31b18c8a0bf74c89e633bf8998e6f28994ada48947dc7b89360db7891a9e158919d9c1890b558688c9cc3288c1c1b288bd056588a45196887fc6ce8860987f883f882087c655a587bee915879d086e87930d7b87892188878089a3871ff199871dfc37871dd8fc86e0acd486b042d186a1606886981ddb868d5771867efea9863d0f8f863508a88626eb75860be58985d7c3d385ca179b85c47f4f859e37c8859d00c8
  | 6, 22 => 0x93c603a793b229e69398e02493875b9a93786f4a936ca4019356275c93491b5f934819399337e70692f895e592e46e7292e3f91692d1c91592c90fad92b4184b929678d79293e7f7923bd706922dcfdc9227074a9223d5e391ee814d91ea2d7e91c33209915cc90c91223d3590df6b8590b3b74b90b151ce9094cdf4908c962d90877c039031bdab8ff455568f9570a78f5b40ab8f23f1dd8ef61bbf8ef56faa8eee47598ed4ecfa8ec76cc58ec5d19e8ea91e798e91f7428e81ced58e6481688e4314e28e4134b18defb9a08daa06328d56f94e8d3d332f8d2f93368d296d798d05ac678cef0e2b8ce78f538cafea5b8ca5e5938ca00cef8c92b6038c692c97
  | 6, 23 => 0x981e408098006c5697e69d9d97d8addb97d2673b97b096a9978fe3be976a5faa9762423b9757acf19752602697509669974979bd97464e129745414397450028973d96f39734ee92971ce0119716b1ad96d6b1f696bdc8ae96b4274f96a2d67c96a08266969ae38d968d98729686a974965c5f0696555f269650a9889648baf29633f1bb96334bec95e579eb95d9715195d4f21195bfd2c395984b5d95809a0c9578d28c956a02a79552f7f695464249953cc105953c154d9530690a952a9fee95298c7295199dd7950771c094ebc91694d4095994cc472194b98884949747419483b4029461285e943d07ff943c4328942d19c8941bf361941b094e93e8c61f
  | 6, 24 => 0x9f0cddc49ee91bf49ee863539eb86ca49e8f67d69e602df19e4291d29e39b9119e19f32b9e13164a9dfb690e9dcd98c69dac18589d7cd1db9d6c43149d6490219d5c18ad9d5a4f729d4bf3ff9cdfe11f9cae92c99ca568649c7a78cf9c588e859c35f1129c2be3c29c021d8f9bf9ff8e9bd872909bac9a199ba853209b91d2f79b4eb96b9b4b8e409b1746d99b11c62f9adf3a1a9ac9eeaf9ac5089d9aaf928f9aaa968b9a9aa99e9a7b68d69a754b229a1a06589a19d5549a0787bf99fd057599c05aac99c03c81997cc6bd9956a3cf9934b364992ad46199220dfc98f9c12d98ded91a98a78db1989ce8d7989978c698993a0a9847749f983e66769835a031
  | 6, 25 => 0xa4c91e56a4ab7816a474be7ca46ad70ea4680df7a44ef804a3f5cbb1a3f3d14da3cd4050a3ae418da386d11ca3817cdaa3650b98a34b4635a2df275aa2dee3f7a2ce3168a2b9c853a2b85a82a2b11961a29dbc0ea288ad07a25fa3a0a2558ffca252f922a23f864ca2384aeea233637aa2117339a20ef659a1fcfe20a1b60106a1a57486a19481c4a18c6593a18718c8a17d2a92a1609fb8a155f630a1454acba11e24b4a0bb6216a0999891a0990c23a096d74ea08e387ca08716f7a07c35afa0691387a062d536a05eb50b9ff48b659fed01919fe788d89fe1f0409fd9516e9fa1397c9f7e877f9f749b8c9f66b86a9f5f58909f5af6b19f2b9e399f18a5ac
  | 6, 26 => 0xa9b34021a9863bc6a985995fa94d20c1a8fc8faca8c42078a8af38b8a8937f0ba87d017ca8672939a862a6f6a8528ed9a84eabcda8405ea3a8398aa7a81f03bba81448baa7f28ef7a7e69052a7e39aaba7e004aca7ceb616a7b89cd3a7b6aa4fa7b2cc2fa7b112ffa7a9cca5a7a830d2a7a3a5dba78f0814a77a4fbaa73edeb1a735137ca72c0b1aa728f0a2a714831ea6f4b12fa6d6b3a8a6b6bb62a6b50909a69ce270a690455ca686bb6ea6857731a677c3b4a63e9811a63a8704a602a688a5f8ba95a5f0c055a5d19baca5bc125ba5b4c229a5a3f32ea5a27cdca58046e2a55f001aa540d8eaa538ef2da534b43fa517d2dda5055762a4fc6b94a4ce50bc
  | 6, 27 => 0xb129d22db115a250b10230eab0f079f8b0d6726db0baa8b3b0a9ddf1b084cadfb066581eb0328fe8b025ab2db008ff98aff43cfcaff242d3afc69275afba29e3af803354af621250af5f7568af5334c2af4e0784af19960baebc3a59aea4e0d6ae8e567cae865694ae67dec1adf49cb7adf1bda0ade2fa2fadd033b3adb5d25ead99ae17ad6508b7ad06555dacfe8520acba9654ac7950ffac6dc52bac6d0390abe9507eabe1ccf9abc93a66abb9116caba6f252ab95585aab61c73cab41e553ab40601fab188865ab07d3c0ab00ae4aaae8ae58aacdc4c5aacb8ff0aac2f11eaabbcf99aab39272aa226dcaaa0f5366a9e72701a9d611caa9ca1ae7a9b5e7fc
  | 6, 28 => 0xb7818fa0b780f8d1b7753493b762f0afb75a2ad4b74e391eb74dab72b73a8d19b72c53d7b71c290bb70e2ae5b70b8c48b6cf437bb6ce7e24b6ad444ab693e446b6179d42b617019cb60a4000b6037448b5f80412b5affb01b5ae093fb58372c9b52d61bbb5213178b50e62f8b504667db4db6cefb49acc09b498255fb456dbe7b41bdfa3b3ebbbb7b3945ae8b381053cb36f17c4b36b98bbb34153fdb3395812b32af961b2f6b1bfb2ee12edb2e81e35b2d15bf1b2b16c8fb29852afb2808df5b24f4585b23af170b236c8f2b21b48f4b214bd4eb202e6e6b1fde252b1ed5575b1eb62f1b1e784d1b1dadb88b1d1db1cb19878c7b1617be9b15e9897b1391e7c
  | 6, 29 => 0xbe7247febe24dce1be1ec653be09b4eabdcd39d9bdbe2cbebd9e08fcbd983225bd69c5bebce62531bcd15527bccee9c3bc9688f7bc48cfc3bc470172bc3e65eabc37aa7dbc2ad8debc0b77febbd353bebb7fb67bbb5ff926bb1621efbb02a347baf20b7abaee7d32baee2e2ebadd0adebac629b5bac393ecbab98381bab49387baa62ab4baa304f5ba6fbee4ba6ae8d8ba637fa3ba3efa48ba3e7326ba250151b9ff81bdb9fc9aa6b9f46104b9e3b15eb9b4ebf6b9b34a3fb9ac9224b99cf09cb9968efbb98e8086b982c026b946b1bdb91f48aab9104878b8f7ab16b8c0503eb8752a0bb849fba1b83f8687b7e00569b7bb522bb7b3b732b7ae5bedb7a3286b
  | 6, 30 => 0xc4577aa2c455e448c451ebc4c44373b9c41e0c58c3e14ac6c3cb479dc3bd64d9c39f8c61c395a59bc39121b5c37b6a5fc3790ddec338d00dc32912cac3202a35c31cab07c307d8f0c2e817d0c2d01e82c2c539c5c2b58dfac274cb66c26a5805c251d361c2449abac232085ac1f66a29c1eb9f11c1e81418c1e36d3bc1bec3f1c1b9a255c1affff0c1835c6fc152643ec13b0927c135f476c0e054bfc0cdf160c0baba4dc0b5dda2c08a78d1c072aaa7c0519836c026438ac005b32cbfd6c036bfd276f7bfcbeb1bbfa4dc69bf9be436bf8e127ebf8267b0bf81ba83bf644080bf431b9abf28063fbf1b01a9bf0b9b5abf02ea9bbec30c54beb7bba7be94372f
  | 6, 31 => 0xca5afc2cca3a6bceca1710cac9f1bfa7c9eb647cc9e0f250c9d2fed5c98c361dc982ef46c95ef835c9584765c956dd3ac936b8d6c92c4a10c91a9387c9192637c90ff82ac909662dc8f0fb31c8beb237c8bcfecec8baece1c883cc8bc877e7c5c845fac1c83c42f8c8155ba2c803a936c7b5e19ac79aa72cc76d40f8c76a4542c761404bc757a961c74aef6cc734a526c71c8981c70c771cc7026426c6ab3776c68bac40c67df314c6178718c612ddb5c5fd9e63c5e9bc20c5cbfa1bc5c818f4c5b6bf5cc5b0aa26c5820377c57b78acc5375be9c524a216c522e6d0c4dde3c8c4d6283dc4cf1ed7c4ba6a74c4b76331c4b58300c46be923c465c9f3c45b51bc
  | 6, 32 => 0xd01bec28d00d367ecff4476bcfdb01bccfd2ad51cfb18bb1cf9a5a7bcf972e28cf6f896bcf6cf120cf6bbfd2cf6118dfcf4da72dcf4735eecf37e975cefb553dceef2316ceed20aacea5c28dce900a5ece8acc57ce535139ce46469cce41e367ce395d8bce1153eccdddef58cdd07584cdca5e3dcda394bbcd9e8755cd411603cd18549bcd12370accc01a91ccb2a6a0ccac53a3cc75139ecc6477a9cc6047d2cc4d77c2cc237096cbb967bbcba2ea2ccb975ab3cb944c17cb90755ccb6da426cb63b748cb3a316acb3968f0cb370373cb28e097cb150d61cb116abdcb0b6ff0cb09835bcaffb0e6cafd1207caef72efcaea072fcad88098cac9ff35ca7a06fb
  | 6, 33 => 0xd8b368ebd883e43ad85828c8d8534a6bd8481634d8344ba8d829a178d7d9ff22d7c9f8c1d7b7651fd7b16a4ed792aaead777a883d72006f9d71a44e5d70ce76dd6bb2c2dd6ba86dbd6950074d68ee89fd6614fe0d65ba17dd656af64d64d9fbdd617849cd615a46bd5e4ecccd5b9f9add5908825d57dd89ad55cb1a2d51406c4d4fa7943d4f07d9cd4876499d46cd085d4698a68d4201d1ed3f31f52d3e33b88d3e1e03dd3e09163d3b08606d3afd9f1d388ea12d38476cbd37cc4b5d37658d0d36b307fd34f4c29d32203add2a2a0b3d21d02dad1ea9a3cd159016ad11a8567d0e4eef8d0cdffdfd0cc169ed09b624ed095d4f3d04335e9d029e6edd02401b1
  | 6, 34 => 0xdeb905d9de93520ade774636de772eb3de772644de6f5347de666465de65458fde17f42ade1698dfde0676fcde02c49dddfa0f2dddb751e9dda8a1eedd93eb79dd3ebe47dd3e0c27dcf9c580dcf185d7dcd8aac7dcc3a4f2dc9724dedc94bc9bdc943f54dc7dd100dc760a04dc6f3adadc6f2423dc6c9a6ddc24b9a9dc16885adc13b583dc121738dbdcf146dbd74a58dba86a6ddb8bc212db71ee7edb5aecaddb55503ddb42021edb4113bbdb32cb6bdb13ea21dabf0a27dab868d0da7a3d0ada7947a2da246ceed9e50a35d9e1c4d2d9c0029dd9b091b4d9a63d4bd9a4863bd998bfc3d96ae784d9344328d90524fbd8e8c029d8d3f1efd8c45f27d8b60076
  | 6, 35 => 0xe548a2c3e541813ee540b2cee5237dcee50745d4e4f2c626e4d5abeee4c86da3e48cdc77e48154ffe4784ceee4704c9ee45460a0e438f1c6e42122b1e41f3e44e40a1b75e4063d6fe402c21ee3f81939e3ee4215e3d93edde3afe3f6e3aeda62e39fa026e349d21de2ffaa39e2ee4063e2edd61be2ed9f4ee2ececafe2d45d72e2c67b84e26c3903e269044ae25e5a1ae240576ce22e214ae214b9b9e1e622f0e1cf0aebe175e6cde174fc99e14a65e5e1191c42e0f9d0c2e0f83345e0c63a42e04d4215e00923b2e005f887dff71dbcdfeda4b3dfdd9d34df821d39df7ade99df6f2322df6eb873df66f12adf3e5154df26e699df232f78defb7597deb9f9ff
  | 6, 36 => 0xeabd10cfeaad2e7dea942619ea902df2ea712d85ea4f4edeea46cd69ea34135aea0d902ce9e36613e9e03ddde9d12026e9ca96f4e9b3e61fe9a3dbc4e99d8a4ce99cf978e98435d5e9721450e951663ae8bf70b9e8af1290e8ab22afe89ea8cae88eeaf7e88e5ac4e868abd4e85f32e5e83b2f9ee80a1c29e7e6b1b9e7d70e5fe7c1714be7bfa2fae7adc128e7a1aea2e78594d9e783a1d5e74351c0e742ad6fe73aa1c6e73776aae72fe04ce709ec39e6fe30bee6ddfa05e6d18551e6c0fb8be6bcd30de6a1530fe6906150e68d0517e6775f4fe66b68dbe65eb8bde64eec0be62d350fe6100aade5e78604e5c07ab4e5989afde567d70be5570a1be5514195
  | 6, 37 => 0xeffff5c6eff37375efdbfc76efbb1891efa98263ef9c8fadef96ad97ef7ce289ef6bf965ef6314f9ef5ae4dcef316505ef1032abef054c74eebcb49beea19148ee9cee42ee9983a6ee981ab0ee908421ee59e6ebee573519ee40846aee3f979aee3af611ee259996ee22fab7ee1c9916ee154bdbede2732eedb6f9f3eda0f92ced4391caed376bc3ed3243dded2257f0ed1de3ffecf8480dece2f8ceecdbb08decda12fbeca1f8c2eca0f1a5ec92cc0aec79f020ec73071aec6a236fec2950bbec16e3e1ebf736f1ebf3701bebd4ade8ebcac1f5eba9b53beb88d322eb60e8c7eb523aeceb3ec5c5eb397b52eb385416eb2cebe7eb1d7df1eb1943d4eadbca4a
  | 6, 38 => 0xf6aa5f7bf690829ef68c4563f68543d7f6610201f6462c66f62828bdf6056820f5f608d2f5e8ac2cf58a3d66f58854ecf514e21ef474bd4ff44dc0b9f421ee51f414322bf40871cbf3e2c075f3de584ef3d1b21af3b703daf38381f5f3801733f36a77b0f3536250f3331f2ef32d7c22f317f479f30e038af2d51e04f2cb78d8f2c5382af2c304e1f2bb4fc1f2bac098f2b559e1f294e9adf25dd225f230784ef22f501df21f72fef20fcc9df1f93c77f1e8a254f1d87ed7f16c2f4cf1625da8f15c0ec3f156cc1ef10dbaf2f0fb9201f0f86861f0e5a9dff0cf448df0cbe5cbf0c47005f099be39f068d891f05d80aff051e888f0479e69f0226133f013ef26
  | 6, 39 => 0xfcd8813bfcc2cf6bfc78a3e0fc376dc2fc2b0dabfbf04f5dfbe1bdd3fbd9519bfb9b8740fb6ff64ffb6a01fafb5d9281fb1f5158fb15c3b7fb05b808fafca811fae231f1fadb4650fa8e305bfa78b225fa6a6548fa594b03fa35fe19fa133438fa007431f9f0ab88f9e679e2f9d2e8e6f9c8cd3ff9b4d14ff9b19b2bf9af4b42f9818a2df973d25ff93e7223f93d6d4cf93b8d1bf93ae106f9386295f901d00df8e4b083f8b8466bf881c38ef8584b56f85151b8f843de63f83e5c48f831a6bcf8055e75f7d9bdd8f780b672f77b6c51f76bd6d6f7687644f73d0b7af717e83af7151687f6f65b19f6e9dcbbf6dc3d9df6db9287f6c3666cf6b5e703f6ab19b3
  | 6, 40 => 0xffff9b07ffdef60bffcf2a13ffbd0d8effbba740ffb6ba41ffaf7403ffae031bffa89875ff8ee1d6ff8854aaff844679ff70114aff606df6ff52034afedf6b98fec9255efea975f1fea3b335fe930854fe892b2cfe82795bfe6caf6cfe66fc6bfe4d3641fdf2ee4ffdde5180fddd82cffdcf2c26fd90d7d0fd8d8a95fd2eac1efd1e2e4dfd09d6a6fcf3f22c
  | 7, 0 => 0x1e561c021e50a10f1e3bac671e29e5df1ceeb5ef1c27b8bd1b8aa26a1b25f3a919ef57cd19d64832199f5f931949af1518808a7e184e1a8e1843313c1773a9691600da7615fb06b4151f25271463a74f13f52d3d13d00c0b13195c2512d00b3f129dfe45118ae2df116b79041070a54c105d54731058cbbe0fec26080fdbc44b0f837eb50e8cab400e7383530debe53a0d5df6510d0dfe170c74e5bb0c6da9dc0b13579c0afc43060ae593d50ad3a9d80aa4161f0a26f5fd0a03e2b508f6698f08211c8608088c3707d6cfc007c232ef0755e2560728aace070d327e06757699055409fa045f366803732ac502665f5e019d2ee600dfd255002ac174001d64ce
  | 7, 1 => 0x3e4f75373e49a4933c94afaa3c148c763b26db903b1e5a1b3845e13f377f2b043742f58d372727c736892dda36233901361f6a7a35e85b8835ca52d8357eca043523d7dd34b0cb8f34a05d4034868e873467e4ca341309da33d80d6533c479613376a2e033445ff732d3405c3275c69a3216e1eb315e8b562fe39c9c2f36eac22ec78b8f2eb518e42e71161b2d4ee8da2cde55712c56ab272b490f632a7c12ed2a4d93002a49f71c29d57b052982f0a92941749e28b679ec282203292780884f26a5cf57264668cd258c480e249ff5e02429127222f48f8c22c1e9542216817521c99be521a8620b20bc0fdd202fbf561f7d4f3f1f436d281f16380d1ea80236
  | 7, 2 => 0x5e5072d55d129b915cc09c6d5c5b1f095c3817095bd2e1d65b6e43635b4f406c5aa47af95aa3dacd5a9c45fa5915558a58e6f25c58c2679458af978457b612d957647bd9573d8064569c8b905606e48855b0396255604128548f0387545eb2a0522a38b651db3928513ae43350ce08e54f96a2a94f3843994e94281c4e0ae47e4dc3a3e64da683cf4cee56dd4cd0e5334c5a1acd4bb75dea4ad7f59e4aa2d9b849a52f424975830c47e1d63d472e25f7472264c64543d8694523fb8544e04f8d43e767d243e3189343111aac42b0cbf64298ab7f428d03544279bd044207508d41cff51341690f40415bb2804093c2373fd137863fae35903f63e2d23f4a3df7
  | 7, 3 => 0x7f5bec7e7f2d989a7f162ddf7eee0bb17e71ad8b7e3a9e997e190e847e17e89f7d2e058d7cfbddfb7ce14cc37b72526d7ab5bcec7aa7b0167aa2b5877aa1ce3779cc812e799176c178b3a66d78a547bc7891b3b877a09d66778f0ba975ff193a75c4746c74efc03773ba35cf736c0bfb70b86cf8704feb47701649ba6f89a1c16f54f8096f5060256ec079dc6e312aad6e245b706e1e5c2d6da1c3b66d5a53076caf61d76c371f126c18702d6c0ce20a6bf2120f6ae1d4516ad94e756a2a8369696d30376955366069478eab65d9036665894a34656abff2655ea3216432baff6410a77f62f72036625700df618cfab1612065036029e0ea5f9423af5e59933f
  | 7, 4 => 0x9ee7200f9e973ce39dcd98c69dbf89be9d7cd1db9d0080ee9cf4740b9ce146989bbcfe5f9b291c169ac9eeaf9a7d73b99a610ae79a2d7b7f992ad461992a284c98630106965d278f964b5a889515d9ac94f8933b94c1844993cd9f9493788b2f9345e149926774859241ef53922a2e5091cd3e9491c7c61d90eed1d090b3b74b90a071369069c14a8ff455568fd54a878f5b40ab8efce0908cf1d9728ce78f538c9e72d38c58e9438c115cc38b6ec794889a1c76886ab2df87cc21bc87c4cf6d8765ed6c8734170386b042d186981ddb8687aeb3863508a885d40fba85b08dd785a091e5840e858a839f2b3c80c5dacf80778702804078108033d1dc7f5dffb9
  | 7, 5 => 0xb762f0afb6e4533cb6769e81b64ae254b5e349fcb53566ecb41bdfa3b3682c48b366aacdb33def40b331484eb2b1ba1eb2250ec3b1ed5575b1419ff1b0375f2aaf223068aeff2d8eaec567e3aeadce76ae08a91fade2fa2fadd8816dad551b1cace40d3fabe51739abd556e2abc93a66ab95585aaacb8ff0aac2f11eaabbcf99aa9dcc29a9df3dc2a9b34021a99b710ca8c42078a8a88f5da88cdbbea84f12f2a84eabcda78f0814a6f26c63a6a2b5e6a5a6b4aca583720da58046e2a56fde09a4a088c4a443a8c7a2ce3168a252f922a22f745fa1cb2f68a18c6593a15198b3a1454acba1451a55a0d53b08a0bb62169ff48b659fcc52739f9ebb499f5f5890
  | 7, 6 => 0xd6965d35d6950074d5d7a2ced5653317d553ec49d4201d1ed1ea9a3cd1e36423d160a645d122345cd0b127e4d0acc847d008aa5fcf291408ceef2316cecfcd40ce8d4acece52c4face02d0e8cd3587faccfd8431cc603af1cba2ea2ccaea9644ca5afc2cca575ac7ca3a6bcec75b9e0ac70ba5d0c573413cc5375be9c522e6d0c4fad20fc4821a33c459b9f3c41b66cbc3e14ac6c33ee7e2c307d8f0c2f4f898c276e94ec228986bc0a4267ec0662372bfe4b3a3bfced975bf55ea1abf431b9abeb7bba7bd32e713bce62531bc20aa84bc0693bebaa807cfb9f51aadb9bba6c6b98e8086b982c026b8e659bdb8ac05aeb8a22e58b87c77f8b7e418d8b799c159
  | 7, 7 => 0xf8172bd0f80397ccf7914169f760da4af65e095df657140df609668af53d8cc4f53a7fdff51082ecf414f67ff2c3a399f16c2f4cf10913a9f1063df3f0c47005f01d1233efe60341ef882dceeeac7819ee3af611ee22fab7ecfb3426ecace8f6eba9b53beb723650eb6ff03dea15b027e9a3dbc4e8df144be884c7c5e6a1530fe5fc240ae5c07ab4e4fb2e48e4b9276fe489b698e4784ceee4063d6fe3f418aee39fa026e3828b93e2f6cc52e2b34df8e269044ae251e373e20eb7c4e1ae80efde17f42ade1698dfdde07f51dc6c9a6ddc66beb4dc4db2cfdb77fd26db2a61e6db0dc7e6d9f44d75d97bde48d951a140d8f0e129d869ccccd8344ba8d6f12a17
  | 7, 8 => 0xffbd0d8efe156072fde5dfd5fd9f3052fd6f68affd09d6a6fc6db732fb679e49fb43d8d8fb3be1aefb03fd2ffa9d9133fa8b0680f9b19b2bf97e1a4bf973d25ff93b8d1bf93a33a8f85151b8
  | 8, 0 => 0xe269044ad5d7a2ce8fd54a8762f720361e29e5df
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x10071008000000000e8864880606002044020000024401008001210080c004090040200000061000008220100000c910080c00200144000021440200000000108000000018408000010020200210402000001c201000004001880c0000000002c90484030300100071008001202080400040044020023440200001000510080084324810000000000800000401000000002080000c921081000641004020003804200
  | 1 => 0x6488180000000018004000c402002000a205000000508200002038814006201440a0010006200000244010280011028814000000c20800000c9104000000708200000100410008418240a00000401020000001082000000284000000108208000000a101001904010280100214814004808240a000000610300000010810000000000800289004024132440303000000000010012324c0c00091924060041408201
  | 2 => 0x281000518280051200814008201440a000000210100000020810010432480c006201c40a000000810100190051028000000840c000001c20a0032402203001900110280000038404000100c40a000180a2050020a6490180081200814006499040a000180e20500188401028000a038814002881c40a00000000050010007102800c8038814004800440a00304c0205001a0031028010532081400000802060030406205
  | 3 => 0x200510280006008814002088040400310022050011a641028008d230814008400a40a000440e205001826210280040018808006210040200000c8105001a2051028010132480c00200144060030402205000822010180100234814008408240a00028022050019220901800c43008140064902406003448020500000050828000e100808000701440a0032406203002006490280080018814000101440a001000e203
  | 4 => 0xa205102800c5310814000000a20a0000041105000a0051028000002840c006481c40a00214802050010a4210280000324414000000420a00000c4105000006008280000018414000001c20600020062010001c01102800d0028814006000c40a003040a205001824010280040028808006081c40a00000c1104001a00110280000028408000010020a004200d2050008001101800c0028814000018220a00204c9203
  | 5 => 0x1924010280081008814004898840a001000a205000a00110280085018814006481440a00214412050010a0710280000024414004081c40a0031485205000820310280084008814000001020a00240062050008240102800c5200814004281440a0010440205001920110280012214814000801c40a0000085105000004088280041028814004210040a00000c5105000000308080000310404006281440a0020406205
  | 6 => 0x8020a0000084105000004608280010018814002080440a002040a2050018a0110280000234414000001a20a002400e2050008207102800c9018814004201440a0021402205
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 41 (i % 32)
def CV : Nat → Nat → Nat
  | 3, 0 => 0x0
  | 4, 0 => 0x402130b14131304120b11000203100f0e0d050c070b0a090807060504030201
  | 4, 1 => 0x1b0210020204021e1d1c1b04061a040406010318070216021802041918171615
  | 4, 2 => 0x161604042502230a1702091b152405230a040322210b0902200f020402021f0b
  | 4, 3 => 0x2022716260404022504
  | 5, 0 => 0x22d1a3534333225131631302f2e2d07040d042d2c050d131118130d2b2a2928
  | 5, 1 => 0x3a23310d173b3f033e1105043d2b033c300504321230113b3a3938370e023605
  | 5, 2 => 0xb043505350d1104441004043013232d163b041b11184342412e1e403b230504
  | 5, 3 => 0x4c342332024b4a090d0249313c48113234113a041f18054735134613451e132f
  | 5, 4 => 0x30453b1604272351504f3404073b2c484e0b022f23411a2e4d112f053305230a
  | 5, 5 => 0x344a56355523021a23470e04412b48540411532f02521a1e341b1848300e3445
  | 5, 6 => 0x2271e040405235623322851592d424c04323e1132412d580d1804572d041113
  | 5, 7 => 0x184a3230133a412d18370404325d342d5c36135b30183d47110734455a0b1504
  | 5, 8 => 0x3c044113232c11483a18335f10311a2e490441342e0e04163523215c5e042c5e
  | 5, 9 => 0x346047110d5c323830303b043512385b2634526004283e443723263a1151325c
  | 5, 10 => 0x526362183503235e3d615b1147041e5c05040d34491111045511484e04023f34
  | 5, 11 => 0x2e2d11183431564725300405112e18342913482e18331e1866041e6564350536
  | 5, 12 => 0x5613b040d3012412348344a11281834231841670505032b025421022d044711
  | 5, 13 => 0x362169045c11232c0d1868134148033058361e11040d4a482b04232a3c623513
  | 5, 14 => 0x11124104132f254a322c040759183723473e2e3e184123522c1b0d04473e0d23
  | 5, 15 => 0x1107322b33484d19280d481323564c273e13053e173b6a3403315d58053a2c3b
  | 5, 16 => 0xf033a2f526e33132e2e050b6d2d1858341312525004412b316c2e13436b0534
  | 5, 17 => 0x631232045529044c2f167028323c232e5c320464344830046f5711444a110d13
  | 5, 18 => 0x15187213711236050d494923486104046f3305414213334d2d342d351105043e
  | 5, 19 => 0x4a335c3258282c2f13716336231123322d3b1848344754040d2f042307234123
  | 5, 20 => 0x671a1e056f580d166104033e0419471104043e352318262b353136183467543a
  | 5, 21 => 0xd451835044104214535043e042d0e4a353b345023130f341e18351e04744a73
  | 5, 22 => 0x40477304134235c7618045e16292713172c3a2f0d75043212344a2d050d4730
  | 5, 23 => 0x62232f05510456307962157831502b2d042c601816582e05043e051135583504
  | 5, 24 => 0x7064044e2e412826233434320436660f54162d2f2b541b2c2f7a11114c320448
  | 5, 25 => 0x40e2b3334047d315c04637c622d500548115e181b5e5e0425307b2e3a164e23
  | 5, 26 => 0x2f3404474834237e237d112d184404052e350b0405052f3e04013518293b2112
  | 5, 27 => 0x62337f052e344a04042a2e610523305e47041816520b043e1104025805111104
  | 5, 28 => 0x28320d1311326812341b45182821320d135c2c11362f750e3b0412180d054723
  | 5, 29 => 0x2d2c3c3c43190e1111022d138135183a4a032335043718214780343e525c1318
  | 5, 30 => 0xd280b112b2e350534523c36113e2f2c2b2a0d0d2f045e8231313648337c0404
  | 5, 31 => 0x4e20370f4876642f0f2348041819160549580d34035e02833f132e124c413118
  | 5, 32 => 0x423e160d5c2332713136522c11644a86412b04352c3c09852d84135c182c4111
  | 5, 33 => 0x23340d1e2604050a11042f152b83055c2389150d054803883250110b87482104
  | 5, 34 => 0x131804413f30310411340d3255072b23302c04072c1952041e47053111250423
  | 5, 35 => 0x331852281145045b3b2b5023161e2818563b192c3b366f44044d1b13480e0d30
  | 5, 36 => 0x33054a048c8b1a1e0a1e873582342d110311030964133633178a1304043b4749
  | 5, 37 => 0x3522d0e353428053c2e0535512c323b3b33391104053b03045e26231e042323
  | 5, 38 => 0x3e59044e2e11251647112c054a3602332734235c16472d352c30281104130423
  | 5, 39 => 0x5112e4e5c330d23620461563b2d05632f4c04182e5e5e3c491743470530533a
  | 5, 40 => 0x34352e18491a47034a321105322d2c4134046211181141074107488d33042323
  | 5, 41 => 0x41138e551e2a0d1848302e044a2c4535110203384d503a112c352d0d04231105
  | 5, 42 => 0x329342d042348363e341e2d90627123633226418f39258e453d335e04180362
  | 5, 43 => 0x411805113e044843481223476f16588b033447034e35022d833418492f04162b
  | 5, 44 => 0x5954341804035c5d32381861344c1132350e314b
  | 6, 0 => 0x2662349205052f1148230d416705480d8b1e2c81054705910530045503050562
  | 6, 1 => 0x5648481e23040d3e63239256613e288511672d18935e3492182f232330810451
  | 6, 2 => 0x3f810598232912850505972c961311674e23341e13852f053e55268595943437
  | 6, 3 => 0x4805180523110d9b052331552323332330053a1e1e0d9a8505991e0423282723
  | 6, 4 => 0x34261e0450131e23231e74674b67561e05342d233f050d472e9d232d059c052f
  | 6, 5 => 0x933692262e852f951385950d23670d8523941e18340385610555740452412718
  | 6, 6 => 0x5c112332749e351e484123050d97268526489c41290533053340551e1e951e1e
  | 6, 7 => 0x922344231e309f0423552323050d410d111e4e8e9167480505182c853b856734
  | 6, 8 => 0x671ea2230d233e28920511670511a2a12e2aa00d3f1e48850d233452050d1305
  | 6, 9 => 0x523411e4848270d0526a38585852d26415548350d2d23260d35922f2f1e2348
  | 6, 10 => 0x555548231e234d7423954823485136052d9105853e4c232335670d0d41938505
  | 6, 11 => 0xda59205185e96332e05a423233c0d042385421e23051356052e0d3a4a232641
  | 6, 12 => 0x560405051e053323955c94742d35a6272d3267051148260d9392236741369295
  | 6, 13 => 0x5565792053f1e230523a83e23a7481e2c5c05852d183f352e2f040d48552b3c
  | 6, 14 => 0x189218231e0da955231e050d113b1e26051894558504332e050d0d0d411e0d04
  | 6, 15 => 0x4d3e05929235236726951eaa740d0405048123050d4267962612261e67a3055c
  | 6, 16 => 0xd23422305956748485612ab049345672352482328055623052d053555350d1e
  | 6, 17 => 0x2f0d2c7f110d0d503b23112313551234a53e0418a89a2c91346255263f05ac85
  | 6, 18 => 0x324123230d0d2c2623233f1805053f232797552c2f6752410d1e9652050d5c55
  | 6, 19 => 0x23a23305231e3a1e554851115c0555050411500556232f232341232c2e951830
  | 6, 20 => 0x110d8523053b1eac26a385633448ae059205ad3b11555c0d455e1e1e133e055c
  | 6, 21 => 0x5c1e2f0d321111554148a80d234e8105112d4829a80535a41e12952a23559e05
  | 6, 22 => 0x852341289a0d23550d483405368504471e92480d32320523483f2c6734230d0d
  | 6, 23 => 0x415e180585131885270505040d5292740d23955c0d0594372c356728513b3b0d
  | 6, 24 => 0xa83513050505310db02323412f05a74a051e550d053612275261acaf74262323
  | 6, 25 => 0x9c554e32342b3e5e1e0d5e56052d260d0d1335553a1167a83a040d05481e4874
  | 6, 26 => 0x1274b123300d0d6785859294230574133f044891931e233411a705180d289e26
  | 6, 27 => 0xd0d234167231e330d96050d0505670d95186705489a850d0d3f2f951e231e12
  | 6, 28 => 0xd353b235223320d68443a26b24755300585a73f35303623052f1e2e81051227
  | 6, 29 => 0xd5c813004304d0d0d23232330059c23230574232334341e3e2c05131e35053f
  | 6, 30 => 0xa895233e232c0d95042fb311043f0d0d235c234104263b2385182e3c05230d2e
  | 6, 31 => 0x933e2355130d1e958535050d0505273b050d052f121e0526953f557462630d05
  | 6, 32 => 0x56231e28954a0d051e55231e85261e110d41673e230d983650059594551e0d05
  | 6, 33 => 0x852348030d863f2385052c0555054c23a54823850d3c580505050574113f2304
  | 6, 34 => 0x50d23264835551e288105139567a52c0d9a8626b4340595124823890d283b2f
  | 6, 35 => 0x9c111e50042e8155950d040d28850534852341332336552b112c415c3c1e4823
  | 6, 36 => 0x1e4105053b673405488505a4350d0d47b7955655130d058505b6300d26b52348
  | 6, 37 => 0x3f1e48054867054856b9b8853367950541943323281e1e3b0d230d0d95673b1e
  | 6, 38 => 0x310d183c054585922341233f1e5ca705053058051e0533041e481e1e1eba3e11
  | 6, 39 => 0x1e050d3f0d85850d2341059c5504042f486785050485231104052623269a0d2b
  | 6, 40 => 0x3bbb56550d28482c11b167481e30a72326730d1ea42e1e050d054d123f555848
  | 6, 41 => 0x110d2318a32c131e550d932e810d233f0d364a1e05502305560d5c3367238845
  | 6, 42 => 0x555744c230548050d0534514155639405050d050da805bc951e2e5e33054804
  | 6, 43 => 0x62050d050d32046723a826b1582f2a5e55550d56232923231e302f230d1e2e67
  | 6, 44 => 0xd2385059a050513bd313f414e3547131233232b338848480d851e2c0d233223
  | 6, 45 => 0xd0d561105128541611e741e302641929605561e28959218120d2c94054a0d50
  | 6, 46 => 0x119e2e0d4a510555a77c552f0423525c18a23e36231e1e413548340526940585
  | 6, 47 => 0x56a54148234441053f700528a8281e3f34343a961118235227979e1323320d3f
  | 6, 48 => 0x955c050d4148058234939b0d48184805480d97058105050d325e0505233e0548
  | 6, 49 => 0x4558135be415b2c2f960d1e056794233e95740d058523956718941e9a3e3423
  | 6, 50 => 0x235c48053605321e853f280595050592134ec1922685853305c041950dbf3726
  | 6, 51 => 0x112d2355052311112c3a04624d521e940505362f04269c341e230505484c0d41
  | 6, 52 => 0x679323a348743041040d672628481e7c416355052f74850d2c115e3041412323
  | 6, 53 => 0xa862239695480d94954123482f04232e23413b3f352f5605561e231e2e483485
  | 6, 54 => 0x9c5c0d0523330d05ac230d3f360511413b0d5533040548050511811895672347
  | 6, 55 => 0x323053348230d35a8920481053b05303b3e230d5c552f8523050d2367559305
  | 6, 56 => 0x4826053e92812e18670432c2235c110d2d110d3b35050d92051e4295230d2881
  | 6, 57 => 0x2ca304950d30484829522a0d3323118562236731675623482c9595231e0d041e
  | 6, 58 => 0xa71e231e05411e050d1123283b1856c33b480d34812b303c5596a2ba05673e94
  | 6, 59 => 0x486705c5a41e0d1e055541239c04303b580d05031e472d610d1e13c435963504
  | 6, 60 => 0x30055534a72c3426611323111e6113742623040d322c331148940d2c37351e28
  | 6, 61 => 0x1e052305951e3b812a0555349723ac31058596a83523230d6735921118850545
  | 6, 62 => 0x526239c330d052323552381c6a5a4a3a481480548410da830855c183b23b105
  | 6, 63 => 0x67a30d0d05181e52232e1105950d2786262348301e48232305050528131e280d
  | 6, 64 => 0x2e0485050da723515085949555370d0d481e354a523405853f55486111052b3c
  | 6, 65 => 0x4231e1e2331042d0d1123850535230d554c05051e280d85110d0d0d0505340d
  | 6, 66 => 0x96930d5291053f135c2335183f23854e1e2623b7053f0d1e850d040d054d0533
  | 6, 67 => 0x231e23280d9513c78123052e233b0423411e9223230d053b1834050595860d56
  | 6, 68 => 0x48c0d4a8505a712551e18263587115026392c23484430050d95052352230485
  | 6, 69 => 0x42230da32323483f9a0d05a51e05059585362341282667854844050d05051e48
  | 6, 70 => 0x950548233e0d670592053b05055e2f4892672c48a42e18953a41a404850d0532
  | 6, 71 => 0x353523180d0523230d23052694ad674126054811c905850d48c805921e3b9318
  | 6, 72 => 0x2326342336a82311485c52920d2613110d051e0d67051e2c23a70d052d051867
  | 6, 73 => 0x3923a555740d05233b23051e550555a82f0d23239c481e0553124a2a0504553e
  | 6, 74 => 0x3b67263b5c41230d0d26054804282e2748453e95413b85ca67480d412f230513
  | 6, 75 => 0x232323122e052356044805459205556745481e0523050523055548051e95675e
  | 6, 76 => 0x50d04293ea42335052c0555356255972623cb480505959205a3274811411e05
  | 6, 77 => 0x1e3f6705230485283b9511613405340d672c232f2f3f3f23270d231e11053423
  | 6, 78 => 0xd05512805043e23235e055505180513480d051e2c5c920d2f555274233b6713
  | 6, 79 => 0xd742f1e23484894484892473ea3482667a22e2828232385630d1e51671e1e0d
  | 6, 80 => 0x67481e4b0518133423112a55353505343e413426285274412b0d3b3c299534c0
  | 6, 81 => 0x2f5205
  | 7, 0 => 0x239405057467059c23051e05cc23058196a826cc2348050d0d1e92230d230d48
  | 7, 1 => 0x94482348671e48237426671e054826051e05552695231e551e0d1e1e67230505
  | 7, 2 => 0x51e55054848a7054874260d969595481e2623a41e05050d0505850505cd480d
  | 7, 3 => 0x1e1e481e0d05261e05230d0d9285051e0505cc1e1e2348930d482685050d4823
  | 7, 4 => 0x810d96cd2648230d48921e48234826231e0d1e921e238548050d230d48551e48
  | 7, 5 => 0x480d1e2323260d550d23a805269567231e260d92746794480d059c0d230d48a8
  | 7, 6 => 0x48480d4895481e05480d480d1e480d23a4230d4885052605cd481e4894482326
  | 7, 7 => 0xa80d050592859c48480d4848950dcc81961e234893230505932623481e48a70d
  | 7, 8 => 0x3e488548231e0d1e92811e050d1e480d23cc0d0d05951e55951e48231e05051e
  | 7, 9 => 0x1e1e1e236705a794051e4874486705231ea8a42623051e230585550d0592cd05
  | 7, 10 => 0xd48a84848261e052348484805480d93261e051e053e48551e0d2623923e480d
  | 7, 11 => 0x523951ea726480d231e48481e1e239405050523265523052323050d05480505
  | 7, 12 => 0x1e05059c1e9285cc0d26810d1e9648481e230d054805050d480d0d0548051e0d
  | 7, 13 => 0x592480d0d05232623050d9c23050d232648558105969523671e23746705480d
  | 7, 14 => 0xd05851e0d05050d48cda748480d4894230d0d059ca41ea81e05231e488595cd
  | 7, 15 => 0x48931e2326054823261e05480d0d23059285a7480548481e2393482355a4a405
  | 7, 16 => 0x671e232648236723951e481e231e5505052305
  | 8, 0 => 0x4848484848
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 13 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_21 roots_21 5 s ws hint
  | 1 => checkCutEntry dom_23 roots_23 6 s ws hint
  | 2 => checkCutEntry dom_13 roots_13 5 s ws hint
  | 3 => checkCutEntry dom_29 roots_29 6 s ws hint
  | 4 => checkCutEntry dom_30 roots_30 6 s ws hint
  | 5 => checkCutEntry dom_15 roots_15 7 s ws hint
  | 6 => checkCutEntry dom_14 roots_14 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 8 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_31 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_21 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_23 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_13 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_29 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_30 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_15 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_14 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_31 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_31 goalM u ys) : RunD dom_31 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_31 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 3 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 3 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 32 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_32 : ∀ i, 32 ≤ i → i < 48 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_48 : ∀ i, 48 ≤ i → i < 64 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_64 : ∀ i, 64 ≤ i → i < 80 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_80 : ∀ i, 80 ≤ i → i < 96 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 80 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_96 : ∀ i, 96 ≤ i → i < 107 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 11 96 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 107 → Z 4 i = true := (range_split (range_split z4_0 (range_split z4_16 z4_32)) (range_split (range_split z4_48 z4_64) (range_split z4_80 z4_96)))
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
private theorem z5_288 : ∀ i, 288 ≤ i → i < 304 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 288 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_304 : ∀ i, 304 ≤ i → i < 320 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 304 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_320 : ∀ i, 320 ≤ i → i < 336 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 320 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_336 : ∀ i, 336 ≤ i → i < 352 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 336 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_352 : ∀ i, 352 ≤ i → i < 368 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 352 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_368 : ∀ i, 368 ≤ i → i < 384 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 368 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_384 : ∀ i, 384 ≤ i → i < 400 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 384 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_400 : ∀ i, 400 ≤ i → i < 416 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 400 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_416 : ∀ i, 416 ≤ i → i < 432 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 416 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_432 : ∀ i, 432 ≤ i → i < 448 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 432 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_448 : ∀ i, 448 ≤ i → i < 464 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 448 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_464 : ∀ i, 464 ≤ i → i < 480 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 464 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_480 : ∀ i, 480 ≤ i → i < 496 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 480 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_496 : ∀ i, 496 ≤ i → i < 512 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 496 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_512 : ∀ i, 512 ≤ i → i < 528 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 512 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_528 : ∀ i, 528 ≤ i → i < 544 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 528 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_544 : ∀ i, 544 ≤ i → i < 560 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 544 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_560 : ∀ i, 560 ≤ i → i < 576 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 560 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_576 : ∀ i, 576 ≤ i → i < 592 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 576 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_592 : ∀ i, 592 ≤ i → i < 608 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 592 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_608 : ∀ i, 608 ≤ i → i < 624 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 608 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_624 : ∀ i, 624 ≤ i → i < 640 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 624 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_640 : ∀ i, 640 ≤ i → i < 656 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 640 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_656 : ∀ i, 656 ≤ i → i < 672 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 656 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_672 : ∀ i, 672 ≤ i → i < 688 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 672 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_688 : ∀ i, 688 ≤ i → i < 704 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 688 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_704 : ∀ i, 704 ≤ i → i < 720 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 704 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_720 : ∀ i, 720 ≤ i → i < 736 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 720 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_736 : ∀ i, 736 ≤ i → i < 752 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 736 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_752 : ∀ i, 752 ≤ i → i < 768 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 752 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_768 : ∀ i, 768 ≤ i → i < 784 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 768 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_784 : ∀ i, 784 ≤ i → i < 800 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 784 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_800 : ∀ i, 800 ≤ i → i < 816 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 800 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_816 : ∀ i, 816 ≤ i → i < 832 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 816 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_832 : ∀ i, 832 ≤ i → i < 848 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 832 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_848 : ∀ i, 848 ≤ i → i < 864 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 848 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_864 : ∀ i, 864 ≤ i → i < 880 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 864 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_880 : ∀ i, 880 ≤ i → i < 896 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 880 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_896 : ∀ i, 896 ≤ i → i < 912 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 896 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_912 : ∀ i, 912 ≤ i → i < 928 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 912 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_928 : ∀ i, 928 ≤ i → i < 944 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 928 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_944 : ∀ i, 944 ≤ i → i < 960 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 944 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_960 : ∀ i, 960 ≤ i → i < 976 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 960 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_976 : ∀ i, 976 ≤ i → i < 992 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 976 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_992 : ∀ i, 992 ≤ i → i < 1008 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 992 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1008 : ∀ i, 1008 ≤ i → i < 1024 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1008 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1024 : ∀ i, 1024 ≤ i → i < 1040 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1024 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1040 : ∀ i, 1040 ≤ i → i < 1056 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1040 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1056 : ∀ i, 1056 ≤ i → i < 1072 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1056 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1072 : ∀ i, 1072 ≤ i → i < 1088 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1072 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1088 : ∀ i, 1088 ≤ i → i < 1104 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1088 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1104 : ∀ i, 1104 ≤ i → i < 1120 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1104 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1120 : ∀ i, 1120 ≤ i → i < 1136 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1120 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1136 : ∀ i, 1136 ≤ i → i < 1141 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 5 1136 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 1141 → Z 5 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z5_0 z5_16) (range_split z5_32 z5_48)) (range_split (range_split z5_64 z5_80) (range_split z5_96 (range_split z5_112 z5_128)))) (range_split (range_split (range_split z5_144 z5_160) (range_split z5_176 z5_192)) (range_split (range_split z5_208 z5_224) (range_split z5_240 (range_split z5_256 z5_272))))) (range_split (range_split (range_split (range_split z5_288 z5_304) (range_split z5_320 z5_336)) (range_split (range_split z5_352 z5_368) (range_split z5_384 (range_split z5_400 z5_416)))) (range_split (range_split (range_split z5_432 z5_448) (range_split z5_464 z5_480)) (range_split (range_split z5_496 z5_512) (range_split z5_528 (range_split z5_544 z5_560)))))) (range_split (range_split (range_split (range_split (range_split z5_576 z5_592) (range_split z5_608 z5_624)) (range_split (range_split z5_640 z5_656) (range_split z5_672 (range_split z5_688 z5_704)))) (range_split (range_split (range_split z5_720 z5_736) (range_split z5_752 z5_768)) (range_split (range_split z5_784 z5_800) (range_split z5_816 (range_split z5_832 z5_848))))) (range_split (range_split (range_split (range_split z5_864 z5_880) (range_split z5_896 z5_912)) (range_split (range_split z5_928 z5_944) (range_split z5_960 (range_split z5_976 z5_992)))) (range_split (range_split (range_split z5_1008 z5_1024) (range_split z5_1040 z5_1056)) (range_split (range_split z5_1072 z5_1088) (range_split z5_1104 (range_split z5_1120 z5_1136)))))))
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
private theorem z6_1472 : ∀ i, 1472 ≤ i → i < 1488 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1472 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1488 : ∀ i, 1488 ≤ i → i < 1504 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1488 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1504 : ∀ i, 1504 ≤ i → i < 1520 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1504 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1520 : ∀ i, 1520 ≤ i → i < 1528 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 8 1520 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 1528 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split z6_48 (range_split z6_64 z6_80))) (range_split (range_split z6_96 (range_split z6_112 z6_128)) (range_split z6_144 (range_split z6_160 z6_176)))) (range_split (range_split (range_split z6_192 (range_split z6_208 z6_224)) (range_split z6_240 (range_split z6_256 z6_272))) (range_split (range_split z6_288 (range_split z6_304 z6_320)) (range_split z6_336 (range_split z6_352 z6_368))))) (range_split (range_split (range_split (range_split z6_384 (range_split z6_400 z6_416)) (range_split z6_432 (range_split z6_448 z6_464))) (range_split (range_split z6_480 (range_split z6_496 z6_512)) (range_split z6_528 (range_split z6_544 z6_560)))) (range_split (range_split (range_split z6_576 (range_split z6_592 z6_608)) (range_split z6_624 (range_split z6_640 z6_656))) (range_split (range_split z6_672 (range_split z6_688 z6_704)) (range_split z6_720 (range_split z6_736 z6_752)))))) (range_split (range_split (range_split (range_split (range_split z6_768 (range_split z6_784 z6_800)) (range_split z6_816 (range_split z6_832 z6_848))) (range_split (range_split z6_864 (range_split z6_880 z6_896)) (range_split z6_912 (range_split z6_928 z6_944)))) (range_split (range_split (range_split z6_960 (range_split z6_976 z6_992)) (range_split z6_1008 (range_split z6_1024 z6_1040))) (range_split (range_split z6_1056 (range_split z6_1072 z6_1088)) (range_split z6_1104 (range_split z6_1120 z6_1136))))) (range_split (range_split (range_split (range_split z6_1152 (range_split z6_1168 z6_1184)) (range_split z6_1200 (range_split z6_1216 z6_1232))) (range_split (range_split z6_1248 (range_split z6_1264 z6_1280)) (range_split z6_1296 (range_split z6_1312 z6_1328)))) (range_split (range_split (range_split z6_1344 (range_split z6_1360 z6_1376)) (range_split z6_1392 (range_split z6_1408 z6_1424))) (range_split (range_split z6_1440 (range_split z6_1456 z6_1472)) (range_split z6_1488 (range_split z6_1504 z6_1520)))))))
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
private theorem z7_352 : ∀ i, 352 ≤ i → i < 366 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 14 352 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 366 → Z 7 i = true := (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 (range_split z7_48 z7_64))) (range_split (range_split z7_80 (range_split z7_96 z7_112)) (range_split z7_128 (range_split z7_144 z7_160)))) (range_split (range_split (range_split z7_176 (range_split z7_192 z7_208)) (range_split z7_224 (range_split z7_240 z7_256))) (range_split (range_split z7_272 (range_split z7_288 z7_304)) (range_split z7_320 (range_split z7_336 z7_352)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_0 : ∀ i, 0 ≤ i → i < 16 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_16 : ∀ i, 16 ≤ i → i < 28 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 12 16 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 28 → Z 8 i = true := (range_split z8_0 z8_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9 : ∀ i, 0 ≤ i → i < 1 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 9) : ∀ i < NN s, Z s i = true := by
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
def RootG (s : Nat) : Bool :=
  scr dom_31 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 6 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 9) (h : RunD dom_31 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_31 roots_31 goal_31 10 := by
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

theorem low_31 : Lower dom_31 roots_31 goal_31 10 := S_31.noCircuit

theorem low_63 : Lower dom_63 roots_63 goal_63 11 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xffffffff00000000, 5, 37)] (by decide +kernel) (by decide +kernel) low_31

def target (x : Fin 6 → Bool) : Bool := (18225219967109606495 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [0, 3]⟩, ⟨.or, [4, 3]⟩, ⟨.and, [7, 0]⟩, ⟨.and, [6, 2]⟩, ⟨.not, [7]⟩, ⟨.or, [8, 5]⟩, ⟨.or, [9, 1]⟩, ⟨.not, [9]⟩, ⟨.or, [11, 13]⟩, ⟨.or, [10, 12]⟩, ⟨.and, [15, 14]⟩], 16⟩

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

end PEqualNP.Outside.V_meta_129175__k11_aux

theorem PEqualNP.Outside.V_meta_129175__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18225219967109606495 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18225219967109606495 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_129175__k11_aux.upper, PEqualNP.Outside.V_meta_129175__k11_aux.lower⟩
