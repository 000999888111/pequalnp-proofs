import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_101543__k11_aux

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

def dom_110 : Nat := 0x5555000055550000555500005555
def goal_110 : Nat := 0xfcc0fcc0fc00fc00cc00cc0000000000fcc0fcc0fc00fc00cc00cc0000000000
def roots_110 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_111 : Nat := 0xffff0000ffff0000ffff0000ffff
def goal_111 : Nat := 0xfce0fce0fc00fc00eca0eca000000000fce0fce0fc00fc00eca0eca000000000
def roots_111 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_126 : Nat := 0x55555555555555555555555555555555
def goal_126 : Nat := 0xfffffcc0fffffc00cc00cc0000000000fffffcc0fffffc00cc00cc0000000000
def roots_126 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xfffffce0fffffc00eca0eca000000000fffffce0fffffc00eca0eca000000000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_110
def pairsG : List (Nat × Nat) := [(10, 42), (10, 74), (12, 76), (14, 46), (14, 78), (34, 42), (38, 46), (38, 102), (40, 42), (44, 46), (44, 108), (66, 74), (68, 76), (70, 78), (70, 102), (72, 74), (72, 76), (98, 102), (98, 106), (100, 102), (100, 108), (104, 106), (104, 108)]
def r1sG : List Nat := [10, 10, 12, 14, 14, 34, 38, 38, 40, 44, 44, 66, 68, 70, 70, 72, 72, 98, 98, 100, 100, 104, 104]
def r2sG : List Nat := [42, 74, 76, 46, 78, 42, 46, 102, 42, 46, 108, 74, 76, 78, 102, 74, 76, 102, 106, 102, 108, 106, 108]
def mpG : Nat := 0x7fffff
def pool6G : List Nat := [41842752506410, 110373819394662, 77129262443110, 77026587716170]
def xsM : List Nat := roots_110.map (· &&& dom_110)
def goalM : Nat := goal_110 &&& dom_110
def NN : Nat → Nat
  | 5 => 5
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xf4e039d680fe883179f1257225e570c205ba5ed8
  | 6, 0 => 0xf4e039d6
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaa000000aa000000aa000000ab41400001414000014140000141422220000000000002222000000005555000000000000555500000000aa000000aa000000aa000000aa011110000111100001111000011110282800002828000028280000282d555000055550000000000000000
  | 0, 1 => 0x1111000011110000111100001111
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x436205436805462705362505432105
  | 6, 0, 0 => 0x436205
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 24
  | 6 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 111 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3cf1c061db70300707e07e0c30e3e19a3ef3c491fff800
  | 0, 1 => 0x799704
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x1481016ddb71721f4fe47e9eb7efebbafed24491fffc96
  | 0, 1 => 0x511404
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 23 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 23 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 9 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 9 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 9 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 9 then wireAt i else 0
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_110 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_110 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0, 28), (0xcccccccccccccccc0000000000000000cccccccccccccccc, 62)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_110 == dom_110) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_110 goalM u ys) : RunD dom_110 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_110 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_110 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_110 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_110 roots_110 goal_110 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_110 goal_110 := by
    have h0 : isConstB dom_110 goal_110 = false := by decide +kernel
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

end S_110

theorem low_110 : Lower dom_110 roots_110 goal_110 7 := S_110.noCircuit

namespace S_111
def pairsG : List (Nat × Nat) := [(5, 37), (7, 39), (10, 42), (10, 74), (11, 43), (11, 75), (12, 76), (13, 45), (13, 77), (14, 46), (14, 78), (15, 47), (15, 79), (33, 37), (34, 42), (35, 39), (35, 43), (36, 37), (38, 39), (38, 46), (38, 102), (40, 42), (41, 43), (41, 45), (44, 45), (44, 46), (44, 108), (66, 74), (67, 75), (68, 76), (69, 77), (69, 101), (70, 78), (70, 102), (71, 79), (71, 103), (72, 74), (72, 76), (73, 75), (73, 77), (97, 101), (98, 102), (98, 106), (99, 103), (99, 107), (100, 101), (100, 102), (100, 108), (104, 106), (104, 108), (105, 107), (105, 109)]
def r1sG : List Nat := [5, 7, 10, 10, 11, 11, 12, 13, 13, 14, 14, 15, 15, 33, 34, 35, 35, 36, 38, 38, 38, 40, 41, 41, 44, 44, 44, 66, 67, 68, 69, 69, 70, 70, 71, 71, 72, 72, 73, 73, 97, 98, 98, 99, 99, 100, 100, 100, 104, 104, 105, 105]
def r2sG : List Nat := [37, 39, 42, 74, 43, 75, 76, 45, 77, 46, 78, 47, 79, 37, 42, 39, 43, 37, 39, 46, 102, 42, 43, 45, 45, 46, 108, 74, 75, 76, 77, 101, 78, 102, 79, 103, 74, 76, 75, 77, 101, 102, 106, 103, 107, 101, 102, 108, 106, 108, 107, 109]
def mpG : Nat := 0xfffffffffffff
def pool6G : List Nat := [78130394311242, 115875607104554, 115513888614986, 115755327300940, 42086641050982, 108917271700778, 42086641052262, 12546340703306]
def xsM : List Nat := roots_111.map (· &&& dom_111)
def goalM : Nat := goal_111 &&& dom_111
def NN : Nat → Nat
  | 5 => 3
  | 6 => 28
  | 7 => 18
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x721ee1d0184de1ce15ce7b9e
  | 6, 0 => 0xd3ebc1eacf9f697ecaaef334c82f8d049670b11b8e95274475e6d6c473b68874723dd47171347ed76d5a08c66c4e00b04f1df9b84b6feba84a9106df46480db3459a9f663d226d743bb6c6f535f5d5c834254caa1b6d42a21700baa211d6fcd10da3eced08037a6b05052e5e03679b17
  | 7, 0 => 0xee17d85bc853e5fac742b862a3f1d65796692c988425b93b796ac1ab6f700999552177dd4d5615d9459ad3662c92a79027bad6fd204bc7c71c7fdeee1a971b4c0ff5fcaa0bb7c113
  | 8, 0 => 0x8166842f
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcccc0000cccc0000cc000000cc00ff000000ff000000cc000000cc00ffff000000000000ffff00000000f0f00000f0f00000f0f00000f0f0cc000000cc000000cc000000cc00aaaa0000aaaa0000aaaa0000aaaaff000000ff000000000000000000cccc0000cccc0000000000000000
  | 0, 1 => 0xfcfc000000000000fcfc000000000f0f00000f0f00000f0f00000f0f00000000ffff000000000000ffffffff0000ffff0000000000000000ffff0000ffff0000ffff00000000ff000000ff000000ff000000ff00cccc0000cccc0000cccc0000ccccffff000000000000000000000000
  | 0, 2 => 0xffff0000ffff0000cccc0000ccccafaf0000afaf0000afaf0000afafccc00000ccc00000ccc00000ccc0eeaa0000eeaa0000eeaa0000eeaa00ff000000ff000000ff000000ffffff0000f0f00000ffff0000f0f0f0f0000000000000f0f000000000ffff0000ff000000ffff00000000
  | 0, 3 => 0xcccc000000000000cccc00000000fff00000fff00000000000000000ffff0000ffff0000f0f00000f0f0f0f00000f0f000000000000000003333000033330000333300003333ffcc0000ffcc0000000000000000ffcc0000ffcc0000ffcc0000ffcc0000000000000000ffff0000ffff
  | 0, 4 => 0xffff0000cccc0000ffff0000ccccfff0000000000000fff000000000eeee0000eeee0000aaaa0000aaaafff00000fff00000fff00000fff0f0000000f0000000f0000000f000aaaa0000ffff0000aaaa0000fffffc000000fc000000fc000000fc00cccc0000cccc0000cccc00000000
  | 0, 5 => 0xffff0000ffff0000ff000000ff00fcfc0000fcfc0000fcfc0000fcfcffff0000ff000000ffff0000ff00
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x5107081500510608051440c20406
  | 6, 0, 0 => 0x181442424d8014a74909c60052826ce318014a10909a60056440c2318060528908e60052845c2018014a25638c6005284542318014a11424c60042424cd318048a44908c6010284242318028f10908c600a24238d31802ca1090886
  | 6, 0, 1 => 0x1814a1026d8098a10908c600510918231851090c2301714a10908101c014a10994c6005923242318014a10988c6005844242318014a12008c614a11f0c231c014a10909e6
  | 7, 0, 0 => 0x14a1090c231c0605284242614a1097c231c52842424cc748528424231c5a8a10908c714a10908e31c528444908c714aa4424231c01442424cc6a0528424231c52842426cc714a10908c21c014a24238c614a12324231e714a10908c7
  | 7, 0, 1 => 0x14a11724231c52842423007
  | 8, 0, 0 => 0x14a10908c6
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 40
  | 6 => 46
  | 7 => 46
  | 8 => 40
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 112 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 6 0) :: stateWires n (ids >>> 6)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x1e0f18001e3cf00f000001e3cfff0007ffe0000e00fe71e1fc30000000001e3cc19ccd0c1b9b3f00f00000000001e0f18000000
  | 0, 1 => 0xfe00071fc000f1ff018e1e03c000fff8001fffffffff8000000fffffffffe000f00f007e01ffc01e0f181dde3efff0000000000
  | 0, 2 => 0xffffff81dde3ef1ffcd8e1f9bf0000f001c1e3ec19ccd0c1bfbf0ff0ff81fe003fff0fe7ffffc30e000071e0000ffff007ffe000
  | 0, 3 => 0x1e00001dc000fe0ffe0000000fffffff1e1fc30e00fe0000000fe1f0e7e221c1f1eff18000000f1eff1ffddffe0000007ffffff
  | 0, 4 => 0xfff0f1ffffe3efe00007fe0000c1fcfd8c1b9b3fe0ffe7fe1fff0000007001fc0c19fff8c1bfff0000007001ffc01e0f181dc000
  | 0, 5 => 0xfffffffe01ffc0fe0fff1fdfffffff007fffffc
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x55e5f1a795e3cf94f57e695f7cfff0a87ffea97aebafe79ebfc3514551a695e3cc39ccd1c7b9b3f94f57c00156855e5f18101428
  | 0, 1 => 0xfff0a87ffea97514501861403c000f578001568ffffffc101568ffffffffffffff94f57fe95ffc55e5f1a7dde3efff0a84100000
  | 0, 2 => 0xffffffe7ddf7ed3ddcd9e7f9bf55e5f1a7dde3ed3ddddbefffbf06b0a8016a003fffafe7ffffd7aeb0a879eaa83fffffffffffff
  | 0, 3 => 0x55e0a027dca16ffffffc101568fffffff9ebfebaebafe4101540aa1a0e58221c1fdeff7c101568fdeff7ffddffe0000003efea97
  | 0, 4 => 0xfff5f9ffffebffff0a87ffea97d7fdfd9d7bdbbfffffffffffffa80a567881fc0c39fdf9c7bdfbf94f57fe95ffc55e5f1a7dde3e
  | 0, 5 => 0xffffffff95ffcffffffffffffffffffffffffff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 52 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 52 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 43 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 43 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 43 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 43 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 6 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 6 => 15
  | 7 => 10
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0xf0db5112d28dd89ccfdb77eac26cde7fbbeb3acd8166842f78edba695e5363c95b2ea9d54cc217914b0dafb849331d91391223740f75349506e92cdc
  | 7, 0 => 0xb0028674ad042f439fe18c579ce335268d034d138166842f57a7aa6b4ec968ed39b575da36d61ca9
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x210012100c01000a1000610000000
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 20 (i % 32)
def CV : Nat → Nat → Nat
  | 6, 0 => 0x258c0282240
  | 7, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 5 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_110 roots_110 7 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 3 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_111 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_110 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_111 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0, 28), (0xcccccccccccccccc0000000000000000cccccccccccccccc, 62)]]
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
private theorem z5 : ∀ i, 0 ≤ i → i < 3 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 3 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 16 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_16 : ∀ i, 16 ≤ i → i < 28 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 12 16 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 28 → Z 6 i = true := (range_split z6_0 z6_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 18 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 2 16 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 18 → Z 7 i = true := (range_split z7_0 z7_16)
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
  scr dom_111 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_111 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_111 roots_111 goal_111 9 := by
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

theorem low_111 : Lower dom_111 roots_111 goal_111 9 := S_111.noCircuit

namespace S_126
def pairsG : List (Nat × Nat) := [(10, 42), (10, 74), (12, 76), (14, 46), (14, 78), (16, 80), (18, 82), (20, 84), (22, 86), (24, 88), (26, 58), (26, 90), (28, 92), (30, 62), (30, 94), (34, 42), (38, 46), (38, 102), (40, 42), (44, 46), (44, 108), (48, 112), (50, 58), (50, 114), (52, 116), (54, 62), (54, 118), (56, 58), (56, 120), (60, 62), (60, 124), (64, 80), (66, 74), (66, 82), (68, 76), (68, 84), (70, 78), (70, 86), (70, 102), (72, 74), (72, 76), (72, 88), (96, 112), (98, 102), (98, 106), (98, 114), (100, 102), (100, 108), (100, 116), (104, 106), (104, 108), (104, 120)]
def r1sG : List Nat := [10, 10, 12, 14, 14, 16, 18, 20, 22, 24, 26, 26, 28, 30, 30, 34, 38, 38, 40, 44, 44, 48, 50, 50, 52, 54, 54, 56, 56, 60, 60, 64, 66, 66, 68, 68, 70, 70, 70, 72, 72, 72, 96, 98, 98, 98, 100, 100, 100, 104, 104, 104]
def r2sG : List Nat := [42, 74, 76, 46, 78, 80, 82, 84, 86, 88, 58, 90, 92, 62, 94, 42, 46, 102, 42, 46, 108, 112, 58, 114, 116, 62, 118, 58, 120, 62, 124, 80, 74, 82, 76, 84, 78, 86, 102, 74, 76, 88, 112, 102, 106, 114, 102, 108, 116, 106, 108, 120]
def mpG : Nat := 0xfffffffffffff
def pool6G : List Nat := [59503658027562, 110373819394662, 77095571705932, 77198248267878, 114651507870284, 114479067713610, 66204310326314, 107881897283658, 77198250355302]
def xsM : List Nat := roots_126.map (· &&& dom_126)
def goalM : Nat := goal_126 &&& dom_126
def NN : Nat → Nat
  | 4 => 1
  | 5 => 9
  | 6 => 66
  | 7 => 32
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x5087ee44
  | 5, 0 => 0xf5770965d70de3c9a702775d7dd1023665a4bd144f0740cb17fd685116cea16906cfc67b
  | 6, 0 => 0xecb8ac17e399ed5fe28b4b38e0379701df64ab5bde441b76cf097fc5cd1679a0cbfa0de6c44f0aa1c1f74436c0e5ddb8b9965a73b8444e32affe837bafdfe764ae5a0ed7abe7c392aab263cf9ebf6ca19dcc27fb9a69ac31990ca5d290d1d5398eac80a88db2902d8870eb768329b9df7f9779e17e52b9237bebb8af7bbf91bd78a8109f74da41bc6fb17db66dbc22206d492a8269682eb66806fd8b672c3e165de93095556cd20e52bfc12f4d2160bd4c3355634b11270d4ae60c5247d0e34d4417b55b3e2ba486365b9890321fc6b12f2285752ded25b22cc3c1982c0bc92f1fd30ae51f376cbd16aba0df0ff5d7330ec077700794ed70065f8dad0114de3f
  | 6, 1 => 0xfdfd1678ed920626
  | 7, 0 => 0xffa47019fb022fcedbd5818cd37497c9ce5d6c26caad8994c9dcc0d1c4b9451aafb03a38a95904f99f0900429ea5623e9629d1cc8a8e20287d93125077c76deb743552236b3ea21160b05f565f4485974900c2cb47cb630844996c483b20f4e134e3af232faee1db2ebb9d352cdfff6127880699183a16db17d70c30112cbf77
  | 8, 0 => 0x14e06d24
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x8888888888888888888888888888888955551001555510015555100155551002828282828282828282828282828282855550000555500005555000055550000aa00aa00aa00aa00aa00aa00aa00aa0111111110000000011111111000000002a282a282a282a28220022002200220055555555555555550000000000000000
  | 0, 1 => 0x88808880888088808880888088808881514151415141514151415141514151422002200220022002200220022002200505050505050505000000000000000008080808080808080808080808080808111111111100110011111111000000002a002a002a002a002a002a002a002a0055555555000000005555555500000000
  | 0, 2 => 0xaaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa1414141414141414155555555555555540000000000000002aaaaaaaaaaaaaaa91111111111111111111111111111111aaaaaaaaaaaaaaaaaaaaaaaa0000000155555554000000000000000000000002820282028202820282028202820282050005000500050005000500050005000
  | 0, 3 => 0xaaaaaaaaaaaaaaaaaa00aa00aa00aa0154015401540154000000000000000002aaaaaaa88888888aaaaaaaa88888888d500550055005500550055000000000000aa00aa00aa00aa00aa00aa00aa00aa1414141414141414141414141414141400000002aaaaaaa800000002aaaaaaad5005500550055004400440044004400
  | 0, 4 => 0x8888888888888888000000000000000141414141414141414141414000000002222222222002200222222222200220055445544554455445544554455445544a8a8a8a800000000a8a8a8a80000000141414141414141410101010101010100282828282828282800000000000000055555555550055005555555500000000
  | 0, 5 => 0xaaaaaaaaa0a0a0a0aaaaaaaaa0a0a0a141414140000000014141414000000002a2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a555500005555000055555555555555558888888888888888888888880000000155555555111111115555555511111112aa22aa2000000002aa22aa20000000055555000555550005555500055555000
  | 0, 6 => 0xaaaaaaaaaaaaaaaaa0a0a0a0a0a0a0a014141414141414155555555555555556aaaaaaa800000002a802a800000000055555555550055005555555555005500aa00aa0000000000aa00aa000000000155555554000000011111111000000002222222222222222220022002200220011111111555555551111111155555555
  | 0, 7 => 0x555055500000000055505550000000000000000088888888000000008888888941414141414141414001400140014002aaaaaaaaaaaaaaaa22222222222222250505050500050005050505050005000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x40c20405
  | 5, 0, 0 => 0x811134050081103c050040ce080510308d00c60081092c050040c5280500424508052040c704060060c50805
  | 6, 0, 0 => 0x2040c734031c07440c550060040c551901802047051c060152041476d802041db00c60040c769901802040c53c060081051d801802045d01c060165481031d805440c51c260040c70803180548103154600810350031804c40c51d26
  | 6, 0, 1 => 0x810316b0180a840c50806004a4314701802280c51c060081033870180103142027600810398701802040c594060041476d9018020490534060040e314701802040c788060081031c085808040c51c060040c508d01802047c51de6
  | 6, 0, 2 => 0x3413314701805440c51d960040c7640318810314d02772040c508d01c010314250060040c51f201801031c268060081031710180103147c00600810351a0180bc40ee1c0601d1031470180103b4508060152040c73180b080c51c06
  | 6, 0, 3 => 0x40c51fb01802040fa1c060162040c701802040c5e676008103e0701802042451c06008103dc731802060c51c06008103b4b0180d881031c0600414709b0180103d451c0600810551b01802040d11c0600810769b0180b152031476
  | 6, 0, 4 => 0x152040c7698013c0c51c06
  | 7, 0, 0 => 0x2045c314701c810314701e72040c51d401c81031472c070152040c51d802040c700c62040ed14701ea2040c51c074c810314701c810314702772040c51c201c81031476c072040c540701c81240c51c072040f714701c81031473407
  | 7, 0, 1 => 0x2040c51da01c02041476c060040c51c201802040c550062040c5e4701c810314764070081031da01952040c51c072040c51c049c8103cc51c072047c314701f42040c51c07bc810314701c810316e1c072040c51c031c01031476406
  | 8, 0, 0 => 0x2040c51c06
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 34
  | 5 => 40
  | 6 => 46
  | 7 => 46
  | 8 => 40
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 127 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 6 0) :: stateWires n (ids >>> 6)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x387306c3ed5b000007fe07ffb1c07c671b719c000007fe07fe0e0380781c7e1f0380006c380001c07c00006c1bfffff80000000
  | 0, 1 => 0x7006036d1b1c07c671b7d9f0000000006c1b1c07c0000000000070060361180380006c380000000060187c1fffc007fff8000
  | 0, 2 => 0xfc3fc7f1f7f9f1c07c7fffffff000007ffffffffc78cf93c12a4fffffffff8000ffc000000000000070661b711c000006018701c
  | 0, 3 => 0xffffff81c7e1fe038000000000fff8cffff92a4e0380781c00001fc7f87e381e0e3f8398e48e63003ff80007fffe038000006c1b
  | 0, 4 => 0x3873000000001c07c671b00000380006c3ec1be3bf37edfff5f1f80067db80001c07c06036118e3f8380000000fff807fff8000
  | 0, 5 => 0xffc7c7ffff19c1c000671b00001f87f67dbfddf000007fffffff0387306c38000ffc737fffed5be38007edf8000000007ff87ffc
  | 0, 6 => 0xfffffe71b719ce3f83ffffffffffc00781c0000fff807ffffe1fe0000781c0000ffc0006c380000387300006c1bfc7fff93c7fff
  | 0, 7 => 0xfc0007f1f00000007300006d5b1c07c6018701cfffff86c3ed5b1c000671b701c
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x278f32ecfed5bb36bbffedfffb5c97c671b719c9262affe07fe0e93957a5dfe1f278402ecfa4097d9fd6f5ffd9ffffffd5b25bf6
  | 0, 1 => 0x258f12e4fed1b7d9fd6f5ffd9f210912a4dec1b5c97c4512519404870260b6118278d12ecfec1b691956a5dfc1fffc407fffa409
  | 0, 2 => 0xfdbfd7f5fff9f5c97c6f5ff59d000002a4da409d870cd13012a4fffffffffffffffc4055b200004c974661b711c481146219701c
  | 0, 3 => 0xfffffffffffffe939550105a16fff4cffffb6ade93957a5dfe1f16c6a85a201e0a368398e48e63003bf80005bf6e93957a5dfe1f
  | 0, 4 => 0x278f3048249525c97c671b719c278d12ecfec1befbf77edfff5f7f8406fdfa4095c97c671b719ca368390a00a62fffd57ffffe1f
  | 0, 5 => 0xffd7c7ffff59d5c840671b20087f9ff6fdffddf9262affedffe9278f32ecfed5bffcf37fffed5bef8407edfa409da73efff97ffc
  | 0, 6 => 0xffffff7bb7bfea3683baedae6bffc407fffa409fffd57ffffe1fe90007a5da409ffc407fffa409278f32ecfed5bd87bfd1305bf6
  | 0, 7 => 0xfd8407f5fa409000b3000049525c97c671b719cfffffffffffff5c954671b701c
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 52 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 52 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 61 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 61 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 61 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 61 then wireAt i else 0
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
  | 6 => 27
  | 7 => 15
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0xf6298d17d6fcded5d53f521ed2f2f7e6ce9bf512c88e5051b612a3dcb03bfec1adb1ba19a419e321907d6bac817553a1803ff3de72eecb345204903b447971ea442820143376c0a4233de51b22bf42192208855814e06d24144a126210878fbf0be9289f0bd32a63025151a7
  | 7, 0 => 0xef1d8f74dd5a9d66ce630649be7047f6a6db65159eb586be91edaff88ed5037663fab46e635d6ed14d54fdfa45cf79b5407e183814e06d241007ca6d
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0xe1000a1001210050100c0100021000000006100
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 20 (i % 32)
def CV : Nat → Nat → Nat
  | 6, 0 => 0x19e29be80b3f37590b288
  | 7, 0 => 0x49249249249
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_110 roots_110 7 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_110 _ hc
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
private theorem z6_64 : ∀ i, 64 ≤ i → i < 66 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 2 64 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 66 → Z 6 i = true := (range_split (range_split z6_0 z6_16) (range_split z6_32 (range_split z6_48 z6_64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 32 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 16 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 32 → Z 7 i = true := (range_split z7_0 z7_16)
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
def pairsG : List (Nat × Nat) := [(5, 37), (7, 39), (10, 42), (10, 74), (11, 43), (11, 75), (12, 76), (13, 45), (13, 77), (14, 46), (14, 78), (15, 47), (15, 79), (16, 80), (17, 81), (18, 82), (19, 83), (20, 84), (21, 53), (21, 85), (22, 86), (23, 55), (23, 87), (24, 88), (25, 89), (26, 58), (26, 90), (27, 59), (27, 91), (28, 92), (29, 61), (29, 93), (30, 62), (30, 94), (31, 63), (31, 95), (33, 37), (34, 42), (35, 39), (35, 43), (36, 37), (38, 39), (38, 46), (38, 102), (40, 42), (41, 43), (41, 45), (44, 45), (44, 46), (44, 108), (48, 112), (49, 53), (49, 113), (50, 58), (50, 114), (51, 55), (51, 59), (51, 115), (52, 53), (52, 116), (54, 55), (54, 62), (54, 118), (56, 58), (56, 120), (57, 59), (57, 61), (57, 121), (60, 61), (60, 62), (60, 124), (64, 80), (65, 81), (66, 74), (66, 82), (67, 75), (67, 83), (68, 76), (68, 84), (69, 77), (69, 85), (69, 101), (70, 78), (70, 86), (70, 102), (71, 79), (71, 87), (71, 103), (72, 74), (72, 76), (72, 88), (73, 75), (73, 77), (73, 89), (96, 112), (97, 101), (97, 113), (98, 102), (98, 106), (98, 114), (99, 103), (99, 107), (99, 115), (100, 101), (100, 102), (100, 108), (100, 116), (104, 106), (104, 108), (104, 120), (105, 107), (105, 109), (105, 121)]
def r1sG : List Nat := [5, 7, 10, 10, 11, 11, 12, 13, 13, 14, 14, 15, 15, 16, 17, 18, 19, 20, 21, 21, 22, 23, 23, 24, 25, 26, 26, 27, 27, 28, 29, 29, 30, 30, 31, 31, 33, 34, 35, 35, 36, 38, 38, 38, 40, 41, 41, 44, 44, 44, 48, 49, 49, 50, 50, 51, 51, 51, 52, 52, 54, 54, 54, 56, 56, 57, 57, 57, 60, 60, 60, 64, 65, 66, 66, 67, 67, 68, 68, 69, 69, 69, 70, 70, 70, 71, 71, 71, 72, 72, 72, 73, 73, 73, 96, 97, 97, 98, 98, 98, 99, 99, 99, 100, 100, 100, 100, 104, 104, 104, 105, 105, 105]
def r2sG : List Nat := [37, 39, 42, 74, 43, 75, 76, 45, 77, 46, 78, 47, 79, 80, 81, 82, 83, 84, 53, 85, 86, 55, 87, 88, 89, 58, 90, 59, 91, 92, 61, 93, 62, 94, 63, 95, 37, 42, 39, 43, 37, 39, 46, 102, 42, 43, 45, 45, 46, 108, 112, 53, 113, 58, 114, 55, 59, 115, 53, 116, 55, 62, 118, 58, 120, 59, 61, 121, 61, 62, 124, 80, 81, 74, 82, 75, 83, 76, 84, 77, 85, 101, 78, 86, 102, 79, 87, 103, 74, 76, 88, 75, 77, 89, 112, 101, 113, 102, 106, 114, 103, 107, 115, 101, 102, 108, 116, 106, 108, 120, 107, 109, 121]
def mpG : Nat := 0x1ffffffffffffffffffffffffffff
def pool6G : List Nat := [109084437467238, 59503673026346, 115875607104554, 115582823649356, 115582876527178, 42086908121190, 78199382223434, 12521025840426, 66204310326314, 110377323603302, 115755327300940, 78297778890086, 115582823977034, 78199327969356, 77095521440074, 115707277037644, 77198267589990, 78297779284582, 55088446776618, 115755346307658, 110183613878374, 110184050085990, 107882184647978, 110378131139174]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 6 => 35
  | 7 => 436
  | 8 => 406
  | 9 => 30
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 6, 0 => 0xf655f9d6e7ac0757e2538373df4548b4d3afd156d12d4ba0cbdd043fc609fba4c5b39e72c514c56bc405e489c067cfb8b96108cfb36cc8c7b1c02771adf4fb339e5a1db6907e80cf8e1047857fabbe91594311d4591270ca561f301d4a722e714a219f00424eec8e3e3fb4f1386e5ce617f6bf5a133958aa0d342cc50bd235aa0863b3ff03eb20ac02855bad
  | 7, 0 => 0x258e4f9923a126b0237cdf75233f954d23283cb82304fb0d22ee679720ae5540201b7f3d2014f6c61f53d4e01f055ef91df8bd821cce60921cbc460c1c87835a1c71e48819edad7f19dea58d19a37236179f56e016cd84bf15ff762c15e1007b15622a0e14e9bf22146ac20b1451c209132f3bae130d36ff12a98643124f981e12456c1d122f385d11ed677b10c2f50510820ec2103c737d101329a20ef32bf10d69f8b30cd142340c7697f70b37ca880b1c734109e8b8d709b6b717091f35f4089a90f107b3f6a50777ed7d06be605806702c4b064302cb05386cf70508f76c04c8ed3704c274a204b3b9c503afe77802d6b59701d9bbc600e345410098b853
  | 7, 1 => 0x4be2eb4c4b2032574b1f58a54af6c6034ad9551f4a77870c496638ed493c112546ec3db94634331745f0d75245eb763a4567e38b452fd3f84474265b442d4923428bfec14282088a4128b8583fa462ac3e2c905e3d45f12b3d459d153d0b30453c1464d73b0067963a67699537754f5e372418d336b1bf2b34b1ebf2348dc0ab341521d833a2557d335465c832bf066232607e9c30e893b330cc821c30c187482fa440a72f9746aa2f591bec2edfd7012eae8b412e67ae092d3c4e342cc663a72ba14e5f2ae324b12acf5be02aafe87f2aaf75172a9d29d62a887ea829e34875293a71f928e734462799272d27805611274327e3267858ab265d765726041914
  | 7, 2 => 0x6e94f23d6e7d7d3d6cfe579d6cf2899a6c8a5b1b6bc734426ba5a53a6b828e3b6b34f9f16b12ba756884795d6880bd9d686eb7e96802e2e567f50e076566451d63d279b562ed7c3f6289c89c6227006461125dfa5f24d4995ea09d295dfc1d035dd1ec855d81b6995cee02c05bf9ce315be1c1aa5bc3d2cd5bc1c96e5b8ca6ef5b72c7095b56835f5aa9b1995a0910cb59df87b459a7643759775ad4593f69f958e63e3957e3f66c574f01735708243b56cf2e8f56b3e7e0563011c75476faa35428944e53fe502253e2c52953a4f46553877f1852bede43522f72ed52078a4f5143c95d50bcc399508cb81250833f634f27baa24edfaee24e50438c4dd64c17
  | 7, 3 => 0x983c5c4796f5d517963681c894e7b6df949f996d9316a5b692f47ab5928f374991d10b0190faa97290f0952e8df1178d8de4625f8d1a424e8d01ff228cd964bb898c180c8973e9a488dc4f8288856b3a8850a225884a06e788059db18799327c876543ae8750cffc869d62e48698f625852758b684a63bd983b3d1098395fa128341da238159c9f08031dae57f16c98d7ebd748f7eb5b3787ea23caf7e36fe467e36f1407e1cc0b37e0913087ddc08ac7c5a822b7bbd82d77b6057077b205a2c79f6d08479f31e1879a807f879945916786ac26e78273e627713c9a176e2be9a76547652746f70fc708c04e0706e710570509656701ae59e6f61bd9c6eb8d1a7
  | 7, 4 => 0xc1609695c0c99b53c0666588c038cd43bf83f7c1bf7ad17dbf3e9b05bdc34a52bd816734bcf52ed7bba7e2a8bace1b3bb9355c5ab7c8b347b7a1f54db745e89db5c72fceb5a4d64fb5422f97b2ab907ab1d82ae6b0c7f7c4afa095e0aeb1f0d4ae42d19aadf88a58adbefb81ad89a750ad3a037dacbd1471acbb7031ac93430fac65e7a8ac05a4c8abc06816ab8d39dcaa1d5a1ca9c19100a9be5ca7a9b0b1b9a8d2b317a84c7657a7f529a7a7ae4c6fa6b6a45ca610798ba5df2d46a5475634a46037bda1af4b50a1237ddaa110647ea0c6f477a020cf0b9f4387189e57715f9e4b06549dede79d9dbfc3e49d3b690a9c1b8ba89b0e5f319ab3a5e79a8db0ae
  | 7, 5 => 0xe48d0c5be485ba91e453c108e3fe676ce3d9d697e2e37376e2e25028e29b2344e1d46842e11b01c6e02ea024e01c9ac7dfdf8bdfdfc005fcdedfcd84debbf3e3de50faa1dda7b50cdd5f9754dc31a644dc2f9540dc198727db17a115dae8fa02da094ce3d9c529f5d9616ea0d79fc674d72631afd71006a7d6cee20ad633f60ad508b2f7d40d082cd3628168d34c6c91d1967083d16d7dc2d00e54e5ce143b7dcd88a925cd679067cd2dcdf1ccb6972ecc057ca9cbedf5bbcb761153ca971e20c952a32ec945605bc85e1addc7e18662c72e71cbc671ebdfc647bb61c61e73d1c56630fac55a2346c5321e52c490a242c43be9b6c42598aac24e5a2fc1ef4465
  | 7, 6 => 0xff27f417feff169ffdb3b671fc792c06fc699d43fbaa49f4fb7822e1fb44f4a7faa06856fa89ca35fa4d8e88f9573119f92d4356f905cab7f8b26794f88a6de2f860be5ef85763bff7481018f72cb833f66e5f27f5ef30d3f5c84f53f5aa601df55b6da7f48dc47df417d57ff29d48ebf1ee5b8bf19ff405f0f5b7c2f09c7637f05a6807eefdf988ee9f484bee630395ee587d50ee232b98ee0f2c2aedb1d2a7edad30f2ed8889f2ebd00131eb81f638eb3b1900eab89a10e9d2a346e8b96856e8a85c02e603d098e5fdd998e5abbc3a
  | 8, 0 => 0x2617efd52603f20d25050bbd23c8f7f1237cdf752197367120e76f1520d53b2f20d44a15209f67772073dbac1f233dd11f1de2f31dedaf2f1d6cc1251d29cf891cf51ab41bcad3701b5837d81b23c1681ac0a687194af0fa19056fde17ba41ff1795e89715ecdf7b15dc6f6415c9f8f41526407d14e4c638143b447a13e03d401203cd3d11f56dd811a74fbc1134d98b1133706110fb98ac100673930fccaf800f3fa5900e2d22880e0815b50dadfa5a0d0a4b990c5d09e50c0d30c80bfe0a830b8bc3500a1fa6d609de22d109362f25090539cd089092cb0833f08107db97c8072f7f9a0449746d039fa6b502211b0c0207384501203cb5011ae94c00274461
  | 8, 1 => 0x56f6dacc56e4d51856bc14ea5627727b54faa4b652f4ce4052d9dbb352c74340528778155259d3f651b693ab5169f3c24fd860234f47666b4ef8d9b44d625a1e4d1f0d0a4b7de2204b68370a4a3e1242493fdda94884a17c485d3356479eb2bf4732c7a14719203d454ab35b451c491b435eeaeb43007ac44210a9cf41a5e610416b83fa4129e34b40fbaa5140bb73743ff68f7c3f6bf1183ea9d6383e95daab3e8e344a3d5b38783cecc7523c82caf53c1a0eb13a5d6d8d39ef3d0e392c4c5d38b59803377c809f3758d8c136703f8936650291360b263134f2412834ee810e3157935130ef0df92ecb0af82e5ad0f42de250752dc2dfc42b1fd48528e43b1e
  | 8, 2 => 0x7e439ce07dbe67387d7af2fe7c5cd0ed7bf5a68f7b560a617b4f81ea7a915ed17a7d5151796de2c779413ee278bbf1df789c2ad6781bbe887761408c775fe21d75f4203775ae762f757c98e9757993917546e97a74b531aa74a06e04744b2fc67432ac4a71ed8a39709f29e06ffb47d66e9f6f316ddf9bf86ddf391b6dc9ac696d7021b16ce1db266ccba2d86a43e0666990f250698745fb6810f87c6633c4bb65a9e5546589e6d0650d0185640b0b2162e4a8246256236e61ea5a3f61aab76f619d587e61437d3a5ffebdc45fe8db155f42f66a5e76f40d5dfdfb1f5df314645dd1ec855d220a4f5cf92bd15ccd19515c09abb45b104e755a659f5158d9d417
  | 8, 3 => 0x9f665d639ed6f20d9ea809f79e7fde839e57715f9ddc40279d99e6009d88b8ae9d7dd3be9d74f3089c2db8489b2729919af4a6149a6fb1559a24df759a1ae87b99f3538199e605dd99563c299953801d988a940b9856c76d980b9786973ed5bb971576b396bfd52d95f6170293ed392e93bd7363936e5d7d92e0a5cc92b76c1d924c0e4492251e7690bb5efa9016997d8f0439188ed83cbc8dbb17a38d7050208cf9d90f8b313f378a59084f8a31c075887fc3178836d17687d44ae6878bfb77873a78128679d8ee85618e7785096e7584a4eb0984554d6183f51b858335bccb82912c538245fc6c81825f1680761e007fdacc907f4e6f717eb1fcf27e66cd0b
  | 8, 4 => 0xc88e04d1c7b2b977c78ef939c6d80480c665ab70c647bb61c5d12534c57e8c6bc4fea445c3c94e1ec397ce49c28895cfc24a4dcbc23db30dc1162fb5bf932072be9151c1bd29a123bca76cc7bc493651bb57e24fbac7e909ba6412eab94a71c2b8d96746b87c35b6b873dd03b7304f88b6b87180b6ad522db63c66bbb29d1a79b270e6dfb1b9b89cb12b8a76b0ba412eb074c118ae42d19aae13f666adeac070adb40031acd12ef0ac857047aba938e9ab8d39dcab8343f3ab74272cab2d49f4aaf8f363a8d2b317a87d0737a787170ba7451c10a6b6a45ca69ea38aa5979a20a54897d8a445f1fca4219285a390573ea22ad984a1f93924a0580e3aa01ea369
  | 8, 5 => 0xf2301733f0ca0198efced22eef8f5aa1ef463ff4ed407379eb9a0147eb937f53e9b49d18e98d012ee8509b6ce7919837e6b6c017e5b3348ae4fa4eb6e48b24f7e3e7eb29e3db6be9e39c45fae11b01c6e02ff8c6dffc3c88dfdf8bdfdfdc66f4df333469df3041e7df281c36ded08536dd836026dd4e61d9dcae7700db9cc1d4db22e5a3db17a115dad0c3ddda67937eda3bba91d980a4dad92f797bd8a058a1d85ec19bd76b586dd744e4e4d7202886d64c5e49d5a17579d5785759d56e1b5dd4950c5cd46d5c29d3e96be5d2ef3c3dd220727dd2093797d18f0176d0a04b2ccee4c0d7ce88a557cdfdc547ccaea0ebcaa8a944c95ae30ec93813c2c92832a7
  | 8, 6 => 0xff42f187ff27f417ff1600c5fea82cddfe9888c1fe1aa226fdcbb131fcfd74c7fc481500fc1715cdfbd7cab9fb8c9ad2fa8ae9a3fa3b72c5fa15893bf6ba45b7f60d202bf50052a3f4e5aef1f43ab31cf3481209f29d48eb
  | 9, 0 => 0xfbb07c3ff98822def7e6f7f4f1b3c92fd54d50f2cd3d5fe9cd087d4bc56e85b2b777c4cfb398956eac905a35aa83b7fa904481bd85e9baae6992b6f7475dbbe84328eb013f2081f13d421e4436c21e23343d60ba31caa44b30be63352efa42272eaf124019d9378511f2fca40ebf39420c51f0e90542e9eb
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0cc33cc33cc33cc33cc33cc33cc33cc33ffff0000ffff0000ffff0000ffff0000fff0fff000000000fff0fff000000000fc00fc00fc00fc00fc00fc00fc00fc00ccccccccccccccccccccccccccccccccaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaffffffffffffffff0000000000000000
  | 0, 1 => 0xff00ff0000ff00ffff00ff0000ff00ff0ff00ff00ff00ff00ff00ff00ff00ff0f000f000f000f000f000f000f000f000ccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0fffffc00fffffc000000000000000000ff00ff00ff00ff00ff00ff00ff00ff0033333333cccccccc33333333ccccccccffffffff00000000ffffffff00000000
  | 0, 2 => 0xf0f0f0f000000000f0f0f0f000000000cccccccc00000000cccccccc0000000000ff00ff00ff00ffff00ff00ff00ff00f0f0f0f00f0f0f0ff0f0f0f00f0f0f0feeeeeeee00000000eeaaeeaa00000000cccccccccccccccccc00cc00cc00cc00fcf0fcf000000000fcf0fcf0000000000f0f0f0ff0f0f0f00f0f0f0ff0f0f0f0
  | 0, 3 => 0x3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3ccc00cc00cc00cc00cc00cc00cc00cc00eeeeeeeeeeeeeeeeaaaaaaaaaaaaaaaaff00ff00ff00ff000000000000000000ff00ff00ff00ff00ff00ff0000000000f0f0f0f0f000f000f0f0f0f0f000f00000000000ffffffffffffffff00000000f00ff00ff00ff00ff00ff00ff00ff00f
  | 0, 4 => 0xcccccccc33333333cccccccc333333333333333333333333ccccccccccccccccff00ff00ff00ff0000ff00ff00ff00ff0f0f0f0f0f0f0f0ff0f0f0f0f0f0f0f0cccccccccccccccc3333333333333333c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3fcfcfcfc00000000fcfcfcfc00000000c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0
  | 0, 5 => 0xff00ff0000000000ff00ff0000000000cccccccccc00cc00cccccccccc00cc00ffffffff0000000000000000fffffffff0e0f0e0f0e0f0e0a0a0a0a0a0a0a0a0f0f0f0f0f0f0f0f00f0f0f0f0f0f0f0f33cc33cc33cc33cc33cc33cc33cc33ccffccffccff00ff000000000000000000f0f0f0f0f000f000f0f0f0f000000000
  | 0, 6 => 0xcccccccccccccccccccccccc0000000000ff00ff00ff00ff00ff00ff00ff00fffffffffffffffffff0f0f0f0f0f0f0f033333333333333333333333333333333f0f0f0f0f0f0f0f00000000000000000fffffc00fffffc00fffffc00fffffc00cccccccccc00cc00cccccccc0000000000ff00ffff00ff0000ff00ffff00ff00
  | 0, 7 => 0xfff0fff0fff0fff0fff0fff0fff0fff0ffff0000ffff0000fffff0f0fffff0f0333333333333333333ff33ff33ff33ffafaaafaaafaaafaaafaaafaaafaaafaae0e0e0e0e0e0e0e0a0a0a0a0a0a0a0a0ff00ff00ffffffff00000000ffffffffffffffffffffffffff00ff00ff00ff000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
  | 0, 8 => 0xffffffff00000000ffffffffffffc0c0ffff0000ffffc0c0ffff0000fcf0fcf0fcf0fcf0f0f0f0f0f0f0f0f0aaaaaaaaafafafafaaaaaaaaafafafaf0000000000000000fffffffffffffffff0f0f0f0f0f0f0f0f0f0f0f000000000ffffcc00ffff0000ffffcc00ffff0000f0f0f0f000000000ffffffff00000000
  | 0, 9 => 0xff00ff00ff00ff00cc00cc00cc00cc000f0f0f0f0f0f0f0ffffffffffffffffffffffffff000f000fffffffff000f000ffffffffffffffffcccccccc00000000cccccccccccccccc0000000000000000ccccccccccccccccccccccccfffffffffff0fff0ff00ff00fff0fff0ff00ff00aaaaaaaaffaaffaaaaaaaaaaffaaffaa
  | 0, 10 => 0xa0a0a0a0f0f0f0f0a0a0a0a0f0f0f0f0333333333333333333333333ffffffffffffffffffffffffffffffff00000000ffffffff000000000000000000000000aaaaaaaaffffffffaaaaaaaafffffffffffff000fffff000fffff000fffff000ffffffffff00ff00ffffffff00000000ffaaffaaffaaffaaeeaaeeaaeeaaeeaa
  | 0, 11 => 0xffff0000ffff0000fffffffffffffffff0fff0fff0fff0fff0fff0fff0fff0ff00f000f000f000f000f000f000f000f0fcfcfcfcccccccccfcfcfcfcccccccccffffffffff00ff000000000000000000ffff0000ffff0000ffffffffffff000003030303ffffffff03030303ffffffffffaaffaaffaaffaaaaaaaaaaaaaaaaaa
  | 0, 12 => 0xffffcc00ffffcc00ffffcc00ffffcc00ffffffffffffffffcc00cc00cc00cc0000000000ffffffffffffffffffffffffffffffffff00ff00ffffffffff00ff00cfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcf0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0cffffffff0f0f0f0fffffffff000000000f0f0f0f0f0f0f0f0f0f0f0f00000000
  | 0, 13 => 0xeeaaeeaaeeaaeeaaeeaaeeaaeeaaeeaaffffffffffffffffcc00cc0000000000000f000fffffffff000f000fffffffffafafafafafafafafafafafafafafafafffffffffccccccccffffffffcccccccccccccccc0c0c0c0ccccccccc0c0c0c0cfcf0fcf0fcf0fcf0fcf0fcf0fcf0fcf0ffccffccffccffccffccffccffccffcc
  | 0, 14 => 0xccccccccccccccccccc0ccc0ccc0ccc033ff33ff33ff33ff33ff33ff33ff33ffc0c0c0c000000000c0c0c0c000000000fcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcff00ff00f000f000ff00ff00f000f000f0f0f0f0f0f0f0f0ffffffffffffffff0000000000000000f0f0f0f0f0f0f0f000000000fcfcfcfc00000000fcfcfcfc
  | 0, 15 => 0xfffff000fffff000ffff0000ffff0000f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f330303030303030303030303030303030000033ff000033ff000033ff000033ffccccccccccccccccccccccccc0c0c0c0cccccccccccccccccc00cc0000000000000000000000000000ff00ff00ff00ffeeeeeeeeeeeeeeeeeeaaeeaaeeaaeeaa
  | 1, 0 => 0xfff00000fff00000fff00000fff3333333333ff33ff3333333333ff33ffffffffffcc00cc00ffffffffcc00cc0003030303030303030303030303030303fcccfcccfcccfcccfcccfcccfcccfccc00550055005500555555555555555555030f030f030f030f030f030f030f030f11551155115511551155115511551155
  | 1, 1 => 0xfcfcfcfcf0f0f0f0fcfcfcfcf0f0f0f0ffffcc00ffffcc00ffff0000ffff0000ffccffccff00ff00ffccffccff00ff00ffeeffeeffeeffeeaaaaaaaaaaaaaaaaf0a0f0a0f0a0f0a0a0a0a0a0a0a0a0a0ccccccccccffccffccccccccccffccffffccffccffccffcc0000000000000000eeaaeeaaeeaaeeaaaaaaaaaaaaaaaaaa
  | 1, 2 => 0xff00ffffffffff00ff00ffffffffff00fc00fc00fc00fc00fc00fc00fc00fcff00ff00fc00fc00ff00ff00fc00fc00eeaaeeaaaaaaaaaaeeaaeeaaaaaaaaaacccccccccc00cc00cc00cc00cc00cc00e0a0e0a0e0a0e0a0e0a0e0a0e0a0e0a03333333333333333ffffffffffffffffffffffffffffffffcccccccccccccccc
  | 1, 3 => 0x33003300330033003300330033003300faaafaaafaaafaaaaaaaaaaaaaaaaaaaf0f0f0f0fcfcfcfcf0f0f0f0fcfcfcfceaaaeaaaeaaaeaaaeaaaeaaaeaaaeaaaffffffff000f000fffffffff000f000fffaaffaa00000000aaaaaaaa00000000aaaaaaaabbbbbbbbaaaaaaaabbbbbbbbafafafafafafafafaaaaaaaaaaaaaaaa
  | 1, 4 => 0xffaaffaaaaaaaaaaaaaaaaaaaaaaaaaaafafafafffffffffafafafafffffffffffff0000ffff0000ffffff00ffffff000fff0fff0fff0fff0fff0fff0fff0fff0000000000000000333333333333333330f030f030f030f030f030f030f030f0eeaaeeaa00000000eeaaeeaa00000000ff33ff33ff33ff33ff33ff33ff33ff33
  | 1, 5 => 0xfff0fff000000000fff0fff0fffffffffffffffff0f0f0f000000000ccccccccccccccccccffccffccffccfffffff000fffff0000000000000000000afafafafaaaaaaaaafafafafaaaaaaaaffffffff03030303ffffffff03030303fc00fc00fc00fc00cc00cc00cc00cc00ffff0000ffff0000ffffccccffffcccc
  | 1, 6 => 0xf0f0f0f0f0fff0fff0f0f0f0f0fff0ff3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f00ff00ff00ff00ff00ff00ffffffffff11111111111111115555555555555555fffffffff0f0f0f0ffffffff00000000f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c0aaaaaaaaeeeeeeeeaaaaaaaaeeeeeeee000000000000000000000000ffffffff
  | 1, 7 => 0xff00ff00ff00ff00ff33ff33ff33ff33eeeeeeee00000000aaaaaaaa00000000afafafaf00000000afafafaf00000000ffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0ffffffff33333333ffffffff333333333333333300000000333333330000000033333333333333333300330033003300ff00ff00ff00ff00fc00fc00fc00fc00
  | 1, 8 => 0xeeeeeeeeaaaaaaaaaaaaaaaaaaaaaaaa00ff00ff00ff00ffffffffffffffffffccffccffccffccffccffccffccffccff00cc00cc00cc00cc00cc00cc00cc00ccccc0ccc0ccc0ccc0cc00cc00cc00cc00cccccccccccccccccccccccccc00cc00ccccccccfcfcfcfcccccccccfcfcfcfcf0f0f0f0f0f0f0f0f0f0f0f0f000f000
  | 1, 9 => 0xffff0000ffff0000ffff0000ffffffff000000000f0f0f0f000000000f0f0f0fffff0000ffff0000ffff3333ffff33330f0f0f0f0f000f000f0f0f0f0f000f00ffff0000ffff0000ffff0f0fffff0f0fffff0000ffff0000ffff00ffffff00ffaaafaaafaaafaaafaaafaaafaaafaaafff00ff00ff00ff00cc00cc0000000000
  | 1, 10 => 0xfffcfffc00000000fffcfffc00000000aeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaefffff000ffff0000fffff000ffff000000330033003300330033003300330033ff00ff00ff00ff00ff00ff00cc00cc0033333333330033003333333333003300cf0fcf0fcf0fcf0fcf0fcf0fcf0fcf0f0f0f0f0f0f0f0f0f0f0f0f0fffffffff
  | 1, 11 => 0xfff0fff0f0f0f0f0fff0fff0f0f0f0f00000000000ff00ff00000000fffffffffcf0fcf0f0f0f0f0fcf0fcf0f0f0f0f0aaaaaaaafafafafaaaaaaaaafafafafaffffffffffffffff00000000ffffffff00000000ffffffff0000000000000000f0f0f0f030303030f0f0f0f030303030ccccccccccc0ccc0ccccccccccc0ccc0
  | 1, 12 => 0xfcf0fcf0fcf0fcf0cc00cc00cc00cc00fffffffff0f0f0f0fffffffff0f0f0f0ff00ff00ff00ff00ffffffffffffffff0000000000000000ff00ff00ff00ff00eaeaeaeaeaeaeaeaaaaaaaaaaaaaaaaaffccffccffccffccff00ff00ff00ff00ffffffffffffffff00ff00ff00ff00ff00ff00ff00ff00ff0000000000000000
  | 1, 13 => 0xcccccccc00000000ccccccccffffffff00000000fff0fff000000000ffffffff00000000fcfcfcfc00000000ffccffccffccffccccccccccccccccccaaaaaaaaffffffffaaaaaaaaaaaaaaaa000f000f000f000f000f000f000f000fff00ff00ff00ff00ff00ff00ffffffffffffffffcc00cc00ffffffff00000000
  | 1, 14 => 0xffffcc00ffffcc000000000000000000ff0fff0fff0fff0fff0fff0fff0fff0f0f000f000f000f000f000f000f000f00f0f0f0f0f0f0f0f0f0f0f0f0ffffffffffffffff0f0f0f0fffffffff0f0f0f0f0f0f0f0f000000000f0f0f0f00000000fffffffff000f000ffffffff00000000ccccccccffffffffccccccccffffffff
  | 1, 15 => 0xf0f0f0f000000000f0f0f0f00f0f0f0fffffffff0f0f0f0fffffffffaaaaaaaaaaaaaaaaaaaaaaaaffffffff3333333333333333333333330000000000000000000000000f0f0f0f0f0f0f0f00ff00ff00ff00ff00cc00cc00cc00ccffffffffffffffffff00ff0000000000ffffc000ffffc000ffffc000ffffc000
  | 2, 0 => 0xff00ff0000000000ff00ffabababababababababababababababab0f0f0f0f0fff0fff0f0f0f0f0fff0ffff0f0f0f0f0c0f0c0f0f0f0f0f0c0f0c000000000333333330000000033333333ccccccccccccccccffffffffffffffff0000000000000000ccccccccccccccccf0f0f0f0fffffffff0f0f0f0ffffffff
  | 2, 1 => 0xffffffff00ff00ffffffffff00ff00ff00ff00ff0000000000ff00ff00000000333f333f333f333f333f333f333f333f00ff00ff00000000ffffffff000000003330333033303330333033303330333000ff00ff00ff00ff00ff00ff00000000ffffffffccccccccffffffff00000000aaaaaaaaaaaaaaaaafafafafafafafaf
  | 2, 2 => 0x3333333333333333000000000000000033333333ffffffff33333333fffffffffcccfcccfcccfcccccccccccccccccccff03ff03ff03ff03ff03ff03ff03ff03cccfcccfcccfcccfcccfcccfcccfcccf03ff03ff03ff03ff03ff03ff03ff03fff0f0f0f0f0f0f0f0f0f0f0f0c0c0c0c0ff00ff00ff00ff00ff00ff00f000f000
  | 2, 3 => 0xffffffff00000000ffffffffffffffff0000000000000000ffffffff00000000aaaaaaaaaaffaaffaaaaaaaaaaffaaffffffffffffffffff0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0000000000000000ff00ff00ffffffffff00ff00ffffffff00000000ff00ff0000000000ff00ff00ffffffffffffffff3333333333333333
  | 2, 4 => 0xccccccccc0c0c0c0ccccccccc0c0c0c0fcfcfcfcfcfcfcfcf0f0f0f0f0f0f0f0cc00cc0000000000cc00cc0000000000fffcfffcfffcfffcfffcfffcfffcfffcffffffff00000000ff00ff0000000000f0f0f0f0f0f0f0f0f000f000f000f00000ff00ff00ff00ff33ff33ff33ff33ffccc0ccc0cc00cc00ccc0ccc0cc00cc00
  | 2, 5 => 0xffffffffffccffccffffffffffccffccfffffffffff0fff0fffffffffff0fff0f000f00000000000f000f00000000000fff0fff0fff0fff0ff00ff00ff00ff00f0f0f0f0f0f0f0f0c0c0c0c0c0c0c0c0ffffffffffffffffc0c0c0c0c0c0c0c0ffffffffccccccccccccccccccccccccf0f0f0f0c0c0c0c0f0f0f0f0c0c0c0c0
  | 2, 6 => 0xfffffffffffffffffcfcfcfcfcfcfcfcffccffcc00000000ffccffcc00000000ffffffff00000000cccccccc00000000ffffffff00000000f0f0f0f000000000fffffffffffffffffffffffff0f0f0f0ffffffffffffffffffffffffff00ff00fffffffff0f0f0f0f0f0f0f0f0f0f0f0f000f000f000f0000000000000000000
  | 2, 7 => 0xc000c000c000c000c000c000c000c000fff0fff0fff0fff0f0f0f0f0f0f0f0f0fff0fff0fff0fff00000000000000000fcfcfcfcfcfcfcfcccccccccccccccccccccccccccccccccc0c0c0c0c0c0c0c0ff00ff00cc00cc00ff00ff00cc00cc00ffffffffffffffffffccffccffccffccffffffffff00ff00ff00ff00ff00ff00
  | 2, 8 => 0xc0c0c0c0c0c0c0c00000000000000000fffffffffcfcfcfcfffffffffcfcfcfcfcfcfcfcfcfcfcfc0000000000000000fffffffffffffffffff0fff0fff0fff0fffffffff0f0f0f00000000000000000cc00cc00cc00cc000000000000000000f0f0f0f0000000000000000000000000ff00ff00ff00ff00f000f000f000f000
  | 2, 9 => 0xffffffffffffffffffffffffccccccccffffffffc0c0c0c0ffffffffc0c0c0c0ffffffffcccccccc0000000000000000ff00ff00000000000000000000000000ffccffccccccccccffccffccccccccccfffffffffffffffff000f000f000f000cccccccc000000000000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 6, 0, 0 => 0x14361a0100400c000c814140701005800080286004010030000a030b85802006000200a150380802c0002828280200801800050501c26120030000a1101808020060001414020084000c000283c0e02008018000802808020e0030000a0406830020060400c0e020080016e00028280e0104801800080281c0c010030000a040180802006
  | 6, 0, 1 => 0x141407010045ac00040141402160018000802828040115b00010050380454006040140e1e0080052e000286c500200801800050501c26020030000a0a0389c02006000200a0a0389802c00040140e02008958000802828480200b00010050501c02236000200a0a1100400c00028840620008018000802828021f0030200a070f074001c7
  | 6, 0, 2 => 0x2828503100801800050380802300030000a2f0d0b802006
  | 7, 0, 0 => 0x200a0a03808880070010c1005051080401700020820a0380802007001000a0a0380802007000200a3f0680468007000200a030100470007000207c0a0380802007000200a0a038047a007000200a0a0380878007000200a35010046c337000200a0a03808760070001414070100474007000200a3901004701c7000200a071b8046c007000200a0a1a8046833700020640a0380802007
  | 7, 0, 1 => 0x1414070115c8e0070010c0a040501c04017000200a0a03804ac007001540a0a2100802547000200a0a0114c70007001481407010048e0070010ca2050501c04017000200a07280089e007001381005050d404017001340a0a0b80802007000200a0a03930024b7000200a0a039280200700014922f0380802007000141407011208e007000208c0a0380802007000200a0a2280802007
  | 7, 0, 2 => 0x194aa050501c04017001900a2f038b802007000144207010046c007000200a0a31804c40070010c10050501c6e017001840a0a03808020070001414210380468007000200a0a01004c00070017c860a03808024770010c10050d81c04017000200a5e01004ba00700014145c0385802007001540a0a03808025b70010cb4080501c0401700014140701004b2007000200a3903808b01c7
  | 7, 0, 3 => 0x14140701004e0007000200a0a039bc68007000200a0a0383002007000200a0a03808dc01700014140701004da007000141407011b08e007001ac0a0a0b00470007001540a0a038dc02547000200a6906808020070010c10051f83404017000200a0a3500470007001440a0a038c402007001540a1b03808025470401414690119802008000200a680f004700070419c14070119802008
  | 7, 0, 4 => 0x200a6803804ec007000200a0a3a1d402007000200a0a3480468007000200a0701198021c7000140607010048e00700014080a3a0080200700020ce0a0380468007001540a07010046c547000200a0709004001c70001414011a0e08e0070001414730b80802007000200a07378086c007000147207010048e1c7001900a2f0d00802007001c81005051c404017001540a0a0380468547
  | 7, 0, 5 => 0x200a0a3f004fa007001900a2f010047000700020140701004f80070017c1007010046c007000200a0a039ec02007000141474100048e007000200a0a039e802007000200a0701004f21c70010c0a0a1081c04017000200a072780468007000200a0a039e0040070017c100a0380468007000200a69010046c00700020ce07010046c007000200a0a039dc020070001404011c0d88e007
  | 7, 0, 6 => 0x10c0a0a0100470477000201407010050e00700014d0070f0048e007000200a0a038050c007040140e1e00800384b80010c10050501cde027002140a0a0385802007000200a0a0380890007000200a0a1000508007000200a830387802007000200a0a0380904007000200a0a0107470007000200a0a0100502007000200a0a0380900007000200a07090046c00700020fe0a0380802007
  | 7, 0, 7 => 0x200a8d0387802007000200a0a349bc04007000200a0a0380918007000200a0a038091600700020ce0a039bc040070010c10050501c24017000200a0a03a28020070010c1005038089e017000200a070f00400897000200a07170046c007000200a0a038783a007000200a0a0380910007000200a0a03808ae007000200a0a14008020070010c1005051a4040170010c10670501c04017
  | 7, 0, 8 => 0x200a07010052c007000200a1b0100470007000200a950380802007000200a0a03a5004007000200a0a03a4c02007000200a1a010046c007000200a02360e06c00700020ce0a348080200700014080a0100470007000200a0a03a48040070024410050501d2001700014148f0b80802007001440a0a0100470007000200a0a0d00468007000200a0a360d070007000211c0a0380802007
  | 7, 0, 9 => 0x200a490680802007000200a0a03a8404007000200aa0038053e007000200a0a038093c00700014149d010048e007000200a0a03a7004007000200a0a34880020070026c0a0a0380802007000200a0a03a403a4b7000200a0a0380934007000200a0a348580200700020ce0a0385802007000200a0a0380932007000200a0a1b80470007000200a0a0126070007001900a07010052e007
  | 7, 0, 10 => 0x2a80a0a0380802007000200a07012a4020070010c10a80501c04017000200a0a038094e007000200a0a038094c0070010c10a50501c04017001440a0a03808b0007000200a740188002007000200a030380802007000200a3f010054800704014140701074001c80010c10050501c5c017000141407010748e0070001414690880802007000200a0a03805464b7000200a0a0100544007
  | 7, 0, 11 => 0x10c103e0501c04017000200a075907802007000141407012c48e0070001414070100560547000141407010055e007000200a0a5700802337000200a3f0180802007000200a0a0396068007000141442010048e007000200a0a03ab4020070010c10050506804017000200a07068300200700014080a03830020070002014070100400ac70010c100505008d8387000200a0a012ac70007
  | 7, 0, 12 => 0x2ec0a0a0380574007000200a0a0380572007000200ab80380802007000200a0a5b80802007000143607010048e007000200a0a3a0056c007000200a07060046c007000200a0a039a802007000200a3f0683002007000200a07010056a0070010c10050380468367000200a0a0380968007002cc0a0a0b808020070010c80050501c04017000200a07011606c0070001414210100470007
  | 7, 0, 13 => 0x20ce0a0100470007000200a07480046c4b7000200a0a03b0c02007000200a0a03b0802007001540a0a0100470547000141407608048e007001540a0a0d008020070001414740b85802007000200a0a6000802007000200abf0380802007000141435010048e337000200a0a038097c007000200a0a3780870007000200a0a012f470007000200abc03878020070001414071b8048e007
  | 7, 0, 14 => 0x200a0a090047000700021960a038080200700021940a0380802007000140e02298d88e007000200a022780470007000200a0a0380992007001440a0a14008020070017c100a0100470007000200a070132002007000200a0a038098e00700020a40a0b808020070031810051c81c040170010c10050501c04587000141407298d08e007000200a076280588007000147e0d010048e007
  | 7, 0, 15 => 0x17c86080501c0234700020a407010046c00700020a43f06808020070401414070100400298000200a0a688080200700020a40a0380468007000200a0a0394004007000200a0a01005a0007000219e0a0380802007000141417010059c007000219a0a038080200700020a4070107802007000200a0a0d0b802007000200a0a0100598007000200a0a4e808020070010c10050501c18017
  | 7, 1, 0 => 0x200a0a03998024b7000200a0727804004b7000200a0a0135870007000200a030b80802007000141407378088e007000200a0a038096200700021aa0a0380802007000200a0a21008020070010c0a0a03808a6477000200a070f005a8007000200ad30380802007001440a3903808021c70017c86080380802367000200a0a1700470007000200a0a3483002007000200a0a03805a4007
  | 7, 1, 1 => 0x14140701005b6da70017c1407010048e007000200a0a6c80802007000200a1b0380802007000200a3903804681c7000200a074813c024b7000200a07011b06c00700168100a038080200700014080a0380802007000200a0a03b6002007000141469010048e0070019c1407010048e007001440a0a038080200700015ae0a0380802007000200a0a039b068007000200a0a3a03002007
  | 7, 1, 2 => 0x200ae20387802007000200a0701005c2e0700015be0a0b8080200700014140701005bc007000200a0a03b0402007000200a0a6e80802007000200a011a0e06c007000141407013708e007000200a0a038dc02007000141407090048e007000200a0a0380930007000200a030380468007000200a0a010f070007000140e02278048e0070010c10520501c04017000200a0a039e024007
  | 7, 1, 3 => 0x3980a17010046c007000200ae90380802007003a00a0a038080200700014420303808020070010c10050501c046c7000141407170048e007001840a0a01004700070401414070139c02008003980a0a0b80468007000200a0a0380956007000200a070114c6c0070039410057201c04017000200a0a03809c6007000200a0a0394c68007000200a74100046c007001900a1b0380802007
  | 7, 1, 4 => 0x3cc0a0a01005e40070010c10050100470367003c40a0a03808020070001436070b808020070010c10050181c040170001414741088002007000141421038080200700014140778005de0070010c1005050046838700015dc0a03808020070001414ed0380802007000200a077607802007000200a0a0116070007000141407013ac8e007001440a2f0380802007000200a0d01005d4007
  | 7, 1, 5 => 0x200a690180802007000140e011a0d88e00700014080a0680802007000200a0a038097a00700021f00a03808020070010c10050501c045370002014070100400f77001ac0a070b0046c007000200af601005ea0070010c1005051d040017000200a0a7a008020070401414070f0040089800014141a010048e007000200a0a0600470007000141402360e08e0070001414070b8dc02007
  | 7, 1, 6 => 0x200a0a03809fa0070010c10053401c3c017000141402298e08e007000200a030388002007000200a0a038c402007000200a0a03805f8007000200a0a3480802007001900a2f0380468007000200a030385802007000200a0a01005f633700014142f0d00802007000200a3903848021c70010dcc050505c04017000200a0701005f4007000200af903808021c7000200a0a48004704b7
  | 7, 1, 7 => 0x1414110380802007000145e07010060e007000200a68039bc3c007000200a0a0380a0c0070010cd6050501c2c017000200a0a010060a007000200a0a8200802007000200a07010746c007000200a0a03809b8007000200a0a03848020070001414070b006060070040810050501e02017000200a070113c0200700014150001005fe007003980a0a01005fc007000200a0a0387468007
  | 7, 1, 8 => 0x43c0a07010061c007000200a0a038061a007000200a0a21004680070010c0a07010046c477004300a0a0380802007000200a0a038061600700020a40a0100470007000200a68348780200700020ce680387802007000200a0701006140070010c0a0a0380468477000200a0a210dc02007000141407011608e007000200a1b2100802007004240a0a0385802007000200a0a0380a10007
  | 7, 1, 9 => 0x1440a0a0380468007000200a1b038dc02007000214a0a0380802007001ac0a0a038062c007000200a0a03c54020070010cc8051781c04017000200b140380802007000200a0a038b802007000200a42010046c007000200a0a03c4c020070017c86080500802387000200a070100624007000141407060048e007000200a0a8880802007000200b100380802007001440a1b0380802007
  | 7, 1, 10 => 0x140807010046c007000147e040680802007000200a0a6c80468007000200a1b0380468007000141407480048e4b70002064030380802007001440a07010046c007000200a0a0380a3a00700021500a0380802007000200a0a01006391b7000200a0a03809ac00700014080a03804680070010c10050501c041d70001634070100632007000200a0a03809d6007000200a0a0380631177
  | 7, 1, 11 => 0x200a0a0d00802007000200a070100642007000200a0a03c80020070047e3c050501c04017
  | 8, 0, 0 => 0x17c86080501c04010040000a0a03808023623802000080282906070100401000040141407010061c008000200a0a9181c040100400010050501c0401778020000802a801407008d00100004014140791008020080000010050380468360038001005051d00e200080200064028280e020091c010000401414740385802008000200a0a03bc0040100400010050501c04016d802000050501c041e0091c01000040140e02008e06c008
  | 8, 0, 1 => 0x200a0a01004700019c00010050501c03181a002000080282a4c070100401000810200a0a0380802008000200a0a0380a4a01004000c805050bc0e020080200005340280e020091c01000040141407010056c008000200a0a0380a020100400010520501c1a0200802000e6028280e170100401000040141407011300200804014140701004001c25c8001005920280e020080200008028280e021700401000028280e020091c004b8
  | 8, 0, 2 => 0x8608028280e011a38000008028280e022c001c000802bd8140701004010000401414079400802008000200a8d0501c04010040001005051780e02008020006b040140e02008d801008028280e170107802009000200a0a0380a4e010040008608028280e02008e2000050501c2e020b004010000401414070100400898001ac10050501c023400400010050501c040167002000050501c2e020091c010002195410050501c04018
  | 8, 0, 3 => 0x200a0a0380a540100400086088f01414070100600008028e41407008d00100004014140701005c20080000010050501c18010038000a0a1781c2e020080200008028280e0200ae801000390200a0a03808020080000086080281c04011b380010050380802341b00200008028280f2901004010000401414e40380802008000200a0a0380802f2004001e6080282804011c00200008028e40e02008003900004014140701005d4008
  | 8, 0, 4 => 0x10c10050500802380040200a0a0380802000e0ce40008028280e0200bec01000028280e020091c003380010c10050501c04011a40008608028280e7101006000e604014141701004010000001414070114c8e007000200a0a0d81c04010040021208028280e020080200043358200a0a038080300004014147401004700080047c10050501c04010040000008028280e900092dc0008028280e0200c0c01000040147207010046c008
  | 8, 0, 5 => 0x39810050501c023400400010050501c0401580020000802828c602008e001000970200a0a0380802008000200a0a03cb404010040001005960280e02008020004304014720a03808030000401414072100802008000200a0a03808020070400010050501d64020080200008028280e020600401000040147e0a0680802008000200a0a0380802f500400010050501c052b00802010050501c041e008006720004015be0a0380802008
  | 8, 0, 6 => 0x200a0701058023600400010050380802362380200008028280e20008d00100004015780a0380802008000200a0a038580234004000005f21820140701005c00e50401414070100401000040141407008d08e008000200a0a03a40040125c000100505008023831002000e6040140e02008d80100004014153103808020080000010520501c040100380010050501c0401004c20012f0401414070100401000358200a0a0385802008
  | 8, 0, 7 => 0x200a3f0383404010040000a3f020280e020080200008028280e0200800b7000000200a0a03808d8007000200a0a1781c0234004000aa080282804011c002000080281d8a02008d80100002828e807010048e008000200a390501c2401004000c808028bc0e02008020000802829f20701004010000401414350380802338004cc10050501c040100400010050380840011b002001320401414070100401000040145e0701004001c8
  | 8, 0, 8 => 0x200a0a03cd004010040008608028280e020091e000650401414070100401000000200a02008e06c007000200a0a2e01c04010040001005050d40e011a002000c6040141407010040100004014140701005080080000010050181c040100380086050501c04012380200008028280e0200a8c01000040140e02008da1c00800000100505004683800380086e604014140701006000000401472070100438e00040145e07010046c008
  | 8, 0, 9 => 0x200a07010046c002a400010052f01c04011b00200008028280e0200b500100004014140701074004b8000200a0a0380468002a400010050500802380046e000000401414070114c00e00028280e020091c00da8000200a0a038089e0100400010051f81c04011b002000430401414070108003000000200a0a3a080020070010c10050501c041600c00010051a81c04011b002000910401414070100401000040147e0a0380468008
  | 8, 0, 10 => 0x40141407011983c010048000043040141402008e1c00f30401414070100401000040141402008d070008000200a0a0380802008bc00010050501c04018b00200051028280e020080039000000200a680387802007000200a0a1a808020019c00010050505c1a020080200008028280e011a2e80100004014080a03808020080010c1005050bc0e0200c000d6080282804011c002000510401414070100401000003980a0a0b80802007
  | 8, 0, 11 => 0x200a0a9b81c040100400010051c82804011c0020000802828e8021000401000040140e020f004001c8000200b360501c04010040001005051a40e020080200043040147e0a03808030008110c10050501c0401800000d6050501c2c010038000a0a03808023823802000080281c1a020f00401000040141407014d4020080010c10050501c050100c0008608028286a070100600055028280e020091c01000040140e0200b846c008
  | 8, 0, 12 => 0x200b380501c0401004000c808028280e011a002000080281c04011b0003900004014140701004ba008000200ae20501c0401004000000503808023623801c0008028280e1e008d001000218200a0a0380802548000200a0748008023600400010050383404011b00200008028280e011a00039000000141407008d08e007000200a740181c04010040000b1a0501c04012380200008028280e90008d0010000401414070680468008
  | 8, 0, 13 => 0x1ac0a0a0380802470040001005038080236003820004d0401414070100401000040141407010060e0080000010050501c041d00380010050501c02340012e00008029a00e020f004010000401414210380802008000200a0a0380468360040000064028bc0e0200801c0064040140e02008d8010003910c10050501c040180010c1005053900e0200c0010a08028280e0200802000080281c041e008d8010000401414070100588008
  | 8, 0, 14 => 0x200b390501c04010040000a0a0380802342380200008028280e0200801b50002a81414070100400548000200a0a0398c04010040008608028280e90010060004304014140706808030008f90c10050501c04018000200a0a0385c023400400010053401c04011b0020010f04014140701004010003581414070105802008000200a3f051d0040100400010050501dd8020080200008029a01407008d001000040140e02008d8004b8
  | 8, 0, 15 => 0x200a0a03868040100400010050501c046c1c00200008028280e02009880100004014140701004013d800000100505108040100380010050501e7802008020004304014140701078030005d8200a0a0380802008000141407010048eff004000aa08028280e020095200008028280e029d80401000218200a0a03808021c8000200a070b80802360040001005054e80e0200802000e6040141402008e0010000010c0a0a0380802477
  | 8, 1, 0 => 0x200a07480089e010040000005020280e0200801c0043040141407010049700004014140200c70700080001415000380802470040000051028280e0200801c0043040141407010046d0000401414070119802008000200a0a03808029f00400010050501cde020f00200008028280420008e00100004014147e038080200800014720a0380802470040001005050082c011c002000080282804011c11c010002199010050501c04018
  | 8, 1, 1 => 0x200b1a0501c0401004001ca4304014140701006000000401414350100466e00218200a0a0385c04018000200a0a038583c010040000008028280e3700801c0008028280e02009f40100004014153e0380802008000200a0a17808023800400010050505c0401000ce0004304014d00a038080300004014140701004f20080000010050d81c04010038001005051cc0e02008020000802828d2020f004010000419c14070107802008
  | 8, 1, 2 => 0x3980a0a0380802470040001005038080236000ce000088f014140701004010000401414070100401418000200a0a03858020025c00010050501e80020080200008028fc1402008e001000040141407008d000338000200a0a0380a7e010040001005500280e020080200008028280e0200bf80100004014143501004700080000010051f83404010038001005248280e0200802000642a814140701004010000401414070f08002008
  | 8, 1, 3 => 0x14140701080024700400010050501c043700802000080282804011c3c8010002a81414070b808020080001414070105802470040000005050840e0200801c004e0401414070100401000320200a0a038b802008000200a0a0380468008bc00010057b02804011c002000050501c040123c6401000040141407011d402008000200a0a0100470002a400010050501c04018c00200008028280e0200802370000401414070100401428
  | 8, 1, 4 => 0x200a0a038080200a2c00010050523c0e0200802000000401414073780800e00218200a0a038080233800014142f038080247004000c8080282834020080200008028fc1407060040100004014140701005fe00800014140778008024700400010050501c04014b802000050501c04016d91c010000401414073880802008000200b440501c040100400010050501d5c020080200008028280e0200802870000401414740b80802008
  | 8, 1, 5 => 0x200a07010046cc4004000000802828d20200801c00000419c14070100400e000401415000380802008000200a0a0100470000e400010053a01c04011b002000000282804011c11c00e00040140e02008d8ba008000200a0a038080200a3c00010050524004011c00200146040141407010040100004014140d010047000800000aa050501c04012a38001005051d00e011a00200008028280e0200a9001000028280e020091dde008
  | 8, 1, 6 => 0x200a0a038080200a6400086080281c04011b002000080282806070100401000000200a0a0384802007000200a390501c04010e40008608028280e011a00200000040140e022780400e0004014140701004014b80019010050500802380040001005a50280e0200802000002f82014070100400e00028fc1407010048e008000200a0a03d24040100400010050501c0401005220000802828041e008e001000028286a07010048e008
  | 8, 1, 7 => 0x15410050d81c040100400010050501d20010012e00008028282e02008e001000a68200a0a03808020080010c1005051d00e0200c0017608028280e011a00200008029a01402008e00100004014140701004ec008000200a0a03808b0000e40021e080281c04011b00200005051d042070100401000040141402008e0004b8000141407010048e002a400010050500802381b002000550401414420100401000040141402008e1ea008
  | 8, 1, 8 => 0x200a0a03804687d0040029c08028280e020080200008028280e011a0e0010000401414070114c8e0080001414074800802470040000a0a0383404012380200008028280e0209004010002a8200a0a0380468008000200a680501c3c0100400010050501c04018c80200008028280e1e0080097000040141407008d13e0080015410050501c6e010040016608028280e02008020000802828fc07008d001000000200a0a038b802007
  | 8, 1, 9 => 0x8028280ec50100401000000200a0a0d00802007000200a0a03808031c0040000a0a0380802470007200000040141402360e000e002a8200a07010046c008
  | 9, 0, 0 => 0x4014140701004003380401414070b8080200804014d00a038080200804014140701004004b8040141407010046c008320200a0a0380802008040141407010780200804014140701004001c8000141407010048e007040141407480080200804014140706808020080401414070100400548040147e0a03808020080401414350380802008000200a0a010047000704014142f0380802008
  | 9, 0, 1 => 0x4014140701080020080401414070105802008040141407010048e008730200a0a038080200804014720a03808020080010c10050501c040170401414070100468008358200a0a0380802008000200a07010046c007000200a0a038046800704014140701004700082a8200a0a0380802008218200a0a03808020080401414740380802008
  | 10, 0, 0 => 0x200a0a0380802007
  | _, _, _ => 0
def stateW : Nat → Nat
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
  | 0, 0 => 0x3c0007ff0383e01c787f03f0fe181e07000f86003070047c7839f8f40000000000fffff8001fffffc001ff800000007ffc03ff00000000000000000000380001c007ff000ffe001f803f07801cf803bbc79c678fb80e371c7321c0730c1b9b2dab367ffffffffff800000000000000000
  | 0, 1 => 0xfc00007fffffc001f800003ff001ffe00ffff803ff001fc007ff800fc0000000000e00007001fc0003f80000000fc000070000e0f1e701e3e00000000000000000000000000007e000fc0001fe000fc03ffe007ff3ff0381f83cff183fe23e3ce33c7dffffc000007ffffffff000000000
  | 0, 2 => 0x3c0000000383e01c78000000000001f800000001cf803b80000000000fff81ffffff0007e01fff003ff807803f001ff07c038f001f81e03ce03fc000000701cc306800000000001f803f078000000003c780078f00f00000000e0f8071e0000000001f87fc0ffe00f83fc70ffe07e1fc3
  | 0, 3 => 0x3ff0001ff3807f1c0f07f07c0fe80000000000000000003c780078f380ff71ff3e1c0730c1b9b2dab367f8003f0000000000000000000000fc001f80003fc001f8000000000001e00000001c1f00e3c3f80007f0000007fffffffffffffe000000000007fc0001ff003ff80ffe001ffc0
  | 0, 4 => 0x3f1f81f0c039f0077070c730e0ffe07fc0f8601cf803bbc79c678fbf0007e000000fff81fe000ffc007f87fff001ff07c038f0fe07e1fc3003f007e0f3fc60ff88870c730e0fe007fff0063fc071f87c07c1f8080ffc000000e0ffc71fc000000000000000fc000070000e0f00701e02
  | 0, 5 => 0xfc000000003fc001f80000000000001f800000001cf803bbc780078f3ffff800000000000001ffffffffe000000ff80000000000cc06c198303c0007ff007c1fe38780fc0f01e7e1f8fff079ffcf8ffb8387c6070bf0fc7e00000000000000000000000780000000707c038f0000000000
  | 0, 6 => 0x3f007e0f0039f007700000000001fff03fffe01fff03fc001ff800fffffffffffe0f8071e1fc0fc3f87ff81ff03e1ff8c1ff110e18e61c103c0007ff000000000000000000000000000001fffffe003ffffffff000fc00000000e7c01dc00000000007ffff0000007ffc0fffff801ffc
  | 0, 7 => 0xffc01ffff03ffe01ff87ffff0fff80000000001fffffe3c3fffffff0fff03fe07c3ffffffffe1c3ffc387f871bfe3990f839870dcdfed59bf0000007fc0000000000660360cc1fe000fffffe000000003fffffffffffffffffffff0007e01fff003ff9f87fff001f8f83fc70f01f81e03c
  | 0, 8 => 0x1fffffc000000007ffffffff80000000001fffff0383fffff80000f0001ffc0e0f8071e1fc0fc3f87c071bfe39f8e039860dcdfedf9bf00000000003fffffffffffffffff81e0003ff81c1f00e3c00000000000000000000fffff8001fffffc00007800000007ffffffff000000000
  | 0, 9 => 0xfc001f800000000000078f000f1e7e1fffc007fffffffffffffffffffffff800000ffffffffffc0003f81ffffffffff8073e00ee000000000003f007e0f000000000000000000001f803f07801cf803bbfffffffffff007e0000fff807fe1fff003ff9c071bfe3990e039860dfffed5fff
  | 0, 10 => 0x7ff00000000007f03f0fe1ffe07fc0f87fe307fc47fffffffffffffffffffffffffffe000000001ffffc00000000000000000000000e038dfffffc701cc306fffffffff80000000001fffffe003fffffff03fffffe0000ffffffffe000000001f871bfe3990e039860dfdf6d5fbf
  | 0, 11 => 0x3fffffffffffffffff81fff03ffffc1fffe3fff81ffff0c0f0001ffc000f8001e0000fc000607fe00fc1e707fe38fef1e719e3effffff800000000000000000000000000000001ffffffffffffff8003f003ffffff1f0038e03ffffffffff871bfe3990e039860dcd96d59b3
  | 0, 12 => 0x3ffffe0007ffffff1e7fffffffffe000000003c780078f000007fffffffffffffffffffffffffffff00007fffffffffff801ffcfc3ffffe0fc7f9fe3f7f8ff8ff1f001f8000078000f800380780600f3fffffe003fffffffffe000000001f87fff001f8f83fc70f000000000
  | 0, 13 => 0xe038dc71cc8701cc306fefb6afdfffffffffffe00000000000000000000ffffffff0007f801fffffffffff87fffe39f8f83fc70fcdfedf9bfffffe07e0f3fffffffff8f38cf1f001f800007801cf803b80780600f00f0001ffc0e0f8071e1ffcfc3ffff87e3ffc1e7ff3e3feeffff19ffe
  | 0, 14 => 0x3f007e0f00380007078f380f1f7ffffffffffffffffffc387ff870c000000000000e0001c000000000007fe00fffe707fe38feffe7f9ffffc000000003fc001f807f0000fe001e0003ff81fffffffffffffffffc0000000000e0f8071e1fc0fc3f86000000fffe000000000ffe7f9fff
  | 0, 15 => 0x3ffffe0007fffff0007fe07ffff87fff07ffc7f87f9ff0c0f000007c0e018070201c01c0383ffffffffff800003fff0000001c3003f007e0f0039f0077780380f01001f803f078000000000000000000000000000000fff81fe000ffc007c07fb8ff9f0e039860dfdf6d5fbf
  | 1, 0 => 0xffffffffffc000003ff80000001fffe07fffffffe307fc44387ff870fffff800000fffffffffe3c003c79f801ff00018f801c701001806000003f007e0f3839f1c777ff38cfff01e3900719bc7f19e7c8c9a4a9933f0fffe003f1f07f8e1e00303c0003f8e471c66f1fc679f202092a040
  | 1, 1 => 0x3ff007ff0383ff1c7f7f03f0fe180000000001fffff0003fffff8003f0fc7e0000ffe7c7fddfff003ff9f87fbfff9f0e039860dcd96d59b300000071c0000000000660360cc1801f803fffe01cf803bbc79fff8fff0fc7ff83c000000000000000001c071b8e3990e039860dcd96d59b3
  | 1, 2 => 0x3ffffffffc03ffe07ffffffffff81ff803fff801ff803f8001fe000ff000000000ff0007e01ffc003ff9c071b8e3990e039860dcd96d59b3003f00000000000000078f000f1e00000038e00000000003f01b07e0fff03fe07c3ffffffffffffffffffffffffffff8073e00eef1e719e3e
  | 1, 3 => 0xfc001f80003fc001f80070c000e0701c6e38e64380e61837365b566cc0f0001fffce0f8071e1ffcff3fffc071b8e3990e039860dfd96d5fb3ffffe0000ffffffffff80000f0007e1c6000000380e6183400000000380e37fc7f31c0730c1b9f3def3e7f87fffe39f8e039860dcd96d59b3
  | 1, 4 => 0xfc38dc71cc8701cc306e6cb6acd9fe1fffffffe3e0ff1c3fffffffffc0000000000ffffffe01ffffffff9ffffffffff8ffffc7ff01fffe03f00000000003fc60ff88870c730e081e0003ff81c1f00e3c0381f8070f80e30000001c0730c1a000000001ff81ff03e1ff8c1ff11fff8e7ffd
  | 1, 5 => 0x1ffff00000000007ffff0ffffffffffffffc1f00e3c000000000000fc01f83c00fff81ffe3cfffc7e0000000000000000000000000000fc3ffc71cc87c1fe387e6cb6acd9ffffffc0007ffffffffc0060180000000000000000000001e3c003c7800000000007ffffc0eeffffffe3e
  | 1, 6 => 0x3c0007ffff83e01c787f03fffe1ffffffc0ffffe3fffc7c3fe3f87f40fff81ffff00fff81ffffffffffe3f80470060f1fc679f232692a64cffffe07ff03ffffffff8000000000000003f001c1c00e383f81c07f0b80e371ff3e1c0730c1bfbefbbf7e0000000000000000000fffffffff
  | 1, 7 => 0xfc001f80003fc60ff88fffc73ffef01fe000000380e61834000000003f0ff8000001f07f8e1e000000001f8003ffc007ff003fe0ffff01ffeffffff81f0fffffffff870c730e0ffe07000001fe307fc44000000003ff03fe07c3ff0007e001c3000381f8003f0000700003800ffe001ffc
  | 1, 8 => 0xe03fdc71cc8701cc306e6cb6acd981fff03fffffffffffffffffffffc0fff81ffff00fff81ffe3cfffc7e007e00fc1e0073e00ee0007180020000007e0000000000078f000f1e001f803f07801cf803bbc780078f000fc01fffc00e7c01ddffcff3ffe078000ffe0707c038f0fe0001fc0
  | 1, 9 => 0x3ffffe0007ffffffff80000fc007e00000000007e0780f00000000000ffffffe23fffffc383f87fff00000f83fc70f01f80003c00000000003ffffe387ffffff01e00000000001fffff03fffffff800f80fff1c73f1c07f8c1f9b2dbf367f8003f0000000000000000000000
  | 1, 10 => 0xffff0000003ffff1fff000000000701fee38e7c380fe183f37db766fc0000000000ffffff001fffffc0000781c003e1800c1c0110000e6001fc001f80003fc001f8078f000f1e7fe07fc0001fe307fc44386000703f0fffe003f1f07f8e1fe3f03fc79f87fff001f8f83fc70ffffffffff
  | 1, 11 => 0xffc0007ff03ffe01ff87f03f0fe18000003fffe000000003ffffffffc0f0001ffc0e0f8071e1fc0fc3f87c071b8fff90e039860dff97f5ff3ffffffffffc000000007ffffffff80000fffffe0000000000000000000f000007c0e0f8071e01c01c0382007e00fc000073e00eef1e701e3e
  | 1, 12 => 0x3c0007ff000000000078f000f1e7ffff03ff81ffffffffff81f87f0ff0007e0000fffffffffffffffffe00000000007f8003f00fff801ffce038dc7fcc8701cc306e6cb6acd9fe1f8fff079fe000fc03ffe007ff3ffffffffff00fff81fe000ffc00607ffc0ffff800000000000000000
  | 1, 13 => 0x7e0f00000000078f38cf1f7ffff000001fff00ffc0000000003ffff800000e0ffc71fc000000001f87e3ffc1e0073e00eef1e719e3ee038dfffffc701cc306e6cb6acd9801ff00007e000ff003c000078003f0007e0000ff0007e01fffffffffffffc000007ffffffff000000000
  | 1, 14 => 0x7e1fffc007ffe0fffc3fffe07fff3f0007e00001f0000e0003f000078078000ffe0707c038f0fffffffffffffff800ffffffffff80fc0f01e7e1ff0000003e0ff1c3c000000003ffff800000ffffffffe000000000007e3fffff8073e00eefffffffff
  | 1, 15 => 0x7ff00000000007f03f0fe1fe1fffffffe3e0ff1c3ffffffffff80e371c7321c0730c1bfffffffffff81ff03e1ff8c1ff11000000000000000000007c1fe38780fc0f01e01fff03fffe01cf803b8001c6000bffffffffffff0007e0000000000000000000007ffffc000ffffffe00
  | 2, 0 => 0x7fffc000000000003ff001fe1c7ff8e663e0e71c37367b5e6cff0ffffffff1f07f8e1e03fffc07e078000fc00707c038f0fe0701fc200001f81f0c00000000070c730e0801f803f079fffffffffffffffffc000000000000e7c01dde3ce33c7c07803ffffff07c038f0fffffffff
  | 2, 1 => 0xffffe07ffffffffffff8003ff00181fff00000001fff03fc000000003fffffe07ffff1fffe3e1c31fc38207ffc000007ffffffff000000000ffc01f81f03fc601f88070c700e081fff03fffe01fff03fc000000003ffff81f83cffffffffe000000001c071b8e3990f83fc70fcdfedf9bf
  | 2, 2 => 0xffc0ff81f0c000000000000000007fe07fffffffe307fc47ffffffffc00fc01f83c00e7c01dde3ce33c7df801ff0001ff801ff01fff807ffc003fe07e0fc039fe077f8f38ff1f7fffffffffe3ffff1ffc007ff800c0f0001ffc0e0f8071e1e00e03c05f8003f00007f8003f00fe0001fc0
  | 2, 3 => 0xffffe000003fffffffffffffffff80000000001ffffffffc00000000380e371ffff1c0730c1b9b2fff367ffffffffff8f83fc70f01f81e03cfc3fff800fc000000000000000007e000fffffffe000fc03ffffffffc00007e0000000000001fff003ff9ffffffffffff8c1ff110e18e61c1
  | 2, 4 => 0x3f007e000039f0077780380f0101ff803fff9c1f00e3c3f81f87f0c0000000000000000000000000001fffe3ffffe7fffe3ffefffff9fffffffe000003fc001f8000000000001e0003ff81c0000e003f80007f000fff81ffffffffffffe1c3ffc38600000000000070000e0f1e001e3c
  | 2, 5 => 0xfffffffe0f3ffffffffffff8cfff7ffffffff81fffffffffffff87ffc0000000000e00007000000000001ff803fffe07f8003f00fff801ffc03c0007ff0003800070780380f017fffffffffe01c000383c01c0780bffff81f83c00e7c01dde3ce33c7c078000fc00707c038f0f00701e02
  | 2, 6 => 0xfffffffffff83ff1c7f7ff3fcffffe1f8000001ffcf8ffb8000000003ffff80000000e7c01dc000000001ffffc00000707c038f0000000000fffffffffffffffffffff03f0fe1ffffffffffffffffffffffe007ff3ffff81ffc0e0f8071e1fc0fc3f860000000000000000000000000000
  | 2, 7 => 0x780000f007fe00ffff81c1f00e3c3f81f87f0fff007fffc000000000000000000007fe00fffe0073e00eef1e719e3e003f007e0f003800070780380f017e000000001fe000fc03c780078f3ffffffffffffe7c7fddfffe33ffdffffff00007f8003f00fff801ffc
  | 2, 8 => 0x7e000000000000000000007ffff03fff9fffffffffff9fe7ffc0ffc01fffc000000000000000001fffffffffffffc03ff0ffffe1fffffffe07ff0000000000000000000000000000000000000000000000000f00000000000000000000000001f8003f0000700003800fe0001fc0
  | 2, 9 => 0x7fffffffffffffffffffc79c678fbffff81f800fffffffffe00e03c05ffffc0fc1e000000000000000000fc000000000000000000000000007e1f803f079ffcf8ffbbc79c678fbffffffffffe00007001fc0003f80007e000000000000000000000000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x4bc9497ff03a3e45e7aff03f0fe193297249d2e8ab4f4d6fc7839f8f64892c892abfffff8001fffffc001ffb68092007ffdabfff54a240a976d120d92553b5091fa57ff000ffe125f827f0788bcf84fbbc79c678fb81e371c7323c2f31c7b9b2dab367ffffffffffc94a56080ab5dbf568
  | 0, 1 => 0xfd120024aaffd091fa52a52df54a5b6dab76d282f76a0efc07ff800fd2400244940e84007881fc0003f80493609fc0a22f1a13eef1e701e3eff36bfb6ffe4a52b00055aedfab47e890fc92a9fe848fd2bffe007ff36d0392dc3cba183d8234a8ab2953ffffc092007ffffffff54a240a97
  | 0, 2 => 0x4bc94049003a3e45e7aaa0120541925f80240008bcf84fb94288028580bb781b6ab6dd6ebf94a94b7d5289792ad921ff47c8bcf5555a5eaabe4ffc049001f7bfcfffaa512054b925f827f0788b8d84f2bc794678f1bf6d012400edfb57ffea9448152f686d526de00b837430aaaa5a1554
  | 0, 3 => 0x6f764d81ff2b47b578d87f07c0fe920902490288a8484d2bc780078f393ff73ff3e3cafb1d7bdbafbbb77fa243f24aa490002000ab5801568fd121f92553fd091fa57ffc00ffe25e4a4ada81d1f22f3d7f80907f0c00007edbff6d6b53effffffffffe92495224b5f42257c40fe001ffc0
  | 0, 4 => 0x24bf1b48f0d179f09f72d5d535ab6da07d80f87aee6dcdb96aea9ad5bf4487e495492291406b56b482ad7686d6d001fbd36ddc75555a5eaab24bf04fe0f0a2324648d2a2aca54c844d93f006a5c254393c07c1f809bffd012400edffd7ffea9448152e011200fc002070810e4f00701e02
  | 0, 5 => 0xfd120000003fd091fa52a500054a125f826d0288bcf84fbbc788078fbffff8124009294ac100000000000939292ffa054548acb5ee07c1dc34bc9497ff02164911c55552d0aaa6cd68db62d1754b0b290387c6070bf6fc7f695492848410156b002ad0979292b6a0747c8bcf5fe0241fc3
  | 0, 6 => 0x24bf04fe0f1179f09f778f38cf1f0176f036d56017b702d4001ff800ffffffffffffafdbf9ebfebffffd7b681f603e1dd0c1ec110e18e61c14bc9497ff02024010405502d0aa07f9b5fdb7ffffffffd2bffffffff092fc13681445e7c27dde3c403c7c05dbffb6aa005edc0b5ab5a4156b
  | 0, 7 => 0xffdb5ffff53ffed5ffffffff0fffc9125912557fffff71d7fffffaa0f6d03ec07c3ba393d86a1c35cc387e8f5bde39b1f97b8f3fcdfed59bf40c9487fc00a2a4465af603e0ec1fe890fdb7ff240008002ad76fd5a3ffffffffffffd6eff95fffb7fff9686d6d001f8b837430a01f81e03c
  | 0, 8 => 0x1fb6ffc0000000055aedfab44956d936557fffff4393fffffa809bf6d37ffd4e8f9179ebfe8fc3fd7c0f1bde39f9e1798e3dcddedf9bb00000000001b5ad4fbfaa512054ba5e4a4bff81d1f22f3d7f81f87f0ed8dac892abfffffa695fffffd428979280920076fdabfff54a240a97
  | 0, 9 => 0xfd121f925535d0919a57dfc00fbe5a1b5b4007efedff7dfd57e97aaffffffa56d40ffffffffffd4483fafffffffffffebfbf73eefbffbff7e24bf04fe0f00212004050a28ca14125f827f0788bcf84fbbc79c678fbff6d7f6d54fffb57ffffff483fffc0f1bfe7bb1e1798e3defded5dfb
  | 0, 10 => 0x40484977f00a0a4461af703f0ee1eda07d80f8774307b044386398707ffffffffffffffffffffffffffffffffc09200494a56080000000000e078dff7ffcf0bcc71ef7efffefded925d9b7d7ffffff103fffffff03ffffff6d54ffffffffffff483ffffaf5bfe7bb7fb7bbf7ffffed5fff
  | 0, 11 => 0x9224b224aafffffefbfffffff54ba5f6f4bffd7d1fb7f3d7f81ffff0c0b2501b68000b91016a000fc0006dffe89fe1e76ffebffff5e759ebfffffffdb5524a52b04055ac00ab449125912557fffff7dfffffffaa5e4002fedbff12002800156bb7ead1faf5bfe7bb5f179ae3defded5dfb
  | 0, 12 => 0xb636b6b6affffffe9a57ffffff1e7ffffffffffafaddcf2beff6ffdf000007edbff6d6b53efffffffffffffffffb6aa7fffffffffffa41fffb4bfb6fe0fd5f9fa9f778ff8ff1f121b02400780a0d80c280780600f3ffffdb243fffffffffeabf4bd57f686d6d001f8b837430a01f81e03c
  | 0, 13 => 0xe47adcf3cd9f5bdcfbffefb6afdffffffffffffafaddcf2beff6ffdf00092fedbff0004a800156bb7ead1e8fdfde39f9f97fcf3fcdfedf9bfffffe4ff0f3fffffffffaf3acf5f925f82640788bcf84fb94788628f9bf6d37ffd4edfb57fffffcfc3ffffb7e3ffcbe7ff3e3feeffff19ffe
  | 0, 14 => 0x24bf04fe0f1179f09f778f38cf1f6df6fdb6fd7757b7b2d4387ff870c022401200040e1021c8a00401404dffe9bfffe76ffebfffffe7f9ffffd120912503fd091fa57f5000fea25e4a4bff81dbf6afffffa9f87f5c00000000006869138eaa8048150600001b6dfe000000000ab45b9568
  | 0, 15 => 0xdb24bb36faffffff0007fffffaa06de4fdbff87f5f27f3d7f87f9ff0d2d012407c0a818158221c01c038293929292a0000002cb50000001c324bf04fe0f1179f09f778f38cf1f125f827f0788b8d84f2bc794678f0000000000000291006a000480007c9ffb9ff9f3ef7f9ffffdf7ddfbf
  | 1, 0 => 0x24db44c9050000001df80000001feda07d92fd774307b0443877f8707ffff936c14fffffffffebc483d7f20016400018900140000018060006dbf0dfe5f3b79f1ff77ff38cfff0142900611283a1947084084a88124092c8002b1204a800000303c000370a461864c1484608002092a040
  | 1, 1 => 0x6fff497ff03b7ff5fffff53f0febdb1b5b5b57ffffff0003fffffd0a3f6fc7f6954ffe7c7fddfff403ffdfbffbfffbf5f57daebdefdfdddfb49484973d02a0a4561af70360ee1925f827f57e8bcf84fbbc79eff8fbf6fc7ff97c92848410156ba32ad1c8f5b9e79b1e1798e3dedd6d5dbb
  | 1, 2 => 0x2edffffffc02f6e05ad5afffab58176a036d50017b202d4001fe000ff448364954ff4247e95ffc003ff9c8f5b8e3993eb7b9f7fddb6d5bb724bf04da051171b09e578f000f1e20242439e00d0d2271d7f01b07e0f6d03ec07c3ff7b7fefebd75cd7afffffffffffebfbf73eefbffbff7e
  | 1, 3 => 0xd9001b00502e8001600070c000e074bc6eb9ee5785e6b8f7be5b577cd2f2537fffce8f9179ebfe8ff3fd7c0f1b8e7993e3799e7dfd96d5fb3ffffe0490afffffffffaa512f54bfebd60208017c5e6b8f512090224f81e37dc7f33c2f31c7b9f3def3e7e8fdfde39f9f17dce3dcddedf9bb
  | 1, 4 => 0xfd7adc71ccaf8bcd71ee6cb6acd9fa3f7ffbffe7e5ff3cffbfffff7fe4892c892abfffffbe95fffffd5296dffeddb5f8bdffc3bf01fffe03f00000000000a0204608820020040a5e4a4b6f8151722b2d4381f8070f91eb0104007d6f73efea9448152ffea5ff27ebffad3ff5bfff8e7ffd
  | 1, 5 => 0x1fb6f500000000055aed0ab47fffffffffff5fb7f3d7fd7ffffac92fc13f83c45efd27ffe3ceb3c7fb649766df5c94a56000ab5dbf540f47efc71cc8fcbfe79fe6db6acdbfffff924807ffffffffd52e91aa5db448364954c54246695f7c003ef92449644955fffffd36efffffea16
  | 1, 6 => 0x4bc9497ffafa3e45e7aff03fffe1ffbb7fc0fff7e3dfbc6c3fe3f87f40bb781b6ab00bdb816a000ffc0063600460060e1a827142122822244ffffe97ff03ffffffffff53f0feba4c484bf281d1c20f393f81c07f0b81e373df3e3c2f31c7bdbafbbb760000000000000000000000000000
  | 1, 7 => 0xfd121f92553fd295fadfffc20ffef27fe024800795f63af512090224fd1fb8104003f2ff9e7e89448112ffb363ffcaa7ff1a3feeffff01ffefffffb49f0fffffffffaf5d735ebeda0700080174307b0441001002076d03ec07c3ba102d8001c314c381fa243f24aa7fa123f4afff801ffc
  | 1, 8 => 0xe4ffdc79cc8f2bec75ee6cb6acd98176f036d56dbfff7ffd529ffaa5c9bff93febf45fffa7ffe3cfffc7e015a00d8140052c00a4000718002249b04fe051170909e578f280f1e125f827f0788bcf84fbbc79c678f892fc37fbfc45e7c27ddf7cf73efc979292ffe0747c8bcf5fe07e1fc3
  | 1, 9 => 0x9224b224aafffffe0007fffff00000000b4007e0000000000560780a24892c892abfffff9823fffffc103686d6d000a0b837430a01f80003c9224b224aafffffe1857fffff00a49125912557fffff00d7fffff800f81f3f1c73b3c2fb9c7b9b2dbf367fa243f24aa6ba12334afbf801f7c
  | 1, 10 => 0xffff4049003ffff5fffaa512054bf23f6e78e7c7a5fe3cff37db766ff6c92c892abffffff881fffffd5000481c00341800c1c0110000e6001fd121f92553fd091fa57ffc00ffe6da07d80a8174307b044386100706d0dada483f5746ea695e3f03fc79686d6d001f8b837430a01f81e03c
  | 1, 11 => 0xffdb497ff03ffed5fffff53f0feb800000125560000000000016f8001bf6d25ffc0edfb57ffffd4fc3fafc0f1baeff91e1798e3def97f5df3ffffffffffe4a52b04055aedfab400000fdb7fe000000002ad76fd5a12f252527c0e8f9179eabc05c1786497e09fc0a22f3e13eef1e701e3e
  | 1, 12 => 0x6fdb4dfff53174919e57df2d0fbe7ffff4bff81ffffffffffa9f87f5ff4487e4954ff6b57efffff483ffe000000000036a121f4a54a000a94e0f9dc7fcc8f2bcc75ef6cbeaed9fedf8fff2f9ff8d8ff2bfff467ff3ffffffffff92bdbc16b56bffead605dbc0db55804a540800005be000
  | 1, 13 => 0x4b60f00000000050a28ca147ffff024801ffffffffd528902a5fffff812400ffffffffea9448152ffb7e3ffcbe6bf3e33eefbff19f7ee078dff7ffcf0bcc71ef7efffefd80125000056000950000000078003f4487e4954ff4247e95fff003ff9ffffc9b60a7fffffffff5e241ebf
  | 1, 14 => 0xb636b6b6afe4a52a00055aedfa147e9b5fc92fffe8ddfd2bffe07fff2d0485a001417024061403f000078979292ffe0747c8bcf5fe07e1fc3fffff6c90ffffffffffaafd2f55fda1b50000002e0dd0c28028000053ffffa56d40ffffffffffd4483fae497e3ffdffa2f3e13eefbffbff7e
  | 1, 15 => 0x936f00000000005502d0aa05a1b5fdb7fe2e0dd0c2aaff6fd5f381e371c7323c2f31c7b9b2dab367b681f603e1dd0c1ec110e18e61c1000000000001409018500500000a0176f036d56016b50290001ef800bffffffffffffd6eff95fffb7fff92449646d55fffffd040ffffffe00
  | 2, 0 => 0x24aac000000000002df000783c7f38e667c5e738f7367b5e6ced0dada92bf1706e861403fb7c078979292fea0747c8bcf5fe0741fc300001b00f0c00000000050c530a0125f827f078dbdfa7fffd79d67afc00000000004563426dca1440142c9792bffffff47c8bcf5ff5ffffeb
  | 2, 1 => 0xffffe06daafffffffffaa53ff54b8176f024800017b702d400090000f6d93ec07ebba1cbd8221c31fc38205dbc0920036fffdfff54a240a97db405b01f02e8605608870c700e08176f036d56017b702d4001ff800fffff93fc3cfffffffffebceb3d7fc0f1b8e3991e97b8f3fcdb6d59b7
  | 2, 2 => 0xdb40fb01f0e4840b000050c530a06da07fdbfff74307b046bd77fd7a5b6fc37f97cc5e7c67ddf7ce33efdfa257f24abffa137f4afff807ffc24bfa4fe0fd179fa9f778f38ff1f4976f936d56257b702d4007ff800d2f2525ffc0e8f9179ebfc0fc3f87fa243f24aa7fa123f4afff801ffc
  | 2, 3 => 0xffffe049003ffffffffaa512054b80000000000dad6a7dfd528902a5f81e371d7bb3c2f31c7b9b2fff367ffffffffffcbcb7638aabfdbf57cb436b6800fc4812a00000ac0f0147e890fdb7fffe848fd2bfff6ffff000007e495400000000156b002ad1ffffffffffdd4e5ec91af5dff5e9
  | 2, 4 => 0x24bf007e001179f09f7785380f0b37ffa6ffff9d1fb2f3d7fd1fe7fac9048000000454242694a14001429fffebffffe7fffebffffffff9fffffffe049003ff5bbfe52a500054a25e4a4bff81d1a00f303f81687f000bb781b6ab28bdb996a080ffc106493609b40a22f1a13eef1e201e3e
  | 2, 5 => 0xffffffff5f3ffffffffffffacffffffffffffa9fffffffffffff87ffd2400000000e84007880a80001501ffb6bfffea7fe923fcafffda1ffc4bc9497ff0303c418727d03d0fa17ffffffffffa5eb5c393ed7effdabffff93fc3cd7f7ee7dde3ce33c7c979280fe00747c8bcf5f40741e83
  | 2, 6 => 0xfffffffffffffffffffffffffffffedf8024001ffcf8ffb9528802a5bffff812400d7f7ee7dca1440142dffffc092007d7edfcf5540240a83fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffa5ffc0fafdbf9ebfc0fc3f8692001224a0400002000aa0001540
  | 2, 7 => 0x1200101000820780000f007fedaffffa9f5f22f3d7fd7f87fafff6d7fffd492900410156bb42ad0dffe9bfffe62fbe33eefbe7b9f7e24bf04fe0f10396087278a38cf157e890249029fe848fd2bd78007af3fffffffffffff7effddffff7fffdffffffb6aa7feb77fcafff801ffc
  | 2, 8 => 0x89007e00002000040500280a007ffff6ffff9fffffffffff9fe7ffdbffd37fffc809484101568b72ad1ffffffffffffffffffffffffffffffffe97ff024a52b0405502d0aa0120902490280000000028500050a12f25012400809004100000000001fa243f24aa7d2003c40ff5801fe8
  | 2, 9 => 0x7ffffffffffffffffffffffffffffffff81fc00fffffffffe94e83d2fffffc9fe1e494a56080a14519428fd120000002480010000000000007edf827f079ffcf8ffbbd79c67afbfffffffffffad4af981febb7ffd0497e009000004240080000000000
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 113 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 113 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 335 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 335 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 335 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 335 then wireAt i else 0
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
  | 6 => 17
  | 7 => 427
  | 8 => 435
  | 9 => 30
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0xfe3eed2ff07f599df0387c65d690940eb2d9ff5ca26647de946ba36a8d449f3476b3c686755fed6a7339a50d60cce5f655f1f0d74525d6553f2916b51bf0b8ef13310b94
  | 7, 0 => 0x1cadccc41c60ea6b1c58d3871bf5e1041bda5ac61aa030a6195cd3261881bb0a1874ded01848586618017b2e175808f017115e69166030cc163d2d17160187df153e33c31525feb914a2713214686df714039190137d159a1288ee5b1268610c12373fbc1221086011ec4a091184775f1105c6a51101aadf109796260efe9d130e9bbe830e150fb00de589d40dba13390d1898a10ce706bd0c80fbd50c56ccd00c51f0e90c1a8ae60bfe21200be626c50b9916730b66c6c60a35e04f092ba0000891d3ec083b5b85076ca8b50752c675070f914506eb86ba0693111505d549730469870f0453a716037872b202af43b60218019b00bd3370008c89e7001c9586
  | 7, 1 => 0x432590b941ac32314173eeaf40de5021405c40e340445748403878c83f81091f3f61959f3f0ca2f23ec241663d306db33d2e7dc53c58ab683c0f25153b708dfe3b29b0c63b29914e3a6dfa2b39886664395d73d236c2c61036b910d836a54b3236630e693652973f34ee810e328181fc3226858531e4291431cb1f3230be63352fce003c2fab20bf2ea2529b2e51cea52d9f33e42bc090202bbf38c12b57f9062ae9074228a985ec28124cda27658a05275b837c270fd62226a0a84a26668a432650a4c8252993fe23daaaca233cdc41227764612273fc402202999221e0260020e55250208cfc251fb9757b1ef4430f1e4bb9171df713c21d9d66c01d104330
  | 7, 2 => 0x6b7f01cc6af3971569840b4f6810f87c67bc2ba967886c83668d86cd6548fcf364e4a61b63e0daa362d1bbfe6105ed1760f4b70060da198d60ad96c65fc444005f80e1005f57bf115ef28c9d5e53586b5e0501665d2738d75c8581a55c6f06355b50d13e5b2f385c5ae670115a9e3d925a25d20559b96e775973576b5801c42a57896fd0575a398056fee7b256c64e4356b5173b5627727b560ede9a54ff352254e2d8f754883a7952f635d451fe637951b78641517c229150ffbcde50163bdf4ec40e8a4e04f6154d3320ad4c83a5fa4c76b6584bd606374abd17144a1cc89e49a51942493727804884a17c48805e2248471d16464e6ea4446036eb4398d6e6
  | 7, 3 => 0x973391219709c67596a425cb940676a093dbdd1893d1fa3b9117501e9114064c90fb7e4b90c31ddf90c20f4b9085ce4d8ff2cada8faa386b8f4736618e1bccad8e18bd358e0bc07a8d4c72af8abe55c88aa8e5f589aeb170896d434e8955c3758943d5b0875bae16870254368670cba385b558cd8561294c847892e4846045eb842ce8478422344c83d5cc5e83c67bf483420aeb8338b34d8215a080812d36fe8114bdd581123de1808fa23c7e1641fe7e09bf007d4e079d7bf5e21c7b35e33179269ed07897571877eb28e977d0a0647756b3d0760eb67b7567283f74c34c0c74ae44da7473effc738459b973233e1f713b16856e57fb536cf3e28f6bf508ef
  | 7, 4 => 0xc18604b2c1275bc5c041c7fec03691f8bfb78c9abf9f569dbf6b63e0be2ad96ebda6d551bd482c64bc62989dbbacd4a2bb8b5491bb887c7fbabe8c3aba45ad4fb9012b50b8dfe71fb89c9b0fb7ae08a2b7abe818b777c4cfb720f2d4b55bb435b500b7beb3d6707ab398956eb2df2d80b2789a5bb2115aa0b17be717ae996afaae322b3fad5428b2acc4bd5cac2c6002aafa63baa9998792a9979555a8dd8e65a4a9a228a3b7d7d4a39daa41a3120dc9a23591f7a1c0eaf5a13bc272a0c97d86a04b1ff39f3b1ca49ee8402f9e94a6369db3b2ca9d693aad9d1992669c797e4c9b5173369b02a3d69a63a1d999d39a8b993a630597be88cd97bb0c79979656a2
  | 7, 5 => 0xe4ae3a4ae42b15fce3e75bade3d1af63e31ab5a9e27035d3e24d3f82e2269ec9e20ec6cfe1e899f6e0cf0ae9e0cbc117e0466f40df281c36de83f0e0de096a95dc3ecb7bdc1e7956dc185a64dbef145fdbb49797db8b9fa6db8828b0db5565aedb126aabdaf1cd85dad63e3adac79d07d8b3a6c1d74b9fccd6ecf6dfd6cf9d79d6076318d5fe0f03d4fca1f7d4b8aee9d4a41cafd2f06e18d1a91410d17678aed14c61b5d0100f4bcf007eb0ce860bb7ce229952cd97494dcd3d5fe9ccfa1e18cc493475cb214f4fc9f7080bc8c84686c871f6cbc861f688c83e3575c7d6f5bac62dc337c5ce7ccec5c6048cc506b13dc463f80ac439c78cc26c7280c1e6d52b
  | 7, 6 => 0xff6babe3fed01455feb05e48fe9888c1fcef2995fc16a82bfc15004efbec77adfb762a92fb48ea22fb3c0fc5fa73d564fa66c5d8f906bdb1f7f4781ff7ae3510f77d9447f75ce064f5dd898ff47c8197f41548bef3e928d1f329fe9df2713c5bf180fe26f16413b5f0efa983f002dabeee5c41c7ee330f85ecad6d1cec953893eb8a2c20eb7388ebeb31f22aeace742aea7cf007e8bdf12de73c13c8e64f6534e63a5bb8e6036a68e4b06ecd
  | 8, 0 => 0x28501ec7279ef90527700177263c19f42629e4ba25c7729b254a64ef24ebbc0224582c842406283b23771c992337f35b224ab559216a7a5e20413c611f6c42e51f598dcd1df557b81cb620801c4f9d401b7a5e6c1aea0a4d1a69146e17d0b1b817beeb92168f19c1165c07191634e8be13f182571398ef5013741cbf13172ba712afea60127e084312034bf411aa665d0fd78a7a0f3ad1d20dd52f760dcb36fc0d82bce40ce9471e0c96cc030c773f860adca4e30ab35a530a7c280e0a6e173a0a39349c0a332f5109c00ece074f616d072b4421068a0226053879fc04c0635402aad2c5029f3d0302364b0c019e5401012c952500e490f200e34df100ddf2a3
  | 8, 1 => 0x48c49ed04881287348729a8748262bfc4729fcca467d24f3465f8381462a81b7460f732744a1f912449bf73f4424224d43ef3faf428f55044273a13c41bedf3841579f7d41063c87404bf199403b100f3f3c68383ef803273e70b6583d421e443ceb48163c5548163bef7fd43b6409d33ac240543a93fdb639b58883394fb8b438e13390378e462f37839df3375cae6736b8da2f3674907335a63ddb353ad8eb351f28e73517af453415ef49340a2dc33380ffa7326090e231cd2cc2316461b02ee480802e8161812e5e87332d964cd22d85324f2d616a342c54b4db2b6edaf12b61d0852a7f57d22a709c152a4383fa29bd37e2298a64c9292cd5a028c93b4a
  | 8, 2 => 0x6ecdba586def1a866d9071996d58edfc6caaddd26c7230226c2af9786c21c35c6bdfc9916b6945db6aad1ab5696c7d4d68cac957689a8b93687be4eb686b79bd670c27f9668492776673a3f3661c891c65a3f96a659bd6d4658d4dec657e3cb16548fcf365141a55648b31c763e0daa3632cf898623d59bb61c4ca0960de9ed75f0070025ee1b02f5e7a70745e46c38d5e10b92b5d9313835d7a22bc5c0969285b642e405abc8ed05a3189ca5a04d7e259e10fc758afec95583fe4dd582b812f5709eed657071c3856cab362547a381d5288adbf520cb6184f8361d94f23b3f54d654bd94c3413564c197ce34beff0934ba432784b8bd0864a13c5714982a83a
  | 8, 3 => 0x904481bd8ff294fe8fd5b8278f76f72b8f532f108f07ff298e51afca8d8d8c8c8bd5dd3d8b44b64e8af104c38a80765f89bf663988d9bf08878f7c00873abcfc869920c3863e8dca85a5fba6848e7339847d64f584515c628379858d8338b34d8059a2527fd0a08c7f3218677e29b6107ddf8e827cd1c3137c5139427c29ac4f7be224367b6994847b34b1e67b0410d47a73dcc57a72d5957a4a86af7a32246e79eac4a47703944876f5200b7610422375a33844758352767524f88675001a6b7433b9e773f2d57473d6544573c806ee739aba4d72973ea3724be98d723112c2722f1a60716e180b712eded3706ee5426ff842d26fdeeb236f18262b6efb5b9c
  | 8, 4 => 0xb428e0a8b3a73663b36f1e86b2eae545b1e4d48fafe6373aaf18598aada8e087ac905a35ac0707d9ac03c689aba72f48ab5143c1ab24231eaaab0016aa8f5ebaa9fe99aea9dcb0daa8b166afa854886da8249728a7b6a8d1a7b45779a7a52599a7325707a6cad64ca6c36e48a641cd3da6132c8fa5e1048ba595d4a4a45d8df3a381d7eaa2dc573ea12276089fe86e8d9fdffdca9f796eda9f7083209d9b0b2d9d5b548d9d4e86f59d4346a79c0081ff98a02c33971b78fa971b0b0c95cf9faa9575775e94ba15be94964da393ef512a93bc194992e93b1e92b87b08925f47ca922391349193bfe8916cbbed913ca0a89117501e90ca03d590bff9e990bdf752
  | 8, 5 => 0xdb34880bda3e4308d7575791d72c1efbd54dbb4ed4f48d21d4029aa7d3803890d3261dd9d303e22ad170931fd134612bd12c9509cfe6e6c3cf7e006acf2bfc21cf1e1ca8cecdbb2dcd75390ecd087d4bccf611f9cc48fdc4cb9ed109cb56f0a8cb4cccc0cb0bf4d2caea6e3dcad798a1caada87dca247a61c9eba3e0c9d64155c8ca003fc8056c20c705df31c6baaf4ac6ac745fc6961c3bc5abd254c4c3a943c31a71ffc2054b3fc1c961a3c1c7c6d9c01f313fbffa6377be46a967be447e4cbe3cff8dbdadf2e6bceb6dddbc61b383bbe65413baf6b536ba7e2584ba5dd02cba193071ba0fad65b91526ddb883a0bab7f3667ab6e81122b6074455b5f3d32a
  | 8, 6 => 0xff4ee851fdae81a5fcd07d12fba678c4fb7f6cb6fb615ed6f9cf5244f7e6f7f4f7965a78f7705476f6b1a46cf5fca222f5d284e5f589f083f4a87c20f2d80fa1f2d2750bf2b86089f1551f9cf110d2ecf0cb414af0c94cbff09d6ea6f09436ceef56e089ed4cb68cec49cb77eb6e52dfe9c11186e9b0e5b2e955a311e90c618ae7b46f4be6c9add1e646e807e642a797e5b9d19ce5439b84e4f1973be4ee52bee2b31bb3e2699555e1daa23be079795be052c65fdff6d8e6df6958f2df632782deea97d0dd2676c2dcdb46db
  | 9, 0 => 0xfbec77adf4ea3e47dec9a6b6ddcd7784dac79d07d292fa8ecbc2a3a1c439c78cc2f82f95be137c31b2f317faaa179779a31aba40a11191f49222e7707be7163e7b9511f56aa6156163e0daa35c4f4d0e586cdc5d4d8b8bdc3dd5d1c12a92cbe4227957f715d5932113753dcd12859ef0120d0f3e0a79ceff
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x3108a9008000000000000030144000046085201001aa6a1000010400880400c222a402002540a200002324a100800d502880000848244020042508200000000000080019028800008c082402004140a201002128410080115450800002c90040200064122002ca0040180b6500200c07b2400a8602dc15454300e02324a180a7041400c07886a9a86009c10440301e210240180a1180214c0588ca18a600c435054300
  | 1 => 0x1300a90080115008804000702440000634162010010a0310080006048800000b20a40200364802010010a4210080101018804008c10240200310d42000030840900801154508040082a084000021484200002300a90080055150804002c02a4020005812201001002a1008011901880400c022a402000280e20000034801008001602880000090a840200350942000018a621000000604880400820144020036085200
  | 2 => 0x4051008018c454800008c19240000360552000032a0710000085048804008c9a840000611092010020280100801000188040080824402004540a200002320110080188454800000b22a40200000121010002c091000018021480400050244020060109201003288690000095048800006a8244000040080201000322a100000410188040086a1840000610d52000002c821008011502880400c012a4020041054201
  | 3 => 0x1b242100800411008040082824402001540e2000002c2a90080098104804002a80c400004540620100328649000009931080000050244000020014201003026210000015050804000002c200001540a201002080310080185058804002a80440200460852000002c0510080115048800000b0044020041406201000000308080100050804002c82440200324c820000082091008009525080000821884000061115200
  | 4 => 0x12a07100000d503880000409004020025406200001aa031000010541080400ca10a40000058542010002c8490080118254804000c024402000180e200000b20510080006028804000d0a840200105002010022a091008000201880400ca00c402002549420100310869000000a150804000b0aa4000000854201001882a1000010902880400c221a400004240220100208801008010404880400ca814400004640a201
  | 5 => 0x32a0310000194314800000b082402004000a2010032a0910000100008804008480c40200350542000022a071000005900880400c212a4020045406200000aa0910080016214804000b202402001040a201000aa0510000041008804000b12a40000058d5200000aa2a100000850288040042804402004040a201002020110080184324800000b01c40000154062010002c031000001935080000010244020005806201
  | 6 => 0x2a0808000043040000001022020000105101000000a880800001004040000190200000000a10000000428808000021440000001082020000012100000000708000000354400000000c2000000095101000006288000000424404000022a2020000100101000004a8800000005840400000142020000002101000008088080000250400000020820200414022010002c8010080191058804000b22a4000015412200
  | 7 => 0x8a08000000324400000021a2000000084100000006a0800000042440000000aa20000000c41000000040080800002504040000210200000010510000000820800000045040400000822020000054100000000a08080000154404000022a2000000108101
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 41 (i % 32)
def CV : Nat → Nat → Nat
  | 6, 0 => 0x50b0a0204080907080706050403020100
  | 7, 0 => 0x29282726251e24232221201f131e1d1c1b1a191817161514131211100f0e0d0c
  | 7, 1 => 0x3e3d3c140d3b1e3a390d382937220c3619351f343332311330132f2e2d2c2b2a
  | 7, 2 => 0x4c133a13374b4a491e312e134847111e46292645231f444313421c174140173f
  | 7, 3 => 0x2313415d5c5b3f3c325a59471158570d38565522455453325251503d4f134e4d
  | 7, 4 => 0x681c5d3f1e673c1b59664c0d381e6522641e3252131e631348623c614f605f5e
  | 7, 5 => 0x1e724c50135f13716413700f6f6e4e1358626d6c6b132e60536a581e695e1e41
  | 7, 6 => 0x57134e818067736b131e7f5f7e697d7c447b5c7a795878712e6c7776750e7473
  | 7, 7 => 0x8b711213698a501389136e1388134472875c866785138413767583533c820e13
  | 7, 8 => 0x9b8b12629a99983c727f5c9796957e851e94137a93139291907a4e8f8e8d6b8c
  | 7, 9 => 0x4da892131e133c7aa1a78e1319a68c7f9aa55057a44d1c94a3a2a1a09f9e9d9c
  | 7, 10 => 0xa05e587a9d8ea6b08cafa51e9aae2c0c50a3a2524c0fadac13abaa377e139aa9
  | 7, 11 => 0x4d6717130cba13b9b8b7a1b6113cb5b41313b3ab44b2191e137e5713602cb192
  | 7, 12 => 0x2c13c228c16ea120c01d37111bab5713bf2e121ea00f299dbe1e1fbdbcbb1c9a
  | 7, 13 => 0x13c419671330c31e13134d
  | 8, 0 => 0xd1d0cfc9c71313c86767cecacd501ecac8cccbc8cac91367c8c71ec6c5131367
  | 8, 1 => 0x711ecad9c9c75013d86767d1c8cdd750c9d6d5cac813d4c9c6d31ed2c8cd7167
  | 8, 2 => 0xda1e5013cc13d013ca50d6ca71d313d3dcd1c9cad1c8711e71c850dbda13501e
  | 8, 3 => 0xd4d3507171e4e3dee2d1d8cac8e1e01e1e13d1df1e1371c9dcc7cadedd6713d4
  | 8, 4 => 0x501e1e71d313e8da67d8d1e7cce150cbe6c81ec9d8dcd3d71ed0e5e2d167cc67
  | 8, 5 => 0x505013d2671edbe0d5d8d6c91edc13d8c96713d3d3e0c8d371d1e913c8d1d1e8
  | 8, 6 => 0x7171d1671ec9d1e6cedcd4d3d013eceb67ce71d8e8dad7d113eb1ecc5013e2ea
  | 8, 7 => 0xcad4d4eddbd51ec871eb501eeed7cdd8edd8e2c51313d267dd50cad313cae3e0
  | 8, 8 => 0xddf2d3e5eee350c9d8ded1c550f1ce13c9eceb71f013ccf0eae7c9ef50e9e6c8
  | 8, 9 => 0xc9d4ded8f3c913ce67c8c9d4e7ebd41ef2f0eacac8c5e750cacbdfdfd4dbd5d8
  | 8, 10 => 0xd4f3edd9e513cae1e571cad4f2d867c5c9eccbd367d8d8c8e2ddd313cb71e367
  | 8, 11 => 0xcf67d4e4d3e1cad1ead81ef31ed2d3c9c7f1cac813ecd11ec8e6d813ca1edfef
  | 8, 12 => 0x131ec8ca1ed4e450d3671ed7c9cdd467e5c971caf150ecc8df50efe9d4d4edd9
  | 8, 13 => 0x1ed3e5c6cae1d150dfd4c9d8d2e9c9eec8edcf
  | 9, 0 => 0x1e1e1e1e131313131e13131e1313131e13131313131e131e1e13131e1e1e
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 10 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_111 roots_111 9 s ws hint
  | 1 => checkCutEntry dom_126 roots_126 9 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_111 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_126 _ hc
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
private theorem z6_32 : ∀ i, 32 ≤ i → i < 35 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 3 32 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 35 → Z 6 i = true := (range_split z6_0 (range_split z6_16 z6_32))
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
private theorem z7_432 : ∀ i, 432 ≤ i → i < 436 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 4 432 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 436 → Z 7 i = true := (range_split (range_split (range_split (range_split z7_0 (range_split z7_16 z7_32)) (range_split (range_split z7_48 z7_64) (range_split z7_80 z7_96))) (range_split (range_split z7_112 (range_split z7_128 z7_144)) (range_split (range_split z7_160 z7_176) (range_split z7_192 z7_208)))) (range_split (range_split (range_split z7_224 (range_split z7_240 z7_256)) (range_split (range_split z7_272 z7_288) (range_split z7_304 z7_320))) (range_split (range_split z7_336 (range_split z7_352 z7_368)) (range_split (range_split z7_384 z7_400) (range_split z7_416 z7_432)))))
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
private theorem z8_400 : ∀ i, 400 ≤ i → i < 406 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 6 400 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 406 → Z 8 i = true := (range_split (range_split (range_split (range_split z8_0 (range_split z8_16 z8_32)) (range_split z8_48 (range_split z8_64 z8_80))) (range_split (range_split z8_96 (range_split z8_112 z8_128)) (range_split (range_split z8_144 z8_160) (range_split z8_176 z8_192)))) (range_split (range_split (range_split z8_208 (range_split z8_224 z8_240)) (range_split z8_256 (range_split z8_272 z8_288))) (range_split (range_split z8_304 (range_split z8_320 z8_336)) (range_split (range_split z8_352 z8_368) (range_split z8_384 z8_400)))))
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

def target (x : Fin 7 → Bool) : Bool := (340282303617636595693753827072734658560 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [2, 1]⟩, ⟨.and, [3, 7]⟩, ⟨.or, [4, 8]⟩, ⟨.and, [6, 9]⟩, ⟨.and, [2, 6]⟩, ⟨.or, [3, 11]⟩, ⟨.and, [1, 12]⟩, ⟨.and, [0, 2]⟩, ⟨.or, [13, 14]⟩, ⟨.and, [5, 15]⟩, ⟨.or, [10, 16]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_101543__k11_aux

theorem PEqualNP.Outside.V_meta_101543__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282303617636595693753827072734658560 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282303617636595693753827072734658560 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_101543__k11_aux.upper, PEqualNP.Outside.V_meta_101543__k11_aux.lower⟩
