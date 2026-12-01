import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_95890__k11_aux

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
def goal_94 : Nat := 0x3ff3fff03ff3fffffffffffffffffff03ff3fff03ff3fffffffffffffffffff
def roots_94 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0x757077757577777075707775757777707570777575777770757077757577777
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_95 : Nat := 0xffffffff00000000ffffffff
def goal_95 : Nat := 0x357377703573777575777775757777703573777035737775757777757577777
def roots_95 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_111 : Nat := 0xffff0000ffff0000ffff0000ffff
def goal_111 : Nat := 0x777077737773777077707777777777707770777377737770777077777777777
def roots_111 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_125 : Nat := 0x33333333333333333333333333333333
def goal_125 : Nat := 0xf5f0fff0f5fffff0f5f0fff5f5fffff0f5f0fff0f5fffff0f5f0fff5f5fffff
def roots_125 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_126 : Nat := 0x55555555555555555555555555555555
def goal_126 : Nat := 0x3ff0fff03ff3fff0fff0fffffffffff03ff0fff03ff3fff0fff0fffffffffff
def roots_126 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0x357077703573777075707775757777703570777035737770757077757577777
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_94
def pairsG : List (Nat × Nat) := [(78, 14), (90, 26), (92, 28), (94, 30), (78, 70), (78, 74), (90, 74), (78, 76), (92, 76), (90, 82), (92, 84), (94, 86), (90, 88), (92, 88)]
def r1sG : List Nat := [78, 90, 92, 94, 78, 78, 90, 78, 92, 90, 92, 94, 90, 92]
def r2sG : List Nat := [14, 26, 28, 30, 70, 74, 74, 76, 76, 82, 84, 86, 88, 88]
def mpG : Nat := 0x3fff
def pool6G : List Nat := [103759397916174]
def xsM : List Nat := roots_94.map (· &&& dom_94)
def goalM : Nat := goal_94 &&& dom_94
def NN : Nat → Nat
  | 3 => 1
  | 4 => 6
  | 5 => 7
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x4ff45ae1
  | 4, 0 => 0x8ae695f7734e8eea63a2ce1e4a972ed02e5aa3580c1de3c9
  | 5, 0 => 0x7b1311cf4a972ed0438118903c99c6c82e160aa01a75e0b10955c821
  | 6, 0 => 0x7b1311cf
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xa0a0a0a0000000000000000141414140000000014141414222222220000000022222222555500000000000000000000aa00aa00000000000000000155540000000000015554000280028000000000000000000440044000000000000000000
  | 0, 1 => 0xaaaa000000000000aaaa000000000000000155555556aaaaaaa800000000000000044444444000000000000000000aa00aa00000000aaaaaaaa141414140000000014141416a8000000000000000000000550055000000000055005500
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x2103
  | 4, 0, 0 => 0xb265425a3465394265348547465434
  | 5, 0, 0 => 0x2865d5026534265d35865d45865fd5e28655286dc5
  | 6, 0, 0 => 0x2865d5
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 16
  | 4 => 20
  | 5 => 24
  | 6 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 95 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xb6f6dbd6beff4efffff4eb6f5afb
  | 0, 1 => 0x2c4000fffdafb0001242fd3bfff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3640d9d29efe00c783e0e0600060
  | 0, 1 => 0x7c400fffc0a70387f262c0031ef
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 14 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 14 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_94 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_94 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff00ff00ff00ff000000000000000000ff00ff00ff00ff00, 56)], [(0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12)], [(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)], [(0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14)], [(0xff00ff00ff00ff000000000000000000ff00ff00ff00ff00, 56), (0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_94 == dom_94) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_94 goalM u ys) : RunD dom_94 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_94 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 6 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 6 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 7 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 7 0 = true)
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
  scr dom_94 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_94 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_94 roots_94 goal_94 7 := by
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

theorem low_94 : Lower dom_94 roots_94 goal_94 7 := S_94.noCircuit

namespace S_63
def pairsG : List (Nat × Nat) := [(3, 1), (3, 2), (7, 5), (21, 5), (7, 6), (11, 9), (11, 10), (44, 12), (15, 13), (29, 13), (45, 13), (15, 14), (46, 14), (19, 17), (21, 17), (19, 18), (21, 20), (23, 22), (27, 25), (29, 25), (27, 26), (29, 28), (60, 28), (31, 30), (62, 30), (35, 33), (35, 34), (44, 36), (39, 37), (45, 37), (53, 37), (39, 38), (46, 38), (44, 40), (43, 41), (45, 41), (43, 42), (46, 42), (51, 49), (53, 49), (51, 50), (53, 52), (60, 52), (55, 54), (62, 54), (60, 56), (59, 57), (61, 57), (59, 58), (62, 58)]
def r1sG : List Nat := [3, 3, 7, 21, 7, 11, 11, 44, 15, 29, 45, 15, 46, 19, 21, 19, 21, 23, 27, 29, 27, 29, 60, 31, 62, 35, 35, 44, 39, 45, 53, 39, 46, 44, 43, 45, 43, 46, 51, 53, 51, 53, 60, 55, 62, 60, 59, 61, 59, 62]
def r2sG : List Nat := [1, 2, 5, 5, 6, 9, 10, 12, 13, 13, 13, 14, 14, 17, 17, 18, 20, 22, 25, 25, 26, 28, 28, 30, 30, 33, 34, 36, 37, 37, 37, 38, 38, 40, 41, 41, 42, 42, 49, 49, 50, 52, 52, 54, 54, 56, 57, 57, 58, 58]
def mpG : Nat := 0x3ffffffffffff
def pool6G : List Nat := [34218524606721]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 5 => 1
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xb2ffe054
  | 6, 0 => 0x69904ec9
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffffffff00000000ff00ff00ff00ff00ffff0000ffff0000ff00ff0000000000f0f0f0f0f0f0f0f0ccccccccccccccccaaaaaaaaaaaaaaaa
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x46885
  | 6, 0, 0 => 0x34a886
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 19
  | 6 => 22
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 64 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3ffffff401480fd0fca7f07f83ffc041ffe208fd0fca5005202beabf9eb5f9cd65d65e5ae5ddcbdcf6bfef7f
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3fffffe000000f80f807f07f83ffc001ffe000f80f8000000001e01f9e31f9cc64c6164a6148c0cc720c672d
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 50 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 50 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_63 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_63 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24)]]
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
  scr dom_63 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_63 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_63 roots_63 goal_63 7 := by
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

theorem low_63 : Lower dom_63 roots_63 goal_63 7 := S_63.noCircuit

theorem low_95 : Lower dom_95 roots_95 goal_95 8 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaaaaaaaa00000000aaaaaaaa, 2, 3)] (by decide +kernel) (by decide +kernel) low_94

namespace S_111
def pairsG : List (Nat × Nat) := [(3, 1), (3, 2), (7, 5), (7, 6), (11, 9), (11, 10), (44, 12), (15, 13), (45, 13), (15, 14), (46, 14), (78, 14), (35, 33), (35, 34), (44, 36), (39, 37), (45, 37), (39, 38), (46, 38), (44, 40), (43, 41), (45, 41), (43, 42), (46, 42), (67, 65), (67, 66), (71, 69), (71, 70), (78, 70), (75, 73), (75, 74), (78, 74), (78, 76), (108, 76), (79, 77), (109, 77), (99, 97), (99, 98), (108, 100), (103, 101), (109, 101), (103, 102), (110, 102), (108, 104), (107, 105), (109, 105), (107, 106), (110, 106)]
def r1sG : List Nat := [3, 3, 7, 7, 11, 11, 44, 15, 45, 15, 46, 78, 35, 35, 44, 39, 45, 39, 46, 44, 43, 45, 43, 46, 67, 67, 71, 71, 78, 75, 75, 78, 78, 108, 79, 109, 99, 99, 108, 103, 109, 103, 110, 108, 107, 109, 107, 110]
def r2sG : List Nat := [1, 2, 5, 6, 9, 10, 12, 13, 13, 14, 14, 14, 33, 34, 36, 37, 37, 38, 38, 40, 41, 41, 42, 42, 65, 66, 69, 70, 70, 73, 74, 74, 76, 76, 77, 77, 97, 98, 100, 101, 101, 102, 102, 104, 105, 105, 106, 106]
def mpG : Nat := 0xffffffffffff
def pool6G : List Nat := [87202046476545]
def xsM : List Nat := roots_111.map (· &&& dom_111)
def goalM : Nat := goal_111 &&& dom_111
def NN : Nat → Nat
  | 5 => 1
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x7dd88e6e
  | 6, 0 => 0x8166842f
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff000000ff000000ff000000ff00f0f00000f0f00000f0f00000f0f0ffff000000000000ffff00000000f0000000f0000000f0000000f000cccc0000cccc0000cccc0000ccccaaaa0000aaaa0000aaaa0000aaaaffff0000ffff0000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x46885
  | 6, 0, 0 => 0x26a886
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 19
  | 6 => 22
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 112 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfd4ff0fd4ff0afcf9cafcfccfffa00fff540ad4f90ad4fc0d6b5ffd6bebf73bc6f73b3bfffffff000800
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf80fe0f80ff007cf1c07cfccfff000fff000000f00000fc0c620dac62e2a319c25319195ffffff000000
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_111 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_111 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)]]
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
  scr dom_111 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_111 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_111 roots_111 goal_111 7 := by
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

theorem low_111 : Lower dom_111 roots_111 goal_111 7 := S_111.noCircuit

namespace S_125
def pairsG : List (Nat × Nat) := [(21, 5), (44, 12), (29, 13), (45, 13), (21, 17), (21, 20), (29, 25), (29, 28), (60, 28), (92, 28), (44, 36), (45, 37), (53, 37), (44, 40), (45, 41), (53, 49), (53, 52), (60, 52), (60, 56), (61, 57), (85, 69), (92, 76), (108, 76), (93, 77), (109, 77), (85, 81), (85, 84), (92, 84), (92, 88), (93, 89), (108, 100), (109, 101), (117, 101), (108, 104), (109, 105), (117, 113), (117, 116), (124, 116), (124, 120), (125, 121)]
def r1sG : List Nat := [21, 44, 29, 45, 21, 21, 29, 29, 60, 92, 44, 45, 53, 44, 45, 53, 53, 60, 60, 61, 85, 92, 108, 93, 109, 85, 85, 92, 92, 93, 108, 109, 117, 108, 109, 117, 117, 124, 124, 125]
def r2sG : List Nat := [5, 12, 13, 13, 17, 20, 25, 28, 28, 28, 36, 37, 37, 40, 41, 49, 52, 52, 56, 57, 69, 76, 76, 77, 77, 81, 84, 84, 88, 89, 100, 101, 101, 104, 105, 113, 116, 116, 120, 121]
def mpG : Nat := 0xffffffffff
def pool6G : List Nat := [137977921864965]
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
  | 0, 0 => 0xffc14ffd0af93ebf93f5e6f9ee6fceffffffffff9da799d8fdfffff00200
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffc00ffc00f83e0f83f0c631ec63ce31cdf31faf8da398d85dfffff00000
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 40 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 40 (i % 8)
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

def symsG : List (List (Nat × Nat)) := [[(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0xaaaaaaaa00000000aaaaaaaa00000000aaaaaaaa00000000aaaaaaaa, 31)]]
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
def pairsG : List (Nat × Nat) := [(44, 12), (46, 14), (78, 14), (90, 26), (60, 28), (92, 28), (62, 30), (94, 30), (44, 36), (46, 38), (44, 40), (46, 42), (60, 52), (62, 54), (60, 56), (62, 58), (122, 58), (78, 70), (78, 74), (90, 74), (78, 76), (92, 76), (108, 76), (90, 82), (92, 84), (94, 86), (90, 88), (92, 88), (108, 100), (110, 102), (108, 104), (110, 106), (122, 106), (122, 114), (124, 116), (126, 118), (122, 120), (124, 120)]
def r1sG : List Nat := [44, 46, 78, 90, 60, 92, 62, 94, 44, 46, 44, 46, 60, 62, 60, 62, 122, 78, 78, 90, 78, 92, 108, 90, 92, 94, 90, 92, 108, 110, 108, 110, 122, 122, 124, 126, 122, 124]
def r2sG : List Nat := [12, 14, 14, 26, 28, 28, 30, 30, 36, 38, 40, 42, 52, 54, 56, 58, 58, 70, 74, 74, 76, 76, 76, 82, 84, 86, 88, 88, 100, 102, 104, 106, 106, 114, 116, 118, 120, 120]
def mpG : Nat := 0x3fffffffff
def pool6G : List Nat := [139081745697804]
def xsM : List Nat := roots_126.map (· &&& dom_126)
def goalM : Nat := goal_126 &&& dom_126
def NN : Nat → Nat
  | 4 => 2
  | 5 => 30
  | 6 => 84
  | 7 => 26
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x4ec93521128d1a11
  | 5, 0 => 0xd3661617d20bdecabbcd9541b57704fdb3084a2ba3c71a879f5ebde58c61d06a6f8d81b1678aff776767a35a65a4bd14638c5654591c650156539cc54caf8ab34bfffa9b4550eb7f3c0f1302349d4c92349333a4281ae78627e457d3142b7c821222340b0f38e6420998c522093034d4084994e905537a74
  | 6, 0 => 0xae1a4a67adb1ba19ac59e2bfa6bbd217a482736fa44baa91a1ca295ca1ad70199a883a5c9222c2718eac80a88cdd94c189e759d3899b31f88991190a8870eb76817553a17e25c1557829dace6be170976b28494c6436cba860b214fe5f2f28d55a52e0c759c88df7556cd20e51dd7faf4b8d86624b190a2047d0e34d427ffe9d4074a3713b9c9efb3a4f20d7392b951837c11af0371963db3644a6333485c5a03376c0a4325ac67e30208eef2f2285752c8154962a34e8272863fb7d27fab0982709c43025e0acf820b6c2f51f376cbd1d3b26851c041e2e1640bcab140f06f611d0d48810878fbf0be9289f0a772ffe0794ed70045555b7025151a7007cf6eb
  | 6, 1 => 0xfdfd1678f696dadaf0da0ac0e982194de399ed5fe0552411dae7ab24d7e219fbd5a7e26cd04fe9a4cf097fc5ce268448cc6609efc48b6717bc6588c0bba866b2b9965a73b08fb199b05481f6affe837b
  | 7, 0 => 0xffa47019fb022fcef1c05751ef861fc2d37497c9c9dcc0d1c4b9451abe7047f69f0900428ed503767d931250743552236b3ea21163fab46e5f448597557adc514d54fdfa4900c2cb44996c48407e18382faee1db2cdfff6127880699183a16db17d70c30112cbf77
  | 8, 0 => 0x14e06d24
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x8888888888888888888888888888888815541554155415541554155415541556aaaaaaaaaaaaaaa800000000000000055000000550000000000000000000000aaaaaaaa00000000aaaaaaaa0000000140014001400140014001400140014002aaa80002aaa8000000000000000000044004400440044000000000000000000
  | 0, 1 => 0xaaaa0000aaaa0000aaaa0000aaaa0001540154015401540000000000000000022002200220022002200220022002200000055550000555500005555000055552222222222222222aaaaaaaaaaaaaaab54015401540154015401540154015402828282828282828282828282828282855000000550000005500000055000000
  | 0, 2 => 0xaaa0aaa0aaa0aaa000000000000000015151111151511110000000000000000002a802a802a802a802a802a802a802a80000000000000005555555555555555aaaaaaaa88888888aaaaaaaa0000000014141414141414141414141414141416222222222222222000000000000000000555555005555550055555500555555
  | 0, 3 => 0xa0a0a000a0a0a000a0a0a000a0a0a00141414141414141414001400140014002a002a002a002a002a002a002a002a0040404040404040404040404040404040aa00aa00aa00aa00a000a000a000a001414141414141414000000000000000008888888888888888888888888888888d5550000555500004444000044440000
  | 0, 4 => 0x8888888888888888888800008888000045544554455445544554455445544556aaa80002aaa8000282800002828000055555500555555000000000000000000aaa00000aaa00000aaa00000aaa0000001540154015401555555555555555556222000022220000222200002222000055554444555544440000000000000000
  | 0, 5 => 0xaaaaaaaa00aa00aaaaaaaaaa00aa00ab515151515151515000000000000000022222222222222222aaaaaaaaaaaaaaad5555555050505055555555505050505aa880000aa880000aa880000aa88000155555555555555555554000155540002aa82aa82aa82aa82aa82aa82aa82aa855550055555500555555005555550055
  | 0, 6 => 0xaaaaa0a0aaaaa0a0aaaaa0a0aaaaa0a141400001414000014140000141400002a8028002a8028002a8028002a80280055554444555544445555444455554444aa88aa88aa88aa88aa88aa88aa88aa8844444444444444440000000000000002aaaaaaaaaaaaaaaaa802a802a802a8044444040444440404444404044444040
  | 0, 7 => 0xaaaaaaaaaaaaaaaaa0a0a0a0a0a0a0a15555555555540001555555540000000282aa82aa82aa82aa82aa82aa82aa82a800055000000550000005500000055008888888888888888880088008800880155555555555555540154015401540154280028002800280028002800280028054544444545444445454444454544444
  | 0, 8 => 0x2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a00000000000000005500550055005500
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x608200406080804
  | 5, 0, 0 => 0x62849822a0c7820e5d418f1424b28312540915062810122a50188041d41820e1422831e087115262848702a0c512024541820e402a83041c7045063c10d1ca0c10d1815458314240a83101c3055
  | 5, 0, 1 => 0x1a3041c2aa2063c107506284a140a4c509024541883e1c2a8314242005063c3861ca0c79e0e39418804342a8314240805060868502a0c79d3815418f361cd2831e08c8e5
  | 6, 0, 0 => 0x440c78a121d8a031e28107606a85090e05818f5208385606a04872a15818f14253856063c1070a39818a1024c856063c5094c15818a1294385606284990a05818a101c9056280c78a1265818f14243a4606283920a05800310083855
  | 6, 0, 1 => 0x5e3c4872a158188121ca85606284870269818f14243ae65a0c78a121581a81424385606204820e15960f1424385606243950a05818a1008385606284090e398a031e24395606ac5090e15818a041c2816068c5090e15818a121c08e6
  | 6, 0, 2 => 0x280c5090e05818f14e0485606dc5360e159694063c5096263c5090e15818a121c7046063da890e158003142409155e3c5090e1581b414250856063d9891a15818f10083856160c78a1215818f14242b26063d8890e39818f14258056
  | 6, 0, 3 => 0x63c5093239818a12646056063c49b0e15818f14243ba6063c5072439818f147c3856063de872a15818f14243976000c7820e39418a121de056063c5097615818f121dd156063c50772158a031420487606284870a11818f14649056
  | 6, 0, 4 => 0x63c51e0e15818f1500487606284850245818f041ca856063c4872a39818f120838e6063c53f0e699f0a121c2816063c5020e39818a10246856062848d0a05818f14f43856063c4992a15818f14240916063c5023215818f0e48a856
  | 6, 0, 5 => 0x280c78a0e49818f141c3056063c5090e81960f141c9056
  | 7, 0, 0 => 0x63c5090e14d3831ea45090e15c18f14243851ce0d50f14243857063c5090e702b8006284090e158003142438502c00a031e284876063c541121c2b831e284871815c18f142438522e0c78a121ca857063c509041c2b831ecc5090e15c18f14fc4870ae0c78a121c6857
  | 7, 0, 1 => 0x18f14243920ae0018f121ca856000c78a041c2b00063c5090e3980031e284990ac0018f141c9056280c78a121c2b831e284874215c18f62284870ae0da0f14243857
  | 8, 0, 0 => 0x18f14243856
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 32
  | 5 => 39
  | 6 => 46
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
  | 0, 0 => 0x6e9a7eab39304890008fffffc02b3f0fa900a8ffc107fd4ecfb76fff7fc3ea402a1ba69f008c
  | 0, 1 => 0xfc3ea7c3e3fffff00ac6e9a7eab380f0560f07916583fdcffffffffffb3eddbffdff0fa9f0f8
  | 0, 2 => 0xfffffc02b3fafbf00ac000000000000000ff53ffdb7fff7d3048900086e9a7c02300f0560f07
  | 0, 3 => 0xb3eddbffdecfb76fff7fffffffffc8a216aac6fffffffffecfb7600a491658154c7f0fa9a0e8
  | 0, 4 => 0x6e9a7e8332459605531fc3ea7c3e3fffff00acfc3ea7c3e000000ff536c1a268323fafbf00ac
  | 0, 5 => 0xffc107fd4ffffff00ac6e9a7fff7fff4c9ff5bfc3ea7c3e3ffffff0fcfffffffffff0fa9f0f8
  | 0, 6 => 0xfffffffffec0b20f0f0fffffffffffafbffafefffffffffe459600020fffffffffdba69faace
  | 0, 7 => 0xfffffffffffffe9fffbb3eddbffdc0f0560f076e9a7eab3bfffff00ac4c12240023fafbffafe
  | 0, 8 => 0xfffffffffc00000ff53
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x2e8a3eab3bfff8fff08fffff8000300c000000ffc007fc000007000f7f83e0000001800c0000
  | 0, 1 => 0xf83e07c3e31cc7c000006003623381f07e0f07d175c7ffff1cc7dccff30cdc8cfdf00c01c0f8
  | 0, 2 => 0xf7fdf80000fa38e000038ce08cc0000001ffffffca3ffc033cc8dcc082e8a380000ff3fe3f07
  | 0, 3 => 0x300dc0c3dcc337200f70601f623fc8220222c6c731f003dcc33720000d175c154c7e0f81a0c8
  | 0, 4 => 0x2e8a3e8323e7ff27731f83e00c3c3fcffc0000f03c07c3e0e3383ffff280a068323faf8e0000
  | 0, 5 => 0xffce0ffc00fb3fe00002e8a3fffffffc8dff08e83a0783e3ffffff0f8f7fdffffffe3f83f3f8
  | 0, 6 => 0xf8ffcfcffcc030030f0c031c703fffaf8ffafeefbbffbbff45d700000ffffff33fca2283a2ce
  | 0, 7 => 0xfffff8cfdffff81ff0038cfc8cfdc1c07c0c072e8a3e233bffffe3300c730373020fa38fbafe
  | 0, 8 => 0x3ecffeeffc00001ccff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 38 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 38 (i % 8)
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
  | 4 => 1
  | 5 => 21
  | 6 => 37
  | 7 => 13
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xb37bc720
  | 5, 0 => 0xfd6f3b23dc1ab688d44013b0c216299cbdcef700bd4fd1b7b4372008a29d9457a0c1a50181f6c03073eb784169adc0c36363f7b25fc8ed9b420f73173fd53b883ca8d7c837af5d3136be70c9274f08ea23448e46
  | 6, 0 => 0xff3acc5bed920626eca4582cc0e5ddb8b861dd18b7010a90abe7c3929fe2d8ea970d587d93e0f4bd8ee77a268a933ef77af34eaa784273ac701c95556bc85a266a92fa635de9309554a75818526d20895220e80446bdd9fe3c94abfa365b98903352d37d31189bee2cc3c1981dc9c729194f8978150713f514e06d241487eeac124db71d11e526cf0b6f3cfd055a1b15017a20cc
  | 7, 0 => 0xcaad8994afb03a38a95904f99ea5623e9629d1cc8a8e202877c76deb5672e9503b20f4e137a8047f34e3af232ebb9d3514e06d24
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x1435090300
  | 5, 0 => 0x2408420001204210000802308000081a040002400220001084810000062408000461084000040d020000206810000d4240800048122400023084200010848100008c21080004811840002408420001206810000162408000680a040002108c200
  | 6, 0 => 0x4840000000000000008c1000000420800000340400000024200000090100000046080000034040000002420000005010000000508000002104000001202000000901000000080800000028400000004200000084100000048080000001840000001420000000000000000108000000000000001082000000901000000070800000018400000020200000000000
  | 6, 1 => 0x90100000000000000001840000000000000008c100
  | 7, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 7 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_94 roots_94 7 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 37 (i % 32))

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

def symsG : List (List (Nat × Nat)) := [[(0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_126 == dom_126) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_126 goalM u ys) : RunD dom_126 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_126 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
private theorem z5_16 : ∀ i, 16 ≤ i → i < 30 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 14 16 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 30 → Z 5 i = true := (range_split z5_0 z5_16)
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
private theorem z6_80 : ∀ i, 80 ≤ i → i < 84 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 4 80 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 84 → Z 6 i = true := (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split z6_48 (range_split z6_64 z6_80)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 26 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 10 16 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 26 → Z 7 i = true := (range_split z7_0 z7_16)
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
def pairsG : List (Nat × Nat) := [(3, 1), (3, 2), (7, 5), (21, 5), (7, 6), (11, 9), (11, 10), (44, 12), (15, 13), (29, 13), (45, 13), (15, 14), (46, 14), (78, 14), (19, 17), (21, 17), (19, 18), (21, 20), (23, 22), (27, 25), (29, 25), (27, 26), (90, 26), (29, 28), (60, 28), (92, 28), (31, 30), (62, 30), (94, 30), (35, 33), (35, 34), (44, 36), (39, 37), (45, 37), (53, 37), (39, 38), (46, 38), (44, 40), (43, 41), (45, 41), (43, 42), (46, 42), (51, 49), (53, 49), (51, 50), (53, 52), (60, 52), (55, 54), (62, 54), (60, 56), (59, 57), (61, 57), (59, 58), (62, 58), (122, 58), (67, 65), (67, 66), (71, 69), (85, 69), (71, 70), (78, 70), (75, 73), (75, 74), (78, 74), (90, 74), (78, 76), (92, 76), (108, 76), (79, 77), (93, 77), (109, 77), (83, 81), (85, 81), (83, 82), (90, 82), (85, 84), (92, 84), (87, 86), (94, 86), (90, 88), (92, 88), (91, 89), (93, 89), (99, 97), (99, 98), (108, 100), (103, 101), (109, 101), (117, 101), (103, 102), (110, 102), (108, 104), (107, 105), (109, 105), (107, 106), (110, 106), (122, 106), (115, 113), (117, 113), (115, 114), (122, 114), (117, 116), (124, 116), (119, 118), (126, 118), (122, 120), (124, 120), (123, 121), (125, 121)]
def r1sG : List Nat := [3, 3, 7, 21, 7, 11, 11, 44, 15, 29, 45, 15, 46, 78, 19, 21, 19, 21, 23, 27, 29, 27, 90, 29, 60, 92, 31, 62, 94, 35, 35, 44, 39, 45, 53, 39, 46, 44, 43, 45, 43, 46, 51, 53, 51, 53, 60, 55, 62, 60, 59, 61, 59, 62, 122, 67, 67, 71, 85, 71, 78, 75, 75, 78, 90, 78, 92, 108, 79, 93, 109, 83, 85, 83, 90, 85, 92, 87, 94, 90, 92, 91, 93, 99, 99, 108, 103, 109, 117, 103, 110, 108, 107, 109, 107, 110, 122, 115, 117, 115, 122, 117, 124, 119, 126, 122, 124, 123, 125]
def r2sG : List Nat := [1, 2, 5, 5, 6, 9, 10, 12, 13, 13, 13, 14, 14, 14, 17, 17, 18, 20, 22, 25, 25, 26, 26, 28, 28, 28, 30, 30, 30, 33, 34, 36, 37, 37, 37, 38, 38, 40, 41, 41, 42, 42, 49, 49, 50, 52, 52, 54, 54, 56, 57, 57, 58, 58, 58, 65, 66, 69, 69, 70, 70, 73, 74, 74, 74, 76, 76, 76, 77, 77, 77, 81, 81, 82, 82, 84, 84, 86, 86, 88, 88, 89, 89, 97, 98, 100, 101, 101, 101, 102, 102, 104, 105, 105, 106, 106, 106, 113, 113, 114, 114, 116, 116, 118, 118, 120, 120, 121, 121]
def mpG : Nat := 0x1fffffffffffffffffffffffffff
def pool6G : List Nat := [131354981368065]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 4 => 1
  | 5 => 7
  | 6 => 100
  | 7 => 642
  | 8 => 502
  | 9 => 39
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x52056e5c
  | 5, 0 => 0xe36f0047aa991ea38b5afc388357a2305d3ec1b023be82ef1688895d
  | 6, 0 => 0xac127db7a7f21b48a53dd529a16493cf9d922efa9c2076fd97f1749f97d710a5915a94a68cf978fa8cd57c008b1ea3358ae28bda8a3b499b88d130638756b368871bdfb18708e65c7a12a93f79c0850c789afcba75cb07747521280871fb1f466f6609b36a59596e68bd08b86155dc4c60f2a9fe601bba915d1410cb591270ca574b640656f9392f56654e8f546cde8440628ae53f1db52a3ac814093a7f170237e1ea7f3701c3713430f4293353a2202fb6c9ef2f8bebe72e833b692cb84c4c26a236bb201590c91da24de91b46a79a19cfee6c194644c416acae38133958aa1092e29d0ed3e1a90b724a180764a5c406f5103e0464e65703eb20ac02a7ea0b
  | 6, 1 => 0xf5f30112f59428f1f332014bef65fa5fea9d7a4fe85a39c3e8419df0e704dad0e386ed94e128de76deaac96bdd418858d6512517d5e332c5d51b3af9d26ab654d12d4ba0cec49cddc6d2baefc549d3c7c4009e3ec35cd409c11692f1bf557c39be337917bb5b749cbaafad36b9f81189b96108cfb7ede1d0b5c54178b52814dab2519643b1c02771afcd0562adf4fb33
  | 7, 0 => 0x152fb4ee14e9bf22146ac20b145a5e4112ea5e5612d9264012c994d312378f8012373fbc122f385d1212276e11b81b0610ffcc9c1063ffc60f370a1d0eff823a0eee0ab80e8b55b00e6fa2b50e150fb00dba4b770d3c89580cd661dd0c7135af0bfe21200be2231d0b7efc6a0b6c7e5f0b09dca10a4850980a35e04f0a21bcd4097f32020975d7d2096960610932ec630891d3ec0863fbfc07fc5a4d07c91ea00752c67506e6829306702c4b064302cb05ca3d7b05b16ddb04f14f0b04c274a2048d32430484cc9b04107b1403d14905037f1b6a031902ed0307533202d6b5970203915201f097fd01eaee5601db182601c0a2e70127e61400ef0bbb00e34541
  | 7, 1 => 0x309b925230773b9f2ffe65202fa440a72f45eb3b2f3605002f0fa6db2ed47f692eaadba52ea2529b2e50538c2de2370e2d9f5eaf2d4714432d3947e42cfc51a92cc663a72c5a46332bbf38c12b30777a2aaf75172a95d53728f9a48f28e73446274327e325de164a258e4f99249ed59223f4142323daaaca2383cc202364eae12277646122646c6f21fdaa3a213f1103207c9ad7206a9523202586ca2022f7f5201b7f3d2014f6c61fdd55ed1fa05fb21f87ffb41f4567e91f3b29621e853d0e1e2997161cd4044e1cbc460c1ae8699019dea58d19a372361931313f19230430190ee44f19011df918de9e0717f3691517f2add517b0897015ff762c15ea385a
  | 7, 2 => 0x4c68bc324ac9823c4a172c4a49230de648e19c7d48a0f85a48471d1647690df246163cbf45f2502c4537fad145216766448f6a41440b69fa43c390384367ef9142e5da05428bfec141e127b1415977994131d7c84128b8583fe037683fdd73f33fdd1e233e95c4403e4485aa3e43a00d3d6d90453d28969b3d1f406c3cabcc2d3c26095c3c1464d73bfe44923b8824803b0067963afb50a63a7458cc3a4e22753a22559e3949673a39440398391b2ab8386169bc382a0789380b670e38087fa7367e3a47365596863643263d3632c9c43591d75e34fd8f94349f19da3465f9fa33a194f23388e543331534613299c548328181fc31a5197a30e893b330c18748
  | 7, 3 => 0x63d279b5636ee41b6341eb64632d2c4362f9466b629bae856289c89c6284f4e4624058c761f3953a61b8fef361a7c244617bcd026145a5535f57bf115dfc1d035de2752f5dd1ec855d92dd205d81b6995d3e28165d0ea0995cc9d68f5c8038c55c3876e55c1c1bfd5bc1c96e5bc0aead5b0245275a90a5b859cd4f8b59b96e7759485807593f69f9592f713857f32f0756fee7b256c51a7055e5f96d55a30f0d543c072f5428944e53fe502253e2c52953be1ef9533f520a52b0354c51eb5c38518535365151dc1a5143c95d50ceb4155059db6950145d9c4fe7f0b84fdeef984f95f2914e84aa4f4deb8f024deac8fa4d9f7b7d4cbf4ce24cbe08404cafc42b
  | 7, 4 => 0x7d58310d7d1622a37cf9b6de7c5fa1537c3d279b7b72af877b4e07a07b35fcb57a26390b79ab2fdb79a807f87911f3f078706883785df83a77a84a1477919002773e988976b9ebd7763c333675d861e6753053d47480cfe87473effc746f70fc73fad5ba73f4cb4673a42ebe7318b35072d43bb3721c273a71f9328571f0a60171d767d8715ed8267144c58c70dab2b3708c04e07086a13e707bda92705a60a26f5419e16f1723a66eedb2f56eb8d1a76e11022a6de910696ca771dd6c8a5b1b6c3955c36bf6889f6ba3b9d16b9178b06acb82e969cb97e769c458036983ba1368b4945967d461dd679e922066ec538866cc67206524d4b464e4a61b64b8a975
  | 7, 5 => 0x93646bf09347b7de92fd555e9202c2b591e241a591945fd99125cd829113a2ba90f1ec09909f7c4c8f37f5358e923ad28e4c0b0f8e112fb38e00db288deb1aab8d8912f08cf3e6278ce454398bc0f1b58b6504ff8b58c5d48b4ec28a8b02c9b089e494cc89bb934a89a4f14a8973e9a4893753b2886efdda87ef607b875cc5a7875bae16862eae2a853c03a684b54a5f83e9d2f583d8973a83b3d10983b0a2918395fa1283289b2483134f6282483f6781f845f081f4bdf981dcc1df81cb20df8159c9f0813648db80a4e931805f57a7802d20f97f4c97f87f496bc37f480f877f2dd79a7e7d88217e738c597e19168f7e0913087d96e0037d8f9bac7d65569f
  | 7, 6 => 0xb11cd10cb0a26912b07990e8aff5c543afb30629afa095e0af489187af209550af153b88ae996afaae536968ae3b53c1ad89a750acdd54c4ac9d4b7eac5bd2c7ac564c50ac2c6002abd3d6c8ab392a54aa5c049caa1d5a1ca999d69aa8e14650a8984b13a8564541a852ecffa6d3d539a696b787a67cd53ba659c14ca579b2b4a55cbd61a5576b93a5131d6fa454e127a3af0e4da27ab3e9a27a91eba1c4a359a18c6aafa07086379f2dd7079f0bcb349ebe1e089e5a14da9dede79d9dbfc3e49ca0039b9c93e72c9982f66d98ee363e98b4b7cb97d0d84a97bde10a962e593b95a3c70c9575994b95738f3a94b7a00d94062e3593eb18af938f29a2936476a7
  | 7, 7 => 0xcab28e00c945605bc8b480b9c885b588c83e3575c805a124c7699c7ac72e71cbc6f4f36dc671ebdfc56630fac560cd58c53766f3c3f793dcc3c5bf56c25a6ca3c1ef4465c19b1954c16769f5c0ed6af0c0c99b53c0584cebc04b40b8c047c27ec038cd43c0219fb6bffec577bfba1f23bfafb9a4bf3e9b05bd5d6366bc5c52a1bb5f80babb4a3c86badeb305ba64c095ba3f7f97ba23614bba190668b9ff00ceb9b7c4beb950e592b936abfeb8994b17b84bc6d0b81b10efb7a3eb08b7a1f54db78e6097b74b25d1b6fad843b6925245b5b23738b5a4d64fb55bb435b458c049b3b55aebb37608adb2b322e4b285ef2ab2789a5bb1ec65ecb1e8ccb3b1c24a7f
  | 7, 8 => 0xe5792bd1e53b8396e412214fe3fe676ce36cade1e329c42fe27d6bb2e22a8003e1843e2ce168fa23e0277a65dffab773dfc9c29bdeaeb929de6b731addbde593dda7b50cdd6ea5dadc9f5b07dbef145fdb6cb036db57c61adb4c28afdb15adefdae355f5dacf89c8d9ec8cf9d9c529f5d9b02a17d8c02ba6d802c73ed6d2720ad633f60ad5f1802ad538babdd4e71ac7d40d082cd30cbe06d23315a7d22174a7d12a6335d0ad0ccfd090a10ad06dac55d05aa1f7d02833bad01bad25cfa3e4edcf407144cf007eb0cecd8243cd88a925cd7fd6fccd679067ccfe52cecc9c318dcc6544b9cc64e4e9cbd66547cbae7dbdcba5919acb48cbdbcb214f4fcad582b5
  | 7, 9 => 0xfe0bbef5fdfcc605fc7af243fc6db308fc6ae0b8fc699d43fbd296bbfbaa49f4fb70e3a1fb44f4a7fb3a3182fb33ed66fb0dc49efaa06856fa7ade33fa6b5027fa0eb0fff905cab7f8cf0298f8aa079bf88a6de2f7cd0935f771dbe4f75b0221f72e953df729319bf4cad83af494a606f481db33f417d57ff3991c26f2ec0243f2c02665f264f621f16e1346f13b674df09c7637f08e6990f008d9a9ef65fa5fef1f004cee9f484bee8dc377ee5d2287ee0badebedb1d2a7ed4b5bdbeca7257eec951fcaebc76511ebba789aeb50b2f4eb10593eeaf3ab7deab89a10eaae9416ea9f905bea4dbb54ea2c7e8ae9d2a346e9cd3fa4e7bf7392e74bdd42e5d3c32d
  | 7, 10 => 0xff0e5f39fe55af46
  | 8, 0 => 0x26ce1b85263c19f42617efd525050bbd24582c8423c8f7f122a83ace22646c6f224177ba211ed87820d44a15209f67771f233dd11dedaf2f1d6846c41d62658a1d29cf891cf51ab41cefb7121cd5a4781b5837d81b23c1681a69146e19a1e1161959fc7a194af0fa19056fde1804c8c517beeb92177b98cd173498bd15ecdf7b155c76d31526407d14e4c63813e03d4013741cbf1203cd3d12034bf411a74fbc118dea88113e8acd10cf47f7100673930e76db430c5d09e50c041ed40bfe0a830bec28f30a1fa6d609de22d109c00ece0977b66d0933bcb008e88cc907db97c8072f7f9a0693241305dedabf04cc466d0449746d02c61e3b011ae94c00274461
  | 8, 1 => 0x454ab35b44e8ce4a44a1f91243cc3180439c325a4210a9cf41a4c5f7416b83fa4129e34b40fbaa5140bb7374404bf1993f6bf1183f20088e3ecda47d3ea9d6383e95daab3e70b6583d5b38783c82caf53c1a0eb13ba10b093a5d6d8d3a2319be39dce9fb3991ba1438b59803379bce513758d8c136703f8936650291360b263135d682b2357573b834fd8f943415ef493396ca933380ffa7326090e2320ae77e316461b03157935130ef0df92f91b0f82ed9eb762ecb0af82e8161812e615bc42e5ad0f42e47492a2dc2dfc42d85324f2d5bffcb2c07c3d52b1fd4852b1385c82a23fcd82a134ad92946da2728e43b1e28d33cda28a63d6f27c5066527b71d74
  | 8, 2 => 0x623d59bb61c4ca0961aab76f60de9ed760c1d61d602335375fe8db155f7d37875ee1b02f5ed814615e76f40d5e46c38d5e10b92b5df314645dd1ec855d220a4f5cf92bd15c1c1bfd5c09abb45b74ce775b104e755abc8ed05ab1743c5a659f515a3189ca59966aca58afec95586e33b057897d1856f6dacc56e4d51856c51a7055b56957555817c952ffcd5b52f4ce4052d9dbb352c7434052c2d7205288adbf5169f3c25091ad404fd860234f47666b4ef8d9b44e1ef0d14e0b92d54d0926484c976bcf4b4e8ead4b035ec64a3e124248fcfd00488128734824c6184747e7a84729fcca4719203d46e7186a467d24f3462e36a145ec0c414553225e455186bb
  | 8, 3 => 0x80f8674380761e007fdacc907eb1fcf27e66cd0b7e439ce07e29b6107e29734e7dbe67387be224367b6994847b560a617b4f81ea7b34b1e67a4a86af7a0189a8796de2c779413ee278c1e0ef789c2ad6781bbe8877b1e1af775fe21d76f5200b76ce82737610422375d9148e75ae762f757c98e975799391744b2fc673d6544573c806ee739aba4d72f0848b723112c2709007b36fe334a96ddf9bf86ddf391b6ce1db266ccba2d86c6fb5386bc50eb06aad1ab56a7dfc4669dfd86269c6793a69a020e9698745fb686b79bd67f4ec4c66a00faf66963696661c891c65a9e55465a3f96a6589e6d0657e3cb1650d0185640b0b2162fb6819626562396256236e
  | 8, 4 => 0x9f665d639e6b37349e5105519ddc40279d99e6009d5b548d9d4346a79c702a6a9c1f487c9af6d94b9ac5a49b9a6fb1559a24df759a1ae87b99f3538199e605dd988a940b9856c76d980b9786971b78fa96bfd52d95f617029415222e93ef512a93b4f316936e5d7d92e0a5cc92b76c1d925f47ca925af4c592251e7691b13f58913ca0a890cc628290bb5efa9016997d8dd20ff78cf9d90f8bf9ac1f8bd5dd3d8b17cefd8a59084f898adeb0890870db887fc3178836d17687d44ae6873abcfc86c9d4be86c9be12869920c38679d8ee863e8dca8639c55f85e7037d85618e7785096e7584a4eb0984554d61845112028379858d82912c538245fc6c81825f16
  | 8, 5 => 0xbe91cc00be7b3d42bdadf2e6bd29a123bceb6dddbc61b383bb73ec4ebaf6b536bac7e909ba7e2584ba6412eab94a71c2b91526ddb903213fb8cd6844b8a6039ab806f20db7f3667ab7730209b7304f88b6e81122b6b87180b5665fceb4fa3f4db458c049b3c7609fb359fd8cb34f9867b3491b5db2eae545b12b8a76b07988ffaf86cb7baf8218c1af22ab5cae54042aae13f666adeac070ac98ce43ac857047aba938e9aba72f48ab8d39dcab8343f3aaab0016a9dcb0daa9950cc8a82ec5e4a7a34756a787170ba776da72a741f7d4a69ea38aa5979a20a54897d8a5131d6fa4219285a2dc573ea23e0734a22ad984a1227608a0cdf1f5a01ea3699fdffdca
  | 8, 6 => 0xe5439b84e4ee52bee4b34988e49af9b4e48b24f7e3db6be9e39c45fae2699555e1b418c1e02ff8c6dffc3c88dff6d8e6dfdbee33df7e4a35df632782df333469deea97d0ded08536dd836026dd2676c2dcdb46dbdcae7700db9cc1d4db78bcafdb22e5a3db1011a3da3bba91d980a4dad92f797bd8bf007fd8a058a1d7eb251fd76b586dd7575791d744e4e4d7202886d5e9f6c8d5a17579d5785759d4e71ac7d3cc1155d303e22ad0512d86cfece1f4cf7e006acf23b8d0cecd8243ccaea0ebcb9ed109caea6e3dcaa8a944c8e4a6bbc88e04d1c6d9260ec66be3ffc4fea445c4c3a943c3c94e1ec332a38bc2bc3d74c25a6ca3c1c7c6d9c01f313fbffa6377
  | 8, 7 => 0xffcce61bff42f187ff1600c5fea82cddfe1aa226fdcbb131fdae81a5fcfd74c7fcb2d280fc967103fc481500fbd7cab9fbb7c077fba678c4fb8c9ad2fb615ed6fb1df33cfa3b72c5fa21c40afa15893bf9305a69f7705476f70383bcf65a6128f5fca222f5d284e5f50052a3f43ab31cf2d80fa1f2301733f1a19d78f19e7e90f1551f9cef8f5aa1ef56e089ef463ff4ee9ef714ed4cb68cecbf1979ec4689c7ec2c772deb9a0147eb6e52dfe991ac6fe98d012ee95cc9d1e8f8b3cbe8b01f58e8509b6ce7a23e5ee7919837e68b6b72e6666fb2e5b3348a
  | 9, 0 => 0xfbb07c3ff4ea3e47f1b3c92fdec9a6b6ddcd7784d54d50f2cd3d5fe9cd087d4bc56e85b2b777c4cfb398956eac905a35aa83b7faaa179779904481bd85e9baae803527297be7163e6ec382776992b6f74d8b8bdc4328eb013f2081f13e1a552c3d421e4436c21e23343d60ba31caa44b30be63352efa42272eaf12402a92cbe4227957f712859ef0120d0f3e11f2fca40ebf39420c51f0e90a79ceff
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaff00f000ff00f0000000000000000000ffff0000ffff0000ffff0000ffff0000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0ff00f00000000000ff00f00000000000f0f00000f0f00000f0f00000f0f00000ccccccccccccccccccccccccccccccccffaafaaaffaafaaaaaaaaaaaaaaaaaaa
  | 0, 1 => 0xff00ff00ff00ff00ff00ff00ff00ff00fffff0f0fffff0f00000000000000000ff00ff0000000000ff00ff0000000000ff00fc00ff00cc00f000f00000000000ff00f000ff00f000ff00f000ff00f000fcfcccccfcfcccccfcfcccccfcfcccccf0f0f0f000000000f0f0f0f000000000ffffffffffffffff0000000000000000
  | 0, 2 => 0xff00cc00ff00cc000000000000000000ff000000ff000000ff000000ff000000fff00000fff00000fff00000fff00000f0f0f000f0f0f000f0f0f000f0f0f000cc33cc33cc33cc33cc33cc33cc33cc33f000f000f000f000f000f000f000f000ff00ff00ff00ff000000000000000000ffffffff00000000ffffffff00000000
  | 0, 3 => 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0000ffff0000ffff0000ffff0000ffff00000000ffffffff00000000ffffffffffffffff00000000ff00ff0000000000333333333333333333333333333333330ff00ff00ff00ff00ff00ff00ff00ff0f0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c0ffffc0c0ffffc0c0ffffc0c0ffffc0c0
  | 0, 4 => 0xfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcff00ff000f000f00ff00ff000f000f00fc00fc00fc00fc000000000000000000ffffccccffffccccffffccccffffccccfcfcf0f0fcfcf0f0fcfcf0f0fcfcf0f0fffffcfcffffccccf0f0f0f000000000ffff0000ffff0000f0f00000f0f00000f0f0f0f0f0f0f0f00000000000000000
  | 0, 5 => 0xffff0000ffff0000000000000000000000ff0fff00ff0fff00ff0fff00ff0fff0000000000000000ffffffffffffffffff0fff0f0f0f0f0fff0fff0f0f0f0f0f00ff00ff00ff00ffffffffffffffffffffffff00ffffff000000000000000000ffffffff00000000f0f0f0f000000000ffff0000ffff00000000ffff0000ffff
  | 0, 6 => 0xcccc0000cccc0000cccc0000cccc0000cccc3333cccc3333cccc3333cccc3333fffff0f000000000fffff0f000000000fff00000fff00000f0f00000f0f00000f000f00000000000f000f00000000000fcf00000fcf00000fcf00000fcf00000f00ff00ff00ff00ff00ff00ff00ff00ff0f0f0f0f0f0f0f0f0f00000f0f00000
  | 0, 7 => 0xfff0fff000000000fff0fff000000000f0f00f0ff0f00f0ff0f00f0ff0f00f0fff00ff00ff00ff00f000f00000000000f0f0f00000000000f0f0f00000000000000fffff000fffff000fffff000ffffffc00fc0000000000fc00fc0000000000ffffff0000000000ffffff0000000000ff0fff0f00000000ff0fff0f00000000
  | 0, 8 => 0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c00f0f0fff0f0f0fff0f0f0fff0f0f0fffff00ff00ff00ff0000ff00ff00ff00ffcccccccccccccccc3333333333333333c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3fcfc0000fcfc0000fcfc0000fcfc0000ff00ff00ff00ff00ff00ff0000000000ffffffffcccccccc0000000000000000
  | 0, 9 => 0xff0000ffff0000ffff0000ffff0000fff0f0f0f0f0f0f0f0f0f0f0f000000000fffff0f0fffff0f0fffff0f0fffff0f0ffffffffffff00000000000000000000ff00ff00ff00ff00f000f000f000f000f0f0f0f0f0f0f0f00f0f0f0f0f0f0f0fffffffff00000000f000f00000000000fff0fff0fff0fff00000000000000000
  | 0, 10 => 0xffffffff0f0f0f0fffffffff0f0f0f0f00ff00ff00ff00ff00ff00ff00ff00ffffff00ffffff00ffffff00ffffff00ff00ff000000ff000000ff000000ff0000000000003333333300000000ffffffffffccffccffccffcc0000000000000000fffffffffffffffff0f0f0f0f0f0f0f00fff0fff0fff0fff0fff0fff0fff0fff
  | 0, 11 => 0xff00ff00ff00ff00ff000000ff000000fff0fff0fff0fff0fff0fff0fff0fff0fc00fc00fc00fc00fc00fc00fc00fc00ffffffff00f000f0ffffffff00f000f00000000000000000ff00ff00ff00ff00ffccffcc00000000ffccffcc00000000ffffffffffffffff00ff00ff00ff00ffffffffffffffffffff00ff00ff00ff00
  | 0, 12 => 0xffccffcc00000000ffccffccfcfcfcfcfcfcfcfc0000000000000000ffffffffffff0000ffffffff0000000000f000f000f000f000f000f000f000f0ffffffff00330033ffffffff00330033f0f0f0f0f0f0f000f0f0f0f0f0f0f000ffffffffffffffffcccccccccccccccccccccccccccccccc0000000000000000
  | 0, 13 => 0xf0fff0fff0fff0fff0fff0fff0fff0ff00000000f0f0f0f000000000f0f0f0f0ffffffffccccccccffffffff00000000ffffffff00ff00ffffffffff00000000f0f0f0f0c0c0c0c0f0f0f0f000000000ffffffffffffffff00f000f000f000f0fff0fff0fff0fff0f0f0f0f0f0f0f0f0ffffff00ffffff00ffffff00ffffff00
  | 0, 14 => 0xffccffccffccffccffccffccffccffcccc00cc00cc00cc00cc00cc00cc00cc00cfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcf0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0cf0f0f0f0f0f0f0f0f0f0f0f0f0f00000fc00f000fc00f000fc00f000fc00f000ff00ff0fff00ff0fff00ff0fff00ff0ffcfcfcfc00000000fcfcfcfc00000000
  | 0, 15 => 0xf0f0f0f0f0f0c0c0f0f0f0f0f0f0c0c0fcfcfcfcccccccccf0f0f0f0000000000000000000000000ffccffccffccffccffffccccffffcccc0000000000000000fcf0fcf0fcf0fcf0fcf0fcf0fcf0fcf0ff00ff00cc00cc00ff00ff00cc00cc00ffffffff00ff00ffffffffff00ff00ffff00ff0000000000f000f00000000000
  | 1, 0 => 0xffffc0c0ffffc0c00000000000000000f0f0f0f000f000f0f0f0f0f000f000f0000000000000000000ff00ff00ff00ffff00ff00f000f000ff00ff00f000f0000000000000000000fcfcfcfcfcfcfcfcffffffffffffffffffff0000ffff0000ffffffff0c0c0c0cffffffff0c0c0c0c00000000fcfcfcfc00000000fcfcfcfc
  | 1, 1 => 0xffffffffffffffff003300330033003300ff00f000ff00f000ff00f000ff00f0ffffffffff00ff00000000000000000003030303030303030303030303030303fcccfcccfcccfcccfcccfcccfcccfccc00000000ff00ff0000000000ff00ff00000000000000ffff00000000ffffffffff00ff00cc00cc00ff00ff0000000000
  | 1, 2 => 0xffffffff0f000f00ffffffff0f000f00ff00cc00ff00cc00ff00cc00ff00cc00ffffffffffffffff000f000f000f000f00003333000033330000333300003333ff0fff0fff0fff0fff0fff0fff0fff0fffffffffccccccccffffffffcccccccc0000fcfc0000fcfc0000fcfc0000fcfc00ff00ff00ff00ff0fff0fff0fff0fff
  | 1, 3 => 0xfffff000fffff000fffff000fffff00000000000000000003333333333333333ffffffff000f000fffffffff000f000f00fc00fc00fc00fc00fc00fc00fc00fcff00ff00fc00fc00ff00ff00fc00fc00fffff0f0ffff0000f0f0f0f000000000fcfcccccfcfccccc0000000000000000ff00ff00ff00f000ff00ff00ff00f000
  | 1, 4 => 0xf0f0f000f0f0f000f0f0f000f0f0f0000000000fff0fff000000000fff0fff0f0f0f0f0f0f0f0f0f0f0f000f0f0f000ff00ff00ff000000ff00ff00ff000000ff00ff00ff000000ff00ff0000000000ffffffff03030303ffffffff03030303fffffffffffffffff000f000f000f000ffff0000ffff0000ffffccccffffcccc
  | 1, 5 => 0xff00f000ff00f000f000f000f000f000ffff0303ffff0303ffff0303ffff0303ff00ff00ff00ff00fc00fc00fc00fc000000fff00000fff00000fff00000fff0ffffffffffffffff0000000000ff00ff0000000000000000ffffccccffffcccc00ff00ff00ff00ff00ff00ffffffffff00000f0f00000f0f00000f0f00000f0f
  | 1, 6 => 0xffff0000ffff0000ffff0f0fffff0f0fffffffff0fff0fffffffffff0fff0ffff0f0f0fff0f0f0fff0f0f0fff0f0f0ffccffccffccffccffccffccffccffccff00cc00cc00cc00cc00cc00cc00cc00ccffffffffffffffff000000ff000000ffffffffff0f0f0000ffffffff0f0f0000ffffffff000000ffffffffff000000ff
  | 1, 7 => 0xffffffff00000000ff00ff00f0f0f0f0f0f00000f0f0f0f000000000fff0ff00fff0ff00fff0ff00fff0ff0000ff00ff00ff00ff0000000000000000f0fff0ff00ff00fff0fff0ff00ff00ffff00fc00ff00fc00ff00fc00ff00fc00f0f0f0c0f0f0f0c0f0f0f0c0f0f0f0c0f0f0f0f0f0f0f0f0f000f000f000f000
  | 1, 8 => 0xffff000fffff000fffff000fffff000fffffff00ffff0000ff00ff0000000000ffff0f0fffff0f0fffff0f0fffff0f0f0f0f00000f0f00000f0f00000f0f000000000000ffffffff00000000f0f0f0f0f0fff0ff00000000f0fff0ff0000000000330033003300330033003300330033ff00ff00ff00ff00ff00ff00cc00cc00
  | 1, 9 => 0xffffffffffffffffffffffff00000000ffffffff00000000ffffffff00ff00ffff00ff00ff00ff00ff00f000ff00f0000303333303033333030333330303333300000000ffffff0000000000ffffff000000000000000000fff0fff0fff0fff0000000ff000000ff000000ff000000ff0000ffff0000ffff0000f0f00000f0f0
  | 1, 10 => 0xff00ff00ff00ff00ff00ff00ffffffffffffffff00cc00ccffffffff00cc00ccffffffffffffffff00cc00cc00cc00ccffffffff0f0f0f0fffffffff00000000ffffffffffffffff00ff000000ff000000000000f000f00000000000f000f000fc00fc00fc00fc00f000f000f000f000ff00ff00ff00ff00cc00cc00cc00cc00
  | 1, 11 => 0xf0f0f0f0f0f0f0fffffffff00000000ffffffff0f0f0f0f0f000f000f000f000f000f000f000f00ffffffff00000f0fffffffff00000f0fff00ff00ff00ff00ff0fff0fff0fff0fffffffffffffffff00000f0f00000f0fffccffccccccccccff00ff0000000000000f000f000f000f000f000f000f000f
  | 1, 12 => 0xffff0000ffffababababababababababababababababf0fcf0fcf0fcf0fcf0fcf0fcf0fcf0fcff00ff00ff00cc00ff00ff00ff00cc000000000000000000ffffff00ffffff00ff00ff00ff00ff00ff00ff00ff000000ffffffff00ff0000ffffffff00ff0000ffff00ccffff00ccffff00ccffff00cc
  | 1, 13 => 0x3ff03ff03ff03ff03ff03ff03ff03ffffffff00ffffff00ffff0000ffff0000ff00ff00ff00ff00ff00ff00f000f000ffffffffffffffff0303030303030303ff0fff0fff0fff0f00000000000000000000000000000000ffffffffff00ff00fff0f0f0fff0f0f0fff0f0f0fff0f0f000ff00ff00ff00ff00ff00ff00000000
  | 1, 14 => 0xfffff0f000000000fffff0f0ffffffffffffffff0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f000000000000000000003f3f00003f3f00003f3f00003f3f0000000000000000fffff0f0fffff0f0ff03ff03ff03ff03ff03ff03ff03ff03ffffffffffffffff0000333300003333ffccffccffccffcccccccccccccccccc
  | 1, 15 => 0xf0f0f0f000000000f0f0f0fffffffccffffffccffffffccffffffccfcfcfcfcfcfcfcfcf0f0f0f0f0f0f0f0fffcfffcfffcfffcfffcfffcfffcfffc00ff00ff00ff00ff00f000f000f000f0fff0fff000000000f0f0f0f000000000aaaabbbbaaaabbbbaaaabbbbaaaabbbbffffffffffff0000ffffffffffff0000
  | 2, 0 => 0xf0f0f0f0f0f0f0f00000000000000000ffff0000ffff0000ffccccccffccccccffccccccffcccccc00000000333333330000000033333333ffffccccffffccccccccccccccccccccffffffffffffffffc0c0c0c0c0c0c0c0ffffffffff000000ffffffffff000000f0f0f0f0c0c0c0c0f0f0f0f0c0c0c0c0
  | 2, 1 => 0xffffffffff00ff00ffffffffff00ff00fffffffff0f0f0f0fffffffff0f0f0f0000000000000000000000000fffffffffffffffffff0fff0fffffffffff0fff033330000333300003333000033330000fff0fff0fff0fff0ff00ff00ff00ff00f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0f0f0f0f0f0f0f0c0c0c0c0c0c0c0c0
  | 2, 2 => 0xffffffffffffffffff000000ff000000fffffffffffffffffffffffff0f0f0f0ffffffffffffffffffffffffff00ff000000f0f00000f0f00000f0f00000f0f0ffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0000000000000ffff000000000000ffffffffccccffffccccffff0000ffff0000ffffffffffccffccffffffffffccffcc
  | 2, 3 => 0xccccccccccccccccffffffffffffffffcccc0000cccc0000f0f0f0f0f0f00000f0f0f0f0f0f00000ffffffffff00ff00ffffffff00000000fffffcfcfffffcfcfffffcfcfffffcfc0000ff000000ff000000ff000000ff00ffffffffffffccccffffffffffffccccffffff00ffffff00ff00ff00ff00ff00
  | 2, 4 => 0xfffffffff000f000fffffffff000f0000000000000ff00ff0000000000ff00ffffffffffcc00cc00ffffffffcc00cc00ffffffffffffffffffffccccffffccccffccffccffccffccff00ff00ff00ff000000cccc0000cccc0000cccc0000ccccfffffffffffffffffcfcfcfcfcfcfcfcfffffffffffffffff0f00000f0f00000
  | 2, 5 => 0xfffffff0fffffff0fffffff0fffffff0ffccff00ffccff00ffccff00ffccff00f0f0f0f0f000f000f0f0f0f0f000f000fcfcfcfcfcfcfcfccccccccccccccccc0000ffff0000ffff0000000000000000fffffffff0f00000fffffffff0f00000ffffffffffffffffffccffccffccffccffffffffffffff00ffffffffffffff00
  | 2, 6 => 0xfffffffffffffffffff0fff0fff0fff033333333333333330000000000000000ffffffffffffffffffffffffffff0000ffffcc00ffffcc00ffffcc00ffffcc00fffffffffffffffffffff0f0fffff0f030303030303030303030303030303030ffffffffffffffffcc00cc00cc00cc0033003300330033003300330033003300
  | 2, 7 => 0xfffff0f0fffff0f0ffff0000ffff0000ffffffffffffffffffffff00ffffff00fffffffff0f0f0f0ffffffff00000000fffffffffffff0f0fffffffffffff0f0ffffffffc0c0c0c0ffffffffc0c0c0c0fffff0f0fffff0f0f0f0f0f0f0f0f0f0ffffffffcccc0000ffffffffcccc0000fffffffffcfcfcfcfffffffffcfcfcfc
  | 2, 8 => 0xffffffffffffffffffffffffcccccccc
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x180802004
  | 5, 0, 0 => 0x4016020080141e0a0481c1ca05068100200502810180103a82c140903821406020081c0ca050181002005
  | 6, 0, 0 => 0xa83424010382180a0f0208802076078244201038818200b010040e116068040e1f0f04582a120081c3a0860287008070d845820050081c340860802c3201038218300d020040e1160283408010385d82c090a0040e0860a83408010384580a0d0a0040e1160801408130382182005050480e116
  | 6, 0, 1 => 0x805424010384581e09180040e2f60800802071702185a100b05002076028b002070f84585605068100e1b60805828070d821820160a0040e2a6078a44201038818200f020040e2860c03c4e090382180a260081c3e116028340801038958480f118240e0860803c14040383981609010040e086
  | 6, 0, 2 => 0x28e002070f8458480d020dc0e1160782404010383985a1005808020760803c08360382181603010040e0860e01002070f04586a0b010040e0860287002070f84581a041a0040e1160a82424010382182a12198040e086080c82401038218200b0101c360860283408010381982005188040e086
  | 6, 0, 3 => 0x20cc02070f0458200505810020060690808010384580a41020040e40615834080103879820150901c36086028b008010384585605068040e1f61f8542401038218200f1f0040e08608014083d0081d82c141e0040e08602898080103845820120081c76086028e8080103895872160a0040e086
  | 6, 0, 4 => 0x805424010392180a0d1391c0e116068100e1b0f04586a0f010040e0e60681042010384580a0d0386c3e116080d0240103845820160081c8c0860801408010391582c140081c3a086168402a120081d8200b010040e0660283414040384582005078100e446080d0240103821820050790c0e086
  | 6, 0, 5 => 0x682c04010382189a0d010040e1160280c0801038198204f020040e0860810408210081d8200b050100e086028e0080103845816020081c3a0860803c9c210081d89a0f050240e0860290408010393182021258040e206080141e01039298200b010040e0e60281092010384581a160a0040e086
  | 6, 0, 6 => 0x805828010384582042090040e11608054020728021856050681002076
  | 7, 0, 0 => 0x80141e5b0081c3ee052d03c08070d821c20050201c36592b38b40a0f020a4020770801408120386c22e100c01002072b021c2005078100e1b1538400a580081c3e117028e01e010387c10e2407834083703821cae05020040e56043814084b0081c3a0870815408010395010e0507810020729821c200f020040e1e2938400a0f2881c36207
  | 7, 0, 1 => 0x318141e040081c10e100283cc40103821c0a0d020046e0708b8400a0f0081c3e5970816008010387822e052d01002072b021c0a0f06810c2073038141a5f020040e0870803c42010387c10e100281002072b0a9c20052f0480e1b0438400a5d0081c3e0870283c4c040081c10e5c0283c080103821cae0f0081c3e1e0438400a510081cac207
  | 7, 0, 2 => 0x803c0801039643ce0507810d60103821c5a100283c280103b84002070f9583c08708014080103958d4e05069a4080103845cd0390b01002070438141e040081cce0870817408010387810e050681002070f845c20052e81002073339940a0f0081c3e0871c8141e040081c22e100796c080103879c200f0386c3e1e0438400a040081cc8117
  | 7, 0, 3 => 0x1a8141e040386c10e2d0801482040081dc2005378040e640438141e040081cdc117000141a040386c22c051603c080103821c1e42020040e1d0439b40a0f0081c3e0870803c4e470387810e2d028fc1e040081dc20050201c365608b8400a0f1391c0e667168402a0f020040ee000802c04010382180a0d0212c02070439b00a040081cac087
  | 7, 0, 4 => 0x16814b40f020040ee050212cf00103821c20053b9d80e1f0438400a040081c5c087029c008010395810e100283cea073a021c2005079cc02070438400a72020040e0871a81408010395810e103405802070f821c5a100c03c080103b8400a71020040e0873683c08010387810e2d2b8141e040081dc0a0f380100e1b0438401e041a0040e117
  | 7, 0, 5 => 0x81dc08760387810e790281002072b021c20053e83c080103b8141e330081c3e0870801408120081c90e051f83c080103921c1e0d2101002070438400a0f0081c3e7c708014f6120081c10e2d08014bc120081dc0a0f050100e1d0438141e040081c3a52708014f4040081c22e790281002072c959c20150781002072439e40a0f0201c36087
  | 7, 0, 6 => 0x28040e1f2b07410e050681002070d845c1e04108040e1d0438400a0f0201c364870297408010387410e810283c02070f821c0a0f2d81002070eb8141e070d87c3a0870296008010387422e100781002070f1f1c0a0f020040e800438400a0b0201c36087080141e7f0081c10e2d0803c02070f879c0a040481c36560438141e043f0040e087
  | 7, 0, 7 => 0x801508040081c22e100283d06040081dc20041092c02070438b40a0f3801002077080142a120081c10e104103c08070d8bdc2005020040e562438b46a0507810020770283402070f82022e0f0201c361e0e821c20052f04802072438141e04048040e6670283c0801039643ae790281002072b045c0a0f0682808070438141e0d020040e527
  | 7, 0, 8 => 0x1a81416040081c10e050796c1a040081dc0a0f0681c361f0438141e88020040e087080144e120081c22e1002810960103821c0a5806810020708b83408010387810117080601e040081d0ee050782402070f845c2082020040e5617b840480f020dc0e117020040e560f07410e05078110c0103821c0a0f1391c0e1d0438400a040081d0a117
  | 7, 0, 9 => 0x80141e010387d1ae100283c8e0746021c1e0d0201c361e043840480f020dc0e7c70801516043b01c10e0507834080103965c0a0f020040e8a08b8141603020040e0870283402070f95810e2d0283c08090386dc1e04048040e1e08b83c1a04108040e0870296038040081c22e2d3c8141e040081dc0a0d2e81002070438141e040081d12087
  | 7, 0, 10 => 0x283c52010387c10e2d0283c02070f875c200f020040e1e46b8e40a0f0a0040e087080141e040081d1ee053b810ec070e821c20050212c020708b8340801039583c08708108ba040081c10e0507810120103839c0a0f0689c8e070438b4200505810020773405808010387410e2d02810120103959c480506810020708b8400a040081d1c087
  | 7, 0, 11 => 0x402a120081c10c6806858080103821c0a0f02024c2073038ac200f020040e1e70801526010387c22e0f020a402070f021c5a0f020040e1e0eb8409a0f010040e0e70803c4e422381c10e9202904080103821c200f020040e910438141e141e0040e0870283c080103874f8e2407810123703821c2005020040e900438ac2005078040e1f7
  | 7, 0, 12 => 0x283c089a0081c10e0502024960103821c0a3f078040e1f0438401e42020040e117080141e0a0201d32e100a83c02070f821c5a050783402070fb8e40a0f0201c360871c8141e040081c54e053b834087603821c20054c0100207043a5c0a0f0081c3e087028352c040081c10e0507870080103845c20050781002074ab8401e041b81d28087
  | 7, 0, 13 => 0x2e01408010395810e9d0283c080103821c0a0f0201c366e043840300f0081c3e0871f83c08010387810e570283c02070f821c9a0f010040e1d0438b41e0d020040e1e70283408010387822e100281002074e021c2005208040e1f0438400a9b020040e0871c81408010395810e100785002070f021c20053484802070438141e0d020040e7c7
  | 7, 0, 14 => 0x80141e0a0201c22e1002974080103821c200534848020708b8400a5e0081ca0087029681e010387c10e05020040e5637021c20050081c3e592b395c1e040081c3c0870801424010387c22e100283cb6040081dc2005078100e9e3038400a0f0081c3e2a70283408012381c22e1002810020728045c204d07828080704384082040081c3c087
  | 7, 0, 15 => 0x510141e040081c10e10029040801038bdc9a0f0680802070438400a77021d80e5272d03c08010387810e1002811420103845c5a105003c080103b840080103964ac1e70790808090081c10e100204802070f045c209f07808020704395c0a0f0081c3e1170803c08010387854e100283c08070d999c200f288040e1e1038400a272e91c0e087
  | 7, 1, 0 => 0x827c2c040081c10e101202c080103821c0005068040e1f08b0140829258040e0870801402070f95822e8202834080103845c200f02084020708b8b47205078100207708014ba040081c22e2b0283c080103875c200507a9402070438400a0f0386c3e1170801548040081c22e100281002072b199c205e090040e1e0438141ea3020040e087
  | 7, 1, 1 => 0x28342c040081c22e000681002070f04580a5e06810020708b8401e160a0040e087168400a040386cace10020040e560f045c200f2104802070438400a0f0081d4e0870283c14040481c10e0507810120103949c20050789c8e0708b8141e700081c3e08702834a2040081c22e350283c02070f821c200f0201c361e08b8141e040081d4c087
  | 7, 1, 2 => 0x3c8141e010387c10e052c010120103845c20aa0283c080103b8400a040081cac0e7158141e0d020040ee150781002070e821c1e70020040e1e0438400a040081d52087080141e010391810e05079c0080103999c6a0f020040e1e0438401e020081d50087168141e040081cdce79028100e1b2b021c2005078100e1b0738141e140081c3a087
  | 7, 1, 3 => 0x801416010387c10e0507810120103965cf20f020040e1e0438601e040081c3a0870282402070f95810e1034058080103845c2024020dc0e5604383c0809108040e0870297408090081c10e100282c080103819c20055681002070438401e040081d580870283cb604048040ee05078240e1b0f821c20050212c02071038400a0f020040eab7
  | 7, 1, 4 => 0x8014086103958c0e05020040e592b075c0a04090040e1d08b8141e270491c0e0870283c08010387454e0507834280103821c0a0f0201c368a0438400a0f020040eb2708014ee043b01c22eb10283c02070f821d600507810020704383c08090386c3c0870283ca2010387440e10028115e0103821c20050782824070438415c0f020040e087
  | 7, 1, 5 => 0x78040e1f0f07410e100283ca24e0081dc0a04430040e560438400a042581c36087080141e010387c90e350283c080103839c2005022d00eb30438141e04198040e1170297824010387410e05020040e5645021c200b020040e1e0438400a51258040e2070202402072b07810e0507824600103821c2a0f0681002070438141a04010040e117
  | 7, 1, 6 => 0x283c1a040081c54e1002811700103845cd0160202402070438b4f205020040e5670283c1a510081c40e05078100e1b0e845c20160205002070438400a0f138640e087340141a040081c22e1807834080103821c200f020040e1e2438416e0f020040e087081341e190081c10eb60283c080103821c2082078040e1f17b8400a0f5a8040e087
  | 7, 1, 7 => 0x80157a120081c10e100282c080103839c0a0d020040e085e38b40a0f048040e1f70283d76040081c10e050787008070d821c0a5d1d01002070438b42024078106e077029781a120081c10e053b810127603821c0a040081cac1d08b8141a040081cb25670283408610081c22e1002ae8080103821c0a0d02048020708b8400a0f5c8040e087
  | 7, 1, 8 => 0x283c080103afc10e050681002072b045c2042020040e560438b40a0f020040e8a70283c1a040386c22e05078117c0103821c5a0f0202402070f38401e0b010040e0870803c84040386c10e0f020a4420103821c0a1c020040e5604383c1a010387c3c0870283c08090081cf8e102683c040103845c0a0d02004ec0708b8400a412881002077
  | 7, 1, 9 => 0x2683c12020081c10e0507810520103845c20050785002070438418a0f0081d88087029681e040081ca4e053b834080103845c2005078100e1b29381416040081c3a0870803c08210081c40e1002a4c080103845c0a0f020040ec304381584040081cac0870283c12190081c10e2d08014084b0081dc2005021d80ec10438400ac0020040e087
  | 7, 1, 10 => 0x803c080103b2010e1007944420103881c20050796c08070db8b40a0f0e010020772b81402070f95810e100296008070d845c20c70781002070438400a040081cb21171c8141e010387c10e050781002070e921c1e702101002070438141ec6020040e0870801414040395810e570283c0e1b0f821c2005020040e56293a5c0a0f020040e087
  | 7, 1, 11 => 0x283c080103b2c10e1005810040103821c2005078100e1b2cb8400a0f0a0040e11708014b6040081cace100281c361f2b021c5a1007908080103b8141a0b020040e08708015940f020040ee100781042070d821c720f020040e1e0438141e260081c3e08708014ba040386c10e4d02834080103845c2016020040ec9043a081e040081c3a2f7
  | 7, 1, 12 => 0x80159a040081c10e2b0283c08090081dc2005078100ecc0439940a040081cac0870283c1a040081c90e100281002072caf1c20040386cac1e0438400a040081cb2567028fc1e040081c22e101203c460403821cca05078100e1b0438402a0f020040e1170801042010395810e050788c120103821c0a0f0081c3e6e043840d0160a0040e087
  | 7, 1, 13 => 0x8014080103959a6e051603c02070f821c0a0f020040ed2043840300f020040e1170801408d10081c10e100283c0801039a9c0a0d02005a0070438400a0f0081c3e6674103c1a040081c5ee101203c080103839cae0507810020708bb3c20050212c02077670141e040081c10e100c03c4e0403821c1e040081c3c6e0438400a272381cac087
  | 7, 1, 14 => 0x8014240103b6010e1002978240103845c0a0f04850020704381408330081c1011708015ae040081c10ed60281002072b021c2005020040e566ab840d0160201c36087029c0ba040081c10e2d2b8141e010387dc20680b01002071538401e040081c3c667029681e040081c22ed40283c02070f821cda05020040e560438b420050782808077
  | 7, 1, 15 => 0x80141e010387c1ce2d0801402070f959c0a04090cc020708b8141e041981c36087168401e04108040ee0507b64080103821c2005078100e1b3e38b420052e810020770001438040081c22c050789ce04703821c5a100283c0e1b0fb8401e010387c3c117029dcb4043b01c10e1507810120103821c20052081002073038400a040081cac117
  | 7, 2, 0 => 0x6f0141e040081c10e2d0801002072b079cf2050781002070438400a930081dba0870283ca2090081c40e2d080141e272381ddb8050781002070438400adb020040e087080141e040081db4e05020cc02072b021c300f0202402070439e40a0f020040e5970297824330081c10e100281002072b1f1c5a10078100e1b0f39e40a010387cac087
  | 7, 2, 1 => 0x80141e610387cc0e05068100e1b04045c20052e810020712b8400a0b020040e087028100e1b2b07410e052f024240103821c20150784802070438400a02090040e1170283ce0040081c22e050202402072c959cf2040081cac1e0438401e040081c3c0e71a8141e040081c22e101203c6e070f821c0a0404848020708b8141e04048040e2a7
  | 7, 2, 2 => 0x168400a77021d80ee100292c02070f821c204d010040e560438401e043081c3c6070838c0a0f020040ee1002b88080103821dc205020040e56043841c0040081cac0870803c08300081c5ee050781012070d845c5a1034058080103b8400a0f0081dbe2073c8141e040081c22e102683c04070d821c0a0f0081c3e8a04383c12010387c3c087
  | 7, 2, 3 => 0x2aec08010395810e050689c080103845c0a0f0081c3e1d08b8400a0f02005cc087080141e040386d1ae100212c02070f021d9e1007810420103b8b40a0f020cc0207708015ca010395810e05068100e1b2b021c20057201002070438ac200502048020770801416040081c22e050202402072b045c0a0f020040e1d33383c08010387914087
  | 7, 2, 4 => 0x1f8541e040081c10e0507834080103999c2005078040e1f75bba820050781002077000402c140081c10c1002ba4240103821c2005020040ee80438ac2005078100e1b7268d41e020081c10e050787002070f821c0a0f020a40e1b0438b40a0f0201c361d70781002070f07422e0507944520103881c2005020040e5646b8401e040081dce2f7
  | 7, 2, 5 => 0x283408f00081c22e2d081341e020081dc0a0f068040e1f08b8141604048040e08708014080103bbc10eee02834080103845c1e1c020040e1e043800560506810020760283c0801038741ce1002bb4080103821c56100281002072b38401e420081c3e0870281052010395810e2d0281002072b075c20050781002077638402a04090040e087
  | 7, 2, 6 => 0x813416020081c10e100283c02077b3d5c200f020040ef40438400a140081cac087028fc1e040386c10e0507810120103921c20f30283c080103b8402a0f0201c36087168141e0d0201c36e0f0681002070f045c2005078500e1b0438901e041b81c3a087080141e140081c54e1002bc8080103821c200f2101002073338400a0f020040ef17
  | 7, 2, 7 => 0x2b8141e040386c10e1007810040103839c0a0f0681002070738400a0f02005f20877c01482040081c10e051f81002072b021d040f02024020717b814bc3f090040e087080141e0a0387c10e100290408070d821c2015020040e560438400a0f0081c3e527168141a040081cace0507810c2070e981c205e0a84802070438141e040081dee087
  | 7, 2, 8 => 0x2005020040efb0438141e047d0040e117
  | 8, 0, 0 => 0x81340a0f020040e0e80283c0801039583a088080141e8b020040e0880803ca204108040e088000141e040081cdc0870283c1a04308040e0880283c1a04090040e088080141e045c0040e088000400a040386cac087080141e040091c0e118080141e04180040e088340141e0d020040e088080141e270211c0e088080141e040081d280880283c08013b01c3a0880801408010387cac088
  | 8, 0, 1 => 0x82080a0f020040e118490400a0f0201c36088080141e040081dfe08816b3c20050781002078168400a0f020046e078080141e010387c10208083f80a0f020040e088080141efd020040e088000400a0f020040e6670283c08090081c3c088080141e040081dce088029dc1e040081c3a0880283c1a04009d80e08808015f80f020040e0880283c1a040081c101180283c08010387410608
  | 8, 0, 2 => 0x80141e040081db0088000b42005078100e1b7000401e040081c3c11708014bc0f020040e11808015260f020040e088080141e04800040e088268141e040081c3a088080141e51020040e1180283c1a040081c10608080141e6f020040e088490400a040081cac0880283c08090091c0e0880803c080103878102080283c1a040081cac088000400a0f0081c3e117168400a0f020040e1f8
  | 8, 0, 3 => 0x410141e04048040e0880827c0a0f020040e088080141e0400c080e08808014b00f0201c360887c0400a0f0081c3e088080141e040081cb2088080141e040c8040e088001e40a040081cac087000400a0f020040e0e7808400a0f020040e088000b42005020040e5670801408010386cac088080141e5b020040e0882b8400a0f0081c3e088080141e16020040e118029dc1e0d020040e088
  | 8, 0, 4 => 0x80141e270081c3e088029781e04048040e088000400a0f021840e607080900a0f0201c36088080141e04010040e118080160a0f020040e088080141e040081e080880283ca204048040e088328400a0f020040e0887c0401e040081c3c088081341e04010040e08808014b0040081cac088080141e04818040e088000141e090081c3e087268141e0d020040e08800040480f020dc0e087
  | 8, 0, 5 => 0x80141e23020040e088081a00a0f020040e118000400a04258040e0870803c4e040081c3c088080141e27020040e668168400b06078100207808014080103958102f808014ee0f020040e528080900a040081cac088080141e41020040e088368400a0f020040e088000141e040081d140870283c2c04048040e08816a4820050781002078080141e040386c102f80003c08090081c3c087
  | 8, 0, 6 => 0x80141e04270040e088168401e040081c3c088080141e04848040e08808014bc0f090040e088080141e040081dba088000141e040081c3a117080141e0400c200e088080141e040081cb2568080141e04308040e118080141e04090040e118168400a0f0081c3e088080141e040081d50088080141e040081dbe0880283c08010387410208168400a0f020040e1b8168400a0f0241c02078
  | 8, 0, 7 => 0x870400a040081cac0884933c0a0f020040e088080141e040386c3c0880283c1a040081c102080283c0812198040e088880400a0f020040e088878400a0f020040e118870400a0f0201c36088080141e040081e1a088080141e750081c3e088860400a0f020040e088080141e040386e1608808016140f020040e088080141e04009d80e1180283c0809010040e088168400a580781002078
  | 8, 0, 8 => 0x803c08010387a280880283c0809308040e0880283c0809090040e08808016260f020040e088000141e0d020040e117080140801039583c088080141e040081cac118080141e040081e240881684048050781002078080141e010387ce8088340141e04048040e088084440a0f020040e08808015d20f020040e088000401e42020040e0870283ca204148040e088080141e040a0040e088
  | 8, 0, 9 => 0x81782a0f020040e088080141f17020040e088000400a0f050100e087678400a0f0081c3e0880801408b40081cac0880283c4e040081c3a088000400a0f020040e527080141e011b81c3e088080141e51020040e2080283c0809009d80e0888b0400a0f020040e0880801408012381cac0888a8400a0f020040e0880283c08090081c1011808014ee0f020040e118080141e02090040e088
  | 8, 0, 10 => 0x80141e040081d3c088000400a0f2d81002077000400a0f0386c3e0870283c08090081c1060816c38200507810020780803c08010387c3c088080141e0b020040e088000400a58020040e117082080a0f0201c360880283c08090081cac088678401e040081c3c088081340a0f020040e118080142c04090040e08808014bc04090040e088029787e0f020040e0880015c0a0f0081c3e087
  | 8, 0, 11 => 0x80141e160201c36088000401e040386c3c08708014bc0f0201c360888c8400a0f020040e088000400a0f020040e5970283c1a27020040e088000400a010387cac087029dc1e04048040e088000401e04108040e08708016300f020040e088080141e510201c36088168400a0f020040e1e8082080a040081cac088080141e040081d18088000400a5d020040e087168141e040081c3a088
  | 8, 0, 12 => 0x803c08010387a34088080141e010387c10f58083140a0f0081c3e0880803c4e42020040e088080141e040081d92088878400a0f020040e8d8080142c040081cac088080141e0400b400e088000400801039583c08708014bc040081cac088081540a0f020040e088168400a0f020048e078000400a0f1391c0e087001940a0f020040e087678400a0f020040e2f808014a2040081cac088
  | 8, 0, 13 => 0x80141e010387d88088490401e040081c3c088080141e0400c780e088080141e040101c3608800040d016020040e087080141e048e8040e088490400a0f0081c3e0888e0400a0f020040e08808014de040081cac088080141e040081d82088080141e0a020040e088081a00a0f0a0040e0880846c0a0f020040e088168141e0d020040e088268141e04048040e088001b40a0f020040e087
  | 8, 0, 14 => 0x283c08010387c3a088080140812009d80e0888e0400a0f020040e118168400a0f020063e078168400a0f2881002078000400a0f020040e7c708014080103964ac0880283c08011b81c3a0880801408120081c101180801408020081cac088080901e040081c102f8000b42005078040e1f72b8400a0f020040e088080141e010386c3e088000400a77021d80e0871684104050781002078
  | 8, 0, 15 => 0x803c08010387a44088000141e040386c3a087080144e5d020040e088080141e043081c36088080141e040901c36088080141f21020040e088081a00a040081cac088080141e04900040e08808014b00f0081c3e088168400a0f0b01002078000b4200f020040e1e7080141e7b020040e088168400a5e07810020780803c08010386c3c088081a00a0f0201c36088081a00a0f020040e2a8
  | 8, 1, 0 => 0x283c1a040081c3e0887c0400a0f020040e118084900a0f020040e088878400a0f0201c36088080900a0f0081c3e088000141a040081c101170283c08090081c102080801408010395810118080141e040081cc808808016460f020040e088000140801039583a0870283c1a04008dc0e088081601e040081c3c0880801408610081cac0880801408120081cac088080141e040386c10118
  | 8, 1, 1 => 0x83b80a0f020040e088080141e27020040e118938400a0f020040e088080141e040081e4c088000141e0d0201c36087080141e040386cac088080901e040081c3c088168400a0f0200802078000141e04048040e117878400a040081cac08808014bc0f020040e488000409a0f010040e087168400a0f2d81002078928400a0f020040e0880801408013b01cac088080141e010387c102f8
  | 8, 1, 2 => 0x80141e043a8040e088168400a0f0218402078168400a0f0204802078940400a0f020040e08808014ee040081cac0883c8400a0f020040e088029dcb40f020040e08816840d0050781002078000400a0f020040e8d7080141e04780040e08808014ee0f0201c360880801408010395810608080600a0f020040e088678400a0f28810020780801408010395810bc8000141a040081cac087
  | 8, 1, 3 => 0x80141e04968040e088080141e040081e28088080141e04780040e118080141e04960040e088168400a0f02004ec078080141e010387c3c088081340a0f0201c360880803c080103878112b8083b80a0f020040e118000ac20050781002077950400a0f020040e088080141e7a020040e088870400a0f0081c3e088000b40a0f020040e1d708016520f020040e0880283c08010386c3a088
  | 8, 1, 4 => 0x402a0f020040e087080141e0103bd83e088000b40a0f06810020770283c1a040081c36088168400a0f020040e568080141e0400cc40e088080141e040081e60088000400a0f0a0040e087080141e012381c3e088084bc0a0f020040e0880283c4e04048040e088029601e040081c3a088081340a040081cac088080165c0f020040e08816c3c20050781002078870401e040081c3c088
  | 8, 1, 5 => 0x29601e0d020040e08800040300f020040e087268d40a0f020040e0880015c0a0f020040e087080141e040081e64088080141e69020040e088168141e04048040e088168400a770781002078080141e040081d0a0880283c080103874102f8000400a41020040e087080141e84020040e088120141e040081c3a0880803c08012381c3c088080901e16020040e0883c8141e040081cac088
  | 8, 1, 6 => 0x120141e0d020040e088084cc0a0f020040e088080141e040081c3e118080141e510081c3e088168409a050781002078000400a5e090040e087678400a0f020040e118080141e04008dc0e118000400a040081cb2567000400a04090040e117080141e5f020040e088000400a0f020040e2a7029601e1c020040e088082080a0f0081c3e088000400a0f288040e207080141e27090040e088
  | 8, 1, 7 => 0x81340a0b020040e088000400a0f0201c36117084d00a0f020040e08808014080103958102080803ca2040081c3c08808014080103958a8088080141e040081e34088080141e160081c3e088080141e04258040e088000401e010387c3c08708014bc0f0081c3e088080141e040386c10208081540a040081cac0880283c1a040081c102f8080141e69020040e118082081e040081c3c088
  | 8, 1, 8 => 0x7c0400a0f0201c36088080141e020081c3e088080166e0f020040e0880283c08090081c3e0880283c08012381c3a088340e40a0f020040e0880283c0809008dc0e088080141e040386c113689a8400a0f020040e08808015260f0081c3e088000000a0d020040e116678400a0f020040e608000400a040081cac1170283c0801038783a088081781e040081c3c088083140a0f020040e088
  | 8, 1, 9 => 0x80141e610081c3e088410141e040081c3a0889c0400a0f020040e088080141e120081c3e0880283c1a040091c0e088080141e270201c36088080141e040081ca0088000400a0b020040e0870001408090081cac087081a00a0f0081c3e088490400a0f020040e118000141e040481c360877c0400a040081cac0880283c1a040081c3c088001e40a0f020040e087080141e04838040e088
  | 8, 1, 10 => 0x3c0801038783a087029781e040081c3a088080141e04508040e0880803c08610081c3c0880803c08120081c3c088080141e013b01c3e0880283ca2040081c3a088000400a0f020040e48708014080103959660889c8400a0f020040e088080141e010387c10118080144e040081cac088000141e010387c3a087081a01e040081c3c08808014080103958c8088080141e040081c36118
  | 8, 1, 11 => 0x16be020050781002078878401e040081c3c088410141e0d020040e08808134480f020040e088080141e010387dba088168400a040081cac088080141e5d020040e0880803c08013b01c3c088080141ea4020040e08808014b00f020040e118168400a0f0201c360880803c0801038781011808014a204258040e08800041040f020040e2f70283c2c040081c3a088878400a0f0081c3e088
  | 8, 1, 12 => 0x283c1a16020040e0880003c1a040081c3c087029781e0d020040e08808014ee0f0081c3e0880803c0801039583c088000b40a0f02024020773c8400a040081cac0880283c08090081c360880283c1a51020040e088080900a0f020040e1180283c4e70020040e088080141f3a020040e088080141e010387c10608000141e0d0081c3e087080900a0f138100e088080141e010387cac088
  | 8, 1, 13 => 0x2b8141e040081c3e088081a01e16020040e088081340a0f0081c3e088084f80a0f020040e088080141e040386e600889e8400a0f020040e0889e0400a0f020040e088678400a41020040e088029601e04048040e088080900a0f020040e7c8081dc1e040081c3c0889d8400a0f020040e0880283c08020081c3a088168400a0f1381002078080157a0f020040e0880803c08010387810608
  | 8, 1, 14 => 0x801408011b81cac088a00400a0f020040e0880283c1a04010040e088870400a0f020040e118080141e040386c3e0880283c08610081c3a088081341e040081c3c088084fc0a0f020040e0880283c08120081c3a0887c33c0a0f020040e0880283c08090081c102f8678400a0f0201c36088120141e04048040e08808014ee0f021d80e088080141e96020040e088340141e040081c3a088
  | 8, 1, 15 => 0x80141e040081c3c118080141e045a0040e088080141e040081dec0880283c08010387410118678400a040081cac088080141e040386e64088
  | 9, 0, 0 => 0x141e0d020040e087080141e040081cac088878400a0f020040e088080141e04009d80e088080141e040081c10118000141e040081c3a087080141e04308040e088080141e04090040e088081a00a0f020040e088080141e04010040e088080141e16020040e088000401e040081c3c08708014bc0f020040e088080141e51020040e088000400a0f0081c3e087082080a0f020040e088
  | 9, 0, 1 => 0x80141e040081c36088490400a0f020040e088000400a040081cac087000400a0f0201c36087080141e040081c3e088678400a0f020040e088080141e04008dc0e088168400a0f020040e088080141e27020040e088000141e04048040e0877c0400a0f020040e088000400a0f020040e117080141e040081c10208081340a0f020040e08808014ee0f020040e088080141e040081c10608
  | 9, 0, 2 => 0x80141e040091c0e088080141e040081c3c088870400a0f020040e088080141e040081c102f8080900a0f020040e08808014b00f020040e088000b420050781002077
  | 10, 0, 0 => 0x400a0f020040e087
  | _, _, _ => 0
def stateW : Nat → Nat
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
  | 0, 0 => 0xc5739ef15f837ce5ee7b25fe7bffd46b29f51fe4100000049008003ffe020fff4a08fff8083fff84115e4afe5797e9e2beabf9f96bf9cfa8d6500024003fa15944800a4057900415e49010afa0107e5a0821737acb5cd27f7eb2eb2f8daf2effffffffffffffdcbdcf76ffef7f
  | 0, 1 => 0xfa8fe53ea3ff83fa1f94ffc1ff07ffebf9ffffe7900000049008003ea3f940009000fe87e512002901f51fca7d47ff06b42b29b403480fa8d653ea3fc83fa1594ffc1fc07fff5d7ffedffffffd75ffffedfebc95fc000900057d57f12002901fffffffffffffc0000012402000
  | 0, 2 => 0xfa8ea03ea1bf8200000092010007d44001f509401fd00007fe00803fea020ffa4a08ffd0083ffd04115e4ada5797e942beab69f96bf8859aea816689fa3a95aa0e355cb45502b29541fa40ad0aca7e40fe03ea3f94fa8ffe080000024804001ffffff80048007fffffe9001480
  | 0, 3 => 0x50da80d4340b0ea0aa03034a0318003fbe0016bee000fef8000f7dc000000fff6fff0000002dffd6ffffffff80048007f43f289001480a3214d28cb60205345341c943442ad54d0ab405b952a53401ba01f2bc90e8af26d3c57d43a3f2d7639fff8747ffb79e7ffe1d1ffffb1c
  | 0, 4 => 0xffffffffffffffffffffffffffffd47f28a112581fd0fca25a05383ea3f94fa8ffe080000024804001fffd75fffb7ffffff5d7ffffb7ffffd7f3ffffcf3fff5fcfffffce7fffffffffffffafaafe6d00d203ffe020fff4a08d7d0083fad04115e4afe5797e9e00000012002000
  | 0, 5 => 0xfff8083ffd2822000000920000002b94d60ae01be02f535801f01fc00000000000007fffffdb7fbffff5bfcba86c961ff57f2e96954e305701ac15c007dffffff6dfeffffffff69fffffd100000049008003ffffff0009000d7d57f12002901fff0107ffa5044003fbf2401df7
  | 0, 6 => 0x5cd80017340803aca000e36a0002e6ca28b9b2401d6528a71b51203fff5fc0009000fffd7f12002901ff50107fd25046be8041fd68208aa0565000240015a15944800a407fd4041ff49411ffa0107ffa0822a95597aa5fd2356ad65ff22ff075e4afe5797e9e2be8041f96a208
  | 0, 7 => 0xffafff00024003ff5ffc4800a4057914475e49196afa511fe5a09afea3f94fa8ffe0d68565368069015e4ada00048002beab6890014800057f7c016d7dc00bfdf000befbfd47f280012001fd0fca24005203ffffb40009000ffffed12002901f5bfcb80048007f57f2e9001480
  | 0, 8 => 0xc0432030094d10c10c8e021c8a286d496a1a05af50552581a501dfea3f94fa8ffe081781ae48fc03eb9bd65ae693fbca68a691d2a6880c0432030094d10c10c8e021c8a7ffc041ffe9411fff0107fff0823ea3f94fa8ffe0fe87e536806901ffffffae6dbfbc0000010402000
  | 0, 9 => 0xfa8812fea1285ffa004bffc010bd792bf95e5fa78afaafe6c00d203fff5fcfffff3cfffd7f3fffff39fffffffffed0440000012400000fa8fe53ea3ff835a1594fe81fc05792bf95e5fa78505501c8a5818fffffff0009000d6856512002901ff5ffe7fd7ffe40000012402000
  | 0, 10 => 0xffffffd4364b0fffffff4b4aa7182b80d60ae003e02f035801f007fffe06bfff4a1ffff81affff843e0ae01002b800400bc040007c00800000028c9202000000035fe5bfff6ffbffdbffef00000049008003fffffffffffffd7d57f3fad7f38abf535aaf816fd4bd4d606fc07f
  | 0, 11 => 0xfa8fe53ea3ff83fa0000ffc11007fd7ff9ff5fff9ffaffe7ffafff3ea3f94fa8ffe0fe87e53ff07fc1ffffff829480e7fffffe906949c00000000000001fa1f946dc0ff07f6ffbe0012001ff5fefa4005203fffffffffffff81781ae48fc03ffffffffffffffff43f29ff83fe0
  | 0, 12 => 0x3fb5bfdc000000b7eb5bbffffffffffffff00000049008003fffffffffda08fffffff68029000a4034029000e00a80d0006801cffffffc04a4023ffffff4814a445792bf95e5fa50afaafe7e5afe23fffffffffffffeb2eb2fcdaf2eeb9bd65ae693fbc0000010402000
  | 0, 13 => 0xaf757febdff4fd5ff5fffcbffcf80000015e4da780000005a5aac73ffffff5cdb7f7fffffff2806901ffffff82bc80fffffffe9001480af257f0302d4d15f55fcc801a407fffffffffffff02a034491a8073febffcffafffcd7d57f3fad7f39ffffda7fffff47ffff69fffffe8
  | 0, 14 => 0xfedff7ffb7ffdffebfdfffebffbac47500b104fc1d40d4071a0e581737acb5cd27f7eb2eb2f8daf2eea1b501a868161d4154060694063af257f2bcbf4f15f55fcfcb5b447d46b29f51fe41fd0aca7fe0fe03ea3f97fa8ffe3fe87e5fff07fc7ffffff80048007fffffe9001480
  | 0, 15 => 0xaf257f2bcbf4f15f55fcfcb5fce7fffffeb9b6fefafaafe6500d20000000000000007faff7db7abfeffffd75fffb7ffc0000012402000ffafff3febfff3ff5ffcfff5ffe7d47f28b116fc1fd0fca75a0f783ffffff057901fffffffd20fa93ff51fca00048006b42b289001480
  | 1, 0 => 0xfffc3a3ffdbcf200000092010005792bf80a52038afaafe241a5270000000000000001781ac00f803ff51fca5507e907f43f29f903f8000000000000001ffffff6dfeffffffffffffffffffff0107fff8823ffffff50d92c3ffffffd2d2a9c60000007ffb7ff80000016ffeb7f
  | 1, 1 => 0xfffffffffffffe014020921500402b80d00ae003802f034001f0073fffffffa8ffe080000024804000000000000000000000000000000fedff7ffb7ffdffebfdfffebffb8000001f50dfc00000005be0ad8000000000025f7000000097fd6fff51fca2c45bf07f43f299403480
  | 1, 2 => 0xffffffd4224b03ffffff4b40a707d47501f50dfc1fd0d407fe0ed83fffffffffffff802800e482c00600028a00048000000a280000480fadfe5feb7ff8ffabf97ffcbff1ffffffeb9b6feffffffff5b5f7dc001fdf000b5f70007f7c0007bee0ae03582b800f94bd4d602fc07f
  | 1, 3 => 0xfffd6d3ffffca3fff5b4fffffc40000000000000029a29a064a1a23ffffff0059003ffffffd202a9060ae03582b800f80bc0d6007c01ffa8fe53ea3ff83fa1f94ffc1ff07ffebf9fffb411afaafe6d005203fffaebfff6fff80000024804001f51fca7d47f907f43f29ff83f80
  | 1, 4 => 0x50da8014340b02a0aa00034a0300000001ff4dff80000005bfaadf2bc95fcaf2fd3c57d56d3f2d7f11f51fca7d46d007f43f29ff81680fa8fe53ea36803fa1f94da00a407fffffe0012001ffffffa4005203fffffffffffffd685653fa07f01fff0107ffa5047fff5d7fffdb7f
  | 1, 5 => 0xfa8d653ea3fc835a1594fe81fc07ffc041ffe9411fff0107fff0823ea3f94fa8ffe0fe87e53ff07fc0000fee0005afa0003fb80003df4fffffffffffffe000000923f00f80000000000000fffd75b6ff6dfc15c06b057001f01781ac97f96fe000501800006180014060000063
  | 1, 6 => 0xfff8083ffd2823ffea23fffe135ffffffeabf25bfffffffa5bf53febc95ffaf2fd3f57d57fff2d7f3ebbfd75aef93fff5bf5d7c6ff97f045012c114005c04a04b002a00bffffffffffffff000025c900805fffffff50d9200ffffffd2d2a901ffffff800480bffffffe9001497
  | 1, 7 => 0x3ffdbffc000000b7c15b05792bf95e5b010afaafe6c005203febfb4ffaffe8ffd7ed3ffd7fd00ae03582b800f80000000000000af757fc15e407d5ff5ff483ea4ffd47f29f51ffc1fd0fca7fe0ff82bc95fcaf2fd3c57d57f3f2d7f395e4afe5797e9e2b42b29f903f80
  | 1, 8 => 0xfff808fffd282fffe023fffe105fffff69fffb411fd0fca6d005203ffea23fff4acbfffa88ffff84d6a1b0002868100541400006940000000003ffdbffc000000b6b558e57babfe0012000affaffa4005200048020012000800500800050011f51fca7d47ff07f43f29f683de0
  | 1, 9 => 0xffffffffffffffffffffda01a407fffffe0012001ffffffa41f527fea3f94fa8ffe0fe85653ff07f0000028a00048000000a2800004800000003ffdbfa0000000b7ff5b400000000000000ffaffe36fa7ff000004b0000017000012c000002e000fef8005afb8002bb80003d94
  | 1, 10 => 0xfa8fe53ea3ff83fa1f94fffffffffffffe08b202fffffffa415525ffffffffffffff812812e48ac02fffffffa86c961ffffffe9401480fffffffffffffe05e020923f0040000001540da400000005a40ac03ea3f94fa8ffe0d685653fa07f01f51fca7d47ff07503501e683960
  | 1, 11 => 0xa0aa03014a031ffffffe0012001ffffffa4a5538d422a0050802c0a8028000d000c1ffffff8004861ffffffe90014e3fa8fe53ea3ff83fabf97ffcbff1ffffffffffffff000501c900818ffb7fdf5cdb7f7fe87e53280690000a001802800180140060014003
  | 1, 12 => 0x1fdf0000efbe2b9cf78afc1be72f73d92ff3dfebdd5ffaf7fd3f57fd7fff2fff3ff51fca7d47ff07f43f29ff83fe000000000000001ffffb46dfeff47d47f29f51ffc1fd0fca7fe0da03ffffff0579008ffffffd20fa911fff035fffa50ffffc0d7fffc21f
  | 1, 13 => 0x5701ac15c007c05e06b003e00ffffff69fffffd1fff0107fff8823ea3f94fa8ffe0fe87e53fa07f01fffffffffffffc0000012402000fadfe5feb7ff8e000000920100000000000000000ffffffb6e07f83feb5fcffaff3cffd57f3ffd7f380ae03582b800f80bc0d60000000
  | 1, 14 => 0x3ffdbcf0000000b7ff58e7fffffffffffff505501c9a5818d436a0350d02c38000000080000000078b80048618001e2e00004e300000000000001fff5fc6dfefce7d47f29f51ffc1fd0fca7fe0ff83fffffffffffff80014524804901fdbfefff6fffbf597597e6d7977
  | 1, 15 => 0x14340b0c000000034a031fffffffffffffffffffffffffffffffffffffffffd7d57f3fad7f39fffffffffffffffffffffffffff05701ac15c007c054068003400e7fd7ff80012001afaafe2400520315cf7fc57f0df397bdfc97f9ffffffffffffed047fffffffffd688
  | 2, 0 => 0x15f55fc6cb4fce00000000000000fff01036ff0823fb7acbfed6ff7ffaeb2fffaf6ee000000519240400000002928208fffebafffdbfffacbacbf36bcbbffffffffffffff8608647910e453fffffffa8da00fffffffff02d015e4afe0605a9a2beabf9d043d94
  | 2, 1 => 0xfffffffea3ff83ffffffffc1ff07ffffff5e5fa79fffffffe5afe700000000000000000000097f96ffffffffffd7ffe7ffffffffebffca3200828c920205340201c941047fd7ff9ff5fff9fd0fca7fe0ff82b815dcae0fd345785773f287f295e4afe5797e9e2182191e043914
  | 2, 2 => 0xfffffffffffffffa0000ffc11007fffffffffffffffffffff5afe73ffffffffffffffffffffff07fc0000aee0005a9a0002bb80003d94fe8ff73fa3ffd3fe1fdcffe1ffa00000000004bee0000000000a5dffffaebfff6ffffff8083fffc411ffffffff6fffbfffffffffd7ff7
  | 2, 3 => 0x1acbacb616acbbffffffffffffffd6500079b58002bc95fcaf2d80857d57f3f2d2d11fffffffd47ff07ffffffb403480fffffffffffffffffffffffffff8003f280016bc0000fca0000f783fffffffffffffffffffffffffffffffda7fffff47f43f29ff83fe0
  | 2, 4 => 0xffffffea83f483fffffffc81fc000000000ae003e000000001f007fffffff588b7e0fffffffad07bc1fffffffffffffffff5d7ffffb7ffedff7ffb7ffdffa1f94ffc1ff000035960004bee000d658000e5dfffffffffffffffffffffffffffffffffffffffffebe8041fd6a208
  | 2, 5 => 0xffffff3ffffff3fffffcffffffe7f6ff29fdbffc1ff5fca7ff5ff82bc95fcaa0fd2057d57f3f207f01ffffffffffffff597597e6d79770007f7c002d7dc00000000010007ffffff5e5b011fffffffe5a5a23fffffffffffffffaff7fffaffefffffffffffff47fffffffffffe8
  | 2, 6 => 0xffffffffffffffff5ffcfff5ffe5190a69465b01000000008000003fffffffffffffffffffffffed11fffd507ffb7f47fff541ffffb68fffffffffffffffff5fcfffffce5190a69465b01029a29a0e4a1a23fffffffffffffea06a03cd072c144028a5106c000a40a283900680
  | 2, 7 => 0xfffd7f3ffffcf3ffe020ffff1047fffffffffffffffffda7fffffa3ffffffaf2fd3cfffffff6006901fffffffffff9e7fffffffffff9cffffffc302d4d3ffffffe821eca7ffebf9ffffe79afaafe7f5afe73ffffff5cd9200fffffffadaa901fffffffffffffffffffffffffff
  | 2, 8 => 0x1fffffffffffffffffffff6d7df7
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xc0318e700f813460663900c6396f800001e01f80000000000000003ffc000fff0000fff8003fff80001e007e0787e1e01e01f9f863f9cf0000000000003f00000000000007800001e000000780007e1800003338c20cc03b2e32630b8ca70a5e0631cf81fe268c0cc72018c72d
  | 0, 1 => 0xf00fc03c03ff03f01f00ffc1ff07ff81f9ffff87800000000000003c03f000000000fc07c000000001e01c0078001c000000000000000f000003c03f003f00000ffc1fc007e71841f80765c7cc617f9ce1483c00fc000000003c03f00000001fffffffffffff80000000000000
  | 0, 2 => 0xf00e003c000e0000000000000007800001e000001f800007fe00003fc0000ff00000ffc0003ffc00001e00000787e0001e0001f863f80033e0f40cc0e3783783de317c268000000001f8000000007e00fe03c03f00f00ffc000000000000001ffffff80000007fffffe0000000
  | 0, 3 => 0xf0ffc0fc3c0f0ff0ff0303ce0318007ffe001fffe000fff8000fffc000000fffffff0000003fffffffffffff80000007e03e000000000f331cf7ccff13473673d1cd63d6ff87ff9fe007f9ff8ffe01f801f03c00c00f0003003c0303f0c7021ffe0607ff80187ffc181ffff810
  | 0, 4 => 0xfce3f83f3fefb8f98feff39fef7807e01e000781f80f8001e00180003800000ff8000000000000001fffc617ff81d97fff185ffff8520fc03f03f3f0f38f80fcff39fce7fff1fdffe076407807e00000003ffc000fff000003c0003f0c00001e007e0787e1e00000000000000
  | 0, 5 => 0xfff0003ffc0000000000000000007ffffe1fe07fe07ffff801f01fc0000000000000ffffffffffffffe1ff81f8781e1fe1fe06079c0630ff03fc3fc00fffffffffffffffffffe01fffff8000000000000003ffffff000000003c03f00000001ffe0007ff80000003ffe0003fff
  | 0, 6 => 0xcc000033000038c8000e3280000660e7a199f89bc6439ef1941eb7ffc0fc0000000fff83f00000001fe00007f8000001e0001f86000000000000000000000000000000007800001e00001c780007f98000003c00300ffc03003800ff03ff061e007e0787e1e01e0001f860000
  | 0, 7 => 0xff0fff00000003ff1ffc00000000787e061e00786078f81fe18018fc03f00f00ffc0000000000000001e0000000000001e0000000000000ffffc03ffffc00ffff000ffff80070000000001c00c0000000003ffff000000000ffffc000000001e1ff8180000007e1fe060000000
  | 0, 8 => 0xc0030030000c00c00c0e021c08787ffffe1e07fff87fff81e701ffc03f00f00ffc003f83fc00f803e199c6106601d90e6ce7a39ac7adfc31f07f0c01c47c67c1e0e7c1887e00001f80001c7c0007f9c0003c03f00f00ffc0fc07c000000001ffffff86601d900000000000000
  | 0, 9 => 0xf0003ffc0000fff000ffffc000f87801f81e1f87807807e00000003ffc0fcffffc3cfff83f3fffff39fffffffff800000000000000000f00fc03c03ff00000000fc01fc007801f81e1f879f87f8181e7018fffffff000000000000000000001fe1ffe7f87ffe00000000000000
  | 0, 10 => 0xfffffffc3c0f0fffffff03ce03187f81fe1fe007e07f07f801f007fffc0fffff003ffff83fffff803e1fe00007f800001fc000007c0000000003ccff134000000ffffffffe67f85f99ffe400000000000003fffffffffffff03c03f3f0c7f39fffffffff81ffffffffe07fc07f
  | 0, 11 => 0xf00fc03c03ff03f00000ffc00007f87ff9fe1fff9ff8ffe7ff8fff0003800000ff80e006003fc07f81ffffff878001e7fffffe006001c00000000000003f01f00ffc1ff07e67f840000001fe4fe100000003fffffffffffff03f83fc00f803fffffffffffffffe03e01ff83fe0
  | 0, 12 => 0x3f33ffc8000000ffe9ff907e71fc1f9ff7c00000000000003fffffffff0000ffffffc00000001e007e078001e01e01f8006001cffffffc0cc0037ffffff001600687801f81e1f80007807e7e18fe03fffffffffffffe32630b8ca70a4199c6106601d900000000000000
  | 0, 13 => 0xff03fc3fff0fc0fe0fffc3ffcf80000001e1f8780000007e18fe73ffffff0cc03b2ffffffc0000001ffffff87f801fffffffe00000000f003f030000c00f00fc00000007ffffffffffffe07807e00180073fc3ffcff0fffc03c03f3f0c7f39ffff807ffffe07fffe01fffffe0
  | 0, 14 => 0xfccff0bf33ffcbfc9fc2ffe9ff900070000000701c00c007180e103f3ffc3fcf03f3ff3ff0f8fbf0e6019c0100601c1701300406100420f003f03c3f0f00f00fcfc300000000000001f801c000007f80fe03c03f03f00ffc3fc07c0fff07fc61f9c7f000000071f31fc0000000
  | 0, 15 => 0xf003f03c000c00f00fcfc31c0807e71fc198076407807e000000000000000000000ff27f0bffa7fe5fffc617ff81d9000000000000000f0e3f03c3fef38f18fcff31fee7807e000000701f80f807180e103ffffff0ff003fffffffc00f803fe01f80000000000000000000000
  | 1, 0 => 0xfff0303ffc00c0000000000000007801f81e0007807807e00180070000000000000003f83fc00f803fe01f800007e007e03e01f803f80000000000000038f98feff39fef7ffffffffffffffff0007fff0003ffffff00c0382ffffffc0c2008400000007e7fdf0000001fe73fde
  | 1, 1 => 0xfffffffffffffc03603d001600687f81f81fe007807f07e001f0073fffffff00ffc000000000000001e06380f8180208e0ce02018c0210cce308333fecb8c98c2ff29fe90000001e01ff800000007fe0ff80000000000ffff0000003fffffffe01f8000001c07e03e000000000
  | 1, 2 => 0xfffffffc000f03ffffff03c00307807001e000701f80c007fe0e103fffffffffffff003800c003800600039e8007e268000e7a00007adf0ffc0fc3fff0ff0ff03ffcfff1ffffffe1980765fffffff194e1480038fe000ffbe00063f80007fbc1fe07f87f801fffffffe07fc07f
  | 1, 3 => 0xfff0003ffff003ffe000fffffc00000000000000039b39e8e6b1eb7ffffff00f0003ffffffc00380061f807f07e001f01f01fc007001ef00fc00003fe03f01f00ff01fe07ff81f9ffe000007807e000000003f38c20fc03b200000000000001e01f807807e007e03e01ff83f80
  | 1, 4 => 0xf0ffc03c3c0f03f0ff0003ce0300000001fe1fff80000007ff8fff03c00fc0f0fc3c03c0003f0c7f01e01f8078000007e03e01ff80000f00fc03c000003f01f0000000007ffffffe060083ffffff80630087fffffffffffff0000003f007f01ffe0007ff80007fff185ffff852
  | 1, 5 => 0xf000003c03f000000000fc01fc07ff8e03ffe0083fff380ffff0087c03f00f00ffc0e006003fc07f80001ffe0007ffe0003ff80003ffcfffffffffffffc000000003e00f80000000000001fffc617fffe1483fc0ff0ff003f03f83ffffffffe001f8180001e18003e060000063
  | 1, 6 => 0xfff0003ffc0003ffff03fffe031fffffffffe07ffffffff81ff01fc3c00ff0f0fc3f03c03fff0c7f3e1ffc7f87f81dff1ff1ffc67f85f0cc030833000c80c80c200280097ffffffffffffe00007f8000007ffffffff0f0000ffffffc0f38001ffffff800001fffffffe000001f
  | 1, 7 => 0x3ffffffc000000ffc1ff007801f81e0000007807e00000003fc3f00ff0ffc0ffc7c03ffc7fc01fe07f87f801f800000000000000ff03fc3fc00fc0fe0ff003e00ff807001e01ff01f80c007fe0ff003c00c00f0fc3003c0303f0c7f201e007e0787e1e0000001f803f80
  | 1, 8 => 0xfff000fffc000fffe003fffe001ffffe01ffe0001f80f8000000003ffff03fff03c3ffffc0ffff80c7e1e00078780007e1c000079c0000000003ffffffc000000fc31fce07f81fe000000007f07f800000000cc03d033000d00d80f4005801be01f807807fe07e03e01c603840
  | 1, 9 => 0xffffffffffffffffffff00000007fffffe0000001ffffff801f007fc03f00f00ffc0fc00003ff07f01e0639ef81fe268e0ce7a018c7ad0000003fffff00000000ffffff000000000000001ff8ffe7ff8fff00000ff000003f00003fc000003e001fff8007fff80001f80003f9c
  | 1, 10 => 0xf00fc03c03ff03f01f00fffffffffffffe1980065ffffff8014004bfffffffffffff032030800a0025fffffff8781e1ffffffe0000000fffffffffffffc0fe000003e0000000000001f8000000007e00fe00003800000ff800000003f007f01e01f807807fe07003001c603840
  | 1, 11 => 0x3f0ff0303ce031ffffffe0000001ffffff81e7018fc03f00f0003c0fc07c000f000c1ffffff80001e1ffffffe0000063f00fc03c03ff03f0ff03ffcfff1fffffffffffffe000f818000018ff33fc20cc03b2fc07c00000000001e0018078001801c006001c003
  | 1, 12 => 0x1fff0001ffff818e73e07c09a38339c80631cb43f00fe0fcfc3e03e03fbf0e7f3de01f8078001c07e03e01ff8384000000000000003ffff00ffffff07807e01e01ff81f80f807fe00003ffffff0ff0000ffffffc00f8001ffe0617ff80197ffc185fffc012
  | 1, 13 => 0xfff1fffffc01fc7fe7ff00fe01fffffe01fffff81fff0007fff0003c03f00f00ffc0fc07c03f007f01fffffffffffff8e0ce02018c021f0ffc0fc3fff0c000000000000000000000000001ffffffffe0ff83fc00fcff0fc3cffc03f3ffc7f381fe07f87f801f81fc1fe0000000
  | 1, 14 => 0x3ffff0f0000000fffffce7ffffffffffffff87f8181e7018fc3ff03f0f03c300000000000000001f9f8007fe78003e7e00007ef00000000000003ffe0fcfffffce781fe03e07ff83f83f80ffe3ff87fffffffffffff0001cf40000f5bf99fe17e67ff97193185c653852
  | 1, 15 => 0x3c3c0f0c00000003ce031fffff85fffffe5ffffe17fffffc83f38fe0fcffbe03c03f3f0c7f39ff9fff7fe7fff7ff3ffdfff3ffe0ff03fc3fc00fc0f00fc003000e7f87ff8000000007807e0000000300c73dc03fc4d1819cf40318f5bfffffffff80007fffffffffc000
  | 2, 0 => 0xf00fcfc31fce00000000000001fff0007fff0003f338c2fcc03b2ff2630bffa70a4000000799fe26800000039ac7adfffe30bffc0ecb8c98c2e329c297ffffffffffffe0600607010e043fffffff000000fffffffff000001e007e060001801e01f9c043810
  | 2, 1 => 0xfffffffc03ff03ffffffffc1ff07fffffe1e1f879fffffffe18fe7000000000000000000003fffffffffffffff87ffe7ffffffffe3ffcf330003ccc00007360001cd60007f87ff9fe1fff9f80f807fe0ff803000c00c0fc300300303f087f201e007e0787e1e0180181c043810
  | 2, 2 => 0xfffffffffffffff00000ffc00007ffffffffffffffffffffe18fe73ffffffffffffffffffffff07fc000007e0007e1e00001f80003f9cfc0ff03f03ffc3fc1fc0ffe1ff80000000001fffe0000000000fffffff8c2fff03b2fff8003fff8001fffffffe67ff97ffffffffd3ff2
  | 2, 3 => 0x38c98c2e329c297fffffffffffffc64000719400003c00fc0f0000003c03f3f0c0001fffffff807fe07fffffe0000000fffe3fbffffefbfff8fefffffef0007e00001ff80000f800000ff83fffffffff03b2fffffffffff0a5ffff807ffffe07e03e01ff83fe0
  | 2, 4 => 0xffffffc003f003fffffffc01fc000000001fe007e000000001f007fffffff0000380fffffff8c07081fffffffffffffffff185ffff852fccff0bf33ffcbf01f00ffc1ff000071840000764000c610000e14bfffffffffffffe3e63fbfce7fbdfffffffffffff81e0001f860000
  | 2, 5 => 0xffffff3ffffff3fffffcffffffe7e67e01f99ff81fe4f807ff4ff803c00fc000fc0003c03f3f007f001f9c7f07e7fdf7193185c653852000fffc003fffc00000000000007fffffe1e00001fffffffe180003fffffffffffffff27f0bffa7fe5fffffffffffe07fffffffffffe0
  | 2, 6 => 0xffffffffffffffff1ffcfff1ffe7998e7be67f89a00000000000003fffffffffffffffffffffff8001fffc007ff81c07fff001ffff840ffffffffffffffffe0fcfffffce0180078061f81801801e0e081e33fffffffffffffe0060038c07081e003807807e200e00e0039807a0
  | 2, 7 => 0xfff03f3ffff0f3ffe000fffe0007fffffffffffffffff807fffff83ffffff0f0fc3cffffffc0000001ffffffffffe1e7fffffffffff9cffffffc30000c3ffffffe021c087ff81f9ffff87807807e7e18fe73ffffff0cc0000fffffff8ca0001ffffff87e7fdf7fffffffe73fde
  | 2, 8 => 0x1ffffffffffffffffffffc653852
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 109 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 109 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 321 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 321 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 321 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 321 then wireAt i else 0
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
  | 6 => 61
  | 7 => 502
  | 8 => 558
  | 9 => 22
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0xff82f27efde6491cf813ba49f3284a41eb10593ee9d0f7d4dd31576adc3019c2d6e7857ed0cf9dbcc38cd77bc332a38bbc0efdddbb4b1823b913c502b8abb5cbb445d7e4ae8f8f77a8d47122a6575f62a038174b96bb5755965048c59476ea1390952a70904e4e458c785ef789997383858214c67fc6f6717e33f6857dd29ccc79cd74b16718baaf55f1f0d7549fe92f501b15a74e6030b04d9e03e74d94b7174d1def834c68bc323aa4939237dbcef534e9753d344cc89e32b5acb22d87ab322c96b1b02bec23982a199ff02964e0a22841108f270d9af61f1a01241c4d09ff12ba51b41063ffc60cff335f0755712d0425aabe
  | 7, 0 => 0x21a82379210621ad200418631ff62ddd1ee4e95a1ecc99401ec7629f1e107f421df8bd821d6545191caf01861c3b05ca1c1b4f211bf5e1041b81a0291a8af6b419f6988818a9740017e67a60166030cc165ad6cc157177511339c75f12a9999b127e36851244e0e21242b86c1217d218120d0f3e118dea88114ef78111279cb410fcc8a60fb609380eccf1400ea666300d6fc8200d69f8b30d1d99450c51f0e90bfe39940b9a2f320b93d92c0b0790860a8cae4609d580e209bd3968097cea9c0977b66d08a4efb707b4a9cb076010980754c3170653c13a0628d9b004bc78390466bdd00458b3a303ef249a02701887026c8328012c01f600ddacaa00635adc
  | 7, 1 => 0x403c2c19400921b23f73813a3f2e2fdc3ea76fab3e820acf3e5784fc3e1b6f9e3e1a552c3dab0aa53d5c3d6f3bdf2d313bdb4f3c397d0e0e395d73d238876ce538452399350afef934b36ef2349c32e3341521d833a87e5b33a2557d32cc4e903277e6c131e4c37630be633530004b782f91b0f82dda6e3f2c8ff57a2c73488b2c211c172c0bc31d2ba14e5f2b8c9e672b146c892ae907422a53970329e3487529c4d5712977411828a985ec28a63d6f2891e9e22871bbbb279bda7727953eed26fa2f5826c263c0265d76572650a4c8260dfeb82604191425018efc24c04e9a24b2ba8124a340dd23fad32f23bc22c3231f235d231151c222ee6797224177ba
  | 7, 2 => 0x62fb681962636f97613ae8b160c1d61d60927ba85feac0205fd6b6d05fab0ed95f9523c05f722f0b5ee1b02f5e0501665d2039a05bcfa0de5b3d70d55b2d16d85af6fac45aa9b1995aa7cd8a5a25d2055a206e6359ff024159927b0c5857deec5819090b575e4174573837f35717cb635522da2d549072755465500e534e456d532dee8452ffcd5b52c2d72051cf371f5105921750be1b86508cb812505711a44fd24aa64f7f80cb4ebea1d94e04f6154cba1ea64c30b8a94bd606374bb74f5d4b74e1084abd17144a63f78148a7e7ea483e998a46a86dbe462b4d6945ec0c4144e23270449cab7f446036eb4349625441cb042041ba6c904103030f40547923
  | 7, 3 => 0x8698f625862db45185c6b465855ff92584da7792848f9194847892e4846045eb840328a083273451831cc3928278ac3382649a2081ab1ba080b06233809218de803527297f770f6c7ebd748f7e09bf007d6c15fc7b97e00b7b33ed937a78805a7a3bd33578d1c25a78cdfabd78ac543d786ac26e7827639378273e6277d0a06477b1e1af763ef7ec75275c0974a9210e737a60f972c706b5725fc88b722e46e5715367b170bc95de708539496ec382776dee6d9f6dde0fed6d416b106d069cc06cf2899a6cc268496b9213156af397156a5d6d8d69c6793a67864cbb66411bde6629239b65d6f4c064e7d4c5648e1d1963e67dd563e0daa363d7187c63b5e631
  | 7, 4 => 0xa1d88848a1bba7cca13bc272a0c294faa05b11eda02c1f6aa02b5c099f777cdf9f4858649ef5815a9e7e74ea9e7462ac9e724ad99e58e0729df28d6e9d1992669ccc546a9ca4ddc49c4f8db89c1267809c0371299b02a3d69af6d94b9ab5d2bb9a5d01ff9a552cae9a33db0899e8769b99bc5e8a99a96ef699a7df6a994cd34e993a630598d14287987e154597f187de97acbdb1979656a29734bba09613e70b93f5d1c193b4f316930662179236fb1a9236698991b13f58919ee872913362cd9110fd6590faa97290a95c39903084ac8ff38e718e4e7d848e1d882c8c785ef78c5bedf68bdc0dc58ac0a3d98a9595e78a0e8f928907695388c2365687d8f01a
  | 7, 5 => 0xc7e18662c639282cc55a2346c5321e52c50edddbc4843f77c36a7cb0c25b0dedc24e5a2fc18604b2c1609695be4b30a0bda6d551bd816734bd4fc407bc2d3522bba115f6bb0557aabace1b3bb97e3405b89a4bd5b890124bb7bea545b777c4cfb710088cb7032904b68e8f1eb66fe1b0b6595b28b5d2bb44b58c4533b522b484b4e29900b413a0f0b398956eb34f9867b2e65019b2df2d80b2da7db1b26d1c33b17be717b1085c93b0f0de3ab0179cefb0093f9cafd126deafac493faf8218c1af4ca8e9af347a3fae54042aadc0bf04acb714c1ab8d39dca86f5cd3a7a34756a6f7308ba668c145a610798ba4d64457a43b8c30a2d4b0bba25243aca20951b7
  | 7, 6 => 0xe48d0c5be485ba91e3f062c0e3d9d697e243d4c0e211faa6e1e00132e1632a61e0a88dabe0466f40e02ea024e01c9ac7dfdda78adf2f56a6de98d7abdcfc8497db78bcafdb47a8dbdb3caf0fdb38df26dae8fa02da12f315da0c59dbd969bdaed827909cd8046750d755e02bd74b9fccd72631afd5669d3bd4d51b5ed4840f3bd4513b86d43ee6d4d411b917d39c51fed3621b8bd322fe80d17678aed130158dd0e5aa67d0d4425bd0aaf3fad06ee304cef8ea99cee1f6a9ce143b7dce0f6a86cded8847cd97494dcd886acdcd3d5fe9cd310203cc57ed5fcb8040fecb738c44cb192406cb02c748ca351ed0c9f7de49c952a32ec947e251c8e47fdfc848864e
  | 7, 7 => 0xff8b23f4ff39d38cfeaacb72fe3e28e3fde6491cfd9c6aa0fd7dd44cfcef2995fcd3209dfc5978d2fc2df018fbabf493f9d9909ef97b01bbf8718d19f7aedcd5f72cb833f5bee625f48dc47df3e928d1f3730772f3412ecff209b1aff1970a58f1927c23f189779af174b058f14f4c3cf14b4844f1279127f0f817f0f0efa983f0804fb8efe4621aef964aa5ee5c41c7ee587d50eda1b045ecb2d012ecb0f16ceb84bb7beb0b6a65ea653816ea58768ee9e49872e8cc06c2e8bdf12de824142ae80056d4e73c13c8e619fd63e575d4bfe4d3fea7e4a791c3
  | 8, 0 => 0x1a300a0519cec221191da05118d249fc179e92531795e897168f19c1165c071915c9f8f4159d845c153db50e13d5d6711365c6e613172ba712afea60127e084311f56dd811aa665d11984aaf1134d98b1133706110fb98ac102591bf101efc050fd78a7a0fccaf800f3fa5900f0eb80d0ebc67fb0e0815b50dd52f760dcb36fc0d82bce40c773f860c0d30c80b0609310a944c7d0a7c280e0a7b81a90a6e173a0a39349c09362f25090539cd0833f08107a686a907601098074f616d069910f8068a0226053879fc04d9263804c06354046acab2039fa6b5030b9f2e02c99fc802aad2c5029f3d0302364b0c01dbcf0800e490f200e34df100ddf2a3002734cd
  | 8, 1 => 0x38e13390378e462f37839df3375cae673688c79736749073365182c535758c3a353ad8eb351f28e734f24128340a2dc332b0539f32a656e63229dfa7321af59831cd2cc231a908833194b8c530f8a7682fc98a532ee480802de250752c54b4db2bf00e342be025402b7606152b6edaf12b61d0852adb030f2a709c152a4383fa29c1469029bd37e2299e18fb298a64c9292cd5a028c93b4a279ec66227921455277001772629e4ba2603f20d254a64ef24ebbc0224bbdf592406283b2337f35b22a80dc0224ab5592174613620e76f1520d53b2f20b83af51f598dcd1f1de2f31e57e5a11d80e1ab1d6cc1251cb620801c4f9d401bfa5e071b7a5e6c1afe2ed5
  | 8, 2 => 0x562090c755c2959054faa4b6547a381d53af9a6d536d36bc53166aa95259d3f6524063bc51e8ca485146eedb4fb656414f3dc68f4f23b3f54ee79c974de322984d654bd94d625a1e4d1f0d0a4c197ce34beff0934b8bd0864b7de2204b68370a4a0329c54982a83a493fdda948c49ed048b87995485d335648262bfc47aa8650479eb2bf4751ba5d4732c7a1465f8381465b3de5460f7327451890474506208844df8fea44bce07c43007ac441dca50e41bedf3841a5e61041579f7d4127055141063c87404f1c0b3ff68f7c3f3c68383ef803273e8e344a3d4653de3d421e443cecc7523bef7fd43b7a38d33b26574a3ac240543ab903833a93fdb6394fb8b4
  | 8, 3 => 0x74755ecb7433b9e77432ac4a73f2d574716e180b712eded371246430711983c9709f29e06ffb47d66ff842d26efb5b9c6ee24f846e9f6f316def1a866dc9ac696d7021b16c5c61f96c3fb0cc6c2af9786be59fe46bdfc9916ba28d866b6945db69dfb6346990f250696c7d4d68e0a2f368cac95767c383356731f4e2670c27f9668492776673a3f36633c4bb658d4dec64fe0ced63e0daa3634f8431632cf8986322c2e662e4a82462d2117961ea5a3f619d587e61437d3a611f4c9560e283725faa0f485f4393855f0070025ec4e5225dfdfb1f5cd9d4965ccd19515c4adc025b642e4058d9d4175843cc14583b584c57071c3856cab36256bc14ea562eb611
  | 8, 4 => 0x8cf5db518ca08ee28c564a1f8c3337a98b44b64e8b313f378af104c38abc432d8a80765f8a74a4cd8a5b384a8a31c0758978759b891d8b73878f7c00878bfb7786fa61e78677b9c985d2e5c484bd3283847d64f584515c6283f51b858335bccb81cb3c7180f84f0980df7e4d80bf2f298065fa4a805cdfa18059a2527fd0a08c7f4e6f717f3218677ddf8e827d7af2fe7d5434c97cd1c3137c5139427bf5a68f7b9742f07b71e4607b4b0c7d7b0410d47a915ed17a7d51517a73dcc57a72d59579eed83c79eac4a478cdfabd78bbf1df78b37b6278a399947761408c77039448769239d87656ba3b75a338447588bd35758352767546e97a74c2d76b74c128e3
  | 8, 5 => 0xadfd6214adb40031accc7517ac905a35ac0707d9ac03c689abf439c8ab8dad2daa8f5ebaa9167427a8d2b317a8c21fe0a87d0737a854886da8249728a7b45779a77df1eca75b7a56a7451c10a7325707a6c36e48a641cd3da6132c8fa5fc1e2aa3bc95ada390573ea2856c09a1f93924a0953c5ea0580e3a9fe86e8d9fa8003b9f7083209ea809f79e7fde839d88b8ae9d7dd3be9d74f3089d5ec7469d058f449c2db8489b2729919af4a6149a74c3bf9953801d98a02c33984cf6ba983b62c4973ed5bb971576b395a5e4029575775e93ed392e92e93b1e924c0e44916cbbed90bdf752904481bd8ed83cbc8eb3789d8dbb17a38d8d8c8c8d7050208d2c9283
  | 8, 6 => 0xc93813c2c8f62405c8056c20c7b2b977c78ef939c74fc98cc749d4ecc6d80480c6961c3bc647bb61c5d12534c5abd254c577fa23c423cc4ac401c7bcc397ce49c35c2706c31a71ffc28895cfc25b793ec24a4dcbc23db30dc2054b3fc1c961a3c1a17268c1162fb5c0b1d38bbf932072bf6f06c6bf153675beaa9bedbe9151c1be46a967be3cff8dbe309d07bdd5bfcebdb80d55bd9dfabbbd65de7abcb2b5c1bca76cc7bc493651bbec2fc5bbe65413ba84f501ba6a3759ba5dd02cba15e17db969bc70b917cd8fb8d96746b87c35b6b7fcef00b624cd16b5f3d32ab4cd11d0b3a73663b36f1e86b1b9b89cb1835a13b0ba412eafe6373aafa9f389ae7733f6
  | 8, 7 => 0xe816f027e7b46f4be7484ecae646e807e5b9d19ce5af2f94e548998ee4f1973be3e7eb29e2b31bb3e26d1c3ae1daa23be1c2d238e052c65fdfe85ed1dfdc66f4dedce255de19c3cdde08c5addde4342cdd75a262dd4e61d9dc69614cdaa5403eda67c8b7da5a1057da3e4308d9ce1a0cd8a178c2d89d82d7d85ec19bd83ae811d6a54b75d64c5e49d63dc9fbd56e1b5dd4faffb6d4c82989d4950c5cd4029aa7d3803890d3261dd9d3019eb3d2ef3c3dd2e7ae7fd2cc32a8d170931fd12c9509d0a58c92cf476480cf2bfc21cee4c0d7ce24560ecdfdc547cddad769cd75390ecd087d4bcbed43b8cb56f0a8cb4cccc0cad798a1caada87dca75c846ca247a61
  | 8, 8 => 0xff4ee851fe02d276fb7f6cb6faea3f8cfa8ae9a3f9cf5244f93689f3f8213c27f7e6f7f4f7022c30f6b1a46cf589f083f52384d6f4ea3e47f4d53b27f4a87c20f3481209f2d2750bf14b4844f110d2ecf0fd7c3cf0cb414af0ca0198f0c94cbff09436cef00f0daaefced22eeee74714eed3e918ee43f5cfee40ed3bedaeb856ed407379ec49cb77ec02065ceb937f53eb6ceaeaeacb8008eabf0ec8e9c55343e9c11186e9b0e5b2e9ac4e8ae955a311e90c618ae8ed1c5b
  | 9, 0 => 0xf98822def7e6f7f4d292fa8ecbc2a3a1c2f82f95be137c31b2f317faa31aba40a11191f49222e7707b9511f56aa6156163e0daa35c4f4d0e586cdc5d475dbbe83dd5d1c119d9378515d5932113753dcd0f8bd8ba0542e9eb
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 6, 0 => 0x298051010000053040fa8c098860000350d520200000a6081a7041100c0000001902020242094300002126a101000d401880988c418a600000014c1030000064080800d4048808006a00c404003500a2024a18284180750c1300c0108209286001a4209430000000a60818001a3508080000118203c4324c83000000ca61010014c25480800429a840494039083000000064080a5006420c0000002982071825095300
  | 6, 1 => 0x8c101001a864101210d8214c00000029820600000c810100000a608190508250c0000031a840400350d5202001a84a9010000032040400649a8404c4620c530000000a608180000320404000d1a840402420943004a01c8418025006420c00006a014404000694c202e219264180000d40488080000190202003500a2020d2104a1800000e350809086c10a600000494c202
  | 7, 0 => 0x148210000041100800000121040000464d420000004071000000000000c0001208400000380620000232051000000000000800030144000000000001001b02a900000003504080000000006002604120000000000010000000000c000100c400000000000200000000010000000000800002982060000000000000006a0810019432480000000000040046406200002104a1000000000000400000000000042094200
  | 7, 1 => 0x18000000000c0000000004002048020000000a60818000000000c0000000002000000000200000a608100108250800006a9a840000324c82000001c091000000004840800000000060000000003000000000080194214800000000000400018122000000000000801190508000000000006000000000300000000018010825080000001a820400620c52000001c031000000000000c00070144000000000001
  | 7, 2 => 0x4091000004103880000000000080065041200002104a100000000000040000000004000000e10200000000018000e4208000000024204000000a1020018205100000164208000000000006002510820000000090810001641080000000000060010406200003086490000000018408000000000600000d4102001820110000000000008000b208400000190820000000000008000000000400000142040000000003
  | 7, 3 => 0x3100b1000000000000c00ca10240000000d4102000000000100000350408000b182400000014c1030000c841000000000000800840144000006894200000006a08100002420800000002420400048d42020032a051000000000000400629884000000000001000000000200000000010000001420400028d4202002104a100000944208000001024400000281220000000000010000035040800000000060041094200
  | 7, 4 => 0x8000000000400000000060000000002000006a081001843248000000000008000000000300000000018000035040800ca08240000000000010000000001000000000080000000002000000000200000000010004104880000001a820400000000040000000000800580488000000000002000000000100000070810000000000000010144000000000003001084a10000000000008000000c2040000000003
  | 7, 5 => 0x800842148000000000006006540a200000006a081000d8104800000112840000000d41020023205100001943148000000000002000580a20000000a608100000000004000b0144000036440200000000708100000000010000002c20400058022000001c4a100001190188000000000004006510920000082841000001600880000c422a4000000006102001084a1000000000000400031284000036085200
  | 7, 6 => 0x18000003840800841284000000000003000000000100094420800000000c204002605520000000000008000005840800001a82040025012200000006a0810000000000c000721040000304d4200000000b0810009804880000072084000005015200000000000080000000010000321040000000000030001c0310000006410800006098040000420942000000000002000000000000000000004002500a200
  | 7, 7 => 0x18010825080000001a820400000d41020000c0910000000038408000002420400000000000000000001800c1038800006c0824000000000004000000000180000000004000000c20400620c520000000000010000a410800000001420400104402000018203100000024108000000000006004640a200002104a10000094048800000000000400000d410200000a60810000000000400000000080026041200
  | 7, 8 => 0x403100000c130080000001a82040003908200000000000000094254800000000000400000d4102002320310000000350408000019020200000000030000c84100000000384080000000006000000000100000000010000002840800001a820400604c42000032840900000d4038808006a1aa40400000d41020000000002001950288000000298206000381220000000000018018131080000209284000000000003
  | 7, 9 => 0x1820910000000000008002088040000320c120000000000018011935080000000000040000012102000006a081000020388000000298204000000000300000a60818000000000800ca814400000180a20000000a60818000000000c00000000040036055200000000000100098104800000000000600000d410200000a6081000000584080020a08400000000000000000050810000000000c00001a82040062016200
  | 7, 10 => 0x328609000000000000c000102440000000000030000000001800160188000001014400000014c10300102401000000035040800000000060005806200000006a0810000002840800000000080000000004000006a081000c1420800008c80c40000324c8200000006a0810000035040800420824000000000001002320a100000000000040000000004000000000200000000018000e02880000002982060000000001
  | 7, 11 => 0xa6081000c531080000000000040000000002001906a1010000000000c004a2104000000000003000006a0810000a048800000001c204000389420000004091000000001840800002982060000000001002104a10000000350408000000000600000000040002c07100000062508000084128400000180a20000000000018000000000c000d1a840400000d410200000000008001603880000000242040016012200
  | 7, 12 => 0xc821000000000000c0000000006000000000100182601000000000000c0020814400000000000300328849000000004840800000000060000000003000000b08100108028800000001c204004640a20000000640808004100880000000000060005806200000006a0810000000000c000000000600420942000000005081000024208000000000006004209420000000050810000000000800002982060041094200
  | 7, 13 => 0x10000003840800000000060000016102003086490000194104800000b21040000000d4102001302a90000118104800000000c2040000000003001824a100000000000040000000002002501220000000000018000000000c004c02440000000d41020000003081000063508080007208400000000a102000344a1000018131080000002982040005812200000000b0810000000000c00841284000005812200
  | 7, 14 => 0x1000d81048000000014204006540a200002104a100000c1410800000000000400650c1200001084a1000000000000000ca192400000000000300000a608180055150800000001c2040000000004001b2201000000000000c008c80c4000000000001000000708100108250800008401440000650c1200003108a9000000035040800000000060005841200000000000080000000004006c10a4000005908200
  | 7, 15 => 0x4a014400000000000400302621000000000000c00001a8204000000000100328429000000000000000000000040000012102000006a0810000225080000ca18a400000000000100000000010000e01880000000000080000000003000000b081000842148000000000004000008c101
  | 8, 0 => 0x30800000005840000000000080000012102000000000080000000004000001c200000001610000000010800000000000800000000040000000004000000b080000000000080000004200000000e10000000050800000000000000000000080000006100000006a08100000000008000019020000000d41020000001080000004044000000000004000000e100000000000000000000000000000c2000000000002
  | 8, 1 => 0x1000000000040000000002000000e100000000000180000000010000001c204000000000200000000018000000000800000a82000000000002000000000100000018400000000c20400000951000000000002000000284000000000002000000000300000000010000000000800001a820400000941000000080880000000000100000000008000000e10000000000020000000000800000000000000002100
  | 8, 2 => 0x708000000100400000000000200000000000000009080000000000040000000004000010d100000000b08000000028400000002c2040000012100000000000000000350408000000c20000000000040000000001000000084000000000006000000000200000000018000025040000000142000000000002000004a0800000041040000000000060000084100000000b08000000350400000000420000000c1100
  | 8, 3 => 0x20080000000000100000024200000000000000000840800000000000000000000060000000000000000000000000058400000000000400000161000000000001000004204000000208200000000e10000000000000000030040000000822000000000002000008208000000414400000000000600000161020000000001000004104000000192200000000000100000000018000035440000000242000000015100
  | 8, 4 => 0x308100000000010000000000800000141000000084080000001544000000000000000000000400000840800000000000000000000060000000002000000000080000000008000000000200000000040000000000000000384000000000004000000000100000000000000000000c0000000008000000a100000000000200000058400000000000200000d410000000408800000000000c000000c2000000000002
  | 8, 5 => 0x100000300400000000c204000000a10000000070800000000000400000000040000000002000006a08100000000004000001c20000000c810000000070800000021440000001822000000000003000000000100000350408000001c2040000041100000002a88000000018400000001c2040000000004000000000180000018400000000c2040000000002000004a0800000000000c000000000600000d5100
  | 8, 6 => 0x308000000000000000000000400000021000000000000000000000000000128200000000210000000050800000005840800001822000000000004000000000100000058408000001c20000000000000000062080000000084000000024200000010d100000000000180000000008000001c20400000000020000003080000000384080000000002000000610000000010800000000000400000000060000115100
  | 8, 7 => 0x18000001840000000000060000109100000004008000000000004000002420400001011000000003081000000000080000024200000009410000000640800000005840800000242000000000002000000708100000420400000001c20000000151000000000000800002104000000000002000000a102000004008000000018408000001420000000000030000000000800003244000000128200000000a100
  | 8, 8 => 0x1000000584000000000000000000000400000840800000005840000000282000000000002000000000100000000004000021020000000061000000000001800000000080000000002000000a100000000708000000424400000000000400000000020000001080000004104000000000004000010510000000000020000000000c000012a200000009410000000000000000000000c00000282000000104100
  | 8, 9 => 0x8000000000800000000000000104100000004008000000000008000002420000000c510000000000008000035040000001a82040000000003000006088000000314400000022a200000000000400000820800000025040000000000020000000002000000000000000000000000000000800000161020000000001800002544000000000004000000e100000004a0800000000000800001022000000012100
  | 8, 10 => 0x90800000000001000000000060000000004000000000100000000008000020a200000009410000000000020000000000c000001c2040000000002000000000100000048400000021020000000000020000000001800000184080000000008000000a1000000000001000000000000000000004000000a1000000001080000000584000000000008000010d10000000000020000000840000000000040000108100
  | 8, 11 => 0x4a0800000002840800002102000000006100000000108000000028400000012820000000c9100000000000100000000004000000000400000000020000000001800000584000000004200000001210200000620800000010040000000000040000016100000002a08000000150400000002420400001081000000000000800000000100000000006000000a10200000070800000002840800000822000000000002
  | 8, 12 => 0x3080000000284000000190200000009410000000070800000021440000002082000000084100000000000100000000008000000000200000061000000000000800001544000000004200000000000200000000010000043440000000000080000000004000000308000000354400000000c200000000000200000000010000004840800000000060000000002000000b0810000002840000001082000000104100
  | 8, 13 => 0x180000250400000002420400000000040000005081000000000080000000002000000000200000000000000000000800000000060000016100000000000100000204400000001c2000000000002000006088000000104400000000000400000000010000005081000000000100000000006000001610000000070800000000000c0000000002000000000400000820800000042040000000000000000000002
  | 8, 14 => 0x4a08000000000008000019220000000000020000000000000000000080000000006000001610000000000020000025040000000000040000000003000000000080000000010000000000200000000040000000000800004104000000014200000000000200000620800000000000800001a820400000161000000001080000000000080000000002000000210000000000000000005840000000000060000000001
  | 8, 15 => 0x82080000004544000000180200000000610000000050800000000000800000000060000016100000000000180000048400000021220000000021000000000001000000484000000100200000000000200000000010000010440000001282000000000001000004a0800000000000800000242000000015100000008208000000210400000000c200000000000000000000000000000000800000000080000101100
  | 8, 16 => 0x28400000000000800000021000000000001000000000000000188200000000000100000000018000000840000000000020000108100000000508100000410400000010220000000000030000000000800004204000000000008000001210000000070800000000001000000000040000014100000006a08100000420400000000c20000000000010000000001800002144000000014200000000a100
  | 8, 17 => 0x800000d4100000000b0800000000000400000000080000000004000006288000000000008000002420000000000030000005080000000484080000210200000000e100
  | 9, 0 => 0x400000000020000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000200000000000000000000000000000000000000002
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 11 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_126 roots_126 9 s ws hint
  | 1 => checkCutEntry dom_111 roots_111 7 s ws hint
  | 2 => checkCutEntry dom_95 roots_95 8 s ws hint
  | 3 => checkCutEntry dom_63 roots_63 7 s ws hint
  | 4 => checkCutEntry dom_125 roots_125 7 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_126 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_111 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_95 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_63 _ hc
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
private theorem z6_48 : ∀ i, 48 ≤ i → i < 64 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_64 : ∀ i, 64 ≤ i → i < 80 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_80 : ∀ i, 80 ≤ i → i < 96 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 80 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_96 : ∀ i, 96 ≤ i → i < 100 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 4 96 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 100 → Z 6 i = true := (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split (range_split z6_48 z6_64) (range_split z6_80 z6_96)))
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
private theorem z7_640 : ∀ i, 640 ≤ i → i < 642 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 2 640 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 642 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 (range_split z7_48 z7_64))) (range_split (range_split z7_80 z7_96) (range_split z7_112 (range_split z7_128 z7_144)))) (range_split (range_split (range_split z7_160 z7_176) (range_split z7_192 (range_split z7_208 z7_224))) (range_split (range_split z7_240 z7_256) (range_split z7_272 (range_split z7_288 z7_304))))) (range_split (range_split (range_split (range_split z7_320 z7_336) (range_split z7_352 (range_split z7_368 z7_384))) (range_split (range_split z7_400 z7_416) (range_split z7_432 (range_split z7_448 z7_464)))) (range_split (range_split (range_split z7_480 z7_496) (range_split z7_512 (range_split z7_528 z7_544))) (range_split (range_split z7_560 (range_split z7_576 z7_592)) (range_split z7_608 (range_split z7_624 z7_640))))))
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
private theorem z8_496 : ∀ i, 496 ≤ i → i < 502 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 6 496 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 502 → Z 8 i = true := (range_split (range_split (range_split (range_split (range_split z8_0 z8_16) (range_split z8_32 z8_48)) (range_split (range_split z8_64 z8_80) (range_split z8_96 z8_112))) (range_split (range_split (range_split z8_128 z8_144) (range_split z8_160 z8_176)) (range_split (range_split z8_192 z8_208) (range_split z8_224 z8_240)))) (range_split (range_split (range_split (range_split z8_256 z8_272) (range_split z8_288 z8_304)) (range_split (range_split z8_320 z8_336) (range_split z8_352 z8_368))) (range_split (range_split (range_split z8_384 z8_400) (range_split z8_416 z8_432)) (range_split (range_split z8_448 z8_464) (range_split z8_480 z8_496)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 32 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_32 : ∀ i, 32 ≤ i → i < 39 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 7 32 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 39 → Z 9 i = true := (range_split z9_0 (range_split z9_16 z9_32))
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

def target (x : Fin 7 → Bool) : Bool := (4439565220099735883161225860656625527 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 4]⟩, ⟨.or, [7, 1]⟩, ⟨.and, [8, 6]⟩, ⟨.and, [2, 5]⟩, ⟨.or, [9, 10]⟩, ⟨.and, [11, 3]⟩, ⟨.and, [0, 8]⟩, ⟨.or, [2, 4]⟩, ⟨.and, [14, 12]⟩, ⟨.or, [15, 13]⟩, ⟨.not, [16]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_95890__k11_aux

theorem PEqualNP.Outside.V_meta_95890__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (4439565220099735883161225860656625527 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (4439565220099735883161225860656625527 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_95890__k11_aux.upper, PEqualNP.Outside.V_meta_95890__k11_aux.lower⟩
