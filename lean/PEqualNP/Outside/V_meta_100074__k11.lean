import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_100074__k11_aux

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

def dom_93 : Nat := 0x333333330000000033333333
def goal_93 : Nat := 0xfaaaf000faaaf000f0000000f0000000faaaf000faaaf000f0000000f0000000
def roots_93 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_94 : Nat := 0x555555550000000055555555
def goal_94 : Nat := 0xfc00f000fc00f000f0000000f0000000fc00f000fc00f000f0000000f0000000
def roots_94 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_115 : Nat := 0xf000f000f000f000f000f000f000f
def goal_115 : Nat := 0xffffffffaaaa0000cccc000000000000ffffffffaaaa0000cccc000000000000
def roots_115 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_122 : Nat := 0x5050505050505050505050505050505
def goal_122 : Nat := 0xffffffffcc000000cccc000000000000ffffffffcc000000cccc000000000000
def roots_122 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_95 : Nat := 0xffffffff00000000ffffffff
def goal_95 : Nat := 0xfeaaf000feaaf000f0000000f0000000feaaf000feaaf000f0000000f0000000
def roots_95 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_123 : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
def goal_123 : Nat := 0xffffffffeeaa0000cccc000000000000ffffffffeeaa0000cccc000000000000
def roots_123 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_125 : Nat := 0x33333333333333333333333333333333
def goal_125 : Nat := 0xfffffffffaaaf000f0000000f0000000fffffffffaaaf000f0000000f0000000
def roots_125 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_126 : Nat := 0x55555555555555555555555555555555
def goal_126 : Nat := 0xfffffffffc00f000fccc0000f0000000fffffffffc00f000fccc0000f0000000
def roots_126 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xfffffffffeaaf000fccc0000f0000000fffffffffeaaf000fccc0000f0000000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_93
def pairsG : List (Nat × Nat) := [(12, 28), (12, 76), (13, 29), (13, 77), (17, 81), (20, 28), (21, 29), (21, 85), (24, 28), (25, 29), (25, 89), (65, 81), (68, 76), (69, 77), (69, 85), (72, 76), (73, 77), (73, 89), (80, 81), (84, 85), (84, 92), (88, 89), (88, 92)]
def r1sG : List Nat := [12, 12, 13, 13, 17, 20, 21, 21, 24, 25, 25, 65, 68, 69, 69, 72, 73, 73, 80, 84, 84, 88, 88]
def r2sG : List Nat := [28, 76, 29, 77, 81, 28, 29, 85, 28, 29, 89, 81, 76, 77, 85, 76, 77, 89, 81, 85, 92, 89, 92]
def mpG : Nat := 0x7fffff
def pool6G : List Nat := [23146741713948, 75922494528588, 27544855333916]
def xsM : List Nat := roots_93.map (· &&& dom_93)
def goalM : Nat := goal_93 &&& dom_93
def NN : Nat → Nat
  | 4 => 1
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x8fe6c3a2
  | 5, 0 => 0xdcc6ccf1
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcc00cc0000000000cc00cc0303030300000000030303030cccc000000000000cccc00030003000000000003000300088888888000000008888888b33333330000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x6884
  | 5, 0, 0 => 0x3b085
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 16
  | 5 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 94 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x31c3879870eff80fe000003c1b76e7ff800
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x39dbb7d9f3effc9feb46cdbd7b76e7ffc9a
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_93 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_93 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffff0000ffff00000000000000000000ffff0000ffff0000, 48)], [(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)], [(0xffff0000ffff00000000000000000000ffff0000ffff0000, 48), (0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_93 == dom_93) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_93 goalM u ys) : RunD dom_93 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_93 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_93 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_93 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_93 roots_93 goal_93 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_93 goal_93 := by
    have h0 : isConstB dom_93 goal_93 = false := by decide +kernel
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

end S_93

theorem low_93 : Lower dom_93 roots_93 goal_93 6 := S_93.noCircuit

namespace S_94
def pairsG : List (Nat × Nat) := [(12, 28), (12, 76), (14, 30), (14, 78), (20, 28), (22, 30), (24, 28), (26, 30), (26, 90), (68, 76), (70, 78), (72, 76), (74, 78), (74, 90), (82, 90), (84, 92), (86, 94), (88, 90), (88, 92)]
def r1sG : List Nat := [12, 12, 14, 14, 20, 22, 24, 26, 26, 68, 70, 72, 74, 74, 82, 84, 86, 88, 88]
def r2sG : List Nat := [28, 76, 30, 78, 28, 30, 28, 30, 90, 76, 78, 76, 78, 90, 90, 92, 94, 90, 92]
def mpG : Nat := 0x7ffff
def pool6G : List Nat := [28648679296028, 81424432110668]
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
  | 0, 0 => 0x7c1f0c739e618fcbad67fe00
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x7e1f5fffff67bfdbad67ff0a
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

namespace S_115
def pairsG : List (Nat × Nat) := [(17, 81), (18, 50), (19, 51), (19, 83), (32, 96), (33, 97), (34, 50), (34, 98), (35, 51), (35, 99), (48, 50), (48, 112), (49, 51), (49, 113), (64, 96), (65, 81), (65, 97), (66, 98), (67, 83), (67, 99), (80, 81), (80, 112), (82, 83), (82, 114)]
def r1sG : List Nat := [17, 18, 19, 19, 32, 33, 34, 34, 35, 35, 48, 48, 49, 49, 64, 65, 65, 66, 67, 67, 80, 80, 82, 82]
def r2sG : List Nat := [81, 50, 51, 83, 96, 97, 50, 98, 51, 99, 50, 112, 51, 113, 96, 81, 97, 98, 83, 99, 81, 112, 83, 114]
def mpG : Nat := 0xffffff
def pool6G : List Nat := [73817927004768, 38565640757298, 73749473943633]
def xsM : List Nat := roots_115.map (· &&& dom_115)
def goalM : Nat := goal_115 &&& dom_115
def NN : Nat → Nat
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x3e6b0387
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf000f00000000000f000f00000000f0000000f0000000f0000000f0000c000c000c000c000c000c000c000ca000a000a000a000a000a000a000af000f000f000f0000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x46885
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 116 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3ff0f03c0fce03ce0db32dffc000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xab7ff6f4bd4fce17ce5db32dffeab9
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_115 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_115 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffffffff000000000000000000000000ffffffff00000000, 32), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_115 == dom_115) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_115 goalM u ys) : RunD dom_115 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_115 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_115 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_115 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_115 roots_115 goal_115 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_115 goal_115 := by
    have h0 : isConstB dom_115 goal_115 = false := by decide +kernel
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

end S_115

theorem low_115 : Lower dom_115 roots_115 goal_115 6 := S_115.noCircuit

namespace S_122
def pairsG : List (Nat × Nat) := [(18, 50), (26, 58), (26, 90), (32, 96), (34, 50), (34, 98), (40, 104), (42, 58), (42, 106), (48, 50), (48, 112), (56, 58), (56, 120), (64, 96), (66, 98), (72, 104), (74, 90), (74, 106), (80, 112), (82, 90), (82, 114), (88, 90), (88, 120)]
def r1sG : List Nat := [18, 26, 26, 32, 34, 34, 40, 42, 42, 48, 48, 56, 56, 64, 66, 72, 74, 74, 80, 82, 82, 88, 88]
def r2sG : List Nat := [50, 58, 90, 96, 50, 98, 104, 58, 106, 50, 112, 58, 120, 96, 98, 104, 90, 106, 112, 90, 114, 90, 120]
def mpG : Nat := 0x7fffff
def pool6G : List Nat := [81544691200608, 46292404953138]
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
  | 0, 0 => 0x3e0f039b41b7003ff18e6718c0003ffe000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3e8f4bbb4bb7adfff7ae6719c854bfff56c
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

def symsG : List (List (Nat × Nat)) := [[(0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14)]]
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

namespace S_95
def pairsG : List (Nat × Nat) := [(12, 28), (12, 76), (13, 29), (13, 77), (14, 30), (14, 78), (15, 31), (15, 79), (17, 81), (19, 83), (20, 28), (21, 29), (21, 85), (22, 30), (23, 31), (23, 87), (24, 28), (25, 29), (25, 89), (26, 30), (26, 90), (27, 31), (27, 91), (65, 81), (67, 83), (68, 76), (69, 77), (69, 85), (70, 78), (71, 79), (71, 87), (72, 76), (73, 77), (73, 89), (74, 78), (74, 90), (75, 79), (75, 91), (80, 81), (82, 83), (82, 90), (84, 85), (84, 92), (86, 87), (86, 94), (88, 89), (88, 90), (88, 92)]
def r1sG : List Nat := [12, 12, 13, 13, 14, 14, 15, 15, 17, 19, 20, 21, 21, 22, 23, 23, 24, 25, 25, 26, 26, 27, 27, 65, 67, 68, 69, 69, 70, 71, 71, 72, 73, 73, 74, 74, 75, 75, 80, 82, 82, 84, 84, 86, 86, 88, 88, 88]
def r2sG : List Nat := [28, 76, 29, 77, 30, 78, 31, 79, 81, 83, 28, 29, 85, 30, 31, 87, 28, 29, 89, 30, 90, 31, 91, 81, 83, 76, 77, 85, 78, 79, 87, 76, 77, 89, 78, 90, 79, 91, 81, 83, 90, 85, 92, 87, 94, 89, 90, 92]
def mpG : Nat := 0xffffffffffff
def pool6G : List Nat := [29752502668316, 94674355297370, 78164366466129, 82528254893132, 15763726225692, 23146775399964]
def xsM : List Nat := roots_95.map (· &&& dom_95)
def goalM : Nat := goal_95 &&& dom_95
def NN : Nat → Nat
  | 5 => 1
  | 6 => 6
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x4f77cb5
  | 6, 0 => 0xec0b32d9c027d5378d68804283d52acc755dd7702045feb6
  | 7, 0 => 0xdc0183aa
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff00ff0000000000ff00ff00cccccccc00000000cccccccc0f0f0f0f000000000f0f0f0fffff000000000000ffff0000fc00fc0000000000fc00fc00f0f0f0f000000000f0f0f0f0aaaaaaaa00000000aaaaaaaaffffffff0000000000000000
  | 0, 1 => 0xffff00000000000000000000fcfcfcfc00000000fcfcfcfcf000f00000000000f000f0000000000000000000ffffffff00ff00ff0000000000ff00ff
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x432105
  | 6, 0, 0 => 0x472610c7047b2106047a6106094726160426180604761506
  | 7, 0, 0 => 0x4726106
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 24
  | 6 => 32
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
  | 0, 0 => 0xe03f807f00ff19bc7178e2f0e1ff81ff0300ffc0007fff00003c007800ff1e007e00fcff00336de6dbccffffff800000
  | 0, 1 => 0xffc0000000001fbc7f78feff0000000000ff0000007fffff1fc07f80ff00
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf53fb67f6cff59bc7178e2f061ea01d40300ffea49ffff55d53db67b6cff9e15fe2bfcff2af36de6dbccffffffd493aa
  | 0, 1 => 0xffea49d49300dfbdff7bfeff9415b62b6cff0000002b6c550ac049809300
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 48 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 48 (i % 8)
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
  | 5 => 1
  | 6 => 7
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0x2b24add2
  | 6, 0 => 0xfe90c564dc0183aa981c673a818b23da2e5a38220c971c4e08bdcc87
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x84100
  | 6, 0 => 0x10000100001000000000000001
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_93 roots_93 6 s ws hint
  | 1 => checkCutEntry dom_94 roots_94 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 20 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_95 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_93 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_94 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_95 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffff0000ffff00000000000000000000ffff0000ffff0000, 48)]]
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
private theorem z6 : ∀ i, 0 ≤ i → i < 6 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 6 0 = true)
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

namespace S_123
def pairsG : List (Nat × Nat) := [(17, 81), (18, 50), (19, 51), (19, 83), (25, 89), (26, 58), (26, 90), (27, 59), (27, 91), (32, 96), (33, 97), (34, 50), (34, 98), (35, 51), (35, 99), (40, 104), (41, 105), (42, 58), (42, 106), (43, 59), (43, 107), (48, 50), (48, 112), (49, 51), (49, 113), (56, 58), (56, 120), (57, 59), (57, 121), (64, 96), (65, 81), (65, 97), (66, 98), (67, 83), (67, 99), (72, 104), (73, 89), (73, 105), (74, 90), (74, 106), (75, 91), (75, 107), (80, 81), (80, 112), (82, 83), (82, 90), (82, 114), (88, 89), (88, 90), (88, 120)]
def r1sG : List Nat := [17, 18, 19, 19, 25, 26, 26, 27, 27, 32, 33, 34, 34, 35, 35, 40, 41, 42, 42, 43, 43, 48, 48, 49, 49, 56, 56, 57, 57, 64, 65, 65, 66, 67, 67, 72, 73, 73, 74, 74, 75, 75, 80, 80, 82, 82, 82, 88, 88, 88]
def r2sG : List Nat := [81, 50, 51, 83, 89, 58, 90, 59, 91, 96, 97, 50, 98, 51, 99, 104, 105, 58, 106, 59, 107, 50, 112, 51, 113, 58, 120, 59, 121, 96, 81, 97, 98, 83, 99, 104, 89, 105, 90, 106, 91, 107, 81, 112, 83, 90, 114, 89, 90, 120]
def mpG : Nat := 0x3ffffffffffff
def pool6G : List Nat := [82648513983072, 62789609218098, 96873948983898, 90345900695602, 81544705429856, 73818061748832, 82580060921937]
def xsM : List Nat := roots_123.map (· &&& dom_123)
def goalM : Nat := goal_123 &&& dom_123
def NN : Nat → Nat
  | 5 => 1
  | 6 => 7
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xc6241639
  | 6, 0 => 0xd717d1f4cd1a0691a8c1c4c7739f5dad569c0c2d5213c5d120203355
  | 7, 0 => 0x60d528e8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0cf000f000f000f000f000f000f000f003030303030303030303030303030303f0f0f0f000000000f0f0f0f00000000f0f00000f0f00000f0f00000f0f0000c0c0c0c0c000c000c0c0c0c0c000c00a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0af0f0f0f0f0f0f0f0000000000000000
  | 0, 1 => 0xf0f0f0f0f0f0f0f0000f0f00000f0f00000f0f00000f0fc0c00000c0c00000c0c00000c0c0000f0f0f0f0a0a0a0a0f0f0f0f0a0a0a0a00000000f0f0f0f000000000f0f0f0ff0f0f0f0f000f000f0f0f0f0f000f00
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x432105
  | 6, 0, 0 => 0xd4367164671c06436b106a436706367190684371064361506
  | 7, 0, 0 => 0x4367106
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
  | 0, 0 => 0x1cf1c0079e7bb83f81e1f81f0e30e3ff86184400001ffffe00ff0007f8007fc03c0001e79e000cdb66659677ffffe0000000
  | 0, 1 => 0x7ffffffc03ffe01ffe001c000000007b80336dfffff9dfffff800007ff83f81ffffff0
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x5cf1c2af9e7bba3f81e1f81f0a30e3d50618464aadbffffea6ff5497fa8a7fd63c50abe79e625cdb66659677fffff555d759
  | 0, 1 => 0x2aa8a29802ada015d6005c5082aa8a7badfbfffffffbf6d54900000567ebfdbffffff6
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 50 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 50 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 14 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 14 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 14 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 14 then wireAt i else 0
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
  | 6 => 9
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0x92d30b51
  | 6, 0 => 0xdf0605d7c4577be3b25c85777dacd9be60d528e8599af9dd41e4e9c03ec86bce2da938d5
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x80100
  | 6, 0 => 0x100000000000000000001000010000100000
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 5 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_122 roots_122 6 s ws hint
  | 1 => checkCutEntry dom_115 roots_115 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 20 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_123 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_122 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_115 _ hc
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

theorem low_125 : Lower dom_125 roots_125 goal_125 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x33333333000000003333333300000000, 64, 96)] (by decide +kernel) (by decide +kernel) low_93

namespace S_126
def pairsG : List (Nat × Nat) := [(12, 28), (12, 76), (14, 30), (14, 78), (18, 50), (20, 28), (22, 30), (22, 54), (24, 28), (26, 30), (26, 58), (26, 90), (32, 96), (34, 50), (34, 98), (36, 100), (38, 54), (38, 102), (40, 104), (42, 58), (42, 106), (44, 60), (44, 108), (46, 62), (46, 110), (48, 50), (48, 112), (52, 54), (52, 60), (52, 116), (56, 58), (56, 60), (56, 120), (64, 96), (66, 98), (68, 76), (68, 100), (70, 78), (70, 102), (72, 76), (72, 104), (74, 78), (74, 90), (74, 106), (80, 112), (82, 90), (82, 114), (84, 92), (84, 116), (86, 94), (86, 118), (88, 90), (88, 92), (88, 120)]
def r1sG : List Nat := [12, 12, 14, 14, 18, 20, 22, 22, 24, 26, 26, 26, 32, 34, 34, 36, 38, 38, 40, 42, 42, 44, 44, 46, 46, 48, 48, 52, 52, 52, 56, 56, 56, 64, 66, 68, 68, 70, 70, 72, 72, 74, 74, 74, 80, 82, 82, 84, 84, 86, 86, 88, 88, 88]
def r2sG : List Nat := [28, 76, 30, 78, 50, 28, 30, 54, 28, 30, 58, 90, 96, 50, 98, 100, 54, 102, 104, 58, 106, 60, 108, 62, 110, 50, 112, 54, 60, 116, 58, 60, 120, 96, 98, 76, 100, 78, 102, 76, 104, 78, 90, 106, 112, 90, 114, 92, 116, 94, 118, 90, 92, 120]
def mpG : Nat := 0x3fffffffffffff
def pool6G : List Nat := [81544691200608, 57545454149682, 28786118249500, 94756442759244, 97127266131034, 81476303216730, 57544413950560, 81561871064140]
def xsM : List Nat := roots_126.map (· &&& dom_126)
def goalM : Nat := goal_126 &&& dom_126
def NN : Nat → Nat
  | 5 => 6
  | 6 => 65
  | 7 => 34
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xbc3a107ba5aa5d3d585027a350fd923d1cd10a30122e58b0
  | 6, 0 => 0xfb022fcefaa842a3f8bc6304f14685faef1d8f74e6641d04e630d416e0379701de441b76d7e219fbd53f521ed3864eabd37497c9cbfd79a1bd6a906fbc2eda11bba866b2b9965a73b05481f6affe837badb1ba19ac59e2bfabe7c392a5fb77a3a419e321a1ca295c941b813090e8d0e189e759d38870eb7678a8109f721a0e6b71ceef96672c3e166554d61060b214fe5de930955badcd7259c88df7556cd20e54a758185204903b51dd7faf49a77cd84900c2cb47d0e34d427ffe9d365b9890313480692f2285752eee3eef2cc3c1982c81549628dd5a3c25e0acf8233de51b20b6c2f51e7f40b41c041e2e175643131640bcab0e146a960b71a2b90794ed70
  | 6, 1 => 0xfdfd1678
  | 7, 0 => 0xfb022fcef1c05751ef1d8f74dd5a9d66d37497c9ce5d6c26c9dcc0d1c4b9451abe7047f6a6db65159f0900429eb586be9ea5623e9629d1cc8ed5037677c76deb743552236b3ea21163fab46e635d6ed160b05f564900c2cb45cf79b544996c48407e18383b20f4e134e3af23313480692faee1db2cdfff61183a16db17d70c3014e06d24112cbf77
  | 8, 0 => 0x14e06d24
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x8888888888888888888888888888888954000001540000015400000154000002222000022220000222200002222000055555555000000005555555500000000aaaa0000aaaa0000aaaa0000aaaa000140014001400140014001400140014002222222222002200222222222200220055555555555555550000000000000000
  | 0, 1 => 0xaaaaaaaaaaaaaaaa44444444444444444444444444444446a802a802a802a802a8000002a80000050505050505050505050505050505050aaaaaaaaaa00aa00000000000000000154015401540154015401540154015402828282828282828282800002828000055550000550000005555000055000000
  | 0, 2 => 0x8888888888880000888888888888000155555555555555555554000155540002aaa80002aaa80000000000000000000444455554444555544445555444455558888888888888888888800008888000001540154015401540154015401540156a802a802a802a80000000000000000000005555000055550000555500005555
  | 0, 3 => 0xaa88aa88aa88aa88aa88aa88aa88aa8910011001100110011001100110011002aaaaaaaaa802a802aaaaaaaaa802a8055555555555555555500550055005500888880808888808088888080888880801414141414141414141414141414141400000002aaaaaaa800000002aaaaaaad5440000554400005544000055440000
  | 0, 4 => 0xa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0aa44440000444400004444000044440000280028002800280028002800280028044444444444444444444444400000000aaaaaa00aaaaaa00aaaaaa00aaaaaa0154014001540140015401400154014002aaaaaaaaaaaaaaaa22200002222000055554444555544445555444455554444
  | 0, 5 => 0xaaaaaaaaaaaaaaaaa0a0a0a0a0a0a0a044455554444555544445555444455556aaaaaaaaaaaaaaaa22222222222222244444444444444440000000000000000a800a800a800a800a800a800a800a80111111001111110011111100111111002a2a00002a2a00002a2a00002a2a000055005500550055005000500050005000
  | 0, 6 => 0x155555555555400015555555555540002aaaaaaaa82828282aaaaaaaa828282855505550555055505550555055505550aaaaa0a0aaaaa0a0aaaaa0a0aaaaa0a151515151515151515151515151515152aaaaaaaa22222222aaaaaaaa222222255555555555555555555555500000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x10d30501440c21cb510a24501442021c0510608501440c20405
  | 6, 0, 0 => 0x40ca30501803c40cc1d2600458a30501800ca1da640600460a307018010328c5c0600f1032821d803c428c1d0600458a307558010328c50060040ca313018010330548060040c21c04580103282140600428c15001803c40ca30e6
  | 6, 0, 1 => 0x4286305018010328c040600f10328c158010388c1c0600330749901840ca321140700480a30501801037cc78060032821d9018028c1d064060040c608701807440c21c0600f10328c1d8010370c1d160040ca31b01800ca30e6406
  | 6, 0, 2 => 0x40ca9c7018010330e48060040ca08e01801031da480600428c39001801033281c0600f0ca307658010828c1c0600428769001801039c7480600328c159018010328c98060040ca1e5018010328e68060040ca324018012318c1c06
  | 6, 0, 3 => 0x40cc1d2018010328c1cb600428c510018010334c1c0600428c1d0018010328cb8060040ca15a018010328cb6c60040eb30701801030874806004307490018010328ca8060040ca30e018010a08740060042a930701801030877806
  | 6, 0, 4 => 0x3c40ca1da6
  | 7, 0, 0 => 0x1160ca30701c48c328c1c0710328c1ce01c03c40ca30761330ca30701c40cac8c1c0710328c1d001f110328c1c07c040ca30701c010328c140610328c1c0b1c40ca30748071037ca30701c40cabcc1c070040ca30701840ca3077807
  | 7, 0, 1 => 0x428c1d001b610328c1c070040ca30e01840ca32d1c070040ca1da018f10328c1c0710328c1c501c40ca18c1c0710370a30701c40ca30701577440ca30701f510328c1c071200ca30701c00ca3076406103d0a30701c40ca3070117
  | 7, 0, 2 => 0x40cc1d201801032821c06
  | 8, 0, 0 => 0x10328c1c06
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 34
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
  | 0, 0 => 0x19b990066dbb7380001c0000f0019800000003b4000001fffff000ffc007f8003fc00000001e0000f003800066db833ffffe00000000
  | 0, 1 => 0x7ffffffff9919bfe649123e03e0700003c007807839e380efe03e000000000380f81c1fc0f0f1e01e0e000038380001fe000f00
  | 0, 2 => 0x198000066dbb43ffffffe000ff0ffc0000000000066ffe01fffedf19b99000003b407f07e3e03f0f0e03e000000000000ffe01fff00f
  | 0, 3 => 0xf9bf9707fdbf7c00e0001980e0ce03e07fffffc3ffffffc1fc0f0f198180060c3b7387f87c61c7f10fffff800003fffe6001c0000fd0
  | 0, 4 => 0x1fc1f8ff8fc3ff99001fe000120e03e0700703c0066e64019b6000fffe07fff03fff80001c1e00f0ffffff800003b43ffe65ff9b6ffc
  | 0, 5 => 0xfffff8e78e03bf99ffffffff12ffffff8066dbb7066e640000000000380007e0383c66e0001980edc1f8000e0003bc380f8001e0000f
  | 0, 6 => 0x3ff001fffffff01e01e7ffffc3bff8ff9f9ff8fefffc1e7ff8e3ffc7ee7c39fbeeff19b997fffffb73ffffffffff000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x39b9912e6dbb73aa401d0a80f653990012a24bb5255957fffff490ffd007faa4bfd5282a891e0036f39b9912e6dbb73fffff2556d80a
  | 0, 1 => 0x36aa49fd71919bb4649123eabea747f03dbd782f8b9e383effffffc955b602baafa9d1fc0f6f5e0be2e78e0fbfff401fea92ff5
  | 0, 2 => 0x39b1112e6dbb53fffffffffffffffd00490002000e6ffe4bdffede39b9912e6dbb70550562e03f090eabea40550202800bfe0156d00a
  | 0, 3 => 0xfbbfb76ffdbffca2e2041980e4cffffffffffffffffffff5fedf6f3999812e2cbb7287d07461c7c106a9aa000002dbfee401daa92ff5
  | 0, 4 => 0x5f4bfaff8fcfff19001b4200121a0b40500703000e6e644b9b6c98fffea7fff4bfffaa6a9d1e80f6ffffffdbf7ffb7bffe65ffbb6ffd
  | 0, 5 => 0xfffffef7df6fbf19bffb576d12bfffffdbf7ffb78e6e64011248086abaa347e03dbce6e204b992edc7f9003eaa4bfd7aafa991f40b6f
  | 0, 6 => 0x3ffd57fffffff5df6fffffffdffffaff9f9ff8fefffdbe7ffaebffdfeefcfbfbefffbdfddffffffb73ffffffffffc9a
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 54 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 54 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 55 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 55 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 55 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 55 then wireAt i else 0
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
  | 6 => 24
  | 7 => 11
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0xf696dadaf1c05751e399ed5fdf64ab5bd67f0802cf097fc5cbfa0de6c9dcc0d1b8444e32b6213bcdae5a0ed7a44baa91995690ca990ca5d28d5c9d228329b9df7829dace77c76deb74da41bc4e0eddc424ddc6891f376cbd14e06d240114de3f
  | 7, 0 => 0xffa47019ce630649caad8994afb03a38a95904f991edaff88a8e20287d9312505f4485972ebb9d3527880699
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 6, 0 => 0x10000100000801000000100000000000000000001000010000000001000000000000001
  | 7, 0 => 0x10000100001000010000000000000000000100000
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_122 roots_122 6 s ws hint
  | 1 => checkCutEntry dom_94 roots_94 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 20 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_126 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_122 _ hc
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
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 6 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 6 0 = true)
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
private theorem z6_64 : ∀ i, 64 ≤ i → i < 65 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 1 64 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 65 → Z 6 i = true := (range_split (range_split z6_0 z6_16) (range_split z6_32 (range_split z6_48 z6_64)))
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
def pairsG : List (Nat × Nat) := [(12, 28), (12, 76), (13, 29), (13, 77), (14, 30), (14, 78), (15, 31), (15, 79), (17, 81), (18, 50), (19, 51), (19, 83), (20, 28), (21, 29), (21, 85), (22, 30), (22, 54), (23, 31), (23, 55), (23, 87), (24, 28), (25, 29), (25, 89), (26, 30), (26, 58), (26, 90), (27, 31), (27, 59), (27, 91), (32, 96), (33, 97), (34, 50), (34, 98), (35, 51), (35, 99), (36, 100), (37, 101), (38, 54), (38, 102), (39, 55), (39, 103), (40, 104), (41, 105), (42, 58), (42, 106), (43, 59), (43, 107), (44, 60), (44, 108), (45, 61), (45, 109), (46, 62), (46, 110), (47, 63), (47, 111), (48, 50), (48, 112), (49, 51), (49, 113), (52, 54), (52, 60), (52, 116), (53, 55), (53, 61), (53, 117), (56, 58), (56, 60), (56, 120), (57, 59), (57, 61), (57, 121), (64, 96), (65, 81), (65, 97), (66, 98), (67, 83), (67, 99), (68, 76), (68, 100), (69, 77), (69, 85), (69, 101), (70, 78), (70, 102), (71, 79), (71, 87), (71, 103), (72, 76), (72, 104), (73, 77), (73, 89), (73, 105), (74, 78), (74, 90), (74, 106), (75, 79), (75, 91), (75, 107), (80, 81), (80, 112), (82, 83), (82, 90), (82, 114), (84, 85), (84, 92), (84, 116), (86, 87), (86, 94), (86, 118), (88, 89), (88, 90), (88, 92), (88, 120)]
def r1sG : List Nat := [12, 12, 13, 13, 14, 14, 15, 15, 17, 18, 19, 19, 20, 21, 21, 22, 22, 23, 23, 23, 24, 25, 25, 26, 26, 26, 27, 27, 27, 32, 33, 34, 34, 35, 35, 36, 37, 38, 38, 39, 39, 40, 41, 42, 42, 43, 43, 44, 44, 45, 45, 46, 46, 47, 47, 48, 48, 49, 49, 52, 52, 52, 53, 53, 53, 56, 56, 56, 57, 57, 57, 64, 65, 65, 66, 67, 67, 68, 68, 69, 69, 69, 70, 70, 71, 71, 71, 72, 72, 73, 73, 73, 74, 74, 74, 75, 75, 75, 80, 80, 82, 82, 82, 84, 84, 84, 86, 86, 86, 88, 88, 88, 88]
def r2sG : List Nat := [28, 76, 29, 77, 30, 78, 31, 79, 81, 50, 51, 83, 28, 29, 85, 30, 54, 31, 55, 87, 28, 29, 89, 30, 58, 90, 31, 59, 91, 96, 97, 50, 98, 51, 99, 100, 101, 54, 102, 55, 103, 104, 105, 58, 106, 59, 107, 60, 108, 61, 109, 62, 110, 63, 111, 50, 112, 51, 113, 54, 60, 116, 55, 61, 117, 58, 60, 120, 59, 61, 121, 96, 81, 97, 98, 83, 99, 76, 100, 77, 85, 101, 78, 102, 79, 87, 103, 76, 104, 77, 89, 105, 78, 90, 106, 79, 91, 107, 81, 112, 83, 90, 114, 85, 92, 116, 87, 94, 118, 89, 90, 92, 120]
def mpG : Nat := 0x1ffffffffffffffffffffffffffff
def pool6G : List Nat := [29889941556252, 62789609218098, 78293350036064, 97127282908250, 42151198282080, 82666193707084, 23146775399964, 78164901650513, 25491827417138, 57545454153778, 78268080087116, 76059967173216, 94674355297370, 28786134176028, 82665693846604, 78267647930976, 25491827674140, 78164900208721, 62875289996828]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 6 => 30
  | 7 => 447
  | 8 => 391
  | 9 => 34
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 6, 0 => 0xfc1c3412fb82b464f5d78a13e704dad0e5c28fe9e20b6607db773407c11ed75ab96108cfb62370d5b1c0277192148725890e09fe80f50a1c7d265a67789afcba6578b958526ac1b14f1f152f458ef262452fdecc3701c3712c3b90102a58606826db155c100619e607cf1a4704ebdb6803eb20ac00bf430d
  | 7, 0 => 0x24115f1d23daaaca229214d42277646120a799122037593c1fdc4e6f1d2d173c1c9de1971c5b2ca51aefe2661a8af6b41a66daef185335d217f36915179f56e0175e0d31165ad6cc15c96317158ea45c14ea93a513cca60e12a4adf7115dfbf910d0e741107ee1450f7b6c2c0ece68190e6fa2b50e150fb00d903e330c451f2e0bfe21200bb16cc90b4e86960b37ca880ac3c2f00a35e04f0a0e1886098f4acd097a66210891d3ec084e67f807dca6b80702ce9706e6a5af06d8467d0679547205f64e7405b0d54a0593684105566afd05382aab05356f3f052a474c04a13fd50356ee200217f6ea01db182601d9bbc601b41d4201adefc00169a9a500c21074
  | 7, 1 => 0x4784e905472c79c24634331745ea104045e9d92944e4184544c5664a436df6ca434e2aa4428bfec1425f5adc4149e63540d2088b4080d437406732c94019330d3fec9e6d3f8ec7693f0028873ed3e4373e43a00d3dff59f23df1af803de22c653d6d90453d45f12b3cabcc2d3af7f12a36b1bf2b35fff72034dc0e59347ab70e3315346132bdc416328181fc327dfa0531bf4deb30c187482f3605002ea2529b2cc663a72c7c29332c5170532c4f33532beec9102b895bc02b3f4dca2adb17f52abb391d2aaf75172a6230c02a23f4e029c92c4f28e734462839bed8274327e32738bc492647d3f2259602d1251ff9a024a7126b249ed59224940333245a8f77
  | 7, 2 => 0x6b7f01cc6b40a50a6a5d6d8d6a44014769fa57be69d17f0b6963b2886931d89668b92df76884795d66e9484065f834e665774867630a18df6309a56b6308b0bc61c4648d616d90ec6026668c5fbf91bb5f368a445ea905645c6f7e7f5c6f06355bf9ce315bc1c96e5bb272975b128f205a5679105a047366593190ac5852ae1557973c49572a366256bd3f8856b3e7e0567f2d78556ef3b354c5c3a15462dc165428944e5410e65d53b74a9a533f520a5246ebc5502950cc4edfaee24e663a524e04f6154d9b1f0e4d7ce0cc4cafc42b4c37c6724bd606374b6671c54b6418664b526d134b4903c74a07da004991c11b498c6bec496638ed48e36a4a48471d16
  | 7, 3 => 0x8de4625f8d32f1478d1a424e8ce27afb8cafb00e8c54985a8c0fcc978ba885288b41456d8aac553d8a98c17e8a4cadd08a36db3189b3c79a883da61f883a1e288815067f880cee8687ef607b87b2204c875cc5a7875bae16872f0a31872c744a859514ce8592eb8c8550838c84bc4dc284b54a5f845e76be84289c5e84219e8283134f6282cf0947828287ca82649a208215a0808159c9f080e6c360806b993a7f9565377f570ff07ea358697d475ee27d13eaf27cff4c067b4e07a07acfa6757994591678aee0c178a16cad776d562d7747599876f25705766a6605751052f071f0a601713c407e70ec57cc708c04e0705a60a2703d20ac6e93a4626e6c0d69
  | 7, 4 => 0xb3dd09e5b20a6775b2050e1db11c225ab0b93c27afa095e0aee51bb2aecd5a69ad89a750ad5428b2ace65a85ac9d4b7eac5bd2c7ab05ec51aa1d5a1ca975b853a92d13a9a830697da73eb1aba6c5ca76a5f962d5a5d35ca7a56f79faa401d783a378b4b9a36da1b9a2754b28a1d567b1a1c4a359a0c97d86a06a69f09f73db939f7181e09e5a14da9e5494c79e176ecb9e0b91d79e0341399dede79d9dbd96649d56dcac9cc42ee09bd8e9f99ba634639b92527f9b7673659b0e5f319a8db0ae9a383f6a999572f69980fa6c9886f9ef984822e49762bdc796ec295d946403759329b46892cbdb9a926ace639267466c9113a2ba9033c7bb8f1981a38e756af4
  | 7, 5 => 0xd8d29febd8b84927d7b888aed7244ef1d682427ad633f60ad4c61c2dd43ee6d4d40d082cd39c51fed2ba8ec5d275bea4d2514c02d240b5b8d202a09cd1d9f268d0f9b3c2d045cd86d02833bacfcce651cf007eb0cefcf6b9ce860bb7ce638dd7cc9c318dcc669e25cc478247cbaf31f0cb214f4fc9e3a425c945605bc91b24fdc8c44279c8a27a5ec7acca24c72e71cbc6e41e55c6e1bd74c67ed741c5e44d54c56630fac537b917c4aab6ccc3376a2fc3246cf4c2c02331c17e92afc0b3447cc047c27ebfb67be1be75521abbc3745abace1b3bba2c554eb94cd0e8b754e947b5e996d6b55bb435b5582c3eb54488cab5371cfab4dc7c21b4b41887b4098ec8
  | 7, 6 => 0xff32a2fdff0e5f39fd9c6aa0fd3d5f87fc6db308fb8189c6fa6d2ca9fa06cc4ff9bdfba6f96a46d3f929c5dcf7bb82e7f780c77cf4cad83af44badfaf417d57ff3a93316f2f19ae5efeb3a30efd50b66ef3d1e8feefe3d26edb1d2a7eda63b9ded853575ed784389ed73e364ed4a3ecaed22a832ecd489f7ec1a5c24ec0c0acfeb936030ea33b937e9d2a346e8f75c4ae744fa7de5d3c32de5abbc3ae592816be4205b86e411e8c5e401dd14e353a926e329c42fe2690cf4e1843e2ce13de105e0e9f8b1e02fe6a6e01c9ac7de50faa1dde397fcddd12aa2dda7b50cdd455094dd17d239dc232b71dc198727dbef145fdbbbd8b2d9ec8cf9d9e4c081
  | 8, 0 => 0x316461b03158e5f72eeb9d9e2ecb0af82e8161812de250752dc2dfc42d8fa4172d85324f2d5db3a82d137bb42c07c3d52b61d0852a23fcd82a134ad9299e18fb28e43b1e28d33cda28c93b4a27b71d7425050bbd24582c8423d66c0123d4433c22643afd21b11340211ed87820d53b2f20d44a15209f67771f7a0c981e7a9e281d6cc1251cf51ab41b5611741a69146e19cec221191da05119056fde179e92531783eafc15c9f8f414e4c63813e03d4013741cbf13525e1412034bf411a74fbc1134d98b10cf47f7100673930c5d09e50c3965cf0b907baf0a944c7d0a7c280e0a1fa6d609597507085d45d5072f7f9a02c61e3b021425eb0163536b00672439
  | 8, 1 => 0x58afec955843cc145759a0dd56bc14ea555817c955229a3554645100536d36bc52f4ce4052c743405288adbf51e8ca485193eedc4fd860234ef8d9b44d2c78994bda97b44bc1e32f4a80849f48812873485d335648262bfc4747e7a84729fcca467d24f3454ab35b44a1f9124210a9cf41bedf38416b83fa41579f7d4129e34b40bb7374404bf1993fb6052e3fa2db913f4c73e93f3c68383ed3e4373eb9d19d3ea9d6383e8e344a3e70b6583c9cdd8f3b860e3b3ab903833918c5e238b598033878e26b379bce5137933a553758d8c13740a3f83665029135d682b2351f4ba535099d5034fd8f9434a6bbf3348ca9593415ef493380ffa73271372f326090e2
  | 8, 2 => 0x7a915ed17a5260d57a4a86af790c87ae789c2ad6781bbe88771805597656ba3b75ae762f757993917546e97a744b2fc673d65445739aba4d737e3fee72f0848b712eded3709007b3702538916fefbffa6ddf9bf86ddf391b6db8b9526ccba2d86bc50eb06ba28d866aad1ab56a08f33d69b0504269a020e968cac95766a00faf65c297b665a3f96a6388f31c629d57ab6256236e6252acaa623d59bb61c4ca0961aab76f6151ec7460de9ed75fe8db155fdbcaf95f9c88fb5ed814615e9179445e76f40d5e46c38d5e10b92b5df314645dd1ec855d85382e5d2251fb5d220a4f5cf92bd15c09abb45bc117205b4e31865b104e755a659f515a3189ca598a1078
  | 8, 3 => 0xa22ad984a1227608a0cdf1f5a01ea3699fdffdca9fb759849d99e6009d5b548d9d4346a79c8471599c702a6a9c5450049bdba5659b2729919a1ae87b99f35381999d40fd9856c76d973ed5bb971b78fa96bfd52d943c37c093ef512a936e5d7d92e0a5cc92b76c1d92251e76913ca0a890f3b9b0903fd50c9016997d8cf9d90f8cf5db518bf9ac1f8a59084f8a4cadd08a31c075887fc317873abcfc869920c38679d8ee863e8dca84a4eb0984554d618379858d82912c5381825f16815e91d780f8674380761e007fdacc907eb1fcf27e439ce07e29b6107dbe67387caee35a7cacc4a47c64df8a7c35fc257be224367b71e4607b6994847b4f81ea7b34b1e6
  | 8, 4 => 0xd513ef94d513864bd4e71ac7d4a765cad4a2d4acd4950c5cd4289873d3e96be5d303e22ad2e7ae7fd2093797d170931fcf7e006acd94c6eecca371dacb9ed109caa8a944ca6f605dca247a61c93813c2c749d4ecc57e8c6bc4fea445c4c3a943c25b793ec2054b3fc1c7c6d9c0b1d38bc01f313fbe91cc00bdadf2e6bd0b56b6bceb6dddbc61b383bb377dedbad4500eba7e2584b8a6039ab7f3667ab74b13ccb6e81122b3415c51b2eae545b2de2e72b2b08fa7b1b9b89cb10a55a9ae42d19aac857047aba938e9aba72f48aaab0016aa2928b5a9e30e3aa9167427a8adeb37a8836763a87d0737a69ea38aa676e48fa5979a20a3bc95ada2dc573ea2856c09
  | 8, 5 => 0xfbd7cab9fbb7c077faea3f8cfa3b72c5fa0434e2f7e6fda7f7cd2e3af7984b9cf7705476f5d284e5f54c801ef50052a3f4e5aef1f2d80fa1f29d48ebf1551f9cf0ca0198f09436ceeffe5403efd70c9eef463ff4ee43f5cfed4cb68ceb9a0147eb6e52dfeb693e5be9b0e5b2e7a23e5ee7919837e5e6e061e548998ee5439b84e4ee52bee43e99c8e3db6be9e2699555e2079320dffc3c88dff6d8e6dfdbee33df7e4a35df632782df333469deea97d0ded08536de2863bfdd2676c2db9cc1d4db8792ffdb22e5a3da117184d980a4dad92f797bd909a4cbd902d596d8bf007fd76b586dd7575791d74a8cf3d744e4e4d7244ef1d6901927d6324223d5a17579
  | 8, 6 => 0xffdd1f43fea82cddfe1aa226fdae81a5fd6c77f0fcfd74c7fc53be82
  | 9, 0 => 0xf4ea3e47f1b3c92fdec9a6b6ddcd7784d54d50f2cd3d5fe9cd087d4bc56e85b2b777c4cfb398956eaa83b7faaa17977990a7af9c904481bd8e70a8f4867a875885e9baae7be7163e4d8b8bdc4328eb013f2081f13d421e4436c21e23343d60ba31caa44b30be63352efa42272a92cbe412859ef0120d0f3e11f2fca40ebf39420c51f0e90a79ceff
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcc33cc33cc33cc33cc33cc33cc33cc33ffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffff00000000ffffffff00000000ffff0000ffff0000ffff0000ffff0000f000f000f000f000f000f000f000f000cccccccccc00cc00cccccccccc00cc00aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
  | 0, 1 => 0xeeaaeeaaeeaaeeaaeeaaeeaaeeaaeeaa0000ffff0000ffff0000ffff0000ffffffffffffffaaffaa0000000000000000ffffffffaaaaaaaaffffffffaaaaaaaaffff0000ffaa0000ffff0000ffaa0000eeaa0000eeaa0000eeaa0000eeaa0000ccccccccccccccccccccccccccccccccf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0
  | 0, 2 => 0xaaaa0000aaaa0000ffff0000ffff0000cccc0000cccc0000cccc0000cccc0000ffff0000aaaa0000ffff0000aaaa0000ff000000ff000000ff000000ff000000ffff0000ffff00000000ffff0000ffffff00ff00ff00ff00ff00ff00ff00ff00fffffffff000f000fcccfcccf000f000ffffffffffffffffcccccccccccccccc
  | 0, 3 => 0xffffffff00000000ffff000000000000ff00ff00ff00ff00ff000000ff000000ffff0000ffff00000000000000000000cccccccccc00cc00cccccccc00000000cccccccccc88cc88cccccccccc88cc88cccc3333cccc3333cccc3333cccc3333cc00cc00cc00cc00cccccccccccccccccccccccccc000000cccccccccc000000
  | 0, 4 => 0xff0000ffff0000ffff0000ffff0000ff11551155115511551155115511551155f0f0f0f0f0f0f0f0f0f00000f0f00000ff00ff00ff00ff0000ff00ff00ff00ffeeaaeeaaeeaaeeaa0000000000000000cccccccccccccccc3333333333333333fc00fc00fc00fc00fc00fc00fc00fc00ffffffff00000000cccccccc00000000
  | 0, 5 => 0xcccccccccccccccccccccccc0000000000ff00ff00ff00ff00ff00ff00ff00ff33330000333300003333000033330000ff00f000ff00f000ff00f000ff00f00033333333333333333333333333333333ffffffffaaaaaaaa0000000000000000ff00ff00ff00ff0000000000000000000000ffff0000ffffffff0000ffff0000
  | 0, 6 => 0xaaaaffffaaaaffffaaaaffffaaaaffffcccccc00cccccc00cccccc00cccccc000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0fccccffffccccffffccccffffccccffff0f000f000f000f000f000f000f000f00ffffffffffffffffffff0000ffff0000ff00ff00ff00ff00f000f000f000f00000000000ffffffff00000000ffffffff
  | 0, 7 => 0xccccccccccccccccccccccccffffffff0000000055555555000000005555555533333333333300003333333333330000ffffffffffffffffff00ff00ff00ff00ffffffffff00ff00ffffffffff00ff00ccccffccccccffccccccffccccccffccffffffff00000000ffffffff0000fffff0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c0
  | 0, 8 => 0xcccc0000cccc0000cccc0000ccccf0f0f0f0f0f0f0f0f000f000f000f000aaaaffaaaaaaffaaaaaaffaaaaaaffaaffffffffff00ff00ffffffff00000000fffffffffffffffff0f0f0f0f0f0f0f0fffffffff0f0f0f00000000000000000f0f0f000f0f0f000f0f0f000f0f0f00000ff000000ff000000ff000000ff0000
  | 0, 9 => 0xffccffccffccffccffccffccffccffcccc00cc00cc00cc00cc00cc00cc00cc00ff00ffffff00ffffff00ffffff00ffff3333ffff3333ffff3333ffff3333fffff0fff0fff0fff0fff0fff0fff0fff0fffffffffffffff0f00000000000000000ffffffffffff00000000000000000000ff00ff0fff00ff0fff00ff0fff00ff0f
  | 0, 10 => 0xf0f0f0f0f000f000f0f0f0f0f000f0000f0f0f0f0f0f0f0f0f0f00000f0f000033333030333330303333303033333030cccccccccccccccccccc0000cccc0000aaaaaaaaaaaaaaaaffffffffffffffffcccccccccccc0000cccccccccccc000000000000ffffffff00000000ccccccccfffffffff0f0f0f0fffffffff0f0f0f0
  | 0, 11 => 0xccccc0c0ccccc0c0ccccc0c0ccccc0c0ffffff00ffffff00ffffff00ffffff0000ff00f000ff00f000ff00f000ff00f0ccccccccccccccccccccffffccccffff0000000000ff00ff0000000000ff00ff000000000000000000ff00ff00ff00ff00cc00cc00cc00cc00cc00cc00cc00ccf0fff0fff0fff0fff0f0f0f0f0f0f0f0
  | 0, 12 => 0xf0f3f0f3f0f3f0f3f0f3f0f3f0f3f0f3ccccccccccffccffccccccccccffccffcccccfcfcccccfcfcccccfcfcccccfcffc00f000fc00f000fc00f000fc00f000aaaaaaaaaaaaaaaaaaffaaffaaffaaffffffffffffaaffaaffffffffffaaffaaaaaaffffaaaaffff000000000000000000000000ffffffff00000000ffff0000
  | 0, 13 => 0xaaaaaaaaaaaaaaaaeeeeeeeeeeeeeeeeffffccccffffccccffffccccffffccccffff0000ffff0000ffff0000f0f00000ffffffffaaaaaaaaffffffffffffffff00003333000033330000333300003333ccccffffccccffffccccccccccccccccffff0000ffff0000fcfc0000fcfc0000ccffccffccffccffcccccccccccccccc
  | 0, 14 => 0xff000000ff000000ff000000ff0000000000000000003333333333333333aaaaaaaaaaaaaaaaffffaaaaffffaaaacccccccccccccccc0000000000000000ff00ff00ff00ff00ffffffffffffffffaaaaafafaaaaafafaaaaafafaaaaafaf3333330033333300333333003333330000fc00fc00fc00fc00fc00fc00fc00fc
  | 0, 15 => 0xf0f0f0f0f0fff0fff0f0f0f0f0fff0ff33333333333333333333000033330000aaaaaaffaaaaaaffaaaaaaffaaaaaaff0f0f0f000f0f0f000f0f0f000f0f0f000f0f0f0f0f0f0f0f0f000f000f000f00aaaaaaaaaaaaaaaaaaaaffffaaaaffffccccccffccccccffccccccffccccccffffff0000ffff0000ffff0000ff000000
  | 1, 0 => 0xf0f0f0f0f0f0f0f0f0fff0fff0fff0fff0f0f0fff0f0f0fff0f0f0fff0f0f0ffffffffffffff0000ffffffff00000000f0fff0f0f0fff0f0f0fff0f0f0fff0f0ffff0000ffff0000ffffffffffffffff0000000000000000ffff0000ffff0000ffffffffaaaaffffffffffffaaaaffffffffffffff00ff000000000000000000
  | 1, 1 => 0x3300330033003300330033003300330f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0caaaaffffaaaaffffaaaaaaaaaaaaaaaa33333333330033003333333333003300f0f0f0f0f0a0f0a0f0f0f0f0f0a0f0a00f0f0f0f0f000f000f0f0f0f0f000f00ffff0000ffff0000f0f00000f0f00000ffff0000ffff0000ff000000ff000000
  | 1, 2 => 0xff00ff00ff00ff00fcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcff00ff00ff00ff00ff00ffffff00ffffaaaaaaaaaaaaaaaaffaaffaaffaaffaaaaaaeeeeaaaaeeeeaaaaeeeeaaaaeeee00000000555500000000000055550000000000ff000000ff000000ff000000ff00000000555555550000000000000000
  | 1, 3 => 0xaaaaffffaaaaffffffffffffffffffffccccccccccccffffccccccccccccffffffff0000ffff0000ffcc0000ffcc0000ff00ff00ff00ff00ff0fff0fff0fff0fffffffffff000000ffffffffff000000aaaaaaaaaaaaffffaaaaaaaaaaaafffffcfcfcfcfcfcfcfc0000000000000000aaaaaaaaaaaaaaaabbbbbbbbbbbbbbbb
  | 1, 4 => 0xaaaaaaaaaaaaaaaaaaaaaaaafffffffff0f0f0f0f0f0f0f0f0f0fffff0f0ffff33333333333333333333333300000000cccc0000cccc0000ccccccccccccccccf000f0f0f000f0f0f000f0f0f000f0f0ffffffffffffff0000000000000000000000ffff0000ffffffffffffffffffff00ff00ff00ff00ff00ff000000ff0000
  | 1, 5 => 0xfffffffffcfcfcfccccccccccccccccc00000000000000000000ffff0000ffffaaaaaaaaaaaaaaaaafafafafafafafafffff0000ff000000ffff0000ff00000000ff00ff00ff00ff0000000000000000f0fcf0fcf0fcf0fcf0fcf0fcf0fcf0fcccccccccccccccccffffffffffffffff0000000000000000cccccccccccccccc
  | 1, 6 => 0xff00ff00ff00ff00f000f000f000f0ffffffffffffffff0000ffff0000ffff0000ffff0000ffff0000000000000000f000f000f000f000f0f0f0f0f0f0f0f0aaaabbbbaaaabbbbaaaabbbbaaaabbbbff03ff03ff03ff03ff03ff03ff03ff03ffffffff00000000ffffffff33333333f0c0f000f0c0f000f0c0f000f0c0f000
  | 1, 7 => 0xffffffffccccccccffffffffccccccccffccffccffccffcc0000000000000000000000000f0f0f0f000000000f0f0f0fffffffffffffffffffffffff00000000ffffffccffffffccffffffccffffffccfcfcfcfcfcfcfcfcf0f0f0f0f0f0f0f0fffcfffcfffcfffcfffcfffcfffcfffcffff0000ffff0000cccc0000cccc0000
  | 1, 8 => 0xffffffff00000000ffffffffffffffffffccccccffccccccffccccccffccccccffffccccffffccccccccccccccccccccfcfc0000fcfc0000fcfc0000fcfc0000ffffffffffff0000ffffffffffff0000f0f0f0f0f0f0f0f0fffffffffffffffffffff0f0fffff0f0fffff0f0fffff0f0f0f0fffff0f0fffff0f0fffff0f0ffff
  | 1, 9 => 0xfffffffffffffffffff0fff0fffffffffff0fff0ffffccccffffcccc000000000000000000000f0f00000f0f00000f0f00000f0f00000000000000000f0f0f0f0f0f0f0ffcfcf0f0fcfcf0f0fcfcf0f0fcfcf0f0fff0fff0fff0fff0fff0fff0fff0fff0ffffffffeeeeeeeeffffffffeeeeeeee
  | 1, 10 => 0xffffff00ffffff00ff00ff00ff00ff0003030303030303030303030303030303ffffffffffffffffff000000ff000000fffffffffffffffffffffffff0f0f0f0ffffffffffffffffffffffffff00ff00000000000000ffff000000000000ffffffffccccffffccccffff0000ffff0000ffffffffffccffccffffffffffccffcc
  | 1, 11 => 0xffffffffffffaaaaffffffffffffaaaafffffffffffffffffcfcfcfcfcfcfcfcffffff00ffffff00000000000000000033333333333333330000000000000000ffffffffffffffffcccc0000cccc0000ffff0000ffff0000ffff000000000000fffffcfcfffffcfcfffffcfcfffffcfcffffffffffffccccffffffffffffcccc
  | 1, 12 => 0xffccff00ffccff00ffccff00ffccff00ffffffffffffffffffccffccffccffccfffffffffafafafafffffffffafafafaffffffffffffff00ffffffffffffff00ffccffccffccffccccccccccccccccccffffff00ffffff00ffff0000ffff0000ffffffffffffffffffffccccffffccccffccffccffccffccff00ff00ff00ff00
  | 1, 13 => 0xfffffffffffffffffff0fff0fff0fff0ffffffffffffffffffffffffffff0000ffffcc00ffffcc00ffffcc00ffffcc00fffffffffffffffffffff0f0fffff0f0ffffffffffffffffffffffffaaaaaaaaffffffff0000ffffffffffff0000ffffffffffffffffffffcc00cc00cc00cc00fffffff0fffffff0fffffff0fffffff0
  | 1, 14 => 0xffffffffffffffffffffff00ffffff0033003300330033003300330033003300fffffffffffff0f0fffffffffffff0f0ffcc0000ffcc0000ffcc0000ffcc0000fffff0f0fffff0f0f0f0f0f0f0f0f0f0fffff0f0fffff0f00000000000000000fffffffffcfcfcfcfffffffffcfcfcfcffff0000f0f00000ffff0000f0f00000
  | 1, 15 => 0xffffffffffffffffffffffffcccccccc
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 6, 0, 0 => 0xc0403021b0660412081a00066050403021900604030218000660504171208166040201000e0660415140209066041208090013603121109000660403020f1006604020f090e0660c040302090d60c040b02090660403020a0906604030807000660504030201006
  | 6, 0, 1 => 0x403021900066040302092a296042812080900604270809000660417120816066050403020f09604030209260661f122509001d604030809002460403020906236040312080022603210820000661f1e0809001d60403021c00066
  | 7, 0, 0 => 0x31216003530067000504031208093770004031236003506700120834000e3006700050403120900337000504031712080970003080920002e067000c040302092e06700040302160006297000c04321208091d700030831090030067000403082f002e0670004031202002d0670004032c08160006700040315120816067000c040312022b067
  | 7, 0, 1 => 0x4210809000e06700120816000e300670004120836000e06700040312083f000670004031209353e067000412002b350e067000432120209001d70004031208003d06700120209000e3006700043c0809000e297003b0403021600067000412083a000e0670004031402002b06700390312080900067000c040308162e06700050403123809007
  | 7, 0, 2 => 0x120809370e30067000412083400470670004124609000e0670004120809450e06700031f120209000670004122509000e06700440403020900067000403120809062370004031243090042700041208090e3e067000403210810000670004030216002e0670005040312410900700040900352e0e06700040302090040067000432120816001d7
  | 7, 0, 3 => 0x31208090051067000504120900350e70050040331090006700044f084e000e067000504031402090070004034d0209000670004031202004c0670004031202010006700050c040312081670004034b002b2e06700050312080920007000403120809004a700050c0403120209700043212080900497000403480809000670005040312082f007
  | 7, 0, 4 => 0x40308002d2e067000321080900300670004120852000e06700040312080055067000c0403082b2e067000312002b35300670004031508092e06700033c080900302970004124b09000e06700040302002b062970004031225540006700530504031209357000403125200350670004032c08002b067000504031202160070004031512082b067
  | 7, 0, 5 => 0x4320809002e1d700040312340035067000809002e0e300670003122509003006700040302002b2e0670004030809005a2970004321208002b1d7001208002b0e3006700030900352e30067031208092000061d8000403020900590670004035809002e0670004031257160006700040312090056067003b040302002b067005305041208090e7
  | 7, 0, 6 => 0x5040302090029700050c040312082b7000403085f002e0670004120816000e067000504032c08090070005040315120809700031f0809002e06700530403120209067005e14080900300670005040312080f0970004030809005d06700040312085c0006700040312080926067000504034b09002e70004030209005b06700031246090030067
  | 7, 0, 7 => 0x504031202002b7000403120865000670004030801002e0670003124b0900300670004036408160006700053b040302090070004031209373506700050c040308092e700040312080963067000503120900353070005040302094e00700620c0403020906700040312080906617000504031208002d70003120809006006700530403120816067
  | 7, 0, 8 => 0x46d12080900067000504030816002e7006c05040312080970004120816006b067000412086a000e0670004126908090006700500403210900067000504030209002e70004030868002e0670004123809000e0670004120900330e06700040312670900067005305031208093070004031208660006700040308004c2e0670005120809000e307
  | 7, 0, 9 => 0xc0403083109067000312083400300670004031208092a297000403122f003506700730504030209007000403120809720670005040312085f00700040312080071067000403080900700670005040312086f0970005031f1208090070004124109000e06700046e12021600067000c04031e08090670004031257002b06700040312025400067
  | 7, 0, 10 => 0x40308311600067000c041208160e06700040312080a090670012080920000e067000c041202090e067000504031208004c70004032c085f00067000412082f000e0670005040312080100700040312080076747000c0403121635067000c041208340e0670004031e081600067000312092000350670005047503120809700040312021000747
  | 7, 0, 11 => 0x47812080900067000c04031208090d700044d08090077067003b04030201000670003123809003006700045e140836000670004120216000e0670003120809373006700031209003330067000504031257090070053040308092e06700321f120809001d70004140209000e0670053040312082b067000c040b1208090670004120234000e067
  | 7, 0, 12 => 0x403127f090006700000403020f09066000403120816062a70004030854002e0670004120816370e0670004031208007e067000403120209062a70004120209370e067000312410900300670004031208097d0670004120834370e0670005040308002b2e70004031209007c0670004031209007b0670004031208097a06700040312087900067
  | 7, 0, 13 => 0x42c0809000e0670004151208090e067000c040309352e06700830482120809007000412080f090e0670004030810002e7470081041208090e067000c040321080906700040312002d350670004033c080900807000c0403122b350670004031e08002b06700040315120935067000c04033c080929700046e0816002e06700044b09002e0e067
  | 7, 0, 14 => 0x3120216003006700040312870900067000432120900351d7000403120236000670004031286090006700120900350e30067000402094e000e0670004033c081600297000c850312080906700040312080f1006700041208002d0e06700040209000e062970004030831002b067000c0412082b0e0670003140209003006700040312840900067
  | 7, 0, 15 => 0x40312570100067000504031208540070004031209008a0670004031202093e0670004031600352e06700041202002b0e06700040834002e0e067000412088916000670004128808160006700040302104e000670004032108160006700040312083400067000c0403124609067003b040209000e067000c0408092e0e067000c0403122509067
  | 7, 1, 0 => 0x41208372b0e067000412085f000e06700034b09002e30067001f120809000e06700050c0403120935700000403020100066000504031e080900700040312461600067000c045e14080906700031f1209003506700040816002e0e067000403122516000670005046e12081600700040209002e0e0670004031208163e067000c0403128b09067
  | 7, 1, 1 => 0x40308092e062a7000504030831090070004031241360006700040809372e0e06700040312086a0006700050c041208090e7000403084e008f06700040312004c3506700045e140816000670004031209008e06700040317120809067000c0403124b0906700040312082b062a700041208098d0e067000403120100350670004031208008c067
  | 7, 1, 2 => 0x4321e0809001d7000504120816000e70053050403120209700040312025200067000504120209000e7000403124b16000670004031208090690700031208002d3006700041208004c0e0670003020900300629700050403121600357000504120834000e700032c080900300670004120801000e06700041512140809067000432120854001d7
  | 7, 1, 3 => 0x504120809370e700040312082b3e0670004120809930e06700030816002e300670004030836002e067000403002b352e06700030209002e30067000403120809920670004032108002b0670004125709000e067000c040312083406700041408090091067003212080900301d700031202002b300670004033c08002b29700530504031208167
  | 7, 1, 4 => 0x45e1408002b067000c0403123809067000c0403120933067005304031209350670073040397080900700031296082000067000403950809000670004031246002b06700040308092e3e067000408002b2e0e0670004031225002b06700050403941208097000504031208092a700040312023400067003b040346090006700031f1e080900067
  | 7, 1, 5 => 0x403124b002b06700040312160033067000c040312410906700050403210809007000403120209370670005031208160030700050403120836007009b04030209000670005040312002b3570004031208099a067000503120209003070004031208100099700040312080998067000403120834370670053041208090e06700050403120819007
  | 7, 1, 6 => 0x50403124609007005305040308092e700046e121600350670004030852002e0670005040809002e0e70005040312250900700049d1208090006700044d0209000e0670004039c080900067005305040312082b700040312540035067000504031208093e70005041208002b0e700040312381600067000504030900352e700040312081637067
  | 7, 1, 7 => 0x40312022f00067000403125809000670004038409002e0670004031208002d067000504031208a400700040312100035747000412a309000e06700040312080900a27000308002b2e3006700a1043212080900700810403120809067000403080900a0067009f040312080906700040312089e000670004120854000e06700040312411600067
  | 7, 1, 8 => 0x432122509001d70004123400350e0670053031208093006700a904031208a8007000403120809a70670004030834002e067000c0403120216067000504034f084e00700040312a60900067000c041209350e06700031202092000067000403120800a50670004120810000e74700041e0809000e0670005045e140809007000c0403140209067
  | 7, 1, 9 => 0x4031208372b06700040312002b33067003b04033809000670005031208002b3070004031208af000670004121600350e067000412080900ae1d7000403120809ad06700050403120852007006c040312080906700040314021600067000403ac02090006700040302090006ab70004083109000e06700050403124b09007000403aa09002e067
  | 7, 1, 10 => 0x403b2080900067000504031208340070004120937350e0670004030809372e06700047503120809067000c04034b092e06700041208090e066170005030809002e307000412083416000670004031e08540006700b1031208090006700040312b016000670004031208098d067007304030209000670004031238002b06700031f12250900067
  | 7, 1, 11 => 0x40315120209067000403080900b7067000412080900b6b570005040312b409007000403120809b30670004030209000680700031e0809003006700041208090e062a7000c040312082d0670004034b16002e067000c040302090629700040312086800067000c04032c08090670004031241002b067000403120935062a7
  | 8, 0, 0 => 0xa904031208090006800040312080900ae06800034f1208090030068000403b912080900068000432031225090006800040312081600061d800046e0312081600068000403120809b8000680003120809002e3006800040312020900061d800046e03120209000680000040308002b2e067000403120809006b0680004033c12081600068000c0403120809061d8000c046e03120809068
  | 8, 0, 1 => 0x4033c0809000629800000504031208002b7000403120834000e06800c1031208090030068000412c00809000e06800040312080900b606800bf04030809002e0680004031208090006498000c04031208090e0680004031208090006be800040312080900bd0680005bc0403120809008000504031208091600800005304031208090670004bb031208090006800040312ba080900068
  | 8, 0, 2 => 0x4033c0809002e0680004031208c5090006800040312c40809000680000046e120816000670004033c1208002b06800c3040312090035068000004031208540006700045e0312083600068003b04033c080900068000403120816000e068009b04031208090006800c204031208090006800000504030809002e70004030809002b2e068000403120209000e0680050040312081600068
  | 8, 0, 3 => 0x46e030809002e068000c04031243080906800000c04031209350670005bf04031208090080004031208002b061d800c70403120809000680000040312081000747000004031e08090006700046e031208002b068000403120809370e068000c043203120809068000403c6120809000680083050403120809008008504031208090006800c304120809000e06800044d120809000e068
  | 8, 0, 4 => 0x4120834000e06700040312080900cc068000403129608100006800040312080900cb068000432031208160006800050403120809002b800040312ca080900068000c0403121408090680004320312020900068000004030831090006700000c041208090e067000c0403c9120809068000412960809000e068000504038212080900800c80c04031208090680004030809002e061d8
  | 8, 0, 5 => 0xce0403120809000680004031208002b2d068005305040312080906800c30432120809000680004031214081600068000403ac12080900068000004120816000e067000403c912081600068000504033c1208090080004031208090006ab8000504120809000e068000004120209000e06700040312430816000680004031208090006cd800000403121600350670005040312090035068
  | 8, 0, 6 => 0x403120809062a70004034f12960800068000004120809370e0670004030809002e0e068007304031208090006800050403120809001d800040312080900d20680005046e031208090080004d10312080900068005004030809002e0680004031208002b0e06800d00403120809000680004031208890900068005004031208002b068000403128808090006800040312080900cf068
  | 8, 0, 7 => 0xbc04120809000e068000412080916000e06800045e0312081600068000403120809000680800040312d508090006800045e0312020900068000c04031208090629800045e031408090006800bc04031209003506800031296080900300680004031209160035068000412083409000e068000c04031208100906800d404031208090006800d3040312080900068000c045e03120809068
  | 8, 0, 8 => 0x403124308002b06800050403120809000e8000432030809002e06800040312080900d6068000004032108090006700000312081600300670000040312083600067000503120809003006800040312080900760680000040312002b35067000403120810160006800000312020900300670005500403120809008000004033c080900297000432031208002b0680004031202100900068
  | 8, 0, 9 => 0xc04034f1208090680000040809002e0e067003b04031208160006800040312ca081600068000403430809002e068000004031208093e067000403121408002b0680000041208002b0e067000403c91208002b068003b04031202090006800d8040312080900068000004030900352e067000c04031208092e068003b040314080900068000403d7120809000680004031208160006298
  | 8, 0, 10 => 0x403da120809000680000045e14080900067000c04c1031208090680004034f1208160006800bf04031209003506800440403120809000680004034f12020900068000403120809008f06800045e031241090006800040312c00809000680004d90312080900068000403120816002e06800040312020900067480004120809000e7706800040312080900400680004031208090091068
  | 8, 0, 11 => 0xa90504031208090080004c1031208160006800045e031208002b06800000403124b090006700050403120809a8008000504031243080900800bf0403120810000680004031208090006dd800000504031209003570004031209002b350680004031208090006dc8000004034f084e00067000504320312080900800bf04120809000e0680050040312960900068000403120809db00068
  | 8, 0, 12 => 0x4120809000e470680000031208002b300670004039621080900068000403120810002b06800040312de08090006800045e030809002e0680004033c12090035068000053050403120809700031208100920000680004034f12380900068000004031208520006700050403121408090080004034d1208090006800000504120809000e700050403c91208090080004120809002b0e068
  | 8, 0, 13 => 0x4120809000e061d800046e120809000e068003b04030809002e068000004031208340006700c2050403120809008000504031297080900800040312090035061d80004e10312080900068003b04031208002b06800046e0312090035068000403e0120809000680000030809002e3006700043c120809000e068000403081009002e0680004031208002b0629800df0c0403120809068
  | 8, 0, 14 => 0xe50c0403120809068000504031208100900800c705040312080900800e40403120809000680004034f0809002e06800c30403120852000680005045e031208090080004031208e309000680004034f1208002b0680004030809002e067480004030809002e06ab80004e203120809000680032031f12080900068003b04034f080900068000403120809005b0680004031208002b2e068
  | 8, 0, 15 => 0x33c12080900300680004c1030809002e068000403e71208090006800053b0403120809008005004120809000e0680004031208db1600068000504031208094e008000403120900350e0680004c1031208002b06800620c04031208090680004120809000e06b580000040312080937067000004031209003306700050403120809002980000050312080900307000403e612080900068
  | 8, 1, 0 => 0x504034f120809008000403120809005a06800031208090030061d8006e03120809003006800eb0c040312080906804031208100900061d900ea04120809000e06800c3040312081600068000c040312960809068000504031208090074800050403120809002e800c3040312020900068000403120809e90006800040312083409000680004e8031208090006800043212080900061d8
  | 8, 1, 1 => 0x412430809000e0680004030809002e4006800000403120216000670005040312020900068000004120900350e067000432120809000e0680004ec03120809000680000040314020900067000504c10312080900800000c0403120816067000432031209003506800050c04031208090680004031296081600068007305040312080900800000c04031202090670000040312082f00067
  | 8, 1, 2 => 0x403ef12080900068000432031208540006800040382120809000680004031208090006428000412080900b60e068003b0403120801000680004031208002b06dc800ee04031208090006800043203120809001d800830403120809000680003120809000e30068000412140809000e0680004c9120809000e0680004c1032c0809000680004ed03120809000680005040312081600068
  | 8, 1, 3 => 0x4c10312085f0006800bc040312020900068000004032c080900067000403120209160006800000403151208090670004031208090006998000432031e0809000680000040312080f0906700045e031209003506800a1040312080900068003b040312570900068000403f01208090006800c304030809002e068000403e712081600068000004034b09002e06700c304031208002b068
  | 8, 1, 4 => 0x3b04030209000670004030809002e5906800000c040308092e067000403960809002e06800000312090035300670004033c124609000680000040302094e0006700045e120809000e0680004031210090035068003203120809003006800bc04031208160006800f1040312080900068000004031208002d067000004030209000629700000c040312082b067000403129608002b068
  | 8, 1, 5 => 0x3b04120809000e068000004030816002e067000504030809002e06800041208094e000e068000004030209002e067000504031208002b0680004120809000e06298000403430831090006800000432120809001d70003121408090030068003b0403120900350680000120809000e300670003c91208090030068000004031202002b067000412081009000e0680003124308090030068
  | 8, 1, 6 => 0x4031208100006748000403120809002d06800bf0403120209000680000050c0403120809700050403129608090080004031208090006b580004120809000e067480004034f120900350680004120809002e0e0680000040312085f00067000403f41208090006800040312f308090006800040312090035067480004031208104e000680004031208090006f280005c30403120809008
  | 8, 1, 7 => 0x31208100900300680004c1120809000e06800ea04031208090006800bc04031208002b0680000050403120816007000c04033c1208090680000050403120209007000403120209002b068005e0312080900300680004f70312080900068000004031208004c0670004031208002bf606800bc040312082f0006800f5040312080900068000004031208010006700044f120809000e068
  | 8, 1, 8 => 0x4033c12020900068000312080900300629800bc04030809002e068000403080916002e068003b50031208090006800f80403120809000680050040312430900068
  | 9, 0, 0 => 0x4c1031208090006804034f12080900068040312080900067480403120809002e0683b04031208090006804031208094e00068040312080900062980003120809003006704031208100900068045e0312080900068040312140809000680004120809000e0670403c912080900068040312430809000680004031209003506704320312080900068
  | 9, 0, 1 => 0x40312080900061d8046e031208090006804033c12080900068000504031208090070403120809002b068bf0403120809000680004030809002e0670004031208002b067bc04031208090006804031208091600068000403120816000670504031208090006800040312020900067000c040312080906704031296080900068c3040312080900068
  | 9, 0, 2 => 0x403120809000e06850040312080900068
  | 10, 0, 0 => 0x40312080900067
  | _, _, _ => 0
def stateW : Nat → Nat
  | 6 => 52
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
  | 0, 0 => 0x1c7f801f1c0fffc3c0c3fc038f87fffffffffe0000000000000000000000000000fffffffffffffffffe00000000007fffffffffe0000000fffe0000003fffc000000fffff80000000000000001fe0000000003fc0007e000000000f0f3cf3f0001e000038e739b71c66665965c6e6dcc
  | 0, 1 => 0x1ff39cdb8e33f3ecb2ff736fe0000ffffffe0001ffffff800003ffc007ffe73600000000000000000000038e739b7ffffffffffc6e6dccf0000000003fffc000000fff368000000000001c7180000007fb9b40038e7e0f8380000f0f3cf3f1f1de01f80007fe001f87f81f8000ff0ff
  | 0, 2 => 0x3fffc000000fffff80071c000000000000000007e3e38000000000000ffff00000038dcda01e0000000007e000000001ff00000fffe00000000003ffffff000007ff800ffe0001f801fff8007fc003fc00000000000000fff3cf000001ffffffffffff80007879e79f8f8ef0
  | 0, 3 => 0x3fffc00000000000007800ffe0001f8000000007fc00003fff80000000000000000000000000003f0000000007879e7800000000001f8380c00003c3cf3cfc70678071c03e0f8e00001e1861fe3e383c0007e000000000f0f3cf3f1f1de0000000000000007879e79f800000
  | 0, 4 => 0xf000003fffff000000fffff800007fff006319238e60609a68046480c3f0000ffc003f0000000001fe001e003ff800001ff8001ffe00fff000001ff39cd800000000000000000071cfc1f071fffe1e186181c1c43c0007e000000000fff0003f0001fe000000000000007879e780000000
  | 0, 5 => 0xe39f83e0e00003c3cf3c000000007ff001fffe07fe0007ff803ffc03c718000000ffff00000000e0e201e0000000007e007f80001ff000fff1c607c1f1ffffc3c30c303838878000e39ce6c000000000000000003c007ff00000000000000000000000003ffffffffff8000001fffff00
  | 0, 6 => 0x1fffffff8e33ffffffe3736ff871cfc000000001e1e0007e3e3bc3c0ffff003ffc0f00fc0fffe01e001c73ffffff80007fffffff8f8efff001ffc0003f00003f000ff800007fffffffffffffe0000007ffffc03c007ff00000000ff0000000001ffffffffffff80000000001fffffff
  | 0, 7 => 0xe39f83e0e00003c3cf3cfffffffffff1c6319200000000000e4648cfc718000000ffff0f0c30c0e0e201fffffffffffe007ffe001ff000fff001ffc0003ffffffffffff8007f871cffff0700001ffff9e7e3e3bfc0000000000ffffffffffc00001fe1c00007c0000007f81e0000f80ff
  | 0, 8 => 0x1f83e0e00003c3cf3c000007807e0001ff800001fe0000000003fc0007ffe736e38cffff2cb8dcdbffe003ff80007fffffffffe0000000ffffffffffc0fc3fc0fc0007f87f87e0001ff800000000000000000003f0000000003f0ff0000001fe1fe1ffc00000001ff800000000fff00
  | 0, 9 => 0xfe39fffe0e3f003ffff3cfffc77f8000fc000000001e1e0007e0003c3c007fffffffc00ffffffffe001ffe38fffffffffffffffffe07071ff0ffe003fffc0ffffc0fff007ffffffff001ff80000000000000000003fff8000000000000000000000001e003ff801ffe007ffe07fff000ff
  | 0, 10 => 0xfc3fc0fc0000007ff81fffe007ff81e0000007fc03c03c7180007c0ffff0f003000e0e21e1c73f07c1c00000000001f8f8e000001c739cdbfffffffffffffffff871c00000000001e1e79e7e3e3803ffffffffff00000000003f1f1de01f80007fe07fffffffffe00ff0ff
  | 0, 11 => 0xe38003e0000003c00f00fc7c7787fffffe0001fffffff8007ffffffc3ff800ffc003ff0003f0001ffe001c73f07c1c00007fffffff8f8eff0ffe003fffc0000000000007ff800000000000007fe0007ff803ffc0038e000f83800000003cf001f1c001ffc007fff81f87f81f8000ff0ff
  | 0, 12 => 0xfc6003ff1c0ffffc0fc3007f8ff87fffc1fffe0001e1e79e7e3fffc038e7fff83f0000f0ffcfff1f1de0000000000000007f80001f8000ff0001c739cdb8fff332fffe37ffe67800fffce6dfffffffffffff9b7fc0007ffffff000000000000000001ffffffffff80000000001fffff00
  | 0, 13 => 0x1c739cdb8e33f3efbeff7f7fe7ffffc1f071ffffe1e79e7fffffc3fff8000000ffff000000001fe00000038e739b7fffffffffffffffff000007c1f1c00003c30c30000007871cffffffe0001e1e79e7e3e3bc3fff800000003f00000003f1ffc001ffff07fff80007879e79f8f8ef0
  | 0, 14 => 0x1ffc00000003fff000000007f80000000001fffe1e186181c1c43c00071ce736ffffcccb2cbfffff981c73f07c1c000000000000000000f001ffc0003fffffffffffffffff8000fffce7fc71999fe5ff1b9b733c7181f0000ffff0f0c0000e0e21e1ff0007ffc01f80001ff800ffe00
  | 0, 15 => 0xffe003fffc0fc3fc0fc0007fffff8e303e0f8ffffe00000001c1c40000071cffffe38ccccbfff8dcdb99e07fff80007e07807e001ff00f00f03fffc00fff00003f000ff800000000e39ce6dc719fffffff1b9b7fc38e7e0ffff0000f0f3ffff1f1de1fffc0000007fff8000001ff00000
  | 1, 0 => 0xfc0003ff000ffffc0fff007ffff87e0001fffe07e1fe07ff803fc3fffff8000000ffffffffffc00000001ffc007fe001ffff81f8000ffffffffe0000003fffffffffffffffff80000000001fffe0000007ffffc000007fffffffffffffffff8dcdbffe003ff8000000000000000000000
  | 1, 1 => 0x1c60001f1c0ffc0000c30003880781cffe0071f80001f81e7fc038000007ffffffe38ccccb2cb8dcdb99e0000f80007fff8786186070000f00000039c000fc3fc0fc0007307ff800ffe0001f81e01f81fffc00003fff800000003f0000000001fe001fffc0000007e000000001ff00000
  | 1, 2 => 0x3f003fff000ff8007f87fcfc1fff007e1ffe7fe7e3ffbffc007ff0000fc00ffffffffe001fe00038e739b7fc67fff965ffe6dff0001ff3fcfb8e33f3efbee3736fe7fff000000000000000000e464800000000ffff00000003ffc0000001fffc718c64800000000000000000
  | 1, 3 => 0x1ffffffffffffffffffffffff871cffffffe0001e1e79e7e3e3bfffff8000000fc000000003fff1c01e003ff80007e07fffe07fff00ffff0000000003ffffffffffff800000000fffffffc71999965971b9b7fc3fe7e0fff800000000000000000000038e739b7fffe7e79e7c7e7dcf
  | 1, 4 => 0x1c739cdb8e33332cb2fffffff87e0001ff8007e1ffffff803fc3ffc7181f07c7ffff0f0c30c00000001c7000000000007879e79f8f8ef00000003ff000003fc0fc0000007fffffffe00000000000000000000000007fffffffffffffffffffffffe1ffc007fff81ff800000000fff00
  | 1, 5 => 0xff9f83ffe00003c3cf3cfc7c778000000000000001ffffff800003fc00071ce736ff8fccff2ffffcdf99e0000000007fff8000001ff000000ffe003fffc0000000000000000007fc001fff007e1fe07fe003ffbfc38e7e0f838fffffffffffffffffe000000000000007879e79f8f8ef0
  | 1, 6 => 0xffe003fffc0fc0000fc0007f8007fffffffffe0001ffffff800003fc0007ffffff000000000000000000000000000001f87f81f8000ff0ff0001c7f9fdf8e333f3cf3e3736e7f803ffe000ff81ffff801ffc007fc0000000000ffffffffffc0e0e21e1c0000000000007f8000000f80ff
  | 1, 7 => 0xe39f83e0e3fffffffffffc7c7787f1cffff070000000000000000003c0ffff003f00000000003fe01e01ffffffffffffffffffffe0000000fffffffe0e3ffffffff3cfffffff87fcfc1fff007e1fe07e0003fc3ffffe7fffff8fff0ffffff3ffffdfffffc00000000000000001f8f8e00
  | 1, 8 => 0x3fffffffffffffffffff1cfc1f071f801e1e79e7ffe3bc3ffffe0f8380000f0f3cf3f1f1de01ff000000001f80000001f8ffe00fffe0000003fffffffffffffff8007e0001ff81fffffffffffffffffffff800ffc0ffffff03f03ffffffe1f83ffffff81f87fffffe00ff0ff
  | 1, 9 => 0xfffffffffe0fffff81ffffffffffffffc3ffffffe0f8380000000000000000000003ff801f8000007e07e000000000000000003f03c03f03fff8078007fc001ff8007e1fe07e07e3ffbffff07ffffc0fff0fffff03fffe1fe1c73fe7f9f7fffffffffffefeffc
  | 1, 10 => 0xffffffc0003f003fff000ff8007ff80303e000ff81e00180181c00403fffffffffffc000000003fe00001ffffffffffffffffffffe00ff0fffffffffffffffffffffffff8007f8000ffffffe0000000000000003ffffffe0f838ffff0000003ffffe01fc73fffc1c7fffffffffffff8eff
  | 1, 11 => 0xffffc739cdbfffffffffffffffe67fffffffffe07e1ffe7fe7e3ffbffffffff0000000000000000000001e38c0f83e3800000000000000000ffffffffffc0000000000fc7c7007fff0000001fffe00000000000003ffffe0fff8fffffff3ff3ffffffffffff07c1c7ffffffffffffffff0
  | 1, 12 => 0xfe39ffc0003f003fff000fffc77fffffffffffff801ffff9e7ffe3bfc3f071cfff6fffffffffff8dffbffffffff80007ffffffffffffffffffe39fffe0e00003c3cf3cfc7c7787fffffe0001fffe0000007ffffc03fffffffffffffff0f3cf3fffffe1fc73fffc1c7e007ffe001ff000ff
  | 1, 13 => 0xfffffffffffffc3ffffc0ffff87fffffffffffffffffffffffffffc03ffffe00000fffff0f0003fffffe1ffffffffffffffff81f81ffffffffffffffffffffffffffffe3736e60000fffffffffffffffff800003ffffffffffff0000f0f0003f0001e1ffffffffe07ffffffff81fffffff
  | 1, 14 => 0xffffffffffffffffff000ffffffff80003e0001f8001e180001c0003ffff800ffc0fffffffffffffffffffc700000007e000000001fff8e00fffe003ff000fc3fc0fc0007f87fffff001ff800000000000000000003fe7e0fff8ffffffffffff1ffdfe1f800000007fff800000000ff000
  | 1, 15 => 0x1ffffffffffffffffffffff8f8ef0
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x2557f80ba1c992bc3c0c3fc160f87ffffffffff2495555d75c92126a800000000006db55551451b6f6cab124a494a56ffffffffffe9050600fffe921084bfffd554514fffffaaa24024a52809241fe000012cac3fcb0c7e0b8282495f0f3cf3f0f0de024978e739b71c66665965c6e6dcc
  | 0, 1 => 0x365bff3bcdb9e33f3ecb2ff776fe0000b6f7bda0001555d75800002abffffffffff924aaaaebae490935536dfcf7bdffffffffffffd6f6fccfffe921084bfffd554514fffffaa9b2d4908425cf18a8a2087fbbb550b8e7e0f8382495f0f3cf3f1f1de09f8092ffe025f87f81f804bff0ff
  | 0, 2 => 0x124a821084bbef5554514effffaa971c4808020492aa0a28a7e3e39426dba084212ffff5551453adede89e9212400007e902aa8001ff2b055fffe921084a492800000092424807a48ffe5281fa41fff8007fcac3ff3695b7bdedffffffffffdb6f6dffffffffffffdb6ffd7fffffcfcffa
  | 0, 3 => 0x892524a52b7ffffffffff48283007a48ffe5281fa41fff8007fcac3fffffa484212924a000000249092005863f05c14124af879e79b0506a02e39f83e0e09257c3cf3cfc7c778171c4ae8baa492ab4baebfe3e39689047e028002495f0f1453f0f0de05863604814124af879e79f878650
  | 0, 4 => 0xf49092252b7f481554aebff9582ae4d2006219230e60609a68044480d3f0125ffc04bf0ff03f0097fe1ffe923ff94a0484ad556a2924506aa365bff3bcda0822a2a8a292424d4171cfc1f07092414b451448e0e2959247e529406d20fff0003f6561ff124a494a56db6ffd7fffe9050600
  | 0, 5 => 0x2e39f83e0e09257c3cf3cd86875005b7001ad7e05be0007ff80353c034718080202db6a05000000e0e20be921b694a07e907fa8001ff2b0ffd1c607c1f1f6da83c30c30383887cdb7f3def7f2495555d75c1212623d247ff29409000aaac00248001540002dbdef6b6daffffffedb7b6ff
  | 0, 6 => 0x124beffffff8e33bbbefbe3736f7171cfc0d020492be1e28a7e3e3bc2c0feda003fb40f00fc0ff6801e005c73fbfefe924afd7fffff8f8efab011b680002d00003f000da000007ffffffffffffffffffffffffffffd247ff2940d920ffac002de561feedb5b6b5a9000000000016faf9ff
  | 0, 7 => 0x2e39f83e0e09257c3cf3cfdfdf7ab2480c2108000000000000a4240cf47181a0687db6a0f0c30c0e0e20bffffffffffffb57fff5d7ffaf9fffdb5ffef7b7ffffffffffffbdb7f971cfeff2f0492bf5ff9e7e3e3bea24949294adffffffffffd20a0c009d0092fca024d87f81e004bfb0ff
  | 0, 8 => 0x1682e0a00002828a28000005027e024bff8096c1fe056012ebc3fc492fbfef76e38ceeef2cb8dcdbddfb6bffdef6fffffffffffb4506aafffffffffff6febfebfebb7ffcffe7f2b6fffdb2495555d75802102a93f01256b404bf0ff0140097fe1fe16dc002109016f8000a2800d4f00
  | 0, 9 => 0xfeb9fffe5e3f6d7ffff3cfffdf7f9208fc050004801e1e0007e0a03c3d247ffbdedfd20fffebaffe561ffa38edfdff7edb557d75d607071af4fee497fffd2ffffc0fff25ffffffffffffffff2495555d75c92126abfffedad6bf924aaaaebae4909201e923ff94b6fe907ffe057ff2b0ff
  | 0, 10 => 0x4d80496f7012fc3fc0fc025bd87fd81fdb4007f681e01f81fed003c0347180d07c2db6a0f003000e0e21e5c73f07c1c124af879e79f8f8ef0124bc739cdbbef7776db6effffee971cd81a070492be1e79e7e3e3941db6b6d6b5200000000002d9593f59fcadbfff6ffffffffffedbff6ff
  | 0, 11 => 0x2e38d83e0409257c14f14fc7c7787fffffed6a5fffffffa8a7ffffffc2db800d69202df0003f5001a9e005c73f07c1c124af879e79f8f8ef0024a00108480000000000004248000000000000012a00028a0014180028a000d03800950003cf001a1c009fdc92ffffa5fd7f81fd64bff9ff
  | 0, 12 => 0x4fc6497ff1d2febfc0fc325ff8ff973dfc1f474492be1e79e7e3f3fc0b8e7f2f83d2495f0ffcfff1f1de0c921b294a036907fa8001fb2b0ff124bc739cdb8e77332db6e37b7e67fffffffffffffffffffffffffffc492fbfffff8208aaaebae0909354edb5b6b5a9000000000016faf9ff
  | 0, 13 => 0x124bc739cdb9e77736db6ef7f7ee7ffffd1f475ffffebe79e7fffffd7fffa484212ffff5551453ffffeab36dfcf7bdffffffffffffdffffdd000005c171400002830c30000005171cfeffbfa492bf5fffffe3e3bebfffa484212ffff5551453ffffeaa5efff07f5f936ff879ffff8fcff0
  | 0, 14 => 0x16dca5000002aab00000000550000000000092400a000000c0c014492f1ce736efbddddb6dbbffffba5c73f07c1c0000505145120808a0f491ffca503f6d7fff514ffbdb7f8925f3dce7fc71999de5df1b9b73347181f0342db6a0f0c0000e0e21e16d0006b5c016a8001ff800d4e00
  | 0, 15 => 0x4fca497ff492fc3fc0fc025ffcffe8e303e0f8fb6d41e186181c1c43c492f1cf7bfe38ccccbbef8dcdb99607f6d00095a07807e029b400f00b03fb6800fed02803f02bda004800925e39ce6dc71999965971b9b730b8e7e0fcbd2495f0f3ffff1f1de1fffd2421097fffaaa8a29fffff55
  | 1, 0 => 0x4fc0497ff012fd7fc0fd425ffb7fa7e024bffda97e1fe07f592ffc3fffffedad6bffffffffffff69a9e009fdc92ffe925ffff81fa84bffffffffe921084bfffd554514fffffaa80000000000db6aaaa28a36ded9566dbfbffffffffffffffffadedfddfb6bffdef6c92555575d724000aa
  | 1, 1 => 0x1460001a1c09280000c30002080581cdb40071680a01f81e6d003800492fbfffffe38ceeefbef8dcdbdda3080f82e2edb50786186070300f4fc0497ff012fc3fc0fc025ff87fd81adb4005b681e01f81fed001803fffa484212dbfa5501402dfff2abfffd2421097fb52aa8001ffaf955
  | 1, 2 => 0x1b4815540006d9582ab7fcfcbfff0dfebffe7fe7efffbffd247ff2940fd20fffc003fe561fe24978e739b77d66eed965dfefddd124bef3fcfb8e33b3aebae3736f63248080000000000000000a42404400000094ad00000002bac0000000c920308420000000000002000022
  | 1, 3 => 0x124beffffffbef7ffffffeffffff971cfcbf2f0492be1e79e7e3e3bebfffa484212ffff5551453ffffeabe923ff94a07e92fffe029ff2b6fffdb5b6a52b7ffffffffffffbdb2a8925e7bdeedc71999965971b9b7b9bfe7e5fff80240aaa2ba2410915424978e739b75d666e5965c7e7dcd
  | 1, 4 => 0x124bc739cdb8e33332cb2e7f7eeea7e024bff8097e1fe07e012ffc3ff47181f07c7db6a0f0c30c08082145c71202008124aa828a29f8f8e504480496f7012483fc0ac0259587ffffffffffff2495555d75c92126a80005b7bded6db5ffffffdb6f6dfe16dc006b5f816f8001ffe00d4f00
  | 1, 5 => 0xeffdfdffff6db7febfffffc7e77d00000000000000000000000000000492f1ce736e78dccdb2dbadcdf99fb692400007fffaaa8a29ff7b6550b6e0035afc0928000aeb004248027f424bfff097ebfe07fe12fffbfcb8e7e0f8386db5f5f3cf3f7f7dea0000000000124aa828a28d878650
  | 1, 6 => 0xb6e0035afc0b68000feb006a4807ffffffffff2495555d75c92126a80005b7bded0000aaaebac000015489009294a024d87f80a004b7b0ff124bc7f9fdf8e333b3cf3e3736e77a4bffe528ffa55fff801ffcac7fe24949294adffffffffffd26a6c0a9d0092b4a024d87f80a004bfb0ff
  | 1, 7 => 0xaf3dfcbf2f7fffffffffffc7c7787f5cffff2f12001555d14492022a8c06a480012000000000024801201fffffffffffffffffffffb4d4faafffffffedebffffffff3cfffffffb7fcfcbfff097e1ff47f45affe3ffffe7fffff8fff5ffffff3ffffdfffffd2421095b6fa828a29fcfcf50
  | 1, 8 => 0x892524a52b7ffffffffff6dbdb2aff5cfd1f071fb6bebe79e7ffefbd7ffffe8fa3ab6dff0f3cf3f9f9fe0dff120210837faaaa8a29fbffe55ffffb6b5afffffffffffffffffaaa7e024bff80dfebfea7ea36ffdbfffffb6dffd2ffffff53f53ffffffe9f82dbfff6a5f87fd7fd64bff0ff
  | 1, 9 => 0x259582afffafffffdbffffffffffffffdbffffffe8fa3a924aa0a28a249093400002490016800000560560000000000000000009014014014480030037fc6cbffa0dfebfea7ea7efffbffff47ffffc0fff0fffff03fffe1ff7effff7fdfffffffffffffefeffc
  | 1, 10 => 0xffffffdad4bfdabfff000ffd7cffc803034000f201400180181000403ffffffffffff6afffebafff5f3ffffffffffffffffffffffffffffffffffffffffffffffffffffffffff800024a52800000000000000002abffffe8fa3afffff5f3cf3fffffebff7bfffefeffffffffffffffbeff
  | 1, 11 => 0xfffff7bdefffffffffffffffffeefffffffffffffffffffffffffffffffffff6b52924aaaac0024909355a38c0f83e3c9250506186040410affffffffffedb7febfffffe7e7fd7fff4908425fffeaaa28a6d353c03ffffedfffafffffff3ff3ffffffffffffd7f5ffffffffffffffffff5
  | 1, 12 => 0xfeb9ffda543f6d7fff514fffdf7ffffffffffffffffffffffffffffff7fbfbffffffffffffffffbfffffffffffffffffffffffffffffffffffeb9fffe5e2d257ebff3cfe7c77d7fffffed6a5fffffffa8a7ffffffffffffffffffffffffffffffffffffd73fffcbc7e907fff451ffab8ff
  | 1, 13 => 0xfffffffffffffebffffebffffcfffffffffffffffffffffffffffffffffffe86a12fffff5f1453fffffebffffffffffffffffffffffffffffffffffffffffffffffffffb7b7f74492b6f7bdbffffffffffa4141aabffffffffffb64afafebaff9593f5ffffffffe97ffffffffa9fffffff
  | 1, 14 => 0xffffffffffffffffffffffffffffe84003e0281b2401e180001c0c03ffffffffffffffffffffffffffffffd712420087edaaaa8a29fffbe55fffedb7ff4b6febfc0fc0b7ffcffffff6dbffa52495540560492126abbff7f7fffdffffffffffff7ffdff9fc80021007fffaaa8a28dbff655
  | 1, 15 => 0x1ffffffffffffffffffffffcfcffa
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 113 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 113 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 249 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 249 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 249 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 249 then wireAt i else 0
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
  | 5 => 2
  | 6 => 32
  | 7 => 715
  | 8 => 632
  | 9 => 28
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xacf17b615d5dd4d5
  | 6, 0 => 0xff57df3bfd14ad5ff4e6411fe469d788de60d059d4937518cb9793ddc8669b8cc69d7318b9fc6a7ca60ee3ffa575b5baa1da969e98dcb93b9762bdc78f9bd68889134ef08903433f78e77e5a6440465957d8a95045b62ae9458c695342a0d0b93e2c02e03768ac9730b380b31f7825da1f4152fb0d457036082c0685053c4112
  | 7, 0 => 0x18ed4a0d18b84a5018b8204617e62cd317bf34b4175808f017219a4d16bc4541166030cc16338ce715f90cac15e7beba1536f5a0152e33751455064213f7d32513db80c413c0d07813525e1412373fbc12344f22122b43041217d218120d0f3e11ed677b1090d4930e262e370e02eb100cf472090c51f0e90c33e2950b20270b0a6f5a3009d4292b09cbe13e0975d7d2091a900408ff05a50854b334079798d60703f3cf06702c4b064302cb05c9aa8f04c274a204bc783904149159034829b80313334202d6b59702c36ffb0285c8da0217769f01e3fbdb01c1d4af01c0a2e70184448501701e9d014b17eb00eb1ce200e3454100ddacaa00dc2c9a00b040de
  | 7, 1 => 0x29ffda8d29e3487528ba906128a985ec2899f5ac2891e9e228727a44283e128928025eef2780561126d21f012699e792268b5817267858ab265d76572604191425fbf88525c8bcd825771f2b24b2ba8123d66c0123bd7fd623ba3a9923b2bb5a23aa150623a126b0237c273323622185231151c222ee679721f97daf21d7fe3c216f51192141864720e96d8520ae5540208cfc252086e9f02014f6c6200418631ff036351f83d1e61f384a711eb039801e9c7e4d1e01f7391cfd03641cbc460c1caf01861cadccc41c9b82401c1b4f211c0f84c21bf5e1041b8667f21b591b101ae869901abab82519f6988819edad7f1931313f19230430190d62d619011df9
  | 7, 2 => 0x449cab7f446036eb43da535743d8741d43c3903843c02be143161321425cbab8413982974128b8583fa462ac3f3526313f29a9003ec585cf3eb4c52e3e5784fc3e16d9033d97b5fa3d53b7463c4208bf3c325f363c1464d73c01a6cb3b8dcaae3abb8bde3a7ddcbe3a3aec3a3a12801f395d73d23927368d3878e26b37e6fc0437a127133734ec33370cfcf836e9b4de3652973f362166ce35d2ac5934fde58b34d5f650342ef2dd3416267d33a2557d327d376f32607e9c31e788883171993f3151dea330e893b330be633530b1fb2c30166e86300a2b2a2fce003c2f4f3ae72f30353c2e2d98992dc2b55f2d8fa4172d36a8552cfc46522c46766c2ba14e5f
  | 7, 3 => 0x5e6eae5b5e21f32a5e1458e55e0501665dfc1d035ddd122b5dbf7c615d8b50955d7f1dd25d41aa925d2738d75d2251fb5cc82cfa5cc5affb5c19f3645b8875b95ae63bb05aa9b1995a3f1ea55a25d20559fde2ca5821f3d6581f726857d39ac25756bf3657105f8757070c4f560b054655e5f96d55cf124055be50ef556324d5555b6abc553a35f45482070e5442c47553f4d42853e2c52953d021ab53874a4752bede43529eb812508cb812505c8c795020cc434f39a49c4deb8f024deb255e4dcababa4d5727714d029df44cdeec904c1affd44af7ca634a80849f4a50ca2949dd75b7494dc8ea491384b7490b66d847b982b8471f10cd467018b6453a4809
  | 7, 4 => 0x768628ac76497d337609b9cf75a999bc7567283f754e146e746f14e6744c28c073a2ad4573631c917347d38f731dec597318b350722e46e5722a8a6e71b92228719899b97145a06f70abd6ca6e94f3716e40c3be6de78ef06da1d0876d25bd346cf2899a6c85ab036c8448876c1d2efc6af397156ac05b686a40c5b769e6285468c92074687ffb5a685f1858685d43256814f3506809bf0f679e92206770f194675cdf6966c92d046606f8f3659035e764e7d4c564e4a61b6458954e63e67dd563e0daa363d7187c63662833631d797862d1bbfe62ccf2c46200c306610e0eaf6107235260e16aca60b1a4a15f8d5de55f57bf115f2345085f02e4255ef28c9d
  | 7, 5 => 0x8bcf54e98b4205528afb01f28ac96ee18a6c67b389a8159288d0d8398861bad6880948ff86a4b7d68698f625867a875886798d9d84f56da284f1a8d8848f9194847892e4846c584a845a8e8b83bdb7d783b3d1098395fa12832734518285c6918250d81882483f6781e2ca1680b06233801ee4e37ff077797fcc1aaf7fbbfeb07fabc36e7f16c98d7ebd748f7e36f1407e0913087de7de3b7d96e0037d6c15fc7d595e407d58310d7d2b15527caee35a7c8e66227c5a822b7c09507f7c049b887b7562417b3c6fc47b2246947b205a2c7aa4048c7a7bde1f79cd94e079a807f8790c87ae78c80f8378af36c178975718786cfde4785591a877eb92b5775bb929
  | 7, 6 => 0xa1bba7cca1805d3ea17419bfa0c6f4779fdc26a59f22ad409ef5815a9edafe179ecfa8da9eb04ee49e9673539e103f359df5cf459ddb5bdd9da51ffd9d94ea5e9d693aad9d5e80fc9d1992669d1299bd9c5450049bdba5659b8fb2109b1fd6049b02a3d69ab5ef7f9a9081629a8f70539a71029c9a552cae9a53094c99eba472993a630598d14287987ee8d797acbdb1979656a296e4dc7b96c9241494f64d129414be2693e0da4193da54a19254013c919a97cf9110daea90faa97290a7af9c9066cae39058f42f8f9cdb348f212ce38f0e14ce8ef38f198eec82708ed7b53c8eb24bdd8e70a8f48e112fb38deb1aab8d31ab898d2b7cd68c5bedf68bee0bd7
  | 7, 7 => 0xb9375b9fb8c50f40b89a4bd5b88be143b846c6edb7f81430b7f16464b7a1f54db78e6097b777c4cfb7599c14b739b4d9b63d3effb5cf45d4b5c10d88b5a4d64fb5a174f8b57b861fb56e394bb3dc40a1b398956eb37096aeb2df2d80b2b73e45b1c24a7fb17be717b0d2a5a4afbc9eafaf95b2a8af842c8dadc0bf04ada54cd5ad87244facf9655dacc838f7ac82173dac124d99abb50135aba21d90aae116caaa91324faa5056b2a9f54c86a9430d46a8b2df49a8aa1022a8651b91a84c7657a7d1140aa6eefa16a6d67604a67bea5ba5e05e28a5b5c75aa50d1fa2a4dddfcfa4d3afe8a3b43106a30fcab5a2d4b0bba2b7fc6fa24ecd27a231eccca1d88848
  | 7, 8 => 0xd3c0abc0d3984e2ad28a48fcd1f036bad1b12bfdd168923cd13bee57d0dc7e4fd09f043ed0344fcdcfb91ec9cf765337cf5d67b2cf1008b0cec931e8ce143b7dcdf784aecded8847cdd1fc9ccdcaa175cd679067cd3d5fe9cd203388cca371dacb37e1d1cae3e5e9c992ca3bc92a3de0c77d6521c6b2796bc6ac3bd8c5d24de4c57678aac5321e52c4dc8a9bc47b72c3c2cd0c77c22a08b0c1ae50e5c18604b2c1609695c11c134cc0f75b16c0ad0e6bc057779fc03691f8bf7ad17dbf4c849dbf40bc43be1065d6bdb64b1ebda6d551bd97bed8bd816734bd67066dbcdc24c8bcb49530bcb17961bc9c0c5fbbc864ccbb3418a8ba3f7f97ba286b0cb966b376
  | 7, 9 => 0xe5b081b9e580e850e563cd62e500e72fe4c862bae485ba91e453c108e44dda14e43dce63e3e840e8e3d9d697e3a2571ce3818e94e37f4679e36622a8e32cc6bae2e25028e2443485e0f8803fe05786c3dfcc4edcdfa25f33de5a3219ddf25f6fdd6ea5dadd1950dedd018e73dc9f5b07dc77b289dc71d6f2dc53bb0bdc4912cfdc420a23dc2f9540dc185a64db8792ffdb57c61adb126aabdae8fa02da7cd10ada706628da40abe1da094ce3d9c529f5d969bdaed9521e35d90c5cb6d8c02ba6d860e58bd80a149bd7eff94dd7b762f6d74b9fccd739dc77d72631afd723b091d6617c80d61d082dd600ba5dd5411c2fd4f9c91cd42d09d5d42cda16d3c5372b
  | 7, 10 => 0xfc5978d2fc29c4fafc09642efbc92630fb9c824bfb3647f0faa06856fa0eb0fff9bce6f2f9b12052f94729aef8b10098f8aa079bf86e9ce7f868353ef84907b6f7aedcd5f785e04af72cb833f70633a4f6be1b59f6b5523af6819ca5f64e45d9f54c801ef494a606f48dc47df47bcb1df3412ecff264f621f23d4da3f0b3f493f0b3b958f09c7637f06e3af4f00646fbef728f91ef505835eeceb410ee9f484bee573222ed8598dfed828e9eeca9b022ebbf6fd7eba62559eb7388ebeb693e5beb5b6847ead661aceab87239ea5f4cd6e9a35f3de973ebefe95de944e8d49d57e804970ae7db91d7e7c77049e776c717e772088ce6d02b6de6c11eb9e5eb0704
  | 7, 11 => 0xffdf9f6aff8ace07ff76e918ff68985bfe793a36fe213fb4fde618fefd8d0b63fcef2995fc86c718fc792c06
  | 8, 0 => 0x15ecdf7b1526407d144d75e413d5d6711398ef5013172ba712afea60127e084311f56dd811aa665d1133706110fb98ac100ddd370fd78a7a0f6b8a3d0f3fa5900f3ad1d20f0eb80d0ebc67fb0e0815b50dd52f760dcb36fc0dc84fe20c773f860c0d30c80bfe0a830b0609310abeb7b10a7b81a90a6e173a0a4627ff0a39349c0a2c156509362f25091c8009090539cd0833f08108132e7707db97c807d6e69c074f616d074f518406f85203069910f8068a022605dedabf053879fc04d92638048b09aa0449746d03c5ab72039fa6b5030b9f2e02b2e7c002aad2c5029f3d0302364b0c02211b0c01dbcf08011ae94c00e34df100ddf2a300274461000825aa
  | 8, 1 => 0x2efb36e42ee480802e5ad0f42c76797b2c54b4db2c15bd4a2b7606152b745f432b6edaf12b1fd4852adb030f2a709c152a4383fa2a03bd0c29c14690298a64c92946da27292cd5a028f77bf62877513827dc96a02770017727335ae826516308264ef7d72629e4ba2603f20d25cf8ed2254a64ef24ebbc0224adcced2417f12f2406283b23c8f7f12337f35b22cbe4a522a83ace2276c6452272cfa3224ab55920e76f151f598dcd1f233dd11e4a28f41dedaf2f1d29cf891c4f9d401c4397801c21cf931bfa5e071b7a5e6c1b23c1681afe2ed51afe09451a80a4a9194af0fa18f6971718d249fc188644d0182316f117beeb921795e897168f19c1164f3e28
  | 8, 2 => 0x462e36a1460f732745c4a49d455186bb45189047451304ac44cc331244bce07c446905d643007ac4429c681a41a5e6104127055141063c8740fbaa5140656172404f1c0b403c12c63f565a033ef803273e95daab3e050c1e3d79f0be3d5b38783d4653de3d421e443d156d413cecc7523c82caf53c72e43a3c47a3c83bef7fd43b833cf43b772aa23b6203c23ac240543a5d6d8d394fb8b4394f0793378e462f37839df3375cae6737599ab236703f89360b2631357b370535758c3a353ad8eb3539ee0d351f28e734f24128346df122340a2dc333fa8a6f32624d2e321af5983209bee431f62cad31a908833157935130f8a76830ef0df92fd2b83c2efd2005
  | 8, 3 => 0x611f4c95610435b360e283725f0070025ecd2f0b5ec4e5225e6fdd7c5dfdfb1f5d2be6265cd9d4965ccd19515c5a729c5b75e7395b642e405abc8ed05ab1743c5aa50f23595bcad858d9d41757897d1857071c3856f6dacc56d70d6f56cab36255802c59551bf51d54faa4b654e7127f547a381d53af9a6d53580fea52d9dbb3526dcb4f5259d3f65169f3c25148bef55146eedb50cbe8454fb656414f47666b4f402cf04f3dc68f4f23b3f54ee79c974ddd2f934d654bd94d4d1ae64d1f0d0a4c976bcf4c197ce34beff0934b8bd0864b7de2204b68370a4982a83a493fdda948c49ed047aa8650479eb2bf4745eed14732c7a14719203d46a00c7e465f8381
  | 8, 4 => 0x7610422375a33844758352767433b9e77432ac4a742490e174202eff73f2d57473c806ee731551ac723112c271df6540716e180b71246430709f29e06ffb47d66ff842d26fe334a96fbcfbd86efb5b9c6e9f6f316def1a866dc9ac696d9049156d7021b16ce1db266c3fb0cc6c2af9786be756ea6be59fe46b6945db6a9ca6ba6a865dcd69f7689d6990f250698745fb696c7d4d686b79bd6865a01267d1ec9567c38335679d2e7c670c27f966a83bea668492776673a3f36633c4bb661c891c65ac0cb865a9e55465a07173658d4dec6589e6d0657e3cb1650d018564551b28640b0b2163e0daa3632cf89862e4a82461ea5a3f61ba2ea6619d587e61437d3a
  | 8, 5 => 0x8d7050208d6196138ca08ee28c564a1f8c2c63ac8bd5dd3d8b44b64e8b313f378af104c38abc432d8a80765f891d8b7389162207890870db88e0c85d887d9a7e8836d17687d44ae6878f7c00878bfb7786a9c1b585618e778533b15685096e75847d64f584515c6283f51b858335bccb82fcaaae8245fc6c80bf2f29805cdfa18059a252800163fe7fd0a08c7f4e6f717f3218677e66cd0b7e22d36f7e1a41d17d7af2fe7cd1c3137cc8d37b7c5139427bf5a68f7bc5fc4b7b560a617b0410d47a7d51517a73dcc57a72d59579eed83c79eac4a479925e63796de2c779413ee278bbf1df781b5a2d7761408c775fe21d7703944876f5200b76ce8273769239d8
  | 8, 6 => 0xac03c689abd1ae2fab8343f3aa8f5ebaa9dcb0daa85be6eea854886da8249728a7b45779a787170ba7451c10a7325707a624e046a6132c8fa54897d8a5131d6fa503ab16a445f1fca390573ea2bcd0bba250b03aa1f93924a0580e3a9f7083209f665d639e80c2f39e7fde839e6b37349d88b8ae9d7dd3be9d74f3089d5b9bb69d1ccf2c9c2db8489af4a6149a6fb1559a6434249a24df7599eba47299e605dd99d191d89953801d98a02c33980b978697a08bf0976cea5a971576b3969dce7696598bf095f6170295a5e4029575775e9535e3b29430861d93ed392e92586433924c0e44916cbbed90bdf752904481bd8feaa4688ed83cbc8dbb17a38d8d8c8c
  | 8, 7 => 0xc6961c3bc5abd254c57678aac541960cc520b378c401c7bcc3c94e1ec397ce49c35c2706c31a71ffc24a4dcbc23db30dc1c961a3c1a17268bf932072bee9bc69beaa9bedbea0b357be9151c1be46a967be3cff8dbda79e73bd29a123bca76cc7bc1bf5eebbec2fc5bbe65413bb73ec4ebb57e24fbb4b2d4bbaf6b536bac7e909ba6412eaba5dd02cba193071b9a9397fb94a71c2b917cd8fb91526ddb8d96746b89cf869b87c35b6b7304f88b6d8d75bb6b87180b5f3d32ab3a73663b36f1e86b359fd8cb2716118b1935d20b1835a13b12b8a76b0ba412eb07988ffb074c118afe6373aafb0dd90ae97cbcaae13f666adeac070adb40031ac905a35ac0707d9
  | 8, 8 => 0xe5b3348ae591dc4ae4f1973be48b24f7e3e7eb29e39c45fae3693597e2b31bb3e1daa23be1b418c1e052c65fe02ff8c6dfdc66f4dfb9ecf3dd82e64bdd4e61d9dcdb46dbdcae7700db1011a3da3e4308da3bba91d9ce1a0cd9572f2ed8a178c2d8a058a1d85ec19bd702bf77d64c5e49d6069045d56e1b5dd56a2110d4faffb6d4029aa7d3803890d3261dd9d2ef3c3dd2cc32a8d12c9509d0a58c92cfe18f39cf2bfc21cf2a06eacee4c0d7cdfdc547cdd866edcdaa8891cd8669b3cd75390ecd1d64afcd087d4bccf611f9ccb1442eccaea0ebcba16045cb4cccc0cb078035cad798a1caada87dc88e04d1c8056c20c7b2b977c78ef939c74fc98cc6ff1725
  | 8, 9 => 0xff59cf87ff4ee851ff42f187ff27f417fe02d276fdf36a02fdcbb131fd22c8dffc481500fb8c9ad2fb7f6cb6fa8ae9a3fa15893bf9cf5244f9305a69f889789af8213c27f7e6f7f4f6b1a46cf65a6128f65271f2f5fca222f589f083f4ea3e47f4d53b27f4a87c20f422988cf3481209f2d2750bf2355aabf16dda4df110d2ecf0fa02bdf0cb414af0c94cbfefbf048eefa22a00ef56e089ed87fde6ed407379ed235708ec49cb77ec02065ceb937f53eada512aea5ac554e9ece1f0e98d012ee955a311e90c618ae8a34a82e8083267e7b46f4be7484ecae646e807e5b9d19c
  | 9, 0 => 0xfbb07c3ff98822def7e6f7f4ebbf6fd7d292fa8ecbc2a3a1c2f82f95be137c31b2f317faac905a35a31aba40a11191f49222e7707b9511f56aa615616992b6f763e0daa35c4f4d0e5c19f364586cdc5d475dbbe83dd5d1c12eaf1240227957f719d9378515d5932113753dcd0542e9eb
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x1082000000084100
  | 6, 0 => 0xe41aa601818018442480b02641886080000084100003024210121180424c0c000010820000000841010000042080000c83108100000108200000008410100302421010018442480800c221240484601093036010864181a118c424c0c000000000600320c4204000004208000184424808000010820000000841000030884901710d5300c0d08ca212606006048420242300849818000021040000000000000060484202
  | 7, 0 => 0x28005902880c000002020800000000020000042080800d535080c000900440600000000010000000002000000184080000108204000008410100000050810000000000c00c021a406000580e203000008208200000000014000000000a0000000001000000908100000000010006098040600000000050000009082000000000100000000000001640a20300000030810000000000c00001902080000000001
  | 7, 1 => 0x302421010010921080c000002820800000000000002a0a1018018045480c0000000000000010110200024031018008420080c0000188204000000000500000620820001600880c006c00440600000c4102002306a9018008425080c000002c206000000e10200000000018001903880c00c418a4060003802203000000000080000310408000000000c000000000000000000020001601880c00050244060000000003
  | 7, 2 => 0x14601018001203880c00001882040000144104000148a90180000000014000002c20400000000040018260101800000000100042014406004248420300000000018000000001800001902040000000005001aa6a1018011500880c0000000002000480e203003006a90180000038408000900c406002100220300000000028001504880c000000000a00000c4104000000000100000000014000b0144060000000005
  | 7, 3 => 0x38410000010820200000121040030062901800c102880c004a80c406000000000300000000028000000001400000000000000000002001920310180000320410000002c20400000061040002a0a1018018835480c0000000000003040220300000000008000000000c004c00c40600000c410400000000028000000000400000000000000000003000000708100000028410000b0244060000000001
  | 7, 4 => 0x308849010001630080c006001c40600000000030002c8a9018018045480c006a80c40600058842030010807101800000000100062980406000000a104000346010180000000004000000000200000000050018003101800000484080005024406000640e20300000000008008420080c00c0212406000000000500000090818009503880c00000000060000000005001302a90180000210400006481c4060000000001
  | 7, 5 => 0x18000a00880c000000c20400000c81020000000002800000000040042180406000180e20300000848810000000000000000000020000000005001086410180000000018000010820400058c12030000007081000004044080000000006000009410200108601018000001840800600aa406003540e2030000000002800000000040042014406000000000000000090820019503880c000c81c40600654c0203
  | 7, 6 => 0x30064901800c8310810002c8144060001802203000000000180000000014000000000c002101220300000000028009525080c000000000200000000000030262102000c035080c000000000a000000000600000000018018035480c00421a840600254122030000000000800c904880c000001c20600000000000000009082000004104100000208208000008410100000050810000000000400000000000000000003
  | 7, 7 => 0x1084a101800000000140000190204000580a20300000420810000a03880c00002082080000000001000000b081000002104040000000006000000000100000090810018831480c000000000600000c81040018a0510180000000004006a82440600058022030001c011018000a01880c000000000a000010110200000000008018835480c0062804406002604120300000090810018043480c00600244060000084102
  | 7, 8 => 0x1926410180000000000000000000a00000c810400000848810010d21080c00000000040000000001001aa6a1018001203880c00420044060000084102001826010180000038408000000000a000000000100000000018000000001000849084060000094102000142a9018000000000c00001882040004806203003006a9018008420080c000000000a000009410200000070810008400880c006c0044060000855203
  | 7, 9 => 0x12a4a101800c001880c00051a8406000640e2030000c8a9018000000001800c021a40600000000000002c071018000000000000c018a406000000000200000070810009815480c006a004406000000000100000000010005902880c000b18a406000000a10200000620810001601880c000000000c0000000001000000b0820000000000c004010240600028c02030002a0a1018018835480c0086980406002100a203
  | 7, 10 => 0x2c421018000000000400000142080000000002000000908100000320410000000000a0030406203000004a08100000320408000d1804060000016103000140910180000000014000000000c003000e20300000000000000000000c000722a4060000144104001800a9018018042480c004201c406000000000500000000028001621080c00090044060005855203001080a9018018831480c004212840600600c9203
  | 7, 11 => 0x2c6a1018000000000c000000000600324c820300000000018000000000c00000142040000084102000000000200000404408000000000a0000000003000000000280000000014000000c204000000e104000000908200000000008000002c2040061095203000000000280000048408006081c406000640e203000008488100000250408000b180406000000610400000820820000000000400001082040000000000
  | 7, 12 => 0xc01101800c130080c004202440600000000030012a4a101800000000000000190204000000000400130031018000000000800001882040005812203000000b0818010d02880c00000242040000000001000000000080000210404000000000200610d5203000140110180000000010000000000600600c5203001b04090180000000008000000000a00000000020021a011018000025040800000000020065109203
  | 7, 13 => 0x200000040410000502a406000000000000180091018000000000400070044060000000005000008208200000000008000002c20400354d420300000000028000000000400420244060000815203000000000180000000018000500c4060000144104000000708180000000008008c02a40600000000050013020901800c004880c00001882040000000003000004a0810000005841000c0192406000000e103
  | 7, 14 => 0x280000210404004a980406000000000600000070818018035480c000020220400300c9203001084a90180000000000000000000c00000000010002c051018008432480c00001902080000000001001086410180000038410000b21a4060060115203000004208000000000008000019020800000000040002c0110180000000018000000c208000280e20300000000010000003840800002122040030412203
  | 7, 15 => 0x280000320408000b01c406000000000300000000000000041041000421aa406000000a10200000000028000a04880c00000000060005815203000b20510180000310408000019020800000000050002a0a101800c503880c00c41aa40600000000040000c011018008430080c000b00c406000380620300000000028008020480c0000108200000000000500182601018008432080c00649904060000000001
  | 7, 16 => 0xb08180000000010002c814406002100e203000240110180000000000000000000c0002812203000000508100000000004006000c406000000000200032071018000000000c000018820800610c92030000080881000000284080000000006000480220300108071018000001840800070aa4060026055203000000b0820000031040800000242060000000004000000000280000000014006a980406006010d203
  | 7, 17 => 0x212421018000a25480c0000000000000000000100014649018001201880c00421004060000144104001a80710180000000014004a8044060000014104001b001101800000000080042128406000000e10400000000018000000001400648044060036041203000000b0810001601880c00c418a406001640a2030000000003000d401880c0000000004000000e1020003207101800c003880c00050244060000000002
  | 7, 18 => 0x1aa601018000000000400090aa406000010910200000000028000000000c000000c208000008410200000000028008402880c006c10a4080000016102000000508200000404408004c00c4060000006102000000000000000250408000000000200354d42030002c0910180000000014000002c204000480e203001080110180000000014000000000a000000000100000000018000000001000628244060000101102
  | 7, 19 => 0x1302090180000424408006002440600600c9203000000308100000038410000000000200300c820300318849018000600880c000002c20800600c5203000000508100000310408000001c204002101220300000000010009525080c006a8144060026055203000000000180000018408000000000000000c4102000004a081000d500880c0000212204000000a10200014601018001604880c00001082020021012203
  | 7, 20 => 0x2800000000140000000004002101620300000000028001235080c0000024204000000000500000000020001a30080c000501c406000000000600000000018010d03880c00c022a40600000c410200000000018018042480c000000000200000841020001c0110180000310408000b12a4060000000002000000000180000048408000500c40600058c920300000000008000000000c00002022040043406203
  | 7, 21 => 0x90820008020480c000a81c406000000a10400000420800000000000c000000000000000c8102001808a90180000000010000002c204000000e1030000000002800c932080c004218040600634162030001c031018008445480c00000000020000000005001aa0b1018000000001000000000040005406203000000000080000000000000002c20800210c8203000006408100000058408000b1804060000000000
  | 7, 22 => 0x5840c006090840600000c8102000140110180000000014000019020800000000030002c031018000000000c00000000040000016104
  | 8, 0 => 0x4288180000000010000000000c00000000040000000000800000000080000000004000000000000000010818000000000c00000aa206000000e10300000050818000000000800000000060000000001000000308180000000008000021a206000000000400000640818000035440c00000042060000101103000000000200000214410000001c206000000000000000000018000001840c00000142040000000002
  | 8, 1 => 0xb0810000000000000000000080000000004000008a8818000001840c000000c208000009510300000000008000002840c0000000008000000000400000000010000040440c0000108206000000000100000000018000003840c0000000002000000000200000000018000000840c00000822060000016103000000000080000000000000002420800000c810300000070818000005840c000001c2060000002103
  | 8, 2 => 0x308180000000014000000000200000c91030000000001000003204100000000006000000210300000000020000002840c000000000a0000101102000000000100000000014000002c206000000000200000000020000035040c0000004206000000000200000608818000000000800000000080000000005000000a8818000003840c00001802060000016103000000708100000000004000001c2080000084103
  | 8, 3 => 0x848818000041440c00000000040000080103000000b082000000000040000192206000008410300000000028000000000000001aa2060000012103000000a8818000025040c000001c206000000000300000000010000004840c000002420600000c410200000000020000005840c000002a206000010110200000820820000002840c000002c208000000000600000090818000000000c000020820800000c8104
  | 8, 4 => 0x8000000840c000010220600000811030000000001000000000100000000004000000000100000090818000000000c00000282060000012102000000b0810000002840c0000000006000000000300000000010000005840c00000000040000000002000000b0818000035440c000022a206000000e10300000820820000030040c0000180206000000000500000000020000000000000001902080000104104
  | 8, 5 => 0x28000015440c000018a2060000000002000000000180000404408000019220600000000030000064082000000000080000180206000000000400000000008000000000c0000000004000008410300000070818000030040c0000014206000000000300000000010000021040c0000000006000000000200000000008000002840c000000000a0000000001000000000100000000010000000000c0000016103
  | 8, 6 => 0x280000000010000000000400001011020000007081800000000080000190206000000a10200000620810000003840c000010a20600000c11030000000001800000000100000202206000000e10400000070810000010440c00000aa2060000006103000000708200000018408000000c206000000610400000000020000035440c000000c208000008410300000000008000000000800002082080000014103
  | 8, 7 => 0x7081800000000040000000006000001210300000000028000043440c00001802060000000005000004a88180000000010000001c208000000000500000620810000001840c000001c2040000000005000000000280000000010000001c20800000c81020000001081800000000080000000000000000000000000868818000005840c000000c208000000210300000050818000003840c00000000080000000005
  | 8, 8 => 0x100000404408000000c208000000000200000050818000000000800001082060000000005000006488180000000008000001420600000d410300000030818000000000c0000000008000000000500000608818000000001400000000040000002103000000000280000000014000002c204000000000100000000010000000000c0000004206000001610400000000008000000000000000000080000016104
  | 8, 9 => 0x50810000025440c00000000060000006103000000000100000310408000021a206000010910300000000010000004840c000000c20400000c0103000004008180000048410000000c2080000000004000000908180000000008000002a2060000094103000000b0820000004840c00000000040000000002000000708200000000014000001c2060000015103000000000080000000008000001420800000c0103
  | 8, 10 => 0x408818000000000c00000242060000000004000000b081800000184080000082206000000000300000000010000005840c000001c2060000014103000000000200000424408000000000a00000061030000000002000000000080000014206000000e10300000848818000041440c000002420400000841020000000002000000000080000000008000000000500000828818000000000000001282040000000001
  | 8, 11 => 0x20000000000c000000000800000000030000080881000000584080000100206000000000400000090818000031440c000000000a00000c510300000600818000000000800001802060000016103000000000000000000014000022a20600000000010000042081800000000140000180206000000000200000000018000000000c00000000020000016104000004208180000028408000001c2060000000004
  | 8, 12 => 0x10000000000400000142040000000005000006408180000000008000001c20600000000000000042881800000000100000024206000001610200000000030000030040c000000c20400000551030000062081000000000140000000002000000a10300000420818000001840c000000000800000d510300000000020000002840c0000004206000001610300000000010000000000400000000020000002103
  | 8, 13 => 0x50818000000840c000000000a000000000400000070810000030040c000002c206000000210300000090820000000000800000000080000016103000004208180000048410000000000a00000000020000000001000000000040000000002000011510300000600818000002841000000142080000012103000000000100000000010000000000a0000000002000000000080000048408000000000800000d4103
  | 8, 14 => 0x10000000840c00000aa206000009410300000030810000043440c000000000a00000000020000009081800000000040000000004000001510300000000010000001840c0000000008000001210400000000028000032440c00000000080000000004000000000100000058408000000000400000c410400000050818000002840c000000000c0000000002000000000280000028410000000c2060000002103
  | 8, 15 => 0x18000005840c000002c206000000210300000050818000003840c0000000004000000000400000608818000010440c00000142080000000001000000b0818000003840c000000000200000c010300000000018000042440c0000000008000000610300000050818000040440c00000142040000000004000004008180000000014000000c2060000000005000002a08200000000008000000000a0000000005
  | 8, 16 => 0xb0818000000000400001282060000016102000000000080000000008000001c20400000c01030000005081800004044080000000008000000000400000600818000021040c000012a206000001610300000000020000000840c0000000006000000000000000000010000021040c0000004206000008110300000000018000005840c0000024204000001210400000000008000000000800000000080000014103
  | 8, 17 => 0x280000000010000002c2060000000002000000000000000000014000000000400000121030000001081800000000140000024206000000000500000000020000030040c000010820600000000040000007081000000000140000000000000000610300000000028000000000c0000188204000000000300000050810000000000800001a82060000000004000006088180000000010000018a2060000000003
  | 8, 18 => 0x18000002840c00000000040000000001000000108180000000000000012a2060000000003000006288180000000008000000420600001041040000000000000000484080000190208000000000100000070818000004840c000001c2060000000001000006008180000000010000020a206000000000500000428818000002840c00001082060000000004000008a8818000030040c000000c206000000a103
  | 8, 19 => 0x6008180000000004000000000a0000000002000006a08180000310408000000c2040000084103000000308100000048408000002c2060000000001000000000280000000004000000000a00000c010300000000020000004840c00000142060000000005000004208180000000008000001c204000000e103
  | 9, 0 => 0x1000000000100000000008000000000300000000018000000000c000000000800000000030000000001800000000080000000006000000000300000000018000000000c0000000006000000000200000000018000000000c0000000006000000000300000000010000000000c0000000004000000000200000000020000000000c00000000060000000004
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 11 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_93 roots_93 6 s ws hint
  | 1 => checkCutEntry dom_125 roots_125 7 s ws hint
  | 2 => checkCutEntry dom_123 roots_123 8 s ws hint
  | 3 => checkCutEntry dom_126 roots_126 9 s ws hint
  | 4 => checkCutEntry dom_95 roots_95 8 s ws hint
  | 5 => checkCutEntry dom_115 roots_115 6 s ws hint
  | 6 => checkCutEntry dom_94 roots_94 6 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_93 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_125 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_123 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_126 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_95 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_115 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_94 _ hc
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
private theorem z6_16 : ∀ i, 16 ≤ i → i < 30 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 14 16 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 30 → Z 6 i = true := (range_split z6_0 z6_16)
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
private theorem z7_432 : ∀ i, 432 ≤ i → i < 447 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 15 432 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 447 → Z 7 i = true := (range_split (range_split (range_split (range_split z7_0 (range_split z7_16 z7_32)) (range_split (range_split z7_48 z7_64) (range_split z7_80 z7_96))) (range_split (range_split z7_112 (range_split z7_128 z7_144)) (range_split (range_split z7_160 z7_176) (range_split z7_192 z7_208)))) (range_split (range_split (range_split z7_224 (range_split z7_240 z7_256)) (range_split (range_split z7_272 z7_288) (range_split z7_304 z7_320))) (range_split (range_split z7_336 (range_split z7_352 z7_368)) (range_split (range_split z7_384 z7_400) (range_split z7_416 z7_432)))))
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
private theorem z8_384 : ∀ i, 384 ≤ i → i < 391 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 7 384 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 391 → Z 8 i = true := (range_split (range_split (range_split (range_split z8_0 (range_split z8_16 z8_32)) (range_split z8_48 (range_split z8_64 z8_80))) (range_split (range_split z8_96 (range_split z8_112 z8_128)) (range_split z8_144 (range_split z8_160 z8_176)))) (range_split (range_split (range_split z8_192 (range_split z8_208 z8_224)) (range_split z8_240 (range_split z8_256 z8_272))) (range_split (range_split z8_288 (range_split z8_304 z8_320)) (range_split (range_split z8_336 z8_352) (range_split z8_368 z8_384)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 32 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_32 : ∀ i, 32 ≤ i → i < 34 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 2 32 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 34 → Z 9 i = true := (range_split z9_0 (range_split z9_16 z9_32))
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

def target (x : Fin 7 → Bool) : Bool := (340282366920526144219238227565703331840 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 3]⟩, ⟨.or, [5, 7]⟩, ⟨.and, [6, 8]⟩, ⟨.and, [3, 6]⟩, ⟨.or, [5, 10]⟩, ⟨.and, [1, 11]⟩, ⟨.or, [7, 12]⟩, ⟨.and, [0, 6]⟩, ⟨.or, [13, 14]⟩, ⟨.and, [4, 15]⟩, ⟨.or, [9, 16]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_100074__k11_aux

theorem PEqualNP.Outside.V_meta_100074__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920526144219238227565703331840 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920526144219238227565703331840 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_100074__k11_aux.upper, PEqualNP.Outside.V_meta_100074__k11_aux.lower⟩
