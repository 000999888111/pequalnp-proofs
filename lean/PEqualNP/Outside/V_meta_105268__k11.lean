import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_105268__k11_aux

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

def dom_51 : Nat := 0xf000f000f000f
def goal_51 : Nat := 0xaaaa888888880000aaaa888888880000aaaa888888880000aaaa888888880000
def roots_51 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_55 : Nat := 0xff00ff00ff00ff
def goal_55 : Nat := 0xaaaa888888888080aaaa888888888080aaaa888888888080aaaa888888888080
def roots_55 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_59 : Nat := 0xf0f0f0f0f0f0f0f
def goal_59 : Nat := 0xffaaff88cc880000ffaaff88cc880000ffaaff88cc880000ffaaff88cc880000
def roots_59 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_115 : Nat := 0xf000f000f000f000f000f000f000f
def goal_115 : Nat := 0xffff8888ffff0000aaaa888888880000ffff8888ffff0000aaaa888888880000
def roots_115 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0xffaaff88cc888080ffaaff88cc888080ffaaff88cc888080ffaaff88cc888080
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_119 : Nat := 0xff00ff00ff00ff00ff00ff00ff00ff
def goal_119 : Nat := 0xfffff8f8fffff0f0aaaa888888888080fffff8f8fffff0f0aaaa888888888080
def roots_119 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_123 : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
def goal_123 : Nat := 0xffffff88ffff0000ffaaff88cc880000ffffff88ffff0000ffaaff88cc880000
def roots_123 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xfffffff8fffff0f0ffaaff88cc888080fffffff8fffff0f0ffaaff88cc888080
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_51
def pairsG : List (Nat × Nat) := [(3, 19), (3, 35), (17, 19), (17, 49), (18, 19), (33, 35), (33, 49), (34, 35), (48, 49), (50, 51)]
def r1sG : List Nat := [3, 3, 17, 17, 18, 33, 33, 34, 48, 50]
def r2sG : List Nat := [19, 35, 19, 49, 19, 35, 49, 35, 49, 51]
def mpG : Nat := 0x3ff
def pool6G : List Nat := [18705139442451]
def xsM : List Nat := roots_51.map (· &&& dom_51)
def goalM : Nat := goal_51 &&& dom_51
def NN : Nat → Nat
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x29c5ac2a
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf000f00000000f0000000f0000c000c000c000ca000a000a000a
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xe44
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 12
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 52 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf831ca4c6f
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfab5dadfff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 10 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 10 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_51 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_51 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16)], [(0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14)], [(0xcccccccc00000000cccccccc00000000cccccccc00000000cccccccc, 30)], [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xcccccccc00000000cccccccc00000000cccccccc00000000cccccccc, 30)], [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_51 == dom_51) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_51 goalM u ys) : RunD dom_51 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_51 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_51 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_51 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_51 roots_51 goal_51 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_51 goal_51 := by
    have h0 : isConstB dom_51 goal_51 = false := by decide +kernel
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

end S_51

theorem low_51 : Lower dom_51 roots_51 goal_51 5 := S_51.noCircuit

theorem low_55 : Lower dom_55 roots_55 goal_55 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf000f000f000f0, 3, 7)] (by decide +kernel) (by decide +kernel) low_51

theorem low_59 : Lower dom_59 roots_59 goal_59 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf000f000f000f00, 18, 26)] (by decide +kernel) (by decide +kernel) low_51

namespace S_115
def pairsG : List (Nat × Nat) := [(3, 19), (3, 35), (16, 80), (17, 19), (17, 49), (17, 81), (18, 19), (18, 82), (33, 35), (33, 49), (34, 35), (48, 49), (48, 112), (50, 51), (50, 114), (64, 80), (65, 81), (66, 82), (67, 83), (67, 99), (96, 112), (97, 99), (97, 113), (98, 99), (98, 114)]
def r1sG : List Nat := [3, 3, 16, 17, 17, 17, 18, 18, 33, 33, 34, 48, 48, 50, 50, 64, 65, 66, 67, 67, 96, 97, 97, 98, 98]
def r2sG : List Nat := [19, 35, 80, 19, 49, 81, 19, 82, 35, 49, 35, 49, 112, 51, 114, 80, 81, 82, 83, 99, 112, 99, 113, 99, 114]
def mpG : Nat := 0x1ffffff
def pool6G : List Nat := [18981091091219, 73883673907219, 19109435887665, 106940679131939, 18706216472595, 106869022740529]
def xsM : List Nat := roots_115.map (· &&& dom_115)
def goalM : Nat := goal_115 &&& dom_115
def NN : Nat → Nat
  | 4 => 1
  | 5 => 4
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x860f88af
  | 5, 0 => 0xd568ac5aca06959dc126c7ad79692292
  | 6, 0 => 0x3e6b0387
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0000000f0000000f0000000fc000c000c000c000c000c000c000ca000a000a000a000a000a000a000a00000000f000f00000000000f000ff0000000f0000000f0000000f0000a000a00000000000a000a0000000080008000800080008000800080008f000f000f000f0000000000000000
  | 0, 1 => 0x50005000500050005000500050005f000f00000000000f000f00000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x32104
  | 5, 0, 0 => 0x836905865705365205365405
  | 6, 0, 0 => 0x836505
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 20
  | 5 => 24
  | 6 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 116 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xffc381e39930cda06760f80ff003c7e1800c00180007ff8000
  | 0, 1 => 0x325f989f07f00
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x5402816b9972dda5ef60780edabfd7eba0bc49584a97ffd0a4
  | 0, 1 => 0x225a109f87f12
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 25 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 25 (i % 8)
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
  | 5 => 3
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xc3829f773e6b038703f3cc3b
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 3 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_51 roots_51 5 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_51 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_115 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xcccccccc00000000cccccccc00000000cccccccc00000000cccccccc, 30)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_115 == dom_115) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_115 goalM u ys) : RunD dom_115 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_115 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 4 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 4 0 = true)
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
  scr dom_115 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_115 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_115 roots_115 goal_115 7 := by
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

theorem low_115 : Lower dom_115 roots_115 goal_115 7 := S_115.noCircuit

namespace S_63
def pairsG : List (Nat × Nat) := [(3, 7), (3, 19), (3, 35), (5, 7), (6, 7), (8, 40), (9, 41), (10, 26), (10, 42), (11, 15), (11, 27), (11, 43), (12, 44), (13, 15), (13, 45), (14, 15), (14, 30), (14, 46), (17, 19), (17, 49), (18, 19), (18, 26), (21, 23), (21, 53), (22, 23), (22, 30), (24, 26), (24, 56), (25, 27), (25, 57), (28, 30), (28, 60), (29, 31), (29, 61), (32, 40), (33, 35), (33, 41), (33, 49), (34, 35), (34, 42), (36, 44), (37, 39), (37, 45), (37, 53), (38, 39), (38, 46), (48, 49), (48, 56), (50, 51), (50, 58), (52, 53), (52, 60), (54, 55), (54, 62)]
def r1sG : List Nat := [3, 3, 3, 5, 6, 8, 9, 10, 10, 11, 11, 11, 12, 13, 13, 14, 14, 14, 17, 17, 18, 18, 21, 21, 22, 22, 24, 24, 25, 25, 28, 28, 29, 29, 32, 33, 33, 33, 34, 34, 36, 37, 37, 37, 38, 38, 48, 48, 50, 50, 52, 52, 54, 54]
def r2sG : List Nat := [7, 19, 35, 7, 7, 40, 41, 26, 42, 15, 27, 43, 44, 15, 45, 15, 30, 46, 19, 49, 19, 26, 23, 53, 23, 30, 26, 56, 27, 57, 30, 60, 31, 61, 40, 35, 41, 49, 35, 42, 44, 39, 45, 53, 39, 46, 49, 56, 51, 58, 53, 60, 55, 62]
def mpG : Nat := 0x3fffffffffffff
def pool6G : List Nat := [15625715001370, 40729661876259, 55023062877971, 59498803177498]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 6 => 6
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 6, 0 => 0xee12c54db749d50ab03b1c5f7d24fcc0575aab963e51fe3b
  | 7, 0 => 0x69904ec9
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xfffff0f0fffff0f0aaaaaaaaaaaaaaaaffffffff00000000ffff0000ffff0000ff00ff00ff00ff00f0f0f0f0f0f0f0f0cccccccccccccccc5555555555555555
  | 0, 1 => 0xffffffff33333333333333330000ffff0000fffffffffffff0f0f0f0
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 6, 0, 0 => 0x43216b654326a65321696854316657431665432106
  | 7, 0, 0 => 0x5432166
  | _, _, _ => 0
def stateW : Nat → Nat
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
  | 0, 0 => 0xfffc0fffffc06000e3b30cc6e4ffffff000000003fc003fffc000000000ff00fff83c3f03c3c3f018ccc3000cce3e5fff1c4cf3391b0
  | 0, 1 => 0xffffffffcccf3ffccc706800fff0000ffffffffffc3c3f018
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfffc8fffffda6d55e7b31dcee5ffffffaa2296593fc823fffd0482aa965ff88fff83c3f03c3c3f219cccb255ddebe7eaa184ce2311a0
  | 0, 1 => 0x55dd69a6cccd36a888506000df70000bedf7fffffebcbfb7d
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 54 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 54 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 12 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 12 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 12 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 12 then wireAt i else 0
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
  | 6 => 5
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0xf61649e1dc21e8aed43a869f69904ec92b694f54
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 6, 0 => 0x10
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_59 roots_59 6 s ws hint
  | 1 => checkCutEntry dom_55 roots_55 6 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_59 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_55 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_63 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_63 goalM u ys) : RunD dom_63 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_63 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
private theorem z5 : ∀ i, 0 ≤ i → i < 0 → Z 5 i = true := by omega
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

theorem low_119 : Lower dom_119 roots_119 goal_119 8 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf000f000f000f000f000f000f000f0, 3, 7)] (by decide +kernel) (by decide +kernel) low_115

theorem low_123 : Lower dom_123 roots_123 goal_123 8 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf000f000f000f000f000f000f000f00, 18, 26)] (by decide +kernel) (by decide +kernel) low_115

namespace S_127
def pairsG : List (Nat × Nat) := [(3, 7), (3, 19), (3, 35), (4, 68), (5, 7), (5, 69), (6, 7), (6, 70), (8, 40), (9, 41), (10, 26), (10, 42), (11, 15), (11, 27), (11, 43), (12, 44), (12, 76), (13, 15), (13, 45), (13, 77), (14, 15), (14, 30), (14, 46), (14, 78), (16, 80), (17, 19), (17, 49), (17, 81), (18, 19), (18, 26), (18, 82), (20, 84), (21, 23), (21, 53), (21, 85), (22, 23), (22, 30), (22, 86), (24, 26), (24, 56), (24, 88), (25, 27), (25, 57), (25, 89), (28, 30), (28, 60), (28, 92), (29, 31), (29, 61), (29, 93), (32, 40), (33, 35), (33, 41), (33, 49), (34, 35), (34, 42), (36, 44), (36, 100), (37, 39), (37, 45), (37, 53), (37, 101), (38, 39), (38, 46), (38, 102), (48, 49), (48, 56), (48, 112), (50, 51), (50, 58), (50, 114), (52, 53), (52, 60), (52, 116), (54, 55), (54, 62), (54, 118), (64, 68), (64, 80), (65, 69), (65, 81), (66, 70), (66, 82), (67, 71), (67, 83), (67, 99), (72, 76), (72, 88), (72, 104), (73, 77), (73, 89), (73, 105), (74, 78), (74, 90), (74, 106), (75, 79), (75, 91), (75, 107), (96, 100), (96, 104), (96, 112), (97, 99), (97, 101), (97, 105), (97, 113), (98, 99), (98, 102), (98, 106), (98, 114)]
def r1sG : List Nat := [3, 3, 3, 4, 5, 5, 6, 6, 8, 9, 10, 10, 11, 11, 11, 12, 12, 13, 13, 13, 14, 14, 14, 14, 16, 17, 17, 17, 18, 18, 18, 20, 21, 21, 21, 22, 22, 22, 24, 24, 24, 25, 25, 25, 28, 28, 28, 29, 29, 29, 32, 33, 33, 33, 34, 34, 36, 36, 37, 37, 37, 37, 38, 38, 38, 48, 48, 48, 50, 50, 50, 52, 52, 52, 54, 54, 54, 64, 64, 65, 65, 66, 66, 67, 67, 67, 72, 72, 72, 73, 73, 73, 74, 74, 74, 75, 75, 75, 96, 96, 96, 97, 97, 97, 97, 98, 98, 98, 98]
def r2sG : List Nat := [7, 19, 35, 68, 7, 69, 7, 70, 40, 41, 26, 42, 15, 27, 43, 44, 76, 15, 45, 77, 15, 30, 46, 78, 80, 19, 49, 81, 19, 26, 82, 84, 23, 53, 85, 23, 30, 86, 26, 56, 88, 27, 57, 89, 30, 60, 92, 31, 61, 93, 40, 35, 41, 49, 35, 42, 44, 100, 39, 45, 53, 101, 39, 46, 102, 49, 56, 112, 51, 58, 114, 53, 60, 116, 55, 62, 118, 68, 80, 69, 81, 70, 82, 71, 83, 99, 76, 88, 104, 77, 89, 105, 78, 90, 106, 79, 91, 107, 100, 104, 112, 99, 101, 105, 113, 99, 102, 106, 114]
def mpG : Nat := 0x1fffffffffffffffffffffffffff
def pool6G : List Nat := [41005682476039, 40806720874545, 81458586338384, 82695535667235, 31018877257498, 106777805931601, 82696949737498, 82696946795527, 59499811645466, 24511614945043, 82696932173850, 32010878256936, 59498807175194, 27810150106192, 24314432923674, 73759103075335, 82696932960282, 15625715001370, 55083579213594, 82696932173831, 15518340810522, 107984307624528, 82588166003280]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 5 => 2
  | 6 => 39
  | 7 => 488
  | 8 => 558
  | 9 => 39
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xfb2d90bfd220d2fe
  | 6, 0 => 0xfed3f6a6f74ec178ec05231cdaf34accd9048502d363ba75c7cc6e2ec405e489c33e41a2c001035dbe74452da402d42ea3620ea59bda2ff19aa0f1cd949e77db92d58b188cdb9e19841ca44b7f49363b789afcba7009635a6c6a5c536b91ba1a6850ed9361e25fac60473bf45fbd97b15e0cd01e48f386252db2f07e27430637205d1dac151cf94111bb65ea117be1b2097d9c120863b3ff0194280d
  | 7, 0 => 0x257572b52507276a24b2ba8123daaaca2398168022fb5a0322ee679722324d6c21758c3320e55250207271d81e6747a31e54eed61e483a121e084ac21d1e31691d18c2e81c1b4f211bbca6341b5428471b24306919d9f44219d173c1193520121838238b17e67a6016d9da46169b1275166030cc165ad6cc160187df15d18ca615b587c913e77ce413a9910b12dfbd1b12a578e81293253a120d0f3e11e05ca511dcad8f1139cdfc10fa436c105fae6e0fd5fcfa0dda70e50b9cd77b0a35e04f0a15f3e709380fd408b20ca8060a6a3f05db436f04bc78390380f97503652a7202f6ee5302dd727602672d6001c1d4af01520e1400ddacaa00b9ea4b007c5079
  | 7, 1 => 0x477ff63c45c7f056459ebba7458999a045553f88449cab7f446036eb43c44e0143c02be1428bfec140de23d14062af313f66c3a93e5784fc3e14c40d3de670753da1925e3c7756cb3c5a87423bf207ad3b5d85393a6dfa2b3a3594ac39a480be388b48393812d84c37ffac0337dbbf0e37c50dd63550415f34c7b034347febe233fc8fad33215d39328181fc31c7656e30f8a76830be6335307e4f342f3b37e52ea2529b2df7d7e62ddb2bc12dc3e1b02d2626e52c4672342bb7946e2b41ce8e2a9d141729018c1128e7344628c747de28a985ec2891e9e22856dfbd27b71d74278fb8e32763609f26bde4b6267a268c2646a2a92641342826401784258bd4d2
  | 7, 2 => 0x645d12ab643aed9763f73ea163f6989a63e67dd5639f37af635ae1d8629db3d46275a1f86237f40361c4ca09613d554a5f8e4f0b5f7f5aa35f722f0b5e0501665db6c2415dad8bfd5d53c4d15d2738d75c75eba05b79572b5b192a585acaf7bb5a968c415a85d80d5a68e39e5a25d20559cbf65b59b50b98596e5c3758ec4b4f588dd5fc56cf2e8f56b5173b5682e09255be021c5554c4da548979ee53da5f2752e892b352b978cc52ab434551f7152151d60f315118343551057281509bc7875033f4514f794c924f3dc68f4e1cfbd54de488b34da15a284d9065bf4cc975b84cafc42b4a47ad5a49dd75b74989d25e48b40a6a484b38dc48471d1647aa70d0
  | 7, 3 => 0x8d2c73ce8c5bedf68c4fa5918c4d99088c1c911a8b7973b789517772881bae09875bae1686a47f5d8694873c867edc2c85c8c27185c6cf2f85325e868496e31e848f9194842ce84783b5fb2483631c428327345182f8a7a782f8317e80b0623380761e007facb9357f7740317d6d98b07d6c15fc7d44022a7b4e07a07a7d51517a64ef557a2aab2279f6d08479e783ce79bc33b4795538f879368b1578804a33775e60db766d6d3076382ba375e16791746431e8739c10f071f932857199e6aa7123656170c409cc708c04e06e295eb96def1a866d9071996d33b51a6a4092026a31dc9467dc0ae8677e6710676907366760805466fc8cd3666162a164e7d4c5
  | 7, 4 => 0xadeaa89dacd952d5acab0d94ac040c56ababab5faba17a17ab96faafab3111f6ab00f988a9efc862a95aa311a8fbfb26a8de76f8a88a8f0ba743bb96a5cb811ca5b70c88a5385ae6a50c7fa5a3f21ffaa2d4b0bba2a909c0a1d88848a1d49452a11191f4a0d8e4b19f9ed0dc9ef5815a9ec10cc79e23ba149ae779929a9a9c9d9a552cae995eda82993a6305991a769d98d1428798b731ef98aa0e7c9873dad297b68f5e97acbdb1975d6505973910e49687521c965daa8995981966957fab21957a467894b35c5a944781f6938c4e499334d6a192857c2b928371ed9271097d9113a2ba910cd8ce90cc33c78ff1716e8fef2ab18fccf09d8f58542e8d44168d
  | 7, 5 => 0xc9e265edc61e73d1c56630fac4d5dc71c4cb2b35c49fd20fc45af3f8c3e9993ec3e25d53c2d18c7bc2931cfdc213b17fc1e6bbf1c18604b2c1275bc5c0d4ca20c0c0a2aec0b3ed53c07bc497bf96f89dbf44a9d3bf3f0888bf2b770ebeb14a20be8be309be3316a8be31eb63bda6d551bd6207d7bd59cc46bd482c64bc8c5f21bc58932abb657a72ba9b00b4ba3051b9b8d0c4b4b89a4bd5b81bab46b7ae08a2b75b6273b72dd4fdb6fcb986b69d1d95b678c9cab6410378b5c738d6b55bb435b538a613b430c5d5b398956eb3121ee2b30c7f63b2df2d80b2de4f3db1225d74b07dc9feaff01394af8841d1af5c0aa0af24759caf104157ae399f34ae1cc239
  | 7, 6 => 0xe9fe99bce9ecc5f3e9d6bf0ce9d2a346e989b9d4e92f0392e8eb90d0e85b1d81e81b4a50e7151fd0e668c321e5f53b92e58611ece54fd431e4cb9d88e457fac5e444d4e2e3d9d697e3873068e2646d41e23069f9e1ed1569e1869e85e182e072e14ed034e119059ee02ea024dfb706f8df2f56a6deea97d0de2370f6dd777b33dd3d3700dccccfb8db2d59dedaa84752da208f12d969bdaed85bfd9ed7bdbfb5d776dbbbd74fbb92d74b9fccd70629ebd6ecf6dfd5c2920cd5b8bf19d4faffb6d48e1c56d46da0e1d46a395dd40d082cd2c8d0b7d2c617f7d06dac55d02833bacf007eb0ce143b7dcdc1954ecd224311cc6544b9cbb0b154cb214f4fcb0a567a
  | 7, 7 => 0xffe1cf1bff8e117aff15231afef49eacfdc5db20fd04dd5bfcead502fc6db308fc5978d2fc10bd4efb6dfcabfafd0f78fa009b7ef9deadd5f9882daaf7aedcd5f771dbe4f5edb246f5aa601df5705443f494a606f47418e3f3f424f1f35013a3f246c421f2467e6df128040bf0efa983f0c94cbfef1f004cedb1d2a7ed343bd8ed0bb7c8eb7497e2eb5b6847eaf44f31eae5d354eac12cd3ea86bbddea7dd9e1
  | 8, 0 => 0x14e4c63813e77ce413d5d67113b9b29913a62290137f559c13741cbf136e7e03134c04e312afea60127e0843120d0f3e12034bf411f56dd811aa665d1147512f10cf47f7105fae6e100673930fd78a7a0fc3b1df0f0eb80d0edacd9f0ebc67fb0dcb36fc0dadfa5a0d3268a60c773f860c6477820c0d30c80bec28f30b0609310ab35a530a944c7d0a7c280e0a7b81a90a6e173a0a39349c0a332f5109b19a3508f35af2089092cb0833f0810816e3da077fc41e074f616d072f7f9a069910f8068a0226053879fc04d92638039fa6b502c61e3b02aad2c5029f3d03025d084f02364b0c0207384501dbcf08015fae6701203cb500e40cbc00ddf2a30028e6e6
  | 8, 1 => 0x30be63352ee480802ecb0af82e4d59812dbc729b2d85324f2d35ae4d2d0125432c54b4db2b7606152b1fd4852adb030f2a709c152a4383fa2a2fc9032a134ad929cf964b29c14690299e18fb292cd5a028c93b4a281f543527b71d74277001772739bf712629e4ba25eb3ab6254a64ef25050bbd24ebbc0224582c842406283b237eb47f2337f35b224ab55921fceae320e76f1520d44a15209f67771f6c42e51f598dcd1eb998df1cf51ab41c4f9d401c429a3b1bff427b1b7a5e6c1b2c93f61afe2ed51ac0a6871a69146e19cec22119adf713191da05119056fde18d249fc1795e89716a9a7d6168f19c11674c538164c2c8e1634e8be152eeb8e1526407d
  | 8, 2 => 0x4d1f0d0a4c197ce34beff0934b8bd0864b7de2204999d4f84982a83a493fdda948c49ed04881287348729a8747aa8650479eb2bf4747e7a84729fcca46710d20460f732745c7f05645af40824518904744bce07c44a1f912431145a442f46acb426ce2424210a9cf41a5e610416b83fa41533fe14129e34b4127055141063c8740c7e707404bf1993f3c68383e5686343dd5d1c13d4653de3c5a87423c44578e3b20111c3ad1ad2e3ac24054394fb8b4379bce5137933a5537839df3376d5ad836b8da2f3665029135d682b235758c3a353ad8eb351f28e73517af453415ef4933c6600132ebe777321af59831e4c1ee31a90883316461b030f8a76830f503c1
  | 8, 3 => 0x6c3fb0cc6c2af9786badbfa76ba28d866b6945db6aad1ab56a49ed7c6905f1de67c3833566a00faf668492776673a3f365a3f96a65386bc5649c97a163edca6b62e4a82462c0d36d61c4ca0961437d3a611f4c9560e2837260de9ed75fbbd8765ec4e5225e76f40d5e46c38d5e10b92b5df314645d9313835cf92bd15cd9d4965c99a7b05c09abb45b79572b5b642e405b104e755a85d80d5a3189ca5a1e39ba58e90c7558afec95586cdc5d5843cc14582b812f57071c3856cab36255eec6f455ca6f1f5554c4da53e616ec53af9a6d53a138d552f4ce4052c743405288adbf51e8ca485146eedb4fd860234f3dc68f4ef8d9b44ee79c974ea4dd984e456e25
  | 8, 4 => 0x82912c538108163e80f8674380bf2f2980761e00805cdfa18059a252802e66107fd0a08c7f4e6f717f07cb617eb1fcf27e439ce07df89e587bf5a68f7be7163e7be06ce07ba151157b9511f57b71e4607b6994847b34b1e67b0689127b0410d47a7d51517a4a86af7a2aab2279eed83c79eac4a478bbf1df78684b4e78668a147761408c7703944876f5200b769239d8763302ef75ae762f75a338447579939174b531aa748f851c7433b9e773ff13d173f5bfea73f2d57473effae7739aba4d72f0848b712eded3712e11c7712464307108e7e370c409cc709f29e06ffad12e6ff842d26f7703606ecbe70b6def1a866ddf9bf86d9071996ccba2d86c723022
  | 8, 5 => 0xa390573ea31aba40a22ad984a1f93924a1d9244aa11191f4a0cdf1f5a0580e3aa01ea3699fdffdca9f7083209e2ebeaa9d88b8ae9d5b548d9d4346a79a1ae87b99f3538199e605dd9980045f98a02c33975d6505971b78fa95cf9faa95a5e40295981966948ea47793ef512a93ed392e92e0a5cc924c0e44916cbbed90bdf7529016997d8fd5b8278f7e85b78f76f72b8f36318c8e6174548d8d8c8c8d7d2b808d7050208d3fc2168ca08ee28c9532ee8c564a1f8bfe1f158bf9ac1f8b46ae338af104c38abc432d891d8b73878f7c00874219ae86ca8c49869920c38679d8ee863e8dca8552cf1784833e2e847d64f584554d6184515c628379858d83197923
  | 8, 6 => 0xc50159e2c4c3a943c423cc4ac35c2706c31a71ffc2f82f95c2838668c267a10bc23db30dc1c961a3c1c7c6d9beaa9bedbe9151c1be137c31bceb6dddba7e2584ba5dd02cb917cd8fb8c5c946b8a6039ab87c35b6b7f3667ab6e81122b6c6f64cb54ee1f2b5416367b41962a2b4125d4eb3a73663b398956eb3294770b2f317fab2eae545b2840b19b270e6dfb1c03c6db1835a13afb0ccd5aedf1bd4aec60e88ad4d2290ad2b887fac857047ac590283ac0707d9ac040c56ac03c689ab8dad2dab623f55ab5143c1ab31a285aaab0016aa179779a9167427a8249728a7d6ccb2a7b45779a7451c10a7325707a6132c8fa5bb94fba5b90342a4df4548a3bc95ad
  | 8, 7 => 0xec87022dec49cb77ec489f2bec02065cea7dd9e1e9b0e5b2e85b1d81e7b46f4be7484ecae6c9add1e682d354e646e807e60659a2e5439b84e4f1973be4ee52bee444d4e2e04b7191dfb9ecf3deea97d0de2370f6de2301cdddcd7784dd2676c2dbced63cdb9cc1d4db1f1e4fdb1011a3daa5403eda67937ed92f797bd8bf007fd76b586dd7575791d744e4e4d70629ebd60cd6cfd5a17579d56e1b5dd4faffb6d46d5c29d4029aa7d3803890d2cc32a8d289d360d170931fcf7e006acf56029bcf2bfc21cf1e1ca8cee4c0d7cdfdc547cd087d4bcbf8a2e1cbc2a3a1cb9ed109cb4cccc0c7b2b977c74fc98cc749d4ecc665ab70c5abd254c56e85b2c5535e2b
  | 8, 8 => 0xfe1aa226fdae81a5fd04dd5bfcfd74c7fc959272fc5f5fe7fbd7cab9fbb7c077fb615ed6fb443382fb1649adfb10db2cfaea3f8cfad91c3efa3b72c5f9cf5244f98822def886cad6f8213c27f7e6f7f4f7705476f6b1a46cf5d284e5f4ea3e47f4d53b27f4d26aa8f4a87c20f4062968f3f7ad9df3efffe7f3b5d1abf383df66f3481209f2d80fa1f2d2750bf2721ab8f1585dc2f1551f9cf11ca230f110d2ecf0c94cbff09436cef08bbb4af023cf4bef463ff4ed407379
  | 9, 0 => 0xf98822def7e6f7f4f4ea3e47f1b3c92fddcd7784d54d50f2d292fa8ecd3d5fe9cd087d4bcbc2a3a1c56e85b2c2f82f95be137c31b777c4cfb398956eb2f317faad4d2290aa83b7faaa179779a31aba40a11191f485e9baae7be7163e7b9511f56aa6156163e0daa35c4f4d0e586cdc5d4d8b8bdc4328eb013dd5d1c136c21e2330be63352efa42272a92cbe4120d0f3e0ebf39420c51f0e90a79ceff
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffffffff00000000ffffffff00000000ffaaff00ffaaff00ffaaff00ffaaff00cccc8888cccc8888cccc8888cccc8888ffffffffcccc0000ffffffffcccc0000fffff0f0fffff0f0fffff0f0fffff0f0ff00ff00ff00ff00ff00ff00ff00ff00aaaa8888aaaa8888aaaa8888aaaa8888ffffffffffffffff0000000000000000
  | 0, 1 => 0xaaaaaaaaaaaaa0a0aaaaaaaaaaaaa0a0fffff0f0fffff0f00000000000000000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f033333333cccccccc33333333ccccccccffff0000ffff0000ffff0000ffff0000ccccccccccccccccccccccccccccccccaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaafffff0f0fffff0f08888808088888080
  | 0, 2 => 0xaaaa0000aaaa0000aaaa0000aaaa00003333cccc3333cccc3333cccc3333cccceeee0000eeee0000eeee0000eeee0000ff88ff88cc88cc88ff88ff88cc88cc88ffaaff88ffaaff88ffaaff88ffaaff88ffff0000ffff0000aaaa0000aaaa0000ffff0000ffff0000eeee0000eeee000088888888888888888888888888888888
  | 0, 3 => 0xffffaaaaffffaaaaffffaaaaffffaaaacccc0000cccc0000cccc0000cccc0000ccccccccccccc0c0ccccccccccccc0c0ffffffffffff0000ffffffffffff0000fffff0f0f0f0f0f0fffff0f0f0f0f0f0ffffccccccccccccffffccccccccccccffff8888ffff8888ffff8888ffff8888aaaaaaaa55555555aaaaaaaa55555555
  | 0, 4 => 0xffffccccffff0000ffffccccffff0000ffff00000000ffffffff00000000ffffff88ff88ff88ff88ff88ff88ff88ff88ffffffffffffffffccccccccccccccccffffffffffffffffaaaaaaaaaaaaaaaaffff0000ffff0000cccc0000cccc0000cccc3333cccc3333cccc3333cccc33330000ffffffff00000000ffffffff0000
  | 0, 5 => 0xffffccccffffccccffffccccffffccccfcfcf0f0fcfcf0f0fcfcf0f0fcfcf0f09999999999999999999999999999999966666666666666666666666666666666fafaf0f0fafaf0f0fafaf0f0fafaf0f055555555aaaaaaaa55555555aaaaaaaa5555aaaa5555aaaa5555aaaa5555aaaaffffffffccccccccffffffffcccccccc
  | 0, 6 => 0xffaaffaa00000000ffaaffaa00000000eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeefffff0f0fffff0f0ffff8080ffff8080ffffffffffffffff8888888888888888ff00ff00cc00cc00ff00ff00cc00cc00cccccccc00000000cccccccc00000000aaaaaaaa88888888aaaaaaaa88888888cccccccc33333333cccccccc33333333
  | 0, 7 => 0xff00ff0055005500ff00ff005500550055555555555555555555555555555555ffffcccc00000000ffffcccc00000000aaaaaaaaaaaa8888aaaaaaaaaaaa88880000000000000000ffffffffffffffff00000f0f00000f0f00000f0f00000f0ffffffff0fffffff00000000000000000aaaa5555aaaa5555aaaa5555aaaa5555
  | 0, 8 => 0xffffffff00000000ffffffffdddddddddddddddddddddddddddddddd44444444444444444444444444444444aaaaaaaaaaaaaaaaaaaa8888aaaa88880000ffff0000ffff0000ffff0000ffff0f0f0f0f0f0f0f0f0a0a0a0a0a0a0a0a0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0fcccccccccccc8888cccccccccccc8888
  | 0, 9 => 0xffff000000000000ffff000000000000eeeecccccccccccceeeeccccccccccccfffffffffffff0f0fffffffffffff0f0fffffffff0f0f0f0fffffffff0f0f0f0f0f0f0f0f0f0f0f08080808080808080aaaa888888888888aaaa88888888888833333333333333333333333333333333ff00ff00ff000000ff00ff00ff000000
  | 0, 10 => 0xcccccccccccccccccccc8888cccc8888cccccccccccc0000cccccccccccc0000ccccffffccccffffccccffffccccffff0000cccc0000cccc0000cccc0000ccccffffffffffffffff00000f0f00000f0f0000f0f00000f0f00000f0f00000f0f0bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb22222222222222222222222222222222
  | 0, 11 => 0xffffffffaaaaaaaaffffffffaaaaaaaafffff0f0fff0f0f0fffff0f0fff0f0f0ff00ff00ffaaffaaff00ff00ffaaffaa000000003333ffff000000003333ffffffffccccffffccccffffccccccccccccffffffff88888888ffffffff88888888aaaaaaaa00000000aaaaaaaa00000000ffffffcc00000000ffffffcc00000000
  | 0, 12 => 0xff00ff00ff00ff00ff00ff00ff00ff55554444555544445555444455554444fffffafafffffafa0000000000000000ff00ff00cc000000ff00ff00cc000000f8f8f8f8f0f0f0f0f8f8f8f8f0f0f0f05555ffff5555ffff5555ffff5555ffffccccc0c0ccccc0c0ccccc0c0ccccc0c0aaaaaaaaaa88aa88aaaaaaaaaa88aa88
  | 0, 13 => 0x555500005555000055550000555500550055ffffffff00550055ffffffffffff333333333333ffff3333333333331111111111111111111111111111111105050f0f05050f0f05050f0f05050f0feeeeeeeecccccccceeeeeeeeccccccccffff5555ffff5555ffff5555ffff555555550000555500005555000055550000
  | 0, 14 => 0xfffff0f0fffff0f0ff00ff00ff00ffffff00ff00ff00ffffffffffffffffffffffff0000ffff0000fffff0f0fffff0f0fcfcf0f0fcfcf0f0f3f3f0f0f3f3f0f0f3f3f0f0f3f3f0f0ffff0000f0f00000ffff0000f0f00000ffaaffaaffaaffaaffaaffaaffaaffaaffffff0000000000ffffff0000000000
  | 0, 15 => 0x3333000033330000333300003333ffffffff0000ffffffffffff0000ffff0000ffff000000000000ffff00000000f0f0f0f0f0f0f0f0c0c0c0c0c0c0c0c0fffffcfcfffffcfc0000000000000000ffff0000ffffffffffff0000ffffffff00000000ffff000000000000ffff0000aaaaaa88aaaaaa88aaaaaa88aaaaaa88
  | 1, 0 => 0x55557777555577775555777755557777f0f0f0f0f0f0f0f0a0a0a0a0a0a0a0a0fefef0f0fefef0f0fefef0f0fefef0f000000f0f0f0f0f0f00000f0f0f0f0f0ffffffcfcfffffcfcfffffcfcfffffcfcfcfcf0f0f0f0f0f0fcfcf0f0f0f0f0f0cccccccccccccccccc88cc88cc88cc88aa88aa88aa88aa88aa88aa88aa88aa88
  | 1, 1 => 0xffeeffee00000000ffeeffee00000000fffff0f0fffff0f0fafaf0f0fafaf0f0ffffffff55555555ffffffff555555555555555500000000555555550000000055555555777777775555555577777777aaaaaaaabbbbbbbbaaaaaaaabbbbbbbbffff0000ffff0000ffff0000cccc0000ffffffffffffffff8888888800000000
  | 1, 2 => 0xffff3333ffff3333ffff3333ffff333333330000333300003333000033330000ffffffffffff0000ffffffffcccc0000fafafafafafafafafafafafafafafafaaaaaa0a0aaaaa0a0aaaaa0a0aaaaa0a0f5f5f0f0f5f5f0f0f5f5f0f0f5f5f0f0aaaaaaaaaaaaaaaaaaaaaaaa888888880000cccccccccccc0000cccccccccccc
  | 1, 3 => 0x333333333333000033333333333300000000000000000000ffff0000ffff88888888cccccccc88888888ccccccccddddddddccccccccddddddddccccccccfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfccc88cc88cc88cc88cc88cc88cc88cc8800000000000000007777777777777777fffffffffffff0f00000000000000000
  | 1, 4 => 0x33223322332233223322332233223322ccccc8c8ccccc8c8ccccc8c8ccccc8c800ff00ff00cc00cc00ff00ff00cc00ccffffffffffffffff0000ffff0000ffff77777777777777777777777777777777ffffffff33333333ffffffff333333333333333300000000333333330000000033332222333322223333222233332222
  | 1, 5 => 0xffff0000ffff0000ffaa0000ffaa00003333ffff3333ffff3333ffff3333fffffffffafafffffafafffffafafffffafaf0f0f0f0fffff0f0f0f0f0f0fffff0f0eeeecccceeeecccceeeecccceeeeccccf0f0f0f0f0f0f0f0f3f3f3f3f3f3f3f3ffccffccffccffccffccffccffccffccffffffccccccccccffffffcccccccccc
  | 1, 6 => 0xfffffff0f0f0f0f0fffffff0f0f0f0f0f0f0f0f0f0f0f0f0f5f5f5f5f5f5f5f503030f0f03030f0f03030f0f03030f0ffffff0f0fafaf0f0fffff0f0fafaf0f0ff88ff88ff00ff00ff88ff88ff00ff00ffffff00ffffff00ffffff00ffffff00ffaa0000ffaa0000ffaa0000ffaa0000fcfc0000fcfc0000fcfc0000fcfc0000
  | 1, 7 => 0xf0f0f0f0f0f0f0f0c0c0c0c0c0c0c0ccccccc88cccccc88cccccc88cccccc8833773377337733773377337733773377ff88ff00ff88ff00ff88ff00ff88ff00aaaaaaaaffffffffaaaaaaaaffffffff00000000aaaaaaaa00000000aaaaaaaa33337777333377773333777733337777aaaaa8a8aaaaa8a8aaaaa8a8aaaaa8a8
  | 1, 8 => 0xfffff0f0fffff0f0ccccc0c0ccccc0c0cccc0000ffffffffcccc0000ffffffff00770077007700770077007700770077ffffffffffffffff8888000088880000ffffffff88880000ffffffff88880000ffffffffffffffffeeeeeeeeeeeeeeeeffff0000ff000000ffff0000ff0000003333ffff000000003333ffff00000000
  | 1, 9 => 0x5500ff005500ff005500ff005500ffcccccccccc88cc88cccccccccc88cc88fffff0f000000000fffff0f0000000000000000055555555000000005555555500000000ffaaffaa00000000ffaaffaaeeeeaaaaeeeeaaaaeeeeaaaaeeeeaaaafffcf0f0fffcf0f0fffcf0f0fffcf0f0ccccddddccccddddccccddddccccdddd
  | 1, 10 => 0xf0f0f0f0f0f0f0f000000000f0f0f0f055555555ffffffff55555555ffffffffffff0000cccc0000ffff0000cccc0000c0c0f0f0c0c0f0f0c0c0f0f0c0c0f0f0cccccccccccccccc8888888888888888a0a0f0f0a0a0f0f0a0a0f0f0a0a0f0f0aaaaffffaaaaffffaaaaffffaaaaffff0000aaaa0000aaaa0000aaaa0000aaaa
  | 1, 11 => 0xfffff0f0fffff0f0fffff0f0f0f0f0f0ccddccddccddccddccddccddccddccdd55555555444444445555555544444444ccccccccffffffffccccccccffffffff00000000cccccccc00000000ccccccccffffffaa00000000ffffffaa00000000ffffffff00000000ffaaffaa00000000f8f8f0f0f8f8f0f0f8f8f0f0f8f8f0f0
  | 1, 12 => 0xffffffff00550055ffffffff00550055ffffffffffffffffaaaa000000000000fafa0000fafa0000fafa0000fafa0000fffaf0f0fffaf0f0fffaf0f0fffaf0f000000000333333330000000033333333ffaaff00ff00ff00ffaaff00ff00ff00ffff0000ffff0000ffff00000000000000ff00ff00ff000000ff00ff00ff0000
  | 1, 13 => 0xaaaaaaaaa8a8a8a8aaaaaaaaa8a8a8a8ffffaa88ffffaa88ffffaa88ffffaa88fafaf0f0f0f0f0f0fafaf0f0f0f0f0f0ffff8888ffff0000ffff8888ffff0000ffffff00ffffff00ffaaff00ffaaff00f0f0f0f0f0f0f0f00000f0f00000f0f0fffff0f0fcfcf0f0fffff0f0fcfcf0f00000ffffffffffff0000ffffffffffff
  | 1, 14 => 0xffccffcc00000000ffccffcc00000000aaaabbbbaaaabbbbaaaabbbbaaaabbbb000000000000ffff000000000000fffffffff0f0fffff0f0aaaaa0a0aaaaa0a0f0f0f0f00000f0f0f0f0f0f00000f0f0aaaaaaaaaaaaaaaa888888888888888833333333ffffffff33333333ffffffffff00ff00ff33ff33ff00ff00ff33ff33
  | 1, 15 => 0xeeeeeeeeaaaaaaaaeeeeeeeeaaaaaaaaeeeeeeee00000000eeeeeeee00000000ff33ff33ff33ff33ff33ff33ff33ff33ffffffffff00ff00ffffffffff00ff00cccc000000000000cccc000000000000fffffffffffffffffffff0f0fffff0f0ffffffffffffffff00000000ffffffffaaaaaa00aaaaaa00aaaaaa00aaaaaa00
  | 2, 0 => 0x5555555555555555fafafafaf0f0f0f0fafafafaf0f0f0f0ffffffffffffffffff00ff00ff00ff00ffffffccffffffccffffffccffffffccffffffffffffffff3333333333333333ffffffffeeeeeeeeffffffffeeeeeeeeffffffffffffffffcccccccc00000000cccccccccc00cc00cccccccccc00cc00
  | 2, 1 => 0xffffffaaffffffaaffffffaaffffffaaffffffffffffffffffffaaaaffffaaaaff00ffffff00ffffff00ffffff00fffff8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8ffccffccff00ff00ffccffccff00ff00f0f0fffff0f0fffff0f0fffff0f0ffffccccccccc0c0c0c0ccccccccc0c0c0c0000000000f0f0f0f000000000f0f0f0f
  | 2, 2 => 0xffffffffffffffffffff000000000000ffffffffffccffccffffffffffccffcc000000000000000000000000ffffffffffffffffffffffff5555555555555555cccccccccccccccccccc0000cccc0000ffeeffeeffeeffeeffeeffeeffeeffeea8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5
  | 2, 3 => 0xfffffffffffffffffffffffff0f0f0f0ffffffffffffffffffffffffff00ff0005050505050505050505050505050505fefefefefefefefefefefefefefefefefffffffffffffffff0f0f0f0f0f0f0f0fffffffffffffffffafafafafafafafa88880000888800008888000088880000aaaaaaaaaaaaaaaaaaaa0000aaaa0000
  | 2, 4 => 0xff000000ff000000ff000000ffaaaaaaaaa0a0a0a0aaaaaaaaa0a0a0a0ffffffffffffccccffffffffffffccccffffffffffffaaaaffffffffffffaaaa0303030303030303030303030303030300000000000000003333333333333333ffffaaaaaaaaaaaaffffaaaaaaaaaaaaffffffffffffffffffffffff00000000
  | 2, 5 => 0xfffffffffafafafafffffffffafafafacccccc00cccccc00cccccc00cccccc00ffffffffffffffffffaaffaaffaaffaaffffffffffffffffcccc0000cccc0000ff55ff55ff55ff55ff55ff55ff55ff55fafafafa00000000fafafafa0000000000330033003300330033003300330033ffffaaaa00000000ffffaaaa00000000
  | 2, 6 => 0xffffffffffffffffffffffffaaaaaaaaffffffffffffffffffffccccffffccccaaaaaaaaaaaaaaaaaaaaaaaa00000000ff00ff00ffffffffff00ff00fffffffffffffffffffffffffcfcfcfcfcfcfcfc00550055005500550055005500550055ffffffffffaaffaaffffffffffaaffaaffffffff00000000cccccccc00000000
  | 2, 7 => 0xffccff00ffccff00ffccff00ffccff00ffffffffffffffffffccffccffccffccffffffffffffff00ffffffffffffff00888888880000000088888888000000000000000000ff00ff0000000000ff00ffffffaaaaffff0000ffffaaaaffff0000fcfcfcfc00000000fcfcfcfc00000000ffff0000aaaa0000ffff0000aaaa0000
  | 2, 8 => 0xffffeeeeffffeeeeffffeeeeffffeeeeffffff00ff00ff00ffffff00ff00ff00ffaaffaaff00ff00ffaaffaaff00ff00ffffffff00000000ffff000000000000aaaa000000000000aaaa000000000000f0f0f0f0fffffffff0f0f0f0ffffffffffffffffffffffffaaaaaaaa00000000f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3
  | 2, 9 => 0xfffffff0fffffff0fffffff0fffffff0ffcc0000ffcc0000ffcc0000ffcc0000cccccccc88888888cccccccc88888888ffffffff00000000aaaaaaaa00000000fffffffffcfcfcfcfffffffffcfcfcfcfcfcfcfcf0f0f0f0fcfcfcfcf0f0f0f0cccccccccccccccccccccccc00000000ffffffffffffffffffffffffffff0000
  | 2, 10 => 0xffffffffffffffffffffffffccccccccffffffffaaaa0000ffffffffaaaa0000c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8ffffffffffffffffaaaa0000aaaa0000ffffffffffffffffffffff00ffffff00aaaaaaaaaaaa0000aaaaaaaaaaaa0000aaaaaaaaaa00aa00aaaaaaaaaa00aa00
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0xe030301400a040180802005
  | 6, 0, 0 => 0x1016020680400c000380c041e0080180007058083a09073000381b0d008120060001032020682400c00058081a0a0c00180007018080a170030000e02068242c0060001c06020a84000c000382c280d0480180e030584c14010038000e0206814240060001c040d0884000c000382c040a078398000b01034120c0030000e0b0102812086
  | 6, 0, 1 => 0x2c040d1802400c00020bc042e0480180007058081a2d0030000e0b01034580060380c16130502400e000387c0c2b050018000b01034142a0030000e0206828520060001c16060681400c001400c4e0204801800260103414090030000e0b12834482360001c040d1100400c00038081a2104801800020682812200030000e030f81814006
  | 6, 0, 2 => 0x38081a0a1c0018000b1b8081a0a1a30000e0b128346c34600010062f0102400c00038d4040a048d18000b19834643100300038030d00812006
  | 7, 0, 0 => 0x1c900d05024860070002c040d1b0408e0070001c040d02824860070001c1602069188a0070001c3e0b03034140070001c160206828880070001c0c0d05024860070001c160205024840070001c160202824820070001c160206900120070001c163f068287c0070001c16020687802007000a07a0b01034120070001c16020682878007000ec0e0b01028123a70001c060b0102812397
  | 7, 0, 1 => 0xec0e02050248652700010160206828120070001c160206944a000700070364f01028120070006c1602050248e0070001c061901028120070001c040d05024860070001c062701028120070001c160206814460070001c16020693812007001340e0b01028120e70001c340b0103412007001300e0b01028120e70001c160205024684b70001c160206828940070001c04092490486007
  | 7, 0, 2 => 0xa00e0b0103402007000081a0a1f10c8e0070001c040d050c4860070001c1625068287c0070002c040d05024b80070001c060205024860e70001cb60b01034120070001c3e020505c8200700168160206828b200700160160206828120070001c16020695c12007000a0160206958120070002c040a1f1048e0070001c040d2a824a80070001c1602050c4820070001c060b0102812537
  | 7, 0, 3 => 0x10166406828120070001c160231828120070001c16020680492007000ec0e0205024824370001c3e0206828c40070001c160205184120e7000a0160219024820070002c0c0d050248e0070001c1602158287c0070001c160206828c00070017c060b01028b20070001c060b01028020070001c163306828620070001cbc0b01028120070001c165d06828120070386416020682802008
  | 7, 0, 4 => 0x17c160d05164ce007000709e4806828120070002c0409249048e0070002c900d050248e007000a0040d19024860070001c160d05004ce0070000c040a0490c8e0070001c5e0206878120070001c060b12828120070002c040d028248e0070017c160206964920070001c160206828cc0070386416250682812008000a00e0b12834120070001c060b01028126570001c160206828683e7
  | 7, 0, 5 => 0x1c160215824920070002c040d05024dc0070003414093390c8e0070001c060b0102812347000709e0206828120070002c040d050248e00703864160206828123480001cda0b0103412007000081a092490c8e0070001c160206840d80070001c162506824920070001c160205024d60070001c1602069a820007000a04e0b01034120070001cd20206828d0007000a01633068c812007
  | 7, 0, 6 => 0x7c040d0505c8e0070001c16023a028120070001c1602068d8200070001c160d05024686770001c1602050f8a40070002c040d050c48e0070001c060b010f8920070001c160239824920070000c1602050248e0e70001c160206824684970001c067201028120070001c162b05024ce0070001c1671010341434700070e00206828120070001c060b010281e0070001c040d0505cde007
  | 7, 0, 7 => 0xec0e0b12834140970001c360b010281200700010160217028120070001c040a0490c74007001e8040d05024f20070001c160206828f00070001c160d1f124ce0070001c042e05024860070001c16020687412007000ec160205024824770001c06770580814097000ecbe0b01034145970001c16760682812007000ec0e0b01034140170001c060b050f8ce0070000cea02050248e007
  | 7, 0, 8 => 0x1c160241028120070001c160206a04120070001c040d050f8860070001c167106829000070001c160204924a4007000ec0e0b010ac140970001c340b010347c0070017c163701034140070001c040d0f024fe0070001c16330682420007001f8040d05024fa00700010160206824200070001c160206828b23470001c040a3e02486007000ec040d05024864770001c060b01028127b7
  | 7, 0, 9 => 0x1c160206829160070001c160206829140070001d120206828120070001c160206828128870001c160205024740e70001c160606828120070001c1602068290e007000ec0e0305808143e70001c040a04a18860070001c160242828120070001c160205025080070001d060b01184120070001c1633068287c007000101602068287c0070001c3202068282e0070001c060b04924ce007
  | 7, 0, 10 => 0x1c16024902812007038641602068901200800010060b01028120070001c160206829220070001c160206825200070001c060205024860070001cea0205024740070002d1e0206828120070001c161306828120070001c160206814120070001c16024702812007000ec0e0b010347c4970001c061a058081200700234160206829180070001c5e0217078120070001c16020689046107
  | 7, 0, 11 => 0x1c163306824920070002c040a048e88e0070001c060b01028129870001c340b06824ce0070001d2e02068252c007000101602068249200703864160206828460080001c162506828123470002c042e050248e0070001c3e06068282e0070001c040d049248600700070340b010341200700254160206828120070001c16024a029260070001c1602068287c0e7000ec0e0b068287c677
  | 7, 0, 12 => 0x1c062f01078120070001c3e02068282e007000ec0e0b0682492677000709e02068287c0070002c040d050f88e0070001c160206828620070001c16024d98412007000ec0e0305828126770001c160206a687c0070001c1602068281299700010160d05024ce0070001c3e02068142e0070002c6e02068287c0070002c040a3e0248e007000ec0e0305808124970001c5e02068787c007
  | 7, 0, 13 => 0x70064f01028120070000c1602050248e00700288160206825420070002c6e020682492007000ec0e1a058081a0970001c16020682540007000081409219488e0070001c1602068253e0070001c0602050253c0070001c060b01268120070002c040d04a748e0070001c160206a7012007000105e0b01034120070000c163701028120070001c160206824920e70002c040a04a188e007
  | 7, 0, 14 => 0x709e0d05024ce007000a01602068c8620070001c160206a98120070001c160d050254a0070001c040d05004860070001c360b010287c0070001c3e020682824007000709e0206824920070002c040d049248e0070001c060205025480070017c160205164820070001c1602068d9460070001c16020500482007000ec080b01034140970001c5e0d0f024ce007000a01602068c812007
  | 7, 0, 15 => 0x1c060b01074120070001c5e02068255c0070001c4a0d05024860070001d5a0b01029260070002c04ac050248e0070001c160206aac200070001c160255028120070001c5e0206888120070000814092090c8e0070001c160206890020070001c162505024820070001c16a906a68120070001d500b01034120070001c060b010d8200070017c040d05164860070001c1602068254e007
  | 7, 1, 0 => 0x1c162506828460070001c16025b028120070001c1602050256a007000ec163701034140970001c040d08828120070001c1606068287c0070001d680b01028120070001c042b0502486007000ec0e2f010343c0970001c16b306828120070001c160205024684170001c160d1b040ce0070001d64b106828120070001c162506890120070001c060258028120070001d5e020682812007
  | 7, 1, 1 => 0xec384f01034140970001c360b05024ce0070001c16021f124820070001c1648068287c0070001c5e0206878020070001c160206825720070001c0602050f8860070001c06b101028120070001c1602068147c0070001c160206829700070001c160205024740070001d6e0b01028120070001c040d0502468437000ec0e0b01035340970001c160217028120070001c360b0102492007
  | 7, 1, 2 => 0xec0e0b010346c1070002c040d05025800070001c160606824920070001c060b01014120070001c1a0a1f19c8600703864160206814120080002c040d050048e0070001c1602050257e0070001c1602068287c0070001c160206af8120070001c1602068257a0070001c040d1f124860070001c060b03028120070001c16bc06828120070001c1602490287c0070002c040d052ed74007
  | 7, 1, 3 => 0x1c16020531c120070002c040d05318120070001c160d050258a00703864160206828120080001c16020682812c470001c164806824920070030c160206828120070001c060204924860070002c4a0d050248e0070001c1671010340a0070001c1602068253a0070001c06020a828120070001c060b010287c0e70001c160206b08200070001c162506a68120070001c06c10102812007
  | 7, 1, 4 => 0x2c040d0502468477001359a0b01028120070001c160206824920070001c160206a707c007001319a0b0102812007000ec0e0b010287c4170002c040d05165980070002c042b050248e0070002c040d05025960070001c160206b28200070001c16c901028120070001c160206b2012007000ec0e1b05808140970001c060a0499c860070001c0675010287c0070001c160d02824ce007
  | 7, 1, 5 => 0x10160205024820070001c060b01024920e70001c16020689012d370001c061f010282e0070001c340b0102482007000ec0e02068287c4370001c340b0103494007000a01602068c87c0070000c1602050f88e0070001c040a04b48860070001c060b01028620070001c1625068d8200070001c040d05345a00070001c160d050259e0070001c160206b38120070001c1a092499c86007
  | 7, 1, 6 => 0x1c067501024920070001c160206854200070001c3e020685c920070002db20206828120070001c060b05024ce0e70001c160256028120070001c16026c02812007000ec0e0b03034140970001c340206824860070002c040a0491dae0070017c160206829ac0070002c040d1f1248e0070380c160205014120080001c06d501028120070001c1602068c4920070001c040a6a02486007
  | 7, 1, 7 => 0xc1602049248e0070002c040d6e025b6007000ec0e0b0102492417000ec0e03010281243700071aa0206828120070001c067505024ce0070001c3e0d0505cce007000a0060b010c812007000ec0e0b010340a0970001c660d0502486007003681602068281200700010040d05024860070002c6e0206828200070002c1a0a1f19c8e0070001c160d050c4ce0070001c1602068d868107
  | 7, 1, 8 => 0x1c1602050f8740070001c160206b78120070001c5ed501034120070002c1a092499c8e0070001c1602170287c0070001c160206829ba0070001c040d05024860e70001c5e020f02482007000ec0e0d05024ce437000a0160d19024ce0070000c160a0499c8e0070001c060b01298120070001c160206828125370001c16130682802007000ec0e0206824924370002c040a049488e007
  | 7, 1, 9 => 0x681602068248e0070001c160205025260e70001c040d4d024860070001c160d05025c0007000ec0e1f0103414177000709e020502482007000dc040d0502486007000105e0206878120070001dbe0b01028120070001c1602051f07c007000ec1602068287c4770017c160206828b2007000ec0e0b01034143170380c160205024020080001c160615828120070001c16020682802007
  | 7, 1, 10 => 0x1c16021582812007000ec500b0103464097000ec060b01028124770001c1602068142e0070001c060272828120070001c1602052187c0070002c6e0206828460070002c660d050248e0070001c16e401028120070001c060b01029700070002c040d19025c60070001c16e2068281200700071c2020682812007000081a0a0490c8e0070001c1625068281200700070344f0103412007
  | 7, 1, 11 => 0x1c16eb06828120070001c160239828120070001c16023e02492007000ec160206824924770001c040a1f10ca40070001c162e05024ce0070001c040a0490dd40070001c160206828123470001dd20b01028120070001c1602049247400700070040d05025d00070039c160206828120070001c16020682812e670001c160217024920070001c16021b040820070001c160206a6846007
  | 7, 1, 12 => 0x1c361a05808120070001c16f006828120070001c3e02158282e0070001c160206829de0070001c1602068f8920070002c040d050248e0e7000ec160d05024ce47703bb8160206828120080001c160606828200070001c160276828120070001c1602068281e0070001c160a0499c740070002cba0d050248e0070001dd80206828120070001c040d1b040860070001c060b010287c007
  | 7, 1, 13 => 0x13c040d05025ea0070001c04092490ca400703864167101034140080001c160205025e80070001c04f305024860070002c040d4d0248e0070001c16020682846f270001c040a1f104860070001cee0b01034140970001c32020687812007000a0160206825e20070380c320b0102812008000bc040d0f0248e0070001c160204a18920070001c360205024860070002c6e0206a6812007
  | 7, 1, 14 => 0x1c160205024a63a70001c3eb101034140070001c167106829f0007000ec0e0b010b8140970001c160605024820070001c060b0102492007000a016f701034120070001c160206829ec007
  | 8, 0, 0 => 0x1c160d0502420670040000e0b0103414097900200007058081a0a30824010007e02c040d050248e0080001c160206828127f0040000e0b01034121024802000280382c040d050f8010000382ce20206828200080001c160206829f6090040000e0b01035b80a04802000070103414d10490c0100003be8060b01028120080001c16020682812f900400000070182c140933801c00070580814091f104010000382c9e02068287c008
  | 8, 0, 1 => 0x17c16020682812470040000e2f058081a1e0480200007058081a0a110240100003809280d0502486008000007607058081a0a1f38000e0b01034143e2480200007058081aff05024010000382c040d7f028120080001c3e0b01034143e0040000e0b0103414096d8020000705bf4040d04924010000380c160205025260080001c060b010d814090040000e0b01034145104802000000382c1a092499c00e00038081a0a048f886008
  | 8, 0, 2 => 0x1c160206828129e00400000070d02c040d04801c000b548081a0a0491c010008101c160206828120080001c160206828463e0040000e0206828124368002000280380c160205024010000382c040d050255c0080001c1602068d812490040000e0b0103415010480200007058081aab05024010001d81c160206828121780001c060b2780814090040000e0b01034150004802000070182c040d050241d000038081a0a0490cfa008
  | 8, 0, 3 => 0x1c16020682813080040000004058081a0a04801c001c0593c040d05024010000382c040d050260e0080001c16024a03414230040000e0b014181a0a048020003b0382c040d05078130000382c040a118250c0080001c160206828b2100040000e0b278081a09248020000705c14040d050f8010000001c040d05024860070001e080b0103414090040000e0b0103413032480200007058346c0a0499c010000380cea020682812008
  | 8, 0, 4 => 0x1c5e0b01034143e0040000e0b858081a0a0480200003058081a0a0491c010000380a140d05024860080001c16020682812cc0040000e0b01034140952002000280382c1a0a0499c01000039c4040d05024860080001c16020682a1209004000003b0380c160205025c00070593c1a0a0499c010000380c1602050249200800070500b0103414090040000eb205c141a0a04802000070187c160205024010001401c16020682492008
  | 8, 0, 5 => 0x1c16021582812170040000e97058081a092480200007058081a2304924010000382ce20206828460080001c16020682812a1004000003b0382c1a0a0499dc00070583414092499c010000382c040d052ec120080001c3e0b0682812670040000e0305c14040a04802000001d81c16020682492e001d81c160206828121080001c16028603414090040000e0305808142304802000070f82c040d04924010000387c16710103414008
  | 8, 0, 6 => 0x1c340b0103414090040000e020682812592180200007868081a0a0490c0100005809280d050248e0080001c16025803414090040000e1f0103414090b80200000038bc040d0f02400e001d81c1602068d8140980001c062f0580814090040000e0b0682846093380200028038bc16020682401000058081a0a048f88e0080001c17050103412490040000e0b010341409188020001c0382c040a04904010000382c040a0496482008
  | 8, 0, 7 => 0x16020682812470038009807058081a0a1f0020003b1401c160206828130000382c040d050f88a0080001c160288034143e0040000e2f058081a092480200007058941a0a04840010000001c160206a6812007000ec0e0b278081a0a04c0000f0f058081a0a0480200007058081a0a04b8c0100003c38160206828120080002c040d050248eba0040000e0b01035840a0480200000058dc040d0502400e000e01c040d0502486008
  | 8, 0, 8 => 0x1c160206828643e0040007607058081a0a0492600007058085c0d05024010000382c040d05025f00080001c160206828131100400076070f82c040d0502600007058081a0a1f11c0100003809360d05024860080001c16710103534090040000e0b0103414232c80200007058081a0a1f10c010000382d620206828120080001c160206b2814090040000e2f05834140933802000000e13c040d0502400e00059c46e020682812008
  | 8, 0, 9 => 0x1c16020682813140040000e0b0103412494b0020000705b04040d05024010000380c160205024860080017c0e0b0103414090040000e0b01034151304802000000382c040d1b04000e002681c060b0102812008001300e030580814090040000e0b010341417080020000705c48040d0502401000058081a0a0491cf20080001c160206828123a0040000e0b0126c1a24048020000b388081a0a0491c010000382c040d0502468108
  | 8, 0, 10 => 0x1c16028d034140900400000070d82c040a04801c0e2f0f82c040d05024012000382c040d05026320080001c16020682813180040000e0b010341249218020000705c5c040d05024010000380c1602050c8120080001c16020685414090040022c07058081a0a04802000280382c040d19024010002601c160206824920080001c060b0102812470040000e0b0103414098a80200007178081a0a0f024010000382c040d05024a0008
  | 8, 0, 11 => 0x1c160d050c812670040000e0b014701a0a04802000070580a360d050f8010000382c040a0485c820080001c160d05024ce470040000e0b010348c0a04802000000382c040a1f10400e000382c040d19024920080007016020682812470040000e0b068281267218020000b0103414092c91c01000039d41602068287c0080001c16020682492470040000e0b0103414097a8020003b038bc160206828130000382c040d0526812008
  | 8, 0, 12 => 0x1c1602068d814100040000007058181a0a04801c0007019d4160205024010000382c040d05344120080001c3e0b0103414170040024007058081409208020000b0126c1a0a0491c010000382c040a0f024820080001c040d2a82812430040000e02068281217218020011f0382c040d05024010000001c040d050f886007004780e0b0103414090040000e2f058081a0a0080200007058081a0a04c74010000380c16020518412008
  | 8, 0, 13 => 0x1e420b010341409004000000705808124920801c00000380c040a0490c00e000382c040a0484082008000ec9807058081a0a04c0000007058081a0504801c00073a82c040d04924010000202c040d0507812008004800e0b828081a0a04c00240070103414092180200007058081a0a048f801000038081a0a0f024860080001c060b0146c14090040000e0b01034a209248020000705b54040d05024010000382c040d05024c4008
  | 8, 0, 14 => 0xec0e0b01034143204c0000e0b0103414096b00200000038081a092490c00e001d81c160206828124780001c040d0502420430040000e0b01034140968002001250382c040d05024010000e01d64020682812008004900e0b0103414090040000e0b0146c1a09248020003b0382c040d0502487000039d4160d05024ce0080001c16020682813230040000e0b0103414095d00200007058081a0a04c88010000382c040d05024fa008
  | 8, 0, 15 => 0x1c040d1b02812430040000e0b01034480a1f002000000380c1602050241ce000382c050a06828120080001c164f0102812410040000e83058081a0a0480200007058081a0a118400100003ca0160206828120080001d640b01034143e0040000e0b0103414099380200007058086c0a04904010000382c040d050264c008000000e0d05024ce430038000e0b01090147c0480200007058081a2404840010000382c4a020682812008
  | 8, 1, 0 => 0x1c16020682a58090040000e0b708081a0a048020004c9002c040d05024010000393c040d0502486008000000e033a808140900380000070f8081a0a0b801c0007058081a0924a84010000382e560206828120080002c040d050242e470040000e1a0593c040d04802000070580a540d05024010000002c040d050f88e007000a00e0b0102812410040000007058081a0a18801c0007058081a0a04ca4010000382c040d05024f2008
  | 8, 1, 1 => 0x48016020682812470040025e07058081a0a048020000b01034141e0491c010000382c040d054b812008000a00e0b198341409004000003b0382c040a04905c000705cb4040d05024010000382c040a04924820080001c16020682812f10040000e69058081a0a04802000070f82c040a049040100003ac8060b01028120080001c1602068280a09004001f807058081a0a1f0020001c0382c900d05024010001401c040d0502486008
  | 8, 1, 2 => 0x1c16020682813320040000e0b013941a0a0480200007058081a0a04964010000382e1a02068281200800000760701034140921b8000e02068281249218020005f0382c040d050f8010000382c040a118248200800000500b0103464090038000eb2058081a0924802000000182c040a0491c00e000387c040d0502486008004c40e0b0103414090040000e0b0103415300480200007058081a0a04ba0010000380c16021202812008
  | 8, 1, 3 => 0x1c160d1202812670040000e030580814091d002000070103414092195001000038081a0a11824860080000016020682492470038000e3d058081a0a048020000705aa4040d050f8010007e01c060b01028120080002c040d0502420470040001734010341409238020005a0382c040d05024010000382c040d12024920080001c16029983414090040000e0b0103415141f0020000705bdc040d05024010000e01c16020682812008
  | 8, 1, 4 => 0x2c040d1b02812470040000e03058081a0a1f002000075682c040d05024010009b81c160206828120080017c0e030580814090040000e0b010348c0a1f002000079b02c040d05024010007e01c160206824920080001c5e0b0102812410040011a07058081a0a048020000705808560d05024010000382c040d050250000800000160d05024ce470038000e0b0103414099a80200007828081a0a0490c010000387c16020682846008
  | 8, 1, 5 => 0x1c160206828133b004000164f0103414092380200007058081a0a049bc01000038bc160206890120080001c1602050248652004000be0b0103414092c8020005f0382c040d049240100003ce8160206828120080001c16029c8341409004000be07059c4040d05002000076682c040d05024010000380c16a901028120080001c16020682812010040000e0b9c0081a0a0480200007178081a0a0490c010001401c16a90103412008
  | 8, 1, 6 => 0x1c173e0103414090040001602068281249238020000705809280d050f8010000f82c040d050248e008000000e0b01028123a0038027a07058081a0a0480200007058081a0a04cf0010000382c040d0515812008000000e0b010b814090038000e0b0303414090b8020003b03ac8160206828130001402c040d050c8120080001c16a9010341249004000500b010341409238020005f0382c1a0a0499c010000382c040d04924a0008
  | 8, 1, 7 => 0x1c1602a003414090040000e0b0103414090b8020000b828081a0a0491c010000382c040a19024820080001c060b01028123e0040000007058081a0a1f001c000705cfc040d05024010000382c040a049048e008000edf807058081a0a04c0009807010341409218020000b0103414230491c010002f81c160206828b2008002880e0b0103414090040000e0b01028124121802000070182c040d0492401000000ec16020682812477
  | 8, 1, 8 => 0x1c16020682812340040000e27058081a0a0480200007058081a2419024010001782c040d050248e0080001c1602068283c09004000fc070103414092180200007058081a091f124010000382ce202068287c0080001c040d050c812430040001602a10341409238020003b2f81c16020682813000038081a0a0490c8e0080001c060b0125014090040000e0b010341409a0802000070d82c9e0205024010000382c040d2a82812008
  | 8, 1, 9 => 0x1cea0b0102812410040000e0ba28081a0a048020000705cd0040d0502401000039a41602068287c0080001c17440103414090040000e0b0103414093600200007058081a6a05024010000382c040d0502686008000000e030580814090038000e0b958081a0a1f0020003b0382d520206828130000001c040a0490ca40070001c16024a03412490040000e19058081a0a04802000070583414091f19c0100003ac816710682812008
  | 8, 1, 10 => 0x1c16710103412490040003807058081a0a1f00200007058081a0a2c8f801000039d4040d05024860080001c16fd0103414090040000efa058081a0a048020003b0380c160206828130000382c040d05025180080001c16020682812120040000e0b01034140934002000074180c160205024010000380c16710102812008001e816020682812470040000007058081a0924801c0007a302c040d05024010000382c040d0502420008
  | 8, 1, 11 => 0x1c060b0102812590040029007058081a0a048020000705aa4e20d050240100003d1c160206828120080001c16024d834143e0040000e0b278081a0a048020008d0382c040d050f8010000387c160206814120080001c16020682813030040007607058081a0a048fa0000b0103414092191c010000382c040d05025260080013016020682812470040000e0b010346c0a04802000070146c1a0a0490c010000001c040a0490486007
  | 8, 1, 12 => 0x1c160d05024b2670040005007058081a0a188020000b01035b80a0491c01000058081a0a04be48e0080001c16020682812490040000e0b01034140969802000070f82c040d05024010000e01c160206824920080001c160206824b2490040000e0b01034154904802000073802c040d0502401000038081a0a04a90860080002c040d050c81247004000760705809280d05026000280382c040d05024010000e01c060b0102812008
  | 8, 1, 13 => 0x1c1602120281241004000ea0b010341409238020014b0382c040d05024010000017c160206828b20070001c06cd0580814090040000e0b0126c1a09248020000b01034140923b6c010000001c160206828020070001c1602a503414090040007607059c4040d05026000074b82c040d05024010000382c040d05024a80080001d5a030580814090040000e0b390081a0a048020001c0382c1a0a0499c010000380c16024d82812008
  | 8, 1, 14 => 0xe0b010ac14090038000e0b0103414171f00200007058081a1e0484001000000081a0a0490c8e007000000e0b1283414090038000e0b010341409a6002000071782c040d0502401000038081a2405024860080001c1602170283c0900400016028d8341409238020000705818040d05024010000201c160206828120080001c160206890142304c0000e0b015081a0a04802000000580814092091c00e0003ac8040d0502486008
  | 8, 1, 15 => 0x1c060b01028121700400016020682976092380200007a780c160205024010002f81c040d0502486008000000e0305808143e0038000e0ba70081a0a04802000000382c040d0502468e009001c1602068287c0080001c1602068283c3e0040000e7a058081a0a0480200007058081a0aa6824010002f81c160205024820080001c360b010341409004000761c0382c040d050260003b0382c040d05024b30007e01c040d0502486008
  | 8, 2, 0 => 0x1c1602068d812100040000e0305808141e04802000070580a800d04924010002681c160206828120080001c1602068242e490040000e0b01034143e3400200007058dc040d050240100003aa4040d05024860080001c16020682812450040000e0b010341409a8002000000382c040d1f12400e000382c040d050252c0080001c16028803414090040000e0b0103414101f0020003b0382c049b06828130005101c16020682492008
  | 8, 2, 1 => 0x4800e0b0103412490040000e0b010343c092480200007058081a0a19024010000382c040d05026a6008000700e4f0103414090040000e0b01034140923802000b2058081a0a0491c010000382c1a0a0485cce0080001ea40b0103414090040000e0b0103414092180200007058081a0a04d44010000382d52020689012008000000e0b068287c670038000e0b0103414095180200007058081a0a1f230010009001c060b0102812008
  | 8, 2, 2 => 0x1200382c1a0a0499c010000382c1a0a0f024ce008000000e03058081249003802ac07058081a0a04802001550382c040d05024010000380c160205024200080002c040d1202812470040000e03010341409218020001c9002c040d05024010000382c040d1b0287c0080386416020682812100048005007058081a09080020007e0382c040d05024010000382c040d0555012008
  | 9, 0, 0 => 0x382c040d05024b20080382ce20206828120080001c160206828120070382c049406828120080382c040d050247c0080380c160206828120080382d520206828120082f81c160206828120087e01c160206828120080002c040d050248e0070382c040d120281200803ac8160206828120080001c040d05024860070382c051b06828120080001c16020502482007039d416020682812008
  | 9, 0, 1 => 0xec0e0b01034140970382c040d05024920080387c160206828120081401c160206828120080382c9e0206828120080382c040d1b028120080001c160d05024ce0070001c160206824920070382c040d05024200080001c060b01028120079001c160206828120080382c040d05078120080382c040d050242e0080001c1602068287c0070382c049b06828120080e01c16020682812008
  | 9, 0, 2 => 0x382c040d050c8120080382c040d050248e0080382c040d05024860082601c16020682812008038bc160206828120080382e0a0206828120080382c040d0508c12008
  | 10, 0, 0 => 0x1c16020682812007
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 49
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
  | 0, 0 => 0xffe00000ffffffe000000000000000fff000000000fff1c3bfffc00007007038e000000070e000e00fffc00001ffffffc00387000000000000000fffff81ffffffffc07c000fff000000000fff0003fffc000070070000000071c0e1c00e00ffffffffe0000000000000000000
  | 0, 1 => 0xf0000000001e1dc70387070018000000000000000000000000000000000003f03fe07e07f01ff01f01fff03e038e3f3c003870f07cc700000000fff0001ffffff800000780fc0f871c7030000e1c3c1f31c3c71c73000078771c0e1c1ce46e000000000000000000000000000
  | 0, 2 => 0x1c70387000000780fc0f80e3f030fff1e3fc1f31c000000038e000071c7efc000000003f03800000000000000f07c07001fffc00000001ffe3877fff83800000000000000e381c38000000000000038e000071c7efc000000003803800000000000000007007
  | 0, 3 => 0xf1c71ccfff1e1dffffff87391b8000000071c0000000e1c0000003c00000038e381800070e1e00181ffc00001fffffffffffff00000000000000fffff81f81fc07fc07c780fc0f87fff030000e1c3c1f31c00700703ffc0007fffffe00e00e1e071c660003c3871f8f1f18dc8
  | 0, 4 => 0xf0000000fffe061ffffff800000000ffffffff80000000003fffffc007fff000000007ff8001fffe0fffffffffc71c0c0003870f07cc7ffffffff0001e1dc7038707391b8000000071c0000000e1c00000003f81f83f8e07e780070e01f0671ffc00000001ffffffffff000000
  | 0, 5 => 0xf01f81f0fffe061fffffff83e63800000007fc7fc0fc0ffc3fe03e003f03f0c71c0608e3810203e21ffe07e079c71fcfb8e3f7efe0ef000000000fc0ff81ff1fc77fc07c787e38e67fff0f1e381c3839c8dc3c71c733ffc7870e3f1e21ce46fffff03e1ffffffc003870f07cc7
  | 0, 6 => 0xf0000000001e1c0000000000007f8ff8fe71c7f3ee38fdfbf9fbdc00000003ffc0007fffffe000001fffffffe0000000000000007007001f80000000000000000783e007800000071c703000000000000003c700700000787000000000e00fe000fc1fc71c0c3ffc78f0f8338
  | 0, 7 => 0x38e00000000038e00078c6807871c719ffff0f11c7e3c7c63723c0000003fff81800000000000001e3803800003c3b8e070e00700700000000fffffffffffffffffffffffffff800003f000000001fc1c007ff8000000000000000000001e1c71c66001c3c78e070ef18dc8
  | 0, 8 => 0x1fffff0000001fffffffffffff87fc7f9ffff0f11c7e3c7c7f73fc00e00c38e381800070e1e019801e38e39800000038e070e007007ffffffff000fffe0000007fffffffffffff800000e038003801c81ffffffffc0fc01f81f80fe00fe0fe0380381c71c0c0003870007007
  | 0, 9 => 0xfff0000000000000000780fc0f871c7030000e1c3c1f31fff800003fffffffffffffff01f1ffc00001ffffffff03f80ff80f8000000000000000000000000000000e00e00000000000000001c01c3f81f83c71c7e7fff8f1e1f0670000000000000003ffc000000000
  | 0, 10 => 0xf01f81f0e380000001c38003803f800000071c7030000e1c0000003ffffffff8e3fff80070e1ffffffe03f03e0001c0c0000000f07cc7ffffffff000007e000000003f83800000000007fc00000003fe03e03ff1ff3c71c7e7fff8f1e1fe67e1e00e0180003c3b8e070e0e0230
  | 0, 11 => 0xfffc71ccfffffffc7038707391b800000007ffffc0ffffe03fe03e0007fff300000007ff8e1dfffe6e003ffffe0000003ffc78ffffffff01f81f0fffe060001c38783e63fffe00e07ffffff000000001c01c3c0000000007870000000000001e0000001fffc0c0000000000000
  | 0, 12 => 0xffe001ffffffffe001fff80007ff801c0187fff0301c7e3c7c033003c71c730000000000000000000000000000000000000000000000000000000fc0ff81f81fc07fc07c7ffffffffffffff1c7e3c7fffffc000000038e380000070e1e001801e38e3800003c3b8e00000e7207
  | 0, 13 => 0xf0e38e33000e1e200000078c6e4787fffffffff0f1ffffffffffffc3f81f83fffc7e7fff8f1e1f067001c01c0638e030471c081018108ffffffff03f007e00e038803f83ff8fc0f871c7f3e000e1c3c1f31fc38e38cffff878fffffffe31b9000000001ffe000071f8f1000000
  | 0, 14 => 0xfffff81ffffffffc07c000fffff8000000fff0003ffffffffffffffffc0007fffffe00000000000001ff1ff03f03ff0ff80f800000000fc7ff81ffffc7ffc07c000000007ff8000fc0fe000000003c7fff300007877ff8e1dfffe6e00000001ffe0000000000000000
  | 0, 15 => 0xfe07e0f0001f9e00000007c19c7ffffffffffffff0000003ffffffff800000003fff800000000000000000001c01c000003800f000c0f01f81f00000000000000000000000ffffffff8000ffffffffffffc000000000000007fffffe0000000038e38000000038e070e0e7207
  | 1, 0 => 0xffe3fe3fffffffe38fc78ffc7fc000000000000f00e001c003800c000000003fe3fe07fc7ffdff01f1fffffffe00000fc0fc07f007f07f01f81f0fffffe1fffffffffe7f800000007fc7fc0fc0fe03fe03e3c07e07c00000000000001e0f80e0038e38000000038e00000e7207
  | 1, 1 => 0xff000000e38fe7c000000000000000000007e07fc0ff8fe3bfe03e3ff8e38cfffffff8e3f1e3e31b91e1c00001fffc3c4000000000000f0e3fe3ffffe1e3ffffffffc7fc078e3fe78000f0efff1e3c3fccfc00000003ffc00000070e0000001fffffffe0000000000000000000
  | 1, 2 => 0xfe07e0ffff1f9fffffff87c19c000000000e38000fff1e3c000003ff800003ffffff80070e00000001e38e399f81ff3bfe3f8efff2ff000000000001e01c70387070018000000007ffffc0fc7ffc7fe03e03c71c730000787000000000e00fe03f03e0001c0c0003870f07cc7
  | 1, 3 => 0xfe07e0f0001f9fffe3c787c19c000000000007fff0000003fffffc007e07c000000000070e1e0f98fe1ff03e1fffc3c4003870f07cc7f01f81f0ff8ffe1f81ff87ffe7f800fc0e000000000000003c1f01c00000003fffffffffffffff1ff1ffc000000000000000000000000
  | 1, 4 => 0xf007e0c0001e1dffe38707c198000e00e071c7000000e1c3c1c31fff8007c3ffffff80070e000018ffffffffe001fffc000000ffffffffe3fe3ffffffffffffffffc7fc7ff03f07ffffffffff1e3c3e0ce03f80000071c7e780000000000001e00e01838e3c3bffc78f0e0230
  | 1, 5 => 0x1ffe3870000007fffffff8e3fffffff1e3ffffffc3c71c733ffffe77ffffffffe5fe00000001f81ff03ffffffff80f8f01f81f0e38e061c71fbf783e63800000007e3ffcfffffe3ffe0fe3c07fffc38e38187fff0e1ffff8fe03f03e1fffc0c0003870f07cc7
  | 1, 6 => 0xfffff81f81fc07fc07c000000007fffff1fc7ffc7fe37e3fffffffc01c01f81f801e00fe0e00000001fffff03fe3f8eff80f8001ffe000000001ffe0007fff80000fff007ff8000ffffffffffc00000000000000007ff8e1c00000000000001ff00003f03ff0000000
  | 1, 7 => 0xffffffff0380060000038003e03800fc0e071c0000000e1c3c1f01fff81f8ffffffffffffffe1f07f0003ffc000000003ffc000ffff000f1fffff0001e1dffffffffffff800e38e60000000e381c3839c8dfff8ff8fc71fffffff8f1fff1ff0003803800003c038e070e0e7037
  | 1, 8 => 0xe38e000001c38780060000ffffff1c0000fffffffffffffff8000ffffffff8007ffe0001f1fffffffe0000000000000000000ffe00000ffffffe0000000000007ffffffff1c7f3ee38fdfbf9fbdc00000003ffc0007ff8000000001ffc0000038ffffc000000000000
  | 1, 9 => 0xffe001ffffffffe001c7880007ff80fc0e071c70300000003c1f01c00000003ffffe0000000000000000071c66000000071f8f1f18dc8001fffcc0000001ffe3877fff9b878e38e671c0f0ee38fdf839c8dc00000003fe3fe07ffffe1ff01f1e1ff1fe7c71c3c4003870f1fdcf
  | 1, 10 => 0x1f81fc07fc07c787fffffffff0f1ffffffffffffc00000003ffc00000070e000000000000001c01ff00003800ff80f8f01f81f00000000000000003803800000000007fc0e001c03fe03e3fffffffc003ffff1c0e1dfffffe1e38e3980003c380000000e7237
  | 1, 11 => 0xfffff81f81fc07fc07c787fc0f9ffff0f1000e3c7c1f33fc38e00c3fff87880070e1e01981e03fffffc71c0c3ffffffffffff001f81f00000000001c38783e63878000007ff8f0e0000000000003ff800000000787000000000000000000001f81ff03f03f80ff80f8
  | 1, 12 => 0xffe00033ffffffe001c788000647fffffff8000000000000000000000000003f000007fc7f1c00000000000001f81ff03ffff8eff80f800007e0f0000001ffe3c787c19c000fff000000000fff0003fffc0000000003ffc0000000000000001ffc00001ffffffc003fff000000
  | 1, 13 => 0xf1c01c00001e1dc0038007381b800e38e07ff8000ffffffc39c81c00000003f03fe07e07f01ff01f000000001ffe0003ffffff000000001ffe000000001ffe3877fff80000000000007fc00000003fe03e000000003ffffe07e07fe1ff01f1fffffffe001ffffffffffffffff
  | 1, 14 => 0xf0000000e38e06000000000000007fe3fe78000fcfe381c383fccfc007ffffc0000000000001fffffe000000000003c038e070e0e003000000000fc0ff800000007fc07c078e38e60000000000000001c01c3ffffffc71c7e7ffffffffffffe003ffc1e0000003ffc78fffff38
  | 1, 15 => 0xff1c71cce38fe7dc7038707391bff80000071c7f3e00000000000003ffff83c71c7e7fff8f1ffffe71fffffc01fffffffffc000ffff0000000000e3800000000000000007ffffffffffffc0ffffffffe03e3fffffffc0000007fffffffffffe0038e00000000038e070e0e7200
  | 2, 0 => 0xfffe1e238fc78f8c6e4078000007e07fcefc0fe03fe03e3fffffffc0000007ff8001fffe01e03fffe1fffc0c3ffffffffffc7ffffffff1c71f9fffe3c787c19c7ffff8fe7ffffffe38fdfbf9fbdfffffffff8e38180000000000001e03f0001c71c0c0000000f07c00
  | 2, 1 => 0xf1fffccfff1e1dffffffffff9bfffffffffff8f0effffffc39c8dffffffffc003ffffff8001fffffe00380381f81ff03f03f80fff0fff01ffe00e38e061ffe0007fff807ffffffffe07ffffc0fe03ffffffc00000038e38180007001e00180003ffffe00000000fc07f007f07
  | 2, 2 => 0xfffffffffff00000000000000007ffffff87fffffffffe1c3ffff1c000000000000007fffffffffffffffffffffffc3c471f8f1f18dc8f01f81f0e380000001c380000007f8ffffe71c7f3effffdfbffffdc007007000007807000e001ce06fe1c71c67fffffc7f1fff1ff8df8
  | 2, 3 => 0xffffffffffffffff81fc07fc07c7fffffffffffffffff0003fffc03c38e38cc0fc01880380e2001a01fe3fe3f9ff1fffbfe3ffefffefffffffffffc0ff81f81fc07fc07c7ffffffffe07fceff8fe3bffcbfc0000000000000000000000000001e38e39800000038e070e000000
  | 2, 4 => 0xffe001ff000fffe00000000007f878000000000f0ee001c003800c3fffe07c3fffffffffffffe0f98ffff8e399fffffffffffff0e72370fe07e0f007001e07e007800180000000000e38fcffff1e3c3e0ce03c71c733ffc78771c0e1c1ce46fffffffffffffffc000000000000
  | 2, 5 => 0xfffc71ccfffffffff1fc77ff97f800fc00071c0000000e1c3c1f003fffffffc0007877ff8e1dfffe6fffffffffc700000003870000000f0fffe33fffe1e3fffc78ffffe4078000007e07fce00000000000003f80003c71c7e78000f1e0000701e000001ffe3c38000000000000
  | 2, 6 => 0xfffffffffffffffc7038707391bffffffffffff030fffffffc1f31c3c71c7300007870000000000000003ffffe0000003ffffffffffffffffffffff8ffe1f81ff87ffe7ff8700019ffff0f1000e3c4000323ffffff33fffffffff8e1dfffe6fffc00001c71c0c0000000000000
  | 2, 7 => 0x1ffe00e380001fffc387fff807ffffffff1c7030fffe1c3ffff1ffffff803ffffffffffffffffe00000000000000000000000000000000001ff0000000001fff80007f878000007ff8f0effffffc000003c0000003fe3ff8000000000000000000001ffe00038e070e000000
  | 2, 8 => 0xff1ff1fcffffe7dffffffff3f7b800fff007ff8000fff0003fffc003c7ff8000007877ff8001fffe01ffc00001ffe0000000000000000000000000000000000000000000000ffffffe07fc0ffffffffffffffffffffc00078700000000000001fc0fc1ff8fff3fffff8fff83f8
  | 2, 9 => 0x1ffe00fffff81fffffffffffc0000000071c0000fffe1c0000003c07007038e3818000000000e00fffc000000003c38000000000000ffff81f0ffffffff81ff87ffe7ff80000007fc7ff0fc0fe03fe03e3c07e07c38e38180000000000001fffffffffffffffffffff000000
  | 2, 10 => 0x7ffffffffffffff000e1c3c1f31fff800003fffffff1c0e1c00000000380381c01c000003800f070c7ffffffff0000001c703870000007ffffffffff8000ffffffffffc003c00000000078771c0e1c0000001e38e0000003c3b8e00000e7200
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfff24900ffffffe924102226582262fff4436da66dfff7cfbfffc0a447407838e0889124f2e464e8affff69341ffffffdb6fb7664ef06aaadb6fffffff91ffffffffda7da22fff002492265fff4083fffc0064708720924a8d71c1e3c24e0afffffffff24922024924c98900a8
  | 0, 1 => 0x1f1c71cc2493e3dc7078f0f393bd556db7fc92488092493262402a088924957f03fe07e07f01ff21f21ddb91e038e3b35b6fb76b6b7d3888924aafff0811ffffff901201788fc0f871c7132249e5cbc9f35c7c71c730924f8f71c1e3c3ce4ef555b6dff6596602cb2ddb9b30fb
  | 0, 2 => 0x80820882490811c7078f0010013ccb52ad0e3f53adb61a37496356202482a39e420473cfefc404804aabf9380d34cdddb6d932f6ff575d5fffc86db6effffef9f7fffabc44492555b68408f3cbf7c00800a222492abdf42047befffe404804223803804104448820912127057
  | 0, 3 => 0x9f9d75eefff3e3dffffff9f3b3bc004805071c0000249e5c880900bc47e07c38e3899124f2e5e4f9affff6db55fffffffffffff64ef06aaa49255fffff91fa5fc27fc87cfccfc0f87fff53a6dbeddbc9f35e667497abffca8d7fffffe64e8ae3e238e664927c795572e5a5468c
  | 0, 4 => 0xf99b25aafffea75ffffffb036034442492afff840849208126c43e5557fff01a699bbfffb265fffeafffffffffe79e6cadb7dfbfb7cffffffffffb6dbf3de797efcfb97fc444925579e0000b6df7ec80900a19a56a978e0562924f2e45b4e54eef6db54001efdedb7dfb64ef06
  | 0, 5 => 0xf99fa5fafffea75fffffff93e6bd116c97affc7fc0fc9ffcbfed3ec47f03f0ce388e99c7132627e2bfdc07e0798e3b8b31c766cec0ea02a2cb2ddfc9ff91ff1fcf7fd87df0771c666db60e1aaa34696ae5ce5e55559b6d8d8b0e3e1c27cacebffff93e1ffffffdb6fb76f6ffd7
  | 0, 6 => 0x5f5249006db7efe9241022265827f8ff8fe73cff3ee79fdfbf9fbdeaab6dbffffeec47ffffff7669f7ffffffff659664acb2ddb9b70ff445fc80049244cadb68107b7f807889008071c713200000010120107c710700924f8f30c162c2ce4afe2246e1fc71c4ca49048949482c
  | 0, 7 => 0x4453ce0049244cabae81072e7807071c719edb60e11c7c387863623e6480403fffa9d24904088090083e38c3904927c7b8e0f1e167257000000006db6efedb6d9b3b7fabaaa9248000000370000000012c13bbfffbfe4924404924993120150d0d5553249393a78e0f1ec1a98a
  | 0, 8 => 0xdb6ff00000016dbefddd9a7df8ffc7f9fdf71f33cfe7cfcff77f800e00c30c3010020e0c1c019003e38e398492746b8e0f1e1a70777776db55000f7ee0000006fedfeeeedb6d5016801e03c017c01881b776db6a80fc01f81f80fe00de0de23e03c1c71c4c8927972727c57
  | 0, 9 => 0x88800000fff08109241020000007c8fc0f873cf53a659eddbc9f35ffffffffffffffffffffffffffffffedb6abffffffff4bf84ffdbfd22249255b00b3016016c04d887c8c8e00e0124951a6182c5849c15c3b81f83c71c766edb0d1a1b065088b6d8009248997ffd02064ef00
  | 0, 10 => 0xf11f81f0e38a224493cb9593a6bf88d80d071c7132249e5c981b01bddff6fd78e3dfb924f2e5fffffee22d02a0001c4c8000000d258d5ffffffff924916f249264c4a5d61112492a8007bc000000037e43e47ff1ff3cf3cfeffdf1f3e3fe6fe1c00e01808238330c060c0c0220
  | 0, 11 => 0xfffe79ccfffffffd7478f2f7dbbd556db2afffffc8ffffe93fed3e5117ffb31249132fffba75fffee600096cbe00000024904899b10f9f99fa5fafffea75fffffff93e6bffff24e07ffffff69a2c595bed5c7c410400924f8f2080408088409fba49201fffddfd24820444cb04
  | 0, 12 => 0xbba001ffb6dbb340017ef80007ff041c2196db60201c7c387803202fef7dffe492440492499312015088b690009248995b6d02064ef0033349355fc8ffa5f81fc07fe87efbfbefbbedb7bf71c7c387ff7ff6803603c38e3880124f2e5e469a63e38e3804927c7b8e0b161e7257
  | 0, 13 => 0x60628a11000c1c200000060c4c45056db7fc924080b6df7eeecd3ee3b81f83fffc766edb0d1a1b065001c01c0630c0304618081018108d5d34d22036006e00e0308027827f8fe0f873cff3e659eddbd9fb5fa3aebaeffff274fffffffc35b1501020845b6c000071f0e1200400
  | 0, 14 => 0x6db6e90db6d9b3b5a29a22fff2aa492265fff4083ffffe7ffffffffffe6447ffffff524955555b6dffff9ff03fb7ffbffb4fb2aa4b65ffc7ff91fedfc6ffc87cc44000007ff8408fd2fe108000017d7fff31b6dfbffffbe7dfffeef99a49001ffe99b524820444cb00
  | 0, 15 => 0x6605a05000158a00000006c1947ffb6daafffffff49208137f6ff5ddc92400003dfb8000000899608444924abe01e602d03d80fb10f9fbbfb7ff9249101249264c480544446db7ffff8408ffffffeecd3ec002492a80000005b6fbf64048043a38e3904925c7b8e0f1e1e7257
  | 1, 0 => 0xe6e3de37db6d5ca38f870f6c7d41112492ada05f80f00be027c43e6a8b6cbf7fe7fe47fcfffdff69f6aab6db5400000dc0b407b006f06fbbfb7ffffffff5fffffffffe7fd112492affc7fc0fc0fe03fe43e7c47e07c38e3899124f2e5e4f9ae2a38e3804104c5b8e09121e7257
  | 1, 1 => 0xff524900efbfefe9241022265825556db7fff6ffc8ffcff7ffec3efffcf3ccfffffffaebe5cbcb9f19c1c41001b6d8384208000408900e0e3be3fdb6c1c33cfa74f4c6d40f8e3be79249f1ef3c3e7c7dc9fe222492abffc2047fffffe404805ffffffff659664a4924c98940ac
  | 1, 2 => 0x8ee97eaffff1d9bffffff96d395044012050e38408db61a34000003ffedb6abffffffffffffec9de0c7e79e7bbf93ff7bfe3f9efff2ff0a0c30cc2493e11c7078f0f1839d152cb3bffb7fc0fc7ff87fe53e47c71c730924f8f71c1e3c3ce4eee23f03e0001c4c8927972f27cd7
  | 1, 3 => 0x6607e0f000158b24824486c19400000000000337700000015b6d54447607c0820889124f2e564e9afe3ff13e1f7dc7ccb2f972f2fdd7f33f93f5ff8ffe5f93ff97ffe7fa88fc0e030c313224964cbc9f15c0000000134d336a69a448c91e01ffffffff24922024924c98900a8
  | 1, 4 => 0xe407e0c0c31c9bb6c30606c190588ec0f871c7112249e5cbc9d35eee8007c2db6ecd00056ac0001afffffffff249efde4924c9dfdbfdeee3fe3fdf7dddbbefb76f6c7d47ff93f87fffffffdb61a35372cb03b81200071c766a4904080906001d00e81c38e38336d868d0c0220
  | 1, 5 => 0x888924aafff0811ffffff9012013ffb7faf8e3ffffdb61a377f6ff6fef7dfffffffef7ffffffffedfe445b6dfff81ff03fb7ffbffb4fbf91fa1f8e79ea75cf3fbf793e6b9112492afe1ffcdfd2fe13fe4fe7d57fffc3aeb9bbffff2e5ffffaffbbf93e1fffddfdb6fb76f6ffd7
  | 1, 6 => 0xeef6da55fffffdbfa5fc27fedfc9112492afe97fe1fc3fe83fe77e57749b42801c01f81b001a009609555965bbfffff23febf9effb0fb555fff0069a66efffe8107fff82666fff557ffa66dffffffffffc0820249221b6c2047ffbe7c40480500120141ff01003f27ff2202402
  | 1, 7 => 0xdddb6daa03c006405a03d803603688fc0f071c3132249e5cbc9f15ebb81f8fe79e766edb4d9a1b075088bffd00d348997ffd932ffff021f1df7ff2493e3defbfffdfbb7f800618660000000a28346868c1cdbb8bf87c71f776edb0d1b9b1750363863984927c6b8e0f1e1e7077
  | 1, 8 => 0xaaadb6fff3cf3016dbefdfd9a7dc006db7ff1c0000b6df7eeecd3eeaa8000fe5966440004d9a000151ffffffff6592202cb2ddb8920aafffa4980ffffffed3458b2275837ffffffffbeffbef7dfffffdfbfe22249003ffc2047ffa448404800ffe4920038ffffd24820444cb04
  | 1, 9 => 0xb3a00177924b32400106080007ef88fc0e071c713224964cbc9f15eaa800003ffffe4249040889000000030c6600000005170e1a10488000db6cc00000016dae9d5d9a39cf8eb8f673c9f1ee79fdf8f9d9de88b6dbd7febfe07ffffe5ff69f7e2ff17e3c71c7cc927972f3fddf
  | 1, 10 => 0x222492559009101681ec05d887cf077df7fedb60e1beff7efeef7ee22240283ffc20436df6ec404804444924abc01ef00903900ff90f9f11f81f0a28a2244114a949386b9112492a9207fc0e003c037e43e5fdfbef74927ffff1c1e3dbff7fe2e28a2880006c580000001e5275
  | 1, 11 => 0xaaadb6fffffff91fedfe6ffc87cf8dfc0f9f9e71b2249e7cfc9f37f838e20c36db070861e0c1c11b01e23f6fffc71c4cadb7dfbfb7cff000d80f00000000493cb9591a69efe924807ffbf7f4920811132c13ffc92403ffffffa490408899608445925abf91ff03f23f92ffb0fb
  | 1, 12 => 0xfff24933ffffffe925162a265c67fffffffdb6cc88d349b362402a020208223f242047fc7f3c404004545b6dbbfb7ff23ffffbeffb4fb0000360f0000001248244848014262fff0036da66dfff4893fffc02222492abffc2046db4d9a000001774003556db7668002fdf000006
  | 1, 13 => 0x1f1c51c42493e3dc3078b0f393bcecebaf57ff971effffffcf9d95ca8924957f27fe47e87f09ff21f333324b55ffe546bffffff206406ccdffeaafff4cdbffffffffff811112492ac807bc090092037e43e6aab64bd7ffffe47edffedff69f6eefffffe001efdedb7dfbffffff
  | 1, 14 => 0xf5524900ebae6ee9240002265820fbe3de69249fdfe383c787fcdfc0012495400000000000013621f3555b6dff6db7e23cf2fdf9f30fb22249255fc0ff809001006fc87c8f8e38e61041912a28346869c1dc3bb7fbfc71c766fffffff7f6ff688bffc1e9248997ffd4a9ffff28
  | 1, 15 => 0xff1e71cce79fe7dc7078f2f3d3bff89208073cff3e41008111128113bfff83d75d776fffad5bfffe51fffffe01fffffffffd224ffff0480000000e3800000000000000007ffffffffffffc8ffffffffed3effffffffe4924405b6fbf77669f61838e11049218338e0f1e1e7202
  | 2, 0 => 0x49240c21868103046801f9a69aafe4ffdefd0fe13ff4bf7ffffffff6db572fffe9d3ffff51fbbffff5fffddffffffffffffd7ffffffff9e79d9bb6d366c6c1d47ffffcfe7ffffffefbfdfbfbffdfffffffffcf3cd94924993929159e23f0201c71c4c8925020f27c04
  | 2, 1 => 0xdfdfffeefff7effffffffffffbbfffffffffffdf9effffffefddbfdddfffd5524bdfbfffa041fffffa667927abf91ff4bf23f92fff0fff55fff00ebae6efffe8107fff823bbb6daafe07ff7fc0fe03ff6ff7c45a05438e38991207201e4b1aa0012495400000000b407b002402
  | 2, 2 => 0xfffffffffff9911b6d366c480547ffffff87fffffffffeddbffff5c00000000000000124b2646468a7ffffffffb6da38679f4e9e98da8f11f81f0e388000493cb95012417faffffe77dff7fffffdfbffffdc4c704710920f897041e243ce0efc5cf3ceffedff87f1ffe1ff9df9
  | 2, 3 => 0xffffffffffffffffedfe6ffedfeffffffffffffffffffdbb7fffeb3030c30880d801080380c2001a01fe7fe7fbff3fffbfe7ffefffefffffffffffe4ff81fc9fe4ffc87cffffffffff6ffdeffcff7fffcbfc0020020082000010412240040043e38e39849230238e0f1e082022
  | 2, 4 => 0x33200155000b32400000000007e8f8a28a21249f1ee103c107949d7ffffb7ebfffffffffffffedffaffffefbddfffffffffffff7eff770cc06c0a007001a06c00680018000000000061864d4920810120c027e71c733ffcf8f75d1e3c3ce4effffffffffffffff6da6cdcdcbac
  | 2, 5 => 0xfffefbddfffffffff5fcf7ffdffe00fc05071c2020249e5cbc9f00bfffffffffffffffffffffffffffffffffffe792202db7dfba924aae4fffe33db6c5cbfff870ffffc41f9820807e4ffde49008111308102a80003c5146440000d1a0000513f208201ffe7c79248204044204
  | 2, 6 => 0xffffffffffffffff7d7efeffdffffffffffffffdbafffffffedf3fc7c71c730924f8f6180c1818844888bffdfe9248997fffdfbfffffbffffffffffcffe5fdbffdfffe7fd0500019c9240800008304000223ffffff33fffffffffbe7dfffeefffe49201e79e6c8000000404804
  | 2, 7 => 0xc45ffea0eba44cbfffcb97fff817ffffffffdf7bf7ffff7effffffffffffeabffffffffffffffffe0c222002004104448000000004004000000ff00000000016ed80007dcfccb2d57ff9f1effffffc91981bccc80403fe3ff9240040089900911104111ffe1023ae8f1e002002
  | 2, 8 => 0xff9ff5feffffe7dffffffff3f7be66fff007ffa66dfff4893fffc017d7ffc01b6dfbffffa449fffe09ffe49201fff32212482040000000800000024908108201020000001116db7ffe07fc0fedffeffed3effffffffedb6fcf69a4d9b1a85585dc9fcbff8fff37fdbf8dff93f9
  | 2, 9 => 0xeefffefffffffdbfffffffffffdc004925075d0000fffe5c880900bc47807038e38991041224a4f0afffe492016db7e79040204044204ffffdbf5ffffffffb7ffb7ffffff99b49aaffc7ff2fc0fe03ff63f7c47e07c38e38990004081809109fffffffffffffffffffffedefae
  | 2, 10 => 0x7fffffffffffffffffffffffffffffe9a623fffffff5d1e3c89d60c623903a1c11c448923912f270d7ffffffffb6d9911e797efc490557ffffffffffeeedffffffffffea87c618620924f8f71c1e3c08c40c3e38e2004927c7b8e02041e7204
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 109 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 109 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 343 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 343 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 343 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 343 then wireAt i else 0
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
  | 6 => 1
  | 7 => 252
  | 8 => 387
  | 9 => 19
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0x681f2843
  | 7, 0 => 0x3ea6761b3d6d90453c1464d73abf5c35395d73d238b4604b38b1d8b0341521d83315346130e893b32f6984fa2f3605002f2ce4cc2d121e5d2d0125432ce16d0d2cc663a72a2fc90329e34875295b615628ea922228e171ee274327e32699e79226897c5b26041914254d36b0231151c22277646120962ebf1fbbfa2b1fb8a6361cf51ab41caf01861bf5e1041bcad3701a8af6b418c949bb16a9a7d614ec88eb14a557e0149c24eb137d159a12373fbc122445001099bed0107b70780f6354fd0eda3acc0e602a860e150fb00d524d0d0c51f0e90a6e173a0901a0620891d3ec072f7f9a06f32c2d04fa5018046c56c7045ad59202f837d300e40cbc00e34541
  | 7, 1 => 0x847892e4846c584a84554d6182af60f18159c9f080980f6f7ebd748f7e0913087e01dd267dc6b32f7b6994847b15675379fe75a0772f27b1756ed07473a42e167318b3507108e7e36f73b4f66cf2899a6c6df3a36badbfa76af397156a5d6d8d6789532e65a3f96a6501cb2c64b2fce36401096263e0daa362fb6819623591a85f57bf115e119fcd5da6d7bb5cecb17c5c09abb45be9bf4c5bc1c96e5b5bdba75aa9b19959f28e575886daca577cac4655e5f96d53e2c52951c3b814513139684deb8f024bd466e34bb054c54b49022a4982a83a48eba98648d1af4748a074f04898db1647690df24763d51246a7880d421dfd19420439e54128b8583fbe8184
  | 7, 2 => 0xc861f688c639282cc5c05a0ac5786091c5464492c536760fc3376a2fc16ce0f6c047c27ebdb777b3bd816734bd166e26bc2ed787ba7e2584b9fc4fa0b80f6085b777c4cfb7551651b69d0daeb5f12616b4c678f3b17be717b03607c1afa095e0af03fbbaadc0bf04ad4d2290ac9d4b7eac65e7a8ac5bd2c7ac590283ac52b293aafa63baaa1d5a1ca89574a1a84df81ca5c41861a5b7b460a5560739a3d1e73ea2b7fc6fa13bc2729f6208409ef1b5419dede79d9dbfc3e49d1992669c542b6c9a1ae87b9a10188b979656a29757d6ef95100f3090faa9728eaf71d78da15e9c8b7a402989602e0789187f7188db1f0e87ef607b86f2950e8676cf7185ab3a86
  | 7, 3 => 0xffefecafffd52eb8fe3e28e3fe2ccde8fd9c6aa0fbb3eaeffb7b65c8faf2d2aafaa06856f9b23920f85763bff8534844f72cb833f6819ca5f4a87c20f48dc47df4264e6df264f621f1558e16f0af8180f09ba2f8eefdf988eee682d4ee5c41c7edb5ee6dec9982bde5fd3d0de5d3c32de5cf861ae485ba91e123dac1e0277a65dfc005fcdda7b50cdcd3cf97dbef145fdb57c61adae8fa02da7d8061da656d29d9ec8cf9d92f797bd90dbaecd8c02ba6d72631afd633f60ad6159a45d5723b89d4c61c2dd4a27a0dd49d8724d411b917d2a0df49cf1008b0ceb9b6ddcde82ec6cdd53e1bcd679067cd3d5fe9c945605b
  | 8, 0 => 0x3380ffa732f7a626326090e231caa44b315793512efa42272eb4e17b2eaf12402e8161812e5ad0f42dc2dfc42b61d0852a92cbe42946da2728e43b1e2835eea32603f20d22a83ace227957f7224177ba1fbbfa2b1dedaf2f1d6cc1251cca14431bfa5e071b23c1681aea0a4d1a8a871e19d9378517beeb92179e9253165c071915ecdf7b15d5932115c9f8f414a557e0143b447a13e03d4013753dcd13172ba712859ef011f2fca41133706110fb98ac0ebf39420e0815b50dd52f760c5d09e50c51f0e90bfe0a830a79ceff0a1fa6d609d68ccf090539cd07db97c807c4f17b05dedabf0542e9eb04c063540449746d03b7b6530335e21d011ae94c00274461
  | 8, 1 => 0x5ccd19515c4f4d0e5bf1e6dd5be9bf4c5b5f44915abc8ed05ab1743c5a659f5157273c375709eed656bc14ea55ce8c7e54faa4b6547a381d536d36bc53064a7252d9dbb35259d3f65169f3c250a5f51e4fb656414f47666b4f23b3f54eaf31d84d8b8bdc4d654bd94c976bcf4b68370a475dbbe84732c7a14719203d455186bb454ab35b451cc42c44fac7644464ac9d4328eb014273a13c41bedf3841579f7d40fbaa5140bb7374404f1c0b3f2081f13ea9d6383e95daab3e70b6583d5b38783d421e443bef7fd43ab903833a5d6d8d3958a0f338e1339038b59803378e462f375cae673758d8c136c21e2336703f89360b263134f24128343d60ba340a2dc3
  | 8, 2 => 0x7d7af2fe7c5139427be224367b4f81ea7b36ec387a915ed17a72d595796de2c7789c2ad6781bbe88781b5a2d775fe21d7656ba3b761042237546e97a7506df3b744b2fc67432ac4a73d6544573c806ee723112c2716e180b709007b36fe334a96fdeeb236efb5b9c6e9f6f316dc9ac696db13d6a6d7021b16ce1db266be59fe46bdfc9916aa6156169dfb63469a020e96992b6f76990f250698745fb687be4eb686b79bd67fd978d670c27f96633c4bb65a9e554658d4dec653f8376650d018564fe0ced640b0b2163e0daa363457f72632cf8986256236e623d59bb61aab76f619d587e615fcb715fe8db155faa0f485f41db0e5f0070025d220a4f5ce185ba
  | 8, 3 => 0xa9dcb0daa854886da787170ba6c36e48a69ea38aa54897d8a4bc5e18a41dbc29a2dc573ea2856c09a1227608a02f27be9f665d639e6b37349d99e6009d7dd3be9d74f3089c702a6a9c2db8489af4a6149a6fb1559a24df759a1f044199a889eb99563c299953801d9856c76d980b9786973ed5bb971576b396d0746a96bfd52d95beaa3692e93b1e92b76c1d92271bc392251e769222e77090ca03d5904481bd8ed83cbc8dbb17a38cf9d90f8cf5db518bd5dd3d8b313f378a59084f8a31c075890870db888cc9de887fc317873abcfc86ae6631863dcb3485e9baae848e733983f51b8581a96b4a81825f167f3218677e66cd0b7e29b6107dbe67387da9a8a7
  | 8, 4 => 0xd8a058a1d6d9413cd64c5e49d54d50f2d4950c5cd3360f72d303e22ad2ef6187d292fa8ed220727dd12c9509d0a58c92d0a04b2ccf539ec1cd75390ecd3d5fe9cad798a1cacc134fcaa8a944c93813c2c88e04d1c8056c20c78ef939c6961c3bc4fea445c401c7bcc3c94e1ec397ce49c28895cfc25b793ec24a4dcbc1a17268c0b1d38bc01f313fbf203be4bf043721be46a967be3cff8dbd29a123bc61b383bbe65413bb73ec4ebaf6b536bac7e909b94a71c2b91526ddb777c4cfb7304f88b5f3d32ab36f1e86b359fd8cb2fefee4b1b9b89cb12b8a76b0ba412eafe6373aae13f666adb40031ac905a35aba938e9aba72f48ab8343f3aa8f5ebaaa83b7fa
  | 8, 5 => 0xfe2ccde8fdcbb131fd95197efc481500fbb07c3ffb8c9ad2fb7f6cb6fa8ae9a3fa15893bf9305a69f6ba45b7f65a6128f5fca222f589f083f50052a3f1b3c92ff0e506c5f0ca0198ef56e089ee43f5cfed4cb68ceb9a0147eb6e52dfea52f08fe9c11186e98d012ee955a311e90c618ae7919837e6b6c017e5b9d19ce5b3348ae548998ee48b24f7e3e7eb29e3db6be9e39c45fae2b31bb3e2699555e1daa23be1b418c1e18cd7c5e052c65fe02ff8c6dffc3c88dff6d8e6df995cf2df7e4a35df752a01df632782df333469ded08536dec9a6b6dd4e61d9dcdb46dbdcae7700db8f2f5ddb22e5a3da3e4308da3bba91d9ce1a0cd9b0c9aad980a4dad8a178c2
  | 8, 6 => 0xff8781e4ff4ee851fea82cdd
  | 9, 0 => 0xfbb07c3fdec9a6b6ac905a359222e770904481bd6992b6f7475dbbe83f2081f13d421e44343d60ba31caa44b2eaf1240227957f719d9378515d5932113753dcd12859ef011f2fca40542e9eb
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x14204000000100009081000161020000000a000084000042081000161000010020400010400006a08080012101000802000003840c000708100012100000042020001840800070808000a1030021220400008408000708000006100002002000000000400000010000000300000000003244000003080c0004200
  | 1 => 0x8110100014200000284040002081800c0103000242060001840c000108180016101
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 31 (i % 32)
def CV : Nat → Nat → Nat
  | 6, 0 => 0x0
  | 7, 0 => 0x38a3431462cb0c328d18d2c514630b18a189207185103081
  | 7, 1 => 0xd00462452c14542ce2064c54874452c240618e3cd24b18b
  | 7, 2 => 0x34418f0433912030ce50310b0c60c33ca617595145286403
  | 7, 3 => 0x7464014567d47877470cb0c234b05c18b2896c919a646146
  | 7, 4 => 0x3c859b1c310218f78520386070b6844d40c92c68037c3145
  | 7, 5 => 0x68f0de7831462020440cd0860c615d0da7e219a18971c350
  | 7, 6 => 0x19034351815d0c80cb61414181f2e531c0859063cd0e0163
  | 7, 7 => 0x31414674618570640438669812019a0c618f11415d
  | 8, 0 => 0x8031435051440c60c318614419c15019e185183186185426
  | 8, 1 => 0x1464430c52c63861450c60cb1461851860ca2860c514d146
  | 8, 2 => 0x1061850da6de1843451467460c51460cf7c379b0d48060c5
  | 8, 3 => 0xc608310d0c318a1472030da0c318a6a6842183341185186
  | 8, 4 => 0x3c34c918e18518645c0c80e018618b3842226c310f09470b
  | 8, 5 => 0x18a6230856941451831661430c614605a0c619a6061510c6
  | 8, 6 => 0xc64450c618538321d8030c518b61f08318f203218043102
  | 8, 7 => 0x34518f60318210510318661415d6e60c61861451601410c3
  | 8, 8 => 0x24c1469c39837c39c30430c61890c61468041a719e703145
  | 8, 9 => 0x98f14314611a15018d18f2850c510551d19b3891901857dd
  | 8, 10 => 0x1461510d02410e87033891450d01121453671831a714b103
  | 8, 11 => 0x18110119481e0c30c318d2060c55057442463c31037dc9a7
  | 8, 12 => 0x4150
  | 9, 0 => 0x61461851861430c3186143143103
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 10 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_119 roots_119 8 s ws hint
  | 1 => checkCutEntry dom_123 roots_123 8 s ws hint
  | 2 => checkCutEntry dom_63 roots_63 8 s ws hint
  | 3 => checkCutEntry dom_115 roots_115 7 s ws hint
  | 4 => checkCutEntry dom_55 roots_55 6 s ws hint
  | 5 => checkCutEntry dom_59 roots_59 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 6 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_127 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_119 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_123 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_63 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_115 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_55 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_59 _ hc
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
private theorem z5 : ∀ i, 0 ≤ i → i < 2 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 16 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_16 : ∀ i, 16 ≤ i → i < 32 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_32 : ∀ i, 32 ≤ i → i < 39 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 7 32 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 39 → Z 6 i = true := (range_split z6_0 (range_split z6_16 z6_32))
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
private theorem z7_480 : ∀ i, 480 ≤ i → i < 488 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 8 480 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 488 → Z 7 i = true := (range_split (range_split (range_split (range_split z7_0 (range_split z7_16 z7_32)) (range_split (range_split z7_48 z7_64) (range_split z7_80 z7_96))) (range_split (range_split (range_split z7_112 z7_128) (range_split z7_144 z7_160)) (range_split (range_split z7_176 z7_192) (range_split z7_208 z7_224)))) (range_split (range_split (range_split (range_split z7_240 z7_256) (range_split z7_272 z7_288)) (range_split (range_split z7_304 z7_320) (range_split z7_336 z7_352))) (range_split (range_split (range_split z7_368 z7_384) (range_split z7_400 z7_416)) (range_split (range_split z7_432 z7_448) (range_split z7_464 z7_480)))))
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
private theorem z8_544 : ∀ i, 544 ≤ i → i < 558 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 14 544 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 558 → Z 8 i = true := (range_split (range_split (range_split (range_split (range_split z8_0 z8_16) (range_split z8_32 z8_48)) (range_split (range_split z8_64 z8_80) (range_split z8_96 z8_112))) (range_split (range_split (range_split z8_128 z8_144) (range_split z8_160 z8_176)) (range_split (range_split z8_192 z8_208) (range_split z8_224 (range_split z8_240 z8_256))))) (range_split (range_split (range_split (range_split z8_272 z8_288) (range_split z8_304 z8_320)) (range_split (range_split z8_336 z8_352) (range_split z8_368 (range_split z8_384 z8_400)))) (range_split (range_split (range_split z8_416 z8_432) (range_split z8_448 z8_464)) (range_split (range_split z8_480 z8_496) (range_split z8_512 (range_split z8_528 z8_544))))))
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

def target (x : Fin 7 → Bool) : Bool := (340282366366341254751301914241654096000 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [4, 2]⟩, ⟨.and, [7, 6]⟩, ⟨.or, [1, 4]⟩, ⟨.and, [1, 7]⟩, ⟨.or, [4, 0]⟩, ⟨.and, [9, 0]⟩, ⟨.and, [11, 10]⟩, ⟨.or, [5, 13]⟩, ⟨.or, [12, 3]⟩, ⟨.and, [15, 14]⟩, ⟨.or, [16, 8]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_105268__k11_aux

theorem PEqualNP.Outside.V_meta_105268__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366366341254751301914241654096000 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366366341254751301914241654096000 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_105268__k11_aux.upper, PEqualNP.Outside.V_meta_105268__k11_aux.lower⟩
