import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_99399__k11_aux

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

def dom_87 : Nat := 0xff00ff0000000000ff00ff
def goal_87 : Nat := 0xffffc8c8ffffc8c8a0a00000a0a00000ffffc8c8ffffc8c8a0a00000a0a00000
def roots_87 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_111 : Nat := 0xffff0000ffff0000ffff0000ffff
def goal_111 : Nat := 0xffc8ffc8c8c8c8c8ffc0ffc000000000ffc8ffc8c8c8c8c8ffc0ffc000000000
def roots_111 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_119 : Nat := 0xff00ff00ff00ff00ff00ff00ff00ff
def goal_119 : Nat := 0xffffc8c8ffffc8c8e0e0c0c0a0a00000ffffc8c8ffffc8c8e0e0c0c0a0a00000
def roots_119 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xffffffc8ffffc8c8ffe0ffc0a0a00000ffffffc8ffffc8c8ffe0ffc0a0a00000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_87
def pairsG : List (Nat × Nat) := [(3, 67), (5, 21), (6, 70), (7, 23), (7, 71), (16, 80), (17, 21), (17, 81), (18, 82), (19, 23), (19, 83), (20, 21), (20, 84), (22, 23), (22, 86), (64, 80), (65, 67), (65, 81), (66, 67), (66, 70), (66, 82), (68, 70), (68, 84), (69, 71), (69, 85)]
def r1sG : List Nat := [3, 5, 6, 7, 7, 16, 17, 17, 18, 19, 19, 20, 20, 22, 22, 64, 65, 65, 66, 66, 66, 68, 68, 69, 69]
def r2sG : List Nat := [67, 21, 70, 23, 71, 80, 21, 81, 82, 23, 83, 21, 84, 23, 86, 80, 67, 81, 67, 70, 82, 70, 84, 71, 85]
def mpG : Nat := 0x1ffffff
def pool6G : List Nat := [24271972090645, 18988169380688, 72598152368198, 72598202699843]
def xsM : List Nat := roots_87.map (· &&& dom_87)
def goalM : Nat := goal_87 &&& dom_87
def NN : Nat → Nat
  | 4 => 1
  | 5 => 7
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xa7fe5ac
  | 5, 0 => 0xf118bb6ccf45e67da0a83da6a038f1748ffc980876b0b96f36f05f18
  | 6, 0 => 0xa038f174
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcc00cc0000000000000000cc00cc0000000000cc00cc5500550000000000550055ff00ff0000000000000000ff00000000000000ff0000f000f00000000000f000f0aa00aa0000000000aa00aaff00cc0000000000000000
  | 0, 1 => 0xff00cc0000000000ff00cc0000000000000000ff00ff0000ff00000000000000ff3300330000000000330033
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x32104
  | 5, 0, 0 => 0xb32145a32615261945326145321845321475326545
  | 6, 0, 0 => 0x326145
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 20
  | 5 => 24
  | 6 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 88 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xe00000719c74f9f249ff8000003ff0781e07b060db61c0000
  | 0, 1 => 0xe3ffe801ffffff003fe398e2
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x5ea28aaf59c74f1a249ffd5b5a97ff57a1e97b0e5db7ffd5b5
  | 0, 1 => 0xffffff800a9295a002b4298e2
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 25 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 25 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_87 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_87 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_87 == dom_87) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_87 goalM u ys) : RunD dom_87 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_87 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_87 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_87 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_87 roots_87 goal_87 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_87 goal_87 := by
    have h0 : isConstB dom_87 goal_87 = false := by decide +kernel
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

end S_87

theorem low_87 : Lower dom_87 roots_87 goal_87 7 := S_87.noCircuit

namespace S_111
def pairsG : List (Nat × Nat) := [(3, 67), (6, 38), (6, 70), (7, 39), (7, 71), (8, 40), (9, 41), (10, 42), (11, 43), (11, 75), (12, 44), (13, 45), (14, 46), (14, 78), (15, 47), (15, 79), (32, 40), (33, 41), (34, 38), (34, 42), (35, 39), (35, 43), (35, 99), (36, 38), (36, 44), (37, 39), (37, 45), (65, 67), (66, 67), (66, 70), (68, 70), (69, 71), (72, 104), (73, 75), (73, 105), (74, 75), (74, 78), (74, 106), (76, 78), (76, 108), (77, 79), (77, 109), (96, 104), (97, 99), (97, 105), (98, 99), (98, 102), (98, 106), (100, 102), (100, 108), (101, 103), (101, 109)]
def r1sG : List Nat := [3, 6, 6, 7, 7, 8, 9, 10, 11, 11, 12, 13, 14, 14, 15, 15, 32, 33, 34, 34, 35, 35, 35, 36, 36, 37, 37, 65, 66, 66, 68, 69, 72, 73, 73, 74, 74, 74, 76, 76, 77, 77, 96, 97, 97, 98, 98, 98, 100, 100, 101, 101]
def r2sG : List Nat := [67, 38, 70, 39, 71, 40, 41, 42, 43, 75, 44, 45, 46, 78, 47, 79, 40, 41, 38, 42, 39, 43, 99, 38, 44, 39, 45, 67, 67, 70, 70, 71, 104, 75, 105, 75, 78, 106, 78, 108, 79, 109, 104, 99, 105, 99, 102, 106, 102, 108, 103, 109]
def mpG : Nat := 0xfffffffffffff
def pool6G : List Nat := [38548577593382, 111116395161638, 81428876568134]
def xsM : List Nat := roots_111.map (· &&& dom_111)
def goalM : Nat := goal_111 &&& dom_111
def NN : Nat → Nat
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 6, 0 => 0x8166842f
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffff000000000000ffff00000000ff000000ff000000ff000000ff00f0f00000f0f00000f0f00000f0f0cccc0000cccc0000cccc0000ccccaaaa0000aaaa0000aaaa0000aaaaffff0000ffff0000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 6, 0, 0 => 0x2c6886
  | _, _, _ => 0
def stateW : Nat → Nat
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
  | 0, 0 => 0xffc0007ff0000003ff0000ffe0f03c0c780fc1e0e038307cf39fc1b068e72cb59ffffff8000000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffea507ff5deaa97ff052bffe0f43d0e794fc1e5e97afafcf39fc3b0e9e72cb59ffffff840a215
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 52 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 52 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_111 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_111 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_111 goalM u ys) : RunD dom_111 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_111 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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

namespace S_119
def pairsG : List (Nat × Nat) := [(3, 67), (5, 21), (6, 38), (6, 70), (7, 23), (7, 39), (7, 71), (16, 80), (17, 21), (17, 81), (18, 82), (19, 23), (19, 83), (20, 21), (20, 84), (22, 23), (22, 54), (22, 86), (34, 38), (35, 39), (35, 99), (36, 38), (37, 39), (37, 53), (48, 112), (49, 53), (49, 113), (50, 54), (50, 114), (51, 55), (51, 115), (52, 53), (52, 54), (52, 116), (64, 80), (65, 67), (65, 81), (66, 67), (66, 70), (66, 82), (68, 70), (68, 84), (69, 71), (69, 85), (96, 112), (97, 99), (97, 113), (98, 99), (98, 102), (98, 114), (100, 102), (100, 116), (101, 103), (101, 117)]
def r1sG : List Nat := [3, 5, 6, 6, 7, 7, 7, 16, 17, 17, 18, 19, 19, 20, 20, 22, 22, 22, 34, 35, 35, 36, 37, 37, 48, 49, 49, 50, 50, 51, 51, 52, 52, 52, 64, 65, 65, 66, 66, 66, 68, 68, 69, 69, 96, 97, 97, 98, 98, 98, 100, 100, 101, 101]
def r2sG : List Nat := [67, 21, 38, 70, 23, 39, 71, 80, 21, 81, 82, 23, 83, 21, 84, 23, 54, 86, 38, 39, 99, 38, 39, 53, 112, 53, 113, 54, 114, 55, 115, 53, 54, 116, 80, 67, 81, 67, 70, 82, 70, 84, 71, 85, 112, 99, 113, 99, 102, 114, 102, 116, 103, 117]
def mpG : Nat := 0x3fffffffffffff
def pool6G : List Nat := [24624696086549, 107783064331846, 111270592663619, 111269839770960, 7917271404565, 24409947710997, 24623169344848, 111485055805008, 107783061327942, 107971556545859, 54311508135957]
def xsM : List Nat := roots_119.map (· &&& dom_119)
def goalM : Nat := goal_119 &&& dom_119
def NN : Nat → Nat
  | 5 => 8
  | 6 => 58
  | 7 => 31
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xf21024fae409502dd48ea748bc0c19daaf11f8ba9ee8d7b59106bd6521c0ff1e
  | 6, 0 => 0xfcf6bc6afcb86c3dfa3cc45cf610c9ebf08528e8edbd8510ec4a942ee43141cbe422cd46df952a18d7b22933d7501d26d52f0985d1b30fc8cbe4cf89c722e95dc6ff8b21b91d70d1b73a2bf3b726baddb56abc26b34f3092a4fc1e0e9d85a95494dd1d35933067018f4cbc8c8bd461ac7a1cc49679e044d47763797b71465b586fd28a476bfe2a846af03d3768190a0767c37bdf662fea45626d4f4854e35e654edae85f49d7b28a490ca8204796d99a3b2a8dd03b0fcc94308dd1a826fae95e23ebb8c62099a2711d49dd9a178a9df5164fe45616477960135bf421129ca1ab0ae6d68b0861fe9d
  | 7, 0 => 0xfee325e5fe93ff06fdf919b2f8ad5c21f8739231e37a9bc3e1bfe3c0dcd4d7f1da8dfe87d3ddc970ce0f8931c5580fd0b99b7f08b16773e6ae8b23179c3a8c3987baa2dc85e85c637ec2570e79675eb66fad8d066c19aef86ad3d4086981f9dd6502e0db64980b295fbc4a4a5b2202474c026c32200bb9b715eddc02
  | 8, 0 => 0x66c2c4d1
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x5500550055005500550055005500550000000000000000ff00ff00ff00ffff000000ff000000ff000000ff0000f000f000f000f000f000f000f000f0cc00cc00cc00cc00cc00cc00000000aa00aa00aa00aa00aa00aa00aa00aa0000ff000000ff000000ff000000ffff00ff00ff00ff0000000000000000
  | 0, 1 => 0x880088008800880088008800880088330033003300330033003300ff00ffc000c000c000c000c000c000c000c0a800a800a800a800a800a800a800a80f000f000f000f000f000f000f000fff00ff0000000000ff00ff00000000c800c800c800c800c800c800c800c8a000a000a000a000a000a000a000a0
  | 0, 2 => 0xff00aa00ff00aa0000000000000000ff00ff00ff00ff00ff000000ff0000ff000000ff00000000000000000000ff000000ff000000f0000000f00000ee00cc00ee00cc00ee00cc00ee00cccc00cc00cc00cc00cc00cc00cc00ccff00cc00ff00cc0000000000000000e000e000e000e000e000e000e000e0
  | 0, 3 => 0xff00ff00ff00ff00f000f000f000f0f000f000f000f00000000000000000ff00ff00ff00ff00ff00ff00000000ff00ff00ff000000ff00ff00000000ff00ff00aa00aa00ff00ff00000000ff00ff00f000f000ff00ff00000000aa008800aa008800aa008800aa0088f000c000f000c000f000c000f000c0
  | 0, 4 => 0xff00ffff00ff000f000f00ff00ff000f000fff00ff00ff00ff00a000a000a000a0ff00aa00ff00aa00aa00aa00aa00aafa00fa00fa00fa00f000f000f000f0ff00cc00ff00cc00ff00cc00ff00cccc000000cc000000cc000000cc0000330033003300330033003300330033
  | 0, 5 => 0xff00f000ff00f000ff00f000ff00f0f0000000f0000000f0000000f00000ff00ff00aa000000ff00ff00aa0000aa00aa00aa00aa00a000a000a000a0f000f000f000f000f000f000000000ff00ff0033003300ff00ff00330033ff00ff00ff00ff00aa00aa00aa00aaaa00aa00aa00aa0000000000000000
  | 0, 6 => 0xff00ff00cc00cc00ff00ff00000000ff00ff00ff00ff00cc00cc00cc00cccc00cc00cc00cc0000000000000000ff00cc00ff00cc00cc00cc00cc00ccfa00fa00fa00fa00fa00fa00fa00fafc00fc00fc00fc00fc00fc00fc00fcff000000ff000000aa000000aa0000ff00f000ff00f000f000f000f000f0
  | 0, 7 => 0xcc00cc00cc00cc00c000c000c000c0ee00ee00ee00ee00ee00ee00ee00eeff00aa00ff00aa00ff00aa00ff00aaaa000000aa000000aa000000aa0000aa00aa00aa00aa00aa000000aa0000fa00fa00fa00fa00aa00aa00aa00aa
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x28540f0145102380528534c01450c22c0528524801451031c0518510309440c20405
  | 6, 0, 0 => 0x1d1444870180144483080600674511209802857d209e601d1440c2018070511208060001440c201406c5112080601a1444820180285112640600a158482018a144482017700a5844825580284512080600a1444c201802851120916
  | 6, 0, 1 => 0xa1444ac0180144ad2080602a1440a001802854872c0600a1444a9a1801444829c0602615208b018018a15208b62851120a501c0285412080600a1444a401807454822c0600a16348201802a212108060062851121d802840a00406
  | 6, 0, 2 => 0x261444820180dc5112080600a144d82d58018a112081601d1120810180285134080600a1441e0018018a1440a0600a1734880180285c8d080600a1120b10180745102800600a17048201802afb92080602a1444820180b451120806
  | 6, 0, 3 => 0xa144f42018029208b040600a14448c018028513c3c0600a14424201802bb112e80600a1444b90180285112e00600a14280b01802844870406
  | 7, 0, 0 => 0x285112a4201ca15f112080728511234201ca1444821c0728511284201ca144482800728513c48201ca885112080728511208101ca144b92080700a112081018a144d92080729614448201c0285102800628511208b01ca14448201e7
  | 7, 0, 1 => 0x2854822c0628511208055ca144482e807285cc448201caec5112080728511208801c02851121c06285c8448201ca1444820357006285112098074511208062af14448201ca144482028728511208f01c62851120807
  | 8, 0, 0 => 0x2851120806
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 34
  | 6 => 46
  | 7 => 46
  | 8 => 40
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 120 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 6 0) :: stateWires n (ids >>> 6)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3e4f9e649f923000003ffffffff00000ffc0ffe03c0f0380e3e07e0e0381e070000306c1866d81b73fffff003f001ffffffc00000000
  | 0, 1 => 0x1806061c7c7f1f87e3ffff000000000e01f300c0060d818730fc3f1fc707e07ff003fffc0000000001806e61f700c0000c00072
  | 0, 2 => 0xc1b06000000003fffffff03ff8000000000000000000038003e0000e0381f87e7df4380e0781f9c7d0e03800000000300c0000c3807e
  | 0, 3 => 0xfffffe038f81fbc0f0000000000fffffffff00003ff003fffc0000fff06ffff00003fff03fffc000000000198606dc4000038003e07c
  | 0, 4 => 0xfffffff0fffffc1f81fffff0030001cb06c1866d81b73f1bc6e038f81f8380e3ff1ffffd000001e00e7003c7f1f87e06382
  | 0, 5 => 0xf03c0fff8ffff8000038003e000ffc00ffff06c0306c1800c00072f03c0e03800003fff1ffffc6382fffff19b606dcf06c1800000000
  | 0, 6 => 0xffc38ffff00003ffffc781f9c7d0e038000000000380e0781f9c7df1bc6f9befedfff8fe3f8fffc7f00000198006c03c0f0380e3e07e
  | 0, 7 => 0xe0380000e01f33ecf87edf9f7fc1b06fff6fffcc0000066001b00c1b06198006c03c6f1866d81b73
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3c4f1c649d123000001aaeda936a96a5ffe0ffe4bd0f43aaefe97e5e97a5e1fc51b70ec38e6d8bb735695a001f001b7ffffe551256c9
  | 0, 1 => 0x4290a1816261c685a168780eb92541504a1be21f30ac28e2d8b9730bc2f154405a07ff003fffd00245695a5a1fe61f700c00a2c8a972
  | 0, 2 => 0xebfaf954495b07fffffff93ffdba96a5954095a02a5a97ff83ff92dfb7e7fbfefdfd7a5e9787f9c7dfffff954495b2750d41aaefa97e
  | 0, 3 => 0xffffffffffffffd0f4200024048fffffffffd5bb7ffa97ffff56a4fff0effff44997fff43ffff406cc3b0e39b62edcfd0f43aaefe97e
  | 0, 4 => 0x2a44bff0bffffd16a5fffffbdf6bffefafebef7dafff3f7bdefbbffedfffffffffffffff080205e00e704285a1687806382
  | 0, 5 => 0xfd7f5fffbffffa80a03aa83e912ffe04ffff6ecdb0ec38e6d8bb73f43d0eabbd01b3ffa17fffd63a6fffffbdf6bffef0ec3844101241
  | 0, 6 => 0xffd7affffc51b7fffff7d7fdefd5e97a140485127fffff7d7fdefdf7bdefbbffedfffafebfafffd7fa96a5bde0bfe4bf5fd7ffeffffe
  | 0, 7 => 0x5e97a5e1fe71f77edf9feffbf7febfaffff6fffce04810e680bb12c3b0e39a42ed4fdef7ae6dafb7b
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 54 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 54 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 62 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 62 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 62 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 62 then wireAt i else 0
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
  | 5 => 2
  | 6 => 28
  | 7 => 15
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0x5c20a9ed23ebb8c6
  | 6, 0 => 0xef714055eb82ee3beb787581dc01d74dd2e2d68acb219187c36c3856be927f589e63a7ee85c3903d8552916384eb1540814065c97ceb1339764cf209735e4b797326532f68a04e1866c2c4d15c8c44f45abe33c85929afe44b479594339c613d2e4ca9d71d7f12380d9deeab04188d32
  | 7, 0 => 0xeda32f29de2c90f5b81bd132ab989b5c92f883ab8381e5777fb503087364ddb366c2c4d163548af5292c55cc14543f840e7a6fca0c0f5fe5064346da
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x61000018a200000284000001080000121000000000000038402a06290000050100
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 31 (i % 32)
def CV : Nat → Nat → Nat
  | 5, 0 => 0x10
  | 6, 0 => 0x3822838766335364353445430332
  | 7, 0 => 0x333333333333333
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_87 roots_87 7 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 4 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_119 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_87 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_119 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_119 goalM u ys) : RunD dom_119 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_119 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 8 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 8 0 = true)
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
private theorem z7_16 : ∀ i, 16 ≤ i → i < 31 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 15 16 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 31 → Z 7 i = true := (range_split z7_0 z7_16)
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
  scr dom_119 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_119 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_119 roots_119 goal_119 9 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_119 goal_119 := by
    have h0 : isConstB dom_119 goal_119 = false := by decide +kernel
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

end S_119

theorem low_119 : Lower dom_119 roots_119 goal_119 9 := S_119.noCircuit

namespace S_127
def pairsG : List (Nat × Nat) := [(3, 67), (5, 21), (6, 38), (6, 70), (7, 23), (7, 39), (7, 71), (8, 40), (9, 41), (10, 42), (11, 43), (11, 75), (12, 44), (13, 29), (13, 45), (14, 46), (14, 78), (15, 31), (15, 47), (15, 79), (16, 80), (17, 21), (17, 81), (18, 82), (19, 23), (19, 83), (20, 21), (20, 84), (22, 23), (22, 54), (22, 86), (24, 56), (24, 88), (25, 29), (25, 57), (25, 89), (26, 58), (26, 90), (27, 31), (27, 59), (27, 91), (28, 29), (28, 60), (28, 92), (30, 31), (30, 62), (30, 94), (32, 40), (33, 41), (34, 38), (34, 42), (35, 39), (35, 43), (35, 99), (36, 38), (36, 44), (37, 39), (37, 45), (37, 53), (48, 56), (48, 112), (49, 53), (49, 57), (49, 113), (50, 54), (50, 58), (50, 114), (51, 55), (51, 59), (51, 115), (52, 53), (52, 54), (52, 60), (52, 116), (64, 80), (65, 67), (65, 81), (66, 67), (66, 70), (66, 82), (68, 70), (68, 84), (69, 71), (69, 85), (72, 88), (72, 104), (73, 75), (73, 89), (73, 105), (74, 75), (74, 78), (74, 90), (74, 106), (76, 78), (76, 92), (76, 108), (77, 79), (77, 93), (77, 109), (96, 104), (96, 112), (97, 99), (97, 105), (97, 113), (98, 99), (98, 102), (98, 106), (98, 114), (100, 102), (100, 108), (100, 116), (101, 103), (101, 109), (101, 117)]
def r1sG : List Nat := [3, 5, 6, 6, 7, 7, 7, 8, 9, 10, 11, 11, 12, 13, 13, 14, 14, 15, 15, 15, 16, 17, 17, 18, 19, 19, 20, 20, 22, 22, 22, 24, 24, 25, 25, 25, 26, 26, 27, 27, 27, 28, 28, 28, 30, 30, 30, 32, 33, 34, 34, 35, 35, 35, 36, 36, 37, 37, 37, 48, 48, 49, 49, 49, 50, 50, 50, 51, 51, 51, 52, 52, 52, 52, 64, 65, 65, 66, 66, 66, 68, 68, 69, 69, 72, 72, 73, 73, 73, 74, 74, 74, 74, 76, 76, 76, 77, 77, 77, 96, 96, 97, 97, 97, 98, 98, 98, 98, 100, 100, 100, 101, 101, 101]
def r2sG : List Nat := [67, 21, 38, 70, 23, 39, 71, 40, 41, 42, 43, 75, 44, 29, 45, 46, 78, 31, 47, 79, 80, 21, 81, 82, 23, 83, 21, 84, 23, 54, 86, 56, 88, 29, 57, 89, 58, 90, 31, 59, 91, 29, 60, 92, 31, 62, 94, 40, 41, 38, 42, 39, 43, 99, 38, 44, 39, 45, 53, 56, 112, 53, 57, 113, 54, 58, 114, 55, 59, 115, 53, 54, 60, 116, 80, 67, 81, 67, 70, 82, 70, 84, 71, 85, 88, 104, 75, 89, 105, 75, 78, 90, 106, 78, 92, 108, 79, 93, 109, 104, 112, 99, 105, 113, 99, 102, 106, 114, 102, 108, 116, 103, 109, 117]
def mpG : Nat := 0x3ffffffffffffffffffffffffffff
def pool6G : List Nat := [111116395358246, 24409545788181, 54310115167056, 81428792874315, 111168285200405, 7916079622182, 84882313596995, 24624293959701, 56140763637798, 30894945878805, 84791500608848, 81428739346502, 57304750173478, 81480329285699, 56294994486824, 27818756359760, 8131669862438, 33102961518101, 56295433457704]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 5 => 2
  | 6 => 60
  | 7 => 402
  | 8 => 466
  | 9 => 36
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x993a069796f8ebba
  | 6, 0 => 0xff559c6cfed3f6a6f63758c7ee90a233ec84c244e7df2e94e6c9c847e0247e7edc099eb9d7520816d2993c44d12d4ba0c55d643bc1c423fcc14260b9c067cfb8c001035dbed4d7fcbe74452dbc93bd1fb8118d79b4bcb726b36cc8c7b2b15729b1c02771b0629df8adf4fb339f0317e6989ec23e960b632f907e80cf8cf978fa8b72df23865587cc84ef160b789afcba7809c70e701d12366ae96d6d663dc21460a8a6d9608a24d75c00def5513bb3da4d051c034749fdae3c54ddc43a5ffe2f3701c3712c0753bf28f2400228de678726a1f793216e12bf202af72b100579870a2d139008356cae07345092000529b8
  | 7, 0 => 0x256d331d254d36b024f06dd124e08d7224b2ba812457c97323f4142323daaaca23345c0922296db4210621ad20cdd0012022f7f5201c7a391f545e271e99ebb21caf01861c1b4f211bb123a61b81a0291b68deb61aa044c119a37236193520121931313f1827745917c4581e179f56e01677a176166030cc163e723d15bdb96714415da4142b739813a9910b1385109f1384daeb135c295e12373fbc11ed677b0fa26a3a0f3ad1d20d69f8b30cbe7aec0b6c7e5f0b37ca880af0cca80a3ba75e0a35e04f09380fd408ff05a507fb2ad10752c67506cc0a22060a6a3f0585680904bc783901dfc60501a4701e014f1671010daddf00e3454100ddacaa006590fa
  | 7, 1 => 0x4abd17144a9105ab48eba98648471d164640145345d80220448f6a41428bfec14286ca78426a4032421dfd194211d02241c9edef40c821be3f66c3a93e9e3d9f3e5784fc3e06d4c33da1925e3d2edc593c7aba583c766e513c3132a73c1464d73bce382f3b8dcaae3b88248038b4604b383c92a838087fa736a889043675ac1535d2ac59347febe2341521d832607e9c321b92e731e4291430f3381a30ea050630e893b33096061d2fa77c282f3605002ea2529b2e17c79a2df7d7e62dd03e132db8c1c32ce16d0d2c0bc31d2bbf38c12bb7946e2b6264c42b2ee6b129689b07295b615628e7344628c575b7279bda77267a268c265d76572650a4c825de164a
  | 7, 2 => 0x7dbea5f77d6d98b07d6c15fc7c0960437b09463f7aed0e247ae2c92f78bfda437897571878273e6277b1e1af7655c9c1763c3336761b00327570c6d27318b350729fed686fd435046f6cd7e26e93a4626ce4cf136b68de716b3c4b4b6af397156a28a5d7699823836947c995676adaf164e7d4c564dca5dc63e67dd562ccf2c461c56d4a60fd27c85f57bf115ef28c9d5da43b845d4d318a5d1f060f5c8581a55c6f06355c00def55bc1c96e5b4b4ee95a3f1ea55a25d20558fc3f3e584ff6c55843081a577cac465744d1d656b3e7e05672e87f55e5f96d548979ee535ab97551b27c0b51057281508cb8124f9b58fd4f475a144cafc42b4c940c4e4ac5b9a7
  | 7, 3 => 0xa3f43a8ba1d88848a13bc272a12ecd69a02c1f6a9f4f3b7b9f3a78fd9ef5815a9d66ebda9d12b76f9c54ffba9c542b6c9c33970f9c1267809a8f705399e8769b993a630598d1428798c009e397acbdb19757991a97258909971b8fdd97033c9d965f42d8963ad88e91bbdcff9151415f9113a2ba8f9568fc8f2bb52c8f08cbd58ef1f2d68edc8e0a8eac1c1c8df3f5888d6196138b7973b78a6c67b389e1cbbf89da4aa7898530ae8978ff7f8973e9a4881d97e087ef607b875bae168676cf718643783e85361f078505c93884948c6383d55b4e83b5fb248327345182bdd06b82af60f18269d18282649a20821a693f817ed1327e09bf007e0913087ddf8e82
  | 7, 4 => 0xd02833bad008803ecf1008b0ceb9b6ddce48aed4cddc2cc9cd97494dcd679067cc57ed5fcb767168cb214f4fcaaacbaaca14d887c83e3575c7699c7ac639282cc56630fac49de94bc4009111c2dfd697c219e298c16ce0f6c11c134cc0c99b53c0a0095bc07bc497c03691f8bfee87bcbf9a88d3bda6d551bd67066dbbc40b66b94fde4eb9355c5ab89a4bd5b8118d79b7d46b43b7abe818b73af671b6a0808bb5f12616b4e29900b2df2d80b2b322e4b0c05a58b07fffe4b03607c1b0040d53af7c2f46ae996afaae46bcf3ac5bd2c7ac564c50ac2c6002ac013418ab8ae82ca85aec82a80442f3a7fb0f6da7576a7aa6c8dad4a5eb437ea5b70c88a454e127
  | 7, 5 => 0xf5c805f0f4dc82a0f494a606f477ebd1f383f695f2ec0243f2eaf353f2cf0fadf264f621f2467e6df0efa983f01e2c64efc8a02fef189e53eee682d4ee5c41c7ecfa02cbecb0f16cec1a55b1ec0929b4ebc656c8eb7388ebeb1bcae4eab87239ea86bbdde9d2a346e96612c8e8cc06c2e7df2e94e73c13c8e5d3c32de5cf861ae5abbc3ae4cb9d88e3fe676ce1693461e13cfe9de123dac1e01c9ac7df90994cdebad3e1dd1950dedcd3cf97dc40dd8fdc3e8f5edc198727dc185a64dbef145fdbe7d667da208f12d9c529f5d9bfef42d8c02ba6d7734fbbd74b9fccd633f60ad53a5323d4faffb6d4a27a0dd411b917d2f4a8c9d2218c4dd1817556d0298d22
  | 7, 6 => 0xffd52eb8ffa51c9eff797c13fe3e28e3fcef2995fcd60895fc6db308fc3f4841fb9fd784fb7b65c8faa06856fa63eaaef9867827f905cab7f7aedcd5f72cb833f6be1b59f6119b6e
  | 8, 0 => 0x201c7a391e9031351dedaf2f1cf51ab41cca14431c4f9d401c429a3b1bfa5e071b7a5e6c1b23c1681afe2ed51a69146e1a0a904719adf71317beeb92179e92531795e897166637bb15ecdf7b1526407d14e4c63813e03d4013b9b29913a6229013741cbf1203cd3d11f56dd811a74fbc1134d98b10cf47f70fd78a7a0fccaf800fc3b1df0f6354fd0f3fa5900f3ad1d20f0eb80d0dd52f760dcb36fc0d82bce40d3268a60c773f860bfe0a830a7b81a90a6e173a0a39349c09d68ccf09c00ece08f35af207c4f17b074f616d069910f80650719205dedabf053879fc04d9263804c063540449746d03b7b6530335e21d02c61e3b02aad2c5029f3d0300ddf2a3
  | 8, 1 => 0x3ef803273e95daab3e70b6583d4653de3c5a87423bef7fd43aea5bdc3ad1ad2e3ab903833a93fdb63a5d6d8d38e1339038b59803379bce513758d8c13674907336703f8936650291360b263135d682b2353ad8eb351f28e73415ef49340a2dc333fa8a6f3380ffa732f7a626321af59831cd2cc231a908833152d1b930ef0df92ee480802ecb0af82e8161812e5ad0f42e4d59812de250752dc2dfc42dbc729b2d9c2f0a2d85324f2b61d0852b1fd4852adb030f2a4383fa2a23fcd82a134ad929d9da5e29bd37e22946da27292cd5a028d33cda281f543527b71d74277001772617efd5254a64ef24ebbc0224582c842337f35b22a83ace224ab55920d53b2f
  | 8, 2 => 0x611f4c9560e2837260de9ed75faa0f485f0070025ee1b02f5ec4e5225e76f40d5e46c38d5df314645d220a4f5cf92bd15c435a695c2d31435c09abb45b642e405b104e755abc8ed05a3189ca58afec95582b812f57071c3855ca6f1f52f4ce4052c743405288adbf5169f3c250a5f51e4fd860234f3dc68f4ee79c974ea4dd984c976bcf4c197ce34beff0934b8bd0864b68370a4999d4f84982a83a48262bfc47aa86504763d5124747e7a84732c7a14729fcca4719203d46a7880d467d24f3465f8381460f732744fac76444bce07c44a1f9124464ac9d42a96605416b83fa4129e34b412705514123d2d441063c8740fbaa5140c7e707404f1c0b404bf199
  | 8, 3 => 0x8269d18280f8674380bf2f2980761e007fd0a08c7f07cb617eb1fcf27e439ce07e29734e7df89e587ddf8e827d7af2fe7cd1c3137c5139427b6994847b34b1e67b0689127b0410d47a915ed179eed83c796de2c7789c2ad6781bbe8877b1e1af7703944876f5200b75ae762f757c98e9757993917546e97a748f851c7433b9e77432ac4a73f5bfea73d6544573c806ee739aba4d72f0848b723112c270c409cc6ff842d26fe72bac6fe334a96def1a866ddf9bf86db13d6a6c6fb5386c3fb0cc6c2af9786aad1ab56a49ed7c69982383698745fb686b79bd67fd978d66ef4261668492776673a3f3650d0185640b0b21632cf89862fb681961ea5a3f61c4ca09
  | 8, 4 => 0xa87d0737a854886da850758ba8249728a787170ba7325707a6c36e48a641cd3da4219285a390573ea2856c099fe86e8d9fdffdca9f7083209ea809f79e6b37349ddc40279d88b8ae9d5b548d9d4346a79cc887c49c702a6a9c2db8489b53d3019ac5a49b9a24df759a1ae87b99e605dd99a889eb9980045f98a02c33988a940b9856c76d973ed5bb95a5e40292e93b1e925f47ca92271bc390bdf7528f7e85b78f76f72b8ed83cbc8d8d8c8c8d6196138c564a1f8bf9ac1f8bd5dd3d8af104c38abc432d8a5c00318a31c07589b41fc0891d8b73890870db878f7c00873abcfc86ca8c49869920c3863e8dca8552cf1784833e2e84515c628319792382bdd06b
  | 8, 5 => 0xd4faffb6d4950c5cd3803890d3360f72d2ef3c3dd2cc32a8d271b2e9cfb0dd63cf539ec1cd75390eccaea0ebcbf8a2e1cb9ed109caea6e3dcacc134fcaada87dc93813c2c88e04d1c7b2b977c6961c3bc5d12534c5abd254c4fea445c4c3a943c473b8cdc3cac511c35c2706c31a71ffc2838668c23db30dc2054b3fc1c961a3c1c7c6d9c1a17268c1162fb5c05ae385bffa6377bf203be4beaa9bedbe33af47bd803bb0bceb6dddbbe65413ba7e2584ba193071b94a71c2b917cd8fb8a6039ab7f3667ab7304f88b6e81122b5f3d32ab2eae545b1c03c6db12b8a76afb0ccd5ae42d19aae13f666ac0707d9ac040c56aba72f48ab623f55aaab0016a9dcb0da
  | 8, 6 => 0xf5fca222f4e5aef1f4d53b27f4985f28f43ab31cf4062968f3c280c9f3b5d1abf3481209f2d80fa1f2d2750bf2721ab8f19e7e90f11ca230f0fd7c3cf0ca0198f0c94cbff08bbb4af023cf4bef8f5aa1ef602a22ef56e089ef463ff4eee682d4ee43f5cfed4cb68ced407379ec02065cea6b2033ea52f08fe9c11186e815afe5e7b46f4be7a23e5ee7919837e7484ecae682d354e646e807e548998ee5439b84e42de242e3e7eb29e1daa23be1693461e145aa89e052c65fe04b7191dffc3c88df995cf2df7e4a35deea97d0dd2676c2db9cc1d4db1011a3da3e4308d9d7a6ccd92f797bd90dbaecd85ec19bd76b586dd7575791d744e4e4d6d9413cd5a17579
  | 8, 7 => 0xff1600c5fe02d276fdcbb131fcfd74c7fc959272fc566e63fc481500fbd7cab9fbb7c077fba678c4fb7f6cb6fb615ed6fb443382fad91c3efa3b72c5f9cf5244f886cad6f7022c30
  | 9, 0 => 0xfbb07c3ff4ea3e47f1b3c92fdec9a6b6ddcd7784d292fa8ecd3d5fe9cd087d4bcbc2a3a1c56e85b2be137c31b398956eb2f317faac905a35aa83b7faaa179779a31aba40a11191f49222e770904481bd85e9baae7be7163e6992b6f75c4f4d0e586cdc5d4d8b8bdc3f2081f13dd5d1c130be63352efa4227227957f713753dcd120d0f3e0ebf39420c51f0e90a79ceff
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaffffccccffffcccc0000000000000000ffff0000ffff0000ffff0000ffff0000ffc0ffc000000000ffc0ffc000000000c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8ffffffffffffffff0000000000000000
  | 0, 1 => 0xffffffffffffffffccccccccccccccccccccccccccccccccc8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8ffffffffffffffffa0a0a0a0a0a0a0a0ffffffff00000000ffffffff00000000ff00ff00ff00ff00ff00ff00ff00ff00e0e0c0c0e0e0c0c0e0e0c0c0e0e0c0c0aaaa8888aaaa8888aaaa8888aaaa8888
  | 0, 2 => 0xffffffff00000000ffffffff88888888888888888888888888888888a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0ffff0000ffff0000f0f00000f0f00000ccccccccccccccccc0c0c0c0c0c0c0c0f0f0f0f0f0f0f0f00000000000000000a8a8a8a8a8a8a8a8a0a0a0a0a0a0a0a00000ffff0000ffff0000ffff0000ffff
  | 0, 3 => 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5ffafafafafafafafaf0f0f0f0f0f0f0f0ffffffffffffffffaaaa0000aaaa0000ffff0000ffff00000000ffff0000ffffa5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e077777777777777777777777777777777
  | 0, 4 => 0xffff0000ffff0000aaaa0000aaaa0000fafafafafafafafa0000000000000000cccc3333cccc3333cccc3333cccc3333a8a88888a8a88888a8a88888a8a888883f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3ff0f0f0f0f0f0f0f0a0a0a0a0a0a0a0a0cccccccccccccccc000000000000000037373737373737373737373737373737
  | 0, 5 => 0x5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5acccccccccccccccc33333333333333331f1f1f1f1f1f1f1f1f1f1f1f1f1f1f1fc3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3fcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfc3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3cf0f00f0ff0f00f0ff0f00f0ff0f00f0faaaaaaaaaaaaaaaa5555555555555555
  | 0, 6 => 0x57575757575757575757575757575757f0f0f0f0f0f0f0f00f0f0f0f0f0f0f0fc8c8c8c8c8c8c8c8c0c0c0c0c0c0c0c03333333333333333cccccccccccccccc9999999999999999999999999999999966666666666666666666666666666666ffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc00f0f0f0f0f0f0f0ff0f0f0f0f0f0f0f0
  | 0, 7 => 0xffffccccffffccccffffccccffffccccaaaa5555aaaa5555aaaa5555aaaa555533333333333333333333333333333333aaaaaaaaaaaaaaaaa0a0a0a0a0a0a0a05555555555555555aaaaaaaaaaaaaaaaf0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c0cccc0000cccc0000cccc0000cccc000055555555555555555555555555555555
  | 0, 8 => 0x44444444444444444444444444444444fffffafafffffafaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa8888aaaa8888c0c0c0c0c0c0c0c0f0f0f0f0f0f0f0f0ffff0000ffff0000ffff5555ffff5555fffffffffffffffff0f0f0f0f0f0f0f0aaaaaaaaaaaa8888aaaaaaaaaaaa8888eaeaeaeaeaeaeaeaeaeaeaeaeaeaeaea
  | 0, 9 => 0xffffffffffff0000ffffffff00000000ccccccccccccccccccccccccffffffffafafafafafafafaf0f0f0f0f0f0f0f0feeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeffffffffffffffffffff0000ffff0000aaaaaaaaaaaaaaaaaaaa0000aaaa0000ffff0000ffff00000000000000000000dddddddddddddddddddddddddddddddd
  | 0, 10 => 0xfffff0f0fffff0f0f0f0f0f0f0f0f0f0bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb22222222222222222222222222222222ffffaaaaffffaaaaaaaaaaaaaaaaaaaafafafafafafafafafafafafafafafafa333333333333333333333333ffffffff0f0f0f0f0f0f0f0fffffffffffffffff8888888888888888aaaaaaaaaaaaaaaa
  | 0, 11 => 0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0cffffaaaaffffaaaaffffaaaaffffaaaaaaaa0000aaaa0000aaaa0000aaaa0000f0f0f0f0f0f0f0f0f0f0f0f0f0f000000a0a0a0a0a0a0a0aaaaaaaaaaaaaaaaacccccccccccccccccccccccc00000000aaaaaaaaaaaaaaaa0000000000000000ffffff00ffffff00ff00ff00ff00ff00
  | 0, 12 => 0x333300003333ffffffffffffffffffff5555ffff55555555555555555555ffff0f0fffff0f0f0f0f0f0f0f0f0f0ff3f3f3f3f3f3f3f3f0f0f0f0f0f0f0f0ffffccccffffccccffff0000ffff0000ffffffffc0c0c0c0ffffffff00000000f8f8f8f8f8f8f8f8f0f0f0f0f0f0f0f0cfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcf
  | 0, 13 => 0x55554444555544445555444455554444f0f0f0f0f0f0f0f0ffffffffffffffff0000000000000000f0f0f0f0f0f0f0f005050505050505050505050505050505ffffffffffffffffc0c0c0c0c0c0c0c0afafaaaaafafaaaaafafaaaaafafaaaaf0f0f0f0f0f0c0c0f0f0f0f0f0f0c0c0ffffccccffffcccccccccccccccccccc
  | 0, 14 => 0x11111111111111111111111111111111fffff0f0fffff0f00000000000000000ffff5555ffff5555ffff5555ffff555555550000555500005555000055550000aaaaaaaaaaaaaaaaffffffffffffffff0000000000000000aaaaaaaaaaaaaaaaf0f0f0f0e0e0e0e0f0f0f0f0e0e0e0e0ffffffffffffffffcccccccccccccccc
  | 0, 15 => 0xffffaaaaffffaaaa0000000000000000000000000000ffff00000000ffffffff00005555000055550000555500005555f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f330303030303030303030303030303030ccccccccccccccccccccccccc0c0c0c0eeeecccceeeecccceeeecccceeeecccc33333333333333333030303030303030
  | 1, 0 => 0xff00ff00ff00ffffff00ff00ff00ffffccccccccccccccccc8c8c8c8c8c8c8c80f0f0c0c0f0f0c0c0f0f0c0c0f0f0c0cecececececececececececececececec00005555000055555555555555555555fafafafafafafafaaaaaaaaaaaaaaaaa03030303030303030303030303030303ffffffffffffffffaaaaaaaaaaaaaaaa
  | 1, 1 => 0xfcfcccccfcfcccccfcfcccccfcfccccc00000000000000005555555555555555aaaa0a0aaaaa0a0aaaaa0a0aaaaa0a0abbbbbbbbbbbbbbbbaaaaaaaaaaaaaaaaffffffffffffffff555555555555555555555555555555550000000000000000ffffaaaaffffaaaaffff0000ffff0000f1f1f1f1f1f1f1f1f1f1f1f1f1f1f1f1
  | 1, 2 => 0xffff0000ffff0000aaaa0000aaaafffff0f0fffff0f0fffff0f0fffff0f0f0f00000f0f00000f0f00000f0f0000055557777555577775555777755557777cccccccccccccccccccccccc88888888ffff8888ffff8888ffff8888ffff88883333333333333333ffffffffffffffff00003333000033330000333300003333
  | 1, 3 => 0x33330000333300003333000033330000aaaaaaaaaaaaaaaaaaaaa0a0aaaaa0a0ffffeeeeffffeeee000000000000000055555555555555555f5f5f5f5f5f5f5fcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcd0000000000000000333333333333333305050505050505050f0f0f0f0f0f0f0fcfcfcccccfcfcccccfcfcccccfcfcccc
  | 1, 4 => 0xffff0000ffff000000003333000033333333333333333333ffff8888ffff8888ffff0000ffff00005050505050505050f0f0f0f0f0f0f0f00000000000000000ffffccccffffcccc00000f0f00000f0f00000f0f00000f0faaaaaaaaaaaaaaaaaaaaffffaaaaffffffff3333ffff3333ffff3333ffff3333
  | 1, 5 => 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaa0000ff80ff80ff80ff80ff80ff80ff80ff80ffff0000ffff0000ffff0f0fffff0f0fff00ff00ff55ff55ff00ff00ff55ff55afafafafafafafafafafafafafafafaf0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0accccc8c8ccccc8c8ccccc8c8ccccc8c8ffff0000ffff0000ffffffffffffffff
  | 1, 6 => 0xf0f00000f0f0f0f0f0f0f0f0f0f05050505050505055555555555555555bbbb3333bbbb3333bbbb3333bbbb3333ffffffff88888888ffffffff00000000ffc0ffc0ffc0ffc0ff00ff00ff00ff00003f003f003f003f003f003f003f003f55555555555555555555ffff5555fffff0f0e0e0f0f0e0e0f0f0e0e0f0f0e0e0
  | 1, 7 => 0xccccccccc8c8c8c8ccccccccc8c8c8c8ff88ff88ff88ff88ff00ff00ff00ff00ffff0f0fffff0f0fffff0f0fffff0f0f0f0f00000f0f00000f0f00000f0f0000aaaafafaaaaafafaaaaafafaaaaafafa32323232323232323232323232323232aaaa8888aaaa8888aaaa0000aaaa0000aaaaa8a8aaaaa8a8aaaaa8a8aaaaa8a8
  | 1, 8 => 0xf0f0f0f0f0f0f0f0e0e0e0e0e0e0e0e0ccccccccccccccccccccc0c0ccccc0c0ff00ff00ff00ff00ff00ff00ffffffffaaaaaaaaaaaaaaaaaaaaaaaaa0a0a0a0eaeaeaeaeaeaeaeaaaaaaaaaaaaaaaaacccccccccccccccccfcfcfcfcfcfcfcf555555555555555550505050505050500000ffff0000ffff0000f0f00000f0f0
  | 1, 9 => 0xffffffffffff00000000000000000000000000ff000000ff00ff00ff00ff00fff0f0f0f0f0f0f0f0f0f0c0c0f0f0c0c0f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f550505050505050505050505050505050ffffc0c0ffffc0c0ffffc0c0ffffc0c00e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0effff3333ffff33333333333333333333
  | 1, 10 => 0x5555555555555555fffffffffffffffffffffafafffffafa000000000000000054545454545454545454545454545454333333333333333333333333000000001111333311113333111133331111333300000000000000000f0f0f0f0f0f0f0f33333333333333333f3f3f3f3f3f3f3fffffffffffffffffffffffff00000000
  | 1, 11 => 0xcccccccccccccccccccccccccccc000000000000000000000000ffff0000ffffaaaaaaaaaaaaaaaaafafafafafafafafabababababababababababababababab0f0f3f3f0f0f3f3f0f0f3f3f0f0f3f3fccccccccccccccccffffffffffffffff0000000000000000ccccccccccccccccfffffafafffffafaf0f0f0f0f0f0f0f0
  | 1, 12 => 0xff00ff00ff0fff0fff00ff00ff0fff0fffffffffffffffff0000333300003333f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8ff00ff00ff33ff33ff00ff00ff33ff33aaaaaaaaa8a8a8a8aaaaaaaaa8a8a8a8f5f5f5f5f5f5f5f55555555555555555fcfcfcfcfcfcfcfcf0f0f0f0f0f0f0f0ffffffffffffcccc0000000000000000
  | 1, 13 => 0xffffc0c0ffffc0c0ffff0000ffff0000aaaabbbbaaaabbbbaaaabbbbaaaabbbb55555555555555555555000055550000f0f0f0f0f0f0f0f0f0f0f0f0a0a0a0a0ffffffffffffffff0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0000000000000000ffffffffffffffff333333333333333333333333333333330000000000000000
  | 1, 14 => 0xccccc0c0ccccc0c0ccccc0c0ccccc0c0f0f0f0f0a0a0a0a0f0f0f0f0a0a0a0a0ffffffffaaaaaaaa0000000000000000ffffffffccccccccffffffffccccccccaaaaaaaaaaaaaaaaa0a00000a0a00000f0f0f3f3f0f0f3f3f0f0f3f3f0f0f3f3fffffcfcfffffcfc0000000000000000aaaaaaaaaaaaaaaaa8a8a8a8a8a8a8a8
  | 1, 15 => 0x555555550000000055555555ccccccccc0c0c0c0ccccccccc0c0c0c0000000000f0f0f0f000000000f0f0f0fffffffffeeeeeeeeffffffffeeeeeeee0000aaaa0000aaaa0000aaaa0000aaaa88888888888888880000000000000000f0f0f0f0f0f0f0f0f0f00000f0f00000aaaaaaaaaaaaaaaa8888888888888888
  | 2, 0 => 0xffffffff00000000ffffffffffffffff00000000333333330000000033333333ffffffffffffffffffffaaaaffffaaaaffffffffffffffffeeeeeeeeeeeeeeeeaaaaaaaa88888888aaaaaaaa88888888ffffffffffff0000ffffffffffff0000ffffffff0f0f0f0fffffffff0f0f0f0ff0f0f0f0c0c0c0c0f0f0f0f0c0c0c0c0
  | 2, 1 => 0xf0f0f0f0f0f0f0f0f0f0f0f000000000cccccccccccccccccccc0000cccc0000f0f0f0f0f0f0f0f0c0c0c0c0c0c0c0c0a0a0a0a0a0a0a0a00000000000000000fcfcf0f0fcfcf0f0fcfcf0f0fcfcf0f0eeeeaaaaeeeeaaaaeeeeaaaaeeeeaaaaffffffffccccccccffffffff00000000fffffffff0f0f0f0fffffffff0f0f0f0
  | 2, 2 => 0xffffffffffffaaaaffffffffffffaaaafffffffffffffffffffffffff0f0f0f00000f0f00000f0f00000f0f00000f0f0fefefefefefefefefefefefefefefefe000000000000ffff000000000000ffffeeeeeeeeeeeeeeeeaaaaaaaaaaaaaaaafffffffffffffffffafafafafafafafa000000000000000000000000ffffffff
  | 2, 3 => 0xffffffffffffffffcccc0000cccc0000ffffffffaaaaaaaaffffffff00000000f0f0f0f0f0f00000f0f0f0f0f0f00000eeeeeeeeeeeeeeee0000000000000000fffffcfcfffffcfcfffffcfcfffffcfcf0f0a0a0f0f0a0a0f0f0a0a0f0f0a0a0aaaaaaaaa0a0a0a0aaaaaaaaa0a0a0a0ffffffffffffccccffffffffffffcccc
  | 2, 4 => 0xaaaaaaaaaaaaaaaaaaaaaaaa000000000000cccc0000cccc0000cccc0000ccccffffffff88888888ffffffff88888888fffffffffffffffffcfcfcfcfcfcfcfcfffffffffffffffff0f00000f0f00000ffffffffaaaaaaaaffffffffaaaaaaaafffffffffafafafafffffffffafafafacccc8888cccc8888cccc8888cccc8888
  | 2, 5 => 0xfffffffff0f00000fffffffff0f00000cccccccccccc0000cccccccccccc000080808080808080808080808080808080fffffafafffffafafffffafafffffafaffffffffffffffffffffffffaaaaaaaaffffffffffffffffffffccccffffccccffffffff55555555ffffffff55555555fafaf0f0fafaf0f0fafaf0f0fafaf0f0
  | 2, 6 => 0xffffeeeeffffeeeeffffeeeeffffeeeeaaaaa0a0aaaaa0a0aaaaa0a0aaaaa0a0fffffffffffffffffffff0f0fffff0f0ffffffffffffffff8888888888888888ffffa0a0ffffa0a0ffffa0a0ffffa0a0fcfcfcfcfcfcfcfcccccccccccccccccffffffff33333333ffffffff333333330000ffff0000ffff0000000000000000
  | 2, 7 => 0xffffffffcccccccc0000000000000000ffffffffcccc0000ffffffffcccc0000c0c0c0c0c0c0c0c00000000000000000fffffffffcfcfcfcfffffffffcfcfcfcfcfcfcfcfcfcfcfc0000000000000000cccccccccccccccc8888888888888888fffffffff0f0f0f00000000000000000ffffffffffffffffffffffffffff0000
  | 2, 8 => 0xaaaaaaaaaaaa0000aaaaaaaaaaaa0000fffffffff0f0f0f0ffffffff00000000fffffffffffff0f0fffffffffffff0f0fafaaaaafafaaaaafafaaaaafafaaaaaffffffffc0c0c0c0ffffffffc0c0c0c0eeeeeeeeeeeeeeeeccccccccccccccccffffffffa0a0a0a0ffffffffa0a0a0a0cccccccc88888888cccccccc88888888
  | 2, 9 => 0xffffffffffffffffffffffffccccccccffffffffaaaa0000ffffffffaaaa0000fffff0f0fffff0f0ffff0000ffff0000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x803038180aa040180802005
  | 6, 0, 0 => 0x181c1c060800180803070183e00605810140d0f00181604050741c1c6058280e0e0306d8160405038340060581014190c0018080a010042e0060581014090b00181e0b020281a156058282813030498160405008220060582804010800181e040181c1c06605810140d06001816040502410006
  | 6, 0, 1 => 0x58280e0d138018160a0c85820006058101406150018160a148380c006058101407070a18160a038384e266020281a150b8018160a038940c0060581014021200181604050044600605810140d110018160a06854200060200c0e06000858160405054400060581014020080181e0b0202832166
  | 6, 0, 2 => 0x782c080a0100581604050d42a00605810141904001816040501c6806605810140719801816041881c0c0560581014071900181604188080200605810140d0a8018080a0c8582e0060581014300701981604050385e006058101407030b981604050585a00605810142c0300180803158080c006
  | 6, 0, 3 => 0x1f8100607030018160a038387c0060581014351e00180803038187a00605810140d1e00181604050642c006058101407070ed8160a1d0e40c0560200c0e0e1c0018160a0e8384e0060581014021b80181604050380c366
  | 7, 0, 0 => 0x58280c3d0f84000e040501c98160b801c164b0501c1c4a24b82c080a010542c00705828280e0307c00e0b020281c021e001c16040501c904700382c080a038388c0070581014070711400e0b02028880e03001c16041881c1c3800382c080a0c8382c0070590c14070701800e0b0202884061e849c16040501c1c4100382c080a200382a007
  | 7, 0, 1 => 0x2028ae0e0305c00e0b020c40e061e801c16040501cac550038101407071502e00705828a6070709c00e0b02028040600801c160a158080c1000382c080a03818a4007058280e0e138e000e0b020280e0e1e001ca20b02028840e03382c080a03838a000727810140e0307c00e0b020280e4e03001c1604050380c4d00382c14070a03878007
  | 7, 0, 2 => 0x592c1407070e092e0a0383870100b801c1604051901c0600382cc60a038380c4973101014070701800e0b02028c20e03001c1604051800c5f00382cbc0a071743e00705810145c0701800e0b020280e0e2d801c160a0c8380c1000383c16040501cb406705810140707030b2e0405038701f0b801c16042c01c1c3800382c080a0393010007
  | 7, 0, 3 => 0x58280e0e2500092e0b020281c1536001c163f020c40e0600382c080a039ac0c217058101407040f400e0b020281c6a0f801c1604051a41c0600383c160a070183e107058101407340180ae0b0501c0c271e801cce0b020280e0e03382c080a03838cc00705810140e0307c0ae0b020283a0e03001c1604050380c6500382c080a0383470007
  | 7, 0, 4 => 0x5810140707070b2e0b02028840e031d9c160a0383802100038280e14070182e007059d41407071d000e73058101407071c9c16040504c0c1f00382c080a388380c007058101407380180ae04050187a1f0b801c16042c01c0c3d00382c080a039a00c217058101407071bc00e6e05810146d07019c160405038021f00382c14070701820057
  | 7, 0, 5 => 0x5810140e2507c00e0b0501c1c5d3e801c1604051f00c7b00382c080a039e80c00705810140e030b400e0b020280e0e08801c16040501cf23800382c140709818200070202856020305c00e0b050e81c0608001c16040501c0c7800382c960a038187a4970501c0c3d0805c00e0b020280e131e001c16040501c2c7700383c16041881c1c067
  | 7, 0, 6 => 0x782c080a0383810e0b020280e8603001cbc0a03838ba1700382c080a070190a0070581014074205800e0b020280e0e41801c1604051081c8209382c080a01019020070782c1407070184ee0b0501c1c4a08001c163f0501c720602b82c080a03839007f70581014790481800e040501c1c063f001c08030383804060038101419070182e007
  | 7, 0, 7 => 0x20280e0e0085c00e0b020291e0203001c16040501c1c8e2cb83c14070701820177058fc143a1c81800e0b020281c8d0f801c080a038380c1702b83c080a070183e177058101407460f400e0f05810b00707019c16040501c1c8b45382c080a260642c00705a2414070717400e0b02029100e03001c16044381c1c0600382c080a03a087a007
  | 7, 0, 8 => 0x782c080a0383904e0b020280e801e965c160a038380c9700382c080a2d0183e00705828280e0101800e96052541c060b801c16040501c1c9400382c080a03808100070581014074981800e0b490280e0e2e801d220b020280e700338101407098182e00702028740e0305c00e0b0501c720648001c16040501cd03800383c16040501c1a067
  | 7, 0, 9 => 0x58101407070193ae0b020280e0e4e001c160a210380c1009382c080a038f07a0070581014074d81800e0b020283a0e1c001c1e0b020280e7903382c080a2103878127058280e5a0304000e0005810140200801816040501c0c9a10b82c080a0701932007020280e0e2505c00e0f0581014071c0f5c1604052600c1f00382c080a038342a007
  | 7, 0, 10 => 0x58c40e0e0304000e0b020283a061e801c1604050340c1500382c080a038394200705810620e0307c00e0b02028c8061e801c1e0b02028880e03382c080a039c070217058280e0e1385800e0b02028320e03001c16040501c1a5d00382c080a2983878007058fc14071c8e000e0b020280e7904001c16a00501c0c9f00382c080a038393c007
  | 7, 0, 11 => 0x58280e140981800e0b020280e4c0c001c160405038101f00382c080a038194c00705a9414070701800e0b02029480e03001c160a070184e1f00383c16040501cd00670782c080a0383878e0b02028560611801c16040501c1c0602b82c1407072004e59705a8c080a038380ce0f05810140707141c160405038040100382c14950701944007
  | 7, 0, 12 => 0x581062070300042e041880c0e0e03001c16045601c1c0600382c080a2b8387000705810140e55aa800e0b020280ea903001c160a03838101000382c080a0384c0c0070581014530a8f400e0b02028740e03001d500b538280e0e03382c080a298381800705810b00e0307c00e0b02028560200801c080a210380c1709382c080a0383802007
  | 7, 0, 13 => 0x581166070701800e0b0201c1c0659001c16040501c1cb100382c080a580380c0070581014070712800e0b020280e790b001c16040501c1caf00382c080a038184000705810140d0307c00e0b022b80e0e03001c1e0b020283a0e03382d5a0a038380c0070581014070c85800e0b258281c060f925c140e0307c201700382c080a0383900267
  | 7, 0, 14 => 0x581014381e87c00e0b1f8280e3904001c16040501c1a8000382c080a038397000705810140e4107c00e0b020281c065b801c16040515c0c3d00382c080a0e8382a0070581014072a0f400e0b02028740e03015c16040501c1cb60038106207070182e0070782c7e0a038e40ce0b0501c1a0608001c16040501d6a06003ad0080a038380c007
  | 7, 0, 15 => 0x58280e0e5d84000e040501c1c080b801c1604050ac043800382c080a0381974007278101407070e000e0a038380c270b801c1604050640c1600382c14071c0f4200070581014070723400e0b0501c1c8208001c160405210040600383c16040514c1c1570581014790307c00e0b0501c280e1c001c16040501c1cb900382c080a0383848007
  | 7, 1, 0 => 0x581014070730400e0b0501c28061e801c080a038340c1700392c1407070182e497058280e0e0330000e0b05108280e03049c16040501d7e0600382c08be038380c0070581014090701800e0b020280e400b001c1604050741c5d00382c080a0e8d40c007058101419070e000e042c01c1c060b801c1e0b020280e4c0b382d7a0a0701978007
  | 7, 1, 1 => 0x58101419030f400e0b020280e0e61801c1e0b0501c1c380838001604050342a0060581014680307c00e0b020281c3c0f801c16040514c1c1e00382c080a03b080c007058280e0e40040b2e0b020280e0e1c015c1e0b020281c380fb93c080a038187a0070782c080a2b8380ce0b02028a60d0a801c160405039001f2cb83c16040501c1c547
  | 7, 1, 2 => 0x782c080a030f43ee0b020c4560203001c1604050741c802cb82c080a07019920070581014070332000e0b020298e0e03001c16040501d8c0600382c08c5038380c007020280e790305c00e0b2f0280e5d1e801c16040501c1cc400382c080a0384c7000705810143a070e000e040501c703d0b801c160a0383878100038101407072082e007
  | 7, 1, 3 => 0x58fc14390307c00e0b02028841303049c1604053341c0600382c080a6603996007058283a0e0304000e0b650292a0e03001c16040501c023d00383c1604050ac040670793c080a038380ce0b020283a0e1e001c1e0b0501c0c3d08382c14070709c00597058fc080a0c81800e0f058280e1407019c16040501c0c3d02b82d2c0a4a83870007
  | 7, 1, 4 => 0x581014070334c00e0f05978140707175c1604050380cd209382c080a210380c26705a581495030f400e0b020283a0e40001c1e040501c1c380bb82c080a380183e2170581014070334400e0b020280e0e04001c080a0383900172cbb40080a038380ccf70782c080a0c8380ce0b0202874061e801c1604050381a1500382c0807070199c007
  | 7, 1, 5 => 0x581014070737400e0b0202898160f801c16040501c1cdc00382c080a038340c00705810140e0336c00e0b0514c1c1508001db40b020280ed903382c080a6c0380c0076b82c080a0383900e0b020280e4a1e801c16040501c1c066b38101407340182e0070581014070735400e0b020280e066a001c080a03838781700382c14073801820217
  | 7, 1, 6 => 0x20283a0e0305c00e0b020280e0e03381c1e0b020280e1303382c080a210340c0070782c080a1d0380ce0b020280e5a1c001c16040501c6a0600382c080a03b7c0c007058280e4c0b04000e0f020280e061e85dc160a03838ba003fb82c080a03838100570002c080a0c85800c0f05810140707005c160a038380cde24b82c080a2983844007
  | 7, 1, 7 => 0x58101407072ec00e0b0239c0e0e03001c7e0a038e40c1700382c080a038386e00705810143a0702000e0b020280e0e03399c1604053941c1500382c080a03839180070782d2c0a4a8380ce0b023900e0e03001c16040501c1ce300382c080a03839c40070581014e10101800e0b020281c540f801c16040501c1c8200382c080a2103870127
  | 7, 1, 8 => 0x581014f20701800e0b020280e0e033c5c16040501c1cf000382dde0a038380c007058101407073b800e0b020280e0200801c16040501c1ced00382c080a760380c007020280e700305c42e0b02029ca0203001c1604051081c8200382c080a07019d6ea7058281c380f84000e0b020280e0674ba1c1e0b020280e0e25382c080a038080c057
  | 7, 1, 9 => 0x80a298382a1700382c080a03839e6007
  | 8, 0, 0 => 0x2cbc040501c1c38004000000b020280e0e40165c000b020280e0e2b01801000058280e0e030e0200080002c080a21038040600400016040501df20e030020000b020280e0e033e001000058101407073dc0c0080002c080a298380c1f0040001604050ac0e02030020000b020280ef607018010000581014070701800f580002c080a038380c9000400016040501c0c161e802000f4058101407070e00100005810140e030e03e008
  | 8, 0, 1 => 0x2c080a038390038004000000b020280e6803001c000b020280e0e6c818010000002c080a03838780070002c14070701820fb00400016040501c1c06003ea0000b020280e4c030f401000058101407072ac0c0080002c080a039e41c060040001e0b020280e0e03176000040501c1c060b8004300005828a6070701820008000001e0b020280e0e1c380016040501c1c381e8020000b020280e1907018010000582884070a0380c008
  | 8, 0, 2 => 0x2c080a03839fc0600400016040501c1c060f0020000f058101407070183f0007a02c080a038187a0080002c080a038380cfd0040001ed00581014070701a0000b020280e0e032380100005810145303839000080003c16040501c1c390340001604050380c1f0004a0000b020280e06748f4010000581014e1038380c0080036816040501c1c0600400016040501c1c066f002000fc05810140707018010000581014070701846008
  | 8, 0, 3 => 0x1604050741c06003800163f020280e4c030020010105810140e0307c010000003c16040501c0c3d70002c080a0383870004540001e0b020280e0e0305a0000b02029ca070701801000058101407070e0004980002cbc040501c0c3d00400016040501e000e030020000b1f8101407070e0010004b0101407070182e0080002c080a4a838040600400016040501c1c067f8020000b0501c1c0608000250000581014070701800cf8
  | 8, 0, 4 => 0x2c080a038382a1600400016040501c800e030020000b4b0280e95070180100002028a607070182e0080002c080a039a01c06004000165e0501c1c062e80200000058fc14071c81800e000782c080a039301c0680002c080a03838d606004000080a038380c380b8020000b020280e0e0340c010008102c080a070183e0080002d40040501c0c3d00400016040501c740e030020000b020280e80030f4010003702c080a038380c008
  | 8, 0, 5 => 0x42016040501c1c380040001ef40581014070701a0000b020280e061e8009300005810142b070183e0080002c080a0383870470040020e0b020280e0e03002000000581014073801842e000581014cc03838700080002c080a2101c2606004000163f020280e061e802000a80782c080a038380d0000581014070701a0c0080002e0a040501c1c0600400016040501e080e030020004f05810140707018010008102c14070701820008
  | 8, 0, 6 => 0x101407070182e000940001e0b020280e0e030f60000f058101407368380d00005810150b038380c0080002c080a038380c010040001e0b2f01014070701a0000b050ac0e0e03040010003983c16040501c1c0680002c96040501c1c4a0040001e0b0229c14070701a000000581014530705400e00058101407070e0200080002c080a038380caa00400016040501e140e030020000b020280e0203058010008482c080a038380c008
  | 8, 0, 7 => 0x2c080a038380c7200400016040501e1e0e030020000f058280e0e0304001000058101407074380c0080000016040501c98160038001e0b020280e0e4001a016040501c1c020317401200058101407071742c0080002c080a038380c0002c0001604050380c150f8020000b020280e0e868180100005810140707008700080003c1604050380c1f00400016040501c1c06510020000b020280e0e033480100005810140707018010c8
  | 8, 0, 8 => 0x2c080a0383a24060040001604054440e0e030020000b020280e0e030880100005810140707018940080002c080a038187a1000400016040501c1c06001fe0000b2f010140707054010008402c080a038187a0080002c080a038380d10004000163f0501c1c39030020000b0501c1c800309c0100005810140707018aa0080002c080a300380c1f00400016040501c1c06458020000b0501c1c060a84001000058101407030f53e008
  | 8, 0, 9 => 0x2c14070701821150040001604054500e0e030020000b020288407070e00100005810140e031743e0080002c080a038080c3d00400016040501c900e030020000005810140e1c07c00e000782c080a038380c4980002c96040501c1c38004000000b02028ae0e03001c000b020280e0e0344c01000058101407380380c2180003c163f020280e0e0340001604050380c1f2f802000000581014070715000e000598c080a038380c008
  | 8, 0, 10 => 0x3e100b020280e0e034000160a038380c1f080020000b258101407030f4010006802c140707018200080002d2c04051081c0600400016040501cac061e8020000b020280e4c07058010006802c080a070183e00800010142b038380c1700400016040503872060f8020000b0202884070701825000058101407070e0005980045816040501c1c06004000000b0501c1c3808001c000b1f8101407070200100005810140707018d8008
  | 8, 0, 11 => 0x2c1407070182c1000400016040501c1c067d8020011805810140707018010000581014074a83870008000101407070182a17004000000b0501c280e03001c01170581014070701801000058101442038187a0080003c16040501c1c0608400016040501c1c06408020000f020280e0e0305c0100005810140707019340080002c0831038380406004000163f020280e0203002000000581014061e87c00e0005810140e030583e008
  | 8, 0, 12 => 0x2c080a039c01c38004000171b020280e0e030020000b020280e0e40058010000002c080a0c8380c0070002c080a070183e0075400016bd020281c060f8020000b020280f1a0701801000058101453210380c0080002c080a260380c1f00400016040501c1c068c8020000f058101407070080d0000002c080a158080c0070002c080a038187a002cc000004f020280e0e03001c009105810140707018010000002c1407030f420007
  | 8, 0, 13 => 0x2c080a210380c0009400016040501c1d20030020000f0592c080a038380d00005810140e0307d78008003d0160a038380c1000400016040501c1d1f030020000b020280e95030f4010000002cbc0a03838ba00700010140707018ba170040023c0b020280e0e030020000b020280f1d0701801000000101407070e02e007003d01604050380c1f00400016040501c1c06004720000b020291e070701801000058280e4c0701820008
  | 8, 0, 14 => 0x48816040501c1c3800400016040503900060f802000da0782c080a038380d0000597814070701820008000101407070183e170040001e0b020280e0e6c81a0000f058101442038380d0000002c080a038380c0570048416040501c1c06004000080a0383872060b802000000782c080a070183ee008082c080a038380c0080002c080a070187a1f00400016040501c1c06003a20000b3a8101407070180100005978080a070183e008
  | 8, 0, 15 => 0x1604050e81c06003800160a038380c10930020000b0501c1c800304001000000101407030f42e007000101407070182c170040024a0b020280e0e030020000b020280e70030f401000058101524038380c0080002c080a03c8c1c0600400016040501c1c8b1c002000000581014070700400e0005810142b070080c0080003c16040501c1c062cc00016040501c1c3800086000000782c14070701820e00058280e0e030f420008
  | 8, 1, 0 => 0x2d2c040501c1c3800400016040501c1c15001660006e0782c080a038380d00005810140e010182a0080002e58040501c1c06004000000b4b0292a0e03001c012b058101407070180100005810140e0307c004980002c080a039201c38004000172a020280e0e030020000b1f810140e0307c010009482c080a038380c0080002c080a9401c1c0600400016040501c1c06938020000b2f010140707200010000002c080a0384c0c007
  | 8, 1, 1 => 0x3c16040501ce00e0340020e0f0581014070701a0000b020280e0e97018010000581014070701a5a0080002d94040501c1c0600400016040501c1c060009a0000b020280e061e9540100005810140707018fa0080002c7e040501ce00600400016040501c0c3d0008600122058101407030f4010000002c080a03838940070002c080a038380c08004000163f0501c1c06080020000f0581014074a8380d000020280e4c070182e008
  | 8, 1, 2 => 0x2c080a03cc81c06004002620b020280e0e030020000b020281c060f8400100005a58080a038187a0080002d12040501c1c06004000160a038380c10004c20000b020280e0e09818010000581014070717400598004bc16040501c1c06004002100b020281c060f80200000078101407070182ee00020280e0e030f42e0080002c080a038380ccb00400016040514c0e0e1c0020005e020280e0e0305c01000058101407300380c008
  | 8, 1, 3 => 0x3c16040501c1c0610c0001e0b020280e0e031ca0000b9981014070701801000058101407030e07a0080002c080a07019d61f0040001f220581014070701a0000b020280e0e1c00025000058101407072080c0080002c080a070080c1f0040001604051f00e0e030020000b258280e0e030009300005810142b038380200800420160a038380c10004000080a0383900060b8020000b020280e0e0317c010000581014070701a2a008
  | 8, 1, 4 => 0x2e6a040501c1c060040001604051081c060f8020000f05a58080a038380d00005810140e558183e0080002c9604050380c1f0040001675020280e0e1c002000000581014420701824e0005810140707018ee0080000016040501cb40600380016040501c1c063d8020000b02028a607030f40100005a48080a038380c008000101407070182e0024c00016040501c1c069a0020003f020280e0e0305c01000058280e0e0101820008
  | 8, 1, 5 => 0x101407070182017004000160a038380c10001660000b020280e0e03001d500005810141d038380c0080002d7a040501c1c0600400016040501c1c80031660000b020280e0e034d801000058101407420380c0080002c080a038080c0010c000160a2101c1c06080020000b020281c060f800b30000002c140e0307c200070002c080a2101c1c3c00400016040501c0c3d0004a00102058101407070e0010000592c14070701820008
  | 8, 1, 6 => 0x2c080a038380c009cc000080a0383804060b8020000b020280e0e2d0180100005810140707018780080014416040501c1c060040001e0b02028a6070701a0000b020280e061e801d10009c02c080a038380c0080000016041881c1c06003800160405130320e030020000b9b8101407070180100005810142b0383870008004a416040501c1c3800400016040501c1c0674802000a805810140707018010000782c080a038380c388
  | 8, 1, 7 => 0x16040501c1c0800380016040501c1c06004ee0000b5001014070701801000058101453038382a0080003c16040501c1c0609400016040501c1c069300200000058280e0e0309c00e0005810141d07018005980002c080a038382a380040001e0b020280e0e1c0020000b020280e6d07018010000581014070701a740080040816040501c0c3d0040001604052541c060f8020000b020280e0e40000b30003982c080a038380c008
  | 8, 1, 8 => 0x2c080a038380c00454000000b258280e0e03125c00000501c1c060805c00e00058280e700701820008000101442038380c170040027c0b020280e0e030020000b020281c060faa801000058101453038340c00800000080a070183e17003800000b021600e0e03001c000b020280e0e030027b000058101470070183e0080012c080a038380c17004002780b020280e0e030020000b020280e0e1c32c0100005810142b038187a008
  | 8, 1, 9 => 0x34016040501c1c3800400016040515c0e0e030020000b020281c060f80043000058101407070e4700080002c080a0383a8006004002440b020281c060f8020000b020280e0e03000ed00007c0816040501c1c0680002c080a2981c1c5d00400016040501c1c06004fe0000b020280e060a8f4010000002c080a038340c0070002c080a038380c0c004000080a038380c17001660000b020280e0e2e8e0010000782c080a038187a008
  | 8, 1, 10 => 0x16040501c703d0038001604053300e0e030020000b020280e0e0b0e001000a182c080a038380c0080002c080a03d081c06004000080a03a541c060b8020000f05810142b038380d0000002c080a03839040070002c080a038380c00984000160a038380c100008600131058101407030f4010009102c140707018200080035c16040501c1c0600400016040514c1c060a8020000b020280e0e1c07c01000a082c080a038380c008
  | 8, 1, 11 => 0x2d2c04050380c1f004001a00b020280e5a030020000b020280e0e0351c0100005810140707208001280051816040501c1c0600400016040501c1c060c002000000581014073c81800e00058101407260182c0080002c080a3e01c0c3d0040028a0b020280e0e030020000b020280e062e8f401000058101407070e0e80080002c7e040501c1c0602c00016040501c1c06238020000b0202a880707018010000581014073801800218
  | 8, 1, 12 => 0x2c080a038187a7b004002940b020280e0e03002001490581014070701801000058fc080a1d0380c0080002c080a038187a1f004000080a039c01c060b8020000b4b0280e0e030400100005d20080a038380c0080003c16040501c1c060ac00204d0020280e0e030020000b020280e4c070e001000058101407070340c0080034016040501c0c3d00400016040501c72061e8020000b020280e0e03070010000581014070701892218
  | 8, 1, 13 => 0xb020280e0e033ac01000058101407071500c008
  | 9, 0, 0 => 0x5810142b038380c0088102c080a038380c0080581014070701800128058101453038380c008058101407070187000805a58080a038380c00805810140707018002189102c080a038380c008000101407070182e007058101407380380c0080581014074a8380c00805810140707018005980002c14070701820007058101442038380c0080002c080a070183e0070592c080a038380c008
  | 9, 0, 1 => 0x58fc080a038380c008058101407072000c0080003c16040501c1c067058101407070187a00805978080a038380c0087a02c080a038380c008058101407260380c0080002c080a038187a007058101407070182c008058101407070183e0086802c080a038380c008058101407070e40c00805810140707018ba0080002c080a0383870007058101407070182a0080782c080a038380c008
  | 9, 0, 2 => 0x58101407070080c00805810140707018200088402c080a038380c0080581014070701800498
  | 10, 0, 0 => 0x2c080a038380c007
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
  | 0, 0 => 0xfc01f803c0f001f01f801f03fc1fb80e701cc1838e73901ce036e6d7303c007803800000000000000000000000000003fff8007ffffff000000000000000000000000000000000000000000000000007000700f807ce001c003000e01ce007000c39b1cffffffffffc000000000000000000
  | 0, 1 => 0xffffffffffffffffffc0f001e00e03f003e71f0738f8e7d00000000000e000e1c701cc3e31f7fffffffffc0007000000000e6072fffe000000ffffffe0000000000000007fff0000000007fff800fff8000000000000000001c001c03e01f0000000000038e03801ce036e0c71
  | 0, 2 => 0x1ffffff0000001fffffffffffc000000000038003801c0030e0c71e001c003000001c000000003981c80000000003c000007e007c00000003c00780380000001c001c03e01f3f007e00f00000000000000000000e001c003000001c000000003981cbfffffffffc0007ff8000000fffff
  | 0, 3 => 0x3fe07fc3f0ffe0fe07fe0fc03e047ff8fff3fffff8fffffffff19f8dfc39f873c6f001f01f801f03fc1fbfffffffffc38e00001ce0360000000000000000001ffe0000003fffff8f1f1e3ce4071f068031809e62f2e001c003000001c01c001c03f81fbffffffffffc7ffc7fe3ffcf1f38e
  | 0, 4 => 0xe3800007380d800003f0e7e1cf18000000000000000000fc3ff87fc70fc1f07c7c1ce01c608000000000038003801c0030e0c71ffffffffffffffffe3ffe3fc1fe0ff007e00f000007000000000e607203c00780380000000000000000003ffffffffffc7ffc78e3f8cf07382
  | 0, 5 => 0x1c383870c6fe383e5ff39fd8674340f001e00e3c0ffc18e0f8c7071821ffe3ffcfffffe3fe3ffe3fc07e0400f801f01c00f801f00ff07f81fcffc1ff83f8ffc1ff9ffc1fe3ff9ffff07fe0fe3ff07fe0ff00f807e0303fe07fc3ff0000fff801f0003e0780e701cc1bc718c6fe31fc91928c
  | 0, 6 => 0x1ffe3ffcfff1fe31ff8fff3c64e33f007e00f003ff83f81ff83f00f8100000000000000001c001c03e01f3f0ffe1ff1c3f003e71f0738f8e7d1c06380cc1fe063e23f063c7873c78fe71fccf807e707703e70e1e30e0001fffc000000001ffffc03ffff00ff81ff0ffc007c07e007c0ff07e
  | 0, 7 => 0x3c0078038fffe0f9fffffffe39f47f18fe33e438e0c681ce0361928cfc3ff87fc7f03ff06383e31c1c60b80e701cc180007000000000e60721fc63f8cf90e39ce407380db9b5cc0000000003c000007e007c0f807c00000000000fc0001c7c1ce0000007f18fe33e7c718c6fe31fc91928c
  | 0, 8 => 0x3c007803801c0019c0c1c2060833f0e7e1cf1838e73901ce036e6d73e039c073060e380e007380db831c40000000003c007c07e007c0ff07e0000000000fffe31bffffffc64a33ffffffffffc007c07e007c0ff07ee0380000000e39ce407380db831c780e701cc1838e73971ce736fed7f
  | 0, 9 => 0xfffe000000ffffffe0000000000000f001e00e03f003e7fffffffffffe3ffc7ff3f0ffe0fe07fe0fc03e078fe71fccf83fe73f71fe73efef7ffffffffffffffe001ffffffc0000380e701cc1838e00001ce03600000000000000000000000000000000007f18fe33e7ff18fefff1ff9f9efd
  | 0, 10 => 0xfc01f803c0f001f01f801f03fc1fbf0ffe1ff1ff8fff98fcf8f7e7df3e039c073060039c0400380181840b80e701cc1838e73901ce036e6d73fc39f873c6fe39fe5ff39fdbff5fff0ffe1ff1fc0ffc1ffffffffffff03fe07fc3fffffffffffffffffffc000000000038e73901ce036e6d73
  | 0, 11 => 0x3c00780380fc00f807c00e00380780e701cc1bffff397ffffffe6d7300000000000e3800007380d800003f007e00f03c007c07e007c00000000380070060e39ce407380db9b5cc0f001e00e03f003e000000000000e039c0730600000000000000000000007fff0000000007fff800fff80
  | 0, 12 => 0xfc3ff87fc7ffffffffffffffffffc7f18fe33e7c718c6fe31fc91928c03fe07fc3f0ffe0fe07fe0fc03e07f0ffe1ff1fc007c07e007c0ff07e03c0078038fffe001ffffffc00003fff8000003ffffff800000000000fc01f803c0f001f01f801f03fc1f80ff81ff0fc3ff83ff1fff3ff8ffd
  | 0, 13 => 0x3c0078038f1c6019f8c7f2460833f007e00f03ffffffffffffffffff0000000000f001f01f801f03fc1f80f181e30e4071806803180900280ffffffffff0000001c001c03e01f380e701cc183fff3901ff83fe6d73fc00000000f001f01f801f03e01f00f001e00e03f003e71f0738f8e7d
  | 0, 14 => 0x1c06380cc1f006302380630404203f007e00f000000000000000000001fc63f8cf9fffe31bffffffc64a300000000003c718007e31fc900000e039c07306ffffffffffffffffffc000000000038e73901ce036e6d73fc01c00300f001f01c001c03f81fbfffffffffc3f003e71f0738f8e7d
  | 0, 15 => 0xe039c0730600000000000000000000007fffffc0000007fffffffffff1fc63f8cf9000031a000000064a33f0ffe1ff1fc0ffc1fe0ffc7ff1fefc01f803c0f001f0038003001c0080f001e00e03f003e7000700f807c03c00780380ff80f9c7f9cfbe39f7f0ffe1ff1fc007c00e000c007002
  | 1, 0 => 0x1ffffff0000001fffe003ffffc0f001e00e038003871c0730f8c7d03c00780380ffe0f807fe0fc038078f071e0ce03f073e71f0738fee7f1fc63f8cf9f1c631bf8c7f2464a33f0e7e1cf1838e73901ce036e6d73003e007c07003e006003e01c00603fffffffffc38e73901ce036e6d73
  | 1, 1 => 0x3c0078038ffc00f9ffc1fe3e39f40000000003c718c6fe31fc91928c00380070060e380e407380d803407f0ffe1ff1c38e73901ce036e6d73fffffffffff1c631bf8c7f2464a307f18fe33e4000000000000000000e039c07306fffe001ffffffc00003f01fe03f07c01fc0fe01fc1ff0fe
  | 1, 2 => 0xffffffffff0001ce400000039b5cff007e00f03ffffc07ffffffff07e0000000000f000001f801f0000003ffffffffffc71fc7fe31fc91f38e03c00780380fc00f807000c3831c40000000003fff8387ffffffe0c71fc3ff87fc7ffffffffffffffffffff0ffe1ff1c0007c1800000007182
  | 1, 3 => 0xf03e000383e31c0000380e701cc1838e70001ce036e6072e3f9c7f33e00000000000000000007f18fe33e7fff8fffffffff19f8d03c6078c390fc60fbc7c7ce7e3bf40000000003c0ffc18e0f8c70718203c6078c390ffe0fe07fe0fc03e040f001e00e03ff83e71fff3ff8e7d
  | 1, 4 => 0xfffe001ffffffc00003f0ffe1ff1fc0ffc18e0f8c7071820000000000fffe001ffffffc000007000e00303c007c07e007c0ff07e0000000000fffe0f9fffffffe39f40ff81ff0fc00003f800000000f81e039c073060e39ffe07380dbffffff0ffe1ff1fffffc1fffffff07182
  | 1, 5 => 0xe039c073060e39ce407380d8000000007fff0000000007fff800ffff00000000000fffe0ffffffffc03e040007fff3e40000007ffffc9fff8ce3ffc7ff3f0fffcfe07fe0ff9bfcc00e001c01838e03901ce03600d0100000000000fc00e1c7c1ce3e31f40000000003ffffffffffffffffff
  | 1, 6 => 0x3fe07fc3f0ffe0fe07fe0fc03e040f181e30e7c718c6fe31fc91928cfc3ff87fc7fe3ff063f3e3dc1c60bfff8000003ffffff8000000000000001fffc000000001fffe003ffe03fff8000fffffffff80000ff000031fc63f8cf9f1c7ffff8c7f27fffff8007000c03c007007e007c0fe07e
  | 1, 7 => 0x3c00000000fc00f9c701cc3e31f40007fff0000000007fff800fff8003fe07fc3ffffe0ffffffffc03e0400000000003ff80001ff83f00000fc39f873c60e39fe407380dbff5fff0e7e1cf1bc0e7c10e0e0c60710200000000000e3800007380d8000038007000c0038e73801ce036e6c73
  | 1, 8 => 0xfc01f803c00001c01c001c03f81f80f001e00e03f000071f0738f807c0001fffc000000001ffffffffffff80e701cc1838e7390000000e6072e039c073060e39ce407380db9b5cc0f001e00e03ff83ff1fff3ff8ffd1fc63f8cf9f000301f801f0064033fffffffffc0007c00000000ff07e
  | 1, 9 => 0xfffe0000000000000000000000003fff8000fffffffff80007ff0007ffc01f803c0f000001f801f03e01f3ff1ffe3fe7c71fc6fe31fc9ff2fe1c003800c0f000301f801f00640300000000003fff8007fffffff807c03f807f03e0ff80fc07f80f803c07f0ffe1ff1fc0ffc18e0f8c707182
  | 1, 10 => 0x1fc63f8cf9ffffffffffffffffffff0e7e1cf180000000000000000001fc03f80f8f1c0319f8c1f2064833f0ffe1ff1fc0ffc1800000000000fc3ff87fc7f007f0638063041c60800000000003ff83f81ff83f00f81fc3ff87fc7ffffffe3ffe3fc1fe0fffffffffffffffff800000000000
  | 1, 11 => 0x3c00780380fc00f9c7c1ce00000000000000000007ff8000000fffffe039c073060fffcfe07fe0ff9bfcf80ff01fc1c38ff3981cf837e6df3ffffffffff0fffffe07fe0fc1fe0c0f001e00e3ffffffffffffffffff00000000000fc00f9c7c1ce3e39f7f0e7e1cf1bc007c07e007c0ff07e
  | 1, 12 => 0x1fffc3f0000001fffe0ffffe07fffffffffc0007c1800000007182fc01f803c0fe01fe1ff01fc3ff1fc0007ffff1c0000007fff8c7fff82e039c003000e39ce407000c39b1cfff1ffe3fe7c718c6fe31fc91928cffc1ff83f8f001f01f801f03fc1fbfff81e00e0000000000000000000
  | 1, 13 => 0xfffe001ffffffc00003f0ffe1ff1c38e7f981ce036e7df31fc63f8cf9f1c6001f8c7f2400003f007e00f03c007c00000000e6072ffffffffff0ffe0fe07fe0fc03e040ff81ff0fc000000000000000000fffffffffff03ff06383e31c1c60bf0ffe1ff1c000000000000000000
  | 1, 14 => 0xfc0001c7c1ce3e01f3f007000c03c007c00000000e6072ffffc073060000000000000000003fff81e00e3fffffff1f0738f8e7de039c073060000000000000000003f0ffe1ff1fc007c1fe007c0ff1feffc1ff83f8000000000000000000380e701cc1838073801c0030e6c73
  | 1, 15 => 0x3f8cf90000001f8c7f2464a300f000000003f003e7000700f807c000007fc3f000000007fe0fc03e07ffff1fccfbfffffff1fe73efef7fe039c073060001ce400000039b5cc0000000000000000000000000000fc01f803c0f000001f801f000000380e701cc1838003801c0030e0c71
  | 2, 0 => 0xfffe000000ffffffffffffffffffc0007e1ff1c0000000e0f8c707182ffffffffffffffce5fffffff9b5cffffffffffc3fe73f71fe73efef7fe0380000000e39ce407000c3831c7fff8000003fffffffffffff00000fffe07fc3fffffffe07fe0fc03e07f000000003c007c07000700f807c
  | 2, 1 => 0xfc01f803c0f001f000000000000000f001e00e03f000071f073800000fc01f803c00000001c001c03e01f38007000c00000000000000000000fc01f803c0ffc1f01ffc1fe3fc1fb80e701cc183fe73971fe73ee6d73fffe078038ffffffe000000000003ffffe00f03fffffffe007c0ff07e
  | 2, 2 => 0xffffc07306ffffffffffffff9b5cffffffffffffffffffe007c0ff07efc01f803c00001f000000003fc1fbffe7ffcffbffe7ff7ffe7fefff7f0001ffffff00000000000003fffff8fe71fccf838e73901ce036e6d73fffffffffffe39fe5ff39fdbff5fc00000000000000007fffffffffff
  | 2, 3 => 0xffffffffff0fc0001c7c1ce000003ffff01cc1bffffff800000000000fc00000000f001f01f801f00000038fe71fccf8000000000000000000ffc1ff83f8ffffff9fffffffff9ff8007000c03c007007e007c0e6072e039c003000e39ce40000003981cbfff81e00e3ffffffffffffff8e7d
  | 2, 4 => 0xe039c073060e39ce40000000000000f001e00e000003e0000000f8e7dfffe000000ffffffe07000c3831c7ffffffffffff07fe7ff07f8ffe7ffffffffffff000001f801f0000003ffff01cc1bffffff81ce036e6d73fffff873c6fffffffff39fdbff5fc00000000003f003871f0738e0c71
  | 2, 5 => 0xfffe000000ffffffff801f00000000f000000003f003e71f073800000000000000000000000000003801c3f0e7e1cf1bfffff97ffffffffd7fffffffffffffffffe07380db9b5cffffffffffffff83e7fffffff8e7dfffe3f8cf9ffffffff8c7f2464a33f007e00f03f8e7c07fce7f6ff07e
  | 2, 6 => 0xe3f9c7f33effffcfdffffffffbdff8007000c0038e70001ce036e6072fffffffffffffff01ffffffffc1fbfffffffffc38003801c0030e0c71e001c00300ffffc01fffffff981cbff07fe0fe03f003e71f0738f8e7dfffff87fc7ffffffe383e31c1c60bfffffffffc000000000000000000
  | 2, 7 => 0xfffe0780380000000000000000003fff8000003fffffff1f07380000000000000000000000000000000003fffffe0fe3fffffffff07f8ffe7fffc1ff83f800000000000000000000f001e00e038003801c0030e0c71fffff803c00000000000000000003fffffffffffffffffffffff00000
  | 2, 8 => 0xe0380000000e39ce407380d800003ffffe00f03ffffff800000000000fffff803c0fffffffffffffffc1fb80e701cc1bf8e7397fce7f6e6d73fffe000000fffffffc001c03e01f38fe71fccf83f003e71f0738f8e7dffffc00300ffffffe0000003981c80f000000003f003e01c0030e0c71
  | 2, 9 => 0x3fffffffffffffffff1f0738f8e7dfffe000000ffffffe07380d800003f007e00f03fff8007ffffff00000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfc81f903d0f249f29f909f4bfc1fb81e703cc3878e73913ce176e6d73b7ecdfb7ff892408124a52b6421264892489a97fffc007ffffff220126d9324480066d2f7e925280135e90920124054089014a7040710f807ce049c0930a1e09ce04f085cb9b1cffffffffffe24902049294ad90849
  | 0, 1 => 0x76dbf7edb5ad49bded89f213e45e8bf017e71f0738f8e7d24c849915a2e405e9c701cc3e31f7fffffffffe6cb7285b6b5fff687bffff244800ffffffe925280135e91244ffff001124a95ffff800fff80a480c903503249529c909d4be81fa81a302cc3878e53813ce176e2c73
  | 0, 2 => 0xdbb7ff00000016dad7feca16c812102442838013811c0130e0c71e001c003001209c20490854b981ca4892489a97edb4007f6b7ff2201227c84f917a2b405a9c581ce3e21f7f207e40f42000000480048090048e049c0930a1a09ca04d085cb9a1cdb76db765680003ff8000000ddfed
  | 0, 3 => 0x37e06fc2f0db60d606f60b403e047ff8fff3ffb7d8f7edbdead19f8dfcf9f9f3defa69fa9fd29fdbfe1fffffffffffe7cf4205bef5ffb285b92249226a58924f7f24a52b535e938c1f183c844e3f0c927395be62f2e481c903503249d29c909d4bf81fb7edefdbbd7c7fec7ee3fecf1f38e
  | 0, 4 => 0x92249226a59f3d0016fbd7fc8804bf3e7e7cf7a20802049084a4908494a132248202fc0a07c7c1ce0946428123024c2878253813c2172e2c73db7fb6feafddbfad63efe3bc1fe0ff207e40f424827085a425d2f607a27c84f917a090008104810a2421276cded9ba9746fe858e3f8cf07382
  | 0, 5 => 0x1cf839f0deec703cdb631a90674349f213e45e9646ea1c726c6a979cb1b7e36fcafcdb62d636f62b407e0492d925b55489d94bf04df15f81fcffc9ff93faffc9ff9ffc9febff9ff6d26da4aab7626b40fb20ea07e03915a94da8af2490d7f909f488be4f81e703cc39a388e6a518a2489ac5
  | 0, 6 => 0x1fb63f6cf5e1f631fb0f7a3464e33f207e40f42124815c894c80907c824c849915a2a405a9c501cc3e21f760dec1ba169b915e38d939568634384e709d8bce066e277066c7873c71ec63d89d0c7e647623e64e1e30e6d93fffd5066d2f7fffffc43ffff00df81bf0bdedb7ea376b37f6f837
  | 0, 7 => 0xb7ecdfb7ffffff5f9fffffffeb9fe368ab4a95078e4c693ce1763b29ed837b06e85d03fa06383e31c1c60b81e703cc3868a728134a176e68731f863f0cf1971dc656b9d76dd94ead203640f43c9254a7e427d2fa07e02000200202fc0001c7c1ce0800407e18fc33c78718c6ec31e891928c
  | 0, 8 => 0x7800f007021c011980c182060833fbf7efdffe7cf7395bef5fff6d7be079c0f30e1e394e04f385db8b1cc9201240541c927ca7642752ff07e92249226a5ffff31bffffffcaca5bffffffffffedb7ea7f6b7ffff87fe079c0f30e1e39ce44f385db9b5cf93e727cd78f9e77b73ce776fed7f
  | 0, 9 => 0xffffb66ea5fffffffb6f7ab535e909f213e45e8bf017e73f277afae7fe37fc6ff2f0db60d606f60b603f079fe73fcdf8ffe77f73fe77efef7fffffffffffffff081ffffffeca16f81e703cc3878e42013ce176a285392249226a5892400124a52b400000ff39fe77efbf19fefdf1fb9f9efd
  | 0, 10 => 0xfea5fb27f5fb6df29fdadffffc1fbe1ffc3fe3f78ffb99fcf9f7e7df3c031806204103980408381181840bc9f74bdebe7cf7395bef5ffe6d73fcf9f9f3defe79fedff39fdbff5ff60dec1ba1740fe819e4f9d727192037e06fc2f7fffffedffedfdbfedc812102442878673913c6172e6d73
  | 0, 11 => 0x34806902a0d800d006c00a003807c9f74bdebfffff397ffffffe6d7380208022041e390004f385d88804bf207e40f43c927ca7e427d2ff07e007800f00e1e39ce44f385d99b4cc9f213e45e8bf017e61b0628d8e6de079c0f30e08200800420092021076cdffffa9736da95ffffcadfff80
  | 0, 12 => 0x481320480076dbf7edb5ad49bdeda7e9afcbbd7a798c6ed39ead1928c937e96feaf8db60d726f72b403e07f2dfe5bf57c9b7ca7e4b7d7ff07eb7ecdfb7ffffff081ffffffeca16ffffdb52543ffffffe494e00dd7ecfcc9f993dafa49fa9fd09fcbfe1fc9ff93ff5fcbfd97ff1fdf3df8ffd
  | 0, 13 => 0x17841f04f1e1c6119b0c7a2460833f207e40f43db6fdffed6fd2ff7fe00000000007249f28d908d49bc0d80c18183084061804803180900280ffffffffffab645a9e5a5ef7e21f789f70bdcbc7eff3913ff97fe6d73fc81f903d0f249f29f909f4bfc1fadfb37edffebf917e79f97bdf8e7d
  | 0, 14 => 0x1806300c81c006202300620404203fa97ec9fd624900049294ad900489fa6bf2ef5ffff31bffffffceca7848104812878718006c31e8900000e079c0f30e7efbffedf7addbbffdc000000000058671912c615266532fc81e90350f249f29d909d4bfc1fbfffffffffebf917e79f97bdf8e7d
  | 0, 15 => 0xf27dd2f7af892408124a52b60210400012645680000001242152b285b0d822d0850000031a000000064a33f2dfe5bf57c9ffcbfe4ffd7ff1fed801b00280d009a0038083081c0089f213e45e8bf017e71f0738f8e7da7e8cfb37e3ff95f9cff9dfbeb9ff60dec1ba1740b6800e0b0c707002
  | 1, 0 => 0x4913fffd5a4492a57fffe003fff249f213e45e8bd017a71e0738f8c7d036c06b42f0db60d006f60b4038079f273e4de8ff277e73f277afee7f0d822d085060c231a904280064a33f3e7e7cf7a78e7395bce5f6f6d7b0036006c050036006003601400603fffffffffe7cf7395bef5fff6d7b
  | 1, 1 => 0xb7c8df93faffc95f9ffc9febeb9fc00000000018308c6a410a0009284807880f20e1e390c44f385d88b44fe1ffc3fe3e78f7391bcf1f7e6d73ffffffffffe9e639bb4e7ab666b347e18fc33c6041000482148910008f27dd2f7afffff081ffffffe8a14ff21fe43f47c93fcafe43fd3ff0fe
  | 1, 2 => 0x6ddb6dd95a0000ce40000003535a7fa97ec9fd7ffffca7ffffffff07e9000900280f249001f909f48880497e5cfd33c7871ac7ec31e891d38c27c84f917a2fc05f9c7c1ce3e39f6c9b34adebffffd387ffffffe2c73d837b06e85f6fff7efb7ef5dbded9204c812000000281800000005180
  | 1, 3 => 0x9024902685d03f000383e31c0800b81e703cc3878e72813ce176e6873f7fddff7ff892408124a52b6421247e18fc33c79758d7ecb5e891978c27ce4f9d7b2fc65fbc7c7ce7e3bf40000000001406e818606842071820306060c21059605602d602401e009fb13ed5fcbfd97e71fdf3df8e7d
  | 1, 4 => 0x76db000db5ad4888049204c812001406e81860684207182b26cd2b7afffff081ffffffe8a14c7200e40343c927ca7e427d27f03e000000000076db578db5ad49a98d80568136028000035800000000f81e079c0f30e1e39ffe4f385dbbffdf68dec9ba97fffe81fffffff27192
  | 1, 5 => 0xe079c0f30e1e39ce44f385db9b5cda44ffff4011a4b9dffff910ffff092249226a5ffff057ffffffc89e49244ffff3c5124a95ffffc89fff88e37fc6ff2f1fbfcf64ffe5ff9bfcc01e003c03830c031018c02400d0126c84b917a2fc05e9c7c1ce3e31f64892489a97ffffdffffffff6f7b6
  | 1, 6 => 0x15a04d80a04920d6025200003e040c181830858718c6a431a0909284d837b06e85de3fa067f3e7dc9c64bfffd93642bffffffa594a20cdfe56d93fffd504492a57ffff003fff2249b0000abe64b42000000ef000031f863f0cf1e1c6f7fb0c7a2575eb3d207640f43c9274a7e427d2fe07e
  | 1, 7 => 0x27c84d915a2fc05f9c741cc3e39f5a56ffff429324ab5ffff820fffc1937e96feafffff0d7ffffffc8be4c089008909436d80001bd82d00000ecf9e9f35e1e39fec4f385dbff5ff60c6c18a1340e6810e0e0c607102a068c0b30e1e390804f385da8a14f81a702cc3878e73813ce176e6c73
  | 1, 8 => 0xfc81f903d0b249d29e909f4bf81f89f213e45e8bf016a71f0738f887d4913fffc004492a57fffe54bffe4b81e703cc3878e73913ce176e6d73e4f9c9f35e1e39ce54f395dbdb5ec9f213e45e8bf497ff1f4f38f8ffd1f863f0cf1e144309b085a2464031b76db765680003ea0000000dd86d
  | 1, 9 => 0xffffb66ea5892408124a52b4000009320000568c9256a00003520007ffc81f903d0f249529f909f4be81fbfe1ffc3fc7cf3fcefe73fdbff2fe1c803900d0e040309b001a0064032da936c9fd7fffd4a7fffffffa07e037806f02e0db00d406f00b003c0768dec9ba9764fe81cf2fcef07182
  | 1, 10 => 0x1f863f0cf1f7dff7ffbdff6dfdefbfbf7efdffe24902049294ad908491f803f00f0e1c0319b0c1a206483360dec1ba1740fe818c0d885051805817304c81c006a063006204146000000000000124815809480000780d837b06e85d4bfa563a7e31c1de0bffffffffffffffffedbdeadddfed
  | 1, 11 => 0x27c84f917a2fc05f9c7c1ce3e39f400000000000003df80000004d7a4e079c0f30e1ebbcf64f7a5db9bfcf81ff03fc3c78ff3993cf977e6df34b7f26fc2f0db6ad606f60b417e049f213e45e9ff6ffff7f6f7afffff000000000026c0578c340c41a18d3fbf7efdfffedb7ea7f6b7ffff87f
  | 1, 12 => 0x4913fffc2f4492a57fffe0b7ffe07fffffffffe2492a1c9294ad959c9fcc9f993dafe49fe9ff09fcbff1fd244ffffa15124a95ffff8c7fff82e079c0d30a1e39ce44f185cb9b5cffe1ffc3fc78718c6ec31e89992ccffc9ff93fafb49fa9fd89febfe1fffffffffffe24902049294ad90849
  | 1, 13 => 0xb6a4db27f5ffff001ffffffec816ba1ef83ec3878e7b993ce176e7df31f863f0cf1e1c6001b0c7a2440023f207e40f43c927ca7e427d2ff07effffffffff8db60d726f72b643f240df81bf0bc249020012902d00801ffffffffffd93fa873cbf3be5e72f60dec1ba16009000080908500000
  | 1, 14 => 0x26804b01702fc0529c7c1ce3e01f3f207800c03c927ca3642352ef076ffffe4fb0e8924080042009202107fffdbf65ebfffffff5f4f38fdffde079c0f30e1a290804d285da8a14ff24fe52f43c927cbfe427d2ff1feffedffb7ff892408124a52b64212781e703cc3878a73813ca176e6c73
  | 1, 15 => 0x1b04f100000012085224400209f21340540bf017e70d0710f867c000002b42f000000004a40b402007ffffbfedfbfffffff7fef7efffff605940d10a0000ce40000003135848121024428200020010002080841fc81f903d0f249001f909f4ac816b81e703cc3838813811c8134e0c71
  | 2, 0 => 0xffff244800ffffffedb5ad49bded80002409a140000000a0b0c702002ffffffffffffffce5fffffffdb5effffffffffefff77f7bff7fffef7fe07940d10a1e39ce447104c3935c7fffed9ba97fffffffffffff6f7b6ffff26fc2fffffffe96f68b537e97f205a40543c927ca7440710fd07c
  | 2, 1 => 0xfc81f903d0f249f29b001a03741b09f213e45e8bf002071f0738b0859fc81f903d0a240529e101e43e01f38007000c00000000000000080040fe81fb03f0ffc9f29ffc9febfc1fb89e70bccb8ffe73973fe77ee6d73ffff6fd97afffffff96d38a377fb7fffff52f43fffffffed6fd2ff7fe
  | 2, 2 => 0xfffff6ffafffffffffffffffbffdfffffffffffffffffffffffffffff6c816901500000f280000003741b3ffe7ffcffbffe7ff7ffe7fefff7f000049915a00000000000002421279fe73fcdf87ce73953ee57ef6d7bffffffffffff7dfedffbdfffff5fc0000000000000000124215222012
  | 2, 3 => 0xffffffffffafe4081e7e5ef6c2167ffff93ec3bffffffa59ca24cdfe5fc81b00280f249f29f909f49bc0db9fe73fcdf8248020412842c90849ffedffb7ffffffff9fffffffff9ffc007400e03c927087e427d2e6072e079c043001e39ce44b1854b995cbffffffffffffffffffffffffffff
  | 2, 4 => 0xe079c0f30e1e39ce4063009313584972136456800017e0000000d8e6dffff64d90affffffed752cc3b7fd7ffffffffffffb7fe7ffb7ffffe7ffffffffffffb6d081fdadffeca16fffff93ec3bffffffb7deb76efff7fffffdfbdefffffffff7bfdbffffc89210a44a8bf013871f0738e0c71
  | 2, 5 => 0xffffb44a80ffffffffb5bf49bded89f20180080bf017e71f073868634200040010002004204100443801c3fbf7efdffffffffb7ffffffffd7fffffffffffffffffffffffffffffffffffffffffffd7e7fffffffae7fffff3f4cf1fffffffb2d7a2575eb3f287e48f53f9e7ca7fce7f6ff07e
  | 2, 6 => 0xf7fddff7ffffffdfdffffffffbdff8087008c1078e70813ce176e6072fffffffffffffffa9ffffffffe1fffffffffffe3c913859e95bdf0c79f225d227a5ffffc21fffffff981cbff27fe4feabf017e79f07b8f8e7dffffb46e85ffffffeba7eb1d3de99b76db76568000020000000090849
  | 2, 7 => 0xffff6fd97a892408104810a242127fffc992083fffffff5f4f386d7b424804901500000001000100240123ffffff6febfffffffff6ffafffffffc9ff93fa890008124812a2421249f213e45e83c013851e0538f0c79fffffd4bd08924081200120240123ffffffffffffffffffffffffffff
  | 2, 8 => 0xe0798062041e39ce44f385d9994cbfffff52f43ffffffec94e80dd7ecffffff6ff5fffffffffffffffdffbc1e743ce3bf9e7397fce7f6e6d73ffff6d4950fffffffd353c43f5ff39fe73fcdf8bf817e71f873cf8e7dffffe44b00ffffffedb5ad4bbdfd89f21124428bf017e31d0330e8e75
  | 2, 9 => 0x3fffffffffffffffffdfdfbdfdffdffffa46a04ffffffedf7add9bdedbfa97ec9fd7fffc007ffffffb205a
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 114 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 114 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 331 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 331 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 331 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 331 then wireAt i else 0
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
  | 6 => 11
  | 7 => 259
  | 8 => 388
  | 9 => 22
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0xd3a9434cb0de2749af97c921ab2308f4779894c86c0e77f4665c888f3fe2a9ff3b7618c00ba877a50376e467
  | 7, 0 => 0x4bd60637495a95974954d005493bd0c748a9d430485aadf04763d51247596af5472878c546a7880d446036eb434ed347427d6d004264aa9e421ce4bb41af948d4062af313ef440913d8a0a303c23905f3bb4300c388cd08736b4cd4d35001e8d33153461328181fc30be63352cc663a72c6d3d172afb0ad02ad287a528a985ec2891e9e226bde4b626089d152605cd0d2604191423981680235ca74e231f235d231151c222ee679720ae55401c21da8b1bf5e104165ad6cc14e9bf22137d159a120d0f3e11279cb40f6354fd0f5a369c0e150fb00c6102920c51f0e90a7e38a70a15f3e7097dd11a04c274a2045ad59202b1f2ae02672d6001d9bbc600a5aff2
  | 7, 1 => 0x8739ef87868e9052855e2f0d85325e86852fd956847892e482f8317e8159c9f080b062337fa2c0f47f7740317ebd748f7e931dec7e01dd267d5c7fdc7b4e07a07b205a2c7a79660279f6d08477fcaf7477a161877791050e7570a549756ed07473b36465725cd043708c04e06e9a90b96e295eb96cf4bea56cf2899a6bb1d24d6ad57c62684f5e5466017c27651a5e0d645d12ab63e0daa362fb8ae562fb681962fa3f2962e9a1cf62e09b4262d1bbfe623f3de05ffc62705ee1b02f5e0501665b5bdba759b96e7759b50b9858990b0c57f23d1554ab2a7e53fe502253e2c529532dee8451d60f315104b3864eaa93d94e8f5bf94e04f6154deb8f024d23f234
  | 7, 2 => 0xc244f79fc18604b2c00c683dbd8f8998bd816734bd2f0dafbd166e26bcac7970b7ae08a2b7a1f54db6925245b678c9cab55bb435b5386053b398956eb2de4f3db2789a5bafa095e0ae42d19aad1f0da9aba17a17aafa63baa8f94be6a84df81ca7b04a97a763ef54a616e4bfa5317235a4a026aea355d875a30438a1a2d4b0bba20951b7a1f52c42a1eeb564a11191f49ed8e7689e55863e9e0187559dbfc3e49d68ba619d1992669afabf3e9a552cae9a3e723999774455991a769d97ad9c0c97014a579599045f934997829334d6a19304fbbf91462c0290faa9728ff1716e8f156fc48c5bedf68c5bbf9f8b00c48f88dea25688db1f0e887c4c23881bae09
  | 7, 3 => 0xfcdd605cfc792c06fc5978d2fb44f4a7fb160008f8718d19f5ef30d3f59009adf4d3bca8f3e9420df3c280c9f1f7d9c2f092b589ef998f0bee9f484bee0968bcedb1d2a7ebcdba36e8bdf12de6e9c486e69c1567e619fd63e5fdd998e58bbf71e3d9d697e0f8803fe02ea024e0277a65df2f56a6de98d7abdc9f5b07db6407e4db57c61ad969bdaed8c49050d7f715ffd72631afd654ba97d615db57d600bbaed40d082cd3e51f19d39c51fed271b2e9d17678aecf007eb0ce2a00c4cdd53e1bcd8b460ccd3d5fe9ccc34049cb48cbdbc9ebb9fdc9da876dc952a32ec945605bc5464492c536760fc4e86bb0c45af3f8c4564cc0c30144a4c2d18c7bc254dd41
  | 7, 4 => 0xff71ab92fd9c6aa0fd00ea34
  | 8, 0 => 0x32fc6066326090e2316461b03157935130f8a7682f0cf3a02da4c5112c54b4db2b7606152b6edaf12a709c152a56ef1529c14690299e18fb28c93b4a27e9a6bc2629e4ba261184d22603f20d25b8ea7e25050bbd2406283b20e76f1520d44a15209f67771f598dcd1f233dd11f1de2f31b5837d819cec221191da05119056fde18d249fc17483212165c071914a557e013d5d67113172ba712afea60127e084312034bf411aa665d1081f41a100673930ebc67fb0e0815b50d4b7f020c5d09e50b0609310ab35a530a944c7d0a7c280e0a1fa6d609b19a350833f081072f7f9a068a022604f8aa7202364b0c01dbcf08011ae94c00e490f20028e6e600274461
  | 8, 1 => 0x62e4a8246256236e623d59bb61aab76f619d587e615fcb7161437d3a5fe8db155fbbd8765ed814615e10b92b5cd9d4965be9bf4c5ab837c45ab1743c5a04d7e2596d879458e90c75586cdc5d5843cc145709eed656cab36255eec6f454faa4b653f686ff53af9a6d53a138d553064a7251e8ca485146eedb4fb656414f47666b4f23b3f54ef8d9b44a91f7fa4a3e1242493fdda948c49ed048812873485d3356479eb2bf454ab35b4518904743007ac44273a13c426ce2424210a9cf41bedf3841a5e61040bb73743f6bf1183ea9d6383e110dca3c1a0eb13b7a38d33b26574a3ac240543958a0f3394fb8b4378e462f37839df336b8da2f3517af4534f24128
  | 8, 2 => 0x84bd328384a4eb09848e733984554d6183f51b858379858d8335bccb82912c5381a96b4a81825f16805cdfa18059a2527f4e6f717f3218677e66cd0b7dbe67387be224367ba151157b71e4607b4f81ea7a7d51517a73dcc57a72d5957a4a86af79eac4a478bbf1df77e702e17761408c763302ef7610422375a33844758352767506df3b7404923073f2d57473effae7716e180b712eded371246430709f29e06ffad12e6fdeeb236efb5b9c6ecbe70b6e9f6f316dc9ac696be59fe46bdfc9916ba28d866b6945db69a020e96990f250692341af6905f1de687be4eb67c38335670c27f96633c4bb65a9e55465a3f96a658d4dec64fe0ced63edca6b63e0daa3
  | 8, 3 => 0xafe6373aaec60e88adba9d43adb40031ad2b887fac905a35ac857047ac03c689abdc3790ab8d39dcab8343f3aa8f5ebaa9167427a7d6ccb2a7b45779a7451c10a69ea38aa6132c8fa54897d8a3bc95ada3a5a005a2dc573ea22ad984a1f93924a1817081a1227608a0cdf1f5a0580e3aa02f27bea01ea3699e3da5289e2ebeaa9d99e6009d7dd3be9d74f3089b2729919a6fb15599f353819953801d980b9786977ecc11971b78fa971576b395cf9faa95beaa3693ef512a93ed392e92e0a5cc92b76c1d924c0e44916cbbed904481bd8e6174548d7050208d3fc2168cf9d90f8cf5db518ca08ee28bfe1f158b46ae338a4c2110887fc3178679d8ee852a6cca
  | 8, 4 => 0xd56e1b5dd4029aa7d303e22ad2ef6187d2e7ae7fd170931fd12c9509d0a58c92cf7e006acf304b41cee4c0d7ce8acdcdcdfdc547cd087d4bcb56f0a8cb4cccc0cad798a1caa8a944ca247a61c9317ce4c8281008c8056c20c78ef939c749d4ecc61b6dcdc5af4d4cc401c7bcc3c94e1ec397ce49c28895cfc25b793ec24ca125c24a4dcbc1905420c0b1d38bc01f313fbf932072beb27013be9151c1be46a967bd29a123bca947c7bca76cc7bc493651bb73ec4ebb57e24fbaf6b536bac7e909ba84f501ba6412eaba5dd02cb8d96746b8c5c946b87c35b6b6c6f64cb54ee1f2b5416367b3a73663b38bd90ab36f1e86b359fd8cb1b9b89cb1835a13b0ba412e
  | 8, 5 => 0xfe1aa226fdae81a5fb8c9ad2faea3f8cfa615c89f98415fcf9652d57f9305a69f8213c27f7e6f7f4f7705476f6b1a46cf5d284e5f589f083f50052a3f4ea3e47f4a87c20f3f7ad9df2301733f1551f9cf0cb414af09436ceefced22eef3c85c6ee9ef714ee2ab061ec49cb77eb9a0147eb6e52dfe98519f3e955a311e8d515bce8a0331ee75a5974e5b9d19ce5b3348ae4f1973be4ee52bee48b24f7e3db6be9e39c45fae2b31bb3e2699555e1b418c1e1063b85dff6d8e6df632782df333469ded08536de2301cddde4342cdd4e61d9dcdb46dbdcae7700db1f1e4fda3bba91d9ce1a0cd9ab3204d980a4dad8bf007fd8a178c2d7202886d70629ebd64c5e49
  | 8, 6 => 0xff8781e4ff4ee851fef2d90efea82cdd
  | 9, 0 => 0xf98822def7e6f7f4d54d50f2c2f82f95b777c4cf7f7890767b9511f56aa6156163e0daa3475dbbe84328eb013d421e4436c21e23343d60ba31caa44b2eaf12402a92cbe419d9378515d5932112859ef011f2fca40542e9eb
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0xb26a1000018025480000c018a40000360152000002c0110000000018408000a828400000000a102000008208100000038408000b22a40000000021020001c0910000059300800000501c4000000806200000140910000019250800008681c40000254942000021a051000011900880000c222a4000000000001e222a0718071115028c0108c010a60016611153000f3088a98071115008c0388409006009c10440300
  | 1 => 0x2120310000119028800000101c4000000000002000040510000105018800004c9a84000042402200000326a10000194304800008a81c4000005901200000822010000115028800008280440000464c02000022a0310000081200800002a8a840000464942000018a6210000000000000008c80c4000000012102002020310000194314800008a80440000264142000002c0310000184204800006a9a84000040402200
  | 2 => 0x2120510000016048800000b21a40000464142000020a0710000105028800000302440000000501020021a031000018035480000649904000000812200003084a90000188314800008081c40000600852000021a0110000101028800000b01c4000006915200003108a90000016028800000b21240000304c0200002322a10000098104800004290840000464d42000002c8290000006038800006c12a400000180a200
  | 3 => 0x868800000031440800002022000000115100000002a88000000250400000019020000000d4100000000a08000000254400000002a20000000d5100000000b08000000304400000020a20000000841000000001080000003144000000082200000000e100000008488000000214400000000c2000000040100000002a0800000004840000000142000065480200002a0629010010d45480000c882c400004240e200
  | 4 => 0xc0100000004008000000310400000010220000000c9100
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 41 (i % 32)
def CV : Nat → Nat → Nat
  | 6, 0 => 0x107050605040302000100
  | 7, 0 => 0x1d1a1c1b1a08190808181709160815141308081211100f0e0d080c0b090a0908
  | 7, 1 => 0x82d091a2c0808122a08102b0e082a2928272625242314222113130f201f1e16
  | 7, 2 => 0x3d153c3b3a2a39081f38281e3736081b193514343308322a0831302f2e082a2a
  | 7, 3 => 0x82e47164616082d1a4518184443422b17411a08402a3f2a243e232a142a283c
  | 7, 4 => 0x81808543c53522a513b392837504f4e4d4c26084b4a183349084808082a0908
  | 7, 5 => 0x85408081a465a291445440842085914414058355714560816322a44552a083d
  | 7, 6 => 0x2a182a612853115259600808504d5f2a085e0c263e09184a5d2a2a485c085b2a
  | 7, 7 => 0x6428162f213c0908086308291d3e2a1c5e08252a2a08582a28561a2a08085562
  | 7, 8 => 0x2a0822
  | 8, 0 => 0x6c70082a08651a6f6e6d6c66083c6b6a163c0808663c696968670808662a1465
  | 8, 1 => 0x8786e2a3c776c28722a3c76166c08657574282a69183c7369722a3c65080871
  | 8, 2 => 0x6f7c7b701a3c6c731a6b082a6f0871083c6b7a73792a08086d2a3c2a6614143c
  | 8, 3 => 0x287669693c2a28657f78743c2a672a7e7d7c6f08140808690808086f08086f70
  | 8, 4 => 0x2a6f6f7f6f08081a6f3c6f3c733c086f08186c1a803c3c6f773c2a6c6908682a
  | 8, 5 => 0x7c671466696c287b2a693c6f6673696573086c733c2a6f697d3c813c7179752a
  | 8, 6 => 0x733c3c732a7b3c737f7f1a3c2a733c69673c7d733c3c7d69083c08710873697a
  | 8, 7 => 0x810883656f65736f732a2a08086f163c73162a086e8066186a8082182a73773c
  | 8, 8 => 0x18086c6c2a843c657a6f3c3c2a58652a0865692a14693c08083c6b6c2a733c28
  | 8, 9 => 0x3c73656f080808087f693c683c69081a2a76087d651618087c826c65663c0808
  | 8, 10 => 0x69728365286c65732a666c2a716c6665663c083c6c658465086d6a6c2a653c3c
  | 8, 11 => 0x7c826608783c6e2a3c6666847416696c6f147c6c0808182a79753c656c838173
  | 8, 12 => 0x6b087c66
  | 9, 0 => 0x3c3c2a3c2a2a3c2a2a3c2a2a2a2a2a2a2a3c2a2a2a2a
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 10 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_119 roots_119 9 s ws hint
  | 1 => checkCutEntry dom_111 roots_111 7 s ws hint
  | 2 => checkCutEntry dom_87 roots_87 7 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_119 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_111 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_87 _ hc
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
private theorem z6_32 : ∀ i, 32 ≤ i → i < 48 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_48 : ∀ i, 48 ≤ i → i < 60 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 12 48 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 60 → Z 6 i = true := (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48))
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
private theorem z7_400 : ∀ i, 400 ≤ i → i < 402 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 2 400 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 402 → Z 7 i = true := (range_split (range_split (range_split (range_split z7_0 (range_split z7_16 z7_32)) (range_split z7_48 (range_split z7_64 z7_80))) (range_split (range_split z7_96 (range_split z7_112 z7_128)) (range_split (range_split z7_144 z7_160) (range_split z7_176 z7_192)))) (range_split (range_split (range_split z7_208 (range_split z7_224 z7_240)) (range_split z7_256 (range_split z7_272 z7_288))) (range_split (range_split z7_304 (range_split z7_320 z7_336)) (range_split (range_split z7_352 z7_368) (range_split z7_384 z7_400)))))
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
private theorem z8_464 : ∀ i, 464 ≤ i → i < 466 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 2 464 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 466 → Z 8 i = true := (range_split (range_split (range_split (range_split z8_0 (range_split z8_16 z8_32)) (range_split (range_split z8_48 z8_64) (range_split z8_80 z8_96))) (range_split (range_split (range_split z8_112 z8_128) (range_split z8_144 z8_160)) (range_split (range_split z8_176 z8_192) (range_split z8_208 z8_224)))) (range_split (range_split (range_split z8_240 (range_split z8_256 z8_272)) (range_split (range_split z8_288 z8_304) (range_split z8_320 z8_336))) (range_split (range_split (range_split z8_352 z8_368) (range_split z8_384 z8_400)) (range_split (range_split z8_416 z8_432) (range_split z8_448 z8_464)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 32 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_32 : ∀ i, 32 ≤ i → i < 36 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 4 32 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 36 → Z 9 i = true := (range_split z9_0 (range_split z9_16 z9_32))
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

def target (x : Fin 7 → Bool) : Bool := (340282362563389264434099831905877753856 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 2]⟩, ⟨.or, [4, 7]⟩, ⟨.and, [6, 8]⟩, ⟨.or, [3, 7]⟩, ⟨.and, [5, 10]⟩, ⟨.or, [9, 11]⟩, ⟨.and, [2, 4]⟩, ⟨.and, [1, 6]⟩, ⟨.or, [13, 14]⟩, ⟨.and, [0, 15]⟩, ⟨.or, [12, 16]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_99399__k11_aux

theorem PEqualNP.Outside.V_meta_99399__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282362563389264434099831905877753856 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282362563389264434099831905877753856 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_99399__k11_aux.upper, PEqualNP.Outside.V_meta_99399__k11_aux.lower⟩
